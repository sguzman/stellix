//! Exact finite protected symbolic closure, with explicit incomplete verdicts.
use super::{Automaton, Error, Side, Term, app};
use std::collections::{HashSet, VecDeque};

#[derive(Clone,Debug,Eq,PartialEq,Hash)]
pub enum Template {
    S,
    Hole(usize),
    App(Box<Template>,Box<Template>),
}
pub fn node(l:Template,r:Template)->Template{Template::App(Box::new(l),Box::new(r))}
impl Template {
    pub fn erase(&self)->Term{
        match self{
            Self::S|Self::Hole(_)=>Term::S,
            Self::App(l,r)=>app(l.erase(),r.erase())
        }
    }
    pub fn protected(&self)->bool{
        match self{
            Self::S|Self::Hole(_)=>true,
            Self::App(l,r)=>!matches!(l.as_ref(),Self::Hole(_))&&l.protected()&&r.protected()
        }
    }
    fn leaves(&self)->Result<usize,Error>{
        match self{
            Self::S|Self::Hole(_)=>Ok(1),
            Self::App(l,r)=>l.leaves()?.checked_add(r.leaves()?).ok_or(Error::SizeOverflow)
        }
    }
    fn root_args(&self)->Option<(&Self,&Self,&Self)>{
        if let Self::App(l,z)=self{
            if let Self::App(ll,y)=l.as_ref(){
                if let Self::App(s,x)=ll.as_ref(){
                    if s.as_ref()==&Self::S{return Some((x,y,z));}
                }
            }
        }
        None
    }
    fn redexes(&self)->Vec<Vec<Side>>{
        fn visit(t:&Template,p:&mut Vec<Side>,out:&mut Vec<Vec<Side>>){
            if t.root_args().is_some(){out.push(p.clone());}
            if let Template::App(l,r)=t{
                p.push(Side::L);visit(l,p,out);p.pop();
                p.push(Side::R);visit(r,p,out);p.pop();
            }
        }
        let mut out=Vec::new();visit(self,&mut Vec::new(),&mut out);out
    }
    fn at(&self,p:&[Side])->Option<&Self>{
        match p.split_first(){
            None=>Some(self),
            Some((s,rest))=>match self{
                Self::App(l,r)=>match s{Side::L=>l.at(rest),Side::R=>r.at(rest)},
                _=>None
            }
        }
    }
    fn contract(&self,p:&[Side],cap:usize)->Result<Self,Error>{
        let (_,_,z)=self.at(p).and_then(Self::root_args).ok_or(Error::NotRedex)?;
        if self.leaves()?.checked_add(z.leaves()?-1).ok_or(Error::SizeOverflow)?>cap{
            return Err(Error::LeafLimit);
        }
        fn go(t:&Template,p:&[Side])->Template{
            match p.split_first(){
                None=>{let(x,y,z)=t.root_args().expect("checked redex");node(node(x.clone(),z.clone()),node(y.clone(),z.clone()))}
                Some((s,rest))=>match t{
                    Template::App(l,r)=>match s{
                        Side::L=>node(go(l,rest),r.as_ref().clone()),
                        Side::R=>node(l.as_ref().clone(),go(r,rest))
                    },
                    _=>unreachable!()
                }
            }
        }
        Ok(go(self,p))
    }
}
/// Complete only after all contextual symbolic successors have been exhausted.
/// Unsafe is a witnessed descendant, not a failure of a heuristic.
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum Closure { Complete(Vec<Template>), Unsafe(Template), Budget }
pub fn explore(start:&Template,max_states:usize,max_leaves:usize)->Result<Closure,Error>{
    if !start.protected(){return Ok(Closure::Unsafe(start.clone()));}
    if max_states==0||start.leaves()?>max_leaves{return Ok(Closure::Budget);}
    let mut seen=HashSet::from([start.clone()]);
    let mut queue=VecDeque::from([start.clone()]);
    let mut terms=Vec::new();
    while let Some(t)=queue.pop_front(){
        for p in t.redexes(){
            let u=match t.contract(&p,max_leaves){
                Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(Closure::Budget),Err(e)=>return Err(e)
            };
            if !u.protected(){return Ok(Closure::Unsafe(u));}
            if !seen.contains(&u){
                if seen.len()==max_states{return Ok(Closure::Budget);}
                seen.insert(u.clone());queue.push_back(u);
            }
        }
        terms.push(t);
    }
    Ok(Closure::Complete(terms))
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum Future { Exact(Vec<bool>), Unsafe(Template), Budget }
/// Input sets must be exact descendant-state sets of the original hole fillings.
/// Repeated labels are evaluated independently after symbolic contractions.
/// Recompute closure rather than trusting a caller-constructed certificate.
pub fn future_states(a:&Automaton,t:&Template,holes:&[Vec<bool>],max_states:usize,max_leaves:usize)->Result<Future,Error>{
    let n=a.validate()?;
    if holes.iter().any(|v|v.len()!=n||!v.iter().any(|b|*b)){return Err(Error::InvalidAutomaton);}
    fn eval(a:&Automaton,t:&Template,holes:&[Vec<bool>],n:usize)->Result<Vec<bool>,Error>{
        match t{
            Template::S=>{let mut v=vec![false;n];v[a.leaf]=true;Ok(v)}
            Template::Hole(i)=>holes.get(*i).cloned().ok_or(Error::InvalidAutomaton),
            Template::App(l,r)=>Ok(a.combine(&eval(a,l,holes,n)?,&eval(a,r,holes,n)?))
        }
    }
    match explore(t,max_states,max_leaves)?{
        Closure::Unsafe(u)=>Ok(Future::Unsafe(u)),
        Closure::Budget=>Ok(Future::Budget),
        Closure::Complete(terms)=>{
            let mut out=vec![false;n];
            for u in terms{
                for (i,b) in eval(a,&u,holes,n)?.into_iter().enumerate(){out[i]|=b;}
            }
            Ok(Future::Exact(out))
        }
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    use Template::{S,Hole};
    fn lift(t:&Term)->Template{
        match t{Term::S=>S,Term::App(l,r)=>node(lift(l),lift(r))}
    }
    fn size(n:usize)->Automaton{
        Automaton{leaf:1,delta:(0..n).map(|i|(0..n).map(|j|(i+j).min(n-1)).collect()).collect(),accept:vec![false;n]}
    }
    fn phase()->Template{node(node(node(S,node(S,S)),node(S,Hole(0))),node(S,Hole(1)))}
    #[test] fn complete_two_phase_closure(){
        let Closure::Complete(ts)=explore(&phase(),20,100).unwrap() else{panic!("not complete");};
        assert_eq!(ts.len(),3);
        assert!(ts.iter().all(Template::protected));
        let mut concrete=phase().erase();
        for t in ts{
            assert_eq!(t.erase(),concrete);
            if let Some(next)=concrete.step(super::super::Order::LeftOuter,100).unwrap(){concrete=next;}
        }
    }
    #[test] fn exposed_function_position_is_rejected(){
        let t=node(node(node(S,Hole(0)),S),S);
        assert!(t.protected());
        let Closure::Unsafe(u)=explore(&t,20,100).unwrap() else{panic!("not unsafe");};
        assert_eq!(u,node(node(Hole(0),S),node(S,S)));
        assert!(!u.protected());
    }
    #[test] fn infinite_protected_wrapper_is_not_certified_finite(){
        let t=node(node(S,lift(&super::super::zachos_seed())),Hole(0));
        assert_eq!(explore(&t,8,1000),Ok(Closure::Budget));
        assert_eq!(explore(&t,1000,20),Ok(Closure::Budget));
    }
    #[test] fn symbolic_exact_states_agree_with_specialized_solver(){
        let a=size(64);
        let z=app(app(app(Term::S,Term::S),Term::S),app(Term::S,Term::S));
        let super::super::ConfigStates::Exact(v)=a.compositional_states(&z,100).unwrap() else{panic!()};
        let t=app(app(app(Term::S,app(Term::S,Term::S)),app(Term::S,z.clone())),app(Term::S,z));
        let super::super::ConfigStates::Exact(expected)=a.compositional_states(&t,100).unwrap() else{panic!()};
        assert_eq!(future_states(&a,&phase(),&[v.clone(),v],100,100),Ok(Future::Exact(expected)));
    }
    #[test] fn erasure_preserves_symbolic_steps_and_protection_reflects_redexes(){
        let Closure::Complete(ts)=explore(&phase(),20,100).unwrap() else{panic!()};
        for t in ts{
            let e=t.erase();
            assert_eq!(t.redexes(),e.redexes(super::super::Order::LeftOuter));
            for p in t.redexes(){assert_eq!(t.contract(&p,100).unwrap().erase(),e.contract(&p,100).unwrap());}
        }
    }
}

/// All states realized by pure-S normal forms, using N = S | S N | S N N.
/// The accept mask is irrelevant; only the finite algebra is used.
pub fn normal_form_states(a:&Automaton)->Result<Vec<bool>,Error>{
    let n=a.validate()?;
    let mut normal=vec![false;n];normal[a.leaf]=true;
    loop{
        let one=(0..n).filter(|&q|normal[q]).map(|q|a.delta[a.leaf][q]).collect::<Vec<_>>();
        let mut next=normal.clone();
        for p in one{
            next[p]=true;
            for q in 0..n{if normal[q]{next[a.delta[p][q]]=true;}}
        }
        if next==normal{return Ok(normal);}
        normal=next;
    }
}
/// Largest union of realized states that is forward closed and excludes
/// every pure-S normal form. This is a sound, possibly incomplete divergence
/// certificate, even if the supplied algebra is an imperfect transcription.
pub fn certified_divergent_states(a:&Automaton)->Result<Vec<bool>,Error>{
    let pairs=a.s_step_pairs()?;
    let live=a.realized()?;
    let mut may_normalize=normal_form_states(a)?;
    let mut queue=VecDeque::from_iter((0..pairs.len()).filter(|&q|may_normalize[q]));
    while let Some(b)=queue.pop_front(){
        for p in 0..pairs.len(){
            if pairs[p][b]&&!may_normalize[p]{may_normalize[p]=true;queue.push_back(p);}
        }
    }
    Ok(live.into_iter().zip(may_normalize).map(|(l,m)|l&&!m).collect())
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum CertifiedClosure { Complete(Vec<Template>), Unsafe(Template), ErasureDiverges, Budget }
/// A negative erased-normalization certificate rules out the combined finite
/// protected closure property, not necessarily protection itself. No positive
/// normalization conclusion is inferred from an absent certificate.
pub fn explore_certified(a:&Automaton,start:&Template,max_states:usize,max_leaves:usize)->Result<CertifiedClosure,Error>{
    if !start.protected(){return Ok(CertifiedClosure::Unsafe(start.clone()));}
    let divergent=certified_divergent_states(a)?;
    if divergent[a.eval(&start.erase())?]{return Ok(CertifiedClosure::ErasureDiverges);}
    match explore(start,max_states,max_leaves)?{
        Closure::Complete(ts)=>Ok(CertifiedClosure::Complete(ts)),
        Closure::Unsafe(t)=>Ok(CertifiedClosure::Unsafe(t)),
        Closure::Budget=>Ok(CertifiedClosure::Budget),
    }
}

#[cfg(test)]
mod normalization_certificate_tests{
    use super::*;
    use Template::{S,Hole};
    fn spine_algebra()->Automaton{
        let delta=(0..5).map(|l|(0..5).map(|r|if l==4||r==4{4}else if l==3||r==3||l==2{3}else{l+1}).collect()).collect();
        Automaton{leaf:0,delta,accept:vec![false;5]}
    }
    #[test] fn exact_normal_form_state_grammar(){
        let a=spine_algebra();
        assert_eq!(normal_form_states(&a),Ok(vec![true,true,true,false,false]));
        let mut b=a.clone();b.accept.fill(true);
        assert_eq!(normal_form_states(&a),normal_form_states(&b));
    }
    #[test] fn redex_state_is_not_a_divergence_certificate(){
        let a=spine_algebra();
        assert_eq!(certified_divergent_states(&a),Ok(vec![false;5]));
        let t=node(node(node(S,S),S),S);
        assert!(matches!(explore_certified(&a,&t,10,10),Ok(CertifiedClosure::Complete(_))));
        assert_eq!(explore_certified(&a,&t,0,10),Ok(CertifiedClosure::Budget));
    }
    #[test] fn unsafe_witness_survives_certificate_filter(){
        let a=spine_algebra();
        let t=node(node(node(S,Hole(0)),S),S);
        assert!(matches!(explore_certified(&a,&t,10,10),Ok(CertifiedClosure::Unsafe(_))));
    }
    #[test] fn certificate_is_forward_closed_and_disjoint_from_normal_forms(){
        // Exhaust every two-state algebra and either leaf state.
        for mask in 0..16usize{for leaf in 0..2{
            let a=Automaton{leaf,delta:(0..2).map(|i|(0..2).map(|j|(mask>>(2*i+j))&1).collect()).collect(),accept:vec![false;2]};
            let d=certified_divergent_states(&a).unwrap();
            let nf=normal_form_states(&a).unwrap();
            let pairs=a.s_step_pairs().unwrap();
            assert!((0..2).all(|p|!d[p]||(!nf[p]&&(0..2).all(|q|!pairs[p][q]||d[q]))));
        }}
    }
}

/// Waldmann normalization automaton, as tabulated by Barendregt et al.,
/// Dance of the Starlings, Theorem 9 and Fig. 11 (p. 16).
/// State 38 totalizes the published infinity entries. All other states accept.
/// Completeness relies on the published theorem; the model and rejection
/// certificate are checked independently by regression tests.
pub fn normalization_automaton()->Automaton{
    const TABLE:[[usize;39];39]=[
        [1,2,3,4,5,6,6,8,5,10,5,12,5,4,5,10,5,5,5,20,6,6,6,6,6,6,6,6,6,6,6,6,21,6,6,6,21,6,38],
        [7,9,11,13,14,5,6,15,16,15,17,11,18,13,14,15,16,17,18,19,21,21,23,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38],
        [19,22,24,25,25,25,25,26,25,26,25,25,25,25,25,26,25,25,25,25,25,25,25,25,25,25,25,25,25,29,30,31,31,31,29,29,31,31,38],
        [27,28,29,29,30,30,30,29,30,29,30,29,30,29,30,29,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,29,30,30,30,29,30,38],
        [31,31,29,29,30,30,30,29,30,29,30,29,30,29,30,29,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,29,30,30,30,29,30,38],
        [29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [9,24,29,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [32,33,29,29,29,29,29,34,29,34,29,29,29,29,29,34,29,29,29,29,29,29,29,29,29,29,29,29,29,29,30,29,29,29,29,29,29,29,38],
        [15,26,29,29,30,30,30,34,30,35,30,29,30,29,30,35,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [36,37,29,29,29,29,29,35,29,35,29,29,29,29,29,35,29,29,29,29,29,29,29,29,29,29,29,29,29,29,30,29,29,29,29,29,29,29,38],
        [19,25,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [37,31,29,29,30,30,30,29,30,29,30,29,30,29,30,29,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,29,30,30,30,29,30,38],
        [27,25,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [31,31,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [15,25,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [32,31,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [36,31,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [37,31,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [24,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,38,38,38,38,38,38,38,38,38],
        [29,29,29,29,30,30,30,29,30,29,30,29,30,29,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [29,29,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38],
        [29,35,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,38,38,38,38,38,30,38,38,38,38,38,38,38,38,38,38,38],
        [29,29,30,30,30,30,30,29,30,29,30,30,30,30,30,29,30,30,30,30,30,30,38,38,38,38,38,30,38,38,38,38,38,38,38,38,38,38,38],
        [30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,38,38,38,38,30,38,38,38,38,38,38,38,38,38,38,38],
        [30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,30,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,30,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,38,38,38,38,38,38,38,38,38],
        [30,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,38,30,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [30,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [26,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [34,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [35,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [29,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [25,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [29,30,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38],
        [38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]
    ];
    Automaton{leaf:0,delta:TABLE.iter().map(|r|r.to_vec()).collect(),accept:(0..39).map(|q|q!=38).collect()}
}
/// Decides strong normalization of a closed pure-S tree by the published theorem.
pub fn normalizes(t:&Term)->bool{
    let a=normalization_automaton();
    fn eval(a:&Automaton,t:&Term)->usize{
        match t{Term::S=>a.leaf,Term::App(l,r)=>a.delta[eval(a,l)][eval(a,r)]}
    }
    a.accept[eval(&a,t)]
}
/// Exact negative test for erasure divergence; positive cases still need
/// finite exploration to test protection. Budget is never a negative answer.
pub fn explore_normalization(start:&Template,max_states:usize,max_leaves:usize)->Result<CertifiedClosure,Error>{
    if !start.protected(){return Ok(CertifiedClosure::Unsafe(start.clone()));}
    if !normalizes(&start.erase()){return Ok(CertifiedClosure::ErasureDiverges);}
    match explore(start,max_states,max_leaves)?{
        Closure::Complete(ts)=>Ok(CertifiedClosure::Complete(ts)),
        Closure::Unsafe(t)=>Ok(CertifiedClosure::Unsafe(t)),
        Closure::Budget=>Ok(CertifiedClosure::Budget),
    }
}
#[cfg(test)]
mod published_normalization_tests{
    use super::*;
    #[test] fn all_root_equations_hold(){
        let a=normalization_automaton();let d=|x:usize,y:usize|a.delta[x][y];
        for x in 0..39{for y in 0..39{for z in 0..39{
            assert_eq!(d(d(d(0,x),y),z),d(d(x,z),d(y,z)),"{x},{y},{z}");
        }}}
    }
    #[test] fn rejecting_sink_is_exact_divergence_certificate(){
        let a=normalization_automaton();
        assert!(!normal_form_states(&a).unwrap()[38]);
        let d=certified_divergent_states(&a).unwrap();
        assert_eq!(d,(0..39).map(|q|q==38).collect::<Vec<_>>());
    }
    #[test] fn known_examples_and_symbolic_dispatch(){
        use Template::{S,Hole};
        assert!(normalizes(&Term::S));
        let aa=app(app(Term::S,Term::S),Term::S);
        assert!(!normalizes(&app(app(aa.clone(),aa.clone()),aa)));
        assert!(!normalizes(&super::super::zachos_seed()));
        fn lift(t:&Term)->Template{match t{Term::S=>S,Term::App(l,r)=>node(lift(l),lift(r))}}
        let t=node(node(S,lift(&super::super::zachos_seed())),Hole(0));
        assert_eq!(explore_normalization(&t,0,0),Ok(CertifiedClosure::ErasureDiverges));
        let finite=node(S,Hole(0));
        assert!(matches!(explore_normalization(&finite,10,10),Ok(CertifiedClosure::Complete(_))));
    }
}

/// Decide the combined finite/protected property along one symbolic path,
/// not the full closure. Unsafe subtrees Hole(i) u persist through all
/// symbolic contractions. Orthogonality gives a unique symbolic normal form
/// when erasure normalizes. Hence a protected normal form certifies every
/// symbolic descendant was protected. The step/leaf cap remains operational.
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum ProtectionVerdict { FiniteProtected, Unsafe(Template), ErasureDiverges, Budget }
pub fn classify_protection(start:&Template,max_steps:usize,max_leaves:usize)->Result<ProtectionVerdict,Error>{
    if !start.protected(){return Ok(ProtectionVerdict::Unsafe(start.clone()));}
    if !normalizes(&start.erase()){return Ok(ProtectionVerdict::ErasureDiverges);}
    if start.leaves()?>max_leaves{return Ok(ProtectionVerdict::Budget);}
    let mut t=start.clone();let mut steps=0;
    loop{
        if !t.protected(){return Ok(ProtectionVerdict::Unsafe(t));}
        let Some(p)=t.redexes().into_iter().next() else{return Ok(ProtectionVerdict::FiniteProtected);};
        if steps==max_steps{return Ok(ProtectionVerdict::Budget);}
        t=match t.contract(&p,max_leaves){
            Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(ProtectionVerdict::Budget),Err(e)=>return Err(e)
        };
        steps+=1;
    }
}
#[cfg(test)]
mod protection_path_tests{
    use super::*;
    use Template::{S,Hole};
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![S,Hole(0)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}
        out
    }
    #[test] fn single_path_matches_complete_exploration_on_small_normalizing_templates(){
        for n in 1..=6{for t in templates(n){
            if !normalizes(&t.erase()){continue;}
            let expected=explore(&t,10000,1000).unwrap();
            let actual=classify_protection(&t,10000,1000).unwrap();
            assert!(matches!((&expected,&actual),
                (Closure::Complete(_),ProtectionVerdict::FiniteProtected)|
                (Closure::Unsafe(_),ProtectionVerdict::Unsafe(_))),
                "{t:?}: {expected:?} vs {actual:?}");
        }}
    }
    #[test] fn unsafe_is_preserved_by_each_small_symbolic_step(){
        for n in 1..=6{for t in templates(n){
            if t.protected(){continue;}
            for p in t.redexes(){assert!(!t.contract(&p,1000).unwrap().protected());}
        }}
    }
}

/// Recognize a protected decorated Zachos tower. Its tags are S or inert
/// holes: B(a)=S a, A(a,b)=S B(a) B(b), T(c,u)=S c u.
/// Return whether any tag is a hole.
fn decorated_tower(t:&Template)->Option<bool>{
    fn tag(t:&Template)->Option<bool>{
        match t{Template::S=>Some(false),Template::Hole(_)=>Some(true),_=>None}
    }
    fn unary(t:&Template)->Option<&Template>{
        if let Template::App(l,r)=t{
            if matches!(l.as_ref(),Template::S){return Some(r);}
        }
        None
    }
    let Template::App(l,r)=t else{return None;};
    let x=unary(l)?;
    if let Some(c)=tag(x){
        return Some(c|decorated_tower(r)?);
    }
    Some(tag(unary(x)?)?|tag(unary(r)?)?)
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum TowerProtection { AlwaysProtected, EventuallyUnsafe, OutsideDomain }
/// Exact protection-only decision on decorated Zachos configurations:
/// an active tower pair, surrounded by any number of frozen S tower contexts.
/// A hole in either active tower is eventually exposed, but holes in the
/// frozen normal towers never take part in a contraction. See proof notes.
pub fn tower_protection(t:&Template)->TowerProtection{
    if !t.protected(){return TowerProtection::EventuallyUnsafe;}
    let mut cur=t;
    loop{
        let Template::App(l,r)=cur else{return TowerProtection::OutsideDomain;};
        if let (Some(a),Some(b))=(decorated_tower(l),decorated_tower(r)){
            return if a||b{TowerProtection::EventuallyUnsafe}else{TowerProtection::AlwaysProtected};
        }
        if let Template::App(s,v)=l.as_ref(){
            if matches!(s.as_ref(),Template::S)&&decorated_tower(v).is_some(){cur=r;continue;}
        }
        return TowerProtection::OutsideDomain;
    }
}
#[cfg(test)]
mod decorated_tower_tests{
    use super::*;
    use Template::{S,Hole};
    fn base(a:Template,b:Template)->Template{node(node(S,node(S,a)),node(S,b))}
    fn all_towers(n:usize)->Vec<Template>{
        if n==0{return [S,Hole(0)].into_iter().flat_map(|a|[S,Hole(0)].into_iter().map(move |b|base(a.clone(),b))).collect();}
        let mut out=Vec::new();
        for u in all_towers(n-1){for c in [S,Hole(0)]{out.push(node(node(S,c),u.clone()));}}
        out
    }
    #[test] fn marked_active_towers_reach_unsafe_on_small_forced_orbits(){
        let towers=(0..=2).flat_map(all_towers).collect::<Vec<_>>();
        for a in &towers{for b in &towers{
            let mut t=node(a.clone(),b.clone());
            let expected=tower_protection(&t);
            let mut found=false;
            for _ in 0..40{
                if !t.protected(){found=true;break;}
                let p=t.redexes();assert_eq!(p.len(),1);
                if expected==TowerProtection::AlwaysProtected{break;}
                t=t.contract(&p[0],200000).unwrap();
            }
            assert_eq!(found,expected==TowerProtection::EventuallyUnsafe,"{a:?}, {b:?}");
        }}
    }
    #[test] fn frozen_marked_towers_are_not_active_marks(){
        let a=base(S,S);
        let mut t=node(node(S,base(Hole(0),Hole(1))),node(a.clone(),a));
        assert_eq!(tower_protection(&t),TowerProtection::AlwaysProtected);
        for _ in 0..15{
            assert!(t.protected());
            let p=t.redexes();assert_eq!(p.len(),1);
            t=t.contract(&p[0],200000).unwrap();
            assert_eq!(tower_protection(&t),TowerProtection::AlwaysProtected);
        }
        assert_eq!(tower_protection(&node(S,Hole(0))),TowerProtection::OutsideDomain);
    }
}

/** Complete development of the redexes present at the start of a round.
    New redexes are not contracted in this round. The three variable
    developments are performed before duplication. */
pub fn develop(t:&Template,cap:usize)->Result<Template,Error>{
    fn go(t:&Template,cap:usize)->Result<(Template,usize),Error>{
        if let Some((x,y,z))=t.root_args(){
            let (x,nx)=go(x,cap)?;let (y,ny)=go(y,cap)?;let (z,nz)=go(z,cap)?;
            let n=nx.checked_add(ny).and_then(|n|n.checked_add(nz)).and_then(|n|n.checked_add(nz)).ok_or(Error::SizeOverflow)?;
            if n>cap{return Err(Error::LeafLimit);}
            return Ok((node(node(x,z.clone()),node(y,z)),n));
        }
        match t{
            Template::App(l,r)=>{
                let (l,nl)=go(l,cap)?;let (r,nr)=go(r,cap)?;
                let n=nl.checked_add(nr).ok_or(Error::SizeOverflow)?;
                if n>cap{return Err(Error::LeafLimit);}
                Ok((node(l,r),n))
            }
            _=>if cap==0{Err(Error::LeafLimit)}else{Ok((t.clone(),1))}
        }
    }
    Ok(go(t,cap)?.0)
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum Exposure { Unsafe(Template), SafeNormal(Template), Budget }
/// Complete-development iteration is cofinal for this orthogonal rule.
/// Persistent unsafety therefore appears on this single trajectory if it
/// appears on any finite reduction. A nonterminating safe prefix is not proof.
pub fn exposure_trace(start:&Template,max_rounds:usize,cap:usize)->Result<Exposure,Error>{
    let mut t=start.clone();
    for round in 0..=max_rounds{
        if !t.protected(){return Ok(Exposure::Unsafe(t));}
        if t.redexes().is_empty(){return Ok(Exposure::SafeNormal(t));}
        if round==max_rounds{return Ok(Exposure::Budget);}
        t=match develop(&t,cap){
            Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(Exposure::Budget),Err(e)=>return Err(e)
        };
    }
    unreachable!()
}
#[cfg(test)]
mod complete_development_tests{
    use super::*;
    use Template::{S,Hole};
    fn red(x:Template,y:Template,z:Template)->Template{node(node(node(S,x),y),z)}
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![S,Hole(0)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}
        out
    }
    // Independent bounded enumeration of parallel reducts, including reflexivity.
    fn parallel(t:&Template)->HashSet<Template>{
        let mut out=HashSet::new();
        if let Template::App(l,r)=t{
            for a in parallel(l){for b in parallel(r){out.insert(node(a.clone(),b));}}
            if let Some((x,y,z))=t.root_args(){
                for a in parallel(x){for b in parallel(y){for c in parallel(z){
                    out.insert(node(node(a.clone(),c.clone()),node(b.clone(),c)));
                }}}
            }
        }else{out.insert(t.clone());}
        out
    }
    #[test] fn triangle_property_on_small_templates(){
        for n in 1..=6{for t in templates(n){
            let d=develop(&t,1000).unwrap();
            for u in parallel(&t){assert!(parallel(&u).contains(&d),"{t:?} -> {u:?}");}
        }}
    }
    #[test] fn nested_redexes_develop_before_duplication(){
        let z=red(S,S,S);let zd=develop(&z,100).unwrap();
        let t=red(S,S,z);
        assert_eq!(develop(&t,100),Ok(node(node(S,zd.clone()),node(S,zd))));
        assert_eq!(develop(&t,9),Err(Error::LeafLimit));
    }
    #[test] fn unsafe_and_safe_results_are_distinct_from_budget(){
        let t=red(Hole(0),S,S);
        assert!(matches!(exposure_trace(&t,1,100),Ok(Exposure::Unsafe(_))));
        assert_eq!(exposure_trace(&t,0,100),Ok(Exposure::Budget));
        assert!(matches!(exposure_trace(&node(S,Hole(0)),0,100),Ok(Exposure::SafeNormal(_))));
    }
}

/// Normal form whose application to ANY closed S term is nonnormalizing.
/// State 30 in the published normalization algebra.
pub fn exposure_probe()->Term{
    let ss=app(Term::S,Term::S);
    app(app(Term::S,app(Term::S,app(ss.clone(),Term::S))),ss)
}
/// Exact combined finite/protected closure test, by interpreting every
/// inert hole as normalization state 30. No rewriting or expansion needed.
/// Completeness relies on the published normalization theorem.
pub fn finite_protected(t:&Template)->bool{
    let a=normalization_automaton();
    fn state(t:&Template,a:&Automaton)->usize{
        match t{
            Template::S=>a.leaf,
            Template::Hole(_)=>30,
            Template::App(l,r)=>a.delta[state(l,a)][state(r,a)],
        }
    }
    a.accept[state(t,&a)]
}
/// Sound regular invariant for perpetual protection, including infinite
/// trajectories: finite protected templates, hole-free terms, and frozen
/// unary/binary S heads with recursively certified arguments.
/// False is inconclusive, not a proof of reachable exposure.
pub fn certified_permanent_protection(t:&Template)->bool{
    let a=normalization_automaton();
    // Return (probe state, hole-free, certified, frozen-head arity).
    // A frozen-head arity is Some(0/1/2) iff its arguments are certified.
    fn summary(t:&Template,a:&Automaton)->(usize,bool,bool,Option<u8>){
        match t{
            Template::S=>(a.leaf,true,true,Some(0)),
            Template::Hole(_)=>(30,false,true,None),
            Template::App(l,r)=>{
                let (p,lp,ls,h)=summary(l,a);
                let (q,rp,rs,_)=summary(r,a);
                let state=a.delta[p][q];
                let pure=lp&&rp;
                let head=match h{Some(n) if n<2&&ls&&rs=>Some(n+1),_=>None};
                (state,pure,a.accept[state]||pure||head.is_some(),head)
            }
        }
    }
    summary(t,&a).2
}
#[cfg(test)]
mod probe_tests{
    use super::*;
    use Template::{S,Hole};
    fn lift(t:&Term)->Template{
        match t{Term::S=>S,Term::App(l,r)=>node(lift(l),lift(r))}
    }
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![S,Hole(0)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}
        out
    }
    #[test] fn probe_is_normal_and_all_applications_reject(){
        let a=normalization_automaton();let p=exposure_probe();
        assert_eq!(p.leaves(),Ok(7));
        assert!(p.redexes(super::super::Order::LeftOuter).is_empty());
        assert_eq!(a.eval(&p),Ok(30));
        assert!(a.delta[30].iter().all(|&q|!a.accept[q]));
        assert!(a.delta[38].iter().all(|&q|q==38));
        assert!(a.delta.iter().all(|r|r[38]==38));
    }
    #[test] fn probe_agrees_with_small_path_classifier(){
        for n in 1..=7{for t in templates(n){
            let verdict=classify_protection(&t,10000,10000).unwrap();
            assert_ne!(verdict,ProtectionVerdict::Budget);
            assert_eq!(finite_protected(&t),verdict==ProtectionVerdict::FiniteProtected,"{t:?}");
        }}
    }
    #[test] fn frozen_context_certifies_infinite_safe_terms(){
        let z=lift(&super::super::zachos_seed());
        let t=node(node(S,Hole(0)),z);
        assert!(!finite_protected(&t));
        assert!(certified_permanent_protection(&t));
        let unsafe_t=node(node(node(S,Hole(0)),S),S);
        assert!(!certified_permanent_protection(&unsafe_t));
    }
    #[test] fn certificate_is_forward_closed_on_small_templates(){
        for n in 1..=7{for t in templates(n){
            if !certified_permanent_protection(&t){continue;}
            assert!(t.protected());
            for p in t.redexes(){
                let u=t.contract(&p,10000).unwrap();
                assert!(certified_permanent_protection(&u),"{t:?} -> {u:?}");
            }
        }}
    }
}

/// Least substitution-closed safety class generated by all pure terms and
/// finite protected skeletons. Every accepted term is permanently protected.
/// False means unknown. At each node the mask records all accepting states
/// of skeletons obtained by cutting certified proper subtrees to holes.
/// After establishing membership, add the option to cut the entire node.
/// Sink 38 is absorbing, so rejected skeleton states need not be retained.
pub fn compositional_protection(t:&Template)->bool{
    let a=normalization_automaton();
    fn summary(t:&Template,a:&Automaton)->(bool,u64){
        let (pure,mut states)=match t{
            Template::S=>(true,1u64<<a.leaf),
            Template::Hole(_)=>(false,1u64<<30),
            Template::App(l,r)=>{
                let (lp,lm)=summary(l,a);
                let (rp,rm)=summary(r,a);
                let mut out=0u64;
                for i in 0..38{if lm&(1u64<<i)!=0{
                    for j in 0..38{if rm&(1u64<<j)!=0{
                        let q=a.delta[i][j];
                        if a.accept[q]{out|=1u64<<q;}
                    }}
                }}
                (lp&&rp,out)
            }
        };
        if pure||states!=0{states|=1u64<<30;}
        (pure,states)
    }
    summary(t,&a).1!=0
}
#[cfg(test)]
mod compositional_protection_tests{
    use super::*;
    use Template::{S,Hole};
    fn lift(t:&Term)->Template{
        match t{Term::S=>S,Term::App(l,r)=>node(lift(l),lift(r))}
    }
    fn templates(n:usize)->Vec<Template>{
        if n==1{return vec![S,Hole(0)];}
        let mut out=Vec::new();
        for i in 1..n{for l in templates(i){for r in templates(n-i){out.push(node(l.clone(),r));}}}
        out
    }
    #[test] fn strictly_extends_frozen_certificates_to_active_duplication(){
        let z=node(node(S,Hole(0)),lift(&super::super::zachos_seed()));
        let t=node(node(node(S,S),S),z.clone());
        assert!(!certified_permanent_protection(&t));
        assert!(!finite_protected(&t));
        assert!(compositional_protection(&t));
        let u=t.contract(&[],1000).unwrap();
        assert_eq!(u,node(node(S,z.clone()),node(S,z)));
        assert!(compositional_protection(&u));
        assert!(matches!(exposure_trace(&t,3,10000),Ok(Exposure::Budget)));
    }
    #[test] fn compositional_certificate_is_closed_and_contains_old_domain(){
        for n in 1..=7{for t in templates(n){
            let c=compositional_protection(&t);
            if certified_permanent_protection(&t){assert!(c);}
            if !c{continue;}
            assert!(t.protected());
            for p in t.redexes(){
                let u=t.contract(&p,10000).unwrap();
                assert!(compositional_protection(&u),"{t:?} -> {u:?}");
            }
        }}
    }
    #[test] fn actual_exposure_cannot_be_certified(){
        let t=node(node(node(S,Hole(0)),S),S);
        assert!(!compositional_protection(&t));
        assert!(matches!(exposure_trace(&t,1,100),Ok(Exposure::Unsafe(_))));
    }
}

/** Deterministic finite algebra over S and finitely many inert hole labels.
    The underlying Automaton.leaf is the S state; all hole states are explicit.
    A label outside the provided alphabet is an error, never a safe result. */
#[derive(Clone,Debug)]
pub struct SymbolicAlgebra {
    pub algebra:Automaton,
    pub hole_states:Vec<usize>,
}
impl SymbolicAlgebra {
    fn validate(&self)->Result<usize,Error>{
        let n=self.algebra.validate()?;
        if self.hole_states.iter().any(|&q|q>=n){return Err(Error::InvalidAutomaton);}
        Ok(n)
    }
    pub fn eval(&self,t:&Template)->Result<usize,Error>{
        self.validate()?;
        fn go(a:&SymbolicAlgebra,t:&Template)->Result<usize,Error>{
            match t{
                Template::S=>Ok(a.algebra.leaf),
                Template::Hole(i)=>a.hole_states.get(*i).copied().ok_or(Error::InvalidAutomaton),
                Template::App(l,r)=>Ok(a.algebra.delta[go(a,l)?][go(a,r)?])
            }
        }
        go(self,t)
    }
    pub fn realized(&self)->Result<Vec<bool>,Error>{
        let n=self.validate()?;
        let mut live=vec![false;n];live[self.algebra.leaf]=true;
        for &q in &self.hole_states{live[q]=true;}
        loop{
            let next=self.algebra.combine(&live,&live);
            let mut changed=false;
            for i in 0..n{if next[i]&&!live[i]{live[i]=true;changed=true;}}
            if !changed{return Ok(live);}
        }
    }
    /// Exact existential one-step contextual state relation. The duplicated
    /// argument is represented by the same realized state on both sides.
    pub fn step_pairs(&self)->Result<Vec<Vec<bool>>,Error>{
        let live=self.realized()?;let n=live.len();
        let qs=(0..n).filter(|&q|live[q]).collect::<Vec<_>>();
        let d=|x:usize,y:usize|self.algebra.delta[x][y];
        let s=self.algebra.leaf;
        let mut pairs=vec![vec![false;n];n];
        let mut queue=VecDeque::new();
        fn insert(p:&mut [Vec<bool>],q:&mut VecDeque<(usize,usize)>,a:usize,b:usize){
            if !p[a][b]{p[a][b]=true;q.push_back((a,b));}
        }
        for &x in &qs{for &y in &qs{for &z in &qs{
            insert(&mut pairs,&mut queue,d(d(d(s,x),y),z),d(d(x,z),d(y,z)));
        }}}
        while let Some((a,b))=queue.pop_front(){
            for &r in &qs{
                insert(&mut pairs,&mut queue,d(a,r),d(b,r));
                insert(&mut pairs,&mut queue,d(r,a),d(r,b));
            }
        }
        Ok(pairs)
    }
    /// Exact state set of unsafe symbolic trees. Start with a hole in
    /// immediate function position, then close under arbitrary contexts.
    pub fn unsafe_states(&self)->Result<Vec<bool>,Error>{
        let live=self.realized()?;let n=live.len();
        let qs=(0..n).filter(|&q|live[q]).collect::<Vec<_>>();
        let d=|x:usize,y:usize|self.algebra.delta[x][y];
        let mut bad=vec![false;n];
        let mut queue=VecDeque::new();
        for &h in &self.hole_states{for &q in &qs{
            let p=d(h,q);if !bad[p]{bad[p]=true;queue.push_back(p);}
        }}
        while let Some(p)=queue.pop_front(){for &q in &qs{
            for r in [d(p,q),d(q,p)]{if !bad[r]{bad[r]=true;queue.push_back(r);}}
        }}
        Ok(bad)
    }
    /// Largest union of realized states that is protected and forward closed.
    /// Rejection means the algebra cannot certify safety, not actual exposure.
    pub fn protection_kernel(&self)->Result<Vec<bool>,Error>{
        let live=self.realized()?;let pairs=self.step_pairs()?;
        let mut bad=self.unsafe_states()?;
        let mut q=VecDeque::from_iter((0..live.len()).filter(|&i|bad[i]));
        while let Some(b)=q.pop_front(){
            for a in 0..live.len(){if pairs[a][b]&&!bad[a]{bad[a]=true;q.push_back(a);}}
        }
        Ok(live.into_iter().zip(bad).map(|(l,b)|l&&!b).collect())
    }
    pub fn certifies(&self,t:&Template)->Result<bool,Error>{
        let q=self.eval(t)?;
        Ok(self.protection_kernel()?[q])
    }
}
#[cfg(test)]
mod symbolic_algebra_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn exact_unsafe_seed_and_context(){
        // 0=S, 1=hole, 2=compound protected, 3=unsafe.
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![
            vec![2,2,2,3],vec![3;4],vec![2,2,2,3],vec![3;4]],accept:vec![false;4]},hole_states:vec![1]};
        assert_eq!(a.realized(),Ok(vec![true;4]));
        assert_eq!(a.unsafe_states(),Ok(vec![false,false,false,true]));
        assert_eq!(a.protection_kernel(),Ok(vec![true,true,false,false]));
        assert!(a.certifies(&S).unwrap());
        assert!(a.certifies(&Hole(0)).unwrap());
        assert!(!a.certifies(&node(S,Hole(0))).unwrap()); // coarse algebra
        assert_eq!(a.certifies(&Hole(1)),Err(Error::InvalidAutomaton));
    }
    #[test] fn probe_kernel_certifies_finite_protection(){
        let a=SymbolicAlgebra{algebra:normalization_automaton(),hole_states:vec![30,30]};
        let k=a.protection_kernel().unwrap();
        assert_eq!(k,(0..39).map(|i|i!=38).collect::<Vec<_>>());
        assert!(a.certifies(&node(S,Hole(1))).unwrap());
        assert!(!a.certifies(&node(Hole(0),S)).unwrap());
    }
    #[test] fn exact_pairs_and_unsafe_states_over_two_labels(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![
            vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false;3]},hole_states:vec![1,2]};
        let p=a.step_pairs().unwrap();
        let b=a.unsafe_states().unwrap();
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![S,Hole(0),Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        let mut witnessed=vec![vec![false;3];3];let mut bad=vec![false;3];
        for n in 1..=5{for t in trees(n){
            let x=a.eval(&t).unwrap();
            if !t.protected(){bad[x]=true;}
            for addr in t.redexes(){let u=t.contract(&addr,100).unwrap();witnessed[x][a.eval(&u).unwrap()]=true;}
        }}
        assert_eq!(p,witnessed);assert_eq!(b,bad);
    }
}

/** Materialize the reachable deterministic algebra of W2-M summaries.
    All hole labels have identical behavior; provide the alphabet size
    explicitly. Budget exhaustion is None, not a proof of closure.
    Summary = (pure, mask), exactly as in compositional_protection. */
pub fn compositional_algebra(hole_labels:usize,max_states:usize)->Result<Option<SymbolicAlgebra>,Error>{
    use std::collections::HashMap;
    type Summary=(bool,u64);
    let norm=normalization_automaton();
    let mut states:Vec<Summary>=Vec::new();
    let mut ids:HashMap<Summary,usize>=HashMap::new();
    let mut delta:Vec<Vec<usize>>=Vec::new();
    fn intern(s:Summary,states:&mut Vec<Summary>,ids:&mut HashMap<Summary,usize>,
              delta:&mut Vec<Vec<usize>>,cap:usize)->Option<usize>{
        if let Some(&i)=ids.get(&s){return Some(i);}
        if states.len()>=cap{return None;}
        let i=states.len();states.push(s);ids.insert(s,i);
        for row in delta.iter_mut(){row.push(usize::MAX);}
        delta.push(vec![usize::MAX;i+1]);
        Some(i)
    }
    fn combine(a:Summary,b:Summary,norm:&Automaton)->Summary{
        let pure=a.0&&b.0;let mut mask=0u64;
        for x in 0..38{if a.1&(1u64<<x)!=0{
            for y in 0..38{if b.1&(1u64<<y)!=0{
                let q=norm.delta[x][y];
                if norm.accept[q]{mask|=1u64<<q;}
            }}
        }}
        if pure||mask!=0{mask|=1u64<<30;}
        (pure,mask)
    }
    let Some(s)=intern((true,(1u64<<norm.leaf)|(1u64<<30)),&mut states,&mut ids,&mut delta,max_states) else{return Ok(None);};
    let holes=if hole_labels==0{vec![]}else{
        let Some(h)=intern((false,1u64<<30),&mut states,&mut ids,&mut delta,max_states) else{return Ok(None);};
        vec![h;hole_labels]
    };
    let mut i=0;
    while i<states.len(){
        for j in 0..=i{
            for (l,r) in [(i,j),(j,i)]{
                let sum=combine(states[l],states[r],&norm);
                let Some(k)=intern(sum,&mut states,&mut ids,&mut delta,max_states) else{return Ok(None);};
                delta[l][r]=k;
            }
        }
        i+=1;
    }
    let accept=states.iter().map(|s|s.1!=0).collect();
    let a=SymbolicAlgebra{algebra:Automaton{leaf:s,delta,accept},hole_states:holes};
    a.validate()?;
    Ok(Some(a))
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct CompositionalAudit{
    pub states:usize,pub root_triples:usize,pub contextual_pairs:usize,
    pub forward_crossings:usize,pub backward_crossings:usize,pub unsafe_accepting:usize,
}
/// Exact finite audit on the entire realized summary algebra, not bounded
/// concrete tree enumeration. A successful audit proves two-sided invariance.
pub fn audit_compositional(max_states:usize)->Result<Option<CompositionalAudit>,Error>{
    let Some(a)=compositional_algebra(1,max_states)? else{return Ok(None);};
    let n=a.algebra.accept.len();
    let p=a.step_pairs()?;
    let u=a.unsafe_states()?;
    let mut report=CompositionalAudit{
        states:n,root_triples:n.checked_mul(n).and_then(|v|v.checked_mul(n)).ok_or(Error::SizeOverflow)?,
        contextual_pairs:0,forward_crossings:0,backward_crossings:0,unsafe_accepting:0,
    };
    for i in 0..n{
        if u[i]&&a.algebra.accept[i]{report.unsafe_accepting+=1;}
        for j in 0..n{if p[i][j]{
            report.contextual_pairs+=1;
            match (a.algebra.accept[i],a.algebra.accept[j]){
                (true,false)=>report.forward_crossings+=1,
                (false,true)=>report.backward_crossings+=1,
                _=>{}
            }
        }}
    }
    Ok(Some(report))
}
#[cfg(test)]
mod compositional_audit_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn exact_reachable_algebra_and_bidirectional_invariance(){
        let report=audit_compositional(100).unwrap().unwrap();
        assert_eq!(report,CompositionalAudit{states:51,root_triples:132651,
            contextual_pairs:35,forward_crossings:0,backward_crossings:0,unsafe_accepting:0});
        assert_eq!(audit_compositional(50),Ok(None));
    }
    #[test] fn materialized_recognizer_matches_direct_classifier(){
        let a=compositional_algebra(2,100).unwrap().unwrap();
        assert_eq!(a.protection_kernel().unwrap(),a.algebra.accept);
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![S,Hole(0),Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        for n in 1..=5{for t in trees(n){
            assert_eq!(a.algebra.accept[a.eval(&t).unwrap()],compositional_protection(&t));
        }}
    }
}

/** Minimize the realized deterministic compositional algebra by contextual
    distinguishability: refine acceptance classes by all left and right
    application contexts until the partition is a congruence. */
pub fn minimal_compositional_algebra(max_states:usize)->Result<Option<SymbolicAlgebra>,Error>{
    use std::collections::HashMap;
    let Some(a)=compositional_algebra(1,max_states)? else{return Ok(None);};
    let n=a.algebra.accept.len();
    let mut part=a.algebra.accept.iter().map(|&b|usize::from(b)).collect::<Vec<_>>();
    loop{
        let mut ids:HashMap<Vec<usize>,usize>=HashMap::new();
        let mut next=Vec::with_capacity(n);
        for i in 0..n{
            let mut sig=vec![part[i]];
            sig.extend((0..n).map(|j|part[a.algebra.delta[i][j]]));
            sig.extend((0..n).map(|j|part[a.algebra.delta[j][i]]));
            let id=ids.len();
            next.push(*ids.entry(sig).or_insert(id));
        }
        let stable=next.iter().enumerate().all(|(i,&p)|
            (0..n).all(|j|(p==next[j])==(part[i]==part[j])));
        part=next;
        if stable{break;}
    }
    let k=part.iter().copied().max().ok_or(Error::InvalidAutomaton)?+1;
    let mut reps=vec![usize::MAX;k];
    for i in 0..n{if reps[part[i]]==usize::MAX{reps[part[i]]=i;}}
    let delta=reps.iter().map(|&i|reps.iter().map(|&j|part[a.algebra.delta[i][j]]).collect()).collect();
    let accept=reps.iter().map(|&i|a.algebra.accept[i]).collect();
    let q=SymbolicAlgebra{algebra:Automaton{leaf:part[a.algebra.leaf],delta,accept},
        hole_states:a.hole_states.iter().map(|&i|part[i]).collect()};
    q.validate()?;
    // Independently check the quotient map is an acceptance-preserving homomorphism.
    for i in 0..n{
        if a.algebra.accept[i]!=q.algebra.accept[part[i]]{return Err(Error::InvalidAutomaton);}
        for j in 0..n{
            if part[a.algebra.delta[i][j]]!=q.algebra.delta[part[i]][part[j]]{
                return Err(Error::InvalidAutomaton);
            }
        }
    }
    Ok(Some(q))
}
#[cfg(test)]
mod compositional_minimization_tests{
    use super::*;
    #[test] fn minimal_nineteen_state_quotient_satisfies_s_identity(){
        let q=minimal_compositional_algebra(100).unwrap().unwrap();
        let d=|x:usize,y:usize|q.algebra.delta[x][y];let s=q.algebra.leaf;
        let n=q.algebra.accept.len();
        assert_eq!(n,19);
        assert_eq!(q.algebra.accept.iter().filter(|&&v|!v).count(),1);
        for x in 0..n{for y in 0..n{for z in 0..n{
            assert_eq!(d(d(d(s,x),y),z),d(d(x,z),d(y,z)));
        }}}
        assert_eq!(q.protection_kernel().unwrap(),q.algebra.accept);
    }
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub struct MarkUnionAudit {
    pub states:usize,
    pub transitions:usize,
    pub violations:usize,
}
/// Exhaustively audit C(t[A,B]) iff C(t[A,S]) and C(t[S,B]).
pub fn audit_mark_union(max_states:usize)->Result<Option<MarkUnionAudit>,Error>{
    use std::collections::HashSet;
    let Some(a)=minimal_compositional_algebra(100)? else{return Ok(None);};
    let s=a.algebra.leaf;let h=a.hole_states[0];let d=&a.algebra.delta;
    let mut states=vec![];
    let mut seen=HashSet::new();
    for t in [[s,s,s],[h,h,s],[h,s,h]]{
        if seen.insert(t){states.push(t);}
    }
    if states.len()>max_states{return Ok(None);}
    let mut i=0;
    while i<states.len(){
        for j in 0..=i{
            for (l,r) in [(i,j),(j,i)]{
                let x=states[l];let y=states[r];
                let t=[d[x[0]][y[0]],d[x[1]][y[1]],d[x[2]][y[2]]];
                if seen.insert(t){
                    if states.len()==max_states{return Ok(None);}
                    states.push(t);
                }
            }
        }
        i+=1;
    }
    let transitions=states.len().checked_mul(states.len()).ok_or(Error::SizeOverflow)?;
    let f=&a.algebra.accept;
    let violations=states.iter().filter(|t|f[t[0]]!=(f[t[1]]&&f[t[2]])).count();
    Ok(Some(MarkUnionAudit{states:states.len(),transitions,violations}))
}
/// Addresses of individual marked occurrences not certified by C after
/// erasing all other marks to S. An empty result certifies the full input
/// by the mark-union theorem. A nonempty result is NOT an exposure witness.
/// Evaluate unmarked subtrees once; propagate one finite context map per edge.
pub fn uncertified_mark_addresses(t:&Template)->Result<Vec<Vec<Side>>,Error>{
    let a=minimal_compositional_algebra(100)?.ok_or(Error::InvalidAutomaton)?;
    let d=&a.algebra.delta;let s=a.algebra.leaf;let h=a.hole_states[0];
    struct Annotated { q:usize,marked:bool,children:Option<Box<(Annotated,Annotated)>> }
    fn build(t:&Template,s:usize,d:&[Vec<usize>])->Annotated{
        match t{
            Template::S=>Annotated{q:s,marked:false,children:None},
            Template::Hole(_)=>Annotated{q:s,marked:true,children:None},
            Template::App(l,r)=>{
                let l=build(l,s,d);let r=build(r,s,d);
                Annotated{q:d[l.q][r.q],marked:false,children:Some(Box::new((l,r)))}
            }
        }
    }
    fn visit(t:&Annotated,c:&[usize],d:&[Vec<usize>],f:&[bool],h:usize,
             path:&mut Vec<Side>,out:&mut Vec<Vec<Side>>){
        if t.marked&&!f[c[h]]{out.push(path.clone());}
        if let Some(children)=&t.children{
            let (l,r)=children.as_ref();
            let cl=(0..c.len()).map(|q|c[d[q][r.q]]).collect::<Vec<_>>();
            let cr=(0..c.len()).map(|q|c[d[l.q][q]]).collect::<Vec<_>>();
            path.push(Side::L);visit(l,&cl,d,f,h,path,out);path.pop();
            path.push(Side::R);visit(r,&cr,d,f,h,path,out);path.pop();
        }
    }
    let root=build(t,s,d);let id=(0..d.len()).collect::<Vec<_>>();
    let mut out=vec![];
    visit(&root,&id,d,&a.algebra.accept,h,&mut vec![],&mut out);
    Ok(out)
}
#[cfg(test)]
mod mark_union_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn exact_union_audit(){
        assert_eq!(audit_mark_union(1000),Ok(Some(MarkUnionAudit{states:101,transitions:10201,violations:0})));
        assert_eq!(audit_mark_union(100),Ok(None));
    }
    #[test] fn independent_marks_locate_uncertified_occurrences(){
        let t=node(node(node(S,Hole(0)),S),node(S,Hole(0)));
        let addresses=uncertified_mark_addresses(&t).unwrap();
        assert!(addresses.contains(&vec![Side::L,Side::L,Side::R]));
        assert_eq!(addresses.is_empty(),compositional_protection(&t));
        assert_eq!(uncertified_mark_addresses(&node(node(S,Hole(1)),Hole(2))),Ok(vec![]));
    }
    #[test] fn independent_mark_diagnostic_agrees_with_combined_classifier(){
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![S,Hole(0),Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        // Keep this modest: the public diagnostic also constructs its finite algebra.
        for n in 1..=3{for t in trees(n){
            assert_eq!(uncertified_mark_addresses(&t).unwrap().is_empty(),compositional_protection(&t));
        }}
    }
}


/// Provenance DAG for pure-S complete development. Distinct initial leaves
/// receive distinct origin IDs; contractions duplicate IDs, not fresh ones.
/// All nodes are immutable, interned and shared. No equality restriction is
/// imposed on contextual rewriting: sharing here is only a representation of
/// the particular simultaneous complete-development schedule.
#[derive(Clone,Copy,Debug,Eq,PartialEq,Hash)]
enum OriginNode { Leaf(usize), App(usize,usize) }
struct OriginDag {
    nodes:Vec<OriginNode>,
    ids:std::collections::HashMap<OriginNode,usize>,
    cap:usize,
}
impl OriginDag{
    fn intern(&mut self,n:OriginNode)->Option<usize>{
        if let Some(&i)=self.ids.get(&n){return Some(i);}
        if self.nodes.len()>=self.cap{return None;}
        let i=self.nodes.len();self.nodes.push(n);self.ids.insert(n,i);Some(i)
    }
    fn load(&mut self,t:&Term,next:&mut usize)->Option<usize>{
        match t{
            Term::S=>{let i=*next;*next=next.checked_add(1)?;self.intern(OriginNode::Leaf(i))}
            Term::App(l,r)=>{let a=self.load(l,next)?;let b=self.load(r,next)?;self.intern(OriginNode::App(a,b))}
        }
    }
    fn args(&self,i:usize)->Option<(usize,usize,usize)>{
        if let OriginNode::App(l,z)=self.nodes[i]{
            if let OriginNode::App(ll,y)=self.nodes[l]{
                if let OriginNode::App(s,x)=self.nodes[ll]{
                    if matches!(self.nodes[s],OriginNode::Leaf(_)){return Some((x,y,z));}
                }
            }
        }
        None
    }
    fn develop(&mut self,i:usize,memo:&mut std::collections::HashMap<usize,usize>)->Option<usize>{
        if let Some(&v)=memo.get(&i){return Some(v);}
        let v=if let Some((x,y,z))=self.args(i){
            let x=self.develop(x,memo)?;let y=self.develop(y,memo)?;let z=self.develop(z,memo)?;
            let l=self.intern(OriginNode::App(x,z))?;
            let r=self.intern(OriginNode::App(y,z))?;
            self.intern(OriginNode::App(l,r))?
        }else{
            match self.nodes[i]{
                OriginNode::Leaf(_)=>i,
                OriginNode::App(l,r)=>{
                    let l=self.develop(l,memo)?;let r=self.develop(r,memo)?;
                    self.intern(OriginNode::App(l,r))?
                }
            }
        };
        memo.insert(i,v);Some(v)
    }
    /// Collect origin IDs of all leaves occurring as immediate left child
    /// in the unfolded tree. Visiting an interned node once is sufficient.
    fn exposed(&self,root:usize,out:&mut [bool]){
        let mut seen=HashSet::new();let mut todo=vec![root];
        while let Some(i)=todo.pop(){
            if !seen.insert(i){continue;}
            if let OriginNode::App(l,r)=self.nodes[i]{
                if let OriginNode::Leaf(k)=self.nodes[l]{out[k]=true;}
                todo.push(l);todo.push(r);
            }
        }
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct OriginExposure{
    /// Initial leaf positions in left-to-right order; true is witnessed exposure.
    pub exposed:Vec<bool>,
    pub rounds:usize,
    pub dag_nodes:usize,
    /// True iff every origin has exposed or a normal form was reached.
    /// Otherwise false entries are unknown, not safe.
    pub complete:bool,
}
/// Simultaneously semidecide exposure of every initial S leaf via one pure
/// development orbit. The node budget is cumulative; exhausted work returns
/// the last fully inspected round, never a false safety certificate.
pub fn origin_exposure(t:&Term,max_rounds:usize,max_nodes:usize)->Result<OriginExposure,Error>{
    let leaves=t.leaves()?;
    let mut dag=OriginDag{nodes:vec![],ids:std::collections::HashMap::new(),cap:max_nodes};
    let mut seen=vec![false;leaves];let mut next=0;
    let Some(mut root)=dag.load(t,&mut next) else{
        return Ok(OriginExposure{exposed:seen,rounds:0,dag_nodes:dag.nodes.len(),complete:false});
    };
    let mut rounds=0;
    loop{
        dag.exposed(root,&mut seen);
        if seen.iter().all(|&v|v){
            return Ok(OriginExposure{exposed:seen,rounds,dag_nodes:dag.nodes.len(),complete:true});
        }
        if rounds==max_rounds{
            return Ok(OriginExposure{exposed:seen,rounds,dag_nodes:dag.nodes.len(),complete:false});
        }
        let Some(new)=dag.develop(root,&mut std::collections::HashMap::new()) else{
            return Ok(OriginExposure{exposed:seen,rounds,dag_nodes:dag.nodes.len(),complete:false});
        };
        if new==root{
            // No cycles in pure-S rewriting; a complete development that
            // contracts any redex cannot return the same unfolded term.
            return Ok(OriginExposure{exposed:seen,rounds,dag_nodes:dag.nodes.len(),complete:true});
        }
        root=new;rounds+=1;
    }
}
#[cfg(test)]
mod origin_exposure_tests{
    use super::*;
    fn trees(n:usize)->Vec<Term>{
        if n==1{return vec![Term::S];}
        let mut out=vec![];
        for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(app(l.clone(),r));}}}
        out
    }
    fn mark(t:&Term,k:usize,next:&mut usize)->Template{
        match t{
            Term::S=>{let i=*next;*next+=1;if i==k{Template::Hole(0)}else{Template::S}}
            Term::App(l,r)=>node(mark(l,k,next),mark(r,k,next)),
        }
    }
    #[test] fn provenance_agrees_with_independent_symbolic_developments(){
        for n in 1..=7{for t in trees(n){
            let all=origin_exposure(&t,8,20000).unwrap();
            for k in 0..n{
                let marked=mark(&t,k,&mut 0);
                let v=exposure_trace(&marked,8,20000).unwrap();
                if matches!(v,Exposure::Unsafe(_)){assert!(all.exposed[k],"{t:?}, {k}");}
                if all.exposed[k]{assert!(!matches!(v,Exposure::SafeNormal(_)));}
                if all.complete&&!all.exposed[k]{assert!(!matches!(v,Exposure::Unsafe(_)));}
            }
        }}
    }
    #[test] fn duplication_retains_origin_identity(){
        let s=Term::S;
        let t=app(app(app(s.clone(),s.clone()),s.clone()),s);
        let all=origin_exposure(&t,8,100).unwrap();
        assert_eq!(all.exposed,vec![true,true,true,false]);
        assert!(all.complete);
        assert!(!origin_exposure(&t,8,1).unwrap().complete);
    }
}


/// Waldmann Q: pure S terms containing a subterm S x y.
/// Equivalently, a pure term contains an application with an application
/// as its left child. Q is forward invariant under contextual reduction.
fn contains_pre_redex(t:&Term)->bool{
    match t{
        Term::S=>false,
        Term::App(l,r)=>matches!(l.as_ref(),Term::App(_, _))||
            contains_pre_redex(l)||contains_pre_redex(r),
    }
}
/// QQQ is a left-associated application of three members of Q.
/// Waldmann's criterion is prior art; the outer-argument shielding
/// application is the additional observation used here.
pub fn qqq(t:&Term)->bool{
    if let Term::App(l,c)=t{
        if let Term::App(a,b)=l.as_ref(){
            return contains_pre_redex(a)&&contains_pre_redex(b)&&contains_pre_redex(c);
        }
    }
    false
}
/// An outer inert hole after a pure QQQ prefix can never be consumed.
/// This syntactic sufficient certificate applies without following an orbit.
pub fn qqq_shield(t:&Template)->bool{
    fn pure(t:&Template)->bool{
        match t{Template::S=>true,Template::Hole(_)=>false,
            Template::App(l,r)=>pure(l)&&pure(r)}
    }
    if let Template::App(l,r)=t{
        return matches!(r.as_ref(),Template::Hole(_))&&pure(l)&&qqq(&l.erase());
    }
    false
}
/// Sound predecessor certificate: reach a QQQ-shielded template by a
/// bounded leftmost-outermost symbolic trace. Confluence and persistence
/// imply the initial term is also safe. False is inconclusive.
pub fn reaches_qqq_shield(start:&Template,max_steps:usize,cap:usize)->Result<bool,Error>{
    let mut t=start.clone();
    for i in 0..=max_steps{
        if qqq_shield(&t){return Ok(true);}
        if !t.protected()||i==max_steps{return Ok(false);}
        let Some(p)=t.redexes().into_iter().next() else{return Ok(false);};
        t=match t.contract(&p,cap){Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(false),Err(e)=>return Err(e)};
    }
    Ok(false)
}
#[cfg(test)]
mod qqq_shield_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn direct_counterexample_to_compositional_completeness(){
        let a=node(node(S,S),S);
        let t=node(node(node(a.clone(),a.clone()),a),Hole(0));
        assert!(qqq_shield(&t));
        assert!(!compositional_protection(&t));
        assert_eq!(t.leaves(),Ok(10));
        for p in t.redexes(){assert!(qqq_shield(&t.contract(&p,1000).unwrap()));}
    }
    #[test] fn nine_leaf_predecessor_counterexample(){
        let a=node(node(S,S),S);
        let t=node(node(node(node(S,a.clone()),S),a),Hole(0));
        assert_eq!(t.leaves(),Ok(9));
        assert!(!compositional_protection(&t));
        assert!(!qqq_shield(&t));
        assert_eq!(reaches_qqq_shield(&t,0,100),Ok(false));
        assert_eq!(reaches_qqq_shield(&t,1,100),Ok(true));
    }
    #[test] fn qqq_closed_under_all_small_contextual_reductions(){
        fn trees(n:usize)->Vec<Term>{
            if n==1{return vec![Term::S];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(app(l.clone(),r));}}}
            out
        }
        for n in 1..=10{for t in trees(n){
            if contains_pre_redex(&t){
                for p in t.redexes(super::super::Order::LeftOuter){
                    let u=t.contract(&p,1000).unwrap();
                    assert!(contains_pre_redex(&u));
                    if qqq(&t){assert!(qqq(&u),"{t:?} -> {u:?}");}
                }
            }
        }}
    }
}


/// Finite pure head-divergence certificate: retain Q membership, the
/// first three Q flags along the left spine, whether the two children
/// belong to Q, and whether a QQQ prefix occurs along the left spine.
/// Accept the maximal forward-closed union excluding head arity < 3.
pub fn head_shield_algebra()->Result<Automaton,Error>{
    use std::collections::HashMap;
    // (Q, first-three arity, first-three Q bitmask, QQ, QQQ-prefix)
    type Head=(bool,u8,u8,bool,bool);
    let mut states:Vec<Head>=vec![];
    let mut ids:HashMap<Head,usize>=HashMap::new();
    let mut delta:Vec<Vec<usize>>=vec![];
    fn intern(t:Head,states:&mut Vec<Head>,ids:&mut HashMap<Head,usize>,
              delta:&mut Vec<Vec<usize>>)->usize{
        if let Some(&i)=ids.get(&t){return i;}
        let i=states.len();states.push(t);ids.insert(t,i);
        for row in delta.iter_mut(){row.push(usize::MAX);}
        delta.push(vec![usize::MAX;i+1]);i
    }
    let s=intern((false,0,0,false,false),&mut states,&mut ids,&mut delta);
    let mut i=0;
    while i<states.len(){
        for j in 0..=i{
            for (l,r) in [(i,j),(j,i)]{
                let (q,n,m,qq,p)=states[l];let rq=states[r].0;
                let (len,bits)=if n<3{(n+1,m|((rq as u8)<<n))}else{(n,m)};
                let t=(n>0||q||rq,len,bits,q&&rq,p||(qq&&rq));
                let k=intern(t,&mut states,&mut ids,&mut delta);delta[l][r]=k;
            }
        }
        i+=1;
    }
    let n=states.len();
    let mut a=Automaton{leaf:s,delta,accept:vec![false;n]};
    let pairs=a.s_step_pairs()?;
    let mut bad=states.iter().map(|s|s.1<3).collect::<Vec<_>>();
    let mut todo=VecDeque::from_iter((0..n).filter(|&i|bad[i]));
    while let Some(b)=todo.pop_front(){
        for p in 0..n{if pairs[p][b]&&!bad[p]{bad[p]=true;todo.push_back(p);}}
    }
    a.accept=bad.into_iter().map(|b|!b).collect();
    Ok(a)
}
/// Extend C by allowing arbitrary applications whose left operand is
/// certified and whose pure erasure belongs to the head-shield kernel.
/// The right operand must also be certified. Such a boundary cannot
/// contract. All the finite-protected-skeleton substitutions of C remain.
pub struct HeadShieldProtection { head:Automaton, norm:Automaton }
impl HeadShieldProtection{
    pub fn new()->Result<Self,Error>{
        Ok(Self{head:head_shield_algebra()?,norm:normalization_automaton()})
    }
    pub fn certifies(&self,t:&Template)->bool{
        fn go(t:&Template,h:&Automaton,a:&Automaton)->(bool,u64,usize){
            match t{
                Template::S=>(true,(1u64<<a.leaf)|(1u64<<30),h.leaf),
                Template::Hole(_)=>(false,1u64<<30,h.leaf),
                Template::App(l,r)=>{
                    let (lp,lm,lh)=go(l,h,a);let (rp,rm,rh)=go(r,h,a);
                    let mut mask=0u64;
                    for x in 0..38{if lm&(1u64<<x)!=0{
                        for y in 0..38{if rm&(1u64<<y)!=0{
                            let q=a.delta[x][y];if a.accept[q]{mask|=1u64<<q;}
                        }}
                    }}
                    let pure=lp&&rp;
                    if pure||mask!=0||(lm!=0&&rm!=0&&h.accept[lh]){mask|=1u64<<30;}
                    (pure,mask,h.delta[lh][rh])
                }
            }
        }
        go(t,&self.head,&self.norm).1!=0
    }
}
#[cfg(test)]
mod head_shield_algebra_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn exact_head_kernel_audit(){
        let a=head_shield_algebra().unwrap();
        assert_eq!(a.accept.len(),37);
        assert_eq!(a.accept.iter().filter(|&&b|b).count(),18);
        assert_eq!(a.s_step_pairs().unwrap().iter().flatten().filter(|&&b|b).count(),239);
        assert!(a.s_forward_closed().unwrap());
    }
    #[test] fn shield_accepts_both_prior_counterexamples_without_rewriting(){
        let c=HeadShieldProtection::new().unwrap();
        let a=node(node(S,S),S);
        let direct=node(node(node(a.clone(),a.clone()),a.clone()),Hole(0));
        let predecessor=node(node(node(node(S,a.clone()),S),a),Hole(0));
        for t in [direct,predecessor]{
            assert!(!compositional_protection(&t));assert!(c.certifies(&t));
            for p in t.redexes(){assert!(c.certifies(&t.contract(&p,1000).unwrap()));}
        }
    }
    #[test] fn shield_composes_with_active_duplication(){
        let c=HeadShieldProtection::new().unwrap();
        let a=node(node(S,S),S);
        let z=node(node(node(a.clone(),a.clone()),a),Hole(0));
        let t=node(node(node(S,S),S),z);
        assert!(c.certifies(&t));assert!(!compositional_protection(&t));
        for p in t.redexes(){assert!(c.certifies(&t.contract(&p,1000).unwrap()));}
        assert!(!c.certifies(&node(Hole(0),S)));
    }
}


/// Contract the unique head redex, if there is one, without reducing
/// arguments. Return the address of the minimal three-argument prefix.
fn symbolic_head_address(t:&Template)->Option<Vec<Side>>{
    let mut cur=t;let mut addr=vec![];
    loop{
        if cur.root_args().is_some(){return Some(addr);}
        match cur{Template::App(l,_)=>{cur=l;addr.push(Side::L);},_=>return None}
    }
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum HeadProtection {
    Certified{steps:usize,witness:Template},
    Unsafe{steps:usize,witness:Template},
    Unknown,
}
impl HeadShieldProtection{
    /// Sound backwards closure on a bounded head path: a reachable
    /// certified term implies safety of its predecessor by confluence
    /// and persistence of exposure. A stalled head path is inconclusive.
    pub fn head_predecessor(&self,start:&Template,max_steps:usize,cap:usize)->Result<HeadProtection,Error>{
        let mut t=start.clone();
        for steps in 0..=max_steps{
            if !t.protected(){return Ok(HeadProtection::Unsafe{steps,witness:t});}
            if self.certifies(&t){return Ok(HeadProtection::Certified{steps,witness:t});}
            if steps==max_steps{return Ok(HeadProtection::Unknown);}
            let Some(p)=symbolic_head_address(&t) else{return Ok(HeadProtection::Unknown);};
            t=match t.contract(&p,cap){Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(HeadProtection::Unknown),Err(e)=>return Err(e)};
        }
        Ok(HeadProtection::Unknown)
    }
}

/// Exact states of the one-step contextual successors of a particular
/// symbolic tree, not the existential state-pair graph of all trees.
/// The root contribution uses the concrete three argument states.
impl SymbolicAlgebra{
    pub fn one_step_states(&self,t:&Template)->Result<Vec<bool>,Error>{
        let n=self.validate()?;
        // Summary holds original state, successor states, and the first
        // two arguments on a left spine headed by S, when applicable.
        struct Summary{q:usize,next:Vec<bool>,spine:Option<Vec<usize>>}
        fn go(a:&SymbolicAlgebra,t:&Template,n:usize)->Result<Summary,Error>{
            let d=&a.algebra.delta;
            match t{
                Template::S=>Ok(Summary{q:a.algebra.leaf,next:vec![false;n],spine:Some(vec![])}),
                Template::Hole(i)=>Ok(Summary{q:*a.hole_states.get(*i).ok_or(Error::InvalidAutomaton)?,
                    next:vec![false;n],spine:None}),
                Template::App(l,r)=>{
                    let l=go(a,l,n)?;let r=go(a,r,n)?;
                    let mut next=vec![false;n];
                    for i in 0..n{
                        if l.next[i]{next[d[i][r.q]]=true;}
                        if r.next[i]{next[d[l.q][i]]=true;}
                    }
                    let spine=match l.spine{
                        Some(mut v) if v.len()<2=>{v.push(r.q);Some(v)}
                        Some(v)=>{
                            next[d[d[v[0]][r.q]][d[v[1]][r.q]]]=true;
                            None
                        }
                        None=>None,
                    };
                    Ok(Summary{q:d[l.q][r.q],next,spine})
                }
            }
        }
        Ok(go(self,t,n)?.next)
    }
}
#[cfg(test)]
mod head_predecessor_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn remaining_two_nine_leaf_cases_have_certified_head_descendants(){
        let c=HeadShieldProtection::new().unwrap();
        let b=node(S,S);
        let a=node(b.clone(),S);
        let p=node(node(node(a,b.clone()),S),b.clone());
        let q=node(node(node(node(node(S,b.clone()),S),S),S),b);
        for (t,steps) in [(node(p,Hole(0)),10),(node(q,Hole(0)),11)]{
            assert_eq!(t.leaves(),Ok(9));assert!(!c.certifies(&t));
            assert_eq!(c.head_predecessor(&t,steps-1,1000),Ok(HeadProtection::Unknown));
            match c.head_predecessor(&t,steps,1000).unwrap(){
                HeadProtection::Certified{steps:k,witness}=>{
                    assert_eq!(k,steps);assert_eq!(witness.leaves(),Ok(52));assert!(c.certifies(&witness));
                }
                other=>panic!("unexpected {other:?}"),
            }
        }
    }
    #[test] fn exact_one_step_summary_matches_concrete_successor_states(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![
            vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false;3]},hole_states:vec![1,2]};
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![S,Hole(0),Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        for n in 1..=5{for t in trees(n){
            let mut expected=vec![false;3];
            for p in t.redexes(){
                let u=t.contract(&p,1000).unwrap();expected[a.eval(&u).unwrap()]=true;
            }
            assert_eq!(a.one_step_states(&t),Ok(expected));
        }}
    }
}


/// Exhaustive reachable-state closure with an explicit state budget.
/// None means construction exhausted its budget, not language emptiness.
fn materialize_symbolic<T:Clone+Eq+std::hash::Hash>(
    constants:Vec<T>,cap:usize,combine:impl Fn(&T,&T)->T,
    accepts:impl Fn(&T)->bool,
)->Result<Option<SymbolicAlgebra>,Error>{
    use std::collections::HashMap;
    fn intern<T:Clone+Eq+std::hash::Hash>(t:T,cap:usize,states:&mut Vec<T>,
        ids:&mut HashMap<T,usize>,delta:&mut Vec<Vec<usize>>)->Option<usize>{
        if let Some(&i)=ids.get(&t){return Some(i);}
        if states.len()>=cap{return None;}
        let i=states.len();ids.insert(t.clone(),i);states.push(t);
        for row in delta.iter_mut(){row.push(usize::MAX);}
        delta.push(vec![usize::MAX;i+1]);Some(i)
    }
    let mut states=vec![];let mut ids=HashMap::new();let mut delta=vec![];
    let mut cs=vec![];
    for t in constants{
        let Some(i)=intern(t,cap,&mut states,&mut ids,&mut delta) else{return Ok(None);};
        cs.push(i);
    }
    let mut i=0;
    while i<states.len(){
        for j in 0..=i{
            for (l,r) in [(i,j),(j,i)]{
                let t=combine(&states[l],&states[r]);
                let Some(k)=intern(t,cap,&mut states,&mut ids,&mut delta) else{return Ok(None);};
                delta[l][r]=k;
            }
        }
        i+=1;
    }
    let leaf=*cs.first().ok_or(Error::InvalidAutomaton)?;
    let accept=states.iter().map(accepts).collect();
    let a=SymbolicAlgebra{algebra:Automaton{leaf,delta,accept},hole_states:cs[1..].to_vec()};
    a.validate()?;Ok(Some(a))
}
impl HeadShieldProtection{
    /// Explicit reachable bottom-up automaton for G (W2-S).
    pub fn materialize(&self,hole_labels:usize,cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
        let h=&self.head;let a=&self.norm;
        let mut constants=vec![(true,(1u64<<a.leaf)|(1u64<<30),h.leaf)];
        constants.extend(std::iter::repeat((false,1u64<<30,h.leaf)).take(hole_labels));
        materialize_symbolic(constants,cap,|&(lp,lm,lh),&(rp,rm,rh)|{
            let mut mask=0u64;
            for x in 0..38{if lm&(1u64<<x)!=0{
                for y in 0..38{if rm&(1u64<<y)!=0{
                    let q=a.delta[x][y];if a.accept[q]{mask|=1u64<<q;}
                }}
            }}
            let pure=lp&&rp;
            if pure||mask!=0||(lm!=0&&rm!=0&&h.accept[lh]){mask|=1u64<<30;}
            (pure,mask,h.delta[lh][rh])
        },|t|t.1!=0)
    }
}
impl SymbolicAlgebra{
    /// Exact Pre(L) or L union Pre(L), with a cap on reachable summaries.
    /// Every summary retains the current state, exact one-step successor
    /// states and the actual short S-headed spine. No abstract path lifting.
    pub fn preimage(&self,include_zero:bool,cap:usize)->Result<Option<Self>,Error>{
        let n=self.validate()?;let d=&self.algebra.delta;let f=&self.algebra.accept;
        type Summary=(usize,Vec<bool>,Option<Vec<usize>>);
        let mut constants:Vec<Summary>=vec![(self.algebra.leaf,vec![false;n],Some(vec![]))];
        constants.extend(self.hole_states.iter().map(|&q|(q,vec![false;n],None)));
        materialize_symbolic(constants,cap,|l,r|{
            let mut next=vec![false;n];
            for i in 0..n{
                if l.1[i]{next[d[i][r.0]]=true;}
                if r.1[i]{next[d[l.0][i]]=true;}
            }
            let spine=match &l.2{
                Some(v) if v.len()<2=>{let mut v=v.clone();v.push(r.0);Some(v)}
                Some(v)=>{next[d[d[v[0]][r.0]][d[v[1]][r.0]]]=true;None}
                None=>None,
            };
            (d[l.0][r.0],next,spine)
        },|t| (include_zero&&f[t.0])||t.1.iter().zip(f).any(|(&x,&y)|x&&y))
    }
    /// Acceptance-preserving congruence quotient. For a realized algebra,
    /// this is the minimal deterministic recognizing algebra.
    pub fn quotient(&self)->Result<Self,Error>{
        use std::collections::HashMap;
        let n=self.validate()?;let a=&self.algebra;
        let mut part=a.accept.iter().map(|&b|usize::from(b)).collect::<Vec<_>>();
        loop{
            let mut ids=HashMap::new();let mut next=Vec::with_capacity(n);
            for i in 0..n{
                let mut sig=vec![part[i]];
                sig.extend((0..n).map(|j|part[a.delta[i][j]]));
                sig.extend((0..n).map(|j|part[a.delta[j][i]]));
                let id=ids.len();next.push(*ids.entry(sig).or_insert(id));
            }
            let stable=next.iter().enumerate().all(|(i,&p)|(0..n).all(|j|
                (p==next[j])==(part[i]==part[j])));
            part=next;if stable{break;}
        }
        let k=part.iter().copied().max().ok_or(Error::InvalidAutomaton)?+1;
        let mut reps=vec![usize::MAX;k];
        for i in 0..n{if reps[part[i]]==usize::MAX{reps[part[i]]=i;}}
        let q=Self{algebra:Automaton{
            leaf:part[a.leaf],accept:reps.iter().map(|&i|a.accept[i]).collect(),
            delta:reps.iter().map(|&i|reps.iter().map(|&j|part[a.delta[i][j]]).collect()).collect()},
            hole_states:self.hole_states.iter().map(|&i|part[i]).collect()};
        q.validate()?;
        for i in 0..n{
            if a.accept[i]!=q.algebra.accept[part[i]]{return Err(Error::InvalidAutomaton);}
            for j in 0..n{
                if part[a.delta[i][j]]!=q.algebra.delta[part[i]][part[j]]{return Err(Error::InvalidAutomaton);}
            }
        }
        Ok(q)
    }
    /// Exact L union Pre(L)=L test, not an approximation from a bounded
    /// sample of trees. A rejecting-to-accepting pair has a concrete witness.
    pub fn backward_closed(&self)->Result<bool,Error>{
        let p=self.step_pairs()?;let f=&self.algebra.accept;
        Ok(!p.iter().enumerate().any(|(i,row)|!f[i]&&row.iter().enumerate()
            .any(|(j,&b)|b&&f[j])))
    }
}
#[cfg(test)]
mod materialized_preimage_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn head_shield_and_first_preimage_counts(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap();
        assert_eq!(g.algebra.accept.len(),225);
        assert_eq!(g.algebra.accept.iter().filter(|&&x|x).count(),189);
        let q=g.quotient().unwrap();
        assert_eq!(q.algebra.accept.len(),26);
        assert!(!q.backward_closed().unwrap());
        let p=q.preimage(true,1500).unwrap().unwrap();
        assert_eq!(p.algebra.accept.len(),1379);
        assert_eq!(p.algebra.accept.iter().filter(|&&x|x).count(),1277);
        let p=p.quotient().unwrap();
        assert_eq!(p.algebra.accept.len(),57);
        assert!(p.preimage(true,1500).unwrap().is_none());
    }
    #[test] fn materialized_exact_and_reflexive_preimages(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![
            vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]},hole_states:vec![1,2]};
        let p=a.preimage(false,5000).unwrap().unwrap();
        let r=a.preimage(true,5000).unwrap().unwrap();
        let m=r.quotient().unwrap();
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![S,Hole(0),Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        for n in 1..=5{for t in trees(n){
            let hit=t.redexes().iter().any(|p|a.algebra.accept[a.eval(&t.contract(p,1000).unwrap()).unwrap()]);
            let zero=a.algebra.accept[a.eval(&t).unwrap()];
            assert_eq!(p.algebra.accept[p.eval(&t).unwrap()],hit);
            assert_eq!(r.algebra.accept[r.eval(&t).unwrap()],hit||zero);
            assert_eq!(m.algebra.accept[m.eval(&t).unwrap()],hit||zero);
        }}
        assert!(a.preimage(true,1).unwrap().is_none());
    }
}


impl SymbolicAlgebra {
    /// Contextual implication: i <= j iff every realized one-hole context
    /// accepting i also accepts j. Computed as the greatest compatible
    /// relation contained in acceptance implication.
    pub fn contextual_preorder(&self)->Result<Vec<Vec<bool>>,Error>{
        let n=self.validate()?;let d=&self.algebra.delta;let f=&self.algebra.accept;
        let live=self.realized()?;
        let mut le=(0..n).map(|i|(0..n).map(|j|!f[i]||f[j]).collect::<Vec<_>>()).collect::<Vec<_>>();
        loop{
            let mut changed=false;
            for i in 0..n{for j in 0..n{
                if le[i][j]&&(0..n).any(|r|live[r]&&
                    (!le[d[i][r]][d[j][r]]||!le[d[r][i]][d[r][j]])){
                    le[i][j]=false;changed=true;
                }
            }}
            if !changed{return Ok(le);}
        }
    }
    /// Exact reflexive preimage language with dominance-compressed successor
    /// summaries. A dominated state can be discarded because every
    /// application context preserves contextual implication. Original states
    /// and the syntactic head spine are retained separately.
    pub fn compressed_reflexive_preimage(&self,cap:usize)->Result<Option<Self>,Error>{
        let n=self.validate()?;let d=&self.algebra.delta;let f=&self.algebra.accept;
        let le=self.contextual_preorder()?;
        type Summary=(usize,Vec<usize>,Option<Vec<usize>>);
        let mut constants:Vec<Summary>=vec![(self.algebra.leaf,vec![self.algebra.leaf],Some(vec![]))];
        constants.extend(self.hole_states.iter().map(|&q|(q,vec![q],None)));
        materialize_symbolic(constants,cap,|l,r|{
            let q=d[l.0][r.0];
            let mut next=vec![q];
            next.extend(l.1.iter().map(|&x|d[x][r.0]));
            next.extend(r.1.iter().map(|&x|d[l.0][x]));
            let spine=match &l.2{
                Some(v) if v.len()<2=>{let mut v=v.clone();v.push(r.0);Some(v)}
                Some(v)=>{next.push(d[d[v[0]][r.0]][d[v[1]][r.0]]);None}
                None=>None,
            };
            next.sort_unstable();next.dedup();
            let maximal=next.iter().copied().filter(|&i|!next.iter().copied().any(|j|
                i!=j&&le[i][j]&&(!le[j][i]||j<i))).collect();
            (q,maximal,spine)
        },|t|t.1.iter().any(|&i|f[i]))
    }
    /// Number of exact contextual state pairs crossing from rejection to
    /// acceptance. Positive means the reflexive preimage is strictly larger.
    pub fn backward_crossings(&self)->Result<usize,Error>{
        let p=self.step_pairs()?;let f=&self.algebra.accept;
        Ok(p.iter().enumerate().map(|(i,row)|if f[i]{0}else{
            row.iter().enumerate().filter(|&(j,&b)|b&&f[j]).count()
        }).sum())
    }
}
#[cfg(test)]
mod compressed_preimage_tests{
    use super::*;
    #[test] fn exact_backward_growth_with_dominance_compression(){
        let a=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        assert_eq!(a.algebra.accept.len(),26);
        let first=a.compressed_reflexive_preimage(4000).unwrap().unwrap();
        assert_eq!(first.algebra.accept.len(),776);
        let first=first.quotient().unwrap();
        assert_eq!(first.algebra.accept.len(),57);
        assert_eq!(first.backward_crossings(),Ok(5));
        let second=first.compressed_reflexive_preimage(4000).unwrap().unwrap();
        assert_eq!(second.algebra.accept.len(),3494);
        let second=second.quotient().unwrap();
        assert_eq!(second.algebra.accept.len(),166);
        assert_eq!(second.backward_crossings(),Ok(5));
    }
    #[test] fn preorder_is_compatible_and_preserves_acceptance(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![
            vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]},hole_states:vec![1,2]};
        let le=a.contextual_preorder().unwrap();
        for i in 0..3{
            assert!(le[i][i]);
            for j in 0..3{if le[i][j]{
                assert!(!a.algebra.accept[i]||a.algebra.accept[j]);
                for k in 0..3{
                    assert!(le[a.algebra.delta[i][k]][a.algebra.delta[j][k]]);
                    assert!(le[a.algebra.delta[k][i]][a.algebra.delta[k][j]]);
                    if le[j][k]{assert!(le[i][k]);}
                }
            }}
        }
        let full=a.preimage(true,5000).unwrap().unwrap();
        let compressed=a.compressed_reflexive_preimage(5000).unwrap().unwrap();
        fn trees(n:usize)->Vec<Template>{
            if n==1{return vec![Template::S,Template::Hole(0),Template::Hole(1)];}
            let mut out=vec![];
            for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(node(l.clone(),r));}}}
            out
        }
        for n in 1..=5{for t in trees(n){
            assert_eq!(full.algebra.accept[full.eval(&t).unwrap()],
                compressed.algebra.accept[compressed.eval(&t).unwrap()]);
        }}
    }
}


/// A one-step entry witness into G: ((S (S A)) (S (S A))) S H,
/// with A = S S S (applications left-associated).
pub fn delayed_protection_seed()->Template{
    use Template::{S,Hole};
    let a=node(node(S,S),S);
    let b=node(S,node(S,a));
    node(node(node(b.clone(),b),S),Hole(0))
}
/// n independent copies of the seed under permanently underapplied
/// S heads. Its minimum contextual reduction distance to G is exactly n.
/// Construction is linear in n; cap is an explicit initial leaf budget.
pub fn delayed_protection_family(n:usize,cap:usize)->Result<Template,Error>{
    let seed=delayed_protection_seed();
    let leaves=seed.leaves()?.checked_add(1).and_then(|v|v.checked_mul(n))
        .and_then(|v|v.checked_add(1)).ok_or(Error::SizeOverflow)?;
    if leaves>cap{return Err(Error::LeafLimit);}
    let mut t=Template::S;
    for _ in 0..n{t=node(node(Template::S,seed.clone()),t);}
    Ok(t)
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum EntryDistance { Exact(usize), NotWithinDepth, Budget }
impl HeadShieldProtection{
    /// Concrete BFS for minimum entry distance to G, with separate
    /// depth and resource limits. NotWithinDepth is exact only up to
    /// the stated depth, not a proof of nonreachability.
    pub fn entry_distance(&self,start:&Template,max_depth:usize,max_states:usize,
                          max_leaves:usize)->Result<EntryDistance,Error>{
        if max_states==0||start.leaves()?>max_leaves{return Ok(EntryDistance::Budget);}
        let mut seen=HashSet::from([start.clone()]);
        let mut queue=VecDeque::from([(start.clone(),0usize)]);
        while let Some((t,d))=queue.pop_front(){
            if self.certifies(&t){return Ok(EntryDistance::Exact(d));}
            if d==max_depth{continue;}
            for p in t.redexes(){
                let u=match t.contract(&p,max_leaves){
                    Ok(u)=>u,Err(Error::LeafLimit)=>return Ok(EntryDistance::Budget),
                    Err(e)=>return Err(e),
                };
                if !seen.contains(&u){
                    if seen.len()==max_states{return Ok(EntryDistance::Budget);}
                    seen.insert(u.clone());queue.push_back((u,d+1));
                }
            }
        }
        Ok(EntryDistance::NotWithinDepth)
    }
}
#[cfg(test)]
mod unbounded_entry_tests{
    use super::*;
    #[test] fn frozen_family_exact_distances(){
        let g=HeadShieldProtection::new().unwrap();
        let seed=delayed_protection_seed();
        assert!(!g.certifies(&seed));
        let ps=seed.redexes();
        assert_eq!(ps.len(),1);
        let next=seed.contract(&ps[0],1000).unwrap();
        assert!(g.certifies(&next));
        for n in 0..=5{
            let t=delayed_protection_family(n,1000).unwrap();
            assert_eq!(g.entry_distance(&t,n,10000,10000),Ok(EntryDistance::Exact(n)));
            if n>0{
                assert_eq!(g.entry_distance(&t,n-1,10000,10000),Ok(EntryDistance::NotWithinDepth));
            }
        }
    }
    #[test] fn entry_distance_budget_is_not_negative(){
        let g=HeadShieldProtection::new().unwrap();
        let t=delayed_protection_family(2,1000).unwrap();
        assert_eq!(g.entry_distance(&t,2,1,1000),Ok(EntryDistance::Budget));
        assert_eq!(delayed_protection_family(2,1),Err(Error::LeafLimit));
    }
}


impl SymbolicAlgebra {
    /// Least substitution-closed language generated by the accepted
    /// skeletons. Each cut proper subtree must already belong to the
    /// generated language; different occurrences may be filled independently.
    /// If the seed language is permanently protected, so is the result.
    /// The caller is responsible for establishing that premise.
    pub fn compositional_closure(&self,cap:usize)->Result<Option<Self>,Error>{
        self.validate()?;
        let d=&self.algebra.delta;let f=&self.algebra.accept;
        let le=self.contextual_preorder()?;
        let finish=|mut v:Vec<usize>|{
            // Membership is determined before permitting a self-cut.
            if v.iter().any(|&i|f[i]){v.extend(self.hole_states.iter().copied());}
            v.sort_unstable();v.dedup();
            v.iter().copied().filter(|&i|!v.iter().copied().any(|j|
                i!=j&&le[i][j]&&(!le[j][i]||j<i))).collect::<Vec<_>>()
        };
        let constants=std::iter::once(self.algebra.leaf).chain(self.hole_states.iter().copied())
            .map(|q|finish(vec![q])).collect();
        materialize_symbolic(constants,cap,|l,r|{
            let mut out=vec![];
            for &i in l{for &j in r{out.push(d[i][j]);}}
            finish(out)
        },|v|v.iter().any(|&i|f[i]))
    }
    /// Count exact accepting-to-rejecting contextual pairs.
    pub fn forward_crossings(&self)->Result<usize,Error>{
        let p=self.step_pairs()?;let f=&self.algebra.accept;
        Ok(p.iter().enumerate().map(|(i,row)|if !f[i]{0}else{
            row.iter().enumerate().filter(|&(j,&b)|b&&!f[j]).count()
        }).sum())
    }
    /// Verify that this language is a regular inductive safety certificate.
    pub fn is_protection_invariant(&self)->Result<bool,Error>{
        let u=self.unsafe_states()?;
        Ok(!u.iter().zip(&self.algebra.accept).any(|(&x,&y)|x&&y)
            &&self.forward_crossings()?==0)
    }
}
#[cfg(test)]
mod compositional_preimage_tests {
    use super::*;
    #[test] fn first_compositional_extension_is_small_and_inductive(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let p=g.compressed_reflexive_preimage(1000).unwrap().unwrap().quotient().unwrap();
        let c=p.compositional_closure(1000).unwrap().unwrap();
        assert_eq!(c.algebra.accept.len(),53);
        assert_eq!(c.algebra.accept.iter().filter(|&&x|x).count(),52);
        let c=c.quotient().unwrap();
        assert_eq!(c.algebra.accept.len(),52);
        assert_eq!(c.forward_crossings(),Ok(0));
        assert_eq!(c.backward_crossings(),Ok(17));
        assert_eq!(c.is_protection_invariant(),Ok(true));
        for n in 0..=12{
            let t=delayed_protection_family(n,10000).unwrap();
            assert_eq!(p.algebra.accept[p.eval(&t).unwrap()],n<=1);
            assert!(c.algebra.accept[c.eval(&t).unwrap()]);
        }
    }
    #[test] fn closure_cap_is_not_an_empty_language(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![vec![0,1],vec![1,1]],
            accept:vec![true,false]},hole_states:vec![1]};
        assert!(a.compositional_closure(0).unwrap().is_none());
    }
}


/// One bounded, exact alternating step: Comp(L union Pre(L)).
/// The caller must establish permanent protection of L. None means a
/// construction cap was reached; no partial language is returned.
impl SymbolicAlgebra {
    pub fn alternating_safety_extension(&self,cap:usize)->Result<Option<Self>,Error>{
        let Some(p)=self.compressed_reflexive_preimage(cap)? else{return Ok(None);};
        let p=p.quotient()?;
        let Some(c)=p.compositional_closure(cap)? else{return Ok(None);};
        Ok(Some(c.quotient()?))
    }
}
#[cfg(test)]
mod alternating_safety_tests{
    use super::*;
    #[test] fn second_alternating_extension_is_inductive_but_not_backward_closed(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let j=g.alternating_safety_extension(4000).unwrap().unwrap();
        assert_eq!(j.algebra.accept.len(),52);
        let p=j.compressed_reflexive_preimage(4000).unwrap().unwrap();
        assert_eq!(p.algebra.accept.len(),3058);
        let p=p.quotient().unwrap();
        assert_eq!(p.algebra.accept.len(),183);
        let c=p.compositional_closure(4000).unwrap().unwrap();
        assert_eq!(c.algebra.accept.len(),178);
        let j2=c.quotient().unwrap();
        assert_eq!(j2.algebra.accept.len(),168);
        assert_eq!(j2.algebra.accept.iter().filter(|&&b|b).count(),167);
        assert_eq!(j2.is_protection_invariant(),Ok(true));
        assert_eq!(j2.forward_crossings(),Ok(0));
        assert_eq!(j2.backward_crossings(),Ok(79));
        assert!(j2.alternating_safety_extension(1).unwrap().is_none());
    }
}


impl SymbolicAlgebra {
    /// Exact equivalence by saturating the reachable synchronous product.
    /// The two algebras must interpret the same finite constant alphabet.
    /// No bound on concrete term size is used.
    pub fn language_equivalent(&self,other:&Self)->Result<bool,Error>{
        self.validate()?;other.validate()?;
        if self.hole_states.len()!=other.hole_states.len(){return Err(Error::InvalidAutomaton);}
        let mut seen=HashSet::new();let mut states=vec![];
        let constants=std::iter::once((self.algebra.leaf,other.algebra.leaf))
            .chain(self.hole_states.iter().copied().zip(other.hole_states.iter().copied()));
        for p in constants{if seen.insert(p){states.push(p);}}
        let mut i=0;
        while i<states.len(){
            let (x,y)=states[i];
            if self.algebra.accept[x]!=other.algebra.accept[y]{return Ok(false);}
            for j in 0..=i{
                let (u,v)=states[j];
                for p in [(self.algebra.delta[x][u],other.algebra.delta[y][v]),
                          (self.algebra.delta[u][x],other.algebra.delta[v][y])]{
                    if seen.insert(p){states.push(p);}
                }
            }
            i+=1;
        }
        Ok(true)
    }
}
#[cfg(test)]
mod alternating_union_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn base_g_is_already_substitution_closed(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let c=g.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        assert_eq!(c.algebra.accept.len(),26);
        assert_eq!(g.language_equivalent(&c),Ok(true));
    }
    #[test] fn concrete_j2_j3_boundary(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let j1=g.alternating_safety_extension(4000).unwrap().unwrap();
        let j2=j1.alternating_safety_extension(4000).unwrap().unwrap();
        let b=node(S,S);let a=node(b.clone(),S);
        let prefix=node(node(S,b),S);
        let t=node(node(node(prefix,a),S),Hole(0));
        assert_eq!(t.leaves(),Ok(9));
        assert!(!j2.algebra.accept[j2.eval(&t).unwrap()]);
        let u=t.contract(&[Side::L,Side::L],1000).unwrap();
        assert!(j2.algebra.accept[j2.eval(&u).unwrap()]);
        assert_eq!(j1.language_equivalent(&j2),Ok(false));
    }
}


impl SymbolicAlgebra {
    /// Exact disjoint-mark union property for a one-hole alphabet.
    /// Three coordinates evaluate both groups, first only, second only.
    /// Returns None on a state cap, not an equivalence result.
    pub fn independent_mark_audit(&self,cap:usize)->Result<Option<MarkUnionAudit>,Error>{
        self.validate()?;
        if self.hole_states.len()!=1{return Err(Error::InvalidAutomaton);}
        let d=&self.algebra.delta;let f=&self.algebra.accept;
        let s=self.algebra.leaf;let h=self.hole_states[0];
        let mut states=vec![];let mut seen=HashSet::new();
        for p in [[s,s,s],[h,h,s],[h,s,h]]{
            if seen.insert(p){
                if states.len()==cap{return Ok(None);}
                states.push(p);
            }
        }
        let mut i=0;
        while i<states.len(){
            for j in 0..=i{
                for (l,r) in [(i,j),(j,i)]{
                    let a=states[l];let b=states[r];
                    let p=[d[a[0]][b[0]],d[a[1]][b[1]],d[a[2]][b[2]]];
                    if seen.insert(p){
                        if states.len()==cap{return Ok(None);}
                        states.push(p);
                    }
                }
            }
            i+=1;
        }
        let violations=states.iter().filter(|p|f[p[0]]!=(f[p[1]]&&f[p[2]])).count();
        let transitions=states.len().checked_mul(states.len()).ok_or(Error::SizeOverflow)?;
        Ok(Some(MarkUnionAudit{states:states.len(),transitions,violations}))
    }

    /// Recognize templates for which every one-occurrence marking of
    /// the erased tree belongs to the input language. Requires a single
    /// hole state. The input language need not itself be independent-mark.
    /// The unmarked case is accepted vacuously.
    pub fn all_single_markings(&self,cap:usize)->Result<Option<Self>,Error>{
        let n=self.validate()?;
        if self.hole_states.len()!=1{return Err(Error::InvalidAutomaton);}
        let d=&self.algebra.delta;let f=&self.algebra.accept;
        let s=self.algebra.leaf;let h=self.hole_states[0];
        let mut marked=vec![false;n];marked[h]=true;
        materialize_symbolic(vec![(s,vec![false;n]),(s,marked)],cap,|l,r|{
            let mut out=vec![false;n];
            for i in 0..n{
                if l.1[i]{out[d[i][r.0]]=true;}
                if r.1[i]{out[d[l.0][i]]=true;}
            }
            (d[l.0][r.0],out)
        },|v|v.1.iter().zip(f).all(|(&x,&y)|!x||y))
    }
}
#[cfg(test)]
mod unbounded_mark_tests{
    use super::*;
    #[test] fn head_shield_independent_marks_exact_audit(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let audit=g.independent_mark_audit(1000).unwrap().unwrap();
        assert_eq!(audit.states,136);
        assert_eq!(audit.transitions,18496);
        assert_eq!(audit.violations,0);
        assert_eq!(g.forward_crossings(),Ok(0));
        let a=g.all_single_markings(4000).unwrap().unwrap();
        assert_eq!(g.language_equivalent(&a),Ok(true));
    }
    #[test] fn single_marking_transform_handles_vacuous_and_multiple_marks(){
        let a=SymbolicAlgebra{algebra:Automaton{leaf:0,delta:vec![vec![0,1],vec![1,0]],
            accept:vec![true,false]},hole_states:vec![1]};
        let b=a.all_single_markings(100).unwrap().unwrap();
        let s=Template::S;let h=Template::Hole(0);
        assert!(b.algebra.accept[b.eval(&node(s.clone(),s)).unwrap()]);
        assert!(!b.algebra.accept[b.eval(&node(h.clone(),h)).unwrap()]);
        assert!(a.all_single_markings(0).unwrap().is_none());
    }
}


#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum OriginVerdict { Certified, Exposed, Unknown }
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct OriginClassification {
    pub origins:Vec<OriginVerdict>,
    pub rounds:usize,
    pub dag_nodes:usize,
}
/// Classify single-origin markings on one labeled pure development orbit.
/// Certified means a finite projection path enters the sound, inductive G
/// language; Exposed means a finite projection path reaches an applied hole.
/// Unknown is never a negative certificate. All node evaluations are cached.
pub fn classify_origins(t:&Term,max_rounds:usize,max_nodes:usize)
    ->Result<OriginClassification,Error>{
    let g=HeadShieldProtection::new()?.materialize(1,300)?
        .ok_or(Error::InvalidAutomaton)?.quotient()?;
    classify_origins_with(&g,t,max_rounds,max_nodes)
}
fn classify_origins_with(g:&SymbolicAlgebra,t:&Term,max_rounds:usize,max_nodes:usize)
    ->Result<OriginClassification,Error>{
    let n=t.leaves()?;
    let mut dag=OriginDag{nodes:vec![],ids:std::collections::HashMap::new(),cap:max_nodes};
    let mut verdict=vec![OriginVerdict::Unknown;n];
    let mut next=0;
    let Some(mut root)=dag.load(t,&mut next) else{
        return Ok(OriginClassification{origins:verdict,rounds:0,dag_nodes:dag.nodes.len()});
    };
    let mut vals:Vec<Vec<usize>>=vec![];
    let mut seen=vec![false;n];let mut rounds=0;
    loop{
        // Interned application children always precede their parent.
        while vals.len()<dag.nodes.len(){
            let i=vals.len();
            let v=match dag.nodes[i]{
                OriginNode::Leaf(k)=>{
                    let mut v=vec![g.algebra.leaf;n];v[k]=g.hole_states[0];v
                }
                OriginNode::App(l,r)=>(0..n).map(|k|g.algebra.delta[vals[l][k]][vals[r][k]]).collect()
            };
            vals.push(v);
        }
        dag.exposed(root,&mut seen);
        for k in 0..n{
            if verdict[k]==OriginVerdict::Unknown{
                if seen[k]{verdict[k]=OriginVerdict::Exposed;}
                else if g.algebra.accept[vals[root][k]]{verdict[k]=OriginVerdict::Certified;}
            }
        }
        if verdict.iter().all(|v|*v!=OriginVerdict::Unknown)||rounds==max_rounds{break;}
        let Some(new)=dag.develop(root,&mut std::collections::HashMap::new()) else{break;};
        if new==root{break;}
        root=new;rounds+=1;
    }
    Ok(OriginClassification{origins:verdict,rounds,dag_nodes:dag.nodes.len()})
}
#[cfg(test)]
mod simultaneous_origin_classification_tests{
    use super::*;
    #[test] fn exposed_and_certified_origins_on_normalizing_example(){
        let s=Term::S;
        let t=app(app(app(s.clone(),s.clone()),s.clone()),s);
        let r=classify_origins(&t,8,1000).unwrap();
        assert_eq!(r.origins,vec![OriginVerdict::Exposed,OriginVerdict::Exposed,
            OriginVerdict::Exposed,OriginVerdict::Certified]);
        assert_eq!(classify_origins(&t,8,1).unwrap().origins,vec![OriginVerdict::Unknown;4]);
    }
    #[test] fn nine_leaf_hard_case_resolved_on_shared_orbit(){
        let b=app(Term::S,Term::S);
        let a=app(b.clone(),Term::S);
        let t=app(app(app(app(a,b.clone()),Term::S),b),Term::S);
        let r=classify_origins(&t,40,12000).unwrap();
        assert_eq!(r.origins.len(),9);
        assert_eq!(r.origins[8],OriginVerdict::Certified);
        assert!(r.origins.iter().all(|v|*v!=OriginVerdict::Unknown));
    }
}


#[cfg(test)]
mod exhaustive_origin_frontier_tests {
    use super::*;
    // Deliberately opt-in: Catalan enumeration and divergent DAG development.
    // Run cargo test exhaustive_eleven_twelve_origin_frontier -- --ignored --nocapture.
    #[test]
    #[ignore = "exhaustive research campaign, not a routine unit test"]
    fn exhaustive_eleven_twelve_origin_frontier(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap()
            .unwrap().quotient().unwrap();
        let a=normalization_automaton();
        let mut trees=vec![vec![],vec![(Term::S,a.leaf)]];
        for n in 2..=12{
            let mut next=vec![];
            for i in 1..n{for (l,p) in &trees[i]{for (r,q) in &trees[n-i]{
                next.push((app(l.clone(),r.clone()),a.delta[*p][*q]));
            }}}
            trees.push(next);
            if n<11{continue;}
            let (mut divergent,mut exposed,mut certified,mut unknown)=(0,0,0,0);
            for (t,q) in &trees[n]{
                if a.accept[*q]{continue;}
                divergent+=1;
                let r=classify_origins_with(&g,t,40,12000).unwrap();
                for (origin,v) in r.origins.iter().enumerate(){
                    match v{
                        OriginVerdict::Exposed=>exposed+=1,
                        OriginVerdict::Certified=>certified+=1,
                        OriginVerdict::Unknown=>{
                            unknown+=1;
                            eprintln!("unknown n={n} origin={origin} rounds={} nodes={} tree={t:?}",
                                r.rounds,r.dag_nodes);
                        }
                    }
                }
            }
            let expected=if n==11{(6829,72772,2346,1)}else{(29288,337180,14271,5)};
            eprintln!("n={n} divergent={divergent} exposed={exposed} certified={certified} unknown={unknown}");
            assert_eq!((divergent,exposed,certified,unknown),expected);
        }
    }
}


/// The twelve-leaf F3 counterexample to completeness of Pre*(G).
/// D = S (S (S S S) S) (S H); F3 = (S (S S) S) D.
pub fn f3_seed()->Template{
    use Template::{S,Hole};
    let a=node(node(S,S),S);
    let p=node(node(S,a),S);
    let d=node(node(S,p),node(S,Hole(0)));
    node(node(node(S,node(S,S)),S),d)
}
#[cfg(test)]
mod f3_recurrence_tests{
    use super::*;
    use Template::{S,Hole};
    fn d()->Template{
        let a=node(node(S,S),S);
        node(node(S,node(node(S,a),S)),node(S,Hole(0)))
    }
    fn v(v:&Template,u:&Template)->Template{
        node(node(S,v.clone()),node(S,u.clone()))
    }
    // Macro D z ->* D w followed by normal right arguments.
    // The recursive descent is along the first V child.
    fn macro_end(z:&Template)->Template{
        let r=node(S,z.clone());
        let mut w=node(r.clone(),r.clone());
        let mut tail=vec![node(node(S,Hole(0)),z.clone())];
        let mut q=z;
        let base=node(S,d());
        while q!=&base{
            let Template::App(l,b)=q else{panic!("not V")};
            let Template::App(_,first)=l.as_ref() else{panic!("not V")};
            let Template::App(_,second)=b.as_ref() else{panic!("not V")};
            tail.push(w);
            w=node(node(S,second.as_ref().clone()),r.clone());
            q=first;
        }
        let mut t=node(node(d(),w.clone()),node(r,w));
        for arg in tail.into_iter().rev(){t=node(t,arg);}
        t
    }
    #[test] fn f3_macro_preserves_unique_redex_and_protection(){
        let base=node(S,d());
        let next=v(&base,&base);
        let cases=[base.clone(),next.clone(),v(&base,&next),v(&next,&base),v(&next,&next)];
        let g=HeadShieldProtection::new().unwrap();
        for z in cases{
            assert!(z.protected()&&z.redexes().is_empty());
            let mut t=node(d(),z.clone());let end=macro_end(&z);
            let mut steps=0;
            while t!=end{
                assert!(t.protected());
                let ps=t.redexes();assert_eq!(ps.len(),1);
                t=t.contract(&ps[0],100000).unwrap();
                steps+=1;assert!(steps<=7);
            }
            assert!(t.protected());assert_eq!(t.redexes().len(),1);
            assert!(!g.certifies(&t));
        }
    }
    #[test] fn all_v_states_force_active_rejection(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap()
            .unwrap().quotient().unwrap();
        assert_eq!(g.forward_crossings(),Ok(0));
        let s=g.algebra.leaf;let q=g.eval(&d()).unwrap();let delta=&g.algebra.delta;
        let mut states=HashSet::from([delta[s][q]]);
        loop{
            let old=states.iter().copied().collect::<Vec<_>>();
            for &x in &old{for &y in &old{
                states.insert(delta[delta[s][x]][delta[s][y]]);
            }}
            if states.len()==old.len(){break;}
        }
        assert_eq!(states.len(),2);
        for z in states{assert!(!g.algebra.accept[delta[q][z]]);}
        let t=f3_seed();
        assert_eq!(t.leaves(),Ok(12));
        let u=t.contract(&[],1000).unwrap().contract(&[],1000).unwrap();
        assert_eq!(u,node(node(S,node(S,d())),node(d(),node(S,d()))));
        assert!(!g.algebra.accept[g.eval(&u).unwrap()]);
    }
}


/// W2-AE: regular inductive language containing the F3 recurrence.
/// The fixed pattern grammar uses a bottom-up powerset of nonterminals;
/// state caps are explicit and all hole labels have the same interpretation.
pub fn f3_recurrence_algebra(hole_labels:usize,cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    use Template::{S,Hole};
    #[derive(Default)]
    struct Grammar{
        names:Vec<String>,rules:Vec<(usize,usize,usize)>,
        s:u128,h:u128,aliases:Vec<(usize,usize)>,
    }
    impl Grammar{
        fn nt(&mut self,n:&str)->usize{
            if let Some(i)=self.names.iter().position(|x|x==n){return i;}
            let i=self.names.len();assert!(i<128);self.names.push(n.into());i
        }
        fn rule(&mut self,n:&str,l:&str,r:&str){
            let a=self.nt(n);let b=self.nt(l);let c=self.nt(r);self.rules.push((a,b,c));
        }
        fn fixed(&mut self,n:&str,t:&Template){
            match t{
                S=>{let i=self.nt(n);self.s|=1u128<<i;}
                Hole(_)=>{let i=self.nt(n);self.h|=1u128<<i;}
                Template::App(l,r)=>{
                    let ln=format!("{n}l");let rn=format!("{n}r");
                    self.fixed(&ln,l);self.fixed(&rn,r);self.rule(n,&ln,&rn);
                }
            }
        }
        fn alias(&mut self,n:&str,b:&str){
            let a=self.nt(n);let b=self.nt(b);self.aliases.push((a,b));
        }
        fn finish(&self,mut x:u128)->u128{
            loop{
                let old=x;
                for &(a,b) in &self.aliases{if x&(1u128<<b)!=0{x|=1u128<<a;}}
                if old==x{return x;}
            }
        }
        fn combine(&self,l:u128,r:u128)->u128{
            let mut x=0;
            for &(a,b,c) in &self.rules{
                if l&(1u128<<b)!=0&&r&(1u128<<c)!=0{x|=1u128<<a;}
            }
            self.finish(x)
        }
    }
    let a=node(node(S,S),S);
    let p=node(node(S,a.clone()),S);
    let d=node(node(S,p.clone()),node(S,Hole(0)));
    let sd=node(S,d.clone());
    let mid=node(node(node(S,S),d.clone()),sd.clone());
    let mut g=Grammar::default();
    for (name,t) in [("S",S),("H",Hole(0)),("A",a),("P",p),("D",d),
        ("SD",sd),("seed",f3_seed()),("mid",mid)]{g.fixed(name,&t);}
    let n=g.nt("N");g.s|=1u128<<n;g.h|=1u128<<n;
    for (n,l,r) in [
        ("SN","S","N"),("N","S","N"),("N","SN","N"),
        ("SV","S","V"),("V","S","D"),("VB","SV","SV"),("V","SV","SV"),
        ("C","D","V"),("C","P","V"),("AV","A","V"),("C","AV","SV"),
        ("C","VB","SV"),("SDR","SD","SV"),("C","SDR","V"),("C","C","N"),
        ("SF","S","F"),("F","S","F"),("F","SN","F"),("F","SF","N"),
    ]{g.rule(n,l,r);}
    for n in ["C","seed","mid","N"]{g.alias("F",n);}
    let f=g.nt("F");
    let constants=std::iter::once(g.finish(g.s))
        .chain(std::iter::repeat(g.finish(g.h)).take(hole_labels)).collect();
    materialize_symbolic(constants,cap,|l,r|g.combine(*l,*r),|x|x&(1u128<<f)!=0)
}
#[cfg(test)]
mod f3_regular_certificate_tests{
    use super::*;
    #[test] fn exact_f3_grammar_is_inductive(){
        let a=f3_recurrence_algebra(1,100).unwrap().unwrap();
        assert_eq!(a.algebra.accept.len(),25);
        assert_eq!(a.algebra.accept.iter().filter(|&&x|x).count(),23);
        let a=a.quotient().unwrap();
        assert_eq!(a.algebra.accept.len(),23);
        assert_eq!(a.is_protection_invariant(),Ok(true));
        let mut t=f3_seed();
        for _ in 0..20{
            assert!(a.algebra.accept[a.eval(&t).unwrap()]);
            let p=t.redexes();assert_eq!(p.len(),1);
            t=t.contract(&p[0],100000).unwrap();
        }
        assert!(f3_recurrence_algebra(1,1).unwrap().is_none());
    }
}


/// Normal tower used in the W2-AF head recurrence:
/// Z_0 = S (S S) (S S), Z_(n+1) = S S Z_n.
pub fn frontier_tower(n:usize)->Template{
    use Template::S;
    let b=node(S,S);
    let mut z=node(node(S,b.clone()),b.clone());
    for _ in 0..n{z=node(b.clone(),z);}
    z
}
/// F(i,j,h) = S Z_(j+1) (Z_i Z_(j+1)) S h.
/// For inert h=H, W2-AG proves permanent protection by the
/// head-observation closure theorem and explicit phase grammar.
pub fn frontier_head_family(i:usize,j:usize,h:Template)->Result<Template,Error>{
    let z=frontier_tower(i);
    let x=frontier_tower(j.checked_add(1).ok_or(Error::SizeOverflow)?);
    Ok(node(node(node(node(Template::S,x.clone()),node(z,x)),Template::S),h))
}
fn frontier_side(i:usize,j:usize,k:usize,h:Template)->Result<Template,Error>{
    let v=frontier_tower(k);let z=frontier_tower(i);
    let x=frontier_tower(j.checked_add(1).ok_or(Error::SizeOverflow)?);
    Ok(node(node(node(v,Template::S),node(node(z,x),Template::S)),h))
}
#[cfg(test)]
mod frontier_head_macro_tests{
    use super::*;
    use Template::{S,Hole};
    fn head_steps(mut t:Template,n:usize)->Template{
        for _ in 0..n{
            assert!(t.protected());
            let p=symbolic_head_address(&t).expect("head redex");
            t=t.contract(&p,100000).unwrap();
        }
        assert!(t.protected());t
    }
    fn next(i:usize,j:usize,h:Template)->Template{
        if i==0{frontier_head_family(j+1,j+1,h).unwrap()}
        else{frontier_head_family(i-1,j,h).unwrap()}
    }
    #[test] fn macro_and_spawned_side_identity(){
        for i in 0..=4{for j in 0..=4{
            let h=Hole(0);
            let t=frontier_head_family(i,j,h.clone()).unwrap();
            let w=frontier_side(i,j,j,h.clone()).unwrap();
            assert_eq!(head_steps(t,if i==0{6}else{5}),node(next(i,j,h.clone()),w.clone()));
            let k=node(node(node(frontier_tower(i),frontier_tower(j+1)),S),h.clone());
            assert_eq!(head_steps(k.clone(),if i==0{2}else{1}),next(i,j,h.clone()));
            if j>0{
                assert_eq!(head_steps(w,3),node(k,frontier_side(i,j,j-1,h).unwrap()));
            }else{
                let u=head_steps(w,1);
                assert!(qqq_shield(&u));
            }
        }}
    }
    #[test] fn f1_and_f5_enter_common_head_family(){
        let b=node(S,S);
        let v=node(S,b.clone());
        let f1=node(node(node(node(node(S,v.clone()),v),b),S),Hole(0));
        let f5=node(node(node(frontier_tower(0),frontier_tower(0)),S),Hole(0));
        assert_eq!(f1.leaves(),Ok(11));
        assert_eq!(head_steps(f1.clone(),1),f5);
        assert_eq!(head_steps(f1,3),frontier_head_family(0,0,Hole(0)).unwrap());
    }
}


/// W2-AG: observation moves are the unique head contraction and
/// descent into any argument on the left spine. Closure under these
/// moves with no applied-hole head is equivalent to permanent protection.
fn observation_spine(mut t:&Template)->(&Template,Vec<&Template>){
    let mut args=vec![];
    while let Template::App(l,r)=t{args.push(r.as_ref());t=l.as_ref();}
    args.reverse();(t,args)
}
#[derive(Clone,Debug,Eq,PartialEq)]
pub enum ObservationVerdict {
    Protected{states:usize},
    Exposed(Template),
    Unknown,
}
/// A finite observation closure gives an exact protection certificate.
/// Infinite closures are not rejected: budget exhaustion is Unknown.
/// Unlike arbitrary contextual BFS, descent into arguments is explicit.
pub fn head_observation_search(start:&Template,max_states:usize,max_leaves:usize)
    ->Result<ObservationVerdict,Error>{
    if max_states==0||start.leaves()?>max_leaves{return Ok(ObservationVerdict::Unknown);}
    let mut seen=HashSet::from([start.clone()]);
    let mut queue=VecDeque::from([start.clone()]);
    while let Some(t)=queue.pop_front(){
        let (h,args)=observation_spine(&t);
        if matches!(h,Template::Hole(_))&&!args.is_empty(){
            return Ok(ObservationVerdict::Exposed(t.clone()));
        }
        let mut next=args.into_iter().cloned().collect::<Vec<_>>();
        if let Some(p)=symbolic_head_address(&t){
            match t.contract(&p,max_leaves){
                Ok(u)=>next.push(u),
                Err(Error::LeafLimit)=>return Ok(ObservationVerdict::Unknown),
                Err(e)=>return Err(e),
            }
        }
        for u in next{
            if !seen.contains(&u){
                if seen.len()==max_states{return Ok(ObservationVerdict::Unknown);}
                seen.insert(u.clone());queue.push_back(u);
            }
        }
    }
    Ok(ObservationVerdict::Protected{states:seen.len()})
}
#[cfg(test)]
mod head_observation_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn observations_find_exposure_and_certify_finite_closure(){
        let t=node(node(node(S,Hole(0)),S),S);
        assert!(matches!(head_observation_search(&t,100,1000).unwrap(),
            ObservationVerdict::Exposed(_)));
        let t=node(node(S,Hole(0)),node(S,Hole(1)));
        assert!(matches!(head_observation_search(&t,100,1000).unwrap(),
            ObservationVerdict::Protected{..}));
        assert_eq!(head_observation_search(&t,1,1000),Ok(ObservationVerdict::Unknown));
    }
    #[test] fn frontier_head_phases_have_only_the_specified_observation_arguments(){
        fn pure(t:&Template)->bool{
            match t{S=>true,Hole(_)=>false,Template::App(l,r)=>pure(l)&&pure(r)}
        }
        fn check(mut t:Template,n:usize,side:Option<Template>){
            for _ in 0..n{
                let (h,args)=observation_spine(&t);
                assert_eq!(h,&S);assert!(args.len()>=3);
                assert!(args.into_iter().all(|a|pure(a)||matches!(a,Hole(_))||side.as_ref()==Some(a)));
                let p=symbolic_head_address(&t).unwrap();
                t=t.contract(&p,100000).unwrap();
            }
        }
        for i in 0..=4{for j in 0..=4{
            let h=Hole(0);
            check(frontier_head_family(i,j,h.clone()).unwrap(),if i==0{6}else{5},
                Some(frontier_side(i,j,j,h.clone()).unwrap()));
            let k=node(node(node(frontier_tower(i),frontier_tower(j+1)),S),h.clone());
            check(k,if i==0{2}else{1},None);
            for k in 0..=j{
                check(frontier_side(i,j,k,h.clone()).unwrap(),if k==0{1}else{3},None);
            }
        }}
    }
}


/// Exact observation-closure audit (W2-AH). The two binary relations
/// are existentially realized head steps and immediate spine arguments.
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct ObservationAudit {
    pub head_pairs:usize,pub argument_pairs:usize,
    pub head_crossings:usize,pub argument_crossings:usize,pub bad_accepting:usize,
}
impl SymbolicAlgebra{
    // Exact observation relations over realized bottom-up states.
    fn observation_relations(&self)->Result<(Vec<Vec<bool>>,Vec<Vec<bool>>,Vec<bool>),Error>{
        let live=self.realized()?;let n=live.len();let qs=(0..n).filter(|&i|live[i]).collect::<Vec<_>>();
        let d=|x:usize,y:usize|self.algebra.delta[x][y];
        let s=self.algebra.leaf;
        fn insert(p:&mut [Vec<bool>],q:&mut VecDeque<(usize,usize)>,a:usize,b:usize){
            if !p[a][b]{p[a][b]=true;q.push_back((a,b));}
        }
        let mut hp=vec![vec![false;n];n];let mut ap=hp.clone();let mut hq=VecDeque::new();let mut aq=VecDeque::new();
        for &x in &qs{for &y in &qs{
            insert(&mut ap,&mut aq,d(x,y),y);
            for &z in &qs{insert(&mut hp,&mut hq,d(d(d(s,x),y),z),d(d(x,z),d(y,z)));}
        }}
        while let Some((a,b))=hq.pop_front(){for &r in &qs{
            insert(&mut hp,&mut hq,d(a,r),d(b,r));
        }}
        while let Some((a,b))=aq.pop_front(){for &r in &qs{
            insert(&mut ap,&mut aq,d(a,r),b);
        }}
        let mut bad=vec![false;n];let mut todo=VecDeque::new();
        for &h in &self.hole_states{for &r in &qs{
            let k=d(h,r);if !bad[k]{bad[k]=true;todo.push_back(k);}
        }}
        while let Some(x)=todo.pop_front(){for &r in &qs{
            let k=d(x,r);if !bad[k]{bad[k]=true;todo.push_back(k);}
        }}
        Ok((hp,ap,bad))
    }
    pub fn observation_audit(&self)->Result<ObservationAudit,Error>{
        let (hp,ap,bad)=self.observation_relations()?;
        let f=&self.algebra.accept;
        let count=|p:&[Vec<bool>]|p.iter().flatten().filter(|&&b|b).count();
        let cross=|p:&[Vec<bool>]|p.iter().enumerate().map(|(i,row)|if !f[i]{0}else{
            row.iter().enumerate().filter(|&(j,&b)|b&&!f[j]).count()
        }).sum();
        Ok(ObservationAudit{head_pairs:count(&hp),argument_pairs:count(&ap),
            head_crossings:cross(&hp),argument_crossings:cross(&ap),
            bad_accepting:bad.iter().zip(f).filter(|&(&a,&b)|a&&b).count()})
    }
    /// Greatest observation-closed subset of the fixed realized algebra,
    /// disjoint from bad-head states. Exact for this abstraction only.
    pub fn observation_safety_kernel(&self)->Result<Self,Error>{
        let (hp,ap,bad)=self.observation_relations()?;
        let live=self.realized()?;
        let mut unsafe_states=bad;
        let n=live.len();
        let mut predecessors=vec![Vec::new();n];
        for i in 0..n{for j in 0..n{
            if hp[i][j]||ap[i][j]{predecessors[j].push(i);}
        }}
        let mut q=VecDeque::from_iter((0..n).filter(|&i|unsafe_states[i]));
        while let Some(j)=q.pop_front(){
            for &i in &predecessors[j]{
                if !unsafe_states[i]{unsafe_states[i]=true;q.push_back(i);}
            }
        }
        let mut out=self.clone();
        out.algebra.accept=(0..n).map(|i|live[i]&&!unsafe_states[i]).collect();
        Ok(out)
    }
}
/// Minimized, independently audited regular observation certificate.
/// The grammar and derivation are in SYMBOLIC_CERTIFICATION.md W2-AH.
pub fn frontier_observation_algebra(hole_labels:usize)->SymbolicAlgebra{
    const D:[[usize;24];24]=[
[2,4,6,3,4,8,10,4,8,8,10,14,8,8,8,8,4,8,20,8,8,8,8,8],
[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
[5,7,5,3,7,5,5,7,5,5,5,11,5,17,5,5,7,5,5,5,5,5,5,5],
[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
[7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
[5,3,5,3,3,9,5,3,9,9,5,9,9,9,9,9,3,9,9,9,9,9,9,9],
[5,7,11,3,7,5,5,7,5,5,5,5,5,5,5,5,7,5,5,5,5,5,5,5],
[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
[5,7,5,3,7,9,5,7,9,9,5,9,9,9,9,9,7,9,9,9,9,9,9,9],
[5,3,5,3,3,12,5,3,12,12,5,12,12,12,12,12,3,12,12,12,12,12,12,12],
[5,7,5,3,7,5,5,7,5,5,5,5,5,5,5,5,7,5,5,5,5,5,5,5],
[13,3,5,3,3,9,5,3,9,9,5,15,9,9,9,9,3,9,9,9,9,9,9,9],
[12,16,12,3,3,12,12,3,12,12,12,12,12,12,12,12,3,12,12,12,12,12,12,12],
[5,3,5,3,3,9,5,3,9,9,5,9,9,9,9,9,3,9,21,9,9,9,9,9],
[5,7,5,3,7,9,5,7,9,9,5,9,9,9,9,19,7,9,9,9,9,9,9,9],
[18,3,5,3,3,12,5,3,12,12,5,12,12,12,12,12,3,12,12,12,12,12,12,12],
[16,16,16,3,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16],
[5,3,5,3,3,9,5,3,9,9,5,9,9,9,9,9,3,9,22,9,9,9,9,9],
[5,16,5,3,3,9,5,3,9,9,5,9,9,9,9,9,3,9,9,9,9,9,9,9],
[23,3,5,3,3,12,5,3,12,12,5,12,12,12,12,12,3,12,12,12,12,12,12,12],
[5,7,5,3,7,9,5,7,9,9,5,9,9,9,9,9,7,9,9,9,9,22,9,9],
[5,16,5,3,3,12,5,3,12,12,5,12,12,12,12,12,3,12,12,12,12,12,12,12],
[5,16,5,3,3,12,5,3,12,12,5,12,12,12,12,12,3,12,12,12,12,12,12,12],
[5,16,5,3,3,9,5,3,9,9,5,9,9,9,9,9,3,9,9,9,9,9,9,9]
    ];
    SymbolicAlgebra{algebra:Automaton{leaf:0,delta:D.iter().map(|r|r.to_vec()).collect(),
        accept:(0..24).map(|i|i!=3).collect()},hole_states:vec![1;hole_labels]}
}
#[cfg(test)]
mod frontier_observation_algebra_tests{
    use super::*;
    #[test] fn finite_observation_certificate(){
        let a=frontier_observation_algebra(1);
        assert_eq!(a.observation_audit(),Ok(ObservationAudit{head_pairs:22,argument_pairs:177,
            head_crossings:0,argument_crossings:0,bad_accepting:0}));
        assert_eq!(a.forward_crossings(),Ok(3));
        assert_eq!(a.quotient().unwrap().algebra.accept.len(),24);
        for i in 0..=4{for j in 0..=4{
            let t=frontier_head_family(i,j,Template::Hole(0)).unwrap();
            assert!(a.algebra.accept[a.eval(&t).unwrap()]);
        }}
    }
}


#[cfg(test)]
mod f3_exclusion_product_tests{
    use super::*;
    #[test] fn finite_product_excludes_all_future_g_entry(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let f=f3_recurrence_algebra(1,100).unwrap().unwrap().quotient().unwrap();
        let d=&g.algebra.delta;let e=&f.algebra.delta;
        let p=materialize_symbolic(
            vec![(g.algebra.leaf,f.algebra.leaf),(g.hole_states[0],f.hole_states[0])],100,
            |&(x,a),&(y,b)|(d[x][y],e[a][b]),
            |&(x,a)|!g.algebra.accept[x]&&f.algebra.accept[a],
        ).unwrap().unwrap();
        assert_eq!(p.algebra.accept.len(),60);
        assert_eq!(p.algebra.accept.iter().filter(|&&x|x).count(),3);
        assert_eq!(p.step_pairs().unwrap().iter().flatten().filter(|&&x|x).count(),55);
        assert_eq!(p.is_protection_invariant(),Ok(true));
        assert!(p.algebra.accept[p.eval(&f3_seed()).unwrap()]);
        let q=p.quotient().unwrap();
        assert_eq!(q.algebra.accept.len(),23);
        assert_eq!(q.algebra.accept.iter().filter(|&&x|x).count(),3);
    }
}

#[cfg(test)]
mod lean_g_table_correspondence_tests{
    use super::*;
    #[test] fn literal_lean_g_table_recognizes_materialized_g(){
        // Literal table from Foundation.lean, with the same state numbering.
        const D:[[usize;26];26]=[
            [2,4,6,3,4,7,11,16,16,16,16,21,16,4,16,16,16,16,4,16,16,21,16,16,16,4],
            [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
            [5,1,5,3,4,5,12,17,8,14,10,22,12,13,14,23,24,17,18,14,20,24,22,23,24,1],
            [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
            [1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
            [5,1,8,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,1,9,9,14,9,9,9,1],
            [10,1,8,3,13,8,8,8,8,14,8,8,8,13,14,14,8,8,18,14,8,8,8,14,8,1],
            [15,1,9,3,18,9,9,9,9,9,9,9,9,18,9,9,9,9,18,9,9,9,9,9,9,1],
            [14,3,14,3,1,9,14,9,9,9,9,14,9,3,9,9,9,9,3,9,9,14,9,9,9,3],
            [14,3,14,3,3,19,14,19,19,19,19,14,19,3,19,19,19,19,3,19,19,14,19,19,19,3],
            [8,3,14,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,3,9,9,14,9,9,9,3],
            [20,1,8,3,1,14,14,14,14,14,14,14,14,1,14,14,14,14,1,14,14,14,14,14,14,1],
            [10,1,8,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,1,9,9,14,9,9,9,1],
            [1,3,1,3,1,1,1,1,3,3,3,1,1,3,3,3,1,1,3,3,3,1,1,3,1,3],
            [14,3,14,3,3,9,14,9,9,9,9,14,9,3,9,9,9,9,3,9,9,14,9,9,9,3],
            [8,3,14,3,3,19,14,19,19,19,19,14,19,3,19,19,19,19,3,19,19,14,19,19,19,3],
            [9,1,9,3,1,9,9,9,9,9,9,9,9,1,9,9,9,9,1,9,9,9,9,9,9,1],
            [23,1,14,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,1,9,9,14,9,9,9,1],
            [1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],
            [19,25,19,3,25,19,19,19,19,19,19,19,19,25,19,19,19,19,25,19,19,19,19,19,19,25],
            [14,3,14,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,3,9,9,14,9,9,9,3],
            [14,1,14,3,1,14,14,14,14,14,14,14,14,1,14,14,14,14,1,14,14,14,14,14,14,1],
            [20,1,8,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,1,9,9,14,9,9,9,1],
            [8,3,14,3,3,9,14,9,9,9,9,14,9,3,9,9,9,9,3,9,9,14,9,9,9,3],
            [14,1,14,3,1,9,14,9,9,9,9,14,9,1,9,9,9,9,1,9,9,14,9,9,9,1],
            [25,25,25,3,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
        ];
        let literal=SymbolicAlgebra{algebra:Automaton{leaf:0,
            delta:D.iter().map(|r|r.to_vec()).collect(),
            accept:(0..26).map(|i|i!=3).collect()},hole_states:vec![1]};
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap();
        assert_eq!(g.algebra.accept.len(),225);
        // Exact language equivalence via reachable synchronous state pairs,
        // not a bounded enumeration of input templates.
        assert_eq!(literal.language_equivalent(&g),Ok(true));
    }
}


/// Exact union for the established G, F3 and independent-tower
/// observation certificates. A cap aborts materialization, not membership.
pub fn unified_frontier_certificate(cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    let g=HeadShieldProtection::new()?.materialize(1,300)?
        .ok_or(Error::InvalidAutomaton)?.quotient()?;
    let f=f3_recurrence_algebra(1,100)?.ok_or(Error::InvalidAutomaton)?.quotient()?;
    let o=frontier_observation_algebra(1);
    let a=[g,f,o];
    let s=std::array::from_fn::<_,3,_>(|i|a[i].algebra.leaf);
    let h=std::array::from_fn::<_,3,_>(|i|a[i].hole_states[0]);
    materialize_symbolic(vec![s,h],cap,
        |l,r|std::array::from_fn(|i|a[i].algebra.delta[l[i]][r[i]]),
        |v| (0..3).any(|i|a[i].algebra.accept[v[i]]))
}

/// Retain the seed language as well as templates certified by every
/// single initial marked occurrence. Sound when the seed is protected,
/// by independent-origin projection (W2-P); not an ordinary invariant
/// claim. In particular, origin completion need not contain its seed.
pub fn union_origin_completion(a:&SymbolicAlgebra,cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    let Some(b)=a.all_single_markings(cap)? else{return Ok(None);};
    materialize_symbolic(
        vec![(a.algebra.leaf,b.algebra.leaf),(a.hole_states[0],b.hole_states[0])],
        cap,|l,r|(a.algebra.delta[l.0][r.0],b.algebra.delta[l.1][r.1]),
        |v|a.algebra.accept[v.0]||b.algebra.accept[v.1])
}

#[cfg(test)]
mod unified_frontier_tests{
    use super::*;
    use Template::{S,Hole};
    fn accepts(a:&SymbolicAlgebra,t:&Template)->bool{
        a.algebra.accept[a.eval(t).unwrap()]
    }
    #[test] fn exact_unified_observation_and_origin_completion(){
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        assert_eq!(u.algebra.accept.len(),84);
        assert_eq!(u.algebra.accept.iter().filter(|&&v|v).count(),83);
        assert_eq!(u.observation_audit(),Ok(ObservationAudit{
            head_pairs:55,argument_pairs:1316,head_crossings:0,
            argument_crossings:0,bad_accepting:0}));
        assert_eq!(u.quotient().unwrap().algebra.accept.len(),84);
        let audit=u.independent_mark_audit(1000).unwrap().unwrap();
        assert_eq!(audit.states,640);
        assert_eq!(audit.violations,48);
        let a=u.all_single_markings(1000).unwrap().unwrap();
        assert_eq!(a.algebra.accept.len(),626);
        assert_eq!(a.quotient().unwrap().algebra.accept.len(),72);
        let v=union_origin_completion(&u,1000).unwrap().unwrap();
        assert_eq!(v.algebra.accept.len(),797);
        assert_eq!(v.quotient().unwrap().algebra.accept.len(),93);
        let z=frontier_tower(0);
        let p=node(node(z.clone(),z),S);
        let f5=node(p.clone(),Hole(0));
        let left=node(S,node(node(node(S,S),S),Hole(0)));
        let t=node(left,f5.clone());
        assert!(!accepts(&u,&t));
        assert!(accepts(&a,&t));
        assert!(accepts(&v,&t));
        assert!(accepts(&u,&node(f5,Hole(0))));
        assert!(!accepts(&a,&node(node(p.clone(),Hole(0)),Hole(0))));
        let c=u.compositional_closure(1000).unwrap().unwrap();
        let one=node(p,node(S,Hole(0)));
        assert_eq!(one.leaves(),Ok(13));
        assert!(!accepts(&u,&one));
        assert!(accepts(&c,&one));
        assert!(!accepts(&a,&one));
        assert!(unified_frontier_certificate(1).unwrap().is_none());
        assert!(union_origin_completion(&u,1).unwrap().is_none());
    }
}


#[cfg(test)]
mod unified_compositional_fixed_point_tests{
    use super::*;
    #[test] fn compositional_extension_restores_origin_independence(){
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=u.compositional_closure(1000).unwrap().unwrap();
        assert_eq!(c.algebra.accept.len(),91);
        let c=c.quotient().unwrap();
        assert_eq!(c.algebra.accept.len(),55);
        assert_eq!(c.algebra.accept.iter().filter(|&&v|v).count(),54);
        assert_eq!(c.observation_audit(),Ok(ObservationAudit{
            head_pairs:29,argument_pairs:498,head_crossings:0,
            argument_crossings:0,bad_accepting:0}));
        assert_eq!(c.forward_crossings(),Ok(13));
        let next=c.compositional_closure(1000).unwrap().unwrap();
        assert_eq!(c.language_equivalent(&next),Ok(true));
        let marks=c.all_single_markings(1000).unwrap().unwrap();
        assert_eq!(marks.algebra.accept.len(),218);
        assert_eq!(c.language_equivalent(&marks),Ok(true));
        assert_eq!(c.independent_mark_audit(4000).unwrap().unwrap().violations,0);
    }
}


#[cfg(test)]
mod compact_head_predecessor_tests{
    use super::*;
    #[test] fn nine_leaf_single_origin_outside_compact_certificate(){
        use Template::{S,Hole};
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=u.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        let b=node(S,S);
        let a=node(b.clone(),S);
        let x=node(S,a);
        let t=node(node(node(node(S,x.clone()),b.clone()),S),Hole(0));
        assert_eq!(t.leaves(),Ok(9));
        assert!(t.protected());
        assert!(!c.algebra.accept[c.eval(&t).unwrap()]);
        let address=symbolic_head_address(&t).unwrap();
        let next=t.contract(&address,1000).unwrap();
        assert_eq!(next,node(node(node(x,S),node(b,S)),Hole(0)));
        assert!(c.algebra.accept[c.eval(&next).unwrap()]);
    }
}


/// Reachable algebra states proved by finite head-first witnesses.
/// When complete is false, absent states are unknown, not unreachable.
#[derive(Clone,Debug,Eq,PartialEq)]
pub struct HeadReachableStates {
    pub states:Vec<bool>,
    pub complete:bool,
    pub nodes:usize,
}

/// Build the finite observed dependency graph, then compute the least
/// fixed point of witnessed reachable states. Each node contributes its
/// own evaluation, its head successor's states, and the independent
/// Cartesian product of its spine arguments' reachable states.
/// Repeated copies of an argument share a dependency but choose states
/// independently in the fold. A cut dependency never proves absence.
pub fn head_reachable_states(a:&SymbolicAlgebra,start:&Template,
    max_nodes:usize,max_leaves:usize)->Result<HeadReachableStates,Error>{
    use std::collections::HashMap;
    let n=a.validate()?;
    let initial=a.eval(start)?;
    if max_nodes==0||start.leaves()?>max_leaves{
        let mut states=vec![false;n];states[initial]=true;
        return Ok(HeadReachableStates{states,complete:false,nodes:0});
    }
    struct Equation{
        atom:usize, args:Option<Vec<usize>>, head:Option<usize>,
    }
    fn intern(t:Template,cap:usize,ids:&mut HashMap<Template,usize>,
        terms:&mut Vec<Template>)->Option<usize>{
        if let Some(&i)=ids.get(&t){return Some(i);}
        if terms.len()>=cap{return None;}
        let i=terms.len();ids.insert(t.clone(),i);terms.push(t);Some(i)
    }
    let mut terms=vec![start.clone()];
    let mut ids=HashMap::from([(start.clone(),0)]);
    let mut eqs=vec![];let mut complete=true;
    let mut i=0;
    while i<terms.len(){
        let t=terms[i].clone();
        let (atom,args)=observation_spine(&t);
        let atom=a.eval(atom)?;
        let mut deps=vec![];let mut all_args=true;
        for arg in args{
            match intern(arg.clone(),max_nodes,&mut ids,&mut terms){
                Some(k)=>deps.push(k),
                None=>{complete=false;all_args=false;}
            }
        }
        let mut head=None;
        if let Some(p)=symbolic_head_address(&t){
            match t.contract(&p,max_leaves){
                Ok(u)=>{head=intern(u,max_nodes,&mut ids,&mut terms);
                    if head.is_none(){complete=false;}},
                Err(Error::LeafLimit)=>complete=false,
                Err(e)=>return Err(e)
            }
        }
        eqs.push(Equation{atom,args:all_args.then_some(deps),head});
        i+=1;
    }
    let count=terms.len();
    let mut states=vec![vec![false;n];count];
    for (i,t) in terms.iter().enumerate(){states[i][a.eval(t)?]=true;}
    let mut parents=vec![vec![];count];
    for (i,eq) in eqs.iter().enumerate(){
        if let Some(args)=&eq.args{for &j in args{parents[j].push(i);}}
        if let Some(j)=eq.head{parents[j].push(i);}
    }
    let mut queue=VecDeque::from_iter(0..count);
    let mut queued=vec![true;count];
    while let Some(i)=queue.pop_front(){
        queued[i]=false;
        let eq=&eqs[i];
        let mut next=states[i].clone();
        if let Some(j)=eq.head{for q in 0..n{next[q]|=states[j][q];}}
        if let Some(args)=&eq.args{
            let mut fold=vec![false;n];fold[eq.atom]=true;
            for &j in args{fold=a.algebra.combine(&fold,&states[j]);}
            for q in 0..n{next[q]|=fold[q];}
        }
        if next!=states[i]{
            states[i]=next;
            for &j in &parents[i]{if !queued[j]{queued[j]=true;queue.push_back(j);}}
        }
    }
    // Equality with the globally realized state set is also an exact
    // upper-bound certificate, even if some concrete dependencies were cut.
    let states=states.swap_remove(0);
    complete|=states==a.realized()?;
    Ok(HeadReachableStates{states,complete,nodes:count})
}

#[cfg(test)]
mod head_state_reachability_tests{
    use super::*;
    use Template::{S,Hole};
    fn exact_bfs(a:&SymbolicAlgebra,t:&Template)->Option<Vec<bool>>{
        let mut seen=HashSet::from([t.clone()]);
        let mut todo=VecDeque::from([t.clone()]);
        let mut states=vec![false;a.algebra.accept.len()];
        while let Some(v)=todo.pop_front(){
            states[a.eval(&v).unwrap()]=true;
            for p in v.redexes(){
                let u=v.contract(&p,100).ok()?;
                if seen.insert(u.clone()){
                    if seen.len()>1000{return None;}
                    todo.push_back(u);
                }
            }
        }
        Some(states)
    }
    #[test] fn finite_head_graph_matches_contextual_reachability(){
        let a=SymbolicAlgebra{algebra:Automaton{
            leaf:0,delta:(0..7).map(|i|(0..7).map(|j|(2*i+3*j+1)%7).collect()).collect(),
            accept:vec![false;7]},hole_states:vec![1]};
        let mut by_size=vec![vec![],vec![S,Hole(0)]];
        let mut checked=0;
        for n in 2..=5{
            let mut level=vec![];
            for i in 1..n{for l in &by_size[i]{for r in &by_size[n-i]{
                level.push(node(l.clone(),r.clone()));
            }}}
            by_size.push(level);
        }
        for t in by_size.iter().flatten(){
            if let Some(expected)=exact_bfs(&a,t){
                let actual=head_reachable_states(&a,t,1000,100).unwrap();
                assert!(actual.complete);
                assert_eq!(actual.states,expected);
                let cut=head_reachable_states(&a,t,1,100).unwrap();
                assert!(cut.states.iter().zip(&expected).all(|(&x,&y)|!x||y));
                if cut.complete{assert_eq!(cut.states,expected);}
                checked+=1;
            }
        }
        assert!(checked>=500);
    }
    #[test] fn compact_certificate_head_predecessor_found_without_dense_preimage(){
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=u.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        let b=node(S,S);let x=node(S,node(b.clone(),S));
        let t=node(node(node(node(S,x),b),S),Hole(0));
        let cut=head_reachable_states(&c,&t,0,100).unwrap();
        assert!(!cut.complete);assert_eq!(cut.nodes,0);
        assert!(!cut.states.iter().zip(&c.algebra.accept).any(|(&x,&y)|x&&y));
        let reach=head_reachable_states(&c,&t,100,1000).unwrap();
        assert!(reach.states.iter().zip(&c.algebra.accept).any(|(&x,&y)|x&&y));
    }
}


#[cfg(test)]
mod head_reachability_frontier_tests{
    use super::*;
    use Template::{S,Hole};
    fn frontier()->Vec<Template>{
        let b=node(S,S);let v=node(S,b.clone());
        let p=node(node(node(node(S,v.clone()),v),b),S);
        let f1=node(p.clone(),Hole(0));
        let z=frontier_tower(0);
        vec![f1.clone(),node(S,f1.clone()),f3_seed(),
            node(p,node(S,Hole(0))),node(node(node(z.clone(),z),S),Hole(0)),
            node(f1,S)]
    }
    #[test] fn compare_six_known_frontier_cases(){
        let g=HeadShieldProtection::new().unwrap().materialize(1,300).unwrap().unwrap().quotient().unwrap();
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=u.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        let cases=frontier();
        assert_eq!(cases.iter().map(|t|t.leaves().unwrap()).collect::<Vec<_>>(),vec![11,12,12,12,12,12]);
        for (i,t) in cases.iter().enumerate(){
            let old=g.algebra.accept[g.eval(t).unwrap()];
            let direct=c.algebra.accept[c.eval(t).unwrap()];
            let mut found=false;
            for cap in [8,32,128]{
                let v=head_reachable_states(&c,t,cap,512).unwrap();
                let hit=v.states.iter().zip(&c.algebra.accept).any(|(&x,&y)|x&&y);
                eprintln!("frontier F{} G_direct={} C_direct={} cap={} nodes={} states={} complete={} hit={}",
                    i+1,old,direct,cap,v.nodes,v.states.iter().filter(|&&b|b).count(),v.complete,hit);
                assert!(v.nodes<=cap);
                found|=hit;
            }
            assert!(found,"known protected F{} did not reach compact certificate",i+1);
        }
    }
}


#[cfg(test)]
mod next_origin_frontier_campaign{
    use super::*;
    fn mark(t:&Term,k:usize,next:&mut usize)->Template{
        match t{
            Term::S=>{let i=*next;*next+=1;if i==k{Template::Hole(0)}else{Template::S}},
            Term::App(l,r)=>node(mark(l,k,next),mark(r,k,next))
        }
    }
    // Deliberately opt-in: do not add a Catalan sweep to routine CI.
    #[test]
    #[ignore = "bounded fourteen-leaf extended-certificate campaign"]
    fn fourteen_leaf_full_frontier_replay(){
        let u=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=u.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        let a=normalization_automaton();
        let mut trees=vec![vec![],vec![(Term::S,a.leaf)]];
        for n in 2..14{
            let mut next=Vec::new();
            for i in 1..n{for (l,p) in &trees[i]{for (r,q) in &trees[n-i]{
                next.push((app(l.clone(),r.clone()),a.delta[*p][*q]));
            }}}
            trees.push(next);
        }
        let (mut total,mut divergent,mut exposed,mut certified,mut rescued,mut unknown)=(0usize,0usize,0usize,0usize,0usize,0usize);
        let mut unresolved=Vec::new();
        let mut unknown_by_origin=vec![0usize;14];
        for i in 1..14{for (l,p) in &trees[i]{for (r,q) in &trees[14-i]{
            total+=1;
            if a.accept[a.delta[*p][*q]]{continue;}
            divergent+=1;
            let t=app(l.clone(),r.clone());
            let v=classify_origins_with(&c,&t,40,12000).unwrap();
            for (k,b) in v.origins.iter().enumerate(){
                match b{
                    OriginVerdict::Exposed=>exposed+=1,
                    OriginVerdict::Certified=>certified+=1,
                    OriginVerdict::Unknown=>{
                        let x=mark(&t,k,&mut 0);
                        let mut hit=false;
                        for cap in [8,32,128]{
                            let z=head_reachable_states(&c,&x,cap,512).unwrap();
                            if z.states.iter().zip(&c.algebra.accept).any(|(&a,&b)|a&&b){
                                hit=true;break;
                            }
                        }
                        if hit{rescued+=1;}else{
                            unknown+=1;
                            unknown_by_origin[k]+=1;
                            unresolved.push((k,t.clone()));
                        }
                    }
                }
            }
        }}}
        eprintln!("frontier14 total={total} divergent={divergent} exposed={exposed} certified={certified} rescued={rescued} unknown={unknown} unknown_by_origin={unknown_by_origin:?}");
        assert_eq!(total,742900);
        assert_eq!(divergent,477885);
        assert_eq!(unknown,183);
        assert_eq!(unknown_by_origin,vec![0,0,0,0,0,0,0,0,0,0,0,2,26,155]);
        assert_eq!(exposed+certified+rescued+unknown,14*divergent);

        // Reuse the T14 extension, then test larger head-first budgets only
        // on the 183 residuals. A positive hit is a finite protection witness.
        let extended=t14_extended_certificate(1000).unwrap().unwrap()
            .compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        let audit=extended.observation_audit().unwrap();
        assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0));
        let mut after_extended=Vec::new();
        let (mut extended_exposed,mut extended_certified,mut extended_rescued)=(0usize,0usize,0usize);
        for (k,t) in unresolved{
            let v=classify_origins_with(&extended,&t,40,12000).unwrap();
            match v.origins[k]{
                OriginVerdict::Exposed=>extended_exposed+=1,
                OriginVerdict::Certified=>extended_certified+=1,
                OriginVerdict::Unknown=>{
                    let x=mark(&t,k,&mut 0);
                    let mut hit=false;
                    for cap in [128,512,2048,8192]{
                        let z=head_reachable_states(&extended,&x,cap,1024).unwrap();
                        if z.states.iter().zip(&extended.algebra.accept).any(|(&a,&b)|a&&b){
                            hit=true;break;
                        }
                    }
                    if hit{extended_rescued+=1;}else{after_extended.push((k,t));}
                }
            }
        }
        eprintln!("frontier14 T14-extended exposed={extended_exposed} certified={extended_certified} head_rescued={extended_rescued} remaining={}",after_extended.len());

        // Give the larger shared-development budget to the remaining terms.
        let mut remaining=Vec::new();
        let (mut deeper_exposed,mut deeper_certified)=(0usize,0usize);
        for (k,t) in after_extended{
            let v=classify_origins_with(&extended,&t,80,48000).unwrap();
            match v.origins[k]{
                OriginVerdict::Exposed=>deeper_exposed+=1,
                OriginVerdict::Certified=>deeper_certified+=1,
                OriginVerdict::Unknown=>remaining.push((k,t)),
            }
        }
        eprintln!("frontier14 deeper_orbit exposed={deeper_exposed} certified={deeper_certified} remaining={}",remaining.len());

        // Test the seven independently audited D-family observation languages
        // and the T14 seed grammar. Missing hits remain unknown, never negative.
        let mut certs:Vec<(&str,SymbolicAlgebra)>=Vec::new();
        let t14=t14_observation_grammar(1000).unwrap().unwrap().quotient().unwrap();
        let audit=t14.observation_audit().unwrap();
        assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0));
        certs.push(("T14",t14));
        for (case,name) in [(1,"D1"),(2,"D2"),(3,"D3"),(4,"D4"),(5,"D5"),(8,"D8"),(10,"D10")]{
            let d=d_family_observation_grammar(case,1000).unwrap().unwrap().quotient().unwrap();
            let audit=d.observation_audit().unwrap();
            assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0),
                "invalid observation certificate {name}");
            certs.push((name,d));
        }
        let mut by_certificate=vec![0usize;certs.len()];
        let mut still_unknown=Vec::new();
        for (k,t) in remaining{
            let x=mark(&t,k,&mut 0);
            let mut hit=None;
            for (i,(name,cert)) in certs.iter().enumerate(){
                let direct=cert.algebra.accept[cert.eval(&x).unwrap()];
                let reachable=if direct{true}else{
                    let z=head_reachable_states(cert,&x,512,2048).unwrap();
                    z.states.iter().zip(&cert.algebra.accept).any(|(&a,&b)|a&&b)
                };
                if reachable{hit=Some(i);eprintln!("frontier14 certificate-hit origin={k} certificate={name}");break;}
            }
            if let Some(i)=hit{by_certificate[i]+=1;}else{still_unknown.push((k,t));}
        }
        for (i,(name,_)) in certs.iter().enumerate(){
            eprintln!("frontier14 certificate {name} hits={}",by_certificate[i]);
        }
        let resolved=extended_exposed+extended_certified+extended_rescued+
            deeper_exposed+deeper_certified+by_certificate.iter().sum::<usize>()+still_unknown.len();
        assert_eq!(resolved,unknown);
        eprintln!("frontier14 residual_after_audited_certificates={}",still_unknown.len());
        assert_eq!(still_unknown.len(),97);
        // Preserve the full exact baseline for downstream structural work.
        // Root-to-mark path with side-subtree leaf counts is a diagnostic,
        // not an equivalence of reduction behavior.
        fn size(t:&Term)->usize {
            match t{Term::S=>1,Term::App(l,r)=>size(l)+size(r)}
        }
        fn signature(t:&Term,k:usize,out:&mut Vec<(char,usize)>){
            match t{
                Term::S=>assert_eq!(k,0),
                Term::App(l,r)=>{
                    let n=size(l);
                    if k<n{out.push(('L',size(r)));signature(l,k,out);}
                    else{out.push(('R',n));signature(r,k-n,out);}
                }
            }
        }
        let mut profiles=std::collections::BTreeMap::new();
        for (origin,tree) in &still_unknown{
            let mut sig=Vec::new();signature(tree,*origin,&mut sig);
            *profiles.entry(sig).or_insert(0usize)+=1;
            eprintln!("frontier14 baseline-residual origin={origin} tree={tree:?}");
        }
        for (sig,n) in profiles{eprintln!("frontier14 baseline-profile {sig:?} count={n}");}

        // Comp(D_i) allows protected subtrees to fill holes in a protected
        // skeleton. Audit each materialized quotient before using it.
        // Do not identify resource exhaustion with non-membership.
        let mut lifted=Vec::new();
        for (name,cert) in &certs{
            let Some(c)=cert.compositional_closure(300).unwrap() else{
                eprintln!("frontier14 lift construction-cap certificate={name}");continue;
            };
            let c=c.quotient().unwrap();
            let a=c.observation_audit().unwrap();
            assert_eq!((a.head_crossings,a.argument_crossings,a.bad_accepting),(0,0,0),
                "invalid lifted observation certificate {name}");
            eprintln!("frontier14 lift certificate={name} states={}",c.algebra.accept.len());
            lifted.push((*name,c));
        }
        let mut final_unknown=Vec::new();
        let mut lift_hits=std::collections::BTreeMap::new();
        for (origin,tree) in still_unknown{
            let x=mark(&tree,origin,&mut 0);
            let mut hit=None;
            for (name,c) in &lifted{
                if c.algebra.accept[c.eval(&x).unwrap()]{hit=Some((*name,"direct"));break;}
            }
            if hit.is_none(){
                for (name,c) in &lifted{
                    let z=head_reachable_states(c,&x,256,1024).unwrap();
                    if z.states.iter().zip(&c.algebra.accept).any(|(&a,&b)|a&&b){
                        hit=Some((*name,"reachable"));break;
                    }
                }
            }
            if let Some(key)=hit{
                *lift_hits.entry(key).or_insert(0usize)+=1;
                eprintln!("frontier14 lifted-hit origin={origin} certificate={} mode={}",key.0,key.1);
            }else{
                final_unknown.push((origin,tree));
            }
        }
        let n_hits=lift_hits.values().sum::<usize>();
        assert_eq!(n_hits+final_unknown.len(),97);
        for ((name,mode),n) in lift_hits{eprintln!("frontier14 lifted-count certificate={name} mode={mode} count={n}");}
        eprintln!("frontier14 after_lift hits={n_hits} unknown={}",final_unknown.len());
        for (origin,tree) in final_unknown{
            eprintln!("frontier14 final-residual origin={origin} tree={tree:?}");
        }
    }
}


/// W2-BO: bottom-up membership for the mutually recursive T14 grammar.
/// R ::= X | V R | A; A ::= R R | S S R A | S A A;
/// E ::= A H | E E; X = S V V, V = S(SS).
pub fn t14_observation_grammar(cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    const PURE:u16=1;const H:u16=2;const S:u16=4;const B:u16=8;
    const V:u16=16;const SV:u16=32;const X:u16=64;const R:u16=128;
    const A:u16=256;const BR:u16=512;const SA:u16=1024;const E:u16=2048;
    let has=|m:u16,b:u16|m&b!=0;
    materialize_symbolic(vec![PURE|S,H],cap,|&l,&r|{
        let mut m=0;
        if has(l,PURE)&&has(r,PURE){m|=PURE;}
        if has(l,S)&&has(r,S){m|=B;}
        if has(l,S)&&has(r,B){m|=V;}
        if has(l,S)&&has(r,V){m|=SV;}
        if has(l,SV)&&has(r,V){m|=X|R;}
        if has(l,V)&&has(r,R){m|=R;}
        if has(l,B)&&has(r,R){m|=BR;}
        if has(l,S)&&has(r,A){m|=SA;}
        if (has(l,R)&&has(r,R))||(has(l,BR)&&has(r,A))||(has(l,SA)&&has(r,A)){m|=A|R;}
        if (has(l,A)&&has(r,H))||(has(l,E)&&has(r,E)){m|=E;}
        m
    },|&m|has(m,PURE|H|E))
}

#[cfg(test)]
mod t14_grammar_tests{
    use super::*;
    use Template::{S,Hole};
    #[test] fn exact_t14_observation_grammar(){
        let a=t14_observation_grammar(100).unwrap().unwrap();
        assert_eq!(a.algebra.accept.len(),13);
        assert_eq!(a.algebra.accept.iter().filter(|&&b|b).count(),12);
        assert_eq!(a.observation_audit(),Ok(ObservationAudit{
            head_pairs:6,argument_pairs:50,head_crossings:0,argument_crossings:0,bad_accepting:0}));
        let m=a.quotient().unwrap();
        assert_eq!(m.algebra.accept.len(),11);
        assert_eq!(m.observation_audit(),Ok(ObservationAudit{
            head_pairs:6,argument_pairs:41,head_crossings:0,argument_crossings:0,bad_accepting:0}));
        let v=node(S,node(S,S));
        let t=node(node(node(node(S,node(S,v.clone())),node(S,v.clone())),v),Hole(0));
        assert_eq!(t.leaves().unwrap(),13);
        let u=t.contract(&symbolic_head_address(&t).unwrap(),100).unwrap();
        assert!(m.algebra.accept[m.eval(&u).unwrap()]);
        let base=unified_frontier_certificate(1000).unwrap().unwrap();
        let c=base.compositional_closure(1000).unwrap().unwrap().quotient().unwrap();
        assert!(!c.algebra.accept[c.eval(&u).unwrap()]);
    }
}


/// Extend the original unified seed by the independently sound T14 grammar.
pub fn t14_extended_certificate(cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    let Some(u)=unified_frontier_certificate(cap)? else{return Ok(None);};
    let Some(t)=t14_observation_grammar(cap)? else{return Ok(None);};
    let t=t.quotient()?;
    materialize_symbolic(vec![(u.algebra.leaf,t.algebra.leaf),(u.hole_states[0],t.hole_states[0])],
        cap,|l,r|(u.algebra.delta[l.0][r.0],t.algebra.delta[l.1][r.1]),
        |v|u.algebra.accept[v.0]||t.algebra.accept[v.1])
}

#[cfg(test)]
mod t14_extended_tests{
    use super::*;
    #[test] fn exact_extended_compositional_certificate(){
        let u=t14_extended_certificate(1000).unwrap().unwrap();
        assert_eq!(u.algebra.accept.len(),93);
        let u=u.quotient().unwrap();
        assert_eq!(u.algebra.accept.len(),93);
        let audit=u.observation_audit().unwrap();
        assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0));
        let c=u.compositional_closure(1000).unwrap().unwrap();
        assert_eq!(c.algebra.accept.len(),107);
        let c=c.quotient().unwrap();
        assert_eq!(c.algebra.accept.len(),65);
        assert_eq!(c.algebra.accept.iter().filter(|&&b|b).count(),64);
        let v=node(Template::S,node(Template::S,Template::S));
        let t=node(node(node(node(Template::S,node(Template::S,v.clone())),
            node(Template::S,v.clone())),v),Template::Hole(0));
        assert!(!c.algebra.accept[c.eval(&t).unwrap()]);
        let reduct=t.contract(&symbolic_head_address(&t).unwrap(),100).unwrap();
        assert!(c.algebra.accept[c.eval(&reduct).unwrap()]);
    }
}

// W2-BS: finite D-family certificates, reconstructed from explicit grammar rules.
// Each tuple is (name, original case IDs, grammar state count, binary productions,
// unit productions, S flag, H flag, observation flag, expected states/pairs).
// Grammar productions are independent; no equality between duplicated subtrees is assumed.
pub fn d_family_observation_grammar(case:usize,cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
    let (binary,unit,s,h,o):(&[(usize,usize,usize)],&[(usize,usize)],usize,usize,usize)=match case{
        1|7 => (&[(0,0,2),(2,0,3),(0,3,4),(4,4,5),(0,5,6),(0,1,7),(6,7,8),(0,8,8),(2,8,8),(0,2,9),(9,8,8),(4,8,8),(9,0,10),(0,10,11),(11,8,8),(3,8,8),(10,8,8),(0,8,12),(0,12,13),(13,0,8),(8,8,8),(14,15,8),(6,7,16),(16,8,14),(8,8,17),(17,8,14),(14,8,14),(14,15,14),(7,8,15),(5,8,18),(18,15,19),(3,8,20),(4,8,21),(20,21,22),(22,15,19),(12,12,23),(23,21,24),(24,15,19),(19,8,19),(19,15,19),(25,25,25),(0,1,26)],&[(0,25),(25,26),(1,26),(8,26),(14,26),(15,26),(19,26)],0,1,26), // T1/T7; S,H,_4,_3,_2,_1,_0,_5,G,_6,_8,_7,_10,_9,J,K,_11,_12,_13,Phase,_15,_16,_14,_18,_17,Pure,O
        2 => (&[(0,0,2),(2,0,3),(0,3,4),(4,2,5),(0,5,6),(0,1,7),(6,7,8),(0,8,8),(2,8,8),(0,2,9),(9,8,8),(4,8,8),(9,0,10),(0,10,11),(11,8,8),(3,8,8),(10,8,8),(0,8,12),(0,12,13),(13,0,8),(8,8,8),(14,15,8),(6,7,16),(16,8,14),(8,8,17),(17,8,14),(14,8,14),(14,15,14),(7,8,15),(5,8,18),(18,15,19),(3,8,20),(2,8,21),(20,21,22),(22,15,19),(12,12,23),(23,21,24),(24,15,19),(19,8,19),(19,15,19),(25,25,25),(0,1,26)],&[(0,25),(25,26),(1,26),(8,26),(14,26),(15,26),(19,26)],0,1,26), // T2; S,H,_4,_3,_2,_1,_0,_5,G,_6,_8,_7,_10,_9,J,K,_11,_12,_13,Phase,_15,_16,_14,_18,_17,Pure,O
        3 => (&[(0,0,2),(2,0,3),(0,3,4),(0,4,5),(5,0,6),(0,6,7),(0,1,8),(7,8,9),(0,9,9),(2,9,9),(0,2,10),(10,9,9),(4,9,9),(10,0,11),(0,11,12),(12,9,9),(3,9,9),(11,9,9),(0,9,13),(0,13,14),(14,0,9),(9,9,9),(15,16,9),(7,8,17),(17,9,15),(9,9,18),(18,9,15),(15,9,15),(15,16,15),(8,9,16),(6,9,19),(19,16,20),(4,9,21),(21,13,22),(22,16,20),(3,13,23),(9,13,24),(23,24,25),(25,16,20),(14,14,26),(26,24,27),(27,16,20),(13,24,28),(14,24,29),(28,29,30),(30,16,20),(20,9,20),(20,16,20),(31,31,31),(0,1,32)],&[(0,31),(31,32),(1,32),(9,32),(15,32),(16,32),(20,32)],0,1,32), // T3; S,H,_5,_4,_3,_2,_1,_0,_6,G,_7,_9,_8,_11,_10,J,K,_12,_13,_14,Phase,_16,_15,_18,_19,_17,_21,_20,_23,_24,_22,Pure,O
        4|6 => (&[(0,0,2),(2,2,3),(0,3,4),(4,0,5),(0,5,6),(0,1,7),(6,7,8),(0,8,8),(2,8,8),(0,2,9),(9,8,8),(2,0,10),(0,10,11),(11,8,8),(9,0,12),(0,12,13),(13,8,8),(10,8,8),(12,8,8),(0,8,14),(0,14,15),(15,0,8),(8,8,8),(16,17,8),(6,7,18),(18,8,16),(8,8,19),(19,8,16),(16,8,16),(16,17,16),(7,8,17),(5,8,20),(20,17,21),(3,8,22),(22,14,23),(23,17,21),(2,8,24),(14,24,25),(25,14,26),(26,17,21),(21,8,21),(21,17,21),(27,27,27),(0,1,28)],&[(0,27),(27,28),(1,28),(8,28),(16,28),(17,28),(21,28)],0,1,28), // T4/T6; S,H,_4,_3,_2,_1,_0,_5,G,_6,_8,_7,_10,_9,_12,_11,J,K,_13,_14,_15,Phase,_17,_16,_20,_19,_18,Pure,O
        5 => (&[(0,0,2),(0,2,3),(3,0,4),(0,4,5),(5,0,6),(0,6,7),(0,1,8),(7,8,9),(0,9,9),(2,9,9),(3,9,9),(2,0,10),(0,10,11),(11,9,9),(5,9,9),(10,9,9),(4,9,9),(0,9,12),(0,12,13),(13,0,9),(9,9,9),(14,15,9),(7,8,16),(16,9,14),(9,9,17),(17,9,14),(14,9,14),(14,15,14),(8,9,15),(6,9,18),(18,15,19),(4,9,20),(20,12,21),(21,15,19),(2,9,22),(22,12,23),(23,12,24),(24,15,19),(9,12,25),(13,25,26),(26,12,27),(27,15,19),(12,12,28),(25,12,29),(28,29,30),(30,15,19),(19,9,19),(19,15,19),(31,31,31),(0,1,32)],&[(0,31),(31,32),(1,32),(9,32),(14,32),(15,32),(19,32)],0,1,32), // T5; S,H,_5,_4,_3,_2,_1,_0,_6,G,_8,_7,_10,_9,J,K,_11,_12,_13,Phase,_15,_14,_18,_17,_16,_21,_20,_19,_23,_24,_22,Pure,O
        8|9 => (&[(0,0,2),(0,2,3),(3,0,4),(0,4,5),(5,5,6),(0,6,7),(0,1,8),(7,8,9),(0,9,9),(2,9,9),(3,9,9),(2,0,10),(0,10,11),(11,9,9),(5,9,9),(10,9,9),(4,9,9),(0,9,12),(0,12,13),(13,0,9),(9,9,9),(14,15,9),(7,8,16),(16,9,14),(9,9,17),(17,9,14),(14,9,14),(14,15,14),(8,9,15),(6,9,18),(18,15,19),(4,9,20),(5,9,21),(20,21,22),(22,15,19),(2,9,23),(23,12,24),(24,21,25),(25,15,19),(9,12,26),(13,26,27),(27,21,28),(28,15,19),(12,21,29),(26,21,30),(29,30,31),(31,15,19),(19,9,19),(19,15,19),(32,32,32),(0,1,33)],&[(0,32),(32,33),(1,33),(9,33),(14,33),(15,33),(19,33)],0,1,33), // T8/T9; S,H,_5,_4,_3,_2,_1,_0,_6,G,_8,_7,_10,_9,J,K,_11,_12,_13,Phase,_15,_16,_14,_19,_18,_17,_22,_21,_20,_24,_25,_23,Pure,O
        10|11|12|13 => (&[(0,0,2),(2,0,3),(0,3,4),(4,0,5),(0,5,6),(0,1,7),(6,7,8),(0,8,8),(2,8,8),(0,2,9),(9,8,8),(4,8,8),(9,0,10),(0,10,11),(11,8,8),(3,8,8),(10,8,8),(0,8,12),(0,12,13),(13,0,8),(8,8,8),(14,15,8),(6,7,16),(16,8,14),(8,8,17),(17,8,14),(14,8,14),(14,15,14),(7,8,15),(5,8,18),(18,15,19),(3,8,20),(20,12,21),(21,15,19),(12,12,22),(22,12,23),(23,15,19),(19,8,19),(19,15,19),(24,24,24),(0,1,25)],&[(0,24),(24,25),(1,25),(8,25),(14,25),(15,25),(19,25)],0,1,25), // T10–T13; S,H,_4,_3,_2,_1,_0,_5,G,_6,_8,_7,_10,_9,J,K,_11,_12,_13,Phase,_15,_14,_17,_16,Pure,O
        _=>return Err(Error::InvalidAutomaton)
    };
    let close=|mut m:u64|{loop{let old=m;for &(a,b) in unit{if m&(1u64<<a)!=0{m|=1u64<<b;}}if old==m{return m;}}};
    materialize_symbolic(vec![close(1u64<<s),close(1u64<<h)],cap,|&l,&r|{
        let mut m=0u64;
        for &(a,b,c) in binary{if l&(1u64<<a)!=0&&r&(1u64<<b)!=0{m|=1u64<<c;}}
        close(m)
    },|&m|m&(1u64<<o)!=0)
}
#[cfg(test)]
mod d_family_grammar_tests{
    use super::*;
    fn parse(t:&str)->Template{
        fn go(b:&mut std::slice::Iter<'_,u8>)->Template{match b.next().copied().unwrap(){
            b'S'=>Template::S,b'H'=>Template::Hole(0),b'('=>{let l=go(b);let r=go(b);assert_eq!(b.next(),Some(&b')'));node(l,r)},_=>panic!("invalid template")
        }}
        go(&mut t.as_bytes().iter())
    }
    #[test] fn all_thirteen_d_family_inputs_have_exact_observation_certificates(){
        let cases=[
            (1,"(((S(SS))S)((S(((SS)S)((SS)S)))(SH)))",1,30,35,296),
            (2,"(((S(SS))S)((S((S((SS)S))(SS)))(SH)))",0,30,34,297),
            (3,"(((S(SS))S)((S((S(S((SS)S)))S))(SH)))",0,38,50,488),
            (4,"(((S(SS))S)((S((S((SS)(SS)))S))(SH)))",0,32,36,276),
            (5,"(((S(SS))S)((S((S((S(SS))S))S))(SH)))",0,39,68,654),
            (6,"(((S(SS))S)((S((S(((SS)S)S))S))(SH)))",1,32,36,276),
            (7,"(((S(SS))S)((S(((S(SS))(SS))S))(SH)))",2,30,35,296),
            (8,"(((S(SS))S)((S((((SS)S)(SS))S))(SH)))",3,40,69,691),
            (9,"(((S(SS))S)((S((((S(SS))S)S)S))(SH)))",4,40,69,691),
            (10,"(((S(SS))(SS))((S((S((SS)S))S))(SH)))",1,29,34,266),
            (11,"((((SS)S)(SS))((S((S((SS)S))S))(SH)))",2,29,34,266),
            (12,"((((S(SS))S)S)((S((S((SS)S))S))(SH)))",3,29,34,266),
            (13,"((((SS)S)(S((S((S((SS)S))S))(SH))))S)",3,29,34,266),
        ];
        for (id,input,depth,n,hp,ap) in cases{
            let a=d_family_observation_grammar(id,100).unwrap().unwrap();
            assert_eq!(a.algebra.accept.len(),n);
            assert_eq!(a.observation_audit(),Ok(ObservationAudit{head_pairs:hp,argument_pairs:ap,
                head_crossings:0,argument_crossings:0,bad_accepting:0}));
            let t=parse(input);assert_eq!(t.leaves().unwrap(),13);
            let mut seen=HashSet::from([t.clone()]);let mut q=VecDeque::from([(t,0)]);
            let mut hit=false;
            while let Some((v,d))=q.pop_front(){
                if a.algebra.accept[a.eval(&v).unwrap()]{hit=true;break;}
                if d==depth{continue;}
                for p in v.redexes(){if let Ok(u)=v.contract(&p,1000){if seen.insert(u.clone()){q.push_back((u,d+1));}}}
            }
            assert!(hit,"T{id} did not enter audited grammar");
        }
    }
}


// W2-CN: synthesize candidate D-family observation grammars from an opaque
// macro trace. The generator is only a heuristic; the exact observation
// audit, not the shape of a finite trace, is the acceptance criterion.
#[cfg(test)]
mod frontier14_macro_synthesis {
    use super::*;
    use Template::{S,Hole,App};
    const G:usize=2; const J:usize=3; const K:usize=4;
    const PH:usize=5; const PURE:usize=6; const O:usize=7;

    fn parse(s:&str)->Template {
        fn go(b:&mut std::slice::Iter<'_,u8>)->Template{
            match b.next().copied().expect("template leaf"){
                b'S'=>S,b'H'=>Hole(0),
                b'('=>{let l=go(b);let r=go(b);assert_eq!(b.next(),Some(&b')'));node(l,r)},
                _=>panic!("invalid template")
            }
        }
        let mut b=s.as_bytes().iter();let t=go(&mut b);assert!(b.next().is_none());t
    }
    fn encode(t:&Template)->String{
        match t{S=>"S".into(),Hole(0)=>"H".into(),Hole(_)=>panic!("unexpected hole"),
            App(l,r)=>format!("({}{})",encode(l),encode(r))}
    }

    struct Grammar{
        bin:Vec<(usize,usize,usize)>,unit:Vec<(usize,usize)>,
        aux:std::collections::HashMap<(usize,usize),usize>,next:usize,
    }
    impl Grammar{
        fn new()->Self{Self{bin:vec![],unit:vec![],aux:Default::default(),next:8}}
        // Hole labels here are nonterminal IDs, not actual marked leaves.
        fn pattern(&mut self,t:&Template)->Option<usize>{
            match t{
                S=>Some(0),Hole(i)=>Some(*i),
                App(l,r)=>{
                    let l=self.pattern(l)?;let r=self.pattern(r)?;
                    if let Some(&q)=self.aux.get(&(l,r)){return Some(q);}
                    if self.next>=512{return None;}
                    let q=self.next;self.next+=1;
                    self.aux.insert((l,r),q);self.bin.push((l,r,q));Some(q)
                }
            }
        }
        fn rule(&mut self,q:usize,t:Template)->Option<()>{
            let p=self.pattern(&t)?;self.unit.push((p,q));Some(())
        }
        fn algebra(&self)->Result<Option<SymbolicAlgebra>,Error>{
            type Mask=[u64;8];
            fn has(m:&Mask,q:usize)->bool{m[q/64]&(1u64<<(q%64))!=0}
            fn insert(m:&mut Mask,q:usize){m[q/64]|=1u64<<(q%64);}
            let close=|mut m:Mask|{loop{let old=m;
                for &(a,b) in &self.unit{if has(&m,a){insert(&mut m,b);}}
                if old==m{return m;}
            }};
            let mut s=[0;8];insert(&mut s,0);let mut h=[0;8];insert(&mut h,1);
            materialize_symbolic(vec![close(s),close(h)],500,|l,r|{
                let mut m=[0;8];
                for &(a,b,c) in &self.bin{
                    if has(l,a)&&has(r,b){insert(&mut m,c);}
                }
                close(m)
            },|m|has(m,O))
        }
    }
    fn candidate_with_pure_prefix(p:&Template,generic:bool)->Option<Grammar>{
        candidate_extended(p,generic,false)
    }
    fn candidate_extended(p:&Template,generic:bool,extend:bool)->Option<Grammar>{
        candidate_shield(p,generic,extend,false)
    }
    fn candidate_shield(p:&Template,generic:bool,extend:bool,wide_shield:bool)->Option<Grammar>{
        let b=node(S,S);let v=node(S,b.clone());
        let a=node(b.clone(),S);let l0=node(v.clone(),S);
        let sh=node(S,Hole(1));
        let shield=if wide_shield{node(b.clone(),sh.clone())}else{sh.clone()};
        let d=node(node(S,p.clone()),shield.clone());
        let g=Hole(G);let j=Hole(J);let k=Hole(K);let ph=Hole(PH);
        let mut q=Grammar::new();
        q.rule(PURE,S)?;q.rule(PURE,node(Hole(PURE),Hole(PURE)))?;
        for x in [Hole(PURE),Hole(1),sh.clone(),g.clone(),j.clone(),k.clone(),ph.clone()]{
            q.rule(O,x)?;
        }
        for x in [d.clone(),node(S,g.clone()),node(b.clone(),g.clone()),
            node(v,g.clone()),node(node(S,a.clone()),g.clone()),
            node(node(S,l0.clone()),g.clone()),node(a,g.clone()),node(l0,g.clone()),
            node(node(S,node(S,g.clone())),S),
            node(g.clone(),g.clone()),node(j.clone(),k.clone()),j.clone()]{
            q.rule(G,x)?;
        }
        // Any pure prefix can carry a G argument. For Q pure, either
        // Q takes a head step to a pure Q', or Q is S-headed with
        // arity <= 2. The arity-two contraction yields (a G)(b G)
        // with a,b pure. The finite audit checks the entire combined
        // grammar, including all interactions with the fixed D macro.
        if generic{q.rule(G,node(Hole(PURE),g.clone()))?;}
        q.rule(K,node(sh.clone(),g.clone()))?;
        if wide_shield{
            q.rule(O,shield.clone())?;
            q.rule(K,node(shield,g.clone()))?;
            q.rule(K,node(node(S,g.clone()),node(sh,g.clone())))?;
        }
        for x in [node(d,g.clone()),node(node(g.clone(),g.clone()),g.clone()),
            node(j.clone(),g.clone()),node(j,k.clone())]{q.rule(J,x)?;}
        q.rule(PH,node(ph.clone(),g.clone()))?;
        q.rule(PH,node(ph.clone(),k.clone()))?;
        if extend{
            // Permanently active prefixes may also carry pure trailing
            // arguments. Never extend arbitrary G by a pure suffix.
            q.rule(J,node(Hole(J),Hole(PURE)))?;
            q.rule(PH,node(ph,Hole(PURE)))?;
        }
        let mut t=node(p.clone(),g.clone());
        // Include every pre-exit phase with a frozen K suffix. Repeated
        // occurrences of G are independent; no equality assumption.
        for _ in 0..if extend{64}else{32}{
            let (h,args)=observation_spine(&t);
            if h==&g{return Some(q);}
            if extend&&h==&S&&args.len()==2{
                // The formerly skipped two-argument exit consumes K in
                // one contraction. Include this phase and let the exact
                // closure audit decide whether its reduct is admissible.
                q.rule(PH,node(t,k.clone()))?;
                return Some(q);
            }
            let addr=symbolic_head_address(&t)?;
            q.rule(PH,node(t.clone(),k.clone()))?;
            t=t.contract(&addr,if extend{2048}else{256}).ok()?;
        }
        None
    }
    fn macro_arg(t:&Template)->Option<Template>{
        let l0=node(node(S,node(S,S)),S);
        let App(l,r)=t else{return None;};
        if l.as_ref()!=&l0{return None;}
        let App(a,b)=r.as_ref() else{return None;};
        if b.as_ref()!=&node(S,Hole(0)){return None;}
        let App(s,p)=a.as_ref() else{return None;};
        if s.as_ref()!=&S{return None;}
        Some(p.as_ref().clone())
    }

    // Targeted replay avoids repeating the already verified Catalan sweep.
    // Full reproduction: cargo test --release fourteen_leaf_full_frontier_replay -- --ignored --nocapture
    #[test]
    #[ignore = "targeted fourteen-leaf recurrence grammar synthesis"]
    fn fourteen_leaf_macro19_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL84.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),84);
        assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),84);
        assert!(ts.iter().all(|t|t.leaves()==Ok(14)));
        let mut candidates=0;let mut audited=0;let mut rejected=0;let mut capped=0;
        let mut certificates=Vec::new();
        for t in &ts{
            let Some(p)=macro_arg(t) else{continue;};
            assert_eq!(p.leaves(),Ok(7));
            candidates+=1;
            let Some(g)=candidate_with_pure_prefix(&p,false) else{capped+=1;eprintln!("frontier14 macro construction skipped P={}",encode(&p));continue;};
            let Some(a)=g.algebra().unwrap() else{capped+=1;eprintln!("frontier14 macro state cap P={}",encode(&p));continue;};
            let a=a.quotient().unwrap();let audit=a.observation_audit().unwrap();
            if (audit.head_crossings,audit.argument_crossings,audit.bad_accepting)!=(0,0,0){
                rejected+=1;eprintln!("frontier14 macro rejected P={} audit={audit:?}",encode(&p));continue;
            }
            audited+=1;
            eprintln!("frontier14 macro audited P={} states={}",encode(&p),a.algebra.accept.len());
            certificates.push((encode(&p),a));
        }
        assert_eq!(candidates,49);assert_eq!(audited+rejected+capped,candidates);
        let mut hits=0;
        for t in &ts{
            // Every positive direct result comes from an audited recognizer.
            // Try reachable entry only into that term's own macro grammar,
            // avoiding a large cross-product reachability sweep.
            let mut hit=certificates.iter().find(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]).map(|(p,_)|(p.as_str(),"direct"));
            if hit.is_none(){
                if let Some(p)=macro_arg(t){
                    let p=encode(&p);
                    if let Some((name,a))=certificates.iter().find(|(name,_)|*name==p){
                        let z=head_reachable_states(a,t,512,2048).unwrap();
                        if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){hit=Some((name.as_str(),"reachable"));}
                    }
                }
            }
            if let Some((p,mode))=hit{hits+=1;eprintln!("frontier14 macro-hit P={p} mode={mode} tree={}",encode(t));}
            else{eprintln!("frontier14 macro-residual {}",encode(t));}
        }
        eprintln!("frontier14 macro-summary candidates={candidates} audited={audited} rejected={rejected} skipped={capped} hits={hits} unknown={}",ts.len()-hits);
    }

    // W2-CO: generalize G by the single production Pure G. This
    // addresses missing pure prefixes in opaque macro exit arguments.
    // The language may still be invalid for particular P: exact
    // observation audits remain mandatory.
    #[test]
    #[ignore = "targeted generic pure-prefix recurrence grammar"]
    fn fourteen_leaf_generic24_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL65.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),65);
        assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),65);
        assert!(ts.iter().all(|t|t.leaves()==Ok(14)));
        let mut certificates=Vec::new();
        let (mut candidates,mut audited,mut rejected,mut skipped)=(0,0,0,0);
        for t in &ts{
            let Some(p)=macro_arg(t) else{continue;};
            candidates+=1;
            let Some(g)=candidate_with_pure_prefix(&p,true) else{
                skipped+=1;eprintln!("frontier14 generic skipped P={}",encode(&p));continue;
            };
            let Some(a)=g.algebra().unwrap() else{
                skipped+=1;eprintln!("frontier14 generic cap P={}",encode(&p));continue;
            };
            let a=a.quotient().unwrap();let audit=a.observation_audit().unwrap();
            if (audit.head_crossings,audit.argument_crossings,audit.bad_accepting)!=(0,0,0){
                rejected+=1;eprintln!("frontier14 generic rejected P={} audit={audit:?}",encode(&p));continue;
            }
            audited+=1;
            eprintln!("frontier14 generic audited P={} states={}",encode(&p),a.algebra.accept.len());
            certificates.push((encode(&p),a));
        }
        assert_eq!(candidates,30);assert_eq!(audited+rejected+skipped,candidates);
        let mut hits=0;
        for t in &ts{
            if let Some((p,a))=certificates.iter().find(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]){
                hits+=1;
                eprintln!("frontier14 generic-hit P={p} tree={} state={}",encode(t),a.eval(t).unwrap());
            }else{eprintln!("frontier14 generic-residual {}",encode(t));}
        }
        eprintln!("frontier14 generic-summary candidates={candidates} audited={audited} rejected={rejected} skipped={skipped} hits={hits} unknown={}",ts.len()-hits);

        // Export deterministic finite machines for later kernel replay,
        // including the nineteen earlier direct-entry proofs.
        let original=include_str!("../../FRONTIER14_MACRO19.txt");
        for line in original.lines(){
            let p=line.strip_prefix("P=").unwrap().split_once(" mode=direct tree=").unwrap();
            let pt=parse(p.0);let t=parse(p.1);
            let a=candidate_with_pure_prefix(&pt,false).unwrap().algebra().unwrap().unwrap().quotient().unwrap();
            let audit=a.observation_audit().unwrap();
            assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0));
            assert!(a.algebra.accept[a.eval(&t).unwrap()]);
            eprintln!("frontier14 kernel-export family=original P={} tree={} leaf={} hole={} accept={:?} delta={:?}",
                p.0,p.1,a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
        }
        for (p,a) in &certificates{
            eprintln!("frontier14 kernel-export family=generic P={p} leaf={} hole={} accept={:?} delta={:?}",
                a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
        }
    }


    // Find fixed D = S P (S H) anywhere in a remaining template.
    fn find_macros(t:&Template,out:&mut std::collections::BTreeSet<String>){
        if let App(l,r)=t{
            if r.as_ref()==&node(S,Hole(0)){
                if let App(s,p)=l.as_ref(){
                    if s.as_ref()==&S && !encode(p).contains('H'){
                        out.insert(encode(p));
                    }
                }
            }
            find_macros(l,out);find_macros(r,out);
        }
    }

    #[test]
    #[ignore = "targeted extended recurrence suffix and macro-exit campaign"]
    fn fourteen_leaf_suffix15_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL41.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),41);
        assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),41);
        let mut ps=std::collections::BTreeSet::new();
        for t in &ts{find_macros(t,&mut ps);}
        let mut certs=Vec::new();let mut skipped=0;let mut rejected=0;
        for p in &ps{
            let pt=parse(p);
            let Some(g)=candidate_extended(&pt,true,true) else{
                skipped+=1;eprintln!("frontier14 suffix skipped P={p}");continue;
            };
            let Some(a)=g.algebra().unwrap() else{
                skipped+=1;eprintln!("frontier14 suffix cap P={p}");continue;
            };
            let a=a.quotient().unwrap();let audit=a.observation_audit().unwrap();
            if (audit.head_crossings,audit.argument_crossings,audit.bad_accepting)!=(0,0,0){
                rejected+=1;eprintln!("frontier14 suffix rejected P={p} audit={audit:?}");continue;
            }
            eprintln!("frontier14 suffix audited P={p} states={}",a.algebra.accept.len());
            certs.push((p.clone(),a));
        }
        assert_eq!(ps.len(),certs.len()+skipped+rejected);
        let mut hits=0;let mut direct=0;let mut exposed=0;
        for t in &ts{
            let mut hit=certs.iter().position(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]);
            let mut mode="direct";
            if hit.is_none(){
                let mut local=std::collections::BTreeSet::new();find_macros(t,&mut local);
                for (i,(p,a)) in certs.iter().enumerate(){
                    if !local.contains(p){continue;}
                    let z=head_reachable_states(a,t,512,2048).unwrap();
                    if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){hit=Some(i);mode="reachable";break;}
                }
            }
            if let Some(i)=hit{
                hits+=1;direct+=usize::from(mode=="direct");
                let (p,a)=&certs[i];
                eprintln!("frontier14 suffix-hit P={p} mode={mode} tree={}",encode(t));
                if mode=="direct"{
                    eprintln!("frontier14 suffix-kernel P={p} tree={} leaf={} hole={} accept={:?} delta={:?}",
                        encode(t),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
                }
            }else{
                // A bounded contextual BFS may supply a concrete exposure
                // witness; budget exhaustion does not classify the term.
                let mut seen=HashSet::from([t.clone()]);let mut todo=VecDeque::from([(t.clone(),Vec::<Vec<Side>>::new())]);
                let mut witness=None;
                while let Some((v,path))=todo.pop_front(){
                    if !v.protected(){witness=Some(path);break;}
                    if path.len()>=8||seen.len()>=4096{continue;}
                    for r in v.redexes(){
                        if let Ok(u)=v.contract(&r,512){
                            if seen.len()<4096&&seen.insert(u.clone()){
                                let mut q=path.clone();q.push(r);todo.push_back((u,q));
                            }
                        }
                    }
                }
                if let Some(path)=witness{exposed+=1;eprintln!("frontier14 suffix-exposed tree={} path={path:?}",encode(t));}
                else{eprintln!("frontier14 suffix-residual {}",encode(t));}
            }
        }
        eprintln!("frontier14 suffix-summary candidates={} audited={} rejected={rejected} skipped={skipped} hits={hits} direct={direct} exposed={exposed} unknown={}",ps.len(),certs.len(),ts.len()-hits-exposed);
    }


    // W2-CQ: extend the T14 R/A/E invariant to protected trailing
    // payloads H and S H, and arbitrary PURE suffixes of active E.
    fn tower_suffix_certificate()->Result<SymbolicAlgebra,Error>{
        let b=node(S,S);let v=node(S,b.clone());let x=node(node(S,v.clone()),v.clone());
        let r=Hole(8);let a=Hole(9);let e=Hole(10);let payload=Hole(11);
        let mut q=Grammar::new();q.next=12;
        q.rule(PURE,S).unwrap();q.rule(PURE,node(Hole(PURE),Hole(PURE))).unwrap();
        q.rule(8,x).unwrap();q.rule(8,node(v,r.clone())).unwrap();q.rule(8,a.clone()).unwrap();
        q.rule(9,node(r.clone(),r.clone())).unwrap();
        q.rule(9,node(node(b,r),a.clone())).unwrap();
        q.rule(9,node(node(S,a.clone()),a.clone())).unwrap();
        q.rule(11,Hole(1)).unwrap();q.rule(11,node(S,Hole(1))).unwrap();
        q.rule(10,node(a,payload.clone())).unwrap();
        q.rule(10,node(e.clone(),e.clone())).unwrap();
        q.rule(10,node(e.clone(),Hole(PURE))).unwrap();
        for x in [Hole(PURE),payload,e]{q.rule(O,x).unwrap();}
        q.algebra()?.ok_or(Error::InvalidAutomaton)?.quotient()
    }

    #[test]
    #[ignore = "targeted tower and wider frozen-shield campaign"]
    fn fourteen_leaf_tower2_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL26.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),26);assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),26);
        let mut certs=Vec::new();
        let tower=tower_suffix_certificate().unwrap();let a=tower.observation_audit().unwrap();
        assert_eq!((a.head_crossings,a.argument_crossings,a.bad_accepting),(0,0,0));
        eprintln!("frontier14 tower states={} audit={a:?}",tower.algebra.accept.len());
        certs.push(("tower-suffix".to_string(),tower));
        let p=parse("(S((SS)S))"); // overwritten below by exact six-leaf prefix from residual
        let first=&ts[0];
        let App(_,right)=first else{panic!("expected macro")};
        let App(left,shield)=right.as_ref() else{panic!("expected shield")};
        let App(s0,p0)=left.as_ref() else{panic!("expected S P")};
        assert_eq!(s0.as_ref(),&S);
        assert_eq!(shield.as_ref(),&parse("((SS)(SH))"));
        assert_ne!(p0.as_ref(),&p);
        let p=p0.as_ref().clone();
        if let Some(g)=candidate_shield(&p,true,true,true){
            if let Some(a)=g.algebra().unwrap(){
                let a=a.quotient().unwrap();let audit=a.observation_audit().unwrap();
                eprintln!("frontier14 shield P={} states={} audit={audit:?}",encode(&p),a.algebra.accept.len());
                if (audit.head_crossings,audit.argument_crossings,audit.bad_accepting)==(0,0,0){
                    certs.push(("wide-shield".to_string(),a));
                }
            }
        }
        let mut hits=0;
        for t in &ts{
            let mut hit=None;
            for (name,a) in &certs{
                if a.algebra.accept[a.eval(t).unwrap()]{
                    hit=Some((name,"direct"));break;
                }
                let z=head_reachable_states(a,t,1024,2048).unwrap();
                if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){
                    hit=Some((name,"reachable"));break;
                }
            }
            if let Some((name,mode))=hit{
                hits+=1;eprintln!("frontier14 tower-hit certificate={name} mode={mode} tree={}",encode(t));
            }else{eprintln!("frontier14 tower-residual {}",encode(t));}
        }
        eprintln!("frontier14 tower-summary hits={hits} unknown={}",ts.len()-hits);
    }


    // W2-CR: compositional substitution of the new audited languages.
    // Only exact finite observation closure is accepted; bounded reachable
    // searches can establish entry but never refute it.
    #[test]
    #[ignore = "targeted compositional closure of synthesized recurrence languages"]
    fn fourteen_leaf_new_lift_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL24.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),24);assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),24);
        let mut ps=std::collections::BTreeSet::new();
        for t in include_str!("../../FRONTIER14_RESIDUAL84.txt").lines().map(parse){
            find_macros(&t,&mut ps);
        }
        let mut lifted:Vec<(String,SymbolicAlgebra)>=vec![];
        let mut capped=0usize;
        let mut accepted_seeds=0usize;
        let mut add=|name:String,a:SymbolicAlgebra|{
            let audit=a.observation_audit().unwrap();
            if (audit.head_crossings,audit.argument_crossings,audit.bad_accepting)!=(0,0,0){return;}
            accepted_seeds+=1;
            // Deduplicate exact quotiented transition tables when possible.
            if let Some(c)=a.compositional_closure(500).unwrap(){
                let c=c.quotient().unwrap();
                let au=c.observation_audit().unwrap();
                assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
                if lifted.iter().any(|(_,b)|b.algebra.leaf==c.algebra.leaf&&b.hole_states==c.hole_states&&b.algebra.accept==c.algebra.accept&&b.algebra.delta==c.algebra.delta){return;}
                eprintln!("frontier14 new-lift certificate={name} states={}",c.algebra.accept.len());
                lifted.push((name,c));
            }else{capped+=1;eprintln!("frontier14 new-lift cap certificate={name}");}
        };
        for p in &ps{
            let pt=parse(p);
            for (generic,extend,label) in [(false,false,"original"),(true,false,"generic"),(true,true,"suffix")]{
                if let Some(g)=candidate_extended(&pt,generic,extend){
                    if let Some(a)=g.algebra().unwrap(){
                        add(format!("{label}:{p}"),a.quotient().unwrap());
                    }
                }
            }
        }
        add("tower".to_string(),tower_suffix_certificate().unwrap());
        let p=parse("((S((SS)S))S)");
        if let Some(g)=candidate_shield(&p,true,true,true){
            if let Some(a)=g.algebra().unwrap(){add("wide-shield".to_string(),a.quotient().unwrap());}
        }
        eprintln!("frontier14 new-lift seeds={accepted_seeds} distinct={} capped={capped}",lifted.len());
        let mut direct=0;let mut reachable=0;
        for t in &ts{
            let mut hit=lifted.iter().position(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]);
            let mut mode="direct";
            if hit.is_none(){
                // Related D macros first; other certificates are still tried
                // if the exact name is absent or these searches do not hit.
                let mut local=std::collections::BTreeSet::new();find_macros(t,&mut local);
                for related in [true,false]{
                    for (i,(name,a)) in lifted.iter().enumerate(){
                        let is_related=name.split_once(':').map(|(_,p)|local.contains(p)).unwrap_or(false);
                        if is_related!=related{continue;}
                        let z=head_reachable_states(a,t,256,1024).unwrap();
                        if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){
                            hit=Some(i);mode="reachable";break;
                        }
                    }
                    if hit.is_some(){break;}
                }
            }
            if let Some(i)=hit{
                if mode=="direct"{direct+=1;}else{reachable+=1;}
                let (name,a)=&lifted[i];
                eprintln!("frontier14 new-lift-hit certificate={name} mode={mode} tree={}",encode(t));
                // Export a short concrete entry path if one is available.
                let mut witness=None;
                let mut seen=HashSet::from([t.clone()]);
                let mut todo=VecDeque::from([(t.clone(),Vec::<Vec<Side>>::new())]);
                while let Some((v,path))=todo.pop_front(){
                    if a.algebra.accept[a.eval(&v).unwrap()]{witness=Some((v,path));break;}
                    if path.len()>=8||seen.len()>=4096{continue;}
                    for r in v.redexes(){
                        if let Ok(u)=v.contract(&r,512){
                            if seen.len()<4096&&seen.insert(u.clone()){
                                let mut q=path.clone();q.push(r);todo.push_back((u,q));
                            }
                        }
                    }
                }
                if let Some((entry,path))=witness{
                    eprintln!("frontier14 new-lift-kernel certificate={name} tree={} entry={} path={path:?} leaf={} hole={} accept={:?} delta={:?}",
                        encode(t),encode(&entry),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
                }
            }else{eprintln!("frontier14 new-lift-residual {}",encode(t));}
        }
        eprintln!("frontier14 new-lift-summary direct={direct} reachable={reachable} unknown={}",ts.len()-direct-reachable);
    }


    // W2-CS: salvage useful state partitions even from rejected grammars.
    fn product_partition(a:&SymbolicAlgebra,b:&SymbolicAlgebra,cap:usize)->Result<Option<SymbolicAlgebra>,Error>{
        materialize_symbolic(vec![(a.algebra.leaf,b.algebra.leaf),(a.hole_states[0],b.hole_states[0])],cap,
            |l,r|(a.algebra.delta[l.0][r.0],b.algebra.delta[l.1][r.1]),|_|false)
    }
    fn certified_kernel(a:&SymbolicAlgebra)->SymbolicAlgebra{
        let k=a.observation_safety_kernel().unwrap();
        let au=k.observation_audit().unwrap();
        assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
        let prior=a.observation_audit().unwrap();
        if (prior.head_crossings,prior.argument_crossings,prior.bad_accepting)==(0,0,0){
            let live=a.realized().unwrap();
            assert!(a.algebra.accept.iter().enumerate().all(|(i,&v)|!live[i]||!v||k.algebra.accept[i]));
        }
        let k=k.quotient().unwrap();
        let au=k.observation_audit().unwrap();
        assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
        k
    }
    #[test]
    #[ignore = "targeted greatest observation safety kernel and partition refinement"]
    fn fourteen_leaf_safety_kernel_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL24.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),24);
        let mut ps=std::collections::BTreeSet::new();
        for t in &ts{find_macros(t,&mut ps);}
        let mut raw=Vec::new();
        for p in &ps{
            let pt=parse(p);
            for (generic,extend,label) in [(false,false,"original"),(true,false,"generic"),(true,true,"suffix")]{
                if let Some(g)=candidate_extended(&pt,generic,extend){
                    if let Some(a)=g.algebra().unwrap(){raw.push((format!("{label}:{p}"),a));}
                }
            }
        }
        raw.push(("tower".to_string(),tower_suffix_certificate().unwrap()));
        let p=parse("((S((SS)S))S)");
        if let Some(g)=candidate_shield(&p,true,true,true){
            if let Some(a)=g.algebra().unwrap(){raw.push(("wide-shield".to_string(),a));}
        }
        let mut kernels:Vec<(String,SymbolicAlgebra)>=Vec::new();
        let mut add=|name:String,k:SymbolicAlgebra|{
            if kernels.iter().any(|(_,b)|
                b.algebra.leaf==k.algebra.leaf&&b.hole_states==k.hole_states&&
                b.algebra.accept==k.algebra.accept&&b.algebra.delta==k.algebra.delta){return;}
            kernels.push((name,k));
        };
        for (name,a) in &raw{add(name.clone(),certified_kernel(a));}
        let mut products=0;let mut caps=0;
        for i in 0..raw.len(){for j in i+1..raw.len(){
            let (an,a)=&raw[i];let (bn,b)=&raw[j];
            let ap=an.split_once(':').map(|(_,p)|p);
            let bp=bn.split_once(':').map(|(_,p)|p);
            if !(ap.is_some()&&ap==bp||an=="tower"||bn=="tower"){continue;}
            match product_partition(a,b,180).unwrap(){
                Some(p)=>{products+=1;add(format!("{an}+{bn}"),certified_kernel(&p));}
                None=>caps+=1,
            }
        }}
        eprintln!("frontier14 kernel-summary-partitions raw={} products={products} caps={caps} distinct={}",raw.len(),kernels.len());
        let mut direct=0;let mut reachable=0;
        for t in &ts{
            let mut hit=kernels.iter().position(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]);
            let mut mode="direct";
            if hit.is_none(){
                for (i,(_,a)) in kernels.iter().enumerate(){
                    let z=head_reachable_states(a,t,256,1024).unwrap();
                    if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){
                        hit=Some(i);mode="reachable";break;
                    }
                }
            }
            if let Some(i)=hit{
                if mode=="direct"{direct+=1;}else{reachable+=1;}
                let (name,a)=&kernels[i];
                eprintln!("frontier14 kernel-hit certificate={name} mode={mode} tree={}",encode(t));
                if mode=="direct"{
                    eprintln!("frontier14 kernel-machine certificate={name} tree={} leaf={} hole={} accept={:?} delta={:?}",
                        encode(t),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
                }
            }else{eprintln!("frontier14 kernel-residual {}",encode(t));}
        }
        eprintln!("frontier14 kernel-summary direct={direct} reachable={reachable} unknown={}",ts.len()-direct-reachable);
    }


    // W2-CT: pure-prefix recurrent core. Unlike the D macro, Q is
    // pure, so G can contain Q itself and J may carry *any* safe O
    // suffix. The grammar is accepted only after exact finite audit.
    fn pure_prefix_recurrence(q0:&Template)->Option<Grammar>{
        let mut q=q0.clone();
        let mut phases=Vec::new();
        for _ in 0..32{
            let Some(addr)=symbolic_head_address(&q) else{break;};
            phases.push(q.clone());
            q=q.contract(&addr,2048).ok()?;
        }
        let (h,args)=observation_spine(&q);
        if h!=&S||args.len()!=2{return None;}
        let g=Hole(G);let j=Hole(J);let k=Hole(K);let o=Hole(O);
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(Hole(PURE),Hole(PURE)))?;
        for x in [Hole(PURE),Hole(1),node(S,Hole(1)),g.clone(),j.clone(),k.clone()]{
            gr.rule(O,x)?;
        }
        for x in [q.clone(),node(Hole(PURE),g.clone()),node(g.clone(),g.clone()),j.clone()]{
            gr.rule(G,x)?;
        }
        for p in phases{gr.rule(G,p)?;}
        gr.rule(K,node(node(S,Hole(1)),g.clone()))?;
        for x in [node(q.clone(),g.clone()),node(node(g.clone(),g.clone()),g.clone()),node(j,o)]{
            gr.rule(J,x)?;
        }
        // For each original and head-normal Q, record the finite opaque
        // Q Z prefix to the first Z-headed exit. Independent occurrences
        // of the nonterminal G are intentional.
        for p in [q,q0.clone()]{
            let mut t=node(p,g.clone());let mut exited=false;
            for _ in 0..40{
                let (h,_)=observation_spine(&t);
                if h==&g{exited=true;break;}
                let addr=symbolic_head_address(&t)?;
                gr.rule(J,t.clone())?;
                t=t.contract(&addr,2048).ok()?;
            }
            if !exited{return None;}
        }
        Some(gr)
    }

    #[test]
    #[ignore = "targeted pure-prefix recurrent core"]
    fn fourteen_leaf_pure_prefix5_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL24.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),24);
        let mut certs=Vec::new();
        for i in 16..20{
            let (h,args)=observation_spine(&ts[i]);
            assert_eq!(h,&S);assert_eq!(args.len(),4);
            assert_eq!(args[0],&node(S,S));assert_eq!(args[1],&S);
            assert_eq!(args[3],&node(S,Hole(0)));
            let q=args[2];
            let gr=pure_prefix_recurrence(q).expect("pure prefix grammar");
            let a=gr.algebra().unwrap().expect("finite partition");
            let audit=a.observation_audit().unwrap();
            assert_eq!((audit.head_crossings,audit.argument_crossings,audit.bad_accepting),(0,0,0));
            eprintln!("frontier14 pure-prefix seed={} raw_states={} audit={audit:?}",i+1,a.algebra.accept.len());
            let a=a.quotient().unwrap();let au=a.observation_audit().unwrap();
            assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
            certs.push((i+1,a));
        }
        let mut hits=0;let mut ids=Vec::new();
        for (i,t) in ts.iter().enumerate(){
            let mut v=t.clone();let mut path:Vec<Vec<Side>>=Vec::new();
            let mut hit=None;
            for _ in 0..=12{
                if let Some((seed,a))=certs.iter().find(|(_,a)|a.algebra.accept[a.eval(&v).unwrap()]){
                    hit=Some((*seed,a));break;
                }
                let Some(addr)=symbolic_head_address(&v) else{break;};
                let Ok(u)=v.contract(&addr,4096) else{break;};
                path.push(addr);v=u;
            }
            if let Some((seed,a))=hit{
                hits+=1;ids.push(i+1);
                eprintln!("frontier14 pure-prefix-hit id={} seed={seed} depth={} tree={}",i+1,path.len(),encode(t));
                eprintln!("frontier14 pure-prefix-kernel id={} seed={seed} tree={} entry={} path={path:?} leaf={} hole={} accept={:?} delta={:?}",
                    i+1,encode(t),encode(&v),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
            }else{eprintln!("frontier14 pure-prefix-residual {}",encode(t));}
        }
        assert!((17..=21).all(|i|ids.contains(&i)));
        eprintln!("frontier14 pure-prefix-summary hits={hits} unknown={}",ts.len()-hits);
    }


    // W2-CV: retain full opaque P G K exit shapes as state distinctions.
    // K is NOT added to G: applying a frozen shield can expose H.
    // These extra patterns refine the partition; their membership alone
    // is not used as a proof. Compute and audit the maximal safe kernel.
    fn macro_exit_partition(p:&Template)->Option<Grammar>{
        let g=Hole(G);let k=Hole(K);let j=Hole(J);let ph=Hole(PH);
        let sh=node(S,Hole(1));let d=node(node(S,p.clone()),sh.clone());
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(Hole(PURE),Hole(PURE)))?;
        for x in [Hole(PURE),Hole(1),sh.clone(),g.clone(),j.clone(),k.clone(),ph.clone()]{
            gr.rule(O,x)?;
        }
        for x in [d.clone(),node(Hole(PURE),g.clone()),node(g.clone(),g.clone()),
            node(j.clone(),k.clone()),j.clone()]{gr.rule(G,x)?;}
        gr.rule(K,node(sh,g.clone()))?;
        for x in [node(d,g.clone()),node(node(g.clone(),g.clone()),g.clone()),
            node(j.clone(),g.clone()),node(j.clone(),k.clone()),node(j,Hole(PURE))]{
            gr.rule(J,x)?;
        }
        for x in [node(ph.clone(),g.clone()),node(ph.clone(),k.clone()),node(ph,Hole(PURE))]{
            gr.rule(PH,x)?;
        }
        // Keep the previous P G pre-exit phases, when available.
        let mut t=node(p.clone(),g.clone());
        for _ in 0..64{
            let (h,_)=observation_spine(&t);
            if h==&g{break;}
            gr.rule(PH,node(t.clone(),k.clone()))?;
            let Some(addr)=symbolic_head_address(&t) else{break;};
            let Ok(u)=t.contract(&addr,2048) else{break;};t=u;
        }
        // The full two-argument trace, including steps after K is
        // consumed, refines exact bottom-up state information.
        let mut t=node(node(p.clone(),g.clone()),k);
        for _ in 0..64{
            gr.pattern(&t)?;
            let (_,args)=observation_spine(&t);
            for a in args{gr.pattern(a)?;}
            let Some(addr)=symbolic_head_address(&t) else{break;};
            let Ok(u)=t.contract(&addr,2048) else{break;};t=u;
        }
        Some(gr)
    }
    fn pure_head_normal(t:&Template)->Option<Template>{
        let mut t=t.clone();
        for _ in 0..64{
            let Some(addr)=symbolic_head_address(&t) else{return Some(t);};
            t=t.contract(&addr,2048).ok()?;
        }
        None
    }
    // A small independent exact partition of head identity, arity and
    // first two argument categories. Categories distinguish pure,
    // literal H, S H, shield applied, and other marked terms.
    fn payload_spine_partition()->Result<SymbolicAlgebra,Error>{
        // (pure, head-is-H, capped arity, first category, second category, category)
        type Shape=(bool,bool,u8,u8,u8,u8);
        let s:Shape=(true,false,0,0,0,0);
        let h:Shape=(false,true,0,0,0,1);
        materialize_symbolic(vec![s,h],500,|l,r|{
            let arity=(l.2+1).min(3);
            let first=if l.2==0{r.5}else{l.3};
            let second=if l.2==1{r.5}else{l.4};
            let pure=l.0&&r.0;
            let category=if pure{0}else if !l.1&&arity==1&&first==1{2}
                else if !l.1&&arity==2&&first==1{3}else{4};
            (pure,l.1,arity,first,second,category)
        },|_|false)?.ok_or(Error::InvalidAutomaton)
    }

    #[test]
    #[ignore = "targeted full opaque macro exit partitions"]
    fn fourteen_leaf_macro_exit_partition_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL19.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),19);assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),19);
        let mut ps=std::collections::BTreeSet::new();
        for t in &ts{find_macros(t,&mut ps);}
        let mut extra=Vec::new();
        for p in &ps{
            if let Some(q)=pure_head_normal(&parse(p)){extra.push(encode(&q));}
        }
        ps.extend(extra);
        let shape=payload_spine_partition().unwrap();
        let mut certs=Vec::new();let mut skipped=0;let mut products=0;let mut capped=0;
        for p in &ps{
            let Some(g)=macro_exit_partition(&parse(p)) else{skipped+=1;continue;};
            let Some(a)=g.algebra().unwrap() else{skipped+=1;continue;};
            let k=certified_kernel(&a);
            eprintln!("frontier14 exit-partition P={p} raw={} kernel={}",a.algebra.accept.len(),k.algebra.accept.len());
            certs.push((format!("exit:{p}"),k));
            // Products retain the unquotiented phase distinctions.
            if let Some(z)=product_partition(&a,&shape,300).unwrap(){
                products+=1;certs.push((format!("spine:{p}"),certified_kernel(&z)));
            }else{capped+=1;}
        }
        eprintln!("frontier14 exit-partitions candidates={} skipped={skipped} products={products} capped={capped}",ps.len());
        let mut hits=0;
        for t in &ts{
            let mut hit=certs.iter().position(|(_,a)|a.algebra.accept[a.eval(t).unwrap()]);
            let mut mode="direct";
            if hit.is_none(){
                for (i,(_,a)) in certs.iter().enumerate(){
                    let z=head_reachable_states(a,t,256,1024).unwrap();
                    if z.states.iter().zip(&a.algebra.accept).any(|(&x,&y)|x&&y){
                        hit=Some(i);mode="reachable";break;
                    }
                }
            }
            if let Some(i)=hit{
                hits+=1;
                let (name,a)=&certs[i];
                eprintln!("frontier14 exit-hit certificate={name} mode={mode} tree={}",encode(t));
                if mode=="direct"{
                    eprintln!("frontier14 exit-kernel certificate={name} tree={} leaf={} hole={} accept={:?} delta={:?}",
                        encode(t),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
                }
            }else{eprintln!("frontier14 exit-residual {}",encode(t));}
        }
        eprintln!("frontier14 exit-summary hits={hits} unknown={}",ts.len()-hits);
    }


    // W2-CW: permit a pure right operand on the specific S G prefix.
    // This is not the unsafe rule G Pure. Include full opaque P G K
    // pre-exit phases, not just the phases of P G with K appended.
    fn shield_pure_operand_recurrence(p:&Template,full_exit:bool)->Option<Grammar>{
        let g=Hole(G);let k=Hole(K);let j=Hole(J);let ph=Hole(PH);
        let pure=Hole(PURE);let sh=node(S,Hole(1));
        let d=node(node(S,p.clone()),sh.clone());
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(pure.clone(),pure.clone()))?;
        for x in [pure.clone(),Hole(1),sh.clone(),g.clone(),j.clone(),k.clone(),ph.clone()]{
            gr.rule(O,x)?;
        }
        for x in [d.clone(),node(pure.clone(),g.clone()),node(g.clone(),g.clone()),
                  j.clone(),node(j.clone(),k.clone()),node(node(S,g.clone()),pure.clone())]{
            gr.rule(G,x)?;
        }
        gr.rule(K,node(sh,g.clone()))?;
        for x in [node(d,g.clone()),node(node(g.clone(),g.clone()),g.clone()),
                  node(j.clone(),g.clone()),node(j.clone(),k.clone()),node(j,pure.clone())]{
            gr.rule(J,x)?;
        }
        for x in [node(ph.clone(),g.clone()),node(ph.clone(),k.clone()),node(ph,pure)]{
            gr.rule(PH,x)?;
        }
        let mut t=node(p.clone(),g.clone());
        for _ in 0..64{
            let (h,_)=observation_spine(&t);if h==&g{break;}
            gr.rule(PH,node(t.clone(),k.clone()))?;
            let Some(addr)=symbolic_head_address(&t) else{break;};
            let Ok(u)=t.contract(&addr,2048) else{break;};t=u;
        }
        if full_exit{
            let mut t=node(node(p.clone(),g.clone()),k);
            for _ in 0..64{
                let (h,_)=observation_spine(&t);if h==&g{break;}
                gr.rule(PH,t.clone())?;
                let Some(addr)=symbolic_head_address(&t) else{break;};
                let Ok(u)=t.contract(&addr,2048) else{break;};t=u;
            }
        }
        Some(gr)
    }

    #[test]
    #[ignore = "targeted shield recurrence with pure second operands"]
    fn fourteen_leaf_pure_operand7_replay(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL19.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),19);assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),19);
        let seeds=[("long-exit-1","(((SS)S)(S(S(SS))))",true),
                   ("long-exit-2","(((S(SS))S)(S(SS)))",true),
                   ("nested-shield","((S((SS)S))S)",false)];
        let mut certs=Vec::new();
        for (name,p,full) in seeds{
            let gr=shield_pure_operand_recurrence(&parse(p),full).expect("grammar");
            let a=gr.algebra().unwrap().expect("finite partition");
            let au=a.observation_audit().unwrap();
            assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
            eprintln!("frontier14 pure-operand seed={name} raw={} audit={au:?}",a.algebra.accept.len());
            let a=a.quotient().unwrap();let au=a.observation_audit().unwrap();
            assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
            certs.push((name,a));
        }
        let mut hits=Vec::new();
        for (i,t) in ts.iter().enumerate(){
            let mut v=t.clone();let mut path:Vec<Vec<Side>>=Vec::new();
            let mut hit=None;
            for _ in 0..=12{
                if let Some((name,a))=certs.iter().find(|(_,a)|a.algebra.accept[a.eval(&v).unwrap()]){
                    hit=Some((*name,a));break;
                }
                let Some(addr)=symbolic_head_address(&v) else{break;};
                let Ok(u)=v.contract(&addr,4096) else{break;};
                path.push(addr);v=u;
            }
            // Two residuals require argument reduction before the
            // outer head step; replay independently found paths exactly.
            if hit.is_none() && (i==17||i==18){
                use Side::{L,R};
                path=if i==17{vec![vec![L],vec![],vec![R]]}
                    else{vec![vec![L,L],vec![L],vec![],vec![R]]};
                v=t.clone();
                for addr in &path{v=v.contract(addr,4096).expect("contextual witness");}
                hit=certs.iter().find(|(_,a)|a.algebra.accept[a.eval(&v).unwrap()]).map(|(name,a)|(*name,a));
                assert!(hit.is_some());
            }
            if let Some((name,a))=hit{
                hits.push(i+1);
                eprintln!("frontier14 pure-operand-hit id={} seed={name} depth={} tree={}",i+1,path.len(),encode(t));
                eprintln!("frontier14 pure-operand-kernel id={} seed={name} tree={} entry={} path={path:?} leaf={} hole={} accept={:?} delta={:?}",
                    i+1,encode(t),encode(&v),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
            }else{eprintln!("frontier14 pure-operand-residual {}",encode(t));}
        }
        assert!([1,2,3,16,17,18,19].iter().all(|i|hits.contains(i)));
        eprintln!("frontier14 pure-operand-summary hits={} unknown={}",hits.len(),ts.len()-hits.len());
    }


    // W2-CX: distinct recurrent R and shield-safe C classes.
    // S R C is accepted as an observation only, not as a C core.
    fn typed_short_exit(p:&Template,wide:bool)->Option<Grammar>{
        let r=Hole(G);let c=Hole(J);let k=Hole(K);let pure=Hole(PURE);
        let b=node(S,S);let v=node(S,b.clone());let q=node(S,v.clone());
        let sh=node(S,Hole(1));let d=node(node(S,p.clone()),sh.clone());
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(pure.clone(),pure.clone()))?;
        for t in [pure,Hole(1),sh.clone(),d.clone(),r.clone(),c.clone(),k.clone(),
                  node(b.clone(),r.clone()),node(S,c.clone()),node(S,r.clone()),
                  node(node(S,r.clone()),c.clone())]{gr.rule(O,t)?;}
        for t in [node(v.clone(),d.clone()),node(v.clone(),r.clone()),node(q,r.clone()),c.clone()]{gr.rule(G,t)?;}
        gr.rule(K,node(sh,r.clone()))?;
        for t in [node(r.clone(),r.clone()),node(d,r.clone()),
                  node(node(b.clone(),r.clone()),c.clone()),node(node(S,c.clone()),c.clone()),
                  node(c.clone(),k.clone())]{gr.rule(J,t)?;}
        if wide{
            gr.rule(G,node(node(b,v.clone()),r.clone()))?;
            gr.rule(G,node(node(S,r.clone()),node(v,r.clone())))?;
        }
        let mut t=node(node(p.clone(),r.clone()),k);
        for _ in 0..64{
            let (h,args)=observation_spine(&t);if h==&r{break;}
            gr.rule(J,t.clone())?;
            for a in args{gr.rule(O,(*a).clone())?;}
            let Some(addr)=symbolic_head_address(&t) else{break;};
            let Ok(u)=t.contract(&addr,2048) else{break;};t=u;
        }
        Some(gr)
    }
    // Four unary layers over D ensure the exposed D receives an already
    // active R-product. Intermediate unary subtrees are observations only.
    fn typed_tower4()->Option<Grammar>{
        let r=Hole(G);let c=Hole(J);let k=Hole(K);let o=Hole(O);let pure=Hole(PURE);
        let p=node(node(S,S),S);let sh=node(S,Hole(1));let d=node(node(S,p.clone()),sh.clone());
        let mut u=d.clone();for _ in 0..4{u=node(S,u);}
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(pure.clone(),pure.clone()))?;
        for t in [pure,Hole(1),sh.clone(),d.clone(),r.clone(),c.clone(),k.clone(),
                  node(node(S,c.clone()),k.clone()),node(S,c.clone())]{gr.rule(O,t)?;}
        let mut w=d.clone();for _ in 0..5{w=node(S,w);gr.rule(O,w.clone())?;}
        for t in [u.clone(),node(r.clone(),r.clone()),c.clone()]{gr.rule(G,t)?;}
        for t in [node(node(r.clone(),r.clone()),r.clone()),node(c.clone(),o),
                  node(d,c.clone()),node(node(p,c.clone()),k.clone()),
                  node(node(node(S,c.clone()),node(S,c.clone())),k.clone())]{gr.rule(J,t)?;}
        gr.rule(K,node(sh,c.clone()))?;
        let mut t=node(node(u,r.clone()),r);
        for _ in 0..4{
            gr.rule(J,t.clone())?;
            let addr=symbolic_head_address(&t)?;t=t.contract(&addr,2048).ok()?;
        }
        gr.rule(J,t)?;
        Some(gr)
    }
    // W2-CY: two-layer tower, with R (binary-or-active) separate from
    // J (closed under arbitrary safe trailing observations).
    // V U R and (SS R)(U R) belong to R, deliberately not to J.
    fn typed_tower2()->Option<Grammar>{
        let r=Hole(G);let j=Hole(J);let k=Hole(K);let o=Hole(O);let pure=Hole(PURE);
        let p=node(node(S,S),S);let sh=node(S,Hole(1));let d=node(node(S,p.clone()),sh.clone());
        let sd=node(S,d.clone());let u=node(S,sd.clone());let su=node(S,u.clone());
        let b=node(S,S);let v=node(S,b.clone());let q=node(S,v.clone());
        let vu=node(v.clone(),u.clone());
        let f0=node(node(b.clone(),v.clone()),u.clone());let f1=node(node(S,u.clone()),vu.clone());
        let mut gr=Grammar::new();
        gr.rule(PURE,S)?;gr.rule(PURE,node(pure.clone(),pure.clone()))?;
        for t in [pure,Hole(1),sh.clone(),d.clone(),sd.clone(),u.clone(),su.clone(),
                  r.clone(),j.clone(),k.clone(),node(S,j.clone()),node(node(S,j.clone()),k.clone()),
                  node(S,r.clone()),node(b.clone(),r.clone()),node(sd.clone(),r.clone()),vu.clone()]{gr.rule(O,t)?;}
        for t in [node(node(S,p.clone()),u.clone()),node(u.clone(),r.clone()),node(su,r.clone()),
                  node(node(S,r.clone()),r.clone()),j.clone(),node(q,u.clone()),node(v.clone(),r.clone()),
                  f0,f1,node(vu,r.clone()),node(node(b.clone(),r.clone()),node(u,r.clone()))]{gr.rule(G,t)?;}
        for t in [node(r.clone(),r.clone()),node(j.clone(),o),node(d,j.clone()),
                  node(node(p.clone(),j.clone()),k.clone()),node(node(node(S,j.clone()),node(S,j.clone())),k),
                  node(node(sd,r.clone()),j.clone()),node(node(p,r.clone()),r.clone()),
                  node(node(node(S,r.clone()),node(S,r.clone())),r.clone()),
                  node(node(b,r.clone()),j.clone()),node(node(S,j.clone()),j.clone()),
                  node(node(v,r.clone()),r)]{gr.rule(J,t)?;}
        gr.rule(K,node(sh,j))?;
        Some(gr)
    }

    #[test]
    #[ignore = "complete targeted replay of all nineteen final frontier14 cases"]
    fn fourteen_leaf_extended_frontier(){
        let ts=include_str!("../../FRONTIER14_RESIDUAL19.txt").lines().map(parse).collect::<Vec<_>>();
        assert_eq!(ts.len(),19);assert_eq!(ts.iter().cloned().collect::<HashSet<_>>().len(),19);
        let mut certs=Vec::new();
        let mut add=|name:&str,gr:Grammar|{
            let a=gr.algebra().unwrap().expect("finite partition");
            let au=a.observation_audit().unwrap();
            assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
            eprintln!("frontier14 final seed={name} raw={} audit={au:?}",a.algebra.accept.len());
            let a=a.quotient().unwrap();let au=a.observation_audit().unwrap();
            assert_eq!((au.head_crossings,au.argument_crossings,au.bad_accepting),(0,0,0));
            certs.push((name.to_string(),a));
        };
        for (name,p,full) in [("long-exit-1","(((SS)S)(S(S(SS))))",true),
                              ("long-exit-2","(((S(SS))S)(S(SS)))",true),
                              ("nested-shield","((S((SS)S))S)",false)]{
            add(name,shield_pure_operand_recurrence(&parse(p),full).unwrap());
        }
        for (name,p,wide) in [("short-exit-1","(((SS)S)(S(SS)))",false),
                              ("short-exit-2","(((S(SS))S)(SS))",true),
                              ("short-exit-3","(((S(S(SS)))S)S)",true)]{
            add(name,typed_short_exit(&parse(p),wide).unwrap());
        }
        add("tower4",typed_tower4().unwrap());add("tower2",typed_tower2().unwrap());
        let mut hits=0;
        for (i,t) in ts.iter().enumerate(){
            let mut v=t.clone();let mut path:Vec<Vec<Side>>=Vec::new();let mut hit=None;
            for _ in 0..=14{
                if let Some((name,a))=certs.iter().find(|(_,a)|a.algebra.accept[a.eval(&v).unwrap()]){
                    hit=Some((name,a));break;
                }
                let Some(addr)=symbolic_head_address(&v) else{break;};
                let Ok(u)=v.contract(&addr,4096) else{break;};
                path.push(addr);v=u;
            }
            if hit.is_none()&&(i==17||i==18){
                use Side::{L,R};
                path=if i==17{vec![vec![L],vec![],vec![R]]}
                    else{vec![vec![L,L],vec![L],vec![],vec![R]]};
                v=t.clone();for addr in &path{v=v.contract(addr,4096).expect("contextual witness");}
                hit=certs.iter().find(|(_,a)|a.algebra.accept[a.eval(&v).unwrap()]).map(|(name,a)|(name,a));
            }
            if let Some((name,a))=hit{
                hits+=1;
                eprintln!("frontier14 final-hit id={} seed={name} depth={} tree={}",i+1,path.len(),encode(t));
                eprintln!("frontier14 final-kernel id={} seed={name} tree={} entry={} path={path:?} leaf={} hole={} accept={:?} delta={:?}",
                    i+1,encode(t),encode(&v),a.algebra.leaf,a.hole_states[0],a.algebra.accept,a.algebra.delta);
            }else{eprintln!("frontier14 final-residual {}",encode(t));}
        }
        eprintln!("frontier14 final-summary hits={hits} unknown={}",ts.len()-hits);
        assert_eq!(hits,19);
        crate::compact::replay_all();
    }

}
