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
