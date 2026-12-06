//! Independent pure-S tree model. A budget failure is never a negative reachability verdict.
use std::collections::{HashSet, VecDeque};

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Term { S, App(Box<Term>, Box<Term>) }
pub fn app(l: Term, r: Term) -> Term { Term::App(Box::new(l), Box::new(r)) }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side { L, R }
pub type Address = Vec<Side>;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Order { LeftOuter, RightOuter, LeftInner, RightInner, Breadth }
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error { SizeOverflow, NotRedex, LeafLimit, InvalidAutomaton, InvalidInvariant }

impl Term {
    pub fn leaves(&self) -> Result<usize, Error> {
        match self { Self::S => Ok(1), Self::App(l,r) =>
            l.leaves()?.checked_add(r.leaves()?).ok_or(Error::SizeOverflow) }
    }
    fn root_args(&self) -> Option<(&Term,&Term,&Term)> {
        if let Self::App(l,z)=self { if let Self::App(ll,y)=l.as_ref() {
            if let Self::App(s,x)=ll.as_ref() { if **s==Self::S { return Some((x,y,z)); } }
        } } None
    }
    pub fn at(&self, path: &[Side]) -> Option<&Term> {
        match path.split_first() {
            None=>Some(self),
            Some((s,rest))=>match self {
                Self::S=>None, Self::App(l,r)=>match s {Side::L=>l.at(rest),Side::R=>r.at(rest)}
            }
        }
    }
    pub fn redexes(&self, order: Order) -> Vec<Address> {
        fn visit(t:&Term,path:&mut Address,order:Order,out:&mut Vec<Address>){
            let inner=matches!(order,Order::LeftInner|Order::RightInner);
            if !inner&&t.root_args().is_some(){out.push(path.clone());}
            if let Term::App(l,r)=t {
                let right=matches!(order,Order::RightInner|Order::RightOuter);
                let pair=if right {[(Side::R,r.as_ref()),(Side::L,l.as_ref())]}
                         else {[(Side::L,l.as_ref()),(Side::R,r.as_ref())]};
                for (s,u) in pair{path.push(s);visit(u,path,order,out);path.pop();}
            }
            if inner&&t.root_args().is_some(){out.push(path.clone());}
        }
        let mut out=Vec::new();visit(self,&mut Vec::new(),order,&mut out);
        if order==Order::Breadth {out.sort_by_key(|p|p.len());}
        out
    }
    /// Preflight the exact new size, before duplicating the argument.
    pub fn contract(&self,path:&[Side],max_leaves:usize)->Result<Term,Error>{
        let (_,_,z)=self.at(path).and_then(Term::root_args).ok_or(Error::NotRedex)?;
        let next=self.leaves()?.checked_add(z.leaves()?-1).ok_or(Error::SizeOverflow)?;
        if next>max_leaves{return Err(Error::LeafLimit);}
        fn go(t:&Term,p:&[Side])->Term{
            match p.split_first(){
                None=>{let(x,y,z)=t.root_args().expect("validated address");
                    app(app(x.clone(),z.clone()),app(y.clone(),z.clone()))}
                Some((s,tail))=>if let Term::App(l,r)=t{
                    match s{Side::L=>app(go(l,tail),r.as_ref().clone()),
                            Side::R=>app(l.as_ref().clone(),go(r,tail))}
                }else{unreachable!("validated address")}
            }
        }
        Ok(go(self,path))
    }
    pub fn step(&self,order:Order,max_leaves:usize)->Result<Option<Term>,Error>{
        self.redexes(order).first().map(|p|self.contract(p,max_leaves)).transpose()
    }
}
#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub enum Reach { Yes, No, Budget }
/// Exact for a fixed target unless the explicit state budget is exhausted.
/// The target leaf bound is complete by leaf monotonicity.
pub fn reachable(start:&Term,target:&Term,max_states:usize)->Result<Reach,Error>{
    let cap=target.leaves()?;
    if start.leaves()?>cap{return Ok(Reach::No);}
    if start==target{return Ok(Reach::Yes);}
    if max_states==0{return Ok(Reach::Budget);}
    let mut seen=HashSet::from([start.clone()]);
    let mut queue=VecDeque::from([start.clone()]);
    while let Some(t)=queue.pop_front(){
        for p in t.redexes(Order::LeftOuter){
            let u=match t.contract(&p,cap){Ok(u)=>u,Err(Error::LeafLimit)=>continue,Err(e)=>return Err(e)};
            if &u==target{return Ok(Reach::Yes);}
            if !seen.contains(&u){
                if seen.len()==max_states{return Ok(Reach::Budget);}
                seen.insert(u.clone());queue.push_back(u);
            }
        }
    }
    Ok(Reach::No)
}
/// Same binary tree shape, with a distinct leaf-split relation.
/// All tables are validated before use.
#[derive(Clone,Debug)]
pub struct Automaton { pub leaf:usize, pub delta:Vec<Vec<usize>>, pub accept:Vec<bool> }
impl Automaton {
    fn validate(&self)->Result<usize,Error>{
        let n=self.accept.len();
        if n==0||self.leaf>=n||self.delta.len()!=n||
            self.delta.iter().any(|r|r.len()!=n||r.iter().any(|&q|q>=n)){
            Err(Error::InvalidAutomaton)
        }else{Ok(n)}
    }
    fn combine(&self,a:&[bool],b:&[bool])->Vec<bool>{
        let mut out=vec![false;self.accept.len()];
        for (i,&ai) in a.iter().enumerate(){if ai{
            for (j,&bj) in b.iter().enumerate(){if bj{out[self.delta[i][j]]=true;}}
        }}
        out
    }
    /// Exact possible states under arbitrary contextual leaf splitting,
    /// NOT under S contraction.
    pub fn split_states(&self,t:&Term)->Result<Vec<bool>,Error>{
        let n=self.validate()?;
        let mut all=vec![false;n];all[self.leaf]=true;
        loop{
            let next=self.combine(&all,&all);
            let mut changed=false;
            for i in 0..n{if next[i]&&!all[i]{all[i]=true;changed=true;}}
            if !changed{break;}
        }
        fn states(a:&Automaton,t:&Term,all:&[bool])->Vec<bool>{
            match t{Term::S=>all.to_vec(),Term::App(l,r)=>a.combine(&states(a,l,all),&states(a,r,all))}
        }
        Ok(states(self,t,&all))
    }
    pub fn split_event(&self,t:&Term)->Result<bool,Error>{
        Ok(self.split_states(t)?.iter().zip(&self.accept).any(|(p,a)|*p&&*a))
    }
    pub fn eval(&self,t:&Term)->Result<usize,Error>{
        self.validate()?;
        fn go(a:&Automaton,t:&Term)->usize{match t{Term::S=>a.leaf,Term::App(l,r)=>a.delta[go(a,l)][go(a,r)]}}
        Ok(go(self,t))
    }
}

#[cfg(test)]
mod tests{
    use super::*;
    fn s()->Term{Term::S}
    fn red(x:Term,y:Term,z:Term)->Term{app(app(app(s(),x),y),z)}
    fn trees(n:usize)->Vec<Term>{
        if n==1{return vec![s()];}
        let mut out=Vec::new();
        for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(app(l.clone(),r));}}}out
    }
    #[test] fn catalan_sizes(){for(n,k)in [(1,1),(2,1),(3,2),(4,5),(5,14),(6,42),(7,132)]{assert_eq!(trees(n).len(),k);}}
    #[test] fn root_rule(){let z=app(s(),s());let t=red(s(),s(),z.clone());
        assert_eq!(t.contract(&[],100).unwrap(),app(app(s(),z.clone()),app(s(),z)));
        assert_eq!(t.contract(&[],5),Err(Error::LeafLimit));}
    #[test] fn address_context(){let t=app(s(),red(s(),s(),s()));
        assert_eq!(t.redexes(Order::LeftOuter),vec![vec![Side::R]]);
        assert_eq!(t.contract(&[Side::R],10).unwrap(),app(s(),app(app(s(),s()),app(s(),s()))));
        assert_eq!(t.contract(&[],100),Err(Error::NotRedex));}
    #[test] fn leaf_delta_exhaustive(){for n in 1..=8{for t in trees(n){for p in t.redexes(Order::LeftOuter){
        let z=t.at(&p).unwrap().root_args().unwrap().2;
        let u=t.contract(&p,100).unwrap();assert_eq!(u.leaves().unwrap(),n+z.leaves().unwrap()-1);
    }}}}
    #[test] fn strategy_order(){let r=red(s(),s(),s());let t=red(r.clone(),s(),r);
        assert_eq!(t.redexes(Order::LeftOuter)[0],vec![]);
        assert_eq!(t.redexes(Order::RightOuter)[0],vec![]);
        assert_eq!(t.redexes(Order::LeftInner)[0],vec![Side::L,Side::L,Side::R]);
        assert_eq!(t.redexes(Order::RightInner)[0],vec![Side::R]);
        assert_eq!(t.redexes(Order::Breadth)[0],vec![]);}
    #[test] fn bounded_reachability(){let t=red(s(),s(),s());let u=t.contract(&[],4).unwrap();
        assert_eq!(reachable(&t,&u,10),Ok(Reach::Yes));assert_eq!(reachable(&u,&t,10),Ok(Reach::No));
        assert_eq!(reachable(&t,&s(),10),Ok(Reach::No));
        assert_eq!(reachable(&t,&u,0),Ok(Reach::Budget));
        assert_eq!(reachable(&s(),&s(),0),Ok(Reach::Yes));}
    #[test] fn bounded_budget_not_negative(){let t=red(s(),s(),s());let target=app(s(),app(s(),app(s(),s())));
        assert_eq!(reachable(&t,&target,1),Ok(Reach::Budget));
        assert_eq!(reachable(&t,&target,10),Ok(Reach::No));}
    #[test] fn normal_forms_have_no_steps(){let t=app(s(),app(s(),s()));for o in [Order::LeftOuter,Order::RightOuter,Order::LeftInner,Order::RightInner,Order::Breadth]{assert_eq!(t.step(o,100),Ok(None));}}
    #[test] fn leaf_split_three_state_event(){
        let a=Automaton{leaf:0,delta:vec![vec![1;3],vec![2;3],vec![2;3]],accept:vec![false,false,true]};
        for n in 1..=7{for t in trees(n){assert!(a.split_event(&t).unwrap());}}
        assert!(!a.accept[a.eval(&s()).unwrap()]);
    }
    #[test] fn leaf_split_closure_rejects_unreachable_state(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,2],vec![0,1,2],vec![2;3]],accept:vec![false,false,true]};
        assert_eq!(a.split_states(&s()),Ok(vec![true,true,false]));
        assert_eq!(a.split_event(&s()),Ok(false));
    }
    #[test] fn leaf_split_respects_fixed_skeleton(){
        let a=Automaton{leaf:0,delta:vec![vec![1,1],vec![1,1]],accept:vec![true,false]};
        assert_eq!(a.split_event(&s()),Ok(true));assert_eq!(a.split_event(&app(s(),s())),Ok(false));
    }
    #[test] fn invalid_automaton(){let a=Automaton{leaf:0,delta:vec![vec![1]],accept:vec![true]};assert_eq!(a.split_event(&s()),Err(Error::InvalidAutomaton));}
}

impl Automaton {
    /// States realized by at least one finite closed S tree.
    pub fn realized(&self)->Result<Vec<bool>,Error>{self.split_states(&Term::S)}
    /// Exact existential image of ONE contextual S step on this finite algebra.
    /// This is not the image of the descendants of a particular starting tree.
    pub fn s_step_pairs(&self)->Result<Vec<Vec<bool>>,Error>{
        let n=self.validate()?;
        let live=self.realized()?;
        let qs=(0..n).filter(|&q|live[q]).collect::<Vec<_>>();
        let d=|a:usize,b:usize|self.delta[a][b];
        let mut pairs=vec![vec![false;n];n];
        for &x in &qs{for &y in &qs{for &z in &qs{
            let a=d(d(d(self.leaf,x),y),z);
            let b=d(d(x,z),d(y,z)); // the SAME z state, not two independent states
            pairs[a][b]=true;
        }}}
        loop{
            let mut changed=false;
            for a in 0..n{for b in 0..n{if pairs[a][b]{
                for &r in &qs{
                    for (u,v) in [(d(a,r),d(b,r)),(d(r,a),d(r,b))]{
                        if !pairs[u][v]{pairs[u][v]=true;changed=true;}
                    }
                }
            }}}
            if !changed{break;}
        }
        Ok(pairs)
    }
    /// Exact test: the accepted language is forward closed under S reduction.
    pub fn s_forward_closed(&self)->Result<bool,Error>{
        let pairs=self.s_step_pairs()?;
        Ok(!pairs.iter().enumerate().any(|(a,row)|self.accept[a]&&row.iter().enumerate().any(|(b,&v)|v&&!self.accept[b])))
    }
    /// Sound negative certificate only. False means unknown, NOT reachable.
    pub fn s_excludes_event(&self,start:&Term)->Result<bool,Error>{
        let pairs=self.s_step_pairs()?;
        let q=self.eval(start)?;
        let mut seen=vec![false;pairs.len()];seen[q]=true;
        let mut todo=VecDeque::from([q]);
        while let Some(a)=todo.pop_front(){
            if self.accept[a]{return Ok(false);}
            for (b,&edge) in pairs[a].iter().enumerate(){if edge&&!seen[b]{seen[b]=true;todo.push_back(b);}}
        }
        Ok(true)
    }
}

#[cfg(test)]
mod algebra_tests{
    use super::*;
    fn trees(n:usize)->Vec<Term>{
        if n==1{return vec![Term::S];}
        let mut out=Vec::new();
        for i in 1..n{for l in trees(i){for r in trees(n-i){out.push(app(l.clone(),r));}}}out
    }
    #[test]
    fn exact_pairs_include_all_small_contractions(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,false,true]};
        let pairs=a.s_step_pairs().unwrap();
        let mut witnessed=vec![vec![false;3];3];
        for n in 1..=9{for t in trees(n){for p in t.redexes(Order::LeftOuter){
            let u=t.contract(&p,100).unwrap();
            let x=a.eval(&t).unwrap();let y=a.eval(&u).unwrap();
            assert!(pairs[x][y]);witnessed[x][y]=true;
        }}}
        assert_eq!(pairs,witnessed);
    }
    #[test]
    fn duplicated_argument_correlation_is_essential(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,false,true]};
        assert_eq!(a.realized(),Ok(vec![true,true,true]));
        assert_eq!(a.s_step_pairs().unwrap(),vec![vec![true,true,false],vec![true,true,true],vec![true,true,true]]);
        let d=|x:usize,y:usize|a.delta[x][y];
        assert!((0..3).any(|x|(0..3).any(|y|(0..3).any(|z|(0..3).any(|w|
            d(d(d(0,x),y),z)==0&&d(d(x,z),d(y,w))==2)))));
    }
    #[test]
    fn abstract_paths_are_not_concrete_paths(){
        let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![true,false]};
        assert_eq!(Term::S.step(Order::LeftOuter,100),Ok(None));
        assert_eq!(a.s_excludes_event(&Term::S),Ok(false)); // unknown, despite irreducibility
        assert_eq!(a.s_forward_closed(),Ok(false)); // even can also become odd
    }
    #[test]
    fn forward_closed_language_and_certificate(){
        // State 0 means the single leaf; 1 means a compound term.
        let a=Automaton{leaf:0,delta:vec![vec![1,1],vec![1,1]],accept:vec![true,false]};
        assert_eq!(a.s_forward_closed(),Ok(true));
        assert_eq!(a.s_excludes_event(&app(Term::S,Term::S)),Ok(true));
        assert_eq!(a.s_excludes_event(&Term::S),Ok(false));
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LanguageBound { Finite(usize), Infinite }

impl Automaton {
    /// Exact maximum leaf count of accepted trees, or Infinite.
    /// Finite(0) denotes the empty language. Overflow is an error, never a bound.
    pub fn language_bound(&self)->Result<LanguageBound,Error>{
        let n=self.validate()?;
        let live=self.realized()?;
        let mut rules=vec![Vec::new();n];
        for a in 0..n{for b in 0..n{if live[a]&&live[b]{
            rules[self.delta[a][b]].push((a,b));
        }}}
        fn visit(q:usize,leaf:usize,rules:&[Vec<(usize,usize)>],
                 mark:&mut [u8],memo:&mut [usize])->Result<LanguageBound,Error>{
            if mark[q]==1{return Ok(LanguageBound::Infinite);}
            if mark[q]==2{return Ok(LanguageBound::Finite(memo[q]));}
            mark[q]=1;
            let mut best=usize::from(q==leaf);
            for &(a,b) in &rules[q]{
                let LanguageBound::Finite(x)=visit(a,leaf,rules,mark,memo)? else{return Ok(LanguageBound::Infinite);};
                let LanguageBound::Finite(y)=visit(b,leaf,rules,mark,memo)? else{return Ok(LanguageBound::Infinite);};
                best=best.max(x.checked_add(y).ok_or(Error::SizeOverflow)?);
            }
            mark[q]=2;memo[q]=best;Ok(LanguageBound::Finite(best))
        }
        let mut mark=vec![0;n];let mut memo=vec![0;n];let mut max=0;
        for q in 0..n{if live[q]&&self.accept[q]{
            let LanguageBound::Finite(k)=visit(q,self.leaf,&rules,&mut mark,&mut memo)? else{return Ok(LanguageBound::Infinite);};
            max=max.max(k);
        }}
        Ok(LanguageBound::Finite(max))
    }
    /// Product accepting the intersection with either the event or its complement.
    pub fn intersection(&self,other:&Self,complement_other:bool)->Result<Self,Error>{
        let n=self.validate()?;let m=other.validate()?;
        let k=n.checked_mul(m).ok_or(Error::SizeOverflow)?;
        let mut delta=vec![vec![0;k];k];
        let mut accept=vec![false;k];
        for a in 0..k{
            accept[a]=self.accept[a/m]&&(other.accept[a%m]!=complement_other);
            for b in 0..k{delta[a][b]=self.delta[a/m][b/m]*m+other.delta[a%m][b%m];}
        }
        Ok(Self{leaf:self.leaf*m+other.leaf,delta,accept})
    }
}
/// Exact bounded-slice decision within a checked regular inductive invariant.
/// None means neither slice is finite. Some(Budget) means explicit resource exhaustion.
/// In a finite safe slice, crossing its leaf bound is necessarily an event.
pub fn invariant_slice_event(start:&Term,invariant:&Automaton,event:&Automaton,max_states:usize)
    ->Result<Option<Reach>,Error>{
    if !invariant.s_forward_closed()? || !invariant.accept[invariant.eval(start)?]{
        return Err(Error::InvalidInvariant);
    }
    if event.accept[event.eval(start)?]{return Ok(Some(Reach::Yes));}
    let (cap,crossing_is_event)=match invariant.intersection(event,false)?.language_bound()?{
        LanguageBound::Finite(k)=>(k,false),
        LanguageBound::Infinite=>match invariant.intersection(event,true)?.language_bound()?{
            LanguageBound::Finite(k)=>(k,true),
            LanguageBound::Infinite=>return Ok(None)
        }
    };
    if start.leaves()?>cap{return Ok(Some(if crossing_is_event{Reach::Yes}else{Reach::No}));}
    if max_states==0{return Ok(Some(Reach::Budget));}
    let mut seen=HashSet::from([start.clone()]);
    let mut queue=VecDeque::from([start.clone()]);
    while let Some(t)=queue.pop_front(){
        for p in t.redexes(Order::LeftOuter){
            let u=match t.contract(&p,cap){
                Ok(u)=>u,
                Err(Error::LeafLimit)=>if crossing_is_event{return Ok(Some(Reach::Yes));}else{continue;},
                Err(e)=>return Err(e)
            };
            if event.accept[event.eval(&u)?]{return Ok(Some(Reach::Yes));}
            if !seen.contains(&u){
                if seen.len()==max_states{return Ok(Some(Reach::Budget));}
                seen.insert(u.clone());queue.push_back(u);
            }
        }
    }
    Ok(Some(Reach::No))
}
#[cfg(test)]
mod slice_tests{
    use super::*;
    fn spine()->Automaton{
        Automaton{leaf:0,delta:(0usize..4).map(|i|vec![(i+1).min(3);4]).collect(),accept:vec![false,true,false,false]}
    }
    fn size(cap:usize,accept:Vec<bool>)->Automaton{
        Automaton{leaf:1,delta:(0..=cap).map(|i|(0..=cap).map(|j|(i+j).min(cap)).collect()).collect(),accept}
    }
    fn red(z:Term)->Term{app(app(app(Term::S,Term::S),Term::S),z)}
    #[test] fn finite_and_infinite_language_bounds(){
        let a=size(5,vec![false,false,true,false,true,false]);
        assert_eq!(a.language_bound(),Ok(LanguageBound::Finite(4)));
        let b=size(5,vec![false,false,false,false,false,true]);
        assert_eq!(b.language_bound(),Ok(LanguageBound::Infinite));
        let c=size(5,vec![true,false,false,false,false,false]);
        assert_eq!(c.language_bound(),Ok(LanguageBound::Finite(0)));
    }
    #[test] fn invariant_finite_target_slice(){
        let i=spine();
        let mut e=i.intersection(&size(4,vec![false,false,true,false,false]),false).unwrap();
        // Accept spine >=3 (an infinite language outside I), or size exactly 2.
        for q in 0..e.accept.len(){e.accept[q]=q/5==3||q%5==2;}
        assert_eq!(e.language_bound(),Ok(LanguageBound::Infinite));
        assert_eq!(i.intersection(&e,false).unwrap().language_bound(),Ok(LanguageBound::Finite(2)));
        let t=app(Term::S,red(Term::S));
        assert_eq!(invariant_slice_event(&t,&i,&e,100),Ok(Some(Reach::No)));
    }
    #[test] fn invariant_finite_safe_slice_growth(){
        let i=spine();
        let e=i.intersection(&size(7,vec![false,false,false,false,false,false,false,true]),false).unwrap();
        assert_eq!(e.language_bound(),Ok(LanguageBound::Infinite));
        assert_eq!(i.intersection(&e,true).unwrap().language_bound(),Ok(LanguageBound::Finite(6)));
        let t=app(Term::S,red(app(Term::S,Term::S)));
        assert_eq!(t.leaves(),Ok(6));
        assert_eq!(invariant_slice_event(&t,&i,&e,100),Ok(Some(Reach::Yes)));
        assert_eq!(invariant_slice_event(&t,&i,&e,0),Ok(Some(Reach::Budget)));
    }
    #[test] fn neither_slice_finite_and_bad_invariant(){
        let i=spine();
        let e=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![true,false]};
        let t=app(Term::S,red(Term::S)); // odd, both slices unbounded
        assert_eq!(invariant_slice_event(&t,&i,&e,100),Ok(None));
        assert_eq!(invariant_slice_event(&Term::S,&i,&e,100),Err(Error::InvalidInvariant));
    }
}

#[derive(Clone,Debug,Eq,PartialEq,Hash)]
struct ZachosMacro {
    tower:usize,
    context:Vec<usize>,
    powers:Vec<Vec<usize>>,
    offsets:Vec<Vec<bool>>,
}

pub fn zachos_seed()->Term {
    let b=app(Term::S,Term::S);
    let a=app(app(Term::S,b.clone()),b);
    app(a.clone(),a)
}
impl Automaton {
    fn zachos_initial(&self)->Result<(usize,ZachosMacro),Error>{
        let n=self.validate()?;
        let b=self.delta[self.leaf][self.leaf];
        let a=self.delta[self.delta[self.leaf][b]][b];
        let id=(0..n).collect::<Vec<_>>();
        let mut offsets=vec![vec![false;n];n];
        for r in 0..n{offsets[r][self.delta[a][r]]=true;}
        Ok((a,ZachosMacro{tower:a,context:id.clone(),powers:vec![id;n],offsets}))
    }
    fn zachos_advance(&self,m:&ZachosMacro)->(Vec<bool>,ZachosMacro){
        let n=self.accept.len();
        let d=|a:usize,b:usize|self.delta[a][b];
        let b=d(self.leaf,self.leaf);
        let a=d(d(self.leaf,b),b);
        let q=d(b,m.tower);
        let mut powers=vec![vec![0;n];n];
        let mut offsets=vec![vec![false;n];n];
        for r in 0..n{
            let f=|v|d(d(self.leaf,r),v);
            offsets[r][d(q,r)]=true;
            for v in 0..n{
                powers[r][v]=f(m.powers[r][v]);
                if m.offsets[r][v]{offsets[r][f(v)]=true;}
            }
        }
        let mut events=vec![false;n];
        events[m.context[d(a,m.tower)]]=true;
        for v in 0..n{if offsets[q][v]{events[m.context[v]]=true;}}
        let context=(0..n).map(|v|m.context[powers[q][v]]).collect();
        (events,ZachosMacro{tower:q,context,powers,offsets})
    }
    /// Exact event decision on the unique infinite Zachos orbit, subject to
    /// an explicit finite-macro-state budget. No bound on concrete tree size.
    pub fn zachos_event(&self,max_macros:usize)->Result<Reach,Error>{
        let (_,mut m)=self.zachos_initial()?;
        let mut seen=HashSet::new();
        loop{
            if seen.contains(&m){return Ok(Reach::No);}
            if seen.len()==max_macros{return Ok(Reach::Budget);}
            seen.insert(m.clone());
            let (events,next)=self.zachos_advance(&m);
            if events.iter().zip(&self.accept).any(|(e,a)|*e&&*a){return Ok(Reach::Yes);}
            m=next;
        }
    }
}
#[cfg(test)]
mod zachos_tests {
    use super::*;
    #[test] fn macro_events_match_unique_concrete_orbit(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]};
        let (_,mut m)=a.zachos_initial().unwrap();
        let mut t=zachos_seed();
        for n in 0..10{
            let (events,next)=a.zachos_advance(&m);
            let mut actual=vec![false;3];
            for j in 0..=n+2{
                actual[a.eval(&t).unwrap()]=true;
                let redexes=t.redexes(Order::LeftOuter);
                assert_eq!(redexes.len(),1);
                if j<n+2{t=t.contract(&redexes[0],10_000).unwrap();}
            }
            assert_eq!(events,actual);
            m=next;
        }
    }
    #[test] fn parity_detector_exact_infinite_exclusion(){
        let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![false,true]};
        assert_eq!(a.zachos_event(100),Ok(Reach::No));
        let a=Automaton{accept:vec![true,false],..a};
        assert_eq!(a.zachos_event(100),Ok(Reach::Yes));
        assert_eq!(a.zachos_event(0),Ok(Reach::Budget));
    }
    #[test] fn later_macro_event(){
        // Saturated size detector: seed has ten leaves, first contraction fourteen.
        let n=15;
        let a=Automaton{leaf:1,delta:(0..n).map(|i|(0..n).map(|j|(i+j).min(n-1)).collect()).collect(),
            accept:(0..n).map(|i|i==14).collect()};
        assert!(!a.accept[a.eval(&zachos_seed()).unwrap()]);
        assert_eq!(a.zachos_event(10),Ok(Reach::Yes));
    }
}

#[derive(Clone,Debug,Eq,PartialEq)]
pub enum ConfigStates { Outside, Budget, Exact(Vec<bool>) }

impl Automaton {
    /// Future detector states on the entire forward-closed tower configuration
    /// family, not only on the original Zachos seed.
    pub fn zachos_config_states(&self,t:&Term,max_macros:usize)->Result<ConfigStates,Error>{
        let n=self.validate()?;
        let b=app(Term::S,Term::S);
        let a=app(app(Term::S,b.clone()),b.clone());
        fn tower_index(t:&Term,a:&Term,b:&Term)->Option<usize>{
            let mut k=0usize;
            let mut cur=t;
            loop{
                if cur==a{return Some(k);}
                match cur{
                    Term::App(l,r) if l.as_ref()==b=>{k=k.checked_add(1)?;cur=r.as_ref();}
                    _=>return None
                }
            }
        }
        let mut cur=t;
        let mut context=(0..n).collect::<Vec<_>>();
        let d=|x:usize,y:usize|self.delta[x][y];
        let (k,l)=loop{
            let Term::App(left,right)=cur else{return Ok(ConfigStates::Outside);};
            if let (Some(k),Some(l))=(tower_index(left,&a,&b),tower_index(right,&a,&b)){break(k,l);}
            if let Term::App(s,r)=left.as_ref(){
                if s.as_ref()==&Term::S && tower_index(r,&a,&b).is_some(){
                    let q=self.eval(r)?;
                    context=(0..n).map(|v|context[d(d(self.leaf,q),v)]).collect();
                    cur=right.as_ref();continue;
                }
            }
            return Ok(ConfigStates::Outside);
        };
        let (_,initial)=self.zachos_initial()?;
        let summary=|index:usize|{
            let mut m=initial.clone();
            for _ in 0..index{
                m=self.zachos_advance(&m).1;
                // Tower summaries do not depend on the context.
                m.context=(0..n).collect();
            }
            m
        };
        let left=summary(k);
        let mut m=summary(l);
        let q=m.tower;
        let mut states=vec![false;n];
        // All k+1 states through the initial countdown, including its endpoint.
        for v in 0..n{if left.offsets[q][v]{states[context[v]]=true;}}
        // Then continue from the checkpoint A T_l in its new context.
        m.context=(0..n).map(|v|context[left.powers[q][v]]).collect();
        let mut seen=HashSet::new();
        loop{
            if seen.contains(&m){return Ok(ConfigStates::Exact(states));}
            if seen.len()==max_macros{return Ok(ConfigStates::Budget);}
            seen.insert(m.clone());
            let (events,next)=self.zachos_advance(&m);
            for v in 0..n{states[v]|=events[v];}
            m=next;
        }
    }
    /// Returns None outside the configuration family.
    pub fn zachos_config_event(&self,t:&Term,max_macros:usize)->Result<Option<Reach>,Error>{
        Ok(match self.zachos_config_states(t,max_macros)?{
            ConfigStates::Outside=>None,
            ConfigStates::Budget=>Some(Reach::Budget),
            ConfigStates::Exact(states)=>Some(if states.iter().zip(&self.accept).any(|(x,y)|*x&&*y){Reach::Yes}else{Reach::No})
        })
    }
}
#[cfg(test)]
mod config_tests{
    use super::*;
    fn tower(k:usize)->Term{
        let b=app(Term::S,Term::S);
        let mut a=app(app(Term::S,b.clone()),b.clone());
        for _ in 0..k{a=app(b.clone(),a);}
        a
    }
    fn wrap(r:Term,t:Term)->Term{app(app(Term::S,r),t)}
    #[test] fn configuration_family_and_budget(){
        let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![false,true]};
        assert_eq!(a.zachos_config_event(&Term::S,100),Ok(None));
        for k in 0..5{for l in 0..5{
            let t=wrap(tower(2),app(tower(k),tower(l)));
            assert_eq!(a.zachos_config_states(&t,100),Ok(ConfigStates::Exact(vec![true,false])));
            assert_eq!(a.zachos_config_event(&t,0),Ok(Some(Reach::Budget)));
        }}
    }
    #[test] fn future_summary_recurses_through_context(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]};
        let t=app(tower(3),tower(1));
        let r=tower(2);
        let ConfigStates::Exact(states)=a.zachos_config_states(&t,10_000).unwrap() else{panic!("not exact");};
        let q=a.eval(&r).unwrap();
        let mut expected=vec![false;3];
        for v in 0..3{if states[v]{expected[a.delta[a.delta[a.leaf][q]][v]]=true;}}
        assert_eq!(a.zachos_config_states(&wrap(r,t),10_000),Ok(ConfigStates::Exact(expected)));
    }
    #[test] fn future_summary_is_inductive_on_concrete_steps(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]};
        for k in 0..4{for l in 0..4{
            let t=wrap(tower(1),app(tower(k),tower(l)));
            let ConfigStates::Exact(states)=a.zachos_config_states(&t,10_000).unwrap() else{panic!("not exact");};
            let u=t.step(Order::LeftOuter,1000).unwrap().unwrap();
            let ConfigStates::Exact(next)=a.zachos_config_states(&u,10_000).unwrap() else{panic!("not exact");};
            let mut expected=next;expected[a.eval(&t).unwrap()]=true;
            assert_eq!(states,expected);
        }}
    }
    #[test] fn seed_agrees_with_macro_solver(){
        let a=Automaton{leaf:0,delta:vec![vec![1,0,1],vec![2,1,1],vec![1,0,0]],accept:vec![false,true,false]};
        assert_eq!(a.zachos_config_event(&zachos_seed(),1000).unwrap(),Some(a.zachos_event(1000).unwrap()));
    }
}

impl Automaton {
    /// Exact unrestricted future-state set for the regular compositional
    /// domain: tower configurations, underapplied S contexts, and one-shot
    /// duplicators S S y z and guarded two-phase activation S (S S) y z.
    pub fn compositional_states(&self,t:&Term,max_macros:usize)->Result<ConfigStates,Error>{
        let n=self.validate()?;
        fn go(a:&Automaton,t:&Term,n:usize,budget:usize)->Result<ConfigStates,Error>{
            use ConfigStates::*;
            // The K recognizer is exact, and its overlap with underapplied
            // contexts has the same future-state semantics.
            match a.zachos_config_states(t,budget)?{
                Outside=>{}, result=>return Ok(result),
            }
            let mut args=Vec::new();
            let mut head=t;
            while let Term::App(l,r)=head{args.push(r.as_ref());head=l.as_ref();}
            args.reverse();
            let mut unit=vec![false;n];unit[a.leaf]=true;
            if args.is_empty(){return Ok(Exact(unit));}
            if args.len()<=2{
                let mut v=unit;
                for u in args{
                    match go(a,u,n,budget)?{
                        Exact(w)=>v=a.combine(&v,&w),
                        result=>return Ok(result)
                    }
                }
                return Ok(Exact(v));
            }
            if args.len()!=3{return Ok(Outside);}
            let y=args[1];let z=args[2];
            let low=|t:&Term| t==&Term::S || matches!(t,Term::App(l,_) if l.as_ref()==&Term::S);
            if !low(y){return Ok(Outside);}
            let activate=args[0]==&app(Term::S,Term::S);
            if args[0]!=&Term::S && !(activate&&low(z)){return Ok(Outside);}
            let vy=match go(a,y,n,budget)?{Exact(v)=>v,result=>return Ok(result)};
            let vz=match go(a,z,n,budget)?{Exact(v)=>v,result=>return Ok(result)};
            let b=a.combine(&unit,&unit);
            if activate{
                let yz=a.combine(&vy,&vz);
                let before=a.combine(&a.combine(&a.combine(&unit,&b),&vy),&vz);
                let middle=a.combine(&a.combine(&b,&vz),&yz);
                let after=a.combine(&a.combine(&unit,&yz),&a.combine(&vz,&yz));
                return Ok(Exact((0..n).map(|i|before[i]||middle[i]||after[i]).collect()));
            }
            let before=a.combine(&a.combine(&b,&vy),&vz);
            // After contraction, the two copies can independently follow
            // arbitrary descendant paths. Contracting immediately suffices.
            let after=a.combine(&a.combine(&unit,&vz),&a.combine(&vy,&vz));
            Ok(Exact(before.iter().zip(after).map(|(x,y)|*x||y).collect()))
        }
        go(self,t,n,max_macros)
    }
}
#[cfg(test)]
mod compositional_tests {
    use super::*;
    fn s()->Term{Term::S}
    fn dup(y:Term,z:Term)->Term{app(app(app(s(),s()),y),z)}
    fn size(cap:usize)->Automaton{
        Automaton{leaf:1,delta:(0..=cap).map(|i|(0..=cap).map(|j|(i+j).min(cap)).collect()).collect(),accept:vec![false;cap+1]}
    }
    fn finite_states(a:&Automaton,t:&Term)->Vec<bool>{
        let mut seen=HashSet::from([t.clone()]);
        let mut todo=VecDeque::from([t.clone()]);
        let mut out=vec![false;a.accept.len()];
        while let Some(t)=todo.pop_front(){
            out[a.eval(&t).unwrap()]=true;
            for p in t.redexes(Order::LeftOuter){
                let u=t.contract(&p,1000).unwrap();
                if seen.insert(u.clone()){todo.push_back(u);}
            }
        }
        out
    }
    #[test] fn finite_nested_duplication_exact(){
        let a=size(40);
        let z=dup(s(),app(s(),s()));
        let t=dup(app(s(),z.clone()),z);
        assert_eq!(a.compositional_states(&t,100),Ok(ConfigStates::Exact(finite_states(&a,&t))));
    }
    #[test] fn independent_descendants_after_duplication(){
        let a=size(20);
        let z=dup(s(),app(s(),s())); // 5 leaves, then 6
        let t=dup(s(),z);
        let ConfigStates::Exact(v)=a.compositional_states(&t,100).unwrap() else{panic!("not exact");};
        assert!(v[12]&&v[13]&&v[14]); // duplicated copies may have distinct sizes
        assert_eq!(v,finite_states(&a,&t));
    }
    #[test] fn independent_infinite_components(){
        let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![true,false]};
        let z=zachos_seed();
        let t=app(app(s(),z.clone()),z.clone());
        assert_eq!(a.compositional_states(&t,100),Ok(ConfigStates::Exact(vec![false,true])));
        let u=dup(s(),z);
        assert_eq!(a.compositional_states(&u,100),Ok(ConfigStates::Exact(vec![true,true])));
    }
    #[test] fn interaction_outside_domain(){
        let a=size(20);
        // Here the first argument has a different shape from either guard.
        let t=app(app(app(s(),app(s(),app(s(),s()))),s()),s());
        assert_eq!(a.compositional_states(&t,100),Ok(ConfigStates::Outside));
    }
}

#[cfg(test)]
mod activation_tests{
    use super::*;
    fn s()->Term{Term::S}
    fn activation(y:Term,z:Term)->Term{app(app(app(s(),app(s(),s())),y),z)}
    fn finite_states(a:&Automaton,t:&Term)->Vec<bool>{
        let mut seen=HashSet::from([t.clone()]);
        let mut todo=VecDeque::from([t.clone()]);
        let mut out=vec![false;a.accept.len()];
        while let Some(t)=todo.pop_front(){
            out[a.eval(&t).unwrap()]=true;
            for p in t.redexes(Order::LeftOuter){
                let u=t.contract(&p,1000).unwrap();
                if seen.insert(u.clone()){todo.push_back(u);}
            }
        }
        out
    }
    #[test] fn two_phase_all_four_guard_shapes(){
        let n=32;
        let a=Automaton{leaf:1,delta:(0..n).map(|i|(0..n).map(|j|(i+j).min(n-1)).collect()).collect(),accept:vec![false;n]};
        let inner=app(app(app(s(),s()),s()),s());
        for y in [s(),app(s(),inner.clone())]{
            for z in [s(),app(s(),inner.clone())]{
                let t=activation(y.clone(),z);
                assert_eq!(a.compositional_states(&t,100),Ok(ConfigStates::Exact(finite_states(&a,&t))));
            }
        }
    }
    #[test] fn head_activation_preserves_domain_with_infinite_component(){
        let a=Automaton{leaf:1,delta:vec![vec![0,1],vec![1,0]],accept:vec![true,false]};
        let t=activation(s(),app(s(),zachos_seed()));
        let u=t.contract(&[],1000).unwrap();
        let v=u.contract(&[],1000).unwrap();
        for w in [&t,&u,&v]{assert!(matches!(a.compositional_states(w,100),Ok(ConfigStates::Exact(_))));}
        let ConfigStates::Exact(x)=a.compositional_states(&t,100).unwrap() else{panic!()};
        let ConfigStates::Exact(y)=a.compositional_states(&u,100).unwrap() else{panic!()};
        assert!(y.iter().enumerate().all(|(i,b)|!*b||x[i]));
    }
    #[test] fn two_phase_sizes(){
        let n=32;
        let a=Automaton{leaf:1,delta:(0..n).map(|i|(0..n).map(|j|(i+j).min(n-1)).collect()).collect(),accept:vec![false;n]};
        let t=activation(s(),app(s(),s()));
        let ConfigStates::Exact(v)=a.compositional_states(&t,100).unwrap() else{panic!()};
        assert_eq!(v.iter().enumerate().filter_map(|(i,b)|b.then_some(i)).collect::<Vec<_>>(),vec![6,7,9]);
    }
}


pub mod symbolic;
#[cfg(test)]
mod compact;
