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
pub enum Error { SizeOverflow, NotRedex, LeafLimit, InvalidAutomaton }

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
