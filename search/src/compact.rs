//! Local validation of shared parallel proof circuits. No expanded trees.
//! Each successful proof row is justified by a previous row or a native
//! S-parallel constructor. This executable check complements, not replaces,
//! the generic Lean soundness theorem.
use crate::{Automaton, symbolic::SymbolicAlgebra};

type Check<T> = Result<T, &'static str>;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Node { S, H, App(usize,usize) }
#[derive(Clone, Debug)]
struct Row { kind:usize, src:usize, dst:usize, deps:Vec<usize> }
#[derive(Clone, Debug)]
struct Witness {
    line:usize, start:usize, goal:usize, input:String,
    nodes:Vec<Node>, labels:Vec<usize>, rows:Vec<Row>, chain:Vec<usize>,
}
fn nums(line:&str)->Check<Vec<usize>> {
    line.split_whitespace().map(|x|x.parse().map_err(|_|"number")).collect()
}
fn machine(text:&str)->Check<SymbolicAlgebra>{
    let mut ls=text.lines();
    let header=nums(ls.next().ok_or("machine header")?)?;
    let [n,s,h]=header.as_slice() else{return Err("machine header")};
    let n=*n; let s=*s; let h=*h;
    let f=nums(ls.next().ok_or("accept")?)?;
    if n==0||s>=n||h>=n||f.len()!=n||f.iter().any(|&x|x>1){return Err("machine shape")}
    let d=ls.map(nums).collect::<Check<Vec<_>>>()?;
    if d.len()!=n||d.iter().any(|r|r.len()!=n||r.iter().any(|&q|q>=n)){return Err("machine table")}
    Ok(SymbolicAlgebra{algebra:Automaton{leaf:s,delta:d,accept:f.iter().map(|&x|x==1).collect()},hole_states:vec![h]})
}
fn parse(text:&str)->Check<Witness>{
    let mut ls=text.lines();
    let h=nums(ls.next().ok_or("header")?)?;
    let [line,start,goal,n,p,k]=h.as_slice() else{return Err("header")};
    let (line,start,goal,n,p,k)=(*line,*start,*goal,*n,*p,*k);
    let input=ls.next().ok_or("input")?.to_owned();
    let rest=ls.collect::<Vec<_>>();
    if n.checked_add(p).and_then(|x|x.checked_add(1))!=Some(rest.len()){return Err("length")}
    let mut nodes=Vec::new();let mut labels=Vec::new();
    for l in &rest[..n]{
        let v=nums(l)?;
        let (node,label)=match v.as_slice(){
            [0,q]=>(Node::S,*q),
            [1,q]=>(Node::H,*q),
            [2,l,r,q]=>(Node::App(*l,*r),*q),
            _=>return Err("node encoding"),
        };
        nodes.push(node);labels.push(label);
    }
    let mut rows=Vec::new();
    for l in &rest[n..n+p]{
        let v=nums(l)?;
        let [kind,src,dst,deps @ ..]=v.as_slice() else{return Err("row encoding")};
        rows.push(Row{kind:*kind,src:*src,dst:*dst,deps:deps.to_vec()});
    }
    let chain=nums(rest[n+p])?;
    if chain.len()!=k{return Err("chain length")}
    Ok(Witness{line,start,goal,input,nodes,labels,rows,chain})
}
fn parts(nodes:&[Node],id:usize)->Check<(usize,usize)>{
    match nodes.get(id){Some(Node::App(l,r))=>Ok((*l,*r)),_=>Err("expected application")}
}
fn app_at(nodes:&[Node],id:usize,l:usize,r:usize)->bool{
    nodes.get(id)==Some(&Node::App(l,r))
}
// Match the small intended input against the shared graph. Each recursive
// call consumes a token of the input, so even an exponentially large
// incorrect graph cannot cause an expanded traversal.
fn input_matches(nodes:&[Node],id:usize,bytes:&[u8],at:&mut usize)->Check<()>{
    let token=*bytes.get(*at).ok_or("input ended")?;*at+=1;
    match token{
        b'S' if nodes.get(id)==Some(&Node::S)=>Ok(()),
        b'H' if nodes.get(id)==Some(&Node::H)=>Ok(()),
        b'('=>{
            let (l,r)=parts(nodes,id)?;
            input_matches(nodes,l,bytes,at)?;
            input_matches(nodes,r,bytes,at)?;
            if bytes.get(*at)!=Some(&b')'){return Err("input close")}
            *at+=1;Ok(())
        }
        _=>Err("input mismatch"),
    }
}
fn verify(a:&SymbolicAlgebra,w:&Witness,expected:&str)->Check<usize>{
    // Audit the actual automaton used, not a separately claimed audit.
    let au=a.observation_audit().map_err(|_|"invalid machine")?;
    if (au.head_crossings,au.argument_crossings,au.bad_accepting)!=(0,0,0){return Err("unsafe machine")}
    let n=w.nodes.len();let q=a.algebra.accept.len();
    if a.hole_states.len()!=1||w.labels.len()!=n||w.start>=n||w.goal>=n{return Err("bounds")}
    for (i,node) in w.nodes.iter().enumerate(){
        let actual=match *node{
            Node::S=>a.algebra.leaf,
            Node::H=>a.hole_states[0],
            Node::App(l,r)=>{
                if l>=i||r>=i{return Err("non-topological graph")}
                a.algebra.delta[w.labels[l]][w.labels[r]]
            }
        };
        if w.labels[i]>=q||w.labels[i]!=actual{return Err("label mismatch")}
    }
    if w.input!=expected||expected.len()>512{return Err("wrong input binding")}
    let mut at=0;input_matches(&w.nodes,w.start,expected.as_bytes(),&mut at)?;
    if at!=expected.len(){return Err("input tail")}
    for (i,row) in w.rows.iter().enumerate(){
        if row.src>=n||row.dst>=n||row.deps.iter().any(|&j|j>=i){return Err("proof bounds")}
        let valid=match (row.kind,row.deps.as_slice()){
            (0,[])=>w.nodes[row.src]==Node::S&&w.nodes[row.dst]==Node::S,
            (1,[])=>w.nodes[row.src]==Node::H&&w.nodes[row.dst]==Node::H,
            (2,[l,r])=>{
                let l=&w.rows[*l];let r=&w.rows[*r];
                app_at(&w.nodes,row.src,l.src,r.src)&&app_at(&w.nodes,row.dst,l.dst,r.dst)
            }
            (3,[x,y,z])=>{
                let x=&w.rows[*x];let y=&w.rows[*y];let z=&w.rows[*z];
                let (sxy,sz)=parts(&w.nodes,row.src)?;
                let (sx,sy)=parts(&w.nodes,sxy)?;
                let (s,xx)=parts(&w.nodes,sx)?;
                let (xz,yz)=parts(&w.nodes,row.dst)?;
                w.nodes[s]==Node::S&&xx==x.src&&sy==y.src&&sz==z.src&&
                    app_at(&w.nodes,xz,x.dst,z.dst)&&app_at(&w.nodes,yz,y.dst,z.dst)
            }
            _=>false,
        };
        if !valid{return Err("invalid parallel row")}
    }
    let mut current=w.start;
    for &j in &w.chain{
        let row=w.rows.get(j).ok_or("chain bounds")?;
        if row.src!=current{return Err("disconnected chain")}
        current=row.dst;
    }
    if current!=w.goal{return Err("wrong goal")}
    let label=w.labels[current];
    if !a.algebra.accept[label]{return Err("nonaccepting goal")}
    Ok(label)
}

#[cfg(test)]
pub(crate) fn replay_all(){
    let a=machine(include_str!("../../compact-witnesses/machine.tsv")).unwrap();
    let expected=include_str!("../../FRONTIER14_PROOF_BACKLOG101.tsv").lines().collect::<Vec<_>>();
    for (id,src,n,p,k,state) in [
        (14,include_str!("../../compact-witnesses/case14.tsv"),14,8,1,4),
        (74,include_str!("../../compact-witnesses/case74.tsv"),20461,15826,25,36),
        (75,include_str!("../../compact-witnesses/case75.tsv"),16438,12603,25,36),
    ]{
        let w=parse(src).unwrap();
        assert_eq!((w.line,w.nodes.len(),w.rows.len(),w.chain.len()),(id,n,p,k));
        let (_,input)=expected[id-1].split_once('\t').unwrap();
        assert_eq!(verify(&a,&w,input),Ok(state));
        // Reject wrong theorem input, invalid topology, corrupted labels,
        // forward proof dependencies, forged root inference, disconnected
        // chain, false endpoint, and a nonaccepting automaton.
        assert_eq!(verify(&a,&w,"H"),Err("wrong input binding"));
        let mut bad=w.clone();bad.nodes[2]=Node::App(2,0);
        assert_eq!(verify(&a,&bad,input),Err("non-topological graph"));
        let mut bad=w.clone();bad.labels[0]=(bad.labels[0]+1)%a.algebra.accept.len();
        assert_eq!(verify(&a,&bad,input),Err("label mismatch"));
        let mut bad=w.clone();let i=bad.rows.iter().position(|r|r.kind==3).unwrap();
        bad.rows[i].deps[0]=i;
        assert_eq!(verify(&a,&bad,input),Err("proof bounds"));
        let mut bad=w.clone();bad.rows[i].dst=bad.rows[i].src;
        assert!(verify(&a,&bad,input).is_err());
        let mut bad=w.clone();bad.chain[0]=bad.rows.len();
        assert_eq!(verify(&a,&bad,input),Err("chain bounds"));
        let mut bad=w.clone();bad.chain.clear();
        assert_eq!(verify(&a,&bad,input),Err("wrong goal"));
        let mut bad=w.clone();bad.goal=0;
        assert_eq!(verify(&a,&bad,input),Err("wrong goal"));
        let mut rejected=a.clone();rejected.algebra.accept.fill(false);
        assert_eq!(verify(&rejected,&w,input),Err("nonaccepting goal"));
        eprintln!("frontier14 compact verified line={id} nodes={n} rows={p} rounds={k} final={state} rejection_controls=9");
    }
}
#[test]
fn fourteen_leaf_compact_proof_replay(){replay_all();}
