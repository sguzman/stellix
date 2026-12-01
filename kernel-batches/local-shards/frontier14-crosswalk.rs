use std::{collections::BTreeMap, env, fs, path::{Path, PathBuf}, process::Command};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Tree { S, H, App(Box<Tree>, Box<Tree>) }

struct Parser<'a> { s: &'a [u8], i: usize }
impl<'a> Parser<'a> {
    fn new(s: &'a str) -> Self { Self { s: s.as_bytes(), i: 0 } }
    fn ws(&mut self) { while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() { self.i += 1; } }
    fn eat(&mut self, b: u8) -> bool { self.ws(); if self.s.get(self.i) == Some(&b) { self.i += 1; true } else { false } }
    fn word(&mut self, w: &[u8]) -> bool { self.ws(); if self.s.get(self.i..self.i+w.len()) == Some(w) { self.i += w.len(); true } else { false } }
    fn debug_tree(&mut self) -> Option<Tree> {
        self.ws();
        if self.word(b"S") { return Some(Tree::S); }
        if self.word(b"App") && self.eat(b'(') {
            let l = self.debug_tree()?;
            if !self.eat(b',') { return None; }
            let r = self.debug_tree()?;
            if !self.eat(b')') { return None; }
            return Some(Tree::App(Box::new(l), Box::new(r)));
        }
        None
    }
    fn lean_tree(&mut self) -> Option<Tree> {
        self.ws();
        if self.eat(b'(') { let t = self.lean_tree()?; if !self.eat(b')') { return None; } return Some(t); }
        if self.word(b".s") { return Some(Tree::S); }
        if self.word(b".hole") {
            self.ws();
            while self.i < self.s.len() && self.s[self.i].is_ascii_digit() { self.i += 1; }
            return Some(Tree::H);
        }
        if self.word(b".app") {
            let l = self.lean_tree()?; let r = self.lean_tree()?;
            return Some(Tree::App(Box::new(l), Box::new(r)));
        }
        None
    }
}

fn mark(t: &Tree, origin: usize, n: &mut usize) -> Tree {
    match t {
        Tree::S => { let k = *n; *n += 1; if k == origin { Tree::H } else { Tree::S } },
        Tree::H => Tree::H,
        Tree::App(l,r) => Tree::App(Box::new(mark(l,origin,n)),Box::new(mark(r,origin,n))),
    }
}
fn fmt(t: &Tree, out: &mut String) {
    match t { Tree::S => out.push('S'), Tree::H => out.push('H'), Tree::App(l,r) => { out.push('('); fmt(l,out); fmt(r,out); out.push(')'); } }
}
fn files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for e in fs::read_dir(dir)? { let p=e?.path(); if p.is_dir(){files(&p,out)?} else if p.extension().is_some_and(|x| x=="txt" || x=="lean"){out.push(p)} }
    Ok(())
}
fn scan_source(label: &str, text: &str, found: &mut BTreeMap<String,Vec<String>>) {
    for line in text.lines() {
        let Some((head,expr))=line.split_once(": Template :=") else { continue };
        let Some(name)=head.strip_prefix("def ").map(str::trim).filter(|n| n.ends_with("Input")) else { continue };
        let mut p=Parser::new(expr); let Some(tree)=p.lean_tree() else { continue };
        p.ws(); if p.i != p.s.len() { continue; }
        let mut key=String::new(); fmt(&tree,&mut key);
        found.entry(key).or_default().push(format!("{label}::{name}"));
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let root=PathBuf::from(env::args().nth(1).unwrap_or_else(|| "problems/wolfram-s-combinator".into()));
    let unknown=root.join("FRONTIER14_UNKNOWN.txt");
    let mut targets=BTreeMap::<String,Vec<String>>::new();
    for (i,line) in fs::read_to_string(unknown)?.lines().enumerate().skip(5) {
        let Some((origin,rest))=line.split_once('\t') else { continue };
        let origin:usize=origin.parse()?;
        let Some((_,tree_text))=rest.rsplit_once('\t') else { continue };
        let mut p=Parser::new(tree_text); let Some(tree)=p.debug_tree() else { continue };
        let mut n=0; let marked=mark(&tree,origin,&mut n); let mut key=String::new(); fmt(&marked,&mut key);
        targets.entry(key).or_default().push(format!("unknown-line-{} origin={origin}",i+1));
    }
    let mut srcs=Vec::new();
    files(&root,&mut srcs)?;
    let shared_cache=root.join("../../../formal-conjectures");
    if shared_cache.is_dir() { files(&shared_cache,&mut srcs)?; }
    let mut found=BTreeMap::<String,Vec<String>>::new();
    for path in srcs {
        let Ok(text)=fs::read_to_string(&path) else { continue };
        scan_source(&path.display().to_string(),&text,&mut found);
    }
    let historical="6489f3b80af33eba988dd21340622d78145f78c6:problems/wolfram-s-combinator/kernel-batches/Proofs.lean.txt";
    let replay=Command::new("git").args(["show",historical]).output()?;
    if replay.status.success() {
        scan_source(&format!("git:{historical}"),&String::from_utf8_lossy(&replay.stdout),&mut found);
    }
    let mapped=targets.iter().filter(|(k,_)|found.contains_key(*k)).count();
    println!("targets={} distinct={} exact_input_matches={}",targets.values().map(Vec::len).sum::<usize>(),targets.len(),mapped);
    for (k,refs) in targets {
        if let Some(src)=found.get(&k) { println!("MATCH\t{}\t{}\t{}",refs.join(","),k,src.join(",")); }
        else { println!("UNMAPPED\t{}\t{}",refs.join(","),k); }
    }
    Ok(())
}
