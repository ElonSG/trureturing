type I = i128;
const ROOT: usize = usize::MAX;

struct Tree {
    edges: Vec<Vec<usize>>,
    shifts: Vec<i32>,
}

impl Tree {
    fn append(&mut self, v: usize, shift: i32) -> usize {
        let w = self.edges.len();
        self.edges[v].push(w);
        self.edges.push(vec![v]);
        self.shifts.push(shift);
        w
    }

    fn scaled(x: I, shift: i32) -> I {
        if shift < 0 {
            return x * 2_i128.pow((-shift) as u32);
        }
        let divisor = 2_i128.pow(shift as u32);
        assert_eq!(x % divisor, 0);
        x / divisor
    }

    fn determinant(&self, v: usize, parent: usize) -> (I, I) {
        let mut full = Self::scaled(100, self.shifts[v]);
        let mut unmatched = 1;
        for &w in &self.edges[v] {
            if w == parent { continue; }
            let (sub, free) = self.determinant(w, v);
            let (d, e) = (self.edges[v].len() as I, self.edges[w].len() as I);
            let numer = 1800 * (d*d + e*e);
            let denom = (d+e).pow(2);
            assert_eq!(numer % denom, 0);
            let weight = Self::scaled(numer / denom, self.shifts[v] + self.shifts[w]);
            full = (full * sub - weight * unmatched * free).rem_euclid(8);
            unmatched = (unmatched * sub).rem_euclid(8);
        }
        (full, unmatched)
    }
}

fn choices(core: &[Vec<usize>], trivalent: &[bool], root: usize, parent: usize)
    -> ([usize; 3], [usize; 3]) {
    let mut free = [1,0,0];
    let mut joined = [0;3];
    for &w in &core[root] {
        if w == parent { continue; }
        let (child, child_free) = choices(core, trivalent, w, root);
        let mut a = [0;3];
        let mut b = [0;3];
        for i in 0..=2 {
            for j in 0..=2-i {
                a[i+j] += free[i]*child[j];
                b[i+j] += joined[i]*child[j]+free[i]*child_free[j];
            }
        }
        free = a;
        joined = b;
    }
    let mut all = joined;
    if trivalent[root] {
        all[1] += free[0];
        all[2] += free[1];
    }
    (all, free)
}

fn check(core: &[Vec<usize>], seed: usize, single: &[usize]) -> Option<(usize, usize, usize)> {
    let k = core.len();
    let mut graph = Tree { edges: core.to_vec(), shifts: vec![1;k] };
    let mut arms = Vec::new();
    let mut trivalent = vec![false;k];
    let mut l = 0;
    for (i, adjacent) in core.iter().enumerate() {
        let slots = 3-adjacent.len();
        let direct_arm = single.contains(&i);
        trivalent[i] = !direct_arm;
        if direct_arm { arms.push(i); }
        for _ in 0..slots-usize::from(direct_arm) {
            let v = graph.append(i,-2);
            graph.append(v,2);
            arms.push(v);
            l+=1;
        }
    }
    if l%2==1 { return None; }
    let mut q = 0;
    for (i,&v) in arms.iter().enumerate() {
        let length = if seed==0 && i==0 { 13 } else { 2+(i*seed+seed)%5 };
        let mut u = v;
        for _ in 1..length { u=graph.append(u,1); }
        graph.append(u,2);
        q+=length-1;
    }
    assert_eq!(arms.len(),k+2);
    assert_eq!(graph.shifts.iter().sum::<i32>(), (3*k+q+4) as i32);
    let (counts,_) = choices(core,&trivalent,0,ROOT);
    let (full,_) = graph.determinant(0,ROOT);
    let expected = if counts[0]==0 { 4*(counts[2]%2) as I }
        else { 7_i128.pow((k/2) as u32)%8+4*(counts[2]%2) as I };
    assert_eq!(full, (expected*5_i128.pow((q%2) as u32)).rem_euclid(8), "k={k}, l={l}, q={q}, counts={counts:?}, core={core:?}");
    Some((counts[0],counts[2],graph.edges.len()))
}

fn main() {
    let mut cases=0;
    let mut perfect=0;
    let mut obstructed=0;
    for k in (4..=32).step_by(2) {
        for seed in 0..40 {
            let mut core=vec![Vec::new();k];
            for v in 1..k {
                let options:Vec<_>=(0..v).filter(|&i|core[i].len()<3).collect();
                let parent=options[(seed*seed+v*v+seed*v)%options.len()];
                core[v].push(parent);
                core[parent].push(v);
            }
            let mut single: Vec<usize> = (0..k).filter(|&i|core[i].len()==2).collect();
            if seed%2==1 {
                let eligible: Vec<usize> = (0..k).filter(|&i|core[i].len()==1).collect();
                single.extend(eligible.iter().take(2));
            }
            if let Some((p,c,_))=check(&core,seed,&single) {
                cases+=1;
                perfect+=usize::from(p==1);
                obstructed+=usize::from(p==1 && c%2==0);
            }
        }
    }
    let mut core = vec![Vec::new();12];
    for i in 1..12 {
        core[i-1].push(i);
        core[i].push(i-1);
    }
    let example = check(&core,0,&[9,11]).unwrap();
    assert_eq!(example,(1,10,75));
    println!("Example (perfect, correction, vertices): {example:?}");
    println!("{cases} cases, {perfect} perfect cores, {obstructed} with even correction");
}
