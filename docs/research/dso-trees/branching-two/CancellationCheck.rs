type Int = i128;
const ROOT: usize = usize::MAX;

#[derive(Clone)]
struct Tree(Vec<Vec<usize>>);

impl Tree {
    fn new() -> Self { Self(vec![vec![]]) }

    fn append(&mut self, v: usize) -> usize {
        let u = self.0.len();
        self.0[v].push(u);
        self.0.push(vec![v]);
        u
    }

    // Give each center with arms exponent -1 and each leaf 2, with all other exponents 1.
    // Rescale the diagonal and squared edge weights before the tree recurrence.
    fn determinant(&self, v: usize, parent: usize, exp: &[i32], modulus: Int) -> (Int, Int) {
        let mut sum = match exp[v] { 1 => 10, 2 => 2, -1 => 250, _ => unreachable!() };
        let mut free = 1;
        for &u in &self.0[v] {
            if u == parent { continue; }
            let (sub, spare) = self.determinant(u, v, exp, modulus);
            let a = self.0[u].len() as Int;
            let b = self.0[v].len() as Int;
            let numer = 450 * (a*a + b*b);
            let denom = (a+b).pow(2);
            assert_eq!(numer % denom, 0);
            let w = numer / denom;
            let w = match exp[u] + exp[v] {
                3 => { assert_eq!(w%125, 0); w/125 },
                2 => { assert_eq!(w%25, 0); w/25 },
                0 => w,
                -2 => 25*w,
                _ => unreachable!(),
            };
            sum = (sum*sub - w*free*spare).rem_euclid(modulus);
            free = free*sub % modulus;
        }
        (sum, free)
    }

    // Return the size and multiplicity of a maximum matching of a component,
    // together with the corresponding pair when its root is unavailable.
    fn rooted(&self, v: usize, parent: usize, skip: usize) -> (Matching, Matching) {
        let mut best = Matching(0, 1);
        let mut free = best;
        for &u in &self.0[v] {
            if u == parent || u == skip || self.0[u].len() != 3 { continue; }
            let (sub, spare) = self.rooted(u, v, skip);
            let joined = free.combine(spare).combine(Matching(1, 1));
            best = best.combine(sub).max(joined);
            free = free.combine(sub);
        }
        (best, free)
    }

    fn forest(&self, skip: usize) -> Matching {
        let mut seen = vec![false; self.0.len()];
        let mut answer = Matching(0, 1);
        for v in 0..self.0.len() {
            if seen[v] || v == skip || self.0[v].len() != 3 { continue; }
            let mut stack = vec![v];
            while let Some(u) = stack.pop() {
                if seen[u] { continue; }
                seen[u] = true;
                for &w in &self.0[u] {
                    if self.0[w].len() == 3 && w != skip { stack.push(w); }
                }
            }
            answer = answer.combine(self.rooted(v, ROOT, skip).0);
        }
        answer
    }
}

#[derive(Clone, Copy)]
struct Matching(usize, Int);

impl Matching {
    fn combine(self, rhs: Self) -> Self { Self(self.0 + rhs.0, self.1*rhs.1) }
    fn max(self, rhs: Self) -> Self {
        if self.0 > rhs.0 { self } else if self.0 < rhs.0 { rhs }
        else { Self(self.0, self.1 + rhs.1) }
    }
}

fn power(mut a: Int, mut n: usize, modulus: Int) -> Int {
    let mut b = 1;
    while n > 0 {
        if n%2 == 1 { b = (b*a).rem_euclid(modulus); }
        a = a*a % modulus;
        n /= 2;
    }
    b
}

fn check(h: &Tree, seed: usize) -> (Int, Int, bool) {
    let n = h.0.len();
    let r = h.0.iter().filter(|adj| adj.len() == 3).count();
    let Matching(nu, count) = h.forest(ROOT);
    let mut incidence = [0; 3];
    for t in 0..n {
        if h.0[t].len() != 3 { continue; }
        let Matching(size, ways) = h.forest(t);
        if size == nu {
            for &x in &h.0[t] {
                let deg = h.0[x].len();
                if deg < 3 { incidence[deg] += ways; }
            }
        }
    }
    let mut tree = h.clone();
    let mut q = 0;
    for x in 0..n {
        for j in 0..(3 - h.0[x].len()) {
            let length = 2 + (seed + x*x + 3*j) % 7;
            q += length - 1;
            let mut t = x;
            for _ in 0..length { t = tree.append(t); }
        }
    }
    let mut exp = vec![1; tree.0.len()];
    for (v, adj) in tree.0.iter().enumerate() {
        if adj.len() == 1 { exp[v] = 2; }
    }
    for (v, adj) in h.0.iter().enumerate() {
        if adj.len() < 3 { exp[v] = -1; }
    }
    let scale = 5_i128.pow((r-2*nu) as u32);
    let residue = tree.determinant(0, ROOT, &exp, 25*scale).0;
    assert_eq!(residue%scale, 0);
    let mut c = power(-576, nu, 25) * power(16, r-2*nu, 25) % 25;
    for adj in &h.0 {
        if adj.len() < 3 { c = c * (2000 - 208*(3-adj.len()) as Int) % 25; }
    }
    let units = power(2, tree.0.len()-q, 25)*power(9, q, 25)%25;
    let correction = 2*incidence[2] + incidence[1];
    let target = units*c*(count + 5*correction);
    assert_eq!((residue/scale * power(16,n,25)).rem_euclid(25), target.rem_euclid(25));
    (count, correction, q%2 == 1)
}

fn main() {
    let mut checks = 0;
    let mut divisible = 0;
    let mut excluded = 0;
    let mut exceptional = 0;
    for m in 1..=99 {
        let mut h = Tree::new();
        for i in 0..2*m { h.append(i); }
        for x in 0..=2*m {
            while h.0[x].len() < 3 { h.append(x); }
        }
        for seed in 0..7 {
            let (count, correction, odd) = check(&h, seed);
            assert_eq!(count, m as Int + 1);
            assert_eq!(correction, count + 2);
            if count%5 == 0 {
                divisible += 1;
                assert_eq!((count/5+correction)%5 == 0, count%25 == 15);
                if odd && count%25 != 15 { excluded += 1; }
                if odd && count%25 == 15 { exceptional += 1; }
            }
            checks += 1;
        }
    }
    for seed in 0..300 {
        let mut h = Tree::new();
        for v in 1..=21 {
            let available: Vec<_> = (0..v).filter(|&u| h.0[u].len()<3).collect();
            h.append(available[(seed*seed + v*v + seed*v)%available.len()]);
        }
        let (count, correction, odd) = check(&h, seed);
        if count%5 == 0 {
            divisible += 1;
            if odd && h.0.iter().filter(|a| a.len()<3).count()%2==1 && (count/5+correction)%5!=0 {
                excluded += 1;
            }
        }
        checks += 1;
    }
    println!("Checks {checks}; 5|N {divisible}; odd q and k, nonzero correction {excluded}; exceptional odd paths with odd q {exceptional}");
}
