type I = i128;

fn reduce(n: I, m: I) -> I {
    n.rem_euclid(m)
}

fn inverse(a: I, m: I) -> I {
    let (mut r, mut s) = (a, m);
    let (mut u, mut v) = (1, 0);
    while s != 0 {
        let q = r / s;
        (r, s) = (s, r - q * s);
        (u, v) = (v, u - q * v);
    }
    assert_eq!(r, 1);
    reduce(u, m)
}

struct Tree(Vec<Vec<usize>>);

impl Tree {
    fn vertex(&mut self) -> usize {
        self.0.push(Vec::new());
        self.0.len() - 1
    }

    fn edge(&mut self, a: usize, b: usize) {
        self.0[a].push(b);
        self.0[b].push(a);
    }

    fn arm(&mut self, mut a: usize, length: usize) {
        for _ in 0..length {
            let b = self.vertex();
            self.edge(a, b);
            a = b;
        }
    }

    fn path(lengths: &[usize]) -> Self {
        let mut graph = Self(vec![Vec::new(); lengths.len()]);
        for (a, &length) in lengths.iter().enumerate() {
            if a > 0 {
                graph.edge(a - 1, a);
            }
            graph.arm(a, length);
        }
        graph.arm(0, 1);
        graph.arm(lengths.len() - 1, 1);
        graph
    }

    fn characteristic(&self, a: usize, predecessor: usize, modulus: I) -> (I, I) {
        let mut unrestricted = 100;
        let mut unmatched = 1;
        for &b in &self.0[a] {
            if b == predecessor {
                continue;
            }
            let (both, free) = self.characteristic(b, a, modulus);
            let d = self.0[a].len() as I;
            let e = self.0[b].len() as I;
            let denominator = (d + e).pow(2);
            let numer = 1800 * (d * d + e * e);
            let binary = 2_i128.pow(denominator.trailing_zeros());
            assert_eq!(numer % binary, 0);
            let weight = reduce(numer / binary * inverse(denominator / binary, modulus), modulus);
            unrestricted = reduce(unrestricted * both - reduce(unmatched * weight, modulus) * free, modulus);
            unmatched = reduce(unmatched * both, modulus);
        }
        (unrestricted, unmatched)
    }
}

fn main() {
    let mut checked = 0;
    for r in (4..=20).step_by(2) {
        for seed in 0..50 {
            let lengths: Vec<usize> =
                (0..r).map(|i| 2 + (i * i + seed * i + seed * seed) % 13).collect();
            let q: usize = lengths.iter().map(|&length| length - 1).sum();
            let vertices = lengths.iter().sum::<usize>() + r + 2;
            let order = 2 * vertices - (r + 6 + q);
            if order > 58 {
                continue;
            }
            let modulus = 2_i128.pow((order + 3) as u32);
            let graph = Tree::path(&lengths);
            let value = graph.characteristic(0, usize::MAX, modulus).0;
            let leading = 2_i128.pow(order as u32);
            assert_eq!(value % leading, 0);
            let mut target = if ((r - 2) / 2) % 2 == 0 { 1 } else { 7 };
            if q % 2 == 1 {
                target = target * 5 % 8;
            }
            assert_eq!((value / leading) % 8, target);
            checked += 1;
        }
    }
    println!("Direct weighted tree characteristic checks: {checked}");
}
