use std::collections::BTreeSet;
const N: usize = 10;
const M: usize = 1 << (N - 1);
type Graph = [u16; N];
type Matrix = [[u64; N]; N];
fn pow(mut b: u64, mut k: u64, m: u64) -> u64 {
    let mut r = 1;
    while k != 0 {
        if k % 2 == 1 {
            r = r * b % m;
        }
        b = b * b % m;
        k /= 2;
    }
    r
}
fn canonical(g: &Graph, n: usize) -> u64 {
    let mut classes = [0u8; N];
    let mut count = 1;
    let mut keys = [(0usize, 0u64); N];
    loop {
        for i in 0..n {
            let mut code = u64::from(classes[i]) << 40;
            for (j, c) in classes.iter().enumerate().take(n) {
                if g[i] >> j & 1 != 0 {
                    code += 1u64 << (4 * c);
                }
            }
            keys[i] = (i, code);
        }
        keys[..n].sort_unstable_by_key(|k| k.1);
        let mut label = 0;
        for i in 0..n {
            if i > 0 && keys[i - 1].1 != keys[i].1 {
                label += 1;
            }
            classes[keys[i].0] = label;
        }
        if label + 1 == count {
            break;
        }
        count = label + 1;
    }
    fn extend(
        g: &Graph,
        n: usize,
        keys: &[(usize, u64); N],
        i: usize,
        order: &mut [usize; N],
        used: u16,
        bits: u64,
        best: &mut u64,
    ) {
        if i == n {
            *best = bits;
            return;
        }
        let mut todo = 0u16;
        for &(j, code) in &keys[..n] {
            if code != keys[i].1 || used >> j & 1 != 0 {
                continue;
            }
            let same =
                (0..n).any(|h| todo >> h & 1 != 0 && (g[j] ^ g[h]) & !(1 << j | 1 << h) == 0);
            if same {
                continue;
            }
            todo |= 1 << j;
            let mut next = bits;
            for &h in &order[..i] {
                next = (next << 1) | u64::from(g[j] >> h & 1);
            }
            if next > (*best >> (n * (n - 1) / 2 - i * (i + 1) / 2)) {
                continue;
            }
            order[i] = j;
            extend(g, n, keys, i + 1, order, used | 1 << j, next, best);
        }
    }
    let mut best = u64::MAX;
    extend(g, n, &keys, 0, &mut [0; N], 0, 0, &mut best);
    best
}
fn decode(n: usize, mut code: u64) -> Graph {
    let mut g = [0; N];
    for i in (0..n).rev() {
        for j in (0..i).rev() {
            if code & 1 != 0 {
                g[i] |= 1 << j;
                g[j] |= 1 << i;
            }
            code >>= 1;
        }
    }
    g
}
fn augment(graphs: &BTreeSet<u64>, n: usize) -> BTreeSet<u64> {
    let mut next = BTreeSet::new();
    for &code in graphs {
        let mut g = decode(n - 1, code);
        for row in 1..1 << (n - 1) {
            g[n - 1] = row;
            for i in 0..n - 1 {
                g[i] = (g[i] & !(1 << (n - 1))) | ((row >> i & 1) << (n - 1));
            }
            next.insert(canonical(&g, n));
        }
    }
    next
}
struct Obstruction {
    p: u64,
    w: Matrix,
    logcosh: [u64; M + 1],
    inv: [u64; 2 * M + 1],
    fac: [u64; 2 * M + 1],
}
impl Obstruction {
    fn new(p: u64, sign: u64) -> Self {
        assert!(p > 2 * M as u64 && (2..).take_while(|x| x * x <= p).all(|x| p % x != 0));
        assert!(p * p * (M as u64 + 3) < u64::MAX);
        let mut inv = [0; 2 * M + 1];
        let mut fac = [1; 2 * M + 1];
        let mut logcosh = [0; M + 1];
        let mut roots = [0; 2 * N * N + 1];
        for i in 1..=2 * M {
            fac[i] = fac[i - 1] * (i as u64) % p;
            inv[i] = pow(i as u64, p - 2, p);
        }
        let mut coeff = [0; M + 1];
        for k in 0..=M {
            coeff[k] = pow(fac[2 * k], p - 2, p);
        }
        for k in 1..=M {
            let sub = (1..k).map(|j| logcosh[j] * coeff[k - j]).sum::<u64>() % p;
            logcosh[k] = (k as u64 * coeff[k] + p - sub) % p;
        }
        let mut w = [[0u64; N]; N];
        for a in 1..N {
            for b in 1..N {
                let mut v = a * a + b * b;
                let mut t = 1;
                for r in 2..=v {
                    while v % (r * r) == 0 {
                        v /= r * r;
                        t = t * (r as u64) % p;
                    }
                    while v % r == 0 {
                        if roots[r] == 0 {
                            let y = (1..p)
                                .find(|x| x * x % p == r as u64)
                                .unwrap_or_else(|| panic!("no root {r} mod {p}"));
                            roots[r] = if sign >> ((r - 1) % 64) & 1 == 0 {
                                y
                            } else {
                                p - y
                            };
                        }
                        t = t * roots[r] % p;
                        v /= r;
                    }
                }
                w[a][b] = t * inv[a + b] % p;
            }
        }
        Self {
            p,
            w,
            logcosh,
            inv,
            fac,
        }
    }
    fn possible(&self, n: usize, g: &Graph, test: u64) -> u64 {
        let p = self.p;
        let d = 1usize << (n - 1);
        let mut a = [[0; N]; N];
        let deg = g.map(|x| x.count_ones() as usize);
        for i in 0..n {
            for j in 0..n {
                if g[i] >> j & 1 != 0 {
                    a[i][j] = self.w[deg[i]][deg[j]];
                }
            }
        }
        let product = |x: &Matrix, y: &Matrix| -> Matrix {
            let mut z = [[0; N]; N];
            for i in 0..n {
                for k in 0..n {
                    for j in 0..n {
                        z[i][j] += x[i][k] * y[k][j];
                    }
                }
                for j in 0..n {
                    z[i][j] %= p;
                }
            }
            z
        };
        let b = product(&a, &a);
        let mut t = [0; M + 1];
        t[0] = n as u64;
        let mut cur = b;
        for j in 1..=n {
            if j > 1 {
                cur = product(&cur, &b);
            }
            t[j] = (0..n).map(|i| cur[i][i]).sum::<u64>() % p;
        }
        let mut q = [0; N + 1];
        q[0] = 1;
        for i in 1..=n {
            let z = (1..=i).map(|k| q[i - k] * t[k]).sum::<u64>() % p;
            q[i] = (p - z) * self.inv[i] % p;
        }
        for j in n + 1..=d {
            t[j] = (p - (1..=n).map(|i| q[i] * t[j - i]).sum::<u64>() % p) % p;
        }
        let mut c = [0; M + 1];
        let mut f = [0; M + 1];
        f[0] = 1;
        let mut s = [0; M + 1];
        let mut a = [0; M + 1];
        a[0] = 1;
        for j in 1..=d {
            c[j] = self.logcosh[j] * t[j] % p;
            f[j] = (1..=j).map(|i| c[i] * f[j - i]).sum::<u64>() % p * self.inv[j] % p;
            s[j] = (d as u64) * f[j] % p * self.fac[2 * j] % p;
            a[j] = (p - (1..=j).map(|i| s[i] * a[j - i]).sum::<u64>() % p) * self.inv[j] % p;
        }
        assert_eq!(a[d], 0);
        let mut keep = 0;
        for e in 1..=n as u64 * (n as u64) {
            if e >= 64 || e * e > ((n * n * (n - 1)) as u64) {
                break;
            }
            if (test >> e) & 1 == 0 {
                continue;
            }
            let z = a[..d].iter().fold(0, |v, &x| (v * e * e + x) % p);
            if z == 0 {
                keep |= 1 << e;
            }
        }
        keep
    }
}
fn main() {
    let tests = [(10308281, 0), (10407409, 490949), (10619729, 719271)]
        .map(|(p, s)| Obstruction::new(p, s));
    let mut graphs = BTreeSet::from([0u64]);
    for n in 2..=9 {
        graphs = augment(&graphs, n);
        let mut counts = [0u64; 3];
        let mut unresolved = 0;
        for &code in &graphs {
            let g = decode(n, code);
            let mut test = u64::MAX;
            if n == 8 && g[..n].iter().all(|x| x.count_ones() == 2) {
                // This is C8. Its exact energy is 4+2*sqrt(2).
                continue;
            }
            let twice_edges = g.iter().map(|x| x.count_ones() as u64).sum::<u64>();
            for e in 1..=40 {
                if e * e < twice_edges || e * e * ((n * n) as u64) < 2 * twice_edges * twice_edges {
                    test &= !(1 << e);
                }
            }
            for (k, measurement) in tests.iter().enumerate() {
                test = measurement.possible(n, &g, test);
                if test == 0 {
                    counts[k] += 1;
                    break;
                }
            }
            if test != 0 {
                unresolved += 1;
                println!("survivor order {n} code {code}, energy bits {test:#x}");
            }
        }
        println!(
            "n={n} representatives={} failures={counts:?} unresolved={unresolved}",
            graphs.len()
        );
    }
}
