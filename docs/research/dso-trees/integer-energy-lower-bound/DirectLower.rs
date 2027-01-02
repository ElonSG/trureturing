use std::collections::{BTreeSet, HashSet};
const N: usize = 9;
const PRIMES: [u64; 2] = [10116889, 10308281];
type Graph = [usize; N];

fn code(g: &Graph, order: &[usize]) -> u64 {
    let mut result = 0;
    for (i, &v) in order.iter().enumerate() {
        for &u in &order[..i] {
            result = 2 * result + (g[v] >> u & 1) as u64;
        }
    }
    result
}

// Canonical labels under refinement by exact neighbor counts, then permutations
// inside final color classes. Every adjacent transposition of twin vertices
// fixes the graph and can be skipped safely.
fn canonical(g: &Graph, n: usize) -> u64 {
    let mut colors = [0; N];
    let mut values = vec![vec![0; N]; n];
    loop {
        for i in 0..n {
            values[i].fill(0);
            values[i][0] = colors[i];
            for j in 0..n {
                if g[i] >> j & 1 == 1 {
                    values[i][1 + colors[j]] += 1;
                }
            }
        }
        let distinct: BTreeSet<_> = values.iter().cloned().collect();
        let new: [usize; N] = std::array::from_fn(|i| {
            if i < n {
                distinct.iter().position(|k| *k == values[i]).unwrap()
            } else {
                0
            }
        });
        if new == colors {
            break;
        }
        colors = new;
        if distinct.len() == n {
            break;
        }
    }
    fn visit(g: &Graph, groups: &mut [Vec<usize>], order: &mut Vec<usize>, best: &mut u64) {
        if groups.is_empty() {
            *best = (*best).min(code(g, order));
            return;
        }
        if groups[0].is_empty() {
            visit(g, &mut groups[1..], order, best);
            return;
        }
        let mut seen: Vec<usize> = vec![];
        for j in 0..groups[0].len() {
            let v = groups[0][j];
            if seen
                .iter()
                .any(|&u| (g[u] ^ g[v]) & !(1 << u | 1 << v) == 0)
            {
                continue;
            }
            seen.push(v);
            let item = groups[0].remove(j);
            order.push(item);
            visit(g, groups, order, best);
            order.pop();
            groups[0].insert(j, item);
        }
    }
    let mut groups = vec![vec![]; n];
    for (i, &c) in colors.iter().take(n).enumerate() {
        groups[c].push(i);
    }
    let mut val = u64::MAX;
    visit(g, &mut groups, &mut vec![], &mut val);
    val
}
fn decode(n: usize, mut c: u64) -> Graph {
    let mut g = [0; N];
    for i in (0..n).rev() {
        for j in (0..i).rev() {
            if c & 1 != 0 {
                g[i] |= 1 << j;
                g[j] |= 1 << i;
            }
            c >>= 1;
        }
    }
    g
}
fn extend(n: usize, parents: &HashSet<u64>) -> HashSet<u64> {
    let mut next = HashSet::new();
    for &c in parents {
        let mut g = decode(n - 1, c);
        for mask in 1..1 << (n - 1) {
            g[n - 1] = mask;
            for i in 0..n - 1 {
                g[i] = (g[i] & !(1 << (n - 1))) | ((mask >> i & 1) << (n - 1));
            }
            next.insert(canonical(&g, n));
        }
    }
    next
}
fn pow(mut x: u64, mut k: u64, prime: u64) -> u64 {
    let mut r = 1;
    while k != 0 {
        if k & 1 != 0 {
            r = r * x % prime;
        }
        x = x * x % prime;
        k >>= 1;
    }
    r
}
fn check(g: &Graph, n: usize, w: &[[u64; N]; N], prime: u64) -> u64 {
    // Multiplication by sum of eigenvalues on the square-free sign tensor:
    // use characteristic-polynomial resultants by Newton identities on the signed sums.
    // Independent numerical-free count via exact modular companion method.
    let deg = g.map(|i| i.count_ones() as usize);
    if deg[..n].iter().all(|d| *d == deg[0]) {
        return 0;
    }
    let m = deg.iter().sum::<usize>() as u64;
    let mut tests = 0;
    for k in 1..=n * (n - 1) {
        let v = k as u64;
        if v * v >= m && v * v * (n * n) as u64 >= 2 * m * m && v * v <= m * n as u64 {
            tests |= 1u64 << k;
        }
        if k == 63 {
            break;
        }
    }
    if tests == 0 {
        return 0;
    }
    let mut a = [[0u64; N]; N];
    let mut b = [[0u64; N]; N];
    for i in 0..n {
        for j in 0..n {
            if g[i] >> j & 1 == 1 {
                a[i][j] = w[deg[i]][deg[j]];
            }
        }
        b[i][i] = 1;
    }
    let mut polynomial = vec![1];
    let mut tr = vec![0u64; 1];
    for i in 1..=n {
        let mut z = [[0u64; N]; N];
        for j in 0..n {
            for k in 0..n {
                for h in 0..n {
                    z[j][k] = (z[j][k] + b[j][h] * a[h][k]) % prime;
                }
            }
        }
        b = z;
        tr.push((0..n).map(|k| b[k][k]).sum::<u64>() % prime);
        let q = (1..=i)
            .map(|k| polynomial[i - k] * tr[k] % prime)
            .sum::<u64>()
            % prime;
        polynomial.push((prime - q) * pow(i as u64, prime - 2, prime) % prime);
    }
    let d = 1usize << (n - 1);
    for i in n + 1..=2 * d {
        let r = (1..=n)
            .map(|j| polynomial[j] * tr[i - j] % prime)
            .sum::<u64>()
            % prime;
        tr.push((prime - r) % prime);
    }
    let mut inverse = vec![0; 2 * d + 1];
    for i in 1..=2 * d {
        inverse[i] = pow(i as u64, prime - 2, prime);
    }
    let mut fac = vec![1u64; 2 * d + 1];
    for i in 1..=2 * d {
        fac[i] = fac[i - 1] * i as u64 % prime;
    }
    // log cosh(z)'=tanh(z); derivative of tanh(z) is 1-tanh(z)^2.
    // If tanh(z)=sum a_i z^(2i-1), then a_1=1 and
    // a_i = -(sum_{j+k=i} a_j a_k)/(2i-1).
    let mut a = vec![0; d + 1];
    a[1] = 1;
    let mut b = vec![0; d + 1];
    b[0] = 1;
    for i in 1..=d {
        if i > 1 {
            a[i] = (prime - (1..i).map(|j| a[j] * a[i - j] % prime).sum::<u64>() % prime)
                * inverse[2 * i - 1]
                % prime;
        }
        b[i] = (1..=i)
            .map(|j| b[i - j] * a[j] % prime * tr[2 * j] % prime)
            .sum::<u64>()
            % prime
            * inverse[2 * i]
            % prime;
    }
    let q: Vec<u64> = (0..=d)
        .map(|j| b[j] * fac[2 * j] % prime * d as u64 % prime)
        .collect();
    let mut f = vec![1u64];
    for i in 1..=d {
        f.push(
            (prime - (1..=i).map(|j| f[i - j] * q[j] % prime).sum::<u64>() % prime) * inverse[i]
                % prime,
        );
    }
    assert_eq!(f[d], 0);
    let mut left = 0;
    for e in 1..64u64 {
        if tests >> e & 1 != 0 && f[..d].iter().fold(0, |r, &x| (r * e * e + x) % prime) == 0 {
            left |= 1 << e;
        }
    }
    left
}
fn weights(prime: u64) -> [[u64; N]; N] {
    assert!(prime > 512 && (2..).take_while(|p| p * p <= prime).all(|p| prime % p != 0));
    let mut root = [0u64; 2 * N * N + 1];
    let mut w = [[0; N]; N];
    for r in 1..prime {
        let q = r * r % prime;
        if (q as usize) < root.len() && root[q as usize] == 0 {
            root[q as usize] = r;
        }
    }
    // Choose prime square roots consistently.
    for i in 1..N {
        for j in 1..N {
            let mut q = i * i + j * j;
            let mut s = 1;
            for k in 2..=q {
                while q % (k * k) == 0 {
                    q /= k * k;
                    s = s * k as u64 % prime;
                }
            }
            for k in 2..=q {
                if q % k == 0 {
                    assert!(root[k] != 0);
                    s = s * root[k] % prime;
                    q /= k;
                }
            }
            assert_eq!(q, 1);
            w[i][j] = s * pow((i + j) as u64, prime - 2, prime) % prime;
        }
    }
    w
}
fn main() {
    let weights = PRIMES.map(weights);
    let mut parents = HashSet::from([0u64]);
    for n in 2..=9 {
        parents = extend(n, &parents);
        let mut survivors = vec![];
        for &c in &parents {
            let g = decode(n, c);
            let e = PRIMES
                .iter()
                .zip(&weights)
                .map(|(p, w)| check(&g, n, w, *p))
                .reduce(|a, b| a & b)
                .unwrap();
            if e != 0 {
                survivors.push((c, e));
            }
        }
        survivors.sort();
        println!("n={n} count={} survivors={survivors:?}", parents.len());
    }
}
