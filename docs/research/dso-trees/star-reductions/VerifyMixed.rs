// Independent check of the reductions, using only the degrees of the constructed tree.
type Poly = Vec<usize>;

fn add(a: &[usize], b: &[usize], p: usize) -> Poly {
    let mut out = vec![0; a.len().max(b.len())];
    for (i, x) in a.iter().enumerate() {
        out[i] = *x;
    }
    for (i, y) in b.iter().enumerate() {
        out[i] = (out[i] + *y) % p;
    }
    while out.len() > 1 && out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn mul(a: &[usize], b: &[usize], p: usize) -> Poly {
    let mut out = vec![0; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] = (out[i + j] + x * y) % p;
        }
    }
    add(&out, &[], p)
}

fn power(f: &[usize], n: usize, p: usize) -> Poly {
    (0..n).fold(vec![1], |prod, _| mul(&prod, f, p))
}

fn rooted(adj: &[Vec<usize>], v: usize, parent: usize, scale: usize, p: usize)
    -> (Poly, Poly)
{
    let mut free = vec![1];
    let mut all = vec![1];
    for &child in &adj[v] {
        if child == parent {
            continue;
        }
        let (sub_free, sub_all) = rooted(adj, child, v, scale, p);
        let a = adj[v].len();
        let b = adj[child].len();
        let num = scale * scale * (a * a + b * b);
        let den = 2 * (a + b) * (a + b);
        assert_eq!(num % den, 0);
        let edge = vec![0, num / den % p];
        let matched = mul(&edge, &mul(&free, &sub_free, p), p);
        all = add(&mul(&all, &sub_all, p), &matched, p);
        free = mul(&free, &sub_all, p);
    }
    (free, all)
}

fn path(n: usize) -> Poly {
    let mut a = vec![1];
    let mut b = vec![1];
    for _ in 2..=n {
        let next = add(&b, &mul(&a, &[0, 1], 2), 2);
        a = b;
        b = next;
    }
    b
}

fn test(lengths: &[usize]) -> (bool, bool) {
    let d = lengths.len();
    let r = lengths.iter().filter(|&&x| x == 1).count();
    let j = lengths.iter().filter(|&&x| x == 2).count();
    let b = d - r;
    let mut adj = vec![vec![]];
    for &len in lengths {
        let mut v = 0;
        for _ in 0..len {
            let next = adj.len();
            adj.push(vec![v]);
            adj[v].push(next);
            v = next;
        }
    }
    let factor = if d % 3 == 0 { 3 } else { 1 };
    let scale = factor * (d + 1) * (d + 2);
    let f2 = rooted(&adj, 0, usize::MAX, scale, 2).1;
    let mut g2 = add(&[1, r % 2], &[], 2);
    if d % 4 == 1 {
        for &l in lengths {
            if l > 1 {
                g2 = mul(&g2, &path(l - 1), 2);
            }
        }
    }
    assert_eq!(f2, g2, "mod 2, {:?}", lengths);
    let square = !f2.iter().skip(1).step_by(2).any(|&x| x != 0);
    let expected_square = if d % 4 == 3 {
        r % 2 == 0
    } else {
        let n = lengths.iter().max().copied().unwrap().max(3);
        (3..=n).step_by(2).all(|l| {
            let count = lengths.iter().filter(|&&x| x == l).count();
            count % 2 == if l == 3 { r % 2 } else { 0 }
        })
    };
    assert_eq!(square, expected_square, "square criterion, {:?}", lengths);
    let f3 = rooted(&adj, 0, usize::MAX, 2 * scale, 3).1;
    let g3 = match d % 3 {
        0 => power(&[1, 1], b, 3),
        1 if (d + 2) % 9 == 0 => add(&[1, b % 3], &[], 3),
        1 => {
            let q = [1, (2 + 3 - r % 3) % 3, (7 - r % 3 - j % 3) % 3];
            if b == 0 {
                vec![1]
            } else {
                mul(&power(&[1, 1], b - 1, 3), &q, 3)
            }
        }
        2 if (d + 1) % 9 == 0 => add(&[1, r % 3], &[], 3),
        2 => mul(&[1, r % 3], &power(&[1, 1], b, 3), 3),
        _ => unreachable!(),
    };
    assert_eq!(f3, g3, "mod 3, {:?}", lengths);
    let mut q = f3;
    let mut ones = 0;
    while q.len() > 1 && q.iter().fold(0, |acc, x| (x + 3 - acc) % 3) == 0 {
        let mut h = vec![1];
        for k in 1..q.len() - 1 {
            h.push((q[k] + 3 - h[k - 1]) % 3);
        }
        assert_eq!(mul(&h, &[1, 1], 3), q);
        q = h;
        ones += 1;
    }
    let predicted = match d % 3 {
        0 => b,
        1 if (d + 2) % 9 == 0 => usize::from(b % 3 == 1),
        1 if b == 0 => 0,
        1 => b - 1 + usize::from(j % 3 == 0) * (1 + usize::from(r % 3 == 0)),
        2 if (d + 1) % 9 == 0 => usize::from(r % 3 == 1),
        2 => b + usize::from(r % 3 == 1),
        _ => unreachable!(),
    };
    assert_eq!(ones, predicted, "root multiplicity, {:?}", lengths);
    (!square, ones % 2 == 1)
}

fn main() {
    let mut count = 0;
    let mut two = 0;
    let mut three = 0;
    let mut combined = 0;
    for d in (3..=37).step_by(2) {
        for r in 1..=d {
            for j in 0..=d-r {
                for shift in 0..6 {
                    let mut lengths = vec![1; r];
                    lengths.extend(vec![2; j]);
                    lengths.extend((0..d-r-j).map(|i| 3 + (i + shift) % 6));
                    let (h2, h3) = test(&lengths);
                    count += 1;
                    two += usize::from(h2);
                    three += usize::from(h3);
                    combined += usize::from(h2 || h3);
                }
            }
        }
    }
    println!("cases={count}, mod2={two}, mod3={three}, union={combined}");
}
