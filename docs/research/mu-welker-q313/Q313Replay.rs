use std::collections::BTreeSet;
use std::time::Instant;

type Word = Vec<u8>;
type Valley = (usize, usize);

fn words(n: usize) -> Vec<Word> {
    fn visit(up: usize, down: usize, n: usize, path: &mut Word, result: &mut Vec<Word>) {
        if down == n {
            result.push(path.clone());
            return;
        }
        if up < n {
            path.push(b'U');
            visit(up + 1, down, n, path, result);
            path.pop();
        }
        if down < up {
            path.push(b'D');
            visit(up, down + 1, n, path, result);
            path.pop();
        }
    }
    let mut result = Vec::new();
    visit(0, 0, n, &mut Vec::new(), &mut result);
    result
}

fn valley_positions(w: &[u8]) -> Vec<Valley> {
    let mut height = 0;
    let mut result = Vec::new();
    for (i, &step) in w.iter().enumerate() {
        if step == b'U' {
            height += 1;
        } else {
            height -= 1;
            if w.get(i + 1) == Some(&b'U') {
                result.push((i + 1, height));
            }
        }
    }
    result
}

fn valley_runs(w: &[u8]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let ends = (1..w.len())
        .filter(|&i| w[i - 1] == b'D' && w[i] == b'U')
        .chain(std::iter::once(w.len()));
    let mut start = 0;
    ends.map(move |end| {
        let rises = w[start..end].iter().filter(|&&step| step == b'U').count();
        let falls = end - start - rises;
        start = end;
        (rises, falls)
    })
}

fn complete(w: &[u8]) -> Word {
    let mut result = Vec::new();
    for (u, d) in valley_runs(w) {
        let extra = u.min(d) - 1;
        for _ in 0..extra {
            result.extend(b"UD");
        }
        result.extend(std::iter::repeat_n(b'U', u - extra));
        result.extend(std::iter::repeat_n(b'D', d - extra));
    }
    result
}

fn collapse(f: &[u8], valleys: &[Valley], subset: usize) -> Word {
    let kept = valleys
        .iter()
        .enumerate()
        .filter_map(|(p, &(x, _))| (subset & 1 << p != 0).then_some(x));
    let mut start = 0;
    let mut result = Vec::new();
    for end in kept.chain(std::iter::once(f.len())) {
        let u = f[start..end].iter().filter(|&&step| step == b'U').count();
        result.extend(std::iter::repeat_n(b'U', u));
        result.extend(std::iter::repeat_n(b'D', end - start - u));
        start = end;
    }
    result
}

fn choose(n: usize, k: usize) -> i64 {
    (0..k).fold(1, |value, r| value * (n - r) as i64 / (r + 1) as i64)
}

fn sign(value: usize) -> i64 {
    (-1_i64).pow(value as u32)
}

fn verify(n: usize) {
    let paths: BTreeSet<_> = words(n).into_iter().collect();
    let mut a = vec![vec![0_i64; n]; n];
    let mut b = a.clone();
    let mut completion_pairs = BTreeSet::new();
    for w in &paths {
        let i = valley_runs(w).map(|(u, d)| u.min(d)).sum::<usize>() - 1;
        let valleys = valley_positions(w);
        a[i][valleys.len()] += 1;
        let f = complete(w);
        assert!(paths.contains(&f));
        assert!(!f.windows(4).any(|block| block == b"UUDD"));
        assert_eq!(valley_positions(&f).len(), i);
        assert!(completion_pairs.insert((f, valleys)));
    }
    let mut inverse_pairs = 0;
    let mut paired = 0;
    let mut survivors = 0;
    for f in paths
        .iter()
        .filter(|w| !w.windows(4).any(|block| block == b"UUDD"))
    {
        let valleys = valley_positions(f);
        let i = valleys.len();
        let mut previous = (0, 0);
        let mut mandatory = 0_usize;
        for (p, &valley) in valleys.iter().enumerate() {
            if valley != (previous.0 + 2, previous.1) {
                mandatory |= 1 << p;
            }
            previous = valley;
        }
        b[i][mandatory.count_ones() as usize] += 1;
        for s in 0_usize..1 << i {
            if s & mandatory != mandatory {
                continue;
            }
            let keep: Vec<_> = valleys
                .iter()
                .enumerate()
                .filter_map(|(p, &valley)| (s & 1 << p != 0).then_some(valley))
                .collect();
            let w = collapse(f, &valleys, s);
            assert!(paths.contains(&w));
            assert_eq!(valley_positions(&w), keep);
            assert_eq!(&complete(&w), f);
            assert!(completion_pairs.remove(&(f.clone(), keep)));
            inverse_pairs += 1;
            for t in 0_usize..1 << i {
                if s & t != s {
                    continue;
                }
                let optional = t & !mandatory;
                let term_sign = sign((t ^ s).count_ones() as usize);
                if optional == 0 {
                    assert_eq!(s, t);
                    assert_eq!(term_sign, 1);
                    survivors += 1;
                } else {
                    let bit = 1 << optional.trailing_zeros();
                    let other = s ^ bit;
                    assert_eq!(other & mandatory, mandatory);
                    assert_eq!(other & t, other);
                    assert_eq!(other ^ bit, s);
                    assert_eq!(sign((t ^ other).count_ones() as usize), -term_sign);
                    paired += 1;
                }
            }
        }
    }
    assert!(completion_pairs.is_empty());
    assert_eq!(inverse_pairs, paths.len());
    assert_eq!(survivors as i64, b.iter().flatten().sum());
    for i in 0..n {
        for j in 0..=i {
            let signed: i64 = (0..=j)
                .map(|k| sign(j - k) * choose(i - k, j - k) * a[i][k])
                .sum();
            let positive: i64 = (0..=j).map(|k| choose(i - k, i - j) * b[i][k]).sum();
            assert_eq!(signed, b[i][j]);
            assert_eq!(positive, a[i][j]);
        }
    }
    println!("n={n} paths={} inverse_pairs={inverse_pairs} paired_triples={paired} survivors={survivors}", paths.len());
    if n == 4 {
        println!("n=4 i=2 A={:?} B={:?}", &a[2][..=2], &b[2][..=2]);
        println!("n=4 i=3 A={:?} B={:?}", &a[3][..=3], &b[3][..=3]);
    }
}

fn main() {
    let start = Instant::now();
    for n in 1..=8 {
        verify(n);
    }
    println!(
        "Stopped after the declared bound n=8. Elapsed: {:?}",
        start.elapsed()
    );
}
