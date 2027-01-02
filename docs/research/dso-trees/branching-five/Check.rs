type U = u128;

fn add(a: U, b: U, modulus: U) -> U {
    if a >= modulus - b { a - (modulus - b) } else { a + b }
}

fn mul(mut a: U, mut b: U, modulus: U) -> U {
    let mut result = 0;
    while b > 0 {
        if b % 2 == 1 {
            result = add(result, a, modulus);
        }
        a = add(a, a, modulus);
        b /= 2;
    }
    result
}

fn characteristic(parent: &[usize], x: U, modulus: U) -> U {
    let mut children = vec![Vec::new(); parent.len()];
    let mut degrees = vec![0; parent.len()];
    for (v, &p) in parent.iter().enumerate().skip(1) {
        children[p].push(v);
        degrees[v] += 1;
        degrees[p] += 1;
    }
    let mut full = vec![0; parent.len()];
    let mut deleted = vec![0; parent.len()];
    for v in (0..parent.len()).rev() {
        let mut free = 1;
        let mut matched = 0;
        for &child in &children[v] {
            let a = degrees[child];
            let b = degrees[v];
            let numerator = 450 * (a * a + b * b);
            let denominator = (a + b) * (a + b);
            assert_eq!(numerator % denominator, 0);
            let weight = numerator / denominator;
            let term = mul(mul(free, weight, modulus), deleted[child], modulus);
            matched = add(mul(matched, full[child], modulus), term, modulus);
            free = mul(free, full[child], modulus);
        }
        deleted[v] = free;
        full[v] = add(mul(x, free, modulus), (modulus - matched) % modulus, modulus);
    }
    full[0]
}

fn check(core: &[usize], seed: usize) -> Option<(usize, usize, usize)> {
    let n = core.len();
    let mut parent = core.to_vec();
    let mut arms = vec![Vec::new(); n];
    let mut degree = vec![0; n];
    for (v, &p) in core.iter().enumerate().skip(1) {
        degree[p] += 1;
        degree[v] += 1;
    }
    let mut counter = seed;
    for x in 0..n {
        for _ in degree[x]..3 {
            counter = (counter * 29 + 13) % 997;
            let length = 2 + counter % 5;
            arms[x].push(length);
            let mut last = x;
            for _ in 0..length {
                let next = parent.len();
                parent.push(last);
                last = next;
            }
        }
    }
    let mut mixed = vec![false; n];
    let mut unit = 1;
    let mut q = 0;
    let mut k = 0;
    for x in 0..n {
        if arms[x].is_empty() { continue; }
        k += 1;
        let mut sum = 0;
        for &length in &arms[x] {
            q += length - 1;
            for j in 2..=length {
                unit = unit * if j % 2 == 0 { 3 } else { 2 } % 5;
            }
            sum += if length % 2 == 0 { 2 } else { 3 };
        }
        if sum % 5 == 0 {
            mixed[x] = true;
        } else {
            unit = unit * sum % 5;
        }
    }
    let mixed_count = mixed.iter().filter(|&&x| x).count();
    let mut matches = Vec::new();
    let mut maximum = 0;
    for mask in 0..(1 << (n - 1)) {
        let mut cover = vec![false; n];
        let mut inner = 0;
        let mut valid = true;
        for v in 1..n {
            if mask & (1 << (v - 1)) == 0 { continue; }
            let p = core[v];
            if cover[p] || cover[v] {
                valid = false;
                break;
            }
            if degree[p] == 3 && degree[v] == 3 {
                inner += 1;
            } else if !(degree[p] == 3 && mixed[v] || degree[v] == 3 && mixed[p]) {
                valid = false;
                break;
            }
            cover[v] = true;
            cover[p] = true;
        }
        if valid {
            maximum = maximum.max(inner);
            matches.push((inner, cover));
        }
    }
    let exponent = 2 * parent.len() + mixed_count - q - 3 * k - 2 * maximum;
    if exponent > 54 { return None; }
    let divisor = 5_u128.pow(exponent as u32);
    let modulus = 5 * divisor;
    let mut zero = 0;
    for z in 0..5 {
        let mut w = 0;
        for (inner, cover) in &matches {
            if *inner != maximum { continue; }
            let mut term = 1;
            for i in 0..n {
                if mixed[i] && !cover[i] {
                    term = term * (arms[i][0] + arms[i][1] + 1 + 5 - z) % 5;
                }
            }
            w = (w + term) % 5;
        }
        if w == 0 { zero += 1; }
        let x = 25 * (1 + 5 * z);
        let actual = characteristic(&parent, x as U, modulus);
        assert_eq!(actual, (unit * w % 5) as U * divisor,
                   "core={core:?} arms={arms:?} z={z}");
    }
    Some((mixed_count, maximum, zero))
}

fn main() {
    let cases: &[&[usize]] = &[
        &[0,0], &[0,0,1,2], &[0,0,0,0], &[0,0,0,0,1,1],
        &[0,0,0,0,1,1,2,2], &[0,0,0,0,1,1,2,3],
        &[0,0,0,0,1,1,2,2,3,3], &[0,0,0,0,1,2,3,4],
    ];
    let mut checked = 0;
    let mut mixed = 0;
    let mut internal = 0;
    let mut zeros = 0;
    let mut skipped = 0;
    for core in cases {
        for seed in 0..90 {
            match check(core, seed) {
                Some((count, matching, zero)) => {
                    checked += 1;
                    mixed += usize::from(count > 0);
                    internal += usize::from(matching > 0);
                    zeros += zero;
                }
                None => skipped += 1,
            }
        }
    }
    println!("trees={checked} mixed={mixed} internal={internal} zero_residues={zeros} skipped={skipped}");
}
