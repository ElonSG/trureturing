fn weights(a: usize, b: usize, d: usize) -> i128 {
    let numerator = d*d*(a*a+b*b);
    let denominator = 2*(a+b)*(a+b);
    assert_eq!(numerator % denominator, 0);
    (numerator / denominator) as i128
}

fn join(a: &[i128], b: &[i128]) -> Vec<i128> {
    let mut r = vec![0; a.len()+b.len()-1];
    for (i,&x) in a.iter().enumerate() {
        for (j,&y) in b.iter().enumerate() { r[i+j] += x*y; }
    }
    r
}

fn either(mut a: Vec<i128>, b: &[i128], w: i128) -> Vec<i128> {
    a.resize(a.len().max(b.len()+1), 0);
    for (i,&x) in b.iter().enumerate() { a[i+1] += w*x; }
    a
}

fn compute(lengths: [usize;4], d: usize) -> Vec<i128> {
    let mut edges = Vec::new();
    let mut degree = vec![0; 1+lengths.iter().sum::<usize>()];
    for n in lengths {
        let mut source = 0;
        for _ in 0..n {
            let vertex = edges.len()+1;
            edges.push((source, vertex));
            degree[source] += 1;
            degree[vertex] += 1;
            source = vertex;
        }
    }
    let mut full = vec![vec![1]; degree.len()];
    let mut free = full.clone();
    for (a,b) in edges.into_iter().rev() {
        let w = weights(degree[a], degree[b], d);
        let without = join(&full[a], &full[b]);
        let with = join(&free[a], &free[b]);
        full[a] = either(without, &with, w);
        free[a] = join(&free[a], &full[b]);
    }
    let mut result = full.remove(0);
    while result.last() == Some(&0) { result.pop(); }
    result
}

fn main() {
    let mut cases = [0; 3];
    for a in 1..=7 {
        for b in a..=7 {
            for c in b..=7 {
                for d in c..=7 {
                    let lengths = [a,b,c,d];
                    let l = lengths.iter().filter(|&&n| n==1).count();
                    let j = lengths.iter().filter(|&&n| n==2).count() as i128;
                    let r = lengths.iter().map(|n| n/2).sum::<usize>();
                    let odd = lengths.iter().filter(|&&n| n>=3 && n%2==1).copied().collect::<Vec<_>>();
                    let s = odd.len();
                    let p = compute(lengths, if l==0 {6} else {30});
                    let m = p.len()-1;
                    if l==0 {
                        let expected = join(&[1,3,3,1], &[1,5,4-j]);
                        for i in 0..=m.max(5) {
                            let x = p.get(i).copied().unwrap_or(0);
                            let y = expected.get(i).copied().unwrap_or(0);
                            assert_eq!((x-y)%3, 0);
                        }
                        cases[0] += 1;
                    } else {
                        assert_eq!(m, r+1);
                        assert_eq!(p[1]%2, (s%2) as i128);
                        let e = 4-l-s;
                        let v = odd.iter().map(|n| 9+10*(n/2) as i128).collect::<Vec<_>>();
                        let prod = v.iter().product::<i128>();
                        let sum = v.iter().map(|t| prod/t).sum::<i128>();
                        let expected = 250_i128.pow(e as u32)*225_i128.pow((r-e-s) as u32)
                            *25_i128.pow(s as u32)*(306*l as i128*prod+2500*sum);
                        assert_eq!(p[m], expected);
                        cases[1+s%2] += 1;
                    }
                }
            }
        }
    }
    println!("No direct leaves, direct leaves with even s, direct leaves with odd s: {cases:?}");
}
