fn multiply(a: &[usize], b: &[usize], p: usize) -> Vec<usize> {
    let mut out = vec![0; a.len()+b.len()-1];
    for (i,&x) in a.iter().enumerate() {
        for (j,&y) in b.iter().enumerate() {
            out[i+j] = (out[i+j] + x*y)%p;
        }
    }
    out
}

fn matching(lengths: &[usize], scale: usize, p: usize) -> Vec<usize> {
    let mut parent = vec![0];
    let mut degree = vec![0];
    for &n in lengths {
        let mut v = 0;
        for _ in 0..n {
            parent.push(v);
            degree[v] += 1;
            degree.push(1);
            v = parent.len()-1;
        }
    }
    let mut full = vec![vec![1]; parent.len()];
    let mut free = full.clone();
    for v in (1..parent.len()).rev() {
        let u = parent[v];
        let (a,b) = (degree[u], degree[v]);
        let x = scale*scale*(a*a+b*b);
        let y = 2*(a+b)*(a+b);
        assert_eq!(x%y,0);
        let w = (x/y)%p;
        let mut total = multiply(&full[u], &full[v], p);
        let paired = multiply(&free[u], &free[v], p);
        total.resize(total.len().max(paired.len()+1),0);
        for (i,z) in paired.into_iter().enumerate() {
            total[i+1] = (total[i+1] + w*z)%p;
        }
        full[u] = total;
        free[u] = multiply(&free[u], &full[v], p);
    }
    full.remove(0)
}

fn power(n: usize, p: usize) -> Vec<usize> {
    let mut result = vec![1];
    for _ in 0..n { result = multiply(&result,&[1,1],p); }
    result
}

fn check(mut a: Vec<usize>, mut b: Vec<usize>) {
    let n = a.len().max(b.len());
    a.resize(n,0);
    b.resize(n,0);
    assert_eq!(a,b);
}

fn main() {
    let mut counts = [0; 4];
    for d in 3..=38 {
        for j in 0..=d {
            let lengths = (0..d).map(|i| if i<j {2} else {3+(i%4)}).collect::<Vec<_>>();
            if (d+2)%9 == 0 {
                check(matching(&lengths,2*(d+2),3),vec![1,1]);
                counts[0] += 1;
            } else if (d+2)%3 == 0 {
                let expected = multiply(&power(d-1,3), &[1,(d+1)%3,(d-j)%3],3);
                check(matching(&lengths,2*(d+2),3), expected);
                counts[1] += 1;
            } else {
                check(matching(&lengths,6*(d+2),3),power(d,3));
                counts[2] += 1;
            }
            for p in [7,11,19,23,31] {
                if (d+2)%p != 0 { continue; }
                check(matching(&lengths,6*(d+2),p),vec![1,(p-288%p)%p]);
                assert!((0..p).all(|x| x*x%p != (p-576%p)%p));
                counts[3] += 1;
            }
        }
    }
    println!("star, both, leaves, prime star = {counts:?}");
}
