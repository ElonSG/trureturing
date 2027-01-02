// Exact weighted matching sums on independently constructed spiders.
type Poly = Vec<u128>;

fn multiply(a: &[u128], b: &[u128]) -> Poly {
    let mut c = vec![0; a.len()+b.len()-1];
    for (i,x) in a.iter().enumerate() {
        for (j,y) in b.iter().enumerate() {
            c[i+j] += x*y;
        }
    }
    c
}

fn rooted(adj: &[Vec<usize>], v: usize, parent: usize, scale: u128)
    -> (Poly, Poly)
{
    let mut free = vec![1];
    let mut all = vec![1];
    for &w in &adj[v] {
        if w == parent { continue; }
        let (child_free, child_all) = rooted(adj, w, v, scale);
        let a = adj[v].len() as u128;
        let b = adj[w].len() as u128;
        let numerator = scale*scale*(a*a+b*b);
        let denominator = 2*(a+b)*(a+b);
        assert_eq!(numerator % denominator, 0);
        let u = numerator / denominator;
        let matched = multiply(&free, &child_free);
        all = multiply(&all, &child_all);
        all.resize(all.len().max(matched.len()+1), 0);
        for (i,x) in matched.iter().enumerate() {
            all[i+1] += u*x;
        }
        free = multiply(&free, &child_all);
    }
    (free, all)
}

fn graph(d: usize, n: usize) -> Vec<Vec<usize>> {
    let mut adj = vec![vec![]];
    for len in std::iter::once(n).chain(std::iter::repeat(1).take(d-1)) {
        let mut v = 0;
        for _ in 0..len {
            let u = adj.len();
            adj.push(vec![v]);
            adj[v].push(u);
            v = u;
        }
    }
    adj
}

fn main() {
    let mut count = 0;
    let mut second = 0;
    let mut small = 0;
    for d in 3usize..=30 {
        for n in 2usize..=9 {
            let adj = graph(d,n);
            let x = d as u128;
            let a = (x+1).pow(2);
            let b = (x+2).pow(2);
            let scale = 6*(x+1)*(x+2);
            let m = rooted(&adj,0,usize::MAX,scale).1;
            let r = 18*(x-1)*(x*x+1)*b;
            let c = 18*(x*x+4)*a;
            let i = 9*a*b;
            let l = 10*a*b;
            let u = n/2;
            let top = if n%2==0 {
                r*l*i.pow((u-1) as u32)
            } else {
                (r*(i+(u as u128)*l)+c*l)*i.pow((u-1) as u32)
            };
            assert_eq!(m.len(),u+2);
            assert_eq!(m[u+1],top);
            assert_eq!(m[1], r+c+l+(n as u128-2)*i);
            count+=1;
            if d%4==1 || d%8==2 {
                let odd_scale=if d%4==1 {scale/2} else {scale/4};
                let q = rooted(&adj,0,usize::MAX,odd_scale).1;
                if (d%4==1 && n%2==0 && n>=6) || (d%8==2 && n%2==1 && n>=5) {
                    let k = if d%4==1 {(n-2)/2} else {(n-1)/2};
                    let c1 = (k-1) as u128;
                    let c2 = if k>=4 {((k-3)*(k-2)/2) as u128} else {0};
                    assert_eq!((q[2]+4-(c1*c1+2*c2)%4)%4,2);
                    second+=1;
                }
                if d%8==2 && n==3 {
                    assert_eq!(q[2]%64,match d%32 {2|18=>24,10=>16,26=>48,_=>unreachable!()});
                    small+=1;
                }
                if d%8==1 && n==2 {
                    assert_eq!(q[1]%8,4);
                    assert_eq!(q[2]%16,0);
                    small+=1;
                }
                if d%8==1 && n==4 && d%16==1 {
                    assert_eq!(q[2]%16,8);
                    small+=1;
                }
            }
        }
    }
    println!("graphs={count}, second coefficient={second}, short arms={small}");
}
