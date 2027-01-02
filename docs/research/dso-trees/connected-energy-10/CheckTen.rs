use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Root(i128, i128); // x + y sqrt(17)
impl std::ops::Add for Root {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        Self(self.0 + b.0, self.1 + b.1)
    }
}
impl std::ops::Mul for Root {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        Self(
            self.0 * b.0 + 17 * self.1 * b.1,
            self.0 * b.1 + self.1 * b.0,
        )
    }
}

fn characteristic(gram: &[[Root; 5]; 5]) -> [Root; 6] {
    // Sum over permutations of det(xI - gram), processing one row per set bit.
    let mut dp = [[Root::default(); 6]; 32];
    dp[0][0] = Root(1, 0);
    for mask in 0..31_usize {
        let row = mask.count_ones() as usize;
        for col in 0..5 {
            let bit = 1 << col;
            if mask & bit != 0 {
                continue;
            }
            let sign = if (mask >> (col + 1)).count_ones() % 2 == 0 {
                1
            } else {
                -1
            };
            for j in 0..=row {
                let term = dp[mask][j] * Root(sign, 0);
                let next = &mut dp[mask | bit];
                next[j] = next[j] + term * Root(-1, 0) * gram[row][col];
                if row == col {
                    next[j + 1] = next[j + 1] + term;
                }
            }
        }
    }
    dp[31]
}

fn main() {
    let mut graph = [[false; 10]; 10];
    for i in 0..10 {
        for j in 0..10 {
            graph[i][j] = match (i, j) {
                (0..=7, 0..=7) => (i + 1) % 8 == j || (j + 1) % 8 == i,
                (8, 9) | (9, 8) => true,
                (8, v) | (v, 8) => v % 2 == 1,
                (9, v) | (v, 9) => v % 2 == 0,
                _ => false,
            };
        }
    }
    let degrees = graph.map(|row| row.iter().filter(|&&bit| bit).count());
    assert_eq!(degrees, [3, 3, 3, 3, 3, 3, 3, 3, 5, 5]);
    let mut seen = [false; 10];
    let mut queue = VecDeque::from([0_usize]);
    while let Some(i) = queue.pop_front() {
        if seen[i] {
            continue;
        }
        seen[i] = true;
        for j in 0..10 {
            assert_eq!(graph[i][j], graph[j][i]);
            if graph[i][j] {
                assert_ne!(i, j);
                queue.push_back(j);
            }
        }
    }
    assert!(seen.iter().all(|x| *x));
    let left = [0, 2, 4, 6, 8];
    let right = [1, 3, 5, 7, 9];
    let mut block = [[Root::default(); 5]; 5];
    for (row, &u) in left.iter().enumerate() {
        for (col, &v) in right.iter().enumerate() {
            assert!(!graph[u][left[col]] && !graph[v][right[row]]);
            if graph[u][v] {
                let a = degrees[u];
                let b = degrees[v];
                let numerator = 32 * (a * a + b * b);
                let denominator = (a + b) * (a + b);
                assert_eq!(numerator % denominator, 0);
                block[row][col] = match numerator / denominator {
                    16 => Root(4, 0),
                    17 => Root(0, 1),
                    _ => unreachable!(),
                };
            }
        }
    }
    let mut gram = [[Root::default(); 5]; 5];
    for i in 0..5 {
        for j in 0..5 {
            for k in 0..5 {
                gram[i][j] = gram[i][j] + block[i][k] * block[j][k];
            }
        }
    }
    let p = characteristic(&gram);
    assert!(p.iter().all(|x| x.1 == 0));
    let p = p.map(|x| x.0);
    let mut factor = [0_i128; 6];
    for (j, u) in [1024, -64, 1].iter().enumerate() {
        for (k, v) in [1296, -216, 1].iter().enumerate() {
            factor[j + k + 1] += u * v;
        }
    }
    assert_eq!(p, factor);
    assert_eq!(2 * 2 * 32, 8 * 8 * 2);
    assert_eq!(36 * 36, 1296);
    assert_eq!(216 + 2 * 36, 12 * 12 * 2);
    assert_eq!(2 * (8 + 12), 4 * 10);
    println!(
        "edges={} connected={} degrees={degrees:?}",
        degrees.iter().sum::<usize>() / 2,
        seen.iter().all(|v| *v)
    );
    println!("char(tI-32*BB^T), ascending coefficients: {p:?}");
    println!("factorization t*(t-32)^2*(t^2-216t+1296), energy=10");
}
