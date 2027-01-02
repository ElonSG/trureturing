type Value = i128;

#[derive(Default)]
struct Tree {
    neighbours: Vec<Vec<usize>>,
}

impl Tree {
    fn vertex(&mut self) -> usize {
        self.neighbours.push(Vec::new());
        self.neighbours.len() - 1
    }

    fn edge(&mut self, a: usize, b: usize) {
        self.neighbours[a].push(b);
        self.neighbours[b].push(a);
    }

    fn arm(&mut self, hub: usize, length: usize) {
        let mut previous = hub;
        for _ in 0..length {
            let next = self.vertex();
            self.edge(previous, next);
            previous = next;
        }
    }

    fn weight(&self, a: usize, b: usize, scale: Value) -> Value {
        let da = self.neighbours[a].len() as Value;
        let db = self.neighbours[b].len() as Value;
        let denom = (da + db).pow(2);
        let numer = 18 * (da.pow(2) + db.pow(2));
        let common = gcd(numer, denom);
        mul(numer / common, inverse(denom / common, scale), scale)
    }

    fn matching(&self, root: usize, parent: usize, y_inv: Value, modulus: Value) -> (Value, Value) {
        let mut available = 1;
        let mut total = 1;
        for &child in &self.neighbours[root] {
            if child == parent {
                continue;
            }
            let (sub, free) = self.matching(child, root, y_inv, modulus);
            let weight = mul(self.weight(root, child, modulus), y_inv, modulus);
            let penalty = mul(mul(available, weight, modulus), free, modulus);
            total = (mul(total, sub, modulus) - penalty).rem_euclid(modulus);
            available = mul(available, sub, modulus);
        }
        (total, available)
    }
}

fn gcd(mut a: Value, mut b: Value) -> Value {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn mul(a: Value, b: Value, modulus: Value) -> Value {
    (a * b).rem_euclid(modulus)
}

fn inverse(a: Value, modulus: Value) -> Value {
    let (mut x, mut y) = (a, modulus);
    let (mut u, mut v) = (1, 0);
    while y != 0 {
        let q = x / y;
        (x, y) = (y, x - q * y);
        (u, v) = (v, u - q * v);
    }
    assert_eq!(x, 1);
    u.rem_euclid(modulus)
}

fn check(tree: &Tree, n: usize, long: usize, marked: usize, z: Value) -> Value {
    let order = 2 * n * long + marked;
    assert!(order <= 36);
    let modulus = 3_i128.pow((order + 2) as u32);
    let v = 1 - 9_i128.pow(n as u32) * z;
    let y_inv = mul(v, inverse((1 + 9 * v).pow(2), modulus), modulus);
    let result = tree.matching(0, usize::MAX, y_inv, modulus).0;
    let multiple = 3_i128.pow(order as u32);
    assert_eq!(result % multiple, 0, "n={n} long={long} marked={marked} z={z} order={order} vertices={} : {:?}", tree.neighbours.len(), tree.neighbours);
    (result / multiple) % 9
}

fn main() {
    let mut checked = 0;
    for size in [3, 5, 7, 9, 11, 13, 15] {
        if size % 3 == 2 {
            continue;
        }
        for n in 1..=4 {
            for mode in 0..3 {
                let mut tree = Tree::default();
                for _ in 0..size {
                    tree.vertex();
                }
                for v in 1..size {
                    tree.edge(v - 1, v);
                }
                for v in 0..size {
                    tree.arm(v, n + 1);
                }
                let mut long = size;
                for v in [0, size - 1] {
                    let length = if mode == 0 { 1 } else { n + 1 + mode + v };
                    tree.arm(v, length);
                    long += usize::from(length > 1);
                }
                if 2 * n * long + size > 36 {
                    continue;
                }
                let residue = check(&tree, n, long, size, 1);
                assert_ne!(residue % 3, 0);
                checked += 1;
            }
        }
    }
    println!("Marked paths with odd order not congruent to 2 mod 3: {checked}");
}
