include!("Check.rs");

#[test]
fn independent_nine_example() {
    let mut parent = vec![0, 0, 0, 0, 3, 4];
    for (v, length) in [(1, 2), (1, 4), (2, 2), (2, 4), (5, 4), (5, 8), (3, 4), (4, 5)] {
        let mut p = v;
        for _ in 0..length {
            parent.push(p);
            p = parent.len() - 1;
        }
    }
    let exponent = parent.len() - 9;
    let divisor = 5_u128.pow(exponent as u32);
    let result = characteristic(&parent, 15, 5 * divisor);
    assert_eq!(result % divisor, 0);
    assert_ne!(result, 0);
    println!("vertices={} exponent={exponent} unit={}", parent.len(), result / divisor);
}
