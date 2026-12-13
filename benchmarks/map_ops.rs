use std::collections::HashMap;
fn main() {
    let mut total: i64 = 0;
    for _ in 0..10 {
        let mut m: HashMap<i64, i64> = HashMap::new();
        for i in 0..100000 { m.insert(i, i * 3); }
        for j in 0..100000 { total += m[&j] % 11; }
    }
    println!("{}", total);
}
