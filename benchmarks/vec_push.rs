fn main() {
    let mut total: i64 = 0;
    for _ in 0..20 {
        let mut v: Vec<i64> = Vec::new();
        for i in 0..1000000 { v.push(i); }
        for j in 0..v.len() { total += v[j] % 13; }
    }
    println!("{}", total);
}
