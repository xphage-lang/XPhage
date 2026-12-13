fn main() {
    let mut total: i64 = 0;
    for _ in 0..200 {
        let mut s = String::new();
        for _ in 0..10000 { s = s + "x"; }
        total += s.len() as i64;
    }
    println!("{}", total);
}
