fn main() { let mut sum: i64 = 0; let mut i: i64 = 0; while i < 100000000 { sum += i % 7; i += 1; } println!("{}", sum); }
