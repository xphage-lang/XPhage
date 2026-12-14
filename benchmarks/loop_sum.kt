fun main() {
    var sum = 0L
    var i = 0L
    while (i < 100000000L) {
        sum += i % 7
        i += 1
    }
    println(sum)
}
