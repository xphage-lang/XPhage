fun main() {
    var total = 0L
    var round = 0
    while (round < 10) {
        val m = HashMap<Long, Long>()
        var i = 0L
        while (i < 100000L) {
            m[i] = i * 3
            i += 1
        }
        var j = 0L
        while (j < 100000L) {
            total += (m[j] ?: 0L) % 11
            j += 1
        }
        round += 1
    }
    println(total)
}
