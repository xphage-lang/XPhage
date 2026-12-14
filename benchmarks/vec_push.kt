fun main() {
    var total = 0L
    var round = 0
    while (round < 20) {
        val v = ArrayList<Long>()
        var i = 0L
        while (i < 1000000L) {
            v.add(i)
            i += 1
        }
        var j = 0
        while (j < v.size) {
            total += v[j] % 13
            j += 1
        }
        round += 1
    }
    println(total)
}
