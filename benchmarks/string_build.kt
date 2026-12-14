fun main() {
    var total = 0
    var round = 0
    while (round < 200) {
        var s = ""
        var i = 0
        while (i < 10000) {
            s = s + "x"
            i += 1
        }
        total += s.length
        round += 1
    }
    println(total)
}
