// Big-program benchmark twin of big_program.xp: identical
// algorithm, identical checksum required.
class Record(var ts: Long = 0, var category: Long = 0,
             var word: String = "", var value: Long = 0)

fun lcgNext(state: Long): Long =
    state * 6364136223846793005L + 1442695040888963407L

fun main() {
    val words = arrayListOf("alpha", "bravo", "capsid", "delta",
        "echo", "flux", "gamma", "harbor", "ion", "jade",
        "karma", "lumen", "mesa", "nova", "onyx", "phage")

    val records = ArrayList<Record>()
    var state = 88172645463325252L
    var i = 0L
    while (i < 300000L) {
        state = lcgNext(state)
        var r = state
        if (r < 0) r = -r
        val rec = Record()
        rec.ts = i
        rec.category = r % 24
        rec.word = words[((r / 24) % 16).toInt()]
        rec.value = (r / 384) % 1000
        records.add(rec)
        i += 1
    }

    val catTotal = HashMap<Long, Long>()
    val catCount = HashMap<Long, Long>()
    val wordFreq = HashMap<String, Long>()
    var grand = 0L
    var j = 0
    while (j < records.size) {
        val rec = records[j]
        if (catTotal.containsKey(rec.category)) {
            catTotal[rec.category] = catTotal[rec.category]!! + rec.value
            catCount[rec.category] = catCount[rec.category]!! + 1
        } else {
            catTotal[rec.category] = rec.value
            catCount[rec.category] = 1
        }
        if (wordFreq.containsKey(rec.word)) {
            wordFreq[rec.word] = wordFreq[rec.word]!! + 1
        } else {
            wordFreq[rec.word] = 1
        }
        grand += rec.value
        j += 1
    }

    var report = ""
    val cats = catTotal.keys.sorted()
    var k = 0
    while (k < cats.size) {
        val c = cats[k]
        report += "cat$c=${catTotal[c]}/${catCount[c]};"
        k += 1
    }
    val wkeys = wordFreq.keys.sorted()
    var m = 0
    while (m < wkeys.size) {
        val w = wkeys[m]
        report += "$w=${wordFreq[w]};"
        m += 1
    }

    var checksum = grand
    var n = 0
    while (n < report.length) {
        checksum = checksum * 31 + report[n].code
        n += 1
    }
    println("records=${records.size} grand=$grand report_len=${report.length} checksum=$checksum")
}
