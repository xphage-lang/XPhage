// C++ twin of big_program.xp: identical algorithm (LCG record
// generation, per-category aggregation, word-frequency counting,
// sorted-key report), identical checksum required.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_map>
#include <vector>

struct Record {
    int64_t ts = 0;
    int64_t category = 0;
    std::string word;
    int64_t value = 0;
};

static int64_t lcg_next(int64_t state) {
    // 64-bit LCG (Knuth constants), overflow wraps.
    return (int64_t)((uint64_t)state * 6364136223846793005ULL +
                     1442695040888963407ULL);
}

int main() {
    std::vector<std::string> words = {
        "alpha", "bravo", "capsid", "delta", "echo", "flux",
        "gamma", "harbor", "ion", "jade", "karma", "lumen",
        "mesa", "nova", "onyx", "phage"};

    std::vector<Record> records;
    int64_t state = 88172645463325252LL;
    for (int64_t i = 0; i < 300000; i++) {
        state = lcg_next(state);
        // Wrapping negation, matching XPhage int semantics
        // (plain -r would be UB for INT64_MIN in C++).
        int64_t r = state < 0
            ? (int64_t)(0ULL - (uint64_t)state) : state;
        Record rec;
        rec.ts = i;
        rec.category = r % 24;
        rec.word = words[(size_t)((r / 24) % 16)];
        rec.value = (r / 384) % 1000;
        records.push_back(rec);
    }

    std::unordered_map<int64_t, int64_t> cat_total, cat_count;
    std::unordered_map<std::string, int64_t> word_freq;
    int64_t grand = 0;
    for (const Record& rec : records) {
        if (cat_total.count(rec.category)) {
            cat_total[rec.category] = cat_total[rec.category] + rec.value;
            cat_count[rec.category] = cat_count[rec.category] + 1;
        } else {
            cat_total[rec.category] = rec.value;
            cat_count[rec.category] = 1;
        }
        if (word_freq.count(rec.word)) {
            word_freq[rec.word] = word_freq[rec.word] + 1;
        } else {
            word_freq[rec.word] = 1;
        }
        grand += rec.value;
    }

    std::string report;
    std::vector<int64_t> cats;
    for (auto& kv : cat_total) cats.push_back(kv.first);
    std::sort(cats.begin(), cats.end());
    for (int64_t c : cats) {
        report += "cat" + std::to_string(c) + "=" +
                  std::to_string(cat_total[c]) + "/" +
                  std::to_string(cat_count[c]) + ";";
    }
    std::vector<std::string> wkeys;
    for (auto& kv : word_freq) wkeys.push_back(kv.first);
    std::sort(wkeys.begin(), wkeys.end());
    for (const std::string& w : wkeys) {
        report += w + "=" + std::to_string(word_freq[w]) + ";";
    }

    // Wrapping checksum arithmetic in uint64_t (signed
    // overflow would be UB in C++); printed as int64_t.
    uint64_t checksum_bits = (uint64_t)grand;
    for (size_t n = 0; n < report.size(); n++)
        checksum_bits = checksum_bits * 31 +
                        (uint64_t)(unsigned char)report[n];
    int64_t checksum = (int64_t)checksum_bits;
    std::printf("records=%zu grand=%lld report_len=%zu checksum=%lld\n",
                records.size(), (long long)grand, report.size(),
                (long long)checksum);
    return 0;
}
