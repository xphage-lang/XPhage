// C++ twin of map_ops.xp: std::unordered_map is the direct
// equivalent of XPhage Map (XPhage Map additionally preserves
// insertion order, which unordered_map does not; that cost is
// part of what the comparison shows). Identical checksum.
#include <cstdint>
#include <cstdio>
#include <unordered_map>
int main() {
    int64_t total = 0;
    for (int round = 0; round < 10; round++) {
        std::unordered_map<int64_t, int64_t> m;
        for (int64_t i = 0; i < 100000; i++) m[i] = i * 3;
        for (int64_t j = 0; j < 100000; j++) total += m[j] % 11;
    }
    std::printf("%lld\n", (long long)total);
    return 0;
}
