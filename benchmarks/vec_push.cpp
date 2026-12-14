// C++ twin of vec_push.xp: std::vector is the direct equivalent
// of XPhage Vec. Identical checksum required.
#include <cstdint>
#include <cstdio>
#include <vector>
int main() {
    int64_t total = 0;
    for (int round = 0; round < 20; round++) {
        std::vector<int64_t> v;
        for (int64_t i = 0; i < 1000000; i++) v.push_back(i);
        for (size_t j = 0; j < v.size(); j++) total += v[j] % 13;
    }
    std::printf("%lld\n", (long long)total);
    return 0;
}
