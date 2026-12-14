// C++ twin of loop_sum.xp: identical algorithm, identical checksum.
#include <cstdint>
#include <cstdio>
int main() {
    int64_t sum = 0;
    int64_t i = 0;
    while (i < 100000000) {
        sum += i % 7;
        i += 1;
    }
    std::printf("%lld\n", (long long)sum);
    return 0;
}
