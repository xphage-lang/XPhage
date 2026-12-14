// C++ twin of string_build.xp: std::string += is the direct
// amortized-append equivalent of XPhage s = s + "x" (which
// reuses capacity in place). Identical checksum required.
#include <cstdint>
#include <cstdio>
#include <string>
int main() {
    int64_t total = 0;
    for (int round = 0; round < 200; round++) {
        std::string s;
        for (int i = 0; i < 10000; i++) s += "x";
        total += (int64_t)s.size();
    }
    std::printf("%lld\n", (long long)total);
    return 0;
}
