// C++ twin of fib.xp: identical algorithm, identical checksum.
#include <cstdint>
#include <cstdio>
static int64_t fib(int64_t n) {
    if (n < 2) return n;
    return fib(n - 1) + fib(n - 2);
}
int main() {
    std::printf("%lld\n", (long long)fib(32));
    return 0;
}
