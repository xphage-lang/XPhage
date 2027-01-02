# ============================================================
# xprt — XPhage Runtime Static Library
# Compiled as C (not C++) — called from LLVM-generated code
# ============================================================
cmake_minimum_required(VERSION 3.18)

add_library(xprt STATIC xprt.c xprt_numeric.c)
target_include_directories(xprt PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
if(WIN32)
    # The net primitives are Winsock2-backed; PUBLIC so every
    # consumer of the archive (compiler binary, tests) links it.
    # Generated programs get -lws2_32 from the compiler's own
    # link commands (interface.cpp / llvm_backend.cpp).
    target_link_libraries(xprt PUBLIC ws2_32)
endif()
target_compile_options(xprt PRIVATE
    $<$<C_COMPILER_ID:GNU,Clang>:-O2 -Wall -Wextra -Wno-unused-parameter>
    $<$<C_COMPILER_ID:MSVC>:/O2 /W3>
)

# Export include path for parent project
set(XPRT_INCLUDE_DIR ${CMAKE_CURRENT_SOURCE_DIR} PARENT_SCOPE)
set(XPRT_LIB        xprt                         PARENT_SCOPE)

# Installed by the top-level CMakeLists into xprt/ (sibling of
# bin/ in the self-contained release tree) — no install rules
# here, to avoid a second, divergent layout.
