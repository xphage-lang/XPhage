# X-Phage Tests

add_executable(test_lexer   test_lexer.cpp)
add_executable(test_parser  test_parser.cpp)

target_link_libraries(test_lexer  PRIVATE xphage_lexer  xphage_runtime)
target_link_libraries(test_parser PRIVATE xphage_parse  xphage_lexer  xphage_runtime)

add_test(NAME LexerTests  COMMAND test_lexer)
add_test(NAME ParserTests COMMAND test_parser)

# XIL native backend harness (tests/native/run_native.sh): builds
# each case natively and with the transpiler oracle and compares
# stdout + exit code; unsupported constructs must hard-error.
# Native codegen emits x86_64 ELF64 only, so register it only
# there; it needs xprt/libxprt.a in the source tree (make xprt,
# or the archive the xprt CMake target leaves beside the build).
if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "x86_64|AMD64")
    add_test(NAME XilNativeTests
        COMMAND ${CMAKE_COMMAND} -E env
            "XPHAGE=$<TARGET_FILE:xphage>"
            "XPHAGE_HOME=${CMAKE_SOURCE_DIR}"
            bash ${CMAKE_SOURCE_DIR}/tests/native/run_native.sh)
endif()

# LLVM backend tests (only meaningful with ENABLE_LLVM=ON)
if(ENABLE_LLVM)
    add_executable(test_llvm_backend test_llvm_backend.cpp)
    target_include_directories(test_llvm_backend PRIVATE
        ${CMAKE_SOURCE_DIR}/include
        ${CMAKE_SOURCE_DIR}/compiler/xphage_lexer/include
        ${CMAKE_SOURCE_DIR}/compiler/xphage_parse/include
        ${CMAKE_SOURCE_DIR}/compiler/xphage_codegen_llvm/include
        ${LLVM_INCLUDE_DIRS})
    target_link_libraries(test_llvm_backend PRIVATE
        xphage_lexer xphage_parse xphage_codegen_llvm
        xphage_runtime ${LLVM_LIBS})
    target_compile_definitions(test_llvm_backend PRIVATE ENABLE_LLVM)
    add_test(NAME LLVMBackendTests COMMAND test_llvm_backend)
endif()
