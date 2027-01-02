# ============================================================
# XPhage Compiler — CMakeLists.txt
# Backends: C++17 transpiler, XIL, XIL native (x86_64 ELF64,
# no LLVM/C++), LLVM native (optional)
# ============================================================
cmake_minimum_required(VERSION 3.18)
# The product version has a single source of truth: the VERSION
# file at the repository root (mirrored in include/xphage/version.hpp).
file(READ "${CMAKE_CURRENT_SOURCE_DIR}/VERSION" XPHAGE_VERSION)
string(STRIP "${XPHAGE_VERSION}" XPHAGE_VERSION)
project(XPhage VERSION ${XPHAGE_VERSION} LANGUAGES C CXX)

set(CMAKE_C_STANDARD   11)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_C_STANDARD_REQUIRED   ON)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

if(NOT CMAKE_BUILD_TYPE)
    set(CMAKE_BUILD_TYPE Release)
endif()

# ── Compiler flags ────────────────────────────────────────────
if(MSVC)
    # /utf-8: sources contain UTF-8 box-drawing/em-dash in comments
    # and string literals; without it MSVC assumes the system
    # codepage (C4819 warnings, mojibake in --version output).
    add_compile_options(/W4 /WX- /EHsc /utf-8)
else()
    add_compile_options(
        -Wall -Wextra -Wno-unused-parameter -Wno-unused-function
    )
    if(CMAKE_BUILD_TYPE STREQUAL "Debug")
        add_compile_options(-g -O0 -fsanitize=address,undefined)
        add_link_options(-fsanitize=address,undefined)
    else()
        add_compile_options(-O2)
    endif()
endif()

# ── Module boundaries ─────────────────────────────────────────
# No global include_directories: every module declares its own
# public headers and links exactly the modules it uses (PRIVATE
# unless its public headers expose the dependency). The shared
# foundation headers (xphage/ast.hpp, xphage/ir.hpp, fn_type,
# runtime, version, enum_shape) live in include/ and are exposed
# through the xphage_foundation interface target — the hub every
# module may depend on, like rustc_middle's shared types.
# scripts/check_module_boundaries.sh enforces this in CI:
# no relative ../ includes, no undeclared cross-module includes.

# ── Platform libs ─────────────────────────────────────────────
if(CMAKE_SYSTEM_NAME MATCHES "FreeBSD|OpenBSD|NetBSD|DragonFly|Android")
    # BSD and Android clang/libc++ have no libstdc++fs.
    set(PLATFORM_LIBS pthread m)
elseif(UNIX AND NOT APPLE)
    set(PLATFORM_LIBS pthread stdc++fs m)
elseif(APPLE)
    set(PLATFORM_LIBS pthread "-framework Foundation" m)
elseif(WIN32)
    set(PLATFORM_LIBS ws2_32)
endif()

# ── xprt runtime ─────────────────────────────────────────────
add_subdirectory(xprt)

# ── Compiler modules ─────────────────────────────────────────
add_library(xphage_foundation INTERFACE)
target_include_directories(xphage_foundation INTERFACE
    ${CMAKE_SOURCE_DIR}/include)

add_library(xphage_runtime STATIC
    src/runtime/core_ops.cpp
    src/runtime/memory.cpp
)
target_link_libraries(xphage_runtime PUBLIC xphage_foundation)

add_library(xphage_ast STATIC
    compiler/xphage_ast/src/ast.cpp)
target_include_directories(xphage_ast PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_ast/include)
target_link_libraries(xphage_ast PUBLIC xphage_foundation)

add_library(xphage_sema STATIC
    compiler/xphage_sema/src/diagnostic.cpp
    compiler/xphage_sema/src/numeric_types.cpp
    compiler/xphage_sema/src/semantic_analyzer.cpp
    compiler/xphage_sema/src/summaries.cpp
    compiler/xphage_sema/src/declarations.cpp
    compiler/xphage_sema/src/typecheck.cpp
    compiler/xphage_sema/src/capsule.cpp
    compiler/xphage_sema/src/loan_liveness.cpp
    compiler/xphage_sema/src/lambda_summaries.cpp
    compiler/xphage_sema/src/symbol_table.cpp
    compiler/xphage_sema/src/trait_expand.cpp)
target_include_directories(xphage_sema PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_sema/include)
target_link_libraries(xphage_sema PUBLIC xphage_foundation)

add_library(xphage_generics STATIC
    compiler/xphage_generics/src/monomorphize.cpp)
target_include_directories(xphage_generics PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_generics/include)
target_link_libraries(xphage_generics PUBLIC xphage_foundation)

add_library(xphage_lexer STATIC
    compiler/xphage_lexer/src/lexer.cpp)
target_include_directories(xphage_lexer PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_lexer/include)
target_link_libraries(xphage_lexer PUBLIC xphage_foundation)

add_library(xphage_parse STATIC
    compiler/xphage_parse/src/parser.cpp)
target_include_directories(xphage_parse PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_parse/include)
target_link_libraries(xphage_parse PUBLIC xphage_foundation
    PRIVATE xphage_lexer)

add_library(xphage_middle STATIC
    compiler/xphage_middle/src/ir_lower.cpp
    compiler/xphage_middle/src/ir_lower_module.cpp
    compiler/xphage_middle/src/ir_bce.cpp)
target_include_directories(xphage_middle PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_middle/include)
target_link_libraries(xphage_middle PUBLIC xphage_foundation
    PRIVATE xphage_lexer xphage_parse)

add_library(xphage_codegen_transpiler STATIC
    compiler/xphage_codegen_transpiler/src/transpiler.cpp
    compiler/xphage_codegen_transpiler/src/transpiler_expr.cpp
    compiler/xphage_codegen_transpiler/src/xil_emitter.cpp
    compiler/xphage_codegen_transpiler/src/xil_transpile.cpp)
target_include_directories(xphage_codegen_transpiler PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_codegen_transpiler/include)
target_link_libraries(xphage_codegen_transpiler PUBLIC xphage_foundation
    PRIVATE xphage_lexer xphage_parse)

add_library(xphage_codegen_lysogen STATIC
    compiler/xphage_codegen_lysogen/src/lysogen_codegen.cpp
    compiler/xphage_codegen_lysogen/src/lysogen_x86.cpp
    compiler/xphage_codegen_lysogen/src/lysogen_x86_expr.cpp
    compiler/xphage_codegen_lysogen/src/lysogen_arm.cpp
    compiler/xphage_codegen_lysogen/src/lysogen_arm_expr.cpp)
target_include_directories(xphage_codegen_lysogen PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_codegen_lysogen/include)
target_link_libraries(xphage_codegen_lysogen PUBLIC xphage_foundation
    PRIVATE xphage_lysogen)

add_library(xphage_lysogen STATIC
    compiler/xphage_lysogen/src/xcu.cpp
    compiler/xphage_lysogen/src/linker.cpp)
target_include_directories(xphage_lysogen PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_lysogen/include)
target_link_libraries(xphage_lysogen PUBLIC xphage_foundation)

add_library(xphage_linker STATIC
    compiler/xphage_linker/src/linker.cpp)
target_include_directories(xphage_linker PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_linker/include)
target_link_libraries(xphage_linker PUBLIC xphage_foundation
    PRIVATE xphage_runtime)

# ── LLVM Backend (optional) ──────────────────────────────────
# Backend verified on LLVM 18.1.3 and 23.1.7; version guards in
# llvm_backend.cpp cover LLVM 16-23. CI/release still pin 18.1.x.
option(ENABLE_LLVM "Enable LLVM native backend (LLVM 16-23, verified 18.1.3 + 23.1.7)" OFF)

add_library(xphage_codegen_llvm STATIC
    compiler/xphage_codegen_llvm/src/llvm_backend.cpp
    compiler/xphage_codegen_llvm/src/llvm_codegen_types.cpp
    compiler/xphage_codegen_llvm/src/llvm_codegen_stmt.cpp
    compiler/xphage_codegen_llvm/src/llvm_codegen_expr.cpp
    compiler/xphage_codegen_llvm/src/llvm_codegen_call.cpp)
target_include_directories(xphage_codegen_llvm PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_codegen_llvm/include)
target_link_libraries(xphage_codegen_llvm PUBLIC xphage_foundation
    PRIVATE xphage_lexer xphage_parse)

if(ENABLE_LLVM)
    # LLVM >= 23's CMake exports reference zstd::libzstd_static
    # and LibXml2::LibXml2Static in LLVMSupport's link interface.
    # On systems without the zstd/libxml2 CMake dev packages
    # (only the runtime .so), find_package(LLVM) then fails at
    # generate time. Provide imported-target shims pointing at
    # the system libraries when the real packages are absent.
    find_package(zstd QUIET)
    if(NOT TARGET zstd::libzstd_static)
        find_library(XPHAGE_ZSTD_LIB NAMES zstd libzstd.so.1)
        if(XPHAGE_ZSTD_LIB)
            add_library(zstd::libzstd_static UNKNOWN IMPORTED)
            set_target_properties(zstd::libzstd_static PROPERTIES
                IMPORTED_LOCATION "${XPHAGE_ZSTD_LIB}")
        endif()
    endif()
    find_package(LibXml2 QUIET)
    if(NOT TARGET LibXml2::LibXml2Static)
        find_library(XPHAGE_XML2_LIB NAMES xml2 libxml2.so.2)
        if(XPHAGE_XML2_LIB)
            add_library(LibXml2::LibXml2Static UNKNOWN IMPORTED)
            set_target_properties(LibXml2::LibXml2Static PROPERTIES
                IMPORTED_LOCATION "${XPHAGE_XML2_LIB}")
        endif()
    endif()
    find_package(LLVM REQUIRED CONFIG)
    message(STATUS "LLVM ${LLVM_PACKAGE_VERSION} found at ${LLVM_DIR}")
    if(LLVM_PACKAGE_VERSION VERSION_LESS 16 OR
       LLVM_PACKAGE_VERSION VERSION_GREATER_EQUAL 24)
        message(FATAL_ERROR
            "XPhage LLVM backend supports LLVM 16-23 (verified on "
            "18.1.3 and 23.1.7); found LLVM ${LLVM_PACKAGE_VERSION} "
            "at ${LLVM_DIR}. Point LLVM_DIR at a supported LLVM's "
            "lib/cmake/llvm, or build without -DENABLE_LLVM=ON.")
    endif()
    target_include_directories(xphage_codegen_llvm PRIVATE ${LLVM_INCLUDE_DIRS})

    # LLVM_DEFINITIONS is NOT reliably a CMake list: MSYS2's
    # LLVMConfig exports it as ONE space-separated string
    # ("-D_GLIBCXX_USE_CXX11_ABI=1 -D_FILE_OFFSET_BITS=64 ..."),
    # and add_definitions() then quotes the whole blob into a
    # single -D, which MinGW gcc rejects ("token '=' is not
    # valid in preprocessor expressions", Windows CI
    # 2026-12-10). Split it properly, drop flags that break
    # C++ exception/RTTI, and pass clean definitions.
    set(XPHAGE_LLVM_DEFS "")
    if(DEFINED LLVM_DEFINITIONS)
        separate_arguments(_xphage_llvm_def_list
            NATIVE_COMMAND "${LLVM_DEFINITIONS}")
        foreach(_xphage_def IN LISTS _xphage_llvm_def_list)
            string(REPLACE "\"" "" _xphage_def "${_xphage_def}")
            if(_xphage_def STREQUAL "-fno-exceptions" OR
               _xphage_def STREQUAL "-fno-rtti")
                continue()
            endif()
            string(REGEX REPLACE "^-D" "" _xphage_def "${_xphage_def}")
            if(_xphage_def)
                list(APPEND XPHAGE_LLVM_DEFS "${_xphage_def}")
            endif()
        endforeach()
    endif()
    add_compile_definitions(${XPHAGE_LLVM_DEFS} ENABLE_LLVM)

    # The backend calls InitializeAllTargets/AsmParsers/
    # AsmPrinters, which reference every target's init
    # functions, so link all LLVM component libraries (as the
    # Makefile does with libLLVM*.a). A subset component list
    # leaves undefined references (e.g.
    # LLVMInitializeXCoreAsmPrinter), the old list named a
    # non-existent "webassembly" component, and the "all"
    # component maps to nothing on LLVM 23.
    # On MinGW/MSYS2 the shared libLLVM-<major>.dll.a import
    # library is the ONLY thing to link: the same directory
    # also holds static component archives (libLLVMSupport.a
    # etc.), and linking both makes ld.lld fail with
    # "llvm::raw_fd_ostream::... was replaced" (duplicate
    # definition via import lib + static archive; Windows
    # ARM64 CI, 2026-12-10). The release archive bundles the
    # DLL next to the exe (release.yml). On MSVC / POSIX the
    # glob matches the static component archives as before.
    file(GLOB XPHAGE_LLVM_IMPORT_LIB
        "${LLVM_LIBRARY_DIRS}/libLLVM-*.dll.a")
    if(WIN32 AND XPHAGE_LLVM_IMPORT_LIB)
        set(LLVM_LIBS ${XPHAGE_LLVM_IMPORT_LIB})
    else()
        file(GLOB LLVM_LIBS
            "${LLVM_LIBRARY_DIRS}/libLLVM*.a"
            "${LLVM_LIBRARY_DIRS}/LLVM*.lib")
    endif()
    if(NOT LLVM_LIBS)
        message(FATAL_ERROR
            "No LLVM component libraries found in "
            "${LLVM_LIBRARY_DIRS}")
    endif()
    if(CMAKE_CXX_COMPILER_ID STREQUAL "GNU" AND NOT APPLE)
        # Static LLVM libs have circular dependencies.
        set(LLVM_LIBS -Wl,--start-group ${LLVM_LIBS} -Wl,--end-group)
    endif()
    # System libraries LLVM itself depends on (the imported
    # targets used to carry these; globbing the archives does
    # not). Link whichever exist on this system. terminfo symbols
    # (setupterm/tigetnum/...) live in libtinfo on Linux and in
    # libcurses on macOS — without it the macOS link fails with
    # undefined _setupterm/_tigetnum (macOS CI, 2026-12-10).
    foreach(_xphage_syslib z zstd xml2 tinfo curses ncurses ffi)
        find_library(XPHAGE_SYS_${_xphage_syslib}
            NAMES ${_xphage_syslib}
                  lib${_xphage_syslib}.so.1 lib${_xphage_syslib}.so.2
                  lib${_xphage_syslib}.so.5 lib${_xphage_syslib}.so.6)
        if(XPHAGE_SYS_${_xphage_syslib})
            list(APPEND LLVM_LIBS ${XPHAGE_SYS_${_xphage_syslib}})
        endif()
    endforeach()
    if(UNIX)
        list(APPEND LLVM_LIBS pthread m ${CMAKE_DL_LIBS})
    endif()
    if(WIN32)
        # LLVMSupport's Windows system libraries (the list LLVM's
        # own lib/Support/CMakeLists.txt declares; globbing the
        # archives above drops the imported targets that would
        # carry these). Plain names work for both linkers: MSVC
        # resolves psapi.lib etc. from the Windows SDK, MinGW
        # resolves libpsapi.a etc. from its own import libs.
        # psapi/ntdll are not MSVC default libs — without them
        # the MSVC link fails with LNK2019 (GetProcessMemoryInfo,
        # RtlGetLastNtStatus). dbghelp is LLVMSymbolize's. Naming
        # them is safe even when unreferenced.
        list(APPEND LLVM_LIBS
            psapi shell32 ole32 uuid advapi32 ws2_32 ntdll dbghelp)
        # LLVMDebugInfoPDB (DIA reader) needs diaguids.lib from
        # the VS DIA SDK, which is not on the default lib path.
        # MSVC only: under MinGW the DIA reader lives inside
        # libLLVM-<major>.dll, and feeding a VS .lib to the GNU
        # linker would be wrong. Link it only when actually
        # found — naming it blindly would turn a possible
        # LNK2019 into a certain LNK1104 without the DIA SDK.
        if(MSVC)
        find_library(XPHAGE_DIAGUIDS_LIB NAMES diaguids
            HINTS "$ENV{VSINSTALLDIR}/DIA SDK/lib/amd64"
                  "C:/Program Files/Microsoft Visual Studio/2022/Enterprise/DIA SDK/lib/amd64"
                  "C:/Program Files/Microsoft Visual Studio/2022/Professional/DIA SDK/lib/amd64"
                  "C:/Program Files/Microsoft Visual Studio/2022/Community/DIA SDK/lib/amd64"
                  "C:/Program Files/Microsoft Visual Studio/2022/BuildTools/DIA SDK/lib/amd64")
        if(XPHAGE_DIAGUIDS_LIB)
            list(APPEND LLVM_LIBS ${XPHAGE_DIAGUIDS_LIB})
        endif()
        endif()
    endif()

    target_link_libraries(xphage_codegen_llvm PUBLIC ${LLVM_LIBS})
    target_compile_definitions(xphage_codegen_llvm PUBLIC ENABLE_LLVM)
endif()

# ── Interface (pipeline driver) ───────────────────────────────
add_library(xphage_interface STATIC
    compiler/xphage_interface/src/interface.cpp
    compiler/xphage_interface/src/interface_pgo.cpp
    compiler/xphage_interface/src/interface_multifile.cpp
    compiler/xphage_interface/src/section_detector.cpp
    compiler/xphage_interface/src/xui_lower.cpp
    compiler/xphage_interface/src/zone.cpp)
target_include_directories(xphage_interface PUBLIC
    ${CMAKE_SOURCE_DIR}/compiler/xphage_interface/include)
target_link_libraries(xphage_interface PUBLIC xphage_foundation)
target_link_libraries(xphage_interface PRIVATE
    xphage_ast xphage_lexer xphage_parse xphage_middle
    xphage_sema xphage_generics
    xphage_codegen_transpiler xphage_codegen_llvm xphage_codegen_lysogen
    xphage_lysogen xphage_runtime xphage_linker xprt ${PLATFORM_LIBS})

# ── Main binary ───────────────────────────────────────────────
add_executable(xphage compiler/xphage_driver/src/main.cpp
                      compiler/xphage_driver/src/tools.cpp)
target_include_directories(xphage PRIVATE
    ${CMAKE_SOURCE_DIR}/compiler/xphage_driver/include)
target_link_libraries(xphage PRIVATE
    xphage_interface xphage_runtime xphage_linker
    xphage_codegen_llvm xphage_lysogen xphage_sema
    xprt ${PLATFORM_LIBS})

# ── Install ───────────────────────────────────────────────────
# Self-contained release tree (the tarball layout): the binary
# finds library/ and xprt/ relative to its own path (bin/../)
# when XPHAGE_HOME is unset, so these must stay siblings of bin/.
#   bin/xphage(.exe)  library/  xprt/{libxprt.a,xprt.h}
#   (Windows/MinGW: bin/*.dll runtime DLLs are bundled by
#   release.yml next to the exe, not by CMake install.)
#   include/  LICENSE  README.md  VERSION
install(TARGETS xphage      DESTINATION bin)
install(TARGETS xprt        DESTINATION xprt)
install(DIRECTORY library/  DESTINATION library)
install(DIRECTORY include/  DESTINATION include)
install(FILES xprt/xprt.h xprt/xprt_numeric.h DESTINATION xprt)
install(FILES LICENSE README.md VERSION DESTINATION .)

# ── Tests ────────────────────────────────────────────────────
enable_testing()
if(EXISTS "${CMAKE_SOURCE_DIR}/tests/CMakeLists.txt")
    add_subdirectory(tests)
endif()

# ── Summary ──────────────────────────────────────────────────
message(STATUS "")
message(STATUS "  ╔═══════════════════════════════════════╗")
message(STATUS "  ║  XPhage Compiler v${XPHAGE_VERSION}              ║")
message(STATUS "  ║  Build  : ${CMAKE_BUILD_TYPE}                     ")
message(STATUS "  ║  LLVM   : ${ENABLE_LLVM}                    ")
message(STATUS "  ║  xprt   : ON (always built)           ║")
message(STATUS "  ╚═══════════════════════════════════════╝")
message(STATUS "")
