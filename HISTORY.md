# X-Phage history

X-Phage has not had a stable release yet.

Version numbers used during early development — v1.0 through v3.4, the
3.5.x/3.6.0-dev line, and v4.x strings that appear in older files — were
internal stub milestones. They were never shipped as working, stable
releases, and feature claims attached to them in older documents (for
example "production ready" standard libraries, a package manager with cloud
sync, Docker images, or cross-platform CI) did not describe working
software.

The first real stable release of the compiler will be **v0.1.0**.

What is true today is measured, not versioned: the compiler builds from
source with three backends (C++ transpiler, XIL, LLVM), the golden test
suite passes 171/171 (transpiler), 172/172 (LLVM) and 171/171 (XIL)
checks, and the standard library modules `core`, `string`, `math`, `io`,
`os` and `collections` are implemented in XPhage and behave identically on
all three backends. See `README.md` for the current status and
`CHANGELOG.md` for the technical record of the development work.
