# Contributing to XPhage

Thank you for helping XPhage and the AeonCoreX ecosystem. This
file collects the kinds of contribution that are most useful
right now; code contributions follow the usual GitHub flow
(issue first for anything large, then a pull request).

## Graphics real-device testing (very welcome)

The `gfx` module (window + 2D drawing + basic OpenGL triangles
over runtime-loaded SDL2/OpenGL, and Vulkan enumeration/compute
over the runtime-loaded Vulkan loader) is verified headlessly in
CI — SDL's dummy video driver, Xvfb, and software Vulkan
(lavapipe/SwiftShader). CI cannot cover real displays, real GPUs
and real drivers. **If you can run the graphics examples on your
own device, PC or laptop and report what actually happens, that
is a genuinely valuable contribution to the XPhage ecosystem** —
it is exactly the coverage the project cannot get from CI alone.

### What to test

With a current XPhage build (`xphage --version`), on your real
machine (not a VM, if you can avoid it):

1. **Window open/close** — a `gfx_open` program opens a window,
   stays responsive, and closes cleanly (window close button and
   Escape via `gfx_poll`).
2. **2D drawing** — `gfx_clear` / `gfx_rect` / `gfx_circle` /
   `gfx_line` / `gfx_present` show the expected shapes and
   colors; keyboard (`gfx_key_down`) and mouse
   (`gfx_mouse_x`/`gfx_mouse_y`/`gfx_mouse_down`) respond.
3. **3D drawing** — `gfx_open_3d` with `gfx_3d_vertex` triangles
   renders the expected colored triangle(s).
4. **Vulkan** — `gfx_vk_init()` result, `gfx_vk_device_count()`,
   `gfx_vk_device_name(0)` / `gfx_vk_device_type(0)`,
   `gfx_vk_api_version()`, and a `gfx_vk_buffer_new` +
   `gfx_vk_compute_mul` round-trip with the values you expect.
   If Vulkan is unavailable on your machine, the exact
   `gfx_vk_last_error()` message is itself a useful report.
5. Repeat on each backend you have (`--backend=transpiler`,
   `--backend=xil`, `--backend=llvm`) if practical — results
   should be identical; any difference is a bug worth reporting.

The book's graphics chapter examples and
`tests/golden/gfx/` are good starting programs; a small program
of your own is equally welcome.

### What to report

Open a GitHub issue (or comment on an existing graphics-testing
issue) with:

- **Platform**: OS and version (e.g. Windows 11 24H2, Ubuntu
  24.04, macOS 15.x), CPU architecture.
- **GPU**: exact model (integrated/discrete), and **driver
  version**.
- **XPhage version/commit**: `xphage --version` output and, if
  built from source, the commit.
- **Backend(s)** tested (transpiler / XIL / LLVM).
- **What worked and what did not**, per item above (window, 2D,
  3D, Vulkan) — "all worked" is a perfectly good report.
- **Error messages verbatim** (`gfx_last_error()` /
  `gfx_vk_last_error()` output, compiler or OS errors) and a
  **screenshot or short video** if something renders wrong.
- **Reproduction steps**: the exact program (or which example)
  and the exact command you ran.

Reports from macOS arm64, Windows (x86_64 and ARM64), Linux
(x86_64 and ARM64), and Android devices are all wanted. Note
macOS x86_64 (Intel) is no longer a supported platform, so
reports there can only be answered on a best-effort basis.
