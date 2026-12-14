// Node WASI runner: node run_wasm.mjs <file.wasm> [args...]
// Preopens "." so io_write lands in the caller's directory.
import { WASI } from 'node:wasi';
import { readFile } from 'node:fs/promises';
const file = process.argv[2];
const wasi = new WASI({
  version: 'preview1',
  args: [file, ...process.argv.slice(3)],
  returnOnExit: true,
  preopens: { '.': '.' },
});
const { instance } = await WebAssembly.instantiate(
  await readFile(file), { wasi_snapshot_preview1: wasi.wasiImport });
process.exit(wasi.start(instance));
