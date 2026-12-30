# Nessy

Yet another NES emulator, written in Rust. It runs natively on Linux and Windows, and on the web through WebAssembly.

> **Work in progress:** Nessy can load a ROM and run its code on the emulated CPU, but it doesn't draw graphics, play sound or read controllers yet, so games aren't playable.

## Status

| Component | State |
| --- | --- |
| CPU (6502) | All official opcodes. Unofficial opcodes in progress: `NOP`, `LAX` and `SAX` so far. NMI and IRQ not implemented. |
| Cartridge | iNES 1.0 files. The mapper number is read but ignored, so only simple mapper 0 (NROM) games are mapped correctly. |
| PPU (graphics) | Not implemented. Registers are stubs and the GUI shows a placeholder screen. |
| APU (sound) | Not implemented |
| Controllers | Not implemented |

## Running

You need a recent stable [Rust toolchain](https://rustup.rs/) with support for the 2024 edition.

### Native

From the repository root:

```sh
cargo run --release -p nessy
```

Click **Load ROM** and pick a `.nes` file; it starts running right away. No ROMs are included. Use **Pause** and **Step** to execute one instruction at a time while watching the CPU registers and flags in the side panel.

### Web

Install the WebAssembly target and [Trunk](https://trunkrs.dev/):

```sh
rustup target add wasm32-unknown-unknown
cargo install --locked trunk
```

Then, from the repository root:

```sh
cd nessy
trunk serve
```

Open the address Trunk prints, `http://127.0.0.1:8080` by default.

### Building for every platform

This makes release builds for the host, Windows and WebAssembly:

```sh
rustup target add x86_64-pc-windows-gnu wasm32-unknown-unknown
cargo build-all
```

Cross-compiling to Windows also needs the MinGW-w64 linker (`gcc-mingw-w64-x86-64` on Debian and Ubuntu).

## Testing the CPU

There are no unit tests yet. The CPU is checked with [nestest](https://www.nesdev.org/wiki/Emulator_tests), a ROM that exercises the CPU's instructions. Download `nestest.nes` and its reference log, `nestest.log`, into the repository root; both are ignored by Git.

Write one log line per executed instruction, up to the length of the reference log:

```sh
cargo run -p nessy_test -- nestest.nes | head -n 8991 > my.log
```

For now the run doesn't finish by itself, because some unofficial opcodes are missing. `head` stops it, and the "Broken pipe" panic that follows is expected.

Then compare the program counter, registers and cycle count with the reference (Bash):

```sh
diff <(cut -c1-4,49-73,87- my.log) <(tr -d '\r' < nestest.log | cut -c1-4,49-73,87-) | head
```

The first difference points to the instruction just before it. The PPU column is left out because the PPU isn't emulated.

## Project layout

| Path | Contents |
| --- | --- |
| [`nessy_core`](nessy_core) | The emulator itself: CPU, bus and cartridge. No GUI dependencies. |
| [`nessy_gui`](nessy_gui) | The interface, built with [egui/eframe](https://github.com/emilk/egui) |
| [`nessy`](nessy) | The application binary and web page |
| [`nessy_test`](nessy_test) | Command-line nestest runner |
| [`xtask`](xtask) | The task behind `cargo build-all` |
| [`docs`](docs) | Notes on the [NES](docs/the%20NES.md) and its [CPU](docs/The%20CPU.md) |

## Goals

* Emulate the NES.
* Be able to play most games.
* Support Linux, Windows and the web (WASM).

## Resources

* [NESdev Wiki](https://www.nesdev.org/)
* [Writing NES Emulator in Rust](https://bugzmanov.github.io/nes_ebook/chapter_1.html)
* [6502 guide by Andrew Jacobs (Obelisk)](https://www.nesdev.org/obelisk-6502-guide/index.html)
* [6502 instruction set](https://www.masswerk.at/6502/6502_instruction_set.html)
* [javidx9 on YouTube](https://www.youtube.com/@javidx9)
