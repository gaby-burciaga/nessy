# Nessy

Yet another NES emulator, written in Rust. It runs natively on Linux and Windows, and on the web through WebAssembly.

> **Work in progress:** Nessy can load a ROM, run its code and draw static backgrounds, but it doesn't draw sprites, scroll, play sound or read controllers yet, so games aren't playable.

## Status

| Component | State |
| --- | --- |
| CPU (6502) | All official opcodes. Passes nestest, including the unofficial opcodes it covers. `ANC`, `ALR`, `ARR`, `SBX`, `LAS`, `JAM` and the unstable opcodes are not implemented: running one panics. NMI works; IRQ is not implemented. |
| Cartridge | iNES 1.0 files. The mapper number is read but ignored, so only simple mapper 0 (NROM) games are mapped correctly. |
| PPU (graphics) | Partial. Scanline and dot timing, VBlank, NMI, VRAM and palette access through `$2007`, and OAM DMA (without its CPU stall) work, and the GUI shows the background of the first nametable. Sprites, sprite 0 hit, scrolling, horizontal mirroring and CHR RAM are not implemented. Super Mario Bros. draws its title screen background, including the logo, then hangs waiting for sprite 0 hit. |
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

> **Known issue:** With Rust 1.101 and GNU Binutils older than 2.44, the Windows build compiles but the `.exe` crashes on startup with `0xC0000005`. Rust [only supports Binutils 2.44 or newer](https://doc.rust-lang.org/rustc/platform-support/windows-gnu.html#c-toolchain) for this target; see [rust-lang/rust#168217](https://github.com/rust-lang/rust/issues/168217). Check your version with `x86_64-w64-mingw32-ld --version`. If you can't update it, build with Rust 1.100:
>
> ```sh
> rustup toolchain install 1.100.0 --target x86_64-pc-windows-gnu
> cargo +1.100.0 build --release -p nessy --target x86_64-pc-windows-gnu
> ```

## Testing

Run the unit tests, which cover the PPU and OAM DMA:

```sh
cargo test --workspace
```

The CPU is checked with [nestest](https://www.nesdev.org/wiki/Emulator_tests), a ROM that exercises the CPU's instructions. Download `nestest.nes` and its reference log, `nestest.log`, into the repository root; both are ignored by Git.

Run it, writing one log line per executed instruction:

```sh
cargo run -p nessy_test -- nestest.nes > my.log
```

It prints `PASS` or `FAIL` when it finishes, and exits with code 1 on failure. The warnings about ignored memory accesses are expected, because the APU isn't emulated.

Then compare the program counter, registers, PPU position and cycle count with the reference (Bash):

```sh
diff <(cut -c1-4,49- my.log) <(tr -d '\r' < nestest.log | cut -c1-4,49-) | head
```

No output means that everything matches. Otherwise, the first difference points to the instruction just before it.

## Project layout

| Path | Contents |
| --- | --- |
| [`nessy_core`](nessy_core) | The emulator itself: CPU, PPU, bus and cartridge. No GUI dependencies. |
| [`nessy_gui`](nessy_gui) | The interface, built with [egui/eframe](https://github.com/emilk/egui) |
| [`nessy`](nessy) | The application binary and web page |
| [`nessy_test`](nessy_test) | Command-line nestest runner |
| [`xtask`](xtask) | The task behind `cargo build-all` |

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
