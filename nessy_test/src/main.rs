use std::{path::PathBuf, process};

use nessy_core::{bus::Bus, cartridge::Cartridge, cpu::Cpu, log_step};

// En modo automation, nestest termina en el RTS de $C66E.
const NESTEST_END_ADDR: u16 = 0xC66E;

// nestest escribe el código de resultado en $02 y $03
// Si ambos son 0x00, todos los tests pasaron:
//   0x00 = todos los tests pasaron
//   otro = código de error
const RESULT_ADDR1: u16 = 0x02;
const RESULT_ADDR2: u16 = 0x03;

fn main() {
    let rom_path = parse_args();

    let cartridge = Cartridge::from_raw(&std::fs::read(rom_path).unwrap()).unwrap();

    let mut bus = Bus::new(cartridge);
    let mut cpu = Cpu::default();

    cpu.reset(&mut bus);
    cpu.set_pc(0xC000); // modo automation de nestest

    loop {
        println!("{}", log_step(&cpu, &bus));

        cpu.step(&mut bus);

        // nestest terminó — lee el resultado
        if cpu.registers().pc == NESTEST_END_ADDR {
            println!("{}", log_step(&cpu, &bus));

            let res1 = bus.read_u8(RESULT_ADDR1);
            let res2 = bus.read_u8(RESULT_ADDR2);

            eprintln!("\n--- nestest terminó ---");

            if res1 == 0x00 && res2 == 0x00 {
                eprintln!("PASS ✓ — todos los tests pasaron");
            } else {
                eprintln!("FAIL ✗ — [ERRCODE @ {:#04X}]: {:#04X}", RESULT_ADDR1, res1);
                eprintln!("FAIL ✗ — [ERRCODE @ {:#04X}]: {:#04X}", RESULT_ADDR2, res2);
                process::exit(1);
            }

            break;
        }
    }
}

fn parse_args() -> PathBuf {
    let mut args = std::env::args().skip(1);
    match args.next() {
        Some(path) => PathBuf::from(path),
        None => {
            eprintln!("Uso: nessy_test <ruta/a/nestest.nes>");
            eprintln!("Ejemplo: cargo run -p nessy_test -- roms/nestest.nes > mi_log.txt");
            process::exit(1);
        }
    }
}
