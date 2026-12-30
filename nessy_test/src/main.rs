use std::{path::PathBuf, process};

use nessy_core::{bus::Bus, cartridge::Cartridge, cpu::Cpu, log_step};

// nestest entra en un loop infinito en $C66E cuando termina.
const NESTEST_END_ADDR: u16 = 0xC66E;

// nestest escribe el código de resultado en $6000:
//   0x00 = todos los tests pasaron
//   otro = código de error
const RESULT_ADDR: u16 = 0x6000;
// El mensaje de error (si hay) empieza en $6004
const RESULT_MSG_ADDR: u16 = 0x6004;

fn main() {
    let rom_path = parse_args();

    let cartridge = Cartridge::from_raw(&std::fs::read(rom_path).unwrap()).unwrap();

    let mut bus = Bus::new(cartridge);
    let mut cpu = Cpu::default();

    cpu.reset(&mut bus);
    cpu.set_pc(0xC000); // modo automation de nestest

    loop {
        // Log antes de ejecutar
        println!("{}", log_step(&cpu, &bus));

        cpu.step(&mut bus);

        // nestest terminó — lee el resultado
        if cpu.registers().pc == NESTEST_END_ADDR {
            let result = bus.read_u8(RESULT_ADDR);
            eprintln!("\n--- nestest terminó ---");
            if result == 0x00 {
                eprintln!("PASS ✓ — todos los tests pasaron");
            } else {
                eprintln!("FAIL ✗ — código de error: {:#04X}", result);
                // Leer el mensaje de error (string terminado en null)
                let msg = read_cstring(&bus, RESULT_MSG_ADDR);
                if !msg.is_empty() {
                    eprintln!("Mensaje: {}", msg);
                }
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

fn read_cstring(bus: &Bus, start: u16) -> String {
    let mut s = String::new();
    let mut addr = start;
    loop {
        let byte = bus.read_u8(addr);
        if byte == 0 {
            break;
        }
        s.push(byte as char);
        addr = addr.wrapping_add(1);
    }
    s
}
