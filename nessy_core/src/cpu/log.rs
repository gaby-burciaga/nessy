use crate::{
    bus::Bus,
    cpu::{
        Cpu, CpuRegisters,
        instructions::{AddressingMode, INSTRUCTIONS},
    },
};

#[rustfmt::skip]
const OPCODE_NAMES: [&str;256] = [
    // 0       1      2       3       4       5      6      7       8      9       A       B       C       D      E       F
    "BRK",  "ORA", "JAM",  "*SLO", "*NOP", "ORA", "ASL", "*SLO", "PHP", "ORA",  "ASL",  "*ANC", "*NOP", "ORA", "ASL",  "*SLO", // 0x0_
    "BPL",  "ORA", "JAM",  "*SLO", "*NOP", "ORA", "ASL", "*SLO", "CLC", "ORA",  "*NOP", "*SLO", "*NOP", "ORA", "ASL",  "*SLO", // 0x1_
    "JSR",  "AND", "JAM",  "*RLA", "BIT",  "AND", "ROL", "*RLA", "PLP", "AND",  "ROL",  "*ANC", "BIT",  "AND", "ROL",  "*RLA", // 0x2_
    "BMI",  "AND", "JAM",  "*RLA", "*NOP", "AND", "ROL", "*RLA", "SEC", "AND",  "*NOP", "*RLA", "*NOP", "AND", "ROL",  "*RLA", // 0x3_
    "RTI",  "EOR", "JAM",  "*SRE", "*NOP", "EOR", "LSR", "*SRE", "PHA", "EOR",  "LSR",  "*ALR", "JMP",  "EOR", "LSR",  "*SRE", // 0x4_
    "BVC",  "EOR", "JAM",  "*SRE", "*NOP", "EOR", "LSR", "*SRE", "CLI", "EOR",  "*NOP", "*SRE", "*NOP", "EOR", "LSR",  "*SRE", // 0x5_
    "RTS",  "ADC", "JAM",  "*RRA", "*NOP", "ADC", "ROR", "*RRA", "PLA", "ADC",  "ROR",  "*ARR", "JMP",  "ADC", "ROR",  "*RRA", // 0x6_
    "BVS",  "ADC", "JAM",  "*RRA", "*NOP", "ADC", "ROR", "*RRA", "SEI", "ADC",  "*NOP", "*RRA", "*NOP", "ADC", "ROR",  "*RRA", // 0x7_
    "*NOP", "STA", "*NOP", "*SAX", "STY",  "STA", "STX", "*SAX", "DEY", "*NOP", "TXA",  "*ANE", "STY",  "STA", "STX",  "*SAX", // 0x8_
    "BCC",  "STA", "JAM",  "*SHA", "STY",  "STA", "STX", "*SAX", "TYA", "STA",  "TXS",  "*TAS", "*SHY", "STA", "*SHX", "*SHA", // 0x9_
    "LDY",  "LDA", "LDX",  "*LAX", "LDY",  "LDA", "LDX", "*LAX", "TAY", "LDA",  "TAX",  "*LAX", "LDY",  "LDA", "LDX",  "*LAX", // 0xA_
    "BCS",  "LDA", "JAM",  "*LAX", "LDY",  "LDA", "LDX", "*LAX", "CLV", "LDA",  "TSX",  "*LAS", "LDY",  "LDA", "LDX",  "*LAX", // 0xB_
    "CPY",  "CMP", "*NOP", "*DCP", "CPY",  "CMP", "DEC", "*DCP", "INY", "CMP",  "DEX",  "*SBX", "CPY",  "CMP", "DEC",  "*DCP", // 0xC_
    "BNE",  "CMP", "JAM",  "*DCP", "*NOP", "CMP", "DEC", "*DCP", "CLD", "CMP",  "*NOP", "*DCP", "*NOP", "CMP", "DEC",  "*DCP", // 0xD_
    "CPX",  "SBC", "*NOP", "*ISB", "CPX",  "SBC", "INC", "*ISB", "INX", "SBC",  "NOP",  "*SBC", "CPX",  "SBC", "INC",  "*ISB", // 0xE_
    "BEQ",  "SBC", "JAM",  "*ISB", "*NOP", "SBC", "INC", "*ISB", "SED", "SBC",  "*NOP", "*ISB", "*NOP", "SBC", "INC",  "*ISB", // 0xF_
];

pub fn log_step(cpu: &Cpu, bus: &Bus) -> String {
    let regs = cpu.registers();
    let pc = regs.pc;

    let opcode = bus.peek_u8(pc);
    let instruction = &INSTRUCTIONS[opcode as usize];
    let op_len = instruction.mode.operand_len();

    let b1 = if op_len >= 1 {
        bus.peek_u8(pc.wrapping_add(1))
    } else {
        0
    };
    let b2 = if op_len >= 2 {
        bus.peek_u8(pc.wrapping_add(2))
    } else {
        0
    };

    let raw = match op_len {
        0 => format!("{:02X}", opcode),
        1 => format!("{:02X} {:02X}", opcode, b1),
        2 => format!("{:02X} {:02X} {:02X}", opcode, b1, b2),
        _ => unreachable!(),
    };

    let name = OPCODE_NAMES[opcode as usize];
    let operand = format_operand(bus, &regs, instruction.mode, pc, name, b1, b2);
    let mnem = if operand.is_empty() {
        name.to_string()
    } else {
        format!("{} {}", name, operand)
    };

    let is_illegal = name.starts_with('*');
    let (sep, mnem_width): (&str, usize) = if is_illegal { (" ", 33) } else { ("  ", 32) };

    format!(
        "{:04X}  {:<8}{sep}{mnem:<mnem_width$}A:{a:02X} X:{x:02X} Y:{y:02X} P:{p:02X} SP:{sp:02X} PPU:{ppu_line:>3},{ppu_dot:>3} CYC:{cycles}",
        pc,
        raw,
        sep = sep,
        mnem = mnem,
        mnem_width = mnem_width,
        a = regs.acc,
        x = regs.x,
        y = regs.y,
        p = regs.status,
        sp = regs.sp,
        ppu_line = bus.ppu().scanline(),
        ppu_dot = bus.ppu().dot(),
        cycles = regs.cycles
    )
}

fn format_operand(
    bus: &Bus,
    regs: &CpuRegisters,
    mode: AddressingMode,
    pc: u16,
    name: &str,
    b1: u8,
    b2: u8,
) -> String {
    let abs_addr = u16::from_le_bytes([b1, b2]);

    match mode {
        AddressingMode::Implied => String::new(),

        AddressingMode::Accumulator => "A".to_string(),

        AddressingMode::Immediate => format!("#${:02X}", b1),

        AddressingMode::ZeroPage => {
            let val = bus.peek_u8(b1 as u16);
            format!("${:02X} = {:02X}", b1, val)
        }

        AddressingMode::ZeroPageX => {
            let ptr = b1.wrapping_add(regs.x);
            let val = bus.peek_u8(ptr as u16);
            format!("${:02X},X @ {:02X} = {:02X}", b1, ptr, val)
        }

        AddressingMode::ZeroPageY => {
            let ptr = b1.wrapping_add(regs.y);
            let val = bus.peek_u8(ptr as u16);
            format!("${:02X},Y @ {:02X} = {:02X}", b1, ptr, val)
        }

        AddressingMode::Relative => {
            // La dirección resuelta es relativa al PC *después* del fetch (pc + 2)
            let offset = b1 as i8;
            let target = (pc.wrapping_add(2) as i32 + offset as i32) as u16;
            format!("${:04X}", target)
        }

        AddressingMode::Absolute => {
            // JMP y JSR solo muestran la dirección, sin el valor en memoria
            if matches!(name, "JMP" | "JSR") {
                format!("${:04X}", abs_addr)
            } else {
                let val = bus.peek_u8(abs_addr);
                format!("${:04X} = {:02X}", abs_addr, val)
            }
        }

        AddressingMode::AbsoluteX => {
            let effective = abs_addr.wrapping_add(regs.x as u16);
            let val = bus.peek_u8(effective);
            format!("${:04X},X @ {:04X} = {:02X}", abs_addr, effective, val)
        }

        AddressingMode::AbsoluteY => {
            let effective = abs_addr.wrapping_add(regs.y as u16);
            let val = bus.peek_u8(effective);
            format!("${:04X},Y @ {:04X} = {:02X}", abs_addr, effective, val)
        }

        AddressingMode::Indirect => {
            // Reproduce el bug del NMOS: high byte wrappea dentro de la misma página
            let lo = bus.peek_u8(abs_addr);
            let hi_addr = (abs_addr & 0xFF00) | u16::from(abs_addr.wrapping_add(1) as u8);
            let hi = bus.peek_u8(hi_addr);
            let target = u16::from_le_bytes([lo, hi]);
            format!("(${:04X}) = {:04X}", abs_addr, target)
        }

        AddressingMode::IndirectX => {
            let ptr = b1.wrapping_add(regs.x);
            let lo = bus.peek_u8(ptr as u16);
            let hi = bus.peek_u8(ptr.wrapping_add(1) as u16);
            let effective = u16::from_le_bytes([lo, hi]);
            let val = bus.peek_u8(effective);
            format!(
                "(${:02X},X) @ {:02X} = {:04X} = {:02X}",
                b1, ptr, effective, val
            )
        }

        AddressingMode::IndirectY => {
            let lo = bus.peek_u8(b1 as u16);
            let hi = bus.peek_u8(b1.wrapping_add(1) as u16);
            let base = u16::from_le_bytes([lo, hi]);
            let effective = base.wrapping_add(regs.y as u16);
            let val = bus.peek_u8(effective);
            format!(
                "(${:02X}),Y = {:04X} @ {:04X} = {:02X}",
                b1, base, effective, val
            )
        }
    }
}
