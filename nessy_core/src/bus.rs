use std::ops::Deref;

use crate::{
    cartridge::Cartridge,
    ppu::{OAM_DMA_REG_ADDR, PPU_REGISTERS_END_ADDR, PPU_REGISTERS_START_ADDR, Ppu, PpuReg},
};

// FIX: SRAM should not be on the bus.

/// 2KiB of RAM.
pub const RAM_MEMORY_SIZE: usize = 2048;

pub const RAM_MEMORY_START: u16 = 0x0000;
pub const RAM_MEMORY_END: u16 = 0x2000;

pub const SRAM_MEMORY_START: u16 = 0x4020;
pub const SRAM_MEMORY_END: u16 = 0x8000;
pub const SRAM_MEMORY_SIZE: usize = (SRAM_MEMORY_END - SRAM_MEMORY_START) as usize;

pub const PRG_ROM_START: u16 = 0x8000;
pub const PRG_ROM_END: u16 = 0xFFFF;

pub const RESET_VECTOR_ADDR: u16 = 0xFFFC;
pub const INTERRUPT_VECTOR_ADDR: u16 = 0xFFFE;
pub const NMI_VECTOR_ADDR: u16 = 0xFFFA;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bus {
    ram: Ram,
    sram: [u8; SRAM_MEMORY_SIZE],
    prg_rom: Rom,
    ppu_registers: [u8; 8],
    ppu: Ppu,
}

// TODO: Use proper logging instead of eprintln!

impl Bus {
    pub fn new(cartridge: Cartridge) -> Self {
        Bus {
            ram: Ram::default(),
            sram: [0; SRAM_MEMORY_SIZE],
            ppu_registers: [0; 8],
            prg_rom: cartridge.prg_rom,
            ppu: Ppu::new(cartridge.chr_rom, cartridge.screen_mirrowing),
        }
    }

    #[cfg(test)]
    pub fn load_test_rom(&mut self) {
        self.write_u16(RESET_VECTOR_ADDR, 0x8000);
    }

    pub fn peek_u8(&self, addr: u16) -> u8 {
        match addr {
            RAM_MEMORY_START..RAM_MEMORY_END => self.ram.read_u8(addr),

            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR
                if is_ppu_reg(addr, PpuReg::Status) =>
            {
                self.ppu.peek_status()
            }
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR => {
                // Stub: Returns the registers without any real side effects
                // TODO: Implement PPU register reading.
                let reg_index = (addr - PPU_REGISTERS_START_ADDR) % 8;
                self.ppu_registers[reg_index as usize]
            }
            SRAM_MEMORY_START..SRAM_MEMORY_END => self.sram[(addr - SRAM_MEMORY_START) as usize],
            PRG_ROM_START..=PRG_ROM_END => self.prg_rom_read_u8(addr.wrapping_sub(PRG_ROM_START)),
            _ => {
                #[cfg(debug_assertions)]
                {
                    eprintln!("Warning: Ingoring memory access at: {:#06X}", addr);
                }
                0
            }
        }
    }

    fn prg_rom_read_u8(&self, addr: u16) -> u8 {
        self.prg_rom.read_u8(addr % self.prg_rom.len() as u16)
    }

    pub fn read_u8(&mut self, addr: u16) -> u8 {
        match addr {
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR
                if is_ppu_reg(addr, PpuReg::Status) =>
            {
                self.ppu.read_status()
            }
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR if is_ppu_reg(addr, PpuReg::Data) => {
                self.ppu.read_data()
            }
            _ => self.peek_u8(addr),
        }
    }

    pub fn write_u8(&mut self, addr: u16, value: u8) {
        match addr {
            RAM_MEMORY_START..RAM_MEMORY_END => self.ram.write_u8(addr, value),
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR if is_ppu_reg(addr, PpuReg::Ctrl) => {
                self.ppu.write_ctrl(value)
            }
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR if is_ppu_reg(addr, PpuReg::Addr) => {
                self.ppu.write_addr(value)
            }
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR if is_ppu_reg(addr, PpuReg::Data) => {
                self.ppu.write_data(value)
            }
            PPU_REGISTERS_START_ADDR..PPU_REGISTERS_END_ADDR => {
                // Stub: Writes to the registers without any real side effects
                // TODO: Implement PPU register writing.
                let reg_index = (addr - PPU_REGISTERS_START_ADDR) % 8;
                self.ppu_registers[reg_index as usize] = value;
            }
            SRAM_MEMORY_START..SRAM_MEMORY_END => {
                self.sram[(addr - SRAM_MEMORY_START) as usize] = value;
            }
            PRG_ROM_START..=PRG_ROM_END => {
                #[cfg(debug_assertions)]
                {
                    eprintln!("Warning: Attempt to write to PRG ROM at: {:#06X}", addr);
                }
            }
            OAM_DMA_REG_ADDR => self.oam_dma(value),
            _ => {
                #[cfg(debug_assertions)]
                {
                    eprintln!("Warning: Ingoring memory write-access at: {:#06X}", addr);
                }
            }
        }
    }

    pub fn read_u16(&mut self, addr: u16) -> u16 {
        let lo = self.read_u8(addr);
        let hi = self.read_u8(addr.wrapping_add(1));
        u16::from_le_bytes([lo, hi])
    }

    pub fn write_u16(&mut self, addr: u16, value: u16) {
        let [lo, hi] = value.to_le_bytes();
        self.write_u8(addr, lo);
        self.write_u8(addr.wrapping_add(1), hi);
    }

    pub fn tick(&mut self, cpu_cycles: u64) {
        let ppu_cycles = cpu_cycles * 3;

        for _ in 0..ppu_cycles {
            self.ppu.tick();
        }
    }

    pub fn ppu(&self) -> &Ppu {
        &self.ppu
    }

    pub fn ppu_mut(&mut self) -> &mut Ppu {
        &mut self.ppu
    }

    pub fn background_color(&self, x: usize, y: usize) -> u8 {
        self.ppu.background_color(x, y)
    }

    /// Copies a 256-byte page of CPU memory to the sprite memory.
    pub fn oam_dma(&mut self, page: u8) {
        for index in 0..=255 {
            let addr = u16::from_be_bytes([page, index]);
            let value = self.peek_u8(addr);
            self.ppu.write_oam(index, value);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ram {
    data: [u8; RAM_MEMORY_SIZE],
}

impl Ram {
    fn read_u8<Addr: Into<WrapRamAddr>>(&self, addr: Addr) -> u8 {
        self.data[addr.into().0 as usize]
    }

    fn write_u8<Addr: Into<WrapRamAddr>>(&mut self, addr: Addr, value: u8) {
        self.data[addr.into().0 as usize] = value;
    }
}

impl Default for Ram {
    fn default() -> Self {
        Ram {
            data: [0; RAM_MEMORY_SIZE],
        }
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Rom {
    data: Box<[u8]>,
}

impl Rom {
    pub fn new(data: Box<[u8]>) -> Self {
        Rom { data }
    }

    pub fn read_u8(&self, addr: u16) -> u8 {
        let index = addr as usize;
        self.data.get(index).copied().unwrap_or(0)
    }

    pub fn len(&self) -> usize {
        self.data.len()
    }
}

impl Deref for Rom {
    type Target = [u8];
    fn deref(&self) -> &Self::Target {
        &self.data
    }
}

fn is_ppu_reg(addr: u16, reg: PpuReg) -> bool {
    (addr % 8) as u8 == reg as u8
}

/// Wraps a 16-bit address to the RAM size (2KiB).
/// Altough RAM is only 2KiB, the bus maps up to 8KiB, so we need to wrap around 0x07FF by mirrowing.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct WrapRamAddr(u16);

impl WrapRamAddr {
    fn new(addr: u16) -> Self {
        WrapRamAddr(addr & 0x07FF)
    }
}

impl From<u16> for WrapRamAddr {
    fn from(addr: u16) -> Self {
        WrapRamAddr::new(addr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Returns a bus with an empty cartridge: 1 PRG bank and 1 CHR bank.
    fn empty_bus() -> Bus {
        let mut rom = vec![0; 16 + 16 * 1024 + 8 * 1024];
        rom[..4].copy_from_slice(b"NES\x1A");
        rom[4] = 1;
        rom[5] = 1;
        Bus::new(Cartridge::from_raw(&rom).unwrap())
    }

    #[test]
    fn oam_dma_copies_a_whole_page() {
        let mut bus = empty_bus();
        bus.write_u8(0x0200, 0xAA);
        bus.write_u8(0x02FF, 0xBB);
        bus.write_u8(0x4014, 0x02);

        assert_eq!(bus.ppu().oam()[0], 0xAA);
        assert_eq!(bus.ppu().oam()[255], 0xBB);
    }
}
