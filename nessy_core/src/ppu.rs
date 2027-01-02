use std::mem;

use crate::cartridge::ScreenMirrowing;

use super::bus::Rom;
use bitflags::bitflags;

const DOTS_PER_SCANLINE: u32 = 341;
const SCANLINES_PER_FRAME: u32 = 262;

pub const PPU_REGISTERS_START_ADDR: u16 = 0x2000;
pub const PPU_REGISTERS_END_ADDR: u16 = 0x4000;
pub const OAM_DMA_REG_ADDR: u16 = 0x4014;

pub const PPU_VRAM_START_ADDR: u16 = 0x2000;
pub const PPU_VRAM_END_ADDR: u16 = 0x3F00;
pub const PPU_PALETTE_START_ADDR: u16 = 0x3F00;
pub const PPU_PALETTE_END_ADDR: u16 = 0x4000;

pub const NAME_TABLE_SIZE: u16 = 0x0400;

const INIT_CTRL: Ctrl = Ctrl::from_bits_truncate(0x00);

/// RGB value of each of the 64 NES colors.
#[rustfmt::skip]
pub const NES_COLORS: [u32; 64] = [
    0x666666, 0x002A88, 0x1412A7, 0x3B00A4, 0x5C007E, 0x6E0040, 0x6C0600, 0x561D00,
    0x333500, 0x0B4800, 0x005200, 0x004F08, 0x00404D, 0x000000, 0x000000, 0x000000,
    0xADADAD, 0x155FD9, 0x4240FF, 0x7527FE, 0xA01ACC, 0xB71E7B, 0xB53120, 0x994E00,
    0x6B6D00, 0x388700, 0x0C9300, 0x008F32, 0x007C8D, 0x000000, 0x000000, 0x000000,
    0xFFFEFF, 0x64B0FF, 0x9290FF, 0xC676FF, 0xF36AFF, 0xFE6ECC, 0xFE8170, 0xEA9E22,
    0xBCBE00, 0x88D800, 0x5CE430, 0x45E082, 0x48CDDE, 0x4F4F4F, 0x000000, 0x000000,
    0xFFFEFF, 0xC0DFFF, 0xD3D2FF, 0xE8C8FF, 0xFBC2FF, 0xFEC4EA, 0xFECCC5, 0xF7D8A5,
    0xE4E594, 0xCFEF96, 0xBDF4AB, 0xB3F3CC, 0xB5EBF2, 0xB8B8B8, 0x000000, 0x000000,
];

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ppu {
    dot: u16,
    scanline: u16,
    vblank: bool,
    ctrl: Ctrl,
    nmi_pending: bool,
    addr: u16,
    second_write: bool,
    vram: [u8; 4096],
    palette: [u8; 32],
    oam: [u8; 256],
    chr_rom: Rom,
    internal_data_buffer: u8,
    screen_mirrowing: ScreenMirrowing,
}

bitflags! {
    #[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct Ctrl: u8 {
        const N1 = 1 << 0;
        const N2 = 1 << 1;
        const I = 1 << 2;
        const S = 1 << 3;
        const B = 1 << 4;
        const H = 1 << 5;
        const P = 1 << 6;
        const V = 1 << 7;
    }
}

#[repr(u8)]
pub enum PpuReg {
    Ctrl = 0,
    Mask = 1,
    Status = 2,
    OAMAddr = 3,
    OAMData = 4,
    Scroll = 5,
    Addr = 6,
    Data = 7,
}

impl Default for Ppu {
    fn default() -> Self {
        let chr_rom = Rom::new(Box::new([]));
        Ppu::new(chr_rom, ScreenMirrowing::Vertical)
    }
}

impl Ppu {
    pub fn new(chr_rom: Rom, screen_mirrowing: ScreenMirrowing) -> Self {
        Ppu {
            dot: 0,
            scanline: 0,
            vblank: false,
            ctrl: INIT_CTRL,
            nmi_pending: false,
            addr: 0,
            second_write: false,
            vram: [0; 4096],
            palette: [0; 32],
            oam: [0; 256],
            chr_rom,
            internal_data_buffer: 0,
            screen_mirrowing,
        }
    }

    pub fn reset(&mut self) {
        self.dot = 0;
        self.scanline = 0;
        self.vblank = false;
        self.ctrl = INIT_CTRL;
        self.nmi_pending = false;
        self.addr = 0;
        self.second_write = false;
    }

    pub fn tick(&mut self) {
        self.dot += 1;

        if self.dot >= DOTS_PER_SCANLINE as u16 {
            self.dot = 0;
            self.scanline += 1;
        }

        if self.scanline >= SCANLINES_PER_FRAME as u16 {
            self.scanline = 0;
        }

        match (self.scanline, self.dot) {
            (241, 1) => {
                self.vblank = true;

                if self.vblank_nmi_enable() {
                    self.nmi_pending = true;
                }
            }
            (261, 1) => {
                self.vblank = false;
            }
            _ => {}
        }
    }

    fn vblank_nmi_enable(&self) -> bool {
        self.ctrl.contains(Ctrl::V)
    }

    pub fn dot(&self) -> u16 {
        self.dot
    }

    pub fn scanline(&self) -> u16 {
        self.scanline
    }

    pub fn peek_status(&self) -> u8 {
        if self.vblank { 0x80 } else { 0x00 }
    }

    pub fn read_status(&mut self) -> u8 {
        let status = self.peek_status();
        self.vblank = false;
        self.second_write = false;
        status
    }

    pub fn write_ctrl(&mut self, value: u8) {
        self.ctrl = Ctrl::from_bits_truncate(value);
    }

    pub fn take_nmi(&mut self) -> bool {
        let nmi = self.nmi_pending;
        self.nmi_pending = false;
        nmi
    }

    pub fn write_addr(&mut self, value: u8) {
        if !self.second_write {
            self.addr = (self.addr & 0x00FF) | (((value & 0x3F) as u16) << 8);
        } else {
            self.addr &= 0xFF00;
            self.addr |= value as u16;
        }

        self.second_write = !self.second_write;
    }

    pub fn write_data(&mut self, value: u8) {
        let addr = self.addr;
        self.inc_vram_addr();

        match addr {
            PPU_VRAM_START_ADDR..PPU_VRAM_END_ADDR => {
                let index = self.mirror_vram_addr(addr);
                self.vram[index as usize] = value;
            }
            PPU_PALETTE_START_ADDR..PPU_PALETTE_END_ADDR => {
                self.palette[palette_index(addr)] = value
            }
            _ => {}
        }
    }

    pub fn read_data(&mut self) -> u8 {
        let addr = self.addr;
        self.inc_vram_addr();

        match addr {
            0..0x2000 => {
                let data = self.chr_rom_read_u8(addr);
                mem::replace(&mut self.internal_data_buffer, data)
            }
            PPU_VRAM_START_ADDR..PPU_VRAM_END_ADDR => {
                let mirrored_addr = self.mirror_vram_addr(addr);
                mem::replace(
                    &mut self.internal_data_buffer,
                    self.vram[mirrored_addr as usize],
                )
            }
            // Palette reads are immediate. The buffer gets the VRAM byte underneath.
            PPU_PALETTE_START_ADDR.. => {
                self.internal_data_buffer = self.vram[self.mirror_vram_addr(addr) as usize];
                self.palette[palette_index(addr)]
            }
        }
    }

    fn mirror_vram_addr(&self, addr: u16) -> u16 {
        let mirrored_addr = addr & 0x2FFF;
        let vram_index = mirrored_addr - PPU_VRAM_START_ADDR;
        let name_table = vram_index / NAME_TABLE_SIZE;

        match (&self.screen_mirrowing, name_table) {
            (ScreenMirrowing::Vertical, 2)
            | (ScreenMirrowing::Vertical, 3)
            | (ScreenMirrowing::Horizontal, 3) => vram_index - NAME_TABLE_SIZE * 2,
            (ScreenMirrowing::Horizontal, 2) | (ScreenMirrowing::Horizontal, 1) => {
                vram_index - NAME_TABLE_SIZE
            }
            _ => vram_index,
        }
    }

    fn chr_rom_read_u8(&self, _addr: u16) -> u8 {
        self.chr_rom.read_u8(_addr % self.chr_rom.len() as u16)
    }

    fn inc_vram_addr(&mut self) {
        let step = self.ctrl_addr_step();
        self.addr = (self.addr + step) & 0x3FFF;
    }

    pub fn vram(&self) -> &[u8] {
        &self.vram
    }

    pub fn background_pixel(&self, chr: &[u8], x: usize, y: usize) -> u8 {
        let col = x / 8;
        let row = y / 8;

        let tile_index = self.vram[row * 32 + col] as usize;
        let table = self.background_table_addr() as usize;
        let start = table + tile_index * 16;

        tile_pixel(&chr[start..start + 16], x % 8, y % 8)
    }

    fn background_table_addr(&self) -> u16 {
        if self.ctrl.contains(Ctrl::B) {
            0x1000
        } else {
            0
        }
    }

    /// Returns which of the 4 background palettes a tile uses.
    pub fn background_palette(&self, col: usize, row: usize) -> u8 {
        let attribute = self.vram[0x3C0 + (row / 4) * 8 + (col / 4)];
        let shift = (row % 4) / 2 * 4 + (col % 4) / 2 * 2;
        (attribute >> shift) & 0b11
    }

    /// Returns the NES color (0 to 63) of a background pixel.
    pub fn background_color(&self, x: usize, y: usize) -> u8 {
        let pixel = self.background_pixel(&self.chr_rom, x, y);
        let index = if pixel == 0 {
            0 // el 0 siempre es el color de fondo: el cielo
        } else {
            let palette = self.background_palette(x / 8, y / 8);
            palette * 4 + pixel
        };
        self.palette[index as usize] & 0x3F
    }

    pub fn write_oam(&mut self, index: u8, value: u8) {
        self.oam[index as usize] = value;
    }

    pub fn oam(&self) -> &[u8] {
        &self.oam
    }

    fn ctrl_addr_step(&self) -> u16 {
        if self.ctrl.contains(Ctrl::I) { 32 } else { 1 }
    }
}

/// Returns the value (0 to 3) of a pixel in a 16-byte tile.
fn tile_pixel(tile: &[u8], x: usize, y: usize) -> u8 {
    let low = (tile[y] >> (7 - x)) & 1;
    let high = (tile[y + 8] >> (7 - x)) & 1;
    (high << 1) | low
}

/// Returns the palette position of an address. $3F10, $3F14, $3F18 and $3F1C
/// are mirrors of $3F00, $3F04, $3F08 and $3F0C.
fn palette_index(addr: u16) -> usize {
    let index = (addr & 0x1F) as usize;
    if index >= 16 && index % 4 == 0 {
        index - 16
    } else {
        index
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DOTS_PER_FRAME: u32 = DOTS_PER_SCANLINE * SCANLINES_PER_FRAME;

    /// Returns (scanline, dot) after ticking a new PPU `ticks` times.
    fn position_after(ticks: u32) -> (u16, u16) {
        let mut ppu = Ppu::default();
        for _ in 0..ticks {
            ppu.tick();
        }
        (ppu.scanline(), ppu.dot())
    }

    #[test]
    fn starts_at_the_origin() {
        assert_eq!(position_after(0), (0, 0));
    }

    #[test]
    fn each_tick_advances_one_dot() {
        assert_eq!(position_after(1), (0, 1));
        // The 7 CPU cycles of a reset, as in the first line of nestest.log.
        assert_eq!(position_after(7 * 3), (0, 21));
    }

    #[test]
    fn dot_340_is_the_last_of_a_scanline() {
        assert_eq!(position_after(DOTS_PER_SCANLINE - 1), (0, 340));
        assert_eq!(position_after(DOTS_PER_SCANLINE), (1, 0));
        assert_eq!(position_after(DOTS_PER_SCANLINE + 1), (1, 1));
    }

    /// nestest ends at scanline 233, so it never reaches the end of a frame.
    #[test]
    fn scanline_261_is_the_last_of_a_frame() {
        assert_eq!(position_after(DOTS_PER_FRAME - DOTS_PER_SCANLINE), (261, 0));
        assert_eq!(position_after(DOTS_PER_FRAME - 1), (261, 340));
        assert_eq!(position_after(DOTS_PER_FRAME), (0, 0));
        assert_eq!(position_after(DOTS_PER_FRAME + 1), (0, 1));
    }

    #[test]
    fn reading_the_status_clears_vblank() {
        let mut ppu = Ppu::default();
        for _ in 0..241 * DOTS_PER_SCANLINE + 1 {
            ppu.tick();
        }

        assert_eq!(ppu.peek_status(), 0x80); // mirar no la apaga
        assert_eq!(ppu.read_status(), 0x80); // la primera lectura la ve
        assert_eq!(ppu.read_status(), 0x00); // y ya quedó apagada
    }

    #[test]
    fn vblank_requests_an_nmi_only_when_enabled() {
        for (ctrl, expected) in [(0x00, false), (0x80, true)] {
            let mut ppu = Ppu::default();
            ppu.write_ctrl(ctrl);
            for _ in 0..241 * DOTS_PER_SCANLINE + 1 {
                ppu.tick();
            }

            assert_eq!(ppu.take_nmi(), expected);
            assert!(!ppu.take_nmi()); // solo se entrega una vez
        }
    }

    #[test]
    fn the_address_is_written_high_byte_first() {
        let mut ppu = Ppu::default();
        ppu.write_addr(0x21);
        ppu.write_addr(0x08);
        assert_eq!(ppu.addr, 0x2108);

        // Leer el estado reinicia el turno: lo siguiente vuelve a ser el byte alto.
        ppu.write_addr(0x3F);
        ppu.read_status();
        ppu.write_addr(0x20);
        ppu.write_addr(0x00);
        assert_eq!(ppu.addr, 0x2000);
    }

    #[test]
    fn data_is_written_to_vram_and_advances_the_address() {
        let mut ppu = Ppu::default();
        ppu.write_addr(0x20);
        ppu.write_addr(0x00);
        ppu.write_data(0xAA);
        ppu.write_data(0xBB);
        assert_eq!(ppu.vram[0..2], [0xAA, 0xBB]);

        ppu.write_ctrl(0x04); // ahora avanza de 32 en 32
        ppu.write_data(0xCC);
        ppu.write_data(0xDD);
        assert_eq!(ppu.vram[2], 0xCC);
        assert_eq!(ppu.vram[34], 0xDD);
    }

    #[test]
    fn palette_reads_are_immediate_and_buffer_the_vram_underneath() {
        let mut ppu = Ppu::default();
        ppu.vram[0x0701] = 0xAA; // $3F01 & $07FF
        ppu.palette[1] = 0x16;
        ppu.addr = 0x3F01;

        assert_eq!(ppu.read_data(), 0x16);
        assert_eq!(ppu.internal_data_buffer, 0xAA);
    }

    #[test]
    fn every_address_can_be_read() {
        let mut ppu = Ppu::new(
            Rom::new(vec![0; 0x2000].into_boxed_slice()),
            ScreenMirrowing::Vertical,
        );
        for _ in 0..0x4000 {
            ppu.read_data();
        }
        assert_eq!(ppu.addr, 0); // dio la vuelta completa
    }

    /// Each mode with the VRAM position where its 4 nametables start.
    const MIRRORINGS: [(ScreenMirrowing, [usize; 4]); 3] = [
        (ScreenMirrowing::Vertical, [0x000, 0x400, 0x000, 0x400]),
        (ScreenMirrowing::Horizontal, [0x000, 0x000, 0x400, 0x400]),
        (ScreenMirrowing::FourScreen, [0x000, 0x400, 0x800, 0xC00]),
    ];

    #[test]
    fn writes_follow_the_mirroring() {
        for (mirrowing, starts) in MIRRORINGS {
            for (table, start) in starts.into_iter().enumerate() {
                let mut ppu = Ppu::new(Rom::default(), mirrowing.clone());
                ppu.addr = 0x2000 + table as u16 * NAME_TABLE_SIZE + 5;
                ppu.write_data(0xAA);

                let written: Vec<usize> = (0..ppu.vram.len())
                    .filter(|&index| ppu.vram[index] != 0)
                    .collect();
                assert_eq!(written, [start + 5], "{mirrowing:?}, nametable {table}");
            }
        }
    }

    #[test]
    fn reads_follow_the_mirroring() {
        for (mirrowing, starts) in MIRRORINGS {
            for (table, start) in starts.into_iter().enumerate() {
                let mut ppu = Ppu::new(Rom::default(), mirrowing.clone());
                ppu.vram[start + 5] = 0xAA;
                ppu.addr = 0x2000 + table as u16 * NAME_TABLE_SIZE + 5;

                ppu.read_data(); // la primera lectura solo llena el buffer
                assert_eq!(ppu.read_data(), 0xAA, "{mirrowing:?}, nametable {table}");
            }
        }
    }

    /// $3000-$3EFF mirrors $2000-$2EFF.
    #[test]
    fn addresses_from_3000_mirror_the_nametables() {
        for (mirrowing, _) in MIRRORINGS {
            let ppu = Ppu::new(Rom::default(), mirrowing);
            for addr in 0x3000..PPU_VRAM_END_ADDR {
                assert_eq!(
                    ppu.mirror_vram_addr(addr),
                    ppu.mirror_vram_addr(addr - 0x1000)
                );
            }
        }
    }

    #[test]
    fn a_tile_pixel_combines_both_bit_planes() {
        let mut tile = [0; 16];
        tile[0] = 0b0101_0000;
        tile[8] = 0b0011_0000;

        let row = [0, 1, 2, 3, 4].map(|x| tile_pixel(&tile, x, 0));
        assert_eq!(row, [0, 1, 2, 3, 0]);
    }

    #[test]
    fn each_attribute_byte_covers_four_corners() {
        let mut ppu = Ppu::default();
        ppu.vram[0x3C0] = 0b11_10_01_00;
        ppu.vram[0x3C0 + 9] = 0b00_00_00_10; // segunda fila, segundo bloque

        assert_eq!(ppu.background_palette(0, 0), 0);
        assert_eq!(ppu.background_palette(2, 0), 1);
        assert_eq!(ppu.background_palette(0, 2), 2);
        assert_eq!(ppu.background_palette(3, 3), 3);
        assert_eq!(ppu.background_palette(4, 4), 2);
    }
}
