use super::*;

impl Cpu {
    pub fn lax(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, page_crossed) = self.get_operand_address(bus, mode);

        if page_crossed {
            self.cycles += 1;
        }

        let value = bus.read_u8(addr);
        self.acc = value;
        self.x = value;

        self.set_zn(value);
    }

    pub fn sax(&mut self, bus: &mut Bus, mode: AddressingMode) {
        // Does not add cycles on page crossing.
        let (addr, _) = self.get_operand_address(bus, mode);

        let value = self.acc & self.x;
        bus.write_u8(addr, value);
    }
}
