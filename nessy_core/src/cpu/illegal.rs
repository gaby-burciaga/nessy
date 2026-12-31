use super::*;

impl Cpu {
    pub(super) fn lax(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, page_crossed) = self.get_operand_address(bus, mode);

        if page_crossed {
            self.cycles += 1;
        }

        let value = bus.read_u8(addr);
        self.acc = value;
        self.x = value;

        self.set_zn(value);
    }

    pub(super) fn sax(&mut self, bus: &mut Bus, mode: AddressingMode) {
        // Does not add cycles on page crossing.
        let (addr, _) = self.get_operand_address(bus, mode);

        let value = self.acc & self.x;
        bus.write_u8(addr, value);
    }

    pub(super) fn dcp(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let value = bus.read_u8(addr).wrapping_sub(1);
        bus.write_u8(addr, value);

        self.compare(self.acc, value);
    }

    pub(super) fn isb(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let value = bus.read_u8(addr).wrapping_add(1);
        bus.write_u8(addr, value);
        self._adc(!value);
    }

    pub(super) fn slo(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let mut value = bus.read_u8(addr);

        let carry = value & (1 << 7) != 0;
        value <<= 1;

        bus.write_u8(addr, value);

        self.status.set(Status::C, carry);

        self.acc |= value;
        self.set_zn(self.acc);
    }

    /// ROL memory, then AND the result with A.
    pub(super) fn rla(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let value = bus.read_u8(addr);

        let (r, carry) = self._rol(value);
        bus.write_u8(addr, r);

        self.status.set(Status::C, carry);

        self.acc &= r;
        self.set_zn(self.acc);
    }

    /// LSR memory, then EOR the result with A.
    pub(super) fn sre(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let value = bus.read_u8(addr);
        let (result, carry) = self._lsr(value);

        bus.write_u8(addr, result);
        self.status.set(Status::C, carry);

        self.acc ^= result;
        self.set_zn(self.acc);
    }

    /// ROR memory, then ADC the result to A.
    pub(super) fn rra(&mut self, bus: &mut Bus, mode: AddressingMode) {
        let (addr, _) = self.get_operand_address(bus, mode);
        let value = bus.read_u8(addr);

        let (r, carry) = self._ror(value);
        bus.write_u8(addr, r);

        self.status.set(Status::C, carry);

        self._adc(r);
    }

    /// AND immediate, then copy N to C.
    pub(super) fn anc(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("ANC")
    }

    /// AND immediate, then LSR A.
    pub(super) fn alr(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("ALR")
    }

    /// AND immediate, then ROR A. C and V are set differently than in ROR.
    pub(super) fn arr(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("ARR")
    }

    /// X = (A & X) - immediate, without borrow. Sets flags like CMP.
    pub(super) fn sbx(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("SBX")
    }

    /// A, X and SP = memory & SP. Adds a cycle on page crossing.
    pub(super) fn las(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("LAS")
    }

    /// A = (A | magic) & X & immediate. Unstable.
    pub(super) fn ane(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        unimplemented!("ANE is an unstable opcode and is not implemented in this emulator.")
    }

    /// Store A & X & (high byte of the base address + 1). Unstable.
    pub(super) fn sha(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        unimplemented!("SHA is an unstable opcode and is not implemented in this emulator.")
    }

    /// Store X & (high byte of the base address + 1). Unstable.
    pub(super) fn shx(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        unimplemented!("SHX is an unstable opcode and is not implemented in this emulator.")
    }

    /// Store Y & (high byte of the base address + 1). Unstable.
    pub(super) fn shy(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        unimplemented!("SHY is an unstable opcode and is not implemented in this emulator.")
    }

    /// SP = A & X, then store SP & (high byte of the base address + 1). Unstable.
    pub(super) fn tas(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        unimplemented!("TAS is an unstable opcode and is not implemented in this emulator.")
    }

    /// Freezes the CPU until reset.
    pub(super) fn jam(&mut self, _bus: &mut Bus, _mode: AddressingMode) {
        todo!("Find a way to represent a jammed CPU state")
    }
}
