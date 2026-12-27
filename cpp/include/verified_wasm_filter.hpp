// Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
// Licensed under the Apache License, Version 2.0.
// Author: Benjamin Stanley Frohman (ORCID: 0009-0006-7068-3718)
//
// Zero-allocation, fixed-stack C++17 reference implementation matching
// VerifiedWasmFilter (Lean 4) byte-for-byte.

#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace verified_wasm_filter {

static constexpr std::size_t kDefaultMaxStack = 64;
static constexpr std::array<uint8_t, 4> kWireMagic = {0x00, 0x61, 0x73, 0x6D};
static constexpr std::array<uint8_t, 4> kWireVersion = {0x01, 0x00, 0x00, 0x00};

enum class ValType : uint8_t {
  U32 = 0,
  Bool = 1,
};

struct Val {
  ValType type = ValType::U32;
  uint32_t u32 = 0;
  bool b = false;

  static Val make_u32(uint32_t v) { return Val{ValType::U32, v, false}; }
  static Val make_bool(bool v) { return Val{ValType::Bool, 0, v}; }
};

enum class Opcode : uint8_t {
  PushConst = 0x01,
  LoadField = 0x02,
  Add = 0x10,
  Sub = 0x11,
  Eq = 0x20,
  Lt = 0x21,
  Le = 0x22,
  Band = 0x30,
  Bor = 0x31,
  Bnot = 0x32,
  Dup = 0x40,
  Drop = 0x41,
  BrIf = 0x50,
  RetAccept = 0x60,
  RetReject = 0x61,
};

struct Instr {
  Opcode op = Opcode::RetReject;
  uint32_t imm32 = 0;
  uint16_t imm16 = 0;
  uint8_t imm8 = 0;

  static Instr push_const(uint32_t v) { return Instr{Opcode::PushConst, v, 0, 0}; }
  static Instr load_field(uint8_t idx) { return Instr{Opcode::LoadField, 0, 0, idx}; }
  static Instr br_if(uint16_t delta) { return Instr{Opcode::BrIf, 0, delta, 0}; }
  static Instr simple(Opcode op) { return Instr{op, 0, 0, 0}; }

  bool operator==(const Instr& o) const {
    return op == o.op && imm32 == o.imm32 && imm16 == o.imm16 && imm8 == o.imm8;
  }
};

struct WireProgram {
  uint8_t num_fields = 0;
  std::vector<Instr> code;

  bool operator==(const WireProgram& o) const {
    return num_fields == o.num_fields && code == o.code;
  }
};

enum class ParseError : uint8_t {
  None = 0,
  HeaderTooShort,
  BadMagic,
  BadVersion,
  UnknownOpcode,
  Truncated,
  TrailingBytes,
};

struct DecodeResult {
  ParseError error = ParseError::None;
  uint8_t bad_opcode = 0;
  WireProgram program;

  bool ok() const { return error == ParseError::None; }
};

enum class Verdict : uint8_t {
  Accept = 0,
  Reject = 1,
};

enum class TrapReason : uint8_t {
  None = 0,
  PcOutOfBounds,
  StackUnderflow,
  StackOverflow,
  TypeError,
  FieldOutOfBounds,
  JumpOutOfBounds,
  OutOfFuel,
};

struct ExecResult {
  TrapReason trap = TrapReason::None;
  Verdict verdict = Verdict::Reject;

  bool ok() const { return trap == TrapReason::None; }
};

inline std::vector<uint8_t> encode_program(const WireProgram& p) {
  std::vector<uint8_t> out;
  out.reserve(11 + p.code.size() * 2);
  for (uint8_t b : kWireMagic) out.push_back(b);
  for (uint8_t b : kWireVersion) out.push_back(b);
  out.push_back(p.num_fields);
  uint16_t count = static_cast<uint16_t>(p.code.size());
  out.push_back(static_cast<uint8_t>(count & 0xFF));
  out.push_back(static_cast<uint8_t>((count >> 8) & 0xFF));
  for (const auto& ins : p.code) {
    out.push_back(static_cast<uint8_t>(ins.op));
    switch (ins.op) {
      case Opcode::PushConst:
        out.push_back(static_cast<uint8_t>(ins.imm32 & 0xFF));
        out.push_back(static_cast<uint8_t>((ins.imm32 >> 8) & 0xFF));
        out.push_back(static_cast<uint8_t>((ins.imm32 >> 16) & 0xFF));
        out.push_back(static_cast<uint8_t>((ins.imm32 >> 24) & 0xFF));
        break;
      case Opcode::LoadField:
        out.push_back(ins.imm8);
        break;
      case Opcode::BrIf:
        out.push_back(static_cast<uint8_t>(ins.imm16 & 0xFF));
        out.push_back(static_cast<uint8_t>((ins.imm16 >> 8) & 0xFF));
        break;
      default:
        break;
    }
  }
  return out;
}

inline DecodeResult decode_program(const uint8_t* data, std::size_t len) {
  DecodeResult res;
  if (len < 11) {
    res.error = ParseError::HeaderTooShort;
    return res;
  }
  for (std::size_t i = 0; i < 4; ++i) {
    if (data[i] != kWireMagic[i]) {
      res.error = ParseError::BadMagic;
      return res;
    }
  }
  for (std::size_t i = 0; i < 4; ++i) {
    if (data[4 + i] != kWireVersion[i]) {
      res.error = ParseError::BadVersion;
      return res;
    }
  }
  res.program.num_fields = data[8];
  const std::size_t count =
      static_cast<std::size_t>(data[9]) + 256u * static_cast<std::size_t>(data[10]);
  std::size_t pos = 11;
  res.program.code.reserve(count);
  for (std::size_t i = 0; i < count; ++i) {
    if (pos >= len) {
      res.error = ParseError::Truncated;
      return res;
    }
    const uint8_t op = data[pos++];
    switch (op) {
      case 0x01: {
        if (pos + 4 > len) {
          res.error = ParseError::Truncated;
          return res;
        }
        uint32_t v = static_cast<uint32_t>(data[pos]) |
                     (static_cast<uint32_t>(data[pos + 1]) << 8) |
                     (static_cast<uint32_t>(data[pos + 2]) << 16) |
                     (static_cast<uint32_t>(data[pos + 3]) << 24);
        pos += 4;
        res.program.code.push_back(Instr::push_const(v));
        break;
      }
      case 0x02: {
        if (pos + 1 > len) {
          res.error = ParseError::Truncated;
          return res;
        }
        res.program.code.push_back(Instr::load_field(data[pos++]));
        break;
      }
      case 0x10: res.program.code.push_back(Instr::simple(Opcode::Add)); break;
      case 0x11: res.program.code.push_back(Instr::simple(Opcode::Sub)); break;
      case 0x20: res.program.code.push_back(Instr::simple(Opcode::Eq)); break;
      case 0x21: res.program.code.push_back(Instr::simple(Opcode::Lt)); break;
      case 0x22: res.program.code.push_back(Instr::simple(Opcode::Le)); break;
      case 0x30: res.program.code.push_back(Instr::simple(Opcode::Band)); break;
      case 0x31: res.program.code.push_back(Instr::simple(Opcode::Bor)); break;
      case 0x32: res.program.code.push_back(Instr::simple(Opcode::Bnot)); break;
      case 0x40: res.program.code.push_back(Instr::simple(Opcode::Dup)); break;
      case 0x41: res.program.code.push_back(Instr::simple(Opcode::Drop)); break;
      case 0x50: {
        if (pos + 2 > len) {
          res.error = ParseError::Truncated;
          return res;
        }
        uint16_t d = static_cast<uint16_t>(data[pos]) |
                     static_cast<uint16_t>(static_cast<uint16_t>(data[pos + 1]) << 8);
        pos += 2;
        res.program.code.push_back(Instr::br_if(d));
        break;
      }
      case 0x60: res.program.code.push_back(Instr::simple(Opcode::RetAccept)); break;
      case 0x61: res.program.code.push_back(Instr::simple(Opcode::RetReject)); break;
      default:
        res.error = ParseError::UnknownOpcode;
        res.bad_opcode = op;
        return res;
    }
  }
  if (pos != len) {
    res.error = ParseError::TrailingBytes;
    return res;
  }
  return res;
}

inline bool validate_program(std::size_t num_fields, std::size_t max_stack,
                             const std::vector<Instr>& code) {
  if (code.empty()) return false;
  using StackType = std::vector<ValType>;  // back() is top of stack
  std::vector<std::optional<StackType>> tbl(code.size(), std::nullopt);
  tbl[0] = StackType{};

  auto merge = [&](std::size_t idx, const StackType& st) -> bool {
    if (idx >= tbl.size()) return false;
    if (!tbl[idx].has_value()) {
      tbl[idx] = st;
      return true;
    }
    return *tbl[idx] == st;
  };

  for (std::size_t pc = 0; pc < code.size(); ++pc) {
    if (!tbl[pc].has_value()) continue;
    StackType st = *tbl[pc];
    if (st.size() > max_stack) return false;
    const Instr& ins = code[pc];
    switch (ins.op) {
      case Opcode::PushConst:
        if (st.size() + 1 > max_stack) return false;
        st.push_back(ValType::U32);
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::LoadField:
        if (static_cast<std::size_t>(ins.imm8) >= num_fields) return false;
        if (st.size() + 1 > max_stack) return false;
        st.push_back(ValType::U32);
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Add:
      case Opcode::Sub:
        if (st.size() < 2 || st[st.size() - 1] != ValType::U32 ||
            st[st.size() - 2] != ValType::U32)
          return false;
        st.pop_back();
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Eq:
      case Opcode::Lt:
      case Opcode::Le:
        if (st.size() < 2 || st[st.size() - 1] != ValType::U32 ||
            st[st.size() - 2] != ValType::U32)
          return false;
        st.pop_back();
        st.back() = ValType::Bool;
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Band:
      case Opcode::Bor:
        if (st.size() < 2 || st[st.size() - 1] != ValType::Bool ||
            st[st.size() - 2] != ValType::Bool)
          return false;
        st.pop_back();
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Bnot:
        if (st.empty() || st.back() != ValType::Bool) return false;
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Dup:
        if (st.empty() || st.size() + 1 > max_stack) return false;
        st.push_back(st.back());
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::Drop:
        if (st.empty()) return false;
        st.pop_back();
        if (pc + 1 >= code.size() || !merge(pc + 1, st)) return false;
        break;
      case Opcode::BrIf: {
        if (st.empty() || st.back() != ValType::Bool) return false;
        st.pop_back();
        const std::size_t fall = pc + 1;
        const std::size_t target = pc + 1 + static_cast<std::size_t>(ins.imm16);
        if (fall >= code.size() || target >= code.size()) return false;
        if (!merge(fall, st) || !merge(target, st)) return false;
        break;
      }
      case Opcode::RetAccept:
      case Opcode::RetReject:
        break;
    }
  }
  return true;
}

template <std::size_t MaxStack = kDefaultMaxStack>
inline ExecResult exec_program(const std::vector<Instr>& code,
                               const uint32_t* pkt, std::size_t pkt_len) {
  std::array<Val, MaxStack> stack{};
  std::size_t sp = 0;
  std::size_t pc = 0;
  std::size_t fuel = code.size() + 1;

  while (fuel > 0) {
    --fuel;
    if (pc >= code.size()) return ExecResult{TrapReason::PcOutOfBounds, Verdict::Reject};
    const Instr& ins = code[pc];
    switch (ins.op) {
      case Opcode::PushConst:
        if (sp + 1 > MaxStack) return ExecResult{TrapReason::StackOverflow, Verdict::Reject};
        stack[sp++] = Val::make_u32(ins.imm32);
        ++pc;
        break;
      case Opcode::LoadField:
        if (sp + 1 > MaxStack) return ExecResult{TrapReason::StackOverflow, Verdict::Reject};
        if (static_cast<std::size_t>(ins.imm8) >= pkt_len)
          return ExecResult{TrapReason::FieldOutOfBounds, Verdict::Reject};
        stack[sp++] = Val::make_u32(pkt[ins.imm8]);
        ++pc;
        break;
      case Opcode::Add:
      case Opcode::Sub: {
        if (sp < 2) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        Val b = stack[sp - 1];
        Val a = stack[sp - 2];
        if (a.type != ValType::U32 || b.type != ValType::U32)
          return ExecResult{TrapReason::TypeError, Verdict::Reject};
        uint32_t out = (ins.op == Opcode::Add) ? static_cast<uint32_t>(a.u32 + b.u32)
                                               : static_cast<uint32_t>(a.u32 - b.u32);
        stack[sp - 2] = Val::make_u32(out);
        --sp;
        ++pc;
        break;
      }
      case Opcode::Eq:
      case Opcode::Lt:
      case Opcode::Le: {
        if (sp < 2) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        Val b = stack[sp - 1];
        Val a = stack[sp - 2];
        if (a.type != ValType::U32 || b.type != ValType::U32)
          return ExecResult{TrapReason::TypeError, Verdict::Reject};
        bool out = false;
        if (ins.op == Opcode::Eq) out = (a.u32 == b.u32);
        else if (ins.op == Opcode::Lt) out = (a.u32 < b.u32);
        else out = (a.u32 <= b.u32);
        stack[sp - 2] = Val::make_bool(out);
        --sp;
        ++pc;
        break;
      }
      case Opcode::Band:
      case Opcode::Bor: {
        if (sp < 2) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        Val b = stack[sp - 1];
        Val a = stack[sp - 2];
        if (a.type != ValType::Bool || b.type != ValType::Bool)
          return ExecResult{TrapReason::TypeError, Verdict::Reject};
        bool out = (ins.op == Opcode::Band) ? (a.b && b.b) : (a.b || b.b);
        stack[sp - 2] = Val::make_bool(out);
        --sp;
        ++pc;
        break;
      }
      case Opcode::Bnot: {
        if (sp < 1) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        if (stack[sp - 1].type != ValType::Bool)
          return ExecResult{TrapReason::TypeError, Verdict::Reject};
        stack[sp - 1].b = !stack[sp - 1].b;
        ++pc;
        break;
      }
      case Opcode::Dup:
        if (sp < 1) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        if (sp + 1 > MaxStack) return ExecResult{TrapReason::StackOverflow, Verdict::Reject};
        stack[sp] = stack[sp - 1];
        ++sp;
        ++pc;
        break;
      case Opcode::Drop:
        if (sp < 1) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        --sp;
        ++pc;
        break;
      case Opcode::BrIf: {
        if (sp < 1) return ExecResult{TrapReason::StackUnderflow, Verdict::Reject};
        Val cond = stack[--sp];
        if (cond.type != ValType::Bool)
          return ExecResult{TrapReason::TypeError, Verdict::Reject};
        std::size_t target = cond.b ? (pc + 1 + static_cast<std::size_t>(ins.imm16)) : (pc + 1);
        if (target >= code.size()) return ExecResult{TrapReason::JumpOutOfBounds, Verdict::Reject};
        pc = target;
        break;
      }
      case Opcode::RetAccept:
        return ExecResult{TrapReason::None, Verdict::Accept};
      case Opcode::RetReject:
        return ExecResult{TrapReason::None, Verdict::Reject};
    }
  }
  return ExecResult{TrapReason::OutOfFuel, Verdict::Reject};
}

}  // namespace verified_wasm_filter
