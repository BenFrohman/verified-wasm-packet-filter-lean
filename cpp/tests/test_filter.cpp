// Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
// Licensed under the Apache License, Version 2.0.

#include "verified_wasm_filter.hpp"

#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace verified_wasm_filter;

namespace {

int g_passed = 0;
int g_failed = 0;

void check(bool cond, const char* msg) {
  if (cond) {
    ++g_passed;
  } else {
    ++g_failed;
    std::cerr << "[FAIL] " << msg << "\n";
  }
}

std::vector<uint8_t> hex_to_bytes(const std::string& hex) {
  std::vector<uint8_t> out;
  for (std::size_t i = 0; i + 1 < hex.size(); i += 2) {
    unsigned int val = std::stoul(hex.substr(i, 2), nullptr, 16);
    out.push_back(static_cast<uint8_t>(val));
  }
  return out;
}

const char* parse_error_name(ParseError e) {
  switch (e) {
    case ParseError::None: return "OK";
    case ParseError::HeaderTooShort: return "HeaderTooShort";
    case ParseError::BadMagic: return "BadMagic";
    case ParseError::BadVersion: return "BadVersion";
    case ParseError::UnknownOpcode: return "UnknownOpcode";
    case ParseError::Truncated: return "Truncated";
    case ParseError::TrailingBytes: return "TrailingBytes";
  }
  return "Unknown";
}

const char* trap_name(TrapReason t) {
  switch (t) {
    case TrapReason::None: return "OK";
    case TrapReason::PcOutOfBounds: return "PcOutOfBounds";
    case TrapReason::StackUnderflow: return "StackUnderflow";
    case TrapReason::StackOverflow: return "StackOverflow";
    case TrapReason::TypeError: return "TypeError";
    case TrapReason::FieldOutOfBounds: return "FieldOutOfBounds";
    case TrapReason::JumpOutOfBounds: return "JumpOutOfBounds";
    case TrapReason::OutOfFuel: return "OutOfFuel";
  }
  return "Unknown";
}

WireProgram make_https_ssh_policy() {
  return WireProgram{6, {
      Instr::load_field(0), Instr::push_const(6), Instr::simple(Opcode::Eq),
      Instr::load_field(2), Instr::push_const(443), Instr::simple(Opcode::Eq),
      Instr::load_field(2), Instr::push_const(22), Instr::simple(Opcode::Eq),
      Instr::simple(Opcode::Bor), Instr::simple(Opcode::Band),
      Instr::br_if(1), Instr::simple(Opcode::RetReject), Instr::simple(Opcode::RetAccept),
  }};
}

WireProgram make_mtu_flags_policy() {
  return WireProgram{6, {
      Instr::load_field(3), Instr::push_const(1500), Instr::simple(Opcode::Le),
      Instr::load_field(4), Instr::push_const(0), Instr::simple(Opcode::Eq),
      Instr::simple(Opcode::Bnot), Instr::simple(Opcode::Band),
      Instr::br_if(1), Instr::simple(Opcode::RetReject), Instr::simple(Opcode::RetAccept),
  }};
}

WireProgram make_compound_vlan_policy() {
  return WireProgram{6, {
      Instr::load_field(5), Instr::push_const(100), Instr::simple(Opcode::Eq),
      Instr::simple(Opcode::Bnot), Instr::br_if(21),
      Instr::load_field(0), Instr::push_const(6), Instr::simple(Opcode::Eq),
      Instr::simple(Opcode::Bnot), Instr::br_if(16),
      Instr::load_field(2), Instr::push_const(443), Instr::simple(Opcode::Eq),
      Instr::push_const(1024), Instr::load_field(2), Instr::simple(Opcode::Le),
      Instr::load_field(2), Instr::push_const(65535), Instr::simple(Opcode::Lt),
      Instr::simple(Opcode::Band), Instr::simple(Opcode::Bor),
      Instr::load_field(3), Instr::push_const(1400), Instr::simple(Opcode::Le),
      Instr::simple(Opcode::Band), Instr::br_if(1),
      Instr::simple(Opcode::RetReject), Instr::simple(Opcode::RetAccept),
  }};
}

int run_batch_mode() {
  std::string line;
  while (std::getline(std::cin, line)) {
    if (line.empty()) continue;
    std::istringstream iss(line);
    std::string hex;
    if (!(iss >> hex)) continue;
    if (hex == "-") hex.clear();
    std::vector<uint32_t> pkt;
    uint32_t v = 0;
    while (iss >> v) pkt.push_back(v);

    auto bytes = hex_to_bytes(hex);
    auto dec = decode_program(bytes.data(), bytes.size());
    if (!dec.ok()) {
      std::cout << "PARSE_ERR " << parse_error_name(dec.error) << "\n";
      continue;
    }
    bool valid = validate_program(dec.program.num_fields, kDefaultMaxStack, dec.program.code);
    if (!valid) {
      std::cout << "INVALID\n";
      continue;
    }
    if (pkt.size() != dec.program.num_fields) {
      std::cout << "VALID_PKT_LEN_MISMATCH\n";
      continue;
    }
    auto er = exec_program<kDefaultMaxStack>(dec.program.code, pkt.data(), pkt.size());
    if (!er.ok()) {
      std::cout << "TRAP " << trap_name(er.trap) << "\n";
    } else {
      std::cout << "OK " << (er.verdict == Verdict::Accept ? "ACCEPT" : "REJECT") << "\n";
    }
  }
  return 0;
}

int run_unit_tests() {
  // 1. Round-trip encoding/decoding & validation for all 3 concrete policies
  const std::vector<WireProgram> policies = {
      make_https_ssh_policy(),
      make_mtu_flags_policy(),
      make_compound_vlan_policy(),
  };

  for (const auto& p : policies) {
    auto wire = encode_program(p);
    auto dec = decode_program(wire.data(), wire.size());
    check(dec.ok(), "policy decode ok");
    check(dec.program == p, "policy roundtrip exact");
    check(validate_program(p.num_fields, kDefaultMaxStack, p.code), "policy validates");

    // Trailing byte rejection
    auto with_trail = wire;
    with_trail.push_back(0x00);
    auto dec_trail = decode_program(with_trail.data(), with_trail.size());
    check(dec_trail.error == ParseError::TrailingBytes, "trailing byte rejected");

    // Truncation rejection at every prefix length
    for (std::size_t cut = 0; cut < wire.size(); ++cut) {
      auto dec_trunc = decode_program(wire.data(), cut);
      check(!dec_trunc.ok(), "truncated prefix rejected");
    }
  }

  // 2. Header error checks
  {
    std::vector<uint8_t> bad_magic = {0x01, 0x61, 0x73, 0x6D, 0x01, 0, 0, 0, 6, 0, 0};
    check(decode_program(bad_magic.data(), bad_magic.size()).error == ParseError::BadMagic,
          "bad magic rejected");

    std::vector<uint8_t> bad_ver = {0x00, 0x61, 0x73, 0x6D, 0x02, 0, 0, 0, 6, 0, 0};
    check(decode_program(bad_ver.data(), bad_ver.size()).error == ParseError::BadVersion,
          "bad version rejected");

    std::vector<uint8_t> bad_op = {0x00, 0x61, 0x73, 0x6D, 0x01, 0, 0, 0, 6, 1, 0, 0xFF};
    check(decode_program(bad_op.data(), bad_op.size()).error == ParseError::UnknownOpcode,
          "unknown opcode rejected");
  }

  // 3. Static validator negative tests
  {
    check(!validate_program(6, kDefaultMaxStack, {}), "empty program rejected");
    check(!validate_program(6, kDefaultMaxStack, {Instr::load_field(6), Instr::simple(Opcode::RetAccept)}),
          "oob field rejected");
    check(!validate_program(6, kDefaultMaxStack, {Instr::simple(Opcode::Add), Instr::simple(Opcode::RetAccept)}),
          "stack underflow rejected");
    check(!validate_program(6, 1, {Instr::push_const(1), Instr::push_const(2), Instr::simple(Opcode::RetAccept)}),
          "stack overflow rejected");
    check(!validate_program(6, kDefaultMaxStack, {Instr::push_const(1), Instr::simple(Opcode::Bnot), Instr::simple(Opcode::RetAccept)}),
          "type mismatch rejected");
    check(!validate_program(6, kDefaultMaxStack, {Instr::push_const(1), Instr::push_const(1), Instr::simple(Opcode::Eq), Instr::br_if(5), Instr::simple(Opcode::RetAccept)}),
          "jump out of bounds rejected");
    check(!validate_program(6, kDefaultMaxStack, {Instr::push_const(1)}),
          "falloff end rejected");
  }

  // 4. Policy semantic checks
  {
    auto p1 = make_https_ssh_policy();
    uint32_t tcp443[6] = {6, 51234, 443, 800, 1, 100};
    uint32_t tcp22[6]  = {6, 51234, 22, 800, 1, 100};
    uint32_t tcp80[6]  = {6, 51234, 80, 800, 1, 100};
    uint32_t udp443[6] = {17, 51234, 443, 800, 1, 100};
    check(exec_program(p1.code, tcp443, 6).verdict == Verdict::Accept, "p1 tcp 443 accept");
    check(exec_program(p1.code, tcp22, 6).verdict == Verdict::Accept, "p1 tcp 22 accept");
    check(exec_program(p1.code, tcp80, 6).verdict == Verdict::Reject, "p1 tcp 80 reject");
    check(exec_program(p1.code, udp443, 6).verdict == Verdict::Reject, "p1 udp 443 reject");

    auto p2 = make_mtu_flags_policy();
    uint32_t ok_mtu[6]   = {6, 1, 443, 1500, 2, 0};
    uint32_t big_mtu[6]  = {6, 1, 443, 1501, 2, 0};
    uint32_t zero_flg[6] = {6, 1, 443, 1000, 0, 0};
    check(exec_program(p2.code, ok_mtu, 6).verdict == Verdict::Accept, "p2 mtu 1500 accept");
    check(exec_program(p2.code, big_mtu, 6).verdict == Verdict::Reject, "p2 mtu 1501 reject");
    check(exec_program(p2.code, zero_flg, 6).verdict == Verdict::Reject, "p2 zero flags reject");

    auto p3 = make_compound_vlan_policy();
    uint32_t v_ok1[6]    = {6, 1000, 443, 1400, 1, 100};
    uint32_t v_ok2[6]    = {6, 1000, 8080, 500, 1, 100};
    uint32_t v_bad_vl[6] = {6, 1000, 443, 500, 1, 200};
    uint32_t v_bad_pt[6] = {6, 1000, 65535, 500, 1, 100};
    uint32_t v_bad_mt[6] = {6, 1000, 443, 1401, 1, 100};
    check(exec_program(p3.code, v_ok1, 6).verdict == Verdict::Accept, "p3 vlan100 443 accept");
    check(exec_program(p3.code, v_ok2, 6).verdict == Verdict::Accept, "p3 vlan100 8080 accept");
    check(exec_program(p3.code, v_bad_vl, 6).verdict == Verdict::Reject, "p3 wrong vlan reject");
    check(exec_program(p3.code, v_bad_pt, 6).verdict == Verdict::Reject, "p3 port 65535 reject");
    check(exec_program(p3.code, v_bad_mt, 6).verdict == Verdict::Reject, "p3 mtu 1401 reject");
  }

  std::cout << "C++17 Assertions passed: " << g_passed << "/" << (g_passed + g_failed) << "\n";
  return g_failed == 0 ? 0 : 1;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc >= 2 && std::string(argv[1]) == "--batch") {
    return run_batch_mode();
  }
  return run_unit_tests();
}
