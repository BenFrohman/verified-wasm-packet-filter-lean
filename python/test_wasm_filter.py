#!/usr/bin/env python3
"""Unit tests and C++17/Python differential fuzz suite for VerifiedWasmFilter."""

from __future__ import annotations

import os
import random
import unittest
from pathlib import Path

from wasm_filter import (
    DEFAULT_MAX_STACK,
    Instr,
    ParseException,
    WireProgram,
    builtin_policies,
    decode_program,
    encode_program,
    exec_program,
    run_differential_fuzz,
    validate_program,
)


def spec_https_ssh(p: list[int]) -> bool:
    return p[0] == 6 and (p[2] == 443 or p[2] == 22)


def spec_mtu_flags(p: list[int]) -> bool:
    return p[3] <= 1500 and p[4] != 0


def spec_compound_vlan(p: list[int]) -> bool:
    return (
        p[5] == 100
        and p[0] == 6
        and (p[2] == 443 or (1024 <= p[2] < 65535))
        and p[3] <= 1400
    )


class TestVerifiedWasmFilter(unittest.TestCase):
    def test_builtin_policies_roundtrip_and_validate(self) -> None:
        for name, prog in builtin_policies().items():
            wire = encode_program(prog)
            decoded = decode_program(wire)
            self.assertEqual(decoded, prog, f"roundtrip failed for {name}")
            self.assertTrue(validate_program(prog.num_fields, prog.code), f"validate failed for {name}")

    def test_parser_rejects_malformed_inputs(self) -> None:
        prog = builtin_policies()["https_ssh_allow"]
        wire = encode_program(prog)
        with self.assertRaises(ParseException) as ctx:
            decode_program(wire[:10])
        self.assertEqual(ctx.exception.code, "HeaderTooShort")

        with self.assertRaises(ParseException) as ctx:
            decode_program(b"\x01asm" + wire[4:])
        self.assertEqual(ctx.exception.code, "BadMagic")

        with self.assertRaises(ParseException) as ctx:
            decode_program(wire[:4] + b"\x02\x00\x00\x00" + wire[8:])
        self.assertEqual(ctx.exception.code, "BadVersion")

        with self.assertRaises(ParseException) as ctx:
            decode_program(wire + b"\x00")
        self.assertEqual(ctx.exception.code, "TrailingBytes")

        for cut in range(len(wire)):
            with self.assertRaises(ParseException):
                decode_program(wire[:cut])

    def test_validator_rejects_unsafe_programs(self) -> None:
        self.assertFalse(validate_program(6, ()))
        self.assertFalse(validate_program(6, (Instr("loadField", 6), Instr("retAccept"))))
        self.assertFalse(validate_program(6, (Instr("add"), Instr("retAccept"))))
        self.assertFalse(validate_program(6, (Instr("pushConst", 1), Instr("bnot"), Instr("retAccept"))))
        self.assertFalse(validate_program(6, (Instr("pushConst", 1), Instr("pushConst", 2), Instr("retAccept")), max_stack=1))
        self.assertFalse(
            validate_program(
                6,
                (Instr("pushConst", 1), Instr("pushConst", 1), Instr("eq"), Instr("brIf", 10), Instr("retAccept")),
            )
        )

    def test_policies_match_specs_on_5000_packets(self) -> None:
        rng = random.Random(42)
        policies = builtin_policies()
        specs = {
            "https_ssh_allow": spec_https_ssh,
            "mtu_flags_guard": spec_mtu_flags,
            "compound_vlan": spec_compound_vlan,
        }
        for _ in range(5000):
            pkt = [
                rng.choice([0, 6, 17, rng.randint(0, 255)]),
                rng.randint(0, 65535),
                rng.choice([0, 22, 80, 443, 1023, 1024, 8080, 65534, 65535]),
                rng.choice([0, 64, 1400, 1401, 1500, 1501, 9000]),
                rng.choice([0, 1, 2, 255]),
                rng.choice([0, 99, 100, 101]),
            ]
            for name, prog in policies.items():
                kind, verdict = exec_program(prog.code, pkt, DEFAULT_MAX_STACK)
                self.assertEqual(kind, "OK")
                expected = "ACCEPT" if specs[name](pkt) else "REJECT"
                self.assertEqual(verdict, expected, f"mismatch on {name} pkt={pkt}")

    def test_wrapping_u32_arithmetic(self) -> None:
        prog = WireProgram(
            2,
            (
                Instr("loadField", 0),
                Instr("loadField", 1),
                Instr("add"),
                Instr("pushConst", 0),
                Instr("eq"),
                Instr("brIf", 1),
                Instr("retReject"),
                Instr("retAccept"),
            ),
        )
        self.assertTrue(validate_program(2, prog.code))
        self.assertEqual(exec_program(prog.code, [0xFFFFFFFF, 1]), ("OK", "ACCEPT"))
        self.assertEqual(exec_program(prog.code, [0xFFFFFFFF, 2]), ("OK", "REJECT"))

    def test_differential_fuzz_against_cpp17(self) -> None:
        cpp_bin = Path(os.environ.get("CPP_FILTER_BIN", Path(__file__).resolve().parent.parent / "cpp" / "build" / "test_filter"))
        self.assertTrue(cpp_bin.exists(), f"Missing C++17 binary at {cpp_bin}")
        cases, mismatches = run_differential_fuzz(cpp_bin, cases=10000, seed=20261227)
        self.assertEqual(cases, 10000)
        self.assertEqual(mismatches, 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
