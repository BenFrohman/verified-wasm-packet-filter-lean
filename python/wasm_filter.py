#!/usr/bin/env python3
"""Reference Python CLI, binary codec, static validator, and VM for VerifiedWasmFilter.

Matches VerifiedWasmFilter (Lean 4) and cpp/include/verified_wasm_filter.hpp byte-for-byte.
Author: Benjamin Stanley Frohman (ORCID: 0009-0006-7068-3718)
License: Apache-2.0
"""

from __future__ import annotations

import argparse
import json
import random
import struct
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple

DEFAULT_MAX_STACK = 64
WIRE_MAGIC = bytes([0x00, 0x61, 0x73, 0x6D])
WIRE_VERSION = bytes([0x01, 0x00, 0x00, 0x00])

OP_PUSH_CONST = 0x01
OP_LOAD_FIELD = 0x02
OP_ADD = 0x10
OP_SUB = 0x11
OP_EQ = 0x20
OP_LT = 0x21
OP_LE = 0x22
OP_BAND = 0x30
OP_BOR = 0x31
OP_BNOT = 0x32
OP_DUP = 0x40
OP_DROP = 0x41
OP_BR_IF = 0x50
OP_RET_ACCEPT = 0x60
OP_RET_REJECT = 0x61


@dataclass(frozen=True)
class Instr:
    op: str
    arg: Optional[int] = None


@dataclass(frozen=True)
class WireProgram:
    num_fields: int
    code: Tuple[Instr, ...]


class ParseException(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code


def encode_instr(ins: Instr) -> bytes:
    if ins.op == "pushConst":
        assert ins.arg is not None
        return bytes([OP_PUSH_CONST]) + struct.pack("<I", ins.arg & 0xFFFFFFFF)
    if ins.op == "loadField":
        assert ins.arg is not None
        return bytes([OP_LOAD_FIELD, ins.arg & 0xFF])
    if ins.op == "brIf":
        assert ins.arg is not None
        return bytes([OP_BR_IF]) + struct.pack("<H", ins.arg & 0xFFFF)
    simple = {
        "add": OP_ADD,
        "sub": OP_SUB,
        "eq": OP_EQ,
        "lt": OP_LT,
        "le": OP_LE,
        "band": OP_BAND,
        "bor": OP_BOR,
        "bnot": OP_BNOT,
        "dup": OP_DUP,
        "drop": OP_DROP,
        "retAccept": OP_RET_ACCEPT,
        "retReject": OP_RET_REJECT,
    }
    if ins.op not in simple:
        raise ValueError(f"Unknown instruction: {ins.op}")
    return bytes([simple[ins.op]])


def encode_program(prog: WireProgram) -> bytes:
    if not (0 <= prog.num_fields <= 255):
        raise ValueError("num_fields must fit in uint8")
    if len(prog.code) >= 65536:
        raise ValueError("code length must fit in uint16")
    header = WIRE_MAGIC + WIRE_VERSION + bytes([prog.num_fields]) + struct.pack("<H", len(prog.code))
    return header + b"".join(encode_instr(ins) for ins in prog.code)


def decode_program(data: bytes) -> WireProgram:
    if len(data) < 11:
        raise ParseException("HeaderTooShort")
    if data[0:4] != WIRE_MAGIC:
        raise ParseException("BadMagic")
    if data[4:8] != WIRE_VERSION:
        raise ParseException("BadVersion")
    num_fields = data[8]
    count = struct.unpack_from("<H", data, 9)[0]
    pos = 11
    code: List[Instr] = []
    simple_rev = {
        OP_ADD: "add",
        OP_SUB: "sub",
        OP_EQ: "eq",
        OP_LT: "lt",
        OP_LE: "le",
        OP_BAND: "band",
        OP_BOR: "bor",
        OP_BNOT: "bnot",
        OP_DUP: "dup",
        OP_DROP: "drop",
        OP_RET_ACCEPT: "retAccept",
        OP_RET_REJECT: "retReject",
    }
    for _ in range(count):
        if pos >= len(data):
            raise ParseException("Truncated")
        op = data[pos]
        pos += 1
        if op == OP_PUSH_CONST:
            if pos + 4 > len(data):
                raise ParseException("Truncated")
            val = struct.unpack_from("<I", data, pos)[0]
            pos += 4
            code.append(Instr("pushConst", val))
        elif op == OP_LOAD_FIELD:
            if pos + 1 > len(data):
                raise ParseException("Truncated")
            idx = data[pos]
            pos += 1
            code.append(Instr("loadField", idx))
        elif op == OP_BR_IF:
            if pos + 2 > len(data):
                raise ParseException("Truncated")
            delta = struct.unpack_from("<H", data, pos)[0]
            pos += 2
            code.append(Instr("brIf", delta))
        elif op in simple_rev:
            code.append(Instr(simple_rev[op]))
        else:
            raise ParseException("UnknownOpcode", f"0x{op:02x}")
    if pos != len(data):
        raise ParseException("TrailingBytes")
    return WireProgram(num_fields=num_fields, code=tuple(code))


def validate_program(num_fields: int, code: Tuple[Instr, ...], max_stack: int = DEFAULT_MAX_STACK) -> bool:
    if not code:
        return False
    tbl: List[Optional[List[str]]] = [None] * len(code)
    tbl[0] = []

    def merge(idx: int, st: List[str]) -> bool:
        if idx >= len(tbl):
            return False
        if tbl[idx] is None:
            tbl[idx] = list(st)
            return True
        return tbl[idx] == st

    for pc, ins in enumerate(code):
        slot = tbl[pc]
        if slot is None:
            continue
        st = list(slot)
        if len(st) > max_stack:
            return False
        op = ins.op
        if op == "pushConst":
            if len(st) + 1 > max_stack:
                return False
            st.append("u32")
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op == "loadField":
            assert ins.arg is not None
            if ins.arg >= num_fields or len(st) + 1 > max_stack:
                return False
            st.append("u32")
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op in ("add", "sub"):
            if len(st) < 2 or st[-1] != "u32" or st[-2] != "u32":
                return False
            st.pop()
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op in ("eq", "lt", "le"):
            if len(st) < 2 or st[-1] != "u32" or st[-2] != "u32":
                return False
            st.pop()
            st[-1] = "bool"
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op in ("band", "bor"):
            if len(st) < 2 or st[-1] != "bool" or st[-2] != "bool":
                return False
            st.pop()
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op == "bnot":
            if not st or st[-1] != "bool":
                return False
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op == "dup":
            if not st or len(st) + 1 > max_stack:
                return False
            st.append(st[-1])
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op == "drop":
            if not st:
                return False
            st.pop()
            if pc + 1 >= len(code) or not merge(pc + 1, st):
                return False
        elif op == "brIf":
            assert ins.arg is not None
            if not st or st[-1] != "bool":
                return False
            st.pop()
            fall = pc + 1
            target = pc + 1 + ins.arg
            if fall >= len(code) or target >= len(code):
                return False
            if not merge(fall, st) or not merge(target, st):
                return False
        elif op in ("retAccept", "retReject"):
            pass
        else:
            return False
    return True


def exec_program(
    code: Tuple[Instr, ...], pkt: List[int], max_stack: int = DEFAULT_MAX_STACK
) -> Tuple[str, str]:
    stack: List[Tuple[str, int | bool]] = []
    pc = 0
    fuel = len(code) + 1
    while fuel > 0:
        fuel -= 1
        if pc >= len(code):
            return ("TRAP", "PcOutOfBounds")
        ins = code[pc]
        op = ins.op
        if op == "pushConst":
            assert ins.arg is not None
            if len(stack) + 1 > max_stack:
                return ("TRAP", "StackOverflow")
            stack.append(("u32", ins.arg & 0xFFFFFFFF))
            pc += 1
        elif op == "loadField":
            assert ins.arg is not None
            if len(stack) + 1 > max_stack:
                return ("TRAP", "StackOverflow")
            if ins.arg >= len(pkt):
                return ("TRAP", "FieldOutOfBounds")
            stack.append(("u32", pkt[ins.arg] & 0xFFFFFFFF))
            pc += 1
        elif op in ("add", "sub"):
            if len(stack) < 2:
                return ("TRAP", "StackUnderflow")
            tb, b = stack.pop()
            ta, a = stack.pop()
            if ta != "u32" or tb != "u32":
                return ("TRAP", "TypeError")
            res = (int(a) + int(b)) & 0xFFFFFFFF if op == "add" else (int(a) - int(b)) & 0xFFFFFFFF
            stack.append(("u32", res))
            pc += 1
        elif op in ("eq", "lt", "le"):
            if len(stack) < 2:
                return ("TRAP", "StackUnderflow")
            tb, b = stack.pop()
            ta, a = stack.pop()
            if ta != "u32" or tb != "u32":
                return ("TRAP", "TypeError")
            if op == "eq":
                out = int(a) == int(b)
            elif op == "lt":
                out = int(a) < int(b)
            else:
                out = int(a) <= int(b)
            stack.append(("bool", out))
            pc += 1
        elif op in ("band", "bor"):
            if len(stack) < 2:
                return ("TRAP", "StackUnderflow")
            tb, b = stack.pop()
            ta, a = stack.pop()
            if ta != "bool" or tb != "bool":
                return ("TRAP", "TypeError")
            out = (bool(a) and bool(b)) if op == "band" else (bool(a) or bool(b))
            stack.append(("bool", out))
            pc += 1
        elif op == "bnot":
            if not stack:
                return ("TRAP", "StackUnderflow")
            ta, a = stack.pop()
            if ta != "bool":
                return ("TRAP", "TypeError")
            stack.append(("bool", not bool(a)))
            pc += 1
        elif op == "dup":
            if not stack:
                return ("TRAP", "StackUnderflow")
            if len(stack) + 1 > max_stack:
                return ("TRAP", "StackOverflow")
            stack.append(stack[-1])
            pc += 1
        elif op == "drop":
            if not stack:
                return ("TRAP", "StackUnderflow")
            stack.pop()
            pc += 1
        elif op == "brIf":
            assert ins.arg is not None
            if not stack:
                return ("TRAP", "StackUnderflow")
            tc, cond = stack.pop()
            if tc != "bool":
                return ("TRAP", "TypeError")
            target = (pc + 1 + ins.arg) if bool(cond) else (pc + 1)
            if target >= len(code):
                return ("TRAP", "JumpOutOfBounds")
            pc = target
        elif op == "retAccept":
            return ("OK", "ACCEPT")
        elif op == "retReject":
            return ("OK", "REJECT")
    return ("TRAP", "OutOfFuel")


def builtin_policies() -> dict[str, WireProgram]:
    return {
        "https_ssh_allow": WireProgram(
            6,
            (
                Instr("loadField", 0), Instr("pushConst", 6), Instr("eq"),
                Instr("loadField", 2), Instr("pushConst", 443), Instr("eq"),
                Instr("loadField", 2), Instr("pushConst", 22), Instr("eq"),
                Instr("bor"), Instr("band"),
                Instr("brIf", 1), Instr("retReject"), Instr("retAccept"),
            ),
        ),
        "mtu_flags_guard": WireProgram(
            6,
            (
                Instr("loadField", 3), Instr("pushConst", 1500), Instr("le"),
                Instr("loadField", 4), Instr("pushConst", 0), Instr("eq"),
                Instr("bnot"), Instr("band"),
                Instr("brIf", 1), Instr("retReject"), Instr("retAccept"),
            ),
        ),
        "compound_vlan": WireProgram(
            6,
            (
                Instr("loadField", 5), Instr("pushConst", 100), Instr("eq"),
                Instr("bnot"), Instr("brIf", 21),
                Instr("loadField", 0), Instr("pushConst", 6), Instr("eq"),
                Instr("bnot"), Instr("brIf", 16),
                Instr("loadField", 2), Instr("pushConst", 443), Instr("eq"),
                Instr("pushConst", 1024), Instr("loadField", 2), Instr("le"),
                Instr("loadField", 2), Instr("pushConst", 65535), Instr("lt"),
                Instr("band"), Instr("bor"),
                Instr("loadField", 3), Instr("pushConst", 1400), Instr("le"),
                Instr("band"), Instr("brIf", 1),
                Instr("retReject"), Instr("retAccept"),
            ),
        ),
    }


def classify_wire_case(wire: bytes, pkt: List[int]) -> str:
    try:
        prog = decode_program(wire)
    except ParseException as e:
        return f"PARSE_ERR {e.code}"
    if not validate_program(prog.num_fields, prog.code, DEFAULT_MAX_STACK):
        return "INVALID"
    if len(pkt) != prog.num_fields:
        return "VALID_PKT_LEN_MISMATCH"
    kind, val = exec_program(prog.code, pkt, DEFAULT_MAX_STACK)
    return f"{kind} {val}"


def run_differential_fuzz(cpp_bin: Path, cases: int = 10000, seed: int = 20261227) -> Tuple[int, int]:
    rng = random.Random(seed)
    policies = list(builtin_policies().values())
    policy_wires = [encode_program(p) for p in policies]

    batch_lines: List[str] = []
    py_outputs: List[str] = []

    for i in range(cases):
        pkt = [
            rng.choice([0, 1, 6, 17, 47, rng.randint(0, 255)]),
            rng.choice([0, 22, 80, 443, 1024, 8080, 65535, rng.randint(0, 65535)]),
            rng.choice([0, 22, 80, 443, 1023, 1024, 8080, 65534, 65535, rng.randint(0, 65535)]),
            rng.choice([0, 64, 1400, 1401, 1500, 1501, 9000, rng.randint(0, 65535)]),
            rng.choice([0, 1, 2, 16, 255, rng.randint(0, 0xFFFFFFFF)]),
            rng.choice([0, 1, 100, 101, 4095, rng.randint(0, 4095)]),
        ]
        mode = i % 5
        if mode == 0:
            # Valid built-in policy on randomized packet
            wire = policy_wires[i % len(policy_wires)]
        elif mode == 1:
            # Mutated byte inside a valid policy wire
            base = bytearray(policy_wires[i % len(policy_wires)])
            idx = rng.randrange(len(base))
            base[idx] ^= rng.randint(1, 255)
            wire = bytes(base)
        elif mode == 2:
            # Truncated prefix
            base = policy_wires[i % len(policy_wires)]
            cut = rng.randrange(len(base))
            wire = base[:cut]
        elif mode == 3:
            # Trailing bytes appended
            base = policy_wires[i % len(policy_wires)]
            extra = bytes(rng.getrandbits(8) for _ in range(rng.randint(1, 8)))
            wire = base + extra
        else:
            # Random structured or unstructured wire bytes
            if rng.random() < 0.5:
                # Valid header + random opcodes
                n_ins = rng.randint(0, 12)
                op_pool = [0x01, 0x02, 0x10, 0x11, 0x20, 0x21, 0x22, 0x30, 0x31, 0x32, 0x40, 0x41, 0x50, 0x60, 0x61, 0x7F]
                body = bytearray()
                for _ in range(n_ins):
                    op = rng.choice(op_pool)
                    body.append(op)
                    if op == 0x01:
                        body.extend(struct.pack("<I", rng.randint(0, 0xFFFFFFFF)))
                    elif op == 0x02:
                        body.append(rng.randint(0, 8))
                    elif op == 0x50:
                        body.extend(struct.pack("<H", rng.randint(0, 12)))
                wire = WIRE_MAGIC + WIRE_VERSION + bytes([6]) + struct.pack("<H", n_ins) + bytes(body)
            else:
                wire = bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 40)))

        py_outputs.append(classify_wire_case(wire, pkt))
        hex_str = wire.hex() if wire else "-"
        batch_lines.append(f"{hex_str} " + " ".join(str(x) for x in pkt))

    proc = subprocess.run(
        [str(cpp_bin), "--batch"],
        input="\n".join(batch_lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    cpp_outputs = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if len(cpp_outputs) != len(py_outputs):
        raise RuntimeError(f"Output count mismatch: cpp={len(cpp_outputs)} py={len(py_outputs)}")

    mismatches = sum(1 for a, b in zip(py_outputs, cpp_outputs) if a != b)
    return cases, mismatches


def main() -> int:
    parser = argparse.ArgumentParser(description="VerifiedWasmFilter CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_enc = sub.add_parser("encode", help="Encode a built-in policy to hex")
    p_enc.add_argument("policy", choices=sorted(builtin_policies().keys()))

    p_dec = sub.add_parser("decode", help="Decode a hex wire buffer")
    p_dec.add_argument("hex_wire")

    p_val = sub.add_parser("validate", help="Validate a hex wire buffer")
    p_val.add_argument("hex_wire")

    p_eval = sub.add_parser("eval", help="Evaluate a hex wire buffer on 6 uint32 packet fields")
    p_eval.add_argument("hex_wire")
    p_eval.add_argument("fields", nargs="+", type=int)

    p_fuzz = sub.add_parser("fuzz", help="Run differential fuzzing against C++17 binary")
    p_fuzz.add_argument("--cpp-bin", required=True)
    p_fuzz.add_argument("--cases", type=int, default=10000)

    args = parser.parse_args()
    if args.cmd == "encode":
        print(encode_program(builtin_policies()[args.policy]).hex())
        return 0
    if args.cmd == "decode":
        prog = decode_program(bytes.fromhex(args.hex_wire))
        print(json.dumps({"num_fields": prog.num_fields, "code": [ins.__dict__ for ins in prog.code]}, indent=2))
        return 0
    if args.cmd == "validate":
        prog = decode_program(bytes.fromhex(args.hex_wire))
        ok = validate_program(prog.num_fields, prog.code)
        print("VALID" if ok else "INVALID")
        return 0 if ok else 1
    if args.cmd == "eval":
        print(classify_wire_case(bytes.fromhex(args.hex_wire), args.fields))
        return 0
    if args.cmd == "fuzz":
        total, mismatches = run_differential_fuzz(Path(args.cpp_bin), cases=args.cases)
        print(f"Differential fuzz: {total} cases, {mismatches} mismatches")
        return 0 if mismatches == 0 else 1
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
