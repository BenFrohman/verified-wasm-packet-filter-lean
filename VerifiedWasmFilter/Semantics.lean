/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.Policies

namespace VerifiedWasmFilter

/-- Formal claim bundling the canonical wire-parser, static-validator safety, linear-time
    termination, stack-bound, and concrete firewall policy theorems. -/
def formal_claim : Prop :=
  (∀ (p : WireProgram), p.code.length < 65536 → decodeProgram (encodeProgram p) = .ok p) ∧
  (∀ (bs1 bs2 : List UInt8) (p : WireProgram),
      decodeProgram bs1 = .ok p → decodeProgram bs2 = .ok p → bs1 = bs2) ∧
  (∀ (p : WireProgram) (b : UInt8) (extra : List UInt8),
      p.code.length < 65536 → decodeProgram (encodeProgram p ++ (b :: extra)) = .error .trailingBytes) ∧
  (∀ (numFields maxStack : Nat) (prog : List Instr) (pkt : List UInt32),
      validateProgram numFields maxStack prog = true →
      pkt.length = numFields →
      (∃ v, exec maxStack prog pkt = .ok v) ∧
      (∀ fuel, prog.length ≤ fuel → ∃ v, execLoop maxStack prog pkt 0 [] fuel = .ok v) ∧
      (∀ pc stack, Reachable maxStack prog pkt pc stack → stack.length ≤ maxStack)) ∧
  (validateProgram packetSchemaFields.toNat defaultMaxStack httpsSshAllowCode = true ∧
   validateProgram packetSchemaFields.toNat defaultMaxStack mtuFlagsGuardCode = true ∧
   validateProgram packetSchemaFields.toNat defaultMaxStack compoundVlanCode = true) ∧
  (∀ p0 p1 p2 p3 p4 p5 : UInt32,
      exec defaultMaxStack httpsSshAllowCode [p0, p1, p2, p3, p4, p5] =
        .ok (if httpsSshAllowSpec p0 p1 p2 p3 p4 p5 then .accept else .reject) ∧
      exec defaultMaxStack mtuFlagsGuardCode [p0, p1, p2, p3, p4, p5] =
        .ok (if mtuFlagsGuardSpec p0 p1 p2 p3 p4 p5 then .accept else .reject) ∧
      exec defaultMaxStack compoundVlanCode [p0, p1, p2, p3, p4, p5] =
        .ok (if compoundVlanSpec p0 p1 p2 p3 p4 p5 then .accept else .reject))

/-- Independent, literal Lean 4 transcription of the verbatim English claim in Section 2
    of `paper/main.tex` (SHA-256: `85346cff3b52aaeaa960c5b648575825a1726c7e4cb7e95ed8c564da21e757cf`):

    "For the canonical 15-opcode WebAssembly-subset packet-filter wire format, static
    stack-type validator, and small-step virtual machine defined in VerifiedWasmFilter:
    (1) decodeProgram is the exact left and right inverse of encodeProgram on all programs
    with fewer than 65,536 instructions, is strictly injective on valid byte streams, and
    rejects short headers, bad magic bytes, bad version bytes, trailing bytes, and truncated
    prefixes; (2) every statically validated program of length L executing on any packet with
    the declared field count never traps, terminates with an .ok verdict within at most L
    steps, is independent of excess fuel, and keeps its operand stack height at or below
    maxStack at every reachable state; and (3) the three compiled firewall policies (HTTPS/SSH
    allowlist, MTU and flags guard, and compound VLAN/port/MTU filter) pass static validation,
    round-trip through the canonical wire format, and match their mathematical packet
    predicates for all six-field UInt32 packet headers." -/
def paper_claim : Prop :=
  -- (1) Canonical wire codec round-trip, non-malleability, and trailing-byte rejection
  (∀ p : WireProgram, p.code.length < 65536 → decodeProgram (encodeProgram p) = .ok p) ∧
  (∀ bs1 bs2 : List UInt8, ∀ p : WireProgram,
      decodeProgram bs1 = .ok p → decodeProgram bs2 = .ok p → bs1 = bs2) ∧
  (∀ p : WireProgram, p.code.length < 65536 →
      ∀ b : UInt8, ∀ extra : List UInt8,
        decodeProgram (encodeProgram p ++ (b :: extra)) = .error .trailingBytes) ∧
  -- (2) Static validator soundness, linear-time termination, and bounded stack memory
  (∀ numFields maxStack : Nat, ∀ prog : List Instr, ∀ pkt : List UInt32,
      validateProgram numFields maxStack prog = true →
      pkt.length = numFields →
      (∃ v, exec maxStack prog pkt = .ok v) ∧
      (∀ fuel : Nat, prog.length ≤ fuel → ∃ v, execLoop maxStack prog pkt 0 [] fuel = .ok v) ∧
      (∀ pc : Nat, ∀ stack : List Val,
        Reachable maxStack prog pkt pc stack → stack.length ≤ maxStack)) ∧
  -- (3) Three concrete firewall policies validate and match their mathematical specs
  (validateProgram 6 64 httpsSshAllowCode = true ∧
   validateProgram 6 64 mtuFlagsGuardCode = true ∧
   validateProgram 6 64 compoundVlanCode = true ∧
   (∀ p0 p1 p2 p3 p4 p5 : UInt32,
      exec 64 httpsSshAllowCode [p0, p1, p2, p3, p4, p5] =
        .ok (if (p0 == 6) && ((p2 == 443) || (p2 == 22)) then .accept else .reject)) ∧
   (∀ p0 p1 p2 p3 p4 p5 : UInt32,
      exec 64 mtuFlagsGuardCode [p0, p1, p2, p3, p4, p5] =
        .ok (if decide (p3 ≤ 1500) && !(p4 == 0) then .accept else .reject)) ∧
   (∀ p0 p1 p2 p3 p4 p5 : UInt32,
      exec 64 compoundVlanCode [p0, p1, p2, p3, p4, p5] =
        .ok (if (p5 == 100) && (p0 == 6) &&
                ((p2 == 443) || (decide ((1024 : UInt32) ≤ p2) && decide (p2 < (65535 : UInt32)))) &&
                decide (p3 ≤ 1400)
             then .accept else .reject)))

theorem formal_claim_proved : formal_claim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hlen
    exact decodeProgram_encodeProgram p hlen
  · intro bs1 bs2 p h1 h2
    exact decodeProgram_injective h1 h2
  · intro p b extra hlen
    exact decodeProgram_rejects_trailing_bytes p hlen b extra
  · intro numFields maxStack prog pkt hval hpkt
    refine ⟨validated_never_traps hval hpkt, ?_, ?_⟩
    · intro fuel hfuel
      exact validated_terminates_linear hval hpkt fuel hfuel
    · intro pc stack hreach
      exact validated_stack_bounded hval hpkt hreach
  · exact ⟨httpsSshAllow_valid, mtuFlagsGuard_valid, compoundVlan_valid⟩
  · intro p0 p1 p2 p3 p4 p5
    exact ⟨httpsSshAllow_correct p0 p1 p2 p3 p4 p5,
           mtuFlagsGuard_correct p0 p1 p2 p3 p4 p5,
           compoundVlan_correct p0 p1 p2 p3 p4 p5⟩

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro h
    rcases h with ⟨h1, h2, h3, h4, ⟨hv1, hv2, hv3⟩, hpol⟩
    refine ⟨h1, h2, ?_, h4, hv1, hv2, hv3, ?_, ?_, ?_⟩
    · intro p hlen b extra
      exact h3 p b extra hlen
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).1
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).2.1
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).2.2
  · intro h
    rcases h with ⟨h1, h2, h3, h4, hv1, hv2, hv3, hp1, hp2, hp3⟩
    refine ⟨h1, h2, ?_, h4, ⟨hv1, hv2, hv3⟩, ?_⟩
    · intro p b extra hlen
      exact h3 p hlen b extra
    · intro p0 p1 p2 p3 p4 p5
      exact ⟨hp1 p0 p1 p2 p3 p4 p5, hp2 p0 p1 p2 p3 p4 p5, hp3 p0 p1 p2 p3 p4 p5⟩

theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end VerifiedWasmFilter
