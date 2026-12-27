/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.Policies

namespace VerifiedWasmFilter

/-- Formal claim bundling every property stated in Section 2 of `paper/main.tex`: the canonical
    wire-parser round-trip, reverse round-trip, injectivity and rejection theorems; static-validator
    safety, linear-time termination, fuel independence and stack-bound theorems; and the concrete
    firewall policy validation, wire round-trip and correctness theorems. -/
def formal_claim : Prop :=
  -- (1) wire format: left inverse, right inverse, injectivity, and all five rejection properties
  (∀ (p : WireProgram), p.code.length < 65536 → decodeProgram (encodeProgram p) = .ok p) ∧
  (∀ (bs : List UInt8) (p : WireProgram), decodeProgram bs = .ok p → encodeProgram p = bs) ∧
  (∀ (bs1 bs2 : List UInt8) (p : WireProgram),
      decodeProgram bs1 = .ok p → decodeProgram bs2 = .ok p → bs1 = bs2) ∧
  (∀ (bs : List UInt8), bs.length < 11 → decodeProgram bs = .error .headerTooShort) ∧
  (∀ (m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 : UInt8) (body : List UInt8),
      [m0, m1, m2, m3] ≠ wireMagic →
      decodeProgram (m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body) =
        .error .badMagic) ∧
  (∀ (v0 v1 v2 v3 nf c0 c1 : UInt8) (body : List UInt8),
      [v0, v1, v2, v3] ≠ wireVersion →
      decodeProgram (wireMagic ++ [v0, v1, v2, v3, nf, c0, c1] ++ body) = .error .badVersion) ∧
  (∀ (p : WireProgram) (b : UInt8) (extra : List UInt8),
      p.code.length < 65536 → decodeProgram (encodeProgram p ++ (b :: extra)) = .error .trailingBytes) ∧
  (∀ (p : WireProgram) (bs : List UInt8),
      p.code.length < 65536 → bs.length < (encodeProgram p).length → bs <+: encodeProgram p →
      ∃ e, decodeProgram bs = .error e) ∧
  -- (2) validator soundness, linear termination, fuel independence, bounded stack
  (∀ (numFields maxStack : Nat) (prog : List Instr) (pkt : List UInt32),
      validateProgram numFields maxStack prog = true →
      pkt.length = numFields →
      (∃ v, exec maxStack prog pkt = .ok v) ∧
      (∀ fuel, prog.length ≤ fuel → ∃ v, execLoop maxStack prog pkt 0 [] fuel = .ok v) ∧
      (∀ fuel1 fuel2, prog.length ≤ fuel1 → prog.length ≤ fuel2 →
        execLoop maxStack prog pkt 0 [] fuel1 = execLoop maxStack prog pkt 0 [] fuel2) ∧
      (∀ pc stack, Reachable maxStack prog pkt pc stack → stack.length ≤ maxStack)) ∧
  -- (3) three concrete firewall policies: validation, wire round-trip, universal correctness
  (validateProgram packetSchemaFields.toNat defaultMaxStack httpsSshAllowCode = true ∧
   validateProgram packetSchemaFields.toNat defaultMaxStack mtuFlagsGuardCode = true ∧
   validateProgram packetSchemaFields.toNat defaultMaxStack compoundVlanCode = true) ∧
  (decodeProgram (encodeProgram httpsSshAllowProgram) = .ok httpsSshAllowProgram ∧
   decodeProgram (encodeProgram mtuFlagsGuardProgram) = .ok mtuFlagsGuardProgram ∧
   decodeProgram (encodeProgram compoundVlanProgram) = .ok compoundVlanProgram) ∧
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
  -- (1a) decodeProgram is the exact left inverse of encodeProgram
  (∀ p : WireProgram, p.code.length < 65536 → decodeProgram (encodeProgram p) = .ok p) ∧
  -- (1b) decodeProgram is the exact right inverse of encodeProgram
  (∀ bs : List UInt8, ∀ p : WireProgram, decodeProgram bs = .ok p → encodeProgram p = bs) ∧
  -- (1c) strictly injective on valid byte streams
  (∀ bs1 bs2 : List UInt8, ∀ p : WireProgram,
      decodeProgram bs1 = .ok p → decodeProgram bs2 = .ok p → bs1 = bs2) ∧
  -- (1d) rejects short headers
  (∀ bs : List UInt8, bs.length < 11 → decodeProgram bs = .error .headerTooShort) ∧
  -- (1e) rejects bad magic bytes
  (∀ m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 : UInt8, ∀ body : List UInt8,
      ¬([m0, m1, m2, m3] = wireMagic) →
      decodeProgram (m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body) =
        .error .badMagic) ∧
  -- (1f) rejects bad version bytes
  (∀ v0 v1 v2 v3 nf c0 c1 : UInt8, ∀ body : List UInt8,
      ¬([v0, v1, v2, v3] = wireVersion) →
      decodeProgram (wireMagic ++ [v0, v1, v2, v3, nf, c0, c1] ++ body) = .error .badVersion) ∧
  -- (1g) rejects trailing bytes
  (∀ p : WireProgram, p.code.length < 65536 →
      ∀ b : UInt8, ∀ extra : List UInt8,
        decodeProgram (encodeProgram p ++ (b :: extra)) = .error .trailingBytes) ∧
  -- (1h) rejects truncated prefixes
  (∀ p : WireProgram, p.code.length < 65536 →
      ∀ bs : List UInt8, bs.length < (encodeProgram p).length → bs <+: encodeProgram p →
        ∃ e : ParseError, decodeProgram bs = .error e) ∧
  -- (2) never traps, terminates within L steps, independent of excess fuel, bounded stack
  (∀ numFields maxStack : Nat, ∀ prog : List Instr, ∀ pkt : List UInt32,
      validateProgram numFields maxStack prog = true →
      pkt.length = numFields →
      (∃ v, exec maxStack prog pkt = .ok v) ∧
      (∀ fuel : Nat, prog.length ≤ fuel → ∃ v, execLoop maxStack prog pkt 0 [] fuel = .ok v) ∧
      (∀ fuel1 fuel2 : Nat, prog.length ≤ fuel1 → prog.length ≤ fuel2 →
        execLoop maxStack prog pkt 0 [] fuel1 = execLoop maxStack prog pkt 0 [] fuel2) ∧
      (∀ pc : Nat, ∀ stack : List Val,
        Reachable maxStack prog pkt pc stack → stack.length ≤ maxStack)) ∧
  -- (3a) the three policies pass static validation
  (validateProgram 6 64 httpsSshAllowCode = true ∧
   validateProgram 6 64 mtuFlagsGuardCode = true ∧
   validateProgram 6 64 compoundVlanCode = true) ∧
  -- (3b) the three policies round-trip through the canonical wire format
  (decodeProgram (encodeProgram httpsSshAllowProgram) = .ok httpsSshAllowProgram ∧
   decodeProgram (encodeProgram mtuFlagsGuardProgram) = .ok mtuFlagsGuardProgram ∧
   decodeProgram (encodeProgram compoundVlanProgram) = .ok compoundVlanProgram) ∧
  -- (3c) the three policies match their mathematical predicates for all six-field headers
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
             then .accept else .reject))

theorem formal_claim_proved : formal_claim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hlen
    exact decodeProgram_encodeProgram p hlen
  · intro bs p h
    exact encodeProgram_decodeProgram h
  · intro bs1 bs2 p h1 h2
    exact decodeProgram_injective h1 h2
  · intro bs h
    exact decodeProgram_rejects_short_header bs h
  · intro m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
    exact decodeProgram_rejects_bad_magic m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
  · intro v0 v1 v2 v3 nf c0 c1 body hbad
    exact decodeProgram_rejects_bad_version v0 v1 v2 v3 nf c0 c1 body hbad
  · intro p b extra hlen
    exact decodeProgram_rejects_trailing_bytes p hlen b extra
  · intro p bs hlen hlt hpref
    exact decodeProgram_rejects_truncated p hlen bs hlt hpref
  · intro numFields maxStack prog pkt hval hpkt
    refine ⟨validated_never_traps hval hpkt, ?_, ?_, ?_⟩
    · intro fuel hfuel
      exact validated_terminates_linear hval hpkt fuel hfuel
    · intro fuel1 fuel2 h1 h2
      exact validated_fuel_independent hval hpkt h1 h2
    · intro pc stack hreach
      exact validated_stack_bounded hval hpkt hreach
  · exact ⟨httpsSshAllow_valid, mtuFlagsGuard_valid, compoundVlan_valid⟩
  · exact ⟨httpsSshAllow_wire_roundtrip, mtuFlagsGuard_wire_roundtrip, compoundVlan_wire_roundtrip⟩
  · intro p0 p1 p2 p3 p4 p5
    exact ⟨httpsSshAllow_correct p0 p1 p2 p3 p4 p5,
           mtuFlagsGuard_correct p0 p1 p2 p3 p4 p5,
           compoundVlan_correct p0 p1 p2 p3 p4 p5⟩

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro h
    rcases h with ⟨hL, hR, hinj, hshort, hmagic, hver, htrail, htrunc, hsafety,
      ⟨hv1, hv2, hv3⟩, ⟨hr1, hr2, hr3⟩, hpol⟩
    refine ⟨hL, hR, hinj, hshort, ?_, ?_, ?_, ?_, hsafety, ⟨hv1, hv2, hv3⟩, ⟨hr1, hr2, hr3⟩,
      ?_, ?_, ?_⟩
    · intro m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
      exact hmagic m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
    · intro v0 v1 v2 v3 nf c0 c1 body hbad
      exact hver v0 v1 v2 v3 nf c0 c1 body hbad
    · intro p hlen b extra
      exact htrail p b extra hlen
    · intro p hlen bs hlt hpref
      exact htrunc p bs hlen hlt hpref
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).1
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).2.1
    · intro p0 p1 p2 p3 p4 p5
      exact (hpol p0 p1 p2 p3 p4 p5).2.2
  · intro h
    rcases h with ⟨hL, hR, hinj, hshort, hmagic, hver, htrail, htrunc, hsafety,
      ⟨hv1, hv2, hv3⟩, ⟨hr1, hr2, hr3⟩, hp1, hp2, hp3⟩
    refine ⟨hL, hR, hinj, hshort, ?_, ?_, ?_, ?_, hsafety, ⟨hv1, hv2, hv3⟩, ⟨hr1, hr2, hr3⟩, ?_⟩
    · intro m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
      exact hmagic m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 body hbad
    · intro v0 v1 v2 v3 nf c0 c1 body hbad
      exact hver v0 v1 v2 v3 nf c0 c1 body hbad
    · intro p b extra hlen
      exact htrail p hlen b extra
    · intro p bs hlen hlt hpref
      exact htrunc p hlen bs hlt hpref
    · intro p0 p1 p2 p3 p4 p5
      exact ⟨hp1 p0 p1 p2 p3 p4 p5, hp2 p0 p1 p2 p3 p4 p5, hp3 p0 p1 p2 p3 p4 p5⟩

theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end VerifiedWasmFilter
