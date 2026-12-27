/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/

namespace VerifiedWasmFilter

/-- Value types tracked by the static bytecode validator. -/
inductive ValType where
  | u32
  | bool
  deriving DecidableEq, Repr, BEq

/-- Runtime stack values in the packet filter virtual machine. -/
inductive Val where
  | u32 (v : UInt32)
  | bool (b : Bool)
  deriving DecidableEq, Repr, BEq

/-- Map a runtime value to its static type. -/
def Val.typeOf : Val → ValType
  | .u32 _ => .u32
  | .bool _ => .bool

/-- WebAssembly-inspired stateless packet-filter bytecode instructions. -/
inductive Instr where
  | pushConst (v : UInt32)
  | loadField (idx : UInt8)
  | add
  | sub
  | eq
  | lt
  | le
  | band
  | bor
  | bnot
  | dup
  | drop
  | brIf (delta : UInt16)
  | retAccept
  | retReject
  deriving DecidableEq, Repr, BEq

/-- A wire-format program pairs the declared packet field count with its instruction list. -/
structure WireProgram where
  numFields : UInt8
  code : List Instr
  deriving DecidableEq, Repr, BEq

/-- Error codes returned by the canonical binary parser. -/
inductive ParseError where
  | headerTooShort
  | badMagic
  | badVersion
  | unknownOpcode (op : UInt8)
  | truncated
  | trailingBytes
  deriving DecidableEq, Repr, BEq

/-- Canonical WebAssembly-style 4-byte magic header (\0asm). -/
def wireMagic : List UInt8 := [0x00, 0x61, 0x73, 0x6D]

/-- Canonical 4-byte little-endian version 1 header. -/
def wireVersion : List UInt8 := [0x01, 0x00, 0x00, 0x00]

/-- Encode a 16-bit unsigned integer in canonical little-endian byte order. -/
def encodeUInt16LE (v : UInt16) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256),
    UInt8.ofNat ((v.toNat / 256) % 256) ]

/-- Decode a 16-bit unsigned integer from little-endian bytes. -/
def decodeUInt16LE : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
      some (UInt16.ofNat (b0.toNat + 256 * b1.toNat), rest)
  | _ => none

/-- Encode a 32-bit unsigned integer in canonical little-endian byte order. -/
def encodeUInt32LE (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256),
    UInt8.ofNat ((v.toNat / 256) % 256),
    UInt8.ofNat ((v.toNat / 65536) % 256),
    UInt8.ofNat ((v.toNat / 16777216) % 256) ]

/-- Decode a 32-bit unsigned integer from little-endian bytes. -/
def decodeUInt32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat), rest)
  | _ => none

/-- Encode a single instruction into its canonical byte sequence. -/
def encodeInstr : Instr → List UInt8
  | .pushConst v => 0x01 :: encodeUInt32LE v
  | .loadField idx => [0x02, idx]
  | .add => [0x10]
  | .sub => [0x11]
  | .eq => [0x20]
  | .lt => [0x21]
  | .le => [0x22]
  | .band => [0x30]
  | .bor => [0x31]
  | .bnot => [0x32]
  | .dup => [0x40]
  | .drop => [0x41]
  | .brIf delta => 0x50 :: encodeUInt16LE delta
  | .retAccept => [0x60]
  | .retReject => [0x61]

/-- Decode a single instruction from the front of a byte list. -/
def decodeInstr : List UInt8 → Except ParseError (Instr × List UInt8)
  | [] => .error .truncated
  | op :: rest =>
      match op with
      | 0x01 =>
        match decodeUInt32LE rest with
        | some (v, rest') => .ok (.pushConst v, rest')
        | none => .error .truncated
      | 0x02 =>
        match rest with
        | idx :: rest' => .ok (.loadField idx, rest')
        | [] => .error .truncated
      | 0x10 => .ok (.add, rest)
      | 0x11 => .ok (.sub, rest)
      | 0x20 => .ok (.eq, rest)
      | 0x21 => .ok (.lt, rest)
      | 0x22 => .ok (.le, rest)
      | 0x30 => .ok (.band, rest)
      | 0x31 => .ok (.bor, rest)
      | 0x32 => .ok (.bnot, rest)
      | 0x40 => .ok (.dup, rest)
      | 0x41 => .ok (.drop, rest)
      | 0x50 =>
        match decodeUInt16LE rest with
        | some (d, rest') => .ok (.brIf d, rest')
        | none => .error .truncated
      | 0x60 => .ok (.retAccept, rest)
      | 0x61 => .ok (.retReject, rest)
      | _ => .error (.unknownOpcode op)

/-- Encode a list of instructions by concatenating their canonical encodings. -/
def encodeInstrs : List Instr → List UInt8
  | [] => []
  | i :: is => encodeInstr i ++ encodeInstrs is

/-- Decode exactly `n` instructions from the front of a byte list. -/
def decodeInstrs : Nat → List UInt8 → Except ParseError (List Instr × List UInt8)
  | 0, bs => .ok ([], bs)
  | n + 1, bs => do
      let (i, rest) ← decodeInstr bs
      let (is, rest') ← decodeInstrs n rest
      pure (i :: is, rest')

/-- Encode a `WireProgram` into the canonical binary wire format. -/
def encodeProgram (p : WireProgram) : List UInt8 :=
  wireMagic ++ wireVersion ++ [p.numFields] ++ encodeUInt16LE (UInt16.ofNat p.code.length) ++ encodeInstrs p.code

/-- Decode a canonical binary wire format buffer into a `WireProgram`. -/
def decodeProgram (bs : List UInt8) : Except ParseError WireProgram :=
  match bs with
  | m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body =>
      if [m0, m1, m2, m3] != wireMagic then
        .error .badMagic
      else if [v0, v1, v2, v3] != wireVersion then
        .error .badVersion
      else
        let count := c0.toNat + 256 * c1.toNat
        match decodeInstrs count body with
        | .error e => .error e
        | .ok (code, []) => .ok { numFields := nf, code := code }
        | .ok (_, _ :: _) => .error .trailingBytes
  | _ => .error .headerTooShort

-- ============================================================================
-- Helper arithmetic lemmas for UInt8 / UInt16 / UInt32
-- ============================================================================

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt h]

private theorem uint16_toNat_ofNat_lt {n : Nat} (h : n < 65536) : (UInt16.ofNat n).toNat = n := by
  simp [UInt16.toNat, UInt16.ofNat, Nat.mod_eq_of_lt h]

private theorem uint32_toNat_ofNat_lt {n : Nat} (h : n < 4294967296) : (UInt32.ofNat n).toNat = n := by
  simp [UInt32.toNat, UInt32.ofNat, Nat.mod_eq_of_lt h]

private theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b := by
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem uint32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

-- ============================================================================
-- Binary Encoding / Parsing Theorems
-- ============================================================================

theorem decodeUInt16LE_encodeUInt16LE (v : UInt16) (rest : List UInt8) :
    decodeUInt16LE (encodeUInt16LE v ++ rest) = some (v, rest) := by
  simp only [encodeUInt16LE, decodeUInt16LE, List.cons_append, List.nil_append]
  congr 1
  apply Prod.ext
  · dsimp only
    apply uint16_eq_of_toNat
    have hv : v.toNat < 65536 := v.toBitVec.isLt
    rw [uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega), uint16_toNat_ofNat_lt (by omega)]
    omega
  · rfl

theorem encodeUInt16LE_decodeUInt16LE {bs rest : List UInt8} {v : UInt16}
    (h : decodeUInt16LE bs = some (v, rest)) :
    encodeUInt16LE v ++ rest = bs := by
  cases bs with
  | nil => simp [decodeUInt16LE] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [decodeUInt16LE] at h
    | cons b1 t1 =>
      simp only [decodeUInt16LE, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [encodeUInt16LE, List.cons_append, List.nil_append]
      have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
      have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
      rw [uint16_toNat_ofNat_lt (by omega)]
      have h0 : UInt8.ofNat ((b0.toNat + 256 * b1.toNat) % 256) = b0 := by
        apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
      have h1 : UInt8.ofNat (((b0.toNat + 256 * b1.toNat) / 256) % 256) = b1 := by
        apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
      rw [h0, h1]

theorem decodeUInt32LE_encodeUInt32LE (v : UInt32) (rest : List UInt8) :
    decodeUInt32LE (encodeUInt32LE v ++ rest) = some (v, rest) := by
  simp only [encodeUInt32LE, decodeUInt32LE, List.cons_append, List.nil_append]
  congr 1
  apply Prod.ext
  · dsimp only
    apply uint32_eq_of_toNat
    have hv : v.toNat < 4294967296 := v.toBitVec.isLt
    rw [uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega),
        uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega),
        uint32_toNat_ofNat_lt (by omega)]
    omega
  · rfl

theorem encodeUInt32LE_decodeUInt32LE {bs rest : List UInt8} {v : UInt32}
    (h : decodeUInt32LE bs = some (v, rest)) :
    encodeUInt32LE v ++ rest = bs := by
  cases bs with
  | nil => simp [decodeUInt32LE] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [decodeUInt32LE] at h
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [decodeUInt32LE] at h
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [decodeUInt32LE] at h
        | cons b3 t3 =>
          simp only [decodeUInt32LE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [encodeUInt32LE, List.cons_append, List.nil_append]
          have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
          have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
          have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
          have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
          rw [uint32_toNat_ofNat_lt (by omega)]
          have h0 : UInt8.ofNat ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 256) = b0 := by
            apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
          have h1 : UInt8.ofNat (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 256) % 256) = b1 := by
            apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
          have h2 : UInt8.ofNat (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 65536) % 256) = b2 := by
            apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
          have h3 : UInt8.ofNat (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 16777216) % 256) = b3 := by
            apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
          rw [h0, h1, h2, h3]

theorem decodeInstr_encodeInstr (i : Instr) (rest : List UInt8) :
    decodeInstr (encodeInstr i ++ rest) = .ok (i, rest) := by
  cases i with
  | pushConst v =>
      simp only [encodeInstr, List.cons_append, decodeInstr, decodeUInt32LE_encodeUInt32LE]
  | loadField idx => rfl
  | add => rfl
  | sub => rfl
  | eq => rfl
  | lt => rfl
  | le => rfl
  | band => rfl
  | bor => rfl
  | bnot => rfl
  | dup => rfl
  | drop => rfl
  | brIf delta =>
      simp only [encodeInstr, List.cons_append, decodeInstr, decodeUInt16LE_encodeUInt16LE]
  | retAccept => rfl
  | retReject => rfl

theorem encodeInstr_decodeInstr {bs rest : List UInt8} {i : Instr}
    (h : decodeInstr bs = .ok (i, rest)) :
    encodeInstr i ++ rest = bs := by
  cases bs with
  | nil => simp [decodeInstr] at h
  | cons op t =>
    simp only [decodeInstr] at h
    split at h
    · cases hdec : decodeUInt32LE t with
      | none => simp [hdec] at h
      | some p =>
        rcases p with ⟨v, rest'⟩
        simp only [hdec, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [encodeInstr, List.cons_append]
        rw [encodeUInt32LE_decodeUInt32LE hdec]
    · cases t with
      | nil => simp at h
      | cons idx rest' =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · cases hdec : decodeUInt16LE t with
      | none => simp [hdec] at h
      | some p =>
        rcases p with ⟨d, rest'⟩
        simp only [hdec, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [encodeInstr, List.cons_append]
        rw [encodeUInt16LE_decodeUInt16LE hdec]
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · cases h

theorem decodeInstrs_encodeInstrs (code : List Instr) (rest : List UInt8) :
    decodeInstrs code.length (encodeInstrs code ++ rest) = .ok (code, rest) := by
  induction code with
  | nil => rfl
  | cons i is ih =>
      simp only [List.length_cons, encodeInstrs, List.append_assoc, decodeInstrs, bind, Except.bind]
      rw [decodeInstr_encodeInstr]
      simp only [ih, pure, Except.pure]

theorem encodeInstrs_decodeInstrs {n : Nat} {bs rest : List UInt8} {code : List Instr}
    (h : decodeInstrs n bs = .ok (code, rest)) :
    code.length = n ∧ encodeInstrs code ++ rest = bs := by
  induction n generalizing bs code with
  | zero =>
      simp [decodeInstrs] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      simp only [decodeInstrs, bind, Except.bind] at h
      cases h1 : decodeInstr bs with
      | error e => simp [h1] at h
      | ok p1 =>
        rcases p1 with ⟨i, r1⟩
        simp only [h1] at h
        cases h2 : decodeInstrs n r1 with
        | error e => simp [h2] at h
        | ok p2 =>
          rcases p2 with ⟨is, r2⟩
          simp only [h2, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih h2 with ⟨hlen, henc⟩
          constructor
          · simp [hlen]
          · simp only [encodeInstrs, List.append_assoc, henc]
            exact encodeInstr_decodeInstr h1

/-- Exact round-trip: encoding then decoding recovers every valid `WireProgram`. -/
theorem decodeProgram_encodeProgram (p : WireProgram) (hlen : p.code.length < 65536) :
    decodeProgram (encodeProgram p) = .ok p := by
  simp only [encodeProgram, wireMagic, wireVersion, encodeUInt16LE, List.cons_append, List.nil_append,
    decodeProgram, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hcount :
      (UInt8.ofNat ((UInt16.ofNat p.code.length).toNat % 256)).toNat +
      256 * (UInt8.ofNat (((UInt16.ofNat p.code.length).toNat / 256) % 256)).toNat = p.code.length := by
    rw [uint16_toNat_ofNat_lt hlen, uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega)]
    omega
  rw [hcount]
  have hdec := decodeInstrs_encodeInstrs p.code []
  rw [List.append_nil] at hdec
  rw [hdec]

/-- Reverse round-trip (strict canonicality / non-malleability): any byte stream that decodes
    to `p` is byte-for-byte identical to `encodeProgram p`. -/
theorem encodeProgram_decodeProgram {bs : List UInt8} {p : WireProgram}
    (h : decodeProgram bs = .ok p) :
    encodeProgram p = bs := by
  match bs with
  | m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body =>
      simp only [decodeProgram] at h
      by_cases hm : ([m0, m1, m2, m3] != wireMagic) = true
      · simp [hm] at h
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hv : ([v0, v1, v2, v3] != wireVersion) = true
        · simp [hv] at h
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          have hm' : [m0, m1, m2, m3] = wireMagic := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hm
            exact hm
          have hv' : [v0, v1, v2, v3] = wireVersion := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hv
            exact hv
          cases hdec : decodeInstrs (c0.toNat + 256 * c1.toNat) body with
          | error e => simp [hdec] at h
          | ok res =>
            rcases res with ⟨code, tail⟩
            cases tail with
            | cons _ _ => simp [hdec] at h
            | nil =>
              simp only [hdec, Except.ok.injEq] at h
              subst h
              rcases encodeInstrs_decodeInstrs hdec with ⟨hlen, henc⟩
              rw [List.append_nil] at henc
              simp only [encodeProgram, encodeUInt16LE, ← hm', ← hv', List.cons_append, List.nil_append, henc]
              have hc0 : c0.toNat < 256 := c0.toBitVec.isLt
              have hc1 : c1.toNat < 256 := c1.toBitVec.isLt
              rw [hlen, uint16_toNat_ofNat_lt (by omega)]
              have h0 : UInt8.ofNat ((c0.toNat + 256 * c1.toNat) % 256) = c0 := by
                apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
              have h1 : UInt8.ofNat (((c0.toNat + 256 * c1.toNat) / 256) % 256) = c1 := by
                apply uint8_eq_of_toNat; rw [uint8_toNat_ofNat_lt (by omega)]; omega
              rw [h0, h1]
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _] =>
      simp [decodeProgram] at h

/-- Strict non-malleability / zero parser confusion: two distinct byte streams can never
    decode to the same `WireProgram`. -/
theorem decodeProgram_injective {bs1 bs2 : List UInt8} {p : WireProgram}
    (h1 : decodeProgram bs1 = .ok p) (h2 : decodeProgram bs2 = .ok p) :
    bs1 = bs2 := by
  rw [← encodeProgram_decodeProgram h1, encodeProgram_decodeProgram h2]

/-- The parser rejects any buffer shorter than the 11-byte header. -/
theorem decodeProgram_rejects_short_header (bs : List UInt8) (h : bs.length < 11) :
    decodeProgram bs = .error .headerTooShort := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h; omega

/-- The parser rejects any buffer with a non-canonical 4-byte magic header. -/
theorem decodeProgram_rejects_bad_magic (m0 m1 m2 m3 v0 v1 v2 v3 nf c0 c1 : UInt8)
    (body : List UInt8) (hbad : [m0, m1, m2, m3] ≠ wireMagic) :
    decodeProgram (m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body) =
      .error .badMagic := by
  simp only [decodeProgram]
  have : ([m0, m1, m2, m3] != wireMagic) = true := by simp [hbad]
  simp [this]

/-- The parser rejects any buffer with a non-canonical 4-byte version header. -/
theorem decodeProgram_rejects_bad_version (v0 v1 v2 v3 nf c0 c1 : UInt8)
    (body : List UInt8) (hbad : [v0, v1, v2, v3] ≠ wireVersion) :
    decodeProgram (wireMagic ++ [v0, v1, v2, v3, nf, c0, c1] ++ body) =
      .error .badVersion := by
  simp only [wireMagic, List.cons_append, List.nil_append, decodeProgram, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have : ([v0, v1, v2, v3] != wireVersion) = true := by simp [hbad]
  simp [this]

/-- The parser rejects any valid encoded program followed by one or more trailing bytes. -/
theorem decodeProgram_rejects_trailing_bytes (p : WireProgram) (hlen : p.code.length < 65536)
    (b : UInt8) (extra : List UInt8) :
    decodeProgram (encodeProgram p ++ (b :: extra)) = .error .trailingBytes := by
  simp only [encodeProgram, wireMagic, wireVersion, encodeUInt16LE, List.cons_append, List.nil_append,
    decodeProgram, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hcount :
      (UInt8.ofNat ((UInt16.ofNat p.code.length).toNat % 256)).toNat +
      256 * (UInt8.ofNat (((UInt16.ofNat p.code.length).toNat / 256) % 256)).toNat = p.code.length := by
    rw [uint16_toNat_ofNat_lt hlen, uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega)]
    omega
  rw [hcount, decodeInstrs_encodeInstrs]

/-- Every decoded program has instruction count strictly less than 65536. -/
theorem decodeProgram_length_lt {bs : List UInt8} {p : WireProgram}
    (h : decodeProgram bs = .ok p) :
    p.code.length < 65536 := by
  match bs with
  | m0 :: m1 :: m2 :: m3 :: v0 :: v1 :: v2 :: v3 :: nf :: c0 :: c1 :: body =>
      simp only [decodeProgram] at h
      by_cases hm : ([m0, m1, m2, m3] != wireMagic) = true
      · simp [hm] at h
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hv : ([v0, v1, v2, v3] != wireVersion) = true
        · simp [hv] at h
        · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          cases hdec : decodeInstrs (c0.toNat + 256 * c1.toNat) body with
          | error e => simp [hdec] at h
          | ok res =>
            rcases res with ⟨code, tail⟩
            cases tail with
            | cons _ _ => simp [hdec] at h
            | nil =>
              simp only [hdec, Except.ok.injEq] at h
              subst h
              rcases encodeInstrs_decodeInstrs hdec with ⟨hlen, _⟩
              have hc0 : c0.toNat < 256 := c0.toBitVec.isLt
              have hc1 : c1.toNat < 256 := c1.toBitVec.isLt
              dsimp only
              omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _] =>
      simp [decodeProgram] at h

/-- The parser rejects any valid encoded program truncated by one or more bytes. -/
theorem decodeProgram_rejects_truncated (p : WireProgram) (hlen : p.code.length < 65536)
    (bs : List UInt8) (hlt : bs.length < (encodeProgram p).length)
    (hpref : bs <+: encodeProgram p) :
    ∃ e, decodeProgram bs = .error e := by
  cases h : decodeProgram bs with
  | error e => exact ⟨e, rfl⟩
  | ok p' =>
      exfalso
      have heq := encodeProgram_decodeProgram h
      have hp'lt := decodeProgram_length_lt h
      rcases hpref with ⟨suffix, hsuf⟩
      have hlen_bs : 11 ≤ bs.length := by
        if hlt11 : bs.length < 11 then
          have hshort := decodeProgram_rejects_short_header bs hlt11
          rw [hshort] at h
          cases h
        else
          omega
      have h1 : bs.length + suffix.length = (encodeProgram p).length := by
        rw [← hsuf, List.length_append]
      have hsuf_ne : suffix ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at h1
        omega
      have hdrop : bs.drop 11 ++ suffix = (encodeProgram p).drop 11 := by
        rw [← hsuf, List.drop_append_of_le_length hlen_bs]
      have htake : bs.take 11 = (encodeProgram p).take 11 := by
        rw [← hsuf, List.take_append_of_le_length hlen_bs]
      have hbody_p : (encodeProgram p).drop 11 = encodeInstrs p.code := by
        simp [encodeProgram, wireMagic, wireVersion, encodeUInt16LE]
      have hbody_p' : bs.drop 11 = encodeInstrs p'.code := by
        rw [← heq]
        simp [encodeProgram, wireMagic, wireVersion, encodeUInt16LE]
      have hlen_eq : p'.code.length = p.code.length := by
        have h9 : bs[9]? = (encodeProgram p)[9]? := by
          have := congrArg (fun l => l[9]?) htake
          simpa [List.getElem?_take] using this
        have h10 : bs[10]? = (encodeProgram p)[10]? := by
          have := congrArg (fun l => l[10]?) htake
          simpa [List.getElem?_take] using this
        rw [← heq] at h9 h10
        simp only [encodeProgram, wireMagic, wireVersion, encodeUInt16LE, List.cons_append,
          List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h9 h10
        have h9n := congrArg UInt8.toNat h9
        have h10n := congrArg UInt8.toNat h10
        rw [uint16_toNat_ofNat_lt hp'lt, uint16_toNat_ofNat_lt hlen,
            uint8_toNat_ofNat_lt (by omega), uint8_toNat_ofNat_lt (by omega)] at h9n h10n
        omega
      rw [hbody_p, hbody_p'] at hdrop
      have hd1 := decodeInstrs_encodeInstrs p'.code suffix
      rw [hlen_eq, hdrop] at hd1
      have hd2 := decodeInstrs_encodeInstrs p.code []
      rw [List.append_nil] at hd2
      rw [hd2] at hd1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hd1
      exact hsuf_ne hd1.2.symm

end VerifiedWasmFilter
