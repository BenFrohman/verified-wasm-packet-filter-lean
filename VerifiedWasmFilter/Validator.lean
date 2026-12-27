/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.Syntax

namespace VerifiedWasmFilter

/-- Default maximum operand stack height enforced by the static validator. -/
def defaultMaxStack : Nat := 64

/-- Static abstract stack type (head = top of stack). -/
abbrev StackType := List ValType

/-- Result of abstractly type-checking a single instruction. -/
inductive StepTypeResult where
  | next (st' : StackType)
  | branch (delta : Nat) (st' : StackType)
  | halt
  deriving DecidableEq, Repr, BEq

/-- Abstract transfer function for a single instruction under field count and stack ceiling. -/
def stepType (numFields maxStack : Nat) (st : StackType) : Instr → Option StepTypeResult
  | .pushConst _ =>
      if st.length + 1 ≤ maxStack then some (.next (.u32 :: st)) else none
  | .loadField idx =>
      if idx.toNat < numFields && st.length + 1 ≤ maxStack then
        some (.next (.u32 :: st))
      else none
  | .add | .sub =>
      match st with
      | .u32 :: .u32 :: rest => some (.next (.u32 :: rest))
      | _ => none
  | .eq | .lt | .le =>
      match st with
      | .u32 :: .u32 :: rest => some (.next (.bool :: rest))
      | _ => none
  | .band | .bor =>
      match st with
      | .bool :: .bool :: rest => some (.next (.bool :: rest))
      | _ => none
  | .bnot =>
      match st with
      | .bool :: rest => some (.next (.bool :: rest))
      | _ => none
  | .dup =>
      match st with
      | t :: rest =>
          if st.length + 1 ≤ maxStack then some (.next (t :: t :: rest)) else none
      | [] => none
  | .drop =>
      match st with
      | _ :: rest => some (.next rest)
      | [] => none
  | .brIf delta =>
      match st with
      | .bool :: rest => some (.branch delta.toNat rest)
      | _ => none
  | .retAccept | .retReject =>
      some .halt

/-- Merge an inferred stack type into a type table slot at index `idx`. -/
def mergeSlot (tbl : List (Option StackType)) (idx : Nat) (st : StackType) :
    Option (List (Option StackType)) :=
  match tbl[idx]? with
  | none => none
  | some none => some (tbl.set idx (some st))
  | some (some existing) => if existing = st then some tbl else none

/-- Forward abstract-interpretation pass computing per-PC stack types (structurally recursive). -/
def inferTypesAux (numFields maxStack : Nat) (prog : List Instr) :
    Nat → Nat → List (Option StackType) → Option (List (Option StackType))
  | 0, _, tbl => some tbl
  | rem + 1, pc, tbl =>
      match prog[pc]?, tbl[pc]? with
      | some _, some none => inferTypesAux numFields maxStack prog rem (pc + 1) tbl
      | some instr, some (some st) =>
          if st.length ≤ maxStack then
            match stepType numFields maxStack st instr with
            | none => none
            | some .halt => inferTypesAux numFields maxStack prog rem (pc + 1) tbl
            | some (.next st') =>
                if pc + 1 < prog.length then
                  match mergeSlot tbl (pc + 1) st' with
                  | none => none
                  | some tbl' => inferTypesAux numFields maxStack prog rem (pc + 1) tbl'
                else none
            | some (.branch delta st') =>
                if pc + 1 < prog.length && pc + 1 + delta < prog.length then
                  match mergeSlot tbl (pc + 1) st' with
                  | none => none
                  | some tbl1 =>
                      match mergeSlot tbl1 (pc + 1 + delta) st' with
                      | none => none
                      | some tbl2 => inferTypesAux numFields maxStack prog rem (pc + 1) tbl2
                else none
          else none
      | _, _ => none

/-- Entry point for forward type inference from PC 0 with an empty stack. -/
def inferTypes (numFields maxStack : Nat) (prog : List Instr) :
    Option (List (Option StackType)) :=
  match prog with
  | [] => none
  | _ :: _ =>
      let init := (some [] :: List.replicate (prog.length - 1) none)
      inferTypesAux numFields maxStack prog prog.length 0 init

/-- Local verification condition for a single PC `pc` against a type table `tbl`. -/
def checkPc (numFields maxStack : Nat) (prog : List Instr)
    (tbl : List (Option StackType)) (pc : Nat) : Bool :=
  match prog[pc]?, tbl[pc]? with
  | some instr, some (some st) =>
      if st.length ≤ maxStack then
        match stepType numFields maxStack st instr with
        | none => false
        | some .halt => true
        | some (.next st') =>
            decide (pc + 1 < prog.length) && decide (tbl[pc + 1]? = some (some st'))
        | some (.branch delta st') =>
            decide (pc + 1 < prog.length) &&
            decide (tbl[pc + 1]? = some (some st')) &&
            decide (pc + 1 + delta < prog.length) &&
            decide (tbl[pc + 1 + delta]? = some (some st'))
      else false
  | some _, some none => true
  | _, _ => false

/-- Check `checkPc` across every `pc < n`. -/
def checkAllPcs (numFields maxStack : Nat) (prog : List Instr)
    (tbl : List (Option StackType)) : Nat → Bool
  | 0 => true
  | n + 1 => checkPc numFields maxStack prog tbl n && checkAllPcs numFields maxStack prog tbl n

/-- Global static certificate check for a type table `tbl`. -/
def checkTable (numFields maxStack : Nat) (prog : List Instr)
    (tbl : List (Option StackType)) : Bool :=
  decide (0 < prog.length) &&
  decide (tbl.length = prog.length) &&
  decide (tbl[0]? = some (some [])) &&
  checkAllPcs numFields maxStack prog tbl prog.length

/-- Static bytecode validator: infers stack types and checks the global certificate. -/
def validateProgram (numFields maxStack : Nat) (prog : List Instr) : Bool :=
  match inferTypes numFields maxStack prog with
  | none => false
  | some tbl => checkTable numFields maxStack prog tbl

-- ============================================================================
-- Validator Certificate Extraction Lemmas
-- ============================================================================

theorem checkAllPcs_sound {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} {n pc : Nat}
    (h : checkAllPcs numFields maxStack prog tbl n = true) (hlt : pc < n) :
    checkPc numFields maxStack prog tbl pc = true := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [checkAllPcs, Bool.and_eq_true] at h
      if hEq : pc = k then
        rw [hEq]; exact h.1
      else
        exact ih h.2 (by omega)

theorem validateProgram_witness {numFields maxStack : Nat} {prog : List Instr}
    (h : validateProgram numFields maxStack prog = true) :
    ∃ tbl, checkTable numFields maxStack prog tbl = true := by
  unfold validateProgram at h
  cases hinf : inferTypes numFields maxStack prog with
  | none => simp [hinf] at h
  | some tbl =>
      simp [hinf] at h
      exact ⟨tbl, h⟩

theorem checkTable_init {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} (h : checkTable numFields maxStack prog tbl = true) :
    0 < prog.length ∧ tbl.length = prog.length ∧ tbl[0]? = some (some []) := by
  simp only [checkTable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem checkTable_pc {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} (h : checkTable numFields maxStack prog tbl = true)
    {pc : Nat} (hlt : pc < prog.length) :
    checkPc numFields maxStack prog tbl pc = true := by
  simp only [checkTable, Bool.and_eq_true] at h
  exact checkAllPcs_sound h.2 hlt

/-- Empty programs are always rejected by the static validator. -/
theorem validateProgram_rejects_empty (numFields maxStack : Nat) :
    validateProgram numFields maxStack [] = false := by
  rfl

/-- Out-of-bounds field loads are always rejected by `stepType`. -/
theorem stepType_rejects_oob_field (numFields maxStack : Nat) (st : StackType)
    (idx : UInt8) (hoob : numFields ≤ idx.toNat) :
    stepType numFields maxStack st (.loadField idx) = none := by
  unfold stepType
  have : (idx.toNat < numFields) = false := by simp; omega
  simp [this]

/-- Stack-overflowing constant pushes are always rejected by `stepType`. -/
theorem stepType_rejects_stack_overflow (numFields maxStack : Nat) (st : StackType)
    (v : UInt32) (hfull : maxStack < st.length + 1) :
    stepType numFields maxStack st (.pushConst v) = none := by
  unfold stepType
  have : ¬(st.length + 1 ≤ maxStack) := by omega
  simp [this]

end VerifiedWasmFilter
