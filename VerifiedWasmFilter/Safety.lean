/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.VM

namespace VerifiedWasmFilter

/-- Helper: extract concrete typed values from a stack matching a static `StackType`. -/
private theorem stack_match_u32_u32 {stack : List Val} {rest : StackType}
    (h : stack.map Val.typeOf = .u32 :: .u32 :: rest) :
    ∃ (b a : UInt32) (tl : List Val), stack = .u32 b :: .u32 a :: tl ∧ tl.map Val.typeOf = rest := by
  cases stack with
  | nil => simp at h
  | cons v1 t1 =>
    cases t1 with
    | nil => simp at h
    | cons v2 tl =>
      cases v1 with
      | bool _ => simp [Val.typeOf] at h
      | u32 b =>
        cases v2 with
        | bool _ => simp [Val.typeOf] at h
        | u32 a =>
          simp [Val.typeOf] at h
          exact ⟨b, a, tl, rfl, h⟩

private theorem stack_match_bool_bool {stack : List Val} {rest : StackType}
    (h : stack.map Val.typeOf = .bool :: .bool :: rest) :
    ∃ (b a : Bool) (tl : List Val), stack = .bool b :: .bool a :: tl ∧ tl.map Val.typeOf = rest := by
  cases stack with
  | nil => simp at h
  | cons v1 t1 =>
    cases t1 with
    | nil => simp at h
    | cons v2 tl =>
      cases v1 with
      | u32 _ => simp [Val.typeOf] at h
      | bool b =>
        cases v2 with
        | u32 _ => simp [Val.typeOf] at h
        | bool a =>
          simp [Val.typeOf] at h
          exact ⟨b, a, tl, rfl, h⟩

private theorem stack_match_bool {stack : List Val} {rest : StackType}
    (h : stack.map Val.typeOf = .bool :: rest) :
    ∃ (b : Bool) (tl : List Val), stack = .bool b :: tl ∧ tl.map Val.typeOf = rest := by
  cases stack with
  | nil => simp at h
  | cons v1 tl =>
    cases v1 with
    | u32 _ => simp [Val.typeOf] at h
    | bool b =>
      simp [Val.typeOf] at h
      exact ⟨b, tl, rfl, h⟩

private theorem stack_match_cons {stack : List Val} {t : ValType} {rest : StackType}
    (h : stack.map Val.typeOf = t :: rest) :
    ∃ (v : Val) (tl : List Val), stack = v :: tl ∧ v.typeOf = t ∧ tl.map Val.typeOf = rest := by
  cases stack with
  | nil => simp at h
  | cons v tl =>
    simp at h
    exact ⟨v, tl, rfl, h.1, h.2⟩

/-- Core single-step preservation and progress theorem for a certified type table. -/
theorem step_validated_safe {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} {pkt : List UInt32}
    (htbl : checkTable numFields maxStack prog tbl = true)
    (hpkt : pkt.length = numFields)
    {pc : Nat} {st : StackType} {stack : List Val}
    (hpc : pc < prog.length)
    (hslot : tbl[pc]? = some (some st))
    (htype : stack.map Val.typeOf = st) :
    (∃ v, step maxStack prog pkt pc stack = .done v) ∨
    (∃ pc' stack' st',
      step maxStack prog pkt pc stack = .cont pc' stack' ∧
      pc < pc' ∧ pc' < prog.length ∧
      tbl[pc']? = some (some st') ∧
      stack'.map Val.typeOf = st' ∧
      stack'.length ≤ maxStack) := by
  have hcp := checkTable_pc htbl hpc
  have hlen : stack.length = st.length := by
    rw [← htype, List.length_map]
  have hprog : prog[pc]? = some prog[pc] := List.getElem?_eq_getElem hpc
  unfold checkPc at hcp
  rw [hprog, hslot] at hcp
  dsimp only at hcp
  by_cases hst_le : st.length ≤ maxStack
  · simp only [hst_le, ↓reduceIte] at hcp
    cases hst : stepType numFields maxStack st prog[pc] with
    | none => simp [hst] at hcp
    | some res =>
      simp only [hst] at hcp
      cases hinstr : prog[pc] with
      | pushConst v =>
        simp only [hinstr, stepType] at hst
        by_cases hcap : st.length + 1 ≤ maxStack
        · simp only [hcap, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          right
          have hcap' : stack.length + 1 ≤ maxStack := by omega
          refine ⟨pc + 1, .u32 v :: stack, .u32 :: st, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr, hcap']
          · simp [Val.typeOf, htype]
          · simp; omega
        · simp [hcap] at hst
      | loadField idx =>
        simp only [hinstr, stepType] at hst
        by_cases hcond : (idx.toNat < numFields && st.length + 1 ≤ maxStack) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hcp
          right
          have hcap' : stack.length + 1 ≤ maxStack := by omega
          have hidx : idx.toNat < pkt.length := by omega
          have hget : pkt[idx.toNat]? = some pkt[idx.toNat] := List.getElem?_eq_getElem hidx
          refine ⟨pc + 1, .u32 pkt[idx.toNat] :: stack, .u32 :: st, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr, hcap', hget]
          · simp [Val.typeOf, htype]
          · simp; omega
        · simp [hcond] at hst
      | add =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .u32 :: .u32 :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_u32_u32 htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .u32 (a + b) :: tl, .u32 :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .bool :: _ :: _, hst, _, _ | .u32 :: .bool :: _, hst, _, _ =>
          simp at hst
      | sub =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .u32 :: .u32 :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_u32_u32 htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .u32 (a - b) :: tl, .u32 :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .bool :: _ :: _, hst, _, _ | .u32 :: .bool :: _, hst, _, _ =>
          simp at hst
      | eq =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .u32 :: .u32 :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_u32_u32 htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (a == b) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .bool :: _ :: _, hst, _, _ | .u32 :: .bool :: _, hst, _, _ =>
          simp at hst
      | lt =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .u32 :: .u32 :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_u32_u32 htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (decide (a < b)) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .bool :: _ :: _, hst, _, _ | .u32 :: .bool :: _, hst, _, _ =>
          simp at hst
      | le =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .u32 :: .u32 :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_u32_u32 htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (decide (a ≤ b)) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .bool :: _ :: _, hst, _, _ | .u32 :: .bool :: _, hst, _, _ =>
          simp at hst
      | band =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .bool :: .bool :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_bool_bool htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (a && b) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .u32 :: _ :: _, hst, _, _ | .bool :: .u32 :: _, hst, _, _ =>
          simp at hst
      | bor =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .bool :: .bool :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_bool_bool htype with ⟨b, a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (a || b) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | [_], hst, _, _ | .u32 :: _ :: _, hst, _, _ | .bool :: .u32 :: _, hst, _, _ =>
          simp at hst
      | bnot =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .bool :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_bool htype with ⟨a, tl, rfl, htl⟩
          right
          refine ⟨pc + 1, .bool (!a) :: tl, .bool :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
          · simp [step, hprog, hinstr]
          · simp [Val.typeOf, htl]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | .u32 :: _, hst, _, _ =>
          simp at hst
      | dup =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | t :: rest, hst, htype, hlen =>
          by_cases hcap : rest.length + 1 + 1 ≤ maxStack
          · simp only [List.length_cons, hcap, ↓reduceIte, Option.some.injEq] at hst; subst hst
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
            rcases stack_match_cons htype with ⟨v, tl, rfl, hvt, htl⟩
            right
            have hcap' : tl.length + 1 + 1 ≤ maxStack := by simp at hlen; omega
            refine ⟨pc + 1, v :: v :: tl, t :: t :: rest, ?_, by omega, hcp.1, hcp.2, ?_, ?_⟩
            · simp [step, hprog, hinstr, hcap']
            · simp [hvt, htl]
            · simp; omega
          · simp only [List.length_cons, hcap, ↓reduceIte] at hst; cases hst
        | [], hst, _, _ => simp at hst
      | drop =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | t :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_cons htype with ⟨v, tl, rfl, _, htl⟩
          right
          refine ⟨pc + 1, tl, rest, ?_, by omega, hcp.1, hcp.2, htl, ?_⟩
          · simp [step, hprog, hinstr]
          · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ => simp at hst
      | brIf delta =>
        simp only [hinstr, stepType] at hst
        match st, hst, htype, hlen with
        | .bool :: rest, hst, htype, hlen =>
          simp only [Option.some.injEq] at hst; subst hst
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
          rcases stack_match_bool htype with ⟨cond, tl, rfl, htl⟩
          right
          cases cond with
          | true =>
            refine ⟨pc + 1 + delta.toNat, tl, rest, ?_, by omega, hcp.1.2, hcp.2, htl, ?_⟩
            · simp [step, hprog, hinstr, hcp.1.2]
            · simp at hlen hst_le ⊢; omega
          | false =>
            refine ⟨pc + 1, tl, rest, ?_, by omega, hcp.1.1.1, hcp.1.1.2, htl, ?_⟩
            · simp [step, hprog, hinstr, hcp.1.1.1]
            · simp at hlen hst_le ⊢; omega
        | [], hst, _, _ | .u32 :: _, hst, _, _ =>
          simp at hst
      | retAccept =>
        left; exact ⟨.accept, by simp [step, hprog, hinstr]⟩
      | retReject =>
        left; exact ⟨.reject, by simp [step, hprog, hinstr]⟩
  · simp [hst_le] at hcp

/-- Bounded-fuel termination from any well-typed state when `prog.length - pc ≤ fuel`. -/
theorem execLoop_validated_terminates {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} {pkt : List UInt32}
    (htbl : checkTable numFields maxStack prog tbl = true)
    (hpkt : pkt.length = numFields)
    (fuel : Nat) :
    ∀ {pc : Nat} {st : StackType} {stack : List Val},
      pc < prog.length →
      prog.length - pc ≤ fuel →
      tbl[pc]? = some (some st) →
      stack.map Val.typeOf = st →
      ∃ v, execLoop maxStack prog pkt pc stack fuel = .ok v := by
  induction fuel with
  | zero =>
      intro pc st stack hpc hfuel _ _
      omega
  | succ k ih =>
      intro pc st stack hpc hfuel hslot htype
      rcases step_validated_safe htbl hpkt hpc hslot htype with
        ⟨v, hdone⟩ | ⟨pc', stack', st', hcont, hlt, hpc', hslot', htype', _⟩
      · exact ⟨v, by simp [execLoop, hdone]⟩
      · simp only [execLoop, hcont]
        exact ih hpc' (by omega) hslot' htype'

/-- **Linear-Time Termination (Anti-DoS Fuel Bound):** Every statically validated program of
    length `L` terminates with an `.ok` verdict using any fuel `≥ L`. -/
theorem validated_terminates_linear {numFields maxStack : Nat} {prog : List Instr}
    {pkt : List UInt32}
    (hval : validateProgram numFields maxStack prog = true)
    (hpkt : pkt.length = numFields)
    (fuel : Nat) (hfuel : prog.length ≤ fuel) :
    ∃ v, execLoop maxStack prog pkt 0 [] fuel = .ok v := by
  rcases validateProgram_witness hval with ⟨tbl, htbl⟩
  rcases checkTable_init htbl with ⟨hpos, _, h0⟩
  exact execLoop_validated_terminates htbl hpkt fuel hpos (by omega) h0 rfl

/-- **Static Validator Soundness (Zero-Trap Theorem):** Every statically validated program
    always produces `.ok v` under `exec` and never traps for any reason. -/
theorem validated_never_traps {numFields maxStack : Nat} {prog : List Instr}
    {pkt : List UInt32}
    (hval : validateProgram numFields maxStack prog = true)
    (hpkt : pkt.length = numFields) :
    ∃ v, exec maxStack prog pkt = .ok v := by
  exact validated_terminates_linear hval hpkt (prog.length + 1) (by omega)

/-- Corollary: no trap reason can ever occur on a validated program. -/
theorem validated_no_trap_reason {numFields maxStack : Nat} {prog : List Instr}
    {pkt : List UInt32}
    (hval : validateProgram numFields maxStack prog = true)
    (hpkt : pkt.length = numFields) (r : TrapReason) :
    exec maxStack prog pkt ≠ .trap r := by
  rcases validated_never_traps hval hpkt with ⟨v, hv⟩
  rw [hv]
  intro h
  cases h

/-- Fuel independence: once fuel is at least `prog.length - pc`, extra fuel does not change
    the verdict. -/
theorem execLoop_fuel_independent {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} {pkt : List UInt32}
    (htbl : checkTable numFields maxStack prog tbl = true)
    (hpkt : pkt.length = numFields)
    (fuel1 : Nat) :
    ∀ {fuel2 pc : Nat} {st : StackType} {stack : List Val},
      pc < prog.length →
      prog.length - pc ≤ fuel1 →
      prog.length - pc ≤ fuel2 →
      tbl[pc]? = some (some st) →
      stack.map Val.typeOf = st →
      execLoop maxStack prog pkt pc stack fuel1 = execLoop maxStack prog pkt pc stack fuel2 := by
  induction fuel1 with
  | zero =>
      intro fuel2 pc st stack hpc h1 _ _ _
      omega
  | succ k1 ih =>
      intro fuel2 pc st stack hpc h1 h2 hslot htype
      cases fuel2 with
      | zero => omega
      | succ k2 =>
        rcases step_validated_safe htbl hpkt hpc hslot htype with
          ⟨v, hdone⟩ | ⟨pc', stack', st', hcont, hlt, hpc', hslot', htype', _⟩
        · simp [execLoop, hdone]
        · simp only [execLoop, hcont]
          exact ih hpc' (by omega) (by omega) hslot' htype'

/-- Every validated program yields the exact same verdict for any fuel `≥ prog.length`. -/
theorem validated_fuel_independent {numFields maxStack : Nat} {prog : List Instr}
    {pkt : List UInt32}
    (hval : validateProgram numFields maxStack prog = true)
    (hpkt : pkt.length = numFields)
    {fuel1 fuel2 : Nat} (h1 : prog.length ≤ fuel1) (h2 : prog.length ≤ fuel2) :
    execLoop maxStack prog pkt 0 [] fuel1 = execLoop maxStack prog pkt 0 [] fuel2 := by
  rcases validateProgram_witness hval with ⟨tbl, htbl⟩
  rcases checkTable_init htbl with ⟨hpos, _, h0⟩
  exact execLoop_fuel_independent htbl hpkt fuel1 hpos (by omega) (by omega) h0 rfl

/-- Invariant for every reachable VM state of a certified program. -/
theorem reachable_invariant {numFields maxStack : Nat} {prog : List Instr}
    {tbl : List (Option StackType)} {pkt : List UInt32}
    (htbl : checkTable numFields maxStack prog tbl = true)
    (hpkt : pkt.length = numFields)
    {pc : Nat} {stack : List Val}
    (hreach : Reachable maxStack prog pkt pc stack) :
    ∃ st, pc < prog.length ∧ tbl[pc]? = some (some st) ∧
      stack.map Val.typeOf = st ∧ stack.length ≤ maxStack := by
  induction hreach with
  | init =>
      rcases checkTable_init htbl with ⟨hpos, _, h0⟩
      exact ⟨[], hpos, h0, rfl, Nat.zero_le _⟩
  | @step pc0 stack0 pc1 stack1 _ hstep ih =>
      rcases ih with ⟨st0, hpc0, hslot0, htype0, _⟩
      rcases step_validated_safe htbl hpkt hpc0 hslot0 htype0 with
        ⟨v, hdone⟩ | ⟨pc', stack', st', hcont, _, hpc', hslot', htype', hle'⟩
      · rw [hdone] at hstep; cases hstep
      · rw [hcont] at hstep
        simp only [StepResult.cont.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        exact ⟨st', hpc', hslot', htype', hle'⟩

/-- **Bounded Stack Memory Theorem:** At every reachable execution step of a validated program,
    the operand stack height never exceeds `maxStack`. -/
theorem validated_stack_bounded {numFields maxStack : Nat} {prog : List Instr}
    {pkt : List UInt32}
    (hval : validateProgram numFields maxStack prog = true)
    (hpkt : pkt.length = numFields)
    {pc : Nat} {stack : List Val}
    (hreach : Reachable maxStack prog pkt pc stack) :
    stack.length ≤ maxStack := by
  rcases validateProgram_witness hval with ⟨tbl, htbl⟩
  rcases reachable_invariant htbl hpkt hreach with ⟨_, _, _, _, hle⟩
  exact hle

/-- **Determinism:** Execution is a pure mathematical function of program and packet. -/
theorem exec_deterministic (maxStack : Nat) (prog : List Instr) (pkt : List UInt32)
    (r1 r2 : ExecResult)
    (h1 : exec maxStack prog pkt = r1) (h2 : exec maxStack prog pkt = r2) :
    r1 = r2 := by
  rw [← h1, ← h2]

/-- **End-to-End Wire Round-Trip Execution Preservation:** Encoding a valid program to the
    canonical binary wire format, parsing it back, and executing it on any packet yields the
    exact same verdict and never traps. -/
theorem wire_roundtrip_exec_safe (p : WireProgram) (maxStack : Nat)
    (hlen : p.code.length < 65536)
    (hval : validateProgram p.numFields.toNat maxStack p.code = true)
    (pkt : List UInt32) (hpkt : pkt.length = p.numFields.toNat) :
    ∃ (p' : WireProgram) (v : Verdict),
      decodeProgram (encodeProgram p) = .ok p' ∧
      p' = p ∧
      exec maxStack p'.code pkt = .ok v := by
  rcases validated_never_traps hval hpkt with ⟨v, hv⟩
  exact ⟨p, v, decodeProgram_encodeProgram p hlen, rfl, hv⟩

end VerifiedWasmFilter
