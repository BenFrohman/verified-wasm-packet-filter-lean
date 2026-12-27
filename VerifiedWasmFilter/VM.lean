/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Benjamin Stanley Frohman
-/
import VerifiedWasmFilter.Validator

namespace VerifiedWasmFilter

/-- Final packet filtering verdict. -/
inductive Verdict where
  | accept
  | reject
  deriving DecidableEq, Repr, BEq

/-- Runtime trap categories eliminated by the static validator. -/
inductive TrapReason where
  | pcOutOfBounds
  | stackUnderflow
  | stackOverflow
  | typeError
  | fieldOutOfBounds
  | jumpOutOfBounds
  | outOfFuel
  deriving DecidableEq, Repr, BEq

/-- Single-step execution outcome. -/
inductive StepResult where
  | cont (pc' : Nat) (stack' : List Val)
  | done (v : Verdict)
  | trap (r : TrapReason)
  deriving DecidableEq, Repr, BEq

/-- Big-step bounded-fuel execution outcome. -/
inductive ExecResult where
  | ok (v : Verdict)
  | trap (r : TrapReason)
  deriving DecidableEq, Repr, BEq

/-- Small-step interpreter for the packet filter VM. Packet fields are read-only. -/
def step (maxStack : Nat) (prog : List Instr) (pkt : List UInt32)
    (pc : Nat) (stack : List Val) : StepResult :=
  match prog[pc]? with
  | none => .trap .pcOutOfBounds
  | some instr =>
      match instr with
      | .pushConst v =>
          if stack.length + 1 ≤ maxStack then .cont (pc + 1) (.u32 v :: stack)
          else .trap .stackOverflow
      | .loadField idx =>
          if stack.length + 1 ≤ maxStack then
            match pkt[idx.toNat]? with
            | some v => .cont (pc + 1) (.u32 v :: stack)
            | none => .trap .fieldOutOfBounds
          else .trap .stackOverflow
      | .add =>
          match stack with
          | .u32 b :: .u32 a :: rest => .cont (pc + 1) (.u32 (a + b) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .sub =>
          match stack with
          | .u32 b :: .u32 a :: rest => .cont (pc + 1) (.u32 (a - b) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .eq =>
          match stack with
          | .u32 b :: .u32 a :: rest => .cont (pc + 1) (.bool (a == b) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .lt =>
          match stack with
          | .u32 b :: .u32 a :: rest => .cont (pc + 1) (.bool (decide (a < b)) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .le =>
          match stack with
          | .u32 b :: .u32 a :: rest => .cont (pc + 1) (.bool (decide (a ≤ b)) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .band =>
          match stack with
          | .bool b :: .bool a :: rest => .cont (pc + 1) (.bool (a && b) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .bor =>
          match stack with
          | .bool b :: .bool a :: rest => .cont (pc + 1) (.bool (a || b) :: rest)
          | _ :: _ :: _ => .trap .typeError
          | _ => .trap .stackUnderflow
      | .bnot =>
          match stack with
          | .bool a :: rest => .cont (pc + 1) (.bool (!a) :: rest)
          | _ :: _ => .trap .typeError
          | [] => .trap .stackUnderflow
      | .dup =>
          match stack with
          | v :: rest =>
              if stack.length + 1 ≤ maxStack then .cont (pc + 1) (v :: v :: rest)
              else .trap .stackOverflow
          | [] => .trap .stackUnderflow
      | .drop =>
          match stack with
          | _ :: rest => .cont (pc + 1) rest
          | [] => .trap .stackUnderflow
      | .brIf delta =>
          match stack with
          | .bool cond :: rest =>
              let target := if cond then pc + 1 + delta.toNat else pc + 1
              if target < prog.length then .cont target rest
              else .trap .jumpOutOfBounds
          | _ :: _ => .trap .typeError
          | [] => .trap .stackUnderflow
      | .retAccept => .done .accept
      | .retReject => .done .reject

/-- Fuel-bounded execution loop. -/
def execLoop (maxStack : Nat) (prog : List Instr) (pkt : List UInt32)
    (pc : Nat) (stack : List Val) : Nat → ExecResult
  | 0 => .trap .outOfFuel
  | fuel + 1 =>
      match step maxStack prog pkt pc stack with
      | .done v => .ok v
      | .trap r => .trap r
      | .cont pc' stack' => execLoop maxStack prog pkt pc' stack' fuel

/-- Standard entry point executing from PC 0 and an empty stack with `prog.length + 1` fuel. -/
def exec (maxStack : Nat) (prog : List Instr) (pkt : List UInt32) : ExecResult :=
  execLoop maxStack prog pkt 0 [] (prog.length + 1)

/-- Reachable VM states from initial state `(0, [])`. -/
inductive Reachable (maxStack : Nat) (prog : List Instr) (pkt : List UInt32) :
    Nat → List Val → Prop where
  | init : Reachable maxStack prog pkt 0 []
  | step {pc stack pc' stack'} :
      Reachable maxStack prog pkt pc stack →
      step maxStack prog pkt pc stack = .cont pc' stack' →
      Reachable maxStack prog pkt pc' stack'

/-- Every non-terminal step strictly increases the program counter (loops are impossible). -/
theorem step_pc_strictly_increases {maxStack : Nat} {prog : List Instr} {pkt : List UInt32}
    {pc pc' : Nat} {stack stack' : List Val}
    (h : step maxStack prog pkt pc stack = .cont pc' stack') :
    pc < pc' := by
  unfold step at h
  cases hp : prog[pc]? with
  | none => simp [hp] at h
  | some instr =>
    cases instr with
    | pushConst v =>
      simp only [hp] at h
      by_cases hcap : stack.length + 1 ≤ maxStack
      · simp only [hcap, ↓reduceIte, StepResult.cont.injEq] at h; omega
      · simp [hcap] at h
    | loadField idx =>
      simp only [hp] at h
      by_cases hcap : stack.length + 1 ≤ maxStack
      · simp only [hcap, ↓reduceIte] at h
        cases hpk : pkt[idx.toNat]? with
        | none => simp [hpk] at h
        | some v => simp only [hpk, StepResult.cont.injEq] at h; omega
      · simp [hcap] at h
    | add | sub | eq | lt | le | band | bor =>
      simp only [hp] at h
      cases stack with
      | nil => simp at h
      | cons v1 t1 =>
        cases t1 with
        | nil => simp at h
        | cons v2 t2 =>
          cases v1 <;> cases v2 <;> simp at h <;> omega
    | bnot =>
      simp only [hp] at h
      cases stack with
      | nil => simp at h
      | cons v1 t1 =>
        cases v1 <;> simp at h <;> omega
    | dup =>
      simp only [hp] at h
      cases stack with
      | nil => simp at h
      | cons v1 t1 =>
        simp only [List.length_cons] at h
        by_cases hcap : t1.length + 1 + 1 ≤ maxStack
        · simp only [hcap, ↓reduceIte, StepResult.cont.injEq] at h; omega
        · simp [hcap] at h
    | drop =>
      simp only [hp] at h
      cases stack with
      | nil => simp at h
      | cons v1 t1 => simp at h; omega
    | brIf delta =>
      simp only [hp] at h
      cases stack with
      | nil => simp at h
      | cons v1 t1 =>
        cases v1 with
        | u32 _ => simp at h
        | bool cond =>
          simp only at h
          by_cases hlt : (if cond then pc + 1 + delta.toNat else pc + 1) < prog.length
          · simp only [hlt, ↓reduceIte, StepResult.cont.injEq] at h
            rcases h with ⟨hpc', _⟩
            cases cond <;> simp at hpc' <;> omega
          · simp [hlt] at h
    | retAccept | retReject => simp [hp] at h

end VerifiedWasmFilter
