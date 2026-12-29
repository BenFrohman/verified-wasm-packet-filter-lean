# Truth Gate (Semantics Lock)

This repository enforces a mandatory Lean 4 Semantics Lock (`VerifiedWasmFilter/Semantics.lean`) verified by `scripts/verify-lock.sh` and `.github/workflows/truth-gate.yml`.

## What Is Locked
- `VerifiedWasmFilter.formal_claim` bundles every property stated in Section 2 of `paper/main.tex`, proved across `Syntax.lean`, `Validator.lean`, `VM.lean`, `Safety.lean`, and `Policies.lean`: (1) the wire codec left inverse `decodeProgram_encodeProgram`, right inverse `encodeProgram_decodeProgram`, injectivity `decodeProgram_injective`, and rejection of short headers, bad magic bytes, bad version bytes, trailing bytes, and truncated prefixes; (2) `validated_never_traps`, `validated_terminates_linear`, `validated_fuel_independent`, and `validated_stack_bounded`; and (3) validation, canonical wire round-trip, and universal correctness of the HTTPS/SSH allowlist, MTU and flags guard, and compound VLAN/port/MTU policies.
- `VerifiedWasmFilter.paper_claim` is an independent, literal Lean 4 transcription of the verbatim English claim in Section 2 of `paper/main.tex` (SHA-256: `06c3b4b7e4bcecd7d34896594a4236c6a0e60e138db789b737d23927faa792cc`), written directly from the explicit specifications without referencing `formal_claim`, with one conjunct for each property listed in that quote.
- `VerifiedWasmFilter.intended_correspondence : formal_claim ↔ paper_claim` proves equivalence by explicit componentwise reasoning (never `Iff.rfl` or `rfl`).
- `VerifiedWasmFilter.paper_claim_proved : paper_claim` transports the machine-checked proof across `intended_correspondence`.

## Verification Command
```bash
bash scripts/verify-lock.sh
```

All 48 audited theorems depend strictly on the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and all 8 Lean modules pass external `lean4checker` kernel replay.
