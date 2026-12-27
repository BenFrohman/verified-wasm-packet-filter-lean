# Truth Gate (Semantics Lock)

This repository enforces a mandatory Lean 4 Semantics Lock (`VerifiedWasmFilter/Semantics.lean`) verified by `scripts/verify-lock.sh` and `.github/workflows/truth-gate.yml`.

## What Is Locked
- `VerifiedWasmFilter.formal_claim` bundles the canonical wire-parser, static-validator safety, linear-time termination, stack-bound, and concrete firewall policy theorems proved across `Syntax.lean`, `Validator.lean`, `VM.lean`, `Safety.lean`, and `Policies.lean`.
- `VerifiedWasmFilter.paper_claim` is an independent, literal Lean 4 transcription of the verbatim English claim in Section 2 of `paper/main.tex` (SHA-256: `85346cff3b52aaeaa960c5b648575825a1726c7e4cb7e95ed8c564da21e757cf`), written directly from the explicit specifications without referencing `formal_claim`.
- `VerifiedWasmFilter.intended_correspondence : formal_claim ↔ paper_claim` proves equivalence by explicit componentwise reasoning (never `Iff.rfl` or `rfl`).
- `VerifiedWasmFilter.paper_claim_proved : paper_claim` transports the machine-checked proof across `intended_correspondence`.

## Verification Command
```bash
bash scripts/verify-lock.sh
```

All 48 audited theorems depend strictly on the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, and all 8 Lean modules pass external `lean4checker` kernel replay.
