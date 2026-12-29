# verified-wasm-packet-filter-lean

[![Lean CI](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/truth-gate.yml)
[![C++17 and Python CI](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/cpp-python-ci.yml/badge.svg)](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/cpp-python-ci.yml)
[![Citation check](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/citation-check.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25735343.svg)](https://doi.org/10.5281/zenodo.25735343)
[![Kernel certificate](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/runs/52432205414)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

A self-contained Lean 4 (`leanprover/lean4:v4.26.0`) formalization of a canonical 15-opcode WebAssembly-subset binary wire parser, static stack-type validator, and linear-time packet filter virtual machine, accompanied by a zero-allocation C++17 reference implementation, a Python CLI and differential fuzzing suite, and a 5-page LaTeX preprint.

## Scope and Machine-Checked Theorems

Every theorem in `VerifiedWasmFilter` is proved with zero `sorry`, zero `admit`, zero `native_decide`, and strictly standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), independently replayed by `lean4checker` across all 8 modules:

- **Canonical Binary Wire Format & Non-Malleability (`VerifiedWasmFilter/Syntax.lean`, 17 theorems):** Exact bidirectional round-trip (`decodeProgram_encodeProgram`, `encodeProgram_decodeProgram`), strict injectivity (`decodeProgram_injective`), and rejection of short headers, bad magic bytes, bad version bytes, trailing bytes, and truncated prefixes.
- **Static Bytecode Validator (`VerifiedWasmFilter/Validator.lean`, 7 theorems):** Forward abstract-interpretation stack-type inference paired with a decidable certificate checker (`checkTable`) enforcing field index bounds, operand types, forward jump targets, and maximum stack height `maxStack`.
- **Small-Step VM & Safety Guarantees (`VerifiedWasmFilter/VM.lean`, `VerifiedWasmFilter/Safety.lean`, 12 theorems):** Strict forward PC progression (`step_pc_strictly_increases`), zero runtime traps (`validated_never_traps`, `validated_no_trap_reason`), linear-time termination in at most `L` steps (`validated_terminates_linear`), excess-fuel independence (`validated_fuel_independent`), bounded operand stack height `<= maxStack` across all reachable states (`validated_stack_bounded`), determinism (`exec_deterministic`), and end-to-end wire round-trip preservation (`wire_roundtrip_exec_safe`).
- **Verified Concrete Firewall Policies (`VerifiedWasmFilter/Policies.lean`, 9 theorems):** Three compiled 6-field policies (HTTPS/SSH TCP allowlist, MTU ceiling + non-zero flags guard, and compound multi-branch VLAN/port/MTU filter) proved to validate, round-trip through the wire format, and match their mathematical predicates for all `(2^32)^6 = 2^192` possible packet headers.
- **Semantics Lock (`VerifiedWasmFilter/Semantics.lean`, 3 theorems):** Machine-checked `intended_correspondence : formal_claim ↔ paper_claim` locked against `paper/main.tex` (SHA-256: `0057154f994a5508ed09a3220d4f2b15f254bc1cde469aa997d366a32dd1d662`).

## Repository Layout

```text
VerifiedWasmFilter.lean             # Library root
VerifiedWasmFilter/
  Syntax.lean                       # 15-opcode ISA, canonical wire codec, parser theorems
  Validator.lean                    # Forward stack-type inference & certificate checker
  VM.lean                           # Small-step & bounded-fuel big-step interpreter
  Safety.lean                       # Zero-trap, O(L) termination, stack-bound theorems
  Policies.lean                     # 3 verified concrete firewall policies
  Semantics.lean                    # Truth Gate semantics lock
  VerifyAxioms.lean                 # 48-theorem axiom audit
cpp/
  include/verified_wasm_filter.hpp  # Zero-allocation fixed-stack C++17 reference runtime
  tests/test_filter.cpp             # 185 C++17 assertions + batch differential harness
python/
  wasm_filter.py                    # CLI (encode, decode, validate, eval, fuzz)
  test_wasm_filter.py               # Unit tests, 5,000-packet spec check, 10,000-case fuzzing
examples/policies.json              # Sample 6-field packet headers
paper/
  main.tex, references.bib, main.pdf
scripts/
  verify-lock.sh, verify_truth_gate.py, citation_check.py
skills/verified-wasm-filter/SKILL.md
```

## Quick Start

```bash
# 1. Lean 4 build, Truth Gate lock, 48-theorem axiom audit, and lean4checker replay
bash scripts/verify-lock.sh
for mod in VerifiedWasmFilter.Syntax VerifiedWasmFilter.Validator VerifiedWasmFilter.VM \
           VerifiedWasmFilter.Safety VerifiedWasmFilter.Policies VerifiedWasmFilter.Semantics \
           VerifiedWasmFilter.VerifyAxioms VerifiedWasmFilter; do
  lake exe lean4checker "$mod"
done

# 2. C++17 reference build & 185 unit assertions
mkdir -p cpp/build
g++ -std=c++17 -O2 -Wall -Wextra -Werror -Icpp/include cpp/tests/test_filter.cpp -o cpp/build/test_filter
./cpp/build/test_filter

# 3. Python unit tests + 10,000-case C++17/Python differential fuzzing
python3 -m unittest discover -s python -v
```

## Citation

If you use this software or its accompanying preprint, please cite it using `CITATION.cff` or the BibTeX entry below.

- **Author:** Benjamin Stanley Frohman ([ORCID: 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))
- **Zenodo DOI:** [10.5281/zenodo.25735343](https://doi.org/10.5281/zenodo.25735343) (version 1.0.1, December 28, 2026; record [https://zenodo.org/records/25735343](https://zenodo.org/records/25735343)). Concept DOI: [10.5281/zenodo.25690886](https://doi.org/10.5281/zenodo.25690886).
- **Machine-checked kernel certificate:** [GitHub Actions run 52432205414](https://github.com/BenFrohman/verified-wasm-packet-filter-lean/actions/runs/52432205414), artifact `kernel-certificate`, on commit `bf576268cd54ab3ea12ffa37a151f110ee3066df`: 223 theorems, 0 `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, stock `lean4checker` replay, replay-coverage gate 8 of 8 source modules replayed (PASS).
- **Repository:** [https://github.com/BenFrohman/verified-wasm-packet-filter-lean](https://github.com/BenFrohman/verified-wasm-packet-filter-lean)

```bibtex
@software{frohman2026verifiedwasmfilter,
  author       = {Frohman, Benjamin Stanley},
  title        = {VerifiedWasmFilter: A Machine-Checked Lean 4 Binary Parser, Static Bytecode Validator, and Linear-Time Packet Filter Virtual Machine},
  year         = {2026},
  version      = {1.0.1},
  license      = {Apache-2.0},
  url          = {https://github.com/BenFrohman/verified-wasm-packet-filter-lean},
  doi          = {10.5281/zenodo.25735343},
  note         = {Concept DOI: 10.5281/zenodo.25690886}
}
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) and [AUTHORS.md](AUTHORS.md).
