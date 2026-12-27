---
name: verified-wasm-filter
description: Encode, decode, statically validate, evaluate, and differentially fuzz WebAssembly-subset packet filters verified in Lean 4.
---

# Verified WASM Packet Filter

Use this skill to operate the `VerifiedWasmFilter` Lean 4, C++17, and Python toolchain.

## Quick Commands

1. **Build and verify Lean 4 proofs + external kernel replay:**
   ```bash
   lake build
   lake env lean VerifiedWasmFilter/VerifyAxioms.lean
   lake exe lean4checker VerifiedWasmFilter
   ```
2. **Build and run C++17 reference tests:**
   ```bash
   mkdir -p cpp/build
   g++ -std=c++17 -O2 -Wall -Wextra -Werror -Icpp/include cpp/tests/test_filter.cpp -o cpp/build/test_filter
   ./cpp/build/test_filter
   ```
3. **Run Python CLI and 10,000-case C++17/Python differential fuzzing:**
   ```bash
   python3 python/wasm_filter.py encode https_ssh_allow
   python3 python/wasm_filter.py fuzz --cpp-bin cpp/build/test_filter --cases 10000
   python3 -m unittest discover -s python -v
   ```
