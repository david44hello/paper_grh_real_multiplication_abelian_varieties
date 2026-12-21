<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Six Core Conditional Deductions (Seven Declarations) for Abelian Varieties with Real Multiplication (Lean 4.35.0)

Lean `v4.35.0` Palomar registry package comparing seven declarations covering all six core conditional deductions (Theorem 2.2, Corollary 2.3, Theorem 3.4 comparison and global unitary `H_D`-action, Theorem 3.5, Theorem 3.6, and Theorem 4.1 with common-field completion) of Dave Goel, [*Generalized Riemann Hypothesis Proven for Abelian Varieties with Real Multiplication over Totally Real and CM Fields*](https://doi.org/10.5281/zenodo.25459804) (Concept DOI `10.5281/zenodo.25459804`; public `v2` edition `10.5281/zenodo.25468064`), building on the 54-declaration companion library in [public commit `886a1c3c`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/commit/886a1c3c8cd3868c784b0de08c9ab0868e82b2c5).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact theorem-to-hypothesis boundaries, the common externally supported arithmetic subfamily with source citations, open gaps outside Lean, and checker details.

## How to Verify

From this `lean/` directory (with Lean `v4.35.0` via `elan` and Mathlib `v4.35.0` fetched):

```bash
bash scripts/check.sh
```

This runs:
1. `python3 -B scripts/audit.py --scan` (scans every `.lean` file for forbidden constructs; `scripts/audit.py` exempts `RegistryChallenge.lean` from its `sorry` check while rejecting `sorry` in `RegistrySolution.lean` and `RMSatoTate/`, and `RegistryChallenge.lean` contains seven intentional comparison placeholders, verified separately).
2. `lake --no-cache build RMSatoTate RegistrySolution RegistryChallenge` (builds all modules in `module` mode with `autoImplicit = false` and `relaxedAutoImplicit = false`).
3. `python3 -B scripts/audit.py` (verifies `#print axioms` on all 61 mapped declarations — 54 companion declarations plus all 7 `RMSatoTateRegistry.*` declarations — strictly within `{propext, Classical.choice, Quot.sound}`, matching `AUDIT.md` byte-for-byte).

## Independent Kernel Replay & Comparator

To replay the compiled `RMSatoTate` companion library `.olean` modules and check its full safe-constant export across six checkers:

```bash
bash scripts/kernel_replay.sh
```

To verify the seven-declaration registry Challenge/Solution wrapper specified in `comparator.json` (which `lake comparator` reads by default, or via `--config=comparator.json`, with the toolchain `bin/` directory on `PATH` for bundled `nanoda_bin`):

```bash
lake comparator
lake comparator --paranoid
```

For an additional standalone NanoDa `0.4.32` verification distinct from the toolchain-bundled `nanoda_bin`, pass a temporary `--config` JSON with `enable_nanoda` omitted and `external_kernels.nanoda` pointing to the standalone `0.4.32` `nanoda_bin` path.

## Layout

- `RegistryChallenge.lean` — Standalone pure-Mathlib statement file (`996` physical lines, `7` compared theorems with intentional placeholders).
- `RegistrySolution.lean` — Complete proofs of all seven compared theorems importing `RMSatoTate.Paper.Statements` privately (zero open proofs, standard axioms only).
- `comparator.json` — Comparator configuration for the seven `RMSatoTateRegistry.*` theorems (`definition_names: []`, standard axioms only).
- `RMSatoTate/` — Companion proof library reused from public `v2` commit `886a1c3c` (inherited comments reconciled).
- `formalization.yaml`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `AUDIT.md`, `PrintAxioms.lean`, `scripts/`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
