# Statement Comparison (`lake comparator`)

This folder contains the standalone statement-comparison challenge for `lake comparator`:

- `Challenge.lean`: identical non-proof imports and exact theorem statements from `lean/RMSatoTate/Paper/Statements.lean`, with proof bodies left open.
- `comparator.json`: lists all 54 compared theorem names in `RMSatoTate.Paper` and permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lakefile.toml`: matching package and Mathlib `v4.35.0` configuration.

## How to run

Prepare a comparator working directory containing `Challenge.lean`, `comparator.json`, `lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `lean/RMSatoTate.lean`, and `lean/RMSatoTate/`.

Because `lake comparator` executes inside a `bwrap` sandbox that hides `/home`, populate `.lake/packages` inside the comparator working directory via hard links (e.g. `cp -al`, without changing permissions on shared files) rather than symlinks pointing outside the working directory, and ensure `PATH` includes the Lean `v4.35.0` toolchain `bin/` directory (which supplies the toolchain-bundled `nanoda_bin` used by `enable_nanoda: true`, distinct from the separately invoked standalone `nanoda_bin` `0.4.32`). Then run:

```bash
lake --no-cache build Challenge RMSatoTate
lake comparator
lake comparator --paranoid
```

Both commands accept all 54 theorems (`Your solution is okay!`), with `--paranoid` additionally running `leanchecker-paranoid`, `lean4lean`, toolchain-bundled `nanoda`, `con-leche --verified`, and `con-ron --verified` alongside Lean's default kernel on all exported safe declarations and their dependencies. Separate standalone NanoDa `0.4.32` verification runs both directly on the `kernel_replay.sh` export and in a supplemental `lake comparator` run using a temporary configuration with `enable_nanoda` omitted and `external_kernels.nanoda` set to `["/absolute/path/to/0.4.32/nanoda_bin"]` (leaving all 54 targets and permitted axioms unchanged).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
