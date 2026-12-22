# Generalized Riemann Hypothesis Proven for Abelian Varieties with Real Multiplication over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v4, 25 pages):** [grh_real_multiplication_abelian_varieties_v4.pdf](grh_real_multiplication_abelian_varieties_v4.pdf) · [grh_real_multiplication_abelian_varieties_v4.tex](grh_real_multiplication_abelian_varieties_v4.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25459804 (v4: https://doi.org/10.5281/zenodo.25522508 ; v3: https://doi.org/10.5281/zenodo.25514591 ; v2: https://doi.org/10.5281/zenodo.25468064 ; v1: https://doi.org/10.5281/zenodo.25459805 )
**Hexagon preprint:** https://hexagonmath.org/2612.05217
**MathPreprints master record:** https://mathpreprints.org/CMRJN.RQELC
**Lean 4 formalization (`v4`, `.lean` code unchanged from `v2`):** [`lean/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v4/lean)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps)

## Abstract

Beyond elliptic curves, quantitative joint Sato–Tate equidistribution, the strong Tate conjecture in arbitrary codimension, and the generalized Riemann hypothesis (GRH) have remained open for higher-dimensional abelian varieties. We prove joint Sato–Tate equidistribution and the strong Tate conjecture in all codimensions for finite families of abelian varieties over a totally real or CM field $F$, each with self-adjoint real multiplication of degree equal to its dimension over $F$. Over any finite extension $D/F$, for each fixed monodromy character and Galois condition, the prime sum through norm $x$ differs from its Haar main term by $O(\sqrt{x}\log(2x))$. Normalized incomplete $L$-functions of cohomological tensor subquotients, divided by invariant zeta factors, are holomorphic and nonvanishing on $\Re u > 1/2$. Over $F$, when the geometric endomorphism algebra equals the real multiplication field, we prove holomorphy away from invariant poles at $0,1$ and GRH for all symmetric powers, pairwise Rankin–Selberg products, and totally real or CM Artin twists.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v4/lean (checked with `lake comparator` using `nanoda` 0.4.32). 20 of 54 checked statements (general components of Proposition 2.1 through Theorem 4.1, Remark 4.2's Lie-algebra pairing dimension, and a 10-case non-vacuity suite) are proved unconditionally as general mathematical results, 33 (including Section 3.2 Clifford orbit trace matching, Proposition 2.1's special-fibre centralizer application, and abstract conditional formulations of Proposition 2.1 through Lemma 4.3) are proved conditionally from cited results, standard facts, arithmetic-geometry realization assumptions, and intermediate arguments of this paper (concerning prime correlations, monodromy and Frobenius comparison, algebraic cycles, automorphy descent, local factors, and Laplace transforms) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms), and 1 (Remark 4.2) uses the pole formula encoded in the definitions and proves the fixed-space identity for even exponents. The arithmetic realizations of the main theorems are not formalized in Lean.

## Rights

- **Manuscript (`grh_real_multiplication_abelian_varieties_v3.pdf` and LaTeX source):** All rights reserved.
- **Lean 4 formalization (`lean/` and `comparator/`):** Licensed under the Apache License 2.0 (see repository `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 18:36:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v2/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 01:55:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981005** (`2026-12-21 02:07:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v3/SHA256SUMS.txt) (39 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 06:11:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981142** (`2026-12-22 06:53:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps/v4/SHA256SUMS.txt) (36 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 10:30:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981161** (`2026-12-22 10:46:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
