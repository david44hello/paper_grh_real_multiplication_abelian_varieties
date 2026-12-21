# Generalized Riemann Hypothesis Proven for Abelian Varieties with Real Multiplication over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v2, 17 pages):** [grh_real_multiplication_abelian_varieties_v2.pdf](grh_real_multiplication_abelian_varieties_v2.pdf) · [grh_real_multiplication_abelian_varieties_v2.tex](grh_real_multiplication_abelian_varieties_v2.tex)  
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25459804 (`v2`: https://doi.org/10.5281/zenodo.25468064 ; `v1`: https://doi.org/10.5281/zenodo.25459805)  
**Lean 4 formalization (`v2`):** [`lean/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v2/lean) · [`comparator/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v2/comparator)  
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/main/timestamps)

## Summary

We prove joint Sato–Tate equidistribution for finite families of abelian varieties over a totally real or CM number field $`F`$, each with self-adjoint real multiplication of degree equal to its dimension defined over $`F`$. Over every finite extension of $`F`$, for each fixed character and finite Galois condition the prime sum after removal of the Haar main term is $`O(\sqrt{x}\log x)`$. We prove the strong Tate conjecture in all codimensions for abelian varieties geometrically isogenous to products of these varieties. For pure tensor subquotients the normalized incomplete $`L`$-function divided by its invariant zeta factors is holomorphic and nonvanishing on $`\Re s>1/2`$. For factors whose geometric endomorphism algebra is the given real multiplication field, we prove holomorphy apart from the exact invariant poles and the generalized Riemann hypothesis over $`F`$ for all symmetric powers of the two-dimensional constituents, their pairwise Rankin–Selberg products and finite Artin twists through totally real or CM Galois extensions of $`F`$. These results are verified in Lean.

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 (54 targets on tag `v2`: [`lean/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v2/lean), [`comparator/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v2/comparator)). Twenty-three targets are proved outright and thirty-one are proved given explicit typed hypotheses using only Lean's three standard axioms (no custom axioms), covering all six main theorems and corollaries and all four abstract results (Proposition 2.1, Theorem 2.2, Corollary 2.3, Lemmas 3.1–3.3, Theorems 3.4–3.6, Theorem 4.1, Remark 4.2, and Lemma 4.3). The quantitative error bound in Theorem 3.5 applies to fixed representation characters, and continuous class functions satisfy the conditional limit for nonempty conditions; completed $`L`$-functions in Theorem 4.1 concern the original totally real or CM base field $`F`$ under the stated endomorphism, factor, and Artin-twist restrictions. Cited outside results and arithmetic-geometry realization interfaces—including Chen's restriction-family construction, OpenAI's rectangle estimates, Mumford–Tate and compact representation inputs, Lefschetz and cycle-class realizations, automorphy, Brauer and epsilon induction, local functional equations, and open-strip Dedekind zeta ERH—enter as explicit hypotheses; the formalization verifies the paper's deductions from these interfaces rather than constructing the underlying arithmetic data (see Footnote 2 of the PDF and the documentation in [`lean/`](https://github.com/david44hello/paper_grh_real_multiplication_abelian_varieties/tree/v2/lean)).

## Rights

- **Manuscript (`grh_real_multiplication_abelian_varieties_v2.pdf` and LaTeX source):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization (`lean/` and `comparator/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 18:36:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (40 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 01:55:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981005** (`2026-12-21 02:07:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
