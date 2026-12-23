# Formalization of Massaneda–Ortega-Cerdà–Ounaïes, *Traces of Hörmander algebras on discrete sequences* (2009)

A Lean 4 / Mathlib formalization of

> X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *Traces of Hörmander algebras on discrete sequences*, in: Analysis and Mathematical Physics, Trends in Mathematics, Birkhäuser (2009), 397–408. MR2724622.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `p` be a weight in the plane: `p ≥ 0`, `p(z) ≥ K ln(1+|z|²)`, and `p(z) ≤ D₀p(w)+E₀` if `|z-w| ≤ 1`. The Hörmander algebra `A_p` is formed by the entire functions with `|f| ≤ Ae^{Bp}` for some `A, B > 0`. A discrete `Λ ⊆ ℂ` is interpolating for `A_p` if every sequence
`{ω(λ)}` with this growth is the restriction to `Λ` of a function of `A_p`. `X^n_p(Λ)` is the space of the sequences whose divided differences of order `n` have the growth `Ae^{B[p(λ₁)+⋯+p(λ_{n+1})]}`.

**Theorem 1.4.** The restrictions to `Λ` of the functions of `A_p` are exactly the sequences of `X^{n-1}_p(Λ)` if and only if `Λ` is the union of `n` interpolating sequences for `A_p`.

| Paper | Lean (namespace `HormanderTraces`) |
|---|---|
| **Theorem 1.4 (Main Theorem)** | `theorem1_4` |
| **The theorem in the disc** (Section 5), with the hyperbolic divided differences | `theorem5_disc` |
| Both are cases of the theorem for a weight on an open set `Ω ⊆ ℂ` in the sense of Hörmander | `mainTheorem`, `IsWeight.isHormanderWeight`, `IsDiscWeight.isHormanderWeight` |
| Section 1: `A_p` contains the polynomials and is closed under differentiation; Remark 1.3 | `polynomial_mem_hormanderAlgebra`, `deriv_mem_hormanderAlgebra`; `remark1_3`, `diffSpace_zero` |
| **Proposition 2.1**, Remark 2.3 | `proposition2_1`, `remark2_3` |
| **Lemma 2.4**: unions of `n` weakly separated sequences; Corollary 2.5 | `lemma2_4`, `corollary2_5` |
| **Lemma 2.6**: the covering by separated discs | `lemma2_6`, `exists_isSeparatedCover` |
| **Lemma 4.1** (quoted from Berenstein–Gay): uniform interpolation, and `∑ e^{-Cp(γ)} < ∞` | `lemma4_1_i`, `lemma4_1_ii` |
| **Lemmas 4.2 and 4.3** (4.3 corrected; as printed it is false) | `lemma4_2`, `lemma4_3`, `lemma4_3_printed_false` |
| Interpolating sequences in the disc: separation and `∑(1-\|λ\|)²e^{-2Cφ(λ)} < ∞` | `disc_separation` |
| Examples of weights: `\|Im z\| + log(1+\|z\|)`, `\|z\|`, and `log 1/(1-\|z\|)` (Korenblum algebra) | `isWeight_abs_im_add_log`, `isWeight_norm`, `isDiscWeight_korenblumWeight` |
| With the recursive reading of the hyperbolic divided differences the theorem in the disc fails | `recHypDiff_counterexample` |

The definitions of the paper are in [`HormanderTraces/Defs.lean`](HormanderTraces/Defs.lean), which imports only Mathlib. Three auxiliary ones, used in the statements of the lemmas and examples, are in other files: `LocalControl` (`Weight.lean`), `IsSeparatedCover` (`Covering.lean`) and `korenblumWeight` (`Korenblum.lean`). A sequence of values on `Λ` is represented by a function `ω : ℂ → ℂ`, of which only the values on `Λ` matter.

**No hypotheses from the literature.** Lemma 4.1, which the paper quotes from C. A. Berenstein and R. Gay, *Complex Analysis and Special Topics in Harmonic Analysis*, is proved with the theorems of Baire and Montel.

**Not formalized**: the results on concrete weights that the introduction and Section 5 quote for comparison (descriptions of the interpolating sequences for radial, doubling or non-isotropic weights and for the Korenblum algebra, Vasyunin's theorem for `H^∞`), and the remark on
Hermite interpolation with multiplicities. No proof uses them.

## What the formalization found

The Main Theorem is correct, in the plane and in the disc. [`NOTEBOOK.md`](NOTEBOOK.md) lists the errors and gaps, all of them repaired; the main ones:

- **Lemma 2.4, (c) ⇒ (b)** (1): the proof constructs a sequence that depends on the constant `B`, and this does not give one sequence of `X^{n-1} ∖ X^n`; it is repaired with discs whose exponent goes to infinity.
- **Lemma 4.3** (4, 5): false as printed (`lemma4_3_printed_false`), because `A` depends on `D`; this does not affect the theorem. The estimate of the interpolated values is completed with Proposition 2.1.
- **Section 5** (6): the numerator of the hyperbolic divided differences must be Euclidean, as it is printed. If the formula is read as a recursion the theorem is false for `n = 3`.
- **Lemma 2.6** (9): wrong constants in the proof.

A corrected version of the paper is [`fixed/hormander_traces_fixed.pdf`](fixed/hormander_traces_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 23 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`HormanderTracesChallenge.lean`](HormanderTracesChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (4498 lines, 13 files) builds without warnings with the Mathlib standard linter set; see
[`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Montel's theorem), and the library `AnalysisToolkit` `v0.3.0` (private repository `joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build HormanderTraces
```

## Repository

| Path | Content |
|---|---|
| `HormanderTraces/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `HormanderTracesChallenge.lean`, `HormanderTracesSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
