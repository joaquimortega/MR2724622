# Blueprint: traces of Hörmander algebras on discrete sequences
Paper: X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, Trends in Mathematics (2009), 397-408. The `.lean` files of `HormanderTraces/` are the source of the statements;
the documents `Mxx_*.md` contain the proofs, in the detail needed to formalize them.

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs` | Definitions 1.1, 1.2, 2.2; Section 5 | |
| M01 | `Weight` | (w1), (w2), (wd1), (wd2) | M00 |
| M02 | `DivDiff` | algebra of divided differences, Newton's polynomial | M00 |
| M03 | `Algebra` | Section 1, Proposition 2.1 | M01, M02 |
| M04 | `Spaces` | Remarks 1.3 and 2.3 | M03 |
| M05 | `Separation` | Lemma 2.4, Corollary 2.5 | M04 |
| M06 | `Covering` | Lemma 2.6 | M04 |
| M07 | `Interpolation` | Lemma 4.1 (quoted from Berenstein-Gay) | M04, Tau Ceti Montel |
| M08 | `Necessity` | Section 3 | M05, M06 |
| M09 | `Sufficiency` | Section 4 | M06, M07 |
| M10 | `Main` | Theorem 1.4, Section 5 | M08, M09 |
| M11 | `Korenblum`, `Examples` | examples of weights, sparse sequences, counterexamples to Lemma 4.3 as printed and for Section 5 | M10 |

**One proof for the plane and the disc.** Section 5 says that the proofs in the plane can be adapted to the disc, mutatis mutandis. To do it once, everything is proved for a weight on an open set `Ω`
in the sense of Hörmander (`IsHormanderWeight`): `log(1+|z|²) = O(1+p)`, and `|w-z| ≤ e^{-(K₁p(z)+K₂)}` implies `w ∈ Ω`, `p(w) ≤ K₃p(z)+K₄`. The weights of the paper in `ℂ` and in `𝔻` are of this kind.
The argument is the one of the paper; the only change is that "`|z-w| ≤ 1`" in (w2) becomes "`|z-w| ≤ c e^{-κp(z)}`".

**Conventions.** `LC(c,κ,D,E)` is `LocalControl Ω p c κ D E`: `0<c≤1`, `κ>0`, `D≥1`, `E≥0`, and if `z∈Ω`, `|w-z| ≤ c e^{-κp(z)}` ("`w` is *near* `z`") then `w∈Ω`, `p(w) ≤ Dp(z)+E`, `p(z) ≤ Dp(w)+E`.
Always `p ≥ 0` on `Ω`, so `e^{Bp}` increases with `B`. `G(A₁,B₁)` is the estimate `1+|z| ≤ A₁e^{B₁p(z)}` on `Ω`. `X^n` is `diffSpace divDiff p Λ n` (differences with `n+1` nodes).
`p` is not assumed continuous nor measurable. No result of the literature is a hypothesis.
