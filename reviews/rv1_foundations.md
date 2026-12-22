# Referee rv1: Defs, M01 Weight, M02 DivDiff, M03 Algebra, M04 Spaces; TeX against PDF

Read: the 12 pages of the PDF (rendered; Section 5's formula enlarged), the five Lean files, M01-M04, and the statements of the other modules for the interfaces.
Machine check: `scratch/rv1_check.lean`, no errors, no `sorry` used (`#print axioms`: propext, Classical.choice, Quot.sound). `HormanderTraces.Spaces` builds.

## Verdicts
| Module | Verdict |
|---|---|
| Defs | accept (minor 1-4) |
| M01 Weight | accept (minor 5) |
| M02 DivDiff | accept |
| M03 Algebra | accept |
| M04 Spaces | accept (minor 6) |

**Blockers: none. Majors: none.** I found no false statement and no wrong step in the written proofs. Every statement may be frozen as it is.

## The two questions asked
**A. Does `IsHormanderWeight` specialize to both cases? Yes, proved in Lean.** `rv1_plane : IsWeight p → IsHormanderWeight univ p` and `rv1_disc : IsDiscWeight φ → IsHormanderWeight (ball 0 1) φ`
are complete and can be copied into `Weight.lean`. The constants are those of M01 (plane: `M=1/K`, `(0,0,D₀,E₀)`; disc: `M=1`, `(1/K, log 2, D₀, E₀)`). (wd2) is applied with `z:=w`, `ζ:=z`.
The framework is strictly more general (`1+p` instead of `p` in `growth`; `Kᵢ` of any sign; `Ω` any open set), and nothing is lost. `theorem1_4` and `theorem5_disc` are stated with the definitions of the paper, as they should be.

**B. Hyperbolic differences.** `hypDiff` is the printed definition: at 700 dpi the numerator has `Δ^{j-1}` (Euclidean) twice, and the denominator is `(λ_{j+1}-λ_1)/(1-λ̄_1 λ_{j+1})`, with the bar on `λ_1`. The TeX has the same.
`hypDiff_succ` is true also in the junk cases (proof `rv1_hypDiff_succ`, one `simp only`), so `δ^j = Δ^j·(1-λ̄_1λ_{j+1})`, and by (wd1) the spaces are the same.
The recursive reading `recHypDiff` does fail. `δ¹(x,y)=1-x̄y` is not symmetric, so the numerator of `δ²(a,b,c)` does not tend to `0` when `c→a`. I checked the formula of M11 in Lean (`rv1_rec`): for real `a≠c` and `Re b=0`, `b∉{a,c}`,
`δ²(a,b,c)=b(a+c)(1-ac)/(c-a)`.

## Definitions, one by one (Defs.lean)
* `IsWeight`, `IsDiscWeight`: literal. `ρ ≤ 1/2` is the PDF; **the TeX has `ρ ≤ 1`**, see T1.
* `hormanderAlgebra`: "`A,B>0`" is equivalent to the `sup` form of Section 5. Values outside `Ω` are free, as intended.
* `IsDiscreteIn`: closed and discrete in `Ω`. This is what the paper uses ("`Λ` has no accumulation points", p. 401).
* `growthSpace`, `traceSpace`, `IsInterpolating`: literal. All depend only on the values on `Λ`. `IsInterpolating` as an equality includes `R_Λ(A_p) ⊆ A_p(Λ)`, automatic if `Λ⊆Ω`; if `Λ⊄Ω` the definition may be false for a silly reason, but every use has `Λ⊆Ω`.
* `divDiff`: literal, `λ_{i+1} = v i`. `diffSpace divDiff p Λ n` is `X^n_p`: order `n`, `n+1` nodes. The text of Definition 1.2 says "order `n`" for `X^{n-1}`, but its formula and the abstract agree with the Lean.
* `IsWeaklySeparated`: literal in the plane; see minor 2 for the disc.
* Junk cases checked: `Λ` empty or finite; `#Λ < n+1` (`diffSpace` is everything, and so is `traceSpace`, consistent with the theorem); `n=0`; coincident nodes (excluded by injectivity; `divDiff_succ_eq_zero` is true without it, `0/0=0`); `Ω` empty; `Kᵢ<0`; `Λ` infinite and not discrete in `remark1_3`, `remark2_3`, `proposition2_1` (true).

## Findings
1. `recHypDiff` (docstring), minor. "The other possible reading" is too strong: one can also keep the first nodes and change the last one, `δ^j(z_1,…,z_{j+1}) = [δ^{j-1}(z_1,…,z_{j-1},z_{j+1}) - δ^{j-1}(z_1,…,z_j)]/b_{z_j}(z_{j+1})`.
   For it the maximum principle works (the numerator is holomorphic in the last variable and vanishes at `z_j`), so the inclusion of Proposition 2.1 holds. I believe, from memory and not checked, that this is Vasyunin's recursion.
   Fix: "Another reading …, with `δ^{n-1}` instead of `Δ^{n-1}` in the numerator". The same in NOTEBOOK.
2. `IsWeaklySeparated` in the disc, minor. Section 5 replaces the Euclidean distance by `ρ`, and the Lean keeps Euclidean discs. They are equivalent up to the constants, by `|a-b|/2 ≤ ρ(a,b) ≤ |a-b|/(1-|a|)` and (wd1), but only one direction appears (inside `disc_separation`, for interpolating sequences).
   Fix: one sentence in the docstring; optionally in `Main`, for `IsDiscWeight φ` and `Λ ⊆ ball 0 1`, the equivalence of `IsWeaklySeparated φ Λ` with the pairwise disjointness of the sets `{z ∈ ball 0 1 | ‖discQuotient a z‖ < ε * exp (-C * φ a)}`.
3. `discQuotient`, minor. `‖discQuotient a z‖` is `TauCeti.pseudoHyperbolicExpr z a` by definition (`TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic`). Keep the local definition (Defs imports only Mathlib, good for the comparator), and add a bridge lemma, `rfl` or `by simp [...]`, in `Main` or `Examples`, where M10 and M11 use the library.
   There is no duplicate of `divDiff`: the divided differences of Tau Ceti are for multivariate polynomials.
4. `IsHormanderWeight` (docstring), minor. Say that Hörmander's plurisubharmonicity is not assumed, as in the paper.
5. `IsHormanderWeight.exists_le_of_isCompact`, minor (proof text). With `IsCompact.induction_on` the neighbourhoods are in `𝓝[K] z`; say `mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ _)`.
6. `remark1_3`, minor (proof text). Correct, but `μ₀,…,μₙ` depend on `v`; so `|Δ^nω(W₀)|` must be bounded by the maximum over all injective tuples in `F` (the text says it, the implementer must not fix `μ`).
   For Lean use `u : ℕ → ℂ` and `W s := fun i : Fin (n+1) ↦ u (s+i)`, with `u` injective on `{0,…,2n+1}`, and telescope with `Finset.sum_range_sub`; windows in `Fin (2n+2)` are painful.

Hypotheses: all are used. `hp` in `add_mem_hormanderAlgebra` is needed (only for `p≥0`), and `mul_mem_hormanderAlgebra` rightly does without it.
Library names of M01-M04 checked with `#check`: `Fin.sum_univ_succ`, `Fin.sum_univ_castSucc`, `Fin.cons_self_tail`, `Complex.norm_le_of_forall_mem_frontier_norm_le`, `Complex.differentiableOn_dslope` (an iff, needs `Ω ∈ 𝓝 a`), `Polynomial.induction_on`, `Set.Infinite.exists_accPt_of_subset_isCompact`, `AccPt.mono`, `antitone_nat_of_succ_le`, `IsCompact.induction_on`.
Constants recomputed and correct: `exists_localControl`, `exists_one_add_norm_le`, `exists_norm_dslope_le` (`C=2e^{BE}/c`, `B'=BD+κ`), the induction of `exists_norm_divDiff_le`, `remark1_3`, `remark2_3`.
Interfaces: `LocalControl`, `IsDiscreteIn.mono`, `exists_le_norm_sub` and `newtonPoly` have the form in which M05-M10 state their use.

## Candidates for NOTEBOOK (mistakes of the paper, in the PDF and in the TeX)
* p. 398, Definition 1.2: "divided differences of order `n`" → "of order `n-1`"; "functions in `ω(Λ)`" → "functions `ω` on `Λ`".
* p. 398, Remark 1.3: `(λ_n-λ_0^1)` → `(λ_n-λ_1^0)`. If `Λ` has fewer than `2n` points the auxiliary points may not exist; for `Λ` finite the statement is trivial.
* p. 399, Remark 1.3: the estimate omits the factors `|λ_j-λ^0_{n-j+1}|` (this is where (w1) is used, and `B` increases) and the last term `Δ^{n-1}ω(λ_n^0,…,λ_1^0)`. The constant depends on the finite set, not on the chosen points.
* p. 399-400, Proposition 2.1: "for all `(z_1,…,z_j) ∈ ℂ^j`": the differences are defined only for different points; one must restrict to them or extend by continuity, and the extension is what the maximum principle needs.
* p. 400, Proposition 2.1: the last bound `Ae^{(B+D_0)[…]}` does not follow. (w2) gives `2Ae^{BE_0}e^{B(1+D_0)[…]}`, and `B(1+D_0) > B+D_0` if `B>1`.
* p. 400, Remark 2.3: `X_p^0(V)=X_p^n(V)` → `Λ`; `ω` is missing after `Δ^{n-1}`, twice. The same `V` on p. 403.
* p. 407: `D_H(λ,εe^{-Cφ(λ)}) = {ρ(z,λ) < e^{-Cφ(λ)}}` lacks `ε`.
* p. 407: `δ^j` is defined with `Δ^{j-1}`; it is not a recursion, and it should be said that this is intended (point B). If it was meant recursively in this form, the theorem fails for `n=3`.
* Simplification: (w1), (w2) can be replaced by Hörmander's conditions, which cover the plane and the disc at once.

## TeX (`arXiv-0803.2004v1.tex`) against PDF
Method: the TeX was compiled, both texts were compared word by word, and all the displays were compared by eye with the rendered pages.

### Mathematics: one difference
* **T1. (wd2), TeX line 846: `\rho(z,\zeta)\le1`; PDF p. 407: `ρ(z,ζ) ≤ 1/2`.** The TeX must be changed. With `≤ 1` the condition is on all pairs, so `φ` is bounded, against (wd1), and there would be no weights in the disc (proved: `rv1_tex_wd2`).

### Text
| | TeX line | TeX | PDF |
|---|---|---|---|
| T2 | 222 | techiques | techniques |
| T3 | 223 | multiplicites | multiplicities |
| T4 | 229 | inmediate | immediate |
| T5 | 49 | Action Integrée | Action Intégrée |
| T6 | 51 | MTM2005-008984-C02-02 | MTM2008-05561-C02-01 |
| T7 | 65 | Université Louis Pasteur | Université de Strasbourg |
| T8 | 37 | Hörmander algebras on discrete sequences | Hörmander Algebras on Discrete Sequences |
| T9 | 75 | Divided differences (keywords) | divided differences |
| T10 | 70 | `\subjclass{…}` | Mathematics Subject Classification (2000): use `\subjclass[2000]` |
| T11 | 72 | `\date{\today}` | no date; heading "Analysis and Mathematical Physics, Trends in Mathematics, 397-408, © 2009 Birkhäuser Verlag Basel/Switzerland" |
| T12 | 41-68 | one address per author, with commas | common address of Massaneda and Ortega-Cerdà, at the end ("08071-Barcelona, Spain"; "67084 Strasbourg CEDEX, France") |

### References
| | TeX line | TeX | PDF |
|---|---|---|---|
| T13 | 893 | Berenstein, C.A. - Gay, R. | C.A. Berenstein and R. Gay, |
| T14 | 913 | M. Ounaïes. (full stop) | M. Ounaïes, |
| T15 | 914 | hat over the whole of `\mathcal{E}^\prime` | hat over `\mathcal E` only: `\hat{\mathcal E}'(\R)` |
| T16 | 919 | M. Ounaïes. | M. Ounaïes, |
| T17 | 920 | growth conditions. To appear in Mich. Math. J. | growth conditions, Mich. Math. J. **56** (2008), no. 1, 155-171. |
| T18 | 923, 928 | Vasyunin, V. I. | V.I. Vasyunin, |

### Displays (same formulas)
* T19, lines 171-172 (Remark 1.3): `\times` at the end of a line and at the beginning of the next; PDF, only at the beginning.
* T20, lines 181-182 (Remark 1.3): `+` repeated at the line break; PDF, only at the beginning of the second line. Line 186: `+\cdots+` and then a new line; PDF, `+\cdots`, and the third line begins with `+`.
* T21, lines 256-258 (Proposition 2.1): `\le` repeated at the line break; PDF, only on the second line.
* T22, lines 697-702 (`f_{λ,j}`), 736-739 (`h_{λ,1}`), 750-754 (`h_{λ,2}`): two lines, no comma between them; PDF, one line, with a comma after the first formula. (`h_{λ,k}`, lines 765-770, has two lines and no comma in both.)
* T23, lines 459-467 and 521: `(i)_k`, `(ii)_k`, `(iii)_k` in italics; PDF, upright.
* T24, line 704: "Lemma 4.1(i) )"; PDF, "Lemma 4.1(i))".
* T25, line 35: end of proof `■`; PDF, `□`.

### Misprints that are in both (they are not TeX errors; correct them only as corrections of the paper)
`(λ_n-λ_0^1)` (l. 181); "order `n`" (l. 153); `X_p(V)` (l. 277, 586); `Δ^{n-1}(λ_2,…)` without `ω` (l. 286); `X^{n-1}(Λ)` without `p` (l. 382); "`Λ^n` is invariant by permutation of the `n+1` points" (l. 348); "suffices to chose" (l. 474);
`e^{-C_{k+1}p(λ)+B_{k+1})}` with wrong sign and parenthesis (l. 516); "to prove `(iii)_k`" for `k+1` (l. 521); "constant on each `D_λ∩Λ_j`" (l. 596); `Δ^{k-2}ω(α_1,…,α_k)` for `α_{k-1}`, and the sign of `α_1-α_k` (l. 619); "there exist `f`" (l. 623); "`Γ`.." (l. 642);
"if `α∉Λ_j∩D_λ`" for `α∈Λ_j∖D_λ` (l. 700); `e^{-Dp(α)}` for `e^{-Dp(λ)}` (l. 820); `ε` missing in `D_H` (l. 883).
