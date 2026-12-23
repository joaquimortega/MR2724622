# Notebook: X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *Traces of Hörmander algebras on discrete sequences*

Pages are those of the printed version (Trends in Mathematics, 2009, 397–408), which is the authoritative source. "Fixed" means corrected in `fixed/hormander_traces_fixed.pdf`.
The Main Theorem (Theorem 1.4) is correct as stated, and so is its version in the disc with the hyperbolic divided differences as they are printed.

## 1. Mistakes and gaps

1. **Lemma 2.4, (c) ⇒ (b), p. 401: order of the constants.** The proof fixes `C`, constructs the subsequence `𝓛` and the sequence `ω`, and at the end chooses `C = B(nD₀+1)` "for any constant `B`". But `ω` depends on `C`, so this only shows that for each `B` there is an `ω ∈ X^{n-1}`
   which does not satisfy the estimate of `X^n` with this `B`; it does not give one `ω ∈ X^{n-1} ∖ X^n` (an example where the `ω` of the paper is in `X^n`, for `n = 1`, is in `reviews/rv2_separation_covering.md`, N1). *Fix*: choose `α^l` with at least `n` points of `Λ∖𝓛` in the disc `D(α^l, l⁻¹e^{-l p(α^l)})`, so that `C = l` grows with `l`. Then
   `|Δ^nω(λ₁^l,…,λ_n^l,α^l)|e^{-B(p(λ₁^l)+⋯+p(α^l))} ≥ l e^{-BnE₀}` for every `l ≥ B(nD₀+1)`.
2. **Same proof: the selection of `𝓛`** is only asserted. It needs the argument that the bad points are not in a bounded set (otherwise one of the finitely many points would be an accumulation point of `Λ`), so that the `α^l` can be taken at mutual distances at least 1.
3. **Same proof: `ω ∈ X^{n-1}`.** "We don't need to consider the case where the points are distant" is not justified. By Lagrange's formula `Δ^{n-1}ω(λ₁,…,λ_n) = ∑ᵢω(λᵢ)∏_{j≠i}(λᵢ-λⱼ)⁻¹`, and each term is at most 1, because `λ₁^l,…,λ_{n-1}^l` are the points closest to `α^l`. So the
   divided differences are bounded by `n` in all the cases, without distinctions. The printed equality `|Δ^{n-1}ω(λ₁,…,λ_{n-1},α^l)| = |ω(α^l)|∏|α^l-λ_k^l|⁻¹` has `λ_k^l` instead of `λ_k`.
4. **Lemma 4.3, p. 405, is false as printed**: it says that `A` and `B` do not depend on `D`. Counterexample (`lemma4_3_printed_false`): `p(z) = |z|`, `Λ₁ = {1/16}`, `Λ₂ = {0}`, `𝓛 = {1/16}`, `D_λ = D(1/16, 1/8)`. As `0 ∈ D_λ` and `p(0) = 0`, the lemma would give
   `e^{D/16} = |G_λ(0)| ≤ Ae^{B/16}` for all `D > 0`. In the proof `e^{Dp(λ)} ≤ Ae^{D'p(α_{λ,1})}` has already `A = e^{DE₀}`. *Fix*: only `B` is independent of `D`, and this is all that the end of the proof of the theorem needs: `D` is chosen from `B`, and then `A` is a constant. (The same words
   are repeated on p. 406, in the bound of `|f(z)|`.) If `p` is bounded below by a positive constant the printed lemma is true, and `p` can be replaced by `p+1` without changing any of the spaces.
5. **Lemma 4.3, proof.** The bound of `h_{λ,k}(α_{λ,k})`, where the points `α_{λ,i}` of one disc can be arbitrarily close, is only justified for `k = 2`. The quotient is, except for the sign, the divided difference of order `k-1` of `H_{λ,k-1}-e^{Dp(λ)}`, which vanishes at `α_{λ,1},…,α_{λ,k-1}`; so the bound
   follows from Proposition 2.1, with constants that depend only on the bounds of `H_{λ,k-1}`. Also, "without loss of generality `D_λ∩Λ_j = {α_{λ,j}}` for all `j`" is not possible if the intersection is empty or if `α_{λ,j}` coincides with a previous point; in these cases take `h_{λ,j} = 0`.
6. **Section 5, p. 407: the hyperbolic divided differences.** In the printed definition of `δ^jω` the numerator has the *Euclidean* differences `Δ^{j-1}ω`. So `δ^jω = (1-λ̄₁λ_{j+1})Δ^jω`, the factor is between `1-|λ₁| ≥ e^{-φ(λ₁)/K}` and 2, the spaces are the same as with the Euclidean differences, and the theorem holds.
   It would be natural to read the definition as a recursion, with `δ^{j-1}ω` in the numerator. **With this reading the theorem is false for `n = 3`** (`recHypDiff_counterexample`): these differences are not invariant by permutations, and for `f(z) = z`,
   `δ²f(λ₁,λ₂,λ₃) = (λ̄₁λ₂-λ̄₂λ₃)(1-λ̄₁λ₃)/(λ₃-λ₁)`, which is not bounded when `λ₃ → λ₁` and `λ₁λ̄₂` is not real. The fixed version says explicitly that the numerator is Euclidean.
   (What fails is this recursion, not any recursion. If the first nodes are fixed, `δ^jω(λ₁,…,λ_{j+1}) = [δ^{j-1}ω(λ₁,…,λ_{j-1},λ_{j+1})-δ^{j-1}ω(λ₁,…,λ_j)]·(1-λ̄_jλ_{j+1})/(λ_{j+1}-λ_j)`, the spaces are again the same and the theorem holds; the proof is in `reviews/rv3_main_disc.md`, finding 4. It is not formalized.)
7. **Proposition 2.1, pp. 399–400.** The maximum principle and (w2) give `2Ae^{BE₀}e^{B(1+D₀)[⋯]}`, not `Ae^{(B+D₀)[⋯]}`. The estimate is stated for all `(z₁,…,z_j) ∈ ℂ^j`, but the divided differences are defined only for different points; the maximum principle uses their holomorphic extension.
8. **Remark 1.3, p. 398: finite `Λ`.** If `Λ` is finite there may not be `n` points of `Λ` different from `λ₁,…,λ_n`. This case is trivial (finitely many divided differences). The estimate omits the factors `|λ_j-λ⁰_i|`, which is where (w1) is used and `B` increases, and the last term `Δ^{n-1}ω(λ_n⁰,…,λ₁⁰)`. Also `λ₀¹` must be `λ₁⁰` in the first line of the formula.
9. **Lemma 2.6, proof, p. 403.** (a) The last line of the case `λ∈𝓜₁`, `λ'∈𝓝₂` must have `3/7-2^{-3k}`, not `3/4-2^{-3k}` (it is still at least `2^{-3k-3}`). (b) In the last case the final bound is `2^{-3k-3}εe^{-C_kp(λ)-B_k}`; the printed `2^{-3k-3}εe^{-Cp(λ)}` is larger, because `C ≤ C_k`.
   (c) In the lower bound of `R_λ^{k+1}` the exponent is `-C_{k+1}p(λ)-B_{k+1}`. (d) What is proved is `(iii)_{k+1}`, not `(iii)_k`; it is needed also with `λ'` in the place of `λ`; that bound follows from the choice of `C_{k+1}, B_{k+1}`. (e) p. 402: that `D(λ,r_λ)` has at most one point of each `Λ_j` needs `2r_λ ≤ εe^{-Cp(λ)}`, not only `r_λ < εe^{-Cp(λ)}`; it holds because `r_λ ≤ (2/7)εe^{-Cp(λ)}`, and (w2) is used.

## 2. Misprints and small imprecisions

- p. 398: "divided differences of order `n`" are of order `n-1` in the definition of `X^{n-1}_p(Λ)`; "functions in `ω(Λ)`".
- (w2), (wd2): the proofs use `D₀ ≥ 1`, which can be assumed because `p ≥ 0`.
- p. 400, Remark 2.3, and p. 403, Section 3: `V` is `Λ`; `Δ^{n-1}(λ₂,…)` is `Δ^{n-1}ω(λ₂,…)`.
- p. 400, Lemma 2.4, (a) ⇒ (b): it uses also (w2), to compare `p` at the points of the disc and at its centre.
- pp. 400–401: "`Λ^n` is invariant by permutation of the `n+1` points": it is `Λ^{n+1}`, and what is used is that `Δ^nω` is invariant.
- p. 402, (2.1): the exponent is `-(C/D₀)(p(λ)-E₀)`.
- p. 403, Section 3 assumes `n ≥ 2`; for `n = 1` the statement is the definition of interpolating sequence. The extended sequence is constant on `D_λ∩Λ`, not only on `D_λ∩Λ_j`.
- p. 404: the second difference in the numerator is `Δ^{k-2}ω(α₁,…,α_{k-1})`.
- p. 405, Lemma 4.2: `f_{λ,j}(α) = ∏(α-β)⁻¹` for `α∈Λ_j∖D_λ` (printed: `α∉Λ_j∩D_λ`).
- p. 406: `|P_λ(z)| ≤ A(1+|z|)^k e^{⋯}` (printed `|z|^k`). Lemma 4.1 (ii) is stated for interpolating sequences and used for `𝓛`, which is contained in a union of them. In the last computation `e^{-Dp(λ)}`, not `e^{-Dp(α)}`.
- p. 407: the discs `D_H(λ,εe^{-Cφ(λ)})` are `{z : ρ(z,λ) < εe^{-Cφ(λ)}}` (`ε` is missing).
- The TeX of arXiv (v1) has (wd2) with `ρ(z,ζ) ≤ 1`, which is all the disc and is not compatible with (wd1); the printed version has the correct `ρ(z,ζ) ≤ 1/2`.

## 3. Clarifications and choices of the formalization

- **One proof for the plane and the disc.** Section 5 leaves the case of the disc to the reader. All is proved for a weight on an open set `Ω` in the sense of Hörmander: `p ≥ 0`, `log(1+|z|²) = O(1+p)`, and `|w-z| ≤ e^{-(K₁p(z)+K₂)}` implies `w∈Ω` and `p(w) ≤ K₃p(z)+K₄`. The weights of the paper in the plane
  (`K₁=0`) and in the disc (`e^{-φ/K} ≤ 1-|z|`) are of this kind, so Theorem 1.4 and the theorem of Section 5 are particular cases of one theorem. The argument is that of the paper.
- **Departures from the argument of the paper.** Where the paper is wrong or has a gap the proof is the one described as *Fix* in Section 1. Of the simplifications of Section 4, all are used in the formal proofs except the first one: Corollary 2.5 is proved as in the paper, from Lemma 2.4, and the shorter proof is a separate theorem.
- "Discrete" means without accumulation points in `Ω`; it is used in Lemma 2.4, (c) ⇒ (b).
- The sequences of the union may be empty or have common points.
- **Lemma 4.1** (quoted from Berenstein–Gay) is proved: Baire's theorem in the Banach space of the values and Montel's theorem replace the open mapping theorem for (LF)-spaces. The weight is not assumed continuous nor measurable.

## 4. Simplifications

- Corollary 2.5 follows directly from Lemma 4.1 (i), without Lemma 2.4, and it is not necessary to assume that `Λ` is discrete (`IsInterpolating.isWeaklySeparated`).
- Lemma 2.4, (c) ⇒ (b): with Lagrange's formula no distinction of cases is needed (item 3 of Section 1).
- Remark 1.3: with the sequence `u = (λ₁⁰,…,λ_n⁰,λ₁,…,λ_n)` the telescopic sum uses only the definition of the divided differences.
- Lemma 2.6: the induction can start at `k = 0`, with the empty sequence.
- Proposition 2.1: near the node the difference quotient `(f(z)-f(a))/(z-a)` is estimated with Schwarz's lemma for the disc `D(a,r)` instead of the maximum principle on the circle; the constants are the same.
- Lemma 2.4, (c) ⇒ (b): each of the finitely many points of `Λ` in a compact set is isolated, so it is not a bad point for `l` large; this gives at once bad points outside every compact set (item 2 of Section 1).
- Lemma 2.4, (b) ⇒ (a): a maximal family of disjoint discs is given by Vitali's covering lemma.
- Lemma 4.3: with Proposition 2.1 the exponent can be fixed before the induction on `k` (`B = nB₁D₀+1`, where `1+|z| ≤ A₁e^{B₁p(z)}`), instead of increasing it in each step.
- End of Section 4: `𝓛` is weakly separated by Lemma 2.6 (iii), so the convergence of `∑_{λ∈𝓛}e^{-Cp(λ)}` does not need the decomposition in `n` sequences.
