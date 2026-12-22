# Referee rv3: M08 Necessity, M09 Sufficiency, M10 Main, M11 Examples

Read: the PDF (12 pages, authoritative), `Defs.lean`, all the statements of M01–M11, `blueprint/M01–M11`, `NOTEBOOK.md`.
Machine checks: `scratch/rv3_check.lean` (it compiles; `rec2`, `cover_example`, `printed_false` do not depend on `sorry`; the derivations of `mainTheorem` and `theorem5_disc` are only checks of interfaces, since they use scaffold statements that are still `sorry`). Numerics in floating point with 400 digits.

| Module | Verdict |
|---|---|
| M08 `Necessity` | accept |
| M09 `Sufficiency` | accept; minors 1, 2, 3 |
| M10 `Main` | accept |
| M11 `Examples` | accept; minors 4, 5, 6 |

No blocker, no major. All the statements are true as written, and the written proofs are correct line by line.

## Answers to the three questions

**(1) Faithfulness of `theorem1_4` and `theorem5_disc`: yes, both.**
* `IsWeight` is (w1), (w2), and `IsDiscWeight` is (wd1), (wd2) of the PDF (`ρ ≤ 1/2`; the arXiv TeX has `ρ ≤ 1`, which is incompatible with (wd1)). `A_p`, `R_Λ(A_p)`, `A_p(Λ)`, `X^{n-1}_p(Λ)` are the printed ones. The spaces depend only on the values on `Λ`, so the
  equality of sets of functions `ℂ → ℂ` is the equality of the spaces of sequences.
* `1 ≤ n` is needed: for `n = 0`, `n - 1 = 0` in `ℕ` and the right side says `Λ = ∅`. The paper has `X^{n-1}`, so `n ≥ 1` there too. The case `n = 1`, which Section 3 leaves out ("`n ≥ 2`"), is covered.
* The `L i` may be empty or overlap. This is right: a finite `Λ` with fewer than `n` points must be admitted. "Discrete" is "no accumulation point in `Ω`", as used in Lemma 2.4 (c)⇒(b).
* `hypDiff` is the printed definition: `Δ^{j-1}` in the numerator, `(λ_{j+1}-λ₁)/(1-λ̄₁λ_{j+1})` below. (The bar over `λ₁` is hardly visible on the page, but it is in the text layer of the PDF and in the TeX. Without it the space would be the same: `1-|λ₁| ≤ |1-λ₁λ_{j+1}| ≤ 2`.)
* Checked in Lean: `mainTheorem` follows from `proposition2_1`, `exists_iUnion_isInterpolating`, `diffSpace_subset_traceSpace`; `theorem5_disc` follows from `mainTheorem`, `IsDiscWeight.isHormanderWeight`, `diffSpace_hypDiff`; `hypDiff_succ` is `div_div_eq_mul_div, div_mul_eq_mul_div`. The interfaces agree.

**(2) `recHypDiff`: the claim is correct, and so is its proof.**
* By hand and in Lean (`rec2`, no `sorry`): for `a ≠ b ≠ c`, `δ²z(a,b,c) = (āb - b̄c)(1-āc)/(c-a)`. With `a, c` real and `b = i/2` it is `(i(a+c)/2)(1-ac)/(c-a)`, as in M11.
* `(a+c)/2 ≥ 15/16`, `1-ac ≥ 1-a = s_k`, `c-a = s_kη_k`: modulus `≥ (15/16)16^{(k+1)²}`. `1-c_k = s_k(1-η_k) ≥ (15/16)s_k`, so `e^{φ(a)+φ(b)+φ(c)} ≤ (32/15)16^{2(k+1)} ≤ 3·16^{2(k+1)}`. Quadratic against linear exponent: contradiction for every `B`. Sparsity: `1-c_{k+1} ≤ s_k/16 ≤ (1/15)(1-c_k)`.
* Numerically, the exponent `B` needed at step `k = 0,…,5` is `0.53, 1.00, 1.48, 1.97, 2.46, 2.96`: it grows linearly without bound. For `hypDiff` the same differences are `0` up to rounding (`Δ²z = 0`).
* `n = 3` is the first possible failure: the two readings coincide for the orders 0 and 1.
* **What fails is the shift recursion, not every recursive definition.** See finding 4: with the recursion in which the first nodes are fixed the theorem is true.

**(3) Lemma 4.3 is false as printed, not only a gap.** Counterexample: `p(z) = |z|`, `Λ₁ = {1/16}`, `Λ₂ = {0}`, `𝓛 = {1/16}`, `D_λ = D(1/16, 1/8)`.
* `p` is a weight (`isWeight_norm`), `Λ₁`, `Λ₂` are interpolating (they have one point: constant functions; checked by hand, it is not part of the Lean statement), and (i)–(iv) of Lemma 2.6 hold (`cover_example`, proved in Lean). The construction of the paper also gives a covering of this kind: (2.1) is empty for sets with one point, so `ε` can be near 1 and `C` small, and `R¹ = e^{-Cp(λ)}ε/4 > 1/16`.
* `0 ∈ Λ∩D_λ` and `p(0) = 0`. So `e^{D/16} = |G_λ(0)| ≤ Ae^{B/16}e^{D'·0} = Ae^{B/16}` for all `D > 0`, which is impossible if `A, B` do not depend on `D`, whatever `D'` is. Proved in Lean without `sorry`: `printed_false` in `scratch/rv3_check.lean`.
* Scope: it fails only because `p` can be `0`. If `p ≥ m > 0`, then `A_D e^{D'p(w)} ≤ e^{(D'+log⁺A_D/m)p(w)}`, and the printed statement is true (even with `A = 1`). Replacing `p` by `p+1` changes neither `A_p`, nor the spaces `X^n_p(Λ)`, nor the interpolating or weakly separated sequences. So the theorem is not affected.
* The corrected `lemma4_3` (`∃ B, ∀ D, ∃ A D', ∀ z ∈ S, ∃ G`) is true, and it is exactly what the final sum needs: `D = B_F+B_G+B_P+C` is chosen before `A_G, D'`.

## Findings

1. **`lemma4_3`, `NOTEBOOK.md` §1 item 4: minor (documentation).** They say that `A` depends on `D`, not that the printed lemma is false. *Fix*: say "false as printed", with the counterexample above and the remark on `p+1`. I recommend adding to `Examples.lean`
   the two theorems `cover_example` and `printed_false` of `scratch/rv3_check.lean` (complete proofs), for instance as `isSeparatedCover_example` and `lemma4_3_printed_false`. In the fixed version, either the corrected order of quantifiers, or "we may assume `p ≥ 1`".
2. **M09, `exists_local_interpolation`: minor (detail).** "The products are bounded by the lemma on products" uses the explicit sum of Newton's polynomial, but `newtonPoly` is recursive. *Fix*: prove by induction on `k`: if `|Δ^jω(α₀,…,α_j)| ≤ T` and `∏_{i<j}|w-α_i| ≤ Q` for `j ≤ k`, then `|newtonPoly ω k α w| ≤ (k+1)TQ`.
   The restriction of `α` to its first nodes is by `Fin.castSucc`, so the hypothesis must be stated for all the initial segments. State the private lemma on products for `Finset`s `N ⊆ N_z`, and use `Finset.prod_image` with the injectivity of `α` for the products over `Fin`. Here there are `n+1` sequences, so its exponent is `n+1`.
3. **M09, `lemma4_3`, step: minor (detail).** (a) `q = |N^m|` depends on `z`, so the constants of `exists_norm_divDiff_le` must be taken first for all `q ≤ m` (sum over `Finset.range (m+1)`), and then `z`. The text says it only in brackets. (b) `exists_norm_divDiff_le` must be applied with the exponent `D'` and with the number
   `Ae^{B_mp(z)}+e^{Dp(z)}` as its `A`; the order of its quantifiers (`∃ C B', ∀ A f v`) allows it. (c) For `q = 0`, `Π = 1` and `y = e^{Dp(z)}-H(α)`; the formula is still right.
4. **`recHypDiff` (docstring in `Defs.lean`), M11, `NOTEBOOK.md` §1 item 6: minor (accuracy).** "The other possible reading" is too strong. There is a third definition, `δ^j_N(λ₁,…,λ_{j+1}) = [δ_N^{j-1}(λ₁,…,λ_{j-1},λ_{j+1}) - δ_N^{j-1}(λ₁,…,λ_j)] / ((λ_{j+1}-λ_j)/(1-λ̄_jλ_{j+1}))`, with the first nodes fixed, and
   **for it the theorem of Section 5 is true for all `n`**. Proof that its space `Y^n` is `X^n`:
   * *Formula*: `δ_N^nω(v₀,…,v_n) = ∏_{j<n}(1-v̄_jv_n)·Δ^nω(v₀,…,v_n) + ∑_{i<n}c_iΔ^iω(v₀,…,v_i)`, with `|c_i| ≤ C(n)`. Induction: the quotient at `v_j` of `Q(z)Δ^jω(v₀,…,v_{j-1},z)` is `Q(z)Δ^{j+1}ω(v₀,…,v_j,z) + ((Q(z)-Q(v_j))/(z-v_j))Δ^jω(v₀,…,v_j)`, where `Q` is a polynomial with bounded coefficients; a lower term `c_i(z)Δ^iω(v₀,…,v_i)` gives `((c_i(z)-c_i(v_j))/(z-v_j))Δ^iω(v₀,…,v_i)`; all is then multiplied by `1-v̄_jz`, and the coefficients are again bounded polynomials. (Checked numerically for `n = 2, 3, 4`, error `< 1e-55`.)
   * `X^n ⊆ Y^n` by Remark 1.3. If `Y^n ⊆ Y^i` for all `i < n`, then `Y^n ⊆ X^n` by induction on the order, because `|1-v̄_jv_n| ≥ 1-|v_j| ≥ e^{-φ(v_j)/K}`.
   * `Y^n ⊆ Y^i`, `i < n`, by induction on `i`. If `Λ` is finite it is trivial. If `Λ` is infinite, take a finite `F ⊆ Λ` with at least `2n+1` points, so that there are always `n` points of `F` which are not nodes. As the points of `F` are isolated in `Λ`, `ρ(v,w) ≥ c_F > 0` for `w∈F`, `v∈Λ∖{w}`.
     With `β(v,w)` for the quotient, `δ_N^i(v₀,…,v_{i-1},w) = [δ_N^{i-1}(v₀,…,v_{i-2},w) - δ_N^{i-1}(v₀,…,v_{i-1})]/β(v_{i-1},w)` is bounded by `Y^{i-1}` (for `i = 0` it is `ω(w)`, a finite maximum). Then `δ_N^i(v₀,…,v_i) = δ_N^i(v₀,…,v_{i-1},w) + β(w,v_i)δ_N^{i+1}(v₀,…,v_{i-1},w,v_i)`, with `|β| ≤ 1`.
     Repeat for the last difference with new points `w', w'',…` of `F`: the intermediate terms, as `δ_N^{i+1}(v₀,…,v_{i-1},w,w') = [δ_N^i(…,w')-δ_N^i(…,w)]/β(w,w')`, are bounded by the previous ones, and the last one, of order `n`, by the hypothesis `ω∈Y^n`.

   *Fix*: docstring "The recursive reading of the printed formula, with `δ^{n-1}` instead of `Δ^{n-1}` in the numerator and the same nodes. With it the theorem fails (`recHypDiff_counterexample`)". In the notebook, add one sentence on the definition with the first nodes fixed. No Lean is needed.
5. **M11, `isDiscWeight_korenblumWeight`: minor (detail).** The library lemma is `AnalysisToolkit/Disc/PseudoHyperbolic.lean`, and it is stated with `TauCeti.pseudoHyperbolicExpr`. `Examples.lean` needs a `public import` of that file; `‖discQuotient ζ z‖ = pseudoHyperbolicExpr z ζ` by `pseudoHyperbolicExpr_def`; use it with `w = ζ`, `a = z` after `pseudoHyperbolicExpr_comm`.
6. **M11, `isInterpolating_korenblum_of_sparse`: minor (reference).** `∏(1-u_j) ≥ 1-∑u_j` is `Finset.one_sub_sum_le_prod` (Tau Ceti, `Algebra/Order/BigOperators/Ring/Finset.lean`; terms in `[0,1]`: here `u ≤ 2/8`). For `1 ≤ k` and `j < k` one has `|b_j(x_k)| = (s_j-s_k)/(s_j+s_k-s_js_k)` with positive denominator because `s < 1`.
   Numerically the least product found is `0.563 ≥ 3/7`.

## Line by line

* **M08 `mem_diffSpace`.** The transposition of `i ≠ 0` with the last index fixes `0`. `p(z) ≤ Dp(v₀)+E` is `LocalControl.ge` at the centre `z ∈ S ⊆ Ω`. The sums over `n+1` of the nodes are at most the whole sum because `p ≥ 0`. Constant `2A'a⁻¹e^{BE}`, exponent `B'+BD`: right.
* **M08 `exists_iUnion_isInterpolating`.** `ω̃` is well defined: one disc by `separated`, one point by `subsingleton`; for `x∈L_j`, `h.choose = x` by `subsingleton`. `p(y) ≤ Dp(z)+E` (`le`) and `p(z) ≤ Dp(x)+E` (`ge`). `n+1` neighbours give `n+1` sequences: the indices agree. It holds also for `n = 0`, `Λ = ∅`.
* **M09 `lemma4_2`.** `α` is in the disc of `z' ≠ z`; `le_norm_sub` is used with `z'` as first centre, and `ge` gives `p(z') ≤ D₀p(α)+E₀`. `η ≤ 1` allows the exponent `n` instead of `|N_z|`. Constants independent of `z`: right. For `n = 0`, `S = ∅`.
* **M09 `lemma4_3`.** `y = -Δ^qg(β₁,…,β_q,α)`: right sign. `B_{m+1} = max(B_m, nB₁D₀)` does not contain `D`: right. The case `L_m∩D(z,r_z) ⊆ N^m` includes the empty intersection and the repeated points.
* **M09 `diffSpace_subset_traceSpace`.** `S` is weakly separated by `separated`, as `r > 0`. The exponents add up as written. `f(α) = ω(α)`, with `e^{-Dp(z)}` at the centre `z`. If `S = ∅`, `f = 0`. No hypothesis of discreteness is needed.
* **M10 `diffSpace_hypDiff`.** `1-|v₀| ≤ |1-v̄₀v_{n+1}| ≤ 2` and (wd1): right. **`disc_separation`**: `|x-a| ≤ 2ρ(x,a)`; the constant `C` can be increased because `φ ≥ 0`, and `(1-|a|)² ≤ 1`: right.
* **M11 weights.** All the constants are right. The library lemmas named in M09 and M11 exist (`Complex.differentiableOn_tsum_of_summable_norm`, `TauCeti.montel`, `one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le`).
* **M11 `isInterpolating_korenblum_of_sparse`.** `N ≥ B+1` and `s_k < 1` give `s_k^{N-B} ≤ s_k ≤ 8^{-k}`. The limit has the values `ω(x_k)`, because `f_M(x_k) = ω(x_k)` for `M > k`.

## For NOTEBOOK.md
Confirmed in the PDF, already there: items 4–6 of §1 (with the changes of findings 1 and 4), and the misprints of pp. 403–407. To add:
* p. 406: "there exist constants `A, B > 0` not depending on `D`" in the bound of `|f(z)|` repeats the error of Lemma 4.3; `A` depends on `D`, which is harmless because `D` is fixed there.
* p. 403: Section 3 assumes `n ≥ 2`. For `n = 1` the statement is the definition of interpolating sequence; the same proof works.
* p. 406: §4 already says that `𝓛` is weakly separated. Add only that the paper cites Lemma 4.1 (ii), which is stated for interpolating sequences.
