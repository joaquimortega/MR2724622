# M11 Examples
**`isWeight_abs_im_add_log`.** (w1) `K=1/2`: `1+t² ≤ (1+t)²`. (w2) `D₀=1`, `E₀=2`: `|Im z| ≤ |Im w|+1`, `1+|z| ≤ 2(1+|w|)`, `log 2 ≤ 1`. **`isWeight_norm`.** (w1) `K=1/2`: `log(1+t²) ≤ 2log(1+t) ≤ 2t`. (w2) `D₀=E₀=1`.

**`isDiscWeight_korenblumWeight`.** `K=1`. (wd2): if `ρ(z,ζ) ≤ 1/2`, `1-|ζ|² ≤ 3(1-|z|²)` (`one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le` of the library, with `norm_discQuotient` and `pseudoHyperbolicExpr_comm`; or by hand), so `1-|ζ| ≤ 6(1-|z|)` and `φ(z) ≤ φ(ζ)+log 6`.

**`isInterpolating_korenblum_of_sparse`.** `s_k=1-x_k`, so `s_{k+m} ≤ 8^{-m}s_k`; `e^{Bφ(x_k)}=s_k^{-B}`. The points are different. `⊆` in `IsInterpolating` is trivial. Let `|ω(x_k)| ≤ As_k^{-B}` and `N∈ℕ`, `N ≥ B+1`. Let `b_j(z)=(z-x_j)/(1-x_jz)`; `|b_j| ≤ 1` in `𝔻`. For `M∈ℕ`
`f_M(z)=∑_{k<M}ω(x_k)∏_{j<M,j≠k}(b_j(z)/b_j(x_k))·((1-x_k²)/(1-x_kz))^N`. Then `f_M(x_k)=ω(x_k)` for `k<M`.
*Lower bound*: for `j<k`, `|b_j(x_k)|=(s_j-s_k)/(s_j+s_k-s_js_k) ≥ 1-2s_k/s_j ≥ 1-2·8^{-(k-j)}`, and the same with `j,k` exchanged; so `∏_{j≠k}|b_j(x_k)| ≥ 1-∑_{j≠k}2·8^{-|k-j|} ≥ 1-4/7=3/7`.
*Upper bound*: `|1-x_kz| ≥ 1-|z|` and `1-x_k² ≤ 2s_k`, so `|f_M(z)| ≤ (7/3)A2^N(1-|z|)^{-N}∑_ks_k^{N-B} ≤ (7/3)A2^N(8/7)(1-|z|)^{-N}`, as `s_k^{N-B} ≤ s_k ≤ 8^{-k}`.
By Montel's theorem (`TauCeti.montel`) a subsequence converges to `f` holomorphic in `𝔻` with the same bound, `|f| ≤ C e^{Nφ}`, and `f(x_k)=ω(x_k)`.

`∏(1-u_j) ≥ 1-∑u_j` is `Finset.one_sub_sum_le_prod` (Tau Ceti, `Algebra/Order/BigOperators/Ring/Finset.lean`), or prove it by induction.

**`lemma4_3_printed_false`.** `p(z)=|z|`, `L=![{1/16},{0}]`, `S={1/16}`, `r=1/8`, `a=1/8`, `B₀=c=κ=1`, `D₀=E₀=1`. At `w=0∈D(1/16,1/8)`, `p(0)=0`, so `e^{D/16} ≤ Ae^{B/16}` for all `D>0`, impossible. Sets with one point are interpolating (constant functions).
`LocalControl`: `|w-z| ≤ 1`. Lean proofs of the covering and of the contradiction: `cover_example`, `printed_false` in `/data/lean/papers-lean/MR2724622/scratch/rv3_check.lean`; also `rec2`, the formula of the next proof.

**`recHypDiff_counterexample`.** Let `s_k=16^{-(k+1)}`, `a_k=1-s_k`, `η_k=16^{-(k+1)²}`, `c_k=a_k+s_kη_k`, `b=i/2`, `Λ={b}∪{a_k}∪{c_k}`. `{a_k}` and `{c_k}` are sparse: `(15/16)s_k ≤ 1-c_k ≤ s_k`, so `1-c_{k+1} ≤ (1/15)(1-c_k)`. `{b}` is interpolating (constant functions).
`Λ` is discrete in `𝔻`: each compact subset of `𝔻` is in some `|z| ≤ R<1`, with finitely many points. The function `z` is bounded. For `x≠y`, `δ¹(x,y)=1-x̄y`; so for `a=a_k`, `c=c_k` (real)
`δ²(a,b,c)=[(1-b̄c)-(1-ab)](1-ac)/(c-a) = (i(a+c)/2)(1-ac)/(c-a)`, whose modulus is `≥ (15/16)s_k/(s_kη_k) = (15/16)16^{(k+1)²}`. If the differences of order 2 were bounded, this would be `≤ Ae^{B(φ(a)+φ(b)+φ(c))} = A(s_k·½·(1-c_k))^{-B} ≤ A(3·16^{2(k+1)})^B`, false for large `k`.

## Implementation notes
* Two files. `HormanderTraces/Korenblum.lean` has `korenblumWeight`, `isDiscWeight_korenblumWeight`, `isInterpolating_korenblum_of_sparse` and `traceSpace_subset_growthSpace`; `HormanderTraces/Examples.lean`, which imports it, has the two weights in the plane, `lemma4_3_printed_false` and `recHypDiff_counterexample`.
* Sparse sequences: the factors `b_j` are `discQuotient x_j`, and `|b_j| ≤ 1` is `TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one`. With `m=⌈B⌉` the exponent is `N=m+1`, so there are no real powers. In the lower bound of the product the quotients `s_k/s_j`, `j<k`, are summed by induction on `k`, and the `s_j`, `j>k`, by telescoping; both sums are at most `1/7`.
* `recHypDiff_counterexample`: there is no limit; any `k ≥ 3B+2A` contradicts the bound. The formula of the second difference does not need that the denominators `1-āb`, `1-b̄c` are different from `0`. That `Λ` is discrete follows from `Set.Infinite.of_accPt`, as each disc `|z|<R<1` has finitely many points of `Λ`.
* Names: the private `cover_example` is now `isSeparatedCover_two_points`; the private `blaschke` is gone (`discQuotient`); `one_sub_le_norm_one_sub_mul` is now the public `one_sub_norm_le_norm_one_sub_mul` of `Main`. The steps of the counterexample are the private lemmas `iUnion_seqL_subset`, `isDiscreteIn_iUnion_seqL`, `isInterpolating_seqL`, `id_mem_traceSpace_korenblum` and `id_notMem_diffSpace_recHypDiff`.
