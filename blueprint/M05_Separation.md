# M05 Separation (Lemma 2.4, Corollary 2.5)
Constants `LC(c,κ,D,E)`.

**(a) ⇒ (b), `hasFewNeighbours_of_iUnion`.** There are common `ε₀,C₀>0` with `|x-y| ≥ ε₀e^{-C₀p(x)}` for different `x,y` in the same `Lᵢ` (`exists_common_le_norm_sub`). Let `ε=min(ε₀e^{-C₀E}/2,c)`, `C=max(C₀D,κ)`.
If `x≠y` in `Lᵢ∩D(z,εe^{-Cp(z)})`, then `p(x) ≤ Dp(z)+E` and `|x-y| < 2εe^{-Cp(z)} ≤ ε₀e^{-C₀(Dp(z)+E)} ≤ ε₀e^{-C₀p(x)}`, impossible. So each `Lᵢ` has at most one point in the disc, and `Λ` at most `n`.

**(b) ⇒ (a), `HasFewNeighbours.exists_iUnion`.** Induction on `n`, for all `Λ⊆Ω`. We may take `ε≤c` and `C≥κ` (smaller discs). `n=0`: `Λ=∅`. For `n+1`: `ε'=εe^{-CE}/2`, `C'=CD`. By Zorn's lemma (`zorn_subset`) there is a maximal `Λ₁⊆Λ` such that
the discs `D(λ,ε'e^{-C'p(λ)})`, `λ∈Λ₁`, are pairwise disjoint; `Λ₁` is weakly separated. Let `α∈Λ∖Λ₁`. By maximality there is `λ∈Λ₁` with `|λ-α| < ε'e^{-C'p(λ)}+ε'e^{-C'p(α)}`. Then `|λ-α| < εe^{-Cp(α)}`:
if `p(α) ≤ p(λ)` the sum is at most `2ε'e^{-C'p(α)} ≤ εe^{-Cp(α)}`; if `p(λ) ≤ p(α)` it is at most `2ε'e^{-C'p(λ)} = εe^{-C(Dp(λ)+E)} ≤ c e^{-κp(λ)}`, so `p(α) ≤ Dp(λ)+E` and it is at most `εe^{-Cp(α)}`.
So `D(α,εe^{-Cp(α)})` has at most `n` points of `Λ∖Λ₁`, and the induction hypothesis applies to `Λ∖Λ₁` with the same `ε, C` (state the induction for fixed `ε≤c`, `C≥κ` and all `Λ⊆Ω`; in the step cancel `1` in `ℕ∞`; the new family is `Fin.cons Λ₁ L'`).

**(b) ⇒ (c), `HasFewNeighbours.diffSpace_eq`** (at most `n+1` points, `X^n=X^{n+1}`). `⊇` is Remark 1.3. Let `|Δ^nω| ≤ Ae^{B∑p}` and `v` injective with `n+2` nodes in `Λ`. Not all of them are in `D(v₀,εe^{-Cp(v₀)})`; let `v_k` be outside, `k≠0`.
Permute `k` and the last index: by `divDiff_comp_perm` we may assume that `k` is the last one. Then `|Δ^{n+1}ω(v)| ≤ 2Ae^{B∑p}ε⁻¹e^{Cp(v₀)}`.

**(c) ⇒ (b), `hasFewNeighbours_of_diffSpace_eq`.** Suppose that (b) fails for `n+1`; we find `ω∈X^n∖X^{n+1}`.
*(The paper takes a fixed `C`, constructs `ω`, and at the end chooses `C` depending on `B`. This does not show `ω∉X^{n+1}`, where `B` is arbitrary for one `ω`. We use radii with `C=l→∞`.)*

1. *Bad points.* Let `P_l` be the set of `z∈Λ` such that `D(z,(l+1)⁻¹e^{-lp(z)})` has more than `n+1` points of `Λ`. `P_{l+1}⊆P_l`, as `p≥0`; for `l≥1`, `P_l≠∅` by the negation of (b) with `ε=(l+1)⁻¹`, `C=l`; so also `P_0≠∅`. **Claim**: for each compact `Q⊆Ω` and each `m`, `P_m⊄Q`. If `P_m⊆Q`, the sets `P_l`, `l≥m`, are nonempty subsets
   of the finite set `Λ∩Q` and decrease, so they have a common point `z`; for all `l` there is another point of `Λ` at distance `<1/(l+1)`, so `z` is an accumulation point of `Λ`.
2. *Selection.* Let `s(z)=c e^{-κp(z)}`, `t(z)=c e^{-κE}e^{-κDp(z)} ≤ s(z)`, and `m₀ ≥ max(κD, c⁻¹e^{κE})`. There are points `α_k` and integers `l_k ≥ m₀`, strictly increasing, with `α_k∈P_{l_k}` and `α_k∉closedBall(α_j,s(α_j))` for `j<k`: the finite union of these closed
   discs is compact in `Ω`; use `exists_seq_of_forall_finset_exists` in `ℕ×ℂ`. Then `|α_j-α_k| > t(α_k)` for `j≠k`: clear if `j>k`; if `j<k` and `|α_j-α_k| ≤ t(α_k)`, then `p(α_j) ≤ Dp(α_k)+E`, so `s(α_j) ≥ t(α_k) ≥ |α_j-α_k|`, impossible.
   Let `ρ_k=(l_k+1)⁻¹e^{-l_kp(α_k)}`; by the choice of `m₀`, `ρ_k ≤ t(α_k)`. So the points of `Λ` in `D(α_k,ρ_k)`, except `α_k`, are not in `𝓛={α_j}`. They are a finite set `F_k` with at least `n+1` points.
3. *Nearest points* (private lemma). Let `F⊆Λ∖{α}` be the finite set of the points of `Λ∖{α}` in `D(α,ρ)`, with `|F| ≥ n`. There is `S⊆F` with `|S|=n` such that `∏_{μ∈S}|α-μ| ≤ ∏_{μ∈T}|α-μ|` for every `T⊆Λ∖{α}` with `n` points. Proof: take `S` with the minimal
   product among the subsets of `F` with `n` points. Given `T`, `|T∖F| ≤ |F∖T|`; let `U⊆F∖T` with `|U|=|T∖F|` and `T'=(T∩F)∪U`. The factors of `U` are `<ρ` and those of `T∖F` are `≥ρ`, so `∏_S ≤ ∏_{T'} ≤ ∏_T`.
4. *The sequence.* `S_k⊆F_k` as in 3, `μ_k∈F_k∖S_k`; `ω(α_k)=∏_{μ∈S_k}(α_k-μ)` and `ω=0` outside `𝓛`.
5. *`ω∈X^n`*: by Lagrange's formula `|Δ^nω(v)| ≤ ∑ᵢ|ω(vᵢ)|/∏_{j≠i}|vᵢ-vⱼ| ≤ n+1`, because if `vᵢ=α_k` the other nodes are `n` points of `Λ∖{α_k}`. (No need to separate the cases of the paper, "distant points" and "at most one point in `𝓛`".)
6. *`ω∉X^{n+1}`*: with the nodes `S_k∪{μ_k}∪{α_k}`, where `ω` is `0` except at `α_k`, `|Δ^{n+1}ω| = |ω(α_k)|/(|α_k-μ_k|∏_{S_k}|α_k-μ|) = 1/|α_k-μ_k| > (l_k+1)e^{l_kp(α_k)}`. If it is `≤ Ae^{B∑p}`, as `p(μ) ≤ Dp(α_k)+E` for `μ∈F_k`,
   `l_k+1 ≤ Ae^{B(n+1)E}e^{(B((n+1)D+1)-l_k)p(α_k)} ≤ Ae^{B(n+1)E}` when `l_k ≥ B((n+1)D+1)`; false for large `k`.

**`lemma2_4`**: the four implications; write `n=m+1`. Complete Lean proofs of `lemma2_4` and `corollary2_5` from the other statements are in `/data/lean/papers-lean/MR2724622/scratch/rv2_iface.lean`.

**`corollary2_5`** (proof of the paper): `X^0=A_p(Λ)=R_Λ(A_p)⊆X^1` by Proposition 2.1, so `X^0=X^1`, and Lemma 2.4 with `n=1` gives `Λ=L₀` weakly separated.

## Implementation notes
The proof of (c) ⇒ (b) is divided in private lemmas: step 1 is `exists_bad_notMem`, step 2 `exists_bad_seq`, step 3 `exists_min_prod` and `exists_nearest`, steps 4 and 5 `extend_mem_diffSpace`, step 6 `extend_notMem_diffSpace` with `exists_divDiff_of_eq_zero`.
In step 1 the decreasing sequence `P_l` is not used: each of the finitely many points of `Λ∩Q` is isolated in `Λ`, so it is not a bad point for `l` large, and the negation of (b) for such an `l` gives a bad point outside `Q`.
In (b) ⇒ (a) the maximal family `Λ₁` is given by Mathlib's Vitali lemma `Vitali.exists_disjoint_subfamily_covering_enlargement` (the radii are bounded by `ε'`), not by a separate use of Zorn's lemma;
the estimate `|λ-α| < εe^{-Cp(α)}` for intersecting discs is the private lemma `norm_sub_lt_of_not_disjoint`, and the induction is `exists_iUnion_aux`.
The file has the public estimates `mul_exp_neg_mul_le` (smaller factor, larger exponent), `mul_exp_neg_mul_le_of_le_mul_add` (`s ≤ Dt+E` gives `ae^{-BE}e^{-BDt} ≤ ae^{-Bs}`) and `LocalControl.le_mul_add_self` (`p ≤ Dp+E` on `Ω`), also used by M06.
