# M06 Covering (Lemma 2.6)
**`exists_isSeparatedCover`.** `LC(c₀,κ₀,D,E)`; by `LocalControl.mono` we may take `c₀ ≤ c` and `κ₀ ≥ κ`, and it is enough to get radii `≤ c₀e^{-κ₀p}`. Common constants `ε₀,C₀` (`exists_common_le_norm_sub`) with `|x-y| ≥ ε₀e^{-C₀p(x)}` for `x≠y` in the same `Lᵢ`. Put `C=max(C₀D,κ₀)`,
`ε=min(ε₀e^{-C₀E},c₀) ≤ 1`, `u(z)=εe^{-Cp(z)}`. It replaces (2.1) of the paper:

(2.1') if `x≠y` in the same `Lᵢ`, `z∈Ω` and `p(x) ≤ Dp(z)+E`, then `|x-y| ≥ ε₀e^{-C₀(Dp(z)+E)} ≥ u(z)`.

Constants `C_0=C`, `B_0=0`, `C_{k+1}=DC_k`, `B_{k+1}=B_k+C_kE`, and `δ_k(z)=2^{-3k}εe^{-C_kp(z)-B_k}`. Then `δ_{k+1} ≤ δ_k/8`, `δ_k ≤ 2^{-3k}u`, and if `z,w` are near (in any order), `δ_{k+1}(w) ≤ δ_k(z)/8`. Let `σ_k=∑_{j<k}2^{-(3j+2)} ≤ 2/7`.

Induction on `k=0,…,n` (the paper starts at `k=1`): there are `S_k⊆⋃_{i<k}Lᵢ` and `R=R^k` with
(i) `⋃_{i<k}Lᵢ⊆⋃_{z∈S_k}D(z,R_z)`; (ii) `δ_k(z) ≤ R_z ≤ σ_ku(z)`; (iii) `|z-w|-R_z-R_w ≥ δ_k(z)` for `z≠w` in `S_k` (in both orders).
`k=0`: `S=∅`. Step, with `Λ'=L_k` (the next sequence): `M₁` = the `z∈S_k` such that `D(z,R_z+δ_k(z)/4)` meets `Λ'`; `N₂` = the points of `Λ'` in none of these discs, `S_{k+1}=S_k∪N₂` (disjoint: `z` is in its own disc). New radii: `R'_z=R_z+δ_k(z)/4` in `M₁`, `R'_z=R_z` in
`S_k∖M₁`, `R'_z=δ_{k+1}(z)` in `N₂`. (i) is clear. (ii): `δ_{k+1} ≤ δ_k ≤ R`; `R_z+δ_k(z)/4 ≤ (σ_k+2^{-3k-2})u(z)`; `δ_{k+1} ≤ 2^{-3k-3}u ≤ u/4 ≤ σ_{k+1}u`. (iii), with `d=|z-w|-R'_z-R'_w`; it has to be `≥ δ_{k+1}(z)` and `≥ δ_{k+1}(w)`:
* `z,w∈S_k`: `d ≥ max(δ_k(z),δ_k(w)) - δ_k(z)/4 - δ_k(w)/4 ≥ max/2`.
* *far points*: if `|z-w| ≥ u(z)` and `|z-w| ≥ u(w)`, then `|z-w| ≥ (u(z)+u(w))/2`, and `R' ≤ (2/7)u`, so `d ≥ (3/14)(u(z)+u(w)) ≥ max(u(z),u(w))/8`, enough because `δ_{k+1} ≤ u/8`. This includes the case `z,w∈N₂`, by (2.1') with `z=x`.
  In the other cases we may assume that `|z-w| < u(z) ≤ c₀e^{-κ₀p(z)}` or `|z-w| < u(w)`, so `z,w` are near and `p` is comparable in both directions.
* `z∈M₁`, `w∈N₂`, near: let `β∈Λ'∩D(z,R'_z)`; `β≠w` because `w∈N₂`. `|β-z| < R'_z ≤ u(z) ≤ c₀e^{-κ₀p(z)}`, so `p(β) ≤ Dp(z)+E` and by (2.1') `|β-w| ≥ u(z)`. So `|z-w| ≥ u(z)-R'_z` and `d ≥ u(z)-2R'_z-R'_w ≥ (1-4/7-1/8)u(z) ≥ u(z)/8`,
  as `R'_w=δ_{k+1}(w) ≤ δ_k(z)/8 ≤ u(z)/8`. Also `δ_{k+1}(w) ≤ u(z)/8 ≤ d`.
* `z∈S_k∖M₁`, `w∈N₂`, near: `|z-w| ≥ R_z+δ_k(z)/4` and `R'_w=δ_{k+1}(w) ≤ δ_k(z)/8`, so `d ≥ δ_k(z)/8`, which is `≥ δ_{k+1}(z)` and `≥ δ_{k+1}(w)`.

Final data: `S=S_n`, `r=R^n`, `a=2^{-3n}εe^{-B_n}`, `B=C_n`. `subsingleton`: if `x≠y` in `Lᵢ∩D(z,r_z)`, then `p(x) ≤ Dp(z)+E` (near), so `u(z) ≤ |x-y| < 2r_z ≤ (4/7)u(z)`.
In Lean: fix `ε₀,C₀`, `u` and `δ_k` outside, and do the induction on `k≤n` for the union of the `L i` with `(i : ℕ) < k`. The constant `1/8` is attained in the last case: do not change the numbers. State the inductive step as a private lemma about sets `U` (the union so far) and `Λ'`, with the constants `C_k,B_k` as arguments, and apply it `n` times with `Fin.induction`/`Finset.induction_on`.

**`IsSeparatedCover.le_norm_sub`**: `|x-y| ≥ |z-w|-|x-z|-|y-w|`.

**`lemma2_6`**: the previous result with `c=κ=1`, `ε=1`, `b=1`, `B₂=1`. Lean proofs of `le_norm_sub` and `lemma2_6` from the main lemma: `/data/lean/papers-lean/MR2724622/scratch/rv2_iface.lean`.

## Implementation notes
Same argument and constants, presented differently. `σ_k` has the closed form `(2/7)(1-q)` with `q = 8^{-k}`, so no finite sums are needed. The constants
`C_k, B_k` are not defined as sequences: the invariant of the induction is existential in `a` (the factor `2^{-3k}εe^{-B_k}`), `B = C_k` and `q`
(`a ≤ qε`, `C ≤ B`), and the step takes `a' = ae^{-BE}/8`, `B' = DB`, `q' = q/8`. The induction is on the number of sequences (generalizing the family),
with `u` and `C, ε` fixed outside. The inductive step is `cover_step`, and its cases are `old_old`, `far_far`, `meet_new`, `miss_new`. An old and a new centre are treated in `old_new` (far, `M₁`, `S_k∖M₁`),
condition (i) is `union_subset_biUnion_ball` and the radius bounds (ii) are `old_radius`, `new_radius`. (2.1') is `le_norm_sub_of_norm_sub_lt` and the induction is `exists_cover_iUnion`.
`Covering.lean` imports `Separation.lean` for the radius estimates `mul_exp_neg_mul_le`, `mul_exp_neg_mul_le_of_le_mul_add`.
