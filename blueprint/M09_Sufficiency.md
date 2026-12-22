# M09 Sufficiency (Section 4)
`Λ=⋃Lᵢ`, `LC(c,κ,D₀,E₀)`, `G(A₁,B₁)`. For `z∈S`, `N_z=Λ∩D(z,r_z)` is finite with at most `n` points, and `p(β) ≤ D₀p(z)+E₀`, `p(z) ≤ D₀p(β)+E₀` for `β∈N_z`.

**Products** (private lemma). If `N⊆N_z` has at most `n` points, `Π(w)=∏_{β∈N}(w-β)` satisfies `|Π(w)| ≤ ∏(1+|w|)(1+|β|) ≤ Ke^{nB₁(p(w)+D₀p(z))}` in `Ω`, `K=(A₁²e^{B₁E₀})^n` (each factor is `≥1`). State it for a `Finset` `N⊆N_z`, and pass to products over `Fin` with `Finset.prod_image`.

**`lemma4_2`.** Let `Π(w)=∏_{β∈N_z}(w-β)`. If `α∈Λ∖D(z,r_z)` and `β∈N_z`, `α` is in the disc of some `z'≠z`, and `|α-β| ≥ ae^{-B₀p(z')} ≥ ηe^{-B₀D₀p(α)}`, `η=min(1,ae^{-B₀E₀})`. So `ω(α)=1/Π(α)`, `α∈Λ∖D(z,r_z)`, and `ω=0` in `N_z`, satisfies
`|ω(α)| ≤ η^{-n}e^{nB₀D₀p(α)}`. By `IsInterpolating.exists_const` there are `fᵢ`, `i<n`, with `fᵢ=ω` on `Lᵢ` and `|fᵢ| ≤ C_iη^{-n}e^{B'_ip}`, constants independent of `z`. `F=∏ᵢ(1-Πfᵢ)`. On `N_z`, `Π=0` and `F=1`. At `α∈Lᵢ∖D(z,r_z)` the factor `i` is `0`. The bound follows from the lemma on products:
`|1-Πfᵢ| ≤ 1+|Π||fᵢ| ≤ (1+K C_iη^{-n})e^{…(p(z)+p(w))}`.

**`lemma4_3`.** *(In the paper `A, B` do not depend on `D`. The constant `A` does, already through `e^{Dp(λ)} ≤ e^{DE₀}e^{DD₀p(α)}`; only `B` is needed to be independent. The points `α_{λ,j}` may coincide or not exist.)*
Induction on `m=0,…,n`: there is `B_m>0` such that for all `D>0` there are `A,D'>0` such that for all `z∈S` there is `H` holomorphic in `Ω`, with `H=e^{Dp(z)}` on `N^m=⋃_{i<m}Lᵢ∩D(z,r_z)` and `|H(w)| ≤ Ae^{B_mp(z)}e^{D'p(w)}`. `m=0`: `H=0`.
Step: if `L_m∩D(z,r_z)⊆N^m`, `H'=H`. Otherwise let `α` be the point of `L_m∩D(z,r_z)`, `α∉N^m`, `q=|N^m| ≤ m`, `Π(w)=∏_{β∈N^m}(w-β)`, `y=(e^{Dp(z)}-H(α))/Π(α)`. The function `g=H-e^{Dp(z)}` vanishes on `N^m`, so `y=-Δ^qg(β₁,…,β_q,α)` (`divDiff_eq_of_eq_zero`). As
`|g| ≤ (Ae^{B_mp(z)}+e^{Dp(z)})e^{D'p}`, Proposition 2.1 with uniform constants (`exists_norm_divDiff_le`, applied with the exponent `D'` and with `A:=Ae^{B_mp(z)}+e^{Dp(z)}`; as `q` depends on `z`, take the constants for all `q≤m` before `z`) gives `|y| ≤ C(Ae^{B_mp(z)}+e^{Dp(z)})e^{B''∑p}`, the sum over at most `m+1` nodes of `D(z,r_z)`; by the comparison of `p(z)`, `p(β)` and `p(α)`,
`|y| ≤ A''e^{D''p(α)}`, with constants that depend on `D` but not on `z`. By `exists_const` for `L_m` and the values `y` at `α`, `0` at the other points, there is `h` with `h(α)=y` and `|h| ≤ A'''e^{D'''p}`. Put `H'=H+hΠ`; `H'=H` on `N^m` and `H'(α)=e^{Dp(z)}`.
Bound: `Ae^{B_mp(z)}e^{D'p(w)}+A'''e^{D'''p(w)}Ke^{nB₁(p(w)+D₀p(z))}`, so `B_{m+1}=max(B_m,nB₁D₀)`, independent of `D`.

**`exists_local_interpolation`.** Order `N_z=(α₀,…,α_k)`, `k≤n` (it is not empty: `z∈S⊆Λ` is in its disc), and `P=newtonPoly ω k α`. By Remark 1.3 `ω∈X^j` for `j≤n`, with common constants; so `|Δ^jω(α₀,…,α_j)| ≤ Ae^{B(n+1)(D₀p(z)+E₀)}`, and the products `∏_{i<j}(w-α_i)` are bounded by the lemma on products (now with `n+1` points), by some `Q≥1`. `newtonPoly` is recursive: prove by induction on `k` that `|newtonPoly ω k α w| ≤ (k+1)TQ` if `|Δ^jω(α₀,…,α_j)| ≤ T` and `∏_{i<j}|w-α_i| ≤ Q` for all the initial segments `j≤k`.

**`diffSpace_subset_traceSpace`.** Let `LC(c,κ,D₀,E₀)`; the `Lᵢ` are weakly separated (`IsInterpolating.isWeaklySeparated`); let `(S,r)` be the covering of Lemma 2.6 with radii `≤ce^{-κp}`. `S` is weakly separated (field `separated`), so `∑_{z∈S}e^{-Cp(z)}<∞` for some `C>0`. Constants: `B_F,A_F` of Lemma 4.2, `B_G` of Lemma 4.3,
`A_P,B_P` of the polynomials. Let `D=B_F+B_G+B_P+C`, and then `A_G,D'` for this `D`. `f(w)=∑_{z∈S}F_z(w)G_z(w)P_z(w)e^{-Dp(z)}`, with terms bounded by `A_FA_GA_Pe^{(B_F+D'+B_P)p(w)}e^{-Cp(z)}`. The series converges, `|f| ≤ A'e^{(B_F+D'+B_P)p}`, and `f` is holomorphic: near each `w₀∈Ω` `p` is bounded, so the
convergence is uniform there (`differentiableOn_tsum_of_summable_norm` in the disc near `w₀`). If `α∈Λ`, `α` is in the disc of only one `z`; the other terms vanish because `F_{z'}(α)=0`, and `f(α)=1·e^{Dp(z)}ω(α)e^{-Dp(z)}=ω(α)` (`tsum_eq_single`).

## Implementation notes
* `lemma4_3`: the exponent is fixed at the start, `B=nB₁D₀+1`, and the induction on `m` (`exists_of_lt`) is made with this `B`, instead of the recursion for `B_{m+1}`.
* `norm_newtonPoly_le` assumes the bounds of the divided differences and of the products for all the tuples of different points of the disc, not only for the initial segments of one tuple.
* `lemma4_3`: the step of the induction is the private lemma `exists_of_lt_succ`. The bound of `y` is `exists_norm_correction_le` (Proposition 2.1 with the same constants for all `q ≤ n` is `exists_norm_div_prod_le`), the bound of `H + hΠ` is `norm_add_mul_le`, and the interpolation of the single value `y` is `IsInterpolating.exists_apply_eq` (in `Interpolation.lean`).
* `lemma4_2`: the lower bound of `|Π(α)|` is `IsSeparatedCover.le_norm_prod_sub`, the bound of one factor `norm_one_sub_mul_le`, and that of the product `norm_prod_le_prod_mul_exp`.
* The bounds of the divided differences in `exists_local_interpolation` are `exists_norm_divDiff_le_of_mem_ball`.
* In `diffSpace_subset_traceSpace`, the weak separation of `S` is `IsSeparatedCover.isWeaklySeparated` (it uses `separated` and that the radii are positive), and the convergence of the series is `tsum_mem_hormanderAlgebra`.
* NOTEBOOK: in Lemma 4.3 of the paper the constants `A`, `B` are said not to depend on `D`; only `B` can be independent of `D` (`lemma4_3_printed_false`), and this is all that the construction uses.
