# M08 Necessity (Section 3)
**`IsSeparatedCover.mem_diffSpace`.** Induction on `k`. `k=0`: `diffSpace_zero`. Step: `|Δ^kω| ≤ A'e^{B'∑p}`; `v` injective with `k+2` nodes in `Λ=⋃Lᵢ`. Each node is in one disc of the covering. If all of them are in the disc of the node `v₀`, `ω` is constant on the nodes and `Δ^{k+1}ω(v)=0`
(`divDiff_succ_eq_zero`). Otherwise some `vᵢ`, `i≠0`, is in another disc; by `divDiff_comp_perm` we may assume that it is the last one. If `z` is the centre of the disc of `v₀`, `|v_{k+1}-v₀| ≥ ae^{-Bp(z)} ≥ ae^{-B(Dp(v₀)+E)}` (`le_norm_sub`, and `|v₀-z| < r_z ≤ ce^{-κp(z)}`).
So `|Δ^{k+1}ω(v)| ≤ 2A'a⁻¹e^{BE}e^{(B'+BD)∑p}`.

**`exists_iUnion_isInterpolating`.** By Proposition 2.1 `X^n=R_Λ(A_p)⊆X^{n+1}`, and with Remark 1.3 `X^n=X^{n+1}`. By Lemma 2.4 (c)⇒(b)⇒(a), `Λ=⋃_{i≤n}Lᵢ` with `Lᵢ` weakly separated. Let `LC(c,κ,D,E)` and let `(S,r)` be a covering with radii `≤ce^{-κp}`. Fix `j` and `ω∈A_p(L_j)`, `|ω| ≤ A'e^{B'p}` on `L_j`. Define
`ω̃(x)=ω(y)` if `x` is in a disc `D(z,r_z)`, `z∈S`, that contains a (unique) point `y∈L_j`, and `ω̃(x)=0` otherwise; the disc is unique by `separated`. (Define it on `ℂ` with `if h : ∃ y ∈ L_j, ∃ z ∈ S, x ∈ ball z (r z) ∧ y ∈ ball z (r z) then ω h.choose else 0`.)
Then `ω̃=ω` on `L_j` (`subsingleton`), `ω̃` is constant on the discs, and `|ω̃(x)| ≤ A'e^{B'p(y)}` with `p(y) ≤ Dp(z)+E ≤ D(Dp(x)+E)+E`. So `ω̃∈X^n=R_Λ(A_p)`, and `f∈A_p` with `f=ω̃` on `Λ` interpolates `ω` on `L_j`. The other inclusion in `IsInterpolating` is trivial, as `L_j⊆Ω`.

## Implementation notes
* The extension `ω̃` is defined inside the proof of `exists_iUnion_isInterpolating`; the bound of `Δ^{k+1}ω` for nodes in two different discs is the private lemma `norm_divDiff_le_of_ne`.
* The inclusion `R_{L_j}(A_p) ⊆ A_p(L_j)` is `proposition2_1` of order `0` with `diffSpace_zero`.
