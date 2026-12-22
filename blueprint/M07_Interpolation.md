# M07 Interpolation (Lemma 4.1)
**`IsInterpolating.exists_const`.** We may replace `B` by `max(B,1)`. Let `E=ℓ^∞(Γ)` (`lp (fun _ : Γ ↦ ℂ) ∞`), a Banach space, and for `m∈ℕ`
`T_m={v∈E : ∃ f holomorphic in Ω, |f| ≤ me^{mp} in Ω, f(γ)=v(γ)e^{Bp(γ)} for γ∈Γ}`.
* `⋃T_m=E`: `ω(γ)=v(γ)e^{Bp(γ)}` (extended by `0`) is in `growthSpace p Γ=traceSpace Ω p Γ`; take `m ≥ max` of the two constants of `f`.
* `T_m` is closed: let `v_j→v`, `v_j∈T_m`, with functions `f_j`. They are locally bounded in `Ω` because `p` is bounded on compact sets, so by Montel's theorem (`TauCeti.montel`) a subsequence converges locally uniformly to a holomorphic `f`, with the same bound and the right values.
* Baire (`nonempty_interior_of_iUnion_of_closed`): some `T_m` contains a ball `B(v₀,ρ)`; as `T_m⊆T_{m+1}`, we may take `m≥1`.
* If `|ω| ≤ Ae^{Bp}` on `Γ` and `A>0`, `v(γ)=ω(γ)e^{-Bp(γ)}/A` has norm `≤1`. Let `f₁,f₂` be the functions of `v₀+(ρ/2)v` and `v₀`; `f=(2A/ρ)(f₁-f₂)` satisfies `f=ω` on `Γ` and `|f| ≤ (4m/ρ)Ae^{mp}`. If `A=0`, `f=0`.

There is a very similar proof in `../MR2500512/BernsteinAlgebra/TheoremA.lean` (`boundedTraces`, `isClosed_boundedTraces`), which can be adapted with attribution, except the proof that the sets are closed: it needs a continuous majorant, and `p` is not continuous here. Use `TauCeti.montel` with `exists_le_of_isCompact`.

**`lemma4_1_i`**: reformulation. Lean proofs of `lemma4_1_i`, `lemma4_1_ii`, `mono` from the other statements: `/data/lean/papers-lean/MR2724622/scratch/rv2_iface.lean`.

**`IsInterpolating.isWeaklySeparated`.** Apply `exists_const` with `B=0`, `A=1` to `ω=1_{γ}`: `f_γ(γ)=1`, `f_γ=0` in the rest of `Γ`, `|f_γ| ≤ Ce^{B'p}`. By `exists_norm_dslope_le`, `1/|γ-γ'| = |dslope f_γ γ γ'| ≤ C₂e^{B₂(p(γ)+p(γ'))}`. If `|γ-γ'| ≤ ce^{-κp(γ)}`, then
`p(γ') ≤ Dp(γ)+E` and `|γ-γ'| ≥ C₂⁻¹e^{-B₂E}e^{-B₂(1+D)p(γ)}`; otherwise `|γ-γ'| > ce^{-κp(γ)}`. Conclude with `isWeaklySeparated_of_le_norm_sub`.

**`IsWeaklySeparated.exists_summable`.** The discs `D_γ=D(γ,εe^{-Cp(γ)})` are disjoint; we may take `ε≤c`, `C≥κ`, so `D_γ⊆Ω` and `p ≤ Dp(γ)+E` on `D_γ`. With `G(A₁,B₁)`, on `D_γ` `(1+|z|)^{-4} ≥ A₁^{-4}e^{-4B₁(Dp(γ)+E)}`. So for finite `F⊆Γ`
`∑_{γ∈F}πε²e^{-2Cp(γ)}A₁^{-4}e^{-4B₁E}e^{-4B₁Dp(γ)} ≤ ∫_ℂ(1+|z|)^{-4}dm < ∞` (`integrable_one_add_norm`, dimension 2). The exponent is `C'=2C+4B₁D`; `summable_of_sum_le`. (`p` is not measurable, but only the function `(1+|z|)^{-4}` is integrated.)

**`lemma4_1_ii`**: the two previous results. **`mono`**: extend `ω` by `0` to `Γ∖Γ'`; if `f∈A_p`, then `f∈traceSpace Γ=growthSpace Γ`, so `f` has the growth on `Γ'`.

## Implementation notes
* The names are those of the document. `boundedTraces` (the sets `T_m`) is private, with `iUnion_boundedTraces` and `isClosed_boundedTraces`; Baire's theorem is applied to `B₁ = max(B,1)` inside `exists_const`, instead of replacing `B` in the statement.
* In `IsInterpolating.exists_const` one does not pass to `m ≥ 1` with `T_m ⊆ T_{m+1}`: any `m` given by Baire's theorem is kept, and the constants are `C = 4m/ρ + 1` and `B' = m + 1`.
* The interpolation of one value at one point and `0` at the others is the public lemma `IsInterpolating.exists_apply_eq`, used in `IsInterpolating.isWeaklySeparated` and in `lemma4_3`.
