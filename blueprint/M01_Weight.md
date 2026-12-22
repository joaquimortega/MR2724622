# M01 Weight
**`LocalControl.mono`.** `c' e^{-κ'p(z)} ≤ c e^{-κp(z)}` for `z∈Ω`, since `p(z) ≥ 0`.

**`exists_localControl`.** Let `k₁=max(K₁,0)+1`, `k₂=max(K₂,0)`, `k₃=max(K₃,1)`, `k₄=max(K₄,0)`. The condition `regular` holds with the `kᵢ`, because `p(z)≥0`. Put `D=k₃`, `E=k₄`, `κ=k₁k₃`, `c=e^{-(k₁k₄+k₂)}`.
If `|w-z| ≤ c e^{-κp(z)}`, then `|w-z| ≤ e^{-(k₁p(z)+k₂)}`, so `w∈Ω` and `p(w) ≤ Dp(z)+E`. Hence `k₁p(w)+k₂ ≤ κp(z)+k₁k₄+k₂`, so `|z-w| ≤ e^{-(k₁p(w)+k₂)}`, and `regular` at `w` gives `p(z) ≤ Dp(w)+E`.

**`IsWeight.isHormanderWeight`.** `growth` with `M=1/K`; `regular` with `K₁=K₂=0`, `K₃=D₀`, `K₄=E₀`.

**`IsDiscWeight.isHormanderWeight`.** `growth`: `log(1+|z|²) ≤ log 2 ≤ 1`, `M=1`. `regular`: (wd1) gives `e^{-φ(z)/K} ≤ 1-|z|`. Take `K₁=1/K`, `K₂=log 2`, `K₃=D₀`, `K₄=E₀`: if `|w-z| ≤ ½e^{-φ(z)/K} ≤ (1-|z|)/2`,
then `|w|<1`, and `|1-z̄w| ≥ 1-|z| `, so `ρ(w,z) ≤ 1/2` and (wd2) applies (to the pair `w, z`).

**`exists_one_add_norm_le`.** `(1+t)² ≤ 2(1+t²)`, so `1+|z| ≤ 2 e^{M'(1+p(z))/2}` with `M'=max(M,0)`. Take `A=2e^{M'/2}`, `B=M'/2+1`.

**`exists_le_of_isCompact`.** Each `z∈K` has the neighbourhood `ball z (c e^{-κp(z)})`, where `p ≤ Dp(z)+E`. Use `IsCompact.induction_on` (neighbourhoods in `𝓝[K] z`: `mem_nhdsWithin_of_mem_nhds`) or a finite subcover.

Complete Lean proofs of the two `isHormanderWeight` are in `/data/lean/papers-lean/MR2724622/scratch/rv1_check.lean` (`rv1_plane`, `rv1_disc`).

**`IsDiscreteIn.finite_inter`.** If `Λ∩K` is infinite, it has an accumulation point in `K` (`Set.Infinite.exists_accPt_of_subset_isCompact`), and `AccPt.mono`. **`mono`**: `AccPt.mono`.

## Implementation notes
* SIMPLIFICATION: `exists_one_add_norm_le` uses `1 + t ≤ 2(1 + t²)` instead of the square root, so `A = 2e^{M'}`, `B = M' + 1`.
* `exists_le_of_isCompact` uses `IsCompact.induction_on`.
