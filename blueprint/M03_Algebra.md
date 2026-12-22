# M03 Algebra
**`add_mem`**: `A₁e^{B₁p}+A₂e^{B₂p} ≤ (A₁+A₂)e^{max(B₁,B₂)p}`. **`mul_mem`**: multiply. **`polynomial_mem`**: constants and `z` belong to `A_p` (`G(A₁,B₁)`), then `Polynomial.induction_on`.

**`exists_norm_dslope_le`** (the step of the proof of Proposition 2.1). Let `LC(c,κ,D,E)`, `r = c e^{-κp(a)}`. `dslope f a` is holomorphic in `Ω` (`Complex.differentiableOn_dslope`).
* If `|z-a| ≥ r`: `|dslope f a z| ≤ (|f(z)|+|f(a)|)/r ≤ 2A c⁻¹e^{κp(a)}e^{B(p(a)+p(z))}`.
* If `|z-a| < r`: the closed disc `|ξ-a| ≤ r` is in `Ω`; by the maximum principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`) the value is at most the maximum on `|ξ-a|=r`, where `p(ξ) ≤ Dp(a)+E`:
  `≤ (Ae^{B(Dp(a)+E)}+Ae^{Bp(a)})/r ≤ 2A c⁻¹e^{BE}e^{(BD+κ)p(a)}`.

So `C = 2e^{BE}/c`, `B' = BD+κ`.

**`deriv_mem`**: `f'(a) = dslope f a a`, so `|f'(a)| ≤ CAe^{2B'p(a)}`.

**`exists_norm_divDiff_le`** (Proposition 2.1, uniform). Induction on `n`, for all `B`. `n=0` is trivial (`B'=B+1`). For `n+1`: `v = cons (v 0) (tail v)`, `Δ^{n+1}f(v) = Δ^n(dslope f v₀)(tail v)` (`divDiff_cons`).
By the previous lemma `|dslope f v₀ z| ≤ (CAe^{B₁p(v₀)})e^{B₁p(z)}`. The induction hypothesis for the exponent `B₁`, with the bound `CAe^{B₁p(v₀)}`, gives `C₂CAe^{B₁p(v₀)}e^{B₂∑_{i≥1}p(vᵢ)}`; take `B'=max(B₁,B₂)`.
(The paper fixes `z₁,…,z_j` and varies `z_{j+1}`; here all the nodes but the first are varied. The estimate is the same.)

**`proposition2_1`**: `f=ω` on `Λ`, `divDiff_congr` and the previous result.

## Implementation notes
* SIMPLIFICATION: in the near case of `IsHormanderWeight.exists_norm_dslope_le` (`|z-a| < r`), Mathlib's
  Schwarz lemma `Complex.norm_dslope_le_div_of_mapsTo_ball` replaces the maximum principle on the
  circle: `f` maps the open disc into the disc of centre `f(a)` and radius `2Ae^{B(Dp(a)+E)}`. The
  constants are those of the document.
* `IsHormanderWeight.exists_norm_dslope_le` stands before `deriv_mem_hormanderAlgebra`, which uses it.
* The bound `(|f z| + |f a|)/r` of the far region is the private lemma `norm_dslope_le_of_le_dist`.
