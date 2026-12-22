# M04 Spaces
**`diffSpace_zero`**: tuples with one element; `∑` over `Fin 1`.

**`remark1_3`**. Let `|Δ^{n+1}ω| ≤ Ae^{B∑p}`.
* `Λ` finite: there are finitely many tuples in `Λ`; take `A'` larger than all `|Δ^nω(v)|`, `B'=1`. (The paper forgets this case: there are not enough points.)
* `Λ` infinite: fix a finite `F⊆Λ` with `2(n+1)` points. Given an injective `v : Fin (n+1) → Λ`, at least `n+1` points of `F` are not nodes of `v`; let `μ₀,…,μₙ` be `n+1` different ones. Let
  `u=(μ₀,…,μₙ,v₀,…,vₙ)`, a sequence of `2n+2` different points, and `W_s=(u_s,…,u_{s+n})`, `0≤s≤n+1`. By definition `Δ^nω(W_{s+1})-Δ^nω(W_s) = Δ^{n+1}ω(u_s,…,u_{s+n+1})(u_{s+n+1}-u_s)`.
  Here `u_s=μ_s∈F`, `u_{s+n+1}=v_s`, so `|u_{s+n+1}-u_s| ≤ (1+|v_s|)(1+|μ_s|) ≤ K A₁e^{B₁p(v_s)}`, and the sum of `p` over the nodes is at most `P+∑p(vᵢ)`, with `P=∑_{μ∈F}p(μ)`. Adding,
  The points `μ` depend on `v`; the maximum below is over all the injective tuples in `F`. In Lean use `u : ℕ → ℂ`, injective on `{0,…,2n+1}`, `W s = fun i : Fin (n+1) ↦ u (s+i)` and `Finset.sum_range_sub`.
  `|Δ^nω(v)| ≤ |Δ^nω(W₀)| + (n+1)A e^{BP}KA₁e^{(B+B₁)∑p(vᵢ)}`, and `|Δ^nω(W₀)|` is bounded by the maximum over the tuples in `F`.

**`diffSpace_antitone`**: `antitone_nat_of_succ_le`.

**`IsWeaklySeparated.exists_le_norm_sub`**: if `|z-w| < εe^{-Cp(z)}`, then `w` is in the disc of `z` and in its own. **`isWeaklySeparated_of_le_norm_sub`**: discs with `ε/2` and `C`. If the discs of `z≠w` meet,
`|z-w| < (ε/2)(e^{-Cp(z)}+e^{-Cp(w)}) ≤ ε max(…)`, against the hypothesis for `(z,w)` or for `(w,z)`.

**`exists_common_le_norm_sub`**: induction on `n` (`ε=C=1` for `n=0`; minimum of the `ε` and maximum of the `C` in the step, `p≥0`).

**`remark2_3`**: `⊆` is `diffSpace_antitone`. `⊇` by induction: if `|Δ^nω| ≤ Ae^{B∑p}` then, with `|v_{n+1}-v₀| ≥ εe^{-Cp(v₀)}`, `|Δ^{n+1}ω(v)| ≤ (2A/ε)e^{(B+C)∑p}`.

## Implementation notes
* The steps of `remark1_3` are private lemmas of `Spaces.lean`: `mem_diffSpace_of_finite` (`Λ`
  finite), `exists_injective_ne` (the points `μ`), `norm_divDiff_sub_le` (the telescopic sum, with
  abstract bounds `R` for the distances `|u_{s+n+1} - u_s|` and `T` for the sum of `p` over `u`).
* General facts used here are public lemmas of `Weight.lean`: `sum_comp_le_sum`,
  `norm_sub_le_one_add_mul_one_add`, `mul_exp_neg_mul_le`.
* The maximum over the tuples in `F` is replaced by the sum over them, and in the finite case `A'` is
  one plus the sum of `|Δⁿω|` over all the tuples in `Λ`.
* `K` is `∑_{μ∈F} (1+|μ|)`, so that `|v_s - μ_s| ≤ K (1+|v_s|)`.
