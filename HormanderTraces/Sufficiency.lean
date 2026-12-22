/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Covering
public import HormanderTraces.Interpolation

/-!
# Sufficiency in the Main Theorem

Section 4 of the paper: if `Λ` is the union of `n + 1` interpolating sequences, then
`X^n_p(Λ) ⊆ R_Λ(A_p)` (`diffSpace_subset_traceSpace`).

For a covering of `Λ` by separated discs, with centres `z ∈ S`, one constructs functions `F_z` that
are `1` on `Λ` in the disc of `z` and `0` on the rest of `Λ` (`lemma4_2`), functions `G_z` with the
value `e^{D p(z)}` at the points of the disc (`lemma4_3`), and polynomials `P_z` that interpolate
the data there (`exists_local_interpolation`). The interpolating function is
`∑_z F_z G_z P_z e^{-D p(z)}`, with `D` large.

See `blueprint/M09_Sufficiency.md`.

## Implementation notes

* In Lemma 4.3 the exponent is fixed at the start as `B = n B₁ D₀ + 1` (`1 + |z| ≤ A₁ e^{B₁ p(z)}`,
  `D₀` the constant of the local control), instead of the recursion `B_{m+1} = max (B_m, n B₁ D₀)`:
  the induction starts with `H = 0`, so the same `B` serves at every step.
* NOTEBOOK: in Lemma 4.3 of the paper the constants `A`, `B` are said not to depend on `D`. Only
  `B` is independent of `D`, which is what the construction uses.
* Newton's polynomial is bounded by induction from bounds of all the divided differences and of all
  the products at pairwise different points of the disc, rather than of its initial segments.
-/

open Metric Set

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω : Set ℂ} {p : ℂ → ℝ} {n : ℕ} {L : Fin n → Set ℂ} {S : Set ℂ} {r : ℂ → ℝ}
  {a B₀ c κ D₀ E₀ : ℝ}

/-- The bound of a product of at most `m` factors `w - β` with `β` near `z`. -/
private lemma exists_norm_prod_sub_le (hp : IsHormanderWeight Ω p)
    (hc : LocalControl Ω p c κ D₀ E₀) (m : ℕ) :
    ∃ K B₁ : ℝ, 1 ≤ K ∧ 0 < B₁ ∧ ∀ z ∈ Ω, ∀ w ∈ Ω, ∀ {ι : Type} (s : Finset ι) (β : ι → ℂ),
      s.card ≤ m → (∀ i ∈ s, β i ∈ Ω ∧ p (β i) ≤ D₀ * p z + E₀) →
      ‖∏ i ∈ s, (w - β i)‖ ≤ K * Real.exp (m * B₁ * (p w + D₀ * p z)) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hg⟩ := hp.exists_one_add_norm_le
  set K₀ : ℝ := A₁ * A₁ * Real.exp (B₁ * E₀) with hK₀
  have hK₀1 : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA₁ hA₁) (Real.one_le_exp (mul_nonneg hB₁.le hc.E_nonneg))
  refine ⟨K₀ ^ m, B₁, one_le_pow₀ hK₀1, hB₁, fun z hz w hw ι s β hs hβ ↦ ?_⟩
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  set M : ℝ := K₀ * Real.exp (B₁ * (p w + D₀ * p z)) with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK₀1 (Real.one_le_exp
    (mul_nonneg hB₁.le (add_nonneg (hc.nonneg w hw) (mul_nonneg hD₀ (hc.nonneg z hz)))))
  have hfac : ∀ i ∈ s, ‖w - β i‖ ≤ M := by
    intro i hi
    obtain ⟨hβΩ, hpβ⟩ := hβ i hi
    have h1 : ‖w - β i‖ ≤ (1 + ‖w‖) * (1 + ‖β i‖) := by
      nlinarith [norm_sub_le w (β i), mul_nonneg (norm_nonneg w) (norm_nonneg (β i))]
    have h2 : 1 + ‖β i‖ ≤ A₁ * Real.exp (B₁ * (D₀ * p z + E₀)) :=
      (hg _ hβΩ).trans (by gcongr)
    calc ‖w - β i‖ ≤ (1 + ‖w‖) * (1 + ‖β i‖) := h1
      _ ≤ (A₁ * Real.exp (B₁ * p w)) * (A₁ * Real.exp (B₁ * (D₀ * p z + E₀))) :=
        mul_le_mul (hg w hw) h2 (by positivity) (by positivity)
      _ = M := by
        rw [hM, hK₀, mul_mul_mul_comm, ← Real.exp_add, mul_assoc (A₁ * A₁), ← Real.exp_add]
        ring_nf
  calc ‖∏ i ∈ s, (w - β i)‖ = ∏ i ∈ s, ‖w - β i‖ := norm_prod _ _
    _ ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
    _ = M ^ s.card := Finset.prod_const _
    _ ≤ M ^ m := pow_le_pow_right₀ hM1 hs
    _ = K₀ ^ m * Real.exp (m * B₁ * (p w + D₀ * p z)) := by
      rw [hM, mul_pow, ← Real.exp_natCast_mul]
      ring_nf

/-- The points of a disc of the covering are in `Ω`, and their weight is comparable with that of
the centre. -/
private lemma IsSeparatedCover.near (hc : LocalControl Ω p c κ D₀ E₀) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B₀ c κ) {z x : ℂ} (hz : z ∈ S) (hx : x ∈ ball z (r z)) :
    z ∈ Ω ∧ x ∈ Ω ∧ p x ≤ D₀ * p z + E₀ ∧ p z ≤ D₀ * p x + E₀ := by
  have hzΩ : z ∈ Ω := iUnion_subset hL (h.subset hz)
  have hxz : ‖x - z‖ ≤ c * Real.exp (-κ * p z) :=
    (mem_ball_iff_norm.1 hx).le.trans (h.radius_le z hz)
  exact ⟨hzΩ, hc.mem z hzΩ x hxz, hc.le z hzΩ x hxz, hc.ge z hzΩ x hxz⟩

/-- The centre of a disc of the covering belongs to the disc. -/
private lemma IsSeparatedCover.mem_ball_self (h : IsSeparatedCover p L S r a B₀ c κ) {z : ℂ}
    (hz : z ∈ S) : z ∈ ball z (r z) :=
  Metric.mem_ball_self ((mul_pos h.a_pos (Real.exp_pos _)).trans_le (h.le_radius z hz))

/-- A disc of the covering has at most one point of each `L i`. -/
private lemma IsSeparatedCover.exists_finset (h : IsSeparatedCover p L S r a B₀ c κ) {z : ℂ}
    (hz : z ∈ S) (I : Finset (Fin n)) :
    ∃ N : Finset ℂ, N.card ≤ I.card ∧ ∀ x, x ∈ N ↔ (∃ i ∈ I, x ∈ L i) ∧ x ∈ ball z (r z) := by
  have hfin : ∀ i, (L i ∩ ball z (r z)).Finite := fun i ↦ (h.subsingleton i z hz).finite
  refine ⟨I.biUnion fun i ↦ (hfin i).toFinset, ?_, fun x ↦ ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun i _ ↦ ?_).trans (mul_one _).le
    refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
    exact h.subsingleton i z hz ((hfin i).mem_toFinset.1 hx) ((hfin i).mem_toFinset.1 hy)
  · simp only [Finset.mem_biUnion, Finite.mem_toFinset, mem_inter_iff]
    exact ⟨fun ⟨i, hi, hx, hb⟩ ↦ ⟨⟨i, hi, hx⟩, hb⟩, fun ⟨⟨i, hi, hx⟩, hb⟩ ↦ ⟨i, hi, hx, hb⟩⟩

/-- The set of the points of the sequence in a disc of the covering. -/
private lemma IsSeparatedCover.exists_finset_iUnion (h : IsSeparatedCover p L S r a B₀ c κ)
    {z : ℂ} (hz : z ∈ S) :
    ∃ N : Finset ℂ, N.card ≤ n ∧ ∀ x, x ∈ N ↔ x ∈ (⋃ i, L i) ∩ ball z (r z) := by
  obtain ⟨N, hN, hmem⟩ := h.exists_finset hz Finset.univ
  exact ⟨N, hN.trans_eq (by simp), fun x ↦ by simp [hmem]⟩

/-- At a point `α` of the sequence outside the disc of centre `z`, the product of the `α - β`, `β`
in a set `N` of at most `n` points of that disc, is bounded from below. -/
private lemma IsSeparatedCover.le_norm_prod_sub (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (h : IsSeparatedCover p L S r a B₀ c κ) {z α : ℂ} (hz : z ∈ S)
    (hα : α ∈ ⋃ i, L i) (hαz : α ∉ ball z (r z)) {N : Finset ℂ} (hNn : N.card ≤ n)
    (hN : ∀ β ∈ N, β ∈ ball z (r z)) :
    (min 1 (a * Real.exp (-B₀ * E₀)) * Real.exp (-(B₀ * D₀) * p α)) ^ n ≤
      ‖∏ β ∈ N, (α - β)‖ := by
  set η : ℝ := min 1 (a * Real.exp (-B₀ * E₀))
  have hη0 : 0 < η := lt_min one_pos (mul_pos h.a_pos (Real.exp_pos _))
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  obtain ⟨z', hz', hαz'⟩ := mem_iUnion₂.1 (h.cover hα)
  have hne : z' ≠ z := fun e ↦ hαz (e ▸ hαz')
  have hαΩ : α ∈ Ω := iUnion_subset hL hα
  have hq0 : 0 ≤ η * Real.exp (-(B₀ * D₀) * p α) := by positivity
  have hq1 : η * Real.exp (-(B₀ * D₀) * p α) ≤ 1 := by
    refine (mul_le_mul (min_le_left _ _) (Real.exp_le_one_iff.2 ?_) (Real.exp_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    have := mul_nonneg (mul_nonneg h.B_pos.le hD₀) (hc.nonneg α hαΩ)
    linarith
  have hfac : ∀ β ∈ N, η * Real.exp (-(B₀ * D₀) * p α) ≤ ‖α - β‖ := by
    intro β hβ
    refine le_trans ?_ (h.le_norm_sub hz' hz hne hαz' (hN β hβ))
    have hpz' := (h.near hc hL hz' hαz').2.2.2
    calc η * Real.exp (-(B₀ * D₀) * p α)
        ≤ a * Real.exp (-B₀ * E₀) * Real.exp (-(B₀ * D₀) * p α) := by
          gcongr
          exact min_le_right _ _
      _ = a * Real.exp (-B₀ * (D₀ * p α + E₀)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      _ ≤ a * Real.exp (-B₀ * p z') := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.a_pos.le
        nlinarith [mul_le_mul_of_nonneg_left hpz' h.B_pos.le]
  calc (η * Real.exp (-(B₀ * D₀) * p α)) ^ n
      ≤ (η * Real.exp (-(B₀ * D₀) * p α)) ^ N.card := pow_le_pow_of_le_one hq0 hq1 hNn
    _ = ∏ _β ∈ N, η * Real.exp (-(B₀ * D₀) * p α) := (Finset.prod_const _).symm
    _ ≤ ∏ β ∈ N, ‖α - β‖ := Finset.prod_le_prod₀ (fun _ _ ↦ hq0) hfac
    _ = ‖∏ β ∈ N, (α - β)‖ := (norm_prod _ _).symm

/-- The bound of one factor `1 - Π f` of the functions of Lemma 4.2, from the bound of the product
`Π` and that of the interpolating function `f`. Here `x = p z` and `y = p w`. -/
private lemma norm_one_sub_mul_le {P f : ℂ} {K M B₁ B' D₀ x y : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB₁ : 0 ≤ B₁) (hB' : 0 ≤ B') (hD₀ : 1 ≤ D₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hP : ‖P‖ ≤ K * Real.exp (n * B₁ * (y + D₀ * x))) (hf : ‖f‖ ≤ M * Real.exp (B' * y)) :
    ‖1 - P * f‖ ≤ (1 + K * M) * Real.exp ((n * B₁ * D₀ + B') * (x + y)) := by
  have hb : 0 ≤ n * B₁ * D₀ + B' := by positivity
  have h1 : 1 ≤ Real.exp ((n * B₁ * D₀ + B') * (x + y)) :=
    Real.one_le_exp (mul_nonneg hb (add_nonneg hx hy))
  have h2 : ‖P * f‖ ≤ K * M * Real.exp ((n * B₁ * D₀ + B') * (x + y)) := by
    rw [norm_mul]
    refine (mul_le_mul hP hf (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hK hM)
    have hnB : 0 ≤ (n : ℝ) * B₁ := by positivity
    have h4 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy hD₀) hnB
    have h5 := mul_nonneg hB' hx
    nlinarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, add_mul, one_mul]
  exact add_le_add h1 h2

/-- A product of factors with bounds `M i * e^{b i * t}`, `t ≥ 0`, has a bound of the same form.
The exponent is increased by `1` so that it is positive. -/
private lemma norm_prod_le_prod_mul_exp {g : Fin n → ℂ} {M b : Fin n → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ i, 0 ≤ M i) (h : ∀ i, ‖g i‖ ≤ M i * Real.exp (b i * t)) :
    ‖∏ i, g i‖ ≤ (∏ i, M i) * Real.exp ((∑ i, b i + 1) * t) := by
  calc ‖∏ i, g i‖ = ∏ i, ‖g i‖ := norm_prod _ _
    _ ≤ ∏ i, M i * Real.exp (b i * t) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ h i
    _ = (∏ i, M i) * Real.exp ((∑ i, b i) * t) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
    _ ≤ (∏ i, M i) * Real.exp ((∑ i, b i + 1) * t) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ ↦ hM i)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht

/-- A holomorphic function with a bound of the form used here belongs to `A_p`. -/
private lemma mem_hormanderAlgebra_of_le (hc : LocalControl Ω p c κ D₀ E₀) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) {A B : ℝ}
    (h : ∀ w ∈ Ω, ‖f w‖ ≤ A * Real.exp (B * p w)) : f ∈ hormanderAlgebra Ω p := by
  refine ⟨hf, max A 1, max B 1, by positivity, by positivity, fun w hw ↦ (h w hw).trans ?_⟩
  have := hc.nonneg w hw
  gcongr
  · exact le_max_left _ _
  · exact le_max_left _ _

/-- **Lemma 4.2**: functions `F_λ` with the value `1` at the points of the sequence in the disc
`D_λ`, and `0` at the other points of the sequence. -/
theorem lemma4_2 (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i))
    (h : IsSeparatedCover p L S r a B₀ c κ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ S, ∃ F ∈ hormanderAlgebra Ω p,
      (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), F x = 1) ∧ (∀ x ∈ (⋃ i, L i) \ ball z (r z), F x = 0) ∧
      ∀ w ∈ Ω, ‖F w‖ ≤ A * Real.exp (B * (p z + p w)) := by
  obtain ⟨K, B₁, hK, hB₁, hprod⟩ := exists_norm_prod_sub_le hp hc n
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  have hex := fun i ↦ (hint i).exists_const hp (hL i) (n * (B₀ * D₀))
  choose C B' hC hB' hex using hex
  set η : ℝ := min 1 (a * Real.exp (-B₀ * E₀))
  have hη0 : 0 < η := lt_min one_pos (mul_pos h.a_pos (Real.exp_pos _))
  set b : Fin n → ℝ := fun i ↦ n * B₁ * D₀ + B' i
  set M : Fin n → ℝ := fun i ↦ 1 + K * (C i * η⁻¹ ^ n)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hb0 : ∀ i, 0 ≤ b i := fun i ↦ by
    have := (hB' i).le
    positivity
  have hM0 : ∀ i, 0 < M i := fun i ↦ by
    have := hC i
    positivity
  refine ⟨∏ i, M i, ∑ i, b i + 1, Finset.prod_pos fun i _ ↦ hM0 i,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hb0 i) one_pos, fun z hz ↦ ?_⟩
  have hzΩ : z ∈ Ω := iUnion_subset hL (h.subset hz)
  obtain ⟨N, hNn, hN⟩ := h.exists_finset_iUnion hz
  classical
  set P : ℂ → ℂ := fun w ↦ ∏ β ∈ N, (w - β) with hP
  set ω : ℂ → ℂ := fun x ↦ if x ∈ ball z (r z) then 0 else (P x)⁻¹ with hω
  have hlow : ∀ α ∈ ⋃ i, L i, α ∉ ball z (r z) →
      (η * Real.exp (-(B₀ * D₀) * p α)) ^ n ≤ ‖P α‖ := fun α hα hαz ↦
    h.le_norm_prod_sub hc hL hz hα hαz hNn fun β hβ ↦ ((hN β).1 hβ).2
  have hωle : ∀ α ∈ ⋃ i, L i, ‖ω α‖ ≤ η⁻¹ ^ n * Real.exp (n * (B₀ * D₀) * p α) := by
    intro α hα
    by_cases hαz : α ∈ ball z (r z)
    · simp only [hω, ite_eq_left hαz, norm_zero]
      positivity
    · simp only [hω, ite_eq_right hαz, norm_inv]
      refine (inv_anti₀ (by positivity) (hlow α hα hαz)).trans_eq ?_
      rw [mul_pow, mul_inv, inv_pow, ← Real.exp_natCast_mul, ← Real.exp_neg]
      ring_nf
  have hf := fun i ↦ hex i (η⁻¹ ^ n) (by positivity) ω
    fun α hα ↦ hωle α (mem_iUnion_of_mem i hα)
  choose f hfd hfb hfv using hf
  have hPd : Differentiable ℂ P := by
    rw [hP]
    fun_prop
  set F : ℂ → ℂ := fun w ↦ ∏ i, (1 - P w * f i w) with hF
  have hFd : DifferentiableOn ℂ F Ω := by
    rw [hF]
    exact DifferentiableOn.fun_finsetProd fun i _ ↦
      (differentiableOn_const 1).sub (hPd.differentiableOn.mul (hfd i))
  have hFb : ∀ w ∈ Ω, ‖F w‖ ≤ (∏ i, M i) * Real.exp ((∑ i, b i + 1) * (p z + p w)) := by
    intro w hw
    have hpz := hc.nonneg z hzΩ
    have hpw := hc.nonneg w hw
    have hPw : ‖P w‖ ≤ K * Real.exp (n * B₁ * (p w + D₀ * p z)) :=
      hprod z hzΩ w hw N id hNn fun β hβ ↦
        ⟨(h.near hc hL hz ((hN β).1 hβ).2).2.1, (h.near hc hL hz ((hN β).1 hβ).2).2.2.1⟩
    have hfac : ∀ i, ‖1 - P w * f i w‖ ≤ M i * Real.exp (b i * (p z + p w)) := fun i ↦
      norm_one_sub_mul_le hK0 (mul_nonneg (hC i).le (by positivity)) hB₁.le (hB' i).le
        hc.one_le_D hpz hpw hPw (hfb i w hw)
    exact norm_prod_le_prod_mul_exp (add_nonneg hpz hpw) (fun i ↦ (hM0 i).le) hfac
  refine ⟨F, mem_hormanderAlgebra_of_le hc hFd (A := (∏ i, M i) *
      Real.exp ((∑ i, b i + 1) * p z)) (B := ∑ i, b i + 1) fun w hw ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, hFb⟩
  · refine (hFb w hw).trans_eq ?_
    rw [mul_add, Real.exp_add, mul_assoc]
  · have hPx : P x = 0 := Finset.prod_eq_zero ((hN x).2 hx) (sub_self x)
    simp [hF, hPx]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    have hPx : P x ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity) (hlow x hx.1 hx.2)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hfv i x hi]
    simp only [hω, ite_eq_right hx.2]
    rw [mul_inv_cancel₀ hPx, sub_self]

/-- Proposition 2.1 for a function that vanishes on a finite set of at most `n` points, with
constants that do not depend on the number of points. -/
private lemma exists_norm_div_prod_le (hp : IsHormanderWeight Ω p) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ N : Finset ℂ, N.card ≤ n → ↑N ⊆ Ω →
        ∀ α ∈ Ω, α ∉ N → (∀ β ∈ N, f β = 0) →
          ‖f α / ∏ β ∈ N, (α - β)‖ ≤ C * A * Real.exp (B' * (p α + ∑ β ∈ N, p β)) := by
  choose C B' hC hB' h using fun q ↦ hp.exists_norm_divDiff_le q hB
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨∑ q ∈ Finset.range (n + 1), C q, ∑ q ∈ Finset.range (n + 1), B' q,
    Finset.sum_pos (fun q _ ↦ hC q) hne, Finset.sum_pos (fun q _ ↦ hB' q) hne,
    fun A hA f hf hfb N hN hNΩ α hα hαN hf0 ↦ ?_⟩
  set e : Fin N.card → ℂ := fun i ↦ (N.equivFin.symm i : ℂ)
  set v : Fin (N.card + 1) → ℂ := Fin.cons α e with hv
  have heN : ∀ i, e i ∈ N := fun i ↦ (N.equivFin.symm i).property
  have hinj : Function.Injective v := by
    rw [hv, Fin.cons_injective_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ hαN (hi ▸ heN i), ?_⟩
    exact Subtype.val_injective.comp N.equivFin.symm.injective
  have hvΩ : ∀ i, v i ∈ Ω := by
    refine Fin.cases ?_ fun i ↦ ?_
    · simpa [hv] using hα
    · simpa [hv] using hNΩ (heN i)
  have hprod : ∀ g : ℂ → ℂ, ∏ i, g (e i) = ∏ β ∈ N, g β := fun g ↦ by
    rw [← Finset.prod_coe_sort N g]
    exact Equiv.prod_comp N.equivFin.symm fun x : N ↦ g x
  have hsum : ∑ i, p (v i) = p α + ∑ β ∈ N, p β := by
    rw [Fin.sum_univ_succ, ← Finset.sum_coe_sort N p]
    simp only [hv, Fin.cons_zero, Fin.cons_succ]
    exact congrArg _ (Equiv.sum_comp N.equivFin.symm fun x : N ↦ p x)
  have hdd : divDiff f N.card v = f α / ∏ β ∈ N, (α - β) := by
    have herase : (Finset.univ.erase (0 : Fin (N.card + 1))) = Finset.univ.image Fin.succ := by
      ext j
      simp
    rw [divDiff_eq_of_eq_zero hinj 0, herase,
      Finset.prod_image (Fin.succ_injective _).injOn]
    · simp only [hv, Fin.cons_zero, Fin.cons_succ]
      rw [hprod fun β ↦ α - β]
    · refine Fin.cases (fun h0 ↦ (h0 rfl).elim) fun i _ ↦ ?_
      simpa [hv] using hf0 _ (heN i)
  have hq : N.card ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.2 hN
  have h0 : 0 ≤ p α + ∑ β ∈ N, p β := by
    rw [← hsum]
    exact Finset.sum_nonneg fun i _ ↦ hp.nonneg _ (hvΩ i)
  rw [← hdd]
  refine (h _ A hA f hf hfb v hinj hvΩ).trans ?_
  rw [hsum]
  have hC' : C N.card ≤ ∑ q ∈ Finset.range (n + 1), C q :=
    Finset.single_le_sum (fun q _ ↦ (hC q).le) hq
  have hB'' : B' N.card ≤ ∑ q ∈ Finset.range (n + 1), B' q :=
    Finset.single_le_sum (fun q _ ↦ (hB' q).le) hq
  have hsumC : 0 ≤ ∑ q ∈ Finset.range (n + 1), C q := Finset.sum_nonneg fun q _ ↦ (hC q).le
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC' hA)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hB'' h0)) (Real.exp_nonneg _)
    (mul_nonneg hsumC hA)

/-- The coefficient of the correction in Lemma 4.3. If `H` has the value `e^{D p(z)}` on a set `N`
of at most `n` points of the disc of centre `z`, and `α ∉ N` is another point of the disc, then
`(e^{D p(z)} - H α) / ∏ β ∈ N, (α - β)` is bounded in terms of `p α` only, with constants that do
not depend on `z` (Proposition 2.1). -/
private lemma exists_norm_correction_le (hp : IsHormanderWeight Ω p)
    (hc : LocalControl Ω p c κ D₀ E₀) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B₀ c κ) (n' : ℕ) {A B D D' : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hD : 0 < D) (hD' : 0 < D') :
    ∃ A' B' : ℝ, 0 < A' ∧ 0 < B' ∧ ∀ z ∈ S, ∀ H : ℂ → ℂ, DifferentiableOn ℂ H Ω →
      (∀ w ∈ Ω, ‖H w‖ ≤ A * Real.exp (B * p z) * Real.exp (D' * p w)) →
      ∀ N : Finset ℂ, N.card ≤ n' → (∀ β ∈ N, β ∈ ball z (r z)) →
      (∀ β ∈ N, H β = Real.exp (D * p z)) → ∀ α ∈ ball z (r z), α ∉ N →
        ‖(Real.exp (D * p z) - H α) / ∏ β ∈ N, (α - β)‖ ≤ A' * Real.exp (B' * p α) := by
  have hD₀ : 0 < D₀ := zero_lt_one.trans_le hc.one_le_D
  have hE₀ := hc.E_nonneg
  obtain ⟨C, B'', hC, hB'', hdd⟩ := exists_norm_div_prod_le hp n' hD'.le
  set κ₁ : ℝ := B + D + B'' * (n' + 1) * D₀ with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  set A' : ℝ := C * (A + 1) * Real.exp (B'' * (n' + 1) * E₀ + κ₁ * E₀) with hA'
  refine ⟨A', κ₁ * D₀, by positivity, by positivity,
    fun z hz H hHd hHb N hNn hNball hHN α hαb hαN ↦ ?_⟩
  have hzΩ : z ∈ Ω := iUnion_subset hL (h.subset hz)
  have hpz := hc.nonneg z hzΩ
  obtain ⟨-, hαΩ, -, hpzα⟩ := h.near hc hL hz hαb
  set g : ℂ → ℂ := fun w ↦ Real.exp (D * p z) - H w with hg
  have hgb : ∀ w ∈ Ω, ‖g w‖ ≤ ((A + 1) * Real.exp ((B + D) * p z)) * Real.exp (D' * p w) := by
    intro w hw
    have hpw := hc.nonneg w hw
    have h1 : Real.exp (D * p z) ≤ Real.exp ((B + D) * p z) * Real.exp (D' * p w) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hB hpz, mul_nonneg hD'.le hpw]
    have h2 : A * Real.exp (B * p z) ≤ A * Real.exp ((B + D) * p z) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
      nlinarith [mul_nonneg hD.le hpz]
    calc ‖g w‖ ≤ ‖(Real.exp (D * p z) : ℂ)‖ + ‖H w‖ := norm_sub_le _ _
      _ ≤ Real.exp ((B + D) * p z) * Real.exp (D' * p w)
          + A * Real.exp ((B + D) * p z) * Real.exp (D' * p w) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact add_le_add h1 ((hHb w hw).trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)))
      _ = _ := by ring
  have hNΩ : ↑N ⊆ Ω := fun β hβ ↦ (h.near hc hL hz (hNball β hβ)).2.1
  have hgN : ∀ β ∈ N, g β = 0 := fun β hβ ↦ by simp [hg, hHN β hβ]
  have h1 := hdd _ (by positivity) g ((differentiableOn_const _).sub hHd) hgb N hNn hNΩ α
    hαΩ hαN hgN
  have hsum : p α + ∑ β ∈ N, p β ≤ (n' + 1) * (D₀ * p z + E₀) := by
    have h2 : ∑ β ∈ N, p β ≤ N.card • (D₀ * p z + E₀) :=
      Finset.sum_le_card_nsmul _ _ _ fun β hβ ↦ (h.near hc hL hz (hNball β hβ)).2.2.1
    rw [nsmul_eq_mul] at h2
    have h3 : (N.card : ℝ) * (D₀ * p z + E₀) ≤ n' * (D₀ * p z + E₀) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hNn) (add_nonneg (mul_nonneg hD₀.le hpz) hE₀)
    linarith [(h.near hc hL hz hαb).2.2.1]
  have hexp : Real.exp ((B + D) * p z) * Real.exp (B'' * (p α + ∑ β ∈ N, p β))
      ≤ Real.exp (B'' * (n' + 1) * E₀ + κ₁ * E₀) * Real.exp (κ₁ * D₀ * p α) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h4 := mul_le_mul_of_nonneg_left hsum hB''.le
    have h5 := mul_le_mul_of_nonneg_left hpzα hκ₁0.le
    have h6 : κ₁ * p z = (B + D) * p z + B'' * (n' + 1) * D₀ * p z := by
      rw [hκ₁]
      ring
    linear_combination h4 + h5 + h6
  refine h1.trans ?_
  calc C * ((A + 1) * Real.exp ((B + D) * p z)) * Real.exp (B'' * (p α + ∑ β ∈ N, p β))
      = C * (A + 1) * (Real.exp ((B + D) * p z)
        * Real.exp (B'' * (p α + ∑ β ∈ N, p β))) := by ring
    _ ≤ C * (A + 1) * (Real.exp (B'' * (n' + 1) * E₀ + κ₁ * E₀)
        * Real.exp (κ₁ * D₀ * p α)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = A' * Real.exp (κ₁ * D₀ * p α) := by
      rw [hA']
      ring

/-- The bound of the corrected function `H + Π h` of Lemma 4.3. Here `x = p z` and `y = p w`; the
exponent `B` of `e^{p z}` is not changed by the correction. -/
private lemma norm_add_mul_le {H P f : ℂ} {A K M B B₁ D' D'' D₀ x y : ℝ} (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB₁ : 0 ≤ B₁) (hD' : 0 ≤ D') (hD'' : 0 ≤ D'')
    (hB : n * B₁ * D₀ ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hH : ‖H‖ ≤ A * Real.exp (B * x) * Real.exp (D' * y))
    (hP : ‖P‖ ≤ K * Real.exp (n * B₁ * (y + D₀ * x))) (hf : ‖f‖ ≤ M * Real.exp (D'' * y)) :
    ‖H + P * f‖ ≤ (A + M * K) * Real.exp (B * x) * Real.exp ((D' + D'' + n * B₁) * y) := by
  set D₂ : ℝ := D' + D'' + n * B₁ with hD₂
  have hnB : 0 ≤ (n : ℝ) * B₁ := by positivity
  have h1 : ‖H‖ ≤ A * (Real.exp (B * x) * Real.exp (D₂ * y)) := by
    refine hH.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right ?_ hy)) (Real.exp_nonneg _)) hA
    linarith
  have h2 : ‖P * f‖ ≤ M * K * (Real.exp (B * x) * Real.exp (D₂ * y)) := by
    rw [norm_mul]
    refine (mul_le_mul hP hf (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm M K, mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hK hM)
    have h3 := mul_le_mul_of_nonneg_right hB hx
    have h4 := mul_nonneg hD' hy
    rw [hD₂]
    linear_combination h3 + h4
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- In an interpolating sequence a value at one point can be interpolated, with constants that do
not depend on the point. -/
private lemma IsInterpolating.exists_apply_eq {Γ : Set ℂ} (h : IsInterpolating Ω p Γ)
    (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (B : ℝ) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ α ∈ Γ, ∀ y : ℂ, ‖y‖ ≤ A * Real.exp (B * p α) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ C * A * Real.exp (B' * p z)) ∧
        f α = y := by
  classical
  obtain ⟨C, B', hC, hB', H⟩ := h.exists_const hp hΓ B
  refine ⟨C, B', hC, hB', fun A hA α hα y hy ↦ ?_⟩
  obtain ⟨f, hfd, hfb, hfv⟩ := H A hA (fun x ↦ if x = α then y else 0) fun x _ ↦ by
    by_cases hx : x = α
    · simpa [hx] using hy
    · simp only [ite_eq_right hx, norm_zero]
      positivity
  exact ⟨f, hfd, hfb, by simpa using hfv α hα⟩

/-- The step of the induction of Lemma 4.3: from functions with the value `e^{D p(z)}` at the points
of the first `m` sequences in the disc of centre `z`, one obtains such functions for the first
`m + 1` sequences, with the same exponent `B` of `e^{p(z)}`. -/
private lemma exists_of_lt_succ (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i))
    (h : IsSeparatedCover p L S r a B₀ c κ) {K B₁ B D : ℝ} (hK : 1 ≤ K) (hB₁ : 0 < B₁)
    (hprod : ∀ z ∈ Ω, ∀ w ∈ Ω, ∀ {ι : Type} (s : Finset ι) (β : ι → ℂ),
      s.card ≤ n → (∀ i ∈ s, β i ∈ Ω ∧ p (β i) ≤ D₀ * p z + E₀) →
      ‖∏ i ∈ s, (w - β i)‖ ≤ K * Real.exp (n * B₁ * (p w + D₀ * p z)))
    (hB : n * B₁ * D₀ ≤ B) (hD : 0 < D) {m : ℕ} (hm : m < n) {A D' : ℝ} (hA : 0 < A)
    (hD' : 0 < D')
    (ih : ∀ z ∈ S, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      (∀ i : Fin n, (i : ℕ) < m → ∀ x ∈ L i, x ∈ ball z (r z) → H x = Real.exp (D * p z)) ∧
      ∀ w ∈ Ω, ‖H w‖ ≤ A * Real.exp (B * p z) * Real.exp (D' * p w)) :
    ∃ A₂ D₂ : ℝ, 0 < A₂ ∧ 0 < D₂ ∧ ∀ z ∈ S, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      (∀ i : Fin n, (i : ℕ) < m + 1 → ∀ x ∈ L i, x ∈ ball z (r z) → H x = Real.exp (D * p z)) ∧
      ∀ w ∈ Ω, ‖H w‖ ≤ A₂ * Real.exp (B * p z) * Real.exp (D₂ * p w) := by
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  set im : Fin n := ⟨m, hm⟩
  obtain ⟨A', B', hA', -, hcorr⟩ := exists_norm_correction_le hp hc hL h n hA hB0 hD hD'
  obtain ⟨Ch, Dh, hCh, hDh, hex⟩ := (hint im).exists_apply_eq hp (hL im) B'
  have hnB : 0 ≤ (n : ℝ) * B₁ := by positivity
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hM : 0 ≤ Ch * A' := by positivity
  have hextra : 0 ≤ Ch * A' * K := mul_nonneg hM hK0
  refine ⟨A + Ch * A' * K, D' + Dh + n * B₁, add_pos_of_pos_of_nonneg hA hextra,
    by positivity, fun z hz ↦ ?_⟩
  obtain ⟨H, hHd, hHv, hHb⟩ := ih z hz
  have hzΩ : z ∈ Ω := iUnion_subset hL (h.subset hz)
  have hpz := hc.nonneg z hzΩ
  obtain ⟨N, hNc, hN⟩ := h.exists_finset hz (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m)
  have hNn : N.card ≤ n := hNc.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  have hNball : ∀ β ∈ N, β ∈ ball z (r z) := fun β hβ ↦ ((hN β).1 hβ).2
  have hHN : ∀ x ∈ N, H x = Real.exp (D * p z) := by
    intro x hx
    obtain ⟨⟨i, hi, hxi⟩, hxb⟩ := (hN x).1 hx
    exact hHv i (Finset.mem_filter.1 hi).2 x hxi hxb
  have hsplit : ∀ i : Fin n, (i : ℕ) < m + 1 → ∀ x ∈ L i, x ∈ ball z (r z) →
      x ∈ N ∨ x ∈ L im := by
    intro i hi x hx hxb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · exact .inl ((hN x).2 ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩, hx⟩, hxb⟩)
    · exact .inr ((Fin.ext hi' : i = im) ▸ hx)
  by_cases hα : ∃ α ∈ L im, α ∈ ball z (r z) ∧ α ∉ N
  swap
  · refine ⟨H, hHd, fun i hi x hx hxb ↦ ?_, fun w hw ↦ (hHb w hw).trans ?_⟩
    · rcases hsplit i hi x hx hxb with hxN | hxm
      · exact hHN x hxN
      · exact hHN x (by_contra fun hxN ↦ hα ⟨x, hxm, hxb, hxN⟩)
    · have hpw := hc.nonneg w hw
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hextra)
        (Real.exp_nonneg _)) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hpw))
        (Real.exp_nonneg _) (mul_nonneg (add_nonneg hA.le hextra) (Real.exp_nonneg _))
      linarith
  obtain ⟨α, hαL, hαb, hαN⟩ := hα
  set P : ℂ → ℂ := fun w ↦ ∏ β ∈ N, (w - β) with hP
  have hPα : P α ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ ↦ sub_ne_zero.2 fun e ↦ hαN (e ▸ hβ)
  set y : ℂ := (Real.exp (D * p z) - H α) / P α with hy
  obtain ⟨f, hfd, hfb, hfα⟩ :=
    hex A' hA'.le α hαL y (hcorr z hz H hHd hHb N hNn hNball hHN α hαb hαN)
  have hPd : Differentiable ℂ P := by
    rw [hP]
    fun_prop
  refine ⟨fun w ↦ H w + P w * f w, hHd.add (hPd.differentiableOn.mul hfd),
    fun i hi x hx hxb ↦ ?_, fun w hw ↦ ?_⟩
  · have hN0 : ∀ x ∈ N, H x + P x * f x = Real.exp (D * p z) := fun x hx ↦ by
      have hPx : P x = 0 := Finset.prod_eq_zero hx (sub_self x)
      rw [hPx, zero_mul, add_zero, hHN x hx]
    rcases hsplit i hi x hx hxb with hxN | hxm
    · exact hN0 x hxN
    by_cases hxN : x ∈ N
    · exact hN0 x hxN
    have hxα : x = α := h.subsingleton im z hz ⟨hxm, hxb⟩ ⟨hαL, hαb⟩
    change H x + P x * f x = _
    rw [hxα, hfα, hy, mul_div_cancel₀ _ hPα, add_sub_cancel]
  · exact norm_add_mul_le hA.le hK0 hM hB₁.le hD'.le hDh.le hB hpz (hc.nonneg w hw) (hHb w hw)
      (hprod z hzΩ w hw N id hNn fun β hβ ↦
        ⟨(h.near hc hL hz (hNball β hβ)).2.1, (h.near hc hL hz (hNball β hβ)).2.2.1⟩)
      (hfb w hw)

/-- The induction of Lemma 4.3: functions with the value `e^{D p(z)}` at the points of the first
`m` sequences in the disc of centre `z`. -/
private lemma exists_of_lt (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i))
    (h : IsSeparatedCover p L S r a B₀ c κ) {K B₁ B D : ℝ} (hK : 1 ≤ K) (hB₁ : 0 < B₁)
    (hprod : ∀ z ∈ Ω, ∀ w ∈ Ω, ∀ {ι : Type} (s : Finset ι) (β : ι → ℂ),
      s.card ≤ n → (∀ i ∈ s, β i ∈ Ω ∧ p (β i) ≤ D₀ * p z + E₀) →
      ‖∏ i ∈ s, (w - β i)‖ ≤ K * Real.exp (n * B₁ * (p w + D₀ * p z)))
    (hB : n * B₁ * D₀ ≤ B) (hD : 0 < D) (m : ℕ) (hm : m ≤ n) :
    ∃ A D' : ℝ, 0 < A ∧ 0 < D' ∧ ∀ z ∈ S, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H Ω ∧
      (∀ i : Fin n, (i : ℕ) < m → ∀ x ∈ L i, x ∈ ball z (r z) → H x = Real.exp (D * p z)) ∧
      ∀ w ∈ Ω, ‖H w‖ ≤ A * Real.exp (B * p z) * Real.exp (D' * p w) := by
  induction m with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, fun z _ ↦ ⟨fun _ ↦ 0, differentiableOn_const 0,
      fun i hi ↦ (Nat.not_lt_zero _ hi).elim, fun w _ ↦ ?_⟩⟩
    rw [norm_zero]
    positivity
  | succ m ih =>
    obtain ⟨A, D', hA, hD', ih⟩ := ih (Nat.le_of_succ_le hm)
    exact exists_of_lt_succ hp hc hL hint h hK hB₁ hprod hB hD hm hA hD' ih

/-- The bound of Newton's polynomial in terms of bounds of the divided differences and of the
products at its nodes. -/
private lemma norm_newtonPoly_le {ω : ℂ → ℂ} {N : Set ℂ} {T Q : ℝ} {w : ℂ} {m : ℕ} (hQ : 1 ≤ Q)
    (hT : ∀ j ≤ m, ∀ u : Fin (j + 1) → ℂ, Function.Injective u → (∀ i, u i ∈ N) →
      ‖divDiff ω j u‖ ≤ T)
    (hprod : ∀ j ≤ m + 1, ∀ u : Fin j → ℂ, Function.Injective u → (∀ i, u i ∈ N) →
      ‖∏ i, (w - u i)‖ ≤ Q) (k : ℕ) (hk : k ≤ m) (v : Fin (k + 1) → ℂ)
    (hv : Function.Injective v) (hvN : ∀ i, v i ∈ N) :
    ‖newtonPoly ω k v w‖ ≤ (k + 1) * (T * Q) := by
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT k hk v hv hvN)
  induction k with
  | zero =>
    have h0 : ‖ω (v 0)‖ ≤ T := hT 0 hk v hv hvN
    simpa [newtonPoly] using h0.trans (le_mul_of_one_le_right hT0 hQ)
  | succ k ih =>
    have hv' : Function.Injective fun i : Fin (k + 1) ↦ v i.castSucc :=
      hv.comp (Fin.castSucc_injective _)
    have h1 := ih (Nat.le_of_succ_le hk) _ hv' fun i ↦ hvN _
    have h2 : ‖divDiff ω (k + 1) v * ∏ i : Fin (k + 1), (w - v i.castSucc)‖ ≤ T * Q := by
      rw [norm_mul]
      exact mul_le_mul (hT _ hk v hv hvN)
        (hprod (k + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)) _ hv' fun i ↦ hvN _)
        (norm_nonneg _) hT0
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- **Lemma 4.3** (corrected): functions `G_λ` with the value `e^{D p(λ)}` at the points of the
sequence in the disc `D_λ`, and with `|G_λ(w)| ≤ A e^{B p(λ)} e^{D' p(w)}`, where `B` does not
depend on `D`. -/
theorem lemma4_3 (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i))
    (h : IsSeparatedCover p L S r a B₀ c κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ A D' : ℝ, 0 < A ∧ 0 < D' ∧ ∀ z ∈ S,
      ∃ G ∈ hormanderAlgebra Ω p,
        (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), G x = Real.exp (D * p z)) ∧
        ∀ w ∈ Ω, ‖G w‖ ≤ A * Real.exp (B * p z) * Real.exp (D' * p w) := by
  obtain ⟨K, B₁, hK, hB₁, hprod⟩ := exists_norm_prod_sub_le hp hc n
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  have : 0 ≤ (n : ℝ) * B₁ * D₀ := by positivity
  refine ⟨n * B₁ * D₀ + 1, by positivity, fun D hD ↦ ?_⟩
  obtain ⟨A, D', hA, hD', hH⟩ := exists_of_lt hp hc hL hint h hK hB₁ hprod
    (B := n * B₁ * D₀ + 1) (le_add_of_nonneg_right zero_le_one) hD n le_rfl
  refine ⟨A, D', hA, hD', fun z hz ↦ ?_⟩
  obtain ⟨H, hHd, hHv, hHb⟩ := hH z hz
  refine ⟨H, mem_hormanderAlgebra_of_le hc hHd (A := A * Real.exp ((n * B₁ * D₀ + 1) * p z))
    (B := D') hHb, fun x hx ↦ ?_, hHb⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
  exact hHv i i.isLt x hi hx.2

/-- The divided differences of order at most `n` of a sequence of `X^n_p(Λ)` at the points of a
disc of the covering are bounded in terms of the weight at the centre. -/
private lemma exists_norm_divDiff_le_of_mem_ball {L : Fin (n + 1) → Set ℂ}
    (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B₀ c κ) {ω : ℂ → ℂ}
    (hω : ω ∈ diffSpace divDiff p (⋃ i, L i) n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ S, ∀ j ≤ n, ∀ u : Fin (j + 1) → ℂ, Function.Injective u →
      (∀ i, u i ∈ (⋃ i, L i) ∩ ball z (r z)) →
      ‖divDiff ω j u‖ ≤ A * Real.exp (B * ((n + 1) * (D₀ * p z + E₀))) := by
  have hΛ : (⋃ i, L i) ⊆ Ω := iUnion_subset hL
  have hmem : ∀ j : Fin (n + 1), ω ∈ diffSpace divDiff p (⋃ i, L i) j := fun j ↦
    diffSpace_antitone hp hΛ (Nat.le_of_lt_succ j.isLt) hω
  choose A B hA hB hbd using hmem
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  have hE₀ := hc.E_nonneg
  have hBs0 : 0 < ∑ j, B j := Finset.sum_pos (fun j _ ↦ hB j) Finset.univ_nonempty
  have hAs0 : 0 < ∑ j, A j := Finset.sum_pos (fun j _ ↦ hA j) Finset.univ_nonempty
  refine ⟨∑ j, A j, ∑ j, B j, hAs0, hBs0, fun z hz j hj u hu huN ↦ ?_⟩
  set jf : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  refine (hbd jf u hu fun i ↦ (huN i).1).trans ?_
  have hpz := hc.nonneg z (hΛ (h.subset hz))
  have hAj : A jf ≤ ∑ j, A j :=
    Finset.single_le_sum (fun i _ ↦ (hA i).le) (Finset.mem_univ jf)
  have hBj : B jf ≤ ∑ j, B j :=
    Finset.single_le_sum (fun i _ ↦ (hB i).le) (Finset.mem_univ jf)
  have hsum0 : 0 ≤ ∑ i, p (u i) :=
    Finset.sum_nonneg fun i _ ↦ hc.nonneg _ (hΛ (huN i).1)
  have hsum : ∑ i, p (u i) ≤ (n + 1) * (D₀ * p z + E₀) := by
    have h1 : ∑ i, p (u i) ≤ ∑ _i : Fin (j + 1), (D₀ * p z + E₀) :=
      Finset.sum_le_sum fun i _ ↦ (h.near hc hL hz (huN i).2).2.2.1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hD₀ hpz) hE₀))
    exact_mod_cast Nat.succ_le_succ hj
  exact mul_le_mul hAj (Real.exp_le_exp.2 (mul_le_mul hBj hsum hsum0 hBs0.le))
    (Real.exp_nonneg _) hAs0.le

/-- The polynomials `P_λ` that interpolate a sequence of `X^n_p(Λ)`, `Λ = ⋃ i, L i`, at the points
of the disc `D_λ`. -/
theorem exists_local_interpolation {L : Fin (n + 1) → Set ℂ} (hp : IsHormanderWeight Ω p)
    (hc : LocalControl Ω p c κ D₀ E₀) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B₀ c κ) {ω : ℂ → ℂ}
    (hω : ω ∈ diffSpace divDiff p (⋃ i, L i) n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ S, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), P x = ω x) ∧
      ∀ w ∈ Ω, ‖P w‖ ≤ A * Real.exp (B * (p z + p w)) := by
  have hΛ : (⋃ i, L i) ⊆ Ω := iUnion_subset hL
  obtain ⟨As, Bs, hAs0, hBs0, hdd⟩ := exists_norm_divDiff_le_of_mem_ball hp hc hL h hω
  obtain ⟨K, B₁, hK, hB₁, hprod⟩ := exists_norm_prod_sub_le hp hc (n + 1)
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  set BP : ℝ := (n + 1) * D₀ * (Bs + B₁) with hBP
  set AP : ℝ := (n + 1) * As * K * Real.exp (Bs * (n + 1) * E₀) with hAP
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hAP0 : 0 < AP :=
    mul_pos (mul_pos (mul_pos (Nat.cast_add_one_pos n) hAs0) hK0) (Real.exp_pos _)
  have hBP0 : 0 < BP :=
    mul_pos (mul_pos (Nat.cast_add_one_pos n) (zero_lt_one.trans_le hc.one_le_D))
      (add_pos hBs0 hB₁)
  refine ⟨AP, BP, hAP0, hBP0, fun z hz ↦ ?_⟩
  have hzΩ : z ∈ Ω := hΛ (h.subset hz)
  have hpz := hc.nonneg z hzΩ
  obtain ⟨N, hNn, hN⟩ := h.exists_finset_iUnion hz
  have hzN : z ∈ N := (hN z).2 ⟨h.subset hz, h.mem_ball_self hz⟩
  obtain ⟨k, hk⟩ : ∃ k, N.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨z, hzN⟩)
  have hkn : k ≤ n := by omega
  set e : Fin (k + 1) ≃ N := (N.equivFin.trans (finCongr hk)).symm
  set v : Fin (k + 1) → ℂ := fun i ↦ (e i).val
  have hvinj : Function.Injective v := Subtype.val_injective.comp e.injective
  have hvN : ∀ i, v i ∈ (N : Set ℂ) := fun i ↦ (e i).property
  refine ⟨newtonPoly ω k v, differentiable_newtonPoly ω k v, fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, (hN x).2 hx⟩
    have hvi : v i = x := congrArg Subtype.val hi
    rw [← hvi]
    exact newtonPoly_apply hvinj i
  have hpw := hc.nonneg w hw
  set T : ℝ := As * Real.exp (Bs * ((n + 1) * (D₀ * p z + E₀))) with hT
  set Q : ℝ := K * Real.exp ((n + 1 : ℕ) * B₁ * (p w + D₀ * p z)) with hQ
  have hQ1 : 1 ≤ Q := by
    refine hK.trans (le_mul_of_one_le_right hK0.le (Real.one_le_exp ?_))
    have := mul_nonneg hD₀ hpz
    positivity
  have hnear : ∀ x ∈ (N : Set ℂ), x ∈ Ω ∧ p x ≤ D₀ * p z + E₀ := fun x hx ↦
    ⟨(h.near hc hL hz ((hN x).1 hx).2).2.1, (h.near hc hL hz ((hN x).1 hx).2).2.2.1⟩
  have hTb : ∀ j ≤ n, ∀ u : Fin (j + 1) → ℂ, Function.Injective u → (∀ i, u i ∈ (N : Set ℂ)) →
      ‖divDiff ω j u‖ ≤ T := fun j hj u hu huN ↦
    hdd z hz j hj u hu fun i ↦ (hN _).1 (huN i)
  have hPb : ∀ j ≤ n + 1, ∀ u : Fin j → ℂ, Function.Injective u → (∀ i, u i ∈ (N : Set ℂ)) →
      ‖∏ i, (w - u i)‖ ≤ Q := fun j hj u _ huN ↦
    hprod z hzΩ w hw Finset.univ u (by simpa using hj) fun i _ ↦ hnear _ (huN i)
  refine (norm_newtonPoly_le hQ1 hTb hPb k hkn v hvinj hvN).trans ?_
  have hTQ : 0 ≤ T * Q := mul_nonneg (mul_nonneg hAs0.le (Real.exp_nonneg _))
    (zero_le_one.trans hQ1)
  refine (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.2 hkn) 1) hTQ).trans ?_
  have hexp : Real.exp (Bs * ((n + 1) * (D₀ * p z + E₀)))
        * Real.exp ((n + 1 : ℕ) * B₁ * (p w + D₀ * p z))
      ≤ Real.exp (Bs * (n + 1) * E₀) * Real.exp (BP * (p z + p w)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hBP]
    have h1 : p w ≤ D₀ * p w := le_mul_of_one_le_left hpw hc.one_le_D
    have h2 : 0 ≤ (n + 1 : ℝ) * B₁ := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h4 : 0 ≤ (n + 1 : ℝ) * D₀ * Bs * p w := by positivity
    push_cast
    linear_combination h3 + h4
  calc (n + 1 : ℝ) * (T * Q)
      = (n + 1) * As * K * (Real.exp (Bs * ((n + 1) * (D₀ * p z + E₀)))
        * Real.exp ((n + 1 : ℕ) * B₁ * (p w + D₀ * p z))) := by
        rw [hT, hQ]
        ring
    _ ≤ (n + 1) * As * K * (Real.exp (Bs * (n + 1) * E₀) * Real.exp (BP * (p z + p w))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = AP * Real.exp (BP * (p z + p w)) := by
      rw [hAP]
      ring

/-- The centres of the discs of the covering form a weakly separated sequence. -/
private lemma IsSeparatedCover.isWeaklySeparated (h : IsSeparatedCover p L S r a B₀ c κ) :
    IsWeaklySeparated p S := by
  refine isWeaklySeparated_of_le_norm_sub h.a_pos h.B_pos fun z hz w hw hzw ↦ ?_
  have h1 := h.separated z hz w hw hzw
  have h2 := pos_of_mem_ball (h.mem_ball_self hz)
  have h3 := pos_of_mem_ball (h.mem_ball_self hw)
  linarith

/-- A series of functions holomorphic in `Ω` with terms bounded by `M e^{E p(w)} e^{-C p(z)}`,
where `∑ e^{-C p(z)} < ∞`, has its sum in `A_p`. -/
private lemma tsum_mem_hormanderAlgebra (hc : LocalControl Ω p c κ D₀ E₀) {t : S → ℂ → ℂ}
    (htd : ∀ z, DifferentiableOn ℂ (t z) Ω) {M E C : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hsum : Summable fun z : S ↦ Real.exp (-C * p z))
    (htb : ∀ z : S, ∀ w ∈ Ω, ‖t z w‖ ≤ M * Real.exp (E * p w) * Real.exp (-C * p z)) :
    (fun w ↦ ∑' z, t z w) ∈ hormanderAlgebra Ω p := by
  have hb : ∀ w ∈ Ω, ‖∑' z, t z w‖ ≤
      (M * ∑' z : S, Real.exp (-C * p z) + 1) * Real.exp (E * p w) := by
    intro w hw
    have h1 : ‖∑' z, t z w‖ ≤ M * Real.exp (E * p w) * ∑' z : S, Real.exp (-C * p z) :=
      tsum_of_norm_bounded (hsum.hasSum.mul_left _) fun z ↦ htb z w hw
    refine h1.trans ?_
    linear_combination Real.exp_nonneg (E * p w)
  refine mem_hormanderAlgebra_of_le hc (fun w₀ hw₀ ↦ ?_) hb
  set ρ : ℝ := c * Real.exp (-κ * p w₀)
  have hρ0 : 0 < ρ := mul_pos hc.c_pos (Real.exp_pos _)
  have hnear : ∀ w ∈ ball w₀ ρ, w ∈ Ω ∧ p w ≤ D₀ * p w₀ + E₀ := fun w hw ↦
    have hw' : ‖w - w₀‖ ≤ ρ := (mem_ball_iff_norm.1 hw).le
    ⟨hc.mem w₀ hw₀ w hw', hc.le w₀ hw₀ w hw'⟩
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' z, t z w) (ball w₀ ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun z : S ↦ M * Real.exp (E * (D₀ * p w₀ + E₀)) * Real.exp (-C * p z))
      (hsum.mul_left _) (fun z ↦ (htd z).mono fun w hw ↦ (hnear w hw).1) isOpen_ball
      fun z w hw ↦ (htb z w (hnear w hw).1).trans ?_
    gcongr
    exact (hnear w hw).2
  exact (hd.differentiableAt (ball_mem_nhds w₀ hρ0)).differentiableWithinAt

/-- **Sufficiency in the Main Theorem**: if `Λ` is the union of `n + 1` interpolating sequences,
then `X^n_p(Λ) ⊆ R_Λ(A_p)`. -/
theorem diffSpace_subset_traceSpace {L : Fin (n + 1) → Set ℂ} (hp : IsHormanderWeight Ω p)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i)) :
    diffSpace divDiff p (⋃ i, L i) n ⊆ traceSpace Ω p (⋃ i, L i) := by
  intro ω hω
  obtain ⟨c, κ, D₀, E₀, hc⟩ := hp.exists_localControl
  have hs := fun i ↦ (hint i).isWeaklySeparated hp (hL i)
  obtain ⟨S, r, a, B₀, h⟩ := exists_isSeparatedCover hp hL hs (κ := κ) hc.c_pos
  have hΛ : (⋃ i, L i) ⊆ Ω := iUnion_subset hL
  have hSΩ : S ⊆ Ω := h.subset.trans hΛ
  obtain ⟨C, hC, hsum⟩ := h.isWeaklySeparated.exists_summable hp hSΩ
  obtain ⟨AF, BF, hAF, hBF, hF⟩ := lemma4_2 hp hc hL hint h
  obtain ⟨BG, hBG, hG⟩ := lemma4_3 hp hc hL hint h
  obtain ⟨AP, BP, hAP, hBP, hP⟩ := exists_local_interpolation hp hc hL h hω
  set D : ℝ := BF + BG + BP + C with hD
  obtain ⟨AG, D', hAG, hD', hG⟩ := hG D (by positivity)
  choose F hFA hF1 hF0 hFb using fun z : S ↦ hF z z.property
  choose G hGA hGv hGb using fun z : S ↦ hG z z.property
  choose P hPd hPv hPb using fun z : S ↦ hP z z.property
  set t : S → ℂ → ℂ := fun z w ↦ F z w * G z w * P z w * (Real.exp (-D * p z) : ℂ) with ht
  set M : ℝ := AF * AG * AP with hM
  have : 0 < M := by positivity
  set E : ℝ := BF + D' + BP with hE
  have htb : ∀ (z : S), ∀ w ∈ Ω,
      ‖t z w‖ ≤ M * Real.exp (E * p w) * Real.exp (-C * p z) := by
    intro z w hw
    have h1 : ‖t z w‖ ≤ AF * Real.exp (BF * (p z + p w))
        * (AG * Real.exp (BG * p z) * Real.exp (D' * p w))
        * (AP * Real.exp (BP * (p z + p w))) * Real.exp (-D * p z) := by
      simp only [ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      gcongr
      exacts [hFb z w hw, hGb z w hw, hPb z w hw]
    refine h1.trans_eq ?_
    have hexp : Real.exp (BF * (p z + p w)) * Real.exp (BG * p z) * Real.exp (D' * p w)
          * Real.exp (BP * (p z + p w)) * Real.exp (-D * p z)
        = Real.exp (E * p w) * Real.exp (-C * p z) := by
      simp only [← Real.exp_add]
      rw [hD, hE]
      ring_nf
    rw [hM]
    linear_combination (AF * AG * AP) * hexp
  have htd : ∀ z, DifferentiableOn ℂ (t z) Ω := fun z ↦
    (((hFA z).1.mul (hGA z).1).mul (hPd z).differentiableOn).mul_const _
  refine ⟨fun w ↦ ∑' z, t z w,
    tsum_mem_hormanderAlgebra hc htd this.le (by positivity) hsum htb, fun α hα ↦ ?_⟩
  obtain ⟨z, hz, hαz⟩ := mem_iUnion₂.1 (h.cover hα)
  have hother : ∀ z' : S, z' ≠ ⟨z, hz⟩ → t z' α = 0 := by
    intro z' hne
    have hαz' : α ∉ ball (z' : ℂ) (r z') := by
      intro hαz'
      have h1 := h.le_norm_sub z'.property hz (fun e ↦ hne (Subtype.ext e)) hαz' hαz
      rw [sub_self, norm_zero] at h1
      exact h1.not_gt (mul_pos h.a_pos (Real.exp_pos _))
    simp [ht, hF0 z' α ⟨hα, hαz'⟩]
  change ∑' z, t z α = ω α
  rw [tsum_eq_single _ hother]
  simp only [ht]
  rw [hF1 ⟨z, hz⟩ α ⟨hα, hαz⟩, hGv ⟨z, hz⟩ α ⟨hα, hαz⟩, hPv ⟨z, hz⟩ α ⟨hα, hαz⟩, one_mul,
    mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

end HormanderTraces
