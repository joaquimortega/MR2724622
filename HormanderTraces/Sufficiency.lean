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

Section 4 of the paper: Lemmas 4.2 and 4.3, and the construction of the interpolating function.

See `blueprint/M09_Sufficiency.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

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
  have hmul : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun x y hx hy ↦
    (one_mul 1).symm.le.trans (mul_le_mul hx hy zero_le_one (zero_le_one.trans hx))
  have hK₀1 : 1 ≤ K₀ :=
    hmul _ _ (hmul _ _ hA₁ hA₁) (Real.one_le_exp (mul_nonneg hB₁.le hc.E_nonneg))
  refine ⟨K₀ ^ m, B₁, one_le_pow₀ hK₀1, hB₁, fun z hz w hw ι s β hs hβ ↦ ?_⟩
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans hc.one_le_D
  set M : ℝ := K₀ * Real.exp (B₁ * (p w + D₀ * p z)) with hM
  have hM1 : 1 ≤ M := hmul _ _ hK₀1 (Real.one_le_exp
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
  set b : Fin n → ℝ := fun i ↦ n * B₁ * D₀ + B' i with hb
  set M : Fin n → ℝ := fun i ↦ 1 + K * (C i * η⁻¹ ^ n) with hM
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
      (η * Real.exp (-(B₀ * D₀) * p α)) ^ n ≤ ‖P α‖ := by
    intro α hα hαz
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
      refine le_trans ?_ (h.le_norm_sub hz' hz hne hαz' ((hN β).1 hβ).2)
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
      _ = ‖P α‖ := (norm_prod _ _).symm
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
    have hfac : ∀ i, ‖1 - P w * f i w‖ ≤ M i * Real.exp (b i * (p z + p w)) := by
      intro i
      have hPw : ‖P w‖ ≤ K * Real.exp (n * B₁ * (p w + D₀ * p z)) :=
        hprod z hzΩ w hw N id hNn fun β hβ ↦
          ⟨(h.near hc hL hz ((hN β).1 hβ).2).2.1, (h.near hc hL hz ((hN β).1 hβ).2).2.2.1⟩
      have h1 : 1 ≤ Real.exp (b i * (p z + p w)) :=
        Real.one_le_exp (mul_nonneg (hb0 i) (add_nonneg hpz hpw))
      have h2 : ‖P w * f i w‖ ≤ K * (C i * η⁻¹ ^ n) * Real.exp (b i * (p z + p w)) := by
        have hCi := (hC i).le
        rw [norm_mul]
        refine (mul_le_mul hPw (hfb i w hw) (norm_nonneg _) (by positivity)).trans ?_
        rw [mul_mul_mul_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have hnB : 0 ≤ (n : ℝ) * B₁ := by positivity
        have h3 : p w ≤ D₀ * p w := le_mul_of_one_le_left hpw hc.one_le_D
        have h4 := mul_le_mul_of_nonneg_left h3 hnB
        have h5 := mul_nonneg (hB' i).le hpz
        simp only [hb]
        nlinarith
      calc ‖1 - P w * f i w‖ ≤ ‖(1 : ℂ)‖ + ‖P w * f i w‖ := norm_sub_le _ _
        _ ≤ Real.exp (b i * (p z + p w))
            + K * (C i * η⁻¹ ^ n) * Real.exp (b i * (p z + p w)) := by
          rw [norm_one]
          exact add_le_add h1 h2
        _ = M i * Real.exp (b i * (p z + p w)) := by
          simp only [hM]
          ring
    calc ‖F w‖ = ∏ i, ‖1 - P w * f i w‖ := norm_prod _ _
      _ ≤ ∏ i, M i * Real.exp (b i * (p z + p w)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hfac i
      _ = (∏ i, M i) * Real.exp ((∑ i, b i) * (p z + p w)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul]
      _ ≤ (∏ i, M i) * Real.exp ((∑ i, b i + 1) * (p z + p w)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Finset.prod_nonneg fun i _ ↦ (hM0 i).le)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (add_nonneg hpz hpw)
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
  sorry

/-- The polynomials `P_λ` that interpolate a sequence of `X^n_p(Λ)`, `Λ = ⋃ i, L i`, at the points
of the disc `D_λ`. -/
theorem exists_local_interpolation {L : Fin (n + 1) → Set ℂ} (hp : IsHormanderWeight Ω p)
    (hc : LocalControl Ω p c κ D₀ E₀) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B₀ c κ) {ω : ℂ → ℂ}
    (hω : ω ∈ diffSpace divDiff p (⋃ i, L i) n) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ S, ∃ P : ℂ → ℂ, Differentiable ℂ P ∧
      (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), P x = ω x) ∧
      ∀ w ∈ Ω, ‖P w‖ ≤ A * Real.exp (B * (p z + p w)) := by
  sorry

/-- **Sufficiency in the Main Theorem**: if `Λ` is the union of `n + 1` interpolating sequences,
then `X^n_p(Λ) ⊆ R_Λ(A_p)`. -/
theorem diffSpace_subset_traceSpace {L : Fin (n + 1) → Set ℂ} (hp : IsHormanderWeight Ω p)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i)) :
    diffSpace divDiff p (⋃ i, L i) n ⊆ traceSpace Ω p (⋃ i, L i) := by
  sorry

end HormanderTraces
