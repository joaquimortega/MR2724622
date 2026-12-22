/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Defs

/-!
# Weights

The weights of X. Massaneda, J. Ortega-Cerdà and M. Ounaïes, *Traces of Hörmander algebras on
discrete sequences* (2009), in the plane (Section 1) and in the disc (Section 5) are weights in the
sense of Hörmander. A weight in this sense has a local comparison of its values (`LocalControl`),
which replaces the condition (w2), satisfies `1 + |z| ≤ A e^{B p(z)}` and is bounded on compact
sets. The file also has two facts on discrete subsets of `Ω`.

The local comparison is the regularity condition of `IsHormanderWeight` applied at `z` and then at
`w`. In the disc, (wd1) makes `|w - z| ≤ e^{-φ(z)/K} / 2` imply `ρ(w, z) ≤ 1/2`, and (wd2) applies.

See `blueprint/M01_Weight.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω K : Set ℂ} {p φ : ℂ → ℝ} {c κ D E c' κ' : ℝ}

/-- A smaller factor and a larger exponent give a smaller radius:
`ε e^{-C t} ≤ ε' e^{-C' t}` if `0 ≤ ε ≤ ε'`, `C' ≤ C` and `0 ≤ t`. -/
theorem mul_exp_neg_mul_le {ε ε' C C' t : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') (hC : C' ≤ C)
    (ht : 0 ≤ t) : ε * Real.exp (-C * t) ≤ ε' * Real.exp (-C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC) ht))
    (Real.exp_pos _).le (hε.trans h)

/-- A radius at a point with weight `t` can be compared with a radius at a point with weight
`s ≤ D t + E`: then `a e^{-B E} e^{-B D t} ≤ a e^{-B s}`. -/
theorem mul_exp_neg_mul_le_of_le_mul_add {a B D E s t : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : s ≤ D * t + E) :
    a * Real.exp (-B * E) * Real.exp (-(B * D) * t) ≤ a * Real.exp (-B * s) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha
  linarith [mul_le_mul_of_nonneg_left h hB]

/-- `|z - w| ≤ (1 + |w|) (1 + |z|)`. With the condition (w1) this bounds the distance of two points
in terms of their weights. -/
theorem norm_sub_le_one_add_mul_one_add (z w : ℂ) : ‖z - w‖ ≤ (1 + ‖w‖) * (1 + ‖z‖) :=
  (norm_sub_le z w).trans (by nlinarith [norm_nonneg z, norm_nonneg w])

/-- The sum of a nonnegative function over an injective family in `t` is at most its sum
over `t`. -/
theorem sum_comp_le_sum {ι α : Type*} [Fintype ι] {g : ι → α} (hg : Function.Injective g)
    {t : Finset α} (hgt : ∀ i, g i ∈ t) {f : α → ℝ} (hf : ∀ a ∈ t, 0 ≤ f a) :
    ∑ i, f (g i) ≤ ∑ a ∈ t, f a := by
  refine (Finset.sum_map Finset.univ ⟨g, hg⟩ f).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a ha _ ↦ hf a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
  exact hgt i

/-- Quantitative form of the condition (w2) for a weight on `Ω`: if `z ∈ Ω` and
`|w - z| ≤ c e^{-κ p(z)}`, then `w ∈ Ω`, and `p(z)` and `p(w)` are comparable. -/
structure LocalControl (Ω : Set ℂ) (p : ℂ → ℝ) (c κ D E : ℝ) : Prop where
  /-- The radius is `c e^{-κ p(z)}` with `0 < c ≤ 1` and `0 < κ`. -/
  c_pos : 0 < c
  c_le_one : c ≤ 1
  κ_pos : 0 < κ
  /-- The values are compared by `p ↦ D p + E` with `1 ≤ D` and `0 ≤ E`. -/
  one_le_D : 1 ≤ D
  E_nonneg : 0 ≤ E
  /-- `p` is nonnegative on `Ω`. -/
  nonneg : ∀ z ∈ Ω, 0 ≤ p z
  /-- The disc of centre `z` and radius `c e^{-κ p(z)}` is contained in `Ω`. -/
  mem : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → w ∈ Ω
  /-- On that disc, `p(w)` is bounded by `D p(z) + E`. -/
  le : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → p w ≤ D * p z + E
  /-- On that disc, `p(z)` is bounded by `D p(w) + E`. -/
  ge : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → p z ≤ D * p w + E

/-- The inequality `p(z) ≤ D p(z) + E` for the constants of a local control. -/
theorem LocalControl.le_mul_add_self (h : LocalControl Ω p c κ D E) {z : ℂ}
    (hz : z ∈ Ω) : p z ≤ D * p z + E :=
  h.le z hz z (by rw [sub_self, norm_zero]; exact (mul_pos h.c_pos (Real.exp_pos _)).le)

/-- The radius of the comparison can be reduced. -/
theorem LocalControl.mono (h : LocalControl Ω p c κ D E) (hc' : 0 < c') (hc : c' ≤ c)
    (hκ : κ ≤ κ') : LocalControl Ω p c' κ' D E := by
  have hr : ∀ z ∈ Ω, c' * Real.exp (-κ' * p z) ≤ c * Real.exp (-κ * p z) := fun z hz ↦
    mul_exp_neg_mul_le hc'.le hc hκ (h.nonneg z hz)
  exact
    { c_pos := hc'
      c_le_one := hc.trans h.c_le_one
      κ_pos := h.κ_pos.trans_le hκ
      one_le_D := h.one_le_D
      E_nonneg := h.E_nonneg
      nonneg := h.nonneg
      mem := fun z hz w hw ↦ h.mem z hz w (hw.trans (hr z hz))
      le := fun z hz w hw ↦ h.le z hz w (hw.trans (hr z hz))
      ge := fun z hz w hw ↦ h.ge z hz w (hw.trans (hr z hz)) }

/-- A weight has local control for some constants. -/
theorem IsHormanderWeight.exists_localControl (hp : IsHormanderWeight Ω p) :
    ∃ c κ D E : ℝ, LocalControl Ω p c κ D E := by
  obtain ⟨K₁, K₂, K₃, K₄, hreg⟩ := hp.regular
  set k₁ := max K₁ 0 + 1
  set k₂ := max K₂ 0
  set k₃ := max K₃ 1
  set k₄ := max K₄ 0
  have h1 : 1 ≤ k₁ := by have := le_max_right K₁ 0; linarith
  have h2 : 0 ≤ k₂ := le_max_right _ _
  have h3 : 1 ≤ k₃ := le_max_right _ _
  have h4 : 0 ≤ k₄ := le_max_right _ _
  have reg : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ Real.exp (-(k₁ * p z + k₂)) →
      w ∈ Ω ∧ p w ≤ k₃ * p z + k₄ := by
    intro z hz w hw
    have h0 := hp.nonneg z hz
    have hK₁ : K₁ ≤ k₁ := by have := le_max_left K₁ 0; linarith
    have hK₂ : K₂ ≤ k₂ := le_max_left _ _
    have hK₃ : K₃ ≤ k₃ := le_max_left _ _
    have hK₄ : K₄ ≤ k₄ := le_max_left _ _
    obtain ⟨hwΩ, hpw⟩ := hreg z hz w <| hw.trans <| Real.exp_le_exp.2 <| by
      nlinarith [mul_le_mul_of_nonneg_right hK₁ h0]
    exact ⟨hwΩ, hpw.trans (by nlinarith [mul_le_mul_of_nonneg_right hK₃ h0])⟩
  set c := Real.exp (-(k₁ * k₄ + k₂)) with hc
  set κ := k₁ * k₃ with hκ
  have hκ0 : 0 < κ := by positivity
  have hrz : ∀ z ∈ Ω, c * Real.exp (-κ * p z) ≤ Real.exp (-(k₁ * p z + k₂)) := by
    intro z hz
    have h0 := hp.nonneg z hz
    rw [hc, ← Real.exp_add, Real.exp_le_exp, hκ]
    have a : k₁ * p z ≤ k₁ * k₃ * p z :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) h3) h0
    have b : 0 ≤ k₁ * k₄ := by positivity
    linarith
  refine ⟨c, κ, k₃, k₄,
    { c_pos := Real.exp_pos _
      c_le_one := ?_
      κ_pos := hκ0
      one_le_D := h3
      E_nonneg := h4
      nonneg := hp.nonneg
      mem := fun z hz w hw ↦ (reg z hz w (hw.trans (hrz z hz))).1
      le := fun z hz w hw ↦ (reg z hz w (hw.trans (hrz z hz))).2
      ge := fun z hz w hw ↦ ?_ }⟩
  · rw [hc, Real.exp_le_one_iff]
    have b : 0 ≤ k₁ * k₄ := by positivity
    linarith
  · obtain ⟨hwΩ, hpw⟩ := reg z hz w (hw.trans (hrz z hz))
    refine (reg w hwΩ z ?_).2
    rw [norm_sub_rev]
    refine hw.trans ?_
    rw [hc, ← Real.exp_add, Real.exp_le_exp, hκ]
    nlinarith [mul_le_mul_of_nonneg_left hpw (show 0 ≤ k₁ by linarith)]

/-- The weights of the paper in the plane are weights in the sense of Hörmander. -/
theorem IsWeight.isHormanderWeight (hp : IsWeight p) : IsHormanderWeight univ p := by
  obtain ⟨K, hK, h1⟩ := hp.w1
  obtain ⟨D, E, -, -, h2⟩ := hp.w2
  refine ⟨isOpen_univ, fun z _ ↦ hp.nonneg z, ⟨1 / K, fun z _ ↦ ?_⟩,
    ⟨0, 0, D, E, fun z _ w hw ↦ ⟨mem_univ _, h2 w z (by simpa using hw)⟩⟩⟩
  have := h1 z
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  linarith

/-- (wd1) in exponential form. -/
theorem exists_exp_le_one_sub_norm (hφ : IsDiscWeight φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ ball (0 : ℂ) 1, Real.exp (-(φ z / K)) ≤ 1 - ‖z‖ := by
  obtain ⟨K, hK, h⟩ := hφ.wd1
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  have h1 : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have h2 := h z hz
  rw [one_div, Real.log_inv] at h2
  rw [← Real.le_log_iff_exp_le h1, neg_le, le_div_iff₀ hK]
  linarith

/-- `1 - |z| ≤ |1 - a z|` if `|a| ≤ 1`. -/
theorem one_sub_norm_le_norm_one_sub_mul {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    1 - ‖z‖ ≤ ‖1 - a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (a * z)
  rw [norm_one, norm_mul] at h
  linarith [mul_le_of_le_one_left (norm_nonneg z) ha]

/-- The weights of the paper in the disc are weights in the sense of Hörmander. -/
theorem IsDiscWeight.isHormanderWeight (hφ : IsDiscWeight φ) :
    IsHormanderWeight (ball 0 1) φ := by
  obtain ⟨K, hK, h1⟩ := exists_exp_le_one_sub_norm hφ
  obtain ⟨D, E, -, -, h2⟩ := hφ.wd2
  refine ⟨isOpen_ball, hφ.nonneg, ⟨1, fun z hz ↦ ?_⟩,
    ⟨1 / K, Real.log 2, D, E, fun z hz w hw ↦ ?_⟩⟩
  · have hz' : ‖z‖ < 1 := by simpa using hz
    have h0 := hφ.nonneg z hz
    have : Real.log (1 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖z‖ ^ 2 by positivity)
      linarith
    nlinarith [norm_nonneg z]
  · have hz' : ‖z‖ < 1 := by simpa using hz
    have hs : 0 < 1 - ‖z‖ := by linarith
    have h3 : Real.exp (-(1 / K * φ z)) ≤ 1 - ‖z‖ := by
      rw [one_div_mul_eq_div]
      exact h1 z hz
    have h4 : ‖w - z‖ ≤ (1 - ‖z‖) / 2 := by
      refine hw.trans ?_
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]
      linarith
    have h5 : ‖w‖ < 1 := by
      have := norm_le_norm_add_norm_sub' w z
      linarith
    have hwb : w ∈ ball (0 : ℂ) 1 := by simpa using h5
    refine ⟨hwb, h2 w hwb z hz ?_⟩
    have h6 : 1 - ‖z‖ ≤ ‖1 - conj z * w‖ := by
      rw [mul_comm, ← Complex.norm_conj z]
      exact one_sub_norm_le_norm_one_sub_mul h5.le _
    rw [discQuotient, norm_div, div_le_iff₀ (by linarith)]
    linarith

/-- `1 + |z| ≤ A e^{B p(z)}`: the form in which the condition (w1) is used. -/
theorem IsHormanderWeight.exists_one_add_norm_le (hp : IsHormanderWeight Ω p) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧ ∀ z ∈ Ω, 1 + ‖z‖ ≤ A * Real.exp (B * p z) := by
  obtain ⟨M, hM⟩ := hp.growth
  set M' := max M 0
  have h0 : 0 ≤ M' := le_max_right _ _
  refine ⟨2 * Real.exp M', M' + 1, ?_, by linarith, fun z hz ↦ ?_⟩
  · have := Real.one_le_exp h0
    linarith
  have hpz := hp.nonneg z hz
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : 1 + ‖z‖ ^ 2 ≤ Real.exp (M' * (1 + p z)) := by
    rw [← Real.log_le_iff_le_exp hpos]
    exact (hM z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have h2 : 1 + ‖z‖ ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  have h3 : Real.exp (M' * (1 + p z)) ≤ Real.exp M' * Real.exp ((M' + 1) * p z) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  rw [mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left (h1.trans h3) two_pos.le)

/-- A weight is bounded on the compact subsets of `Ω`. -/
theorem IsHormanderWeight.exists_le_of_isCompact (hp : IsHormanderWeight Ω p) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ M : ℝ, ∀ z ∈ K, p z ≤ M := by
  obtain ⟨c, κ, D, E, h⟩ := hp.exists_localControl
  refine hK.induction_on (p := fun s ↦ ∃ M : ℝ, ∀ z ∈ s, p z ≤ M) ⟨0, by simp⟩
    (fun s t hst ⟨M, hM⟩ ↦ ⟨M, fun z hz ↦ hM z (hst hz)⟩) ?_ ?_
  · rintro s t ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, ?_⟩
    rintro z (hz | hz)
    · exact (hM z hz).trans (le_max_left _ _)
    · exact (hN z hz).trans (le_max_right _ _)
  · intro z hz
    have hr : 0 < c * Real.exp (-κ * p z) := mul_pos h.c_pos (Real.exp_pos _)
    refine ⟨ball z (c * Real.exp (-κ * p z)), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr),
      D * p z + E, fun w hw ↦ h.le z (hKΩ hz) w ?_⟩
    rw [mem_ball, dist_eq_norm] at hw
    exact hw.le

/-- A discrete subset of `Ω` has finitely many points in each compact subset of `Ω`. -/
theorem IsDiscreteIn.finite_inter {Λ : Set ℂ} (hΛ : IsDiscreteIn Λ Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : (Λ ∩ K).Finite := by
  by_contra hinf
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK inter_subset_right
  exact hΛ.2 z (hKΩ hz) (hacc.mono (principal_mono.2 inter_subset_left))

/-- A subset of a discrete subset is discrete. -/
theorem IsDiscreteIn.mono {Λ Λ' : Set ℂ} (hΛ : IsDiscreteIn Λ Ω) (h : Λ' ⊆ Λ) :
    IsDiscreteIn Λ' Ω :=
  ⟨h.trans hΛ.1, fun z hz hacc ↦ hΛ.2 z hz (hacc.mono (principal_mono.2 h))⟩

end HormanderTraces
