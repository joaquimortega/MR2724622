/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Weight
public import HormanderTraces.DivDiff

/-!
# The algebra `A_p` and Proposition 2.1

`A_p` is an algebra that contains the polynomials and is closed under differentiation, and the
divided differences of its functions are bounded with respect to the weight (Proposition 2.1), with
constants that are uniform on the bounded sets of functions.

See `blueprint/M03_Algebra.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ} {f g : ℂ → ℂ}

/-- The difference quotient away from the base point. -/
private theorem norm_dslope_le_of_le_dist {a z : ℂ} {r M : ℝ} (hr : 0 < r) (hz : r ≤ ‖z - a‖)
    (hM : ‖f z‖ + ‖f a‖ ≤ M) : ‖dslope f a z‖ ≤ M / r := by
  have hne : z ≠ a := by
    rintro rfl
    simp only [sub_self, norm_zero] at hz
    linarith
  rw [dslope_of_ne _ hne, slope_def_field, norm_div]
  exact div_le_div₀ (le_trans (by positivity) hM) ((norm_sub_le _ _).trans hM) hr hz

/-- The estimate of the difference quotient, placed here because differentiation uses it. -/
private theorem exists_norm_dslope_le_aux (hp : IsHormanderWeight Ω p) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ B ≤ B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ a ∈ Ω, ∀ z ∈ Ω,
        ‖dslope f a z‖ ≤ C * A * Real.exp (B' * (p a + p z)) := by
  obtain ⟨c, κ, D, E, h⟩ := hp.exists_localControl
  have hD := h.one_le_D
  have hE := h.E_nonneg
  have hκ := h.κ_pos
  have hc := h.c_pos
  have hBD : B ≤ B * D := le_mul_of_one_le_right hB hD
  refine ⟨2 * Real.exp (B * E) / c, B * D + κ, by positivity, by linarith, ?_⟩
  intro A hA f hf hbound a ha z hz
  have hpa := hp.nonneg a ha
  have hpz := hp.nonneg z hz
  set r := c * Real.exp (-κ * p a) with hr
  have hr0 : 0 < r := mul_pos hc (Real.exp_pos _)
  -- the common form of the final bound
  have key : ∀ x : ℝ, x + κ * p a ≤ B * E + (B * D + κ) * (p a + p z) →
      2 * A * Real.exp x / r ≤
        2 * Real.exp (B * E) / c * A * Real.exp ((B * D + κ) * (p a + p z)) := by
    intro x hx
    have e : 2 * A * Real.exp x / r = 2 * A / c * Real.exp (x + κ * p a) := by
      rw [hr, neg_mul, Real.exp_neg, Real.exp_add]
      field_simp
    have e' : 2 * Real.exp (B * E) / c * A * Real.exp ((B * D + κ) * (p a + p z))
        = 2 * A / c * Real.exp (B * E + (B * D + κ) * (p a + p z)) := by
      rw [Real.exp_add]
      ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (by positivity)
  have hBE : 0 ≤ B * E := mul_nonneg hB hE
  have hκz : 0 ≤ κ * p z := mul_nonneg hκ.le hpz
  have hBDa : B * p a ≤ B * D * p a := mul_le_mul_of_nonneg_right hBD hpa
  have hBDz : B * p z ≤ B * D * p z := mul_le_mul_of_nonneg_right hBD hpz
  have hBDz0 : 0 ≤ B * D * p z := mul_nonneg (hB.trans hBD) hpz
  by_cases hfar : r ≤ ‖z - a‖
  · have hM : ‖f z‖ + ‖f a‖ ≤ 2 * A * Real.exp (B * (p a + p z)) := by
      have h1 : ‖f z‖ ≤ A * Real.exp (B * (p a + p z)) := (hbound z hz).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hB hpa])) hA
      have h2 : ‖f a‖ ≤ A * Real.exp (B * (p a + p z)) := (hbound a ha).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hB hpz])) hA
      linarith
    refine (norm_dslope_le_of_le_dist hr0 hfar hM).trans (key _ ?_)
    linarith
  · have hsub : closedBall a r ⊆ Ω := fun w hw ↦
      h.mem a ha w (by rwa [mem_closedBall, dist_eq_norm] at hw)
    have hd : DifferentiableOn ℂ (dslope f a) Ω :=
      (Complex.differentiableOn_dslope (hp.isOpen.mem_nhds ha)).2 hf
    have hdc : DiffContOnCl ℂ (dslope f a) (ball a r) :=
      (hd.mono hsub).diffContOnCl_ball Subset.rfl
    have hsphere : ∀ w ∈ frontier (ball a r),
        ‖dslope f a w‖ ≤ 2 * A * Real.exp (B * (D * p a + E)) / r := by
      intro w hw
      rw [frontier_ball a hr0.ne', mem_sphere, dist_eq_norm] at hw
      have hwr : ‖w - a‖ ≤ c * Real.exp (-κ * p a) := hw.le
      have h1 : ‖f w‖ ≤ A * Real.exp (B * (D * p a + E)) :=
        (hbound w (h.mem a ha w hwr)).trans <| mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h.le a ha w hwr) hB)) hA
      have h2 : ‖f a‖ ≤ A * Real.exp (B * (D * p a + E)) := (hbound a ha).trans <|
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA
      exact norm_dslope_le_of_le_dist hr0 hw.ge (by linarith)
    have hzcl : z ∈ closure (ball a r) := by
      refine subset_closure ?_
      rw [mem_ball, dist_eq_norm]
      exact not_le.1 hfar
    refine (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hsphere hzcl).trans
      (key _ ?_)
    have : 0 ≤ (B * D + κ) * p z := mul_nonneg (by linarith) hpz
    nlinarith

/-- `A_p` is closed under sums. -/
theorem add_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (hf : f ∈ hormanderAlgebra Ω p)
    (hg : g ∈ hormanderAlgebra Ω p) : (fun z ↦ f z + g z) ∈ hormanderAlgebra Ω p := by
  obtain ⟨hfd, A, B, hA, hB, hfb⟩ := hf
  obtain ⟨hgd, A', B', hA', -, hgb⟩ := hg
  refine ⟨hfd.add hgd, A + A', max B B', by positivity, lt_max_of_lt_left hB, fun z hz ↦ ?_⟩
  have h0 := hp.nonneg z hz
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hfb z hz).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)) hA.le)
  · exact (hgb z hz).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)) hA'.le)

/-- `A_p` is closed under products. -/
theorem mul_mem_hormanderAlgebra (hf : f ∈ hormanderAlgebra Ω p)
    (hg : g ∈ hormanderAlgebra Ω p) : (fun z ↦ f z * g z) ∈ hormanderAlgebra Ω p := by
  obtain ⟨hfd, A, B, hA, hB, hfb⟩ := hf
  obtain ⟨hgd, A', B', hA', hB', hgb⟩ := hg
  refine ⟨hfd.mul hgd, A * A', B + B', by positivity, by positivity, fun z hz ↦ ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (hfb z hz) (hgb z hz) (norm_nonneg _) (by positivity)

/-- `A_p` contains the polynomials (consequence of (w1), Section 1). -/
theorem polynomial_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (P : Polynomial ℂ) :
    (fun z ↦ P.eval z) ∈ hormanderAlgebra Ω p := by
  have hC : ∀ a : ℂ, (fun _ ↦ a) ∈ hormanderAlgebra Ω p := by
    intro a
    refine ⟨differentiableOn_const _, ‖a‖ + 1, 1, by positivity, one_pos, fun z hz ↦ ?_⟩
    have h1 : 1 ≤ Real.exp (1 * p z) := Real.one_le_exp (by linarith [hp.nonneg z hz])
    nlinarith [norm_nonneg a]
  have hX : (fun z : ℂ ↦ z) ∈ hormanderAlgebra Ω p := by
    obtain ⟨A, B, hA, hB, h⟩ := hp.exists_one_add_norm_le
    exact ⟨differentiableOn_id, A, B, one_pos.trans_le hA, hB,
      fun z hz ↦ (le_add_of_nonneg_left zero_le_one).trans (h z hz)⟩
  induction P using Polynomial.induction_on with
  | C a => simpa only [Polynomial.eval_C] using hC a
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using add_mem_hormanderAlgebra hp hP hQ
  | monomial n a ih =>
    have := mul_mem_hormanderAlgebra ih hX
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_succ, mul_assoc] using this

/-- `A_p` is closed under differentiation (consequence of (w2), Section 1). -/
theorem deriv_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (hf : f ∈ hormanderAlgebra Ω p) :
    deriv f ∈ hormanderAlgebra Ω p := by
  obtain ⟨hfd, A, B, hA, hB, hfb⟩ := hf
  obtain ⟨C, B', hC, hBB', h⟩ := exists_norm_dslope_le_aux hp hB.le
  refine ⟨hfd.deriv hp.isOpen, C * A, 2 * B', by positivity, by linarith, fun z hz ↦ ?_⟩
  have := h A hA.le f hfd hfb z hz z hz
  rwa [dslope_same, ← two_mul, ← mul_assoc B', mul_comm B' 2] at this

/-- One step of the proof of Proposition 2.1: the estimate of a difference quotient, by the maximum
principle. The constants depend only on the weight and on `B`. -/
theorem IsHormanderWeight.exists_norm_dslope_le (hp : IsHormanderWeight Ω p) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ B ≤ B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ a ∈ Ω, ∀ z ∈ Ω,
        ‖dslope f a z‖ ≤ C * A * Real.exp (B' * (p a + p z)) := by
  exact exists_norm_dslope_le_aux hp hB

/-- Proposition 2.1 with uniform constants: they depend only on the weight, on `n` and on `B`. -/
theorem IsHormanderWeight.exists_norm_divDiff_le (hp : IsHormanderWeight Ω p) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ v : Fin (n + 1) → ℂ, Function.Injective v →
        (∀ i, v i ∈ Ω) → ‖divDiff f n v‖ ≤ C * A * Real.exp (B' * ∑ i, p (v i)) := by
  induction n generalizing B with
  | zero =>
    refine ⟨1, B + 1, one_pos, by linarith, fun A hA f _ hb v _ hv ↦ ?_⟩
    have h0 := hp.nonneg _ (hv 0)
    rw [divDiff, one_mul, Fin.sum_univ_one (fun i ↦ p (v i))]
    exact (hb _ (hv 0)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hA)
  | succ n ih =>
    obtain ⟨C, B₁, hC, hBB₁, h₁⟩ := hp.exists_norm_dslope_le hB
    obtain ⟨C₂, B₂, hC₂, hB₂, h₂⟩ := ih (hB.trans hBB₁)
    refine ⟨C₂ * C, max B₁ B₂, mul_pos hC₂ hC, lt_max_of_lt_right hB₂,
      fun A hA f hf hb v hv hvΩ ↦ ?_⟩
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have ha : a ∈ Ω := by simpa using hvΩ 0
    have hw : ∀ i, w i ∈ Ω := fun i ↦ by simpa using hvΩ i.succ
    have hpa := hp.nonneg a ha
    rw [divDiff_cons hv]
    have hd : DifferentiableOn ℂ (dslope f a) Ω :=
      (Complex.differentiableOn_dslope (hp.isOpen.mem_nhds ha)).2 hf
    have hdb : ∀ z ∈ Ω, ‖dslope f a z‖ ≤ C * A * Real.exp (B₁ * p a) * Real.exp (B₁ * p z) := by
      intro z hz
      rw [mul_assoc (C * A), ← Real.exp_add, ← mul_add]
      exact h₁ A hA f hf hb a ha z hz
    refine (h₂ _ (by positivity) _ hd hdb w (Fin.cons_injective_iff.1 hv).2 hw).trans ?_
    have hS : 0 ≤ ∑ i, p (w i) := Finset.sum_nonneg fun i _ ↦ hp.nonneg _ (hw i)
    have e : C₂ * (C * A * Real.exp (B₁ * p a)) * Real.exp (B₂ * ∑ i, p (w i))
        = C₂ * C * A * Real.exp (B₁ * p a + B₂ * ∑ i, p (w i)) := by
      rw [Real.exp_add]
      ring
    have hsum : ∑ i, p ((Fin.cons a w : Fin (n + 2) → ℂ) i) = p a + ∑ i, p (w i) := by
      simp only [Fin.sum_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ]
    rw [e, hsum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hpa)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)

/-- **Proposition 2.1**: `R_Λ(A_p) ⊆ X^n_p(Λ)` for all `n`. -/
theorem proposition2_1 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (n : ℕ) :
    traceSpace Ω p Λ ⊆ diffSpace divDiff p Λ n := by
  rintro ω ⟨f, ⟨hfd, A, B, hA, hB, hfb⟩, hfω⟩
  obtain ⟨C, B', hC, hB', h⟩ := hp.exists_norm_divDiff_le n hB.le
  refine ⟨C * A, B', mul_pos hC hA, hB', fun v hv hvΛ ↦ ?_⟩
  rw [divDiff_congr (ω' := f) fun i ↦ (hfω _ (hvΛ i)).symm]
  exact h A hA.le f hfd hfb v hv fun i ↦ hΛ (hvΛ i)

end HormanderTraces
