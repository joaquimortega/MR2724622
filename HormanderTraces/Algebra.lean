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

/-- `A_p` is closed under sums. -/
theorem add_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (hf : f ∈ hormanderAlgebra Ω p)
    (hg : g ∈ hormanderAlgebra Ω p) : (fun z ↦ f z + g z) ∈ hormanderAlgebra Ω p := by
  sorry

/-- `A_p` is closed under products. -/
theorem mul_mem_hormanderAlgebra (hf : f ∈ hormanderAlgebra Ω p)
    (hg : g ∈ hormanderAlgebra Ω p) : (fun z ↦ f z * g z) ∈ hormanderAlgebra Ω p := by
  sorry

/-- `A_p` contains the polynomials (consequence of (w1), Section 1). -/
theorem polynomial_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (P : Polynomial ℂ) :
    (fun z ↦ P.eval z) ∈ hormanderAlgebra Ω p := by
  sorry

/-- `A_p` is closed under differentiation (consequence of (w2), Section 1). -/
theorem deriv_mem_hormanderAlgebra (hp : IsHormanderWeight Ω p) (hf : f ∈ hormanderAlgebra Ω p) :
    deriv f ∈ hormanderAlgebra Ω p := by
  sorry

/-- One step of the proof of Proposition 2.1: the estimate of a difference quotient, by the maximum
principle. The constants depend only on the weight and on `B`. -/
theorem IsHormanderWeight.exists_norm_dslope_le (hp : IsHormanderWeight Ω p) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ B ≤ B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ a ∈ Ω, ∀ z ∈ Ω,
        ‖dslope f a z‖ ≤ C * A * Real.exp (B' * (p a + p z)) := by
  sorry

/-- Proposition 2.1 with uniform constants: they depend only on the weight, on `n` and on `B`. -/
theorem IsHormanderWeight.exists_norm_divDiff_le (hp : IsHormanderWeight Ω p) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f Ω →
      (∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)) → ∀ v : Fin (n + 1) → ℂ, Function.Injective v →
        (∀ i, v i ∈ Ω) → ‖divDiff f n v‖ ≤ C * A * Real.exp (B' * ∑ i, p (v i)) := by
  sorry

/-- **Proposition 2.1**: `R_Λ(A_p) ⊆ X^n_p(Λ)` for all `n`. -/
theorem proposition2_1 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (n : ℕ) :
    traceSpace Ω p Λ ⊆ diffSpace divDiff p Λ n := by
  sorry

end HormanderTraces
