/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Main

/-!
# Examples of weights and of interpolating sequences

The weights `|Im z| + log(1 + |z|)` and `|z|` in the plane, the weight `log(1 / (1 - |z|))` of the
Korenblum algebra in the disc, and two counterexamples: to Lemma 4.3 as it is printed, and to the
theorem in the disc for the recursive reading of the hyperbolic divided differences.

See `blueprint/M11_Examples.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

/-- `p(z) = |Im z| + log(1 + |z|)` is a weight in the plane (Section 1). -/
theorem isWeight_abs_im_add_log : IsWeight fun z ↦ |z.im| + Real.log (1 + ‖z‖) := by
  sorry

/-- `p(z) = |z|` is a weight in the plane; `A_p` is the algebra of the entire functions of
exponential type. -/
theorem isWeight_norm : IsWeight fun z ↦ ‖z‖ := by
  sorry

/-- The weight `φ(z) = log(1 / (1 - |z|))`, with `e^{-φ(z)} = 1 - |z|`, of the Korenblum algebra
`A^{-∞}`. -/
def korenblumWeight (z : ℂ) : ℝ := Real.log (1 / (1 - ‖z‖))

/-- The weight of the Korenblum algebra is a weight in the disc. -/
theorem isDiscWeight_korenblumWeight : IsDiscWeight korenblumWeight := by
  sorry

/-- A sequence of points of `(0, 1)` with `1 - x_{k+1} ≤ (1 - x_k) / 8` is interpolating for the
Korenblum algebra. -/
theorem isInterpolating_korenblum_of_sparse {x : ℕ → ℝ} (h0 : ∀ k, 0 < x k) (h1 : ∀ k, x k < 1)
    (h : ∀ k, 1 - x (k + 1) ≤ (1 - x k) / 8) :
    IsInterpolating (ball 0 1) korenblumWeight (range fun k ↦ (x k : ℂ)) := by
  sorry

/-- **Lemma 4.3 is false as printed**, with a constant `A` that does not depend on `D`. In the
example `p(z) = |z|`, the sequences are `{1/16}` and `{0}`, both are in the disc `D(1/16, 1/8)`, and
`p(0) = 0`. -/
theorem lemma4_3_printed_false :
    ∃ (p : ℂ → ℝ) (L : Fin 2 → Set ℂ) (S : Set ℂ) (r : ℂ → ℝ) (a B₀ c κ D₀ E₀ : ℝ),
      IsWeight p ∧ LocalControl univ p c κ D₀ E₀ ∧ (∀ i, IsInterpolating univ p (L i)) ∧
      IsSeparatedCover p L S r a B₀ c κ ∧
      ¬ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ D : ℝ, 0 < D → ∃ D' : ℝ, 0 < D' ∧ ∀ z ∈ S,
        ∃ G ∈ hormanderAlgebra univ p,
          (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), G x = Real.exp (D * p z)) ∧
          ∀ w, ‖G w‖ ≤ A * Real.exp (B * p z) * Real.exp (D' * p w) := by
  sorry

/-- With the recursive reading of the hyperbolic divided differences (`recHypDiff`) the theorem of
Section 5 fails for `n = 3`: there is a union of three interpolating sequences for the Korenblum
algebra such that the restriction of the function `z` does not have bounded differences of order
two. -/
theorem recHypDiff_counterexample :
    ∃ Λ : Set ℂ, IsDiscreteIn Λ (ball 0 1) ∧
      (∃ L : Fin 3 → Set ℂ, Λ = ⋃ i, L i ∧
        ∀ i, IsInterpolating (ball 0 1) korenblumWeight (L i)) ∧
      (fun z ↦ z) ∈ traceSpace (ball 0 1) korenblumWeight Λ ∧
      (fun z ↦ z) ∉ diffSpace recHypDiff korenblumWeight Λ 2 := by
  sorry

end HormanderTraces
