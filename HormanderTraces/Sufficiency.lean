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

/-- **Lemma 4.2**: functions `F_λ` with the value `1` at the points of the sequence in the disc
`D_λ`, and `0` at the other points of the sequence. -/
theorem lemma4_2 (hp : IsHormanderWeight Ω p) (hc : LocalControl Ω p c κ D₀ E₀)
    (hL : ∀ i, L i ⊆ Ω) (hint : ∀ i, IsInterpolating Ω p (L i))
    (h : IsSeparatedCover p L S r a B₀ c κ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ S, ∃ F ∈ hormanderAlgebra Ω p,
      (∀ x ∈ (⋃ i, L i) ∩ ball z (r z), F x = 1) ∧ (∀ x ∈ (⋃ i, L i) \ ball z (r z), F x = 0) ∧
      ∀ w ∈ Ω, ‖F w‖ ≤ A * Real.exp (B * (p z + p w)) := by
  sorry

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
