/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Hörmander algebras, their traces and divided differences

Definitions of X. Massaneda, J. Ortega-Cerdà and M. Ounaïes, *Traces of Hörmander algebras on
discrete sequences*, Analysis and Mathematical Physics, Trends in Mathematics (2009), 397–408.

The paper works in the plane (Sections 1–4) and in the unit disc (Section 5). Both cases are
treated together here, for a weight on an open set `Ω ⊆ ℂ` in the sense of Hörmander
(`IsHormanderWeight`); `IsWeight` and `IsDiscWeight` are the definitions of the paper.

A sequence of values `{ω(λ)}_{λ ∈ Λ}` is represented by a function `ω : ℂ → ℂ`, whose values outside
`Λ` play no role. The spaces of sequences are sets of such functions, and their membership depends
only on the values on `Λ`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

/-! ### Weights -/

/-- A weight in the plane: `p : ℂ → [0, ∞)` with the conditions (w1) and (w2) of Section 1. -/
structure IsWeight (p : ℂ → ℝ) : Prop where
  /-- `p` takes values in `[0, ∞)`. -/
  nonneg : ∀ z, 0 ≤ p z
  /-- (w1): `p(z) ≥ K ln(1 + |z|²)`. -/
  w1 : ∃ K : ℝ, 0 < K ∧ ∀ z, K * Real.log (1 + ‖z‖ ^ 2) ≤ p z
  /-- (w2): `p(z) ≤ D₀ p(w) + E₀` whenever `|z - w| ≤ 1`. -/
  w2 : ∃ D₀ E₀ : ℝ, 0 < D₀ ∧ 0 < E₀ ∧ ∀ z w, ‖z - w‖ ≤ 1 → p z ≤ D₀ * p w + E₀

/-- The quotient `(z - a) / (1 - ā z)`. Its modulus is the pseudo-hyperbolic distance `ρ(z, a)`. -/
def discQuotient (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- A weight in the unit disc: `φ : 𝔻 → [0, ∞)` with the conditions (wd1) and (wd2) of
Section 5. The values of `φ` outside the disc play no role. -/
structure IsDiscWeight (φ : ℂ → ℝ) : Prop where
  /-- `φ` takes values in `[0, ∞)`. -/
  nonneg : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ φ z
  /-- (wd1): `φ(z) ≥ K ln(1 / (1 - |z|))`. -/
  wd1 : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ ball (0 : ℂ) 1, K * Real.log (1 / (1 - ‖z‖)) ≤ φ z
  /-- (wd2): `φ(z) ≤ D₀ φ(ζ) + E₀` whenever `ρ(z, ζ) ≤ 1/2`. -/
  wd2 : ∃ D₀ E₀ : ℝ, 0 < D₀ ∧ 0 < E₀ ∧ ∀ z ∈ ball (0 : ℂ) 1, ∀ ζ ∈ ball (0 : ℂ) 1,
    ‖discQuotient ζ z‖ ≤ 1 / 2 → φ z ≤ D₀ * φ ζ + E₀

/-- A weight on an open set `Ω ⊆ ℂ` in the sense of Hörmander: `p ≥ 0`, `log(1 + |z|²) = O(1 + p)`,
and there are constants such that `|w - z| ≤ e^{-(K₁ p(z) + K₂)}`, `z ∈ Ω`, implies `w ∈ Ω` and
`p(w) ≤ K₃ p(z) + K₄`. As in the paper, `p` is not assumed subharmonic. The weights of the paper in
the plane and in the disc are of this kind (`IsWeight.isHormanderWeight`,
`IsDiscWeight.isHormanderWeight`). -/
structure IsHormanderWeight (Ω : Set ℂ) (p : ℂ → ℝ) : Prop where
  isOpen : IsOpen Ω
  nonneg : ∀ z ∈ Ω, 0 ≤ p z
  growth : ∃ M : ℝ, ∀ z ∈ Ω, Real.log (1 + ‖z‖ ^ 2) ≤ M * (1 + p z)
  regular : ∃ K₁ K₂ K₃ K₄ : ℝ, ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ Real.exp (-(K₁ * p z + K₂)) →
    w ∈ Ω ∧ p w ≤ K₃ * p z + K₄

/-! ### The algebra and its traces -/

/-- The algebra `A_p` of the holomorphic functions `f` in `Ω` with `|f(z)| ≤ A e^{B p(z)}` for some
`A, B > 0`. For `Ω = ℂ` they are the entire functions with this growth. -/
def hormanderAlgebra (Ω : Set ℂ) (p : ℂ → ℝ) : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f Ω ∧
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ Ω, ‖f z‖ ≤ A * Real.exp (B * p z)}

/-- `Λ` is a discrete subset of `Ω`: it has no accumulation points in `Ω`. -/
def IsDiscreteIn (Λ Ω : Set ℂ) : Prop := Λ ⊆ Ω ∧ ∀ z ∈ Ω, ¬ AccPt z (𝓟 Λ)

/-- The space `A_p(Λ)` of the sequences with `|ω(λ)| ≤ A e^{B p(λ)}`, `λ ∈ Λ`, for some
`A, B > 0`. -/
def growthSpace (p : ℂ → ℝ) (Λ : Set ℂ) : Set (ℂ → ℂ) :=
  {ω | ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z ∈ Λ, ‖ω z‖ ≤ A * Real.exp (B * p z)}

/-- The image `R_Λ(A_p)` of the restriction operator: the sequences `ω` for which there is
`f ∈ A_p` with `f(λ) = ω(λ)`, `λ ∈ Λ`. -/
def traceSpace (Ω : Set ℂ) (p : ℂ → ℝ) (Λ : Set ℂ) : Set (ℂ → ℂ) :=
  {ω | ∃ f ∈ hormanderAlgebra Ω p, ∀ z ∈ Λ, f z = ω z}

/-- `Λ` is an interpolating sequence for `A_p`: every sequence of `A_p(Λ)` is the restriction of a
function of `A_p`, that is, `R_Λ(A_p) = A_p(Λ)`. -/
def IsInterpolating (Ω : Set ℂ) (p : ℂ → ℝ) (Λ : Set ℂ) : Prop :=
  traceSpace Ω p Λ = growthSpace p Λ

/-! ### Divided differences -/

/-- The divided differences `Δ^n ω(λ₁, …, λ_{n+1})` of Definition 1.2. -/
def divDiff (ω : ℂ → ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ
  | 0, v => ω (v 0)
  | n + 1, v => (divDiff ω n (fun i ↦ v i.succ) - divDiff ω n (fun i ↦ v i.castSucc)) /
      (v (Fin.last (n + 1)) - v 0)

/-- The hyperbolic divided differences `δ^n ω(λ₁, …, λ_{n+1})` of Section 5, as they are printed:
the numerator is a difference of *Euclidean* divided differences, and it is divided by
`(λ_{n+1} - λ₁) / (1 - λ̄₁ λ_{n+1})`. -/
def hypDiff (ω : ℂ → ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ
  | 0, v => ω (v 0)
  | n + 1, v => (divDiff ω n (fun i ↦ v i.succ) - divDiff ω n (fun i ↦ v i.castSucc)) /
      discQuotient (v 0) (v (Fin.last (n + 1)))

/-- The recursive reading of the formula of Section 5: the same nodes, with the differences
`δ^{n-1}` instead of `Δ^{n-1}` in the numerator. It is not the definition of the paper, and with it
the theorem fails (`recHypDiff_counterexample`). -/
def recHypDiff (ω : ℂ → ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ
  | 0, v => ω (v 0)
  | n + 1, v => (recHypDiff ω n (fun i ↦ v i.succ) - recHypDiff ω n (fun i ↦ v i.castSucc)) /
      discQuotient (v 0) (v (Fin.last (n + 1)))

/-- The space of the sequences `ω` whose differences of order `n` are bounded with respect to the
weight: for some `A, B > 0` and all `(λ₁, …, λ_{n+1}) ∈ Λ^{n+1}` with `λ_j ≠ λ_k` for `j ≠ k`,
`|δ ω(λ₁, …, λ_{n+1})| ≤ A e^{B [p(λ₁) + ⋯ + p(λ_{n+1})]}`. Here `δ` is one of `divDiff`, `hypDiff`
and `recHypDiff`. The space `X^n_p(Λ)` of Definition 1.2 is `diffSpace divDiff p Λ n`. -/
def diffSpace (δ : (ℂ → ℂ) → (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ) (p : ℂ → ℝ) (Λ : Set ℂ) (n : ℕ) :
    Set (ℂ → ℂ) :=
  {ω | ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ v : Fin (n + 1) → ℂ, Function.Injective v → (∀ i, v i ∈ Λ) →
    ‖δ ω n v‖ ≤ A * Real.exp (B * ∑ i, p (v i))}

/-! ### Weakly separated sequences -/

/-- `Λ` is weakly separated (Definition 2.2): for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`,
`λ ∈ Λ`, are pairwise disjoint. In the disc this is the same as the separation with
pseudo-hyperbolic discs (`isWeaklySeparated_disc_iff`). -/
def IsWeaklySeparated (p : ℂ → ℝ) (Λ : Set ℂ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Λ.PairwiseDisjoint fun z ↦ ball z (ε * Real.exp (-C * p z))

end HormanderTraces
