/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Necessity
public import HormanderTraces.Sufficiency
public import AnalysisToolkit.Disc.PseudoHyperbolic

/-!
# The Main Theorem

Theorem 1.4 in the plane, its version for weights on an open set, and its version in the disc
(Section 5), with the facts on interpolating sequences in the disc proved at the end of the paper.

See `blueprint/M10_Main.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p φ : ℂ → ℝ} {n : ℕ}

/-- **The Main Theorem for a weight on an open set**: `R_Λ(A_p) = X^{n-1}_p(Λ)` if and only if `Λ`
is the union of `n` interpolating sequences for `A_p`. -/
theorem mainTheorem (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω) (hn : 1 ≤ n) :
    traceSpace Ω p Λ = diffSpace divDiff p Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating Ω p (L i) := by
  sorry

/-- **Theorem 1.4 (Main Theorem)**: for a weight `p` in the plane and a discrete `Λ ⊆ ℂ`,
`R_Λ(A_p) = X^{n-1}_p(Λ)` if and only if `Λ` is the union of `n` interpolating sequences for
`A_p`. -/
theorem theorem1_4 (hp : IsWeight p) (hΛ : IsDiscreteIn Λ univ) (hn : 1 ≤ n) :
    traceSpace univ p Λ = diffSpace divDiff p Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating univ p (L i) := by
  sorry

/-- The hyperbolic divided differences of Section 5 are the Euclidean ones multiplied by
`1 - λ̄₁ λ_{n+1}`. -/
theorem hypDiff_succ (ω : ℂ → ℂ) (n : ℕ) (v : Fin (n + 2) → ℂ) :
    hypDiff ω (n + 1) v =
      divDiff ω (n + 1) v * (1 - conj (v 0) * v (Fin.last (n + 1))) := by
  sorry

/-- The modulus of `discQuotient a z` is the pseudo-hyperbolic distance of Tau Ceti. -/
theorem norm_discQuotient (a z : ℂ) : ‖discQuotient a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  sorry

/-- In the disc, the weak separation can be stated with pseudo-hyperbolic discs, as in Section 5. -/
theorem isWeaklySeparated_disc_iff (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1) :
    IsWeaklySeparated φ Λ ↔ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Λ.PairwiseDisjoint fun a ↦
      {z ∈ ball (0 : ℂ) 1 | ‖discQuotient a z‖ < ε * Real.exp (-C * φ a)} := by
  sorry

/-- In the disc, the hyperbolic and the Euclidean divided differences define the same spaces. -/
theorem diffSpace_hypDiff (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1) (n : ℕ) :
    diffSpace hypDiff φ Λ n = diffSpace divDiff φ Λ n := by
  sorry

/-- **The Main Theorem in the disc** (Section 5): for a weight `φ` in the disc and a discrete
`Λ ⊆ 𝔻`, `R_Λ(A_φ)` is the space of the sequences with bounded hyperbolic divided differences of
order `n - 1` if and only if `Λ` is the union of `n` interpolating sequences for `A_φ`. -/
theorem theorem5_disc (hφ : IsDiscWeight φ) (hΛ : IsDiscreteIn Λ (ball 0 1)) (hn : 1 ≤ n) :
    traceSpace (ball 0 1) φ Λ = diffSpace hypDiff φ Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating (ball 0 1) φ (L i) := by
  sorry

/-- The facts on an interpolating sequence in the disc at the end of Section 5: for some `ε, C > 0`
the pseudo-hyperbolic discs `{z ∈ 𝔻 : ρ(z, λ) < ε e^{-C φ(λ)}}` are pairwise disjoint, and
`∑ (1 - |λ|)² e^{-2 C φ(λ)} < ∞`. -/
theorem disc_separation (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1)
    (h : IsInterpolating (ball 0 1) φ Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      (Λ.PairwiseDisjoint fun a ↦
        {z ∈ ball (0 : ℂ) 1 | ‖discQuotient a z‖ < ε * Real.exp (-C * φ a)}) ∧
      Summable fun a : Λ ↦ (1 - ‖(a : ℂ)‖) ^ 2 * Real.exp (-2 * C * φ a) := by
  sorry

end HormanderTraces
