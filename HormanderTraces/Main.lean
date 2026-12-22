/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Necessity
public import HormanderTraces.Sufficiency
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# The Main Theorem

For a discrete `Λ`, the traces on `Λ` of the functions of the algebra are the sequences with bounded
divided differences of order `n - 1` if and only if `Λ` is the union of `n` interpolating sequences
(X. Massaneda, J. Ortega-Cerdà, M. Ounaïes, *Traces of Hörmander algebras on discrete sequences*,
2009).

`mainTheorem` is the statement for a weight on an open set in the sense of Hörmander: necessity is
`exists_iUnion_isInterpolating`, and sufficiency is Proposition 2.1 together with
`diffSpace_subset_traceSpace`. Theorem 1.4 in the plane (`theorem1_4`) and in the disc
(`theorem5_disc`, Section 5) are particular cases; in the disc the hyperbolic divided differences
define the same spaces as the Euclidean ones (`diffSpace_hypDiff`). The file also proves the facts
on interpolating sequences in the disc stated at the end of the paper (`disc_separation`,
`isWeaklySeparated_disc_iff`).

See `blueprint/M10_Main.md`.
-/

open Metric Set
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p φ : ℂ → ℝ} {n : ℕ}

/-- (wd1) in exponential form. -/
private theorem exists_exp_le_one_sub_norm (hφ : IsDiscWeight φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ ball (0 : ℂ) 1, Real.exp (-(φ z / K)) ≤ 1 - ‖z‖ := by
  obtain ⟨K, hK, h⟩ := hφ.wd1
  refine ⟨K, hK, fun z hz ↦ ?_⟩
  have h1 : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have h2 := h z hz
  rw [one_div, Real.log_inv] at h2
  rw [← Real.le_log_iff_exp_le h1, neg_le, le_div_iff₀ hK]
  linarith

/-- The modulus of `discQuotient a z` is the pseudo-hyperbolic distance of Tau Ceti. -/
theorem norm_discQuotient (a z : ℂ) : ‖discQuotient a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  rw [discQuotient, TauCeti.pseudoHyperbolicExpr_def]

/-- `1 - |z| ≤ |1 - a z|` if `|a| ≤ 1`. -/
theorem one_sub_norm_le_norm_one_sub_mul {a : ℂ} (ha : ‖a‖ ≤ 1) (z : ℂ) :
    1 - ‖z‖ ≤ ‖1 - a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (a * z)
  rw [norm_one, norm_mul] at h
  linarith [mul_le_of_le_one_left (norm_nonneg z) ha]

/-- Bounds for the denominator of `discQuotient`. -/
private theorem norm_one_sub_conj_mul_bounds {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * z‖ ∧ ‖1 - conj a * z‖ ≤ 2 := by
  rw [mem_ball_zero_iff] at ha hz
  refine ⟨?_, (norm_sub_le _ _).trans ?_⟩
  · rw [mul_comm, ← Complex.norm_conj a]
    exact one_sub_norm_le_norm_one_sub_mul hz.le _
  · rw [norm_one, norm_mul, Complex.norm_conj]
    linarith [(mul_le_of_le_one_right (norm_nonneg a) hz.le).trans ha.le]

/-- The Euclidean distance is at most twice the pseudo-hyperbolic one. -/
private theorem norm_sub_le_two_mul_norm_discQuotient {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : ‖z - a‖ ≤ 2 * ‖discQuotient a z‖ := by
  obtain ⟨h1, h2⟩ := norm_one_sub_conj_mul_bounds ha hz
  have h0 : 0 < ‖1 - conj a * z‖ := lt_of_lt_of_le (sub_pos.2 (mem_ball_zero_iff.1 ha)) h1
  rw [discQuotient, norm_div, mul_div_assoc', le_div_iff₀ h0, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- Euclidean separation of the points implies disjointness of pseudo-hyperbolic discs. -/
private theorem pairwiseDisjoint_disc_of_le_norm_sub {ε C : ℝ} (hΛ : Λ ⊆ ball 0 1)
    (h : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε * Real.exp (-C * φ z) ≤ ‖z - w‖) :
    Λ.PairwiseDisjoint fun a ↦
      {z ∈ ball (0 : ℂ) 1 | ‖discQuotient a z‖ < ε / 4 * Real.exp (-C * φ a)} := by
  intro a ha b hb hab
  refine Set.disjoint_left.2 fun x hxa hxb ↦ ?_
  have h1 := norm_sub_le_two_mul_norm_discQuotient (hΛ ha) hxa.1
  have h2 := norm_sub_le_two_mul_norm_discQuotient (hΛ hb) hxb.1
  have h3 := norm_sub_le_norm_sub_add_norm_sub a x b
  rw [norm_sub_rev a x] at h3
  have h4 := h a ha b hb hab
  have h5 := h b hb a ha hab.symm
  rw [norm_sub_rev] at h5
  have h6 := hxa.2
  have h7 := hxb.2
  linarith

/-- **The Main Theorem for a weight on an open set**: `R_Λ(A_p) = X^{n-1}_p(Λ)` if and only if `Λ`
is the union of `n` interpolating sequences for `A_p`. -/
theorem mainTheorem (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω) (hn : 1 ≤ n) :
    traceSpace Ω p Λ = diffSpace divDiff p Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating Ω p (L i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · exact fun h ↦ exists_iUnion_isInterpolating hp hΛ h
  · rintro ⟨L, rfl, hL⟩
    exact Subset.antisymm (proposition2_1 hp hΛ.1 _)
      (diffSpace_subset_traceSpace hp (fun i ↦ (subset_iUnion L i).trans hΛ.1) hL)

/-- **Theorem 1.4 (Main Theorem)**: for a weight `p` in the plane and a discrete `Λ ⊆ ℂ`,
`R_Λ(A_p) = X^{n-1}_p(Λ)` if and only if `Λ` is the union of `n` interpolating sequences for
`A_p`. -/
theorem theorem1_4 (hp : IsWeight p) (hΛ : IsDiscreteIn Λ univ) (hn : 1 ≤ n) :
    traceSpace univ p Λ = diffSpace divDiff p Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating univ p (L i) :=
  mainTheorem hp.isHormanderWeight hΛ hn

/-- The hyperbolic divided differences of Section 5 are the Euclidean ones multiplied by
`1 - λ̄₁ λ_{n+1}`. -/
theorem hypDiff_succ (ω : ℂ → ℂ) (n : ℕ) (v : Fin (n + 2) → ℂ) :
    hypDiff ω (n + 1) v =
      divDiff ω (n + 1) v * (1 - conj (v 0) * v (Fin.last (n + 1))) := by
  simp only [hypDiff, divDiff, discQuotient]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

/-- In the disc, the weak separation can be stated with pseudo-hyperbolic discs, as in Section 5. -/
theorem isWeaklySeparated_disc_iff (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1) :
    IsWeaklySeparated φ Λ ↔ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Λ.PairwiseDisjoint fun a ↦
      {z ∈ ball (0 : ℂ) 1 | ‖discQuotient a z‖ < ε * Real.exp (-C * φ a)} := by
  constructor
  · intro h
    obtain ⟨ε, C, hε, hC, h⟩ := h.exists_le_norm_sub
    exact ⟨ε / 4, C, by positivity, hC, pairwiseDisjoint_disc_of_le_norm_sub hΛ h⟩
  · rintro ⟨ε, C, hε, hC, h⟩
    obtain ⟨K, hK, hwd⟩ := exists_exp_le_one_sub_norm hφ
    refine isWeaklySeparated_of_le_norm_sub (C := C + 1 / K) hε (by positivity)
      fun a ha b hb hab ↦ ?_
    by_contra hlt
    rw [not_le] at hlt
    have ha1 := hΛ ha
    have hb1 := hΛ hb
    have hden : Real.exp (-(φ a / K)) ≤ ‖1 - conj a * b‖ :=
      (hwd a ha1).trans (norm_one_sub_conj_mul_bounds ha1 hb1).1
    have hρ : ‖discQuotient a b‖ < ε * Real.exp (-C * φ a) := by
      rw [discQuotient, norm_div, div_lt_iff₀ ((Real.exp_pos _).trans_le hden), norm_sub_rev]
      refine hlt.trans_le ?_
      have heq : ε * Real.exp (-(C + 1 / K) * φ a) =
          ε * Real.exp (-C * φ a) * Real.exp (-(φ a / K)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq]
      exact mul_le_mul_of_nonneg_left hden (by positivity)
    have hself : ‖discQuotient b b‖ < ε * Real.exp (-C * φ b) := by
      rw [discQuotient, sub_self, zero_div, norm_zero]
      positivity
    exact Set.disjoint_left.1 (h ha hb hab) (show b ∈ _ from ⟨hb1, hρ⟩) ⟨hb1, hself⟩

/-- In the disc, the hyperbolic and the Euclidean divided differences define the same spaces. -/
theorem diffSpace_hypDiff (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1) (n : ℕ) :
    diffSpace hypDiff φ Λ n = diffSpace divDiff φ Λ n := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨K, hK, hwd⟩ := exists_exp_le_one_sub_norm hφ
    ext ω
    constructor
    · rintro ⟨A, B, hA, hB, h⟩
      refine ⟨A, B + 1 / K, hA, by positivity, fun v hv hvΛ ↦ ?_⟩
      have hv0 := hΛ (hvΛ 0)
      have hden : Real.exp (-(φ (v 0) / K)) ≤ ‖1 - conj (v 0) * v (Fin.last (n + 1))‖ :=
        (hwd _ hv0).trans (norm_one_sub_conj_mul_bounds hv0 (hΛ (hvΛ _))).1
      have hsum : φ (v 0) ≤ ∑ i, φ (v i) :=
        Finset.single_le_sum (f := fun i ↦ φ (v i)) (fun i _ ↦ hφ.nonneg _ (hΛ (hvΛ i)))
          (Finset.mem_univ 0)
      have h1 := h v hv hvΛ
      rw [hypDiff_succ, norm_mul] at h1
      have h2 : ‖divDiff ω (n + 1) v‖ * Real.exp (-(φ (v 0) / K)) ≤
          A * Real.exp (B * ∑ i, φ (v i)) :=
        (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
      refine h2.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
      rw [add_mul, one_div_mul_eq_div]
      gcongr
    · rintro ⟨A, B, hA, hB, h⟩
      refine ⟨A * 2, B, by positivity, hB, fun v hv hvΛ ↦ ?_⟩
      rw [hypDiff_succ, norm_mul, mul_right_comm]
      exact mul_le_mul (h v hv hvΛ)
        (norm_one_sub_conj_mul_bounds (hΛ (hvΛ 0)) (hΛ (hvΛ _))).2 (norm_nonneg _)
        (by positivity)

/-- **The Main Theorem in the disc** (Section 5): for a weight `φ` in the disc and a discrete
`Λ ⊆ 𝔻`, `R_Λ(A_φ)` is the space of the sequences with bounded hyperbolic divided differences of
order `n - 1` if and only if `Λ` is the union of `n` interpolating sequences for `A_φ`. -/
theorem theorem5_disc (hφ : IsDiscWeight φ) (hΛ : IsDiscreteIn Λ (ball 0 1)) (hn : 1 ≤ n) :
    traceSpace (ball 0 1) φ Λ = diffSpace hypDiff φ Λ (n - 1) ↔
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating (ball 0 1) φ (L i) := by
  rw [diffSpace_hypDiff hφ hΛ.1]
  exact mainTheorem hφ.isHormanderWeight hΛ hn

/-- The facts on an interpolating sequence in the disc at the end of Section 5: for some `ε, C > 0`
the pseudo-hyperbolic discs `{z ∈ 𝔻 : ρ(z, λ) < ε e^{-C φ(λ)}}` are pairwise disjoint, and
`∑ (1 - |λ|)² e^{-2 C φ(λ)} < ∞`. -/
theorem disc_separation (hφ : IsDiscWeight φ) (hΛ : Λ ⊆ ball 0 1)
    (h : IsInterpolating (ball 0 1) φ Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      (Λ.PairwiseDisjoint fun a ↦
        {z ∈ ball (0 : ℂ) 1 | ‖discQuotient a z‖ < ε * Real.exp (-C * φ a)}) ∧
      Summable fun a : Λ ↦ (1 - ‖(a : ℂ)‖) ^ 2 * Real.exp (-2 * C * φ a) := by
  have hp := hφ.isHormanderWeight
  have hws := h.isWeaklySeparated hp hΛ
  obtain ⟨C₁, -, hsum⟩ := hws.exists_summable hp hΛ
  obtain ⟨ε, C₀, hε, hC₀, hsep⟩ := hws.exists_le_norm_sub
  set C := max C₀ C₁
  have hCpos : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨ε / 4, C, by positivity, hCpos,
    pairwiseDisjoint_disc_of_le_norm_sub hΛ fun z hz w hw hzw ↦ ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε.le) (hsep z hz w hw hzw)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (hφ.nonneg z (hΛ hz))
  · refine Summable.of_nonneg_of_le (fun a ↦ by positivity) (fun a ↦ ?_) hsum
    have ha := mem_ball_zero_iff.1 (hΛ a.property)
    have h1 : (1 - ‖(a : ℂ)‖) ^ 2 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [norm_nonneg (a : ℂ)])
    refine (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans (Real.exp_le_exp.2 ?_)
    have h2 : C₁ ≤ C := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (hφ.nonneg _ (hΛ a.property))

end HormanderTraces
