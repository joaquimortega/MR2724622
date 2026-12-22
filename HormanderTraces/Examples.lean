/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Main
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# Examples of weights and of interpolating sequences

The weights `|Im z| + log(1 + |z|)` and `|z|` in the plane, the weight `log(1 / (1 - |z|))` of the
Korenblum algebra in the disc, and two counterexamples: to Lemma 4.3 as it is printed, and to the
theorem in the disc for the recursive reading of the hyperbolic divided differences.

See `blueprint/M11_Examples.md`.

## Implementation notes

* Sparse sequences. No real powers are used: with `m = ⌈B⌉` the exponent is `N = m + 1`. The lower
  bound of the Blaschke product sums the two sides separately: the quotients `s_k / s_j`, `j < k`,
  by induction on `k`, and the `s_j`, `j > k`, by telescoping `7 s_j ≤ s_{j-1} - s_j`
  (with `s_k = 1 - x_k`). Both sums are at most `1/7`, as with the geometric series of the
  blueprint.
* Counterexample for `recHypDiff`. No limit is taken: any `k ≥ 3B + 2A` contradicts the bound.
  The formula of the second difference does not need `1 - ā b ≠ 0` or `1 - b̄ c ≠ 0`.
* NOTEBOOK: Lemma 4.3 as printed, with `A` independent of `D`, is false
  (`lemma4_3_printed_false`).
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

/-! ### Auxiliary facts -/

private lemma traceSpace_subset_growthSpace {Ω Λ : Set ℂ} {p : ℂ → ℝ} (hΛ : Λ ⊆ Ω) :
    traceSpace Ω p Λ ⊆ growthSpace p Λ := by
  rintro ω ⟨f, ⟨-, A, B, hA, hB, hf⟩, hfω⟩
  exact ⟨A, B, hA, hB, fun z hz ↦ hfω z hz ▸ hf z (hΛ hz)⟩

private lemma isInterpolating_singleton {Ω : Set ℂ} {p : ℂ → ℝ} {a : ℂ} (ha : a ∈ Ω)
    (hp : ∀ z ∈ Ω, 0 ≤ p z) : IsInterpolating Ω p {a} := by
  refine Subset.antisymm (traceSpace_subset_growthSpace (singleton_subset_iff.2 ha)) ?_
  intro ω _
  refine ⟨fun _ ↦ ω a, ⟨differentiableOn_const _, ‖ω a‖ + 1, 1, by positivity, one_pos,
    fun z hz ↦ ?_⟩, fun z hz ↦ by rw [mem_singleton_iff.1 hz]⟩
  have h1 : 1 ≤ Real.exp (1 * p z) := Real.one_le_exp (by linarith [hp z hz])
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) h1)

/-- `p(z) = |Im z| + log(1 + |z|)` is a weight in the plane (Section 1). -/
theorem isWeight_abs_im_add_log : IsWeight fun z ↦ |z.im| + Real.log (1 + ‖z‖) := by
  refine ⟨fun z ↦ add_nonneg (abs_nonneg _)
      (Real.log_nonneg (by linarith [norm_nonneg z])), ⟨1 / 2, by norm_num, fun z ↦ ?_⟩,
    ⟨1, 2, one_pos, two_pos, fun z w h ↦ ?_⟩⟩
  · have h0 := norm_nonneg z
    have : Real.log (1 + ‖z‖ ^ 2) ≤ 2 * Real.log (1 + ‖z‖) := by
      have := Real.log_le_log (by positivity) (show 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith [abs_nonneg z.im]
  · have h1 : |z.im| ≤ |w.im| + 1 := by
      have h2 := (Complex.abs_im_le_norm (z - w)).trans h
      rw [Complex.sub_im] at h2
      linarith [abs_sub_abs_le_abs_sub z.im w.im]
    have h3 : ‖z‖ ≤ ‖w‖ + 1 := by linarith [norm_sub_norm_le z w]
    have h4 : Real.log (1 + ‖z‖) ≤ Real.log 2 + Real.log (1 + ‖w‖) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith [norm_nonneg w])
    have h5 := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith

/-- `p(z) = |z|` is a weight in the plane; `A_p` is the algebra of the entire functions of
exponential type. -/
theorem isWeight_norm : IsWeight fun z ↦ ‖z‖ := by
  refine ⟨fun z ↦ norm_nonneg z, ⟨1 / 2, by norm_num, fun z ↦ ?_⟩,
    ⟨1, 1, one_pos, one_pos, fun z w h ↦ by linarith [norm_sub_norm_le z w]⟩⟩
  have h0 := norm_nonneg z
  have h1 : Real.log (1 + ‖z‖ ^ 2) ≤ 2 * Real.log (1 + ‖z‖) := by
    have := Real.log_le_log (by positivity) (show 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ‖z‖ by positivity)
  linarith

/-- The weight `φ(z) = log(1 / (1 - |z|))`, with `e^{-φ(z)} = 1 - |z|`, of the Korenblum algebra
`A^{-∞}`. -/
def korenblumWeight (z : ℂ) : ℝ := Real.log (1 / (1 - ‖z‖))

private lemma korenblumWeight_nonneg {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ korenblumWeight z := by
  have h := sub_pos.2 (mem_ball_zero_iff.1 hz)
  refine Real.log_nonneg ((one_le_div h).2 ?_)
  linarith [norm_nonneg z]

private lemma exp_nat_mul_korenblumWeight {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (m : ℕ) :
    Real.exp (m * korenblumWeight z) = (1 / (1 - ‖z‖)) ^ m := by
  have h := sub_pos.2 (mem_ball_zero_iff.1 hz)
  rw [korenblumWeight, Real.exp_natCast_mul, Real.exp_log (by positivity)]

/-- The weight of the Korenblum algebra is a weight in the disc. -/
theorem isDiscWeight_korenblumWeight : IsDiscWeight korenblumWeight := by
  refine ⟨fun z hz ↦ korenblumWeight_nonneg hz, ⟨1, one_pos, fun z _ ↦ (one_mul _).le⟩,
    ⟨1, Real.log 6, one_pos, Real.log_pos (by norm_num), fun z hz ζ hζ h ↦ ?_⟩⟩
  rw [mem_ball_zero_iff] at hz hζ
  have h' : TauCeti.pseudoHyperbolicExpr ζ z ≤ 1 / 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
    exact h
  have h2 := AnalysisToolkit.one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le hz hζ
    (by norm_num : (1 / 2 : ℝ) < 1) h'
  have h3 : 1 - ‖ζ‖ ≤ 6 * (1 - ‖z‖) := by
    norm_num at h2
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  have hz' : 0 < 1 - ‖z‖ := sub_pos.2 hz
  have hζ' : 0 < 1 - ‖ζ‖ := sub_pos.2 hζ
  rw [one_mul, korenblumWeight, korenblumWeight, ← Real.log_mul (by positivity) (by norm_num)]
  refine Real.log_le_log (by positivity) ?_
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hz' hζ']
  linarith

/-! ### Sparse sequences in the Korenblum algebra -/

/-- The Blaschke factor with the real zero `a`. -/
private def blaschke (a : ℝ) (z : ℂ) : ℂ := (z - a) / (1 - a * z)

/-- The interpolating function of the first `M` values. -/
private def sparseSum (x : ℕ → ℝ) (ω : ℂ → ℂ) (N M : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range M, ω (x k) *
    (∏ j ∈ (Finset.range M).erase k, blaschke (x j) z / blaschke (x j) (x k)) *
    ((1 - (x k : ℂ) ^ 2) / (1 - x k * z)) ^ N

private lemma one_sub_le_norm_one_sub_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : ℂ) :
    1 - ‖z‖ ≤ ‖1 - a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (a * z)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0] at h
  have := mul_le_of_le_one_left (norm_nonneg z) ha1
  linarith

private lemma one_sub_mul_ne_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (a : ℂ) * z ≠ 0 :=
  norm_pos_iff.1 ((sub_pos.2 hz).trans_le (one_sub_le_norm_one_sub_mul ha0 ha1 z))

private lemma norm_blaschke_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖blaschke a z‖ ≤ 1 := by
  rw [blaschke, norm_div, div_le_one (norm_pos_iff.2 (one_sub_mul_ne_zero ha0 ha1 hz))]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  rw [Complex.sq_norm, Complex.normSq_apply] at hz2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hz2)]

section Sparse

variable {x : ℕ → ℝ} (h0 : ∀ k, 0 < x k) (h1 : ∀ k, x k < 1)
  (h : ∀ k, 1 - x (k + 1) ≤ (1 - x k) / 8)

include h1 h in
private lemma strictMono_of_sparse : StrictMono x :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [h k, h1 k]

include h in
private lemma one_sub_le_pow_of_sparse (h0 : ∀ k, 0 < x k) (k : ℕ) : 1 - x k ≤ (1 / 8) ^ k := by
  induction k with
  | zero => simpa using (h0 0).le
  | succ k ih =>
    rw [pow_succ]
    linarith [h k]

include h1 h in
/-- The sum of the quotients `(1 - x k) / (1 - x j)`, `j < k`. -/
private lemma sum_range_div_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 - x k) / (1 - x j) ≤ 1 / 7 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hs : ∀ j, 0 < 1 - x j := fun j ↦ sub_pos.2 (h1 j)
    set q := (1 - x (k + 1)) / (1 - x k) with hq
    have hq8 : q ≤ 1 / 8 := by
      rw [hq, div_le_iff₀ (hs k)]
      linarith [h k]
    have hq0 : 0 ≤ q := (div_pos (hs _) (hs _)).le
    have e : ∑ j ∈ Finset.range (k + 1), (1 - x (k + 1)) / (1 - x j) =
        q * (∑ j ∈ Finset.range k, (1 - x k) / (1 - x j) + 1) := by
      rw [Finset.sum_range_succ, mul_add, mul_one, Finset.mul_sum, ← hq]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hq, div_mul_div_cancel₀ (hs k).ne']
    rw [e]
    have : 0 ≤ ∑ j ∈ Finset.range k, (1 - x k) / (1 - x j) :=
      Finset.sum_nonneg fun j _ ↦ (div_pos (hs _) (hs _)).le
    nlinarith

include h1 h in
/-- The sum of the numbers `1 - x j`, `k < j < M`. -/
private lemma sum_Ico_one_sub_le {k M : ℕ} (hkM : k < M) :
    7 * ∑ j ∈ Finset.Ico (k + 1) M, (1 - x j) ≤ 1 - x k := by
  have key : ∀ n, k + 1 ≤ n →
      7 * ∑ j ∈ Finset.Ico (k + 1) n, (1 - x j) + (1 - x (n - 1)) ≤ 1 - x k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, Nat.add_sub_cancel]
      have h2 := h (n - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2
      linarith
  linarith [key M hkM, h1 (M - 1)]

include h0 h1 h in
private lemma le_prod_norm_blaschke {k M : ℕ} (hkM : k < M) :
    3 / 7 ≤ ∏ j ∈ (Finset.range M).erase k, ‖blaschke (x j) (x k)‖ := by
  have hs : ∀ j, 0 < 1 - x j := fun j ↦ sub_pos.2 (h1 j)
  have hmono := strictMono_of_sparse h1 h
  set u : ℕ → ℝ := fun j ↦
    if j < k then 2 * ((1 - x k) / (1 - x j)) else 2 * ((1 - x j) / (1 - x k)) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j ↦ by
    have := hs j
    have := hs k
    simp only [hu]
    split <;> positivity
  have hsplit : (Finset.range M).erase k = Finset.range k ∪ Finset.Ico (k + 1) M := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hsum : ∑ j ∈ (Finset.range M).erase k, u j ≤ 4 / 7 := by
    rw [hsplit, Finset.sum_union]
    swap
    · rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico] at hj'
      omega
    have e1 : ∑ j ∈ Finset.range k, u j =
        2 * ∑ j ∈ Finset.range k, (1 - x k) / (1 - x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.1 hj)
    have e2 : ∑ j ∈ Finset.Ico (k + 1) M, u j =
        2 * ((∑ j ∈ Finset.Ico (k + 1) M, (1 - x j)) / (1 - x k)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ite_eq_right ?_
      rw [Finset.mem_Ico] at hj
      omega
    have h3 : (∑ j ∈ Finset.Ico (k + 1) M, (1 - x j)) / (1 - x k) ≤ 1 / 7 := by
      rw [div_le_iff₀ (hs k)]
      linarith [sum_Ico_one_sub_le h1 h hkM]
    linarith [sum_range_div_le h1 h k]
  have hu1 : ∀ j ∈ (Finset.range M).erase k, u j ≤ 1 := fun j hj ↦
    (Finset.single_le_sum (fun i _ ↦ hu0 i) hj).trans (hsum.trans (by norm_num))
  have hle : ∀ j ∈ (Finset.range M).erase k, 1 - u j ≤ ‖blaschke (x j) (x k)‖ := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hsj := hs j
    have hsk := hs k
    have hden : 0 < 1 - x j * x k := by
      nlinarith [h0 j, h0 k, h1 j, h1 k]
    have e : ‖blaschke (x j) (x k)‖ = |x k - x j| / (1 - x j * x k) := by
      rw [blaschke, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hden.le]
    rw [e, le_div_iff₀ hden]
    have hden' : 1 - x j * x k ≤ (1 - x j) + (1 - x k) := by
      nlinarith [mul_pos hsj hsk]
    have hu1' := hu1 j hj
    refine (mul_le_mul_of_nonneg_left hden' (sub_nonneg.2 hu1')).trans ?_
    simp only [hu]
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · rw [ite_eq_left hlt, abs_of_pos (sub_pos.2 (hmono hlt))]
      have e2 : (1 - x k) / (1 - x j) * (1 - x j) = 1 - x k := div_mul_cancel₀ _ hsj.ne'
      have h4 : 0 ≤ (1 - x k) / (1 - x j) * (1 - x k) := by positivity
      linear_combination 2 * h4 + 2 * e2.ge
    · rw [ite_eq_right (by omega), abs_of_neg (sub_neg.2 (hmono hlt))]
      have e2 : (1 - x j) / (1 - x k) * (1 - x k) = 1 - x j := div_mul_cancel₀ _ hsk.ne'
      have h4 : 0 ≤ (1 - x j) / (1 - x k) * (1 - x j) := by positivity
      linear_combination 2 * h4 + 2 * e2.ge
  have h5 := Finset.one_sub_sum_le_prod ((Finset.range M).erase k) u (fun j _ ↦ hu0 j) hu1
  exact le_trans (by linarith) (h5.trans
    (Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.2 (hu1 j hj)) hle))

include h0 h1 h in
private lemma norm_sparseSum_le {ω : ℂ → ℂ} {A : ℝ} {m : ℕ} (hA : 0 ≤ A)
    (hω : ∀ k, ‖ω (x k)‖ ≤ A * (1 / (1 - x k)) ^ m) (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖sparseSum x ω (m + 1) M z‖ ≤
      A * (7 / 3) * 2 ^ (m + 1) * (8 / 7) * (1 / (1 - ‖z‖)) ^ (m + 1) := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.2 hz
  set Q := A * (7 / 3) * 2 ^ (m + 1) * (1 / (1 - ‖z‖)) ^ (m + 1) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hterm : ∀ k ∈ Finset.range M, ‖ω (x k) *
      (∏ j ∈ (Finset.range M).erase k, blaschke (x j) z / blaschke (x j) (x k)) *
      ((1 - (x k : ℂ) ^ 2) / (1 - x k * z)) ^ (m + 1)‖ ≤ Q * (1 / 8) ^ k := by
    intro k hk
    have hsk : 0 < 1 - x k := sub_pos.2 (h1 k)
    have hprod : ‖∏ j ∈ (Finset.range M).erase k, blaschke (x j) z / blaschke (x j) (x k)‖
        ≤ 7 / 3 := by
      have hlow := le_prod_norm_blaschke h0 h1 h (Finset.mem_range.1 hk)
      rw [norm_prod]
      simp only [norm_div]
      rw [Finset.prod_div_distrib, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlow)]
      have hup : ∏ j ∈ (Finset.range M).erase k, ‖blaschke (x j) z‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _)
          fun j _ ↦ norm_blaschke_le_one (h0 j).le (h1 j).le hz
      linarith
    have hfac : ‖(1 - (x k : ℂ) ^ 2) / (1 - x k * z)‖ ≤ 2 * (1 - x k) / (1 - ‖z‖) := by
      have hx2 : (0 : ℝ) ≤ 1 - x k ^ 2 := by nlinarith [h0 k, h1 k]
      rw [norm_div, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg hx2, Complex.ofReal_one]
      exact div_le_div₀ (by linarith) (by nlinarith [h1 k]) hr
        (one_sub_le_norm_one_sub_mul (h0 k).le (h1 k).le z)
    rw [norm_mul, norm_mul, norm_pow]
    calc _ ≤ A * (1 / (1 - x k)) ^ m * (7 / 3) * (2 * (1 - x k) / (1 - ‖z‖)) ^ (m + 1) := by
          gcongr
          exact hω k
      _ = Q * (1 - x k) := by
          have e : (1 / (1 - x k)) ^ m * (1 - x k) ^ m = 1 := by
            rw [← mul_pow, one_div_mul_cancel hsk.ne', one_pow]
          rw [hQ, div_pow (2 * (1 - x k)), mul_pow, one_div_pow (1 - ‖z‖),
            pow_succ (1 - x k)]
          linear_combination
            (A * (7 / 3) * 2 ^ (m + 1) * (1 - x k) / (1 - ‖z‖) ^ (m + 1)) * e
      _ ≤ Q * (1 / 8) ^ k :=
          mul_le_mul_of_nonneg_left (one_sub_le_pow_of_sparse h h0 k) hQ0
  have hgeom : ∑ k ∈ Finset.range M, (1 / 8 : ℝ) ^ k ≤ 8 / 7 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) (x := (1 / 8 : ℝ)) (by norm_num)
      (by norm_num)
    rw [← Finset.range_eq_Ico] at this
    exact this.trans (by norm_num)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hgeom hQ0).trans_eq ?_
  rw [hQ]
  ring

include h0 h1 in
private lemma differentiableOn_sparseSum (ω : ℂ → ℂ) (N M : ℕ) :
    DifferentiableOn ℂ (sparseSum x ω N M) (ball 0 1) := by
  have hb : ∀ k, DifferentiableOn ℂ (fun z : ℂ ↦ 1 - (x k : ℂ) * z) (ball 0 1) := fun k ↦
    (differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hne : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, 1 - (x k : ℂ) * z ≠ 0 := fun k z hz ↦
    one_sub_mul_ne_zero (h0 k).le (h1 k).le (mem_ball_zero_iff.1 hz)
  refine DifferentiableOn.fun_sum fun k _ ↦ DifferentiableOn.mul
    ((differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun j _ ↦ ?_))
    (((differentiableOn_const _).div (hb k) (hne k)).pow N)
  exact ((differentiableOn_id.sub (differentiableOn_const _)).div (hb j) (hne j)).div_const _

include h0 h1 h in
private lemma sparseSum_apply (ω : ℂ → ℂ) (N : ℕ) {M i : ℕ} (hi : i < M) :
    sparseSum x ω N M (x i) = ω (x i) := by
  have hinj := (strictMono_of_sparse h1 h).injective
  have hxi : ‖(x i : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 i).le]
    exact h1 i
  have hzero : blaschke (x i) (x i) = 0 := by simp [blaschke]
  have hne : ∀ j, j ≠ i → blaschke (x j) (x i) ≠ 0 := fun j hj ↦
    div_ne_zero (sub_ne_zero.2 fun e ↦ hj (hinj (Complex.ofReal_injective e)).symm)
      (one_sub_mul_ne_zero (h0 j).le (h1 j).le hxi)
  rw [sparseSum, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
  · have hd : 1 - (x i : ℂ) * x i = 1 - (x i : ℂ) ^ 2 := by ring
    have hd0 : 1 - (x i : ℂ) ^ 2 ≠ 0 := hd ▸ one_sub_mul_ne_zero (h0 i).le (h1 i).le hxi
    rw [Finset.prod_eq_one, hd, div_self hd0, one_pow, mul_one, mul_one]
    intro j hj
    exact div_self (hne j (Finset.ne_of_mem_erase hj))
  · intro k _ hk
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_range.2 hi⟩)
      (by rw [hzero, zero_div]), mul_zero, zero_mul]

end Sparse

/-- A sequence of points of `(0, 1)` with `1 - x_{k+1} ≤ (1 - x_k) / 8` is interpolating for the
Korenblum algebra. -/
theorem isInterpolating_korenblum_of_sparse {x : ℕ → ℝ} (h0 : ∀ k, 0 < x k) (h1 : ∀ k, x k < 1)
    (h : ∀ k, 1 - x (k + 1) ≤ (1 - x k) / 8) :
    IsInterpolating (ball 0 1) korenblumWeight (range fun k ↦ (x k : ℂ)) := by
  have hmem : range (fun k ↦ (x k : ℂ)) ⊆ ball 0 1 := by
    rintro _ ⟨k, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (h0 k).le]
    exact h1 k
  refine Subset.antisymm (traceSpace_subset_growthSpace hmem) ?_
  rintro ω ⟨A, B, hA, -, hω⟩
  set m := ⌈B⌉₊
  have hω' : ∀ k, ‖ω (x k)‖ ≤ A * (1 / (1 - x k)) ^ m := by
    intro k
    have hxk : ‖(x k : ℂ)‖ = x k := by rw [Complex.norm_real, Real.norm_of_nonneg (h0 k).le]
    have hk : (x k : ℂ) ∈ ball (0 : ℂ) 1 := hmem ⟨k, rfl⟩
    refine (hω _ ⟨k, rfl⟩).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    have h2 := exp_nat_mul_korenblumWeight hk m
    rw [hxk] at h2
    rw [← h2, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil B) (korenblumWeight_nonneg hk)
  set C := A * (7 / 3) * 2 ^ (m + 1) * (8 / 7) with hC
  have hbound := fun M z (hz : ‖z‖ < 1) ↦
    norm_sparseSum_le h0 h1 h hA.le (ω := ω) (m := m) hω' M hz
  rw [← hC] at hbound
  have hloc : TauCeti.IsLocallyBoundedOn (fun M ↦ sparseSum x ω (m + 1) M) (ball 0 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK hKc
    have hcont : ContinuousOn (fun z : ℂ ↦ C * (1 / (1 - ‖z‖)) ^ (m + 1)) K := by
      refine continuousOn_const.mul (ContinuousOn.pow ?_ _)
      refine continuousOn_const.div (continuousOn_const.sub continuous_norm.continuousOn) ?_
      intro z hz
      exact (sub_pos.2 (mem_ball_zero_iff.1 (hK hz))).ne'
    obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn hcont
    exact ⟨R, fun M z hz ↦ (hbound M z (mem_ball_zero_iff.1 (hK hz))).trans
      ((le_abs_self _).trans (hR z hz))⟩
  obtain ⟨σ, g, hσ, hg, hlim⟩ := TauCeti.montel isOpen_ball
    (fun M ↦ differentiableOn_sparseSum h0 h1 ω (m + 1) M) hloc
  refine ⟨g, ⟨hg, C + 1, (m + 1 : ℕ), by positivity, by positivity, fun z hz ↦ ?_⟩, ?_⟩
  · rw [exp_nat_mul_korenblumWeight hz]
    have hz' := mem_ball_zero_iff.1 hz
    have h2 : 0 ≤ (1 / (1 - ‖z‖)) ^ (m + 1) := by
      have := sub_pos.2 hz'
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h2)
    exact le_of_tendsto (hlim.tendsto_at hz).norm
      (Eventually.of_forall fun n ↦ hbound (σ n) z hz')
  · rintro _ ⟨k, rfl⟩
    refine tendsto_nhds_unique (hlim.tendsto_at (hmem ⟨k, rfl⟩))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (sparseSum_apply h0 h1 h ω (m + 1) (hn.trans_le (hσ.id_le n))).symm

/-- The covering of `{1/16, 0}` by the disc `D(1/16, 1/8)`, for `p(z) = |z|`. -/
private lemma cover_example : IsSeparatedCover (fun z ↦ ‖z‖) ![{(1 / 16 : ℂ)}, {0}]
    {(1 / 16 : ℂ)} (fun _ ↦ 1 / 8) (1 / 8) 1 1 1 where
  a_pos := by norm_num
  B_pos := one_pos
  subset := fun _ hx ↦ mem_iUnion.2 ⟨0, hx⟩
  cover := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine mem_iUnion₂.2 ⟨1 / 16, rfl, ?_⟩
    fin_cases i
    · obtain rfl : x = 1 / 16 := hi
      simp
    · obtain rfl : x = 0 := hi
      simp only [mem_ball, dist_eq_norm]
      norm_num
  le_radius := by
    intro z _
    have : Real.exp (-1 * ‖z‖) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [norm_nonneg z])
    linarith
  radius_le := by
    intro z hz
    obtain rfl : z = 1 / 16 := hz
    have h := Real.add_one_le_exp (-1 * ‖(1 / 16 : ℂ)‖)
    norm_num at h ⊢
    linarith
  separated := by
    intro z hz w hw h
    exact absurd ((show z = 1 / 16 from hz).trans (show w = 1 / 16 from hw).symm) h
  subsingleton := by
    intro i z _ x hx y hy
    fin_cases i
    · exact (show x = 1 / 16 from hx.1).trans (show y = 1 / 16 from hy.1).symm
    · exact (show x = 0 from hx.1).trans (show y = 0 from hy.1).symm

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
  have hexp : ∀ z : ℂ, 1 * Real.exp (-1 * ‖z‖) ≤ 1 := fun z ↦ by
    rw [one_mul, Real.exp_le_one_iff]
    linarith [norm_nonneg z]
  have hint : ∀ i : Fin 2,
      IsInterpolating univ (fun z ↦ ‖z‖) ((![{(1 / 16 : ℂ)}, {0}] : Fin 2 → Set ℂ) i) := by
    intro i
    fin_cases i
    · exact isInterpolating_singleton (mem_univ _) fun z _ ↦ norm_nonneg z
    · exact isInterpolating_singleton (mem_univ _) fun z _ ↦ norm_nonneg z
  refine ⟨fun z ↦ ‖z‖, ![{(1 / 16 : ℂ)}, {0}], {(1 / 16 : ℂ)}, fun _ ↦ 1 / 8, 1 / 8, 1, 1, 1, 1, 1,
    isWeight_norm, ?_, hint, cover_example, ?_⟩
  · refine ⟨one_pos, le_rfl, one_pos, le_rfl, zero_le_one, fun z _ ↦ norm_nonneg z,
      fun _ _ _ _ ↦ mem_univ _, fun z _ w h ↦ ?_, fun z _ w h ↦ ?_⟩
    · have := h.trans (hexp z)
      linarith [norm_sub_norm_le w z]
    · have := h.trans (hexp z)
      linarith [norm_sub_norm_le z w, norm_sub_rev z w]
  rintro ⟨A, B, hA, -, h⟩
  set M := A * Real.exp (B * ‖(1 / 16 : ℂ)‖) with hM
  have : 0 < M := by positivity
  obtain ⟨D', -, h⟩ := h (16 * M) (by positivity)
  obtain ⟨G, -, h1, h2⟩ := h (1 / 16) rfl
  have h0 := h1 0 ⟨mem_iUnion.2 ⟨1, rfl⟩, by
    simp only [mem_ball, dist_eq_norm]
    norm_num⟩
  have h3 := h2 0
  beta_reduce at h0 h3
  rw [h0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_zero, mul_zero,
    Real.exp_zero, mul_one, ← hM] at h3
  have h4 := Real.add_one_le_exp (16 * M * ‖(1 / 16 : ℂ)‖)
  have h5 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
  rw [h5] at h3 h4
  linarith

/-! ### The sequences of the counterexample for the recursive differences -/

private def seqS (k : ℕ) : ℝ := (1 / 16) ^ (k + 1)

private def seqE (k : ℕ) : ℝ := (1 / 16) ^ (k + 1) ^ 2

private def seqA (k : ℕ) : ℝ := 1 - seqS k

private def seqC (k : ℕ) : ℝ := seqA k + seqS k * seqE k

private lemma seqS_pos (k : ℕ) : 0 < seqS k := by
  unfold seqS
  positivity

private lemma seqE_pos (k : ℕ) : 0 < seqE k := by
  unfold seqE
  positivity

private lemma seqS_le (k : ℕ) : seqS k ≤ 1 / 16 :=
  pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero

private lemma seqE_le (k : ℕ) : seqE k ≤ 1 / 16 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero 2 k.succ_ne_zero)

private lemma seqS_succ (k : ℕ) : seqS (k + 1) = seqS k / 16 := by
  rw [seqS, seqS, pow_succ _ (k + 1)]
  ring

private lemma one_sub_seqC_bounds (k : ℕ) :
    15 / 16 * seqS k ≤ 1 - seqC k ∧ 1 - seqC k ≤ seqS k := by
  have h1 := mul_le_mul_of_nonneg_left (seqE_le k) (seqS_pos k).le
  have h2 := mul_pos (seqS_pos k) (seqE_pos k)
  unfold seqC seqA
  constructor <;> linarith

private lemma seqA_pos (k : ℕ) : 0 < seqA k := by
  unfold seqA
  linarith [seqS_le k]

private lemma seqA_lt_one (k : ℕ) : seqA k < 1 := by
  unfold seqA
  linarith [seqS_pos k]

private lemma seqA_lt_seqC (k : ℕ) : seqA k < seqC k :=
  lt_add_of_pos_right _ (mul_pos (seqS_pos k) (seqE_pos k))

private lemma seqC_pos (k : ℕ) : 0 < seqC k := (seqA_pos k).trans (seqA_lt_seqC k)

private lemma seqC_lt_one (k : ℕ) : seqC k < 1 := by
  linarith [(one_sub_seqC_bounds k).1, seqS_pos k]

private lemma seqS_le_pow (k : ℕ) : seqS k ≤ (1 / 16) ^ k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) k.le_succ

private lemma one_sub_seqA_le (k : ℕ) : 1 - seqA k ≤ (1 / 16) ^ k := by
  rw [seqA, sub_sub_cancel]
  exact seqS_le_pow k

private lemma one_sub_seqC_le (k : ℕ) : 1 - seqC k ≤ (1 / 16) ^ k :=
  (one_sub_seqC_bounds k).2.trans (seqS_le_pow k)

private lemma finite_range_inter_ball {x : ℕ → ℝ} (h0 : ∀ k, 0 < x k)
    (h : ∀ k, 1 - x k ≤ (1 / 16) ^ k) {R : ℝ} (hR : R < 1) :
    (range (fun k ↦ (x k : ℂ)) ∩ ball 0 R).Finite := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hR) (by norm_num : (1 / 16 : ℝ) < 1)
  refine ((finite_Iio K).image fun k ↦ (x k : ℂ)).subset ?_
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  refine ⟨k, mem_Iio.2 (not_le.1 fun hKk ↦ ?_), rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (h0 k).le] at hk
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hKk
  linarith [h k]

/-- The second recursive difference of the function `z`. -/
private lemma recHypDiff_two_id (a b c : ℂ) (hab : a ≠ b) (hbc : b ≠ c) :
    recHypDiff (fun z ↦ z) 2 ![a, b, c] =
      (conj a * b - conj b * c) * (1 - conj a * c) / (c - a) := by
  have e1 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have e2 : c - b ≠ 0 := sub_ne_zero.2 hbc.symm
  have H1 : (b - a) / ((b - a) / (1 - conj a * b)) = 1 - conj a * b := div_div_cancel₀ e1
  have H2 : (c - b) / ((c - b) / (1 - conj b * c)) = 1 - conj b * c := div_div_cancel₀ e2
  have : recHypDiff (fun z ↦ z) 2 ![a, b, c] =
      ((c - b) / ((c - b) / (1 - conj b * c)) - (b - a) / ((b - a) / (1 - conj a * b))) /
        ((c - a) / (1 - conj a * c)) := rfl
  rw [this, H1, H2, div_div_eq_mul_div]
  ring

private lemma le_norm_recHypDiff (k : ℕ) :
    15 / 16 * (seqE k)⁻¹ ≤
      ‖recHypDiff (fun z ↦ z) 2 ![(seqA k : ℂ), Complex.I / 2, seqC k]‖ := by
  have hs := seqS_pos k
  have he := seqE_pos k
  have ha0 := seqA_pos k
  have hc0 := seqC_pos k
  have ha1 := seqA_lt_one k
  have hc1 := seqC_lt_one k
  have hab : (seqA k : ℂ) ≠ Complex.I / 2 := fun e ↦ by
    simpa using congrArg Complex.im e
  have hbc : Complex.I / 2 ≠ (seqC k : ℂ) := fun e ↦ by
    simpa using congrArg Complex.im e
  have hac : 0 < 1 - seqA k * seqC k := by nlinarith
  have hca : seqC k - seqA k = seqS k * seqE k := by
    rw [seqC, add_sub_cancel_left]
  have e : recHypDiff (fun z ↦ z) 2 ![(seqA k : ℂ), Complex.I / 2, seqC k] =
      Complex.I * (((seqA k + seqC k) / 2 * (1 - seqA k * seqC k) /
        (seqS k * seqE k) : ℝ) : ℂ) := by
    rw [recHypDiff_two_id _ _ _ hab hbc, ← hca]
    simp only [map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring
  have hnum : 0 ≤ (seqA k + seqC k) / 2 * (1 - seqA k * seqC k) := by
    have : 0 ≤ (seqA k + seqC k) / 2 := by positivity
    exact mul_nonneg this hac.le
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hnum (mul_pos hs he).le), le_div_iff₀ (mul_pos hs he)]
  have e3 : 15 / 16 * (seqE k)⁻¹ * (seqS k * seqE k) = 15 / 16 * seqS k := by
    field_simp
  rw [e3]
  have h3 : 15 / 16 ≤ (seqA k + seqC k) / 2 := by
    have h4 : 15 / 16 ≤ seqA k := by
      unfold seqA
      linarith [seqS_le k]
    linarith [seqA_lt_seqC k]
  have h5 : seqS k ≤ 1 - seqA k * seqC k := by
    have h6 : seqS k = 1 - seqA k := by rw [seqA, sub_sub_cancel]
    have h7 := mul_le_of_le_one_right ha0.le hc1.le
    linarith
  exact mul_le_mul h3 h5 hs.le (by positivity)

private lemma lt_norm_recHypDiff {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) {k : ℕ}
    (hk : 3 * B + 2 * A ≤ k) :
    A * Real.exp (B * (korenblumWeight (seqA k) + korenblumWeight (Complex.I / 2) +
        korenblumWeight (seqC k))) <
      ‖recHypDiff (fun z ↦ z) 2 ![(seqA k : ℂ), Complex.I / 2, seqC k]‖ := by
  refine lt_of_lt_of_le ?_ (le_norm_recHypDiff k)
  set n : ℝ := k + 1 with hn
  set l := Real.log 16 with hl
  have hl2 : l = 4 * Real.log 2 := by
    rw [hl, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog2 := Real.log_two_gt_d9
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlogS : Real.log (1 / seqS k) = n * l := by
    rw [seqS, one_div, ← inv_pow, Real.log_pow, hn, hl]
    norm_num
  have hwA : korenblumWeight (seqA k) = n * l := by
    rw [korenblumWeight, Complex.norm_real, Real.norm_of_nonneg (seqA_pos k).le, seqA,
      sub_sub_cancel, hlogS]
  have hwb : korenblumWeight (Complex.I / 2) = Real.log 2 := by
    have : ‖Complex.I / 2‖ = 1 / 2 := by norm_num
    rw [korenblumWeight, this]
    norm_num
  have hwC : korenblumWeight (seqC k) ≤ Real.log 2 + n * l := by
    have hs := seqS_pos k
    have hc : 0 < 1 - seqC k := sub_pos.2 (seqC_lt_one k)
    rw [korenblumWeight, Complex.norm_real, Real.norm_of_nonneg (seqC_pos k).le, ← hlogS,
      ← Real.log_mul two_ne_zero (one_div_pos.2 hs).ne']
    refine Real.log_le_log (one_div_pos.2 hc) ?_
    rw [mul_one_div, div_le_div_iff₀ hc hs]
    linarith [(one_sub_seqC_bounds k).1]
  have hE : (seqE k)⁻¹ = Real.exp (n ^ 2 * l) := by
    have e : n ^ 2 = (((k + 1) ^ 2 : ℕ) : ℝ) := by
      rw [hn]
      push_cast
      ring
    rw [e, Real.exp_natCast_mul, hl, Real.exp_log (by norm_num), seqE, ← inv_pow]
    norm_num
  have hsum : B * (korenblumWeight (seqA k) + korenblumWeight (Complex.I / 2) +
      korenblumWeight (seqC k)) ≤ B * (3 * n * l) := by
    refine mul_le_mul_of_nonneg_left ?_ hB
    have h2 : 2 * Real.log 2 ≤ n * l := by
      have := le_mul_of_one_le_left (show 0 ≤ l by linarith) hn1
      linarith
    rw [hwA, hwb]
    linarith
  have hbig : n ≤ (n ^ 2 - 3 * B * n) * l := by
    have h2 : 1 ≤ n - 3 * B := by linarith
    have h3 : n ≤ n * (n - 3 * B) := le_mul_of_one_le_right (by linarith) h2
    have h4 : n * (n - 3 * B) ≤ n * (n - 3 * B) * l :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linear_combination h3 + h4
  have h2A : 2 * A + 1 ≤ Real.exp ((n ^ 2 - 3 * B * n) * l) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hbig)
    have := Real.add_one_le_exp n
    linarith
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) hA.le).trans_lt ?_
  have e : Real.exp (n ^ 2 * l) =
      Real.exp (B * (3 * n * l)) * Real.exp ((n ^ 2 - 3 * B * n) * l) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE, e]
  have h5 := mul_le_mul_of_nonneg_left h2A (Real.exp_pos (B * (3 * n * l))).le
  have h6 := mul_pos hA (Real.exp_pos (B * (3 * n * l)))
  have h7 := Real.exp_pos (B * (3 * n * l))
  linarith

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
  set L : Fin 3 → Set ℂ := ![{Complex.I / 2}, range fun k ↦ (seqA k : ℂ),
    range fun k ↦ (seqC k : ℂ)]
  have hb : ‖Complex.I / 2‖ = 1 / 2 := by norm_num
  have hbmem : Complex.I / 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hb]
    norm_num
  have hA : ∀ k, ‖(seqA k : ℂ)‖ < 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (seqA_pos k).le]
    exact seqA_lt_one k
  have hC : ∀ k, ‖(seqC k : ℂ)‖ < 1 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (seqC_pos k).le]
    exact seqC_lt_one k
  have hsub : (⋃ i, L i) ⊆ ball 0 1 := by
    refine iUnion_subset fun i ↦ ?_
    fin_cases i
    · exact singleton_subset_iff.2 hbmem
    · rintro _ ⟨k, rfl⟩
      exact mem_ball_zero_iff.2 (hA k)
    · rintro _ ⟨k, rfl⟩
      exact mem_ball_zero_iff.2 (hC k)
  have hfin : ∀ R < (1 : ℝ), ((⋃ i, L i) ∩ ball 0 R).Finite := by
    intro R hR
    rw [iUnion_inter]
    refine finite_iUnion fun i ↦ ?_
    fin_cases i
    · exact (finite_singleton _).inter_of_left _
    · exact finite_range_inter_ball seqA_pos one_sub_seqA_le hR
    · exact finite_range_inter_ball seqC_pos one_sub_seqC_le hR
  refine ⟨⋃ i, L i, ⟨hsub, fun z hz hacc ↦ ?_⟩, ⟨L, rfl, fun i ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨R, hzR, hR⟩ := exists_between (mem_ball_zero_iff.1 hz)
    have hcl : IsClosed (((⋃ i, L i) ∩ ball 0 R) \ {z}) := (hfin R hR).sdiff.isClosed
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hyz⟩ := accPt_iff_nhds.1 hacc _ (inter_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR))
      (hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl))
    exact hy2 ⟨⟨hy3, hy1⟩, hyz⟩
  · fin_cases i
    · exact isInterpolating_singleton hbmem fun z hz ↦ korenblumWeight_nonneg hz
    · refine isInterpolating_korenblum_of_sparse seqA_pos seqA_lt_one fun k ↦ ?_
      simp only [seqA, sub_sub_cancel, seqS_succ]
      linarith [seqS_pos k]
    · refine isInterpolating_korenblum_of_sparse seqC_pos seqC_lt_one fun k ↦ ?_
      have h2 := (one_sub_seqC_bounds k).1
      have h3 := (one_sub_seqC_bounds (k + 1)).2
      rw [seqS_succ] at h3
      linarith [seqS_pos k]
  · refine ⟨fun z ↦ z, ⟨differentiableOn_id, 1, 1, one_pos, one_pos, fun z hz ↦ ?_⟩,
      fun _ _ ↦ rfl⟩
    rw [one_mul, one_mul]
    exact (mem_ball_zero_iff.1 hz).le.trans (Real.one_le_exp (korenblumWeight_nonneg hz))
  · rintro ⟨A, B, hA0, hB0, h⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (3 * B + 2 * A)
    have hac : (seqA k : ℂ) ≠ seqC k := by
      exact_mod_cast (seqA_lt_seqC k).ne
    have hab : (seqA k : ℂ) ≠ Complex.I / 2 := fun e ↦ by
      simpa using congrArg Complex.im e
    have hbc : Complex.I / 2 ≠ (seqC k : ℂ) := fun e ↦ by
      simpa using congrArg Complex.im e
    have hv : Function.Injective ![(seqA k : ℂ), Complex.I / 2, seqC k] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij hab
        | exact absurd hij.symm hab
        | exact absurd hij hac
        | exact absurd hij.symm hac
        | exact absurd hij hbc
        | exact absurd hij.symm hbc
    have hvmem : ∀ i, ![(seqA k : ℂ), Complex.I / 2, seqC k] i ∈ ⋃ i, L i := by
      intro i
      fin_cases i
      · exact mem_iUnion.2 ⟨1, k, rfl⟩
      · exact mem_iUnion.2 ⟨0, rfl⟩
      · exact mem_iUnion.2 ⟨2, k, rfl⟩
    have h2 := h _ hv hvmem
    rw [Fin.sum_univ_three] at h2
    exact not_le_of_gt (lt_norm_recHypDiff hA0 hB0.le hk) h2

end HormanderTraces
