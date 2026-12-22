/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Korenblum

/-!
# Examples of weights and two counterexamples

The weights `|Im z| + log(1 + |z|)` and `|z|` in the plane (Section 1 of Massaneda, Ortega-Cerdà,
Ounaïes, *Traces of Hörmander algebras on discrete sequences*), and two counterexamples.

* `lemma4_3_printed_false`: Lemma 4.3 as it is printed does not hold. Two one-point sequences in the
  same disc of a separated cover, with `p` vanishing at one of the points, already contradict it.
* `recHypDiff_counterexample`: the theorem in the disc (Section 5) does not hold for the recursive
  reading of the hyperbolic divided differences. The set is the union of the point `i / 2` and of
  two sparse real sequences, `a_k` and `c_k`, with `c_k` very close to `a_k`.

The weight of the Korenblum algebra and its sparse interpolating sequences are in
`HormanderTraces/Korenblum.lean`.

See `blueprint/M11_Examples.md`.
-/

open Metric Set
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

/-! ### Auxiliary facts -/

private lemma isInterpolating_singleton {Ω : Set ℂ} {p : ℂ → ℝ} {a : ℂ} (ha : a ∈ Ω)
    (hp : ∀ z ∈ Ω, 0 ≤ p z) : IsInterpolating Ω p {a} := by
  refine Subset.antisymm (traceSpace_subset_growthSpace (singleton_subset_iff.2 ha)) ?_
  intro ω _
  refine ⟨fun _ ↦ ω a, ⟨differentiableOn_const _, ‖ω a‖ + 1, 1, by positivity, one_pos,
    fun z hz ↦ ?_⟩, fun z hz ↦ by rw [mem_singleton_iff.1 hz]⟩
  have h1 : 1 ≤ Real.exp (1 * p z) := Real.one_le_exp (by linarith [hp z hz])
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) h1)

private lemma log_one_add_sq_le {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t ^ 2) ≤ 2 * Real.log (1 + t) := by
  have := Real.log_le_log (by positivity) (show 1 + t ^ 2 ≤ (1 + t) ^ 2 by nlinarith)
  rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- `p(z) = |Im z| + log(1 + |z|)` is a weight in the plane (Section 1). -/
theorem isWeight_abs_im_add_log : IsWeight fun z ↦ |z.im| + Real.log (1 + ‖z‖) := by
  refine ⟨fun z ↦ add_nonneg (abs_nonneg _)
      (Real.log_nonneg (by linarith [norm_nonneg z])), ⟨1 / 2, by norm_num, fun z ↦ ?_⟩,
    ⟨1, 2, one_pos, two_pos, fun z w h ↦ ?_⟩⟩
  · have h0 := norm_nonneg z
    linarith [log_one_add_sq_le h0, abs_nonneg z.im]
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
  have h1 := log_one_add_sq_le h0
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ‖z‖ by positivity)
  linarith

/-! ### Lemma 4.3 as printed -/

/-- The covering of `{1/16, 0}` by the disc `D(1/16, 1/8)`, for `p(z) = |z|`. -/
private lemma isSeparatedCover_two_points : IsSeparatedCover (fun z ↦ ‖z‖) ![{(1 / 16 : ℂ)}, {0}]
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
    fin_cases i <;> exact isInterpolating_singleton (mem_univ _) fun z _ ↦ norm_nonneg z
  refine ⟨fun z ↦ ‖z‖, ![{(1 / 16 : ℂ)}, {0}], {(1 / 16 : ℂ)}, fun _ ↦ 1 / 8, 1 / 8, 1, 1, 1, 1, 1,
    isWeight_norm, ?_, hint, isSeparatedCover_two_points, ?_⟩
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
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (h0 k).le] at hk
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

private lemma ofReal_ne_I_div_two (x : ℝ) : (x : ℂ) ≠ Complex.I / 2 := fun e ↦ by
  simpa using congrArg Complex.im e

private lemma le_norm_recHypDiff (k : ℕ) :
    15 / 16 * (seqE k)⁻¹ ≤
      ‖recHypDiff (fun z ↦ z) 2 ![(seqA k : ℂ), Complex.I / 2, seqC k]‖ := by
  have hs := seqS_pos k
  have he := seqE_pos k
  have ha0 := seqA_pos k
  have hc0 := seqC_pos k
  have ha1 := seqA_lt_one k
  have hc1 := seqC_lt_one k
  have hab := ofReal_ne_I_div_two (seqA k)
  have hbc := (ofReal_ne_I_div_two (seqC k)).symm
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
    rw [korenblumWeight, Complex.norm_of_nonneg (seqA_pos k).le, seqA,
      sub_sub_cancel, hlogS]
  have hwb : korenblumWeight (Complex.I / 2) = Real.log 2 := by
    have : ‖Complex.I / 2‖ = 1 / 2 := by norm_num
    rw [korenblumWeight, this]
    norm_num
  have hwC : korenblumWeight (seqC k) ≤ Real.log 2 + n * l := by
    have hs := seqS_pos k
    have hc : 0 < 1 - seqC k := sub_pos.2 (seqC_lt_one k)
    rw [korenblumWeight, Complex.norm_of_nonneg (seqC_pos k).le, ← hlogS,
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

/-! ### The three sequences and the proof of the counterexample -/

/-- `{i / 2}`, the points `a_k` and the points `c_k`. -/
private def seqL : Fin 3 → Set ℂ :=
  ![{Complex.I / 2}, range fun k ↦ (seqA k : ℂ), range fun k ↦ (seqC k : ℂ)]

private lemma I_div_two_mem_ball : Complex.I / 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  norm_num

private lemma iUnion_seqL_subset : (⋃ i, seqL i) ⊆ ball 0 1 := by
  refine iUnion_subset fun i ↦ ?_
  fin_cases i
  · exact singleton_subset_iff.2 I_div_two_mem_ball
  · rintro _ ⟨k, rfl⟩
    exact mem_ball_zero_iff.2 ((Complex.norm_of_nonneg (seqA_pos k).le).trans_lt (seqA_lt_one k))
  · rintro _ ⟨k, rfl⟩
    exact mem_ball_zero_iff.2 ((Complex.norm_of_nonneg (seqC_pos k).le).trans_lt (seqC_lt_one k))

/-- A subset of the disc with finitely many points in each disc of radius `R < 1` is discrete. -/
private lemma isDiscreteIn_ball_of_finite {Λ : Set ℂ} (hsub : Λ ⊆ ball 0 1)
    (hfin : ∀ R < (1 : ℝ), (Λ ∩ ball 0 R).Finite) : IsDiscreteIn Λ (ball 0 1) := by
  refine ⟨hsub, fun z hz hacc ↦ ?_⟩
  obtain ⟨R, hzR, hR⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have h := hacc.nhds_inter (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR))
  rw [inter_comm] at h
  exact Set.Infinite.of_accPt h (hfin R hR)

private lemma isDiscreteIn_iUnion_seqL : IsDiscreteIn (⋃ i, seqL i) (ball 0 1) := by
  refine isDiscreteIn_ball_of_finite iUnion_seqL_subset fun R hR ↦ ?_
  rw [iUnion_inter]
  refine finite_iUnion fun i ↦ ?_
  fin_cases i
  · exact (finite_singleton _).inter_of_left _
  · exact finite_range_inter_ball seqA_pos one_sub_seqA_le hR
  · exact finite_range_inter_ball seqC_pos one_sub_seqC_le hR

private lemma isInterpolating_seqL (i : Fin 3) :
    IsInterpolating (ball 0 1) korenblumWeight (seqL i) := by
  fin_cases i
  · exact isInterpolating_singleton I_div_two_mem_ball isDiscWeight_korenblumWeight.nonneg
  · refine isInterpolating_korenblum_of_sparse seqA_pos seqA_lt_one fun k ↦ ?_
    simp only [seqA, sub_sub_cancel, seqS_succ]
    linarith [seqS_pos k]
  · refine isInterpolating_korenblum_of_sparse seqC_pos seqC_lt_one fun k ↦ ?_
    have h2 := (one_sub_seqC_bounds k).1
    have h3 := (one_sub_seqC_bounds (k + 1)).2
    rw [seqS_succ] at h3
    linarith [seqS_pos k]

private lemma id_mem_traceSpace_korenblum (Λ : Set ℂ) :
    (fun z ↦ z) ∈ traceSpace (ball 0 1) korenblumWeight Λ := by
  refine ⟨fun z ↦ z, ⟨differentiableOn_id, 1, 1, one_pos, one_pos, fun z hz ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  rw [one_mul, one_mul]
  exact (mem_ball_zero_iff.1 hz).le.trans
    (Real.one_le_exp (isDiscWeight_korenblumWeight.nonneg z hz))

/-- The second recursive differences of `z` at the points `a_k`, `i / 2`, `c_k` are not bounded. -/
private lemma id_notMem_diffSpace_recHypDiff :
    (fun z ↦ z) ∉ diffSpace recHypDiff korenblumWeight (⋃ i, seqL i) 2 := by
  rintro ⟨A, B, hA0, hB0, h⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (3 * B + 2 * A)
  have hac : (seqA k : ℂ) ≠ seqC k := by
    exact_mod_cast (seqA_lt_seqC k).ne
  have hab := ofReal_ne_I_div_two (seqA k)
  have hbc := (ofReal_ne_I_div_two (seqC k)).symm
  have hv : Function.Injective ![(seqA k : ℂ), Complex.I / 2, seqC k] := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_,
      Function.injective_of_subsingleton _⟩⟩
    · simp [hab, hac]
    · simpa using hbc
  have hvmem : ∀ i, ![(seqA k : ℂ), Complex.I / 2, seqC k] i ∈ ⋃ i, seqL i := by
    intro i
    fin_cases i
    · exact mem_iUnion.2 ⟨1, k, rfl⟩
    · exact mem_iUnion.2 ⟨0, rfl⟩
    · exact mem_iUnion.2 ⟨2, k, rfl⟩
  have h2 := h _ hv hvmem
  rw [Fin.sum_univ_three] at h2
  exact not_le_of_gt (lt_norm_recHypDiff hA0 hB0.le hk) h2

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
  exact ⟨⋃ i, seqL i, isDiscreteIn_iUnion_seqL, ⟨seqL, rfl, isInterpolating_seqL⟩,
    id_mem_traceSpace_korenblum _, id_notMem_diffSpace_recHypDiff⟩

end HormanderTraces
