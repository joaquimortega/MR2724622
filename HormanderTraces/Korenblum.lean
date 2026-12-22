/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Main
import AnalysisToolkit.Disc.PseudoHyperbolic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Korenblum algebra and its sparse interpolating sequences

The weight `φ(z) = log(1 / (1 - |z|))` of the Korenblum algebra `A^{-∞}` is a weight in the disc
(`isDiscWeight_korenblumWeight`), and a sequence of points `x_k ∈ (0, 1)` with
`1 - x_{k+1} ≤ (1 - x_k) / 8` is interpolating for this algebra
(`isInterpolating_korenblum_of_sparse`). The interpolating function is a limit, by Montel's theorem,
of finite sums built with Blaschke products, the values of the product at its own zeros being
bounded below by sparseness.

These are the examples used for the theorem in the disc (Section 5 of Massaneda, Ortega-Cerdà,
Ounaïes, *Traces of Hörmander algebras on discrete sequences*).

See `blueprint/M11_Examples.md`.
-/

open Metric Set Filter Topology

@[expose] public noncomputable section

namespace HormanderTraces

/-- The traces on `Λ ⊆ Ω` of the functions of `A_p` belong to `A_p(Λ)`. -/
theorem traceSpace_subset_growthSpace {Ω Λ : Set ℂ} {p : ℂ → ℝ} (hΛ : Λ ⊆ Ω) :
    traceSpace Ω p Λ ⊆ growthSpace p Λ := by
  rintro ω ⟨f, ⟨-, A, B, hA, hB, hf⟩, hfω⟩
  exact ⟨A, B, hA, hB, fun z hz ↦ hfω z hz ▸ hf z (hΛ hz)⟩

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
  have h' : TauCeti.pseudoHyperbolicExpr ζ z ≤ 1 / 2 :=
    ((TauCeti.pseudoHyperbolicExpr_comm ζ z).trans (norm_discQuotient ζ z).symm).trans_le h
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

/-- The interpolating function of the first `M` values. -/
private def sparseSum (x : ℕ → ℝ) (ω : ℂ → ℂ) (N M : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range M, ω (x k) *
    (∏ j ∈ (Finset.range M).erase k, discQuotient (x j) z / discQuotient (x j) (x k)) *
    ((1 - (x k : ℂ) ^ 2) / (1 - x k * z)) ^ N

private lemma discQuotient_ofReal (a : ℝ) (z : ℂ) : discQuotient a z = (z - a) / (1 - a * z) := by
  rw [discQuotient, Complex.conj_ofReal]

private lemma one_sub_mul_ne_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - (a : ℂ) * z ≠ 0 := by
  have ha : ‖(a : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg ha0).trans_le ha1
  exact norm_pos_iff.1 ((sub_pos.2 hz).trans_le (one_sub_norm_le_norm_one_sub_mul ha z))

section Sparse

variable {x : ℕ → ℝ} (h0 : ∀ k, 0 < x k) (h1 : ∀ k, x k < 1)
  (h : ∀ k, 1 - x (k + 1) ≤ (1 - x k) / 8)

include h1 h in
private lemma strictMono_of_sparse : StrictMono x :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [h k, h1 k]

include h in
private lemma one_sub_le_pow_of_sparse (hx0 : 0 ≤ x 0) (k : ℕ) : 1 - x k ≤ (1 / 8) ^ k := by
  induction k with
  | zero => simpa using hx0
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
    3 / 7 ≤ ∏ j ∈ (Finset.range M).erase k, ‖discQuotient (x j) (x k)‖ := by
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
  have hle : ∀ j ∈ (Finset.range M).erase k, 1 - u j ≤ ‖discQuotient (x j) (x k)‖ := by
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hsj := hs j
    have hsk := hs k
    have hden : 0 < 1 - x j * x k := by
      nlinarith [h0 j, h0 k, h1 j, h1 k]
    have e : ‖discQuotient (x j) (x k)‖ = |x k - x j| / (1 - x j * x k) := by
      rw [discQuotient_ofReal, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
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
      (∏ j ∈ (Finset.range M).erase k, discQuotient (x j) z / discQuotient (x j) (x k)) *
      ((1 - (x k : ℂ) ^ 2) / (1 - x k * z)) ^ (m + 1)‖ ≤ Q * (1 / 8) ^ k := by
    intro k hk
    have hsk : 0 < 1 - x k := sub_pos.2 (h1 k)
    have hprod : ‖∏ j ∈ (Finset.range M).erase k, discQuotient (x j) z / discQuotient (x j) (x k)‖
        ≤ 7 / 3 := by
      have hlow := le_prod_norm_blaschke h0 h1 h (Finset.mem_range.1 hk)
      rw [norm_prod]
      simp only [norm_div]
      rw [Finset.prod_div_distrib, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlow)]
      have hup : ∏ j ∈ (Finset.range M).erase k, ‖discQuotient (x j) z‖ ≤ 1 := by
        refine Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
        have hxj : ‖(x j : ℂ)‖ < 1 := (Complex.norm_of_nonneg (h0 j).le).trans_lt (h1 j)
        exact (norm_discQuotient _ _).trans_le
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hxj).le
      linarith
    have hfac : ‖(1 - (x k : ℂ) ^ 2) / (1 - x k * z)‖ ≤ 2 * (1 - x k) / (1 - ‖z‖) := by
      have hx2 : (0 : ℝ) ≤ 1 - x k ^ 2 := by nlinarith [h0 k, h1 k]
      rw [norm_div, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg hx2, Complex.ofReal_one]
      exact div_le_div₀ (by linarith) (by nlinarith [h1 k]) hr
        (one_sub_norm_le_norm_one_sub_mul
          ((Complex.norm_of_nonneg (h0 k).le).trans_le (h1 k).le) z)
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
          mul_le_mul_of_nonneg_left (one_sub_le_pow_of_sparse h (h0 0).le k) hQ0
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
  unfold sparseSum
  simp only [discQuotient_ofReal]
  refine DifferentiableOn.fun_sum fun k _ ↦ DifferentiableOn.mul
    ((differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun j _ ↦ ?_))
    (((differentiableOn_const _).div (hb k) (hne k)).pow N)
  exact ((differentiableOn_id.sub (differentiableOn_const _)).div (hb j) (hne j)).div_const _

include h0 h1 h in
private lemma sparseSum_apply (ω : ℂ → ℂ) (N : ℕ) {M i : ℕ} (hi : i < M) :
    sparseSum x ω N M (x i) = ω (x i) := by
  have hinj := (strictMono_of_sparse h1 h).injective
  have hxi : ‖(x i : ℂ)‖ < 1 := (Complex.norm_of_nonneg (h0 i).le).trans_lt (h1 i)
  have hzero : discQuotient (x i) (x i) = 0 := by rw [discQuotient, sub_self, zero_div]
  have hne : ∀ j, j ≠ i → discQuotient (x j) (x i) ≠ 0 := fun j hj ↦ by
    rw [discQuotient_ofReal]
    exact div_ne_zero (sub_ne_zero.2 fun e ↦ hj (hinj (Complex.ofReal_injective e)).symm)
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
    exact mem_ball_zero_iff.2 ((Complex.norm_of_nonneg (h0 k).le).trans_lt (h1 k))
  refine Subset.antisymm (traceSpace_subset_growthSpace hmem) ?_
  rintro ω ⟨A, B, hA, -, hω⟩
  set m := ⌈B⌉₊
  have hω' : ∀ k, ‖ω (x k)‖ ≤ A * (1 / (1 - x k)) ^ m := by
    intro k
    have hxk : ‖(x k : ℂ)‖ = x k := Complex.norm_of_nonneg (h0 k).le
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

end HormanderTraces
