/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Spaces
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Interpolating sequences: uniform interpolation and summability

Lemma 4.1 of the paper, quoted there from Berenstein and Gay, *Complex Analysis and Special
Topics in Harmonic Analysis*, Lemma 2.2.6: interpolation is uniform
(`IsInterpolating.exists_const`, `lemma4_1_i`), and `∑ e^{-C p(γ)} < ∞` on an interpolating
sequence (`lemma4_1_ii`). Also: interpolating sequences are weakly separated, and subsets of them
are interpolating.

The open mapping theorem for (LF)-spaces is replaced by Baire's theorem in the Banach space of the
values and by Montel's theorem. The summability follows from the weak separation, by comparing the
sum with the integral of `(1 + |z|)^{-4}` over disjoint discs.

See `blueprint/M07_Interpolation.md`.
-/

open Metric Set Filter Topology

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Γ : Set ℂ} {p : ℂ → ℝ}

/-! ### Baire's argument -/

/-- The sets of Baire's argument: the `v ∈ ℓ^∞(Γ)` such that `v(γ) e^{B p(γ)}` is the trace of a
function `f` holomorphic in `Ω` with `|f| ≤ m e^{m p}`.
Adapted from `boundedTraces` in MR2500512, `BernsteinAlgebra/TheoremA.lean` (Apache-2.0). -/
private def boundedTraces (Ω : Set ℂ) (p : ℂ → ℝ) (Γ : Set ℂ) (B : ℝ) (m : ℕ) :
    Set (lp (fun _ : Γ ↦ ℂ) ⊤) :=
  {v | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ m * Real.exp (m * p z)) ∧
    ∀ γ : Γ, f γ = v γ * (Real.exp (B * p γ) : ℂ)}

/-- Under interpolation the sets `boundedTraces Ω p Γ B m` cover `ℓ^∞(Γ)`. -/
private lemma iUnion_boundedTraces (hp : IsHormanderWeight Ω p) (h : IsInterpolating Ω p Γ)
    {B : ℝ} (hB : 0 < B) :
    ⋃ m, boundedTraces Ω p Γ B m = univ := by
  refine eq_univ_of_forall fun v ↦ mem_iUnion.2 ?_
  set ω : ℂ → ℂ := Function.extend Subtype.val
    (fun γ : Γ ↦ v γ * (Real.exp (B * p γ) : ℂ)) 0
  have hext : ∀ γ : Γ, ω γ = v γ * (Real.exp (B * p γ) : ℂ) := fun γ ↦
    Subtype.val_injective.extend_apply _ _ γ
  have hmem : ω ∈ growthSpace p Γ := by
    refine ⟨‖v‖ + 1, B, by positivity, hB, fun z hz ↦ ?_⟩
    rw [hext ⟨z, hz⟩, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero v _).trans (by linarith)
  rw [← h] at hmem
  obtain ⟨f, ⟨hf, A, B', -, -, hb⟩, hv⟩ := hmem
  obtain ⟨m, hm⟩ := exists_nat_ge (max A B')
  have h1 : A ≤ m := (le_max_left _ _).trans hm
  have h2 : B' ≤ m := (le_max_right _ _).trans hm
  refine ⟨m, f, hf, fun z hz ↦ (hb z hz).trans ?_, fun γ ↦ (hv γ γ.property).trans (hext γ)⟩
  have := hp.nonneg z hz
  gcongr

/-- The sets `boundedTraces Ω p Γ B m` are closed (Montel's theorem). The weight is not assumed
continuous; it is only used that it is bounded on compact sets. -/
private lemma isClosed_boundedTraces (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (B : ℝ) (m : ℕ) :
    IsClosed (boundedTraces Ω p Γ B m) := by
  refine IsSeqClosed.isClosed fun v v₀ hv hlim ↦ ?_
  choose f hfd hfb hfv using hv
  have hloc : TauCeti.IsLocallyBoundedOn f Ω := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K hK hKc ↦ ?_
    obtain ⟨M, hM⟩ := hp.exists_le_of_isCompact hKc hK
    refine ⟨m * Real.exp (m * M), fun k z hz ↦ (hfb k z (hK hz)).trans ?_⟩
    have := hM z hz
    gcongr
  obtain ⟨φ, g, hφ, hg, hT⟩ := TauCeti.montel hp.isOpen hfd hloc
  refine ⟨g, hg, fun z hz ↦ ?_, fun γ ↦ ?_⟩
  · exact le_of_tendsto' (hT.tendsto_at hz).norm fun k ↦ hfb (φ k) z hz
  · have h1 : Tendsto (fun k ↦ v k γ) atTop (𝓝 (v₀ γ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hlim))
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (v k - v₀) γ
    have h2 : Tendsto (fun k ↦ f (φ k) γ) atTop (𝓝 (v₀ γ * (Real.exp (B * p γ) : ℂ))) :=
      ((h1.comp hφ.tendsto_atTop).mul_const _).congr fun k ↦ (hfv (φ k) γ).symm
    exact tendsto_nhds_unique (hT.tendsto_at (hΓ γ.property)) h2

/-! ### Lemma 4.1 -/

/-- Lemma 4.1 (i), with constants that are linear in the bound of the values: values with
`|ω| ≤ A e^{B p}` on an interpolating sequence `Γ` are interpolated by a holomorphic function `f`
with `|f| ≤ C A e^{B' p}` in `Ω`, where `C` and `B'` do not depend on `A` and `ω`. -/
theorem IsInterpolating.exists_const (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsInterpolating Ω p Γ) (B : ℝ) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ ω : ℂ → ℂ,
      (∀ z ∈ Γ, ‖ω z‖ ≤ A * Real.exp (B * p z)) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ C * A * Real.exp (B' * p z)) ∧
        ∀ z ∈ Γ, f z = ω z := by
  set B₁ := max B 1
  have hB₁pos : 0 < B₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨m, v₀, hv₀⟩ := nonempty_interior_of_iUnion_of_closed
    (isClosed_boundedTraces hp hΓ B₁) (iUnion_boundedTraces hp h hB₁pos)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v₀ hv₀
  replace hball : ball v₀ r ⊆ boundedTraces Ω p Γ B₁ m := hball.trans interior_subset
  refine ⟨4 * m / r + 1, m + 1, by positivity, by positivity, fun A hA ω hω ↦ ?_⟩
  rcases hA.eq_or_lt with rfl | hA
  · refine ⟨0, differentiableOn_const 0, fun z _ ↦ by simp, fun z hz ↦ ?_⟩
    have := hω z hz
    rw [zero_mul, norm_le_zero_iff] at this
    simp [this]
  set c : ℝ := r / (2 * A) with hc
  have hcpos : 0 < c := by positivity
  set w : Γ → ℂ := fun γ ↦ (c : ℂ) * ω γ * (Real.exp (-B₁ * p γ) : ℂ) with hw
  have hwb : ∀ γ : Γ, ‖w γ‖ ≤ r / 2 := fun γ ↦ by
    have h1 : ‖ω γ‖ ≤ A * Real.exp (B₁ * p γ) := by
      refine (hω γ γ.property).trans ?_
      have := hp.nonneg γ (hΓ γ.property)
      have : B ≤ B₁ := le_max_left _ _
      gcongr
    simp only [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc c * ‖ω γ‖ * Real.exp (-B₁ * p γ)
        ≤ c * (A * Real.exp (B₁ * p γ)) * Real.exp (-B₁ * p γ) := by gcongr
      _ = c * A := by
          rw [neg_mul, Real.exp_neg]
          field_simp
      _ = r / 2 := by rw [hc]; field_simp
  have hwm : Memℓp w ⊤ := memℓp_infty ⟨r / 2, by
    rintro _ ⟨γ, rfl⟩
    exact hwb γ⟩
  set δ : lp (fun _ : Γ ↦ ℂ) ⊤ := ⟨w, hwm⟩
  have hδn : ‖δ‖ ≤ r / 2 := lp.norm_le_of_forall_le (by positivity) hwb
  obtain ⟨g₁, hd₁, hb₁, hv₁⟩ : v₀ + δ ∈ boundedTraces Ω p Γ B₁ m := hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith)
  obtain ⟨g₂, hd₂, hb₂, hv₂⟩ : v₀ ∈ boundedTraces Ω p Γ B₁ m := hball (mem_ball_self hr)
  refine ⟨fun z ↦ (c : ℂ)⁻¹ * (g₁ z - g₂ z), (hd₁.sub hd₂).const_mul _, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · have hpz := hp.nonneg z hz
    have h1 : ‖g₁ z - g₂ z‖ ≤ 2 * (m * Real.exp (m * p z)) := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb₁ z hz) (hb₂ z hz))
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    calc c⁻¹ * ‖g₁ z - g₂ z‖ ≤ c⁻¹ * (2 * (m * Real.exp (m * p z))) := by gcongr
      _ = 4 * m / r * A * Real.exp (m * p z) := by rw [hc]; field_simp; ring
      _ ≤ (4 * m / r + 1) * A * Real.exp ((m + 1) * p z) := by gcongr <;> linarith
  · have hadd : (v₀ + δ) ⟨z, hz⟩ = v₀ ⟨z, hz⟩ + w ⟨z, hz⟩ := rfl
    have e1 := hv₁ ⟨z, hz⟩
    have e2 := hv₂ ⟨z, hz⟩
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcpos.ne'
    have hexp : (Real.exp (-B₁ * p z) : ℂ) * (Real.exp (B₁ * p z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    change (c : ℂ)⁻¹ * (g₁ z - g₂ z) = ω z
    rw [e1, e2, hadd, ← sub_mul, add_sub_cancel_left, inv_mul_eq_iff_eq_mul₀ hc0]
    simp only [hw]
    rw [mul_assoc, hexp, mul_one]

/-- In an interpolating sequence `Γ`, a value `y` at one point `α` and `0` at the other points are
interpolated by a holomorphic function, with constants that do not depend on `α` and `y`. -/
theorem IsInterpolating.exists_apply_eq (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsInterpolating Ω p Γ) (B : ℝ) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ α ∈ Γ, ∀ y : ℂ,
      ‖y‖ ≤ A * Real.exp (B * p α) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ C * A * Real.exp (B' * p z)) ∧
        f α = y ∧ ∀ x ∈ Γ, x ≠ α → f x = 0 := by
  classical
  obtain ⟨C, B', hC, hB', H⟩ := h.exists_const hp hΓ B
  refine ⟨C, B', hC, hB', fun A hA α hα y hy ↦ ?_⟩
  obtain ⟨f, hfd, hfb, hfv⟩ := H A hA (fun x ↦ if x = α then y else 0) fun x _ ↦ by
    by_cases hx : x = α
    · simpa [hx] using hy
    · simp only [ite_eq_right hx, norm_zero]
      positivity
  exact ⟨f, hfd, hfb, by simpa using hfv α hα, fun x hx hne ↦ by simpa [hne] using hfv x hx⟩

/-- **Lemma 4.1 (i)**: uniform interpolation. -/
theorem lemma4_1_i (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (h : IsInterpolating Ω p Γ)
    {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∃ A' B' : ℝ, 0 < A' ∧ 0 < B' ∧ ∀ ω : ℂ → ℂ,
      (∀ z ∈ Γ, ‖ω z‖ * Real.exp (-B * p z) ≤ A) →
      ∃ f ∈ hormanderAlgebra Ω p, (∀ z ∈ Ω, ‖f z‖ * Real.exp (-B' * p z) ≤ A') ∧
        ∀ z ∈ Γ, f z = ω z := by
  obtain ⟨C, B', hC, hB', H⟩ := h.exists_const hp hΓ B
  have key : ∀ x t M b : ℝ, x * Real.exp (-b * t) ≤ M ↔ x ≤ M * Real.exp (b * t) :=
    fun x t M b ↦ by rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine ⟨C * A, B', by positivity, hB', fun ω hω ↦ ?_⟩
  obtain ⟨f, hf, hb, hv⟩ := H A hA.le ω fun z hz ↦ (key _ _ _ _).1 (hω z hz)
  exact ⟨f, ⟨hf, C * A, B', by positivity, hB', hb⟩, fun z hz ↦ (key _ _ _ _).2 (hb z hz), hv⟩

/-- An interpolating sequence for `A_p` is weakly separated. The sequence is not assumed to be
discrete: the proof is the one indicated after Lemma 4.1, by interpolation of the indicator of one
point and a bound of its difference quotient. -/
theorem IsInterpolating.isWeaklySeparated (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsInterpolating Ω p Γ) : IsWeaklySeparated p Γ := by
  obtain ⟨C, B', hC, hB', H⟩ := h.exists_apply_eq hp hΓ 0
  obtain ⟨C₂, B₂, hC₂, hB₂, H₂⟩ := hp.exists_norm_dslope_le hB'.le
  obtain ⟨c, κ, D, E, hl⟩ := hp.exists_localControl
  have hB₂pos : 0 < B₂ := hB'.trans_le hB₂
  have hc := hl.c_pos
  set M := C₂ * C * Real.exp (B₂ * E) with hM
  have hMpos : 0 < M := by positivity
  refine isWeaklySeparated_of_le_norm_sub (ε := min c M⁻¹) (C := max κ (B₂ * (1 + D)))
    (lt_min hc (inv_pos.2 hMpos)) (lt_max_of_lt_left hl.κ_pos) fun z hz w hw hzw ↦ ?_
  have hpz := hp.nonneg z (hΓ hz)
  rw [norm_sub_rev]
  by_cases hnear : ‖w - z‖ ≤ c * Real.exp (-κ * p z)
  swap
  · refine le_trans ?_ (not_le.1 hnear).le
    rw [neg_mul, neg_mul]
    gcongr
    exacts [min_le_left _ _, le_max_left _ _]
  obtain ⟨f, hf, hb, hfz, hf0⟩ := H 1 zero_le_one z hz 1 (by simp)
  have hfw : f w = 0 := hf0 w hw hzw.symm
  have hds := H₂ (C * 1) (by positivity) f hf hb z (hΓ hz) w (hΓ hw)
  have hnorm : ‖dslope f z w‖ = ‖w - z‖⁻¹ := by
    rw [dslope_of_ne _ hzw.symm, slope_def_field, hfz, hfw, zero_sub, norm_div, norm_neg,
      norm_one, one_div]
  have hpw := hl.le z (hΓ hz) w hnear
  have hwz : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw.symm)
  have hmain : ‖w - z‖⁻¹ ≤ M * Real.exp (B₂ * (1 + D) * p z) := by
    rw [← hnorm]
    refine hds.trans ?_
    rw [mul_one, hM, mul_assoc (C₂ * C), ← Real.exp_add]
    gcongr
    calc B₂ * (p z + p w) ≤ B₂ * (p z + (D * p z + E)) := by gcongr
      _ = B₂ * E + B₂ * (1 + D) * p z := by ring
  have hinv := inv_anti₀ (inv_pos.2 hwz) hmain
  rw [inv_inv, mul_inv, ← Real.exp_neg] at hinv
  refine le_trans ?_ hinv
  rw [neg_mul]
  gcongr
  exacts [min_le_right _ _, le_max_right _ _]

/-- For a weakly separated sequence, `∑ e^{-C p(γ)} < ∞` for some `C > 0`. -/
theorem IsWeaklySeparated.exists_summable (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsWeaklySeparated p Γ) :
    ∃ C : ℝ, 0 < C ∧ Summable fun z : Γ ↦ Real.exp (-C * p z) := by
  obtain ⟨ε, C, hε, hC, hd⟩ := h
  obtain ⟨c, κ, D, E, hl⟩ := hp.exists_localControl
  obtain ⟨A₁, B₁, hA₁, hB₁, hG⟩ := hp.exists_one_add_norm_le
  have hD : 0 < D := lt_of_lt_of_le one_pos hl.one_le_D
  set ε' := min ε c
  set C' := max C κ
  have hε'pos : 0 < ε' := lt_min hε hl.c_pos
  have : 0 < C' := lt_max_of_lt_left hC
  set r : ℂ → ℝ := fun z ↦ ε' * Real.exp (-C' * p z) with hr
  set F : ℂ → ℝ := fun x ↦ (1 + ‖x‖) ^ (-4 : ℝ)
  have hFint : MeasureTheory.Integrable F :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ by positivity
  set c₀ : ℝ := Real.pi * ε' ^ 2 * (A₁ ^ (-4 : ℝ) * Real.exp (-4 * B₁ * E)) with hc₀
  have hc₀pos : 0 < c₀ := by
    have : 0 < A₁ := lt_of_lt_of_le one_pos hA₁
    positivity
  -- the integral on one disc
  have hone : ∀ z ∈ Γ, c₀ * Real.exp (-(2 * C' + 4 * B₁ * D) * p z) ≤
      ∫ x in ball z (r z), F x := fun z hz ↦ by
    have hpz := hp.nonneg z (hΓ hz)
    set m : ℝ := (A₁ * Real.exp (B₁ * (D * p z + E))) ^ (-4 : ℝ) with hm
    have hle : ∀ x ∈ ball z (r z), m ≤ F x := fun x hx ↦ by
      have hnear : ‖x - z‖ ≤ c * Real.exp (-κ * p z) := by
        rw [mem_ball, dist_eq_norm] at hx
        refine hx.le.trans (mul_le_mul (min_le_right _ _) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le hl.c_pos.le)
        exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) hpz
      have hxΩ := hl.mem z (hΓ hz) x hnear
      have hpx := hl.le z (hΓ hz) x hnear
      have h1 : 1 + ‖x‖ ≤ A₁ * Real.exp (B₁ * (D * p z + E)) := by
        refine (hG x hxΩ).trans ?_
        gcongr
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    have hvol : (MeasureTheory.volume (ball z (r z))).toReal = Real.pi * r z ^ 2 := by
      have : 0 ≤ r z := by positivity
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal this, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
    have hint := MeasureTheory.setIntegral_ge_of_const_le_real (c := m) (measurableSet_ball)
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)).ne hle hFint.integrableOn
    rw [MeasureTheory.measureReal_def, hvol] at hint
    refine le_trans (le_of_eq ?_) hint
    have h4 : Real.exp (B₁ * (D * p z + E)) ^ (-4 : ℝ) =
        Real.exp (-4 * B₁ * E) * Real.exp (-4 * B₁ * D * p z) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-C' * p z) ^ 2 = Real.exp (-2 * C' * p z) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (-(2 * C' + 4 * B₁ * D) * p z) =
        Real.exp (-2 * C' * p z) * Real.exp (-4 * B₁ * D * p z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hA0 : 0 ≤ A₁ := zero_le_one.trans hA₁
    rw [hm, Real.mul_rpow hA0 (Real.exp_pos _).le, h4, h3, hc₀]
    simp only [hr, mul_pow, h2]
    ring
  refine ⟨2 * C' + 4 * B₁ * D, by positivity, summable_of_sum_le
    (c := (∫ x, F x) / c₀) (fun z ↦ (Real.exp_pos _).le) fun s ↦ ?_⟩
  have hdisj : (s : Set Γ).Pairwise
      (Function.onFun Disjoint fun z : Γ ↦ ball (z : ℂ) (r z)) := fun z _ w _ hzw ↦ by
    have hsub : ∀ x ∈ Γ, ball x (r x) ⊆ ball x (ε * Real.exp (-C * p x)) := fun x hx ↦ by
      have := hp.nonneg x (hΓ hx)
      refine ball_subset_ball ?_
      simp only [hr, neg_mul]
      gcongr
      exacts [min_le_left _ _, le_max_left _ _]
    exact (hd z.property w.property (Subtype.coe_injective.ne hzw)).mono
      (hsub z z.property) (hsub w w.property)
  have hsum := MeasureTheory.integral_biUnion_finset (μ := MeasureTheory.volume) (f := F) s
    (fun z _ ↦ measurableSet_ball) hdisj (fun z _ ↦ hFint.integrableOn)
  rw [le_div_iff₀' hc₀pos, Finset.mul_sum]
  calc ∑ z ∈ s, c₀ * Real.exp (-(2 * C' + 4 * B₁ * D) * p z)
      ≤ ∑ z ∈ s, ∫ x in ball (z : ℂ) (r z), F x := Finset.sum_le_sum fun z _ ↦ hone z z.property
    _ = ∫ x in ⋃ z ∈ s, ball (z : ℂ) (r z), F x := hsum.symm
    _ ≤ ∫ x, F x :=
        MeasureTheory.setIntegral_le_integral hFint (Filter.Eventually.of_forall hF0)

/-- **Lemma 4.1 (ii)**: for an interpolating sequence `Γ`, `∑ e^{-C p(γ)} < ∞` for some `C > 0`. -/
theorem lemma4_1_ii (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (h : IsInterpolating Ω p Γ) :
    ∃ C : ℝ, 0 < C ∧ Summable fun z : Γ ↦ Real.exp (-C * p z) :=
  (h.isWeaklySeparated hp hΓ).exists_summable hp hΓ

/-- A subset of an interpolating sequence for `A_p` is an interpolating sequence for `A_p`. -/
theorem IsInterpolating.mono {Γ' : Set ℂ} (h : IsInterpolating Ω p Γ) (hΓ : Γ' ⊆ Γ) :
    IsInterpolating Ω p Γ' := by
  refine Subset.antisymm ?_ ?_
  · rintro ω ⟨f, hf, hv⟩
    have : f ∈ growthSpace p Γ := h ▸ (⟨f, hf, fun _ _ ↦ rfl⟩ : f ∈ traceSpace Ω p Γ)
    obtain ⟨A, B, hA, hB, hb⟩ := this
    exact ⟨A, B, hA, hB, fun z hz ↦ hv z hz ▸ hb z (hΓ hz)⟩
  · rintro ω ⟨A, B, hA, hB, hb⟩
    have : Γ'.indicator ω ∈ traceSpace Ω p Γ := by
      rw [h]
      refine ⟨A, B, hA, hB, fun z _ ↦ ?_⟩
      by_cases hz : z ∈ Γ'
      · rw [indicator_of_mem hz]
        exact hb z hz
      · rw [indicator_of_notMem hz, norm_zero]
        positivity
    obtain ⟨f, hf, hv⟩ := this
    exact ⟨f, hf, fun z hz ↦ (hv z (hΓ hz)).trans (indicator_of_mem hz ω)⟩

end HormanderTraces
