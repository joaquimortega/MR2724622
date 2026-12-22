/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Defs

/-!
# Algebra of the divided differences

Lagrange's formula for the divided differences with different nodes, their invariance under
permutations of the nodes, the relation with the difference quotient `dslope`, and Newton's
interpolation formula.

See `blueprint/M02_DivDiff.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {ω ω' : ℂ → ℂ} {n : ℕ}

/-- Divided differences only depend on the values at the nodes. -/
theorem divDiff_congr {v : Fin (n + 1) → ℂ} (h : ∀ i, ω (v i) = ω' (v i)) :
    divDiff ω n v = divDiff ω' n v := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    simp only [divDiff]
    rw [ih fun i ↦ h i.succ, ih fun i ↦ h i.castSucc]

/-- The product over the other nodes, for a node of the tail. -/
private lemma prod_erase_succ (v : Fin (n + 2) → ℂ) (i : Fin (n + 1)) :
    ∏ j ∈ Finset.univ.erase i.succ, (v i.succ - v j) =
      (v i.succ - v 0) * ∏ j ∈ Finset.univ.erase i, (v i.succ - v j.succ) := by
  have h1 : ∀ {m : ℕ} (f : Fin m → ℂ) (k : Fin m),
      ∏ j ∈ Finset.univ.erase k, f j = ∏ j, if j = k then 1 else f j := by
    intro m f k
    rw [← Finset.prod_erase (f := fun j ↦ if j = k then 1 else f j) (a := k) Finset.univ
      (ite_eq_left rfl)]
    exact Finset.prod_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  rw [h1, h1, Fin.prod_univ_succ, ite_eq_right (Fin.succ_ne_zero i).symm]
  simp only [Fin.succ_inj]

/-- The product over the other nodes, for a node of the initial segment. -/
private lemma prod_erase_castSucc (v : Fin (n + 2) → ℂ) (i : Fin (n + 1)) :
    ∏ j ∈ Finset.univ.erase i.castSucc, (v i.castSucc - v j) =
      (∏ j ∈ Finset.univ.erase i, (v i.castSucc - v j.castSucc)) *
        (v i.castSucc - v (Fin.last (n + 1))) := by
  have h1 : ∀ {m : ℕ} (f : Fin m → ℂ) (k : Fin m),
      ∏ j ∈ Finset.univ.erase k, f j = ∏ j, if j = k then 1 else f j := by
    intro m f k
    rw [← Finset.prod_erase (f := fun j ↦ if j = k then 1 else f j) (a := k) Finset.univ
      (ite_eq_left rfl)]
    exact Finset.prod_congr rfl fun j hj ↦ (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  rw [h1, h1, Fin.prod_univ_castSucc, ite_eq_right (Fin.castSucc_lt_last i).ne']
  simp only [Fin.castSucc_inj]

/-- **Lagrange's formula** for the divided differences. -/
theorem divDiff_eq_sum {v : Fin (n + 1) → ℂ} (hv : Function.Injective v) :
    divDiff ω n v = ∑ i, ω (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
  induction n with
  | zero => simp [divDiff, Finset.univ_unique]
  | succ n ih =>
    set d : Fin (n + 2) → ℂ := fun k ↦ ∏ j ∈ Finset.univ.erase k, (v k - v j) with hd
    have h1 : divDiff ω n (fun i ↦ v i.succ) = ∑ k, ω (v k) * (v k - v 0) / d k := by
      rw [ih (v := fun i ↦ v i.succ) (hv.comp (Fin.succ_injective _))]
      conv_rhs => rw [Fin.sum_univ_succ, sub_self, mul_zero, zero_div, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hd]
      rw [prod_erase_succ, mul_comm (ω _), mul_div_mul_left]
      exact sub_ne_zero.2 (hv.ne (Fin.succ_ne_zero i))
    have h2 : divDiff ω n (fun i ↦ v i.castSucc) =
        ∑ k, ω (v k) * (v k - v (Fin.last (n + 1))) / d k := by
      rw [ih (v := fun i ↦ v i.castSucc) (hv.comp (Fin.castSucc_injective _))]
      conv_rhs => rw [Fin.sum_univ_castSucc, sub_self, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hd]
      rw [prod_erase_castSucc, mul_div_mul_right]
      exact sub_ne_zero.2 (hv.ne (Fin.castSucc_lt_last i).ne)
    have h3 : v (Fin.last (n + 1)) - v 0 ≠ 0 := sub_ne_zero.2 (hv.ne Fin.last_pos.ne')
    rw [divDiff, h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = ω (v k) / d k
    rw [← sub_div, ← mul_sub, sub_sub_sub_cancel_left, mul_div_right_comm,
      mul_div_cancel_right₀ _ h3]

/-- The divided differences are invariant by permutation of the nodes. -/
theorem divDiff_comp_perm {v : Fin (n + 1) → ℂ} (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin (n + 1))) : divDiff ω n (v ∘ σ) = divDiff ω n v := by
  rw [divDiff_eq_sum (v := v ∘ σ) (hv.comp σ.injective), divDiff_eq_sum hv]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  exact Finset.prod_equiv σ (by simp) (by simp)

/-- The divided differences of order at least one vanish on the constants. -/
theorem divDiff_succ_eq_zero {v : Fin (n + 2) → ℂ} {c : ℂ} (h : ∀ i, ω (v i) = c) :
    divDiff ω (n + 1) v = 0 := by
  induction n with
  | zero => simp [divDiff, h]
  | succ n ih =>
    rw [divDiff, ih fun i ↦ h i.succ, ih fun i ↦ h i.castSucc, sub_self, zero_div]

/-- The divided differences of a sequence that vanishes at all the nodes but one. -/
theorem divDiff_eq_of_eq_zero {v : Fin (n + 1) → ℂ} (hv : Function.Injective v)
    (k : Fin (n + 1)) (h : ∀ i, i ≠ k → ω (v i) = 0) :
    divDiff ω n v = ω (v k) / ∏ j ∈ Finset.univ.erase k, (v k - v j) := by
  rw [divDiff_eq_sum hv]
  exact Finset.sum_eq_single k (fun i _ hi ↦ by rw [h i hi, zero_div])
    fun hk ↦ absurd (Finset.mem_univ k) hk

/-- The divided differences of order `n + 1` of `ω`, with first node `a`, are those of order `n` of
the difference quotient of `ω` at `a`. -/
theorem divDiff_cons {a : ℂ} {v : Fin (n + 1) → ℂ}
    (hv : Function.Injective (Fin.cons a v : Fin (n + 2) → ℂ)) :
    divDiff ω (n + 1) (Fin.cons a v) = divDiff (dslope ω a) n v := by
  obtain ⟨ha, hv'⟩ := Fin.cons_injective_iff.1 hv
  have hne : ∀ i, v i - a ≠ 0 := fun i ↦ sub_ne_zero.2 fun h ↦ ha ⟨i, h⟩
  set e : Fin (n + 1) → ℂ := fun i ↦ ∏ j ∈ Finset.univ.erase i, (v i - v j) with he
  have key : ∀ g : ℂ → ℂ, divDiff g (n + 1) (Fin.cons a v) =
      g a / ∏ j, (a - v j) + ∑ i, g (v i) / ((v i - a) * e i) := by
    intro g
    rw [divDiff_eq_sum hv, Fin.sum_univ_succ]
    congr 1
    · have : Finset.univ.erase (0 : Fin (n + 2)) = Finset.univ.map (Fin.succEmb (n + 1)) := by
        ext j
        simp [Fin.exists_succ_eq]
      rw [this, Finset.prod_map]
      simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prod_erase_succ]
      simp [he]
  have one := key fun _ ↦ 1
  rw [divDiff_succ_eq_zero (c := 1) fun _ ↦ rfl] at one
  have h0 : ω a / ∏ j, (a - v j) = -∑ i, ω a / ((v i - a) * e i) := by
    rw [div_eq_mul_one_div, eq_neg_of_add_eq_zero_left one.symm, mul_neg, Finset.mul_sum]
    simp only [mul_one_div]
  rw [key, h0, divDiff_eq_sum hv', neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : v i ≠ a := sub_ne_zero.1 (hne i)
  rw [dslope_of_ne _ hi, slope_def_field, div_div, sub_div]

/-- The Newton polynomial
`Δ⁰ω(α₀) + Δ¹ω(α₀, α₁)(z - α₀) + ⋯ + Δⁿω(α₀, …, αₙ)(z - α₀)⋯(z - αₙ₋₁)`. -/
def newtonPoly (ω : ℂ → ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ → ℂ
  | 0, v, _ => ω (v 0)
  | n + 1, v, z => newtonPoly ω n (fun i ↦ v i.castSucc) z +
      divDiff ω (n + 1) v * ∏ i : Fin (n + 1), (z - v i.castSucc)

/-- The error formula of Newton's interpolation. -/
private lemma eq_newtonPoly_add {v : Fin (n + 1) → ℂ} (hv : Function.Injective v) {z : ℂ}
    (hz : z ∉ Set.range v) :
    ω z = newtonPoly ω n v z +
      divDiff ω (n + 1) (Fin.snoc v z) * ∏ i, (z - v i) := by
  induction n with
  | zero =>
    have h0 : z - v 0 ≠ 0 := sub_ne_zero.2 fun h ↦ hz ⟨0, h.symm⟩
    have h1 : (Fin.snoc v z : Fin 2 → ℂ) 0 = v 0 := Fin.snoc_castSucc (α := fun _ ↦ ℂ) z v 0
    have h2 : (Fin.snoc v z : Fin 2 → ℂ) 1 = z := Fin.snoc_last (α := fun _ ↦ ℂ) z v
    simp [newtonPoly, divDiff, h1, h2, div_mul_cancel₀ _ h0]
  | succ n ih =>
    set v' : Fin (n + 1) → ℂ := fun i ↦ v i.castSucc with hv'
    have hv'i : Function.Injective v' := hv.comp (Fin.castSucc_injective _)
    have hz' : z ∉ Set.range v' := fun ⟨i, hi⟩ ↦ hz ⟨i.castSucc, hi⟩
    set w : Fin (n + 3) → ℂ := Fin.snoc v z with hw
    have hwi : Function.Injective w := Fin.snoc_injective_iff.2 ⟨hv, hz⟩
    set f : Fin (n + 3) → Fin (n + 3) := Fin.cons (Fin.last (n + 1)).castSucc
      (Fin.snoc (fun i : Fin (n + 1) ↦ i.castSucc.castSucc) (Fin.last (n + 2))) with hf
    set u : Fin (n + 3) → ℂ := Fin.cons (v (Fin.last (n + 1))) (Fin.snoc v' z) with hu
    have huw : u = w ∘ f := by
      rw [hf, Fin.comp_cons, Fin.comp_snoc, hu, hw]
      simp [Function.comp_def, hv']
    have hui : Function.Injective u := by
      refine Fin.cons_injective_iff.2 ⟨?_, Fin.snoc_injective_iff.2 ⟨hv'i, hz'⟩⟩
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hi
        exact hz ⟨_, hi.symm⟩
      | cast i =>
        rw [Fin.snoc_castSucc] at hi
        exact (Fin.castSucc_lt_last i).ne (hv hi)
    have hfi : Function.Injective f := Function.Injective.of_comp (f := w) (huw ▸ hui)
    have huw' : divDiff ω (n + 2) u = divDiff ω (n + 2) w := by
      rw [huw]
      exact divDiff_comp_perm hwi (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi))
    have htail : (fun i : Fin (n + 2) ↦ u i.succ) = Fin.snoc v' z := by
      simp [hu]
    have hinit : divDiff ω (n + 1) (fun i ↦ u i.castSucc) = divDiff ω (n + 1) v := by
      have : (fun i : Fin (n + 2) ↦ u i.castSucc) = v ∘ (finRotate (n + 2)).symm := by
        funext i
        induction i using Fin.cases with
        | zero =>
          have : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) := by
            rw [Equiv.symm_apply_eq, finRotate_last]
          simp [hu, this]
        | succ i =>
          have : (finRotate (n + 2)).symm i.succ = i.castSucc := by
            rw [Equiv.symm_apply_eq]
            refine Fin.ext ?_
            rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
            simp
          rw [Function.comp_apply, this, hu, ← Fin.succ_castSucc, Fin.cons_succ,
            Fin.snoc_castSucc]
      rw [this, divDiff_comp_perm hv]
    have hlast : u (Fin.last (n + 2)) = z := by
      change (Fin.cons (α := fun _ ↦ ℂ) _ (Fin.snoc v' z) (Fin.last (n + 1)).succ) = z
      rw [Fin.cons_succ, Fin.snoc_last]
    have h0 : u 0 = v (Fin.last (n + 1)) := by simp [hu]
    have hne : z - v (Fin.last (n + 1)) ≠ 0 := sub_ne_zero.2 fun h ↦ hz ⟨_, h.symm⟩
    have hrec : divDiff ω (n + 2) w * (z - v (Fin.last (n + 1))) =
        divDiff ω (n + 1) (Fin.snoc v' z) - divDiff ω (n + 1) v := by
      rw [← huw', divDiff, htail, hinit, hlast, h0, div_mul_cancel₀ _ hne]
    rw [ih hv'i hz', newtonPoly, Fin.prod_univ_castSucc (n := n + 1)]
    linear_combination (-∏ i, (z - v' i)) * hrec

/-- The Newton polynomial interpolates the values of `ω` at the nodes. -/
theorem newtonPoly_apply {v : Fin (n + 1) → ℂ} (hv : Function.Injective v) (i : Fin (n + 1)) :
    newtonPoly ω n v (v i) = ω (v i) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [newtonPoly]
  | succ n ih =>
    have hv' : Function.Injective fun i : Fin (n + 1) ↦ v i.castSucc :=
      hv.comp (Fin.castSucc_injective _)
    rw [newtonPoly]
    induction i using Fin.lastCases with
    | last =>
      have hz : v (Fin.last (n + 1)) ∉ Set.range fun i : Fin (n + 1) ↦ v i.castSucc :=
        fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne (hv hi)
      have hsnoc : (Fin.snoc (fun i : Fin (n + 1) ↦ v i.castSucc) (v (Fin.last (n + 1))) :
          Fin (n + 2) → ℂ) = v := Fin.snoc_init_self v
      have := eq_newtonPoly_add (ω := ω) hv' hz
      rw [hsnoc] at this
      exact this.symm
    | cast j =>
      rw [ih hv' j, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, add_zero]

/-- The Newton polynomial is entire. -/
theorem differentiable_newtonPoly (ω : ℂ → ℂ) (n : ℕ) (v : Fin (n + 1) → ℂ) :
    Differentiable ℂ (newtonPoly ω n v) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    have := ih fun i ↦ v i.castSucc
    change Differentiable ℂ fun z ↦ newtonPoly ω n (fun i ↦ v i.castSucc) z +
      divDiff ω (n + 1) v * ∏ i : Fin (n + 1), (z - v i.castSucc)
    fun_prop

end HormanderTraces
