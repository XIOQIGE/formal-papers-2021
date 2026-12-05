module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay V. Proskurin, "On Separation
   between the Degree of a Boolean Function and the Block Sensitivity", arXiv:2101.08600,
   https://arxiv.org/abs/2101.08600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Standing definitions and elementary lemmas for arXiv:2101.08600

This module defines the standing objects and helper lemmas used across the formalization of
Nikolay V. Proskurin, *On Separation between the Degree of a Boolean Function and the Block
Sensitivity* (`arXiv:2101.08600`), built directly on the canonical Boolean-function and
query-complexity carriers of `Cslib` and `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2101_08600.IsFullySensitiveAtZero`: a Boolean function `f` with `f(0) = 0` and
  `s(f, 0) = n`.
* `Papers.arxiv_2101_08600.intervalSupNorm` and `Papers.arxiv_2101_08600.polySupNorm`: the
  supremum norm `sup_{x ∈ [a, b]} |p(x)|` and its specialization `‖p‖ = sup_{x ∈ [-1, 1]} |p(x)|`.
* `Papers.arxiv_2101_08600.symmetrization`: the permutation average
  `(1 / n!) ∑_{π ∈ S_n} p(x ∘ π)` of a real function on `{0, 1}ⁿ`.
* `Papers.arxiv_2101_08600.binomialBasisPoly`: the falling-factorial polynomial `X (X - 1) ⋯
  (X - k + 1) / k!`.
* `Papers.arxiv_2101_08600.naeFunction` and `Papers.arxiv_2101_08600.notAllEqualFunction`:
  the all-equal function (defined as `NAE_n` in Section 4.2 of the paper) and its negation.
* `Papers.arxiv_2101_08600.symExamplePoly`: the unique degree-4 symmetrization polynomial
  `p̃(x) = -x⁴/144 + 5x³/36 - 125x²/144 + 125x/72` on 10 variables from Section 5.

## Main results

* `Papers.arxiv_2101_08600.symmetrization_eq_layerAverage`: permutation averaging coincides with
  `Cslib.BitString.layerAverage`.
* `Papers.arxiv_2101_08600.exists_binomialBasis_repr`: unique binomial-basis expansion for real
  polynomials of degree at most `d`.
* `Papers.arxiv_2101_08600.exists_iterate_derivative_eq_zero`: iterated Rolle's theorem for real
  polynomials.
* `Papers.arxiv_2101_08600.isFullySensitiveAtZero_threshold_one`: non-degenerate witness for
  `IsFullySensitiveAtZero`.
-/

public section

namespace Papers.arxiv_2101_08600

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Polynomial

/-! ### Full sensitivity at zero -/

/-- A Boolean function `f : {0, 1}ⁿ → {0, 1}` is fully sensitive at `0` if `f(0ⁿ) = 0` and
`s(f, 0ⁿ) = n`. -/
@[expose] public def IsFullySensitiveAtZero {n : ℕ} (f : BooleanFunction n) : Prop :=
  f (fun _ ↦ false) = false ∧ sensitivityAt f (fun _ ↦ false) = n

/-- If `f` is fully sensitive at `0`, then `f` evaluates to `true` on every input of Hamming
weight `1`. -/
theorem IsFullySensitiveAtZero.eval_of_weight_eq_one {n : ℕ} {f : BooleanFunction n}
    (hf : IsFullySensitiveAtZero f) {x : BitString n} (hx : weight x = 1) : f x = true := by
  classical
  have hcard : #(sensitiveCoords f (fun _ ↦ false)) = #(@univ (Fin n) _) :=
    hf.2.trans (by simp)
  have hall : ∀ i : Fin n, IsSensitiveCoord f (fun _ ↦ false) i := by
    have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro i
    have hi : i ∈ sensitiveCoords f (fun _ ↦ false) := heq.symm ▸ mem_univ i
    exact mem_sensitiveCoords.mp hi
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hx
  have hx_eq : x = Function.update (fun _ : Fin n ↦ false) i (!(false)) := by
    funext j
    have hj : x j = true ↔ j = i := by
      have := Finset.ext_iff.mp hi j
      simpa using this
    by_cases hji : j = i
    · subst hji
      simp [hj.mpr rfl]
    · have hxf : x j = false := Bool.eq_false_iff.mpr (mt hj.mp hji)
      simp [hji, hxf]
  rw [hx_eq]
  have hne : f (Function.update (fun _ : Fin n ↦ false) i (!(false))) ≠ f (fun _ ↦ false) := hall i
  rw [hf.1] at hne
  exact Bool.eq_true_of_not_eq_false hne

/-- The disjunction `OR_n` (`threshold n 1`) is fully sensitive at `0` for every `n : ℕ`. -/
theorem isFullySensitiveAtZero_threshold_one (n : ℕ) :
    IsFullySensitiveAtZero (threshold n 1) := by
  classical
  have h0 : threshold n 1 (fun _ : Fin n ↦ false) = false := by
    have hw : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
    simp [threshold, hw]
  refine ⟨h0, le_antisymm (sensitivityAt_le_card _ _) ?_⟩
  have hge := card_le_sensitivityAt (f := threshold n 1) (x := fun _ ↦ false) (S := univ)
    fun i _ ↦ by
    change threshold n 1 (Function.update (fun _ : Fin n ↦ false) i (!(false))) ≠
      threshold n 1 (fun _ ↦ false)
    have hw : weight (Function.update (fun _ : Fin n ↦ false) i true) = 1 := by
      have : ({j : Fin n | Function.update (fun _ : Fin n ↦ false) i true j = true} :
          Finset (Fin n)) = {i} := by
        ext j
        by_cases hji : j = i <;> simp [hji]
      simp [weight, this]
    rw [h0]
    simp [threshold, hw]
  simpa [card_univ] using hge

/-! ### Supremum norms of real polynomials on closed intervals -/

/-- The supremum norm `sup_{x ∈ [a, b]} |p(x)|` of a real polynomial on `[a, b]`. -/
@[expose] public noncomputable def intervalSupNorm (p : ℝ[X]) (a b : ℝ) : ℝ :=
  sSup ((fun x ↦ |p.eval x|) '' Set.Icc a b)

/-- The supremum norm `‖p‖ = sup_{x ∈ [-1, 1]} |p(x)|` of a real polynomial on `[-1, 1]`. -/
@[expose] public noncomputable def polySupNorm (p : ℝ[X]) : ℝ :=
  intervalSupNorm p (-1) 1

theorem polySupNorm_eq_intervalSupNorm (p : ℝ[X]) :
    polySupNorm p = intervalSupNorm p (-1) 1 := rfl

private theorem isCompact_abs_eval_image (p : ℝ[X]) (a b : ℝ) :
    IsCompact ((fun x ↦ |p.eval x|) '' Set.Icc a b) :=
  isCompact_Icc.image (continuous_abs.comp p.continuous)

private theorem bddAbove_abs_eval_image (p : ℝ[X]) (a b : ℝ) :
    BddAbove ((fun x ↦ |p.eval x|) '' Set.Icc a b) :=
  (isCompact_abs_eval_image p a b).bddAbove

theorem abs_eval_le_intervalSupNorm (p : ℝ[X]) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |p.eval x| ≤ intervalSupNorm p a b :=
  le_csSup (bddAbove_abs_eval_image p a b) ⟨x, hx, rfl⟩

theorem intervalSupNorm_le (p : ℝ[X]) {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) : intervalSupNorm p a b ≤ M :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

theorem intervalSupNorm_nonneg (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ intervalSupNorm p a b :=
  (abs_nonneg _).trans (abs_eval_le_intervalSupNorm p (Set.left_mem_Icc.mpr hab))

theorem exists_mem_Icc_abs_eval_eq_intervalSupNorm (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, |p.eval x| = intervalSupNorm p a b := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (continuous_abs.comp p.continuous).continuousOn
  refine ⟨x, hx, le_antisymm (abs_eval_le_intervalSupNorm p hx) ?_⟩
  exact intervalSupNorm_le p hab fun y hy ↦ hmax hy

theorem abs_eval_le_polySupNorm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ polySupNorm p :=
  abs_eval_le_intervalSupNorm p hx

theorem polySupNorm_le (p : ℝ[X]) {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ M) :
    polySupNorm p ≤ M :=
  intervalSupNorm_le p (by norm_num) hM

theorem polySupNorm_nonneg (p : ℝ[X]) : 0 ≤ polySupNorm p :=
  intervalSupNorm_nonneg p (by norm_num)

theorem exists_mem_Icc_abs_eval_eq_polySupNorm (p : ℝ[X]) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| = polySupNorm p :=
  exists_mem_Icc_abs_eval_eq_intervalSupNorm p (by norm_num)

/-! ### Permutation symmetrization -/

/-- The symmetrization `p^{sym}(x) = (1 / n!) ∑_{π ∈ S_n} p(x ∘ π)` of a function on `{0, 1}ⁿ`. -/
@[expose] public noncomputable def symmetrization {n : ℕ} (p : BitString n → ℝ)
    (x : BitString n) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), p (fun i ↦ x (π i))

/-- Permuting coordinates preserves Hamming weight. -/
private theorem weight_comp_perm {n : ℕ} (x : BitString n) (π : Equiv.Perm (Fin n)) :
    weight (fun i ↦ x (π i)) = weight x := by
  classical
  simp only [weight]
  refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, ?_, π.apply_symm_apply j⟩)
  · simpa using hi
  · simpa using hj

/-- The number of permutations mapping `x` to `y` equals `(weight x)! * (n - weight x)!` whenever
`weight y = weight x`. -/
private theorem card_perm_comp_eq {n : ℕ} {x y : BitString n} (hxy : weight y = weight x) :
    #{π : Equiv.Perm (Fin n) | (fun i ↦ x (π i)) = y} =
      (weight x).factorial * (n - weight x).factorial := by
  classical
  set Sx : Finset (Fin n) := univ.filter (fun i ↦ x i = true)
  set Sy : Finset (Fin n) := univ.filter (fun i ↦ y i = true)
  set Ty : Finset (Fin n) := univ.filter (fun i ↦ y i = false)
  set Tx : Finset (Fin n) := univ.filter (fun i ↦ x i = false)
  have hcardS : #Sy = #Sx := hxy
  have hTy_compl : Ty = Syᶜ := by ext i; simp [Ty, Sy]
  have hTx_compl : Tx = Sxᶜ := by ext i; simp [Tx, Sx]
  have hcardT : #Ty = #Tx := by rw [hTy_compl, hTx_compl, card_compl, card_compl, hcardS]
  let F : Finset (Equiv.Perm (Fin n)) := univ.filter fun π ↦ (fun i ↦ x (π i)) = y
  have hmem_iff (π : Equiv.Perm (Fin n)) :
      π ∈ F ↔ (∀ i ∈ Sy, π i ∈ Sx) ∧ (∀ i ∈ Ty, π i ∈ Tx) := by
    simp only [F, Sy, Sx, Ty, Tx, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i hi ↦ (congrFun h i).trans hi, fun i hi ↦ (congrFun h i).trans hi⟩
    · intro ⟨h1, h2⟩
      funext i
      cases hyi : y i
      · exact h2 i hyi
      · exact h1 i hyi
  let toPair : {π : Equiv.Perm (Fin n) // π ∈ F} → (Sy ≃ Sx) × (Ty ≃ Tx) :=
    fun ⟨π, hπ⟩ ↦
      let ⟨h1, h2⟩ := (hmem_iff π).mp hπ
      have h1' : ∀ j ∈ Sx, π.symm j ∈ Sy := fun j hj ↦ by
        have h := congrFun (mem_filter.mp hπ).2 (π.symm j)
        simp only [Equiv.apply_symm_apply] at h
        simpa [Sy, Sx] using h.symm.trans (mem_filter.mp hj).2
      have h2' : ∀ j ∈ Tx, π.symm j ∈ Ty := fun j hj ↦ by
        have h := congrFun (mem_filter.mp hπ).2 (π.symm j)
        simp only [Equiv.apply_symm_apply] at h
        simpa [Ty, Tx] using h.symm.trans (mem_filter.mp hj).2
      (⟨fun a ↦ ⟨π a.1, h1 a.1 a.2⟩, fun b ↦ ⟨π.symm b.1, h1' b.1 b.2⟩,
        fun a ↦ Subtype.ext (π.symm_apply_apply a.1),
        fun b ↦ Subtype.ext (π.apply_symm_apply b.1)⟩,
       ⟨fun a ↦ ⟨π a.1, h2 a.1 a.2⟩, fun b ↦ ⟨π.symm b.1, h2' b.1 b.2⟩,
        fun a ↦ Subtype.ext (π.symm_apply_apply a.1),
        fun b ↦ Subtype.ext (π.apply_symm_apply b.1)⟩)
  let fromPair : (Sy ≃ Sx) × (Ty ≃ Tx) → {π : Equiv.Perm (Fin n) // π ∈ F} :=
    fun ⟨e1, e2⟩ ↦
      let f : Fin n → Fin n := fun i ↦
        if h : i ∈ Sy then (e1 ⟨i, h⟩).1 else (e2 ⟨i, by
          simp only [Ty, mem_filter, mem_univ, true_and]
          simp only [Sy, mem_filter, mem_univ, true_and] at h
          exact Bool.eq_false_iff.mpr h⟩).1
      let g : Fin n → Fin n := fun j ↦
        if h : j ∈ Sx then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, by
          simp only [Tx, mem_filter, mem_univ, true_and]
          simp only [Sx, mem_filter, mem_univ, true_and] at h
          exact Bool.eq_false_iff.mpr h⟩).1
      have hfg : Function.LeftInverse g f := fun i ↦ by
        by_cases h : i ∈ Sy
        · have hmem : (e1 ⟨i, h⟩).1 ∈ Sx := (e1 ⟨i, h⟩).2
          simp [f, g, h, hmem]
        · have hti : i ∈ Ty := by
            simp only [Ty, mem_filter, mem_univ, true_and]
            simp only [Sy, mem_filter, mem_univ, true_and] at h
            exact Bool.eq_false_iff.mpr h
          have hmem : (e2 ⟨i, hti⟩).1 ∉ Sx := by
            have htx := (e2 ⟨i, hti⟩).2
            simp only [Tx, mem_filter, mem_univ, true_and] at htx
            simp [Sx, htx]
          simp [f, g, h, hmem]
      have hgf : Function.RightInverse g f := fun j ↦ by
        by_cases h : j ∈ Sx
        · have hmem : (e1.symm ⟨j, h⟩).1 ∈ Sy := (e1.symm ⟨j, h⟩).2
          simp [f, g, h, hmem]
        · have htj : j ∈ Tx := by
            simp only [Tx, mem_filter, mem_univ, true_and]
            simp only [Sx, mem_filter, mem_univ, true_and] at h
            exact Bool.eq_false_iff.mpr h
          have hmem : (e2.symm ⟨j, htj⟩).1 ∉ Sy := by
            have hty := (e2.symm ⟨j, htj⟩).2
            simp only [Ty, mem_filter, mem_univ, true_and] at hty
            simp [Sy, hty]
          simp [f, g, h, hmem]
      let π : Equiv.Perm (Fin n) := ⟨f, g, hfg, hgf⟩
      have hπ : π ∈ F := (hmem_iff π).mpr ⟨
        fun i hi ↦ by simp [π, f, hi],
        fun i hi ↦ by
          have hns : i ∉ Sy := by
            simp only [Ty, mem_filter, mem_univ, true_and] at hi
            simp [Sy, hi]
          simp [π, f, hns]⟩
      ⟨π, hπ⟩
  have hcard_eq : #F = Fintype.card (Sy ≃ Sx) * Fintype.card (Ty ≃ Tx) := by
    have h1 := Fintype.card_congr (⟨toPair, fromPair, fun ⟨π, hπ⟩ ↦ by
      apply Subtype.ext
      ext i
      by_cases hi : i ∈ Sy <;> simp [toPair, fromPair], fun ⟨e1, e2⟩ ↦ by
      apply Prod.ext
      · ext ⟨i, hi⟩
        simp [toPair, fromPair]
      · ext ⟨i, hi⟩
        have hns : i ∉ Sy := by
          simp only [Ty, mem_filter, mem_univ, true_and] at hi
          simp [Sy, hi]
        simp [toPair, fromPair, hns]⟩ :
      {π : Equiv.Perm (Fin n) // π ∈ F} ≃ (Sy ≃ Sx) × (Ty ≃ Tx))
    simpa [Fintype.card_coe, Fintype.card_prod] using h1
  have h1 : Fintype.card (Sy ≃ Sx) = (weight x).factorial := by
    have heq : Fintype.card Sy = Fintype.card Sx := by simp [hcardS]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq heq), Fintype.card_coe, hcardS]
    rfl
  have h2 : Fintype.card (Ty ≃ Tx) = (n - weight x).factorial := by
    have heq : Fintype.card Ty = Fintype.card Tx := by simp [hcardT]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq heq), Fintype.card_coe, hcardT, hTx_compl,
      card_compl, Fintype.card_fin]
    rfl
  change #F = (weight x).factorial * (n - weight x).factorial
  rw [hcard_eq, h1, h2]

/-- Permutation symmetrization agrees with `Cslib.BitString.layerAverage` at `weight x`. -/
theorem symmetrization_eq_layerAverage {n : ℕ} (p : BitString n → ℝ) (x : BitString n) :
    symmetrization p x = layerAverage p (weight x) := by
  classical
  set k := weight x
  have hkn : k ≤ n := by
    simpa [k, weight, Fintype.card_fin] using
      (card_le_univ ({i : Fin n | x i = true} : Finset (Fin n)))
  have hsum : ∑ π : Equiv.Perm (Fin n), p (fun i ↦ x (π i)) =
      ((k.factorial * (n - k).factorial : ℕ) : ℝ) *
        ∑ y ∈ {y : BitString n | weight y = k}, p y := by
    rw [Finset.mul_sum]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset (Equiv.Perm (Fin n))))
      (t := ({y : BitString n | weight y = k} : Finset (BitString n)))
      (g := fun π : Equiv.Perm (Fin n) ↦ (fun i ↦ x (π i)))
      (f := fun π : Equiv.Perm (Fin n) ↦ p (fun i ↦ x (π i)))
      (fun π _ ↦ by simp [k, weight_comp_perm])
    rw [← hpart]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hwy : weight y = k := (mem_filter.mp hy).2
    have hcongr : ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) ↦ (fun i ↦ x (π i)) = y),
        p (fun i ↦ x (π i)) =
        ∑ _π ∈ univ.filter (fun π : Equiv.Perm (Fin n) ↦ (fun i ↦ x (π i)) = y), p y :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(mem_filter.mp hπ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_perm_comp_eq hwy]
  rw [symmetrization, hsum, layerAverage, Finset.expect_eq_sum_div_card, card_filter_weight_eq,
    Fintype.card_fin]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hmul : (n.choose k : ℝ) * ((k.factorial * (n - k).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by
    have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hkn
    exact_mod_cast hnat
  rw [← mul_assoc, div_eq_inv_mul]
  congr 1
  field_simp [hfac, hchoose]
  linarith

/-! ### Binomial basis polynomials -/

/-- The `k`-th binomial basis polynomial `X (X - 1) ⋯ (X - k + 1) / k!`. -/
@[expose] public noncomputable def binomialBasisPoly (k : ℕ) : ℝ[X] :=
  C ((k.factorial : ℝ)⁻¹) * descPochhammer ℝ k

theorem binomialBasisPoly_zero : binomialBasisPoly 0 = 1 := by
  simp [binomialBasisPoly]

theorem binomialBasisPoly_natDegree (k : ℕ) : (binomialBasisPoly k).natDegree = k := by
  have hne : ((k.factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [binomialBasisPoly, natDegree_C_mul hne, descPochhammer_natDegree]

theorem binomialBasisPoly_leadingCoeff (k : ℕ) :
    (binomialBasisPoly k).leadingCoeff = (k.factorial : ℝ)⁻¹ := by
  have hmonic : (descPochhammer ℝ k).Monic := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right]
      exact ih.mul (monic_X_sub_C _)
  rw [binomialBasisPoly, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]

theorem binomialBasisPoly_eval_natCast (k m : ℕ) :
    (binomialBasisPoly k).eval (m : ℝ) = (m.choose k : ℝ) := by
  rw [binomialBasisPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [hfac]

theorem binomialBasisPoly_eval_of_lt {k m : ℕ} (hm : m < k) :
    (binomialBasisPoly k).eval (m : ℝ) = 0 := by
  rw [binomialBasisPoly_eval_natCast, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero]

theorem binomialBasisPoly_eval_self (k : ℕ) :
    (binomialBasisPoly k).eval (k : ℝ) = 1 := by
  rw [binomialBasisPoly_eval_natCast, Nat.choose_self, Nat.cast_one]

theorem derivative_binomialBasisPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) :
    (derivative (binomialBasisPoly k)).eval 0 = (-1 : ℝ) ^ (k + 1) / (k : ℝ) := by
  have hderiv : ∀ m : ℕ, 1 ≤ m → (derivative (descPochhammer ℝ m)).eval 0 =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simp [descPochhammer_one]
      | succ s =>
        rw [descPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
          descPochhammer_eval_zero, ite_eq_right (fun h ↦ (Nat.succ_ne_zero s h).elim),
          zero_mul, add_zero, ih (Nat.succ_pos s)]
        simp only [eval_sub, eval_X, eval_natCast, zero_sub, Nat.add_sub_cancel]
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        ring
  rw [binomialBasisPoly, derivative_C_mul, eval_mul, eval_C, hderiv k hk]
  have hfac_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [Nat.factorial_succ]
  have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_add]
  rw [hfac_eq, hpow]
  field_simp [hfac1, hkR]

theorem iterate_derivative_binomialBasisPoly_self (k : ℕ) :
    derivative^[k] (binomialBasisPoly k) = 1 := by
  have hdeg : (binomialBasisPoly k).natDegree = k := binomialBasisPoly_natDegree k
  have hcoeff : (binomialBasisPoly k).coeff k = (k.factorial : ℝ)⁻¹ := by
    have hlc := binomialBasisPoly_leadingCoeff k
    rwa [leadingCoeff, hdeg] at hlc
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    rw [zero_add, Nat.descFactorial_self, hcoeff, mul_inv_cancel₀ hfac]
    simp
  | succ m =>
    have hgt : (binomialBasisPoly k).natDegree < m + 1 + k := by rw [hdeg]; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    simp [coeff_one]

theorem iterate_derivative_binomialBasisPoly_of_lt {j k : ℕ} (hjk : j < k) :
    derivative^[k] (binomialBasisPoly j) = 0 := by
  apply Polynomial.iterate_derivative_eq_zero
  rw [binomialBasisPoly_natDegree]
  exact hjk

/-- Every real polynomial of degree at most `d` expands uniquely in the binomial basis
`binomialBasisPoly 0, …, binomialBasisPoly d`. -/
theorem exists_binomialBasis_repr {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, p = ∑ k ∈ range (d + 1), C (c k) * binomialBasisPoly k := by
  induction d generalizing p with
  | zero =>
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Finset.sum_range_one, binomialBasisPoly_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ m ih =>
    let a : ℝ := p.coeff (m + 1) * ((m + 1).factorial : ℝ)
    let q : ℝ[X] := p - C a * binomialBasisPoly (m + 1)
    have hq_deg : q.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      have hfac : (((m + 1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hgt | rfl
      · have hpj : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)
        have hbj : (binomialBasisPoly (m + 1)).coeff j = 0 :=
          coeff_eq_zero_of_natDegree_lt ((binomialBasisPoly_natDegree (m + 1)).symm ▸ hgt)
        simp [q, hpj, hbj]
      · have hbm : (binomialBasisPoly (m + 1)).coeff (m + 1) = (((m + 1).factorial : ℝ))⁻¹ := by
          have hlc := binomialBasisPoly_leadingCoeff (m + 1)
          rwa [leadingCoeff, binomialBasisPoly_natDegree (m + 1)] at hlc
        simp only [q, coeff_sub, coeff_C_mul, hbm, a]
        rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one, sub_self]
    obtain ⟨c, hc⟩ := ih hq_deg
    refine ⟨fun k ↦ if k = m + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [ite_true]
    have hsum : ∑ k ∈ range (m + 1), C (if k = m + 1 then a else c k) * binomialBasisPoly k =
        ∑ k ∈ range (m + 1), C (c k) * binomialBasisPoly k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hne : k ≠ m + 1 := by have := mem_range.mp hk; omega
        simp [hne]
    rw [hsum, ← hc]
    simp [q]

/-! ### Iterated Rolle's theorem for real polynomials -/

/-- One step of Rolle's theorem: if a real polynomial vanishes at `m + 1` strictly increasing
points in `[a, b]`, its derivative vanishes at `m` strictly increasing points in `(a, b)`. -/
private theorem exists_derivative_roots_strictMono {m : ℕ} {p : ℝ[X]} {a b : ℝ}
    {x : Fin (m + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ y : Fin m → ℝ, StrictMono y ∧ (∀ j, y j ∈ Set.Ioo a b) ∧
      ∀ j, (derivative p).eval (y j) = 0 := by
  have hex : ∀ j : Fin m, ∃ c ∈ Set.Ioo (x j.castSucc) (x j.succ), (derivative p).eval c = 0 := by
    intro j
    have hlt : x j.castSucc < x j.succ := hx_mono Fin.castSucc_lt_succ
    exact exists_hasDerivAt_eq_zero hlt p.continuous.continuousOn
      ((hx_root j.castSucc).trans (hx_root j.succ).symm)
      fun t _ ↦ p.hasDerivAt t
  choose y hy_mem hy_root using hex
  refine ⟨y, ?_, ?_, hy_root⟩
  · intro i j hij
    have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    calc y i < x i.succ := (hy_mem i).2
      _ ≤ x j.castSucc := hx_mono.monotone hle
      _ < y j := (hy_mem j).1
  · intro j
    exact ⟨lt_of_le_of_lt (hx_mem j.castSucc).1 (hy_mem j).1,
      lt_of_lt_of_le (hy_mem j).2 (hx_mem j.succ).2⟩

/-- Iterated Rolle's theorem: if a real polynomial vanishes at `k + 1` strictly increasing points
in `[a, b]` with `1 ≤ k`, then its `k`-th derivative vanishes at some point in `(a, b)`. -/
theorem exists_iterate_derivative_eq_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]} {a b : ℝ}
    {x : Fin (k + 1) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_root : ∀ i, p.eval (x i) = 0) :
    ∃ ξ ∈ Set.Ioo a b, (derivative^[k] p).eval ξ = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ m ih =>
    obtain ⟨y, hy_mono, hy_mem, hy_root⟩ :=
      exists_derivative_roots_strictMono hx_mono hx_mem hx_root
    cases m with
    | zero =>
      exact ⟨y 0, hy_mem 0, by simpa using hy_root 0⟩
    | succ r =>
      obtain ⟨ξ, hξ_mem, hξ_root⟩ := ih (Nat.succ_pos r) hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_mem i)) hy_root
      refine ⟨ξ, hξ_mem, ?_⟩
      simpa [Function.iterate_succ_apply] using hξ_root

/-- If `h : ℝ[X]` vanishes at `k + 3` strictly increasing points in `[a, b]` and `h^{(k+1)} ≥ 0`
on `[a, b]`, then `h = 0`. Used to establish degree-free uniqueness in Section 5.1. -/
theorem eq_zero_of_roots_of_iterate_derivative_nonneg {k : ℕ} {h : ℝ[X]} {a b : ℝ}
    {x : Fin (k + 3) → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ i, x i ∈ Set.Icc a b)
    (hx_root : ∀ i, h.eval (x i) = 0)
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ (derivative^[k + 1] h).eval t) : h = 0 := by
  by_contra hne
  have hstep : ∀ j ≤ k, ∃ y : Fin (k + 3 - j) → ℝ, StrictMono y ∧
      (∀ i, y i ∈ Set.Icc a b) ∧ ∀ i, (derivative^[j] h).eval (y i) = 0 := by
    intro j hj
    induction j with
    | zero => exact ⟨x, hx_mono, hx_mem, hx_root⟩
    | succ m ihm =>
      obtain ⟨y, hy_mono, hy_mem, hy_root⟩ := ihm (Nat.le_of_succ_le hj)
      have hlen : k + 3 - m = (k + 3 - (m + 1)) + 1 := by omega
      let y' : Fin ((k + 3 - (m + 1)) + 1) → ℝ := y ∘ Fin.cast hlen.symm
      have hy'_mono : StrictMono y' := fun u v huv ↦ hy_mono huv
      obtain ⟨z, hz_mono, hz_mem, hz_root⟩ :=
        exists_derivative_roots_strictMono hy'_mono (fun i ↦ hy_mem _) (fun i ↦ hy_root _)
      refine ⟨z, hz_mono, fun i ↦ Set.Ioo_subset_Icc_self (hz_mem i), fun i ↦ ?_⟩
      simpa [Function.iterate_succ_apply'] using hz_root i
  obtain ⟨y, hy_mono, hy_mem, hy_root⟩ := hstep k le_rfl
  set g : ℝ[X] := derivative^[k] h
  have hg_mono : MonotoneOn g.eval (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) g.continuous.continuousOn
      g.differentiable.differentiableOn
    intro t ht
    rw [Polynomial.deriv]
    simpa [g, Function.iterate_succ_apply'] using hnonneg t (interior_subset ht)
  let i0 : Fin (k + 3 - k) := ⟨0, by omega⟩
  let i1 : Fin (k + 3 - k) := ⟨1, by omega⟩
  let i2 : Fin (k + 3 - k) := ⟨2, by omega⟩
  have ht01 : y i0 < y i1 := hy_mono (by simp [Fin.lt_def, i0, i1])
  have ht12 : y i1 < y i2 := hy_mono (by simp [Fin.lt_def, i1, i2])
  have hg_zero_on : ∀ t ∈ Set.Icc (y i0) (y i2), g.eval t = 0 := by
    intro t ht
    have ht_ab : t ∈ Set.Icc a b := ⟨(hy_mem i0).1.trans ht.1, ht.2.trans (hy_mem i2).2⟩
    have hle : g.eval t ≤ 0 := by
      have h1 : g.eval t ≤ g.eval (y i2) := hg_mono ht_ab (hy_mem i2) ht.2
      rwa [hy_root i2] at h1
    have hge : 0 ≤ g.eval t := by
      have h1 : g.eval (y i0) ≤ g.eval t := hg_mono (hy_mem i0) ht_ab ht.1
      rwa [hy_root i0] at h1
    linarith
  have hg_eq_zero : g = 0 := by
    by_contra hgne
    have hinf : (Set.Icc (y i0) (y i2)).Infinite := Set.Icc_infinite (ht01.trans ht12)
    have hsub : Set.Icc (y i0) (y i2) ⊆ (g.roots.toFinset : Set ℝ) := by
      intro t ht
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hgne]
      exact hg_zero_on t ht
    exact hinf ((g.roots.toFinset.finite_toSet).subset hsub)
  have hdeg : h.natDegree < k := by
    by_contra hge
    push Not at hge
    have hlead : (derivative^[k] h).coeff (h.natDegree - k) = 0 := by
      change g.coeff (h.natDegree - k) = 0
      rw [hg_eq_zero]
      simp
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hge, nsmul_eq_mul] at hlead
    have hdesc : (h.natDegree.descFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hge).ne'
    have hlc : h.coeff h.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
    exact mul_ne_zero hdesc hlc hlead
  have hcard : k + 3 ≤ h.roots.card := by
    have hinj : Function.Injective x := hx_mono.injective
    have hsub : (univ.image x : Finset ℝ).val ⊆ h.roots := by
      intro r hr
      have hmem : r ∈ univ.image x := hr
      obtain ⟨i, -, rfl⟩ := mem_image.mp hmem
      exact (mem_roots hne).mpr (hx_root i)
    have hnd : (univ.image x : Finset ℝ).val.Nodup := (univ.image x).nodup
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
    rw [Finset.card_val, Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
    exact hle
  have hle_deg := Polynomial.card_roots' h
  omega

/-! ### Explicit Boolean functions and Section 5 polynomial -/

/-- The Boolean function defined as `NAE_n` in Section 4.2 of `arXiv:2101.08600`: it equals `true`
iff `x = 0ⁿ` or `x = 1ⁿ` (all coordinates are equal). -/
@[expose] public def naeFunction (n : ℕ) : BooleanFunction n :=
  fun x ↦ decide (x = (fun _ ↦ false) ∨ x = (fun _ ↦ true))

/-- The standard not-all-equal Boolean function (`!naeFunction n x`): it equals `false` iff
`x = 0ⁿ` or `x = 1ⁿ`. -/
@[expose] public def notAllEqualFunction (n : ℕ) : BooleanFunction n :=
  fun x ↦ !(naeFunction n x)

theorem notAllEqualFunction_apply (n : ℕ) (x : BitString n) :
    notAllEqualFunction n x = !(naeFunction n x) := rfl

theorem naeFunction_eq_true_iff {n : ℕ} (x : BitString n) :
    naeFunction n x = true ↔ weight x = 0 ∨ weight x = n := by
  classical
  simp only [naeFunction, decide_eq_true_eq, weight]
  constructor
  · rintro (rfl | rfl)
    · left; simp
    · right; simp [Fintype.card_fin]
  · rintro (h0 | hn)
    · left
      funext i
      by_contra h
      have hi : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := by
        simp [Bool.eq_true_of_not_eq_false h]
      rw [card_eq_zero.mp h0] at hi
      exact notMem_empty i hi
    · right
      funext i
      have hcard : #(univ : Finset (Fin n)) ≤ #(univ.filter fun j : Fin n ↦ x j = true) := by
        rw [hn, card_univ, Fintype.card_fin]
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ univ) hcard
      have hi : i ∈ univ.filter (fun j : Fin n ↦ x j = true) := heq.symm ▸ mem_univ i
      exact (mem_filter.mp hi).2

theorem notAllEqualFunction_eq_false_iff {n : ℕ} (x : BitString n) :
    notAllEqualFunction n x = false ↔ weight x = 0 ∨ weight x = n := by
  simp [notAllEqualFunction, naeFunction_eq_true_iff]

/-- The unique degree-4 symmetrization polynomial on 10 variables from Equation (2) of
`arXiv:2101.08600`:
`p̃(x) = -x⁴/144 + 5x³/36 - 125x²/144 + 125x/72`. -/
@[expose] public noncomputable def symExamplePoly : ℝ[X] :=
  C (-(1 / 144 : ℝ)) * X ^ 4 + C (5 / 36 : ℝ) * X ^ 3 + C (-(125 / 144 : ℝ)) * X ^ 2 +
    C (125 / 72 : ℝ) * X

theorem symExamplePoly_eval (x : ℝ) :
    symExamplePoly.eval x =
      -(1 / 144 : ℝ) * x ^ 4 + (5 / 36 : ℝ) * x ^ 3 - (125 / 144 : ℝ) * x ^ 2 +
        (125 / 72 : ℝ) * x := by
  simp only [symExamplePoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem symExamplePoly_natDegree : symExamplePoly.natDegree = 4 := by
  have hle : symExamplePoly.natDegree ≤ 4 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le 4)
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 3).trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by decide))
  have hc4 : symExamplePoly.coeff 4 ≠ 0 := by
    simp [symExamplePoly, coeff_X_pow]
  exact le_antisymm hle (le_natDegree_of_ne_zero hc4)

theorem symExamplePoly_fourth_derivative :
    derivative^[4] symExamplePoly = C (-(1 / 6 : ℝ)) := by
  ext n
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  cases n with
  | zero =>
    simp only [zero_add, symExamplePoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
      coeff_C_zero]
    norm_num [Nat.descFactorial]
  | succ m =>
    have hgt : symExamplePoly.natDegree < m + 1 + 4 := by
      rw [symExamplePoly_natDegree]; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero, coeff_C_succ]

end Papers.arxiv_2101_08600
