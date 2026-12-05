module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gennaro Auricchio and Marco Veneroni, "On the Structure of Optimal Transportation Plans between
Discrete Measures", arXiv:2104.13106 (v1), https://arxiv.org/abs/2104.13106. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2104_13106.DiffusiveModel

/-!
# Examples of Non-Trim Plans and Non-Unique Diffusive Decompositions

This module formalizes the geometric counterexamples from Section 3 of Auricchio and Veneroni
(`arXiv:2104.13106v1`) illustrating the necessity of the trim hypothesis (a 12-edge non-trim
optimal plan on the unit 3-cube) and the non-uniqueness of diffusive model decompositions (two
distinct decompositions of a planar trim optimal plan).

All declarations live in `namespace Papers.arxiv_2104_13106`.

## Main declarations

- **3-cube counterexample**:
  - `Papers.arxiv_2104_13106.muEx2`, `Papers.arxiv_2104_13106.muEx2_def`,
    `Papers.arxiv_2104_13106.nuEx2`, `Papers.arxiv_2104_13106.nuEx2_def`,
    `Papers.arxiv_2104_13106.piEx2`, `Papers.arxiv_2104_13106.piEx2_def`,
    `Papers.arxiv_2104_13106.piTrim`, `Papers.arxiv_2104_13106.piTrim_def`,
    `Papers.arxiv_2104_13106.isCoupling_pi_ex2`,
    `Papers.arxiv_2104_13106.isCoupling_pi_trim`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_pi_ex2`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_pi_trim`,
    `Papers.arxiv_2104_13106.ncard_atomSupport_pi_ex2`,
    `Papers.arxiv_2104_13106.ncard_atomSupport_mu_ex2`,
    `Papers.arxiv_2104_13106.ncard_atomSupport_nu_ex2`,
    `Papers.arxiv_2104_13106.ncard_atomSupport_pi_trim`,
    `Papers.arxiv_2104_13106.not_exists_diffusiveDecomposition_pi_ex2`,
    `Papers.arxiv_2104_13106.not_isTrimPlan_pi_ex2`,
    `Papers.arxiv_2104_13106.isTrimPlan_pi_trim`.
- **Planar non-uniqueness example**:
  - `Papers.arxiv_2104_13106.muRmk3`, `Papers.arxiv_2104_13106.muRmk3_def`,
    `Papers.arxiv_2104_13106.nuRmk3`, `Papers.arxiv_2104_13106.nuRmk3_def`,
    `Papers.arxiv_2104_13106.piRmk3`, `Papers.arxiv_2104_13106.piRmk3_def`,
    `Papers.arxiv_2104_13106.mudRmk3`, `Papers.arxiv_2104_13106.mudRmk3_def`,
    `Papers.arxiv_2104_13106.mucRmk3`, `Papers.arxiv_2104_13106.mucRmk3_def`,
    `Papers.arxiv_2104_13106.nudRmk3`, `Papers.arxiv_2104_13106.nudRmk3_def`,
    `Papers.arxiv_2104_13106.nucRmk3`, `Papers.arxiv_2104_13106.nucRmk3_def`,
    `Papers.arxiv_2104_13106.h1Rmk3`, `Papers.arxiv_2104_13106.h1Rmk3_def`,
    `Papers.arxiv_2104_13106.h2Rmk3`, `Papers.arxiv_2104_13106.h2Rmk3_def`,
    `Papers.arxiv_2104_13106.nudAltRmk3`, `Papers.arxiv_2104_13106.nudAltRmk3_def`,
    `Papers.arxiv_2104_13106.nucAltRmk3`, `Papers.arxiv_2104_13106.nucAltRmk3_def`,
    `Papers.arxiv_2104_13106.h1AltRmk3`, `Papers.arxiv_2104_13106.h1AltRmk3_def`,
    `Papers.arxiv_2104_13106.isCoupling_pi_rmk3`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_pi_rmk3`,
    `Papers.arxiv_2104_13106.isTrimPlan_pi_rmk3`,
    `Papers.arxiv_2104_13106.measurable_h1Rmk3`,
    `Papers.arxiv_2104_13106.measurable_h2Rmk3`,
    `Papers.arxiv_2104_13106.measurable_h1AltRmk3`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_rmk3_first`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_rmk3_second`,
    `Papers.arxiv_2104_13106.nu_diffusive_rmk3_ne`,
    `Papers.arxiv_2104_13106.nu_concentrating_rmk3_ne`.

## Source correspondence

- `corpeofpaper.tex` (`arXiv:2104.13106v1`, Section 3,
  lines 183–261):
  - Example 2 (``, `lines 183–222`):
    `Papers.arxiv_2104_13106.muEx2`, `Papers.arxiv_2104_13106.nuEx2`,
    `Papers.arxiv_2104_13106.piEx2`, `Papers.arxiv_2104_13106.piTrim`,
    `Papers.arxiv_2104_13106.isRealOptimalCoupling_pi_ex2`,
    `Papers.arxiv_2104_13106.not_exists_diffusiveDecomposition_pi_ex2`,
    `Papers.arxiv_2104_13106.not_isTrimPlan_pi_ex2`,
    `Papers.arxiv_2104_13106.isTrimPlan_pi_trim`.
  - Remark 3 (`lines 224–261`): `Papers.arxiv_2104_13106.muRmk3`,
    `Papers.arxiv_2104_13106.nuRmk3`, `Papers.arxiv_2104_13106.piRmk3`,
    `Papers.arxiv_2104_13106.isTrimPlan_pi_rmk3`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_rmk3_first`,
    `Papers.arxiv_2104_13106.isDiffusiveDecomposition_rmk3_second`,
    `Papers.arxiv_2104_13106.nu_diffusive_rmk3_ne`,
    `Papers.arxiv_2104_13106.nu_concentrating_rmk3_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_13106

section Helpers

private lemma map_finset_sum {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (s : Finset ι) (ρ : ι → Measure A) {f : A → B} (hf : Measurable f) :
    (∑ i ∈ s, ρ i).map f = ∑ i ∈ s, (ρ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf, ih]

private lemma dirac_singleton_of_ne {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {x y : A} (h : x ≠ y) :
    Measure.dirac x {y} = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa using h)]

private lemma sum_smul_dirac_apply_singleton {A ι : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [DecidableEq A]
    (s : Finset ι) (w : ι → ℝ≥0∞) (f : ι → A) (y : A) :
    (∑ i ∈ s, w i • Measure.dirac (f i)) {y} = ∑ i ∈ s, if f i = y then w i else 0 := by
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = y <;> simp [hfi]

private lemma atomSupport_finset_sum_smul_dirac_of_inj {A ι : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (s : Finset ι) {f : ι → A} (hf : Function.Injective f)
    {c : ℝ≥0∞} (hc : c ≠ 0) :
    atomSupport (c • ∑ i ∈ s, Measure.dirac (f i)) = f '' (s : Set ι) ∧
      (atomSupport (c • ∑ i ∈ s, Measure.dirac (f i))).ncard = s.card := by
  classical
  have hsupp : atomSupport (c • ∑ i ∈ s, Measure.dirac (f i)) = f '' (s : Set ι) := by
    ext y
    rw [mem_atomSupport_iff, smul_apply, smul_eq_mul,
      show (∑ i ∈ s, Measure.dirac (f i)) = ∑ i ∈ s, (1 : ℝ≥0∞) • Measure.dirac (f i) by
        simp only [one_smul],
      sum_smul_dirac_apply_singleton]
    constructor
    · intro hy; by_contra hnr
      have h0 : ∑ i ∈ s, (if f i = y then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.2 fun hfi ↦ absurd ⟨i, hi, hfi⟩ hnr
      exact hy (by rw [h0, mul_zero])
    · rintro ⟨i, hi, rfl⟩
      have h1 : ∑ k ∈ s, (if f k = f i then (1 : ℝ≥0∞) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; exact ite_eq_right_iff.2 fun hfk ↦ absurd (hf hfk) hk
        · intro hni; exact absurd hi hni
      rw [h1, mul_one]; exact hc
  refine ⟨hsupp, ?_⟩
  rw [hsupp, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

private lemma sum_toReal_atomSupportFinset_eq_univ {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {η : Measure A} (hη : IsFinitelySupported η) :
    ∑ x ∈ hη.atomSupportFinset, (η {x}).toReal = (η Set.univ).toReal := by
  have hfin : IsFiniteMeasure η := hη.isFiniteMeasure
  have h1 := hη.integral_eq_sum (fun _ : A ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
  exact h1.symm

end Helpers

/-! ### 1. Non-trim optimal plan on the unit 3-cube -/

section Example2

private def ex2A : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[0, 0, 0] | 1 => !₂[1, 1, 0] | 2 => !₂[1, 0, 1] | 3 => !₂[0, 1, 1]

private def ex2B : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 1, 1] | 1 => !₂[0, 0, 1] | 2 => !₂[0, 1, 0] | 3 => !₂[1, 0, 0]

private lemma ex2A_inj : Function.Injective ex2A := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hij
    simp [ex2A] at h0 h1 h2

private lemma ex2B_inj : Function.Injective ex2B := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hij
    simp [ex2B] at h0 h1 h2

private lemma ex2_norm_sq_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl

private lemma ex2_norm_eq_one {i j : Fin 4} (hne : i ≠ j) : ‖ex2A i - ex2B j‖ = 1 := by
  have hsq : ‖ex2A i - ex2B j‖ ^ 2 = 1 := by
    rw [ex2_norm_sq_eq]; fin_cases i <;> fin_cases j <;> simp_all [ex2A, ex2B]
  nlinarith [norm_nonneg (ex2A i - ex2B j)]

private lemma ex2_one_le_norm (i j : Fin 4) : 1 ≤ ‖ex2A i - ex2B j‖ := by
  have hsq : 1 ≤ ‖ex2A i - ex2B j‖ ^ 2 := by
    rw [ex2_norm_sq_eq]; fin_cases i <;> fin_cases j <;> simp [ex2A, ex2B]
  nlinarith [norm_nonneg (ex2A i - ex2B j)]

private def ex2Edges : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Uniform 4-point measure on the even-parity vertices of the unit 3-cube `{0, 1}^3`. -/
def muEx2 : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
    Measure.dirac !₂[1, 1, 0] + Measure.dirac !₂[1, 0, 1] + Measure.dirac !₂[0, 1, 1])

/-- Definitional equation for `muEx2`. -/
theorem muEx2_def :
    muEx2 = (1 / 4 : ℝ≥0∞) • (Measure.dirac (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      Measure.dirac !₂[1, 1, 0] + Measure.dirac !₂[1, 0, 1] + Measure.dirac !₂[0, 1, 1]) := by rfl

/-- Uniform 4-point measure on the odd-parity vertices of the unit 3-cube `{0, 1}^3`. -/
def nuEx2 : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) +
    Measure.dirac !₂[0, 0, 1] + Measure.dirac !₂[0, 1, 0] + Measure.dirac !₂[1, 0, 0])

/-- Definitional equation for `nuEx2`. -/
theorem nuEx2_def :
    nuEx2 = (1 / 4 : ℝ≥0∞) • (Measure.dirac (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) +
      Measure.dirac !₂[0, 0, 1] + Measure.dirac !₂[0, 1, 0] + Measure.dirac !₂[1, 0, 0]) := by rfl

/-- The 12-edge non-trim optimal plan between `muEx2` and `nuEx2` supported on all cube edges. -/
def piEx2 : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (1 / 12 : ℝ≥0∞) • (
    (Measure.dirac ((!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0]) +
      Measure.dirac (!₂[0, 0, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[0, 0, 0], !₂[0, 0, 1])) +
    (Measure.dirac (!₂[1, 1, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[1, 1, 0], !₂[1, 0, 0]) +
      Measure.dirac (!₂[1, 1, 0], !₂[1, 1, 1])) +
    (Measure.dirac (!₂[1, 0, 1], !₂[1, 0, 0]) + Measure.dirac (!₂[1, 0, 1], !₂[0, 0, 1]) +
      Measure.dirac (!₂[1, 0, 1], !₂[1, 1, 1])) +
    (Measure.dirac (!₂[0, 1, 1], !₂[0, 1, 0]) + Measure.dirac (!₂[0, 1, 1], !₂[0, 0, 1]) +
      Measure.dirac (!₂[0, 1, 1], !₂[1, 1, 1])))

/-- Definitional equation for `piEx2`. -/
theorem piEx2_def :
    piEx2 = (1 / 12 : ℝ≥0∞) • (
      (Measure.dirac ((!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[1, 0, 0]) +
        Measure.dirac (!₂[0, 0, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[0, 0, 0], !₂[0, 0, 1])) +
      (Measure.dirac (!₂[1, 1, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[1, 1, 0], !₂[1, 0, 0]) +
        Measure.dirac (!₂[1, 1, 0], !₂[1, 1, 1])) +
      (Measure.dirac (!₂[1, 0, 1], !₂[1, 0, 0]) + Measure.dirac (!₂[1, 0, 1], !₂[0, 0, 1]) +
        Measure.dirac (!₂[1, 0, 1], !₂[1, 1, 1])) +
      (Measure.dirac (!₂[0, 1, 1], !₂[0, 1, 0]) + Measure.dirac (!₂[0, 1, 1], !₂[0, 0, 1]) +
        Measure.dirac (!₂[0, 1, 1], !₂[1, 1, 1]))) := by rfl

/-- A 4-edge trim optimal matching between `muEx2` and `nuEx2` along cube edges. -/
def piTrim : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac ((!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1]) +
    Measure.dirac (!₂[1, 1, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[1, 0, 1], !₂[1, 0, 0]) +
    Measure.dirac (!₂[0, 1, 1], !₂[1, 1, 1]))

/-- Definitional equation for `piTrim`. -/
theorem piTrim_def :
    piTrim = (1 / 4 : ℝ≥0∞) • (
      Measure.dirac ((!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1]) +
      Measure.dirac (!₂[1, 1, 0], !₂[0, 1, 0]) + Measure.dirac (!₂[1, 0, 1], !₂[1, 0, 0]) +
      Measure.dirac (!₂[0, 1, 1], !₂[1, 1, 1])) := by rfl

private lemma muEx2_eq_sum : muEx2 = (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (ex2A i) := by
  rw [muEx2_def, Fin.sum_univ_four]; simp only [ex2A, add_assoc]

private lemma nuEx2_eq_sum : nuEx2 = (1 / 4 : ℝ≥0∞) • ∑ j : Fin 4, Measure.dirac (ex2B j) := by
  rw [nuEx2_def, Fin.sum_univ_four]; simp only [ex2B, add_assoc]

private lemma piEx2_eq_double_sum :
    piEx2 = (1 / 12 : ℝ≥0∞) • ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      Measure.dirac (ex2A i, ex2B j) := by
  rw [piEx2_def, Fin.sum_univ_four,
    show Finset.univ.erase (0 : Fin 4) = {3, 2, 1} by decide,
    show Finset.univ.erase (1 : Fin 4) = {2, 3, 0} by decide,
    show Finset.univ.erase (2 : Fin 4) = {3, 1, 0} by decide,
    show Finset.univ.erase (3 : Fin 4) = {2, 1, 0} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, ex2A, ex2B, add_assoc]

private lemma piEx2_eq_sum :
    piEx2 = (1 / 12 : ℝ≥0∞) • ∑ p ∈ ex2Edges, Measure.dirac (ex2A p.1, ex2B p.2) := by
  rw [piEx2_eq_double_sum]; congr 1
  rw [ex2Edges, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl

private lemma piTrim_eq_sum :
    piTrim = (1 / 4 : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (ex2A i, ex2B (i + 1)) := by
  rw [piTrim_def, Fin.sum_univ_four]; simp only [ex2A, ex2B, Fin.isValue, add_assoc]; rfl

private lemma isFinitelySupported_muEx2 : IsFinitelySupported muEx2 := by
  rw [muEx2_eq_sum]
  exact (isFinitelySupported_finset_sum Finset.univ _ fun _ _ ↦ isFinitelySupported_dirac _).smul
    (by norm_num)

private lemma isFinitelySupported_nuEx2 : IsFinitelySupported nuEx2 := by
  rw [nuEx2_eq_sum]
  exact (isFinitelySupported_finset_sum Finset.univ _ fun _ _ ↦ isFinitelySupported_dirac _).smul
    (by norm_num)

private lemma muEx2_univ : muEx2 Set.univ = 1 := by
  rw [muEx2_eq_sum, smul_apply, smul_eq_mul, sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- `piEx2` is a coupling of `muEx2` and `nuEx2`. -/
theorem isCoupling_pi_ex2 : TauCeti.IsCoupling piEx2 muEx2 nuEx2 := by
  have hmul : (1 / 12 : ℝ≥0∞) * 3 = 1 / 4 := by
    refine (ENNReal.toReal_eq_toReal_iff' ?_ (by simp)).1 (by simp; norm_num)
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have h3 : ∀ (m : Measure (EuclideanSpace ℝ (Fin 3))) (i : Fin 4),
      ∑ _j ∈ Finset.univ.erase i, m = (3 : ℝ≥0∞) • m := fun m i ↦ by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]; rfl
  constructor
  · rw [piEx2_eq_double_sum, muEx2_eq_sum, Measure.fst,
      Measure.map_smul _ measurable_fst.aemeasurable, map_finset_sum _ _ measurable_fst]
    simp_rw [map_finset_sum _ _ measurable_fst, Measure.map_dirac' measurable_fst, h3,
      ← Finset.smul_sum, smul_smul, hmul]
  · rw [piEx2_eq_sum, nuEx2_eq_sum, Measure.snd,
      Measure.map_smul _ measurable_snd.aemeasurable, map_finset_sum _ _ measurable_snd]
    simp_rw [Measure.map_dirac' measurable_snd]
    have hswap :
        ∑ p ∈ ex2Edges, Measure.dirac (ex2B p.2) =
          ∑ j : Fin 4, ∑ _i ∈ Finset.univ.erase j, Measure.dirac (ex2B j) := by
      rw [ex2Edges, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp [ne_comm]) fun _ _ ↦ rfl
    rw [hswap]; simp_rw [h3, ← Finset.smul_sum, smul_smul, hmul]

/-- `piTrim` is a coupling of `muEx2` and `nuEx2`. -/
theorem isCoupling_pi_trim : TauCeti.IsCoupling piTrim muEx2 nuEx2 := by
  constructor
  · rw [piTrim_eq_sum, muEx2_eq_sum, Measure.fst,
      Measure.map_smul _ measurable_fst.aemeasurable, map_finset_sum _ _ measurable_fst]
    simp_rw [Measure.map_dirac' measurable_fst]
  · rw [piTrim_eq_sum, nuEx2_eq_sum, Measure.snd,
      Measure.map_smul _ measurable_snd.aemeasurable, map_finset_sum _ _ measurable_snd]
    simp_rw [Measure.map_dirac' measurable_snd]
    congr 1; exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ fun _ ↦ rfl

private lemma atomSupport_muEx2_eq :
    atomSupport muEx2 = ex2A '' (Finset.univ : Finset (Fin 4)) ∧
      (atomSupport muEx2).ncard = 4 := by
  rw [muEx2_eq_sum]
  exact atomSupport_finset_sum_smul_dirac_of_inj Finset.univ ex2A_inj (by norm_num)

private lemma atomSupport_nuEx2_eq :
    atomSupport nuEx2 = ex2B '' (Finset.univ : Finset (Fin 4)) ∧
      (atomSupport nuEx2).ncard = 4 := by
  rw [nuEx2_eq_sum]
  exact atomSupport_finset_sum_smul_dirac_of_inj Finset.univ ex2B_inj (by norm_num)

/-- The atom support of `muEx2` has cardinality `4`. -/
theorem ncard_atomSupport_mu_ex2 : (atomSupport muEx2).ncard = 4 := atomSupport_muEx2_eq.2

/-- The atom support of `nuEx2` has cardinality `4`. -/
theorem ncard_atomSupport_nu_ex2 : (atomSupport nuEx2).ncard = 4 := atomSupport_nuEx2_eq.2

/-- The atom support of `piEx2` has cardinality `12`. -/
theorem ncard_atomSupport_pi_ex2 : (atomSupport piEx2).ncard = 12 := by
  rw [piEx2_eq_sum]
  have hinj : Function.Injective (fun p : Fin 4 × Fin 4 ↦ (ex2A p.1, ex2B p.2)) :=
    fun _ _ h ↦ Prod.ext (ex2A_inj (Prod.ext_iff.1 h).1) (ex2B_inj (Prod.ext_iff.1 h).2)
  have hres := (atomSupport_finset_sum_smul_dirac_of_inj ex2Edges hinj (c := (1 / 12 : ℝ≥0∞))
    (by norm_num)).2
  have hcard : ex2Edges.card = 12 := by decide
  exact hres.trans hcard

/-- The atom support of `piTrim` has cardinality `4`. -/
theorem ncard_atomSupport_pi_trim : (atomSupport piTrim).ncard = 4 := by
  rw [piTrim_eq_sum]
  have hinj : Function.Injective (fun i : Fin 4 ↦ (ex2A i, ex2B (i + 1))) :=
    fun _ _ h ↦ ex2A_inj (Prod.ext_iff.1 h).1
  exact (atomSupport_finset_sum_smul_dirac_of_inj Finset.univ hinj (c := (1 / 4 : ℝ≥0∞))
    (by norm_num)).2

private lemma one_le_integral_ex2
    {σ : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hσ : TauCeti.IsCoupling σ muEx2 nuEx2) :
    1 ≤ ∫ z, ‖z.1 - z.2‖ ∂σ := by
  have hσfin := isFinitelySupported_muEx2.isFinitelySupported_coupling isFinitelySupported_nuEx2 hσ
  have hsub := atomSupport_subset_prod_of_isCoupling hσ
  rw [hσfin.integral_eq_sum]
  have hle : ∑ z ∈ hσfin.atomSupportFinset, (σ {z}).toReal ≤
      ∑ z ∈ hσfin.atomSupportFinset, (σ {z}).toReal • ‖z.1 - z.2‖ := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz_prod := hsub ((hσfin.mem_atomSupportFinset_iff z).1 hz)
    have hz1 : z.1 ∈ Set.range ex2A := by
      have h := atomSupport_muEx2_eq.1 ▸ hz_prod.1; simpa using h
    have hz2 : z.2 ∈ Set.range ex2B := by
      have h := atomSupport_nuEx2_eq.1 ▸ hz_prod.2; simpa using h
    obtain ⟨i, hi⟩ := hz1
    obtain ⟨j, hj⟩ := hz2
    have hnorm : 1 ≤ ‖z.1 - z.2‖ := by rw [← hi, ← hj]; exact ex2_one_le_norm i j
    rw [smul_eq_mul]; exact le_mul_of_one_le_right ENNReal.toReal_nonneg hnorm
  have hsum : ∑ z ∈ hσfin.atomSupportFinset, (σ {z}).toReal = 1 := by
    rw [sum_toReal_atomSupportFinset_eq_univ hσfin, ← hσ.measure_univ_left, muEx2_univ,
      ENNReal.toReal_one]
  exact hsum ▸ hle

/-- `piEx2` is an optimal coupling for the Euclidean distance cost on `ℝ^3`. -/
theorem isRealOptimalCoupling_pi_ex2 :
    IsRealOptimalCoupling (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1 - z.2‖) piEx2 muEx2 nuEx2 := by
  rw [isRealOptimalCoupling_iff]
  refine ⟨isCoupling_pi_ex2, fun σ hσ ↦ ?_⟩
  have hcost : ∫ z, ‖z.1 - z.2‖ ∂piEx2 = 1 := by
    rw [piEx2_eq_sum, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
    simp_rw [integral_dirac]
    have hsum : ∑ p ∈ ex2Edges, ‖ex2A p.1 - ex2B p.2‖ = 12 := by
      have hcard : ex2Edges.card = 12 := by decide
      calc
        ∑ p ∈ ex2Edges, ‖ex2A p.1 - ex2B p.2‖ = ∑ _p ∈ ex2Edges, (1 : ℝ) :=
          Finset.sum_congr rfl fun p hp ↦ ex2_norm_eq_one (Finset.mem_filter.1 hp).2
        _ = 12 := by simp [hcard]
    rw [hsum, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [hcost]; exact one_le_integral_ex2 hσ

/-- `piTrim` is an optimal coupling for the Euclidean distance cost on `ℝ^3`. -/
theorem isRealOptimalCoupling_pi_trim :
    IsRealOptimalCoupling (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1 - z.2‖) piTrim muEx2 nuEx2 := by
  rw [isRealOptimalCoupling_iff]
  refine ⟨isCoupling_pi_trim, fun σ hσ ↦ ?_⟩
  have hcost : ∫ z, ‖z.1 - z.2‖ ∂piTrim = 1 := by
    rw [piTrim_eq_sum, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
    simp_rw [integral_dirac]
    have hne : ∀ i : Fin 4, i ≠ i + 1 := by decide
    have hsum : ∑ i : Fin 4, ‖ex2A i - ex2B (i + 1)‖ = 4 := by
      calc
        ∑ i : Fin 4, ‖ex2A i - ex2B (i + 1)‖ = ∑ _i : Fin 4, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ ex2_norm_eq_one (hne i)
        _ = 4 := by simp
    rw [hsum, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [hcost]; exact one_le_integral_ex2 hσ

/-- `piEx2` admits no diffusive model decomposition, because its support size `12` exceeds
`#spt(muEx2) + #spt(nuEx2) = 8`. -/
theorem not_exists_diffusiveDecomposition_pi_ex2 :
    ¬ ∃ μd μc νd νc h₁ h₂,
      IsDiffusiveDecomposition piEx2 muEx2 μd μc nuEx2 νd νc h₁ h₂ := by
  rintro ⟨μd, μc, νd, νc, h₁, h₂, hdec⟩
  have hle := hdec.ncard_atomSupport_le_two_mul isFinitelySupported_muEx2
    isFinitelySupported_nuEx2 ncard_atomSupport_mu_ex2 ncard_atomSupport_nu_ex2
  rw [ncard_atomSupport_pi_ex2] at hle; omega

/-- `piEx2` is not a trim plan between `muEx2` and `nuEx2`. -/
theorem not_isTrimPlan_pi_ex2 :
    ¬ IsTrimPlan (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1 - z.2‖) piEx2 muEx2 nuEx2 := by
  intro htrim
  have hle := htrim.ncard_le isRealOptimalCoupling_pi_trim
  rw [ncard_atomSupport_pi_ex2, ncard_atomSupport_pi_trim] at hle; omega

/-- `piTrim` is a trim optimal plan between `muEx2` and `nuEx2`, attaining the minimum possible
support cardinality `4`. -/
theorem isTrimPlan_pi_trim :
    IsTrimPlan (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1 - z.2‖) piTrim muEx2 nuEx2 := by
  rw [isTrimPlan_iff]
  refine ⟨isRealOptimalCoupling_pi_trim, fun σ hσ ↦ ?_⟩
  rw [ncard_atomSupport_pi_trim, ← ncard_atomSupport_mu_ex2]
  exact isFinitelySupported_muEx2.ncard_left_le_ncard_of_isCoupling
    isFinitelySupported_nuEx2 hσ.isCoupling

end Example2

/-! ### 2. Non-uniqueness of diffusive decompositions -/

section Remark3

private abbrev rmk3A0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
private abbrev rmk3A1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
private abbrev rmk3B0 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
private abbrev rmk3B1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private lemma rmk3A_ne : rmk3A0 ≠ rmk3A1 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  dsimp only [rmk3A0, rmk3A1] at h0; simp at h0

private lemma rmk3B_ne : rmk3B0 ≠ rmk3B1 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  dsimp only [rmk3B0, rmk3B1] at h0; simp at h0; norm_num at h0

private lemma rmk3_norm_sq_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma rmk3_norm_a0_b0 : ‖rmk3A0 - rmk3B0‖ = √2 := by
  have hsq : ‖rmk3A0 - rmk3B0‖ ^ 2 = 2 := by rw [rmk3_norm_sq_eq]; simp; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma rmk3_norm_a0_b1 : ‖rmk3A0 - rmk3B1‖ = 1 := by
  have hsq : ‖rmk3A0 - rmk3B1‖ ^ 2 = 1 := by rw [rmk3_norm_sq_eq]; simp
  nlinarith [norm_nonneg (rmk3A0 - rmk3B1)]

private lemma rmk3_norm_a1_b0 : ‖rmk3A1 - rmk3B0‖ = 2 := by
  have hsq : ‖rmk3A1 - rmk3B0‖ ^ 2 = 4 := by rw [rmk3_norm_sq_eq]; simp; norm_num
  nlinarith [norm_nonneg (rmk3A1 - rmk3B0)]

private lemma rmk3_norm_a1_b1 : ‖rmk3A1 - rmk3B1‖ = 1 := by
  have hsq : ‖rmk3A1 - rmk3B1‖ ^ 2 = 1 := by rw [rmk3_norm_sq_eq]; simp
  nlinarith [norm_nonneg (rmk3A1 - rmk3B1)]

/-- The planar source measure `1/2 δ_{(0,0)} + 1/2 δ_{(1,1)}` in `ℝ^2`. -/
def muRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 1]

/-- Definitional equation for `muRmk3`. -/
theorem muRmk3_def :
    muRmk3 = (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 1] := by rfl

/-- The planar target measure `1/4 δ_{(-1,1)} + 3/4 δ_{(1,0)}` in `ℝ^2`. -/
def nuRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) +
    (3 / 4 : ℝ≥0∞) • Measure.dirac !₂[1, 0]

/-- Definitional equation for `nuRmk3`. -/
theorem nuRmk3_def :
    nuRmk3 = (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) +
      (3 / 4 : ℝ≥0∞) • Measure.dirac !₂[1, 0] := by rfl

/-- The trim optimal plan between `muRmk3` and `nuRmk3` in `ℝ^2`. -/
def piRmk3 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[-1, 1]) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0], !₂[1, 0]) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[1, 1], !₂[1, 0])

/-- Definitional equation for `piRmk3`. -/
theorem piRmk3_def :
    piRmk3 =
      (1 / 4 : ℝ≥0∞) • Measure.dirac ((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[-1, 1]) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0], !₂[1, 0]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[1, 1], !₂[1, 0]) := by rfl

/-- Shared left diffusive part `1/4 δ_{(0,0)} + 1/2 δ_{(1,1)}` for `piRmk3`. -/
def mudRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 1]

/-- Definitional equation for `mudRmk3`. -/
theorem mudRmk3_def :
    mudRmk3 = (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 1] := by rfl

/-- Shared left concentrating part `1/4 δ_{(0,0)}` for `piRmk3`. -/
def mucRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))

/-- Definitional equation for `mucRmk3`. -/
theorem mucRmk3_def :
    mucRmk3 = (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- First right diffusive part `1/4 δ_{(1,0)}` for `piRmk3`. -/
def nudRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))

/-- Definitional equation for `nudRmk3`. -/
theorem nudRmk3_def :
    nudRmk3 = (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- First right concentrating part `1/4 δ_{(-1,1)} + 1/2 δ_{(1,0)}` for `piRmk3`. -/
def nucRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 0]

/-- Definitional equation for `nucRmk3`. -/
theorem nucRmk3_def : nucRmk3 =
    (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac !₂[1, 0] := by rfl

/-- First forward diffusive map for `piRmk3`. -/
def h1Rmk3 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ if x = !₂[0, 0] then !₂[-1, 1] else if x = !₂[1, 1] then !₂[1, 0] else !₂[0, 0]

/-- Definitional equation for `h1Rmk3`. -/
theorem h1Rmk3_def : h1Rmk3 = fun x : EuclideanSpace ℝ (Fin 2) ↦
    if x = !₂[0, 0] then !₂[-1, 1] else if x = !₂[1, 1] then !₂[1, 0] else !₂[0, 0] := by rfl

/-- Shared backward diffusive map `y ↦ (0, 0)` for `piRmk3`. -/
def h2Rmk3 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 0]

/-- Definitional equation for `h2Rmk3`. -/
theorem h2Rmk3_def : h2Rmk3 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ !₂[0, 0] := by rfl

/-- Second right diffusive part `1/4 δ_{(-1,1)}` for `piRmk3`. -/
def nudAltRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))

/-- Definitional equation for `nudAltRmk3`. -/
theorem nudAltRmk3_def :
    nudAltRmk3 = (1 / 4 : ℝ≥0∞) • Measure.dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Second right concentrating part `3/4 δ_{(1,0)}` for `piRmk3`. -/
def nucAltRmk3 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))

/-- Definitional equation for `nucAltRmk3`. -/
theorem nucAltRmk3_def :
    nucAltRmk3 = (3 / 4 : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Second forward diffusive map `x ↦ (1, 0)` for `piRmk3`. -/
def h1AltRmk3 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]

/-- Definitional equation for `h1AltRmk3`. -/
theorem h1AltRmk3_def : h1AltRmk3 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ !₂[1, 0] := by rfl

private lemma ennreal_quarter_add_quarter : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
  refine (ENNReal.toReal_eq_toReal_iff' ?_ (by simp)).1 (by simp [ENNReal.toReal_add]; norm_num)
  exact ENNReal.add_ne_top.2 ⟨by simp, by simp⟩

private lemma ennreal_quarter_add_half : (1 / 4 : ℝ≥0∞) + 1 / 2 = 3 / 4 := by
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).1 (by simp [ENNReal.toReal_add]; norm_num)
  · exact ENNReal.add_ne_top.2 ⟨by simp, by simp⟩
  · exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)

private lemma isFinitelySupported_muRmk3 : IsFinitelySupported muRmk3 := by
  rw [muRmk3_def]
  exact IsFinitelySupported.add
    ((isFinitelySupported_dirac (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))).smul (by simp))
    ((isFinitelySupported_dirac (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))).smul (by simp))

private lemma isFinitelySupported_nuRmk3 : IsFinitelySupported nuRmk3 := by
  rw [nuRmk3_def]
  exact IsFinitelySupported.add
    ((isFinitelySupported_dirac (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))).smul (by simp))
    ((isFinitelySupported_dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).smul
      (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)))

/-- `piRmk3` is a coupling of `muRmk3` and `nuRmk3`. -/
theorem isCoupling_pi_rmk3 : TauCeti.IsCoupling piRmk3 muRmk3 nuRmk3 := by
  have hmf : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      AEMeasurable Prod.fst (Measure.dirac p) := fun _ ↦ measurable_fst.aemeasurable
  have hms : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      AEMeasurable Prod.snd (Measure.dirac p) := fun _ ↦ measurable_snd.aemeasurable
  constructor
  · rw [piRmk3_def, muRmk3_def, Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_add _ _ measurable_fst, Measure.map_smul _ (hmf _), Measure.map_smul _ (hmf _),
      Measure.map_smul _ (hmf _), Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, ← add_smul,
      ennreal_quarter_add_quarter]
  · rw [piRmk3_def, nuRmk3_def, Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul _ (hms _), Measure.map_smul _ (hms _),
      Measure.map_smul _ (hms _), Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd, add_assoc, ← add_smul,
      ennreal_quarter_add_half]

private lemma muRmk3_apply_a0 : muRmk3 {rmk3A0} = 1 / 2 := by
  rw [muRmk3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton rmk3A0), dirac_singleton_of_ne rmk3A_ne.symm,
    mul_one, mul_zero, add_zero]

private lemma muRmk3_apply_a1 : muRmk3 {rmk3A1} = 1 / 2 := by
  rw [muRmk3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    dirac_singleton_of_ne rmk3A_ne, Measure.dirac_apply_of_mem (Set.mem_singleton rmk3A1),
    mul_zero, mul_one, zero_add]

private lemma nuRmk3_apply_b0 : nuRmk3 {rmk3B0} = 1 / 4 := by
  rw [nuRmk3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton rmk3B0), dirac_singleton_of_ne rmk3B_ne.symm,
    mul_one, mul_zero, add_zero]

private lemma rmk3_coupling_subset
    {σ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hσ : TauCeti.IsCoupling σ muRmk3 nuRmk3) :
    atomSupport σ ⊆ (({rmk3A0, rmk3A1} ×ˢ {rmk3B0, rmk3B1} : Finset _) : Set _) := by
  intro z hz
  have hp := atomSupport_subset_prod_of_isCoupling hσ hz; rw [Set.mem_prod] at hp
  have h1 : z.1 = rmk3A0 ∨ z.1 = rmk3A1 := by
    by_contra hna; push Not at hna
    exact mem_atomSupport_iff.1 hp.1 (by
      rw [muRmk3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        dirac_singleton_of_ne hna.1.symm, dirac_singleton_of_ne hna.2.symm, mul_zero, add_zero])
  have h2 : z.2 = rmk3B0 ∨ z.2 = rmk3B1 := by
    by_contra hnb; push Not at hnb
    exact mem_atomSupport_iff.1 hp.2 (by
      rw [nuRmk3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        dirac_singleton_of_ne hnb.1.symm, dirac_singleton_of_ne hnb.2.symm]; simp)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

private lemma rmk3_coupling_marginals
    {σ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hσ : TauCeti.IsCoupling σ muRmk3 nuRmk3) :
    σ {(rmk3A0, rmk3B0)} + σ {(rmk3A0, rmk3B1)} = 1 / 2 ∧
      σ {(rmk3A0, rmk3B0)} + σ {(rmk3A1, rmk3B0)} = 1 / 4 ∧
      σ {(rmk3A1, rmk3B0)} + σ {(rmk3A1, rmk3B1)} = 1 / 2 := by
  have hσfin := isFinitelySupported_muRmk3.isFinitelySupported_coupling
    isFinitelySupported_nuRmk3 hσ
  have hσeq := hσfin.eq_sum_dirac_of_subset (rmk3_coupling_subset hσ)
  have heval_fst : ∀ a : EuclideanSpace ℝ (Fin 2),
      (∑ z ∈ {rmk3A0, rmk3A1} ×ˢ {rmk3B0, rmk3B1}, σ {z} • Measure.dirac z) ({a} ×ˢ Set.univ) =
        (if rmk3A0 = a then σ {(rmk3A0, rmk3B0)} + σ {(rmk3A0, rmk3B1)} else 0) +
          (if rmk3A1 = a then σ {(rmk3A1, rmk3B0)} + σ {(rmk3A1, rmk3B1)} else 0) := fun a ↦ by
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ ((measurableSet_singleton a).prod MeasurableSet.univ),
      Set.indicator_apply, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [Finset.sum_pair rmk3A_ne, Finset.sum_pair rmk3B_ne, Finset.sum_pair rmk3B_ne]
    by_cases h0 : rmk3A0 = a <;> by_cases h1 : rmk3A1 = a <;> simp [h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · have ha := congrArg (fun η : Measure _ ↦ η ({rmk3A0} ×ˢ Set.univ)) hσeq
    rw [hσ.measure_prod_univ (measurableSet_singleton rmk3A0), muRmk3_apply_a0, heval_fst] at ha
    simpa [rmk3A_ne.symm] using ha.symm
  · have hb := congrArg (fun η : Measure _ ↦ η (Set.univ ×ˢ {rmk3B0})) hσeq
    rw [hσ.measure_univ_prod (measurableSet_singleton rmk3B0), nuRmk3_apply_b0] at hb
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_product,
      Measure.dirac_apply' _ (MeasurableSet.univ.prod (measurableSet_singleton rmk3B0)),
      Set.indicator_apply, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at hb
    rw [Finset.sum_pair rmk3A_ne, Finset.sum_pair rmk3B_ne, Finset.sum_pair rmk3B_ne] at hb
    simpa [rmk3B_ne.symm] using hb.symm
  · have ha := congrArg (fun η : Measure _ ↦ η ({rmk3A1} ×ˢ Set.univ)) hσeq
    rw [hσ.measure_prod_univ (measurableSet_singleton rmk3A1), muRmk3_apply_a1, heval_fst] at ha
    simpa [rmk3A_ne] using ha.symm

private lemma rmk3_coupling_cost_eq
    {σ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hσ : TauCeti.IsCoupling σ muRmk3 nuRmk3) :
    ∫ z, ‖z.1 - z.2‖ ∂σ =
      (1 / 4 * √2 + 3 / 4) + (σ {(rmk3A1, rmk3B0)}).toReal * (2 - √2) := by
  have hσfin := isFinitelySupported_muRmk3.isFinitelySupported_coupling
    isFinitelySupported_nuRmk3 hσ
  have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
  have hint : ∫ z, ‖z.1 - z.2‖ ∂σ =
      (σ {(rmk3A0, rmk3B0)}).toReal * √2 + (σ {(rmk3A0, rmk3B1)}).toReal * 1 +
        (σ {(rmk3A1, rmk3B0)}).toReal * 2 + (σ {(rmk3A1, rmk3B1)}).toReal * 1 := by
    rw [hσfin.integral_eq_sum_of_subset (rmk3_coupling_subset hσ)]
    simp only [smul_eq_mul, Finset.sum_product]
    rw [Finset.sum_pair rmk3A_ne, Finset.sum_pair rmk3B_ne, Finset.sum_pair rmk3B_ne,
      rmk3_norm_a0_b0, rmk3_norm_a0_b1, rmk3_norm_a1_b0, rmk3_norm_a1_b1]; ring
  obtain ⟨h0, h1, h2⟩ := rmk3_coupling_marginals hσ
  have hto0 := congrArg ENNReal.toReal h0
  have hto1 := congrArg ENNReal.toReal h1
  have hto2 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _), ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hto0 hto1 hto2
  rw [hint, show (σ {(rmk3A0, rmk3B0)}).toReal = 1 / 4 - (σ {(rmk3A1, rmk3B0)}).toReal by linarith,
    show (σ {(rmk3A0, rmk3B1)}).toReal = 1 / 4 + (σ {(rmk3A1, rmk3B0)}).toReal by linarith,
    show (σ {(rmk3A1, rmk3B1)}).toReal = 1 / 2 - (σ {(rmk3A1, rmk3B0)}).toReal by linarith]
  ring

private lemma pi_rmk3_apply_a1_b0 : piRmk3 {(rmk3A1, rmk3B0)} = 0 := by
  have hne1 : (rmk3A0, rmk3B0) ≠ (rmk3A1, rmk3B0) := fun h ↦ rmk3A_ne (Prod.ext_iff.1 h).1
  have hne2 : (rmk3A0, rmk3B1) ≠ (rmk3A1, rmk3B0) := fun h ↦ rmk3A_ne (Prod.ext_iff.1 h).1
  have hne3 : (rmk3A1, rmk3B1) ≠ (rmk3A1, rmk3B0) := fun h ↦ rmk3B_ne.symm (Prod.ext_iff.1 h).2
  rw [piRmk3_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, dirac_singleton_of_ne hne1, dirac_singleton_of_ne hne2,
    dirac_singleton_of_ne hne3]; simp

private lemma sqrt_two_lt_two : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `piRmk3` is an optimal coupling for the Euclidean distance cost on `ℝ^2`. -/
theorem isRealOptimalCoupling_pi_rmk3 :
    IsRealOptimalCoupling (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖z.1 - z.2‖) piRmk3 muRmk3 nuRmk3 := by
  rw [isRealOptimalCoupling_iff]
  refine ⟨isCoupling_pi_rmk3, fun σ hσ ↦ ?_⟩
  rw [rmk3_coupling_cost_eq isCoupling_pi_rmk3, rmk3_coupling_cost_eq hσ,
    pi_rmk3_apply_a1_b0, ENNReal.toReal_zero, zero_mul, add_zero]
  have hpos : 0 < 2 - √2 := sub_pos.2 sqrt_two_lt_two
  nlinarith [ENNReal.toReal_nonneg (a := σ {(rmk3A1, rmk3B0)})]

/-- `piRmk3` is a trim optimal plan between `muRmk3` and `nuRmk3`. -/
theorem isTrimPlan_pi_rmk3 :
    IsTrimPlan (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖z.1 - z.2‖) piRmk3 muRmk3 nuRmk3 := by
  rw [isTrimPlan_iff]
  refine ⟨isRealOptimalCoupling_pi_rmk3, fun σ hσ ↦ ?_⟩
  have hσfin := isFinitelySupported_muRmk3.isFinitelySupported_coupling
    isFinitelySupported_nuRmk3 hσ.isCoupling
  have hfinσ : IsFiniteMeasure σ := hσfin.isFiniteMeasure
  have hcost_le := hσ.integral_le isCoupling_pi_rmk3
  rw [rmk3_coupling_cost_eq isCoupling_pi_rmk3, rmk3_coupling_cost_eq hσ.isCoupling,
    pi_rmk3_apply_a1_b0, ENNReal.toReal_zero, zero_mul, add_zero] at hcost_le
  have hpos : 0 < 2 - √2 := sub_pos.2 sqrt_two_lt_two
  have ht0 : (σ {(rmk3A1, rmk3B0)}).toReal = 0 := by
    have hnn : 0 ≤ (σ {(rmk3A1, rmk3B0)}).toReal := ENNReal.toReal_nonneg; nlinarith
  have hzero : σ {(rmk3A1, rmk3B0)} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 ht0).resolve_right (measure_ne_top σ _)
  obtain ⟨hm0, hm1, hm2⟩ := rmk3_coupling_marginals hσ.isCoupling
  rw [hzero, add_zero] at hm1; rw [hzero, zero_add] at hm2
  have hsub_supp : atomSupport piRmk3 ⊆ atomSupport σ := by
    intro z hz
    have hπ_sub : atomSupport piRmk3 ⊆ {(rmk3A0, rmk3B0), (rmk3A0, rmk3B1), (rmk3A1, rmk3B1)} := by
      intro w hw
      rw [mem_atomSupport_iff, piRmk3_def, add_apply, add_apply, smul_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hw
      by_contra hnw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnw
      exact hw (by
        rw [dirac_singleton_of_ne (Ne.symm hnw.1), dirac_singleton_of_ne (Ne.symm hnw.2.1),
          dirac_singleton_of_ne (Ne.symm hnw.2.2)]; simp)
    rcases hπ_sub hz with rfl | rfl | rfl
    · rw [mem_atomSupport_iff, hm1]; norm_num
    · rw [mem_atomSupport_iff]; intro h0; rw [hm1, h0, add_zero] at hm0
      have hto := congrArg ENNReal.toReal hm0
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hto; norm_num at hto
    · rw [mem_atomSupport_iff, hm2]; norm_num
  exact Set.ncard_le_ncard hsub_supp hσfin.finite_atomSupport

/-- Measurability of `h1Rmk3`. -/
theorem measurable_h1Rmk3 : Measurable h1Rmk3 := by
  rw [h1Rmk3_def]
  exact measurable_const.ite (measurableSet_singleton _)
    (measurable_const.ite (measurableSet_singleton _) measurable_const)

/-- Measurability of `h2Rmk3`. -/
theorem measurable_h2Rmk3 : Measurable h2Rmk3 := by rw [h2Rmk3_def]; exact measurable_const

/-- Measurability of `h1AltRmk3`. -/
theorem measurable_h1AltRmk3 : Measurable h1AltRmk3 := by rw [h1AltRmk3_def]; exact measurable_const

/-- The first explicit diffusive decomposition of `piRmk3`. -/
theorem isDiffusiveDecomposition_rmk3_first :
    IsDiffusiveDecomposition piRmk3 muRmk3 mudRmk3 mucRmk3 nuRmk3 nudRmk3 nucRmk3
      h1Rmk3 h2Rmk3 := by
  rw [isDiffusiveDecomposition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [muRmk3_def, mudRmk3_def, mucRmk3_def, add_right_comm, ← add_smul,
      ennreal_quarter_add_quarter]
  · rw [nuRmk3_def, nudRmk3_def, nucRmk3_def, add_left_comm, ← add_smul, ennreal_quarter_add_half]
  · have hh1 : Measurable (fun x ↦ (x, h1Rmk3 x)) := measurable_id.prodMk measurable_h1Rmk3
    have hh2 : Measurable (fun y ↦ (h2Rmk3 y, y)) := measurable_h2Rmk3.prodMk measurable_id
    rw [piRmk3_def, mudRmk3_def, nudRmk3_def, Measure.map_add _ _ hh1,
      Measure.map_smul _ hh1.aemeasurable, Measure.map_smul _ hh1.aemeasurable,
      Measure.map_smul _ hh2.aemeasurable, Measure.map_dirac' hh1, Measure.map_dirac' hh1,
      Measure.map_dirac' hh2]
    simp only [h1Rmk3_def, h2Rmk3_def, ite_true, rmk3A_ne.symm, ite_false]; abel

/-- The second explicit diffusive decomposition of `piRmk3`. -/
theorem isDiffusiveDecomposition_rmk3_second :
    IsDiffusiveDecomposition piRmk3 muRmk3 mudRmk3 mucRmk3 nuRmk3 nudAltRmk3 nucAltRmk3
      h1AltRmk3 h2Rmk3 := by
  rw [isDiffusiveDecomposition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [muRmk3_def, mudRmk3_def, mucRmk3_def, add_right_comm, ← add_smul,
      ennreal_quarter_add_quarter]
  · rw [nuRmk3_def, nudAltRmk3_def, nucAltRmk3_def]
  · have hh1 : Measurable (fun x ↦ (x, h1AltRmk3 x)) := measurable_id.prodMk measurable_h1AltRmk3
    have hh2 : Measurable (fun y ↦ (h2Rmk3 y, y)) := measurable_h2Rmk3.prodMk measurable_id
    rw [piRmk3_def, mudRmk3_def, nudAltRmk3_def, Measure.map_add _ _ hh1,
      Measure.map_smul _ hh1.aemeasurable, Measure.map_smul _ hh1.aemeasurable,
      Measure.map_smul _ hh2.aemeasurable, Measure.map_dirac' hh1, Measure.map_dirac' hh1,
      Measure.map_dirac' hh2]
    simp only [h1AltRmk3_def, h2Rmk3_def]; abel

/-- The two diffusive parts of `nuRmk3` in the two decompositions are distinct. -/
theorem nu_diffusive_rmk3_ne : nudRmk3 ≠ nudAltRmk3 := by
  intro heq
  have hval := congrArg (fun η : Measure _ ↦ η {rmk3B1}) heq
  rw [nudRmk3_def, nudAltRmk3_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton rmk3B1), dirac_singleton_of_ne rmk3B_ne,
    mul_one, mul_zero] at hval
  norm_num at hval

/-- The two concentrating parts of `nuRmk3` in the two decompositions are distinct. -/
theorem nu_concentrating_rmk3_ne : nucRmk3 ≠ nucAltRmk3 := by
  intro heq
  have hval := congrArg (fun η : Measure _ ↦ η {rmk3B0}) heq
  rw [nucRmk3_def, nucAltRmk3_def, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton rmk3B0),
    dirac_singleton_of_ne rmk3B_ne.symm, mul_one, mul_zero, add_zero] at hval
  norm_num at hval

end Remark3

end Papers.arxiv_2104_13106
