module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.GeneralisedGaussKuzmin.Ergodicity
public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing
public import Mathlib.Probability.Independence.Basic

/-!
# Continued-Fraction Digits, Gauss Measure, and Sample-Maximum Uniqueness

Formalization of Section 4 (``) of Athreya and Athreya
(`arXiv:2110.01132v1`) on the Gauss map, continued-fraction partial quotients, the
Gauss invariant probability measure, non-independence of partial quotients, and the
sample-maximum uniqueness conjecture, built canonically on `GenContFract.gaussMap`,
`GenContFract.gaussDigit`, `GenContFract.gaussMeasure`, `GenContFract.gaussDensity`,
and `GenContFract.cfDigit` under standard Lean axioms.

## Main declarations

- **Digits and sample maximum**: `gaussCfDigit`, `measurable_gaussCfDigit`,
  `gaussCfDigit_cast_int_eq_gaussDigit_iterate`, `one_le_gaussCfDigit`,
  `one_le_gaussCfDigit_of_irrational`, `eq_infEvalInt_gaussCfDigit_of_irrational`,
  `gaussSampleMax`, `measurable_gaussSampleMax`.
- **Ergodic dynamics**: `isProbabilityMeasure_gaussMeasure`,
  `gaussMeasure_absolutelyContinuous_volume`, `volume_absolutelyContinuous_gaussMeasure`,
  `measurePreserving_gaussMap`, `ergodic_gaussMap`, `isStronglyMixing_gaussMap`.
- **Stationary heavy-tailed non-IID law**: `gaussMeasure_real_gaussCfDigit_eq`,
  `gaussMeasure_real_gaussCfDigit_ge_le`, `not_indepFun_gaussCfDigit`.
- **Maximum uniqueness and open conjecture**: `gaussMaxUniqueSet`,
  `measurableSet_gaussMaxUniqueSet`, `gaussMaxUniqueProb`,
  `gaussMaxUniqueProb_nonneg`, `gaussMaxUniqueProb_le_one`, `gaussMaxUniqueProb_one`,
  `gaussMaxUniquenessConjecture`.
-/

public section

namespace Papers.arxiv_2110_01132

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Gauss Map, Continued-Fraction Digits, and Sample Maximum -/

section DigitsAndSampleMax

/-- If `x` is irrational, then `GenContFract.gaussMap x ∈ (0, 1)` and is irrational. -/
theorem gaussMap_mem_Ioo_of_irrational {x : ℝ} (hirr : Irrational x) :
    GenContFract.gaussMap x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational (GenContFract.gaussMap x) := by
  have hmem := GenContFract.gaussMap_mem_Ico x
  have hgm : Irrational (GenContFract.gaussMap x) := GenContFract.Irrational.gaussMap hirr
  exact ⟨⟨lt_of_le_of_ne hmem.1 (Ne.symm hgm.ne_zero), hmem.2⟩, hgm⟩

/-- The `0`-indexed continued-fraction digit `a_{n+1}(x) = ⌊1 / G^n(x)⌋` of `x ∈ [0, 1)`,
defined canonically via `GenContFract.cfDigit x (n + 1)`. -/
noncomputable def gaussCfDigit (n : ℕ) (x : ℝ) : ℕ :=
  GenContFract.cfDigit x (n + 1)

/-- Definitional unfolding of `gaussCfDigit`. -/
theorem gaussCfDigit_def (n : ℕ) (x : ℝ) :
    gaussCfDigit n x = GenContFract.cfDigit x (n + 1) := by rfl

/-- Pointwise evaluation formula for `gaussCfDigit` in terms of `GenContFract.gaussDigit`
and iterates of `GenContFract.gaussMap`. -/
@[simp, grind =]
theorem gaussCfDigit_apply (n : ℕ) (x : ℝ) :
    gaussCfDigit n x = (GenContFract.gaussDigit (GenContFract.gaussMap^[n] x)).toNat :=
  GenContFract.cfDigit_succ x n

/-- Each continued-fraction digit `gaussCfDigit n : ℝ → ℕ` is Borel measurable. -/
theorem measurable_gaussCfDigit (n : ℕ) : Measurable (gaussCfDigit n) := by
  have hfun : gaussCfDigit n = fun x : ℝ ↦
      (GenContFract.gaussDigit (GenContFract.gaussMap^[n] x)).toNat := by
    ext x
    exact gaussCfDigit_apply n x
  rw [hfun]
  exact (measurable_of_countable (Int.toNat : ℤ → ℕ)).comp
    (GenContFract.measurable_gaussDigit.comp (GenContFract.measurable_gaussMap.iterate n))

/-- On `[0, 1)`, casting `gaussCfDigit n x` to `ℤ` recovers
`GenContFract.gaussDigit (GenContFract.gaussMap^[n] x)`. -/
theorem gaussCfDigit_cast_int_eq_gaussDigit_iterate {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) :
    (gaussCfDigit n x : ℤ) = GenContFract.gaussDigit (GenContFract.gaussMap^[n] x) :=
  GenContFract.cfDigit_succ_cast_int hx n

/-- On `(0, 1)`, `1 ≤ gaussCfDigit n x` holds if and only if `0 < GenContFract.gaussMap^[n] x`. -/
theorem one_le_gaussCfDigit_iff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    1 ≤ gaussCfDigit n x ↔ 0 < GenContFract.gaussMap^[n] x :=
  GenContFract.one_le_cfDigit_succ_iff (Set.Ioo_subset_Ico_self hx) n

/-- For `x ∈ (0, 1)` with `0 < GenContFract.gaussMap^[n] x`, the `n`-th digit satisfies
`1 ≤ gaussCfDigit n x`. -/
theorem one_le_gaussCfDigit {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hpos : 0 < GenContFract.gaussMap^[n] x) : 1 ≤ gaussCfDigit n x :=
  (one_le_gaussCfDigit_iff hx n).mpr hpos

/-- For irrational `x ∈ (0, 1)`, every continued-fraction digit satisfies
`1 ≤ gaussCfDigit n x`. -/
theorem one_le_gaussCfDigit_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational x) (n : ℕ) : 1 ≤ gaussCfDigit n x := by
  have hall := (GenContFract.irrational_iff_forall_one_le_cfDigit
    (Set.Ioo_subset_Ico_self hx)).mp hirr
  exact hall (n + 1) (Nat.succ_pos n)

/-- Every irrational `x ∈ (0, 1)` equals its infinite continued-fraction expansion
`GenContFract.infEvalInt 0 (GenContFract.cfDigit x)`. -/
theorem eq_infEvalInt_gaussCfDigit_of_irrational {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational x) :
    x = GenContFract.infEvalInt 0 (GenContFract.cfDigit x) :=
  GenContFract.eq_infEvalInt_of_one_le_cfDigit (Set.Ioo_subset_Ico_self hx)
    ((GenContFract.irrational_iff_forall_one_le_cfDigit
      (Set.Ioo_subset_Ico_self hx)).mp hirr)

/-- The sample maximum `M_k(x) = max_{0 ≤ i < k} gaussCfDigit i x` over the first `k`
continued-fraction digits. -/
noncomputable def gaussSampleMax (k : ℕ) (x : ℝ) : ℕ :=
  (Finset.range k).sup (fun i ↦ gaussCfDigit i x)

/-- Definitional unfolding of `gaussSampleMax`. -/
theorem gaussSampleMax_def (k : ℕ) (x : ℝ) :
    gaussSampleMax k x = (Finset.range k).sup (fun i ↦ gaussCfDigit i x) := by rfl

/-- Pointwise evaluation formula for `gaussSampleMax`. -/
@[simp, grind =]
theorem gaussSampleMax_apply (k : ℕ) (x : ℝ) :
    gaussSampleMax k x =
      (Finset.range k).sup
        (fun i ↦ (GenContFract.gaussDigit (GenContFract.gaussMap^[i] x)).toNat) := by
  simp [gaussSampleMax_def]

/-- At `k = 0`, `gaussSampleMax 0 x = 0`. -/
theorem gaussSampleMax_zero (x : ℝ) : gaussSampleMax 0 x = 0 := by
  rw [gaussSampleMax_def]
  simp

/-- At `k = 1`, `gaussSampleMax 1 x = gaussCfDigit 0 x`. -/
theorem gaussSampleMax_one (x : ℝ) : gaussSampleMax 1 x = gaussCfDigit 0 x := by
  rw [gaussSampleMax_def]
  simp

/-- Each digit `gaussCfDigit i x` with `i < k` is bounded above by `gaussSampleMax k x`. -/
theorem le_gaussSampleMax {k i : ℕ} (hi : i ∈ Finset.range k) (x : ℝ) :
    gaussCfDigit i x ≤ gaussSampleMax k x :=
  Finset.le_sup (f := fun j ↦ gaussCfDigit j x) hi

/-- Upper-bound characterization of `gaussSampleMax k x ≤ m`. -/
theorem gaussSampleMax_le_iff {k m : ℕ} {x : ℝ} :
    gaussSampleMax k x ≤ m ↔ ∀ i ∈ Finset.range k, gaussCfDigit i x ≤ m := by
  rw [gaussSampleMax_def]
  simp

/-- Each sample maximum `gaussSampleMax k : ℝ → ℕ` is Borel measurable. -/
theorem measurable_gaussSampleMax (k : ℕ) : Measurable (gaussSampleMax k) := by
  have haux : ∀ s : Finset ℕ, Measurable (fun x : ℝ ↦ s.sup (fun i ↦ gaussCfDigit i x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact measurable_const
    | @insert a s _ ih =>
      have hfun : (fun x : ℝ ↦ (insert a s).sup (fun i ↦ gaussCfDigit i x)) =
          fun x : ℝ ↦ max (gaussCfDigit a x) (s.sup (fun i ↦ gaussCfDigit i x)) := by
        ext x
        rw [Finset.sup_insert]
      rw [hfun]
      exact (measurable_gaussCfDigit a).max ih
  exact haux (Finset.range k)

end DigitsAndSampleMax

/-! ### 2. Gauss Measure, Invariance, Ergodicity, and Strong Mixing -/

section GaussDynamics

/-- The Gauss measure `GenContFract.gaussMeasure` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussMeasure :
    MeasureTheory.IsProbabilityMeasure GenContFract.gaussMeasure :=
  GenContFract.instIsProbabilityMeasureGaussMeasure

/-- Real-valued density formula for `GenContFract.gaussMeasure` on Borel sets. -/
theorem gaussMeasure_real_apply {A : Set ℝ} (hA : MeasurableSet A) :
    GenContFract.gaussMeasure.real A =
      ∫ x in A ∩ Set.Icc (0 : ℝ) 1, GenContFract.gaussDensity x ∂MeasureTheory.volume := by
  simpa [GenContFract.gaussMeasure_def, GenContFract.gaussDensity_def] using
    GenContFract.genGaussMeasure_real_apply zero_lt_one hA

/-- `GenContFract.gaussMeasure` is absolutely continuous with respect to Lebesgue measure. -/
theorem gaussMeasure_absolutelyContinuous_volume :
    GenContFract.gaussMeasure ≪ MeasureTheory.volume :=
  GenContFract.gaussMeasure_absolutelyContinuous_volume_restrict_Icc.trans
    Measure.restrict_le_self.absolutelyContinuous

private lemma icc_sdiff_ioo_subset :
    Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
  rintro x ⟨⟨hx0, hx1⟩, hnot⟩
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · exact Or.inl rfl
  · exact Or.inr (hx1.antisymm (le_of_not_gt fun hx1' ↦ hnot ⟨hx0', hx1'⟩))

/-- `GenContFract.gaussMeasure` is absolutely continuous with respect to Lebesgue measure
restricted to `(0, 1)`. -/
theorem gaussMeasure_absolutelyContinuous_volume_restrict_Ioo :
    GenContFract.gaussMeasure ≪ MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  intro S hS
  have hS_icc : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) S = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    have hsub : S ∩ Set.Icc (0 : ℝ) 1 ⊆ (S ∩ Set.Ioo (0 : ℝ) 1) ∪ ({0, 1} : Set ℝ) := by
      intro x ⟨hxS, hxIcc⟩
      by_cases hxIoo : x ∈ Set.Ioo (0 : ℝ) 1
      · exact Or.inl ⟨hxS, hxIoo⟩
      · exact Or.inr (icc_sdiff_ioo_subset ⟨hxIcc, hxIoo⟩)
    have h0 : MeasureTheory.volume (S ∩ Set.Ioo (0 : ℝ) 1) = 0 := by
      simpa [Measure.restrict_apply' measurableSet_Ioo] using hS
    have h01 : MeasureTheory.volume ({0, 1} : Set ℝ) = 0 :=
      (Set.toFinite ({0, 1} : Set ℝ)).countable.measure_zero _
    exact measure_mono_null hsub (measure_union_null h0 h01)
  exact GenContFract.gaussMeasure_absolutelyContinuous_volume_restrict_Icc hS_icc

/-- Lebesgue measure restricted to `(0, 1)` is absolutely continuous with respect to
`GenContFract.gaussMeasure`. -/
theorem volume_absolutelyContinuous_gaussMeasure :
    MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1) ≪ GenContFract.gaussMeasure :=
  (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl).absolutelyContinuous.trans
    GenContFract.volume_restrict_Icc_absolutelyContinuous_gaussMeasure

/-- `GenContFract.gaussMap` preserves `GenContFract.gaussMeasure`. -/
theorem measurePreserving_gaussMap :
    MeasureTheory.MeasurePreserving (GenContFract.gaussMap : ℝ → ℝ)
      GenContFract.gaussMeasure GenContFract.gaussMeasure :=
  GenContFract.measurePreserving_gaussMap

/-- Every iterate `(GenContFract.gaussMap)^[n]` preserves `GenContFract.gaussMeasure`. -/
theorem measurePreserving_iterate_gaussMap (n : ℕ) :
    MeasureTheory.MeasurePreserving ((GenContFract.gaussMap : ℝ → ℝ)^[n])
      GenContFract.gaussMeasure GenContFract.gaussMeasure :=
  GenContFract.measurePreserving_iterate_gaussMap n

/-- `GenContFract.gaussMap` is ergodic with respect to `GenContFract.gaussMeasure`. -/
theorem ergodic_gaussMap :
    Ergodic (GenContFract.gaussMap : ℝ → ℝ) GenContFract.gaussMeasure :=
  GenContFract.ergodic_gaussMap

/-- `GenContFract.gaussMap` is strongly mixing with respect to `GenContFract.gaussMeasure`. -/
theorem isStronglyMixing_gaussMap :
    MeasureTheory.IsStronglyMixing (GenContFract.gaussMap : ℝ → ℝ) GenContFract.gaussMeasure :=
  GenContFract.isStronglyMixing_gaussMap

end GaussDynamics

/-! ### 3. Stationary Heavy-Tailed Non-IID Digit Law -/

section DigitLawAndNonIID

private lemma gaussMeasure_zero_one_eq_zero :
    GenContFract.gaussMeasure ({0, 1} : Set ℝ) = 0 := by
  rw [Set.insert_eq]
  exact measure_union_null (GenContFract.gaussMeasure_singleton 0)
    (GenContFract.gaussMeasure_singleton 1)

private lemma gaussMeasure_compl_Ioo :
    GenContFract.gaussMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ ({0, 1} : Set ℝ) := by
    intro x hx
    by_cases hxIcc : x ∈ Set.Icc (0 : ℝ) 1
    · exact Or.inr (icc_sdiff_ioo_subset ⟨hxIcc, hx⟩)
    · exact Or.inl hxIcc
  exact measure_mono_null hsub
    (measure_union_null GenContFract.gaussMeasure_compl_Icc gaussMeasure_zero_one_eq_zero)

private lemma gaussMeasure_real_inter_Ioo (S : Set ℝ) :
    GenContFract.gaussMeasure.real (S ∩ Set.Ioo (0 : ℝ) 1) =
      GenContFract.gaussMeasure.real S := by
  have hae : (S ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[GenContFract.gaussMeasure] S := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1))
        (by simp : GenContFract.gaussMeasure ∅ = 0),
      measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ)
        (fun x hx h01 ↦ hx.2 ⟨hx.1, h01⟩) gaussMeasure_compl_Ioo⟩
  exact measureReal_congr hae

/-- Exact Gauss–Kuzmin stationary digit law on `(0, 1)`: for every `n : ℕ` and every `k ≥ 1`,
`μ_G({x ∈ (0, 1) | a_{n+1}(x) = k}) = log(1 + 1 / (k(k + 2))) / log 2`. -/
theorem gaussMeasure_real_gaussCfDigit_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.gaussMeasure.real {x ∈ Set.Ioo (0 : ℝ) 1 | gaussCfDigit n x = k} =
      Real.log (1 + 1 / ((k : ℝ) * (k + 2))) / Real.log 2 := by
  have hae : ({x ∈ Set.Ioo (0 : ℝ) 1 | gaussCfDigit n x = k} : Set ℝ) =ᵐ[
      GenContFract.gaussMeasure]
      {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧
        GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) (by simp : GenContFract.gaussMeasure ∅ = 0)
      rcases hx with ⟨⟨hx01, hdig⟩, hnot⟩
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx01
      have hcast :
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] x) = (k : ℤ) := by
        rw [← gaussCfDigit_cast_int_eq_gaussDigit_iterate (Set.Ioo_subset_Ico_self hx01) n,
          hdig]
      exact hnot ⟨hxIcc, hcast⟩
    · refine measure_mono_null ?_ gaussMeasure_compl_Ioo
      intro x hx
      rcases hx with ⟨⟨hxIcc, hdig⟩, hnot⟩
      intro hx01
      apply hnot
      refine ⟨hx01, ?_⟩
      have hcast : (gaussCfDigit n x : ℤ) = (k : ℤ) := by
        rw [gaussCfDigit_cast_int_eq_gaussDigit_iterate (Set.Ioo_subset_Ico_self hx01) n, hdig]
      exact Int.ofNat.inj hcast
  rw [measureReal_congr hae]
  exact GenContFract.gaussMeasure_real_gaussDigit_iterate_eq n hk

/-- Exact Gauss–Kuzmin stationary digit law on `ℝ`: for every `n : ℕ` and `k ≥ 1`,
`μ_G(gaussCfDigit n ⁻¹' {k}) = log(1 + 1 / (k(k + 2))) / log 2`. -/
theorem gaussMeasure_real_gaussCfDigit_preimage_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.gaussMeasure.real (gaussCfDigit n ⁻¹' {k}) =
      Real.log (1 + 1 / ((k : ℝ) * (k + 2))) / Real.log 2 := by
  have heq : gaussCfDigit n ⁻¹' {k} ∩ Set.Ioo (0 : ℝ) 1 =
      {x ∈ Set.Ioo (0 : ℝ) 1 | gaussCfDigit n x = k} := by
    ext x
    simp [and_comm]
  rw [← gaussMeasure_real_inter_Ioo (gaussCfDigit n ⁻¹' {k}), heq]
  exact gaussMeasure_real_gaussCfDigit_eq n hk

/-- Heavy-tailed single-digit tail bound under `GenContFract.gaussMeasure`: for every `n : ℕ`
and `t > 0`, `μ_G({x ∈ (0, 1) | t ≤ gaussCfDigit n x}) ≤ (2 / log 2) / t`. -/
theorem gaussMeasure_real_gaussCfDigit_ge_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    GenContFract.gaussMeasure.real {x ∈ Set.Ioo (0 : ℝ) 1 | t ≤ (gaussCfDigit n x : ℝ)} ≤
      (2 / Real.log 2) / t := by
  have hsub : {x ∈ Set.Ioo (0 : ℝ) 1 | t ≤ (gaussCfDigit n x : ℝ)} ⊆
      {x ∈ Set.Ico (0 : ℝ) 1 | t ≤ (GenContFract.cfDigit x (n + 1) : ℝ)} := by
    intro x hx
    exact ⟨Set.Ioo_subset_Ico_self hx.1, by simpa [gaussCfDigit_def] using hx.2⟩
  exact (measureReal_mono hsub).trans
    (GenContFract.gaussMeasure_real_cfDigit_ge_le (j := n + 1) (Nat.succ_pos n) ht)

private lemma gaussDigit_eq_one_iff {y : ℝ} (hy : 0 < y) :
    GenContFract.gaussDigit y = 1 ↔ y ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
  rw [GenContFract.gaussDigit_def,
    GenContFract.genGaussDigit_eq_iff_mem_Ioc hy (k := 1) le_rfl]
  norm_num

private lemma gaussMap_eq_sub_one_of_mem_Ioc {y : ℝ} (hy : y ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    GenContFract.gaussMap y = y⁻¹ - 1 := by
  have hy' : y ∈ Set.Ioc ((1 : ℝ) / ((1 : ℤ) + 1)) ((1 : ℝ) / (1 : ℤ)) := by
    norm_num
    exact hy
  have h := GenContFract.genGaussMap_eq_sub_on_Ioc (α := (1 : ℝ)) zero_lt_one (k := 1) le_rfl hy'
  rw [GenContFract.gaussMap_def, h]
  simp

private lemma setOf_gaussCfDigit_zero_one_eq_Ioo :
    {x ∈ Set.Ioo (0 : ℝ) 1 | gaussCfDigit 0 x = 1 ∧ gaussCfDigit 1 x = 1} =
      Set.Ioo (1 / 2 : ℝ) (2 / 3) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, h0, h1⟩
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
    have hd0 : GenContFract.gaussDigit x = 1 := by
      have h := gaussCfDigit_cast_int_eq_gaussDigit_iterate hxIco 0
      rw [Function.iterate_zero_apply, h0] at h
      exact h.symm
    have hx_mem : x ∈ Set.Ioc (1 / 2 : ℝ) 1 := (gaussDigit_eq_one_iff hx0).mp hd0
    have hgm_eq : GenContFract.gaussMap x = x⁻¹ - 1 := gaussMap_eq_sub_one_of_mem_Ioc hx_mem
    have hgm_pos : 0 < GenContFract.gaussMap x := by
      rw [hgm_eq, sub_pos]
      exact (one_lt_inv₀ hx0).mpr hx1
    have hd1 : GenContFract.gaussDigit (GenContFract.gaussMap x) = 1 := by
      have h := gaussCfDigit_cast_int_eq_gaussDigit_iterate hxIco 1
      rw [Function.iterate_one, h1] at h
      exact h.symm
    have hgm_mem : GenContFract.gaussMap x ∈ Set.Ioc (1 / 2 : ℝ) 1 :=
      (gaussDigit_eq_one_iff hgm_pos).mp hd1
    have hinv_gt : (3 / 2 : ℝ) < x⁻¹ := by linarith [hgm_eq, hgm_mem.1]
    have hx_lt : x < 2 / 3 := by
      have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 2) hinv_gt
      simpa using h
    exact ⟨hx_mem.1, hx_lt⟩
  · rintro ⟨hxlo, hxhi⟩
    have hx0 : 0 < x := by linarith
    have hx1 : x < 1 := by linarith
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
    have hx_mem : x ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨hxlo, hx1.le⟩
    have hd0_int : GenContFract.gaussDigit x = 1 := (gaussDigit_eq_one_iff hx0).mpr hx_mem
    have hgm_eq : GenContFract.gaussMap x = x⁻¹ - 1 := gaussMap_eq_sub_one_of_mem_Ioc hx_mem
    have hinv_lt : x⁻¹ < 2 := by
      have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hxlo
      simpa using h
    have hinv_gt : (3 / 2 : ℝ) < x⁻¹ := by
      have h := inv_strictAnti₀ hx0 hxhi
      simpa using h
    have hgm_mem : GenContFract.gaussMap x ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
      rw [hgm_eq]
      constructor <;> linarith
    have hgm_pos : 0 < GenContFract.gaussMap x := by linarith [hgm_mem.1]
    have hd1_int : GenContFract.gaussDigit (GenContFract.gaussMap x) = 1 :=
      (gaussDigit_eq_one_iff hgm_pos).mpr hgm_mem
    have h0 : gaussCfDigit 0 x = 1 := by
      have h := gaussCfDigit_cast_int_eq_gaussDigit_iterate hxIco 0
      rw [Function.iterate_zero_apply, hd0_int] at h
      exact Int.ofNat.inj h
    have h1 : gaussCfDigit 1 x = 1 := by
      have h := gaussCfDigit_cast_int_eq_gaussDigit_iterate hxIco 1
      rw [Function.iterate_one, hd1_int] at h
      exact Int.ofNat.inj h
    exact ⟨⟨hx0, hx1⟩, h0, h1⟩

private lemma gaussMeasure_real_Ioo_one_half_two_thirds :
    GenContFract.gaussMeasure.real (Set.Ioo (1 / 2 : ℝ) (2 / 3)) =
      Real.log (10 / 9) / Real.log 2 := by
  have hae : Set.Ioo (1 / 2 : ℝ) (2 / 3) =ᵐ[GenContFract.gaussMeasure]
      Set.Ioc (1 / 2 : ℝ) (2 / 3) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · exact measure_mono_null (fun x hx ↦ False.elim (hx.2 (Set.Ioo_subset_Ioc_self hx.1)))
        (by simp : GenContFract.gaussMeasure ∅ = 0)
    · have hsub :
          Set.Ioc (1 / 2 : ℝ) (2 / 3) \ Set.Ioo (1 / 2 : ℝ) (2 / 3) ⊆ ({2 / 3} : Set ℝ) := by
        intro x hx
        rcases hx with ⟨⟨hx1, hx2⟩, hnot⟩
        rcases eq_or_lt_of_le hx2 with rfl | hx2'
        · rfl
        · exact False.elim (hnot ⟨hx1, hx2'⟩)
      exact measure_mono_null hsub (GenContFract.gaussMeasure_singleton (2 / 3))
  rw [measureReal_congr hae, GenContFract.gaussMeasure_real_Ioc (by norm_num) (by norm_num)
    (by norm_num), GenContFract.gaussCDF_eq, GenContFract.gaussCDF_eq, ← sub_div,
    ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private lemma log_ten_ninths_mul_log_two_lt_log_four_thirds_sq :
    Real.log (10 / 9) * Real.log 2 < (Real.log (4 / 3)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h13 : 13 * Real.log (10 / 9) < 2 * Real.log 2 := by
    have hpow : ((10 : ℝ) / 9) ^ 13 < (2 : ℝ) ^ 2 := by norm_num
    have h := Real.log_lt_log (by positivity) hpow
    simpa [Real.log_pow] using h
  have h5 : 2 * Real.log 2 < 5 * Real.log (4 / 3) := by
    have hpow : (2 : ℝ) ^ 2 < ((4 : ℝ) / 3) ^ 5 := by norm_num
    have h := Real.log_lt_log (by positivity) hpow
    simpa [Real.log_pow] using h
  have h1 : Real.log (10 / 9) * Real.log 2 < (2 / 13 : ℝ) * (Real.log 2) ^ 2 := by
    nlinarith
  have h2 : (4 / 25 : ℝ) * (Real.log 2) ^ 2 < (Real.log (4 / 3)) ^ 2 := by
    nlinarith
  have h3 : (2 / 13 : ℝ) * (Real.log 2) ^ 2 < (4 / 25 : ℝ) * (Real.log 2) ^ 2 := by
    nlinarith [sq_pos_of_pos hlog2]
  linarith

/-- The continued-fraction digits are **not** independent under `GenContFract.gaussMeasure`:
specifically, `gaussCfDigit 0` and `gaussCfDigit 1` fail `ProbabilityTheory.IndepFun`. -/
theorem not_indepFun_gaussCfDigit :
    ¬ ProbabilityTheory.IndepFun (gaussCfDigit 0) (gaussCfDigit 1) GenContFract.gaussMeasure := by
  intro hindep
  have h_enn :
      GenContFract.gaussMeasure (gaussCfDigit 0 ⁻¹' {1} ∩ gaussCfDigit 1 ⁻¹' {1}) =
        GenContFract.gaussMeasure (gaussCfDigit 0 ⁻¹' {1}) *
          GenContFract.gaussMeasure (gaussCfDigit 1 ⁻¹' {1}) :=
    hindep.measure_inter_preimage_eq_mul {1} {1} (MeasurableSet.singleton 1)
      (MeasurableSet.singleton 1)
  have h_real :
      GenContFract.gaussMeasure.real (gaussCfDigit 0 ⁻¹' {1} ∩ gaussCfDigit 1 ⁻¹' {1}) =
        GenContFract.gaussMeasure.real (gaussCfDigit 0 ⁻¹' {1}) *
          GenContFract.gaussMeasure.real (gaussCfDigit 1 ⁻¹' {1}) := by
    simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal h_enn
  have hinter_eq :
      (gaussCfDigit 0 ⁻¹' {1} ∩ gaussCfDigit 1 ⁻¹' {1}) ∩ Set.Ioo (0 : ℝ) 1 =
        Set.Ioo (1 / 2 : ℝ) (2 / 3) := by
    rw [← setOf_gaussCfDigit_zero_one_eq_Ioo]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    tauto
  have h_lhs :
      GenContFract.gaussMeasure.real (gaussCfDigit 0 ⁻¹' {1} ∩ gaussCfDigit 1 ⁻¹' {1}) =
        Real.log (10 / 9) / Real.log 2 := by
    rw [← gaussMeasure_real_inter_Ioo (gaussCfDigit 0 ⁻¹' {1} ∩ gaussCfDigit 1 ⁻¹' {1}),
      hinter_eq]
    exact gaussMeasure_real_Ioo_one_half_two_thirds
  have h_m0 :
      GenContFract.gaussMeasure.real (gaussCfDigit 0 ⁻¹' {1}) =
        Real.log (4 / 3) / Real.log 2 := by
    rw [gaussMeasure_real_gaussCfDigit_preimage_eq 0 le_rfl]
    norm_num
  have h_m1 :
      GenContFract.gaussMeasure.real (gaussCfDigit 1 ⁻¹' {1}) =
        Real.log (4 / 3) / Real.log 2 := by
    rw [gaussMeasure_real_gaussCfDigit_preimage_eq 1 le_rfl]
    norm_num
  rw [h_lhs, h_m0, h_m1] at h_real
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul : Real.log (10 / 9) * Real.log 2 = (Real.log (4 / 3)) ^ 2 := by
    field_simp [hlog2_ne] at h_real
    nlinarith
  exact log_ten_ninths_mul_log_two_lt_log_four_thirds_sq.ne hmul

end DigitLawAndNonIID

/-! ### 4. Continued-Fraction Maximum Uniqueness and Open Conjecture -/

section MaxUniquenessConjecture

/-- The event in `(0, 1)` on which the sample maximum among the first `k` continued-fraction
digits `gaussCfDigit 0 x, ..., gaussCfDigit (k - 1) x` is attained at a unique index. -/
noncomputable def gaussMaxUniqueSet (k : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | ∃! i ∈ Finset.range k, gaussCfDigit i x = gaussSampleMax k x}

/-- Definitional unfolding of `gaussMaxUniqueSet`. -/
theorem gaussMaxUniqueSet_def (k : ℕ) :
    gaussMaxUniqueSet k =
      {x ∈ Set.Ioo (0 : ℝ) 1 | ∃! i ∈ Finset.range k, gaussCfDigit i x = gaussSampleMax k x} := by
  rfl

/-- Membership characterization for `gaussMaxUniqueSet`. -/
theorem mem_gaussMaxUniqueSet_iff {k : ℕ} {x : ℝ} :
    x ∈ gaussMaxUniqueSet k ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃! i ∈ Finset.range k, gaussCfDigit i x = gaussSampleMax k x := by
  exact Iff.rfl

/-- `gaussMaxUniqueSet k` is a subset of `(0, 1)`. -/
theorem gaussMaxUniqueSet_subset_Ioo (k : ℕ) : gaussMaxUniqueSet k ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- At `k = 0`, `gaussMaxUniqueSet 0 = ∅`. -/
@[simp]
theorem gaussMaxUniqueSet_zero : gaussMaxUniqueSet 0 = ∅ := by
  ext x
  simp [gaussMaxUniqueSet_def]

/-- At `k = 1`, `gaussMaxUniqueSet 1 = Set.Ioo (0 : ℝ) 1`. -/
theorem gaussMaxUniqueSet_one : gaussMaxUniqueSet 1 = Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_gaussMaxUniqueSet_iff, Finset.range_one, Finset.mem_singleton]
  constructor
  · exact fun hx ↦ hx.1
  · intro hx
    refine ⟨hx, 0, ⟨rfl, (gaussSampleMax_one x).symm⟩, ?_⟩
    rintro j ⟨rfl, _⟩
    rfl

/-- Every event `gaussMaxUniqueSet k` is Borel measurable. -/
theorem measurableSet_gaussMaxUniqueSet (k : ℕ) : MeasurableSet (gaussMaxUniqueSet k) := by
  have heq : gaussMaxUniqueSet k = Set.Ioo (0 : ℝ) 1 ∩
      ⋃ i ∈ Finset.range k,
        ({x : ℝ | gaussCfDigit i x = gaussSampleMax k x} ∩
          ⋂ j ∈ (Finset.range k).erase i,
            {x : ℝ | gaussCfDigit j x ≠ gaussSampleMax k x}) := by
    ext x
    simp only [mem_gaussMaxUniqueSet_iff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hx, i, ⟨hi, hmax⟩, huniq⟩
      refine ⟨hx, i, hi, hmax, fun j ⟨hji, hj⟩ hjeq ↦ hji (huniq j ⟨hj, hjeq⟩)⟩
    · rintro ⟨hx, i, hi, hmax, hne⟩
      refine ⟨hx, i, ⟨hi, hmax⟩, fun j ⟨hj, hjeq⟩ ↦ ?_⟩
      by_contra hji
      exact hne j ⟨hji, hj⟩ hjeq
  rw [heq]
  refine measurableSet_Ioo.inter ?_
  refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range k)) fun i _ ↦ ?_
  refine (measurableSet_eq_fun (measurable_gaussCfDigit i)
    (measurable_gaussSampleMax k)).inter ?_
  refine MeasurableSet.biInter (Finset.countable_toSet ((Finset.range k).erase i)) fun j _ ↦ ?_
  exact (measurableSet_eq_fun (measurable_gaussCfDigit j)
    (measurable_gaussSampleMax k)).compl

/-- The probability `ρ_k = μ_G(gaussMaxUniqueSet k)` that the sample maximum among the first
`k` continued-fraction partial quotients is uniquely attained. -/
noncomputable def gaussMaxUniqueProb (k : ℕ) : ℝ :=
  GenContFract.gaussMeasure.real (gaussMaxUniqueSet k)

/-- Definitional unfolding of `gaussMaxUniqueProb`. -/
theorem gaussMaxUniqueProb_def (k : ℕ) :
    gaussMaxUniqueProb k = GenContFract.gaussMeasure.real (gaussMaxUniqueSet k) := by rfl

/-- Nonnegativity of `gaussMaxUniqueProb k`. -/
theorem gaussMaxUniqueProb_nonneg (k : ℕ) : 0 ≤ gaussMaxUniqueProb k :=
  measureReal_nonneg

/-- Upper bound `gaussMaxUniqueProb k ≤ 1`. -/
theorem gaussMaxUniqueProb_le_one (k : ℕ) : gaussMaxUniqueProb k ≤ 1 :=
  measureReal_le_one

/-- At `k = 0`, `gaussMaxUniqueProb 0 = 0`. -/
@[simp]
theorem gaussMaxUniqueProb_zero : gaussMaxUniqueProb 0 = 0 := by
  simp [gaussMaxUniqueProb_def]

/-- At `k = 1`, `gaussMaxUniqueProb 1 = 1`. -/
theorem gaussMaxUniqueProb_one : gaussMaxUniqueProb 1 = 1 := by
  rw [gaussMaxUniqueProb_def, gaussMaxUniqueSet_one]
  have hae : Set.Ioo (0 : ℝ) 1 =ᵐ[GenContFract.gaussMeasure] Set.Icc (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 (Set.Ioo_subset_Icc_self hx.1)))
        (by simp : GenContFract.gaussMeasure ∅ = 0),
      measure_mono_null icc_sdiff_ioo_subset gaussMeasure_zero_one_eq_zero⟩
  rw [measureReal_congr hae, GenContFract.gaussMeasure_real_Icc le_rfl zero_le_one le_rfl,
    GenContFract.gaussCDF_one, GenContFract.gaussCDF_zero, sub_zero]

/-- **Open conjecture on continued-fraction sample maxima**: under the Gauss measure `μ_G`,
the probability `ρ_k = gaussMaxUniqueProb k` that the sample maximum among the first `k`
continued-fraction partial quotients is uniquely attained converges to `1` as `k → ∞`. -/
def gaussMaxUniquenessConjecture : Prop :=
  Filter.Tendsto gaussMaxUniqueProb Filter.atTop (𝓝 1)

/-- Definitional unfolding of `gaussMaxUniquenessConjecture`. -/
theorem gaussMaxUniquenessConjecture_def :
    gaussMaxUniquenessConjecture = Filter.Tendsto gaussMaxUniqueProb Filter.atTop (𝓝 1) := by
  rfl

/-- Characterization of `gaussMaxUniquenessConjecture`. -/
theorem gaussMaxUniquenessConjecture_iff :
    gaussMaxUniquenessConjecture ↔ Filter.Tendsto gaussMaxUniqueProb Filter.atTop (𝓝 1) := by
  exact Iff.rfl

end MaxUniquenessConjecture

end Papers.arxiv_2110_01132
