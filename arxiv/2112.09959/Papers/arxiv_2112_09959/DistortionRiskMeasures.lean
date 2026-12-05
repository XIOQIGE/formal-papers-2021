module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.QuantileRiskCoeffs
public import PaperLib.Probability.Cdf.Basic

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.Probability.Quantile.Map

/-!
# Distortion Risk Measures and Lebesgue–Stieltjes Representation

Formalization of Section 4.3 (`sec:standard-risk`) Definition 17 (`def:distortion-risk-measure`)
and Equation `eq:rep` of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk
Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The closed-form standard risk coefficient formula
(Proposition 12) is formalized in `DistortionRiskCoeffs.lean`.

## Main declarations

1. **Definition 17 (`def:distortion-risk-measure`, `arxiv.tex:783–790`)**:
   `IsAdmissibleDistortion`, `IsRightContinuousDistortion`, `extendDistortion01`,
   `extendDistortion01_isCdf`, `distortionRiskFamily`, `isLawInvariantFamily_distortionRiskFamily`.
2. **Equation `eq:rep` (`arxiv.tex:793–799`)**: `cdf_map_quantile_distortion`,
   `integrableOn_distortion_iff_integrable_quantile`, `distortionRiskFamily_eq_stieltjes`,
   `distortionRiskFamily_id`, `distortionRiskFamily_var`, `distortionRiskFamily_cvar`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Distortion Risk Measures and Stieltjes Representation (`def:distortion-risk-measure`,
`eq:rep`) -/

section DistortionRiskMeasures

variable {n : ℕ}

/-- **Definition 17 (`def:distortion-risk-measure`)**: An admissible distortion is a nondecreasing
function `h : [0, 1] → [0, 1]` satisfying `lim_{τ ↓ 0} h(τ) = h(0) = 0` and
`lim_{τ ↑ 1} h(τ) = h(1) = 1`. -/
@[expose] def IsAdmissibleDistortion (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Set.Icc (0 : ℝ) 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
    Tendsto h (𝓝[>] 0) (𝓝 0) ∧ Tendsto h (𝓝[<] 1) (𝓝 1)

/-- Definitional expansion of `IsAdmissibleDistortion`. -/
lemma isAdmissibleDistortion_def (h : ℝ → ℝ) :
    IsAdmissibleDistortion h =
      (MonotoneOn h (Set.Icc (0 : ℝ) 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
        Tendsto h (𝓝[>] 0) (𝓝 0) ∧ Tendsto h (𝓝[<] 1) (𝓝 1)) :=
  rfl

/-- Characterization of `IsAdmissibleDistortion`. -/
@[grind =]
lemma isAdmissibleDistortion_iff {h : ℝ → ℝ} :
    IsAdmissibleDistortion h ↔
      MonotoneOn h (Set.Icc (0 : ℝ) 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
        Tendsto h (𝓝[>] 0) (𝓝 0) ∧ Tendsto h (𝓝[<] 1) (𝓝 1) :=
  Iff.rfl

lemma IsAdmissibleDistortion.monotoneOn {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) :
    MonotoneOn h (Set.Icc (0 : ℝ) 1) := hh.1

lemma IsAdmissibleDistortion.apply_zero {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) :
    h 0 = 0 := hh.2.1

lemma IsAdmissibleDistortion.apply_one {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) :
    h 1 = 1 := hh.2.2.1

lemma IsAdmissibleDistortion.tendsto_nhdsGT_zero {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) :
    Tendsto h (𝓝[>] 0) (𝓝 0) := hh.2.2.2.1

lemma IsAdmissibleDistortion.tendsto_nhdsLT_one {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) :
    Tendsto h (𝓝[<] 1) (𝓝 1) := hh.2.2.2.2

lemma IsAdmissibleDistortion.nonneg {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ h t := by
  rw [← hh.apply_zero]
  exact hh.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1

lemma IsAdmissibleDistortion.le_one {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t ≤ 1 := by
  rw [← hh.apply_one]
  exact hh.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2

lemma IsAdmissibleDistortion.mem_Icc {h : ℝ → ℝ} (hh : IsAdmissibleDistortion h) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hh.nonneg ht, hh.le_one ht⟩

/-- A right-continuous admissible distortion (`arxiv.tex:783–799`). -/
@[expose] def IsRightContinuousDistortion (h : ℝ → ℝ) : Prop :=
  IsAdmissibleDistortion h ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici t) t

/-- Definitional expansion of `IsRightContinuousDistortion`. -/
lemma isRightContinuousDistortion_def (h : ℝ → ℝ) :
    IsRightContinuousDistortion h =
      (IsAdmissibleDistortion h ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici t) t) :=
  rfl

/-- Characterization of `IsRightContinuousDistortion`. -/
@[grind =]
lemma isRightContinuousDistortion_iff {h : ℝ → ℝ} :
    IsRightContinuousDistortion h ↔
      IsAdmissibleDistortion h ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici t) t :=
  Iff.rfl

lemma IsRightContinuousDistortion.isAdmissibleDistortion {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h) : IsAdmissibleDistortion h := hh.1

lemma IsRightContinuousDistortion.continuousWithinAt_Ici {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt h (Set.Ici t) t := hh.2 t ht

/-- Canonical extension of a distortion `h` on `[0, 1]` to a cumulative distribution function on
all of `ℝ` (equal to `0` on `(-∞, 0]` and `1` on `[1, +∞)`). -/
@[expose] def extendDistortion01 (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else h t

/-- Definitional expansion of `extendDistortion01`. -/
lemma extendDistortion01_def (h : ℝ → ℝ) :
    extendDistortion01 h = fun t ↦ if t ≤ 0 then 0 else if 1 ≤ t then 1 else h t :=
  rfl

/-- Pointwise evaluation of `extendDistortion01`. -/
@[grind =]
lemma extendDistortion01_apply (h : ℝ → ℝ) (t : ℝ) :
    extendDistortion01 h t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else h t :=
  rfl

/-- On `[0, 1]`, `extendDistortion01 h` agrees with `h` whenever `h 0 = 0` and `h 1 = 1`. -/
theorem extendDistortion01_eqOn_Icc {h : ℝ → ℝ} (h0 : h 0 = 0) (h1 : h 1 = 1) :
    Set.EqOn (extendDistortion01 h) h (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  rw [extendDistortion01_apply]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [h0]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [h1]
    · rw [ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs ht0.not_ge),
        ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs ht1.not_ge)]

/-- Every right-continuous admissible distortion extends to a canonical `ProbabilityTheory.IsCdf`
on `ℝ`. -/
theorem extendDistortion01_isCdf {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h) :
    ProbabilityTheory.IsCdf (extendDistortion01 h) := by
  have ha := hh.isAdmissibleDistortion
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx0 : x ≤ 0
    · rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd hx0 h_abs)]
      by_cases hy0 : y ≤ 0
      · rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy0 h_abs)]
      · by_cases hy1 : 1 ≤ y
        · rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy0),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy1 h_abs)]
          exact zero_le_one
        · rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy0),
            ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy1)]
          exact ha.nonneg ⟨(not_le.mp hy0).le, (not_le.mp hy1).le⟩
    · by_cases hx1 : 1 ≤ x
      · have hy1 : 1 ≤ y := hx1.trans hxy
        have hy0 : ¬ y ≤ 0 := fun h ↦ by linarith
        rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hx0),
          ite_eq_left_iff.mpr (fun h_abs ↦ absurd hx1 h_abs),
          extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy0),
          ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy1 h_abs)]
      · have hy0 : ¬ y ≤ 0 := fun h ↦ hx0 (hxy.trans h)
        by_cases hy1 : 1 ≤ y
        · rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hx0),
            ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hx1),
            extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy0),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy1 h_abs)]
          exact ha.le_one ⟨(not_le.mp hx0).le, (not_le.mp hx1).le⟩
        · rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hx0),
            ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hx1),
            extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy0),
            ite_eq_right_iff.mpr (fun h_abs ↦ absurd h_abs hy1)]
          exact ha.monotoneOn ⟨(not_le.mp hx0).le, (not_le.mp hx1).le⟩
            ⟨(not_le.mp hy0).le, (not_le.mp hy1).le⟩ hxy
  · intro x
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with y hy
        rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy.le h_abs)]
      · rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd hx0.le h_abs)]
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto (extendDistortion01 h) (𝓝[>] 0) (𝓝 (extendDistortion01 h 0))
      rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd le_rfl h_abs)]
      refine ha.tendsto_nhdsGT_zero.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
      exact (extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨hy.1.le, hy.2.le⟩).symm
    · by_cases hx1 : x < 1
      · refine (hh.continuousWithinAt_Ici ⟨hx0.le, hx1⟩).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx1))]
            with y ⟨hyx, hy1⟩
          exact extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one
            ⟨(hx0.trans_le hyx).le, hy1.le⟩
        · exact extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨hx0.le, hx1.le⟩
      · have hx1' : 1 ≤ x := not_lt.mp hx1
        refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hy1 : 1 ≤ y := hx1'.trans hy
          rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ by linarith [hy1]),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd hy1 h_abs)]
        · rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ by linarith [hx1']),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd hx1' h_abs)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [extendDistortion01_apply, ite_eq_left_iff.mpr (fun h_abs ↦ absurd ht h_abs)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [extendDistortion01_apply, ite_eq_right_iff.mpr (fun h_abs ↦ by linarith [ht]),
      ite_eq_left_iff.mpr (fun h_abs ↦ absurd ht h_abs)]

/-- **Definition 17 (`def:distortion-risk-measure`)**: Distortion risk measure family induced by `h`
via the Choquet integral `∫₀^∞ (1 - h(F(τ))) dτ - ∫_{-∞}^0 h(F(τ)) dτ`, guarded when either tail
integral fails to be Lebesgue integrable so totalized Bochner subtraction never splits `A - ∞` into
`A - 0`. -/
@[expose] def distortionRiskFamily (h : ℝ → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  lawInvariantFamilyOfRealRisk fun ν ↦
    @ite ℝ
      (IntegrableOn (fun τ ↦ 1 - h (cdf ν τ)) (Set.Ioi (0 : ℝ)) ∧
        IntegrableOn (fun τ ↦ h (cdf ν τ)) (Set.Iic (0 : ℝ)))
      (Classical.propDecidable _)
      ((∫ τ in Set.Ioi (0 : ℝ), 1 - h (cdf ν τ)) - (∫ τ in Set.Iic (0 : ℝ), h (cdf ν τ)))
      0

/-- Definitional expansion of `distortionRiskFamily`. -/
lemma distortionRiskFamily_def (h : ℝ → ℝ) :
    (distortionRiskFamily (n := n) h) =
      lawInvariantFamilyOfRealRisk fun ν ↦
        @ite ℝ
          (IntegrableOn (fun τ ↦ 1 - h (cdf ν τ)) (Set.Ioi (0 : ℝ)) ∧
            IntegrableOn (fun τ ↦ h (cdf ν τ)) (Set.Iic (0 : ℝ)))
          (Classical.propDecidable _)
          ((∫ τ in Set.Ioi (0 : ℝ), 1 - h (cdf ν τ)) - (∫ τ in Set.Iic (0 : ℝ), h (cdf ν τ)))
          0 :=
  rfl

/-- Pointwise evaluation of `distortionRiskFamily`. -/
@[grind =]
lemma distortionRiskFamily_apply (h : ℝ → ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    distortionRiskFamily h Q ℓ =
      @ite ℝ
        (IntegrableOn (fun τ ↦ 1 - h (cdf (Q.map ℓ) τ)) (Set.Ioi (0 : ℝ)) ∧
          IntegrableOn (fun τ ↦ h (cdf (Q.map ℓ) τ)) (Set.Iic (0 : ℝ)))
        (Classical.propDecidable _)
        ((∫ τ in Set.Ioi (0 : ℝ), 1 - h (cdf (Q.map ℓ) τ)) -
          (∫ τ in Set.Iic (0 : ℝ), h (cdf (Q.map ℓ) τ)))
        0 :=
  rfl

/-- Unconditional Choquet-integral evaluation of `distortionRiskFamily` when both tail integrals
are finite. -/
theorem distortionRiskFamily_eq_of_integrableOn (h : ℝ → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (h_pos : IntegrableOn (fun τ ↦ 1 - h (cdf (Q.map ℓ) τ)) (Set.Ioi (0 : ℝ)))
    (h_neg : IntegrableOn (fun τ ↦ h (cdf (Q.map ℓ) τ)) (Set.Iic (0 : ℝ))) :
    distortionRiskFamily h Q ℓ =
      (∫ τ in Set.Ioi (0 : ℝ), 1 - h (cdf (Q.map ℓ) τ)) -
        (∫ τ in Set.Iic (0 : ℝ), h (cdf (Q.map ℓ) τ)) := by
  rw [distortionRiskFamily_apply]
  split_ifs with h_int
  · rfl
  · exact absurd ⟨h_pos, h_neg⟩ h_int

/-- When either tail integral fails to be integrable, `distortionRiskFamily` evaluates to `0`. -/
theorem distortionRiskFamily_eq_zero_of_not_integrableOn (h : ℝ → ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (h_not : ¬ (IntegrableOn (fun τ ↦ 1 - h (cdf (Q.map ℓ) τ)) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun τ ↦ h (cdf (Q.map ℓ) τ)) (Set.Iic (0 : ℝ)))) :
    distortionRiskFamily h Q ℓ = 0 := by
  rw [distortionRiskFamily_apply]
  split_ifs
  rfl

/-- `distortionRiskFamily h` is law-invariant on every family of distributions. -/
theorem isLawInvariantFamily_distortionRiskFamily (h : ℝ → ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (distortionRiskFamily h) :=
  isLawInvariantFamily_ofRealRisk M_set _

/-- The Lebesgue–Stieltjes probability measure associated with `extendDistortion01 h`
concentrates on the open unit interval `(0, 1)`. -/
theorem ae_mem_Ioo_extendDistortion_measure {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h) :
    ∀ᵐ u ∂(extendDistortion01_isCdf hh).toStieltjesFunction.measure, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcdf := extendDistortion01_isCdf hh
  have ha := hh.isAdmissibleDistortion
  set f := hcdf.toStieltjesFunction
  have hf_coe : (f : ℝ → ℝ) = extendDistortion01 h := hcdf.coe_toStieltjesFunction
  have hIic0 : f.measure (Set.Iic (0 : ℝ)) = 0 := by
    rw [StieltjesFunction.measure_Iic f (hf_coe ▸ hcdf.tendsto_atBot) (0 : ℝ), hf_coe]
    norm_num [extendDistortion01_apply]
  have hIoi1 : f.measure (Set.Ioi (1 : ℝ)) = 0 := by
    rw [StieltjesFunction.measure_Ioi f (hf_coe ▸ hcdf.tendsto_atTop) (1 : ℝ), hf_coe]
    norm_num [extendDistortion01_apply]
  have hlim1 : Function.leftLim (f : ℝ → ℝ) (1 : ℝ) = 1 := by
    refine leftLim_eq_of_tendsto (ha.tendsto_nhdsLT_one.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [hf_coe]
    exact (extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨ht.1.le, ht.2.le⟩).symm
  have hsing1 : f.measure ({(1 : ℝ)}) = 0 := by
    rw [StieltjesFunction.measure_singleton f (1 : ℝ), hlim1, hf_coe]
    norm_num [extendDistortion01_apply]
  have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ⊆ Set.Iic (0 : ℝ) ∪ ({(1 : ℝ)} ∪ Set.Ioi (1 : ℝ)) := by
    intro u hu
    rw [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
    rcases hu with hu0 | hu1
    · exact Or.inl hu0
    · rcases eq_or_lt_of_le hu1 with rfl | hu1'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hu1')
  have hzero : f.measure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    calc f.measure (Set.Ioo (0 : ℝ) 1)ᶜ
        ≤ f.measure (Set.Iic (0 : ℝ) ∪ ({(1 : ℝ)} ∪ Set.Ioi (1 : ℝ))) := measure_mono hsub
      _ ≤ f.measure (Set.Iic (0 : ℝ)) + f.measure ({(1 : ℝ)} ∪ Set.Ioi (1 : ℝ)) :=
          measure_union_le _ _
      _ ≤ f.measure (Set.Iic (0 : ℝ)) + (f.measure {(1 : ℝ)} + f.measure (Set.Ioi (1 : ℝ))) :=
          add_le_add le_rfl (measure_union_le _ _)
      _ = 0 := by rw [hIic0, hsing1, hIoi1]; simp
  exact mem_ae_iff.mpr hzero

/-- Distorted CDF identity (`eq:rep`, `arxiv.tex:797`): pushing the quantile function `ν.quantile`
forward along the Stieltjes measure of `h` yields a probability distribution whose CDF is
`h ∘ cdf ν`. -/
theorem cdf_map_quantile_distortion {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (ν : Measure ℝ) (τ : ℝ) :
    cdf ((extendDistortion01_isCdf hh).toStieltjesFunction.measure.map ν.quantile) τ =
      h (cdf ν τ) := by
  have hcdf := extendDistortion01_isCdf hh
  have ha := hh.isAdmissibleDistortion
  set μ_h := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  have hq_meas : Measurable ν.quantile := Measure.measurable_quantile ν
  have _ : IsProbabilityMeasure (μ_h.map ν.quantile) := isProb_map_meas_of_prob hq_meas
  have hae := ae_mem_Ioo_extendDistortion_measure hh
  have hset1 : μ_h (ν.quantile ⁻¹' Set.Iic τ) =
      μ_h (ν.quantile ⁻¹' Set.Iic τ ∩ Set.Ioo (0 : ℝ) 1) := by
    refine measure_congr ?_
    filter_upwards [hae] with u hu
    simp [hu]
  have heq : ν.quantile ⁻¹' Set.Iic τ ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Iic (cdf ν τ) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo]
    exact ⟨fun ⟨h1, hu⟩ ↦ ⟨(Measure.quantile_le_iff ν hu.1 hu.2).mp h1, hu⟩,
      fun ⟨h1, hu⟩ ↦ ⟨(Measure.quantile_le_iff ν hu.1 hu.2).mpr h1, hu⟩⟩
  have hset2 : μ_h (Set.Iic (cdf ν τ) ∩ Set.Ioo (0 : ℝ) 1) = μ_h (Set.Iic (cdf ν τ)) := by
    refine (measure_congr ?_).symm
    filter_upwards [hae] with u hu
    simp [hu]
  rw [cdf_eq_real, Measure.real, Measure.map_apply hq_meas measurableSet_Iic, hset1, heq, hset2,
    ← Measure.real, ← cdf_eq_real, hcdf.cdf_measure]
  exact extendDistortion01_eqOn_Icc ha.apply_zero ha.apply_one ⟨cdf_nonneg ν τ, cdf_le_one ν τ⟩

private lemma layercake_tail_iff_and_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (IntegrableOn (fun τ ↦ 1 - cdf ρ τ) (Set.Ioi (0 : ℝ)) ↔
      Integrable (fun x : ℝ ↦ max x 0) ρ) ∧
    (IntegrableOn (fun τ ↦ cdf ρ τ) (Set.Iic (0 : ℝ)) ↔
      Integrable (fun x : ℝ ↦ max (-x) 0) ρ) ∧
    (IntegrableOn (fun τ ↦ 1 - cdf ρ τ) (Set.Ioi (0 : ℝ)) →
      ∫ τ in Set.Ioi (0 : ℝ), 1 - cdf ρ τ = ∫ x : ℝ, max x 0 ∂ρ) ∧
    (IntegrableOn (fun τ ↦ cdf ρ τ) (Set.Iic (0 : ℝ)) →
      ∫ τ in Set.Iic (0 : ℝ), cdf ρ τ = ∫ x : ℝ, max (-x) 0 ∂ρ) := by
  have hm_pos : Measurable (fun x : ℝ ↦ max x (0 : ℝ)) :=
    continuous_id.max continuous_const |>.measurable
  have hm_neg : Measurable (fun x : ℝ ↦ max (-x) (0 : ℝ)) :=
    continuous_neg.max continuous_const |>.measurable
  have hlt_eq : ∫⁻ x : ℝ, ENNReal.ofReal (max x (0 : ℝ)) ∂ρ =
      ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf ρ τ) := by
    rw [lintegral_eq_lintegral_meas_lt (f := fun x : ℝ ↦ max x (0 : ℝ)) ρ
      (.of_forall fun _ ↦ le_max_right _ _) hm_pos.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hset : {a : ℝ | τ < max a 0} = Set.Ioi τ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
      exact ⟨fun h ↦ h.resolve_right hτ.not_gt, Or.inl⟩
    rw [hset, ← Measure.measureReal_Ioi_eq_one_sub_cdf ρ τ, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  have hle_eq : ∫⁻ x : ℝ, ENNReal.ofReal (max (-x) (0 : ℝ)) ∂ρ =
      ∫⁻ τ in Set.Iic (0 : ℝ), ENNReal.ofReal (cdf ρ τ) := by
    rw [lintegral_eq_lintegral_meas_le (f := fun x : ℝ ↦ max (-x) (0 : ℝ)) ρ
      (.of_forall fun _ ↦ le_max_right _ _) hm_neg.aemeasurable]
    have hset_congr : ∫⁻ t in Set.Ioi (0 : ℝ), ρ {a : ℝ | t ≤ max (-a) 0} =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (cdf ρ (-t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hset : {a : ℝ | t ≤ max (-a) 0} = Set.Iic (-t) := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_max_iff]
        exact ⟨fun h ↦ by linarith [h.resolve_right (not_le_of_gt ht)],
          fun h ↦ Or.inl (by linarith)⟩
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
      change ENNReal.ofReal (ρ.real (Set.Iic (-t))) = ENNReal.ofReal (cdf ρ (-t))
      rw [← cdf_eq_real ρ (-t)]
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext t; simp
    have h_lmap := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      measurableEmbedding_neg (Set.Iio (0 : ℝ))
    rw [hpre] at h_lmap
    rw [hset_congr, ← Measure.restrict_congr_set Iio_ae_eq_Iic,
      ← h_lmap.lintegral_comp (f := fun τ ↦ ENNReal.ofReal (cdf ρ τ))
        ((monotone_cdf ρ).measurable.comp measurable_id |>.ennreal_ofReal)]
  have h1_aesm : AEStronglyMeasurable (fun τ ↦ 1 - cdf ρ τ) (volume.restrict (Set.Ioi 0)) :=
    (measurable_const.sub (monotone_cdf ρ).measurable).aestronglyMeasurable
  have h2_aesm : AEStronglyMeasurable (fun τ ↦ cdf ρ τ) (volume.restrict (Set.Iic 0)) :=
    (monotone_cdf ρ).measurable.aestronglyMeasurable
  have h1_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] (fun τ ↦ 1 - cdf ρ τ) :=
    .of_forall fun τ ↦ sub_nonneg.mpr (cdf_le_one ρ τ)
  have h2_nn : 0 ≤ᵐ[volume.restrict (Set.Iic 0)] (fun τ ↦ cdf ρ τ) :=
    .of_forall fun τ ↦ cdf_nonneg ρ τ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable h1_aesm h1_nn, ← hlt_eq,
      lintegral_ofReal_ne_top_iff_integrable hm_pos.aestronglyMeasurable
        (.of_forall fun _ ↦ le_max_right _ _)]
  · rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable h2_aesm h2_nn, ← hle_eq,
      lintegral_ofReal_ne_top_iff_integrable hm_neg.aestronglyMeasurable
        (.of_forall fun _ ↦ le_max_right _ _)]
  · intro _
    rw [integral_eq_lintegral_of_nonneg_ae h1_nn h1_aesm,
      integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ ↦ max x (0 : ℝ))
        (.of_forall fun _ ↦ le_max_right _ _) hm_pos.aestronglyMeasurable, hlt_eq]
  · intro _
    rw [integral_eq_lintegral_of_nonneg_ae h2_nn h2_aesm,
      integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ ↦ max (-x) (0 : ℝ))
        (.of_forall fun _ ↦ le_max_right _ _) hm_neg.aestronglyMeasurable, hle_eq]

/-- Integrability equivalence for `distortionRiskFamily` and the quantile integral against `d h`. -/
theorem integrableOn_distortion_iff_integrable_quantile {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h) (ν : Measure ℝ) :
    (IntegrableOn (fun τ ↦ 1 - h (cdf ν τ)) (Set.Ioi (0 : ℝ)) ∧
      IntegrableOn (fun τ ↦ h (cdf ν τ)) (Set.Iic (0 : ℝ))) ↔
      IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1)
        (extendDistortion01_isCdf hh).toStieltjesFunction.measure := by
  have hcdf := extendDistortion01_isCdf hh
  set μ_h := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  have hq_meas : Measurable ν.quantile := Measure.measurable_quantile ν
  let ρ := μ_h.map ν.quantile
  have _ : IsProbabilityMeasure ρ := isProb_map_meas_of_prob hq_meas
  have hcong1 : (fun τ ↦ 1 - h (cdf ν τ)) = fun τ ↦ 1 - cdf ρ τ := by
    ext τ; rw [cdf_map_quantile_distortion hh ν τ]
  have hcong2 : (fun τ ↦ h (cdf ν τ)) = fun τ ↦ cdf ρ τ := by
    ext τ; rw [cdf_map_quantile_distortion hh ν τ]
  obtain ⟨hiff1, hiff2, _, _⟩ := layercake_tail_iff_and_eq ρ
  rw [hcong1, hcong2, hiff1, hiff2]
  have hae := ae_mem_Ioo_extendDistortion_measure hh
  have h_res : μ_h.restrict (Set.Ioo (0 : ℝ) 1) = μ_h :=
    Measure.restrict_eq_self_of_ae_mem hae
  rw [IntegrableOn, h_res]
  change _ ↔ Integrable (id ∘ ν.quantile) μ_h
  rw [← integrable_map_measure aestronglyMeasurable_id hq_meas.aemeasurable]
  refine ⟨fun ⟨hp, hn⟩ ↦ ?_, fun hid ↦ ?_⟩
  · have hid_eq : (id : ℝ → ℝ) = fun x : ℝ ↦ max x 0 - max (-x) 0 := by
      ext x; rcases le_total x 0 with hx | hx <;> simp [hx]
    rw [hid_eq]; exact hp.sub hn
  · refine ⟨?_, ?_⟩
    · refine hid.norm.mono' (continuous_id.max continuous_const).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self x) (abs_nonneg x)
    · refine hid.norm.mono' (continuous_neg.max continuous_const).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs x) (abs_nonneg x)

/-- **Equation `eq:rep` (`arxiv.tex:793–797`)**: For any right-continuous admissible
distortion `h`, `distortionRiskFamily h Q ℓ` equals both the Lebesgue–Stieltjes quantile integral
`∫ τ in (0, 1), (Q.map ℓ).quantile τ dh(τ)` and the expectation `∫ τ, τ d(h ∘ F)` under the
distorted law `(extendDistortion01_isCdf hh).toStieltjesFunction.measure.map (Q.map ℓ).quantile`. -/
theorem distortionRiskFamily_eq_stieltjes {h : ℝ → ℝ} (hh : IsRightContinuousDistortion h)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    distortionRiskFamily h Q ℓ =
        ∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ
          ∂(extendDistortion01_isCdf hh).toStieltjesFunction.measure ∧
      distortionRiskFamily h Q ℓ =
        ∫ τ, τ ∂((extendDistortion01_isCdf hh).toStieltjesFunction.measure.map
          (Q.map ℓ).quantile) := by
  have hcdf := extendDistortion01_isCdf hh
  set μ_h := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  set ν := Q.map ℓ
  have hq_meas : Measurable ν.quantile := Measure.measurable_quantile ν
  set ρ := μ_h.map ν.quantile
  have _ : IsProbabilityMeasure ρ := isProb_map_meas_of_prob hq_meas
  have hres : μ_h.restrict (Set.Ioo (0 : ℝ) 1) = μ_h :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_extendDistortion_measure hh)
  have hq_int_map : ∫ τ in Set.Ioo (0 : ℝ) 1, ν.quantile τ ∂μ_h = ∫ τ : ℝ, τ ∂ρ := by
    rw [hres]
    change ∫ τ, id (ν.quantile τ) ∂μ_h = ∫ τ, id τ ∂(μ_h.map ν.quantile)
    exact (integral_map hq_meas.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hq_int_map]
  refine ⟨?_, ?_⟩ <;>
  · rw [distortionRiskFamily_apply]
    split_ifs with hint
    · have hcong1 : (fun τ ↦ 1 - h (cdf ν τ)) = fun τ ↦ 1 - cdf ρ τ := by
        ext τ; rw [cdf_map_quantile_distortion hh ν τ]
      have hcong2 : (fun τ ↦ h (cdf ν τ)) = fun τ ↦ cdf ρ τ := by
        ext τ; rw [cdf_map_quantile_distortion hh ν τ]
      obtain ⟨hiff1, hiff2, heq1, heq2⟩ := layercake_tail_iff_and_eq ρ
      rw [hcong1] at hint ⊢; rw [hcong2] at hint ⊢
      have hp := hiff1.mp hint.1
      have hn := hiff2.mp hint.2
      rw [heq1 hint.1, heq2 hint.2, ← integral_sub hp hn]
      congr 1; ext x; rcases le_total x 0 with hx | hx <;> simp [hx]
    · have hid_not : ¬ Integrable (id : ℝ → ℝ) ρ := by
        intro hid
        rw [integrable_map_measure aestronglyMeasurable_id hq_meas.aemeasurable] at hid
        have h1 : IntegrableOn ν.quantile (Set.Ioo (0 : ℝ) 1) μ_h := by
          rw [IntegrableOn, hres]; exact hid
        exact hint ((integrableOn_distortion_iff_integrable_quantile hh ν).mpr h1)
      exact (integral_undef hid_not).symm

/-- The identity distortion `h(τ) = τ` is right-continuous and admissible (`arxiv.tex:798`). -/
theorem isRightContinuousDistortion_id : IsRightContinuousDistortion id :=
  ⟨⟨fun _ _ _ _ h ↦ h, rfl, rfl, nhdsWithin_le_nhds, nhdsWithin_le_nhds⟩,
    fun _ _ ↦ continuous_id.continuousWithinAt⟩

/-- The identity distortion `h(τ) = τ` induces the ordinary expectation (`arxiv.tex:798`). -/
theorem distortionRiskFamily_id (Q : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure Q] {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) :
    distortionRiskFamily id Q ℓ = ∫ ξ, ℓ ξ ∂Q := by
  have hcdf := extendDistortion01_isCdf isRightContinuousDistortion_id
  set μ_id := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  have _ : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; norm_num⟩
  have hcdf_eq : cdf μ_id = cdf (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    ext x
    rw [hcdf.cdf_measure, cdf_eq_real, Measure.real,
      Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    rcases le_or_gt x 0 with hx0 | hx0
    · have h0 : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic] at ht; linarith
      rw [h0, measure_empty, ENNReal.toReal_zero, extendDistortion01_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
    · by_cases hx1 : 1 ≤ x
      · have h1 : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = Set.Ioo (0 : ℝ) 1 :=
          Set.inter_eq_left.mpr fun t ht ↦ ht.2.le.trans hx1
        rw [h1, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
          extendDistortion01_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.not_ge),
          ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
      · have h01 : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x = Set.Ioc (0 : ℝ) x := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt (not_le.mp hx1)⟩, h2⟩⟩
        rw [h01, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0.le, extendDistortion01_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.not_ge),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]; rfl
  have hμ_eq : μ_id = volume.restrict (Set.Ioo (0 : ℝ) 1) := Measure.eq_of_cdf _ _ hcdf_eq
  have heq := (distortionRiskFamily_eq_stieltjes isRightContinuousDistortion_id Q ℓ).1
  change distortionRiskFamily id Q ℓ = ∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ ∂μ_id at heq
  rw [heq, hμ_eq, Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
  have _ : IsProbabilityMeasure (Q.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).mpr ‹_›
  rw [Measure.setIntegral_quantile_eq_integral]
  exact integral_map hℓ.aemeasurable continuous_id.aestronglyMeasurable

/-- The indicator step distortion `1_{[1-β, 1]}` for `VaR_β` (`β ∈ (0, 1)`) is right-continuous
and admissible (`arxiv.tex:798`). -/
theorem isRightContinuousDistortion_var {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsRightContinuousDistortion (fun τ ↦ if 1 - β ≤ τ then (1 : ℝ) else 0) := by
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  refine ⟨⟨fun x _ y _ hxy ↦ ?_, ?_, ?_, ?_, ?_⟩, fun t _ ↦ ?_⟩
  · dsimp only; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans hxy) h2
    · exact zero_le_one
    · exact le_rfl
  · simp [h1β.1.not_ge]
  · simp [h1β.2.le]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h1β.1] with τ hτ
    exact (ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [hτ.2]).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h1β.2] with τ hτ
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hτ.1.le h).symm
  · by_cases hlt : t < 1 - β
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with τ hτ
        exact ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [Set.mem_Iio.mp hτ]
      · exact ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith [hlt]
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact ite_eq_left_iff.mpr fun h ↦ absurd ((not_lt.mp hlt).trans hτ) h
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp hlt) h

/-- The step distortion `1_{[1-β, 1]}` induces `varRiskFamily β` (`arxiv.tex:798`). -/
theorem distortionRiskFamily_var {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    distortionRiskFamily (fun τ ↦ if 1 - β ≤ τ then (1 : ℝ) else 0) Q ℓ =
      varRiskFamily β Q ℓ := by
  have hrc := isRightContinuousDistortion_var hβ
  have hcdf := extendDistortion01_isCdf hrc
  set μ_v := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hcdf_eq : cdf μ_v = cdf (Measure.dirac (1 - β)) := by
    ext x
    rw [hcdf.cdf_measure, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      extendDistortion01_apply]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hnot : ¬ (1 - β ≤ x) := by linarith [h1β.1]
      simp [hx0, hnot]
    · by_cases hx1 : 1 ≤ x
      · have hle : 1 - β ≤ x := h1β.2.le.trans hx1
        simp [hx0.not_ge, hx1, hle]
      · simp only [hx0.not_ge, hx1, ↓reduceIte, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
        by_cases h : 1 - β ≤ x <;> simp [h]
  have hμ_eq : μ_v = Measure.dirac (1 - β) := Measure.eq_of_cdf _ _ hcdf_eq
  have heq := (distortionRiskFamily_eq_stieltjes hrc Q ℓ).1
  change distortionRiskFamily _ Q ℓ = ∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ ∂μ_v at heq
  have hae : ∀ᵐ x ∂Measure.dirac (1 - β), x ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_dirac_iff measurableSet_Ioo).mpr h1β
  rw [heq, hμ_eq, Measure.restrict_eq_self_of_ae_mem hae, integral_dirac, varRiskFamily_apply]

/-- The piecewise-linear distortion `max (τ - 1 + β) 0 / β` for `CVaR_β` (`β ∈ (0, 1)`) is
right-continuous and admissible (`arxiv.tex:798`). -/
theorem isRightContinuousDistortion_cvar {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    IsRightContinuousDistortion (fun τ ↦ max (τ - 1 + β) 0 / β) := by
  have hcont : Continuous (fun τ : ℝ ↦ max (τ - 1 + β) 0 / β) := by fun_prop
  have h0 : max ((0 : ℝ) - 1 + β) 0 / β = 0 := by
    rw [max_eq_right (by linarith [hβ.2]), zero_div]
  have h1 : max ((1 : ℝ) - 1 + β) 0 / β = 1 := by
    rw [show (1 : ℝ) - 1 + β = β by ring, max_eq_left hβ.1.le, div_self hβ.1.ne']
  refine ⟨⟨fun x _ y _ hxy ↦ ?_, h0, h1, ?_, ?_⟩, fun t _ ↦ hcont.continuousWithinAt⟩
  · exact div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) hβ.1.le
  · simpa only [h0] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · simpa only [h1] using
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

/-- The distortion `max (τ - 1 + β) 0 / β` induces `cvarRiskFamily β` (`arxiv.tex:798`). -/
theorem distortionRiskFamily_cvar {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    distortionRiskFamily (fun τ ↦ max (τ - 1 + β) 0 / β) Q ℓ = cvarRiskFamily β Q ℓ := by
  have hrc := isRightContinuousDistortion_cvar hβ
  have hcdf := extendDistortion01_isCdf hrc
  set μ_c := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  set μ₀ : Measure ℝ := ENNReal.ofReal β⁻¹ • volume.restrict (Set.Ioo (1 - β) 1)
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  have hprob0 : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioo, sub_sub_cancel,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hβ.1.le), inv_mul_cancel₀ hβ.1.ne', ENNReal.ofReal_one]⟩
  have hcdf_eq : cdf μ_c = cdf μ₀ := by
    ext x
    rw [hcdf.cdf_measure, cdf_eq_real, Measure.real,
      show μ₀ = ENNReal.ofReal β⁻¹ • volume.restrict (Set.Ioo (1 - β) 1) from rfl,
      smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic, Set.inter_comm,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hβ.1.le), extendDistortion01_apply]
    rcases le_or_gt x 0 with hx0 | hx0
    · have h0 : Set.Ioo (1 - β) 1 ∩ Set.Iic x = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic] at ht; linarith [h1β.1]
      simp [hx0, h0]
    · by_cases hx1 : 1 ≤ x
      · have h1 : Set.Ioo (1 - β) 1 ∩ Set.Iic x = Set.Ioo (1 - β) 1 :=
          Set.inter_eq_left.mpr fun t ht ↦ ht.2.le.trans hx1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.not_ge),
          ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
          h1, Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hβ.1.le,
          inv_mul_cancel₀ hβ.1.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.not_ge),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]
        by_cases h1βx : 1 - β ≤ x
        · have hset : Set.Ioo (1 - β) 1 ∩ Set.Iic x = Set.Ioc (1 - β) x := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt (not_le.mp hx1)⟩, h2⟩⟩
          rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
            max_eq_left (by linarith), div_eq_inv_mul]; ring
        · have h0 : Set.Ioo (1 - β) 1 ∩ Set.Iic x = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ by
            simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic] at ht; linarith
          rw [h0, measure_empty, ENNReal.toReal_zero, mul_zero,
            max_eq_right (by linarith), zero_div]
  have hμ_eq : μ_c = μ₀ := Measure.eq_of_cdf _ _ hcdf_eq
  have heq := (distortionRiskFamily_eq_stieltjes hrc Q ℓ).1
  change distortionRiskFamily _ Q ℓ = ∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ ∂μ_c at heq
  rw [heq, hμ_eq]
  simp only [μ₀, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hβ.1.le),
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo h1β.1.le le_rfl), cvarRiskFamily_apply]

/-- For any right-continuous admissible distortion `h`, `distortionRiskFamily h Q` is
translation-invariant on losses whose quantile function is integrable against the Stieltjes
measure induced by `extendDistortion01 h`. -/
theorem distortionRiskFamily_add_const {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : AEMeasurable ℓ Q)
    (hint : IntegrableOn (Q.map ℓ).quantile (Set.Ioo (0 : ℝ) 1)
      (extendDistortion01_isCdf hh).toStieltjesFunction.measure)
    (c : ℝ) :
    distortionRiskFamily h Q (fun x ↦ ℓ x + c) = distortionRiskFamily h Q ℓ + c := by
  have hcdf := extendDistortion01_isCdf hh
  set μ_h := hcdf.toStieltjesFunction.measure
  have _ := hcdf.isProbabilityMeasure_measure
  set ℓ' := hℓ.mk ℓ
  have hm : Measurable ℓ' := hℓ.measurable_mk
  have hae : ℓ =ᵐ[Q] ℓ' := hℓ.ae_eq_mk
  have hmap_eq : Q.map ℓ = Q.map ℓ' := Measure.map_congr hae
  have hmap_add : Q.map (fun x ↦ ℓ x + c) = (Q.map ℓ').map (fun y ↦ y + c) := by
    have hcongr : Q.map (fun x ↦ ℓ x + c) = Q.map (fun x ↦ ℓ' x + c) :=
      Measure.map_congr (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact (Measure.map_map (measurable_id.add_const c) hm).symm
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  have hq_eq : Set.EqOn (Q.map (fun x ↦ ℓ x + c)).quantile
      (fun τ ↦ (Q.map ℓ).quantile τ + c) (Set.Ioo (0 : ℝ) 1) := by
    intro τ hτ
    rw [hmap_add, hmap_eq]
    exact Measure.quantile_map_of_monotone (monotone_id.add_const c)
      (continuous_id.add continuous_const) hτ.1 hτ.2
  have hrestrict : μ_h.restrict (Set.Ioo (0 : ℝ) 1) = μ_h :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioo_extendDistortion_measure hh)
  have hint' : Integrable (Q.map ℓ).quantile μ_h := by
    rw [← hrestrict]
    exact hint.integrable
  rw [(distortionRiskFamily_eq_stieltjes hh Q (fun x ↦ ℓ x + c)).1,
    (distortionRiskFamily_eq_stieltjes hh Q ℓ).1,
    setIntegral_congr_fun measurableSet_Ioo hq_eq]
  change ∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ + c ∂μ_h =
    (∫ τ in Set.Ioo (0 : ℝ) 1, (Q.map ℓ).quantile τ ∂μ_h) + c
  rw [hrestrict, integral_add hint' (integrable_const c), integral_const, smul_eq_mul]
  simp [Measure.real, measure_univ]

/-- For any right-continuous admissible distortion `h`, `distortionRiskFamily h Q` is
positively homogeneous on `Q`-almost-everywhere-measurable losses. -/
theorem distortionRiskFamily_const_mul_of_nonneg {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : AEMeasurable ℓ Q)
    {c : ℝ} (hc : 0 ≤ c) :
    distortionRiskFamily h Q (fun x ↦ c * ℓ x) = c * distortionRiskFamily h Q ℓ := by
  set ℓ' := hℓ.mk ℓ
  have hm : Measurable ℓ' := hℓ.measurable_mk
  have hae : ℓ =ᵐ[Q] ℓ' := hℓ.ae_eq_mk
  have hmap_eq : Q.map ℓ = Q.map ℓ' := Measure.map_congr hae
  have hmap_mul : Q.map (fun x ↦ c * ℓ x) = (Q.map ℓ').map (fun y ↦ c * y) := by
    have hcongr : Q.map (fun x ↦ c * ℓ x) = Q.map (fun x ↦ c * ℓ' x) :=
      Measure.map_congr (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact (Measure.map_map (measurable_id.const_mul c) hm).symm
  have _ : IsProbabilityMeasure (Q.map ℓ') := isProb_map_meas_of_prob hm
  have hq_eq : Set.EqOn (Q.map (fun x ↦ c * ℓ x)).quantile
      (fun τ ↦ c * (Q.map ℓ).quantile τ) (Set.Ioo (0 : ℝ) 1) := by
    intro τ hτ
    rw [hmap_mul, hmap_eq]
    exact Measure.quantile_map_const_mul hc hτ.1 hτ.2
  rw [(distortionRiskFamily_eq_stieltjes hh Q (fun x ↦ c * ℓ x)).1,
    (distortionRiskFamily_eq_stieltjes hh Q ℓ).1,
    setIntegral_congr_fun measurableSet_Ioo hq_eq, integral_const_mul]

/-- For any right-continuous admissible distortion `h`, `distortionRiskFamily h Q` is monotone
with respect to `Q`-a.e. inequality on losses whose quantile functions are integrable against
the Stieltjes measure induced by `extendDistortion01 h`. -/
theorem distortionRiskFamily_mono_of_ae_le {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hℓ₁ : AEMeasurable ℓ₁ Q) (hℓ₂ : AEMeasurable ℓ₂ Q)
    (hint₁ : IntegrableOn (Q.map ℓ₁).quantile (Set.Ioo (0 : ℝ) 1)
      (extendDistortion01_isCdf hh).toStieltjesFunction.measure)
    (hint₂ : IntegrableOn (Q.map ℓ₂).quantile (Set.Ioo (0 : ℝ) 1)
      (extendDistortion01_isCdf hh).toStieltjesFunction.measure)
    (hle : ℓ₁ ≤ᵐ[Q] ℓ₂) :
    distortionRiskFamily h Q ℓ₁ ≤ distortionRiskFamily h Q ℓ₂ := by
  set ℓ₁' := hℓ₁.mk ℓ₁
  set ℓ₂' := hℓ₂.mk ℓ₂
  have hm₁ : Measurable ℓ₁' := hℓ₁.measurable_mk
  have hm₂ : Measurable ℓ₂' := hℓ₂.measurable_mk
  have hae₁ : ℓ₁ =ᵐ[Q] ℓ₁' := hℓ₁.ae_eq_mk
  have hae₂ : ℓ₂ =ᵐ[Q] ℓ₂' := hℓ₂.ae_eq_mk
  have hmap₁ : Q.map ℓ₁ = Q.map ℓ₁' := Measure.map_congr hae₁
  have hmap₂ : Q.map ℓ₂ = Q.map ℓ₂' := Measure.map_congr hae₂
  have _ : IsProbabilityMeasure (Q.map ℓ₁') := isProb_map_meas_of_prob hm₁
  have _ : IsProbabilityMeasure (Q.map ℓ₂') := isProb_map_meas_of_prob hm₂
  have hle' : ℓ₁' ≤ᵐ[Q] ℓ₂' := by
    filter_upwards [hae₁, hae₂, hle] with ω h1 h2 h3
    linarith
  have hcdf_le : ∀ x : ℝ, cdf (Q.map ℓ₂') x ≤ cdf (Q.map ℓ₁') x := by
    intro x
    rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
      Measure.map_apply hm₂ measurableSet_Iic, Measure.map_apply hm₁ measurableSet_Iic]
    refine ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ?_)
    exact hle'.mono fun ω hω h2 ↦ hω.trans h2
  have hq_le : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (Q.map ℓ₁).quantile τ ≤ (Q.map ℓ₂).quantile τ := by
    intro τ hτ
    rw [hmap₁, hmap₂]
    exact (Measure.cdf_le_iff_quantile_le (Q.map ℓ₁') (Q.map ℓ₂')).mp hcdf_le τ hτ.1 hτ.2
  rw [(distortionRiskFamily_eq_stieltjes hh Q ℓ₁).1,
    (distortionRiskFamily_eq_stieltjes hh Q ℓ₂).1]
  exact setIntegral_mono_on hint₁ hint₂ measurableSet_Ioo hq_le

/-- If a right-continuous admissible distortion `h` is Lipschitz on `[0, 1]` with constant
`C ≥ 0`, then its induced Stieltjes measure is dominated by `ENNReal.ofReal C • volume`. -/
theorem extendDistortion01_measure_le_smul_volume {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → h b - h a ≤ C * (b - a)) :
    (extendDistortion01_isCdf hh).toStieltjesFunction.measure ≤
      ENNReal.ofReal C • (volume : Measure ℝ) := by
  have hcdf := extendDistortion01_isCdf hh
  set sf := hcdf.toStieltjesFunction
  set μ_h := sf.measure
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have h_eq : ∀ x : ℝ, extendDistortion01 h x = h (clamp x) := by
    intro x
    rw [extendDistortion01_apply]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hcl : clamp x = 0 := by
        simp [clamp, min_eq_right (hx0.trans zero_le_one), hx0]
      simp [hx0, hcl, hh.1.2.1]
    · by_cases hx1 : 1 ≤ x
      · have hcl : clamp x = 1 := by simp [clamp, min_eq_left hx1]
        simp [hx0.not_ge, hx1, hcl, hh.1.2.2.1]
      · have hcl : clamp x = x := by
          simp [clamp, min_eq_right (not_le.mp hx1).le, hx0.le]
        simp [hx0.not_ge, hx1, hcl]
  have h_diff : ∀ {a b : ℝ}, a ≤ b →
      extendDistortion01 h b - extendDistortion01 h a ≤ C * (b - a) := by
    intro a b hab
    rw [h_eq b, h_eq a]
    have hcl_mono : clamp a ≤ clamp b := max_le_max_left 0 (min_le_min_left 1 hab)
    have hcl_diff : clamp b - clamp a ≤ b - a := by
      simp only [clamp, min_def, max_def]
      split_ifs <;> linarith
    exact (hLip (clamp a) (clamp b) (hclamp_mem a).1 hcl_mono (hclamp_mem b).2).trans
      (mul_le_mul_of_nonneg_left hcl_diff hC)
  let sf_rem : StieltjesFunction ℝ :=
    { toFun := fun x ↦ C * x - sf x
      mono' := by
        intro a b hab
        have hbd := h_diff hab
        have hcoe : ∀ x, sf x = extendDistortion01 h x := fun x ↦
          congr_fun hcdf.coe_toStieltjesFunction x
        change C * a - sf a ≤ C * b - sf b
        rw [hcoe a, hcoe b]
        linarith
      right_continuous' := fun x ↦
        (Continuous.continuousWithinAt (by fun_prop)).sub (sf.right_continuous' x) }
  have hlf : IsLocallyFiniteMeasure (ENNReal.ofReal C • (volume : Measure ℝ)) := ⟨fun x ↦
    ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [smul_apply, smul_eq_mul, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩⟩
  have heq : ENNReal.ofReal C • (volume : Measure ℝ) = μ_h + sf_rem.measure := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [smul_apply, smul_eq_mul, Real.volume_Ioc, ← ENNReal.ofReal_mul hC,
      add_apply, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc]
    have h1 : 0 ≤ sf b - sf a := sub_nonneg.mpr (sf.mono' hab.le)
    have h2 : 0 ≤ sf_rem b - sf_rem a := sub_nonneg.mpr (sf_rem.mono' hab.le)
    rw [← ENNReal.ofReal_add h1 h2]
    congr 1
    change C * (b - a) = (sf b - sf a) + ((C * b - sf b) - (C * a - sf a))
    ring
  calc
    μ_h ≤ μ_h + sf_rem.measure := Measure.le_add_right le_rfl
    _ = ENNReal.ofReal C • (volume : Measure ℝ) := heq.symm

/-- For a Lipschitz right-continuous admissible distortion `h`, any `ℓ ∈ L²(Q)` has a quantile
function integrable against the Stieltjes measure induced by `extendDistortion01 h` on `(0, 1)`. -/
theorem integrableOn_quantile_distortion_of_memLp {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (hLip : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → h b - h a ≤ C * (b - a))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) :
    IntegrableOn (Q.map ℓ).quantile (Set.Ioo (0 : ℝ) 1)
      (extendDistortion01_isCdf hh).toStieltjesFunction.measure := by
  obtain ⟨C, hC, hLipC⟩ := hLip
  have hμ_le := extendDistortion01_measure_le_smul_volume hh hC hLipC
  have hae_m := hℓ.aestronglyMeasurable.aemeasurable
  set ℓ' := hae_m.mk ℓ
  have hm : Measurable ℓ' := hae_m.measurable_mk
  have hae : ℓ =ᵐ[Q] ℓ' := hae_m.ae_eq_mk
  have hmap : Q.map ℓ = Q.map ℓ' := Measure.map_congr hae
  have _ : IsProbabilityMeasure (Q.map ℓ) := by
    rw [hmap]
    exact isProb_map_meas_of_prob hm
  have hint1 : Integrable ℓ' Q := (hℓ.integrable one_le_two).congr hae
  have hint_id : Integrable id (Q.map ℓ) := by
    rw [hmap]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hint1
  have hq_vol : IntegrableOn (Q.map ℓ).quantile (Set.Ioo (0 : ℝ) 1) volume :=
    (Measure.integrableOn_quantile_iff (Q.map ℓ)).mpr hint_id
  have hq_smul : IntegrableOn (Q.map ℓ).quantile (Set.Ioo (0 : ℝ) 1)
      (ENNReal.ofReal C • (volume : Measure ℝ)) := by
    change Integrable (Q.map ℓ).quantile ((ENNReal.ofReal C • (volume : Measure ℝ)).restrict
      (Set.Ioo (0 : ℝ) 1))
    rw [Measure.restrict_smul]
    exact hq_vol.smul_measure ENNReal.ofReal_ne_top
  exact hq_smul.mono_measure hμ_le

/-- Every Lipschitz right-continuous admissible distortion induces a translation-invariant risk
measure on `L²(Q)`. -/
theorem isTranslationInvariantRisk_distortionRiskFamily_of_lipschitz {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (hLip : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → h b - h a ≤ C * (b - a))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsTranslationInvariantRisk Q (distortionRiskFamily h Q) := by
  intro ℓ hℓ c
  exact distortionRiskFamily_add_const hh Q hℓ.aestronglyMeasurable.aemeasurable
    (integrableOn_quantile_distortion_of_memLp hh hLip Q hℓ) c

/-- Every right-continuous admissible distortion induces a positively homogeneous risk measure
on `L²(Q)`. -/
theorem isPosHomogeneousRisk_distortionRiskFamily {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsPosHomogeneousRisk Q (distortionRiskFamily h Q) := by
  intro ℓ hℓ c hc
  exact distortionRiskFamily_const_mul_of_nonneg hh Q hℓ.aestronglyMeasurable.aemeasurable hc

/-- Every Lipschitz right-continuous admissible distortion induces a monotone risk measure on
`L²(Q)`. -/
theorem isMonotoneRisk_distortionRiskFamily_of_lipschitz {n : ℕ} {h : ℝ → ℝ}
    (hh : IsRightContinuousDistortion h)
    (hLip : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → h b - h a ≤ C * (b - a))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsMonotoneRisk Q (distortionRiskFamily h Q) := by
  intro ℓ₁ ℓ₂ hℓ₁ hℓ₂ hle
  exact distortionRiskFamily_mono_of_ae_le hh Q hℓ₁.aestronglyMeasurable.aemeasurable
    hℓ₂.aestronglyMeasurable.aemeasurable
    (integrableOn_quantile_distortion_of_memLp hh hLip Q hℓ₁)
    (integrableOn_quantile_distortion_of_memLp hh hLip Q hℓ₂) hle

/-- The CVaR distortion induces a coherent risk measure on `L²(Q)`. -/
theorem isCoherentRisk_distortionRiskFamily_cvar {n : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (distortionRiskFamily (fun τ ↦ max (τ - 1 + β) 0 / β) Q) := by
  have hcoh := isCoherentRisk_cvarRiskFamily hβ Q
  have heq : distortionRiskFamily (fun τ ↦ max (τ - 1 + β) 0 / β) Q = cvarRiskFamily β Q :=
    funext (distortionRiskFamily_cvar hβ Q)
  rwa [heq]

/-- The identity distortion `id` induces a coherent risk measure on `L²(Q)`. -/
theorem isCoherentRisk_distortionRiskFamily_id {n : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    IsCoherentRisk Q (distortionRiskFamily id Q) := by
  obtain ⟨htrans, hpos, hmono, hconv⟩ := isCoherentRisk_expectationRiskFamily Q
  refine ⟨fun ℓ hℓ c ↦ ?_, fun ℓ hℓ c hc ↦ ?_, fun ℓ₁ ℓ₂ hℓ₁ hℓ₂ hle ↦ ?_,
    fun ℓ₁ ℓ₂ hℓ₁ hℓ₂ t ht ↦ ?_⟩
  · have hadd : MemLp (fun x ↦ ℓ x + c) 2 Q := hℓ.add (memLp_const c)
    rw [distortionRiskFamily_id Q (hadd.integrable one_le_two),
      distortionRiskFamily_id Q (hℓ.integrable one_le_two)]
    simpa only [expectationRiskFamily_apply] using htrans ℓ hℓ c
  · have hmul : MemLp (fun x ↦ c * ℓ x) 2 Q := hℓ.const_mul c
    rw [distortionRiskFamily_id Q (hmul.integrable one_le_two),
      distortionRiskFamily_id Q (hℓ.integrable one_le_two)]
    simpa only [expectationRiskFamily_apply] using hpos ℓ hℓ c hc
  · rw [distortionRiskFamily_id Q (hℓ₁.integrable one_le_two),
      distortionRiskFamily_id Q (hℓ₂.integrable one_le_two)]
    simpa only [expectationRiskFamily_apply] using hmono ℓ₁ ℓ₂ hℓ₁ hℓ₂ hle
  · have hcomb : MemLp (fun x ↦ t * ℓ₁ x + (1 - t) * ℓ₂ x) 2 Q :=
      (hℓ₁.const_mul t).add (hℓ₂.const_mul (1 - t))
    rw [distortionRiskFamily_id Q (hcomb.integrable one_le_two),
      distortionRiskFamily_id Q (hℓ₁.integrable one_le_two),
      distortionRiskFamily_id Q (hℓ₂.integrable one_le_two)]
    simpa only [expectationRiskFamily_apply] using hconv ℓ₁ ℓ₂ hℓ₁ hℓ₂ t ht

end DistortionRiskMeasures

end Papers.arxiv_2112_09959

end
