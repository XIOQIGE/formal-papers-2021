module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Mardare, Prakash Panangaden, Gordon
   Plotkin, "Fixed-Points for Quantitative Equational Logics", arXiv:2106.15932,
   https://arxiv.org/abs/2106.15932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15932.BanachPattern
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kantorovich / Wasserstein-1 Banach Pattern Example

Formalization of Example 1 (`main.tex:694-706`) of Radu Mardare, Prakash Panangaden, and
Gordon Plotkin, *"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`),
showing that on Borel probability distributions equipped with the Kantorovich (`W_1`) metric
(`TauCeti.wassersteinEDist 1`), the barycentric convex combination `μ +_ε ν = ε μ + (1 - ε) ν`
admits the singleton Banach pattern `{⟨ε, 1 - ε⟩}`.

## Main results

* `Papers.arxiv_2106_15932.wassersteinEDist_one_convexComb_le`:
  `W_1(a μ₁ + b μ₂, a ν₁ + b ν₂) ≤ a W_1(μ₁, ν₁) + b W_1(μ₂, ν₂)` for `a, b < ∞`.
* `Papers.arxiv_2106_15932.kantorovich_barycentric_ineq`:
  on a `1`-bounded metric space `(M, d)`, the real Kantorovich distance between
  `ε μ₁ + (1 - ε) μ₂` and `ε ν₁ + (1 - ε) ν₂` is at most
  `ε K^d(μ₁, ν₁) + (1 - ε) K^d(μ₂, ν₂)` (`main.tex:694-706`).
-/

public section

namespace Papers.arxiv_2106_15932

open MeasureTheory
open scoped ENNReal

/-- Convex combinations of couplings are couplings of the corresponding convex combinations. -/
public theorem isCoupling_smul_add_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : ℝ≥0∞} {π₁ π₂ : Measure (X × Y)} {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    (h₁ : TauCeti.IsCoupling π₁ μ₁ μ₂) (h₂ : TauCeti.IsCoupling π₂ ν₁ ν₂) :
    TauCeti.IsCoupling (a • π₁ + b • π₂) (a • μ₁ + b • ν₁) (a • μ₂ + b • ν₂) := by
  constructor
  · rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
    · exact congrArg₂ (· + ·) (congrArg (a • ·) h₁.fst_eq) (congrArg (b • ·) h₂.fst_eq)
    · exact measurable_fst.aemeasurable
    · exact measurable_fst.aemeasurable
  · rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul]
    · exact congrArg₂ (· + ·) (congrArg (a • ·) h₁.snd_eq) (congrArg (b • ·) h₂.snd_eq)
    · exact measurable_snd.aemeasurable
    · exact measurable_snd.aemeasurable

/-- On any measurable extended pseudometric space, the `W_1` (Kantorovich) extended distance is
jointly subconvex under `a • μ₁ + b • μ₂` (`main.tex:702-705`). -/
public theorem wassersteinEDist_one_convexComb_le {M : Type*} [MeasurableSpace M]
    [PseudoEMetricSpace M] (hd : Measurable fun z : M × M ↦ edist z.1 z.2)
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (μ₁ μ₂ ν₁ ν₂ : Measure M) :
    TauCeti.wassersteinEDist 1 (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      a * TauCeti.wassersteinEDist 1 μ₁ ν₁ + b * TauCeti.wassersteinEDist 1 μ₂ ν₂ := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_smul, zero_add, zero_mul]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [zero_smul, zero_mul]
      exact (TauCeti.wassersteinEDist_self_of_measurable_edist hd 1 0).le
    · rw [TauCeti.wassersteinEDist_smul hb0 hb]
      simp
  by_cases hb0 : b = 0
  · subst hb0
    simp only [zero_smul, add_zero, zero_mul]
    rw [TauCeti.wassersteinEDist_smul ha0 ha]
    simp
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd,
    TauCeti.wassersteinEDist_one_eq_transportCost hd,
    TauCeti.wassersteinEDist_one_eq_transportCost hd]
  by_cases htop :
      a * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ +
        b * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ = ⊤
  · rw [htop]
    exact le_top
  have htc1 : TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ ≠ ⊤ := by
    intro h
    apply htop
    simp [h, ENNReal.mul_top ha0]
  have htc2 : TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ ≠ ⊤ := by
    intro h
    apply htop
    simp [h, ENNReal.mul_top hb0]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  have hδ1 : (0 : ℝ≥0∞) < ((ε : ℝ≥0∞) / 2) / a := ENNReal.div_pos hhalf_pos.ne' ha
  have hδ2 : (0 : ℝ≥0∞) < ((ε : ℝ≥0∞) / 2) / b := ENNReal.div_pos hhalf_pos.ne' hb
  have hlt1 :
      TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ <
        TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ + ((ε : ℝ≥0∞) / 2) / a :=
    ENNReal.lt_add_right htc1 hδ1.ne'
  have hlt2 :
      TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ <
        TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ + ((ε : ℝ≥0∞) / 2) / b :=
    ENNReal.lt_add_right htc2 hδ2.ne'
  rw [TauCeti.transportCost_lt_iff] at hlt1 hlt2
  rcases hlt1 with ⟨π₁, hπ₁, hπ₁lt⟩
  rcases hlt2 with ⟨π₂, hπ₂, hπ₂lt⟩
  have hπ := isCoupling_smul_add_smul (a := a) (b := b) hπ₁ hπ₂
  calc
    TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂)
        ≤ ∫⁻ z, edist z.1 z.2 ∂(a • π₁ + b • π₂) := TauCeti.transportCost_le_lintegral hπ _
    _ = a * ∫⁻ z, edist z.1 z.2 ∂π₁ + b * ∫⁻ z, edist z.1 z.2 ∂π₂ := by
          rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
          simp only [smul_eq_mul]
    _ ≤ a * (TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ +
            ((ε : ℝ≥0∞) / 2) / a) +
          b * (TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ +
            ((ε : ℝ≥0∞) / 2) / b) :=
          add_le_add (mul_le_mul_right hπ₁lt.le a) (mul_le_mul_right hπ₂lt.le b)
    _ = (a * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ + (ε : ℝ≥0∞) / 2) +
          (b * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ + (ε : ℝ≥0∞) / 2) := by
          rw [mul_add, mul_add, ENNReal.mul_div_cancel ha0 ha, ENNReal.mul_div_cancel hb0 hb]
    _ = a * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₁ ν₁ +
          b * TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ₂ ν₂ + (ε : ℝ≥0∞) := by
          rw [add_add_add_comm, ENNReal.add_halves]

/-- On a `1`-bounded metric space, `wassersteinEDist 1 μ ν ≤ 1` for all probability measures. -/
public theorem wassersteinEDist_one_le_one {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (h1 : ∀ x y : M, dist x y ≤ 1) (hd : Measurable fun z : M × M ↦ edist z.1 z.2)
    (μ ν : ProbabilityMeasure M) :
    TauCeti.wassersteinEDist 1 (μ : Measure M) (ν : Measure M) ≤ 1 := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd]
  have hprod : TauCeti.IsCoupling ((μ : Measure M).prod (ν : Measure M)) μ ν := by
    constructor <;> simp [Measure.fst, Measure.snd]
  calc
    TauCeti.transportCost (fun z : M × M ↦ edist z.1 z.2) μ ν
        ≤ ∫⁻ z, edist z.1 z.2 ∂((μ : Measure M).prod (ν : Measure M)) :=
          TauCeti.transportCost_le_lintegral hprod _
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((μ : Measure M).prod (ν : Measure M)) := by
          refine lintegral_mono fun z ↦ ?_
          rw [edist_dist]
          exact ENNReal.ofReal_le_one.2 (h1 z.1 z.2)
    _ = 1 := by simp

/-- Example 1 (`main.tex:694-706`): on Borel probability measures over a `1`-bounded metric space
`(M, d)`, the barycentric combination `μ +_ε ν = ε μ + (1 - ε) ν` satisfies the Kantorovich
contraction inequality corresponding to the singleton Banach pattern `{⟨ε, 1 - ε⟩}`. -/
public theorem kantorovich_barycentric_ineq {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (h1 : ∀ x y : M, dist x y ≤ 1) (hd : Measurable fun z : M × M ↦ edist z.1 z.2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ₁ μ₂ ν₁ ν₂ : ProbabilityMeasure M) :
    have hab : ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) = 1 := by
      rw [← ENNReal.ofReal_add hε0 (by linarith)]
      simp
    (TauCeti.wassersteinEDist 1
      ((ProbabilityMeasure.convexComb hab μ₁ μ₂ : ProbabilityMeasure M) : Measure M)
      ((ProbabilityMeasure.convexComb hab ν₁ ν₂ : ProbabilityMeasure M) : Measure M)).toReal ≤
      (BanachPattern.singleton
        ⟨![ε, 1 - ε], fun i ↦ by fin_cases i <;> simp <;> linarith,
          by simp [Fin.sum_univ_two]⟩).eval
        ![(TauCeti.wassersteinEDist 1 (μ₁ : Measure M) (ν₁ : Measure M)).toReal,
          (TauCeti.wassersteinEDist 1 (μ₂ : Measure M) (ν₂ : Measure M)).toReal] := by
  intro hab
  rw [ProbabilityMeasure.toMeasure_convexComb, ProbabilityMeasure.toMeasure_convexComb,
    BanachPattern.eval_singleton]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hle := wassersteinEDist_one_convexComb_le hd
    (a := ENNReal.ofReal ε) (b := ENNReal.ofReal (1 - ε))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (μ₁ : Measure M) (μ₂ : Measure M) (ν₁ : Measure M) (ν₂ : Measure M)
  have hfin1 : TauCeti.wassersteinEDist 1 (μ₁ : Measure M) (ν₁ : Measure M) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (wassersteinEDist_one_le_one h1 hd μ₁ ν₁)
  have hfin2 : TauCeti.wassersteinEDist 1 (μ₂ : Measure M) (ν₂ : Measure M) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (wassersteinEDist_one_le_one h1 hd μ₂ ν₂)
  have hne :
      ENNReal.ofReal ε * TauCeti.wassersteinEDist 1 (μ₁ : Measure M) (ν₁ : Measure M) +
        ENNReal.ofReal (1 - ε) * TauCeti.wassersteinEDist 1 (μ₂ : Measure M) (ν₂ : Measure M) ≠
      ⊤ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1,
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2⟩
  calc
    (TauCeti.wassersteinEDist 1
        (ENNReal.ofReal ε • (μ₁ : Measure M) + ENNReal.ofReal (1 - ε) • (μ₂ : Measure M))
        (ENNReal.ofReal ε • (ν₁ : Measure M) + ENNReal.ofReal (1 - ε) • (ν₂ : Measure M))).toReal
        ≤ (ENNReal.ofReal ε * TauCeti.wassersteinEDist 1 (μ₁ : Measure M) (ν₁ : Measure M) +
            ENNReal.ofReal (1 - ε) *
              TauCeti.wassersteinEDist 1 (μ₂ : Measure M) (ν₂ : Measure M)).toReal :=
          ENNReal.toReal_mono hne hle
    _ = ε * (TauCeti.wassersteinEDist 1 (μ₁ : Measure M) (ν₁ : Measure M)).toReal +
          (1 - ε) * (TauCeti.wassersteinEDist 1 (μ₂ : Measure M) (ν₂ : Measure M)).toReal := by
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
            ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal hε0, ENNReal.toReal_ofReal (by linarith)]

end Papers.arxiv_2106_15932
