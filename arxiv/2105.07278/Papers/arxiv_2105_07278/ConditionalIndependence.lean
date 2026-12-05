module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, "On the Pythagorean
   Structure of the Optimal Transport for Separable Cost Functions", arXiv:2105.07278,
   https://arxiv.org/abs/2105.07278, DOI: https://doi.org/10.4171/rlm/1026. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2105_07278.CardinalFlow

/-!
# Conditional Independence and Non-Uniqueness of Optimal Couplings

This module formalizes Section 3.2 (*Independence of the Optimal Coupling*, `corpe.tex`, lines
343–480) of Gennaro Auricchio, *On the Pythagorean Structure of the Optimal Transport for Separable
Cost Functions* (`arXiv:2105.07278`).

## Main definitions

* `Papers.arxiv_2105_07278.switchingMu`, `Papers.arxiv_2105_07278.switchingNu`,
  `Papers.arxiv_2105_07278.switchingZeta`, `Papers.arxiv_2105_07278.switchingFlow₁`,
  `Papers.arxiv_2105_07278.switchingFlow₂`, `Papers.arxiv_2105_07278.switchingPlanIndep`,
  `Papers.arxiv_2105_07278.switchingPlanMon`, `Papers.arxiv_2105_07278.switchingPlanAnti`,
  and `Papers.arxiv_2105_07278.switchingPlanConvex`: the discrete switching example on `ℝ × ℝ`
  with unique pivot measure and unique optimal cardinal flow yet infinitely many optimal plans.
* `Papers.arxiv_2105_07278.flowFstMiddleEquiv`, `Papers.arxiv_2105_07278.flowSndMiddleEquiv`,
  and `Papers.arxiv_2105_07278.planMiddleEquiv`: coordinate-reordering measurable equivalences
  isolating the shared middle pair `(y₁, x₂) : Y₁ × X₂`.
* `Papers.arxiv_2105_07278.flowFstCondLaw`, `Papers.arxiv_2105_07278.flowSndCondLaw`,
  `Papers.arxiv_2105_07278.indepCondKernel`, and `Papers.arxiv_2105_07278.indepCondPlan`:
  conditional probability laws of cardinal flows given `(y₁, x₂)` and the conditionally
  independent glued transport plan.

## Main statements

* `Papers.arxiv_2105_07278.switchingCardinalFlow_unique` and
  `Papers.arxiv_2105_07278.isOptimalCoupling_switchingPlanConvex`: uniqueness of the cardinal
  flow and optimality of all convex combinations of `switchingPlanMon` and `switchingPlanAnti` for
  every separable cost function.
* `Papers.arxiv_2105_07278.isOptimalCoupling_glueCondKernel` and
  `Papers.arxiv_2105_07278.isOptimalCoupling_indepCondPlan`: gluing any measurable family of
  conditional couplings `γ_{(y₁, x₂)}` (and in particular the product kernel) yields an optimal
  transport plan.
* `Papers.arxiv_2105_07278.condIndep_fst_snd_of_unique_optimalCoupling` and
  `Papers.arxiv_2105_07278.condIndep_snd_fst_of_unique_optimalCoupling`: when the optimal
  transport plan `π` is unique, `(X₁, Y₂)` are conditionally independent given `(X₂, Y₁)` and
  `(X₂, Y₁)` are conditionally independent given `(X₁, Y₂)`.
* `Papers.arxiv_2105_07278.intermediateMeasure_eq_prod_dirac_of_snd_eq_dirac`,
  `Papers.arxiv_2105_07278.intermediateMeasure_eq_dirac_prod_of_fst_eq_dirac`, and
  `Papers.arxiv_2105_07278.isOptimalCoupling_of_snd_and_fst_eq_dirac`: Dirac-marginal pivot
  characterizations and universal optimality when both `μ.snd` and `ν.fst` are Dirac masses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_07278

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Example `ex:switching`: Non-Uniqueness from a Unique Optimal Cardinal Flow -/

section SwitchingExample

/-- Source marginal `μ = (1/2) (δ_{(1, 0)} + δ_{(2, 0)})` in Example `ex:switching`. -/
def switchingMu : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ))

/-- Unfolding identity for `switchingMu`. -/
theorem switchingMu_def :
    switchingMu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((1 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (0 : ℝ)) := by
  unfold switchingMu
  rfl

/-- Target marginal `ν = (1/2) (δ_{(0, 1)} + δ_{(0, 2)})` in Example `ex:switching`. -/
def switchingNu : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (2 : ℝ))

/-- Unfolding identity for `switchingNu`. -/
theorem switchingNu_def :
    switchingNu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (2 : ℝ)) := by
  unfold switchingNu
  rfl

/-- Unique intermediate/pivot measure `ζ = δ_{(0, 0)}` in Example `ex:switching`. -/
def switchingZeta : Measure (ℝ × ℝ) :=
  Measure.dirac ((0 : ℝ), (0 : ℝ))

/-- Unfolding identity for `switchingZeta`. -/
theorem switchingZeta_def :
    switchingZeta = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
  unfold switchingZeta
  rfl

/-- First component `f^(1) = (1/2) (δ_{((1, 0), 0)} + δ_{((2, 0), 0)})` of the unique cardinal
flow in Example `ex:switching`. -/
def switchingFlow₁ : Measure ((ℝ × ℝ) × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), (0 : ℝ))

/-- Unfolding identity for `switchingFlow₁`. -/
theorem switchingFlow₁_def :
    switchingFlow₁ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), (0 : ℝ)) := by
  unfold switchingFlow₁
  rfl

/-- Second component `f^(2) = (1/2) (δ_{(0, (0, 1))} + δ_{(0, (0, 2))})` of the unique cardinal
flow in Example `ex:switching`. -/
def switchingFlow₂ : Measure (ℝ × (ℝ × ℝ)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ((0 : ℝ), (2 : ℝ)))

/-- Unfolding identity for `switchingFlow₂`. -/
theorem switchingFlow₂_def :
    switchingFlow₂ =
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), ((0 : ℝ), (2 : ℝ))) := by
  unfold switchingFlow₂
  rfl

/-- Independent coupling `π = (1/4) (δ_{((1,0),(0,1))} + δ_{((1,0),(0,2))} + δ_{((2,0),(0,1))} +
δ_{((2,0),(0,2))})` in Example `ex:switching`. -/
def switchingPlanIndep : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ)))

/-- Unfolding identity for `switchingPlanIndep`. -/
theorem switchingPlanIndep_def :
    switchingPlanIndep =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
        (1 / 4 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) := by
  unfold switchingPlanIndep
  rfl

/-- Monotone diagonal coupling `π₁ = (1/2) (δ_{((1,0),(0,1))} + δ_{((2,0),(0,2))})` in Example
`ex:switching`. -/
def switchingPlanMon : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ)))

/-- Unfolding identity for `switchingPlanMon`. -/
theorem switchingPlanMon_def :
    switchingPlanMon =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) := by
  unfold switchingPlanMon
  rfl

/-- Antitone diagonal coupling `π₂ = (1/2) (δ_{((1,0),(0,2))} + δ_{((2,0),(0,1))})` in Example
`ex:switching`. -/
def switchingPlanAnti : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)))

/-- Unfolding identity for `switchingPlanAnti`. -/
theorem switchingPlanAnti_def :
    switchingPlanAnti =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 : ℝ))) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (((2 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))) := by
  unfold switchingPlanAnti
  rfl

/-- Convex combination `(1 - t) • π₁ + t • π₂` for `t : ℝ≥0`. -/
def switchingPlanConvex (t : ℝ≥0) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((1 - t : ℝ≥0) : ℝ≥0∞) • switchingPlanMon + (t : ℝ≥0∞) • switchingPlanAnti

/-- Unfolding identity for `switchingPlanConvex`. -/
theorem switchingPlanConvex_def (t : ℝ≥0) :
    switchingPlanConvex t =
      ((1 - t : ℝ≥0) : ℝ≥0∞) • switchingPlanMon + (t : ℝ≥0∞) • switchingPlanAnti := by
  unfold switchingPlanConvex
  rfl

/-- Application identity for `switchingPlanConvex`. -/
@[simp, grind =]
theorem switchingPlanConvex_apply (t : ℝ≥0) :
    switchingPlanConvex t =
      ((1 - t : ℝ≥0) : ℝ≥0∞) • switchingPlanMon + (t : ℝ≥0∞) • switchingPlanAnti := by
  unfold switchingPlanConvex
  rfl

/-- `switchingPlanIndep` is the midpoint `(1/2) • π₁ + (1/2) • π₂` (`switchingPlanConvex (1/2)`). -/
theorem switchingPlanIndep_eq_convex :
    switchingPlanIndep = switchingPlanConvex (1 / 2 : ℝ≥0) := by
  have hhalf : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    norm_num
  have hmul : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
    rw [hcoe, one_div, one_div,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [switchingPlanIndep_def, switchingPlanConvex_apply, hhalf,
    switchingPlanMon_def, switchingPlanAnti_def, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, hmul]
  abel

instance instIsProbabilityMeasureSwitchingMu : IsProbabilityMeasure switchingMu := by
  refine ⟨?_⟩
  rw [switchingMu_def]
  simp [ENNReal.inv_two_add_inv_two]

instance instIsProbabilityMeasureSwitchingNu : IsProbabilityMeasure switchingNu := by
  refine ⟨?_⟩
  rw [switchingNu_def]
  simp [ENNReal.inv_two_add_inv_two]

instance instIsProbabilityMeasureSwitchingZeta : IsProbabilityMeasure switchingZeta := by
  rw [switchingZeta_def]
  infer_instance

/-- The second marginal of `switchingMu` is `δ_0`. -/
theorem switchingMu_snd : switchingMu.snd = Measure.dirac (0 : ℝ) := by
  rw [switchingMu_def, Measure.snd, Measure.map_add _ _ measurable_snd,
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
  · simp [← add_smul, ENNReal.inv_two_add_inv_two]
  all_goals fun_prop

/-- The first marginal of `switchingNu` is `δ_0`. -/
theorem switchingNu_fst : switchingNu.fst = Measure.dirac (0 : ℝ) := by
  rw [switchingNu_def, Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
  · simp [← add_smul, ENNReal.inv_two_add_inv_two]
  all_goals fun_prop

/-- The unique intermediate measure between `switchingMu` and `switchingNu` is `switchingZeta`. -/
theorem switchingIntermediateMeasure_unique {ζ : Measure (ℝ × ℝ)}
    (hζ_snd : ζ.snd = switchingMu.snd) (hζ_fst : ζ.fst = switchingNu.fst) :
    ζ = switchingZeta := by
  rw [switchingMu_snd] at hζ_snd
  rw [switchingNu_fst] at hζ_fst
  have hc : TauCeti.IsCoupling ζ (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) :=
    ⟨hζ_fst, hζ_snd⟩
  rw [switchingZeta_def]
  exact hc.eq_dirac

/-- `(switchingFlow₁, switchingFlow₂)` is a cardinal flow between `switchingMu` and
`switchingNu`. -/
theorem switchingFlow_isCardinalFlow :
    IsCardinalFlow switchingFlow₁ switchingFlow₂ switchingMu switchingNu := by
  have hp1 : IsProbabilityMeasure switchingFlow₁ := by
    refine ⟨?_⟩
    rw [switchingFlow₁_def]
    simp [ENNReal.inv_two_add_inv_two]
  have hp2 : IsProbabilityMeasure switchingFlow₂ := by
    refine ⟨?_⟩
    rw [switchingFlow₂_def]
    simp [ENNReal.inv_two_add_inv_two]
  have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  refine ⟨hp1, hp2, ?_, ?_, ?_⟩
  · rw [switchingFlow₁_def, switchingMu_def, Measure.fst,
      Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
    all_goals fun_prop
  · rw [switchingFlow₂_def, switchingNu_def, Measure.snd,
      Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]
    all_goals fun_prop
  · rw [switchingFlow₁_def, switchingFlow₂_def,
      Measure.map_add _ _ hm1, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hm1, Measure.map_dirac' hm1,
      Measure.map_add _ _ hm2, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hm2, Measure.map_dirac' hm2]
    all_goals fun_prop

/-- **Uniqueness of the Cardinal Flow in Example `ex:switching`**: `(switchingFlow₁,
switchingFlow₂)` is the unique cardinal flow between `switchingMu` and `switchingNu`. -/
theorem switchingCardinalFlow_unique
    {f₁ : Measure ((ℝ × ℝ) × ℝ)} {f₂ : Measure (ℝ × (ℝ × ℝ))} :
    IsCardinalFlow f₁ f₂ switchingMu switchingNu ↔
      f₁ = switchingFlow₁ ∧ f₂ = switchingFlow₂ := by
  constructor
  · intro hf
    have _ := hf.isProbabilityMeasure_fst
    have _ := hf.isProbabilityMeasure_snd
    have hm1 : Measurable (fun w : (ℝ × ℝ) × ℝ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hm2 : Measurable (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.1, w.1)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    let ζ : Measure (ℝ × ℝ) := f₁.map (fun w ↦ (w.2, w.1.2))
    have hζ_snd : ζ.snd = switchingMu.snd := by
      dsimp [ζ]
      rw [Measure.snd, Measure.map_map measurable_snd hm1]
      change Measure.map (Prod.snd ∘ Prod.fst) f₁ = switchingMu.snd
      rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hf.fst_eq, Measure.snd]
    have hζ_fst : ζ.fst = switchingNu.fst := by
      dsimp [ζ]
      rw [hf.middle_eq, Measure.fst, Measure.map_map measurable_fst hm2]
      change Measure.map (Prod.fst ∘ Prod.snd) f₂ = switchingNu.fst
      rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hf.snd_eq, Measure.fst]
    have hζ_eq : ζ = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
      rw [← switchingZeta_def]
      exact switchingIntermediateMeasure_unique hζ_snd hζ_fst
    have hf₁_snd : f₁.snd = Measure.dirac (0 : ℝ) := by
      have h1 : ζ.fst = f₁.snd := by
        dsimp [ζ]
        rw [Measure.fst, Measure.map_map measurable_fst hm1]
        rfl
      rw [← h1, hζ_eq, Measure.fst, Measure.map_dirac' measurable_fst]
    have hf₂_fst : f₂.fst = Measure.dirac (0 : ℝ) := by
      have h2 : ζ.snd = f₂.fst := by
        dsimp [ζ]
        rw [hf.middle_eq, Measure.snd, Measure.map_map measurable_snd hm2]
        rfl
      rw [← h2, hζ_eq, Measure.snd, Measure.map_dirac' measurable_snd]
    have hc₁ : TauCeti.IsCoupling (f₁.map Prod.swap) (Measure.dirac (0 : ℝ)) switchingMu :=
      ⟨by rw [Measure.fst_map_swap]; exact hf₁_snd, by rw [Measure.snd_map_swap]; exact hf.fst_eq⟩
    have hf₁_eq : f₁ = switchingFlow₁ := by
      have hswap := hc₁.eq_map_prodMk
      have h1 : (f₁.map Prod.swap).map Prod.swap = f₁ := by
        rw [Measure.map_map measurable_swap measurable_swap]
        simp
      have hm_left : Measurable (Prod.swap ∘ Prod.mk (0 : ℝ) : ℝ × ℝ → (ℝ × ℝ) × ℝ) :=
        measurable_swap.comp measurable_prodMk_left
      rw [← h1, hswap, Measure.map_map measurable_swap measurable_prodMk_left,
        switchingMu_def, Measure.map_add _ _ hm_left,
        Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' hm_left, Measure.map_dirac' hm_left, switchingFlow₁_def]
      · rfl
      all_goals fun_prop
    have hc₂ : TauCeti.IsCoupling f₂ (Measure.dirac (0 : ℝ)) switchingNu :=
      ⟨hf₂_fst, hf.snd_eq⟩
    have hf₂_eq : f₂ = switchingFlow₂ := by
      rw [hc₂.eq_map_prodMk, switchingNu_def,
        Measure.map_add _ _ measurable_prodMk_left,
        Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' measurable_prodMk_left, Measure.map_dirac' measurable_prodMk_left,
        switchingFlow₂_def]
      all_goals exact measurable_prodMk_left.aemeasurable
    exact ⟨hf₁_eq, hf₂_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact switchingFlow_isCardinalFlow

/-- `L(π₁) = (switchingFlow₁, switchingFlow₂)`. -/
theorem toCardinalFlow_switchingPlanMon :
    toCardinalFlow switchingPlanMon = (switchingFlow₁, switchingFlow₂) := by
  have hp1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [toCardinalFlow_apply]
  refine Prod.ext ?_ ?_
  · rw [toCardinalFlow₁_apply, switchingPlanMon_def, switchingFlow₁_def,
      Measure.map_add _ _ hp1, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp1, Measure.map_dirac' hp1]
    all_goals fun_prop
  · rw [toCardinalFlow₂_apply, switchingPlanMon_def, switchingFlow₂_def,
      Measure.map_add _ _ hp2, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp2, Measure.map_dirac' hp2]
    all_goals fun_prop

/-- `L(π₂) = (switchingFlow₁, switchingFlow₂)`. -/
theorem toCardinalFlow_switchingPlanAnti :
    toCardinalFlow switchingPlanAnti = (switchingFlow₁, switchingFlow₂) := by
  have hp1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [toCardinalFlow_apply]
  refine Prod.ext ?_ ?_
  · rw [toCardinalFlow₁_apply, switchingPlanAnti_def, switchingFlow₁_def,
      Measure.map_add _ _ hp1, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp1, Measure.map_dirac' hp1]
    all_goals fun_prop
  · rw [toCardinalFlow₂_apply, switchingPlanAnti_def, switchingFlow₂_def,
      Measure.map_add _ _ hp2, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hp2, Measure.map_dirac' hp2]
    · exact add_comm _ _
    all_goals fun_prop

/-- `L((1 - t) • π₁ + t • π₂) = (switchingFlow₁, switchingFlow₂)` for every `t : ℝ≥0` with
`t ≤ 1`. -/
theorem toCardinalFlow_switchingPlanConvex {t : ℝ≥0} (ht : t ≤ 1) :
    toCardinalFlow (switchingPlanConvex t) = (switchingFlow₁, switchingFlow₂) := by
  have hp1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hsum : (((1 - t : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞)) = 1 := by
    rw [← ENNReal.coe_add, tsub_add_cancel_of_le ht, ENNReal.coe_one]
  have hmon := toCardinalFlow_switchingPlanMon
  have hanti := toCardinalFlow_switchingPlanAnti
  rw [toCardinalFlow_apply] at hmon hanti
  have h1 : toCardinalFlow₁ switchingPlanMon = switchingFlow₁ := (Prod.mk.inj hmon).1
  have h2 : toCardinalFlow₂ switchingPlanMon = switchingFlow₂ := (Prod.mk.inj hmon).2
  have h3 : toCardinalFlow₁ switchingPlanAnti = switchingFlow₁ := (Prod.mk.inj hanti).1
  have h4 : toCardinalFlow₂ switchingPlanAnti = switchingFlow₂ := (Prod.mk.inj hanti).2
  rw [toCardinalFlow_apply]
  refine Prod.ext ?_ ?_
  · rw [toCardinalFlow₁_apply, switchingPlanConvex_apply,
      Measure.map_add _ _ hp1, Measure.map_smul, Measure.map_smul,
      ← toCardinalFlow₁_apply, ← toCardinalFlow₁_apply, h1, h3, ← add_smul, hsum, one_smul]
    all_goals fun_prop
  · rw [toCardinalFlow₂_apply, switchingPlanConvex_apply,
      Measure.map_add _ _ hp2, Measure.map_smul, Measure.map_smul,
      ← toCardinalFlow₂_apply, ← toCardinalFlow₂_apply, h2, h4, ← add_smul, hsum, one_smul]
    all_goals fun_prop

/-- `L(π) = (switchingFlow₁, switchingFlow₂)` for the independent plan `switchingPlanIndep`. -/
theorem toCardinalFlow_switchingPlanIndep :
    toCardinalFlow switchingPlanIndep = (switchingFlow₁, switchingFlow₂) := by
  rw [switchingPlanIndep_eq_convex]
  exact toCardinalFlow_switchingPlanConvex (by norm_num)

/-- The plans `switchingPlanMon`, `switchingPlanAnti`, and `switchingPlanIndep` are pairwise
distinct. -/
theorem switchingPlans_pairwise_ne :
    switchingPlanMon ≠ switchingPlanAnti ∧
    switchingPlanIndep ≠ switchingPlanMon ∧
    switchingPlanIndep ≠ switchingPlanAnti := by
  let p : (ℝ × ℝ) × (ℝ × ℝ) := (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)))
  have hmon : switchingPlanMon {p} = 1 / 2 := by
    simp [switchingPlanMon_def, p]
  have hanti : switchingPlanAnti {p} = 0 := by
    simp [switchingPlanAnti_def, p]
  have hindep : switchingPlanIndep {p} = 1 / 4 := by
    simp [switchingPlanIndep_def, p]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun m : Measure ((ℝ × ℝ) × (ℝ × ℝ)) ↦ m {p}) h
    rw [hmon, hanti] at hv
    norm_num at hv
  · intro h
    have hv := congrArg (fun m : Measure ((ℝ × ℝ) × (ℝ × ℝ)) ↦ m {p}) h
    rw [hindep, hmon] at hv
    norm_num at hv
  · intro h
    have hv := congrArg (fun m : Measure ((ℝ × ℝ) × (ℝ × ℝ)) ↦ m {p}) h
    rw [hindep, hanti] at hv
    norm_num at hv

/-- **Optimality of Every Convex Combination in Example `ex:switching`**: for any separable cost
function `c = c₁ + c₂` and any `t : ℝ≥0` with `t ≤ 1`, `(1 - t) • π₁ + t • π₂` is an optimal
transportation plan between `switchingMu` and `switchingNu`. -/
theorem isOptimalCoupling_switchingPlanConvex
    {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {c₁ : ℝ × ℝ → ℝ≥0∞} {c₂ : ℝ × ℝ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) {t : ℝ≥0} (ht : t ≤ 1) :
    TauCeti.IsOptimalCoupling c (switchingPlanConvex t) switchingMu switchingNu := by
  let c₁' : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p = ((1 : ℝ), (0 : ℝ)) then c₁ ((1 : ℝ), (0 : ℝ))
    else if p = ((2 : ℝ), (0 : ℝ)) then c₁ ((2 : ℝ), (0 : ℝ))
    else 0
  let c₂' : ℝ × ℝ → ℝ≥0∞ := fun q ↦
    if q = ((0 : ℝ), (1 : ℝ)) then c₂ ((0 : ℝ), (1 : ℝ))
    else if q = ((0 : ℝ), (2 : ℝ)) then c₂ ((0 : ℝ), (2 : ℝ))
    else 0
  let c' : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun z ↦ c₁' (z.1.1, z.2.1) + c₂' (z.1.2, z.2.2)
  have hc₁' : Measurable c₁' := by
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hc₂' : Measurable c₂' := by
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have hc' : IsSeparableCost c' c₁' c₂' := isSeparableCost_iff.mpr fun _ _ _ _ ↦ rfl
  have hae_eq : ∀ σ, TauCeti.IsCoupling σ switchingMu switchingNu → c =ᵐ[σ] c' := by
    intro σ hσ
    let A : Set (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ)), ((2 : ℝ), (0 : ℝ))}
    let B : Set (ℝ × ℝ) := {((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (2 : ℝ))}
    have hA : MeasurableSet A :=
      (measurableSet_singleton _).union (measurableSet_singleton _)
    have hB : MeasurableSet B :=
      (measurableSet_singleton _).union (measurableSet_singleton _)
    have hσA : σ (Aᶜ ×ˢ Set.univ) = 0 := by
      rw [hσ.measure_prod_univ hA.compl, switchingMu_def]
      simp [A]
    have hσB : σ (Set.univ ×ˢ Bᶜ) = 0 := by
      rw [hσ.measure_univ_prod hB.compl, switchingNu_def]
      simp [B]
    have hsupp : ∀ᵐ z ∂σ, z.1 ∈ A ∧ z.2 ∈ B := by
      rw [ae_iff]
      have hsub : {z : (ℝ × ℝ) × (ℝ × ℝ) | ¬ (z.1 ∈ A ∧ z.2 ∈ B)} ⊆
          (Aᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ) := by
        intro z hz
        by_cases hz1 : z.1 ∈ A
        · right
          refine ⟨Set.mem_univ _, fun hz2 ↦ hz ⟨hz1, hz2⟩⟩
        · left
          exact ⟨hz1, Set.mem_univ _⟩
      exact measure_mono_null hsub (measure_union_null hσA hσB)
    filter_upwards [hsupp] with z ⟨hz1, hz2⟩
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · have hx1 : z.1.1 = 1 := congrArg Prod.fst h1
      have hx2 : z.1.2 = 0 := congrArg Prod.snd h1
      have hy1 : z.2.1 = 0 := congrArg Prod.fst h2
      have hy2 : z.2.2 = 1 := congrArg Prod.snd h2
      simp [c', c₁', c₂', hc.apply z, hx1, hx2, hy1, hy2]
    · have hx1 : z.1.1 = 1 := congrArg Prod.fst h1
      have hx2 : z.1.2 = 0 := congrArg Prod.snd h1
      have hy1 : z.2.1 = 0 := congrArg Prod.fst h2
      have hy2 : z.2.2 = 2 := congrArg Prod.snd h2
      simp [c', c₁', c₂', hc.apply z, hx1, hx2, hy1, hy2]
    · have hx1 : z.1.1 = 2 := congrArg Prod.fst h1
      have hx2 : z.1.2 = 0 := congrArg Prod.snd h1
      have hy1 : z.2.1 = 0 := congrArg Prod.fst h2
      have hy2 : z.2.2 = 1 := congrArg Prod.snd h2
      simp [c', c₁', c₂', hc.apply z, hx1, hx2, hy1, hy2]
    · have hx1 : z.1.1 = 2 := congrArg Prod.fst h1
      have hx2 : z.1.2 = 0 := congrArg Prod.snd h1
      have hy1 : z.2.1 = 0 := congrArg Prod.fst h2
      have hy2 : z.2.2 = 2 := congrArg Prod.snd h2
      simp [c', c₁', c₂', hc.apply z, hx1, hx2, hy1, hy2]
  have hflow_opt : IsOptimalCardinalFlow c₁' c₂' switchingFlow₁ switchingFlow₂
      switchingMu switchingNu := by
    rw [isOptimalCardinalFlow_iff]
    refine ⟨switchingFlow_isCardinalFlow, fun g₁ g₂ hg ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := switchingCardinalFlow_unique.mp hg
    exact le_rfl
  have hL := toCardinalFlow_switchingPlanConvex ht
  rw [toCardinalFlow_apply] at hL
  have hflow_opt' : IsOptimalCardinalFlow c₁' c₂'
      (toCardinalFlow₁ (switchingPlanConvex t)) (toCardinalFlow₂ (switchingPlanConvex t))
      switchingMu switchingNu := by
    rwa [(Prod.mk.inj hL).1, (Prod.mk.inj hL).2]
  have hopt' : TauCeti.IsOptimalCoupling c' (switchingPlanConvex t) switchingMu switchingNu :=
    (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow hc' hc₁' hc₂').mpr hflow_opt'
  refine ⟨hopt'.toIsCoupling, ?_⟩
  rw [lintegral_congr_ae (hae_eq _ hopt'.toIsCoupling), hopt'.lintegral_eq,
    TauCeti.transportCost_congr hae_eq]

/-- `switchingPlanMon` is optimal for every separable cost function. -/
theorem isOptimalCoupling_switchingPlanMon
    {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {c₁ : ℝ × ℝ → ℝ≥0∞} {c₂ : ℝ × ℝ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) :
    TauCeti.IsOptimalCoupling c switchingPlanMon switchingMu switchingNu := by
  have h := isOptimalCoupling_switchingPlanConvex hc (t := 0) (by norm_num)
  have h0 : switchingPlanConvex (0 : ℝ≥0) = switchingPlanMon := by
    simp
  rwa [h0] at h

/-- `switchingPlanAnti` is optimal for every separable cost function. -/
theorem isOptimalCoupling_switchingPlanAnti
    {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {c₁ : ℝ × ℝ → ℝ≥0∞} {c₂ : ℝ × ℝ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) :
    TauCeti.IsOptimalCoupling c switchingPlanAnti switchingMu switchingNu := by
  have h := isOptimalCoupling_switchingPlanConvex hc (t := 1) le_rfl
  have h1 : switchingPlanConvex (1 : ℝ≥0) = switchingPlanAnti := by
    simp [switchingPlanConvex_apply]
  rwa [h1] at h

/-- `switchingPlanIndep` is optimal for every separable cost function. -/
theorem isOptimalCoupling_switchingPlanIndep
    {c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} {c₁ : ℝ × ℝ → ℝ≥0∞} {c₂ : ℝ × ℝ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) :
    TauCeti.IsOptimalCoupling c switchingPlanIndep switchingMu switchingNu := by
  rw [switchingPlanIndep_eq_convex]
  exact isOptimalCoupling_switchingPlanConvex hc (by norm_num)

end SwitchingExample

/-! ### Lemma `lm:conditional_law`: Gluing Conditional Laws of Optimal Cardinal Flows -/

section ConditionalLaws

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- Coordinate-reordering measurable equivalence isolating `(y₁, x₂)` from `(X₁ × X₂) × Y₁`. -/
@[expose] def flowFstMiddleEquiv : ((X₁ × X₂) × Y₁) ≃ᵐ ((Y₁ × X₂) × X₁) where
  toFun w := ((w.2, w.1.2), w.1.1)
  invFun u := ((u.2, u.1.2), u.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)
  measurable_invFun :=
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)

/-- Application identity for `flowFstMiddleEquiv`. -/
@[simp, grind =]
theorem flowFstMiddleEquiv_apply (w : (X₁ × X₂) × Y₁) :
    flowFstMiddleEquiv w = ((w.2, w.1.2), w.1.1) :=
  rfl

/-- Inverse application identity for `flowFstMiddleEquiv`. -/
@[simp, grind =]
theorem flowFstMiddleEquiv_symm_apply (u : (Y₁ × X₂) × X₁) :
    flowFstMiddleEquiv.symm u = ((u.2, u.1.2), u.1.1) :=
  rfl

/-- Coordinate-reordering measurable equivalence isolating `(y₁, x₂)` from `X₂ × (Y₁ × Y₂)`. -/
@[expose] def flowSndMiddleEquiv : (X₂ × (Y₁ × Y₂)) ≃ᵐ ((Y₁ × X₂) × Y₂) where
  toFun w := ((w.2.1, w.1), w.2.2)
  invFun u := (u.1.2, (u.1.1, u.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  measurable_invFun :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- Application identity for `flowSndMiddleEquiv`. -/
@[simp, grind =]
theorem flowSndMiddleEquiv_apply (w : X₂ × (Y₁ × Y₂)) :
    flowSndMiddleEquiv w = ((w.2.1, w.1), w.2.2) :=
  rfl

/-- Inverse application identity for `flowSndMiddleEquiv`. -/
@[simp, grind =]
theorem flowSndMiddleEquiv_symm_apply (u : (Y₁ × X₂) × Y₂) :
    flowSndMiddleEquiv.symm u = (u.1.2, (u.1.1, u.2)) :=
  rfl

/-- Coordinate-reordering measurable equivalence grouping `(X₁ × X₂) × (Y₁ × Y₂)` into
`((Y₁ × X₂) × (X₁ × Y₂))`. -/
@[expose] def planMiddleEquiv : ((X₁ × X₂) × (Y₁ × Y₂)) ≃ᵐ ((Y₁ × X₂) × (X₁ × Y₂)) where
  toFun z := ((z.2.1, z.1.2), (z.1.1, z.2.2))
  invFun u := ((u.2.1, u.1.2), (u.1.1, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Application identity for `planMiddleEquiv`. -/
@[simp, grind =]
theorem planMiddleEquiv_apply (z : (X₁ × X₂) × (Y₁ × Y₂)) :
    planMiddleEquiv z = ((z.2.1, z.1.2), (z.1.1, z.2.2)) :=
  rfl

/-- Inverse application identity for `planMiddleEquiv`. -/
@[simp, grind =]
theorem planMiddleEquiv_symm_apply (u : (Y₁ × X₂) × (X₁ × Y₂)) :
    planMiddleEquiv.symm u = ((u.2.1, u.1.2), (u.1.1, u.2.2)) :=
  rfl

/-- Regular conditional law `f^(1)_{|(y₁, x₂)} : Kernel (Y₁ × X₂) X₁` of the first cardinal flow
given `(y₁, x₂) : Y₁ × X₂`. -/
def flowFstCondLaw (f₁ : Measure ((X₁ × X₂) × Y₁))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁] :
    Kernel (Y₁ × X₂) X₁ :=
  condLawFst (f₁.map flowFstMiddleEquiv)

/-- Unfolding identity for `flowFstCondLaw`. -/
theorem flowFstCondLaw_def (f₁ : Measure ((X₁ × X₂) × Y₁))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁] :
    flowFstCondLaw f₁ = condLawFst (f₁.map flowFstMiddleEquiv) := by
  unfold flowFstCondLaw
  rfl

/-- Application identity for `flowFstCondLaw`. -/
@[simp, grind =]
theorem flowFstCondLaw_apply (f₁ : Measure ((X₁ × X₂) × Y₁))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁] (p : Y₁ × X₂) :
    flowFstCondLaw f₁ p = condLawFst (f₁.map flowFstMiddleEquiv) p := by
  unfold flowFstCondLaw
  rfl

instance instIsMarkovKernelFlowFstCondLaw (f₁ : Measure ((X₁ × X₂) × Y₁))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁] :
    IsMarkovKernel (flowFstCondLaw f₁) := by
  rw [flowFstCondLaw_def]
  infer_instance

/-- Regular conditional law `f^(2)_{|(y₁, x₂)} : Kernel (Y₁ × X₂) Y₂` of the second cardinal flow
given `(y₁, x₂) : Y₁ × X₂`. -/
def flowSndCondLaw (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    Kernel (Y₁ × X₂) Y₂ :=
  condLawFst (f₂.map flowSndMiddleEquiv)

/-- Unfolding identity for `flowSndCondLaw`. -/
theorem flowSndCondLaw_def (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    flowSndCondLaw f₂ = condLawFst (f₂.map flowSndMiddleEquiv) := by
  unfold flowSndCondLaw
  rfl

/-- Application identity for `flowSndCondLaw`. -/
@[simp, grind =]
theorem flowSndCondLaw_apply (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] (p : Y₁ × X₂) :
    flowSndCondLaw f₂ p = condLawFst (f₂.map flowSndMiddleEquiv) p := by
  unfold flowSndCondLaw
  rfl

instance instIsMarkovKernelFlowSndCondLaw (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    IsMarkovKernel (flowSndCondLaw f₂) := by
  rw [flowSndCondLaw_def]
  infer_instance

/-- Product conditional kernel `p ↦ f^(1)_{|p} ⊗ f^(2)_{|p}` on `X₁ × Y₂` given `p : Y₁ × X₂`. -/
def indepCondKernel
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    Kernel (Y₁ × X₂) (X₁ × Y₂) :=
  (flowFstCondLaw f₁) ×ₖ (flowSndCondLaw f₂)

/-- Unfolding identity for `indepCondKernel`. -/
theorem indepCondKernel_def
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    indepCondKernel f₁ f₂ = (flowFstCondLaw f₁) ×ₖ (flowSndCondLaw f₂) := by
  unfold indepCondKernel
  rfl

/-- Application identity for `indepCondKernel`. -/
@[simp, grind =]
theorem indepCondKernel_apply
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂]
    (p : Y₁ × X₂) :
    indepCondKernel f₁ f₂ p = (flowFstCondLaw f₁ p).prod (flowSndCondLaw f₂ p) := by
  rw [indepCondKernel_def, Kernel.prod_apply]

instance instIsMarkovKernelIndepCondKernel
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    IsMarkovKernel (indepCondKernel f₁ f₂) := by
  rw [indepCondKernel_def]
  infer_instance

/-- The conditionally independent plan `((f^(1)_{|(y₁, x₂)} ⊗ f^(2)_{|(y₁, x₂)}) ⊗ ζ)` pulled
back to `(X₁ × X₂) × (Y₁ × Y₂)` (`\eqref{lm:piopt}`). -/
def indepCondPlan
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    Measure ((X₁ × X₂) × (Y₁ × Y₂)) :=
  (f₁.map (fun w ↦ (w.2, w.1.2)) ⊗ₘ indepCondKernel f₁ f₂).map planMiddleEquiv.symm

/-- Unfolding identity for `indepCondPlan`. -/
theorem indepCondPlan_def
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    indepCondPlan f₁ f₂ =
      (f₁.map (fun w ↦ (w.2, w.1.2)) ⊗ₘ indepCondKernel f₁ f₂).map planMiddleEquiv.symm := by
  unfold indepCondPlan
  rfl

/-- Application identity for `indepCondPlan`. -/
@[simp, grind =]
theorem indepCondPlan_apply
    (f₁ : Measure ((X₁ × X₂) × Y₁)) (f₂ : Measure (X₂ × (Y₁ × Y₂)))
    [StandardBorelSpace X₁] [Nonempty X₁] [IsFiniteMeasure f₁]
    [StandardBorelSpace Y₂] [Nonempty Y₂] [IsFiniteMeasure f₂] :
    indepCondPlan f₁ f₂ =
      (f₁.map (fun w ↦ (w.2, w.1.2)) ⊗ₘ indepCondKernel f₁ f₂).map planMiddleEquiv.symm := by
  unfold indepCondPlan
  rfl

/-- **Lemma `lm:conditional_law` (general gluing part, `\eqref{eq:piopt}`)**: given an optimal
cardinal flow `(f₁, f₂)` with pivot measure `ζ = f₁.map (fun w ↦ (w.2, w.1.2))` and any Markov
kernel `γ : Kernel (Y₁ × X₂) (X₁ × Y₂)` whose law `γ p` is a coupling of `flowFstCondLaw f₁ p`
and `flowSndCondLaw f₂ p` for `ζ`-a.e. `p`, the glued plan `π := (ζ ⊗ₘ γ).map planMiddleEquiv.symm`
is an optimal transportation plan between `μ` and `ν` satisfying `L(π) = (f₁, f₂)`. -/
theorem isOptimalCoupling_glueCondKernel
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    (hf : IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν)
    (γ : Kernel (Y₁ × X₂) (X₁ × Y₂)) [IsMarkovKernel γ]
    (hγ : ∀ᵐ p ∂(f₁.map (fun w ↦ (w.2, w.1.2))),
      TauCeti.IsCoupling (γ p) (flowFstCondLaw f₁ p) (flowSndCondLaw f₂ p)) :
    let ζ := f₁.map (fun w ↦ (w.2, w.1.2))
    let π := (ζ ⊗ₘ γ).map planMiddleEquiv.symm
    TauCeti.IsCoupling π μ ν ∧ toCardinalFlow π = (f₁, f₂) ∧ TauCeti.IsOptimalCoupling c π μ ν := by
  let ζ : Measure (Y₁ × X₂) := f₁.map (fun w ↦ (w.2, w.1.2))
  let π : Measure ((X₁ × X₂) × (Y₁ × Y₂)) := (ζ ⊗ₘ γ).map planMiddleEquiv.symm
  have hf₁_fst : (f₁.map flowFstMiddleEquiv).fst = ζ := by
    rw [Measure.fst, Measure.map_map measurable_fst flowFstMiddleEquiv.measurable]
    rfl
  have hf₂_fst : (f₂.map flowSndMiddleEquiv).fst = ζ := by
    rw [Measure.fst, Measure.map_map measurable_fst flowSndMiddleEquiv.measurable]
    exact hf.middle_eq.symm
  have hdis₁ : ζ ⊗ₘ flowFstCondLaw f₁ = f₁.map flowFstMiddleEquiv := by
    rw [flowFstCondLaw_def, ← hf₁_fst]
    exact disintegration_fst (f₁.map flowFstMiddleEquiv)
  have hdis₂ : ζ ⊗ₘ flowSndCondLaw f₂ = f₂.map flowSndMiddleEquiv := by
    rw [flowSndCondLaw_def, ← hf₂_fst]
    exact disintegration_fst (f₂.map flowSndMiddleEquiv)
  have hL1 : toCardinalFlow₁ π = f₁ := by
    have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hcomp : ((fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) ∘ planMiddleEquiv.symm) =
        flowFstMiddleEquiv.symm ∘ Prod.map id Prod.fst := by
      ext u <;> rfl
    have hm1 : (ζ ⊗ₘ γ).map (Prod.map id Prod.fst) = ζ ⊗ₘ flowFstCondLaw f₁ := by
      ext s hs
      have hmap : Measurable (Prod.map (id : Y₁ × X₂ → Y₁ × X₂) (Prod.fst : X₁ × Y₂ → X₁)) :=
        measurable_id.prodMap measurable_fst
      rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs), Measure.compProd_apply hs]
      refine lintegral_congr_ae ?_
      filter_upwards [hγ] with p hp
      have hpre :
          Prod.mk p ⁻¹' (Prod.map (id : Y₁ × X₂ → Y₁ × X₂) (Prod.fst : X₁ × Y₂ → X₁) ⁻¹' s) =
            Prod.fst ⁻¹' (Prod.mk p ⁻¹' s) := rfl
      rw [hpre, ← Measure.map_apply measurable_fst (hs.preimage measurable_prodMk_left),
        ← Measure.fst, hp.fst_eq]
    dsimp [π]
    rw [toCardinalFlow₁_apply, Measure.map_map hp1 planMiddleEquiv.symm.measurable, hcomp,
      ← Measure.map_map flowFstMiddleEquiv.symm.measurable (measurable_id.prodMap measurable_fst),
      hm1, hdis₁, Measure.map_map flowFstMiddleEquiv.symm.measurable flowFstMiddleEquiv.measurable]
    simp
  have hL2 : toCardinalFlow₂ π = f₂ := by
    have hp2 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hcomp : ((fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1.2, z.2)) ∘ planMiddleEquiv.symm) =
        flowSndMiddleEquiv.symm ∘ Prod.map id Prod.snd := by
      ext u <;> rfl
    have hm2 : (ζ ⊗ₘ γ).map (Prod.map id Prod.snd) = ζ ⊗ₘ flowSndCondLaw f₂ := by
      ext s hs
      have hmap : Measurable (Prod.map (id : Y₁ × X₂ → Y₁ × X₂) (Prod.snd : X₁ × Y₂ → Y₂)) :=
        measurable_id.prodMap measurable_snd
      rw [Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs), Measure.compProd_apply hs]
      refine lintegral_congr_ae ?_
      filter_upwards [hγ] with p hp
      have hpre :
          Prod.mk p ⁻¹' (Prod.map (id : Y₁ × X₂ → Y₁ × X₂) (Prod.snd : X₁ × Y₂ → Y₂) ⁻¹' s) =
            Prod.snd ⁻¹' (Prod.mk p ⁻¹' s) := rfl
      rw [hpre, ← Measure.map_apply measurable_snd (hs.preimage measurable_prodMk_left),
        ← Measure.snd, hp.snd_eq]
    dsimp [π]
    rw [toCardinalFlow₂_apply, Measure.map_map hp2 planMiddleEquiv.symm.measurable, hcomp,
      ← Measure.map_map flowSndMiddleEquiv.symm.measurable (measurable_id.prodMap measurable_snd),
      hm2, hdis₂, Measure.map_map flowSndMiddleEquiv.symm.measurable flowSndMiddleEquiv.measurable]
    simp
  have hflow : IsOptimalCardinalFlow c₁ c₂ (toCardinalFlow₁ π) (toCardinalFlow₂ π) μ ν := by
    rwa [hL1, hL2]
  have hopt : TauCeti.IsOptimalCoupling c π μ ν :=
    (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow hc hc₁ hc₂).mpr hflow
  refine ⟨hopt.toIsCoupling, ?_, hopt⟩
  rw [toCardinalFlow_apply]
  exact Prod.ext hL1 hL2

/-- **Lemma `lm:conditional_law` (product kernel specialization, `\eqref{lm:piopt}`)**: for any
optimal cardinal flow `(f₁, f₂)`, the conditionally independent plan `indepCondPlan f₁ f₂` is an
optimal transportation plan between `μ` and `ν` satisfying `L(indepCondPlan f₁ f₂) = (f₁, f₂)`. -/
theorem isOptimalCoupling_indepCondPlan
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂]
    (hf : IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν) :
    TauCeti.IsCoupling (indepCondPlan f₁ f₂) μ ν ∧
      toCardinalFlow (indepCondPlan f₁ f₂) = (f₁, f₂) ∧
      TauCeti.IsOptimalCoupling c (indepCondPlan f₁ f₂) μ ν := by
  refine isOptimalCoupling_glueCondKernel hc hc₁ hc₂ hf (indepCondKernel f₁ f₂) ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [indepCondKernel_apply]
  exact TauCeti.isCoupling_prod (flowFstCondLaw f₁ p) (flowSndCondLaw f₂ p)

/-! ### Conditional Independence Under Unique Optimal Transport Plans -/

/-- Coordinate-reordering measurable equivalence isolating `(x₁, y₂)` from `(X₁ × X₂) × (Y₁ × Y₂)`,
used to state conditional independence of `X₂` and `Y₁` given `(X₁, Y₂)`. -/
@[expose] def planOuterEquiv : ((X₁ × X₂) × (Y₁ × Y₂)) ≃ᵐ ((X₁ × Y₂) × (X₂ × Y₁)) where
  toFun z := ((z.1.1, z.2.2), (z.1.2, z.2.1))
  invFun u := ((u.1.1, u.2.1), (u.2.2, u.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))

/-- Application identity for `planOuterEquiv`. -/
@[simp, grind =]
theorem planOuterEquiv_apply (z : (X₁ × X₂) × (Y₁ × Y₂)) :
    planOuterEquiv z = ((z.1.1, z.2.2), (z.1.2, z.2.1)) :=
  rfl

/-- Inverse application identity for `planOuterEquiv`. -/
@[simp, grind =]
theorem planOuterEquiv_symm_apply (u : (X₁ × Y₂) × (X₂ × Y₁)) :
    planOuterEquiv.symm u = ((u.1.1, u.2.1), (u.2.2, u.1.2)) :=
  rfl

/-- **Theorem (`corpe.tex`, item 1, `\ref{pt_1}`)**: if the optimal transportation plan `π`
between `μ` and `ν` for a separable cost `c = c₁ + c₂` is unique, then `X₁` and `Y₂` are
conditionally independent given `(X₂, Y₁)`, i.e. the conditional kernel of `π.map planMiddleEquiv`
given `(y₁, x₂)` agrees `ζ`-almost everywhere with the product kernel
`(flowFstCondLaw (toCardinalFlow₁ π) p).prod (flowSndCondLaw (toCardinalFlow₂ π) p)`. -/
theorem condIndep_fst_snd_of_unique_optimalCoupling
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁] [Nonempty X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂] [Nonempty Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))} [IsProbabilityMeasure π]
    (hopt : TauCeti.IsOptimalCoupling c π μ ν)
    (huniq : ∀ π', TauCeti.IsOptimalCoupling c π' μ ν → π' = π) :
    let f₁ := toCardinalFlow₁ π
    let f₂ := toCardinalFlow₂ π
    let ζ := f₁.map (fun w ↦ (w.2, w.1.2))
    (π.map planMiddleEquiv).condKernel =ᵐ[ζ] indepCondKernel f₁ f₂ := by
  let f₁ : Measure ((X₁ × X₂) × Y₁) := toCardinalFlow₁ π
  let f₂ : Measure (X₂ × (Y₁ × Y₂)) := toCardinalFlow₂ π
  let ζ : Measure (Y₁ × X₂) := f₁.map (fun w ↦ (w.2, w.1.2))
  have hf_opt : IsOptimalCardinalFlow c₁ c₂ f₁ f₂ μ ν :=
    (isOptimalCoupling_iff_isOptimalCardinalFlow_toCardinalFlow hc hc₁ hc₂).mp hopt
  obtain ⟨_, _, hindep_opt⟩ := isOptimalCoupling_indepCondPlan hc hc₁ hc₂ hf_opt
  have hpi_eq : indepCondPlan f₁ f₂ = π := huniq _ hindep_opt
  have hcomp_eq : ζ ⊗ₘ indepCondKernel f₁ f₂ = π.map planMiddleEquiv := by
    have hmap := congrArg (Measure.map planMiddleEquiv) hpi_eq
    rw [indepCondPlan_apply, Measure.map_map planMiddleEquiv.measurable
      planMiddleEquiv.symm.measurable] at hmap
    simpa using hmap
  have hmid_fst : (π.map planMiddleEquiv).fst = ζ := by
    have hp1 : Measurable (fun z : (X₁ × X₂) × (Y₁ × Y₂) ↦ (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    dsimp [ζ, f₁]
    rw [toCardinalFlow₁_apply, Measure.fst,
      Measure.map_map measurable_fst planMiddleEquiv.measurable,
      Measure.map_map hm1 hp1]
    rfl
  have hcoup_mid : TauCeti.IsCoupling (π.map planMiddleEquiv) ζ (π.map planMiddleEquiv).snd :=
    ⟨hmid_fst, rfl⟩
  exact (hcoup_mid.ae_eq_condKernel_iff_compProd_eq (indepCondKernel f₁ f₂)).mpr hcomp_eq |>.symm

/-- **Theorem (`corpe.tex`, item 2, `\ref{pt_2}`)**: if the optimal transportation plan `π`
between `μ` and `ν` for a separable cost `c = c₁ + c₂` is unique, then `X₂` and `Y₁` are
conditionally independent given `(X₁, Y₂)`, i.e. the conditional kernel of `π.map planOuterEquiv`
given `q : X₁ × Y₂` agrees `π.map (fun z ↦ (z.1.1, z.2.2))`-almost everywhere with the product
kernel `indepCondKernel g₁ g₂ q.swap`, where `(g₁, g₂)` is the cardinal flow of the
factor-swapped coupling `π.map (Prod.map Prod.swap Prod.swap)`. -/
theorem condIndep_snd_fst_of_unique_optimalCoupling
    [TopologicalSpace X₁] [PolishSpace X₁] [BorelSpace X₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [BorelSpace X₂] [Nonempty X₂]
    [TopologicalSpace Y₁] [PolishSpace Y₁] [BorelSpace Y₁] [Nonempty Y₁]
    [TopologicalSpace Y₂] [PolishSpace Y₂] [BorelSpace Y₂]
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))} [IsProbabilityMeasure π]
    (hopt : TauCeti.IsOptimalCoupling c π μ ν)
    (huniq : ∀ π', TauCeti.IsOptimalCoupling c π' μ ν → π' = π) :
    let πSwap := π.map (Prod.map Prod.swap Prod.swap)
    let g₁ := toCardinalFlow₁ πSwap
    let g₂ := toCardinalFlow₂ πSwap
    let ζOuter := π.map (fun z ↦ (z.1.1, z.2.2))
    (π.map planOuterEquiv).condKernel =ᵐ[ζOuter]
      fun q : X₁ × Y₂ ↦ indepCondKernel g₁ g₂ q.swap := by
  let eX : X₁ × X₂ ≃ᵐ X₂ × X₁ := MeasurableEquiv.prodComm
  let eY : Y₁ × Y₂ ≃ᵐ Y₂ × Y₁ := MeasurableEquiv.prodComm
  let πSwap : Measure ((X₂ × X₁) × (Y₂ × Y₁)) := π.map (Prod.map eX eY)
  let μSwap : Measure (X₂ × X₁) := μ.map eX
  let νSwap : Measure (Y₂ × Y₁) := ν.map eY
  let cSwap : (X₂ × X₁) × (Y₂ × Y₁) → ℝ≥0∞ := fun z ↦ c (eX.symm z.1, eY.symm z.2)
  have hcSwap : IsSeparableCost cSwap c₂ c₁ := by
    rw [isSeparableCost_iff]
    intro x₂ x₁ y₂ y₁
    have h1 : (MeasurableEquiv.prodComm : X₁ × X₂ ≃ᵐ X₂ × X₁).symm (x₂, x₁) = (x₁, x₂) := rfl
    have h2 : (MeasurableEquiv.prodComm : Y₁ × Y₂ ≃ᵐ Y₂ × Y₁).symm (y₂, y₁) = (y₁, y₂) := rfl
    dsimp [cSwap, eX, eY]
    rw [h1, h2, isSeparableCost_iff.mp hc x₁ x₂ y₁ y₂, add_comm]
  have hoptSwap : TauCeti.IsOptimalCoupling cSwap πSwap μSwap νSwap :=
    hopt.map eX eY
  have huniqSwap : ∀ σ', TauCeti.IsOptimalCoupling cSwap σ' μSwap νSwap → σ' = πSwap := by
    intro σ' hσ'
    have hm : TauCeti.IsOptimalCoupling c (σ'.map (Prod.map eX.symm eY.symm))
        (μSwap.map eX.symm) (νSwap.map eY.symm) := by
      convert hσ'.map eX.symm eY.symm using 1
    have hμb : μSwap.map eX.symm = μ := by
      dsimp [μSwap]
      rw [Measure.map_map eX.symm.measurable eX.measurable]
      simp
    have hνb : νSwap.map eY.symm = ν := by
      dsimp [νSwap]
      rw [Measure.map_map eY.symm.measurable eY.measurable]
      simp
    have hback : TauCeti.IsOptimalCoupling c (σ'.map (Prod.map eX.symm eY.symm)) μ ν := by
      rwa [hμb, hνb] at hm
    have hback_eq := huniq _ hback
    have hfwd := congrArg (Measure.map (Prod.map eX eY)) hback_eq
    rw [Measure.map_map (eX.measurable.prodMap eY.measurable)
      (eX.symm.measurable.prodMap eY.symm.measurable)] at hfwd
    have hid : (Prod.map (eX : X₁ × X₂ → X₂ × X₁) (eY : Y₁ × Y₂ → Y₂ × Y₁)) ∘
        (Prod.map eX.symm eY.symm) = id := by
      ext p <;> simp
    rw [hid, Measure.map_id] at hfwd
    exact hfwd
  have h1 := condIndep_fst_snd_of_unique_optimalCoupling
    (X₁ := X₂) (X₂ := X₁) (Y₁ := Y₂) (Y₂ := Y₁)
    hcSwap hc₂ hc₁ hoptSwap huniqSwap
  let g₁ : Measure ((X₂ × X₁) × Y₂) := toCardinalFlow₁ πSwap
  let g₂ : Measure (X₁ × (Y₂ × Y₁)) := toCardinalFlow₂ πSwap
  let ζ' : Measure (Y₂ × X₁) := g₁.map (fun w ↦ (w.2, w.1.2))
  let ζOuter : Measure (X₁ × Y₂) := π.map (fun z ↦ (z.1.1, z.2.2))
  have hζ'_swap : ζ'.map Prod.swap = ζOuter := by
    have hp1 : Measurable (fun z : (X₂ × X₁) × (Y₂ × Y₁) ↦ (z.1, z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hm1 : Measurable (fun w : (X₂ × X₁) × Y₂ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    dsimp [ζ', g₁, πSwap, ζOuter]
    rw [toCardinalFlow₁_apply, Measure.map_map hm1 hp1,
      Measure.map_map (hm1.comp hp1) (eX.measurable.prodMap eY.measurable),
      Measure.map_map measurable_swap ((hm1.comp hp1).comp (eX.measurable.prodMap eY.measurable))]
    rfl
  have hmid_swap : (πSwap.map planMiddleEquiv).map (Prod.map Prod.swap id) =
      π.map planOuterEquiv := by
    have hmap : Measurable (Prod.map (Prod.swap : Y₂ × X₁ → X₁ × Y₂) (id : X₂ × Y₁ → X₂ × Y₁)) :=
      measurable_swap.prodMap measurable_id
    dsimp [πSwap]
    rw [Measure.map_map planMiddleEquiv.measurable (eX.measurable.prodMap eY.measurable),
      Measure.map_map hmap (planMiddleEquiv.measurable.comp (eX.measurable.prodMap eY.measurable))]
    rfl
  let κOuter : Kernel (X₁ × Y₂) (X₂ × Y₁) :=
    (indepCondKernel g₁ g₂).comap Prod.swap measurable_swap
  have hcomp_κ : ζOuter ⊗ₘ κOuter = π.map planOuterEquiv := by
    have hmid_fst : (πSwap.map planMiddleEquiv).fst = ζ' := by
      have hp1 : Measurable (fun z : (X₂ × X₁) × (Y₂ × Y₁) ↦ (z.1, z.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hm1 : Measurable (fun w : (X₂ × X₁) × Y₂ ↦ (w.2, w.1.2)) :=
        measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      dsimp [ζ', g₁]
      rw [toCardinalFlow₁_apply, Measure.fst,
        Measure.map_map measurable_fst planMiddleEquiv.measurable,
        Measure.map_map hm1 hp1]
      rfl
    have hcoup_mid :
        TauCeti.IsCoupling (πSwap.map planMiddleEquiv) ζ' (πSwap.map planMiddleEquiv).snd :=
      ⟨hmid_fst, rfl⟩
    have hcomp_mid : ζ' ⊗ₘ indepCondKernel g₁ g₂ = πSwap.map planMiddleEquiv :=
      (hcoup_mid.ae_eq_condKernel_iff_compProd_eq (indepCondKernel g₁ g₂)).mp h1.symm
    have hmap : Measurable (Prod.map (Prod.swap : Y₂ × X₁ → X₁ × Y₂) (id : X₂ × Y₁ → X₂ × Y₁)) :=
      measurable_swap.prodMap measurable_id
    ext s hs
    rw [← hmid_swap, Measure.map_apply hmap hs, ← hcomp_mid,
      Measure.compProd_apply (hmap hs), Measure.compProd_apply hs, ← hζ'_swap,
      lintegral_map _ measurable_swap]
    · rfl
    · exact Kernel.measurable_kernel_prodMk_left hs
  have houter_fst : (π.map planOuterEquiv).fst = ζOuter := by
    rw [Measure.fst, Measure.map_map measurable_fst planOuterEquiv.measurable]
    rfl
  have hcoup_outer :
      TauCeti.IsCoupling (π.map planOuterEquiv) ζOuter (π.map planOuterEquiv).snd :=
    ⟨houter_fst, rfl⟩
  have hae := (hcoup_outer.ae_eq_condKernel_iff_compProd_eq κOuter).mpr hcomp_κ
  exact hae.symm

end ConditionalLaws

/-! ### Corollary `lm:pivotdelta`: Dirac Marginals and Universal Optimality -/

section PivotDelta

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- **Corollary `lm:pivotdelta` (part 1, `\eqref{eq:casopar1}`)**: if `μ.snd = Measure.dirac x₂₀`,
then the unique intermediate measure between `μ` and `ν` is `ν.fst.prod (Measure.dirac x₂₀)`. -/
theorem intermediateMeasure_eq_prod_dirac_of_snd_eq_dirac
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} [IsProbabilityMeasure ν]
    {x₂₀ : X₂} (hμ : μ.snd = Measure.dirac x₂₀)
    {ζ : Measure (Y₁ × X₂)} (hζ_snd : ζ.snd = μ.snd) (hζ_fst : ζ.fst = ν.fst) :
    ζ = ν.fst.prod (Measure.dirac x₂₀) := by
  have _ := ‹IsProbabilityMeasure ν›
  have hc : TauCeti.IsCoupling (ζ.map Prod.swap) (Measure.dirac x₂₀) ν.fst :=
    ⟨by rw [Measure.fst_map_swap, hζ_snd, hμ], by rw [Measure.snd_map_swap]; exact hζ_fst⟩
  have hswap : (ζ.map Prod.swap).map Prod.swap = ζ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    simp
  rw [← hswap, hc.eq_map_prodMk, Measure.map_map measurable_swap measurable_prodMk_left]
  ext s hs
  rw [Measure.map_apply (measurable_swap.comp measurable_prodMk_left) hs, Measure.prod_apply hs]
  simp_rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
  exact (lintegral_indicator_one ((measurable_swap.comp measurable_prodMk_left) hs)).symm

/-- Any cardinal flow between `μ` and `ν` with `μ.snd = Measure.dirac x₂₀` glues on the common
middle marginal `ν.fst.prod (Measure.dirac x₂₀)`. -/
theorem cardinalFlow_middle_eq_prod_dirac_of_snd_eq_dirac
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} [IsProbabilityMeasure ν]
    {x₂₀ : X₂} (hμ : μ.snd = Measure.dirac x₂₀)
    (hf : IsCardinalFlow f₁ f₂ μ ν) :
    f₁.map (fun w ↦ (w.2, w.1.2)) = ν.fst.prod (Measure.dirac x₂₀) ∧
      f₂.map (fun w ↦ (w.2.1, w.1)) = ν.fst.prod (Measure.dirac x₂₀) := by
  have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hζ_snd : (f₁.map (fun w ↦ (w.2, w.1.2))).snd = μ.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hm1]
    change Measure.map (Prod.snd ∘ Prod.fst) f₁ = μ.snd
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hf.fst_eq, Measure.snd]
  have hζ_fst : (f₁.map (fun w ↦ (w.2, w.1.2))).fst = ν.fst := by
    rw [hf.middle_eq, Measure.fst, Measure.map_map measurable_fst hm2]
    change Measure.map (Prod.fst ∘ Prod.snd) f₂ = ν.fst
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hf.snd_eq, Measure.fst]
  have h1 := intermediateMeasure_eq_prod_dirac_of_snd_eq_dirac hμ hζ_snd hζ_fst
  exact ⟨h1, hf.middle_eq.symm.trans h1⟩

/-- **Corollary `lm:pivotdelta` (part 2, `\eqref{eq:casopar2}`)**: if `ν.fst = Measure.dirac y₁₀`,
then the unique intermediate measure between `μ` and `ν` is `(Measure.dirac y₁₀).prod μ.snd`. -/
theorem intermediateMeasure_eq_dirac_prod_of_fst_eq_dirac
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} [IsProbabilityMeasure μ]
    {y₁₀ : Y₁} (hν : ν.fst = Measure.dirac y₁₀)
    {ζ : Measure (Y₁ × X₂)} (hζ_snd : ζ.snd = μ.snd) (hζ_fst : ζ.fst = ν.fst) :
    ζ = (Measure.dirac y₁₀).prod μ.snd := by
  have hc : TauCeti.IsCoupling ζ (Measure.dirac y₁₀) μ.snd :=
    ⟨hζ_fst.trans hν, hζ_snd⟩
  rw [hc.eq_map_prodMk, Measure.dirac_prod]

/-- Any cardinal flow between `μ` and `ν` with `ν.fst = Measure.dirac y₁₀` glues on the common
middle marginal `(Measure.dirac y₁₀).prod μ.snd`. -/
theorem cardinalFlow_middle_eq_dirac_prod_of_fst_eq_dirac
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)} [IsProbabilityMeasure μ]
    {y₁₀ : Y₁} (hν : ν.fst = Measure.dirac y₁₀)
    (hf : IsCardinalFlow f₁ f₂ μ ν) :
    f₁.map (fun w ↦ (w.2, w.1.2)) = (Measure.dirac y₁₀).prod μ.snd ∧
      f₂.map (fun w ↦ (w.2.1, w.1)) = (Measure.dirac y₁₀).prod μ.snd := by
  have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hζ_snd : (f₁.map (fun w ↦ (w.2, w.1.2))).snd = μ.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hm1]
    change Measure.map (Prod.snd ∘ Prod.fst) f₁ = μ.snd
    rw [← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, hf.fst_eq, Measure.snd]
  have hζ_fst : (f₁.map (fun w ↦ (w.2, w.1.2))).fst = ν.fst := by
    rw [hf.middle_eq, Measure.fst, Measure.map_map measurable_fst hm2]
    change Measure.map (Prod.fst ∘ Prod.snd) f₂ = ν.fst
    rw [← Measure.map_map measurable_fst measurable_snd, ← Measure.snd, hf.snd_eq, Measure.fst]
  have h1 := intermediateMeasure_eq_dirac_prod_of_fst_eq_dirac hν hζ_snd hζ_fst
  exact ⟨h1, hf.middle_eq.symm.trans h1⟩

/-- When both `μ.snd = Measure.dirac x₂₀` and `ν.fst = Measure.dirac y₁₀`, the unique
intermediate measure between `μ` and `ν` is `Measure.dirac (y₁₀, x₂₀)`. -/
theorem intermediateMeasure_eq_dirac_of_snd_and_fst_eq_dirac
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x₂₀ : X₂} {y₁₀ : Y₁}
    (hμ : μ.snd = Measure.dirac x₂₀) (hν : ν.fst = Measure.dirac y₁₀)
    {ζ : Measure (Y₁ × X₂)} (hζ_snd : ζ.snd = μ.snd) (hζ_fst : ζ.fst = ν.fst) :
    ζ = Measure.dirac (y₁₀, x₂₀) := by
  have _ := ‹IsProbabilityMeasure ν›
  rw [intermediateMeasure_eq_dirac_prod_of_fst_eq_dirac hν hζ_snd hζ_fst, hμ,
    Measure.dirac_prod_dirac]

/-- **Corollary `lm:pivotdelta` (uniqueness of cardinal flow)**: when both `μ.snd = Measure.dirac
x₂₀` and `ν.fst = Measure.dirac y₁₀`, `(μ.prod (Measure.dirac y₁₀), (Measure.dirac x₂₀).prod ν)`
is the unique cardinal flow between `μ` and `ν`. -/
theorem cardinalFlow_iff_of_snd_and_fst_eq_dirac
    {f₁ : Measure ((X₁ × X₂) × Y₁)} {f₂ : Measure (X₂ × (Y₁ × Y₂))}
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x₂₀ : X₂} {y₁₀ : Y₁}
    (hμ : μ.snd = Measure.dirac x₂₀) (hν : ν.fst = Measure.dirac y₁₀) :
    IsCardinalFlow f₁ f₂ μ ν ↔
      f₁ = μ.prod (Measure.dirac y₁₀) ∧ f₂ = (Measure.dirac x₂₀).prod ν := by
  constructor
  · intro hf
    have hm1 : Measurable (fun w : (X₁ × X₂) × Y₁ ↦ (w.2, w.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hm2 : Measurable (fun w : X₂ × (Y₁ × Y₂) ↦ (w.2.1, w.1)) :=
      (measurable_fst.comp measurable_snd).prodMk measurable_fst
    have hmid1 : f₁.map (fun w ↦ (w.2, w.1.2)) = Measure.dirac (y₁₀, x₂₀) := by
      rw [(cardinalFlow_middle_eq_dirac_prod_of_fst_eq_dirac hν hf).1, hμ,
        Measure.dirac_prod_dirac]
    have hmid2 : f₂.map (fun w ↦ (w.2.1, w.1)) = Measure.dirac (y₁₀, x₂₀) :=
      hf.middle_eq.symm.trans hmid1
    have hf₁_snd : f₁.snd = Measure.dirac y₁₀ := by
      have h1 : (f₁.map (fun w ↦ (w.2, w.1.2))).fst = f₁.snd := by
        rw [Measure.fst, Measure.map_map measurable_fst hm1]
        rfl
      rw [← h1, hmid1, Measure.fst, Measure.map_dirac' measurable_fst]
    have hf₂_fst : f₂.fst = Measure.dirac x₂₀ := by
      have h2 : (f₂.map (fun w ↦ (w.2.1, w.1))).snd = f₂.fst := by
        rw [Measure.snd, Measure.map_map measurable_snd hm2]
        rfl
      rw [← h2, hmid2, Measure.snd, Measure.map_dirac' measurable_snd]
    have hc₁ : TauCeti.IsCoupling (f₁.map Prod.swap) (Measure.dirac y₁₀) μ :=
      ⟨by rw [Measure.fst_map_swap]; exact hf₁_snd, by rw [Measure.snd_map_swap]; exact hf.fst_eq⟩
    have hf₁_eq : f₁ = μ.prod (Measure.dirac y₁₀) := by
      have hswap : (f₁.map Prod.swap).map Prod.swap = f₁ := by
        rw [Measure.map_map measurable_swap measurable_swap]
        simp
      rw [← hswap, hc₁.eq_map_prodMk, Measure.map_map measurable_swap measurable_prodMk_left]
      ext s hs
      rw [Measure.map_apply (measurable_swap.comp measurable_prodMk_left) hs, Measure.prod_apply hs]
      simp_rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
      exact (lintegral_indicator_one ((measurable_swap.comp measurable_prodMk_left) hs)).symm
    have hc₂ : TauCeti.IsCoupling f₂ (Measure.dirac x₂₀) ν :=
      ⟨hf₂_fst, hf.snd_eq⟩
    have hf₂_eq : f₂ = (Measure.dirac x₂₀).prod ν := by
      rw [hc₂.eq_map_prodMk, Measure.dirac_prod]
    exact ⟨hf₁_eq, hf₂_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hprod := prodCardinalFlow_isCardinalFlow μ ν
    simp only [prodCardinalFlow_apply, hμ, hν] at hprod
    exact hprod

/-- When both `μ.snd = Measure.dirac x₂₀` and `ν.fst = Measure.dirac y₁₀`, every coupling `π` of
`μ` and `ν` satisfies `L(π) = (μ.prod (Measure.dirac y₁₀), (Measure.dirac x₂₀).prod ν)`. -/
theorem toCardinalFlow_eq_of_snd_and_fst_eq_dirac
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x₂₀ : X₂} {y₁₀ : Y₁}
    (hμ : μ.snd = Measure.dirac x₂₀) (hν : ν.fst = Measure.dirac y₁₀)
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))} (hπ : TauCeti.IsCoupling π μ ν) :
    toCardinalFlow π = (μ.prod (Measure.dirac y₁₀), (Measure.dirac x₂₀).prod ν) := by
  have hf := (cardinalFlow_iff_of_snd_and_fst_eq_dirac hμ hν).mp (toCardinalFlow_isCardinalFlow hπ)
  rw [toCardinalFlow_apply]
  exact Prod.ext hf.1 hf.2

/-- **Corollary `lm:pivotdelta` (universal optimality)**: if `μ.snd = Measure.dirac x₂₀` and
`ν.fst = Measure.dirac y₁₀`, then for every separable cost function `c = c₁ + c₂`, every
coupling `π` of `μ` and `ν` is an optimal transportation plan. -/
theorem isOptimalCoupling_of_snd_and_fst_eq_dirac
    {μ : Measure (X₁ × X₂)} {ν : Measure (Y₁ × Y₂)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x₂₀ : X₂} {y₁₀ : Y₁}
    (hμ : μ.snd = Measure.dirac x₂₀) (hν : ν.fst = Measure.dirac y₁₀)
    {c : (X₁ × X₂) × (Y₁ × Y₂) → ℝ≥0∞} {c₁ : X₁ × Y₁ → ℝ≥0∞} {c₂ : X₂ × Y₂ → ℝ≥0∞}
    (hc : IsSeparableCost c c₁ c₂) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    {π : Measure ((X₁ × X₂) × (Y₁ × Y₂))} (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.IsOptimalCoupling c π μ ν := by
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨hπ, fun σ hσ ↦ ?_⟩
  have hLπ := toCardinalFlow_eq_of_snd_and_fst_eq_dirac hμ hν hπ
  have hLσ := toCardinalFlow_eq_of_snd_and_fst_eq_dirac hμ hν hσ
  rw [toCardinalFlow_apply] at hLπ hLσ
  rw [lintegral_eq_cardinalFlowCost hc hc₁ hc₂ π, lintegral_eq_cardinalFlowCost hc hc₁ hc₂ σ,
    cardinalFlowCost_apply, cardinalFlowCost_apply,
    (Prod.mk.inj hLπ).1, (Prod.mk.inj hLπ).2,
    (Prod.mk.inj hLσ).1, (Prod.mk.inj hLσ).2]

end PivotDelta

end Papers.arxiv_2105_07278
