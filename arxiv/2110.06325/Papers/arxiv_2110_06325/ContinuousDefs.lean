module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2110_06325.DiscreteDefs

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Continuous Definitions and Adaptive Binning Coincidence (ABC) Test

Core continuous uniformity-testing definitions, `L`-Lipschitz density classes, uniform binning, and
the Adaptive Binning Coincidence (ABC) test (Algorithm 2) from S. Salgia, Q. Zhao, and L. Tong,
"As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing" (`arXiv:2110.06325v1`).

## Main declarations

- `Papers.arxiv_2110_06325.continuousUniformMeasure`: Lebesgue uniform measure on `[0, 1]`.
- `Papers.arxiv_2110_06325.IsUnitIntervalLipDensity`,
  `Papers.arxiv_2110_06325.continuousAltSet`: class `P([0, 1]; L)` and composite alternative
  `C_L(ε)` of `L`-Lipschitz probability densities on `[0, 1]`.
- `Papers.arxiv_2110_06325.binIndex`, `Papers.arxiv_2110_06325.binnedPMF`: uniform `m`-bin
  discretization map and histogram distribution `p^Δ`.
- `Papers.arxiv_2110_06325.abcDecision`, `Papers.arxiv_2110_06325.abcSampleCount`: Adaptive
  Binning Coincidence Test (Algorithm 2) decision and random stopping sample count.

## Source correspondence

- `continuous_distributions.tex` (`\label{alg:ABC}`, `\label{thm:abc_samp_complexity}`) of
  `arXiv:2110.06325v1`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Continuous Uniformity Testing, Densities & Binning -/

/-- Null distribution on `[0, 1]`: Lebesgue uniform measure on `(0, 1]`. -/
def continuousUniformMeasure : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

/-- Definitional unfolding of `continuousUniformMeasure`. -/
lemma continuousUniformMeasure_def :
    continuousUniformMeasure = TauCeti.Probability.uniformMeasure 0 1 := by rfl

instance instIsProbabilityMeasureContinuousUniform :
    IsProbabilityMeasure continuousUniformMeasure := by
  rw [continuousUniformMeasure_def]
  infer_instance

/-- Predicate characterizing `L`-Lipschitz probability density functions on `[0, 1]`. -/
def IsUnitIntervalLipDensity (L : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  LipschitzOnWith L f (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
    ∫ x in Set.Icc (0 : ℝ) 1, f x = 1

/-- Definitional unfolding of `IsUnitIntervalLipDensity`. -/
lemma isUnitIntervalLipDensity_def (L : ℝ≥0) (f : ℝ → ℝ) :
    IsUnitIntervalLipDensity L f =
      (LipschitzOnWith L f (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
        ∫ x in Set.Icc (0 : ℝ) 1, f x = 1) := by rfl

/-- Characterization lemma for `IsUnitIntervalLipDensity`. -/
@[simp, grind =]
lemma isUnitIntervalLipDensity_iff {L : ℝ≥0} {f : ℝ → ℝ} :
    IsUnitIntervalLipDensity L f ↔
      LipschitzOnWith L f (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧
        ∫ x in Set.Icc (0 : ℝ) 1, f x = 1 := by rfl

/-- Probability measure on `ℝ` supported on `[0, 1]` with density `f`. -/
def densityMeasureOnUnit (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional unfolding of `densityMeasureOnUnit`. -/
lemma densityMeasureOnUnit_def (f : ℝ → ℝ) :
    densityMeasureOnUnit f =
      (volume.restrict (Set.Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- Class `P([0, 1]; L)` of probability distributions on `[0, 1]` with `L`-Lipschitz densities. -/
def continuousLipClass (L : ℝ≥0) : Set (Measure ℝ) :=
  {μ | ∃ f, IsUnitIntervalLipDensity L f ∧ μ = densityMeasureOnUnit f}

/-- Definitional unfolding of `continuousLipClass`. -/
lemma continuousLipClass_def (L : ℝ≥0) :
    continuousLipClass L =
      {μ | ∃ f, IsUnitIntervalLipDensity L f ∧ μ = densityMeasureOnUnit f} := by
  rfl

/-- Membership characterization for `continuousLipClass`. -/
@[simp, grind =]
lemma mem_continuousLipClass_iff {L : ℝ≥0} {μ : Measure ℝ} :
    μ ∈ continuousLipClass L ↔ ∃ f, IsUnitIntervalLipDensity L f ∧ μ = densityMeasureOnUnit f := by
  rfl

/-- Alternative composite class `C_L(ε)` of `L`-Lipschitz distributions at `ℓ₁` distance `> ε`
from the uniform distribution on `[0, 1]`. -/
def continuousAltSet (L : ℝ≥0) (ε : ℝ) : Set (Measure ℝ) :=
  {μ | μ ∈ continuousLipClass L ∧ ε < tvDist μ continuousUniformMeasure}

/-- Definitional unfolding of `continuousAltSet`. -/
lemma continuousAltSet_def (L : ℝ≥0) (ε : ℝ) :
    continuousAltSet L ε =
      {μ | μ ∈ continuousLipClass L ∧ ε < tvDist μ continuousUniformMeasure} := by rfl

/-- Membership characterization for `continuousAltSet`. -/
@[simp, grind =]
lemma mem_continuousAltSet_iff {L : ℝ≥0} {ε : ℝ} {μ : Measure ℝ} :
    μ ∈ continuousAltSet L ε ↔
      (∃ f, IsUnitIntervalLipDensity L f ∧ μ = densityMeasureOnUnit f) ∧
        ε < tvDist μ continuousUniformMeasure := by rfl

/-- `IsUnitIntervalLipDensity` implies `densityMeasureOnUnit f` is a probability measure. -/
lemma isProbabilityMeasure_densityMeasureOnUnit {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : IsUnitIntervalLipDensity L f) :
    IsProbabilityMeasure (densityMeasureOnUnit f) := by
  refine ⟨?_⟩
  rw [densityMeasureOnUnit_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.1.continuousOn
  have hint : IntegrableOn f (Set.Icc 0 1) := hcont.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc 0 1)] f :=
    ae_restrict_of_forall_mem measurableSet_Icc hf.2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hf.2.2, ENNReal.ofReal_one]

/-- Real measure of a subset `s ⊆ [0, 1]` under `densityMeasureOnUnit f` equals `∫ x in s, f x`. -/
theorem densityMeasureOnUnit_real_apply {L : ℝ≥0} {f : ℝ → ℝ} (hf : IsUnitIntervalLipDensity L f)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Icc (0 : ℝ) 1) :
    (densityMeasureOnUnit f).real s = ∫ x in s, f x := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.1.continuousOn
  have hint : IntegrableOn f s := hcont.integrableOn_Icc.mono_set hs_sub
  have hnonneg : 0 ≤ᵐ[volume.restrict s] f :=
    ae_restrict_of_forall_mem hs fun x hx ↦ hf.2.1 x (hs_sub hx)
  rw [Measure.real_def, densityMeasureOnUnit_def, withDensity_apply _ hs,
    Measure.restrict_restrict hs, inter_eq_self_of_subset_left hs_sub,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ENNReal.toReal_ofReal]
  exact integral_nonneg_of_ae hnonneg

/-- Total variation distance between `densityMeasureOnUnit f` and `continuousUniformMeasure`
equals `∫ x in Icc 0 1, |f x - 1|`. -/
theorem tvDist_densityMeasureOnUnit_uniform {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : IsUnitIntervalLipDensity L f) :
    tvDist (densityMeasureOnUnit f) continuousUniformMeasure =
      ∫ x in Set.Icc (0 : ℝ) 1, |f x - 1| := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.1.continuousOn
  have hint : IntegrableOn f (Set.Icc 0 1) := hcont.integrableOn_Icc
  have hvol_Ioc_Icc : (volume.restrict (Set.Icc (0 : ℝ) 1)) = volume.restrict (Set.Ioc 0 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hunif : continuousUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [continuousUniformMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul, hvol_Ioc_Icc]
    simp
  rw [hunif, densityMeasureOnUnit_def]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc 0 1)] f :=
    ae_restrict_of_forall_mem measurableSet_Icc hf.2.1
  have hmeas : AEMeasurable f (volume.restrict (Set.Icc 0 1)) :=
    (hcont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hf_enn_int :
      Integrable (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict (Set.Icc 0 1)) := by
    refine ⟨(ENNReal.continuous_ofReal.measurable.comp_aemeasurable hmeas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖ENNReal.ofReal (f x)‖ₑ
        = ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖f x‖ₑ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hnonneg] with x hx
          exact Real.eNorm_ofReal_of_nonneg hx
      _ < ⊤ := hint.hasFiniteIntegral
  rw [tvDist_withDensity_self_eq_integral hf_enn_int]
  refine integral_congr_ae ?_
  filter_upwards [hnonneg] with x hx
  rw [ENNReal.toReal_ofReal hx, abs_sub_comm]

/-- Uniform `m`-bin discretization index of `x ∈ ℝ` in `Fin m`: maps `x ∈ [i/m, (i+1)/m)` to `i`
and `x = 1` to `m - 1`. -/
def binIndex (m : ℕ) [NeZero m] (x : ℝ) : Fin m :=
  ⟨min (Nat.floor ((m : ℝ) * x)) (m - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos m) Nat.one_pos)⟩

/-- Definitional unfolding of `binIndex`. -/
lemma binIndex_def (m : ℕ) [NeZero m] (x : ℝ) :
    (binIndex m x).1 = min (Nat.floor ((m : ℝ) * x)) (m - 1) := by rfl

/-- Measurability of `binIndex m`. -/
lemma measurable_binIndex (m : ℕ) [NeZero m] : Measurable (binIndex m) := by
  have hmul : Measurable (fun x : ℝ ↦ (m : ℝ) * x) :=
    (measurable_const (a := (m : ℝ))).mul measurable_id
  have heq : binIndex m = (fun k : ℕ ↦ (⟨min k (m - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos m) Nat.one_pos)⟩ : Fin m)) ∘
      (fun x : ℝ ↦ Nat.floor ((m : ℝ) * x)) :=
    funext fun x ↦ Fin.ext (binIndex_def m x)
  rw [heq]
  exact measurable_from_top.comp (Nat.measurable_floor.comp hmul)

/-- For `x ∈ [(i : ℝ)/m, (i + 1 : ℝ)/m)`, `binIndex m x = i`. -/
lemma binIndex_eq_of_mem_Ico {m : ℕ} [NeZero m] (i : Fin m) {x : ℝ}
    (hx : x ∈ Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m)) :
    binIndex m x = i := by
  ext
  rw [binIndex_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlow : (i : ℝ) ≤ (m : ℝ) * x := by
    have := hx.1
    rwa [div_le_iff₀ hm_pos, mul_comm] at this
  have hhigh : (m : ℝ) * x < ((i : ℕ) + 1 : ℝ) := by
    have := hx.2
    rwa [lt_div_iff₀ hm_pos, mul_comm] at this
  have hfl : Nat.floor ((m : ℝ) * x) = i.1 := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i.1) hlow)]
    exact ⟨hlow, by exact_mod_cast hhigh⟩
  rw [hfl, min_eq_left (by omega)]

/-- On `(0, 1)`, the preimage `binIndex m ⁻¹' {i}` agrees with `Set.Ico (i/m) ((i+1)/m)`
up to endpoints. -/
lemma binIndex_preimage_inter_Ioo {m : ℕ} [NeZero m] (i : Fin m) :
    binIndex m ⁻¹' {i} ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∩ Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioo]
  refine ⟨fun ⟨hbin, hx0, hx1⟩ ↦ ⟨?_, hx0, hx1⟩, fun ⟨hico, hx0, hx1⟩ ↦
    ⟨binIndex_eq_of_mem_Ico i hico, hx0, hx1⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hfl_lt : Nat.floor ((m : ℝ) * x) < m := by
    rw [Nat.floor_lt (mul_nonneg hm_pos.le hx0.le)]
    simpa [mul_comm] using mul_lt_mul_of_pos_left hx1 hm_pos
  have hval : (binIndex m x).1 = i.1 := congrArg Fin.val hbin
  rw [binIndex_def, min_eq_left (by omega)] at hval
  have hbound : (i.1 : ℝ) ≤ (m : ℝ) * x ∧ (m : ℝ) * x < (i.1 : ℝ) + 1 := by
    rw [← hval]
    exact ⟨Nat.floor_le (mul_nonneg hm_pos.le hx0.le), Nat.lt_floor_add_one _⟩
  exact ⟨(div_le_iff₀ hm_pos).mpr (by linarith), (lt_div_iff₀ hm_pos).mpr (by linarith)⟩

/-- Discrete histogram PMF `p^Δ` obtained by pushing forward `μ : Measure ℝ` through
`binIndex m`. -/
def binnedPMF (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m] :
    PMF (Fin m) :=
  (μ.map (binIndex m)).toPMF

/-- Definitional unfolding of `binnedPMF`. -/
lemma binnedPMF_def (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m] :
    binnedPMF μ m = (μ.map (binIndex m)).toPMF := by rfl

/-- Real mass of bin `i` under `binnedPMF μ m`. -/
@[simp]
theorem binnedPMF_toReal_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m]
    (i : Fin m) :
    (binnedPMF μ m i).toReal = μ.real (binIndex m ⁻¹' {i}) := by
  rw [binnedPMF_def, Measure.toPMF_apply, Measure.real_def,
    Measure.map_apply (measurable_binIndex m) (measurableSet_singleton i)]

/-- Under `continuousUniformMeasure`, `binnedPMF continuousUniformMeasure m` is the uniform PMF. -/
theorem binnedPMF_continuousUniform (m : ℕ) [NeZero m] :
    binnedPMF continuousUniformMeasure m = PMF.uniformFintype (Fin m) := by
  ext i
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (binnedPMF continuousUniformMeasure m) i),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (PMF.uniformFintype (Fin m)) i)]
  congr 1
  rw [binnedPMF_toReal_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fin]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hunif : continuousUniformMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [continuousUniformMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    simp
  rw [hunif, Measure.real_def,
    Measure.restrict_apply (measurable_binIndex m (measurableSet_singleton i)),
    binIndex_preimage_inter_Ioo]
  have hsub : Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ⊆ Set.Ioo (0 : ℝ) 1 ∪ {0, 1} := by
    intro x hx
    have h0 : 0 ≤ x := le_trans (by positivity) hx.1
    have h1 : x ≤ 1 := by
      have hi : ((i : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast i.2
      exact hx.2.le.trans ((div_le_one hm_pos).mpr hi)
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h0', h1'⟩
  have hae : (Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) := by
    have hdiff : Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) \
        (Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∩ Set.Ioo (0 : ℝ) 1) ⊆
        ({0, 1} : Set ℝ) := by
      intro x ⟨hx1, hx2⟩
      rcases hsub hx1 with h | h
      · exact False.elim (hx2 ⟨hx1, h⟩)
      · exact h
    refine ae_eq_set.mpr ?_
    constructor
    · exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ False.elim (hx2 hx1.1)) measure_empty
    · exact measure_mono_null hdiff (measure_mono_null (fun x hx ↦ hx)
        (Set.Finite.measure_zero (by simp) volume))
  rw [measure_congr hae, Real.volume_Ico, ENNReal.toReal_ofReal (by
    rw [sub_nonneg]; gcongr; linarith)]
  have : (((i : ℕ) + 1 : ℝ) / m - (i : ℝ) / m) = (m : ℝ)⁻¹ := by
    field_simp; ring
  exact this

/-- Bin mass `(binnedPMF (densityMeasureOnUnit f) m i).toReal` equals the integral of `f` over
bin `[i/m, (i+1)/m]`. -/
theorem binnedPMF_densityMeasureOnUnit_apply {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : IsUnitIntervalLipDensity L f) [IsProbabilityMeasure (densityMeasureOnUnit f)]
    (m : ℕ) [NeZero m] (i : Fin m) :
    (binnedPMF (densityMeasureOnUnit f) m i).toReal =
      ∫ x in Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m), f x := by
  rw [binnedPMF_toReal_apply]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hi_le : ((i : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast i.2
  have hsub : Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hm_pos).mpr hi_le)⟩
  have hae : (binIndex m ⁻¹' {i} ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) := by
    have h01 : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 := Ioo_ae_eq_Icc
    have hbin : (binIndex m ⁻¹' {i} ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        (binIndex m ⁻¹' {i} ∩ Set.Ioo (0 : ℝ) 1) := by
      filter_upwards [h01.symm] with x hx
      exact and_congr_right fun _ ↦ hx
    have hico :
        (Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) := by
      have hdiff : Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) \
          (Set.Ico ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m) ∩ Set.Ioo (0 : ℝ) 1) ⊆
          ({0, 1} : Set ℝ) := by
        intro x ⟨hx1, hx2⟩
        have hx01 := hsub (Ico_subset_Icc_self hx1)
        rcases eq_or_lt_of_le hx01.1 with rfl | h0'
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hx01.2 with rfl | h1'
          · exact Or.inr rfl
          · exact False.elim (hx2 ⟨hx1, h0', h1'⟩)
      refine ae_eq_set.mpr
        ⟨measure_mono_null (fun _ ⟨h1, h2⟩ ↦ False.elim (h2 h1.1)) measure_empty, ?_⟩
      exact measure_mono_null hdiff (Set.Finite.measure_zero (by simp) volume)
    exact hbin.trans (by rw [binIndex_preimage_inter_Ioo]; exact hico.trans Ico_ae_eq_Icc)
  rw [Measure.real_def, densityMeasureOnUnit_def,
    withDensity_apply _ (measurable_binIndex m (measurableSet_singleton i)),
    Measure.restrict_restrict (measurable_binIndex m (measurableSet_singleton i)),
    setLIntegral_congr hae]
  have hcont : ContinuousOn f (Set.Icc 0 1) := hf.1.continuousOn
  have hint : IntegrableOn f (Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m)) :=
    hcont.integrableOn_Icc.mono_set hsub
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc ((i : ℝ) / m) (((i : ℕ) + 1 : ℝ) / m))] f :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ hf.2.1 x (hsub hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ENNReal.toReal_ofReal]
  exact integral_nonneg_of_ae hnonneg

/-! ### Continuous Sample Streams & Adaptive Binning Coincidence (ABC) Test -/

/-- Infinite i.i.d. continuous sample stream measure `μ^ℕ` on `ℕ → ℝ`. -/
def continuousStreamMeasure (μ : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ μ

/-- Definitional unfolding of `continuousStreamMeasure`. -/
lemma continuousStreamMeasure_def (μ : Measure ℝ) :
    continuousStreamMeasure μ = Measure.infinitePi fun _ : ℕ ↦ μ := by rfl

instance instIsProbabilityMeasureContinuousStream (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (continuousStreamMeasure μ) := by
  rw [continuousStreamMeasure_def]
  infer_instance

/-- Law of the binned prefix `(fun i : Fin n ↦ binIndex m (ω i.1))` under
`continuousStreamMeasure μ` equals `discreteSampleMeasure (binnedPMF μ m) n`. -/
theorem continuousStreamMeasure_map_binPrefix (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℕ) [NeZero m] (n : ℕ) :
    (continuousStreamMeasure μ).map (fun ω (i : Fin n) ↦ binIndex m (ω i.1)) =
      discreteSampleMeasure (binnedPMF μ m) n := by
  have hcomp : (fun ω (i : Fin n) ↦ binIndex m (ω i.1)) =
      (fun S (i : Fin n) ↦ binIndex m (S i)) ∘ (fun ω ↦ samplePrefix ω n) := by
    ext ω i
    simp [samplePrefix_apply]
  have hmeas_map : Measurable (fun (S : Fin n → ℝ) (i : Fin n) ↦ binIndex m (S i)) :=
    Measurable.of_eval fun i ↦ (measurable_binIndex m).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map hmeas_map (measurable_samplePrefix n),
    continuousStreamMeasure_def, infinitePi_map_samplePrefix]
  rw [discreteSampleMeasure_def]
  have hpi : (Measure.pi fun _ : Fin n ↦ μ).map (fun S i ↦ binIndex m (S i)) =
      Measure.pi fun _ : Fin n ↦ μ.map (binIndex m) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hmeas_map (MeasurableSet.univ_pi hs)]
    have hpre : (fun S : Fin n → ℝ ↦ fun i ↦ binIndex m (S i)) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i ↦ binIndex m ⁻¹' s i) := by
      ext S; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (Measure.map_apply (measurable_binIndex m) (hs i)).symm
  rw [hpi]
  congr 1
  ext i
  rw [binnedPMF_def, Measure.toPMF_toMeasure]

/-- Maximum number of epochs `κ = ⌊576 ε⁻²⌋` in ABC. -/
def abcMaxEpoch (ε : ℝ) : ℕ :=
  Nat.floor (576 / ε ^ 2)

/-- Definitional unfolding of `abcMaxEpoch`. -/
lemma abcMaxEpoch_def (ε : ℝ) : abcMaxEpoch ε = Nat.floor (576 / ε ^ 2) := by rfl

/-- Number of bins `m_k = ⌈c₀ k⁴ log(k + 2/δ)⌉` at ABC epoch `k`. -/
def abcNumBins (c₀ δ : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ))

/-- Definitional unfolding of `abcNumBins`. -/
lemma abcNumBins_def (c₀ δ : ℝ) (k : ℕ) :
    abcNumBins c₀ δ k = Nat.ceil (c₀ * (k : ℝ) ^ 4 * Real.log ((k : ℝ) + 2 / δ)) := by rfl

/-- Positivity of `abcNumBins c₀ δ k` for `c₀ > 0`, `1 ≤ k`, `0 < δ < 1`. -/
lemma abcNumBins_pos {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) {k : ℕ}
    (hk : 1 ≤ k) : 0 < abcNumBins c₀ δ k := by
  rw [abcNumBins_def, Nat.ceil_pos]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log ((k : ℝ) + 2 / δ) := by
    refine Real.log_pos ?_
    have : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    linarith
  positivity

/-- Cumulative sample count `n_k = ⌈√c₀ k³ log(k + 2/δ)⌉` at ABC epoch `k`. -/
def abcEpochSamples (c₀ δ : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ))

/-- Definitional unfolding of `abcEpochSamples`. -/
lemma abcEpochSamples_def (c₀ δ : ℝ) (k : ℕ) :
    abcEpochSamples c₀ δ k =
      Nat.ceil (Real.sqrt c₀ * (k : ℝ) ^ 3 * Real.log ((k : ℝ) + 2 / δ)) := by rfl

/-- Rejection threshold `τ_k = 9 n_k √(log(k + 2/δ) / m_k)` at ABC epoch `k`. -/
def abcThreshold (c₀ δ : ℝ) (k : ℕ) : ℝ :=
  9 * (abcEpochSamples c₀ δ k : ℝ) *
    Real.sqrt (Real.log ((k : ℝ) + 2 / δ) / (abcNumBins c₀ δ k : ℝ))

/-- Definitional unfolding of `abcThreshold`. -/
lemma abcThreshold_def (c₀ δ : ℝ) (k : ℕ) :
    abcThreshold c₀ δ k = 9 * (abcEpochSamples c₀ δ k : ℝ) *
      Real.sqrt (Real.log ((k : ℝ) + 2 / δ) / (abcNumBins c₀ δ k : ℝ)) := by rfl

/-- Epoch-`k` rejection condition `c_u(n_k; m_k) - K₁(S; m_k) > τ_k` in ABC. -/
def abcRejectsAt (c₀ δ : ℝ) (k : ℕ) (ω : ℕ → ℝ) : Prop :=
  if hm : 0 < abcNumBins c₀ δ k then
    let _ : NeZero (abcNumBins c₀ δ k) := ⟨hm.ne'⟩
    abcThreshold c₀ δ k <
      expectedUniformCoincidence (abcNumBins c₀ δ k) (abcEpochSamples c₀ δ k) -
        (coincidenceCount (fun i : Fin (abcEpochSamples c₀ δ k) ↦
          binIndex (abcNumBins c₀ δ k) (ω i.1)) : ℝ)
  else False

/-- Characterization of `abcRejectsAt` when `0 < abcNumBins c₀ δ k`. -/
lemma abcRejectsAt_iff_of_pos {c₀ δ : ℝ} {k : ℕ} (hm : 0 < abcNumBins c₀ δ k)
    (ω : ℕ → ℝ) :
    abcRejectsAt c₀ δ k ω ↔
      let _ : NeZero (abcNumBins c₀ δ k) := ⟨hm.ne'⟩
      abcThreshold c₀ δ k <
        expectedUniformCoincidence (abcNumBins c₀ δ k) (abcEpochSamples c₀ δ k) -
          (coincidenceCount (fun i : Fin (abcEpochSamples c₀ δ k) ↦
            binIndex (abcNumBins c₀ δ k) (ω i.1)) : ℝ) := by
  simp [abcRejectsAt, hm]

/-- ABC stopping epoch: first epoch `k ∈ {1, ..., κ}` where `abcRejectsAt` holds, or `κ + 1`. -/
def abcStopEpoch (c₀ ε δ : ℝ) (ω : ℕ → ℝ) : ℕ :=
  firstRejectEpoch (abcMaxEpoch ε) (fun k x ↦ abcRejectsAt c₀ δ k x) ω

/-- Definitional unfolding of `abcStopEpoch`. -/
lemma abcStopEpoch_def (c₀ ε δ : ℝ) (ω : ℕ → ℝ) :
    abcStopEpoch c₀ ε δ ω =
      firstRejectEpoch (abcMaxEpoch ε) (fun k x ↦ abcRejectsAt c₀ δ k x) ω := by rfl

/-- ABC output decision (`true` for `H₁`, `false` for `H₀`). -/
def abcDecision (c₀ ε δ : ℝ) (ω : ℕ → ℝ) : Bool :=
  decide (abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε)

/-- Definitional unfolding of `abcDecision`. -/
lemma abcDecision_def (c₀ ε δ : ℝ) (ω : ℕ → ℝ) :
    abcDecision c₀ ε δ ω = decide (abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε) := by rfl

/-- Random sample complexity `Γ` of ABC on continuous stream `ω`. -/
def abcSampleCount (c₀ ε δ : ℝ) (ω : ℕ → ℝ) : ℕ :=
  if abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε then
    abcEpochSamples c₀ δ (abcStopEpoch c₀ ε δ ω)
  else abcEpochSamples c₀ δ (abcMaxEpoch ε)

/-- Definitional unfolding of `abcSampleCount`. -/
lemma abcSampleCount_def (c₀ ε δ : ℝ) (ω : ℕ → ℝ) :
    abcSampleCount c₀ ε δ ω =
      if abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε then
        abcEpochSamples c₀ δ (abcStopEpoch c₀ ε δ ω)
      else abcEpochSamples c₀ δ (abcMaxEpoch ε) := by rfl

/-- `abcDecision = true` iff `abcStopEpoch ≤ abcMaxEpoch`. -/
lemma abcDecision_eq_true_iff_stopEpoch_le {c₀ ε δ : ℝ} {ω : ℕ → ℝ} :
    abcDecision c₀ ε δ ω = true ↔ abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε := by
  simp [abcDecision_def]

/-- `abcDecision = true` iff some epoch `k ∈ {1, ..., κ}` triggers rejection. -/
@[simp]
lemma abcDecision_eq_true_iff {c₀ ε δ : ℝ} {ω : ℕ → ℝ} :
    abcDecision c₀ ε δ ω = true ↔
      ∃ k ∈ Finset.Icc 1 (abcMaxEpoch ε), abcRejectsAt c₀ δ k ω := by
  rw [abcDecision_eq_true_iff_stopEpoch_le, abcStopEpoch_def, firstRejectEpoch_le_iff]

/-- If `abcStopEpoch = k ≤ abcMaxEpoch`, then `abcRejectsAt c₀ δ k ω` holds. -/
lemma abcRejectsAt_of_stopEpoch_eq {c₀ ε δ : ℝ} {ω : ℕ → ℝ} {k : ℕ}
    (hk_le : k ≤ abcMaxEpoch ε) (hstop : abcStopEpoch c₀ ε δ ω = k) :
    abcRejectsAt c₀ δ k ω :=
  firstRejectEpoch_holds_of_eq hk_le hstop

/-- If `abcRejectsAt c₀ δ k ω` holds for `1 ≤ k ≤ abcMaxEpoch ε`, then `abcStopEpoch ≤ k`. -/
lemma abcStopEpoch_le_of_rejectsAt {c₀ ε δ : ℝ} {ω : ℕ → ℝ} {k : ℕ}
    (hk1 : 1 ≤ k) (hkκ : k ≤ abcMaxEpoch ε) (hrej : abcRejectsAt c₀ δ k ω) :
    abcStopEpoch c₀ ε δ ω ≤ k :=
  firstRejectEpoch_le_of_holds hk1 hkκ hrej

/-- Measurability of `abcRejectsAt c₀ δ k`. -/
lemma measurable_abcRejectsAt (c₀ δ : ℝ) (k : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | abcRejectsAt c₀ δ k ω} := by
  by_cases hm : 0 < abcNumBins c₀ δ k
  · have : NeZero (abcNumBins c₀ δ k) := ⟨hm.ne'⟩
    have hsub : {ω : ℕ → ℝ | abcRejectsAt c₀ δ k ω} =
        {ω : ℕ → ℝ | abcThreshold c₀ δ k <
          expectedUniformCoincidence (abcNumBins c₀ δ k) (abcEpochSamples c₀ δ k) -
            (coincidenceCount (fun i : Fin (abcEpochSamples c₀ δ k) ↦
              binIndex (abcNumBins c₀ δ k) (ω i.1)) : ℝ)} := by
      ext ω
      simp [abcRejectsAt_iff_of_pos hm]
    rw [hsub]
    have hmeas : Measurable (fun ω : ℕ → ℝ ↦
        expectedUniformCoincidence (abcNumBins c₀ δ k) (abcEpochSamples c₀ δ k) -
          (coincidenceCount (fun i : Fin (abcEpochSamples c₀ δ k) ↦
            binIndex (abcNumBins c₀ δ k) (ω i.1)) : ℝ)) := by
      refine measurable_const.sub ?_
      have hmap : Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin (abcEpochSamples c₀ δ k) ↦
          binIndex (abcNumBins c₀ δ k) (ω i.1)) :=
        Measurable.of_eval fun i ↦
          (measurable_binIndex (abcNumBins c₀ δ k)).comp (measurable_pi_apply i.1)
      have hdisc : Measurable (fun S : Fin (abcEpochSamples c₀ δ k) → Fin (abcNumBins c₀ δ k) ↦
          (coincidenceCount S : ℝ)) := measurable_of_finite _
      exact hdisc.comp hmap
    exact measurableSet_lt measurable_const hmeas
  · simp [abcRejectsAt, hm]

/-- Measurability of `abcStopEpoch c₀ ε δ`. -/
lemma measurable_abcStopEpoch (c₀ ε δ : ℝ) :
    Measurable (abcStopEpoch c₀ ε δ) :=
  measurable_firstRejectEpoch (abcMaxEpoch ε) (fun k x ↦ abcRejectsAt c₀ δ k x)
    fun k _ ↦ measurable_abcRejectsAt c₀ δ k

/-- Measurability of `abcSampleCount c₀ ε δ`. -/
lemma measurable_abcSampleCount (c₀ ε δ : ℝ) :
    Measurable (abcSampleCount c₀ ε δ) := by
  have heq : abcSampleCount c₀ ε δ = fun ω ↦
      if abcStopEpoch c₀ ε δ ω ≤ abcMaxEpoch ε then
        abcEpochSamples c₀ δ (abcStopEpoch c₀ ε δ ω)
      else abcEpochSamples c₀ δ (abcMaxEpoch ε) := funext fun ω ↦ abcSampleCount_def c₀ ε δ ω
  rw [heq]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (measurable_abcStopEpoch c₀ ε δ) measurable_const
  · have htop : Measurable (abcEpochSamples c₀ δ) := measurable_from_top
    exact htop.comp (measurable_abcStopEpoch c₀ ε δ)

end Papers.arxiv_2110_06325
