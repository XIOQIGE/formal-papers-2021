module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Dual Measure Space Identifications and $1$-Complementedness of $L_1([0,1])$

This module formalizes the dual measure space identifications and $1$-complementedness results
used in Steps 1, 2, and 4 of Theorem B in Chen, Kania, and Ruan (`arXiv:2108.03057`, Section 2 and
Section 3):

1. **$L_1([0,1])$ is $1$-complemented in $C([0,1])^*$** (`Step 2`):
   - `Papers.arxiv_2108_03057.lebesgueUnitInterval`: Lebesgue measure on `unitInterval`.
   - `Papers.arxiv_2108_03057.l1ToCUnitIntervalDual`: canonical isometric embedding
     $J : L_1([0,1]) \to C([0,1])^*$ given by $(Jf)(g) = \int_0^1 f(t)g(t)\,dt$.
   - `Papers.arxiv_2108_03057.cUnitIntervalDualToL1`: contractive projection
     $P : C([0,1])^* \to L_1([0,1])$ sending $\varphi \in C([0,1])^*$ to the difference of the
     Radon–Nikodym derivatives $\frac{d\mu_\varphi^+}{d\lambda} - \frac{d\mu_\varphi^-}{d\lambda}$
     of its Riesz–Markov–Kakutani Jordan decomposition $(\mu_\varphi^+, \mu_\varphi^-)$ with
     respect to Lebesgue measure $\lambda$.
   - `Papers.arxiv_2108_03057.cUnitIntervalDualToL1_comp_l1ToCUnitIntervalDual` and
     `Papers.arxiv_2108_03057.beta_L1_le_beta_CUnitInterval_dual`: $P \circ J = I_{L_1([0,1])}$
     and $\beta_{L_1([0,1])}(X^*) \le \beta_{C([0,1])^*}(X^*)$.

2. **Mutual $1$-complementedness of $C([0,1])^*$ and $C(\Delta)^*$** (`Preliminaries` & `Step 1`):
   - `Papers.arxiv_2108_03057.beta_CUnitInterval_dual_le_beta_CCantor_dual`: via the surjective
     Cantor–Lebesgue map $\pi : \Delta \to [0,1]$ and a Borel measurable binary-expansion section
     $\sigma : [0,1] \to \Delta$, $C([0,1])^*$ embeds $1$-complementedly into $C(\Delta)^*$.
   - `Papers.arxiv_2108_03057.beta_CCantor_dual_le_beta_CUnitInterval_dual`: via the closed
     subtype embedding $\iota : \Delta \hookrightarrow [0,1]$ and measure restriction, $C(\Delta)^*$
     embeds $1$-complementedly into $C([0,1])^*$.
   - `Papers.arxiv_2108_03057.beta_CUnitInterval_dual_eq_beta_CCantor_dual`:
     $\beta_{C([0,1])^*}(X^*) = \beta_{C(\Delta)^*}(X^*)$.

3. **Step 4 inequality**:
   - `Papers.arxiv_2108_03057.beta_L1_le_theta_CCantor`:
     $\beta_{L_1([0,1])}(X^*) \le \theta_{C(\Delta)}(X)$.

## Source correspondence

- `main.tex` (Preliminaries, line 227; Section 3, Steps 1, 2, 4,
  lines 336–341 and 418–420).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetComplemented : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-! ### Riesz–Markov–Kakutani Jordan decomposition on compact Hausdorff spaces -/

section RieszJordan

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

private def toCc (g : C(K, ℝ)) : C_c(K, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv g

omit [T2Space K] in
private lemma continuousMap_integrable (g : C(K, ℝ)) (μ : Measure K)
    [IsFiniteMeasureOnCompacts μ] : Integrable g μ :=
  (toCc g).integrable

private def dualToCcLinear (φ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := φ f.toContinuousMap
  map_add' f g := by rw [CompactlySupportedContinuousMap.toContinuousMap_add, map_add]
  map_smul' c f := by
    rw [CompactlySupportedContinuousMap.toContinuousMap_smul, map_smul, RingHom.id_apply]

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma dualToCcLinear_bddAbove (φ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ)) :
    BddAbove ((dualToCcLinear φ) '' Icc 0 f) := by
  refine ⟨‖φ‖ * ‖f.toContinuousMap‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hgnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ := by
    rw [g.toContinuousMap.norm_le (norm_nonneg _)]
    intro x
    have h0 : 0 ≤ g x := hg0 x
    have h1 : g x ≤ f x := hgf x
    rw [CompactlySupportedContinuousMap.coe_toContinuousMap, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1.trans (f.toContinuousMap.apply_le_norm x)
  calc φ g.toContinuousMap ≤ |φ g.toContinuousMap| := le_abs_self _
    _ = ‖φ g.toContinuousMap‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * ‖f.toContinuousMap‖ :=
        mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private noncomputable def rieszPosPart (φ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  TauCeti.RealRMK.posPart (dualToCcLinear φ) (dualToCcLinear_bddAbove φ)

private noncomputable def rieszNegPart (φ : StrongDual ℝ C(K, ℝ)) : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
  TauCeti.RealRMK.negPart (dualToCcLinear φ) (dualToCcLinear_bddAbove φ)

private noncomputable def rieszPosMeasure (φ : StrongDual ℝ C(K, ℝ)) : Measure K :=
  _root_.RealRMK.rieszMeasure (rieszPosPart φ)

private noncomputable def rieszNegMeasure (φ : StrongDual ℝ C(K, ℝ)) : Measure K :=
  _root_.RealRMK.rieszMeasure (rieszNegPart φ)

private instance isFiniteMeasure_rieszPosMeasure (φ : StrongDual ℝ C(K, ℝ)) :
    IsFiniteMeasure (rieszPosMeasure φ) := by
  unfold rieszPosMeasure
  infer_instance

private instance isFiniteMeasure_rieszNegMeasure (φ : StrongDual ℝ C(K, ℝ)) :
    IsFiniteMeasure (rieszNegMeasure φ) := by
  unfold rieszNegMeasure
  infer_instance

private lemma integral_rieszPos_sub_rieszNeg (φ : StrongDual ℝ C(K, ℝ)) (g : C(K, ℝ)) :
    ∫ x, g x ∂(rieszPosMeasure φ) - ∫ x, g x ∂(rieszNegMeasure φ) = φ g :=
  TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    (dualToCcLinear_bddAbove φ) (toCc g)

private lemma integral_rieszPos_sub_rieszNeg_cc (φ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ)) :
    ∫ x, f x ∂(rieszPosMeasure φ) - ∫ x, f x ∂(rieszNegMeasure φ) = φ f.toContinuousMap :=
  TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    (dualToCcLinear_bddAbove φ) f

private lemma rieszPos_univ_add_rieszNeg_univ_le (φ : StrongDual ℝ C(K, ℝ)) :
    (rieszPosMeasure φ univ).toReal + (rieszNegMeasure φ univ).toReal ≤ ‖φ‖ := by
  let oneCc : C_c(K, ℝ) := toCc 1
  have hone_pos : (rieszPosMeasure φ univ).toReal = rieszPosPart φ oneCc := by
    have h1 := _root_.RealRMK.integral_rieszMeasure (Λ := rieszPosPart φ) oneCc
    simpa [rieszPosMeasure, oneCc, toCc, measureReal_def] using h1
  have hone_neg : (rieszNegMeasure φ univ).toReal = rieszNegPart φ oneCc := by
    have h1 := _root_.RealRMK.integral_rieszMeasure (Λ := rieszNegPart φ) oneCc
    simpa [rieszNegMeasure, oneCc, toCc, measureReal_def] using h1
  rw [hone_pos, hone_neg, ← le_sub_iff_add_le]
  refine TauCeti.RealRMK.posPart_apply_le (dualToCcLinear_bddAbove φ)
    (fun _ ↦ zero_le_one) fun g₁ hg₁0 hg₁1 ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine TauCeti.RealRMK.negPart_apply_le (dualToCcLinear_bddAbove φ)
    (fun _ ↦ zero_le_one) fun g₂ hg₂0 hg₂1 ↦ ?_
  have hdiff_norm : ‖g₁.toContinuousMap - g₂.toContinuousMap‖ ≤ 1 := by
    rw [(g₁.toContinuousMap - g₂.toContinuousMap).norm_le zero_le_one]
    intro x
    have ha0 : 0 ≤ g₁ x := hg₁0 x
    have ha1 : g₁ x ≤ 1 := hg₁1 x
    have hb0 : 0 ≤ g₂ x := hg₂0 x
    have hb1 : g₂ x ≤ 1 := hg₂1 x
    rw [ContinuousMap.sub_apply, CompactlySupportedContinuousMap.coe_toContinuousMap,
      CompactlySupportedContinuousMap.coe_toContinuousMap, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc -dualToCcLinear φ g₂
      = φ (g₁.toContinuousMap - g₂.toContinuousMap) - dualToCcLinear φ g₁ := by
          simp only [dualToCcLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sub]
          ring
    _ ≤ |φ (g₁.toContinuousMap - g₂.toContinuousMap)| - dualToCcLinear φ g₁ :=
        sub_le_sub_right (le_abs_self _) _
    _ = ‖φ (g₁.toContinuousMap - g₂.toContinuousMap)‖ - dualToCcLinear φ g₁ := by
        rw [Real.norm_eq_abs]
    _ ≤ ‖φ‖ * ‖g₁.toContinuousMap - g₂.toContinuousMap‖ - dualToCcLinear φ g₁ :=
        sub_le_sub_right (φ.le_opNorm _) _
    _ ≤ ‖φ‖ * 1 - dualToCcLinear φ g₁ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg φ)) _
    _ = ‖φ‖ - dualToCcLinear φ g₁ := by ring

private noncomputable def measureDiffToDual (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : StrongDual ℝ C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂μ - ∫ x, g x ∂ν
      map_add' := fun g₁ g₂ ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply]
        rw [integral_add (continuousMap_integrable g₁ μ) (continuousMap_integrable g₂ μ),
          integral_add (continuousMap_integrable g₁ ν) (continuousMap_integrable g₂ ν)]
        ring
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul, integral_const_mul]
        ring }
    ((μ univ).toReal + (ν univ).toReal)
    fun g ↦ by
      have hgμ := continuousMap_integrable g μ
      have hgν := continuousMap_integrable g ν
      have h1 : ‖∫ x, g x ∂μ‖ ≤ ‖g‖ * (μ univ).toReal := by
        calc ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖g‖ ∂μ := integral_mono hgμ.norm (integrable_const _) fun x ↦
              g.norm_coe_le_norm x
          _ = (μ univ).toReal * ‖g‖ := by simp [Measure.real]
          _ = ‖g‖ * (μ univ).toReal := mul_comm _ _
      have h2 : ‖∫ x, g x ∂ν‖ ≤ ‖g‖ * (ν univ).toReal := by
        calc ‖∫ x, g x ∂ν‖ ≤ ∫ x, ‖g x‖ ∂ν := norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖g‖ ∂ν := integral_mono hgν.norm (integrable_const _) fun x ↦
              g.norm_coe_le_norm x
          _ = (ν univ).toReal * ‖g‖ := by simp [Measure.real]
          _ = ‖g‖ * (ν univ).toReal := mul_comm _ _
      calc ‖∫ x, g x ∂μ - ∫ x, g x ∂ν‖
          ≤ ‖∫ x, g x ∂μ‖ + ‖∫ x, g x ∂ν‖ := norm_sub_le _ _
        _ ≤ ‖g‖ * (μ univ).toReal + ‖g‖ * (ν univ).toReal := add_le_add h1 h2
        _ = ((μ univ).toReal + (ν univ).toReal) * ‖g‖ := by ring

omit [T2Space K] in
private lemma measureDiffToDual_apply (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : C(K, ℝ)) :
    measureDiffToDual μ ν g = ∫ x, g x ∂μ - ∫ x, g x ∂ν :=
  rfl

omit [T2Space K] in
private lemma norm_measureDiffToDual_le (μ ν : Measure K)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ‖measureDiffToDual μ ν‖ ≤ (μ univ).toReal + (ν univ).toReal :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma rieszMeasure_add_eq (φ₁ φ₂ : StrongDual ℝ C(K, ℝ))
    [TopologicalSpace.PseudoMetrizableSpace K] :
    rieszPosMeasure (φ₁ + φ₂) + rieszNegMeasure φ₁ + rieszNegMeasure φ₂ =
      rieszNegMeasure (φ₁ + φ₂) + rieszPosMeasure φ₁ + rieszPosMeasure φ₂ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have h12 := integral_rieszPos_sub_rieszNeg_cc (φ₁ + φ₂) f
  have h1 := integral_rieszPos_sub_rieszNeg_cc φ₁ f
  have h2 := integral_rieszPos_sub_rieszNeg_cc φ₂ f
  have hsum : (φ₁ + φ₂) f.toContinuousMap = φ₁ f.toContinuousMap + φ₂ f.toContinuousMap := rfl
  rw [hsum] at h12
  have hint_l : ∫ x, f x ∂(rieszPosMeasure (φ₁ + φ₂) + rieszNegMeasure φ₁ + rieszNegMeasure φ₂) =
      ∫ x, f x ∂(rieszPosMeasure (φ₁ + φ₂)) + ∫ x, f x ∂(rieszNegMeasure φ₁) +
        ∫ x, f x ∂(rieszNegMeasure φ₂) := by
    rw [integral_add_measure, integral_add_measure] <;> exact f.integrable
  have hint_r : ∫ x, f x ∂(rieszNegMeasure (φ₁ + φ₂) + rieszPosMeasure φ₁ + rieszPosMeasure φ₂) =
      ∫ x, f x ∂(rieszNegMeasure (φ₁ + φ₂)) + ∫ x, f x ∂(rieszPosMeasure φ₁) +
        ∫ x, f x ∂(rieszPosMeasure φ₂) := by
    rw [integral_add_measure, integral_add_measure] <;> exact f.integrable
  rw [hint_l, hint_r]
  linarith

private lemma rieszMeasure_smul_nnreal_eq (c : ℝ≥0) (φ : StrongDual ℝ C(K, ℝ))
    [TopologicalSpace.PseudoMetrizableSpace K] :
    rieszPosMeasure ((c : ℝ) • φ) + c • rieszNegMeasure φ =
      rieszNegMeasure ((c : ℝ) • φ) + c • rieszPosMeasure φ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hcφ := integral_rieszPos_sub_rieszNeg_cc ((c : ℝ) • φ) f
  have hφ := congrArg ((c : ℝ) * ·) (integral_rieszPos_sub_rieszNeg_cc φ f)
  have hsmul : ((c : ℝ) • φ) f.toContinuousMap = (c : ℝ) * φ f.toContinuousMap := rfl
  rw [hsmul] at hcφ
  have hint_l : ∫ x, f x ∂(rieszPosMeasure ((c : ℝ) • φ) + c • rieszNegMeasure φ) =
      ∫ x, f x ∂(rieszPosMeasure ((c : ℝ) • φ)) + (c : ℝ) * ∫ x, f x ∂(rieszNegMeasure φ) := by
    rw [integral_add_measure f.integrable f.integrable, integral_smul_nnreal_measure]
    rfl
  have hint_r : ∫ x, f x ∂(rieszNegMeasure ((c : ℝ) • φ) + c • rieszPosMeasure φ) =
      ∫ x, f x ∂(rieszNegMeasure ((c : ℝ) • φ)) + (c : ℝ) * ∫ x, f x ∂(rieszPosMeasure φ) := by
    rw [integral_add_measure f.integrable f.integrable, integral_smul_nnreal_measure]
    rfl
  rw [hint_l, hint_r]
  linarith

private lemma rieszMeasure_neg_eq (φ : StrongDual ℝ C(K, ℝ))
    [TopologicalSpace.PseudoMetrizableSpace K] :
    rieszPosMeasure (-φ) + rieszPosMeasure φ = rieszNegMeasure (-φ) + rieszNegMeasure φ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hnφ := integral_rieszPos_sub_rieszNeg_cc (-φ) f
  have hφ := integral_rieszPos_sub_rieszNeg_cc φ f
  have hneg : (-φ) f.toContinuousMap = -(φ f.toContinuousMap) := rfl
  rw [hneg] at hnφ
  rw [integral_add_measure f.integrable f.integrable,
    integral_add_measure f.integrable f.integrable]
  linarith

end RieszJordan

/-! ### Step 2: $L_1([0,1])$ is $1$-complemented in $C([0,1])^*$ -/

section L1Complemented

/-- Lebesgue measure pulled back to `unitInterval`. -/
noncomputable def lebesgueUnitInterval : Measure unitInterval :=
  volume.comap (Subtype.val : unitInterval → ℝ)

private lemma measurableEmbedding_unitInterval_val :
    MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private lemma map_lebesgueUnitInterval_val :
    lebesgueUnitInterval.map (Subtype.val : unitInterval → ℝ) = volume.restrict unitInterval := by
  rw [lebesgueUnitInterval, measurableEmbedding_unitInterval_val.map_comap, Subtype.range_val]

private instance isFiniteMeasure_lebesgueUnitInterval :
    IsFiniteMeasure lebesgueUnitInterval where
  measure_univ_lt_top := by
    rw [lebesgueUnitInterval,
      measurableEmbedding_unitInterval_val.comap_apply, image_univ, Subtype.range_val]
    exact measure_Icc_lt_top

private lemma ae_comp_val_of_ae_restrict {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict unitInterval), p x) :
    ∀ᵐ t : unitInterval ∂lebesgueUnitInterval, p t :=
  ae_of_ae_map measurableEmbedding_unitInterval_val.measurable.aemeasurable
    (map_lebesgueUnitInterval_val.symm ▸ hp)

private lemma integrable_comp_val_of_l1 (f : L1UnitInterval) :
    Integrable (fun t : unitInterval ↦ f t) lebesgueUnitInterval := by
  have hf : Integrable (fun x : ℝ ↦ f x) (lebesgueUnitInterval.map Subtype.val) := by
    rw [map_lebesgueUnitInterval_val]
    exact L1.integrable_coeFn f
  exact measurableEmbedding_unitInterval_val.integrable_map_iff.mp hf

private lemma integrable_mul_continuous {h : unitInterval → ℝ}
    (hh : Integrable h lebesgueUnitInterval) (g : C(unitInterval, ℝ)) :
    Integrable (fun t : unitInterval ↦ h t * g t) lebesgueUnitInterval := by
  refine (hh.norm.mul_const ‖g‖).mono'
    (hh.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (abs_nonneg _)

private lemma norm_l1UnitInterval_eq_integral (f : L1UnitInterval) :
    ‖f‖ = ∫ t : unitInterval, ‖f t‖ ∂lebesgueUnitInterval := by
  rw [L1.norm_eq_integral_norm]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x‖)
      (lebesgueUnitInterval.map Subtype.val) := by
    rw [map_lebesgueUnitInterval_val]
    exact (L1.integrable_coeFn f).norm.aestronglyMeasurable
  have h1 := integral_map measurableEmbedding_unitInterval_val.measurable.aemeasurable hmeas
  rwa [map_lebesgueUnitInterval_val] at h1

private noncomputable def extendUnitIntervalToReal (h : unitInterval → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val h 0

private lemma extendUnitIntervalToReal_apply (h : unitInterval → ℝ) (t : unitInterval) :
    extendUnitIntervalToReal h t = h t :=
  Subtype.val_injective.extend_apply h 0 t

private lemma extendUnitIntervalToReal_eq_zero {h : unitInterval → ℝ} {x : ℝ}
    (hx : x ∉ unitInterval) :
    extendUnitIntervalToReal h x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hx (ha ▸ a.2)

private lemma integrable_extendUnitIntervalToReal {h : unitInterval → ℝ}
    (hh : Integrable h lebesgueUnitInterval) :
    Integrable (extendUnitIntervalToReal h) (volume.restrict unitInterval) := by
  rw [← map_lebesgueUnitInterval_val, measurableEmbedding_unitInterval_val.integrable_map_iff]
  exact hh.congr (Filter.Eventually.of_forall fun t ↦ (extendUnitIntervalToReal_apply h t).symm)

private lemma toL1_extendUnitIntervalToReal_ext {h₁ h₂ : unitInterval → ℝ}
    (hh₁ : Integrable h₁ lebesgueUnitInterval) (hh₂ : Integrable h₂ lebesgueUnitInterval)
    (hae : h₁ =ᵐ[lebesgueUnitInterval] h₂) :
    (integrable_extendUnitIntervalToReal hh₁).toL1 (extendUnitIntervalToReal h₁) =
      (integrable_extendUnitIntervalToReal hh₂).toL1 (extendUnitIntervalToReal h₂) := by
  rw [Integrable.toL1_eq_toL1_iff, ← map_lebesgueUnitInterval_val]
  refine measurableEmbedding_unitInterval_val.ae_map_iff.mpr ?_
  filter_upwards [hae] with t ht
  rw [extendUnitIntervalToReal_apply, extendUnitIntervalToReal_apply, ht]

private noncomputable def l1ToCUnitIntervalDualFun (f : L1UnitInterval) :
    StrongDual ℝ C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t : unitInterval, f t * g t ∂lebesgueUnitInterval
      map_add' := fun g₁ g₂ ↦ by
        have hf := integrable_comp_val_of_l1 f
        simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_mul_continuous hf g₁) (integrable_mul_continuous hf g₂)
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun t : unitInterval ↦ f t * (c * g t)) =
            fun t : unitInterval ↦ c * (f t * g t) := by
          ext t
          ring
        rw [hmul, integral_const_mul] }
    ‖f‖
    fun g ↦ by
      have hf := integrable_comp_val_of_l1 f
      have hfg := integrable_mul_continuous hf g
      calc ‖∫ t : unitInterval, f t * g t ∂lebesgueUnitInterval‖
          ≤ ∫ t : unitInterval, ‖f t * g t‖ ∂lebesgueUnitInterval :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t : unitInterval, ‖f t‖ * ‖g‖ ∂lebesgueUnitInterval := by
            refine integral_mono hfg.norm (hf.norm.mul_const ‖g‖) fun t ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (norm_nonneg _)
        _ = (∫ t : unitInterval, ‖f t‖ ∂lebesgueUnitInterval) * ‖g‖ :=
            integral_mul_const _ _
        _ = ‖f‖ * ‖g‖ := by rw [← norm_l1UnitInterval_eq_integral f]

private lemma norm_l1ToCUnitIntervalDualFun_le (f : L1UnitInterval) :
    ‖l1ToCUnitIntervalDualFun f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun g ↦ ?_
  have hf := integrable_comp_val_of_l1 f
  have hfg := integrable_mul_continuous hf g
  calc ‖l1ToCUnitIntervalDualFun f g‖
      = ‖∫ t : unitInterval, f t * g t ∂lebesgueUnitInterval‖ := rfl
    _ ≤ ∫ t : unitInterval, ‖f t * g t‖ ∂lebesgueUnitInterval :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : unitInterval, ‖f t‖ * ‖g‖ ∂lebesgueUnitInterval := by
        refine integral_mono hfg.norm (hf.norm.mul_const ‖g‖) fun t ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (norm_nonneg _)
    _ = (∫ t : unitInterval, ‖f t‖ ∂lebesgueUnitInterval) * ‖g‖ :=
        integral_mul_const _ _
    _ = ‖f‖ * ‖g‖ := by rw [← norm_l1UnitInterval_eq_integral f]

/-- Canonical isometric embedding $J : L_1([0,1]) \to C([0,1])^*$ given by integration
$(Jf)(g) = \int_0^1 f(t)g(t)\,dt$. -/
noncomputable def l1ToCUnitIntervalDual :
    L1UnitInterval →L[ℝ] StrongDual ℝ C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := l1ToCUnitIntervalDualFun
      map_add' := fun f₁ f₂ ↦ by
        ext g
        have hf₁ := integrable_mul_continuous (integrable_comp_val_of_l1 f₁) g
        have hf₂ := integrable_mul_continuous (integrable_comp_val_of_l1 f₂) g
        have hae : (fun t : unitInterval ↦ (f₁ + f₂) t * g t) =ᵐ[lebesgueUnitInterval]
            fun t : unitInterval ↦ f₁ t * g t + f₂ t * g t := by
          filter_upwards [ae_comp_val_of_ae_restrict (Lp.coeFn_add f₁ f₂)] with t ht
          simp only [Pi.add_apply] at ht
          rw [ht, add_mul]
        change ∫ t : unitInterval, (f₁ + f₂) t * g t ∂lebesgueUnitInterval =
          ∫ t : unitInterval, f₁ t * g t ∂lebesgueUnitInterval +
            ∫ t : unitInterval, f₂ t * g t ∂lebesgueUnitInterval
        rw [integral_congr_ae hae, integral_add hf₁ hf₂]
      map_smul' := fun c f ↦ by
        ext g
        have hae : (fun t : unitInterval ↦ (c • f) t * g t) =ᵐ[lebesgueUnitInterval]
            fun t : unitInterval ↦ c * (f t * g t) := by
          filter_upwards [ae_comp_val_of_ae_restrict (Lp.coeFn_smul c f)] with t ht
          simp only [Pi.smul_apply, smul_eq_mul] at ht
          rw [ht, mul_assoc]
        change ∫ t : unitInterval, (c • f) t * g t ∂lebesgueUnitInterval =
          c * ∫ t : unitInterval, f t * g t ∂lebesgueUnitInterval
        rw [integral_congr_ae hae, integral_const_mul] }
    1
    fun f ↦ by
      rw [one_mul]
      exact norm_l1ToCUnitIntervalDualFun_le f

/-- Evaluation formula for `l1ToCUnitIntervalDual`. -/
@[simp]
theorem l1ToCUnitIntervalDual_apply (f : L1UnitInterval) (g : C(unitInterval, ℝ)) :
    l1ToCUnitIntervalDual f g = ∫ t : unitInterval, f t * g t ∂lebesgueUnitInterval := by
  simp only [l1ToCUnitIntervalDual, l1ToCUnitIntervalDualFun, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Contraction bound `‖l1ToCUnitIntervalDual‖ ≤ 1`. -/
theorem norm_l1ToCUnitIntervalDual_le : ‖l1ToCUnitIntervalDual‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact norm_l1ToCUnitIntervalDualFun_le f

private noncomputable def dualToUnitIntervalDensity (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    unitInterval → ℝ :=
  fun t ↦ ((rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t).toReal -
    ((rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t).toReal

private lemma integrable_dualToUnitIntervalDensity (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    Integrable (dualToUnitIntervalDensity φ) lebesgueUnitInterval := by
  have hp := Measure.integrableOn_toReal_rnDeriv (μ := rieszPosMeasure φ)
    (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
  have hn := Measure.integrableOn_toReal_rnDeriv (μ := rieszNegMeasure φ)
    (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
  rw [integrableOn_univ] at hp hn
  exact hp.sub hn

private lemma dualToUnitIntervalDensity_add (φ₁ φ₂ : StrongDual ℝ C(unitInterval, ℝ)) :
    dualToUnitIntervalDensity (φ₁ + φ₂) =ᵐ[lebesgueUnitInterval]
      dualToUnitIntervalDensity φ₁ + dualToUnitIntervalDensity φ₂ := by
  have hmeas := rieszMeasure_add_eq φ₁ φ₂
  have h1 := Measure.rnDeriv_add (rieszPosMeasure (φ₁ + φ₂) + rieszNegMeasure φ₁)
    (rieszNegMeasure φ₂) lebesgueUnitInterval
  have h2 := Measure.rnDeriv_add (rieszPosMeasure (φ₁ + φ₂)) (rieszNegMeasure φ₁)
    lebesgueUnitInterval
  have h3 := Measure.rnDeriv_add (rieszNegMeasure (φ₁ + φ₂) + rieszPosMeasure φ₁)
    (rieszPosMeasure φ₂) lebesgueUnitInterval
  have h4 := Measure.rnDeriv_add (rieszNegMeasure (φ₁ + φ₂)) (rieszPosMeasure φ₁)
    lebesgueUnitInterval
  have hfin_p12 := Measure.rnDeriv_ne_top (rieszPosMeasure (φ₁ + φ₂)) lebesgueUnitInterval
  have hfin_n12 := Measure.rnDeriv_ne_top (rieszNegMeasure (φ₁ + φ₂)) lebesgueUnitInterval
  have hfin_p1 := Measure.rnDeriv_ne_top (rieszPosMeasure φ₁) lebesgueUnitInterval
  have hfin_n1 := Measure.rnDeriv_ne_top (rieszNegMeasure φ₁) lebesgueUnitInterval
  have hfin_p2 := Measure.rnDeriv_ne_top (rieszPosMeasure φ₂) lebesgueUnitInterval
  have hfin_n2 := Measure.rnDeriv_ne_top (rieszNegMeasure φ₂) lebesgueUnitInterval
  filter_upwards [h1, h2, h3, h4, hfin_p12, hfin_n12, hfin_p1, hfin_n1, hfin_p2, hfin_n2] with
    t ht1 ht2 ht3 ht4 fp12 fn12 fp1 fn1 fp2 fn2
  have heq : (rieszPosMeasure (φ₁ + φ₂) + rieszNegMeasure φ₁ + rieszNegMeasure φ₂).rnDeriv
      lebesgueUnitInterval t =
      (rieszNegMeasure (φ₁ + φ₂) + rieszPosMeasure φ₁ + rieszPosMeasure φ₂).rnDeriv
      lebesgueUnitInterval t := by
    rw [hmeas]
  simp only [Pi.add_apply] at ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, ht4] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fp12, fn1⟩) fn2,
    ENNReal.toReal_add fp12 fn1,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fn12, fp1⟩) fp2,
    ENNReal.toReal_add fn12 fp1] at hreal
  simp only [dualToUnitIntervalDensity, Pi.add_apply]
  linarith

private lemma dualToUnitIntervalDensity_smul_nnreal (c : ℝ≥0)
    (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    dualToUnitIntervalDensity ((c : ℝ) • φ) =ᵐ[lebesgueUnitInterval]
      fun t ↦ (c : ℝ) * dualToUnitIntervalDensity φ t := by
  have hmeas := rieszMeasure_smul_nnreal_eq c φ
  have h1 := Measure.rnDeriv_add (rieszPosMeasure ((c : ℝ) • φ)) (c • rieszNegMeasure φ)
    lebesgueUnitInterval
  have h2 := Measure.rnDeriv_add (rieszNegMeasure ((c : ℝ) • φ)) (c • rieszPosMeasure φ)
    lebesgueUnitInterval
  have h3 := Measure.rnDeriv_smul_left (rieszNegMeasure φ) lebesgueUnitInterval c
  have h4 := Measure.rnDeriv_smul_left (rieszPosMeasure φ) lebesgueUnitInterval c
  have fpc := Measure.rnDeriv_ne_top (rieszPosMeasure ((c : ℝ) • φ)) lebesgueUnitInterval
  have fnc := Measure.rnDeriv_ne_top (rieszNegMeasure ((c : ℝ) • φ)) lebesgueUnitInterval
  have fp := Measure.rnDeriv_ne_top (rieszPosMeasure φ) lebesgueUnitInterval
  have fn := Measure.rnDeriv_ne_top (rieszNegMeasure φ) lebesgueUnitInterval
  filter_upwards [h1, h2, h3, h4, fpc, fnc, fp, fn] with t ht1 ht2 ht3 ht4 hfpc hfnc hfp hfn
  have heq : (rieszPosMeasure ((c : ℝ) • φ) + c • rieszNegMeasure φ).rnDeriv
      lebesgueUnitInterval t =
      (rieszNegMeasure ((c : ℝ) • φ) + c • rieszPosMeasure φ).rnDeriv
      lebesgueUnitInterval t := by
    rw [hmeas]
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at ht1 ht2 ht3 ht4 heq
  rw [ht1, ht2, ht3, ht4] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hfpc (ENNReal.mul_ne_top ENNReal.coe_ne_top hfn),
    ENNReal.toReal_add hfnc (ENNReal.mul_ne_top ENNReal.coe_ne_top hfp),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  simp only [dualToUnitIntervalDensity]
  linarith

private lemma dualToUnitIntervalDensity_neg (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    dualToUnitIntervalDensity (-φ) =ᵐ[lebesgueUnitInterval]
      fun t ↦ -(dualToUnitIntervalDensity φ t) := by
  have hmeas := rieszMeasure_neg_eq φ
  have h1 := Measure.rnDeriv_add (rieszPosMeasure (-φ)) (rieszPosMeasure φ) lebesgueUnitInterval
  have h2 := Measure.rnDeriv_add (rieszNegMeasure (-φ)) (rieszNegMeasure φ) lebesgueUnitInterval
  have fpn := Measure.rnDeriv_ne_top (rieszPosMeasure (-φ)) lebesgueUnitInterval
  have fnn := Measure.rnDeriv_ne_top (rieszNegMeasure (-φ)) lebesgueUnitInterval
  have fp := Measure.rnDeriv_ne_top (rieszPosMeasure φ) lebesgueUnitInterval
  have fn := Measure.rnDeriv_ne_top (rieszNegMeasure φ) lebesgueUnitInterval
  filter_upwards [h1, h2, fpn, fnn, fp, fn] with t ht1 ht2 hfpn hfnn hfp hfn
  have heq : (rieszPosMeasure (-φ) + rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t =
      (rieszNegMeasure (-φ) + rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t := by
    rw [hmeas]
  simp only [Pi.add_apply] at ht1 ht2
  rw [ht1, ht2] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hfpn hfp, ENNReal.toReal_add hfnn hfn] at hreal
  simp only [dualToUnitIntervalDensity]
  linarith

private lemma dualToUnitIntervalDensity_smul (c : ℝ) (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    dualToUnitIntervalDensity (c • φ) =ᵐ[lebesgueUnitInterval]
      fun t ↦ c * dualToUnitIntervalDensity φ t := by
  rcases le_total 0 c with hc | hc
  · exact dualToUnitIntervalDensity_smul_nnreal ⟨c, hc⟩ φ
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    have h1 := dualToUnitIntervalDensity_neg ((-c) • φ)
    have h2 := dualToUnitIntervalDensity_smul_nnreal ⟨-c, hc'⟩ φ
    have hsmul : -((-c) • φ) = c • φ := by
      calc -((-c) • φ) = (-(-c)) • φ := (neg_smul (-c) φ).symm
        _ = c • φ := by rw [neg_neg]
    rw [hsmul] at h1
    filter_upwards [h1, h2] with t ht1 ht2
    change dualToUnitIntervalDensity ((-c) • φ) t = -c * dualToUnitIntervalDensity φ t at ht2
    rw [ht1, ht2]
    ring

private lemma norm_toL1_dualToUnitIntervalDensity_le (φ : StrongDual ℝ C(unitInterval, ℝ)) :
    ‖(integrable_extendUnitIntervalToReal (integrable_dualToUnitIntervalDensity φ)).toL1
      (extendUnitIntervalToReal (dualToUnitIntervalDensity φ))‖ ≤ ‖φ‖ := by
  have hnorm : ‖(integrable_extendUnitIntervalToReal
      (integrable_dualToUnitIntervalDensity φ)).toL1
      (extendUnitIntervalToReal (dualToUnitIntervalDensity φ))‖ =
      ∫ t : unitInterval, ‖dualToUnitIntervalDensity φ t‖ ∂lebesgueUnitInterval := by
    rw [L1.norm_eq_integral_norm]
    let gL1 : L1UnitInterval := (integrable_extendUnitIntervalToReal
      (integrable_dualToUnitIntervalDensity φ)).toL1
      (extendUnitIntervalToReal (dualToUnitIntervalDensity φ))
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖gL1 x‖)
        (lebesgueUnitInterval.map Subtype.val) := by
      rw [map_lebesgueUnitInterval_val]
      exact (L1.integrable_coeFn gL1).norm.aestronglyMeasurable
    have h1 := integral_map measurableEmbedding_unitInterval_val.measurable.aemeasurable hmeas
    rw [map_lebesgueUnitInterval_val] at h1
    change ∫ x : ℝ, ‖gL1 x‖ ∂(volume.restrict unitInterval) =
      ∫ t : unitInterval, ‖dualToUnitIntervalDensity φ t‖ ∂lebesgueUnitInterval
    rw [h1]
    refine integral_congr_ae ?_
    have hae := ae_comp_val_of_ae_restrict (integrable_extendUnitIntervalToReal
      (integrable_dualToUnitIntervalDensity φ)).coeFn_toL1
    filter_upwards [hae] with t ht
    rw [ht, extendUnitIntervalToReal_apply]
  rw [hnorm]
  have hp := Measure.integrableOn_toReal_rnDeriv (μ := rieszPosMeasure φ)
    (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
  have hn := Measure.integrableOn_toReal_rnDeriv (μ := rieszNegMeasure φ)
    (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
  rw [integrableOn_univ] at hp hn
  have hle_pt : ∀ t : unitInterval, ‖dualToUnitIntervalDensity φ t‖ ≤
      ((rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t).toReal +
        ((rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t).toReal := by
    intro t
    rw [Real.norm_eq_abs, abs_le]
    have hpos1 : 0 ≤ ((rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t).toReal :=
      ENNReal.toReal_nonneg
    have hpos2 : 0 ≤ ((rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t).toReal :=
      ENNReal.toReal_nonneg
    simp only [dualToUnitIntervalDensity]
    constructor <;> linarith
  calc ∫ t : unitInterval, ‖dualToUnitIntervalDensity φ t‖ ∂lebesgueUnitInterval
      ≤ ∫ t : unitInterval, (((rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t).toReal +
          ((rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t).toReal)
          ∂lebesgueUnitInterval :=
        integral_mono (integrable_dualToUnitIntervalDensity φ).norm (hp.add hn) hle_pt
    _ = (∫ t : unitInterval, ((rieszPosMeasure φ).rnDeriv lebesgueUnitInterval t).toReal
          ∂lebesgueUnitInterval) +
        (∫ t : unitInterval, ((rieszNegMeasure φ).rnDeriv lebesgueUnitInterval t).toReal
          ∂lebesgueUnitInterval) := integral_add hp hn
    _ ≤ (rieszPosMeasure φ).real univ + (rieszNegMeasure φ).real univ := by
        have hsp := Measure.setIntegral_toReal_rnDeriv_le (μ := rieszPosMeasure φ)
          (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
        have hsn := Measure.setIntegral_toReal_rnDeriv_le (μ := rieszNegMeasure φ)
          (ν := lebesgueUnitInterval) (measure_ne_top _ univ)
        rw [setIntegral_univ] at hsp hsn
        exact add_le_add hsp hsn
    _ ≤ ‖φ‖ := rieszPos_univ_add_rieszNeg_univ_le φ

/-- Contractive projection $P : C([0,1])^* \to L_1([0,1])$ via the Riesz–Markov–Kakutani Jordan
decomposition and Radon–Nikodym derivatives with respect to Lebesgue measure. -/
noncomputable def cUnitIntervalDualToL1 :
    StrongDual ℝ C(unitInterval, ℝ) →L[ℝ] L1UnitInterval :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        (integrable_extendUnitIntervalToReal (integrable_dualToUnitIntervalDensity φ)).toL1
          (extendUnitIntervalToReal (dualToUnitIntervalDensity φ))
      map_add' := fun φ₁ φ₂ ↦ by
        let h₁ := integrable_dualToUnitIntervalDensity φ₁
        let h₂ := integrable_dualToUnitIntervalDensity φ₂
        have hsum : extendUnitIntervalToReal (dualToUnitIntervalDensity φ₁ +
            dualToUnitIntervalDensity φ₂) =
            extendUnitIntervalToReal (dualToUnitIntervalDensity φ₁) +
              extendUnitIntervalToReal (dualToUnitIntervalDensity φ₂) := by
          ext x
          by_cases hx : x ∈ unitInterval
          · have h0 := extendUnitIntervalToReal_apply (dualToUnitIntervalDensity φ₁ +
              dualToUnitIntervalDensity φ₂) ⟨x, hx⟩
            have h1 := extendUnitIntervalToReal_apply (dualToUnitIntervalDensity φ₁) ⟨x, hx⟩
            have h2 := extendUnitIntervalToReal_apply (dualToUnitIntervalDensity φ₂) ⟨x, hx⟩
            simpa only [Pi.add_apply] using h0.trans (congrArg₂ (· + ·) h1 h2).symm
          · simp only [Pi.add_apply, extendUnitIntervalToReal_eq_zero hx, add_zero]
        rw [toL1_extendUnitIntervalToReal_ext (integrable_dualToUnitIntervalDensity (φ₁ + φ₂))
          (h₁.add h₂) (dualToUnitIntervalDensity_add φ₁ φ₂)]
        simp_rw [hsum]
        rw [Integrable.toL1_add]
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply]
        let h := integrable_dualToUnitIntervalDensity φ
        rw [toL1_extendUnitIntervalToReal_ext (integrable_dualToUnitIntervalDensity (c • φ))
          (h.const_mul c) (dualToUnitIntervalDensity_smul c φ)]
        refine Lp.ext ?_
        have hae1 := (integrable_extendUnitIntervalToReal (h.const_mul c)).coeFn_toL1
        have hae2 := (integrable_extendUnitIntervalToReal h).coeFn_toL1
        have hae3 := Lp.coeFn_smul c ((integrable_extendUnitIntervalToReal h).toL1
          (extendUnitIntervalToReal (dualToUnitIntervalDensity φ)))
        filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
        simp only [Pi.smul_apply, smul_eq_mul] at hx3
        rw [hx1, hx3, hx2]
        by_cases hx : x ∈ unitInterval
        · have h0 := extendUnitIntervalToReal_apply
            (fun t ↦ c * dualToUnitIntervalDensity φ t) ⟨x, hx⟩
          have h1 := extendUnitIntervalToReal_apply (dualToUnitIntervalDensity φ) ⟨x, hx⟩
          exact h0.trans (congrArg (c * ·) h1).symm
        · simp only [extendUnitIntervalToReal_eq_zero hx, mul_zero] }
    1
    fun φ ↦ by
      rw [one_mul]
      exact norm_toL1_dualToUnitIntervalDensity_le φ

/-- Contraction bound `‖cUnitIntervalDualToL1‖ ≤ 1`. -/
theorem norm_cUnitIntervalDualToL1_le : ‖cUnitIntervalDualToL1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  rw [one_mul]
  exact norm_toL1_dualToUnitIntervalDensity_le φ

/-- Left-inverse property $P \circ J = I_{L_1([0,1])}$. -/
theorem cUnitIntervalDualToL1_comp_l1ToCUnitIntervalDual :
    cUnitIntervalDualToL1.comp l1ToCUnitIntervalDual = ContinuousLinearMap.id ℝ L1UnitInterval := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  let fPos : unitInterval → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (f t) 0)
  let fNeg : unitInterval → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (-f t) 0)
  have hf_meas : AEMeasurable (fun t : unitInterval ↦ f t) lebesgueUnitInterval :=
    (integrable_comp_val_of_l1 f).aemeasurable
  have hfPos_meas : AEMeasurable fPos lebesgueUnitInterval :=
    (hf_meas.sup aemeasurable_const).ennreal_ofReal
  have hfNeg_meas : AEMeasurable fNeg lebesgueUnitInterval :=
    (hf_meas.neg.sup aemeasurable_const).ennreal_ofReal
  let μPos : Measure unitInterval := lebesgueUnitInterval.withDensity fPos
  let μNeg : Measure unitInterval := lebesgueUnitInterval.withDensity fNeg
  have hμPos_fin : IsFiniteMeasure μPos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun t : unitInterval ↦ max (f t) 0) lebesgueUnitInterval :=
      (integrable_comp_val_of_l1 f).pos_part
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.2
  have hμNeg_fin : IsFiniteMeasure μNeg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun t : unitInterval ↦ max (-f t) 0) lebesgueUnitInterval :=
      (integrable_comp_val_of_l1 f).neg.pos_part
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.2
  have hdecomp : rieszPosMeasure (l1ToCUnitIntervalDual f) + μNeg =
      rieszNegMeasure (l1ToCUnitIntervalDual f) + μPos := by
    have : IsFiniteMeasure (rieszPosMeasure (l1ToCUnitIntervalDual f) + μNeg) :=
      ⟨by simp [measure_lt_top]⟩
    have : IsFiniteMeasure (rieszNegMeasure (l1ToCUnitIntervalDual f) + μPos) :=
      ⟨by simp [measure_lt_top]⟩
    have : (rieszPosMeasure (l1ToCUnitIntervalDual f) + μNeg).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    have : (rieszNegMeasure (l1ToCUnitIntervalDual f) + μPos).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have h1 := integral_rieszPos_sub_rieszNeg_cc (l1ToCUnitIntervalDual f) g
    have hintPos : ∫ t : unitInterval, g t ∂μPos =
        ∫ t : unitInterval, max (f t) 0 * g t ∂lebesgueUnitInterval := by
      change ∫ t : unitInterval, g t ∂(lebesgueUnitInterval.withDensity fPos) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hfPos_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
        (fun t : unitInterval ↦ g t)]
      refine integral_congr_ae ?_
      filter_upwards with t
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    have hintNeg : ∫ t : unitInterval, g t ∂μNeg =
        ∫ t : unitInterval, max (-f t) 0 * g t ∂lebesgueUnitInterval := by
      change ∫ t : unitInterval, g t ∂(lebesgueUnitInterval.withDensity fNeg) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hfNeg_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
        (fun t : unitInterval ↦ g t)]
      refine integral_congr_ae ?_
      filter_upwards with t
      rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
    have hint_diff : ∫ t : unitInterval, g t ∂μPos - ∫ t : unitInterval, g t ∂μNeg =
        l1ToCUnitIntervalDual f g.toContinuousMap := by
      rw [hintPos, hintNeg]
      have hpos_int : Integrable (fun t : unitInterval ↦ max (f t) 0 * g t)
          lebesgueUnitInterval :=
        integrable_mul_continuous (integrable_comp_val_of_l1 f).pos_part g.toContinuousMap
      have hneg_int : Integrable (fun t : unitInterval ↦ max (-f t) 0 * g t)
          lebesgueUnitInterval :=
        integrable_mul_continuous (integrable_comp_val_of_l1 f).neg.pos_part g.toContinuousMap
      rw [← integral_sub hpos_int hneg_int, l1ToCUnitIntervalDual_apply]
      congr 1 with t
      have hsplit : max (f t) 0 - max (-f t) 0 = f t := by
        rcases le_total 0 (f t) with ht | ht
        · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right ht, max_eq_left (by linarith), zero_sub, neg_neg]
      calc max (f t) 0 * g t - max (-f t) 0 * g t
          = (max (f t) 0 - max (-f t) 0) * g t := by ring
        _ = f t * g t := by rw [hsplit]
    have hcomp_neg : IsFiniteMeasureOnCompacts μNeg := ⟨fun _ _ ↦ measure_lt_top μNeg _⟩
    have hcomp_pos : IsFiniteMeasureOnCompacts μPos := ⟨fun _ _ ↦ measure_lt_top μPos _⟩
    have hg_neg_int : Integrable g μNeg := @CompactlySupportedContinuousMap.integrable _ _ _ _ _ _
      g μNeg hcomp_neg
    have hg_pos_int : Integrable g μPos := @CompactlySupportedContinuousMap.integrable _ _ _ _ _ _
      g μPos hcomp_pos
    rw [integral_add_measure g.integrable hg_neg_int,
      integral_add_measure g.integrable hg_pos_int]
    linarith
  have hrn_eq : dualToUnitIntervalDensity (l1ToCUnitIntervalDual f) =ᵐ[lebesgueUnitInterval]
      fun t : unitInterval ↦ f t := by
    have h1 := @Measure.rnDeriv_add _ _ (rieszPosMeasure (l1ToCUnitIntervalDual f)) μNeg
      lebesgueUnitInterval inferInstance hμNeg_fin inferInstance inferInstance
    have h2 := @Measure.rnDeriv_add _ _ (rieszNegMeasure (l1ToCUnitIntervalDual f)) μPos
      lebesgueUnitInterval inferInstance hμPos_fin inferInstance inferInstance
    have hrPos := Measure.rnDeriv_withDensity₀ lebesgueUnitInterval hfPos_meas
    have hrNeg := Measure.rnDeriv_withDensity₀ lebesgueUnitInterval hfNeg_meas
    have fp := Measure.rnDeriv_ne_top (rieszPosMeasure (l1ToCUnitIntervalDual f))
      lebesgueUnitInterval
    have fn := Measure.rnDeriv_ne_top (rieszNegMeasure (l1ToCUnitIntervalDual f))
      lebesgueUnitInterval
    filter_upwards [h1, h2, hrPos, hrNeg, fp, fn] with t ht1 ht2 hrp hrn hfp hfn
    have heq : (rieszPosMeasure (l1ToCUnitIntervalDual f) + μNeg).rnDeriv lebesgueUnitInterval t =
        (rieszNegMeasure (l1ToCUnitIntervalDual f) + μPos).rnDeriv lebesgueUnitInterval t := by
      rw [hdecomp]
    simp only [Pi.add_apply] at ht1 ht2
    rw [ht1, ht2, hrp, hrn] at heq
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add hfn ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfp ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)] at hreal
    have hsplit : max (f t) 0 - max (-f t) 0 = f t := by
      rcases le_total 0 (f t) with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right ht, max_eq_left (by linarith), zero_sub, neg_neg]
    simp only [dualToUnitIntervalDensity]
    linarith
  have hval : cUnitIntervalDualToL1 (l1ToCUnitIntervalDual f) =
      (integrable_extendUnitIntervalToReal
        (integrable_dualToUnitIntervalDensity (l1ToCUnitIntervalDual f))).toL1
        (extendUnitIntervalToReal (dualToUnitIntervalDensity (l1ToCUnitIntervalDual f))) :=
    rfl
  rw [hval, toL1_extendUnitIntervalToReal_ext
    (integrable_dualToUnitIntervalDensity (l1ToCUnitIntervalDual f))
    (integrable_comp_val_of_l1 f) hrn_eq]
  refine Lp.ext ?_
  have hae := (integrable_extendUnitIntervalToReal (integrable_comp_val_of_l1 f)).coeFn_toL1
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with x hx hx_mem
  rw [hx]
  exact extendUnitIntervalToReal_apply (fun s : unitInterval ↦ f s) ⟨x, hx_mem⟩

/-- **Step 2 (`main.tex:340`)**: $\beta_{L_1([0,1])}(X^*) \le \beta_{C([0,1])^*}(X^*)$. -/
theorem beta_L1_le_beta_CUnitInterval_dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta L1UnitInterval (StrongDual ℝ X) ≤
      beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) := by
  refine beta_le_of_one_complemented (X := StrongDual ℝ X)
    l1ToCUnitIntervalDual cUnitIntervalDualToL1
    cUnitIntervalDualToL1_comp_l1ToCUnitIntervalDual ?_
  calc ‖cUnitIntervalDualToL1‖ * ‖l1ToCUnitIntervalDual‖
      ≤ 1 * 1 := mul_le_mul norm_cUnitIntervalDualToL1_le norm_l1ToCUnitIntervalDual_le
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end L1Complemented

/-! ### Mutual $1$-complementedness of $C([0,1])^*$ and $C(\Delta)^*$ -/

section CantorUnitIntervalDual

private noncomputable def binaryToReal (a : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if a n then (1 : ℝ) else 0) / 2 ^ (n + 1)

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_binaryToReal (a : ℕ → Bool) :
    Summable (fun n : ℕ ↦ (if a n then (1 : ℝ) else 0) / 2 ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    summable_half_pow_succ
  split_ifs <;> simp [one_div, inv_pow]

private lemma binaryToReal_nonneg (a : ℕ → Bool) : 0 ≤ binaryToReal a :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private lemma binaryToReal_le_one (a : ℕ → Bool) : binaryToReal a ≤ 1 := by
  calc binaryToReal a ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
        refine (summable_binaryToReal a).tsum_le_tsum (fun n ↦ ?_) summable_half_pow_succ
        split_ifs <;> simp [one_div, inv_pow]
    _ = 1 := tsum_half_pow_succ

private lemma continuous_binaryToReal : Continuous binaryToReal := by
  refine continuous_tsum
    (fun n : ℕ ↦ ((continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (continuous_apply n)).div_const
      (2 ^ (n + 1)))
    summable_half_pow_succ fun n (a : ℕ → Bool) ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
  split_ifs <;> simp [one_div, inv_pow]

private noncomputable def binaryToUnitInterval : C(ℕ → Bool, unitInterval) where
  toFun a := ⟨binaryToReal a, ⟨binaryToReal_nonneg a, binaryToReal_le_one a⟩⟩
  continuous_toFun := continuous_binaryToReal.subtype_mk _

private noncomputable def cantorToUnitInterval : C(cantorSet, unitInterval) :=
  binaryToUnitInterval.comp ⟨fun x ↦ cantorSetHomeomorphNatToBool x,
    cantorSetHomeomorphNatToBool.continuous⟩

private noncomputable def dyadicRem : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => if 1 / 2 ≤ dyadicRem n x then 2 * dyadicRem n x - 1 else 2 * dyadicRem n x

private noncomputable def dyadicBit (n : ℕ) (x : ℝ) : Bool :=
  decide (1 / 2 ≤ dyadicRem n x)

private lemma dyadicRem_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    0 ≤ dyadicRem n x ∧ dyadicRem n x < 1 := by
  induction n with
  | zero => exact ⟨hx0, hx1⟩
  | succ n ih =>
    simp only [dyadicRem]
    split_ifs with h <;> constructor <;> linarith [ih.1, ih.2]

private lemma dyadicRem_partial_sum (x : ℝ) (N : ℕ) :
    x = (∑ n ∈ Finset.range N, (if dyadicBit n x then (1 : ℝ) else 0) / 2 ^ (n + 1)) +
      dyadicRem N x / 2 ^ N := by
  induction N with
  | zero => simp [dyadicRem]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : dyadicRem N x / 2 ^ N =
        (if dyadicBit N x then (1 : ℝ) else 0) / 2 ^ (N + 1) +
          dyadicRem (N + 1) x / 2 ^ (N + 1) := by
      simp only [dyadicRem, dyadicBit, decide_eq_true_eq]
      split_ifs <;> ring
    linarith [ih, hstep]

private lemma binaryToReal_dyadicBit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    binaryToReal (fun n ↦ dyadicBit n x) = x := by
  rw [binaryToReal, HasSum.tsum_eq]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by split_ifs <;> positivity)]
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ dyadicRem N x / 2 ^ N) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num))
      (fun N ↦ div_nonneg (dyadicRem_mem_Ico hx0 hx1 N).1 (by positivity)) (fun N ↦ ?_)
    have hle := (dyadicRem_mem_Ico hx0 hx1 N).2.le
    calc dyadicRem N x / 2 ^ N ≤ 1 / 2 ^ N :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = (1 / 2 : ℝ) ^ N := by simp [one_div, inv_pow]
  have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (if dyadicBit n x then (1 : ℝ) else 0) / 2 ^ (n + 1)) =
      fun N : ℕ ↦ x - dyadicRem N x / 2 ^ N := by
    ext N
    linarith [dyadicRem_partial_sum x N]
  rw [hsum_eq]
  simpa using tendsto_const_nhds.sub hrem_tendsto

private lemma measurable_dyadicRem (n : ℕ) : Measurable (dyadicRem n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    simp only [dyadicRem]
    exact Measurable.ite (measurableSet_Ici.preimage ih)
      ((measurable_const.mul ih).sub measurable_const) (measurable_const.mul ih)

private noncomputable def unitIntervalToBinary (t : unitInterval) (n : ℕ) : Bool :=
  if t = 1 then true else dyadicBit n (t : ℝ)

private lemma measurable_unitIntervalToBinary : Measurable unitIntervalToBinary := by
  rw [measurable_pi_iff]
  intro n
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  have hbit : Measurable (fun x : ℝ ↦ dyadicBit n x) := by
    have hite : Measurable (fun x : ℝ ↦ if 1 / 2 ≤ dyadicRem n x then true else false) :=
      Measurable.ite (measurableSet_Ici.preimage (measurable_dyadicRem n))
        measurable_const measurable_const
    convert hite using 1
    ext x
    simp [dyadicBit]
  exact hbit.comp measurable_subtype_coe

private noncomputable def unitIntervalToCantor (t : unitInterval) : cantorSet :=
  cantorSetHomeomorphNatToBool.symm (unitIntervalToBinary t)

private lemma measurable_unitIntervalToCantor : Measurable unitIntervalToCantor :=
  cantorSetHomeomorphNatToBool.symm.continuous.measurable.comp measurable_unitIntervalToBinary

private lemma cantorToUnitInterval_unitIntervalToCantor (t : unitInterval) :
    cantorToUnitInterval (unitIntervalToCantor t) = t := by
  have h1 : cantorToUnitInterval (unitIntervalToCantor t) =
      binaryToUnitInterval (unitIntervalToBinary t) := by
    change binaryToUnitInterval (cantorSetHomeomorphNatToBool
      (cantorSetHomeomorphNatToBool.symm (unitIntervalToBinary t))) =
      binaryToUnitInterval (unitIntervalToBinary t)
    rw [cantorSetHomeomorphNatToBool.apply_symm_apply]
  rw [h1]
  ext
  change binaryToReal (unitIntervalToBinary t) = (t : ℝ)
  by_cases ht1 : t = 1
  · subst ht1
    have hall : unitIntervalToBinary 1 = fun _ ↦ true := by
      ext n
      simp [unitIntervalToBinary]
    rw [hall, binaryToReal]
    simpa [one_div, inv_pow] using tsum_half_pow_succ
  · have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.mpr ht1)
    have hbin : unitIntervalToBinary t = fun n ↦ dyadicBit n (t : ℝ) := by
      ext n
      simp [unitIntervalToBinary, ht1]
    rw [hbin]
    exact binaryToReal_dyadicBit t.2.1 hlt

private noncomputable def precompCLM {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] (f : C(A, B)) : C(B, ℝ) →L[ℝ] C(A, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g.comp f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [(g.comp f).norm_le (norm_nonneg g)]
      intro a
      exact g.norm_coe_le_norm (f a)

private lemma norm_precompCLM_le {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] (f : C(A, B)) :
    ‖precompCLM f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ ?_
  rw [one_mul, (precompCLM f g).norm_le (norm_nonneg g)]
  intro a
  exact g.norm_coe_le_norm (f a)

private noncomputable def cantorToUnitIntervalDual :
    StrongDual ℝ C(cantorSet, ℝ) →L[ℝ] StrongDual ℝ C(unitInterval, ℝ) :=
  ContinuousLinearMap.precomp ℝ (precompCLM cantorToUnitInterval)

private noncomputable def cantorToUnitIntervalDualRightInv :
    StrongDual ℝ C(unitInterval, ℝ) →L[ℝ] StrongDual ℝ C(cantorSet, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦
        measureDiffToDual ((rieszPosMeasure ν).map unitIntervalToCantor)
          ((rieszNegMeasure ν).map unitIntervalToCantor)
      map_add' := fun ν₁ ν₂ ↦ by
        ext f
        have hmeas := rieszMeasure_add_eq ν₁ ν₂
        have hmap := congrArg (Measure.map unitIntervalToCantor) hmeas
        simp only [Measure.map_add _ _ measurable_unitIntervalToCantor] at hmap
        have hint := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hmap
        rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _)
            (continuousMap_integrable f _)] at hint
        rw [add_apply]
        simp only [measureDiffToDual_apply]
        linarith
      map_smul' := fun c ν ↦ by
        ext f
        simp only [RingHom.id_apply, measureDiffToDual_apply, smul_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · let cNN : ℝ≥0 := ⟨c, hc⟩
          have hmap_smul (m : Measure unitInterval) :
              (cNN • m).map unitIntervalToCantor = cNN • m.map unitIntervalToCantor := by
            ext s hs
            simp [Measure.map_apply measurable_unitIntervalToCantor hs]
          have hmeas := rieszMeasure_smul_nnreal_eq cNN ν
          have hmap := congrArg (Measure.map unitIntervalToCantor) hmeas
          simp only [Measure.map_add _ _ measurable_unitIntervalToCantor, hmap_smul] at hmap
          have hint := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hmap
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hint
          change ∫ x, f x ∂(rieszPosMeasure (c • ν)).map unitIntervalToCantor -
            ∫ x, f x ∂(rieszNegMeasure (c • ν)).map unitIntervalToCantor =
            c * (∫ x, f x ∂(rieszPosMeasure ν).map unitIntervalToCantor -
              ∫ x, f x ∂(rieszNegMeasure ν).map unitIntervalToCantor)
          have hcnn : (cNN : ℝ) = c := rfl
          simp only [NNReal.smul_def, smul_eq_mul, hcnn] at hint
          linarith
        · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
          let cNN : ℝ≥0 := ⟨-c, hc'⟩
          have hmap_smul (m : Measure unitInterval) :
              (cNN • m).map unitIntervalToCantor = cNN • m.map unitIntervalToCantor := by
            ext s hs
            simp [Measure.map_apply measurable_unitIntervalToCantor hs]
          have hneg := rieszMeasure_neg_eq ((-c) • ν)
          have hsmul : -((-c) • ν) = c • ν := by
            calc -((-c) • ν) = (-(-c)) • ν := (neg_smul (-c) ν).symm
              _ = c • ν := by rw [neg_neg]
          rw [hsmul] at hneg
          have hpos := rieszMeasure_smul_nnreal_eq cNN ν
          have hmap1 := congrArg (Measure.map unitIntervalToCantor) hneg
          have hmap2 := congrArg (Measure.map unitIntervalToCantor) hpos
          simp only [Measure.map_add _ _ measurable_unitIntervalToCantor,
            hmap_smul] at hmap1 hmap2
          have hint1 := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hmap1
          have hint2 := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hmap2
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _)
              (continuousMap_integrable f _)] at hint1
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hint2
          have hcnn : (cNN : ℝ) = -c := rfl
          simp only [NNReal.smul_def, smul_eq_mul, hcnn] at hint2
          linarith }
    1
    fun ν ↦ by
      rw [one_mul]
      calc ‖measureDiffToDual ((rieszPosMeasure ν).map unitIntervalToCantor)
              ((rieszNegMeasure ν).map unitIntervalToCantor)‖
          ≤ (((rieszPosMeasure ν).map unitIntervalToCantor) univ).toReal +
              (((rieszNegMeasure ν).map unitIntervalToCantor) univ).toReal :=
            norm_measureDiffToDual_le _ _
        _ = (rieszPosMeasure ν univ).toReal + (rieszNegMeasure ν univ).toReal := by
            simp [Measure.map_apply measurable_unitIntervalToCantor MeasurableSet.univ]
        _ ≤ ‖ν‖ := rieszPos_univ_add_rieszNeg_univ_le ν

/-- **Mutual $1$-complementedness, forward direction (`main.tex:227, 336–338`)**:
$\beta_{C([0,1])^*}(X^*) \le \beta_{C(\Delta)^*}(X^*)$. -/
theorem beta_CUnitInterval_dual_le_beta_CCantor_dual (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) ≤
      beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X) := by
  have hcomp : cantorToUnitIntervalDual.comp cantorToUnitIntervalDualRightInv =
      ContinuousLinearMap.id ℝ (StrongDual ℝ C(unitInterval, ℝ)) := by
    ext ν g
    change ∫ x, (g.comp cantorToUnitInterval) x ∂((rieszPosMeasure ν).map unitIntervalToCantor) -
      ∫ x, (g.comp cantorToUnitInterval) x ∂((rieszNegMeasure ν).map unitIntervalToCantor) = ν g
    rw [integral_map measurable_unitIntervalToCantor.aemeasurable
        (g.comp cantorToUnitInterval).continuous.aestronglyMeasurable,
      integral_map measurable_unitIntervalToCantor.aemeasurable
        (g.comp cantorToUnitInterval).continuous.aestronglyMeasurable]
    simp only [ContinuousMap.comp_apply, cantorToUnitInterval_unitIntervalToCantor]
    exact integral_rieszPos_sub_rieszNeg ν g
  refine beta_le_of_one_complemented (X := StrongDual ℝ X)
    cantorToUnitIntervalDualRightInv cantorToUnitIntervalDual hcomp ?_
  have hnorm1 : ‖cantorToUnitIntervalDual‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun g ↦ ?_
    calc ‖cantorToUnitIntervalDual μ g‖
        = ‖μ (precompCLM cantorToUnitInterval g)‖ := rfl
      _ ≤ ‖μ‖ * ‖precompCLM cantorToUnitInterval g‖ := μ.le_opNorm _
      _ ≤ ‖μ‖ * (1 * ‖g‖) := mul_le_mul_of_nonneg_left
          ((precompCLM cantorToUnitInterval).le_opNorm g |>.trans
            (mul_le_mul_of_nonneg_right (norm_precompCLM_le _) (norm_nonneg g))) (norm_nonneg μ)
      _ = ‖μ‖ * ‖g‖ := by ring
  have hnorm2 : ‖cantorToUnitIntervalDualRightInv‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ν ↦ ?_
    rw [one_mul]
    calc ‖measureDiffToDual ((rieszPosMeasure ν).map unitIntervalToCantor)
            ((rieszNegMeasure ν).map unitIntervalToCantor)‖
        ≤ (((rieszPosMeasure ν).map unitIntervalToCantor) univ).toReal +
            (((rieszNegMeasure ν).map unitIntervalToCantor) univ).toReal :=
          norm_measureDiffToDual_le _ _
      _ = (rieszPosMeasure ν univ).toReal + (rieszNegMeasure ν univ).toReal := by
          simp [Measure.map_apply measurable_unitIntervalToCantor MeasurableSet.univ]
      _ ≤ ‖ν‖ := rieszPos_univ_add_rieszNeg_univ_le ν
  calc ‖cantorToUnitIntervalDual‖ * ‖cantorToUnitIntervalDualRightInv‖
      ≤ 1 * 1 := mul_le_mul hnorm1 hnorm2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private def cantorToUnitIntervalIncl : C(cantorSet, unitInterval) where
  toFun x := ⟨x.1, cantorSet_subset_unitInterval x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private lemma measurableEmbedding_cantorIncl :
    MeasurableEmbedding cantorToUnitIntervalIncl := by
  refine Topology.IsClosedEmbedding.measurableEmbedding ?_
  refine cantorToUnitIntervalIncl.continuous.isClosedEmbedding fun _ _ hxy ↦ ?_
  exact Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) hxy)

private noncomputable def cantorInclDual :
    StrongDual ℝ C(cantorSet, ℝ) →L[ℝ] StrongDual ℝ C(unitInterval, ℝ) :=
  ContinuousLinearMap.precomp ℝ (precompCLM cantorToUnitIntervalIncl)

private noncomputable def cantorInclDualLeftInv :
    StrongDual ℝ C(unitInterval, ℝ) →L[ℝ] StrongDual ℝ C(cantorSet, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦
        measureDiffToDual ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl)
          ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl)
      map_add' := fun ν₁ ν₂ ↦ by
        ext f
        have hmeas := rieszMeasure_add_eq ν₁ ν₂
        have hcomap : (rieszPosMeasure (ν₁ + ν₂)).comap cantorToUnitIntervalIncl +
            (rieszNegMeasure ν₁).comap cantorToUnitIntervalIncl +
            (rieszNegMeasure ν₂).comap cantorToUnitIntervalIncl =
            (rieszNegMeasure (ν₁ + ν₂)).comap cantorToUnitIntervalIncl +
            (rieszPosMeasure ν₁).comap cantorToUnitIntervalIncl +
            (rieszPosMeasure ν₂).comap cantorToUnitIntervalIncl := by
          ext s hs
          simp only [FunLike.coe_add, Pi.add_apply,
            measurableEmbedding_cantorIncl.comap_apply]
          have h1 := congrArg (fun μ : Measure unitInterval ↦ μ (cantorToUnitIntervalIncl '' s))
            hmeas
          simpa only [FunLike.coe_add, Pi.add_apply] using h1
        have hint := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hcomap
        rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
          integral_add_measure (continuousMap_integrable f _)
            (continuousMap_integrable f _)] at hint
        rw [add_apply]
        simp only [measureDiffToDual_apply]
        linarith
      map_smul' := fun c ν ↦ by
        ext f
        simp only [RingHom.id_apply, measureDiffToDual_apply, smul_apply, smul_eq_mul]
        rcases le_total 0 c with hc | hc
        · let cNN : ℝ≥0 := ⟨c, hc⟩
          have hmeas := rieszMeasure_smul_nnreal_eq cNN ν
          have hcnn : (cNN : ℝ) = c := rfl
          rw [hcnn] at hmeas
          have hcomap : (rieszPosMeasure (c • ν)).comap cantorToUnitIntervalIncl +
              cNN • (rieszNegMeasure ν).comap cantorToUnitIntervalIncl =
              (rieszNegMeasure (c • ν)).comap cantorToUnitIntervalIncl +
              cNN • (rieszPosMeasure ν).comap cantorToUnitIntervalIncl := by
            ext s hs
            simp only [FunLike.coe_add, smul_apply, Pi.add_apply,
              measurableEmbedding_cantorIncl.comap_apply]
            have h1 := congrArg (fun μ : Measure unitInterval ↦ μ (cantorToUnitIntervalIncl '' s))
              hmeas
            simpa only [FunLike.coe_add, smul_apply, Pi.add_apply] using h1
          have hint := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hcomap
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hint
          change ∫ x, f x ∂(rieszPosMeasure (c • ν)).comap cantorToUnitIntervalIncl -
            ∫ x, f x ∂(rieszNegMeasure (c • ν)).comap cantorToUnitIntervalIncl =
            c * (∫ x, f x ∂(rieszPosMeasure ν).comap cantorToUnitIntervalIncl -
              ∫ x, f x ∂(rieszNegMeasure ν).comap cantorToUnitIntervalIncl)
          simp only [NNReal.smul_def, smul_eq_mul, hcnn] at hint
          linarith
        · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
          let cNN : ℝ≥0 := ⟨-c, hc'⟩
          have hcnn : (cNN : ℝ) = -c := rfl
          have hneg := rieszMeasure_neg_eq ((-c) • ν)
          have hsmul : -((-c) • ν) = c • ν := by
            calc -((-c) • ν) = (-(-c)) • ν := (neg_smul (-c) ν).symm
              _ = c • ν := by rw [neg_neg]
          rw [hsmul] at hneg
          have hpos := rieszMeasure_smul_nnreal_eq cNN ν
          rw [hcnn] at hpos
          have hcomap1 : (rieszPosMeasure (c • ν)).comap cantorToUnitIntervalIncl +
              (rieszPosMeasure ((-c) • ν)).comap cantorToUnitIntervalIncl =
              (rieszNegMeasure (c • ν)).comap cantorToUnitIntervalIncl +
              (rieszNegMeasure ((-c) • ν)).comap cantorToUnitIntervalIncl := by
            ext s hs
            simp only [FunLike.coe_add, Pi.add_apply,
              measurableEmbedding_cantorIncl.comap_apply]
            have h1 := congrArg (fun μ : Measure unitInterval ↦ μ (cantorToUnitIntervalIncl '' s))
              hneg
            simpa only [FunLike.coe_add, Pi.add_apply] using h1
          have hcomap2 : (rieszPosMeasure ((-c) • ν)).comap cantorToUnitIntervalIncl +
              cNN • (rieszNegMeasure ν).comap cantorToUnitIntervalIncl =
              (rieszNegMeasure ((-c) • ν)).comap cantorToUnitIntervalIncl +
              cNN • (rieszPosMeasure ν).comap cantorToUnitIntervalIncl := by
            ext s hs
            simp only [FunLike.coe_add, smul_apply, Pi.add_apply,
              measurableEmbedding_cantorIncl.comap_apply]
            have h1 := congrArg (fun μ : Measure unitInterval ↦ μ (cantorToUnitIntervalIncl '' s))
              hpos
            simpa only [FunLike.coe_add, smul_apply, Pi.add_apply] using h1
          have hint1 := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hcomap1
          have hint2 := congrArg (fun μ : Measure cantorSet ↦ ∫ x, f x ∂μ) hcomap2
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _)
              (continuousMap_integrable f _)] at hint1
          rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
            integral_smul_nnreal_measure, integral_smul_nnreal_measure] at hint2
          simp only [NNReal.smul_def, smul_eq_mul, hcnn] at hint2
          linarith }
    1
    fun ν ↦ by
      rw [one_mul]
      have hp : ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl univ).toReal ≤
          (rieszPosMeasure ν univ).toReal := by
        rw [measurableEmbedding_cantorIncl.comap_apply]
        exact ENNReal.toReal_mono (measure_ne_top _ univ) (measure_mono (subset_univ _))
      have hn : ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl univ).toReal ≤
          (rieszNegMeasure ν univ).toReal := by
        rw [measurableEmbedding_cantorIncl.comap_apply]
        exact ENNReal.toReal_mono (measure_ne_top _ univ) (measure_mono (subset_univ _))
      calc ‖measureDiffToDual ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl)
              ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl)‖
          ≤ ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl univ).toReal +
              ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl univ).toReal :=
            norm_measureDiffToDual_le _ _
        _ ≤ (rieszPosMeasure ν univ).toReal + (rieszNegMeasure ν univ).toReal := add_le_add hp hn
        _ ≤ ‖ν‖ := rieszPos_univ_add_rieszNeg_univ_le ν

private lemma norm_cantorInclDualLeftInv_le : ‖cantorInclDualLeftInv‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ν ↦ ?_
  rw [one_mul]
  have hp : ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl univ).toReal ≤
      (rieszPosMeasure ν univ).toReal := by
    rw [measurableEmbedding_cantorIncl.comap_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ univ) (measure_mono (subset_univ _))
  have hn : ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl univ).toReal ≤
      (rieszNegMeasure ν univ).toReal := by
    rw [measurableEmbedding_cantorIncl.comap_apply]
    exact ENNReal.toReal_mono (measure_ne_top _ univ) (measure_mono (subset_univ _))
  calc ‖measureDiffToDual ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl)
          ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl)‖
      ≤ ((rieszPosMeasure ν).comap cantorToUnitIntervalIncl univ).toReal +
          ((rieszNegMeasure ν).comap cantorToUnitIntervalIncl univ).toReal :=
        norm_measureDiffToDual_le _ _
    _ ≤ (rieszPosMeasure ν univ).toReal + (rieszNegMeasure ν univ).toReal := add_le_add hp hn
    _ ≤ ‖ν‖ := rieszPos_univ_add_rieszNeg_univ_le ν

/-- **Mutual $1$-complementedness, backward direction (`main.tex:227`)**:
$\beta_{C(\Delta)^*}(X^*) \le \beta_{C([0,1])^*}(X^*)$. -/
theorem beta_CCantor_dual_le_beta_CUnitInterval_dual (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X) ≤
      beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) := by
  have hcomp : cantorInclDualLeftInv.comp cantorInclDual =
      ContinuousLinearMap.id ℝ (StrongDual ℝ C(cantorSet, ℝ)) := by
    ext μ f
    let ν := cantorInclDual μ
    have hmeas : rieszPosMeasure ν + (rieszNegMeasure μ).map cantorToUnitIntervalIncl =
        rieszNegMeasure ν + (rieszPosMeasure μ).map cantorToUnitIntervalIncl := by
      refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
      have hν := integral_rieszPos_sub_rieszNeg_cc ν g
      have hμ := integral_rieszPos_sub_rieszNeg μ (g.toContinuousMap.comp cantorToUnitIntervalIncl)
      have hν_eq : ν g.toContinuousMap =
          μ (g.toContinuousMap.comp cantorToUnitIntervalIncl) := rfl
      simp only [ContinuousMap.comp_apply,
        CompactlySupportedContinuousMap.coe_toContinuousMap] at hμ
      rw [integral_add_measure g.integrable g.integrable,
        integral_add_measure g.integrable g.integrable,
        integral_map (f := fun y : unitInterval ↦ g y)
          measurableEmbedding_cantorIncl.measurable.aemeasurable
          g.continuous.aestronglyMeasurable,
        integral_map (f := fun y : unitInterval ↦ g y)
          measurableEmbedding_cantorIncl.measurable.aemeasurable
          g.continuous.aestronglyMeasurable]
      linarith
    have hcomap : (rieszPosMeasure ν).comap cantorToUnitIntervalIncl + rieszNegMeasure μ =
        (rieszNegMeasure ν).comap cantorToUnitIntervalIncl + rieszPosMeasure μ := by
      ext s hs
      simp only [FunLike.coe_add, Pi.add_apply, measurableEmbedding_cantorIncl.comap_apply]
      have h1 := congrArg (fun m : Measure unitInterval ↦ m (cantorToUnitIntervalIncl '' s))
        hmeas
      simp only [FunLike.coe_add, Pi.add_apply] at h1
      rw [Measure.map_apply measurableEmbedding_cantorIncl.measurable
          (measurableEmbedding_cantorIncl.measurableSet_image.mpr hs),
        Measure.map_apply measurableEmbedding_cantorIncl.measurable
          (measurableEmbedding_cantorIncl.measurableSet_image.mpr hs),
        preimage_image_eq _ measurableEmbedding_cantorIncl.injective] at h1
      exact h1
    have hint := congrArg (fun m : Measure cantorSet ↦ ∫ x, f x ∂m) hcomap
    rw [integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _),
      integral_add_measure (continuousMap_integrable f _) (continuousMap_integrable f _)] at hint
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hμf := integral_rieszPos_sub_rieszNeg μ f
    change ∫ x, f x ∂(rieszPosMeasure ν).comap cantorToUnitIntervalIncl -
      ∫ x, f x ∂(rieszNegMeasure ν).comap cantorToUnitIntervalIncl = μ f
    linarith
  refine beta_le_of_one_complemented (X := StrongDual ℝ X)
    cantorInclDual cantorInclDualLeftInv hcomp ?_
  have hnorm2 : ‖cantorInclDual‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun μ ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun g ↦ ?_
    calc ‖cantorInclDual μ g‖
        = ‖μ (precompCLM cantorToUnitIntervalIncl g)‖ := rfl
      _ ≤ ‖μ‖ * ‖precompCLM cantorToUnitIntervalIncl g‖ := μ.le_opNorm _
      _ ≤ ‖μ‖ * (1 * ‖g‖) := mul_le_mul_of_nonneg_left
          ((precompCLM cantorToUnitIntervalIncl).le_opNorm g |>.trans
            (mul_le_mul_of_nonneg_right (norm_precompCLM_le _) (norm_nonneg g))) (norm_nonneg μ)
      _ = ‖μ‖ * ‖g‖ := by ring
  calc ‖cantorInclDualLeftInv‖ * ‖cantorInclDual‖
      ≤ 1 * 1 := mul_le_mul norm_cantorInclDualLeftInv_le hnorm2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Equality of $\beta$ invariants for $C([0,1])^*$ and $C(\Delta)^*$ (`main.tex:227`)**:
$\beta_{C([0,1])^*}(X^*) = \beta_{C(\Delta)^*}(X^*)$. -/
theorem beta_CUnitInterval_dual_eq_beta_CCantor_dual (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta (StrongDual ℝ C(unitInterval, ℝ)) (StrongDual ℝ X) =
      beta (StrongDual ℝ C(cantorSet, ℝ)) (StrongDual ℝ X) :=
  le_antisymm (beta_CUnitInterval_dual_le_beta_CCantor_dual X)
    (beta_CCantor_dual_le_beta_CUnitInterval_dual X)

end CantorUnitIntervalDual

/-! ### Step 4: $\beta_{L_1([0,1])}(X^*) \le \theta_{C(\Delta)}(X)$ -/

section Step4

/-- **Step 4 (`main.tex:418–420`)**: $\beta_{L_1([0,1])}(X^*) \le \theta_{C(\Delta)}(X)$, combining
Equation (1.1) (`beta_dual_le_theta`), `beta_CUnitInterval_dual_le_beta_CCantor_dual`, and Step 2
(`beta_L1_le_beta_CUnitInterval_dual`). -/
theorem beta_L1_le_theta_CCantor (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    beta L1UnitInterval (StrongDual ℝ X) ≤ theta C(cantorSet, ℝ) X :=
  ((beta_L1_le_beta_CUnitInterval_dual X).trans
    (beta_CUnitInterval_dual_le_beta_CCantor_dual X)).trans beta_dual_le_theta

end Step4

end Papers.arxiv_2108_03057
