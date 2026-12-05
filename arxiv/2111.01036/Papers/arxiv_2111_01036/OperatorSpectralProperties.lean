module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2111_01036.KernelSmoothness
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Spectral Properties of Operators on $L^2(0, 1)$

This module formalizes the Section 1 operator-theoretic and spectral properties of the operators
introduced in Hofmann and Mathé (`arXiv:2111.01036`, Section 1): compactness of the Volterra
integration operator $J$ and Sobolev embeddings $\mathcal{E}^{(k)}$ ($k \ge 1$), exact operator
norm $\|B^{(H)}\| = \sqrt{\pi}$ and non-compactness of the Hausdorff moment operator $B^{(H)}$,
and exact norm $\|B^{(M)}\| = 1$, non-compactness, non-closed range, and composite singular-value
bound for multiplication by $m(t) = t^\theta$ ($\theta > 0$).

## Main declarations

- `Papers.«arxiv-2111.01036».isCompactOperator_integrationOp`: compactness of $J$.
- `Papers.«arxiv-2111.01036».isCompactOperator_sobolevEmbeddingOp`: compactness of
  $\mathcal{E}^{(k)}$ ($k \ge 1$).
- `Papers.«arxiv-2111.01036».norm_hausdorffMomentOp_eq_sqrt_pi`: exact norm
  $\|B^{(H)}\| = \sqrt{\pi}$ (Remark 1).
- `Papers.«arxiv-2111.01036».not_isCompactOperator_hausdorffMomentOp`: non-compactness of
  $B^{(H)}$.
- `Papers.«arxiv-2111.01036».norm_multiplicationOp_rpow_eq_one`: exact norm $\|B^{(M)}\| = 1$
  for $m(t) = t^\theta$ ($\theta > 0$, Remark 1).
- `Papers.«arxiv-2111.01036».not_isCompactOperator_multiplicationOp_of_pos_on_Ioo`,
  `Papers.«arxiv-2111.01036».not_isCompactOperator_multiplicationOp_rpow`: non-compactness of
  multiplication operators bounded away from zero on a subinterval and for $m(t) = t^\theta$.
- `Papers.«arxiv-2111.01036».not_isClosed_range_multiplicationOp_rpow`: non-closed range of
  $B^{(M)}$ for $m(t) = t^\theta$ ($\theta > 0$).
- `Papers.«arxiv-2111.01036».singularValue_multiplicationOp_rpow_comp_integrationOp_le`:
  $\sigma_n(B^{(M)} \circ J) \le \sigma_n(J)$ for $m(t) = t^\theta$ (Remark 1).

## Source correspondence

- `HM-arxiv.tex`, Section 1 (`\label{sec:intro}`):
  `\label{eq:J}`, `\label{eq:embk}`, `\label{eq:multioperator}`, `\label{eq:Haus}`, Remark 1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

section MeasureHelpers

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma norm_l2Unit_sq_eq_intervalIntegral (x : L2Unit) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_unit]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma integral_indicator_Ioo_div {a b K : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∫ t, ((Set.Ioo a b).indicator fun _ : ℝ ↦ K / (b - a)) t ∂unitMeasure = K := by
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo a b = Set.Ioo a b :=
    Set.inter_eq_right.2 fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  change ∫ t in Set.Ioo (0 : ℝ) 1, ((Set.Ioo a b).indicator fun _ : ℝ ↦ K / (b - a)) t = K
  rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.2 hab).le, smul_eq_mul]
  field_simp [(sub_pos.2 hab).ne']

private def unitIndicatorFun (a b t : ℝ) : ℝ :=
  (Set.Ioo a b).indicator (fun _ ↦ 1 / Real.sqrt (b - a)) t

private lemma memLp_unitIndicatorFun (a b : ℝ) : MemLp (unitIndicatorFun a b) 2 unitMeasure :=
  (memLp_const (1 / Real.sqrt (b - a))).indicator measurableSet_Ioo.nullMeasurableSet

private def unitIndicatorLp (a b : ℝ) : L2Unit :=
  (memLp_unitIndicatorFun a b).toLp (unitIndicatorFun a b)

private lemma unitIndicatorLp_coeFn_ae (a b : ℝ) :
    ∀ᵐ t ∂unitMeasure, unitIndicatorLp a b t = unitIndicatorFun a b t :=
  (memLp_unitIndicatorFun a b).coeFn_toLp

private lemma norm_unitIndicatorLp {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ‖unitIndicatorLp a b‖ = 1 := by
  have hsq : ‖unitIndicatorLp a b‖ ^ 2 = 1 := by
    rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
      integral_congr_ae ((unitIndicatorLp_coeFn_ae a b).mono fun t ht ↦ congrArg (· ^ 2) ht)]
    have hsq_ind : ∀ t : ℝ,
        (unitIndicatorFun a b t) ^ 2 = ((Set.Ioo a b).indicator fun _ ↦ 1 / (b - a)) t := by
      intro t; by_cases ht : t ∈ Set.Ioo a b
      · simp [unitIndicatorFun, ht, Real.sq_sqrt (sub_pos.2 hab).le]
      · simp [unitIndicatorFun, ht]
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq_ind)]
    exact integral_indicator_Ioo_div ha hb hab
  nlinarith [norm_nonneg (unitIndicatorLp a b)]

private lemma inner_mul_unitIndicatorLp_eq_zero {m : ℝ → ℝ} (hm : MemLp m ⊤ unitMeasure)
    {a₁ b₁ a₂ b₂ : ℝ} (hdisj : Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂)) :
    ⟪multiplicationOp m hm (unitIndicatorLp a₁ b₁),
      multiplicationOp m hm (unitIndicatorLp a₂ b₂)⟫_ℝ = 0 := by
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun t ↦ multiplicationOp m hm (unitIndicatorLp a₁ b₁) t *
        multiplicationOp m hm (unitIndicatorLp a₂ b₂) t) =ᵐ[unitMeasure] fun _ ↦ (0 : ℝ) := by
    filter_upwards [multiplicationOp_coeFn_ae m hm (unitIndicatorLp a₁ b₁),
      multiplicationOp_coeFn_ae m hm (unitIndicatorLp a₂ b₂),
      unitIndicatorLp_coeFn_ae a₁ b₁, unitIndicatorLp_coeFn_ae a₂ b₂] with t hm1 hm2 hu1 hu2
    rw [hm1, hm2, hu1, hu2]
    by_cases h1 : t ∈ Set.Ioo a₁ b₁
    · simp [unitIndicatorFun, Set.disjoint_left.1 hdisj h1]
    · simp [unitIndicatorFun, h1]
  rw [integral_congr_ae hae, integral_zero]

private lemma sq_le_norm_sq_mul_unitIndicatorLp {m : ℝ → ℝ} (hm : MemLp m ⊤ unitMeasure)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (hc : 0 ≤ c)
    (hm_ge : ∀ t ∈ Set.Ioo a b, c ≤ |m t|) :
    c ^ 2 ≤ ‖multiplicationOp m hm (unitIndicatorLp a b)‖ ^ 2 := by
  let x := multiplicationOp m hm (unitIndicatorLp a b)
  rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
    ← integral_indicator_Ioo_div (K := c ^ 2) ha hb hab]
  refine integral_mono_ae
    ((integrable_const (μ := unitMeasure) (c ^ 2 / (b - a))).indicator measurableSet_Ioo)
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)) ?_
  filter_upwards [multiplicationOp_coeFn_ae m hm (unitIndicatorLp a b),
    unitIndicatorLp_coeFn_ae a b] with t hmx hu
  change _ ≤ (multiplicationOp m hm (unitIndicatorLp a b) t) ^ 2
  rw [hmx, hu]
  by_cases ht : t ∈ Set.Ioo a b
  · simp only [Set.indicator_of_mem ht, unitIndicatorFun]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (sub_pos.2 hab).le, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ hc (hm_ge t ht) 2) (sub_pos.2 hab).le
  · simp only [Set.indicator_of_notMem ht]; exact sq_nonneg _

private lemma norm_sq_mul_unitIndicatorLp_le {m : ℝ → ℝ} (hm : MemLp m ⊤ unitMeasure)
    {a b C : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hm_le : ∀ t ∈ Set.Ioo a b, |m t| ≤ C) :
    ‖multiplicationOp m hm (unitIndicatorLp a b)‖ ^ 2 ≤ C ^ 2 := by
  let x := multiplicationOp m hm (unitIndicatorLp a b)
  rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
    ← integral_indicator_Ioo_div (K := C ^ 2) ha hb hab]
  refine integral_mono_ae
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x))
    ((integrable_const (μ := unitMeasure) (C ^ 2 / (b - a))).indicator measurableSet_Ioo) ?_
  filter_upwards [multiplicationOp_coeFn_ae m hm (unitIndicatorLp a b),
    unitIndicatorLp_coeFn_ae a b] with t hmx hu
  change (multiplicationOp m hm (unitIndicatorLp a b) t) ^ 2 ≤ _
  rw [hmx, hu]
  by_cases ht : t ∈ Set.Ioo a b
  · simp only [Set.indicator_of_mem ht, unitIndicatorFun]
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (sub_pos.2 hab).le, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm_le t ht) 2)
      (sub_pos.2 hab).le
  · simp [unitIndicatorFun, ht]

end MeasureHelpers

section CompactOperators

private lemma isCompactOperator_of_tendsto_singularValue_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : E →L[ℝ] F}
    (hT : Tendsto (fun n : ℕ ↦ (T.singularValue n : ℝ)) atTop (𝓝 0)) : IsCompactOperator T := by
  change T ∈ {f : E →L[ℝ] F | IsCompactOperator f}
  rw [← isClosed_setOfPred_isCompactOperator.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hT).2 ε hε).exists
  obtain ⟨R, hR_rank, hR_dist⟩ := T.exists_rank_le_nnnorm_sub_lt (by exact_mod_cast hn :
    T.singularValue n < ⟨ε, hε.le⟩)
  refine ⟨R, ?_, by rw [dist_eq_norm]; exact_mod_cast hR_dist⟩
  have hfin : FiniteDimensional ℝ (LinearMap.range (R : E →ₗ[ℝ] F)) :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hR_rank (Cardinal.natCast_lt_aleph0 (n := n)))
  exact LinearMap.HasFiniteRange.isCompactOperator
    (LinearMap.hasFiniteRange_iff_range.mpr ((Submodule.fg_iff_finiteDimensional _).2 hfin))

/-- Compactness of the Volterra integration operator $J : L^2(0, 1) \to L^2(0, 1)$. -/
theorem isCompactOperator_integrationOp : IsCompactOperator integrationOp := by
  refine isCompactOperator_of_tendsto_singularValue_zero ?_
  simp_rw [singularValue_integrationOp]
  have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
  exact hden.inv_tendsto_atTop.congr fun n ↦ (one_div _).symm

/-- Compactness of the Sobolev embedding $\mathcal{E}^{(k)} : H^k(0, 1) \hookrightarrow L^2(0, 1)$
for every $k \ge 1$. -/
theorem isCompactOperator_sobolevEmbeddingOp {k : ℕ} (hk : 1 ≤ k) :
    IsCompactOperator (sobolevEmbeddingOp k) := by
  refine isCompactOperator_of_tendsto_singularValue_zero ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hbound : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ k / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (k : ℝ) ^ k)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ NNReal.coe_nonneg _) (fun n ↦ ?_)
  refine (singularValue_sobolevEmbeddingOp_le hk (Nat.succ_pos n)).trans ?_
  have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ k :=
    calc (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) ^ (1 : ℕ) := by push_cast; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ k := pow_le_pow_right₀ h1n hk
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

end CompactOperators

section HausdorffMomentNorm

private def hausdorffTestBase (a t : ℝ) : ℝ := (1 - t) ^ (a - 1 / 2)

private lemma intervalIntegrable_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ r) MeasureTheory.volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr
  simpa only [sub_zero, sub_self] using (h.comp_sub_left (1 : ℝ)).symm

private lemma memLp_hausdorffTestBase {a : ℝ} (ha : 0 < a) :
    MemLp (hausdorffTestBase a) 2 unitMeasure := by
  have hmeas : AEStronglyMeasurable (hausdorffTestBase a) unitMeasure :=
    ((measurable_const.sub measurable_id).pow_const (a - 1 / 2)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_one_sub_rpow (by linarith : (-1 : ℝ) < 2 * a - 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  dsimp only [hausdorffTestBase]
  rw [← Real.rpow_natCast ((1 - t) ^ (a - 1 / 2)) 2, ← Real.rpow_mul (by linarith [ht.2])]
  congr 2; ring

private def hausdorffTestBaseLp (a : ℝ) (ha : 0 < a) : L2Unit :=
  (memLp_hausdorffTestBase ha).toLp (hausdorffTestBase a)

private lemma norm_sq_hausdorffTestBaseLp {a : ℝ} (ha : 0 < a) :
    ‖hausdorffTestBaseLp a ha‖ ^ 2 = 1 / (2 * a) := by
  rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun t : ℝ ↦ (hausdorffTestBaseLp a ha t) ^ 2) =ᵐ[unitMeasure]
      fun t : ℝ ↦ (1 - t) ^ (2 * a - 1) := by
    filter_upwards [(memLp_hausdorffTestBase ha).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht hI
    dsimp only [hausdorffTestBaseLp]; rw [ht]; dsimp only [hausdorffTestBase]
    rw [← Real.rpow_natCast ((1 - t) ^ (a - 1 / 2)) 2, ← Real.rpow_mul (by linarith [hI.2])]
    congr 2; ring
  rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * a - 1)) 1]
  simp only [sub_zero, sub_self]
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * a - 1)), Real.zero_rpow (by linarith),
    Real.one_rpow, sub_zero]
  congr 1; ring

private def hausdorffTestParam (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 1))

private lemma hausdorffTestParam_pos (k : ℕ) : 0 < hausdorffTestParam k := by
  dsimp only [hausdorffTestParam]; positivity

private def hausdorffTestLp (k : ℕ) : L2Unit :=
  (1 / Real.sqrt ((k : ℝ) + 1)) •
    hausdorffTestBaseLp (hausdorffTestParam k) (hausdorffTestParam_pos k)

private lemma norm_hausdorffTestLp (k : ℕ) : ‖hausdorffTestLp k‖ = 1 := by
  let x := hausdorffTestBaseLp (hausdorffTestParam k) (hausdorffTestParam_pos k)
  have hbase_sq : ‖x‖ ^ 2 = (k : ℝ) + 1 := by
    dsimp only [x]; rw [norm_sq_hausdorffTestBaseLp]; dsimp only [hausdorffTestParam]; field_simp
  have hbase : ‖x‖ = Real.sqrt ((k : ℝ) + 1) := by
    nlinarith [norm_nonneg x, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
      Real.sqrt_nonneg ((k : ℝ) + 1)]
  dsimp only [hausdorffTestLp]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hbase]
  field_simp [show Real.sqrt ((k : ℝ) + 1) ≠ 0 by positivity]

private def hausdorffMomentIntegral (m : ℕ) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (a - 1 / 2)

private lemma hausdorffMomentOp_hausdorffTestLp (k m : ℕ) :
    hausdorffMomentOp (hausdorffTestLp k) m =
      (1 / Real.sqrt ((k : ℝ) + 1)) * hausdorffMomentIntegral m (hausdorffTestParam k) := by
  dsimp only [hausdorffTestLp]
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hausdorffMomentOp_apply]
  congr 1; dsimp only [hausdorffMomentIntegral]
  rw [intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hausdorffTestBase (hausdorffTestParam_pos k)).coeFn_toLp] with t ht
  exact congrArg (fun x ↦ t ^ m * x) ht

private lemma intervalIntegrable_pow_mul_one_sub_rpow (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ m * (1 - t) ^ (a - 1 / 2)) MeasureTheory.volume 0 1 :=
  (intervalIntegrable_one_sub_rpow (by linarith)).continuousOn_mul (continuous_pow m).continuousOn

private lemma hausdorffMomentIntegral_nonneg (m : ℕ) (a : ℝ) : 0 ≤ hausdorffMomentIntegral m a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ ht ↦
    mul_nonneg (pow_nonneg ht.1 m) (Real.rpow_nonneg (sub_nonneg.2 ht.2) _)

private lemma hausdorffMomentIntegral_zero {a : ℝ} (ha : 0 < a) :
    hausdorffMomentIntegral 0 a = 1 / (a + 1 / 2) := by
  dsimp only [hausdorffMomentIntegral]; simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (a - 1 / 2)) 1]
  simp only [sub_zero, sub_self]
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1 / 2)),
    Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]
  congr 1; ring

private lemma hausdorffMomentIntegral_le_two (m : ℕ) {a : ℝ} (ha : 0 < a) :
    hausdorffMomentIntegral m a ≤ 2 := by
  have hle : hausdorffMomentIntegral m a ≤ hausdorffMomentIntegral 0 a :=
    intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_pow_mul_one_sub_rpow m ha)
      (intervalIntegrable_pow_mul_one_sub_rpow 0 ha) fun t ht ↦ by
      simpa only [pow_zero, one_mul] using
        mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.2 ht.2) _) (pow_le_one₀ ht.1 ht.2)
  rw [hausdorffMomentIntegral_zero ha] at hle
  exact hle.trans ((div_le_iff₀ (by positivity)).2 (by linarith))

private lemma tendsto_hausdorffMomentOp_hausdorffTestLp_coord (m : ℕ) :
    Tendsto (fun k : ℕ ↦ hausdorffMomentOp (hausdorffTestLp k) m) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsqrt) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [hausdorffMomentOp_hausdorffTestLp]
    exact mul_nonneg (by positivity) (hausdorffMomentIntegral_nonneg m _)
  · rw [hausdorffMomentOp_hausdorffTestLp]
    refine (mul_le_mul_of_nonneg_left (hausdorffMomentIntegral_le_two m
      (hausdorffTestParam_pos k)) (by positivity)).trans_eq (by ring)

private lemma hausdorffMomentIntegral_succ (m : ℕ) {a : ℝ} (ha : 0 < a) :
    hausdorffMomentIntegral (m + 1) a =
      (((m : ℝ) + 1) / ((m : ℝ) + 1 + a + 1 / 2)) * hausdorffMomentIntegral m a := by
  let u : ℝ → ℝ := fun t ↦ t ^ (m + 1)
  let u' : ℝ → ℝ := fun t ↦ ((m : ℝ) + 1) * t ^ m
  let v : ℝ → ℝ := fun t ↦ -((1 - t) ^ (a + 1 / 2) / (a + 1 / 2))
  let v' : ℝ → ℝ := fun t ↦ (1 - t) ^ (a - 1 / 2)
  have hzr : (0 : ℝ) ^ (a + 1 / 2) = 0 := Real.zero_rpow (by linarith)
  have hu_cont : ContinuousOn u (Set.uIcc 0 1) := (continuous_pow (m + 1)).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc 0 1) :=
    (((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ a + 1 / 2)).comp
      (continuous_const.sub continuous_id)).div_const _).neg.continuousOn
  have hu_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t :=
    fun t _ ↦ by simpa [u, u'] using hasDerivAt_pow (m + 1) t
  have hv_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := by
    intro t ht; rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    have hrpow := (Real.hasDerivAt_rpow_const (p := a + 1 / 2)
      (Or.inl (sub_pos.2 ht.2).ne')).comp t ((hasDerivAt_id t).const_sub (1 : ℝ))
    refine (hrpow.div_const (a + 1 / 2)).neg.congr_deriv ?_
    dsimp only [v']; rw [show (a + 1 / 2) - 1 = a - 1 / 2 by ring]
    field_simp [show a + 1 / 2 ≠ 0 by linarith]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont
    hu_deriv hv_deriv ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 1 :
      IntervalIntegrable u' MeasureTheory.volume 0 1)
    (intervalIntegrable_one_sub_rpow (by linarith) :
      IntervalIntegrable v' MeasureTheory.volume 0 1)
  have hbdry : u 1 * v 1 - u 0 * v 0 = 0 := by
    dsimp only [u, v]
    rw [sub_self, hzr, zero_div, neg_zero, mul_zero, zero_pow (Nat.succ_ne_zero m), zero_mul,
      sub_zero]
  have hrhs_eq : ∫ t in (0 : ℝ)..1, u' t * v t =
      -(((m : ℝ) + 1) / (a + 1 / 2)) *
        (hausdorffMomentIntegral m a - hausdorffMomentIntegral (m + 1) a) := by
    have hcongr : ∫ t in (0 : ℝ)..1, u' t * v t =
        ∫ t in (0 : ℝ)..1, -(((m : ℝ) + 1) / (a + 1 / 2)) *
          (t ^ m * (1 - t) ^ (a - 1 / 2) - t ^ (m + 1) * (1 - t) ^ (a - 1 / 2)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only [u', v]
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [sub_self, hzr, zero_div, neg_zero, mul_zero, one_pow, one_mul]
      · have hadd : (1 - t) ^ (a + 1 / 2) = (1 - t) * (1 - t) ^ (a - 1 / 2) := by
          calc (1 - t) ^ (a + 1 / 2) = (1 - t) ^ (1 + (a - 1 / 2)) := by congr 1; ring
            _ = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (a - 1 / 2) := Real.rpow_add (sub_pos.2 ht1) _ _
            _ = (1 - t) * (1 - t) ^ (a - 1 / 2) := by rw [Real.rpow_one]
        rw [hadd, pow_succ]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_pow_mul_one_sub_rpow m ha)
        (intervalIntegrable_pow_mul_one_sub_rpow (m + 1) ha)]
    rfl
  change hausdorffMomentIntegral (m + 1) a = _ at hibp
  rw [hbdry, zero_sub, hrhs_eq] at hibp
  field_simp [show a + 1 / 2 ≠ 0 by linarith, show (m : ℝ) + 1 + a + 1 / 2 ≠ 0 by positivity]
    at hibp ⊢
  linarith

private def wallisSeq : ℕ → ℝ
  | 0 => 2
  | m + 1 => wallisSeq m * (((m : ℝ) + 1) / ((m : ℝ) + 3 / 2))

private lemma wallisSeq_pos (m : ℕ) : 0 < wallisSeq m := by
  induction m with
  | zero => dsimp only [wallisSeq]; norm_num
  | succ m ih => dsimp only [wallisSeq]; exact mul_pos ih (by positivity)

private lemma wallisSeq_sq_eq (m : ℕ) :
    wallisSeq m ^ 2 = (4 / (2 * (m : ℝ) + 1)) * Real.Wallis.W m := by
  induction m with
  | zero => simp [wallisSeq, Real.Wallis.W]; norm_num
  | succ m ih => rw [wallisSeq, mul_pow, ih, Real.Wallis.W_succ]; push_cast; field_simp; ring

private lemma tendsto_mul_wallisSeq_sq :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * wallisSeq m ^ 2) atTop (𝓝 Real.pi) := by
  have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) * wallisSeq m ^ 2) =
      fun m : ℕ ↦ (4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) * Real.Wallis.W m := by
    ext m; rw [wallisSeq_sq_eq]; ring
  rw [heq]
  have hratio : Tendsto (fun m : ℕ ↦ 4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) atTop (𝓝 2) := by
    have hrewrite : ∀ᶠ m : ℕ in atTop,
        (4 + 4 / (m : ℝ)) / (2 + 1 / (m : ℝ)) = 4 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm0]
    refine Tendsto.congr' hrewrite ?_
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv4 : Tendsto (fun m : ℕ ↦ (4 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    convert ((tendsto_const_nhds (x := (4 : ℝ))).add hinv4).div
      ((tendsto_const_nhds (x := (2 : ℝ))).add hinv) (by norm_num : (2 : ℝ) + 0 ≠ 0) using 1
    norm_num
  simpa only [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] using
    hratio.mul Real.Wallis.tendsto_W_nhds_pi_div_two

private lemma hausdorffMomentIntegral_eq_wallisSeq_mul (m : ℕ) {a : ℝ} (ha : 0 < a) :
    hausdorffMomentIntegral m a =
      (wallisSeq m / (2 * a + 1)) *
        ∏ r ∈ Finset.range m, (((r : ℝ) + 3 / 2) / ((r : ℝ) + a + 3 / 2)) := by
  induction m with
  | zero =>
    rw [hausdorffMomentIntegral_zero ha, wallisSeq, Finset.prod_range_zero, mul_one]
    field_simp [show a + 1 / 2 ≠ 0 by linarith, show 2 * a + 1 ≠ 0 by linarith]
  | succ m ih =>
    rw [hausdorffMomentIntegral_succ m ha, ih, wallisSeq, Finset.prod_range_succ]
    field_simp [show (m : ℝ) + 3 / 2 ≠ 0 by positivity,
      show (m : ℝ) + 1 + a + 1 / 2 ≠ 0 by positivity,
      show (m : ℝ) + a + 3 / 2 ≠ 0 by positivity]
    ring

private lemma rpow_neg_le_prod_ratio (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (2 * (m : ℝ) + 1) ^ (-a) ≤
      ∏ r ∈ Finset.range m, (((r : ℝ) + 3 / 2) / ((r : ℝ) + a + 3 / 2)) := by
  have hlog_step : ∀ r : ℕ,
      Real.log (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)) ≤
        a * (Real.log (((r + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((r : ℝ) + 1 / 2)) := by
    intro r
    have hlog1 := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2))
    have hlog2 := Real.log_le_sub_one_of_pos
      (by positivity : 0 < ((r : ℝ) + 1 / 2) / ((r : ℝ) + 3 / 2))
    rw [show ((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2) - 1 = a / ((r : ℝ) + 3 / 2) by
      field_simp [show (r : ℝ) + 3 / 2 ≠ 0 by positivity]; ring] at hlog1
    rw [show ((r : ℝ) + 1 / 2) / ((r : ℝ) + 3 / 2) - 1 = -(1 / ((r : ℝ) + 3 / 2)) by
      field_simp [show (r : ℝ) + 3 / 2 ≠ 0 by positivity]; ring,
      Real.log_div (by positivity) (by positivity)] at hlog2
    rw [show ((r + 1 : ℕ) : ℝ) + 1 / 2 = (r : ℝ) + 3 / 2 by push_cast; ring]
    calc Real.log (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2))
        ≤ a * (1 / ((r : ℝ) + 3 / 2)) := by rw [mul_one_div]; exact hlog1
      _ ≤ a * (Real.log ((r : ℝ) + 3 / 2) - Real.log ((r : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hsum_le :
      ∑ r ∈ Finset.range m, Real.log (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)) ≤
        Real.log ((2 * (m : ℝ) + 1) ^ a) := by
    calc ∑ r ∈ Finset.range m, Real.log (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2))
        ≤ ∑ r ∈ Finset.range m,
            a * (Real.log (((r + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((r : ℝ) + 1 / 2)) :=
          Finset.sum_le_sum fun r _ ↦ hlog_step r
      _ = a * (Real.log ((m : ℝ) + 1 / 2) - Real.log ((0 : ℝ) + 1 / 2)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun r ↦ Real.log ((r : ℝ) + 1 / 2)),
            Nat.cast_zero]
      _ = Real.log ((2 * (m : ℝ) + 1) ^ a) := by
          rw [zero_add, ← Real.log_div (by positivity) (by positivity),
            show ((m : ℝ) + 1 / 2) / (1 / 2) = 2 * (m : ℝ) + 1 by ring,
            Real.log_rpow (by positivity)]
  have hprod_pos : 0 < ∏ r ∈ Finset.range m, (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)) :=
    Finset.prod_pos fun r _ ↦ by positivity
  have hlog_prod := Real.log_prod (s := Finset.range m)
    (f := fun r : ℕ ↦ ((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)) fun r _ ↦ by positivity
  have hprod_le :
      ∏ r ∈ Finset.range m, (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)) ≤
        (2 * (m : ℝ) + 1) ^ a := by
    rw [← Real.exp_log hprod_pos, ← Real.exp_log (Real.rpow_pos_of_pos (by positivity) a)]
    exact Real.exp_le_exp.2 (hlog_prod ▸ hsum_le)
  have hinv_eq :
      (∏ r ∈ Finset.range m, (((r : ℝ) + a + 3 / 2) / ((r : ℝ) + 3 / 2)))⁻¹ =
        ∏ r ∈ Finset.range m, (((r : ℝ) + 3 / 2) / ((r : ℝ) + a + 3 / 2)) := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun r _ ↦ inv_div _ _
  rw [Real.rpow_neg (by positivity), ← hinv_eq]
  exact inv_anti₀ hprod_pos hprod_le

private lemma integral_rpow_step_le (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (((m : ℝ) + 1) ^ (-2 * a) - (((m + 1 : ℕ) : ℝ) + 1) ^ (-2 * a)) / (2 * a) ≤
      ((m : ℝ) + 1) ^ (-(1 + 2 * a)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
  have hnot0 : (0 : ℝ) ∉ Set.uIcc ((m : ℝ) + 1) ((m : ℝ) + 2) := by
    rw [Set.uIcc_of_le hle]; intro h0; linarith [h0.1]
  have hmono : ∫ x in ((m : ℝ) + 1)..((m : ℝ) + 2), x ^ (-(1 + 2 * a)) ≤
      ∫ _ in ((m : ℝ) + 1)..((m : ℝ) + 2), ((m : ℝ) + 1) ^ (-(1 + 2 * a)) :=
    intervalIntegral.integral_mono_on hle
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hnot0)) intervalIntegrable_const
      fun _ hx ↦ Real.rpow_le_rpow_of_nonpos hm0 hx.1 (by linarith)
  have hlhs : ∫ x in ((m : ℝ) + 1)..((m : ℝ) + 2), x ^ (-(1 + 2 * a)) =
      (((m : ℝ) + 1) ^ (-2 * a) - (((m + 1 : ℕ) : ℝ) + 1) ^ (-2 * a)) / (2 * a) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩), show -(1 + 2 * a) + 1 = -2 * a by ring,
      show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
    field_simp [ha.ne']; ring
  have hrhs : ∫ _ in ((m : ℝ) + 1)..((m : ℝ) + 2), ((m : ℝ) + 1) ^ (-(1 + 2 * a)) =
      ((m : ℝ) + 1) ^ (-(1 + 2 * a)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

private lemma eventually_le_norm_sq_hausdorffMomentOp_hausdorffTestLp
    {c : ℝ} (hc : c < Real.pi) :
    ∀ᶠ k : ℕ in atTop, c ≤ ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 := by
  by_cases hc0 : c ≤ 0
  · exact Filter.Eventually.of_forall fun k ↦ hc0.trans (sq_nonneg _)
  let c' : ℝ := (c + Real.pi) / 2
  have hc_lt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := by linarith [not_le.1 hc0]
  obtain ⟨M, hM⟩ := ((tendsto_order.1 tendsto_mul_wallisSeq_sq).1 c'
    (by dsimp only [c']; linarith : c' < Real.pi)).exists_forall_of_atTop
  have hlower_k : ∀ k : ℕ,
      (c' / (2 * hausdorffTestParam k + 1) ^ 2 * 2 ^ (-2 * hausdorffTestParam k)) *
          ((M : ℝ) + 1) ^ (-2 * hausdorffTestParam k) ≤
        ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 := by
    intro k
    let a := hausdorffTestParam k
    have ha : 0 < a := hausdorffTestParam_pos k
    let factor : ℝ := c' / (2 * a + 1) ^ 2 * 2 ^ (-2 * a)
    have hfactor_nn : 0 ≤ factor :=
      mul_nonneg (div_nonneg hc'_pos.le (sq_nonneg _)) (by positivity)
    have hfor_L : ∀ L : ℕ,
        factor * (((M : ℝ) + 1) ^ (-2 * a) - (((M + L : ℕ) : ℝ) + 1) ^ (-2 * a)) ≤
          ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 := by
      intro L
      have htel := (Finset.sum_range_sub' (fun j ↦ (((M + j : ℕ) : ℝ) + 1) ^ (-2 * a)) L).symm
      have hsum_int :
          ((M : ℝ) + 1) ^ (-2 * a) - (((M + L : ℕ) : ℝ) + 1) ^ (-2 * a) ≤
            (2 * a) * ∑ j ∈ Finset.range L, (((M + j : ℕ) : ℝ) + 1) ^ (-(1 + 2 * a)) := by
        simp only [add_zero] at htel; rw [htel, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hstep := integral_rpow_step_le (M + j) ha
        rw [div_le_iff₀ (by positivity)] at hstep
        simpa only [mul_comm, Nat.add_assoc] using hstep
      have hterm_le : ∀ j ∈ Finset.range L,
          factor * ((2 * a) * (((M + j : ℕ) : ℝ) + 1) ^ (-(1 + 2 * a))) ≤
            (hausdorffMomentOp (hausdorffTestLp k) (M + j)) ^ 2 := by
        intro j _
        let m : ℕ := M + j
        have hJ_ge : (wallisSeq m / (2 * a + 1)) * (2 * (m : ℝ) + 1) ^ (-a) ≤
            hausdorffMomentIntegral m a := by
          rw [hausdorffMomentIntegral_eq_wallisSeq_mul m ha]
          exact mul_le_mul_of_nonneg_left (rpow_neg_le_prod_ratio m ha)
            (div_nonneg (wallisSeq_pos m).le (by positivity))
        have hJ_sq : (wallisSeq m ^ 2 / (2 * a + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ (-2 * a) ≤
            hausdorffMomentIntegral m a ^ 2 := by
          have hlhs_eq :
              ((wallisSeq m / (2 * a + 1)) * (2 * (m : ℝ) + 1) ^ (-a)) ^ 2 =
                (wallisSeq m ^ 2 / (2 * a + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ (-2 * a) := by
            rw [mul_pow, div_pow, ← Real.rpow_natCast ((2 * (m : ℝ) + 1) ^ (-a)) 2,
              ← Real.rpow_mul (by positivity)]
            congr 2; ring
          exact hlhs_eq ▸ pow_le_pow_left₀
            (mul_nonneg (div_nonneg (wallisSeq_pos m).le (by positivity)) (by positivity)) hJ_ge 2
        have hrpow_mono : (2 * ((m : ℝ) + 1)) ^ (-2 * a) ≤ (2 * (m : ℝ) + 1) ^ (-2 * a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        have hmul_rpow : (2 * ((m : ℝ) + 1)) ^ (-2 * a) =
            2 ^ (-2 * a) * ((m : ℝ) + 1) ^ (-2 * a) := Real.mul_rpow (by norm_num) (by positivity)
        have hadd_exp : ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) ^ (-2 * a) =
            ((m : ℝ) + 1) ^ (-(1 + 2 * a)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
        have hcoeff_le : c' / ((m : ℝ) + 1) ≤ wallisSeq m ^ 2 := by
          rw [div_le_iff₀ (by positivity), mul_comm]; exact (hM m (Nat.le_add_right M j)).le
        have ha_eq : (1 / Real.sqrt ((k : ℝ) + 1)) ^ 2 = 2 * a := by
          dsimp only [a, hausdorffTestParam]
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp
        rw [hausdorffMomentOp_hausdorffTestLp, mul_pow, ha_eq]
        calc factor * ((2 * a) * ((m : ℝ) + 1) ^ (-(1 + 2 * a)))
            = (2 * a) * ((c' / ((m : ℝ) + 1) / (2 * a + 1) ^ 2) *
                (2 ^ (-2 * a) * ((m : ℝ) + 1) ^ (-2 * a))) := by
              dsimp only [factor]; rw [← hadd_exp]; ring
          _ ≤ (2 * a) * ((wallisSeq m ^ 2 / (2 * a + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ (-2 * a)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (div_le_div_of_nonneg_right hcoeff_le (by positivity))
                (hmul_rpow ▸ hrpow_mono) (by positivity) (by positivity)) (by positivity)
          _ ≤ (2 * a) * hausdorffMomentIntegral m a ^ 2 :=
              mul_le_mul_of_nonneg_left hJ_sq (by positivity)
      have hsum_norm : ∑ j ∈ Finset.range L, (hausdorffMomentOp (hausdorffTestLp k) (M + j)) ^ 2 ≤
          ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 := by
        have hsplit : ∑ j ∈ Finset.range L, (hausdorffMomentOp (hausdorffTestLp k) (M + j)) ^ 2 ≤
            ∑ m ∈ Finset.range (M + L), (hausdorffMomentOp (hausdorffTestLp k) m) ^ 2 := by
          rw [Finset.sum_range_add]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine hsplit.trans ?_
        have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (hausdorffMomentOp (hausdorffTestLp k))
        have hmem := lp.memℓp (hausdorffMomentOp (hausdorffTestLp k))
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
        simp_rw [h2, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp hmem
        rw [hlp]; exact hmem.sum_le_tsum (Finset.range (M + L)) fun _ _ ↦ sq_nonneg _
      calc factor * (((M : ℝ) + 1) ^ (-2 * a) - (((M + L : ℕ) : ℝ) + 1) ^ (-2 * a))
          ≤ factor * ((2 * a) * ∑ j ∈ Finset.range L, (((M + j : ℕ) : ℝ) + 1) ^ (-(1 + 2 * a))) :=
            mul_le_mul_of_nonneg_left hsum_int hfactor_nn
        _ = ∑ j ∈ Finset.range L,
              factor * ((2 * a) * (((M + j : ℕ) : ℝ) + 1) ^ (-(1 + 2 * a))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.range L, (hausdorffMomentOp (hausdorffTestLp k) (M + j)) ^ 2 :=
            Finset.sum_le_sum hterm_le
        _ ≤ ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 := hsum_norm
    have htend_L : Tendsto (fun L : ℕ ↦
        factor * (((M : ℝ) + 1) ^ (-2 * a) - (((M + L : ℕ) : ℝ) + 1) ^ (-2 * a)))
        atTop (𝓝 (factor * ((M : ℝ) + 1) ^ (-2 * a))) := by
      have hbase : Tendsto (fun L : ℕ ↦ ((M + L : ℕ) : ℝ) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (M : ℝ)))).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))).congr fun L ↦ by push_cast; ring
      have hpow_L : Tendsto (fun L : ℕ ↦ (((M + L : ℕ) : ℝ) + 1) ^ (-2 * a)) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop (by positivity : 0 < 2 * a)).comp hbase).inv_tendsto_atTop.congr
          fun L ↦ by
            dsimp only [Function.comp_def, Pi.inv_apply]
            rw [← Real.rpow_neg (by positivity), ← neg_mul]
      convert ((tendsto_const_nhds (x := ((M : ℝ) + 1) ^ (-2 * a))).sub hpow_L).const_mul factor
        using 2; ring
    exact le_of_tendsto htend_L (Filter.Eventually.of_forall hfor_L)
  have ha_zero : Tendsto hausdorffTestParam atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
  have htend_k : Tendsto (fun k : ℕ ↦
      (c' / (2 * hausdorffTestParam k + 1) ^ 2 * 2 ^ (-2 * hausdorffTestParam k)) *
        ((M : ℝ) + 1) ^ (-2 * hausdorffTestParam k)) atTop (𝓝 c') := by
    have hden : Tendsto (fun k : ℕ ↦ (2 * hausdorffTestParam k + 1) ^ 2) atTop (𝓝 1) := by
      convert ((ha_zero.const_mul 2).add_const 1).pow 2 using 2; norm_num
    have hneg2 : Tendsto (fun k : ℕ ↦ -2 * hausdorffTestParam k) atTop (𝓝 0) := by
      convert ha_zero.const_mul (-2) using 2; ring
    have hr1 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-2 * hausdorffTestParam k)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto 0).comp hneg2
    have hr2 : Tendsto (fun k : ℕ ↦ ((M : ℝ) + 1) ^ (-2 * hausdorffTestParam k)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        ((Real.continuous_const_rpow (by positivity : ((M : ℝ) + 1) ≠ 0)).tendsto 0).comp hneg2
    convert (((tendsto_const_nhds (x := c')).div hden one_ne_zero).mul hr1).mul hr2 using 2; ring
  filter_upwards [(tendsto_order.1 htend_k).1 c hc_lt] with k hk
  exact hk.le.trans (hlower_k k)

/-- **Exact operator norm of the Hausdorff moment operator** (Remark 1):
$\|B^{(H)}\|_{L^2(0, 1) \to \ell^2} = \sqrt{\pi}$. -/
theorem norm_hausdorffMomentOp_eq_sqrt_pi : ‖hausdorffMomentOp‖ = Real.sqrt Real.pi := by
  refine le_antisymm norm_hausdorffMomentOp_le_sqrt_pi ?_
  rw [Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  by_contra hlt
  push Not at hlt
  let c : ℝ := (‖hausdorffMomentOp‖ ^ 2 + Real.pi) / 2
  have hc_gt : ‖hausdorffMomentOp‖ ^ 2 < c := by dsimp only [c]; linarith
  have hc_lt : c < Real.pi := by dsimp only [c]; linarith
  obtain ⟨k, hk⟩ := (eventually_le_norm_sq_hausdorffMomentOp_hausdorffTestLp hc_lt).exists
  have hle : ‖hausdorffMomentOp (hausdorffTestLp k)‖ ^ 2 ≤ ‖hausdorffMomentOp‖ ^ 2 := by
    have h1 := hausdorffMomentOp.le_opNorm (hausdorffTestLp k)
    rw [norm_hausdorffTestLp, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- Non-compactness of the Hausdorff moment operator
$B^{(H)} : L^2(0, 1) \to \ell^2(\mathbb{N})$. -/
theorem not_isCompactOperator_hausdorffMomentOp : ¬ IsCompactOperator hausdorffMomentOp := by
  intro hcomp
  have hk_compact : IsCompact (closure (hausdorffMomentOp '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (hausdorffMomentOp : L2Unit →ₗ[ℝ] SeqL2) zero_lt_one).1 hcomp
  have hmem : ∀ k : ℕ, hausdorffMomentOp (hausdorffTestLp k) ∈
      closure (hausdorffMomentOp '' Metric.closedBall 0 1) := fun k ↦
    subset_closure ⟨hausdorffTestLp k, by simp [Metric.mem_closedBall, norm_hausdorffTestLp], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hk_compact.isSeqCompact hmem
  have hy_zero : y = 0 := by
    ext m
    rw [lp.coeFn_zero, Pi.zero_apply]
    have heval_tend : Tendsto (fun n : ℕ ↦ hausdorffMomentOp (hausdorffTestLp (φ n)) m)
        atTop (𝓝 (y m)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hφ_tend ⊢
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hφ_tend
      exact lp.norm_apply_le_norm (by norm_num) (hausdorffMomentOp (hausdorffTestLp (φ n)) - y) m
    exact tendsto_nhds_unique heval_tend
      ((tendsto_hausdorffMomentOp_hausdorffTestLp_coord m).comp hφ_mono.tendsto_atTop)
  rw [hy_zero] at hφ_tend
  have hnorm_sq_tend :
      Tendsto (fun n : ℕ ↦ ‖hausdorffMomentOp (hausdorffTestLp (φ n))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using (hφ_tend.norm).pow 2
  have hge_ev : ∀ᶠ n : ℕ in atTop,
      Real.pi / 2 ≤ ‖hausdorffMomentOp (hausdorffTestLp (φ n))‖ ^ 2 :=
    hφ_mono.tendsto_atTop.eventually
      (eventually_le_norm_sq_hausdorffMomentOp_hausdorffTestLp (by linarith [Real.pi_pos]))
  linarith [ge_of_tendsto hnorm_sq_tend hge_ev, Real.pi_pos]

end HausdorffMomentNorm

section MultiplicationOperatorProperties

/-- Exact operator norm $\|B^{(M)}\| = 1$ for $m(t) = t^\theta$ ($\theta > 0$, Remark 1). -/
theorem norm_multiplicationOp_rpow_eq_one {θ : ℝ} (hθ : 0 < θ) :
    ‖multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)‖ = 1 := by
  set T := multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
  refine le_antisymm ?_ ?_
  · refine (norm_multiplicationOp_le (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).trans ?_
    have heLp : eLpNorm (fun t : ℝ ↦ t ^ θ) ⊤ unitMeasure ≤ 1 := by
      refine (eLpNorm_le_of_ae_bound (C := (1 : ℝ))
        (memLp_rpow_top_unit hθ).aestronglyMeasurable ?_).trans_eq (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact Real.rpow_le_one ht.1.le ht.2.le hθ.le
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top heLp
  · by_contra hlt
    push Not at hlt
    let r : ℝ := max (1 / 2) ((1 + ‖T‖) / 2)
    have hr_pos : 0 < r := lt_max_of_lt_left (by norm_num)
    have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
    have hr_gt : ‖T‖ < r := lt_max_of_lt_right (by linarith [norm_nonneg T])
    let a : ℝ := r ^ (1 / θ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hr_pos _
    have ha_lt : a < 1 := Real.rpow_lt_one hr_pos.le hr_lt (by positivity)
    have ha_pow : a ^ θ = r := by
      dsimp only [a]; rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
    have hge : ∀ t ∈ Set.Ioo a 1, r ≤ |t ^ θ| := fun t ht ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (ha_pos.trans ht.1).le _), ← ha_pow]
      exact Real.rpow_le_rpow ha_pos.le ht.1.le hθ.le
    have hsq := sq_le_norm_sq_mul_unitIndicatorLp (memLp_rpow_top_unit hθ)
      ha_pos.le le_rfl ha_lt hr_pos.le hge
    have hnorm : r ≤ ‖T (unitIndicatorLp a 1)‖ := by
      nlinarith [norm_nonneg (T (unitIndicatorLp a 1))]
    have hop : ‖T (unitIndicatorLp a 1)‖ ≤ ‖T‖ := by
      simpa only [norm_unitIndicatorLp ha_pos.le le_rfl ha_lt, mul_one] using
        T.le_opNorm (unitIndicatorLp a 1)
    linarith

/-- Any bounded multiplication operator $B^{(M)}$ bounded away from zero on a subinterval
$(a, b) \subseteq (0, 1)$ is not compact. -/
theorem not_isCompactOperator_multiplicationOp_of_pos_on_Ioo {m : ℝ → ℝ}
    (hm : MemLp m ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (hc : 0 < c)
    (hm_ge : ∀ t ∈ Set.Ioo a b, c ≤ |m t|) :
    ¬ IsCompactOperator (multiplicationOp m hm) := by
  intro hcomp
  let T := multiplicationOp m hm
  let α : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 2)
  let β : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 1)
  have hα_ge : ∀ n : ℕ, 0 ≤ α n := fun n ↦
    add_nonneg ha (div_nonneg (sub_pos.2 hab).le (by positivity))
  have hβ_le_b : ∀ n : ℕ, β n ≤ b := fun n ↦ by
    have hdiv : (b - a) / ((n : ℝ) + 1) ≤ b - a :=
      div_le_self (sub_pos.2 hab).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [β]; linarith
  have hαβ : ∀ n : ℕ, α n < β n := fun n ↦ by
    have hdiv : (b - a) / ((n : ℝ) + 2) < (b - a) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left (sub_pos.2 hab) (by positivity) (by linarith)
    dsimp only [α, β]; gcongr
  have hsub : ∀ n : ℕ, Set.Ioo (α n) (β n) ⊆ Set.Ioo a b := fun n t ht ↦ by
    have h1 : a < α n := by
      dsimp only [α]; linarith [show 0 < (b - a) / ((n : ℝ) + 2) by positivity]
    exact ⟨h1.trans ht.1, ht.2.trans_le (hβ_le_b n)⟩
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (Set.Ioo (α m) (β m)) (Set.Ioo (α n) (β n)) := by
    have hstep : ∀ i j : ℕ, i < j → Disjoint (Set.Ioo (α i) (β i)) (Set.Ioo (α j) (β j)) := by
      intro i j hij; rw [Set.disjoint_left]; intro t hti htj
      have hij' : (j : ℝ) + 1 ≥ (i : ℝ) + 2 := by exact_mod_cast (by omega : j + 1 ≥ i + 2)
      have hβj_le : β j ≤ α i := add_le_add_right
        (div_le_div_of_nonneg_left (sub_pos.2 hab).le
          (by positivity : (0 : ℝ) < (i : ℝ) + 2) hij') a
      linarith [hti.1, htj.2]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hstep i j hlt
    · exact (hstep j i hgt).symm
  let u : ℕ → L2Unit := fun n ↦ unitIndicatorLp (α n) (β n)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦
    norm_unitIndicatorLp (hα_ge n) ((hβ_le_b n).trans hb) (hαβ n)
  have hdist_ge : ∀ i j : ℕ, i ≠ j → c ≤ dist (T (u i)) (T (u j)) := by
    intro i j hij
    have horth : ⟪T (u i), T (u j)⟫_ℝ = 0 := inner_mul_unitIndicatorLp_eq_zero hm (hdisj hij)
    have hsq_eq : ‖T (u i) - T (u j)‖ ^ 2 = ‖T (u i)‖ ^ 2 + ‖T (u j)‖ ^ 2 := by
      rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
    have hi_sq : c ^ 2 ≤ ‖T (u i)‖ ^ 2 :=
      sq_le_norm_sq_mul_unitIndicatorLp hm (hα_ge i) ((hβ_le_b i).trans hb) (hαβ i) hc.le
        fun t ht ↦ hm_ge t (hsub i ht)
    have hdist_sq : c ^ 2 ≤ dist (T (u i)) (T (u j)) ^ 2 := by
      rw [dist_eq_norm, hsq_eq]; linarith [sq_nonneg ‖T (u j)‖]
    nlinarith [dist_nonneg (x := T (u i)) (y := T (u j))]
  have hk_compact : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (T : L2Unit →ₗ[ℝ] L2Unit)
      zero_lt_one).1 hcomp
  have hmem : ∀ n : ℕ, T (u n) ∈ closure (T '' Metric.closedBall 0 1) := fun n ↦
    subset_closure ⟨u n, by simp [Metric.mem_closedBall, hu_norm n], rfl⟩
  obtain ⟨_, _, φ, hφ_mono, hφ_tend⟩ := hk_compact.isSeqCompact hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hφ_tend.cauchySeq c hc
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_def] at hlt
  have hge := hdist_ge (φ N) (φ (N + 1))
    (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
  linarith

/-- Non-compactness of the multiplication operator $B^{(M)}$ with $m(t) = t^\theta$
($\theta > 0$). -/
theorem not_isCompactOperator_multiplicationOp_rpow {θ : ℝ} (hθ : 0 < θ) :
    ¬ IsCompactOperator (multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)) := by
  refine not_isCompactOperator_multiplicationOp_of_pos_on_Ioo (memLp_rpow_top_unit hθ)
    (a := 1 / 2) (b := 1) (c := (1 / 2 : ℝ) ^ θ)
    (by norm_num) le_rfl (by norm_num) (by positivity) fun t ht ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (lt_trans (by norm_num) ht.1).le _)]
  exact Real.rpow_le_rpow (by norm_num) ht.1.le hθ.le

/-- Non-closedness of the range of $B^{(M)}$ for $m(t) = t^\theta$ ($\theta > 0$). -/
theorem not_isClosed_range_multiplicationOp_rpow {θ : ℝ} (hθ : 0 < θ) :
    ¬ IsClosed (Set.range (multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ))) := by
  let T := multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro x hx; apply Lp.ext
    filter_upwards [multiplicationOp_coeFn_ae _ (memLp_rpow_top_unit hθ) x,
      Lp.coeFn_zero ℝ 2 unitMeasure, ae_restrict_mem measurableSet_Ioo] with t hmx h0 htI
    rw [h0]
    have htx : T x t = 0 := by rw [hx]; simpa only [Pi.zero_apply] using h0
    exact (mul_eq_zero.1 (by rw [← hmx, htx])).resolve_left (Real.rpow_pos_of_pos htI.1 θ).ne'
  intro hclosed
  let R : Submodule ℝ L2Unit := LinearMap.range (T : L2Unit →ₗ[ℝ] L2Unit)
  have : CompleteSpace R := (show IsClosed (R : Set L2Unit) from hclosed).completeSpace_coe
  let T' : L2Unit →L[ℝ] R := T.codRestrict R fun z ↦ ⟨z, rfl⟩
  have hT'_inj : LinearMap.ker (T' : L2Unit →ₗ[ℝ] R) = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y hxy ↦ hT_inj (congrArg Subtype.val hxy)
  have hT'_surj : LinearMap.range (T' : L2Unit →ₗ[ℝ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]; rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective T' hT'_inj hT'_surj
  let C : ℝ := ‖(e.symm : R →L[ℝ] L2Unit)‖
  have hcoerc : ∀ z : L2Unit, ‖z‖ ≤ C * ‖T z‖ := fun z ↦ by
    calc ‖z‖ = ‖(e.symm : R →L[ℝ] L2Unit) (T' z)‖ := by
          rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.ofBijective_symm_apply_apply]
      _ ≤ C * ‖T' z‖ := (e.symm : R →L[ℝ] L2Unit).le_opNorm (T' z)
      _ = C * ‖T z‖ := rfl
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop C).exists
  let b : ℝ := 1 / ((N : ℝ) + 2)
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ 1 := by
    dsimp only [b]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let z : L2Unit := unitIndicatorLp 0 b
  have hz_norm : ‖z‖ = 1 := norm_unitIndicatorLp le_rfl hb_le hb_pos
  have hTz_sq : ‖T z‖ ^ 2 ≤ (b ^ θ) ^ 2 := by
    refine norm_sq_mul_unitIndicatorLp_le (memLp_rpow_top_unit hθ)
      le_rfl hb_le hb_pos fun t ht ↦ ?_
    rw [abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact Real.rpow_le_rpow ht.1.le ht.2.le hθ.le
  have hTz_le : ‖T z‖ ≤ b ^ θ := by nlinarith [norm_nonneg (T z), Real.rpow_nonneg hb_pos.le θ]
  have hcontra := hcoerc z; rw [hz_norm] at hcontra
  have hlt1 : C * ‖T z‖ < 1 := calc
    C * ‖T z‖ ≤ C * b ^ θ := mul_le_mul_of_nonneg_left hTz_le (norm_nonneg _)
    _ = C * (((N : ℝ) + 2) ^ θ)⁻¹ := by
        dsimp only [b]; rw [one_div, Real.inv_rpow (by positivity)]
    _ < ((N : ℝ) + 2) ^ θ * (((N : ℝ) + 2) ^ θ)⁻¹ :=
        mul_lt_mul_of_pos_right hN (inv_pos.2 (by positivity))
    _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

/-- **Remark 1**: $\sigma_n(B^{(M)} \circ J) \le \sigma_n(J)$ for $m(t) = t^\theta$
($\theta > 0$). -/
theorem singularValue_multiplicationOp_rpow_comp_integrationOp_le {θ : ℝ} (hθ : 0 < θ)
    (n : ℕ) :
    (((multiplicationOp (fun t : ℝ ↦ t ^ θ)
      (memLp_rpow_top_unit hθ)).comp integrationOp).singularValue n : ℝ) ≤
      (integrationOp.singularValue n : ℝ) :=
  (singularValue_comp_integrationOp_le _ n).trans_eq
    (by rw [norm_multiplicationOp_rpow_eq_one hθ, one_mul])

end MultiplicationOperatorProperties

end Papers.arxiv_2111_01036
