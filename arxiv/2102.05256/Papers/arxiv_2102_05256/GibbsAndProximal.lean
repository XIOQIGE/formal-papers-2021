module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe, "Proximal
   Decoding for LDPC-coded Massive MIMO Channels", arXiv:2102.05256 (v1),
   https://arxiv.org/abs/2102.05256. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05256.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gibbs Code-Prior Limit, Proximal Operator Bridge, and Box Projection

Analytic foundations for Sections 3.1–3.3 of Wadayama and Takabe's proximal decoding framework
(`arXiv:2102.05256v1`), proved using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.05256».integrable_exp_neg_mul_codeConstraintPoly`,
  `Papers.«arxiv-2102.05256».gibbsPartition_codeConstraintPoly_pos`,
  `Papers.«arxiv-2102.05256».isProbabilityMeasure_gibbsMeasure_codeConstraintPoly`,
  `Papers.«arxiv-2102.05256».tendsto_integral_gibbsMeasure_codeConstraintPoly`:
  integrability and positivity of the Gibbs partition function for `exp (-γ h(x))` (`γ > 0`),
  probability normalization of the Gibbs prior, and weak convergence to the uniform Dirac mixture
  over `bipolarCode H` as `γ → ∞` (Sec. 3.1, Eq. 5).
- `Papers.«arxiv-2102.05256».mem_moreauYosidaResolvent_one_iff_isMinOn`,
  `Papers.«arxiv-2102.05256».proximalMap_coe_one_isMinOn`,
  `Papers.«arxiv-2102.05256».exists_isMinOn_codeConstraintPoly_add_half_norm_sq`,
  `Papers.«arxiv-2102.05256».proximalMap_codeConstraintPoly_isMinOn`,
  `Papers.«arxiv-2102.05256».proximalMap_codeConstraintPoly_eq_self_of_mem`:
  bridge between `TauCeti.moreauYosidaResolvent` / `TauCeti.proximalMap` at parameter `1` and
  global `argmin` of `f(x) + ‖x - v‖^2 / 2`, plus coercivity-based attainment for `γ h`
  (Sec. 3.2, Eq. 7).
- `Papers.«arxiv-2102.05256».hypercubeBox_nonempty`, `convex_hypercubeBox`,
  `isClosed_hypercubeBox`, `isComplete_hypercubeBox`, `isCompact_hypercubeBox`,
  `bipolarCode_subset_hypercubeBox`, `boxProj_mem`, `boxProj_eq_self`, `boxProj_idem`,
  `inner_boxProj_sub_le_zero`, `boxProj_eq_hilbertProjection`, `norm_sub_boxProj_le`,
  `isMinOn_dist_boxProj`, `lipschitzWith_one_boxProj`, `continuous_boxProj`:
  convexity, completeness, compactness, variational inequality characterization, equivalence with
  `GameTheory.hilbertProjection`, distance minimization, and nonexpansiveness of `boxProj`
  (Sec. 3.3, Eq. 10).

## Source correspondence

- `arXiv.tex` (`arXiv:2102.05256v1`), Sections 3.1–3.3.

## Formalization notes

None in this module (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2102_05256

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

section GibbsPrior

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

omit [Fintype ρ] in
private lemma continuous_parityProd (H : Matrix ρ ι (ZMod 2)) (i : ρ) :
    Continuous (parityProd H i) := by
  simp_rw [funext (parityProd_def H i)]
  exact continuous_finsetProd _ fun j _ ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) j

private lemma continuous_codeConstraintPoly (H : Matrix ρ ι (ZMod 2)) :
    Continuous (codeConstraintPoly H) := by
  simp_rw [funext (codeConstraintPoly_def H)]
  refine (continuous_finsetSum _ fun j _ ↦ ?_).add (continuous_finsetSum _ fun i _ ↦ ?_)
  · exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).pow 2).sub continuous_const).pow 2
  · exact ((continuous_parityProd H i).sub continuous_const).pow 2

private lemma norm_sq_sub_le_codeConstraintPoly (H : Matrix ρ ι (ZMod 2))
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 - 2 * (Fintype.card ι : ℝ) ≤ codeConstraintPoly H x := by
  rw [codeConstraintPoly_def]
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ j : ι, x j ^ 2 - 2 ≤ (x j ^ 2 - 1) ^ 2 := fun j ↦ by
    nlinarith [sq_nonneg (x j ^ 2 - 3 / 2)]
  have hsum1 : ‖x‖ ^ 2 - 2 * (Fintype.card ι : ℝ) ≤ ∑ j, (x j ^ 2 - 1) ^ 2 := by
    calc ‖x‖ ^ 2 - 2 * (Fintype.card ι : ℝ)
        = ∑ j : ι, (x j ^ 2 - 2) := by
          rw [hnorm_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ j : ι, (x j ^ 2 - 1) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
  have hsum2 : 0 ≤ ∑ i : ρ, (parityProd H i x - 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

omit [Fintype ρ] in
private lemma integrable_exp_neg_mul_norm_sq {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(γ * ‖x‖ ^ 2))) volume := by
  rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  have hprod : Integrable (fun x : ι → ℝ ↦ ∏ j, Real.exp (-γ * x j ^ 2)) volume :=
    Integrable.fintype_prod fun _ : ι ↦ integrable_exp_neg_mul_sq hγ
  refine hprod.congr (.of_forall fun x ↦ ?_)
  simp only [Function.comp_def, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_neg_distrib, neg_mul]

/-- The unnormalized Gibbs density `exp (-γ h(x))` of the code-constraint polynomial is
integrable against Lebesgue volume on `EuclideanSpace ℝ ι` for every `γ > 0`. -/
theorem integrable_exp_neg_mul_codeConstraintPoly (H : Matrix ρ ι (ZMod 2)) {γ : ℝ}
    (hγ : 0 < γ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(γ * codeConstraintPoly H x)))
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-(γ * codeConstraintPoly H x))) volume :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_codeConstraintPoly H)).neg).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_norm_sq (ι := ι) hγ).const_mul
      (Real.exp (2 * γ * (Fintype.card ι : ℝ)))).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  linarith [mul_le_mul_of_nonneg_left (norm_sq_sub_le_codeConstraintPoly H x) hγ.le]

/-- For every `γ > 0`, the Gibbs partition function of `codeConstraintPoly H` is strictly
positive. -/
theorem gibbsPartition_codeConstraintPoly_pos (H : Matrix ρ ι (ZMod 2)) {γ : ℝ} (hγ : 0 < γ) :
    0 < MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H) :=
  MeasureTheory.gibbsPartition_pos (integrable_exp_neg_mul_codeConstraintPoly H hγ)

/-- For every `γ > 0`, the Gibbs prior `gibbsMeasure volume γ (codeConstraintPoly H)` is a
probability measure on `EuclideanSpace ℝ ι`. -/
theorem isProbabilityMeasure_gibbsMeasure_codeConstraintPoly (H : Matrix ρ ι (ZMod 2))
    {γ : ℝ} (hγ : 0 < γ) :
    IsProbabilityMeasure (MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)) :=
  MeasureTheory.isProbabilityMeasure_gibbsMeasure
    (integrable_exp_neg_mul_codeConstraintPoly H hγ)

omit [Fintype ρ] in
private def hadamardFlip {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι}
    (hc : c ∈ bipolarCode H) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun j ↦ c j * x j)
  invFun x := WithLp.toLp 2 (fun j ↦ c j * x j)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' r x := by ext j; simp [mul_left_comm]
  left_inv x := by
    ext j
    have hcj : c j ^ 2 = 1 := sq_eq_one_of_mem_bipolarCode hc j
    change c j * (c j * x j) = x j
    calc c j * (c j * x j) = c j ^ 2 * x j := by ring
      _ = x j := by rw [hcj, one_mul]
  right_inv x := by
    ext j
    have hcj : c j ^ 2 = 1 := sq_eq_one_of_mem_bipolarCode hc j
    change c j * (c j * x j) = x j
    calc c j * (c j * x j) = c j ^ 2 * x j := by ring
      _ = x j := by rw [hcj, one_mul]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj : c j ^ 2 = 1 := sq_eq_one_of_mem_bipolarCode hc j
    simp only [Real.norm_eq_abs, sq_abs]
    calc (c j * x j) ^ 2 = c j ^ 2 * x j ^ 2 := by ring
      _ = x j ^ 2 := by rw [hcj, one_mul]

omit [Fintype ρ] in
private lemma hadamardFlip_apply {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι}
    (hc : c ∈ bipolarCode H) (x : EuclideanSpace ℝ ι) :
    hadamardFlip hc x = WithLp.toLp 2 (fun j ↦ c j * x j) := rfl

private lemma integral_ball_hadamardFlip {H : Matrix ρ ι (ZMod 2)} {c : EuclideanSpace ℝ ι}
    (hc : c ∈ bipolarCode H) (γ r : ℝ) :
    ∫ x in Metric.ball c r, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume =
      ∫ x in Metric.ball (WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) r,
        Real.exp (-(γ * codeConstraintPoly H x)) ∂volume := by
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  let T := hadamardFlip hc
  have hT_ones : T ones = c := by
    ext j
    change (hadamardFlip hc ones) j = c j
    rw [hadamardFlip_apply]
    simp [ones]
  have hpre : T ⁻¹' Metric.ball c r = Metric.ball ones r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, ← hT_ones, T.isometry.dist_eq]
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have heq := hmp.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun y ↦ Real.exp (-(γ * codeConstraintPoly H y))) (Metric.ball c r)
  rw [hpre] at heq
  rw [← heq]
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  change Real.exp (-(γ * codeConstraintPoly H (hadamardFlip hc x))) = _
  rw [hadamardFlip_apply, codeConstraintPoly_hadamard_eq hc]

omit [Fintype ρ] in
private lemma two_le_dist_of_mem_bipolarCode {H : Matrix ρ ι (ZMod 2)}
    {c₁ c₂ : EuclideanSpace ℝ ι} (hc₁ : c₁ ∈ bipolarCode H) (hc₂ : c₂ ∈ bipolarCode H)
    (hne : c₁ ≠ c₂) : 2 ≤ dist c₁ c₂ := by
  have hex : ∃ j : ι, c₁ j ≠ c₂ j := by
    by_contra! h
    exact hne (by ext j; exact h j)
  obtain ⟨j, hj⟩ := hex
  have h1 : c₁ j = 1 ∨ c₁ j = -1 := sq_eq_one_iff.1 (sq_eq_one_of_mem_bipolarCode hc₁ j)
  have h2 : c₂ j = 1 ∨ c₂ j = -1 := sq_eq_one_iff.1 (sq_eq_one_of_mem_bipolarCode hc₂ j)
  have hcoord : |c₁ j - c₂ j| = 2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hj
    · norm_num [h1, h2]
    · norm_num [h1, h2]
    · exact absurd (h1.trans h2.symm) hj
  rw [dist_eq_norm, ← hcoord]
  exact PiLp.norm_apply_le (c₁ - c₂) j

private lemma gibbsMeasure_codeConstraintPoly_real (H : Matrix ρ ι (ZMod 2)) {γ : ℝ}
    (hγ : 0 < γ) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    (MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)).real s =
      (∫ x in s, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume) /
        MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H) := by
  have hint := (integrable_exp_neg_mul_codeConstraintPoly H hγ).div_const
    (MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H))
  have hpos := gibbsPartition_codeConstraintPoly_pos H hγ
  have hnonneg : ∀ x, 0 ≤ Real.exp (-(γ * codeConstraintPoly H x)) /
      MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H) := fun _ ↦
    div_nonneg (Real.exp_pos _).le hpos.le
  rw [measureReal_def, MeasureTheory.gibbsMeasure_apply' volume γ (codeConstraintPoly H) hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg), integral_div]

private lemma tail_bound_codeConstraintPoly (H : Matrix ρ ι (ZMod 2)) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∉ ⋃ c ∈ (finite_bipolarCode H).toFinset, Metric.ball c r,
      δ ≤ codeConstraintPoly H x := by
  let F := (finite_bipolarCode H).toFinset
  let U : Set (EuclideanSpace ℝ ι) := ⋃ c ∈ F, Metric.ball c r
  let R : ℝ := Real.sqrt (2 * (Fintype.card ι : ℝ) + 1)
  let S : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R \ U
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hS_compact : IsCompact S := (isCompact_closedBall 0 R).diff hU_open
  have h_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ ι) R,
      1 ≤ codeConstraintPoly H x := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hsq : R ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith [norm_sq_sub_le_codeConstraintPoly H x]
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    have hx_ball : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := fun hmem ↦ by
      have : x ∈ S := ⟨hmem, hx⟩
      rw [hS_empty] at this
      exact this
    exact h_out x hx_ball
  · obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
      hS_compact.exists_isMinOn hS_ne (continuous_codeConstraintPoly H).continuousOn
    have hx₀_pos : 0 < codeConstraintPoly H x₀ := by
      refine lt_of_le_of_ne (codeConstraintPoly_nonneg H x₀) fun heq ↦ ?_
      have hx₀_mem : x₀ ∈ F := (finite_bipolarCode H).mem_toFinset.2
        ((codeConstraintPoly_eq_zero_iff H x₀).1 heq.symm)
      exact hx₀S.2 (Set.mem_biUnion hx₀_mem (Metric.mem_ball_self hr))
    refine ⟨min 1 (codeConstraintPoly H x₀), lt_min one_pos hx₀_pos, fun x hx ↦ ?_⟩
    by_cases hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    · exact (min_le_right _ _).trans (hx₀_min ⟨hmem, hx⟩)
    · exact (min_le_left _ _).trans (h_out x hmem)

private lemma tendsto_prob_compl_codeConstraintPoly (H : Matrix ρ ι (ZMod 2)) {r : ℝ}
    (hr : 0 < r) :
    Tendsto (fun γ : ℝ ↦
        (MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)).real
          (⋃ c ∈ (finite_bipolarCode H).toFinset, Metric.ball c r)ᶜ)
      atTop (nhds 0) := by
  let F := (finite_bipolarCode H).toFinset
  let U : Set (EuclideanSpace ℝ ι) := ⋃ c ∈ F, Metric.ball c r
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  have hU_meas : MeasurableSet U := (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  obtain ⟨δ, hδ, hδ_le⟩ := tail_bound_codeConstraintPoly H hr
  have hcont_ones : ContinuousAt (codeConstraintPoly H) ones :=
    (continuous_codeConstraintPoly H).continuousAt
  have hones_zero : codeConstraintPoly H ones = 0 :=
    (codeConstraintPoly_eq_zero_iff H ones).2 (ones_mem_bipolarCode H)
  obtain ⟨r₁, hr₁, hr₁_le⟩ :=
    Metric.continuousAt_iff.1 hcont_ones (δ / 2) (half_pos hδ)
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball ones r₁) :=
    Metric.measure_ball_pos volume ones hr₁
  have hball_lt_top : (volume : Measure (EuclideanSpace ℝ ι)) (Metric.ball ones r₁) < ⊤ :=
    measure_ball_lt_top
  set v₁ : ℝ := (volume : Measure (EuclideanSpace ℝ ι)).real (Metric.ball ones r₁)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  set Z₁ : ℝ := MeasureTheory.gibbsPartition volume 1 (codeConstraintPoly H)
  have hZ₁_int := integrable_exp_neg_mul_codeConstraintPoly H one_pos
  have hbound : ∀ γ ≥ (1 : ℝ),
      (MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)).real Uᶜ ≤
        (Z₁ / v₁) * Real.exp δ * Real.exp (-(γ * (δ / 2))) := by
    intro γ hγ1
    have hγ : 0 < γ := lt_of_lt_of_le one_pos hγ1
    have hZγ_int := integrable_exp_neg_mul_codeConstraintPoly H hγ
    rw [gibbsMeasure_codeConstraintPoly_real H hγ hU_meas.compl]
    have hnum_le : ∫ x in Uᶜ, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume ≤
        Real.exp (-((γ - 1) * δ)) * Z₁ := by
      calc ∫ x in Uᶜ, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume
          ≤ ∫ x in Uᶜ, Real.exp (-((γ - 1) * δ)) *
              Real.exp (-(1 * codeConstraintPoly H x)) ∂volume := by
            refine setIntegral_mono_on hZγ_int.integrableOn
              (hZ₁_int.const_mul _).integrableOn hU_meas.compl fun x hx ↦ ?_
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have hle := hδ_le x hx
            nlinarith
        _ = Real.exp (-((γ - 1) * δ)) *
              ∫ x in Uᶜ, Real.exp (-(1 * codeConstraintPoly H x)) ∂volume :=
            integral_const_mul _ _
        _ ≤ Real.exp (-((γ - 1) * δ)) * Z₁ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact setIntegral_le_integral hZ₁_int (.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hden_ge : Real.exp (-(γ * (δ / 2))) * v₁ ≤
        MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H) := by
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ ι ↦ Real.exp (-(γ * (δ / 2))))
          (Metric.ball ones r₁) volume :=
        integrableOn_const hball_lt_top.ne
      calc Real.exp (-(γ * (δ / 2))) * v₁
          = ∫ _ in Metric.ball ones r₁, Real.exp (-(γ * (δ / 2))) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball ones r₁, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume := by
            refine setIntegral_mono_on hconst_int hZγ_int.integrableOn
              measurableSet_ball fun x hx ↦ Real.exp_le_exp.2 ?_
            have hdist := hr₁_le (Metric.mem_ball.1 hx)
            rw [Real.dist_eq, hones_zero, sub_zero] at hdist
            have hle : codeConstraintPoly H x ≤ δ / 2 := (le_abs_self _).trans hdist.le
            exact neg_le_neg (mul_le_mul_of_nonneg_left hle hγ.le)
        _ ≤ MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H) := by
            rw [MeasureTheory.gibbsPartition_def]
            exact setIntegral_le_integral hZγ_int (.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hnum_nonneg : 0 ≤ Real.exp (-((γ - 1) * δ)) * Z₁ :=
      mul_nonneg (Real.exp_pos _).le MeasureTheory.gibbsPartition_nonneg
    have hden_pos : 0 < Real.exp (-(γ * (δ / 2))) * v₁ := mul_pos (Real.exp_pos _) hv₁
    calc (∫ x in Uᶜ, Real.exp (-(γ * codeConstraintPoly H x)) ∂volume) /
          MeasureTheory.gibbsPartition volume γ (codeConstraintPoly H)
        ≤ (Real.exp (-((γ - 1) * δ)) * Z₁) / (Real.exp (-(γ * (δ / 2))) * v₁) :=
          div_le_div₀ hnum_nonneg hnum_le hden_pos hden_ge
      _ = (Z₁ / v₁) * (Real.exp (-((γ - 1) * δ)) / Real.exp (-(γ * (δ / 2)))) := by ring
      _ = (Z₁ / v₁) * Real.exp δ * Real.exp (-(γ * (δ / 2))) := by
          rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hlim_rhs : Tendsto (fun γ : ℝ ↦ (Z₁ / v₁) * Real.exp δ * Real.exp (-(γ * (δ / 2))))
      atTop (nhds 0) := by
    have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-(γ * (δ / 2)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atBot_iff.2 (tendsto_id.atTop_mul_const (half_pos hδ)))
    simpa using hexp.const_mul ((Z₁ / v₁) * Real.exp δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · refine (eventually_ge_atTop (1 : ℝ)).mono fun γ _ ↦ measureReal_nonneg
  · exact (eventually_ge_atTop (1 : ℝ)).mono hbound

/-- **Weak concentration of the Gibbs code prior (`γ → ∞`, Sec. 3.1, Eq. 5)**: for any
bounded continuous test function `φ`, the expectation of `φ` against
`MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)` converges to the uniform average
over all codewords in `bipolarCode H`. -/
theorem tendsto_integral_gibbsMeasure_codeConstraintPoly (H : Matrix ρ ι (ZMod 2))
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) (hbd : ∃ M, ∀ x, |φ x| ≤ M) :
    Tendsto
      (fun γ : ℝ ↦
        ∫ x, φ x ∂(MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)))
      atTop
      (nhds (((finite_bipolarCode H).toFinset.card : ℝ)⁻¹ *
        ∑ c ∈ (finite_bipolarCode H).toFinset, φ c)) := by
  let F := (finite_bipolarCode H).toFinset
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
  have hones_mem : ones ∈ F := (finite_bipolarCode H).mem_toFinset.2 (ones_mem_bipolarCode H)
  have hF_ne : F.Nonempty := ⟨ones, hones_mem⟩
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.2 hF_ne.card_pos
  obtain ⟨M₀, hM₀⟩ := hbd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_bd : ∀ x, |φ x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  set L : ℝ := (F.card : ℝ)⁻¹ * ∑ c ∈ F, φ c
  have hL_abs : |L| ≤ M := by
    have hsum : |∑ c ∈ F, φ c| ≤ (F.card : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun c _ ↦ hM_bd c).trans_eq (by simp [nsmul_eq_mul]))
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hF_pos.le)]
    calc (F.card : ℝ)⁻¹ * |∑ c ∈ F, φ c|
        ≤ (F.card : ℝ)⁻¹ * ((F.card : ℝ) * M) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M := inv_mul_cancel_left₀ hF_pos.ne' M
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrad : ∀ c : EuclideanSpace ℝ ι,
      ∃ r > 0, ∀ x ∈ Metric.ball c r, |φ x - φ c| ≤ ε / 3 := fun c ↦ by
    obtain ⟨rc, hrc, hcont⟩ := Metric.continuousAt_iff.1 hφ.continuousAt (ε / 3) (by positivity)
    exact ⟨rc, hrc, fun x hx ↦ (hcont hx).le⟩
  choose r_fun hr_pos hr_bd using hrad
  set r : ℝ := min (1 / 2) (F.inf' hF_ne r_fun)
  have hr : 0 < r := lt_min (by norm_num) ((Finset.lt_inf'_iff hF_ne).2 fun c _ ↦ hr_pos c)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le : ∀ c ∈ F, r ≤ r_fun c := fun c hc ↦ (min_le_right _ _).trans (Finset.inf'_le _ hc)
  let U : Set (EuclideanSpace ℝ ι) := ⋃ c ∈ F, Metric.ball c r
  have hU_meas : MeasurableSet U := (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  have hdisj : Set.PairwiseDisjoint (F : Set (EuclideanSpace ℝ ι)) (fun c ↦ Metric.ball c r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    have h2 : 2 ≤ dist c₁ c₂ := two_le_dist_of_mem_bipolarCode
      ((finite_bipolarCode H).mem_toFinset.1 hc₁) ((finite_bipolarCode H).mem_toFinset.1 hc₂) hne
    linarith
  have htail := Metric.tendsto_atTop.1 (tendsto_prob_compl_codeConstraintPoly H hr)
    (ε / (6 * M)) (by positivity)
  obtain ⟨γ₀, hγ₀⟩ := htail
  refine ⟨max γ₀ 1, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos ((le_max_right γ₀ 1).trans hγ)
  have hγ_tail : (MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)).real Uᶜ <
      ε / (6 * M) := by
    have hraw := hγ₀ γ ((le_max_left γ₀ 1).trans hγ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hraw
    exact hraw
  let μ := MeasureTheory.gibbsMeasure volume γ (codeConstraintPoly H)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gibbsMeasure_codeConstraintPoly H hγ_pos
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ.aestronglyMeasurable M (.of_forall fun x ↦ by simpa using hM_bd x)
  have hball_eq : ∀ c ∈ F, μ.real (Metric.ball c r) = μ.real (Metric.ball ones r) := fun c hc ↦ by
    rw [gibbsMeasure_codeConstraintPoly_real H hγ_pos measurableSet_ball,
      gibbsMeasure_codeConstraintPoly_real H hγ_pos measurableSet_ball,
      integral_ball_hadamardFlip ((finite_bipolarCode H).mem_toFinset.1 hc)]
  have hU_real : μ.real U = (F.card : ℝ) * μ.real (Metric.ball ones r) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball),
      Finset.sum_congr rfl hball_eq, Finset.sum_const, nsmul_eq_mul]
  have hU_compl : μ.real Uᶜ = 1 - μ.real U := by
    rw [measureReal_compl hU_meas, probReal_univ]
  have hp_val : μ.real (Metric.ball ones r) = (F.card : ℝ)⁻¹ * (1 - μ.real Uᶜ) := by
    have h1 : (F.card : ℝ) * μ.real (Metric.ball ones r) = 1 - μ.real Uᶜ := by linarith
    rw [← h1, inv_mul_cancel_left₀ hF_pos.ne']
  have hsum_balls : ∑ c ∈ F, μ.real (Metric.ball c r) * φ c = L - μ.real Uᶜ * L := by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [hball_eq c hc], ← Finset.mul_sum, hp_val]
    dsimp only [L]
    ring
  have hsplit : ∫ x, φ x ∂μ = (∑ c ∈ F, ∫ x in Metric.ball c r, φ x ∂μ) + ∫ x in Uᶜ, φ x ∂μ := by
    rw [← integral_add_compl hU_meas hφ_int,
      integral_biUnion_finset F (fun _ _ ↦ measurableSet_ball) hdisj
        (fun _ _ ↦ hφ_int.integrableOn)]
  have hball_diff : ∑ c ∈ F, ∫ x in Metric.ball c r, φ x ∂μ - L =
      (∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ) - μ.real Uᶜ * L := by
    have hterm : ∀ c ∈ F,
        ∫ x in Metric.ball c r, φ x ∂μ =
          (∫ x in Metric.ball c r, (φ x - φ c) ∂μ) + μ.real (Metric.ball c r) * φ c := by
      intro c _
      have h1 : ∫ x in Metric.ball c r, (φ x - φ c) ∂μ =
          ∫ x in Metric.ball c r, φ x ∂μ - μ.real (Metric.ball c r) * φ c := by
        rw [integral_sub hφ_int.integrableOn (integrableOn_const (measure_ne_top μ _)),
          setIntegral_const, smul_eq_mul]
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_balls]
    ring
  have herr_balls : ‖∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ‖ ≤ ε / 3 := by
    calc ‖∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ‖
        ≤ ∑ c ∈ F, ‖∫ x in Metric.ball c r, (φ x - φ c) ∂μ‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ F, (ε / 3) * μ.real (Metric.ball c r) := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hx' : x ∈ Metric.ball c (r_fun c) := Metric.ball_subset_ball (hr_le c hc) hx
          simpa [Real.norm_eq_abs] using hr_bd c x hx'
      _ = (ε / 3) * ∑ c ∈ F, μ.real (Metric.ball c r) := by rw [← Finset.mul_sum]
      _ = (ε / 3) * μ.real U := by
          rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
      _ ≤ (ε / 3) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle := measureReal_mono (μ := μ) (Set.subset_univ U)
          rwa [probReal_univ] at hle
      _ = ε / 3 := mul_one _
  have herr_tail : ‖∫ x in Uᶜ, φ x ∂μ‖ ≤ M * μ.real Uᶜ := by
    refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) ?_
    exact .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM_bd x
  have herr_L : |μ.real Uᶜ * L| ≤ M * μ.real Uᶜ := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right hL_abs measureReal_nonneg
  have hdiff : ∫ x, φ x ∂μ - L =
      (∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ) +
        (∫ x in Uᶜ, φ x ∂μ) - μ.real Uᶜ * L := by
    rw [hsplit]
    linarith
  rw [Real.dist_eq, hdiff]
  have htri : |((∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ) + (∫ x in Uᶜ, φ x ∂μ)) -
        μ.real Uᶜ * L| ≤
      ε / 3 + 2 * M * μ.real Uᶜ := by
    have h1 := abs_sub ((∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ) + ∫ x in Uᶜ, φ x ∂μ)
      (μ.real Uᶜ * L)
    have h2 := abs_add_le (∑ c ∈ F, ∫ x in Metric.ball c r, (φ x - φ c) ∂μ) (∫ x in Uᶜ, φ x ∂μ)
    simp only [Real.norm_eq_abs] at herr_balls herr_tail
    linarith
  have htail_eps : 2 * M * μ.real Uᶜ < ε / 3 := by
    calc 2 * M * μ.real Uᶜ
        < 2 * M * (ε / (6 * M)) := mul_lt_mul_of_pos_left hγ_tail (by positivity)
      _ = ε / 3 := by field_simp [hM_pos.ne']; ring
  linarith

end GibbsPrior

section ProximalBridge

/-- Characterization of `TauCeti.moreauYosidaResolvent` at step parameter `1` for any real-valued
function `f : E → ℝ` in terms of global minimization of `f(x) + ‖x - v‖^2 / 2` (Sec. 3.2,
Eq. 7). -/
theorem mem_moreauYosidaResolvent_one_iff_isMinOn {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (v p : E) :
    p ∈ TauCeti.moreauYosidaResolvent (fun x ↦ (f x : EReal)) 1 v ↔
      IsMinOn (fun x ↦ f x + ‖x - v‖ ^ 2 / 2) Set.univ p := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hcoe (w : E) :
      ((f w : EReal) + (edist v w ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞)) =
        ((f w + ‖w - v‖ ^ 2 / 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_comm, dist_eq_norm,
      NNReal.coe_one, mul_one, ← EReal.coe_add]
  rw [hcoe p, hcoe z, EReal.coe_le_coe_iff]

/-- Whenever `f(x) + ‖x - v‖^2 / 2` attains a global minimum, `TauCeti.proximalMap` at step `1`
selects a global minimizer (Sec. 3.2, Eq. 7). -/
theorem proximalMap_coe_one_isMinOn {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {v : E}
    (hex : ∃ p, IsMinOn (fun x ↦ f x + ‖x - v‖ ^ 2 / 2) Set.univ p) :
    IsMinOn (fun x ↦ f x + ‖x - v‖ ^ 2 / 2) Set.univ
      (TauCeti.proximalMap (fun x ↦ (f x : EReal)) 1 v) := by
  obtain ⟨p, hp⟩ := hex
  have hne : (TauCeti.moreauYosidaResolvent (fun x ↦ (f x : EReal)) 1 v).Nonempty :=
    ⟨p, (mem_moreauYosidaResolvent_one_iff_isMinOn f v p).2 hp⟩
  exact (mem_moreauYosidaResolvent_one_iff_isMinOn f v _).1
    (TauCeti.proximalMap_mem_of_nonempty hne)

/-- For `γ ≥ 0`, the proximal objective `x ↦ γ * codeConstraintPoly H x + ‖x - v‖^2 / 2` attains
its global minimum on `EuclideanSpace ℝ ι`. -/
theorem exists_isMinOn_codeConstraintPoly_add_half_norm_sq {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {γ : ℝ} (hγ : 0 ≤ γ) (v : EuclideanSpace ℝ ι) :
    ∃ p, IsMinOn (fun x ↦ γ * codeConstraintPoly H x + ‖x - v‖ ^ 2 / 2) Set.univ p := by
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ γ * codeConstraintPoly H x + ‖x - v‖ ^ 2 / 2
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_codeConstraintPoly H)).add
      (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)
  have hg0_nonneg : 0 ≤ g 0 :=
    add_nonneg (mul_nonneg hγ (codeConstraintPoly_nonneg H 0)) (by positivity)
  let R : ℝ := ‖v‖ + Real.sqrt (2 * g 0) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self hR_nonneg
  obtain ⟨p, hp_mem, hp_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMinOn
      ⟨0, h0_mem⟩ hg_cont.continuousOn
  refine ⟨p, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
  · exact hp_min hx
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hsub_gt : Real.sqrt (2 * g 0) < ‖x - v‖ := by
      have htri : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - v) v
      linarith
    have hsq_gt : 2 * g 0 < ‖x - v‖ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hsub_gt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hpoly : 0 ≤ γ * codeConstraintPoly H x := mul_nonneg hγ (codeConstraintPoly_nonneg H x)
    have hdiv : g 0 < ‖x - v‖ ^ 2 / 2 := by linarith
    calc g p ≤ g 0 := hp_min h0_mem
      _ ≤ ‖x - v‖ ^ 2 / 2 := hdiv.le
      _ ≤ g x := le_add_of_nonneg_left hpoly

/-- `TauCeti.proximalMap` at parameter `1` of `γ * codeConstraintPoly H` attains the global
minimizer defining `prox_{γ h}(v)` in Eq. (7) for every `γ ≥ 0`. -/
theorem proximalMap_codeConstraintPoly_isMinOn {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {γ : ℝ} (hγ : 0 ≤ γ) (v : EuclideanSpace ℝ ι) :
    IsMinOn (fun x ↦ γ * codeConstraintPoly H x + ‖x - v‖ ^ 2 / 2) Set.univ
      (TauCeti.proximalMap (fun x ↦ ((γ * codeConstraintPoly H x : ℝ) : EReal)) 1 v) :=
  proximalMap_coe_one_isMinOn (exists_isMinOn_codeConstraintPoly_add_half_norm_sq H hγ v)

/-- Every codeword `c ∈ bipolarCode H` is a fixed point of the exact proximal operator
`TauCeti.proximalMap` of `γ * codeConstraintPoly H` for `γ ≥ 0`. -/
theorem proximalMap_codeConstraintPoly_eq_self_of_mem {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) {γ : ℝ} (hγ : 0 ≤ γ) {c : EuclideanSpace ℝ ι}
    (hc : c ∈ bipolarCode H) :
    TauCeti.proximalMap (fun x ↦ ((γ * codeConstraintPoly H x : ℝ) : EReal)) 1 c = c := by
  have hmin := proximalMap_codeConstraintPoly_isMinOn H hγ c
  set p := TauCeti.proximalMap (fun x ↦ ((γ * codeConstraintPoly H x : ℝ) : EReal)) 1 c
  have hle : γ * codeConstraintPoly H p + ‖p - c‖ ^ 2 / 2 ≤
      γ * codeConstraintPoly H c + ‖c - c‖ ^ 2 / 2 := hmin (Set.mem_univ c)
  have hc0 : codeConstraintPoly H c = 0 := (codeConstraintPoly_eq_zero_iff H c).2 hc
  have hp_nonneg : 0 ≤ γ * codeConstraintPoly H p := mul_nonneg hγ (codeConstraintPoly_nonneg H p)
  rw [hc0, mul_zero, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero] at hle
  have hnorm0 : ‖p - c‖ = 0 := by nlinarith [norm_nonneg (p - c)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end ProximalBridge

section BoxProjection

/-- For `0 ≤ η`, the hypercube box `B_η = [-η, η]^n` is nonempty (containing `0`). -/
theorem hypercubeBox_nonempty {ι : Type*} {η : ℝ} (hη : 0 ≤ η) :
    (hypercubeBox ι η).Nonempty :=
  ⟨0, mem_hypercubeBox_iff.2 fun _ ↦ ⟨neg_nonpos.2 hη, hη⟩⟩

/-- The hypercube box `B_η = [-η, η]^n` is convex in `EuclideanSpace ℝ ι`. -/
theorem convex_hypercubeBox (ι : Type*) (η : ℝ) : Convex ℝ (hypercubeBox ι η) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hypercubeBox_iff] at hx hy ⊢
  intro j
  have hxj := hx j
  have hyj := hy j
  change -η ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ η
  constructor
  · calc -η = a * (-η) + b * (-η) := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x j + b * y j :=
        add_le_add (mul_le_mul_of_nonneg_left hxj.1 ha) (mul_le_mul_of_nonneg_left hyj.1 hb)
  · calc a * x j + b * y j ≤ a * η + b * η :=
        add_le_add (mul_le_mul_of_nonneg_left hxj.2 ha) (mul_le_mul_of_nonneg_left hyj.2 hb)
      _ = η := by rw [← add_mul, hab, one_mul]

/-- The hypercube box `B_η = [-η, η]^n` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_hypercubeBox (ι : Type*) (η : ℝ) : IsClosed (hypercubeBox ι η) := by
  have heq : hypercubeBox ι η =
      ⋂ j : ι, (fun x : EuclideanSpace ℝ ι ↦ x j) ⁻¹' Set.Icc (-η) η := by
    ext x
    simp [hypercubeBox_def]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)

/-- The hypercube box `B_η = [-η, η]^n` is complete in `EuclideanSpace ℝ ι`. -/
theorem isComplete_hypercubeBox (ι : Type*) (η : ℝ) :
    IsComplete (hypercubeBox ι η) :=
  (isClosed_hypercubeBox ι η).isComplete

/-- The hypercube box `B_η = [-η, η]^n` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_hypercubeBox (ι : Type*) (η : ℝ) : IsCompact (hypercubeBox ι η) := by
  have heq : hypercubeBox ι η =
      WithLp.toLp 2 '' (Set.univ.pi fun _ : ι ↦ Set.Icc (-η) η) := by
    ext x
    simp only [mem_hypercubeBox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ ↦ ℝ))

/-- For `1 ≤ η`, the bipolar code `C(H)` is contained in the hypercube box `B_η`. -/
theorem bipolarCode_subset_hypercubeBox {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {η : ℝ} (hη : 1 ≤ η) : bipolarCode H ⊆ hypercubeBox ι η := by
  intro x hx
  rw [mem_hypercubeBox_iff]
  intro j
  rcases sq_eq_one_iff.1 (sq_eq_one_of_mem_bipolarCode hx j) with hj | hj <;>
    rw [hj] <;> exact ⟨by linarith, by linarith⟩

/-- The box projection `boxProj η hη x` always belongs to `hypercubeBox ι η`. -/
theorem boxProj_mem {ι : Type*} (η : ℝ) (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι) :
    boxProj η hη x ∈ hypercubeBox ι η := by
  rw [mem_hypercubeBox_iff]
  intro j
  rw [boxProj_apply]
  exact (Set.projIcc (-η) η (neg_le_self hη) (x j)).2

/-- `boxProj η hη` fixes every point already in `hypercubeBox ι η`. -/
theorem boxProj_eq_self {ι : Type*} {η : ℝ} (hη : 0 ≤ η) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ hypercubeBox ι η) : boxProj η hη x = x := by
  ext j
  rw [boxProj_apply, Set.projIcc_of_mem _ (mem_hypercubeBox_iff.1 hx j)]

/-- Idempotence of the box projection `boxProj η hη`. -/
@[simp]
theorem boxProj_idem {ι : Type*} (η : ℝ) (hη : 0 ≤ η) (x : EuclideanSpace ℝ ι) :
    boxProj η hη (boxProj η hη x) = boxProj η hη x :=
  boxProj_eq_self hη (boxProj_mem η hη x)

/-- Variational inequality characterization of `boxProj η hη`: for all `y ∈ B_η`,
`⟪x - boxProj η hη x, y - boxProj η hη x⟫ ≤ 0`. -/
theorem inner_boxProj_sub_le_zero {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ ι) :
    ∀ y ∈ hypercubeBox ι η, inner ℝ (x - boxProj η hη x) (y - boxProj η hη x) ≤ 0 := by
  intro y hy
  rw [mem_hypercubeBox_iff] at hy
  simp only [PiLp.inner_apply, PiLp.sub_apply, boxProj_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hyj := hy j
  rcases le_total (x j) (-η) with hxlo | hxlo
  · rw [Set.projIcc_of_le_left _ hxlo]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases le_total η (x j) with hxhi | hxhi
    · rw [Set.projIcc_of_right_le _ hxhi]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rw [Set.projIcc_of_mem _ ⟨hxlo, hxhi⟩]
      simp

/-- The coordinatewise box projection `boxProj η hη` coincides with the Hilbert metric projection
`GameTheory.hilbertProjection` onto `hypercubeBox ι η` (Sec. 3.3, Eq. 10). -/
theorem boxProj_eq_hilbertProjection {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ ι) :
    boxProj η hη x =
      GameTheory.hilbertProjection (hypercubeBox ι η) (hypercubeBox_nonempty hη)
        (isComplete_hypercubeBox ι η) (convex_hypercubeBox ι η) x :=
  (GameTheory.eq_hilbertProjection_iff (hypercubeBox_nonempty hη)
    (isComplete_hypercubeBox ι η) (convex_hypercubeBox ι η)).2
    ⟨boxProj_mem η hη x, inner_boxProj_sub_le_zero hη x⟩

/-- `boxProj η hη x` minimizes the Euclidean distance `‖x - y‖` over `y ∈ hypercubeBox ι η`. -/
theorem norm_sub_boxProj_le {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ ι) :
    ∀ y ∈ hypercubeBox ι η, ‖x - boxProj η hη x‖ ≤ ‖x - y‖ := by
  intro y hy
  set p := boxProj η hη x
  have hinner : 0 ≤ inner ℝ (x - p) (p - y) := by
    have hneg : p - y = -(y - p) := by abel
    rw [hneg, inner_neg_right]
    exact neg_nonneg.2 (inner_boxProj_sub_le_zero hη x y hy)
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsplit : x - y = (x - p) + (p - y) := by abel
    rw [hsplit, norm_add_sq_real]
    nlinarith [sq_nonneg ‖p - y‖]
  nlinarith [norm_nonneg (x - p), norm_nonneg (x - y)]

/-- `boxProj η hη x` is a minimizer of `y ↦ dist x y` on `hypercubeBox ι η`. -/
theorem isMinOn_dist_boxProj {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ ι) :
    IsMinOn (fun y ↦ dist x y) (hypercubeBox ι η) (boxProj η hη x) := by
  intro y hy
  change dist x (boxProj η hη x) ≤ dist x y
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_sub_boxProj_le hη x y hy

/-- The box projection `boxProj η hη` is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_boxProj {ι : Type*} [Fintype ι] (η : ℝ) (hη : 0 ≤ η) :
    LipschitzWith 1 (boxProj (ι := ι) η hη) := by
  simpa only [funext (boxProj_eq_hilbertProjection hη)] using
    GameTheory.lipschitzWith_one_hilbertProjection (hypercubeBox ι η) (hypercubeBox_nonempty hη)
      (isComplete_hypercubeBox ι η) (convex_hypercubeBox ι η)

/-- The box projection `boxProj η hη` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_boxProj {ι : Type*} (η : ℝ) (hη : 0 ≤ η) :
    Continuous (boxProj (ι := ι) η hη) := by
  simp_rw [funext (boxProj_def η hη), Set.coe_projIcc]
  refine (PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j))

/-- For `1 ≤ η`, `boxProj η (zero_le_one.trans hη)` fixes every codeword `c ∈ bipolarCode H`. -/
theorem boxProj_eq_self_of_mem_bipolarCode {ρ ι : Type*} [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {η : ℝ} (hη : 1 ≤ η) {c : EuclideanSpace ℝ ι} (hc : c ∈ bipolarCode H) :
    boxProj η (zero_le_one.trans hη) c = c :=
  boxProj_eq_self (zero_le_one.trans hη) (bipolarCode_subset_hypercubeBox hη hc)

/-- Every post-initial iterate of `boxProximalDecodeSeq` stays inside `hypercubeBox ι η`. -/
theorem boxProximalDecodeSeq_succ_mem_hypercubeBox {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (gradL : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (ω γ η : ℝ) (hη : 0 ≤ η) (s₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    boxProximalDecodeSeq H gradL ω γ η hη s₀ (k + 1) ∈ hypercubeBox ι η := by
  rw [boxProximalDecodeSeq_succ]
  exact boxProj_mem η hη _

end BoxProjection

end

end Papers.arxiv_2102_05256
