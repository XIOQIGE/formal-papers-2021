module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.ShellDisintegration

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# `[Nontrivial]` Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)`

Constructive non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` for the measure
classes, unit regular simplices, and global / `$d_\infty$`-local minimizer predicates defined in
`Defs` and `ShellDisintegration`.

## Main declarations

* `Papers.arxiv_2107_11718.isCentered_sphericalShell_one_fin_two`,
  `Papers.arxiv_2107_11718.not_isCentered_dirac_single_fin_two`,
  `Papers.arxiv_2107_11718.not_hasCompactSupportMeasure_geometricDirac_fin_two`,
  `Papers.arxiv_2107_11718.exists_isCentered_not_hasFiniteAlphaMomentCentered_two_fin_two`,
  `Papers.arxiv_2107_11718.equilateralTriangleFinTwo`,
  `Papers.arxiv_2107_11718.isUnitSimplexUniform_equilateralTriangleFinTwo`,
  `Papers.arxiv_2107_11718.isGlobalMinimizer_powerKernel_two_dirac_zero_fin_two`,
  `Papers.arxiv_2107_11718.not_isWInftyLocalMinimizer_powerKernel_two_twoPoint_fin_two`.

## Source correspondence

* Non-vacuity and sharpness checks on `EuclideanSpace ℝ (Fin 2)` for definitions from
  `main.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

private lemma integral_eq_zero_of_map_neg {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hneg : μ.map (fun x ↦ -x) = μ) : ∫ x, x ∂μ = 0 := by
  have h : ∫ x, x ∂(μ.map (fun x : EuclideanSpace ℝ (Fin n) ↦ -x)) = ∫ x, -x ∂μ :=
    integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
  rw [hneg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x, x ∂μ = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Section 6: `[Nontrivial]` Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma single_zero_fin_two_ne_zero : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 :=
  fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
private lemma norm_single_zero_fin_two :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
theorem isCentered_sphericalShell_one_fin_two : IsCentered (sphericalShell 2 1) :=
  isCentered_sphericalShell 2 1
theorem not_isCentered_dirac_single_fin_two :
    ¬ IsCentered (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := fun h ↦ by
  have hz := h.integral_eq_zero; simp only [integral_dirac] at hz
  exact single_zero_fin_two_ne_zero hz
theorem hasCompactSupportMeasure_sphericalShell_one_fin_two :
    HasCompactSupportMeasure (sphericalShell 2 1) := hasCompactSupportMeasure_sphericalShell 2 1

theorem not_hasCompactSupportMeasure_geometricDirac_fin_two :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ ¬ HasCompactSupportMeasure μ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) • Measure.dirac ((k : ℝ) • e₀)
  have hmass : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hsum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
      simpa [pow_succ', mul_comm, one_div] using hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hmass⟩; refine ⟨μ, inferInstance, fun hc ↦ ?_⟩
  obtain ⟨R, _, hR⟩ := hc.exists_support_subset_closedBall; obtain ⟨k, hk⟩ := exists_nat_gt R
  have hmem : (k : ℝ) • e₀ ∈ μ.support := by
    rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
    refine (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1))).trans_le
      (le_trans ?_ (measure_mono hVU))
    rw [Measure.sum_apply _ hVopen.measurableSet]; refine le_trans ?_ (le_tsum _ k)
    simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hVopen.measurableSet,
      Set.indicator_of_mem hVx]
  have hnorm := mem_closedBall_zero_iff.mp (hR hmem)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), norm_single_zero_fin_two,
    mul_one] at hnorm
  linarith

theorem isSphericallySymmetric_sphericalShell_one_fin_two :
    IsSphericallySymmetric (sphericalShell 2 1) := isSphericallySymmetric_sphericalShell 2 1
theorem not_isSphericallySymmetric_dirac_single_fin_two :
    ¬ IsSphericallySymmetric (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h; have hneg := h.map_neg_eq_self; rw [Measure.map_dirac' measurable_neg] at hneg
  have heq : -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    by_contra hne
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦
      ν {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) hneg
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at h1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp at h0; linarith

theorem hasFiniteAlphaMomentCentered_sphericalShell_one_fin_two (α : ℝ) :
    HasFiniteAlphaMomentCentered α (sphericalShell 2 1) :=
  (hasCompactSupportMeasure_sphericalShell 2 1).hasFiniteAlphaMomentCentered α
    (isCentered_sphericalShell 2 1)
theorem not_hasFiniteAlphaMomentCentered_dirac_single_fin_two (α : ℝ) :
    ¬ HasFiniteAlphaMomentCentered α (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
  fun h ↦ not_isCentered_dirac_single_fin_two h.isCentered

theorem exists_isCentered_not_hasFiniteAlphaMomentCentered_two_fin_two :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsCentered μ ∧ ¬ HasFiniteAlphaMomentCentered 2 μ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (2 : ℝ) ^ k • e₀
  let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    Measure.sum fun k : ℕ ↦ w k • (Measure.dirac (x k) + Measure.dirac (-x k))
  have hw2 (k : ℕ) : w k * 2 = ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hmass : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two, hw2]
    have hsum := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (3 / 4 : ℝ)
    norm_num at hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hmass⟩
  have hnorm_x (k : ℕ) : ‖x k‖ = (2 : ℝ) ^ k := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) k),
      norm_single_zero_fin_two, mul_one]
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) μ := by
    refine ⟨continuous_norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ norm_nonneg z), lintegral_sum_measure]
    have hterm (k : ℕ) :
        ∫⁻ z, ENNReal.ofReal ‖z‖ ∂(w k • (Measure.dirac (x k) + Measure.dirac (-x k))) =
          ENNReal.ofReal ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by
      rw [lintegral_smul_measure, lintegral_add_measure,
        lintegral_dirac' _ continuous_norm.measurable.ennreal_ofReal,
        lintegral_dirac' _ continuous_norm.measurable.ennreal_ofReal, norm_neg, hnorm_x k,
        smul_eq_mul, ← two_mul, ← mul_assoc, hw2 k, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_assoc, ← mul_pow]; norm_num
    simp_rw [hterm]
    have hsum := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 4 : ℝ)
    norm_num at hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable]
    exact ENNReal.ofReal_lt_top
  have hneg_map : μ.map (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) = μ := by
    dsimp [μ]; rw [Measure.map_sum measurable_neg.aemeasurable]; congr 1; ext k s hs
    rw [Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg,
      Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  refine ⟨μ, isCentered_iff.mpr ⟨inferInstance, hint_norm, integral_eq_zero_of_map_neg hneg_map⟩,
    fun h2 ↦ ?_⟩
  have hfin := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' ENNReal.ofReal_ne_top 0 μ).mp
    h2.hasFiniteMoment
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hfin
  refine hfin ?_; rw [lintegral_sum_measure]
  have hterm (k : ℕ) : ∫⁻ z, edist (0 : EuclideanSpace ℝ (Fin 2)) z ^ (2 : ℝ)
      ∂(w k • (Measure.dirac (x k) + Measure.dirac (-x k))) = ENNReal.ofReal (3 / 4 : ℝ) := by
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
        edist (0 : EuclideanSpace ℝ (Fin 2)) z ^ (2 : ℝ) := measurable_edist_right.pow_const 2
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ hm,
      lintegral_dirac' _ hm, edist_dist, dist_zero_left, edist_dist, dist_zero_left, norm_neg,
      hnorm_x k, smul_eq_mul, ← two_mul, ← mul_assoc, hw2 k, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (pow_nonneg (by norm_num) k) 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← pow_mul, mul_comm k 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc, ← mul_pow]; norm_num
  simp_rw [hterm]; exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

/-- Canonical centered unit regular `2`-simplex in `EuclideanSpace ℝ (Fin 2)`. -/
def equilateralTriangleFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![-1 / 2, -√3 / 6]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, -√3 / 6]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, √3 / 3]

private lemma equilateralTriangleFinTwo_dist (i j : Fin 3) (hij : i ≠ j) :
    ‖equilateralTriangleFinTwo i - equilateralTriangleFinTwo j‖ = 1 := by
  have hsq : ∀ a b : Fin 3, a < b →
      ‖equilateralTriangleFinTwo a - equilateralTriangleFinTwo b‖ ^ 2 = 1 := fun a b hab ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp_all only [Fin.reduceFinMk, Fin.isValue, Fin.reduceLT,
      equilateralTriangleFinTwo, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    · ring
    · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show (-1 / 2 - 0 : ℝ) ^ 2 + (-√3 / 6 - √3 / 3) ^ 2 = 1 / 4 + 1 / 4 * √3 ^ 2 by ring]
    · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show (1 / 2 - 0 : ℝ) ^ 2 + (-√3 / 6 - √3 / 3) ^ 2 = 1 / 4 + 1 / 4 * √3 ^ 2 by ring]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hsq i j hlt
  · exact absurd rfl hij
  · rw [norm_sub_rev]; exact hsq j i hgt
private lemma equilateralTriangleFinTwo_sum : ∑ i, equilateralTriangleFinTwo i = 0 := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_three, equilateralTriangleFinTwo] <;> ring

theorem isUnitRegularSimplexSet_equilateralTriangleFinTwo :
    IsUnitRegularSimplexSet (convexHull ℝ (Set.range equilateralTriangleFinTwo)) :=
  isUnitRegularSimplexSet_iff.mpr ⟨equilateralTriangleFinTwo, equilateralTriangleFinTwo_dist, rfl⟩

theorem not_isUnitRegularSimplexSet_singleton_fin_two :
    ¬ IsUnitRegularSimplexSet ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isUnitRegularSimplexSet_iff]; rintro ⟨x, hx, hK⟩
  have hpt (i : Fin 3) : x i = 0 := Set.mem_singleton_iff.mp
    (hK.symm.subset (subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩))
  have hdist := hx 0 1 (by decide); rw [hpt 0, hpt 1, sub_zero, norm_zero] at hdist
  exact zero_ne_one hdist

theorem isUnitSimplexUniform_equilateralTriangleFinTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), IsUnitSimplexUniform μ ∧ IsCentered μ := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((2 + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin 3, Measure.dirac (equilateralTriangleFinTwo i)
  have hu : IsUnitSimplexUniform μ :=
    isUnitSimplexUniform_iff.mpr ⟨equilateralTriangleFinTwo, equilateralTriangleFinTwo_dist, rfl⟩
  have := hu.isProbabilityMeasure; have hc := hu.hasCompactSupportMeasure
  have hzero : ∫ z, z ∂μ = 0 := by
    dsimp [μ]; rw [integral_smul_measure, Fin.sum_univ_three,
      integral_add_measure ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp)))
        (integrable_dirac (by simp)),
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    have hsm : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) := stronglyMeasurable_id
    simp only [integral_dirac' _ _ hsm]; rw [← Fin.sum_univ_three, equilateralTriangleFinTwo_sum,
      smul_zero]
  exact ⟨μ, hu, isCentered_iff.mpr ⟨inferInstance, hc.integrable_norm, hzero⟩⟩

theorem not_isUnitSimplexUniform_dirac_zero_fin_two :
    ¬ IsUnitSimplexUniform (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isUnitSimplexUniform_iff]; rintro ⟨x, hx, hμ⟩
  have hpt (i : Fin 3) : x i = 0 := by
    by_contra hne; have h0 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν {x i}) hμ
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [Ne.symm hne]), smul_apply, smul_eq_mul,
      ← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype] at h0
    have hpos : (0 : ℝ≥0∞) < Measure.dirac (x i) {x i} := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl]
      exact zero_lt_one
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp))
      (hpos.trans_le (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun b ↦ Measure.dirac (x b) {x i}) (Finset.mem_univ i))).ne').ne' h0.symm
  have h01 := hx 0 1 (by decide); rw [hpt 0, hpt 1, sub_zero, norm_zero] at h01
  exact zero_ne_one h01

theorem isGlobalMinimizer_powerKernel_two_dirac_zero_fin_two :
    IsGlobalMinimizer (powerKernel (n := 2) 2)
      {ν : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure ν}
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isGlobalMinimizer_iff]; refine ⟨inferInstance, fun ν hν ↦ ?_⟩
  have : IsProbabilityMeasure ν := hν
  rw [interactionEnergy_dirac, powerKernel_zero_arg two_pos, zero_div, EReal.coe_zero,
    interactionEnergy_def]
  simpa using TauCeti.le_interactionEnergy (W := fun z : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ powerKernel 2 (z.1 - z.2)) (μ := ν) (c := 0)
    (.of_forall fun z ↦ powerKernel_nonneg two_pos _)

theorem isWInftyLocalMinimizer_powerKernel_two_dirac_zero_fin_two :
    IsWInftyLocalMinimizer (powerKernel (n := 2) 2)
      {ν : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure ν}
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) :=
  isGlobalMinimizer_powerKernel_two_dirac_zero_fin_two.isWInftyLocalMinimizer

private lemma interactionEnergy_powerKernel_two_twoPoint (v : EuclideanSpace ℝ (Fin 2)) :
    interactionEnergy (powerKernel (n := 2) 2)
      (ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac v) =
      ((‖v‖ ^ 2 / 8 : ℝ) : EReal) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2); let c2 : ℝ≥0∞ := ENNReal.ofReal (1 / 4)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := c • Measure.dirac 0 + c • Measure.dirac v
  have hmul : c * c = c2 := by
    rw [show c = ENNReal.ofReal (1 / 2) from rfl, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [c2]
  have hprod : μ.prod μ = (c2 • Measure.dirac (0, 0) + c2 • Measure.dirac (0, v)) +
      (c2 • Measure.dirac (v, 0) + c2 • Measure.dirac (v, v)) := by
    simp only [μ, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, smul_smul, hmul]
    rw [add_assoc, add_assoc]; congr 1
    rw [← add_assoc, add_comm (c2 • Measure.dirac (v, 0)), add_assoc]
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ powerKernel 2 (z.1 - z.2)
  have hf_sm : StronglyMeasurable f :=
    ((continuous_powerKernel (by norm_num)).comp
      (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have hint_pt (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      Integrable f (c2 • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hint : Integrable f (μ.prod μ) := by
    rw [hprod]; exact ((hint_pt (0, 0)).add_measure (hint_pt (0, v))).add_measure
      ((hint_pt (v, 0)).add_measure (hint_pt (v, v)))
  rw [interactionEnergy_of_integrable hint]
  change ((∫ z, f z ∂(μ.prod μ)) / 2 : ℝ) = ((‖v‖ ^ 2 / 8 : ℝ) : EReal)
  rw [hprod, integral_add_measure ((hint_pt (0, 0)).add_measure (hint_pt (0, v)))
      ((hint_pt (v, 0)).add_measure (hint_pt (v, v))),
    integral_add_measure (hint_pt (0, 0)) (hint_pt (0, v)),
    integral_add_measure (hint_pt (v, 0)) (hint_pt (v, v))]
  simp only [integral_smul_measure, show c2.toReal = 1 / 4 from ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, integral_dirac' _ _ hf_sm]
  simp only [f, sub_zero, zero_sub, sub_self, powerKernel_apply, Real.rpow_two, norm_neg, norm_zero]
  congr 1; ring

theorem not_isWInftyLocalMinimizer_powerKernel_two_twoPoint_fin_two :
    ¬ IsWInftyLocalMinimizer (powerKernel (n := 2) 2)
      {ν : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure ν}
      (ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := c • Measure.dirac 0 + c • Measure.dirac e₀
  rw [isWInftyLocalMinimizer_iff_exists_pos_real]; rintro ⟨_, r, hr, hmin⟩
  let t : ℝ := min (1 / 2) (r / 2); have htpos : 0 < t := lt_min (by norm_num) (half_pos hr)
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    c • Measure.dirac 0 + c • Measure.dirac ((1 - t) • e₀)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    c • Measure.dirac (0, 0) + c • Measure.dirac (e₀, (1 - t) • e₀)
  have hπ : IsCoupling π μ ν := ⟨by
    rw [Measure.fst, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst], by
    rw [Measure.snd, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]⟩
  have hdist : TauCeti.wassersteinEDist ⊤ μ ν < ENNReal.ofReal r := by
    have hle : TauCeti.wassersteinEDist ⊤ μ ν ≤ ENNReal.ofReal t := by
      refine (TauCeti.wassersteinEDist_le hπ ⊤).trans ?_
      rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hnull : π ({((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))),
          (e₀, (1 - t) • e₀)})ᶜ = 0 := by simp [π]
      filter_upwards [mem_ae_iff.mpr hnull] with z hz
      simp only [eNorm_eq_self, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl
      · simp
      · rw [edist_dist, dist_eq_norm,
          show e₀ - (1 - t) • e₀ = t • e₀ by rw [sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg htpos.le, norm_single_zero_fin_two, mul_one]
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      ((min_le_right _ _).trans_lt (half_lt_self hr)))
  have hle_energy := hmin ν hν_prob hdist
  rw [interactionEnergy_powerKernel_two_twoPoint e₀,
    interactionEnergy_powerKernel_two_twoPoint ((1 - t) • e₀), norm_single_zero_fin_two,
    one_pow, norm_smul, Real.norm_of_nonneg (by linarith [min_le_left (1 / 2) (r / 2)] : 0 ≤ 1 - t),
    norm_single_zero_fin_two, mul_one, EReal.coe_le_coe_iff] at hle_energy
  nlinarith [min_le_left (1 / 2) (r / 2)]
theorem not_isGlobalMinimizer_powerKernel_two_twoPoint_fin_two :
    ¬ IsGlobalMinimizer (powerKernel (n := 2) 2)
      {ν : Measure (EuclideanSpace ℝ (Fin 2)) | IsProbabilityMeasure ν}
      (ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
  fun h ↦ not_isWInftyLocalMinimizer_powerKernel_two_twoPoint_fin_two h.isWInftyLocalMinimizer
end Witnesses

end Papers.arxiv_2107_11718
