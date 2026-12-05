module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03642.ForwardModel

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete Operator Normalization, PSF Bead Calibration, and Bayesian MAP Derivation

This module formalizes the discrete operator normalization, optical PSF bead-fitting regularity and
attainment, and Bayesian maximum-a-posteriori (MAP) negative log-posterior derivation for
spatially varying light-sheet microscopy under standard Lean axioms:

1. **Discrete forward operator and unit operator-norm normalization**:
   zero-extension `extendVoxelZero` from the finite voxel Hilbert space
   `EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)` to `ℤ → ℤ → ℤ → ℝ`, the bundled continuous
   linear operator `discreteGridLightSheetCLM` representing the discretized light-sheet forward
   sum, discrete PSF mass normalization `normalizeDiscretePSF`, the exact scaling identity
   `discreteGridLightSheetCLM Nx Ny Nz C_tilde l h = (1 / C_tilde) • discreteGridLightSheetCLM
   Nx Ny Nz 1 l h`, and unit operator-norm normalization when the unnormalized operator is nonzero.
2. **PSF bead calibration regularity, compact attainment, and constraint geometry**:
   joint parameter-space continuity of `zernikePSF`, scale-normalized Gaussian integral
   representation and joint continuity of `blurredZernikePSF` on `{σ > 0}`, joint continuity of
   the simulated bead convolution `simulatedBeadImage` and bounded-sensor least-squares objective
   `psfCalibrationObjectiveOn`, existence of optimal calibration parameters on compact regularized
   boxes `[-3, 3]¹⁵ × [σ_min, σ_max]` (`0 < σ_min ≤ σ_max`), and proof that the unregularized
   admissible set `{p | IsAdmissiblePSFParams p.1 p.2}` is neither closed nor bounded (hence not
   compact).
3. **Bayesian MAP negative log-posterior derivation**:
   the Poisson count probability mass function `poissonPMF`, additive-noise Gaussian density
   `gaussianPDF`, Gibbs prior `gibbsPrior`, Bayes posterior `bayesPosterior`, exact negative
   log-posterior expansion, and the Stirling-approximated MAP objective identity separating the
   variational regularisation + mixed-noise fidelity objective `bayesMAPObjective` from additive
   observation constants.

## Main declarations

* `Papers.arxiv_2108_03642.extendVoxelZero`, `Papers.arxiv_2108_03642.normalizeDiscretePSF`,
  `Papers.arxiv_2108_03642.discreteGridLightSheetCLM`,
  `Papers.arxiv_2108_03642.discreteGridLightSheetCLM_eq_smul`,
  `Papers.arxiv_2108_03642.norm_discreteGridLightSheetCLM_eq_one`: discrete voxel-grid forward
  operator and unit operator-norm normalization.
* `Papers.arxiv_2108_03642.continuous_uncurry_zernikePSF`,
  `Papers.arxiv_2108_03642.blurredZernikePSF_eq_rescaled_integral`,
  `Papers.arxiv_2108_03642.continuousOn_blurredZernikePSF_joint`,
  `Papers.arxiv_2108_03642.simulatedBeadImage`,
  `Papers.arxiv_2108_03642.continuousOn_simulatedBeadImage_joint`: joint parameter continuity of
  the Zernike PSF, Gaussian-blurred Zernike PSF, and simulated bead image.
* `Papers.arxiv_2108_03642.psfCalibrationObjectiveOn`,
  `Papers.arxiv_2108_03642.continuousOn_psfCalibrationObjectiveOn`,
  `Papers.arxiv_2108_03642.exists_isMinOn_psfCalibrationObjectiveOn`,
  `Papers.arxiv_2108_03642.not_isCompact_admissiblePSFParams`: least-squares bead calibration
  continuity, compact box attainment, and non-compactness of `{c ∈ [-3, 3]¹⁵, σ > 0}`.
* `Papers.arxiv_2108_03642.poissonPMF`, `Papers.arxiv_2108_03642.gaussianPDF`,
  `Papers.arxiv_2108_03642.gibbsPrior`, `Papers.arxiv_2108_03642.bayesPosterior`,
  `Papers.arxiv_2108_03642.bayesMAPObjective`,
  `Papers.arxiv_2108_03642.neg_log_bayesPosterior_stirling_eq`: Bayesian posterior model and
  Stirling-approximated MAP objective derivation.

## Source correspondence

* `arXiv:2108.03642v1`, Section 2.1 (``): ``,
  discrete PSF unit-sum normalization, and unit operator-norm choice of `\tilde{C}`.
* `arXiv:2108.03642v1`, Section 2.3 (``): ``,
  ``, and constrained least-squares bead calibration problem.
* `arXiv:2108.03642v1`, Section 3.1 (``): `` and
  ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Discrete Forward Operator and Unit Operator-Norm Normalization -/

/-- Zero-extension of a finite `Nx × Ny × Nz` voxel array in
`EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)` to `ℤ → ℤ → ℤ → ℝ` supported on the integer box
`[1, Nx] × [1, Ny] × [1, Nz]`. -/
def extendVoxelZero (Nx Ny Nz : ℕ)
    (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) (i j k : ℤ) : ℝ :=
  if h : (1 ≤ i ∧ i ≤ Nx) ∧ (1 ≤ j ∧ j ≤ Ny) ∧ (1 ≤ k ∧ k ≤ Nz) then
    u (⟨(i - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩, ⟨(k - 1).toNat, by omega⟩)
  else 0

theorem extendVoxelZero_def (Nx Ny Nz : ℕ)
    (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) (i j k : ℤ) :
    extendVoxelZero Nx Ny Nz u i j k =
      if h : (1 ≤ i ∧ i ≤ Nx) ∧ (1 ≤ j ∧ j ≤ Ny) ∧ (1 ≤ k ∧ k ≤ Nz) then
        u (⟨(i - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩, ⟨(k - 1).toNat, by omega⟩)
      else 0 := by rfl

@[simp] theorem extendVoxelZero_of_fin (Nx Ny Nz : ℕ)
    (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) (p : Fin Nx × Fin Ny × Fin Nz) :
    extendVoxelZero Nx Ny Nz u ((p.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) ((p.2.2 : ℤ) + 1) = u p := by
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
  dsimp only
  have hmem : (1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ Nx) ∧
      (1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ Ny) ∧
      (1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ Nz) :=
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [extendVoxelZero_def]
  split_ifs
  exact congrArg u (Prod.ext (by ext; simp) (Prod.ext (by ext; simp) (by ext; simp)))

theorem extendVoxelZero_of_not_mem (Nx Ny Nz : ℕ)
    (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) {i j k : ℤ}
    (h : ¬ ((1 ≤ i ∧ i ≤ Nx) ∧ (1 ≤ j ∧ j ≤ Ny) ∧ (1 ≤ k ∧ k ≤ Nz))) :
    extendVoxelZero Nx Ny Nz u i j k = 0 := by
  rw [extendVoxelZero_def, dite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim]

@[simp] theorem extendVoxelZero_zero (Nx Ny Nz : ℕ) :
    extendVoxelZero Nx Ny Nz 0 = 0 := by
  ext i j k
  rw [extendVoxelZero_def]
  split_ifs <;> simp

theorem extendVoxelZero_add (Nx Ny Nz : ℕ)
    (u v : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) :
    extendVoxelZero Nx Ny Nz (u + v) =
      extendVoxelZero Nx Ny Nz u + extendVoxelZero Nx Ny Nz v := by
  ext i j k
  simp only [extendVoxelZero_def, Pi.add_apply]
  split_ifs <;> simp

theorem extendVoxelZero_smul (Nx Ny Nz : ℕ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)) :
    extendVoxelZero Nx Ny Nz (c • u) = c • extendVoxelZero Nx Ny Nz u := by
  ext i j k
  simp only [extendVoxelZero_def, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_zero]

/-- Sum of a discrete three-dimensional array `h` over the voxel grid
`[1, Nx] × [1, Ny] × [1, Nz]`. -/
def discreteGridSum (Nx Ny Nz : ℕ) (h : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (1 : ℤ) Nx, ∑ j ∈ Finset.Icc (1 : ℤ) Ny,
    ∑ k ∈ Finset.Icc (1 : ℤ) Nz, h i j k

theorem discreteGridSum_def (Nx Ny Nz : ℕ) (h : ℤ → ℤ → ℤ → ℝ) :
    discreteGridSum Nx Ny Nz h =
      ∑ i ∈ Finset.Icc (1 : ℤ) Nx, ∑ j ∈ Finset.Icc (1 : ℤ) Ny,
        ∑ k ∈ Finset.Icc (1 : ℤ) Nz, h i j k := by rfl

@[simp] theorem discreteGridSum_smul (Nx Ny Nz : ℕ) (c : ℝ) (h : ℤ → ℤ → ℤ → ℝ) :
    discreteGridSum Nx Ny Nz (c • h) = c * discreteGridSum Nx Ny Nz h := by
  simp [discreteGridSum_def, Finset.mul_sum]

/-- Discrete PSF normalized by its total mass over `[1, Nx] × [1, Ny] × [1, Nz]`. -/
noncomputable def normalizeDiscretePSF (Nx Ny Nz : ℕ) (h : ℤ → ℤ → ℤ → ℝ) :
    ℤ → ℤ → ℤ → ℝ :=
  (1 / discreteGridSum Nx Ny Nz h) • h

theorem normalizeDiscretePSF_def (Nx Ny Nz : ℕ) (h : ℤ → ℤ → ℤ → ℝ) :
    normalizeDiscretePSF Nx Ny Nz h = (1 / discreteGridSum Nx Ny Nz h) • h := by rfl

@[simp] theorem normalizeDiscretePSF_apply (Nx Ny Nz : ℕ) (h : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    normalizeDiscretePSF Nx Ny Nz h i j k =
      (1 / discreteGridSum Nx Ny Nz h) * h i j k := by rfl

/-- When the discrete PSF `h` has nonzero sum over `[1, Nx] × [1, Ny] × [1, Nz]`,
`normalizeDiscretePSF Nx Ny Nz h` has exact unit sum over the voxel grid. -/
theorem discreteGridSum_normalizeDiscretePSF {Nx Ny Nz : ℕ} {h : ℤ → ℤ → ℤ → ℝ}
    (hsum : discreteGridSum Nx Ny Nz h ≠ 0) :
    discreteGridSum Nx Ny Nz (normalizeDiscretePSF Nx Ny Nz h) = 1 := by
  rw [normalizeDiscretePSF_def, discreteGridSum_smul, one_div_mul_cancel hsum]

/-- Linear operator on the finite voxel space `EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)`
induced by restricting `discreteLightSheetOp` to arrays supported on
`[1, Nx] × [1, Ny] × [1, Nz]`. -/
noncomputable def discreteGridLightSheetLM (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l h : ℤ → ℤ → ℤ → ℝ) :
    EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) where
  toFun u := WithLp.toLp 2 fun p ↦
    discreteLightSheetOp Nx Ny Nz C_tilde l (extendVoxelZero Nx Ny Nz u) h
      ((p.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) ((p.2.2 : ℤ) + 1)
  map_add' u v := by
    ext p
    simp only [PiLp.add_apply, extendVoxelZero_add, discreteLightSheetOp_add]
  map_smul' c u := by
    ext p
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      extendVoxelZero_smul, discreteLightSheetOp_smul]

/-- Continuous linear operator on the finite voxel Hilbert space
`EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz)` induced by restricting `discreteLightSheetOp` to
arrays supported on `[1, Nx] × [1, Ny] × [1, Nz]`. -/
noncomputable def discreteGridLightSheetCLM (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l h : ℤ → ℤ → ℤ → ℝ) :
    EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) →L[ℝ]
      EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz) :=
  (discreteGridLightSheetLM Nx Ny Nz C_tilde l h).toContinuousLinearMap

theorem discreteGridLightSheetCLM_def (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l h : ℤ → ℤ → ℤ → ℝ) :
    discreteGridLightSheetCLM Nx Ny Nz C_tilde l h =
      (discreteGridLightSheetLM Nx Ny Nz C_tilde l h).toContinuousLinearMap := by rfl

@[simp] theorem discreteGridLightSheetCLM_apply (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l h : ℤ → ℤ → ℤ → ℝ) (u : EuclideanSpace ℝ (Fin Nx × Fin Ny × Fin Nz))
    (p : Fin Nx × Fin Ny × Fin Nz) :
    discreteGridLightSheetCLM Nx Ny Nz C_tilde l h u p =
      discreteLightSheetOp Nx Ny Nz C_tilde l (extendVoxelZero Nx Ny Nz u) h
        ((p.1 : ℤ) + 1) ((p.2.1 : ℤ) + 1) ((p.2.2 : ℤ) + 1) := by rfl

/-- Exact scaling law for the discretized light-sheet forward operator with respect to the
normalization constant `C_tilde`. -/
theorem discreteGridLightSheetCLM_eq_smul (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l h : ℤ → ℤ → ℤ → ℝ) :
    discreteGridLightSheetCLM Nx Ny Nz C_tilde l h =
      (1 / C_tilde) • discreteGridLightSheetCLM Nx Ny Nz 1 l h := by
  ext u p
  simp [discreteLightSheetOp_apply]

/-- Choosing `C_tilde := ‖discreteGridLightSheetCLM Nx Ny Nz 1 l h‖` when the unnormalized
discretized forward operator is nonzero yields `0 < C_tilde` and exact unit operator norm
`‖discreteGridLightSheetCLM Nx Ny Nz C_tilde l h‖ = 1`. -/
theorem norm_discreteGridLightSheetCLM_eq_one {Nx Ny Nz : ℕ} {l h : ℤ → ℤ → ℤ → ℝ}
    (hne : discreteGridLightSheetCLM Nx Ny Nz 1 l h ≠ 0) :
    let C_tilde := ‖discreteGridLightSheetCLM Nx Ny Nz 1 l h‖
    0 < C_tilde ∧ ‖discreteGridLightSheetCLM Nx Ny Nz C_tilde l h‖ = 1 := by
  dsimp only
  have hpos : 0 < ‖discreteGridLightSheetCLM Nx Ny Nz 1 l h‖ := norm_pos_iff.mpr hne
  refine ⟨hpos, ?_⟩
  rw [discreteGridLightSheetCLM_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    one_div_mul_cancel hpos.ne']

/-! ### 2. PSF Bead Calibration Regularity, Attainment, and Constraint Geometry -/

private lemma norm_exp_two_pi_I_real (t : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑t)‖ = 1 := by
  rw [show (2 * ↑Real.pi * Complex.I * ↑t : ℂ) = ↑(2 * Real.pi * t) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Joint continuity of `(c, q) ↦ zernikePSF NA n lam_h c q` on `(Fin 15 → ℝ) × Space3`. -/
theorem continuous_uncurry_zernikePSF (NA n lam_h : ℝ) :
    Continuous (fun cq : (Fin 15 → ℝ) × Space3 ↦ zernikePSF NA n lam_h cq.1 cq.2) := by
  let B : Set Space2 := Metric.closedBall (0 : Space2) (NA / lam_h)
  let F : ((Fin 15 → ℝ) × Space3) → Space2 → ℂ := fun cq κ ↦
    zernikePupil NA lam_h cq.1 κ *
      Complex.exp
        (2 * ↑Real.pi * Complex.I * ↑(cq.2 2) * ↑(Real.sqrt ((n / lam_h) ^ 2 - ‖κ‖ ^ 2))) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * cq.2 0 + κ 1 * cq.2 1))
  have hF_meas : ∀ cq : (Fin 15 → ℝ) × Space3, AEStronglyMeasurable (F cq) volume := by
    intro cq
    have hφ : Continuous fun κ : Space2 ↦ ∑ j : Fin 15, cq.1 j * zernikeTableDisk j κ := by
      have _ := continuous_zernikeTableDisk
      fun_prop
    have hp_meas : Measurable (zernikePupil NA lam_h cq.1) := by
      rw [zernikePupil_def, pupilFun_def]
      exact Measurable.ite (measurableSet_Iic.preimage continuous_norm.measurable)
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ.measurable)))
        measurable_const
    have hm1 : Measurable fun κ : Space2 ↦
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(cq.2 2) *
          ↑(Real.sqrt ((n / lam_h) ^ 2 - ‖κ‖ ^ 2))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (continuous_norm.pow 2).measurable))))
    have hm2 : Measurable fun κ : Space2 ↦
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * cq.2 0 + κ 1 * cq.2 1)) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (((PiLp.continuous_apply 2 _ 0).mul continuous_const).add
            ((PiLp.continuous_apply 2 _ 1).mul continuous_const)).measurable))
    exact ((hp_meas.mul hm1).mul hm2).aestronglyMeasurable
  have hB_lt : volume B ≠ ∞ :=
    (isCompact_closedBall (0 : Space2) (NA / lam_h)).measure_lt_top.ne
  have hbound_int : Integrable (B.indicator (fun _ : Space2 ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := hB_lt)).integrable_indicator measurableSet_closedBall
  have hF_bound : ∀ cq : (Fin 15 → ℝ) × Space3,
      ∀ᵐ κ : Space2 ∂volume, ‖F cq κ‖ ≤ B.indicator (fun _ ↦ 1) κ := by
    intro cq
    refine Filter.Eventually.of_forall fun κ ↦ ?_
    by_cases hκ : κ ∈ B
    · rw [Set.indicator_of_mem hκ]
      simp only [F, norm_mul, zernikePupil_apply]
      rw [show (2 * ↑Real.pi * Complex.I * ↑(cq.2 2) *
          ↑(Real.sqrt ((n / lam_h) ^ 2 - ‖κ‖ ^ 2)) : ℂ) =
        2 * ↑Real.pi * Complex.I * ↑(cq.2 2 * Real.sqrt ((n / lam_h) ^ 2 - ‖κ‖ ^ 2)) by
        push_cast; ring,
        norm_exp_two_pi_I_real, norm_exp_two_pi_I_real, mul_one, mul_one]
      exact norm_pupilFun_le_one _ NA lam_h κ
    · have hnot : ¬ ‖κ‖ ≤ NA / lam_h := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hκ
      simp [F, zernikePupil_apply, pupilFun_apply, hnot, Set.indicator_of_notMem hκ]
  have hF_cont : ∀ᵐ κ : Space2 ∂volume, Continuous fun cq : (Fin 15 → ℝ) × Space3 ↦ F cq κ := by
    refine Filter.Eventually.of_forall fun κ ↦ ?_
    have hp_cont : Continuous fun cq : (Fin 15 → ℝ) × Space3 ↦ zernikePupil NA lam_h cq.1 κ := by
      by_cases hle : ‖κ‖ ≤ NA / lam_h
      · have heq : (fun cq : (Fin 15 → ℝ) × Space3 ↦ zernikePupil NA lam_h cq.1 κ) =
            fun cq ↦ Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(∑ j : Fin 15, cq.1 j * zernikeTableDisk j κ)) := by
          ext cq; simp [zernikePupil_apply, pupilFun_apply, hle]
        rw [heq]
        fun_prop
      · have heq : (fun cq : (Fin 15 → ℝ) × Space3 ↦ zernikePupil NA lam_h cq.1 κ) =
            fun _ ↦ 0 := by
          ext cq; simp [zernikePupil_apply, pupilFun_apply, hle]
        rw [heq]; exact continuous_const
    refine (hp_cont.mul ?_).mul ?_
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 _ 2).comp continuous_snd))).mul continuous_const)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).add
            (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)))))
  have hint_cont := MeasureTheory.continuous_of_dominated hF_meas hF_bound hbound_int hF_cont
  have hpsf_eq : (fun cq : (Fin 15 → ℝ) × Space3 ↦ zernikePSF NA n lam_h cq.1 cq.2) =
      fun cq ↦ ‖∫ κ : Space2, F cq κ‖ ^ 2 := by
    ext cq; simp [zernikePSF_apply, defocusedPSF_apply, F]
  rw [hpsf_eq]
  exact hint_cont.norm.pow 2

/-- Continuity of `c ↦ zernikePSF NA n lam_h c q` on `Fin 15 → ℝ` for fixed `q : Space3`. -/
theorem continuous_zernikePSF_coeff (NA n lam_h : ℝ) (q : Space3) :
    Continuous (fun c : Fin 15 → ℝ ↦ zernikePSF NA n lam_h c q) :=
  (continuous_uncurry_zernikePSF NA n lam_h).comp (Continuous.prodMk_left q)

private lemma gaussian3D_smul_mul_cube {σ : ℝ} (hσ : 0 < σ) (z : Space3) :
    gaussian3D σ (σ • z) * σ ^ 3 = gaussian3D 1 z := by
  rw [gaussian3D_apply, gaussian3D_apply]
  have hnorm : -‖σ • z‖ ^ 2 / (2 * σ ^ 2) = -‖z‖ ^ 2 / (2 * 1 ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    field_simp [hσ.ne']
  rw [hnorm]
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hrpow : (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * σ ^ 3 =
      (2 * Real.pi * 1 ^ 2) ^ (-(3 : ℝ) / 2) := by
    rw [Real.mul_rpow h2pi hσ2, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat]
    have hexp : (2 : ℝ) * (-(3 : ℝ) / 2) = -3 := by ring
    rw [hexp, mul_assoc, ← Real.rpow_natCast σ 3, ← Real.rpow_add hσ]
    norm_num
  linarith [congrArg (· * Real.exp (-‖z‖ ^ 2 / (2 * 1 ^ 2))) hrpow]

private lemma integrable_gaussian3D_one : Integrable (gaussian3D 1) volume := by
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hg₁ : Integrable g₁ volume := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  let e₂ : (ℝ × ℝ) ≃ᵐ Space2 :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he₂_mp : MeasurePreserving e₂ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hg₂ : Integrable (fun κ : Space2 ↦ g₁ (κ 0) * g₁ (κ 1)) volume := by
    have hprod2 : Integrable (fun xy : ℝ × ℝ ↦ g₁ xy.1 * g₁ xy.2) (volume.prod volume) :=
      hg₁.mul_prod hg₁
    rw [← Measure.volume_eq_prod] at hprod2
    exact (he₂_mp.integrable_comp_emb e₂.measurableEmbedding).mp
      (hprod2.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  let e₃ : (ℝ × Space2) ≃ᵐ Space3 :=
    (MeasurableEquiv.toLp 2 (ℝ × Space2)).trans space3EquivSplit.symm.toMeasurableEquiv
  have he₃_mp : MeasurePreserving e₃ volume volume :=
    space3EquivSplit.symm.measurePreserving.comp
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Space2).symm
  have hg₃ : Integrable (fun q : Space3 ↦ g₁ (q 0) * (g₁ (q 1) * g₁ (q 2))) volume := by
    have hprod3 : Integrable (fun p : ℝ × Space2 ↦ g₁ p.1 * (g₁ (p.2 0) * g₁ (p.2 1)))
        (volume.prod volume) :=
      hg₁.mul_prod hg₂
    rw [← Measure.volume_eq_prod] at hprod3
    exact (he₃_mp.integrable_comp_emb e₃.measurableEmbedding).mp
      (hprod3.congr (Filter.Eventually.of_forall fun p ↦ by simp [e₃]))
  refine (hg₃.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [g₁, gaussian3D_apply, one_pow, mul_one]
  rw [norm_space3_sq]
  have hexp : -(1 / 2 : ℝ) * (q 0) ^ 2 + (-(1 / 2 : ℝ) * (q 1) ^ 2 + -(1 / 2 : ℝ) * (q 2) ^ 2) =
      -(q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) / 2 := by ring
  rw [← Real.exp_add, ← Real.exp_add, hexp]

private lemma integral_space3_comp_smul {σ : ℝ} (hσ : 0 < σ) (g : Space3 → ℝ) :
    ∫ u : Space3, g u = σ ^ 3 * ∫ z : Space3, g (σ • z) := by
  have hmap : Measure.map (fun z : Space3 ↦ σ • z) volume =
      ENNReal.ofReal (abs (σ ^ Module.finrank ℝ Space3)⁻¹) • (volume : Measure Space3) :=
    Measure.map_addHaar_smul volume hσ.ne'
  rw [finrank_euclideanSpace_fin] at hmap
  have hpos3 : 0 < σ ^ 3 := pow_pos hσ 3
  have hint_map : ∫ u : Space3, g u ∂(Measure.map (fun z : Space3 ↦ σ • z) volume) =
      ∫ z : Space3, g (σ • z) := by
    have hemb : Topology.IsClosedEmbedding (fun z : Space3 ↦ σ • z) :=
      (Homeomorph.smulOfNeZero σ hσ.ne').isClosedEmbedding
    exact hemb.measurableEmbedding.integral_map g
  rw [hmap, integral_smul_measure, abs_of_pos (inv_pos.mpr hpos3),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos3.le), smul_eq_mul] at hint_map
  linarith [congrArg (σ ^ 3 * ·) hint_map, mul_inv_cancel_left₀ hpos3.ne' (∫ u : Space3, g u)]

/-- Change-of-variables representation of `blurredZernikePSF` for `0 < σ`: rescaling the 3D
Gaussian convolution kernel yields an integral against the parameter-independent standard 3D
Gaussian `gaussian3D 1`. -/
theorem blurredZernikePSF_eq_rescaled_integral (NA n lam_h : ℝ) (c : Fin 15 → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (q : Space3) :
    blurredZernikePSF NA n lam_h c σ q =
      ∫ z : Space3, zernikePSF NA n lam_h c (q - σ • z) * gaussian3D 1 z := by
  rw [blurredZernikePSF_apply]
  have hsub : (∫ s : Space3, zernikePSF NA n lam_h c s * gaussian3D σ (q - s)) =
      ∫ u : Space3, zernikePSF NA n lam_h c (q - u) * gaussian3D σ u := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun s : Space3 ↦ zernikePSF NA n lam_h c s * gaussian3D σ (q - s)) volume q).symm
  rw [hsub, integral_space3_comp_smul hσ, ← integral_const_mul]
  congr 1; ext z
  rw [← gaussian3D_smul_mul_cube hσ z]
  ring

/-- Explicit exponential-kernel representation of `blurredZernikePSF` for `0 < σ`. -/
theorem blurredZernikePSF_eq_exp_integral (NA n lam_h : ℝ) (c : Fin 15 → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (q : Space3) :
    blurredZernikePSF NA n lam_h c σ q =
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
        ∫ z : Space3, zernikePSF NA n lam_h c (q - σ • z) * Real.exp (-‖z‖ ^ 2 / 2) := by
  rw [blurredZernikePSF_eq_rescaled_integral NA n lam_h c hσ q, ← integral_const_mul]
  congr 1; ext z
  simp only [gaussian3D_apply, one_pow, mul_one]
  ring

private lemma continuous_rescaledBlurredZernikePSF (NA n lam_h : ℝ) :
    Continuous (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦
      ∫ z : Space3, zernikePSF NA n lam_h p.1 (p.2.2 - p.2.1 • z) * gaussian3D 1 z) := by
  let M : ℝ := (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2
  let F : ((Fin 15 → ℝ) × ℝ × Space3) → Space3 → ℝ :=
    fun p z ↦ zernikePSF NA n lam_h p.1 (p.2.2 - p.2.1 • z) * gaussian3D 1 z
  have hg1_cont : Continuous (gaussian3D 1) := by rw [gaussian3D_def]; fun_prop
  have hF_meas : ∀ p, AEStronglyMeasurable (F p) volume := by
    intro p
    have hz_cont : Continuous (zernikePSF NA n lam_h p.1) := continuous_zernikePSF NA n lam_h p.1
    have hc : Continuous (F p) := by dsimp [F]; fun_prop
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable (fun z : Space3 ↦ M * gaussian3D 1 z) volume :=
    integrable_gaussian3D_one.const_mul M
  have hF_bound : ∀ p, ∀ᵐ z : Space3 ∂volume, ‖F p z‖ ≤ M * gaussian3D 1 z := by
    intro p
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hnn : 0 ≤ F p z :=
      mul_nonneg (zernikePSF_nonneg _ _ _ _ _) (gaussian3D_nonneg zero_lt_one z)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (zernikePSF_le NA n lam_h p.1 _)
      (gaussian3D_nonneg zero_lt_one z)
  have hF_cont : ∀ᵐ z : Space3 ∂volume,
      Continuous (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦ F p z) := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have harg : Continuous (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦
        (p.1, p.2.2 - p.2.1 • z)) :=
      continuous_fst.prodMk
        ((continuous_snd.comp continuous_snd).sub
          ((continuous_fst.comp continuous_snd).smul continuous_const))
    exact ((continuous_uncurry_zernikePSF NA n lam_h).comp harg).mul continuous_const
  exact MeasureTheory.continuous_of_dominated hF_meas hF_bound hbound_int hF_cont

/-- Joint continuity of `(c, σ, q) ↦ blurredZernikePSF NA n lam_h c σ q` on the positive-width
half-space `{p : (Fin 15 → ℝ) × ℝ × Space3 | 0 < p.2.1}`. -/
theorem continuousOn_blurredZernikePSF_joint (NA n lam_h : ℝ) :
    ContinuousOn
      (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦ blurredZernikePSF NA n lam_h p.1 p.2.1 p.2.2)
      {p | 0 < p.2.1} := by
  refine (continuous_rescaledBlurredZernikePSF NA n lam_h).continuousOn.congr ?_
  intro p hp
  exact blurredZernikePSF_eq_rescaled_integral NA n lam_h p.1 hp p.2.2

/-- Joint parameter continuity of `(c, σ) ↦ blurredZernikePSF NA n lam_h c σ q` on
`{p : (Fin 15 → ℝ) × ℝ | 0 < p.2}` for any spatial evaluation point `q : Space3`. -/
theorem continuousOn_blurredZernikePSF_params (NA n lam_h : ℝ) (q : Space3) :
    ContinuousOn
      (fun p : (Fin 15 → ℝ) × ℝ ↦ blurredZernikePSF NA n lam_h p.1 p.2 q)
      {p | 0 < p.2} := by
  have hmap : Continuous (fun p : (Fin 15 → ℝ) × ℝ ↦ (p.1, (p.2, q))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact (continuousOn_blurredZernikePSF_joint NA n lam_h).comp hmap.continuousOn fun p hp ↦ hp

/-- Simulated calibration bead image `(h_{zb}(c, σ) * b)(q)` obtained by convolving the blurred
Zernike PSF with the spherical bead indicator of radius `r`. -/
noncomputable def simulatedBeadImage (NA n lam_h r : ℝ) (c : Fin 15 → ℝ) (σ : ℝ)
    (q : Space3) : ℝ :=
  ∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s)

theorem simulatedBeadImage_def (NA n lam_h r : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) :
    simulatedBeadImage NA n lam_h r c σ = fun q ↦
      ∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s) := by rfl

@[simp] theorem simulatedBeadImage_apply (NA n lam_h r : ℝ) (c : Fin 15 → ℝ) (σ : ℝ)
    (q : Space3) :
    simulatedBeadImage NA n lam_h r c σ q =
      ∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s) := by rfl

/-- Nonnegativity and uniform upper bound on `simulatedBeadImage` for `0 < σ`. -/
theorem simulatedBeadImage_bounds (NA n lam_h r : ℝ) (c : Fin 15 → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (q : Space3) :
    0 ≤ simulatedBeadImage NA n lam_h r c σ q ∧
      simulatedBeadImage NA n lam_h r c σ q ≤
        (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2 *
          volume.real (Metric.closedBall (0 : Space3) r) := by
  let M : ℝ := (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2
  let Br : Set Space3 := Metric.closedBall (0 : Space3) r
  have hsub : simulatedBeadImage NA n lam_h r c σ q =
      ∫ u : Space3, blurredZernikePSF NA n lam_h c σ (q - u) * beadIndicator r u := by
    rw [simulatedBeadImage_apply]
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun s : Space3 ↦ blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s))
        volume q).symm
  rw [hsub]
  have hBr_fin : volume Br ≠ ∞ := (isCompact_closedBall (0 : Space3) r).measure_lt_top.ne
  have hind_eq : beadIndicator r = Br.indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    by_cases hu : u ∈ Br
    · have hle : ‖u‖ ≤ r := by simpa [Br, Metric.mem_closedBall, dist_zero_right] using hu
      simp [beadIndicator_apply, hle, Set.indicator_of_mem hu]
    · have hnot : ¬ ‖u‖ ≤ r := by simpa [Br, Metric.mem_closedBall, dist_zero_right] using hu
      simp [beadIndicator_apply, hnot, Set.indicator_of_notMem hu]
  have hdom_int : Integrable (Br.indicator (fun _ : Space3 ↦ M)) volume :=
    (integrableOn_const (hs := hBr_fin)).integrable_indicator measurableSet_closedBall
  have hmeas_hzb : Continuous (fun u : Space3 ↦ blurredZernikePSF NA n lam_h c σ (q - u)) := by
    have hq_cont : Continuous (fun u : Space3 ↦ (c, (σ, q - u))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.sub continuous_id))
    exact (continuousOn_blurredZernikePSF_joint NA n lam_h).comp_continuous hq_cont fun _ ↦ hσ
  have hprod_int : Integrable
      (fun u : Space3 ↦ blurredZernikePSF NA n lam_h c σ (q - u) * beadIndicator r u) volume := by
    refine hdom_int.mono'
      (hmeas_hzb.aestronglyMeasurable.mul
        (by rw [hind_eq]; exact aestronglyMeasurable_const.indicator measurableSet_closedBall))
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hnn : 0 ≤ blurredZernikePSF NA n lam_h c σ (q - u) * beadIndicator r u :=
      mul_nonneg (blurredZernikePSF_bounds NA n lam_h c hσ (q - u)).1 (beadIndicator_nonneg r u)
    rw [Real.norm_of_nonneg hnn, hind_eq]
    by_cases hu : u ∈ Br
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_one]
      exact blurredZernikePSF_le NA n lam_h c hσ (q - u)
    · simp [Set.indicator_of_notMem hu]
  refine ⟨integral_nonneg fun u ↦
      mul_nonneg (blurredZernikePSF_bounds NA n lam_h c hσ (q - u)).1 (beadIndicator_nonneg r u),
    ?_⟩
  calc ∫ u : Space3, blurredZernikePSF NA n lam_h c σ (q - u) * beadIndicator r u
      ≤ ∫ u : Space3, Br.indicator (fun _ ↦ M) u := by
        refine integral_mono hprod_int hdom_int fun u ↦ ?_
        rw [hind_eq]
        by_cases hu : u ∈ Br
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_one]
          exact blurredZernikePSF_le NA n lam_h c hσ (q - u)
        · simp [Set.indicator_of_notMem hu]
    _ = M * volume.real Br := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

/-- Joint continuity of `(c, σ, q) ↦ simulatedBeadImage NA n lam_h r c σ q` on
`{p : (Fin 15 → ℝ) × ℝ × Space3 | 0 < p.2.1}`. -/
theorem continuousOn_simulatedBeadImage_joint (NA n lam_h r : ℝ) :
    ContinuousOn
      (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦ simulatedBeadImage NA n lam_h r p.1 p.2.1 p.2.2)
      {p | 0 < p.2.1} := by
  let M : ℝ := (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2
  let Br : Set Space3 := Metric.closedBall (0 : Space3) r
  let S : Set ((Fin 15 → ℝ) × ℝ × Space3) := {p | 0 < p.2.1}
  let G : ((Fin 15 → ℝ) × ℝ × Space3) → Space3 → ℝ :=
    fun p u ↦ blurredZernikePSF NA n lam_h p.1 p.2.1 (p.2.2 - u) * beadIndicator r u
  have hBr_fin : volume Br ≠ ∞ := (isCompact_closedBall (0 : Space3) r).measure_lt_top.ne
  have hind_eq : beadIndicator r = Br.indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    by_cases hu : u ∈ Br
    · have hle : ‖u‖ ≤ r := by simpa [Br, Metric.mem_closedBall, dist_zero_right] using hu
      simp [beadIndicator_apply, hle, Set.indicator_of_mem hu]
    · have hnot : ¬ ‖u‖ ≤ r := by simpa [Br, Metric.mem_closedBall, dist_zero_right] using hu
      simp [beadIndicator_apply, hnot, Set.indicator_of_notMem hu]
  have hdom_int : Integrable (Br.indicator (fun _ : Space3 ↦ M)) volume :=
    (integrableOn_const (hs := hBr_fin)).integrable_indicator measurableSet_closedBall
  have hG_meas : ∀ p ∈ S, AEStronglyMeasurable (G p) volume := by
    intro p hp
    have hcont : Continuous (fun u : Space3 ↦
        blurredZernikePSF NA n lam_h p.1 p.2.1 (p.2.2 - u)) := by
      have hm : Continuous (fun u : Space3 ↦ (p.1, (p.2.1, p.2.2 - u))) :=
        continuous_const.prodMk (continuous_const.prodMk (continuous_const.sub continuous_id))
      exact (continuousOn_blurredZernikePSF_joint NA n lam_h).comp_continuous hm fun _ ↦ hp
    exact hcont.aestronglyMeasurable.mul
      (by rw [hind_eq]; exact aestronglyMeasurable_const.indicator measurableSet_closedBall)
  have hG_bound : ∀ p ∈ S, ∀ᵐ u : Space3 ∂volume,
      ‖G p u‖ ≤ Br.indicator (fun _ ↦ M) u := by
    intro p hp
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hnn : 0 ≤ G p u :=
      mul_nonneg (blurredZernikePSF_bounds NA n lam_h p.1 hp _).1 (beadIndicator_nonneg r u)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [G]
    rw [hind_eq]
    by_cases hu : u ∈ Br
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_one]
      exact blurredZernikePSF_le NA n lam_h p.1 hp _
    · simp [Set.indicator_of_notMem hu]
  have hG_cont : ∀ᵐ u : Space3 ∂volume, ContinuousOn (fun p ↦ G p u) S := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hm : Continuous (fun p : (Fin 15 → ℝ) × ℝ × Space3 ↦ (p.1, (p.2.1, p.2.2 - u))) :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).sub continuous_const))
    exact ((continuousOn_blurredZernikePSF_joint NA n lam_h).comp hm.continuousOn
      fun p hp ↦ hp).mul continuousOn_const
  have hint_cont := MeasureTheory.continuousOn_of_dominated hG_meas hG_bound hdom_int hG_cont
  refine hint_cont.congr fun p _ ↦ ?_
  rw [simulatedBeadImage_apply]
  simpa [G, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun s : Space3 ↦ blurredZernikePSF NA n lam_h p.1 p.2.1 s * beadIndicator r (p.2.2 - s))
      volume p.2.2).symm

/-- Sensor-domain-restricted bead calibration least-squares objective
`∫_{q ∈ D} ((h_{zb}(c, σ) * b)(q) - h_{bead}(q))² dq`, coinciding with `psfCalibrationObjective`
when `D = Set.univ`. -/
noncomputable def psfCalibrationObjectiveOn (D : Set Space3) (NA n lam_h r : ℝ)
    (h_bead : Space3 → ℝ) (c : Fin 15 → ℝ) (σ : ℝ) : ℝ :=
  ∫ q in D, (simulatedBeadImage NA n lam_h r c σ q - h_bead q) ^ 2

theorem psfCalibrationObjectiveOn_def (D : Set Space3) (NA n lam_h r : ℝ)
    (h_bead : Space3 → ℝ) (c : Fin 15 → ℝ) (σ : ℝ) :
    psfCalibrationObjectiveOn D NA n lam_h r h_bead c σ =
      ∫ q in D, (simulatedBeadImage NA n lam_h r c σ q - h_bead q) ^ 2 := by rfl

@[simp] theorem psfCalibrationObjectiveOn_univ (NA n lam_h r : ℝ) (h_bead : Space3 → ℝ)
    (c : Fin 15 → ℝ) (σ : ℝ) :
    psfCalibrationObjectiveOn Set.univ NA n lam_h r h_bead c σ =
      psfCalibrationObjective NA n lam_h r h_bead c σ := by
  simp [psfCalibrationObjectiveOn_def, psfCalibrationObjective_apply, simulatedBeadImage_apply]

/-- Joint parameter continuity of `(c, σ) ↦ psfCalibrationObjectiveOn D NA n lam_h r h_bead c σ`
on `{p : (Fin 15 → ℝ) × ℝ | 0 < p.2}` for any bounded sensor domain `D ⊂ Space3` and
square-integrable bead measurement `h_bead ∈ L²(D)`. -/
theorem continuousOn_psfCalibrationObjectiveOn {D : Set Space3} (hD_bdd : Bornology.IsBounded D)
    (NA n lam_h r : ℝ) {h_bead : Space3 → ℝ} (hbead : MemLp h_bead 2 (volume.restrict D)) :
    ContinuousOn
      (fun p : (Fin 15 → ℝ) × ℝ ↦ psfCalibrationObjectiveOn D NA n lam_h r h_bead p.1 p.2)
      {p | 0 < p.2} := by
  let μ := volume.restrict D
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hD_bdd.measure_lt_top⟩
  let K_b : ℝ := (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2 *
    volume.real (Metric.closedBall (0 : Space3) r)
  let S : Set ((Fin 15 → ℝ) × ℝ) := {p | 0 < p.2}
  let H : ((Fin 15 → ℝ) × ℝ) → Space3 → ℝ :=
    fun p q ↦ (simulatedBeadImage NA n lam_h r p.1 p.2 q - h_bead q) ^ 2
  have hH_meas : ∀ p ∈ S, AEStronglyMeasurable (H p) μ := by
    intro p hp
    have hsim_cont : Continuous (simulatedBeadImage NA n lam_h r p.1 p.2) := by
      have hm : Continuous (fun q : Space3 ↦ (p.1, (p.2, q))) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact (continuousOn_simulatedBeadImage_joint NA n lam_h r).comp_continuous hm fun _ ↦ hp
    exact ((hsim_cont.aestronglyMeasurable.sub hbead.aestronglyMeasurable).pow 2)
  have hdom_int : Integrable (fun q : Space3 ↦ 2 * K_b ^ 2 + 2 * (h_bead q) ^ 2) μ :=
    (integrable_const (2 * K_b ^ 2)).add ((MemLp.integrable_sq hbead).const_mul 2)
  have hH_bound : ∀ p ∈ S, ∀ᵐ q : Space3 ∂μ,
      ‖H p q‖ ≤ 2 * K_b ^ 2 + 2 * (h_bead q) ^ 2 := by
    intro p hp
    refine Filter.Eventually.of_forall fun q ↦ ?_
    dsimp only [H]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    rcases simulatedBeadImage_bounds NA n lam_h r p.1 hp q with ⟨h0, hle⟩
    have hKb : 0 ≤ K_b := h0.trans hle
    nlinarith [sq_nonneg (simulatedBeadImage NA n lam_h r p.1 p.2 q + h_bead q),
      sq_nonneg (K_b - simulatedBeadImage NA n lam_h r p.1 p.2 q)]
  have hH_cont : ∀ᵐ q : Space3 ∂μ, ContinuousOn (fun p ↦ H p q) S := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    have hm : Continuous (fun p : (Fin 15 → ℝ) × ℝ ↦ (p.1, (p.2, q))) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact (((continuousOn_simulatedBeadImage_joint NA n lam_h r).comp hm.continuousOn
      fun p hp ↦ hp).sub continuousOn_const).pow 2
  exact MeasureTheory.continuousOn_of_dominated hH_meas hH_bound hdom_int hH_cont

/-- Compact regularized PSF parameter box `[-3, 3]¹⁵ × [σ_min, σ_max]`. -/
def regularizedPSFBox (σ_min σ_max : ℝ) : Set ((Fin 15 → ℝ) × ℝ) :=
  (Set.univ.pi fun _ : Fin 15 ↦ Set.Icc (-3 : ℝ) 3) ×ˢ Set.Icc σ_min σ_max

theorem mem_regularizedPSFBox_iff {σ_min σ_max : ℝ} {p : (Fin 15 → ℝ) × ℝ} :
    p ∈ regularizedPSFBox σ_min σ_max ↔
      (∀ j : Fin 15, p.1 j ∈ Set.Icc (-3 : ℝ) 3) ∧ p.2 ∈ Set.Icc σ_min σ_max := by
  simp only [regularizedPSFBox, Set.mem_prod, Set.mem_univ_pi]

/-- Every point of `regularizedPSFBox σ_min σ_max` satisfies `IsAdmissiblePSFParams` when
`0 < σ_min`. -/
theorem isAdmissiblePSFParams_of_mem_regularizedPSFBox {σ_min σ_max : ℝ} (hσ : 0 < σ_min)
    {p : (Fin 15 → ℝ) × ℝ} (hp : p ∈ regularizedPSFBox σ_min σ_max) :
    IsAdmissiblePSFParams p.1 p.2 := by
  rw [mem_regularizedPSFBox_iff] at hp
  exact isAdmissiblePSFParams_iff.mpr ⟨hp.1, hσ.trans_le hp.2.1⟩

/-- `regularizedPSFBox σ_min σ_max` is compact in `(Fin 15 → ℝ) × ℝ`. -/
theorem isCompact_regularizedPSFBox (σ_min σ_max : ℝ) :
    IsCompact (regularizedPSFBox σ_min σ_max) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc

/-- Attainment of the bead calibration least-squares problem on any nonempty positive-width
regularized parameter box `[-3, 3]¹⁵ × [σ_min, σ_max]` (`0 < σ_min ≤ σ_max`). -/
theorem exists_isMinOn_psfCalibrationObjectiveOn {D : Set Space3}
    (hD_bdd : Bornology.IsBounded D) (NA n lam_h r : ℝ) {h_bead : Space3 → ℝ}
    (hbead : MemLp h_bead 2 (volume.restrict D)) {σ_min σ_max : ℝ}
    (hσ_pos : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) :
    ∃ p_opt ∈ regularizedPSFBox σ_min σ_max,
      IsAdmissiblePSFParams p_opt.1 p_opt.2 ∧
      IsMinOn (fun p : (Fin 15 → ℝ) × ℝ ↦
        psfCalibrationObjectiveOn D NA n lam_h r h_bead p.1 p.2)
        (regularizedPSFBox σ_min σ_max) p_opt := by
  have hne : (regularizedPSFBox σ_min σ_max).Nonempty :=
    ⟨(0, σ_min), mem_regularizedPSFBox_iff.mpr
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, le_rfl, hσ_le⟩⟩
  have hsub : regularizedPSFBox σ_min σ_max ⊆ {p : (Fin 15 → ℝ) × ℝ | 0 < p.2} :=
    fun p hp ↦ (isAdmissiblePSFParams_iff.mp
      (isAdmissiblePSFParams_of_mem_regularizedPSFBox hσ_pos hp)).2
  have hcont := (continuousOn_psfCalibrationObjectiveOn hD_bdd NA n lam_h r hbead).mono hsub
  obtain ⟨p_opt, hp_mem, hp_min⟩ :=
    (isCompact_regularizedPSFBox σ_min σ_max).exists_isMinOn hne hcont
  exact ⟨p_opt, hp_mem, isAdmissiblePSFParams_of_mem_regularizedPSFBox hσ_pos hp_mem, hp_min⟩

/-- The unregularized admissible parameter set `{p | IsAdmissiblePSFParams p.1 p.2}` is neither
closed nor metrically bounded in `(Fin 15 → ℝ) × ℝ`, and therefore is not compact. -/
theorem not_isCompact_admissiblePSFParams :
    let A : Set ((Fin 15 → ℝ) × ℝ) := {p | IsAdmissiblePSFParams p.1 p.2}
    ¬ IsClosed A ∧ ¬ Bornology.IsBounded A ∧ ¬ IsCompact A := by
  intro A
  have hnot_closed : ¬ IsClosed A := by
    intro hcl
    let xseq : ℕ → (Fin 15 → ℝ) × ℝ := fun k ↦ (0, 1 / ((k : ℝ) + 1))
    have hx_mem : ∀ k, xseq k ∈ A := fun k ↦
      isAdmissiblePSFParams_iff.mpr
        ⟨fun _ ↦ by dsimp [xseq]; exact ⟨by norm_num, by norm_num⟩, by dsimp [xseq]; positivity⟩
    have hx_lim : Tendsto xseq atTop (𝓝 ((0 : Fin 15 → ℝ), (0 : ℝ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    have h0_mem : ((0 : Fin 15 → ℝ), (0 : ℝ)) ∈ A :=
      hcl.mem_of_tendsto hx_lim (Filter.Eventually.of_forall hx_mem)
    exact lt_irrefl (0 : ℝ) (isAdmissiblePSFParams_iff.mp h0_mem).2
  have hnot_bdd : ¬ Bornology.IsBounded A := by
    intro hbdd
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : (Fin 15 → ℝ) × ℝ) |>.mp hbdd
    let σ_big : ℝ := max R 0 + 1
    have hmem : ((0 : Fin 15 → ℝ), σ_big) ∈ A :=
      isAdmissiblePSFParams_iff.mpr ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, by positivity⟩
    have hle := hR hmem
    rw [Metric.mem_closedBall, Prod.dist_eq] at hle
    have hσ_le : |σ_big| ≤ R := by simpa using (le_max_right _ _).trans hle
    rw [abs_of_pos (by positivity)] at hσ_le
    linarith [le_max_left R 0]
  exact ⟨hnot_closed, hnot_bdd, fun hK ↦ hnot_closed hK.isClosed⟩

/-! ### 3. Bayesian MAP Negative Log-Posterior Derivation -/

/-- Scalar Poisson count probability mass function `λ^v e^{-λ} / v!`. -/
noncomputable def poissonPMF (lam : ℝ) (v : ℕ) : ℝ :=
  lam ^ v * Real.exp (-lam) / (v.factorial : ℝ)

theorem poissonPMF_def (lam : ℝ) (v : ℕ) :
    poissonPMF lam v = lam ^ v * Real.exp (-lam) / (v.factorial : ℝ) := by rfl

@[simp] theorem poissonPMF_apply (lam : ℝ) (v : ℕ) :
    poissonPMF lam v = lam ^ v * Real.exp (-lam) / (v.factorial : ℝ) := by rfl

/-- `poissonPMF lam v` is strictly positive whenever `0 < lam`. -/
theorem poissonPMF_pos {lam : ℝ} (hlam : 0 < lam) (v : ℕ) : 0 < poissonPMF lam v := by
  rw [poissonPMF_apply]
  have hfac : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  positivity

/-- Scalar additive-noise Gaussian probability density `(√(2π) σ_G)⁻¹ exp(-(f - v)² / (2 σ_G²))`. -/
noncomputable def gaussianPDF (σ_G v f : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ_G)⁻¹ * Real.exp (-((f - v) ^ 2) / (2 * σ_G ^ 2))

theorem gaussianPDF_def (σ_G v f : ℝ) :
    gaussianPDF σ_G v f =
      (Real.sqrt (2 * Real.pi) * σ_G)⁻¹ * Real.exp (-((f - v) ^ 2) / (2 * σ_G ^ 2)) := by rfl

@[simp] theorem gaussianPDF_apply (σ_G v f : ℝ) :
    gaussianPDF σ_G v f =
      (Real.sqrt (2 * Real.pi) * σ_G)⁻¹ * Real.exp (-((f - v) ^ 2) / (2 * σ_G ^ 2)) := by rfl

/-- `gaussianPDF σ_G v f` is strictly positive whenever `0 < σ_G`. -/
theorem gaussianPDF_pos {σ_G : ℝ} (hσ : 0 < σ_G) (v f : ℝ) : 0 < gaussianPDF σ_G v f := by
  rw [gaussianPDF_apply]
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Gibbs prior density `exp(-α J(u))` with regularisation parameter `α` and energy `J_u`. -/
noncomputable def gibbsPrior (α J_u : ℝ) : ℝ :=
  Real.exp (-α * J_u)

theorem gibbsPrior_def (α J_u : ℝ) : gibbsPrior α J_u = Real.exp (-α * J_u) := by rfl
@[simp] theorem gibbsPrior_apply (α J_u : ℝ) : gibbsPrior α J_u = Real.exp (-α * J_u) := by rfl

/-- `gibbsPrior α J_u` is strictly positive for all `α, J_u : ℝ`. -/
theorem gibbsPrior_pos (α J_u : ℝ) : 0 < gibbsPrior α J_u := Real.exp_pos _

/-- Bayes joint posterior formula `p(u, v | f) = p(f | v) p(v | u) p(u) / p(f)` under conditional
independence `p(f | u, v) = p(f | v)`. -/
noncomputable def bayesPosterior (p_f_v p_v_u p_u p_f : ℝ) : ℝ :=
  p_f_v * p_v_u * p_u / p_f

theorem bayesPosterior_def (p_f_v p_v_u p_u p_f : ℝ) :
    bayesPosterior p_f_v p_v_u p_u p_f = p_f_v * p_v_u * p_u / p_f := by rfl

@[simp] theorem bayesPosterior_apply (p_f_v p_v_u p_u p_f : ℝ) :
    bayesPosterior p_f_v p_v_u p_u p_f = p_f_v * p_v_u * p_u / p_f := by rfl

/-- Product-rule justification of `bayesPosterior`: if `p_joint = p_u_v_f * p_f`,
`p_joint = p_f_u_v * p_v_u * p_u`, and conditional independence `p_f_u_v = p_f_v` holds with
`p_f ≠ 0`, then `p_u_v_f = bayesPosterior p_f_v p_v_u p_u p_f`. -/
theorem bayesPosterior_of_cond_indep {p_joint p_u_v_f p_f_u_v p_f_v p_v_u p_u p_f : ℝ}
    (hb1 : p_joint = p_u_v_f * p_f) (hb2 : p_joint = p_f_u_v * p_v_u * p_u)
    (hci : p_f_u_v = p_f_v) (hpf : p_f ≠ 0) :
    p_u_v_f = bayesPosterior p_f_v p_v_u p_u p_f := by
  rw [bayesPosterior_apply, eq_div_iff hpf, ← hci, ← hb2, hb1]

/-- Scalar MAP minimisation objective `α J(u) + (f - v)² / (2 σ_G²) + (v log(v / λ) + λ - v)`
combining Gibbs regularisation, Gaussian fidelity, and Kullback-Leibler Poisson fidelity. -/
noncomputable def bayesMAPObjective (α σ_G f lam v J_u : ℝ) : ℝ :=
  α * J_u + (f - v) ^ 2 / (2 * σ_G ^ 2) + (v * Real.log (v / lam) + lam - v)

theorem bayesMAPObjective_def (α σ_G f lam v J_u : ℝ) :
    bayesMAPObjective α σ_G f lam v J_u =
      α * J_u + (f - v) ^ 2 / (2 * σ_G ^ 2) + (v * Real.log (v / lam) + lam - v) := by rfl

@[simp] theorem bayesMAPObjective_apply (α σ_G f lam v J_u : ℝ) :
    bayesMAPObjective α σ_G f lam v J_u =
      α * J_u + (f - v) ^ 2 / (2 * σ_G ^ 2) + (v * Real.log (v / lam) + lam - v) := by rfl

/-- Exact negative log-posterior identity before Stirling approximation for `0 < lam`, `0 < σ_G`,
and `0 < p_f`. -/
theorem neg_log_bayesPosterior_eq {lam σ_G p_f : ℝ} (hlam : 0 < lam) (hσ : 0 < σ_G)
    (hpf : 0 < p_f) (v : ℕ) (f α J_u : ℝ) :
    -Real.log (bayesPosterior (gaussianPDF σ_G (v : ℝ) f) (poissonPMF lam v)
        (gibbsPrior α J_u) p_f) =
      (α * J_u + (f - (v : ℝ)) ^ 2 / (2 * σ_G ^ 2) +
        (lam - (v : ℝ) * Real.log lam + Real.log (v.factorial : ℝ))) +
        (Real.log p_f + Real.log (Real.sqrt (2 * Real.pi) * σ_G)) := by
  have hg_pos := gaussianPDF_pos hσ (v : ℝ) f
  have hp_pos := poissonPMF_pos hlam v
  have hpr_pos := gibbsPrior_pos α J_u
  have hfac_pos : (0 : ℝ) < (v.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos v)
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) * σ_G :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  rw [bayesPosterior_apply, Real.log_div (mul_pos (mul_pos hg_pos hp_pos) hpr_pos).ne' hpf.ne',
    Real.log_mul (mul_pos hg_pos hp_pos).ne' hpr_pos.ne',
    Real.log_mul hg_pos.ne' hp_pos.ne']
  have hlog_g : Real.log (gaussianPDF σ_G (v : ℝ) f) =
      -Real.log (Real.sqrt (2 * Real.pi) * σ_G) - (f - (v : ℝ)) ^ 2 / (2 * σ_G ^ 2) := by
    rw [gaussianPDF_apply, Real.log_mul (inv_pos.mpr hsqrt_pos).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  have hlog_p : Real.log (poissonPMF lam v) =
      (v : ℝ) * Real.log lam - lam - Real.log (v.factorial : ℝ) := by
    rw [poissonPMF_apply,
      Real.log_div (mul_pos (pow_pos hlam v) (Real.exp_pos _)).ne' hfac_pos.ne',
      Real.log_mul (pow_pos hlam v).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    ring
  have hlog_pr : Real.log (gibbsPrior α J_u) = -α * J_u := by
    rw [gibbsPrior_apply, Real.log_exp]
  rw [hlog_g, hlog_p, hlog_pr]
  ring

/-- Stirling-approximated negative log-posterior identity: for `0 < lam`, `0 < v`, `0 < σ_G`, and
`0 < p_f`, replacing `log(v!)` in `-log p(u, v | f)` by Stirling's approximation `v log v - v`
yields `(α J_u + (f - v)² / (2 σ_G²) + (v log(v / λ) + λ - v)) + (log p_f + log(√(2π) σ_G))`. -/
theorem neg_log_bayesPosterior_stirling_eq {lam σ_G p_f : ℝ} {v : ℕ} (hlam : 0 < lam)
    (hv : 0 < v) (hσ : 0 < σ_G) (hpf : 0 < p_f) (f α J_u : ℝ) :
    -Real.log (bayesPosterior (gaussianPDF σ_G (v : ℝ) f) (poissonPMF lam v)
        (gibbsPrior α J_u) p_f) -
      Real.log (v.factorial : ℝ) + ((v : ℝ) * Real.log (v : ℝ) - (v : ℝ)) =
      (α * J_u + (f - (v : ℝ)) ^ 2 / (2 * σ_G ^ 2) +
        ((v : ℝ) * Real.log ((v : ℝ) / lam) + lam - (v : ℝ))) +
        (Real.log p_f + Real.log (Real.sqrt (2 * Real.pi) * σ_G)) := by
  have hv_real : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  rw [neg_log_bayesPosterior_eq hlam hσ hpf v f α J_u, Real.log_div hv_real.ne' hlam.ne']
  ring

/-- Equivalence of `bayesMAPObjective` with the Stirling-approximated negative log-posterior up to
the parameter-independent additive observation constant `log p_f + log(√(2π) σ_G)`. -/
theorem neg_log_bayesPosterior_stirling_eq_bayesMAPObjective {lam σ_G p_f : ℝ} {v : ℕ}
    (hlam : 0 < lam) (hv : 0 < v) (hσ : 0 < σ_G) (hpf : 0 < p_f) (f α J_u : ℝ) :
    -Real.log (bayesPosterior (gaussianPDF σ_G (v : ℝ) f) (poissonPMF lam v)
        (gibbsPrior α J_u) p_f) -
      Real.log (v.factorial : ℝ) + ((v : ℝ) * Real.log (v : ℝ) - (v : ℝ)) =
      bayesMAPObjective α σ_G f lam (v : ℝ) J_u +
        (Real.log p_f + Real.log (Real.sqrt (2 * Real.pi) * σ_G)) := by
  rw [neg_log_bayesPosterior_stirling_eq hlam hv hσ hpf f α J_u, bayesMAPObjective_apply]

end Papers.arxiv_2108_03642
