module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprosanna Shit, Ivan Ezhov, Leon Mächler,
   Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H.
   Menze, "Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations",
   arXiv:2109.01467 (v1), https://arxiv.org/abs/2109.01467. Original paper copyright (c) 2021
   Shit and Ezhov et al. (the authors), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Discretized Semi-Implicit Operators, Valid Iterators, and Neural Solver Framework

Core operator definitions, valid fixed-point iterator characterizations, discrete spatial stencils,
$\theta$-semi-implicit linear splittings, and trainable neural correction iterators for
time-dependent linear partial differential equations with Dirichlet boundary projection.

## Main declarations

* **Spectral radius, Euclidean operator norm, and valid affine iterators**:
  `Papers.arxiv_2109_01467.perronRoot_le_l2_opNorm`,
  `Papers.arxiv_2109_01467.perronRoot_lt_one_iff_spectralRadius_lt_one`,
  `Papers.arxiv_2109_01467.tendsto_pow_real_tfae`,
  `Papers.arxiv_2109_01467.tendsto_pow_atTop_nhds_zero_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.forall_tendsto_pow_mulVec_iff_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.isUnit_one_sub_of_perronRoot_lt_one`,
  `Papers.arxiv_2109_01467.IsValidIterator`,
  `Papers.arxiv_2109_01467.HasValidFixedPoint`,
  `Papers.arxiv_2109_01467.IsValidIterator.eq_of_isValidIterator`,
  `Papers.arxiv_2109_01467.IsValidIterator.eq_of_fixedPt`, `Papers.arxiv_2109_01467.affineIter`,
  `Papers.arxiv_2109_01467.affineIter_iterate_sub_of_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_affineIter_iff`,
  `Papers.arxiv_2109_01467.isValidIterator_affineIter_inv_one_sub`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_affineIter_iff`.
* **Binary boundary masks and discrete Toeplitz / circulant / skew-circulant stencils**:
  `Papers.arxiv_2109_01467.IsBinaryMaskVec`, `Papers.arxiv_2109_01467.IsBinaryMask`,
  `Papers.arxiv_2109_01467.IsBinaryMask.mul_self`,
  `Papers.arxiv_2109_01467.IsBinaryMask.transpose_eq`,
  `Papers.arxiv_2109_01467.IsBinaryMask.one_sub`,
  `Papers.arxiv_2109_01467.IsBinaryMask.one_sub_mul_self`,
  `Papers.arxiv_2109_01467.IsBinaryMask.mul_one_sub`,
  `Papers.arxiv_2109_01467.IsBinaryMask.l2_opNorm_le_one`,
  `Papers.arxiv_2109_01467.IsBinaryMask.l2_opNorm_eq_one_iff`,
  `Papers.arxiv_2109_01467.offDiagStencil`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_eq_zero`,
  `Papers.arxiv_2109_01467.IsToeplitzMatrix`,
  `Papers.arxiv_2109_01467.IsToeplitzMatrix.offDiagStencil`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_rowCirculant`,
  `Papers.arxiv_2109_01467.skewCirculant`,
  `Papers.arxiv_2109_01467.diag_skewCirculant_eq_zero`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_skewCirculant`.
* **Discretized spatial operator and $\theta$-semi-implicit solver**:
  `Papers.arxiv_2109_01467.spatialOpMatrix`, `Papers.arxiv_2109_01467.spatialOp`,
  `Papers.arxiv_2109_01467.semiImplicitDiagEntry`,
  `Papers.arxiv_2109_01467.semiImplicitDiagMatrix`,
  `Papers.arxiv_2109_01467.semiImplicitDiagMatrix_eq_diagonal`,
  `Papers.arxiv_2109_01467.isUnit_semiImplicitDiagMatrix_iff`,
  `Papers.arxiv_2109_01467.semiImplicitRhsSource`,
  `Papers.arxiv_2109_01467.semiImplicit_step_iff_split_eq`,
  `Papers.arxiv_2109_01467.semiImplicitLambda`,
  `Papers.arxiv_2109_01467.semiImplicitLambda_eq_diagonal`,
  `Papers.arxiv_2109_01467.l2_opNorm_semiImplicitLambda`,
  `Papers.arxiv_2109_01467.semiImplicitTildeC`,
  `Papers.arxiv_2109_01467.semiImplicitIterMatrix`,
  `Papers.arxiv_2109_01467.semiImplicitIterConst`,
  `Papers.arxiv_2109_01467.semiImplicitIter`,
  `Papers.arxiv_2109_01467.semiImplicitIter_eq_projection_step`,
  `Papers.arxiv_2109_01467.mul_semiImplicitIterMatrix_of_mul_self`,
  `Papers.arxiv_2109_01467.one_sub_mulVec_semiImplicitIter`,
  `Papers.arxiv_2109_01467.semiImplicitIter_fixedPt_iff_interior_and_boundary`,
  `Papers.arxiv_2109_01467.semiImplicitIter_fixedPt_iff_pde_and_boundary`.
* **Semi-implicit neural solver and fixed-point preservation**:
  `Papers.arxiv_2109_01467.neuralMapIter`, `Papers.arxiv_2109_01467.neuralIterMatrix`,
  `Papers.arxiv_2109_01467.neuralIterConst`, `Papers.arxiv_2109_01467.neuralIter`,
  `Papers.arxiv_2109_01467.neuralIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.neuralMapIter_fixedPt_of_semiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.neuralIter_fixedPt_of_semiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_iff_perronRoot_lt_one`.

## Source correspondence

Formalizes Section 2.1, Section 2.2 (through `\label{lemma2}`), and valid-iterator foundations of
`arXiv:2109.01467v1` (`02_methodology.tex`, `04_appendices.tex`):
* `02_methodology.tex:40-41`, `04_appendices.tex:5-12, 36`:
  `Papers.arxiv_2109_01467.perronRoot_le_l2_opNorm`,
  `Papers.arxiv_2109_01467.tendsto_pow_real_tfae`,
  `Papers.arxiv_2109_01467.IsValidIterator`, `Papers.arxiv_2109_01467.HasValidFixedPoint`,
  `Papers.arxiv_2109_01467.affineIter`,
  `Papers.arxiv_2109_01467.isValidIterator_affineIter_iff`,
  `Papers.arxiv_2109_01467.hasValidFixedPoint_affineIter_iff`.
* `02_methodology.tex:14-40, 54-60` (`\label{sec:method}`, `\label{eq:linear_dirichlet}`,
  `\label{eq:implicit_update}`, `\label{eq:new_it}`, `\label{eq:iterator}`, Eqs. 1–9):
  `Papers.arxiv_2109_01467.IsBinaryMask`, `Papers.arxiv_2109_01467.offDiagStencil`,
  `Papers.arxiv_2109_01467.IsToeplitzMatrix`, `Papers.arxiv_2109_01467.skewCirculant`,
  `Papers.arxiv_2109_01467.spatialOp`, `Papers.arxiv_2109_01467.semiImplicitDiagMatrix`,
  `Papers.arxiv_2109_01467.semiImplicit_step_iff_split_eq`,
  `Papers.arxiv_2109_01467.semiImplicitLambda`,
  `Papers.arxiv_2109_01467.semiImplicitTildeC`, `Papers.arxiv_2109_01467.semiImplicitIter`,
  `Papers.arxiv_2109_01467.semiImplicitIter_eq_projection_step`,
  `Papers.arxiv_2109_01467.semiImplicitIter_fixedPt_iff_interior_and_boundary`.
* `02_methodology.tex:61-79` (`\label{eq:neural_iter}`, `\label{lemma2}`, Eqs. 10–11):
  `Papers.arxiv_2109_01467.neuralMapIter`, `Papers.arxiv_2109_01467.neuralIterMatrix`,
  `Papers.arxiv_2109_01467.neuralIterConst`, `Papers.arxiv_2109_01467.neuralIter`,
  `Papers.arxiv_2109_01467.neuralIter_eq_affineIter`,
  `Papers.arxiv_2109_01467.neuralMapIter_fixedPt_of_semiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.neuralIter_fixedPt_of_semiImplicitIter_fixedPt`,
  `Papers.arxiv_2109_01467.isValidIterator_neuralIter_iff_perronRoot_lt_one`.
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2109_01467

/-! ### 1. Real-matrix spectral norm, spectral radius, and valid affine iterators -/

section RealSpectralAndIterators

private lemma l2_opNorm_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    ‖T.map Complex.ofReal‖ = ‖T‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    let xr : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
    let xi : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
    have hsplit : ‖(T.map Complex.ofReal).toEuclideanLin x‖ ^ 2 =
        ‖T.toEuclideanLin xr‖ ^ 2 + ‖T.toEuclideanLin xi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, xr, xi]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ j : ι, (T i j : ℂ) * x.ofLp j).re = ∑ j : ι, T i j * (x.ofLp j).re := by
        simp [Complex.re_sum]
      have him : (∑ j : ι, (T i j : ℂ) * x.ofLp j).im = ∑ j : ι, T i j * (x.ofLp j).im := by
        simp [Complex.im_sum]
      rw [hre, him, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
    have hx_split : ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, xr, xi]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq, sq]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    change ‖(T.map Complex.ofReal).toEuclideanLin x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2
    rw [hsplit, mul_pow, hx_split, mul_add]
    have h1 : ‖T.toEuclideanLin xr‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖xr‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.l2_opNorm_mulVec xr) 2
    have h2 : ‖T.toEuclideanLin xi‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖xi‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.l2_opNorm_mulVec xi) 2
    linarith
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.map Complex.ofReal)) fun x ↦ ?_
    let xc : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i : ℂ)
    have hxc : ‖xc‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq, xc])
    have hTxc : ‖(T.map Complex.ofReal).toEuclideanLin xc‖ = ‖T.toEuclideanLin x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.map_apply, xc]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show (∑ j : ι, (T i j : ℂ) * (x.ofLp j : ℂ)) =
              ((∑ j : ι, T i j * x.ofLp j : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, sq_abs])
    change ‖T.toEuclideanLin x‖ ≤ ‖T.map Complex.ofReal‖ * ‖x‖
    rw [← hTxc, ← hxc]; exact (T.map Complex.ofReal).l2_opNorm_mulVec xc

private lemma map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) (k : ℕ) :
    (T.map Complex.ofReal) ^ k = (T ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

/-- The real spectral radius `T.perronRoot` of a real square matrix `T` is bounded above by its
Euclidean `L²` operator norm `‖T‖`. -/
theorem perronRoot_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    T.perronRoot ≤ ‖T‖ := by
  have hle : spectralRadius ℂ (T.map Complex.ofReal) ≤ ‖T.map Complex.ofReal‖₊ :=
    spectralRadius_le_nnNorm (𝕜 := ℂ) (T.map Complex.ofReal)
  rw [← T.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hreal := ENNReal.toReal_mono ENNReal.coe_ne_top hle
  rwa [ENNReal.toReal_ofReal T.perronRoot_nonneg, ENNReal.coe_toReal, coe_nnNorm,
    l2_opNorm_map_ofReal] at hreal

/-- The real spectral radius `T.perronRoot` is strictly less than `1` if and only if the complex
spectral radius of `T.map Complex.ofReal` is strictly less than `1`. -/
theorem perronRoot_lt_one_iff_spectralRadius_lt_one {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    T.perronRoot < 1 ↔ spectralRadius ℂ (T.map Complex.ofReal) < 1 := by
  rw [← T.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-- Four-way convergence equivalence for powers of a real square matrix `T`: matrix power decay
`T ^ k → 0`, vector power decay `∀ v, (T ^ k) *ᵥ v → 0`, `T.perronRoot < 1`, and
`spectralRadius ℂ (T.map Complex.ofReal) < 1` are equivalent. -/
theorem tendsto_pow_real_tfae {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    List.TFAE [Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0),
      ∀ v : ι → ℝ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0),
      T.perronRoot < 1,
      spectralRadius ℂ (T.map Complex.ofReal) < 1] := by
  tfae_have 1 → 2 := fun hT v ↦ by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ v) := by
      refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]; fun_prop
    simpa only [Function.comp_def, Matrix.zero_mulVec] using (hcont.tendsto 0).comp hT
  tfae_have 2 → 4 := fun hv ↦ by
    rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
    intro w
    let vr : ι → ℝ := fun j ↦ (w j).re
    let vi : ι → ℝ := fun j ↦ (w j).im
    rw [tendsto_pi_nhds]; intro i
    have hre : Tendsto (fun k : ℕ ↦ (((T ^ k) *ᵥ vr) i : ℂ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
        (((continuous_apply i).tendsto (0 : ι → ℝ)).comp (hv vr))
    have him : Tendsto (fun k : ℕ ↦ Complex.I * (((T ^ k) *ᵥ vi) i : ℂ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (((Complex.continuous_ofReal.tendsto 0).comp
        (((continuous_apply i).tendsto (0 : ι → ℝ)).comp (hv vi))).const_mul Complex.I)
    have hsum := hre.add him; rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    rw [map_ofReal_pow]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vr, vi, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ((T ^ k) i j : ℂ) * ((w j).re : ℂ) + Complex.I * (((T ^ k) i j : ℂ) * ((w j).im : ℂ))
          = ((T ^ k) i j : ℂ) * (((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I) := by ring
      _ = ((T ^ k) i j : ℂ) * w j := by rw [Complex.re_add_im]
  tfae_have 4 ↔ 3 := (perronRoot_lt_one_iff_spectralRadius_lt_one T).symm
  tfae_have 4 → 1 := fun hrho ↦ by
    have hC := tendsto_zero_iff_norm_tendsto_zero.mp
      ((Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one
        (T.map Complex.ofReal)).mpr hrho)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hC.congr fun k ↦ by rw [map_ofReal_pow, l2_opNorm_map_ofReal]
  tfae_finish

/-- Matrix powers `T ^ k` converge to `0` as `k → ∞` if and only if `T.perronRoot < 1`. -/
theorem tendsto_pow_atTop_nhds_zero_iff_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) ↔ T.perronRoot < 1 :=
  (tendsto_pow_real_tfae T).out 1 3

/-- Matrix-vector iterates `(T ^ k) *ᵥ v` converge to `0` for every `v : ι → ℝ` if and only if
`T.perronRoot < 1`. -/
theorem forall_tendsto_pow_mulVec_iff_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) :
    (∀ v : ι → ℝ, Tendsto (fun k : ℕ ↦ (T ^ k) *ᵥ v) atTop (nhds 0)) ↔ T.perronRoot < 1 :=
  (tendsto_pow_real_tfae T).out 2 3

/-- If a real square matrix `T` satisfies `T.perronRoot < 1`, then `1 - T` is nonsingular. -/
theorem isUnit_one_sub_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (h : T.perronRoot < 1) : IsUnit (1 - T) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hTv : T *ᵥ v = v :=
    (sub_eq_zero.mp (by rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at hv0)).symm
  have hpow : ∀ k : ℕ, (T ^ k) *ᵥ v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hTv]
  have hconv := (forall_tendsto_pow_mulVec_iff_perronRoot_lt_one T).mpr h v
  simp_rw [hpow] at hconv
  exact hv_ne (tendsto_nhds_unique tendsto_const_nhds hconv)

/-- An operator `Φ : (ι → ℝ) → (ι → ℝ)` is a valid fixed-point iterator with limit `uStar` if
`uStar` is a fixed point of `Φ` and the iterates `Φ^[m] u₀` converge to `uStar` from every initial
vector `u₀ : ι → ℝ`. -/
def IsValidIterator {ι : Type*} (Φ : (ι → ℝ) → (ι → ℝ)) (uStar : ι → ℝ) : Prop :=
  Φ uStar = uStar ∧ ∀ u₀ : ι → ℝ, Tendsto (fun m : ℕ ↦ Φ^[m] u₀) atTop (nhds uStar)

theorem isValidIterator_def {ι : Type*} (Φ : (ι → ℝ) → (ι → ℝ)) (uStar : ι → ℝ) :
    IsValidIterator Φ uStar ↔
      Φ uStar = uStar ∧ ∀ u₀ : ι → ℝ, Tendsto (fun m : ℕ ↦ Φ^[m] u₀) atTop (nhds uStar) := Iff.rfl

@[simp, grind =] theorem isValidIterator_iff {ι : Type*} {Φ : (ι → ℝ) → (ι → ℝ)} {uStar : ι → ℝ} :
    IsValidIterator Φ uStar ↔
      Φ uStar = uStar ∧ ∀ u₀ : ι → ℝ, Tendsto (fun m : ℕ ↦ Φ^[m] u₀) atTop (nhds uStar) := Iff.rfl

/-- An operator `Φ : (ι → ℝ) → (ι → ℝ)` admits a valid fixed point if `IsValidIterator Φ uStar`
holds for some `uStar : ι → ℝ`. -/
def HasValidFixedPoint {ι : Type*} (Φ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ uStar : ι → ℝ, IsValidIterator Φ uStar

theorem hasValidFixedPoint_def {ι : Type*} (Φ : (ι → ℝ) → (ι → ℝ)) :
    HasValidFixedPoint Φ ↔ ∃ uStar : ι → ℝ, IsValidIterator Φ uStar := Iff.rfl

@[simp, grind =] theorem hasValidFixedPoint_iff {ι : Type*} {Φ : (ι → ℝ) → (ι → ℝ)} :
    HasValidFixedPoint Φ ↔ ∃ uStar : ι → ℝ, IsValidIterator Φ uStar := Iff.rfl

/-- The valid fixed point of a valid iterator `Φ` is unique. -/
theorem IsValidIterator.eq_of_isValidIterator {ι : Type*} {Φ : (ι → ℝ) → (ι → ℝ)}
    {u₁ u₂ : ι → ℝ} (h₁ : IsValidIterator Φ u₁) (h₂ : IsValidIterator Φ u₂) : u₁ = u₂ :=
  tendsto_nhds_unique (h₁.2 u₁) (h₂.2 u₁)

/-- Every fixed point of a valid iterator `Φ` coincides with its valid limit `uStar`. -/
theorem IsValidIterator.eq_of_fixedPt {ι : Type*} {Φ : (ι → ℝ) → (ι → ℝ)} {uStar u : ι → ℝ}
    (hΦ : IsValidIterator Φ uStar) (hu : Φ u = u) : u = uStar := by
  have hiter : ∀ m : ℕ, Φ^[m] u = u := fun m ↦ Function.IsFixedPt.iterate hu m
  have hconv := hΦ.2 u; simp_rw [hiter] at hconv
  exact tendsto_nhds_unique tendsto_const_nhds hconv

/-- The stationary affine iteration map `u ↦ T *ᵥ u + g` associated with iteration matrix `T` and
shift vector `g`. -/
def affineIter {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (g u : ι → ℝ) : ι → ℝ := T *ᵥ u + g

theorem affineIter_def {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (g u : ι → ℝ) :
    affineIter T g u = T *ᵥ u + g := rfl

@[simp, grind =] theorem affineIter_apply {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ)
    (g u : ι → ℝ) : affineIter T g u = T *ᵥ u + g := rfl

/-- With zero shift vector `g = 0`, `affineIter T 0` reduces to multiplication by `T`. -/
theorem affineIter_zero_right {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    affineIter T 0 u = T *ᵥ u := by simp

/-- Exact error recurrence for `affineIter`: around any fixed point `uStar` of `affineIter T g`,
the `m`-step error equals `(T ^ m) *ᵥ (u₀ - uStar)`. -/
theorem affineIter_iterate_sub_of_fixedPt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {g uStar : ι → ℝ} (hfix : affineIter T g uStar = uStar)
    (u₀ : ι → ℝ) (m : ℕ) :
    (affineIter T g)^[m] u₀ - uStar = (T ^ m) *ᵥ (u₀ - uStar) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    conv_lhs => rw [← hfix]
    rw [affineIter_apply, affineIter_apply, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]

/-- An affine map `affineIter T g` is a valid iterator with limit `uStar` if and only if `uStar`
is a fixed point of `affineIter T g` and `T.perronRoot < 1`. -/
theorem isValidIterator_affineIter_iff {ι : Type*} [Fintype ι]
    {T : Matrix ι ι ℝ} {g uStar : ι → ℝ} :
    IsValidIterator (affineIter T g) uStar ↔
      affineIter T g uStar = uStar ∧ T.perronRoot < 1 := by
  classical
  rw [isValidIterator_iff, ← forall_tendsto_pow_mulVec_iff_perronRoot_lt_one]
  refine ⟨fun ⟨hfix, hconv⟩ ↦ ⟨hfix, fun v ↦ ?_⟩, fun ⟨hfix, hpow⟩ ↦ ⟨hfix, fun u₀ ↦ ?_⟩⟩
  · have hsub : Tendsto (fun m : ℕ ↦ (affineIter T g)^[m] (v + uStar) - uStar)
        atTop (nhds 0) := by simpa [sub_self] using (hconv (v + uStar)).sub_const uStar
    exact hsub.congr fun m ↦ by
      rw [affineIter_iterate_sub_of_fixedPt hfix (v + uStar) m, add_sub_cancel_right]
  · rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [affineIter_iterate_sub_of_fixedPt hfix u₀]
    exact hpow (u₀ - uStar)

/-- Whenever `T.perronRoot < 1`, `affineIter T g` is a valid iterator with unique fixed point
`(1 - T)⁻¹ *ᵥ g`. -/
theorem isValidIterator_affineIter_inv_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (h : T.perronRoot < 1) (g : ι → ℝ) :
    IsValidIterator (affineIter T g) ((1 - T)⁻¹ *ᵥ g) := by
  rw [isValidIterator_affineIter_iff]
  refine ⟨?_, h⟩
  have hdet : IsUnit (1 - T).det :=
    (1 - T).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_perronRoot_lt_one h)
  have hinv : (1 - T) * (1 - T)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - T) hdet
  rw [sub_mul, one_mul] at hinv
  have hTinv : T * (1 - T)⁻¹ + 1 = (1 - T)⁻¹ := by
    rw [add_comm, ← sub_eq_iff_eq_add.mp hinv]
  rw [affineIter_apply, Matrix.mulVec_mulVec]
  calc
    (T * (1 - T)⁻¹) *ᵥ g + g = (T * (1 - T)⁻¹) *ᵥ g + (1 : Matrix ι ι ℝ) *ᵥ g := by
      rw [Matrix.one_mulVec]
    _ = (T * (1 - T)⁻¹ + 1) *ᵥ g := (Matrix.add_mulVec _ _ _).symm
    _ = (1 - T)⁻¹ *ᵥ g := by rw [hTinv]

/-- An affine map `affineIter T g` admits a valid fixed point if and only if `T.perronRoot < 1`. -/
theorem hasValidFixedPoint_affineIter_iff {ι : Type*} [Fintype ι]
    {T : Matrix ι ι ℝ} {g : ι → ℝ} :
    HasValidFixedPoint (affineIter T g) ↔ T.perronRoot < 1 := by
  classical
  exact ⟨fun ⟨_, h⟩ ↦ (isValidIterator_affineIter_iff.mp h).2,
    fun h ↦ ⟨(1 - T)⁻¹ *ᵥ g, isValidIterator_affineIter_inv_one_sub h g⟩⟩

end RealSpectralAndIterators

/-! ### 2. Binary boundary masks and discrete Toeplitz / skew-circulant stencils -/

section MasksAndStencils

/-- A vector `g : ι → ℝ` is a binary mask vector if every coordinate is `0` or `1`. -/
def IsBinaryMaskVec {ι : Type*} (g : ι → ℝ) : Prop := ∀ x : ι, g x = 0 ∨ g x = 1

theorem isBinaryMaskVec_def {ι : Type*} (g : ι → ℝ) :
    IsBinaryMaskVec g ↔ ∀ x : ι, g x = 0 ∨ g x = 1 := Iff.rfl

@[simp, grind =] theorem isBinaryMaskVec_iff {ι : Type*} {g : ι → ℝ} :
    IsBinaryMaskVec g ↔ ∀ x : ι, g x = 0 ∨ g x = 1 := Iff.rfl

/-- A matrix `G : Matrix ι ι ℝ` is a binary boundary mask if it is the diagonal matrix of some
binary mask vector `g : ι → ℝ`. -/
def IsBinaryMask {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) : Prop :=
  ∃ g : ι → ℝ, IsBinaryMaskVec g ∧ G = Matrix.diagonal g

theorem isBinaryMask_def {ι : Type*} [DecidableEq ι] (G : Matrix ι ι ℝ) :
    IsBinaryMask G ↔ ∃ g : ι → ℝ, IsBinaryMaskVec g ∧ G = Matrix.diagonal g := Iff.rfl

theorem isBinaryMask_iff {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ} :
    IsBinaryMask G ↔ ∃ g : ι → ℝ, IsBinaryMaskVec g ∧ G = Matrix.diagonal g := Iff.rfl

/-- The zero matrix is a binary boundary mask. -/
@[simp] theorem isBinaryMask_zero {ι : Type*} [DecidableEq ι] :
    IsBinaryMask (0 : Matrix ι ι ℝ) := ⟨0, fun _ ↦ Or.inl rfl, Matrix.diagonal_zero.symm⟩

/-- The identity matrix is a binary boundary mask. -/
@[simp] theorem isBinaryMask_one {ι : Type*} [DecidableEq ι] :
    IsBinaryMask (1 : Matrix ι ι ℝ) := ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, Matrix.diagonal_one.symm⟩

/-- Every binary boundary mask is idempotent (`G * G = G`). -/
theorem IsBinaryMask.mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : G * G = G := by
  obtain ⟨g, hg, rfl⟩ := hG; rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext x; rcases hg x with hx | hx <;> simp [hx]

/-- Every binary boundary mask is symmetric (`Gᵀ = G`). -/
theorem IsBinaryMask.transpose_eq {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : Gᵀ = G := by obtain ⟨g, _, rfl⟩ := hG; exact Matrix.diagonal_transpose g

/-- The complementary boundary projection `1 - G` of a binary boundary mask `G` is also a binary
boundary mask. -/
theorem IsBinaryMask.one_sub {ι : Type*} [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : IsBinaryMask (1 - G) := by
  obtain ⟨g, hg, rfl⟩ := hG
  refine ⟨fun x ↦ 1 - g x, fun x ↦ ?_, by rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]⟩
  rcases hg x with hx | hx <;> simp [hx]

/-- Orthogonal complement identity `(1 - G) * G = 0` for a binary boundary mask `G`. -/
theorem IsBinaryMask.one_sub_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : (1 - G) * G = 0 := by rw [sub_mul, one_mul, hG.mul_self, sub_self]

/-- Orthogonal complement identity `G * (1 - G) = 0` for a binary boundary mask `G`. -/
theorem IsBinaryMask.mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : G * (1 - G) = 0 := by rw [mul_sub, mul_one, hG.mul_self, sub_self]

/-- Every binary boundary mask has Euclidean operator norm at most `1`. -/
theorem IsBinaryMask.l2_opNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : IsBinaryMask G) : ‖G‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hG; rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
  rcases hg x with hx | hx <;> simp [hx]

/-- A binary boundary mask `G` has Euclidean operator norm equal to `1` if and only if at least
one interior node `x : ι` satisfies `G x x = 1`. -/
theorem IsBinaryMask.l2_opNorm_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) : ‖G‖ = 1 ↔ ∃ x : ι, G x x = 1 := by
  refine ⟨fun hnorm ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hG; by_contra hnone; push Not at hnone
    have hg0 : g = 0 := by
      ext x; rcases hg x with hx0 | hx1
      · exact hx0
      · exact False.elim (hnone x (by simpa using hx1))
    rw [hg0] at hnorm; simp at hnorm
  · apply le_antisymm hG.l2_opNorm_le_one; obtain ⟨g, _, rfl⟩ := hG; rw [Matrix.l2_opNorm_diagonal]
    have hgx : g x = 1 := by simpa using hx
    simpa [hgx] using norm_le_pi_norm g x

/-- Off-diagonal finite-difference stencil `D - d • 1` obtained by subtracting central weight `d`
along the main diagonal of `D`. -/
def offDiagStencil {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (d : ℝ) : Matrix ι ι ℝ :=
  D - d • 1

theorem offDiagStencil_def {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ) (d : ℝ) :
    offDiagStencil D d = D - d • 1 := rfl

@[simp, grind =] theorem offDiagStencil_apply {ι : Type*} [DecidableEq ι] (D : Matrix ι ι ℝ)
    (d : ℝ) (i j : ι) : offDiagStencil D d i j = D i j - if i = j then d else 0 := by
  simp [offDiagStencil_def, Matrix.one_apply]

/-- When every diagonal entry of `D` equals `d`, `offDiagStencil D d` has zero diagonal. -/
theorem diag_offDiagStencil_eq_zero {ι : Type*} [DecidableEq ι] {D : Matrix ι ι ℝ} {d : ℝ}
    (hD : ∀ i : ι, D i i = d) : Matrix.diag (offDiagStencil D d) = 0 := by
  ext i; simp [Matrix.diag_apply, hD i]

/-- A real `M × M` matrix `D` is Toeplitz if its entries depend only on the signed index difference
`(j : ℤ) - (i : ℤ)`. -/
def IsToeplitzMatrix {M : ℕ} (D : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∃ τ : ℤ → ℝ, ∀ i j : Fin M, D i j = τ ((j : ℤ) - (i : ℤ))

theorem isToeplitzMatrix_def {M : ℕ} (D : Matrix (Fin M) (Fin M) ℝ) :
    IsToeplitzMatrix D ↔ ∃ τ : ℤ → ℝ, ∀ i j : Fin M, D i j = τ ((j : ℤ) - (i : ℤ)) := Iff.rfl

theorem isToeplitzMatrix_iff {M : ℕ} {D : Matrix (Fin M) (Fin M) ℝ} :
    IsToeplitzMatrix D ↔ ∃ τ : ℤ → ℝ, ∀ i j : Fin M, D i j = τ ((j : ℤ) - (i : ℤ)) := Iff.rfl

/-- Subtracting `d • 1` from a Toeplitz matrix preserves the Toeplitz property. -/
theorem IsToeplitzMatrix.offDiagStencil {M : ℕ} {D : Matrix (Fin M) (Fin M) ℝ}
    (hD : IsToeplitzMatrix D) (d : ℝ) : IsToeplitzMatrix (offDiagStencil D d) := by
  obtain ⟨τ, hτ⟩ := hD
  refine ⟨fun k ↦ τ k - if k = 0 then d else 0, fun i j ↦ ?_⟩
  have heq : ((j : ℤ) - (i : ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff, eq_comm]
  simp [hτ i j, heq]

private def intModFin {M : ℕ} (hM : 0 < M) (k : ℤ) : Fin M :=
  ⟨(k % (M : ℤ)).toNat, by
    have h1 : 0 ≤ k % (M : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private lemma intSub_mod_fin {M : ℕ} (hM : 0 < M) (i j : Fin M) :
    intModFin hM ((j : ℤ) - (i : ℤ)) = j - i := by
  ext; rw [Fin.sub_def]; dsimp only [intModFin]
  have hi := i.isLt; have hj := j.isLt
  by_cases hle : (i : ℕ) ≤ (j : ℕ)
  · have h1 : ((j : ℤ) - (i : ℤ)) % (M : ℤ) = (j : ℤ) - (i : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (M - (i : ℕ) + (j : ℕ)) % M = (j : ℕ) - (i : ℕ) := by
      rw [show M - (i : ℕ) + (j : ℕ) = ((j : ℕ) - (i : ℕ)) + 1 * M by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega
  · have h1 : ((j : ℤ) - (i : ℤ)) % (M : ℤ) = (M : ℤ) + (j : ℤ) - (i : ℤ) := by
      rw [show (j : ℤ) - (i : ℤ) = ((M : ℤ) + (j : ℤ) - (i : ℤ)) + (-1) * (M : ℤ) by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have h2 : (M - (i : ℕ) + (j : ℕ)) % M = M - (i : ℕ) + (j : ℕ) := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega

/-- Every row-circulant matrix on `Fin M` is a Toeplitz matrix. -/
theorem isToeplitzMatrix_rowCirculant {M : ℕ} (a : Fin M → ℝ) :
    IsToeplitzMatrix (Matrix.rowCirculant a) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
  · refine ⟨fun k ↦ a (intModFin hM k), fun i j ↦ ?_⟩
    dsimp only; rw [Matrix.rowCirculant_apply, intSub_mod_fin hM i j]

/-- The `M × M` skew-circulant matrix with first row `a : Fin M → ℝ`, having `(i, j)`-entry
`a (j - i)` for `i ≤ j` and `-a (j - i)` for `j < i`. -/
def skewCirculant {M : ℕ} (a : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun (i j : Fin M) ↦ if (i : ℕ) ≤ (j : ℕ) then a (j - i) else -a (j - i)

theorem skewCirculant_def {M : ℕ} (a : Fin M → ℝ) :
    skewCirculant a =
      Matrix.of fun (i j : Fin M) ↦ if (i : ℕ) ≤ (j : ℕ) then a (j - i) else -a (j - i) := rfl

@[simp, grind =] theorem skewCirculant_apply {M : ℕ} (a : Fin M → ℝ) (i j : Fin M) :
    skewCirculant a i j = if (i : ℕ) ≤ (j : ℕ) then a (j - i) else -a (j - i) := rfl

/-- When `a 0 = 0`, `skewCirculant a` has zero main diagonal. -/
theorem diag_skewCirculant_eq_zero {M : ℕ} [NeZero M] {a : Fin M → ℝ} (ha : a 0 = 0) :
    Matrix.diag (skewCirculant a) = 0 := by ext i; simp [Matrix.diag_apply, ha]

/-- Every skew-circulant matrix on `Fin M` is a Toeplitz matrix. -/
theorem isToeplitzMatrix_skewCirculant {M : ℕ} (a : Fin M → ℝ) :
    IsToeplitzMatrix (skewCirculant a) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
  · refine ⟨fun k ↦ if 0 ≤ k then a (intModFin hM k) else -a (intModFin hM k), fun i j ↦ ?_⟩
    dsimp only; rw [skewCirculant_apply, intSub_mod_fin hM i j]
    by_cases hij : (i : ℕ) ≤ (j : ℕ) <;> simp [hij]

end MasksAndStencils

/-! ### 3. Discretized linear PDE operator and $\theta$-semi-implicit update -/

section SemiImplicitDiag

/-- Diagonal entry `1 - θ * dt * ∑ j : Fin N, a j x * d j / dx ^ p j` of the left-hand diagonal
preconditioner in the $\theta$-semi-implicit splitting at grid node `x : ι`. -/
noncomputable def semiImplicitDiagEntry {ι : Type*} {N : ℕ}
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) (x : ι) : ℝ :=
  1 - θ * dt * ∑ j : Fin N, a j x * d j / dx ^ p j

theorem semiImplicitDiagEntry_def {ι : Type*} {N : ℕ}
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) (x : ι) :
    semiImplicitDiagEntry a d p dx dt θ x =
      1 - θ * dt * ∑ j : Fin N, a j x * d j / dx ^ p j := rfl

/-- Left-hand diagonal preconditioner matrix
`1 - (θ * dt) • ∑ j : Fin N, (1 / dx ^ p j) • (d j • Matrix.diagonal (a j))` of the
$\theta$-semi-implicit linear system. -/
noncomputable def semiImplicitDiagMatrix {ι : Type*} [DecidableEq ι] {N : ℕ}
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) : Matrix ι ι ℝ :=
  1 - (θ * dt) • ∑ j : Fin N, (1 / dx ^ p j) • (d j • Matrix.diagonal (a j))

theorem semiImplicitDiagMatrix_def {ι : Type*} [DecidableEq ι] {N : ℕ}
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) :
    semiImplicitDiagMatrix a d p dx dt θ =
      1 - (θ * dt) • ∑ j : Fin N, (1 / dx ^ p j) • (d j • Matrix.diagonal (a j)) := rfl

/-- The semi-implicit preconditioner `semiImplicitDiagMatrix` equals the diagonal matrix with
diagonal vector `semiImplicitDiagEntry`. -/
theorem semiImplicitDiagMatrix_eq_diagonal {ι : Type*} [DecidableEq ι] {N : ℕ}
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) :
    semiImplicitDiagMatrix a d p dx dt θ =
      Matrix.diagonal (semiImplicitDiagEntry a d p dx dt θ) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [semiImplicitDiagMatrix_def, semiImplicitDiagEntry_def, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · simp [semiImplicitDiagMatrix_def, Matrix.sum_apply, Matrix.one_apply_ne hxy,
      Matrix.diagonal_apply_ne _ hxy]

end SemiImplicitDiag

section SemiImplicitScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- Matrix of the discretized spatial differential operator
`∑ i : Fin N, (1 / dx ^ p i) • (Matrix.diagonal (a i) * D i)`. -/
noncomputable def spatialOpMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (dx : ℝ) : Matrix ι ι ℝ := ∑ i : Fin N, (1 / dx ^ p i) • (Matrix.diagonal (a i) * D i)
theorem spatialOpMatrix_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (dx : ℝ) : spatialOpMatrix D a p dx =
      ∑ i : Fin N, (1 / dx ^ p i) • (Matrix.diagonal (a i) * D i) := rfl

/-- Action of the discretized spatial differential operator `spatialOpMatrix D a p dx` on a state
vector `u : ι → ℝ`. -/
noncomputable def spatialOp (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (dx : ℝ) (u : ι → ℝ) : ι → ℝ := spatialOpMatrix D a p dx *ᵥ u
theorem spatialOp_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ) (dx : ℝ)
    (u : ι → ℝ) : spatialOp D a p dx u = spatialOpMatrix D a p dx *ᵥ u := rfl
@[simp, grind =] theorem spatialOp_apply (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (p : Fin N → ℕ) (dx : ℝ) (u : ι → ℝ) : spatialOp D a p dx u = spatialOpMatrix D a p dx *ᵥ u :=
  rfl

/-- The diagonal preconditioner `semiImplicitDiagMatrix` is nonsingular if and only if every
diagonal entry `semiImplicitDiagEntry a d p dx dt θ x` is nonzero. -/
theorem isUnit_semiImplicitDiagMatrix_iff (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ)
    (dx dt θ : ℝ) : IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ↔
      ∀ x : ι, semiImplicitDiagEntry a d p dx dt θ x ≠ 0 := by
  rw [semiImplicitDiagMatrix_eq_diagonal, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact ⟨fun h x ↦ h x (Finset.mem_univ x), fun h x _ ↦ h x⟩

/-- Explicit source vector `(1 + ((1 - θ) * dt) • spatialOpMatrix D a p dx) *ᵥ u_t` arising from
the time-$t$ state `u_t` in the $\theta$-semi-implicit update. -/
noncomputable def semiImplicitRhsSource (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t : ι → ℝ) : ι → ℝ :=
  (1 + ((1 - θ) * dt) • spatialOpMatrix D a p dx) *ᵥ u_t
theorem semiImplicitRhsSource_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (p : Fin N → ℕ)
    (dx dt θ : ℝ) (u_t : ι → ℝ) : semiImplicitRhsSource D a p dx dt θ u_t =
      (1 + ((1 - θ) * dt) • spatialOpMatrix D a p dx) *ᵥ u_t := rfl

private lemma semiImplicitDiagMatrix_sub_offDiag_sum (D : Fin N → Matrix ι ι ℝ)
    (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) :
    semiImplicitDiagMatrix a d p dx dt θ - (θ * dt) • ∑ i : Fin N,
        (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i)) =
      1 - (θ * dt) • spatialOpMatrix D a p dx := by
  rw [semiImplicitDiagMatrix_def, spatialOpMatrix_def, sub_sub, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_add, offDiagStencil_def, Matrix.mul_sub, mul_smul_comm, Matrix.mul_one,
    add_comm (d i • Matrix.diagonal (a i)), sub_add_cancel]

private lemma semiImplicit_coord_iff (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {dx dt θ : ℝ} (hdt : dt ≠ 0) (u_t uNext : ι → ℝ) (x : ι) :
    ((1 / dt) • (uNext - u_t)) x =
        (θ • spatialOp D a p dx uNext + (1 - θ) • spatialOp D a p dx u_t) x ↔
      (semiImplicitDiagMatrix a d p dx dt θ *ᵥ uNext) x =
        (((θ * dt) • ∑ i : Fin N,
            (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ uNext +
          semiImplicitRhsSource D a p dx dt θ u_t) x := by
  have hsplit := congr_fun (congr_arg (· *ᵥ uNext)
    (semiImplicitDiagMatrix_sub_offDiag_sum D a d p dx dt θ)) x
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hsplit
  have hrhs : (semiImplicitRhsSource D a p dx dt θ u_t) x =
      u_t x + (1 - θ) * dt * (spatialOpMatrix D a p dx *ᵥ u_t) x := by
    simp [semiImplicitRhsSource_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Matrix.smul_mulVec, smul_eq_mul,
    spatialOp_apply, hrhs]
  constructor <;> intro h
  · have hmul := congr_arg (dt * ·) h
    have hdt1 : dt * (1 / dt * (uNext x - u_t x)) = uNext x - u_t x := by field_simp [hdt]
    rw [hdt1] at hmul; linarith [hsplit, hmul]
  · have hlin : uNext x - u_t x = dt * (θ * (spatialOpMatrix D a p dx *ᵥ uNext) x +
          (1 - θ) * (spatialOpMatrix D a p dx *ᵥ u_t) x) := by linarith [hsplit, h]
    calc
      1 / dt * (uNext x - u_t x) = 1 / dt * (dt * (θ * (spatialOpMatrix D a p dx *ᵥ uNext) x +
              (1 - θ) * (spatialOpMatrix D a p dx *ᵥ u_t) x)) := by rw [hlin]
      _ = θ * (spatialOpMatrix D a p dx *ᵥ uNext) x +
            (1 - θ) * (spatialOpMatrix D a p dx *ᵥ u_t) x := by field_simp [hdt]

/-- Exact equivalence, for nonzero time step `dt ≠ 0`, between the $\theta$-semi-implicit finite
difference update `(1 / dt) • (uNext - u_t) = θ • spatialOp ... uNext + (1 - θ) • spatialOp ... u_t`
and its diagonal/off-diagonal linear system splitting. -/
theorem semiImplicit_step_iff_split_eq {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ}
    (d : Fin N → ℝ) {p : Fin N → ℕ} {dx dt θ : ℝ} (hdt : dt ≠ 0) {u_t uNext : ι → ℝ} :
    (1 / dt) • (uNext - u_t) =
        θ • spatialOp D a p dx uNext + (1 - θ) • spatialOp D a p dx u_t ↔
      semiImplicitDiagMatrix a d p dx dt θ *ᵥ uNext =
        ((θ * dt) • ∑ i : Fin N,
          (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ uNext +
          semiImplicitRhsSource D a p dx dt θ u_t := by
  simp_rw [funext_iff, semiImplicit_coord_iff D a d p hdt u_t uNext]

/-- Preconditioned diagonal multiplier
`(semiImplicitDiagMatrix a d p dx dt θ)⁻¹ * ((θ * dt / dx ^ p i) • Matrix.diagonal (a i))`
associated with the $i$-th differential operator. -/
noncomputable def semiImplicitLambda (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ)
    (dx dt θ : ℝ) (i : Fin N) : Matrix ι ι ℝ :=
  (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ * ((θ * dt / dx ^ p i) • Matrix.diagonal (a i))

theorem semiImplicitLambda_def (a : Fin N → ι → ℝ) (d : Fin N → ℝ) (p : Fin N → ℕ)
    (dx dt θ : ℝ) (i : Fin N) : semiImplicitLambda a d p dx dt θ i =
      (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ * ((θ * dt / dx ^ p i) • Matrix.diagonal (a i)) :=
  rfl

/-- When `semiImplicitDiagMatrix` is nonsingular, `semiImplicitLambda` is the diagonal matrix with
entries `(θ * dt * a i x / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x`. -/
theorem semiImplicitLambda_eq_diagonal {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {dx dt θ : ℝ} (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ)) (i : Fin N) :
    semiImplicitLambda a d p dx dt θ i = Matrix.diagonal fun x ↦
      (θ * dt * a i x / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x := by
  have hne : ∀ x : ι, semiImplicitDiagEntry a d p dx dt θ x ≠ 0 :=
    (isUnit_semiImplicitDiagMatrix_iff a d p dx dt θ).mp hM
  have hinv_right : Matrix.diagonal (semiImplicitDiagEntry a d p dx dt θ) *
      Matrix.diagonal (fun x ↦ (semiImplicitDiagEntry a d p dx dt θ x)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext x; exact mul_inv_cancel₀ (hne x)
  rw [semiImplicitLambda_def, semiImplicitDiagMatrix_eq_diagonal,
    Matrix.inv_eq_right_inv hinv_right, ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- When `semiImplicitDiagMatrix` is nonsingular, the Euclidean operator norm of
`semiImplicitLambda` equals the sup norm of its diagonal entries. -/
theorem l2_opNorm_semiImplicitLambda {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ}
    {dx dt θ : ℝ} (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ)) (i : Fin N) :
    ‖semiImplicitLambda a d p dx dt θ i‖ =
      ‖fun x : ι ↦ (θ * dt * a i x / dx ^ p i) / semiImplicitDiagEntry a d p dx dt θ x‖ := by
  rw [semiImplicitLambda_eq_diagonal hM i, Matrix.l2_opNorm_diagonal]

/-- Preconditioned source vector `(semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ semiImplicitRhsSource`
independent of the inner iteration index $m$. -/
noncomputable def semiImplicitTildeC (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t : ι → ℝ) : ι → ℝ :=
  (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ semiImplicitRhsSource D a p dx dt θ u_t
theorem semiImplicitTildeC_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (dx dt θ : ℝ) (u_t : ι → ℝ) : semiImplicitTildeC D a d p dx dt θ u_t =
      (semiImplicitDiagMatrix a d p dx dt θ)⁻¹ *ᵥ semiImplicitRhsSource D a p dx dt θ u_t := rfl

/-- Boundary-projected iteration matrix
`G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)` of the standard
semi-implicit solver. -/
noncomputable def semiImplicitIterMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) : Matrix ι ι ℝ :=
  G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)
theorem semiImplicitIterMatrix_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) : semiImplicitIterMatrix D a d p G dx dt θ =
      G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i) := rfl

/-- Boundary-projected shift vector
`G *ᵥ semiImplicitTildeC D a d p dx dt θ u_t + (1 - G) *ᵥ bNext` of the standard semi-implicit
solver. -/
noncomputable def semiImplicitIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) : ι → ℝ :=
  G *ᵥ semiImplicitTildeC D a d p dx dt θ u_t + (1 - G) *ᵥ bNext
theorem semiImplicitIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    semiImplicitIterConst D a d p G dx dt θ u_t bNext =
      G *ᵥ semiImplicitTildeC D a d p dx dt θ u_t + (1 - G) *ᵥ bNext := rfl

/-- Standard boundary-projected semi-implicit affine iterator `u ↦ L *ᵥ u + k` enforcing Dirichlet
boundary data `bNext` on the complement of `G`. -/
noncomputable def semiImplicitIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) : ι → ℝ :=
  affineIter (semiImplicitIterMatrix D a d p G dx dt θ)
    (semiImplicitIterConst D a d p G dx dt θ u_t bNext) u
theorem semiImplicitIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ) :
    semiImplicitIter D a d p G dx dt θ u_t bNext =
      affineIter (semiImplicitIterMatrix D a d p G dx dt θ)
        (semiImplicitIterConst D a d p G dx dt θ u_t bNext) := rfl
@[simp, grind =] theorem semiImplicitIter_apply (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    semiImplicitIter D a d p G dx dt θ u_t bNext u =
      semiImplicitIterMatrix D a d p G dx dt θ *ᵥ u +
        semiImplicitIterConst D a d p G dx dt θ u_t bNext := rfl

/-- Explicit Dirichlet projection form of `semiImplicitIter`: `G` projects the interior update and
`1 - G` imposes the boundary vector `bNext`. -/
theorem semiImplicitIter_eq_projection_step (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext u : ι → ℝ) :
    semiImplicitIter D a d p G dx dt θ u_t bNext u =
      G *ᵥ ((∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)) *ᵥ u +
          semiImplicitTildeC D a d p dx dt θ u_t) +
        (1 - G) *ᵥ bNext := by
  rw [semiImplicitIter_apply, semiImplicitIterMatrix_def, semiImplicitIterConst_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Left-absorption identity `G * L = L` for `semiImplicitIterMatrix` whenever `G` is idempotent. -/
theorem mul_semiImplicitIterMatrix_of_mul_self (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : G * G = G) (dx dt θ : ℝ) :
    G * semiImplicitIterMatrix D a d p G dx dt θ = semiImplicitIterMatrix D a d p G dx dt θ := by
  rw [semiImplicitIterMatrix_def, ← Matrix.mul_assoc, hG]

/-- On the boundary subspace projected by `1 - G` for a binary mask `G`, one step of
`semiImplicitIter` agrees with `(1 - G) *ᵥ bNext`. -/
theorem one_sub_mulVec_semiImplicitIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ)
    (d : Fin N → ℝ) (p : Fin N → ℕ) {G : Matrix ι ι ℝ} (hG : IsBinaryMask G) (dx dt θ : ℝ)
    (u_t bNext u : ι → ℝ) :
    (1 - G) *ᵥ semiImplicitIter D a d p G dx dt θ u_t bNext u = (1 - G) *ᵥ bNext := by
  rw [semiImplicitIter_eq_projection_step, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    hG.one_sub_mul_self, Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, hG.one_sub.mul_self]

/-- When `G` is a binary boundary mask and `semiImplicitDiagMatrix` is nonsingular, `u` is a fixed
point of `semiImplicitIter` if and only if `u` satisfies the split semi-implicit linear system on
the interior (`G`) and matches `bNext` on the boundary (`1 - G`). -/
theorem semiImplicitIter_fixedPt_iff_interior_and_boundary {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ)) (u_t bNext u : ι → ℝ) :
    semiImplicitIter D a d p G dx dt θ u_t bNext u = u ↔
      G *ᵥ (semiImplicitDiagMatrix a d p dx dt θ *ᵥ u) =
        G *ᵥ (((θ * dt) • ∑ i : Fin N,
            (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ u +
          semiImplicitRhsSource D a p dx dt θ u_t) ∧
      (1 - G) *ᵥ u = (1 - G) *ᵥ bNext := by
  set M := semiImplicitDiagMatrix a d p dx dt θ
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hMG : M * G = G * M := by
    obtain ⟨g, _, rfl⟩ := hG
    rw [show M = Matrix.diagonal (semiImplicitDiagEntry a d p dx dt θ) from
      semiImplicitDiagMatrix_eq_diagonal a d p dx dt θ]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext x; exact mul_comm _ _
  have hMrhs : M *ᵥ ((∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *
        offDiagStencil (D i) (d i)) *ᵥ u + semiImplicitTildeC D a d p dx dt θ u_t) =
      ((θ * dt) • ∑ i : Fin N,
        (1 / dx ^ p i) • (Matrix.diagonal (a i) * offDiagStencil (D i) (d i))) *ᵥ u +
        semiImplicitRhsSource D a p dx dt θ u_t := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Finset.mul_sum, semiImplicitTildeC_def,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [semiImplicitLambda_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mul, smul_mul_assoc, smul_smul]
    congr 1; ring
  have hproj : ∀ w : ι → ℝ, w = u ↔ G *ᵥ w = G *ᵥ u ∧ (1 - G) *ᵥ w = (1 - G) *ᵥ u := fun w ↦
    ⟨fun hw ↦ ⟨hw ▸ rfl, hw ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ by
      have hsum : ∀ v : ι → ℝ, G *ᵥ v + (1 - G) *ᵥ v = v := fun v ↦ by
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      rw [← hsum w, h1, h2, hsum u]⟩
  rw [hproj, one_sub_mulVec_semiImplicitIter D a d p hG dx dt θ u_t bNext u,
    eq_comm (b := (1 - G) *ᵥ u)]
  refine and_congr_left fun _ ↦ ?_
  rw [semiImplicitIter_eq_projection_step, Matrix.mulVec_add, Matrix.mulVec_mulVec, hG.mul_self,
    Matrix.mulVec_mulVec, hG.mul_one_sub, Matrix.zero_mulVec, add_zero]
  set q := (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * offDiagStencil (D i) (d i)) *ᵥ u +
    semiImplicitTildeC D a d p dx dt θ u_t
  rw [← hMrhs]; refine ⟨fun hGq ↦ ?_, fun hGM ↦ ?_⟩
  · have h := congr_arg (M *ᵥ ·) hGq.symm
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec] at h
  · have hMcomm : M *ᵥ (G *ᵥ u) = M *ᵥ (G *ᵥ q) := by
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMG, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    have hinv := congr_arg (M⁻¹ *ᵥ ·) hMcomm.symm
    rwa [Matrix.mulVec_mulVec (G *ᵥ q) M⁻¹ M, Matrix.mulVec_mulVec (G *ᵥ u) M⁻¹ M,
      Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hinv

/-- For nonzero time step `dt ≠ 0`, nonsingular `semiImplicitDiagMatrix`, and binary boundary mask
`G`, fixed points of `semiImplicitIter` are exactly the states satisfying the $\theta$-semi-implicit
PDE update on the interior (`G`) and the Dirichlet boundary condition `bNext` on `1 - G`. -/
theorem semiImplicitIter_fixedPt_iff_pde_and_boundary {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} (hG : IsBinaryMask G)
    {dx dt θ : ℝ} (hdt : dt ≠ 0) (hM : IsUnit (semiImplicitDiagMatrix a d p dx dt θ))
    (u_t bNext u : ι → ℝ) :
    semiImplicitIter D a d p G dx dt θ u_t bNext u = u ↔
      G *ᵥ ((1 / dt) • (u - u_t)) =
        G *ᵥ (θ • spatialOp D a p dx u + (1 - θ) • spatialOp D a p dx u_t) ∧
      (1 - G) *ᵥ u = (1 - G) *ᵥ bNext := by
  rw [semiImplicitIter_fixedPt_iff_interior_and_boundary hG hM u_t bNext u]
  refine and_congr_left fun _ ↦ ?_
  obtain ⟨g, _, rfl⟩ := hG; simp_rw [funext_iff, Matrix.mulVec_diagonal]
  refine forall_congr' fun x ↦ ?_
  by_cases hgx : g x = 0
  · simp [hgx]
  · simp only [mul_eq_mul_left_iff, hgx, or_false]
    exact (semiImplicit_coord_iff D a d p hdt u_t u x).symm

end SemiImplicitScheme

/-! ### 4. Trainable neural iterator, affine representation, and fixed-point preservation -/

private lemma sum_mulVec_eq {ι : Type*} [Fintype ι] {N : ℕ} (M : Fin N → Matrix ι ι ℝ)
    (v : ι → ℝ) : (∑ i : Fin N, M i) *ᵥ v = ∑ i : Fin N, M i *ᵥ v := by
  ext x; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

section NeuralSolver

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- General trainable semi-implicit neural iterator
`Ψ u + G *ᵥ ∑ i : Fin N, semiImplicitLambda ... i *ᵥ H i (Ψ u - u)` parameterized by correction
maps `H : Fin N → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def neuralMapIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) : ι → ℝ :=
  semiImplicitIter D a d p G dx dt θ u_t bNext u + G *ᵥ ∑ i : Fin N,
    semiImplicitLambda a d p dx dt θ i *ᵥ H i (semiImplicitIter D a d p G dx dt θ u_t bNext u - u)
theorem neuralMapIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → (ι → ℝ) → (ι → ℝ)) (u : ι → ℝ) :
    neuralMapIter D a d p G dx dt θ u_t bNext H u = semiImplicitIter D a d p G dx dt θ u_t bNext u +
      G *ᵥ ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *ᵥ
        H i (semiImplicitIter D a d p G dx dt θ u_t bNext u - u) := rfl

/-- Linear neural iteration matrix
`L + G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i * (L - 1)`, where
`L = semiImplicitIterMatrix D a d p G dx dt θ`. -/
noncomputable def neuralIterMatrix (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (H : Fin N → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  semiImplicitIterMatrix D a d p G dx dt θ + G * ∑ i : Fin N,
    semiImplicitLambda a d p dx dt θ i * H i * (semiImplicitIterMatrix D a d p G dx dt θ - 1)
theorem neuralIterMatrix_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (H : Fin N → Matrix ι ι ℝ) :
    neuralIterMatrix D a d p G dx dt θ H = semiImplicitIterMatrix D a d p G dx dt θ +
      G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i *
        (semiImplicitIterMatrix D a d p G dx dt θ - 1) := rfl

/-- Constant shift vector `k + (G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ k` of
the linear neural iterator, where `k = semiImplicitIterConst D a d p G dx dt θ u_t bNext`. -/
noncomputable def neuralIterConst (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) : ι → ℝ :=
  semiImplicitIterConst D a d p G dx dt θ u_t bNext +
    (G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ
      semiImplicitIterConst D a d p G dx dt θ u_t bNext
theorem neuralIterConst_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) : neuralIterConst D a d p G dx dt θ u_t bNext H =
      semiImplicitIterConst D a d p G dx dt θ u_t bNext +
        (G * ∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ
          semiImplicitIterConst D a d p G dx dt θ u_t bNext := rfl

/-- Linear semi-implicit neural iterator obtained by specializing `neuralMapIter` to linear matrix
operators `fun i w ↦ H i *ᵥ w`. -/
noncomputable def neuralIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) : ι → ℝ :=
  neuralMapIter D a d p G dx dt θ u_t bNext (fun i w ↦ H i *ᵥ w) u
theorem neuralIter_def (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) : neuralIter D a d p G dx dt θ u_t bNext H u =
      neuralMapIter D a d p G dx dt θ u_t bNext (fun i w ↦ H i *ᵥ w) u := rfl

/-- Affine representation `neuralIter ... u = neuralIterMatrix ... *ᵥ u + neuralIterConst ...` of
the linear semi-implicit neural iterator. -/
theorem neuralIter_eq_affineIter (D : Fin N → Matrix ι ι ℝ) (a : Fin N → ι → ℝ) (d : Fin N → ℝ)
    (p : Fin N → ℕ) (G : Matrix ι ι ℝ) (dx dt θ : ℝ) (u_t bNext : ι → ℝ)
    (H : Fin N → Matrix ι ι ℝ) (u : ι → ℝ) :
    neuralIter D a d p G dx dt θ u_t bNext H u =
      affineIter (neuralIterMatrix D a d p G dx dt θ H)
        (neuralIterConst D a d p G dx dt θ u_t bNext H) u := by
  set L := semiImplicitIterMatrix D a d p G dx dt θ
  set k := semiImplicitIterConst D a d p G dx dt θ u_t bNext
  rw [neuralIter_def, neuralMapIter_def, semiImplicitIter_apply, affineIter_apply,
    neuralIterMatrix_def, neuralIterConst_def]
  have hw : L *ᵥ u + k - u = (L - 1) *ᵥ u + k := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hsum : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *ᵥ (H i *ᵥ (L *ᵥ u + k - u))) =
      (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i * (L - 1)) *ᵥ u +
        (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i * H i) *ᵥ k := by
    rw [hw, sum_mulVec_eq, sum_mulVec_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec]; abel

/-- Fixed-point preservation for the general neural iterator: if every learnable operator `H i`
maps `0` to `0`, then any fixed point `uStar` of `semiImplicitIter` is also a fixed point of
`neuralMapIter`. -/
theorem neuralMapIter_fixedPt_of_semiImplicitIter_fixedPt {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t bNext uStar : ι → ℝ} {H : Fin N → (ι → ℝ) → (ι → ℝ)} (hH : ∀ i : Fin N, H i 0 = 0)
    (hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar) :
    neuralMapIter D a d p G dx dt θ u_t bNext H uStar = uStar := by
  rw [neuralMapIter_def, hfix, sub_self]
  have hzero : (∑ i : Fin N, semiImplicitLambda a d p dx dt θ i *ᵥ H i 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hH i, Matrix.mulVec_zero]
  rw [hzero, Matrix.mulVec_zero, add_zero]

/-- Fixed-point preservation for the linear neural iterator: for any family of matrices
`H : Fin N → Matrix ι ι ℝ`, every fixed point `uStar` of `semiImplicitIter` is also a fixed point
of `neuralIter`. -/
theorem neuralIter_fixedPt_of_semiImplicitIter_fixedPt {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t bNext uStar : ι → ℝ} (H : Fin N → Matrix ι ι ℝ)
    (hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar) :
    neuralIter D a d p G dx dt θ u_t bNext H uStar = uStar :=
  neuralMapIter_fixedPt_of_semiImplicitIter_fixedPt (fun i ↦ Matrix.mulVec_zero (H i)) hfix

/-- Around any fixed point `uStar` of `semiImplicitIter`, the linear neural iterator `neuralIter`
is a valid iterator with limit `uStar` if and only if `(neuralIterMatrix ... H).perronRoot < 1`. -/
theorem isValidIterator_neuralIter_iff_perronRoot_lt_one {D : Fin N → Matrix ι ι ℝ}
    {a : Fin N → ι → ℝ} {d : Fin N → ℝ} {p : Fin N → ℕ} {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {u_t bNext uStar : ι → ℝ} (H : Fin N → Matrix ι ι ℝ)
    (hfix : semiImplicitIter D a d p G dx dt θ u_t bNext uStar = uStar) :
    IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar ↔
      (neuralIterMatrix D a d p G dx dt θ H).perronRoot < 1 := by
  have hfn : neuralIter D a d p G dx dt θ u_t bNext H = affineIter
      (neuralIterMatrix D a d p G dx dt θ H) (neuralIterConst D a d p G dx dt θ u_t bNext H) :=
    funext (neuralIter_eq_affineIter D a d p G dx dt θ u_t bNext H)
  have hfix' : affineIter (neuralIterMatrix D a d p G dx dt θ H)
      (neuralIterConst D a d p G dx dt θ u_t bNext H) uStar = uStar := by
    rw [← hfn]; exact neuralIter_fixedPt_of_semiImplicitIter_fixedPt H hfix
  rw [hfn, isValidIterator_affineIter_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfix', h⟩⟩

end NeuralSolver

end Papers.arxiv_2109_01467
