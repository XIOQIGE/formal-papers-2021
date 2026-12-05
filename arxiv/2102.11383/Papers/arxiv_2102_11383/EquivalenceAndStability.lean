module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11383.SchemeAndConservation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Semi-Discrete Equivalence of GEL DG and EL DG Schemes (Linear and Nonlinear)

Formalization of Section 3.2 (Theorem 3.4 and Remark 3.4) of `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and Jing-Mei
Qiu) in Lean 4 under standard Lean axioms.

## Main declarations

* **Petrov–Galerkin mass-matrix time derivatives**: `hasDerivAt_geldgNormMassMatrix`,
  `hasDerivAt_geldgMassMatrix`.
* **Linear semi-discrete equivalence of GEL DG and EL DG (Theorem 3.4)**:
  `geldgNormMassMatrix_inv_mulVec_deriv_test`,
  `geldgNormMassMatrix_inv_sub_stiffness_eq_eldgStiffnessMatrix`,
  `geldgNormMassMatrix_inv_sub_spatialRHS_eq_eldgSpatialRHS`,
  `isSemiDiscreteGELDG_iff_isSemiDiscreteELDG`.
* **Nonlinear semi-discrete equivalence of GEL DG and EL DG (Remark 3.4)**:
  `nonlinearInterfaceNumFlux`, `geldgNonlinearSpatialRHS`, `eldgNonlinearSpatialRHS`,
  `IsSemiDiscreteNonlinearGELDG`, `IsSemiDiscreteNonlinearELDG`,
  `geldgNormMassMatrix_inv_sub_nonlinearSpatialRHS_eq`,
  `isSemiDiscreteNonlinearGELDG_iff_isSemiDiscreteNonlinearELDG`.

## Source correspondence

* `algorithm_Q1.tex:1053–1134` (`\label{prop: equiv}`, `\label{mol_2ELDG}`,
  `\label{matrix form: semi-equivalence of ELDG}`, `\label{matrix form: semi-equivalence of GELDG}`,
  `\label{matrix form1: semi-equivalence of GELDG}`,
  `\label{transmision between basis function and test function}`):
  `hasDerivAt_geldgNormMassMatrix`, `hasDerivAt_geldgMassMatrix`,
  `geldgNormMassMatrix_inv_sub_stiffness_eq_eldgStiffnessMatrix`,
  `geldgNormMassMatrix_inv_sub_spatialRHS_eq_eldgSpatialRHS`,
  `isSemiDiscreteGELDG_iff_isSemiDiscreteELDG`.
* `algorithm_Q1.tex:1136–1138` (Remark 3.4):
  `nonlinearInterfaceNumFlux`, `geldgNonlinearSpatialRHS`, `eldgNonlinearSpatialRHS`,
  `IsSemiDiscreteNonlinearGELDG`, `IsSemiDiscreteNonlinearELDG`,
  `geldgNormMassMatrix_inv_sub_nonlinearSpatialRHS_eq`,
  `isSemiDiscreteNonlinearGELDG_iff_isSemiDiscreteNonlinearELDG`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Polynomial Matrix

namespace Papers.arxiv_2102_11383

/-! ### 1. Shared calculus and Bessel $L^2$ helpers -/

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma dynLeft_lt_dynRight_of_pos {N : ℕ} {D : DynamicMesh1D N} {j : Fin N} {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) : D.dynLeft j t < D.dynRight j t :=
  sub_pos.mp (D.dynCellWidth_def j t ▸ hw)

private lemma hasDerivAt_det_matrix {n : ℕ} {M M' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (M' t₀ i j) t₀) :
    ∃ dDet : ℝ, HasDerivAt (fun τ ↦ (M τ).det) dDet t₀ := by
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun τ ↦ M τ i j) t₀ :=
    fun i j ↦ (hM i j).differentiableAt
  have hdet : DifferentiableAt ℝ (fun τ ↦ (M τ).det) t₀ := by
    simp only [Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
    fun_prop
  exact ⟨_, hdet.hasDerivAt⟩

private lemma hasDerivWithinAt_matrix_inv_mulVec {n : ℕ}
    {M M' : ℝ → Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {y' : Fin n → ℝ}
    {s : Set ℝ} {t₀ : ℝ} (hs : UniqueDiffWithinAt ℝ s t₀)
    (hM : ∀ i j, HasDerivAt (fun τ ↦ M τ i j) (M' t₀ i j) t₀)
    (hunit : IsUnit (M t₀))
    (hy : ∀ i, HasDerivWithinAt (fun τ ↦ ((M τ).mulVec (x τ)) i) (y' i) s t₀) :
    ∀ i, HasDerivWithinAt (fun τ ↦ x τ i)
      (((M t₀)⁻¹.mulVec (y' - (M' t₀).mulVec (x t₀))) i) s t₀ := by
  have hdet0 : (M t₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  obtain ⟨_, hdet_deriv⟩ := hasDerivAt_det_matrix hM
  have hdiff_entry : ∀ i j, DifferentiableAt ℝ (fun τ ↦ M τ i j) t₀ :=
    fun i j ↦ (hM i j).differentiableAt
  have hdiff_adj : ∀ i j, DifferentiableAt ℝ (fun τ ↦ (M τ).adjugate i j) t₀ := by
    intro i j
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_smul ?_ _
    have h_upd : ∀ r : Fin n,
        DifferentiableAt ℝ
          (fun τ ↦ if σ r = j then (Pi.single i (1 : ℝ) : Fin n → ℝ) r else M τ (σ r) r) t₀ :=
      fun r ↦ by split_ifs <;> [exact differentiableAt_const _; exact hdiff_entry _ _]
    simp only [Matrix.updateRow_apply]
    fun_prop
  have hdiff_inv : ∀ i j, DifferentiableAt ℝ (fun τ ↦ (M τ)⁻¹ i j) t₀ := by
    intro i j
    have hinv_eq : (fun τ ↦ (M τ)⁻¹ i j) =
        fun τ ↦ (M τ).det⁻¹ * (M τ).adjugate i j := funext fun τ ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hdet_deriv.differentiableAt.inv hdet0).mul (hdiff_adj i j)
  have hev_det : ∀ᶠ τ in 𝓝 t₀, (M τ).det ≠ 0 :=
    hdet_deriv.continuousAt.eventually_ne hdet0
  have hx_eq : ∀ᶠ τ in 𝓝 t₀, ∀ i,
      x τ i = ∑ j : Fin n, (M τ)⁻¹ i j * ((M τ).mulVec (x τ)) j := by
    filter_upwards [hev_det] with τ hτ i
    have hinv : (M τ)⁻¹ * M τ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hτ)
    have hmul := congrFun (Matrix.mulVec_mulVec (x τ) (M τ)⁻¹ (M τ)) i
    rw [hinv, Matrix.one_mulVec] at hmul
    simpa [Matrix.mulVec, dotProduct] using hmul.symm
  have hx_diff : ∀ i, DifferentiableWithinAt ℝ (fun τ ↦ x τ i) s t₀ := by
    intro i
    have hsum : DifferentiableWithinAt ℝ
        (fun τ ↦ ∑ j : Fin n, (M τ)⁻¹ i j * ((M τ).mulVec (x τ)) j) s t₀ :=
      DifferentiableWithinAt.fun_sum fun j _ ↦
        (hdiff_inv i j).differentiableWithinAt.mul (hy j).differentiableWithinAt
    exact hsum.congr_of_eventuallyEq (hx_eq.filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h i)
      (hx_eq.self_of_nhds i)
  set x' : Fin n → ℝ := fun i ↦ derivWithin (fun τ ↦ x τ i) s t₀
  have hx_deriv : ∀ i, HasDerivWithinAt (fun τ ↦ x τ i) (x' i) s t₀ :=
    fun i ↦ (hx_diff i).hasDerivWithinAt
  have hprod : ∀ i, ((M' t₀).mulVec (x t₀)) i + ((M t₀).mulVec x') i = y' i := by
    intro i
    have hd1 : HasDerivWithinAt (fun τ ↦ ∑ j : Fin n, M τ i j * x τ j)
        (∑ j : Fin n, (M' t₀ i j * x t₀ j + M t₀ i j * x' j)) s t₀ :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hM i j).hasDerivWithinAt.mul (hx_deriv j)
    have hd2 : HasDerivWithinAt (fun τ ↦ ∑ j : Fin n, M τ i j * x τ j) (y' i) s t₀ := by
      simpa only [Matrix.mulVec, dotProduct] using hy i
    have heq := UniqueDiffWithinAt.eq_deriv s hs hd1 hd2
    simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using heq
  have hx'_eq : x' = (M t₀)⁻¹.mulVec (y' - (M' t₀).mulVec (x t₀)) := by
    have hvec : (M t₀).mulVec x' = y' - (M' t₀).mulVec (x t₀) := by
      ext i; simp only [Pi.sub_apply]; linarith [hprod i]
    rw [← hvec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  intro i
  simpa [hx'_eq] using hx_deriv i

private lemma integral_modalEval_modalProject_sq_le_of_integrable {a b : ℝ} (hab : a < b)
    (k : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b) :
    ∫ x in a..b, (modalEval a b (modalProject a b k f) x) ^ 2 ≤ ∫ x in a..b, (f x) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set U : Fin (k + 1) → ℝ := modalProject a b k f
  set P : ℝ → ℝ := modalEval a b U
  have hP_cont : Continuous P := by
    rw [show P = fun x ↦ (modalPoly a b U).eval x from funext fun x ↦ (eval_modalPoly a b U x).symm]
    exact poly_eval_continuous _
  have hcross : ∫ x in a..b, f x * P x = ∫ x in a..b, (P x) ^ 2 := by
    have hfun : ∀ x : ℝ, f x * P x =
        ∑ m : Fin (k + 1), U m * (f x * (cellLegendrePoly a b m.val).eval x) := fun x ↦ by
      simp only [P, modalEval_def, Finset.mul_sum]; congr 1; ext m; ring
    simp_rw [hfun]
    have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))),
        IntervalIntegrable (fun x : ℝ ↦ U m * (f x * (cellLegendrePoly a b m.val).eval x))
          volume a b := fun m _ ↦
      (hf.mul_continuousOn (poly_eval_continuous _).continuousOn).const_mul (U m)
    rw [intervalIntegral.integral_finsetSum hint_m, integral_modalEval_sq hab U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      ← mul_inv_cancel_left₀ hba (∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x)]
    change U m * ((b - a) * U m) = (b - a) * U m ^ 2; ring
  have hsq : ∀ x : ℝ, (f x - P x) ^ 2 = (f x) ^ 2 - (2 * (f x * P x) - (P x) ^ 2) := fun _ ↦ by ring
  have hint_fP : IntervalIntegrable (fun x ↦ 2 * (f x * P x)) volume a b :=
    (hf.mul_continuousOn hP_cont.continuousOn).const_mul 2
  have hint_P2 : IntervalIntegrable (fun x ↦ (P x) ^ 2) volume a b :=
    (hP_cont.pow 2).intervalIntegrable _ _
  have hnonneg : 0 ≤ ∫ x in a..b, (f x - P x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  simp_rw [hsq] at hnonneg
  rw [intervalIntegral.integral_sub hf2 (hint_fP.sub hint_P2),
    intervalIntegral.integral_sub hint_fP hint_P2, intervalIntegral.integral_const_mul, hcross]
    at hnonneg
  linarith

/-! ### 2. Semi-discrete equivalence between GEL DG and EL DG (Theorem 3.4 & Remark 3.4) -/

section SemiDiscreteGELDGandELDG

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Exact time derivative of the cell-normalized Petrov–Galerkin mass matrix `geldgNormMassMatrix`
when $\Delta x_j(t_0) > 0$:
$[\dot{A}_j^{\mathrm{norm}}(t_0)]_{i, m} = \frac{1}{\Delta x_j(t_0)} \int_{\tilde{I}_j(t_0)}
(\alpha(x, t_0) - \alpha_j)\,\tilde{\psi}_{j, m}(x, t_0)\,\partial_x \psi_{j, i}(x, t_0)\,
\mathrm{d}x$. -/
theorem hasDerivAt_geldgNormMassMatrix {j : Fin N} (αj : ℝ) (k : ℕ) {t₀ : ℝ}
    (hw : 0 < D.dynCellWidth j t₀) (i m : Fin (k + 1)) :
    HasDerivAt (fun τ ↦ geldgNormMassMatrix D j αj k τ i m)
      ((D.dynCellWidth j t₀)⁻¹ * ∫ x in D.dynLeft j t₀..D.dynRight j t₀,
        (D.eldgAdjointVel j t₀ x - αj) * geldgTrialBasis D j m.val x t₀ *
          deriv (fun y ↦ geldgTestBasis D j αj i.val y t₀) x) t₀ := by
  have hm_ne : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  have hw_cont : Continuous fun τ ↦ D.dynCellWidth j τ := by
    simp only [DynamicMesh1D.dynCellWidth_eq]; fun_prop
  obtain ⟨δ₀, hδ₀_pos, hδ_w⟩ := Metric.continuousAt_iff.mp (hw_cont.tendsto t₀)
    (D.dynCellWidth j t₀ / 2) (half_pos hw)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hw_pos_nhd : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), 0 < D.dynCellWidth j τ := by
    intro τ hτ
    have hdist : dist τ t₀ < δ₀ := by
      have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
    have hdiff := hδ_w hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith
  set A : ℝ := D.mesh.cellLeft j
  set B : ℝ := D.mesh.cellRight j
  set Ψm : ℝ[X] := cellLegendrePoly A B m.val
  set Ψi : ℝ[X] := cellLegendrePoly A B i.val
  let F : ℝ → ℝ → ℝ := fun ξ τ ↦
    (D.mesh.cellWidth j)⁻¹ * (Ψm.eval ξ * Ψi.eval (D.refToDyn j τ ξ - αj * (τ - D.tEnd)))
  let Ft : ℝ → ℝ → ℝ := fun ξ τ ↦
    (D.mesh.cellWidth j)⁻¹ * ((D.eldgAdjointVel j τ (D.refToDyn j τ ξ) - αj) *
      Ψm.eval ξ * Ψi.derivative.eval (D.refToDyn j τ ξ - αj * (τ - D.tEnd)))
  have href_cont : Continuous fun p : ℝ × ℝ ↦ D.refToDyn j p.2 p.1 := by
    simp only [DynamicMesh1D.refToDyn_def, DynamicMesh1D.dynLeft_def, DynamicMesh1D.dynNode_def,
      DynamicMesh1D.dynCellWidth_eq]
    fun_prop
  have harg_cont : Continuous fun p : ℝ × ℝ ↦
      D.refToDyn j p.2 p.1 - αj * (p.2 - D.tEnd) :=
    href_cont.sub (continuous_const.mul (continuous_snd.sub continuous_const))
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    have hcont : Continuous (Function.uncurry F) :=
      continuous_const.mul (((poly_eval_continuous Ψm).comp continuous_fst).mul
        ((poly_eval_continuous Ψi).comp harg_cont))
    exact hcont.continuousOn
  have hvel_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ D.eldgAdjointVel j p.2 (D.refToDyn j p.2 p.1))
      (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    simp only [DynamicMesh1D.eldgAdjointVel_def]
    have hL_cont : Continuous fun p : ℝ × ℝ ↦ D.dynLeft j p.2 := by
      simp only [DynamicMesh1D.dynLeft_def, DynamicMesh1D.dynNode_def]; fun_prop
    have hR_cont : Continuous fun p : ℝ × ℝ ↦ D.dynRight j p.2 := by
      simp only [DynamicMesh1D.dynRight_def, DynamicMesh1D.dynNode_def]; fun_prop
    have hW_cont : Continuous fun p : ℝ × ℝ ↦ D.dynCellWidth j p.2 :=
      hw_cont.comp continuous_snd
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul ((href_cont.sub hR_cont).continuousOn.div
        hW_cont.continuousOn fun p hp ↦ (hw_pos_nhd p.2 hp.2).ne')
    · refine continuousOn_const.mul ((href_cont.sub hL_cont).continuousOn.div
        hW_cont.continuousOn fun p hp ↦ (hw_pos_nhd p.2 hp.2).ne')
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    continuousOn_const.mul (((hvel_cont.sub continuousOn_const).mul
      ((poly_eval_continuous Ψm).comp continuous_fst).continuousOn).mul
      ((poly_eval_continuous Ψi.derivative).comp harg_cont).continuousOn)
  have hderiv : ∀ ξ ∈ Icc A B, ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ F ξ s) (Ft ξ τ) τ := by
    intro ξ _ τ hτ
    have harg_d : HasDerivAt (fun s ↦ D.refToDyn j s ξ - αj * (s - D.tEnd))
        (D.eldgAdjointVel j τ (D.refToDyn j τ ξ) - αj) τ :=
      ((D.hasDerivAt_refToDyn_t (hw_pos_nhd τ hτ).ne' ξ).sub
        (((hasDerivAt_id τ).sub_const D.tEnd).const_mul αj)).congr_deriv (by ring)
    have hcomp := (Ψi.hasDerivAt _).comp τ harg_d
    refine ((hcomp.const_mul (Ψm.eval ξ)).const_mul (D.mesh.cellWidth j)⁻¹).congr_deriv ?_
    dsimp only [Ft]; ring
  have hleib := intervalIntegral.hasDerivAt_integral_smul_of_continuousOn hδ_pos hF_cont hFt_cont
    hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, (D.mesh.cellLeft_lt_cellRight j).le⟩)
    (Eventually.of_forall fun _ ↦ ⟨(D.mesh.cellLeft_lt_cellRight j).le, le_rfl⟩)
    (hasDerivAt_const t₀ A) (hasDerivAt_const t₀ B)
  simp only [zero_smul, sub_self, zero_add] at hleib
  have hA_eq : ∀ᶠ τ in 𝓝 t₀, geldgNormMassMatrix D j αj k τ i m = ∫ ξ in A..B, F ξ τ := by
    have hmem : ∀ᶠ τ in 𝓝 t₀, τ ∈ Icc (t₀ - δ) (t₀ + δ) :=
      Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with τ hτ
    have hwτ : 0 < D.dynCellWidth j τ := hw_pos_nhd τ hτ
    rw [geldgNormMassMatrix_entry_eq_integral, D.intervalIntegral_dyn_eq_ref j τ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [geldgTrialBasis_refToDyn D m.val hwτ.ne' ξ, geldgTestBasis_def]
    dsimp only [F, Ψm, Ψi, A, B]
    field_simp [hwτ.ne', hm_ne]
  refine (hleib.congr_of_eventuallyEq hA_eq).congr_deriv ?_
  rw [D.intervalIntegral_dyn_eq_ref j t₀, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [geldgTrialBasis_refToDyn D m.val hw.ne' ξ, deriv_geldgTestBasis_x]
  dsimp only [Ft, Ψm, Ψi, A, B]
  field_simp [hw.ne', hm_ne]

/-- Time derivative of the unscaled Petrov–Galerkin mass matrix
$A_j(t) = \Delta x_j(t)\,A_j^{\mathrm{norm}}(t)$ when $\Delta x_j(t_0) > 0$. -/
theorem hasDerivAt_geldgMassMatrix {j : Fin N} (αj : ℝ) (k : ℕ) {t₀ : ℝ}
    (hw : 0 < D.dynCellWidth j t₀) (i m : Fin (k + 1)) :
    HasDerivAt (fun τ ↦ geldgMassMatrix D j αj k τ i m)
      ((D.interfaceVel j.succ - D.interfaceVel j.castSucc) *
          geldgNormMassMatrix D j αj k t₀ i m +
        ∫ x in D.dynLeft j t₀..D.dynRight j t₀,
          (D.eldgAdjointVel j t₀ x - αj) * geldgTrialBasis D j m.val x t₀ *
            deriv (fun y ↦ geldgTestBasis D j αj i.val y t₀) x) t₀ := by
  have hw_d : HasDerivAt (fun τ ↦ D.dynCellWidth j τ)
      (D.interfaceVel j.succ - D.interfaceVel j.castSucc) t₀ :=
    (D.hasDerivAt_dynNode j.succ t₀).sub (D.hasDerivAt_dynNode j.castSucc t₀)
  have hprod := hw_d.mul (hasDerivAt_geldgNormMassMatrix D αj k hw i m)
  refine hprod.congr_deriv ?_
  rw [mul_inv_cancel_left₀ hw.ne']

/-- Spatial derivative basis transmission identity:
$(A_j^{\mathrm{norm}}(t))^{-1} \partial_x \bm{\psi}_j(x, t) = \partial_x \tilde{\bm{\psi}}_j(x, t)$
whenever $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_inv_mulVec_deriv_test {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ}
    (hw : 0 < D.dynCellWidth j t) (x : ℝ) :
    (geldgNormMassMatrix D j αj k t)⁻¹.mulVec
        (fun i ↦ deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x) =
      fun m ↦ deriv (fun y ↦ geldgTrialBasis D j m.val y t) x := by
  have hm : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  have hdet : IsUnit (geldgNormMassMatrix D j αj k t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgNormMassMatrix D αj k hw)
  suffices hfwd : (geldgNormMassMatrix D j αj k t).mulVec
      (fun m ↦ deriv (fun y ↦ geldgTrialBasis D j m.val y t) x) =
      fun i ↦ deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x by
    rw [← hfwd, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext i
  have hd_lhs : HasDerivAt
      (fun y ↦ ((geldgNormMassMatrix D j αj k t).mulVec
        (fun m ↦ geldgTrialBasis D j m.val y t)) i)
      (((geldgNormMassMatrix D j αj k t).mulVec
        (fun m ↦ deriv (fun y ↦ geldgTrialBasis D j m.val y t) x)) i) x := by
    simp only [Matrix.mulVec, dotProduct]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    exact ((hasDerivAt_geldgTrialBasis_x D j m.val x t).const_mul _).congr_deriv
      (by rw [deriv_geldgTrialBasis_x])
  have hd_rhs : HasDerivAt (fun y ↦ geldgTestBasis D j αj i.val y t)
      (deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x) x :=
    (hasDerivAt_geldgTestBasis_x D j αj i.val x t).congr_deriv (by rw [deriv_geldgTestBasis_x])
  have heq_fn : (fun y ↦ ((geldgNormMassMatrix D j αj k t).mulVec
        (fun m ↦ geldgTrialBasis D j m.val y t)) i) =
      fun y ↦ geldgTestBasis D j αj i.val y t := funext fun y ↦
    congrFun (geldgNormMassMatrix_mulVec_basis D αj k hw y) i
  rw [heq_fn] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-- Stiffness-matrix congruence in Theorem 3.4:
$(A_j^{\mathrm{norm}}(t))^{-1}(B_j(t) - \Delta x_j(t)\,\dot{A}_j^{\mathrm{norm}}(t)) =
\tilde{B}_j(t)$ whenever $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_inv_sub_stiffness_eq_eldgStiffnessMatrix (a : ℝ → ℝ → ℝ)
    {j : Fin N} (αj : ℝ) (k : ℕ) {t : ℝ} (hw : 0 < D.dynCellWidth j t)
    (ha : IntervalIntegrable (fun x ↦ a x t) volume (D.dynLeft j t) (D.dynRight j t)) :
    (geldgNormMassMatrix D j αj k t)⁻¹ *
        (geldgStiffnessMatrix D a j αj k t -
          D.dynCellWidth j t • Matrix.of fun i m ↦
            (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
              (D.eldgAdjointVel j t x - αj) * geldgTrialBasis D j m.val x t *
                deriv (fun y ↦ geldgTestBasis D j αj i.val y t) x) =
      eldgStiffnessMatrix D a j k t := by
  ext i m
  rw [Matrix.mul_apply, eldgStiffnessMatrix_apply]
  have hsub_entry : ∀ r : Fin (k + 1),
      (geldgStiffnessMatrix D a j αj k t -
        D.dynCellWidth j t • Matrix.of fun (i' m' : Fin (k + 1)) ↦
          (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
            (D.eldgAdjointVel j t x - αj) * geldgTrialBasis D j m'.val x t *
              deriv (fun y ↦ geldgTestBasis D j αj i'.val y t) x) r m =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        ((a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t) *
          deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x := by
    intro r
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, geldgStiffnessMatrix_apply,
      Matrix.of_apply, mul_inv_cancel_left₀ hw.ne']
    have hcont_m : Continuous fun x ↦ geldgTrialBasis D j m.val x t := by
      simp_rw [geldgTrialBasis_eq_cellLegendrePoly_dyn]; exact poly_eval_continuous _
    have hcont_dr : Continuous fun x ↦ deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x := by
      simp_rw [deriv_geldgTestBasis_x]
      exact (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
    have hcont_vel : Continuous fun x ↦ D.eldgAdjointVel j t x := by
      simp only [DynamicMesh1D.eldgAdjointVel_def]; fun_prop
    have hi1 : IntervalIntegrable (fun x ↦
        (a x t - αj) * geldgTrialBasis D j m.val x t *
          deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x) volume
        (D.dynLeft j t) (D.dynRight j t) :=
      ((ha.sub continuousOn_const.intervalIntegrable).mul_continuousOn
        hcont_m.continuousOn).mul_continuousOn hcont_dr.continuousOn
    have hi2 : IntervalIntegrable (fun x ↦
        (D.eldgAdjointVel j t x - αj) * geldgTrialBasis D j m.val x t *
          deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x) volume
        (D.dynLeft j t) (D.dynRight j t) :=
      (((hcont_vel.sub continuous_const).mul hcont_m).mul hcont_dr).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hmul_row : ∀ r : Fin (k + 1),
      (geldgNormMassMatrix D j αj k t)⁻¹ i r *
        (geldgStiffnessMatrix D a j αj k t -
          D.dynCellWidth j t • Matrix.of fun (i' m' : Fin (k + 1)) ↦
            (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
              (D.eldgAdjointVel j t x - αj) * geldgTrialBasis D j m'.val x t *
                deriv (fun y ↦ geldgTestBasis D j αj i'.val y t) x) r m =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        (geldgNormMassMatrix D j αj k t)⁻¹ i r *
          (((a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t) *
            deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x) := fun r ↦ by
    rw [hsub_entry r, ← intervalIntegral.integral_const_mul]
  simp_rw [hmul_row]
  have hcont_m : Continuous fun x ↦ geldgTrialBasis D j m.val x t := by
    simp_rw [geldgTrialBasis_eq_cellLegendrePoly_dyn]; exact poly_eval_continuous _
  have hcont_vel : Continuous fun x ↦ D.eldgAdjointVel j t x := by
    simp only [DynamicMesh1D.eldgAdjointVel_def]; fun_prop
  have hint_sum : ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))),
      IntervalIntegrable (fun x ↦ (geldgNormMassMatrix D j αj k t)⁻¹ i r *
        (((a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t) *
          deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x)) volume
        (D.dynLeft j t) (D.dynRight j t) := by
    intro r _
    have hcont_dr : Continuous fun x ↦ deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x := by
      simp_rw [deriv_geldgTestBasis_x]
      exact (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
    exact (((ha.sub (hcont_vel.intervalIntegrable _ _)).mul_continuousOn
      hcont_m.continuousOn).mul_continuousOn hcont_dr.continuousOn).const_mul _
  rw [← intervalIntegral.integral_finsetSum hint_sum]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsum : (∑ r : Fin (k + 1), (geldgNormMassMatrix D j αj k t)⁻¹ i r *
      (((a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t) *
        deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x)) =
      ((a x t - D.eldgAdjointVel j t x) * geldgTrialBasis D j m.val x t) *
        ((geldgNormMassMatrix D j αj k t)⁻¹.mulVec
          (fun r ↦ deriv (fun y ↦ geldgTestBasis D j αj r.val y t) x)) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum, geldgNormMassMatrix_inv_mulVec_deriv_test D αj k hw x]

/-- Spatial-operator identity in Theorem 3.4:
$(A_j^{\mathrm{norm}}(t))^{-1}(\mathcal{L}_j^{\mathrm{GELDG}}(U, t) -
\Delta x_j(t)\,\dot{A}_j^{\mathrm{norm}}(t)\,U_j) = \mathcal{L}_j^{\mathrm{ELDG}}(U, t)$
whenever $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_inv_sub_spatialRHS_eq_eldgSpatialRHS (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) {t : ℝ} {j : Fin N} (hw : 0 < D.dynCellWidth j t)
    (ha : IntervalIntegrable (fun x ↦ a x t) volume (D.dynLeft j t) (D.dynRight j t)) :
    (geldgNormMassMatrix D j (α j) k t)⁻¹.mulVec
        (geldgSpatialRHS D hN a numFlux α U t j -
          (D.dynCellWidth j t • Matrix.of fun i m ↦
            (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
              (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
                deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x).mulVec (U j)) =
      eldgSpatialRHS D hN a numFlux U t j := by
  set Fhat := interfaceNumFlux D hN a numFlux U t
  set Ainv := (geldgNormMassMatrix D j (α j) k t)⁻¹
  set dA := D.dynCellWidth j t • Matrix.of fun (i m : Fin (k + 1)) ↦
    (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
      (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x
  have hsplit : geldgSpatialRHS D hN a numFlux α U t j - dA.mulVec (U j) =
      (-Fhat j.succ) • (fun i ↦ geldgTestBasis D j (α j) i.val (D.dynRight j t) t) +
        (Fhat j.castSucc • (fun i ↦ geldgTestBasis D j (α j) i.val (D.dynLeft j t) t) +
          (geldgStiffnessMatrix D a j (α j) k t - dA).mulVec (U j)) := by
    ext i
    simp only [geldgSpatialRHS_apply, Fhat, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.sub_mulVec]
    ring
  rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,
    geldgNormMassMatrix_inv_sub_stiffness_eq_eldgStiffnessMatrix D a (α j) k hw ha,
    show Ainv.mulVec (fun i ↦ geldgTestBasis D j (α j) i.val (D.dynRight j t) t) =
      fun m ↦ geldgTrialBasis D j m.val (D.dynRight j t) t from
      geldgNormMassMatrix_inv_mulVec_test D (α j) k hw (D.dynRight j t),
    show Ainv.mulVec (fun i ↦ geldgTestBasis D j (α j) i.val (D.dynLeft j t) t) =
      fun m ↦ geldgTrialBasis D j m.val (D.dynLeft j t) t from
      geldgNormMassMatrix_inv_mulVec_test D (α j) k hw (D.dynLeft j t)]
  ext i
  simp only [eldgSpatialRHS_apply, Fhat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 3.4 (`\label{prop: equiv}`)**: For a variable-coefficient linear transport equation
$u_t + (a(x, t)\,u)_x = 0$ on any shared dynamic space-time partition with $\Delta x_j^\star > 0$,
the semi-discrete GEL DG scheme and semi-discrete EL DG scheme are equivalent for every choice of
adjoint velocities $\alpha_j$, polynomial degree $k$, and single-valued numerical flux `numFlux`. -/
theorem isSemiDiscreteGELDG_iff_isSemiDiscreteELDG (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (ha : ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd,
      IntervalIntegrable (fun x ↦ a x t) volume (D.dynLeft j t) (D.dynRight j t)) :
    IsSemiDiscreteGELDG D hN a numFlux α U ↔ IsSemiDiscreteELDG D hN a numFlux U := by
  have hw_pos : ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, 0 < D.dynCellWidth j t :=
    fun j t ht ↦ D.dynCellWidth_pos_of_upstream_pos (hup j) ht
  let dAnorm : Fin N → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun j t ↦
    Matrix.of fun i m ↦ (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
      (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x
  have hfactor : ∀ (j : Fin N) (τ : ℝ) (i : Fin (k + 1)),
      ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i =
        ((geldgNormMassMatrix D j (α j) k τ).mulVec (fun m ↦ D.dynCellWidth j τ * U τ j m)) i := by
    intro j τ i
    simp only [geldgMassMatrix_def, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  constructor
  · intro hgel j t ht i
    have hwt := hw_pos j t ht
    have hinv := hasDerivWithinAt_matrix_inv_mulVec
      (uniqueDiffOn_Icc D.ht t ht)
      (M := fun τ ↦ geldgNormMassMatrix D j (α j) k τ)
      (M' := fun τ ↦ dAnorm j τ)
      (x := fun τ m ↦ D.dynCellWidth j τ * U τ j m)
      (y' := geldgSpatialRHS D hN a numFlux α (U t) t j)
      (fun r m ↦ hasDerivAt_geldgNormMassMatrix D (α j) k hwt r m)
      (isUnit_geldgNormMassMatrix D (α j) k hwt)
      (fun r ↦ by simpa only [hfactor j _ r] using hgel j t ht r) i
    have hsub : (dAnorm j t).mulVec (fun m ↦ D.dynCellWidth j t * U t j m) =
        (D.dynCellWidth j t • dAnorm j t).mulVec (U t j) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsub, geldgNormMassMatrix_inv_sub_spatialRHS_eq_eldgSpatialRHS D hN a numFlux α (U t) hwt
      (ha j t ht)] at hinv
    exact hinv
  · intro held j t ht i
    have hwt := hw_pos j t ht
    have hsum : HasDerivWithinAt
        (fun τ ↦ ∑ m : Fin (k + 1),
          geldgNormMassMatrix D j (α j) k τ i m * (D.dynCellWidth j τ * U τ j m))
        (∑ m : Fin (k + 1),
          (dAnorm j t i m * (D.dynCellWidth j t * U t j m) +
            geldgNormMassMatrix D j (α j) k t i m * eldgSpatialRHS D hN a numFlux (U t) t j m))
        (Icc D.tStart D.tEnd) t :=
      HasDerivWithinAt.fun_sum fun m _ ↦
        (hasDerivAt_geldgNormMassMatrix D (α j) k hwt i m).hasDerivWithinAt.mul (held j t ht m)
    have hrhs_eq : (∑ m : Fin (k + 1),
          (dAnorm j t i m * (D.dynCellWidth j t * U t j m) +
            geldgNormMassMatrix D j (α j) k t i m * eldgSpatialRHS D hN a numFlux (U t) t j m)) =
        geldgSpatialRHS D hN a numFlux α (U t) t j i := by
      have hvec := congrArg ((geldgNormMassMatrix D j (α j) k t).mulVec)
        (geldgNormMassMatrix_inv_sub_spatialRHS_eq_eldgSpatialRHS D hN a numFlux α (U t) hwt
          (ha j t ht))
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgNormMassMatrix D (α j) k hwt)),
        Matrix.one_mulVec] at hvec
      have hi := congrFun hvec i
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib] at hi ⊢
      linarith [show (∑ m : Fin (k + 1), dAnorm j t i m * (D.dynCellWidth j t * U t j m)) =
          ∑ m : Fin (k + 1), D.dynCellWidth j t * dAnorm j t i m * U t j m from
        Finset.sum_congr rfl fun m _ ↦ by ring]
    rw [hrhs_eq] at hsum
    have hfun_eq : (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i) =
        fun τ ↦ ∑ m : Fin (k + 1),
          geldgNormMassMatrix D j (α j) k τ i m * (D.dynCellWidth j τ * U τ j m) :=
      funext fun τ ↦ by simpa only [Matrix.mulVec, dotProduct] using hfactor j τ i
    rw [hfun_eq]
    exact hsum

/-! #### Remark 3.4: Extension to general nonlinear conservation laws $u_t + (f(u, x, t))_x = 0$ -/

/-- Single-valued interface numerical flux $\hat{F}_r(t)$ across moving interface $\tilde{x}_r(t)$
for a nonlinear conservation law $u_t + (f(u, x, t))_x = 0$. -/
noncomputable def nonlinearInterfaceNumFlux (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ)
    (r : Fin (N + 1)) : ℝ :=
  numFlux (D.dynNode r t) t (D.interfaceVel r)
    (interfaceTraceMinus D.mesh hN U r) (interfaceTracePlus D.mesh hN U r)
theorem nonlinearInterfaceNumFlux_def (hN : 0 < N) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (r : Fin (N + 1)) :
    nonlinearInterfaceNumFlux D hN numFlux U t r =
      numFlux (D.dynNode r t) t (D.interfaceVel r)
        (interfaceTraceMinus D.mesh hN U r) (interfaceTracePlus D.mesh hN U r) := rfl

/-- Semi-discrete GEL DG spatial operator for a general nonlinear flux $f(u, x, t)$. -/
noncomputable def geldgNonlinearSpatialRHS (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) : Fin (k + 1) → ℝ :=
  let Fhat := nonlinearInterfaceNumFlux D hN numFlux U t
  fun i ↦ -Fhat j.succ * geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
    Fhat j.castSucc * geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
    ∫ x in D.dynLeft j t..D.dynRight j t,
      (flux (geldgCellEval D j (U j) x t) x t - α j * geldgCellEval D j (U j) x t) *
        deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x
theorem geldgNonlinearSpatialRHS_def (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) :
    geldgNonlinearSpatialRHS D hN flux numFlux α U t j =
      let Fhat := nonlinearInterfaceNumFlux D hN numFlux U t
      fun i ↦ -Fhat j.succ * geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
        Fhat j.castSucc * geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
        ∫ x in D.dynLeft j t..D.dynRight j t,
          (flux (geldgCellEval D j (U j) x t) x t - α j * geldgCellEval D j (U j) x t) *
            deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x := rfl
@[grind =] theorem geldgNonlinearSpatialRHS_apply (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) (i : Fin (k + 1)) :
    geldgNonlinearSpatialRHS D hN flux numFlux α U t j i =
      -nonlinearInterfaceNumFlux D hN numFlux U t j.succ *
          geldgTestBasis D j (α j) i.val (D.dynRight j t) t +
        nonlinearInterfaceNumFlux D hN numFlux U t j.castSucc *
          geldgTestBasis D j (α j) i.val (D.dynLeft j t) t +
        ∫ x in D.dynLeft j t..D.dynRight j t,
          (flux (geldgCellEval D j (U j) x t) x t - α j * geldgCellEval D j (U j) x t) *
            deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x := rfl

/-- Semi-discrete EL DG spatial operator for a general nonlinear flux $f(u, x, t)$. -/
noncomputable def eldgNonlinearSpatialRHS (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) : Fin (k + 1) → ℝ :=
  let Fhat := nonlinearInterfaceNumFlux D hN numFlux U t
  fun i ↦ -Fhat j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t +
    Fhat j.castSucc * geldgTrialBasis D j i.val (D.dynLeft j t) t +
    ∫ x in D.dynLeft j t..D.dynRight j t,
      (flux (geldgCellEval D j (U j) x t) x t -
          D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
        deriv (fun y ↦ geldgTrialBasis D j i.val y t) x
theorem eldgNonlinearSpatialRHS_def (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) :
    eldgNonlinearSpatialRHS D hN flux numFlux U t j =
      let Fhat := nonlinearInterfaceNumFlux D hN numFlux U t
      fun i ↦ -Fhat j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t +
        Fhat j.castSucc * geldgTrialBasis D j i.val (D.dynLeft j t) t +
        ∫ x in D.dynLeft j t..D.dynRight j t,
          (flux (geldgCellEval D j (U j) x t) x t -
              D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
            deriv (fun y ↦ geldgTrialBasis D j i.val y t) x := rfl
@[grind =] theorem eldgNonlinearSpatialRHS_apply (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) (i : Fin (k + 1)) :
    eldgNonlinearSpatialRHS D hN flux numFlux U t j i =
      -nonlinearInterfaceNumFlux D hN numFlux U t j.succ *
          geldgTrialBasis D j i.val (D.dynRight j t) t +
        nonlinearInterfaceNumFlux D hN numFlux U t j.castSucc *
          geldgTrialBasis D j i.val (D.dynLeft j t) t +
        ∫ x in D.dynLeft j t..D.dynRight j t,
          (flux (geldgCellEval D j (U j) x t) x t -
              D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
            deriv (fun y ↦ geldgTrialBasis D j i.val y t) x := rfl

/-- Semi-discrete nonlinear GEL DG evolution predicate on $[t_{\mathrm{Start}}, t_{\mathrm{End}}]$.
-/
def IsSemiDiscreteNonlinearGELDG (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
    HasDerivWithinAt (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i)
      (geldgNonlinearSpatialRHS D hN flux numFlux α (U t) t j i) (Icc D.tStart D.tEnd) t
@[simp, grind =] theorem isSemiDiscreteNonlinearGELDG_iff (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteNonlinearGELDG D hN flux numFlux α U ↔
      ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
        HasDerivWithinAt (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i)
          (geldgNonlinearSpatialRHS D hN flux numFlux α (U t) t j i) (Icc D.tStart D.tEnd) t :=
  Iff.rfl

/-- Semi-discrete nonlinear EL DG evolution predicate on $[t_{\mathrm{Start}}, t_{\mathrm{End}}]$.
-/
def IsSemiDiscreteNonlinearELDG (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) : Prop :=
  ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
    HasDerivWithinAt (fun τ ↦ D.dynCellWidth j τ * U τ j i)
      (eldgNonlinearSpatialRHS D hN flux numFlux (U t) t j i) (Icc D.tStart D.tEnd) t
@[simp, grind =] theorem isSemiDiscreteNonlinearELDG_iff (hN : 0 < N) (flux : ℝ → ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteNonlinearELDG D hN flux numFlux U ↔
      ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, ∀ i : Fin (k + 1),
        HasDerivWithinAt (fun τ ↦ D.dynCellWidth j τ * U τ j i)
          (eldgNonlinearSpatialRHS D hN flux numFlux (U t) t j i) (Icc D.tStart D.tEnd) t :=
  Iff.rfl

/-- Spatial-operator identity in Remark 3.4 for general nonlinear conservation laws:
$(A_j^{\mathrm{norm}}(t))^{-1}(\mathcal{L}_j^{\mathrm{GEL, nl}}(U, t) -
\Delta x_j(t)\,\dot{A}_j^{\mathrm{norm}}(t)\,U_j) = \mathcal{L}_j^{\mathrm{EL, nl}}(U, t)$
whenever $\Delta x_j(t) > 0$. -/
theorem geldgNormMassMatrix_inv_sub_nonlinearSpatialRHS_eq (hN : 0 < N)
    (flux : ℝ → ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) {t : ℝ} {j : Fin N} (hw : 0 < D.dynCellWidth j t)
    (hflux : IntervalIntegrable (fun x ↦ flux (geldgCellEval D j (U j) x t) x t) volume
      (D.dynLeft j t) (D.dynRight j t)) :
    (geldgNormMassMatrix D j (α j) k t)⁻¹.mulVec
        (geldgNonlinearSpatialRHS D hN flux numFlux α U t j -
          (D.dynCellWidth j t • Matrix.of fun i m ↦
            (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
              (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
                deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x).mulVec (U j)) =
      eldgNonlinearSpatialRHS D hN flux numFlux U t j := by
  set Fhat := nonlinearInterfaceNumFlux D hN numFlux U t
  set Ainv := (geldgNormMassMatrix D j (α j) k t)⁻¹
  set dA := D.dynCellWidth j t • Matrix.of fun (i m : Fin (k + 1)) ↦
    (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
      (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x
  have hcont_uh : Continuous fun x ↦ geldgCellEval D j (U j) x t := by
    simp_rw [geldgCellEval_eq_modalEval_dyn]
    rw [show modalEval (D.dynLeft j t) (D.dynRight j t) (U j) =
        fun x ↦ (modalPoly (D.dynLeft j t) (D.dynRight j t) (U j)).eval x from
      funext fun x ↦ (eval_modalPoly _ _ (U j) x).symm]
    exact poly_eval_continuous _
  have hcont_vel : Continuous fun x ↦ D.eldgAdjointVel j t x := by
    simp only [DynamicMesh1D.eldgAdjointVel_def]; fun_prop
  have hdA_vec : ∀ r : Fin (k + 1), (dA.mulVec (U j)) r =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        (D.eldgAdjointVel j t x - α j) * geldgCellEval D j (U j) x t *
          deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x := by
    intro r
    simp only [dA, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      mul_inv_cancel_left₀ hw.ne']
    have hcont_dr : Continuous fun x ↦ deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x := by
      simp_rw [deriv_geldgTestBasis_x]
      exact (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
    have hmul_int : ∀ m : Fin (k + 1),
        (∫ x in D.dynLeft j t..D.dynRight j t,
          (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
            deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) * U j m =
        ∫ x in D.dynLeft j t..D.dynRight j t, U j m *
          ((D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
            deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) := fun m ↦ by
      rw [mul_comm _ (U j m), ← intervalIntegral.integral_const_mul]
    simp_rw [hmul_int]
    have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))),
        IntervalIntegrable (fun x ↦ U j m *
          ((D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
            deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x)) volume
          (D.dynLeft j t) (D.dynRight j t) := by
      intro m _
      have hcont_m : Continuous fun x ↦ geldgTrialBasis D j m.val x t := by
        simp_rw [geldgTrialBasis_eq_cellLegendrePoly_dyn]; exact poly_eval_continuous _
      exact ((((hcont_vel.sub continuous_const).mul hcont_m).mul hcont_dr).const_mul _
        ).intervalIntegrable _ _
    rw [← intervalIntegral.integral_finsetSum hint_m]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [geldgCellEval_eq_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hvol_sub : ∀ r : Fin (k + 1),
      (geldgNonlinearSpatialRHS D hN flux numFlux α U t j - dA.mulVec (U j)) r =
        -Fhat j.succ * geldgTestBasis D j (α j) r.val (D.dynRight j t) t +
          Fhat j.castSucc * geldgTestBasis D j (α j) r.val (D.dynLeft j t) t +
          ∫ x in D.dynLeft j t..D.dynRight j t,
            (flux (geldgCellEval D j (U j) x t) x t -
                D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
              deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x := by
    intro r
    simp only [Pi.sub_apply, geldgNonlinearSpatialRHS_apply, Fhat, hdA_vec r]
    have hcont_dr : Continuous fun x ↦ deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x := by
      simp_rw [deriv_geldgTestBasis_x]
      exact (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
    have hi1 : IntervalIntegrable (fun x ↦
        (flux (geldgCellEval D j (U j) x t) x t - α j * geldgCellEval D j (U j) x t) *
          deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) volume
        (D.dynLeft j t) (D.dynRight j t) :=
      ((hflux.sub ((hcont_uh.const_mul (α j)).intervalIntegrable _ _)).mul_continuousOn
        hcont_dr.continuousOn)
    have hi2 : IntervalIntegrable (fun x ↦
        (D.eldgAdjointVel j t x - α j) * geldgCellEval D j (U j) x t *
          deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) volume
        (D.dynLeft j t) (D.dynRight j t) :=
      (((hcont_vel.sub continuous_const).mul hcont_uh).mul hcont_dr).intervalIntegrable _ _
    rw [add_sub_assoc, ← intervalIntegral.integral_sub hi1 hi2]
    congr 2
    ext x; ring
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hmul_row : ∀ r : Fin (k + 1),
      Ainv i r * (geldgNonlinearSpatialRHS D hN flux numFlux α U t j - dA.mulVec (U j)) r =
        Ainv i r * (-Fhat j.succ * geldgTestBasis D j (α j) r.val (D.dynRight j t) t) +
          (Ainv i r * (Fhat j.castSucc * geldgTestBasis D j (α j) r.val (D.dynLeft j t) t) +
            Ainv i r * ∫ x in D.dynLeft j t..D.dynRight j t,
              (flux (geldgCellEval D j (U j) x t) x t -
                  D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
                deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) := fun r ↦ by
    rw [hvol_sub r]; ring
  simp_rw [hmul_row, Finset.sum_add_distrib]
  have hbndR : (∑ r : Fin (k + 1),
      Ainv i r * (-Fhat j.succ * geldgTestBasis D j (α j) r.val (D.dynRight j t) t)) =
      -Fhat j.succ * geldgTrialBasis D j i.val (D.dynRight j t) t := by
    have h := congrFun (geldgNormMassMatrix_inv_mulVec_test D (α j) k hw (D.dynRight j t)) i
    simp only [Matrix.mulVec, dotProduct] at h
    calc (∑ r : Fin (k + 1),
          Ainv i r * (-Fhat j.succ * geldgTestBasis D j (α j) r.val (D.dynRight j t) t))
        = -Fhat j.succ * ∑ r : Fin (k + 1),
            Ainv i r * geldgTestBasis D j (α j) r.val (D.dynRight j t) t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [h]
  have hbndL : (∑ r : Fin (k + 1),
      Ainv i r * (Fhat j.castSucc * geldgTestBasis D j (α j) r.val (D.dynLeft j t) t)) =
      Fhat j.castSucc * geldgTrialBasis D j i.val (D.dynLeft j t) t := by
    have h := congrFun (geldgNormMassMatrix_inv_mulVec_test D (α j) k hw (D.dynLeft j t)) i
    simp only [Matrix.mulVec, dotProduct] at h
    calc (∑ r : Fin (k + 1),
          Ainv i r * (Fhat j.castSucc * geldgTestBasis D j (α j) r.val (D.dynLeft j t) t))
        = Fhat j.castSucc * ∑ r : Fin (k + 1),
            Ainv i r * geldgTestBasis D j (α j) r.val (D.dynLeft j t) t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [h]
  have hvol : (∑ r : Fin (k + 1), Ainv i r * ∫ x in D.dynLeft j t..D.dynRight j t,
      (flux (geldgCellEval D j (U j) x t) x t -
          D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
        deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x) =
      ∫ x in D.dynLeft j t..D.dynRight j t,
        (flux (geldgCellEval D j (U j) x t) x t -
            D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
          deriv (fun y ↦ geldgTrialBasis D j i.val y t) x := by
    simp_rw [← intervalIntegral.integral_const_mul]
    have hint_r : ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))),
        IntervalIntegrable (fun x ↦ Ainv i r *
          ((flux (geldgCellEval D j (U j) x t) x t -
              D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
            deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x)) volume
          (D.dynLeft j t) (D.dynRight j t) := by
      intro r _
      have hcont_dr : Continuous fun x ↦ deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x := by
        simp_rw [deriv_geldgTestBasis_x]
        exact (poly_eval_continuous _).comp (continuous_id.sub continuous_const)
      exact ((hflux.sub ((hcont_vel.mul hcont_uh).intervalIntegrable _ _)).mul_continuousOn
        hcont_dr.continuousOn).const_mul _
    rw [← intervalIntegral.integral_finsetSum hint_r]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hsum : (∑ r : Fin (k + 1), Ainv i r *
        ((flux (geldgCellEval D j (U j) x t) x t -
            D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
          deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x)) =
        (flux (geldgCellEval D j (U j) x t) x t -
            D.eldgAdjointVel j t x * geldgCellEval D j (U j) x t) *
          (Ainv.mulVec (fun r ↦ deriv (fun y ↦ geldgTestBasis D j (α j) r.val y t) x)) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum, geldgNormMassMatrix_inv_mulVec_deriv_test D (α j) k hw x]
  rw [hbndR, hbndL, hvol, eldgNonlinearSpatialRHS_apply]
  ring

/-- **Remark 3.4**: Semi-discrete equivalence between GEL DG and EL DG for general nonlinear
conservation laws $u_t + (f(u, x, t))_x = 0$ on a shared dynamic space-time partition with
$\Delta x_j^\star > 0$. -/
theorem isSemiDiscreteNonlinearGELDG_iff_isSemiDiscreteNonlinearELDG (hN : 0 < N)
    (flux : ℝ → ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (α : Fin N → ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hflux : ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd,
      IntervalIntegrable (fun x ↦ flux (geldgCellEval D j (U t j) x t) x t) volume
        (D.dynLeft j t) (D.dynRight j t)) :
    IsSemiDiscreteNonlinearGELDG D hN flux numFlux α U ↔
      IsSemiDiscreteNonlinearELDG D hN flux numFlux U := by
  have hw_pos : ∀ j : Fin N, ∀ t ∈ Icc D.tStart D.tEnd, 0 < D.dynCellWidth j t :=
    fun j t ht ↦ D.dynCellWidth_pos_of_upstream_pos (hup j) ht
  let dAnorm : Fin N → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun j t ↦
    Matrix.of fun i m ↦ (D.dynCellWidth j t)⁻¹ * ∫ x in D.dynLeft j t..D.dynRight j t,
      (D.eldgAdjointVel j t x - α j) * geldgTrialBasis D j m.val x t *
        deriv (fun y ↦ geldgTestBasis D j (α j) i.val y t) x
  have hfactor : ∀ (j : Fin N) (τ : ℝ) (i : Fin (k + 1)),
      ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i =
        ((geldgNormMassMatrix D j (α j) k τ).mulVec (fun m ↦ D.dynCellWidth j τ * U τ j m)) i := by
    intro j τ i
    simp only [geldgMassMatrix_def, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  constructor
  · intro hgel j t ht i
    have hwt := hw_pos j t ht
    have hinv := hasDerivWithinAt_matrix_inv_mulVec
      (uniqueDiffOn_Icc D.ht t ht)
      (M := fun τ ↦ geldgNormMassMatrix D j (α j) k τ)
      (M' := fun τ ↦ dAnorm j τ)
      (x := fun τ m ↦ D.dynCellWidth j τ * U τ j m)
      (y' := geldgNonlinearSpatialRHS D hN flux numFlux α (U t) t j)
      (fun r m ↦ hasDerivAt_geldgNormMassMatrix D (α j) k hwt r m)
      (isUnit_geldgNormMassMatrix D (α j) k hwt)
      (fun r ↦ by simpa only [hfactor j _ r] using hgel j t ht r) i
    have hsub : (dAnorm j t).mulVec (fun m ↦ D.dynCellWidth j t * U t j m) =
        (D.dynCellWidth j t • dAnorm j t).mulVec (U t j) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsub, geldgNormMassMatrix_inv_sub_nonlinearSpatialRHS_eq D hN flux numFlux α (U t) hwt
      (hflux j t ht)] at hinv
    exact hinv
  · intro held j t ht i
    have hwt := hw_pos j t ht
    have hsum : HasDerivWithinAt
        (fun τ ↦ ∑ m : Fin (k + 1),
          geldgNormMassMatrix D j (α j) k τ i m * (D.dynCellWidth j τ * U τ j m))
        (∑ m : Fin (k + 1),
          (dAnorm j t i m * (D.dynCellWidth j t * U t j m) +
            geldgNormMassMatrix D j (α j) k t i m *
              eldgNonlinearSpatialRHS D hN flux numFlux (U t) t j m))
        (Icc D.tStart D.tEnd) t :=
      HasDerivWithinAt.fun_sum fun m _ ↦
        (hasDerivAt_geldgNormMassMatrix D (α j) k hwt i m).hasDerivWithinAt.mul (held j t ht m)
    have hrhs_eq : (∑ m : Fin (k + 1),
          (dAnorm j t i m * (D.dynCellWidth j t * U t j m) +
            geldgNormMassMatrix D j (α j) k t i m *
              eldgNonlinearSpatialRHS D hN flux numFlux (U t) t j m)) =
        geldgNonlinearSpatialRHS D hN flux numFlux α (U t) t j i := by
      have hvec := congrArg ((geldgNormMassMatrix D j (α j) k t).mulVec)
        (geldgNormMassMatrix_inv_sub_nonlinearSpatialRHS_eq D hN flux numFlux α (U t) hwt
          (hflux j t ht))
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_geldgNormMassMatrix D (α j) k hwt)),
        Matrix.one_mulVec] at hvec
      have hi := congrFun hvec i
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib] at hi ⊢
      linarith [show (∑ m : Fin (k + 1), dAnorm j t i m * (D.dynCellWidth j t * U t j m)) =
          ∑ m : Fin (k + 1), D.dynCellWidth j t * dAnorm j t i m * U t j m from
        Finset.sum_congr rfl fun m _ ↦ by ring]
    rw [hrhs_eq] at hsum
    have hfun_eq : (fun τ ↦ ((geldgMassMatrix D j (α j) k τ).mulVec (U τ j)) i) =
        fun τ ↦ ∑ m : Fin (k + 1),
          geldgNormMassMatrix D j (α j) k τ i m * (D.dynCellWidth j τ * U τ j m) :=
      funext fun τ ↦ by simpa only [Matrix.mulVec, dotProduct] using hfactor j τ i
    rw [hfun_eq]
    exact hsum

end SemiDiscreteGELDGandELDG

end Papers.arxiv_2102_11383
