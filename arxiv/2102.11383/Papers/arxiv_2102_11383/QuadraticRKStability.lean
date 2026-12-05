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

public import Papers.arxiv_2102_11383.ConstantCoeffStability

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Quadratic ($P^2$) GEL RK DG Equivalence and $L^2$ Stability

Formalization of Remark 3.3 in Section 3.1 of `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and
Jing-Mei Qiu) under standard Lean axioms: equivalence and unconditional single-step $L^2$
stability of the quadratic ($P^2$) GEL RK DG scheme with SSP-RK2 and SSP-RK3 time discretizations
for constant-coefficient transport, together with explicit counterexamples showing that forward
Euler time discretization violates both equivalence to SL DG and unconditional $L^2$ stability.

## Main declarations

* **$P^2$ SSP-RK2/RK3 equivalence and Forward Euler counterexamples (Remark 3.3)**:
  `geldgRKStep_sspRK2_eq_sldgStep_of_eq_two`, `geldgRKStep_sspRK3_eq_sldgStep_of_eq_two`,
  `geldgRKStep_sspRK2_l2_stable_of_eq_two`, `geldgRKStep_sspRK3_l2_stable_of_eq_two`,
  `geldgRKStep_l2_stable_of_eq_two`, `geldgRKStep_forwardEuler_p2_const_one`,
  `not_geldgRKStep_forwardEuler_eq_sldgStep_p2`, `not_geldgRKStep_forwardEuler_l2_stable_p2`.

## Source correspondence

* `algorithm_Q1.tex:1012–1031` (`\label{rem: fully_discrete_eqv}`):
  `geldgRKStep_sspRK2_eq_sldgStep_of_eq_two`, `geldgRKStep_sspRK3_eq_sldgStep_of_eq_two`,
  `geldgRKStep_sspRK2_l2_stable_of_eq_two`, `geldgRKStep_sspRK3_l2_stable_of_eq_two`,
  `geldgRKStep_l2_stable_of_eq_two`, `geldgRKStep_forwardEuler_p2_const_one`,
  `not_geldgRKStep_forwardEuler_eq_sldgStep_p2`, `not_geldgRKStep_forwardEuler_l2_stable_p2`.

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Polynomial Matrix

namespace Papers.arxiv_2102_11383

/-! ### 1. Geometry, calculus, and polynomial Taylor helpers under $\nu_r = 1$ -/

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma dynNode_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (r : Fin (N + 1)) (t : ℝ) :
    D.dynNode r t = D.mesh.node r + (t - D.tEnd) := by
  simp [DynamicMesh1D.dynNode_def, hvel]

private lemma dynLeft_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    D.dynLeft j t = D.mesh.cellLeft j + (t - D.tEnd) := by
  simp [DynamicMesh1D.dynLeft_def, dynNode_of_interfaceVel_one D hvel, MeshPartition1D.cellLeft_def]

private lemma dynCellWidth_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    D.dynCellWidth j t = D.mesh.cellWidth j := by
  simp [DynamicMesh1D.dynCellWidth_eq, hvel]

private lemma dynCellWidth_pos_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    0 < D.dynCellWidth j t := by
  rw [dynCellWidth_of_interfaceVel_one D hvel]; exact D.mesh.cellWidth_pos j

private lemma upstreamCellWidth_pos_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) :
    0 < D.upstreamCellWidth j :=
  dynCellWidth_pos_of_interfaceVel_one D hvel j D.tStart

private lemma upstreamLeft_lt_upstreamRight_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) :
    D.upstreamLeft j < D.upstreamRight j := by
  rw [← sub_pos, DynamicMesh1D.upstreamRight_def, DynamicMesh1D.upstreamLeft_def,
    ← DynamicMesh1D.dynCellWidth_def]
  exact upstreamCellWidth_pos_of_interfaceVel_one D hvel j

private lemma upstreamRight_sub_upstreamLeft_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) :
    D.upstreamRight j - D.upstreamLeft j = D.mesh.cellWidth j := by
  rw [DynamicMesh1D.upstreamRight_def, DynamicMesh1D.upstreamLeft_def,
    ← DynamicMesh1D.dynCellWidth_def, dynCellWidth_of_interfaceVel_one D hvel]

private lemma refToDyn_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t ξ : ℝ) :
    D.refToDyn j t ξ = ξ + (t - D.tEnd) := by
  rw [DynamicMesh1D.refToDyn_def, dynLeft_of_interfaceVel_one D hvel,
    dynCellWidth_of_interfaceVel_one D hvel, div_self (D.mesh.cellWidth_pos j).ne']
  ring

private lemma interfaceNumFlux_const_one_eq_zero {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ)
    (t : ℝ) (r : Fin (N + 1)) :
    interfaceNumFlux D hN (fun _ _ ↦ 1) numFlux U t r = 0 := by
  rw [interfaceNumFlux_def, hvel]
  exact hflux _ _

private lemma continuous_modalEval (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    Continuous (modalEval a b U) := by
  rw [show modalEval a b U = fun x ↦ (modalPoly a b U).eval x from
    funext fun x ↦ (eval_modalPoly a b U x).symm]
  exact poly_eval_continuous _

private lemma time_weight_sum_eq {s : ℕ} (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) (i : Fin s) :
    (∑ l : Fin (i.val + 1),
      (rk.alpha i l * (1 - rk.stageNode ⟨l.val, by omega⟩) - rk.beta i l)) =
      1 - rk.stageNode i.succ := by
  have ha : (∑ l : Fin (i.val + 1),
      (rk.alpha i l * (1 - rk.stageNode ⟨l.val, by omega⟩) - rk.beta i l)) =
      (∑ l : Fin (i.val + 1), rk.alpha i l) -
        ∑ l : Fin (i.val + 1), (rk.alpha i l * rk.stageNode ⟨l.val, by omega⟩ +
          rk.beta i l) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha, hrk.1.1 i, hrk.2 i]

private lemma integral_modalEval_modalProject_sq_le_of_integrable {a b : ℝ} (hab : a < b)
    (k : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b) :
    ∫ x in a..b, (modalEval a b (modalProject a b k f) x) ^ 2 ≤ ∫ x in a..b, (f x) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set U : Fin (k + 1) → ℝ := modalProject a b k f
  set P : ℝ → ℝ := modalEval a b U
  have hP_cont : Continuous P := continuous_modalEval a b U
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

private lemma poly_eq_quadratic_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n <;> simp [Polynomial.coeff_eq_zero_of_natDegree_lt,
    hp.trans_lt (by omega : 2 < _ + 3)]

private lemma poly_eval_shift_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) (y h : ℝ) :
    p.eval (y + h) =
      p.eval y + h * p.derivative.eval y + (h ^ 2 / 2) * p.derivative.derivative.eval y := by
  rw [poly_eq_quadratic_of_natDegree_le_two hp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_zero, zero_mul, zero_add, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  ring

private lemma poly_derivative_eval_shift_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (y h : ℝ) :
    p.derivative.eval (y + h) = p.derivative.eval y + h * p.derivative.derivative.eval y := by
  rw [poly_eq_quadratic_of_natDegree_le_two hp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_zero, zero_mul, zero_add, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
  ring

private lemma second_deriv_cellLegendrePoly_two (a b : ℝ) :
    (cellLegendrePoly a b 2).derivative.derivative =
      Polynomial.C (12 * Real.sqrt 5 / (b - a) ^ 2) := by
  have hrod := Quadrature.factorial_mul_shiftedLegendreReal_eq 2
  rw [Function.iterate_succ_apply', Function.iterate_one] at hrod
  have hP2_poly : Polynomial.C (2 : ℝ) * Quadrature.shiftedLegendreReal 2 =
      2 - 12 * Polynomial.X + 12 * Polynomial.X ^ 2 := by
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using hrod.trans (by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_add,
        Polynomial.derivative_ofNat, Polynomial.derivative_zero, Polynomial.C_eq_natCast,
        Polynomial.C_ofNat, Nat.cast_ofNat]
      ring)
  have hP2_dd : (Quadrature.shiftedLegendreReal 2).derivative.derivative = Polynomial.C 12 := by
    have hdd := congrArg (Polynomial.derivative ∘ Polynomial.derivative) hP2_poly
    simp only [Function.comp_apply, Polynomial.derivative_mul,
      Polynomial.derivative_zero, zero_mul, zero_add, sub_zero, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_ofNat, Polynomial.derivative_X,
      Polynomial.derivative_pow, mul_one, Polynomial.C_ofNat, Nat.cast_ofNat] at hdd
    norm_num at hdd
    ext n
    have hn := congrArg (fun q : ℝ[X] ↦ q.coeff n) hdd
    simp only [Polynomial.coeff_ofNat_mul] at hn
    simp only [← Polynomial.C_ofNat, Polynomial.coeff_C] at hn ⊢
    split_ifs at hn ⊢ <;> linarith
  have hcomp :
      ((Quadrature.shiftedLegendreReal 2).comp
        (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a))).derivative.derivative =
        Polynomial.C (12 * ((b - a)⁻¹) ^ 2) := by
    simp only [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one,
      Polynomial.C_comp, hP2_dd, Polynomial.C_mul]
    ext n; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_C]; split_ifs <;> ring
  rw [cellLegendrePoly_def]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, hcomp]
  rw [← Polynomial.C_mul]
  congr 1
  norm_num
  ring

private lemma geldgSpatialRHS_eq_ref_integral {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ}
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) (m : Fin (k + 1)) :
    geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U t j m =
      -c * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval
            (ξ - c * (t - D.tEnd)) := by
  have hw_ne : D.dynCellWidth j t ≠ 0 := (dynCellWidth_pos_of_interfaceVel_one D hvel j t).ne'
  rw [geldgSpatialRHS_apply, interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux,
    interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux]
  simp only [neg_zero, zero_mul, zero_add, Matrix.mulVec, dotProduct, geldgStiffnessMatrix_apply]
  have hterm : ∀ r : Fin (k + 1),
      (∫ x in D.dynLeft j t..D.dynRight j t,
        (1 - (1 + c)) * geldgTrialBasis D j r.val x t *
          deriv (fun y ↦ geldgTestBasis D j (1 + c) m.val y t) x) * U j r =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        -c * (U j r * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) r.val).eval ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval
            (ξ - c * (t - D.tEnd))) := fun r ↦ by
    rw [D.intervalIntegral_dyn_eq_ref j t, dynCellWidth_of_interfaceVel_one D hvel,
      div_self (D.mesh.cellWidth_pos j).ne', ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [mul_one, geldgTrialBasis_refToDyn D r.val hw_ne ξ, deriv_geldgTestBasis_x,
      refToDyn_of_interfaceVel_one D hvel]
    have harg : ξ + (t - D.tEnd) - (1 + c) * (t - D.tEnd) = ξ - c * (t - D.tEnd) := by ring
    rw [harg]; ring
  simp_rw [hterm]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin (k + 1))),
      IntervalIntegrable (fun ξ : ℝ ↦
        -c * (U j r * (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) r.val).eval ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval
            (ξ - c * (t - D.tEnd))))
        volume (D.mesh.cellLeft j) (D.mesh.cellRight j) := fun r _ ↦
    (((poly_eval_continuous _).const_mul (U j r)).mul
      ((poly_eval_continuous _).comp (continuous_id.sub continuous_const))).const_mul (-c)
      |>.intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  simp only [modalEval_def, Finset.sum_mul, Finset.mul_sum]

private lemma geldgMassMatrix_mulVec_eq_ref_integral {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (c : ℝ) {k : ℕ}
    (Uj : Fin (k + 1) → ℝ) (t : ℝ) (m : Fin (k + 1)) :
    ((geldgMassMatrix D j (1 + c) k t).mulVec Uj) m =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval
            (ξ - c * (t - D.tEnd)) := by
  have hw : 0 < D.dynCellWidth j t := dynCellWidth_pos_of_interfaceVel_one D hvel j t
  rw [← geldgMomentVec_eq_mulVec D (1 + c) Uj hw, geldgMomentVec_apply,
    D.intervalIntegral_dyn_eq_ref j t, dynCellWidth_of_interfaceVel_one D hvel,
    div_self (D.mesh.cellWidth_pos j).ne']
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [mul_one, geldgCellEval_def, D.dynToRef_refToDyn hw.ne', geldgTestBasis_def,
    refToDyn_of_interfaceVel_one D hvel]
  ring_nf

private lemma sldgStep_l2_le_upstream {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (k : ℕ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hu2 : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (uPrev x) ^ 2) volume
      (D.upstreamLeft j) (D.upstreamRight j)) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D k uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2 := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hup_lt : D.upstreamLeft j < D.upstreamRight j :=
    upstreamLeft_lt_upstreamRight_of_interfaceVel_one D hvel j
  have hparseval :
      (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D k uPrev j) x) ^ 2) =
      ∫ x in D.upstreamLeft j..D.upstreamRight j,
        (modalEval (D.upstreamLeft j) (D.upstreamRight j) (sldgStep D k uPrev j) x) ^ 2 := by
    rw [integral_modalEval_sq (D.mesh.cellLeft_lt_cellRight j),
      integral_modalEval_sq hup_lt, ← D.mesh.cellWidth_def,
      upstreamRight_sub_upstreamLeft_of_interfaceVel_one D hvel]
  rw [hparseval, sldgStep_def]
  exact integral_modalEval_modalProject_sq_le_of_integrable hup_lt k (hu j) (hu2 j)

/-! ### 2. $P^2$ SSP-RK2/RK3 equivalence and Forward Euler counterexamples (Remark 3.3) -/

private lemma geldgMassMatrix_mulVec_of_eq_two {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (c : ℝ)
    (Uj : Fin 3 → ℝ) (t : ℝ) (m : Fin 3) :
    ((geldgMassMatrix D j (1 + c) 2 t).mulVec Uj) m =
      D.mesh.cellWidth j * Uj m +
        c * (D.tEnd - t) * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ) +
        (c ^ 2 * (D.tEnd - t) ^ 2 / 2) * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              m.val).derivative.derivative.eval ξ) := by
  have hm_deg : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).natDegree ≤ 2 :=
    (natDegree_cellLegendrePoly_le _ _ m.val).trans (by omega)
  rw [geldgMassMatrix_mulVec_eq_ref_integral D hvel j c Uj t m]
  have hfun : ∀ ξ : ℝ,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval
            (ξ - c * (t - D.tEnd)) =
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ +
          (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ)) +
        (c ^ 2 * (D.tEnd - t) ^ 2 / 2) *
          (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              m.val).derivative.derivative.eval ξ) := fun ξ ↦ by
    rw [show ξ - c * (t - D.tEnd) = ξ + c * (D.tEnd - t) by ring,
      poly_eval_shift_of_natDegree_le_two hm_deg]
    ring
  simp_rw [hfun]
  have hP_cont := continuous_modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj
  have hi0 : IntervalIntegrable (fun ξ ↦
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ)
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    (hP_cont.mul (poly_eval_continuous _)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun ξ ↦
      (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ))
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    ((hP_cont.mul (poly_eval_continuous _)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ ↦
      (c ^ 2 * (D.tEnd - t) ^ 2 / 2) *
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            m.val).derivative.derivative.eval ξ))
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    ((hP_cont.mul (poly_eval_continuous _)).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hproj := congrFun (modalProject_modalEval (D.mesh.cellLeft_lt_cellRight j) Uj) m
  rw [modalProject_apply, ← D.mesh.cellWidth_def] at hproj
  rw [← mul_inv_cancel_left₀ (D.mesh.cellWidth_pos j).ne'
    (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ), hproj]

private lemma geldgSpatialRHS_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ)
    (U : Fin N → Fin 3 → ℝ) (t : ℝ) (j : Fin N) (m : Fin 3) :
    geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U t j m =
      -c * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ) -
        c ^ 2 * (D.tEnd - t) * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              m.val).derivative.derivative.eval ξ) := by
  have hm_deg : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).natDegree ≤ 2 :=
    (natDegree_cellLegendrePoly_le _ _ m.val).trans (by omega)
  rw [geldgSpatialRHS_eq_ref_integral D hN numFlux hvel hflux c U t j m]
  have hfun : ∀ ξ : ℝ,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval
            (ξ - c * (t - D.tEnd)) =
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ +
          (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              m.val).derivative.derivative.eval ξ) := fun ξ ↦ by
    rw [show ξ - c * (t - D.tEnd) = ξ + c * (D.tEnd - t) by ring,
      poly_derivative_eval_shift_of_natDegree_le_two hm_deg]
    ring
  simp_rw [hfun]
  have hP_cont := continuous_modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j)
  have hi1 : IntervalIntegrable (fun ξ ↦
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ)
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    (hP_cont.mul (poly_eval_continuous _)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ ↦
      (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
          m.val).derivative.derivative.eval ξ))
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    ((hP_cont.mul (poly_eval_continuous _)).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  ring

private lemma integral_modalEval_mul_deriv_eq_of_low_modes_eq {a b : ℝ} (hab : a < b)
    (U V : Fin 3 → ℝ) (h0 : U 0 = V 0) (h1 : U 1 = V 1) (m : Fin 3) :
    (∫ ξ in a..b, modalEval a b U ξ * (cellLegendrePoly a b m.val).derivative.eval ξ) =
      ∫ ξ in a..b, modalEval a b V ξ * (cellLegendrePoly a b m.val).derivative.eval ξ := by
  have hm : m.val < 3 := m.isLt
  have hd_deg : (cellLegendrePoly a b m.val).derivative.natDegree ≤ 1 :=
    (Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right
        ((natDegree_cellLegendrePoly_le a b m.val).trans (Nat.lt_succ_iff.mp hm)) 1)
  let W : Fin 3 → ℝ := modalProject a b 2 (fun ξ ↦ (cellLegendrePoly a b m.val).derivative.eval ξ)
  have hW_eq : ∀ ξ : ℝ, (cellLegendrePoly a b m.val).derivative.eval ξ = modalEval a b W ξ :=
    fun ξ ↦ (modalEval_modalProject_of_natDegree_le hab (k := 2) (hd_deg.trans (by decide)) ξ).symm
  simp_rw [hW_eq]
  rw [integral_modalEval_mul hab U W, integral_modalEval_mul hab V W, Fin.sum_univ_three,
    Fin.sum_univ_three, h0, h1]
  have hW2 : W 2 = 0 := by
    dsimp only [W]
    rw [modalProject_apply]
    have horth : ∫ x in a..b,
        (cellLegendrePoly a b m.val).derivative.eval x * (cellLegendrePoly a b 2).eval x = 0 := by
      have hW1 : ∀ x : ℝ, (cellLegendrePoly a b m.val).derivative.eval x =
          modalEval a b (modalProject a b 1 (fun y ↦
            (cellLegendrePoly a b m.val).derivative.eval y)) x :=
        fun x ↦ (modalEval_modalProject_of_natDegree_le hab (k := 1) hd_deg x).symm
      rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hW1 x]]
      simp only [modalEval_def, Finset.sum_mul, mul_assoc]
      have hint : ∀ r ∈ (Finset.univ : Finset (Fin 2)), IntervalIntegrable (fun x : ℝ ↦
          modalProject a b 1 (fun y ↦ (cellLegendrePoly a b m.val).derivative.eval y) r *
            ((cellLegendrePoly a b r.val).eval x * (cellLegendrePoly a b 2).eval x))
          volume a b := fun r _ ↦
        ((poly_eval_continuous _).mul (poly_eval_continuous _)).const_mul _
          |>.intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        ← mul_inv_cancel_left₀ (sub_ne_zero.mpr hab.ne')
          (∫ x in a..b, (cellLegendrePoly a b r.val).eval x * (cellLegendrePoly a b 2).eval x),
        cellLegendrePoly_orthonormal hab r.val 2]
      have hr2 : r.val ≠ 2 := by omega
      simp [hr2]
    have h2 : (2 : Fin 3).val = 2 := rfl
    rw [h2, horth, mul_zero]
  simp [hW2]

private lemma integral_modalEval_mul_second_deriv_eq_of_mode0_eq {a b : ℝ} (hab : a < b)
    (U V : Fin 3 → ℝ) (h0 : U 0 = V 0) (m : Fin 3) :
    (∫ ξ in a..b, modalEval a b U ξ * (cellLegendrePoly a b m.val).derivative.derivative.eval ξ) =
      ∫ ξ in a..b,
        modalEval a b V ξ * (cellLegendrePoly a b m.val).derivative.derivative.eval ξ := by
  have hm : m.val < 3 := m.isLt
  have hd1 : (cellLegendrePoly a b m.val).derivative.natDegree ≤ 1 :=
    (Polynomial.natDegree_derivative_le _).trans
      (Nat.sub_le_sub_right
        ((natDegree_cellLegendrePoly_le a b m.val).trans (Nat.lt_succ_iff.mp hm)) 1)
  have hdd_deg : (cellLegendrePoly a b m.val).derivative.derivative.natDegree ≤ 0 :=
    (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hd1 1)
  let c0 : ℝ := ((cellLegendrePoly a b m.val).derivative.derivative).coeff 0
  have hdd_const : ∀ ξ : ℝ,
      (cellLegendrePoly a b m.val).derivative.derivative.eval ξ = c0 := fun ξ ↦ by
    rw [Polynomial.eq_C_of_natDegree_le_zero hdd_deg, Polynomial.eval_C]
  simp_rw [hdd_const, mul_comm _ c0, intervalIntegral.integral_const_mul,
    integral_modalEval hab U, integral_modalEval hab V, h0]

private noncomputable def p2StageResidual {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (c : ℝ) (rk : ShuOsherRK s)
    (uPrev : ℝ → ℝ) (r : Fin (s + 1)) (j : Fin N) (m : Fin 3) : ℝ :=
  D.mesh.cellWidth j *
      (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev r j m -
        sldgStep D 2 uPrev j m) +
    c * ((1 - rk.stageNode r) * D.dt) *
      (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ) +
    (c ^ 2 * ((1 - rk.stageNode r) * D.dt) ^ 2 / 2) *
      (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            m.val).derivative.derivative.eval ξ)

private lemma geldgRKStages_succ_p2_rel_of_succ_integrals {N s : ℕ} (D : DynamicMesh1D N)
    (hN : 0 < N) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsRowNormalized) (uPrev : ℝ → ℝ) (i : Fin s) (j : Fin N)
    (hlow : ∀ l : Fin (i.val + 1),
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 0 = sldgStep D 2 uPrev j 0 ∧
        geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 1 = sldgStep D 2 uPrev j 1) (m : Fin 3)
    (hderiv_eq :
      (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ) =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ)
    (hsecond_eq :
      (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            m.val).derivative.derivative.eval ξ) =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            m.val).derivative.derivative.eval ξ) :
    p2StageResidual D hN numFlux c rk uPrev i.succ j m =
      ∑ l : Fin (i.val + 1),
        (rk.alpha i l * p2StageResidual D hN numFlux c rk uPrev ⟨l.val, by omega⟩ j m +
          rk.beta i l * D.dt *
            (-c * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                    m.val).derivative.eval ξ) -
              c ^ 2 * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) *
                (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                  modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                    (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                      m.val).derivative.derivative.eval ξ))) := by
  dsimp only [p2StageResidual]
  have hw_pos : 0 < D.dynCellWidth j (D.stageTime rk i.succ) :=
    dynCellWidth_pos_of_interfaceVel_one D hvel j _
  have hvec := congrFun (geldgMassMatrix_mulVec_geldgRKStages_succ D hN (fun _ _ ↦ 1) numFlux
    (fun _ ↦ 1 + c) rk 2 uPrev i hw_pos) m
  rw [geldgMassMatrix_mulVec_of_eq_two D hvel j c _ _ m, Finset.sum_apply,
    hderiv_eq, hsecond_eq] at hvec
  have hdt_succ : D.tEnd - D.stageTime rk i.succ = (1 - rk.stageNode i.succ) * D.dt := by
    rw [DynamicMesh1D.stageTime_def, D.dt_def]; ring
  rw [hdt_succ] at hvec
  have hl_eq : ∀ l : Fin (i.val + 1),
      (rk.alpha i l •
        (geldgMassMatrix D j (1 + c) 2 (D.stageTime rk ⟨l.val, by omega⟩)).mulVec
          (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
            ⟨l.val, by omega⟩ j) +
        (rk.beta i l * D.dt) •
          geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
            (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
              ⟨l.val, by omega⟩) (D.stageTime rk ⟨l.val, by omega⟩) j) m =
      rk.alpha i l * (D.mesh.cellWidth j * sldgStep D 2 uPrev j m) +
        (rk.alpha i l * (D.mesh.cellWidth j *
              (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
                  ⟨l.val, by omega⟩ j m - sldgStep D 2 uPrev j m) +
            c * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) *
              (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                    m.val).derivative.eval ξ) +
            (c ^ 2 * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) ^ 2 / 2) *
              (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                    m.val).derivative.derivative.eval ξ)) +
          rk.beta i l * D.dt *
            (-c * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                    m.val).derivative.eval ξ) -
              c ^ 2 * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) *
                (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                  modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                    (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                      m.val).derivative.derivative.eval ξ))) := fun l ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [geldgMassMatrix_mulVec_of_eq_two D hvel j c _ _ m,
      geldgSpatialRHS_of_eq_two D hN numFlux hvel hflux c _ _ j m,
      integral_modalEval_mul_deriv_eq_of_low_modes_eq (D.mesh.cellLeft_lt_cellRight j)
        _ (sldgStep D 2 uPrev j) (hlow l).1 (hlow l).2 m,
      integral_modalEval_mul_second_deriv_eq_of_mode0_eq (D.mesh.cellLeft_lt_cellRight j)
        _ (sldgStep D 2 uPrev j) (hlow l).1 m]
    have hdt_l : D.tEnd - D.stageTime rk ⟨l.val, by omega⟩ =
        (1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt := by
      rw [DynamicMesh1D.stageTime_def, D.dt_def]; ring
    rw [hdt_l]; ring
  simp_rw [hl_eq, Finset.sum_add_distrib, ← Finset.sum_mul, hrk.1 i, one_mul] at hvec
  rw [← Finset.sum_add_distrib] at hvec
  linear_combination hvec

private lemma geldgRKStages_succ_p2_low_modes_of_prev {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) (uPrev : ℝ → ℝ) (i : Fin s) (j : Fin N)
    (hlow : ∀ l : Fin (i.val + 1),
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 0 = sldgStep D 2 uPrev j 0 ∧
        geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 1 = sldgStep D 2 uPrev j 1) :
    geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j 0 =
        sldgStep D 2 uPrev j 0 ∧
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j 1 =
        sldgStep D 2 uPrev j 1 := by
  have hstep : ∀ (idx : Fin 3) (hidx : idx.val ≤ 1),
      ((∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              idx.val).derivative.eval ξ) =
        ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              idx.val).derivative.eval ξ) →
      ((∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              idx.val).derivative.derivative.eval ξ) =
        ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              idx.val).derivative.derivative.eval ξ) →
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j idx =
        sldgStep D 2 uPrev j idx := by
    intro idx hidx hd_eq hdd_eq
    have hrel := geldgRKStages_succ_p2_rel_of_succ_integrals D hN numFlux hvel hflux c rk hrk.1
      uPrev i j hlow idx hd_eq hdd_eq
    dsimp only [p2StageResidual] at hrel
    have hdd0 : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
        idx.val).derivative.derivative = 0 := by
      have hd_le : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
          idx.val).natDegree ≤ 1 := (natDegree_cellLegendrePoly_le _ _ idx.val).trans hidx
      rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd_le]; simp
    simp only [hdd0, Polynomial.eval_zero, mul_zero, intervalIntegral.integral_zero,
      sub_zero] at hrel
    have hl_zero : ∀ l : Fin (i.val + 1),
        geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j idx - sldgStep D 2 uPrev j idx = 0 := fun l ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hidx with h0 | h1
      · obtain rfl : idx = 0 := Fin.ext h0; exact sub_eq_zero.mpr (hlow l).1
      · obtain rfl : idx = 1 := Fin.ext h1; exact sub_eq_zero.mpr (hlow l).2
    simp_rw [hl_zero, mul_zero, zero_add, add_zero] at hrel
    have hterm : ∀ l : Fin (i.val + 1),
        rk.alpha i l * (c * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) *
            ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
              modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                  idx.val).derivative.eval ξ) +
          rk.beta i l * D.dt * (-c *
            ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
              modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                  idx.val).derivative.eval ξ) =
        (rk.alpha i l * (1 - rk.stageNode ⟨l.val, by omega⟩) - rk.beta i l) *
          (c * D.dt * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
            modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
              (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                idx.val).derivative.eval ξ) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.sum_mul, time_weight_sum_eq rk hrk i] at hrel
    have hsub0 : D.mesh.cellWidth j *
        (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          i.succ j idx - sldgStep D 2 uPrev j idx) = 0 := by
      linear_combination hrel
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left (D.mesh.cellWidth_pos j).ne')
  have hd0 : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (0 : Fin 3).val).derivative = 0 := by
    have h0_le : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
        (0 : Fin 3).val).natDegree ≤ 0 := natDegree_cellLegendrePoly_le _ _ 0
    rw [Polynomial.eq_C_of_natDegree_le_zero h0_le]
    simp
  have hdd0 : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (0 : Fin 3).val).derivative.derivative = 0 := by rw [hd0]; simp
  have hm0 := hstep 0 (by decide) (by rw [hd0]; simp) (by rw [hdd0]; simp)
  have hd1_le : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (1 : Fin 3).val).derivative.natDegree ≤ 0 := by
    have h1_le : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
        (1 : Fin 3).val).natDegree ≤ 1 := natDegree_cellLegendrePoly_le _ _ 1
    exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right h1_le 1)
  let d1 : ℝ := (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
    (1 : Fin 3).val).derivative.coeff 0
  have hd1_eq : ∀ ξ : ℝ, (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (1 : Fin 3).val).derivative.eval ξ = d1 := fun ξ ↦ by
    rw [Polynomial.eq_C_of_natDegree_le_zero hd1_le, Polynomial.eval_C]
  have hderiv1 :
      (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev i.succ j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (1 : Fin 3).val).derivative.eval ξ) =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
            (1 : Fin 3).val).derivative.eval ξ := by
    simp_rw [hd1_eq, mul_comm _ d1, intervalIntegral.integral_const_mul,
      integral_modalEval (D.mesh.cellLeft_lt_cellRight j), hm0]
  have hdd1 : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      (1 : Fin 3).val).derivative.derivative = 0 := by
    rw [Polynomial.eq_C_of_natDegree_le_zero hd1_le]; simp
  exact ⟨hm0, hstep 1 (by decide) hderiv1 (by rw [hdd1]; simp)⟩

private lemma geldgRKStages_succ_p2_rel {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) (uPrev : ℝ → ℝ) (i : Fin s) (j : Fin N)
    (hlow : ∀ l : Fin (i.val + 1),
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 0 = sldgStep D 2 uPrev j 0 ∧
        geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev
          ⟨l.val, by omega⟩ j 1 = sldgStep D 2 uPrev j 1) (m : Fin 3) :
    p2StageResidual D hN numFlux c rk uPrev i.succ j m =
      ∑ l : Fin (i.val + 1),
        (rk.alpha i l * p2StageResidual D hN numFlux c rk uPrev ⟨l.val, by omega⟩ j m +
          rk.beta i l * D.dt *
            (-c * (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                  (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                    m.val).derivative.eval ξ) -
              c ^ 2 * ((1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt) *
                (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
                  modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D 2 uPrev j) ξ *
                    (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
                      m.val).derivative.derivative.eval ξ))) := by
  obtain ⟨hsucc0, hsucc1⟩ :=
    geldgRKStages_succ_p2_low_modes_of_prev D hN numFlux hvel hflux c rk hrk uPrev i j hlow
  exact geldgRKStages_succ_p2_rel_of_succ_integrals D hN numFlux hvel hflux c rk hrk.1 uPrev i j
    hlow m
    (integral_modalEval_mul_deriv_eq_of_low_modes_eq (D.mesh.cellLeft_lt_cellRight j)
      _ (sldgStep D 2 uPrev j) hsucc0 hsucc1 m)
    (integral_modalEval_mul_second_deriv_eq_of_mode0_eq (D.mesh.cellLeft_lt_cellRight j)
      _ (sldgStep D 2 uPrev j) hsucc0 m)

private lemma geldgRKStages_p2_low_modes_eq {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (r : Fin (s + 1)) (j : Fin N) :
    geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev r j 0 =
        sldgStep D 2 uPrev j 0 ∧
      geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev r j 1 =
        sldgStep D 2 uPrev j 1 := by
  obtain ⟨m, hm⟩ := r
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | i
    · change geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev 0 j 0 =
          sldgStep D 2 uPrev j 0 ∧
        geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk 2 uPrev 0 j 1 =
          sldgStep D 2 uPrev j 1
      have h0 := geldgStageZero_eq_sldgStep (fun _ ↦ 1 + c) 2
        (upstreamCellWidth_pos_of_interfaceVel_one D hvel j) (hu j)
      rw [geldgRKStages_zero]
      exact ⟨congrFun h0 0, congrFun h0 1⟩
    · have hi : i < s := by omega
      exact geldgRKStages_succ_p2_low_modes_of_prev D hN numFlux hvel hflux c rk hrk uPrev
        ⟨i, hi⟩ j (fun l ↦ ih l.val l.isLt (Nat.lt_trans l.isLt hm))

/-- **$P^2$ Equivalence for SSP-RK2**: under $a(x, t) = 1$, $\nu_r = 1$, $\alpha_j = 1 + c$, and
`numFlux 1 1 uM uP = 0`, the $P^2$ (`k = 2`) GEL RK DG scheme with `sspRK2ShuOsher` time
discretization coincides identically with `sldgStep`. -/
theorem geldgRKStep_sspRK2_eq_sldgStep_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK2ShuOsher 2 uPrev =
      sldgStep D 2 uPrev := by
  ext j m
  have hrk := isStageTimeConsistent_sspRK2ShuOsher
  have hlow := fun r ↦
    geldgRKStages_p2_low_modes_eq D hN numFlux hvel hflux c sspRK2ShuOsher hrk hu r j
  have h0 := geldgStageZero_eq_sldgStep (fun _ ↦ 1 + c) 2
    (upstreamCellWidth_pos_of_interfaceVel_one D hvel j) (hu j)
  have hrel1 := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c sspRK2ShuOsher hrk uPrev
    ⟨0, by decide⟩ j (fun l ↦ hlow ⟨l.val, by omega⟩) m
  have hrel2 := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c sspRK2ShuOsher hrk uPrev
    ⟨1, by decide⟩ j (fun l ↦ hlow ⟨l.val, by omega⟩) m
  dsimp only [p2StageResidual] at hrel1 hrel2
  have ha00 : sspRK2ShuOsher.alpha ⟨0, by decide⟩ 0 = 1 := rfl
  have hb00 : sspRK2ShuOsher.beta ⟨0, by decide⟩ 0 = 1 := rfl
  have hd0_1 : sspRK2ShuOsher.stageNode ⟨(0 : Fin 1).val, by omega⟩ = 0 := rfl
  have hd1 : sspRK2ShuOsher.stageNode (⟨0, by decide⟩ : Fin 2).succ = 1 := rfl
  rw [Fin.sum_univ_one, ha00, hb00, hd0_1, hd1] at hrel1
  norm_num at hrel1
  have ha10 : sspRK2ShuOsher.alpha ⟨1, by decide⟩ 0 = 1 / 2 := rfl
  have ha11 : sspRK2ShuOsher.alpha ⟨1, by decide⟩ 1 = 1 / 2 := rfl
  have hb10 : sspRK2ShuOsher.beta ⟨1, by decide⟩ 0 = 0 := rfl
  have hb11 : sspRK2ShuOsher.beta ⟨1, by decide⟩ 1 = 1 / 2 := rfl
  have hd0_2 : sspRK2ShuOsher.stageNode ⟨(0 : Fin 2).val, by omega⟩ = 0 := rfl
  have hd1_2 : sspRK2ShuOsher.stageNode ⟨(1 : Fin 2).val, by omega⟩ = 1 := rfl
  have hd2 : sspRK2ShuOsher.stageNode (⟨1, by decide⟩ : Fin 2).succ = 1 := rfl
  rw [Fin.sum_univ_two, ha10, ha11, hb10, hb11, hd0_2, hd1_2, hd2] at hrel2
  norm_num at hrel2
  have hsub0 : D.mesh.cellWidth j *
      (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK2ShuOsher 2 uPrev j m -
        sldgStep D 2 uPrev j m) = 0 := by
    change D.mesh.cellWidth j *
      (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK2ShuOsher 2 uPrev
        2 j m - sldgStep D 2 uPrev j m) = 0
    rw [congrFun h0 m] at hrel1 hrel2
    linear_combination hrel2 + (1 / 2 : ℝ) * hrel1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left (D.mesh.cellWidth_pos j).ne')

/-- **$P^2$ Equivalence for SSP-RK3**: under $a(x, t) = 1$, $\nu_r = 1$, $\alpha_j = 1 + c$, and
`numFlux 1 1 uM uP = 0`, the $P^2$ (`k = 2`) GEL RK DG scheme with `sspRK3ShuOsher` time
discretization coincides identically with `sldgStep`. -/
theorem geldgRKStep_sspRK3_eq_sldgStep_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK3ShuOsher 2 uPrev =
      sldgStep D 2 uPrev := by
  ext j m
  have hrk := isStageTimeConsistent_sspRK3ShuOsher
  have hlow := fun r ↦
    geldgRKStages_p2_low_modes_eq D hN numFlux hvel hflux c sspRK3ShuOsher hrk hu r j
  have h0 := geldgStageZero_eq_sldgStep (fun _ ↦ 1 + c) 2
    (upstreamCellWidth_pos_of_interfaceVel_one D hvel j) (hu j)
  have hd1 : sspRK3ShuOsher.stageNode (⟨0, by decide⟩ : Fin 3).succ = 1 := rfl
  have hd2 : sspRK3ShuOsher.stageNode (⟨1, by decide⟩ : Fin 3).succ = 1 / 2 := rfl
  have hd3 : sspRK3ShuOsher.stageNode (⟨2, by decide⟩ : Fin 3).succ = 1 := rfl
  have hrel1 := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c sspRK3ShuOsher hrk uPrev
    ⟨0, by decide⟩ j (fun l ↦ hlow ⟨l.val, by omega⟩) m
  have hrel2 := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c sspRK3ShuOsher hrk uPrev
    ⟨1, by decide⟩ j (fun l ↦ hlow ⟨l.val, by omega⟩) m
  have hrel3 := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c sspRK3ShuOsher hrk uPrev
    ⟨2, by decide⟩ j (fun l ↦ hlow ⟨l.val, by omega⟩) m
  dsimp only [p2StageResidual] at hrel1 hrel2 hrel3
  have ha00 : sspRK3ShuOsher.alpha ⟨0, by decide⟩ 0 = 1 := rfl
  have hb00 : sspRK3ShuOsher.beta ⟨0, by decide⟩ 0 = 1 := rfl
  have hd0_1 : sspRK3ShuOsher.stageNode ⟨(0 : Fin 1).val, by omega⟩ = 0 := rfl
  rw [Fin.sum_univ_one, ha00, hb00, hd0_1, hd1] at hrel1
  norm_num at hrel1
  have ha10 : sspRK3ShuOsher.alpha ⟨1, by decide⟩ 0 = 3 / 4 := rfl
  have ha11 : sspRK3ShuOsher.alpha ⟨1, by decide⟩ 1 = 1 / 4 := rfl
  have hb10 : sspRK3ShuOsher.beta ⟨1, by decide⟩ 0 = 0 := rfl
  have hb11 : sspRK3ShuOsher.beta ⟨1, by decide⟩ 1 = 1 / 4 := rfl
  have hd0_2 : sspRK3ShuOsher.stageNode ⟨(0 : Fin 2).val, by omega⟩ = 0 := rfl
  have hd1_2 : sspRK3ShuOsher.stageNode ⟨(1 : Fin 2).val, by omega⟩ = 1 := rfl
  rw [Fin.sum_univ_two, ha10, ha11, hb10, hb11, hd0_2, hd1_2, hd2] at hrel2
  norm_num at hrel2
  have ha20 : sspRK3ShuOsher.alpha ⟨2, by decide⟩ 0 = 1 / 3 := rfl
  have ha21 : sspRK3ShuOsher.alpha ⟨2, by decide⟩ 1 = 0 := rfl
  have ha22 : sspRK3ShuOsher.alpha ⟨2, by decide⟩ 2 = 2 / 3 := rfl
  have hb20 : sspRK3ShuOsher.beta ⟨2, by decide⟩ 0 = 0 := rfl
  have hb21 : sspRK3ShuOsher.beta ⟨2, by decide⟩ 1 = 0 := rfl
  have hb22 : sspRK3ShuOsher.beta ⟨2, by decide⟩ 2 = 2 / 3 := rfl
  have hd0_3 : sspRK3ShuOsher.stageNode ⟨(0 : Fin 3).val, by omega⟩ = 0 := rfl
  have hd1_3 : sspRK3ShuOsher.stageNode ⟨(1 : Fin 3).val, by omega⟩ = 1 := rfl
  have hd2_3 : sspRK3ShuOsher.stageNode ⟨(2 : Fin 3).val, by omega⟩ = 1 / 2 := rfl
  rw [Fin.sum_univ_three, ha20, ha21, ha22, hb20, hb21, hb22,
    hd0_3, hd1_3, hd2_3, hd3] at hrel3
  norm_num at hrel3
  have hsub0 : D.mesh.cellWidth j *
      (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK3ShuOsher 2 uPrev j m -
        sldgStep D 2 uPrev j m) = 0 := by
    change D.mesh.cellWidth j *
      (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK3ShuOsher 2 uPrev
        3 j m - sldgStep D 2 uPrev j m) = 0
    rw [congrFun h0 m] at hrel1 hrel2 hrel3
    linear_combination hrel3 + (2 / 3 : ℝ) * hrel2 + (1 / 6 : ℝ) * hrel1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_left (D.mesh.cellWidth_pos j).ne')

/-- Unconditional single-step $L^2$ contractivity of the $P^2$ GEL RK DG scheme with SSP-RK2. -/
theorem geldgRKStep_sspRK2_l2_stable_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hu2 : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (uPrev x) ^ 2) volume
      (D.upstreamLeft j) (D.upstreamRight j)) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
            sspRK2ShuOsher 2 uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2 := by
  rw [geldgRKStep_sspRK2_eq_sldgStep_of_eq_two D hN numFlux hvel hflux c hu]
  exact sldgStep_l2_le_upstream D hvel 2 hu hu2

/-- Unconditional single-step $L^2$ contractivity of the $P^2$ GEL RK DG scheme with SSP-RK3. -/
theorem geldgRKStep_sspRK3_l2_stable_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hu2 : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (uPrev x) ^ 2) volume
      (D.upstreamLeft j) (D.upstreamRight j)) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
            sspRK3ShuOsher 2 uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2 := by
  rw [geldgRKStep_sspRK3_eq_sldgStep_of_eq_two D hN numFlux hvel hflux c hu]
  exact sldgStep_l2_le_upstream D hvel 2 hu hu2

/-- Unconditional single-step $L^2$ contractivity of the $P^2$ GEL RK DG scheme for both
SSP-RK2 and SSP-RK3 time discretizations. -/
theorem geldgRKStep_l2_stable_of_eq_two {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hu2 : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (uPrev x) ^ 2) volume
      (D.upstreamLeft j) (D.upstreamRight j)) :
    ((∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
            sspRK2ShuOsher 2 uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2) ∧
    ((∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
            sspRK3ShuOsher 2 uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2) :=
  ⟨geldgRKStep_sspRK2_l2_stable_of_eq_two D hN numFlux hvel hflux c hu hu2,
    geldgRKStep_sspRK3_l2_stable_of_eq_two D hN numFlux hvel hflux c hu hu2⟩

private lemma sldgStep_const_one_p2 {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) :
    sldgStep D 2 (fun _ ↦ 1) j 0 = 1 ∧ sldgStep D 2 (fun _ ↦ 1) j 2 = 0 := by
  have hup_lt : D.upstreamLeft j < D.upstreamRight j :=
    upstreamLeft_lt_upstreamRight_of_interfaceVel_one D hvel j
  refine ⟨?_, ?_⟩
  · rw [sldgStep_def, modalProject_apply]
    have h1 : ∀ x : ℝ, (1 : ℝ) * (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j)
        (0 : Fin 3).val).eval x =
        (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j) 0).eval x *
          (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j) 0).eval x := fun _ ↦ by simp
    simp_rw [h1]
    rw [cellLegendrePoly_orthonormal hup_lt 0 0]; simp
  · rw [sldgStep_def, modalProject_apply]
    have h1 : ∀ x : ℝ, (1 : ℝ) * (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j)
        (2 : Fin 3).val).eval x =
        (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j) 0).eval x *
          (cellLegendrePoly (D.upstreamLeft j) (D.upstreamRight j) 2).eval x := fun _ ↦ by simp
    simp_rw [h1]
    rw [cellLegendrePoly_orthonormal hup_lt 0 2]; simp

/-- Exact mode-`2` discrepancy of the $P^2$ GEL DG scheme with forward Euler time discretization
on unit constant data $u_{\mathrm{prev}} \equiv 1$:
$U_{j, 2}^{n+1} = -\frac{6\sqrt{5}\, c^2 \Delta t^2}{\Delta x_j^2}$. -/
theorem geldgRKStep_forwardEuler_p2_const_one {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (j : Fin N) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) forwardEulerShuOsher 2
        (fun _ ↦ 1) j 2 =
      -6 * Real.sqrt 5 * c ^ 2 * D.dt ^ 2 / (D.mesh.cellWidth j) ^ 2 := by
  have hrk := isStageTimeConsistent_forwardEulerShuOsher
  have hu : ∀ j' : Fin N,
      IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (D.upstreamLeft j') (D.upstreamRight j') :=
    fun _ ↦ continuousOn_const.intervalIntegrable
  have h0 := geldgStageZero_eq_sldgStep (fun _ ↦ 1 + c) 2
    (upstreamCellWidth_pos_of_interfaceVel_one D hvel j) (hu j)
  have hrel := geldgRKStages_succ_p2_rel D hN numFlux hvel hflux c forwardEulerShuOsher hrk
    (fun _ ↦ 1) ⟨0, by decide⟩ j
    (fun l ↦
      geldgRKStages_p2_low_modes_eq D hN numFlux hvel hflux c forwardEulerShuOsher hrk hu _ j) 2
  dsimp only [p2StageResidual] at hrel
  have ha00 : forwardEulerShuOsher.alpha ⟨0, by decide⟩ 0 = 1 := rfl
  have hb00 : forwardEulerShuOsher.beta ⟨0, by decide⟩ 0 = 1 := rfl
  have hd0_1 : forwardEulerShuOsher.stageNode ⟨(0 : Fin 1).val, by omega⟩ = 0 := rfl
  have hd1 : forwardEulerShuOsher.stageNode (⟨0, by decide⟩ : Fin 1).succ = 1 := rfl
  rw [Fin.sum_univ_one, ha00, hb00, hd0_1, hd1] at hrel
  norm_num at hrel
  rw [congrFun h0 2] at hrel
  obtain ⟨hsldg0, hsldg2⟩ := sldgStep_const_one_p2 D hvel j
  have hdd : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
      2).derivative.derivative =
      Polynomial.C (12 * Real.sqrt 5 / (D.mesh.cellWidth j) ^ 2) := by
    rw [D.mesh.cellWidth_def]; exact second_deriv_cellLegendrePoly_two _ _
  simp only [hdd, Polynomial.eval_C, mul_comm _ (12 * Real.sqrt 5 / (D.mesh.cellWidth j) ^ 2),
    intervalIntegral.integral_const_mul, integral_modalEval (D.mesh.cellLeft_lt_cellRight j),
    ← D.mesh.cellWidth_def, hsldg0, hsldg2, sub_zero, mul_one] at hrel
  have hw_ne : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  field_simp [hw_ne] at hrel
  rw [eq_div_iff (pow_ne_zero 2 hw_ne)]
  change geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) forwardEulerShuOsher 2
      (fun _ ↦ 1) 1 j 2 * (D.mesh.cellWidth j) ^ 2 = _
  linear_combination (1 / 2 : ℝ) * hrel

/-- Counterexample showing that $P^2$ GEL DG with forward Euler time discretization is not
equivalent to SL DG even when $a(x, t) = 1$, $\nu_r = 1$, and `numFlux 1 1 uM uP = 0`. -/
theorem not_geldgRKStep_forwardEuler_eq_sldgStep_p2 (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) :
    let D : DynamicMesh1D 1 := {
      mesh := MeshPartition1D.uniform 0 1 1 zero_lt_one Nat.one_pos
      tStart := 0
      tEnd := 1
      ht := zero_lt_one
      interfaceVel := fun _ ↦ 1
    }
    geldgRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux (fun _ ↦ 2) forwardEulerShuOsher 2
        (fun _ ↦ 1) ≠
      sldgStep D 2 (fun _ ↦ 1) := by
  intro D heq
  have hvel : D.interfaceVel = fun _ ↦ 1 := rfl
  have hdt : D.dt = 1 := by rw [D.dt_def]; change (1 : ℝ) - 0 = 1; ring
  have hcw : D.mesh.cellWidth 0 = 1 := by
    change (MeshPartition1D.uniform 0 1 1 zero_lt_one Nat.one_pos).cellWidth 0 = 1
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have h2 := congrFun (congrFun heq 0) 2
  rw [show (fun _ : Fin 1 ↦ (2 : ℝ)) = fun _ ↦ 1 + 1 from by ext; norm_num,
    geldgRKStep_forwardEuler_p2_const_one D Nat.one_pos numFlux hvel hflux 1 0, hdt, hcw,
    (sldgStep_const_one_p2 D hvel 0).2] at h2
  have hsqrt : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  norm_num at h2

/-- Counterexample showing that $P^2$ GEL DG with forward Euler time discretization is not
unconditionally $L^2$-stable even when $a(x, t) = 1$, $\nu_r = 1$, and `numFlux 1 1 uM uP = 0`. -/
theorem not_geldgRKStep_forwardEuler_l2_stable_p2 (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) :
    let D : DynamicMesh1D 1 := {
      mesh := MeshPartition1D.uniform 0 1 1 zero_lt_one Nat.one_pos
      tStart := 0
      tEnd := 1
      ht := zero_lt_one
      interfaceVel := fun _ ↦ 1
    }
    (∑ j : Fin 1, ∫ _ in D.upstreamLeft j..D.upstreamRight j, (1 : ℝ) ^ 2) <
      ∑ j : Fin 1, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux (fun _ ↦ 2) forwardEulerShuOsher 2
            (fun _ ↦ 1) j) x) ^ 2 := by
  intro D
  have hvel : D.interfaceVel = fun _ ↦ 1 := rfl
  have hdt : D.dt = 1 := by rw [D.dt_def]; change (1 : ℝ) - 0 = 1; ring
  have hcw : D.mesh.cellWidth 0 = 1 := by
    change (MeshPartition1D.uniform 0 1 1 zero_lt_one Nat.one_pos).cellWidth 0 = 1
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have hlhs : (∑ j : Fin 1, ∫ _ in D.upstreamLeft j..D.upstreamRight j, (1 : ℝ) ^ 2) = 1 := by
    rw [Fin.sum_univ_one]
    simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      upstreamRight_sub_upstreamLeft_of_interfaceVel_one D hvel]
    exact hcw
  have hrk := isStageTimeConsistent_forwardEulerShuOsher
  have hu : ∀ j' : Fin 1,
      IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (D.upstreamLeft j') (D.upstreamRight j') :=
    fun _ ↦ continuousOn_const.intervalIntegrable
  have hlow := geldgRKStages_p2_low_modes_eq D Nat.one_pos numFlux hvel hflux 1 forwardEulerShuOsher
    hrk hu (Fin.last 1) 0
  have hα2 : (fun _ : Fin 1 ↦ (2 : ℝ)) = fun _ ↦ 1 + 1 := by ext; norm_num
  have hm0 : geldgRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux (fun _ ↦ 2) forwardEulerShuOsher 2
      (fun _ ↦ 1) 0 0 = 1 := by
    rw [hα2, geldgRKStep_def, hlow.1, (sldgStep_const_one_p2 D hvel 0).1]
  have hm2 : geldgRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux (fun _ ↦ 2) forwardEulerShuOsher 2
      (fun _ ↦ 1) 0 2 = -6 * Real.sqrt 5 := by
    rw [hα2, geldgRKStep_forwardEuler_p2_const_one D Nat.one_pos numFlux hvel hflux 1 0, hdt, hcw]
    ring
  rw [hlhs, Fin.sum_univ_one, integral_modalEval_sq (D.mesh.cellLeft_lt_cellRight 0),
    ← D.mesh.cellWidth_def, hcw, one_mul, Fin.sum_univ_three, hm0, hm2]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (geldgRKStep D Nat.one_pos (fun _ _ ↦ 1) numFlux (fun _ ↦ 2)
    forwardEulerShuOsher 2 (fun _ ↦ 1) 0 1)]

end Papers.arxiv_2102_11383
