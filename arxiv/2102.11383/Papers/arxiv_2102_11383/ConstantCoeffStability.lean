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
public import Papers.arxiv_2102_11383.EquivalenceAndStability

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Constant-Coefficient Equivalence and $L^2$ Stability of GEL RK DG and SL DG

Formalization of Theorems 3.1 and 3.2 in Section 3.1 of `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and
Jing-Mei Qiu) under standard Lean axioms. Remark 3.3 ($P^2$ SSP-RK2/RK3 equivalence and Forward
Euler counterexamples) is formalized in `Papers.«arxiv-2102.11383».QuadraticRKStability`.

## Main declarations

* **Semi-discrete equivalence of GEL DG and SL DG (Theorem 3.1)**:
  `geldgNormMassMatrix_of_interfaceVel_one`, `hasDerivAt_geldgMassMatrix_of_interfaceVel_one`,
  `geldg_sldg_integral_rhs_eq`, `isSemiDiscreteGELDG_iff_isSemiDiscreteSLDG`.
* **Fully discrete equivalence and $L^2$ stability for $P^0$ and $P^1$ (Theorem 3.2)**:
  `geldgRKStep_eq_sldgStep_of_le_one`, `geldgRKStep_forwardEuler_eq_sldgStep_of_le_one`,
  `geldgRKStep_sspRK2_eq_sldgStep_of_le_one`, `geldgRKStep_sspRK3_eq_sldgStep_of_le_one`,
  `geldgRKStep_l2_stable_of_le_one`, `geldgPeriodicRKStep_l2_stable_of_le_one`.

## Source correspondence

* `algorithm_Q1.tex:876–953` (`\label{lemma:equivalence between GELDG and SLDG}`,
  `\label{the semi-discrete scheme for linear scaler equation}`,
  `\label{eqn:GELDG in integral form}`, `\label{eqn:SLDG in integral form}`):
  `geldgNormMassMatrix_of_interfaceVel_one`, `hasDerivAt_geldgMassMatrix_of_interfaceVel_one`,
  `geldg_sldg_integral_rhs_eq`, `isSemiDiscreteGELDG_iff_isSemiDiscreteSLDG`.
* `algorithm_Q1.tex:958–1011` (`\label{thm: fully_discrete_eqv}`):
  `geldgRKStep_eq_sldgStep_of_le_one`, `geldgRKStep_forwardEuler_eq_sldgStep_of_le_one`,
  `geldgRKStep_sspRK2_eq_sldgStep_of_le_one`, `geldgRKStep_sspRK3_eq_sldgStep_of_le_one`,
  `geldgRKStep_l2_stable_of_le_one`, `geldgPeriodicRKStep_l2_stable_of_le_one`.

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

private lemma dynRight_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    D.dynRight j t = D.mesh.cellRight j + (t - D.tEnd) := by
  simp [DynamicMesh1D.dynRight_def, dynNode_of_interfaceVel_one D hvel,
    MeshPartition1D.cellRight_def]

private lemma dynCellWidth_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    D.dynCellWidth j t = D.mesh.cellWidth j := by
  simp [DynamicMesh1D.dynCellWidth_eq, hvel]

private lemma dynCellWidth_pos_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t : ℝ) :
    0 < D.dynCellWidth j t := by
  rw [dynCellWidth_of_interfaceVel_one D hvel]; exact D.mesh.cellWidth_pos j

private lemma upstreamCellWidth_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) :
    D.upstreamCellWidth j = D.mesh.cellWidth j :=
  dynCellWidth_of_interfaceVel_one D hvel j D.tStart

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

private lemma isPeriodicVel_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) : D.IsPeriodicVel := by
  simp [DynamicMesh1D.isPeriodicVel_iff, hvel]

private lemma refToDyn_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t ξ : ℝ) :
    D.refToDyn j t ξ = ξ + (t - D.tEnd) := by
  rw [DynamicMesh1D.refToDyn_def, dynLeft_of_interfaceVel_one D hvel,
    dynCellWidth_of_interfaceVel_one D hvel, div_self (D.mesh.cellWidth_pos j).ne']
  ring

private lemma eldgAdjointVel_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (t x : ℝ) :
    D.eldgAdjointVel j t x = 1 := by
  have hw : D.dynCellWidth j t ≠ 0 := (dynCellWidth_pos_of_interfaceVel_one D hvel j t).ne'
  rw [DynamicMesh1D.eldgAdjointVel_def, hvel]
  dsimp only
  rw [neg_one_mul, one_mul]
  field_simp [hw]
  rw [DynamicMesh1D.dynCellWidth_def]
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

private lemma intervalIntegrable_periodicBrokenEval_sq {N : ℕ} (M : MeshPartition1D N) (hN : 0 < N)
    {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume a b := by
  have hper : Function.Periodic (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) M.domainLength :=
    fun x ↦ by dsimp only; rw [periodicBrokenEval_periodic M hN U x]
  have hcell : ∀ j : Fin N,
      IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume
        (M.node j.castSucc) (M.node j.succ) := fun j ↦ by
    rw [← M.cellLeft_def, ← M.cellRight_def]
    have hcont : Continuous fun x ↦ (modalEval (M.cellLeft j) (M.cellRight j) (U j) x) ^ 2 :=
      (continuous_modalEval (M.cellLeft j) (M.cellRight j) (U j)).pow 2
    refine (hcont.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (M.cellLeft_lt_cellRight j).le] at hx
    dsimp only
    rw [periodicBrokenEval_eq_modalEval_of_mem_Ico M hN U (Ioo_subset_Ico_self hx)]
  have hprefix : ∀ (m : ℕ) (hm : m < N + 1),
      IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume
        (M.node 0) (M.node ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ m ih =>
      intro hm
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      exact (ih (Nat.lt_succ_of_lt hm')).trans (hcell ⟨m, hm'⟩)
  have hdom : IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume
      M.leftDomain (M.leftDomain + M.domainLength) := by
    rw [show M.leftDomain + M.domainLength = M.node (Fin.last N) by
      rw [M.domainLength_def, M.rightDomain_def]; ring, M.leftDomain_def]
    exact hprefix N (Nat.lt_succ_self N)
  exact hper.intervalIntegrable (M.domainLength_pos hN).ne' hdom a b

private lemma poly_eq_quadratic_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n <;> simp [Polynomial.coeff_eq_zero_of_natDegree_lt,
    hp.trans_lt (by omega : 2 < _ + 3)]

private lemma poly_eval_shift_of_natDegree_le_one {p : ℝ[X]} (hp : p.natDegree ≤ 1) (y h : ℝ) :
    p.eval (y + h) = p.eval y + h * p.derivative.eval y := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma poly_derivative_eval_shift_of_natDegree_le_one {p : ℝ[X]} (hp : p.natDegree ≤ 1)
    (y h : ℝ) : p.derivative.eval (y + h) = p.derivative.eval y := by
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]; simp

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

/-! ### 2. Semi-discrete equivalence between GEL DG and SL DG (Theorem 3.1) -/

/-- Simplified reference-cell integral formula for the cell-normalized Petrov–Galerkin mass
matrix $A_j^{\mathrm{norm}}(t)$ when $a(x, t) = 1$, $\nu_r = 1$, and $\alpha_j = 1 + c$. -/
theorem geldgNormMassMatrix_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (c : ℝ) (k : ℕ) (t : ℝ)
    (i m : Fin (k + 1)) :
    geldgNormMassMatrix D j (1 + c) k t i m =
      (D.mesh.cellWidth j)⁻¹ * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).eval
            (ξ - c * (t - D.tEnd)) := by
  have hw : D.dynCellWidth j t = D.mesh.cellWidth j := dynCellWidth_of_interfaceVel_one D hvel j t
  have hw_ne : D.dynCellWidth j t ≠ 0 := (dynCellWidth_pos_of_interfaceVel_one D hvel j t).ne'
  rw [geldgNormMassMatrix_entry_eq_integral, D.intervalIntegral_dyn_eq_ref j t, hw,
    div_self (D.mesh.cellWidth_pos j).ne']
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [geldgTrialBasis_refToDyn D m.val hw_ne ξ, geldgTestBasis_def,
    refToDyn_of_interfaceVel_one D hvel]
  ring_nf

/-- Time derivative of the Petrov–Galerkin mass matrix $A_j(t)$ when $\nu_r = 1$ and
$\alpha_j = 1 + c$:
$[\dot{A}_j(t_0)]_{i, m} = -c \int_{\tilde{I}_j(t_0)} \tilde{\psi}_{j, m}(x, t_0)\,
\partial_x \psi_{j, i}(x, t_0)\,\mathrm{d}x$. -/
theorem hasDerivAt_geldgMassMatrix_of_interfaceVel_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (c : ℝ) (k : ℕ) (t₀ : ℝ)
    (i m : Fin (k + 1)) :
    HasDerivAt (fun τ ↦ geldgMassMatrix D j (1 + c) k τ i m)
      (-c * ∫ x in D.dynLeft j t₀..D.dynRight j t₀,
        geldgTrialBasis D j m.val x t₀ *
          deriv (fun y ↦ geldgTestBasis D j (1 + c) i.val y t₀) x) t₀ := by
  have hw : 0 < D.dynCellWidth j t₀ := dynCellWidth_pos_of_interfaceVel_one D hvel j t₀
  refine (hasDerivAt_geldgMassMatrix D (1 + c) k hw i m).congr_deriv ?_
  have hdiff : D.interfaceVel j.succ - D.interfaceVel j.castSucc = 0 := by simp [hvel]
  rw [hdiff, zero_mul, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [eldgAdjointVel_of_interfaceVel_one D hvel]; ring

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

/-- Time-integrated Petrov–Galerkin flux-free conservation identity for a time-independent modal
state $U_0$:
$A_j(t_{\mathrm{End}})\,U_{0, j} - A_j(t_{\mathrm{Start}})\,U_{0, j} =
\int_{t_{\mathrm{Start}}}^{t_{\mathrm{End}}}
\mathcal{L}_j^{\mathrm{GELDG}}(U_0, \tau)\,\mathrm{d}\tau$.
-/
theorem geldg_sldg_integral_rhs_eq {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ}
    (U₀ : Fin N → Fin (k + 1) → ℝ) (j : Fin N) :
    (geldgMassMatrix D j (1 + c) k D.tEnd).mulVec (U₀ j) -
        (geldgMassMatrix D j (1 + c) k D.tStart).mulVec (U₀ j) =
      ∫ τ in D.tStart..D.tEnd,
        geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U₀ τ j := by
  have hderiv : ∀ (τ : ℝ) (i : Fin (k + 1)),
      HasDerivAt (fun s ↦ ((geldgMassMatrix D j (1 + c) k s).mulVec (U₀ j)) i)
        (geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U₀ τ j i) τ := by
    intro τ i
    simp only [Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt
        (fun s ↦ ∑ m : Fin (k + 1), geldgMassMatrix D j (1 + c) k s i m * U₀ j m)
        (∑ m : Fin (k + 1),
          (-c * ∫ x in D.dynLeft j τ..D.dynRight j τ,
            geldgTrialBasis D j m.val x τ *
              deriv (fun y ↦ geldgTestBasis D j (1 + c) i.val y τ) x) * U₀ j m) τ :=
      HasDerivAt.fun_sum fun m _ ↦
        (hasDerivAt_geldgMassMatrix_of_interfaceVel_one D hvel j c k τ i m).mul_const (U₀ j m)
    refine hsum.congr_deriv ?_
    rw [geldgSpatialRHS_apply, interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux,
      interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux]
    simp only [neg_zero, zero_mul, zero_add, Matrix.mulVec, dotProduct, geldgStiffnessMatrix_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hcont_i : ∀ i : Fin (k + 1),
      Continuous (fun τ ↦
        geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U₀ τ j i) := by
    intro i
    rw [show (fun τ ↦ geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U₀ τ j i) =
        fun τ ↦ -c * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U₀ j) ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).derivative.eval
              (ξ - c * (τ - D.tEnd)) from
      funext fun τ ↦ geldgSpatialRHS_eq_ref_integral D hN numFlux hvel hflux c U₀ τ j i]
    have hP_cont := continuous_modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U₀ j)
    have hjoint : Continuous (fun p : ℝ × ℝ ↦
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U₀ j) p.2 *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) i.val).derivative.eval
            (p.2 - c * (p.1 - D.tEnd))) :=
      (hP_cont.comp continuous_snd).mul
        ((poly_eval_continuous _).comp
          (continuous_snd.sub (continuous_const.mul (continuous_fst.sub continuous_const))))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _)
  have hint : IntervalIntegrable
      (fun τ ↦ geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U₀ τ j)
      volume D.tStart D.tEnd :=
    (continuous_pi_iff.mpr hcont_i).intervalIntegrable D.tStart D.tEnd
  ext i
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) i
    ).intervalIntegral_comp_comm hint).symm
  dsimp only [ContinuousLinearMap.proj_apply] at hproj
  rw [Pi.sub_apply, hproj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ i)
      ((hcont_i i).intervalIntegrable D.tStart D.tEnd)]

/-- **Semi-Discrete Equivalence of GEL DG and SL DG**: for constant-coefficient advection
$u_t + u_x = 0$ with exact characteristic partition $\nu_r = 1$, perturbed adjoint velocity
$\alpha_j = 1 + c$, and characteristic-consistent flux `numFlux 1 1 uM uP = 0`, the semi-discrete
GEL DG scheme is equivalent to the semi-discrete SL DG scheme for every polynomial degree $k$. -/
theorem isSemiDiscreteGELDG_iff_isSemiDiscreteSLDG {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ}
    (U : ℝ → Fin N → Fin (k + 1) → ℝ) :
    IsSemiDiscreteGELDG D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U ↔
      IsSemiDiscreteSLDG D U := by
  rw [isSemiDiscreteGELDG_iff_isSemiDiscreteELDG D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U
    (fun j ↦ upstreamCellWidth_pos_of_interfaceVel_one D hvel j)
    (fun _ _ _ ↦ continuousOn_const.intervalIntegrable)]
  have hrhs : ∀ (j : Fin N) (t : ℝ) (i : Fin (k + 1)),
      eldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (U t) t j i = 0 := fun j t i ↦ by
    rw [eldgSpatialRHS_apply, interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux,
      interfaceNumFlux_const_one_eq_zero D hN numFlux hvel hflux]
    simp [eldgStiffnessMatrix_apply, eldgAdjointVel_of_interfaceVel_one D hvel,
      Matrix.mulVec, dotProduct]
  constructor
  · intro held j t ht i
    have hd := held j t ht i
    rw [hrhs] at hd
    have hfun : (fun τ ↦ U τ j i) =
        fun τ ↦ (D.mesh.cellWidth j)⁻¹ * (D.dynCellWidth j τ * U τ j i) := funext fun τ ↦ by
      rw [dynCellWidth_of_interfaceVel_one D hvel,
        inv_mul_cancel_left₀ (D.mesh.cellWidth_pos j).ne']
    rw [hfun]
    simpa using hd.const_mul (D.mesh.cellWidth j)⁻¹
  · intro hsldg j t ht i
    have hd := hsldg j t ht i
    rw [hrhs]
    have hfun : (fun τ ↦ D.dynCellWidth j τ * U τ j i) =
        fun τ ↦ D.mesh.cellWidth j * U τ j i := funext fun τ ↦ by
      rw [dynCellWidth_of_interfaceVel_one D hvel]
    rw [hfun]
    simpa using hd.const_mul (D.mesh.cellWidth j)

/-! ### 3. Reference-cell moment formulas for fully discrete Shu–Osher RK stages -/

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

private lemma geldgMassMatrix_mulVec_of_le_one {N : ℕ} (D : DynamicMesh1D N)
    (hvel : D.interfaceVel = fun _ ↦ 1) (j : Fin N) (c : ℝ) {k : ℕ} (hk : k ≤ 1)
    (Uj : Fin (k + 1) → ℝ) (t : ℝ) (m : Fin (k + 1)) :
    ((geldgMassMatrix D j (1 + c) k t).mulVec Uj) m =
      D.mesh.cellWidth j * Uj m +
        c * (D.tEnd - t) * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j)
              m.val).derivative.eval ξ := by
  have hm_deg : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).natDegree ≤ 1 :=
    (natDegree_cellLegendrePoly_le _ _ m.val).trans (by omega)
  rw [geldgMassMatrix_mulVec_eq_ref_integral D hvel j c Uj t m]
  have hfun : ∀ ξ : ℝ,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval
            (ξ - c * (t - D.tEnd)) =
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ +
          (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
            (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ) :=
    fun ξ ↦ by
      rw [show ξ - c * (t - D.tEnd) = ξ + c * (D.tEnd - t) by ring,
        poly_eval_shift_of_natDegree_le_one hm_deg]
      ring
  simp_rw [hfun]
  have hP_cont := continuous_modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj
  have hi1 : IntervalIntegrable (fun ξ ↦
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ)
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    (hP_cont.mul (poly_eval_continuous _)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ ↦
      (c * (D.tEnd - t)) * (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ))
      volume (D.mesh.cellLeft j) (D.mesh.cellRight j) :=
    ((hP_cont.mul (poly_eval_continuous _)).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hproj := congrFun (modalProject_modalEval (D.mesh.cellLeft_lt_cellRight j) Uj) m
  rw [modalProject_apply, ← D.mesh.cellWidth_def] at hproj
  rw [← mul_inv_cancel_left₀ (D.mesh.cellWidth_pos j).ne'
    (∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
      modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) Uj ξ *
        (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).eval ξ), hproj]

private lemma geldgSpatialRHS_of_le_one {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ} (hk : k ≤ 1)
    (U : Fin N → Fin (k + 1) → ℝ) (t : ℝ) (j : Fin N) (m : Fin (k + 1)) :
    geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) U t j m =
      -c * ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (U j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).derivative.eval ξ := by
  have hm_deg : (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) m.val).natDegree ≤ 1 :=
    (natDegree_cellLegendrePoly_le _ _ m.val).trans (by omega)
  rw [geldgSpatialRHS_eq_ref_integral D hN numFlux hvel hflux c U t j m]
  congr 1
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [show ξ - c * (t - D.tEnd) = ξ + c * (D.tEnd - t) by ring,
    poly_derivative_eval_shift_of_natDegree_le_one hm_deg]

/-! ### 4. Fully discrete equivalence and $L^2$ stability for $P^0$ and $P^1$ (Theorem 3.2) -/

private lemma geldgRKStages_eq_sldgStep_of_le_one {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (r : Fin (s + 1)) :
    geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev r =
      sldgStep D k uPrev := by
  obtain ⟨m, hm⟩ := r
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | i
    · change geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev 0 =
        sldgStep D k uPrev
      rw [geldgRKStages_zero]
      funext j
      exact geldgStageZero_eq_sldgStep (fun _ ↦ 1 + c) k
        (upstreamCellWidth_pos_of_interfaceVel_one D hvel j) (hu j)
    · have hi : i < s := by omega
      change geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev
          (⟨i, hi⟩ : Fin s).succ = sldgStep D k uPrev
      funext j
      have hw_pos : 0 < D.dynCellWidth j (D.stageTime rk (⟨i, hi⟩ : Fin s).succ) :=
        dynCellWidth_pos_of_interfaceVel_one D hvel j _
      have hunit := isUnit_geldgMassMatrix D (1 + c) k hw_pos
      have hinj : Function.Injective
          ((geldgMassMatrix D j (1 + c) k (D.stageTime rk (⟨i, hi⟩ : Fin s).succ)).mulVec) :=
        Matrix.mulVec_injective_of_isUnit hunit
      apply hinj
      rw [geldgMassMatrix_mulVec_geldgRKStages_succ D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
        rk k uPrev ⟨i, hi⟩ hw_pos]
      ext idx
      rw [Finset.sum_apply,
        geldgMassMatrix_mulVec_of_le_one D hvel j c hk (sldgStep D k uPrev j) _ idx]
      set I1 : ℝ := ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (sldgStep D k uPrev j) ξ *
          (cellLegendrePoly (D.mesh.cellLeft j) (D.mesh.cellRight j) idx.val).derivative.eval ξ
      have hl_term : ∀ l : Fin (i + 1),
          (rk.alpha ⟨i, hi⟩ l •
            (geldgMassMatrix D j (1 + c) k (D.stageTime rk ⟨l.val, by omega⟩)).mulVec
              (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev
                ⟨l.val, by omega⟩ j) +
            (rk.beta ⟨i, hi⟩ l * D.dt) •
              geldgSpatialRHS D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c)
                (geldgRKStages D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev
                  ⟨l.val, by omega⟩) (D.stageTime rk ⟨l.val, by omega⟩) j) idx =
          rk.alpha ⟨i, hi⟩ l * (D.mesh.cellWidth j * sldgStep D k uPrev j idx) +
            c * D.dt * (rk.alpha ⟨i, hi⟩ l * (1 - rk.stageNode ⟨l.val, by omega⟩) -
              rk.beta ⟨i, hi⟩ l) * I1 := fun l ↦ by
        rw [ih l.val (by omega) (by omega)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [geldgMassMatrix_mulVec_of_le_one D hvel j c hk (sldgStep D k uPrev j) _ idx,
          geldgSpatialRHS_of_le_one D hN numFlux hvel hflux c hk (sldgStep D k uPrev) _ j idx]
        have hdt_eq : D.tEnd - D.stageTime rk ⟨l.val, by omega⟩ =
            (1 - rk.stageNode ⟨l.val, by omega⟩) * D.dt := by
          rw [DynamicMesh1D.stageTime_def, D.dt_def]; ring
        rw [hdt_eq]; dsimp only [I1]; ring
      simp_rw [hl_term, Finset.sum_add_distrib, ← Finset.sum_mul, hrk.1.1 ⟨i, hi⟩, one_mul]
      congr 1
      have hdt_succ : D.tEnd - D.stageTime rk (⟨i, hi⟩ : Fin s).succ =
          (1 - rk.stageNode (⟨i, hi⟩ : Fin s).succ) * D.dt := by
        rw [DynamicMesh1D.stageTime_def, D.dt_def]; ring
      rw [hdt_succ, ← Finset.mul_sum, time_weight_sum_eq rk hrk ⟨i, hi⟩]
      ring

/-- **Fully Discrete Equivalence for $P^0$ and $P^1$**: under $a(x, t) = 1$, $\nu_r = 1$,
$\alpha_j = 1 + c$, and `numFlux 1 1 uM uP = 0`, the single-step fully discrete GEL RK DG scheme
with any stage-time-consistent Shu–Osher RK time discretization coincides identically with the
exact SL DG step for $k \le 1$. -/
theorem geldgRKStep_eq_sldgStep_of_le_one {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev =
      sldgStep D k uPrev :=
  geldgRKStages_eq_sldgStep_of_le_one D hN numFlux hvel hflux c rk hrk hk hu (Fin.last s)

/-- Specialization of $P^0$/$P^1$ fully discrete equivalence to forward Euler time stepping. -/
theorem geldgRKStep_forwardEuler_eq_sldgStep_of_le_one {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) forwardEulerShuOsher k uPrev =
      sldgStep D k uPrev :=
  geldgRKStep_eq_sldgStep_of_le_one D hN numFlux hvel hflux c forwardEulerShuOsher
    isStageTimeConsistent_forwardEulerShuOsher hk hu

/-- Specialization of $P^0$/$P^1$ fully discrete equivalence to second-order SSP-RK2 time
stepping. -/
theorem geldgRKStep_sspRK2_eq_sldgStep_of_le_one {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK2ShuOsher k uPrev =
      sldgStep D k uPrev :=
  geldgRKStep_eq_sldgStep_of_le_one D hN numFlux hvel hflux c sspRK2ShuOsher
    isStageTimeConsistent_sspRK2ShuOsher hk hu

/-- Specialization of $P^0$/$P^1$ fully discrete equivalence to third-order SSP-RK3 time
stepping. -/
theorem geldgRKStep_sspRK3_eq_sldgStep_of_le_one {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j)) :
    geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) sspRK3ShuOsher k uPrev =
      sldgStep D k uPrev :=
  geldgRKStep_eq_sldgStep_of_le_one D hN numFlux hvel hflux c sspRK3ShuOsher
    isStageTimeConsistent_sspRK3ShuOsher hk hu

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

/-- Unconditional single-step $L^2$ contractivity of the fully discrete GEL RK DG scheme for
$k \le 1$ against the upstream $L^2$ norm of `uPrev`, regardless of CFL number or perturbation
$c$. -/
theorem geldgRKStep_l2_stable_of_le_one {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) {k : ℕ} (hk : k ≤ 1) {uPrev : ℝ → ℝ}
    (hu : ∀ j : Fin N, IntervalIntegrable uPrev volume (D.upstreamLeft j) (D.upstreamRight j))
    (hu2 : ∀ j : Fin N, IntervalIntegrable (fun x ↦ (uPrev x) ^ 2) volume
      (D.upstreamLeft j) (D.upstreamRight j)) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k uPrev j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2 := by
  rw [geldgRKStep_eq_sldgStep_of_le_one D hN numFlux hvel hflux c rk hrk hk hu]
  exact sldgStep_l2_le_upstream D hvel k hu hu2

/-- Unconditional periodic $L^2$ stability of the fully discrete GEL RK DG scheme for $k \le 1$:
$\|u_h^{n+1}\|_{L^2}^2 \le \|u_h^n\|_{L^2}^2$ for any stage-time-consistent Shu–Osher RK scheme
and any perturbation $c$. -/
theorem geldgPeriodicRKStep_l2_stable_of_le_one {N s : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) (hvel : D.interfaceVel = fun _ ↦ 1)
    (hflux : ∀ uM uP, numFlux 1 1 uM uP = 0) (c : ℝ) (rk : ShuOsherRK s)
    (hrk : rk.IsStageTimeConsistent) {k : ℕ} (hk : k ≤ 1)
    (Un : Fin N → Fin (k + 1) → ℝ) :
    (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j)
          (geldgPeriodicRKStep D hN (fun _ _ ↦ 1) numFlux (fun _ ↦ 1 + c) rk k Un j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
        (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) ^ 2 := by
  rw [geldgPeriodicRKStep_def]
  refine (geldgRKStep_l2_stable_of_le_one D hN numFlux hvel hflux c rk hrk hk
    (fun j ↦ intervalIntegrable_periodicBrokenEval D.mesh hN Un _ _)
    (fun j ↦ intervalIntegrable_periodicBrokenEval_sq D.mesh hN Un _ _)).trans_eq ?_
  have hper_sq : Function.Periodic (fun x ↦ (periodicBrokenEval D.mesh hN Un x) ^ 2)
      D.mesh.domainLength := fun x ↦ by dsimp only; rw [periodicBrokenEval_periodic D.mesh hN Un x]
  rw [D.sum_upstream_intervalIntegral_periodic (isPeriodicVel_of_interfaceVel_one D hvel) hper_sq
    (intervalIntegrable_periodicBrokenEval_sq D.mesh hN Un)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (uIoo (D.mesh.cellLeft j) (D.mesh.cellRight j)).EqOn
      (fun x ↦ (periodicBrokenEval D.mesh hN Un x) ^ 2)
      (fun x ↦ (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) ^ 2) :=
    fun x hx ↦ by
      rw [uIoo_of_le (D.mesh.cellLeft_lt_cellRight j).le] at hx
      dsimp only
      rw [periodicBrokenEval_eq_modalEval_of_mem_Ico D.mesh hN Un (Ioo_subset_Ico_self hx)]
  exact intervalIntegral.integral_congr_uIoo heq

end Papers.arxiv_2102_11383
