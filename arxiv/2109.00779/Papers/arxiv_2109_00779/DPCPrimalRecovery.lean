module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00779.DPCOuterGradient

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Dirty Paper Coding SINR Balancing: Projected-Gradient Iteration and Primal Recovery

This module formalizes Sections IV-B.4 and IV-B.5 (Eq. (36)) of Xiang Liu, Tianyao Huang, and
Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit
Covariance Constraint* (`arXiv:2109.00779v1`), in Lean with standard Lean axioms.

## Main declarations

* **Projected-gradient step, variational inequality, and outer line-search iteration
  (Section IV-B.3–IV-B.4, Eq. (35))**:
  `projOmega2_eq_iff_variational`, `dpcOuterStep`, `dpcOuterStep_eq_projOmega2`,
  `dpcOuterStep_mem_omega2`, `dpcOuterDescentDir`, `dpcOuterGrad_dot_descentDir_le`,
  `dpcOuterIter`, `dpcOuterIter_mem_omega2`, `dpcOuterIter_posDef`.
* **Primal precoder recovery and global optimality of interior stationary points
  (Section IV-B.5, Eqs. (36)–(37))**:
  `dpcBalancingRecoverScales`, `dpcBalancingRecoverScales_pos`,
  `dpcBalancingRecoverScales_sinr_eq`, `dpcBalancingRecoverFu`,
  `dpcDualMatrixStep_mulVec_dpcBalancingRecoverFu_col`,
  `dpcBalancingRecoverFu_mul_conjTranspose_eq`,
  `dpcOuterGrad_eq_neg_smul_recoverFu_mul_conjTranspose`,
  `re_trace_mul_dpcBalancingRecoverFu_eq_one`,
  `dpcOuterStep_eq_self_iff_posSemidef_recoverFu`,
  `dpcPowerReducedFeasible_of_dpcOuterStep_eq_self`,
  `isMinOn_dpcInnerOptVal_iff_dpcOuterStep_eq_self`,
  `recover_optimal_dpc_of_dual_min`, `dpcAlgorithm_witness_fin_two`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`, Section IV-B.3 (Eq. (35)), Section IV-B.4, and Section IV-B.5
(Eqs. (36)–(37)). Theorems `isMinOn_dpcInnerOptVal_iff_dpcOuterStep_eq_self` and
`dpcPowerReducedFeasible_of_dpcOuterStep_eq_self` establish invexity of `\gamma_o(Y)` on the
positive definite interior of `\Omega_2`.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### Private Matrix and Frobenius-Norm Utilities -/

section Helpers

open scoped Matrix.Norms.Frobenius

private lemma symmPart_eq_self {r : ℕ} {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : Z.IsHermitian) :
    (((2 : ℝ)⁻¹ : ℂ) • (Z + Zᴴ)) = Z := by
  rw [hZ.eq]; ext i j; simp; ring

private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]

private lemma mulVec_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ f = (star u ⬝ᵥ f) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ ?_
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm,
      show star x ⬝ᵥ v = star (star v ⬝ᵥ x) by simp [dotProduct, mul_comm],
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h1, Complex.nonneg_iff]; exact ⟨sq_nonneg _, rfl⟩

private lemma posDef_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]
  exact hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ (posSemidef_vecMulVec_self (u i)).smul (hd i))

private lemma posSemidef_mul_trace_re_nonneg {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [show (A * B).trace = (S * B * Sᴴ).trace by
    rw [hS_herm, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B), Matrix.mul_assoc]]
  have hpsd : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1

private lemma frobenius_norm_sq_sub_smul {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) (θ : ℝ) :
    ‖A - θ • B‖ ^ 2 = ‖A‖ ^ 2 - 2 * θ * (Aᴴ * B).trace.re + θ ^ 2 * ‖B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hentry (i j : Fin r) :
      Complex.normSq ((A - θ • B) i j) =
        Complex.normSq (A i j) - 2 * θ * (star (A i j) * B i j).re +
          θ ^ 2 * Complex.normSq (B i j) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have htr : ∑ i : Fin r, ∑ j : Fin r, (star (A i j) * B i j).re = (Aᴴ * B).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [htr]

private lemma frobenius_norm_sq_eq_re_trace_mul_self {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A * A).trace.re := by
  have h0 := frobenius_norm_sq_sub_smul A A 1
  rw [one_smul, sub_self, norm_zero, zero_pow two_ne_zero, hA.eq] at h0
  linarith

private lemma re_star_dotProduct_self {r : ℕ} (x : Fin r → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin r, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

end Helpers

/-! ### 1. Projected-Gradient Step, Variational Inequality, and Outer Iteration -/

section ProjectedGradient

open scoped Matrix.Norms.Frobenius

/-- Variational inequality characterization of the spectral Frobenius projection `projOmega2` onto
`omega2 r`: for any Hermitian `Y`, `X = projOmega2 hr Y hY` holds if and only if `X ∈ omega2 r` and
`Re(tr((Y - X)(Z - X))) ≤ 0` for all `Z ∈ omega2 r`. -/
theorem projOmega2_eq_iff_variational {r : ℕ} (hr : 0 < r) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY : Y.IsHermitian) (X : Matrix (Fin r) (Fin r) ℂ) :
    X = projOmega2 hr Y hY ↔
      X ∈ omega2 r ∧ ∀ Z ∈ omega2 r, ((Y - X) * (Z - X)).trace.re ≤ 0 := by
  have hmin_iff : X = projOmega2 hr Y hY ↔
      X ∈ omega2 r ∧ ∀ Z ∈ omega2 r, ‖Y - X‖ ≤ ‖Y - Z‖ := by
    refine ⟨fun h ↦ h ▸ ⟨projOmega2_mem hr Y hY, fun Z hZ ↦ projOmega2_norm_le hr hY hZ⟩,
      fun ⟨hX, hmin⟩ ↦ ?_⟩
    exact (existsUnique_projOmega2 hr hY).unique ⟨hX, hmin⟩
      ⟨projOmega2_mem hr Y hY, fun Z hZ ↦ projOmega2_norm_le hr hY hZ⟩
  rw [hmin_iff]
  refine and_congr_right fun hX ↦ ?_
  have hYX_herm : (Y - X).IsHermitian := hY.sub (mem_omega2_iff.mp hX).1.isHermitian
  refine ⟨fun hmin Z hZ ↦ ?_, fun hvar Z hZ ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    set C : ℝ := ((Y - X) * (Z - X)).trace.re
    set D : ℝ := ‖Z - X‖ ^ 2
    have hD_nn : 0 ≤ D := sq_nonneg _
    set θ : ℝ := min 1 (C / (D + 1))
    have hθ_pos : 0 < θ := lt_min one_pos (div_pos hgt (by positivity))
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    have hθ_leC : θ ≤ C / (D + 1) := min_le_right _ _
    let W : Matrix (Fin r) (Fin r) ℂ := (1 - θ) • X + θ • Z
    have hW_mem : W ∈ omega2 r :=
      convex_omega2 r hX hZ (sub_nonneg.mpr hθ_le1) hθ_pos.le (sub_add_cancel 1 θ)
    have hYW : Y - W = (Y - X) - θ • (Z - X) := by
      dsimp only [W]; rw [sub_smul, one_smul, smul_sub]; abel
    have hsq : ‖Y - X‖ ^ 2 ≤ ‖Y - W‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin W hW_mem) 2
    rw [hYW, frobenius_norm_sq_sub_smul, hYX_herm.eq] at hsq
    have h2C_le : 2 * C ≤ θ * D := by
      have hmul : θ * (2 * C) ≤ θ * (θ * D) := by nlinarith
      exact le_of_mul_le_mul_left hmul hθ_pos
    have hθD_lt : θ * D < C := by
      have h1 : θ * D ≤ (C / (D + 1)) * D := mul_le_mul_of_nonneg_right hθ_leC hD_nn
      have h2 : (C / (D + 1)) * D < C := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_lt h2
    linarith
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hYZ : Y - Z = (Y - X) - (1 : ℝ) • (Z - X) := by rw [one_smul]; abel
    rw [hYZ, frobenius_norm_sq_sub_smul, hYX_herm.eq, mul_one, one_pow, one_mul]
    linarith [hvar Z hZ, sq_nonneg ‖Z - X‖]

/-- Projected-gradient update `\mathcal{P}_{\Omega_2}(Y - \eta \nabla \gamma_o(Y))` onto the
unit-trace positive semidefinite cone `omega2 r` (`document.tex`, lines 757–762). -/
def dpcOuterStep {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (η : ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  let Z := Y - η • dpcOuterGrad u Y
  projOmega2 hr (((2 : ℝ)⁻¹ : ℂ) • (Z + Zᴴ)) (by simp [Matrix.IsHermitian, add_comm])

/-- Definitional expansion of `dpcOuterStep`. -/
theorem dpcOuterStep_def {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (η : ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcOuterStep hr u η Y =
      let Z := Y - η • dpcOuterGrad u Y
      projOmega2 hr (((2 : ℝ)⁻¹ : ℂ) • (Z + Zᴴ)) (by simp [Matrix.IsHermitian, add_comm]) := by
  rw [dpcOuterStep]

/-- For any Hermitian `Y`, `dpcOuterStep hr u η Y` coincides with
`projOmega2 hr (Y - η • dpcOuterGrad u Y) _`. -/
theorem dpcOuterStep_eq_projOmega2 {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (η : ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.IsHermitian) :
    dpcOuterStep hr u η Y =
      projOmega2 hr (Y - η • dpcOuterGrad u Y)
        (hY.sub ((isHermitian_dpcOuterGrad u Y).smul (by simp [IsSelfAdjoint]))) := by
  rw [dpcOuterStep_def]
  dsimp only
  have hZ : (Y - η • dpcOuterGrad u Y).IsHermitian :=
    hY.sub ((isHermitian_dpcOuterGrad u Y).smul (by simp [IsSelfAdjoint]))
  have heq : (((2 : ℝ)⁻¹ : ℂ) • ((Y - η • dpcOuterGrad u Y) + (Y - η • dpcOuterGrad u Y)ᴴ)) =
      Y - η • dpcOuterGrad u Y := symmPart_eq_self hZ
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin r) (Fin r) ℂ} (_ : M₁ = M₂)
      (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      projOmega2 hr M₁ h₁ = projOmega2 hr M₂ h₂ := by
    rintro M _ rfl _ _; rfl
  exact hcongr heq _ _

/-- `dpcOuterStep hr u η Y` always lies in `omega2 r`. -/
theorem dpcOuterStep_mem_omega2 {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (η : ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcOuterStep hr u η Y ∈ omega2 r := by
  rw [dpcOuterStep_def]; exact projOmega2_mem hr _ _

/-- Projected-gradient descent direction
`\Delta_y(Y) = \mathcal{P}_{\Omega_2}(Y - \nabla \gamma_o(Y)) - Y` (`document.tex`, line 759). -/
def dpcOuterDescentDir {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  dpcOuterStep hr u 1 Y - Y

/-- Definitional expansion of `dpcOuterDescentDir`. -/
theorem dpcOuterDescentDir_def {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcOuterDescentDir hr u Y = dpcOuterStep hr u 1 Y - Y := by
  rw [dpcOuterDescentDir]

/-- Sufficient-descent inner-product inequality for the projected-gradient direction: for any
`Y ∈ omega2 r`, `Re(tr(∇γ_o(Y) Δ_y(Y))) ≤ - ‖Δ_y(Y)‖_F^2`. -/
theorem dpcOuterGrad_dot_descentDir_le {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y ∈ omega2 r) :
    ((dpcOuterGrad u Y) * (dpcOuterDescentDir hr u Y)).trace.re ≤
      -‖dpcOuterDescentDir hr u Y‖ ^ 2 := by
  have hY_herm : Y.IsHermitian := (mem_omega2_iff.mp hY).1.isHermitian
  let X := dpcOuterStep hr u 1 Y
  have hX_eq : X = projOmega2 hr (Y - (1 : ℝ) • dpcOuterGrad u Y)
      (hY_herm.sub ((isHermitian_dpcOuterGrad u Y).smul (by simp [IsSelfAdjoint]))) :=
    dpcOuterStep_eq_projOmega2 hr u 1 hY_herm
  obtain ⟨hX_mem, hvar⟩ := (projOmega2_eq_iff_variational hr _ X).mp hX_eq
  have hle := hvar Y hY
  let Δ := dpcOuterDescentDir hr u Y
  have hΔ_herm : Δ.IsHermitian :=
    (mem_omega2_iff.mp hX_mem).1.isHermitian.sub hY_herm
  have hprod : ((Y - (1 : ℝ) • dpcOuterGrad u Y - X) * (Y - X)) =
      Δ * Δ + dpcOuterGrad u Y * Δ := by
    change ((Y - (1 : ℝ) • dpcOuterGrad u Y - X) * (Y - X)) =
      (X - Y) * (X - Y) + dpcOuterGrad u Y * (X - Y)
    rw [one_smul]; noncomm_ring
  rw [hprod, Matrix.trace_add, Complex.add_re, ← frobenius_norm_sq_eq_re_trace_mul_self hΔ_herm]
    at hle
  linarith

/-- Projected-gradient outer iteration sequence
`Y^{(\ell + 1)} = Y^{(\ell)} + \alpha^{(\ell)} \Delta_y(Y^{(\ell)})`
(`\label{subsub:fixed-point and gradient}`). -/
def dpcOuterIter {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (α : ℕ → ℝ)
    (Y₀ : Matrix (Fin r) (Fin r) ℂ) : ℕ → Matrix (Fin r) (Fin r) ℂ
  | 0 => Y₀
  | n + 1 =>
      let Y := dpcOuterIter hr u α Y₀ n
      Y + α n • dpcOuterDescentDir hr u Y

/-- Base-step evaluation of `dpcOuterIter`. -/
@[simp, grind =]
theorem dpcOuterIter_zero {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (α : ℕ → ℝ)
    (Y₀ : Matrix (Fin r) (Fin r) ℂ) :
    dpcOuterIter hr u α Y₀ 0 = Y₀ := by
  rw [dpcOuterIter]

/-- Successor-step evaluation of `dpcOuterIter`. -/
@[simp, grind =]
theorem dpcOuterIter_succ {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (α : ℕ → ℝ)
    (Y₀ : Matrix (Fin r) (Fin r) ℂ) (n : ℕ) :
    dpcOuterIter hr u α Y₀ (n + 1) =
      dpcOuterIter hr u α Y₀ n + α n • dpcOuterDescentDir hr u (dpcOuterIter hr u α Y₀ n) := by
  rw [dpcOuterIter]

/-- Definitional characterization of `dpcOuterIter` at every iteration index. -/
theorem dpcOuterIter_def {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ) (α : ℕ → ℝ)
    (Y₀ : Matrix (Fin r) (Fin r) ℂ) (n : ℕ) :
    dpcOuterIter hr u α Y₀ n =
      Nat.rec Y₀ (fun k Y ↦ Y + α k • dpcOuterDescentDir hr u Y) n := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- Invariance of `omega2 r` along `dpcOuterIter` when `Y₀ ∈ omega2 r` and `α n ∈ [0, 1]`. -/
theorem dpcOuterIter_mem_omega2 {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    {Y₀ : Matrix (Fin r) (Fin r) ℂ} (hY₀ : Y₀ ∈ omega2 r) (n : ℕ) :
    dpcOuterIter hr u α Y₀ n ∈ omega2 r := by
  induction n with
  | zero => simpa using hY₀
  | succ k ih =>
      rw [dpcOuterIter_succ, dpcOuterDescentDir_def]
      have hcomb : dpcOuterIter hr u α Y₀ k +
          α k • (dpcOuterStep hr u 1 (dpcOuterIter hr u α Y₀ k) - dpcOuterIter hr u α Y₀ k) =
          (1 - α k) • dpcOuterIter hr u α Y₀ k +
            α k • dpcOuterStep hr u 1 (dpcOuterIter hr u α Y₀ k) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hcomb]
      exact convex_omega2 r ih (dpcOuterStep_mem_omega2 hr u 1 _)
        (sub_nonneg.mpr (hα k).2) (hα k).1 (sub_add_cancel 1 (α k))

/-- Preservation of strict feasibility (`PosDef`) along `dpcOuterIter` when `Y₀.PosDef` and
step sizes satisfy `α n ∈ [0, 1)` (`document.tex`, lines 767–773). -/
theorem dpcOuterIter_posDef {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ico (0 : ℝ) 1)
    {Y₀ : Matrix (Fin r) (Fin r) ℂ} (hY₀ : Y₀.PosDef) (n : ℕ) :
    (dpcOuterIter hr u α Y₀ n).PosDef := by
  induction n with
  | zero => simpa using hY₀
  | succ k ih =>
      rw [dpcOuterIter_succ, dpcOuterDescentDir_def]
      have hcomb : dpcOuterIter hr u α Y₀ k +
          α k • (dpcOuterStep hr u 1 (dpcOuterIter hr u α Y₀ k) - dpcOuterIter hr u α Y₀ k) =
          (1 - α k) • dpcOuterIter hr u α Y₀ k +
            α k • dpcOuterStep hr u 1 (dpcOuterIter hr u α Y₀ k) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hcomb]
      have hpsd :=
        (mem_omega2_iff.mp (dpcOuterStep_mem_omega2 hr u 1 (dpcOuterIter hr u α Y₀ k))).1
      exact (ih.smul (sub_pos.mpr (hα k).2)).add_posSemidef (hpsd.smul (hα k).1)

end ProjectedGradient

/-! ### 2. Primal Precoder Recovery and Global Optimality of Stationary Points -/

section PrimalRecovery

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Recovered column power scales `b_k = a_k d_k^*(Y)` solving the backward linear SINR system
(`document.tex`, lines 835–839). -/
def dpcBalancingRecoverScales {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (k : Fin K) : ℝ :=
  dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k

/-- Definitional expansion of `dpcBalancingRecoverScales`. -/
theorem dpcBalancingRecoverScales_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcBalancingRecoverScales u Y =
      fun k ↦ dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k :=
  funext fun k ↦ by rw [dpcBalancingRecoverScales]

/-- Pointwise evaluation of `dpcBalancingRecoverScales`. -/
@[simp, grind =]
theorem dpcBalancingRecoverScales_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (k : Fin K) :
    dpcBalancingRecoverScales u Y k = dpcSensitivityWeight u Y k * dpcInnerOptVec u Y k := by
  rw [dpcBalancingRecoverScales]

/-- Strict positivity of `dpcBalancingRecoverScales u Y k` when `0 < K`, `Y.PosDef`, and
`∀ k, u k ≠ 0`. -/
theorem dpcBalancingRecoverScales_pos {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    0 < dpcBalancingRecoverScales u Y k := by
  rw [dpcBalancingRecoverScales_apply]
  exact mul_pos (dpcSensitivityWeight_pos hK u hY hu k) (dpcInnerOptVec_pos hK u hY hu k)

private lemma norm_dotProduct_dpcDualFilter_eq_re {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ = (star (u k) ⬝ᵥ dpcDualFilter u Y k).re := by
  have hd_pos := dpcInnerOptVec_pos hK u hY hu
  have hM := posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k
  have him : (star (u k) ⬝ᵥ dpcDualFilter u Y k).im = 0 := by
    rw [dpcDualFilter_apply]
    simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self (u k)
  have hpos : 0 < (star (u k) ⬝ᵥ dpcDualFilter u Y k).re := by
    rw [dpcDualFilter_apply]; exact hM.inv.re_dotProduct_pos (hu k)
  have hreal : star (u k) ⬝ᵥ dpcDualFilter u Y k =
      ((star (u k) ⬝ᵥ dpcDualFilter u Y k).re : ℂ) := Complex.ext rfl him
  conv_lhs => rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le]

/-- `dpcBalancingRecoverScales u Y` is the unique solution of the upper-triangular `K × K` linear
SINR system in `document.tex` line 838. -/
theorem dpcBalancingRecoverScales_sinr_eq {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    (∀ k : Fin K,
      (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 *
          dpcBalancingRecoverScales u Y k -
        (∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 *
            dpcBalancingRecoverScales u Y i) = 1) ∧
    ∀ b' : Fin K → ℝ,
      (∀ k : Fin K,
        (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 * b' k -
          (∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * b' i) = 1) →
      b' = dpcBalancingRecoverScales u Y := by
  obtain ⟨_, hd_pos, hγ_pos, heq_opt⟩ := dpcInnerOpt_eq hK u hY hu
  have hsys := dpcSensitivityMat_transpose_mulVec_weight hK u hY hu
  have hsol : ∀ k : Fin K,
      (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 *
          dpcBalancingRecoverScales u Y k -
        (∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 *
            dpcBalancingRecoverScales u Y i) = 1 := by
    intro k
    have hrow := congrFun hsys k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply] at hrow
    have hsplit_row : ∑ i : Fin K, dpcSensitivityMat u Y i k * dpcSensitivityWeight u Y i =
        (star (u k) ⬝ᵥ dpcDualFilter u Y k).re * dpcSensitivityWeight u Y k -
          ∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * dpcBalancingRecoverScales u Y i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hdiag : dpcSensitivityMat u Y k k * dpcSensitivityWeight u Y k =
          (star (u k) ⬝ᵥ dpcDualFilter u Y k).re * dpcSensitivityWeight u Y k := by
        rw [dpcSensitivityMat_apply]; simp
      have herase : ∑ i ∈ Finset.univ.erase k,
            dpcSensitivityMat u Y i k * dpcSensitivityWeight u Y i =
          -∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * dpcBalancingRecoverScales u Y i := by
        rw [← Finset.sum_neg_distrib]
        have hsub : Finset.univ.filter (k < ·) ⊆ Finset.univ.erase k := fun i hi ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne', Finset.mem_univ i⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hki : k < i := (Finset.mem_filter.mp hi).2
          rw [dpcSensitivityMat_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hki h),
            dpcBalancingRecoverScales_apply]
          ring
        · intro i hi hnot
          have hik_ne : i ≠ k := (Finset.mem_erase.mp hi).1
          have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp fun h ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) hik_ne
          rw [dpcSensitivityMat_isLowerTriangular u Y hik_lt, zero_mul]
      rw [hdiag, herase, sub_eq_add_neg]
    have hlead : (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 *
          dpcBalancingRecoverScales u Y k =
        (star (u k) ⬝ᵥ dpcDualFilter u Y k).re * dpcSensitivityWeight u Y k := by
      have hγk : dpcInnerOptVal u Y =
          dpcInnerOptVec u Y k * (star (u k) ⬝ᵥ dpcDualFilter u Y k).re := by
        rw [dpcDualFilter_apply]; exact heq_opt k
      rw [norm_dotProduct_dpcDualFilter_eq_re hK u hY hu k, dpcBalancingRecoverScales_apply]
      have hdk_ne : dpcInnerOptVec u Y k ≠ 0 := (hd_pos k).ne'
      have hqk_pos : 0 < (star (u k) ⬝ᵥ dpcDualFilter u Y k).re := by
        rw [dpcDualFilter_apply]
        exact (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k).inv.re_dotProduct_pos
          (hu k)
      rw [hγk]; field_simp [hdk_ne, hqk_pos.ne']
    linarith
  refine ⟨hsol, fun b' hb' ↦ ?_⟩
  have hind : ∀ n : ℕ, ∀ k : Fin K, K - (k : ℕ) ≤ n → b' k = dpcBalancingRecoverScales u Y k := by
    intro n; induction n with
    | zero => intro k hk; omega
    | succ n ih =>
        intro k hk
        have hsum_eq : ∑ i ∈ Finset.univ.filter (k < ·),
              ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * b' i =
            ∑ i ∈ Finset.univ.filter (k < ·),
              ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * dpcBalancingRecoverScales u Y i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hki : k < i := (Finset.mem_filter.mp hi).2
          rw [ih i (by omega)]
        have heq_k : (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 * b' k =
            (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 *
              dpcBalancingRecoverScales u Y k := by
          linarith [hb' k, hsol k, hsum_eq]
        have hcoeff_pos : 0 < (1 / dpcInnerOptVal u Y) *
            ‖star (u k) ⬝ᵥ dpcDualFilter u Y k‖ ^ 2 := by
          rw [norm_dotProduct_dpcDualFilter_eq_re hK u hY hu k, dpcDualFilter_apply]
          have hqk_pos :=
            (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k).inv.re_dotProduct_pos (hu k)
          exact mul_pos (one_div_pos.mpr hγ_pos) (sq_pos_of_pos hqk_pos)
        exact mul_left_cancel₀ hcoeff_pos.ne' heq_k
  ext k; exact hind K k (by omega)

/-- Recovered rank-reduced precoder `F_u(Y) ∈ ℂ^{r × K}` with columns
`f_k = \sqrt{b_k} \hat{f}_k^*(Y)` (`document.tex`, line 831). -/
def dpcBalancingRecoverFu {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin K) ℂ :=
  Matrix.of fun j k ↦
    (Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) * dpcDualFilter u Y k j

/-- Definitional expansion of `dpcBalancingRecoverFu`. -/
theorem dpcBalancingRecoverFu_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) :
    dpcBalancingRecoverFu u Y = Matrix.of fun j k ↦
      (Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) * dpcDualFilter u Y k j := by
  rw [dpcBalancingRecoverFu]

/-- Entrywise evaluation of `dpcBalancingRecoverFu`. -/
@[simp, grind =]
theorem dpcBalancingRecoverFu_apply {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) (k : Fin K) :
    dpcBalancingRecoverFu u Y j k =
      (Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) * dpcDualFilter u Y k j := by
  rw [dpcBalancingRecoverFu_def, Matrix.of_apply]

private lemma col_dpcBalancingRecoverFu {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (k : Fin K) :
    (dpcBalancingRecoverFu u Y).col k =
      (Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) • dpcDualFilter u Y k := by
  ext j; simp [Matrix.col_apply]

/-- KKT stationarity alignment `\eqref{eq-ff2}` satisfied by each column of
`dpcBalancingRecoverFu u Y`. -/
theorem dpcDualMatrixStep_mulVec_dpcBalancingRecoverFu_col {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k *ᵥ (dpcBalancingRecoverFu u Y).col k =
      (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) •
        (Matrix.vecMulVec (u k) (star (u k)) *ᵥ (dpcBalancingRecoverFu u Y).col k) := by
  obtain ⟨_, hd_pos, hγ_pos, heq_opt⟩ := dpcInnerOpt_eq hK u hY hu
  let M_k := dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k
  have hM : M_k.PosDef := posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k
  have hdet : IsUnit M_k.det := (Matrix.isUnit_iff_isUnit_det M_k).mp hM.isUnit
  have hMf : M_k *ᵥ dpcDualFilter u Y k = u k := by
    rw [dpcDualFilter_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_k hdet,
      Matrix.one_mulVec]
  have him : (star (u k) ⬝ᵥ dpcDualFilter u Y k).im = 0 := by
    rw [dpcDualFilter_apply]
    simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self (u k)
  have hreal : star (u k) ⬝ᵥ dpcDualFilter u Y k =
      ((star (u k) ⬝ᵥ dpcDualFilter u Y k).re : ℂ) := Complex.ext rfl him
  have hprod : (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) *
      (star (u k) ⬝ᵥ dpcDualFilter u Y k).re = 1 := by
    rw [dpcDualFilter_apply, div_mul_eq_mul_div, ← heq_opt k, div_self hγ_pos.ne']
  have hrhs_f : (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) •
      (Matrix.vecMulVec (u k) (star (u k)) *ᵥ dpcDualFilter u Y k) = u k := by
    rw [mulVec_vecMulVec_self, hreal,
      show (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) •
          ((star (u k) ⬝ᵥ dpcDualFilter u Y k).re : ℂ) • u k =
        ((dpcInnerOptVec u Y k / dpcInnerOptVal u Y) *
          (star (u k) ⬝ᵥ dpcDualFilter u Y k).re) • u k by
        ext j; simp [Complex.real_smul]; ring,
      hprod, one_smul]
  rw [col_dpcBalancingRecoverFu, Matrix.mulVec_smul, hMf, Matrix.mulVec_smul,
    smul_comm _ (Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ), hrhs_f]

/-- Gram expansion of `dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ`. -/
theorem dpcBalancingRecoverFu_mul_conjTranspose_eq {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) :
    dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ =
      ∑ k : Fin K,
        (dpcBalancingRecoverScales u Y k : ℂ) •
          Matrix.vecMulVec (dpcDualFilter u Y k) (star (dpcDualFilter u Y k)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dpcBalancingRecoverFu_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb_nn : 0 ≤ dpcBalancingRecoverScales u Y k :=
    (dpcBalancingRecoverScales_pos hK u hY hu k).le
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  calc ((Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) * dpcDualFilter u Y k i) *
        ((Real.sqrt (dpcBalancingRecoverScales u Y k) : ℂ) *
          (starRingEnd ℂ) (dpcDualFilter u Y k j))
      = (((Real.sqrt (dpcBalancingRecoverScales u Y k)) ^ 2 : ℝ) : ℂ) *
          (dpcDualFilter u Y k i * (starRingEnd ℂ) (dpcDualFilter u Y k j)) := by
          push_cast; ring
    _ = (dpcBalancingRecoverScales u Y k : ℂ) *
          (dpcDualFilter u Y k i * (starRingEnd ℂ) (dpcDualFilter u Y k j)) := by
          rw [Real.sq_sqrt hb_nn]

/-- Exact proportionality between the outer gradient `dpcOuterGrad u Y` and the Gram matrix
`dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ`. -/
theorem dpcOuterGrad_eq_neg_smul_recoverFu_mul_conjTranspose {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) :
    dpcOuterGrad u Y =
      -(((∑ k : Fin K, dpcSensitivityWeight u Y k)⁻¹ : ℝ) : ℂ) •
        (dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ) := by
  rw [dpcOuterGrad_def, dpcBalancingRecoverFu_mul_conjTranspose_eq hK u hY hu]
  simp_rw [dpcBalancingRecoverScales_apply]

private lemma norm_sq_dotProduct_recoverFu_col {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) (k i : Fin K) :
    ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2 =
      ‖star (u k) ⬝ᵥ dpcDualFilter u Y i‖ ^ 2 * dpcBalancingRecoverScales u Y i := by
  have hb_nn : 0 ≤ dpcBalancingRecoverScales u Y i :=
    (dpcBalancingRecoverScales_pos hK u hY hu i).le
  rw [col_dpcBalancingRecoverFu, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb_nn, mul_comm]

private lemma recoverFu_col_sinr_eq {r K : ℕ} (hK : 0 < K) (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hu : ∀ k, u k ≠ 0) (k : Fin K) :
    (1 / dpcInnerOptVal u Y) *
        ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col k‖ ^ 2 -
      ∑ i ∈ Finset.univ.filter (k < ·),
        ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2 = 1 := by
  have hk := (dpcBalancingRecoverScales_sinr_eq hK u hY hu).1 k
  rw [mul_assoc] at hk
  simpa only [← norm_sq_dotProduct_recoverFu_col hK u hY hu] using hk

/-- Exact complementary-slackness trace identity
`Re(tr(Y F_u(Y) F_u(Y)ᴴ)) = 1` (`document.tex`, Section 4.2.5 & Appendix C). -/
theorem re_trace_mul_dpcBalancingRecoverFu_eq_one {r K : ℕ} (hK : 0 < K)
    (u : Fin K → Fin r → ℂ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    (hu : ∀ k, u k ≠ 0) :
    (Y * (dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ)).trace.re = 1 := by
  let F_u := dpcBalancingRecoverFu u Y
  have hcol_quad (k : Fin K) :
      (star (F_u.col k) ⬝ᵥ (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k *ᵥ F_u.col k)).re =
        (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 := by
    rw [dpcDualMatrixStep_mulVec_dpcBalancingRecoverFu_col hK u hY hu k, dotProduct_smul,
      mulVec_vecMulVec_self, dotProduct_smul, Complex.real_smul, smul_eq_mul,
      show star (F_u.col k) ⬝ᵥ u k = star (star (u k) ⬝ᵥ F_u.col k) by
        simp [dotProduct, mul_comm],
      mul_comm (star (u k) ⬝ᵥ F_u.col k), Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlhs : ∑ k : Fin K,
        (star (F_u.col k) ⬝ᵥ (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k *ᵥ F_u.col k)).re =
      (Y * (F_u * F_uᴴ)).trace.re +
        ∑ i : Fin K, dpcInnerOptVec u Y i *
          ∑ k ∈ Finset.univ.filter (i < ·), ‖star (u i) ⬝ᵥ F_u.col k‖ ^ 2 := by
    have htr : (Y * (F_u * F_uᴴ)).trace.re =
        ∑ k : Fin K, (star (F_u.col k) ⬝ᵥ (Y *ᵥ F_u.col k)).re := by
      rw [show (Y * (F_u * F_uᴴ)).trace = (F_uᴴ * (Y * F_u)).trace by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm], Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
        dotProduct, Matrix.mulVec, Matrix.col_apply, Pi.star_apply]
    have hstep (k : Fin K) :
        (star (F_u.col k) ⬝ᵥ (dpcDualMatrixStep u Y (dpcInnerOptVec u Y) k *ᵥ F_u.col k)).re =
          (star (F_u.col k) ⬝ᵥ (Y *ᵥ F_u.col k)).re +
            ∑ i ∈ Finset.univ.filter (· < k),
              dpcInnerOptVec u Y i * ‖star (u i) ⬝ᵥ F_u.col k‖ ^ 2 := by
      rw [dpcDualMatrixStep_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
        Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, mulVec_vecMulVec_self, dotProduct_smul, dotProduct_smul,
        Complex.real_smul, smul_eq_mul,
        show star (F_u.col k) ⬝ᵥ u i = star (star (u i) ⬝ᵥ F_u.col k) by
          simp [dotProduct, mul_comm],
        mul_comm (star (u i) ⬝ᵥ F_u.col k), Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hswap : (∑ k : Fin K, ∑ i ∈ Finset.univ.filter (· < k),
          dpcInnerOptVec u Y i * ‖star (u i) ⬝ᵥ F_u.col k‖ ^ 2) =
        ∑ i : Fin K, dpcInnerOptVec u Y i *
          ∑ k ∈ Finset.univ.filter (i < ·), ‖star (u i) ⬝ᵥ F_u.col k‖ ^ 2 := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_comm
    simp_rw [hstep, Finset.sum_add_distrib, ← htr, hswap]
  have hrhs : ∑ k : Fin K, (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) *
        ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 =
      (∑ k : Fin K, dpcInnerOptVec u Y k) +
        ∑ k : Fin K, dpcInnerOptVec u Y k *
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2 := by
    have ht (k : Fin K) :
        (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 =
          dpcInnerOptVec u Y k + dpcInnerOptVec u Y k *
            ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2 := by
      have hk_eq : (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 -
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2 = 1 :=
        recoverFu_col_sinr_eq hK u hY hu k
      calc (dpcInnerOptVec u Y k / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2
          = dpcInnerOptVec u Y k *
              ((1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2) := by ring
        _ = dpcInnerOptVec u Y k *
              (1 + ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) := by
              congr 1; linarith
        _ = _ := by ring
    simp_rw [ht, Finset.sum_add_distrib]
  have hcomb := (Finset.sum_congr rfl fun k _ ↦ hcol_quad k).trans hrhs
  rw [hlhs, sum_dpcInnerOptVec_eq_one hK u hY hu] at hcomb
  linarith

/-- At any strictly feasible `Y ∈ omega2 r` (`Y.PosDef`) and step size `η > 0`, `Y` is a fixed
point of `dpcOuterStep hr u η` if and only if the recovered precoder satisfies the unit-norm
constraint `(1 - F_u(Y) F_u(Y)ᴴ).PosSemidef`. -/
theorem dpcOuterStep_eq_self_iff_posSemidef_recoverFu {r K : ℕ} (hK : 0 < K) (hr : 0 < r)
    (u : Fin K → Fin r → ℂ) {η : ℝ} (hη : 0 < η) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY_mem : Y ∈ omega2 r) (hY_pd : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    dpcOuterStep hr u η Y = Y ↔
      (1 - dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ).PosSemidef := by
  let F_u := dpcBalancingRecoverFu u Y
  let S := ∑ k : Fin K, dpcSensitivityWeight u Y k
  have hS_pos : 0 < S := sum_dpcSensitivityWeight_pos hK u hY_pd hu
  have hY_herm : Y.IsHermitian := hY_pd.isHermitian
  rw [dpcOuterStep_eq_projOmega2 hr u η hY_herm, eq_comm, projOmega2_eq_iff_variational hr _ Y]
  have hvar_iff : (∀ Z ∈ omega2 r,
        ((Y - η • dpcOuterGrad u Y - Y) * (Z - Y)).trace.re ≤ 0) ↔
      ∀ Z ∈ omega2 r, (Z * (F_u * F_uᴴ)).trace.re ≤ 1 := by
    have htrY : ((F_u * F_uᴴ) * Y).trace.re = 1 := by
      rw [Matrix.trace_mul_comm]; exact re_trace_mul_dpcBalancingRecoverFu_eq_one hK u hY_pd hu
    refine forall₂_congr fun Z _ ↦ ?_
    rw [sub_sub_cancel_left, dpcOuterGrad_eq_neg_smul_recoverFu_mul_conjTranspose hK u hY_pd hu]
    have hsc : (-(η • (-(((S⁻¹ : ℝ) : ℂ)) • (F_u * F_uᴴ))) * (Z - Y)).trace.re =
        (η * S⁻¹) * (((F_u * F_uᴴ) * Z).trace.re - ((F_u * F_uᴴ) * Y).trace.re) := by
      have hmat : -(η • (-(((S⁻¹ : ℝ) : ℂ)) • (F_u * F_uᴴ))) * (Z - Y) =
          ((η * S⁻¹ : ℝ) : ℂ) • ((F_u * F_uᴴ) * Z - (F_u * F_uᴴ) * Y) := by
        ext i j; simp [Matrix.mul_sub, Complex.real_smul]; ring
      rw [hmat, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.sub_re]
    rw [hsc, htrY, Matrix.trace_mul_comm (F_u * F_uᴴ) Z]
    have hpos : 0 < η * S⁻¹ := mul_pos hη (inv_pos.mpr hS_pos)
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)⟩
  rw [and_iff_right hY_mem, hvar_iff]
  refine ⟨fun hmax ↦ ?_, fun hpsd Z hZ ↦ ?_⟩
  · have hherm : (1 - F_u * F_uᴴ).IsHermitian :=
      Matrix.isHermitian_one.sub (Matrix.posSemidef_self_mul_conjTranspose F_u).isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self v).symm⟩
    by_cases hv : v = 0
    · subst hv; simp
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
      have hvv_pos : 0 < (star v ⬝ᵥ v).re := by
        rw [re_star_dotProduct_self]
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
      let c : ℝ := (Real.sqrt (star v ⬝ᵥ v).re)⁻¹
      have hc_sq : c ^ 2 = ((star v ⬝ᵥ v).re)⁻¹ := by rw [inv_pow, Real.sq_sqrt hvv_pos.le]
      let w : Fin r → ℂ := (c : ℂ) • v
      have hww : star w ⬝ᵥ w = 1 := by
        have him : (star v ⬝ᵥ v).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
        have hreal : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := Complex.ext rfl him
        rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, Complex.conj_ofReal,
          smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq, hreal, hc_sq,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hvv_pos.ne', Complex.ofReal_one]
      let Z_w : Matrix (Fin r) (Fin r) ℂ := Matrix.vecMulVec w (star w)
      have hZw_mem : Z_w ∈ omega2 r := mem_omega2_iff.mpr ⟨posSemidef_vecMulVec_self w,
        by simpa [Z_w, Matrix.trace_vecMulVec, dotProduct_comm] using hww⟩
      have htr_w : (Z_w * (F_u * F_uᴴ)).trace = star w ⬝ᵥ ((F_u * F_uᴴ) *ᵥ w) := by
        have hmul : Z_w * (F_u * F_uᴴ) = Matrix.vecMulVec w (star w ᵥ* (F_u * F_uᴴ)) := by
          ext i j; simp [Z_w, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
            mul_assoc, Finset.mul_sum]
        rw [hmul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]
      have hle1 := hmax Z_w hZw_mem
      rw [htr_w] at hle1
      have hquad_w : (star w ⬝ᵥ ((F_u * F_uᴴ) *ᵥ w)).re =
          ((star v ⬝ᵥ v).re)⁻¹ * (star v ⬝ᵥ ((F_u * F_uᴴ) *ᵥ v)).re := by
        rw [show star w ⬝ᵥ ((F_u * F_uᴴ) *ᵥ w) =
            ((c ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((F_u * F_uᴴ) *ᵥ v)) by
          simp only [w, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
            Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
          push_cast; ring, hc_sq, Complex.re_ofReal_mul]
      rw [hquad_w, inv_mul_le_iff₀ hvv_pos, mul_one] at hle1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      linarith
  · have hnn := posSemidef_mul_trace_re_nonneg (mem_omega2_iff.mp hZ).1 hpsd
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
      (mem_omega2_iff.mp hZ).2, Complex.one_re] at hnn
    linarith

/-- Primal feasibility and global dual lower bound at any interior fixed point
`dpcOuterStep hr u η Y = Y`: the recovered precoder `dpcBalancingRecoverFu u Y` is feasible for
`\eqref{eq-minimal-power2}` with `λ = 1`, and `dpcInnerOptVal u Y ≤ γ` for **every** dual-feasible
triple `(Z, d, γ)` over all of `omega2 r` (including singular boundary points `Z`). -/
theorem dpcPowerReducedFeasible_of_dpcOuterStep_eq_self {r K : ℕ} (hK : 0 < K) (hr : 0 < r)
    (u : Fin K → Fin r → ℂ) {η : ℝ} (hη : 0 < η) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY_mem : Y ∈ omega2 r) (hY_pd : Y.PosDef) (hu : ∀ k, u k ≠ 0)
    (hstep : dpcOuterStep hr u η Y = Y) :
    (1 - dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ).PosSemidef ∧
      dpcPowerReducedFeasible u (dpcBalancingRecoverFu u Y) (fun _ ↦ dpcInnerOptVal u Y) 1 ∧
      ∀ Z d γ, dpcBalancingDualFeasible u Z d γ → dpcInnerOptVal u Y ≤ γ := by
  have hpsd :=
    (dpcOuterStep_eq_self_iff_posSemidef_recoverFu hK hr u hη hY_mem hY_pd hu).mp hstep
  have hγ_pos : 0 < dpcInnerOptVal u Y := dpcInnerOptVal_pos hK u hY_pd hu
  have hfeas : dpcPowerReducedFeasible u (dpcBalancingRecoverFu u Y)
      (fun _ ↦ dpcInnerOptVal u Y) 1 := by
    rw [dpcPowerReducedFeasible_def]
    refine ⟨zero_le_one, by simpa only [one_smul] using hpsd, fun k ↦ ?_⟩
    have hk := recoverFu_col_sinr_eq hK u hY_pd hu k
    change (∑ i ∈ Finset.univ.filter (k < ·),
        ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2) + 1 ≤
      (1 / dpcInnerOptVal u Y) * ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col k‖ ^ 2
    linarith
  refine ⟨hpsd, hfeas, fun Z d γ hdual ↦ ?_⟩
  rw [dpcBalancingDualFeasible_def] at hdual
  obtain ⟨hZ_mem, hd_nn, hγ'_pos, hsum_ge1, hZ_psd⟩ := hdual
  by_contra hlt; push Not at hlt
  let s : ℝ := γ / dpcInnerOptVal u Y
  have hs_pos : 0 < s := div_pos hγ'_pos hγ_pos
  have hs_lt1 : s < 1 := (div_lt_one hγ_pos).mpr hlt
  let F_s : Matrix (Fin r) (Fin K) ℂ := Real.sqrt s • dpcBalancingRecoverFu u Y
  have hc_sq : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hfeas_s : dpcPowerReducedFeasible u F_s (fun _ ↦ γ) s := by
    rw [dpcPowerReducedFeasible_def]
    refine ⟨hs_pos.le, ?_, fun k ↦ ?_⟩
    · rw [show s • (1 : Matrix (Fin r) (Fin r) ℂ) - F_s * F_sᴴ =
          s • (1 - dpcBalancingRecoverFu u Y * (dpcBalancingRecoverFu u Y)ᴴ) by
        simp only [F_s, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          star_trivial, ← sq, hc_sq, smul_sub]]
      exact hpsd.smul hs_pos.le
    · have hsc_col (i : Fin K) :
          ‖star (u k) ⬝ᵥ (fun j ↦ F_s j i)‖ ^ 2 =
            s * ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2 := by
        have hcol_eq : (fun j ↦ F_s j i) =
            (Real.sqrt s : ℂ) • (dpcBalancingRecoverFu u Y).col i := by
          ext j; simp [F_s, Matrix.col_apply, Complex.real_smul]
        rw [hcol_eq, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc_sq]
      simp_rw [hsc_col, ← Finset.mul_sum]
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hk := recoverFu_col_sinr_eq hK u hY_pd hu k
      have h1 : s * (∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col i‖ ^ 2) + 1 ≤
          (1 / dpcInnerOptVal u Y) *
            ‖star (u k) ⬝ᵥ (dpcBalancingRecoverFu u Y).col k‖ ^ 2 := by
        nlinarith
      refine h1.trans_eq ?_
      dsimp only [s]; field_simp [hγ'_pos.ne', hγ_pos.ne']
  have hweak := (weakDuality_dpcPower u (fun _ ↦ hγ'_pos)).1 F_s s Z d hfeas_s
    ((dpcDualFeasible_def u (fun _ ↦ γ) Z d).mpr ⟨hZ_mem, hd_nn, hZ_psd⟩)
  linarith

/-- Invexity / global-optimality equivalence at any strictly feasible `Y ∈ omega2 r` (`Y.PosDef`)
and `η > 0`: `Y` minimizes `dpcInnerOptVal u` over `omega2 r ∩ {Z | Z.PosDef}` if and only if
`dpcOuterStep hr u η Y = Y`. -/
theorem isMinOn_dpcInnerOptVal_iff_dpcOuterStep_eq_self {r K : ℕ} (hK : 0 < K) (hr : 0 < r)
    (u : Fin K → Fin r → ℂ) {η : ℝ} (hη : 0 < η) {Y : Matrix (Fin r) (Fin r) ℂ}
    (hY_mem : Y ∈ omega2 r) (hY_pd : Y.PosDef) (hu : ∀ k, u k ≠ 0) :
    IsMinOn (dpcInnerOptVal u) (omega2 r ∩ {Z | Z.PosDef}) Y ↔
      dpcOuterStep hr u η Y = Y := by
  refine ⟨fun hmin ↦ ?_, fun hstep Z ⟨hZ_mem, hZ_pd⟩ ↦ ?_⟩
  · have hY_herm : Y.IsHermitian := hY_pd.isHermitian
    rw [dpcOuterStep_eq_projOmega2 hr u η hY_herm, eq_comm, projOmega2_eq_iff_variational hr _ Y]
    refine ⟨hY_mem, fun Z hZ ↦ ?_⟩
    let Y_sa : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) := ⟨Y, hY_herm.eq⟩
    let H_sa : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) :=
      ⟨Z - Y, ((mem_omega2_iff.mp hZ).1.isHermitian.sub hY_herm).eq⟩
    have hfd := hasFDerivAt_dpcInnerOptVal hK u (Y₀ := Y_sa) hY_pd hu
    have hd_nn : 0 ≤ dpcOuterGradCLM u Y H_sa := by
      by_contra hlt; push Not at hlt
      let L : ℝ := dpcOuterGradCLM u Y H_sa
      have hL_neg : L < 0 := hlt
      let c : ℝ := (-L) / (2 * (‖H_sa‖ + 1))
      have hc_pos : 0 < c := div_pos (neg_pos.mpr hL_neg) (by positivity)
      obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hfd.isLittleO hc_pos)
      let t : ℝ := min (1 / 2) (δ / (2 * (‖H_sa‖ + 1)))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_le_δ : t ≤ δ / (2 * (‖H_sa‖ + 1)) := min_le_right _ _
      let X_t : selfAdjoint (Matrix (Fin r) (Fin r) ℂ) := Y_sa + t • H_sa
      have hX_sub : X_t - Y_sa = t • H_sa := add_sub_cancel_left Y_sa (t • H_sa)
      have hdist : dist X_t Y_sa < δ := by
        rw [dist_eq_norm, hX_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have h1 : t * ‖H_sa‖ ≤ (δ / (2 * (‖H_sa‖ + 1))) * ‖H_sa‖ :=
          mul_le_mul_of_nonneg_right ht_le_δ (norm_nonneg _)
        have h2 : (δ / (2 * (‖H_sa‖ + 1))) * ‖H_sa‖ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg H_sa]
        exact h1.trans_lt h2
      have hbound := hball hdist
      have hlin_t : dpcOuterGradCLM u Y_sa.1 (X_t - Y_sa) = t * L := by
        rw [hX_sub, map_smul, smul_eq_mul]
      rw [hlin_t, hX_sub, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht_pos] at hbound
      have hcomb : Y + t • (Z - Y) = (1 - t) • Y + t • Z := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have ht_mem : X_t.1 ∈ omega2 r ∩ {W | W.PosDef} := by
        change Y + t • (Z - Y) ∈ omega2 r ∩ {W | W.PosDef}
        rw [hcomb]
        exact ⟨convex_omega2 r hY_mem hZ (sub_pos.mpr ht_lt1).le ht_pos.le (sub_add_cancel 1 t),
          (hY_pd.smul (sub_pos.mpr ht_lt1)).add_posSemidef
            ((mem_omega2_iff.mp hZ).1.smul ht_pos.le)⟩
      have hge : dpcInnerOptVal u Y_sa.1 ≤ dpcInnerOptVal u X_t.1 := hmin ht_mem
      have habs := le_abs_self (dpcInnerOptVal u X_t.1 - dpcInnerOptVal u Y_sa.1 - t * L)
      have hdiv : -L ≤ c * ‖H_sa‖ :=
        le_of_mul_le_mul_left (a := t) (by linarith) ht_pos
      have hlt_c : c * ‖H_sa‖ < -L := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg H_sa]
      linarith
    rw [dpcOuterGradCLM_apply] at hd_nn
    have hrew : ((Y - η • dpcOuterGrad u Y - Y) * (Z - Y)).trace.re =
        -η * ((dpcOuterGrad u Y) * H_sa.1).trace.re := by
      rw [sub_sub_cancel_left]
      have hm : -(η • dpcOuterGrad u Y) * (Z - Y) =
          ((-η : ℝ) : ℂ) • ((dpcOuterGrad u Y) * H_sa.1) := by
        ext i j; simp [H_sa, Complex.real_smul]
      rw [hm, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hrew]; nlinarith
  · obtain ⟨hZ_least, _⟩ := isLeast_dpcInnerOptVal hK u hZ_pd hu
    obtain ⟨hZ_pos, dZ, hdZ_nn, hsumZ, hpsdZ⟩ := hZ_least
    exact (dpcPowerReducedFeasible_of_dpcOuterStep_eq_self hK hr u hη hY_mem hY_pd hu hstep).2.2
      Z dZ (dpcInnerOptVal u Z)
      ((dpcBalancingDualFeasible_def u Z dZ (dpcInnerOptVal u Z)).mpr
        ⟨hZ_mem, hdZ_nn, hZ_pos, hsumZ, hpsdZ⟩)

/-- End-to-end primal recovery theorem (`\label{subsub: sinr balancing: primal}`): from any
strictly feasible dual stationary point `YStar ∈ omega2 D.r` (`YStar.PosDef`,
`dpcOuterStep hr D.userVec 1 YStar = YStar`), the closed-form precoders
`FStar = D.userMatrix * dpcBalancingRecoverFu D.userVec YStar`,
`W_c = recoverWc H R_o FStar`, and `W_r = recoverWr R_o W_c` satisfy the exact transmit covariance
constraint `covConstraint R_o W_c W_r`, achieve balanced SINR
`γStar = dpcInnerOptVal D.userVec YStar` for every user, and attain the global supremum of
`worstSINR (dpcSINR (H * W_c'))`. -/
theorem recover_optimal_dpc_of_dual_min {M K : ℕ} [Nonempty (Fin K)]
    (H : Matrix (Fin K) (Fin M) ℂ) {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    (hdiag : ∀ k, (effectiveChannelCov H R_o k k).re ≠ 0)
    (D : SpectralDecomposition (effectiveChannelCov H R_o)) (hr : 0 < D.r)
    {YStar : Matrix (Fin D.r) (Fin D.r) ℂ} (hY_mem : YStar ∈ omega2 D.r) (hY_pd : YStar.PosDef)
    (hstep : dpcOuterStep hr D.userVec 1 YStar = YStar) :
    let FStar := D.userMatrix * dpcBalancingRecoverFu D.userVec YStar
    let W_c := recoverWc H R_o FStar
    let W_r := recoverWr R_o W_c
    let γStar := dpcInnerOptVal D.userVec YStar
    covConstraint R_o W_c W_r ∧
      dpcReformPosFeasible (effectiveChannelCov H R_o) FStar (fun _ ↦ γStar) ∧
      worstSINR (dpcSINR (H * W_c)) = γStar ∧
      sSup {v : ℝ | ∃ W_c' W_r', covConstraint R_o W_c' W_r' ∧
        worstSINR (dpcSINR (H * W_c')) = v} = γStar := by
  intro FStar W_c W_r γStar
  have hK : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
  have hu : ∀ k, D.userVec k ≠ 0 := fun k hk ↦ hdiag k (by
    have hgram := congrArg (fun A : Matrix (Fin K) (Fin K) ℂ ↦ (A k k).re)
      D.userMatrix_mul_conjTranspose_self
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hgram
    have h0 : ∑ j : Fin D.r, (D.userMatrix k j * star (D.userMatrix k j)).re = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : D.userMatrix k j = 0 := by
          simpa [D.userVec_def] using congrFun hk j
        simp [hj]
    linarith)
  obtain ⟨hpsd_u, _, _⟩ :=
    dpcPowerReducedFeasible_of_dpcOuterStep_eq_self hK hr D.userVec one_pos hY_mem hY_pd hu hstep
  have hFF : tbfFFConstraint (effectiveChannelCov H R_o) FStar :=
    (D.tbfFFConstraint_iff_exists_reduced FStar).mpr
      ⟨dpcBalancingRecoverFu D.userVec YStar, hpsd_u, rfl⟩
  have hcov : covConstraint R_o W_c W_r := covConstraint_recoverWc_recoverWr H hR_o hFF
  have hHWc : H * W_c = FStar := mul_recoverWc_eq H hR_o hFF
  have hγ_pos : 0 < γStar := dpcInnerOptVal_pos hK D.userVec hY_pd hu
  have hentry (k i : Fin K) :
      FStar k i = star (D.userVec k) ⬝ᵥ (dpcBalancingRecoverFu D.userVec YStar).col i := by
    simp [FStar, dotProduct, Matrix.mul_apply, D.userVec_def, Matrix.col_apply]
  have hsinr_eq (k : Fin K) : dpcSINR FStar k = γStar := by
    have hk := recoverFu_col_sinr_eq hK D.userVec hY_pd hu k
    simp_rw [← hentry] at hk
    have h1 : (1 / γStar) * ‖FStar k k‖ ^ 2 =
        (∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2) + 1 := by
      dsimp only [γStar]; linarith
    have hden_pos : 0 < (∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2) + 1 := by positivity
    rw [dpcSINR_def, div_eq_iff hden_pos.ne']
    have hmul := congrArg (γStar * ·) h1
    rwa [← mul_assoc, mul_one_div_cancel hγ_pos.ne', one_mul] at hmul
  have hfeas_pos : dpcReformPosFeasible (effectiveChannelCov H R_o) FStar (fun _ ↦ γStar) := by
    rw [dpcReformPosFeasible_iff_le_dpcSINR]
    exact ⟨hFF, fun k ↦ ⟨hγ_pos, (hsinr_eq k).ge⟩⟩
  have hworst : worstSINR (dpcSINR (H * W_c)) = γStar := by
    rw [hHWc, show dpcSINR FStar = fun _ ↦ γStar from funext hsinr_eq, worstSINR_def]
    exact Finset.inf'_const Finset.univ_nonempty γStar
  refine ⟨hcov, hfeas_pos, hworst, ?_⟩
  obtain ⟨_, _, _, γ_opt, _, _, _, hP_great, hQ_least⟩ :=
    strongDuality_dpcBalancing hK (posSemidef_effectiveChannelCov H hR_o) hdiag D
  obtain ⟨⟨_, dY, hdY_nn, hsumY, hpsdY⟩, _⟩ := isLeast_dpcInnerOptVal hK D.userVec hY_pd hu
  have hdual_YStar : dpcBalancingDualFeasible D.userVec YStar dY γStar :=
    (dpcBalancingDualFeasible_def D.userVec YStar dY γStar).mpr
      ⟨hY_mem, hdY_nn, hγ_pos, hsumY, hpsdY⟩
  have hγ_eq_opt : γStar = γ_opt :=
    le_antisymm (hP_great.2 ⟨FStar, hfeas_pos⟩) (hQ_least.2 ⟨YStar, dY, hdual_YStar⟩)
  refine IsGreatest.csSup_eq ⟨⟨W_c, W_r, hcov, hworst⟩, ?_⟩
  rintro v ⟨W_c', W_r', hcov', rfl⟩
  have hfeas' := dpcReformFeasible_of_covConstraint H hcov'
  rw [dpcReformFeasible_iff_le_dpcSINR] at hfeas'
  rcases le_or_gt (worstSINR (dpcSINR (H * W_c'))) 0 with hw0 | hw_pos
  · exact hw0.trans hγ_pos.le
  · rw [hγ_eq_opt]
    refine hP_great.2 ⟨H * W_c', ?_⟩
    rw [dpcReformPosFeasible_iff_le_dpcSINR]
    refine ⟨hfeas'.1, fun k ↦ ⟨hw_pos, ?_⟩⟩
    rw [worstSINR_def]
    exact Finset.inf'_le (dpcSINR (H * W_c')) (Finset.mem_univ k)

private lemma ext_fin_two {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Concrete `M = K = 2` witness jointly satisfying all hypotheses of
`recover_optimal_dpc_of_dual_min` and achieving the exact optimal balanced SINR `γStar = 3`. -/
theorem dpcAlgorithm_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R_o : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 : ℂ), (3 : ℂ)]
    R_o.PosSemidef ∧ ∃ (D : SpectralDecomposition (effectiveChannelCov H R_o))
      (hr : 0 < D.r) (YStar : Matrix (Fin D.r) (Fin D.r) ℂ),
      (∀ k, (effectiveChannelCov H R_o k k).re ≠ 0) ∧
      YStar ∈ omega2 D.r ∧ YStar.PosDef ∧
      dpcInnerOptVec D.userVec YStar = (fun _ ↦ 1 / 2) ∧
      dpcInnerOptVal D.userVec YStar = 3 ∧
      dpcOuterStep hr D.userVec 1 YStar = YStar ∧
      let FStar := D.userMatrix * dpcBalancingRecoverFu D.userVec YStar
      let W_c := recoverWc H R_o FStar
      let W_r := recoverWr R_o W_c
      covConstraint R_o W_c W_r ∧
        worstSINR (dpcSINR (H * W_c)) = 3 ∧
        sSup {v : ℝ | ∃ W_c' W_r', covConstraint R_o W_c' W_r' ∧
          worstSINR (dpcSINR (H * W_c')) = v} = 3 := by
  intro H R_o
  have hR_o_pd : R_o.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hRh_eq : effectiveChannelCov H R_o = R_o := by
    rw [effectiveChannelCov_def]; simp [H]
  have hdiag : ∀ k : Fin 2, (effectiveChannelCov H R_o k k).re ≠ 0 := fun k ↦ by
    rw [hRh_eq]; fin_cases k <;> simp [R_o]
  let D : SpectralDecomposition (effectiveChannelCov H R_o) :=
    { r := 2
      U := 1
      lam := fun _ ↦ 3
      conjTranspose_U_mul_U := by simp
      lam_pos := fun _ ↦ by norm_num
      eq_mul := by
        rw [hRh_eq]; exact ext_fin_two (by simp [R_o]) (by simp [R_o]) (by simp [R_o])
          (by simp [R_o]) }
  have hr : 0 < D.r := Nat.zero_lt_two
  let YStar : Matrix (Fin D.r) (Fin D.r) ℂ :=
    Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
  have hY_pd : YStar.PosDef := Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by simp⟩
  have hY_mem : YStar ∈ omega2 D.r := mem_omega2_iff.mpr ⟨hY_pd.posSemidef, by
    rw [Matrix.trace_diagonal]
    exact (Fin.sum_univ_two _).trans (by norm_num)⟩
  have hu_eq : ∀ k j : Fin 2, D.userVec k j = if k = j then (Real.sqrt 3 : ℂ) else 0 := by
    intro k j; rw [D.userVec_def, D.userMatrix_def]
    fin_cases k <;> fin_cases j <;> simp [D]
  have hu_ne : ∀ k : Fin 2, D.userVec k ≠ 0 := fun k hk ↦ by
    have hkk := congrFun hk k
    rw [hu_eq k k, ite_eq_left rfl] at hkk
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp hkk)
  have hM0 : dpcDualMatrixStep D.userVec YStar (fun _ ↦ 1 / 2) 0 =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    rw [dpcDualMatrixStep_def]
    have hemp : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by ext i; fin_cases i <;> simp
    rw [hemp, Finset.sum_empty, add_zero]
  have hM1 : dpcDualMatrixStep D.userVec YStar (fun _ ↦ 1 / 2) 1 =
      Matrix.diagonal ![(2 : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    rw [dpcDualMatrixStep_def]
    have hfilt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]
    have hsq3 : (Real.sqrt 3 : ℂ) * star (Real.sqrt 3 : ℂ) = 3 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num)]; norm_num
    refine ext_fin_two ?_ (by simp [YStar, Matrix.vecMulVec_apply, hu_eq])
      (by simp [YStar, Matrix.vecMulVec_apply, hu_eq])
      (by simp [YStar, Matrix.vecMulVec_apply, hu_eq])
    simp only [YStar, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, hu_eq, ↓reduceIte,
      Complex.real_smul, hsq3]
    norm_num
  have hM0_inv : (Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)])⁻¹ =
      Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hM1_inv : (Matrix.diagonal ![(2 : ℂ), ((1 / 2 : ℝ) : ℂ)])⁻¹ =
      Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), (2 : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsq3_re : (star (Real.sqrt 3 : ℂ) * ((2 : ℂ) * (Real.sqrt 3 : ℂ))).re = 6 := by
    rw [Complex.star_def, Complex.conj_ofReal,
      show (Real.sqrt 3 : ℂ) * ((2 : ℂ) * (Real.sqrt 3 : ℂ)) =
        (2 : ℂ) * ((Real.sqrt 3 * Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨hd_opt, hγ_opt⟩ := (dpcInnerOpt_unique (by decide) D.userVec hY_pd hu_ne
    (d := fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (γ := 3)
    (by rw [Fin.sum_univ_two]; norm_num) (fun _ ↦ by norm_num) fun k ↦ by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · rw [hM0, hM0_inv, dotProduct]
        change 3 = (1 / 2 : ℝ) * (∑ x : Fin 2, star (D.userVec 0 x) *
          ((Matrix.diagonal ![(2 : ℂ), (2 : ℂ)] *ᵥ D.userVec 0) x)).re
        rw [Fin.sum_univ_two]
        simp only [Matrix.mulVec_diagonal, hu_eq, ↓reduceIte, zero_ne_one, star_zero, zero_mul,
          add_zero, Matrix.cons_val_zero]
        rw [hsq3_re]; norm_num
      · rw [Subsingleton.elim j 0, Fin.succ_zero_eq_one, hM1, hM1_inv, dotProduct]
        change 3 = (1 / 2 : ℝ) * (∑ x : Fin 2, star (D.userVec 1 x) *
          ((Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), (2 : ℂ)] *ᵥ D.userVec 1) x)).re
        rw [Fin.sum_univ_two]
        simp only [Matrix.mulVec_diagonal, hu_eq, ↓reduceIte, one_ne_zero, star_zero, zero_mul,
          zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hsq3_re]; norm_num)
  have hf0 : dpcDualFilter D.userVec YStar 0 = ![2 * (Real.sqrt 3 : ℂ), 0] := by
    rw [dpcDualFilter_apply, ← hd_opt, hM0, hM0_inv]
    ext j; fin_cases j <;> simp [Matrix.mulVec_diagonal, hu_eq]
  have hf1 : dpcDualFilter D.userVec YStar 1 = ![0, 2 * (Real.sqrt 3 : ℂ)] := by
    rw [dpcDualFilter_apply, ← hd_opt, hM1, hM1_inv]
    ext j; fin_cases j <;> simp [Matrix.mulVec_diagonal, hu_eq]
  have hA_eq : dpcSensitivityMat D.userVec YStar = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdot00 : star (D.userVec 0) ⬝ᵥ ![2 * (Real.sqrt 3 : ℂ), 0] = 6 := by
      change ∑ x : Fin 2, star (D.userVec 0 x) * (![2 * (Real.sqrt 3 : ℂ), 0] x) = 6
      rw [Fin.sum_univ_two, hu_eq 0 0, hu_eq 0 1]
      simp only [↓reduceIte, zero_ne_one, star_zero, zero_mul, add_zero, Matrix.cons_val_zero]
      rw [Complex.star_def, Complex.conj_ofReal,
        show (Real.sqrt 3 : ℂ) * (2 * (Real.sqrt 3 : ℂ)) =
          2 * ((Real.sqrt 3 * Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring,
        Real.mul_self_sqrt (by norm_num)]; norm_num
    have hdot01 : star (D.userVec 0) ⬝ᵥ ![0, 2 * (Real.sqrt 3 : ℂ)] = 0 := by
      change ∑ x : Fin 2, star (D.userVec 0 x) * (![0, 2 * (Real.sqrt 3 : ℂ)] x) = 0
      rw [Fin.sum_univ_two, hu_eq 0 0, hu_eq 0 1]; simp
    have hdot11 : star (D.userVec 1) ⬝ᵥ ![0, 2 * (Real.sqrt 3 : ℂ)] = 6 := by
      change ∑ x : Fin 2, star (D.userVec 1 x) * (![0, 2 * (Real.sqrt 3 : ℂ)] x) = 6
      rw [Fin.sum_univ_two, hu_eq 1 0, hu_eq 1 1]
      simp only [one_ne_zero, ↓reduceIte, star_zero, zero_mul, zero_add, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [Complex.star_def, Complex.conj_ofReal,
        show (Real.sqrt 3 : ℂ) * (2 * (Real.sqrt 3 : ℂ)) =
          2 * ((Real.sqrt 3 * Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring,
        Real.mul_self_sqrt (by norm_num)]; norm_num
    refine ext_fin_two
      (by rw [dpcSensitivityMat_apply, ite_eq_left rfl, hf0, hdot00]; norm_num)
      (by rw [dpcSensitivityMat_apply]; simp)
      (by rw [dpcSensitivityMat_apply, ite_eq_left (show (0 : Fin 2) < 1 by decide), hf1, hdot01]
          simp)
      (by rw [dpcSensitivityMat_apply, ite_eq_left rfl, hf1, hdot11]; norm_num)
  have ha_eq : dpcSensitivityWeight D.userVec YStar = fun _ ↦ (1 / 6 : ℝ) := by
    have hsys := dpcSensitivityMat_transpose_mulVec_weight (by decide) D.userVec hY_pd hu_ne
    rw [hA_eq, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hsys
    ext k
    have hk := congrFun hsys k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hk
    linarith
  have hb_eq : dpcBalancingRecoverScales D.userVec YStar = fun _ ↦ (1 / 12 : ℝ) := by
    ext k; rw [dpcBalancingRecoverScales_apply, ha_eq, ← hd_opt]; norm_num
  have hFu_eq : dpcBalancingRecoverFu D.userVec YStar = 1 := by
    have hprod : (Real.sqrt (1 / 12 : ℝ) : ℂ) * (2 * (Real.sqrt 3 : ℂ)) = 1 := by
      have hr1 : Real.sqrt (1 / 12 : ℝ) * (2 * Real.sqrt 3) = 1 := by
        calc Real.sqrt (1 / 12 : ℝ) * (2 * Real.sqrt 3)
            = Real.sqrt (1 / 12 : ℝ) * Real.sqrt 12 := by
                rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
                  Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt ((1 / 12 : ℝ) * 12) := (Real.sqrt_mul (by norm_num) 12).symm
          _ = 1 := by norm_num
      exact_mod_cast hr1
    exact ext_fin_two
      (by rw [dpcBalancingRecoverFu_apply, hb_eq, hf0, Matrix.cons_val_zero, hprod]; rfl)
      (by rw [dpcBalancingRecoverFu_apply, hb_eq, hf1, Matrix.cons_val_zero, mul_zero]; rfl)
      (by rw [dpcBalancingRecoverFu_apply, hb_eq, hf0, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero]; rfl)
      (by rw [dpcBalancingRecoverFu_apply, hb_eq, hf1, Matrix.cons_val_one,
            Matrix.cons_val_zero, hprod]; rfl)
  have hstep : dpcOuterStep hr D.userVec 1 YStar = YStar := by
    refine (dpcOuterStep_eq_self_iff_posSemidef_recoverFu (by decide) hr D.userVec one_pos
      hY_mem hY_pd hu_ne).mpr ?_
    rw [hFu_eq, Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  have hrec := recover_optimal_dpc_of_dual_min H hR_o_pd.posSemidef hdiag D hr hY_mem hY_pd hstep
  dsimp only at hrec
  rw [← hγ_opt] at hrec
  exact ⟨hR_o_pd.posSemidef, D, hr, YStar, hdiag, hY_mem, hY_pd, hd_opt.symm, hγ_opt.symm, hstep,
    hrec.1, hrec.2.2.1, hrec.2.2.2⟩

end PrimalRecovery

end Papers.arxiv_2109_00779

end
