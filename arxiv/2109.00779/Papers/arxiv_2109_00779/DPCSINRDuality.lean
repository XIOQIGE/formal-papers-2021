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

public import Papers.arxiv_2109_00779.DPCSINRBalancing
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.Minimax.SionMinimax
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Dirty Paper Coding SINR Balancing: Lagrange Dual and Strong Duality

This module formalizes Section 4.2.1 and Appendix C (`\label{A-6}`) of Xiang Liu, Tianyao Huang,
and Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit
Covariance Constraint* (`arXiv:2109.00779v1`), under standard Lean axioms.

## Main declarations

* **Lagrange dual and strong duality (`\label{A-6}`, Section 4.2.1)**:
  `Papers.«arxiv-2109.00779».dpcDualMatrixStep`, `Papers.«arxiv-2109.00779».dpcPowerLagrangian`,
  `Papers.«arxiv-2109.00779».dpcDualFeasible`, `Papers.«arxiv-2109.00779».dpcDualOpt`,
  `Papers.«arxiv-2109.00779».dpcBalancingDualFeasible`,
  `Papers.«arxiv-2109.00779».dpcPowerLagrangian_eq`,
  `Papers.«arxiv-2109.00779».dpcPowerLagrangian_bddBelow_iff`,
  `Papers.«arxiv-2109.00779».iInf_dpcPowerLagrangian_eq`,
  `Papers.«arxiv-2109.00779».weakDuality_dpcPower`,
  `Papers.«arxiv-2109.00779».strongDuality_dpcPower`,
  `Papers.«arxiv-2109.00779».strongDuality_dpcBalancing`.

## Source correspondence

Corresponds to `document.tex` (`arXiv:2109.00779v1`), Section 4.2.1
and Appendix C (`\label{A-6}`, `\eqref{eq-sinr-balancing-dual}`,
`\eqref{eq-minimal-power2-dual}`).

## Formalization notes

None in Section 4.2.1 or Appendix C.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### Private Matrix and Quadratic-Form Utilities -/

section Helpers

private lemma col_zero {r K : ℕ} (k : Fin K) : (0 : Matrix (Fin r) (Fin K) ℂ).col k = 0 := rfl

private lemma userVec_norm_sq_eq_re {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (k : Fin K) :
    ∑ j : Fin D.r, ‖D.userVec k j‖ ^ 2 = (R_h k k).re := by
  have hgram := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ (M k k).re)
    D.userMatrix_mul_conjTranspose_self
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hgram
  rw [← hgram]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.userVec_def, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]


private lemma re_star_dotProduct_self {r : ℕ} (x : Fin r → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin r, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_star_mul_self (x i)


private lemma mulVec_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ f = (star u ⬝ᵥ f) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isHermitian_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).IsHermitian := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec]

private lemma re_dotProduct_vecMulVec_self {r : ℕ} (u f : Fin r → ℂ) :
    (star f ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ f)).re = ‖star u ⬝ᵥ f‖ ^ 2 := by
  have h1 : star f ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ f) =
      star (star u ⬝ᵥ f) * (star u ⬝ᵥ f) := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm]; congr 1
    simp [dotProduct, mul_comm]
  rw [h1, re_star_mul_self]

private lemma re_dotProduct_smul_vecMulVec {r : ℕ} (c : ℝ) (u f : Fin r → ℂ) :
    (star f ⬝ᵥ ((c • Matrix.vecMulVec u (star u)) *ᵥ f)).re = c * ‖star u ⬝ᵥ f‖ ^ 2 := by
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_dotProduct_vecMulVec_self]

private lemma posSemidef_vecMulVec_self {r : ℕ} (v : Fin r → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self v) fun x ↦ ?_
  have h1 : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) = ((‖star v ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mulVec_vecMulVec_self, dotProduct_smul, smul_eq_mul, mul_comm,
      show star x ⬝ᵥ v = star (star v ⬝ᵥ x) by simp [dotProduct, mul_comm],
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h1, Complex.nonneg_iff]; exact ⟨sq_nonneg _, rfl⟩

private lemma fromBlocks_posSemidef_iff {r K : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    (Matrix.fromBlocks A F_u F_uᴴ (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef ↔
      (A - F_u * F_uᴴ).PosSemidef := by
  have h1p : (1 : Matrix (Fin K) (Fin K) ℂ).hermitianPseudoInverse = 1 := by
    rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  simp [(Matrix.PosDef.one (R := ℂ)).posSemidef, h1p]

private lemma posSemidef_mul_trace_re_nonneg' {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [show (A * B).trace = (S * B * Sᴴ).trace by
    rw [hS_herm, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B), Matrix.mul_assoc]]
  have hpsd : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1

private lemma re_trace_mul_mul_conjTranspose_eq_sum_col {r K : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) (F_u : Matrix (Fin r) (Fin K) ℂ) :
    (M * (F_u * F_uᴴ)).trace.re = ∑ k : Fin K, (star (F_u.col k) ⬝ᵥ (M *ᵥ F_u.col k)).re := by
  rw [show (M * (F_u * F_uᴴ)).trace = (F_uᴴ * (M * F_u)).trace by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm], Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    dotProduct, Matrix.mulVec, Matrix.col_apply, Pi.star_apply]

private lemma posDef_sub_rankOne_iff {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    {u : Fin r → ℂ} (hu : u ≠ 0) (c : ℝ) :
    (M - c • Matrix.vecMulVec u (star u)).PosSemidef ↔ c * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re ≤ 1 := by
  have hquad_pos : 0 < (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re := hM.inv.re_dotProduct_pos hu
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨fun _ ↦ (mul_nonpos_of_nonpos_of_nonneg hc0 hquad_pos.le).trans zero_le_one, fun _ ↦ ?_⟩
    rw [show M - c • Matrix.vecMulVec u (star u) = M + (-c) • Matrix.vecMulVec u (star u) by
      rw [neg_smul, sub_eq_add_neg]]
    exact hM.posSemidef.add ((posSemidef_vecMulVec_self u).smul (neg_nonneg.mpr hc0))
  · let X : Matrix (Fin r) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) u
    have hqol : Matrix.quadOverLin X M = Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
      ext _ _; simp only [Matrix.quadOverLin_def, X, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.replicateCol_apply, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ ((c⁻¹ : ℝ) : ℂ)
    have hD_pd : D.PosDef :=
      Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨inv_pos.mpr hc0, rfl⟩
    have hDp : D.hermitianPseudoInverse = Matrix.diagonal fun _ ↦ (c : ℂ) := by
      rw [Matrix.hermitianPseudoInverse_of_posDef hD_pd]; ext _ _; simp [D, Complex.ofReal_inv]
    have hDDp : D * D.hermitianPseudoInverse = 1 := by
      rw [hDp, Matrix.diagonal_mul_diagonal]; ext _ _; simp [hc0.ne']
    have h1 : (Matrix.fromBlocks M X Xᴴ D).PosSemidef ↔
        (M - c • Matrix.vecMulVec u (star u)).PosSemidef := by
      rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
      have hmul : X * D.hermitianPseudoInverse * Xᴴ = c • Matrix.vecMulVec u (star u) := by
        rw [hDp]; ext i j
        simp [X, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.real_smul]; ring
      simp [hD_pd.posSemidef, hmul, hDDp]
    have him : (star u ⬝ᵥ (M⁻¹ *ᵥ u)).im = 0 := by
      simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self u
    have hreal : star u ⬝ᵥ (M⁻¹ *ᵥ u) = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℂ) := Complex.ext rfl him
    have hherm : (D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))).IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j; fin_cases i; fin_cases j; simp [D, Complex.ext_iff, him]
    have heig : (D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))).PosSemidef ↔
        0 ≤ (c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) := by
      refine ⟨fun hpsd ↦ by simpa [D] using (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1,
        fun hnn ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_⟩
      rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self x).symm⟩
      have hdiff : D 0 0 - (Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))) 0 0 =
          ((c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℝ) : ℂ) := by
        dsimp [D]; rw [Matrix.diagonal_apply_eq, hreal]; simp
      have hmv : ((D - Matrix.of (fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u))) *ᵥ x) 0 =
          ((c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℝ) : ℂ) * x 0 := by
        change ∑ j : Fin 1,
          (D 0 j - (Matrix.of fun _ _ : Fin 1 ↦ star u ⬝ᵥ (M⁻¹ *ᵥ u)) 0 j) * x j = _
        rw [Fin.sum_univ_one, hdiff]
      have hdot : (star x ⬝ᵥ ((D - Matrix.of (fun _ _ : Fin 1 ↦
            star u ⬝ᵥ (M⁻¹ *ᵥ u))) *ᵥ x)).re =
          (c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * ‖x 0‖ ^ 2 := by
        rw [dotProduct, Fin.sum_univ_one, hmv, Pi.star_apply, Complex.star_def,
          show starRingEnd ℂ (x 0) * (↑(c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * x 0) =
            ↑(c⁻¹ - (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) * (starRingEnd ℂ (x 0) * x 0) by ring,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hdot]; exact mul_nonneg hnn (sq_nonneg _)
    rw [← h1, hM.posSemidef_fromBlocks_iff_quadOverLin_le X D, Matrix.le_iff, hqol, heig,
      sub_nonneg, ← one_div c, le_div_iff₀ hc0, mul_comm]

private lemma dpcStep_mulVec_inv_sub {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.PosDef)
    (u : Fin r → ℂ) (c : ℝ) (hc : c * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re = 1) :
    (M - c • Matrix.vecMulVec u (star u)) *ᵥ (M⁻¹ *ᵥ u) = 0 := by
  let _ : Invertible M := hM.isUnit.invertible
  have h1 : M *ᵥ (M⁻¹ *ᵥ u) = u := by simp [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
  have him : (star u ⬝ᵥ (M⁻¹ *ᵥ u)).im = 0 := by
    simpa using hM.inv.isHermitian.im_star_dotProduct_mulVec_self u
  have hreal : star u ⬝ᵥ (M⁻¹ *ᵥ u) = ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℂ) := Complex.ext rfl him
  rw [Matrix.sub_mulVec, h1, Matrix.smul_mulVec, mulVec_vecMulVec_self, hreal,
    show c • ((star u ⬝ᵥ (M⁻¹ *ᵥ u)).re : ℂ) • u = (c * (star u ⬝ᵥ (M⁻¹ *ᵥ u)).re) • u by
      ext i; simp [Complex.real_smul]; ring, hc, one_smul, sub_self]

private lemma isClosed_posSemidef_complex' (r : ℕ) :
    IsClosed {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} := by
  have heq : {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} =
      {Y : Matrix (Fin r) (Fin r) ℂ | Yᴴ = Y} ∩ ⋂ v : Fin r → ℂ, {Y : Matrix (Fin r) (Fin r) ℂ |
          0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (Y *ᵥ v)).im} := by
    ext Y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_eq continuous_star continuous_id) (isClosed_iInter fun v ↦ ?_)
  have hcont : Continuous fun Y : Matrix (Fin r) (Fin r) ℂ ↦ star v ⬝ᵥ (Y *ᵥ v) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const))
  exact IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
    (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))


end Helpers

/-! ### 2. Lagrange Dual and Strong Duality (Appendix C) -/

section LagrangeDualAndStrongDuality

/-- Cumulative dual interference-plus-noise matrix `Y + ∑_{i < k} d_i u_i u_iᴴ`. -/
def dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) (k : Fin K) : Matrix (Fin r) (Fin r) ℂ :=
  Y + ∑ i ∈ Finset.univ.filter (· < k), d i • Matrix.vecMulVec (u i) (star (u i))

/-- Definitional expansion of `dpcDualMatrixStep`. -/
theorem dpcDualMatrixStep_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (k : Fin K) :
    dpcDualMatrixStep u Y d k =
      Y + ∑ i ∈ Finset.univ.filter (· < k), d i • Matrix.vecMulVec (u i) (star (u i)) := by
  rw [dpcDualMatrixStep]

private lemma posDef_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) {d : Fin K → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) : (dpcDualMatrixStep u Y d k).PosDef := by
  rw [dpcDualMatrixStep_def]
  exact hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ (posSemidef_vecMulVec_self (u i)).smul (hd i))

private lemma isHermitian_dpcDualMatrixStep {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.IsHermitian) (d : Fin K → ℝ) (k : Fin K) :
    (dpcDualMatrixStep u Y d k).IsHermitian := by
  rw [dpcDualMatrixStep_def]
  exact hY.add (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb ↦ ha.add hb)
    Matrix.isHermitian_zero fun i _ ↦
      (isHermitian_vecMulVec_self (u i)).smul (by simp [IsSelfAdjoint]))

/-- Lagrangian `\mathcal{L}_2(F_u, λ, Y, d)` of `\eqref{eq-minimal-power2}` (Appendix C). -/
def dpcPowerLagrangian {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (lam : ℝ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) : ℝ :=
  lam + (Y * (F_u * F_uᴴ - (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))).trace.re +
    ∑ k : Fin K, d k * ((∑ i ∈ Finset.univ.filter (k < ·),
      ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1 - (1 / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2)

/-- Definitional expansion of `dpcPowerLagrangian`. -/
theorem dpcPowerLagrangian_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (lam : ℝ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) :
    dpcPowerLagrangian u γ F_u lam Y d =
      lam + (Y * (F_u * F_uᴴ - (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))).trace.re +
        ∑ k : Fin K, d k * ((∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1 - (1 / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2) := by
  rw [dpcPowerLagrangian]

private lemma sum_swap_lt_dotProduct {r K : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    (∑ k : Fin K, d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) =
      ∑ i : Fin K, ∑ k ∈ Finset.univ.filter (· < i), d k * ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2 := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_comm

/-- Exact column-separated quadratic identity for `dpcPowerLagrangian`. -/
theorem dpcPowerLagrangian_eq {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (lam : ℝ) (Y : Matrix (Fin r) (Fin r) ℂ)
    (d : Fin K → ℝ) :
    dpcPowerLagrangian u γ F_u lam Y d = (1 - Y.trace.re) * lam +
      ∑ k : Fin K, (star (F_u.col k) ⬝ᵥ ((dpcDualMatrixStep u Y d k -
        (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))) *ᵥ F_u.col k)).re +
      ∑ k : Fin K, d k := by
  have hlam_tr : (Y * (F_u * F_uᴴ - (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))).trace.re =
      (Y * (F_u * F_uᴴ)).trace.re - lam * Y.trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hcol_quad (k : Fin K) :
      (star (F_u.col k) ⬝ᵥ ((dpcDualMatrixStep u Y d k -
          (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))) *ᵥ F_u.col k)).re =
        (star (F_u.col k) ⬝ᵥ (Y *ᵥ F_u.col k)).re +
          (∑ i ∈ Finset.univ.filter (· < k), d i * ‖star (u i) ⬝ᵥ F_u.col k‖ ^ 2) -
          (d k / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 := by
    rw [dpcDualMatrixStep_def, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Complex.sub_re, Complex.add_re, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
      re_dotProduct_smul_vecMulVec]
    congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ re_dotProduct_smul_vecMulVec _ _ _
  rw [dpcPowerLagrangian_def, hlam_tr, re_trace_mul_mul_conjTranspose_eq_sum_col]
  simp_rw [hcol_quad, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← sum_swap_lt_dotProduct]
  have hsplit : ∑ k : Fin K, d k * ((∑ i ∈ Finset.univ.filter (k < ·),
        ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1 - (1 / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2) =
      (∑ k : Fin K, d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) +
        (∑ k : Fin K, d k) - ∑ k : Fin K, (d k / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2 := by
    simp_rw [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]; ring

/-- Dual feasibility predicate for `\eqref{eq-minimal-power2-dual}`. -/
def dpcDualFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : Prop :=
  Y ∈ omega2 r ∧ (∀ k, 0 ≤ d k) ∧
    ∀ k : Fin K,
      (dpcDualMatrixStep u Y d k - (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef

/-- Definitional expansion of `dpcDualFeasible`. -/
theorem dpcDualFeasible_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) :
    dpcDualFeasible u γ Y d ↔ Y ∈ omega2 r ∧ (∀ k, 0 ≤ d k) ∧
      ∀ k : Fin K, (dpcDualMatrixStep u Y d k -
        (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef := by
  rw [dpcDualFeasible]

/-- Optimal value of `\eqref{eq-minimal-power2-dual}`. -/
def dpcDualOpt {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s}

/-- Definitional expansion of `dpcDualOpt`. -/
theorem dpcDualOpt_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) :
    dpcDualOpt u γ = sSup {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s} := by
  rw [dpcDualOpt]

/-- Dual feasibility predicate for `\eqref{eq-sinr-balancing-dual}`. -/
def dpcBalancingDualFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (γ : ℝ) : Prop :=
  Y ∈ omega2 r ∧ (∀ k, 0 ≤ d k) ∧ 0 < γ ∧ 1 ≤ ∑ k, d k ∧
    ∀ k : Fin K,
      (dpcDualMatrixStep u Y d k - (d k / γ) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef

/-- Definitional expansion of `dpcBalancingDualFeasible`. -/
theorem dpcBalancingDualFeasible_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) (γ : ℝ) :
    dpcBalancingDualFeasible u Y d γ ↔ Y ∈ omega2 r ∧ (∀ k, 0 ≤ d k) ∧ 0 < γ ∧ 1 ≤ ∑ k, d k ∧
      ∀ k : Fin K, (dpcDualMatrixStep u Y d k -
        (d k / γ) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef := by
  rw [dpcBalancingDualFeasible]

/-- Under `dpcDualFeasible`, `dpcPowerLagrangian` attains its infimum `∑ k, d k` at `(0, 0)`. -/
theorem iInf_dpcPowerLagrangian_eq {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} {d : Fin K → ℝ} (hfeas : dpcDualFeasible u γ Y d) :
    IsLeast (Set.range fun p : Matrix (Fin r) (Fin K) ℂ × ℝ ↦
        dpcPowerLagrangian u γ p.1 p.2 Y d) (∑ k : Fin K, d k) := by
  refine ⟨⟨(0, 0), by dsimp only; simp [dpcPowerLagrangian_eq, col_zero]⟩, ?_⟩
  rintro _ ⟨⟨F_u, lam⟩, rfl⟩; dsimp only
  rw [dpcPowerLagrangian_eq, (mem_omega2_iff.mp hfeas.1).2, Complex.one_re, sub_self,
    zero_mul, zero_add]
  have hnn : 0 ≤ ∑ k : Fin K, (star (F_u.col k) ⬝ᵥ ((dpcDualMatrixStep u Y d k -
      (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))) *ᵥ F_u.col k)).re :=
    Finset.sum_nonneg fun k _ ↦ by simpa using (hfeas.2.2 k).re_dotProduct_nonneg (F_u.col k)
  linarith

/-- Boundedness below of `dpcPowerLagrangian` characterizes `dpcDualFeasible`. -/
theorem dpcPowerLagrangian_bddBelow_iff {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef) {d : Fin K → ℝ} (hd : ∀ k, 0 ≤ d k) :
    BddBelow (Set.range fun p : Matrix (Fin r) (Fin K) ℂ × ℝ ↦
        dpcPowerLagrangian u γ p.1 p.2 Y d) ↔ dpcDualFeasible u γ Y d := by
  refine ⟨?_, fun hdual ↦ ⟨∑ k, d k, (iInf_dpcPowerLagrangian_eq u γ hdual).2⟩⟩
  rintro ⟨B, hB⟩
  have htr : Y.trace.re = 1 := by
    have hline (lam : ℝ) : B ≤ (1 - Y.trace.re) * lam + ∑ k, d k := by
      simpa only [dpcPowerLagrangian_eq, col_zero, Matrix.mulVec_zero, dotProduct_zero,
        Complex.zero_re, Finset.sum_const_zero, add_zero] using hB ⟨(0, lam), rfl⟩
    by_contra hne; have hbad := hline ((B - (∑ k, d k) - 1) / (1 - Y.trace.re))
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne))] at hbad; linarith
  have hY_tr : Y.trace = 1 := Complex.ext htr (by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      by simpa using (RCLike.nonneg_iff.mp (hY.diag_nonneg (i := i))).2)
  refine ⟨mem_omega2_iff.mpr ⟨hY, hY_tr⟩, hd, fun k ↦ ?_⟩
  let M_k := dpcDualMatrixStep u Y d k - (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))
  have hM_herm : M_k.IsHermitian := (isHermitian_dpcDualMatrixStep u hY.isHermitian d k).sub
    ((isHermitian_vecMulVec_self (u k)).smul (by simp [IsSelfAdjoint]))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v ↦ ?_
  rw [Complex.nonneg_iff]; refine ⟨?_, (hM_herm.im_star_dotProduct_mulVec_self v).symm⟩
  by_contra hneg; push Not at hneg
  have hnum : 0 < (∑ i, d i) - B + 1 := by
    have h0 := hB ⟨(0, 0), rfl⟩; dsimp only at h0; rw [dpcPowerLagrangian_eq] at h0
    simp only [col_zero, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re,
      Finset.sum_const_zero, mul_zero, add_zero, zero_add] at h0
    linarith
  have hden : 0 < -(star v ⬝ᵥ (M_k *ᵥ v)).re := neg_pos.mpr hneg
  let t : ℝ := Real.sqrt (((∑ i, d i) - B + 1) / (-(star v ⬝ᵥ (M_k *ᵥ v)).re))
  let F_t : Matrix (Fin r) (Fin K) ℂ := Matrix.of fun j i ↦ if i = k then (t : ℂ) * v j else 0
  have hval := hB ⟨(F_t, 0), rfl⟩
  dsimp only at hval; rw [dpcPowerLagrangian_eq, mul_zero, zero_add] at hval
  have hsum_eq : (∑ i : Fin K, (star (F_t.col i) ⬝ᵥ ((dpcDualMatrixStep u Y d i -
        (d i / γ i) • Matrix.vecMulVec (u i) (star (u i))) *ᵥ F_t.col i)).re) =
      t ^ 2 * (star v ⬝ᵥ (M_k *ᵥ v)).re := by
    rw [Finset.sum_eq_single k]
    · have hk : F_t.col k = (t : ℂ) • v := by ext j; simp [F_t]
      rw [hk, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · intro i _ hik; have hi : F_t.col i = 0 := by ext j; simp [F_t, hik]
      simp [hi]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hne0 : (star v ⬝ᵥ (M_k *ᵥ v)).re ≠ 0 := by linarith
  rw [hsum_eq, Real.sq_sqrt (div_pos hnum hden).le,
    show (((∑ i, d i) - B + 1) / -(star v ⬝ᵥ (M_k *ᵥ v)).re) * (star v ⬝ᵥ (M_k *ᵥ v)).re =
      -((∑ i, d i) - B + 1) by field_simp [hne0]] at hval
  linarith

/-- Weak duality for `\eqref{eq-minimal-power2}` and `\eqref{eq-minimal-power2-dual}`. -/
theorem weakDuality_dpcPower {r K : ℕ} (u : Fin K → Fin r → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 < γ k) :
    (∀ F_u lam Y d, dpcPowerReducedFeasible u F_u γ lam → dpcDualFeasible u γ Y d →
        ∑ k, d k ≤ lam) ∧ dpcDualOpt u γ ≤ dpcPowerReducedOpt u γ := by
  have hpair : ∀ F_u lam Y d, dpcPowerReducedFeasible u F_u γ lam → dpcDualFeasible u γ Y d →
      ∑ k, d k ≤ lam := fun F_u lam Y d hfeas hdual ↦ by
    rw [dpcPowerReducedFeasible_def] at hfeas
    obtain ⟨_, hpsd_lam, hsinr⟩ := hfeas
    have hL_ge := (iInf_dpcPowerLagrangian_eq u γ hdual).2 ⟨(F_u, lam), rfl⟩
    have htr_le : (Y * (F_u * F_uᴴ - (lam : ℂ) • 1)).trace.re ≤ 0 := by
      have heq : -(Y * (F_u * F_uᴴ - (lam : ℂ) • 1)).trace.re =
          (Y * (lam • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u * F_uᴴ)).trace.re := by
        rw [← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]; rfl
      linarith [posSemidef_mul_trace_re_nonneg' (mem_omega2_iff.mp hdual.1).1 hpsd_lam]
    have hsum_le : ∑ k : Fin K, d k * ((∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1 - (1 / γ k) * ‖star (u k) ⬝ᵥ F_u.col k‖ ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hdual.2.1 k)
        (sub_nonpos.mpr (hsinr k))
    dsimp only at hL_ge; rw [dpcPowerLagrangian_def] at hL_ge; linarith
  refine ⟨hpair, ?_⟩
  rw [dpcDualOpt_def, dpcPowerReducedOpt_def]
  by_cases hne_d : {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s}.Nonempty
  · by_cases hne_p : {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible u F_u γ lam}.Nonempty
    · exact csSup_le hne_d fun _ ⟨Y, d, hd, hs⟩ ↦
        hs ▸ le_csInf hne_p fun _ ⟨F, hp⟩ ↦ hpair F _ Y d hp hd
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_p, Real.sInf_empty]
      by_cases hbdd : BddAbove {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s}
      · exfalso; obtain ⟨_, Y0, _, hdual0, _⟩ := hne_d
        have hY0_psd : Y0.PosSemidef := (mem_omega2_iff.mp hdual0.1).1
        have hu : ∀ k, u k ≠ 0 := by
          by_contra hnot; push Not at hnot; obtain ⟨k0, hk0⟩ := hnot; obtain ⟨B, hB⟩ := hbdd
          let d' : Fin K → ℝ := fun k ↦ if k = k0 then max B 0 + 1 else 0
          have hdual' : dpcDualFeasible u γ Y0 d' :=
            ⟨hdual0.1, fun k ↦ by dsimp [d']; split_ifs <;> positivity, fun k ↦ by
              rw [dpcDualMatrixStep_def,
                Finset.sum_eq_zero (fun i _ ↦ by dsimp [d']; split_ifs with h <;> simp [h, hk0]),
                add_zero, show (d' k / γ k) • Matrix.vecMulVec (u k) (star (u k)) = 0 by
                  dsimp [d']; split_ifs with h <;> simp [h, hk0], sub_zero]
              exact hY0_psd⟩
          have hle := hB ⟨Y0, d', hdual', rfl⟩
          have hsum' : ∑ k : Fin K, d' k = max B 0 + 1 := by simp [d']
          linarith [le_max_left B 0]
        exact hne_p (let ⟨F, lam, h⟩ := exists_dpcPowerReducedFeasible_of_ne_zero u hγ hu;
          ⟨lam, F, h⟩)
      · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne_d, Real.sSup_empty]
    by_cases hne_p : {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible u F_u γ lam}.Nonempty
    · exact le_csInf hne_p fun _ ⟨_, h⟩ ↦ (dpcPowerReducedFeasible_def u _ γ _).mp h |>.1
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_p, Real.sInf_empty]

private def socFeasibleSet {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) :
    Set (Matrix (Fin r) (Fin K) ℂ) :=
  {F_u | ∀ k : Fin K, (star (u k) ⬝ᵥ F_u.col k).im = 0 ∧
    Real.sqrt ((∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1) ≤
      (1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F_u.col k).re}

private lemma convex_socFeasibleSet {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) :
    Convex ℝ (socFeasibleSet u γ) := by
  intro F₁ h₁ F₂ h₂ a b ha hb hab k
  have hdot (i : Fin K) : star (u k) ⬝ᵥ (a • F₁ + b • F₂).col i =
      (a : ℂ) * (star (u k) ⬝ᵥ F₁.col i) + (b : ℂ) * (star (u k) ⬝ᵥ F₂.col i) := by
    have hci : (a • F₁ + b • F₂).col i = (a : ℂ) • F₁.col i + (b : ℂ) • F₂.col i := by
      ext j; simp [Matrix.col_apply, Complex.real_smul]
    rw [hci, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨by rw [hdot k, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_im, (h₁ k).1, (h₂ k).1]; ring, ?_⟩
  let vec : Matrix (Fin r) (Fin K) ℂ → EuclideanSpace ℂ (Option (Fin K)) := fun F ↦
    WithLp.toLp 2 fun x ↦ match x with
      | none => 1 | some i => if k < i then star (u k) ⬝ᵥ F.col i else 0
  have hvn (F : Matrix (Fin r) (Fin K) ℂ) : ‖vec F‖ =
      Real.sqrt ((∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2) + 1) := by
    rw [PiLp.norm_eq_of_L2]; congr 1; rw [Fintype.sum_option, add_comm]
    simp only [vec, norm_one, one_pow]; congr 1
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hvlin : vec (a • F₁ + b • F₂) = a • vec F₁ + b • vec F₂ := by
    ext x; rcases x with _ | i
    · simp [vec, Complex.real_smul, ← Complex.ofReal_add, hab]
    · simp only [vec, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul]
      split_ifs with hki; exacts [hdot i, by simp]
  calc Real.sqrt ((∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ (a • F₁ + b • F₂).col i‖ ^ 2) + 1)
      = ‖a • vec F₁ + b • vec F₂‖ := by rw [← hvn, hvlin]
    _ ≤ a * ‖vec F₁‖ + b * ‖vec F₂‖ := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ ≤ a * ((1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F₁.col k).re) +
          b * ((1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F₂.col k).re) := by
        rw [hvn, hvn]; exact add_le_add (mul_le_mul_of_nonneg_left (h₁ k).2 ha)
          (mul_le_mul_of_nonneg_left (h₂ k).2 hb)
    _ = (1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ (a • F₁ + b • F₂).col k).re := by
        rw [hdot k, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma posSemidef_maxEigenvalue_smul_one_sub {r : ℕ} [Nonempty (Fin r)]
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian) :
    (hA.maxEigenvalue • (1 : Matrix (Fin r) (Fin r) ℂ) - A).PosSemidef := by
  have hherm : (hA.maxEigenvalue • (1 : Matrix (Fin r) (Fin r) ℂ) - A).IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub hA
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self x).symm⟩
  have hbound := hA.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 x)
  have hinner : inner ℂ (WithLp.toLp 2 x) (A.toEuclideanLin (WithLp.toLp 2 x)) =
      star x ⬝ᵥ (A *ᵥ x) := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin r))‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [EuclideanSpace.norm_sq_eq, re_star_dotProduct_self]
  rw [hinner, hnsq, RCLike.re_to_complex] at hbound
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith

private lemma iSup_omega2_trace_mul_eq_maxEigenvalue {r K : ℕ} [Nonempty (Fin r)]
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    let hM := (Matrix.posSemidef_self_mul_conjTranspose F_u).isHermitian
    IsGreatest {v : ℝ | ∃ Y ∈ omega2 r, (Y * (F_u * F_uᴴ)).trace.re = v} hM.maxEigenvalue := by
  intro hM
  let Q : Matrix (Fin r) (Fin r) ℂ := hM.eigenvectorUnitary
  have hQ_unit' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  obtain ⟨i₀, hlam_max⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : Fin r → ℂ := fun j ↦ Q j i₀
  let Y₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.vecMulVec v (star v)
  have hv_norm : star v ⬝ᵥ v = 1 := by
    simpa [dotProduct, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun hQ_unit' i₀) i₀
  have hY₀_mem : Y₀ ∈ omega2 r := mem_omega2_iff.mpr ⟨posSemidef_vecMulVec_self v,
    by simpa [Y₀, Matrix.trace_vecMulVec, dotProduct_comm] using hv_norm⟩
  have hY₀_val : (Y₀ * (F_u * F_uᴴ)).trace.re = hM.maxEigenvalue := by
    have hQv : Qᴴ *ᵥ v = Pi.single i₀ 1 := by
      ext i; simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hQ_unit' i) i₀
    have hspec := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have hAv : (F_u * F_uᴴ) *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := by
      conv_lhs => rw [hspec]
      change (Q * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Qᴴ) *ᵥ v = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv,
        show (Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) : Matrix (Fin r) (Fin r) ℂ) *ᵥ
            Pi.single i₀ 1 = (hM.eigenvalues i₀ : ℂ) • Pi.single i₀ 1 by
          ext i; by_cases hi : i = i₀ <;> simp [hi, Matrix.mulVec_diagonal],
        Matrix.mulVec_smul]
      congr 1; ext j; simp [Matrix.mulVec_single, v]
    have htr : Y₀ * (F_u * F_uᴴ) = Matrix.vecMulVec v (star v ᵥ* (F_u * F_uᴴ)) := by
      ext i j; simp [Y₀, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
        mul_assoc, Finset.mul_sum]
    rw [show (Y₀ * (F_u * F_uᴴ)).trace = star v ⬝ᵥ ((F_u * F_uᴴ) *ᵥ v) by
        rw [htr, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec],
      hAv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re, hlam_max]
  refine ⟨⟨Y₀, hY₀_mem, hY₀_val⟩, fun _ ⟨Y, hY_mem, hYv⟩ ↦ ?_⟩
  have hY_tr : Y.trace.re = 1 := by rw [(mem_omega2_iff.mp hY_mem).2, Complex.one_re]
  have hnn := posSemidef_mul_trace_re_nonneg' (mem_omega2_iff.mp hY_mem).1
    (posSemidef_maxEigenvalue_smul_one_sub (F_u * F_uᴴ) hM)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hY_tr, mul_one, hYv] at hnn
  linarith

private lemma exists_forwardDpcDual_of_posDef {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) :
    ∃ d : Fin K → ℝ, (∀ k, 0 < d k) ∧
      (∀ k : Fin K, (dpcDualMatrixStep u Y d k -
        (d k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef) ∧
      (∀ k : Fin K, d k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re = γ k) := by
  have hind : ∀ n : ℕ, ∃ d : Fin K → ℝ, ∀ k : Fin K, (k : ℕ) < n → 0 < d k ∧
      d k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re = γ k := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ 0, fun _ hk ↦ by omega⟩
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      let M_n : Matrix (Fin r) (Fin r) ℂ :=
        Y + ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < n),
          d i • Matrix.vecMulVec (u i) (star (u i))
      have hM_pd : M_n.PosDef := hY.add_posSemidef (Finset.sum_induction _ Matrix.PosSemidef
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i hi ↦
          (posSemidef_vecMulVec_self (u i)).smul (hd i (Finset.mem_filter.mp hi).2).1.le)
      let d_new : Fin K → ℝ := fun k ↦ if (k : ℕ) < n then d k
        else if (k : ℕ) = n then γ k / (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re else 0
      refine ⟨d_new, fun k hk ↦ ?_⟩
      have hstep_eq : ∀ k' : Fin K, (k' : ℕ) ≤ n →
          dpcDualMatrixStep u Y d_new k' = dpcDualMatrixStep u Y d k' := fun k' hk' ↦ by
        rw [dpcDualMatrixStep_def, dpcDualMatrixStep_def]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : (i : ℕ) < n := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk'
        congr 1; dsimp [d_new]; exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
      by_cases hkn : (k : ℕ) < n
      · have hdk : d_new k = d k := by
          dsimp [d_new]; exact ite_eq_left_iff.mpr fun h ↦ absurd hkn h
        rw [hdk, hstep_eq k hkn.le]; exact hd k hkn
      · have hkeq : (k : ℕ) = n := by omega
        have hdk : d_new k = γ k / (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re := by
          dsimp [d_new]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hkeq h
        have hMk : dpcDualMatrixStep u Y d_new k = M_n := by
          rw [hstep_eq k hkeq.le, dpcDualMatrixStep_def]; congr 2; ext i; simp [hkeq, Fin.lt_def]
        have hden : 0 < (star (u k) ⬝ᵥ (M_n⁻¹ *ᵥ u k)).re := hM_pd.inv.re_dotProduct_pos (hu k)
        exact ⟨hdk ▸ div_pos (hγ k) hden, by rw [hMk, hdk, div_mul_cancel₀ _ hden.ne']⟩
  obtain ⟨d, hd⟩ := hind K
  refine ⟨d, fun k ↦ (hd k k.isLt).1, fun k ↦ ?_, fun k ↦ (hd k k.isLt).2⟩
  rw [posDef_sub_rankOne_iff (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd i i.isLt).1.le) k) (hu k),
    div_mul_eq_mul_div, (hd k k.isLt).2, div_self (hγ k).ne']

private lemma dpcBackwardRecovery_eq_sum {r K : ℕ} (u : Fin K → Fin r → ℂ) {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef)
    {d : Fin K → ℝ} (hd_pos : ∀ k, 0 < d k)
    (hd_eq : ∀ k, d k * (star (u k) ⬝ᵥ ((dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k)).re = γ k) :
    ∃ F : Matrix (Fin r) (Fin K) ℂ,
      F ∈ socFeasibleSet u γ ∧ (Y * (F * Fᴴ)).trace.re = ∑ k : Fin K, d k := by
  let tf : Fin K → Fin r → ℂ := fun k ↦ (dpcDualMatrixStep u Y d k)⁻¹ *ᵥ u k
  obtain ⟨b, hb_pos, hbeq⟩ := exists_dpcBackwardCols u γ tf (fun k ↦
    (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k).inv.re_dotProduct_pos (hu k)) hγ
  let F : Matrix (Fin r) (Fin K) ℂ := Matrix.of fun j k ↦ (Real.sqrt (b k) : ℂ) * tf k j
  have hF_col (k : Fin K) : F.col k = (Real.sqrt (b k) : ℂ) • tf k := by ext j; simp [F]
  have hF_mem : F ∈ socFeasibleSet u γ := fun k ↦ by
    have him_tf : (star (u k) ⬝ᵥ tf k).im = 0 := by
      simpa using (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k).inv.isHermitian
        |>.im_star_dotProduct_mulVec_self (u k)
    have hd_k : star (u k) ⬝ᵥ F.col k = (Real.sqrt (b k) : ℂ) * (star (u k) ⬝ᵥ tf k) := by
      rw [hF_col k, dotProduct_smul, smul_eq_mul]
    have him_k : (star (u k) ⬝ᵥ F.col k).im = 0 := by
      rw [hd_k, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him_tf]; ring
    have hre_nn : 0 ≤ (star (u k) ⬝ᵥ F.col k).re := by
      rw [hd_k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (Real.sqrt_nonneg _)
        ((posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k).inv.re_dotProduct_pos (hu k)).le
    have hnk : ‖star (u k) ⬝ᵥ F.col k‖ = (star (u k) ⬝ᵥ F.col k).re := by
      have hr' : star (u k) ⬝ᵥ F.col k = ((star (u k) ⬝ᵥ F.col k).re : ℂ) :=
        Complex.ext rfl him_k
      conv_lhs => rw [hr', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nn]
    refine ⟨him_k, ?_⟩
    rw [show (∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2) + 1 =
        ((1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F.col k).re) ^ 2 by
      simp_rw [hF_col]
      rw [hbeq k, ← hF_col, hnk, mul_pow, div_pow, one_pow, Real.sq_sqrt (hγ k).le],
      Real.sqrt_sq (by positivity)]
  have hqk (k : Fin K) : (star (F.col k) ⬝ᵥ (dpcDualMatrixStep u Y d k *ᵥ F.col k)).re =
      (d k / γ k) * ‖star (u k) ⬝ᵥ F.col k‖ ^ 2 := by
    have hsub0 := dpcStep_mulVec_inv_sub (posDef_dpcDualMatrixStep u hY (fun i ↦ (hd_pos i).le) k)
      (u k) (d k / γ k) (by rw [div_mul_eq_mul_div, hd_eq k, div_self (hγ k).ne'])
    have heq0 : dpcDualMatrixStep u Y d k *ᵥ F.col k =
        ((d k / γ k) • Matrix.vecMulVec (u k) (star (u k))) *ᵥ F.col k :=
      sub_eq_zero.mp (by rw [← Matrix.sub_mulVec, hF_col k, Matrix.mulVec_smul, hsub0, smul_zero])
    rw [heq0, re_dotProduct_smul_vecMulVec]
  have hlhs : ∑ k : Fin K, (star (F.col k) ⬝ᵥ (dpcDualMatrixStep u Y d k *ᵥ F.col k)).re =
      (Y * (F * Fᴴ)).trace.re +
        ∑ k : Fin K, d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2 := by
    have h1 (k : Fin K) : (star (F.col k) ⬝ᵥ (dpcDualMatrixStep u Y d k *ᵥ F.col k)).re =
        (star (F.col k) ⬝ᵥ (Y *ᵥ F.col k)).re +
          ∑ i ∈ Finset.univ.filter (· < k), d i * ‖star (u i) ⬝ᵥ F.col k‖ ^ 2 := by
      rw [dpcDualMatrixStep_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
        Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ re_dotProduct_smul_vecMulVec _ _ _
    simp_rw [h1, Finset.sum_add_distrib, ← sum_swap_lt_dotProduct,
      ← re_trace_mul_mul_conjTranspose_eq_sum_col Y F]
  have hrhs : ∑ k : Fin K, (d k / γ k) * ‖star (u k) ⬝ᵥ F.col k‖ ^ 2 =
      (∑ k, d k) + ∑ k, d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2 := by
    have ht (k : Fin K) : (d k / γ k) * ‖star (u k) ⬝ᵥ F.col k‖ ^ 2 =
        d k + d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2 := by
      have hb := hbeq k; simp_rw [← hF_col] at hb
      calc (d k / γ k) * ‖star (u k) ⬝ᵥ F.col k‖ ^ 2 =
          d k * ((1 / γ k) * ‖star (u k) ⬝ᵥ F.col k‖ ^ 2) := by ring
        _ = d k * ((∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2) + 1) := by
            rw [← hb]
        _ = d k + d k * ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F.col i‖ ^ 2 := by ring
    simp_rw [ht, Finset.sum_add_distrib]
  have hcomb := (Finset.sum_congr rfl fun k _ ↦ hqk k).trans hrhs; rw [hlhs] at hcomb
  exact ⟨F, hF_mem, by linarith⟩

private lemma dpcPower_minimax_saddle_exists {r K : ℕ} (hr : 0 < r)
    (u : Fin K → Fin r → ℂ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) :
    ∃ Y₀ ∈ omega2 r, ∀ F_u ∈ socFeasibleSet u γ,
      dpcPowerReducedOpt u γ ≤ (Y₀ * (F_u * F_uᴴ)).trace.re := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let L : Matrix (Fin r) (Fin K) ℂ → Matrix (Fin r) (Fin r) ℂ → ℝ :=
    fun F_u Y ↦ (Y * (F_u * F_uᴴ)).trace.re
  have hL_x (Y : Matrix (Fin r) (Fin r) ℂ) : Continuous (fun F_u ↦ L F_u Y) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_const.matrix_mul
        (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)).matrix_elem i i))
  have hL_y (F_u : Matrix (Fin r) (Fin K) ℂ) : Continuous (fun Y ↦ L F_u Y) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_id.matrix_mul continuous_const).matrix_elem i i))
  have hqconv : ∀ Y ∈ omega2 r, QuasiconvexOn ℝ (socFeasibleSet u γ) (fun F_u ↦ L F_u Y) :=
    fun Y hY ↦ by
      let S := CFC.sqrt Y
      have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
      have hSS : S * S = Y := CFC.sqrt_mul_sqrt_self Y (mem_omega2_iff.mp hY).1.nonneg
      let vec : Matrix (Fin r) (Fin K) ℂ → EuclideanSpace ℂ (Fin r × Fin K) :=
        fun F_u ↦ WithLp.toLp 2 fun p ↦ (S * F_u) p.1 p.2
      have hL_sq (F_u : Matrix (Fin r) (Fin K) ℂ) : L F_u Y = ‖vec F_u‖ ^ 2 := by
        have htr : (Y * (F_u * F_uᴴ)).trace = ((S * F_u)ᴴ * (S * F_u)).trace := by
          calc (Y * (F_u * F_uᴴ)).trace = (S * (S * (F_u * F_uᴴ))).trace := by
                rw [← hSS, Matrix.mul_assoc]
            _ = ((S * (F_u * F_uᴴ)) * S).trace := Matrix.trace_mul_comm _ _
            _ = ((S * F_u) * (S * F_u)ᴴ).trace := by
                rw [Matrix.conjTranspose_mul, hS_herm]; simp only [Matrix.mul_assoc]
            _ = ((S * F_u)ᴴ * (S * F_u)).trace := Matrix.trace_mul_comm _ _
        have hsq : ((S * F_u)ᴴ * (S * F_u)).trace.re = ‖vec F_u‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum, vec]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            re_star_mul_self ((S * F_u) i j)
        rw [← hsq, ← htr]
      refine ConvexOn.quasiconvexOn ⟨convex_socFeasibleSet u γ, fun F₁ _ F₂ _ a b ha hb hab ↦ ?_⟩
      have hlin : vec (a • F₁ + b • F₂) = a • vec F₁ + b • vec F₂ := by
        ext ⟨i, j⟩; simp [vec, Matrix.mul_add, Matrix.mul_smul, Complex.real_smul]
      simp only [hL_sq, hlin, smul_eq_mul]
      have htri : ‖a • vec F₁ + b • vec F₂‖ ≤ a * ‖vec F₁‖ + b * ‖vec F₂‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
        simpa [smul_eq_mul] using (convexOn_pow 2).2 (Set.mem_Ici.mpr (norm_nonneg (vec F₁)))
          (Set.mem_Ici.mpr (norm_nonneg (vec F₂))) ha hb hab)
  have hqconc : ∀ F_u ∈ socFeasibleSet u γ, QuasiconcaveOn ℝ (omega2 r) (fun Y ↦ L F_u Y) :=
    fun F_u _ ↦ ConcaveOn.quasiconcaveOn ⟨convex_omega2 r, fun Y₁ _ Y₂ _ a b _ _ _ ↦ by
      simp [L, Matrix.add_mul, Complex.real_smul]⟩
  obtain ⟨Y₀, hY₀_mem, hminmax⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      (nonempty_omega2 hr) (convex_omega2 r) (isCompact_omega2 r)
      (fun Y _ ↦ (hL_x Y).continuousOn.lowerSemicontinuousOn) hqconv
      (fun F_u _ ↦ (hL_y F_u).continuousOn.upperSemicontinuousOn) hqconc
  obtain ⟨F_uStar, lamStar, hfeas_star, hleast_star, -⟩ := exists_isMinOn_dpcPowerReduced u hγ hu
  have hopt_eq : dpcPowerReducedOpt u γ = lamStar := by
    rw [dpcPowerReducedOpt_def, hleast_star.csInf_eq]
  have hsup_eq (F_u : Matrix (Fin r) (Fin K) ℂ) : ⨆ Y ∈ omega2 r, (L F_u Y : EReal) =
      ((Matrix.posSemidef_self_mul_conjTranspose F_u).isHermitian.maxEigenvalue : EReal) := by
    have hg := iSup_omega2_trace_mul_eq_maxEigenvalue F_u
    exact le_antisymm (iSup₂_le fun Y hY ↦ EReal.coe_le_coe_iff.mpr (hg.2 ⟨Y, hY, rfl⟩))
      (let ⟨Y', hY', hY'_eq⟩ := hg.1; le_iSup₂_of_le Y' hY' (EReal.coe_le_coe_iff.mpr hY'_eq.ge))
  have hinf_sup_eq : (⨅ F_u ∈ socFeasibleSet u γ, ⨆ Y ∈ omega2 r, (L F_u Y : EReal)) =
      (lamStar : EReal) := by
    refine le_antisymm ?_ (le_iInf₂ fun F_u hFu ↦ ?_)
    · obtain ⟨F_u', hsoc', hF'⟩ := exists_phaseRotated_dpcPowerReducedFeasible u hγ hfeas_star
      have hfeas_star' := (dpcPowerReducedFeasible_def u F_uStar γ lamStar).mp hfeas_star
      have hsoc'' := (dpcPowerReducedSOCFeasible_def u γ F_u' lamStar).mp hsoc'
      have hlam_max_le :
          (Matrix.posSemidef_self_mul_conjTranspose F_u').isHermitian.maxEigenvalue ≤ lamStar := by
        have hpsd' : (lamStar • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u' * F_u'ᴴ).PosSemidef :=
          hF' ▸ hfeas_star'.2.1
        obtain ⟨Y', hY', hY'_eq⟩ := (iSup_omega2_trace_mul_eq_maxEigenvalue F_u').1
        have htr := posSemidef_mul_trace_re_nonneg' (mem_omega2_iff.mp hY').1 hpsd'
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, (mem_omega2_iff.mp hY').2, Complex.one_re, mul_one, hY'_eq] at htr
        linarith
      exact (iInf₂_le F_u' hsoc''.2.2).trans
        ((hsup_eq F_u').le.trans (EReal.coe_le_coe_iff.mpr hlam_max_le))
    · rw [hsup_eq F_u, EReal.coe_le_coe_iff]
      let hM := (Matrix.posSemidef_self_mul_conjTranspose F_u).isHermitian
      have hnn : 0 ≤ hM.maxEigenvalue :=
        ((Matrix.posSemidef_self_mul_conjTranspose F_u).eigenvalues_nonneg _).trans
          (hM.eigenvalues_le_maxEigenvalue (⟨0, hr⟩ : Fin r))
      obtain ⟨F_u', hfeas'⟩ := (exists_dpcPowerReducedSOCFeasible_iff u hγ hM.maxEigenvalue).mp
        ⟨F_u, (dpcPowerReducedSOCFeasible_def u γ F_u hM.maxEigenvalue).mpr
          ⟨hnn, (fromBlocks_posSemidef_iff _ _).mpr
            (posSemidef_maxEigenvalue_smul_one_sub (F_u * F_uᴴ) hM), hFu⟩⟩
      exact hleast_star.2 ⟨F_u', hfeas'⟩
  exact ⟨Y₀, hY₀_mem, fun F_u hFu ↦ hopt_eq ▸ EReal.coe_le_coe_iff.mp
    (by rw [← hinf_sup_eq, ← hminmax]; exact iInf₂_le F_u hFu)⟩

private lemma dpcPower_dual_approx_seq {r K : ℕ} (hr : 0 < r) (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) {Y₀ : Matrix (Fin r) (Fin r) ℂ}
    (hY₀_mem : Y₀ ∈ omega2 r) {lamStar : ℝ}
    (hY₀_lower : ∀ F_u ∈ socFeasibleSet u γ, lamStar ≤ (Y₀ * (F_u * F_uᴴ)).trace.re) :
    ∀ n : ℕ, ∃ Y_n ∈ omega2 r, ∃ d_n : Fin K → ℝ,
      dpcDualFeasible u γ Y_n d_n ∧ (1 - 1 / (n + 2 : ℝ)) * lamStar ≤ ∑ k, d_n k := fun n ↦ by
  let eps : ℝ := 1 / (n + 2 : ℝ)
  have heps0 : 0 < eps := by positivity
  have heps1 : eps < 1 := by rw [div_lt_one (by positivity)]; linarith
  let Y_n : Matrix (Fin r) (Fin r) ℂ := (1 - eps) • Y₀ + (eps / r) • 1
  have hY_n_pd : Y_n.PosDef := by
    have h1 := (Matrix.PosDef.one.smul (div_pos heps0 (Nat.cast_pos.mpr hr))).add_posSemidef
      ((mem_omega2_iff.mp hY₀_mem).1.smul (sub_nonneg.mpr heps1.le))
    rwa [add_comm] at h1
  have hY_n_tr : Y_n.trace = 1 := by
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    simp [Y_n, (mem_omega2_iff.mp hY₀_mem).2, Complex.real_smul]; field_simp [hr0]; ring
  have hY_n_mem : Y_n ∈ omega2 r := mem_omega2_iff.mpr ⟨hY_n_pd.posSemidef, hY_n_tr⟩
  obtain ⟨d_n, hd_pos, hd_psd, hd_eq⟩ := exists_forwardDpcDual_of_posDef u hγ hu hY_n_pd
  obtain ⟨F_n, hF_n_mem, hL_eq⟩ := dpcBackwardRecovery_eq_sum u hγ hu hY_n_pd hd_pos hd_eq
  have hL_ge : (1 - eps) * lamStar ≤ (Y_n * (F_n * F_nᴴ)).trace.re := by
    have h1 : (Y_n * (F_n * F_nᴴ)).trace.re =
        (1 - eps) * (Y₀ * (F_n * F_nᴴ)).trace.re + (eps / r) * (1 * (F_n * F_nᴴ)).trace.re := by
      simp [Y_n, Matrix.add_mul, Complex.real_smul]
    have h2 : 0 ≤ (1 * (F_n * F_nᴴ)).trace.re := by
      simpa [Matrix.one_mul] using posSemidef_mul_trace_re_nonneg'
        Matrix.PosDef.one.posSemidef (Matrix.posSemidef_self_mul_conjTranspose F_n)
    nlinarith [mul_le_mul_of_nonneg_left (hY₀_lower F_n hF_n_mem) (sub_nonneg.mpr heps1.le),
      div_pos heps0 (Nat.cast_pos.mpr hr)]
  exact ⟨Y_n, hY_n_mem, d_n, ⟨hY_n_mem, fun k ↦ (hd_pos k).le, hd_psd⟩, hL_eq ▸ hL_ge⟩

private lemma isClosed_dpcStepSub {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) (k : Fin K) :
    IsClosed {p : Matrix (Fin r) (Fin r) ℂ × (Fin K → ℝ) |
      (dpcDualMatrixStep u p.1 p.2 k -
        (p.2 k / γ k) • Matrix.vecMulVec (u k) (star (u k))).PosSemidef} := by
  simp_rw [dpcDualMatrixStep_def]
  have hcont : Continuous fun p : Matrix (Fin r) (Fin r) ℂ × (Fin K → ℝ) ↦
      (p.1 + ∑ i ∈ Finset.univ.filter (· < k), p.2 i • Matrix.vecMulVec (u i) (star (u i))) -
        (p.2 k / γ k) • Matrix.vecMulVec (u k) (star (u k)) :=
    (continuous_fst.add (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_snd).smul
        (continuous_const : Continuous fun _ : Matrix (Fin r) (Fin r) ℂ × (Fin K → ℝ) ↦
          Matrix.vecMulVec (u i) (star (u i))))).sub
      ((((continuous_apply k).comp continuous_snd).div_const (γ k)).smul
        (continuous_const : Continuous fun _ : Matrix (Fin r) (Fin r) ℂ × (Fin K → ℝ) ↦
          Matrix.vecMulVec (u k) (star (u k))))
  exact (isClosed_posSemidef_complex' r).preimage hcont

/-- Strong duality and dual attainment for `\eqref{eq-minimal-power2}` and
`\eqref{eq-minimal-power2-dual}`. -/
theorem strongDuality_dpcPower {r K : ℕ} (hr : 0 < r)
    (u : Fin K → Fin r → ℂ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) :
    ∃ YStar dStar, dpcDualFeasible u γ YStar dStar ∧
        IsGreatest {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s} (∑ k, dStar k) ∧
        dpcDualOpt u γ = dpcPowerReducedOpt u γ := by
  obtain ⟨Y₀, hY₀_mem, hY₀_lower⟩ := dpcPower_minimax_saddle_exists hr u hγ hu
  obtain ⟨F_uStar, lamStar, hfeas_star, hleast_star, -⟩ := exists_isMinOn_dpcPowerReduced u hγ hu
  have hopt_eq : dpcPowerReducedOpt u γ = lamStar := by
    rw [dpcPowerReducedOpt_def, hleast_star.csInf_eq]
  have hY₀_lo : ∀ F_u ∈ socFeasibleSet u γ, lamStar ≤ (Y₀ * (F_u * F_uᴴ)).trace.re :=
    fun F_u hFu ↦ hopt_eq ▸ hY₀_lower F_u hFu
  choose Yseq _ dseq hdual_seq hge_seq using dpcPower_dual_approx_seq hr u hγ hu hY₀_mem hY₀_lo
  let C : Set (Matrix (Fin r) (Fin r) ℂ × (Fin K → ℝ)) :=
    (omega2 r) ×ˢ ((Set.univ : Set (Fin K)).pi fun _ ↦ Set.Icc 0 lamStar)
  have hmem_C (n : ℕ) : (Yseq n, dseq n) ∈ C := ⟨(hdual_seq n).1, fun k _ ↦ ⟨(hdual_seq n).2.1 k,
    (Finset.single_le_sum (fun i _ ↦ (hdual_seq n).2.1 i) (Finset.mem_univ k)).trans
      ((weakDuality_dpcPower u hγ).1 F_uStar lamStar (Yseq n) (dseq n) hfeas_star (hdual_seq n))⟩⟩
  obtain ⟨⟨YStar, dStar⟩, hmem_star, φ, hφ_mono, hφ_tend⟩ :=
    ((isCompact_omega2 r).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq hmem_C
  have hdual_star : dpcDualFeasible u γ YStar dStar :=
    ⟨hmem_star.1, fun k ↦ (hmem_star.2 k (Set.mem_univ k)).1, fun k ↦
      (isClosed_dpcStepSub u γ k).mem_of_tendsto hφ_tend
        (Filter.Eventually.of_forall fun n ↦ (hdual_seq (φ n)).2.2 k)⟩
  have hsum_eq : ∑ k, dStar k = lamStar := le_antisymm
    ((weakDuality_dpcPower u hγ).1 F_uStar lamStar YStar dStar hfeas_star hdual_star)
    (le_of_tendsto_of_tendsto
      (by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (φ n + 2 : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const lamStar)
      (((continuous_finsetSum Finset.univ fun k _ ↦
        (continuous_apply k).comp continuous_snd).tendsto (YStar, dStar)).comp hφ_tend)
      (Filter.Eventually.of_forall fun n ↦ hge_seq (φ n)))
  have hgreat :
      IsGreatest {s : ℝ | ∃ Y d, dpcDualFeasible u γ Y d ∧ ∑ k, d k = s} (∑ k, dStar k) :=
    ⟨⟨YStar, dStar, hdual_star, rfl⟩, fun _ ⟨Y, d, hd, hs⟩ ↦
      hs ▸ hsum_eq.symm ▸ (weakDuality_dpcPower u hγ).1 F_uStar lamStar Y d hfeas_star hd⟩
  exact ⟨YStar, dStar, hdual_star, hgreat,
    by rw [dpcDualOpt_def, hgreat.csSup_eq, hsum_eq, hopt_eq]⟩

/-- Strong duality and bilateral attainment for `\eqref{eq-balancing-dpc}` and
`\eqref{eq-sinr-balancing-dual}`. -/
theorem strongDuality_dpcBalancing {K : ℕ} (hK : 0 < K)
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef)
    (hdiag : ∀ k, (R_h k k).re ≠ 0) (D : SpectralDecomposition R_h) :
    ∃ FStar YStar dStar γStar, 0 < γStar ∧
      dpcReformPosFeasible R_h FStar (fun _ ↦ γStar) ∧
      dpcBalancingDualFeasible D.userVec YStar dStar γStar ∧
      IsGreatest {γ : ℝ | ∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)} γStar ∧
      IsLeast {γ : ℝ | ∃ Y d, dpcBalancingDualFeasible D.userVec Y d γ} γStar := by
  obtain ⟨FStar, γStar, hγStar_pos, hP_feas, hP_great, hopt_eq1⟩ :=
    exists_isGreatest_dpcBalancing hK hR_h hdiag
  have hu : ∀ k, D.userVec k ≠ 0 := fun k hk ↦ hdiag k (by
    have h := userVec_norm_sq_eq_re D k; simp [hk] at h; exact h.symm)
  have hr : 0 < D.r := by
    by_contra hr0; have : IsEmpty (Fin D.r) := by rw [Nat.eq_zero_of_not_pos hr0]; infer_instance
    exact hdiag ⟨0, hK⟩ (by simpa using (userVec_norm_sq_eq_re D ⟨0, hK⟩).symm)
  obtain ⟨YStar, dStar, hdual_star, hdual_great, hstrong⟩ :=
    strongDuality_dpcPower hr D.userVec (fun _ ↦ hγStar_pos) hu
  have hsum_eq1 : ∑ k, dStar k = 1 := by
    rw [← hdual_great.csSup_eq, ← dpcDualOpt_def, hstrong, ← dpcPowerPrimalOpt_eq_reduced D,
      hopt_eq1]
  have hQ_feas : dpcBalancingDualFeasible D.userVec YStar dStar γStar :=
    ⟨hdual_star.1, hdual_star.2.1, hγStar_pos, hsum_eq1.ge, hdual_star.2.2⟩
  refine ⟨FStar, YStar, dStar, γStar, hγStar_pos, hP_feas, hQ_feas, hP_great,
    ⟨⟨YStar, dStar, hQ_feas⟩, fun γ ⟨Y, d, hY, hd, hγ_pos, hsum1, hM⟩ ↦ ?_⟩⟩
  by_contra hlt; push Not at hlt
  have hsc := strictMonoOn_dpcPowerPrimalOpt hK hR_h hdiag hγ_pos hγStar_pos hlt
  have hle_opt : 1 ≤ dpcPowerPrimalOpt R_h (fun _ ↦ γ) := by
    rw [dpcPowerPrimalOpt_eq_reduced D]
    obtain ⟨F₀, lam₀, hfeas₀⟩ :=
      exists_dpcPowerReducedFeasible_of_ne_zero D.userVec (fun _ ↦ hγ_pos) hu
    have hbdd : BddAbove {s : ℝ | ∃ Y' d', dpcDualFeasible D.userVec (fun _ ↦ γ) Y' d' ∧
        ∑ k, d' k = s} :=
      ⟨lam₀, fun s ⟨Y', d', h', hs⟩ ↦
        hs ▸ (weakDuality_dpcPower D.userVec (fun _ ↦ hγ_pos)).1 F₀ lam₀ Y' d' hfeas₀ h'⟩
    exact hsum1.trans ((le_csSup hbdd ⟨Y, d, ⟨hY, hd, hM⟩, rfl⟩).trans
      (by rw [← dpcDualOpt_def]; exact (weakDuality_dpcPower D.userVec (fun _ ↦ hγ_pos)).2))
  linarith

end LagrangeDualAndStrongDuality


end Papers.arxiv_2109_00779

end
