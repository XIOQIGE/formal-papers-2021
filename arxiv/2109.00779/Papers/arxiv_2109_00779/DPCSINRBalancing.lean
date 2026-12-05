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

public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections

import PaperLib.Analysis.Matrix.Loewner.Basic
import Papers.arxiv_2109_00779.BeamformingSINR
import TauCeti.Topology.Instances.Matrix

/-!
# Dirty Paper Coding SINR Balancing: Conic Power Minimization and Bisection

This module formalizes Section 4.1 (`\label{subsec: power minimization}`) of Xiang Liu, Tianyao
Huang, and Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser Communications with
Transmit Covariance Constraint* (`arXiv:2109.00779v1`), under standard Lean axioms.

## Main declarations

* **Power minimization and conic/bisection equivalence (`\label{sec-4}`, Section 4.1)**:
  `Papers.«arxiv-2109.00779».dpcPowerPrimalFeasible`, `Papers.«arxiv-2109.00779».dpcPowerPrimalOpt`,
  `Papers.«arxiv-2109.00779».dpcPowerReducedFeasible`,
  `Papers.«arxiv-2109.00779».dpcPowerReducedOpt`,
  `Papers.«arxiv-2109.00779».dpcPowerReducedSOCFeasible`,
  `Papers.«arxiv-2109.00779».exists_phaseRotated_dpcPowerReducedFeasible`,
  `Papers.«arxiv-2109.00779».exists_dpcPowerReducedSOCFeasible_iff`,
  `Papers.«arxiv-2109.00779».exists_dpcPowerPrimalFeasible_iff_reduced`,
  `Papers.«arxiv-2109.00779».dpcPowerPrimalOpt_eq_reduced`,
  `Papers.«arxiv-2109.00779».exists_isMinOn_dpcPowerReduced`,
  `Papers.«arxiv-2109.00779».exists_isMinOn_dpcPowerPrimal`,
  `Papers.«arxiv-2109.00779».dpcPowerPrimalOpt_scale_le`,
  `Papers.«arxiv-2109.00779».strictMonoOn_dpcPowerPrimalOpt`,
  `Papers.«arxiv-2109.00779».exists_dpcReformPosFeasible_iff_dpcPowerPrimalOpt_le_one`,
  `Papers.«arxiv-2109.00779».exists_isGreatest_dpcBalancing`,
  `Papers.«arxiv-2109.00779».sSup_dpc_worstSINR_eq_gammaStar`.

## Source correspondence

Corresponds to `document.tex` (`arXiv:2109.00779v1`), Section 4.1
(`\eqref{eq-balancing-dpc}`, `\eqref{eq-minimal-power}`, `\eqref{eq-minimal-power2}`).

## Formalization notes

None in Section 4.1.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### Private Matrix and Quadratic-Form Utilities -/

section Helpers

private lemma col_zero {r K : ℕ} (k : Fin K) : (0 : Matrix (Fin r) (Fin K) ℂ).col k = 0 := rfl

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private def dpcPhase (z : ℂ) : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma dpcPhase_mul_conj (z : ℂ) : dpcPhase z * star (dpcPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [dpcPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [dpcPhase, hz, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    rw [div_mul_div_comm, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, div_self (mul_ne_zero hn hn)]

private lemma norm_dpcPhase (z : ℂ) : ‖dpcPhase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [dpcPhase, hz]

private lemma mul_dpcPhase_eq_norm (z : ℂ) : z * dpcPhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [dpcPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [dpcPhase, hz, ↓reduceIte, Complex.star_def]
    rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ hn]

private lemma re_star_dotProduct_self {r : ℕ} (x : Fin r → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin r, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_star_mul_self (x i)

private lemma mul_conjTranspose_diag_re_eq {r K : ℕ} (F : Matrix (Fin r) (Fin K) ℂ) (j : Fin r) :
    ((F * Fᴴ) j j).re = ∑ i : Fin K, ‖F j i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm (F j i)]; exact re_star_mul_self (F j i)

private lemma re_star_dotProduct_self_pos {r : ℕ} {x : Fin r → ℂ} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re := by
  rw [re_star_dotProduct_self]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma dotProduct_norm_sq_le {r : ℕ} (u v : Fin r → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self, re_star_dotProduct_self]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun i ↦ star u i * v i) 2
  simp_rw [norm_mul, Pi.star_apply, norm_star] at hpow
  exact hpow.trans (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))


private lemma fromBlocks_posSemidef_iff {r K : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    (Matrix.fromBlocks A F_u F_uᴴ (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef ↔
      (A - F_u * F_uᴴ).PosSemidef := by
  have h1p : (1 : Matrix (Fin K) (Fin K) ℂ).hermitianPseudoInverse = 1 := by
    rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  simp [(Matrix.PosDef.one (R := ℂ)).posSemidef, h1p]


private lemma posSemidef_mul_conjTranspose_le_trace_smul_one {r K : ℕ}
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    ((F_u * F_uᴴ).trace.re • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u * F_uᴴ).PosSemidef := by
  have htr : (F_u * F_uᴴ).trace.re = ∑ j : Fin r, ∑ i : Fin K, ‖F_u j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_conjTranspose_diag_re_eq F_u j
  have hherm :
      ((F_u * F_uᴴ).trace.re • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u * F_uᴴ).IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (Matrix.posSemidef_self_mul_conjTranspose F_u).isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  rw [Complex.nonneg_iff]; refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self x).symm⟩
  have hquad : (star x ⬝ᵥ ((F_u * F_uᴴ) *ᵥ x)).re = ∑ i : Fin K, ‖(F_uᴴ *ᵥ x) i‖ ^ 2 := by
    rw [show star x ⬝ᵥ ((F_u * F_uᴴ) *ᵥ x) = star (F_uᴴ *ᵥ x) ⬝ᵥ (F_uᴴ *ᵥ x) by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose], re_star_dotProduct_self]
  have hsum_cs :
      ∑ i : Fin K, ‖(F_uᴴ *ᵥ x) i‖ ^ 2 ≤ (F_u * F_uᴴ).trace.re * (star x ⬝ᵥ x).re := by
    have hrow (i : Fin K) :
        ‖(F_uᴴ *ᵥ x) i‖ ^ 2 ≤ (∑ j : Fin r, ‖F_u j i‖ ^ 2) * (star x ⬝ᵥ x).re := by
      rw [show (F_uᴴ *ᵥ x) i = star (F_u.col i) ⬝ᵥ x by
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]]
      exact (dotProduct_norm_sq_le (F_u.col i) x).trans_eq (by rw [re_star_dotProduct_self]; rfl)
    calc ∑ i : Fin K, ‖(F_uᴴ *ᵥ x) i‖ ^ 2
        ≤ ∑ i : Fin K, (∑ j : Fin r, ‖F_u j i‖ ^ 2) * (star x ⬝ᵥ x).re :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin K, ∑ j : Fin r, ‖F_u j i‖ ^ 2) * (star x ⬝ᵥ x).re :=
          (Finset.sum_mul _ _ _).symm
      _ = (F_u * F_uᴴ).trace.re * (star x ⬝ᵥ x).re := by rw [htr, Finset.sum_comm]
  have h1 : (star x ⬝ᵥ (((F_u * F_uᴴ).trace.re • (1 : Matrix (Fin r) (Fin r) ℂ)) *ᵥ x)).re =
      (F_u * F_uᴴ).trace.re * (star x ⬝ᵥ x).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h1, hquad]; linarith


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

/-! ### 1. Power Minimization and Conic/Bisection Equivalence -/

section ConicAndBisection

/-- Feasible `(F, λ)` predicate for `\eqref{eq-minimal-power}`. -/
def dpcPowerPrimalFeasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ)
    (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (lam • R_h - F * Fᴴ).PosSemidef ∧
    ∀ k : Fin K, (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 ≤ (1 / γ k) * ‖F k k‖ ^ 2

/-- Definitional expansion of `dpcPowerPrimalFeasible`. -/
theorem dpcPowerPrimalFeasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ)
    (lam : ℝ) : dpcPowerPrimalFeasible R_h F γ lam ↔ 0 ≤ lam ∧ (lam • R_h - F * Fᴴ).PosSemidef ∧
      ∀ k : Fin K, (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 ≤
        (1 / γ k) * ‖F k k‖ ^ 2 := by
  rw [dpcPowerPrimalFeasible]

/-- Optimal value `λ*(γ)` of `\eqref{eq-minimal-power}`. -/
def dpcPowerPrimalOpt {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) : ℝ :=
  sInf {lam : ℝ | ∃ F, dpcPowerPrimalFeasible R_h F γ lam}

/-- Definitional expansion of `dpcPowerPrimalOpt`. -/
theorem dpcPowerPrimalOpt_def {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) :
    dpcPowerPrimalOpt R_h γ = sInf {lam : ℝ | ∃ F, dpcPowerPrimalFeasible R_h F γ lam} := by
  rw [dpcPowerPrimalOpt]

/-- Feasible `(F_u, λ)` predicate for the rank-reduced problem `\eqref{eq-minimal-power2}`. -/
def dpcPowerReducedFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (γ : Fin K → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (lam • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u * F_uᴴ).PosSemidef ∧
    ∀ k : Fin K, (∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ (fun j ↦ F_u j i)‖ ^ 2) + 1 ≤
      (1 / γ k) * ‖star (u k) ⬝ᵥ (fun j ↦ F_u j k)‖ ^ 2

/-- Definitional expansion of `dpcPowerReducedFeasible`. -/
theorem dpcPowerReducedFeasible_def {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (γ : Fin K → ℝ) (lam : ℝ) :
    dpcPowerReducedFeasible u F_u γ lam ↔
      0 ≤ lam ∧ (lam • (1 : Matrix (Fin r) (Fin r) ℂ) - F_u * F_uᴴ).PosSemidef ∧
        ∀ k : Fin K, (∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ (fun j ↦ F_u j i)‖ ^ 2) + 1 ≤
          (1 / γ k) * ‖star (u k) ⬝ᵥ (fun j ↦ F_u j k)‖ ^ 2 := by
  rw [dpcPowerReducedFeasible]

/-- Optimal value of `\eqref{eq-minimal-power2}`. -/
def dpcPowerReducedOpt {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) : ℝ :=
  sInf {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible u F_u γ lam}

/-- Definitional expansion of `dpcPowerReducedOpt`. -/
theorem dpcPowerReducedOpt_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ) :
    dpcPowerReducedOpt u γ = sInf {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible u F_u γ lam} := by
  rw [dpcPowerReducedOpt]

/-- Second-order cone / LMI formulation of `\eqref{eq-minimal-power2}`. -/
def dpcPowerReducedSOCFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (Matrix.fromBlocks (lam • (1 : Matrix (Fin r) (Fin r) ℂ)) F_u F_uᴴ
      (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef ∧
    ∀ k : Fin K, (star (u k) ⬝ᵥ F_u.col k).im = 0 ∧
      Real.sqrt ((∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1) ≤
        (1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F_u.col k).re

/-- Definitional expansion of `dpcPowerReducedSOCFeasible`. -/
theorem dpcPowerReducedSOCFeasible_def {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (lam : ℝ) :
    dpcPowerReducedSOCFeasible u γ F_u lam ↔
      0 ≤ lam ∧ (Matrix.fromBlocks (lam • (1 : Matrix (Fin r) (Fin r) ℂ)) F_u F_uᴴ
          (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef ∧
        ∀ k : Fin K, (star (u k) ⬝ᵥ F_u.col k).im = 0 ∧
          Real.sqrt ((∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1) ≤
            (1 / Real.sqrt (γ k)) * (star (u k) ⬝ᵥ F_u.col k).re := by
  rw [dpcPowerReducedSOCFeasible]

private lemma dotProduct_userVec_col_eq' {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (F_u : Matrix (Fin D.r) (Fin K) ℂ) (k i : Fin K) :
    star (D.userVec k) ⬝ᵥ (fun j ↦ F_u j i) = (D.userMatrix * F_u) k i := by
  simp only [dotProduct, Pi.star_apply, D.userVec_def, star_star, Matrix.mul_apply]

private lemma userVec_norm_sq_eq_re {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (k : Fin K) :
    ∑ j : Fin D.r, ‖D.userVec k j‖ ^ 2 = (R_h k k).re := by
  have hgram := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ (M k k).re)
    D.userMatrix_mul_conjTranspose_self
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] at hgram
  rw [← hgram]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.userVec_def, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Columnwise phase rotation aligns `star (u k) ⬝ᵥ F_u.col k` onto `[0, ∞)` while preserving
`F_u * F_uᴴ`. -/
theorem exists_phaseRotated_dpcPowerReducedFeasible {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) {F_u : Matrix (Fin r) (Fin K) ℂ} {lam : ℝ}
    (hfeas : dpcPowerReducedFeasible u F_u γ lam) :
    ∃ F_u' : Matrix (Fin r) (Fin K) ℂ,
      dpcPowerReducedSOCFeasible u γ F_u' lam ∧ F_u' * F_u'ᴴ = F_u * F_uᴴ := by
  let D : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun i ↦ dpcPhase (star (u i) ⬝ᵥ F_u.col i)
  let F_u' : Matrix (Fin r) (Fin K) ℂ := F_u * D
  have hDD : D * Dᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact dpcPhase_mul_conj _
  have hFF' : F_u' * F_u'ᴴ = F_u * F_uᴴ := by
    calc F_u' * F_u'ᴴ = F_u * (D * Dᴴ) * F_uᴴ := by
          simp only [F_u', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = F_u * F_uᴴ := by rw [hDD, Matrix.mul_one]
  have hdot (k i : Fin K) : star (u k) ⬝ᵥ F_u'.col i =
      (star (u k) ⬝ᵥ F_u.col i) * dpcPhase (star (u i) ⬝ᵥ F_u.col i) := by
    have hc : F_u'.col i = dpcPhase (star (u i) ⬝ᵥ F_u.col i) • F_u.col i := by
      ext j; simp [F_u', D, Matrix.col_apply, Matrix.mul_diagonal, mul_comm]
    rw [hc, dotProduct_smul, smul_eq_mul, mul_comm]
  rcases hfeas with ⟨hlam, hpsd, hsinr⟩
  refine ⟨F_u', ⟨hlam, (fromBlocks_posSemidef_iff _ _).mpr (by simpa [hFF'] using hpsd),
    fun k ↦ ?_⟩, hFF'⟩
  have hk_eq : star (u k) ⬝ᵥ F_u'.col k = (‖star (u k) ⬝ᵥ F_u.col k‖ : ℂ) := by
    rw [hdot k k, mul_dpcPhase_eq_norm]
  refine ⟨by rw [hk_eq]; exact Complex.ofReal_im _, ?_⟩
  rw [hk_eq, Complex.ofReal_re]
  simp_rw [show ∀ i, ‖star (u k) ⬝ᵥ F_u'.col i‖ = ‖star (u k) ⬝ᵥ F_u.col i‖ from
    fun i ↦ by rw [hdot k i, norm_mul, norm_dpcPhase, mul_one]]
  exact (Real.sqrt_le_sqrt (by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (hγ k).le]; exact hsinr k)).trans_eq
    (Real.sqrt_sq (by positivity))

/-- Equivalence between `dpcPowerReducedSOCFeasible` and `dpcPowerReducedFeasible`. -/
theorem exists_dpcPowerReducedSOCFeasible_iff {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (lam : ℝ) :
    (∃ F_u, dpcPowerReducedSOCFeasible u γ F_u lam) ↔
      ∃ F_u, dpcPowerReducedFeasible u F_u γ lam := by
  constructor
  · rintro ⟨F_u, hlam, hblk, hsoc⟩
    refine ⟨F_u, hlam, (fromBlocks_posSemidef_iff _ _).mp hblk, fun k ↦ ?_⟩
    rcases hsoc k with ⟨him, hle⟩
    have hre_nn : 0 ≤ (star (u k) ⬝ᵥ F_u.col k).re :=
      (mul_nonneg_iff_of_pos_left (one_div_pos.mpr (Real.sqrt_pos.mpr (hγ k)))).mp
        ((Real.sqrt_nonneg _).trans hle)
    have hnorm : ‖star (u k) ⬝ᵥ F_u.col k‖ = (star (u k) ⬝ᵥ F_u.col k).re := by
      have hr : star (u k) ⬝ᵥ F_u.col k = ((star (u k) ⬝ᵥ F_u.col k).re : ℂ) := Complex.ext rfl him
      conv_lhs => rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nn]
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((∑ i ∈ Finset.univ.filter (k < ·),
      ‖star (u k) ⬝ᵥ F_u.col i‖ ^ 2) + 1), hle]) hle
    rw [Real.sq_sqrt (by positivity), mul_pow, div_pow, one_pow, Real.sq_sqrt (hγ k).le,
      ← hnorm] at hsq
    exact hsq
  · rintro ⟨F_u, hfeas⟩
    obtain ⟨F_u', hsoc, -⟩ := exists_phaseRotated_dpcPowerReducedFeasible u hγ hfeas
    exact ⟨F_u', hsoc⟩

private lemma posSemidef_sub_mul_conjTranspose_iff_reduced {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (F : Matrix (Fin K) (Fin K) ℂ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam • R_h - F * Fᴴ).PosSemidef ↔ ∃ F_u : Matrix (Fin D.r) (Fin K) ℂ,
      (lam • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - F_u * F_uᴴ).PosSemidef ∧
        F = D.userMatrix * F_u := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · constructor
    · intro hpsd
      have hneg : (-(F * Fᴴ)).PosSemidef := by simpa only [zero_smul, zero_sub] using hpsd
      have hF0 : F = 0 := by
        ext k i
        have hd : 0 ≤ -((F * Fᴴ) k k).re := by
          simpa using (RCLike.nonneg_iff.mp (hneg.diag_nonneg (i := k))).1
        rw [mul_conjTranspose_diag_re_eq] at hd
        have hs : ∑ j : Fin K, ‖F k j‖ ^ 2 = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs i (Finset.mem_univ i)))
      exact ⟨0, by simp [Matrix.PosSemidef.zero], by rw [hF0, Matrix.mul_zero]⟩
    · rintro ⟨F_u, hFu, rfl⟩
      have hneg : (-(F_u * F_uᴴ)).PosSemidef := by simpa only [zero_smul, zero_sub] using hFu
      rw [show (0 : ℝ) • R_h - (D.userMatrix * F_u) * (D.userMatrix * F_u)ᴴ =
          D.userMatrix * (-(F_u * F_uᴴ)) * D.userMatrixᴴ by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
      exact hneg.mul_mul_conjTranspose_same D.userMatrix
  · let s : ℝ := Real.sqrt lam
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam_pos
    have hs_sq : s * s = lam := Real.mul_self_sqrt hlam_pos.le
    have hsmul_inv_sq : s⁻¹ * s⁻¹ = lam⁻¹ := by rw [← mul_inv, hs_sq]
    have hscale_R : (lam • R_h - F * Fᴴ).PosSemidef ↔ tbfFFConstraint R_h (s⁻¹ • F) := by
      rw [tbfFFConstraint_def, show R_h - (s⁻¹ • F) * (s⁻¹ • F)ᴴ = lam⁻¹ • (lam • R_h - F * Fᴴ) by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial,
          hsmul_inv_sq, smul_sub, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]]
      exact ⟨fun h ↦ h.smul (inv_pos.mpr hlam_pos).le, fun h ↦ by
        simpa only [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul] using h.smul hlam_pos.le⟩
    rw [hscale_R, D.tbfFFConstraint_iff_exists_reduced (s⁻¹ • F)]
    constructor
    · rintro ⟨F_u', hFu', hF'⟩
      refine ⟨s • F_u', ?_, by
        rw [Matrix.mul_smul, ← hF', smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
      rw [show lam • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - (s • F_u') * (s • F_u')ᴴ =
          lam • (1 - F_u' * F_u'ᴴ) by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial,
          hs_sq, smul_sub]]
      exact hFu'.smul hlam_pos.le
    · rintro ⟨F_u, hFu, rfl⟩
      refine ⟨s⁻¹ • F_u, ?_, by rw [Matrix.mul_smul]⟩
      rw [show 1 - (s⁻¹ • F_u) * (s⁻¹ • F_u)ᴴ =
          lam⁻¹ • (lam • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - F_u * F_uᴴ) by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial,
          hsmul_inv_sq, smul_sub, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]]
      exact hFu.smul (inv_pos.mpr hlam_pos).le

/-- Rank-reduced equivalence between `dpcPowerPrimalFeasible` and `dpcPowerReducedFeasible`. -/
theorem exists_dpcPowerPrimalFeasible_iff_reduced {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (γ : Fin K → ℝ) (lam : ℝ) :
    (∃ F, dpcPowerPrimalFeasible R_h F γ lam) ↔
      ∃ F_u, dpcPowerReducedFeasible D.userVec F_u γ lam := by
  constructor
  · rintro ⟨F, hlam, hpsd, hsinr⟩
    obtain ⟨F_u, hFu_psd, rfl⟩ := (posSemidef_sub_mul_conjTranspose_iff_reduced D F hlam).mp hpsd
    exact ⟨F_u, hlam, hFu_psd, fun k ↦ by
      simpa only [dotProduct_userVec_col_eq' D F_u] using hsinr k⟩
  · rintro ⟨F_u, hlam, hFu_psd, hsinr⟩
    exact ⟨D.userMatrix * F_u, hlam,
      (posSemidef_sub_mul_conjTranspose_iff_reduced D _ hlam).mpr ⟨F_u, hFu_psd, rfl⟩,
      fun k ↦ by simpa only [dotProduct_userVec_col_eq' D F_u] using hsinr k⟩

/-- Exact equality `dpcPowerPrimalOpt R_h γ = dpcPowerReducedOpt D.userVec γ`. -/
theorem dpcPowerPrimalOpt_eq_reduced {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (γ : Fin K → ℝ) :
    dpcPowerPrimalOpt R_h γ = dpcPowerReducedOpt D.userVec γ := by
  rw [dpcPowerPrimalOpt_def, dpcPowerReducedOpt_def]
  congr 1; ext lam; exact exists_dpcPowerPrimalFeasible_iff_reduced D γ lam

/-- Backward substitution solving the upper-triangular DPC SINR equations
`∑_{i > k} |u_kᴴ (√b_i v_i)|² + 1 = γ_k⁻¹ |u_kᴴ (√b_k v_k)|²` for `b_k > 0`. -/
theorem exists_dpcBackwardCols {r K : ℕ} (u : Fin K → Fin r → ℂ) (γ : Fin K → ℝ)
    (v : Fin K → Fin r → ℂ) (hpos : ∀ k, 0 < (star (u k) ⬝ᵥ v k).re) (hγ : ∀ k, 0 < γ k) :
    ∃ b : Fin K → ℝ, (∀ k, 0 < b k) ∧ ∀ k : Fin K,
      (∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2) + 1 =
        (1 / γ k) * ‖star (u k) ⬝ᵥ ((Real.sqrt (b k) : ℂ) • v k)‖ ^ 2 := by
  have hind : ∀ n : ℕ, ∃ b : Fin K → ℝ, ∀ k : Fin K, K - (k : ℕ) ≤ n → 0 < b k ∧
      (∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2) + 1 =
        (1 / γ k) * ‖star (u k) ⬝ᵥ ((Real.sqrt (b k) : ℂ) • v k)‖ ^ 2 := by
    intro n; induction n with
    | zero => exact ⟨fun _ ↦ 0, fun k hk ↦ by omega⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      let b_new : Fin K → ℝ := fun k ↦ if K - (k : ℕ) ≤ n then b k else
        γ k * ((∑ i ∈ Finset.univ.filter (k < ·),
          ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2) + 1) / ‖star (u k) ⬝ᵥ v k‖ ^ 2
      refine ⟨b_new, fun k hk ↦ ?_⟩
      have hbi : ∀ i : Fin K, k < i → b_new i = b i := fun i hi ↦ by
        have hin : K - (i : ℕ) ≤ n := by omega
        dsimp [b_new]; exact ite_eq_left_iff.mpr fun h ↦ absurd hin h
      have hsum_eq :
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ ((Real.sqrt (b_new i) : ℂ) • v i)‖ ^ 2 =
          ∑ i ∈ Finset.univ.filter (k < ·), ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hbi i (Finset.mem_filter.mp hi).2]
      by_cases hkn : K - (k : ℕ) ≤ n
      · have hbk : b_new k = b k := by dsimp [b_new]; exact ite_eq_left_iff.mpr fun h ↦ absurd hkn h
        exact ⟨hbk ▸ (hb k hkn).1, by rw [hsum_eq, hbk]; exact (hb k hkn).2⟩
      · have hbk : b_new k = γ k * ((∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2) + 1) /
              ‖star (u k) ⬝ᵥ v k‖ ^ 2 := by
          dsimp [b_new]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hkn
        have hnorm_pos : 0 < ‖star (u k) ⬝ᵥ v k‖ := (hpos k).trans_le (Complex.re_le_norm _)
        have hnum_pos : 0 < γ k * ((∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ ((Real.sqrt (b i) : ℂ) • v i)‖ ^ 2) + 1) := mul_pos (hγ k)
          (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) one_pos)
        have hbk_pos : 0 < b_new k := by rw [hbk]; exact div_pos hnum_pos (sq_pos_of_pos hnorm_pos)
        refine ⟨hbk_pos, ?_⟩
        rw [hsum_eq, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hbk_pos.le, hbk]
        field_simp [(hγ k).ne', hnorm_pos.ne']
  obtain ⟨b, hb⟩ := hind K; exact ⟨b, fun k ↦ (hb k (by omega)).1, fun k ↦ (hb k (by omega)).2⟩

/-- Feasibility of `\eqref{eq-minimal-power2}` whenever every user vector `u k` is nonzero. -/
theorem exists_dpcPowerReducedFeasible_of_ne_zero {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) :
    ∃ F_u lam, dpcPowerReducedFeasible u F_u γ lam := by
  obtain ⟨b, -, hbeq⟩ :=
    exists_dpcBackwardCols u γ u (fun k ↦ re_star_dotProduct_self_pos (hu k)) hγ
  let F_u : Matrix (Fin r) (Fin K) ℂ := Matrix.of fun j k ↦ (Real.sqrt (b k) : ℂ) * u k j
  refine ⟨F_u, (F_u * F_uᴴ).trace.re,
    (RCLike.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose F_u).trace_nonneg).1,
    posSemidef_mul_conjTranspose_le_trace_smul_one F_u, fun k ↦ ?_⟩
  have hcol (i : Fin K) : (fun j ↦ F_u j i) = (Real.sqrt (b i) : ℂ) • u i := by ext j; simp [F_u]
  simp_rw [hcol]; exact (hbeq k).le

private lemma isCompact_dpcPowerReducedSublevel {r K : ℕ} (u : Fin K → Fin r → ℂ)
    (γ : Fin K → ℝ) (lam₀ : ℝ) :
    IsCompact {p : Matrix (Fin r) (Fin K) ℂ × ℝ |
      dpcPowerReducedFeasible u p.1 γ p.2 ∧ p.2 ≤ lam₀} := by
  have hcd (k i : Fin K) : Continuous fun p : Matrix (Fin r) (Fin K) ℂ × ℝ ↦
      ‖star (u k) ⬝ᵥ (fun j ↦ p.1 j i)‖ ^ 2 :=
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_fst.matrix_elem j i)).norm.pow 2
  have hclosed : IsClosed {p : Matrix (Fin r) (Fin K) ℂ × ℝ |
      dpcPowerReducedFeasible u p.1 γ p.2 ∧ p.2 ≤ lam₀} := by
    rw [show {p : Matrix (Fin r) (Fin K) ℂ × ℝ |
        dpcPowerReducedFeasible u p.1 γ p.2 ∧ p.2 ≤ lam₀} =
        ({p | 0 ≤ p.2 ∧ p.2 ≤ lam₀} ∩
          {p | (p.2 • (1 : Matrix (Fin r) (Fin r) ℂ) - p.1 * p.1ᴴ).PosSemidef}) ∩
          ⋂ k : Fin K, {p | (∑ i ∈ Finset.univ.filter (k < ·),
            ‖star (u k) ⬝ᵥ (fun j ↦ p.1 j i)‖ ^ 2) + 1 ≤
              (1 / γ k) * ‖star (u k) ⬝ᵥ (fun j ↦ p.1 j k)‖ ^ 2} by
      ext p; simp [dpcPowerReducedFeasible_def]; tauto]
    exact (((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
      ((isClosed_posSemidef_complex' r).preimage ((continuous_snd.smul continuous_const).sub
        (continuous_fst.matrix_mul continuous_fst.matrix_conjTranspose)))).inter
      (isClosed_iInter fun k ↦ isClosed_le
        ((continuous_finsetSum _ fun i _ ↦ hcd k i).add continuous_const)
        (continuous_const.mul (hcd k k)))
  have hbox : IsCompact (((Metric.closedBall (0 : ℂ) (Real.sqrt (max lam₀ 0))).matrix :
      Set (Matrix (Fin r) (Fin K) ℂ)) ×ˢ Set.Icc (0 : ℝ) lam₀) :=
    (isCompact_closedBall (0 : ℂ) _).matrix.prod isCompact_Icc
  refine hbox.of_isClosed_subset hclosed
    fun p ⟨⟨hlam0, hpsd, _⟩, hle⟩ ↦ ⟨fun j k ↦ ?_, ⟨hlam0, hle⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : 0 ≤ p.2 - ((p.1 * p.1ᴴ) j j).re := by
    simpa [Complex.real_smul] using (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := j))).1
  rw [mul_conjTranspose_diag_re_eq] at hre
  exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (s := Finset.univ)
    (fun i _ ↦ sq_nonneg ‖p.1 j i‖) (Finset.mem_univ k)).trans (by linarith [le_max_left lam₀ 0]))

private lemma dpcPowerReduced_lam_pos {r K : ℕ} (hK : 0 < K) {u : Fin K → Fin r → ℂ}
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) {F_u : Matrix (Fin r) (Fin K) ℂ} {lam : ℝ}
    (hfeas : dpcPowerReducedFeasible u F_u γ lam) : 0 < lam := by
  let k0 : Fin K := ⟨0, hK⟩
  have hge1 : γ k0 ≤ ‖star (u k0) ⬝ᵥ F_u.col k0‖ ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (k0 < ·), ‖star (u k0) ⬝ᵥ F_u.col i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsinr : (∑ i ∈ Finset.univ.filter (k0 < ·), ‖star (u k0) ⬝ᵥ F_u.col i‖ ^ 2) + 1 ≤
        (1 / γ k0) * ‖star (u k0) ⬝ᵥ F_u.col k0‖ ^ 2 := hfeas.2.2 k0
    have h1 : 1 ≤ (1 / γ k0) * ‖star (u k0) ⬝ᵥ F_u.col k0‖ ^ 2 := by linarith
    rwa [one_div, inv_mul_eq_div, le_div_iff₀ (hγ k0), one_mul] at h1
  have hcs := dotProduct_norm_sq_le (u k0) (F_u.col k0)
  have hcol_le : (star (F_u.col k0) ⬝ᵥ F_u.col k0).re ≤ lam * r := by
    rw [re_star_dotProduct_self]
    have hrow (j : Fin r) : ∑ i : Fin K, ‖F_u j i‖ ^ 2 ≤ lam := by
      have hd : 0 ≤ lam - ((F_u * F_uᴴ) j j).re := by
        simpa [Complex.real_smul] using (RCLike.nonneg_iff.mp (hfeas.2.1.diag_nonneg (i := j))).1
      rw [mul_conjTranspose_diag_re_eq] at hd; linarith
    calc ∑ j : Fin r, ‖F_u j k0‖ ^ 2
        ≤ ∑ j : Fin r, ∑ i : Fin K, ‖F_u j i‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          Finset.single_le_sum (f := fun i ↦ ‖F_u j i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ k0)
      _ ≤ ∑ _ : Fin r, lam := Finset.sum_le_sum fun j _ ↦ hrow j
      _ = lam * r := by simp [mul_comm]
  have hfk_pos : 0 < (star (F_u.col k0) ⬝ᵥ F_u.col k0).re := by
    by_contra hle0
    have h0 : (star (F_u.col k0) ⬝ᵥ F_u.col k0).re = 0 :=
      le_antisymm (not_lt.mp hle0) (by rw [re_star_dotProduct_self]; positivity)
    rw [h0, mul_zero] at hcs; linarith [hγ k0]
  have hprod_pos : 0 < lam * r := lt_of_lt_of_le hfk_pos hcol_le
  have hr_pos : 0 < (r : ℝ) := by
    by_contra hr0; have hrz : (r : ℝ) = 0 := le_antisymm (not_lt.mp hr0) (Nat.cast_nonneg r)
    rw [hrz, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  exact pos_of_mul_pos_left hprod_pos hr_pos.le

/-- Attainment of `dpcPowerReducedOpt` when `∀ k, 0 < γ k` and `∀ k, u k ≠ 0`. -/
theorem exists_isMinOn_dpcPowerReduced {r K : ℕ} (u : Fin K → Fin r → ℂ)
    {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) (hu : ∀ k, u k ≠ 0) :
    ∃ F_uStar lamStar, dpcPowerReducedFeasible u F_uStar γ lamStar ∧
        IsLeast {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible u F_u γ lam} lamStar ∧
        (0 < K → 0 < lamStar) := by
  obtain ⟨F₀, lam₀, hfeas₀⟩ := exists_dpcPowerReducedFeasible_of_ne_zero u hγ hu
  obtain ⟨⟨F_uStar, lamStar⟩, ⟨hfeas_star, _⟩, hmin⟩ :=
    (isCompact_dpcPowerReducedSublevel u γ lam₀).exists_isMinOn ⟨(F₀, lam₀), hfeas₀, le_rfl⟩
      continuous_snd.continuousOn
  refine ⟨F_uStar, lamStar, hfeas_star, ⟨⟨F_uStar, hfeas_star⟩, fun lam ⟨F_u, hfeas⟩ ↦ ?_⟩,
    fun hK ↦ dpcPowerReduced_lam_pos hK hγ hfeas_star⟩
  rcases le_total lam lam₀ with hle | hgt
  · exact @hmin (F_u, lam) ⟨hfeas, hle⟩
  · exact (@hmin (F₀, lam₀) ⟨hfeas₀, le_rfl⟩).trans hgt

/-- Attainment of `dpcPowerPrimalOpt` when `R_h.PosSemidef`, `∀ k, 0 < γ k`, and
`∀ k, (R_h k k).re ≠ 0`. -/
theorem exists_isMinOn_dpcPowerPrimal {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k)
    (hdiag : ∀ k, (R_h k k).re ≠ 0) :
    ∃ FStar lamStar, dpcPowerPrimalFeasible R_h FStar γ lamStar ∧
        IsLeast {lam : ℝ | ∃ F, dpcPowerPrimalFeasible R_h F γ lam} lamStar ∧
        (0 < K → 0 < lamStar) := by
  obtain ⟨D, -⟩ := exists_spectralDecomposition hR_h
  have hu : ∀ k, D.userVec k ≠ 0 := fun k hk ↦ hdiag k (by
    have h := userVec_norm_sq_eq_re D k; simp [hk] at h; exact h.symm)
  obtain ⟨F_uStar, lamStar, hfeas_u, hleast_u, hpos_u⟩ :=
    exists_isMinOn_dpcPowerReduced D.userVec hγ hu
  obtain ⟨FStar, hfeas⟩ :=
    (exists_dpcPowerPrimalFeasible_iff_reduced D γ lamStar).mpr ⟨F_uStar, hfeas_u⟩
  rw [show {lam : ℝ | ∃ F_u, dpcPowerReducedFeasible D.userVec F_u γ lam} =
      {lam : ℝ | ∃ F, dpcPowerPrimalFeasible R_h F γ lam} from
    Set.ext fun lam ↦ (exists_dpcPowerPrimalFeasible_iff_reduced D γ lam).symm] at hleast_u
  exact ⟨FStar, lamStar, hfeas, hleast_u, hpos_u⟩

private lemma dpcPowerPrimalFeasible_scale {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    {γ₁ γ₂ lam : ℝ} (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂)
    (hfeas : dpcPowerPrimalFeasible R_h F (fun _ ↦ γ₂) lam) :
    dpcPowerPrimalFeasible R_h (Real.sqrt (γ₁ / γ₂) • F) (fun _ ↦ γ₁) ((γ₁ / γ₂) * lam) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hle
  have hc_sq : (Real.sqrt (γ₁ / γ₂)) ^ 2 = γ₁ / γ₂ := Real.sq_sqrt (div_pos hγ₁ hγ₂).le
  have hcle1 : (Real.sqrt (γ₁ / γ₂)) ^ 2 ≤ 1 := by rw [hc_sq]; exact (div_le_one hγ₂).mpr hle
  refine ⟨mul_nonneg (div_pos hγ₁ hγ₂).le hfeas.1, ?_, fun k ↦ ?_⟩
  · rw [show ((γ₁ / γ₂) * lam) • R_h - (Real.sqrt (γ₁ / γ₂) • F) * (Real.sqrt (γ₁ / γ₂) • F)ᴴ =
        (γ₁ / γ₂) • (lam • R_h - F * Fᴴ) by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_trivial,
        ← sq, hc_sq, smul_sub, smul_smul]]
    exact hfeas.2.1.smul (div_pos hγ₁ hγ₂).le
  · have hentry (i : Fin K) : ‖(Real.sqrt (γ₁ / γ₂) • F) k i‖ ^ 2 = (γ₁ / γ₂) * ‖F k i‖ ^ 2 := by
      simp [Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc_sq]
    simp_rw [hentry, ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : (γ₁ / γ₂) * ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 + 1 ≤
        (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 := by nlinarith [hc_sq]
    refine h1.trans ((hfeas.2.2 k).trans_eq ?_); field_simp [hγ₁.ne', hγ₂.ne']

/-- Scaling bound
`dpcPowerPrimalOpt R_h (fun _ ↦ γ₁) ≤ (γ₁ / γ₂) * dpcPowerPrimalOpt R_h (fun _ ↦ γ₂)`. -/
theorem dpcPowerPrimalOpt_scale_le {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0) {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    dpcPowerPrimalOpt R_h (fun _ ↦ γ₁) ≤ (γ₁ / γ₂) * dpcPowerPrimalOpt R_h (fun _ ↦ γ₂) := by
  obtain ⟨F₂, lam₂, hfeas₂, hleast₂, -⟩ :=
    exists_isMinOn_dpcPowerPrimal hR_h (fun _ ↦ hγ₁.trans_le hle) hdiag
  rw [dpcPowerPrimalOpt_def, dpcPowerPrimalOpt_def, hleast₂.csInf_eq]
  exact csInf_le ⟨0, fun _ ⟨_, h, _⟩ ↦ h⟩
    ⟨Real.sqrt (γ₁ / γ₂) • F₂, dpcPowerPrimalFeasible_scale hγ₁ hle hfeas₂⟩

/-- Strict monotonicity of `γ ↦ dpcPowerPrimalOpt R_h (fun _ ↦ γ)` on `(0, ∞)`. -/
theorem strictMonoOn_dpcPowerPrimalOpt {K : ℕ} (hK : 0 < K) {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0) :
    StrictMonoOn (fun γ : ℝ ↦ dpcPowerPrimalOpt R_h (fun _ ↦ γ)) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hsc := dpcPowerPrimalOpt_scale_le hR_h hdiag hγ₁ hlt.le
  obtain ⟨_, lam₂, _, hleast₂, hpos₂⟩ := exists_isMinOn_dpcPowerPrimal hR_h (fun _ ↦ hγ₂) hdiag
  have hopt₂ : dpcPowerPrimalOpt R_h (fun _ ↦ γ₂) = lam₂ := by
    rw [dpcPowerPrimalOpt_def, hleast₂.csInf_eq]
  change dpcPowerPrimalOpt R_h (fun _ ↦ γ₁) < dpcPowerPrimalOpt R_h (fun _ ↦ γ₂)
  rw [hopt₂] at hsc ⊢; have hfrac : γ₁ / γ₂ < 1 := (div_lt_one hγ₂).mpr hlt; nlinarith [hpos₂ hK]

/-- Feasibility equivalence between `dpcReformPosFeasible` at `γ > 0` and
`dpcPowerPrimalOpt R_h (fun _ ↦ γ) ≤ 1`. -/
theorem exists_dpcReformPosFeasible_iff_dpcPowerPrimalOpt_le_one {K : ℕ}
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) :
    (∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)) ↔ dpcPowerPrimalOpt R_h (fun _ ↦ γ) ≤ 1 := by
  constructor
  · rintro ⟨F, hfeas⟩; rw [dpcReformPosFeasible_def] at hfeas; rw [dpcPowerPrimalOpt_def]
    exact csInf_le ⟨0, fun _ ⟨_, h, _⟩ ↦ h⟩ ⟨F, zero_le_one,
      by simpa only [one_smul, ← tbfFFConstraint_def] using hfeas.1, fun k ↦ (hfeas.2 k).2⟩
  · intro hle
    obtain ⟨F, lam, ⟨-, hpsd, hsinr⟩, hleast, -⟩ :=
      exists_isMinOn_dpcPowerPrimal hR_h (fun _ ↦ hγ) hdiag
    have hlam_le : lam ≤ 1 := by rwa [dpcPowerPrimalOpt_def, hleast.csInf_eq] at hle
    refine ⟨F, ?_⟩; rw [dpcReformPosFeasible_def]; refine ⟨?_, fun k ↦ ⟨hγ, hsinr k⟩⟩
    rw [tbfFFConstraint_def, show R_h - F * Fᴴ = (1 - lam) • R_h + (lam • R_h - F * Fᴴ) by
      rw [sub_smul, one_smul]; abel]
    exact (hR_h.smul (sub_nonneg.mpr hlam_le)).add hpsd

private lemma exists_pos_dpcReformPosFeasible {K : ℕ} (hK : 0 < K)
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef) (hdiag : ∀ k, (R_h k k).re ≠ 0) :
    ∃ F γ, 0 < γ ∧ dpcReformPosFeasible R_h F (fun _ ↦ γ) := by
  obtain ⟨D, -⟩ := exists_spectralDecomposition hR_h
  have hu : ∀ k, D.userVec k ≠ 0 := fun k hk ↦ hdiag k (by
    have h := userVec_norm_sq_eq_re D k; simp [hk] at h; exact h.symm)
  obtain ⟨F_u, lam, hfeas_u⟩ :=
    exists_dpcPowerReducedFeasible_of_ne_zero D.userVec (fun _ ↦ one_pos) hu
  have hlam_pos : 0 < lam + 1 := by linarith [hfeas_u.1]
  let c : ℝ := (Real.sqrt (lam + 1))⁻¹
  let F_u' : Matrix (Fin D.r) (Fin K) ℂ := c • F_u
  have hc_sq : c ^ 2 = (lam + 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hlam_pos.le]
  have hFu' : (1 - F_u' * F_u'ᴴ).PosSemidef := by
    have hpsd' := Matrix.PosDef.one.posSemidef.add hfeas_u.2.1
    rw [show 1 - F_u' * F_u'ᴴ = (lam + 1)⁻¹ • ((1 : Matrix (Fin D.r) (Fin D.r) ℂ) +
        (lam • (1 : Matrix (Fin D.r) (Fin D.r) ℂ) - F_u * F_uᴴ)) by
      have hff : F_u' * F_u'ᴴ = (lam + 1)⁻¹ • (F_u * F_uᴴ) := by
        simp only [F_u', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          star_trivial, ← sq, hc_sq]
      rw [hff, add_sub_assoc', smul_sub, smul_add, smul_smul, ← add_smul, ← mul_one_add,
        add_comm 1 lam, inv_mul_cancel₀ hlam_pos.ne', one_smul]]
    exact hpsd'.smul (inv_pos.mpr hlam_pos).le
  let F : Matrix (Fin K) (Fin K) ℂ := D.userMatrix * F_u'
  have hsinr_pos (k : Fin K) : 0 < dpcSINR F k := by
    have hk : F k k = (c : ℂ) * (star (D.userVec k) ⬝ᵥ (fun j ↦ F_u j k)) := by
      rw [dotProduct_userVec_col_eq' D F_u k k]; simp [F, F_u', Matrix.mul_smul, Complex.real_smul]
    have hge1 : 1 ≤ ‖star (D.userVec k) ⬝ᵥ (fun j ↦ F_u j k)‖ ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.filter (k < ·)) ↦
        sq_nonneg ‖star (D.userVec k) ⬝ᵥ (fun j ↦ F_u j i)‖, hfeas_u.2.2 k,
        show (1 / (1 : ℝ)) = 1 by norm_num]
    have hFkk : 0 < ‖F k k‖ ^ 2 := by
      rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
      exact mul_pos (sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hlam_pos))) (by linarith)
    rw [dpcSINR_def]; exact div_pos hFkk (by positivity)
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let γ₀ : ℝ := worstSINR (dpcSINR F)
  have hγ₀_pos : 0 < γ₀ := by
    change 0 < worstSINR (dpcSINR F); rw [worstSINR_def, Finset.lt_inf'_iff]
    exact fun k _ ↦ hsinr_pos k
  refine ⟨F, γ₀, hγ₀_pos, (dpcReformPosFeasible_def R_h F _).mpr
    ⟨(D.tbfFFConstraint_iff_exists_reduced F).mpr ⟨F_u', hFu', rfl⟩,
      fun k ↦ ⟨hγ₀_pos, (le_dpcSINR_iff hγ₀_pos).mp ?_⟩⟩⟩
  change worstSINR (dpcSINR F) ≤ dpcSINR F k
  rw [worstSINR_def]; exact Finset.inf'_le (dpcSINR F) (Finset.mem_univ k)

/-- Attainment of `\eqref{eq-balancing-dpc}` and exact bisection equation
`dpcPowerPrimalOpt R_h (fun _ ↦ γStar) = 1`. -/
theorem exists_isGreatest_dpcBalancing {K : ℕ} (hK : 0 < K)
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef)
    (hdiag : ∀ k, (R_h k k).re ≠ 0) :
    ∃ FStar γStar, 0 < γStar ∧ dpcReformPosFeasible R_h FStar (fun _ ↦ γStar) ∧
      IsGreatest {γ : ℝ | ∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)} γStar ∧
      dpcPowerPrimalOpt R_h (fun _ ↦ γStar) = 1 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  obtain ⟨F₀, γ₀, hγ₀_pos, hfeas₀⟩ := exists_pos_dpcReformPosFeasible hK hR_h hdiag
  obtain ⟨-, lam₀, -, hleast₀, hlam₀_pos⟩ :=
    exists_isMinOn_dpcPowerPrimal hR_h (fun _ ↦ hγ₀_pos) hdiag
  have hopt₀ : dpcPowerPrimalOpt R_h (fun _ ↦ γ₀) = lam₀ := by
    rw [dpcPowerPrimalOpt_def, hleast₀.csInf_eq]
  have hbdd : BddAbove {γ : ℝ | ∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)} := by
    refine ⟨γ₀ / lam₀, ?_⟩; rintro γ ⟨F, hfeas⟩
    have hγ_pos : 0 < γ := ((dpcReformPosFeasible_def R_h F _).mp hfeas).2 ⟨0, hK⟩ |>.1
    rcases le_total γ γ₀ with hle | hge
    · have hlam₀_le1 : lam₀ ≤ 1 := by
        rw [← hopt₀]
        exact (exists_dpcReformPosFeasible_iff_dpcPowerPrimalOpt_le_one hR_h hdiag hγ₀_pos).mp
          ⟨F₀, hfeas₀⟩
      exact hle.trans ((le_div_iff₀ (hlam₀_pos hK)).mpr (by nlinarith))
    · have hsc := dpcPowerPrimalOpt_scale_le hR_h hdiag hγ₀_pos hge
      have hle1 : dpcPowerPrimalOpt R_h (fun _ ↦ γ) ≤ 1 :=
        (exists_dpcReformPosFeasible_iff_dpcPowerPrimalOpt_le_one hR_h hdiag hγ_pos).mp
          ⟨F, hfeas⟩
      rw [hopt₀] at hsc
      have hprod : lam₀ ≤ γ₀ / γ := by
        have := mul_le_mul_of_nonneg_left hle1 (div_pos hγ₀_pos hγ_pos).le; linarith
      exact (le_div_iff₀ (hlam₀_pos hK)).mpr (by have := (le_div_iff₀ hγ_pos).mp hprod; linarith)
  let γStar : ℝ := sSup {γ : ℝ | ∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)}
  have hγStar_pos : 0 < γStar := hγ₀_pos.trans_le (le_csSup hbdd ⟨F₀, hfeas₀⟩)
  have hseq : ∀ n : ℕ, ∃ F_n γ_n, γStar - 1 / (n + 1 : ℝ) < γ_n ∧ γ_n ≤ γStar ∧
      0 < γ_n ∧ dpcReformPosFeasible R_h F_n (fun _ ↦ γ_n) := fun n ↦ by
    obtain ⟨γ_n, ⟨F_n, hfn⟩, hgt⟩ := exists_lt_of_lt_csSup
      (s := {γ : ℝ | ∃ F, dpcReformPosFeasible R_h F (fun _ ↦ γ)})
      ⟨γ₀, F₀, hfeas₀⟩ (sub_lt_self γStar (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))
    exact ⟨F_n, γ_n, hgt, le_csSup hbdd ⟨F_n, hfn⟩,
      ((dpcReformPosFeasible_def R_h F_n _).mp hfn).2 ⟨0, hK⟩ |>.1, hfn⟩
  choose Fseq γseq hgt_seq hle_seq hpos_seq hfeas_seq using hseq
  obtain ⟨FStar, hFStar_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_tbfFFConstraint R_h).tendsto_subseq
    fun n ↦ ((dpcReformPosFeasible_def R_h _ _).mp (hfeas_seq n)).1
  have hγ_tend : Filter.Tendsto (γseq ∘ φ) Filter.atTop (nhds γStar) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (φ n + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub h0)
      tendsto_const_nhds (fun n ↦ (hgt_seq (φ n)).le) (fun n ↦ hle_seq (φ n))
  have hStar_feas : dpcReformPosFeasible R_h FStar (fun _ ↦ γStar) := by
    rw [dpcReformPosFeasible_def]
    refine ⟨hFStar_mem, fun k ↦ ⟨hγStar_pos, (le_dpcSINR_iff hγStar_pos).mp ?_⟩⟩
    rw [le_dpcSINR_iff_mul (γ := γStar)]
    have hce (i : Fin K) :
        Filter.Tendsto (fun n ↦ ‖Fseq (φ n) k i‖ ^ 2) Filter.atTop (nhds (‖FStar k i‖ ^ 2)) :=
      (((continuous_id.matrix_elem k i).norm.pow 2).tendsto FStar).comp hφ_tend
    have hsum_t : Filter.Tendsto (fun n ↦ (∑ i ∈ Finset.univ.filter (k < ·),
          ‖Fseq (φ n) k i‖ ^ 2) + 1) Filter.atTop
        (nhds ((∑ i ∈ Finset.univ.filter (k < ·), ‖FStar k i‖ ^ 2) + 1)) :=
      (((continuous_finsetSum _ fun i _ ↦
        (continuous_id.matrix_elem k i).norm.pow 2).add continuous_const).tendsto FStar).comp
          hφ_tend
    exact le_of_tendsto_of_tendsto (hγ_tend.mul hsum_t) (hce k)
      (Filter.Eventually.of_forall fun n ↦ (le_dpcSINR_iff_mul (γ := γseq (φ n))).mp
        ((le_dpcSINR_iff (hpos_seq (φ n))).mpr
          (((dpcReformPosFeasible_def R_h _ _).mp (hfeas_seq (φ n))).2 k).2))
  have hopt_le1 :=
    (exists_dpcReformPosFeasible_iff_dpcPowerPrimalOpt_le_one hR_h hdiag hγStar_pos).mp
      ⟨FStar, hStar_feas⟩
  have hopt_eq1 : dpcPowerPrimalOpt R_h (fun _ ↦ γStar) = 1 := by
    by_contra hne
    obtain ⟨F', lam', ⟨-, hpsd', hsinr'⟩, hleast', hlam'_pos⟩ :=
      exists_isMinOn_dpcPowerPrimal hR_h (fun _ ↦ hγStar_pos) hdiag
    have hlt1 : lam' < 1 := by
      have := lt_of_le_of_ne hopt_le1 hne; rwa [dpcPowerPrimalOpt_def, hleast'.csInf_eq] at this
    have hlam'_pos' : 0 < lam' := hlam'_pos hK
    let F'' : Matrix (Fin K) (Fin K) ℂ := (Real.sqrt lam')⁻¹ • F'
    have hc_sq : ((Real.sqrt lam')⁻¹) ^ 2 = lam'⁻¹ := by rw [inv_pow, Real.sq_sqrt hlam'_pos'.le]
    have hFF'' : tbfFFConstraint R_h F'' := by
      rw [tbfFFConstraint_def, show R_h - F'' * F''ᴴ = lam'⁻¹ • (lam' • R_h - F' * F'ᴴ) by
        simp only [F'', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          star_trivial, ← sq, hc_sq, smul_sub, inv_mul_cancel₀ hlam'_pos'.ne', one_smul]]
      exact hpsd'.smul (inv_pos.mpr hlam'_pos').le
    have hgt_k (k : Fin K) : γStar < dpcSINR F'' k := by
      have hn (i : Fin K) : ‖F'' k i‖ ^ 2 = lam'⁻¹ * ‖F' k i‖ ^ 2 := by
        change ‖((Real.sqrt lam')⁻¹ • F') k i‖ ^ 2 = lam'⁻¹ * ‖F' k i‖ ^ 2
        rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hc_sq]
      have h1lt : (1 : ℝ) < lam'⁻¹ := (one_lt_inv₀ hlam'_pos').mpr hlt1
      have hstrict : (∑ i ∈ Finset.univ.filter (k < ·), ‖F'' k i‖ ^ 2) + 1 <
          (1 / γStar) * ‖F'' k k‖ ^ 2 := by
        simp_rw [hn, ← Finset.mul_sum]
        have hstep := mul_le_mul_of_nonneg_left (hsinr' k) (inv_pos.mpr hlam'_pos').le
        rw [mul_add, mul_one, show lam'⁻¹ * ((1 / γStar) * ‖F' k k‖ ^ 2) =
          (1 / γStar) * (lam'⁻¹ * ‖F' k k‖ ^ 2) by ring] at hstep
        linarith
      rw [dpcSINR_def, lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hstrict hγStar_pos
      rwa [← mul_assoc, mul_one_div_cancel hγStar_pos.ne', one_mul] at hmul
    let γ'' : ℝ := worstSINR (dpcSINR F'')
    have hγ''_gt : γStar < γ'' := by
      change γStar < worstSINR (dpcSINR F'')
      rw [worstSINR_def, Finset.lt_inf'_iff]; exact fun k _ ↦ hgt_k k
    have hfeas'' : dpcReformPosFeasible R_h F'' (fun _ ↦ γ'') := by
      rw [dpcReformPosFeasible_def]
      refine ⟨hFF'', fun k ↦ ⟨hγStar_pos.trans hγ''_gt,
        (le_dpcSINR_iff (hγStar_pos.trans hγ''_gt)).mp ?_⟩⟩
      change worstSINR (dpcSINR F'') ≤ dpcSINR F'' k
      rw [worstSINR_def]; exact Finset.inf'_le (dpcSINR F'') (Finset.mem_univ k)
    linarith [le_csSup hbdd ⟨F'', hfeas''⟩]
  exact ⟨FStar, γStar, hγStar_pos, hStar_feas,
    ⟨⟨FStar, hStar_feas⟩, fun _ h ↦ le_csSup hbdd h⟩, hopt_eq1⟩

/-- End-to-end link to `SignalModel.sSup_dpc_eq_worstSINR`. -/
theorem sSup_dpc_worstSINR_eq_gammaStar {M K : ℕ} [Nonempty (Fin K)]
    (H : Matrix (Fin K) (Fin M) ℂ) {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    (hdiag : ∀ k, (effectiveChannelCov H R_o k k).re ≠ 0) :
    ∃ FStar γStar, 0 < γStar ∧
      dpcReformPosFeasible (effectiveChannelCov H R_o) FStar (fun _ ↦ γStar) ∧
      dpcPowerPrimalOpt (effectiveChannelCov H R_o) (fun _ ↦ γStar) = 1 ∧
      sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
        worstSINR (dpcSINR (H * W_c)) = v} = γStar := by
  have hK : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
  obtain ⟨FStar, γStar, hγStar_pos, hStar_feas, hgreatest, hopt_eq1⟩ :=
    exists_isGreatest_dpcBalancing hK (posSemidef_effectiveChannelCov H hR_o) hdiag
  refine ⟨FStar, γStar, hγStar_pos, hStar_feas, hopt_eq1, ?_⟩
  rw [sSup_dpc_eq_worstSINR H hR_o]
  refine IsGreatest.csSup_eq ⟨⟨FStar, fun _ ↦ γStar, ?_, ?_⟩, ?_⟩
  · rw [dpcReformFeasible_iff_le_dpcSINR]; rw [dpcReformPosFeasible_iff_le_dpcSINR] at hStar_feas
    exact ⟨hStar_feas.1, fun k ↦ ⟨(hStar_feas.2 k).1.le, (hStar_feas.2 k).2⟩⟩
  · rw [worstSINR_def]; exact Finset.inf'_const Finset.univ_nonempty γStar
  · rintro v ⟨F, γv, hfeas, rfl⟩
    rw [dpcReformFeasible_iff_le_dpcSINR] at hfeas
    rcases le_or_gt (worstSINR γv) 0 with hw0 | hw_pos
    · exact hw0.trans hγStar_pos.le
    · refine hgreatest.2 ⟨F, ?_⟩; rw [dpcReformPosFeasible_iff_le_dpcSINR]
      refine ⟨hfeas.1, fun k ↦ ⟨hw_pos, ?_⟩⟩
      have hk : worstSINR γv ≤ γv k := by
        rw [worstSINR_def]; exact Finset.inf'_le γv (Finset.mem_univ k)
      exact hk.trans (hfeas.2 k).2

end ConicAndBisection

end Papers.arxiv_2109_00779

end
