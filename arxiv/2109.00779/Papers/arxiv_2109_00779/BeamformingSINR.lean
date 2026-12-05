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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2109_00779.SignalModel
public import Papers.arxiv_2109_00779.SimplexProjections
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Transmit Beamforming SINR Balancing: Conic Reformulation and Lagrange Duality

This module formalizes Section III-A, Section III-B, and Appendix A of Xiang Liu, Tianyao Huang,
and Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit
Covariance Constraint* (`arXiv:2109.00779v1`), under standard Lean axioms. Gradient computation,
projected gradient optimality, primal recovery, and a `2 × 2` concrete sanity witness are
formalized in the companion module `Papers.arxiv_2109_00779.BeamformingRecovery`.

## Main declarations

* **Conic reformulation (Section III-A)**:
  `Papers.arxiv_2109_00779.tbfP1Feasible`, `Papers.arxiv_2109_00779.tbfP2Feasible`,
  `Papers.arxiv_2109_00779.tbfP3Feasible`,
  `Papers.arxiv_2109_00779.exists_phaseRotated_tbfFFConstraint`,
  `Papers.arxiv_2109_00779.tbfReformFeasible_set_eq_tbfP1Feasible_set`,
  `Papers.arxiv_2109_00779.sSup_tbf_eq_tbfP1`,
  `Papers.arxiv_2109_00779.exists_tbfP1Feasible_iff_exists_tbfP2Feasible`,
  `Papers.arxiv_2109_00779.tbfP2Feasible_lt_one`,
  `Papers.arxiv_2109_00779.exists_tbfP2Feasible_iff_exists_tbfP1Feasible`,
  `Papers.arxiv_2109_00779.isCompact_tbfFFConstraint`,
  `Papers.arxiv_2109_00779.exists_isGreatest_tbfP2Feasible`,
  `Papers.arxiv_2109_00779.exists_isGreatest_tbfP1Feasible`,
  `Papers.arxiv_2109_00779.sSup_tbfP1_eq_tStar_sq_div`,
  `Papers.arxiv_2109_00779.exists_tbfP2Feasible_iff_exists_tbfP3Feasible`,
  `Papers.arxiv_2109_00779.sSup_tbfP2_eq_sSup_tbfP3`.
* **Lagrange dual and Appendix A trace inequality (Section III-B, Appendix A)**:
  `Papers.arxiv_2109_00779.tbfDualMatrix`, `Papers.arxiv_2109_00779.tbfLagrangian`,
  `Papers.arxiv_2109_00779.tbfDualObj`, `Papers.arxiv_2109_00779.tbfReducedFeasibleSet`,
  `Papers.arxiv_2109_00779.tbfLagrangian_eq_of_posSemidef`,
  `Papers.arxiv_2109_00779.tbfDualRangeCondition_iff`,
  `Papers.arxiv_2109_00779.bddAbove_tbfLagrangian_iff`,
  `Papers.arxiv_2109_00779.sSup_tbfLagrangian_eq`,
  `Papers.arxiv_2109_00779.tbfDualObj_eq_nuclear`,
  `Papers.arxiv_2109_00779.tbfDualObj_eq_trace_sqrt_conjTranspose_mul_self`,
  `Papers.arxiv_2109_00779.tbfDualObj_eq_sSup_trace`,
  `Papers.arxiv_2109_00779.tbfDualObj_le_trace_add_quarter_pseudoInv`,
  `Papers.arxiv_2109_00779.tbfDualObj_eq_trace_add_quarter_half_sqrt`,
  `Papers.arxiv_2109_00779.convexOn_tbfDualObj`,
  `Papers.arxiv_2109_00779.continuous_tbfDualObj`,
  `Papers.arxiv_2109_00779.strong_duality_tbfP3_tbfDualObj`,
  `Papers.arxiv_2109_00779.strong_duality_tbf_endToEnd`.

## Source correspondence

Corresponds to `arXiv:2109.00779v1`:

* Section III-A (Eqs. (16)–(18)): `tbfP1Feasible`, `tbfP2Feasible`, `tbfP3Feasible`, phase
  rotation, bijection, attainment, and rank reduction.
* Section III-B (Eq. (20)) and Appendix A (Eqs. (55)–(58)): `tbfDualMatrix`, `tbfLagrangian`,
  `tbfDualObj`, Lagrangian evaluation, range condition, nuclear-norm equivalence, trace inequality,
  and Sion minimax strong duality.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder
open TauCeti.UnitarilyInvariantSeminorm

namespace Papers.arxiv_2109_00779

/-! ### 1. Conic Reformulation of Transmit Beamforming SINR Balancing -/

section ConicReformulation

/-- Feasible `(F, γ)` predicate for the SINR-balancing SOCP formulation with `γ ≥ 0`,
`R_h - F * Fᴴ ⪰ 0`, and `√(γ / (1 + γ)) * s_k ≤ ‖F k k‖` for all `k`. -/
def tbfP1Feasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : ℝ) : Prop :=
  tbfFFConstraint R_h F ∧ 0 ≤ γ ∧
    ∀ k : Fin K, Real.sqrt (γ / (1 + γ)) * totalRxPlusNoiseStd R_h k ≤ ‖F k k‖

/-- Definitional expansion of `tbfP1Feasible`. -/
theorem tbfP1Feasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : ℝ) :
    tbfP1Feasible R_h F γ ↔
      tbfFFConstraint R_h F ∧ 0 ≤ γ ∧
        ∀ k : Fin K, Real.sqrt (γ / (1 + γ)) * totalRxPlusNoiseStd R_h k ≤ ‖F k k‖ := by
  rw [tbfP1Feasible]

/-- Feasible `(F, t)` predicate for the linear-conic formulation with `R_h - F * Fᴴ ⪰ 0` and
`t * s_k ≤ (F k k).re` for all `k`. -/
def tbfP2Feasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (t : ℝ) : Prop :=
  tbfFFConstraint R_h F ∧ ∀ k : Fin K, t * totalRxPlusNoiseStd R_h k ≤ (F k k).re

/-- Definitional expansion of `tbfP2Feasible`. -/
theorem tbfP2Feasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (t : ℝ) :
    tbfP2Feasible R_h F t ↔
      tbfFFConstraint R_h F ∧ ∀ k : Fin K, t * totalRxPlusNoiseStd R_h k ≤ (F k k).re := by
  rw [tbfP2Feasible]

/-- Feasible `(F_u, t)` predicate for the rank-reduced conic formulation with
`I_r - F_u * F_uᴴ ⪰ 0` and `t * s_k ≤ (u_kᴴ * f_k).re` for all `k`. -/
def tbfP3Feasible {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (t : ℝ) : Prop :=
  (1 - F_u * F_uᴴ).PosSemidef ∧ ∀ k : Fin K, t * s k ≤ (star (u k) ⬝ᵥ F_u.col k).re

/-- Definitional expansion of `tbfP3Feasible`. -/
theorem tbfP3Feasible_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (t : ℝ) :
    tbfP3Feasible u s F_u t ↔
      (1 - F_u * F_uᴴ).PosSemidef ∧ ∀ k : Fin K, t * s k ≤ (star (u k) ⬝ᵥ F_u.col k).re := by
  rw [tbfP3Feasible]

private def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma unitPhase_mul_conj (z : ℂ) : unitPhase z * star (unitPhase z) = 1 := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [unitPhase, hz, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    rw [div_mul_div_comm, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, div_self (mul_ne_zero hn hn)]

private lemma mul_unitPhase_eq_norm (z : ℂ) : z * unitPhase z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [unitPhase, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [unitPhase, hz, ↓reduceIte, Complex.star_def]
    rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ hn]

/-- Columnwise unit-modulus phase rotation aligning all diagonal entries `F' k k` onto the
nonnegative real axis `(‖F k k‖ : ℂ)` while preserving `F' * F'ᴴ = F * Fᴴ` and
`tbfFFConstraint R_h F'`. -/
theorem exists_phaseRotated_tbfFFConstraint {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (F : Matrix (Fin K) (Fin K) ℂ) (hFF : tbfFFConstraint R_h F) :
    ∃ F' : Matrix (Fin K) (Fin K) ℂ,
      tbfFFConstraint R_h F' ∧ F' * F'ᴴ = F * Fᴴ ∧
        ∀ k : Fin K, (F' k k).re = ‖F k k‖ ∧ (F' k k).im = 0 := by
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun k ↦ unitPhase (F k k)
  let F' : Matrix (Fin K) (Fin K) ℂ := F * D
  have hDD : D * Dᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    exact unitPhase_mul_conj (F k k)
  have hFF' : F' * F'ᴴ = F * Fᴴ := by
    calc F' * F'ᴴ = F * (D * Dᴴ) * Fᴴ := by
          simp only [F', Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = F * Fᴴ := by rw [hDD, Matrix.mul_one]
  refine ⟨F', ?_, hFF', fun k ↦ ?_⟩
  · simpa only [tbfFFConstraint_def, hFF'] using hFF
  · have hk : F' k k = (‖F k k‖ : ℂ) := by
      dsimp only [F', D]
      rw [Matrix.mul_diagonal]
      exact mul_unitPhase_eq_norm (F k k)
    rw [hk]
    exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩

private lemma sqrt_div_one_add_monotoneOn :
    MonotoneOn (fun γ : ℝ ↦ Real.sqrt (γ / (1 + γ))) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ ha1 hb1]
  nlinarith

private lemma posSemidef_of_tbfFFConstraint {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    (hFF : tbfFFConstraint R_h F) : R_h.PosSemidef := by
  have hF : (F * Fᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Fᴴ
  rw [tbfFFConstraint_def] at hFF
  simpa only [sub_add_cancel] using hFF.add hF

/-- Exact set equality between the `worstSINR` objective image under `tbfReformFeasible` and the
feasible scalar `γ`-set of `tbfP1Feasible`. -/
theorem tbfReformFeasible_set_eq_tbfP1Feasible_set {K : ℕ} [Nonempty (Fin K)]
    (R_h : Matrix (Fin K) (Fin K) ℂ) :
    {v : ℝ | ∃ F γ, tbfReformFeasible R_h F γ ∧ worstSINR γ = v} =
      {γ : ℝ | ∃ F, tbfP1Feasible R_h F γ} := by
  ext γ
  constructor
  · rintro ⟨F, γv, hfeas, rfl⟩
    rw [tbfReformFeasible_def] at hfeas
    rcases hfeas with ⟨hFF, hγv⟩
    have hR_h : R_h.PosSemidef := posSemidef_of_tbfFFConstraint hFF
    have hw_nn : 0 ≤ worstSINR γv := by
      rw [worstSINR_def, Finset.le_inf'_iff]
      intro k _
      exact (hγv k).1
    refine ⟨F, hFF, hw_nn, fun k ↦ ?_⟩
    have hs_nn : 0 ≤ totalRxPlusNoiseStd R_h k := (totalRxPlusNoiseStd_pos hR_h k).le
    have hle_k : worstSINR γv ≤ γv k := by
      rw [worstSINR_def]
      exact Finset.inf'_le γv (Finset.mem_univ k)
    have hmono := sqrt_div_one_add_monotoneOn hw_nn (hγv k).1 hle_k
    exact (mul_le_mul_of_nonneg_right hmono hs_nn).trans (hγv k).2
  · rintro ⟨F, hFF, hγ0, hk⟩
    refine ⟨F, fun _ ↦ γ, ?_, ?_⟩
    · rw [tbfReformFeasible_def]
      exact ⟨hFF, fun k ↦ ⟨hγ0, hk k⟩⟩
    · rw [worstSINR_def]
      exact Finset.inf'_const Finset.univ_nonempty γ

/-- Supremum equivalence between the original transmit beamforming worst-SINR problem and the
SOCP formulation `tbfP1Feasible`. -/
theorem sSup_tbf_eq_tbfP1 {M K : ℕ} [Nonempty (Fin K)] (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
        worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} =
      sSup {γ : ℝ | ∃ F, tbfP1Feasible (effectiveChannelCov H R_o) F γ} := by
  rw [sSup_tbf_eq_worstSINR H hR_o,
    tbfReformFeasible_set_eq_tbfP1Feasible_set (effectiveChannelCov H R_o)]

private lemma sq_div_one_sub_sq_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ t ^ 2 / (1 - t ^ 2) := by
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  exact div_nonneg (sq_nonneg t) hden.le

private lemma sqrt_div_one_add_sq_div_one_sub_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.sqrt ((t ^ 2 / (1 - t ^ 2)) / (1 + t ^ 2 / (1 - t ^ 2))) = t := by
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  have hfrac : (t ^ 2 / (1 - t ^ 2)) / (1 + t ^ 2 / (1 - t ^ 2)) = t ^ 2 := by
    field_simp [hden.ne']
    ring
  rw [hfrac, Real.sqrt_sq ht0]

private lemma sq_sqrt_div_one_add_div_one_sub {γ : ℝ} (hγ : 0 ≤ γ) :
    (Real.sqrt (γ / (1 + γ))) ^ 2 / (1 - (Real.sqrt (γ / (1 + γ))) ^ 2) = γ := by
  have h1 : 0 < 1 + γ := by linarith
  have hfrac : 0 ≤ γ / (1 + γ) := div_nonneg hγ h1.le
  rw [Real.sq_sqrt hfrac]
  field_simp [h1.ne']
  ring

private lemma strictMonoOn_sq_div_one_sub_sq :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 / (1 - t ^ 2)) (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hda : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hdb : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  rw [div_lt_div_iff₀ hda hdb]
  have hsq : a ^ 2 < b ^ 2 := by nlinarith [ha.1, hb.1]
  nlinarith

/-- Equivalence of feasibility between `tbfP1Feasible` at `γ ≥ 0` and `tbfP2Feasible` at
`t = √(γ / (1 + γ))`. -/
theorem exists_tbfP1Feasible_iff_exists_tbfP2Feasible {K : ℕ}
    {R_h : Matrix (Fin K) (Fin K) ℂ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ F, tbfP1Feasible R_h F γ) ↔
      ∃ F, tbfP2Feasible R_h F (Real.sqrt (γ / (1 + γ))) := by
  constructor
  · rintro ⟨F, hFF, -, hnorm⟩
    obtain ⟨F', hFF', -, hdiag⟩ := exists_phaseRotated_tbfFFConstraint F hFF
    refine ⟨F', hFF', fun k ↦ ?_⟩
    rw [(hdiag k).1]
    exact hnorm k
  · rintro ⟨F, hFF, hre⟩
    refine ⟨F, hFF, hγ, fun k ↦ ?_⟩
    exact (hre k).trans (Complex.re_le_norm (F k k))

/-- Boundedness `t < 1` of any feasible `(F, t)` in `tbfP2Feasible` when `0 < K`. -/
theorem tbfP2Feasible_lt_one {K : ℕ} [Nonempty (Fin K)]
    {R_h F : Matrix (Fin K) (Fin K) ℂ} {t : ℝ} (hfeas : tbfP2Feasible R_h F t) : t < 1 := by
  rcases hfeas with ⟨hFF, hre⟩
  let k0 : Fin K := Classical.arbitrary (Fin K)
  have hFF' : (R_h - F * Fᴴ).PosSemidef := (tbfFFConstraint_def R_h F).mp hFF
  have hden := one_le_totalRxPlusNoiseStd_sq_sub_diag_sq hFF' k0
  have hR_h : R_h.PosSemidef := posSemidef_of_tbfFFConstraint hFF
  have hs_pos : 0 < totalRxPlusNoiseStd R_h k0 := totalRxPlusNoiseStd_pos hR_h k0
  have hFkk_lt : ‖F k0 k0‖ < totalRxPlusNoiseStd R_h k0 :=
    lt_of_pow_lt_pow_left₀ 2 hs_pos.le (by linarith)
  have hre_lt : (F k0 k0).re < totalRxPlusNoiseStd R_h k0 :=
    (Complex.re_le_norm (F k0 k0)).trans_lt hFkk_lt
  have hmul : t * totalRxPlusNoiseStd R_h k0 < 1 * totalRxPlusNoiseStd R_h k0 := by
    linarith [hre k0]
  exact (mul_lt_mul_iff_left₀ hs_pos).mp hmul

/-- Equivalence of feasibility between `tbfP2Feasible` at `t ≥ 0` and `t < 1` together with
`tbfP1Feasible` at `γ = t ^ 2 / (1 - t ^ 2)` (when `0 < K`). -/
theorem exists_tbfP2Feasible_iff_exists_tbfP1Feasible {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} {t : ℝ} (ht0 : 0 ≤ t) :
    (∃ F, tbfP2Feasible R_h F t) ↔
      t < 1 ∧ ∃ F, tbfP1Feasible R_h F (t ^ 2 / (1 - t ^ 2)) := by
  constructor
  · intro hex
    obtain ⟨F, hFF, hre⟩ := hex
    have hlt1 : t < 1 := tbfP2Feasible_lt_one ⟨hFF, hre⟩
    refine ⟨hlt1, F, hFF, sq_div_one_sub_sq_nonneg ht0 hlt1, fun k ↦ ?_⟩
    rw [sqrt_div_one_add_sq_div_one_sub_sq ht0 hlt1]
    exact (hre k).trans (Complex.re_le_norm (F k k))
  · rintro ⟨hlt1, F, hFF, -, hnorm⟩
    obtain ⟨F', hFF', -, hdiag⟩ := exists_phaseRotated_tbfFFConstraint F hFF
    refine ⟨F', hFF', fun k ↦ ?_⟩
    rw [(hdiag k).1]
    simpa only [sqrt_div_one_add_sq_div_one_sub_sq ht0 hlt1] using hnorm k

private lemma mul_conjTranspose_diag_re_eq_sum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (k : Fin p) : ((A * Aᴴ) k k).re = ∑ i : Fin q, ‖A k i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma isClosed_posSemidef_complex (r : ℕ) :
    IsClosed {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} := by
  have heq : {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} =
      {Y : Matrix (Fin r) (Fin r) ℂ | Yᴴ = Y} ∩
        ⋂ v : Fin r → ℂ, {Y : Matrix (Fin r) (Fin r) ℂ |
          0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re ∧ 0 = (star v ⬝ᵥ (Y *ᵥ v)).im} := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Complex.nonneg_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_eq continuous_star continuous_id)
    (isClosed_iInter fun v ↦ ?_)
  have hentry (i j : Fin r) : Continuous (fun Y : Matrix (Fin r) (Fin r) ℂ ↦ Y i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hcont : Continuous fun Y : Matrix (Fin r) (Fin r) ℂ ↦ star v ⬝ᵥ (Y *ᵥ v) := by
    rw [show (fun Y : Matrix (Fin r) (Fin r) ℂ ↦ star v ⬝ᵥ (Y *ᵥ v)) =
        fun Y : Matrix (Fin r) (Fin r) ℂ ↦ ∑ i, star v i * ∑ j, Y i j * v j from rfl]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (hentry i j).mul continuous_const)
  exact IsClosed.inter (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
    (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))

/-- Compactness of the precoder constraint set `{F | tbfFFConstraint R_h F}`. -/
theorem isCompact_tbfFFConstraint {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) :
    IsCompact {F : Matrix (Fin K) (Fin K) ℂ | tbfFFConstraint R_h F} := by
  let box : Set (Matrix (Fin K) (Fin K) ℂ) :=
    Set.univ.pi fun k ↦ Set.univ.pi fun _ ↦
      Metric.closedBall (0 : ℂ) (Real.sqrt (max ((R_h k k).re) 0))
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
  have hclosed : IsClosed {F : Matrix (Fin K) (Fin K) ℂ | tbfFFConstraint R_h F} := by
    have hcont : Continuous fun F : Matrix (Fin K) (Fin K) ℂ ↦ R_h - F * Fᴴ :=
      continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
    have hpre : {F : Matrix (Fin K) (Fin K) ℂ | tbfFFConstraint R_h F} =
        (fun F : Matrix (Fin K) (Fin K) ℂ ↦ R_h - F * Fᴴ) ⁻¹'
          {Y : Matrix (Fin K) (Fin K) ℂ | Y.PosSemidef} := by
      ext F
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, tbfFFConstraint_def]
    rw [hpre]
    exact (isClosed_posSemidef_complex K).preimage hcont
  refine hbox.of_isClosed_subset hclosed fun F hFF k _ j _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : 0 ≤ ((R_h - F * Fᴴ) k k).re :=
    (RCLike.nonneg_iff.mp ((tbfFFConstraint_def R_h F).mp hFF).diag_nonneg).1
  rw [Matrix.sub_apply, Complex.sub_re, mul_conjTranspose_diag_re_eq_sum] at hre
  have hsq : ‖F k j‖ ^ 2 ≤ max ((R_h k k).re) 0 := by
    have hle : ‖F k j‖ ^ 2 ≤ ∑ i : Fin K, ‖F k i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖F k i‖) (Finset.mem_univ j)
    linarith [le_max_left ((R_h k k).re) 0]
  exact Real.le_sqrt_of_sq_le hsq

/-- Attainment and bounds `0 ≤ tStar < 1` for the linear-conic problem `tbfP2Feasible` when
`0 < K` and `R_h.PosSemidef`. -/
theorem exists_isGreatest_tbfP2Feasible {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef) :
    ∃ FStar tStar, tbfP2Feasible R_h FStar tStar ∧ 0 ≤ tStar ∧ tStar < 1 ∧
      IsGreatest {t : ℝ | ∃ F, tbfP2Feasible R_h F t} tStar := by
  let S : Set (Matrix (Fin K) (Fin K) ℂ × ℝ) :=
    {p | tbfP2Feasible R_h p.1 p.2 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : Matrix (Fin K) (Fin K) ℂ × ℝ | tbfFFConstraint R_h p.1} := by
      have hcont : Continuous fun p : Matrix (Fin K) (Fin K) ℂ × ℝ ↦ R_h - p.1 * p.1ᴴ :=
        continuous_const.sub (continuous_fst.matrix_mul continuous_fst.matrix_conjTranspose)
      have hpre : {p : Matrix (Fin K) (Fin K) ℂ × ℝ | tbfFFConstraint R_h p.1} =
          (fun p : Matrix (Fin K) (Fin K) ℂ × ℝ ↦ R_h - p.1 * p.1ᴴ) ⁻¹'
            {Y : Matrix (Fin K) (Fin K) ℂ | Y.PosSemidef} := by
        ext p
        rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, tbfFFConstraint_def]
      rw [hpre]
      exact (isClosed_posSemidef_complex K).preimage hcont
    have h2 : IsClosed {p : Matrix (Fin K) (Fin K) ℂ × ℝ |
        ∀ k : Fin K, p.2 * totalRxPlusNoiseStd R_h k ≤ (p.1 k k).re} := by
      rw [show {p : Matrix (Fin K) (Fin K) ℂ × ℝ |
          ∀ k : Fin K, p.2 * totalRxPlusNoiseStd R_h k ≤ (p.1 k k).re} =
          ⋂ k : Fin K, {p | p.2 * totalRxPlusNoiseStd R_h k ≤ (p.1 k k).re} by ext; simp]
      refine isClosed_iInter fun k ↦ isClosed_le (continuous_snd.mul continuous_const) ?_
      exact Complex.continuous_re.comp ((continuous_apply k).comp
        ((continuous_apply k).comp continuous_fst))
    have h3 : IsClosed {p : Matrix (Fin K) (Fin K) ℂ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage continuous_snd
    simpa only [S, tbfP2Feasible_def, Set.ofPred_and] using (h1.inter h2).inter h3
  have hS_comp : IsCompact S :=
    ((isCompact_tbfFFConstraint R_h).prod isCompact_Icc).of_isClosed_subset hS_closed
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
  have h0_mem : ((0 : Matrix (Fin K) (Fin K) ℂ), (0 : ℝ)) ∈ S := by
    refine ⟨⟨?_, fun k ↦ by simp⟩, ⟨le_rfl, zero_le_one⟩⟩
    simpa only [tbfFFConstraint_def, Matrix.zero_mul, sub_zero] using hR_h
  obtain ⟨⟨FStar, tStar⟩, hmem, hmax⟩ :=
    hS_comp.exists_isMaxOn ⟨_, h0_mem⟩ continuous_snd.continuousOn
  have ht0 : 0 ≤ tStar := hmem.2.1
  have ht1 : tStar < 1 := tbfP2Feasible_lt_one hmem.1
  refine ⟨FStar, tStar, hmem.1, ht0, ht1, ⟨FStar, hmem.1⟩, ?_⟩
  rintro t ⟨F, ht⟩
  rcases le_total t 0 with ht_le | ht_ge
  · exact ht_le.trans ht0
  · have ht_lt1 : t < 1 := tbfP2Feasible_lt_one ht
    have hmem_t : (F, t) ∈ S := ⟨ht, ⟨ht_ge, ht_lt1.le⟩⟩
    exact hmax hmem_t

private lemma isGreatest_tbfP1Feasible_of_isGreatest_tbfP2Feasible {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} {tStar : ℝ} (ht0 : 0 ≤ tStar) (ht1 : tStar < 1)
    (hgreatest : IsGreatest {t : ℝ | ∃ F, tbfP2Feasible R_h F t} tStar) :
    IsGreatest {γ : ℝ | ∃ F, tbfP1Feasible R_h F γ} (tStar ^ 2 / (1 - tStar ^ 2)) := by
  refine ⟨(exists_tbfP2Feasible_iff_exists_tbfP1Feasible ht0).mp hgreatest.1 |>.2, ?_⟩
  rintro γ ⟨F, hFF, hγ0, hk⟩
  let t := Real.sqrt (γ / (1 + γ))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_lt1 : t < 1 := by
    have h1 : 0 < 1 + γ := by linarith
    have hlt : γ / (1 + γ) < 1 := (div_lt_one h1).mpr (by linarith)
    exact (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hlt)
  have ht_feas : ∃ F', tbfP2Feasible R_h F' t :=
    (exists_tbfP1Feasible_iff_exists_tbfP2Feasible hγ0).mp ⟨F, hFF, hγ0, hk⟩
  have ht_le : t ≤ tStar := hgreatest.2 ht_feas
  calc γ = t ^ 2 / (1 - t ^ 2) := (sq_sqrt_div_one_add_div_one_sub hγ0).symm
    _ ≤ tStar ^ 2 / (1 - tStar ^ 2) :=
      strictMonoOn_sq_div_one_sub_sq.monotoneOn ⟨ht_nonneg, ht_lt1⟩ ⟨ht0, ht1⟩ ht_le

/-- Exact optimal-value relation
`sSup {γ | ∃ F, tbfP1Feasible R_h F γ} = tStar ^ 2 / (1 - tStar ^ 2)` when `0 < K` and
`R_h.PosSemidef`. -/
theorem sSup_tbfP1_eq_tStar_sq_div {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef) :
    let tStar := sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t}
    0 ≤ tStar ∧ tStar < 1 ∧
      sSup {γ : ℝ | ∃ F, tbfP1Feasible R_h F γ} = tStar ^ 2 / (1 - tStar ^ 2) := by
  obtain ⟨FStar, tStar, hfeas, ht0, ht1, hgreatest⟩ := exists_isGreatest_tbfP2Feasible hR_h
  have ht_eq : sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} = tStar := hgreatest.csSup_eq
  have hP1_greatest := isGreatest_tbfP1Feasible_of_isGreatest_tbfP2Feasible ht0 ht1 hgreatest
  change 0 ≤ sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} ∧
      sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} < 1 ∧
      sSup {γ : ℝ | ∃ F, tbfP1Feasible R_h F γ} =
        sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} ^ 2 /
          (1 - sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} ^ 2)
  rw [ht_eq, hP1_greatest.csSup_eq]
  exact ⟨ht0, ht1, rfl⟩

/-- Attainment of `tbfP1Feasible` when `0 < K` and `R_h.PosSemidef`. -/
theorem exists_isGreatest_tbfP1Feasible {K : ℕ} [Nonempty (Fin K)]
    {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosSemidef) :
    ∃ FStar γStar, tbfP1Feasible R_h FStar γStar ∧
      IsGreatest {γ : ℝ | ∃ F, tbfP1Feasible R_h F γ} γStar := by
  obtain ⟨FStar, tStar, hfeas, ht0, ht1, hgreatest⟩ := exists_isGreatest_tbfP2Feasible hR_h
  have hP1_greatest := isGreatest_tbfP1Feasible_of_isGreatest_tbfP2Feasible ht0 ht1 hgreatest
  obtain ⟨F₁, hF₁⟩ := hP1_greatest.1
  exact ⟨F₁, tStar ^ 2 / (1 - tStar ^ 2), hF₁, hP1_greatest⟩

/-- Diagonal entry `(D.userMatrix * F_u) k k` equals `star (D.userVec k) ⬝ᵥ F_u.col k`. -/
lemma dotProduct_userVec_col_eq {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (F_u : Matrix (Fin D.r) (Fin K) ℂ) (k : Fin K) :
    star (D.userVec k) ⬝ᵥ F_u.col k = (D.userMatrix * F_u) k k := by
  simp only [dotProduct, Pi.star_apply, D.userVec_def, star_star, Matrix.col_apply,
    Matrix.mul_apply]

/-- Rank-reduced equivalence between `tbfP2Feasible` and `tbfP3Feasible` via
`D : SpectralDecomposition R_h` (valid for all `K` and `D.r`, including `D.r = 0`). -/
theorem exists_tbfP2Feasible_iff_exists_tbfP3Feasible {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (t : ℝ) :
    (∃ F, tbfP2Feasible R_h F t) ↔
      ∃ F_u, tbfP3Feasible D.userVec (totalRxPlusNoiseStd R_h) F_u t := by
  constructor
  · rintro ⟨F, hFF, hre⟩
    obtain ⟨F_u, hFu, rfl⟩ := (D.tbfFFConstraint_iff_exists_reduced F).mp hFF
    refine ⟨F_u, hFu, fun k ↦ ?_⟩
    rw [dotProduct_userVec_col_eq]
    exact hre k
  · rintro ⟨F_u, hFu, hre⟩
    refine ⟨D.userMatrix * F_u, (D.tbfFFConstraint_iff_exists_reduced _).mpr ⟨F_u, hFu, rfl⟩,
      fun k ↦ ?_⟩
    rw [← dotProduct_userVec_col_eq]
    exact hre k

/-- Supremum equality between `tbfP2Feasible` and `tbfP3Feasible`. -/
theorem sSup_tbfP2_eq_sSup_tbfP3 {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) :
    sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} =
      sSup {t : ℝ | ∃ F_u, tbfP3Feasible D.userVec (totalRxPlusNoiseStd R_h) F_u t} := by
  congr 1
  ext t
  exact exists_tbfP2Feasible_iff_exists_tbfP3Feasible D t

end ConicReformulation

/-! ### 2. Lagrange Dual, Appendix A Trace Inequality, and Strong Duality -/

section LagrangeDualAndMinimax

/-- Dual matrix `D = [d_0 u_0, ..., d_{K-1} u_{K-1}] : Matrix (Fin r) (Fin K) ℂ`. -/
def tbfDualMatrix {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    Matrix (Fin r) (Fin K) ℂ :=
  Matrix.of fun j k ↦ (d k : ℂ) * u k j

/-- Definitional expansion of `tbfDualMatrix`. -/
theorem tbfDualMatrix_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    tbfDualMatrix u d = Matrix.of fun j k ↦ (d k : ℂ) * u k j := by
  rw [tbfDualMatrix]

@[simp, grind =]
theorem tbfDualMatrix_apply {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ)
    (j : Fin r) (k : Fin K) :
    tbfDualMatrix u d j k = (d k : ℂ) * u k j := by
  rw [tbfDualMatrix_def, Matrix.of_apply]

/-- The `k`-th column of `tbfDualMatrix u d` is `(d k : ℂ) • u k`. -/
theorem tbfDualMatrix_col {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) (k : Fin K) :
    (tbfDualMatrix u d).col k = (d k : ℂ) • u k := by
  ext j
  simp only [Matrix.col_apply, tbfDualMatrix_apply, Pi.smul_apply, smul_eq_mul]

/-- Lagrangian of the rank-reduced conic SINR-balancing problem:
`t + Re tr(Y (I_r - F_u F_uᴴ)) + ∑ k, d k * (Re(u_kᴴ f_k) - t * s_k)`. -/
def tbfLagrangian {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (t : ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) : ℝ :=
  t + (Y * (1 - F_u * F_uᴴ)).trace.re +
    ∑ k : Fin K, d k * ((star (u k) ⬝ᵥ F_u.col k).re - t * s k)

/-- Definitional expansion of `tbfLagrangian`. -/
theorem tbfLagrangian_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (t : ℝ)
    (Y : Matrix (Fin r) (Fin r) ℂ) (d : Fin K → ℝ) :
    tbfLagrangian u s F_u t Y d =
      t + (Y * (1 - F_u * F_uᴴ)).trace.re +
        ∑ k : Fin K, d k * ((star (u k) ⬝ᵥ F_u.col k).re - t * s k) := by
  rw [tbfLagrangian]

/-- Dual objective `h(d) = Re tr((D(d) D(d)ᴴ)^{1/2})`. -/
def tbfDualObj {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) : ℝ :=
  let D := tbfDualMatrix u d
  (CFC.sqrt (D * Dᴴ)).trace.re

/-- Definitional expansion of `tbfDualObj`. -/
theorem tbfDualObj_def {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    tbfDualObj u d = (CFC.sqrt (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ)).trace.re := by
  rw [tbfDualObj]

/-- Real trace expansion `Re tr((tbfDualMatrix u d)ᴴ * F_u) = ∑ k, d k * Re(u_kᴴ f_k)`. -/
lemma trace_conjTranspose_tbfDualMatrix_mul {K r : ℕ} (u : Fin K → Fin r → ℂ)
    (d : Fin K → ℝ) (F_u : Matrix (Fin r) (Fin K) ℂ) :
    ((tbfDualMatrix u d)ᴴ * F_u).trace.re =
      ∑ k : Fin K, d k * (star (u k) ⬝ᵥ F_u.col k).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    tbfDualMatrix_apply, Complex.re_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (∑ j : Fin r, (starRingEnd ℂ) (u k j) * (d k : ℂ) * F_u j k) =
      (d k : ℂ) * (star (u k) ⬝ᵥ F_u.col k) := by
    simp only [dotProduct, Pi.star_apply, Matrix.col_apply, Finset.mul_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← Complex.re_sum, hsum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private lemma posSemidef_mul_trace_re_nonneg {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let S := CFC.sqrt A
  have hS_herm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcyc : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [hS_herm, ← hSS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B), Matrix.mul_assoc]
  rw [hcyc]
  have hpsd : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1

/-- Completing-the-square identity for the Lagrangian `tbfLagrangian` when `Y.PosSemidef` and
`(1 - Y * Y⁺) * D = 0`. -/
theorem tbfLagrangian_eq_of_posSemidef {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    (F_u : Matrix (Fin r) (Fin K) ℂ) (t : ℝ) {Y : Matrix (Fin r) (Fin r) ℂ}
    (d : Fin K → ℝ) (hY : Y.PosSemidef)
    (hrange : (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0) :
    let D := tbfDualMatrix u d
    let F₀ := (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D)
    tbfLagrangian u s F_u t Y d =
      (1 - ∑ k : Fin K, s k * d k) * t +
        (Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ))).trace.re -
          ((F_u - F₀)ᴴ * Y * (F_u - F₀)).trace.re := by
  intro D F₀
  have hY_herm : Yᴴ = Y := hY.isHermitian.eq
  have hYYpD : Y * Y.hermitianPseudoInverse * D = D := by
    have hsub : D - Y * Y.hermitianPseudoInverse * D = 0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hrange
    exact (sub_eq_zero.mp hsub).symm
  have hYF₀ : Y * F₀ = (1 / 2 : ℂ) • D := by
    ext i j
    simp only [F₀, Matrix.mul_smul, ← Matrix.mul_assoc, hYYpD, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul]
    norm_num
  have hF₀Y : F₀ᴴ * Y = (1 / 2 : ℂ) • Dᴴ := by
    calc F₀ᴴ * Y = (Yᴴ * F₀)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (Y * F₀)ᴴ := by rw [hY_herm]
      _ = ((1 / 2 : ℂ) • D)ᴴ := by rw [hYF₀]
      _ = (1 / 2 : ℂ) • Dᴴ := by rw [Matrix.conjTranspose_smul]; simp
  have hquad_exp : ((F_u - F₀)ᴴ * Y * (F_u - F₀)).trace.re =
      (F_uᴴ * Y * F_u).trace.re - (Dᴴ * F_u).trace.re +
        ((1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ))).trace.re := by
    have hmat : (F_u - F₀)ᴴ * Y * (F_u - F₀) =
        F_uᴴ * Y * F_u - (F₀ᴴ * Y * F_u + F_uᴴ * Y * F₀) + F₀ᴴ * Y * F₀ := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.sub_mul]
      abel
    have hcross : ((F₀ᴴ * Y * F_u + F_uᴴ * Y * F₀).trace).re = (Dᴴ * F_u).trace.re := by
      have h1 : F₀ᴴ * Y * F_u = (1 / 2 : ℂ) • (Dᴴ * F_u) := by rw [hF₀Y, Matrix.smul_mul]
      have h2 : F_uᴴ * Y * F₀ = (1 / 2 : ℂ) • (Dᴴ * F_u)ᴴ := by
        rw [Matrix.mul_assoc, hYF₀, Matrix.mul_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [Matrix.trace_add, h1, h2, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_conjTranspose, smul_eq_mul, smul_eq_mul, Complex.add_re]
      simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
        Complex.one_im, zero_div, zero_mul, sub_zero, Complex.star_def, Complex.conj_re]
      ring
    have hconst : (F₀ᴴ * Y * F₀).trace =
        ((1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ))).trace := by
      have hF₀F₀ : F₀ᴴ * Y * F₀ = (1 / 4 : ℂ) • (Dᴴ * Y.hermitianPseudoInverse * D) := by
        rw [hF₀Y]
        ext i j
        simp only [F₀, Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul, Matrix.smul_apply,
          smul_eq_mul, ← Matrix.mul_assoc]
        push_cast
        ring
      rw [hF₀F₀, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc]
    rw [hmat, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, hcross, hconst]
  have hYFu : (Y * (1 - F_u * F_uᴴ)).trace.re = Y.trace.re - (F_uᴴ * Y * F_u).trace.re := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
      show (Y * (F_u * F_uᴴ)).trace = (F_uᴴ * Y * F_u).trace by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]]
  have hsum : (∑ k : Fin K, d k * ((star (u k) ⬝ᵥ F_u.col k).re - t * s k)) =
      (Dᴴ * F_u).trace.re - (∑ k : Fin K, s k * d k) * t := by
    have hsplit : (∑ k : Fin K, d k * ((star (u k) ⬝ᵥ F_u.col k).re - t * s k)) =
        (∑ k : Fin K, d k * (star (u k) ⬝ᵥ F_u.col k).re) -
          (∑ k : Fin K, s k * d k) * t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, trace_conjTranspose_tbfDualMatrix_mul]
  rw [tbfLagrangian_def, hYFu, hsum, Matrix.trace_add, Complex.add_re]
  linarith

/-- Column-space equivalence for the dual range condition `(1 - Y * Y⁺) * D = 0` when
`Y.PosSemidef`: each scaled vector `d_k u_k` lies in the range of `Y.mulVec`. -/
theorem tbfDualRangeCondition_iff {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef) :
    (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0 ↔
      ∀ k : Fin K, (d k : ℂ) • u k ∈ Set.range Y.mulVec := by
  classical
  constructor
  · intro h k
    refine ⟨(Y.hermitianPseudoInverse * tbfDualMatrix u d).col k, ?_⟩
    have hsub : tbfDualMatrix u d - Y * Y.hermitianPseudoInverse * tbfDualMatrix u d = 0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using h
    have heq : Y * (Y.hermitianPseudoInverse * tbfDualMatrix u d) = tbfDualMatrix u d := by
      rw [← Matrix.mul_assoc, (sub_eq_zero.mp hsub).symm]
    rw [← tbfDualMatrix_col u d k]
    conv_rhs => rw [← heq]
    ext j
    simp [Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply, dotProduct]
  · intro hcol
    choose v hv using hcol
    let V : Matrix (Fin r) (Fin K) ℂ := Matrix.of fun j k ↦ v k j
    have hYV : Y * V = tbfDualMatrix u d := by
      ext j k
      rw [show tbfDualMatrix u d j k = (tbfDualMatrix u d).col k j from rfl,
        tbfDualMatrix_col, ← hv k]
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← hYV, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_hermitianPseudoInverse_mul hY.isHermitian, sub_self, Matrix.zero_mul]

/-- Necessary and sufficient dual-feasibility conditions for boundedness above of `tbfLagrangian`
over `(F_u, t)` when `Y.PosSemidef`. -/
theorem bddAbove_tbfLagrangian_iff {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef) (d : Fin K → ℝ) :
    BddAbove (Set.range fun p : Matrix (Fin r) (Fin K) ℂ × ℝ ↦
        tbfLagrangian u s p.1 p.2 Y d) ↔
      ∑ k : Fin K, s k * d k = 1 ∧
        (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0 := by
  let D := tbfDualMatrix u d
  constructor
  · rintro ⟨B, hB⟩
    have hsum : ∑ k : Fin K, s k * d k = 1 := by
      have hline : ∀ t : ℝ, t * (1 - ∑ k : Fin K, s k * d k) + Y.trace.re ≤ B := by
        intro t
        have h := hB ⟨(0, t), rfl⟩
        have hcol0 : ∀ k : Fin K, (0 : Matrix (Fin r) (Fin K) ℂ).col k = 0 := fun _ ↦ rfl
        simp only [tbfLagrangian_def, Matrix.zero_mul, sub_zero, Matrix.mul_one] at h
        simp only [hcol0, dotProduct_zero, Complex.zero_re, zero_sub, mul_neg] at h
        have heq : t + Y.trace.re + ∑ k : Fin K, -(d k * (t * s k)) =
            t * (1 - ∑ k : Fin K, s k * d k) + Y.trace.re := by
          simp_rw [Finset.sum_neg_distrib, show ∀ k, d k * (t * s k) = t * (s k * d k) from
            fun k ↦ by ring, ← Finset.mul_sum]
          ring
        linarith
      by_contra hne
      have hdelta : 1 - ∑ k : Fin K, s k * d k ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hbad := hline ((B - Y.trace.re + 1) / (1 - ∑ k : Fin K, s k * d k))
      rw [div_mul_cancel₀ _ hdelta] at hbad
      linarith
    refine ⟨hsum, ?_⟩
    by_contra hrange
    let P : Matrix (Fin r) (Fin r) ℂ := 1 - Y * Y.hermitianPseudoInverse
    let Z : Matrix (Fin r) (Fin K) ℂ := P * D
    have hZ_ne : Z ≠ 0 := hrange
    have hP_herm : Pᴴ = P := by
      rw [show P = 1 - Y * Y.hermitianPseudoInverse by rfl, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, (Matrix.isHermitian_mul_hermitianPseudoInverse Y).eq]
    have hPY : P * Y = 0 := by
      rw [show P = 1 - Y * Y.hermitianPseudoInverse by rfl, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_hermitianPseudoInverse_mul hY.isHermitian, sub_self]
    have hYP : Y * P = 0 := by
      have := congrArg Matrix.conjTranspose hPY
      simpa only [Matrix.conjTranspose_mul, hY.isHermitian.eq, hP_herm,
        Matrix.conjTranspose_zero] using this
    have hPP : P * P = P := by
      have hidemp : (Y * Y.hermitianPseudoInverse) * (Y * Y.hermitianPseudoInverse) =
          Y * Y.hermitianPseudoInverse := by
        calc (Y * Y.hermitianPseudoInverse) * (Y * Y.hermitianPseudoInverse)
            = (Y * Y.hermitianPseudoInverse * Y) * Y.hermitianPseudoInverse := by
                simp only [Matrix.mul_assoc]
          _ = Y * Y.hermitianPseudoInverse := by
                rw [Matrix.mul_hermitianPseudoInverse_mul hY.isHermitian]
      calc P * P = (1 - Y * Y.hermitianPseudoInverse) * (1 - Y * Y.hermitianPseudoInverse) := rfl
        _ = 1 - 2 • (Y * Y.hermitianPseudoInverse) +
            (Y * Y.hermitianPseudoInverse) * (Y * Y.hermitianPseudoInverse) := by
              rw [two_smul]
              noncomm_ring
        _ = 1 - Y * Y.hermitianPseudoInverse := by rw [hidemp, two_smul]; abel
    have hZZ_pos : 0 < (Zᴴ * Z).trace.re := by
      rw [show (Zᴴ * Z).trace.re = ∑ j : Fin K, ∑ i : Fin r, ‖Z i j‖ ^ 2 by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.mul_re]]
      obtain ⟨i, j, hij⟩ : ∃ i j, Z i j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hZ_ne (Matrix.ext h0)
      have hsq : 0 < ‖Z i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hij)
      have hinner : ‖Z i j‖ ^ 2 ≤ ∑ i' : Fin r, ‖Z i' j‖ ^ 2 :=
        Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖Z i' j‖) (Finset.mem_univ i)
      have houter : (∑ i' : Fin r, ‖Z i' j‖ ^ 2) ≤ ∑ j' : Fin K, ∑ i' : Fin r, ‖Z i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' ↦ ∑ i' : Fin r, ‖Z i' j'‖ ^ 2)
          (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      linarith
    let α : ℝ := (B - Y.trace.re + 1) / (Zᴴ * Z).trace.re
    have hval := hB ⟨(α • Z, 0), rfl⟩
    have hquad0 : (Y * (1 - (α • Z) * (α • Z)ᴴ)).trace.re = Y.trace.re := by
      have hYZ : Y * (α • Z) = 0 := by
        rw [Matrix.mul_smul, show Y * Z = (Y * P) * D from (Matrix.mul_assoc Y P D).symm,
          hYP, Matrix.zero_mul, smul_zero]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hYZ, Matrix.zero_mul, sub_zero]
    have hlin : (∑ k : Fin K, d k * ((star (u k) ⬝ᵥ (α • Z).col k).re - 0 * s k)) =
        α * (Zᴴ * Z).trace.re := by
      simp_rw [zero_mul, sub_zero]
      rw [← trace_conjTranspose_tbfDualMatrix_mul]
      have hDZ : Dᴴ * (α • Z) = (α : ℂ) • (Dᴴ * Z) := by
        rw [Matrix.mul_smul]
        rfl
      have hZZ : Dᴴ * Z = Zᴴ * Z := by
        calc Dᴴ * Z = Dᴴ * (P * D) := rfl
          _ = Dᴴ * ((Pᴴ * P) * D) := by rw [hP_herm, hPP]
          _ = (P * D)ᴴ * (P * D) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Zᴴ * Z := rfl
      rw [hDZ, hZZ, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only at hval
    rw [tbfLagrangian_def, zero_add, hquad0, hlin] at hval
    have : α * (Zᴴ * Z).trace.re = B - Y.trace.re + 1 :=
      div_mul_cancel₀ _ hZZ_pos.ne'
    linarith
  · rintro ⟨hsum, hrange⟩
    refine ⟨(Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ))).trace.re, ?_⟩
    rintro _ ⟨⟨F_u, t⟩, rfl⟩
    dsimp only
    rw [tbfLagrangian_eq_of_posSemidef u s F_u t d hY hrange, hsum, sub_self, zero_mul, zero_add]
    have hpsd : ((F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))ᴴ * Y *
        (F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))).PosSemidef :=
      hY.conjTranspose_mul_mul_same _
    have hnonneg : 0 ≤ ((F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))ᴴ * Y *
        (F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
    linarith

/-- Attainment and exact supremum value of `tbfLagrangian` under dual feasibility. -/
theorem sSup_tbfLagrangian_eq {K r : ℕ} (u : Fin K → Fin r → ℂ) (s : Fin K → ℝ)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef) {d : Fin K → ℝ}
    (hsum : ∑ k : Fin K, s k * d k = 1)
    (hrange : (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0) :
    IsGreatest (Set.range fun p : Matrix (Fin r) (Fin K) ℂ × ℝ ↦
        tbfLagrangian u s p.1 p.2 Y d)
      ((Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse *
        (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ))).trace.re) := by
  let D := tbfDualMatrix u d
  let F₀ := (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D)
  refine ⟨⟨(F₀, 0), ?_⟩, ?_⟩
  · dsimp only
    rw [tbfLagrangian_eq_of_posSemidef u s F₀ 0 d hY hrange, hsum]
    simp [F₀, D]
  · rintro _ ⟨⟨F_u, t⟩, rfl⟩
    dsimp only
    rw [tbfLagrangian_eq_of_posSemidef u s F_u t d hY hrange, hsum, sub_self, zero_mul, zero_add]
    have hpsd : ((F_u - F₀)ᴴ * Y * (F_u - F₀)).PosSemidef := hY.conjTranspose_mul_mul_same _
    have hnonneg : 0 ≤ ((F_u - F₀)ᴴ * Y * (F_u - F₀)).trace.re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
    linarith

private lemma isSymmetric_eigenvalues_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T₁ T₂ : E →ₗ[ℂ] E} (hT : T₁ = T₂)
    (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric) {d : ℕ} (hd : Module.finrank ℂ E = d) (i : Fin d) :
    h₁.eigenvalues hd i = h₂.eigenvalues hd i := by
  subst hT
  rfl

private lemma trace_cfc_sqrt_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℂ) :
    (CFC.sqrt (Xᴴ * X)).trace =
      ((nuclear ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) X.toEuclideanLin : ℝ) : ℂ) := by
  classical
  have hG_psd : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hG : (Xᴴ * X).IsHermitian := hG_psd.isHermitian
  have hsqrt : CFC.sqrt (Xᴴ * X) = cfc Real.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_real_sqrt _ hG_psd.nonneg, cfcₙ_eq_cfc]
  have hsum : ∑ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ n)),
      X.toEuclideanLin.singularValues i =
      X.toEuclideanLin.singularValues.sum fun _ s ↦ s :=
    X.toEuclideanLin.sum_fin_singularValues id rfl
  rw [hsqrt, hG.trace_cfc Real.sqrt, ← RCLike.ofReal_sum, nuclear_apply, ← hsum]
  congr 1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card n := finrank_euclideanSpace
  have hgram : (Xᴴ * X).toEuclideanLin =
      (Matrix.toEuclideanLin X).adjoint ∘ₗ Matrix.toEuclideanLin X := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext x
    simp [Matrix.toEuclideanLin]
  rw [← e.sum_comp, show (fun i : Fin (Fintype.card n) ↦ Real.sqrt (hG.eigenvalues (e i))) =
      fun i : Fin (Fintype.card n) ↦
        Real.sqrt ((Matrix.toEuclideanLin X).singularValues i ^ 2) from
    funext fun i ↦ congrArg Real.sqrt <| by
      change hG.eigenvalues₀ (e.symm (e i)) = _
      rw [Equiv.symm_apply_apply, (Matrix.toEuclideanLin X).sq_singularValues_of_lt hfin i.isLt]
      exact isSymmetric_eigenvalues_congr hgram _ _ hfin i]
  simp_rw [Real.sqrt_sq ((Matrix.toEuclideanLin X).singularValues_nonneg _)]
  exact (Fintype.sum_equiv (finCongr hfin) _ _ fun _ ↦ rfl).symm

/-- Nuclear-norm equivalence: `tbfDualObj u d` equals the `ℂ`-nuclear norm of
`(tbfDualMatrix u d).toEuclideanLin`. -/
theorem tbfDualObj_eq_nuclear {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    tbfDualObj u d =
      nuclear ℂ (EuclideanSpace ℂ (Fin K)) (EuclideanSpace ℂ (Fin r))
        (tbfDualMatrix u d).toEuclideanLin := by
  let D := tbfDualMatrix u d
  have hDD : D * Dᴴ = Dᴴᴴ * Dᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [tbfDualObj_def, show CFC.sqrt (D * Dᴴ) = CFC.sqrt (Dᴴᴴ * Dᴴ) from congrArg CFC.sqrt hDD,
    trace_cfc_sqrt_conjTranspose_mul_self Dᴴ, Complex.ofReal_re,
    ← schatten_one (𝕜 := ℂ), ← schatten_one (𝕜 := ℂ),
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, schatten_apply_adjoint]

/-- Trace-of-square-root equivalence `tbfDualObj u d = (CFC.sqrt (Dᴴ * D)).trace.re`. -/
theorem tbfDualObj_eq_trace_sqrt_conjTranspose_mul_self {K r : ℕ}
    (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    tbfDualObj u d = (CFC.sqrt ((tbfDualMatrix u d)ᴴ * tbfDualMatrix u d)).trace.re := by
  rw [tbfDualObj_eq_nuclear, trace_cfc_sqrt_conjTranspose_mul_self, Complex.ofReal_re]

/-- Nonnegativity of `tbfDualObj u d`. -/
theorem tbfDualObj_nonneg {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    0 ≤ tbfDualObj u d := by
  rw [tbfDualObj_eq_nuclear]
  exact apply_nonneg _ _

/-- Convexity of `tbfDualObj u` on `Set.univ` over `ℝ`. -/
theorem convexOn_tbfDualObj {K r : ℕ} (u : Fin K → Fin r → ℂ) :
    ConvexOn ℝ Set.univ (tbfDualObj u) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb _ ↦ ?_⟩
  simp only [tbfDualObj_eq_nuclear, smul_eq_mul]
  have hlin : (tbfDualMatrix u (a • d₁ + b • d₂)).toEuclideanLin =
      (a : ℂ) • (tbfDualMatrix u d₁).toEuclideanLin +
        (b : ℂ) • (tbfDualMatrix u d₂).toEuclideanLin := by
    ext x j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      tbfDualMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.smul_apply, Complex.ofReal_add, Complex.ofReal_mul, WithLp.ofLp_add,
      WithLp.ofLp_smul]
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  refine (map_add_le_add _ _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]

/-- Continuity of `tbfDualObj u` on `Fin K → ℝ`. -/
theorem continuous_tbfDualObj {K r : ℕ} (u : Fin K → Fin r → ℂ) :
    Continuous (tbfDualObj u) := by
  have hD : Continuous (tbfDualMatrix u) :=
    continuous_matrix fun j k ↦ (Complex.continuous_ofReal.comp (continuous_apply k)).mul
      continuous_const
  have hDD : Continuous fun d : Fin K → ℝ ↦ tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ :=
    hD.matrix_mul hD.matrix_conjTranspose
  have hpsd : ∀ d : Fin K → ℝ, (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ).PosSemidef := fun d ↦ by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self (tbfDualMatrix u d)ᴴ
  have hsqrt : Continuous fun d : Fin K → ℝ ↦
      CFC.sqrt (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ) :=
    (Matrix.continuousOn_cfc_sqrt (ι := Fin r) (𝕜 := ℂ)).comp_continuous hDD hpsd
  exact Complex.continuous_re.comp ((Continuous.matrix_trace continuous_id).comp hsqrt)

private lemma one_sub_mul_hermitianPseudoInverse_idemp_posSemidef {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℂ} (hS : S.IsHermitian) :
    (1 - S * S.hermitianPseudoInverse).PosSemidef := by
  let P : Matrix (Fin r) (Fin r) ℂ := 1 - S * S.hermitianPseudoInverse
  have hP_herm : Pᴴ = P := by
    rw [show P = 1 - S * S.hermitianPseudoInverse by rfl, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (Matrix.isHermitian_mul_hermitianPseudoInverse S).eq]
  have hSSp_idemp : (S * S.hermitianPseudoInverse) * (S * S.hermitianPseudoInverse) =
      S * S.hermitianPseudoInverse := by
    calc (S * S.hermitianPseudoInverse) * (S * S.hermitianPseudoInverse)
        = (S * S.hermitianPseudoInverse * S) * S.hermitianPseudoInverse := by
            simp only [Matrix.mul_assoc]
      _ = S * S.hermitianPseudoInverse := by rw [Matrix.mul_hermitianPseudoInverse_mul hS]
  have hP_eq : 1 - S * S.hermitianPseudoInverse = Pᴴ * P := by
    rw [hP_herm]
    calc 1 - S * S.hermitianPseudoInverse
        = 1 - 2 • (S * S.hermitianPseudoInverse) +
            (S * S.hermitianPseudoInverse) * (S * S.hermitianPseudoInverse) := by
              rw [hSSp_idemp, two_smul]
              abel
      _ = (1 - S * S.hermitianPseudoInverse) * (1 - S * S.hermitianPseudoInverse) := by
            rw [two_smul]
            noncomm_ring
  rw [hP_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private lemma one_sub_sqrt_mul_hermitianPseudoInverse_mul_eq_zero {r K : ℕ}
    (D : Matrix (Fin r) (Fin K) ℂ) :
    (1 - CFC.sqrt (D * Dᴴ) * (CFC.sqrt (D * Dᴴ)).hermitianPseudoInverse) * D = 0 := by
  let S := CFC.sqrt (D * Dᴴ)
  let P : Matrix (Fin r) (Fin r) ℂ := 1 - S * S.hermitianPseudoInverse
  let Z : Matrix (Fin r) (Fin K) ℂ := P * D
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hP_herm : Pᴴ = P := by
    rw [show P = 1 - S * S.hermitianPseudoInverse by rfl, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (Matrix.isHermitian_mul_hermitianPseudoInverse S).eq]
  have hPS : P * S = 0 := by
    rw [show P = 1 - S * S.hermitianPseudoInverse by rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_hermitianPseudoInverse_mul hS_herm, sub_self]
  have hSP : S * P = 0 := by
    have := congrArg Matrix.conjTranspose hPS
    simpa only [Matrix.conjTranspose_mul, hS_herm.eq, hP_herm, Matrix.conjTranspose_zero] using this
  have hDD_psd : (D * Dᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Dᴴ
  have hSS : S * S = D * Dᴴ := CFC.sqrt_mul_sqrt_self _ hDD_psd.nonneg
  have hZZ : Z * Zᴴ = 0 := by
    calc Z * Zᴴ = P * (D * Dᴴ) * Pᴴ := by
          simp only [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (P * S) * (S * P) := by
            rw [← hSS, hP_herm]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPS, Matrix.zero_mul]
  have htr : (Z * Zᴴ).trace.re = 0 := by rw [hZZ, Matrix.trace_zero, Complex.zero_re]
  rw [show (Z * Zᴴ).trace.re = ∑ k : Fin r, ∑ i : Fin K, ‖Z k i‖ ^ 2 by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, mul_conjTranspose_diag_re_eq_sum]]
    at htr
  ext i j
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp htr i (Finset.mem_univ i)
  have hent := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hrow j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hent)

private lemma half_sqrt_hermitianPseudoInverse {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (hS : S.PosSemidef) :
    ((1 / 2 : ℝ) • S).hermitianPseudoInverse = (2 : ℝ) • S.hermitianPseudoInverse := by
  have hhalf_herm : ((1 / 2 : ℝ) • S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hS.isHermitian.eq, star_trivial]
  have h1 : ((1 / 2 : ℝ) • S) * ((2 : ℝ) • S.hermitianPseudoInverse) * ((1 / 2 : ℝ) • S) =
      (1 / 2 : ℝ) • S := by
    calc ((1 / 2 : ℝ) • S) * ((2 : ℝ) • S.hermitianPseudoInverse) * ((1 / 2 : ℝ) • S)
        = ((1 / 2 : ℝ) * 2 * (1 / 2 : ℝ)) • (S * S.hermitianPseudoInverse * S) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ring_nf
      _ = (1 / 2 : ℝ) • S := by
            rw [Matrix.mul_hermitianPseudoInverse_mul hS.isHermitian]
            congr 1
            norm_num
  have h2 : ((2 : ℝ) • S.hermitianPseudoInverse) * ((1 / 2 : ℝ) • S) *
        ((2 : ℝ) • S.hermitianPseudoInverse) =
      (2 : ℝ) • S.hermitianPseudoInverse := by
    calc ((2 : ℝ) • S.hermitianPseudoInverse) * ((1 / 2 : ℝ) • S) *
          ((2 : ℝ) • S.hermitianPseudoInverse)
        = ((2 : ℝ) * (1 / 2 : ℝ) * 2) •
            (S.hermitianPseudoInverse * S * S.hermitianPseudoInverse) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            ring_nf
      _ = (2 : ℝ) • S.hermitianPseudoInverse := by
            rw [Matrix.hermitianPseudoInverse_mul_self_mul S]
            congr 1
            norm_num
  have h3 : (((1 / 2 : ℝ) • S) * ((2 : ℝ) • S.hermitianPseudoInverse)).IsHermitian := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact Matrix.isHermitian_mul_hermitianPseudoInverse S
  have h4 : (((2 : ℝ) • S.hermitianPseudoInverse) * ((1 / 2 : ℝ) • S)).IsHermitian := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      one_smul]
    exact Matrix.isHermitian_hermitianPseudoInverse_mul S
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hhalf_herm h1 h2 h3 h4).symm

private lemma sqrt_pseudoInv_left_mul_spec {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    let D := tbfDualMatrix u d
    let F₀ := (CFC.sqrt (D * Dᴴ)).hermitianPseudoInverse * D
    (1 - F₀ * F₀ᴴ).PosSemidef ∧ (Dᴴ * F₀).trace.re = tbfDualObj u d := by
  intro D F₀
  let S := CFC.sqrt (D * Dᴴ)
  have hDD_psd : (D * Dᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Dᴴ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = D * Dᴴ := CFC.sqrt_mul_sqrt_self _ hDD_psd.nonneg
  have hSp_herm : S.hermitianPseudoInverseᴴ = S.hermitianPseudoInverse :=
    (Matrix.isHermitian_hermitianPseudoInverse S).eq
  refine ⟨?_, ?_⟩
  · have hFF : F₀ * F₀ᴴ = S * S.hermitianPseudoInverse := by
      calc F₀ * F₀ᴴ = S.hermitianPseudoInverse * (D * Dᴴ) * S.hermitianPseudoInverseᴴ := by
            dsimp only [F₀, S]
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = (S.hermitianPseudoInverse * S) * (S * S.hermitianPseudoInverse) := by
              rw [hSp_herm, ← hSS]
              simp only [Matrix.mul_assoc]
        _ = (S * S.hermitianPseudoInverse) * (S * S.hermitianPseudoInverse) := by
              rw [(Matrix.commute_hermitianPseudoInverse S).symm.eq]
        _ = S * (S.hermitianPseudoInverse * S * S.hermitianPseudoInverse) := by
              simp only [Matrix.mul_assoc]
        _ = S * S.hermitianPseudoInverse := by rw [Matrix.hermitianPseudoInverse_mul_self_mul]
    rw [hFF]
    exact one_sub_mul_hermitianPseudoInverse_idemp_posSemidef hS_psd.isHermitian
  · have htr : (Dᴴ * F₀).trace = S.trace := by
      calc (Dᴴ * (S.hermitianPseudoInverse * D)).trace
          = (S.hermitianPseudoInverse * (D * Dᴴ)).trace := by
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = ((S.hermitianPseudoInverse * S) * S).trace := by rw [← hSS, Matrix.mul_assoc]
        _ = (S * S.hermitianPseudoInverse * S).trace := by
              rw [(Matrix.commute_hermitianPseudoInverse S).symm.eq]
        _ = S.trace := by rw [Matrix.mul_hermitianPseudoInverse_mul hS_psd.isHermitian]
    rw [htr, tbfDualObj_def]

private lemma re_trace_dual_mul_le_of_posSemidef {K r : ℕ} (u : Fin K → Fin r → ℂ)
    (d : Fin K → ℝ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef)
    (hrange : (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0)
    {F_u : Matrix (Fin r) (Fin K) ℂ} (hFu : (1 - F_u * F_uᴴ).PosSemidef) :
    ((tbfDualMatrix u d)ᴴ * F_u).trace.re ≤
      (Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse *
        (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ))).trace.re := by
  let D := tbfDualMatrix u d
  have hpos_tr : 0 ≤ (Y * (1 - F_u * F_uᴴ)).trace.re := posSemidef_mul_trace_re_nonneg hY hFu
  have hlag := tbfLagrangian_eq_of_posSemidef u (fun _ ↦ 0) F_u 0 d hY hrange
  dsimp only at hlag
  have hlag_lhs : tbfLagrangian u (fun _ ↦ 0) F_u 0 Y d =
      (Y * (1 - F_u * F_uᴴ)).trace.re + (Dᴴ * F_u).trace.re := by
    rw [tbfLagrangian_def, zero_add]
    congr 1
    simp only [mul_zero, sub_zero]
    exact (trace_conjTranspose_tbfDualMatrix_mul u d F_u).symm
  have hquad_nn : 0 ≤ ((F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))ᴴ * Y *
      (F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))).trace.re := by
    have hpsd := hY.conjTranspose_mul_mul_same
      (F_u - (1 / 2 : ℝ) • (Y.hermitianPseudoInverse * D))
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
  rw [hlag_lhs] at hlag
  simp only [mul_zero, zero_add] at hlag
  linarith

/-- Appendix A trace inequality `\eqref{eq-trYRd}` together with exact equality at
`Y = (1 / 2 : ℝ) • CFC.sqrt (D * Dᴴ)`. -/
theorem tbfDualObj_eq_trace_add_quarter_half_sqrt {K r : ℕ}
    (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    let D := tbfDualMatrix u d
    let Y := (1 / 2 : ℝ) • CFC.sqrt (D * Dᴴ)
    Y.PosSemidef ∧
      (1 - Y * Y.hermitianPseudoInverse) * D = 0 ∧
      (Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ))).trace.re = tbfDualObj u d := by
  intro D Y
  let S := CFC.sqrt (D * Dᴴ)
  have hDD_psd : (D * Dᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Dᴴ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hY_psd : Y.PosSemidef := hS_psd.smul (by norm_num)
  have hYp : Y.hermitianPseudoInverse = (2 : ℝ) • S.hermitianPseudoInverse :=
    half_sqrt_hermitianPseudoInverse S hS_psd
  have hYYp : Y * Y.hermitianPseudoInverse = S * S.hermitianPseudoInverse := by
    rw [show Y = (1 / 2 : ℝ) • S from rfl, hYp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  have hrange : (1 - Y * Y.hermitianPseudoInverse) * D = 0 := by
    rw [hYYp]
    exact one_sub_sqrt_mul_hermitianPseudoInverse_mul_eq_zero D
  have hSS : S * S = D * Dᴴ := CFC.sqrt_mul_sqrt_self _ hDD_psd.nonneg
  have hterm2 : Y.hermitianPseudoInverse * (D * Dᴴ) = (2 : ℝ) • S := by
    calc Y.hermitianPseudoInverse * (D * Dᴴ)
        = ((2 : ℝ) • S.hermitianPseudoInverse) * (S * S) := by rw [hYp, hSS]
      _ = (2 : ℝ) • (S.hermitianPseudoInverse * S * S) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (2 : ℝ) • (S * S.hermitianPseudoInverse * S) := by
            rw [(Matrix.commute_hermitianPseudoInverse S).symm.eq]
      _ = (2 : ℝ) • S := by rw [Matrix.mul_hermitianPseudoInverse_mul hS_psd.isHermitian]
  have hsum : Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse * (D * Dᴴ)) = S := by
    rw [hterm2]
    ext i j
    dsimp only [Y, S]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  refine ⟨hY_psd, hrange, ?_⟩
  rw [hsum, tbfDualObj_def]

/-- Appendix A trace inequality: for any `Y.PosSemidef` with `(1 - Y * Y⁺) * D = 0`,
`tbfDualObj u d ≤ Re tr(Y + (1 / 4) Y⁺ D Dᴴ)`. -/
theorem tbfDualObj_le_trace_add_quarter_pseudoInv {K r : ℕ} (u : Fin K → Fin r → ℂ)
    (d : Fin K → ℝ) {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosSemidef)
    (hrange : (1 - Y * Y.hermitianPseudoInverse) * tbfDualMatrix u d = 0) :
    tbfDualObj u d ≤
      (Y + (1 / 4 : ℂ) • (Y.hermitianPseudoInverse *
        (tbfDualMatrix u d * (tbfDualMatrix u d)ᴴ))).trace.re := by
  obtain ⟨hFu_psd, hFu_tr⟩ := sqrt_pseudoInv_left_mul_spec u d
  rw [← hFu_tr]
  exact re_trace_dual_mul_le_of_posSemidef u d hY hrange hFu_psd

/-- Variational characterization: `tbfDualObj u d` is the maximum of `Re tr(Dᴴ F_u)` over
`{F_u | (1 - F_u F_uᴴ).PosSemidef}`. -/
theorem tbfDualObj_eq_sSup_trace {K r : ℕ} (u : Fin K → Fin r → ℂ) (d : Fin K → ℝ) :
    IsGreatest {v : ℝ | ∃ F_u : Matrix (Fin r) (Fin K) ℂ,
        (1 - F_u * F_uᴴ).PosSemidef ∧ ((tbfDualMatrix u d)ᴴ * F_u).trace.re = v}
      (tbfDualObj u d) := by
  obtain ⟨hF₀_psd, hF₀_tr⟩ := sqrt_pseudoInv_left_mul_spec u d
  refine ⟨⟨_, hF₀_psd, hF₀_tr⟩, ?_⟩
  rintro _ ⟨F_u, hFu, rfl⟩
  obtain ⟨hY_psd, hrange, hY_tr⟩ := tbfDualObj_eq_trace_add_quarter_half_sqrt u d
  exact (re_trace_dual_mul_le_of_posSemidef u d hY_psd hrange hFu).trans_eq hY_tr

/-- Rank-reduced precoder feasible set `{F_u : Matrix (Fin r) (Fin K) ℂ | (1 - F_u * F_uᴴ) ⪰ 0}`.
-/
def tbfReducedFeasibleSet (r K : ℕ) : Set (Matrix (Fin r) (Fin K) ℂ) :=
  {F_u | (1 - F_u * F_uᴴ).PosSemidef}

/-- Definitional expansion of `tbfReducedFeasibleSet`. -/
theorem tbfReducedFeasibleSet_def (r K : ℕ) :
    tbfReducedFeasibleSet r K = {F_u | (1 - F_u * F_uᴴ).PosSemidef} := by
  rw [tbfReducedFeasibleSet]

private lemma mem_tbfReducedFeasibleSet_iff_fromBlocks {r K : ℕ}
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    F_u ∈ tbfReducedFeasibleSet r K ↔
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) F_u F_uᴴ
        (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef := by
  rw [tbfReducedFeasibleSet_def, Set.mem_ofPred_eq,
    Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  have h1 : (1 : Matrix (Fin K) (Fin K) ℂ).hermitianPseudoInverse = 1 := by
    rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  simp only [(Matrix.PosDef.one (R := ℂ)).posSemidef, h1, Matrix.mul_one, sub_self,
    Matrix.mul_zero, true_and]

/-- Convexity of `tbfReducedFeasibleSet r K` over `ℝ`. -/
theorem convex_tbfReducedFeasibleSet (r K : ℕ) : Convex ℝ (tbfReducedFeasibleSet r K) := by
  intro F₁ h₁ F₂ h₂ a b ha hb hab
  rw [mem_tbfReducedFeasibleSet_iff_fromBlocks] at h₁ h₂ ⊢
  have hblk : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) (a • F₁ + b • F₂)
        (a • F₁ + b • F₂)ᴴ (1 : Matrix (Fin K) (Fin K) ℂ) =
      a • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) F₁ F₁ᴴ
          (1 : Matrix (Fin K) (Fin K) ℂ) +
        b • Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) F₂ F₂ᴴ
          (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      calc (1 : Matrix (Fin r) (Fin r) ℂ) i j
          = ((a + b : ℝ) : ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ) i j := by rw [hab]; simp
        _ = (a : ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ) i j +
              (b : ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ) i j := by push_cast; ring
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      calc (1 : Matrix (Fin K) (Fin K) ℂ) i j
          = ((a + b : ℝ) : ℂ) * (1 : Matrix (Fin K) (Fin K) ℂ) i j := by rw [hab]; simp
        _ = (a : ℂ) * (1 : Matrix (Fin K) (Fin K) ℂ) i j +
              (b : ℂ) * (1 : Matrix (Fin K) (Fin K) ℂ) i j := by push_cast; ring
  rw [hblk]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- Nonemptiness of `tbfReducedFeasibleSet r K`. -/
theorem nonempty_tbfReducedFeasibleSet (r K : ℕ) : (tbfReducedFeasibleSet r K).Nonempty := by
  refine ⟨0, ?_⟩
  rw [tbfReducedFeasibleSet_def, Set.mem_ofPred_eq, Matrix.zero_mul, sub_zero]
  exact Matrix.PosDef.one.posSemidef

/-- Compactness of `tbfReducedFeasibleSet r K`. -/
theorem isCompact_tbfReducedFeasibleSet (r K : ℕ) : IsCompact (tbfReducedFeasibleSet r K) := by
  let box : Set (Matrix (Fin r) (Fin K) ℂ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hclosed : IsClosed (tbfReducedFeasibleSet r K) := by
    have hcont : Continuous fun F_u : Matrix (Fin r) (Fin K) ℂ ↦ 1 - F_u * F_uᴴ :=
      continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
    have hpre : tbfReducedFeasibleSet r K =
        (fun F_u : Matrix (Fin r) (Fin K) ℂ ↦ 1 - F_u * F_uᴴ) ⁻¹'
          {Y : Matrix (Fin r) (Fin r) ℂ | Y.PosSemidef} := by
      ext F_u
      rw [Set.mem_preimage, Set.mem_ofPred_eq, tbfReducedFeasibleSet_def, Set.mem_ofPred_eq]
    rw [hpre]
    exact (isClosed_posSemidef_complex r).preimage hcont
  refine hbox.of_isClosed_subset hclosed fun F_u hFu j _ k _ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hFu' : (1 - F_u * F_uᴴ).PosSemidef := hFu
  have hre : 0 ≤ ((1 - F_u * F_uᴴ : Matrix (Fin r) (Fin r) ℂ) j j).re :=
    (RCLike.nonneg_iff.mp (hFu'.diag_nonneg (i := j))).1
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    mul_conjTranspose_diag_re_eq_sum] at hre
  have hsq : ‖F_u j k‖ ^ 2 ≤ 1 := by
    have hle : ‖F_u j k‖ ^ 2 ≤ ∑ i : Fin K, ‖F_u j i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖F_u j i‖) (Finset.mem_univ k)
    linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans (by norm_num)

private lemma sInf_weighted_dot_eq_inf' {K r : ℕ} [Nonempty (Fin K)]
    (u : Fin K → Fin r → ℂ) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k)
    (F_u : Matrix (Fin r) (Fin K) ℂ) :
    sInf ((fun d : Fin K → ℝ ↦ ∑ k : Fin K, d k * (star (u k) ⬝ᵥ F_u.col k).re) ''
        omega1 s) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin K ↦ (star (u k) ⬝ᵥ F_u.col k).re / s k) := by
  let m : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin K ↦ (star (u k) ⬝ᵥ F_u.col k).re / s k)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin K ↦ (star (u k) ⬝ᵥ F_u.col k).re / s k)
  have hm_eq : (star (u k₀) ⬝ᵥ F_u.col k₀).re / s k₀ = m := hk₀.symm
  let d₀ : Fin K → ℝ := fun k ↦ if k = k₀ then (s k₀)⁻¹ else 0
  have hd₀_mem : d₀ ∈ omega1 s := by
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp [d₀]
      split_ifs
      · exact inv_nonneg.mpr (hs k₀).le
      · exact le_rfl
    · simp [d₀, Finset.sum_ite_eq', Finset.mem_univ, (hs k₀).ne']
  have hval₀ : ∑ k : Fin K, d₀ k * (star (u k) ⬝ᵥ F_u.col k).re = m := by
    simp [d₀, Finset.sum_ite_eq', Finset.mem_univ, ← hm_eq, div_eq_inv_mul]
  refine IsLeast.csInf_eq ⟨⟨d₀, hd₀_mem, hval₀⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  have hle : ∀ k : Fin K, m * (s k * d k) ≤ d k * (star (u k) ⬝ᵥ F_u.col k).re := fun k ↦ by
    have hk_le : m ≤ (star (u k) ⬝ᵥ F_u.col k).re / s k :=
      Finset.inf'_le _ (Finset.mem_univ k)
    have hmul := mul_le_mul_of_nonneg_right hk_le (mul_nonneg (hs k).le (hd.1 k))
    have hsimp : ((star (u k) ⬝ᵥ F_u.col k).re / s k) * (s k * d k) =
        d k * (star (u k) ⬝ᵥ F_u.col k).re := by
      field_simp [(hs k).ne']
    rwa [hsimp] at hmul
  calc m = m * ∑ k : Fin K, s k * d k := by rw [hd.2, mul_one]
    _ = ∑ k : Fin K, m * (s k * d k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin K, d k * (star (u k) ⬝ᵥ F_u.col k).re := Finset.sum_le_sum fun k _ ↦ hle k

/-- Strong duality and bilateral attainment between `tbfP3Feasible u s` and minimizing
`tbfDualObj u` over `omega1 s` when `0 < K` and `∀ k, 0 < s k`. -/
theorem strong_duality_tbfP3_tbfDualObj {K r : ℕ} [Nonempty (Fin K)]
    (u : Fin K → Fin r → ℂ) {s : Fin K → ℝ} (hs : ∀ k, 0 < s k) :
    (∃ F_uStar tStar, tbfP3Feasible u s F_uStar tStar ∧
        IsGreatest {t : ℝ | ∃ F_u, tbfP3Feasible u s F_u t} tStar) ∧
      (∃ dStar ∈ omega1 s,
        IsLeast {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj u d = v} (tbfDualObj u dStar)) ∧
      sSup {t : ℝ | ∃ F_u, tbfP3Feasible u s F_u t} =
        sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj u d = v} := by
  have hK : 0 < K := Fin.pos_iff_nonempty.mpr ‹_›
  let X : Set (Fin K → ℝ) := omega1 s
  let Y : Set (Matrix (Fin r) (Fin K) ℂ) := tbfReducedFeasibleSet r K
  let L : (Fin K → ℝ) → Matrix (Fin r) (Fin K) ℂ → ℝ :=
    fun d F_u ↦ ∑ k : Fin K, d k * (star (u k) ⬝ᵥ F_u.col k).re
  have hL_cont_x (F_u : Matrix (Fin r) (Fin K) ℂ) : Continuous (fun d ↦ L d F_u) :=
    continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul continuous_const
  have hL_cont_y (d : Fin K → ℝ) : Continuous (fun F_u ↦ L d F_u) := by
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul (Complex.continuous_re.comp ?_)
    exact continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply k).comp (continuous_apply j))
  have hX_ne : X.Nonempty := nonempty_omega1 hK hs
  have hX_comp : IsCompact X := isCompact_omega1 hs
  have hY_ne : Y.Nonempty := nonempty_tbfReducedFeasibleSet r K
  have hY_comp : IsCompact Y := isCompact_tbfReducedFeasibleSet r K
  have hbdd_below : ∀ F_u ∈ Y, BddBelow ((fun d ↦ L d F_u) '' X) := fun F_u _ ↦
    (hX_comp.image (hL_cont_x F_u)).bddBelow
  have hconv : ∀ F_u ∈ Y, QuasiconvexOn ℝ X (fun d ↦ L d F_u) := by
    intro F_u _
    refine ConvexOn.quasiconvexOn ⟨convex_omega1 s, fun d₁ _ d₂ _ a b _ _ _ ↦ ?_⟩
    have hlin : L (a • d₁ + b • d₂) F_u = a * L d₁ F_u + b * L d₂ F_u := by
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hlin.le
  have hconc : ∀ d ∈ X, QuasiconcaveOn ℝ Y (fun F_u ↦ L d F_u) := by
    intro d _
    refine ConcaveOn.quasiconcaveOn ⟨convex_tbfReducedFeasibleSet r K, fun F₁ _ F₂ _ a b _ _ _ ↦ ?_⟩
    have hdot (k : Fin K) :
        (star (u k) ⬝ᵥ (a • F₁ + b • F₂).col k).re =
          a * (star (u k) ⬝ᵥ F₁.col k).re + b * (star (u k) ⬝ᵥ F₂.col k).re := by
      have hcol : (a • F₁ + b • F₂).col k = (a : ℂ) • F₁.col k + (b : ℂ) • F₂.col k := by
        ext j
        simp [Matrix.col_apply, Complex.real_smul]
      rw [hcol, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlin : L d (a • F₁ + b • F₂) = a * L d F₁ + b * L d F₂ := by
      simp only [L, hdot, mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact hlin.ge
  obtain ⟨F_uStar, hF_uStar, hF_uStar_eq, hminmax⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      hX_ne hY_ne hY_comp hbdd_below
      (fun F_u _ ↦ (hL_cont_x F_u).continuousOn.lowerSemicontinuousOn)
      hconv (fun d _ ↦ (hL_cont_y d).continuousOn.upperSemicontinuousOn) hconc
  have hmaximin_set : {t : ℝ | ∃ F_u, tbfP3Feasible u s F_u t} =
      {t : ℝ | ∃ F_u ∈ Y, t ≤ sInf ((fun d ↦ L d F_u) '' X)} := by
    ext t
    constructor
    · rintro ⟨F_u, hFu, hre⟩
      refine ⟨F_u, hFu, ?_⟩
      rw [sInf_weighted_dot_eq_inf' u hs F_u, Finset.le_inf'_iff]
      intro k _
      exact (le_div_iff₀ (hs k)).mpr (hre k)
    · rintro ⟨F_u, hFu, hle⟩
      rw [sInf_weighted_dot_eq_inf' u hs F_u, Finset.le_inf'_iff] at hle
      exact ⟨F_u, hFu, fun k ↦ (le_div_iff₀ (hs k)).mp (hle k (Finset.mem_univ k))⟩
  have hsup_eq (d : Fin K → ℝ) : sSup ((fun F_u ↦ L d F_u) '' Y) = tbfDualObj u d := by
    have himg : (fun F_u ↦ L d F_u) '' Y =
        {v : ℝ | ∃ F_u : Matrix (Fin r) (Fin K) ℂ,
          (1 - F_u * F_uᴴ).PosSemidef ∧ ((tbfDualMatrix u d)ᴴ * F_u).trace.re = v} := by
      ext w
      simp only [Set.mem_image, Y, tbfReducedFeasibleSet_def, Set.mem_ofPred_eq, L]
      exact exists_congr fun F_u ↦ and_congr_right fun _ ↦ by
        rw [trace_conjTranspose_tbfDualMatrix_mul]
    rw [himg, (tbfDualObj_eq_sSup_trace u d).csSup_eq]
  have hminimax_set : ((fun d ↦ sSup ((fun F_u ↦ L d F_u) '' Y)) '' X) =
      {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj u d = v} := by
    ext v
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, hd, (hsup_eq d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d, hd, hsup_eq d⟩
  have hP3_greatest :
      IsGreatest {t : ℝ | ∃ F_u, tbfP3Feasible u s F_u t} (GameTheory.minimaxValue X Y L) := by
    rw [hmaximin_set]
    refine ⟨⟨F_uStar, hF_uStar, hF_uStar_eq.ge⟩, ?_⟩
    rintro t ⟨F_u, hFu, hle⟩
    rw [← hminmax, GameTheory.maximinValue_def]
    refine hle.trans (le_csSup ?_ ⟨F_u, hFu, rfl⟩)
    obtain ⟨d₀, hd₀⟩ := hX_ne
    refine ⟨sSup ((fun F_u ↦ L d₀ F_u) '' Y), ?_⟩
    rintro _ ⟨F_u', hFu', rfl⟩
    exact (csInf_le (hbdd_below F_u' hFu') ⟨d₀, hd₀, rfl⟩).trans
      (le_csSup ((hY_comp.image (hL_cont_y d₀)).bddAbove) ⟨F_u', hFu', rfl⟩)
  obtain ⟨dStar, hdStar_mem, hdStar_min⟩ :=
    hX_comp.exists_isMinOn hX_ne (continuous_tbfDualObj u).continuousOn
  have hdStar_least :
      IsLeast {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj u d = v} (tbfDualObj u dStar) := by
    refine ⟨⟨dStar, hdStar_mem, rfl⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hdStar_min hd
  have hdual_val : sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj u d = v} =
      GameTheory.minimaxValue X Y L := by
    rw [GameTheory.minimaxValue_def, hminimax_set]
  obtain ⟨F_uBest, hF_uBest⟩ := hP3_greatest.1
  refine ⟨⟨F_uBest, GameTheory.minimaxValue X Y L, hF_uBest, hP3_greatest⟩,
    ⟨dStar, hdStar_mem, hdStar_least⟩, ?_⟩
  rw [hP3_greatest.csSup_eq, hdual_val]

/-- End-to-end strong duality connecting the original transmit-covariance-constrained worst-SINR
problem directly to the convex dual problem over `omega1 s`. -/
theorem strong_duality_tbf_endToEnd {M K : ℕ} [Nonempty (Fin K)]
    (H : Matrix (Fin K) (Fin M) ℂ) {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    (D : SpectralDecomposition (effectiveChannelCov H R_o)) :
    let s := totalRxPlusNoiseStd (effectiveChannelCov H R_o)
    let tStar := sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v}
    0 ≤ tStar ∧ tStar < 1 ∧
      sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
          worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} =
        tStar ^ 2 / (1 - tStar ^ 2) := by
  let R_h := effectiveChannelCov H R_o
  have hR_h : R_h.PosSemidef := posSemidef_effectiveChannelCov H hR_o
  let s := totalRxPlusNoiseStd R_h
  have hs : ∀ k, 0 < s k := fun k ↦ totalRxPlusNoiseStd_pos hR_h k
  have hP1 := sSup_tbfP1_eq_tStar_sq_div hR_h
  have hP2_P3 := sSup_tbfP2_eq_sSup_tbfP3 D
  have hstrong := (strong_duality_tbfP3_tbfDualObj D.userVec hs).2.2
  have ht_eq : sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v} =
      sSup {t : ℝ | ∃ F, tbfP2Feasible R_h F t} := by
    rw [hP2_P3, hstrong]
  change 0 ≤ sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v} ∧
      sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v} < 1 ∧
      sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
          worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} =
        sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v} ^ 2 /
          (1 - sInf {v : ℝ | ∃ d ∈ omega1 s, tbfDualObj D.userVec d = v} ^ 2)
  rw [ht_eq, sSup_tbf_eq_tbfP1 H hR_o]
  exact hP1

end LagrangeDualAndMinimax

end Papers.arxiv_2109_00779

end
