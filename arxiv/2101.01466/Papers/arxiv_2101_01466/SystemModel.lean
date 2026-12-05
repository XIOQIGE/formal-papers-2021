module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import Mathlib.Analysis.Matrix.Order

/-!
# Physical Watermarking System Model, Steady-State Filter DARE, and Deception Attacks

Lean 4 formalization of the linear-quadratic-Gaussian (LQG) plant, steady-state Kalman filter
algebraic Riccati equation, watermarked feedback control law, and stationary deception attack
observation process from `arXiv:2101.01466v1`, proved under standard Lean axioms.

## Main declarations

- **Normal LQG Plant & Steady-State Kalman Filter**: `watermarkStateStep`, `watermarkObs`,
  `lqrControlHessian_transpose_eq_kalmanInnovCov`,
  `kalmanCovarianceStep_eq_riccatiStep_transpose`,
  `transpose_kalmanFilterGain_mul_transpose_eq_lqrGain`,
  `transpose_mul_one_sub_kalmanFilterGain_mul`, `IsStabilizingFilterDARE`,
  `isStabilizingFilterDARE_iff_isStabilizingDARE_transpose`,
  `existsUnique_isStabilizingFilterDARE`, `existsUnique_isStabilizingFilterDARE_of_posDef`,
  `IsStabilizingFilterDARE.isSchurStable_one_sub_mul`.
- **Watermarked LQR Control Law**: `watermarkLqrGain`, `add_mul_watermarkLqrGain`,
  `isSchurStable_add_mul_watermarkLqrGain`, `watermarkedControl`.
- **Stationary Deception Attack Process**: `attackObsSeq`, `attackObsSeq_add`, `attackObsCov`,
  `attackObsCov_lyapunov`, `eq_attackObsCov_of_lyapunov`, `isSymm_attackObsCov`,
  `posSemidef_attackObsCov_sub_self`, `posSemidef_attackObsCov`, `posDef_attackObsCov`,
  `memLp_attackObsSeq`, `vecMean_attackObsSeq_eq_zero`,
  `isVecUncorrelated_attackObsSeq_noise`, `vecCov_attackObsSeq`,
  `vecSecondMoment_attackObsSeq`, `vecCrossCov_attackObsSeq_add_left`,
  `vecCrossCov_attackObsSeq_add_right`, `integral_attackObsSeq_add_mul_left`,
  `integral_attackObsSeq_mul_add_right`.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{subsec:system_model_normal}`, `\label{eqn:state_eqn}`, `\label{eqn:obj_eqn}`:
  `watermarkStateStep`, `watermarkObs`.
- `\label{eqn:kalman_gain}`, `\label{eqn:P}`: `IsStabilizingFilterDARE`,
  `kalmanCovarianceStep_eq_riccatiStep_transpose`,
  `isStabilizingFilterDARE_iff_isStabilizingDARE_transpose`,
  `existsUnique_isStabilizingFilterDARE`, `existsUnique_isStabilizingFilterDARE_of_posDef`,
  `IsStabilizingFilterDARE.isSchurStable_one_sub_mul`.
- `\label{eqn:opt_u}`, `\label{eqn:L}`, `\label{eqn:S}`, `\label{eqn:add_ek}`:
  `watermarkLqrGain`, `add_mul_watermarkLqrGain`, `isSchurStable_add_mul_watermarkLqrGain`,
  `watermarkedControl`.
- `\label{subsec:attack_strategy}`, `\label{eqn:hidden_states_main}`, `\label{eqn:czo}`,
  `\label{eqn:Ezz_k0}`, `\label{eqn:Exa_infty}`: `attackObsSeq`, `attackObsSeq_add`,
  `attackObsCov`, `attackObsCov_lyapunov`, `eq_attackObsCov_of_lyapunov`,
  `vecCov_attackObsSeq`, `vecCrossCov_attackObsSeq_add_left`,
  `vecCrossCov_attackObsSeq_add_right`, `integral_attackObsSeq_add_mul_left`,
  `integral_attackObsSeq_mul_add_right`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace Papers.arxiv_2101_01466

section PrivateHelpers

private lemma pow_succ_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℝ) (k : ℕ) : (N * M) ^ (k + 1) = N * (M * N) ^ k * M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (N * M) (k + 1), ih, pow_succ (M * N) k]
    simp only [Matrix.mul_assoc]

private lemma isSchurStable_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℝ} (h : (M * N).IsSchurStable) : (N * M).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at h ⊢
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hlim : Tendsto (fun k : ℕ ↦ N * (M * N) ^ k * M) atTop (𝓝 (N * 0 * M)) :=
    (h.const_mul N).mul_const M
  rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
  exact hlim.congr fun k ↦ (pow_succ_mul_comm M N k).symm

end PrivateHelpers

/-! ### Normal LQG Plant, Steady-State Filter DARE, and Watermarked Control -/

section NormalPlantAndObs
variable {nx np nm : Type*} [Fintype nx]

/-- One-step linear plant state transition $x_{k+1} = A x_k + B u_k + w_k$. -/
def watermarkStateStep [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (x : nx → ℝ) (u : np → ℝ) (w : nx → ℝ) : nx → ℝ :=
  A *ᵥ x + B *ᵥ u + w

/-- Definitional unfolding of `watermarkStateStep`. -/
theorem watermarkStateStep_def [Fintype np] (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ)
    (x : nx → ℝ) (u : np → ℝ) (w : nx → ℝ) :
    watermarkStateStep A B x u w = A *ᵥ x + B *ᵥ u + w := by rfl

/-- Coordinate evaluation of `watermarkStateStep`. -/
@[simp, grind =] lemma watermarkStateStep_apply [Fintype np] (A : Matrix nx nx ℝ)
    (B : Matrix nx np ℝ) (x : nx → ℝ) (u : np → ℝ) (w : nx → ℝ) (i : nx) :
    watermarkStateStep A B x u w i = (A *ᵥ x) i + (B *ᵥ u) i + w i := by rfl

/-- Linear sensor measurement map $y_k = C x_k + v_k$. -/
def watermarkObs (C : Matrix nm nx ℝ) (x : nx → ℝ) (v : nm → ℝ) : nm → ℝ :=
  C *ᵥ x + v

/-- Definitional unfolding of `watermarkObs`. -/
theorem watermarkObs_def (C : Matrix nm nx ℝ) (x : nx → ℝ) (v : nm → ℝ) :
    watermarkObs C x v = C *ᵥ x + v := by rfl

/-- Coordinate evaluation of `watermarkObs`. -/
@[simp, grind =] lemma watermarkObs_apply (C : Matrix nm nx ℝ) (x : nx → ℝ)
    (v : nm → ℝ) (i : nm) :
    watermarkObs C x v i = (C *ᵥ x) i + v i := by rfl

end NormalPlantAndObs

section FilterDARE
variable {nx nm nw : Type*} [Fintype nx]

/-- Duality between `Matrix.lqrControlHessian Cᵀ R P` and `kalmanInnovCov C R P`. -/
theorem lqrControlHessian_transpose_eq_kalmanInnovCov (C : Matrix nm nx ℝ)
    (R : Matrix nm nm ℝ) (P : Matrix nx nx ℝ) :
    Matrix.lqrControlHessian Cᵀ R P = kalmanInnovCov C R P := by
  rw [Matrix.lqrControlHessian_def, kalmanInnovCov_def, Matrix.transpose_transpose, add_comm]

section FintypeObs
variable [Fintype nm] [DecidableEq nm]

/-- Forward Kalman–Riccati operator `kalmanCovarianceStep A C Q R P` coincides identically with
the dual backward LQR Riccati operator `Matrix.riccatiStep Aᵀ Cᵀ Q R P`. -/
theorem kalmanCovarianceStep_eq_riccatiStep_transpose (A : Matrix nx nx ℝ) (C : Matrix nm nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nm nm ℝ) (P : Matrix nx nx ℝ) :
    kalmanCovarianceStep A C Q R P = Matrix.riccatiStep Aᵀ Cᵀ Q R P := by
  rw [kalmanCovarianceStep_def, Matrix.riccatiStep_def,
    lqrControlHessian_transpose_eq_kalmanInnovCov, kalmanInnovCov_def,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm (A * P * Aᵀ) Q]
  simp only [Matrix.mul_assoc]

/-- For symmetric `P` and `R`, `(kalmanFilterGain C R P)ᵀ * Aᵀ = Matrix.lqrGain Aᵀ Cᵀ R P`. -/
theorem transpose_kalmanFilterGain_mul_transpose_eq_lqrGain (A : Matrix nx nx ℝ)
    (C : Matrix nm nx ℝ) {R : Matrix nm nm ℝ} {P : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) :
    (kalmanFilterGain C R P)ᵀ * Aᵀ = Matrix.lqrGain Aᵀ Cᵀ R P := by
  have hS_symm : (kalmanInnovCov C R P).IsSymm := by
    rw [← lqrControlHessian_transpose_eq_kalmanInnovCov]
    exact Matrix.isSymm_lqrControlHessian Cᵀ hR hP
  rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.lqrGain_def,
    lqrControlHessian_transpose_eq_kalmanInnovCov, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hS_symm.eq, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq]
  simp only [Matrix.mul_assoc]

section DecidableState
variable [DecidableEq nx]

/-- For symmetric `P` and `R`, `(A * (1 - kalmanFilterGain C R P * C))ᵀ` equals the dual
closed-loop LQR matrix `Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P`. -/
theorem transpose_mul_one_sub_kalmanFilterGain_mul (A : Matrix nx nx ℝ) (C : Matrix nm nx ℝ)
    {R : Matrix nm nm ℝ} {P : Matrix nx nx ℝ} (hR : R.IsSymm) (hP : P.IsSymm) :
    (A * (1 - kalmanFilterGain C R P * C))ᵀ = Aᵀ - Cᵀ * Matrix.lqrGain Aᵀ Cᵀ R P := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc Cᵀ _ Aᵀ,
    transpose_kalmanFilterGain_mul_transpose_eq_lqrGain A C hR hP]

/-- Predicate stating that `P : Matrix nx nx ℝ` is a **stabilizing steady-state Kalman filter
DARE solution** for `(A, C, Q, R)`. -/
def IsStabilizingFilterDARE (A : Matrix nx nx ℝ) (C : Matrix nm nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nm nm ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosSemidef ∧ kalmanCovarianceStep A C Q R P = P ∧
    (A * (1 - kalmanFilterGain C R P * C)).IsSchurStable

/-- Definitional unfolding of `IsStabilizingFilterDARE`. -/
theorem isStabilizingFilterDARE_def (A : Matrix nx nx ℝ) (C : Matrix nm nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nm nm ℝ) (P : Matrix nx nx ℝ) :
    IsStabilizingFilterDARE A C Q R P =
      (P.PosSemidef ∧ kalmanCovarianceStep A C Q R P = P ∧
        (A * (1 - kalmanFilterGain C R P * C)).IsSchurStable) := by rfl

/-- Simp equivalence for `IsStabilizingFilterDARE`. -/
@[simp, grind =] lemma isStabilizingFilterDARE_iff {A : Matrix nx nx ℝ} {C : Matrix nm nx ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix nm nm ℝ} {P : Matrix nx nx ℝ} :
    IsStabilizingFilterDARE A C Q R P ↔
      P.PosSemidef ∧ kalmanCovarianceStep A C Q R P = P ∧
        (A * (1 - kalmanFilterGain C R P * C)).IsSchurStable := by rfl

/-- **Filter–regulator DARE transpose duality**: for symmetric `R`, `IsStabilizingFilterDARE` for
`(A, C, Q, R, P)` is equivalent to `Matrix.IsStabilizingDARE Aᵀ Cᵀ Q R P`. -/
theorem isStabilizingFilterDARE_iff_isStabilizingDARE_transpose
    {A : Matrix nx nx ℝ} {C : Matrix nm nx ℝ} {Q : Matrix nx nx ℝ}
    {R : Matrix nm nm ℝ} {P : Matrix nx nx ℝ} (hR : R.IsSymm) :
    IsStabilizingFilterDARE A C Q R P ↔ Matrix.IsStabilizingDARE Aᵀ Cᵀ Q R P := by
  rw [isStabilizingFilterDARE_iff, Matrix.isStabilizingDARE_iff,
    kalmanCovarianceStep_eq_riccatiStep_transpose]
  refine and_congr_right fun hP ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.isSchurStable_transpose_iff,
    transpose_mul_one_sub_kalmanFilterGain_mul A C hR hP.isHermitian.isSymm]

/-- **Existence and uniqueness of the stabilizing Kalman filter DARE solution**: when `R.PosDef`,
`(A, C)` is detectable, and `(Aᵀ, G)` is detectable, there exists a unique `P` satisfying
`IsStabilizingFilterDARE A C (Gᵀ * G) R P`. -/
theorem existsUnique_isStabilizingFilterDARE [Fintype nw]
    {A : Matrix nx nx ℝ} {C : Matrix nm nx ℝ} {G : Matrix nw nx ℝ} {R : Matrix nm nm ℝ}
    (hR : R.PosDef) (hdet : Matrix.IsDetectable A C) (hdetQ : Matrix.IsDetectable Aᵀ G) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterDARE A C (Gᵀ * G) R P := by
  simp_rw [isStabilizingFilterDARE_iff_isStabilizingDARE_transpose hR.isHermitian.isSymm]
  exact Matrix.existsUnique_isStabilizingDARE hR
    (Matrix.isDetectable_iff_isStabilizable_transpose.mp hdet) hdetQ

open scoped MatrixOrder in
/-- **Existence and uniqueness of the stabilizing Kalman filter DARE solution under positive
definite process noise**: if `Q.PosDef`, `R.PosDef`, and `(A, C)` is detectable, there exists a
unique `P` satisfying `IsStabilizingFilterDARE A C Q R P`. -/
theorem existsUnique_isStabilizingFilterDARE_of_posDef
    {A : Matrix nx nx ℝ} {C : Matrix nm nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix nm nm ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hdet : Matrix.IsDetectable A C) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterDARE A C Q R P := by
  let G : Matrix nx nx ℝ := CFC.sqrt Q
  have hG_symm : G.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.isSymm
  have hGtG : Gᵀ * G = Q := by
    rw [hG_symm.eq]
    exact CFC.sqrt_mul_sqrt_self Q (Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef)
  have hG_det : IsUnit G.det := isUnit_iff_ne_zero.mpr (by
    rw [hQ.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hQ.det_pos.le]
    exact (Real.sqrt_pos.mpr hQ.det_pos).ne')
  have hdetG : Matrix.IsDetectable Aᵀ G := Matrix.isDetectable_iff.mpr ⟨Aᵀ * G⁻¹, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_det, Matrix.mul_one, sub_self]
    exact Matrix.isSchurStable_zero⟩
  rw [← hGtG]
  exact existsUnique_isStabilizingFilterDARE hR hdet hdetG

/-- If `P` solves `IsStabilizingFilterDARE A C Q R P`, then the filtered estimation error
transition matrix `(1 - kalmanFilterGain C R P * C) * A` is also Schur stable. -/
theorem IsStabilizingFilterDARE.isSchurStable_one_sub_mul
    {A : Matrix nx nx ℝ} {C : Matrix nm nx ℝ} {Q : Matrix nx nx ℝ}
    {R : Matrix nm nm ℝ} {P : Matrix nx nx ℝ} (hP : IsStabilizingFilterDARE A C Q R P) :
    ((1 - kalmanFilterGain C R P * C) * A).IsSchurStable :=
  isSchurStable_mul_comm (isStabilizingFilterDARE_iff.mp hP).2.2

end DecidableState
end FintypeObs
end FilterDARE

section WatermarkControlLaw
variable {nx np : Type*} [Fintype nx]

/-- Signed LQR feedback gain $L = -(B^\top S B + U)^{-1} B^\top S A = -K^\star(A, B, U, S)$. -/
noncomputable def watermarkLqrGain [Fintype np] [DecidableEq np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (U : Matrix np np ℝ) (S : Matrix nx nx ℝ) :
    Matrix np nx ℝ :=
  -Matrix.lqrGain A B U S

/-- Definitional unfolding of `watermarkLqrGain`. -/
theorem watermarkLqrGain_def [Fintype np] [DecidableEq np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (U : Matrix np np ℝ) (S : Matrix nx nx ℝ) :
    watermarkLqrGain A B U S = -Matrix.lqrGain A B U S := by rfl

/-- Entry `(i, j)` of `watermarkLqrGain`. -/
@[simp, grind =] lemma watermarkLqrGain_apply [Fintype np] [DecidableEq np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (U : Matrix np np ℝ) (S : Matrix nx nx ℝ)
    (i : np) (j : nx) :
    watermarkLqrGain A B U S i j = -Matrix.lqrGain A B U S i j := by rfl

/-- Closed-loop matrix identity $A + B L = A - B K^\star$ for `watermarkLqrGain`. -/
theorem add_mul_watermarkLqrGain [Fintype np] [DecidableEq np]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (U : Matrix np np ℝ) (S : Matrix nx nx ℝ) :
    A + B * watermarkLqrGain A B U S = A - B * Matrix.lqrGain A B U S := by
  rw [watermarkLqrGain_def, Matrix.mul_neg, sub_eq_add_neg]

/-- If `S` solves `Matrix.IsStabilizingDARE A B W U S`, then `A + B * watermarkLqrGain A B U S`
is Schur stable. -/
theorem isSchurStable_add_mul_watermarkLqrGain [DecidableEq nx] [Fintype np] [DecidableEq np]
    {A : Matrix nx nx ℝ} {B : Matrix nx np ℝ} {W : Matrix nx nx ℝ}
    {U : Matrix np np ℝ} {S : Matrix nx nx ℝ} (hS : Matrix.IsStabilizingDARE A B W U S) :
    (A + B * watermarkLqrGain A B U S).IsSchurStable := by
  rw [add_mul_watermarkLqrGain]
  exact (Matrix.isStabilizingDARE_iff.mp hS).2.2

/-- Physical watermarking control law $u_k = L \hat{x}_{k|k} + e_k$. -/
def watermarkedControl (L : Matrix np nx ℝ) (xhat : nx → ℝ) (e : np → ℝ) : np → ℝ :=
  L *ᵥ xhat + e

/-- Definitional unfolding of `watermarkedControl`. -/
theorem watermarkedControl_def (L : Matrix np nx ℝ) (xhat : nx → ℝ) (e : np → ℝ) :
    watermarkedControl L xhat e = L *ᵥ xhat + e := by rfl

/-- Coordinate evaluation of `watermarkedControl`. -/
@[simp, grind =] lemma watermarkedControl_apply (L : Matrix np nx ℝ) (xhat : nx → ℝ)
    (e : np → ℝ) (i : np) :
    watermarkedControl L xhat e i = (L *ᵥ xhat) i + e i := by rfl

/-- With zero watermark `e = 0`, `watermarkedControl` reduces to linear feedback `L *ᵥ xhat`. -/
@[simp, grind =] lemma watermarkedControl_zero (L : Matrix np nx ℝ) (xhat : nx → ℝ) :
    watermarkedControl L xhat 0 = L *ᵥ xhat := by
  simp [watermarkedControl_def]

end WatermarkControlLaw

/-! ### Stationary Deception Attack Observation Process -/

section AttackObservationProcess
variable {nm : Type*} [Fintype nm]

/-- Adversary deception observation trajectory $z_0$, $z_{k+1} = A_a z_k + w_{a,k}$. -/
def attackObsSeq (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ) (wa : ℕ → nm → ℝ) : ℕ → nm → ℝ
  | 0 => z₀
  | k + 1 => Aa *ᵥ attackObsSeq Aa z₀ wa k + wa k

/-- Initial condition `attackObsSeq Aa z₀ wa 0 = z₀`. -/
@[simp, grind =] lemma attackObsSeq_zero (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) :
    attackObsSeq Aa z₀ wa 0 = z₀ := by rfl

/-- One-step recursion for `attackObsSeq`. -/
@[simp, grind =] lemma attackObsSeq_succ (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) (k : ℕ) :
    attackObsSeq Aa z₀ wa (k + 1) = Aa *ᵥ attackObsSeq Aa z₀ wa k + wa k := by rfl

/-- Recursor form of `attackObsSeq`. -/
theorem attackObsSeq_def (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ) (wa : ℕ → nm → ℝ) :
    attackObsSeq Aa z₀ wa = Nat.rec z₀ (fun k zk ↦ Aa *ᵥ zk + wa k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [attackObsSeq_succ, ih]

/-- Multi-step closed-form unrolling of `attackObsSeq` from epoch `k` to `k + d`. -/
theorem attackObsSeq_add [DecidableEq nm] (Aa : Matrix nm nm ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) (k d : ℕ) :
    attackObsSeq Aa z₀ wa (k + d) = (Aa ^ d) *ᵥ attackObsSeq Aa z₀ wa k +
      ∑ j ∈ Finset.range d, (Aa ^ (d - 1 - j)) *ᵥ wa (k + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, attackObsSeq_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Matrix.one_mulVec, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < d := Finset.mem_range.mp hj
    rw [Matrix.mulVec_mulVec, ← pow_succ', show d - 1 - j + 1 = d - j by omega]

section AttackStationaryCovariance
variable [DecidableEq nm]

/-- Stationary fake-observation covariance $E_{zz}(0) = \sum_{k=0}^\infty A_a^k Q_a (A_a^\top)^k$,
defined as `Matrix.steinSeries Aaᵀ Qa`. -/
noncomputable def attackObsCov (Aa Qa : Matrix nm nm ℝ) : Matrix nm nm ℝ :=
  Matrix.steinSeries Aaᵀ Qa

/-- Definitional unfolding of `attackObsCov`. -/
theorem attackObsCov_def (Aa Qa : Matrix nm nm ℝ) :
    attackObsCov Aa Qa = Matrix.steinSeries Aaᵀ Qa := by rfl

/-- Entry `(i, j)` of `attackObsCov`. -/
@[simp, grind =] lemma attackObsCov_apply (Aa Qa : Matrix nm nm ℝ) (i j : nm) :
    attackObsCov Aa Qa i j = Matrix.steinSeries Aaᵀ Qa i j := by rfl

/-- When `Aa` is Schur stable, `attackObsCov Aa Qa` solves $A_a E_{zz}(0) A_a^\top + Q_a =
E_{zz}(0)$. -/
theorem attackObsCov_lyapunov {Aa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (Qa : Matrix nm nm ℝ) : Aa * attackObsCov Aa Qa * Aaᵀ + Qa = attackObsCov Aa Qa := by
  have hstein := hAa.transpose.steinLinearMap_steinSeries Qa
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← attackObsCov_def] at hstein
  have heq := sub_eq_iff_eq_add.mp hstein
  rwa [add_comm, eq_comm] at heq

/-- Uniqueness of the stationary attack covariance under `Aa.IsSchurStable`. -/
theorem eq_attackObsCov_of_lyapunov {Aa Qa E : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (hE : Aa * E * Aaᵀ + Qa = E) : E = attackObsCov Aa Qa := by
  rw [attackObsCov_def]
  refine hAa.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
  exact sub_eq_of_eq_add' hE.symm

/-- Symmetry of `attackObsCov Aa Qa` when `Aa` is Schur stable and `Qa` is symmetric. -/
theorem isSymm_attackObsCov {Aa Qa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (hQa : Qa.IsSymm) :
    (attackObsCov Aa Qa).IsSymm := by
  rw [attackObsCov_def]
  exact hAa.transpose.isSymm_steinSeries hQa

/-- Loewner dominance `attackObsCov Aa Qa - Qa ≥ 0` when `Aa` is Schur stable and `Qa ≥ 0`. -/
theorem posSemidef_attackObsCov_sub_self {Aa Qa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosSemidef) : (attackObsCov Aa Qa - Qa).PosSemidef := by
  rw [attackObsCov_def]
  exact hAa.transpose.posSemidef_steinSeries_sub_self hQa

/-- Positive semidefiniteness of `attackObsCov Aa Qa` when `Aa` is Schur stable and `Qa ≥ 0`. -/
theorem posSemidef_attackObsCov {Aa Qa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosSemidef) : (attackObsCov Aa Qa).PosSemidef := by
  rw [attackObsCov_def]
  exact hAa.transpose.posSemidef_steinSeries hQa

/-- Strict positive definiteness of `attackObsCov Aa Qa` when `Aa` is Schur stable and `Qa > 0`. -/
theorem posDef_attackObsCov {Aa Qa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable)
    (hQa : Qa.PosDef) : (attackObsCov Aa Qa).PosDef := by
  rw [attackObsCov_def]
  exact hAa.transpose.posDef_steinSeries hQa

end AttackStationaryCovariance

section AttackStationaryMoments
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma vecCrossCov_add_left {ι κ : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ)
    (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ A ω + B ω) Y = vecCrossCov μ A Y + vecCrossCov μ B Y := by
  ext i j
  change cov[(fun ω ↦ A ω i) + (fun ω ↦ B ω i), fun ω ↦ Y ω j; μ] =
    vecCrossCov μ A Y i j + vecCrossCov μ B Y i j
  rw [covariance_add_left (hA i) (hB i) (hY j), vecCrossCov_apply, vecCrossCov_apply]

private lemma vecCrossCov_mulVec_left {ι ι' κ : Type*} [Fintype ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] (M : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ M *ᵥ X ω) Y = M * vecCrossCov μ X Y := by
  ext i' j
  change cov[fun ω ↦ ∑ i, M i' i * X ω i, fun ω ↦ Y ω j; μ] = (M * vecCrossCov μ X Y) i' j
  rw [covariance_fun_sum_left (fun i ↦ (hX i).const_mul (M i' i)) (hY j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [covariance_const_mul_left, vecCrossCov_apply]

private lemma integral_mul_eq_vecCrossCov_of_vecMean_left_eq_zero {ι κ : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ)
    (hmean : vecMean μ X = 0) : (fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ) = vecCrossCov μ X Y := by
  ext i j
  have hcov := covariance_eq_sub (hX i) (hY j)
  have hXi : ∫ ω, X ω i ∂μ = 0 := by simpa [vecMean_apply] using congrFun hmean i
  rw [vecCrossCov_apply, hcov, hXi, zero_mul, sub_zero]
  rfl

/-- Coordinatewise $L^2(\mu)$ regularity of `attackObsSeq` at every epoch `k`. -/
theorem memLp_attackObsSeq {μ : Measure Ω} (Aa : Matrix nm nm ℝ) {z₀ : Ω → nm → ℝ}
    {wa : ℕ → Ω → nm → ℝ} (hz₀ : ∀ i, MemLp (fun ω ↦ z₀ ω i) 2 μ)
    (hwa : ∀ k i, MemLp (fun ω ↦ wa k ω i) 2 μ) (k : ℕ) (i : nm) :
    MemLp (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k i) 2 μ := by
  induction k generalizing i with
  | zero => exact hz₀ i
  | succ k ih =>
    simp_rw [attackObsSeq_succ]
    exact (memLp_mulVec Aa ih i).add (hwa k i)

/-- Zero-mean stationarity $\mathbb{E}[z_k] = 0$ of `attackObsSeq` at every epoch `k`. -/
theorem vecMean_attackObsSeq_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Aa : Matrix nm nm ℝ) {z₀ : Ω → nm → ℝ} {wa : ℕ → Ω → nm → ℝ}
    (hz₀ : ∀ i, MemLp (fun ω ↦ z₀ ω i) 2 μ) (hwa : ∀ k i, MemLp (fun ω ↦ wa k ω i) 2 μ)
    (hz₀_mean : vecMean μ z₀ = 0) (hwa_mean : ∀ k, vecMean μ (wa k) = 0) (k : ℕ) :
    vecMean μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k) = 0 := by
  induction k with
  | zero => exact hz₀_mean
  | succ k ih =>
    have hzk := fun i ↦ (memLp_attackObsSeq Aa hz₀ hwa k i).integrable one_le_two
    have hmul :=
      fun i ↦ (memLp_mulVec Aa (memLp_attackObsSeq Aa hz₀ hwa k) i).integrable one_le_two
    simp_rw [attackObsSeq_succ]
    rw [vecMean_add hmul (fun i ↦ (hwa k i).integrable one_le_two), vecMean_mulVec Aa hzk, ih,
      hwa_mean k, Matrix.mulVec_zero, add_zero]

/-- Causal uncorrelatedness between `attackObsSeq` at epoch `k` and shocks `wa j` (`k ≤ j`). -/
theorem isVecUncorrelated_attackObsSeq_noise {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Aa : Matrix nm nm ℝ) {z₀ : Ω → nm → ℝ} {wa : ℕ → Ω → nm → ℝ}
    (hz₀ : ∀ i, MemLp (fun ω ↦ z₀ ω i) 2 μ) (hwa : ∀ k i, MemLp (fun ω ↦ wa k ω i) 2 μ)
    (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂))
    {k j : ℕ} (hkj : k ≤ j) :
    IsVecUncorrelated μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k) (wa j) := by
  induction k with
  | zero => exact hz₀_uncorr j
  | succ k ih =>
    have hzk_lp := memLp_attackObsSeq Aa hz₀ hwa k
    simp_rw [attackObsSeq_succ]
    exact isVecUncorrelated_add_left (memLp_mulVec Aa hzk_lp) (hwa k) (hwa j)
      (isVecUncorrelated_mulVec_left hzk_lp (hwa j) (ih (by omega)) Aa)
      (hwa_uncorr k j (by omega))

section StationaryCovMoments
variable [DecidableEq nm] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Aa Qa : Matrix nm nm ℝ} (hAa : Aa.IsSchurStable) {z₀ : Ω → nm → ℝ} {wa : ℕ → Ω → nm → ℝ}
  (hz₀ : ∀ i, MemLp (fun ω ↦ z₀ ω i) 2 μ) (hwa : ∀ k i, MemLp (fun ω ↦ wa k ω i) 2 μ)
include hAa hz₀ hwa

/-- Stationary covariance `vecCov μ (z k) = attackObsCov Aa Qa` at every epoch `k`. -/
theorem vecCov_attackObsSeq (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k : ℕ) :
    vecCov μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k) = attackObsCov Aa Qa := by
  induction k with
  | zero => exact hz₀_cov
  | succ k ih =>
    have hzk_lp := memLp_attackObsSeq Aa hz₀ hwa k
    have huncorr := isVecUncorrelated_mulVec_left hzk_lp (hwa k)
      (isVecUncorrelated_attackObsSeq_noise Aa hz₀ hwa hz₀_uncorr hwa_uncorr le_rfl) Aa
    simp_rw [attackObsSeq_succ]
    rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec Aa hzk_lp) (hwa k) huncorr,
      vecCov_mulVec Aa hzk_lp, ih, hwa_cov k, attackObsCov_lyapunov hAa Qa]

/-- Stationary raw second moment `vecSecondMoment μ (z k) = attackObsCov Aa Qa` at epoch `k`. -/
theorem vecSecondMoment_attackObsSeq (hz₀_mean : vecMean μ z₀ = 0)
    (hwa_mean : ∀ k, vecMean μ (wa k) = 0) (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k : ℕ) :
    vecSecondMoment μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k) =
      attackObsCov Aa Qa := by
  rw [vecSecondMoment_eq_secondMomentMatrix (memLp_attackObsSeq Aa hz₀ hwa k),
    vecMean_attackObsSeq_eq_zero Aa hz₀ hwa hz₀_mean hwa_mean k,
    vecCov_attackObsSeq hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr k]
  ext i j
  simp [secondMomentMatrix_apply]

/-- Lag-$d$ cross-covariance $\mathrm{Cov}(z_{k+d}, z_k) = A_a^d E_{zz}(0)$ of `attackObsSeq`. -/
theorem vecCrossCov_attackObsSeq_add_left (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k d : ℕ) :
    vecCrossCov μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) (k + d))
      (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k) = (Aa ^ d) * attackObsCov Aa Qa := by
  induction d with
  | zero => simp [vecCov_attackObsSeq hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr k]
  | succ d ih =>
    have hzk_lp := memLp_attackObsSeq Aa hz₀ hwa k
    have hzkd_lp := memLp_attackObsSeq Aa hz₀ hwa (k + d)
    have huncorr := (isVecUncorrelated_attackObsSeq_noise Aa hz₀ hwa hz₀_uncorr hwa_uncorr
      (Nat.le_add_right k d)).symm
    rw [← add_assoc]
    simp_rw [attackObsSeq_succ]
    rw [vecCrossCov_add_left (memLp_mulVec Aa hzkd_lp) (hwa (k + d)) hzk_lp,
      vecCrossCov_mulVec_left Aa hzkd_lp hzk_lp,
      vecCrossCov_eq_zero_of_isVecUncorrelated huncorr, add_zero, ih, ← Matrix.mul_assoc,
      ← pow_succ']

/-- Transpose lag-$d$ cross-covariance $\mathrm{Cov}(z_k, z_{k+d}) = E_{zz}(0) (A_a^\top)^d$. -/
theorem vecCrossCov_attackObsSeq_add_right (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k d : ℕ) :
    vecCrossCov μ (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k)
      (fun ω ↦ attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) (k + d)) =
      attackObsCov Aa Qa * (Aaᵀ ^ d) := by
  have hsymm : (attackObsCov Aa Qa).IsSymm := hz₀_cov ▸ isSymm_vecCov μ z₀
  rw [← vecCrossCov_transpose,
    vecCrossCov_attackObsSeq_add_left hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr k d,
    Matrix.transpose_mul, hsymm.eq, Matrix.transpose_pow]

/-- Raw lag-$d$ cross-moment $\mathbb{E}[z_{k+d} z_k^\top] = A_a^d E_{zz}(0)$ of zero-mean
stationary `attackObsSeq`. -/
theorem integral_attackObsSeq_add_mul_left (hz₀_mean : vecMean μ z₀ = 0)
    (hwa_mean : ∀ k, vecMean μ (wa k) = 0) (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k d : ℕ) :
    (fun i j ↦ ∫ ω, attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) (k + d) i *
        attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k j ∂μ) = (Aa ^ d) * attackObsCov Aa Qa := by
  rw [integral_mul_eq_vecCrossCov_of_vecMean_left_eq_zero
      (memLp_attackObsSeq Aa hz₀ hwa (k + d)) (memLp_attackObsSeq Aa hz₀ hwa k)
      (vecMean_attackObsSeq_eq_zero Aa hz₀ hwa hz₀_mean hwa_mean (k + d)),
    vecCrossCov_attackObsSeq_add_left hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr k d]

/-- Transpose raw lag-$d$ cross-moment $\mathbb{E}[z_k z_{k+d}^\top] = E_{zz}(0) (A_a^\top)^d$ of
zero-mean stationary `attackObsSeq`. -/
theorem integral_attackObsSeq_mul_add_right (hz₀_mean : vecMean μ z₀ = 0)
    (hwa_mean : ∀ k, vecMean μ (wa k) = 0) (hz₀_cov : vecCov μ z₀ = attackObsCov Aa Qa)
    (hwa_cov : ∀ k, vecCov μ (wa k) = Qa) (hz₀_uncorr : ∀ m, IsVecUncorrelated μ z₀ (wa m))
    (hwa_uncorr : ∀ m₁ m₂, m₁ ≠ m₂ → IsVecUncorrelated μ (wa m₁) (wa m₂)) (k d : ℕ) :
    (fun i j ↦ ∫ ω, attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) k i *
        attackObsSeq Aa (z₀ ω) (fun m ↦ wa m ω) (k + d) j ∂μ) =
      attackObsCov Aa Qa * (Aaᵀ ^ d) := by
  rw [integral_mul_eq_vecCrossCov_of_vecMean_left_eq_zero
      (memLp_attackObsSeq Aa hz₀ hwa k) (memLp_attackObsSeq Aa hz₀ hwa (k + d))
      (vecMean_attackObsSeq_eq_zero Aa hz₀ hwa hz₀_mean hwa_mean k),
    vecCrossCov_attackObsSeq_add_right hAa hz₀ hwa hz₀_cov hwa_cov hz₀_uncorr hwa_uncorr k d]

end StationaryCovMoments
end AttackStationaryMoments
end AttackObservationProcess

end Papers.arxiv_2101_01466

end
