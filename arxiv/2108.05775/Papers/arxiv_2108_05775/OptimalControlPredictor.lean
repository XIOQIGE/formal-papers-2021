module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Clairon, Adeline Samson, "Optimal
   control for parameter estimation in partially observed hypoelliptic stochastic differential
   equations", arXiv:2108.05775 (v1), https://arxiv.org/abs/2108.05775. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Topology.Instances.Matrix

/-!
# Optimal Control State Predictor and Block Riccati Derivation

Formalization under standard Lean axioms of the deterministic optimal control state predictor,
extended state-space Riccati recursion, completion of squares, uniqueness, continuity, and
observability characterization from Quentin Clairon and Adeline Samson, *Optimal control for
parameter estimation in partially observed hypoelliptic stochastic differential equations*
(`arXiv:2108.05775v1`, Sections 4.1–4.2.1).

All definitions and theorems are parameterized over general finite index types `ι` (state space
$\mathbb{R}^d$), `κ` (Brownian increment / control space $\mathbb{R}^{d_U}$), and `ο` (observation
space $\mathbb{R}^{d_o}$) on `EuclideanSpace ℝ ·`, allowing direct instantiation on block
hypoelliptic state spaces `Fin dV ⊕ Fin dU` without rank restrictions on the diffusion matrix
$\Gamma$ or observation matrix $C$.

## Main declarations

- **Affine controlled rollout and Tikhonov tracking cost**:
  `affineControlStep`, `affineControlRollout`, `unregularizedTrackingCost`,
  `unregularizedTrackingCost_one_indep_of_mul_eq_zero`,
  `neg_two_div_mul_sum_log_multivariateGaussianPDFReal`, `tikhonovControlCost`,
  `tikhonovControlCost_eq_unregularizedTrackingCost_add`, `truncatedTikhonovControlCost`,
  `truncatedTikhonovControlCost_one_indep`.
- **Extended state-space embedding (`ι ⊕ Unit`) and Block Riccati recursion**:
  `extTransMat`, `extStageCostMat`, `extDiffMat`, `controlPenaltyMat`, `extStateVec`,
  `riccatiGainInv`, `riccatiMatE`, `riccatiVecH`, `riccatiScalarAlpha`,
  `lqrCostToGoTV_ext_eq_fromBlocks`, `riccatiMatE_eq_lqrCostToGoTV`, `posSemidef_riccatiMatE`,
  `posDef_controlHessian_riccatiMatE`, `isUnit_controlHessian_riccatiMatE`.
- **Closed-loop predictor, completion of squares, uniqueness, and continuity**:
  `optimalControlFeedback`, `statePredictorFixedInit`, `optimalControlFixedInit`,
  `tikhonovControlCost_eq_completion_of_squares`, `tikhonovControlCost_optimalControlFixedInit`,
  `tikhonovControlCost_optimalControlFixedInit_le`, `tikhonovControlCost_eq_optimal_iff`,
  `continuous_optimalControlFixedInit`, `continuous_statePredictorFixedInit`.

## Source correspondence

- Section 4.1 (`Manuscript.tex`, lines 447–520): discrete affine state rollout
  `affineControlRollout`, unregularized trajectory-fitting objective `unregularizedTrackingCost`
  and its rank-deficient non-uniqueness, Gaussian increment log-density penalty, and
  Tikhonov-regularized control objective `tikhonovControlCost`.
- Section 4.2.1 (`Manuscript.tex`, lines 528–556): extended matrices on `ι ⊕ Unit`, block
  decomposition of the discrete Riccati recursion into `(riccatiMatE, riccatiVecH,
  riccatiScalarAlpha)`, closed-loop optimal control `optimalControlFixedInit`, state predictor
  `statePredictorFixedInit`, and continuity in parameters and observations.

## Formalization Notes

1. **Lower summation index and dummy index typo in the displayed Tikhonov cost**
   (`arXiv:2108.05775v1`, Section 4.1, lines 478 & 484, eq. `eq:OC_Cost_Regulator_Form`, and
   Section 4.2.2, line 570): the displayed sum writes $\sum_{j=1}^{n-1}$ (with summand indexed by
   $i$), whereas lines 466 & 474 sum stage errors over $i = 0, \dots, n$ and penalties over
   $i = 0, \dots, n-1$, and line 554 uses $E_0, h_0$ to obtain $\widehat{Z}_0 = -E_0^{-1} h_0$.
   Omitting $i = 0$ (`truncatedTikhonovControlCost`) leaves $u_0$ unpenalized and, for $n = 1$ with
   $C \Gamma_0 = 0$, makes every $u_0$ a global minimizer
   (`truncatedTikhonovControlCost_one_indep`).
2. **Identity matrix dimension in $G(E_{i+1})$ and backward Riccati index range**
   (`arXiv:2108.05775v1`, Section 4.2.1, lines 540 & 548): line 548 writes $\frac{1}{w} I_d$
   inside $G(E_{i+1}) = [\frac{1}{w} I_{d_U} + \Delta \Gamma(t_i)^\top E_{i+1} \Gamma(t_i)]^{-1}$,
   where $\Gamma(t_i)^\top E_{i+1} \Gamma(t_i)$ is $d_U \times d_U$, and line 540 states
   $i = n-1, \dots, 1$ whereas line 554 uses $E_0, h_0$. `riccatiGainInv`, `riccatiMatE`, and
   `riccatiVecH` use `1 : Matrix κ κ ℝ` and run down to $i = 0$.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_05775

/-! ### Private Euclidean and matrix quadratic-form helpers -/

section PrivateHelpers

private lemma nat_backward_ind {N : ℕ} {P : ℕ → Prop} (hge : ∀ t, N ≤ t → P t)
    (hstep : ∀ t, t < N → P (t + 1) → P t) : ∀ t, P t := by
  suffices ∀ d t, N - t = d → P t from fun t ↦ this (N - t) t rfl
  intro d; induction d with
  | zero => intro t ht; exact hge t (Nat.sub_eq_zero_iff_le.mp ht)
  | succ d ih => intro t ht; exact hstep t (by omega) (ih (t + 1) (by omega))

private lemma ofLp_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma euclidean_norm_sq_eq_dotProduct {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma posSemidef_transpose_mul_self_real {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self M

private lemma isSymm_transpose_mul_self_real {m n : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).IsSymm :=
  (posSemidef_transpose_mul_self_real M).isHermitian.isSymm

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma continuous_matrix_inv_of_isUnit {Ψ m : Type*} [TopologicalSpace Ψ]
    [Fintype m] [DecidableEq m] {M : Ψ → Matrix m m ℝ} (hM : Continuous M)
    (hUnit : ∀ ψ, IsUnit (M ψ)) : Continuous fun ψ ↦ (M ψ)⁻¹ := by
  have hdet_ne : ∀ ψ, (M ψ).det ≠ 0 := fun ψ ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M ψ)).mp (hUnit ψ))
  have heq : (fun ψ ↦ (M ψ)⁻¹) = fun ψ ↦ ((M ψ).det)⁻¹ • (M ψ).adjugate := by
    ext ψ i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (hM.matrix_det.inv₀ hdet_ne).smul hM.matrix_adjugate

private lemma continuous_toLp {Ψ n : Type*} [TopologicalSpace Ψ]
    {f : Ψ → n → ℝ} (hf : Continuous f) :
    Continuous fun ψ ↦ (WithLp.toLp 2 (f ψ) : EuclideanSpace ℝ n) :=
  (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp hf

private lemma continuous_ofLp {Ψ n : Type*} [TopologicalSpace Ψ]
    {f : Ψ → EuclideanSpace ℝ n} (hf : Continuous f) :
    Continuous fun ψ ↦ (f ψ).ofLp :=
  (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp hf

end PrivateHelpers

/-! ### Section 1: Discrete Affine Control Rollout and Tikhonov Tracking Cost -/

section AffineRolloutAndCost

variable {ι κ ο : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ο]

/-- One-step affine controlled Euler–Maruyama / pseudo-linear state update
$\tilde{Z}_{i+1} = A_i \tilde{Z}_i + \Delta r_i + \sqrt{\Delta}\,\Gamma_i u_i$ on
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def affineControlStep (Δ : ℝ) (A : Matrix ι ι ℝ)
    (r : EuclideanSpace ℝ ι) (Γ : Matrix ι κ ℝ) (z : EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  A.toEuclideanLin z + Δ • r + Real.sqrt Δ • Γ.toEuclideanLin u

/-- Definitional formula for `affineControlStep`. -/
theorem affineControlStep_def (Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (Γ : Matrix ι κ ℝ) (z : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ κ) :
    affineControlStep Δ A r Γ z u =
      A.toEuclideanLin z + Δ • r + Real.sqrt Δ • Γ.toEuclideanLin u := rfl

/-- Coordinatewise `ofLp` evaluation of `affineControlStep`. -/
@[simp, grind =]
lemma ofLp_affineControlStep (Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (Γ : Matrix ι κ ℝ) (z : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ κ) :
    (affineControlStep Δ A r Γ z u).ofLp =
      A *ᵥ z.ofLp + Δ • r.ofLp + Real.sqrt Δ • (Γ *ᵥ u.ofLp) := by
  simp [affineControlStep]

/-- Discrete-time controlled trajectory $\tilde{Z}_i(Z_0, u)$ starting at $\tilde{Z}_0 = z_0$ and
evolving via `affineControlStep` at each step $i$. -/
@[expose] noncomputable def affineControlRollout (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) : ℕ → EuclideanSpace ℝ ι
  | 0 => z₀
  | i + 1 => affineControlStep Δ (A i) (r i) (Γ i) (affineControlRollout Δ A r Γ z₀ u i) (u i)

/-- Structural recursion formula for `affineControlRollout`. -/
theorem affineControlRollout_def (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (z₀ : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ κ) :
    affineControlRollout Δ A r Γ z₀ u =
      Nat.rec z₀ (fun i zi ↦ affineControlStep Δ (A i) (r i) (Γ i) zi (u i)) := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => simp only [affineControlRollout, ih]

/-- Initial condition $\tilde{Z}_0(z_0, u) = z_0$ of `affineControlRollout`. -/
@[simp, grind =]
lemma affineControlRollout_zero (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (z₀ : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ κ) :
    affineControlRollout Δ A r Γ z₀ u 0 = z₀ := rfl

/-- One-step transition identity for `affineControlRollout` at step $i + 1$. -/
@[simp, grind =]
lemma affineControlRollout_succ (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (z₀ : EuclideanSpace ℝ ι) (u : ℕ → EuclideanSpace ℝ κ) (i : ℕ) :
    affineControlRollout Δ A r Γ z₀ u (i + 1) =
      affineControlStep Δ (A i) (r i) (Γ i) (affineControlRollout Δ A r Γ z₀ u i) (u i) := rfl

/-- Causality of `affineControlRollout`: $\tilde{Z}_i(z_0, u)$ depends on $u$ only through
$(u_0, \dots, u_{i-1})$. -/
theorem affineControlRollout_congr {Δ : ℝ} {A : ℕ → Matrix ι ι ℝ} {r : ℕ → EuclideanSpace ℝ ι}
    {Γ : ℕ → Matrix ι κ ℝ} {z₀ : EuclideanSpace ℝ ι} {u v : ℕ → EuclideanSpace ℝ κ} {i : ℕ}
    (huv : ∀ k < i, u k = v k) :
    affineControlRollout Δ A r Γ z₀ u i = affineControlRollout Δ A r Γ z₀ v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [affineControlRollout_succ, affineControlRollout_succ,
      ih (fun k hk ↦ huv k (Nat.lt_succ_of_lt hk)), huv i (Nat.lt_succ_self i)]

/-- Unregularized trajectory-fitting tracking cost
$\sum_{i=0}^n \|C \tilde{Z}_i(z_0, u) - Y_i\|_2^2$. -/
@[expose] noncomputable def unregularizedTrackingCost (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2

/-- Definitional formula for `unregularizedTrackingCost`. -/
theorem unregularizedTrackingCost_def (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    unregularizedTrackingCost Δ A r Γ C Y n z₀ u =
      ∑ i ∈ Finset.range (n + 1),
        ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 := rfl

/-- **Ill-posedness of unregularized trajectory fitting under hypoelliptic observation**: when
$C \Gamma_0 = 0$ and $n = 1$, `unregularizedTrackingCost` is completely independent of the control
sequence $u$. -/
theorem unregularizedTrackingCost_one_indep_of_mul_eq_zero (Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (z₀ : EuclideanSpace ℝ ι) (hCΓ : C * Γ 0 = 0)
    (u v : ℕ → EuclideanSpace ℝ κ) :
    unregularizedTrackingCost Δ A r Γ C Y 1 z₀ u =
      unregularizedTrackingCost Δ A r Γ C Y 1 z₀ v := by
  have hobs : ∀ w : EuclideanSpace ℝ κ,
      C.toEuclideanLin (affineControlStep Δ (A 0) (r 0) (Γ 0) z₀ w) =
        C.toEuclideanLin ((A 0).toEuclideanLin z₀ + Δ • r 0) := by
    intro w
    apply PiLp.ext; intro j
    have hmul : C *ᵥ (Γ 0 *ᵥ w.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, hCΓ, Matrix.zero_mulVec]
    simp [affineControlStep, map_add, map_smul, hmul]
  simp [unregularizedTrackingCost, Finset.sum_range_succ, hobs]

/-- When $C \Gamma_0 = 0$, $n = 1$, and `Nonempty κ`, `unregularizedTrackingCost` admits distinct
global minimizers with identical minimum value. -/
theorem exists_ne_isMinOn_unregularizedTrackingCost_one [Nonempty κ] (Δ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (z₀ : EuclideanSpace ℝ ι)
    (hCΓ : C * Γ 0 = 0) :
    ∃ u v : ℕ → EuclideanSpace ℝ κ, u 0 ≠ v 0 ∧
      IsMinOn (unregularizedTrackingCost Δ A r Γ C Y 1 z₀) Set.univ u ∧
      IsMinOn (unregularizedTrackingCost Δ A r Γ C Y 1 z₀) Set.univ v := by
  let k₀ : κ := Classical.arbitrary κ
  let u : ℕ → EuclideanSpace ℝ κ := 0
  let v : ℕ → EuclideanSpace ℝ κ := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro h
    have hk : (u 0).ofLp k₀ = (v 0).ofLp k₀ := congrArg (fun x ↦ x.ofLp k₀) h
    norm_num [u, v] at hk
  · intro w _
    exact (unregularizedTrackingCost_one_indep_of_mul_eq_zero Δ A r Γ C Y z₀ hCΓ u w).le
  · intro w _
    exact (unregularizedTrackingCost_one_indep_of_mul_eq_zero Δ A r Γ C Y z₀ hCΓ v w).le

/-- **Gaussian Brownian-increment log-density identity**: for standard $N(0, I)$ increments on
`EuclideanSpace ℝ κ`, scaling the joint log-density by $-2/w$ yields the $\ell_2$ control penalty
$(1/w) \sum_{i=0}^{n-1} \|u_i\|_2^2$ plus the constant $((n \cdot d_U) / w) \log(2\pi)$. -/
theorem neg_two_div_mul_sum_log_multivariateGaussianPDFReal (w : ℝ) (n : ℕ)
    (u : ℕ → EuclideanSpace ℝ κ) :
    -(2 / w) * ∑ i ∈ Finset.range n,
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix κ κ ℝ) (u i)) =
      (1 / w) * ∑ i ∈ Finset.range n, ‖u i‖ ^ 2 +
        ((n : ℝ) * (Fintype.card κ : ℝ) / w) * Real.log (2 * Real.pi) := by
  have hterm : ∀ x : EuclideanSpace ℝ κ,
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix κ κ ℝ) x) =
        -(Fintype.card κ : ℝ) / 2 * Real.log (2 * Real.pi) - ‖x‖ ^ 2 / 2 := by
    intro x
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hrpow : 0 < (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
    have hinner : ⟪x, (1 : Matrix κ κ ℝ).toEuclideanLin x⟫ = ‖x‖ ^ 2 := by
      have hid : (1 : Matrix κ κ ℝ).toEuclideanLin x = x := by
        apply PiLp.ext; intro j; simp
      rw [hid, real_inner_self_eq_norm_sq]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Matrix.det_one, Real.one_rpow, mul_one, sub_zero, inv_one, hinner,
      Real.log_mul hrpow.ne' (Real.exp_pos _).ne', Real.log_rpow h2pi, Real.log_exp]
    ring
  simp_rw [hterm]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

/-- Tikhonov-regularized deterministic optimal control cost
$C_w(u \mid Y; z_0) = \sum_{i=0}^{n-1} (\|C \tilde{Z}_i - Y_i\|_2^2 + \frac{1}{w}\|u_i\|_2^2) +
\|C \tilde{Z}_n - Y_n\|_2^2$. -/
@[expose] noncomputable def tikhonovControlCost (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) : ℝ :=
  (∑ i ∈ Finset.range n,
      (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
        (1 / w) * ‖u i‖ ^ 2)) +
    ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u n) - Y n‖ ^ 2

/-- Definitional formula for `tikhonovControlCost`. -/
theorem tikhonovControlCost_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ u =
      (∑ i ∈ Finset.range n,
          (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
            (1 / w) * ‖u i‖ ^ 2)) +
        ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u n) - Y n‖ ^ 2 := rfl

/-- Decomposition of `tikhonovControlCost` into `unregularizedTrackingCost` plus the Tikhonov
control norm penalty $(1/w) \sum_{i=0}^{n-1} \|u_i\|_2^2$. -/
theorem tikhonovControlCost_eq_unregularizedTrackingCost_add (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ u =
      unregularizedTrackingCost Δ A r Γ C Y n z₀ u +
        (1 / w) * ∑ i ∈ Finset.range n, ‖u i‖ ^ 2 := by
  rw [tikhonovControlCost_def, unregularizedTrackingCost_def, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_range_succ]
  ring

/-- Literal truncated control cost starting the stage sum at $i = 1$ (`Finset.Ico 1 n`), recorded
to formalize the summation-range discrepancy at $i = 0$. -/
@[expose] noncomputable def truncatedTikhonovControlCost (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 n,
      (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
        (1 / w) * ‖u i‖ ^ 2)) +
    ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u n) - Y n‖ ^ 2

/-- Definitional formula for `truncatedTikhonovControlCost`. -/
theorem truncatedTikhonovControlCost_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    truncatedTikhonovControlCost w Δ A r Γ C Y n z₀ u =
      (∑ i ∈ Finset.Ico 1 n,
          (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
            (1 / w) * ‖u i‖ ^ 2)) +
        ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u n) - Y n‖ ^ 2 := rfl

/-- **Summation-index discrepancy witness (non-uniqueness at $n = 1$)**: on the two-dimensional
hypoelliptic state space `Fin 2` ($d_V = 1, d_U = 1$) with $C = [1, 0]$, $\Gamma_i = [0, 1]^\top$,
$w = 1$, and $\Delta = 1$, `truncatedTikhonovControlCost` at horizon $n = 1$ is independent of $u$,
so every control sequence is a global minimizer. -/
theorem truncatedTikhonovControlCost_one_indep (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (Y : ℕ → EuclideanSpace ℝ (Fin 1))
    (z₀ : EuclideanSpace ℝ (Fin 2)) (u v : ℕ → EuclideanSpace ℝ (Fin 1)) :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Γ : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    truncatedTikhonovControlCost 1 1 A r Γ C Y 1 z₀ u =
      truncatedTikhonovControlCost 1 1 A r Γ C Y 1 z₀ v := by
  intro C Γ
  have hCΓ : C * Γ 0 = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [C, Γ, Matrix.mul_apply, Fin.sum_univ_two]
  have hobs : ∀ w : EuclideanSpace ℝ (Fin 1),
      C.toEuclideanLin (affineControlStep 1 (A 0) (r 0) (Γ 0) z₀ w) =
        C.toEuclideanLin ((A 0).toEuclideanLin z₀ + (1 : ℝ) • r 0) := by
    intro w
    apply PiLp.ext; intro j
    have hmul : C *ᵥ (Γ 0 *ᵥ w.ofLp) = 0 := by
      rw [Matrix.mulVec_mulVec, hCΓ, Matrix.zero_mulVec]
    simp [affineControlStep, map_add, hmul]
  simp [truncatedTikhonovControlCost, hobs]

end AffineRolloutAndCost

/-! ### Section 2: Extended State-Space Embedding (`ι ⊕ Unit`) and Block Riccati Derivation -/

section ExtendedRiccati

/-- Extended transition matrix $\overline{A}_i = \begin{pmatrix} A_i & \Delta r_i \\ 0 & 1
\end{pmatrix}$ on `ι ⊕ Unit`. -/
@[expose] def extTransMat {ι : Type*} (Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit (Δ • r.ofLp)) 0 1

/-- Definitional formula for `extTransMat`. -/
theorem extTransMat_def {ι : Type*} (Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) :
    extTransMat Δ A r = Matrix.fromBlocks A (Matrix.replicateCol Unit (Δ • r.ofLp)) 0 1 := rfl

/-- Extended stage cost matrix $Q_i = \begin{pmatrix} C^\top C & -C^\top Y_i \\ -Y_i^\top C &
\|Y_i\|_2^2 \end{pmatrix}$ on `ι ⊕ Unit`. -/
@[expose] noncomputable def extStageCostMat {ι ο : Type*} [Fintype ο] (C : Matrix ο ι ℝ)
    (y : EuclideanSpace ℝ ο) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Cᵀ * C) (Matrix.replicateCol Unit (-(Cᵀ *ᵥ y.ofLp)))
    (Matrix.replicateRow Unit (-(Cᵀ *ᵥ y.ofLp))) (Matrix.of fun _ _ ↦ ‖y‖ ^ 2)

/-- Definitional formula for `extStageCostMat`. -/
theorem extStageCostMat_def {ι ο : Type*} [Fintype ο] (C : Matrix ο ι ℝ)
    (y : EuclideanSpace ℝ ο) :
    extStageCostMat C y =
      Matrix.fromBlocks (Cᵀ * C) (Matrix.replicateCol Unit (-(Cᵀ *ᵥ y.ofLp)))
        (Matrix.replicateRow Unit (-(Cᵀ *ᵥ y.ofLp))) (Matrix.of fun _ _ ↦ ‖y‖ ^ 2) := rfl

/-- Extended diffusion / control input matrix $\boldsymbol{\Gamma}_i = \begin{pmatrix}
\sqrt{\Delta}\,\Gamma_i \\ 0 \end{pmatrix}$ on `ι ⊕ Unit`. -/
@[expose] noncomputable def extDiffMat {ι κ : Type*} (Δ : ℝ) (Γ : Matrix ι κ ℝ) :
    Matrix (ι ⊕ Unit) κ ℝ :=
  Matrix.fromRows (Real.sqrt Δ • Γ) 0

/-- Definitional formula for `extDiffMat`. -/
theorem extDiffMat_def {ι κ : Type*} (Δ : ℝ) (Γ : Matrix ι κ ℝ) :
    extDiffMat Δ Γ = Matrix.fromRows (Real.sqrt Δ • Γ) 0 := rfl

/-- Control penalty matrix $P_i = \frac{1}{w} I_{d_U}$ on `κ`. -/
@[expose] noncomputable def controlPenaltyMat {κ : Type*} [DecidableEq κ] (w : ℝ) :
    Matrix κ κ ℝ :=
  (1 / w) • (1 : Matrix κ κ ℝ)

/-- Definitional formula for `controlPenaltyMat`. -/
theorem controlPenaltyMat_def {κ : Type*} [DecidableEq κ] (w : ℝ) :
    (controlPenaltyMat w : Matrix κ κ ℝ) = (1 / w) • (1 : Matrix κ κ ℝ) := rfl

/-- Extended state vector $(z^\top, 1)^\top \in \mathbb{R}^{\iota \oplus \mathrm{Unit}}$. -/
@[expose] def extStateVec {ι : Type*} (z : EuclideanSpace ℝ ι) : ι ⊕ Unit → ℝ :=
  Sum.elim z.ofLp (fun _ ↦ 1)

/-- Definitional formula for `extStateVec`. -/
theorem extStateVec_def {ι : Type*} (z : EuclideanSpace ℝ ι) :
    extStateVec z = Sum.elim z.ofLp (fun _ ↦ 1) := rfl

/-- Factorization $Q_i = M_i^\top M_i$ where $M_i = \begin{pmatrix} C & -Y_i \end{pmatrix}$. -/
private lemma extStageCostMat_eq_transpose_mul {ι ο : Type*} [Fintype ο]
    (C : Matrix ο ι ℝ) (y : EuclideanSpace ℝ ο) :
    extStageCostMat C y =
      (Matrix.fromCols C (Matrix.replicateCol Unit (-y.ofLp)))ᵀ *
        Matrix.fromCols C (Matrix.replicateCol Unit (-y.ofLp)) := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  ext (i | _) (j | _)
  · rfl
  · simp [extStageCostMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [extStageCostMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · simp [extStageCostMat, Matrix.mul_apply, euclidean_norm_sq_eq_dotProduct, dotProduct]

/-- Symmetry of `extStageCostMat C y`. -/
theorem isSymm_extStageCostMat {ι ο : Type*} [Fintype ο] (C : Matrix ο ι ℝ)
    (y : EuclideanSpace ℝ ο) : (extStageCostMat C y).IsSymm := by
  rw [extStageCostMat_eq_transpose_mul]
  exact isSymm_transpose_mul_self_real _

/-- Positive semidefiniteness of `extStageCostMat C y`. -/
theorem posSemidef_extStageCostMat {ι ο : Type*} [Fintype ο] (C : Matrix ο ι ℝ)
    (y : EuclideanSpace ℝ ο) : (extStageCostMat C y).PosSemidef := by
  rw [extStageCostMat_eq_transpose_mul]
  exact posSemidef_transpose_mul_self_real _

/-- Symmetry of `controlPenaltyMat w`. -/
theorem isSymm_controlPenaltyMat {κ : Type*} [DecidableEq κ] (w : ℝ) :
    (controlPenaltyMat w : Matrix κ κ ℝ).IsSymm := by
  rw [controlPenaltyMat_def]
  exact Matrix.isSymm_one.smul _

/-- Strict positive definiteness of `controlPenaltyMat w` for $w > 0$. -/
theorem posDef_controlPenaltyMat {κ : Type*} [Finite κ] [DecidableEq κ] {w : ℝ} (hw : 0 < w) :
    (controlPenaltyMat w : Matrix κ κ ℝ).PosDef := by
  cases nonempty_fintype κ
  rw [controlPenaltyMat_def]
  exact Matrix.PosDef.one.smul (one_div_pos.mpr hw)

/-- Extended quadratic stage-cost identity
$(z^\top, 1)\,Q_i\,(z^\top, 1)^\top = \|C z - y\|_2^2$. -/
theorem extStateVec_dotProduct_extStageCostMat {ι ο : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ο] (C : Matrix ο ι ℝ) (y : EuclideanSpace ℝ ο) (z : EuclideanSpace ℝ ι) :
    extStateVec z ⬝ᵥ (extStageCostMat C y *ᵥ extStateVec z) = ‖C.toEuclideanLin z - y‖ ^ 2 := by
  let M := Matrix.fromCols C (Matrix.replicateCol Unit (-y.ofLp))
  have hMz : M *ᵥ extStateVec z = (C.toEuclideanLin z - y).ofLp := by
    ext j
    simp [M, extStateVec, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  rw [extStageCostMat_eq_transpose_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ Mᵀ _, Matrix.vecMul_transpose, hMz,
    euclidean_norm_sq_eq_dotProduct]

/-- Extended affine transition identity: `extStateVec` intertwines `affineControlStep` with linear
evolution under `(extTransMat, extDiffMat)`. -/
theorem extStateVec_affineControlStep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (Γ : Matrix ι κ ℝ)
    (z : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ κ) :
    extStateVec (affineControlStep Δ A r Γ z u) =
      extTransMat Δ A r *ᵥ extStateVec z + extDiffMat Δ Γ *ᵥ u.ofLp := by
  ext (i | _)
  · simp [extStateVec, extTransMat, extDiffMat, Matrix.fromBlocks_mulVec, Matrix.mulVec,
      dotProduct, Finset.mul_sum, add_assoc, mul_assoc]
  · simp [extStateVec, extTransMat, extDiffMat, Matrix.fromBlocks_mulVec]

section RiccatiRecursion

variable {ι κ ο : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ο]

/-- Inverse control-Hessian matrix
$G(E_{i+1}) = \left(\frac{1}{w} I_{d_U} + \Delta\,\Gamma_i^\top E_{i+1} \Gamma_i\right)^{-1}$ on
`κ`. -/
@[expose] noncomputable def riccatiGainInv (w Δ : ℝ) (Γ : Matrix ι κ ℝ)
    (E_next : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  ((1 / w) • (1 : Matrix κ κ ℝ) + Δ • (Γᵀ * E_next * Γ))⁻¹

/-- Definitional formula for `riccatiGainInv`. -/
theorem riccatiGainInv_def (w Δ : ℝ) (Γ : Matrix ι κ ℝ) (E_next : Matrix ι ι ℝ) :
    riccatiGainInv w Δ Γ E_next = ((1 / w) • (1 : Matrix κ κ ℝ) + Δ • (Γᵀ * E_next * Γ))⁻¹ := rfl

/-- Backward Riccati matrix sequence $E_i \in M_\iota(\mathbb{R})$ for $0 \le i \le n$, with
terminal value $E_n = C^\top C$ (and $C^\top C$ for $i \ge n$). -/
noncomputable def riccatiMatE (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (n : ℕ) (i : ℕ) : Matrix ι ι ℝ :=
  if _ : i < n then
    let E_next := riccatiMatE w Δ A Γ C n (i + 1)
    (A i)ᵀ * E_next * A i + Cᵀ * C -
      Δ • ((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ * E_next * A i)
  else Cᵀ * C
termination_by n - i

/-- Definitional piecewise formula for `riccatiMatE`. -/
theorem riccatiMatE_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (n i : ℕ) :
    riccatiMatE w Δ A Γ C n i =
      if i < n then
        let E_next := riccatiMatE w Δ A Γ C n (i + 1)
        (A i)ᵀ * E_next * A i + Cᵀ * C -
          Δ • ((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ * E_next * A i)
      else Cᵀ * C := by rw [riccatiMatE]; split_ifs <;> rfl

/-- Terminal evaluation of `riccatiMatE` for $i \ge n$. -/
theorem riccatiMatE_of_ge (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) {n i : ℕ} (hi : n ≤ i) :
    riccatiMatE w Δ A Γ C n i = Cᵀ * C := by
  rw [riccatiMatE_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi)

/-- Terminal condition $E_n = C^\top C$. -/
@[simp, grind =]
lemma riccatiMatE_self (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (n : ℕ) :
    riccatiMatE w Δ A Γ C n n = Cᵀ * C :=
  riccatiMatE_of_ge w Δ A Γ C le_rfl

/-- One-step backward recursion of `riccatiMatE` for $i < n$. -/
theorem riccatiMatE_of_lt (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) {n i : ℕ} (hi : i < n) :
    riccatiMatE w Δ A Γ C n i =
      let E_next := riccatiMatE w Δ A Γ C n (i + 1)
      (A i)ᵀ * E_next * A i + Cᵀ * C -
        Δ • ((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ * E_next * A i) := by
  rw [riccatiMatE_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Backward Riccati vector sequence $h_i \in \mathbb{R}^\iota$ for $0 \le i \le n$, with terminal
value $h_n = -C^\top Y_n$. -/
noncomputable def riccatiVecH (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (i : ℕ) :
    EuclideanSpace ℝ ι :=
  if _ : i < n then
    let E_next := riccatiMatE w Δ A Γ C n (i + 1)
    let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
    WithLp.toLp 2 (Δ • ((A i)ᵀ *ᵥ (E_next *ᵥ (r i).ofLp)) + (A i)ᵀ *ᵥ h_next.ofLp -
      Cᵀ *ᵥ (Y i).ofLp -
      Δ • (((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ) *ᵥ
        (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp))))
  else WithLp.toLp 2 (-(Cᵀ *ᵥ (Y n).ofLp))
termination_by n - i

/-- Definitional piecewise formula for `riccatiVecH`. -/
theorem riccatiVecH_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n i : ℕ) :
    riccatiVecH w Δ A r Γ C Y n i =
      if i < n then
        let E_next := riccatiMatE w Δ A Γ C n (i + 1)
        let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
        WithLp.toLp 2 (Δ • ((A i)ᵀ *ᵥ (E_next *ᵥ (r i).ofLp)) + (A i)ᵀ *ᵥ h_next.ofLp -
          Cᵀ *ᵥ (Y i).ofLp -
          Δ • (((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ) *ᵥ
            (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp))))
      else WithLp.toLp 2 (-(Cᵀ *ᵥ (Y n).ofLp)) := by rw [riccatiVecH]; split_ifs <;> rfl

/-- Terminal evaluation of `riccatiVecH` for $i \ge n$. -/
theorem riccatiVecH_of_ge (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) {n i : ℕ}
    (hi : n ≤ i) :
    riccatiVecH w Δ A r Γ C Y n i = WithLp.toLp 2 (-(Cᵀ *ᵥ (Y n).ofLp)) := by
  rw [riccatiVecH_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi)

/-- Terminal condition $h_n = -C^\top Y_n$. -/
@[simp, grind =]
lemma riccatiVecH_self (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) :
    riccatiVecH w Δ A r Γ C Y n n = WithLp.toLp 2 (-(Cᵀ *ᵥ (Y n).ofLp)) :=
  riccatiVecH_of_ge w Δ A r Γ C Y le_rfl

/-- One-step backward recursion of `riccatiVecH` for $i < n$. -/
theorem riccatiVecH_of_lt (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) {n i : ℕ}
    (hi : i < n) :
    riccatiVecH w Δ A r Γ C Y n i =
      let E_next := riccatiMatE w Δ A Γ C n (i + 1)
      let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
      WithLp.toLp 2 (Δ • ((A i)ᵀ *ᵥ (E_next *ᵥ (r i).ofLp)) + (A i)ᵀ *ᵥ h_next.ofLp -
        Cᵀ *ᵥ (Y i).ofLp -
        Δ • (((A i)ᵀ * E_next * Γ i * riccatiGainInv w Δ (Γ i) E_next * (Γ i)ᵀ) *ᵥ
          (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp)))) := by
  rw [riccatiVecH_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Backward Riccati scalar offset sequence $\alpha_i^d \in \mathbb{R}$ for $0 \le i \le n$, with
terminal value $\alpha_n^d = \|Y_n\|_2^2$ and backward update $F_3 + \|Y_i\|_2^2 - \Delta H_3$. -/
noncomputable def riccatiScalarAlpha (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (i : ℕ) : ℝ :=
  if _ : i < n then
    let E_next := riccatiMatE w Δ A Γ C n (i + 1)
    let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
    let α_next := riccatiScalarAlpha w Δ A r Γ C Y n (i + 1)
    let v := (Γ i)ᵀ *ᵥ (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp))
    Δ * ((r i).ofLp ⬝ᵥ (Δ • (E_next *ᵥ (r i).ofLp) + (2 : ℝ) • h_next.ofLp)) + α_next +
      ‖Y i‖ ^ 2 - Δ * (v ⬝ᵥ (riccatiGainInv w Δ (Γ i) E_next *ᵥ v))
  else ‖Y n‖ ^ 2
termination_by n - i

/-- Definitional piecewise formula for `riccatiScalarAlpha`. -/
theorem riccatiScalarAlpha_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n i : ℕ) :
    riccatiScalarAlpha w Δ A r Γ C Y n i =
      if i < n then
        let E_next := riccatiMatE w Δ A Γ C n (i + 1)
        let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
        let α_next := riccatiScalarAlpha w Δ A r Γ C Y n (i + 1)
        let v := (Γ i)ᵀ *ᵥ (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp))
        Δ * ((r i).ofLp ⬝ᵥ (Δ • (E_next *ᵥ (r i).ofLp) + (2 : ℝ) • h_next.ofLp)) + α_next +
          ‖Y i‖ ^ 2 - Δ * (v ⬝ᵥ (riccatiGainInv w Δ (Γ i) E_next *ᵥ v))
      else ‖Y n‖ ^ 2 := by rw [riccatiScalarAlpha]; split_ifs <;> rfl

/-- Terminal evaluation of `riccatiScalarAlpha` for $i \ge n$. -/
theorem riccatiScalarAlpha_of_ge (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) {n i : ℕ}
    (hi : n ≤ i) :
    riccatiScalarAlpha w Δ A r Γ C Y n i = ‖Y n‖ ^ 2 := by
  rw [riccatiScalarAlpha_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hi)

/-- Terminal condition $\alpha_n^d = \|Y_n\|_2^2$. -/
@[simp, grind =]
lemma riccatiScalarAlpha_self (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) :
    riccatiScalarAlpha w Δ A r Γ C Y n n = ‖Y n‖ ^ 2 :=
  riccatiScalarAlpha_of_ge w Δ A r Γ C Y le_rfl

/-- One-step backward recursion of `riccatiScalarAlpha` for $i < n$. -/
theorem riccatiScalarAlpha_of_lt (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) {n i : ℕ}
    (hi : i < n) :
    riccatiScalarAlpha w Δ A r Γ C Y n i =
      let E_next := riccatiMatE w Δ A Γ C n (i + 1)
      let h_next := riccatiVecH w Δ A r Γ C Y n (i + 1)
      let α_next := riccatiScalarAlpha w Δ A r Γ C Y n (i + 1)
      let v := (Γ i)ᵀ *ᵥ (h_next.ofLp + Δ • (E_next *ᵥ (r i).ofLp))
      Δ * ((r i).ofLp ⬝ᵥ (Δ • (E_next *ᵥ (r i).ofLp) + (2 : ℝ) • h_next.ofLp)) + α_next +
        ‖Y i‖ ^ 2 - Δ * (v ⬝ᵥ (riccatiGainInv w Δ (Γ i) E_next *ᵥ v)) := by
  rw [riccatiScalarAlpha_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Identification of `riccatiMatE` with `ProbabilityTheory.lqrCostToGoTV` on the homogeneous state
space `ι` for $\Delta \ge 0$. -/
theorem riccatiMatE_eq_lqrCostToGoTV (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (A : ℕ → Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    riccatiMatE w Δ A Γ C n i =
      ProbabilityTheory.lqrCostToGoTV A (fun k ↦ Real.sqrt Δ • Γ k) (fun _ ↦ Cᵀ * C)
        (fun _ ↦ controlPenaltyMat w) (Cᵀ * C) n i := by
  revert i
  refine nat_backward_ind (N := n) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [riccatiMatE_of_ge w Δ A Γ C hs, ProbabilityTheory.lqrCostToGoTV_of_ge _ _ _ _ _ hs]
  · rw [riccatiMatE_of_lt w Δ A Γ C hs, ProbabilityTheory.lqrCostToGoTV_of_lt _ _ _ _ _ hs, ← ih]
    set E := riccatiMatE w Δ A Γ C n (s + 1)
    have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
    have hH : Matrix.lqrControlHessian (Real.sqrt Δ • Γ s) (controlPenaltyMat w) E =
        (1 / w) • (1 : Matrix κ κ ℝ) + Δ • ((Γ s)ᵀ * E * Γ s) := by
      simp [Matrix.lqrControlHessian_def, controlPenaltyMat_def, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
    rw [Matrix.riccatiStep_def, hH, ← riccatiGainInv_def]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
      Matrix.mul_assoc]
    abel

/-- Symmetry of `riccatiMatE` at every step $i$ when $\Delta \ge 0$. -/
theorem isSymm_riccatiMatE (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (A : ℕ → Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    (riccatiMatE w Δ A Γ C n i).IsSymm := by
  rw [riccatiMatE_eq_lqrCostToGoTV w hΔ A Γ C n i]
  have hCTC : (Cᵀ * C).IsSymm := isSymm_transpose_mul_self_real C
  exact ProbabilityTheory.isSymm_lqrCostToGoTV A (fun k ↦ Real.sqrt Δ • Γ k)
    (fun _ _ ↦ hCTC) (fun _ _ ↦ isSymm_controlPenaltyMat w) hCTC i

/-- Positive semidefiniteness of `riccatiMatE` at every step $i$ when $w > 0$ and $\Delta \ge 0$,
without any rank assumption on $\Gamma_i$ or $C$. -/
theorem posSemidef_riccatiMatE {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ) (A : ℕ → Matrix ι ι ℝ)
    (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    (riccatiMatE w Δ A Γ C n i).PosSemidef := by
  rw [riccatiMatE_eq_lqrCostToGoTV w hΔ A Γ C n i]
  exact ProbabilityTheory.posSemidef_lqrCostToGoTV A (fun k ↦ Real.sqrt Δ • Γ k)
    (fun _ _ ↦ posSemidef_transpose_mul_self_real C)
    (fun _ _ ↦ posDef_controlPenaltyMat hw)
    (posSemidef_transpose_mul_self_real C) i

/-- **Unconditional positive definiteness of the Riccati control Hessian**: for $w > 0$ and
$\Delta \ge 0$, $\frac{1}{w} I_{d_U} + \Delta\,\Gamma_i^\top E_{i+1} \Gamma_i$ is strictly positive
definite without any rank assumption on $\Gamma_i$ or $C$. -/
theorem posDef_controlHessian_riccatiMatE {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    ((1 / w) • (1 : Matrix κ κ ℝ) +
      Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)).PosDef := by
  have hE := posSemidef_riccatiMatE hw hΔ A Γ C n (i + 1)
  have hH := Matrix.posDef_lqrControlHessian (Real.sqrt Δ • Γ i) (posDef_controlPenaltyMat hw) hE
  have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
  have heq : Matrix.lqrControlHessian (Real.sqrt Δ • Γ i) (controlPenaltyMat w)
      (riccatiMatE w Δ A Γ C n (i + 1)) =
      (1 / w) • (1 : Matrix κ κ ℝ) + Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i) := by
    simp [Matrix.lqrControlHessian_def, controlPenaltyMat_def, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  rwa [heq] at hH

/-- **Unconditional invertibility (`IsUnit`) of the Riccati control Hessian** for $w > 0$ and
$\Delta \ge 0$. -/
theorem isUnit_controlHessian_riccatiMatE {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    IsUnit ((1 / w) • (1 : Matrix κ κ ℝ) +
      Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)) :=
  (posDef_controlHessian_riccatiMatE hw hΔ A Γ C n i).isUnit

/-- Positive definiteness of `riccatiGainInv` for $w > 0$ and $\Delta \ge 0$. -/
theorem posDef_riccatiGainInv {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ) (n i : ℕ) :
    (riccatiGainInv w Δ (Γ i) (riccatiMatE w Δ A Γ C n (i + 1))).PosDef :=
  (posDef_controlHessian_riccatiMatE hw hΔ A Γ C n i).inv

/-- Symmetry of `riccatiGainInv` whenever `E_next` is symmetric. -/
private lemma isSymm_riccatiGainInv (w Δ : ℝ) (Γ : Matrix ι κ ℝ) {E_next : Matrix ι ι ℝ}
    (hE : E_next.IsSymm) : (riccatiGainInv w Δ Γ E_next).IsSymm := by
  have h1 : ((1 / w) • (1 : Matrix κ κ ℝ) + Δ • (Γᵀ * E_next * Γ)).IsSymm := by
    refine (Matrix.isSymm_one.smul _).add (Matrix.IsSymm.smul ?_ Δ)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hE.eq, Matrix.mul_assoc]
  exact h1.inv

omit [Fintype κ] in
private lemma lqrControlHessian_extDiffMat_fromBlocks (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (Γ : Matrix ι κ ℝ) (E : Matrix ι ι ℝ) (h : ι → ℝ) (α : ℝ) :
    Matrix.lqrControlHessian (extDiffMat Δ Γ) (controlPenaltyMat w)
        (Matrix.fromBlocks E (Matrix.replicateCol Unit h) (Matrix.replicateRow Unit h)
          (Matrix.of fun _ _ ↦ α)) =
      (1 / w) • (1 : Matrix κ κ ℝ) + Δ • (Γᵀ * E * Γ) := by
  have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
  rw [Matrix.lqrControlHessian_def, controlPenaltyMat_def, extDiffMat_def]
  ext a b
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  congr 1
  have hmul :
      ((Matrix.fromRows (Real.sqrt Δ • Γ) (0 : Matrix Unit κ ℝ))ᵀ *
          Matrix.fromBlocks E (Matrix.replicateCol Unit h) (Matrix.replicateRow Unit h)
            (Matrix.of fun _ _ ↦ α) *
          Matrix.fromRows (Real.sqrt Δ • Γ) (0 : Matrix Unit κ ℝ)) a b =
        Δ * (Γᵀ * E * Γ) a b := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.smul_apply, smul_eq_mul]
    calc
      (∑ x : ι, (∑ x_1 : ι, Real.sqrt Δ * Γ x_1 a * E x_1 x) * (Real.sqrt Δ * Γ x b))
        = ∑ x : ι, ∑ x_1 : ι, Δ * (Γ x_1 a * E x_1 x * Γ x b) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc
              Real.sqrt Δ * Γ k a * E k j * (Real.sqrt Δ * Γ j b)
                = (Real.sqrt Δ * Real.sqrt Δ) * (Γ k a * E k j * Γ j b) := by ring
              _ = Δ * (Γ k a * E k j * Γ j b) := by rw [hsq]
      _ = Δ * ∑ x : ι, ∑ x_1 : ι, Γ x_1 a * E x_1 x * Γ x b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = Δ * (Γᵀ * E * Γ) a b := by
            simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact hmul

/-- **Block Riccati Decomposition Theorem**: for $\Delta \ge 0$, the time-varying LQR cost-to-go
matrix on the extended state space `ι ⊕ Unit` decomposes at every step $i$ into the symmetric block
matrix formed by `riccatiMatE`, `riccatiVecH`, and `riccatiScalarAlpha`. -/
theorem lqrCostToGoTV_ext_eq_fromBlocks (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n i : ℕ) :
    ProbabilityTheory.lqrCostToGoTV (fun k ↦ extTransMat Δ (A k) (r k))
        (fun k ↦ extDiffMat Δ (Γ k)) (fun k ↦ extStageCostMat C (Y k))
        (fun _ ↦ controlPenaltyMat w) (extStageCostMat C (Y n)) n i =
      Matrix.fromBlocks (riccatiMatE w Δ A Γ C n i)
        (Matrix.replicateCol Unit (riccatiVecH w Δ A r Γ C Y n i).ofLp)
        (Matrix.replicateRow Unit (riccatiVecH w Δ A r Γ C Y n i).ofLp)
        (Matrix.of fun _ _ ↦ riccatiScalarAlpha w Δ A r Γ C Y n i) := by
  revert i
  refine nat_backward_ind (N := n) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [ProbabilityTheory.lqrCostToGoTV_of_ge _ _ _ _ _ hs, riccatiMatE_of_ge w Δ A Γ C hs,
      riccatiVecH_of_ge w Δ A r Γ C Y hs, riccatiScalarAlpha_of_ge w Δ A r Γ C Y hs,
      extStageCostMat_def]
  · rw [ProbabilityTheory.lqrCostToGoTV_of_lt _ _ _ _ _ hs, ih,
      riccatiMatE_of_lt w Δ A Γ C hs, riccatiVecH_of_lt w Δ A r Γ C Y hs,
      riccatiScalarAlpha_of_lt w Δ A r Γ C Y hs]
    set E := riccatiMatE w Δ A Γ C n (s + 1)
    set h := (riccatiVecH w Δ A r Γ C Y n (s + 1)).ofLp
    set α := riccatiScalarAlpha w Δ A r Γ C Y n (s + 1)
    set Rnext := Matrix.fromBlocks E (Matrix.replicateCol Unit h)
      (Matrix.replicateRow Unit h) (Matrix.of fun _ _ ↦ α)
    have hEsymm : E.IsSymm := isSymm_riccatiMatE w hΔ A Γ C n (s + 1)
    have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ
    have hHess : Matrix.lqrControlHessian (extDiffMat Δ (Γ s)) (controlPenaltyMat w) Rnext =
        (1 / w) • (1 : Matrix κ κ ℝ) + Δ • ((Γ s)ᵀ * E * Γ s) :=
      lqrControlHessian_extDiffMat_fromBlocks w hΔ (Γ s) E h α
    have hBTR : (extDiffMat Δ (Γ s))ᵀ * Rnext =
        Matrix.fromCols (Real.sqrt Δ • ((Γ s)ᵀ * E))
          (Matrix.replicateCol Unit (Real.sqrt Δ • ((Γ s)ᵀ *ᵥ h))) := by
      rw [extDiffMat_def]
      ext a (j | _)
      · simp only [Rnext, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, zero_mul, Finset.sum_const_zero,
          add_zero, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · simp only [Rnext, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.zero_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
          zero_mul, Finset.sum_const_zero, add_zero, Matrix.fromCols_apply_inr, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [mul_assoc]
    have hBTRA : (extDiffMat Δ (Γ s))ᵀ * Rnext * extTransMat Δ (A s) (r s) =
        Matrix.fromCols (Real.sqrt Δ • ((Γ s)ᵀ * E * A s))
          (Matrix.replicateCol Unit
            (Real.sqrt Δ • ((Γ s)ᵀ *ᵥ (h + Δ • (E *ᵥ (r s).ofLp))))) := by
      rw [hBTR, extTransMat_def]
      ext a (j | _)
      · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      · simp only [Matrix.fromCols_apply_inr, Matrix.replicateCol_apply, Matrix.mulVec_add,
          Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply_eq, mul_one, Matrix.fromCols_apply_inl, Matrix.smul_apply,
          Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Fintype.sum_unique (ι := Unit), mul_add, Finset.mul_sum, Finset.mul_sum,
          add_comm (∑ x : ι, Real.sqrt Δ * ((Γ s)ᵀ a x * h x)) _]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    have hATRB : (extTransMat Δ (A s) (r s))ᵀ * Rnext * extDiffMat Δ (Γ s) =
        ((extDiffMat Δ (Γ s))ᵀ * Rnext * extTransMat Δ (A s) (r s))ᵀ := by
      have hRsymm : Rnext.IsSymm := by
        ext (i₁ | _) (i₂ | _)
        · exact congrFun (congrFun hEsymm i₁) i₂
        · rfl
        · rfl
        · rfl
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hRsymm.eq,
        Matrix.mul_assoc]
    rw [Matrix.riccatiStep_def, hHess, ← riccatiGainInv_def, hATRB, hBTRA]
    set G := riccatiGainInv w Δ (Γ s) E
    have hGsymm : G.IsSymm := isSymm_riccatiGainInv w Δ (Γ s) hEsymm
    set v := (Γ s)ᵀ *ᵥ (h + Δ • (E *ᵥ (r s).ofLp))
    set W := Matrix.fromCols (Real.sqrt Δ • ((Γ s)ᵀ * E * A s))
      (Matrix.replicateCol Unit (Real.sqrt Δ • v))
    have hW11 : ∀ i₁ i₂ : ι, (Wᵀ * G * W) (Sum.inl i₁) (Sum.inl i₂) =
        Δ * ((A s)ᵀ * E * Γ s * G * (Γ s)ᵀ * E * A s) i₁ i₂ := by
      intro i₁ i₂
      have htr : ((Γ s)ᵀ * E * A s)ᵀ = (A s)ᵀ * E * Γ s := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hEsymm.eq,
          ← Matrix.mul_assoc]
      calc
        (Wᵀ * G * W) (Sum.inl i₁) (Sum.inl i₂)
          = ∑ j : κ, (∑ k : κ, W k (Sum.inl i₁) * G k j) * W j (Sum.inl i₂) := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = Δ * (((Γ s)ᵀ * E * A s)ᵀ * G * ((Γ s)ᵀ * E * A s)) i₁ i₂ := by
              have hL : ∀ j k : κ, W k (Sum.inl i₁) * G k j * W j (Sum.inl i₂) =
                  Δ * (((Γ s)ᵀ * E * A s) k i₁ * G k j * ((Γ s)ᵀ * E * A s) j i₂) := by
                intro j k
                simp only [W, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul]
                calc
                  Real.sqrt Δ * ((Γ s)ᵀ * E * A s) k i₁ * G k j *
                      (Real.sqrt Δ * ((Γ s)ᵀ * E * A s) j i₂)
                    = (Real.sqrt Δ * Real.sqrt Δ) *
                        (((Γ s)ᵀ * E * A s) k i₁ * G k j * ((Γ s)ᵀ * E * A s) j i₂) := by ring
                  _ = Δ * (((Γ s)ᵀ * E * A s) k i₁ * G k j *
                        ((Γ s)ᵀ * E * A s) j i₂) := by rw [hsq]
              simp_rw [Finset.sum_mul, hL, ← Finset.mul_sum]
              congr 1
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_mul]
              rfl
        _ = Δ * ((A s)ᵀ * E * Γ s * G * (Γ s)ᵀ * E * A s) i₁ i₂ := by
              rw [htr]; simp only [Matrix.mul_assoc]
    have hW12 : ∀ i₁ : ι, (Wᵀ * G * W) (Sum.inl i₁) (Sum.inr ()) =
        Δ * (((A s)ᵀ * E * Γ s * G * (Γ s)ᵀ) *ᵥ (h + Δ • (E *ᵥ (r s).ofLp))) i₁ := by
      intro i₁
      have htr : ((Γ s)ᵀ * E * A s)ᵀ = (A s)ᵀ * E * Γ s := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hEsymm.eq,
          ← Matrix.mul_assoc]
      calc
        (Wᵀ * G * W) (Sum.inl i₁) (Sum.inr ())
          = ∑ j : κ, (∑ k : κ, W k (Sum.inl i₁) * G k j) * W j (Sum.inr ()) := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = Δ * (((A s)ᵀ * E * Γ s * G) *ᵥ v) i₁ := by
              have hL : ∀ j k : κ, W k (Sum.inl i₁) * G k j * W j (Sum.inr ()) =
                  Δ * (((Γ s)ᵀ * E * A s) k i₁ * G k j * v j) := by
                intro j k
                simp only [W, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
                  Matrix.replicateCol_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
                calc
                  Real.sqrt Δ * ((Γ s)ᵀ * E * A s) k i₁ * G k j * (Real.sqrt Δ * v j)
                    = (Real.sqrt Δ * Real.sqrt Δ) *
                        (((Γ s)ᵀ * E * A s) k i₁ * G k j * v j) := by ring
                  _ = Δ * (((Γ s)ᵀ * E * A s) k i₁ * G k j * v j) := by rw [hsq]
              simp_rw [Finset.sum_mul, hL, ← Finset.mul_sum]
              congr 1
              rw [← htr, Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_mul]
              rfl
        _ = Δ * (((A s)ᵀ * E * Γ s * G * (Γ s)ᵀ) *ᵥ (h + Δ • (E *ᵥ (r s).ofLp))) i₁ := by
              simp only [v, ← Matrix.mulVec_mulVec]
    have hW21 : ∀ i₂ : ι, (Wᵀ * G * W) (Sum.inr ()) (Sum.inl i₂) =
        Δ * (((A s)ᵀ * E * Γ s * G * (Γ s)ᵀ) *ᵥ (h + Δ • (E *ᵥ (r s).ofLp))) i₂ := by
      intro i₂
      have hsymm : (Wᵀ * G * W).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hGsymm.eq, Matrix.mul_assoc]
      have hpt := congrFun (congrFun hsymm.eq (Sum.inr ())) (Sum.inl i₂)
      simp only [Matrix.transpose_apply] at hpt
      rw [← hpt]
      exact hW12 i₂
    have hW22 : (Wᵀ * G * W) (Sum.inr ()) (Sum.inr ()) = Δ * (v ⬝ᵥ (G *ᵥ v)) := by
      calc
        (Wᵀ * G * W) (Sum.inr ()) (Sum.inr ())
          = ∑ j : κ, (∑ k : κ, W k (Sum.inr ()) * G k j) * W j (Sum.inr ()) := by
              simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = Δ * (v ⬝ᵥ (G *ᵥ v)) := by
              simp only [W, Matrix.fromCols_apply_inr, Matrix.replicateCol_apply, Pi.smul_apply,
                smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              ring_nf; rw [Real.sq_sqrt hΔ]; ring
    change extStageCostMat C (Y s) +
        (extTransMat Δ (A s) (r s))ᵀ * Rnext * extTransMat Δ (A s) (r s) - Wᵀ * G * W = _
    ext (i₁ | ⟨⟩) (i₂ | ⟨⟩)
    · rw [Matrix.sub_apply, Matrix.add_apply, hW11 i₁ i₂]
      simp only [extStageCostMat_def, extTransMat_def, Rnext, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, Matrix.fromBlocks_apply₁₁, Matrix.mul_assoc]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rw [Matrix.sub_apply, Matrix.add_apply, hW12 i₁]
      simp only [extStageCostMat_def, extTransMat_def, Rnext, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply, Matrix.add_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_one]
      have hAr : ((A s)ᵀ * E * Matrix.replicateCol Unit (Δ • (r s).ofLp)) i₁ () =
          Δ * ((A s)ᵀ *ᵥ (E *ᵥ (r s).ofLp)) i₁ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hAh : ((A s)ᵀ * Matrix.replicateCol Unit h) i₁ () = ((A s)ᵀ *ᵥ h) i₁ := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hAr, hAh]
      simp only [Pi.neg_apply]
      ring
    · rw [Matrix.sub_apply, Matrix.add_apply, hW21 i₂]
      simp only [extStageCostMat_def, extTransMat_def, Rnext, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_one, Matrix.one_mul,
        Matrix.add_mul, Matrix.add_apply]
      have hrE : ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * E * A s) () i₂ =
          Δ * ((A s)ᵀ *ᵥ (E *ᵥ (r s).ofLp)) i₂ := by
        calc
          ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * E * A s) () i₂
            = ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * Eᵀ * A s) () i₂ := by
                rw [hEsymm.eq]
          _ = Δ * ((A s)ᵀ *ᵥ (E *ᵥ (r s).ofLp)) i₂ := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
                  Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
      have hhA : (Matrix.replicateRow Unit h * A s) () i₂ = ((A s)ᵀ *ᵥ h) i₂ := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hrE, hhA]
      simp only [Pi.neg_apply]
      ring
    · rw [Matrix.sub_apply, Matrix.add_apply, hW22]
      simp only [extStageCostMat_def, extTransMat_def, Rnext, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.of_apply,
        Matrix.transpose_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_one]
      have hF3a : ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * E *
          Matrix.replicateCol Unit (Δ • (r s).ofLp)) () () =
          Δ * ((r s).ofLp ⬝ᵥ (Δ • (E *ᵥ (r s).ofLp))) := by
        calc
          ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * E *
              Matrix.replicateCol Unit (Δ • (r s).ofLp)) () ()
            = ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ * Eᵀ *
                Matrix.replicateCol Unit (Δ • (r s).ofLp)) () () := by
                rw [hEsymm.eq]
          _ = Δ * ((r s).ofLp ⬝ᵥ (Δ • (E *ᵥ (r s).ofLp))) := by
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
                  Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
      have hF3b : ((Matrix.replicateCol Unit (Δ • (r s).ofLp))ᵀ *
          Matrix.replicateCol Unit h) () () = Δ * ((r s).ofLp ⬝ᵥ h) := by
        simp [Matrix.mul_apply, dotProduct, Finset.mul_sum, mul_assoc]
      have hF3c : (Matrix.replicateRow Unit h *
          Matrix.replicateCol Unit (Δ • (r s).ofLp)) () () = Δ * ((r s).ofLp ⬝ᵥ h) := by
        simp [Matrix.mul_apply, dotProduct, Finset.mul_sum, mul_assoc, mul_comm]
      rw [hF3a, hF3b, hF3c]
      change ‖Y s‖ ^ 2 + (Δ * ((r s).ofLp ⬝ᵥ (Δ • (E *ᵥ (r s).ofLp))) +
          Δ * ((r s).ofLp ⬝ᵥ h) + (Δ * ((r s).ofLp ⬝ᵥ h) + α)) - Δ * (v ⬝ᵥ (G *ᵥ v)) =
        Δ * ((r s).ofLp ⬝ᵥ (Δ • (E *ᵥ (r s).ofLp) + (2 : ℝ) • h)) + α + ‖Y s‖ ^ 2 -
          Δ * (v ⬝ᵥ (G *ᵥ v))
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring

end RiccatiRecursion

end ExtendedRiccati

/-! ### Section 3: Optimal Control, State Predictor, Continuity, and Optimality -/

section OptimalControlAndProfile

variable {ι κ ο : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ο]

/-- Closed-loop Riccati feedback control map
$-\sqrt{\Delta}\,G(E_{i+1})\,\Gamma_i^\top (E_{i+1}(A_i z + \Delta r_i) + h_{i+1})$. -/
@[expose] noncomputable def optimalControlFeedback (w Δ : ℝ) (A : Matrix ι ι ℝ)
    (r : EuclideanSpace ℝ ι) (Γ : Matrix ι κ ℝ) (E_next : Matrix ι ι ℝ)
    (h_next : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (-(Real.sqrt Δ •
    (riccatiGainInv w Δ Γ E_next *ᵥ
      (Γᵀ *ᵥ (E_next *ᵥ (A *ᵥ z.ofLp + Δ • r.ofLp) + h_next.ofLp)))))

/-- Definitional formula for `optimalControlFeedback`. -/
theorem optimalControlFeedback_def (w Δ : ℝ) (A : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (Γ : Matrix ι κ ℝ) (E_next : Matrix ι ι ℝ) (h_next : EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι) :
    optimalControlFeedback w Δ A r Γ E_next h_next z =
      WithLp.toLp 2 (-(Real.sqrt Δ •
        (riccatiGainInv w Δ Γ E_next *ᵥ
          (Γᵀ *ᵥ (E_next *ᵥ (A *ᵥ z.ofLp + Δ • r.ofLp) + h_next.ofLp))))) := rfl

section PredictorDefinitions

variable [DecidableEq ι]

/-- Closed-loop optimal state predictor $\overline{Z}_{z_0}$ for fixed initial condition $z_0$,
evolving under `optimalControlFeedback` for $i < n$ and zero control for $i \ge n$. -/
@[expose] noncomputable def statePredictorFixedInit (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => z₀
  | i + 1 =>
      let zi := statePredictorFixedInit w Δ A r Γ C Y n z₀ i
      let ui := if i < n then
        optimalControlFeedback w Δ (A i) (r i) (Γ i)
          (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) zi
      else 0
      affineControlStep Δ (A i) (r i) (Γ i) zi ui

/-- Structural recursion characterization of `statePredictorFixedInit`. -/
theorem statePredictorFixedInit_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) :
    statePredictorFixedInit w Δ A r Γ C Y n z₀ =
      Nat.rec z₀ (fun i zi ↦
        affineControlStep Δ (A i) (r i) (Γ i) zi
          (if i < n then
            optimalControlFeedback w Δ (A i) (r i) (Γ i)
              (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) zi
          else 0)) := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => simp only [statePredictorFixedInit, ih]

/-- Initial condition $\overline{Z}_{z_0, 0} = z_0$ of `statePredictorFixedInit`. -/
@[simp, grind =]
lemma statePredictorFixedInit_zero (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) :
    statePredictorFixedInit w Δ A r Γ C Y n z₀ 0 = z₀ := rfl

/-- One-step recursion of `statePredictorFixedInit` at step $i + 1$. -/
@[simp, grind =]
lemma statePredictorFixedInit_succ (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    statePredictorFixedInit w Δ A r Γ C Y n z₀ (i + 1) =
      affineControlStep Δ (A i) (r i) (Γ i) (statePredictorFixedInit w Δ A r Γ C Y n z₀ i)
        (if i < n then
          optimalControlFeedback w Δ (A i) (r i) (Γ i)
            (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
            (statePredictorFixedInit w Δ A r Γ C Y n z₀ i)
        else 0) := rfl

/-- Closed-loop Riccati optimal control sequence $\overline{u}_{z_0}$ for fixed initial condition
$z_0$ (equal to $0$ for $i \ge n$). -/
@[expose] noncomputable def optimalControlFixedInit (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    EuclideanSpace ℝ κ :=
  if i < n then
    optimalControlFeedback w Δ (A i) (r i) (Γ i)
      (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
      (statePredictorFixedInit w Δ A r Γ C Y n z₀ i)
  else 0

/-- Definitional piecewise formula for `optimalControlFixedInit`. -/
theorem optimalControlFixedInit_def (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    optimalControlFixedInit w Δ A r Γ C Y n z₀ i =
      if i < n then
        optimalControlFeedback w Δ (A i) (r i) (Γ i)
          (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
          (statePredictorFixedInit w Δ A r Γ C Y n z₀ i)
      else 0 := rfl

/-- Feedback formula for `optimalControlFixedInit` for $i < n$. -/
@[simp, grind =]
lemma optimalControlFixedInit_of_lt (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) {i : ℕ} (hi : i < n) :
    optimalControlFixedInit w Δ A r Γ C Y n z₀ i =
      optimalControlFeedback w Δ (A i) (r i) (Γ i)
        (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
        (statePredictorFixedInit w Δ A r Γ C Y n z₀ i) := by
  simp [optimalControlFixedInit, hi]

/-- Vanishing of `optimalControlFixedInit` beyond the horizon $n$. -/
@[simp, grind =]
lemma optimalControlFixedInit_of_ge (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) {i : ℕ} (hi : n ≤ i) :
    optimalControlFixedInit w Δ A r Γ C Y n z₀ i = 0 := by
  simp [optimalControlFixedInit, not_lt_of_ge hi]

/-- Rolling out `optimalControlFixedInit` from $z_0$ yields `statePredictorFixedInit` at every
step $i \in \mathbb{N}$. -/
theorem affineControlRollout_optimalControlFixedInit (w Δ : ℝ) (A : ℕ → Matrix ι ι ℝ)
    (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ) (C : Matrix ο ι ℝ)
    (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) (i : ℕ) :
    affineControlRollout Δ A r Γ z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) i =
      statePredictorFixedInit w Δ A r Γ C Y n z₀ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [affineControlRollout_succ, ih, statePredictorFixedInit_succ, optimalControlFixedInit_def]

end PredictorDefinitions

/-- Bridge between the extended LQR gain `-lqrGain *ᵥ extStateVec z` and
`optimalControlFeedback`. -/
private lemma neg_lqrGain_ext_mulVec_eq_optimalControlFeedback (w : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n i : ℕ) (z : EuclideanSpace ℝ ι) :
    -(Matrix.lqrGain (extTransMat Δ (A i) (r i)) (extDiffMat Δ (Γ i)) (controlPenaltyMat w)
        (ProbabilityTheory.lqrCostToGoTV (fun k ↦ extTransMat Δ (A k) (r k))
          (fun k ↦ extDiffMat Δ (Γ k)) (fun k ↦ extStageCostMat C (Y k))
          (fun _ ↦ controlPenaltyMat w) (extStageCostMat C (Y n)) n (i + 1)) *ᵥ
        extStateVec z) =
      (optimalControlFeedback w Δ (A i) (r i) (Γ i)
        (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) z).ofLp := by
  classical
  set Rnext := ProbabilityTheory.lqrCostToGoTV (fun k ↦ extTransMat Δ (A k) (r k))
    (fun k ↦ extDiffMat Δ (Γ k)) (fun k ↦ extStageCostMat C (Y k))
    (fun _ ↦ controlPenaltyMat w) (extStageCostMat C (Y n)) n (i + 1)
  have hR : Rnext = Matrix.fromBlocks (riccatiMatE w Δ A Γ C n (i + 1))
      (Matrix.replicateCol Unit (riccatiVecH w Δ A r Γ C Y n (i + 1)).ofLp)
      (Matrix.replicateRow Unit (riccatiVecH w Δ A r Γ C Y n (i + 1)).ofLp)
      (Matrix.of fun _ _ ↦ riccatiScalarAlpha w Δ A r Γ C Y n (i + 1)) :=
    lqrCostToGoTV_ext_eq_fromBlocks w hΔ A r Γ C Y n (i + 1)
  have hHess : Matrix.lqrControlHessian (extDiffMat Δ (Γ i)) (controlPenaltyMat w) Rnext =
      (1 / w) • (1 : Matrix κ κ ℝ) +
        Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i) := by
    rw [hR]
    exact lqrControlHessian_extDiffMat_fromBlocks w hΔ (Γ i)
      (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)).ofLp
      (riccatiScalarAlpha w Δ A r Γ C Y n (i + 1))
  have hvec : ((extDiffMat Δ (Γ i))ᵀ * Rnext * extTransMat Δ (A i) (r i)) *ᵥ extStateVec z =
      Real.sqrt Δ • ((Γ i)ᵀ *ᵥ (riccatiMatE w Δ A Γ C n (i + 1) *ᵥ
        (A i *ᵥ z.ofLp + Δ • (r i).ofLp) + (riccatiVecH w Δ A r Γ C Y n (i + 1)).ofLp)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hAz : extTransMat Δ (A i) (r i) *ᵥ extStateVec z =
        Sum.elim (A i *ᵥ z.ofLp + Δ • (r i).ofLp) (fun _ ↦ 1) := by
      ext (j | _) <;> simp [extTransMat_def, extStateVec_def, Matrix.mulVec, dotProduct]
    rw [hAz, hR, extDiffMat_def]
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.replicateCol_apply,
      Sum.elim_inl, Sum.elim_inr, mul_one, Finset.mul_sum, Pi.add_apply]
    simp_rw [Fintype.sum_unique (ι := Unit)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hgain_apply :
      -(Matrix.lqrGain (extTransMat Δ (A i) (r i)) (extDiffMat Δ (Γ i)) (controlPenaltyMat w)
          Rnext *ᵥ extStateVec z) =
        -((Matrix.lqrControlHessian (extDiffMat Δ (Γ i)) (controlPenaltyMat w) Rnext)⁻¹ *ᵥ
          (((extDiffMat Δ (Γ i))ᵀ * Rnext * extTransMat Δ (A i) (r i)) *ᵥ extStateVec z)) := by
    rw [Matrix.lqrGain_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hgain_apply, hHess, ← riccatiGainInv_def, hvec, Matrix.mulVec_smul,
    optimalControlFeedback_def, WithLp.ofLp_toLp]

/-- Evaluation of the extended block Riccati quadratic form on `extStateVec z`. -/
private lemma extStateVec_dotProduct_fromBlocks (E : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι)
    (α : ℝ) (z : EuclideanSpace ℝ ι) :
    extStateVec z ⬝ᵥ
        (Matrix.fromBlocks E (Matrix.replicateCol Unit h.ofLp)
          (Matrix.replicateRow Unit h.ofLp) (Matrix.of fun _ _ ↦ α) *ᵥ extStateVec z) =
      z.ofLp ⬝ᵥ (E *ᵥ z.ofLp) + 2 * (h.ofLp ⬝ᵥ z.ofLp) + α := by
  rw [extStateVec_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  have h1 : z.ofLp ⬝ᵥ (Matrix.replicateCol Unit h.ofLp *ᵥ fun _ : Unit ↦ (1 : ℝ)) =
      h.ofLp ⬝ᵥ z.ofLp := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h2 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (Matrix.replicateRow Unit h.ofLp *ᵥ z.ofLp) =
      h.ofLp ⬝ᵥ z.ofLp := by
    simp [Matrix.mulVec, dotProduct]
  have h3 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ ((Matrix.of fun _ _ : Unit ↦ α) *ᵥ fun _ ↦ 1) = α := by
    simp [Matrix.mulVec, dotProduct]
  rw [h1, h2, h3]
  ring

section Optimality

variable [DecidableEq ι]

/-- **Completion of Squares for `tikhonovControlCost`**: for $w > 0$ and $\Delta \ge 0$, at any
initial condition $z_0$ and control sequence $u$, $C_w(u \mid Y; z_0)$ equals the quadratic form
$z_0^\top E_0 z_0 + 2 h_0^\top z_0 + \alpha_0^d$ plus the sum of strictly positive-definite control
deviation penalties over $0 \le i < n$. -/
theorem tikhonovControlCost_eq_completion_of_squares {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ u =
      (z₀.ofLp ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ z₀.ofLp) +
          2 * ((riccatiVecH w Δ A r Γ C Y n 0).ofLp ⬝ᵥ z₀.ofLp) +
          riccatiScalarAlpha w Δ A r Γ C Y n 0) +
        ∑ i ∈ Finset.range n,
          let z_i := affineControlRollout Δ A r Γ z₀ u i
          let u_fb := optimalControlFeedback w Δ (A i) (r i) (Γ i)
            (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) z_i
          let S_i := (1 / w) • (1 : Matrix κ κ ℝ) +
            Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)
          (u i - u_fb).ofLp ⬝ᵥ (S_i *ᵥ (u i - u_fb).ofLp) := by
  let R := ProbabilityTheory.lqrCostToGoTV (fun k ↦ extTransMat Δ (A k) (r k))
    (fun k ↦ extDiffMat Δ (Γ k)) (fun k ↦ extStageCostMat C (Y k))
    (fun _ ↦ controlPenaltyMat w) (extStageCostMat C (Y n)) n
  let x : ℕ → ι ⊕ Unit → ℝ := fun i ↦ extStateVec (affineControlRollout Δ A r Γ z₀ u i)
  have hR_psd : ∀ i, (R i).PosSemidef :=
    ProbabilityTheory.posSemidef_lqrCostToGoTV _ _
      (fun k _ ↦ posSemidef_extStageCostMat C (Y k))
      (fun _ _ ↦ posDef_controlPenaltyMat hw)
      (posSemidef_extStageCostMat C (Y n))
  have hstep : ∀ i < n,
      (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
          (1 / w) * ‖u i‖ ^ 2) =
        (x i ⬝ᵥ (R i *ᵥ x i) - x (i + 1) ⬝ᵥ (R (i + 1) *ᵥ x (i + 1))) +
          let z_i := affineControlRollout Δ A r Γ z₀ u i
          let u_fb := optimalControlFeedback w Δ (A i) (r i) (Γ i)
            (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) z_i
          let S_i := (1 / w) • (1 : Matrix κ κ ℝ) +
            Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)
          (u i - u_fb).ofLp ⬝ᵥ (S_i *ᵥ (u i - u_fb).ofLp) := by
    intro i hi
    have h1 : ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 =
        x i ⬝ᵥ (extStageCostMat C (Y i) *ᵥ x i) :=
      (extStateVec_dotProduct_extStageCostMat C (Y i) _).symm
    have h2 : (1 / w) * ‖u i‖ ^ 2 = (u i).ofLp ⬝ᵥ (controlPenaltyMat w *ᵥ (u i).ofLp) := by
      rw [controlPenaltyMat_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, euclidean_norm_sq_eq_dotProduct]
    have hx_succ : x (i + 1) =
        extTransMat Δ (A i) (r i) *ᵥ x i + extDiffMat Δ (Γ i) *ᵥ (u i).ofLp := by
      dsimp only [x]
      rw [affineControlRollout_succ]
      exact extStateVec_affineControlStep Δ (A i) (r i) (Γ i)
        (affineControlRollout Δ A r Γ z₀ u i) (u i)
    have hR_lt : R i = Matrix.riccatiStep (extTransMat Δ (A i) (r i)) (extDiffMat Δ (Γ i))
        (extStageCostMat C (Y i)) (controlPenaltyMat w) (R (i + 1)) :=
      ProbabilityTheory.lqrCostToGoTV_of_lt _ _ _ _ _ hi
    have hcomp := Matrix.lqr_step_completion_of_squares (extTransMat Δ (A i) (r i))
      (extDiffMat Δ (Γ i)) (extStageCostMat C (Y i)) (posDef_controlPenaltyMat hw)
      (hR_psd (i + 1)) (x i) (u i).ofLp
    have hgain := neg_lqrGain_ext_mulVec_eq_optimalControlFeedback w hΔ A r Γ C Y n i
      (affineControlRollout Δ A r Γ z₀ u i)
    have hdev : (u i).ofLp +
        Matrix.lqrGain (extTransMat Δ (A i) (r i)) (extDiffMat Δ (Γ i)) (controlPenaltyMat w)
          (R (i + 1)) *ᵥ x i =
        (u i - optimalControlFeedback w Δ (A i) (r i) (Γ i)
          (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
          (affineControlRollout Δ A r Γ z₀ u i)).ofLp := by
      dsimp only [x, R] at hgain ⊢
      rw [WithLp.ofLp_sub, ← hgain, sub_neg_eq_add]
    have hHess : Matrix.lqrControlHessian (extDiffMat Δ (Γ i)) (controlPenaltyMat w) (R (i + 1)) =
        (1 / w) • (1 : Matrix κ κ ℝ) +
          Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i) := by
      dsimp only [R]
      rw [lqrCostToGoTV_ext_eq_fromBlocks w hΔ A r Γ C Y n (i + 1)]
      exact lqrControlHessian_extDiffMat_fromBlocks w hΔ (Γ i)
        (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)).ofLp
        (riccatiScalarAlpha w Δ A r Γ C Y n (i + 1))
    rw [h1, h2, hx_succ, hR_lt]
    rw [hdev, hHess] at hcomp
    linarith
  have htele : ∀ m,
      (∑ i ∈ Finset.range m, (x i ⬝ᵥ (R i *ᵥ x i) - x (i + 1) ⬝ᵥ (R (i + 1) *ᵥ x (i + 1)))) =
        x 0 ⬝ᵥ (R 0 *ᵥ x 0) - x m ⬝ᵥ (R m *ᵥ x m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : (∑ i ∈ Finset.range n,
      (‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u i) - Y i‖ ^ 2 +
        (1 / w) * ‖u i‖ ^ 2)) =
      (x 0 ⬝ᵥ (R 0 *ᵥ x 0) - x n ⬝ᵥ (R n *ᵥ x n)) +
        ∑ i ∈ Finset.range n,
          let z_i := affineControlRollout Δ A r Γ z₀ u i
          let u_fb := optimalControlFeedback w Δ (A i) (r i) (Γ i)
            (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1)) z_i
          let S_i := (1 / w) • (1 : Matrix κ κ ℝ) +
            Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)
          (u i - u_fb).ofLp ⬝ᵥ (S_i *ᵥ (u i - u_fb).ofLp) := by
    rw [← htele n, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hstep i (Finset.mem_range.mp hi)
  have hterm : ‖C.toEuclideanLin (affineControlRollout Δ A r Γ z₀ u n) - Y n‖ ^ 2 =
      x n ⬝ᵥ (R n *ᵥ x n) := by
    dsimp only [R, x]
    rw [ProbabilityTheory.lqrCostToGoTV_self, extStateVec_dotProduct_extStageCostMat]
  have hx0 : x 0 ⬝ᵥ (R 0 *ᵥ x 0) =
      z₀.ofLp ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ z₀.ofLp) +
        2 * ((riccatiVecH w Δ A r Γ C Y n 0).ofLp ⬝ᵥ z₀.ofLp) +
        riccatiScalarAlpha w Δ A r Γ C Y n 0 := by
    dsimp only [R, x]
    rw [affineControlRollout_zero, lqrCostToGoTV_ext_eq_fromBlocks w hΔ A r Γ C Y n 0,
      extStateVec_dotProduct_fromBlocks]
  rw [tikhonovControlCost_def, hsum, hterm, hx0]
  ring

/-- Exact optimal value $C_w(\overline{u}_{z_0} \mid Y; z_0) =
z_0^\top E_0 z_0 + 2 h_0^\top z_0 + \alpha_0^d$ for $w > 0$ and $\Delta \ge 0$. -/
theorem tikhonovControlCost_optimalControlFixedInit {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) =
      z₀.ofLp ⬝ᵥ (riccatiMatE w Δ A Γ C n 0 *ᵥ z₀.ofLp) +
        2 * ((riccatiVecH w Δ A r Γ C Y n 0).ofLp ⬝ᵥ z₀.ofLp) +
        riccatiScalarAlpha w Δ A r Γ C Y n 0 := by
  rw [tikhonovControlCost_eq_completion_of_squares hw hΔ A r Γ C Y n z₀
    (optimalControlFixedInit w Δ A r Γ C Y n z₀), Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
  have hi' : i < n := Finset.mem_range.mp hi
  dsimp only
  rw [affineControlRollout_optimalControlFixedInit,
    optimalControlFixedInit_of_lt w Δ A r Γ C Y n z₀ hi', sub_self, WithLp.ofLp_zero,
    zero_dotProduct]

/-- **Global optimality of `optimalControlFixedInit`**: for $w > 0$ and $\Delta \ge 0$,
$C_w(\overline{u}_{z_0} \mid Y; z_0) \le C_w(u \mid Y; z_0)$ for every control sequence $u$. -/
theorem tikhonovControlCost_optimalControlFixedInit_le {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) ≤
      tikhonovControlCost w Δ A r Γ C Y n z₀ u := by
  rw [tikhonovControlCost_optimalControlFixedInit hw hΔ,
    tikhonovControlCost_eq_completion_of_squares hw hΔ A r Γ C Y n z₀ u]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    posSemidef_quad_nonneg (posDef_controlHessian_riccatiMatE hw hΔ A Γ C n i).posSemidef _)

/-- **Uniqueness of the global minimizer `optimalControlFixedInit`**: for $w > 0$ and
$\Delta \ge 0$, $C_w(u \mid Y; z_0) = C_w(\overline{u}_{z_0} \mid Y; z_0)$ if and only if
$u_i = \overline{u}_{z_0, i}$ for all $0 \le i < n$ (without any rank condition on $\Gamma_i$). -/
theorem tikhonovControlCost_eq_optimal_iff {w Δ : ℝ} (hw : 0 < w) (hΔ : 0 ≤ Δ)
    (A : ℕ → Matrix ι ι ℝ) (r : ℕ → EuclideanSpace ℝ ι) (Γ : ℕ → Matrix ι κ ℝ)
    (C : Matrix ο ι ℝ) (Y : ℕ → EuclideanSpace ℝ ο) (n : ℕ) (z₀ : EuclideanSpace ℝ ι)
    (u : ℕ → EuclideanSpace ℝ κ) :
    tikhonovControlCost w Δ A r Γ C Y n z₀ u =
        tikhonovControlCost w Δ A r Γ C Y n z₀ (optimalControlFixedInit w Δ A r Γ C Y n z₀) ↔
      ∀ i < n, u i = optimalControlFixedInit w Δ A r Γ C Y n z₀ i := by
  rw [tikhonovControlCost_optimalControlFixedInit hw hΔ,
    tikhonovControlCost_eq_completion_of_squares hw hΔ A r Γ C Y n z₀ u, add_eq_left]
  let S : ℕ → Matrix κ κ ℝ := fun i ↦
    (1 / w) • (1 : Matrix κ κ ℝ) + Δ • ((Γ i)ᵀ * riccatiMatE w Δ A Γ C n (i + 1) * Γ i)
  let dev : ℕ → EuclideanSpace ℝ κ := fun i ↦
    u i - optimalControlFeedback w Δ (A i) (r i) (Γ i)
      (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
      (affineControlRollout Δ A r Γ z₀ u i)
  have hS : ∀ i, (S i).PosDef := posDef_controlHessian_riccatiMatE hw hΔ A Γ C n
  have hnn : ∀ i ∈ Finset.range n, 0 ≤ (dev i).ofLp ⬝ᵥ (S i *ᵥ (dev i).ofLp) :=
    fun i _ ↦ posSemidef_quad_nonneg (hS i).posSemidef _
  change (∑ i ∈ Finset.range n, (dev i).ofLp ⬝ᵥ (S i *ᵥ (dev i).ofLp)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · have hdev0 : ∀ i < n, dev i = 0 := by
      intro i hi
      have h0 := (posDef_quad_eq_zero_iff (hS i) (dev i).ofLp).mp (h i (Finset.mem_range.mpr hi))
      exact (WithLp.ofLp_eq_zero 2).mp h0
    have htraj : ∀ i ≤ n,
        affineControlRollout Δ A r Γ z₀ u i = statePredictorFixedInit w Δ A r Γ C Y n z₀ i := by
      intro i hin; induction i with
      | zero => rfl
      | succ i ih =>
        have hi_lt : i < n := Nat.lt_of_succ_le hin
        have ihi := ih (Nat.le_of_lt hi_lt)
        have hui : u i = optimalControlFeedback w Δ (A i) (r i) (Γ i)
            (riccatiMatE w Δ A Γ C n (i + 1)) (riccatiVecH w Δ A r Γ C Y n (i + 1))
            (statePredictorFixedInit w Δ A r Γ C Y n z₀ i) := by
          have := sub_eq_zero.mp (hdev0 i hi_lt)
          rwa [ihi] at this
        rw [affineControlRollout_succ, ihi, hui, statePredictorFixedInit_succ]
        simp [hi_lt]
    intro i hi
    have hui := sub_eq_zero.mp (hdev0 i hi)
    rw [htraj i (Nat.le_of_lt hi)] at hui
    rwa [optimalControlFixedInit_of_lt w Δ A r Γ C Y n z₀ hi]
  · have hi' : i < n := Finset.mem_range.mp hi
    have htraj : affineControlRollout Δ A r Γ z₀ u i =
        statePredictorFixedInit w Δ A r Γ C Y n z₀ i := by
      rw [← affineControlRollout_optimalControlFixedInit]
      exact affineControlRollout_congr fun k hk ↦ h k (lt_trans hk hi')
    rw [posDef_quad_eq_zero_iff (hS i)]
    dsimp only [dev]
    rw [htraj, h i hi', optimalControlFixedInit_of_lt w Δ A r Γ C Y n z₀ hi', sub_self,
      WithLp.ofLp_zero]

end Optimality

end OptimalControlAndProfile

end Papers.arxiv_2108_05775
