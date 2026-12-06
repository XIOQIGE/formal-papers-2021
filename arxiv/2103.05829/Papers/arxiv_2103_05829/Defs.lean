module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829v2, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import Mathlib.Tactic.SplitIfs

/-!
# Core Definitions and Iterative Transition Systems

Core definitions of norms, Moore--Penrose continuous linear maps, smallest row singular values,
continuation Newton directions, finite-difference Jacobians, trust-region continuation thresholds,
and the three discrete iterative transition systems (`Updjk1Iterate`, `ExactJacobianIterate`, and
`Alg1LiteralIterate`) from Sections 2.2--2.4 of Xin-long Luo and Hang Xiao, *Generalized
Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined System*
(`arXiv:2103.05829v2`), under standard Lean axioms.

## Main declarations

* Norms, Moore--Penrose pseudoinverse, and singular values:
  `Papers.arxiv_2103_05829.infNorm`, `Papers.arxiv_2103_05829.clmMoorePenrose`,
  `Papers.arxiv_2103_05829.rowMinSingularValue`.
* Continuation steps, residual norm, and finite-difference Jacobian:
  `Papers.arxiv_2103_05829.newtonStep`, `Papers.arxiv_2103_05829.gcnmStep`,
  `Papers.arxiv_2103_05829.residualNorm`, `Papers.arxiv_2103_05829.finiteDiffJacobian`.
* Trust-region thresholds, ratios, and time-step update:
  `Papers.arxiv_2103_05829.TrustRegionThresholds`,
  `Papers.arxiv_2103_05829.defaultThresholds`, `Papers.arxiv_2103_05829.modelTrustRatio`,
  `Papers.arxiv_2103_05829.trustRatio`, `Papers.arxiv_2103_05829.effectiveTrustRatio`,
  `Papers.arxiv_2103_05829.updateDt`, `Papers.arxiv_2103_05829.updjk1NextJac`.
* Iterative transition systems:
  `Papers.arxiv_2103_05829.Updjk1Iterate`, `Papers.arxiv_2103_05829.updjk1Step`,
  `Papers.arxiv_2103_05829.updjk1Iter`, `Papers.arxiv_2103_05829.ExactJacobianIterate`,
  `Papers.arxiv_2103_05829.exactJacStep`, `Papers.arxiv_2103_05829.exactJacIter`,
  `Papers.arxiv_2103_05829.Alg1LiteralIterate`, `Papers.arxiv_2103_05829.alg1LiteralStep`,
  `Papers.arxiv_2103_05829.alg1LiteralIter`.

## Source correspondence

`ptctrunle_R1.tex` (Sections 2.2--2.4, 3, and 4):
* Eqs. (19), (20), (22) (`ptctrunle_R1.tex:466,473,525`): `clmMoorePenrose`, `newtonStep`,
  `gcnmStep`.
* Eqs. (29), (65) (`ptctrunle_R1.tex:641,1317`): `finiteDiffJacobian`, `infNorm`.
* Eqs. (30), (31) (`ptctrunle_R1.tex:742,751`): `rowMinSingularValue`.
* Eqs. (24), (26), (27) (`ptctrunle_R1.tex:559,572,583`): `modelTrustRatio`, `trustRatio`,
  `effectiveTrustRatio`, `TrustRegionThresholds`, `defaultThresholds`, `updateDt`.
* Eq. (28) and Algorithm 1 (`ptctrunle_R1.tex:620--624,658--723`): `updjk1NextJac`,
  `Updjk1Iterate`, `updjk1Step`, `updjk1Iter`, `ExactJacobianIterate`, `exactJacStep`,
  `exactJacIter`, `Alg1LiteralIterate`, `alg1LiteralStep`, `alg1LiteralIter`.

## Formalization notes

Algorithm 1 (`ptctrunle_R1.tex:682--695`) nests the Jacobian refresh test `|1 - ρ_k| > η_1` inside
`if (flag_success_trialstep == 1)`, whereas Eq. (28) (`ptctrunle_R1.tex:620--624`) refreshes
`J_{k+1} = J(x_{k+1})` unconditionally whenever `|1 - ρ_k| > η_1`. Both transition rules
(`Alg1LiteralIterate` and `Updjk1Iterate`) and the non-freezing rule (`ExactJacobianIterate`) are
defined here; see `README.md#formalization-notes` and `GlobalConvergence.lean`.
-/

public section

namespace Papers.arxiv_2103_05829

open InnerProductSpace Module
open scoped InnerProductSpace Matrix

/-! ### Norms, Moore--Penrose CLM, Singular Values, and Continuation Steps -/

section CoreOperators

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin m)`, computed via the underlying `Fin m → ℝ`
supremum norm. -/
def infNorm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖WithLp.ofLp y‖

/-- Definitional unfolding of `infNorm`. -/
theorem infNorm_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    infNorm y = ‖WithLp.ofLp y‖ := by
  rfl

/-- `infNorm` is always nonnegative. -/
theorem infNorm_nonneg {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    0 ≤ infNorm y :=
  norm_nonneg _

/-- `infNorm y` vanishes if and only if `y = 0`. -/
@[simp, grind =]
theorem infNorm_eq_zero_iff {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    infNorm y = 0 ↔ y = 0 := by
  rw [infNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Every coordinate magnitude `|y i|` is bounded by `infNorm y`. -/
theorem norm_apply_le_infNorm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |y i| ≤ infNorm y := by
  simpa only [infNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp y) i

/-- The $\ell_\infty$ norm is bounded above by the Euclidean $\ell_2$ norm. -/
theorem infNorm_le_norm {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    infNorm y ≤ ‖y‖ := by
  rw [infNorm_def, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
  exact fun i ↦ PiLp.norm_apply_le y i

/-- Strict coordinatewise characterization of `infNorm y < ε` for `0 < ε`. -/
theorem infNorm_lt_iff {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    infNorm y < ε ↔ ∀ i : Fin m, |y i| < ε := by
  rw [infNorm_def, pi_norm_lt_iff hε]
  simp only [Real.norm_eq_abs]

/-- Non-strict coordinatewise characterization of `infNorm y ≤ ε` for `0 ≤ ε`. -/
theorem infNorm_le_iff {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 ≤ ε) :
    infNorm y ≤ ε ↔ ∀ i : Fin m, |y i| ≤ ε := by
  rw [infNorm_def, pi_norm_le_iff_of_nonneg hε]
  simp only [Real.norm_eq_abs]

section MoorePenroseCLM

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The Moore--Penrose pseudoinverse of a continuous linear map between finite-dimensional real
inner product spaces, packaged as a continuous linear map. -/
noncomputable def clmMoorePenrose (J : E →L[ℝ] G) : G →L[ℝ] E :=
  J.toLinearMap.moorePenroseInverse.toContinuousLinearMap

/-- Definitional unfolding of `clmMoorePenrose`. -/
theorem clmMoorePenrose_def (J : E →L[ℝ] G) :
    clmMoorePenrose J = J.toLinearMap.moorePenroseInverse.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation of `clmMoorePenrose`. -/
@[simp, grind =]
theorem clmMoorePenrose_apply (J : E →L[ℝ] G) (y : G) :
    clmMoorePenrose J y = J.toLinearMap.moorePenroseInverse y := by
  rfl

/-- Underlying linear map of `clmMoorePenrose`. -/
@[simp]
theorem clmMoorePenrose_toLinearMap (J : E →L[ℝ] G) :
    (clmMoorePenrose J : G →ₗ[ℝ] E) = J.toLinearMap.moorePenroseInverse := by
  rfl

/-- Agreement between `clmMoorePenrose` and `ContinuousLinearMap.moorePenrose`. -/
theorem clmMoorePenrose_eq_moorePenrose (J : E →L[ℝ] G) (hJ : IsClosed (J.range : Set G)) :
    clmMoorePenrose J = J.moorePenrose hJ := by
  ext y
  exact (DFunLike.congr_fun
    (congrArg LinearMap.toContinuousLinearMap
      (J.moorePenrose_eq_linearMap_moorePenroseInverse hJ)) y).symm

/-- `clmMoorePenrose J` sends `0` to `0`. -/
theorem clmMoorePenrose_zero (J : E →L[ℝ] G) :
    clmMoorePenrose J 0 = 0 :=
  map_zero _

end MoorePenroseCLM

/-- The `m`-th singular value `σ_{m-1}` of a continuous linear map
`J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`. When positive, `J` has full row
rank `m` and `0 < m ≤ n`. -/
noncomputable def rowMinSingularValue {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  J.toLinearMap.singularValues (m - 1)

/-- Definitional unfolding of `rowMinSingularValue`. -/
theorem rowMinSingularValue_def {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    rowMinSingularValue J = J.toLinearMap.singularValues (m - 1) := by
  rfl

/-- `rowMinSingularValue` is always nonnegative. -/
theorem rowMinSingularValue_nonneg {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 ≤ rowMinSingularValue J :=
  J.toLinearMap.singularValues_nonneg _

/-- The minimum-norm Newton step `s^N = - J⁺ F(x)`. -/
noncomputable def newtonStep {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -clmMoorePenrose J Fx

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : EuclideanSpace ℝ (Fin m)) :
    newtonStep J Fx = -clmMoorePenrose J Fx := by
  rfl

/-- `newtonStep J 0 = 0`. -/
@[simp, grind =]
theorem newtonStep_zero {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    newtonStep J 0 = 0 := by
  rw [newtonStep_def, clmMoorePenrose_zero, neg_zero]

/-- The generalized continuation Newton step `s = (Δt / (1 + Δt)) • newtonStep J Fx`. -/
noncomputable def gcnmStep {m n : ℕ} (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (dt / (1 + dt)) • newtonStep J Fx

/-- Definitional unfolding of `gcnmStep`. -/
theorem gcnmStep_def {m n : ℕ} (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : EuclideanSpace ℝ (Fin m)) :
    gcnmStep dt J Fx = (dt / (1 + dt)) • newtonStep J Fx := by
  rfl

/-- `gcnmStep dt J 0 = 0`. -/
@[simp, grind =]
theorem gcnmStep_zero_right {m n : ℕ} (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    gcnmStep dt J 0 = 0 := by
  rw [gcnmStep_def, newtonStep_zero, smul_zero]

/-- `gcnmStep 0 J Fx = 0`. -/
@[simp, grind =]
theorem gcnmStep_zero_left {m n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : EuclideanSpace ℝ (Fin m)) :
    gcnmStep 0 J Fx = 0 := by
  rw [gcnmStep_def, zero_div, zero_smul]

/-- Residual norm function `x ↦ ‖F x‖`. -/
def residualNorm {E G : Type*} [Norm G] (F : E → G) (x : E) : ℝ :=
  ‖F x‖

/-- Definitional unfolding of `residualNorm`. -/
theorem residualNorm_def {E G : Type*} [Norm G] (F : E → G) (x : E) :
    residualNorm F x = ‖F x‖ := by
  rfl

/-- Forward finite-difference Jacobian approximation of `F` at `x` with step `eps`, mapping the
standard basis vector `EuclideanSpace.single i 1` to
`eps⁻¹ • (F (x + eps • EuclideanSpace.single i 1) - F x)`. -/
noncomputable def finiteDiffJacobian {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        ∑ i : Fin n, v i • (eps⁻¹ • (F (x + eps • EuclideanSpace.single i (1 : ℝ)) - F x))
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc] }

/-- Coordinate formula for `finiteDiffJacobian`. -/
theorem finiteDiffJacobian_apply {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    finiteDiffJacobian F x eps v =
      ∑ i : Fin n, v i • (eps⁻¹ • (F (x + eps • EuclideanSpace.single i (1 : ℝ)) - F x)) := by
  rfl

/-- Action of `finiteDiffJacobian` on the `i`-th standard basis vector. -/
@[simp, grind =]
theorem finiteDiffJacobian_single {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (i : Fin n) :
    finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) =
      eps⁻¹ • (F (x + eps • EuclideanSpace.single i (1 : ℝ)) - F x) := by
  rw [finiteDiffJacobian_apply]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
    (by simp [EuclideanSpace.single])
  have h0 : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by simp [EuclideanSpace.single, hj.symm]
  rw [h0, zero_smul]

end CoreOperators

/-! ### Trust-Region Thresholds, Ratios, and Time-Step Updating -/

section ThresholdsAndRatios

/-- Thresholds and multipliers `(η_a, η_1, η_2, γ_1, γ_2, Δt_0)` governing step acceptance,
Jacobian reuse, and adaptive time-step adjustment in the continuation Newton method. -/
@[ext]
structure TrustRegionThresholds where
  /-- Step-acceptance threshold `η_a`. -/
  etaA : ℝ
  /-- Time-step enlargement and Jacobian-reuse threshold `η_1`. -/
  eta1 : ℝ
  /-- Time-step contraction threshold `η_2`. -/
  eta2 : ℝ
  /-- Time-step enlargement factor `γ_1 > 1`. -/
  gamma1 : ℝ
  /-- Time-step contraction factor `0 < γ_2 < 1`. -/
  gamma2 : ℝ
  /-- Initial continuation time step `Δt_0 > 0`. -/
  dt0 : ℝ

/-- Admissibility inequalities `0 < η_a ≤ 1 - η_2`, `0 < η_1 < η_2 < 1`, `1 < γ_1`,
`0 < γ_2 < 1`, and `0 < Δt_0` for `TrustRegionThresholds`. -/
def TrustRegionThresholds.Admissible (th : TrustRegionThresholds) : Prop :=
  0 < th.etaA ∧ th.etaA ≤ 1 - th.eta2 ∧ 0 < th.eta1 ∧ th.eta1 < th.eta2 ∧ th.eta2 < 1 ∧
    1 < th.gamma1 ∧ 0 < th.gamma2 ∧ th.gamma2 < 1 ∧ 0 < th.dt0

/-- Definitional characterization of `TrustRegionThresholds.Admissible`. -/
theorem TrustRegionThresholds.admissible_def (th : TrustRegionThresholds) :
    th.Admissible ↔
      0 < th.etaA ∧ th.etaA ≤ 1 - th.eta2 ∧ 0 < th.eta1 ∧ th.eta1 < th.eta2 ∧ th.eta2 < 1 ∧
        1 < th.gamma1 ∧ 0 < th.gamma2 ∧ th.gamma2 < 1 ∧ 0 < th.dt0 := by rfl

@[simp, grind =]
theorem TrustRegionThresholds.admissible_iff (th : TrustRegionThresholds) :
    th.Admissible ↔
      0 < th.etaA ∧ th.etaA ≤ 1 - th.eta2 ∧ 0 < th.eta1 ∧ th.eta1 < th.eta2 ∧ th.eta2 < 1 ∧
        1 < th.gamma1 ∧ 0 < th.gamma2 ∧ th.gamma2 < 1 ∧ 0 < th.dt0 := by rfl

theorem TrustRegionThresholds.Admissible.etaA_pos {th : TrustRegionThresholds}
    (hth : th.Admissible) : 0 < th.etaA := hth.1

theorem TrustRegionThresholds.Admissible.etaA_le_one_sub_eta2 {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.etaA ≤ 1 - th.eta2 := hth.2.1

theorem TrustRegionThresholds.Admissible.eta1_pos {th : TrustRegionThresholds}
    (hth : th.Admissible) : 0 < th.eta1 := hth.2.2.1

theorem TrustRegionThresholds.Admissible.eta1_lt_eta2 {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.eta1 < th.eta2 := hth.2.2.2.1

theorem TrustRegionThresholds.Admissible.eta2_lt_one {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.eta2 < 1 := hth.2.2.2.2.1

theorem TrustRegionThresholds.Admissible.gamma1_gt_one {th : TrustRegionThresholds}
    (hth : th.Admissible) : 1 < th.gamma1 := hth.2.2.2.2.2.1

theorem TrustRegionThresholds.Admissible.gamma2_pos {th : TrustRegionThresholds}
    (hth : th.Admissible) : 0 < th.gamma2 := hth.2.2.2.2.2.2.1

theorem TrustRegionThresholds.Admissible.gamma2_lt_one {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.gamma2 < 1 := hth.2.2.2.2.2.2.2.1

theorem TrustRegionThresholds.Admissible.dt0_pos {th : TrustRegionThresholds}
    (hth : th.Admissible) : 0 < th.dt0 := hth.2.2.2.2.2.2.2.2

theorem TrustRegionThresholds.Admissible.eta2_pos {th : TrustRegionThresholds}
    (hth : th.Admissible) : 0 < th.eta2 :=
  hth.eta1_pos.trans hth.eta1_lt_eta2

theorem TrustRegionThresholds.Admissible.etaA_lt_one {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.etaA < 1 := by
  linarith [hth.etaA_le_one_sub_eta2, hth.eta2_pos]

theorem TrustRegionThresholds.Admissible.etaA_add_eta1_lt_one {th : TrustRegionThresholds}
    (hth : th.Admissible) : th.etaA + th.eta1 < 1 := by
  linarith [hth.etaA_le_one_sub_eta2, hth.eta1_lt_eta2]

/-- Balanced multiplier condition `th.Admissible ∧ 1 ≤ th.gamma1 * th.gamma2` (satisfied by the
default multipliers `γ_1 = 2` and `γ_2 = 1 / 2`). -/
def TrustRegionThresholds.Balanced (th : TrustRegionThresholds) : Prop :=
  th.Admissible ∧ 1 ≤ th.gamma1 * th.gamma2

/-- Definitional characterization of `TrustRegionThresholds.Balanced`. -/
theorem TrustRegionThresholds.balanced_def (th : TrustRegionThresholds) :
    th.Balanced ↔ th.Admissible ∧ 1 ≤ th.gamma1 * th.gamma2 := by rfl

@[simp, grind =]
theorem TrustRegionThresholds.balanced_iff (th : TrustRegionThresholds) :
    th.Balanced ↔ th.Admissible ∧ 1 ≤ th.gamma1 * th.gamma2 := by rfl

theorem TrustRegionThresholds.Balanced.admissible {th : TrustRegionThresholds}
    (hth : th.Balanced) : th.Admissible := hth.1

theorem TrustRegionThresholds.Balanced.one_le_gamma1_mul_gamma2 {th : TrustRegionThresholds}
    (hth : th.Balanced) : 1 ≤ th.gamma1 * th.gamma2 := hth.2

/-- Concrete default thresholds `η_a = 10⁻⁶`, `η_1 = 1/4`, `η_2 = 3/4`, `γ_1 = 2`, `γ_2 = 1/2`,
`Δt_0 = 1/100`. -/
noncomputable def defaultThresholds : TrustRegionThresholds where
  etaA := 1 / 1000000
  eta1 := 1 / 4
  eta2 := 3 / 4
  gamma1 := 2
  gamma2 := 1 / 2
  dt0 := 1 / 100

@[simp] theorem defaultThresholds_etaA : defaultThresholds.etaA = 1 / 1000000 := by rfl
@[simp] theorem defaultThresholds_eta1 : defaultThresholds.eta1 = 1 / 4 := by rfl
@[simp] theorem defaultThresholds_eta2 : defaultThresholds.eta2 = 3 / 4 := by rfl
@[simp] theorem defaultThresholds_gamma1 : defaultThresholds.gamma1 = 2 := by rfl
@[simp] theorem defaultThresholds_gamma2 : defaultThresholds.gamma2 = 1 / 2 := by rfl
@[simp] theorem defaultThresholds_dt0 : defaultThresholds.dt0 = 1 / 100 := by rfl

/-- `defaultThresholds` satisfies `TrustRegionThresholds.Admissible`. -/
theorem admissible_defaultThresholds : defaultThresholds.Admissible := by
  rw [TrustRegionThresholds.admissible_iff]
  norm_num

/-- `defaultThresholds` satisfies `TrustRegionThresholds.Balanced`. -/
theorem balanced_defaultThresholds : defaultThresholds.Balanced :=
  ⟨admissible_defaultThresholds, by norm_num⟩

/-- Model-based trust ratio `(‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + J s‖)`. -/
noncomputable def modelTrustRatio {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + J s‖)

/-- Definitional unfolding of `modelTrustRatio`. -/
theorem modelTrustRatio_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x s : EuclideanSpace ℝ (Fin n)) :
    modelTrustRatio F J x s = (‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + J s‖) := by
  rfl

/-- Simplified trust ratio `(‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) / ((dt / (1 + dt)) * ‖F x‖)`.
-/
noncomputable def trustRatio {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) / ((dt / (1 + dt)) * ‖F x‖)

/-- Definitional unfolding of `trustRatio`. -/
theorem trustRatio_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    trustRatio F x dt J =
      (‖F x‖ - ‖F (x + gcnmStep dt J (F x))‖) / ((dt / (1 + dt)) * ‖F x‖) := by
  rfl

/-- Effective guarded trust ratio returning `-1` if the linear model increases the residual norm
`‖F x‖ < ‖F x + J (gcnmStep dt J (F x))‖`, and `trustRatio F x dt J` otherwise. -/
noncomputable def effectiveTrustRatio {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  if ‖F x‖ < ‖F x + J (gcnmStep dt J (F x))‖ then -1 else trustRatio F x dt J

/-- Definitional unfolding of `effectiveTrustRatio`. -/
theorem effectiveTrustRatio_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (dt : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    effectiveTrustRatio F x dt J =
      if ‖F x‖ < ‖F x + J (gcnmStep dt J (F x))‖ then -1 else trustRatio F x dt J := by
  rfl

/-- Adaptive time-step update rule: multiplies `dt` by `γ_1` if `|1 - ρ| ≤ η_1`, keeps `dt` if
`η_1 < |1 - ρ| < η_2`, and multiplies `dt` by `γ_2` otherwise. -/
noncomputable def updateDt (th : TrustRegionThresholds) (dt rho : ℝ) : ℝ :=
  if |1 - rho| ≤ th.eta1 then th.gamma1 * dt
  else if |1 - rho| < th.eta2 then dt
  else th.gamma2 * dt

/-- Definitional unfolding of `updateDt`. -/
theorem updateDt_def (th : TrustRegionThresholds) (dt rho : ℝ) :
    updateDt th dt rho =
      if |1 - rho| ≤ th.eta1 then th.gamma1 * dt
      else if |1 - rho| < th.eta2 then dt
      else th.gamma2 * dt := by rfl

theorem updateDt_of_le (th : TrustRegionThresholds) (dt rho : ℝ) (h : |1 - rho| ≤ th.eta1) :
    updateDt th dt rho = th.gamma1 * dt := by
  rw [updateDt_def th dt rho, ite_eq_left h]

theorem updateDt_of_lt_of_lt (th : TrustRegionThresholds) (dt rho : ℝ)
    (h1 : th.eta1 < |1 - rho|) (h2 : |1 - rho| < th.eta2) :
    updateDt th dt rho = dt := by
  rw [updateDt_def th dt rho, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

theorem updateDt_of_ge (th : TrustRegionThresholds) (dt rho : ℝ)
    (h12 : th.eta1 < th.eta2) (h : th.eta2 ≤ |1 - rho|) :
    updateDt th dt rho = th.gamma2 * dt := by
  rw [updateDt_def th dt rho, ite_eq_right (not_le.mpr (h12.trans_le h)),
    ite_eq_right (not_lt.mpr h)]

/-- `updateDt` preserves strict positivity of `dt` for admissible thresholds. -/
theorem updateDt_pos {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ} (hdt : 0 < dt)
    (rho : ℝ) : 0 < updateDt th dt rho := by
  rw [updateDt_def]
  split_ifs
  · exact mul_pos (zero_lt_one.trans hth.gamma1_gt_one) hdt
  · exact hdt
  · exact mul_pos hth.gamma2_pos hdt

/-- Lower bound `γ_2 * dt ≤ updateDt th dt rho` for admissible thresholds and `0 ≤ dt`. -/
theorem gamma2_mul_le_updateDt {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 ≤ dt) (rho : ℝ) : th.gamma2 * dt ≤ updateDt th dt rho := by
  rw [updateDt_def]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (hth.gamma2_lt_one.le.trans hth.gamma1_gt_one.le) hdt
  · exact mul_le_of_le_one_left hdt hth.gamma2_lt_one.le
  · exact le_rfl

/-- Upper bound `updateDt th dt rho ≤ γ_1 * dt` for admissible thresholds and `0 ≤ dt`. -/
theorem updateDt_le_gamma1_mul {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 ≤ dt) (rho : ℝ) : updateDt th dt rho ≤ th.gamma1 * dt := by
  rw [updateDt_def]
  split_ifs
  · exact le_rfl
  · exact le_mul_of_one_le_left hdt hth.gamma1_gt_one.le
  · exact mul_le_mul_of_nonneg_right (hth.gamma2_lt_one.le.trans hth.gamma1_gt_one.le) hdt

/-- Strict enlargement `dt < updateDt th dt rho` when `|1 - rho| ≤ η_1` and `0 < dt`. -/
theorem dt_lt_updateDt_of_le {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 < dt) {rho : ℝ} (h : |1 - rho| ≤ th.eta1) :
    dt < updateDt th dt rho := by
  rw [updateDt_of_le th dt rho h]
  exact lt_mul_of_one_lt_left hdt hth.gamma1_gt_one

/-- Non-contraction `dt ≤ updateDt th dt rho` whenever `|1 - rho| < η_2` and `0 ≤ dt`. -/
theorem dt_le_updateDt_of_lt {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 ≤ dt) {rho : ℝ} (h : |1 - rho| < th.eta2) :
    dt ≤ updateDt th dt rho := by
  rw [updateDt_def]
  split_ifs
  · exact le_mul_of_one_le_left hdt hth.gamma1_gt_one.le
  · exact le_rfl

/-- Strict contraction `updateDt th dt rho < dt` when `η_2 ≤ |1 - rho|` and `0 < dt`. -/
theorem updateDt_lt_dt_of_ge {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 < dt) {rho : ℝ} (h : th.eta2 ≤ |1 - rho|) :
    updateDt th dt rho < dt := by
  rw [updateDt_of_ge th dt rho hth.eta1_lt_eta2 h]
  exact mul_lt_of_lt_one_left hdt hth.gamma2_lt_one

/-- Converse of strict contraction: if `0 < dt` and `updateDt th dt rho < dt` under admissible
thresholds, then `η_2 ≤ |1 - rho|`. -/
theorem eta2_le_abs_of_updateDt_lt {th : TrustRegionThresholds} (hth : th.Admissible) {dt : ℝ}
    (hdt : 0 < dt) {rho : ℝ} (hlt : updateDt th dt rho < dt) :
    th.eta2 ≤ |1 - rho| := by
  by_contra hnot
  exact not_le_of_gt hlt (dt_le_updateDt_of_lt hth hdt.le (lt_of_not_ge hnot))

/-- Unconditional Jacobian-switching rule keeps `Jcur` if `|1 - rho| ≤ η_1` and evaluates
`Jac xNext` otherwise. -/
noncomputable def updjk1NextJac {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds)
    (Jcur : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (rho : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  if |1 - rho| ≤ th.eta1 then Jcur else Jac xNext

/-- Definitional unfolding of `updjk1NextJac`. -/
theorem updjk1NextJac_def {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds)
    (Jcur : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (rho : ℝ) :
    updjk1NextJac Jac th Jcur xNext rho =
      if |1 - rho| ≤ th.eta1 then Jcur else Jac xNext := by rfl

end ThresholdsAndRatios

/-! ### Iterative Transition Systems -/

section IterateSystems

/-- Iterate of the generalized continuation Newton trust-region method governed by the
unconditional Jacobian update rule `updjk1NextJac`. -/
@[ext]
structure Updjk1Iterate (m n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Active Jacobian `J_k`. -/
  jac : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Current continuation time step `Δt_k`. -/
  dt : ℝ
  /-- Most recent trust ratio `ρ_{k-1}`. -/
  rho : ℝ
  /-- Whether the preceding trial step was accepted. -/
  accepted : Bool

/-- Initial iterate for `updjk1Iter`. -/
def updjk1Init {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : Updjk1Iterate m n where
  x := x0
  jac := Jac x0
  dt := th.dt0
  rho := 1
  accepted := true

@[simp, grind =]
theorem updjk1Init_x {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (updjk1Init Jac th x0).x = x0 := by rfl

@[simp, grind =]
theorem updjk1Init_jac {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (updjk1Init Jac th x0).jac = Jac x0 := by rfl

@[simp, grind =]
theorem updjk1Init_dt {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (updjk1Init Jac th x0).dt = th.dt0 := by rfl

@[simp, grind =]
theorem updjk1Init_rho {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (updjk1Init Jac th x0).rho = 1 := by rfl

@[simp, grind =]
theorem updjk1Init_accepted {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (updjk1Init Jac th x0).accepted = true := by rfl

/-- Single transition step using the unconditional Jacobian update `updjk1NextJac`. -/
noncomputable def updjk1Step {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Updjk1Iterate m n) : Updjk1Iterate m n :=
  if F st.x = 0 then
    { x := st.x
      jac := st.jac
      dt := updateDt th st.dt 1
      rho := 1
      accepted := true }
  else
    let s := gcnmStep st.dt st.jac (F st.x)
    let xTrial := st.x + s
    let rhoNew := effectiveTrustRatio F st.x st.dt st.jac
    let dtNew := updateDt th st.dt rhoNew
    if th.etaA ≤ rhoNew then
      { x := xTrial
        jac := updjk1NextJac Jac th st.jac xTrial rhoNew
        dt := dtNew
        rho := rhoNew
        accepted := true }
    else
      { x := st.x
        jac := updjk1NextJac Jac th st.jac st.x rhoNew
        dt := dtNew
        rho := rhoNew
        accepted := false }

/-- Definitional unfolding of `updjk1Step`. -/
theorem updjk1Step_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Updjk1Iterate m n) :
    updjk1Step F Jac th st =
      if F st.x = 0 then
        { x := st.x
          jac := st.jac
          dt := updateDt th st.dt 1
          rho := 1
          accepted := true }
      else
        let s := gcnmStep st.dt st.jac (F st.x)
        let xTrial := st.x + s
        let rhoNew := effectiveTrustRatio F st.x st.dt st.jac
        let dtNew := updateDt th st.dt rhoNew
        if th.etaA ≤ rhoNew then
          { x := xTrial
            jac := updjk1NextJac Jac th st.jac xTrial rhoNew
            dt := dtNew
            rho := rhoNew
            accepted := true }
        else
          { x := st.x
            jac := updjk1NextJac Jac th st.jac st.x rhoNew
            dt := dtNew
            rho := rhoNew
            accepted := false } := by
  rfl

/-- Trajectory of iterates generated by `updjk1Step` from `updjk1Init`. -/
noncomputable def updjk1Iter {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → Updjk1Iterate m n
  | 0 => updjk1Init Jac th x0
  | k + 1 => updjk1Step F Jac th (updjk1Iter F Jac th x0 k)

@[simp, grind =]
theorem updjk1Iter_zero {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    updjk1Iter F Jac th x0 0 = updjk1Init Jac th x0 := by rfl

@[simp, grind =]
theorem updjk1Iter_succ {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    updjk1Iter F Jac th x0 (k + 1) =
      updjk1Step F Jac th (updjk1Iter F Jac th x0 k) := by rfl

/-- Iterate of the exact-Jacobian continuation Newton trust-region method refreshing `J_k = Jac x_k`
at every step (without Jacobian freezing). -/
@[ext]
structure ExactJacobianIterate (m n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current continuation time step `Δt_k`. -/
  dt : ℝ
  /-- Most recent trust ratio `ρ_{k-1}`. -/
  rho : ℝ
  /-- Whether the preceding trial step was accepted. -/
  accepted : Bool

/-- Initial iterate for `exactJacIter`. -/
def exactJacInit {m n : ℕ} (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    ExactJacobianIterate m n where
  x := x0
  dt := th.dt0
  rho := 1
  accepted := true

@[simp, grind =]
theorem exactJacInit_x {m n : ℕ} (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (exactJacInit (m := m) th x0).x = x0 := by rfl

@[simp, grind =]
theorem exactJacInit_dt {m n : ℕ} (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (exactJacInit (m := m) th x0).dt = th.dt0 := by rfl

@[simp, grind =]
theorem exactJacInit_rho {m n : ℕ} (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (exactJacInit (m := m) th x0).rho = 1 := by rfl

@[simp, grind =]
theorem exactJacInit_accepted {m n : ℕ} (th : TrustRegionThresholds)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    (exactJacInit (m := m) th x0).accepted = true := by rfl

/-- Single transition step of the exact-Jacobian continuation Newton trust-region method. -/
noncomputable def exactJacStep {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : ExactJacobianIterate m n) : ExactJacobianIterate m n :=
  if F st.x = 0 then
    { x := st.x
      dt := updateDt th st.dt 1
      rho := 1
      accepted := true }
  else
    let J := Jac st.x
    let s := gcnmStep st.dt J (F st.x)
    let xTrial := st.x + s
    let rhoNew := effectiveTrustRatio F st.x st.dt J
    let dtNew := updateDt th st.dt rhoNew
    if th.etaA ≤ rhoNew then
      { x := xTrial
        dt := dtNew
        rho := rhoNew
        accepted := true }
    else
      { x := st.x
        dt := dtNew
        rho := rhoNew
        accepted := false }

/-- Definitional unfolding of `exactJacStep`. -/
theorem exactJacStep_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : ExactJacobianIterate m n) :
    exactJacStep F Jac th st =
      if F st.x = 0 then
        { x := st.x
          dt := updateDt th st.dt 1
          rho := 1
          accepted := true }
      else
        let J := Jac st.x
        let s := gcnmStep st.dt J (F st.x)
        let xTrial := st.x + s
        let rhoNew := effectiveTrustRatio F st.x st.dt J
        let dtNew := updateDt th st.dt rhoNew
        if th.etaA ≤ rhoNew then
          { x := xTrial
            dt := dtNew
            rho := rhoNew
            accepted := true }
        else
          { x := st.x
            dt := dtNew
            rho := rhoNew
            accepted := false } := by
  rfl

/-- Trajectory of iterates generated by `exactJacStep` from `exactJacInit`. -/
noncomputable def exactJacIter {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → ExactJacobianIterate m n
  | 0 => exactJacInit th x0
  | k + 1 => exactJacStep F Jac th (exactJacIter F Jac th x0 k)

@[simp, grind =]
theorem exactJacIter_zero {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    exactJacIter F Jac th x0 0 = exactJacInit th x0 := by rfl

@[simp, grind =]
theorem exactJacIter_succ {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    exactJacIter F Jac th x0 (k + 1) =
      exactJacStep F Jac th (exactJacIter F Jac th x0 k) := by rfl

/-- Iterate of the literal pseudocode control flow where `flag` (`flag_success_trialstep`) gates
both zero-residual loop termination and Jacobian refresh. -/
@[ext]
structure Alg1LiteralIterate (m n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Stored Jacobian `J_k`. -/
  jac : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Stored minimum-norm Newton direction `s_k^N`. -/
  newtonDir : EuclideanSpace ℝ (Fin n)
  /-- Current continuation time step `Δt_k`. -/
  dt : ℝ
  /-- Stored ratio `ρ_k` from the preceding iteration (initially `1`). -/
  rho : ℝ
  /-- Whether the preceding trial step succeeded (`flag_success_trialstep`). -/
  flag : Bool

/-- Initial iterate for `alg1LiteralIter`. -/
def alg1LiteralInit {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : Alg1LiteralIterate m n where
  x := x0
  jac := Jac x0
  newtonDir := 0
  dt := th.dt0
  rho := 1
  flag := true

@[simp, grind =]
theorem alg1LiteralInit_x {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).x = x0 := by rfl

@[simp, grind =]
theorem alg1LiteralInit_jac {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).jac = Jac x0 := by rfl

@[simp, grind =]
theorem alg1LiteralInit_newtonDir {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).newtonDir = 0 := by rfl

@[simp, grind =]
theorem alg1LiteralInit_dt {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).dt = th.dt0 := by rfl

@[simp, grind =]
theorem alg1LiteralInit_rho {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).rho = 1 := by rfl

@[simp, grind =]
theorem alg1LiteralInit_flag {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    (alg1LiteralInit Jac th x0).flag = true := by rfl

/-- Effective Jacobian selected at the start of a literal loop iteration: refreshes to `Jac st.x`
when `st.flag = true` and `th.eta1 < |1 - st.rho|`, and retains `st.jac` otherwise. -/
noncomputable def alg1LiteralEffJac {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  if st.flag ∧ th.eta1 < |1 - st.rho| then Jac st.x else st.jac

/-- Definitional unfolding of `alg1LiteralEffJac`. -/
theorem alg1LiteralEffJac_def {m n : ℕ}
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) :
    alg1LiteralEffJac Jac th st =
      if st.flag ∧ th.eta1 < |1 - st.rho| then Jac st.x else st.jac := by rfl

/-- Effective Newton direction selected at the start of a literal loop iteration: computes
`newtonStep (alg1LiteralEffJac Jac th st) (F st.x)` when `st.flag = true`, and reuses
`st.newtonDir` otherwise. -/
noncomputable def alg1LiteralEffDir {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) : EuclideanSpace ℝ (Fin n) :=
  if st.flag then newtonStep (alg1LiteralEffJac Jac th st) (F st.x) else st.newtonDir

/-- Definitional unfolding of `alg1LiteralEffDir`. -/
theorem alg1LiteralEffDir_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) :
    alg1LiteralEffDir F Jac th st =
      if st.flag then newtonStep (alg1LiteralEffJac Jac th st) (F st.x) else st.newtonDir := by rfl

/-- Single pass of the literal pseudocode `while` loop, stopping as a fixed point when
`st.flag = true` and `F st.x = 0`. -/
noncomputable def alg1LiteralStep {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) : Alg1LiteralIterate m n :=
  if st.flag ∧ F st.x = 0 then st
  else
    let jacCur := alg1LiteralEffJac Jac th st
    let dirCur := alg1LiteralEffDir F Jac th st
    let s := (st.dt / (1 + st.dt)) • dirCur
    let xTrial := st.x + s
    let rhoNew :=
      if ‖F st.x‖ < ‖F st.x + jacCur s‖ then -1
      else (‖F st.x‖ - ‖F xTrial‖) / ((st.dt / (1 + st.dt)) * ‖F st.x‖)
    let dtNew := updateDt th st.dt rhoNew
    if th.etaA ≤ rhoNew then
      { x := xTrial
        jac := jacCur
        newtonDir := dirCur
        dt := dtNew
        rho := rhoNew
        flag := true }
    else
      { x := st.x
        jac := jacCur
        newtonDir := dirCur
        dt := dtNew
        rho := rhoNew
        flag := false }

/-- Definitional unfolding of `alg1LiteralStep`. -/
theorem alg1LiteralStep_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (st : Alg1LiteralIterate m n) :
    alg1LiteralStep F Jac th st =
      if st.flag ∧ F st.x = 0 then st
      else
        let jacCur := alg1LiteralEffJac Jac th st
        let dirCur := alg1LiteralEffDir F Jac th st
        let s := (st.dt / (1 + st.dt)) • dirCur
        let xTrial := st.x + s
        let rhoNew :=
          if ‖F st.x‖ < ‖F st.x + jacCur s‖ then -1
          else (‖F st.x‖ - ‖F xTrial‖) / ((st.dt / (1 + st.dt)) * ‖F st.x‖)
        let dtNew := updateDt th st.dt rhoNew
        if th.etaA ≤ rhoNew then
          { x := xTrial
            jac := jacCur
            newtonDir := dirCur
            dt := dtNew
            rho := rhoNew
            flag := true }
        else
          { x := st.x
            jac := jacCur
            newtonDir := dirCur
            dt := dtNew
            rho := rhoNew
            flag := false } := by
  rfl

/-- Trajectory of iterates generated by `alg1LiteralStep` from `alg1LiteralInit`. -/
noncomputable def alg1LiteralIter {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) : ℕ → Alg1LiteralIterate m n
  | 0 => alg1LiteralInit Jac th x0
  | k + 1 => alg1LiteralStep F Jac th (alg1LiteralIter F Jac th x0 k)

@[simp, grind =]
theorem alg1LiteralIter_zero {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) :
    alg1LiteralIter F Jac th x0 0 = alg1LiteralInit Jac th x0 := by rfl

@[simp, grind =]
theorem alg1LiteralIter_succ {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Jac : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (th : TrustRegionThresholds) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alg1LiteralIter F Jac th x0 (k + 1) =
      alg1LiteralStep F Jac th (alg1LiteralIter F Jac th x0 k) := by rfl

end IterateSystems

end Papers.arxiv_2103_05829
