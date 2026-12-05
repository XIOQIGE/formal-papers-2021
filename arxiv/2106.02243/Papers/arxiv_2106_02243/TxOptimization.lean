module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2106_02243.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AirComp Transmit Optimization: KKT Analysis and Closed-Form Tx Scaling Factors

Formalizes Section III-B ("Optimal Design of the Tx-Scaling Factors", Proposition 2) of
arXiv:2106.02243v1 under standard Lean axioms.

## Main declarations

* `outerSelf`, `txRegMatrix`, `txLagrangian`, `txLagrangianGradLinearMap`,
  `hasDerivAt_txLagrangian`, `hasFDerivAt_txLagrangian`, `fderiv_txLagrangian_eq_zero_iff`,
  `IsTxKKT`, `isTxKKT_sq_dotProduct_sub_one_le`: outer product, regularized KKT matrix,
  directional/Fréchet derivatives of the per-sensor Lagrangian, KKT stationarity, and sufficiency.
* `rank_outerSelf_eq_one`, `rank_outerSelf_lt_card`, `rank_augmented_outerSelf_eq_one`,
  `infinite_solutions_outerSelf_mulVec`, `pinv_outerSelf`, `minNormTxVec`,
  `outerSelf_mulVec_eq_self_iff`, `dotProduct_minNormTxVec_le`: Scenario 1 ($\lambda = 0$)
  rank-one degeneracy, infinite solutions, Moore–Penrose pseudoinverse, and minimum-norm property.
* `posDef_txRegMatrix`, `isUnit_txRegMatrix`, `mulVec_txRegMatrix_self`,
  `mulVec_txRegMatrix_of_orthogonal`, `inv_mulVec_txRegMatrix_of_orthogonal`, `regTxVec`,
  `dotProduct_regTxVec_self_strictAnti`, `optimalTxLambda`: Scenario 2 ($\lambda > 0$)
  invertibility, invariant eigenpairs, reciprocal inverse eigenvalues, and unique multiplier.
* `optimalTxSensorStacked`, `optimalTxSensor`, `optimalTx`, `isFeasibleTx_optimalTx`,
  `isTxKKT_optimalTxSensorStacked`, `sensorLoss_optimalTxSensor_le`, `cmse_optimalTx_le`,
  `dotProduct_optimalTxSensorStacked_le_one`, `dotProduct_optimalTxSensorStacked_lt_one_of_lt`:
  closed-form optimal Tx scaling factors, feasibility, KKT satisfaction, and global optimality.

## Source correspondence

* Section III-B, Eqs. `\eqref{findbkm}`–`\eqref{eq:opti_1}` (lines 277–305): `outerSelf`,
  `txRegMatrix`, `txLagrangian`, `hasDerivAt_txLagrangian`, `hasFDerivAt_txLagrangian`,
  `fderiv_txLagrangian_eq_zero_iff`, `IsTxKKT`, `isTxKKT_sq_dotProduct_sub_one_le`.
* Section III-B, Scenario 1, Eqs. `\eqref{eq:w}`–(22) (lines 308–344): `rank_outerSelf_eq_one`,
  `rank_outerSelf_lt_card`, `rank_augmented_outerSelf_eq_one`,
  `infinite_solutions_outerSelf_mulVec`, `pinv_outerSelf`, `minNormTxVec`,
  `outerSelf_mulVec_eq_self_iff`, `dotProduct_minNormTxVec_sub_eq_zero`,
  `dotProduct_eq_sub_add_two_mul_add`, `dotProduct_minNormTxVec_le`.
* Section III-B, Scenario 2, Eq. `\eqref{eq:bk}` (lines 346–354): `posDef_txRegMatrix`,
  `isUnit_txRegMatrix`, `mulVec_txRegMatrix_self`, `mulVec_txRegMatrix_of_orthogonal`,
  `inv_mulVec_txRegMatrix_of_orthogonal`, `regTxVec`, `dotProduct_regTxVec_self_strictAnti`,
  `optimalTxLambda`, `dotProduct_regTxVec_eq_iff_eq_optimalTxLambda`.
* Section III-B, Proposition 2 `\label{pro:b}`, Eq. (24) (lines 356–366):
  `optimalTxSensorStacked`, `optimalTxSensor`, `optimalTx`, `isFeasibleSensorTx_optimalTxSensor`,
  `isFeasibleTx_optimalTx`, `isTxKKT_optimalTxSensorStacked`, `sensorLoss_optimalTxSensor_le`,
  `cmse_optimalTx_le`, `dotProduct_optimalTxSensorStacked_le_one`,
  `dotProduct_optimalTxSensorStacked_lt_one_of_lt`.
-/

public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators

/-! ### Subsection III-B: Optimal Design of the Tx Scaling Factors -/

private theorem dotProduct_self_nonneg {n : Type*} [Fintype n] (u : n → ℝ) :
    0 ≤ dotProduct u u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private theorem eq_zero_of_dotProduct_self_eq_zero {n : Type*} [Fintype n]
    {u : n → ℝ} (hu : dotProduct u u = 0) : u = 0 := by
  ext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ u j * u j := fun j _ ↦ mul_self_nonneg (u j)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu i (Finset.mem_univ i))

/-- Rank-one symmetric outer-product matrix $\mathbf{A} = \mathbf{u}\mathbf{u}^\top$. -/
def outerSelf {n : Type*} (u : n → ℝ) : Matrix n n ℝ :=
  vecMulVec u u

/-- Unfolding lemma for `outerSelf`. -/
theorem outerSelf_def {n : Type*} (u : n → ℝ) : outerSelf u = vecMulVec u u := by rfl

/-- Entry access for `outerSelf`. -/
@[simp, grind =]
theorem outerSelf_apply {n : Type*} (u : n → ℝ) (i j : n) : outerSelf u i j = u i * u j := by rfl

/-- `outerSelf u` is symmetric. -/
theorem isSymm_outerSelf {n : Type*} (u : n → ℝ) : (outerSelf u).IsSymm := by
  ext i j; simp [mul_comm]

/-- `outerSelf u` is Hermitian. -/
theorem isHermitian_outerSelf {n : Type*} (u : n → ℝ) : (outerSelf u).IsHermitian := by
  simpa only [isHermitian_iff_isSymm] using isSymm_outerSelf u

/-- `outerSelf u` is positive semidefinite. -/
theorem posSemidef_outerSelf {n : Type*} [Finite n] (u : n → ℝ) : (outerSelf u).PosSemidef := by
  simpa only [outerSelf_def, star_trivial] using posSemidef_vecMulVec_self_star u

/-- Matrix-vector product $(\mathbf{u}\mathbf{u}^\top)\mathbf{v} =
(\mathbf{u}^\top\mathbf{v})\mathbf{u}$. -/
theorem mulVec_outerSelf {n : Type*} [Fintype n] (u v : n → ℝ) :
    (outerSelf u).mulVec v = (dotProduct u v) • u := by
  ext i
  simp only [mulVec, dotProduct, outerSelf_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Square of a rank-one outer product:
$(\mathbf{u}\mathbf{u}^\top)^2 = (\mathbf{u}^\top\mathbf{u})(\mathbf{u}\mathbf{u}^\top)$. -/
theorem outerSelf_mul_outerSelf {n : Type*} [Fintype n] (u : n → ℝ) :
    outerSelf u * outerSelf u = (dotProduct u u) • outerSelf u := by
  ext i j
  simp only [Matrix.mul_apply, outerSelf_apply, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Regularized transmit KKT matrix $\mathbf{h}_k\mathbf{h}_k^\top + \lambda \mathbf{I}$. -/
def txRegMatrix {n : Type*} [DecidableEq n] (u : n → ℝ) (lam : ℝ) : Matrix n n ℝ :=
  outerSelf u + lam • (1 : Matrix n n ℝ)

/-- Unfolding lemma for `txRegMatrix`. -/
theorem txRegMatrix_def {n : Type*} [DecidableEq n] (u : n → ℝ) (lam : ℝ) :
    txRegMatrix u lam = outerSelf u + lam • (1 : Matrix n n ℝ) := by rfl

/-- Matrix-vector product $(\mathbf{u}\mathbf{u}^\top + \lambda\mathbf{I})\mathbf{v} =
(\mathbf{u}^\top\mathbf{v})\mathbf{u} + \lambda\mathbf{v}$. -/
theorem mulVec_txRegMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) (lam : ℝ) (v : n → ℝ) :
    (txRegMatrix u lam).mulVec v = (dotProduct u v) • u + lam • v := by
  rw [txRegMatrix_def, add_mulVec, mulVec_outerSelf, smul_mulVec, one_mulVec]

/-! #### Per-Sensor Lagrangian, Fréchet Derivative, and KKT Conditions -/

/-- Per-sensor Lagrangian $\mathcal{L}_k(\mathbf{b}_k, \lambda) =
(\mathbf{h}_k^\top \mathbf{b}_k - 1)^2 + \lambda(|\mathbf{b}_k|^2 - P)$. -/
def txLagrangian {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ) (bk : Fin M × Fin 2 → ℝ) : ℝ :=
  (dotProduct hk bk - 1) ^ 2 + lam * (dotProduct bk bk - P)

/-- Unfolding lemma for `txLagrangian`. -/
theorem txLagrangian_def {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ)
    (bk : Fin M × Fin 2 → ℝ) :
    txLagrangian hk P lam bk = (dotProduct hk bk - 1) ^ 2 + lam * (dotProduct bk bk - P) := by rfl

/-- Linear functional representing the gradient of `txLagrangian hk P lam` at `bk`, sending
$\mathbf{v} \mapsto 2((\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})\mathbf{b}_k -
\mathbf{h}_k)^\top \mathbf{v}$. -/
def txLagrangianGradLinearMap {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (lam : ℝ)
    (bk : Fin M × Fin 2 → ℝ) : (Fin M × Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct ((2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)) v
  map_add' v w := dotProduct_add _ v w
  map_smul' c v := by simp [dotProduct_smul]

/-- Evaluation lemma for `txLagrangianGradLinearMap`. -/
@[simp, grind =]
theorem txLagrangianGradLinearMap_apply {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (lam : ℝ)
    (bk v : Fin M × Fin 2 → ℝ) :
    txLagrangianGradLinearMap hk lam bk v =
      dotProduct ((2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)) v := by rfl

private theorem txLagrangian_add {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ)
    (bk v : Fin M × Fin 2 → ℝ) :
    txLagrangian hk P lam (bk + v) =
      txLagrangian hk P lam bk +
        dotProduct ((2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)) v +
        ((dotProduct hk v) ^ 2 + lam * dotProduct v v) := by
  simp only [txLagrangian_def, mulVec_txRegMatrix, smul_dotProduct, sub_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_comm v bk, smul_eq_mul]
  ring

/-- Directional derivative of `txLagrangian hk P lam` at `bk` along `v` at $t = 0$. -/
theorem hasDerivAt_txLagrangian {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ)
    (bk v : Fin M × Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ txLagrangian hk P lam (bk + t • v))
      (dotProduct ((2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)) v) 0 := by
  let a := dotProduct ((2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)) v
  let q := (dotProduct hk v) ^ 2 + lam * dotProduct v v
  have hexp : (fun t : ℝ ↦ txLagrangian hk P lam (bk + t • v)) =
      fun t : ℝ ↦ (txLagrangian hk P lam bk + a * t) + q * t ^ 2 := by
    ext t; rw [txLagrangian_add]; simp only [a, q, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun _ : ℝ ↦ txLagrangian hk P lam bk) 0 0 := hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul a
  have h3 : HasDerivAt (fun t : ℝ ↦ q * t ^ 2) (q * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).const_mul q
  simpa [a] using (h1.fun_add h2).fun_add h3

/-- Fréchet derivative of `txLagrangian hk P lam` at `bk`. -/
theorem hasFDerivAt_txLagrangian {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ)
    (bk : Fin M × Fin 2 → ℝ) :
    HasFDerivAt (txLagrangian hk P lam)
      (LinearMap.toContinuousLinearMap (txLagrangianGradLinearMap hk lam bk)) bk := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ v : Fin M × Fin 2 → ℝ,
      txLagrangian hk P lam (bk + v) - txLagrangian hk P lam bk -
          LinearMap.toContinuousLinearMap (txLagrangianGradLinearMap hk lam bk) v =
        (dotProduct hk v) ^ 2 + lam * dotProduct v v := fun v ↦ by
    rw [txLagrangian_add, LinearMap.coe_toContinuousLinearMap', txLagrangianGradLinearMap_apply]
    ring
  simp_rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  let S : ℝ := ∑ i : Fin M × Fin 2, ‖hk i‖
  let C : ℝ := S ^ 2 + ‖lam‖ * (Fintype.card (Fin M × Fin 2) : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ v : Fin M × Fin 2 → ℝ,
      ‖(dotProduct hk v) ^ 2 + lam * dotProduct v v‖ ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    have hhv : ‖dotProduct hk v‖ ≤ S * ‖v‖ := by
      calc ‖∑ i, hk i * v i‖
          ≤ ∑ i, ‖hk i‖ * ‖v i‖ := (norm_sum_le _ _).trans (by simp [norm_mul])
        _ ≤ ∑ i, ‖hk i‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
        _ = S * ‖v‖ := (Finset.sum_mul _ _ _).symm
    have hvv : ‖dotProduct v v‖ ≤ (Fintype.card (Fin M × Fin 2) : ℝ) * ‖v‖ ^ 2 := by
      calc ‖∑ i, v i * v i‖
          ≤ ∑ i, ‖v i * v i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin M × Fin 2, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, sq]
            exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm v i) (norm_nonneg _)
              (norm_nonneg _)
        _ = (Fintype.card (Fin M × Fin 2) : ℝ) * ‖v‖ ^ 2 := by simp
    have hsq : ‖(dotProduct hk v) ^ 2‖ ≤ S ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_pow, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hhv 2
    have hsum := add_le_add hsq (mul_le_mul_of_nonneg_left hvv (norm_nonneg lam))
    have htri : ‖(dotProduct hk v) ^ 2 + lam * dotProduct v v‖ ≤
        ‖(dotProduct hk v) ^ 2‖ + ‖lam‖ * ‖dotProduct v v‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    have hCeq : C * ‖v‖ ^ 2 = S ^ 2 * ‖v‖ ^ 2 +
        ‖lam‖ * ((Fintype.card (Fin M × Fin 2) : ℝ) * ‖v‖ ^ 2) := by simp only [C]; ring
    linarith
  filter_upwards [Metric.ball_mem_nhds (0 : Fin M × Fin 2 → ℝ)
    (div_pos hc (by linarith : 0 < C + 1))] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hCv : C * ‖v‖ ≤ c := by
    have h1 : C * ‖v‖ ≤ (C + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    have h2 : (C + 1) * ‖v‖ < c := by
      simpa [mul_div_cancel₀ c (by linarith : C + 1 ≠ 0)] using
        mul_lt_mul_of_pos_left hv (by linarith : 0 < C + 1)
    linarith
  exact (hbound v).trans <| by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCv (norm_nonneg v)

/-- Vanishing of the Fréchet derivative of `txLagrangian hk P lam` at `bk` is equivalent to the
KKT stationarity equation
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})\mathbf{b}_k = \mathbf{h}_k$. -/
theorem fderiv_txLagrangian_eq_zero_iff {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P lam : ℝ)
    (bk : Fin M × Fin 2 → ℝ) :
    fderiv ℝ (txLagrangian hk P lam) bk = 0 ↔ (txRegMatrix hk lam).mulVec bk = hk := by
  rw [(hasFDerivAt_txLagrangian hk P lam bk).fderiv]
  refine ⟨fun hzero ↦ ?_, fun hstat ↦ ?_⟩
  · let r := (2 : ℝ) • ((txRegMatrix hk lam).mulVec bk - hk)
    have hdot : dotProduct r r = 0 := by simpa [r] using DFunLike.congr_fun hzero r
    exact sub_eq_zero.mp ((smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
      (eq_zero_of_dotProduct_self_eq_zero hdot))
  · ext v; simp [LinearMap.coe_toContinuousLinearMap', hstat]

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for the per-sensor transmit subproblem:
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})\mathbf{b}_k = \mathbf{h}_k$,
$\lambda(|\mathbf{b}_k|^2 - P) = 0$, $|\mathbf{b}_k|^2 - P \le 0$, and $\lambda \ge 0$. -/
def IsTxKKT {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P : ℝ)
    (bk : Fin M × Fin 2 → ℝ) (lam : ℝ) : Prop :=
  (txRegMatrix hk lam).mulVec bk = hk ∧
    lam * (dotProduct bk bk - P) = 0 ∧
    dotProduct bk bk - P ≤ 0 ∧
    0 ≤ lam

/-- Unfolding lemma for `IsTxKKT`. -/
theorem isTxKKT_def {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P : ℝ)
    (bk : Fin M × Fin 2 → ℝ) (lam : ℝ) :
    IsTxKKT hk P bk lam =
      ((txRegMatrix hk lam).mulVec bk = hk ∧
        lam * (dotProduct bk bk - P) = 0 ∧
        dotProduct bk bk - P ≤ 0 ∧
        0 ≤ lam) := by rfl

/-- Global sufficiency of `IsTxKKT`: any primal-dual pair $(\mathbf{b}_k, \lambda)$ satisfying
`IsTxKKT hk P bk lam` globally minimizes $(\mathbf{h}_k^\top \mathbf{b} - 1)^2$ over all
$\mathbf{b}$ with $|\mathbf{b}|^2 \le P$. -/
theorem isTxKKT_sq_dotProduct_sub_one_le {M : ℕ} {hk : Fin M × Fin 2 → ℝ} {P : ℝ}
    {bk : Fin M × Fin 2 → ℝ} {lam : ℝ} (hKKT : IsTxKKT hk P bk lam)
    {b : Fin M × Fin 2 → ℝ} (hb : dotProduct b b ≤ P) :
    (dotProduct hk bk - 1) ^ 2 ≤ (dotProduct hk b - 1) ^ 2 := by
  rcases hKKT with ⟨hstat, hcomp, _, hlam⟩
  have hlag := txLagrangian_add hk P lam bk (b - bk)
  rw [add_sub_cancel, hstat, sub_self, smul_zero, zero_dotProduct, add_zero,
    txLagrangian_def, txLagrangian_def] at hlag
  have hquad : 0 ≤ (dotProduct hk (b - bk)) ^ 2 + lam * dotProduct (b - bk) (b - bk) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (dotProduct_self_nonneg _))
  have hpen : lam * (dotProduct b b - P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hb)
  linarith

/-! #### Scenario 1 ($\lambda = 0$): Rank Degeneracy, Pseudoinverse, and Minimum-Norm Solution -/

/-- For any nonzero vector $\mathbf{h}_k$, the rank-one outer product
$\mathbf{h}_k\mathbf{h}_k^\top$ has matrix rank equal to $1$. -/
theorem rank_outerSelf_eq_one {n : Type*} [Fintype n] {hk : n → ℝ} (hhk : hk ≠ 0) :
    (outerSelf hk).rank = 1 := by
  have hle : (outerSelf hk).rank ≤ 1 := by
    simpa only [outerSelf_def] using Matrix.rank_vecMulVec_le hk hk
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, hk i₀ ≠ 0 := Function.ne_iff.mp hhk
  have hsub : 1 ≤ ((outerSelf hk).submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀)).rank := by
    have hdet : ((outerSelf hk).submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀)).det ≠ 0 := by
      simpa [Matrix.det_fin_one, outerSelf_apply] using mul_ne_zero hi₀ hi₀
    rw [Matrix.rank_of_det_ne_zero hdet]; simp
  exact le_antisymm hle (hsub.trans (Matrix.rank_submatrix_le _ _ _))

/-- For $M \ge 1$ and $\mathbf{h}_k \ne \mathbf{0}$, the rank of $\mathbf{h}_k\mathbf{h}_k^\top$ is
strictly less than its ambient dimension $2M$. -/
theorem rank_outerSelf_lt_card {M : ℕ} (hM : 1 ≤ M) {hk : Fin M × Fin 2 → ℝ} (hhk : hk ≠ 0) :
    (outerSelf hk).rank < Fintype.card (Fin M × Fin 2) := by
  rw [rank_outerSelf_eq_one hhk]; simp only [Fintype.card_prod, Fintype.card_fin]; omega

/-- For any nonzero vector $\mathbf{h}_k$, the augmented matrix
$[\mathbf{h}_k\mathbf{h}_k^\top, \mathbf{h}_k]$ has matrix rank equal to $1$. -/
theorem rank_augmented_outerSelf_eq_one {n : Type*} [Fintype n] {hk : n → ℝ} (hhk : hk ≠ 0) :
    (Matrix.fromCols (outerSelf hk) (Matrix.replicateCol (Fin 1) hk)).rank = 1 := by
  have haug : Matrix.fromCols (outerSelf hk) (Matrix.replicateCol (Fin 1) hk) =
      vecMulVec hk (Sum.elim hk (fun _ : Fin 1 ↦ (1 : ℝ))) := by
    ext i j; cases j <;> simp [outerSelf_apply, vecMulVec_apply]
  have hle : (Matrix.fromCols (outerSelf hk) (Matrix.replicateCol (Fin 1) hk)).rank ≤ 1 := by
    rw [haug]; exact Matrix.rank_vecMulVec_le hk _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, hk i₀ ≠ 0 := Function.ne_iff.mp hhk
  have hsub : 1 ≤ ((Matrix.fromCols (outerSelf hk) (Matrix.replicateCol (Fin 1) hk)).submatrix
      (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))).rank := by
    have hdet : ((Matrix.fromCols (outerSelf hk) (Matrix.replicateCol (Fin 1) hk)).submatrix
        (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ Sum.inr (0 : Fin 1))).det ≠ 0 := by
      simpa [Matrix.det_fin_one] using hi₀
    rw [Matrix.rank_of_det_ne_zero hdet]; simp
  exact le_antisymm hle (hsub.trans (Matrix.rank_submatrix_le _ _ _))

/-- Explicit Moore–Penrose pseudoinverse of $\mathbf{A} = \mathbf{u}\mathbf{u}^\top$:
$(\mathbf{u}\mathbf{u}^\top)^+ = (\mathbf{u}^\top\mathbf{u})^{-2} \mathbf{u}\mathbf{u}^\top$. -/
theorem pinv_outerSelf {n : Type*} [Fintype n] (u : n → ℝ) :
    (outerSelf u).pinv = (dotProduct u u)⁻¹ ^ 2 • outerSelf u := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  by_cases hu : dotProduct u u = 0
  · have hu0 : u = 0 := eq_zero_of_dotProduct_self_eq_zero hu
    have hA0 : outerSelf u = 0 := by ext i j; simp [hu0]
    simp [hA0]
  · have hAG : outerSelf u * ((dotProduct u u)⁻¹ ^ 2 • outerSelf u) =
        (dotProduct u u)⁻¹ • outerSelf u := by
      rw [Matrix.mul_smul, outerSelf_mul_outerSelf, smul_smul]; congr 1; field_simp [hu]
    have hGA : ((dotProduct u u)⁻¹ ^ 2 • outerSelf u) * outerSelf u =
        (dotProduct u u)⁻¹ • outerSelf u := by
      rw [Matrix.smul_mul, outerSelf_mul_outerSelf, smul_smul]; congr 1; field_simp [hu]
    have hHerm : ((dotProduct u u)⁻¹ • outerSelf u).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_outerSelf u).eq]
    refine ⟨?_, ?_, hAG ▸ hHerm, hGA ▸ hHerm⟩
    · rw [hAG, Matrix.smul_mul, outerSelf_mul_outerSelf, smul_smul, inv_mul_cancel₀ hu, one_smul]
    · rw [hGA, Matrix.smul_mul, Matrix.mul_smul, outerSelf_mul_outerSelf, smul_smul, smul_smul]
      congr 1; field_simp [hu]

/-- Minimum-norm pseudoinverse solution $\mathbf{b}_k^\circ =
(\mathbf{h}_k\mathbf{h}_k^\top)^+ \mathbf{h}_k$ for Scenario 1 ($\lambda = 0$). -/
noncomputable def minNormTxVec {n : Type*} [Fintype n] (hk : n → ℝ) : n → ℝ :=
  ((outerSelf hk).pinv).mulVec hk

/-- Unfolding lemma for `minNormTxVec`. -/
theorem minNormTxVec_def {n : Type*} [Fintype n] (hk : n → ℝ) :
    minNormTxVec hk = ((outerSelf hk).pinv).mulVec hk := by rfl

/-- Explicit closed-form simplification
$(\mathbf{h}_k\mathbf{h}_k^\top)^+ \mathbf{h}_k = (\mathbf{h}_k^\top\mathbf{h}_k)^{-1}
\mathbf{h}_k$. -/
theorem minNormTxVec_eq_inv_dotProduct_smul {n : Type*} [Fintype n] (hk : n → ℝ) :
    minNormTxVec hk = (dotProduct hk hk)⁻¹ • hk := by
  rw [minNormTxVec_def, pinv_outerSelf, smul_mulVec, mulVec_outerSelf, smul_smul]
  by_cases hhk : dotProduct hk hk = 0
  · simp [hhk]
  · congr 1; field_simp [hhk]

/-- Squared Euclidean norm of the minimum-norm solution:
$|\mathbf{b}_k^\circ|^2 = (\mathbf{h}_k^\top \mathbf{h}_k)^{-1}$. -/
theorem dotProduct_minNormTxVec_self {n : Type*} [Fintype n] (hk : n → ℝ) :
    dotProduct (minNormTxVec hk) (minNormTxVec hk) = (dotProduct hk hk)⁻¹ := by
  rw [minNormTxVec_eq_inv_dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  by_cases hhk : dotProduct hk hk = 0
  · simp [hhk]
  · field_simp [hhk]

/-- The minimum-norm vector $\mathbf{b}_k^\circ$ satisfies the unregularized stationarity equation
$(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k^\circ = \mathbf{h}_k$. -/
theorem outerSelf_mulVec_minNormTxVec {n : Type*} [Fintype n] (hk : n → ℝ) :
    (outerSelf hk).mulVec (minNormTxVec hk) = hk := by
  rw [minNormTxVec_eq_inv_dotProduct_smul, mulVec_smul, mulVec_outerSelf, smul_smul]
  by_cases hhk : dotProduct hk hk = 0
  · simp [eq_zero_of_dotProduct_self_eq_zero hhk]
  · rw [inv_mul_cancel₀ hhk, one_smul]

/-- When $M \ge 1$ and $\lambda = 0$, the unregularized stationarity equation
$(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k = \mathbf{h}_k$ has infinitely many solutions. -/
theorem infinite_solutions_outerSelf_mulVec {M : ℕ} (hM : 1 ≤ M) (hk : Fin M × Fin 2 → ℝ) :
    {bk : Fin M × Fin 2 → ℝ | (outerSelf hk).mulVec bk = hk}.Infinite := by
  let i₀ : Fin M × Fin 2 := (⟨0, hM⟩, 0)
  let i₁ : Fin M × Fin 2 := (⟨0, hM⟩, 1)
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hexists : ∃ v : Fin M × Fin 2 → ℝ, v ≠ 0 ∧ dotProduct hk v = 0 := by
    by_cases h0 : hk i₀ = 0 ∧ hk i₁ = 0
    · refine ⟨Pi.single i₀ (1 : ℝ), fun hv ↦ by simpa using congrFun hv i₀, ?_⟩
      rw [dotProduct_single, mul_one, h0.1]
    · refine ⟨(-hk i₁) • Pi.single i₀ (1 : ℝ) + (hk i₀) • Pi.single i₁ (1 : ℝ), ?_, ?_⟩
      · intro hv
        have h1 := congrFun hv i₀
        have h2 := congrFun hv i₁
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hi_ne, Pi.single_eq_of_ne hi_ne.symm, mul_one, mul_zero, add_zero,
          zero_add] at h1 h2
        exact h0 ⟨h2, neg_eq_zero.mp h1⟩
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single,
          dotProduct_single]
        simp only [smul_eq_mul]; ring
  rcases hexists with ⟨v, hv_ne, hv_orth⟩
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ ↦ minNormTxVec hk + t • v) ?_ ?_
  · intro t₁ t₂ hEq
    have hsmul : (t₁ - t₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hEq
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left hv_ne).mp hsmul)
  · intro t
    change (outerSelf hk).mulVec (minNormTxVec hk + t • v) = hk
    rw [mulVec_add, mulVec_smul, outerSelf_mulVec_minNormTxVec, mulVec_outerSelf, hv_orth,
      zero_smul, smul_zero, add_zero]

/-- For every $\mathbf{w}$, the Moore–Penrose parameterized vector
$(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k +
(\mathbf{I} - (\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{w}$ solves
$(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k = \mathbf{h}_k$. -/
theorem outerSelf_mulVec_pinv_add_sub_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (hk w : n → ℝ) :
    (outerSelf hk).mulVec
      (((outerSelf hk).pinv).mulVec hk +
        (1 - (outerSelf hk).pinv * outerSelf hk).mulVec w) = hk := by
  rw [mulVec_add, ← minNormTxVec_def, outerSelf_mulVec_minNormTxVec, mulVec_mulVec,
    Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self,
    zero_mulVec, add_zero]

/-- Any solution $\mathbf{b}_k$ to $(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k = \mathbf{h}_k$ is
represented in the Moore–Penrose form with $\mathbf{w} = \mathbf{b}_k$. -/
theorem eq_pinv_mulVec_add_sub_of_outerSelf_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {hk bk : n → ℝ} (hbk : (outerSelf hk).mulVec bk = hk) :
    bk = ((outerSelf hk).pinv).mulVec hk +
      (1 - (outerSelf hk).pinv * outerSelf hk).mulVec bk := by
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hbk, add_sub_cancel]

/-- Complete characterization of the solution set of
$(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k = \mathbf{h}_k$ via the Moore–Penrose pseudoinverse
parameterization. -/
theorem outerSelf_mulVec_eq_self_iff {n : Type*} [Fintype n] [DecidableEq n] (hk bk : n → ℝ) :
    (outerSelf hk).mulVec bk = hk ↔
      ∃ w : n → ℝ,
        bk = ((outerSelf hk).pinv).mulVec hk +
          (1 - (outerSelf hk).pinv * outerSelf hk).mulVec w := by
  refine ⟨fun hbk ↦ ⟨bk, eq_pinv_mulVec_add_sub_of_outerSelf_mulVec_eq hbk⟩, ?_⟩
  rintro ⟨w, rfl⟩; exact outerSelf_mulVec_pinv_add_sub_mulVec hk w

/-- Orthogonality of $\mathbf{b}_k^\circ = \mathbf{A}^+\mathbf{h}_k$ and the residual
$\mathbf{b}_k - \mathbf{b}_k^\circ$ for any solution to $\mathbf{A}\mathbf{b}_k = \mathbf{h}_k$. -/
theorem dotProduct_minNormTxVec_sub_eq_zero {n : Type*} [Fintype n]
    {hk bk : n → ℝ} (hbk : (outerSelf hk).mulVec bk = hk) :
    dotProduct (minNormTxVec hk) (bk - minNormTxVec hk) = 0 := by
  have hHerm : ((outerSelf hk).pinv * outerSelf hk)ᵀ = (outerSelf hk).pinv * outerSelf hk := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul (outerSelf hk)).eq
  have hproj :
      (((outerSelf hk).pinv * outerSelf hk)ᵀ).mulVec (minNormTxVec hk) = minNormTxVec hk := by
    rw [hHerm, minNormTxVec_def, mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]
  calc dotProduct (minNormTxVec hk) (bk - minNormTxVec hk)
      = dotProduct ((((outerSelf hk).pinv * outerSelf hk)ᵀ).mulVec (minNormTxVec hk))
          (bk - minNormTxVec hk) := by rw [hproj]
    _ = dotProduct (minNormTxVec hk)
          (((outerSelf hk).pinv * outerSelf hk).mulVec (bk - minNormTxVec hk)) := by
          rw [mulVec_transpose, dotProduct_mulVec]
    _ = dotProduct (minNormTxVec hk)
          ((outerSelf hk).pinv.mulVec hk - (outerSelf hk).pinv.mulVec hk) := by
          rw [mulVec_sub, ← mulVec_mulVec, hbk, minNormTxVec_def, mulVec_mulVec,
            Matrix.pinv_mul_self_mul_pinv]
    _ = 0 := by rw [sub_self, dotProduct_zero]

/-- Quadratic norm expansion $|\mathbf{b}_k|^2 = |\mathbf{b}_k - \mathbf{b}_k^\circ|^2 +
2(\mathbf{b}_k^\circ)^\top(\mathbf{b}_k - \mathbf{b}_k^\circ) + |\mathbf{b}_k^\circ|^2$. -/
theorem dotProduct_eq_sub_add_two_mul_add {n : Type*} [Fintype n] (bk b₀ : n → ℝ) :
    dotProduct bk bk =
      dotProduct (bk - b₀) (bk - b₀) + 2 * dotProduct b₀ (bk - b₀) + dotProduct b₀ b₀ := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm bk b₀]; ring

/-- Pythagorean norm decomposition
$|\mathbf{b}_k|^2 = |\mathbf{b}_k - \mathbf{b}_k^\circ|^2 + |\mathbf{b}_k^\circ|^2$. -/
theorem dotProduct_eq_add_dotProduct_minNormTxVec {n : Type*} [Fintype n]
    {hk bk : n → ℝ} (hbk : (outerSelf hk).mulVec bk = hk) :
    dotProduct bk bk =
      dotProduct (bk - minNormTxVec hk) (bk - minNormTxVec hk) +
        dotProduct (minNormTxVec hk) (minNormTxVec hk) := by
  rw [dotProduct_eq_sub_add_two_mul_add bk (minNormTxVec hk),
    dotProduct_minNormTxVec_sub_eq_zero hbk, mul_zero, add_zero]

/-- Minimum-norm property $|\mathbf{b}_k^\circ|^2 \le |\mathbf{b}_k|^2$ among all solutions to
$(\mathbf{h}_k\mathbf{h}_k^\top)\mathbf{b}_k = \mathbf{h}_k$. -/
theorem dotProduct_minNormTxVec_le {n : Type*} [Fintype n]
    {hk bk : n → ℝ} (hbk : (outerSelf hk).mulVec bk = hk) :
    dotProduct (minNormTxVec hk) (minNormTxVec hk) ≤ dotProduct bk bk := by
  rw [dotProduct_eq_add_dotProduct_minNormTxVec hbk]
  linarith [dotProduct_self_nonneg (bk - minNormTxVec hk)]

/-! #### Scenario 2 ($\lambda > 0$): Eigenpairs, Regularized Solution, and Strict Monotonicity -/

/-- When $\lambda > 0$, $\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I}$ is positive
definite. -/
theorem posDef_txRegMatrix {n : Type*} [Finite n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) : (txRegMatrix hk lam).PosDef := by
  rw [txRegMatrix_def]; exact (PosDef.one.smul hlam).posSemidef_add (posSemidef_outerSelf hk)

/-- When $\lambda > 0$, $\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I}$ is invertible. -/
theorem isUnit_txRegMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) : IsUnit (txRegMatrix hk lam) :=
  (posDef_txRegMatrix hk hlam).isUnit

/-- $\mathbf{h}_k$ is a $\lambda$-invariant eigenvector of
$\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I}$ with eigenvalue
$|\mathbf{h}_k|^2 + \lambda$. -/
theorem mulVec_txRegMatrix_self {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) (lam : ℝ) :
    (txRegMatrix hk lam).mulVec hk = (dotProduct hk hk + lam) • hk := by
  rw [mulVec_txRegMatrix, add_smul]

/-- Every $\mathbf{v} \perp \mathbf{h}_k$ is a $\lambda$-invariant eigenvector of
$\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I}$ with eigenvalue $\lambda$. -/
theorem mulVec_txRegMatrix_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {hk v : n → ℝ} (lam : ℝ) (h : dotProduct hk v = 0) :
    (txRegMatrix hk lam).mulVec v = lam • v := by
  rw [mulVec_txRegMatrix, h, zero_smul, zero_add]

/-- When $\lambda > 0$, every $\mathbf{v} \perp \mathbf{h}_k$ is an eigenvector of
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}$ with reciprocal eigenvalue
$\lambda^{-1}$. -/
theorem inv_mulVec_txRegMatrix_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {hk v : n → ℝ} {lam : ℝ} (hlam : 0 < lam) (h : dotProduct hk v = 0) :
    (txRegMatrix hk lam)⁻¹.mulVec v = lam⁻¹ • v := by
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_txRegMatrix hk hlam)
  apply (posDef_txRegMatrix hk hlam).mulVec_injective
  rw [mulVec_mulVec, (txRegMatrix hk lam).mul_nonsing_inv hdet, one_mulVec, mulVec_smul,
    mulVec_txRegMatrix_of_orthogonal lam h, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

/-- Regularized transmit scaling solution
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k$ for $\lambda > 0$. -/
noncomputable def regTxVec {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) (lam : ℝ) : n → ℝ :=
  ((txRegMatrix hk lam)⁻¹).mulVec hk

/-- Unfolding lemma for `regTxVec`. -/
theorem regTxVec_def {n : Type*} [Fintype n] [DecidableEq n] (hk : n → ℝ) (lam : ℝ) :
    regTxVec hk lam = ((txRegMatrix hk lam)⁻¹).mulVec hk := by rfl

/-- When $\lambda > 0$, `regTxVec hk lam` solves
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})\mathbf{b}_k = \mathbf{h}_k$. -/
theorem txRegMatrix_mulVec_regTxVec {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (txRegMatrix hk lam).mulVec (regTxVec hk lam) = hk := by
  have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_txRegMatrix hk hlam)
  rw [regTxVec_def, mulVec_mulVec, (txRegMatrix hk lam).mul_nonsing_inv hdet, one_mulVec]

/-- When $\lambda > 0$, `regTxVec hk lam` is the unique solution to
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})\mathbf{b}_k = \mathbf{h}_k$. -/
theorem txRegMatrix_mulVec_eq_self_iff {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) (bk : n → ℝ) :
    (txRegMatrix hk lam).mulVec bk = hk ↔ bk = regTxVec hk lam :=
  ⟨fun hbk ↦ (posDef_txRegMatrix hk hlam).mulVec_injective
      (hbk.trans (txRegMatrix_mulVec_regTxVec hk hlam).symm),
    fun hEq ↦ hEq ▸ txRegMatrix_mulVec_regTxVec hk hlam⟩

/-- Closed-form collinear simplification of `regTxVec`:
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k =
(|\mathbf{h}_k|^2 + \lambda)^{-1}\mathbf{h}_k$. -/
theorem regTxVec_eq_inv_add_smul {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    regTxVec hk lam = (dotProduct hk hk + lam)⁻¹ • hk := by
  symm; rw [← txRegMatrix_mulVec_eq_self_iff hk hlam]
  have hdenom : dotProduct hk hk + lam ≠ 0 := by linarith [dotProduct_self_nonneg hk]
  rw [mulVec_smul, mulVec_txRegMatrix_self, smul_smul, inv_mul_cancel₀ hdenom, one_smul]

/-- Closed-form squared norm
$|(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k|^2 =
|\mathbf{h}_k|^2 / (|\mathbf{h}_k|^2 + \lambda)^2$. -/
theorem dotProduct_regTxVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (hk : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dotProduct (regTxVec hk lam) (regTxVec hk lam) =
      dotProduct hk hk / (dotProduct hk hk + lam) ^ 2 := by
  rw [regTxVec_eq_inv_add_smul hk hlam, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, div_eq_mul_inv, ← inv_pow]; ring

/-- When $\mathbf{h}_k \ne \mathbf{0}$,
$|(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k|^2$ is strictly decreasing
in $\lambda > 0$. -/
theorem dotProduct_regTxVec_self_strictAnti {n : Type*} [Fintype n] [DecidableEq n]
    {hk : n → ℝ} (hhk : hk ≠ 0) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) :
    dotProduct (regTxVec hk lam₂) (regTxVec hk lam₂) <
      dotProduct (regTxVec hk lam₁) (regTxVec hk lam₁) := by
  rw [dotProduct_regTxVec_self hk hlam₁, dotProduct_regTxVec_self hk (hlam₁.trans hlam)]
  have hnorm_pos : 0 < dotProduct hk hk :=
    lt_of_le_of_ne' (dotProduct_self_nonneg hk)
      (fun h0 ↦ hhk (eq_zero_of_dotProduct_self_eq_zero h0))
  have h1 : 0 < dotProduct hk hk + lam₁ := by linarith
  have h2 : dotProduct hk hk + lam₁ < dotProduct hk hk + lam₂ := by linarith
  have hsq : (dotProduct hk hk + lam₁) ^ 2 < (dotProduct hk hk + lam₂) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos h1, abs_of_pos (h1.trans h2)])
  exact div_lt_div_of_pos_left hnorm_pos (sq_pos_of_pos h1) hsq

/-- Closed-form Lagrange multiplier
$\lambda^\star = \sqrt{|\mathbf{h}_k|^2 / P} - |\mathbf{h}_k|^2$ solving the boundary power
constraint $|(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k|^2 = P$. -/
noncomputable def optimalTxLambda {n : Type*} [Fintype n] (hk : n → ℝ) (P : ℝ) : ℝ :=
  Real.sqrt (dotProduct hk hk / P) - dotProduct hk hk

/-- Unfolding lemma for `optimalTxLambda`. -/
theorem optimalTxLambda_def {n : Type*} [Fintype n] (hk : n → ℝ) (P : ℝ) :
    optimalTxLambda hk P = Real.sqrt (dotProduct hk hk / P) - dotProduct hk hk := by rfl

/-- When $0 < P < |(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2$, `optimalTxLambda hk P` is
strictly positive. -/
theorem optimalTxLambda_pos {n : Type*} [Fintype n] {hk : n → ℝ} {P : ℝ} (hP : 0 < P)
    (hExceed : P < dotProduct (minNormTxVec hk) (minNormTxVec hk)) :
    0 < optimalTxLambda hk P := by
  rw [dotProduct_minNormTxVec_self] at hExceed
  have hnorm_pos : 0 < dotProduct hk hk := inv_pos.mp (hP.trans hExceed)
  have hlt : dotProduct hk hk < P⁻¹ := by simpa only [inv_inv] using inv_strictAnti₀ hP hExceed
  have hsq_lt : (dotProduct hk hk) ^ 2 < dotProduct hk hk / P := by
    rw [sq, div_eq_mul_inv]; exact mul_lt_mul_of_pos_left hlt hnorm_pos
  have hsqrt_lt : dotProduct hk hk < Real.sqrt (dotProduct hk hk / P) :=
    (Real.sqrt_sq hnorm_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
  rw [optimalTxLambda_def]; linarith

/-- When $0 < P$ and $|(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2 \le P$, one has
`optimalTxLambda hk P ≤ 0`. -/
theorem optimalTxLambda_nonpos {n : Type*} [Fintype n] {hk : n → ℝ} {P : ℝ} (hP : 0 < P)
    (hFeas : dotProduct (minNormTxVec hk) (minNormTxVec hk) ≤ P) :
    optimalTxLambda hk P ≤ 0 := by
  rw [dotProduct_minNormTxVec_self] at hFeas; rw [optimalTxLambda_def]
  have hnorm_nonneg := dotProduct_self_nonneg hk
  by_cases h0 : dotProduct hk hk = 0
  · simp [h0]
  · have hnorm_pos : 0 < dotProduct hk hk := lt_of_le_of_ne' hnorm_nonneg h0
    have hle : P⁻¹ ≤ dotProduct hk hk := by
      simpa only [inv_inv] using (inv_le_inv₀ hP (inv_pos.mpr hnorm_pos)).mpr hFeas
    have hdiv_le : dotProduct hk hk / P ≤ (dotProduct hk hk) ^ 2 := by
      rw [sq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hle hnorm_nonneg
    linarith [(Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq hnorm_nonneg)]

/-- When $0 < P < |(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2$, the regularized solution at
$\lambda = \mathrm{optimalTxLambda}(\mathbf{h}_k, P)$ satisfies the active power constraint. -/
theorem dotProduct_regTxVec_optimalTxLambda {n : Type*} [Fintype n] [DecidableEq n]
    {hk : n → ℝ} {P : ℝ} (hP : 0 < P)
    (hExceed : P < dotProduct (minNormTxVec hk) (minNormTxVec hk)) :
    dotProduct (regTxVec hk (optimalTxLambda hk P))
        (regTxVec hk (optimalTxLambda hk P)) = P := by
  rw [dotProduct_regTxVec_self hk (optimalTxLambda_pos hP hExceed), optimalTxLambda_def,
    add_sub_cancel]
  rw [dotProduct_minNormTxVec_self] at hExceed
  have hnorm_pos : 0 < dotProduct hk hk := inv_pos.mp (hP.trans hExceed)
  rw [Real.sq_sqrt (div_nonneg hnorm_pos.le hP.le)]
  have hne : dotProduct hk hk ≠ 0 := hnorm_pos.ne'
  have hPne : P ≠ 0 := hP.ne'
  field_simp [hne, hPne]

/-- When $0 < P < |(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2$, `optimalTxLambda hk P` is the
unique positive multiplier $\lambda > 0$ solving
$|(\mathbf{h}_k\mathbf{h}_k^\top + \lambda\mathbf{I})^{-1}\mathbf{h}_k|^2 = P$. -/
theorem dotProduct_regTxVec_eq_iff_eq_optimalTxLambda {n : Type*} [Fintype n] [DecidableEq n]
    {hk : n → ℝ} {P : ℝ} (hP : 0 < P)
    (hExceed : P < dotProduct (minNormTxVec hk) (minNormTxVec hk))
    {lam : ℝ} (hlam : 0 < lam) :
    dotProduct (regTxVec hk lam) (regTxVec hk lam) = P ↔ lam = optimalTxLambda hk P := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ dotProduct_regTxVec_optimalTxLambda hP hExceed⟩
  have hlamStar := optimalTxLambda_pos hP hExceed
  have hStarEq := dotProduct_regTxVec_optimalTxLambda hP hExceed
  have hhk : hk ≠ 0 := fun h0 ↦ by
    rw [dotProduct_minNormTxVec_self, h0, dotProduct_zero, _root_.inv_zero] at hExceed; linarith
  rcases lt_trichotomy lam (optimalTxLambda hk P) with hlt | rfl | hgt
  · linarith [dotProduct_regTxVec_self_strictAnti hhk hlam hlt]
  · rfl
  · linarith [dotProduct_regTxVec_self_strictAnti hhk hlamStar hgt]

/-! #### Closed-Form Optimal Tx Scaling Factor (Proposition 2) -/

/-- Closed-form optimal stacked transmit scaling vector $\mathbf{b}_k^\star$ for sensor $k$:
equals $(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k$ if
$|(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2 \le P$, and
$(\mathbf{h}_k\mathbf{h}_k^\top + \lambda^\star\mathbf{I})^{-1}\mathbf{h}_k$ otherwise. -/
noncomputable def optimalTxSensorStacked {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P : ℝ) :
    Fin M × Fin 2 → ℝ :=
  if dotProduct (minNormTxVec hk) (minNormTxVec hk) ≤ P then minNormTxVec hk
  else regTxVec hk (optimalTxLambda hk P)

/-- Unfolding lemma for `optimalTxSensorStacked`. -/
theorem optimalTxSensorStacked_def {M : ℕ} (hk : Fin M × Fin 2 → ℝ) (P : ℝ) :
    optimalTxSensorStacked hk P =
      if dotProduct (minNormTxVec hk) (minNormTxVec hk) ≤ P then minNormTxVec hk
      else regTxVec hk (optimalTxLambda hk P) := by rfl

/-- Closed-form optimal per-frequency transmit scaling factor $\mathbf{b}_{km}^\star$. -/
noncomputable def optimalTxSensor {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (P : ℝ) (k : Fin K) : Fin M → Fin 2 → ℝ :=
  unstackVec (optimalTxSensorStacked (effectiveChannelVec h g k) P)

/-- Unfolding lemma for `optimalTxSensor`. -/
theorem optimalTxSensor_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (P : ℝ) (k : Fin K) :
    optimalTxSensor h g P k =
      unstackVec (optimalTxSensorStacked (effectiveChannelVec h g k) P) := by rfl

/-- Stacking `optimalTxSensor` recovers `optimalTxSensorStacked`. -/
@[simp]
theorem stackVec_optimalTxSensor {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (P : ℝ) (k : Fin K) :
    stackVec (optimalTxSensor h g P k) =
      optimalTxSensorStacked (effectiveChannelVec h g k) P := by rfl

/-- Closed-form optimal joint transmit scaling factors $\{\mathbf{b}_{km}^\star\}$. -/
noncomputable def optimalTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (P : ℝ) : Fin K → Fin M → Fin 2 → ℝ :=
  fun k ↦ optimalTxSensor h g P k

/-- Unfolding lemma for `optimalTx`. -/
theorem optimalTx_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ) (P : ℝ) :
    optimalTx h g P = fun k ↦ optimalTxSensor h g P k := by rfl

/-- Per-sensor access for `optimalTx`. -/
@[simp, grind =]
theorem optimalTx_apply {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (P : ℝ) (k : Fin K) :
    optimalTx h g P k = optimalTxSensor h g P k := by rfl

/-- For $P > 0$, `optimalTxSensorStacked hk P` satisfies $|\mathbf{b}_k^\star|^2 \le P$. -/
theorem dotProduct_optimalTxSensorStacked_le {M : ℕ} (hk : Fin M × Fin 2 → ℝ)
    {P : ℝ} (hP : 0 < P) :
    dotProduct (optimalTxSensorStacked hk P) (optimalTxSensorStacked hk P) ≤ P := by
  rw [optimalTxSensorStacked_def]
  split_ifs with hFeas
  · exact hFeas
  · exact (dotProduct_regTxVec_optimalTxLambda hP (lt_of_not_ge hFeas)).le

/-- For $P > 0$, `optimalTxSensor h g P k` satisfies `IsFeasibleSensorTx P`. -/
theorem isFeasibleSensorTx_optimalTxSensor {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) {P : ℝ} (hP : 0 < P) (k : Fin K) :
    IsFeasibleSensorTx P (optimalTxSensor h g P k) := by
  rw [isFeasibleSensorTx_iff, sensorPower_def, ← dotProduct_stackVec, stackVec_optimalTxSensor]
  exact dotProduct_optimalTxSensorStacked_le (effectiveChannelVec h g k) hP

/-- For $P > 0$, `optimalTx h g P` satisfies `IsFeasibleTx P`. -/
theorem isFeasibleTx_optimalTx {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) {P : ℝ} (hP : 0 < P) :
    IsFeasibleTx P (optimalTx h g P) :=
  fun k ↦ isFeasibleSensorTx_optimalTxSensor h g hP k

/-- For $P > 0$, `(optimalTxSensorStacked hk P, max 0 (optimalTxLambda hk P))` satisfies
`IsTxKKT hk P`. -/
theorem isTxKKT_optimalTxSensorStacked {M : ℕ} (hk : Fin M × Fin 2 → ℝ)
    {P : ℝ} (hP : 0 < P) :
    IsTxKKT hk P (optimalTxSensorStacked hk P) (max 0 (optimalTxLambda hk P)) := by
  rw [isTxKKT_def, optimalTxSensorStacked_def]
  split_ifs with hFeas
  · rw [max_eq_left (optimalTxLambda_nonpos hP hFeas)]
    refine ⟨?_, by ring, by linarith, le_refl 0⟩
    rw [txRegMatrix_def, zero_smul, add_zero, outerSelf_mulVec_minNormTxVec]
  · have hExceed : P < dotProduct (minNormTxVec hk) (minNormTxVec hk) := lt_of_not_ge hFeas
    have hlam_pos : 0 < optimalTxLambda hk P := optimalTxLambda_pos hP hExceed
    rw [max_eq_right hlam_pos.le]
    have hnorm := dotProduct_regTxVec_optimalTxLambda hP hExceed
    refine ⟨txRegMatrix_mulVec_regTxVec hk hlam_pos, by rw [hnorm, sub_self, mul_zero],
      by rw [hnorm, sub_self], hlam_pos.le⟩

/-- For $P > 0$, `optimalTxSensor h g P k` globally minimizes `sensorLoss h g k` over all feasible
transmit scaling factors `IsFeasibleSensorTx P bk`. -/
theorem sensorLoss_optimalTxSensor_le {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) {P : ℝ} (hP : 0 < P) (k : Fin K)
    {bk : Fin M → Fin 2 → ℝ} (hbk : IsFeasibleSensorTx P bk) :
    sensorLoss h g k (optimalTxSensor h g P k) ≤ sensorLoss h g k bk := by
  rw [sensorLoss_eq_sq_dotProduct_effectiveChannelVec,
    sensorLoss_eq_sq_dotProduct_effectiveChannelVec, stackVec_optimalTxSensor]
  have hbk_dot : dotProduct (stackVec bk) (stackVec bk) ≤ P := by
    rwa [dotProduct_stackVec, ← sensorPower_def, ← isFeasibleSensorTx_iff]
  exact isTxKKT_sq_dotProduct_sub_one_le
    (isTxKKT_optimalTxSensorStacked (effectiveChannelVec h g k) hP) hbk_dot

/-- For $P > 0$, `optimalTx h g P` globally minimizes `cmse h σ g b` over all jointly feasible
transmit scaling factors `IsFeasibleTx P b`. -/
theorem cmse_optimalTx_le {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) {P : ℝ} (hP : 0 < P)
    {b : Fin K → Fin M → Fin 2 → ℝ} (hb : IsFeasibleTx P b) :
    cmse h σ g (optimalTx h g P) ≤ cmse h σ g b := by
  rw [cmse_eq_sum_sensorLoss_add, cmse_eq_sum_sensorLoss_add]
  have hsum : ∑ k : Fin K, sensorLoss h g k (optimalTx h g P k) ≤
      ∑ k : Fin K, sensorLoss h g k (b k) :=
    Finset.sum_le_sum fun k _ ↦ sensorLoss_optimalTxSensor_le h g hP k (hb k)
  linarith

/-- For $P > 0$, the optimal stacked transmit scaling vector satisfies the sub-unity
signal-alignment bound $\mathbf{h}_k^\top \mathbf{b}_k^\star \le 1$. -/
theorem dotProduct_optimalTxSensorStacked_le_one {M : ℕ} (hk : Fin M × Fin 2 → ℝ)
    {P : ℝ} (hP : 0 < P) :
    dotProduct hk (optimalTxSensorStacked hk P) ≤ 1 := by
  rw [optimalTxSensorStacked_def]
  split_ifs with hFeas
  · rw [minNormTxVec_eq_inv_dotProduct_smul, dotProduct_smul, smul_eq_mul]
    by_cases hhk : dotProduct hk hk = 0
    · simp [hhk]
    · rw [inv_mul_cancel₀ hhk]
  · have hlam := optimalTxLambda_pos hP (lt_of_not_ge hFeas)
    rw [regTxVec_eq_inv_add_smul hk hlam, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul,
      div_le_one (by linarith [dotProduct_self_nonneg hk])]
    linarith

/-- When $0 < P < |(\mathbf{h}_k\mathbf{h}_k^\top)^+\mathbf{h}_k|^2$, the optimal stacked transmit
scaling vector satisfies $\mathbf{h}_k^\top \mathbf{b}_k^\star < 1$. -/
theorem dotProduct_optimalTxSensorStacked_lt_one_of_lt {M : ℕ} {hk : Fin M × Fin 2 → ℝ}
    {P : ℝ} (hP : 0 < P)
    (hExceed : P < dotProduct (minNormTxVec hk) (minNormTxVec hk)) :
    dotProduct hk (optimalTxSensorStacked hk P) < 1 := by
  rw [optimalTxSensorStacked_def]
  split_ifs with hFeas
  · linarith
  · have hlam := optimalTxLambda_pos hP hExceed
    rw [regTxVec_eq_inv_add_smul hk hlam, dotProduct_smul, smul_eq_mul, ← div_eq_inv_mul,
      div_lt_one (by linarith [dotProduct_self_nonneg hk])]
    linarith

end Papers.arxiv_2106_02243
