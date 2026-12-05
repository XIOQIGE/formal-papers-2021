module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13782.RobustReformulation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-!
# Multiuser AO–PGD Beamforming without Direct Links (Section IV.A)

This module formalizes Section IV.A (Eqs. (40)–(52), Proposition 1, Algorithm 2, and Remark 2)
of Guangyang Zhang, Chao Shen, Bo Ai, and Zhangdui Zhong, *Robust Symbol-Level Precoding and
Passive Beamforming for IRS-Aided Communications* (`arXiv:2108.13782v1`).

All results are proved under standard Lean axioms using Mathlib's canonical carriers
(`WithLp.toLp 2`, `Convex`, `ConcaveOn`, `StrictConcaveOn`, `HasFDerivAt`, `EReal`,
`convexHull ℝ`, and `Filter.Tendsto`).

## Main declarations

* `robustMargin`, `txSubproblemFeasibleSet`, `convex_txSubproblemFeasibleSet`,
  `isClosed_txSubproblemFeasibleSet`, `exists_min_txSubproblem`,
  `exists_tight_constraint_of_optimal_ne_zero`, `exists_tight_constraint_of_optimal`:
  transmit beamforming SOCP subproblem, existence of optimal precoders, and boundary tightness.
* `phaseSubproblemFeasibleSet`, `phaseMarginObj`, `concaveOn_phaseMarginObj`,
  `IsRelaxedEnvelope`, `envelopePenalty`, `envelopePenalty_eq`,
  `envelopePenalty_le_zero_of_isRelaxedEnvelope`, `envelopePenalty_eq_zero_iff_unitModulus`,
  `penalizedPhaseObj`, `pgdFeasibleSet`, `convex_pgdFeasibleSet`, `isCompact_pgdFeasibleSet`:
  phase shift feasibility, margin maximization, constant-envelope relaxation, and penalty.
* `envelopePenaltyGrad`, `envelopePenalty_sub_eq`, `hasFDerivAt_envelopePenalty`,
  `pgdExtrapolatedPoint`, `pgdProximalObj`, `strictConcaveOn_pgdProximalObj`,
  `existsUnique_pgdProximal_maximizer`, `IsPGDTrace`, `exists_isPGDTrace`,
  `pgd_sufficient_ascent`, `pgd_obj_monotone`, `pgd_obj_tendsto`, `pgd_step_tendsto_zero`,
  `pgd_exists_clusterPoint`, `pgd_clusterPoint_proximal_fixedPoint`,
  `pgd_clusterPoint_stationary`: PGD proximal subproblems, sufficient ascent, convergence of
  iterates, and first-order stationarity of every cluster point.
* `alg2IndicatorObj`, `IsAlg2Trace`, `alg2IndicatorObj_step_le`,
  `proposition1_alg2_power_antitone`, `proposition1_alg2_power_tendsto`, `exists_isAlg2Trace`:
  Proposition 1 (monotonicity and convergence of the Algorithm 2 power sequence) and trace
  existence.
* `discretePhasePoint`, `discretePhaseSet`, `norm_discretePhasePoint`,
  `IsFiniteResRelaxedFeasible`, `convex_isFiniteResRelaxedFeasible`,
  `isRelaxedEnvelope_of_isFiniteResRelaxedFeasible`: Remark 2 finite-resolution IRS convex-hull
  relaxation.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2108_13782

/-! ### Private Euclidean & Continuity Helpers -/

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem continuous_norm_toLp {ι : Type*} [Fintype ι] :
    Continuous (fun v : ι → ℝ ↦ ‖WithLp.toLp 2 v‖) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

private theorem continuous_bilinearForm_right {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (H : Matrix m n ℝ) :
    Continuous (fun v : n → ℝ ↦ bilinearForm u H v) := by
  have h : (fun v : n → ℝ ↦ bilinearForm u H v) =
      fun v ↦ ∑ i : m, ∑ j : n, u i * H i j * v j := funext (bilinearForm_eq_sum u H)
  rw [h]
  exact continuous_finset_sum' _ (fun i _ ↦
    continuous_finset_sum' _ (fun j _ ↦ continuous_const.mul (continuous_apply j)))

private theorem continuous_bilinearForm_left {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (v : n → ℝ) :
    Continuous (fun u : m → ℝ ↦ bilinearForm u H v) := by
  have h : (fun u : m → ℝ ↦ bilinearForm u H v) =
      fun u ↦ ∑ i : m, ∑ j : n, u i * H i j * v j := funext (fun u ↦ bilinearForm_eq_sum u H v)
  rw [h]
  exact continuous_finset_sum' _ (fun i _ ↦
    continuous_finset_sum' _ (fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul continuous_const))

private theorem continuous_vecMul_left {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    Continuous (fun u : m → ℝ ↦ Matrix.vecMul u A) :=
  continuous_pi (fun _ ↦ continuous_finset_sum' _ (fun i _ ↦
    (continuous_apply i).mul continuous_const))

private theorem norm_toLp_smul_nonneg {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) (v : ι → ℝ) :
    ‖WithLp.toLp 2 (t • v)‖ = t * ‖WithLp.toLp 2 v‖ := by
  change ‖t • WithLp.toLp 2 v‖ = _
  rw [norm_smul, Real.norm_of_nonneg ht]

private theorem norm_toLp_convex_comb_le {ι : Type*} [Fintype ι]
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (u v : ι → ℝ) :
    ‖WithLp.toLp 2 (p • u + q • v)‖ ≤ p * ‖WithLp.toLp 2 u‖ + q * ‖WithLp.toLp 2 v‖ := by
  have hadd : ‖WithLp.toLp 2 (p • u + q • v)‖ ≤
      ‖WithLp.toLp 2 (p • u)‖ + ‖WithLp.toLp 2 (q • v)‖ :=
    norm_add_le (WithLp.toLp 2 (p • u)) (WithLp.toLp 2 (q • v))
  rwa [norm_toLp_smul_nonneg hp, norm_toLp_smul_nonneg hq] at hadd

private theorem norm_toLp_sq_sub_expand {ι : Type*} [Fintype ι] (u v y : ι → ℝ) :
    ‖WithLp.toLp 2 (u - y)‖ ^ 2 - ‖WithLp.toLp 2 (v - y)‖ ^ 2 =
      ‖WithLp.toLp 2 (u - v)‖ ^ 2 + 2 * dotProduct (v - y) (u - v) := by
  rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, dotProduct,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ by simp only [Pi.sub_apply]; ring)

private theorem norm_toLp_sq_convex_comb {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p + q = 1) (u v y : ι → ℝ) :
    p * ‖WithLp.toLp 2 (u - y)‖ ^ 2 + q * ‖WithLp.toLp 2 (v - y)‖ ^ 2 -
        ‖WithLp.toLp 2 ((p • u + q • v) - y)‖ ^ 2 =
      p * q * ‖WithLp.toLp 2 (u - v)‖ ^ 2 := by
  rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hq : q = 1 - p := by linarith
  subst hq; ring

private theorem norm_toLp_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h ↦ hv ?_))
  exact congrArg WithLp.ofLp (norm_eq_zero.mp h)

private theorem abs_apply_le_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ ‖WithLp.toLp 2 v‖ := by
  have hsq : (v i) ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_toLp_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at hsqrt

private theorem bilinearForm_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (H : Matrix m n ℝ) (t : ℝ) (v : n → ℝ) :
    bilinearForm u H (t • v) = t * bilinearForm u H v := by
  rw [bilinearForm_def, bilinearForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem bilinearForm_add_right {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (H : Matrix m n ℝ) (v₁ v₂ : n → ℝ) :
    bilinearForm u H (v₁ + v₂) = bilinearForm u H v₁ + bilinearForm u H v₂ := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, Matrix.mulVec_add, dotProduct_add]

private theorem bilinearForm_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (t : ℝ) (u : m → ℝ) (H : Matrix m n ℝ) (v : n → ℝ) :
    bilinearForm (t • u) H v = t * bilinearForm u H v := by
  rw [bilinearForm_def, bilinearForm_def, smul_dotProduct, smul_eq_mul]

private theorem bilinearForm_add_left {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℝ) (H : Matrix m n ℝ) (v : n → ℝ) :
    bilinearForm (u₁ + u₂) H v = bilinearForm u₁ H v + bilinearForm u₂ H v := by
  rw [bilinearForm_def, bilinearForm_def, bilinearForm_def, add_dotProduct]

/-! ### 1. Transmit Beamforming Subproblem (Section IV.A, Eq. (40)) -/

section SharedTypes

variable {K N M : Type*} {S : K → Type*} [Fintype N] [DecidableEq N] [Fintype M]

/-- Worst-case robust CIR margin
$\tilde{\bm{\theta}}^T \mathbf{D}_{k,i} \bar{\mathbf{H}}_k \tilde{\mathbf{x}} -
\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T \mathbf{D}_{k,i}\|_2$
for a single CIR half-space constraint. -/
noncomputable def robustMargin
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : ℝ :=
  bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar_k x_tilde -
    δ_k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki))‖

theorem robustMargin_def
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde =
      bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar_k x_tilde -
        δ_k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki))‖ := by
  rfl

/-- Positive homogeneity of the robust CIR margin in the transmit precoder $\tilde{\mathbf{x}}$. -/
theorem robustMargin_smul_left
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    robustMargin a_ki H_bar_k δ_k (t • x_tilde) θ_tilde =
      t * robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde := by
  rw [robustMargin_def, robustMargin_def, bilinearForm_smul_right, norm_toLp_smul_nonneg ht]
  ring

@[simp, grind =]
theorem robustMargin_zero_left
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    (θ_tilde : N ⊕ N → ℝ) :
    robustMargin a_ki H_bar_k δ_k 0 θ_tilde = 0 := by
  simpa using robustMargin_smul_left a_ki H_bar_k δ_k le_rfl (0 : M ⊕ M → ℝ) θ_tilde

/-- Concavity of the robust CIR margin in the transmit precoder $\tilde{\mathbf{x}}$ when
$\delta_k \ge 0$. -/
theorem concaveOn_robustMargin_left
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) {δ_k : ℝ} (hδ : 0 ≤ δ_k)
    (θ_tilde : N ⊕ N → ℝ) :
    ConcaveOn ℝ Set.univ (fun x_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq _ ↦ ?_⟩
  simp only [robustMargin_def, bilinearForm_add_right, bilinearForm_smul_right, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (norm_toLp_convex_comb_le hp hq x y)
    (mul_nonneg hδ (norm_nonneg (WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki)))))
  linarith

/-- Concavity of the robust CIR margin in the phase-shift vector $\tilde{\bm{\theta}}$ when
$\delta_k \ge 0$. -/
theorem concaveOn_robustMargin_right
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) {δ_k : ℝ} (hδ : 0 ≤ δ_k)
    (x_tilde : M ⊕ M → ℝ) :
    ConcaveOn ℝ Set.univ (fun θ_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ p q hp hq _ ↦ ?_⟩
  simp only [robustMargin_def, norm_vecMul_cirMat]
  simp only [Matrix.add_vecMul, Matrix.smul_vecMul, bilinearForm_add_left,
    bilinearForm_smul_left, smul_eq_mul]
  have hcoeff : 0 ≤ δ_k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 a_ki‖ := by positivity
  have hmul := mul_le_mul_of_nonneg_left (norm_toLp_convex_comb_le hp hq θ₁ θ₂) hcoeff
  linarith

private theorem continuous_robustMargin_left
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    (θ_tilde : N ⊕ N → ℝ) :
    Continuous (fun x_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) := by
  have h : (fun x_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) =
      fun x_tilde ↦ bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar_k x_tilde -
        δ_k * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde (cirMat a_ki))‖ :=
    funext (fun x_tilde ↦ robustMargin_def a_ki H_bar_k δ_k x_tilde θ_tilde)
  rw [h]
  exact (continuous_bilinearForm_right _ _).sub
    ((continuous_const.mul continuous_norm_toLp).mul continuous_const)

private theorem continuous_robustMargin_right
    (a_ki : Unit ⊕ Unit → ℝ) (H_bar_k : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ_k : ℝ)
    (x_tilde : M ⊕ M → ℝ) :
    Continuous (fun θ_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) := by
  have h : (fun θ_tilde ↦ robustMargin a_ki H_bar_k δ_k x_tilde θ_tilde) =
      fun θ_tilde ↦ bilinearForm (Matrix.vecMul θ_tilde (cirMat a_ki)) H_bar_k x_tilde -
        δ_k * ‖WithLp.toLp 2 x_tilde‖ * (‖WithLp.toLp 2 a_ki‖ * ‖WithLp.toLp 2 θ_tilde‖) :=
    funext (fun θ_tilde ↦ by rw [robustMargin_def, norm_vecMul_cirMat])
  rw [h]
  exact ((continuous_bilinearForm_left H_bar_k x_tilde).comp
    (continuous_vecMul_left (cirMat a_ki))).sub
    (continuous_const.mul (continuous_const.mul continuous_norm_toLp))

/-- Feasible set $\tilde{\mathcal{X}}(\tilde{\bm{\theta}})$ of the transmit beamforming SOCP
subproblem for a fixed IRS phase-shift vector $\tilde{\bm{\theta}}$. -/
def txSubproblemFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ) : Set (M ⊕ M → ℝ) :=
  {x_tilde | ∀ (k : K) (i : S k),
    ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde}

theorem txSubproblemFeasibleSet_def
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    txSubproblemFeasibleSet a H_bar δ ξ θ_tilde =
      {x_tilde | ∀ (k : K) (i : S k),
        ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde} := by
  rfl

@[simp, grind =]
theorem mem_txSubproblemFeasibleSet_iff
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ) (x_tilde : M ⊕ M → ℝ) :
    x_tilde ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde ↔
      ∀ (k : K) (i : S k), ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde := by
  rfl

/-- Convexity of the transmit beamforming SOCP feasible set when $\delta_k \ge 0$ for all $k$. -/
theorem convex_txSubproblemFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    Convex ℝ (txSubproblemFeasibleSet a H_bar δ ξ θ_tilde) := by
  intro x hx y hy p q hp hq hpq
  rw [mem_txSubproblemFeasibleSet_iff] at hx hy ⊢
  intro k i
  have hconc := (concaveOn_robustMargin_left (a k i) (H_bar k) (hδ k) θ_tilde).2
    (Set.mem_univ x) (Set.mem_univ y) hp hq hpq
  simp only [smul_eq_mul] at hconc
  have hlin : p * ξ k i + q * ξ k i = ξ k i := by rw [← add_mul, hpq, one_mul]
  linarith [mul_le_mul_of_nonneg_left (hx k i) hp, mul_le_mul_of_nonneg_left (hy k i) hq]

/-- Closedness of the transmit beamforming SOCP feasible set. -/
theorem isClosed_txSubproblemFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsClosed (txSubproblemFeasibleSet a H_bar δ ξ θ_tilde) := by
  have heq : txSubproblemFeasibleSet a H_bar δ ξ θ_tilde =
      ⋂ (k : K) (i : S k),
        {x_tilde | ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde} := by
    ext x_tilde; simp [mem_txSubproblemFeasibleSet_iff]
  rw [heq]
  exact isClosed_iInter (fun k ↦ isClosed_iInter (fun i ↦
    isClosed_le continuous_const (continuous_robustMargin_left (a k i) (H_bar k) (δ k) θ_tilde)))

/-- Existence of a minimum-norm transmit beamformer whenever the transmit SOCP subproblem is
feasible. -/
theorem exists_min_txSubproblem
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hne : (txSubproblemFeasibleSet a H_bar δ ξ θ_tilde).Nonempty) :
    ∃ x_star ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde,
      ∀ x ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde,
        ‖WithLp.toLp 2 x_star‖ ≤ ‖WithLp.toLp 2 x‖ := by
  rcases hne with ⟨x₀, hx₀⟩
  let R : ℝ := ‖WithLp.toLp 2 x₀‖
  let Kset : Set (M ⊕ M → ℝ) :=
    txSubproblemFeasibleSet a H_bar δ ξ θ_tilde ∩ {x | ‖WithLp.toLp 2 x‖ ≤ R}
  have hK_closed : IsClosed Kset :=
    (isClosed_txSubproblemFeasibleSet a H_bar δ ξ θ_tilde).inter
      (isClosed_le continuous_norm_toLp continuous_const)
  have hK_sub : Kset ⊆ Set.pi Set.univ (fun _ : M ⊕ M ↦ Set.Icc (-R) R) := fun x hx j _ ↦
    abs_le.mp ((abs_apply_le_norm_toLp x j).trans hx.2)
  have hK_compact : IsCompact Kset :=
    (isCompact_univ_pi (fun _ : M ⊕ M ↦ isCompact_Icc)).of_isClosed_subset hK_closed hK_sub
  have hK_ne : Kset.Nonempty := ⟨x₀, hx₀, show ‖WithLp.toLp 2 x₀‖ ≤ R from le_rfl⟩
  obtain ⟨x_star, hx_star_mem, hx_star_min⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_norm_toLp.continuousOn
  refine ⟨x_star, hx_star_mem.1, fun x hx ↦ ?_⟩
  by_cases hle : ‖WithLp.toLp 2 x‖ ≤ R
  · exact hx_star_min ⟨hx, hle⟩
  · push Not at hle; exact hx_star_mem.2.trans hle.le

/-- Boundary tightness of the optimal transmit beamformer: at any nonzero optimal solution
$\tilde{\mathbf{x}}^\star$, at least one robust CIR constraint holds with equality. -/
theorem exists_tight_constraint_of_optimal_ne_zero [Finite K] [∀ k, Finite (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ)
    {x_star : M ⊕ M → ℝ}
    (hmem : x_star ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde)
    (hmin : ∀ x ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde,
      ‖WithLp.toLp 2 x_star‖ ≤ ‖WithLp.toLp 2 x‖)
    (hne : x_star ≠ 0) :
    ∃ (k : K) (i : S k), robustMargin (a k i) (H_bar k) (δ k) x_star θ_tilde = ξ k i := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : ∀ k, Fintype (S k) := fun k ↦ Fintype.ofFinite (S k)
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ (k : K) (i : S k),
      ξ k i < robustMargin (a k i) (H_bar k) (δ k) x_star θ_tilde := fun k i ↦
    lt_of_le_of_ne ((mem_txSubproblemFeasibleSet_iff ..).mp hmem k i) (Ne.symm (hnone k i))
  let ratio : (Σ k : K, S k) → ℝ := fun p ↦
    if 0 < robustMargin (a p.1 p.2) (H_bar p.1) (δ p.1) x_star θ_tilde then
      ξ p.1 p.2 / robustMargin (a p.1 p.2) (H_bar p.1) (δ p.1) x_star θ_tilde
    else 0
  let Rset : Finset ℝ := insert 0 (Finset.univ.image ratio)
  set r : ℝ := Rset.max' (Finset.insert_nonempty _ _)
  have hr_nonneg : 0 ≤ r := Finset.le_max' Rset 0 (Finset.mem_insert_self 0 _)
  have hr_lt_one : r < 1 := by
    refine (Finset.max'_lt_iff Rset (Finset.insert_nonempty _ _)).mpr ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨p, -, rfl⟩
      dsimp only [ratio]
      split_ifs with hm
      · exact (div_lt_one hm).mpr (hstrict p.1 p.2)
      · exact zero_lt_one
  set t : ℝ := (r + 1) / 2 with ht
  have ht_nonneg : 0 ≤ t := by linarith
  have ht_lt_one : t < 1 := by linarith
  have hr_le_t : r ≤ t := by linarith
  have hscale_mem : t • x_star ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde := by
    rw [mem_txSubproblemFeasibleSet_iff]
    intro k i
    rw [robustMargin_smul_left _ _ _ ht_nonneg]
    by_cases hm : 0 < robustMargin (a k i) (H_bar k) (δ k) x_star θ_tilde
    · have hmem_ratio :
          ξ k i / robustMargin (a k i) (H_bar k) (δ k) x_star θ_tilde ∈ Rset :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨k, i⟩, Finset.mem_univ _, by simp [ratio, hm]⟩)
      exact (div_le_iff₀ hm).mp ((Finset.le_max' Rset _ hmem_ratio).trans hr_le_t)
    · push Not at hm
      exact (hstrict k i).le.trans (by nlinarith)
  have hopt := hmin (t • x_star) hscale_mem
  rw [norm_toLp_smul_nonneg ht_nonneg] at hopt
  have hpos : 0 < ‖WithLp.toLp 2 x_star‖ := norm_toLp_pos_of_ne_zero hne
  nlinarith

/-- Boundary tightness corollary: whenever at least one threshold satisfies $\xi_{k,i} > 0$, any
optimal transmit beamformer is nonzero and therefore attains equality on some CIR constraint. -/
theorem exists_tight_constraint_of_optimal [Finite K] [∀ k, Finite (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (θ_tilde : N ⊕ N → ℝ)
    {x_star : M ⊕ M → ℝ}
    (hmem : x_star ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde)
    (hmin : ∀ x ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde,
      ‖WithLp.toLp 2 x_star‖ ≤ ‖WithLp.toLp 2 x‖)
    (hξ : ∃ (k : K) (i : S k), 0 < ξ k i) :
    ∃ (k : K) (i : S k), robustMargin (a k i) (H_bar k) (δ k) x_star θ_tilde = ξ k i := by
  have hne : x_star ≠ 0 := by
    rintro rfl
    rcases hξ with ⟨k, i, hpos⟩
    have hle := (mem_txSubproblemFeasibleSet_iff ..).mp hmem k i
    rw [robustMargin_zero_left] at hle; linarith
  exact exists_tight_constraint_of_optimal_ne_zero a H_bar δ ξ θ_tilde hmem hmin hne

/-! ### 2. Phase Shift Subproblem, Relaxation & Penalization (Section IV.A, Eqs. (41)–(45)) -/

/-- Exact unit-modulus feasible set of the IRS phase-shift feasibility subproblem for a fixed
transmit beamformer $\tilde{\mathbf{x}}$. -/
def phaseSubproblemFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) : Set (N ⊕ N → ℝ) :=
  {θ_tilde | (∀ (k : K) (i : S k),
      ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
    (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)}

theorem phaseSubproblemFeasibleSet_def
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) :
    phaseSubproblemFeasibleSet a H_bar δ ξ x_tilde =
      {θ_tilde | (∀ (k : K) (i : S k),
          ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
        (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1)} := by
  rfl

@[simp, grind =]
theorem mem_phaseSubproblemFeasibleSet_iff
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    θ_tilde ∈ phaseSubproblemFeasibleSet a H_bar δ ξ x_tilde ↔
      (∀ (k : K) (i : S k),
          ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
        (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) := by
  rfl

/-- Sum-of-margins phase shift objective
$f(\tilde{\bm{\theta}}) \triangleq \sum_{k} \sum_{i}
\bigl(\tilde{\bm{\theta}}^T \mathbf{D}_{k,i} \bar{\mathbf{H}}_k \tilde{\mathbf{x}} -
\delta_k \|\tilde{\mathbf{x}}\|_2 \|\tilde{\bm{\theta}}^T \mathbf{D}_{k,i}\|_2\bigr)$. -/
noncomputable def phaseMarginObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : ℝ :=
  ∑ k : K, ∑ i : S k, robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde

theorem phaseMarginObj_def [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    phaseMarginObj a H_bar δ x_tilde θ_tilde =
      ∑ k : K, ∑ i : S k, robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde := by
  rfl

/-- Concavity of the sum-of-margins objective $f(\tilde{\bm{\theta}})$ on $\mathbb{R}^{2N}$ when
$\delta_k \ge 0$ for all $k$. -/
theorem concaveOn_phaseMarginObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (x_tilde : M ⊕ M → ℝ) :
    ConcaveOn ℝ Set.univ (phaseMarginObj a H_bar δ x_tilde) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ p q hp hq hpq ↦ ?_⟩
  simp only [phaseMarginObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ ↦ Finset.sum_le_sum (fun i _ ↦ ?_))
  simpa only [smul_eq_mul] using
    (concaveOn_robustMargin_right (a k i) (H_bar k) (hδ k) x_tilde).2
      (Set.mem_univ θ₁) (Set.mem_univ θ₂) hp hq hpq

private theorem continuous_phaseMarginObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) :
    Continuous (phaseMarginObj a H_bar δ x_tilde) := by
  have h : phaseMarginObj a H_bar δ x_tilde =
      fun θ_tilde ↦ ∑ k : K, ∑ i : S k,
        robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde :=
    funext (phaseMarginObj_def a H_bar δ x_tilde)
  rw [h]
  exact continuous_finset_sum' _ (fun k _ ↦
    continuous_finset_sum' _ (fun i _ ↦
      continuous_robustMargin_right (a k i) (H_bar k) (δ k) x_tilde))

/-- Relaxed constant-envelope constraint $\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2^2 \le 1$ for
every reflecting element $n \in N$. -/
def IsRelaxedEnvelope (θ_tilde : N ⊕ N → ℝ) : Prop :=
  ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 ≤ 1

theorem isRelaxedEnvelope_def (θ_tilde : N ⊕ N → ℝ) :
    IsRelaxedEnvelope θ_tilde ↔
      ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 ≤ 1 := by
  rfl

/-- Constant-envelope penalty function
$g(\tilde{\bm{\theta}}) \triangleq \sum_n (\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2^2 - 1)$. -/
noncomputable def envelopePenalty (θ_tilde : N ⊕ N → ℝ) : ℝ :=
  ∑ n : N, (‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 - 1)

theorem envelopePenalty_def (θ_tilde : N ⊕ N → ℝ) :
    envelopePenalty θ_tilde =
      ∑ n : N, (‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 - 1) := by
  rfl

/-- Closed-form identity $g(\tilde{\bm{\theta}}) = \|\tilde{\bm{\theta}}\|_2^2 - |N|$. -/
theorem envelopePenalty_eq (θ_tilde : N ⊕ N → ℝ) :
    envelopePenalty θ_tilde = ‖WithLp.toLp 2 θ_tilde‖ ^ 2 - Fintype.card N := by
  rw [envelopePenalty_def, Finset.sum_sub_distrib, norm_toLp_sq_eq_sum]
  simp only [norm_sq_modulusSelector_mulVec, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- On the relaxed envelope set, the penalty $g(\tilde{\bm{\theta}})$ is nonpositive. -/
theorem envelopePenalty_le_zero_of_isRelaxedEnvelope {θ_tilde : N ⊕ N → ℝ}
    (h : IsRelaxedEnvelope θ_tilde) :
    envelopePenalty θ_tilde ≤ 0 :=
  Finset.sum_nonpos (fun n _ ↦ sub_nonpos.mpr (h n))

/-- Under the relaxed envelope constraint, $g(\tilde{\bm{\theta}}) = 0$ if and only if every IRS
element has unit modulus. -/
theorem envelopePenalty_eq_zero_iff_unitModulus {θ_tilde : N ⊕ N → ℝ}
    (h : IsRelaxedEnvelope θ_tilde) :
    envelopePenalty θ_tilde = 0 ↔
      ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1 := by
  have hsum :
      ∑ n : N, (1 - ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2) =
        -envelopePenalty θ_tilde := by
    rw [envelopePenalty_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ ↦ by ring)
  rw [← neg_eq_zero, ← hsum, Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sub_nonneg.mpr (h n))]
  refine forall_congr' (fun n ↦ ⟨fun hn ↦ ?_, fun hn _ ↦ by rw [hn]; norm_num⟩)
  have hsq : ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 = 1 := by
    linarith [hn (Finset.mem_univ n)]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsqrt

private theorem continuous_envelopePenalty : Continuous (envelopePenalty (N := N)) := by
  have h : (envelopePenalty (N := N)) = fun θ ↦ ‖WithLp.toLp 2 θ‖ ^ 2 - Fintype.card N :=
    funext envelopePenalty_eq
  rw [h]
  exact (continuous_norm_toLp.pow 2).sub continuous_const

/-- Penalized phase-shift objective $f(\tilde{\bm{\theta}}) + \lambda g(\tilde{\bm{\theta}})$. -/
noncomputable def penalizedPhaseObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (lam : ℝ) (θ_tilde : N ⊕ N → ℝ) : ℝ :=
  phaseMarginObj a H_bar δ x_tilde θ_tilde + lam * envelopePenalty θ_tilde

theorem penalizedPhaseObj_def [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (lam : ℝ) (θ_tilde : N ⊕ N → ℝ) :
    penalizedPhaseObj a H_bar δ x_tilde lam θ_tilde =
      phaseMarginObj a H_bar δ x_tilde θ_tilde + lam * envelopePenalty θ_tilde := by
  rfl

private theorem continuous_penalizedPhaseObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (lam : ℝ) :
    Continuous (penalizedPhaseObj a H_bar δ x_tilde lam) := by
  have h : penalizedPhaseObj a H_bar δ x_tilde lam =
      fun θ ↦ phaseMarginObj a H_bar δ x_tilde θ + lam * envelopePenalty θ :=
    funext (penalizedPhaseObj_def a H_bar δ x_tilde lam)
  rw [h]
  exact (continuous_phaseMarginObj a H_bar δ x_tilde).add
    (continuous_const.mul continuous_envelopePenalty)

/-- Relaxed feasible set $\tilde{\mathcal{V}}$ for the penalized PGD phase-shift subproblem. -/
def pgdFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) : Set (N ⊕ N → ℝ) :=
  {θ_tilde | (∀ (k : K) (i : S k),
      ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
    IsRelaxedEnvelope θ_tilde}

theorem pgdFeasibleSet_def
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) :
    pgdFeasibleSet a H_bar δ ξ x_tilde =
      {θ_tilde | (∀ (k : K) (i : S k),
          ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
        IsRelaxedEnvelope θ_tilde} := by
  rfl

@[simp, grind =]
theorem mem_pgdFeasibleSet_iff
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    θ_tilde ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ↔
      (∀ (k : K) (i : S k),
          ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
        IsRelaxedEnvelope θ_tilde := by
  rfl

/-- Convexity of the relaxed PGD feasible set $\tilde{\mathcal{V}}$ when $\delta_k \ge 0$ for all
$k$. -/
theorem convex_pgdFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) :
    Convex ℝ (pgdFeasibleSet a H_bar δ ξ x_tilde) := by
  intro θ₁ hθ₁ θ₂ hθ₂ p q hp hq hpq
  rw [mem_pgdFeasibleSet_iff] at hθ₁ hθ₂ ⊢
  refine ⟨fun k i ↦ ?_, fun n ↦ ?_⟩
  · have hconc := (concaveOn_robustMargin_right (a k i) (H_bar k) (hδ k) x_tilde).2
      (Set.mem_univ θ₁) (Set.mem_univ θ₂) hp hq hpq
    simp only [smul_eq_mul] at hconc
    have hlin : p * ξ k i + q * ξ k i = ξ k i := by rw [← add_mul, hpq, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hθ₁.1 k i) hp, mul_le_mul_of_nonneg_left (hθ₂.1 k i) hq]
  · have h1 : ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₁)‖ ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt (hθ₁.2 n)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq
    have h2 : ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ₂)‖ ≤ 1 := by
      have hsq := Real.sqrt_le_sqrt (hθ₂.2 n)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq
    have hlin : (modulusSelector n).mulVec (p • θ₁ + q • θ₂) =
        p • (modulusSelector n).mulVec θ₁ + q • (modulusSelector n).mulVec θ₂ := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hle : ‖WithLp.toLp 2 ((modulusSelector n).mulVec (p • θ₁ + q • θ₂))‖ ≤ 1 := by
      rw [hlin]
      have hcomb := norm_toLp_convex_comb_le hp hq
        ((modulusSelector n).mulVec θ₁) ((modulusSelector n).mulVec θ₂)
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ((modulusSelector n).mulVec (p • θ₁ + q • θ₂)))]

private theorem isClosed_pgdFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) :
    IsClosed (pgdFeasibleSet a H_bar δ ξ x_tilde) := by
  have heq : pgdFeasibleSet a H_bar δ ξ x_tilde =
      (⋂ (k : K) (i : S k),
        {θ_tilde | ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde}) ∩
      (⋂ (n : N),
        {θ_tilde | θ_tilde (Sum.inl n) ^ 2 + θ_tilde (Sum.inr n) ^ 2 ≤ 1}) := by
    ext θ_tilde
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_pgdFeasibleSet_iff, isRelaxedEnvelope_def, norm_sq_modulusSelector_mulVec]
  rw [heq]
  exact (isClosed_iInter (fun k ↦ isClosed_iInter (fun i ↦
    isClosed_le continuous_const
      (continuous_robustMargin_right (a k i) (H_bar k) (δ k) x_tilde)))).inter
    (isClosed_iInter (fun n ↦ isClosed_le
      (((continuous_apply (Sum.inl n)).pow 2).add ((continuous_apply (Sum.inr n)).pow 2))
      continuous_const))

/-- Compactness of the relaxed PGD feasible set $\tilde{\mathcal{V}}$. -/
theorem isCompact_pgdFeasibleSet
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) :
    IsCompact (pgdFeasibleSet a H_bar δ ξ x_tilde) := by
  have hsub : pgdFeasibleSet a H_bar δ ξ x_tilde ⊆
      Set.pi Set.univ (fun _ : N ⊕ N ↦ Set.Icc (-1 : ℝ) 1) := by
    intro θ hθ j _
    have henv := ((mem_pgdFeasibleSet_iff ..).mp hθ).2
    cases j with
    | inl n =>
      have hsq : θ (Sum.inl n) ^ 2 + θ (Sum.inr n) ^ 2 ≤ 1 := by
        rw [← norm_sq_modulusSelector_mulVec]; exact henv n
      exact ⟨by nlinarith [sq_nonneg (θ (Sum.inr n))], by nlinarith [sq_nonneg (θ (Sum.inr n))]⟩
    | inr n =>
      have hsq : θ (Sum.inl n) ^ 2 + θ (Sum.inr n) ^ 2 ≤ 1 := by
        rw [← norm_sq_modulusSelector_mulVec]; exact henv n
      exact ⟨by nlinarith [sq_nonneg (θ (Sum.inl n))], by nlinarith [sq_nonneg (θ (Sum.inl n))]⟩
  exact (isCompact_univ_pi (fun _ : N ⊕ N ↦ isCompact_Icc)).of_isClosed_subset
    (isClosed_pgdFeasibleSet a H_bar δ ξ x_tilde) hsub

/-! ### 3. PGD Updates, Strict Concavity, Convergence & Stationarity (Eqs. (46)–(49)) -/

/-- Gradient of the constant-envelope penalty: $\nabla g(\bm{\vartheta}) = 2\bm{\vartheta}$. -/
def envelopePenaltyGrad (θ_tilde : N ⊕ N → ℝ) : N ⊕ N → ℝ :=
  (2 : ℝ) • θ_tilde

omit [Fintype N] [DecidableEq N] in
theorem envelopePenaltyGrad_def (θ_tilde : N ⊕ N → ℝ) :
    envelopePenaltyGrad θ_tilde = (2 : ℝ) • θ_tilde := by
  rfl

/-- Exact second-order Taylor expansion of $g$:
$g(\bm{\vartheta}') - g(\bm{\vartheta}) =
\langle \nabla g(\bm{\vartheta}), \bm{\vartheta}' - \bm{\vartheta} \rangle +
\|\bm{\vartheta}' - \bm{\vartheta}\|_2^2$. -/
theorem envelopePenalty_sub_eq (ϑ ϑ' : N ⊕ N → ℝ) :
    envelopePenalty ϑ' - envelopePenalty ϑ =
      dotProduct (envelopePenaltyGrad ϑ) (ϑ' - ϑ) + ‖WithLp.toLp 2 (ϑ' - ϑ)‖ ^ 2 := by
  rw [envelopePenalty_eq, envelopePenalty_eq, norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum,
    norm_toLp_sq_eq_sum, dotProduct, envelopePenaltyGrad_def]
  have hsub : (∑ i : N ⊕ N, ϑ' i ^ 2) - (Fintype.card N : ℝ) -
      ((∑ i : N ⊕ N, ϑ i ^ 2) - (Fintype.card N : ℝ)) =
      ∑ i : N ⊕ N, (ϑ' i ^ 2 - ϑ i ^ 2) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring)

/-- Fréchet differentiability of $g(\bm{\vartheta})$ with derivative
$\mathbf{d} \mapsto \langle \nabla g(\bm{\vartheta}), \mathbf{d} \rangle$. -/
theorem hasFDerivAt_envelopePenalty (ϑ : N ⊕ N → ℝ) :
    HasFDerivAt (envelopePenalty (N := N))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun d : N ⊕ N → ℝ ↦ dotProduct (envelopePenaltyGrad ϑ) d
           map_add' := fun d₁ d₂ ↦ dotProduct_add (envelopePenaltyGrad ϑ) d₁ d₂
           map_smul' := fun c d ↦ by
             simp only [dotProduct_smul, RingHom.id_apply] } : (N ⊕ N → ℝ) →ₗ[ℝ] ℝ)) ϑ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := (Fintype.card (N ⊕ N) : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : N ⊕ N → ℝ) (div_pos hc hC_pos)] with d hd
  have hd_lt : ‖d‖ < c / C := by simpa [Metric.mem_ball, dist_zero_right] using hd
  have hdiff : envelopePenalty (ϑ + d) - envelopePenalty ϑ -
      dotProduct (envelopePenaltyGrad ϑ) d = ‖WithLp.toLp 2 d‖ ^ 2 := by
    have h := envelopePenalty_sub_eq ϑ (ϑ + d)
    simp only [add_sub_cancel_left] at h; linarith
  have hle_sum : ‖WithLp.toLp 2 d‖ ^ 2 ≤ (Fintype.card (N ⊕ N) : ℝ) * ‖d‖ ^ 2 := by
    rw [norm_toLp_sq_eq_sum]
    calc
      ∑ j : N ⊕ N, (d j) ^ 2 ≤ ∑ _j : N ⊕ N, ‖d‖ ^ 2 :=
        Finset.sum_le_sum (fun j _ ↦ by
          have hj : |d j| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d j
          nlinarith [abs_nonneg (d j), sq_abs (d j)])
      _ = (Fintype.card (N ⊕ N) : ℝ) * ‖d‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  change ‖envelopePenalty (ϑ + d) - envelopePenalty ϑ -
      dotProduct (envelopePenaltyGrad ϑ) d‖ ≤ c * ‖d‖
  rw [hdiff, Real.norm_of_nonneg (sq_nonneg _)]
  have hC_mul : C * ‖d‖ ≤ c := le_of_lt ((lt_div_iff₀' hC_pos).mp hd_lt)
  calc
    ‖WithLp.toLp 2 d‖ ^ 2 ≤ (Fintype.card (N ⊕ N) : ℝ) * ‖d‖ ^ 2 := hle_sum
    _ ≤ C * ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
    _ = (C * ‖d‖) * ‖d‖ := by ring
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hC_mul (norm_nonneg d)

/-- Extrapolated PGD base point
$\mathbf{y}_{\ell+1} = \bm{\vartheta}_\ell + \frac{\lambda}{\beta}\nabla g(\bm{\vartheta}_\ell)$.
-/
noncomputable def pgdExtrapolatedPoint (β lam : ℝ) (ϑ : N ⊕ N → ℝ) : N ⊕ N → ℝ :=
  ϑ + (lam / β) • envelopePenaltyGrad ϑ

omit [Fintype N] [DecidableEq N] in
theorem pgdExtrapolatedPoint_def (β lam : ℝ) (ϑ : N ⊕ N → ℝ) :
    pgdExtrapolatedPoint β lam ϑ = ϑ + (lam / β) • envelopePenaltyGrad ϑ := by
  rfl

/-- Proximal subproblem objective
$\frac{1}{\beta} f(\bm{\vartheta}) - \frac{1}{2} \|\bm{\vartheta} - \mathbf{y}\|_2^2$. -/
noncomputable def pgdProximalObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (β : ℝ) (y ϑ : N ⊕ N → ℝ) : ℝ :=
  (1 / β) * phaseMarginObj a H_bar δ x_tilde ϑ - (1 / 2) * ‖WithLp.toLp 2 (ϑ - y)‖ ^ 2

theorem pgdProximalObj_def [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (β : ℝ) (y ϑ : N ⊕ N → ℝ) :
    pgdProximalObj a H_bar δ x_tilde β y ϑ =
      (1 / β) * phaseMarginObj a H_bar δ x_tilde ϑ - (1 / 2) * ‖WithLp.toLp 2 (ϑ - y)‖ ^ 2 := by
  rfl

/-- Strict concavity of the PGD proximal subproblem objective whenever $\beta > 0$ and
$\delta_k \ge 0$ for all $k$. -/
theorem strictConcaveOn_pgdProximalObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (x_tilde : M ⊕ M → ℝ)
    {β : ℝ} (hβ : 0 < β) (y : N ⊕ N → ℝ) :
    StrictConcaveOn ℝ Set.univ (pgdProximalObj a H_bar δ x_tilde β y) := by
  refine ⟨convex_univ, fun ϑ₁ _ ϑ₂ _ hne p q hp hq hpq ↦ ?_⟩
  simp only [pgdProximalObj_def, smul_eq_mul]
  have hf := (concaveOn_phaseMarginObj a H_bar hδ x_tilde).2
    (Set.mem_univ ϑ₁) (Set.mem_univ ϑ₂) hp.le hq.le hpq
  simp only [smul_eq_mul] at hf
  have hf_scaled := mul_le_mul_of_nonneg_left hf (one_div_pos.mpr hβ).le
  have hquad := norm_toLp_sq_convex_comb hpq ϑ₁ ϑ₂ y
  have hdiff_pos : 0 < ‖WithLp.toLp 2 (ϑ₁ - ϑ₂)‖ ^ 2 :=
    pow_pos (norm_toLp_pos_of_ne_zero (sub_ne_zero.mpr hne)) 2
  have hpq_pos : 0 < p * q * ‖WithLp.toLp 2 (ϑ₁ - ϑ₂)‖ ^ 2 := by positivity
  linarith

private theorem continuous_pgdProximalObj [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (x_tilde : M ⊕ M → ℝ) (β : ℝ) (y : N ⊕ N → ℝ) :
    Continuous (pgdProximalObj a H_bar δ x_tilde β y) := by
  have h : pgdProximalObj a H_bar δ x_tilde β y =
      fun ϑ ↦ (1 / β) * phaseMarginObj a H_bar δ x_tilde ϑ -
        (1 / 2) * ‖WithLp.toLp 2 (ϑ - y)‖ ^ 2 :=
    funext (pgdProximalObj_def a H_bar δ x_tilde β y)
  rw [h]
  exact (continuous_const.mul (continuous_phaseMarginObj a H_bar δ x_tilde)).sub
    (continuous_const.mul ((continuous_norm_toLp.comp (continuous_id.sub continuous_const)).pow 2))

/-- Existence and uniqueness of the PGD proximal subproblem maximizer over the nonempty compact
convex set $\tilde{\mathcal{V}}$. -/
theorem existsUnique_pgdProximal_maximizer [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) {β : ℝ} (hβ : 0 < β) (y : N ⊕ N → ℝ)
    (hne : (pgdFeasibleSet a H_bar δ ξ x_tilde).Nonempty) :
    ∃! ϑ_star : N ⊕ N → ℝ,
      ϑ_star ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
      ∀ ϑ ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
        pgdProximalObj a H_bar δ x_tilde β y ϑ ≤
          pgdProximalObj a H_bar δ x_tilde β y ϑ_star := by
  obtain ⟨ϑ_star, hmem, hmax⟩ := (isCompact_pgdFeasibleSet a H_bar δ ξ x_tilde).exists_isMaxOn hne
    (continuous_pgdProximalObj a H_bar δ x_tilde β y).continuousOn
  refine ⟨ϑ_star, ⟨hmem, fun ϑ hϑ ↦ hmax hϑ⟩, ?_⟩
  rintro ϑ' ⟨hmem', hmax'⟩
  by_contra hne'
  have hmid_mem : (1 / 2 : ℝ) • ϑ' + (1 / 2 : ℝ) • ϑ_star ∈
      pgdFeasibleSet a H_bar δ ξ x_tilde :=
    convex_pgdFeasibleSet a H_bar hδ ξ x_tilde hmem' hmem (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConcaveOn_pgdProximalObj a H_bar hδ x_tilde hβ y).2
    (Set.mem_univ ϑ') (Set.mem_univ ϑ_star) hne'
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have heq_val : pgdProximalObj a H_bar δ x_tilde β y ϑ' =
      pgdProximalObj a H_bar δ x_tilde β y ϑ_star :=
    le_antisymm (hmax hmem') (hmax' ϑ_star hmem)
  have hmid_le : pgdProximalObj a H_bar δ x_tilde β y ((1 / 2 : ℝ) • ϑ' + (1 / 2 : ℝ) • ϑ_star) ≤
      pgdProximalObj a H_bar δ x_tilde β y ϑ_star := hmax hmid_mem
  linarith

/-- Valid PGD iterate sequence $\{\bm{\vartheta}_\ell\}$ for solving the penalized phase-shift
problem over $\tilde{\mathcal{V}}$. -/
def IsPGDTrace [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (β lam : ℝ)
    (ϑ : ℕ → N ⊕ N → ℝ) : Prop :=
  ϑ 0 ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
    ∀ l : ℕ, ϑ (l + 1) ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
      ∀ z ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
        pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam (ϑ l)) z ≤
          pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam (ϑ l)) (ϑ (l + 1))

theorem isPGDTrace_def [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (β lam : ℝ)
    (ϑ : ℕ → N ⊕ N → ℝ) :
    IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ ↔
      ϑ 0 ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
      ∀ l : ℕ, ϑ (l + 1) ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
        ∀ z ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
          pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam (ϑ l)) z ≤
            pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam (ϑ l)) (ϑ (l + 1)) := by
  rfl

private theorem isPGDTrace_mem [Fintype K] [∀ k, Fintype (S k)]
    {a : ∀ k : K, S k → Unit ⊕ Unit → ℝ} {H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ}
    {δ : K → ℝ} {ξ : ∀ k : K, S k → ℝ} {x_tilde : M ⊕ M → ℝ} {β lam : ℝ}
    {ϑ : ℕ → N ⊕ N → ℝ} (h : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) (l : ℕ) :
    ϑ l ∈ pgdFeasibleSet a H_bar δ ξ x_tilde := by
  cases l with
  | zero => exact h.1
  | succ k => exact (h.2 k).1

/-- Existence of a PGD iterate trace starting from any feasible initial point
$\bm{\vartheta}_0 \in \tilde{\mathcal{V}}$. -/
theorem exists_isPGDTrace [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) {β : ℝ} (hβ : 0 < β) (lam : ℝ)
    {ϑ₀ : N ⊕ N → ℝ} (hϑ₀ : ϑ₀ ∈ pgdFeasibleSet a H_bar δ ξ x_tilde) :
    ∃ ϑ : ℕ → N ⊕ N → ℝ, ϑ 0 = ϑ₀ ∧ IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ := by
  have hne : (pgdFeasibleSet a H_bar δ ξ x_tilde).Nonempty := ⟨ϑ₀, hϑ₀⟩
  let step : (N ⊕ N → ℝ) → (N ⊕ N → ℝ) := fun v ↦
    Classical.choose (existsUnique_pgdProximal_maximizer a H_bar hδ ξ x_tilde hβ
      (pgdExtrapolatedPoint β lam v) hne).exists
  have hstep : ∀ v, step v ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
      ∀ z ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
        pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam v) z ≤
          pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam v) (step v) :=
    fun v ↦ Classical.choose_spec (existsUnique_pgdProximal_maximizer a H_bar hδ ξ x_tilde hβ
      (pgdExtrapolatedPoint β lam v) hne).exists
  exact ⟨Nat.rec ϑ₀ (fun _ v ↦ step v), rfl, hϑ₀, fun l ↦ hstep _⟩

/-- Sufficient ascent of the penalized objective along every PGD iteration:
$(f + \lambda g)(\bm{\vartheta}_{\ell+1}) - (f + \lambda g)(\bm{\vartheta}_\ell) \ge
\bigl(\frac{\beta}{2} + \lambda\bigr)\|\bm{\vartheta}_{\ell+1} - \bm{\vartheta}_\ell\|_2^2$. -/
theorem pgd_sufficient_ascent [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) (l : ℕ) :
    (β / 2 + lam) * ‖WithLp.toLp 2 (ϑ (l + 1) - ϑ l)‖ ^ 2 ≤
      penalizedPhaseObj a H_bar δ x_tilde lam (ϑ (l + 1)) -
        penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l) := by
  let v := ϑ l
  let w := ϑ (l + 1)
  let y := pgdExtrapolatedPoint β lam v
  have hopt := (htrace.2 l).2 v (isPGDTrace_mem htrace l)
  rw [pgdProximalObj_def, pgdProximalObj_def] at hopt
  have hvy : v - y = -(lam / β) • envelopePenaltyGrad v := by
    ext j; simp [y, pgdExtrapolatedPoint_def]
  have hdot : dotProduct (v - y) (w - v) =
      -(lam / β) * dotProduct (envelopePenaltyGrad v) (w - v) := by
    rw [hvy, smul_dotProduct, smul_eq_mul]
  have h1 : (1 / 2) * (‖WithLp.toLp 2 (w - v)‖ ^ 2 +
      2 * (-(lam / β) * dotProduct (envelopePenaltyGrad v) (w - v))) ≤
      (1 / β) * (phaseMarginObj a H_bar δ x_tilde w - phaseMarginObj a H_bar δ x_tilde v) := by
    have hquad := norm_toLp_sq_sub_expand w v y
    rw [hdot] at hquad; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hβ.le
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hlhs : β * ((1 / 2) * (‖WithLp.toLp 2 (w - v)‖ ^ 2 +
      2 * (-(lam / β) * dotProduct (envelopePenaltyGrad v) (w - v)))) =
      (β / 2) * ‖WithLp.toLp 2 (w - v)‖ ^ 2 -
        lam * dotProduct (envelopePenaltyGrad v) (w - v) := by field_simp [hβ_ne]; ring
  have hrhs : β * ((1 / β) * (phaseMarginObj a H_bar δ x_tilde w -
      phaseMarginObj a H_bar δ x_tilde v)) =
      phaseMarginObj a H_bar δ x_tilde w - phaseMarginObj a H_bar δ x_tilde v := by
    field_simp [hβ_ne]
  have hg_diff := envelopePenalty_sub_eq v w
  have hpen : penalizedPhaseObj a H_bar δ x_tilde lam w -
      penalizedPhaseObj a H_bar δ x_tilde lam v =
      (phaseMarginObj a H_bar δ x_tilde w - phaseMarginObj a H_bar δ x_tilde v) +
        lam * (envelopePenalty w - envelopePenalty v) := by
    rw [penalizedPhaseObj_def, penalizedPhaseObj_def]; ring
  rw [hpen, hg_diff]; linarith

/-- Monotonicity of the penalized objective along a PGD trace. -/
theorem pgd_obj_monotone [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) :
    Monotone (fun l ↦ penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l)) := by
  refine monotone_nat_of_le_succ (fun l ↦ ?_)
  have hasc := pgd_sufficient_ascent a H_bar δ ξ x_tilde hβ htrace l
  have hnn : 0 ≤ (β / 2 + lam) * ‖WithLp.toLp 2 (ϑ (l + 1) - ϑ l)‖ ^ 2 := by positivity
  linarith

/-- Convergence of the penalized objective values along a PGD trace. -/
theorem pgd_obj_tendsto [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) :
    ∃ L : ℝ, Filter.Tendsto
      (fun l ↦ penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l)) Filter.atTop (nhds L) := by
  have hcomp : IsCompact ((penalizedPhaseObj a H_bar δ x_tilde lam) ''
      pgdFeasibleSet a H_bar δ ξ x_tilde) :=
    (isCompact_pgdFeasibleSet a H_bar δ ξ x_tilde).image
      (continuous_penalizedPhaseObj a H_bar δ x_tilde lam)
  obtain ⟨M_ub, hM_ub⟩ := hcomp.bddAbove
  have hbdd : BddAbove (Set.range (fun l ↦ penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l))) :=
    ⟨M_ub, by rintro _ ⟨l, rfl⟩; exact hM_ub ⟨ϑ l, isPGDTrace_mem htrace l, rfl⟩⟩
  exact ⟨⨆ l, penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l),
    tendsto_atTop_ciSup (pgd_obj_monotone a H_bar δ ξ x_tilde hβ hlam htrace) hbdd⟩

/-- Vanishing step length along a PGD trace:
$\|\bm{\vartheta}_{\ell+1} - \bm{\vartheta}_\ell\|_2 \to 0$. -/
theorem pgd_step_tendsto_zero [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) :
    Filter.Tendsto (fun l ↦ ‖WithLp.toLp 2 (ϑ (l + 1) - ϑ l)‖) Filter.atTop (nhds 0) := by
  obtain ⟨L, hL⟩ := pgd_obj_tendsto a H_bar δ ξ x_tilde hβ hlam htrace
  let F : ℕ → ℝ := fun l ↦ penalizedPhaseObj a H_bar δ x_tilde lam (ϑ l)
  have hdiff : Filter.Tendsto (fun l ↦ F (l + 1) - F l) Filter.atTop (nhds 0) := by
    simpa [sub_self] using (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
  have hc_pos : 0 < β / 2 + lam := by linarith
  have hupper : Filter.Tendsto (fun l ↦ (F (l + 1) - F l) / (β / 2 + lam))
      Filter.atTop (nhds 0) := by
    simpa [zero_div] using hdiff.div_const (β / 2 + lam)
  have hsq : Filter.Tendsto (fun l ↦ ‖WithLp.toLp 2 (ϑ (l + 1) - ϑ l)‖ ^ 2)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ sq_nonneg _)
      (fun l ↦ (le_div_iff₀' hc_pos).mpr (pgd_sufficient_ascent a H_bar δ ξ x_tilde hβ htrace l))
  have hsqrt : Filter.Tendsto (fun l ↦ Real.sqrt (‖WithLp.toLp 2 (ϑ (l + 1) - ϑ l)‖ ^ 2))
      Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr (fun l ↦ Real.sqrt_sq (norm_nonneg _))

/-- Existence of a convergent subsequence (cluster point) in $\tilde{\mathcal{V}}$ for every PGD
trace. -/
theorem pgd_exists_clusterPoint [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (β lam : ℝ)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ) :
    ∃ ϑ_star ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (ϑ ∘ φ) Filter.atTop (nhds ϑ_star) :=
  (isCompact_pgdFeasibleSet a H_bar δ ξ x_tilde).tendsto_subseq (isPGDTrace_mem htrace)

/-- Every cluster point of a PGD trace is feasible and is a fixed point of the proximal-gradient
map on $\tilde{\mathcal{V}}$. -/
theorem pgd_clusterPoint_proximal_fixedPoint [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ)
    {ϑ_star : N ⊕ N → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (ϑ ∘ φ) Filter.atTop (nhds ϑ_star)) :
    ϑ_star ∈ pgdFeasibleSet a H_bar δ ξ x_tilde ∧
      ∀ z ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
        pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam ϑ_star) z ≤
          pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam ϑ_star) ϑ_star := by
  have hmem_star : ϑ_star ∈ pgdFeasibleSet a H_bar δ ξ x_tilde :=
    (isClosed_pgdFeasibleSet a H_bar δ ξ x_tilde).mem_of_tendsto hlim
      (Filter.Eventually.of_forall (fun n ↦ isPGDTrace_mem htrace (φ n)))
  refine ⟨hmem_star, fun z hz ↦ ?_⟩
  have hstep_sub : Filter.Tendsto (fun n ↦ ‖WithLp.toLp 2 (ϑ (φ n + 1) - ϑ (φ n))‖)
      Filter.atTop (nhds 0) :=
    (pgd_step_tendsto_zero a H_bar δ ξ x_tilde hβ hlam htrace).comp hφ.tendsto_atTop
  have hdiff_zero : Filter.Tendsto (fun n ↦ ϑ (φ n + 1) - ϑ (φ n)) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro j
    refine squeeze_zero_norm (fun n ↦ ?_) hstep_sub
    simpa [Real.norm_eq_abs] using abs_apply_le_norm_toLp (ϑ (φ n + 1) - ϑ (φ n)) j
  have hlim_succ : Filter.Tendsto (fun n ↦ ϑ (φ n + 1)) Filter.atTop (nhds ϑ_star) := by
    simpa [Function.comp_def, add_sub_cancel] using hlim.add hdiff_zero
  have hextrap_lim : Filter.Tendsto (fun n ↦ pgdExtrapolatedPoint β lam (ϑ (φ n)))
      Filter.atTop (nhds (pgdExtrapolatedPoint β lam ϑ_star)) := by
    simp_rw [pgdExtrapolatedPoint_def, envelopePenaltyGrad_def]
    exact hlim.add (tendsto_const_nhds.smul (tendsto_const_nhds.smul hlim))
  have hlhs : Filter.Tendsto
      (fun n ↦ pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam (ϑ (φ n))) z)
      Filter.atTop
      (nhds (pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam ϑ_star) z)) := by
    simp_rw [pgdProximalObj_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (((continuous_norm_toLp.tendsto _).comp (tendsto_const_nhds.sub hextrap_lim)).pow 2))
  have hrhs : Filter.Tendsto
      (fun n ↦ pgdProximalObj a H_bar δ x_tilde β
        (pgdExtrapolatedPoint β lam (ϑ (φ n))) (ϑ (φ n + 1)))
      Filter.atTop
      (nhds (pgdProximalObj a H_bar δ x_tilde β (pgdExtrapolatedPoint β lam ϑ_star) ϑ_star)) := by
    simp_rw [pgdProximalObj_def]
    exact (tendsto_const_nhds.mul
      (((continuous_phaseMarginObj a H_bar δ x_tilde).tendsto ϑ_star).comp hlim_succ)).sub
      (tendsto_const_nhds.mul
        (((continuous_norm_toLp.tendsto _).comp (hlim_succ.sub hextrap_lim)).pow 2))
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Filter.Eventually.of_forall (fun n ↦ (htrace.2 (φ n)).2 z hz))

/-- First-order variational stationarity of every cluster point of a PGD trace:
$f(\mathbf{z}) - f(\bm{\vartheta}^\star) +
\lambda \langle \nabla g(\bm{\vartheta}^\star), \mathbf{z} - \bm{\vartheta}^\star \rangle \le 0$
for all $\mathbf{z} \in \tilde{\mathcal{V}}$. -/
theorem pgd_clusterPoint_stationary [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ)
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 ≤ lam)
    {ϑ : ℕ → N ⊕ N → ℝ} (htrace : IsPGDTrace a H_bar δ ξ x_tilde β lam ϑ)
    {ϑ_star : N ⊕ N → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (ϑ ∘ φ) Filter.atTop (nhds ϑ_star)) :
    ∀ z ∈ pgdFeasibleSet a H_bar δ ξ x_tilde,
      phaseMarginObj a H_bar δ x_tilde z - phaseMarginObj a H_bar δ x_tilde ϑ_star +
        lam * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star) ≤ 0 := by
  obtain ⟨hmem_star, hfix⟩ :=
    pgd_clusterPoint_proximal_fixedPoint a H_bar δ ξ x_tilde hβ hlam htrace hφ hlim
  intro z hz
  let y := pgdExtrapolatedPoint β lam ϑ_star
  let Lval : ℝ := phaseMarginObj a H_bar δ x_tilde z - phaseMarginObj a H_bar δ x_tilde ϑ_star +
    lam * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star)
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Lval ≤ (β / 2) * t * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2 := by
    intro t ht_pos ht_le
    let wt : N ⊕ N → ℝ := (1 - t) • ϑ_star + t • z
    have hwt_mem : wt ∈ pgdFeasibleSet a H_bar δ ξ x_tilde :=
      convex_pgdFeasibleSet a H_bar hδ ξ x_tilde hmem_star hz (by linarith) ht_pos.le (by ring)
    have hopt := hfix wt hwt_mem
    rw [pgdProximalObj_def, pgdProximalObj_def] at hopt
    have hconc := (concaveOn_phaseMarginObj a H_bar hδ x_tilde).2
      (Set.mem_univ ϑ_star) (Set.mem_univ z)
      (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
    simp only [smul_eq_mul] at hconc
    have hwt_sub : wt - ϑ_star = t • (z - ϑ_star) := by
      ext j; simp only [wt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hquad := norm_toLp_sq_sub_expand wt ϑ_star y
    rw [hwt_sub, norm_toLp_smul_nonneg ht_pos.le, mul_pow] at hquad
    have hvy : ϑ_star - y = -(lam / β) • envelopePenaltyGrad ϑ_star := by
      ext j; simp [y, pgdExtrapolatedPoint_def]
    have hdot : dotProduct (ϑ_star - y) (t • (z - ϑ_star)) =
        -t * (lam / β) * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star) := by
      rw [hvy, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [hdot] at hquad
    have h_f' := mul_le_mul_of_nonneg_left
      (show t * (phaseMarginObj a H_bar δ x_tilde z - phaseMarginObj a H_bar δ x_tilde ϑ_star) ≤
        phaseMarginObj a H_bar δ x_tilde wt - phaseMarginObj a H_bar δ x_tilde ϑ_star by linarith)
      (one_div_nonneg.mpr hβ.le)
    have h1 : (1 / β) * (t * (phaseMarginObj a H_bar δ x_tilde z -
        phaseMarginObj a H_bar δ x_tilde ϑ_star)) ≤
        (1 / 2) * (t ^ 2 * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2 +
          2 * (-t * (lam / β) * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star))) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hlhs : β * ((1 / β) * (t * (phaseMarginObj a H_bar δ x_tilde z -
        phaseMarginObj a H_bar δ x_tilde ϑ_star))) =
        t * (phaseMarginObj a H_bar δ x_tilde z - phaseMarginObj a H_bar δ x_tilde ϑ_star) := by
      field_simp [hβ_ne]
    have hrhs : β * ((1 / 2) * (t ^ 2 * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2 +
        2 * (-t * (lam / β) * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star)))) =
        t * ((β / 2) * t * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2 -
          lam * dotProduct (envelopePenaltyGrad ϑ_star) (z - ϑ_star)) := by
      field_simp [hβ_ne]; ring
    rw [hlhs, hrhs] at h2
    exact le_of_mul_le_mul_left (by dsimp only [Lval]; linarith) ht_pos
  by_contra hpos
  push Not at hpos
  by_cases hnorm : ‖WithLp.toLp 2 (z - ϑ_star)‖ = 0
  · have h1 := hbound 1 zero_lt_one le_rfl
    rw [hnorm] at h1; norm_num at h1; linarith
  · have hden_pos : 0 < β * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2 := by
      have hn : 0 < ‖WithLp.toLp 2 (z - ϑ_star)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
      positivity
    let t : ℝ := min 1 (Lval / (β * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2))
    have hb := hbound t (lt_min zero_lt_one (div_pos hpos hden_pos)) (min_le_left _ _)
    have hmul : t * (β * ‖WithLp.toLp 2 (z - ϑ_star)‖ ^ 2) ≤ Lval :=
      (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    linarith

/-! ### 4. Proposition 1 & Algorithm 2 Convergence (Section IV.A, Eqs. (50)–(51)) -/

/-- Extended-real indicator objective
$h(\tilde{\mathbf{x}} \mid \tilde{\bm{\theta}}) \triangleq
\|\tilde{\mathbf{x}}\|_2 + \delta_{\tilde{\mathcal{X}}(\tilde{\bm{\theta}})}(\tilde{\mathbf{x}})$
used in the proof of Proposition 1. -/
noncomputable def alg2IndicatorObj
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : EReal :=
  @ite EReal (x_tilde ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde) (Classical.propDecidable _)
    (‖WithLp.toLp 2 x_tilde‖ : EReal) ⊤

theorem alg2IndicatorObj_of_mem
    {a : ∀ k : K, S k → Unit ⊕ Unit → ℝ} {H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ}
    {δ : K → ℝ} {ξ : ∀ k : K, S k → ℝ}
    {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (h : x_tilde ∈ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde) :
    alg2IndicatorObj a H_bar δ ξ x_tilde θ_tilde = (‖WithLp.toLp 2 x_tilde‖ : EReal) := by
  classical
  unfold alg2IndicatorObj
  exact ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)

theorem alg2IndicatorObj_of_not_mem
    {a : ∀ k : K, S k → Unit ⊕ Unit → ℝ} {H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ}
    {δ : K → ℝ} {ξ : ∀ k : K, S k → ℝ}
    {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (h : x_tilde ∉ txSubproblemFeasibleSet a H_bar δ ξ θ_tilde) :
    alg2IndicatorObj a H_bar δ ξ x_tilde θ_tilde = ⊤ := by
  classical
  unfold alg2IndicatorObj
  exact ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)

/-- Valid outer-loop execution trace of Algorithm 2 (alternating transmit SOCP minimization and
feasible PGD phase-shift updates). -/
def IsAlg2Trace
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x : ℕ → M ⊕ M → ℝ) (θ : ℕ → N ⊕ N → ℝ) (P : ℕ → ℝ) : Prop :=
  ∀ t : ℕ,
    x t ∈ txSubproblemFeasibleSet a H_bar δ ξ (θ t) ∧
    (∀ x' ∈ txSubproblemFeasibleSet a H_bar δ ξ (θ t),
      ‖WithLp.toLp 2 (x t)‖ ≤ ‖WithLp.toLp 2 x'‖) ∧
    P t = ‖WithLp.toLp 2 (x t)‖ ∧
    θ (t + 1) ∈ pgdFeasibleSet a H_bar δ ξ (x t)

theorem isAlg2Trace_def
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    (x : ℕ → M ⊕ M → ℝ) (θ : ℕ → N ⊕ N → ℝ) (P : ℕ → ℝ) :
    IsAlg2Trace a H_bar δ ξ x θ P ↔
      ∀ t : ℕ,
        x t ∈ txSubproblemFeasibleSet a H_bar δ ξ (θ t) ∧
        (∀ x' ∈ txSubproblemFeasibleSet a H_bar δ ξ (θ t),
          ‖WithLp.toLp 2 (x t)‖ ≤ ‖WithLp.toLp 2 x'‖) ∧
        P t = ‖WithLp.toLp 2 (x t)‖ ∧
        θ (t + 1) ∈ pgdFeasibleSet a H_bar δ ξ (x t) := by
  rfl

/-- Indicator-objective descent chain in `EReal` along one Algorithm 2 outer iteration:
$h(\tilde{\mathbf{x}}^{t+1} \mid \tilde{\bm{\theta}}^{t+1}) \le
h(\tilde{\mathbf{x}}^t \mid \tilde{\bm{\theta}}^{t+1}) =
h(\tilde{\mathbf{x}}^t \mid \tilde{\bm{\theta}}^t)$. -/
theorem alg2IndicatorObj_step_le
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {x : ℕ → M ⊕ M → ℝ} {θ : ℕ → N ⊕ N → ℝ} {P : ℕ → ℝ}
    (htrace : IsAlg2Trace a H_bar δ ξ x θ P) (t : ℕ) :
    alg2IndicatorObj a H_bar δ ξ (x (t + 1)) (θ (t + 1)) ≤
      alg2IndicatorObj a H_bar δ ξ (x t) (θ (t + 1)) ∧
    alg2IndicatorObj a H_bar δ ξ (x t) (θ (t + 1)) =
      alg2IndicatorObj a H_bar δ ξ (x t) (θ t) := by
  have ht := htrace t
  have ht1 := htrace (t + 1)
  have hxt_mem_next : x t ∈ txSubproblemFeasibleSet a H_bar δ ξ (θ (t + 1)) :=
    (mem_txSubproblemFeasibleSet_iff ..).mpr ((mem_pgdFeasibleSet_iff ..).mp ht.2.2.2).1
  rw [alg2IndicatorObj_of_mem ht1.1, alg2IndicatorObj_of_mem hxt_mem_next,
    alg2IndicatorObj_of_mem ht.1]
  exact ⟨EReal.coe_le_coe_iff.mpr (ht1.2.1 (x t) hxt_mem_next), rfl⟩

/-- **Proposition 1 (Monotonicity)**: the transmit-norm sequence $\{P^t\}$ generated by Algorithm 2
is non-increasing (`Antitone`). -/
theorem proposition1_alg2_power_antitone
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {x : ℕ → M ⊕ M → ℝ} {θ : ℕ → N ⊕ N → ℝ} {P : ℕ → ℝ}
    (htrace : IsAlg2Trace a H_bar δ ξ x θ P) :
    Antitone P := by
  refine antitone_nat_of_succ_le (fun t ↦ ?_)
  obtain ⟨hle, heq⟩ := alg2IndicatorObj_step_le a H_bar δ ξ htrace t
  have hchain := hle.trans_eq heq
  rw [alg2IndicatorObj_of_mem (htrace (t + 1)).1, alg2IndicatorObj_of_mem (htrace t).1,
    EReal.coe_le_coe_iff] at hchain
  rw [(htrace (t + 1)).2.2.1, (htrace t).2.2.1]
  exact hchain

/-- **Proposition 1 (Convergence)**: the transmit-norm sequence $\{P^t\}$ generated by Algorithm 2
converges to a nonnegative limit $P_\infty \ge 0$. -/
theorem proposition1_alg2_power_tendsto
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ)
    {x : ℕ → M ⊕ M → ℝ} {θ : ℕ → N ⊕ N → ℝ} {P : ℕ → ℝ}
    (htrace : IsAlg2Trace a H_bar δ ξ x θ P) :
    ∃ P_inf : ℝ, 0 ≤ P_inf ∧ Filter.Tendsto P Filter.atTop (nhds P_inf) := by
  have hnn : ∀ t : ℕ, 0 ≤ P t := fun t ↦ by rw [(htrace t).2.2.1]; exact norm_nonneg _
  have hbdd : BddBelow (Set.range P) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩
  exact ⟨⨅ t, P t, le_ciInf hnn,
    tendsto_atTop_ciInf (proposition1_alg2_power_antitone a H_bar δ ξ htrace) hbdd⟩

/-- Non-vacuity and existence of an Algorithm 2 execution trace from any relaxed-envelope initial
phase-shift vector $\tilde{\bm{\theta}}^0$ for which the transmit subproblem is feasible, where
each outer phase update $\tilde{\bm{\theta}}^{t+1}$ maximizes the PGD proximal subproblem
Problem (49) with step size $\beta > 0$ and penalty factor $\lambda$. -/
theorem exists_isAlg2Trace [Fintype K] [∀ k, Fintype (S k)]
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    {β : ℝ} (hβ : 0 < β) (lam : ℝ)
    {θ₀ : N ⊕ N → ℝ} (hθ₀_env : IsRelaxedEnvelope θ₀)
    (hθ₀_feas : (txSubproblemFeasibleSet a H_bar δ ξ θ₀).Nonempty) :
    ∃ (x : ℕ → M ⊕ M → ℝ) (θ : ℕ → N ⊕ N → ℝ) (P : ℕ → ℝ),
      θ 0 = θ₀ ∧ IsAlg2Trace a H_bar δ ξ x θ P ∧
        ∀ (t : ℕ) (z : N ⊕ N → ℝ), z ∈ pgdFeasibleSet a H_bar δ ξ (x t) →
          pgdProximalObj a H_bar δ (x t) β (pgdExtrapolatedPoint β lam (θ t)) z ≤
            pgdProximalObj a H_bar δ (x t) β (pgdExtrapolatedPoint β lam (θ t)) (θ (t + 1)) := by
  let State :=
    {θ : N ⊕ N → ℝ // IsRelaxedEnvelope θ ∧ (txSubproblemFeasibleSet a H_bar δ ξ θ).Nonempty}
  let optX : State → M ⊕ M → ℝ := fun s ↦
    Classical.choose (exists_min_txSubproblem a H_bar δ ξ s.1 s.2.2)
  have hoptX : ∀ s : State, optX s ∈ txSubproblemFeasibleSet a H_bar δ ξ s.1 ∧
      ∀ x' ∈ txSubproblemFeasibleSet a H_bar δ ξ s.1,
        ‖WithLp.toLp 2 (optX s)‖ ≤ ‖WithLp.toLp 2 x'‖ :=
    fun s ↦ Classical.choose_spec (exists_min_txSubproblem a H_bar δ ξ s.1 s.2.2)
  have hpgd_ne : ∀ s : State, (pgdFeasibleSet a H_bar δ ξ (optX s)).Nonempty :=
    fun s ↦ ⟨s.1, (mem_txSubproblemFeasibleSet_iff ..).mp (hoptX s).1, s.2.1⟩
  let nextθ : State → N ⊕ N → ℝ := fun s ↦
    Classical.choose (existsUnique_pgdProximal_maximizer a H_bar hδ ξ (optX s) hβ
      (pgdExtrapolatedPoint β lam s.1) (hpgd_ne s)).exists
  have hnextθ_spec : ∀ s : State, nextθ s ∈ pgdFeasibleSet a H_bar δ ξ (optX s) ∧
      ∀ z ∈ pgdFeasibleSet a H_bar δ ξ (optX s),
        pgdProximalObj a H_bar δ (optX s) β (pgdExtrapolatedPoint β lam s.1) z ≤
          pgdProximalObj a H_bar δ (optX s) β (pgdExtrapolatedPoint β lam s.1) (nextθ s) :=
    fun s ↦ Classical.choose_spec (existsUnique_pgdProximal_maximizer a H_bar hδ ξ (optX s) hβ
      (pgdExtrapolatedPoint β lam s.1) (hpgd_ne s)).exists
  let step : State → State := fun s ↦
    ⟨nextθ s, ((mem_pgdFeasibleSet_iff ..).mp (hnextθ_spec s).1).2,
      ⟨optX s, (mem_txSubproblemFeasibleSet_iff ..).mpr
        ((mem_pgdFeasibleSet_iff ..).mp (hnextθ_spec s).1).1⟩⟩
  let sseq : ℕ → State := Nat.rec ⟨θ₀, hθ₀_env, hθ₀_feas⟩ (fun _ s ↦ step s)
  refine ⟨fun t ↦ optX (sseq t), fun t ↦ (sseq t).1, fun t ↦ ‖WithLp.toLp 2 (optX (sseq t))‖,
    rfl, fun t ↦ ⟨(hoptX (sseq t)).1, (hoptX (sseq t)).2, rfl, (hnextθ_spec (sseq t)).1⟩,
    fun t z hz ↦ (hnextθ_spec (sseq t)).2 z hz⟩

/-! ### 5. Remark 2 — Finite-Resolution IRS Convex-Hull Relaxation (Eq. (52)) -/

/-- Uniformly quantized $B$-bit discrete IRS phase shift point
$e^{j\left(\frac{2\pi}{2^B} m + \frac{\pi}{2^B}\right)}$ for $m \in \{0, \dots, 2^B - 1\}$. -/
noncomputable def discretePhasePoint (B : ℕ) (m : Fin (2 ^ B)) : ℂ :=
  Complex.exp
    (Complex.I *
      ((2 * Real.pi / (2 ^ B : ℝ) * (m : ℝ) + Real.pi / (2 ^ B : ℝ) : ℝ) : ℂ))

theorem discretePhasePoint_def (B : ℕ) (m : Fin (2 ^ B)) :
    discretePhasePoint B m =
      Complex.exp
        (Complex.I *
          ((2 * Real.pi / (2 ^ B : ℝ) * (m : ℝ) + Real.pi / (2 ^ B : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- Set $\mathcal{C}$ of $2^B$ uniformly quantized discrete IRS phase shifts. -/
noncomputable def discretePhaseSet (B : ℕ) : Set ℂ :=
  Set.range (discretePhasePoint B)

theorem discretePhaseSet_def (B : ℕ) :
    discretePhaseSet B = Set.range (discretePhasePoint B) := by
  rfl

/-- Every discrete IRS phase-shift point has unit modulus. -/
@[simp, grind =]
theorem norm_discretePhasePoint (B : ℕ) (m : Fin (2 ^ B)) :
    ‖discretePhasePoint B m‖ = 1 := by
  rw [discretePhasePoint_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Feasibility predicate for the finite-resolution IRS convex-hull relaxation: robust CIR
constraints together with $\tilde{\theta}_n + j \tilde{\theta}_{n+N} \in \mathrm{conv}\,\mathcal{C}$
for all $n$. -/
def IsFiniteResRelaxedFeasible
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (B : ℕ)
    (θ_tilde : N ⊕ N → ℝ) : Prop :=
  (∀ (k : K) (i : S k),
    ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
  (∀ n : N, complexOfRealVec θ_tilde n ∈ convexHull ℝ (discretePhaseSet B))

theorem isFiniteResRelaxedFeasible_def
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (B : ℕ)
    (θ_tilde : N ⊕ N → ℝ) :
    IsFiniteResRelaxedFeasible a H_bar δ ξ x_tilde B θ_tilde ↔
      (∀ (k : K) (i : S k),
        ξ k i ≤ robustMargin (a k i) (H_bar k) (δ k) x_tilde θ_tilde) ∧
      (∀ n : N, complexOfRealVec θ_tilde n ∈ convexHull ℝ (discretePhaseSet B)) := by
  rfl

/-- Convexity of the finite-resolution IRS convex-hull relaxation feasible set when
$\delta_k \ge 0$ for all $k$. -/
theorem convex_isFiniteResRelaxedFeasible
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {δ : K → ℝ} (hδ : ∀ k : K, 0 ≤ δ k) (ξ : ∀ k : K, S k → ℝ)
    (x_tilde : M ⊕ M → ℝ) (B : ℕ) :
    Convex ℝ {θ_tilde | IsFiniteResRelaxedFeasible a H_bar δ ξ x_tilde B θ_tilde} := by
  intro θ₁ hθ₁ θ₂ hθ₂ p q hp hq hpq
  rw [Set.mem_ofPred_eq, isFiniteResRelaxedFeasible_def] at hθ₁ hθ₂ ⊢
  refine ⟨fun k i ↦ ?_, fun n ↦ ?_⟩
  · have hconc := (concaveOn_robustMargin_right (a k i) (H_bar k) (hδ k) x_tilde).2
      (Set.mem_univ θ₁) (Set.mem_univ θ₂) hp hq hpq
    simp only [smul_eq_mul] at hconc
    have hlin : p * ξ k i + q * ξ k i = ξ k i := by rw [← add_mul, hpq, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hθ₁.1 k i) hp, mul_le_mul_of_nonneg_left (hθ₂.1 k i) hq]
  · have hlin : complexOfRealVec (p • θ₁ + q • θ₂) n =
        p • complexOfRealVec θ₁ n + q • complexOfRealVec θ₂ n := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [hlin]
    exact convex_convexHull ℝ (discretePhaseSet B) (hθ₁.2 n) (hθ₂.2 n) hp hq hpq

/-- Every feasible point of the finite-resolution convex-hull relaxation automatically satisfies
the continuous relaxed constant-envelope constraint
$\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2^2 \le 1$. -/
theorem isRelaxedEnvelope_of_isFiniteResRelaxedFeasible
    (a : ∀ k : K, S k → Unit ⊕ Unit → ℝ) (H_bar : K → Matrix (N ⊕ N) (M ⊕ M) ℝ)
    (δ : K → ℝ) (ξ : ∀ k : K, S k → ℝ) (x_tilde : M ⊕ M → ℝ) (B : ℕ)
    {θ_tilde : N ⊕ N → ℝ}
    (h : IsFiniteResRelaxedFeasible a H_bar δ ξ x_tilde B θ_tilde) :
    IsRelaxedEnvelope θ_tilde := by
  have hsub : discretePhaseSet B ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨m, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right]
  have hhull : convexHull ℝ (discretePhaseSet B) ⊆ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min hsub (convex_closedBall (0 : ℂ) 1)
  intro n
  have hnorm : ‖complexOfRealVec θ_tilde n‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hhull (h.2 n)
  have hsq_eq : ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 =
      ‖complexOfRealVec θ_tilde n‖ ^ 2 := by
    rw [norm_sq_modulusSelector_mulVec, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hsq_eq]
  nlinarith [norm_nonneg (complexOfRealVec θ_tilde n)]

end SharedTypes

end Papers.arxiv_2108_13782
