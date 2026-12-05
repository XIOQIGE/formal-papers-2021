module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Hosseini, Vijay V. Vazirani,
   "Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
   Arrow-Debreu", arXiv:2105.10704, https://arxiv.org/abs/2105.10704. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_10704.LinearModels
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Cutting-Plane Formulation for *1LAD*, SILP Equivalence, and Algorithm 1

Formalization of Section 5.1 (`eq:cp-cut`, `eq.silp`, `eq.central_silp`, Algorithm 1
`pseudo-code-cutting-plane`, and Section 5.1.1–5.1.2 enhancements) of Hosseini and Vazirani,
*Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
Arrow-Debreu* (`arXiv:2105.10704`, `main.tex:734-814`).
Linear convergence (`thm.ccp`) is proved unconditionally in
`Papers.arxiv_2105_10704.CuttingPlaneConvergence`.

## Main definitions

* `Papers.arxiv_2105_10704.logObj`, `logGrad`, `tangentCut`, `cutNormalNorm`: objective,
  gradient, tangent cutting-plane upper bound (`eq:cp-cut`), and Euclidean cut-normal norm.
* `Papers.arxiv_2105_10704.IsSILPFeasible`: feasible region of the semi-infinite linear
  program (`eq.silp`).
* `Papers.arxiv_2105_10704.IsCentralLPFeasible`, `IsCentralLPOptimal`, and `IsCCPRun`:
  central cutting-plane LP (`eq.central_silp`) and execution trace of Algorithm 1
  (`pseudo-code-cutting-plane`).
* `Papers.arxiv_2105_10704.OneSidedLinearAD.safeguardedDomain`: explicit strictly feasible
  compact convex subdomain containing both an initial point and all optimal allocations.

## Main results

* `Papers.arxiv_2105_10704.logObj_le_tangentCut` and `twoLF_tangentCut`: validity of the
  *1LAD* (`eq:cp-cut`) and *2LF* (`main.tex:811`) cutting-plane inequalities.
* `Papers.arxiv_2105_10704.silp_feasible_iff` and `silp_eq_oneLAD`: exact equivalence of
  SILP (`eq.silp`) and *1LAD* (`eq.CP-LAD`).
* `Papers.arxiv_2105_10704.ccp_unmodified_exits_domain_counterexample`,
  `oneLAD_nonunique_allocation_counterexample`, and
  `avoiding_unboundedness_min_counterexample`: public standard-Lean-axioms counterexamples
  witnessing the formalization notes in `README.md`.
* `Papers.arxiv_2105_10704.exists_ccpRun`: constructive existence of an Algorithm 1 run on
  any compact domain `D`.
* `Papers.arxiv_2105_10704.logObj_strongConcave` and `sum_logGrad_sub_mul_le`: strong
  concavity and Lipschitz-gradient bounds on `[c_i + δ, c_i + B]`.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

/-! ### Cutting-plane inequality (`eq:cp-cut`), 2LF cut, and Section 5.1.1 enhancements -/

section CuttingPlaneBasics

variable {A : Type*} [Fintype A]

/-- Log-Nash utility objective $f(v) = \sum_{i \in A} \log(v_i - c_i)$. -/
noncomputable def logObj (c v : A → ℝ) : ℝ :=
  ∑ i : A, Real.log (v i - c i)

/-- Formula for `logObj`. -/
theorem logObj_apply (c v : A → ℝ) : logObj c v = ∑ i : A, Real.log (v i - c i) := by
  rfl

/-- Gradient $\nabla f(\hat{v})_i = (\hat{v}_i - c_i)^{-1}$. -/
noncomputable def logGrad (c vhat : A → ℝ) (i : A) : ℝ :=
  (vhat i - c i)⁻¹

omit [Fintype A] in
/-- Formula for `logGrad`. -/
theorem logGrad_apply (c vhat : A → ℝ) (i : A) : logGrad c vhat i = (vhat i - c i)⁻¹ := by
  rfl

/-- First-order tangent upper bound $f(\hat{v}) + \nabla f(\hat{v})^\top (v - \hat{v})$
(`eq:cp-cut`, `main.tex:737`). -/
noncomputable def tangentCut (c vhat v : A → ℝ) : ℝ :=
  logObj c vhat + ∑ i : A, logGrad c vhat i * (v i - vhat i)

/-- Formula for `tangentCut`. -/
theorem tangentCut_apply (c vhat v : A → ℝ) :
    tangentCut c vhat v = logObj c vhat + ∑ i : A, logGrad c vhat i * (v i - vhat i) := by
  rfl

/-- Euclidean norm $\|(1, \nabla f(\hat{v}))\|_2$ (`eq.central_silp`, `main.tex:755`). -/
noncomputable def cutNormalNorm (c vhat : A → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : A, (logGrad c vhat i) ^ 2)

/-- Formula for `cutNormalNorm`. -/
theorem cutNormalNorm_apply (c vhat : A → ℝ) :
    cutNormalNorm c vhat = Real.sqrt (1 + ∑ i : A, (logGrad c vhat i) ^ 2) := by
  rfl

/-- Squared Euclidean distance $\sum_{i \in A} (v_i - w_i)^2$. -/
def l2DistSq (v w : A → ℝ) : ℝ :=
  ∑ i : A, (v i - w i) ^ 2

/-- Formula for `l2DistSq`. -/
theorem l2DistSq_apply (v w : A → ℝ) : l2DistSq v w = ∑ i : A, (v i - w i) ^ 2 := by
  rfl

/-- `l2DistSq` is nonnegative. -/
theorem l2DistSq_nonneg (v w : A → ℝ) : 0 ≤ l2DistSq v w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean distance $\|v - w\|_2 = \sqrt{\sum_{i \in A} (v_i - w_i)^2}$. -/
noncomputable def l2Dist (v w : A → ℝ) : ℝ :=
  Real.sqrt (l2DistSq v w)

/-- Formula for `l2Dist`. -/
theorem l2Dist_apply (v w : A → ℝ) : l2Dist v w = Real.sqrt (l2DistSq v w) := by
  rfl

/-- `l2Dist` is nonnegative. -/
theorem l2Dist_nonneg (v w : A → ℝ) : 0 ≤ l2Dist v w :=
  Real.sqrt_nonneg _

/-- Squaring `l2Dist` recovers `l2DistSq`. -/
theorem l2Dist_sq (v w : A → ℝ) : l2Dist v w ^ 2 = l2DistSq v w :=
  Real.sq_sqrt (l2DistSq_nonneg v w)

/-- Explicit algebraic form of the tangent cut (`eq:cp-cut`, `main.tex:737`):
$f(\hat{v}) + \nabla f(\hat{v})^\top (v - \hat{v}) = f(\hat{v}) - n +
\sum_i \frac{v_i - c_i}{\hat{v}_i - c_i}$. -/
theorem tangentCut_eq {c vhat v : A → ℝ} (hvhat : ∀ i, c i < vhat i) :
    tangentCut c vhat v =
      logObj c vhat - Fintype.card A + ∑ i : A, (v i - c i) / (vhat i - c i) := by
  unfold tangentCut logGrad
  have hcard : (Fintype.card A : ℝ) = ∑ _i : A, (1 : ℝ) := by simp
  have hdiff : ∑ i : A, (vhat i - c i)⁻¹ * (v i - vhat i) =
      (∑ i : A, (v i - c i) / (vhat i - c i)) - Fintype.card A := by
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : vhat i - c i ≠ 0 := ne_of_gt (sub_pos.mpr (hvhat i))
    field_simp
    ring
  linarith

/-- **Cutting-plane inequality (`eq:cp-cut`, `main.tex:737`)**: by concavity of `log`,
$f(v) \le f(\hat{v}) + \nabla f(\hat{v})^\top (v - \hat{v})$ for all strictly IR $v, \hat{v}$. -/
theorem logObj_le_tangentCut {c vhat v : A → ℝ}
    (hvhat : ∀ i, c i < vhat i) (hv : ∀ i, c i < v i) :
    logObj c v ≤ tangentCut c vhat v := by
  rw [tangentCut_eq hvhat]
  have hsub : logObj c v - logObj c vhat =
      ∑ i : A, Real.log ((v i - c i) / (vhat i - c i)) := by
    rw [logObj, logObj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (ne_of_gt (sub_pos.mpr (hv i))) (ne_of_gt (sub_pos.mpr (hvhat i)))]
  have hle : ∑ i : A, Real.log ((v i - c i) / (vhat i - c i)) ≤
      ∑ i : A, ((v i - c i) / (vhat i - c i) - 1) :=
    Finset.sum_le_sum fun i _ ↦
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr (hv i)) (sub_pos.mpr (hvhat i)))
  rw [Finset.sum_sub_distrib] at hle
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
  linarith

/-- **2LF cutting-plane inequality (`main.tex:811`)**:
$\sum_i \log v_i + \sum_j \log w_j \le \sum_i \log \hat{v}_i + \sum_j \log \hat{w}_j - 2n
+ \sum_i v_i / \hat{v}_i + \sum_j w_j / \hat{w}_j$. -/
theorem twoLF_tangentCut {v w vhat what : A → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (hvhat : ∀ i, 0 < vhat i) (hwhat : ∀ j, 0 < what j) :
    (∑ i : A, Real.log (v i)) + (∑ j : A, Real.log (w j)) ≤
      (∑ i : A, Real.log (vhat i)) + (∑ j : A, Real.log (what j)) - 2 * Fintype.card A +
        (∑ i : A, v i / vhat i) + (∑ j : A, w j / what j) := by
  have h1 := logObj_le_tangentCut (c := 0) (vhat := vhat) (v := v) hvhat hv
  have h2 := logObj_le_tangentCut (c := 0) (vhat := what) (v := w) hwhat hw
  rw [tangentCut_eq (c := 0) hvhat] at h1
  rw [tangentCut_eq (c := 0) hwhat] at h2
  simp only [logObj, Pi.zero_apply, sub_zero] at h1 h2
  linarith

/-- Cut normal norm is at least `1`. -/
theorem one_le_cutNormalNorm (c vhat : A → ℝ) : 1 ≤ cutNormalNorm c vhat := by
  unfold cutNormalNorm
  have hnn : 0 ≤ ∑ i : A, (logGrad c vhat i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ∑ i : A, (logGrad c vhat i) ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- **Section 5.1.1 — Intermediate cut separation (`main.tex:798`)**: if $\tilde{v}$ satisfies
$\tilde{v}_i > c_i$ and $\eta > f(\tilde{v}) - n + \sum_i (v^{(t)}_i - c_i) / (\tilde{v}_i - c_i)$,
then the tangent cut at $\tilde{v}$ is valid for all strictly IR $v$ and strictly separates
$(v^{(t)}, \eta)$. -/
theorem intermediate_cut_separates {c vtilde vt : A → ℝ} {η : ℝ}
    (hvtilde : ∀ i, c i < vtilde i)
    (hsep : logObj c vtilde - Fintype.card A +
      ∑ i : A, (vt i - c i) / (vtilde i - c i) < η) :
    (∀ v : A → ℝ, (∀ i, c i < v i) → logObj c v ≤ tangentCut c vtilde v) ∧
      tangentCut c vtilde vt < η :=
  ⟨fun _ hv ↦ logObj_le_tangentCut hvtilde hv, by rwa [tangentCut_eq hvtilde]⟩

/-- **Section 5.1.1 — Scaling of $\eta = \theta \gamma$ (`main.tex:804`)**: substituting
$\eta = \theta \gamma$ ($\theta > 0$) transforms the cut with radius $\sigma$ into a scaled cut
whose radius coefficient is $\|(\theta, \nabla f(\hat{v}))\|_2$. -/
theorem scaled_central_cut_iff {c vhat v : A → ℝ} {θ γ σ : ℝ} (hθ : 0 < θ) :
    θ * γ ≤ tangentCut c vhat v - σ * Real.sqrt (θ ^ 2 + ∑ i : A, (logGrad c vhat i) ^ 2) ↔
      γ ≤ (tangentCut c vhat v) / θ -
        σ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2) := by
  have hsq : Real.sqrt (θ ^ 2 + ∑ i : A, (logGrad c vhat i) ^ 2) =
      θ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2) := by
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hfac : θ ^ 2 + ∑ i : A, (logGrad c vhat i) ^ 2 =
        θ ^ 2 * (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2) := by
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    rw [hfac, Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq (le_of_lt hθ)]
  rw [hsq]
  constructor <;> intro h
  · have hdiv := div_le_div_of_nonneg_right h (le_of_lt hθ)
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hL : θ * γ / θ = γ := by field_simp
    have hR : (tangentCut c vhat v -
        σ * (θ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2))) / θ =
        tangentCut c vhat v / θ -
        σ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2) := by field_simp
    linarith
  · have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hθ)
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hR : θ * (tangentCut c vhat v / θ -
        σ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2)) =
        tangentCut c vhat v -
        σ * (θ * Real.sqrt (1 + ∑ i : A, (logGrad c vhat i / θ) ^ 2)) := by field_simp
    linarith

/-- **Formalization note counterexample (`main.tex:802`)**: in Section 5.1.1 ("Avoiding
unboundedness"), the paper writes $\alpha = \min_{i : \hat{v}_i = c_i}
\{\epsilon / (\bar{v}_i - c_i)\}$ for the smallest $\alpha$ making
$\alpha \bar{v}_i + (1 - \alpha) \hat{v}_i - c_i \ge \epsilon$ for all $i$. When two agents
satisfy $\hat{v}_i = c_i$ with distinct $\bar{v}_i - c_i$, the minimum fails for the smaller
margin, whereas the maximum succeeds. -/
theorem avoiding_unboundedness_min_counterexample :
    ∃ (c vhat vbar : Fin 2 → ℝ) (ε : ℝ),
      0 < ε ∧ (∀ i, c i + ε ≤ vbar i) ∧ (∀ i, vhat i = c i) ∧
      let αmin := min (ε / (vbar 0 - c 0)) (ε / (vbar 1 - c 1))
      let αmax := max (ε / (vbar 0 - c 0)) (ε / (vbar 1 - c 1))
      (∃ i, αmin * vbar i + (1 - αmin) * vhat i - c i < ε) ∧
      (∀ i, ε ≤ αmax * vbar i + (1 - αmax) * vhat i - c i) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, ![2, 1], 1 / 2, by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun _ ↦ rfl, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    norm_num
  · intro i
    fin_cases i <;> norm_num

end CuttingPlaneBasics

/-! ### Semi-infinite LP (`eq.silp`, `main.tex:740-746`) equivalence with *1LAD* -/

section SILP

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `M.cpObj x` equals `logObj M.disagreement (M.agentUtility x)`. -/
theorem OneSidedLinearAD.cpObj_eq_logObj (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    M.cpObj x = logObj M.disagreement (M.agentUtility x) := by
  rw [OneSidedLinearAD.cpObj_apply, logObj_apply]

/-- Feasibility predicate for the semi-infinite linear program (`eq.silp`, `main.tex:740-746`):
$x \in \mathcal{X}$ and $\eta \le f(\hat{v}) + \nabla f(\hat{v})^\top (v(x) - \hat{v})$ for all
$\hat{v}$ with $\hat{v}_i > c_i$. -/
def IsSILPFeasible (M : OneSidedLinearAD A) (x : Matrix A A ℝ) (η : ℝ) : Prop :=
  IsFractionalPerfectMatching x ∧
    ∀ vhat : A → ℝ, (∀ i, M.disagreement i < vhat i) →
      η ≤ tangentCut M.disagreement vhat (M.agentUtility x)

/-- An allocation $x \in \mathcal{X}$ admits a feasible $\eta$ in SILP (`eq.silp`) if and only if
$x$ is strictly feasible for *1LAD* ($v_i(x) > c_i$ for all $i$). -/
theorem silp_feasible_iff (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    (∃ η : ℝ, IsSILPFeasible M x η) ↔ M.IsStrictlyFeasible x := by
  rw [OneSidedLinearAD.isStrictlyFeasible_iff]
  constructor
  · rintro ⟨η, hx_ds, hcuts⟩
    refine ⟨hx_ds, fun i₀ ↦ ?_⟩
    by_contra hle
    push Not at hle
    -- Push `vhat i₀ → c i₀⁺` while keeping other coordinates at `c j + 1`.
    let S_other : ℝ := ∑ j ∈ Finset.univ.erase i₀, (M.agentUtility x j - M.disagreement j)
    let K : ℝ := η + (Fintype.card A : ℝ) - S_other
    let δ : ℝ := Real.exp (K - 1)
    have hδ_pos : 0 < δ := Real.exp_pos _
    let vhat : A → ℝ := fun j ↦ if j = i₀ then M.disagreement j + δ else M.disagreement j + 1
    have hvhat : ∀ j, M.disagreement j < vhat j := fun j ↦ by
      dsimp only [vhat]; split_ifs <;> linarith
    have hcut := hcuts vhat hvhat
    rw [tangentCut_eq hvhat] at hcut
    have hlog_vhat : logObj M.disagreement vhat = K - 1 := by
      unfold logObj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : Real.log (vhat i₀ - M.disagreement i₀) = K - 1 := by
        simp [vhat, δ]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, Real.log (vhat j - M.disagreement j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [vhat, hne]
      linarith
    have hsum_ratio : ∑ j : A, (M.agentUtility x j - M.disagreement j) /
        (vhat j - M.disagreement j) ≤ S_other := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : (M.agentUtility x i₀ - M.disagreement i₀) / (vhat i₀ - M.disagreement i₀) ≤ 0 := by
        have hsub : vhat i₀ - M.disagreement i₀ = δ := by simp [vhat]
        rw [hsub]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt hδ_pos)
      have hrest : ∑ j ∈ Finset.univ.erase i₀,
          (M.agentUtility x j - M.disagreement j) / (vhat j - M.disagreement j) = S_other := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [vhat, hne]
      linarith
    rw [hlog_vhat] at hcut
    dsimp only [K] at hcut
    linarith
  · rintro ⟨hx_ds, hstr⟩
    refine ⟨M.cpObj x, hx_ds, fun vhat hvhat ↦ ?_⟩
    rw [M.cpObj_eq_logObj]
    exact logObj_le_tangentCut hvhat hstr

/-- **Exact SILP equivalence (`eq.silp`, `main.tex:739-747`)**: for any strictly feasible $x$,
`IsSILPFeasible M x η ↔ η ≤ M.cpObj x`; hence maximizing $\eta$ in (`eq.silp`) has the exact
same optimal value and optimal allocations as *1LAD* (`eq.CP-LAD`). -/
theorem silp_eq_oneLAD (M : OneSidedLinearAD A) {x : Matrix A A ℝ}
    (hx : M.IsStrictlyFeasible x) (η : ℝ) :
    IsSILPFeasible M x η ↔ η ≤ M.cpObj x := by
  have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M x).mp hx
  constructor
  · intro hfeas
    have hself := hfeas.2 (M.agentUtility x) hx'.2
    have hdiag : tangentCut M.disagreement (M.agentUtility x) (M.agentUtility x) = M.cpObj x := by
      simp [tangentCut, logObj, OneSidedLinearAD.cpObj_apply]
    linarith
  · intro hle
    refine ⟨hx'.1, fun vhat hvhat ↦ le_trans hle ?_⟩
    rw [M.cpObj_eq_logObj]
    exact logObj_le_tangentCut hvhat hx'.2

end SILP

/-! ### Central LP (`eq.central_silp`), Algorithm 1, and Formalization-Note Counterexamples -/

section CentralLPAndCounterexamples

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Feasibility predicate for the central cutting-plane LP (`eq.central_silp`,
`main.tex:750-757`) over a domain $D \subseteq \mathcal{X}$:
$x \in D$, $\eta \ge \underline{f} + \sigma$, and
$\eta \le f(\hat{v}) + \nabla f(\hat{v})^\top (v(x) - \hat{v}) -
\sigma \|(1, \nabla f(\hat{v}))\|_2$ for every $\hat{v} \in \hat{\mathcal{N}}$. -/
def IsCentralLPFeasible (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (cuts : Finset (A → ℝ)) (fLB : ℝ) (x : Matrix A A ℝ) (η σ : ℝ) : Prop :=
  x ∈ D ∧
  fLB + σ ≤ η ∧
  ∀ vhat ∈ cuts,
    η ≤ tangentCut M.disagreement vhat (M.agentUtility x) - σ * cutNormalNorm M.disagreement vhat

/-- Characterization of `IsCentralLPFeasible`. -/
theorem isCentralLPFeasible_iff (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (cuts : Finset (A → ℝ)) (fLB : ℝ) (x : Matrix A A ℝ) (η σ : ℝ) :
    IsCentralLPFeasible M D cuts fLB x η σ ↔
      x ∈ D ∧ fLB + σ ≤ η ∧
      ∀ vhat ∈ cuts,
        η ≤ tangentCut M.disagreement vhat (M.agentUtility x) -
          σ * cutNormalNorm M.disagreement vhat := by
  rfl

/-- Optimality predicate for a solution `(x, η, σ)` of (`eq.central_silp`). -/
def IsCentralLPOptimal (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (cuts : Finset (A → ℝ)) (fLB : ℝ) (x : Matrix A A ℝ) (η σ : ℝ) : Prop :=
  IsCentralLPFeasible M D cuts fLB x η σ ∧
  ∀ x' η' σ', IsCentralLPFeasible M D cuts fLB x' η' σ' → σ' ≤ σ

/-- Characterization of `IsCentralLPOptimal`. -/
theorem isCentralLPOptimal_iff (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (cuts : Finset (A → ℝ)) (fLB : ℝ) (x : Matrix A A ℝ) (η σ : ℝ) :
    IsCentralLPOptimal M D cuts fLB x η σ ↔
      IsCentralLPFeasible M D cuts fLB x η σ ∧
      ∀ x' η' σ', IsCentralLPFeasible M D cuts fLB x' η' σ' → σ' ≤ σ := by
  rfl

/-- **Formalization note counterexample 1 (`main.tex:763-790`)**: on the feasible *1LF*/*1LAD*
instance $n = 2$, $u = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$, $c = 0$, starting from
the strictly feasible initial point $x^{(0)} = \begin{pmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{pmatrix}$
($v^{(0)} = (1/4, 3/4) > 0$), **every** optimal solution $(x^{(1)}, \eta^{(1)}, \sigma^{(1)})$
of the unmodified central LP (`eq.central_silp` over $D = \mathcal{X}$) satisfies
$v^{(1)}_1 = 0 = c_1$, exiting the domain $\mathcal{N} = \{v \mid v > c\}$ at iteration $t = 1$. -/
theorem ccp_unmodified_exits_domain_counterexample :
    ∃ (M : OneSidedLinearAD (Fin 2)) (x₀ : Matrix (Fin 2) (Fin 2) ℝ),
      M.disagreement = 0 ∧ M.IsStrictlyFeasible x₀ ∧
      ∀ x₁ η₁ σ₁,
        IsCentralLPOptimal M (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ))
          {M.agentUtility x₀} (M.cpObj x₀) x₁ η₁ σ₁ →
        M.agentUtility x₁ 1 = M.disagreement 1 ∧ ¬ M.IsStrictlyFeasible x₁ := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let mkX (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then t else 1 - t
  have hmkX_ds : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsFractionalPerfectMatching (mkX t) := by
    intro t ht0 ht1
    rw [isFractionalPerfectMatching_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [mkX] <;> linarith
    · fin_cases i <;> simp [mkX, Fin.sum_univ_two]
    · fin_cases j <;> simp [mkX, Fin.sum_univ_two]
  have hu_val : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      (∑ j : Fin 2, u 0 j * x 0 j) = x 0 0 ∧
      (∑ j : Fin 2, u 1 j * x 1 j) = 1 - x 0 0 := by
    intro x hx
    have hc0 : x 0 0 + x 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using sum_col_of_mem_doublyStochastic hx 0
    constructor
    · simp [u]
    · simp only [u, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_mul,
        Fin.reduceEq, zero_mul, add_zero]
      linarith
  let x₀ := mkX (1 / 4)
  have hx₀_ds : IsFractionalPerfectMatching x₀ := hmkX_ds (1 / 4) (by norm_num) (by norm_num)
  let M : OneSidedLinearAD (Fin 2) := OneSidedLinearAD.ofLinearFisher u
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u])
    ⟨x₀, hx₀_ds, fun i ↦ by
      have h := hu_val x₀ hx₀_ds
      fin_cases i
      · change 0 < ∑ j : Fin 2, u 0 j * x₀ 0 j; rw [h.1]; simp [x₀, mkX]
      · change 0 < ∑ j : Fin 2, u 1 j * x₀ 1 j; rw [h.2]; simp [x₀, mkX]; norm_num⟩
  have hM_c : ∀ i : Fin 2, M.disagreement i = 0 := fun i ↦ by
    have := OneSidedLinearAD.ofLinearFisher_disagreement u
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u])
      ⟨x₀, hx₀_ds, fun i ↦ by
        have h := hu_val x₀ hx₀_ds
        fin_cases i
        · change 0 < ∑ j : Fin 2, u 0 j * x₀ 0 j; rw [h.1]; simp [x₀, mkX]
        · change 0 < ∑ j : Fin 2, u 1 j * x₀ 1 j; rw [h.2]; simp [x₀, mkX]; norm_num⟩
    exact congr_fun this i
  have hM_u : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, ∀ i : Fin 2,
      M.agentUtility x i = ∑ j : Fin 2, u i j * x i j := fun x i ↦ by
    rw [OneSidedLinearAD.agentUtility_apply]
    simp only [M, OneSidedLinearAD.ofLinearFisher_u]
  have hx₀_feas : M.IsStrictlyFeasible x₀ := by
    rw [OneSidedLinearAD.isStrictlyFeasible_iff]
    refine ⟨hx₀_ds, fun i ↦ ?_⟩
    rw [hM_c, hM_u]
    have h := hu_val x₀ hx₀_ds
    fin_cases i
    · change 0 < ∑ j : Fin 2, u 0 j * x₀ 0 j; rw [h.1]; simp [x₀, mkX]
    · change 0 < ∑ j : Fin 2, u 1 j * x₀ 1 j; rw [h.2]; simp [x₀, mkX]; norm_num
  refine ⟨M, x₀, funext hM_c, hx₀_feas, ?_⟩
  intro x₁ η₁ σ₁ hopt
  have hds₁ : IsFractionalPerfectMatching x₁ := hopt.1.1
  have hv₀ : M.agentUtility x₀ 0 = 1 / 4 ∧ M.agentUtility x₀ 1 = 3 / 4 := by
    have h := hu_val x₀ hx₀_ds
    exact ⟨by rw [hM_u, h.1]; simp [x₀, mkX], by rw [hM_u, h.2]; simp [x₀, mkX]; norm_num⟩
  have hcut_val : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      tangentCut M.disagreement (M.agentUtility x₀) (M.agentUtility x) =
        M.cpObj x₀ + (8 / 3 : ℝ) * (x 0 0 - 1 / 4) := by
    intro x hx
    have hv := hu_val x hx
    have hvx0 : M.agentUtility x 0 = x 0 0 := by rw [hM_u, hv.1]
    have hvx1 : M.agentUtility x 1 = 1 - x 0 0 := by rw [hM_u, hv.2]
    rw [tangentCut_apply, ← M.cpObj_eq_logObj]
    simp only [Fin.sum_univ_two, logGrad_apply, hM_c, sub_zero, hv₀.1, hv₀.2, hvx0, hvx1]
    ring
  -- Compute the feasible `σ` at `x_top = mkX 1` (`x 0 0 = 1`).
  set N₀ := cutNormalNorm M.disagreement (M.agentUtility x₀)
  have hN₀_pos : 0 < 1 + N₀ := by
    linarith [one_le_cutNormalNorm M.disagreement (M.agentUtility x₀)]
  let xtop := mkX 1
  have hxtop_ds : IsFractionalPerfectMatching xtop := hmkX_ds 1 zero_le_one le_rfl
  let σtop : ℝ := (2 : ℝ) / (1 + N₀)
  let ηtop : ℝ := M.cpObj x₀ + σtop
  have htop_feas : IsCentralLPFeasible M
      (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ))
      {M.agentUtility x₀} (M.cpObj x₀) xtop ηtop σtop := by
    refine ⟨hxtop_ds, le_rfl, fun vhat hvhat ↦ ?_⟩
    rw [Finset.mem_singleton] at hvhat
    subst hvhat
    rw [hcut_val xtop hxtop_ds]
    have hxtop00 : xtop 0 0 = 1 := by simp [xtop, mkX]
    rw [hxtop00]
    have hmul : σtop * (1 + N₀) = 2 := div_mul_cancel₀ 2 (ne_of_gt hN₀_pos)
    dsimp only [ηtop, N₀] at hmul ⊢
    linarith
  have hσ_ge : σtop ≤ σ₁ := hopt.2 xtop ηtop σtop htop_feas
  have hcut₁ := hopt.1.2.2 (M.agentUtility x₀) (Finset.mem_singleton_self _)
  rw [hcut_val x₁ hds₁] at hcut₁
  have hineq : σ₁ * (1 + N₀) ≤ (8 / 3 : ℝ) * (x₁ 0 0 - 1 / 4) := by
    have hlb := hopt.1.2.1
    dsimp only [N₀] at hcut₁ ⊢
    linarith
  have htop_mul : (2 : ℝ) ≤ σ₁ * (1 + N₀) := by
    have h1 : σtop * (1 + N₀) = 2 := div_mul_cancel₀ 2 (ne_of_gt hN₀_pos)
    nlinarith
  have hx₁_ge : 1 ≤ x₁ 0 0 := by linarith
  have hx₁_le : x₁ 0 0 ≤ 1 := le_one_of_mem_doublyStochastic hds₁
  have hx₁_eq : x₁ 0 0 = 1 := le_antisymm hx₁_le hx₁_ge
  have hv₁1 : M.agentUtility x₁ 1 = 0 := by rw [hM_u, (hu_val x₁ hds₁).2, hx₁_eq]; ring
  refine ⟨by rw [hv₁1, hM_c], fun hsf ↦ ?_⟩
  have hlt := ((OneSidedLinearAD.isStrictlyFeasible_iff M x₁).mp hsf).2 1
  rw [hv₁1, hM_c] at hlt
  linarith

/-- **Formalization note counterexample 2 (`main.tex:768`)**: on the feasible *1LF*/*1LAD*
instance $n = 2$, $u_{ij} = 1$ for all $i, j$, $c = 0$, the optimal utility vector $v^* = (1, 1)$
is unique, yet the optimal allocation $x^* \in \mathcal{X}$ is **not** unique (both the identity
matching and the swap matching achieve `nashSolution M.toNashGame`). -/
theorem oneLAD_nonunique_allocation_counterexample :
    ∃ (M : OneSidedLinearAD (Fin 2)) (x₁ x₂ : Matrix (Fin 2) (Fin 2) ℝ),
      x₁ ≠ x₂ ∧
      M.IsStrictlyFeasible x₁ ∧ M.agentUtility x₁ = nashSolution M.toNashGame ∧
      M.IsStrictlyFeasible x₂ ∧ M.agentUtility x₂ = nashSolution M.toNashGame := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have h1_ds : IsFractionalPerfectMatching (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    OneMemClass.one_mem _
  let x₂ : Matrix (Fin 2) (Fin 2) ℝ := (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ
  have h2_ds : IsFractionalPerfectMatching x₂ := permMatrix_mem_doublyStochastic
  have hconst : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      ∀ i : Fin 2, ∑ j : Fin 2, u i j * x i j = 1 := fun x hx i ↦ by
    simpa [u] using sum_row_of_mem_doublyStochastic hx i
  have hu_nn : ∀ i j : Fin 2, 0 ≤ u i j := fun _ _ ↦ by
    dsimp [u]; exact zero_le_one
  let M : OneSidedLinearAD (Fin 2) := OneSidedLinearAD.ofLinearFisher u hu_nn
    ⟨1, h1_ds, fun i ↦ by rw [hconst 1 h1_ds i]; exact zero_lt_one⟩
  have hM_c : ∀ i : Fin 2, M.disagreement i = 0 := fun i ↦
    congr_fun (OneSidedLinearAD.ofLinearFisher_disagreement u hu_nn _) i
  have hM_u : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, ∀ i : Fin 2,
      M.agentUtility x i = ∑ j : Fin 2, u i j * x i j := fun x i ↦ by
    rw [OneSidedLinearAD.agentUtility_apply]
    simp only [M, OneSidedLinearAD.ofLinearFisher_u]
  have hx1_feas : M.IsStrictlyFeasible 1 := by
    rw [OneSidedLinearAD.isStrictlyFeasible_iff]
    refine ⟨h1_ds, fun i ↦ ?_⟩
    rw [hM_c, hM_u, hconst 1 h1_ds i]
    exact zero_lt_one
  have hx2_feas : M.IsStrictlyFeasible x₂ := by
    rw [OneSidedLinearAD.isStrictlyFeasible_iff]
    refine ⟨h2_ds, fun i ↦ ?_⟩
    rw [hM_c, hM_u, hconst x₂ h2_ds i]
    exact zero_lt_one
  have hopt_any : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, M.IsStrictlyFeasible x →
      M.agentUtility x = nashSolution M.toNashGame := by
    intro x hx
    rw [M.eq_nashSolution_iff_isMaxOn_cp hx]
    intro y hy
    change M.cpObj y ≤ M.cpObj x
    have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M x).mp hx
    have hy' := (OneSidedLinearAD.isStrictlyFeasible_iff M y).mp hy
    rw [OneSidedLinearAD.cpObj_apply, OneSidedLinearAD.cpObj_apply]
    simp only [hM_u, hM_c, sub_zero, hconst y hy'.1, hconst x hx'.1, le_rfl]
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ x₂ := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [x₂, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] at h00
  exact ⟨M, 1, x₂, hne, hx1_feas, hopt_any 1 hx1_feas, hx2_feas, hopt_any x₂ hx2_feas⟩

end CentralLPAndCounterexamples

/-! ### Safeguarded Subdomain and Algorithm 1 (`pseudo-code-cutting-plane`) -/

section Algorithm1

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Explicit safeguarded compact convex subdomain
$\mathcal{S}_\delta = \{x \in \mathcal{X} \mid \forall i,\, c_i + \delta \le u_i(x)\}$. -/
def OneSidedLinearAD.safeguardedDomain (M : OneSidedLinearAD A) (δ : ℝ) :
    Set (Matrix A A ℝ) :=
  {x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) |
    ∀ i, M.disagreement i + δ ≤ M.agentUtility x i}

/-- Characterization of membership in `M.safeguardedDomain δ`. -/
theorem OneSidedLinearAD.mem_safeguardedDomain_iff (M : OneSidedLinearAD A) (δ : ℝ)
    (x : Matrix A A ℝ) :
    x ∈ M.safeguardedDomain δ ↔
      IsFractionalPerfectMatching x ∧ ∀ i, M.disagreement i + δ ≤ M.agentUtility x i := by
  rfl

/-- `M.safeguardedDomain δ` is compact. -/
theorem OneSidedLinearAD.isCompact_safeguardedDomain (M : OneSidedLinearAD A) (δ : ℝ) :
    IsCompact (M.safeguardedDomain δ) := by
  have hclosed : IsClosed {x : Matrix A A ℝ | ∀ i, M.disagreement i + δ ≤ M.agentUtility x i} := by
    have : {x : Matrix A A ℝ | ∀ i, M.disagreement i + δ ≤ M.agentUtility x i} =
        ⋂ i : A, {x : Matrix A A ℝ | M.disagreement i + δ ≤ M.agentUtility x i} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      ((continuous_apply i).comp M.continuous_agentUtility)
  exact isCompact_doublyStochastic.inter_right hclosed

/-- `M.safeguardedDomain δ` is convex. -/
theorem OneSidedLinearAD.convex_safeguardedDomain (M : OneSidedLinearAD A) (δ : ℝ) :
    Convex ℝ (M.safeguardedDomain δ) := by
  change Convex ℝ ((doublyStochastic ℝ A : Set (Matrix A A ℝ)) ∩
    {x | ∀ i, M.disagreement i + δ ≤ M.agentUtility x i})
  refine convex_doublyStochastic.inter ?_
  intro x hx y hy a b ha hb hab i
  have hlin : a * M.agentUtility x i + b * M.agentUtility y i =
      M.agentUtility (a • x + b • y) i := by
    simp only [OneSidedLinearAD.agentUtility_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    M.disagreement i + δ = (a + b) * (M.disagreement i + δ) := by rw [hab, one_mul]
    _ = a * (M.disagreement i + δ) + b * (M.disagreement i + δ) := add_mul a b _
    _ ≤ a * M.agentUtility x i + b * M.agentUtility y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = M.agentUtility (a • x + b • y) i := hlin

/-- Uniform upper bound $B_M = 1 + \sum_{i,j} u_{ij}$ on $u_i(x) - c_i$ over all
$x \in \mathcal{X}$. -/
def OneSidedLinearAD.utilityBound (M : OneSidedLinearAD A) : ℝ :=
  1 + ∑ i : A, ∑ j : A, M.u i j

/-- `1 ≤ M.utilityBound`. -/
theorem OneSidedLinearAD.one_le_utilityBound (M : OneSidedLinearAD A) : 1 ≤ M.utilityBound := by
  unfold utilityBound
  have hnn : 0 ≤ ∑ i : A, ∑ j : A, M.u i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ M.u_nonneg i j
  linarith

/-- For every $x \in \mathcal{X}$ and every agent $i$,
$u_i(x) - c_i \le M.\mathrm{utilityBound}$. -/
theorem OneSidedLinearAD.utility_sub_le_utilityBound (M : OneSidedLinearAD A)
    {x : Matrix A A ℝ} (hx : IsFractionalPerfectMatching x) (i : A) :
    M.agentUtility x i - M.disagreement i ≤ M.utilityBound := by
  have hu_le : M.agentUtility x i ≤ ∑ j : A, M.u i j := by
    rw [OneSidedLinearAD.agentUtility_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      M.u i j * x i j ≤ M.u i j * 1 :=
        mul_le_mul_of_nonneg_left (le_one_of_mem_doublyStochastic hx) (M.u_nonneg i j)
      _ = M.u i j := mul_one _
  have hsum_le : ∑ j : A, M.u i j ≤ ∑ i' : A, ∑ j : A, M.u i' j :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ M.u_nonneg i' j)
      (Finset.mem_univ i)
  have hc_nn : 0 ≤ M.disagreement i := M.disagreement_nonneg i
  unfold utilityBound
  linarith

/-- Explicit positive margin $\delta(x_0) = \exp(f(x_0) - (|A| - 1)\log B_M) > 0$ such that
every allocation $x \in \mathcal{X}$ with $f(x) \ge f(x_0)$ (including $x_0$ and every optimal
allocation $x^*$) belongs to `M.safeguardedDomain δ`. -/
noncomputable def OneSidedLinearAD.superlevelMargin (M : OneSidedLinearAD A)
    (x₀ : Matrix A A ℝ) : ℝ :=
  Real.exp (M.cpObj x₀ - ((Fintype.card A : ℝ) - 1) * Real.log M.utilityBound)

/-- `0 < M.superlevelMargin x₀`. -/
theorem OneSidedLinearAD.superlevelMargin_pos (M : OneSidedLinearAD A) (x₀ : Matrix A A ℝ) :
    0 < M.superlevelMargin x₀ :=
  Real.exp_pos _

/-- Every strictly feasible allocation $x$ with `M.cpObj x₀ ≤ M.cpObj x` lies in
`M.safeguardedDomain (M.superlevelMargin x₀)`. -/
theorem OneSidedLinearAD.mem_safeguardedDomain_of_cpObj_le (M : OneSidedLinearAD A)
    {x₀ x : Matrix A A ℝ} (hx : M.IsStrictlyFeasible x) (hge : M.cpObj x₀ ≤ M.cpObj x) :
    x ∈ M.safeguardedDomain (M.superlevelMargin x₀) := by
  have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M x).mp hx
  refine ⟨hx'.1, fun i ↦ ?_⟩
  have hlog_le : ∀ j : A, Real.log (M.agentUtility x j - M.disagreement j) ≤
      Real.log M.utilityBound := fun j ↦
    Real.log_le_log (sub_pos.mpr (hx'.2 j)) (M.utility_sub_le_utilityBound hx'.1 j)
  have hrest : ∑ j ∈ Finset.univ.erase i, Real.log (M.agentUtility x j - M.disagreement j) ≤
      ((Fintype.card A : ℝ) - 1) * Real.log M.utilityBound := by
    calc
      ∑ j ∈ Finset.univ.erase i, Real.log (M.agentUtility x j - M.disagreement j) ≤
          ∑ _j ∈ Finset.univ.erase i, Real.log M.utilityBound :=
        Finset.sum_le_sum fun j _ ↦ hlog_le j
      _ = ((Finset.univ.erase i).card : ℝ) * Real.log M.utilityBound := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((Fintype.card A : ℝ) - 1) * Real.log M.utilityBound := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card A := Finset.one_le_card.mpr ⟨i, Finset.mem_univ i⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
  have hsplit : M.cpObj x =
      Real.log (M.agentUtility x i - M.disagreement i) +
      ∑ j ∈ Finset.univ.erase i, Real.log (M.agentUtility x j - M.disagreement j) := by
    rw [OneSidedLinearAD.cpObj_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hlog_i : M.cpObj x₀ - ((Fintype.card A : ℝ) - 1) * Real.log M.utilityBound ≤
      Real.log (M.agentUtility x i - M.disagreement i) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_i
  rw [Real.exp_log (sub_pos.mpr (hx'.2 i))] at hexp
  unfold superlevelMargin
  linarith

/-- Incumbent lower bound $\underline{f}_t = \max_{0 \le k < t} f(x^{(k)})$ at iteration $t \ge 1$
of Algorithm 1 (`pseudo-code-cutting-plane`, `main.tex:779-785`). -/
noncomputable def ccpLowerBound (M : OneSidedLinearAD A) (xSeq : ℕ → Matrix A A ℝ)
    (t : ℕ) (ht : 0 < t) : ℝ :=
  (Finset.range t).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt ht))
    fun k ↦ M.cpObj (xSeq k)

/-- Formula for `ccpLowerBound`. -/
theorem ccpLowerBound_apply (M : OneSidedLinearAD A) (xSeq : ℕ → Matrix A A ℝ)
    (t : ℕ) (ht : 0 < t) :
    ccpLowerBound M xSeq t ht =
      (Finset.range t).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt ht))
        fun k ↦ M.cpObj (xSeq k) := by
  rfl

/-- Cut set $\hat{\mathcal{N}}_t = \{v(x^{(0)}), \dots, v(x^{(t-1)})\}$ at iteration $t$ of
Algorithm 1 (`pseudo-code-cutting-plane`, `main.tex:779-783`). -/
noncomputable def ccpCutSet (M : OneSidedLinearAD A) (xSeq : ℕ → Matrix A A ℝ) (t : ℕ) :
    Finset (A → ℝ) :=
  (Finset.range t).image fun k ↦ M.agentUtility (xSeq k)

/-- Membership characterization for `ccpCutSet`. -/
theorem mem_ccpCutSet_iff (M : OneSidedLinearAD A) (xSeq : ℕ → Matrix A A ℝ) (t : ℕ)
    (v : A → ℝ) :
    v ∈ ccpCutSet M xSeq t ↔ ∃ k < t, M.agentUtility (xSeq k) = v := by
  simp [ccpCutSet]

/-- **Algorithm 1 (`pseudo-code-cutting-plane`, `main.tex:775-790`)**: execution trace on a
compact convex domain $D \subseteq \mathcal{X}$ starting at $x^{(0)} \in D$, solving
(`eq.central_silp`) at each step $t \ge 1$. -/
def IsCCPRun (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (xSeq : ℕ → Matrix A A ℝ) (ηSeq σSeq : ℕ → ℝ) : Prop :=
  xSeq 0 ∈ D ∧
  ∀ (t : ℕ) (ht : 0 < t),
    IsCentralLPOptimal M D (ccpCutSet M xSeq t) (ccpLowerBound M xSeq t ht)
      (xSeq t) (ηSeq t) (σSeq t)

/-- Characterization of `IsCCPRun`. -/
theorem isCCPRun_iff (M : OneSidedLinearAD A) (D : Set (Matrix A A ℝ))
    (xSeq : ℕ → Matrix A A ℝ) (ηSeq σSeq : ℕ → ℝ) :
    IsCCPRun M D xSeq ηSeq σSeq ↔
      xSeq 0 ∈ D ∧
      ∀ (t : ℕ) (ht : 0 < t),
        IsCentralLPOptimal M D (ccpCutSet M xSeq t) (ccpLowerBound M xSeq t ht)
          (xSeq t) (ηSeq t) (σSeq t) := by
  rfl

/-- Existence of a maximizer for a single central cutting-plane LP step (`eq.central_silp`) on
any compact nonempty domain $D$. -/
theorem exists_centralLPOptimal (M : OneSidedLinearAD A) {D : Set (Matrix A A ℝ)}
    (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {cuts : Finset (A → ℝ)} (hcuts_ne : cuts.Nonempty) (fLB : ℝ) :
    ∃ x η σ, IsCentralLPOptimal M D cuts fLB x η σ := by
  let g : Matrix A A ℝ → ℝ := fun x ↦
    cuts.inf' hcuts_ne fun vhat ↦
      (tangentCut M.disagreement vhat (M.agentUtility x) - fLB) /
        (1 + cutNormalNorm M.disagreement vhat)
  have hg_cont : Continuous g := by
    refine Continuous.finset_inf'_apply hcuts_ne fun vhat _ ↦ ?_
    have htan : Continuous (fun x : Matrix A A ℝ ↦
        tangentCut M.disagreement vhat (M.agentUtility x)) :=
      continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (((continuous_apply i).comp M.continuous_agentUtility).sub
          continuous_const))
    exact (htan.sub continuous_const).div_const _
  rcases hD_comp.exists_isMaxOn hD_ne hg_cont.continuousOn with ⟨xopt, hxopt_D, hxopt_max⟩
  refine ⟨xopt, fLB + g xopt, g xopt, ⟨hxopt_D, le_rfl, fun vhat hvhat ↦ ?_⟩, ?_⟩
  · have hle : g xopt ≤ (tangentCut M.disagreement vhat (M.agentUtility xopt) - fLB) /
        (1 + cutNormalNorm M.disagreement vhat) := Finset.inf'_le _ hvhat
    have hpos : 0 < 1 + cutNormalNorm M.disagreement vhat := by
      linarith [one_le_cutNormalNorm M.disagreement vhat]
    have hmul := (le_div_iff₀ hpos).mp hle
    linarith
  · intro x' η' σ' hfeas
    have hle_g : σ' ≤ g x' := by
      refine Finset.le_inf' hcuts_ne _ fun vhat hvhat ↦ ?_
      have hpos : 0 < 1 + cutNormalNorm M.disagreement vhat := by
        linarith [one_le_cutNormalNorm M.disagreement vhat]
      rw [le_div_iff₀ hpos]
      have h1 := hfeas.2.1
      have h2 := hfeas.2.2 vhat hvhat
      linarith
    exact le_trans hle_g (hxopt_max hfeas.1)

/-- Constructive existence of an infinite Algorithm 1 run (`IsCCPRun`) from any initial point
`x₀ ∈ D` on any compact domain `D`. -/
theorem exists_ccpRun (M : OneSidedLinearAD A) {D : Set (Matrix A A ℝ)}
    (hD_comp : IsCompact D) {x₀ : Matrix A A ℝ} (hx₀ : x₀ ∈ D) :
    ∃ xSeq ηSeq σSeq, xSeq 0 = x₀ ∧ IsCCPRun M D xSeq ηSeq σSeq := by
  let S := Matrix A A ℝ × ℝ × ℝ
  let step : ∀ (t : ℕ), (Fin (t + 1) → S) → S := fun t pref ↦
    let cuts : Finset (A → ℝ) := (Finset.univ : Finset (Fin (t + 1))).image
      fun k ↦ M.agentUtility (pref k).1
    let fLB : ℝ := (Finset.univ : Finset (Fin (t + 1))).sup' Finset.univ_nonempty
      fun k ↦ M.cpObj (pref k).1
    have hne : cuts.Nonempty := Finset.univ_nonempty.image _
    have hex := exists_centralLPOptimal M hD_comp ⟨x₀, hx₀⟩ hne fLB
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))
  let build : ∀ (n : ℕ), Fin (n + 1) → S :=
    Nat.rec (fun _ ↦ (x₀, 0, 0)) fun n prev ↦
      Fin.snoc (α := fun _ ↦ S) prev (step n prev)
  have hbuild_agree : ∀ (m n : ℕ) (h : m ≤ n) (i : Fin (m + 1)),
      build n (Fin.castLE (Nat.succ_le_succ h) i) = build m i := by
    intro m n h
    induction n with
    | zero =>
      intro i
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
    | succ n ih =>
      intro i
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rfl
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hcast : Fin.castLE (Nat.succ_le_succ h) i =
            (Fin.castLE (Nat.succ_le_succ hle) i).castSucc := by ext; rfl
        rw [hcast]
        change Fin.snoc (α := fun _ ↦ S) (build n) (step n (build n))
          (Fin.castLE (Nat.succ_le_succ hle) i).castSucc = build m i
        rw [Fin.snoc_castSucc]
        exact ih hle i
  let seq : ℕ → S := fun n ↦ build n (Fin.last n)
  have hseq_eq : ∀ (n : ℕ) (k : Fin (n + 1)), build n k = seq k.val := by
    intro n k
    have hle : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    have h1 := hbuild_agree k.val n hle (Fin.last k.val)
    have hcast : Fin.castLE (Nat.succ_le_succ hle) (Fin.last k.val) = k := by ext; simp
    rw [hcast] at h1
    exact h1
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, rfl, hx₀, ?_⟩
  intro t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hcuts_eq : ccpCutSet M (fun n ↦ (seq n).1) (m + 1) =
      (Finset.univ : Finset (Fin (m + 1))).image fun k ↦ M.agentUtility (build m k).1 := by
    ext v
    simp only [ccpCutSet, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, by rw [hseq_eq m ⟨k, hk⟩]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val, k.isLt, by rw [hseq_eq m k]⟩
  have hfLB_eq : ccpLowerBound M (fun n ↦ (seq n).1) (m + 1) ht =
      (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
        fun k ↦ M.cpObj (build m k).1 := by
    unfold ccpLowerBound
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have := Finset.le_sup' (f := fun j : Fin (m + 1) ↦ M.cpObj (build m j).1)
        (Finset.mem_univ (⟨k, hk⟩ : Fin (m + 1)))
      rwa [hseq_eq m ⟨k, hk⟩] at this
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      have := Finset.le_sup' (s := Finset.range (m + 1)) (f := fun j ↦ M.cpObj (seq j).1)
        (Finset.mem_range.mpr k.isLt)
      rwa [hseq_eq m k]
  rw [hcuts_eq, hfLB_eq]
  have hlast : seq (m + 1) = step m (build m) := by
    change Fin.snoc (α := fun _ ↦ S) (build m) (step m (build m)) (Fin.last (m + 1)) =
      step m (build m)
    exact Fin.snoc_last _ _
  dsimp only
  rw [hlast]
  set cuts := (Finset.univ : Finset (Fin (m + 1))).image fun k ↦ M.agentUtility (build m k).1
  set fLB := (Finset.univ : Finset (Fin (m + 1))).sup' Finset.univ_nonempty
    fun k ↦ M.cpObj (build m k).1
  have hne : cuts.Nonempty := Finset.univ_nonempty.image _
  exact Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_centralLPOptimal M hD_comp ⟨x₀, hx₀⟩ hne fLB)))

end Algorithm1

/-! ### Strong Concavity, Lipschitz Gradient, and Euclidean Geometry Lemmas -/

section StrongConcavity

variable {A : Type*} [Fintype A]

/-- Elementary 1D strong concavity of `Real.log` on `(0, B]`:
$\log y \le \log x + (y - x) / x - (y - x)^2 / (2 B^2)$ for $0 < x, y \le B$. -/
theorem log_strongConcave_Ioc {B x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hxB : x ≤ B) (hyB : y ≤ B) :
    Real.log y ≤ Real.log x + (y - x) / x - (y - x) ^ 2 / (2 * B ^ 2) := by
  have hB0 : 0 < B := lt_of_lt_of_le hx0 hxB
  let h : ℝ → ℝ := fun t ↦ Real.log x + (t - x) / x - (t - x) ^ 2 / (2 * B ^ 2) - Real.log t
  have hderiv : ∀ t > 0, HasDerivAt h ((t - x) * ((x * t)⁻¹ - (B ^ 2)⁻¹)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - x) / x) (1 / x) t := by
      simpa using ((hasDerivAt_id t).sub_const x).div_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 / (2 * B ^ 2))
        ((2 * (t - x) ^ 1 * 1) / (2 * B ^ 2)) t := by
      have hp := ((hasDerivAt_id t).sub_const x).pow 2
      exact hp.div_const (2 * B ^ 2)
    have h3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
    have hall := (((hasDerivAt_const t (Real.log x)).add h1).sub h2).sub h3
    convert hall using 1
    have hx_ne : x ≠ 0 := ne_of_gt hx0
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hB_ne : B ≠ 0 := ne_of_gt hB0
    field_simp
    ring
  have hx_val : h x = 0 := by simp [h]
  suffices hge : 0 ≤ h y by dsimp only [h] at hge; linarith
  rcases le_total x y with hxy | hyx
  · have hmono : MonotoneOn h (Set.Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
      · exact fun t ht ↦ (hderiv t (lt_of_lt_of_le hx0 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (lt_trans hx0 ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hx0 ht.1
        rw [(hderiv t ht0).deriv]
        have hxt_le : x * t ≤ B ^ 2 := by
          have htB : t ≤ B := le_trans (le_of_lt ht.2) hyB
          nlinarith
        have hinv : (B ^ 2)⁻¹ ≤ (x * t)⁻¹ :=
          (inv_le_inv₀ (sq_pos_of_pos hB0) (mul_pos hx0 ht0)).mpr hxt_le
        exact mul_nonneg (sub_nonneg.mpr (le_of_lt ht.1)) (sub_nonneg.mpr hinv)
    rw [← hx_val]
    exact hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  · have hanti : AntitoneOn h (Set.Icc y x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc y x) ?_ ?_ ?_
      · exact fun t ht ↦ (hderiv t (lt_of_lt_of_le hy0 ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t (lt_trans hy0 ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht0 : 0 < t := lt_trans hy0 ht.1
        rw [(hderiv t ht0).deriv]
        have hxt_le : x * t ≤ B ^ 2 := by
          have htB : t ≤ B := le_trans (le_of_lt ht.2) hxB
          nlinarith
        have hinv : (B ^ 2)⁻¹ ≤ (x * t)⁻¹ :=
          (inv_le_inv₀ (sq_pos_of_pos hB0) (mul_pos hx0 ht0)).mpr hxt_le
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ht.2)) (sub_nonneg.mpr hinv)
    rw [← hx_val]
    exact hanti (Set.left_mem_Icc.mpr hyx) (Set.right_mem_Icc.mpr hyx) hyx

/-- Multivariate $\mu$-strong concavity of `logObj` on $(c_i, c_i + B]$ with $\mu = 1 / B^2$. -/
theorem logObj_strongConcave {c u v : A → ℝ} {B : ℝ}
    (hu0 : ∀ i, c i < u i) (hv0 : ∀ i, c i < v i)
    (huB : ∀ i, u i - c i ≤ B) (hvB : ∀ i, v i - c i ≤ B) :
    logObj c v ≤ tangentCut c u v - (1 / (2 * B ^ 2)) * l2DistSq v u := by
  unfold tangentCut logObj logGrad l2DistSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := log_strongConcave_Ioc (sub_pos.mpr (hu0 i)) (sub_pos.mpr (hv0 i)) (huB i) (hvB i)
  have hsub : v i - c i - (u i - c i) = v i - u i := by ring
  rw [hsub] at h1
  have hr : (u i - c i)⁻¹ * (v i - u i) = (v i - u i) / (u i - c i) := by ring
  have hq : 1 / (2 * B ^ 2) * (v i - u i) ^ 2 = (v i - u i) ^ 2 / (2 * B ^ 2) := by ring
  linarith

/-- Cauchy–Schwarz inequality for `l2Dist`. -/
theorem sum_mul_le_l2Dist (a b : A → ℝ) :
    ∑ i : A, a i * b i ≤ Real.sqrt (∑ i : A, a i ^ 2) * Real.sqrt (∑ i : A, b i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha : 0 ≤ ∑ i : A, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    ∑ i : A, a i * b i ≤ |∑ i : A, a i * b i| := le_abs_self _
    _ = Real.sqrt ((∑ i : A, a i * b i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i : A, a i ^ 2) * (∑ i : A, b i ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ i : A, a i ^ 2) * Real.sqrt (∑ i : A, b i ^ 2) := Real.sqrt_mul ha _

/-- Lipschitz gradient bound for `logGrad` on $[c_i + \delta, \infty)$ with $L = 1 / \delta^2$. -/
theorem sum_logGrad_sub_mul_le {c u v w : A → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ i, δ ≤ u i - c i) (hv : ∀ i, δ ≤ v i - c i) :
    ∑ i : A, (logGrad c u i - logGrad c v i) * (w i - u i) ≤
      (1 / δ ^ 2) * l2Dist u v * l2Dist w u := by
  have hcs := sum_mul_le_l2Dist (fun i ↦ logGrad c u i - logGrad c v i) (fun i ↦ w i - u i)
  have hsq : ∑ i : A, (logGrad c u i - logGrad c v i) ^ 2 ≤
      (1 / δ ^ 2) ^ 2 * l2DistSq u v := by
    rw [l2DistSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : 0 < u i - c i := lt_of_lt_of_le hδ (hu i)
    have hvi : 0 < v i - c i := lt_of_lt_of_le hδ (hv i)
    have hdiff : logGrad c u i - logGrad c v i =
        (v i - u i) / ((u i - c i) * (v i - c i)) := by
      unfold logGrad
      have h1 : u i - c i ≠ 0 := ne_of_gt hui
      have h2 : v i - c i ≠ 0 := ne_of_gt hvi
      field_simp
      ring
    rw [hdiff, div_pow]
    have hden : δ ^ 4 ≤ ((u i - c i) * (v i - c i)) ^ 2 := by
      have h1 : δ ^ 2 ≤ (u i - c i) * (v i - c i) := by nlinarith [hu i, hv i]
      nlinarith [sq_nonneg δ]
    have hδ4_pos : 0 < δ ^ 4 := pow_pos hδ 4
    calc
      (v i - u i) ^ 2 / ((u i - c i) * (v i - c i)) ^ 2 ≤ (v i - u i) ^ 2 / δ ^ 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) hδ4_pos hden
      _ = (1 / δ ^ 2) ^ 2 * (u i - v i) ^ 2 := by ring
  have hsqrt : Real.sqrt (∑ i : A, (logGrad c u i - logGrad c v i) ^ 2) ≤
      (1 / δ ^ 2) * l2Dist u v := by
    calc
      Real.sqrt (∑ i : A, (logGrad c u i - logGrad c v i) ^ 2) ≤
          Real.sqrt ((1 / δ ^ 2) ^ 2 * l2DistSq u v) := Real.sqrt_le_sqrt hsq
      _ = (1 / δ ^ 2) * l2Dist u v := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), l2Dist]
  have hnn : 0 ≤ l2Dist w u := l2Dist_nonneg w u
  exact le_trans hcs (mul_le_mul_of_nonneg_right hsqrt hnn)

/-- Triangle inequality for `l2Dist`. -/
theorem l2Dist_triangle (u v w : A → ℝ) : l2Dist u w ≤ l2Dist u v + l2Dist v w := by
  have h1 : 0 ≤ l2Dist u v := l2Dist_nonneg u v
  have h2 : 0 ≤ l2Dist v w := l2Dist_nonneg v w
  have hsq : l2DistSq u w ≤ (l2Dist u v + l2Dist v w) ^ 2 := by
    have hexp : l2DistSq u w = l2DistSq u v + l2DistSq v w +
        2 * ∑ i : A, (u i - v i) * (v i - w i) := by
      unfold l2DistSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs : ∑ i : A, (u i - v i) * (v i - w i) ≤ l2Dist u v * l2Dist v w :=
      sum_mul_le_l2Dist (fun i ↦ u i - v i) (fun i ↦ v i - w i)
    have hs1 : l2Dist u v ^ 2 = l2DistSq u v := l2Dist_sq u v
    have hs2 : l2Dist v w ^ 2 = l2DistSq v w := l2Dist_sq v w
    rw [hexp]
    nlinarith [hs1, hs2, hcs]
  calc
    l2Dist u w = Real.sqrt (l2DistSq u w) := rfl
    _ ≤ Real.sqrt ((l2Dist u v + l2Dist v w) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Dist u v + l2Dist v w := Real.sqrt_sq (add_nonneg h1 h2)

/-- Symmetry of `l2Dist`. -/
theorem l2Dist_comm (u v : A → ℝ) : l2Dist u v = l2Dist v u := by
  unfold l2Dist l2DistSq
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end StrongConcavity

end Papers.arxiv_2105_10704
