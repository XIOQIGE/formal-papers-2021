module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin
   Huang, "Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation",
   arXiv:2102.03036 (v1), https://arxiv.org/abs/2102.03036. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import PaperLib.Optimization.PrimalDual.LagrangianRelaxation.ErgodicPrimalRecovery
public import Papers.arxiv_2102_03036.FractionalTransform

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Dual Decomposition and Ergodic Primal Recovery for `(P2)`

Lagrangian dual decomposition of the convex inner problem `(P2)`, Remark 1 JMH revenue, closed-form
dual primalizers `x*` and `y*`, polyhedral Farkas strong duality and dual attainment, projected dual
subgradient convergence, Theorem 2 (`s^ν`-weighted ergodic primal recovery, repaired statement and
`K = 2, N = 2` non-uniqueness oscillation counterexample), and Algorithm 1 from Section 3.2 of
`arXiv:2102.03036v1` under standard Lean axioms.

## Source correspondence
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 3.2
(`\label{sec:stage2}`, `\eqref{eqn:ob4}`–`\eqref{eqn:subgradi}`, `\label{Remark1}`,
`\label{theorem2}`, `\eqref{eqn:primalrecover1}`–`\eqref{eqn:primalrecover2}`, `\label{alg:1}`).

## Formalization notes
- Closed-form load maximizer `\eqref{eqn:yn_op}`: when `q_n = 0` (possible for `β_{\cdot,n} = 0`),
  `ln q_n` is undefined and the totalized expression can violate `[0, M_n]` or fail to maximize
  `ξ_n(μ_n)`; repaired in `optLoadDualCoord` (`paperOptLoadFormula_degenerate_counterexample`).
- Theorem 2 (`\label{theorem2}`): when optimal `X*` is non-unique, binary tie-breaking in
  `\eqref{eqn:xkn_op}` can prevent pointwise convergence of `x̄^t` even while `μ^t → μ*`,
  `ȳ^t → y*`, feasibility, objective optimality, and cluster-point optimality all hold
  (`theorem2_primal_recovery`, `theorem2_pointwise_x_counterexample`).
-/

public section

namespace Papers.arxiv_2102_03036

open Filter Finset Set Topology PaperLib

/-! ### 1. Dual Domain, Revenue Subproblem, Load Subproblem, and Dual Decomposition -/

/-- Dual-relaxed domain `X_dual` obtained by dropping `∑ k, x k n ≤ y n` from `relaxedFeasSet M`. -/
def dualDomainSet {K N : ℕ} (M : Fin N → ℕ) : Set ((Fin K → Fin N → ℝ) × (Fin N → ℝ)) :=
  {p | (∀ k, ∑ n, p.1 k n = 1) ∧ (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧
    (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ))}
theorem dualDomainSet_def {K N : ℕ} (M : Fin N → ℕ) : dualDomainSet (K := K) M =
    {p | (∀ k, ∑ n, p.1 k n = 1) ∧ (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧
      (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ))} := by rfl
@[simp, grind =] theorem mem_dualDomainSet_iff {K N : ℕ} {M : Fin N → ℕ}
    {p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)} : p ∈ dualDomainSet M ↔
      (∀ k, ∑ n, p.1 k n = 1) ∧ (∀ k n, 0 ≤ p.1 k n ∧ p.1 k n ≤ 1) ∧
      (∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ (M n : ℝ)) := Iff.rfl

/-- Coupling inequality residual `g_n(x, y) = ∑ k, x_{k,n} - y_n ≤ 0` dualized in
`\eqref{eqn:dual}`. -/
def p2Coupling {K N : ℕ} (n : Fin N) (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  (∑ k : Fin K, p.1 k n) - p.2 n
theorem p2Coupling_def {K N : ℕ} :
    p2Coupling (K := K) (N := N) = fun n p ↦ (∑ k, p.1 k n) - p.2 n := by rfl
@[simp, grind =] theorem p2Coupling_apply {K N : ℕ} (n : Fin N)
    (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) : p2Coupling n p = (∑ k, p.1 k n) - p.2 n := by rfl

theorem relaxedFeasSet_eq_dualDomainSet_inter {K N : ℕ} (M : Fin N → ℕ) :
    relaxedFeasSet (K := K) M = {p ∈ dualDomainSet M | ∀ n, p2Coupling n p ≤ 0} := by
  ext p
  simp only [mem_relaxedFeasSet_iff, isP1RelaxedFeasible_iff, Set.mem_ofPred_eq,
    mem_dualDomainSet_iff, p2Coupling_apply, sub_nonpos]
  tauto

theorem convex_dualDomainSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    Convex ℝ (dualDomainSet (K := K) M) := by
  rintro p₁ ⟨hr₁, hb₁, hy₁⟩ p₂ ⟨hr₂, hb₂, hy₂⟩ a b ha hb hab
  refine ⟨fun k ↦ ?_, fun k n ↦ ⟨add_nonneg (mul_nonneg ha (hb₁ k n).1)
      (mul_nonneg hb (hb₂ k n).1), ?_⟩,
    fun n ↦ ⟨add_nonneg (mul_nonneg ha (hy₁ n).1) (mul_nonneg hb (hy₂ n).1), ?_⟩⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hr₁ k, hr₂ k, mul_one]; exact hab
  · change a * p₁.1 k n + b * p₂.1 k n ≤ 1; nlinarith [(hb₁ k n).2, (hb₂ k n).2]
  · change a * p₁.2 n + b * p₂.2 n ≤ (M n : ℝ); nlinarith [(hy₁ n).2, (hy₂ n).2]

theorem isClosed_dualDomainSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    IsClosed (dualDomainSet (K := K) M) := by
  rw [show dualDomainSet (K := K) M =
      (⋂ k : Fin K, {p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) | ∑ n, p.1 k n = 1}) ∩
      (⋂ k : Fin K, ⋂ n : Fin N, {p | 0 ≤ p.1 k n}) ∩
      (⋂ k : Fin K, ⋂ n : Fin N, {p | p.1 k n ≤ 1}) ∩
      (⋂ n : Fin N, {p | 0 ≤ p.2 n}) ∩
      (⋂ n : Fin N, {p | p.2 n ≤ (M n : ℝ)}) by
    ext p; simp only [mem_dualDomainSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, forall_and]; tauto]
  exact ((((isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
      )).inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)

theorem isCompact_dualDomainSet (K : ℕ) {N : ℕ} (M : Fin N → ℕ) :
    IsCompact (dualDomainSet (K := K) M) :=
  ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset
    (isClosed_dualDomainSet K M) fun _ hp ↦ ⟨fun k _ n _ ↦ hp.2.1 k n, fun n _ ↦ hp.2.2 n⟩

theorem nonempty_dualDomainSet_of_pos (K : ℕ) {N : ℕ} (M : Fin N → ℕ) (hN : 0 < N) :
    (dualDomainSet (K := K) M).Nonempty :=
  let n₀ : Fin N := ⟨0, hN⟩
  ⟨(fun _ n ↦ if n = n₀ then 1 else 0, 0), fun _ ↦ by simp,
    fun _ n ↦ by dsimp only; split_ifs <;> norm_num, fun n ↦ ⟨le_rfl, Nat.cast_nonneg (M n)⟩⟩

theorem continuousOn_p2Coupling {K N : ℕ} (M : Fin N → ℕ) (n : Fin N) :
    ContinuousOn (p2Coupling (K := K) n) (dualDomainSet M) := by
  simp only [p2Coupling_def]; fun_prop

theorem convexOn_p2Coupling (K : ℕ) {N : ℕ} (M : Fin N → ℕ) (n : Fin N) :
    ConvexOn ℝ (dualDomainSet (K := K) M) (p2Coupling n) :=
  ⟨convex_dualDomainSet K M, fun p₁ _ p₂ _ a b _ _ _ ↦ by
    simp only [p2Coupling_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith⟩

/-- Unit probability simplex `Δ_N` for user `k`'s relaxed BS association vector. -/
def rowSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {xk | ∑ n, xk n = 1 ∧ ∀ n, 0 ≤ xk n ∧ xk n ≤ 1}
theorem rowSimplex_def (N : ℕ) :
    rowSimplex N = {xk | ∑ n, xk n = 1 ∧ ∀ n, 0 ≤ xk n ∧ xk n ≤ 1} := by rfl
@[simp, grind =] theorem mem_rowSimplex_iff {N : ℕ} {xk : Fin N → ℝ} :
    xk ∈ rowSimplex N ↔ ∑ n, xk n = 1 ∧ ∀ n, 0 ≤ xk n ∧ xk n ≤ 1 := Iff.rfl

/-- JMH revenue `α_{k,n} ω_k + z_{k,n} - μ_n` of user `k` at BS `n`
(Remark 1, `\label{Remark1}`). -/
def jmhRevenue {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ) (μ : Fin N → ℝ)
    (k : Fin K) (n : Fin N) : ℝ :=
  α k n * ω k + z k n - μ n
theorem jmhRevenue_def {K N : ℕ} : jmhRevenue (K := K) (N := N) =
    fun ω z α μ k n ↦ α k n * ω k + z k n - μ n := by rfl
@[simp, grind =] theorem jmhRevenue_apply {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ)
    (μ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    jmhRevenue ω z α μ k n = α k n * ω k + z k n - μ n := by rfl

/-- User-level dual subproblem value `φ_k(μ)` in `\eqref{eqn:dualx}`. -/
noncomputable def dualPhi {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ)
    (μ : Fin N → ℝ) (k : Fin K) : ℝ :=
  sSup ((fun xk : Fin N → ℝ ↦ ∑ n, xk n * jmhRevenue ω z α μ k n) '' rowSimplex N)
theorem dualPhi_def {K N : ℕ} : dualPhi (K := K) (N := N) = fun ω z α μ k ↦
    sSup ((fun xk : Fin N → ℝ ↦ ∑ n, xk n * jmhRevenue ω z α μ k n) '' rowSimplex N) := by rfl
@[simp, grind =] theorem dualPhi_apply {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ)
    (μ : Fin N → ℝ) (k : Fin K) : dualPhi ω z α μ k =
    sSup ((fun xk : Fin N → ℝ ↦ ∑ n, xk n * jmhRevenue ω z α μ k n) '' rowSimplex N) := by rfl

/-- Predicate stating BS `n₀` maximizes user `k`'s JMH revenue `α_{k,n} ω_k + z_{k,n} - μ_n`. -/
def IsMaxRevenueBS {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ) (μ : Fin N → ℝ)
    (k : Fin K) (n₀ : Fin N) : Prop :=
  ∀ n : Fin N, jmhRevenue ω z α μ k n ≤ jmhRevenue ω z α μ k n₀
theorem isMaxRevenueBS_def {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ) (μ : Fin N → ℝ)
    (k : Fin K) (n₀ : Fin N) :
    IsMaxRevenueBS ω z α μ k n₀ = (∀ n, jmhRevenue ω z α μ k n ≤ jmhRevenue ω z α μ k n₀) := by
  rfl
@[simp, grind =] theorem isMaxRevenueBS_iff {K N : ℕ} {ω : Fin K → ℝ}
    {z α : Fin K → Fin N → ℝ} {μ : Fin N → ℝ} {k : Fin K} {n₀ : Fin N} :
    IsMaxRevenueBS ω z α μ k n₀ ↔ ∀ n, jmhRevenue ω z α μ k n ≤ jmhRevenue ω z α μ k n₀ := Iff.rfl

/-- Binary one-hot selection vector assigning a user to BS `n₀`. -/
def optUserJmhVec {N : ℕ} (n₀ n : Fin N) : ℝ := if n = n₀ then 1 else 0
theorem optUserJmhVec_def {N : ℕ} :
    optUserJmhVec (N := N) = fun n₀ n ↦ if n = n₀ then 1 else 0 := by rfl
@[simp, grind =] theorem optUserJmhVec_apply {N : ℕ} (n₀ n : Fin N) :
    optUserJmhVec n₀ n = if n = n₀ then 1 else 0 := by rfl

theorem optUserJmhVec_mem_rowSimplex {N : ℕ} (n₀ : Fin N) : optUserJmhVec n₀ ∈ rowSimplex N :=
  ⟨by simp [optUserJmhVec], fun n ↦ by simp only [optUserJmhVec_apply]; split_ifs <;> norm_num⟩

/-- Existence of a revenue-maximizing BS `n₀` whenever `0 < N`. -/
theorem exists_isMaxRevenueBS {K N : ℕ} (ω : Fin K → ℝ) (z α : Fin K → Fin N → ℝ)
    (μ : Fin N → ℝ) (k : Fin K) (hN : 0 < N) :
    ∃ n₀ : Fin N, IsMaxRevenueBS ω z α μ k n₀ :=
  Finset.exists_max_image Finset.univ (jmhRevenue ω z α μ k)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩ |>.imp fun _ h ↦ fun n ↦ h.2 n (Finset.mem_univ n)

/-- Optimality of binary selection `\eqref{eqn:xkn_op}`: any `n₀` maximizing JMH revenue
achieves `dualPhi ω z α μ k` over `rowSimplex N`, independent of tie-breaking. -/
theorem dualPhi_eq_of_isMaxRevenueBS {K N : ℕ} {ω : Fin K → ℝ} {z α : Fin K → Fin N → ℝ}
    {μ : Fin N → ℝ} {k : Fin K} {n₀ : Fin N} (hn₀ : IsMaxRevenueBS ω z α μ k n₀) :
    (∑ n, optUserJmhVec n₀ n * jmhRevenue ω z α μ k n = jmhRevenue ω z α μ k n₀) ∧
      IsMaxOn (fun xk : Fin N → ℝ ↦ ∑ n, xk n * jmhRevenue ω z α μ k n)
        (rowSimplex N) (optUserJmhVec n₀) ∧
      dualPhi ω z α μ k = jmhRevenue ω z α μ k n₀ := by
  have hval : ∑ n, optUserJmhVec n₀ n * jmhRevenue ω z α μ k n = jmhRevenue ω z α μ k n₀ := by
    simp [optUserJmhVec_apply]
  have hmax : IsMaxOn (fun xk : Fin N → ℝ ↦ ∑ n, xk n * jmhRevenue ω z α μ k n)
      (rowSimplex N) (optUserJmhVec n₀) := isMaxOn_iff.mpr fun xk ⟨hsum, hbox⟩ ↦ by
    rw [hval]
    calc ∑ n, xk n * jmhRevenue ω z α μ k n
        ≤ ∑ n, xk n * jmhRevenue ω z α μ k n₀ :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hn₀ n) (hbox n).1
      _ = jmhRevenue ω z α μ k n₀ := by rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨hval, hmax, ?_⟩
  rw [dualPhi_apply]
  exact le_antisymm
    (csSup_le ⟨_, optUserJmhVec n₀, optUserJmhVec_mem_rowSimplex n₀, rfl⟩
      fun _ ⟨_, hx, h⟩ ↦ h.symm.trans_le ((isMaxOn_iff.mp hmax _ hx).trans_eq hval))
    (hval ▸ le_csSup ⟨jmhRevenue ω z α μ k n₀, fun _ ⟨_, hx, h⟩ ↦
        h.symm.trans_le ((isMaxOn_iff.mp hmax _ hx).trans_eq hval)⟩
      ⟨optUserJmhVec n₀, optUserJmhVec_mem_rowSimplex n₀, rfl⟩)

/-- BS-level dual Lagrangian integrand
`μ_n y_n - ∑ k (α_{k,n} β_{k,n} / f_{k,n}) (1 + d_n)^{y_n - 1}`. -/
noncomputable def dualXiTerm {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (μn : ℝ) (n : Fin N) (yn : ℝ) : ℝ :=
  μn * yn - (∑ k : Fin K, α k n * β k n / f k n) * (1 + d n) ^ (yn - 1)
theorem dualXiTerm_def {K N : ℕ} : dualXiTerm (K := K) (N := N) = fun α β f d μn n yn ↦
    μn * yn - (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yn - 1) := by rfl
@[simp, grind =] theorem dualXiTerm_apply {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (μn : ℝ) (n : Fin N) (yn : ℝ) : dualXiTerm α β f d μn n yn =
    μn * yn - (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yn - 1) := by rfl

/-- BS-level dual subproblem value `ξ_n(μ_n)` in `\eqref{eqn:dualy}`. -/
noncomputable def dualXi {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (M : Fin N → ℕ) (μ : Fin N → ℝ) (n : Fin N) : ℝ :=
  sSup (dualXiTerm α β f d (μ n) n '' Set.Icc 0 (M n : ℝ))
theorem dualXi_def {K N : ℕ} : dualXi (K := K) (N := N) = fun α β f d M μ n ↦
    sSup (dualXiTerm α β f d (μ n) n '' Set.Icc 0 (M n : ℝ)) := by rfl
@[simp, grind =] theorem dualXi_apply {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (M : Fin N → ℕ) (μ : Fin N → ℝ) (n : Fin N) :
    dualXi α β f d M μ n = sSup (dualXiTerm α β f d (μ n) n '' Set.Icc 0 (M n : ℝ)) := by rfl

/-- Coefficient `q_n = (∑_k α_{k,n} β_{k,n} / f_{k,n}) ln(1 + d_n)` at line 291. -/
noncomputable def dualLoadCoeff {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  (∑ k : Fin K, α k n * β k n / f k n) * Real.log (1 + d n)
theorem dualLoadCoeff_def {K N : ℕ} : dualLoadCoeff (K := K) (N := N) =
    fun α β f d n ↦ (∑ k, α k n * β k n / f k n) * Real.log (1 + d n) := by rfl
@[simp, grind =] theorem dualLoadCoeff_apply {K N : ℕ} (α β f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (n : Fin N) :
    dualLoadCoeff α β f d n = (∑ k, α k n * β k n / f k n) * Real.log (1 + d n) := by rfl

/-- Threshold dual price `μ_n^{min} = q_n / (1 + d_n)` in `\eqref{eqn:yn_op}`. -/
noncomputable def dualMinPrice {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  dualLoadCoeff α β f d n / (1 + d n)
theorem dualMinPrice_def {K N : ℕ} : dualMinPrice (K := K) (N := N) =
    fun α β f d n ↦ dualLoadCoeff α β f d n / (1 + d n) := by rfl

/-- Paper's closed-form load formula `\eqref{eqn:yn_op}`. -/
noncomputable def paperOptLoadFormula (q d : ℝ) (M : ℕ) (μn : ℝ) : ℝ :=
  if μn < q / (1 + d) then 0
  else min ((Real.log μn - Real.log q) / Real.log (1 + d) + 1) (M : ℝ)
theorem paperOptLoadFormula_def : paperOptLoadFormula = fun q d (M : ℕ) μn ↦
    if μn < q / (1 + d) then 0
    else min ((Real.log μn - Real.log q) / Real.log (1 + d) + 1) (M : ℝ) := by rfl

/-- Repaired closed-form BS load maximizer handling both `q_n > 0` (matching `\eqref{eqn:yn_op}`)
and the degenerate boundary `q_n = 0` (`β_{\cdot,n} = 0`). -/
noncomputable def optLoadDualCoord {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (M : Fin N → ℕ) (μ : Fin N → ℝ) (n : Fin N) : ℝ :=
  let q := dualLoadCoeff α β f d n
  if q = 0 then (if 0 < μ n then (M n : ℝ) else 0)
  else paperOptLoadFormula q (d n) (M n) (μ n)
theorem optLoadDualCoord_def {K N : ℕ} : optLoadDualCoord (K := K) (N := N) =
    fun α β f d M μ n ↦
      let q := dualLoadCoeff α β f d n
      if q = 0 then (if 0 < μ n then (M n : ℝ) else 0)
      else paperOptLoadFormula q (d n) (M n) (μ n) := by rfl

theorem optLoadDualCoord_eq_paperOptLoadFormula {K N : ℕ} {α β f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (M : Fin N → ℕ) (μ : Fin N → ℝ) {n : Fin N}
    (hq : 0 < dualLoadCoeff α β f d n) :
    optLoadDualCoord α β f d M μ n =
      paperOptLoadFormula (dualLoadCoeff α β f d n) (d n) (M n) (μ n) := by
  dsimp only [optLoadDualCoord]
  simp only [hq.ne', ↓reduceIte]

theorem dualLoadCoeff_nonneg {K N : ℕ} {α β f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} (n : Fin N)
    (hf : ∀ k, 0 < f k n) (hd : 0 < d n) (hα : ∀ k, 0 ≤ α k n) (hβ : ∀ k, 0 ≤ β k n) :
    0 ≤ dualLoadCoeff α β f d n :=
  mul_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hα k) (hβ k)) (hf k).le)
    (Real.log_pos (by linarith)).le

private lemma hasDerivAt_dualXiTerm {K N : ℕ} (α β f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (n : Fin N) (hd : 0 < d n) (μn y : ℝ) : HasDerivAt (dualXiTerm α β f d μn n)
      (μn - dualLoadCoeff α β f d n * (1 + d n) ^ (y - 1)) y := by
  have h1 : HasDerivAt (fun v : ℝ ↦ μn * v) μn y := by simpa using (hasDerivAt_id y).const_mul μn
  have hpow : HasDerivAt (fun v : ℝ ↦ (1 + d n) ^ (v - 1))
      ((1 + d n) ^ (y - 1) * Real.log (1 + d n)) y := by
    simpa using (hasDerivAt_const y (1 + d n)).rpow ((hasDerivAt_id y).sub_const 1) (by linarith)
  refine (h1.sub (hpow.const_mul (∑ k, α k n * β k n / f k n))).congr_deriv ?_
  rw [dualLoadCoeff_apply]; ring

private lemma dualXiTerm_concaveOn {K N : ℕ} (α β f : Fin K → Fin N → ℝ) {d : Fin N → ℝ}
    (μn : ℝ) (n : Fin N) (hf : ∀ k, 0 < f k n) (hd : 0 < d n)
    (hα : ∀ k, 0 ≤ α k n) (hβ : ∀ k, 0 ≤ β k n) :
    ConcaveOn ℝ Set.univ (dualXiTerm α β f d μn n) := by
  have hc : 0 ≤ ∑ k, α k n * β k n / f k n :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hα k) (hβ k)) (hf k).le
  have hpow := convexOn_rpow_left (by linarith : 0 < 1 + d n)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : a * u + b * v - 1 = a * (u - 1) + b * (v - 1) := by nth_rw 1 [← hab]; ring
  have hconv : (1 + d n) ^ (a * u + b * v - 1) ≤
      a * (1 + d n) ^ (u - 1) + b * (1 + d n) ^ (v - 1) := by
    rw [hlin]; simpa only [smul_eq_mul] using hpow.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hconv hc
  simp only [dualXiTerm_apply, smul_eq_mul]; linarith

private lemma dualXiTerm_strictConcaveOn {K N : ℕ} {α β f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    (μn : ℝ) {n : Fin N} (hd : 0 < d n) (hq : 0 < dualLoadCoeff α β f d n) :
    StrictConcaveOn ℝ Set.univ (dualXiTerm α β f d μn n) := by
  have hL : 0 < Real.log (1 + d n) := Real.log_pos (by linarith)
  have hder : deriv (dualXiTerm α β f d μn n) =
      fun v : ℝ ↦ μn - dualLoadCoeff α β f d n * (1 + d n) ^ (v - 1) :=
    funext fun v ↦ (hasDerivAt_dualXiTerm α β f d n hd μn v).deriv
  have hanti :
      StrictAnti (fun v : ℝ ↦ μn - dualLoadCoeff α β f d n * (1 + d n) ^ (v - 1)) := by
    intro u v huv
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < 1 + d n)
      (sub_lt_sub_right huv (1 : ℝ))
    nlinarith
  have hanti' : StrictAnti (deriv (dualXiTerm α β f d μn n)) := hder.symm ▸ hanti
  exact hanti'.strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_dualXiTerm α β f d n hd μn v).continuousAt)

/-- Optimality (and uniqueness when `0 < q_n`) of `optLoadDualCoord` and `\eqref{eqn:yn_op}` on
`[0, M_n]`. -/
theorem isMaxOn_optLoadDualCoord {K N : ℕ} {α β f : Fin K → Fin N → ℝ} {d : Fin N → ℝ}
    (M : Fin N → ℕ) {μ : Fin N → ℝ} {n : Fin N} (hf : ∀ k, 0 < f k n) (hd : 0 < d n)
    (hα : ∀ k, 0 ≤ α k n) (hβ : ∀ k, 0 ≤ β k n) (hμ : 0 ≤ μ n) :
    let yStar := optLoadDualCoord α β f d M μ n
    yStar ∈ Set.Icc 0 (M n : ℝ) ∧
      IsMaxOn (dualXiTerm α β f d (μ n) n) (Set.Icc 0 (M n : ℝ)) yStar ∧
      dualXi α β f d M μ n = dualXiTerm α β f d (μ n) n yStar ∧
      (0 < dualLoadCoeff α β f d n → ∀ y ∈ Set.Icc 0 (M n : ℝ), y ≠ yStar →
        dualXiTerm α β f d (μ n) n y < dualXiTerm α β f d (μ n) n yStar) := by
  intro yStar
  set q := dualLoadCoeff α β f d n
  have hq0 : 0 ≤ q := dualLoadCoeff_nonneg n hf hd hα hβ
  have hL : 0 < Real.log (1 + d n) := Real.log_pos (by linarith)
  have h1d : 0 < 1 + d n := by linarith
  have hmem : yStar ∈ Set.Icc 0 (M n : ℝ) := by
    by_cases hqz : q = 0
    · dsimp only [yStar, optLoadDualCoord]
      change (if q = 0 then (if 0 < μ n then (M n : ℝ) else 0)
        else paperOptLoadFormula q (d n) (M n) (μ n)) ∈ Set.Icc 0 (M n : ℝ)
      simp only [hqz, ↓reduceIte]; split_ifs
      · exact ⟨Nat.cast_nonneg (M n), le_rfl⟩
      · exact ⟨le_rfl, Nat.cast_nonneg (M n)⟩
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
      rw [show yStar = paperOptLoadFormula q (d n) (M n) (μ n) from
        optLoadDualCoord_eq_paperOptLoadFormula M μ hqpos]
      dsimp only [paperOptLoadFormula]; split_ifs with hlt
      · exact ⟨le_rfl, Nat.cast_nonneg (M n)⟩
      · have hμ_ge : q / (1 + d n) ≤ μ n := not_lt.mp hlt
        have hμ_pos : 0 < μ n := lt_of_lt_of_le (div_pos hqpos h1d) hμ_ge
        have harg : (1 + d n)⁻¹ ≤ μ n / q := by
          rw [inv_eq_one_div, div_le_div_iff₀ h1d hqpos]; linarith [(div_le_iff₀ h1d).mp hμ_ge]
        have hlog : -Real.log (1 + d n) ≤ Real.log (μ n / q) := by
          simpa [Real.log_inv] using Real.log_le_log (inv_pos.mpr h1d) harg
        have hroot0 : 0 ≤ (Real.log (μ n) - Real.log q) / Real.log (1 + d n) + 1 := by
          rw [← Real.log_div hμ_pos.ne' hqpos.ne']
          have := div_le_div_of_nonneg_right hlog hL.le
          rw [neg_div, div_self hL.ne'] at this; linarith
        exact ⟨le_min hroot0 (Nat.cast_nonneg (M n)), min_le_right _ _⟩
  have hmax_of_le : ∀ y ∈ Set.Icc 0 (M n : ℝ),
      dualXiTerm α β f d (μ n) n y ≤ dualXiTerm α β f d (μ n) n yStar := by
    by_cases hqz : q = 0
    · have hsum0 : ∑ k, α k n * β k n / f k n = 0 := by
        have h := hqz; change dualLoadCoeff α β f d n = 0 at h
        rw [dualLoadCoeff_apply] at h; exact (mul_eq_zero.mp h).resolve_right hL.ne'
      intro y hy
      simp only [dualXiTerm_apply, hsum0, zero_mul, sub_zero]
      have hyS : yStar = if 0 < μ n then (M n : ℝ) else 0 := by
        dsimp only [yStar, optLoadDualCoord]
        change (if q = 0 then (if 0 < μ n then (M n : ℝ) else 0)
          else paperOptLoadFormula q (d n) (M n) (μ n)) = _
        simp [hqz]
      rw [hyS]; split_ifs with hμpos
      · exact mul_le_mul_of_nonneg_left hy.2 hμ
      · have hμ0 : μ n = 0 := le_antisymm (not_lt.mp hμpos) hμ; simp [hμ0]
    · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
      have hconc := dualXiTerm_concaveOn α β f (μ n) n hf hd hα hβ
      intro y hy
      by_cases hlt : μ n < q / (1 + d n)
      · have hyStar0 : yStar = 0 := by
          rw [show yStar = paperOptLoadFormula q (d n) (M n) (μ n) from
            optLoadDualCoord_eq_paperOptLoadFormula M μ hqpos, paperOptLoadFormula_def]
          simp [hlt]
        rw [hyStar0]
        rcases eq_or_lt_of_le hy.1 with rfl | hypos
        · exact le_rfl
        · have hderiv := hasDerivAt_dualXiTerm α β f d n hd (μ n) 0
          have hsl := hconc.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ y) hypos hderiv
          rw [slope_def_field, sub_zero, div_le_iff₀ hypos] at hsl
          have hneg : μ n - q * (1 + d n) ^ ((0 : ℝ) - 1) < 0 := by
            rw [zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv]; linarith
          nlinarith
      · have hμ_ge : q / (1 + d n) ≤ μ n := not_lt.mp hlt
        have hμ_pos : 0 < μ n := lt_of_lt_of_le (div_pos hqpos h1d) hμ_ge
        set r₀ := (Real.log (μ n) - Real.log q) / Real.log (1 + d n) + 1
        have hyStar_eq : yStar = min r₀ (M n : ℝ) := by
          rw [show yStar = paperOptLoadFormula q (d n) (M n) (μ n) from
            optLoadDualCoord_eq_paperOptLoadFormula M μ hqpos, paperOptLoadFormula_def]
          simp [hlt, r₀]
        have hcrit : μ n - q * (1 + d n) ^ (r₀ - 1) = 0 := by
          have hexp : r₀ - 1 = Real.log (μ n / q) / Real.log (1 + d n) := by
            simp only [r₀, add_sub_cancel_right, Real.log_div hμ_pos.ne' hqpos.ne']
          rw [hexp, Real.rpow_def_of_pos h1d, mul_div_cancel₀ _ hL.ne',
            Real.exp_log (div_pos hμ_pos hqpos)]
          field_simp [hqpos.ne']; ring
        rcases le_or_gt r₀ (M n : ℝ) with hrM | hrM
        · have hyStar_r₀ : yStar = r₀ := hyStar_eq.trans (min_eq_left hrM)
          rw [hyStar_r₀]
          rcases lt_trichotomy y r₀ with hylt | rfl | hygt
          · have hderiv := hasDerivAt_dualXiTerm α β f d n hd (μ n) r₀
            have hsl := hconc.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ r₀) hylt hderiv
            rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hylt), hcrit, zero_mul, sub_nonneg]
              at hsl
            exact hsl
          · exact le_rfl
          · have hderiv := hasDerivAt_dualXiTerm α β f d n hd (μ n) r₀
            have hsl := hconc.slope_le_of_hasDerivAt (Set.mem_univ r₀) (Set.mem_univ y) hygt hderiv
            rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hygt), hcrit, zero_mul, sub_nonpos] at hsl
            exact hsl
        · have hyStar_M : yStar = (M n : ℝ) := hyStar_eq.trans (min_eq_right hrM.le)
          rw [hyStar_M]
          rcases eq_or_lt_of_le hy.2 with rfl | hylt
          · exact le_rfl
          · have hderiv := hasDerivAt_dualXiTerm α β f d n hd (μ n) (M n : ℝ)
            have hsl := hconc.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ (M n : ℝ))
              hylt hderiv
            rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hylt)] at hsl
            have hpow_lt : (1 + d n) ^ ((M n : ℝ) - 1) < (1 + d n) ^ (r₀ - 1) :=
              Real.rpow_lt_rpow_of_exponent_lt (by linarith) (sub_lt_sub_right hrM 1)
            have hderiv_nonneg : 0 ≤ μ n - q * (1 + d n) ^ ((M n : ℝ) - 1) := by
              nlinarith [hcrit, mul_lt_mul_of_pos_left hpow_lt hqpos]
            nlinarith [sub_pos.mpr hylt]
  have hsup : dualXi α β f d M μ n = dualXiTerm α β f d (μ n) n yStar := by
    rw [dualXi_apply]
    exact le_antisymm (csSup_le ⟨_, yStar, hmem, rfl⟩ fun _ ⟨_, hy, h⟩ ↦ h ▸ hmax_of_le _ hy)
      (le_csSup ⟨_, fun _ ⟨_, hy, h⟩ ↦ h ▸ hmax_of_le _ hy⟩ ⟨yStar, hmem, rfl⟩)
  refine ⟨hmem, hmax_of_le, hsup, fun hqpos y hy hne ↦ ?_⟩
  have hsc := dualXiTerm_strictConcaveOn (μ n) hd hqpos
  have hmid_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar ∈ Set.Icc 0 (M n : ℝ) :=
    (convex_Icc 0 (M n : ℝ)) hy hmem (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt := hsc.2 (Set.mem_univ y) (Set.mem_univ yStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle_mid := hmax_of_le _ hmid_mem
  rw [smul_eq_mul, smul_eq_mul] at hmid_lt
  linarith

/-- Explicit boundary failure of the paper's unguarded `\eqref{eqn:yn_op}` formula when `q_n = 0`
(`β_{\cdot,n} = 0`, `μ_n = 1/4`, `M_n = 2`, `d_n = 1`). -/
theorem paperOptLoadFormula_degenerate_counterexample :
    let d : Fin 1 → ℝ := fun _ ↦ 1
    let M : Fin 1 → ℕ := fun _ ↦ 2
    let f : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let β : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let μ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    dualLoadCoeff α β f d 0 = 0 ∧
      paperOptLoadFormula (dualLoadCoeff α β f d 0) (d 0) (M 0) (μ 0) = -1 ∧
      ¬ (paperOptLoadFormula (dualLoadCoeff α β f d 0) (d 0) (M 0) (μ 0) ∈ Set.Icc 0 (M 0 : ℝ)) ∧
      optLoadDualCoord α β f d M μ 0 = 2 ∧
      IsMaxOn (dualXiTerm α β f d (μ 0) 0) (Set.Icc 0 (M 0 : ℝ))
        (optLoadDualCoord α β f d M μ 0) := by
  intro d M f α β μ
  have hq : dualLoadCoeff α β f d 0 = 0 := by simp [dualLoadCoeff, β]
  have hp : paperOptLoadFormula (dualLoadCoeff α β f d 0) (d 0) (M 0) (μ 0) = -1 := by
    rw [hq, paperOptLoadFormula_def]
    simp only [d, M, μ, zero_div, show ¬ ((1 / 4 : ℝ) < 0) by norm_num, ↓reduceIte,
      Real.log_zero, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [Int.cast_neg, Int.cast_ofNat, neg_mul, neg_div, mul_div_cancel_right₀ _ hlog2.ne']
    norm_num
  have hopt : optLoadDualCoord α β f d M μ 0 = 2 := by
    rw [optLoadDualCoord_def]; dsimp only; rw [hq]; simp [μ, M]
  have hmax := isMaxOn_optLoadDualCoord (α := α) (β := β) (f := f) (d := d) M (μ := μ) (n := 0)
    (fun _ ↦ by norm_num [f]) (by norm_num [d]) (fun _ ↦ by norm_num [α])
    (fun _ ↦ by norm_num [β]) (by norm_num [μ])
  refine ⟨hq, hp, fun h ↦ by linarith [hp ▸ h.1], hopt, hmax.2.1⟩

/-- Full Lagrangian dual function `θ(μ) = ∑ k, φ_k(μ) + ∑ n, ξ_n(μ_n)` in `\eqref{eqn:dual}`. -/
noncomputable def p2DualFun {K N : ℕ} (ω : Fin K → ℝ) (_r f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β : Fin K → Fin N → ℝ) (M : Fin N → ℕ) (μ : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, dualPhi ω z α μ k + ∑ n : Fin N, dualXi α β f d M μ n
theorem p2DualFun_def {K N : ℕ} : p2DualFun (K := K) (N := N) = fun ω _r f d z α β M μ ↦
    ∑ k, dualPhi ω z α μ k + ∑ n, dualXi α β f d M μ n := by rfl

/-- Exact dual decomposition identity `\eqref{eqn:dual}`–`\eqref{eqn:dualy}` equating
`Optimization.lagrangianMax` over `dualDomainSet M` to `p2DualFun`. -/
theorem lagrangianMax_eq_p2DualFun {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) (M : Fin N → ℕ) {μ : Fin N → ℝ}
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hα : ∀ k n, 0 ≤ α k n)
    (hβ : ∀ k n, 0 ≤ β k n) (hμ : ∀ n, 0 ≤ μ n) (hN : 0 < N) :
    Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
      p2Coupling (dualDomainSet M) μ = p2DualFun ω r f d z α β M μ := by
  classical
  have hdecomp (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
      p2ReducedObj ω r f d z α β p.1 p.2 - ∑ n, μ n * p2Coupling n p =
        (∑ k, ∑ n, p.1 k n * jmhRevenue ω z α μ k n) +
        (∑ n, dualXiTerm α β f d (μ n) n (p.2 n)) := by
    simp only [p2ReducedObj_apply, p2Coupling_apply, jmhRevenue_apply, dualXiTerm_apply,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun n k ↦ μ n * p.1 k n)]
    have hsumC : (∑ k, ∑ n, p.1 k n * μ n) = ∑ y, ∑ x, μ x * p.1 y x :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsumC]; ring
  have hn_ex : ∀ k : Fin K, ∃ n₀ : Fin N, IsMaxRevenueBS ω z α μ k n₀ :=
    fun k ↦ exists_isMaxRevenueBS ω z α μ k hN
  let nOpt : Fin K → Fin N := fun k ↦ Classical.choose (hn_ex k)
  have hnOpt_spec (k : Fin K) : IsMaxRevenueBS ω z α μ k (nOpt k) :=
    Classical.choose_spec (hn_ex k)
  let xOpt : Fin K → Fin N → ℝ := fun k ↦ optUserJmhVec (nOpt k)
  let yOpt : Fin N → ℝ := optLoadDualCoord α β f d M μ
  have hxOpt_sim (k : Fin K) := optUserJmhVec_mem_rowSimplex (nOpt k)
  have hyOpt_mem (n : Fin N) :=
    (isMaxOn_optLoadDualCoord M (μ := μ) (fun k ↦ hf k n) (hd n)
      (fun k ↦ hα k n) (fun k ↦ hβ k n) (hμ n))
  have hpOpt_mem : (xOpt, yOpt) ∈ dualDomainSet M :=
    ⟨fun k ↦ (hxOpt_sim k).1, fun k n ↦ (hxOpt_sim k).2 n, fun n ↦ (hyOpt_mem n).1⟩
  have hval_opt :
      p2ReducedObj ω r f d z α β xOpt yOpt - ∑ n, μ n * p2Coupling n (xOpt, yOpt) =
        p2DualFun ω r f d z α β M μ := by
    rw [hdecomp (xOpt, yOpt), p2DualFun_def]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        have h := dualPhi_eq_of_isMaxRevenueBS (hnOpt_spec k)
        exact h.1.trans h.2.2.symm
    · exact Finset.sum_congr rfl fun n _ ↦ (hyOpt_mem n).2.2.1.symm
  have hle : ∀ p ∈ dualDomainSet M,
      p2ReducedObj ω r f d z α β p.1 p.2 - ∑ n, μ n * p2Coupling n p ≤
        p2DualFun ω r f d z α β M μ := fun ⟨x, y⟩ ⟨hrow, hbox, hybox⟩ ↦ by
    rw [hdecomp (x, y), p2DualFun_def]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun n _ ↦ ?_)
    · have h := dualPhi_eq_of_isMaxRevenueBS (hnOpt_spec k)
      rw [h.2.2, ← h.1]
      exact isMaxOn_iff.mp h.2.1 _ ⟨hrow k, hbox k⟩
    · rw [(hyOpt_mem n).2.2.1]
      exact (hyOpt_mem n).2.1 (hybox n)
  rw [Optimization.lagrangianMax_eq_of_isMaxOn hpOpt_mem (fun p hp ↦ (hle p hp).trans_eq
    hval_opt.symm), hval_opt]

/-! ### 2. Polyhedral Farkas Strong Duality and Dual Attainment for `(P2)` -/

private abbrev P2Var (K N : ℕ) := (Fin K × Fin N) ⊕ Fin N
private abbrev P2DomRow (K N : ℕ) :=
  (Fin K ⊕ Fin K) ⊕ (((Fin K × Fin N) ⊕ (Fin K × Fin N)) ⊕ (Fin N ⊕ Fin N))
private abbrev P2Row (K N : ℕ) := P2DomRow K N ⊕ Fin N

private def p2ToVec {K N : ℕ} (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) : P2Var K N → ℝ
  | Sum.inl (k, n) => p.1 k n
  | Sum.inr n => p.2 n

private def p2OfVec {K N : ℕ} (v : P2Var K N → ℝ) : (Fin K → Fin N → ℝ) × (Fin N → ℝ) :=
  (fun k n ↦ v (Sum.inl (k, n)), fun n ↦ v (Sum.inr n))

private lemma p2ToVec_p2OfVec {K N : ℕ} (v : P2Var K N → ℝ) : p2ToVec (p2OfVec v) = v := by
  ext s; rcases s with ⟨k, n⟩ | n <;> rfl

private def p2Mat {K N : ℕ} : Matrix (P2Row K N) (P2Var K N) ℝ
  | Sum.inl (Sum.inl (Sum.inl k)), Sum.inl (k', _) => if k' = k then 1 else 0
  | Sum.inl (Sum.inl (Sum.inl _)), Sum.inr _ => 0
  | Sum.inl (Sum.inl (Sum.inr k)), Sum.inl (k', _) => if k' = k then -1 else 0
  | Sum.inl (Sum.inl (Sum.inr _)), Sum.inr _ => 0
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl (k, n)))), Sum.inl (k', n') =>
      if k' = k ∧ n' = n then 1 else 0
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl _))), Sum.inr _ => 0
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr (k, n)))), Sum.inl (k', n') =>
      if k' = k ∧ n' = n then -1 else 0
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr _))), Sum.inr _ => 0
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl n))), Sum.inr n' => if n' = n then 1 else 0
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))), Sum.inl _ => 0
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr n))), Sum.inr n' => if n' = n then -1 else 0
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))), Sum.inl _ => 0
  | Sum.inr n, Sum.inl (_, n') => if n' = n then 1 else 0
  | Sum.inr n, Sum.inr n' => if n' = n then -1 else 0

private def p2Rhs {K N : ℕ} (M : Fin N → ℕ) : P2Row K N → ℝ
  | Sum.inl (Sum.inl (Sum.inl _)) => 1
  | Sum.inl (Sum.inl (Sum.inr _)) => -1
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl _))) => 1
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr _))) => 0
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl n))) => (M n : ℝ)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))) => 0
  | Sum.inr _ => 0

private lemma sum_ite_and_eq {K N : ℕ} (k : Fin K) (n : Fin N) (f : Fin K → Fin N → ℝ) :
    (∑ x : Fin K, ∑ y : Fin N, if x = k ∧ y = n then f x y else 0) = f k n := by
  rw [Finset.sum_eq_single k (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
      simp [hx]) (fun hm ↦ absurd (Finset.mem_univ k) hm),
    Finset.sum_eq_single n (fun y _ hy ↦ by simp [hy])
      (fun hm ↦ absurd (Finset.mem_univ n) hm)]
  simp

private lemma p2Mat_mulVec_inl {K N : ℕ} (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ))
    (r : P2DomRow K N) :
    Matrix.mulVec p2Mat (p2ToVec p) (Sum.inl r) = match r with
      | Sum.inl (Sum.inl k) => ∑ n, p.1 k n
      | Sum.inl (Sum.inr k) => -(∑ n, p.1 k n)
      | Sum.inr (Sum.inl (Sum.inl (k, n))) => p.1 k n
      | Sum.inr (Sum.inl (Sum.inr (k, n))) => -p.1 k n
      | Sum.inr (Sum.inr (Sum.inl n)) => p.2 n
      | Sum.inr (Sum.inr (Sum.inr n)) => -p.2 n := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases r with (k | k) | ((⟨k, n⟩ | ⟨k, n⟩) | (n | n))
  · simp [p2Mat, p2ToVec, Finset.sum_ite_eq']
  · simp [p2Mat, p2ToVec, Finset.sum_ite_eq', Finset.sum_neg_distrib]
  · simp only [p2Mat, p2ToVec, ite_mul, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact sum_ite_and_eq k n p.1
  · simp only [p2Mat, p2ToVec, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero]
    simpa [← Finset.sum_neg_distrib] using sum_ite_and_eq k n (fun x y ↦ -p.1 x y)
  · simp [p2Mat, p2ToVec, Finset.sum_ite_eq']
  · simp [p2Mat, p2ToVec, Finset.sum_ite_eq']

private lemma p2Mat_mulVec_inr {K N : ℕ} (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) (n : Fin N) :
    Matrix.mulVec p2Mat (p2ToVec p) (Sum.inr n) = p2Coupling n p := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    p2Mat, p2ToVec, p2Coupling_apply]
  have h1 : (∑ x : Fin K, ∑ x_1 : Fin N, (if x_1 = n then (1 : ℝ) else 0) * p.1 x x_1) =
      ∑ x : Fin K, p.1 x n := Finset.sum_congr rfl fun k _ ↦ by simp
  have h2 : (∑ x : Fin N, (if x = n then (-1 : ℝ) else 0) * p.2 x) = -p.2 n := by simp
  rw [h1, h2]; ring

private lemma mem_dualDomainSet_iff_p2Mat {K N : ℕ} (M : Fin N → ℕ)
    (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
    p ∈ dualDomainSet M ↔
      ∀ r : P2DomRow K N, Matrix.mulVec p2Mat (p2ToVec p) (Sum.inl r) ≤ p2Rhs M (Sum.inl r) := by
  constructor
  · rintro ⟨hrow, hbox, hy⟩ r
    rw [p2Mat_mulVec_inl]
    rcases r with (k | k) | ((⟨k, n⟩ | ⟨k, n⟩) | (n | n)) <;> simp only [p2Rhs]
    · exact (hrow k).le
    · linarith [hrow k]
    · exact (hbox k n).2
    · linarith [(hbox k n).1]
    · exact (hy n).2
    · linarith [(hy n).1]
  · intro h
    refine ⟨fun k ↦ le_antisymm ?_ ?_, fun k n ↦ ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩
    · simpa [p2Mat_mulVec_inl, p2Rhs] using h (Sum.inl (Sum.inl k))
    · have := h (Sum.inl (Sum.inr k))
      rw [p2Mat_mulVec_inl] at this; dsimp [p2Rhs] at this; linarith
    · have := h (Sum.inr (Sum.inl (Sum.inr (k, n))))
      rw [p2Mat_mulVec_inl] at this; dsimp [p2Rhs] at this; linarith
    · simpa [p2Mat_mulVec_inl, p2Rhs] using h (Sum.inr (Sum.inl (Sum.inl (k, n))))
    · have := h (Sum.inr (Sum.inr (Sum.inr n)))
      rw [p2Mat_mulVec_inl] at this; dsimp [p2Rhs] at this; linarith
    · simpa [p2Mat_mulVec_inl, p2Rhs] using h (Sum.inr (Sum.inr (Sum.inl n)))

private lemma p2Mat_mulVec_le_iff {K N : ℕ} (M : Fin N → ℕ) (v : P2Var K N → ℝ) :
    Matrix.mulVec p2Mat v ≤ p2Rhs M ↔ p2OfVec v ∈ relaxedFeasSet M := by
  nth_rw 1 [← p2ToVec_p2OfVec v]
  rw [relaxedFeasSet_eq_dualDomainSet_inter, Set.mem_ofPred_eq, mem_dualDomainSet_iff_p2Mat]
  refine ⟨fun h ↦ ⟨fun r ↦ h (Sum.inl r), fun n ↦ ?_⟩, fun ⟨h1, h2⟩ r ↦ ?_⟩
  · have hn := h (Sum.inr n); rwa [p2Mat_mulVec_inr] at hn
  · rcases r with r | n
    · exact h1 r
    · rw [p2Mat_mulVec_inr]; exact h2 n

private noncomputable def p2GradVec {K N : ℕ} (ω : Fin K → ℝ) (f : Fin K → Fin N → ℝ)
    (d : Fin N → ℝ) (z α β : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ) : P2Var K N → ℝ
  | Sum.inl (k, n) => α k n * ω k + z k n
  | Sum.inr n => -((∑ k : Fin K, α k n * β k n / f k n) * Real.log (1 + d n) *
      (1 + d n) ^ (yStar n - 1))

private lemma p2GradVec_dot_sub_ge {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hα : ∀ k n, 0 ≤ α k n)
    (hβ : ∀ k n, 0 ≤ β k n) (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ))
    (xStar : Fin K → Fin N → ℝ) :
    p2ReducedObj ω r f d z α β p.1 p.2 - p2ReducedObj ω r f d z α β xStar yStar ≤
      p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec p -
        p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (xStar, yStar) := by
  have hdot (q : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
      p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec q =
        (∑ k, ∑ n, q.1 k n * (α k n * ω k + z k n)) -
        ∑ n, (∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1) * q.2 n := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, p2GradVec, p2ToVec,
      sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdot p, hdot (xStar, yStar), p2ReducedObj_apply, p2ReducedObj_apply]
  have hy_bound (n : Fin N) :
      (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yStar n - 1) -
        (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (p.2 n - 1) ≤
      -((∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1) * (p.2 n - yStar n)) := by
    have h1d : 0 < 1 + d n := by linarith [hd n]
    have hpow_pos : 0 < (1 + d n) ^ (yStar n - 1) := Real.rpow_pos_of_pos h1d _
    have hq_nn : 0 ≤ ∑ k, α k n * β k n / f k n :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hα k n) (hβ k n)) (hf k n).le
    have hexp_eq : (1 + d n) ^ (p.2 n - 1) =
        (1 + d n) ^ (yStar n - 1) * Real.exp (Real.log (1 + d n) * (p.2 n - yStar n)) := by
      rw [Real.rpow_def_of_pos h1d, Real.rpow_def_of_pos h1d, ← Real.exp_add]
      congr 1; ring
    have hexp_le := Real.add_one_le_exp (Real.log (1 + d n) * (p.2 n - yStar n))
    rw [hexp_eq]
    nlinarith [mul_nonneg hq_nn hpow_pos.le]
  have hsum_y := Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hy_bound n
  have hlhs : ∑ n, ((∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yStar n - 1) -
        (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (p.2 n - 1)) =
      (∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yStar n - 1)) -
        ∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (p.2 n - 1) :=
    Finset.sum_sub_distrib _ _
  have hrhs : ∑ n, -((∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
        (1 + d n) ^ (yStar n - 1) * (p.2 n - yStar n)) =
      -(∑ n, (∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1) * p.2 n) +
        ∑ n, (∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1) * yStar n := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hlhs, hrhs] at hsum_y
  linarith

private lemma hasDerivAt_p2GradVec_seg {K N : ℕ} (ω : Fin K → ℝ) (r f : Fin K → Fin N → ℝ)
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) (xStar : Fin K → Fin N → ℝ) (yStar : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (hd : ∀ n, 0 < d n) :
    HasDerivAt
      (fun t : ℝ ↦ p2ReducedObj ω r f d z α β ((1 - t) • xStar + t • x) ((1 - t) • yStar + t • y))
      (p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (x, y) -
        p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (xStar, yStar)) 0 := by
  have hdot : p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (x, y) -
      p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (xStar, yStar) =
      (∑ k, ∑ n, (x k n - xStar k n) * (α k n * ω k + z k n)) -
      ∑ n, (∑ k, α k n * β k n / f k n) *
        (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1)) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, p2GradVec, p2ToVec]
    have hsplit (a b c d' : ℝ) : (a + b) - (c + d') = (a - c) + (b - d') := by ring
    rw [hsplit]
    have h1 : (∑ k, ∑ n, (α k n * ω k + z k n) * x k n) -
        ∑ k, ∑ n, (α k n * ω k + z k n) * xStar k n =
        ∑ k, ∑ n, (x k n - xStar k n) * (α k n * ω k + z k n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have h2 : (∑ n, -((∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1)) * y n) -
        ∑ n, -((∑ k, α k n * β k n / f k n) * Real.log (1 + d n) *
          (1 + d n) ^ (yStar n - 1)) * yStar n =
        -(∑ n, (∑ k, α k n * β k n / f k n) *
          (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1, h2, sub_eq_add_neg]
  rw [hdot]
  have hcoord (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) 0 := by
    simpa [sub_eq_add_neg, add_comm] using
      (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const a).fun_add
        ((hasDerivAt_id 0).mul_const b)
  have h1 : HasDerivAt (fun t : ℝ ↦
        ∑ k, ∑ n, ((1 - t) • xStar + t • x) k n * (α k n * ω k + z k n))
      (∑ k, ∑ n, (x k n - xStar k n) * (α k n * ω k + z k n)) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun n _ ↦
      (hcoord (xStar k n) (x k n)).mul_const (α k n * ω k + z k n)
  have h2 : HasDerivAt (fun t : ℝ ↦
        ∑ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1))
      (∑ n, (∑ k, α k n * β k n / f k n) *
        (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1))) 0 :=
    HasDerivAt.fun_sum fun n _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ ((1 - t) • yStar + t • y) n - 1) (y n - yStar n) 0 := by
        simpa using (hcoord (yStar n) (y n)).sub_const 1
      have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + d n) ^ (((1 - t) • yStar + t • y) n - 1))
          (Real.log (1 + d n) * (y n - yStar n) * (1 + d n) ^ (yStar n - 1)) 0 := by
        simpa using hexp.const_rpow (by linarith [hd n])
      exact hrpow.const_mul (∑ k, α k n * β k n / f k n)
  exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [p2ReducedObj_apply])

/-- **Strong duality and dual attainment for `(P2)`** via polyhedral Farkas' lemma (holds for all
feasible budgets `K ≤ ∑ n, M n`, including the boundary `K = ∑ n, M n` and `M n = 0`). -/
theorem exists_dualOpt_p2ReducedObj {K N : ℕ} (ω : Fin K → ℝ) {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) {M : Fin N → ℕ}
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hα : ∀ k n, 0 ≤ α k n)
    (hβ : ∀ k n, 0 ≤ β k n) (hKM : K ≤ ∑ n, M n) :
    ∃ pStar ∈ relaxedFeasSet (K := K) M, ∃ μStar : Fin N → ℝ,
      IsMaxOn (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) (relaxedFeasSet M) pStar ∧
      (∀ n, 0 ≤ μStar n) ∧
      (∀ p ∈ dualDomainSet M, p2ReducedObj ω r f d z α β p.1 p.2 - ∑ n, μStar n * p2Coupling n p ≤
        p2ReducedObj ω r f d z α β pStar.1 pStar.2) ∧
      ∑ n, μStar n * p2Coupling n pStar = 0 ∧
      IsMinOn (Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
          p2Coupling (dualDomainSet M)) {u | ∀ n, 0 ≤ u n} μStar ∧
      Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
          p2Coupling (dualDomainSet M) μStar =
        sSup ((fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) '' relaxedFeasSet M) := by
  obtain ⟨⟨xStar, yStar⟩, hpStar_mem, hpStar_max⟩ :=
    exists_isMaxOn_p2ReducedObj ω r f z α β hd hKM
  let cGrad := p2GradVec ω f d z α β yStar
  let δ := cGrad ⬝ᵥ p2ToVec (xStar, yStar)
  have hlin : ∀ v : P2Var K N → ℝ, Matrix.mulVec p2Mat v ≤ p2Rhs M → cGrad ⬝ᵥ v ≤ δ :=
      fun v hv ↦ by
    have hp_mem : p2OfVec v ∈ relaxedFeasSet M := (p2Mat_mulVec_le_iff M v).mp hv
    have hD := hasDerivAt_p2GradVec_seg ω r f z α β xStar yStar (p2OfVec v).1 (p2OfVec v).2 hd
    have hle : p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (p2OfVec v) -
        p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec (xStar, yStar) ≤ 0 := by
      refine le_of_tendsto hD.tendsto_slope_zero_right ?_
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))] with t ht
      have hseg_mem : ((1 - t) • xStar + t • (p2OfVec v).1,
          (1 - t) • yStar + t • (p2OfVec v).2) ∈ relaxedFeasSet M := by
        simpa [Prod.smul_mk, Prod.mk_add_mk] using
          (convex_relaxedFeasSet K M) hpStar_mem hp_mem (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have hmax_seg := isMaxOn_iff.mp hpStar_max _ hseg_mem
      rw [smul_eq_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr ?_)
      simpa only [zero_add, sub_zero, one_smul, zero_smul, add_zero] using hmax_seg
    rw [p2ToVec_p2OfVec] at hle; dsimp only [cGrad, δ]; linarith
  have hne : ∃ v : P2Var K N → ℝ, Matrix.mulVec p2Mat v ≤ p2Rhs M :=
    ⟨p2ToVec (xStar, yStar), (p2Mat_mulVec_le_iff M _).mpr
      (by simpa [p2OfVec, p2ToVec] using hpStar_mem)⟩
  obtain ⟨u, hu_nn, hu_eq, hu_rhs⟩ := (Matrix.farkas_affine hne cGrad δ).mp hlin
  let μStar : Fin N → ℝ := fun n ↦ u (Sum.inr n)
  have hμStar_nn : ∀ n, 0 ≤ μStar n := fun n ↦ hu_nn (Sum.inr n)
  have hdot_eq (q : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
      cGrad ⬝ᵥ p2ToVec q =
        (∑ r : P2DomRow K N, u (Sum.inl r) * Matrix.mulVec p2Mat (p2ToVec q) (Sum.inl r)) +
        ∑ n : Fin N, μStar n * p2Coupling n q := by
    have hu_adj : cGrad ⬝ᵥ p2ToVec q = u ⬝ᵥ Matrix.mulVec p2Mat (p2ToVec q) := by
      rw [← hu_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hu_adj, dotProduct, Fintype.sum_sum_type]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by rw [p2Mat_mulVec_inr]
  have hu_dom_rhs : (∑ r : P2DomRow K N, u (Sum.inl r) * p2Rhs M (Sum.inl r)) =
      u ⬝ᵥ p2Rhs (K := K) M := by
    simp only [dotProduct, Fintype.sum_sum_type]
    have hz : ∑ n : Fin N, u (Sum.inr n) * p2Rhs (K := K) M (Sum.inr n) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by simp only [p2Rhs, mul_zero]
    linarith
  have hcompl_le : ∑ n : Fin N, μStar n * p2Coupling n (xStar, yStar) ≤ 0 :=
    Finset.sum_nonpos fun n _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hμStar_nn n)
        ((relaxedFeasSet_eq_dualDomainSet_inter M ▸ hpStar_mem).2 n)
  have hdom_le (q : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) (hq : q ∈ dualDomainSet M) :
      (∑ r : P2DomRow K N, u (Sum.inl r) * Matrix.mulVec p2Mat (p2ToVec q) (Sum.inl r)) ≤
        u ⬝ᵥ p2Rhs M := by
    rw [← hu_dom_rhs]
    exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      ((mem_dualDomainSet_iff_p2Mat M q).mp hq r) (hu_nn (Sum.inl r))
  have hdom_pStar : (∑ r : P2DomRow K N, u (Sum.inl r) *
      Matrix.mulVec p2Mat (p2ToVec (xStar, yStar)) (Sum.inl r)) ≤ u ⬝ᵥ p2Rhs M :=
    hdom_le _ (relaxedFeasSet_eq_dualDomainSet_inter M ▸ hpStar_mem).1
  have hcompl : ∑ n : Fin N, μStar n * p2Coupling n (xStar, yStar) = 0 := by
    have hdot := hdot_eq (xStar, yStar)
    change δ = _ at hdot
    linarith
  have hsaddle : ∀ p ∈ dualDomainSet M,
      p2ReducedObj ω r f d z α β p.1 p.2 - ∑ n, μStar n * p2Coupling n p ≤
        p2ReducedObj ω r f d z α β xStar yStar := fun p hp ↦ by
    have hgrad := p2GradVec_dot_sub_ge ω r f z α β yStar hf hd hα hβ p xStar
    have hdp := hdot_eq p
    have hle_dom := hdom_le p hp
    change p2GradVec ω f d z α β yStar ⬝ᵥ p2ToVec p = _ at hdp
    change _ ≤ δ at hu_rhs
    linarith
  have hpStar_dom : (xStar, yStar) ∈ dualDomainSet M :=
    (relaxedFeasSet_eq_dualDomainSet_inter M ▸ hpStar_mem).1
  have hlag_eq :
      Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
        p2Coupling (dualDomainSet M) μStar = p2ReducedObj ω r f d z α β xStar yStar := by
    rw [Optimization.lagrangianMax_eq_of_isMaxOn hpStar_dom
        (isMaxOn_iff.mpr fun p hp ↦ by rw [hcompl, sub_zero]; exact hsaddle p hp),
      hcompl, sub_zero]
  have hopt_val :
      sSup ((fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) '' relaxedFeasSet M) =
        p2ReducedObj ω r f d z α β xStar yStar :=
    le_antisymm
      (csSup_le ⟨_, (xStar, yStar), hpStar_mem, rfl⟩ fun _ ⟨_, hp, h⟩ ↦
        h ▸ isMaxOn_iff.mp hpStar_max _ hp)
      (le_csSup ((isCompact_relaxedFeasSet K M).image
        (continuous_p2ReducedObj ω r f z α β hd)).bddAbove ⟨(xStar, yStar), hpStar_mem, rfl⟩)
  have hmin : IsMinOn (Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
      p2Coupling (dualDomainSet M)) {u | ∀ n, 0 ≤ u n} μStar := fun u hu ↦ by
    change Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
        p2Coupling (dualDomainSet M) μStar ≤
      Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
        p2Coupling (dualDomainSet M) u
    have hle := Optimization.le_lagrangianMax (isCompact_dualDomainSet K M)
      (continuous_p2ReducedObj ω r f z α β hd).continuousOn
      (fun n ↦ continuousOn_p2Coupling M n) u hpStar_dom
    have hnonpos : ∑ n : Fin N, u n * p2Coupling n (xStar, yStar) ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hu n)
          ((relaxedFeasSet_eq_dualDomainSet_inter M ▸ hpStar_mem).2 n)
    linarith
  exact ⟨(xStar, yStar), hpStar_mem, μStar, hpStar_max, hμStar_nn, hsaddle, hcompl, hmin,
    hlag_eq.trans hopt_val.symm⟩

/-! ### 3. Projected Subgradient Update, Theorem 2, Algorithm 1, and Counterexample -/

/-- Projected dual subgradient update `\eqref{eqn:subgradi}` with step size `ε₀ / (t + 1)`. -/
noncomputable def subgradDualUpdate {K N : ℕ} (ε₀ : ℝ) (t : ℕ) (μ : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (n : Fin N) : ℝ :=
  max 0 (μ n - (ε₀ / ((t : ℝ) + 1)) * (y n - ∑ k, x k n))
theorem subgradDualUpdate_def {K N : ℕ} : subgradDualUpdate (K := K) (N := N) =
    fun ε₀ (t : ℕ) μ x y n ↦ max 0 (μ n - (ε₀ / ((t : ℝ) + 1)) * (y n - ∑ k, x k n)) := by rfl
@[simp, grind =] theorem subgradDualUpdate_apply {K N : ℕ} (ε₀ : ℝ) (t : ℕ) (μ : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (n : Fin N) :
    subgradDualUpdate ε₀ t μ x y n =
      max 0 (μ n - (ε₀ / ((t : ℝ) + 1)) * (y n - ∑ k, x k n)) := by rfl

theorem subgradDualUpdate_eq_add_coupling {K N : ℕ} (ε₀ : ℝ) (t : ℕ) (μ : Fin N → ℝ)
    (x : Fin K → Fin N → ℝ) (y : Fin N → ℝ) (n : Fin N) :
    subgradDualUpdate ε₀ t μ x y n =
      max 0 (μ n + (ε₀ / ((t : ℝ) + 1)) * p2Coupling n (x, y)) := by
  simp only [subgradDualUpdate_apply, p2Coupling_apply]; ring_nf

/-- Recursive `s^ν`-averaging relation `\eqref{eqn:primalrecover1}`–`\eqref{eqn:primalrecover2}`
for a sequence `xBar : ℕ → E` over `t ≥ 1`. -/
def IsRecursivePowerAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν : ℝ) (x xBar : ℕ → E) : Prop :=
  xBar 1 = x 1 ∧ ∀ t : ℕ, 1 ≤ t →
    let w := ((t : ℝ) + 1) ^ ν / Optimization.powerWeightSum ν (t + 1)
    xBar (t + 1) = (1 - w) • xBar t + w • x (t + 1)
theorem isRecursivePowerAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ν : ℝ) (x xBar : ℕ → E) :
    IsRecursivePowerAvg ν x xBar = (xBar 1 = x 1 ∧ ∀ t : ℕ, 1 ≤ t →
      let w := ((t : ℝ) + 1) ^ ν / Optimization.powerWeightSum ν (t + 1)
      xBar (t + 1) = (1 - w) • xBar t + w • x (t + 1)) := by rfl

/-- Exact agreement of any sequence satisfying `IsRecursivePowerAvg` with
`Optimization.powerErgodicAvg ν x t` for all `t ≥ 1`. -/
theorem eq_powerErgodicAvg_of_isRecursivePowerAvg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ν : ℝ} {x xBar : ℕ → E} (hrec : IsRecursivePowerAvg ν x xBar) {t : ℕ} (ht : 1 ≤ t) :
    xBar t = Optimization.powerErgodicAvg ν x t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simp [hrec.1]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hrec.2 (k + 1) hk, ih hk,
      Optimization.powerErgodicAvg_succ ν x hk]

/-- Primal-dual trajectory of Algorithm 1 (`\label{alg:1}`) solving `(P2)` via `\eqref{eqn:xkn_op}`,
`\eqref{eqn:yn_op}`, and `\eqref{eqn:subgradi}` with recursive `s^ν`-ergodic averaging. -/
def IsP2PrimalDualTraj {K N : ℕ} (ω : Fin K → ℝ) (f : Fin K → Fin N → ℝ) (d : Fin N → ℝ)
    (z α β : Fin K → Fin N → ℝ) (M : Fin N → ℕ) (ε₀ ν : ℝ)
    (x xBar : ℕ → Fin K → Fin N → ℝ) (y yBar : ℕ → Fin N → ℝ) (μ : ℕ → Fin N → ℝ) : Prop :=
  (∀ t, 1 ≤ t → ∀ k, ∃ nStar : Fin N,
      IsMaxRevenueBS ω z α (μ t) k nStar ∧ x t k = optUserJmhVec nStar) ∧
    (∀ t, 1 ≤ t → ∀ n, y t n = optLoadDualCoord α β f d M (μ t) n) ∧
    (∀ n, 0 ≤ μ 1 n) ∧
    (∀ t, 1 ≤ t → ∀ n, μ (t + 1) n = subgradDualUpdate ε₀ t (μ t) (x t) (y t) n) ∧
    IsRecursivePowerAvg ν x xBar ∧
    IsRecursivePowerAvg ν y yBar

private lemma isP2DualSubgradTraj_of_scheme {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} {z α β : Fin K → Fin N → ℝ} {M : Fin N → ℕ} {ε₀ ν : ℝ}
    {x xBar : ℕ → Fin K → Fin N → ℝ} {y yBar : ℕ → Fin N → ℝ} {μ : ℕ → Fin N → ℝ}
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hα : ∀ k n, 0 ≤ α k n)
    (hβ : ∀ k n, 0 ≤ β k n) (hscheme : IsP2PrimalDualTraj ω f d z α β M ε₀ ν x xBar y yBar μ) :
    Optimization.IsDualSubgradTraj (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
      p2Coupling (dualDomainSet M) ε₀ (fun t ↦ (x t, y t)) μ := by
  rcases hscheme with ⟨hx_opt, hy_opt, hμ1, hμ_upd, _, _⟩
  have hμ_nn : ∀ t, 1 ≤ t → ∀ n, 0 ≤ μ t n := fun t ht n ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction m with
    | zero => exact hμ1 n
    | succ k _ => rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hμ_upd (k + 1) (by omega) n]
                  exact le_max_left _ _
  rw [Optimization.isDualSubgradTraj_def]
  refine ⟨fun t ht ↦ mem_dualDomainSet_iff.mpr ⟨fun k ↦ ?_, fun k n ↦ ?_, fun n ↦ ?_⟩,
      fun t ht ↦ isMaxOn_iff.mpr fun p' hp' ↦ ?_, hμ1, fun t ht n ↦ ?_⟩
  · obtain ⟨nStar, _, hx_eq⟩ := hx_opt t ht k
    dsimp only; rw [hx_eq]; exact (optUserJmhVec_mem_rowSimplex nStar).1
  · obtain ⟨nStar, _, hx_eq⟩ := hx_opt t ht k
    dsimp only; rw [hx_eq]; exact (optUserJmhVec_mem_rowSimplex nStar).2 n
  · dsimp only; rw [hy_opt t ht n]
    exact (isMaxOn_optLoadDualCoord M (fun k ↦ hf k n) (hd n)
      (fun k ↦ hα k n) (fun k ↦ hβ k n) (hμ_nn t ht n)).1
  · rcases mem_dualDomainSet_iff.mp hp' with ⟨hrow', hbox', hy'⟩
    have hsub (p : (Fin K → Fin N → ℝ) × (Fin N → ℝ)) :
        p2ReducedObj ω r f d z α β p.1 p.2 - ∑ n, μ t n * p2Coupling n p =
          (∑ k, ∑ n, p.1 k n * jmhRevenue ω z α (μ t) k n) +
          ∑ n, dualXiTerm α β f d (μ t n) n (p.2 n) := by
      simp only [p2ReducedObj_apply, p2Coupling_apply, jmhRevenue_apply, dualXiTerm_apply,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun n k ↦ μ t n * p.1 k n)]
      have hsumC : (∑ k, ∑ n, p.1 k n * μ t n) = ∑ y, ∑ x, μ t x * p.1 y x :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsumC]; ring
    rw [hsub p', hsub (x t, y t)]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun n _ ↦ ?_)
    · obtain ⟨nStar, hnStar, hx_eq⟩ := hx_opt t ht k
      dsimp only; rw [hx_eq]
      exact isMaxOn_iff.mp (dualPhi_eq_of_isMaxRevenueBS hnStar).2.1 _ ⟨hrow' k, hbox' k⟩
    · dsimp only; rw [hy_opt t ht n]
      exact (isMaxOn_optLoadDualCoord M (fun k ↦ hf k n) (hd n)
        (fun k ↦ hα k n) (fun k ↦ hβ k n) (hμ_nn t ht n)).2.1 (hy' n)
  · rw [hμ_upd t ht n, subgradDualUpdate_eq_add_coupling]

/-- Uniqueness of the optimal BS load vector `y*` in `(P2)` whenever every BS has
`0 < dualLoadCoeff α β f d n`. -/
theorem unique_y_on_primalOptSet_of_pos_loadCoeff {K N : ℕ} (ω : Fin K → ℝ)
    {r f : Fin K → Fin N → ℝ} {d : Fin N → ℝ} (z α β : Fin K → Fin N → ℝ) {M : Fin N → ℕ}
    (hd : ∀ n, 0 < d n) (hq : ∀ n, 0 < dualLoadCoeff α β f d n) (hKM : K ≤ ∑ n, M n) :
    ∃ yStar : Fin N → ℝ, ∀ p ∈ Optimization.primalOptSet
        (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2ReducedObj ω r f d z α β p.1 p.2)
        p2Coupling (dualDomainSet M), p.2 = yStar := by
  obtain ⟨⟨x₀, yStar⟩, hp₀_mem, hp₀_max⟩ :=
    exists_isMaxOn_p2ReducedObj ω r f z α β hd hKM
  refine ⟨yStar, fun ⟨x, y⟩ hp ↦ ?_⟩
  rw [Optimization.primalOptSet_def, Set.mem_sep_iff] at hp
  have hp_feas : (x, y) ∈ relaxedFeasSet M :=
    (relaxedFeasSet_eq_dualDomainSet_inter M).symm ▸ ⟨hp.1, hp.2.1⟩
  have hobj_eq : p2ReducedObj ω r f d z α β x y = p2ReducedObj ω r f d z α β x₀ yStar := by
    have hset : {w : (Fin K → Fin N → ℝ) × (Fin N → ℝ) |
        w ∈ dualDomainSet M ∧ ∀ j : Fin N, p2Coupling j w ≤ 0} = relaxedFeasSet M := by
      ext w; simp [relaxedFeasSet_eq_dualDomainSet_inter]
    rw [hp.2.2, hset]
    exact le_antisymm
      (csSup_le ⟨_, (x₀, yStar), hp₀_mem, rfl⟩ fun _ ⟨_, hq, h⟩ ↦
        h ▸ isMaxOn_iff.mp hp₀_max _ hq)
      (le_csSup ((isCompact_relaxedFeasSet K M).image
        (continuous_p2ReducedObj ω r f z α β hd)).bddAbove ⟨(x₀, yStar), hp₀_mem, rfl⟩)
  by_contra hne
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, y n₀ ≠ yStar n₀ := by by_contra h; push Not at h; exact hne (funext h)
  let xMid : Fin K → Fin N → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀
  let yMid : Fin N → ℝ := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar
  have hmid_mem : (xMid, yMid) ∈ relaxedFeasSet M := by
    simpa [xMid, yMid, Prod.smul_mk, Prod.mk_add_mk] using
      (convex_relaxedFeasSet K M) hp_feas hp₀_mem (by norm_num) (by norm_num) (by norm_num)
  have hstrict :
      (1 / 2 : ℝ) * p2ReducedObj ω r f d z α β x y +
        (1 / 2 : ℝ) * p2ReducedObj ω r f d z α β x₀ yStar <
      p2ReducedObj ω r f d z α β xMid yMid := by
    have hL : ∀ n, (∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yMid n - 1) ≤
        (1 / 2 : ℝ) * ((∑ k, α k n * β k n / f k n) * (1 + d n) ^ (y n - 1)) +
        (1 / 2 : ℝ) * ((∑ k, α k n * β k n / f k n) * (1 + d n) ^ (yStar n - 1)) := fun n ↦ by
      have hsc := dualXiTerm_strictConcaveOn (μn := 0) (hd n) (hq n)
      have hc := hsc.concaveOn.2 (Set.mem_univ (y n)) (Set.mem_univ (yStar n))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [dualXiTerm_apply, zero_mul, zero_sub, smul_eq_mul] at hc
      change _ ≤ _; dsimp only [yMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hL_n₀ : (∑ k, α k n₀ * β k n₀ / f k n₀) * (1 + d n₀) ^ (yMid n₀ - 1) <
        (1 / 2 : ℝ) * ((∑ k, α k n₀ * β k n₀ / f k n₀) * (1 + d n₀) ^ (y n₀ - 1)) +
        (1 / 2 : ℝ) * ((∑ k, α k n₀ * β k n₀ / f k n₀) * (1 + d n₀) ^ (yStar n₀ - 1)) := by
      have hsc := dualXiTerm_strictConcaveOn (μn := 0) (hd n₀) (hq n₀)
      have hc := hsc.2 (Set.mem_univ (y n₀)) (Set.mem_univ (yStar n₀)) hn₀
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [dualXiTerm_apply, zero_mul, zero_sub, smul_eq_mul] at hc
      change _ < _; dsimp only [yMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hsum_lt := Finset.sum_lt_sum (fun n _ ↦ hL n) ⟨n₀, Finset.mem_univ n₀, hL_n₀⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
    have hx_split :
        ∑ k, ∑ n, xMid k n * (α k n * ω k + z k n) =
          (1 / 2 : ℝ) * ∑ k, ∑ n, x k n * (α k n * ω k + z k n) +
          (1 / 2 : ℝ) * ∑ k, ∑ n, x₀ k n * (α k n * ω k + z k n) := by
      simp only [xMid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
    simp only [p2ReducedObj_apply] at *
    linarith
  have hmid_le := isMaxOn_iff.mp hp₀_max _ hmid_mem
  dsimp only at hmid_le
  linarith

/-- **Theorem 2 (`\label{theorem2}`, repaired sharp convergence)**:
Under `IsP2PrimalDualTraj` with `ε₀ > 0`, `ν > 0`, `0 < N`, and `K ≤ ∑ M`:
1. Dual iterates `μ^t` converge to an optimal dual minimizer `μLim ≥ 0` of `p2DualFun`.
2. Ergodic averages `(x̄^t, ȳ^t)` remain in `dualDomainSet M`, achieve asymptotic coupling
   feasibility and objective optimality for `(P2)`, and every subsequential cluster point
   solves `(P2)`.
3. Whenever `∀ n, 0 < dualLoadCoeff α β f d n`, `ȳ^t` converges pointwise to the unique optimal
   load vector `y*`. -/
theorem theorem2_primal_recovery {K N : ℕ} {ω : Fin K → ℝ} {r f : Fin K → Fin N → ℝ}
    {d : Fin N → ℝ} {z α β : Fin K → Fin N → ℝ} {M : Fin N → ℕ} {ε₀ ν : ℝ}
    {x xBar : ℕ → Fin K → Fin N → ℝ} {y yBar : ℕ → Fin N → ℝ} {μ : ℕ → Fin N → ℝ}
    (hf : ∀ k n, 0 < f k n) (hd : ∀ n, 0 < d n) (hα : ∀ k n, 0 ≤ α k n)
    (hβ : ∀ k n, 0 ≤ β k n) (hN : 0 < N) (hKM : K ≤ ∑ n, M n) (hε₀ : 0 < ε₀) (hν : 0 < ν)
    (hscheme : IsP2PrimalDualTraj ω f d z α β M ε₀ ν x xBar y yBar μ) :
    let optVal := sSup ((fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦
      p2ReducedObj ω r f d z α β p.1 p.2) '' relaxedFeasSet M)
    (∃ μLim : Fin N → ℝ, (∀ n, 0 ≤ μLim n) ∧
      IsMinOn (p2DualFun ω r f d z α β M) {u | ∀ n, 0 ≤ u n} μLim ∧
      Tendsto μ atTop (𝓝 μLim)) ∧
    (∀ t, 1 ≤ t → (xBar t, yBar t) ∈ dualDomainSet M) ∧
    (∀ n, Tendsto (fun t ↦ max 0 (p2Coupling n (xBar t, yBar t))) atTop (𝓝 0)) ∧
    Tendsto (fun t ↦ p2ReducedObj ω r f d z α β (xBar t) (yBar t)) atTop (𝓝 optVal) ∧
    (∀ (xInf : Fin K → Fin N → ℝ) (yInf : Fin N → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun k ↦ (xBar (φ k), yBar (φ k))) atTop (𝓝 (xInf, yInf)) →
      (xInf, yInf) ∈ relaxedFeasSet M ∧
      IsMaxOn (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) (relaxedFeasSet M) (xInf, yInf)) ∧
    ((∀ n, 0 < dualLoadCoeff α β f d n) →
      ∃ yStar : Fin N → ℝ,
        (∀ p ∈ relaxedFeasSet (K := K) M,
          IsMaxOn (fun q ↦ p2ReducedObj ω r f d z α β q.1 q.2) (relaxedFeasSet M) p → p.2 = yStar) ∧
        Tendsto yBar atTop (𝓝 yStar)) := by
  intro optVal
  have htraj := isP2DualSubgradTraj_of_scheme (r := r) hf hd hα hβ hscheme
  obtain ⟨_, _, μStar, _, hμStar_nn, _, _, hμStar_min, hstrong⟩ :=
    exists_dualOpt_p2ReducedObj ω z α β hf hd hα hβ hKM (r := r)
  have hX_ne := nonempty_dualDomainSet_of_pos K M hN
  have hX_cp := isCompact_dualDomainSet K M
  have hX_cvx := convex_dualDomainSet K M
  have hf_cont := (continuous_p2ReducedObj ω r f z α β hd).continuousOn (s := dualDomainSet M)
  have hf_conc : ConcaveOn ℝ (dualDomainSet M)
      (fun p : (Fin K → Fin N → ℝ) × (Fin N → ℝ) ↦ p2ReducedObj ω r f d z α β p.1 p.2) :=
    ⟨hX_cvx, fun p _ q _ a b ha hb hab ↦
      (concaveOn_p2ReducedObj ω r f d z α β hf hd hα hβ).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hg_cont : ∀ n, ContinuousOn (p2Coupling (K := K) n) (dualDomainSet M) :=
    continuousOn_p2Coupling M
  have hg_cvx : ∀ n, ConvexOn ℝ (dualDomainSet (K := K) M) (p2Coupling n) :=
    convexOn_p2Coupling K M
  have hmin : ∃ μS : Fin N → ℝ, (∀ n, 0 ≤ μS n) ∧
      IsMinOn (Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
          p2Coupling (dualDomainSet M)) {u | ∀ n, 0 ≤ u n} μS ∧
      Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
          p2Coupling (dualDomainSet M) μS =
        sSup ((fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2) ''
          {z ∈ dualDomainSet M | ∀ n, p2Coupling n z ≤ 0}) :=
    ⟨μStar, hμStar_nn, hμStar_min, by rwa [← relaxedFeasSet_eq_dualDomainSet_inter]⟩
  obtain ⟨μLim, hμLim_nn, hμLim_min, hμ_lim⟩ :=
    Optimization.tendsto_dual_of_isDualSubgradTraj hX_ne hX_cp hf_cont hg_cont hε₀
      ⟨μStar, hμStar_nn, hμStar_min⟩ htraj
  have hμLim_dual : IsMinOn (p2DualFun ω r f d z α β M) {u | ∀ n, 0 ≤ u n} μLim :=
    fun u hu ↦ by
      change p2DualFun ω r f d z α β M μLim ≤ p2DualFun ω r f d z α β M u
      rw [← lagrangianMax_eq_p2DualFun ω r f z α β M hf hd hα hβ hμLim_nn hN,
        ← lagrangianMax_eq_p2DualFun ω r f z α β M hf hd hα hβ hu hN]
      exact hμLim_min hu
  obtain ⟨hfeas, hobj, hclust⟩ := Optimization.tendsto_powerErgodicAvg_feas_and_obj
    hX_ne hX_cp hX_cvx hf_cont hf_conc hg_cont hg_cvx hε₀ hν hmin htraj
  have heq_avg : ∀ t, 1 ≤ t →
      (xBar t, yBar t) = Optimization.powerErgodicAvg ν (fun s ↦ (x s, y s)) t := by
    intro t ht
    have hrec_prod : IsRecursivePowerAvg ν (fun s ↦ (x s, y s)) (fun s ↦ (xBar s, yBar s)) :=
      ⟨Prod.ext hscheme.2.2.2.2.1.1 hscheme.2.2.2.2.2.1, fun s hs ↦
        Prod.ext (hscheme.2.2.2.2.1.2 s hs) (hscheme.2.2.2.2.2.2 s hs)⟩
    exact eq_powerErgodicAvg_of_isRecursivePowerAvg hrec_prod ht
  have hev_avg : ∀ᶠ t in atTop,
      (xBar t, yBar t) = Optimization.powerErgodicAvg ν (fun s ↦ (x s, y s)) t :=
    eventually_atTop.mpr ⟨1, heq_avg⟩
  refine ⟨⟨μLim, hμLim_nn, hμLim_dual, hμ_lim⟩, fun t ht ↦ ?_, fun n ↦ ?_, ?_,
      fun xInf yInf φ hφ_mono hφ_lim ↦ ?_, fun hq ↦ ?_⟩
  · rw [heq_avg t ht]
    exact Optimization.powerErgodicAvg_mem hX_cvx ht fun s hs ↦ htraj.mem (Finset.mem_Icc.mp hs).1
  · exact (hfeas n).congr' (hev_avg.mono fun t ht ↦ by rw [← ht])
  · rw [← relaxedFeasSet_eq_dualDomainSet_inter] at hobj
    exact hobj.congr' (hev_avg.mono fun t ht ↦ by rw [← ht])
  · have hφ_avg : Tendsto (fun k ↦ Optimization.powerErgodicAvg ν (fun s ↦ (x s, y s)) (φ k))
        atTop (𝓝 (xInf, yInf)) := by
      refine hφ_lim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      exact heq_avg (φ k) (hk.trans (hφ_mono.id_le k))
    have hopt := hclust (xInf, yInf) φ hφ_mono hφ_avg
    rw [Optimization.primalOptSet_def, Set.mem_sep_iff, ← relaxedFeasSet_eq_dualDomainSet_inter]
      at hopt
    refine ⟨relaxedFeasSet_eq_dualDomainSet_inter M ▸ ⟨hopt.1, hopt.2.1⟩,
      isMaxOn_iff.mpr fun p hp ↦ ?_⟩
    rw [hopt.2.2]
    exact le_csSup ((isCompact_relaxedFeasSet K M).image
      (continuous_p2ReducedObj ω r f z α β hd)).bddAbove ⟨p, hp, rfl⟩
  · obtain ⟨yStar, hyStar⟩ :=
      unique_y_on_primalOptSet_of_pos_loadCoeff (r := r) ω z α β hd hq hKM
    have hπ := Optimization.tendsto_comp_powerErgodicAvg_of_eqOn (π := Prod.snd) (v₀ := yStar)
      hX_ne hX_cp hX_cvx hf_cont hf_conc hg_cont hg_cvx hε₀ hν hmin htraj
      continuous_snd.continuousOn hyStar
    refine ⟨yStar, fun p hp hmax ↦ hyStar p ?_, hπ.congr' (hev_avg.mono fun t ht ↦ by
      change (Optimization.powerErgodicAvg ν (fun s ↦ (x s, y s)) t).2 = yBar t; rw [← ht])⟩
    rw [Optimization.primalOptSet_def, Set.mem_sep_iff, ← relaxedFeasSet_eq_dualDomainSet_inter]
    refine ⟨(relaxedFeasSet_eq_dualDomainSet_inter M ▸ hp).1,
      (relaxedFeasSet_eq_dualDomainSet_inter M ▸ hp).2, ?_⟩
    exact le_antisymm
      (le_csSup ((isCompact_relaxedFeasSet K M).image
        (continuous_p2ReducedObj ω r f z α β hd)).bddAbove ⟨p, hp, rfl⟩)
      (csSup_le ⟨_, p, hp, rfl⟩ fun _ ⟨_, hq', h⟩ ↦ h ▸ isMaxOn_iff.mp hmax _ hq')

private lemma nat_log_osc_bounds (k : ℕ) :
    let c : ℕ → ℝ := fun s ↦ if Nat.log 2 s % 2 = 0 then 1 else 0
    (3 / 4 : ℝ) ≤ (∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 1) - 1), (s : ℝ) * c s) /
        ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 1) - 1), (s : ℝ) ∧
      (∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 2) - 1), (s : ℝ) * c s) /
        ∑ s ∈ Finset.Icc (1 : ℕ) (2 ^ (2 * k + 2) - 1), (s : ℝ) < 1 / 4 := by
  intro c
  have hsum (n : ℕ) : ∑ s ∈ Finset.Icc 1 n, (s : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    induction n with | zero => simp | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have hsplit (h : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (2 * M - 1), h s =
      (∑ s ∈ Finset.Icc 1 (M - 1), h s) + ∑ s ∈ Finset.Icc M (2 * M - 1), h s := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]; congr 1; ext s; simp [Finset.mem_Icc]; omega
  have hlog (m s : ℕ) (hlo : 2 ^ m ≤ s) (hhi : s < 2 ^ (m + 1)) : Nat.log 2 s = m :=
    have hs0 : s ≠ 0 := by have := Nat.one_le_two_pow (n := m); omega
    Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow one_lt_two hs0).mpr hhi))
      ((Nat.le_log_iff_pow_le one_lt_two hs0).mpr hlo)
  have h2M (M : ℕ) (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (2 * M - 1), (s : ℝ) =
      (2 * (M : ℝ) - 1) * (M : ℝ) := by rw [hsum, Nat.cast_sub (by omega)]; push_cast; ring
  have hM1 (M : ℕ) (hM : 1 ≤ M) : ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) =
      ((M : ℝ) - 1) * (M : ℝ) / 2 := by rw [hsum, Nat.cast_sub hM, Nat.cast_one]; ring
  refine ⟨?_, ?_⟩
  · let M := 2 ^ (2 * k); have h1 : 1 ≤ M := Nat.one_le_two_pow
    have hMc : (1 : ℝ) ≤ M := by exact_mod_cast h1
    rw [show 2 ^ (2 * k + 1) = 2 * M by dsimp [M]; ring, h2M M h1, le_div_iff₀ (by nlinarith)]
    have hlow : ∑ s ∈ Finset.Icc M (2 * M - 1), (s : ℝ) ≤ ∑ s ∈ Finset.Icc 1 (2 * M - 1),
        (s : ℝ) * c s := (Finset.sum_congr rfl fun s hs ↦ by
      rw [Finset.mem_Icc] at hs; simp [c, hlog (2 * k) s hs.1 (by omega)]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
        fun s _ _ ↦ by dsimp [c]; split_ifs <;> positivity)
    have hs := hsplit (fun s ↦ (s : ℝ)) h1; rw [h2M M h1, hM1 M h1] at hs; linarith
  · let M := 2 ^ (2 * k + 1); have h1 : 1 ≤ M := Nat.one_le_two_pow
    have hMc : (1 : ℝ) ≤ M := by exact_mod_cast h1
    rw [show 2 ^ (2 * k + 2) = 2 * M by dsimp [M]; ring, h2M M h1, div_lt_iff₀ (by nlinarith)]
    have hs := hsplit (fun s ↦ (s : ℝ) * c s) h1
    have ht0 : ∑ s ∈ Finset.Icc M (2 * M - 1), (s : ℝ) * c s = 0 := Finset.sum_eq_zero fun s hs ↦
      by rw [Finset.mem_Icc] at hs; simp [c, hlog (2 * k + 1) s hs.1 (by omega)]
    have hhd : ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) * c s ≤ ∑ s ∈ Finset.Icc 1 (M - 1), (s : ℝ) :=
      Finset.sum_le_sum fun s _ ↦ by dsimp [c]; split_ifs <;> linarith
    rw [ht0, add_zero] at hs; rw [hM1 M h1] at hhd; nlinarith

/-- **Theorem 2 (`\label{theorem2}`) pointwise `x`-convergence counterexample**: on a symmetric
`K = 2, N = 2` MEC instance with `q_n > 0` (`paperOptLoadFormula` valid) and optimal dual multiplier
initialization, `μ^t` is stationary and `ȳ^t → y*`, yet tie-breaking in `\eqref{eqn:xkn_op}` causes
`x̄^t` to oscillate infinitely often between `≤ 1/4` and `≥ 3/4`. -/
theorem theorem2_pointwise_x_counterexample :
    let ω : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let d : Fin 2 → ℝ := ![1, 1]
    let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let α : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let M : Fin 2 → ℕ := ![2, 2]
    ∃ (x xBar : ℕ → Fin 2 → Fin 2 → ℝ) (y yBar : ℕ → Fin 2 → ℝ) (μ : ℕ → Fin 2 → ℝ),
      (∀ t, 1 ≤ t → ∀ n, 0 < dualLoadCoeff α β f d n ∧
        y t n = paperOptLoadFormula (dualLoadCoeff α β f d n) (d n) (M n) (μ t n)) ∧
      IsP2PrimalDualTraj ω f d z α β M 1 1 x xBar y yBar μ ∧
      Tendsto yBar atTop (𝓝 ![1, 1]) ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ≤ xBar (2 ^ (2 * k + 1) - 1) 0 0 ∧
        xBar (2 ^ (2 * k + 2) - 1) 0 0 < 1 / 4) ∧
      ¬ ∃ xLim : Fin 2 → Fin 2 → ℝ, Tendsto xBar atTop (𝓝 xLim) := by
  intro ω f d z α β M
  let μStar : Fin 2 → ℝ := fun _ ↦ 2 * Real.log 2
  let yStar : Fin 2 → ℝ := ![1, 1]
  let c : ℕ → ℝ := fun s ↦ if Nat.log 2 s % 2 = 0 then 1 else 0
  let x : ℕ → Fin 2 → Fin 2 → ℝ := fun s k ↦
    if Nat.log 2 s % 2 = 0 then optUserJmhVec k else optUserJmhVec (1 - k)
  let xBar := Optimization.powerErgodicAvg 1 x
  let y : ℕ → Fin 2 → ℝ := fun _ ↦ yStar
  let yBar := Optimization.powerErgodicAvg 1 y
  let μ : ℕ → Fin 2 → ℝ := fun _ ↦ μStar
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : ∀ n, dualLoadCoeff α β f d n = 2 * Real.log 2 := fun n ↦ by
    fin_cases n <;> (simp only [dualLoadCoeff_apply, α, β, f, d, Fin.sum_univ_two]; norm_num)
  have hqpos : ∀ n, 0 < dualLoadCoeff α β f d n := fun n ↦ by rw [hq n]; positivity
  have hy_paper : ∀ n, paperOptLoadFormula (dualLoadCoeff α β f d n) (d n) (M n) (μStar n) =
      yStar n := fun n ↦ by
    rw [hq n, paperOptLoadFormula_def]; dsimp only
    have hd1 : 1 + d n = 2 := by fin_cases n <;> norm_num [d]
    have hM2 : (M n : ℝ) = 2 := by fin_cases n <;> norm_num [M]
    have hnot : ¬ (μStar n < (2 * Real.log 2) / (1 + d n)) := by
      rw [hd1]; dsimp only [μStar]; linarith
    rw [ite_eq_right fun h ↦ absurd h hnot]
    simp only [hd1, hM2, μStar, sub_self, zero_div, zero_add]
    fin_cases n <;> norm_num [yStar]
  have hy_opt : ∀ t, 1 ≤ t → ∀ n, y t n = optLoadDualCoord α β f d M (μ t) n := fun t _ n ↦ by
    rw [optLoadDualCoord_eq_paperOptLoadFormula M (μ t) (hqpos n)]
    exact (hy_paper n).symm
  have hcol_x (s : ℕ) (n : Fin 2) : ∑ k : Fin 2, x s k n = 1 := by
    fin_cases n <;> dsimp only [x] <;> split_ifs <;>
      simp only [Fin.sum_univ_two, optUserJmhVec_apply] <;> norm_num
  have hμ_upd (t : ℕ) (_ht : 1 ≤ t) (n : Fin 2) :
      μ (t + 1) n = subgradDualUpdate 1 t (μ t) (x t) (y t) n := by
    have hy1 : y t n = 1 := by fin_cases n <;> simp [y, yStar]
    rw [subgradDualUpdate_apply, hy1, hcol_x t n, sub_self, mul_zero, sub_zero]
    exact (max_eq_right (by dsimp [μ, μStar]; positivity)).symm
  have hx_opt (t : ℕ) (_ : 1 ≤ t) (k : Fin 2) : ∃ nStar : Fin 2,
      IsMaxRevenueBS ω z α (μ t) k nStar ∧ x t k = optUserJmhVec nStar := by
    have hrev_eq (n₁ n₂ : Fin 2) :
        jmhRevenue ω z α (μ t) k n₁ = jmhRevenue ω z α (μ t) k n₂ := by
      fin_cases k <;> fin_cases n₁ <;> fin_cases n₂ <;> simp [jmhRevenue, ω, z, α, μ, μStar]
    by_cases hlog : Nat.log 2 t % 2 = 0
    · exact ⟨k, fun n ↦ (hrev_eq n k).le, by simp [x, hlog]⟩
    · exact ⟨1 - k, fun n ↦ (hrev_eq n (1 - k)).le, by simp [x, hlog]⟩
  have hrec_x : IsRecursivePowerAvg 1 x xBar :=
    ⟨by simp [xBar], fun t ht ↦ Optimization.powerErgodicAvg_succ 1 x ht⟩
  have hrec_y : IsRecursivePowerAvg 1 y yBar :=
    ⟨by simp [yBar], fun t ht ↦ Optimization.powerErgodicAvg_succ 1 y ht⟩
  have hyBar_const : ∀ t, 1 ≤ t → yBar t = yStar := fun t ht ↦ by
    rw [show yBar t = Optimization.powerErgodicAvg 1 y t from rfl,
      Optimization.powerErgodicAvg_eq_sum_div 1 y ht]
    have hsum1 : (∑ s ∈ Finset.Icc 1 t, ((s : ℝ) ^ (1 : ℝ) / Optimization.powerWeightSum 1 t)) =
        1 := by
      rw [← Finset.sum_div, ← Optimization.powerWeightSum_def,
        div_self (Optimization.powerWeightSum_pos ht).ne']
    simp only [y, ← Finset.sum_smul, hsum1, one_smul]
  have hx00 (t : ℕ) (ht : 1 ≤ t) : xBar t 0 0 =
      (∑ s ∈ Finset.Icc 1 t, (s : ℝ) * c s) / ∑ s ∈ Finset.Icc 1 t, (s : ℝ) := by
    have hS : Optimization.powerWeightSum 1 t = ∑ s ∈ Finset.Icc 1 t, (s : ℝ) :=
      (Optimization.powerWeightSum_def 1 t).trans (Finset.sum_congr rfl fun s _ ↦ Real.rpow_one _)
    have hx_eq (s : ℕ) : x s 0 0 = c s := by
      dsimp only [x, c]; split_ifs <;> simp [optUserJmhVec_apply]
    have hx_eval : (Optimization.powerErgodicAvg 1 x t) 0 0 =
        (Optimization.powerWeightSum 1 t)⁻¹ *
          ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (1 : ℝ) * x s 0 0 := by
      rw [Optimization.powerErgodicAvg_of_pos 1 x ht]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [show xBar t 0 0 = (Optimization.powerErgodicAvg 1 x t) 0 0 from rfl, hx_eval, hS,
      inv_mul_eq_div]
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by rw [Real.rpow_one, hx_eq s]
  have hosc (k : ℕ) : (3 / 4 : ℝ) ≤ xBar (2 ^ (2 * k + 1) - 1) 0 0 ∧
      xBar (2 ^ (2 * k + 2) - 1) 0 0 < 1 / 4 := by
    rw [hx00 _ (Nat.le_sub_of_add_le (Nat.one_lt_two_pow (by omega))),
      hx00 _ (Nat.le_sub_of_add_le (Nat.one_lt_two_pow (by omega)))]
    exact nat_log_osc_bounds k
  refine ⟨x, xBar, y, yBar, μ, fun t ht n ↦ ⟨hqpos n, (hy_opt t ht n).trans
    (optLoadDualCoord_eq_paperOptLoadFormula M (μ t) (hqpos n))⟩,
    ⟨hx_opt, hy_opt, fun n ↦ by dsimp [μ, μStar]; positivity, hμ_upd, hrec_x, hrec_y⟩,
    tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨1, hyBar_const⟩), hosc, ?_⟩
  rintro ⟨xLim, hlim⟩
  have hlim00 : Tendsto (fun t ↦ xBar t 0 0) atTop (𝓝 (xLim 0 0)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) 0)) 0
  have hsub (m : ℕ → ℕ) (hm : ∀ k, k ≤ m k) : Tendsto (fun k ↦ xBar (m k) 0 0)
      atTop (𝓝 (xLim 0 0)) := hlim00.comp (tendsto_atTop_mono hm tendsto_id)
  linarith [ge_of_tendsto (hsub _ fun k ↦ by have := Nat.lt_two_pow_self (n := 2 * k + 1); omega)
      (Eventually.of_forall fun k ↦ (hosc k).1),
    le_of_tendsto (hsub _ fun k ↦ by have := Nat.lt_two_pow_self (n := 2 * k + 2); omega)
      (Eventually.of_forall fun k ↦ (hosc k).2.le)]

/-! ### 4. Concrete `K = 2, N = 2` Non-Vacuity Witness -/

/-- Concrete `K = 2, N = 2` witness confirming joint satisfiability of `p2DualFun` decomposition,
`exists_dualOpt_p2ReducedObj` strong duality, and `theorem2_primal_recovery` convergence. -/
theorem sampleTwoCell_dualDecomposition_nonvacuity :
    let ω : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let f : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    let d : Fin 2 → ℝ := ![1, 1]
    let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let α : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let M : Fin 2 → ℕ := ![2, 2]
    let μStar : Fin 2 → ℝ := fun _ ↦ Real.log 2
    let xStar : Fin 2 → Fin 2 → ℝ := fun k n ↦ if k = n then 1 else 0
    let yStar : Fin 2 → ℝ := ![1, 1]
    (∀ n, 0 < dualLoadCoeff α β f d n) ∧
      Optimization.lagrangianMax (fun p ↦ p2ReducedObj ω r f d z α β p.1 p.2)
        p2Coupling (dualDomainSet M) μStar = p2DualFun ω r f d z α β M μStar ∧
      (∃ p ∈ relaxedFeasSet (K := 2) M, ∃ μS : Fin 2 → ℝ,
        IsMaxOn (fun q ↦ p2ReducedObj ω r f d z α β q.1 q.2) (relaxedFeasSet M) p ∧
        (∀ n, 0 ≤ μS n) ∧
        IsMinOn (p2DualFun ω r f d z α β M) {u | ∀ n, 0 ≤ u n} μS ∧
        p2DualFun ω r f d z α β M μS =
          sSup ((fun q ↦ p2ReducedObj ω r f d z α β q.1 q.2) '' relaxedFeasSet M)) ∧
      IsP2PrimalDualTraj ω f d z α β M 1 1 (fun _ ↦ xStar) (fun _ ↦ xStar)
        (fun _ ↦ yStar) (fun _ ↦ yStar) (fun _ ↦ μStar) ∧
      Tendsto (fun _ : ℕ ↦ yStar) atTop (𝓝 ![1, 1]) := by
  intro ω r f d z α β M μStar xStar yStar
  have hf : ∀ k n, 0 < f k n := fun _ _ ↦ by norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  have hα : ∀ k n, 0 ≤ α k n := fun _ _ ↦ by norm_num [α]
  have hβ : ∀ k n, 0 ≤ β k n := fun _ _ ↦ by norm_num [β]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμ_nn : ∀ n, 0 ≤ μStar n := fun _ ↦ hlog2.le
  have hq : ∀ n, dualLoadCoeff α β f d n = Real.log 2 := fun n ↦ by
    fin_cases n <;> (simp only [dualLoadCoeff_apply, α, β, f, d, Fin.sum_univ_two]; norm_num)
  have hqpos : ∀ n, 0 < dualLoadCoeff α β f d n := fun n ↦ by rw [hq n]; exact hlog2
  have hlag := lagrangianMax_eq_p2DualFun ω r f (d := d) z α β M hf hd hα hβ hμ_nn (by decide)
  obtain ⟨p, hp_mem, μS, hp_max, hμS_nn, _, _, hμS_min, hstrong⟩ :=
    exists_dualOpt_p2ReducedObj (r := r) (M := M) ω z α β hf hd hα hβ
      (by norm_num [M, Fin.sum_univ_two])
  have hμS_dual_min : IsMinOn (p2DualFun ω r f d z α β M) {u | ∀ n, 0 ≤ u n} μS :=
    fun u hu ↦ by
      change p2DualFun ω r f d z α β M μS ≤ p2DualFun ω r f d z α β M u
      have h1 := lagrangianMax_eq_p2DualFun ω r f (d := d) z α β M hf hd hα hβ hμS_nn (by decide)
      have h2 := lagrangianMax_eq_p2DualFun ω r f (d := d) z α β M hf hd hα hβ hu (by decide)
      rw [← h1, ← h2]
      exact hμS_min hu
  have hstrong_dual : p2DualFun ω r f d z α β M μS =
      sSup ((fun q ↦ p2ReducedObj ω r f d z α β q.1 q.2) '' relaxedFeasSet M) := by
    have h1 := lagrangianMax_eq_p2DualFun ω r f (d := d) z α β M hf hd hα hβ hμS_nn (by decide)
    rw [← h1, hstrong]
  have hx_eq (k : Fin 2) : xStar k = optUserJmhVec k := by
    ext n; fin_cases k <;> fin_cases n <;> simp [xStar, optUserJmhVec]
  have hy_eq (n : Fin 2) : yStar n = optLoadDualCoord α β f d M μStar n := by
    rw [optLoadDualCoord_eq_paperOptLoadFormula M μStar (hqpos n), hq n, paperOptLoadFormula_def]
    dsimp only
    have hd1 : 1 + d n = 2 := by fin_cases n <;> norm_num [d]
    have hM2 : (M n : ℝ) = 2 := by fin_cases n <;> norm_num [M]
    have hnot : ¬ (μStar n < Real.log 2 / (1 + d n)) := by rw [hd1]; dsimp only [μStar]; linarith
    rw [ite_eq_right fun h ↦ absurd h hnot]
    simp only [hd1, hM2, μStar, sub_self, zero_div, zero_add]
    fin_cases n <;> norm_num [yStar]
  have htraj : IsP2PrimalDualTraj ω f d z α β M 1 1 (fun _ ↦ xStar) (fun _ ↦ xStar)
      (fun _ ↦ yStar) (fun _ ↦ yStar) (fun _ ↦ μStar) := by
    refine ⟨fun _ _ k ↦ ⟨k, fun n ↦ ?_, hx_eq k⟩, fun _ _ n ↦ hy_eq n, hμ_nn, fun t _ n ↦ ?_,
      ⟨rfl, fun _ _ ↦ ?_⟩, ⟨rfl, fun _ _ ↦ ?_⟩⟩
    · fin_cases k <;> fin_cases n <;> simp [jmhRevenue, ω, z, α, μStar]
    · have hc : ∑ k : Fin 2, xStar k n = 1 := by
        fin_cases n <;> simp [xStar]
      have hy1 : yStar n = 1 := by fin_cases n <;> simp [yStar]
      dsimp only
      rw [subgradDualUpdate_apply, hc, hy1, sub_self, mul_zero, sub_zero, max_eq_right (hμ_nn n)]
    · dsimp only; rw [← add_smul, sub_add_cancel, one_smul]
    · dsimp only; rw [← add_smul, sub_add_cancel, one_smul]
  exact ⟨hqpos, hlag, ⟨p, hp_mem, μS, hp_max, hμS_nn, hμS_dual_min, hstrong_dual⟩, htraj,
    tendsto_const_nhds⟩

end Papers.arxiv_2102_03036
