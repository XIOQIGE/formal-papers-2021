module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.FloatingPoint
public import Papers.arxiv_2110_08785.MECCollapse

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Interval Iteration and PCTL Reachability Model Checking

Formalizes exact rational Interval Iteration (`alg:II`, `main.tex:360-402`) in both Jacobi and
in-place Gauss–Seidel sweep forms, together with top-level PCTL reachability model checking
(`\paragraph{PCTL}`, `main.tex:403-414`) from Arnd Hartmanns, "Correct Probabilistic Model
Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`).

## Main definitions

* `RatDist.expectQ`, `MDP.transBellmanOpQ`: exact rational Bellman updates (`alg:II:Lower`–`Upper`).
* `MDP.iiInitLower`, `MDP.iiInitUpper`, `MDP.iiLowerJacobi`, `MDP.iiUpperJacobi`,
  `MDP.iiLowerGS`, `MDP.iiUpperGS`: exact rational lower/upper interval iteration sequences.
* `iiRelError`, `iiStopCond`, `iiMidpoint`, `iiLiteralReturn`: relative-error stopping test
  (`alg:II:While`), repaired midpoint return, and literal printed return (`alg:II:Return`).
* `PCTLOp`, `MDP.pctlSat`, `PCTLVerdict`, `pctlCheckInterval`: PCTL reachability semantics and
  three-valued interval evaluation (`main.tex:403-414`).

## Main results

* `MDP.iiLowerJacobi_le_optReachProb`, `MDP.optReachProb_le_iiUpperJacobi`,
  `MDP.iiLowerGS_le_optReachProb`, `MDP.optReachProb_le_iiUpperGS`: soundness invariants
  `l_k(s) ≤ p(s) ≤ u_k(s)` for all iterations `k` and states `s` (`main.tex:389`).
* `MDP.tendsto_iiLowerJacobi`, `MDP.tendsto_iiUpperJacobi`, `MDP.tendsto_iiLowerGS`,
  `MDP.tendsto_iiUpperGS`: convergence to `P_opt(◇ G)` for `min` unconditionally and for `max`
  under `NoNonTrivialEC` (or after `CollapseMECs`, `main.tex:391-396`).
* `MDP.ii_terminates_gs`, `ii_midpoint_eps_sound`: finite termination and `ε`-soundness
  `p(s_I) ∈ [(1 - ε) * p̂, (1 + ε) * p̂]` (`main.tex:400-401`).
* `alg_ii_literal_return_counterexample`: refutation of the literal printed return expression
  `(u(s_I) - l(s_I)) / 2` in `alg:II:Return` (`main.tex:378`).
* `MDP.pctlSat_iff_optReachProb`, `pctlCheckInterval_true_sound`, `pctlCheckInterval_false_sound`:
  exact reduction of PCTL reachability to `P_max`/`P_min` and soundness of interval checking.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

namespace RatDist

variable {S : Type*} [Fintype S]

/-- Exact rational expectation `∑ s, μ(s) * v(s)`. -/
def expectQ (μ : RatDist S) (v : S → ℚ) : ℚ :=
  ∑ s : S, μ s * v s

theorem expectQ_eq_sum (μ : RatDist S) (v : S → ℚ) :
    μ.expectQ v = ∑ s : S, μ s * v s := (rfl)

theorem expectQ_eq_sum_support (μ : RatDist S) (v : S → ℚ) :
    μ.expectQ v = ∑ s ∈ μ.support, μ s * v s := by
  unfold expectQ
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  rw [apply_eq_zero_of_notMem_support hs, zero_mul]

theorem expectQ_cast (μ : RatDist S) (v : S → ℚ) :
    ((μ.expectQ v : ℚ) : ℝ) = μ.expect (fun s => (v s : ℝ)) := by
  rw [expectQ_eq_sum, expect_eq_sum]
  push_cast
  rfl

@[gcongr]
theorem expectQ_mono (μ : RatDist S) {v w : S → ℚ} (h : ∀ s, v s ≤ w s) :
    μ.expectQ v ≤ μ.expectQ w := by
  unfold expectQ
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (μ.nonneg s)

theorem expectQ_const (μ : RatDist S) (c : ℚ) : μ.expectQ (fun _ => c) = c := by
  unfold expectQ
  rw [← Finset.sum_mul, μ.sum_apply_eq_one, one_mul]

theorem expectQ_nonneg (μ : RatDist S) {v : S → ℚ} (h : ∀ s, 0 ≤ v s) :
    0 ≤ μ.expectQ v := by
  rw [← μ.expectQ_const 0]
  exact μ.expectQ_mono h

theorem expectQ_le_one (μ : RatDist S) {v : S → ℚ} (h : ∀ s, v s ≤ 1) :
    μ.expectQ v ≤ 1 := by
  rw [← μ.expectQ_const 1]
  exact μ.expectQ_mono h

end RatDist

namespace MDP

variable {S : Type*} [Fintype S]

/-- Exact rational one-step transition Bellman operator (`alg:II:Lower`–`Upper`). -/
def transBellmanOpQ (M : MDP S) (opt : OptDir) (v : S → ℚ) (s : S) : ℚ :=
  match opt with
  | .max => (M.trans s).sup' (M.trans_nonempty s) (fun μ => μ.expectQ v)
  | .min => (M.trans s).inf' (M.trans_nonempty s) (fun μ => μ.expectQ v)

theorem expectQ_le_transBellmanOpQ_max (M : MDP S) (v : S → ℚ) {s : S} {μ : RatDist S}
    (hμ : μ ∈ M.trans s) : μ.expectQ v ≤ M.transBellmanOpQ .max v s :=
  Finset.le_sup' (s := M.trans s) (f := fun ν : RatDist S => ν.expectQ v) hμ

theorem transBellmanOpQ_min_le_expectQ (M : MDP S) (v : S → ℚ) {s : S} {μ : RatDist S}
    (hμ : μ ∈ M.trans s) : M.transBellmanOpQ .min v s ≤ μ.expectQ v :=
  Finset.inf'_le (s := M.trans s) (f := fun ν : RatDist S => ν.expectQ v) hμ

theorem exists_trans_eq_transBellmanOpQ (M : MDP S) (opt : OptDir) (v : S → ℚ) (s : S) :
    ∃ μ ∈ M.trans s, μ.expectQ v = M.transBellmanOpQ opt v s := by
  cases opt with
  | max =>
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image (M.trans s) (fun ν => ν.expectQ v)
      (M.trans_nonempty s)
    exact ⟨μ, hμ, le_antisymm (M.expectQ_le_transBellmanOpQ_max v hμ)
      (Finset.sup'_le (M.trans_nonempty s) _ fun ν hν => hmax ν hν)⟩
  | min =>
    obtain ⟨μ, hμ, hmin⟩ := Finset.exists_min_image (M.trans s) (fun ν => ν.expectQ v)
      (M.trans_nonempty s)
    exact ⟨μ, hμ, le_antisymm (Finset.le_inf' (M.trans_nonempty s) _ fun ν hν => hmin ν hν)
      (M.transBellmanOpQ_min_le_expectQ v hμ)⟩

theorem transBellmanOpQ_cast (M : MDP S) (opt : OptDir) (v : S → ℚ) (s : S) :
    ((M.transBellmanOpQ opt v s : ℚ) : ℝ) = M.transBellmanOp opt (fun u => (v u : ℝ)) s := by
  cases opt with
  | max =>
    apply le_antisymm
    · obtain ⟨μ, hμ, hEq⟩ := M.exists_trans_eq_transBellmanOpQ .max v s
      rw [← hEq, RatDist.expectQ_cast]
      exact M.expect_le_transBellmanOp_max _ hμ
    · obtain ⟨μ, hμ, hEq⟩ := M.exists_trans_eq_transBellmanOp .max (fun u => (v u : ℝ)) s
      rw [← hEq, ← RatDist.expectQ_cast]
      exact_mod_cast M.expectQ_le_transBellmanOpQ_max v hμ
  | min =>
    apply le_antisymm
    · obtain ⟨μ, hμ, hEq⟩ := M.exists_trans_eq_transBellmanOp .min (fun u => (v u : ℝ)) s
      rw [← hEq, ← RatDist.expectQ_cast]
      exact_mod_cast M.transBellmanOpQ_min_le_expectQ v hμ
    · obtain ⟨μ, hμ, hEq⟩ := M.exists_trans_eq_transBellmanOpQ .min v s
      rw [← hEq, RatDist.expectQ_cast]
      exact M.transBellmanOp_min_le_expect _ hμ

@[gcongr]
theorem transBellmanOpQ_mono (M : MDP S) (opt : OptDir) {v w : S → ℚ} (h : ∀ s, v s ≤ w s)
    (s : S) : M.transBellmanOpQ opt v s ≤ M.transBellmanOpQ opt w s := by
  cases opt with
  | max =>
    refine Finset.sup'_le (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (μ.expectQ_mono h) (M.expectQ_le_transBellmanOpQ_max w hμ)
  | min =>
    refine Finset.le_inf' (M.trans_nonempty s) _ fun μ hμ => ?_
    exact le_trans (M.transBellmanOpQ_min_le_expectQ v hμ) (μ.expectQ_mono h)

theorem transBellmanOpQ_nonneg (M : MDP S) (opt : OptDir) {v : S → ℚ} (hv : ∀ s, 0 ≤ v s)
    (s : S) : 0 ≤ M.transBellmanOpQ opt v s := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_transBellmanOpQ opt v s
  rw [← hμ]
  exact μ.expectQ_nonneg hv

theorem transBellmanOpQ_le_one (M : MDP S) (opt : OptDir) {v : S → ℚ} (hv : ∀ s, v s ≤ 1)
    (s : S) : M.transBellmanOpQ opt v s ≤ 1 := by
  obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_transBellmanOpQ opt v s
  rw [← hμ]
  exact μ.expectQ_le_one hv

/-- Initial lower vector `l_0` of Interval Iteration (`alg:II:InitLower`, `main.tex:368`):
`1` on `S_1`, `0` elsewhere. -/
noncomputable def iiInitLower (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) : ℚ := by
  classical
  exact if s ∈ M.probOneStates G opt then 1 else 0

/-- Initial upper vector `u_0` of Interval Iteration (`alg:II:InitUpper`, `main.tex:369`):
`0` on `S_0`, `1` elsewhere. -/
noncomputable def iiInitUpper (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) : ℚ := by
  classical
  exact if s ∈ M.probZeroStates G opt then 0 else 1

theorem iiInitLower_of_mem (M : MDP S) (G : Finset S) (opt : OptDir) {s : S}
    (hs : s ∈ M.probOneStates G opt) : M.iiInitLower G opt s = 1 := by
  classical
  change (if s ∈ M.probOneStates G opt then (1 : ℚ) else 0) = 1
  simp [hs]

theorem iiInitLower_of_notMem (M : MDP S) (G : Finset S) (opt : OptDir) {s : S}
    (hs : s ∉ M.probOneStates G opt) : M.iiInitLower G opt s = 0 := by
  classical
  change (if s ∈ M.probOneStates G opt then (1 : ℚ) else 0) = 0
  simp [hs]

theorem iiInitUpper_of_mem (M : MDP S) (G : Finset S) (opt : OptDir) {s : S}
    (hs : s ∈ M.probZeroStates G opt) : M.iiInitUpper G opt s = 0 := by
  classical
  change (if s ∈ M.probZeroStates G opt then (0 : ℚ) else 1) = 0
  simp [hs]

theorem iiInitUpper_of_notMem (M : MDP S) (G : Finset S) (opt : OptDir) {s : S}
    (hs : s ∉ M.probZeroStates G opt) : M.iiInitUpper G opt s = 1 := by
  classical
  change (if s ∈ M.probZeroStates G opt then (0 : ℚ) else 1) = 1
  simp [hs]

/-- Exact Interval Iteration update operator: preserves `S_0 ∪ S_1` and applies `transBellmanOpQ`
on `S \ (S_0 ∪ S_1)` (`alg:II:Foreach`–`Upper`, `main.tex:373-375`). -/
noncomputable def iiOpQ (M : MDP S) (G : Finset S) (opt : OptDir) (v : S → ℚ) (s : S) : ℚ := by
  classical
  exact if s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt then v s
    else M.transBellmanOpQ opt v s

theorem iiOpQ_of_mem_zero (M : MDP S) (G : Finset S) (opt : OptDir) (v : S → ℚ) {s : S}
    (hs : s ∈ M.probZeroStates G opt) : M.iiOpQ G opt v s = v s := by
  classical
  unfold iiOpQ
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_left _ hs
  simp only [hmem, ↓reduceIte]

theorem iiOpQ_of_mem_one (M : MDP S) (G : Finset S) (opt : OptDir) (v : S → ℚ) {s : S}
    (hs : s ∈ M.probOneStates G opt) : M.iiOpQ G opt v s = v s := by
  classical
  unfold iiOpQ
  have hmem : s ∈ M.probZeroStates G opt ∪ M.probOneStates G opt := Finset.mem_union_right _ hs
  simp only [hmem, ↓reduceIte]

theorem iiOpQ_of_notMem (M : MDP S) (G : Finset S) (opt : OptDir) (v : S → ℚ) {s : S}
    (hs0 : s ∉ M.probZeroStates G opt) (hs1 : s ∉ M.probOneStates G opt) :
    M.iiOpQ G opt v s = M.transBellmanOpQ opt v s := by
  classical
  unfold iiOpQ
  have hnot : s ∉ M.probZeroStates G opt ∪ M.probOneStates G opt := by
    rw [Finset.mem_union]; push Not; exact ⟨hs0, hs1⟩
  simp only [hnot, ↓reduceIte]

theorem iiOpQ_mono (M : MDP S) (G : Finset S) (opt : OptDir) {v w : S → ℚ} (h : ∀ s, v s ≤ w s)
    (s : S) : M.iiOpQ G opt v s ≤ M.iiOpQ G opt w s := by
  classical
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.iiOpQ_of_mem_zero G opt v h0, M.iiOpQ_of_mem_zero G opt w h0]; exact h s
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.iiOpQ_of_mem_one G opt v h1, M.iiOpQ_of_mem_one G opt w h1]; exact h s
    · rw [M.iiOpQ_of_notMem G opt v h0 h1, M.iiOpQ_of_notMem G opt w h0 h1]
      exact M.transBellmanOpQ_mono opt h s

/-- Single-state in-place Gauss–Seidel update of `v` at state `s`. -/
noncomputable def iiUpdateStateQ (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ℚ) (s : S) : S → ℚ := by
  classical
  exact fun t => if t = s then M.iiOpQ G opt v s else v t

/-- One full in-place Gauss–Seidel sweep along state traversal list `order`. -/
noncomputable def iiStepGS (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (v : S → ℚ) : S → ℚ :=
  order.foldl (M.iiUpdateStateQ G opt) v

/-- Jacobi lower-bound iterate `l_k` of exact Interval Iteration. -/
noncomputable def iiLowerJacobi (M : MDP S) (G : Finset S) (opt : OptDir) : ℕ → S → ℚ
  | 0 => M.iiInitLower G opt
  | k + 1 => M.iiOpQ G opt (M.iiLowerJacobi G opt k)

/-- Jacobi upper-bound iterate `u_k` of exact Interval Iteration. -/
noncomputable def iiUpperJacobi (M : MDP S) (G : Finset S) (opt : OptDir) : ℕ → S → ℚ
  | 0 => M.iiInitUpper G opt
  | k + 1 => M.iiOpQ G opt (M.iiUpperJacobi G opt k)

/-- In-place Gauss–Seidel lower-bound iterate `l_k` along traversal `order` (`alg:II`). -/
noncomputable def iiLowerGS (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) :
    ℕ → S → ℚ
  | 0 => M.iiInitLower G opt
  | k + 1 => M.iiStepGS G opt order (M.iiLowerGS G opt order k)

/-- In-place Gauss–Seidel upper-bound iterate `u_k` along traversal `order` (`alg:II`). -/
noncomputable def iiUpperGS (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) :
    ℕ → S → ℚ
  | 0 => M.iiInitUpper G opt
  | k + 1 => M.iiStepGS G opt order (M.iiUpperGS G opt order k)

private theorem iiInitLower_le_iiOpQ (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.iiInitLower G opt s ≤ M.iiOpQ G opt (M.iiInitLower G opt) s := by
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.iiOpQ_of_mem_zero G opt _ h0]
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.iiOpQ_of_mem_one G opt _ h1]
    · rw [M.iiOpQ_of_notMem G opt _ h0 h1, M.iiInitLower_of_notMem G opt h1]
      refine M.transBellmanOpQ_nonneg opt (fun u => ?_) s
      by_cases hu : u ∈ M.probOneStates G opt
      · rw [M.iiInitLower_of_mem G opt hu]; norm_num
      · rw [M.iiInitLower_of_notMem G opt hu]

private theorem iiOpQ_le_iiInitUpper (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    M.iiOpQ G opt (M.iiInitUpper G opt) s ≤ M.iiInitUpper G opt s := by
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.iiOpQ_of_mem_zero G opt _ h0]
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.iiOpQ_of_mem_one G opt _ h1]
    · rw [M.iiOpQ_of_notMem G opt _ h0 h1, M.iiInitUpper_of_notMem G opt h0]
      refine M.transBellmanOpQ_le_one opt (fun u => ?_) s
      by_cases hu : u ∈ M.probZeroStates G opt
      · rw [M.iiInitUpper_of_mem G opt hu]; norm_num
      · rw [M.iiInitUpper_of_notMem G opt hu]

theorem iiOpQ_le_optReachProb (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ℚ}
    (hv : ∀ s, (v s : ℝ) ≤ M.optReachProb G opt s) (s : S) :
    (M.iiOpQ G opt v s : ℝ) ≤ M.optReachProb G opt s := by
  classical
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.iiOpQ_of_mem_zero G opt v h0]; exact hv s
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.iiOpQ_of_mem_one G opt v h1]; exact hv s
    · rw [M.iiOpQ_of_notMem G opt v h0 h1, M.transBellmanOpQ_cast]
      have hsG : s ∉ G := fun hG => h1 (M.subset_probOneStates G opt hG)
      have hbell := M.optReachProb_bellman G opt s
      rw [M.bellmanOp_of_notMem G opt _ hsG] at hbell
      rw [← hbell]
      exact M.transBellmanOp_mono opt hv s

theorem optReachProb_le_iiOpQ (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ℚ}
    (hv : ∀ s, M.optReachProb G opt s ≤ (v s : ℝ)) (s : S) :
    M.optReachProb G opt s ≤ (M.iiOpQ G opt v s : ℝ) := by
  classical
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.iiOpQ_of_mem_zero G opt v h0]; exact hv s
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.iiOpQ_of_mem_one G opt v h1]; exact hv s
    · rw [M.iiOpQ_of_notMem G opt v h0 h1, M.transBellmanOpQ_cast]
      have hsG : s ∉ G := fun hG => h1 (M.subset_probOneStates G opt hG)
      have hbell := M.optReachProb_bellman G opt s
      rw [M.bellmanOp_of_notMem G opt _ hsG] at hbell
      rw [← hbell]
      exact M.transBellmanOp_mono opt hv s

theorem iiLowerJacobi_mono (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    Monotone (fun k => M.iiLowerJacobi G opt k s) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k generalizing s with
  | zero => exact M.iiInitLower_le_iiOpQ G opt s
  | succ k ih => exact M.iiOpQ_mono G opt ih s

theorem iiUpperJacobi_antitone (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    Antitone (fun k => M.iiUpperJacobi G opt k s) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k generalizing s with
  | zero => exact M.iiOpQ_le_iiInitUpper G opt s
  | succ k ih => exact M.iiOpQ_mono G opt ih s

theorem iiLowerJacobi_nonneg (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) (s : S) :
    0 ≤ M.iiLowerJacobi G opt k s := by
  have h0 : 0 ≤ M.iiLowerJacobi G opt 0 s := by
    by_cases hs : s ∈ M.probOneStates G opt
    · rw [iiLowerJacobi, M.iiInitLower_of_mem G opt hs]; norm_num
    · rw [iiLowerJacobi, M.iiInitLower_of_notMem G opt hs]
  exact le_trans h0 (M.iiLowerJacobi_mono G opt s (Nat.zero_le k))

theorem iiUpperJacobi_le_one (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) (s : S) :
    M.iiUpperJacobi G opt k s ≤ 1 := by
  have h0 : M.iiUpperJacobi G opt 0 s ≤ 1 := by
    by_cases hs : s ∈ M.probZeroStates G opt
    · rw [iiUpperJacobi, M.iiInitUpper_of_mem G opt hs]; norm_num
    · rw [iiUpperJacobi, M.iiInitUpper_of_notMem G opt hs]
  exact le_trans (M.iiUpperJacobi_antitone G opt s (Nat.zero_le k)) h0

theorem iiLowerJacobi_of_mem_one (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) {s : S}
    (hs : s ∈ M.probOneStates G opt) : M.iiLowerJacobi G opt k s = 1 := by
  induction k with
  | zero => exact M.iiInitLower_of_mem G opt hs
  | succ k ih => rw [iiLowerJacobi, M.iiOpQ_of_mem_one G opt _ hs, ih]

theorem iiUpperJacobi_of_mem_zero (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) {s : S}
    (hs : s ∈ M.probZeroStates G opt) : M.iiUpperJacobi G opt k s = 0 := by
  induction k with
  | zero => exact M.iiInitUpper_of_mem G opt hs
  | succ k ih => rw [iiUpperJacobi, M.iiOpQ_of_mem_zero G opt _ hs, ih]

theorem iiUpperJacobi_of_mem_one (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) {s : S}
    (hs : s ∈ M.probOneStates G opt) : M.iiUpperJacobi G opt k s = 1 := by
  induction k with
  | zero =>
    have hs0 : s ∉ M.probZeroStates G opt :=
      Finset.disjoint_right.mp (M.disjoint_probZero_probOne G opt) hs
    exact M.iiInitUpper_of_notMem G opt hs0
  | succ k ih => rw [iiUpperJacobi, M.iiOpQ_of_mem_one G opt _ hs, ih]

/-- Lower Jacobi iterates always under-approximate `P_opt(◇ G)` (`main.tex:389`). -/
theorem iiLowerJacobi_le_optReachProb (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) (s : S) :
    (M.iiLowerJacobi G opt k s : ℝ) ≤ M.optReachProb G opt s := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s ∈ M.probOneStates G opt
    · rw [iiLowerJacobi, M.iiInitLower_of_mem G opt hs, (M.mem_probOneStates_iff G opt s).mp hs]
      norm_num
    · rw [iiLowerJacobi, M.iiInitLower_of_notMem G opt hs]
      simpa using M.optReachProb_nonneg G opt s
  | succ k ih => exact M.iiOpQ_le_optReachProb G opt ih s

/-- Upper Jacobi iterates always over-approximate `P_opt(◇ G)` (`main.tex:389`). -/
theorem optReachProb_le_iiUpperJacobi (M : MDP S) (G : Finset S) (opt : OptDir) (k : ℕ) (s : S) :
    M.optReachProb G opt s ≤ (M.iiUpperJacobi G opt k s : ℝ) := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s ∈ M.probZeroStates G opt
    · rw [iiUpperJacobi, M.iiInitUpper_of_mem G opt hs, (M.mem_probZeroStates_iff G opt s).mp hs]
      norm_num
    · rw [iiUpperJacobi, M.iiInitUpper_of_notMem G opt hs]
      simpa using M.optReachProb_le_one G opt s
  | succ k ih => exact M.optReachProb_le_iiOpQ G opt ih s

/-! ### In-place Gauss–Seidel monotonicity, soundness, and comparison with Jacobi -/

private theorem iiUpdateStateQ_mono (M : MDP S) (G : Finset S) (opt : OptDir) {v w : S → ℚ}
    (h : ∀ u, v u ≤ w u) (s t : S) :
    M.iiUpdateStateQ G opt v s t ≤ M.iiUpdateStateQ G opt w s t := by
  classical
  unfold iiUpdateStateQ
  split_ifs
  · exact M.iiOpQ_mono G opt h s
  · exact h t

private theorem iiUpdateStateQ_ge_of_post (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ℚ}
    (hpost : ∀ u, v u ≤ M.iiOpQ G opt v u) (s : S) :
    (∀ u, v u ≤ M.iiUpdateStateQ G opt v s u) ∧
      (∀ u, M.iiUpdateStateQ G opt v s u ≤ M.iiOpQ G opt (M.iiUpdateStateQ G opt v s) u) := by
  classical
  have hge : ∀ u, v u ≤ M.iiUpdateStateQ G opt v s u := by
    intro u
    unfold iiUpdateStateQ
    split_ifs with hus
    · subst hus; exact hpost u
    · exact le_rfl
  refine ⟨hge, fun u => ?_⟩
  unfold iiUpdateStateQ
  split_ifs with hus
  · subst hus; exact M.iiOpQ_mono G opt hge u
  · exact le_trans (hpost u) (M.iiOpQ_mono G opt hge u)

private theorem iiUpdateStateQ_le_of_pre (M : MDP S) (G : Finset S) (opt : OptDir) {v : S → ℚ}
    (hpre : ∀ u, M.iiOpQ G opt v u ≤ v u) (s : S) :
    (∀ u, M.iiUpdateStateQ G opt v s u ≤ v u) ∧
      (∀ u, M.iiOpQ G opt (M.iiUpdateStateQ G opt v s) u ≤ M.iiUpdateStateQ G opt v s u) := by
  classical
  have hle : ∀ u, M.iiUpdateStateQ G opt v s u ≤ v u := by
    intro u
    unfold iiUpdateStateQ
    split_ifs with hus
    · subst hus; exact hpre u
    · exact le_rfl
  refine ⟨hle, fun u => ?_⟩
  unfold iiUpdateStateQ
  split_ifs with hus
  · subst hus; exact M.iiOpQ_mono G opt hle u
  · exact le_trans (M.iiOpQ_mono G opt hle u) (hpre u)

private theorem iiStepGS_mono (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v w : S → ℚ} (h : ∀ u, v u ≤ w u) (s : S) :
    M.iiStepGS G opt order v s ≤ M.iiStepGS G opt order w s := by
  unfold iiStepGS
  induction order generalizing v w with
  | nil => exact h s
  | cons a rest ih => exact ih (fun u => M.iiUpdateStateQ_mono G opt h a u)

private theorem iiStepGS_ge_of_post (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ℚ} (hpost : ∀ u, v u ≤ M.iiOpQ G opt v u) :
    (∀ u, v u ≤ M.iiStepGS G opt order v u) ∧
      (∀ u, M.iiStepGS G opt order v u ≤ M.iiOpQ G opt (M.iiStepGS G opt order v) u) ∧
      (∀ u ∈ order, M.iiOpQ G opt v u ≤ M.iiStepGS G opt order v u) := by
  unfold iiStepGS
  induction order generalizing v with
  | nil => exact ⟨fun _ => le_rfl, hpost, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a rest ih =>
    obtain ⟨hge1, hpost1⟩ := M.iiUpdateStateQ_ge_of_post G opt hpost a
    obtain ⟨hge2, hpost2, hmem2⟩ := ih hpost1
    refine ⟨fun u => le_trans (hge1 u) (hge2 u), hpost2, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hrest
    · have h1 : M.iiOpQ G opt v u = M.iiUpdateStateQ G opt v u u := by
        classical
        simp [iiUpdateStateQ]
      rw [h1]
      exact hge2 u
    · exact le_trans (M.iiOpQ_mono G opt hge1 u) (hmem2 u hrest)

private theorem iiStepGS_le_of_pre (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ℚ} (hpre : ∀ u, M.iiOpQ G opt v u ≤ v u) :
    (∀ u, M.iiStepGS G opt order v u ≤ v u) ∧
      (∀ u, M.iiOpQ G opt (M.iiStepGS G opt order v) u ≤ M.iiStepGS G opt order v u) ∧
      (∀ u ∈ order, M.iiStepGS G opt order v u ≤ M.iiOpQ G opt v u) := by
  unfold iiStepGS
  induction order generalizing v with
  | nil => exact ⟨fun _ => le_rfl, hpre, fun _ h => (List.not_mem_nil h).elim⟩
  | cons a rest ih =>
    obtain ⟨hle1, hpre1⟩ := M.iiUpdateStateQ_le_of_pre G opt hpre a
    obtain ⟨hle2, hpre2, hmem2⟩ := ih hpre1
    refine ⟨fun u => le_trans (hle2 u) (hle1 u), hpre2, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hrest
    · have h1 : M.iiUpdateStateQ G opt v u u = M.iiOpQ G opt v u := by
        classical
        simp [iiUpdateStateQ]
      rw [← h1]
      exact hle2 u
    · exact le_trans (hmem2 u hrest) (M.iiOpQ_mono G opt hle1 u)

private theorem iiStepGS_le_optReachProb (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) {v : S → ℚ} (hv : ∀ u, (v u : ℝ) ≤ M.optReachProb G opt u) (s : S) :
    (M.iiStepGS G opt order v s : ℝ) ≤ M.optReachProb G opt s := by
  unfold iiStepGS
  induction order generalizing v with
  | nil => exact hv s
  | cons a rest ih =>
    refine ih fun u => ?_
    classical
    unfold iiUpdateStateQ
    split_ifs with hua
    · subst hua; exact M.iiOpQ_le_optReachProb G opt hv u
    · exact hv u

private theorem optReachProb_le_iiStepGS (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) {v : S → ℚ} (hv : ∀ u, M.optReachProb G opt u ≤ (v u : ℝ)) (s : S) :
    M.optReachProb G opt s ≤ (M.iiStepGS G opt order v s : ℝ) := by
  unfold iiStepGS
  induction order generalizing v with
  | nil => exact hv s
  | cons a rest ih =>
    refine ih fun u => ?_
    classical
    unfold iiUpdateStateQ
    split_ifs with hua
    · subst hua; exact M.optReachProb_le_iiOpQ G opt hv u
    · exact hv u

private theorem iiLowerGS_post (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (k : ℕ) : ∀ u, M.iiLowerGS G opt order k u ≤ M.iiOpQ G opt (M.iiLowerGS G opt order k) u := by
  induction k with
  | zero => exact M.iiInitLower_le_iiOpQ G opt
  | succ k ih => exact (M.iiStepGS_ge_of_post G opt order ih).2.1

private theorem iiUpperGS_pre (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (k : ℕ) : ∀ u, M.iiOpQ G opt (M.iiUpperGS G opt order k) u ≤ M.iiUpperGS G opt order k u := by
  induction k with
  | zero => exact M.iiOpQ_le_iiInitUpper G opt
  | succ k ih => exact (M.iiStepGS_le_of_pre G opt order ih).2.1

theorem iiLowerGS_mono (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (s : S) :
    Monotone (fun k => M.iiLowerGS G opt order k s) :=
  monotone_nat_of_le_succ fun k =>
    (M.iiStepGS_ge_of_post G opt order (M.iiLowerGS_post G opt order k)).1 s

theorem iiUpperGS_antitone (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (s : S) :
    Antitone (fun k => M.iiUpperGS G opt order k s) :=
  antitone_nat_of_succ_le fun k =>
    (M.iiStepGS_le_of_pre G opt order (M.iiUpperGS_pre G opt order k)).1 s

theorem iiLowerGS_nonneg (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (k : ℕ) (s : S) : 0 ≤ M.iiLowerGS G opt order k s := by
  have h0 : 0 ≤ M.iiLowerGS G opt order 0 s := by
    by_cases hs : s ∈ M.probOneStates G opt
    · rw [iiLowerGS, M.iiInitLower_of_mem G opt hs]; norm_num
    · rw [iiLowerGS, M.iiInitLower_of_notMem G opt hs]
  exact le_trans h0 (M.iiLowerGS_mono G opt order s (Nat.zero_le k))

/-- In-place Gauss–Seidel lower iterates always under-approximate `P_opt(◇ G)` (`main.tex:389`). -/
theorem iiLowerGS_le_optReachProb (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (k : ℕ) (s : S) : (M.iiLowerGS G opt order k s : ℝ) ≤ M.optReachProb G opt s := by
  induction k generalizing s with
  | zero => exact M.iiLowerJacobi_le_optReachProb G opt 0 s
  | succ k ih => exact M.iiStepGS_le_optReachProb G opt order ih s

/-- In-place Gauss–Seidel upper iterates always over-approximate `P_opt(◇ G)` (`main.tex:389`). -/
theorem optReachProb_le_iiUpperGS (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    (k : ℕ) (s : S) : M.optReachProb G opt s ≤ (M.iiUpperGS G opt order k s : ℝ) := by
  induction k generalizing s with
  | zero => exact M.optReachProb_le_iiUpperJacobi G opt 0 s
  | succ k ih => exact M.optReachProb_le_iiStepGS G opt order ih s

/-- Gauss–Seidel lower iterates dominate Jacobi lower iterates whenever `order` covers
`S \ (S_0 ∪ S_1)`. -/
theorem iiLowerJacobi_le_iiLowerGS (M : MDP S) (G : Finset S) (opt : OptDir) {order : List S}
    (hcover : ∀ s, s ∉ M.probZeroStates G opt → s ∉ M.probOneStates G opt → s ∈ order)
    (k : ℕ) (s : S) : M.iiLowerJacobi G opt k s ≤ M.iiLowerGS G opt order k s := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := M.iiStepGS_ge_of_post G opt order (M.iiLowerGS_post G opt order k)
    by_cases h0 : s ∈ M.probZeroStates G opt
    · rw [iiLowerJacobi, M.iiOpQ_of_mem_zero G opt _ h0]
      exact le_trans (ih s) (hstep.1 s)
    · by_cases h1 : s ∈ M.probOneStates G opt
      · rw [iiLowerJacobi, M.iiOpQ_of_mem_one G opt _ h1]
        exact le_trans (ih s) (hstep.1 s)
      · exact le_trans (M.iiOpQ_mono G opt ih s) (hstep.2.2 s (hcover s h0 h1))

/-- Gauss–Seidel upper iterates are bounded above by Jacobi upper iterates whenever `order` covers
`S \ (S_0 ∪ S_1)`. -/
theorem iiUpperGS_le_iiUpperJacobi (M : MDP S) (G : Finset S) (opt : OptDir) {order : List S}
    (hcover : ∀ s, s ∉ M.probZeroStates G opt → s ∉ M.probOneStates G opt → s ∈ order)
    (k : ℕ) (s : S) : M.iiUpperGS G opt order k s ≤ M.iiUpperJacobi G opt k s := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := M.iiStepGS_le_of_pre G opt order (M.iiUpperGS_pre G opt order k)
    by_cases h0 : s ∈ M.probZeroStates G opt
    · rw [iiUpperJacobi, M.iiOpQ_of_mem_zero G opt _ h0]
      exact le_trans (hstep.1 s) (ih s)
    · by_cases h1 : s ∈ M.probOneStates G opt
      · rw [iiUpperJacobi, M.iiOpQ_of_mem_one G opt _ h1]
        exact le_trans (hstep.1 s) (ih s)
      · exact le_trans (hstep.2.2 s (hcover s h0 h1)) (M.iiOpQ_mono G opt ih s)

/-! ### Convergence of Jacobi and Gauss–Seidel Interval Iteration -/

/-- Exact Jacobi lower iterates converge monotonically from below to `P_opt(◇ G)`
(`main.tex:391`). -/
theorem tendsto_iiLowerJacobi (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    Filter.Tendsto (fun k => (M.iiLowerJacobi G opt k s : ℝ)) Filter.atTop
      (nhds (M.optReachProb G opt s)) := by
  classical
  let lLim : S → ℝ := fun u => ⨆ k, (M.iiLowerJacobi G opt k u : ℝ)
  have htend : ∀ u, Filter.Tendsto (fun k => (M.iiLowerJacobi G opt k u : ℝ)) Filter.atTop
      (nhds (lLim u)) := fun u => by
    refine tendsto_atTop_ciSup (fun a b hab => by exact_mod_cast M.iiLowerJacobi_mono G opt u hab)
      ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_trans (M.iiLowerJacobi_le_optReachProb G opt k u) (M.optReachProb_le_one G opt u)
  have hle : ∀ u, lLim u ≤ M.optReachProb G opt u := fun u =>
    le_of_tendsto (htend u) (Filter.Eventually.of_forall fun k =>
      M.iiLowerJacobi_le_optReachProb G opt k u)
  have hnonneg : ∀ u, 0 ≤ lLim u := fun u =>
    ge_of_tendsto (htend u) (Filter.Eventually.of_forall fun k => by
      exact_mod_cast M.iiLowerJacobi_nonneg G opt k u)
  have hpref : ∀ u, M.bellmanOp G opt lLim u ≤ lLim u := by
    intro u
    by_cases hu1 : u ∈ M.probOneStates G opt
    · have hl1 : lLim u = 1 := tendsto_nhds_unique (htend u) (by
        have hconst : (fun k => (M.iiLowerJacobi G opt k u : ℝ)) = fun _ => 1 := by
          funext k; rw [M.iiLowerJacobi_of_mem_one G opt k hu1]; norm_num
        rw [hconst]; exact tendsto_const_nhds)
      rw [hl1]
      by_cases huG : u ∈ G
      · rw [M.bellmanOp_of_mem G opt _ huG]
      · rw [M.bellmanOp_of_notMem G opt _ huG]
        exact M.transBellmanOp_le_one opt
          (fun x => le_trans (hle x) (M.optReachProb_le_one G opt x)) u
    · have huG : u ∉ G := fun hG => hu1 (M.subset_probOneStates G opt hG)
      rw [M.bellmanOp_of_notMem G opt _ huG]
      by_cases hu0 : u ∈ M.probZeroStates G opt
      · have hp0 : M.optReachProb G opt u = 0 := (M.mem_probZeroStates_iff G opt u).mp hu0
        have hl0 : lLim u = 0 := le_antisymm (by linarith [hle u]) (hnonneg u)
        rw [hl0]
        have hbell := M.optReachProb_bellman G opt u
        rw [M.bellmanOp_of_notMem G opt _ huG, hp0] at hbell
        rw [← hbell]
        exact M.transBellmanOp_mono opt hle u
      · have hshift : Filter.Tendsto (fun k => (M.iiLowerJacobi G opt (k + 1) u : ℝ))
            Filter.atTop (nhds (lLim u)) :=
          (htend u).comp (Filter.tendsto_add_atTop_nat 1)
        have hstep : Filter.Tendsto (fun k => (M.iiLowerJacobi G opt (k + 1) u : ℝ))
            Filter.atTop (nhds (M.transBellmanOp opt lLim u)) := by
          have heq : (fun k => (M.iiLowerJacobi G opt (k + 1) u : ℝ)) =
              fun k => M.transBellmanOp opt (fun x => (M.iiLowerJacobi G opt k x : ℝ)) u := by
            funext k
            rw [iiLowerJacobi, M.iiOpQ_of_notMem G opt _ hu0 hu1, M.transBellmanOpQ_cast]
          rw [heq]
          exact M.tendsto_transBellmanOp opt htend u
        exact le_of_eq (tendsto_nhds_unique hstep hshift)
  have heq : lLim s = M.optReachProb G opt s :=
    le_antisymm (hle s) (M.optReachProb_le_of_prefixed G opt hnonneg hpref s)
  simpa [heq] using htend s

/-- Exact Jacobi upper iterates converge monotonically from above to `P_opt(◇ G)` for `min`
unconditionally and for `max` under `NoNonTrivialEC` (`main.tex:392-396`). -/
theorem tendsto_iiUpperJacobi (M : MDP S) (G : Finset S) (opt : OptDir)
    (huniq : opt = .min ∨ M.NoNonTrivialEC G) (s : S) :
    Filter.Tendsto (fun k => (M.iiUpperJacobi G opt k s : ℝ)) Filter.atTop
      (nhds (M.optReachProb G opt s)) := by
  classical
  let uLim : S → ℝ := fun u => ⨅ k, (M.iiUpperJacobi G opt k u : ℝ)
  have htend : ∀ u, Filter.Tendsto (fun k => (M.iiUpperJacobi G opt k u : ℝ)) Filter.atTop
      (nhds (uLim u)) := fun u => by
    refine tendsto_atTop_ciInf
      (fun a b hab => by exact_mod_cast M.iiUpperJacobi_antitone G opt u hab) ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_trans (M.optReachProb_nonneg G opt u) (M.optReachProb_le_iiUpperJacobi G opt k u)
  have hge : ∀ u, M.optReachProb G opt u ≤ uLim u := fun u =>
    ge_of_tendsto (htend u) (Filter.Eventually.of_forall fun k =>
      M.optReachProb_le_iiUpperJacobi G opt k u)
  have hu0 : ∀ u ∈ M.probZeroStates G opt, uLim u = 0 := fun u hu =>
    tendsto_nhds_unique (htend u) (by
      have hconst : (fun k => (M.iiUpperJacobi G opt k u : ℝ)) = fun _ => 0 := by
        funext k; rw [M.iiUpperJacobi_of_mem_zero G opt k hu]; norm_num
      rw [hconst]; exact tendsto_const_nhds)
  have hu1 : ∀ u ∈ M.probOneStates G opt, uLim u = 1 := fun u hu =>
    tendsto_nhds_unique (htend u) (by
      have hconst : (fun k => (M.iiUpperJacobi G opt k u : ℝ)) = fun _ => 1 := by
        funext k; rw [M.iiUpperJacobi_of_mem_one G opt k hu]; norm_num
      rw [hconst]; exact tendsto_const_nhds)
  have hpost : ∀ u, uLim u ≤ M.bellmanOp G opt uLim u := by
    intro u
    by_cases h0 : u ∈ M.probZeroStates G opt
    · rw [hu0 u h0]
      exact M.bellmanOp_nonneg G opt (fun x => le_trans (M.optReachProb_nonneg G opt x) (hge x)) u
    · by_cases h1 : u ∈ M.probOneStates G opt
      · rw [hu1 u h1]
        have hp1 : M.optReachProb G opt u = 1 := (M.mem_probOneStates_iff G opt u).mp h1
        have hbell := M.optReachProb_bellman G opt u
        rw [hp1] at hbell
        rw [← hbell]
        exact M.bellmanOp_mono G opt hge u
      · have huG : u ∉ G := fun hG => h1 (M.subset_probOneStates G opt hG)
        rw [M.bellmanOp_of_notMem G opt _ huG]
        have hshift : Filter.Tendsto (fun k => (M.iiUpperJacobi G opt (k + 1) u : ℝ))
            Filter.atTop (nhds (uLim u)) :=
          (htend u).comp (Filter.tendsto_add_atTop_nat 1)
        have hstep : Filter.Tendsto (fun k => (M.iiUpperJacobi G opt (k + 1) u : ℝ))
            Filter.atTop (nhds (M.transBellmanOp opt uLim u)) := by
          have heq : (fun k => (M.iiUpperJacobi G opt (k + 1) u : ℝ)) =
              fun k => M.transBellmanOp opt (fun x => (M.iiUpperJacobi G opt k x : ℝ)) u := by
            funext k
            rw [iiUpperJacobi, M.iiOpQ_of_notMem G opt _ h0 h1, M.transBellmanOpQ_cast]
          rw [heq]
          exact M.tendsto_transBellmanOp opt htend u
        exact le_of_eq (tendsto_nhds_unique hshift hstep)
  have heq : uLim = M.optReachProb G opt := by
    cases opt with
    | min =>
      have hge' : ∀ u, M.minReachProb G u ≤ uLim u := fun u => by
        rw [← optReachProb_min]; exact hge u
      have heq_min := M.minReachProb_unique_fixpoint G hge' hpost hu0
      funext u
      rw [optReachProb_min]
      exact congrFun heq_min u
    | max =>
      have hnoEC : M.NoNonTrivialEC G := by
        rcases huniq with h | h
        · cases h
        · exact h
      have hge' : ∀ u, M.maxReachProb G u ≤ uLim u := fun u => by
        rw [← optReachProb_max]; exact hge u
      have heq_max := M.maxReachProb_unique_fixpoint_of_noNonTrivialEC G hnoEC hge' hpost hu0 hu1
      funext u
      rw [optReachProb_max]
      exact congrFun heq_max u
  simpa [heq] using htend s

/-- In-place Gauss–Seidel lower iterates converge to `P_opt(◇ G)` for any traversal covering
`S \ (S_0 ∪ S_1)`. -/
theorem tendsto_iiLowerGS (M : MDP S) (G : Finset S) (opt : OptDir) {order : List S}
    (hcover : ∀ s, s ∉ M.probZeroStates G opt → s ∉ M.probOneStates G opt → s ∈ order) (s : S) :
    Filter.Tendsto (fun k => (M.iiLowerGS G opt order k s : ℝ)) Filter.atTop
      (nhds (M.optReachProb G opt s)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (M.tendsto_iiLowerJacobi G opt s) tendsto_const_nhds
    (fun k => by exact_mod_cast M.iiLowerJacobi_le_iiLowerGS G opt hcover k s)
    (fun k => M.iiLowerGS_le_optReachProb G opt order k s)

/-- In-place Gauss–Seidel upper iterates converge to `P_opt(◇ G)` for any traversal covering
`S \ (S_0 ∪ S_1)` (for `min` unconditionally, and for `max` under `NoNonTrivialEC`). -/
theorem tendsto_iiUpperGS (M : MDP S) (G : Finset S) (opt : OptDir) {order : List S}
    (hcover : ∀ s, s ∉ M.probZeroStates G opt → s ∉ M.probOneStates G opt → s ∈ order)
    (huniq : opt = .min ∨ M.NoNonTrivialEC G) (s : S) :
    Filter.Tendsto (fun k => (M.iiUpperGS G opt order k s : ℝ)) Filter.atTop
      (nhds (M.optReachProb G opt s)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (M.tendsto_iiUpperJacobi G opt huniq s)
    (fun k => M.optReachProb_le_iiUpperGS G opt order k s)
    (fun k => by exact_mod_cast M.iiUpperGS_le_iiUpperJacobi G opt hcover k s)

/-- Full Algorithm 1 (`alg:II`, `main.tex:364-366`) for `max` reachability: after applying
`CollapseMECs`, both lower and upper exact II sequences converge to `M.maxReachProb G s`. -/
theorem tendsto_ii_after_collapseMECs (M : MDP S) (G : Finset S) (s : S) :
    Filter.Tendsto
      (fun k => ((M.collapseMECs G).iiLowerJacobi (M.collapseGoal G) .max k (M.mecQuot G s) : ℝ))
      Filter.atTop (nhds (M.maxReachProb G s)) ∧
    Filter.Tendsto
      (fun k => ((M.collapseMECs G).iiUpperJacobi (M.collapseGoal G) .max k (M.mecQuot G s) : ℝ))
      Filter.atTop (nhds (M.maxReachProb G s)) := by
  have hL := (M.collapseMECs G).tendsto_iiLowerJacobi (M.collapseGoal G) .max (M.mecQuot G s)
  have hU := (M.collapseMECs G).tendsto_iiUpperJacobi (M.collapseGoal G) .max
    (Or.inr (M.collapseMECs_noNonTrivialEC G)) (M.mecQuot G s)
  rw [optReachProb_max, M.maxReachProb_collapseMECs G s] at hL hU
  exact ⟨hL, hU⟩

end MDP

/-! ### Stopping Criterion, `ε`-Soundness, and `alg:II:Return` Discrepancy -/

/-- Exact relative error `(u - l) / l` under IEEE 754 division-by-zero semantics
(`alg:II:While`, `main.tex:372, 398-399`): returns `0` when `u ≤ l` (including `l = u = 0`),
`+∞` when `l = 0 < u`, and `(u - l) / l` when `0 < l < u`. -/
def iiRelError (l u : ℚ) : ExtVal :=
  if u ≤ l then .fin 0
  else if l = 0 then .posInf
  else .fin ((u - l) / l)

/-- Exact stopping condition `(u - l) / l ≤ ε` (`alg:II:While`, `main.tex:372, 398`). -/
def iiStopCond (l u ε : ℚ) : Prop :=
  iiRelError l u ≤ .fin ε

theorem iiStopCond_iff {l u ε : ℚ} (hl : 0 ≤ l) (hε : 0 ≤ ε) :
    iiStopCond l u ε ↔ u ≤ l ∨ (0 < l ∧ (u - l) / l ≤ ε) := by
  unfold iiStopCond iiRelError
  split_ifs with hul hl0
  · simp [hul, hε]
  · simp only [ExtVal.not_posInf_le_fin, false_iff]
    rintro (h | ⟨hpos, _⟩)
    · exact hul h
    · exact lt_irrefl (0 : ℚ) (hl0 ▸ hpos)
  · have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    simp only [ExtVal.fin_le_fin_iff, hul, hlpos, true_and, false_or]

/-- Repaired midpoint return value `p̂ = (u + l) / 2` for Interval Iteration
(`main.tex:400, 558`). -/
def iiMidpoint (l u : ℚ) : ℚ := (l + u) / 2

/-- Literal printed return expression `(u - l) / 2` in `alg:II:Return` (`main.tex:378`). -/
def iiLiteralReturn (l u : ℚ) : ℚ := (u - l) / 2

/-- `ε`-soundness of exact Interval Iteration with the midpoint return `p̂ = (l + u) / 2`
(`main.tex:400-401`): `p ∈ [(1 - ε) * p̂, (1 + ε) * p̂]`. -/
theorem ii_midpoint_eps_sound {l u ε : ℚ} {p : ℝ}
    (hl : 0 ≤ l) (hlp : (l : ℝ) ≤ p) (hpu : p ≤ (u : ℝ)) (hε : 0 ≤ ε)
    (hstop : iiStopCond l u ε) :
    (1 - (ε : ℝ)) * (iiMidpoint l u : ℝ) ≤ p ∧ p ≤ (1 + (ε : ℝ)) * (iiMidpoint l u : ℝ) := by
  have hmid : (iiMidpoint l u : ℝ) = ((l : ℝ) + (u : ℝ)) / 2 := by
    unfold iiMidpoint; push_cast; rfl
  rw [iiStopCond_iff hl hε] at hstop
  rw [hmid]
  rcases hstop with hul | ⟨hlpos, hrel⟩
  · have hlu_eq : (l : ℝ) = (u : ℝ) := le_antisymm (le_trans hlp hpu) (by exact_mod_cast hul)
    have hpeq : p = (l : ℝ) := le_antisymm (hlu_eq ▸ hpu) hlp
    have hlR : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
    rw [← hlu_eq, hpeq]
    constructor <;> nlinarith
  · have hmul : (u - l : ℚ) ≤ ε * l := (div_le_iff₀ hlpos).mp hrel
    have hmulR : (u : ℝ) - (l : ℝ) ≤ (ε : ℝ) * (l : ℝ) := by exact_mod_cast hmul
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlpos
    have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
    have hlu : (l : ℝ) ≤ (u : ℝ) := le_trans hlp hpu
    constructor <;> nlinarith

/-- Finite termination of exact Jacobi and Gauss–Seidel Interval Iteration for every `ε > 0`
(`main.tex:400`). -/
theorem MDP.ii_terminates_gs {S : Type*} [Fintype S] (M : MDP S) (G : Finset S) (opt : OptDir)
    {order : List S}
    (hcover : ∀ s, s ∉ M.probZeroStates G opt → s ∉ M.probOneStates G opt → s ∈ order)
    (huniq : opt = .min ∨ M.NoNonTrivialEC G) {ε : ℚ} (hε : 0 < ε) :
    ∃ k : ℕ, iiStopCond (M.iiLowerGS G opt order k M.init)
      (M.iiUpperGS G opt order k M.init) ε := by
  by_cases h0 : M.init ∈ M.probZeroStates G opt
  · refine ⟨0, (iiStopCond_iff (M.iiLowerGS_nonneg G opt order 0 M.init) (le_of_lt hε)).mpr ?_⟩
    left
    have h1 : M.init ∉ M.probOneStates G opt :=
      Finset.disjoint_left.mp (M.disjoint_probZero_probOne G opt) h0
    rw [iiLowerGS, iiUpperGS, M.iiInitLower_of_notMem G opt h1, M.iiInitUpper_of_mem G opt h0]
  · have hp_pos : 0 < M.optReachProb G opt M.init := by
      have hne : M.optReachProb G opt M.init ≠ 0 :=
        fun heq => h0 ((M.mem_probZeroStates_iff G opt M.init).mpr heq)
      exact lt_of_le_of_ne (M.optReachProb_nonneg G opt M.init) (Ne.symm hne)
    set p := M.optReachProb G opt M.init
    have hL := M.tendsto_iiLowerGS G opt hcover M.init
    have hU := M.tendsto_iiUpperGS G opt hcover huniq M.init
    have hratio : Filter.Tendsto
        (fun k => ((M.iiUpperGS G opt order k M.init : ℝ) -
          (M.iiLowerGS G opt order k M.init : ℝ)) /
          (M.iiLowerGS G opt order k M.init : ℝ))
        Filter.atTop (nhds ((p - p) / p)) :=
      (hU.sub hL).div hL (ne_of_gt hp_pos)
    have hzero : (p - p) / p = 0 := by simp
    rw [hzero] at hratio
    have hev_pos : ∀ᶠ k in Filter.atTop, 0 < (M.iiLowerGS G opt order k M.init : ℝ) :=
      hL.eventually (Ioi_mem_nhds hp_pos)
    have hev_eps : ∀ᶠ k in Filter.atTop,
        ((M.iiUpperGS G opt order k M.init : ℝ) - (M.iiLowerGS G opt order k M.init : ℝ)) /
          (M.iiLowerGS G opt order k M.init : ℝ) < (ε : ℝ) :=
      hratio.eventually (Iio_mem_nhds (by exact_mod_cast hε))
    obtain ⟨k, hk_pos, hk_eps⟩ := (hev_pos.and hev_eps).exists
    refine ⟨k, (iiStopCond_iff (M.iiLowerGS_nonneg G opt order k M.init) (le_of_lt hε)).mpr ?_⟩
    right
    refine ⟨by exact_mod_cast hk_pos, ?_⟩
    have hq : ((M.iiUpperGS G opt order k M.init - M.iiLowerGS G opt order k M.init) /
        M.iiLowerGS G opt order k M.init : ℚ) < ε := by
      exact_mod_cast hk_eps
    exact le_of_lt hq

/-- Counterexample refuting the literal printed return expression `(u(s_I) - l(s_I)) / 2` in
`alg:II:Return` (`main.tex:378`): for `l = u = p = 1/2` and `ε = 1/1000`, the stopping condition
holds, yet `p̂ = (u - l) / 2 = 0` violates `p ∈ [(1 - ε) * p̂, (1 + ε) * p̂]` (`main.tex:400`).
This is also witnessed on a concrete 2-state fair-coin DTMC whose initial state has exact
reachability probability `1/2`. -/
theorem alg_ii_literal_return_counterexample :
    let l : ℚ := 1 / 2
    let u : ℚ := 1 / 2
    let ε : ℚ := 1 / 1000
    let p : ℝ := 1 / 2
    iiStopCond l u ε ∧
      ¬((1 - (ε : ℝ)) * (iiLiteralReturn l u : ℝ) ≤ p ∧
        p ≤ (1 + (ε : ℝ)) * (iiLiteralReturn l u : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [iiStopCond_iff (by norm_num) (by norm_num)]
    exact Or.inl le_rfl
  · intro h
    have hlit : (iiLiteralReturn (1 / 2) (1 / 2) : ℝ) = 0 := by
      unfold iiLiteralReturn; norm_num
    rw [hlit] at h
    linarith

/-! ### Top-Level PCTL Reachability Model Checking (`main.tex:403-414`) -/

/-- Comparison operator `∼ ∈ {<, ≤, >, ≥}` in a PCTL operator `P_{∼ c}(◇ G)`
(`main.tex:405`). -/
inductive PCTLOp : Type
  /-- Strict upper bound `< c`. -/
  | lt
  /-- Non-strict upper bound `≤ c`. -/
  | le
  /-- Strict lower bound `> c`. -/
  | gt
  /-- Non-strict lower bound `≥ c`. -/
  | ge
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator `∼` on real numbers. -/
def PCTLOp.eval : PCTLOp → ℝ → ℝ → Prop
  | .lt, x, c => x < c
  | .le, x, c => x ≤ c
  | .gt, x, c => c < x
  | .ge, x, c => c ≤ x

@[simp] theorem PCTLOp.eval_lt (x c : ℝ) : PCTLOp.lt.eval x c ↔ x < c := (Iff.rfl)
@[simp] theorem PCTLOp.eval_le (x c : ℝ) : PCTLOp.le.eval x c ↔ x ≤ c := (Iff.rfl)
@[simp] theorem PCTLOp.eval_gt (x c : ℝ) : PCTLOp.gt.eval x c ↔ c < x := (Iff.rfl)
@[simp] theorem PCTLOp.eval_ge (x c : ℝ) : PCTLOp.ge.eval x c ↔ c ≤ x := (Iff.rfl)

/-- Optimisation direction `opt_∼` reducing `P_{∼ c}(◇ G)` to extremal reachability
(`main.tex:409`): `max` for `<, ≤` and `min` for `>, ≥`. -/
def PCTLOp.optDir : PCTLOp → OptDir
  | .lt | .le => .max
  | .gt | .ge => .min

@[simp] theorem PCTLOp.optDir_lt : PCTLOp.lt.optDir = .max := (rfl)
@[simp] theorem PCTLOp.optDir_le : PCTLOp.le.optDir = .max := (rfl)
@[simp] theorem PCTLOp.optDir_gt : PCTLOp.gt.optDir = .min := (rfl)
@[simp] theorem PCTLOp.optDir_ge : PCTLOp.ge.optDir = .min := (rfl)

/-- Satisfaction of the PCTL reachability formula `P_{∼ c}(◇ G)` at state `s`: under every
scheduler `σ`, `ℙ_σ^{M,s}(◇ G) ∼ c` (`main.tex:405`). -/
def MDP.pctlSat {S : Type*} [Fintype S] (M : MDP S) (s : S) (op : PCTLOp) (c : ℝ)
    (G : Finset S) : Prop :=
  ∀ σ : M.Scheduler, op.eval (M.schedReachProb σ G s) c

/-- Exact reduction of PCTL reachability `P_{∼ c}(◇ G)` to `P_{opt_∼}(◇ G) ∼ c`
(`main.tex:406-409`), using attainment of `P_max`/`P_min` by memoryless schedulers. -/
theorem MDP.pctlSat_iff_optReachProb {S : Type*} [Fintype S] (M : MDP S) (s : S)
    (op : PCTLOp) (c : ℝ) (G : Finset S) :
    M.pctlSat s op c G ↔ op.eval (M.optReachProb G op.optDir s) c := by
  unfold pctlSat
  obtain ⟨σ₀, hσ₀⟩ := M.exists_optimal_scheduler G op.optDir
  cases op with
  | lt =>
    change (∀ σ : M.Scheduler, M.schedReachProb σ G s < c) ↔ M.optReachProb G .max s < c
    rw [optReachProb_max]
    constructor
    · intro h
      have h0 := h σ₀
      rw [hσ₀ s] at h0
      change M.optReachProb G .max s < c at h0
      rwa [optReachProb_max] at h0
    · intro h σ
      exact lt_of_le_of_lt (M.schedReachProb_le_maxReachProb σ G s) h
  | le =>
    change (∀ σ : M.Scheduler, M.schedReachProb σ G s ≤ c) ↔ M.optReachProb G .max s ≤ c
    rw [optReachProb_max]
    exact (M.maxReachProb_le_iff G s c).symm
  | gt =>
    change (∀ σ : M.Scheduler, c < M.schedReachProb σ G s) ↔ c < M.optReachProb G .min s
    rw [optReachProb_min]
    constructor
    · intro h
      have h0 := h σ₀
      rw [hσ₀ s] at h0
      change c < M.optReachProb G .min s at h0
      rwa [optReachProb_min] at h0
    · intro h σ
      exact lt_of_lt_of_le h (M.minReachProb_le_schedReachProb σ G s)
  | ge =>
    change (∀ σ : M.Scheduler, c ≤ M.schedReachProb σ G s) ↔ c ≤ M.optReachProb G .min s
    rw [optReachProb_min]
    exact (M.le_minReachProb_iff G s c).symm

/-- Three-valued verdict of interval-based PCTL reachability checking (`main.tex:410-413`). -/
inductive PCTLVerdict : Type
  /-- Every value in `[l, u]` satisfies `∼ c`. -/
  | pTrue
  /-- No value in `[l, u]` satisfies `∼ c`. -/
  | pFalse
  /-- Both satisfying and non-satisfying values lie in `[l, u]` (threshold `c` straddled). -/
  | pUnknown
  deriving DecidableEq, Repr

/-- Three-valued interval evaluation of `∼ c` on `[l, u]` (`main.tex:410-413`). -/
noncomputable def pctlCheckInterval (op : PCTLOp) (c l u : ℝ) : PCTLVerdict := by
  classical
  exact match op with
  | .lt => if u < c then .pTrue else if c ≤ l then .pFalse else .pUnknown
  | .le => if u ≤ c then .pTrue else if c < l then .pFalse else .pUnknown
  | .gt => if c < l then .pTrue else if u ≤ c then .pFalse else .pUnknown
  | .ge => if c ≤ l then .pTrue else if u < c then .pFalse else .pUnknown

theorem pctlCheckInterval_eq_pTrue_iff (op : PCTLOp) {c l u : ℝ} (hlu : l ≤ u) :
    pctlCheckInterval op c l u = .pTrue ↔ ∀ x, l ≤ x → x ≤ u → op.eval x c := by
  classical
  unfold pctlCheckInterval PCTLOp.eval
  cases op <;> dsimp only
  · split_ifs with h1 h2
    · exact ⟨fun _ x _ hxu => lt_of_le_of_lt hxu h1, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h1 (h u hlu le_rfl)).elim⟩
    · exact ⟨by simp, fun h => (h1 (h u hlu le_rfl)).elim⟩
  · split_ifs with h1 h2
    · exact ⟨fun _ x _ hxu => le_trans hxu h1, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h1 (h u hlu le_rfl)).elim⟩
    · exact ⟨by simp, fun h => (h1 (h u hlu le_rfl)).elim⟩
  · split_ifs with h1 h2
    · exact ⟨fun _ x hlx _ => lt_of_lt_of_le h1 hlx, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h1 (h l le_rfl hlu)).elim⟩
    · exact ⟨by simp, fun h => (h1 (h l le_rfl hlu)).elim⟩
  · split_ifs with h1 h2
    · exact ⟨fun _ x hlx _ => le_trans h1 hlx, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h1 (h l le_rfl hlu)).elim⟩
    · exact ⟨by simp, fun h => (h1 (h l le_rfl hlu)).elim⟩

theorem pctlCheckInterval_eq_pFalse_iff (op : PCTLOp) {c l u : ℝ} (hlu : l ≤ u) :
    pctlCheckInterval op c l u = .pFalse ↔ ∀ x, l ≤ x → x ≤ u → ¬op.eval x c := by
  classical
  unfold pctlCheckInterval PCTLOp.eval
  cases op <;> dsimp only
  · split_ifs with h1 h2
    · exact ⟨by simp, fun h => (h u hlu le_rfl h1).elim⟩
    · exact ⟨fun _ x hlx _ hlt => not_lt_of_ge (le_trans h2 hlx) hlt, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h2 (not_lt.mp (h l le_rfl hlu))).elim⟩
  · split_ifs with h1 h2
    · exact ⟨by simp, fun h => (h u hlu le_rfl h1).elim⟩
    · exact ⟨fun _ x hlx _ hle => not_le_of_gt (lt_of_lt_of_le h2 hlx) hle, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h2 (not_le.mp (h l le_rfl hlu))).elim⟩
  · split_ifs with h1 h2
    · exact ⟨by simp, fun h => (h l le_rfl hlu h1).elim⟩
    · exact ⟨fun _ x _ hxu hgt => not_lt_of_ge (le_trans hxu h2) hgt, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h2 (not_lt.mp (h u hlu le_rfl))).elim⟩
  · split_ifs with h1 h2
    · exact ⟨by simp, fun h => (h l le_rfl hlu h1).elim⟩
    · exact ⟨fun _ x _ hxu hge => not_le_of_gt (lt_of_le_of_lt hxu h2) hge, fun _ => rfl⟩
    · exact ⟨by simp, fun h => (h2 (not_le.mp (h u hlu le_rfl))).elim⟩

/-- Soundness of a `pTrue` verdict from any sound interval `[l, u]` containing `P_{opt_∼}(◇ G)`
(`main.tex:410-413`). -/
theorem pctlCheckInterval_true_sound {S : Type*} [Fintype S] (M : MDP S) (s : S)
    (op : PCTLOp) (c : ℝ) (G : Finset S) {l u : ℝ}
    (hl : l ≤ M.optReachProb G op.optDir s) (hu : M.optReachProb G op.optDir s ≤ u)
    (hres : pctlCheckInterval op c l u = .pTrue) :
    M.pctlSat s op c G := by
  rw [M.pctlSat_iff_optReachProb]
  exact (pctlCheckInterval_eq_pTrue_iff op (le_trans hl hu)).mp hres _ hl hu

/-- Soundness of a `pFalse` verdict from any sound interval `[l, u]` containing `P_{opt_∼}(◇ G)`
(`main.tex:410-413`). -/
theorem pctlCheckInterval_false_sound {S : Type*} [Fintype S] (M : MDP S) (s : S)
    (op : PCTLOp) (c : ℝ) (G : Finset S) {l u : ℝ}
    (hl : l ≤ M.optReachProb G op.optDir s) (hu : M.optReachProb G op.optDir s ≤ u)
    (hres : pctlCheckInterval op c l u = .pFalse) :
    ¬M.pctlSat s op c G := by
  rw [M.pctlSat_iff_optReachProb]
  exact (pctlCheckInterval_eq_pFalse_iff op (le_trans hl hu)).mp hres _ hl hu

/-- Exact Interval Iteration eventually decides `P_{∼ c}(◇ G)` whenever the true probability
differs from the threshold `c` (`main.tex:411`). -/
theorem MDP.pctl_decided_of_ne {S : Type*} [Fintype S] (M : MDP S) (s : S)
    (op : PCTLOp) (c : ℝ) (G : Finset S)
    (huniq : op.optDir = .min ∨ M.NoNonTrivialEC G)
    (hne : M.optReachProb G op.optDir s ≠ c) :
    ∃ k : ℕ, pctlCheckInterval op c
      (M.iiLowerJacobi G op.optDir k s : ℝ)
      (M.iiUpperJacobi G op.optDir k s : ℝ) ≠ .pUnknown := by
  have hL := M.tendsto_iiLowerJacobi G op.optDir s
  have hU := M.tendsto_iiUpperJacobi G op.optDir huniq s
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := (hU.eventually (Iio_mem_nhds hlt)).exists
    refine ⟨k, ?_⟩
    have hlu : (M.iiLowerJacobi G op.optDir k s : ℝ) ≤ (M.iiUpperJacobi G op.optDir k s : ℝ) :=
      le_trans (M.iiLowerJacobi_le_optReachProb G op.optDir k s)
        (M.optReachProb_le_iiUpperJacobi G op.optDir k s)
    cases op with
    | lt =>
      have ht : pctlCheckInterval .lt c _ _ = .pTrue :=
        (pctlCheckInterval_eq_pTrue_iff .lt hlu).mpr fun x _ hx => lt_of_le_of_lt hx hk
      rw [ht]; decide
    | le =>
      have ht : pctlCheckInterval .le c _ _ = .pTrue :=
        (pctlCheckInterval_eq_pTrue_iff .le hlu).mpr fun x _ hx => le_of_lt (lt_of_le_of_lt hx hk)
      rw [ht]; decide
    | gt =>
      have hf : pctlCheckInterval .gt c _ _ = .pFalse :=
        (pctlCheckInterval_eq_pFalse_iff .gt hlu).mpr fun x _ hx h =>
          not_lt_of_ge (le_of_lt (lt_of_le_of_lt hx hk)) h
      rw [hf]; decide
    | ge =>
      have hf : pctlCheckInterval .ge c _ _ = .pFalse :=
        (pctlCheckInterval_eq_pFalse_iff .ge hlu).mpr fun x _ hx h =>
          not_le_of_gt (lt_of_le_of_lt hx hk) h
      rw [hf]; decide
  · obtain ⟨k, hk⟩ := (hL.eventually (Ioi_mem_nhds hgt)).exists
    refine ⟨k, ?_⟩
    have hlu : (M.iiLowerJacobi G op.optDir k s : ℝ) ≤ (M.iiUpperJacobi G op.optDir k s : ℝ) :=
      le_trans (M.iiLowerJacobi_le_optReachProb G op.optDir k s)
        (M.optReachProb_le_iiUpperJacobi G op.optDir k s)
    cases op with
    | lt =>
      have hf : pctlCheckInterval .lt c _ _ = .pFalse :=
        (pctlCheckInterval_eq_pFalse_iff .lt hlu).mpr fun x hx _ h =>
          not_lt_of_ge (le_of_lt (lt_of_lt_of_le hk hx)) h
      rw [hf]; decide
    | le =>
      have hf : pctlCheckInterval .le c _ _ = .pFalse :=
        (pctlCheckInterval_eq_pFalse_iff .le hlu).mpr fun x hx _ h =>
          not_le_of_gt (lt_of_lt_of_le hk hx) h
      rw [hf]; decide
    | gt =>
      have ht : pctlCheckInterval .gt c _ _ = .pTrue :=
        (pctlCheckInterval_eq_pTrue_iff .gt hlu).mpr fun x hx _ => lt_of_lt_of_le hk hx
      rw [ht]; decide
    | ge =>
      have ht : pctlCheckInterval .ge c _ _ = .pTrue :=
        (pctlCheckInterval_eq_pTrue_iff .ge hlu).mpr fun x hx _ => le_of_lt (lt_of_lt_of_le hk hx)
      rw [ht]; decide

end Papers.arxiv_2110_08785
