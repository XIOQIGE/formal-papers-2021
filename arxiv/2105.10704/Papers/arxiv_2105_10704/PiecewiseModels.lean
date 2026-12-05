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
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_10704.LinearModels
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Concave Matching Market Models (*1SAD* and *1NAD*)

Formalization of Models 3 and 4 (*1SAD*, *1NAD*, and the Leontief special case) together
with their convex programs (`eq.CP-SPLC` and `eq.CP-NPLC`) and generalization hierarchy
(*1LF* $\hookrightarrow$ *1LAD* $\hookrightarrow$ *1SAD* $\hookrightarrow$ *1NAD*,
Leontief $\hookrightarrow$ *1NAD*) from Sections 3.1 and 4 of Hosseini and Vazirani
(`arXiv:2105.10704`, `main.tex:627-645, 694-717`).

## Main definitions

* `Papers.arxiv_2105_10704.SPLCFunction`, `SPLCFunction.eval`, `SPLCFunction.greedyAlloc`:
  separable piecewise-linear concave utility functions and greedy segment allocations.
* `Papers.arxiv_2105_10704.OneSidedSPLC` and `OneSidedSPLC.IsSPLCProgramFeasible`:
  the *1SAD* matching market and Program (`eq.CP-SPLC`).
* `Papers.arxiv_2105_10704.NPLCUtility`, `NPLCUtility.eval`, `NPLCUtility.leontief`:
  non-separable piecewise-linear concave utilities and the Leontief special case.
* `Papers.arxiv_2105_10704.OneSidedNPLC` and `OneSidedNPLC.IsNPLCProgramFeasible`:
  the *1NAD* matching market and Program (`eq.CP-NPLC`).

## Main results

* `Papers.arxiv_2105_10704.SPLCFunction.sum_mul_le_eval` and `sum_mul_greedyAlloc`:
  exactness and optimality of greedy segment filling.
* `Papers.arxiv_2105_10704.SPLCFunction.eval_eq_inf_affine`: lower-envelope representation
  of every SPLC function as a finite minimum of nonnegative supporting affine lines.
* `Papers.arxiv_2105_10704.OneSidedSPLC.eq_nashSolution_iff_isMaxOn_cpSPLC`: exact
  equivalence between *1SAD* Nash bargaining and Program (`eq.CP-SPLC`).
* `Papers.arxiv_2105_10704.OneSidedNPLC.eq_nashSolution_iff_isMaxOn_cpNPLC`: exact
  equivalence between *1NAD* Nash bargaining and Program (`eq.CP-NPLC`).
* `Papers.arxiv_2105_10704.OneSidedSPLC.toOneSidedNPLC_agentUtility`: exact embedding
  showing *1NAD* generalizes *1SAD* (and hence *1LAD*, *1LF*, and Leontief).
* `Papers.arxiv_2105_10704.models_nondegenerate_witness`: joint non-degenerate witness
  instantiating *1LAD*, *1SAD*, *1NAD*, and *2LF*.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

/-! ### Model 3 (`1SAD`, `main.tex:627-633`, Program `eq.CP-SPLC`, `main.tex:695-704`) -/

/-- A nonnegative, nondecreasing, piecewise-linear concave utility function $f : \mathbb{R}_+ \to
\mathbb{R}_+$ with `numFiniteSegs + 1` segments ordered by nonincreasing slope, where the first
`numFiniteSegs` segments have finite lengths `len` and the last segment has unbounded length
(`main.tex:629-632`). -/
structure SPLCFunction where
  /-- Number of finite-length segments (total number of segments is `numFiniteSegs + 1`). -/
  numFiniteSegs : ℕ
  /-- Segment slopes $u_k \ge 0$ in nonincreasing order (`slope_antitone`). -/
  slope : Fin (numFiniteSegs + 1) → ℝ
  /-- All slopes are nonnegative. -/
  slope_nonneg : ∀ k, 0 ≤ slope k
  /-- Slopes are nonincreasing (diminishing marginal utility). -/
  slope_antitone : Antitone slope
  /-- Lengths $l_k \ge 0$ of the first `numFiniteSegs` bounded segments. -/
  len : Fin numFiniteSegs → ℝ
  /-- All segment lengths are nonnegative. -/
  len_nonneg : ∀ k, 0 ≤ len k

namespace SPLCFunction

/-- Cumulative length breakpoint $L_{m+1} = \sum_{r \le m} l_r$ after segment $m$. -/
def breakpoint (f : SPLCFunction) (m : Fin f.numFiniteSegs) : ℝ :=
  ∑ r : Fin f.numFiniteSegs with r ≤ m, f.len r

/-- Cumulative length breakpoint before segment $k$: $L_0 = 0$, $L_{m+1} = \sum_{r \le m} l_r$. -/
def startPoint (f : SPLCFunction) (k : Fin (f.numFiniteSegs + 1)) : ℝ :=
  ∑ r : Fin f.numFiniteSegs with r.castSucc < k, f.len r

/-- Every `breakpoint` is nonnegative. -/
theorem breakpoint_nonneg (f : SPLCFunction) (m : Fin f.numFiniteSegs) :
    0 ≤ f.breakpoint m :=
  Finset.sum_nonneg fun r _ ↦ f.len_nonneg r

/-- `startPoint` at `0` is `0`. -/
theorem startPoint_zero (f : SPLCFunction) : f.startPoint 0 = 0 := by
  simp [startPoint]

/-- `startPoint` at `m.succ` equals `breakpoint m`. -/
theorem startPoint_succ (f : SPLCFunction) (m : Fin f.numFiniteSegs) :
    f.startPoint m.succ = f.breakpoint m := by
  unfold startPoint breakpoint
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp h),
    fun h ↦ Fin.lt_def.mpr (Nat.lt_succ_of_le h)⟩

/-- `startPoint m.castSucc + f.len m = breakpoint m`. -/
theorem startPoint_add_len (f : SPLCFunction) (m : Fin f.numFiniteSegs) :
    f.startPoint m.castSucc + f.len m = f.breakpoint m := by
  rw [← startPoint_succ]
  unfold startPoint
  have hset : (Finset.univ.filter fun r : Fin f.numFiniteSegs ↦ r.castSucc < m.succ) =
      insert m (Finset.univ.filter fun r : Fin f.numFiniteSegs ↦ r.castSucc < m.castSucc) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hnotmem : m ∉ Finset.univ.filter
      (fun r : Fin f.numFiniteSegs ↦ r.castSucc < m.castSucc) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Evaluation of an SPLC function on $t \ge 0$ via Abel summation:
$f(t) = u_K t + \sum_{m < K} (u_m - u_{m+1}) \min(t, L_{m+1})$. -/
def eval (f : SPLCFunction) (t : ℝ) : ℝ :=
  f.slope (Fin.last f.numFiniteSegs) * t +
    ∑ m : Fin f.numFiniteSegs,
      (f.slope m.castSucc - f.slope m.succ) * min t (f.breakpoint m)

/-- `f.eval 0 = 0`. -/
@[simp]
theorem eval_zero (f : SPLCFunction) : f.eval 0 = 0 := by
  unfold eval
  rw [mul_zero, zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [min_eq_left (f.breakpoint_nonneg m), mul_zero]

/-- `f.eval t ≥ 0` for `t ≥ 0`. -/
theorem eval_nonneg (f : SPLCFunction) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f.eval t := by
  unfold eval
  refine add_nonneg (mul_nonneg (f.slope_nonneg _) ht) (Finset.sum_nonneg fun m _ ↦ ?_)
  have hdiff : 0 ≤ f.slope m.castSucc - f.slope m.succ :=
    sub_nonneg.mpr (f.slope_antitone (Fin.castSucc_le_succ m))
  exact mul_nonneg hdiff (le_min ht (f.breakpoint_nonneg m))

/-- `f.eval` is monotone on `ℝ`. -/
theorem monotone_eval (f : SPLCFunction) : Monotone f.eval := by
  intro t₁ t₂ hle
  unfold eval
  refine add_le_add (mul_le_mul_of_nonneg_left hle (f.slope_nonneg _))
    (Finset.sum_le_sum fun m _ ↦ ?_)
  have hdiff : 0 ≤ f.slope m.castSucc - f.slope m.succ :=
    sub_nonneg.mpr (f.slope_antitone (Fin.castSucc_le_succ m))
  exact mul_le_mul_of_nonneg_left (min_le_min_right _ hle) hdiff

/-- `f.eval` is continuous. -/
@[fun_prop]
theorem continuous_eval (f : SPLCFunction) : Continuous f.eval :=
  (continuous_const.mul continuous_id).add
    (continuous_finsetSum Finset.univ fun _ _ ↦
      continuous_const.mul (continuous_id.min continuous_const))

/-- `f.eval` is concave on `Set.univ` (hence on `[0, ∞)`). -/
theorem concaveOn_eval (f : SPLCFunction) : ConcaveOn ℝ Set.univ f.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [eval, smul_eq_mul]
  have hmin : ∀ m : Fin f.numFiniteSegs,
      a * min x (f.breakpoint m) + b * min y (f.breakpoint m) ≤
        min (a * x + b * y) (f.breakpoint m) := by
    intro m
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc
        a * min x (f.breakpoint m) + b * min y (f.breakpoint m) ≤
            a * f.breakpoint m + b * f.breakpoint m :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = (a + b) * f.breakpoint m := (add_mul a b _).symm
        _ = f.breakpoint m := by rw [hab, one_mul]
  have hsum : a * ∑ m : Fin f.numFiniteSegs,
        (f.slope m.castSucc - f.slope m.succ) * min x (f.breakpoint m) +
      b * ∑ m : Fin f.numFiniteSegs,
        (f.slope m.castSucc - f.slope m.succ) * min y (f.breakpoint m) ≤
      ∑ m : Fin f.numFiniteSegs,
        (f.slope m.castSucc - f.slope m.succ) * min (a * x + b * y) (f.breakpoint m) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hdiff : 0 ≤ f.slope m.castSucc - f.slope m.succ :=
      sub_nonneg.mpr (f.slope_antitone (Fin.castSucc_le_succ m))
    calc
      a * ((f.slope m.castSucc - f.slope m.succ) * min x (f.breakpoint m)) +
          b * ((f.slope m.castSucc - f.slope m.succ) * min y (f.breakpoint m)) =
          (f.slope m.castSucc - f.slope m.succ) *
            (a * min x (f.breakpoint m) + b * min y (f.breakpoint m)) := by ring
      _ ≤ (f.slope m.castSucc - f.slope m.succ) * min (a * x + b * y) (f.breakpoint m) :=
        mul_le_mul_of_nonneg_left (hmin m) hdiff
  linarith

/-- Greedy segment allocation filling higher-slope segments first for an amount $t \ge 0$. -/
def greedyAlloc (f : SPLCFunction) (t : ℝ) (k : Fin (f.numFiniteSegs + 1)) : ℝ :=
  if h : k.val < f.numFiniteSegs then
    min (f.len ⟨k.val, h⟩) (max 0 (t - f.startPoint k))
  else
    max 0 (t - f.startPoint k)

/-- Telescoping sum of successive differences on `Fin (K + 1)`. -/
private theorem sum_sub_succ_fin {K : ℕ} (v : Fin (K + 1) → ℝ) :
    ∑ m : Fin K, (v m.castSucc - v m.succ) = v 0 - v (Fin.last K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec := ih (fun k ↦ v k.castSucc)
    have hsum : ∑ m : Fin K, (v m.castSucc.castSucc - v m.castSucc.succ) =
        v (0 : Fin (K + 1)).castSucc - v (Fin.last K).castSucc := by
      simpa only [Fin.succ_castSucc] using hrec
    have hzero : (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) := rfl
    have hlast_eq : (Fin.last K).succ = Fin.last (K + 1) := by ext; simp
    rw [hsum, hzero, hlast_eq]
    ring

/-- Abel summation identity for any sequences `u, y : Fin (K + 1) → ℝ`. -/
private theorem abel_sum_fin {K : ℕ} (u y : Fin (K + 1) → ℝ) :
    ∑ k : Fin (K + 1), u k * y k =
      u (Fin.last K) * (∑ k : Fin (K + 1), y k) +
        ∑ m : Fin K, (u m.castSucc - u m.succ) *
          (∑ k : Fin (K + 1) with k ≤ m.castSucc, y k) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    let u' : Fin (K + 1) → ℝ := fun k ↦ u k.succ
    let y' : Fin (K + 1) → ℝ := fun k ↦ y k.succ
    have hih := ih u' y'
    rw [Fin.sum_univ_succ (f := fun k : Fin (K + 2) ↦ u k * y k),
      Fin.sum_univ_succ (f := y),
      Fin.sum_univ_succ (f := fun m : Fin (K + 1) ↦
        (u m.castSucc - u m.succ) * ∑ k : Fin (K + 2) with k ≤ m.castSucc, y k)]
    have hfirst : ∑ k : Fin (K + 2) with k ≤ (0 : Fin (K + 1)).castSucc, y k = y 0 := by
      have hset : (Finset.univ.filter fun k : Fin (K + 2) ↦ k ≤ (0 : Fin (K + 1)).castSucc) =
          {0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_zero, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_singleton]
    have htail : ∀ m : Fin K,
        ∑ k : Fin (K + 2) with k ≤ m.succ.castSucc, y k =
          y 0 + ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k := by
      intro m
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter
        (fun k : Fin (K + 2) ↦ k ≤ m.succ.castSucc)) (p := fun k : Fin (K + 2) ↦ k = 0)]
      have h0 : ∑ k ∈ (Finset.univ.filter fun k : Fin (K + 2) ↦ k ≤ m.succ.castSucc).filter
          (fun k ↦ k = 0), y k = y 0 := by
        have hset : (Finset.univ.filter fun k : Fin (K + 2) ↦ k ≤ m.succ.castSucc).filter
            (fun k ↦ k = 0) = {0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact Fin.zero_le _, h⟩⟩
        rw [hset, Finset.sum_singleton]
      have hpos : ∑ k ∈ (Finset.univ.filter fun k : Fin (K + 2) ↦ k ≤ m.succ.castSucc).filter
          (fun k ↦ ¬k = 0), y k = ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k := by
        refine Finset.sum_bij (fun k hk ↦ k.pred (by
            simp only [Finset.mem_filter] at hk; exact hk.2)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rw [Fin.le_iff_val_le_val, Fin.val_pred, Fin.val_castSucc]
          have h1 : k.val ≤ m.val + 1 := by
            simpa [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] using hk.1
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : k₁ ≠ 0 := by simp only [Finset.mem_filter] at hk₁; exact hk₁.2
          have h2 : k₂ ≠ 0 := by simp only [Finset.mem_filter] at hk₂; exact hk₂.2
          simpa using congrArg Fin.succ heq
        · intro k hk
          refine ⟨k.succ, ?_, Fin.pred_succ k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          refine ⟨?_, Fin.succ_ne_zero k⟩
          rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_succ]
          exact Nat.succ_le_succ hk
        · intro k hk
          have h1 : k ≠ 0 := by simp only [Finset.mem_filter] at hk; exact hk.2
          simp [y', Fin.succ_pred k h1]
      rw [h0, hpos]
    have htele : ∑ m : Fin K, (u m.succ.castSucc - u m.succ.succ) =
        u (0 : Fin (K + 1)).succ - u (Fin.last (K + 1)) := by
      have h1 := sum_sub_succ_fin u'
      have h0 : u' 0 = u (0 : Fin (K + 1)).succ := rfl
      have hl : u' (Fin.last K) = u (Fin.last (K + 1)) := by simp [u', Fin.succ_last]
      rw [h0, hl] at h1
      simpa only [u', Fin.succ_castSucc] using h1
    have hsum_split : ∑ m : Fin K,
        (u m.succ.castSucc - u m.succ.succ) *
          ∑ k : Fin (K + 2) with k ≤ m.succ.castSucc, y k =
        (u (0 : Fin (K + 1)).succ - u (Fin.last (K + 1))) * y 0 +
          ∑ m : Fin K, (u' m.castSucc - u' m.succ) *
            ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k := by
      calc
        ∑ m : Fin K, (u m.succ.castSucc - u m.succ.succ) *
            ∑ k : Fin (K + 2) with k ≤ m.succ.castSucc, y k =
            ∑ m : Fin K, ((u m.succ.castSucc - u m.succ.succ) * y 0 +
              (u' m.castSucc - u' m.succ) * ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [htail m, mul_add]
          rfl
        _ = (∑ m : Fin K, (u m.succ.castSucc - u m.succ.succ) * y 0) +
              ∑ m : Fin K, (u' m.castSucc - u' m.succ) *
                ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k := Finset.sum_add_distrib
        _ = (u (0 : Fin (K + 1)).succ - u (Fin.last (K + 1))) * y 0 +
              ∑ m : Fin K, (u' m.castSucc - u' m.succ) *
                ∑ k : Fin (K + 1) with k ≤ m.castSucc, y' k := by
          rw [← Finset.sum_mul, htele]
    have hlast_eq : u' (Fin.last K) = u (Fin.last (K + 1)) := by simp [u', Fin.succ_last]
    have hzero_eq : (0 : Fin (K + 1)).castSucc = 0 := rfl
    rw [hfirst, hsum_split]
    dsimp only [u', y'] at hih hlast_eq
    rw [hih, hlast_eq, hzero_eq]
    ring

/-- **Greedy optimality upper bound**: any valid segment allocation `y` achieves utility at most
`f.eval (∑ k, y k)`. -/
theorem sum_mul_le_eval (f : SPLCFunction) {y : Fin (f.numFiniteSegs + 1) → ℝ}
    (hy_nn : ∀ k, 0 ≤ y k) (hy_len : ∀ m : Fin f.numFiniteSegs, y m.castSucc ≤ f.len m) :
    ∑ k : Fin (f.numFiniteSegs + 1), f.slope k * y k ≤ f.eval (∑ k, y k) := by
  rw [abel_sum_fin, eval]
  refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
  have hdiff : 0 ≤ f.slope m.castSucc - f.slope m.succ :=
    sub_nonneg.mpr (f.slope_antitone (Fin.castSucc_le_succ m))
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hdiff
  · exact Finset.sum_le_univ_sum_of_nonneg hy_nn
  · unfold breakpoint
    calc
      ∑ k : Fin (f.numFiniteSegs + 1) with k ≤ m.castSucc, y k =
          ∑ r : Fin f.numFiniteSegs with r ≤ m, y r.castSucc := by
        refine Finset.sum_bij (fun k hk ↦ ⟨k.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
              Fin.val_castSucc] at hk
            omega⟩) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
            Fin.val_castSucc] at hk ⊢
          exact hk
        · intro k₁ _ k₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro r hr
          refine ⟨r.castSucc, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact Fin.castSucc_le_castSucc_iff.mpr hr
        · intro k _; rfl
      _ ≤ ∑ r : Fin f.numFiniteSegs with r ≤ m, f.len r :=
        Finset.sum_le_sum fun r _ ↦ hy_len r

/-- Partial sum of `greedyAlloc` up to `m.castSucc` equals `min t (f.breakpoint m)`. -/
private theorem sum_greedyAlloc_le (f : SPLCFunction) {t : ℝ} (ht : 0 ≤ t)
    (m : Fin f.numFiniteSegs) :
    ∑ k : Fin (f.numFiniteSegs + 1) with k ≤ m.castSucc, f.greedyAlloc t k =
      min t (f.breakpoint m) := by
  rcases f with ⟨K, slope, hsn, hsa, len, hln⟩
  let g : SPLCFunction := ⟨K, slope, hsn, hsa, len, hln⟩
  rcases m with ⟨mv, hmv⟩
  induction mv with
  | zero =>
    have hset : (Finset.univ.filter fun k : Fin (K + 1) ↦
        k ≤ (⟨0, hmv⟩ : Fin K).castSucc) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_zero, Fin.ext_iff]
      omega
    change ∑ k : Fin (K + 1) with k ≤ (⟨0, hmv⟩ : Fin K).castSucc, g.greedyAlloc t k =
      min t (g.breakpoint ⟨0, hmv⟩)
    rw [hset, Finset.sum_singleton]
    have hlt : (0 : Fin (K + 1)).val < g.numFiniteSegs := hmv
    simp only [greedyAlloc, hlt, dite_true, startPoint_zero, sub_zero, max_eq_right ht]
    have hbp : g.breakpoint ⟨0, hmv⟩ = g.len ⟨0, hmv⟩ := by
      unfold breakpoint
      have hs : (Finset.univ.filter fun r : Fin g.numFiniteSegs ↦ r ≤ ⟨0, hmv⟩) = {⟨0, hmv⟩} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      rw [hs, Finset.sum_singleton]
    rw [hbp, min_comm]
    rfl
  | succ p ih =>
    dsimp only at hmv
    let mp : Fin K := ⟨p, by omega⟩
    let ms : Fin K := ⟨p + 1, hmv⟩
    have hih := ih (show p < g.numFiniteSegs from by dsimp only [g]; omega)
    have hset : (Finset.univ.filter fun k : Fin (K + 1) ↦ k ≤ ms.castSucc) =
        insert ms.castSucc (Finset.univ.filter fun k : Fin (K + 1) ↦ k ≤ mp.castSucc) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.ext_iff, ms, mp]
      omega
    have hnotmem : ms.castSucc ∉
        Finset.univ.filter (fun k : Fin (K + 1) ↦ k ≤ mp.castSucc) := by
      simp [Fin.le_iff_val_le_val, ms, mp]
    change ∑ k : Fin (K + 1) with k ≤ ms.castSucc, g.greedyAlloc t k = min t (g.breakpoint ms)
    rw [hset, Finset.sum_insert hnotmem]
    change g.greedyAlloc t ms.castSucc +
      ∑ k : Fin (K + 1) with k ≤ mp.castSucc, g.greedyAlloc t k = min t (g.breakpoint ms)
    rw [hih]
    have hlt : ms.castSucc.val < g.numFiniteSegs := hmv
    have hstart : g.startPoint ms.castSucc = g.breakpoint mp := by
      have : ms.castSucc = mp.succ := by ext; simp [ms, mp]
      rw [this, startPoint_succ]
    have hbp : g.breakpoint mp + g.len ms = g.breakpoint ms := by
      rw [← hstart, startPoint_add_len]
    simp only [greedyAlloc, hlt, dite_true, hstart]
    have hfin : (⟨ms.castSucc.val, hlt⟩ : Fin g.numFiniteSegs) = ms := by ext; simp [ms]
    rw [hfin]
    have hlen_nn : 0 ≤ g.len ms := g.len_nonneg ms
    by_cases h1 : t ≤ g.breakpoint mp
    · rw [min_eq_left h1, max_eq_left (by linarith), min_eq_right hlen_nn, zero_add,
        min_eq_left (by linarith)]
    · push Not at h1
      rw [min_eq_right (le_of_lt h1), max_eq_right (by linarith)]
      by_cases h2 : t ≤ g.breakpoint ms
      · rw [min_eq_right (by linarith), min_eq_left h2]; ring
      · push Not at h2
        rw [min_eq_left (by linarith), min_eq_right (le_of_lt h2), add_comm, hbp]

/-- Total allocation of `greedyAlloc` equals $t$ for $t \ge 0$. -/
theorem sum_greedyAlloc (f : SPLCFunction) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin (f.numFiniteSegs + 1), f.greedyAlloc t k = t := by
  rcases f with ⟨K, slope, hsn, hsa, len, hln⟩
  cases K with
  | zero =>
    simp [greedyAlloc, startPoint_zero, max_eq_right ht]
  | succ K' =>
    let f : SPLCFunction := ⟨K' + 1, slope, hsn, hsa, len, hln⟩
    change ∑ k : Fin (f.numFiniteSegs + 1), f.greedyAlloc t k = t
    rw [Fin.sum_univ_castSucc]
    have hlast_not : ¬ (Fin.last f.numFiniteSegs).val < f.numFiniteSegs := by simp
    let mlast : Fin f.numFiniteSegs := ⟨K', by simp [f]⟩
    have hsum_init : ∑ k : Fin f.numFiniteSegs, f.greedyAlloc t k.castSucc =
        min t (f.breakpoint mlast) := by
      have hbij : ∑ k : Fin f.numFiniteSegs, f.greedyAlloc t k.castSucc =
          ∑ k : Fin (f.numFiniteSegs + 1) with k ≤ mlast.castSucc, f.greedyAlloc t k := by
        refine Finset.sum_bij (fun k _ ↦ k.castSucc) ?_ ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
            Fin.val_castSucc, mlast]
          have := k.isLt
          dsimp only [f] at this ⊢
          omega
        · intro k₁ _ k₂ _ heq; exact Fin.castSucc_inj.mp heq
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
            Fin.val_castSucc, mlast] at hk
          exact ⟨⟨k.val, by dsimp only [f]; omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro k _; rfl
      rw [hbij, sum_greedyAlloc_le f ht]
    have hstart_last : f.startPoint (Fin.last f.numFiniteSegs) = f.breakpoint mlast := by
      have hsucc : Fin.last f.numFiniteSegs = mlast.succ := by ext; simp [mlast, f]
      rw [hsucc, startPoint_succ]
    rw [hsum_init]
    simp only [greedyAlloc, hlast_not, dite_false, hstart_last]
    by_cases hle : t ≤ f.breakpoint mlast
    · rw [min_eq_left hle, max_eq_left (by linarith), add_zero]
    · push Not at hle
      rw [min_eq_right (le_of_lt hle), max_eq_right (by linarith)]
      ring

/-- `greedyAlloc` is nonnegative. -/
theorem greedyAlloc_nonneg (f : SPLCFunction) (t : ℝ) (k : Fin (f.numFiniteSegs + 1)) :
    0 ≤ f.greedyAlloc t k := by
  unfold greedyAlloc
  split_ifs with h
  · exact le_min (f.len_nonneg _) (le_max_left _ _)
  · exact le_max_left _ _

/-- `greedyAlloc` respects every finite segment's length bound. -/
theorem greedyAlloc_le_len (f : SPLCFunction) (t : ℝ) (m : Fin f.numFiniteSegs) :
    f.greedyAlloc t m.castSucc ≤ f.len m := by
  unfold greedyAlloc
  simp only [Fin.val_castSucc, m.isLt, dite_true, Fin.eta, min_le_left]

/-- **Greedy exactness**: `greedyAlloc` achieves exact utility `f.eval t` for every $t \ge 0$. -/
theorem sum_mul_greedyAlloc (f : SPLCFunction) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k : Fin (f.numFiniteSegs + 1), f.slope k * f.greedyAlloc t k = f.eval t := by
  rw [abel_sum_fin, sum_greedyAlloc f ht, eval]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_greedyAlloc_le f ht m]

/-- Supporting intercept $\beta_k = \sum_{r < k} (u_r - u_k) l_r \ge 0$ of segment $k$, used to
express an SPLC function as the pointwise minimum of affine functions (`main.tex:611`). -/
def segIntercept (f : SPLCFunction) (k : Fin (f.numFiniteSegs + 1)) : ℝ :=
  ∑ r : Fin f.numFiniteSegs with r.castSucc < k, (f.slope r.castSucc - f.slope k) * f.len r

/-- Every `segIntercept` is nonnegative. -/
theorem segIntercept_nonneg (f : SPLCFunction) (k : Fin (f.numFiniteSegs + 1)) :
    0 ≤ f.segIntercept k := by
  refine Finset.sum_nonneg fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact mul_nonneg (sub_nonneg.mpr (f.slope_antitone (le_of_lt hr))) (f.len_nonneg r)

/-- `segIntercept 0 = 0`. -/
theorem segIntercept_zero (f : SPLCFunction) : f.segIntercept 0 = 0 := by
  simp [segIntercept]

/-- Lower-envelope representation: $f(t) = \min_k (u_k t + \beta_k)$ for all $t \ge 0$. -/
theorem eval_eq_inf_affine (f : SPLCFunction) {t : ℝ} (ht : 0 ≤ t) :
    f.eval t =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (f.numFiniteSegs + 1) ↦ f.slope k * t + f.segIntercept k) := by
  symm
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
  · -- Find the active segment `k` containing `t`.
    have hex : ∃ k : Fin (f.numFiniteSegs + 1),
        f.slope k * t + f.segIntercept k ≤ f.eval t := by
      let S := Finset.univ.filter fun m : Fin f.numFiniteSegs ↦ t ≤ f.breakpoint m
      by_cases hS : S.Nonempty
      · let m₀ := S.min' hS
        have ht_le : t ≤ f.breakpoint m₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hlt_prev : ∀ r : Fin f.numFiniteSegs, r < m₀ → f.breakpoint r ≤ t := by
          intro r hr
          by_contra hnot
          push Not at hnot
          have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_of_lt hnot⟩
          exact not_lt_of_ge (Finset.min'_le S r hr_mem) hr
        refine ⟨m₀.castSucc, ?_⟩
        rw [← sum_mul_greedyAlloc f ht]
        have hfull : ∀ r : Fin f.numFiniteSegs, r < m₀ →
            f.greedyAlloc t r.castSucc = f.len r := by
          intro r hr
          have hbp := hlt_prev r hr
          have hadd := f.startPoint_add_len r
          unfold greedyAlloc
          simp only [Fin.val_castSucc, r.isLt, dite_true, Fin.eta]
          rw [max_eq_right (by linarith [f.len_nonneg r]), min_eq_left (by linarith)]
        have hrem : f.greedyAlloc t m₀.castSucc = t - f.startPoint m₀.castSucc := by
          have hge_start : f.startPoint m₀.castSucc ≤ t := by
            cases hm0 : m₀.val with
            | zero =>
              have : m₀.castSucc = 0 := by ext; exact hm0
              rw [this, startPoint_zero]; exact ht
            | succ p =>
              let r : Fin f.numFiniteSegs := ⟨p, by omega⟩
              have hr_lt : r < m₀ := by rw [Fin.lt_def]; simp [r, hm0]
              have hsucc : m₀.castSucc = r.succ := by ext; simp [r, hm0]
              rw [hsucc, startPoint_succ]
              exact hlt_prev r hr_lt
          have hadd := f.startPoint_add_len m₀
          unfold greedyAlloc
          simp only [Fin.val_castSucc, m₀.isLt, dite_true, Fin.eta]
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have hzero : ∀ k : Fin (f.numFiniteSegs + 1), m₀.castSucc < k →
            f.greedyAlloc t k = 0 := by
          intro k hk
          have hstart_ge : f.breakpoint m₀ ≤ f.startPoint k := by
            unfold breakpoint startPoint
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ ↦ f.len_nonneg r)
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hr) hk
          unfold greedyAlloc
          split_ifs with h
          · rw [max_eq_left (by linarith), min_eq_right (f.len_nonneg _)]
          · rw [max_eq_left (by linarith)]
        have hsum_eq : ∑ k : Fin (f.numFiniteSegs + 1), f.slope k * f.greedyAlloc t k =
            f.slope m₀.castSucc * t + f.segIntercept m₀.castSucc := by
          rw [← Finset.sum_subset (s₁ := insert m₀.castSucc
              (Finset.univ.filter fun k : Fin (f.numFiniteSegs + 1) ↦ k < m₀.castSucc))
              (Finset.subset_univ _)]
          · have hnot : m₀.castSucc ∉
                Finset.univ.filter (fun k : Fin (f.numFiniteSegs + 1) ↦ k < m₀.castSucc) := by
              simp
            rw [Finset.sum_insert hnot, hrem]
            have hbij : ∑ k ∈ Finset.univ.filter
                  (fun k : Fin (f.numFiniteSegs + 1) ↦ k < m₀.castSucc),
                  f.slope k * f.greedyAlloc t k =
                ∑ r : Fin f.numFiniteSegs with r.castSucc < m₀.castSucc,
                  f.slope r.castSucc * f.len r := by
              refine Finset.sum_bij (fun k hk ↦ ⟨k.val, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    Fin.val_castSucc] at hk
                  omega⟩) ?_ ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                  Fin.val_castSucc] at hk ⊢
                exact hk
              · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro r hr; exact ⟨r.castSucc, by simpa using hr, rfl⟩
              · intro k hk
                have hk_lt : k.val < m₀.val := by
                  simpa [Finset.mem_filter, Fin.lt_def, Fin.val_castSucc] using hk
                let r : Fin f.numFiniteSegs := ⟨k.val, by omega⟩
                have hr_lt : r < m₀ := Fin.lt_def.mpr hk_lt
                have hcast : r.castSucc = k := by ext; rfl
                change f.slope k * f.greedyAlloc t k = f.slope r.castSucc * f.len r
                rw [hcast, ← hfull r hr_lt, hcast]
            rw [hbij]
            unfold startPoint segIntercept
            rw [mul_sub, Finset.mul_sum]
            have hrew : ∑ r : Fin f.numFiniteSegs with r.castSucc < m₀.castSucc,
                (f.slope r.castSucc - f.slope m₀.castSucc) * f.len r =
                (∑ r : Fin f.numFiniteSegs with r.castSucc < m₀.castSucc,
                  f.slope r.castSucc * f.len r) -
                ∑ r : Fin f.numFiniteSegs with r.castSucc < m₀.castSucc,
                  f.slope m₀.castSucc * f.len r := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hrew]
            ring
          · intro k _ hk_not
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
              not_lt] at hk_not
            rw [hzero k (lt_of_le_of_ne hk_not.2 (Ne.symm hk_not.1)), mul_zero]
        exact le_of_eq hsum_eq.symm
      · -- `t` exceeds every finite breakpoint: last segment is active.
        refine ⟨Fin.last f.numFiniteSegs, ?_⟩
        have hgt_all : ∀ r : Fin f.numFiniteSegs, f.breakpoint r < t := by
          intro r
          by_contra hle
          push Not at hle
          exact hS ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩⟩
        rw [← sum_mul_greedyAlloc f ht, Fin.sum_univ_castSucc]
        have hfull : ∀ r : Fin f.numFiniteSegs, f.greedyAlloc t r.castSucc = f.len r := by
          intro r
          have hbp := hgt_all r
          have hadd := f.startPoint_add_len r
          unfold greedyAlloc
          simp only [Fin.val_castSucc, r.isLt, dite_true, Fin.eta]
          rw [max_eq_right (by linarith [f.len_nonneg r]), min_eq_left (by linarith)]
        have hlast_not : ¬ (Fin.last f.numFiniteSegs).val < f.numFiniteSegs := by simp
        have hlast_ge : f.startPoint (Fin.last f.numFiniteSegs) ≤ t := by
          rcases Nat.eq_zero_or_pos f.numFiniteSegs with h0 | hpos
          · have : Fin.last f.numFiniteSegs = 0 := by ext; simp [h0]
            rw [this, startPoint_zero]; exact ht
          · let r : Fin f.numFiniteSegs := ⟨f.numFiniteSegs - 1, Nat.sub_lt hpos Nat.one_pos⟩
            have hsucc : Fin.last f.numFiniteSegs = r.succ := by
              ext; simp [r]; omega
            rw [hsucc, startPoint_succ]
            exact le_of_lt (hgt_all r)
        have hrem : f.greedyAlloc t (Fin.last f.numFiniteSegs) =
            t - f.startPoint (Fin.last f.numFiniteSegs) := by
          simp only [greedyAlloc, hlast_not, dite_false, max_eq_right (sub_nonneg.mpr hlast_ge)]
        have hfilt : (Finset.univ.filter fun r : Fin f.numFiniteSegs ↦
            r.castSucc < Fin.last f.numFiniteSegs) = Finset.univ := by
          ext r; simp [Fin.castSucc_lt_last]
        rw [hrem]
        simp_rw [hfull]
        unfold startPoint segIntercept
        rw [hfilt, mul_sub, Finset.mul_sum]
        have hrew : ∑ r : Fin f.numFiniteSegs,
            (f.slope r.castSucc - f.slope (Fin.last f.numFiniteSegs)) * f.len r =
            (∑ r : Fin f.numFiniteSegs, f.slope r.castSucc * f.len r) -
            ∑ r : Fin f.numFiniteSegs, f.slope (Fin.last f.numFiniteSegs) * f.len r := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hrew]
        linarith
    rcases hex with ⟨k, hk⟩
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ k)) hk
  · -- Upper bound: `f.eval t ≤ f.slope k * t + f.segIntercept k` for every `k`.
    have hev : f.eval t = ∑ i : Fin (f.numFiniteSegs + 1), f.slope i * f.greedyAlloc t i :=
      (sum_mul_greedyAlloc f ht).symm
    have hts : f.slope k * t = ∑ i : Fin (f.numFiniteSegs + 1), f.slope k * f.greedyAlloc t i := by
      rw [← Finset.mul_sum, sum_greedyAlloc f ht]
    have hsplit : f.eval t - f.slope k * t =
        ∑ i : Fin (f.numFiniteSegs + 1), (f.slope i - f.slope k) * f.greedyAlloc t i := by
      rw [hev, hts, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hle : ∑ i : Fin (f.numFiniteSegs + 1), (f.slope i - f.slope k) * f.greedyAlloc t i ≤
        f.segIntercept k := by
      calc
        ∑ i : Fin (f.numFiniteSegs + 1), (f.slope i - f.slope k) * f.greedyAlloc t i ≤
            ∑ i : Fin (f.numFiniteSegs + 1) with i < k,
              (f.slope i - f.slope k) * f.greedyAlloc t i := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i < k)]
          have hnonpos : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < k),
              (f.slope i - f.slope k) * f.greedyAlloc t i ≤ 0 := by
            refine Finset.sum_nonpos fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (f.slope_antitone hi))
              (f.greedyAlloc_nonneg t i)
          linarith
        _ = ∑ r : Fin f.numFiniteSegs with r.castSucc < k,
              (f.slope r.castSucc - f.slope k) * f.greedyAlloc t r.castSucc := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i.val, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
              omega⟩) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Fin.val_castSucc] at hi ⊢
            exact hi
          · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro r hr; exact ⟨r.castSucc, by simpa using hr, rfl⟩
          · intro i _; rfl
        _ ≤ ∑ r : Fin f.numFiniteSegs with r.castSucc < k,
              (f.slope r.castSucc - f.slope k) * f.len r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact mul_le_mul_of_nonneg_left (f.greedyAlloc_le_len t r)
            (sub_nonneg.mpr (f.slope_antitone (le_of_lt hr)))
    linarith

/-- Embed a linear slope $u \ge 0$ as a 1-segment `SPLCFunction`. -/
def ofLinear (u : ℝ) (hu : 0 ≤ u) : SPLCFunction where
  numFiniteSegs := 0
  slope := fun _ ↦ u
  slope_nonneg := fun _ ↦ hu
  slope_antitone := fun _ _ _ ↦ le_rfl
  len := Fin.elim0
  len_nonneg := fun k ↦ Fin.elim0 k

/-- `ofLinear u hu` evaluates to `u * t`. -/
@[simp]
theorem eval_ofLinear (u : ℝ) (hu : 0 ≤ u) (t : ℝ) : (ofLinear u hu).eval t = u * t := by
  simp [eval, ofLinear]

end SPLCFunction

/-- **Model 3 (`1SAD`, `main.tex:627-633`)**: Separable piecewise-linear concave Arrow–Debreu
Nash bargaining one-sided matching market. -/
structure OneSidedSPLC (A : Type*) [Fintype A] [DecidableEq A] where
  /-- Separable SPLC utility function $f_i^j$ for each agent $i$ and good $j$. -/
  f : A → A → SPLCFunction
  /-- Nonnegative disagreement point $c \in \mathbb{R}_+^A$. -/
  disagreement : A → ℝ
  /-- Disagreement utilities are nonnegative. -/
  disagreement_nonneg : ∀ i, 0 ≤ disagreement i
  /-- Feasibility: some fractional perfect matching strictly improves over $c$ for every agent. -/
  exists_strictlyFeasible :
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, disagreement i < ∑ j : A, (f i j).eval (x i j)

namespace OneSidedSPLC

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Additively separable utility $u_i(x) = \sum_{j \in G} f_i^j(x_{ij})$ (`main.tex:629`). -/
def agentUtility (M : OneSidedSPLC A) (x : Matrix A A ℝ) (i : A) : ℝ :=
  ∑ j : A, (M.f i j).eval (x i j)

/-- `agentUtility` is continuous in $x$. -/
@[fun_prop]
theorem continuous_agentUtility (M : OneSidedSPLC A) : Continuous M.agentUtility :=
  continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (M.f i j).continuous_eval.comp (continuous_matrixEntry i j)

/-- `agentUtility` is concave on `doublyStochastic ℝ A` for every agent $i$. -/
theorem concaveOn_agentUtility (M : OneSidedSPLC A) (i : A) :
    ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ M.agentUtility x i) := by
  refine ⟨convex_doublyStochastic, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [agentUtility, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact (M.f i j).concaveOn_eval.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The `NashBargainingGame A` associated with a *1SAD* market. -/
def toNashGame (M : OneSidedSPLC A) : NashBargainingGame A :=
  mkMatchingNashGame M.agentUtility M.disagreement M.continuous_agentUtility
    M.concaveOn_agentUtility M.disagreement_nonneg M.exists_strictlyFeasible

/-- Disagreement vector of `M.toNashGame`. -/
@[simp]
theorem toNashGame_disagreement (M : OneSidedSPLC A) :
    M.toNashGame.disagreement = M.disagreement :=
  mkMatchingNashGame_disagreement _ _ _ _ _ _

/-- Segment-level allocation variables $x_{ijk}$ for Program (`eq.CP-SPLC`,
`main.tex:695-704`). -/
abbrev SegAlloc (M : OneSidedSPLC A) : Type _ :=
  ∀ i j : A, Fin ((M.f i j).numFiniteSegs + 1) → ℝ

/-- Utility vector $v_i = \sum_j \sum_k u_{ijk} x_{ijk}$ of a segment allocation
(`main.tex:699`). -/
def segUtility (M : OneSidedSPLC A) (y : M.SegAlloc) (i : A) : ℝ :=
  ∑ j : A, ∑ k : Fin ((M.f i j).numFiniteSegs + 1), (M.f i j).slope k * y i j k

/-- Aggregated fractional matching $x_{ij} = \sum_k x_{ijk}$ obtained from a segment allocation. -/
def aggMatching (M : OneSidedSPLC A) (y : M.SegAlloc) : Matrix A A ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin ((M.f i j).numFiniteSegs + 1), y i j k

/-- Feasibility predicate for Program (`eq.CP-SPLC`, `main.tex:699-703`):
nonnegativity, finite-segment upper bounds $x_{ijk} \le l_{ijk}$, agent/good unit-sum
constraints, and strict individual rationality $v_i > c_i$. -/
def IsSPLCProgramFeasible (M : OneSidedSPLC A) (y : M.SegAlloc) : Prop :=
  (∀ i j k, 0 ≤ y i j k) ∧
  (∀ i j (m : Fin (M.f i j).numFiniteSegs), y i j m.castSucc ≤ (M.f i j).len m) ∧
  (∀ i, ∑ j : A, ∑ k : Fin ((M.f i j).numFiniteSegs + 1), y i j k = 1) ∧
  (∀ j, ∑ i : A, ∑ k : Fin ((M.f i j).numFiniteSegs + 1), y i j k = 1) ∧
  (∀ i, M.disagreement i < M.segUtility y i)

/-- Objective of Program (`eq.CP-SPLC`, `main.tex:696`): $\sum_{i \in A} \log(v_i - c_i)$. -/
noncomputable def cpSPLCObj (M : OneSidedSPLC A) (y : M.SegAlloc) : ℝ :=
  ∑ i : A, Real.log (M.segUtility y i - M.disagreement i)

/-- `cpSPLCObj y` equals `M.toNashGame.logNashObj (M.segUtility y)`. -/
theorem cpSPLCObj_eq_logNashObj (M : OneSidedSPLC A) (y : M.SegAlloc) :
    M.cpSPLCObj y = M.toNashGame.logNashObj (M.segUtility y) := by
  rw [cpSPLCObj, NashBargainingGame.logNashObj_apply, toNashGame_disagreement]

/-- Any feasible segment allocation aggregates to a fractional perfect matching with
`M.segUtility y i ≤ M.agentUtility (M.aggMatching y) i`. -/
theorem segUtility_le_agentUtility (M : OneSidedSPLC A) {y : M.SegAlloc}
    (hy : M.IsSPLCProgramFeasible y) :
    IsFractionalPerfectMatching (M.aggMatching y) ∧
      ∀ i, M.segUtility y i ≤ M.agentUtility (M.aggMatching y) i := by
  refine ⟨(isFractionalPerfectMatching_iff _).mpr ⟨fun i j ↦ ?_, hy.2.2.1, hy.2.2.2.1⟩, fun i ↦ ?_⟩
  · change 0 ≤ ∑ k : Fin ((M.f i j).numFiniteSegs + 1), y i j k
    exact Finset.sum_nonneg fun k _ ↦ hy.1 i j k
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (M.f i j).sum_mul_le_eval (hy.1 i j) (hy.2.1 i j)

/-- Any strictly feasible fractional matching lifts via `greedyAlloc` to a feasible segment
allocation of Program (`eq.CP-SPLC`) with identical utility vector. -/
theorem exists_segAlloc_of_matching (M : OneSidedSPLC A) {x : Matrix A A ℝ}
    (hx : IsFractionalPerfectMatching x) (hstr : ∀ i, M.disagreement i < M.agentUtility x i) :
    ∃ y : M.SegAlloc, M.IsSPLCProgramFeasible y ∧ M.segUtility y = M.agentUtility x := by
  let y : M.SegAlloc := fun i j k ↦ (M.f i j).greedyAlloc (x i j) k
  have hsum : ∀ i j, ∑ k : Fin ((M.f i j).numFiniteSegs + 1), y i j k = x i j :=
    fun i j ↦ (M.f i j).sum_greedyAlloc (nonneg_of_mem_doublyStochastic hx)
  have hutil : M.segUtility y = M.agentUtility x := by
    ext i
    exact Finset.sum_congr rfl fun j _ ↦
      (M.f i j).sum_mul_greedyAlloc (nonneg_of_mem_doublyStochastic hx)
  refine ⟨y, ⟨fun i j k ↦ (M.f i j).greedyAlloc_nonneg _ _,
    fun i j m ↦ (M.f i j).greedyAlloc_le_len _ _,
    fun i ↦ by simp_rw [hsum]; exact sum_row_of_mem_doublyStochastic hx i,
    fun j ↦ by simp_rw [hsum]; exact sum_col_of_mem_doublyStochastic hx j,
    fun i ↦ by rw [hutil]; exact hstr i⟩, hutil⟩

private theorem exists_matching_eq_nash (M : OneSidedSPLC A) :
    ∃ x : Matrix A A ℝ, IsFractionalPerfectMatching x ∧
      (∀ i, M.disagreement i < M.agentUtility x i) ∧
      M.agentUtility x = nashSolution M.toNashGame := by
  rcases exists_matching_eq_nashSolution (U := M.agentUtility) (c := M.disagreement)
    (hU_cont := M.continuous_agentUtility) (hU_conc := M.concaveOn_agentUtility)
    (hc_nn := M.disagreement_nonneg) (hfeas := M.exists_strictlyFeasible) with
    ⟨xstar, hxstar, hxstar_eq⟩
  change M.agentUtility xstar = nashSolution M.toNashGame at hxstar_eq
  refine ⟨xstar, hxstar, fun i ↦ ?_, hxstar_eq⟩
  rw [hxstar_eq, ← toNashGame_disagreement]
  exact disagreement_lt_nashSolution M.toNashGame i

/-- **Convex program equivalence for *1SAD* (`eq.CP-SPLC`, `main.tex:695-704`)**: a feasible
segment allocation $y$ maximizes `M.cpSPLCObj` over `M.IsSPLCProgramFeasible` if and only if
its utility vector `M.segUtility y` equals `nashSolution M.toNashGame`. -/
theorem eq_nashSolution_iff_isMaxOn_cpSPLC (M : OneSidedSPLC A) {y : M.SegAlloc}
    (hy : M.IsSPLCProgramFeasible y) :
    M.segUtility y = nashSolution M.toNashGame ↔
      IsMaxOn M.cpSPLCObj {z | M.IsSPLCProgramFeasible z} y := by
  have hagg := M.segUtility_le_agentUtility hy
  have hy_str : M.segUtility y ∈ M.toNashGame.strictlyIR :=
    NashBargainingGame.mem_strictlyIR.mpr
      ⟨mem_mkMatchingNashGame_feasible.mpr
        ⟨fun i ↦ le_trans (M.disagreement_nonneg i) (le_of_lt (hy.2.2.2.2 i)),
          M.aggMatching y, hagg.1, hagg.2⟩,
        fun i ↦ by rw [toNashGame_disagreement]; exact hy.2.2.2.2 i⟩
  constructor
  · intro heq z hz
    have haggz := M.segUtility_le_agentUtility hz
    have hz_str : M.segUtility z ∈ M.toNashGame.strictlyIR :=
      NashBargainingGame.mem_strictlyIR.mpr
        ⟨mem_mkMatchingNashGame_feasible.mpr
          ⟨fun i ↦ le_trans (M.disagreement_nonneg i) (le_of_lt (hz.2.2.2.2 i)),
            M.aggMatching z, haggz.1, haggz.2⟩,
          fun i ↦ by rw [toNashGame_disagreement]; exact hz.2.2.2.2 i⟩
    change M.cpSPLCObj z ≤ M.cpSPLCObj y
    rw [cpSPLCObj_eq_logNashObj, cpSPLCObj_eq_logNashObj, heq]
    exact le_logNashObj_nashSolution M.toNashGame hz_str
  · intro hmax
    rcases M.exists_matching_eq_nash with ⟨xstar, hxstar, hstr, hxstar_eq⟩
    rcases M.exists_segAlloc_of_matching hxstar hstr with ⟨ystar, hystar_feas, hystar_eq⟩
    have hge : M.toNashGame.logNashObj (nashSolution M.toNashGame) ≤
        M.toNashGame.logNashObj (M.segUtility y) := by
      rw [← hxstar_eq, ← hystar_eq, ← cpSPLCObj_eq_logNashObj, ← cpSPLCObj_eq_logNashObj]
      exact hmax hystar_feas
    exact eq_nashSolution_of_le_logNashObj M.toNashGame hy_str hge

/-- Existence of an optimal segment allocation solving Program (`eq.CP-SPLC`). -/
theorem exists_optimal_cpSPLC (M : OneSidedSPLC A) :
    ∃ y : M.SegAlloc, M.IsSPLCProgramFeasible y ∧
      IsMaxOn M.cpSPLCObj {z | M.IsSPLCProgramFeasible z} y ∧
      M.segUtility y = nashSolution M.toNashGame := by
  rcases M.exists_matching_eq_nash with ⟨xstar, hxstar, hstr, hxstar_eq⟩
  rcases M.exists_segAlloc_of_matching hxstar hstr with ⟨ystar, hystar_feas, hystar_eq⟩
  have heq : M.segUtility ystar = nashSolution M.toNashGame := hystar_eq.trans hxstar_eq
  exact ⟨ystar, hystar_feas, (M.eq_nashSolution_iff_isMaxOn_cpSPLC hystar_feas).mp heq, heq⟩

/-- Every *1LAD* market embeds as a 1-segment *1SAD* market with identical utilities
(`main.tex:611`). -/
def ofOneSidedLinearAD (M : OneSidedLinearAD A) : OneSidedSPLC A where
  f := fun i j ↦ SPLCFunction.ofLinear (M.u i j) (M.u_nonneg i j)
  disagreement := M.disagreement
  disagreement_nonneg := M.disagreement_nonneg
  exists_strictlyFeasible := by
    rcases M.exists_strictlyFeasible with ⟨x, hx, hlt⟩
    exact ⟨x, hx, fun i ↦ by simpa [SPLCFunction.eval_ofLinear] using hlt i⟩

/-- Utility preservation of the *1LAD* $\hookrightarrow$ *1SAD* embedding. -/
theorem ofOneSidedLinearAD_agentUtility (M : OneSidedLinearAD A) (x : Matrix A A ℝ) :
    (ofOneSidedLinearAD M).agentUtility x = M.agentUtility x := by
  ext i
  simp [ofOneSidedLinearAD, agentUtility, OneSidedLinearAD.agentUtility_apply]

end OneSidedSPLC

/-! ### Model 4 (`1NAD`, `main.tex:634-643`, Program `eq.CP-NPLC`, `main.tex:710-716`) -/

/-- A non-separable piecewise-linear concave (NPLC) utility function
$u(b) = \min_{k \le l} (\sum_{j \in G} a_j^k b_j + b^k)$ with $a_j^k, b^k \ge 0$ and
$b^k = 0$ for at least one $k$ (`main.tex:636-638`). -/
structure NPLCUtility (G : Type*) where
  /-- Number of hyperplanes minus one (so there are `numPlanes + 1 ≥ 1` hyperplanes). -/
  numPlanes : ℕ
  /-- Nonnegative linear coefficients $a_j^k$. -/
  coeff : Fin (numPlanes + 1) → G → ℝ
  /-- Nonnegative affine intercepts $b^k$. -/
  intercept : Fin (numPlanes + 1) → ℝ
  /-- All coefficients are nonnegative. -/
  coeff_nonneg : ∀ k j, 0 ≤ coeff k j
  /-- All intercepts are nonnegative. -/
  intercept_nonneg : ∀ k, 0 ≤ intercept k
  /-- At least one intercept is zero so that the empty bundle yields utility zero. -/
  exists_zero_intercept : ∃ k, intercept k = 0

namespace NPLCUtility

variable {G : Type*} [Fintype G]

/-- Evaluation of an NPLC utility on bundle $b : G \to \mathbb{R}$ (`main.tex:637`):
$u(b) = \min_k (\sum_j a_j^k b_j + b^k)$. -/
def eval (U : NPLCUtility G) (b : G → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun k : Fin (U.numPlanes + 1) ↦ (∑ j : G, U.coeff k j * b j) + U.intercept k

/-- The empty bundle has utility zero (`main.tex:638`). -/
@[simp]
theorem eval_zero (U : NPLCUtility G) : U.eval 0 = 0 := by
  unfold eval
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
  · rcases U.exists_zero_intercept with ⟨k₀, hk₀⟩
    calc
      Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ (∑ j : G, U.coeff k j * (0 : G → ℝ) j) + U.intercept k) ≤
          (∑ j : G, U.coeff k₀ j * 0) + U.intercept k₀ :=
        Finset.inf'_le _ (Finset.mem_univ k₀)
      _ = 0 := by simp [hk₀]
  · simp [U.intercept_nonneg k]

/-- `U.eval b ≥ 0` for any nonnegative bundle `b`. -/
theorem eval_nonneg (U : NPLCUtility G) {b : G → ℝ} (hb : ∀ j, 0 ≤ b j) : 0 ≤ U.eval b := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (U.coeff_nonneg k j) (hb j))
    (U.intercept_nonneg k)

/-- `U.eval` is continuous. -/
@[fun_prop]
theorem continuous_eval (U : NPLCUtility G) : Continuous U.eval := by
  unfold eval
  refine Continuous.finset_inf'_apply Finset.univ_nonempty fun k _ ↦ ?_
  exact (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).add continuous_const

/-- `U.eval` is concave on `Set.univ`. -/
theorem concaveOn_eval (U : NPLCUtility G) : ConcaveOn ℝ Set.univ U.eval := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  unfold eval
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
  have hx : Finset.univ.inf' Finset.univ_nonempty
      (fun k' ↦ (∑ j : G, U.coeff k' j * x j) + U.intercept k') ≤
      (∑ j : G, U.coeff k j * x j) + U.intercept k := Finset.inf'_le _ (Finset.mem_univ k)
  have hy : Finset.univ.inf' Finset.univ_nonempty
      (fun k' ↦ (∑ j : G, U.coeff k' j * y j) + U.intercept k') ≤
      (∑ j : G, U.coeff k j * y j) + U.intercept k := Finset.inf'_le _ (Finset.mem_univ k)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : (∑ j : G, U.coeff k j * (a * x j + b * y j)) + U.intercept k =
      a * ((∑ j : G, U.coeff k j * x j) + U.intercept k) +
      b * ((∑ j : G, U.coeff k j * y j) + U.intercept k) := by
    have hsum : ∑ j : G, U.coeff k j * (a * x j + b * y j) =
        a * (∑ j : G, U.coeff k j * x j) + b * (∑ j : G, U.coeff k j * y j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc
      a * ∑ j : G, U.coeff k j * x j + b * ∑ j : G, U.coeff k j * y j + U.intercept k =
          a * ∑ j : G, U.coeff k j * x j + b * ∑ j : G, U.coeff k j * y j +
            (a + b) * U.intercept k := by rw [hab, one_mul]
      _ = a * ((∑ j : G, U.coeff k j * x j) + U.intercept k) +
          b * ((∑ j : G, U.coeff k j * y j) + U.intercept k) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- **Leontief utility special case (`main.tex:640-642`)**: given a nonempty desired good family
`S : Fin (m + 1) → G` and positive ratios `a : G → ℝ` (`0 < a j`), construct the `NPLCUtility G`
whose evaluation is $\min_r (b(S_r) / a(S_r))$. -/
noncomputable def leontief [DecidableEq G] {m : ℕ} (S : Fin (m + 1) → G) (a : G → ℝ)
    (ha : ∀ j, 0 < a j) : NPLCUtility G where
  numPlanes := m
  coeff := fun r j ↦ if j = S r then (a j)⁻¹ else 0
  intercept := fun _ ↦ 0
  coeff_nonneg := fun r j ↦ by
    split_ifs
    · exact le_of_lt (inv_pos.mpr (ha j))
    · exact le_rfl
  intercept_nonneg := fun _ ↦ le_rfl
  exists_zero_intercept := ⟨0, rfl⟩

/-- `leontief` evaluates to $\min_r (b(S_r) / a(S_r))$ (`main.tex:641`). -/
theorem eval_leontief [DecidableEq G] {m : ℕ} (S : Fin (m + 1) → G) (a : G → ℝ)
    (ha : ∀ j, 0 < a j) (b : G → ℝ) :
    (leontief S a ha).eval b =
      Finset.univ.inf' Finset.univ_nonempty fun r : Fin (m + 1) ↦ b (S r) / a (S r) := by
  unfold eval leontief
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun r _ ↦ ?_
  simp [div_eq_inv_mul]

end NPLCUtility

/-- **Model 4 (`1NAD`, `main.tex:634-643`)**: Non-separable piecewise-linear concave Arrow–Debreu
Nash bargaining one-sided matching market. -/
structure OneSidedNPLC (A : Type*) [Fintype A] [DecidableEq A] where
  /-- NPLC utility function $u_i$ for each agent $i \in A$. -/
  util : A → NPLCUtility A
  /-- Nonnegative disagreement point $c \in \mathbb{R}_+^A$. -/
  disagreement : A → ℝ
  /-- Disagreement utilities are nonnegative. -/
  disagreement_nonneg : ∀ i, 0 ≤ disagreement i
  /-- Feasibility: some fractional perfect matching strictly improves over $c$ for every agent. -/
  exists_strictlyFeasible :
    ∃ x ∈ (doublyStochastic ℝ A : Set (Matrix A A ℝ)),
      ∀ i, disagreement i < (util i).eval (x i)

namespace OneSidedNPLC

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Agent utility $u_i(x)$ in *1NAD*. -/
def agentUtility (M : OneSidedNPLC A) (x : Matrix A A ℝ) (i : A) : ℝ :=
  (M.util i).eval (x i)

/-- `agentUtility` is continuous in $x$. -/
@[fun_prop]
theorem continuous_agentUtility (M : OneSidedNPLC A) : Continuous M.agentUtility :=
  continuous_pi fun i ↦ (M.util i).continuous_eval.comp (continuous_apply i)

/-- `agentUtility` is concave on `doublyStochastic ℝ A` for every agent $i$. -/
theorem concaveOn_agentUtility (M : OneSidedNPLC A) (i : A) :
    ConcaveOn ℝ (doublyStochastic ℝ A : Set (Matrix A A ℝ)) (fun x ↦ M.agentUtility x i) := by
  refine ⟨convex_doublyStochastic, fun x _ y _ a b ha hb hab ↦ ?_⟩
  exact (M.util i).concaveOn_eval.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab

/-- The `NashBargainingGame A` associated with a *1NAD* market. -/
def toNashGame (M : OneSidedNPLC A) : NashBargainingGame A :=
  mkMatchingNashGame M.agentUtility M.disagreement M.continuous_agentUtility
    M.concaveOn_agentUtility M.disagreement_nonneg M.exists_strictlyFeasible

/-- Disagreement vector of `M.toNashGame`. -/
@[simp]
theorem toNashGame_disagreement (M : OneSidedNPLC A) :
    M.toNashGame.disagreement = M.disagreement :=
  mkMatchingNashGame_disagreement _ _ _ _ _ _

/-- Feasibility predicate for Program (`eq.CP-NPLC`, `main.tex:710-716`):
$x \in \mathcal{X}$, $v \in \mathbb{R}_+^A$, $v_i \le \sum_j a_{ij}^k x_{ij} + b_i^k$ for all
$i, k$, and $v_i > c_i$. -/
def IsNPLCProgramFeasible (M : OneSidedNPLC A) (p : Matrix A A ℝ × (A → ℝ)) : Prop :=
  IsFractionalPerfectMatching p.1 ∧
  (∀ i, 0 ≤ p.2 i) ∧
  (∀ i (k : Fin ((M.util i).numPlanes + 1)),
    p.2 i ≤ (∑ j : A, (M.util i).coeff k j * p.1 i j) + (M.util i).intercept k) ∧
  (∀ i, M.disagreement i < p.2 i)

/-- Objective of Program (`eq.CP-NPLC`, `main.tex:711`): $\sum_i \log(v_i - c_i)$. -/
noncomputable def cpNPLCObj (M : OneSidedNPLC A) (p : Matrix A A ℝ × (A → ℝ)) : ℝ :=
  ∑ i : A, Real.log (p.2 i - M.disagreement i)

/-- `cpNPLCObj p` equals `M.toNashGame.logNashObj p.2`. -/
theorem cpNPLCObj_eq_logNashObj (M : OneSidedNPLC A) (p : Matrix A A ℝ × (A → ℝ)) :
    M.cpNPLCObj p = M.toNashGame.logNashObj p.2 := by
  rw [cpNPLCObj, NashBargainingGame.logNashObj_apply, toNashGame_disagreement]

private theorem exists_feasible_eq_nash (M : OneSidedNPLC A) :
    ∃ x : Matrix A A ℝ, M.IsNPLCProgramFeasible (x, M.agentUtility x) ∧
      M.agentUtility x = nashSolution M.toNashGame := by
  rcases exists_matching_eq_nashSolution (U := M.agentUtility) (c := M.disagreement)
    (hU_cont := M.continuous_agentUtility) (hU_conc := M.concaveOn_agentUtility)
    (hc_nn := M.disagreement_nonneg) (hfeas := M.exists_strictlyFeasible) with
    ⟨xstar, hxstar, hxstar_eq⟩
  change M.agentUtility xstar = nashSolution M.toNashGame at hxstar_eq
  refine ⟨xstar, ⟨hxstar, fun i ↦ (M.util i).eval_nonneg (fun _ ↦
    nonneg_of_mem_doublyStochastic hxstar),
    fun i k ↦ Finset.inf'_le _ (Finset.mem_univ k), fun i ↦ ?_⟩, hxstar_eq⟩
  change M.disagreement i < M.agentUtility xstar i
  rw [hxstar_eq, ← toNashGame_disagreement]
  exact disagreement_lt_nashSolution M.toNashGame i

/-- **Convex program equivalence for *1NAD* (`eq.CP-NPLC`, `main.tex:710-716`)**: a feasible pair
$(x, v)$ maximizes `M.cpNPLCObj` over `M.IsNPLCProgramFeasible` if and only if
$v = \text{nashSolution } M.\text{toNashGame}$. -/
theorem eq_nashSolution_iff_isMaxOn_cpNPLC (M : OneSidedNPLC A)
    {p : Matrix A A ℝ × (A → ℝ)} (hp : M.IsNPLCProgramFeasible p) :
    p.2 = nashSolution M.toNashGame ↔
      IsMaxOn M.cpNPLCObj {q | M.IsNPLCProgramFeasible q} p := by
  have hp_le : ∀ i, p.2 i ≤ M.agentUtility p.1 i := fun i ↦
    Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hp.2.2.1 i k
  have hp_str : p.2 ∈ M.toNashGame.strictlyIR :=
    NashBargainingGame.mem_strictlyIR.mpr
      ⟨mem_mkMatchingNashGame_feasible.mpr ⟨hp.2.1, p.1, hp.1, hp_le⟩,
        fun i ↦ by rw [toNashGame_disagreement]; exact hp.2.2.2 i⟩
  constructor
  · intro heq q hq
    have hq_le : ∀ i, q.2 i ≤ M.agentUtility q.1 i := fun i ↦
      Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hq.2.2.1 i k
    have hq_str : q.2 ∈ M.toNashGame.strictlyIR :=
      NashBargainingGame.mem_strictlyIR.mpr
        ⟨mem_mkMatchingNashGame_feasible.mpr ⟨hq.2.1, q.1, hq.1, hq_le⟩,
          fun i ↦ by rw [toNashGame_disagreement]; exact hq.2.2.2 i⟩
    change M.cpNPLCObj q ≤ M.cpNPLCObj p
    rw [cpNPLCObj_eq_logNashObj, cpNPLCObj_eq_logNashObj, heq]
    exact le_logNashObj_nashSolution M.toNashGame hq_str
  · intro hmax
    rcases M.exists_feasible_eq_nash with ⟨xstar, hqstar, hxstar_eq⟩
    have hge : M.toNashGame.logNashObj (nashSolution M.toNashGame) ≤
        M.toNashGame.logNashObj p.2 := by
      rw [← hxstar_eq, ← cpNPLCObj_eq_logNashObj (p := (xstar, M.agentUtility xstar)),
        ← cpNPLCObj_eq_logNashObj (p := p)]
      exact hmax hqstar
    exact eq_nashSolution_of_le_logNashObj M.toNashGame hp_str hge

/-- Existence of an optimal solution `(x*, v*)` to Program (`eq.CP-NPLC`) with `v* = u(x*)`. -/
theorem exists_optimal_cpNPLC (M : OneSidedNPLC A) :
    ∃ x : Matrix A A ℝ, M.IsNPLCProgramFeasible (x, M.agentUtility x) ∧
      IsMaxOn M.cpNPLCObj {q | M.IsNPLCProgramFeasible q} (x, M.agentUtility x) ∧
      M.agentUtility x = nashSolution M.toNashGame := by
  rcases M.exists_feasible_eq_nash with ⟨xstar, hfeas, hxstar_eq⟩
  exact ⟨xstar, hfeas, (M.eq_nashSolution_iff_isMaxOn_cpNPLC hfeas).mp hxstar_eq, hxstar_eq⟩

end OneSidedNPLC

/-! ### Reduction showing *1NAD* generalizes *1SAD* (`main.tex:611`) -/

/-- Product index type of segment choices across all goods for an SPLC family. -/
private abbrev SPLCChoice {A : Type*} (f : A → SPLCFunction) : Type _ :=
  ∀ j : A, Fin ((f j).numFiniteSegs + 1)

/-- Any separable SPLC utility `b ↦ ∑ j, (f j).eval (b j)` is an exact `NPLCUtility`
(taking the product family of supporting hyperplanes across all goods $j \in A$). -/
noncomputable def splcFamilyToNPLC {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → SPLCFunction) : NPLCUtility A :=
  let e : SPLCChoice f ≃ Fin (Fintype.card (SPLCChoice f)) := Fintype.equivFin (SPLCChoice f)
  have hpos : 0 < Fintype.card (SPLCChoice f) := Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  let N : ℕ := Fintype.card (SPLCChoice f) - 1
  have hN : N + 1 = Fintype.card (SPLCChoice f) := Nat.sub_add_cancel hpos
  let idx : Fin (N + 1) → SPLCChoice f := fun k ↦ e.symm (Fin.cast hN k)
  { numPlanes := N
    coeff := fun k j ↦ (f j).slope (idx k j)
    intercept := fun k ↦ ∑ j : A, (f j).segIntercept (idx k j)
    coeff_nonneg := fun k j ↦ (f j).slope_nonneg _
    intercept_nonneg := fun k ↦ Finset.sum_nonneg fun j _ ↦ (f j).segIntercept_nonneg _
    exists_zero_intercept := by
      let k₀ : Fin (N + 1) := Fin.cast hN.symm (e (fun _ ↦ 0))
      refine ⟨k₀, ?_⟩
      have hidx : idx k₀ = fun _ ↦ 0 := by simp [idx, k₀]
      rw [hidx]
      exact Finset.sum_eq_zero fun j _ ↦ (f j).segIntercept_zero }

/-- Exact evaluation equality: `(splcFamilyToNPLC f).eval b = ∑ j, (f j).eval (b j)` for all
nonnegative bundles `b`. -/
theorem splcFamilyToNPLC_eval {A : Type*} [Fintype A] [DecidableEq A] (f : A → SPLCFunction)
    {b : A → ℝ} (hb : ∀ j, 0 ≤ b j) :
    (splcFamilyToNPLC f).eval b = ∑ j : A, (f j).eval (b j) := by
  let e : SPLCChoice f ≃ Fin (Fintype.card (SPLCChoice f)) := Fintype.equivFin (SPLCChoice f)
  have hpos : 0 < Fintype.card (SPLCChoice f) := Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
  let N : ℕ := Fintype.card (SPLCChoice f) - 1
  have hN : N + 1 = Fintype.card (SPLCChoice f) := Nat.sub_add_cancel hpos
  let idx : Fin (N + 1) → SPLCChoice f := fun k ↦ e.symm (Fin.cast hN k)
  refine le_antisymm ?_ ?_
  · have hmin : ∀ j : A, ∃ κj : Fin ((f j).numFiniteSegs + 1),
        (f j).slope κj * b j + (f j).segIntercept κj = (f j).eval (b j) := by
      intro j
      rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun κj : Fin ((f j).numFiniteSegs + 1) ↦
          (f j).slope κj * b j + (f j).segIntercept κj) with ⟨κj, _, hκj⟩
      exact ⟨κj, hκj.symm.trans ((f j).eval_eq_inf_affine (hb j)).symm⟩
    choose κ hκ using hmin
    let k₀ : Fin (N + 1) := Fin.cast hN.symm (e κ)
    have hidx : idx k₀ = κ := by simp [idx, k₀]
    have hle : (splcFamilyToNPLC f).eval b ≤
        (∑ j : A, (f j).slope (idx k₀ j) * b j) +
          ∑ j : A, (f j).segIntercept (idx k₀ j) := by
      unfold NPLCUtility.eval splcFamilyToNPLC
      exact Finset.inf'_le
        (f := fun k : Fin (N + 1) ↦
          (∑ j : A, (f j).slope (idx k j) * b j) + ∑ j : A, (f j).segIntercept (idx k j))
        (Finset.mem_univ k₀)
    calc
      (splcFamilyToNPLC f).eval b ≤
          (∑ j : A, (f j).slope (idx k₀ j) * b j) +
            ∑ j : A, (f j).segIntercept (idx k₀ j) := hle
      _ = ∑ j : A, ((f j).slope (κ j) * b j + (f j).segIntercept (κ j)) := by
        rw [hidx, ← Finset.sum_add_distrib]
      _ = ∑ j : A, (f j).eval (b j) := Finset.sum_congr rfl fun j _ ↦ hκ j
  · unfold NPLCUtility.eval splcFamilyToNPLC
    refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_
    change ∑ j : A, (f j).eval (b j) ≤
      (∑ j : A, (f j).slope (idx k j) * b j) + ∑ j : A, (f j).segIntercept (idx k j)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [(f j).eval_eq_inf_affine (hb j)]
    exact Finset.inf'_le _ (Finset.mem_univ (idx k j))

/-- Every *1SAD* market embeds faithfully into *1NAD* with identical agent utilities
(`main.tex:611`). -/
noncomputable def OneSidedSPLC.toOneSidedNPLC {A : Type*} [Fintype A] [DecidableEq A]
    (M : OneSidedSPLC A) : OneSidedNPLC A where
  util := fun i ↦ splcFamilyToNPLC (M.f i)
  disagreement := M.disagreement
  disagreement_nonneg := M.disagreement_nonneg
  exists_strictlyFeasible := by
    rcases M.exists_strictlyFeasible with ⟨x, hx, hlt⟩
    refine ⟨x, hx, fun i ↦ ?_⟩
    rw [splcFamilyToNPLC_eval (M.f i) (fun j ↦ nonneg_of_mem_doublyStochastic hx)]
    exact hlt i

/-- Utility equality for the *1SAD* $\hookrightarrow$ *1NAD* embedding on fractional matchings. -/
theorem OneSidedSPLC.toOneSidedNPLC_agentUtility {A : Type*} [Fintype A] [DecidableEq A]
    (M : OneSidedSPLC A) {x : Matrix A A ℝ} (hx : IsFractionalPerfectMatching x) :
    M.toOneSidedNPLC.agentUtility x = M.agentUtility x := by
  ext i
  exact splcFamilyToNPLC_eval (M.f i) (fun j ↦ nonneg_of_mem_doublyStochastic hx)

/-! ### Non-degenerate joint witnesses for all 5 matching market models -/

/-- Non-degenerate 2-agent witness instantiating *1LAD* (and *1LF*), *1SAD*, *1NAD*, and *2LF*
simultaneously with strictly positive utilities and nonzero disagreement point. -/
theorem models_nondegenerate_witness :
    ∃ (M_lad : OneSidedLinearAD (Fin 2)) (M_sad : OneSidedSPLC (Fin 2))
      (M_nad : OneSidedNPLC (Fin 2)) (M_2lf : TwoSidedLinearFisher (Fin 2)),
      M_lad.disagreement 0 = 1 / 2 ∧
      (∃ x, M_lad.IsStrictlyFeasible x ∧
        M_lad.agentUtility x = nashSolution M_lad.toNashGame) ∧
      (∃ y, M_sad.IsSPLCProgramFeasible y ∧
        M_sad.segUtility y = nashSolution M_sad.toNashGame) ∧
      (∃ x, M_nad.IsNPLCProgramFeasible (x, M_nad.agentUtility x) ∧
        M_nad.agentUtility x = nashSolution M_nad.toNashGame) ∧
      (∃ x, M_2lf.IsStrictlyFeasible x ∧
        M_2lf.combinedUtility x = nashSolution M_2lf.toNashGame) := by
  let u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hu_nn : ∀ i j, 0 ≤ u i j := fun i j ↦ by
    dsimp [u]; split_ifs <;> norm_num
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      (doublyStochastic ℝ (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    OneMemClass.one_mem _
  have hu_one : ∀ i : Fin 2, ∑ j : Fin 2, u i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 2 := by
    intro i; fin_cases i <;> simp [u, Matrix.one_apply]
  have hw_one : ∀ j : Fin 2, ∑ i : Fin 2, u i j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 2 := by
    intro j; fin_cases j <;> simp [u, Matrix.one_apply]
  let M_lad : OneSidedLinearAD (Fin 2) :=
    { u := u
      u_nonneg := hu_nn
      disagreement := fun _ ↦ 1 / 2
      disagreement_nonneg := fun _ ↦ by norm_num
      exists_strictlyFeasible := ⟨1, h1_mem, fun i ↦ by rw [hu_one i]; norm_num⟩ }
  let M_sad : OneSidedSPLC (Fin 2) := OneSidedSPLC.ofOneSidedLinearAD M_lad
  let M_nad : OneSidedNPLC (Fin 2) := M_sad.toOneSidedNPLC
  let M_2lf : TwoSidedLinearFisher (Fin 2) :=
    { u := u
      w := u
      u_nonneg := hu_nn
      w_nonneg := hu_nn
      exists_strictlyFeasible := ⟨1, h1_mem,
        fun i ↦ by rw [hu_one i]; norm_num, fun j ↦ by rw [hw_one j]; norm_num⟩ }
  rcases M_lad.exists_optimal_allocation with ⟨x1, hx1, heq1⟩
  rcases M_sad.exists_optimal_cpSPLC with ⟨y2, hy2, _, heq2⟩
  rcases M_nad.exists_optimal_cpNPLC with ⟨x3, hx3, _, heq3⟩
  rcases M_2lf.exists_optimal_allocation with ⟨x4, hx4, heq4⟩
  exact ⟨M_lad, M_sad, M_nad, M_2lf, rfl, ⟨x1, hx1, heq1⟩, ⟨y2, hy2, heq2⟩,
    ⟨x3, hx3, heq3⟩, ⟨x4, hx4, heq4⟩⟩

end Papers.arxiv_2105_10704
