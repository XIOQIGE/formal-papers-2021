module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "Faster Stochastic Trace
   Estimation with a Chebyshev Product Identity", arXiv:2101.00325,
   https://arxiv.org/abs/2101.00325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2101_00325.StandardBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Papers.arxiv_2101_00325.QuadraticIdentities

/-!
# Two-Sided Quadratic-Form Evaluation in the Chebyshev Basis

Formalization of Sections 3 and 4 (Algorithm 2) of Eric
Hallman, *Faster Stochastic Trace Estimation with a Chebyshev Product Identity*
(`arXiv:2101.00325`):

1. **Chebyshev polynomial expansion and extrema nodes**: defines `chebyshevCombination`, proves
   `(chebyshevCombination n α).natDegree ≤ n` (`natDegree_chebyshevCombination_le`), and defines
   the Chebyshev extrema nodes $x_j = \cos(j \pi / n) \in [-1, 1]$ (`chebyshevExtremaNode`),
   proving endpoint values, $T_n(x_j) = (-1)^j$, and strict antitonicity on $\{0, \dots, n\}$.
2. **One-sided and two-sided Chebyshev state machines**: formalizes the iterative one-sided
   Chebyshev state machine (`OneSidedChebyshevState`, `runOneSidedChebyshev`,
   `oneSidedChebyshevAlgEval`, `oneSidedChebyshevAlgMatvecs`, using `n` matvecs) and the
   two-vector recurrence state machine (`TwoSidedChebyshevState`, `runTwoSidedChebyshevLoop`,
   `twoSidedChebyshevLoopFinalState`) for $n \ge 2$ together with the degree-complete evaluator
   `twoSidedChebyshevEval` handling $n = 0$ ($0$ matvecs) and $n = 1$ ($1$ matvec).
3. **Invariants, term-by-term correspondence, complexity, and boundary counterexamples**: proves
   term-by-term correspondence (`chebyshevEvenUpdate_eq_oneSidedTerm`,
   `chebyshevOddUpdate_eq_oneSidedTerm`), coefficient congruence (`twoSidedChebyshevEval_congr`),
   sharp $n \ge 2$ exactness and $\lceil n / 2 \rceil$ matvecs for
   `twoSidedChebyshevLoopFinalState`, and explicit $n \in \{0, 1\}$ counterexamples
   (`exists_counterexample_alg2_degree_zero`, `exists_counterexample_alg2_degree_one`).

## Main declarations

* `Papers.arxiv_2101_00325.chebyshevCombination` and `natDegree_chebyshevCombination_le`:
  Chebyshev expansion $\sum_{k=0}^n \alpha_k T_k(X)$ and its degree bound `≤ n`.
* `Papers.arxiv_2101_00325.chebyshevExtremaNode`: Chebyshev extrema nodes $x_j = \cos(j \pi / n)$.
* `Papers.arxiv_2101_00325.OneSidedChebyshevState`, `oneSidedChebyshevAlgEval`, and
  `oneSidedChebyshevAlgMatvecs`: iterative one-sided Chebyshev state machine (`n` matvecs).
* `Papers.arxiv_2101_00325.TwoSidedChebyshevState`, `twoSidedChebyshevLoopFinalState`,
  `twoSidedChebyshevEval`, and `twoSidedChebyshevMatvecs`: two-sided Chebyshev state machine and
  degree-complete evaluator (`ceilHalf n` matvecs).
* `Papers.arxiv_2101_00325.chebyshevEvenUpdate_eq_oneSidedTerm` and
  `chebyshevOddUpdate_eq_oneSidedTerm`: term-by-term Algorithm 2 correspondence.
* `Papers.arxiv_2101_00325.twoSidedChebyshevEval_eq_oneSided` and
  `twoSidedChebyshevEval_eq_dotProduct_aeval`: exact agreement with one-sided evaluation and
  $z_0^{\mathsf{T}} p_n(A) z_0$ for symmetric `A`.
* `Papers.arxiv_2101_00325.exists_counterexample_alg2_degree_zero` and
  `exists_counterexample_alg2_degree_one`: boundary counterexamples at $n = 0$ and $n = 1$.

## Source correspondence

* `ex_article.tex` (`arXiv:2101.00325`): Section 1 (line 69),
  Section 3 (Equations (3.1)–(3.3) and Algorithm 2, lines 100–148), and Section 4 (line 160).

## Formalization Notes

* In Algorithm 2 (line 142 of `ex_article.tex`), `z_j = 2(A z_{i-1}) - z_{j-2}`
  misprints loop variable `j` as `i`; it refers to `z_{j-1}`.
* In Algorithm 2 (lines 137–140), initialization unconditionally computes `z_1 = A z_0`
  and accesses `α_1, α_2`, requiring `n ≥ 2` (`twoSidedChebyshevLoopFinalState`, with boundary
  counterexamples at `n = 0, 1`), while `twoSidedChebyshevEval` handles `n = 0` (`0` matvecs)
  and `n = 1` (`1` matvec).
-/

public section

namespace Papers.arxiv_2101_00325

open Matrix Polynomial Polynomial.Chebyshev

/-! ### 1. Chebyshev polynomial expansion and extrema nodes -/

section ChebyshevExpansion

variable {R : Type*} [CommRing R]

/-- Chebyshev expansion $p_n(X) = \sum_{k=0}^n \alpha_k T_k(X)$ of degree bound `n`. -/
noncomputable def chebyshevCombination (n : ℕ) (α : ℕ → R) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (α k) * T R (k : ℤ)

/-- Definitional unfolding of `chebyshevCombination`. -/
lemma chebyshevCombination_def (n : ℕ) (α : ℕ → R) :
    chebyshevCombination n α = ∑ k ∈ Finset.range (n + 1), C (α k) * T R (k : ℤ) := by rfl

private lemma natDegree_chebyshevT_le (k : ℕ) : (T R (k : ℤ)).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [T_zero]
    · simp [T_one, Polynomial.natDegree_X_le]
    · have hrec : T R ((k + 2 : ℕ) : ℤ) =
          2 * X * T R ((k + 1 : ℕ) : ℤ) - T R (k : ℤ) := by
        simp [Nat.cast_add, T_add_two]
      rw [hrec]
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ ((ih k (by omega)).trans (by omega)))
      refine Polynomial.natDegree_mul_le.trans ?_
      have h2x : (2 * (X : R[X])).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])
      have hk1 := ih (k + 1) (by omega)
      omega

/-- The degree of `chebyshevCombination n α` is bounded above by `n`. -/
theorem natDegree_chebyshevCombination_le (n : ℕ) (α : ℕ → R) :
    (chebyshevCombination n α).natDegree ≤ n := by
  rw [chebyshevCombination_def]
  refine Finset.sum_induction _ (fun p : R[X] ↦ p.natDegree ≤ n)
    (fun p q hp hq ↦ (Polynomial.natDegree_add_le p q).trans (max_le hp hq))
    (by simp) fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  exact (Polynomial.natDegree_C_mul_le (α k) _).trans ((natDegree_chebyshevT_le k).trans hk)

end ChebyshevExpansion

section ChebyshevNodes

/-- Chebyshev extrema nodes $x_j = \cos(j \pi / n)$ for $0 \le j \le n$. -/
noncomputable def chebyshevExtremaNode (n j : ℕ) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / (n : ℝ))

/-- Definitional unfolding of `chebyshevExtremaNode`. -/
lemma chebyshevExtremaNode_def (n j : ℕ) :
    chebyshevExtremaNode n j = Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) := by rfl

/-- Every Chebyshev extrema node lies in `[-1, 1]`. -/
theorem chebyshevExtremaNode_mem_Icc (n j : ℕ) :
    chebyshevExtremaNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The `0`-th Chebyshev extrema node equals `1`. -/
theorem chebyshevExtremaNode_zero {n : ℕ} (hn : 1 ≤ n) :
    chebyshevExtremaNode n 0 = 1 := by
  have _ := hn
  rw [chebyshevExtremaNode_def, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]

/-- For `1 ≤ n`, the `n`-th Chebyshev extrema node equals `-1`. -/
theorem chebyshevExtremaNode_self {n : ℕ} (hn : 1 ≤ n) :
    chebyshevExtremaNode n n = -1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [chebyshevExtremaNode_def, mul_div_cancel_left₀ _ hn0, Real.cos_pi]

/-- Evaluation of $T_n$ at the $j$-th Chebyshev extrema node gives $(-1)^j$. -/
theorem chebyshevT_eval_chebyshevExtremaNode {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (T ℝ (n : ℤ)).eval (chebyshevExtremaNode n j) = (-1 : ℝ) ^ j := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [chebyshevExtremaNode_def, T_real_cos, Int.cast_natCast,
    mul_div_cancel₀ _ hn0, Real.cos_nat_mul_pi]

/-- For `1 ≤ n`, the Chebyshev extrema nodes $x_j = \cos(j \pi / n)$ are strictly decreasing on
`{0, ..., n}`. -/
theorem strictAntiOn_chebyshevExtremaNode {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (chebyshevExtremaNode n) (Set.Iic n) := by
  intro i hi j hj hij
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmem : ∀ m ∈ Set.Iic n, (m : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
    intro m hm
    refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
    have hm' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Set.mem_Iic.mp hm)
    nlinarith [Real.pi_pos]
  refine Real.strictAntiOn_cos (hmem i hi) (hmem j hj) ?_
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hn_pos

end ChebyshevNodes

/-! ### 2. One-sided and two-sided Chebyshev state machines -/

section ChebyshevStateMachine

variable {d R : Type*} [CommRing R]

/-- Iterative state `(zPrev, zCurr, polyVec, matvecs)` of the one-sided Chebyshev evaluation
algorithm (`ex_article.tex`, Sections 1 and 3), computing `z_1 = A z_0` and
`z_j = 2 (A z_{j-1}) - z_{j-2}` for `j = 2, ..., n` while accumulating
$\sum_{m=0}^j \alpha_m T_m(A) z_0$. -/
@[ext] structure OneSidedChebyshevState (d R : Type*) where
  /-- Previous Chebyshev vector `z_{j-1} = T_{j-1}(A) z_0`. -/
  zPrev : d → R
  /-- Current Chebyshev vector `z_j = T_j(A) z_0`. -/
  zCurr : d → R
  /-- Accumulated partial polynomial-vector product $\sum_{m=0}^j \alpha_m T_m(A) z_0$. -/
  polyVec : d → R
  /-- Total number of matrix-vector products performed so far. -/
  matvecs : ℕ

/-- Initial state (`j = 0`) of the one-sided Chebyshev evaluation algorithm: `z_0 = z₀`,
`polyVec = α_0 • z₀`, and `0` matrix-vector products. -/
def initOneSidedChebyshevState (z₀ : d → R) (α : ℕ → R) : OneSidedChebyshevState d R where
  zPrev := z₀; zCurr := z₀; polyVec := α 0 • z₀; matvecs := 0

/-- Definitional unfolding of `initOneSidedChebyshevState`. -/
lemma initOneSidedChebyshevState_def (z₀ : d → R) (α : ℕ → R) :
    initOneSidedChebyshevState z₀ α =
      { zPrev := z₀, zCurr := z₀, polyVec := α 0 • z₀, matvecs := 0 } := by rfl

variable [Fintype d]

/-- Single iteration `j` (`1 ≤ j ≤ n`) of the one-sided Chebyshev evaluation algorithm: computes
`z_1 = A z_0` when `j = 1` and `z_j = 2 (A z_{j-1}) - z_{j-2}` when `j ≥ 2` (`1` matvec), updates
`polyVec` to `polyVec + α_j • z_j`, and increments `matvecs`. -/
def oneSidedChebyshevStep (A : Matrix d d R) (α : ℕ → R)
    (st : OneSidedChebyshevState d R) (j : ℕ) : OneSidedChebyshevState d R :=
  let zNext := if j = 1 then A *ᵥ st.zCurr else 2 • (A *ᵥ st.zCurr) - st.zPrev
  { zPrev := st.zCurr, zCurr := zNext, polyVec := st.polyVec + α j • zNext,
    matvecs := st.matvecs + 1 }

/-- Definitional unfolding of `oneSidedChebyshevStep`. -/
lemma oneSidedChebyshevStep_def (A : Matrix d d R) (α : ℕ → R)
    (st : OneSidedChebyshevState d R) (j : ℕ) :
    oneSidedChebyshevStep A α st j =
      let zNext := if j = 1 then A *ᵥ st.zCurr else 2 • (A *ᵥ st.zCurr) - st.zPrev
      { zPrev := st.zCurr, zCurr := zNext, polyVec := st.polyVec + α j • zNext,
        matvecs := st.matvecs + 1 } := by rfl

/-- Execute `k` iterations `j = 1, 2, ..., k` of the one-sided Chebyshev evaluation algorithm. -/
def runOneSidedChebyshev (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) :
    ℕ → OneSidedChebyshevState d R
  | 0 => initOneSidedChebyshevState z₀ α
  | k + 1 => oneSidedChebyshevStep A α (runOneSidedChebyshev A z₀ α k) (k + 1)

/-- Output scalar $z_0 \cdot \left(\sum_{k=0}^n \alpha_k T_k(A) z_0\right)$ returned by the
iterative one-sided Chebyshev evaluation algorithm after `n` steps. -/
def oneSidedChebyshevAlgEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  z₀ ⬝ᵥ (runOneSidedChebyshev A z₀ α n).polyVec

/-- Definitional unfolding of `oneSidedChebyshevAlgEval`. -/
lemma oneSidedChebyshevAlgEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedChebyshevAlgEval A z₀ n α = z₀ ⬝ᵥ (runOneSidedChebyshev A z₀ α n).polyVec := by rfl

/-- Total matrix-vector product count performed by the iterative one-sided Chebyshev evaluation
algorithm. -/
def oneSidedChebyshevAlgMatvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : ℕ :=
  (runOneSidedChebyshev A z₀ α n).matvecs

/-- Definitional unfolding of `oneSidedChebyshevAlgMatvecs`. -/
lemma oneSidedChebyshevAlgMatvecs_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedChebyshevAlgMatvecs A z₀ n α = (runOneSidedChebyshev A z₀ α n).matvecs := by rfl

/-- Exact matvec count invariant maintained after `k` steps of `runOneSidedChebyshev`. -/
theorem runOneSidedChebyshev_matvecs (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) (k : ℕ) :
    (runOneSidedChebyshev A z₀ α k).matvecs = k := by
  induction k with
  | zero => simp [runOneSidedChebyshev, initOneSidedChebyshevState]
  | succ k ih => simp [runOneSidedChebyshev, oneSidedChebyshevStep_def, ih]

/-- Iterative one-sided Chebyshev evaluation performs exactly `n` matrix-vector products. -/
theorem oneSidedChebyshevAlgMatvecs_eq (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedChebyshevAlgMatvecs A z₀ n α = n :=
  runOneSidedChebyshev_matvecs A z₀ α n

/-- Two-vector Chebyshev recurrence state `(zPrev, zCurr, ζ₀, ζ₁, acc, matvecs)` storing only
`z_{j-1} = T_{j-1}(A) z_0` and `z_j = T_j(A) z_0`, together with the precomputed scalars
`ζ₀ = z_0 · z_0` and `ζ₁ = z_0 · z_1`. -/
@[ext] structure TwoSidedChebyshevState (d R : Type*) where
  /-- Previous Chebyshev vector `z_{j-1}` stored in memory. -/
  zPrev : d → R
  /-- Current Chebyshev vector `z_j` stored in memory. -/
  zCurr : d → R
  /-- Precomputed scalar `ζ₀ = z_0 · z_0`. -/
  ζ₀ : R
  /-- Precomputed scalar `ζ₁ = z_0 · z_1 = z_0 · (A z_0)`. -/
  ζ₁ : R
  /-- Accumulated quadratic-form sum `s`. -/
  acc : R
  /-- Total number of matrix-vector products performed so far. -/
  matvecs : ℕ

/-- Initialization of the two-sided Chebyshev loop (`j = 1`, for `n ≥ 2`): computes `z_1 = A z_0`
(`1` matvec), `ζ₀ = z_0 · z_0`, `ζ₁ = z_0 · z_1`, and
`s = α_0 ζ₀ + α_1 ζ₁ + α_2 (2 (z_1 · z_1) - ζ₀)`. -/
def initChebyshevLoopState (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) :
    TwoSidedChebyshevState d R :=
  let z₁ := A *ᵥ z₀; let ζ₀ := z₀ ⬝ᵥ z₀; let ζ₁ := z₀ ⬝ᵥ z₁
  { zPrev := z₀, zCurr := z₁, ζ₀ := ζ₀, ζ₁ := ζ₁,
    acc := α 0 * ζ₀ + α 1 * ζ₁ + α 2 * (2 * (z₁ ⬝ᵥ z₁) - ζ₀),
    matvecs := 1 }

/-- Definitional unfolding of `initChebyshevLoopState`. -/
lemma initChebyshevLoopState_def (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) :
    initChebyshevLoopState A z₀ α =
      let z₁ := A *ᵥ z₀; let ζ₀ := z₀ ⬝ᵥ z₀; let ζ₁ := z₀ ⬝ᵥ z₁
      { zPrev := z₀, zCurr := z₁, ζ₀ := ζ₀, ζ₁ := ζ₁,
        acc := α 0 * ζ₀ + α 1 * ζ₁ + α 2 * (2 * (z₁ ⬝ᵥ z₁) - ζ₀),
        matvecs := 1 } := by rfl

/-- Single iteration `j` (`2 ≤ j ≤ ceilHalf n`) of the two-sided Chebyshev loop:
computes `z_j = 2 (A z_{j-1}) - z_{j-2}` (`1` matvec), adds `α_{2j-1} (2 (z_{j-1} · z_j) - ζ₁)`
using cached `st.ζ₁`, and unless `n = 2j - 1` adds `α_{2j} (2 (z_j · z_j) - ζ₀)` using cached
`st.ζ₀`. -/
def twoSidedChebyshevStep (A : Matrix d d R) (n : ℕ) (α : ℕ → R)
    (st : TwoSidedChebyshevState d R) (j : ℕ) : TwoSidedChebyshevState d R :=
  let zNext := 2 • (A *ᵥ st.zCurr) - st.zPrev
  let sOdd := st.acc + α (2 * j - 1) * (2 * (st.zCurr ⬝ᵥ zNext) - st.ζ₁)
  let sFinal :=
    if n = 2 * j - 1 then sOdd else sOdd + α (2 * j) * (2 * (zNext ⬝ᵥ zNext) - st.ζ₀)
  { zPrev := st.zCurr, zCurr := zNext, ζ₀ := st.ζ₀, ζ₁ := st.ζ₁,
    acc := sFinal, matvecs := st.matvecs + 1 }

/-- Definitional unfolding of `twoSidedChebyshevStep`. -/
lemma twoSidedChebyshevStep_def (A : Matrix d d R) (n : ℕ) (α : ℕ → R)
    (st : TwoSidedChebyshevState d R) (j : ℕ) :
    twoSidedChebyshevStep A n α st j =
      let zNext := 2 • (A *ᵥ st.zCurr) - st.zPrev
      let sOdd := st.acc + α (2 * j - 1) * (2 * (st.zCurr ⬝ᵥ zNext) - st.ζ₁)
      let sFinal :=
        if n = 2 * j - 1 then sOdd else sOdd + α (2 * j) * (2 * (zNext ⬝ᵥ zNext) - st.ζ₀)
      { zPrev := st.zCurr, zCurr := zNext, ζ₀ := st.ζ₀, ζ₁ := st.ζ₁,
        acc := sFinal, matvecs := st.matvecs + 1 } := by rfl

/-- Execute `k` loop iterations `j = 2, 3, ..., k + 1` of the two-sided Chebyshev algorithm. -/
def runTwoSidedChebyshevLoop (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    ℕ → TwoSidedChebyshevState d R
  | 0 => initChebyshevLoopState A z₀ α
  | k + 1 => twoSidedChebyshevStep A n α (runTwoSidedChebyshevLoop A z₀ n α k) (k + 2)

/-- Final state of the two-sided Chebyshev loop after `j = 2, ..., ceilHalf n` (for `n ≥ 2`). -/
def twoSidedChebyshevLoopFinalState (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    TwoSidedChebyshevState d R :=
  runTwoSidedChebyshevLoop A z₀ n α (ceilHalf n - 1)

/-- Degree-complete two-sided Chebyshev quadratic-form evaluation handling `n = 0` (`0` matvecs),
`n = 1` (`1` matvec), and `n ≥ 2` (`twoSidedChebyshevLoopFinalState`, `ceilHalf n` matvecs). -/
def twoSidedChebyshevEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  if n = 0 then α 0 * (z₀ ⬝ᵥ z₀)
  else if n = 1 then α 0 * (z₀ ⬝ᵥ z₀) + α 1 * (z₀ ⬝ᵥ (A *ᵥ z₀))
  else (twoSidedChebyshevLoopFinalState A z₀ n α).acc

/-- Total matrix-vector product count performed by `twoSidedChebyshevEval`. -/
def twoSidedChebyshevMatvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else (twoSidedChebyshevLoopFinalState A z₀ n α).matvecs

/-- Definitional unfolding of `twoSidedChebyshevEval`. -/
lemma twoSidedChebyshevEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedChebyshevEval A z₀ n α =
      if n = 0 then α 0 * (z₀ ⬝ᵥ z₀)
      else if n = 1 then α 0 * (z₀ ⬝ᵥ z₀) + α 1 * (z₀ ⬝ᵥ (A *ᵥ z₀))
      else (twoSidedChebyshevLoopFinalState A z₀ n α).acc := by rfl

/-- Definitional unfolding of `twoSidedChebyshevMatvecs`. -/
lemma twoSidedChebyshevMatvecs_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedChebyshevMatvecs A z₀ n α =
      if n = 0 then 0 else if n = 1 then 1
      else (twoSidedChebyshevLoopFinalState A z₀ n α).matvecs := by rfl

/-- Exact matvec count invariant after `k` iterations of `runTwoSidedChebyshevLoop`. -/
theorem runTwoSidedChebyshevLoop_matvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R)
    (k : ℕ) :
    (runTwoSidedChebyshevLoop A z₀ n α k).matvecs = k + 1 := by
  induction k with
  | zero => simp [runTwoSidedChebyshevLoop, initChebyshevLoopState]
  | succ k ih => simp [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def, ih]

/-- Cached scalar invariants preserved after `k` loop iterations: `ζ₀ = z₀ · z₀` and
`ζ₁ = z₀ · (A z₀)`. -/
theorem runTwoSidedChebyshevLoop_scalars (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R)
    (k : ℕ) :
    (runTwoSidedChebyshevLoop A z₀ n α k).ζ₀ = z₀ ⬝ᵥ z₀ ∧
      (runTwoSidedChebyshevLoop A z₀ n α k).ζ₁ = z₀ ⬝ᵥ (A *ᵥ z₀) := by
  induction k with
  | zero => simp [runTwoSidedChebyshevLoop, initChebyshevLoopState]
  | succ k ih =>
    simpa [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def] using ih

/-- For `n = 0`, the unguarded Algorithm 2 loop `twoSidedChebyshevLoopFinalState` still performs
`1` matrix-vector product (`z_1 = A z_0`), exceeding `ceilHalf 0 = 0`. -/
theorem twoSidedChebyshevLoopFinalState_zero_matvecs (A : Matrix d d R) (z₀ : d → R)
    (α : ℕ → R) :
    (twoSidedChebyshevLoopFinalState A z₀ 0 α).matvecs = 1 := by
  simp [twoSidedChebyshevLoopFinalState, runTwoSidedChebyshevLoop, initChebyshevLoopState]

/-- Sharp matrix-vector product count for the unguarded Algorithm 2 loop
`twoSidedChebyshevLoopFinalState` whenever `2 ≤ n`. -/
theorem twoSidedChebyshevLoopFinalState_matvecs_eq_ceilHalf (A : Matrix d d R) (z₀ : d → R)
    {n : ℕ} (hn : 2 ≤ n) (α : ℕ → R) :
    (twoSidedChebyshevLoopFinalState A z₀ n α).matvecs = ceilHalf n := by
  rw [twoSidedChebyshevLoopFinalState, runTwoSidedChebyshevLoop_matvecs]
  have hceil_pos : 1 ≤ ceilHalf n := by rw [ceilHalf_def]; omega
  omega

/-- **Complexity theorem (Chebyshev basis)**: two-sided Chebyshev evaluation performs exactly
`ceilHalf n = (n + 1) / 2` matrix-vector products with `A`. -/
theorem twoSidedChebyshevMatvecs_eq_ceilHalf (A : Matrix d d R) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) :
    twoSidedChebyshevMatvecs A z₀ n α = ceilHalf n := by
  rw [twoSidedChebyshevMatvecs_def]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right hn0]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · rw [ite_eq_right hn1]
      exact twoSidedChebyshevLoopFinalState_matvecs_eq_ceilHalf A z₀ (by omega) α

/-- Two-sided Chebyshev evaluation requires strictly fewer matrix-vector products than one-sided
evaluation whenever `2 ≤ n`. -/
theorem twoSidedChebyshevMatvecs_lt_oneSidedMatvecs (A : Matrix d d R) (z₀ : d → R) {n : ℕ}
    (hn : 2 ≤ n) (α : ℕ → R) :
    twoSidedChebyshevMatvecs A z₀ n α < oneSidedMatvecs n := by
  rw [twoSidedChebyshevMatvecs_eq_ceilHalf, oneSidedMatvecs_def]
  exact ceilHalf_lt hn

/-- Two-sided Chebyshev evaluation performs strictly fewer matrix-vector products than the
iterative one-sided Chebyshev evaluation algorithm whenever `2 ≤ n`. -/
theorem twoSidedChebyshevMatvecs_lt_oneSidedAlgMatvecs (A : Matrix d d R) (z₀ : d → R) {n : ℕ}
    (hn : 2 ≤ n) (α : ℕ → R) :
    twoSidedChebyshevMatvecs A z₀ n α < oneSidedChebyshevAlgMatvecs A z₀ n α := by
  rw [twoSidedChebyshevMatvecs_eq_ceilHalf, oneSidedChebyshevAlgMatvecs_eq]
  exact ceilHalf_lt hn

/-- State congruence for `runTwoSidedChebyshevLoop`: for `2 ≤ n` and `k + 1 ≤ ceilHalf n`, the
state depends only on coefficients `α_0, ..., α_n`. -/
theorem runTwoSidedChebyshevLoop_congr (A : Matrix d d R) (z₀ : d → R) {n : ℕ} (hn : 2 ≤ n)
    {α β : ℕ → R} (hαβ : ∀ m ≤ n, α m = β m) {k : ℕ} (hk : k + 1 ≤ ceilHalf n) :
    runTwoSidedChebyshevLoop A z₀ n α k = runTwoSidedChebyshevLoop A z₀ n β k := by
  induction k with
  | zero =>
    simp [runTwoSidedChebyshevLoop, initChebyshevLoopState,
      hαβ 0 (by omega), hαβ 1 (by omega), hαβ 2 hn]
  | succ k ih =>
    have hk_le : k + 1 ≤ ceilHalf n := Nat.le_of_succ_le hk
    have hceil : 2 * ceilHalf n ≤ n + 1 := (two_mul_ceilHalf_bounds n).2
    have hodd_le : 2 * (k + 2) - 1 ≤ n := by omega
    simp only [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def, ih hk_le, hαβ _ hodd_le]
    by_cases hstop : n = 2 * (k + 2) - 1
    · simp [hstop]
    · have heven_le : 2 * (k + 2) ≤ n := by omega
      simp [hstop, hαβ _ heven_le]

/-- `twoSidedChebyshevEval` depends only on the coefficients `[α_0, ..., α_n]`. -/
theorem twoSidedChebyshevEval_congr (A : Matrix d d R) (z₀ : d → R) (n : ℕ) {α β : ℕ → R}
    (hαβ : ∀ k ≤ n, α k = β k) :
    twoSidedChebyshevEval A z₀ n α = twoSidedChebyshevEval A z₀ n β := by
  rw [twoSidedChebyshevEval_def, twoSidedChebyshevEval_def]
  by_cases hn0 : n = 0
  · subst hn0; simp [hαβ 0 le_rfl]
  · rw [ite_eq_right hn0, ite_eq_right hn0]
    by_cases hn1 : n = 1
    · subst hn1; simp [hαβ 0 (by omega), hαβ 1 le_rfl]
    · rw [ite_eq_right hn1, ite_eq_right hn1]
      have hn2 : 2 ≤ n := by omega
      have hceil_pos : 1 ≤ ceilHalf n := by rw [ceilHalf_def]; omega
      have hk : (ceilHalf n - 1) + 1 ≤ ceilHalf n := by omega
      rw [twoSidedChebyshevLoopFinalState, twoSidedChebyshevLoopFinalState,
        runTwoSidedChebyshevLoop_congr A z₀ hn2 hαβ hk]

end ChebyshevStateMachine

/-! ### 3. One-sided evaluation, recurrence invariants, and correctness -/

section ChebyshevCorrectness

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- Three-term matrix-vector recurrence for Chebyshev polynomials of the first kind:
$T_{m+2}(A) z = 2 (A (T_{m+1}(A) z)) - T_m(A) z$. -/
theorem chebyshevT_aeval_mulVec_add_two (A : Matrix d d R) (m : ℕ) (z : d → R) :
    (Polynomial.aeval A (T R ((m + 2 : ℕ) : ℤ))) *ᵥ z =
      2 • (A *ᵥ ((Polynomial.aeval A (T R ((m + 1 : ℕ) : ℤ))) *ᵥ z)) -
        (Polynomial.aeval A (T R (m : ℤ))) *ᵥ z := by
  have hrec : T R ((m + 2 : ℕ) : ℤ) =
      2 * X * T R ((m + 1 : ℕ) : ℤ) - T R (m : ℤ) := by
    simp [Nat.cast_add, T_add_two]
  rw [hrec, map_sub, map_mul, map_mul, map_ofNat, aeval_X, Matrix.sub_mulVec,
    two_mul, add_mul, Matrix.add_mulVec, two_smul, ← Matrix.mulVec_mulVec]

/-- One-sided Chebyshev evaluation $\sum_{k=0}^n \alpha_k z_0^{\mathsf{T}} T_k(A) z_0$. -/
noncomputable def oneSidedChebyshevEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), α k * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀))

/-- Definitional unfolding of `oneSidedChebyshevEval`. -/
lemma oneSidedChebyshevEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedChebyshevEval A z₀ n α =
      ∑ k ∈ Finset.range (n + 1),
        α k * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀)) := by rfl

/-- Exact Chebyshev vector and partial-sum invariants maintained after `k` steps of
`runOneSidedChebyshev`. -/
theorem runOneSidedChebyshev_vectors (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) (k : ℕ) :
    (runOneSidedChebyshev A z₀ α k).zCurr =
        (Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀ ∧
      (1 ≤ k → (runOneSidedChebyshev A z₀ α k).zPrev =
        (Polynomial.aeval A (T R ((k - 1 : ℕ) : ℤ))) *ᵥ z₀) ∧
      (runOneSidedChebyshev A z₀ α k).polyVec =
        ∑ m ∈ Finset.range (k + 1), α m • ((Polynomial.aeval A (T R (m : ℤ))) *ᵥ z₀) := by
  induction k with
  | zero => simp [runOneSidedChebyshev, initOneSidedChebyshevState, T_zero]
  | succ k ih =>
    rcases ih with ⟨hzCurr, hzPrev_imp, hpoly⟩
    rcases k with _ | k
    · simp [runOneSidedChebyshev, oneSidedChebyshevStep_def, initOneSidedChebyshevState,
        T_zero, T_one, Finset.sum_range_succ]
    · have hne1 : k + 1 + 1 ≠ 1 := by omega
      have hzPrev : (runOneSidedChebyshev A z₀ α (k + 1)).zPrev =
          (Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀ := by
        simpa using hzPrev_imp (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [runOneSidedChebyshev, oneSidedChebyshevStep_def, ite_eq_right hne1]; dsimp only
        rw [hzCurr, hzPrev, ← chebyshevT_aeval_mulVec_add_two A k z₀]
      · intro _
        rw [runOneSidedChebyshev, oneSidedChebyshevStep_def]; dsimp only
        rw [Nat.add_sub_cancel, hzCurr]
      · rw [runOneSidedChebyshev, oneSidedChebyshevStep_def, ite_eq_right hne1]; dsimp only
        rw [hzCurr, hzPrev, ← chebyshevT_aeval_mulVec_add_two A k z₀, hpoly,
          Finset.sum_range_succ _ (k + 2)]

/-- The iterative one-sided Chebyshev evaluation algorithm agrees identically with
`oneSidedChebyshevEval`. -/
theorem oneSidedChebyshevAlgEval_eq_oneSided (A : Matrix d d R) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) :
    oneSidedChebyshevAlgEval A z₀ n α = oneSidedChebyshevEval A z₀ n α := by
  rw [oneSidedChebyshevAlgEval_def, (runOneSidedChebyshev_vectors A z₀ α n).2.2,
    dotProduct_sum, oneSidedChebyshevEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- One-sided Chebyshev evaluation agrees with $z_0^{\mathsf{T}} (\mathrm{aeval}\; A\;
(\mathrm{chebyshevCombination}\; n\; \alpha)) z_0$. -/
theorem oneSidedChebyshevEval_eq_dotProduct_aeval (A : Matrix d d R) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) :
    oneSidedChebyshevEval A z₀ n α =
      z₀ ⬝ᵥ ((Polynomial.aeval A (chebyshevCombination n α)) *ᵥ z₀) := by
  rw [oneSidedChebyshevEval_def, chebyshevCombination_def, map_sum, Matrix.sum_mulVec,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Term-by-term correspondence for even-degree updates (Line 9 in Algorithm 2):
for symmetric `A`, $\alpha_{2j} (2 (z_j \cdot z_j) - \zeta_0)$ equals the one-sided term
$\alpha_{2j} (z_0 \cdot T_{2j}(A) z_0)$, where $z_j = T_j(A) z_0$ and $\zeta_0 = z_0 \cdot z_0$. -/
theorem chebyshevEvenUpdate_eq_oneSidedTerm {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R)
    (α : ℕ → R) (j : ℕ) :
    let zj := (Polynomial.aeval A (T R (j : ℤ))) *ᵥ z₀
    let ζ₀ := z₀ ⬝ᵥ z₀
    α (2 * j) * (2 * (zj ⬝ᵥ zj) - ζ₀) =
      α (2 * j) * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((2 * j : ℕ) : ℤ))) *ᵥ z₀)) := by
  dsimp only; rw [dotProduct_chebyshevT_two_mul_mulVec hA j z₀]

/-- Term-by-term correspondence for odd-degree updates (Line 7 in Algorithm 2):
for symmetric `A`, $\alpha_{2j+1} (2 (z_j \cdot z_{j+1}) - \zeta_1)$ equals the one-sided term
$\alpha_{2j+1} (z_0 \cdot T_{2j+1}(A) z_0)$, where $z_j = T_j(A) z_0$, $z_{j+1} = T_{j+1}(A) z_0$,
and $\zeta_1 = z_0 \cdot (A z_0)$. -/
theorem chebyshevOddUpdate_eq_oneSidedTerm {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R)
    (α : ℕ → R) (j : ℕ) :
    let zj := (Polynomial.aeval A (T R (j : ℤ))) *ᵥ z₀
    let zj1 := (Polynomial.aeval A (T R ((j + 1 : ℕ) : ℤ))) *ᵥ z₀
    let ζ₁ := z₀ ⬝ᵥ (A *ᵥ z₀)
    α (2 * j + 1) * (2 * (zj ⬝ᵥ zj1) - ζ₁) =
      α (2 * j + 1) * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((2 * j + 1 : ℕ) : ℤ))) *ᵥ z₀)) := by
  dsimp only; rw [dotProduct_chebyshevT_two_mul_add_one_mulVec hA j z₀]

/-- Exact Chebyshev vector recurrence invariants after `k` loop iterations
(`j = 2, ..., k + 1`): `zPrev = T_k(A) z₀` and `zCurr = T_{k+1}(A) z₀`. -/
theorem runTwoSidedChebyshevLoop_vectors (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R)
    (k : ℕ) :
    (runTwoSidedChebyshevLoop A z₀ n α k).zPrev =
        (Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀ ∧
      (runTwoSidedChebyshevLoop A z₀ n α k).zCurr =
        (Polynomial.aeval A (T R ((k + 1 : ℕ) : ℤ))) *ᵥ z₀ := by
  induction k with
  | zero => simp [runTwoSidedChebyshevLoop, initChebyshevLoopState, T_zero, T_one]
  | succ k ih =>
    rcases ih with ⟨hzPrev, hzCurr⟩
    refine ⟨?_, ?_⟩
    · simp only [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def, hzCurr]
    · simp only [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def, hzPrev, hzCurr]
      exact (chebyshevT_aeval_mulVec_add_two A k z₀).symm

/-- Exact partial-sum invariant maintained after `k` loop iterations (`k + 1 ≤ ceilHalf n`)
when `2 ≤ n` and `A` is symmetric. -/
theorem runTwoSidedChebyshevLoop_acc_eq {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R) {n : ℕ}
    (hn : 2 ≤ n) (α : ℕ → R) {k : ℕ} (hk : k + 1 ≤ ceilHalf n) :
    (runTwoSidedChebyshevLoop A z₀ n α k).acc =
      ∑ m ∈ Finset.range (min (n + 1) (2 * k + 3)),
        α m * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R (m : ℤ))) *ᵥ z₀)) := by
  induction k with
  | zero =>
    have hmin : min (n + 1) 3 = 3 := by omega
    have ht0 : α 0 * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((0 : ℕ) : ℤ))) *ᵥ z₀)) =
        α 0 * (z₀ ⬝ᵥ z₀) := by simp [T_zero]
    have ht1 : α 1 * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((1 : ℕ) : ℤ))) *ᵥ z₀)) =
        α 1 * (z₀ ⬝ᵥ (A *ᵥ z₀)) := by simp [T_one]
    have ht2 : α 2 * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((2 : ℕ) : ℤ))) *ᵥ z₀)) =
        α 2 * (2 * ((A *ᵥ z₀) ⬝ᵥ (A *ᵥ z₀)) - z₀ ⬝ᵥ z₀) := by
      have h2 := dotProduct_chebyshevT_two_mul_mulVec (R := R) hA 1 z₀
      simp only [Nat.mul_one, Nat.cast_one, T_one, aeval_X] at h2; rw [h2]
    rw [hmin, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one,
      ht0, ht1, ht2]; rfl
  | succ k ih =>
    have hk_le : k + 1 ≤ ceilHalf n := Nat.le_of_succ_le hk
    have hk_bound : 2 * k + 3 ≤ n := by have hceil := (two_mul_ceilHalf_bounds n).2; omega
    have hzPrev := (runTwoSidedChebyshevLoop_vectors A z₀ n α k).1
    have hzCurr := (runTwoSidedChebyshevLoop_vectors A z₀ n α k).2
    have hζ0 := (runTwoSidedChebyshevLoop_scalars A z₀ n α k).1
    have hζ1 := (runTwoSidedChebyshevLoop_scalars A z₀ n α k).2
    have hnext : 2 • (A *ᵥ ((Polynomial.aeval A (T R ((k + 1 : ℕ) : ℤ))) *ᵥ z₀)) -
          (Polynomial.aeval A (T R (k : ℤ))) *ᵥ z₀ =
        (Polynomial.aeval A (T R ((k + 2 : ℕ) : ℤ))) *ᵥ z₀ :=
      (chebyshevT_aeval_mulVec_add_two A k z₀).symm
    have hodd_term :
        α (2 * (k + 2) - 1) *
          (2 * (((Polynomial.aeval A (T R ((k + 1 : ℕ) : ℤ))) *ᵥ z₀) ⬝ᵥ
            ((Polynomial.aeval A (T R ((k + 2 : ℕ) : ℤ))) *ᵥ z₀)) - z₀ ⬝ᵥ (A *ᵥ z₀)) =
        α (2 * k + 3) * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((2 * k + 3 : ℕ) : ℤ))) *ᵥ z₀)) := by
      have hidx : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have hidx2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [hidx, ← hidx2]; exact chebyshevOddUpdate_eq_oneSidedTerm hA z₀ α (k + 1)
    simp only [runTwoSidedChebyshevLoop, twoSidedChebyshevStep_def, hzPrev, hzCurr, hζ0, hζ1,
      hnext, ih hk_le]
    by_cases hstop : n = 2 * (k + 2) - 1
    · have hmin1 : min (n + 1) (2 * k + 3) = 2 * k + 3 := by omega
      have hmin2 : min (n + 1) (2 * (k + 1) + 3) = (2 * k + 3) + 1 := by omega
      rw [ite_eq_left hstop, hmin1, hmin2, Finset.sum_range_succ _ (2 * k + 3), hodd_term]
    · have hmin1 : min (n + 1) (2 * k + 3) = 2 * k + 3 := by omega
      have hmin2 : min (n + 1) (2 * (k + 1) + 3) = ((2 * k + 3) + 1) + 1 := by omega
      have heven_term :
          α (2 * (k + 2)) *
            (2 * (((Polynomial.aeval A (T R ((k + 2 : ℕ) : ℤ))) *ᵥ z₀) ⬝ᵥ
              ((Polynomial.aeval A (T R ((k + 2 : ℕ) : ℤ))) *ᵥ z₀)) - z₀ ⬝ᵥ z₀) =
          α (2 * k + 4) * (z₀ ⬝ᵥ ((Polynomial.aeval A (T R ((2 * k + 4 : ℕ) : ℤ))) *ᵥ z₀)) := by
        have hidx : 2 * (k + 2) = 2 * k + 4 := by omega
        rw [← hidx]; exact chebyshevEvenUpdate_eq_oneSidedTerm hA z₀ α (k + 2)
      rw [ite_eq_right hstop, hmin1, hmin2,
        Finset.sum_range_succ _ ((2 * k + 3) + 1), Finset.sum_range_succ _ (2 * k + 3),
        hodd_term, heven_term]

/-- Sharp exactness theorem for the unguarded Algorithm 2 loop
`twoSidedChebyshevLoopFinalState` whenever `2 ≤ n` and `A` is symmetric. -/
theorem twoSidedChebyshevLoopFinalState_acc_eq_oneSided {A : Matrix d d R} (hA : A.IsSymm)
    (z₀ : d → R) {n : ℕ} (hn : 2 ≤ n) (α : ℕ → R) :
    (twoSidedChebyshevLoopFinalState A z₀ n α).acc = oneSidedChebyshevEval A z₀ n α := by
  have hceil_pos : 1 ≤ ceilHalf n := by rw [ceilHalf_def]; omega
  have hk : (ceilHalf n - 1) + 1 ≤ ceilHalf n := by omega
  rw [twoSidedChebyshevLoopFinalState, runTwoSidedChebyshevLoop_acc_eq hA z₀ hn α hk,
    oneSidedChebyshevEval_def]
  have hmin : min (n + 1) (2 * (ceilHalf n - 1) + 3) = n + 1 := by
    have hlow := (two_mul_ceilHalf_bounds n).1; omega
  rw [hmin]

/-- **Main correctness theorem (Chebyshev basis)**: for any symmetric matrix `A`, vector `z₀`,
degree bound `n`, and Chebyshev coefficient sequence `α`, two-sided Chebyshev evaluation equals
one-sided evaluation $\sum_{k=0}^n \alpha_k z_0^{\mathsf{T}} T_k(A) z_0$. -/
theorem twoSidedChebyshevEval_eq_oneSided {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R)
    (n : ℕ) (α : ℕ → R) :
    twoSidedChebyshevEval A z₀ n α = oneSidedChebyshevEval A z₀ n α := by
  by_cases hn0 : n = 0
  · subst hn0; rw [twoSidedChebyshevEval_def, oneSidedChebyshevEval_def]; simp [T_zero]
  · by_cases hn1 : n = 1
    · subst hn1; rw [twoSidedChebyshevEval_def, oneSidedChebyshevEval_def]
      simp [Finset.sum_range_succ, T_zero, T_one]
    · rw [twoSidedChebyshevEval_def, ite_eq_right hn0, ite_eq_right hn1]
      exact twoSidedChebyshevLoopFinalState_acc_eq_oneSided hA z₀ (by omega) α

/-- **Polynomial evaluation theorem (Chebyshev basis)**: for any symmetric matrix `A`, vector
`z₀`, degree bound `n`, and Chebyshev coefficients `α`, two-sided Chebyshev evaluation equals
$z_0^{\mathsf{T}} \left(\sum_{k=0}^n \alpha_k T_k(A)\right) z_0$. -/
theorem twoSidedChebyshevEval_eq_dotProduct_aeval {A : Matrix d d R} (hA : A.IsSymm)
    (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedChebyshevEval A z₀ n α =
      z₀ ⬝ᵥ ((Polynomial.aeval A (chebyshevCombination n α)) *ᵥ z₀) := by
  rw [twoSidedChebyshevEval_eq_oneSided hA, oneSidedChebyshevEval_eq_dotProduct_aeval]

end ChebyshevCorrectness

/-! ### 4. Boundary counterexamples at degrees $n = 0$ and $n = 1$ -/

section BoundaryCounterexamples

/-- Explicit boundary counterexample at degree `n = 0` (`ex_article.tex:129, 137-140`):
running the unguarded Algorithm 2 initialization (`twoSidedChebyshevLoopFinalState A z₀ 0 α`)
performs `1 ≠ 0 = ceilHalf 0` matrix-vector products and reads `α 2`, disagreeing with
`oneSidedChebyshevEval A z₀ 0 α`. -/
theorem exists_counterexample_alg2_degree_zero :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z₀ : Fin 2 → ℝ) (α : ℕ → ℝ),
      A.IsSymm ∧ A ≠ 0 ∧ z₀ ≠ 0 ∧
        (twoSidedChebyshevLoopFinalState A z₀ 0 α).matvecs ≠ ceilHalf 0 ∧
        (twoSidedChebyshevLoopFinalState A z₀ 0 α).acc ≠ oneSidedChebyshevEval A z₀ 0 α := by
  refine ⟨1, fun _ ↦ 1, fun k ↦ if k = 2 then 1 else 0, Matrix.isSymm_one, one_ne_zero,
    ?_, ?_, ?_⟩
  · intro hz; have h0 : (1 : ℝ) = 0 := congr_fun hz 0; norm_num at h0
  · simp [twoSidedChebyshevLoopFinalState_zero_matvecs]
  · simp [twoSidedChebyshevLoopFinalState, runTwoSidedChebyshevLoop, initChebyshevLoopState,
      oneSidedChebyshevEval_def, dotProduct, Fin.sum_univ_two]; norm_num

/-- Explicit boundary counterexample at degree `n = 1` (`ex_article.tex:137-140`):
running the unguarded Algorithm 2 initialization (`twoSidedChebyshevLoopFinalState A z₀ 1 α`)
reads `α 2`, disagreeing with `oneSidedChebyshevEval A z₀ 1 α`. -/
theorem exists_counterexample_alg2_degree_one :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z₀ : Fin 2 → ℝ) (α : ℕ → ℝ),
      A.IsSymm ∧ A ≠ 0 ∧ z₀ ≠ 0 ∧
        (twoSidedChebyshevLoopFinalState A z₀ 1 α).acc ≠ oneSidedChebyshevEval A z₀ 1 α := by
  refine ⟨1, fun _ ↦ 1, fun k ↦ if k = 2 then 1 else 0, Matrix.isSymm_one, one_ne_zero,
    ?_, ?_⟩
  · intro hz; have h0 : (1 : ℝ) = 0 := congr_fun hz 0; norm_num at h0
  · simp [twoSidedChebyshevLoopFinalState, runTwoSidedChebyshevLoop, initChebyshevLoopState,
      oneSidedChebyshevEval_def, dotProduct, Fin.sum_univ_two]; norm_num

end BoundaryCounterexamples

end Papers.arxiv_2101_00325
