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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Papers.arxiv_2101_00325.QuadraticIdentities

/-!
# Two-Sided Quadratic-Form Evaluation in the Standard Polynomial Basis

Formalization of Section 2 of Eric Hallman, *Faster Stochastic Trace
Estimation with a Chebyshev Product Identity* (`arXiv:2101.00325`):

1. **One-sided vs. two-sided evaluation**: defines the ceiling-half step count
   $\lceil n / 2 \rceil = (n + 1) / 2$ and proves `Nat.ceil ((n : ℝ) / 2) = ceilHalf n`, defines
   the standard-basis polynomial $p_n(X) = \sum_{k=0}^n \alpha_k X^k$ (`standardCombination`),
   the closed-form one-sided evaluation $\sum_{k=0}^n \alpha_k z_0 \cdot (A^k z_0)$, the explicit
   iterative one-sided evaluation state machine (`OneSidedStandardState`,
   `initOneSidedStandardState`, `oneSidedStandardStep`, `runOneSidedStandard`,
   `oneSidedStandardAlgEval`, `oneSidedStandardAlgMatvecs`) requiring $n$ matrix-vector products,
   and the two-vector state machine (`TwoSidedStandardState`, `twoSidedStandardStep`,
   `runTwoSidedStandard`, `twoSidedStandardEval`) storing only the two most recent Krylov vectors
   `z_{j-1}` and `z_j`.
2. **State invariants, exactness, and complexity**: proves that after `k ≤ ⌈n / 2⌉` iterations
   the two-sided state satisfies `zCurr = A^k z₀`, `zPrev = A^{k-1} z₀` (for `1 ≤ k`),
   `matvecs = k`, and `acc = ∑ m < min(n + 1, 2k + 1), α_m (z₀ · A^m z₀)`, and reads only
   $[\alpha_0, \dots, \alpha_n]$. Concludes that
   `twoSidedStandardEval A z₀ n α = oneSidedStandardAlgEval A z₀ n α = z₀ · (p_n(A) z₀)` using
   `⌈n / 2⌉ < n` (for `2 ≤ n`) matrix-vector products.

## Main declarations

* `Papers.arxiv_2101_00325.ceilHalf`: integer ceiling-half count `(n + 1) / 2` representing
  $\lceil n / 2 \rceil$.
* `Papers.arxiv_2101_00325.natCeil_half_eq_ceilHalf`: equivalence of `Nat.ceil ((n : ℝ) / 2)`
  with `ceilHalf n`.
* `Papers.arxiv_2101_00325.standardCombination`: standard-basis polynomial
  $\sum_{k=0}^n \alpha_k X^k$.
* `Papers.arxiv_2101_00325.oneSidedStandardEval`: closed-form one-sided evaluation of
  $z_0^{\mathsf{T}} p_n(A) z_0$ in the standard basis.
* `Papers.arxiv_2101_00325.OneSidedStandardState`: iterative state `(zCurr, polyVec, matvecs)`
  computing $z_j = A z_{j-1}$ and $p_n(A) z_0 = \sum_{j=0}^n \alpha_j z_j$.
* `Papers.arxiv_2101_00325.oneSidedStandardAlgEval`: scalar output $z_0 \cdot (p_n(A) z_0)$ of
  the iterative one-sided evaluation algorithm.
* `Papers.arxiv_2101_00325.oneSidedStandardAlgMatvecs`: total matrix-vector product count of
  the iterative one-sided evaluation algorithm (`= n`).
* `Papers.arxiv_2101_00325.TwoSidedStandardState`: two-vector memory state `(zPrev, zCurr, acc,
  matvecs)` for two-sided standard-basis evaluation.
* `Papers.arxiv_2101_00325.twoSidedStandardEval`: output of the two-sided standard-basis
  evaluation algorithm.
* `Papers.arxiv_2101_00325.twoSidedStandardMatvecs`: total matrix-vector product count of the
  two-sided standard-basis algorithm.
* `Papers.arxiv_2101_00325.twoSidedStandardEval_congr`: invariance of `twoSidedStandardEval`
  under changes to coefficients beyond index `n`.
* `Papers.arxiv_2101_00325.twoSidedStandardEval_eq_oneSided`: exact agreement of two-sided and
  one-sided standard-basis evaluation for symmetric matrices.
* `Papers.arxiv_2101_00325.twoSidedStandardEval_eq_dotProduct_aeval`: exact equality with
  `z₀ ⬝ᵥ ((Polynomial.aeval A p) *ᵥ z₀)` for any polynomial `p` of degree `≤ n`.
* `Papers.arxiv_2101_00325.twoSidedStandardMatvecs_eq_ceilHalf`: proof that the algorithm uses
  exactly `ceilHalf n` matrix-vector products.

## Source correspondence

* `ex_article.tex` (`arXiv:2101.00325`): Section 1 (one-sided
  evaluation, line 69) and Section 2 and Algorithm 1 (lines 80–97).

## Formalization Notes

* In Algorithm 1 (lines 91–92 of `ex_article.tex`), the loop body prints
  `z_j = A z_{i-1}` and `s = s + \alpha_{2j-1} z_{j-1}^T z_i` with loop index `j` misprinted as `i`;
  both refer to the loop variable `j` (`z_j = A z_{j-1}` and `z_{j-1}^T z_j`).
-/

public section

namespace Papers.arxiv_2101_00325

open Matrix Polynomial

/-! ### 1. Ceiling-half step count $\lceil n / 2 \rceil$ -/

/-- Integer ceiling-half function `(n + 1) / 2`, equal to $\lceil n / 2 \rceil$ for all
`n : ℕ`. -/
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional unfolding of `ceilHalf`. -/
lemma ceilHalf_def (n : ℕ) : ceilHalf n = (n + 1) / 2 := by rfl

/-- `ceilHalf 0 = 0`. -/
@[simp, grind =] lemma ceilHalf_zero : ceilHalf 0 = 0 := by decide

/-- `ceilHalf 1 = 1`. -/
@[simp, grind =] lemma ceilHalf_one : ceilHalf 1 = 1 := by decide

/-- `ceilHalf 2 = 1`. -/
@[simp, grind =] lemma ceilHalf_two : ceilHalf 2 = 1 := by decide

/-- For even degrees `2 * k`, `ceilHalf (2 * k) = k`. -/
@[simp, grind =] lemma ceilHalf_two_mul (k : ℕ) : ceilHalf (2 * k) = k := by
  rw [ceilHalf_def]; omega

/-- For odd degrees `2 * k + 1`, `ceilHalf (2 * k + 1) = k + 1`. -/
@[simp, grind =] lemma ceilHalf_two_mul_add_one (k : ℕ) : ceilHalf (2 * k + 1) = k + 1 := by
  rw [ceilHalf_def]; omega

/-- `ceilHalf n` is bounded above by `n`. -/
theorem ceilHalf_le (n : ℕ) : ceilHalf n ≤ n := by
  rw [ceilHalf_def]; omega

/-- For `2 ≤ n`, `ceilHalf n` is strictly less than `n`. -/
theorem ceilHalf_lt {n : ℕ} (hn : 2 ≤ n) : ceilHalf n < n := by
  rw [ceilHalf_def]; omega

/-- Characterization of `ceilHalf n` as the integer ceiling $\lceil (n : \mathbb{R}) / 2 \rceil$:
`n ≤ 2 * ceilHalf n` and `2 * ceilHalf n ≤ n + 1`. -/
theorem two_mul_ceilHalf_bounds (n : ℕ) : n ≤ 2 * ceilHalf n ∧ 2 * ceilHalf n ≤ n + 1 := by
  rw [ceilHalf_def]; omega

/-- Real ceiling equivalence `Nat.ceil ((n : ℝ) / 2) = ceilHalf n`. -/
theorem natCeil_half_eq_ceilHalf (n : ℕ) : Nat.ceil ((n : ℝ) / 2) = ceilHalf n := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hlow : (n : ℝ) ≤ 2 * (ceilHalf n : ℝ) := by
      exact_mod_cast (two_mul_ceilHalf_bounds n).1
    linarith
  · have hceil : (n : ℝ) / 2 ≤ (Nat.ceil ((n : ℝ) / 2) : ℝ) := Nat.le_ceil ((n : ℝ) / 2)
    have hhigh : n ≤ 2 * Nat.ceil ((n : ℝ) / 2) := by
      exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (Nat.ceil ((n : ℝ) / 2) : ℝ))
    rw [ceilHalf_def]
    omega

/-! ### 2. Standard-basis polynomial expansion -/

section StandardExpansion

variable {R : Type*} [CommRing R]

/-- Standard-basis polynomial $p_n(X) = \sum_{k=0}^n \alpha_k X^k$ of degree bound `n`. -/
noncomputable def standardCombination (n : ℕ) (α : ℕ → R) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (α k) * X ^ k

/-- Definitional unfolding of `standardCombination`. -/
lemma standardCombination_def (n : ℕ) (α : ℕ → R) :
    standardCombination n α = ∑ k ∈ Finset.range (n + 1), C (α k) * X ^ k := by rfl

/-- The degree of `standardCombination n α` is bounded above by `n`. -/
theorem natDegree_standardCombination_le (n : ℕ) (α : ℕ → R) :
    (standardCombination n α).natDegree ≤ n := by
  rw [standardCombination_def]
  refine Finset.sum_induction _ (fun p : R[X] ↦ p.natDegree ≤ n)
    (fun p q hp hq ↦ (Polynomial.natDegree_add_le p q).trans (max_le hp hq))
    (by simp) fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  exact (Polynomial.natDegree_C_mul_X_pow_le (α k) k).trans hk

end StandardExpansion

/-! ### 3. One-sided and two-sided standard-basis evaluation state machines -/

section StandardStateMachine

variable {d R : Type*} [CommRing R]

/-- Number of matrix-vector products required by one-sided evaluation of a degree-`n` matrix
polynomial. -/
def oneSidedMatvecs (n : ℕ) : ℕ := n

/-- Definitional unfolding of `oneSidedMatvecs`. -/
lemma oneSidedMatvecs_def (n : ℕ) : oneSidedMatvecs n = n := by rfl

/-- Iterative state `(zCurr, polyVec, matvecs)` of the one-sided standard-basis evaluation
algorithm (`ex_article.tex`, Section 1), computing $z_j = A z_{j-1}$ for $j = 1, \dots, n$
and accumulating $p_n(A) z_0 = \sum_{j=0}^n \alpha_j z_j$. -/
@[ext] structure OneSidedStandardState (d R : Type*) where
  /-- Current Krylov vector `z_j = A^j z_0`. -/
  zCurr : d → R
  /-- Accumulated partial polynomial-vector product $\sum_{m=0}^j \alpha_m z_m$. -/
  polyVec : d → R
  /-- Total number of matrix-vector products performed so far. -/
  matvecs : ℕ

/-- Initial state (`j = 0`) of the one-sided standard-basis evaluation algorithm: `z_0 = z₀`,
`polyVec = α_0 • z₀`, and `0` matrix-vector products. -/
def initOneSidedStandardState (z₀ : d → R) (α : ℕ → R) : OneSidedStandardState d R where
  zCurr := z₀
  polyVec := α 0 • z₀
  matvecs := 0

/-- Definitional unfolding of `initOneSidedStandardState`. -/
lemma initOneSidedStandardState_def (z₀ : d → R) (α : ℕ → R) :
    initOneSidedStandardState z₀ α =
      { zCurr := z₀, polyVec := α 0 • z₀, matvecs := 0 } := by rfl

variable [Fintype d]

/-- Single iteration `j` (`1 ≤ j ≤ n`) of the one-sided standard-basis evaluation algorithm:
computes `z_j = A z_{j-1}` (`1` matvec), updates `polyVec` to `polyVec + α_j • z_j`, and
increments `matvecs`. -/
def oneSidedStandardStep (A : Matrix d d R) (α : ℕ → R)
    (st : OneSidedStandardState d R) (j : ℕ) : OneSidedStandardState d R :=
  let zNext := A *ᵥ st.zCurr
  { zCurr := zNext, polyVec := st.polyVec + α j • zNext, matvecs := st.matvecs + 1 }

/-- Definitional unfolding of `oneSidedStandardStep`. -/
lemma oneSidedStandardStep_def (A : Matrix d d R) (α : ℕ → R)
    (st : OneSidedStandardState d R) (j : ℕ) :
    oneSidedStandardStep A α st j =
      let zNext := A *ᵥ st.zCurr
      { zCurr := zNext, polyVec := st.polyVec + α j • zNext, matvecs := st.matvecs + 1 } := by rfl

/-- Execute `k` iterations `j = 1, 2, ..., k` of the one-sided standard-basis evaluation
algorithm. -/
def runOneSidedStandard (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) :
    ℕ → OneSidedStandardState d R
  | 0 => initOneSidedStandardState z₀ α
  | k + 1 => oneSidedStandardStep A α (runOneSidedStandard A z₀ α k) (k + 1)

/-- Output scalar $z_0 \cdot (p_n(A) z_0)$ returned by the iterative one-sided standard-basis
evaluation algorithm after `n` steps. -/
def oneSidedStandardAlgEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  z₀ ⬝ᵥ (runOneSidedStandard A z₀ α n).polyVec

/-- Definitional unfolding of `oneSidedStandardAlgEval`. -/
lemma oneSidedStandardAlgEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedStandardAlgEval A z₀ n α = z₀ ⬝ᵥ (runOneSidedStandard A z₀ α n).polyVec := by rfl

/-- Total matrix-vector product count performed by the iterative one-sided standard-basis
evaluation algorithm. -/
def oneSidedStandardAlgMatvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : ℕ :=
  (runOneSidedStandard A z₀ α n).matvecs

/-- Definitional unfolding of `oneSidedStandardAlgMatvecs`. -/
lemma oneSidedStandardAlgMatvecs_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedStandardAlgMatvecs A z₀ n α = (runOneSidedStandard A z₀ α n).matvecs := by rfl

/-- Exact matvec count invariant maintained after `k` steps of `runOneSidedStandard`. -/
theorem runOneSidedStandard_matvecs (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) (k : ℕ) :
    (runOneSidedStandard A z₀ α k).matvecs = k := by
  induction k with
  | zero => simp [runOneSidedStandard, initOneSidedStandardState]
  | succ k ih => simp [runOneSidedStandard, oneSidedStandardStep_def, ih]

/-- Iterative one-sided standard-basis evaluation performs exactly `n` matrix-vector products. -/
theorem oneSidedStandardAlgMatvecs_eq (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedStandardAlgMatvecs A z₀ n α = n :=
  runOneSidedStandard_matvecs A z₀ α n

/-- Two-vector memory state `(zPrev, zCurr, acc, matvecs)` of the two-sided standard-basis
evaluation algorithm. -/
@[ext] structure TwoSidedStandardState (d R : Type*) where
  /-- Previous Krylov vector `z_{j-1}` stored in memory. -/
  zPrev : d → R
  /-- Most recent Krylov vector `z_j` stored in memory. -/
  zCurr : d → R
  /-- Accumulated quadratic-form sum `s`. -/
  acc : R
  /-- Total number of matrix-vector products performed so far. -/
  matvecs : ℕ

/-- Initial state before the loop of the two-sided standard-basis algorithm: `s = α_0 (z_0 · z_0)`
with `0` matrix-vector products. -/
def initStandardState (z₀ : d → R) (α : ℕ → R) : TwoSidedStandardState d R where
  zPrev := z₀
  zCurr := z₀
  acc := α 0 * (z₀ ⬝ᵥ z₀)
  matvecs := 0

/-- Definitional unfolding of `initStandardState`. -/
lemma initStandardState_def (z₀ : d → R) (α : ℕ → R) :
    initStandardState z₀ α =
      { zPrev := z₀, zCurr := z₀, acc := α 0 * (z₀ ⬝ᵥ z₀), matvecs := 0 } := by rfl

/-- Single iteration `j` (`1 ≤ j ≤ ceilHalf n`) of the two-sided standard-basis algorithm:
computes `z_j = A z_{j-1}` (1 matvec), adds `α_{2j-1} (z_{j-1} · z_j)`, and unless `n = 2j - 1`
adds `α_{2j} (z_j · z_j)`. -/
def twoSidedStandardStep (A : Matrix d d R) (n : ℕ) (α : ℕ → R)
    (st : TwoSidedStandardState d R) (j : ℕ) : TwoSidedStandardState d R :=
  let zNext := A *ᵥ st.zCurr
  let sOdd := st.acc + α (2 * j - 1) * (st.zCurr ⬝ᵥ zNext)
  let sFinal := if n = 2 * j - 1 then sOdd else sOdd + α (2 * j) * (zNext ⬝ᵥ zNext)
  { zPrev := st.zCurr, zCurr := zNext, acc := sFinal, matvecs := st.matvecs + 1 }

/-- Definitional unfolding of `twoSidedStandardStep`. -/
lemma twoSidedStandardStep_def (A : Matrix d d R) (n : ℕ) (α : ℕ → R)
    (st : TwoSidedStandardState d R) (j : ℕ) :
    twoSidedStandardStep A n α st j =
      let zNext := A *ᵥ st.zCurr
      let sOdd := st.acc + α (2 * j - 1) * (st.zCurr ⬝ᵥ zNext)
      let sFinal := if n = 2 * j - 1 then sOdd else sOdd + α (2 * j) * (zNext ⬝ᵥ zNext)
      { zPrev := st.zCurr, zCurr := zNext, acc := sFinal, matvecs := st.matvecs + 1 } := by rfl

/-- Execute the first `k` iterations `j = 1, 2, ..., k` of the two-sided standard-basis
algorithm. -/
def runTwoSidedStandard (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    ℕ → TwoSidedStandardState d R
  | 0 => initStandardState z₀ α
  | k + 1 => twoSidedStandardStep A n α (runTwoSidedStandard A z₀ n α k) (k + 1)

/-- Final state of the two-sided standard-basis evaluation algorithm after `ceilHalf n`
iterations. -/
def twoSidedStandardFinalState (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    TwoSidedStandardState d R :=
  runTwoSidedStandard A z₀ n α (ceilHalf n)

/-- Output scalar `s` returned by the two-sided standard-basis evaluation algorithm. -/
def twoSidedStandardEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  (twoSidedStandardFinalState A z₀ n α).acc

/-- Total matrix-vector product count performed by the two-sided standard-basis evaluation
algorithm. -/
def twoSidedStandardMatvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : ℕ :=
  (twoSidedStandardFinalState A z₀ n α).matvecs

/-- Definitional unfolding of `twoSidedStandardEval`. -/
lemma twoSidedStandardEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedStandardEval A z₀ n α = (twoSidedStandardFinalState A z₀ n α).acc := by rfl

/-- Definitional unfolding of `twoSidedStandardMatvecs`. -/
lemma twoSidedStandardMatvecs_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedStandardMatvecs A z₀ n α = (twoSidedStandardFinalState A z₀ n α).matvecs := by rfl

/-- Exact matvec count invariant maintained after `k` steps of `runTwoSidedStandard`. -/
theorem runTwoSidedStandard_matvecs (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R)
    (k : ℕ) :
    (runTwoSidedStandard A z₀ n α k).matvecs = k := by
  induction k with
  | zero => simp [runTwoSidedStandard, initStandardState]
  | succ k ih => simp [runTwoSidedStandard, twoSidedStandardStep_def, ih]

/-- **Complexity theorem (standard basis)**: two-sided standard-basis evaluation performs
exactly `ceilHalf n = (n + 1) / 2` matrix-vector products with `A`. -/
theorem twoSidedStandardMatvecs_eq_ceilHalf (A : Matrix d d R) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) :
    twoSidedStandardMatvecs A z₀ n α = ceilHalf n :=
  runTwoSidedStandard_matvecs A z₀ n α (ceilHalf n)

/-- Two-sided standard-basis evaluation requires strictly fewer matrix-vector products than
one-sided evaluation whenever `2 ≤ n`. -/
theorem twoSidedStandardMatvecs_lt_oneSidedMatvecs (A : Matrix d d R) (z₀ : d → R) {n : ℕ}
    (hn : 2 ≤ n) (α : ℕ → R) :
    twoSidedStandardMatvecs A z₀ n α < oneSidedMatvecs n := by
  rw [twoSidedStandardMatvecs_eq_ceilHalf, oneSidedMatvecs_def]
  exact ceilHalf_lt hn

/-- Two-sided standard-basis evaluation performs strictly fewer matrix-vector products than the
iterative one-sided evaluation algorithm whenever `2 ≤ n`. -/
theorem twoSidedStandardMatvecs_lt_oneSidedAlgMatvecs (A : Matrix d d R) (z₀ : d → R) {n : ℕ}
    (hn : 2 ≤ n) (α : ℕ → R) :
    twoSidedStandardMatvecs A z₀ n α < oneSidedStandardAlgMatvecs A z₀ n α := by
  rw [twoSidedStandardMatvecs_eq_ceilHalf, oneSidedStandardAlgMatvecs_eq]
  exact ceilHalf_lt hn

/-- State congruence for `runTwoSidedStandard`: through iteration `k ≤ ceilHalf n`, the state
depends only on coefficients `α_0, ..., α_n`. -/
theorem runTwoSidedStandard_congr (A : Matrix d d R) (z₀ : d → R) (n : ℕ) {α β : ℕ → R}
    (hαβ : ∀ m ≤ n, α m = β m) {k : ℕ} (hk : k ≤ ceilHalf n) :
    runTwoSidedStandard A z₀ n α k = runTwoSidedStandard A z₀ n β k := by
  induction k with
  | zero =>
    simp [runTwoSidedStandard, initStandardState, hαβ 0 (Nat.zero_le n)]
  | succ k ih =>
    have hk_le : k ≤ ceilHalf n := Nat.le_of_succ_le hk
    have hceil : 2 * ceilHalf n ≤ n + 1 := (two_mul_ceilHalf_bounds n).2
    have hodd_le : 2 * (k + 1) - 1 ≤ n := by omega
    simp only [runTwoSidedStandard, twoSidedStandardStep_def, ih hk_le, hαβ _ hodd_le]
    by_cases hstop : n = 2 * (k + 1) - 1
    · simp [hstop]
    · have heven_le : 2 * (k + 1) ≤ n := by omega
      simp [hstop, hαβ _ heven_le]

/-- `twoSidedStandardEval` depends only on the coefficients `[α_0, ..., α_n]`. -/
theorem twoSidedStandardEval_congr (A : Matrix d d R) (z₀ : d → R) (n : ℕ) {α β : ℕ → R}
    (hαβ : ∀ k ≤ n, α k = β k) :
    twoSidedStandardEval A z₀ n α = twoSidedStandardEval A z₀ n β := by
  simp only [twoSidedStandardEval_def, twoSidedStandardFinalState,
    runTwoSidedStandard_congr A z₀ n hαβ le_rfl]

end StandardStateMachine

/-! ### 4. One-sided evaluation, Krylov invariants, and correctness -/

section StandardCorrectness

variable {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]

/-- One-sided standard-basis evaluation of $z_0^{\mathsf{T}} \left(\sum_{k=0}^n \alpha_k A^k\right)
z_0$ using `n` matrix-vector products. -/
def oneSidedStandardEval (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) : R :=
  ∑ k ∈ Finset.range (n + 1), α k * (z₀ ⬝ᵥ ((A ^ k) *ᵥ z₀))

/-- Definitional unfolding of `oneSidedStandardEval`. -/
lemma oneSidedStandardEval_def (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    oneSidedStandardEval A z₀ n α =
      ∑ k ∈ Finset.range (n + 1), α k * (z₀ ⬝ᵥ ((A ^ k) *ᵥ z₀)) := by rfl

/-- Exact Krylov vector and polynomial-vector invariants maintained after `k` steps of
`runOneSidedStandard`. -/
theorem runOneSidedStandard_vectors (A : Matrix d d R) (z₀ : d → R) (α : ℕ → R) (k : ℕ) :
    (runOneSidedStandard A z₀ α k).zCurr = (A ^ k) *ᵥ z₀ ∧
      (runOneSidedStandard A z₀ α k).polyVec =
        ∑ m ∈ Finset.range (k + 1), α m • ((A ^ m) *ᵥ z₀) := by
  induction k with
  | zero =>
    simp [runOneSidedStandard, initOneSidedStandardState]
  | succ k ih =>
    rcases ih with ⟨hzCurr, hpoly⟩
    refine ⟨?_, ?_⟩
    · simp only [runOneSidedStandard, oneSidedStandardStep_def, hzCurr, pow_succ',
        Matrix.mulVec_mulVec]
    · simp only [runOneSidedStandard, oneSidedStandardStep_def, hzCurr, hpoly, pow_succ',
        Matrix.mulVec_mulVec, Finset.sum_range_succ]

/-- The iterative one-sided standard-basis evaluation algorithm agrees identically with
`oneSidedStandardEval`. -/
theorem oneSidedStandardAlgEval_eq_oneSided (A : Matrix d d R) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) :
    oneSidedStandardAlgEval A z₀ n α = oneSidedStandardEval A z₀ n α := by
  rw [oneSidedStandardAlgEval_def, (runOneSidedStandard_vectors A z₀ α n).2,
    dotProduct_sum, oneSidedStandardEval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]

/-- One-sided standard-basis evaluation agrees with
$z_0^{\mathsf{T}} (\mathrm{aeval}\; A\; (\mathrm{standardCombination}\; n\; \alpha)) z_0$. -/
theorem oneSidedStandardEval_eq_dotProduct_aeval_combination (A : Matrix d d R) (z₀ : d → R)
    (n : ℕ) (α : ℕ → R) :
    oneSidedStandardEval A z₀ n α =
      z₀ ⬝ᵥ ((Polynomial.aeval A (standardCombination n α)) *ᵥ z₀) := by
  rw [oneSidedStandardEval_def, standardCombination_def, map_sum, Matrix.sum_mulVec,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- For any polynomial `p` of degree at most `n`, one-sided standard-basis evaluation with
coefficients `p.coeff` equals `z₀ ⬝ᵥ ((Polynomial.aeval A p) *ᵥ z₀)`. -/
theorem oneSidedStandardEval_eq_dotProduct_aeval (A : Matrix d d R) (z₀ : d → R) {n : ℕ}
    {p : R[X]} (hp : p.natDegree ≤ n) :
    oneSidedStandardEval A z₀ n p.coeff = z₀ ⬝ᵥ ((Polynomial.aeval A p) *ᵥ z₀) := by
  rw [oneSidedStandardEval_def,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact Krylov vector invariants maintained after `k` steps of `runTwoSidedStandard`. -/
theorem runTwoSidedStandard_vectors (A : Matrix d d R) (z₀ : d → R) (n : ℕ) (α : ℕ → R)
    (k : ℕ) :
    (runTwoSidedStandard A z₀ n α k).zCurr = (A ^ k) *ᵥ z₀ ∧
      (1 ≤ k → (runTwoSidedStandard A z₀ n α k).zPrev = (A ^ (k - 1)) *ᵥ z₀) := by
  induction k with
  | zero =>
    simp [runTwoSidedStandard, initStandardState]
  | succ k ih =>
    rcases ih with ⟨hzCurr, _⟩
    refine ⟨?_, ?_⟩
    · simp only [runTwoSidedStandard, twoSidedStandardStep_def, hzCurr, pow_succ',
        Matrix.mulVec_mulVec]
    · intro _
      simp only [runTwoSidedStandard, twoSidedStandardStep_def, Nat.add_sub_cancel, hzCurr]

/-- Exact partial-sum invariant maintained after `k ≤ ceilHalf n` steps of `runTwoSidedStandard`
when `A` is symmetric. -/
theorem runTwoSidedStandard_acc_eq {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R) (n : ℕ)
    (α : ℕ → R) {k : ℕ} (hk : k ≤ ceilHalf n) :
    (runTwoSidedStandard A z₀ n α k).acc =
      ∑ m ∈ Finset.range (min (n + 1) (2 * k + 1)), α m * (z₀ ⬝ᵥ ((A ^ m) *ᵥ z₀)) := by
  induction k with
  | zero =>
    simp [runTwoSidedStandard, initStandardState]
  | succ k ih =>
    have hk_le : k ≤ ceilHalf n := Nat.le_of_succ_le hk
    have hk_bound : 2 * k + 1 ≤ n := by
      have hceil := (two_mul_ceilHalf_bounds n).2
      omega
    have hzCurr : (runTwoSidedStandard A z₀ n α k).zCurr = (A ^ k) *ᵥ z₀ :=
      (runTwoSidedStandard_vectors A z₀ n α k).1
    have hstep_vec : A *ᵥ ((A ^ k) *ᵥ z₀) = (A ^ (k + 1)) *ᵥ z₀ := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    have hodd_term :
        α (2 * (k + 1) - 1) * (((A ^ k) *ᵥ z₀) ⬝ᵥ ((A ^ (k + 1)) *ᵥ z₀)) =
          α (2 * k + 1) * (z₀ ⬝ᵥ ((A ^ (2 * k + 1)) *ᵥ z₀)) := by
      have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hidx, dotProduct_pow_two_mul_add_one_mulVec hA k z₀]
    simp only [runTwoSidedStandard, twoSidedStandardStep_def, hzCurr, hstep_vec, ih hk_le]
    by_cases hstop : n = 2 * (k + 1) - 1
    · have hmin1 : min (n + 1) (2 * k + 1) = 2 * k + 1 := by omega
      have hmin2 : min (n + 1) (2 * (k + 1) + 1) = (2 * k + 1) + 1 := by omega
      rw [ite_eq_left hstop, hmin1, hmin2, Finset.sum_range_succ _ (2 * k + 1), hodd_term]
    · have hmin1 : min (n + 1) (2 * k + 1) = 2 * k + 1 := by omega
      have hmin2 : min (n + 1) (2 * (k + 1) + 1) = ((2 * k + 1) + 1) + 1 := by omega
      have heven_term :
          α (2 * (k + 1)) * (((A ^ (k + 1)) *ᵥ z₀) ⬝ᵥ ((A ^ (k + 1)) *ᵥ z₀)) =
            α (2 * k + 2) * (z₀ ⬝ᵥ ((A ^ (2 * k + 2)) *ᵥ z₀)) := by
        have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [← hidx, dotProduct_pow_two_mul_mulVec hA (k + 1) z₀]
      rw [ite_eq_right hstop, hmin1, hmin2,
        Finset.sum_range_succ _ ((2 * k + 1) + 1), Finset.sum_range_succ _ (2 * k + 1),
        hodd_term, heven_term]

/-- **Main correctness theorem (standard basis)**: for any symmetric matrix `A`, vector `z₀`,
degree bound `n`, and coefficient sequence `α`, two-sided standard-basis evaluation equals
one-sided evaluation $\sum_{k=0}^n \alpha_k z_0^{\mathsf{T}} A^k z_0$. -/
theorem twoSidedStandardEval_eq_oneSided {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R)
    (n : ℕ) (α : ℕ → R) :
    twoSidedStandardEval A z₀ n α = oneSidedStandardEval A z₀ n α := by
  rw [twoSidedStandardEval_def, twoSidedStandardFinalState,
    runTwoSidedStandard_acc_eq hA z₀ n α le_rfl]
  have hmin : min (n + 1) (2 * ceilHalf n + 1) = n + 1 := by
    have hlow := (two_mul_ceilHalf_bounds n).1
    omega
  rw [hmin, oneSidedStandardEval_def]

/-- **Polynomial evaluation theorem (standard basis)**: for any symmetric matrix `A`, vector
`z₀`, degree bound `n`, and coefficients `α`, two-sided standard-basis evaluation equals
$z_0^{\mathsf{T}} \left(\sum_{k=0}^n \alpha_k A^k\right) z_0$. -/
theorem twoSidedStandardEval_eq_dotProduct_aeval_combination {A : Matrix d d R} (hA : A.IsSymm)
    (z₀ : d → R) (n : ℕ) (α : ℕ → R) :
    twoSidedStandardEval A z₀ n α =
      z₀ ⬝ᵥ ((Polynomial.aeval A (standardCombination n α)) *ᵥ z₀) := by
  rw [twoSidedStandardEval_eq_oneSided hA, oneSidedStandardEval_eq_dotProduct_aeval_combination]

/-- **Polynomial evaluation theorem (standard basis)**: for any symmetric matrix `A` and
polynomial `p` of degree at most `n`, two-sided standard-basis evaluation with `p.coeff`
equals $z_0^{\mathsf{T}} p(A) z_0$. -/
theorem twoSidedStandardEval_eq_dotProduct_aeval {A : Matrix d d R} (hA : A.IsSymm) (z₀ : d → R)
    {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    twoSidedStandardEval A z₀ n p.coeff = z₀ ⬝ᵥ ((Polynomial.aeval A p) *ᵥ z₀) := by
  rw [twoSidedStandardEval_eq_oneSided hA, oneSidedStandardEval_eq_dotProduct_aeval A z₀ hp]

end StandardCorrectness

end Papers.arxiv_2101_00325
