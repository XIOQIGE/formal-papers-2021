module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Papers.arxiv_2101_05513.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Threshold Algorithm Definitions, Appendix D Formulas, and Table I Evaluations (`arXiv:2101.05513`)

This module defines the $m$-step local threshold MAX-CUT algorithm of Section 3
(`main.tex:96-106`), the exact closed-form $1$-step and $2$-step Appendix D formulas
(`\label{sec:threshold2_analysis}`, `main.tex:640-721`), and exact rational evaluations matching
Table I (`main.tex:166-168`) for $D \in \{2, 3\}$ together with the exhaustive $D = 4$ upper bound.
The graph-level proofs connecting the algorithm to these closed-form formulas on high-girth regular
graphs are proved in `Papers.«arxiv-2101.05513».ThresholdAnalysis`.

## Main definitions

* `Papers.«arxiv-2101.05513».thresholdStep`, `thresholdRun`: single-step and iterated threshold
  flip rules on `V → Bool` (representing $\pm 1$ spins via `Cslib.BitString.signVal`).
* `Papers.«arxiv-2101.05513».thresholdEdgeCorr`, `thresholdEdgeCutProb`,
  `thresholdExpectedCutFraction`: uniform-random-initialization expectations.
* `Papers.«arxiv-2101.05513».binomProb`, `threshFn`, `z1Plus`, `z1Minus`, `pPlus`, `pMinus`,
  `binomWeight`, `hProb`, `q2Arg`, `z2Side`, `threshold2CorrFormula`,
  `threshold2CutFractionFormula`, `threshold2ImprovementFormula`: Appendix D closed-form formulas.

## Main results

* `Papers.«arxiv-2101.05513».thresholdEdgeCutProb_eq_half_sub_half_corr`: cut probability
  equals $(1 - \langle Z_u Z_v \rangle)/2$.
* `Papers.«arxiv-2101.05513».threshold1_impr_two`, `threshold1_impr_three`,
  `threshold1_impr_four`: exact Table I `Threshold_1` improvements for $D \in \{2, 3, 4\}$.
* `Papers.«arxiv-2101.05513».threshold2_impr_two`, `threshold2_impr_three`,
  `threshold2_impr_four_3_4`, `threshold2_impr_four_3_3`, `threshold2_four_lt_table_entry`:
  exact Appendix D rational values for $D \in \{2, 3, 4\}$ and the exhaustive $D = 4$ upper bound
  witnessing the Table I row-$D = 4$ discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Cslib.BitString Finset SimpleGraph
open scoped BigOperators

section AlgorithmDefs

variable {V : Type*} [Fintype V]

/-- Single step of the threshold MAX-CUT algorithm with threshold `τ`: every vertex whose spin
agrees with at least `τ` of its neighbors flips its spin simultaneously (`main.tex:99, 104`).
Booleans encode $\pm 1$ spins via `Cslib.BitString.signVal` (`false ↦ +1`, `true ↦ -1`). -/
def thresholdStep (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    (z : V → Bool) : V → Bool :=
  fun i ↦ if τ ≤ ((G.neighborFinset i).filter (fun w ↦ z w = z i)).card then !(z i) else z i

/-- Pointwise evaluation of `thresholdStep`. -/
theorem thresholdStep_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (τ : ℕ) (z : V → Bool) (i : V) :
    thresholdStep G τ z i =
      if τ ≤ ((G.neighborFinset i).filter (fun w ↦ z w = z i)).card then !(z i) else z i := by
  rfl

/-- $m$-step threshold MAX-CUT algorithm running `thresholdStep` sequentially with thresholds
`τ₁, …, τₘ` (`main.tex:102-105`). -/
def thresholdRun (G : SimpleGraph V) [DecidableRel G.Adj] :
    List ℕ → (V → Bool) → (V → Bool)
  | [], z => z
  | τ :: τs, z => thresholdRun G τs (thresholdStep G τ z)

/-- Base case of `thresholdRun`. -/
@[simp] theorem thresholdRun_nil {G : SimpleGraph V} [DecidableRel G.Adj] (z : V → Bool) :
    thresholdRun G [] z = z := by rfl

/-- Cons step of `thresholdRun`. -/
@[simp] theorem thresholdRun_cons {G : SimpleGraph V} [DecidableRel G.Adj]
    (τ : ℕ) (τs : List ℕ) (z : V → Bool) :
    thresholdRun G (τ :: τs) z = thresholdRun G τs (thresholdStep G τ z) := by rfl

variable [DecidableEq V]

/-- Expected spin correlation $\langle Z_{u,m} Z_{v,m} \rangle$ under uniform initial spin
assignment $Z_0 : V \to \mathrm{Bool}$ (`main.tex:642`). -/
def thresholdEdgeCorr (G : SimpleGraph V) [DecidableRel G.Adj]
    (τs : List ℕ) (u v : V) : ℝ :=
  (∑ z : V → Bool,
      signVal (thresholdRun G τs z u) * signVal (thresholdRun G τs z v)) /
    (2 : ℝ) ^ Fintype.card V

/-- Expansion of `thresholdEdgeCorr`. -/
theorem thresholdEdgeCorr_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (τs : List ℕ) (u v : V) :
    thresholdEdgeCorr G τs u v =
      (∑ z : V → Bool,
          signVal (thresholdRun G τs z u) * signVal (thresholdRun G τs z v)) /
        (2 : ℝ) ^ Fintype.card V := by rfl

/-- Expected probability that edge `(u, v)` is cut after running the threshold algorithm with
thresholds `τs` from a uniform random spin assignment. -/
def thresholdEdgeCutProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (τs : List ℕ) (u v : V) : ℝ :=
  (∑ z : V → Bool,
      if thresholdRun G τs z u ≠ thresholdRun G τs z v then (1 : ℝ) else 0) /
    (2 : ℝ) ^ Fintype.card V

/-- Edge cut probability expressed in terms of spin correlation:
$\Pr[Z_u \ne Z_v] = \frac{1}{2}(1 - \langle Z_u Z_v \rangle)$ (`main.tex:642`). -/
theorem thresholdEdgeCutProb_eq_half_sub_half_corr {G : SimpleGraph V} [DecidableRel G.Adj]
    (τs : List ℕ) (u v : V) :
    thresholdEdgeCutProb G τs u v = (1 - thresholdEdgeCorr G τs u v) / 2 := by
  unfold thresholdEdgeCutProb thresholdEdgeCorr
  have hterm : ∀ z : V → Bool,
      (if thresholdRun G τs z u ≠ thresholdRun G τs z v then (1 : ℝ) else 0) =
        (1 - signVal (thresholdRun G τs z u) * signVal (thresholdRun G τs z v)) / 2 := by
    intro z
    rw [signVal_mul_signVal]
    by_cases h : thresholdRun G τs z u = thresholdRun G τs z v <;> simp [h]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
  have h2ne : (2 : ℝ) ^ Fintype.card V ≠ 0 := by positivity
  push_cast
  field_simp [h2ne]

/-- Edge cut probability is symmetric in the two endpoints. -/
theorem thresholdEdgeCutProb_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    (τs : List ℕ) (u v : V) :
    thresholdEdgeCutProb G τs u v = thresholdEdgeCutProb G τs v u := by
  rw [thresholdEdgeCutProb_eq_half_sub_half_corr, thresholdEdgeCutProb_eq_half_sub_half_corr]
  unfold thresholdEdgeCorr
  congr 3
  refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Edge cut probability lifted to unordered edges `Sym2 V`. -/
def thresholdEdgeCutProbSym2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (τs : List ℕ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ thresholdEdgeCutProb G τs u v,
    fun u v ↦ thresholdEdgeCutProb_symm τs u v⟩

/-- Expected MAX-CUT fraction achieved by the threshold algorithm with thresholds `τs`. -/
def thresholdExpectedCutFraction (G : SimpleGraph V) [DecidableRel G.Adj]
    (τs : List ℕ) : ℝ :=
  (∑ e ∈ G.edgeFinset, thresholdEdgeCutProbSym2 G τs e) / (G.edgeFinset.card : ℝ)

/-- If every edge of a nonempty-edge graph has the same threshold cut probability `c`, then the
expected cut fraction equals `c`. -/
theorem thresholdExpectedCutFraction_eq_of_const {G : SimpleGraph V} [DecidableRel G.Adj]
    (τs : List ℕ) {c : ℝ}
    (hconst : ∀ {u v : V}, G.Adj u v → thresholdEdgeCutProb G τs u v = c)
    (hE : G.edgeFinset.Nonempty) :
    thresholdExpectedCutFraction G τs = c := by
  unfold thresholdExpectedCutFraction
  have hsum : ∀ e ∈ G.edgeFinset, thresholdEdgeCutProbSym2 G τs e = c := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
      exact hconst hadj
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.edgeFinset.card : ℝ) ≠ 0 := by
    exact_mod_cast hE.card_pos.ne'
  field_simp [hcard]

end AlgorithmDefs

section FormulaDefs

/-- Binomial probability mass function $P_n(k) = 2^{-n} \binom{n}{k}$ (`main.tex:642`). -/
def binomProb (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2 : ℝ) ^ n

/-- Expansion of `binomProb`. -/
theorem binomProb_eq (n k : ℕ) : binomProb n k = (n.choose k : ℝ) / (2 : ℝ) ^ n := by rfl

/-- Threshold sign function $q_\tau(k) = -1$ if $k \ge \tau$ and $+1$ otherwise
(`main.tex:642`). -/
def threshFn (τ k : ℕ) : ℝ := if τ ≤ k then -1 else 1

/-- Expansion of `threshFn`. -/
theorem threshFn_eq (τ k : ℕ) : threshFn τ k = if τ ≤ k then -1 else 1 := by rfl

/-- Exact $1$-step threshold spin correlation formula on triangle-free $(n+1)$-regular graphs. -/
def threshold1CorrFormula (n τ : ℕ) : ℝ :=
  ((∑ k ∈ range (n + 1), binomProb n k * threshFn τ (k + 1)) ^ 2 -
    (∑ k ∈ range (n + 1), binomProb n k * threshFn τ k) ^ 2) / 2

/-- Expansion of `threshold1CorrFormula`. -/
theorem threshold1CorrFormula_eq (n τ : ℕ) :
    threshold1CorrFormula n τ =
      ((∑ k ∈ range (n + 1), binomProb n k * threshFn τ (k + 1)) ^ 2 -
        (∑ k ∈ range (n + 1), binomProb n k * threshFn τ k) ^ 2) / 2 := by rfl

/-- Exact $1$-step threshold expected cut fraction formula on triangle-free $(n+1)$-regular
graphs. -/
def threshold1CutFractionFormula (n τ : ℕ) : ℝ :=
  (1 - threshold1CorrFormula n τ) / 2

/-- Expansion of `threshold1CutFractionFormula`. -/
theorem threshold1CutFractionFormula_eq (n τ : ℕ) :
    threshold1CutFractionFormula n τ = (1 - threshold1CorrFormula n τ) / 2 := by rfl

/-- Average step-1 spin $Z_{1,+}$ of a neighbor that initially agreed with $i$
(`main.tex:647`). -/
def z1Plus (n τ₁ : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), binomProb n m * threshFn τ₁ (m + 1)

/-- Expansion of `z1Plus`. -/
theorem z1Plus_eq (n τ₁ : ℕ) :
    z1Plus n τ₁ = ∑ m ∈ range (n + 1), binomProb n m * threshFn τ₁ (m + 1) := by rfl

/-- Average step-1 spin $Z_{1,-}$ of a neighbor that initially disagreed with $i$
(`main.tex:647`). -/
def z1Minus (n τ₁ : ℕ) : ℝ :=
  -(∑ m ∈ range (n + 1), binomProb n m * threshFn τ₁ m)

/-- Expansion of `z1Minus`. -/
theorem z1Minus_eq (n τ₁ : ℕ) :
    z1Minus n τ₁ = -(∑ m ∈ range (n + 1), binomProb n m * threshFn τ₁ m) := by rfl

/-- Probability $p_+ = (1 + Z_{1,+})/2$ that an initially agreeing neighbor agrees with the
initial spin of $i$ after step 1 (`main.tex:652`). -/
def pPlus (n τ₁ : ℕ) : ℝ := (1 + z1Plus n τ₁) / 2

/-- Expansion of `pPlus`. -/
theorem pPlus_eq (n τ₁ : ℕ) : pPlus n τ₁ = (1 + z1Plus n τ₁) / 2 := by rfl

/-- Probability $p_- = (1 + Z_{1,-})/2$ that an initially disagreeing neighbor agrees with the
initial spin of $i$ after step 1 (`main.tex:653`). -/
def pMinus (n τ₁ : ℕ) : ℝ := (1 + z1Minus n τ₁) / 2

/-- Expansion of `pMinus`. -/
theorem pMinus_eq (n τ₁ : ℕ) : pMinus n τ₁ = (1 + z1Minus n τ₁) / 2 := by rfl

/-- Binomial probability weight $\binom{k}{l} p^l (1 - p)^{k - l}$ (`main.tex:655-656`). -/
def binomWeight (p : ℝ) (k l : ℕ) : ℝ :=
  (k.choose l : ℝ) * p ^ l * (1 - p) ^ (k - l)

/-- Expansion of `binomWeight`. -/
theorem binomWeight_eq (p : ℝ) (k l : ℕ) :
    binomWeight p k l = (k.choose l : ℝ) * p ^ l * (1 - p) ^ (k - l) := by rfl

/-- Joint probability $H(k, l, r) = P1^+_k(l)\, P1^-_{n-k}(r)$ (`main.tex:658`). -/
def hProb (n τ₁ k l r : ℕ) : ℝ :=
  binomWeight (pPlus n τ₁) k l * binomWeight (pMinus n τ₁) (n - k) r

/-- Expansion of `hProb`. -/
theorem hProb_eq (n τ₁ k l r : ℕ) :
    hProb n τ₁ k l r =
      binomWeight (pPlus n τ₁) k l * binomWeight (pMinus n τ₁) (n - k) r := by rfl

/-- Effective neighbor-agreement count inside $Q(l, r, A, B)$ (`main.tex:689`):
uses $l + r$ if $A = 1$ (did not flip at step 1) and $n - (l + r)$ otherwise, plus $1$ iff
$B = 1$ (adjacent endpoint has the same step-1 spin). -/
def q2Arg (n l r : ℕ) (A B : ℝ) : ℕ :=
  (if A = 1 then l + r else n - (l + r)) + (if B = 1 then 1 else 0)

/-- Expansion of `q2Arg`. -/
theorem q2Arg_eq (n l r : ℕ) (A B : ℝ) :
    q2Arg n l r A B =
      (if A = 1 then l + r else n - (l + r)) + (if B = 1 then 1 else 0) := by rfl

/-- Algebraic equivalence of `q2Arg` with the closed form
$(n - l - r)(1 - A)/2 + (l + r)(1 + A)/2 + (1 + B)/2$ of `main.tex:689` for $A, B \in \{+1, -1\}$
and $l + r \le n$. -/
theorem q2Arg_cast_eq {n l r : ℕ} (hlr : l + r ≤ n) {A B : ℝ}
    (hA : A = 1 ∨ A = -1) (hB : B = 1 ∨ B = -1) :
    (q2Arg n l r A B : ℝ) =
      ((n : ℝ) - l - r) * (1 - A) / 2 + ((l : ℝ) + r) * (1 + A) / 2 + (1 + B) / 2 := by
  unfold q2Arg
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    simp [Nat.cast_sub hlr, hne] <;> ring

/-- Conditional expected step-2 spin $Z_{i2,k}$ (or $Z_{j2,u}$) given initial/step-1 spins
(`main.tex:693, 697`). -/
def z2Side (n τ₁ τ₂ k : ℕ) (z1 z0 z1other : ℝ) : ℝ :=
  z1 * ∑ l ∈ range (k + 1), ∑ r ∈ range (n - k + 1),
    hProb n τ₁ k l r * threshFn τ₂ (q2Arg n l r (z1 * z0) (z1 * z1other))

/-- Expansion of `z2Side`. -/
theorem z2Side_eq (n τ₁ τ₂ k : ℕ) (z1 z0 z1other : ℝ) :
    z2Side n τ₁ τ₂ k z1 z0 z1other =
      z1 * ∑ l ∈ range (k + 1), ∑ r ∈ range (n - k + 1),
        hProb n τ₁ k l r * threshFn τ₂ (q2Arg n l r (z1 * z0) (z1 * z1other)) := by rfl

/-- Exact Appendix D spin correlation formula $\langle Z_{i2} Z_{j2} \rangle$ for the $2$-step
threshold algorithm on $(n+1)$-regular graphs of girth $> 5$ (`main.tex:717-720`). -/
def threshold2CorrFormula (n τ₁ τ₂ : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ u ∈ range (n + 1),
    binomProb n k * binomProb n u * (1 / 2) *
      (z2Side n τ₁ τ₂ k (threshFn τ₁ (k + 1)) 1 (threshFn τ₁ (u + 1)) *
          z2Side n τ₁ τ₂ u (threshFn τ₁ (u + 1)) 1 (threshFn τ₁ (k + 1)) +
        z2Side n τ₁ τ₂ k (threshFn τ₁ k) 1 (-threshFn τ₁ u) *
          z2Side n τ₁ τ₂ u (-threshFn τ₁ u) (-1) (threshFn τ₁ k))

/-- Expansion of `threshold2CorrFormula`. -/
theorem threshold2CorrFormula_eq (n τ₁ τ₂ : ℕ) :
    threshold2CorrFormula n τ₁ τ₂ =
      ∑ k ∈ range (n + 1), ∑ u ∈ range (n + 1),
        binomProb n k * binomProb n u * (1 / 2) *
          (z2Side n τ₁ τ₂ k (threshFn τ₁ (k + 1)) 1 (threshFn τ₁ (u + 1)) *
              z2Side n τ₁ τ₂ u (threshFn τ₁ (u + 1)) 1 (threshFn τ₁ (k + 1)) +
            z2Side n τ₁ τ₂ k (threshFn τ₁ k) 1 (-threshFn τ₁ u) *
              z2Side n τ₁ τ₂ u (-threshFn τ₁ u) (-1) (threshFn τ₁ k)) := by rfl

/-- Exact $2$-step threshold expected cut fraction formula on $(n+1)$-regular graphs of
girth $> 5$. -/
def threshold2CutFractionFormula (n τ₁ τ₂ : ℕ) : ℝ :=
  (1 - threshold2CorrFormula n τ₁ τ₂) / 2

/-- Expansion of `threshold2CutFractionFormula`. -/
theorem threshold2CutFractionFormula_eq (n τ₁ τ₂ : ℕ) :
    threshold2CutFractionFormula n τ₁ τ₂ =
      (1 - threshold2CorrFormula n τ₁ τ₂) / 2 := by rfl

/-- Exact $2$-step threshold improvement over random assignment ($1/2$):
$-\frac{1}{2}\langle Z_{i2} Z_{j2} \rangle$ (`main.tex:642`). -/
def threshold2ImprovementFormula (n τ₁ τ₂ : ℕ) : ℝ :=
  -threshold2CorrFormula n τ₁ τ₂ / 2

/-- Relation between cut fraction and improvement over $1/2$. -/
theorem threshold2CutFractionFormula_eq_half_add_improvement (n τ₁ τ₂ : ℕ) :
    threshold2CutFractionFormula n τ₁ τ₂ =
      1 / 2 + threshold2ImprovementFormula n τ₁ τ₂ := by
  unfold threshold2CutFractionFormula threshold2ImprovementFormula
  ring

end FormulaDefs

section RationalEvaluations

/-! ### Exact Integer-Scaled Rational Evaluations (Table I, `main.tex:166-168`)

We mirror the finite Appendix D sums with computable integer numerators (exact powers-of-$2$
denominators, zero division) so the kernel checks all exact rational values for $D \in \{2, 3, 4\}$
and the exhaustive $36$-case $D = 4$ upper bound directly via `decide`. -/

private def sumRangeZ : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | k + 1, f => sumRangeZ k f + f k

private lemma cast_sumRangeZ (N : ℕ) (f : ℕ → ℤ) :
    (sumRangeZ N f : ℝ) = ∑ k ∈ range N, (f k : ℝ) := by
  induction N with
  | zero => simp [sumRangeZ]
  | succ k ih =>
    simp only [sumRangeZ, Int.cast_add, Finset.sum_range_succ, ih]

private def threshFnZ (τ k : ℕ) : ℤ := if τ ≤ k then -1 else 1

private lemma cast_threshFnZ (τ k : ℕ) : (threshFnZ τ k : ℝ) = threshFn τ k := by
  unfold threshFnZ threshFn; split_ifs <;> norm_num

private def s1PlusZ (n τ : ℕ) : ℤ :=
  sumRangeZ (n + 1) (fun k ↦ (n.choose k : ℤ) * threshFnZ τ (k + 1))

private def s1ZeroZ (n τ : ℕ) : ℤ :=
  sumRangeZ (n + 1) (fun k ↦ (n.choose k : ℤ) * threshFnZ τ k)

private def threshold1ImprNumZ (n τ : ℕ) : ℤ :=
  s1ZeroZ n τ ^ 2 - s1PlusZ n τ ^ 2

private lemma cast_threshold1ImprNumZ (n τ : ℕ) :
    (threshold1ImprNumZ n τ : ℝ) / (2 : ℝ) ^ (2 * n + 2) =
      threshold1CutFractionFormula n τ - 1 / 2 := by
  have hsP : (s1PlusZ n τ : ℝ) / (2 : ℝ) ^ n =
      ∑ k ∈ range (n + 1), binomProb n k * threshFn τ (k + 1) := by
    unfold s1PlusZ binomProb
    rw [cast_sumRangeZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, cast_threshFnZ, div_mul_eq_mul_div]
  have hs0 : (s1ZeroZ n τ : ℝ) / (2 : ℝ) ^ n =
      ∑ k ∈ range (n + 1), binomProb n k * threshFn τ k := by
    unfold s1ZeroZ binomProb
    rw [cast_sumRangeZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, cast_threshFnZ, div_mul_eq_mul_div]
  unfold threshold1ImprNumZ threshold1CutFractionFormula threshold1CorrFormula
  rw [← hsP, ← hs0]
  push_cast
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_add, show 2 * n = n + n by omega, pow_add]
  field_simp [h2ne]
  ring

private def pPlusNumZ (n τ₁ : ℕ) : ℤ :=
  (2 : ℤ) ^ n + sumRangeZ (n + 1) (fun m ↦ (n.choose m : ℤ) * threshFnZ τ₁ (m + 1))

private def qPlusNumZ (n τ₁ : ℕ) : ℤ := (2 : ℤ) ^ (n + 1) - pPlusNumZ n τ₁

private def pMinusNumZ (n τ₁ : ℕ) : ℤ :=
  (2 : ℤ) ^ n - sumRangeZ (n + 1) (fun m ↦ (n.choose m : ℤ) * threshFnZ τ₁ m)

private def qMinusNumZ (n τ₁ : ℕ) : ℤ := (2 : ℤ) ^ (n + 1) - pMinusNumZ n τ₁

private def binomWeightNumZ (p q : ℤ) (k l : ℕ) : ℤ :=
  (k.choose l : ℤ) * p ^ l * q ^ (k - l)

private def hProbNumZ (n τ₁ k l r : ℕ) : ℤ :=
  binomWeightNumZ (pPlusNumZ n τ₁) (qPlusNumZ n τ₁) k l *
    binomWeightNumZ (pMinusNumZ n τ₁) (qMinusNumZ n τ₁) (n - k) r

private def q2ArgZ (n l r : ℕ) (A B : ℤ) : ℕ :=
  (if A = 1 then l + r else n - (l + r)) + (if B = 1 then 1 else 0)

private def z2SideNumZ (n τ₁ τ₂ k : ℕ) (z1 z0 z1o : ℤ) : ℤ :=
  z1 * sumRangeZ (k + 1) (fun l ↦
    sumRangeZ (n - k + 1) (fun r ↦
      hProbNumZ n τ₁ k l r * threshFnZ τ₂ (q2ArgZ n l r (z1 * z0) (z1 * z1o))))

private def threshold2ImprNumZ (n τ₁ τ₂ : ℕ) : ℤ :=
  -(sumRangeZ (n + 1) (fun k ↦
    sumRangeZ (n + 1) (fun u ↦
      (n.choose k : ℤ) * (n.choose u : ℤ) *
        (z2SideNumZ n τ₁ τ₂ k (threshFnZ τ₁ (k + 1)) 1 (threshFnZ τ₁ (u + 1)) *
            z2SideNumZ n τ₁ τ₂ u (threshFnZ τ₁ (u + 1)) 1 (threshFnZ τ₁ (k + 1)) +
          z2SideNumZ n τ₁ τ₂ k (threshFnZ τ₁ k) 1 (-threshFnZ τ₁ u) *
            z2SideNumZ n τ₁ τ₂ u (-threshFnZ τ₁ u) (-1) (threshFnZ τ₁ k)))))

private lemma cast_pPlusNumZ (n τ₁ : ℕ) :
    (pPlusNumZ n τ₁ : ℝ) = (2 : ℝ) ^ (n + 1) * pPlus n τ₁ := by
  unfold pPlusNumZ pPlus z1Plus binomProb
  rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, cast_sumRangeZ]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp_rw [Int.cast_mul, Int.cast_natCast, cast_threshFnZ, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [pow_succ]
  field_simp [h2ne]

private lemma cast_qPlusNumZ (n τ₁ : ℕ) :
    (qPlusNumZ n τ₁ : ℝ) = (2 : ℝ) ^ (n + 1) * (1 - pPlus n τ₁) := by
  unfold qPlusNumZ
  rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, cast_pPlusNumZ]
  ring

private lemma cast_pMinusNumZ (n τ₁ : ℕ) :
    (pMinusNumZ n τ₁ : ℝ) = (2 : ℝ) ^ (n + 1) * pMinus n τ₁ := by
  unfold pMinusNumZ pMinus z1Minus binomProb
  rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, cast_sumRangeZ]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp_rw [Int.cast_mul, Int.cast_natCast, cast_threshFnZ, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [pow_succ]
  field_simp [h2ne]
  ring

private lemma cast_qMinusNumZ (n τ₁ : ℕ) :
    (qMinusNumZ n τ₁ : ℝ) = (2 : ℝ) ^ (n + 1) * (1 - pMinus n τ₁) := by
  unfold qMinusNumZ
  rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, cast_pMinusNumZ]
  ring

private lemma cast_binomWeightNumZ {p q : ℤ} {c pR : ℝ} {k l : ℕ} (hlk : l ≤ k)
    (hp : (p : ℝ) = c * pR) (hq : (q : ℝ) = c * (1 - pR)) :
    (binomWeightNumZ p q k l : ℝ) = c ^ k * binomWeight pR k l := by
  unfold binomWeightNumZ binomWeight
  push_cast
  rw [hp, hq, mul_pow, mul_pow]
  have hpow : c ^ l * c ^ (k - l) = c ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
  linear_combination (k.choose l : ℝ) * pR ^ l * (1 - pR) ^ (k - l) * hpow

private lemma cast_hProbNumZ {n τ₁ k l r : ℕ}
    (hkn : k ≤ n) (hlk : l ≤ k) (hr : r ≤ n - k) :
    (hProbNumZ n τ₁ k l r : ℝ) = ((2 : ℝ) ^ (n + 1)) ^ n * hProb n τ₁ k l r := by
  unfold hProbNumZ hProb
  rw [Int.cast_mul,
    cast_binomWeightNumZ hlk (cast_pPlusNumZ n τ₁) (cast_qPlusNumZ n τ₁),
    cast_binomWeightNumZ hr (cast_pMinusNumZ n τ₁) (cast_qMinusNumZ n τ₁)]
  have hpow : ((2 : ℝ) ^ (n + 1)) ^ k * ((2 : ℝ) ^ (n + 1)) ^ (n - k) =
      ((2 : ℝ) ^ (n + 1)) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  linear_combination binomWeight (pPlus n τ₁) k l * binomWeight (pMinus n τ₁) (n - k) r * hpow

private lemma q2ArgZ_eq_q2Arg (n l r : ℕ) (A B : ℤ) :
    q2ArgZ n l r A B = q2Arg n l r (A : ℝ) (B : ℝ) := by
  unfold q2ArgZ q2Arg
  have hA : (A = 1) ↔ ((A : ℝ) = 1) := by exact_mod_cast Iff.rfl
  have hB : (B = 1) ↔ ((B : ℝ) = 1) := by exact_mod_cast Iff.rfl
  simp only [hA, hB]

private lemma cast_z2SideNumZ {n τ₁ τ₂ k : ℕ} (hkn : k ≤ n) (z1 z0 z1o : ℤ) :
    (z2SideNumZ n τ₁ τ₂ k z1 z0 z1o : ℝ) =
      ((2 : ℝ) ^ (n + 1)) ^ n * z2Side n τ₁ τ₂ k (z1 : ℝ) (z0 : ℝ) (z1o : ℝ) := by
  unfold z2SideNumZ z2Side
  rw [Int.cast_mul, cast_sumRangeZ]
  simp_rw [cast_sumRangeZ, Int.cast_mul, cast_threshFnZ]
  have hinner : ∀ l ∈ range (k + 1),
      ∑ r ∈ range (n - k + 1),
          (hProbNumZ n τ₁ k l r : ℝ) * threshFn τ₂ (q2ArgZ n l r (z1 * z0) (z1 * z1o)) =
        ((2 : ℝ) ^ (n + 1)) ^ n *
          ∑ r ∈ range (n - k + 1),
            hProb n τ₁ k l r *
              threshFn τ₂ (q2Arg n l r ((z1 : ℝ) * z0) ((z1 : ℝ) * z1o)) := by
    intro l hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hrk : r ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [cast_hProbNumZ hkn hlk hrk, q2ArgZ_eq_q2Arg, Int.cast_mul, Int.cast_mul, mul_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  ring

private lemma cast_threshold2ImprNumZ (n τ₁ τ₂ : ℕ) :
    (threshold2ImprNumZ n τ₁ τ₂ : ℝ) / (2 : ℝ) ^ (2 * (n + 1) ^ 2) =
      threshold2ImprovementFormula n τ₁ τ₂ := by
  have hnum : (threshold2ImprNumZ n τ₁ τ₂ : ℝ) =
      (2 : ℝ) ^ (2 * (n + 1) ^ 2) * threshold2ImprovementFormula n τ₁ τ₂ := by
    unfold threshold2ImprNumZ threshold2ImprovementFormula threshold2CorrFormula
    rw [Int.cast_neg, cast_sumRangeZ]
    simp_rw [cast_sumRangeZ]
    have hpow : (2 : ℝ) ^ (2 * (n + 1) ^ 2) =
        4 * (2 : ℝ) ^ n * (2 : ℝ) ^ n *
          ((2 : ℝ) ^ (n + 1)) ^ n * ((2 : ℝ) ^ (n + 1)) ^ n := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
        ← pow_add, ← pow_add]
      congr 1; ring
    rw [hpow]
    have hscale :
        4 * (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ n * ((2 : ℝ) ^ (n + 1)) ^ n *
            (-(∑ k ∈ range (n + 1), ∑ u ∈ range (n + 1),
                binomProb n k * binomProb n u * (1 / 2) *
                  (z2Side n τ₁ τ₂ k (threshFn τ₁ (k + 1)) 1 (threshFn τ₁ (u + 1)) *
                      z2Side n τ₁ τ₂ u (threshFn τ₁ (u + 1)) 1 (threshFn τ₁ (k + 1)) +
                    z2Side n τ₁ τ₂ k (threshFn τ₁ k) 1 (-threshFn τ₁ u) *
                      z2Side n τ₁ τ₂ u (-threshFn τ₁ u) (-1) (threshFn τ₁ k))) / 2) =
          -(∑ k ∈ range (n + 1), ∑ u ∈ range (n + 1),
            (2 : ℝ) ^ n * (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1)) ^ n * ((2 : ℝ) ^ (n + 1)) ^ n *
              (binomProb n k * binomProb n u *
                (z2Side n τ₁ τ₂ k (threshFn τ₁ (k + 1)) 1 (threshFn τ₁ (u + 1)) *
                    z2Side n τ₁ τ₂ u (threshFn τ₁ (u + 1)) 1 (threshFn τ₁ (k + 1)) +
                  z2Side n τ₁ τ₂ k (threshFn τ₁ k) 1 (-threshFn τ₁ u) *
                    z2Side n τ₁ τ₂ u (-threshFn τ₁ u) (-1) (threshFn τ₁ k)))) := by
      rw [neg_div, mul_neg]
      congr 1
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hscale]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hun : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    push_cast
    rw [cast_z2SideNumZ hkn, cast_z2SideNumZ hun, cast_z2SideNumZ hkn, cast_z2SideNumZ hun]
    simp only [Int.cast_neg, Int.cast_one, cast_threshFnZ]
    unfold binomProb
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hnum, mul_div_cancel_left₀ _ (by positivity)]

/-- Exact Table I `Threshold_1` improvement for $D = 2$ ($\tau = 2$): $1/4 = 0.2500$
(`main.tex:166`). -/
theorem threshold1_impr_two :
    threshold1CutFractionFormula 1 2 - 1 / 2 = 1 / 4 := by
  rw [← cast_threshold1ImprNumZ]
  have h : threshold1ImprNumZ 1 2 = 4 := by decide
  rw [h]; norm_num

/-- Exact Table I `Threshold_1` improvement for $D = 3$ ($\tau = 3$): $3/16 = 0.1875$
(`main.tex:167`). -/
theorem threshold1_impr_three :
    threshold1CutFractionFormula 2 3 - 1 / 2 = 3 / 16 := by
  rw [← cast_threshold1ImprNumZ]
  have h : threshold1ImprNumZ 2 3 = 12 := by decide
  rw [h]; norm_num

/-- Exact Table I `Threshold_1` improvement for $D = 4$ ($\tau = 3$): $9/64 = 0.140625$
(`main.tex:168`). -/
theorem threshold1_impr_four :
    threshold1CutFractionFormula 3 3 - 1 / 2 = 9 / 64 := by
  rw [← cast_threshold1ImprNumZ]
  have h : threshold1ImprNumZ 3 3 = 36 := by decide
  rw [h]; norm_num

/-- Exact Table I `Threshold_2` improvement for $D = 2$ ($\tau_1 = 2, \tau_2 = 2$):
$5/16 = 0.3125$ (`main.tex:166`). -/
theorem threshold2_impr_two :
    threshold2ImprovementFormula 1 2 2 = 5 / 16 := by
  rw [← cast_threshold2ImprNumZ]
  have h : threshold2ImprNumZ 1 2 2 = 80 := by decide
  rw [h]; norm_num

/-- Exact Table I `Threshold_2` improvement for $D = 3$ ($\tau_1 = 2, \tau_2 = 3$):
$63/256 = 0.24609375$ (`main.tex:167`). -/
theorem threshold2_impr_three :
    threshold2ImprovementFormula 2 2 3 = 63 / 256 := by
  rw [← cast_threshold2ImprNumZ]
  have h : threshold2ImprNumZ 2 2 3 = 64512 := by decide
  rw [h]; norm_num

/-- Exact Appendix D improvement for $D = 4$ at the Table I threshold pair
$(\tau_1, \tau_2) = (3, 4)$: $3297751 / 16777216 \approx 0.19656$ (`main.tex:168`). -/
theorem threshold2_impr_four_3_4 :
    threshold2ImprovementFormula 3 3 4 = 3297751 / 16777216 := by
  rw [← cast_threshold2ImprNumZ]
  have h : threshold2ImprNumZ 3 3 4 = 844224256 := by decide
  rw [h]; norm_num

/-- Exact Appendix D improvement for $D = 4$ at the globally optimal pair
$(\tau_1, \tau_2) = (3, 3)$: $3555909 / 16777216 \approx 0.21195$ (`main.tex:168`). -/
theorem threshold2_impr_four_3_3 :
    threshold2ImprovementFormula 3 3 3 = 3555909 / 16777216 := by
  rw [← cast_threshold2ImprNumZ]
  have h : threshold2ImprNumZ 3 3 3 = 910312704 := by decide
  rw [h]; norm_num

private lemma threshFn_eq_min {n τ k : ℕ} (hk : k ≤ n + 1) :
    threshFn τ k = threshFn (min τ (n + 2)) k := by
  unfold threshFn
  have hiff : τ ≤ k ↔ min τ (n + 2) ≤ k := by omega
  simp only [hiff]

/-- Clamping thresholds above $n + 2$ leaves `threshold2ImprovementFormula n` unchanged, because
every degree-bounded neighbor count lies in $\{0, \dots, n + 1\}$. -/
theorem threshold2ImprovementFormula_eq_min (n τ₁ τ₂ : ℕ) :
    threshold2ImprovementFormula n τ₁ τ₂ =
      threshold2ImprovementFormula n (min τ₁ (n + 2)) (min τ₂ (n + 2)) := by
  have hpP : pPlus n τ₁ = pPlus n (min τ₁ (n + 2)) := by
    unfold pPlus z1Plus
    congr 2
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [threshFn_eq_min hmle]
  have hpM : pMinus n τ₁ = pMinus n (min τ₁ (n + 2)) := by
    unfold pMinus z1Minus
    congr 3
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ n + 1 := Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [threshFn_eq_min hmle]
  have hH : ∀ k l r, hProb n τ₁ k l r = hProb n (min τ₁ (n + 2)) k l r := by
    intro k l r; unfold hProb; rw [hpP, hpM]
  have hZ2 : ∀ k ≤ n, ∀ z1 z0 z1o,
      z2Side n τ₁ τ₂ k z1 z0 z1o =
        z2Side n (min τ₁ (n + 2)) (min τ₂ (n + 2)) k z1 z0 z1o := by
    intro k hk z1 z0 z1o
    unfold z2Side
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    have hle_l : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hle_r : r ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have harg : q2Arg n l r (z1 * z0) (z1 * z1o) ≤ n + 1 := by
      unfold q2Arg
      split_ifs <;> omega
    rw [hH, threshFn_eq_min harg]
  unfold threshold2ImprovementFormula threshold2CorrFormula
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hule : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [threshFn_eq_min (Nat.succ_le_succ hkle), threshFn_eq_min (Nat.succ_le_succ hule),
    threshFn_eq_min (Nat.le_succ_of_le hkle), threshFn_eq_min (Nat.le_succ_of_le hule),
    hZ2 k hkle, hZ2 u hule, hZ2 k hkle, hZ2 u hule]

private lemma threshold2ImprNumZ_four_le_opt_fin :
    ∀ a : Fin 6, ∀ b : Fin 6, threshold2ImprNumZ 3 a.val b.val ≤ 910312704 := by
  decide

/-- Witness theorem for Table I row $D = 4$ (`main.tex:168`): for **all** integer thresholds
$\tau_1, \tau_2 \in \mathbb{N}$, the exact Appendix D $2$-step threshold improvement on $4$-regular
graphs of girth $> 5$ is at most $3555909 / 16777216 < 2128 / 10000$ (strictly below the `0.2128`
entry printed in Table I). -/
theorem threshold2_four_lt_table_entry (τ₁ τ₂ : ℕ) :
    threshold2ImprovementFormula 3 τ₁ τ₂ < 2128 / 10000 := by
  rw [threshold2ImprovementFormula_eq_min 3 τ₁ τ₂, ← cast_threshold2ImprNumZ]
  let a : Fin 6 := ⟨min τ₁ 5, by omega⟩
  let b : Fin 6 := ⟨min τ₂ 5, by omega⟩
  have hleZ : threshold2ImprNumZ 3 a.val b.val ≤ 910312704 :=
    threshold2ImprNumZ_four_le_opt_fin a b
  have hleR : (threshold2ImprNumZ 3 a.val b.val : ℝ) ≤ 910312704 := by exact_mod_cast hleZ
  have hdiv : (threshold2ImprNumZ 3 a.val b.val : ℝ) / (2 : ℝ) ^ (2 * (3 + 1) ^ 2) ≤
      910312704 / (2 : ℝ) ^ (2 * (3 + 1) ^ 2) :=
    div_le_div_of_nonneg_right hleR (by positivity)
  have hlt : (910312704 : ℝ) / (2 : ℝ) ^ (2 * (3 + 1) ^ 2) < 2128 / 10000 := by norm_num
  exact lt_of_le_of_lt hdiv hlt

end RationalEvaluations

end Papers.arxiv_2101_05513
