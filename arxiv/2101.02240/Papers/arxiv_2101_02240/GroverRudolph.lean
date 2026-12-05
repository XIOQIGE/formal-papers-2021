module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Herbert, "The Problem with
   Grover-Rudolph State Preparation for Quantum Monte-Carlo", arXiv:2101.02240,
   https://arxiv.org/abs/2101.02240, DOI: https://doi.org/10.1103/PhysRevE.103.063302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.LogConcave
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover-Rudolph State Preparation and First-Iteration Error Propagation

This module formalizes Section 2 (Preliminaries and Grover-Rudolph State Preparation) and the
state-preparation error derivation of Section 3 (`\label{eqn30}`, `\label{eqn110}`–`\label{eqn130}`,
Fig. `\label{f1}`, and `\label{neweqn10}`–`\label{neweqn30}`) of Steven Herbert,
*The Problem with Grover-Rudolph State Preparation for Quantum Monte-Carlo* (`arXiv:2101.02240`).

## Main definitions

* `Papers.arxiv_2101_02240.DiscreteDist`: a `2 ^ n`-point discrete probability distribution on
  `{0, ..., 2 ^ n - 1}`.
* `Papers.arxiv_2101_02240.leftHalfFraction`: the conditional left-half probability mass
  fraction of a density `p` on `[a, b]` using the midpoint `(a + b) / 2` (clarifying the printed
  upper limit `(b - a) / 2` in `\label{eqn130}`).
* `Papers.arxiv_2101_02240.amplitudeState`: the `n`-qubit quantum state
  `∑ i, √(p_i) |i⟩` in `Cslib.Quantum.Qubits n`.
* `Papers.arxiv_2101_02240.controlledRyUnitary` and `Papers.arxiv_2101_02240.groverRudolphStep`:
  unitary controlled-`R_y` rotations implementing Fig. `\label{f1}` and `\label{eqn110}`.
* `Papers.arxiv_2101_02240.groverRudolphPrepare`: iterative `n`-step Grover-Rudolph state
  preparation.
* `Papers.arxiv_2101_02240.DiscreteDist.erroneousDist` and `DiscreteDist.meanGap`: the erroneous
  distribution produced by a first-iteration probability error `εL` and the
  positive half-mean separation `k = μ_R - μ_L ≥ 1`.

## Main results

* `Papers.arxiv_2101_02240.groverRudolphPrepare_exact`: exact Grover-Rudolph angles prepare
  `amplitudeState p`.
* `Papers.arxiv_2101_02240.groverRudolphPrepare_firstStepError`: perturbing only the first
  iteration by `εL` yields the erroneous state `\label{neweqn20}`.
* `Papers.arxiv_2101_02240.DiscreteDist.erroneousMean_eq`: `μ' = μ - k * εL` with `k ≥ 1`
  (`DiscreteDist.one_le_meanGap`).
* `Papers.arxiv_2101_02240.leftHalfFractionLiteral_neg_on_unit_shifted` and
  `Papers.arxiv_2101_02240.DiscreteDist.erroneousMean_literal_sign_false`: compiling
  counterexamples to the printed upper limit in `\label{eqn130}` and the sign of `k` in
  `\label{neweqn30}`.
-/

public section

namespace Papers.arxiv_2101_02240

open scoped BigOperators
open Cslib Cslib.Quantum Finset MeasureTheory

/-! ### Dyadic discrete probability distributions -/

/-- A `2 ^ n`-point discrete probability distribution supported on `{0, 1, ..., 2 ^ n - 1}`. -/
@[ext]
structure DiscreteDist (n : ℕ) where
  /-- Point mass `p_i` at grid index `i : Fin (2 ^ n)`. -/
  prob : Fin (2 ^ n) → ℝ
  /-- All point masses are nonnegative. -/
  nonneg : ∀ i, 0 ≤ prob i
  /-- Point masses sum to one. -/
  sum_eq_one : ∑ i : Fin (2 ^ n), prob i = 1

namespace DiscreteDist

variable {n : ℕ}

/-- Every point mass of a discrete distribution is at most `1`. -/
theorem prob_le_one (p : DiscreteDist n) (i : Fin (2 ^ n)) : p.prob i ≤ 1 := by
  calc p.prob i ≤ ∑ j : Fin (2 ^ n), p.prob j :=
        single_le_sum (fun j _ ↦ p.nonneg j) (mem_univ i)
    _ = 1 := p.sum_eq_one

/-- Convert a `DiscreteDist n` to a Mathlib `PMF (Fin (2 ^ n))`. -/
noncomputable def toPMF (p : DiscreteDist n) : PMF (Fin (2 ^ n)) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.prob i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.nonneg i), p.sum_eq_one, ENNReal.ofReal_one]

/-- Evaluation of `DiscreteDist.toPMF` at an index `i`. -/
theorem toPMF_apply (p : DiscreteDist n) (i : Fin (2 ^ n)) :
    p.toPMF i = ENNReal.ofReal (p.prob i) := by
  rfl

/-- The mean `μ = ∑ i, i * p_i` of a `2 ^ n`-point discrete distribution on `{0, ..., 2 ^ n -
1}`. -/
def discreteMean (p : DiscreteDist n) : ℝ :=
  ∑ i : Fin (2 ^ n), (i : ℝ) * p.prob i

/-- Left-half embedding `i ↦ i` from `Fin (2 ^ n)` into `Fin (2 ^ (n + 1))`. -/
def leftIdx (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨i.val, by rw [pow_succ, mul_two]; exact Nat.lt_add_right _ i.isLt⟩

/-- Right-half embedding `i ↦ 2 ^ n + i` from `Fin (2 ^ n)` into `Fin (2 ^ (n + 1))`. -/
def rightIdx (i : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 ^ n + i.val, by rw [pow_succ, mul_two]; exact Nat.add_lt_add_left i.isLt _⟩

private theorem sum_fin_pow_succ {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ (n + 1)) → M) :
    ∑ i : Fin (2 ^ (n + 1)), f i =
      (∑ i : Fin (2 ^ n), f (leftIdx i)) + ∑ i : Fin (2 ^ n), f (rightIdx i) := by
  have hcast : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
  calc ∑ i : Fin (2 ^ (n + 1)), f i
      = ∑ i : Fin (2 ^ n + 2 ^ n), f ((finCongr hcast).symm i) :=
        Fintype.sum_equiv (finCongr hcast) f _ fun i ↦ by simp
    _ = (∑ i : Fin (2 ^ n), f ((finCongr hcast).symm (Fin.castAdd (2 ^ n) i))) +
          ∑ i : Fin (2 ^ n), f ((finCongr hcast).symm (Fin.natAdd (2 ^ n) i)) :=
        Fin.sum_univ_add _
    _ = (∑ i : Fin (2 ^ n), f (leftIdx i)) + ∑ i : Fin (2 ^ n), f (rightIdx i) := rfl

/-- Left-half total probability mass `p_l = ∑_{i=0}^{2 ^ n - 1} p_i`. -/
def leftMass (p : DiscreteDist (n + 1)) : ℝ :=
  ∑ i : Fin (2 ^ n), p.prob (leftIdx i)

/-- Formula for `leftMass` as a sum over the left half `{0, ..., 2 ^ n - 1}`. -/
theorem leftMass_eq_sum (p : DiscreteDist (n + 1)) :
    p.leftMass = ∑ i : Fin (2 ^ n), p.prob (leftIdx i) := by
  rfl

/-- Right-half total probability mass `∑_{i=2 ^ n}^{2 ^ (n + 1) - 1} p_i`. -/
def rightMass (p : DiscreteDist (n + 1)) : ℝ :=
  ∑ i : Fin (2 ^ n), p.prob (rightIdx i)

/-- Left-half and right-half probability masses sum to `1`. -/
theorem leftMass_add_rightMass (p : DiscreteDist (n + 1)) : p.leftMass + p.rightMass = 1 := by
  rw [leftMass, rightMass, ← sum_fin_pow_succ, p.sum_eq_one]

/-- The right-half probability mass equals `1 - p_l`. -/
theorem rightMass_eq_one_sub (p : DiscreteDist (n + 1)) : p.rightMass = 1 - p.leftMass := by
  linarith [p.leftMass_add_rightMass]

/-- The left-half probability mass is nonnegative. -/
theorem leftMass_nonneg (p : DiscreteDist (n + 1)) : 0 ≤ p.leftMass :=
  sum_nonneg fun i _ ↦ p.nonneg (leftIdx i)

/-- The right-half probability mass is nonnegative. -/
theorem rightMass_nonneg (p : DiscreteDist (n + 1)) : 0 ≤ p.rightMass :=
  sum_nonneg fun i _ ↦ p.nonneg (rightIdx i)

/-- The left-half probability mass is at most `1`. -/
theorem leftMass_le_one (p : DiscreteDist (n + 1)) : p.leftMass ≤ 1 := by
  linarith [p.leftMass_add_rightMass, p.rightMass_nonneg]

/-- Conditional mean of the left half `{0, ..., 2 ^ n - 1}` of `p`. -/
noncomputable def leftHalfMean (p : DiscreteDist (n + 1)) : ℝ :=
  ∑ i : Fin (2 ^ n), (i : ℝ) * (p.prob (leftIdx i) / p.leftMass)

/-- Conditional mean of the right half `{2 ^ n, ..., 2 ^ (n + 1) - 1}` of `p`. -/
noncomputable def rightHalfMean (p : DiscreteDist (n + 1)) : ℝ :=
  ∑ i : Fin (2 ^ n), ((2 ^ n + i.val : ℕ) : ℝ) * (p.prob (rightIdx i) / (1 - p.leftMass))

/-- The positive separation constant `k = μ_R - μ_L` between the right-half and left-half
conditional means. -/
noncomputable def meanGap (p : DiscreteDist (n + 1)) : ℝ :=
  p.rightHalfMean - p.leftHalfMean

/-- Formula for `meanGap` in terms of the left-half and right-half conditional means. -/
theorem meanGap_eq_sub (p : DiscreteDist (n + 1)) :
    p.meanGap =
      (∑ i : Fin (2 ^ n), ((2 ^ n + i.val : ℕ) : ℝ) * (p.prob (rightIdx i) / (1 - p.leftMass))) -
        ∑ i : Fin (2 ^ n), (i : ℝ) * (p.prob (leftIdx i) / p.leftMass) := by
  rfl

/-- The conditional mean of the left half is at most `2 ^ n - 1`. -/
theorem leftHalfMean_le (p : DiscreteDist (n + 1)) (hl : 0 < p.leftMass) :
    p.leftHalfMean ≤ (2 ^ n : ℝ) - 1 := by
  have hterm : ∀ i : Fin (2 ^ n),
      (i : ℝ) * (p.prob (leftIdx i) / p.leftMass) ≤
        ((2 ^ n : ℝ) - 1) * (p.prob (leftIdx i) / p.leftMass) := by
    intro i
    have hi : (i : ℝ) ≤ (2 ^ n : ℝ) - 1 := by
      have hlt : i.val + 1 ≤ 2 ^ n := i.isLt
      have hcast : ((i.val + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hlt
      push_cast at hcast
      linarith
    have hprob : 0 ≤ p.prob (leftIdx i) / p.leftMass := div_nonneg (p.nonneg _) hl.le
    exact mul_le_mul_of_nonneg_right hi hprob
  calc p.leftHalfMean
      ≤ ∑ i : Fin (2 ^ n), ((2 ^ n : ℝ) - 1) * (p.prob (leftIdx i) / p.leftMass) :=
        sum_le_sum fun i _ ↦ hterm i
    _ = ((2 ^ n : ℝ) - 1) * ((∑ i : Fin (2 ^ n), p.prob (leftIdx i)) / p.leftMass) := by
        rw [← mul_sum, sum_div]
    _ = (2 ^ n : ℝ) - 1 := by
        rw [show ∑ i : Fin (2 ^ n), p.prob (leftIdx i) = p.leftMass from rfl,
          div_self hl.ne', mul_one]

/-- The conditional mean of the right half is at least `2 ^ n`. -/
theorem le_rightHalfMean (p : DiscreteDist (n + 1)) (hr : p.leftMass < 1) :
    (2 ^ n : ℝ) ≤ p.rightHalfMean := by
  have h1 : 0 < 1 - p.leftMass := sub_pos.mpr hr
  have hterm : ∀ i : Fin (2 ^ n),
      (2 ^ n : ℝ) * (p.prob (rightIdx i) / (1 - p.leftMass)) ≤
        ((2 ^ n + i.val : ℕ) : ℝ) * (p.prob (rightIdx i) / (1 - p.leftMass)) := by
    intro i
    have hi : (2 ^ n : ℝ) ≤ ((2 ^ n + i.val : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    have hprob : 0 ≤ p.prob (rightIdx i) / (1 - p.leftMass) := div_nonneg (p.nonneg _) h1.le
    exact mul_le_mul_of_nonneg_right hi hprob
  calc (2 ^ n : ℝ)
      = (2 ^ n : ℝ) * (p.rightMass / (1 - p.leftMass)) := by
        rw [p.rightMass_eq_one_sub, div_self h1.ne', mul_one]
    _ = ∑ i : Fin (2 ^ n), (2 ^ n : ℝ) * (p.prob (rightIdx i) / (1 - p.leftMass)) := by
        rw [rightMass, sum_div, mul_sum]
    _ ≤ p.rightHalfMean := sum_le_sum fun i _ ↦ hterm i

/-- The separation constant `k = μ_R - μ_L` satisfies `1 ≤ k` whenever both halves carry
positive mass, establishing that `k` is strictly positive and nonzero. -/
theorem one_le_meanGap (p : DiscreteDist (n + 1)) (hl : 0 < p.leftMass) (hr : p.leftMass < 1) :
    1 ≤ p.meanGap := by
  have hL := p.leftHalfMean_le hl
  have hR := p.le_rightHalfMean hr
  unfold meanGap
  linarith

/-- Strict positivity of `meanGap` when both halves have positive probability. -/
theorem meanGap_pos (p : DiscreteDist (n + 1)) (hl : 0 < p.leftMass) (hr : p.leftMass < 1) :
    0 < p.meanGap :=
  lt_of_lt_of_le zero_lt_one (p.one_le_meanGap hl hr)

/-- Nonvanishing of `meanGap` when both halves have positive probability. -/
theorem meanGap_ne_zero (p : DiscreteDist (n + 1)) (hl : 0 < p.leftMass) (hr : p.leftMass < 1) :
    p.meanGap ≠ 0 :=
  (p.meanGap_pos hl hr).ne'

/-- Erroneous discrete distribution obtained when the first Grover-Rudolph iteration incurs
probability-mass error `εL` (`p_l ↦ p_l + εL`) and all subsequent iterations are exact. -/
noncomputable def erroneousDist (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) : DiscreteDist (n + 1) where
  prob i :=
    if i.val < 2 ^ n then
      p.prob i * (p.leftMass + εL) / p.leftMass
    else
      p.prob i * (1 - p.leftMass - εL) / (1 - p.leftMass)
  nonneg i := by
    split_ifs
    · exact div_nonneg (mul_nonneg (p.nonneg i) h0) hl.le
    · exact div_nonneg (mul_nonneg (p.nonneg i) (by linarith)) (sub_pos.mpr hr).le
  sum_eq_one := by
    rw [sum_fin_pow_succ]
    have hL : ∀ i : Fin (2 ^ n), (leftIdx i).val < 2 ^ n := fun i ↦ i.isLt
    have hR : ∀ i : Fin (2 ^ n), ¬ (rightIdx i).val < 2 ^ n := fun i ↦ by
      simp [rightIdx]
    have hsumL :
        ∑ i : Fin (2 ^ n), (if (leftIdx i).val < 2 ^ n then
          p.prob (leftIdx i) * (p.leftMass + εL) / p.leftMass
        else
          p.prob (leftIdx i) * (1 - p.leftMass - εL) / (1 - p.leftMass)) =
          p.leftMass + εL := by
      have hcongr :
          ∑ i : Fin (2 ^ n), (if (leftIdx i).val < 2 ^ n then
            p.prob (leftIdx i) * (p.leftMass + εL) / p.leftMass
          else
            p.prob (leftIdx i) * (1 - p.leftMass - εL) / (1 - p.leftMass)) =
            ∑ i : Fin (2 ^ n), p.prob (leftIdx i) * ((p.leftMass + εL) / p.leftMass) :=
        sum_congr rfl fun i _ ↦ by simp only [hL i, ↓reduceIte, mul_div_assoc]
      rw [hcongr, ← sum_mul]
      change p.leftMass * ((p.leftMass + εL) / p.leftMass) = p.leftMass + εL
      field_simp [hl.ne']
    have hsumR :
        ∑ i : Fin (2 ^ n), (if (rightIdx i).val < 2 ^ n then
          p.prob (rightIdx i) * (p.leftMass + εL) / p.leftMass
        else
          p.prob (rightIdx i) * (1 - p.leftMass - εL) / (1 - p.leftMass)) =
          1 - p.leftMass - εL := by
      have hcongr :
          ∑ i : Fin (2 ^ n), (if (rightIdx i).val < 2 ^ n then
            p.prob (rightIdx i) * (p.leftMass + εL) / p.leftMass
          else
            p.prob (rightIdx i) * (1 - p.leftMass - εL) / (1 - p.leftMass)) =
            ∑ i : Fin (2 ^ n), p.prob (rightIdx i) * ((1 - p.leftMass - εL) / (1 - p.leftMass)) :=
        sum_congr rfl fun i _ ↦ by simp only [hR i, ↓reduceIte, mul_div_assoc]
      rw [hcongr, ← sum_mul]
      change p.rightMass * ((1 - p.leftMass - εL) / (1 - p.leftMass)) = 1 - p.leftMass - εL
      rw [p.rightMass_eq_one_sub]
      have h1' : 1 - p.leftMass ≠ 0 := (sub_pos.mpr hr).ne'
      field_simp [h1']
    rw [hsumL, hsumR]
    ring

/-- Left-half point masses of `erroneousDist`. -/
theorem erroneousDist_prob_left (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) (i : Fin (2 ^ n)) :
    (p.erroneousDist εL hl hr h0 h1).prob (leftIdx i) =
      p.prob (leftIdx i) * (p.leftMass + εL) / p.leftMass := by
  simp [erroneousDist, leftIdx, i.isLt]

/-- Right-half point masses of `erroneousDist`. -/
theorem erroneousDist_prob_right (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) (i : Fin (2 ^ n)) :
    (p.erroneousDist εL hl hr h0 h1).prob (rightIdx i) =
      p.prob (rightIdx i) * (1 - p.leftMass - εL) / (1 - p.leftMass) := by
  simp [erroneousDist, rightIdx]

/-- **Mean shift from first-step Grover-Rudolph error**:
the mean `μ'` of the erroneous state satisfies `μ' = μ - k * εL` where `k = μ_R - μ_L ≥ 1`. -/
theorem erroneousMean_eq (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) :
    (p.erroneousDist εL hl hr h0 h1).discreteMean = p.discreteMean - p.meanGap * εL := by
  have hlne : p.leftMass ≠ 0 := hl.ne'
  have hrne : 1 - p.leftMass ≠ 0 := (sub_pos.mpr hr).ne'
  rw [discreteMean, discreteMean, sum_fin_pow_succ, sum_fin_pow_succ]
  have hL :
      ∑ i : Fin (2 ^ n), ((leftIdx i : ℕ) : ℝ) * (p.erroneousDist εL hl hr h0 h1).prob (leftIdx i) =
        (∑ i : Fin (2 ^ n), ((leftIdx i : ℕ) : ℝ) * p.prob (leftIdx i)) +
          εL * p.leftHalfMean := by
    rw [leftHalfMean, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [erroneousDist_prob_left]
    simp only [leftIdx]
    field_simp [hlne]
  have hR :
      ∑ i : Fin (2 ^ n), ((rightIdx i : ℕ) : ℝ) *
          (p.erroneousDist εL hl hr h0 h1).prob (rightIdx i) =
        (∑ i : Fin (2 ^ n), ((rightIdx i : ℕ) : ℝ) * p.prob (rightIdx i)) -
          εL * p.rightHalfMean := by
    rw [rightHalfMean, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [erroneousDist_prob_right]
    simp only [rightIdx]
    field_simp [hrne]
  rw [hL, hR, meanGap]
  ring

/-- Counterexample to the literal sign of `k` stated in the prose after `\label{neweqn30}`
(`main.tex:240-242`): with `k_lit = μ_L - μ_R`, the equality `μ' = μ - k_lit * εL` fails for
every nonzero error `εL` because `μ_L - μ_R ≤ -1 < 0`. -/
theorem erroneousMean_literal_sign_false (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) (hε : εL ≠ 0) :
    (p.erroneousDist εL hl hr h0 h1).discreteMean ≠
      p.discreteMean - (p.leftHalfMean - p.rightHalfMean) * εL := by
  rw [p.erroneousMean_eq εL hl hr h0 h1]
  intro heq
  have hgap : p.meanGap * εL = 0 := by
    rw [meanGap] at heq ⊢
    linear_combination -heq / 2
  rcases mul_eq_zero.mp hgap with h | h
  · exact p.meanGap_ne_zero hl hr h
  · exact hε h

private def blockIdx {n m : ℕ} (hm : m ≤ n) (j : Fin (2 ^ m)) (r : Fin (2 ^ (n - m))) :
    Fin (2 ^ n) :=
  ⟨j.val * 2 ^ (n - m) + r.val, by
    have h1 : (j.val + 1) * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) :=
      Nat.mul_le_mul_right _ j.isLt
    have h2 : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hm]
    have h3 : j.val * 2 ^ (n - m) + r.val < (j.val + 1) * 2 ^ (n - m) := by
      rw [add_mul, one_mul]
      exact Nat.add_lt_add_left r.isLt _
    omega⟩

/-- Dyadic block mass at level `m ≤ n` for cell `j : Fin (2 ^ m)`, defined as the sum of `p.prob`
over the `2 ^ (n - m)` indices whose top `m` bits encode `j`. -/
def blockMass (p : DiscreteDist n) (m : ℕ) (hm : m ≤ n) (j : Fin (2 ^ m)) : ℝ :=
  ∑ r : Fin (2 ^ (n - m)), p.prob (blockIdx hm j r)

/-- Block masses are nonnegative. -/
theorem blockMass_nonneg (p : DiscreteDist n) (m : ℕ) (hm : m ≤ n) (j : Fin (2 ^ m)) :
    0 ≤ p.blockMass m hm j :=
  sum_nonneg fun _ _ ↦ p.nonneg _

/-- At level `0`, the unique block mass equals `1`. -/
theorem blockMass_zero (p : DiscreteDist n) (j : Fin (2 ^ 0)) :
    p.blockMass 0 (Nat.zero_le n) j = 1 := by
  have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
  unfold blockMass
  rw [← p.sum_eq_one]
  refine Fintype.sum_equiv (finCongr (by simp)) _ p.prob fun r ↦ ?_
  congr 1
  ext
  simp only [blockIdx, finCongr_apply, Fin.val_cast, hj, zero_mul, zero_add]

/-- At level `n`, block masses coincide with point masses `p.prob`. -/
theorem blockMass_self (p : DiscreteDist n) (j : Fin (2 ^ n)) :
    p.blockMass n le_rfl j = p.prob j := by
  unfold blockMass
  have hsub : n - n = 0 := Nat.sub_self n
  rw [← Equiv.sum_comp (finCongr (by rw [hsub, pow_zero]))]
  simp [blockIdx]

/-- Each level-`m` block mass splits into its left (`2 * j`) and right (`2 * j + 1`) child
block masses at level `m + 1`. -/
theorem blockMass_split (p : DiscreteDist n) (m : ℕ) (hm : m + 1 ≤ n) (j : Fin (2 ^ m)) :
    p.blockMass (m + 1) hm ⟨2 * j.val, by rw [pow_succ']; omega⟩ +
      p.blockMass (m + 1) hm ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ =
      p.blockMass m (Nat.le_of_succ_le hm) j := by
  unfold blockMass
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hpow : 2 ^ (n - m) = 2 ^ (n - (m + 1)) + 2 ^ (n - (m + 1)) := by
    rw [hsub, pow_succ, mul_two]
  symm
  calc ∑ r : Fin (2 ^ (n - m)), p.prob (blockIdx (Nat.le_of_succ_le hm) j r)
      = ∑ r : Fin (2 ^ (n - (m + 1)) + 2 ^ (n - (m + 1))),
          p.prob (blockIdx (Nat.le_of_succ_le hm) j ((finCongr hpow).symm r)) :=
        Fintype.sum_equiv (finCongr hpow) _ _ fun r ↦ by simp
    _ = (∑ r : Fin (2 ^ (n - (m + 1))),
          p.prob (blockIdx (Nat.le_of_succ_le hm) j ((finCongr hpow).symm (Fin.castAdd _ r)))) +
        ∑ r : Fin (2 ^ (n - (m + 1))),
          p.prob (blockIdx (Nat.le_of_succ_le hm) j ((finCongr hpow).symm (Fin.natAdd _ r))) :=
        Fin.sum_univ_add _
    _ = (∑ r : Fin (2 ^ (n - (m + 1))),
          p.prob (blockIdx hm ⟨2 * j.val, by rw [pow_succ']; omega⟩ r)) +
        ∑ r : Fin (2 ^ (n - (m + 1))),
          p.prob (blockIdx hm ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ r) := by
        congr 1
        · refine sum_congr rfl fun r _ ↦ ?_
          congr 1
          ext
          simp only [blockIdx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
          rw [hsub, pow_succ]
          ring
        · refine sum_congr rfl fun r _ ↦ ?_
          congr 1
          ext
          simp only [blockIdx, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
          rw [hsub, pow_succ]
          ring

/-- At level `1`, block `0` has mass `p.leftMass`. -/
theorem blockMass_one_zero (p : DiscreteDist (n + 1)) :
    p.blockMass 1 (Nat.succ_le_succ (Nat.zero_le n)) ⟨0, by norm_num⟩ = p.leftMass := by
  unfold blockMass leftMass
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun r ↦ ?_
  congr 1
  ext
  simp [blockIdx, leftIdx]

/-- At level `1`, block `1` has mass `1 - p.leftMass`. -/
theorem blockMass_one_one (p : DiscreteDist (n + 1)) :
    p.blockMass 1 (Nat.succ_le_succ (Nat.zero_le n)) ⟨1, by norm_num⟩ = 1 - p.leftMass := by
  rw [← p.rightMass_eq_one_sub]
  unfold blockMass rightMass
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun r ↦ ?_
  congr 1
  ext
  simp [blockIdx, rightIdx]

/-- Conditional left-half fraction at level `m < n` for dyadic cell `j`. -/
noncomputable def dyadicFraction (p : DiscreteDist n) (m : ℕ) (hm : m + 1 ≤ n)
    (j : Fin (2 ^ m)) : ℝ :=
  if p.blockMass m (Nat.le_of_succ_le hm) j = 0 then 0
  else p.blockMass (m + 1) hm ⟨2 * j.val, by rw [pow_succ']; omega⟩ /
    p.blockMass m (Nat.le_of_succ_le hm) j

/-- Every dyadic fraction lies in `[0, 1]`. -/
theorem dyadicFraction_mem_Icc (p : DiscreteDist n) (m : ℕ) (hm : m + 1 ≤ n) (j : Fin (2 ^ m)) :
    0 ≤ p.dyadicFraction m hm j ∧ p.dyadicFraction m hm j ≤ 1 := by
  unfold dyadicFraction
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < p.blockMass m (Nat.le_of_succ_le hm) j :=
      lt_of_le_of_ne (p.blockMass_nonneg _ _ _) (Ne.symm h0)
    have hsplit := p.blockMass_split m hm j
    have hL := p.blockMass_nonneg (m + 1) hm ⟨2 * j.val, by rw [pow_succ']; omega⟩
    have hR := p.blockMass_nonneg (m + 1) hm ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩
    refine ⟨div_nonneg hL hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith

end DiscreteDist

/-! ### Continuous probability densities and Eq. `\label{eqn130}` -/

/-- Left endpoint of the `j`-th dyadic subinterval of `[xL, xU]` at level `m`. -/
noncomputable def dyadicLeft (xL xU : ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  xL + (j : ℝ) * ((xU - xL) / (2 ^ m : ℝ))

/-- Right endpoint of the `j`-th dyadic subinterval of `[xL, xU]` at level `m`. -/
noncomputable def dyadicRight (xL xU : ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  xL + ((j + 1 : ℕ) : ℝ) * ((xU - xL) / (2 ^ m : ℝ))

/-- Midpoint of `[dyadicLeft xL xU m j, dyadicRight xL xU m j]` equals
`dyadicRight xL xU (m + 1) (2 * j)`. -/
theorem dyadic_midpoint (xL xU : ℝ) (m j : ℕ) :
    (dyadicLeft xL xU m j + dyadicRight xL xU m j) / 2 =
      dyadicRight xL xU (m + 1) (2 * j) := by
  unfold dyadicLeft dyadicRight
  push_cast [pow_succ]
  ring

/-- Conditional left-half probability fraction `f(i)` of density `p` on `[a, b]` using the true
midpoint `(a + b) / 2` (repaired `\label{eqn130}`). -/
noncomputable def leftHalfFraction (p : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..((a + b) / 2), p x) / (∫ x in a..b, p x)

/-- Literal formula printed in `\label{eqn130}` (`main.tex:139`), which uses `(b - a) / 2` instead
of `(a + b) / 2` as the upper limit of integration. -/
noncomputable def leftHalfFractionLiteral (p : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ x in a..((b - a) / 2), p x) / (∫ x in a..b, p x)

/-- **Counterexample to literal `\label{eqn130}` (`main.tex:139`)**: on `[1, 2]` with the uniform
density `p(x) = 1`, the printed upper limit `(b - a) / 2 = 1 / 2 < 1` yields a negative value
`-1 / 2` (so `√(f)` is invalid as a probability amplitude), whereas the midpoint formula gives
`1 / 2`. -/
theorem leftHalfFractionLiteral_neg_on_unit_shifted :
    leftHalfFractionLiteral (fun _ ↦ 1) 1 2 = -(1 / 2 : ℝ) ∧
      leftHalfFraction (fun _ ↦ 1) 1 2 = (1 / 2 : ℝ) := by
  unfold leftHalfFractionLiteral leftHalfFraction
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  constructor <;> norm_num

/-- Grover-Rudolph rotation angle `θ = arccos √f`. -/
noncomputable def groverRudolphAngle (f : ℝ) : ℝ :=
  Real.arccos (Real.sqrt f)

/-- For `f ≤ 1`, `cos (groverRudolphAngle f) = √f`. -/
theorem cos_groverRudolphAngle {f : ℝ} (h1 : f ≤ 1) :
    Real.cos (groverRudolphAngle f) = Real.sqrt f := by
  unfold groverRudolphAngle
  refine Real.cos_arccos ?_ ?_
  · linarith [Real.sqrt_nonneg f]
  · exact (Real.sqrt_le_one).mpr h1

/-- For `0 ≤ f`, `sin (groverRudolphAngle f) = √(1 - f)`. -/
theorem sin_groverRudolphAngle {f : ℝ} (h0 : 0 ≤ f) :
    Real.sin (groverRudolphAngle f) = Real.sqrt (1 - f) := by
  unfold groverRudolphAngle
  rw [Real.sin_arccos, Real.sq_sqrt h0]

/-- Discretize a nonnegative integrable density `p` supported on `[xL, xU]` (with `∫ p = 1`) into
a `2 ^ n`-point `DiscreteDist n` by integrating over each dyadic cell. -/
noncomputable def DiscreteDist.ofDensity (p : ℝ → ℝ) (xL xU : ℝ) (n : ℕ)
    (hle : xL ≤ xU) (hp_nonneg : ∀ x ∈ Set.Icc xL xU, 0 ≤ p x)
    (hp_int : IntervalIntegrable p volume xL xU)
    (hp_one : ∫ x in xL..xU, p x = 1) : DiscreteDist n where
  prob i := ∫ x in dyadicLeft xL xU n i.val..dyadicRight xL xU n i.val, p x
  nonneg i := by
    have hstep : 0 ≤ (xU - xL) / (2 ^ n : ℝ) := div_nonneg (sub_nonneg.mpr hle) (by positivity)
    have hlo : xL ≤ dyadicLeft xL xU n i.val := by
      unfold dyadicLeft
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hstep]
    have hhi : dyadicRight xL xU n i.val ≤ xU := by
      unfold dyadicRight
      have hi : ((i.val + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast i.isLt
      have hmul : ((i.val + 1 : ℕ) : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) ≤
          (2 ^ n : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) := mul_le_mul_of_nonneg_right hi hstep
      have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ h2] at hmul
      linarith
    have hlr : dyadicLeft xL xU n i.val ≤ dyadicRight xL xU n i.val := by
      unfold dyadicLeft dyadicRight
      push_cast
      linarith
    exact intervalIntegral.integral_nonneg hlr fun x hx ↦
      hp_nonneg x ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩
  sum_eq_one := by
    let a : ℕ → ℝ := dyadicLeft xL xU n
    have hstep : 0 ≤ (xU - xL) / (2 ^ n : ℝ) := div_nonneg (sub_nonneg.mpr hle) (by positivity)
    have ha_mem : ∀ k ≤ 2 ^ n, a k ∈ Set.uIcc xL xU := by
      intro k hk
      rw [Set.uIcc_of_le hle]
      refine ⟨?_, ?_⟩
      · unfold a dyadicLeft
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hstep]
      · unfold a dyadicLeft
        have hk' : (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hk
        have hmul : (k : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) ≤
            (2 ^ n : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) := mul_le_mul_of_nonneg_right hk' hstep
        have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ h2] at hmul
        linarith
    have hsum :
        ∑ i : Fin (2 ^ n), ∫ x in dyadicLeft xL xU n i.val..dyadicRight xL xU n i.val, p x =
          ∑ k ∈ range (2 ^ n), ∫ x in a k..a (k + 1), p x := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hsum, intervalIntegral.sum_integral_adjacent_intervals]
    · have ha0 : a 0 = xL := by simp [a, dyadicLeft]
      have haN : a (2 ^ n) = xU := by
        unfold a dyadicLeft
        push_cast
        have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ h2]
        ring
      rw [ha0, haN, hp_one]
    · intro k hk
      exact hp_int.mono_set (Set.uIcc_subset_uIcc (ha_mem k (le_of_lt hk)) (ha_mem (k + 1) hk))

/-- Point mass of `DiscreteDist.ofDensity` on the `i`-th dyadic subinterval. -/
theorem DiscreteDist.ofDensity_prob (p : ℝ → ℝ) (xL xU : ℝ) (n : ℕ)
    (hle : xL ≤ xU) (hp_nonneg : ∀ x ∈ Set.Icc xL xU, 0 ≤ p x)
    (hp_int : IntervalIntegrable p volume xL xU)
    (hp_one : ∫ x in xL..xU, p x = 1) (i : Fin (2 ^ n)) :
    (DiscreteDist.ofDensity p xL xU n hle hp_nonneg hp_int hp_one).prob i =
      ∫ x in (xL + (i.val : ℝ) * ((xU - xL) / (2 ^ n : ℝ)))..
        (xL + ((i.val + 1 : ℕ) : ℝ) * ((xU - xL) / (2 ^ n : ℝ))), p x := by
  rfl

/-- For a density-discretized distribution, every dyadic block mass at level `m ≤ n` equals the
exact continuous integral over `[dyadicLeft xL xU m j, dyadicRight xL xU m j]`. -/
theorem DiscreteDist.ofDensity_blockMass (p : ℝ → ℝ) (xL xU : ℝ) (n : ℕ)
    (hle : xL ≤ xU) (hp_nonneg : ∀ x ∈ Set.Icc xL xU, 0 ≤ p x)
    (hp_int : IntervalIntegrable p volume xL xU)
    (hp_one : ∫ x in xL..xU, p x = 1)
    (m : ℕ) (hm : m ≤ n) (j : Fin (2 ^ m)) :
    (DiscreteDist.ofDensity p xL xU n hle hp_nonneg hp_int hp_one).blockMass m hm j =
      ∫ x in dyadicLeft xL xU m j.val..dyadicRight xL xU m j.val, p x := by
  let a : ℕ → ℝ := fun r ↦ dyadicLeft xL xU n (j.val * 2 ^ (n - m) + r)
  have hstep : 0 ≤ (xU - xL) / (2 ^ n : ℝ) := div_nonneg (sub_nonneg.mpr hle) (by positivity)
  have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hm]
  have ha_mem : ∀ r ≤ 2 ^ (n - m), a r ∈ Set.uIcc xL xU := by
    intro r hr
    rw [Set.uIcc_of_le hle]
    refine ⟨?_, ?_⟩
    · unfold a dyadicLeft
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j.val * 2 ^ (n - m) + r)) hstep]
    · unfold a dyadicLeft
      have hle' : j.val * 2 ^ (n - m) + r ≤ 2 ^ n := by
        have h1 : (j.val + 1) * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) :=
          Nat.mul_le_mul_right _ j.isLt
        rw [add_mul, one_mul, hpow] at h1
        omega
      have hk' : ((j.val * 2 ^ (n - m) + r : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hle'
      have hmul : ((j.val * 2 ^ (n - m) + r : ℕ) : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) ≤
          (2 ^ n : ℝ) * ((xU - xL) / (2 ^ n : ℝ)) := mul_le_mul_of_nonneg_right hk' hstep
      have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ h2] at hmul
      linarith
  have hsum :
      (DiscreteDist.ofDensity p xL xU n hle hp_nonneg hp_int hp_one).blockMass m hm j =
        ∑ r ∈ range (2 ^ (n - m)), ∫ x in a r..a (r + 1), p x := by
    unfold blockMass ofDensity
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [a, blockIdx, dyadicLeft, dyadicRight]
    congr 1
  rw [hsum, intervalIntegral.sum_integral_adjacent_intervals]
  · have h2m : (2 ^ m : ℝ) ≠ 0 := by positivity
    have hpowR : (2 ^ m : ℝ) * (2 ^ (n - m) : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hpow
    have ha0 : a 0 = dyadicLeft xL xU m j.val := by
      unfold a dyadicLeft
      push_cast
      rw [← hpowR]
      field_simp [h2m]
      ring
    have haEnd : a (2 ^ (n - m)) = dyadicRight xL xU m j.val := by
      unfold a dyadicLeft dyadicRight
      push_cast
      rw [← hpowR]
      field_simp [h2m]
    rw [ha0, haEnd]
  · intro r hr
    exact hp_int.mono_set (Set.uIcc_subset_uIcc (ha_mem r (le_of_lt hr)) (ha_mem (r + 1) hr))

/-- The uniform density `1` on `[0, 1]` is log-concave in the canonical `TauCeti.LogConcave`
sense. -/
theorem uniformDensity01_logConcave :
    TauCeti.LogConcave (fun x : ℝ ↦
      ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have heq : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ENNReal)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq]
  exact (convex_Icc (0 : ℝ) 1).logConcave_indicator 1

/-- The truncated exponential density `p(x) = (1 - e⁻¹)⁻¹ * e⁻ˣ` on `[0, 1]` is log-concave
in the canonical `TauCeti.LogConcave` sense. -/
theorem truncatedExpDensity01_logConcave :
    TauCeti.LogConcave (fun x : ℝ ↦
      ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator
        (fun t ↦ (1 - Real.exp (-1))⁻¹ * Real.exp (-t)) x)) := by
  have hc : 0 < (1 - Real.exp (-1))⁻¹ := by
    have hlt : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    exact inv_pos.mpr (sub_pos.mpr hlt)
  have heq :
      (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc (0 : ℝ) 1).indicator
        (fun t ↦ (1 - Real.exp (-1))⁻¹ * Real.exp (-t)) x)) =
      ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 - Real.exp (-1))⁻¹)) *
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, Pi.mul_apply, ENNReal.ofReal_mul hc.le]
    · simp [Set.indicator_of_notMem hx]
  rw [heq]
  refine TauCeti.LogConcave.mul ((convex_Icc (0 : ℝ) 1).logConcave_indicator _) ?_
  rw [TauCeti.logConcave_ofReal_exp_iff]
  have hneg : (Neg.neg : ℝ → ℝ) = (fun _ : ℝ ↦ (0 : ℝ)) - id := by
    funext x; simp
  rw [hneg]
  exact (concaveOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))).sub
    (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ)))

/-! ### Quantum state encoding and Grover-Rudolph unitary circuits -/

/-- The `n`-qubit quantum state `|ψ_n⟩ = ∑_{i ∈ {0,1}^n} √(p_i) |i⟩`
represented on `Cslib.Quantum.Qubits n`. -/
noncomputable def amplitudeState {n : ℕ} (p : DiscreteDist n) : Qubits n :=
  WithLp.toLp 2 fun x : BitString n ↦ (Real.sqrt (p.prob (BitString.equivFin n x)) : ℂ)

/-- Coordinate evaluation of `amplitudeState`. -/
theorem amplitudeState_ofLp {n : ℕ} (p : DiscreteDist n) (x : BitString n) :
    (amplitudeState p).ofLp x = (Real.sqrt (p.prob (BitString.equivFin n x)) : ℂ) := by
  rfl

/-- Expansion of `amplitudeState` in the computational basis `Cslib.Quantum.ket`. -/
theorem amplitudeState_eq_sum_ket {n : ℕ} (p : DiscreteDist n) :
    amplitudeState p =
      ∑ x : BitString n, (Real.sqrt (p.prob (BitString.equivFin n x)) : ℂ) • ket x := by
  rw [← sum_smul_ket (amplitudeState p)]
  rfl

/-- `amplitudeState p` is a normalized unit vector in `Cslib.Quantum.Qubits n`. -/
theorem norm_amplitudeState {n : ℕ} (p : DiscreteDist n) : ‖amplitudeState p‖ = 1 := by
  have hsq : ‖amplitudeState p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : BitString n,
        ‖(amplitudeState p).ofLp x‖ ^ 2 = p.prob (BitString.equivFin n x) := by
      intro x
      rw [amplitudeState_ofLp, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (p.nonneg _)]
    simp_rw [hterm]
    rw [Equiv.sum_comp (BitString.equivFin n) p.prob, p.sum_eq_one]
  nlinarith [norm_nonneg (amplitudeState p)]

/-- Measuring `amplitudeState p` in the computational basis recovers the discrete probability
distribution `p` (`Cslib.Quantum.measure`). -/
theorem measure_amplitudeState {n : ℕ} (p : DiscreteDist n) (x : BitString n) :
    Cslib.Quantum.measure (amplitudeState p) (norm_amplitudeState p) x =
      ENNReal.ofReal (p.prob (BitString.equivFin n x)) := by
  rw [Cslib.Quantum.measure_apply, amplitudeState_ofLp, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (p.nonneg _)]

/-- Single-qubit real rotation matrix `R_y(θ)` mapping `|0⟩ ↦ cos θ |0⟩ + sin θ |1⟩`
(Fig. `\label{f1}` and `\label{eqn110}`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos θ : ℂ)
    | false, true => -(Real.sin θ : ℂ)
    | true, false => (Real.sin θ : ℂ)
    | true, true => (Real.cos θ : ℂ)

/-- `ryMatrix θ` is unitary for every angle `θ : ℝ`. -/
theorem ryMatrix_mem_unitaryGroup (θ : ℝ) : ryMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext b c
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_bool, ryMatrix]
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      Complex.conj_ofReal, map_neg]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Multi-controlled `R_y` unitary matrix on `m + 1` qubits acting on target qubit `0` with
rotation angle `θ (equivFin m (Fin.tail x))` controlled on the `m`-qubit register `Fin.tail x`
(Fig. `\label{f1}(b)` and `\label{eqn110}`). -/
noncomputable def controlledRyMatrix {m : ℕ} (θ : Fin (2 ^ m) → ℝ) :
    Matrix (BitString (m + 1)) (BitString (m + 1)) ℂ :=
  fun y x ↦
    if Fin.tail y = Fin.tail x then
      ryMatrix (θ (BitString.equivFin m (Fin.tail x))) (y 0) (x 0)
    else 0

private theorem sum_bitString_succ {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : BitString (m + 1) → M) :
    ∑ x : BitString (m + 1), f x = ∑ b : Bool, ∑ t : BitString m, f (Fin.cons b t) := by
  calc ∑ x : BitString (m + 1), f x
      = ∑ p : Bool × BitString m, f (Fin.cons p.1 p.2) :=
        Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool).symm f _ fun x ↦ by
          simp [Fin.consEquiv]
    _ = ∑ b : Bool, ∑ t : BitString m, f (Fin.cons b t) := Fintype.sum_prod_type _

/-- `controlledRyMatrix θ` is unitary for every family of angles `θ : Fin (2 ^ m) → ℝ`. -/
theorem controlledRyMatrix_mem_unitaryGroup {m : ℕ} (θ : Fin (2 ^ m) → ℝ) :
    controlledRyMatrix θ ∈ Matrix.unitaryGroup (BitString (m + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  rw [sum_bitString_succ]
  by_cases htail : Fin.tail y = Fin.tail x
  · have hinner : ∀ b : Bool,
        ∑ t : BitString m,
            star (controlledRyMatrix θ (Fin.cons b t) y) *
              controlledRyMatrix θ (Fin.cons b t) x =
          star (ryMatrix (θ (BitString.equivFin m (Fin.tail x))) b (y 0)) *
            ryMatrix (θ (BitString.equivFin m (Fin.tail x))) b (x 0) := by
      intro b
      rw [Finset.sum_eq_single (Fin.tail x)]
      · simp [controlledRyMatrix, htail]
      · intro t _ hne
        simp [controlledRyMatrix, hne]
      · intro habs; exact absurd (mem_univ _) habs
    simp_rw [hinner]
    have hunit := Matrix.mem_unitaryGroup_iff'.mp
      (ryMatrix_mem_unitaryGroup (θ (BitString.equivFin m (Fin.tail x))))
    have hentry := congr_fun (congr_fun hunit (y 0)) (x 0)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
    rw [hentry]
    by_cases h0 : y 0 = x 0
    · have hyx : y = x := by
        ext i
        refine Fin.cases h0 (fun j ↦ ?_) i
        exact congr_fun htail j
      simp [hyx]
    · have hyx : y ≠ x := fun h ↦ h0 (congr_fun h 0)
      simp [h0, hyx]
  · have hyx : y ≠ x := fun h ↦ htail (congr_arg Fin.tail h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
    refine sum_eq_zero fun b _ ↦ sum_eq_zero fun t _ ↦ ?_
    unfold controlledRyMatrix
    simp only [Fin.tail_cons]
    by_cases hty : t = Fin.tail y
    · simp only [hty, htail, ↓reduceIte, mul_zero]
    · simp only [hty, ↓reduceIte, star_zero, zero_mul]

/-- Unitary operator on `Cslib.Quantum.Qubits (m + 1)` realizing `controlledRyMatrix θ`. -/
noncomputable def controlledRyUnitary {m : ℕ} (θ : Fin (2 ^ m) → ℝ) :
    Qubits (m + 1) ≃ₗᵢ[ℂ] Qubits (m + 1) :=
  unitaryEquiv ⟨controlledRyMatrix θ, controlledRyMatrix_mem_unitaryGroup θ⟩

/-- Append a freshly initialized ancilla qubit `|0⟩` at index `0` to an `m`-qubit state `ψ`. -/
noncomputable def addAncillaZero {m : ℕ} (ψ : Qubits m) : Qubits (m + 1) :=
  WithLp.toLp 2 fun x : BitString (m + 1) ↦ if x 0 = false then ψ.ofLp (Fin.tail x) else 0

/-- One iteration of the Grover-Rudolph method: append an ancilla qubit `|0⟩` and apply
`controlledRyUnitary θ` (`\label{eqn110}`, Fig. `\label{f1}`). -/
noncomputable def groverRudolphStep {m : ℕ} (θ : Fin (2 ^ m) → ℝ) (ψ : Qubits m) :
    Qubits (m + 1) :=
  controlledRyUnitary θ (addAncillaZero ψ)

/-- Coordinate formula for one Grover-Rudolph step on a bitstring `Fin.cons b z`. -/
theorem groverRudolphStep_ofLp {m : ℕ} (θ : Fin (2 ^ m) → ℝ) (ψ : Qubits m)
    (b : Bool) (z : BitString m) :
    (groverRudolphStep θ ψ).ofLp (Fin.cons b z) =
      (if b then (Real.sin (θ (BitString.equivFin m z)) : ℂ)
       else (Real.cos (θ (BitString.equivFin m z)) : ℂ)) * ψ.ofLp z := by
  unfold groverRudolphStep controlledRyUnitary
  rw [unitaryEquiv_apply, Matrix.mulVec]
  simp only [dotProduct]
  rw [sum_bitString_succ, Fintype.sum_bool]
  have htrue :
      ∑ t : BitString m,
          controlledRyMatrix θ (Fin.cons b z) (Fin.cons true t) *
            (addAncillaZero ψ).ofLp (Fin.cons true t) = 0 :=
    sum_eq_zero fun t _ ↦ by simp [addAncillaZero]
  rw [htrue, zero_add, Finset.sum_eq_single z]
  · cases b <;> simp [controlledRyMatrix, ryMatrix, addAncillaZero]
  · intro t _ hne
    have hneq : z ≠ t := hne.symm
    simp [controlledRyMatrix, hneq]
  · intro habs; exact absurd (mem_univ _) habs

/-- Action of a Grover-Rudolph step on a computational basis state `|z⟩`:
`|z⟩|0⟩ ↦ cos(θ_z) |0, z⟩ + sin(θ_z) |1, z⟩`. -/
theorem groverRudolphStep_ket {m : ℕ} (θ : Fin (2 ^ m) → ℝ) (z : BitString m) :
    groverRudolphStep θ (ket z) =
      (Real.cos (θ (BitString.equivFin m z)) : ℂ) • ket (Fin.cons false z) +
      (Real.sin (θ (BitString.equivFin m z)) : ℂ) • ket (Fin.cons true z) := by
  ext x
  obtain ⟨b, t, rfl⟩ : ∃ b t, x = Fin.cons b t := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  rw [groverRudolphStep_ofLp]
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases ht : t = z
  · subst ht
    cases b <;> simp
  · have hneF : Fin.cons (α := fun _ ↦ Bool) b t ≠ Fin.cons (α := fun _ ↦ Bool) false z := by
      intro h
      have := congr_arg (Fin.tail : BitString (m + 1) → BitString m) h
      simp only [Fin.tail_cons] at this
      exact ht this
    have hneT : Fin.cons (α := fun _ ↦ Bool) b t ≠ Fin.cons (α := fun _ ↦ Bool) true z := by
      intro h
      have := congr_arg (Fin.tail : BitString (m + 1) → BitString m) h
      simp only [Fin.tail_cons] at this
      exact ht this
    simp [ht, hneF, hneT]

/-- First Grover-Rudolph iteration (Fig. `\label{f1}(a)`): prepares
`cos θ₀ |0⟩ + sin θ₀ |1⟩` on a single qubit. -/
theorem groverRudolphStep_first (θ₀ : ℝ) :
    groverRudolphStep (m := 0) (fun _ ↦ θ₀) (ket (fun _ : Fin 0 ↦ false)) =
      (Real.cos θ₀ : ℂ) • ket (fun _ : Fin 1 ↦ false) +
      (Real.sin θ₀ : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
  rw [groverRudolphStep_ket]
  have h0 : Fin.cons false (fun _ : Fin 0 ↦ false) = (fun _ : Fin 1 ↦ false) := by
    ext i; fin_cases i; rfl
  have h1 : Fin.cons true (fun _ : Fin 0 ↦ false) = (fun _ : Fin 1 ↦ true) := by
    ext i; fin_cases i; rfl
  rw [h0, h1]

/-- Iterative `n`-step Grover-Rudolph state preparation starting from the `0`-qubit vacuum
state `|⟩` and applying `groverRudolphStep` for `m = 0, 1, ..., n - 1`. -/
noncomputable def groverRudolphPrepare :
    ∀ {n : ℕ}, (∀ m : Fin n, Fin (2 ^ m.val) → ℝ) → Qubits n
  | 0, _ => ket (fun _ : Fin 0 ↦ false)
  | n + 1, θ =>
      groverRudolphStep (θ (Fin.last n)) (groverRudolphPrepare fun m ↦ θ m.castSucc)

/-- Exact Grover-Rudolph rotation angles `θ^{(m)}_j = arccos √(f^{(m)}(j))`
for a `2 ^ n`-point discrete distribution `p`. -/
noncomputable def exactAngles {n : ℕ} (p : DiscreteDist n) (m : Fin n) (j : Fin (2 ^ m.val)) :
    ℝ :=
  groverRudolphAngle (p.dyadicFraction m.val m.isLt j)

private theorem groverRudolphPrepare_prefix_eq {n : ℕ} (p : DiscreteDist n) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : BitString k),
      (groverRudolphPrepare (fun m : Fin k ↦ exactAngles p ⟨m.val, lt_of_lt_of_le m.isLt hk⟩)).ofLp
          x =
        (Real.sqrt (p.blockMass k hk (BitString.equivFin k x)) : ℂ)
  | 0, hk, x => by
    have hx : x = fun _ : Fin 0 ↦ false := Subsingleton.elim _ _
    subst hx
    simp only [groverRudolphPrepare, ket_apply, ↓reduceIte, p.blockMass_zero, Real.sqrt_one,
      Complex.ofReal_one]
  | k + 1, hk, x => by
    obtain ⟨b, z, rfl⟩ : ∃ b z, x = Fin.cons b z := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    simp only [groverRudolphPrepare, Fin.val_last]
    rw [groverRudolphStep_ofLp]
    simp only [Fin.val_castSucc]
    rw [groverRudolphPrepare_prefix_eq p k (Nat.le_of_succ_le hk) z]
    set j : Fin (2 ^ k) := BitString.equivFin k z
    have hfrac := p.dyadicFraction_mem_Icc k hk j
    have hidx : (BitString.equivFin (k + 1) (Fin.cons b z) : ℕ) = b.toNat + 2 * j.val :=
      BitString.val_equivFin_cons b z
    have hP : 0 ≤ p.blockMass k (Nat.le_of_succ_le hk) j := p.blockMass_nonneg _ _ _
    have hsplit := p.blockMass_split k hk j
    have hL : 0 ≤ p.blockMass (k + 1) hk ⟨2 * j.val, by rw [pow_succ']; omega⟩ :=
      p.blockMass_nonneg _ _ _
    have hR : 0 ≤ p.blockMass (k + 1) hk ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ :=
      p.blockMass_nonneg _ _ _
    by_cases hP0 : p.blockMass k (Nat.le_of_succ_le hk) j = 0
    · have hL0 : p.blockMass (k + 1) hk ⟨2 * j.val, by rw [pow_succ']; omega⟩ = 0 := by linarith
      have hR0 : p.blockMass (k + 1) hk ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ = 0 := by
        linarith
      rw [hP0, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
      have hchild : p.blockMass (k + 1) hk (BitString.equivFin (k + 1) (Fin.cons b z)) = 0 := by
        cases b
        · have heq : BitString.equivFin (k + 1) (Fin.cons false z) =
              ⟨2 * j.val, by rw [pow_succ']; omega⟩ := by
            ext; simpa using hidx
          rw [heq, hL0]
        · have heq : BitString.equivFin (k + 1) (Fin.cons true z) =
              ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ := by
            ext; simp only [hidx, Bool.toNat_true]; omega
          rw [heq, hR0]
      rw [hchild, Real.sqrt_zero, Complex.ofReal_zero]
    · have hPpos : 0 < p.blockMass k (Nat.le_of_succ_le hk) j := lt_of_le_of_ne hP (Ne.symm hP0)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, exactAngles]
        rw [cos_groverRudolphAngle hfrac.2, ← Complex.ofReal_mul]
        congr 1
        rw [DiscreteDist.dyadicFraction, ite_eq_right_iff.mpr fun h ↦ absurd h hP0,
          Real.sqrt_div hL, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hPpos)]
        congr 2
        ext
        simpa using hidx.symm
      · simp only [↓reduceIte, exactAngles]
        rw [sin_groverRudolphAngle hfrac.1, ← Complex.ofReal_mul]
        congr 1
        rw [DiscreteDist.dyadicFraction, ite_eq_right_iff.mpr fun h ↦ absurd h hP0]
        have h1sub :
            1 - p.blockMass (k + 1) hk ⟨2 * j.val, by rw [pow_succ']; omega⟩ /
                p.blockMass k (Nat.le_of_succ_le hk) j =
              p.blockMass (k + 1) hk ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ /
                p.blockMass k (Nat.le_of_succ_le hk) j := by
          field_simp [hP0]
          linarith
        rw [h1sub, Real.sqrt_div hR, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hPpos)]
        congr 2
        ext
        simp only [hidx, Bool.toNat_true]
        omega

/-- **Exact Grover-Rudolph preparation**: applying the `n` unitary
Grover-Rudolph steps with exact angles `exactAngles p` prepares `amplitudeState p`. -/
theorem groverRudolphPrepare_exact {n : ℕ} (p : DiscreteDist n) :
    groverRudolphPrepare (exactAngles p) = amplitudeState p := by
  ext x
  rw [groverRudolphPrepare_prefix_eq p n le_rfl x, p.blockMass_self, amplitudeState_ofLp]

/-- Grover-Rudolph angles with an error `εL` in ONLY the first iteration (`m = 0`), while all
subsequent iterations `m ≥ 1` use the exact angles of `p`. -/
noncomputable def erroneousAngles {n : ℕ} (p : DiscreteDist (n + 1)) (εL : ℝ)
    (m : Fin (n + 1)) (j : Fin (2 ^ m.val)) : ℝ :=
  if m.val = 0 then groverRudolphAngle (p.leftMass + εL) else exactAngles p m j

private theorem blockMass_erroneousDist {n : ℕ} (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) (j : Fin (2 ^ m)) :
    (p.erroneousDist εL hl hr h0 h1).blockMass m hmn j =
      if j.val < 2 ^ (m - 1) then
        p.blockMass m hmn j * ((p.leftMass + εL) / p.leftMass)
      else
        p.blockMass m hmn j * ((1 - p.leftMass - εL) / (1 - p.leftMass)) := by
  have hpow : 2 ^ (m - 1) * 2 ^ (n + 1 - m) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  unfold DiscreteDist.blockMass
  split_ifs with hj
  · rw [Finset.sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    have hlt : (DiscreteDist.blockIdx hmn j r).val < 2 ^ n := by
      simp only [DiscreteDist.blockIdx]
      have h1' : (j.val + 1) * 2 ^ (n + 1 - m) ≤ 2 ^ (m - 1) * 2 ^ (n + 1 - m) :=
        Nat.mul_le_mul_right _ hj
      rw [add_mul, one_mul, hpow] at h1'
      omega
    simp [DiscreteDist.erroneousDist, hlt, mul_div_assoc]
  · rw [Finset.sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    have hge : ¬ (DiscreteDist.blockIdx hmn j r).val < 2 ^ n := by
      simp only [DiscreteDist.blockIdx]
      have h1' : 2 ^ (m - 1) * 2 ^ (n + 1 - m) ≤ j.val * 2 ^ (n + 1 - m) :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt hj)
      rw [hpow] at h1'
      omega
    simp [DiscreteDist.erroneousDist, hge, mul_div_assoc]

/-- **Derivation of Eq. `\label{neweqn20}` from the Grover-Rudolph circuit**:
replacing only the first Grover-Rudolph rotation angle by `arccos √(p_l + εL)` (while keeping
all subsequent iterations `m = 1, ..., n` exact) produces the exact erroneous state
`amplitudeState (p.erroneousDist εL ...)`. -/
theorem groverRudolphPrepare_firstStepError {n : ℕ} (p : DiscreteDist (n + 1)) (εL : ℝ)
    (hl : 0 < p.leftMass) (hr : p.leftMass < 1)
    (h0 : 0 ≤ p.leftMass + εL) (h1 : p.leftMass + εL ≤ 1) :
    groverRudolphPrepare (erroneousAngles p εL) =
      amplitudeState (p.erroneousDist εL hl hr h0 h1) := by
  let q := p.erroneousDist εL hl hr h0 h1
  have hprefix :
      ∀ (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) (x : BitString k),
        (groverRudolphPrepare
          (fun m : Fin k ↦ erroneousAngles p εL ⟨m.val, lt_of_lt_of_le m.isLt hkn⟩)).ofLp x =
          (Real.sqrt (q.blockMass k hkn (BitString.equivFin k x)) : ℂ) := by
    intro k hk hkn
    induction k with
    | zero => omega
    | succ k ih =>
      intro x
      obtain ⟨b, z, rfl⟩ : ∃ b z, x = Fin.cons b z :=
        ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hz : z = fun _ : Fin 0 ↦ false := Subsingleton.elim _ _
        subst hz
        simp only [groverRudolphPrepare, Fin.val_last]
        rw [groverRudolphStep_ofLp]
        simp only [ket_apply, ↓reduceIte, mul_one, erroneousAngles]
        have hidx : (BitString.equivFin 1 (Fin.cons b fun _ : Fin 0 ↦ false) : ℕ) = b.toNat := by
          simpa using BitString.val_equivFin_cons b (fun _ : Fin 0 ↦ false)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [cos_groverRudolphAngle h1]
          congr 1
          have heq : BitString.equivFin 1 (Fin.cons false fun _ : Fin 0 ↦ false) =
              ⟨0, by norm_num⟩ := by ext; simpa using hidx
          rw [heq, blockMass_erroneousDist p εL hl hr h0 h1 le_rfl hkn]
          simp only [Nat.sub_self, pow_zero, Nat.zero_lt_one, ↓reduceIte, p.blockMass_one_zero]
          field_simp [hl.ne']
        · simp only [↓reduceIte]
          rw [sin_groverRudolphAngle h0]
          congr 1
          have heq : BitString.equivFin 1 (Fin.cons true fun _ : Fin 0 ↦ false) =
              ⟨1, by norm_num⟩ := by ext; simpa using hidx
          rw [heq, blockMass_erroneousDist p εL hl hr h0 h1 le_rfl hkn]
          simp only [Nat.sub_self, pow_zero, lt_self_iff_false, ↓reduceIte, p.blockMass_one_one]
          have hrne : 1 - p.leftMass ≠ 0 := (sub_pos.mpr hr).ne'
          field_simp [hrne]
          congr 1
          ring
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        simp only [groverRudolphPrepare, Fin.val_last]
        rw [groverRudolphStep_ofLp]
        simp only [Fin.val_castSucc]
        rw [ih hk1 (Nat.le_of_succ_le hkn) z]
        set j : Fin (2 ^ k) := BitString.equivFin k z
        have hangle :
            erroneousAngles p εL ⟨k, hkn⟩ j = exactAngles p ⟨k, hkn⟩ j := by
          simp [erroneousAngles, hk0]
        rw [hangle]
        have hfrac := p.dyadicFraction_mem_Icc k hkn j
        have hidx : (BitString.equivFin (k + 1) (Fin.cons b z) : ℕ) = b.toNat + 2 * j.val :=
          BitString.val_equivFin_cons b z
        have hqParent := blockMass_erroneousDist p εL hl hr h0 h1 hk1 (Nat.le_of_succ_le hkn) j
        have hqChild := blockMass_erroneousDist p εL hl hr h0 h1 (by omega) hkn
          (BitString.equivFin (k + 1) (Fin.cons b z))
        have hside :
            (BitString.equivFin (k + 1) (Fin.cons b z)).val < 2 ^ (k + 1 - 1) ↔
              j.val < 2 ^ (k - 1) := by
          have hkpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          simp only [Nat.add_sub_cancel, hidx, hkpow]
          cases b
          · simp
          · simp only [Bool.toNat_true]; omega
        have hP : 0 ≤ p.blockMass k (Nat.le_of_succ_le hkn) j := p.blockMass_nonneg _ _ _
        have hsplit := p.blockMass_split k hkn j
        have hL : 0 ≤ p.blockMass (k + 1) hkn ⟨2 * j.val, by rw [pow_succ']; omega⟩ :=
          p.blockMass_nonneg _ _ _
        have hR : 0 ≤ p.blockMass (k + 1) hkn ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ :=
          p.blockMass_nonneg _ _ _
        have hchild_eq :
            p.blockMass (k + 1) hkn (BitString.equivFin (k + 1) (Fin.cons b z)) =
              if b then p.blockMass (k + 1) hkn ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩
              else p.blockMass (k + 1) hkn ⟨2 * j.val, by rw [pow_succ']; omega⟩ := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; ext; simpa using hidx
          · simp only [↓reduceIte]
            congr 1; ext; simp only [hidx, Bool.toNat_true]; omega
        by_cases hP0 : p.blockMass k (Nat.le_of_succ_le hkn) j = 0
        · have hL0 : p.blockMass (k + 1) hkn ⟨2 * j.val, by rw [pow_succ']; omega⟩ = 0 := by
            linarith
          have hR0 : p.blockMass (k + 1) hkn ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ = 0 := by
            linarith
          have hqP0 : q.blockMass k (Nat.le_of_succ_le hkn) j = 0 := by
            rw [hqParent, hP0]; split_ifs <;> simp
          have hqC0 : q.blockMass (k + 1) hkn (BitString.equivFin (k + 1) (Fin.cons b z)) = 0 := by
            rw [hqChild, hchild_eq]
            cases b <;> simp [hL0, hR0]
          rw [hqP0, hqC0, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
        · have hPpos : 0 < p.blockMass k (Nat.le_of_succ_le hkn) j :=
            lt_of_le_of_ne hP (Ne.symm hP0)
          have hscale_nonneg :
              ∀ c : ℝ, 0 ≤ c →
                (if b then Real.sqrt (1 - p.dyadicFraction k hkn j)
                 else Real.sqrt (p.dyadicFraction k hkn j)) *
                  Real.sqrt (p.blockMass k (Nat.le_of_succ_le hkn) j * c) =
                  Real.sqrt (p.blockMass (k + 1) hkn (BitString.equivFin (k + 1) (Fin.cons b z)) *
                    c) := by
            intro c hc
            rw [Real.sqrt_mul hP, ← mul_assoc, hchild_eq]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [DiscreteDist.dyadicFraction, ite_eq_right_iff.mpr fun h ↦ absurd h hP0,
                Real.sqrt_div hL, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hPpos),
                ← Real.sqrt_mul hL]
            · simp only [↓reduceIte]
              rw [DiscreteDist.dyadicFraction, ite_eq_right_iff.mpr fun h ↦ absurd h hP0]
              have h1sub :
                  1 - p.blockMass (k + 1) hkn ⟨2 * j.val, by rw [pow_succ']; omega⟩ /
                      p.blockMass k (Nat.le_of_succ_le hkn) j =
                    p.blockMass (k + 1) hkn ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩ /
                      p.blockMass k (Nat.le_of_succ_le hkn) j := by
                field_simp [hP0]
                linarith
              rw [h1sub, Real.sqrt_div hR, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hPpos),
                ← Real.sqrt_mul hR]
          rw [hqParent, hqChild]
          have htrig :
              (if b then (Real.sin (exactAngles p ⟨k, hkn⟩ j) : ℂ)
               else (Real.cos (exactAngles p ⟨k, hkn⟩ j) : ℂ)) =
                Complex.ofReal (if b then Real.sqrt (1 - p.dyadicFraction k hkn j)
                  else Real.sqrt (p.dyadicFraction k hkn j)) := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, exactAngles,
                cos_groverRudolphAngle hfrac.2]
            · simp only [↓reduceIte, exactAngles, sin_groverRudolphAngle hfrac.1]
          rw [htrig, ← Complex.ofReal_mul]
          congr 1
          by_cases hj : j.val < 2 ^ (k - 1)
          · simp only [hj, hside.mpr hj, ↓reduceIte]
            exact hscale_nonneg _ (div_nonneg h0 hl.le)
          · simp only [hj, mt hside.mp hj, ↓reduceIte]
            exact hscale_nonneg _ (div_nonneg (by linarith) (sub_pos.mpr hr).le)
  ext x
  rw [hprefix (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl x, q.blockMass_self,
    amplitudeState_ofLp]

end Papers.arxiv_2101_02240

end
