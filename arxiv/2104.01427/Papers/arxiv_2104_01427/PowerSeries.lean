module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2104_01427.Equation

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power Series Solutions, Majorant Convergence, and Analytic Uniqueness

This module formalizes Section 3 of Swain, Sahoo, and Singh (`arXiv:2104.01427`), constructing the
explicit power series solution to the reduced fifth-order traveling-wave ODE `(2.17)` and the
nonlinear Gardner–Kawahara PDE `(1.2)`, proving positive radius of convergence via a geometric
majorant bound, establishing local ODE/PDE satisfaction and analytic uniqueness from initial
Taylor data `(c₀, c₁, c₂, c₃, c₄)`, and refuting the literal printed Eqs. `(25)` and `(26)`.

## Main declarations

- Recurrence and coefficients: `Papers.arxiv_2104_01427.nlgkSeriesStep`,
  `Papers.arxiv_2104_01427.nlgkSeriesCoeff`, `Papers.arxiv_2104_01427.nlgkSeriesCoeff_zero`,
  `Papers.arxiv_2104_01427.nlgkSeriesCoeff_five`,
  `Papers.arxiv_2104_01427.nlgkSeriesCoeff_add_five`.
- Geometric majorant and convergence radius: `Papers.arxiv_2104_01427.nlgkSeriesMajorantConst`,
  `Papers.arxiv_2104_01427.nlgkSeriesRate`, `Papers.arxiv_2104_01427.nlgkSeriesRadius`,
  `Papers.arxiv_2104_01427.pos_nlgkSeriesRadius`,
  `Papers.arxiv_2104_01427.abs_nlgkSeriesCoeff_le`.
- Analytic profile and PDE traveling wave: `Papers.arxiv_2104_01427.nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.nlgkSeriesWave`,
  `Papers.arxiv_2104_01427.hasFPowerSeriesOnBall_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.analyticAt_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.contDiffAt_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.iteratedDeriv_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.isNlgkOdeSolutionOn_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_nlgkSeriesWave`,
  `Papers.arxiv_2104_01427.eqOn_nlgkSeriesProfile_of_analytic`.
- Non-vacuity and source discrepancy witnesses:
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_nlgkSeriesWave_witness`,
  `Papers.arxiv_2104_01427.paperLiteralEq25`,
  `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_const`,
  `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_generic`,
  `Papers.arxiv_2104_01427.paperLiteralEq26Step`,
  `Papers.arxiv_2104_01427.paperLiteralEq26Step_ne_true`.

## Source correspondence

Cites `mat-template.tex`:
- Section 3 (`\label{NLGK:sec3}`, `\label{Eq 20}`–`\label{26}`, explicit series lines 229–238):
  `Papers.arxiv_2104_01427.nlgkSeriesStep`, `Papers.arxiv_2104_01427.nlgkSeriesCoeff`,
  `Papers.arxiv_2104_01427.nlgkSeriesProfile`, `Papers.arxiv_2104_01427.nlgkSeriesWave`,
  `Papers.arxiv_2104_01427.isNlgkOdeSolutionOn_nlgkSeriesProfile`,
  `Papers.arxiv_2104_01427.isNlgkSolutionOn_nlgkSeriesWave`,
  `Papers.arxiv_2104_01427.eqOn_nlgkSeriesProfile_of_analytic`.

## Source notes

- Section 3, Eq. `(25)` (line 220; also constant terms in Eqs. `(22)`–`(Eq 24)` lines 200, 209,
  215, and line 235): the printed numerator
  `c c_0 - a c_1 - \lambda c_0 c_1 - 6 \mu c_3 - \alpha c_0^2 c_1` replaces `c c_1` with `c c_0`
  and flips the sign of `+\alpha c_0^2 c_1`. Both discrepancies are witnessed by
  `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_const` and
  `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_generic`.
- Section 3, Eq. `(26)` (line 224; also `(Eq 24)` line 214 and line 236): omits the factor
  `\alpha` multiplying the cubic double sum
  `\sum_{k=0}^n \sum_{i=0}^k (n-k+1) c_{n-k+1} c_i c_{k-i}`
  (unlike Eq. `(23)` line 207, which includes `+\alpha`). Refuted for `n = 1` on a genuine
  nonconstant analytic NLGK solution in `Papers.arxiv_2104_01427.paperLiteralEq26Step_ne_true`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open Filter Finset Metric Set
open scoped ENNReal NNReal Topology

/-! ### Power series recurrence and prefix construction -/

/-- One-step coefficient recurrence (repaired Eq. `(26)` for all `n ≥ 0`) determining `f (n + 5)`
from the prefix `f 0, ..., f (n + 3)`. -/
def nlgkSeriesStep (a lam al mu be c : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((c - a) * (n + 1 : ℝ) * f (n + 1) -
      lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * f k * f (n - k + 1) +
      al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((n - k + 1 : ℕ) : ℝ) * f (n - k + 1) * f i * f (k - i) -
      mu * (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * f (n + 3)) /
    ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ) * be)

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesStep`. -/
lemma nlgkSeriesStep_def (a lam al mu be c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    nlgkSeriesStep a lam al mu be c f n =
      ((c - a) * (n + 1 : ℝ) * f (n + 1) -
          lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * f k * f (n - k + 1) +
          al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            ((n - k + 1 : ℕ) : ℝ) * f (n - k + 1) * f i * f (k - i) -
          mu * (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * f (n + 3)) /
        ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ) * be) :=
  rfl

/-- Base step `n = 0` of `nlgkSeriesStep` yields the repaired Eq. `(25)` coefficient formula
`((c - a) * f 1 - lam * f 0 * f 1 + al * f 0 ^ 2 * f 1 - 6 * mu * f 3) / (120 * be)`. -/
theorem nlgkSeriesStep_zero (a lam al mu be c : ℝ) (f : ℕ → ℝ) :
    nlgkSeriesStep a lam al mu be c f 0 =
      ((c - a) * f 1 - lam * f 0 * f 1 + al * f 0 ^ 2 * f 1 - 6 * mu * f 3) / (120 * be) := by
  rw [nlgkSeriesStep_def]
  simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, Nat.cast_one]
  ring

/-- Structural prefix recursion computing the NLGK Taylor sequence up to index `m + 4`. -/
def nlgkSeriesPrefix (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) : ℕ → (ℕ → ℝ)
  | 0 => fun k ↦
    if k = 0 then c₀ else if k = 1 then c₁ else if k = 2 then c₂
    else if k = 3 then c₃ else if k = 4 then c₄ else 0
  | m + 1 =>
    let prev := nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ m
    fun k ↦ if k = m + 5 then nlgkSeriesStep a lam al mu be c prev m else prev k

/-- Coefficient `cₙ` of the power series solution `U(z) = ∑ cₙ zⁿ` to the reduced fifth-order
traveling-wave ODE `(2.17)` with prescribed initial Taylor data `(c₀, c₁, c₂, c₃, c₄)`. -/
def nlgkSeriesCoeff (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) (n : ℕ) : ℝ :=
  nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ n n

private lemma nlgkSeriesPrefix_add_eq (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) (m k : ℕ)
    (hk : k ≤ m + 4) :
    ∀ d : ℕ, nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m + d) k =
      nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ m k
  | 0 => rfl
  | d + 1 => by
    have ih := nlgkSeriesPrefix_add_eq a lam al mu be c c₀ c₁ c₂ c₃ c₄ m k hk d
    have hne : k ≠ m + d + 5 := by omega
    simpa [nlgkSeriesPrefix, hne] using ih

private lemma nlgkSeriesPrefix_eq_coeff (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) {m k : ℕ}
    (hk : k ≤ m + 4) :
    nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ m k =
      nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ k := by
  by_cases hkm : k ≤ 4
  · have h1 := nlgkSeriesPrefix_add_eq a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0 k (by omega) m
    have h2 := nlgkSeriesPrefix_add_eq a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0 k (by omega) k
    simpa only [Nat.zero_add, nlgkSeriesCoeff] using h1.trans h2.symm
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have h1 := nlgkSeriesPrefix_add_eq a lam al mu be c c₀ c₁ c₂ c₃ c₄ (j + 1) (j + 5)
      (by omega) (m - (j + 1))
    have h2 := nlgkSeriesPrefix_add_eq a lam al mu be c c₀ c₁ c₂ c₃ c₄ (j + 1) (j + 5)
      (by omega) 4
    rw [show j + 1 + (m - (j + 1)) = m by omega] at h1
    rw [show j + 1 + 4 = j + 5 by omega] at h2
    exact h1.trans (h2.symm.trans rfl)

/-- `c₀` initial value of `nlgkSeriesCoeff`. -/
@[simp] theorem nlgkSeriesCoeff_zero (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0 = c₀ := rfl

/-- `c₁` initial value of `nlgkSeriesCoeff`. -/
@[simp] theorem nlgkSeriesCoeff_one (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 1 = c₁ := by
  rw [← nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m := 0) (k := 1) (by omega)]
  simp [nlgkSeriesPrefix]

/-- `c₂` initial value of `nlgkSeriesCoeff`. -/
@[simp] theorem nlgkSeriesCoeff_two (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 2 = c₂ := by
  rw [← nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m := 0) (k := 2) (by omega)]
  simp [nlgkSeriesPrefix]

/-- `c₃` initial value of `nlgkSeriesCoeff`. -/
@[simp] theorem nlgkSeriesCoeff_three (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 3 = c₃ := by
  rw [← nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m := 0) (k := 3) (by omega)]
  simp [nlgkSeriesPrefix]

/-- `c₄` initial value of `nlgkSeriesCoeff`. -/
@[simp] theorem nlgkSeriesCoeff_four (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 4 = c₄ := by
  rw [← nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m := 0) (k := 4) (by omega)]
  simp [nlgkSeriesPrefix]

/-- Recurrence relation (repaired Eq. `(26)`) satisfied by `nlgkSeriesCoeff` at index `n + 5`. -/
theorem nlgkSeriesCoeff_add_five (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) (n : ℕ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (n + 5) =
      nlgkSeriesStep a lam al mu be c
        (nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄) n := by
  rw [← nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (m := n + 1) (k := n + 5)
    (by omega)]
  simp only [nlgkSeriesPrefix, ↓reduceIte, nlgkSeriesStep_def]
  have hp : ∀ k ≤ n + 4,
      nlgkSeriesPrefix a lam al mu be c c₀ c₁ c₂ c₃ c₄ n k =
        nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ k := fun k hk ↦
    nlgkSeriesPrefix_eq_coeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ hk
  rw [hp (n + 1) (by omega), hp (n + 3) (by omega)]
  congr 1; congr 1; congr 1
  · congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
    rw [hp k (by omega), hp (n - k + 1) (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hi' : i ≤ k := Finset.mem_range_succ_iff.mp hi
    rw [hp (n - k + 1) (by omega), hp i (by omega), hp (k - i) (by omega)]

/-- Repaired Eq. `(25)`: explicit formula for `c₅` in terms of `(c₀, c₁, c₃)` and parameters. -/
theorem nlgkSeriesCoeff_five (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 5 =
      ((c - a) * c₁ - lam * c₀ * c₁ + al * c₀ ^ 2 * c₁ - 6 * mu * c₃) / (120 * be) := by
  have h5 := nlgkSeriesCoeff_add_five a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0
  rw [zero_add] at h5
  rw [h5, nlgkSeriesStep_zero, nlgkSeriesCoeff_zero, nlgkSeriesCoeff_one, nlgkSeriesCoeff_three]

/-! ### Geometric majorant bound and positive radius of convergence -/

/-- Majorant amplitude `M = 1 + max(|c₀|, |c₁|, |c₂|, |c₃|, |c₄|) ≥ 1`. -/
def nlgkSeriesMajorantConst (c₀ c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  1 + max |c₀| (max |c₁| (max |c₂| (max |c₃| |c₄|)))

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesMajorantConst`. -/
lemma nlgkSeriesMajorantConst_def (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ =
      1 + max |c₀| (max |c₁| (max |c₂| (max |c₃| |c₄|))) :=
  rfl

/-- `1 ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄`. -/
lemma one_le_nlgkSeriesMajorantConst (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    1 ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ := by
  rw [nlgkSeriesMajorantConst_def]
  have h0 : 0 ≤ max |c₀| (max |c₁| (max |c₂| (max |c₃| |c₄|))) :=
    le_max_of_le_left (abs_nonneg c₀)
  linarith

private lemma abs_init_le_majorantConst (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    |c₀| ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ∧
      |c₁| ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ∧
      |c₂| ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ∧
      |c₃| ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ∧
      |c₄| ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ := by
  rw [nlgkSeriesMajorantConst_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_max_left |c₀| (max |c₁| (max |c₂| (max |c₃| |c₄|)))]
  · linarith [le_trans (le_max_left |c₁| (max |c₂| (max |c₃| |c₄|))) (le_max_right |c₀| _)]
  · linarith [le_trans (le_trans (le_max_left |c₂| (max |c₃| |c₄|)) (le_max_right |c₁| _))
      (le_max_right |c₀| _)]
  · linarith [le_trans (le_trans (le_trans (le_max_left |c₃| |c₄|) (le_max_right |c₂| _))
      (le_max_right |c₁| _)) (le_max_right |c₀| _)]
  · linarith [le_trans (le_trans (le_trans (le_max_right |c₃| |c₄|) (le_max_right |c₂| _))
      (le_max_right |c₁| _)) (le_max_right |c₀| _)]

/-- Geometric growth base `ρ ≥ 1` bounding `|cₙ| ≤ M ρⁿ`. -/
def nlgkSeriesRate (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  let M := nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄
  1 + (|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) / |be|

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesRate`. -/
lemma nlgkSeriesRate_def (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄ =
      1 + (|c - a| + |lam| * nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ +
        |al| * nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ^ 2 + |mu|) / |be| :=
  rfl

/-- `1 ≤ nlgkSeriesRate`. -/
lemma one_le_nlgkSeriesRate (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    1 ≤ nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄ := by
  rw [nlgkSeriesRate_def]
  have hM_nonneg : 0 ≤ nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ :=
    zero_le_one.trans (one_le_nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄)
  have hnonneg : 0 ≤ (|c - a| + |lam| * nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ +
      |al| * nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ ^ 2 + |mu|) / |be| :=
    div_nonneg (by positivity) (abs_nonneg _)
  linarith

/-- Explicit positive radius of convergence `R = ρ⁻¹ > 0` for the NLGK power series solution. -/
def nlgkSeriesRadius (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  (nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)⁻¹

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesRadius`. -/
lemma nlgkSeriesRadius_def (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄ =
      (nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)⁻¹ :=
  rfl

/-- Positivity of the convergence radius `nlgkSeriesRadius`. -/
theorem pos_nlgkSeriesRadius (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    0 < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄ := by
  rw [nlgkSeriesRadius_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one
    (one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄))

/-- Geometric majorant bound `|cₙ| ≤ M * ρⁿ` for all `n : ℕ` whenever `β ≠ 0`. -/
theorem abs_nlgkSeriesCoeff_le (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) (n : ℕ) :
    |nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n| ≤
      nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄ *
        nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄ ^ n := by
  set M := nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄
  set ρ := nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄
  set coeff := nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄
  have hM : 1 ≤ M := one_le_nlgkSeriesMajorantConst c₀ c₁ c₂ c₃ c₄
  have hρ : 1 ≤ ρ := one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄
  have hM_nonneg : 0 ≤ M := by linarith
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hpow_mono : ∀ {i j : ℕ}, i ≤ j → ρ ^ i ≤ ρ ^ j := fun hij ↦
    pow_le_pow_right₀ hρ hij
  have hinit := abs_init_le_majorantConst c₀ c₁ c₂ c₃ c₄
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | _ | n
    · simpa [coeff] using hinit.1
    · simpa [coeff] using hinit.2.1.trans (by nlinarith)
    · simpa [coeff] using hinit.2.2.1.trans
        (le_mul_of_one_le_right hM_nonneg (one_le_pow₀ hρ))
    · simpa [coeff] using hinit.2.2.2.1.trans
        (le_mul_of_one_le_right hM_nonneg (one_le_pow₀ hρ))
    · simpa [coeff] using hinit.2.2.2.2.trans
        (le_mul_of_one_le_right hM_nonneg (one_le_pow₀ hρ))
    · dsimp only [coeff]
      rw [show n + 1 + 1 + 1 + 1 + 1 = n + 5 by omega, nlgkSeriesCoeff_add_five,
        nlgkSeriesStep_def, abs_div]
      set n1 : ℝ := (n + 1 : ℝ)
      set n2 : ℝ := (n + 2 : ℝ)
      set n3 : ℝ := (n + 3 : ℝ)
      set n4 : ℝ := (n + 4 : ℝ)
      set n5 : ℝ := (n + 5 : ℝ)
      set D : ℝ := n1 * n2 * n3 * n4 * n5 * |be|
      have hn1 : 1 ≤ n1 := by simp [n1]
      have hn2 : 2 ≤ n2 := by simp [n2]
      have hn3 : 3 ≤ n3 := by simp [n3]
      have hn4 : 4 ≤ n4 := by simp [n4]
      have hn5 : 5 ≤ n5 := by simp [n5]
      have hbe_pos : 0 < |be| := abs_pos.mpr hbe
      have hD_pos : 0 < D := by positivity
      have hden : |n1 * n2 * n3 * n4 * n5 * be| = D := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [hden, div_le_iff₀ hD_pos]
      have hT1 : |(c - a) * n1 * coeff (n + 1)| ≤
          (|c - a| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by
        have h1 : |(c - a) * n1 * coeff (n + 1)| = |c - a| * n1 * |coeff (n + 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < n1)]
        have hc := ih (n + 1) (by omega)
        have hle : |c - a| * n1 * |coeff (n + 1)| ≤ |c - a| * n1 * (M * ρ ^ (n + 4)) := by
          gcongr
          exact hc.trans (mul_le_mul_of_nonneg_left (hpow_mono (by omega)) hM_nonneg)
        have hmul : n1 ≤ n1 * n2 * n3 * n4 * n5 := by
          have h25 : 1 ≤ n2 * n3 * n4 * n5 := by
            calc (1 : ℝ) ≤ 2 * 3 * 4 * 5 := by norm_num
              _ ≤ n2 * n3 * n4 * n5 := by gcongr
          calc n1 = n1 * 1 := by ring
            _ ≤ n1 * (n2 * n3 * n4 * n5) := by gcongr
            _ = n1 * n2 * n3 * n4 * n5 := by ring
        rw [h1]
        refine hle.trans ?_
        calc |c - a| * n1 * (M * ρ ^ (n + 4))
            = (|c - a| * M * ρ ^ (n + 4)) * n1 := by ring
          _ ≤ (|c - a| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by gcongr
      have hT2 : |lam * ∑ k ∈ Finset.range (n + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1)| ≤
          (|lam| * M ^ 2 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by
        rw [abs_mul]
        have hsum : |∑ k ∈ Finset.range (n + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1)| ≤
            ∑ k ∈ Finset.range (n + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          gcongr
          · exact ih k (by omega)
          · exact ih (n - k + 1) (by omega)
        have hterm : ∑ k ∈ Finset.range (n + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1)) ≤
            M ^ 2 * ρ ^ (n + 4) * (n1 * n2 * n3 * n4 * n5) := by
          have hle1 : ∀ k ∈ Finset.range (n + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1)) ≤
              n1 * (M ^ 2 * ρ ^ (n + 4)) := by
            intro k hk
            have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
            have hpow : ρ ^ k * ρ ^ (n - k + 1) = ρ ^ (n + 1) := by
              rw [← pow_add, show k + (n - k + 1) = n + 1 by omega]
            have hnat : ((n - k + 1 : ℕ) : ℝ) ≤ n1 := by
              calc ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
                _ ≤ (n : ℝ) + 1 := by gcongr; exact_mod_cast Nat.sub_le n k
            have hpow_le : ρ ^ (n + 1) ≤ ρ ^ (n + 4) := hpow_mono (by omega)
            calc ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1))
                = ((n - k + 1 : ℕ) : ℝ) * (M ^ 2 * (ρ ^ k * ρ ^ (n - k + 1))) := by ring
              _ = ((n - k + 1 : ℕ) : ℝ) * (M ^ 2 * ρ ^ (n + 1)) := by rw [hpow]
              _ ≤ n1 * (M ^ 2 * ρ ^ (n + 4)) := by gcongr
          have hsum_le : ∑ k ∈ Finset.range (n + 1),
                ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1)) ≤
              M ^ 2 * ρ ^ (n + 4) * n1 ^ 2 := by
            calc ∑ k ∈ Finset.range (n + 1),
                  ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ k) * (M * ρ ^ (n - k + 1))
                ≤ ∑ _k ∈ Finset.range (n + 1), (n1 * (M ^ 2 * ρ ^ (n + 4))) :=
                  Finset.sum_le_sum hle1
              _ = (n + 1 : ℝ) * (n1 * (M ^ 2 * ρ ^ (n + 4))) := by simp
              _ = M ^ 2 * ρ ^ (n + 4) * n1 ^ 2 := by dsimp only [n1]; ring
          refine hsum_le.trans ?_
          have hfac : n1 ^ 2 ≤ n1 * n2 * n3 * n4 * n5 := by
            have hn12 : n1 ≤ n2 := by dsimp only [n1, n2]; linarith
            have h345 : 1 ≤ n3 * n4 * n5 := by
              calc (1 : ℝ) ≤ 3 * 4 * 5 := by norm_num
                _ ≤ n3 * n4 * n5 := by gcongr
            calc n1 ^ 2 = n1 * n1 * 1 := by ring
              _ ≤ n1 * n2 * (n3 * n4 * n5) := by gcongr
              _ = n1 * n2 * n3 * n4 * n5 := by ring
          gcongr
        calc |lam| * |∑ k ∈ Finset.range (n + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1)|
            ≤ |lam| * (M ^ 2 * ρ ^ (n + 4) * (n1 * n2 * n3 * n4 * n5)) :=
              mul_le_mul_of_nonneg_left (hsum.trans hterm) (abs_nonneg _)
          _ = (|lam| * M ^ 2 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by ring
      have hT3 : |al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)| ≤
          (|al| * M ^ 3 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by
        rw [abs_mul]
        have hsum : |∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)| ≤
            ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
          have hi' : i ≤ k := Finset.mem_range_succ_iff.mp hi
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          gcongr
          · exact ih (n - k + 1) (by omega)
          · exact ih i (by omega)
          · exact ih (k - i) (by omega)
        have hterm : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i)) ≤
            M ^ 3 * ρ ^ (n + 4) * (n1 * n2 * n3 * n4 * n5) := by
          have hle1 : ∀ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
              ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i)) ≤
              n1 * n2 * (M ^ 3 * ρ ^ (n + 4)) := by
            intro k hk
            have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
            have hle_i : ∀ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i)) ≤
                n1 * (M ^ 3 * ρ ^ (n + 4)) := by
              intro i hi
              have hi' : i ≤ k := Finset.mem_range_succ_iff.mp hi
              have hpow : ρ ^ (n - k + 1) * ρ ^ i * ρ ^ (k - i) = ρ ^ (n + 1) := by
                rw [← pow_add, ← pow_add, show n - k + 1 + i + (k - i) = n + 1 by omega]
              have hnat : ((n - k + 1 : ℕ) : ℝ) ≤ n1 := by
                calc ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
                  _ ≤ (n : ℝ) + 1 := by gcongr; exact_mod_cast Nat.sub_le n k
              have hpow_le : ρ ^ (n + 1) ≤ ρ ^ (n + 4) := hpow_mono (by omega)
              calc ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i))
                  = ((n - k + 1 : ℕ) : ℝ) * (M ^ 3 * (ρ ^ (n - k + 1) * ρ ^ i * ρ ^ (k - i))) := by
                    ring
                _ = ((n - k + 1 : ℕ) : ℝ) * (M ^ 3 * ρ ^ (n + 1)) := by rw [hpow]
                _ ≤ n1 * (M ^ 3 * ρ ^ (n + 4)) := by gcongr
            have hk2 : (k + 1 : ℝ) ≤ n2 := by
              have hle_nat : ((k + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : k + 1 ≤ n + 2)
              push_cast at hle_nat
              exact hle_nat
            calc ∑ i ∈ Finset.range (k + 1),
                  ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i))
                ≤ ∑ _i ∈ Finset.range (k + 1), (n1 * (M ^ 3 * ρ ^ (n + 4))) :=
                  Finset.sum_le_sum hle_i
              _ = (k + 1 : ℝ) * (n1 * (M ^ 3 * ρ ^ (n + 4))) := by simp
              _ ≤ n2 * (n1 * (M ^ 3 * ρ ^ (n + 4))) := by gcongr
              _ = n1 * n2 * (M ^ 3 * ρ ^ (n + 4)) := by ring
          have hsum_le : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i)) ≤
              M ^ 3 * ρ ^ (n + 4) * (n1 ^ 2 * n2) := by
            calc ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                  ((n - k + 1 : ℕ) : ℝ) * (M * ρ ^ (n - k + 1)) * (M * ρ ^ i) * (M * ρ ^ (k - i))
                ≤ ∑ _k ∈ Finset.range (n + 1), (n1 * n2 * (M ^ 3 * ρ ^ (n + 4))) :=
                  Finset.sum_le_sum hle1
              _ = (n + 1 : ℝ) * (n1 * n2 * (M ^ 3 * ρ ^ (n + 4))) := by simp
              _ = M ^ 3 * ρ ^ (n + 4) * (n1 ^ 2 * n2) := by dsimp only [n1]; ring
          refine hsum_le.trans ?_
          have hfac : n1 ^ 2 * n2 ≤ n1 * n2 * n3 * n4 * n5 := by
            have hn13 : n1 ≤ n3 := by dsimp only [n1, n3]; linarith
            have h45 : 1 ≤ n4 * n5 := by
              calc (1 : ℝ) ≤ 4 * 5 := by norm_num
                _ ≤ n4 * n5 := by gcongr
            calc n1 ^ 2 * n2 = (n1 * n2) * n1 * 1 := by ring
              _ ≤ (n1 * n2) * n3 * (n4 * n5) := by gcongr
              _ = n1 * n2 * n3 * n4 * n5 := by ring
          gcongr
        calc |al| * |∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)|
            ≤ |al| * (M ^ 3 * ρ ^ (n + 4) * (n1 * n2 * n3 * n4 * n5)) :=
              mul_le_mul_of_nonneg_left (hsum.trans hterm) (abs_nonneg _)
          _ = (|al| * M ^ 3 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by ring
      have hT4 : |mu * n1 * n2 * n3 * coeff (n + 3)| ≤
          (|mu| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by
        have h1 : |mu * n1 * n2 * n3 * coeff (n + 3)| = |mu| * n1 * n2 * n3 * |coeff (n + 3)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < n1),
            abs_of_pos (by linarith : 0 < n2), abs_of_pos (by linarith : 0 < n3)]
        have hc := ih (n + 3) (by omega)
        have hle : |mu| * n1 * n2 * n3 * |coeff (n + 3)| ≤
            |mu| * n1 * n2 * n3 * (M * ρ ^ (n + 4)) := by
          gcongr
          exact hc.trans (mul_le_mul_of_nonneg_left (hpow_mono (by omega)) hM_nonneg)
        have hfac : n1 * n2 * n3 ≤ n1 * n2 * n3 * n4 * n5 := by
          have h45 : 1 ≤ n4 * n5 := by
            calc (1 : ℝ) ≤ 4 * 5 := by norm_num
              _ ≤ n4 * n5 := by gcongr
          calc n1 * n2 * n3 = (n1 * n2 * n3) * 1 := by ring
            _ ≤ (n1 * n2 * n3) * (n4 * n5) := by gcongr
            _ = n1 * n2 * n3 * n4 * n5 := by ring
        rw [h1]
        refine hle.trans ?_
        calc |mu| * n1 * n2 * n3 * (M * ρ ^ (n + 4))
            = (|mu| * M * ρ ^ (n + 4)) * (n1 * n2 * n3) := by ring
          _ ≤ (|mu| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by gcongr
      have hnum : |(c - a) * n1 * coeff (n + 1) -
          lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1) +
          al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i) -
          mu * n1 * n2 * n3 * coeff (n + 3)| ≤
          ((|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) * M * ρ ^ (n + 4)) *
            (n1 * n2 * n3 * n4 * n5) := by
        have htri := abs_sub_le ((c - a) * n1 * coeff (n + 1) -
            lam * ∑ k ∈ Finset.range (n + 1),
              ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1) +
            al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
              ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i))
          0 (mu * n1 * n2 * n3 * coeff (n + 3))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        have htri2 := abs_add_le ((c - a) * n1 * coeff (n + 1) -
            lam * ∑ k ∈ Finset.range (n + 1),
              ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1))
          (al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
            ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i))
        have htri3 := abs_sub_le ((c - a) * n1 * coeff (n + 1)) 0
          (lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1))
        simp only [sub_zero, zero_sub, abs_neg] at htri3
        calc |(c - a) * n1 * coeff (n + 1) -
              lam * ∑ k ∈ Finset.range (n + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1) +
              al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i) -
              mu * n1 * n2 * n3 * coeff (n + 3)|
            ≤ |(c - a) * n1 * coeff (n + 1) -
                lam * ∑ k ∈ Finset.range (n + 1),
                  ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1) +
                al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                  ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)| +
              |mu * n1 * n2 * n3 * coeff (n + 3)| := htri
          _ ≤ (|(c - a) * n1 * coeff (n + 1) -
                lam * ∑ k ∈ Finset.range (n + 1),
                  ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1)| +
              |al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)|) +
              |mu * n1 * n2 * n3 * coeff (n + 3)| := by gcongr
          _ ≤ ((|(c - a) * n1 * coeff (n + 1)| +
                |lam * ∑ k ∈ Finset.range (n + 1),
                  ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1)|) +
              |al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i)|) +
              |mu * n1 * n2 * n3 * coeff (n + 3)| := by gcongr
          _ ≤ (((|c - a| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) +
                (|lam| * M ^ 2 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5)) +
              (|al| * M ^ 3 * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5)) +
              (|mu| * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by gcongr
          _ = ((|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) * M * ρ ^ (n + 4)) *
              (n1 * n2 * n3 * n4 * n5) := by ring
      have hrate : (|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) ≤ ρ * |be| := by
        have hρ_eq : ρ = 1 + (|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) / |be| := by
          dsimp only [ρ]
          rw [nlgkSeriesRate_def]
        have h1 : (|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) / |be| ≤ ρ := by linarith only [hρ_eq]
        exact (div_le_iff₀ hbe_pos).mp h1
      calc |(c - a) * n1 * coeff (n + 1) -
              lam * ∑ k ∈ Finset.range (n + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff k * coeff (n - k + 1) +
              al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
                ((n - k + 1 : ℕ) : ℝ) * coeff (n - k + 1) * coeff i * coeff (k - i) -
              mu * n1 * n2 * n3 * coeff (n + 3)|
          ≤ ((|c - a| + |lam| * M + |al| * M ^ 2 + |mu|) * M * ρ ^ (n + 4)) *
              (n1 * n2 * n3 * n4 * n5) := hnum
        _ ≤ ((ρ * |be|) * M * ρ ^ (n + 4)) * (n1 * n2 * n3 * n4 * n5) := by
            gcongr
        _ = M * ρ ^ (n + 5) * D := by rw [pow_succ]; ring

/-! ### General convergent power series calculus (analyticity, derivatives, Cauchy product) -/

private def derivSeq (k : ℕ) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + k).descFactorial k : ℝ) * d (n + k)

private lemma derivSeq_zero (d : ℕ → ℝ) (n : ℕ) : derivSeq 0 d n = d n := by
  simp [derivSeq]

private lemma derivSeq_succ (k : ℕ) (d : ℕ → ℝ) (n : ℕ) :
    derivSeq (k + 1) d n = (n + 1 : ℝ) * derivSeq k d (n + 1) := by
  rw [derivSeq, derivSeq, show n + (k + 1) = n + 1 + k by omega, Nat.descFactorial_succ]
  have hsub : n + 1 + k - k = n + 1 := by omega
  rw [hsub]
  push_cast
  ring

private lemma summable_norm_derivSeq_mul_pow {d : ℕ → ℝ} {M ρ z : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) (hz : |z| < ρ⁻¹) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖derivSeq k d n * z ^ n‖ := by
  have hρ_pos : 0 < ρ := by linarith
  have hq : ‖ρ * |z|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ρ * |z| < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hz hρ_pos
      _ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hs : Summable fun n : ℕ ↦
      (M * ρ ^ k * (k.factorial : ℝ)) * (((n + k).choose k : ℝ) * (ρ * |z|) ^ n) :=
    (summable_choose_mul_geometric_of_norm_lt_one k hq).mul_left _
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, derivSeq, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  calc (k.factorial : ℝ) * ((n + k).choose k : ℝ) * |d (n + k)| * |z| ^ n
      ≤ (k.factorial : ℝ) * ((n + k).choose k : ℝ) * (M * ρ ^ (n + k)) * |z| ^ n := by
        gcongr
        exact hd (n + k)
    _ = (M * ρ ^ k * (k.factorial : ℝ)) * (((n + k).choose k : ℝ) * (ρ * |z|) ^ n) := by
        rw [pow_add, mul_pow]
        ring

private lemma hasDerivAt_powerSeries_derivSeq {d : ℕ → ℝ} {M ρ z : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) (hz : |z| < ρ⁻¹) (k : ℕ) :
    HasDerivAt (fun w : ℝ ↦ ∑' n : ℕ, derivSeq k d n * w ^ n)
      (∑' n : ℕ, derivSeq (k + 1) d n * z ^ n) z := by
  have hρ_pos : 0 < ρ := by linarith
  let r : ℝ := (|z| + ρ⁻¹) / 2
  have hzr : |z| < r := by
    change |z| < (|z| + ρ⁻¹) / 2
    linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg z) hzr
  have hr_lt : r < ρ⁻¹ := by
    change (|z| + ρ⁻¹) / 2 < ρ⁻¹
    linarith
  set u : ℕ → ℝ := fun n ↦
    |derivSeq k d n| * (n : ℝ) * r ^ (n - 1)
  have hu_shift : (fun m : ℕ ↦ u (m + 1)) =
      fun m : ℕ ↦ |derivSeq (k + 1) d m| * r ^ m := by
    ext m
    simp only [u, derivSeq_succ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℝ)),
      Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    ring
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1, hu_shift]
    have hr_abs : |r| < ρ⁻¹ := (abs_of_pos hr_pos).symm ▸ hr_lt
    have hnorm := summable_norm_derivSeq_mul_pow hρ hd hr_abs (k + 1)
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos] using hnorm
  have hg : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun w : ℝ ↦ derivSeq k d n * w ^ n)
        (derivSeq k d n * ((n : ℝ) * y ^ (n - 1))) y := fun n y _ ↦
    (hasDerivAt_pow n y).const_mul (derivSeq k d n)
  have hg' : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖derivSeq k d n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    have hyr : |y| ≤ r := (mem_ball_zero_iff.mp hy).le
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, u, ← mul_assoc]
    gcongr
  have h0_sum : Summable fun n : ℕ ↦ derivSeq k d n * (0 : ℝ) ^ n :=
    (summable_norm_derivSeq_mul_pow hρ hd (by simpa using inv_pos.mpr hρ_pos) k).of_norm
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) h0_sum
    (mem_ball_zero_iff.mpr hzr)
  have hsum_g' : Summable fun n : ℕ ↦ derivSeq k d n * ((n : ℝ) * z ^ (n - 1)) := by
    refine hu_sum.of_norm_bounded fun n ↦ ?_
    simpa only [Real.norm_eq_abs] using hg' n z (mem_ball_zero_iff.mpr hzr)
  have hshift : ∑' n : ℕ, derivSeq k d n * ((n : ℝ) * z ^ (n - 1)) =
      ∑' m : ℕ, derivSeq (k + 1) d m * z ^ m := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [derivSeq_succ]
    push_cast
    ring
  rwa [hshift] at hderiv

private lemma hasFPowerSeriesOnBall_ofScalars_of_bound {d : ℕ → ℝ} {M ρ : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) :
    HasFPowerSeriesOnBall (fun w : ℝ ↦ ∑' n : ℕ, d n * w ^ n)
      (FormalMultilinearSeries.ofScalars ℝ d) 0
      (ENNReal.ofReal ρ⁻¹) := by
  have hρ_pos : 0 < ρ := by linarith
  let rnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.mpr hρ_pos.le⟩
  have hrnn_eq : (rnn : ℝ≥0∞) = ENNReal.ofReal ρ⁻¹ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hρ_pos.le)]
    rfl
  have hrad : ENNReal.ofReal ρ⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℝ d).radius := by
    rw [← hrnn_eq]
    refine (FormalMultilinearSeries.ofScalars ℝ d).le_radius_of_bound M fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hrnn_coe : (rnn : ℝ) = ρ⁻¹ := rfl
    rw [hrnn_coe]
    calc |d n| * (ρ⁻¹) ^ n ≤ (M * ρ ^ n) * (ρ⁻¹) ^ n := by gcongr; exact hd n
      _ = M * (ρ * ρ⁻¹) ^ n := by rw [mul_pow]; ring
      _ = M := by rw [mul_inv_cancel₀ hρ_pos.ne', one_pow, mul_one]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ρ⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr hρ_pos)
  have hp := ((FormalMultilinearSeries.ofScalars ℝ d).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hpos hrad)).mono hpos hrad
  refine hp.congr fun w _ ↦ ?_
  rw [FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma iteratedDeriv_powerSeries_of_bound {d : ℕ → ℝ} {M ρ z : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) (hz : |z| < ρ⁻¹) (k : ℕ) :
    iteratedDeriv k (fun w : ℝ ↦ ∑' n : ℕ, d n * w ^ n) z =
      ∑' n : ℕ, derivSeq k d n * z ^ n := by
  induction k generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact tsum_congr fun n ↦ by rw [derivSeq_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℝ ↦ ∑' n : ℕ, d n * w ^ n) =ᶠ[𝓝 z]
        fun w : ℝ ↦ ∑' n : ℕ, derivSeq k d n * w ^ n := by
      have hmem : Metric.ball (0 : ℝ) ρ⁻¹ ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)
      filter_upwards [hmem] with w hw
      exact ih (mem_ball_zero_iff.mp hw)
    rw [heq.deriv_eq, (hasDerivAt_powerSeries_derivSeq hρ hd hz k).deriv]

private noncomputable def powerSeriesOdeResidualCoeff (a lam al mu be c : ℝ) (d : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  be * derivSeq 5 d n + mu * derivSeq 3 d n -
    al * ∑ k ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (k + 1), d i * d (k - i)) *
      derivSeq 1 d (n - k) +
    lam * ∑ k ∈ Finset.range (n + 1), d k * derivSeq 1 d (n - k) + (a - c) * derivSeq 1 d n

private lemma powerSeriesOdeResidualCoeff_eq_zero_iff {be : ℝ} (hbe : be ≠ 0)
    (a lam al mu c : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    powerSeriesOdeResidualCoeff a lam al mu be c d n = 0 ↔
      d (n + 5) = nlgkSeriesStep a lam al mu be c d n := by
  have hc5 : derivSeq 5 d n =
      (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ) * d (n + 5) := by
    rw [derivSeq]
    have hfac : (n + 5).descFactorial 5 = (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [hfac]
    push_cast
    ring
  have hc3 : derivSeq 3 d n = (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * d (n + 3) := by
    rw [derivSeq]
    have hfac : (n + 3).descFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [hfac]
    push_cast
    ring
  have hc1 : ∀ m, derivSeq 1 d m = (m + 1 : ℝ) * d (m + 1) := fun m ↦ by
    simp [derivSeq]
  have hc1_sub : ∀ k ∈ Finset.range (n + 1),
      derivSeq 1 d (n - k) = ((n - k + 1 : ℕ) : ℝ) * d (n - k + 1) := fun k _ ↦ by
    simp [derivSeq]
  have hsum2 : ∑ k ∈ Finset.range (n + 1), d k * derivSeq 1 d (n - k) =
      ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * d k * d (n - k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hc1_sub k hk]
    ring
  have hsum3 : ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), d i * d (k - i)) * derivSeq 1 d (n - k) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((n - k + 1 : ℕ) : ℝ) * d (n - k + 1) * d i * d (k - i) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hc1_sub k hk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [powerSeriesOdeResidualCoeff, hc5, hc3, hc1 n, hsum2, hsum3, nlgkSeriesStep_def]
  set D : ℝ := (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ) * be
  have hD : D ≠ 0 := by
    refine mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) hbe <;>
      positivity
  set num : ℝ := (c - a) * (n + 1 : ℝ) * d (n + 1) -
      lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * d k * d (n - k + 1) +
      al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((n - k + 1 : ℕ) : ℝ) * d (n - k + 1) * d i * d (k - i) -
      mu * (n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * d (n + 3)
  have hlin : be * ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * (n + 4 : ℝ) * (n + 5 : ℝ) *
        d (n + 5)) +
      mu * ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) * d (n + 3)) -
      al * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((n - k + 1 : ℕ) : ℝ) * d (n - k + 1) * d i * d (k - i) +
      lam * ∑ k ∈ Finset.range (n + 1), ((n - k + 1 : ℕ) : ℝ) * d k * d (n - k + 1) +
      (a - c) * ((n + 1 : ℝ) * d (n + 1)) = d (n + 5) * D - num := by
    dsimp only [D, num]
    ring
  rw [hlin, sub_eq_zero, eq_comm]
  refine ⟨fun h ↦ eq_div_of_mul_eq hD h.symm, fun h ↦ ?_⟩
  rw [h]
  exact (div_mul_cancel₀ num hD).symm

private lemma cauchy_pow_term_eq (f g : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (f k * z ^ k) * (g (n - k) * z ^ (n - k))) =
      (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * z ^ n := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, show k + (n - k) = n by omega]
  rw [← hpow]
  ring

private lemma summable_cauchy_pow {f g : ℕ → ℝ} {z : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * z ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * z ^ n‖) :
    Summable fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * z ^ n :=
  (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm.congr
    (cauchy_pow_term_eq f g z)

private lemma summable_norm_cauchy_pow {f g : ℕ → ℝ} {z : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * z ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * z ^ n‖) :
    Summable fun n : ℕ ↦ ‖(∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * z ^ n‖ :=
  (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n ↦
    congrArg norm (cauchy_pow_term_eq f g z n)

private lemma tsum_cauchy_pow {f g : ℕ → ℝ} {z : ℝ}
    (hf : Summable fun n : ℕ ↦ ‖f n * z ^ n‖) (hg : Summable fun n : ℕ ↦ ‖g n * z ^ n‖) :
    (∑' n : ℕ, f n * z ^ n) * (∑' n : ℕ, g n * z ^ n) =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) * z ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg]
  exact tsum_congr (cauchy_pow_term_eq f g z)

private lemma nlgkOdeResidual_powerSeries_eq_tsum {d : ℕ → ℝ} {M ρ z : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) (hz : |z| < ρ⁻¹)
    (a lam al mu be c : ℝ) :
    nlgkOdeResidual a lam al mu be c (fun w ↦ ∑' n : ℕ, d n * w ^ n) z =
      ∑' n : ℕ, powerSeriesOdeResidualCoeff a lam al mu be c d n * z ^ n := by
  have hs0 : Summable fun n : ℕ ↦ ‖d n * z ^ n‖ := by
    simpa [derivSeq_zero] using summable_norm_derivSeq_mul_pow hρ hd hz 0
  have hs1 : Summable fun n : ℕ ↦ ‖derivSeq 1 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 1
  have hs3 : Summable fun n : ℕ ↦ ‖derivSeq 3 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 3
  have hs5 : Summable fun n : ℕ ↦ ‖derivSeq 5 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 5
  have hs_sq : Summable fun k : ℕ ↦
      ‖(∑ i ∈ Finset.range (k + 1), d i * d (k - i)) * z ^ k‖ :=
    summable_norm_cauchy_pow hs0 hs0
  have h_sq : (∑' n : ℕ, d n * z ^ n) ^ 2 =
      ∑' k : ℕ, (∑ i ∈ Finset.range (k + 1), d i * d (k - i)) * z ^ k := by
    rw [sq]
    exact tsum_cauchy_pow hs0 hs0
  have h_uu' : (∑' n : ℕ, d n * z ^ n) * (∑' n : ℕ, derivSeq 1 d n * z ^ n) =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), d k * derivSeq 1 d (n - k)) * z ^ n :=
    tsum_cauchy_pow hs0 hs1
  have h_u2u' : (∑' n : ℕ, d n * z ^ n) ^ 2 * (∑' n : ℕ, derivSeq 1 d n * z ^ n) =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), d i * d (k - i)) * derivSeq 1 d (n - k)) * z ^ n := by
    rw [h_sq]
    exact tsum_cauchy_pow hs_sq hs1
  have hs_uu' := summable_cauchy_pow hs0 hs1
  have hs_u2u' := summable_cauchy_pow hs_sq hs1
  have hd5 := iteratedDeriv_powerSeries_of_bound hρ hd hz 5
  have hd3 := iteratedDeriv_powerSeries_of_bound hρ hd hz 3
  have hd1 := iteratedDeriv_powerSeries_of_bound hρ hd hz 1
  rw [nlgkOdeResidual_apply, hd5, hd3, ← iteratedDeriv_one, hd1, mul_assoc al, h_u2u',
    mul_assoc lam, h_uu']
  rw [← tsum_mul_left (a := be), ← tsum_mul_left (a := mu), ← tsum_mul_left (a := al),
    ← tsum_mul_left (a := lam), ← tsum_mul_left (a := a - c)]
  have h12 := (hs5.of_norm.mul_left be).tsum_add (hs3.of_norm.mul_left mu)
  have h123 := ((hs5.of_norm.mul_left be).add (hs3.of_norm.mul_left mu)).tsum_sub
    (hs_u2u'.mul_left al)
  have h1234 := (((hs5.of_norm.mul_left be).add (hs3.of_norm.mul_left mu)).sub
    (hs_u2u'.mul_left al)).tsum_add (hs_uu'.mul_left lam)
  have h12345 := ((((hs5.of_norm.mul_left be).add (hs3.of_norm.mul_left mu)).sub
    (hs_u2u'.mul_left al)).add (hs_uu'.mul_left lam)).tsum_add (hs1.of_norm.mul_left (a - c))
  rw [← h12, ← h123, ← h1234, ← h12345]
  refine tsum_congr fun n ↦ ?_
  dsimp only [powerSeriesOdeResidualCoeff]
  ring

private lemma summable_powerSeriesOdeResidualCoeff_of_bound {d : ℕ → ℝ} {M ρ z : ℝ}
    (hρ : 1 ≤ ρ) (hd : ∀ n, |d n| ≤ M * ρ ^ n) (hz : |z| < ρ⁻¹)
    (a lam al mu be c : ℝ) :
    Summable fun n : ℕ ↦ powerSeriesOdeResidualCoeff a lam al mu be c d n * z ^ n := by
  have hs0 : Summable fun n : ℕ ↦ ‖d n * z ^ n‖ := by
    simpa [derivSeq_zero] using summable_norm_derivSeq_mul_pow hρ hd hz 0
  have hs1 : Summable fun n : ℕ ↦ ‖derivSeq 1 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 1
  have hs3 : Summable fun n : ℕ ↦ ‖derivSeq 3 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 3
  have hs5 : Summable fun n : ℕ ↦ ‖derivSeq 5 d n * z ^ n‖ :=
    summable_norm_derivSeq_mul_pow hρ hd hz 5
  have hs_sq := summable_norm_cauchy_pow hs0 hs0
  have hs_uu' := summable_cauchy_pow hs0 hs1
  have hs_u2u' := summable_cauchy_pow hs_sq hs1
  have hsum := ((((hs5.of_norm.mul_left be).add (hs3.of_norm.mul_left mu)).sub
    (hs_u2u'.mul_left al)).add (hs_uu'.mul_left lam)).add (hs1.of_norm.mul_left (a - c))
  refine hsum.congr fun n ↦ ?_
  dsimp only [powerSeriesOdeResidualCoeff]
  ring

/-! ### Convergent NLGK power series profile and traveling-wave solutions -/

/-- Exact power series traveling-wave profile
`U(z) = ∑_{n=0}^∞ cₙ zⁿ` (Eq. `(20)` / `(27)`). -/
def nlgkSeriesProfile (a lam al mu be c c₀ c₁ c₂ c₃ c₄ z : ℝ) : ℝ :=
  ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * z ^ n

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesProfile`. -/
lemma nlgkSeriesProfile_def (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ = fun z ↦
      ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * z ^ n :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkSeriesProfile`. -/
@[simp, grind =] lemma nlgkSeriesProfile_apply (a lam al mu be c c₀ c₁ c₂ c₃ c₄ z : ℝ) :
    nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ z =
      ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * z ^ n :=
  rfl

/-- Evaluation of `nlgkSeriesProfile` at `z = 0` equals `c₀`. -/
theorem nlgkSeriesProfile_zero (a lam al mu be c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0 = c₀ := by
  rw [nlgkSeriesProfile_apply]
  have h0 : ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * (0 : ℝ) ^ n =
      nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 0 * (0 : ℝ) ^ 0 :=
    tsum_eq_single 0 fun n hn ↦ by simp [hn]
  rw [h0]
  simp

/-- Exact power series traveling-wave solution
`u(x, t) = U(x - c t)` (Eq. `(28)`). -/
def nlgkSeriesWave (a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t : ℝ) : ℝ :=
  nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ (x - c * t)

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkSeriesWave`. -/
lemma nlgkSeriesWave_def (a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t : ℝ) :
    nlgkSeriesWave a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t =
      nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ (x - c * t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkSeriesWave`. -/
@[simp, grind =] lemma nlgkSeriesWave_apply (a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t : ℝ) :
    nlgkSeriesWave a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t =
      nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ (x - c * t) :=
  rfl

/-- Absolute summability of the power series on the open interval `(-R, R)`. -/
theorem summable_norm_nlgkSeriesCoeff_mul_pow (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    Summable fun n : ℕ ↦ ‖nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * z ^ n‖ := by
  simpa [derivSeq_zero] using summable_norm_derivSeq_mul_pow
    (one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)
    (abs_nlgkSeriesCoeff_le a lam al mu hbe c c₀ c₁ c₂ c₃ c₄) hz 0

/-- Summability of the power series on the open interval `(-R, R)`. -/
theorem summable_nlgkSeriesCoeff_mul_pow (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    Summable fun n : ℕ ↦ nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n * z ^ n :=
  (summable_norm_nlgkSeriesCoeff_mul_pow a lam al mu hbe c c₀ c₁ c₂ c₃ c₄ hz).of_norm

/-- Explicit sixth-order split expansion of the power series solution
$U(z) = c_0 + c_1 z + c_2 z^2 + c_3 z^3 + c_4 z^4 + c_5 z^5 + \sum_{n=0}^\infty c_{n+6} z^{n+6}$
on `(-R, R)` (lines 229–231 of `mat-template.tex`). -/
theorem nlgkSeriesProfile_eq_split (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ z =
      c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 +
        nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 5 * z ^ 5 +
        ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (n + 6) * z ^ (n + 6) := by
  have hsum := summable_nlgkSeriesCoeff_mul_pow a lam al mu hbe c c₀ c₁ c₂ c₃ c₄ hz
  rw [nlgkSeriesProfile_apply, ← hsum.sum_add_tsum_nat_add 6]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    nlgkSeriesCoeff_zero, nlgkSeriesCoeff_one, nlgkSeriesCoeff_two,
    nlgkSeriesCoeff_three, nlgkSeriesCoeff_four]
  ring

/-- Explicit traveling-wave power series expansion for $u(x, t) = U(x - c t)$ on the strip
`|x - c t| < R` (lines 234–237 of `mat-template.tex`). -/
theorem nlgkSeriesWave_eq_split (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ x t : ℝ)
    (hxt : |x - c * t| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    nlgkSeriesWave a lam al mu be c c₀ c₁ c₂ c₃ c₄ x t =
      c₀ + c₁ * (x - c * t) + c₂ * (x - c * t) ^ 2 + c₃ * (x - c * t) ^ 3 +
        c₄ * (x - c * t) ^ 4 +
        nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ 5 * (x - c * t) ^ 5 +
        ∑' n : ℕ, nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (n + 6) *
          (x - c * t) ^ (n + 6) := by
  rw [nlgkSeriesWave_apply, nlgkSeriesProfile_eq_split a lam al mu hbe c c₀ c₁ c₂ c₃ c₄ hxt]

/-- Formal power series expansion of `nlgkSeriesProfile` on the open ball of radius `R`. -/
theorem hasFPowerSeriesOnBall_nlgkSeriesProfile (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    HasFPowerSeriesOnBall (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄)
      (FormalMultilinearSeries.ofScalars ℝ
        (nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄))
      0 (ENNReal.ofReal (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄)) := by
  simpa [nlgkSeriesProfile_def, nlgkSeriesRadius_def] using
    hasFPowerSeriesOnBall_ofScalars_of_bound
      (one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)
      (abs_nlgkSeriesCoeff_le a lam al mu hbe c c₀ c₁ c₂ c₃ c₄)

/-- Real-analyticity of `nlgkSeriesProfile` at every `z` with `|z| < R`. -/
theorem analyticAt_nlgkSeriesProfile (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    AnalyticAt ℝ (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) z := by
  have hps := hasFPowerSeriesOnBall_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄
  refine hps.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_lt_ofReal_iff (pos_nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄)]
  exact hz

/-- `C^∞` regularity of `nlgkSeriesProfile` at every `z` with `|z| < R`. -/
theorem contDiffAt_nlgkSeriesProfile (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) :
    ContDiffAt ℝ ⊤ (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) z :=
  (analyticAt_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄ hz).contDiffAt

/-- Termwise iterated derivative series for `nlgkSeriesProfile` on `(-R, R)`. -/
theorem iteratedDeriv_nlgkSeriesProfile (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) {z : ℝ}
    (hz : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) (k : ℕ) :
    iteratedDeriv k (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) z =
      ∑' n : ℕ, ((n + k).descFactorial k : ℝ) *
        nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (n + k) * z ^ n := by
  simpa [nlgkSeriesProfile_def, derivSeq] using iteratedDeriv_powerSeries_of_bound
    (one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)
    (abs_nlgkSeriesCoeff_le a lam al mu hbe c c₀ c₁ c₂ c₃ c₄) hz k

/-- Taylor derivative extraction at `z = 0`: `iteratedDeriv k U 0 = k! * cₖ`. -/
theorem iteratedDeriv_nlgkSeriesProfile_zero (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) (k : ℕ) :
    iteratedDeriv k (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) 0 =
      (k.factorial : ℝ) * nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ k := by
  rw [iteratedDeriv_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄
    (by simpa using pos_nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄) k]
  have h0 : ∑' n : ℕ, ((n + k).descFactorial k : ℝ) *
      nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (n + k) * (0 : ℝ) ^ n =
      ((0 + k).descFactorial k : ℝ) *
        nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ (0 + k) * (0 : ℝ) ^ 0 :=
    tsum_eq_single 0 fun n hn ↦ by simp [hn]
  rw [h0]
  simp [Nat.descFactorial_self]

/-- For arbitrary `β ≠ 0` and initial Taylor data `(c₀, c₁, c₂, c₃, c₄)`, `nlgkSeriesProfile`
solves the fifth-order traveling-wave ODE `(2.17)` on `(-R, R)`. -/
theorem isNlgkOdeSolutionOn_nlgkSeriesProfile (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    IsNlgkOdeSolutionOn a lam al mu be c
      (Metric.ball 0 (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄))
      (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) := by
  refine isNlgkOdeSolutionOn_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (contDiffAt_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄
      (mem_ball_zero_iff.mp hz)).of_le (by simp)
  · have hz' : |z| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄ := mem_ball_zero_iff.mp hz
    rw [nlgkSeriesProfile_def, nlgkOdeResidual_powerSeries_eq_tsum
      (one_le_nlgkSeriesRate a lam al mu be c c₀ c₁ c₂ c₃ c₄)
      (abs_nlgkSeriesCoeff_le a lam al mu hbe c c₀ c₁ c₂ c₃ c₄) hz']
    have hzero : (fun n : ℕ ↦ powerSeriesOdeResidualCoeff a lam al mu be c
        (nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄) n * z ^ n) = fun _ ↦ 0 := by
      ext n
      have hcoeff : powerSeriesOdeResidualCoeff a lam al mu be c
          (nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄) n = 0 :=
        (powerSeriesOdeResidualCoeff_eq_zero_iff hbe a lam al mu c _ n).mpr
          (nlgkSeriesCoeff_add_five a lam al mu be c c₀ c₁ c₂ c₃ c₄ n)
      rw [hcoeff, zero_mul]
    rw [hzero, tsum_zero]

/-- For arbitrary `β ≠ 0` and initial Taylor data `(c₀, c₁, c₂, c₃, c₄)`, `nlgkSeriesWave` is a
classical solution of the NLGK PDE `(1.2)` on the traveling-wave strip `|x - c t| < R`. -/
theorem isNlgkSolutionOn_nlgkSeriesWave (a lam al mu : ℝ) {be : ℝ} (hbe : be ≠ 0)
    (c c₀ c₁ c₂ c₃ c₄ : ℝ) :
    IsNlgkSolutionOn a lam al mu be
      {p : ℝ × ℝ | |p.1 - c * p.2| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄}
      (fun p ↦ nlgkSeriesWave a lam al mu be c c₀ c₁ c₂ c₃ c₄ p.1 p.2) := by
  have hode := isNlgkOdeSolutionOn_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄
  have hstrip : {p : ℝ × ℝ | p.1 - c * p.2 ∈
      Metric.ball 0 (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄)} =
      {p : ℝ × ℝ | |p.1 - c * p.2| < nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄} := by
    ext p
    simp
  have hcont : ∀ z ∈ Metric.ball 0 (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄),
      ContDiffAt ℝ 5 (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄) z := hode.1
  have hsol := (isNlgkSolutionOn_comp_sub_iff hcont).mpr hode
  simpa only [hstrip, nlgkSeriesWave_def] using hsol

/-- **Analytic uniqueness**: when `β ≠ 0`, any function `U` that is real-analytic on `(-r, r)`
(`r > 0`), solves the reduced fifth-order ODE `(2.17)` on `(-r, r)`, and has initial Taylor
derivatives matching `(c₀, c₁, c₂, c₃, c₄)` agrees with `nlgkSeriesProfile` on
`(-min r R, min r R)`. -/
theorem eqOn_nlgkSeriesProfile_of_analytic (a lam al mu : ℝ) {be r : ℝ} (hbe : be ≠ 0)
    (hr : 0 < r) (c c₀ c₁ c₂ c₃ c₄ : ℝ) {U : ℝ → ℝ}
    (hU_an : ∀ z ∈ Metric.ball (0 : ℝ) r, AnalyticAt ℝ U z)
    (hU_ode : ∀ z ∈ Metric.ball (0 : ℝ) r, nlgkOdeResidual a lam al mu be c U z = 0)
    (h0 : U 0 = c₀) (h1 : deriv U 0 = c₁) (h2 : iteratedDeriv 2 U 0 = 2 * c₂)
    (h3 : iteratedDeriv 3 U 0 = 6 * c₃) (h4 : iteratedDeriv 4 U 0 = 24 * c₄) :
    Set.EqOn U (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄)
      (Metric.ball 0 (min r (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄))) := by
  let d : ℕ → ℝ := fun n ↦ iteratedDeriv n U 0 / (n.factorial : ℝ)
  have hps0 : HasFPowerSeriesAt U (FormalMultilinearSeries.ofScalars ℝ d) 0 :=
    (hU_an 0 (Metric.mem_ball_self hr)).hasFPowerSeriesAt
  rcases hps0 with ⟨r0, hr0⟩
  obtain ⟨δ0, hδ0_pos_e, hδ0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr0.r_pos
  have hδ0_pos : 0 < δ0 := ENNReal.coe_pos.mp hδ0_pos_e
  obtain ⟨M', hM'_pos, hM'⟩ :=
    (FormalMultilinearSeries.ofScalars ℝ d).norm_mul_pow_le_of_lt_radius
      (hδ0_lt.trans_le hr0.r_le)
  have hδ0_real : 0 < (δ0 : ℝ) := NNReal.coe_pos.mpr hδ0_pos
  set ρ' : ℝ := max 1 (δ0 : ℝ)⁻¹
  have hρ' : 1 ≤ ρ' := le_max_left 1 _
  have hd_bound : ∀ n : ℕ, |d n| ≤ M' * ρ' ^ n := fun n ↦ by
    have hnd := hM' n
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] at hnd
    have hle_inv : |d n| ≤ M' * ((δ0 : ℝ)⁻¹) ^ n := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hδ0_real n)]
      exact hnd
    refine hle_inv.trans (mul_le_mul_of_nonneg_left ?_ hM'_pos.le)
    exact pow_le_pow_left₀ (inv_nonneg.mpr hδ0_real.le) (le_max_right 1 _) n
  set R' : ℝ := min r (min (δ0 : ℝ) ρ'⁻¹)
  have hR'_pos : 0 < R' := lt_min hr (lt_min hδ0_real (inv_pos.mpr (by linarith)))
  have hU_eq_sum : ∀ z : ℝ, |z| < R' → U z = ∑' n : ℕ, d n * z ^ n := fun z hz ↦ by
    have hz_lt_δ0 : |z| < (δ0 : ℝ) :=
      (hz.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hz_eb : z ∈ Metric.eball (0 : ℝ) r0 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_eq_coe_nnreal (abs_nonneg z)]
      have hlt : (⟨|z|, abs_nonneg z⟩ : ℝ≥0) < δ0 := by exact_mod_cast hz_lt_δ0
      exact (ENNReal.coe_lt_coe.mpr hlt).trans hδ0_lt
    have hs := hr0.hasSum hz_eb
    rw [zero_add] at hs
    rw [← hs.tsum_eq]
    exact tsum_congr fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hev_eq : U =ᶠ[𝓝 (0 : ℝ)] fun w ↦ ∑' n : ℕ, d n * w ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR'_pos] with z hz
    exact hU_eq_sum z (mem_ball_zero_iff.mp hz)
  have hres_zero : ∀ z : ℝ, |z| < R' →
      ∑' n : ℕ, powerSeriesOdeResidualCoeff a lam al mu be c d n * z ^ n = 0 := by
    intro z hz
    have hev_z : U =ᶠ[𝓝 z] fun w ↦ ∑' n : ℕ, d n * w ^ n := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      exact hU_eq_sum w (mem_ball_zero_iff.mp hw)
    have hode_eq : nlgkOdeResidual a lam al mu be c U z =
        nlgkOdeResidual a lam al mu be c (fun w ↦ ∑' n : ℕ, d n * w ^ n) z := by
      have hderiv_eq : deriv U z = deriv (fun w ↦ ∑' n : ℕ, d n * w ^ n) z := hev_z.deriv_eq
      have h3_eq : iteratedDeriv 3 U z =
          iteratedDeriv 3 (fun w ↦ ∑' n : ℕ, d n * w ^ n) z := hev_z.iteratedDeriv_eq 3
      have h5_eq : iteratedDeriv 5 U z =
          iteratedDeriv 5 (fun w ↦ ∑' n : ℕ, d n * w ^ n) z := hev_z.iteratedDeriv_eq 5
      rw [nlgkOdeResidual_apply, nlgkOdeResidual_apply, hev_z.eq_of_nhds, hderiv_eq, h3_eq, h5_eq]
    rw [← nlgkOdeResidual_powerSeries_eq_tsum hρ' hd_bound
      (hz.trans_le (min_le_right _ _ |>.trans (min_le_right _ _))), ← hode_eq]
    exact hU_ode z (mem_ball_zero_iff.mpr (hz.trans_le (min_le_left _ _)))
  have hps_res : HasFPowerSeriesAt (0 : ℝ → ℝ)
      (FormalMultilinearSeries.ofScalars ℝ (powerSeriesOdeResidualCoeff a lam al mu be c d)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR'_pos] with z hz
    have hsum := summable_powerSeriesOdeResidualCoeff_of_bound hρ' hd_bound
      ((mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _ |>.trans (min_le_right _ _)))
      a lam al mu be c
    have hts : ∑' n : ℕ, powerSeriesOdeResidualCoeff a lam al mu be c d n * z ^ n = 0 :=
      hres_zero z (mem_ball_zero_iff.mp hz)
    have hhs := hsum.hasSum
    rw [hts] at hhs
    simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hhs
  have hcoeff_zero : ∀ n : ℕ, powerSeriesOdeResidualCoeff a lam al mu be c d n = 0 := by
    have hzero := hps_res.eq_zero
    intro n
    have hpt := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n fun _ ↦ (1 : ℝ)) hzero
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hpt
  have hd_eq : ∀ n : ℕ, d n = nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | _ | _ | k
      · simp [d, h0]
      · simp [d, h1]
      · simp [d, h2]
      · simp [d, h3, Nat.factorial_succ]
      · simp [d, h4, Nat.factorial_succ]
      · rw [show k + 1 + 1 + 1 + 1 + 1 = k + 5 by omega, nlgkSeriesCoeff_add_five]
        have hrec := (powerSeriesOdeResidualCoeff_eq_zero_iff hbe a lam al mu c d k).mp
          (hcoeff_zero k)
        rw [hrec, nlgkSeriesStep_def, nlgkSeriesStep_def]
        have ih_s : ∀ j ≤ k + 4, d j = nlgkSeriesCoeff a lam al mu be c c₀ c₁ c₂ c₃ c₄ j :=
          fun j hj ↦ ih j (by omega)
        rw [ih_s (k + 1) (by omega), ih_s (k + 3) (by omega)]
        congr 1; congr 1; congr 1
        · congr 1; congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ k := Finset.mem_range_succ_iff.mp hj
          rw [ih_s j (by omega), ih_s (k - j + 1) (by omega)]
        · congr 1
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          have hj' : j ≤ k := Finset.mem_range_succ_iff.mp hj
          have hi' : i ≤ j := Finset.mem_range_succ_iff.mp hi
          rw [ih_s (k - j + 1) (by omega), ih_s i (by omega), ih_s (j - i) (by omega)]
  have hev_final : U =ᶠ[𝓝 (0 : ℝ)] nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄ := by
    filter_upwards [hev_eq] with z hz
    rw [hz, nlgkSeriesProfile_apply]
    exact tsum_congr fun n ↦ by rw [hd_eq n]
  set Rmin := min r (nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄)
  have hRmin_pos : 0 < Rmin :=
    lt_min hr (pos_nlgkSeriesRadius a lam al mu be c c₀ c₁ c₂ c₃ c₄)
  have han1 : AnalyticOnNhd ℝ U (Metric.ball 0 Rmin) := fun z hz ↦
    hU_an z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have han2 : AnalyticOnNhd ℝ (nlgkSeriesProfile a lam al mu be c c₀ c₁ c₂ c₃ c₄)
      (Metric.ball 0 Rmin) := fun z hz ↦
    analyticAt_nlgkSeriesProfile a lam al mu hbe c c₀ c₁ c₂ c₃ c₄
      (mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_right _ _) hz))
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℝ) Rmin).isPreconnected
    (Metric.mem_ball_self hRmin_pos) hev_final

/-! ### Non-vacuity and source discrepancy witnesses for Eqs. `(25)` and `(26)` -/

/-- Non-constant intended-domain witness with all PDE parameters nonzero
(`a = 1, λ = 1, α = 2, μ = 1, β = 1, c = 2`, `(c₀, c₁, c₂, c₃, c₄) = (1, 1, 0, 0, 0)`):
`nlgkSeriesWave` is a genuine local classical solution of the NLGK PDE on a nonempty open
spacetime strip, has `c₅ = 1/60`, `c₆ = 1/240`, and is non-constant (`∂ₓ u(0, 0) = 1 ≠ 0`). -/
theorem isNlgkSolutionOn_nlgkSeriesWave_witness :
    IsNlgkSolutionOn 1 1 2 1 1
        {p : ℝ × ℝ | |p.1 - 2 * p.2| < nlgkSeriesRadius 1 1 2 1 1 2 1 1 0 0 0}
        (fun p ↦ nlgkSeriesWave 1 1 2 1 1 2 1 1 0 0 0 p.1 p.2) ∧
      nlgkSeriesCoeff 1 1 2 1 1 2 1 1 0 0 0 5 = 1 / 60 ∧
      nlgkSeriesCoeff 1 1 2 1 1 2 1 1 0 0 0 6 = 1 / 240 ∧
      dxIter 1 (fun p ↦ nlgkSeriesWave 1 1 2 1 1 2 1 1 0 0 0 p.1 p.2) (0, 0) = 1 := by
  have hsol := isNlgkSolutionOn_nlgkSeriesWave 1 1 2 1 one_ne_zero 2 1 1 0 0 0
  have hc5 : nlgkSeriesCoeff 1 1 2 1 1 2 1 1 0 0 0 5 = 1 / 60 := by
    rw [nlgkSeriesCoeff_five]
    norm_num
  have hc6 : nlgkSeriesCoeff 1 1 2 1 1 2 1 1 0 0 0 6 = 1 / 240 := by
    rw [show (6 : ℕ) = 1 + 5 by rfl, nlgkSeriesCoeff_add_five, nlgkSeriesStep_def]
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, tsub_zero, tsub_self]
    simp only [nlgkSeriesCoeff_zero, nlgkSeriesCoeff_one]
    norm_num
  have hdx : dxIter 1 (fun p ↦ nlgkSeriesWave 1 1 2 1 1 2 1 1 0 0 0 p.1 p.2) (0, 0) = 1 := by
    have hfun : (fun p : ℝ × ℝ ↦ nlgkSeriesWave 1 1 2 1 1 2 1 1 0 0 0 p.1 p.2) =
        fun p ↦ nlgkSeriesProfile 1 1 2 1 1 2 1 1 0 0 0 (p.1 - 2 * p.2) := rfl
    rw [hfun]
    have hcomp := dxIter_comp_sub 1 (nlgkSeriesProfile 1 1 2 1 1 2 1 1 0 0 0) 2 0 0
    have hsub : (0 : ℝ) - 2 * 0 = 0 := by norm_num
    simpa [hsub, iteratedDeriv_nlgkSeriesProfile_zero 1 1 2 1 one_ne_zero] using hcomp
  exact ⟨hsol, hc5, hc6, hdx⟩

/-- Literal printed expression of Eq. `(25)` (line 220 of `mat-template.tex`, and constant terms in
`(22)`–`(Eq 24)` and line 235), printing `c * c₀` instead of `c * c₁` and `- α * c₀^2 * c₁`
instead of `+ α * c₀^2 * c₁`. -/
def paperLiteralEq25 (a lam al mu be c c₀ c₁ c₃ : ℝ) : ℝ :=
  (c * c₀ - a * c₁ - lam * c₀ * c₁ - 6 * mu * c₃ - al * c₀ ^ 2 * c₁) / (120 * be)

/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq25`. -/
lemma paperLiteralEq25_def (a lam al mu be c c₀ c₁ c₃ : ℝ) :
    paperLiteralEq25 a lam al mu be c c₀ c₁ c₃ =
      (c * c₀ - a * c₁ - lam * c₀ * c₁ - 6 * mu * c₃ - al * c₀ ^ 2 * c₁) / (120 * be) :=
  rfl

/-- First discrepancy in literal Eq. `(25)` (`c * c₀` vs `c * c₁`): the constant ODE/PDE solution
`U(z) = 1` (`c₀ = 1, c₁ = c₂ = c₃ = c₄ = 0`) satisfies `iteratedDeriv 5 U 0 / 120 = 0`, whereas
`paperLiteralEq25` gives `1 / 60 ≠ 0`. -/
theorem paperLiteralEq25_ne_true_const :
    paperLiteralEq25 1 1 1 1 1 2 1 0 0 = 1 / 60 ∧
      nlgkSeriesCoeff 1 1 1 1 1 2 1 0 0 0 0 5 = 0 ∧
      paperLiteralEq25 1 1 1 1 1 2 1 0 0 ≠ nlgkSeriesCoeff 1 1 1 1 1 2 1 0 0 0 0 5 := by
  have h1 : paperLiteralEq25 1 1 1 1 1 2 1 0 0 = 1 / 60 := by
    rw [paperLiteralEq25_def]
    norm_num
  have h2 : nlgkSeriesCoeff 1 1 1 1 1 2 1 0 0 0 0 5 = 0 := by
    rw [nlgkSeriesCoeff_five]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Second discrepancy in literal Eq. `(25)` (`- α c₀^2 c₁` vs `+ α c₀^2 c₁`): even with `c = 1`
(where `c * c₀ = c * c₁`) on a non-constant NLGK power series solution (`c₀ = 1, c₁ = 1`),
`paperLiteralEq25` gives `-1 / 40 ≠ 1 / 120 = c₅`. -/
theorem paperLiteralEq25_ne_true_generic :
    paperLiteralEq25 1 1 2 1 1 1 1 1 0 = -1 / 40 ∧
      nlgkSeriesCoeff 1 1 2 1 1 1 1 1 0 0 0 5 = 1 / 120 ∧
      paperLiteralEq25 1 1 2 1 1 1 1 1 0 ≠ nlgkSeriesCoeff 1 1 2 1 1 1 1 1 0 0 0 5 := by
  have h1 : paperLiteralEq25 1 1 2 1 1 1 1 1 0 = -1 / 40 := by
    rw [paperLiteralEq25_def]
    norm_num
  have h2 : nlgkSeriesCoeff 1 1 2 1 1 1 1 1 0 0 0 5 = 1 / 120 := by
    rw [nlgkSeriesCoeff_five]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Literal printed recurrence of Eq. `(26)` (line 224 of `mat-template.tex`; also `(Eq 24)` line
214 and line 236), omitting the coefficient `α` (equivalently setting `α = 1`) on the cubic
double sum. -/
def paperLiteralEq26Step (a lam mu be c : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  nlgkSeriesStep a lam 1 mu be c f n

/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq26Step`. -/
lemma paperLiteralEq26Step_def (a lam mu be c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    paperLiteralEq26Step a lam mu be c f n = nlgkSeriesStep a lam 1 mu be c f n :=
  rfl

/-- Refutation of literal Eq. `(26)` for `n = 1` on the genuine nonconstant analytic NLGK solution
with `α = 2`: `iteratedDeriv 6 U 0 / 720 = c₆ = 1 / 240`, whereas `paperLiteralEq26Step` yields
`1 / 720 ≠ 1 / 240`. -/
theorem paperLiteralEq26Step_ne_true :
    let coeff := nlgkSeriesCoeff 1 1 2 1 1 2 1 1 0 0 0
    paperLiteralEq26Step 1 1 1 1 2 coeff 1 = 1 / 720 ∧
      coeff 6 = 1 / 240 ∧
      iteratedDeriv 6 (nlgkSeriesProfile 1 1 2 1 1 2 1 1 0 0 0) 0 / ((6 : ℕ).factorial : ℝ) =
        coeff 6 ∧
      paperLiteralEq26Step 1 1 1 1 2 coeff 1 ≠ coeff 6 := by
  intro coeff
  have h6 : coeff 6 = 1 / 240 := isNlgkSolutionOn_nlgkSeriesWave_witness.2.2.1
  have h5 : coeff 5 = 1 / 60 := isNlgkSolutionOn_nlgkSeriesWave_witness.2.1
  have hlit : paperLiteralEq26Step 1 1 1 1 2 coeff 1 = 1 / 720 := by
    rw [paperLiteralEq26Step_def, nlgkSeriesStep_def]
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, tsub_zero, tsub_self]
    simp only [coeff, nlgkSeriesCoeff_zero, nlgkSeriesCoeff_one]
    norm_num [h5]
  have hder : iteratedDeriv 6 (nlgkSeriesProfile 1 1 2 1 1 2 1 1 0 0 0) 0 /
      ((6 : ℕ).factorial : ℝ) = coeff 6 := by
    rw [iteratedDeriv_nlgkSeriesProfile_zero 1 1 2 1 one_ne_zero]
    have hfac : ((6 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    change ((6 : ℕ).factorial : ℝ) * coeff 6 / ((6 : ℕ).factorial : ℝ) = coeff 6
    field_simp [hfac]
  exact ⟨hlit, h6, hder, by rw [hlit, h6]; norm_num⟩

end Papers.arxiv_2104_01427

end
