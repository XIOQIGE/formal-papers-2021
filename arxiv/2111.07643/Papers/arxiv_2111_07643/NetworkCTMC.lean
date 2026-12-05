module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Underlying Continuous-Time Markov Chain and Master Equation for Network Dynamics

Formalization of the finite-state continuous-time Markov chain on a fixed finite simple graph
$G = (V, E)$ with $n$ discrete node states (`Fin n`) and two reaction-rate mechanisms: spontaneous
conversions $\mathbf{R}^0 \in \mathbb{R}^{n \times n}$ and nearest-neighbor-induced conversions
$\mathbf{R}^1 \in \mathbb{R}^{n \times n \times n}$.

Using `ProbabilityTheory.jumpGenerator`, `ProbabilityTheory.jumpSemigroup`, and
`ProbabilityTheory.IsProbDist`, we establish the single-site transition rates, sparse single-flip
CTMC transition kernel `networkRate`, probability-simplex preservation under the Kolmogorov forward
evolution `probDistAt`, the general and sparse master equations (`hasDerivAt_probDistAt`,
`hasDerivAt_probDistAt_singleFlip`), expectation dynamics `hasDerivAt_expectedObs`, and the SIS
reaction specification `sisRates` instantiated on `SimpleGraph.cycleGraph 4`.

## Main declarations

* `Papers.arxiv_2111_07643.ReactionRates`, `ReactionRates.HasNonnegOffDiag`,
  `ReactionRates.IsZeroDiag`
* `Papers.arxiv_2111_07643.singleFlipRate`, `singleFlipRate_eq`, `singleFlipRate_nonneg`
* `Papers.arxiv_2111_07643.networkRate`, `networkRate_update_of_ne`,
  `jumpGenerator_networkRate_eq`
* `Papers.arxiv_2111_07643.probDistAt`, `expectedObs`, `isProbDist_probDistAt`,
  `hasDerivAt_probDistAt`, `hasDerivAt_probDistAt_singleFlip`, `hasDerivAt_expectedObs`,
  `hasDerivAt_expectedObs_singleFlip`
* `Papers.arxiv_2111_07643.sisRates`, `hasNonnegOffDiag_sisRates`, `isZeroDiag_sisRates`,
  `sis_cycleGraph_four_witness`

## Source correspondence

- `article2col.tex` (arXiv:2111.07643; version unpinned in
  source):
  - Section `\ref{sec:ds-ct-mc}` (`\eqref{eq:reactionrules}`, `\eqref{eq:reactionSIS}`):
    `ReactionRates`, `sisRates`.
  - Appendix `\ref{sec:Differential-and}` (`\eqref{eq:ME}`, `\eqref{eq:ME2}`, `\eqref{eq:wieta}`,
    `\eqref{eq:ddtmMi}` precursor): `singleFlipRate`, `networkRate`, `probDistAt`,
    `hasDerivAt_probDistAt`, `hasDerivAt_probDistAt_singleFlip`, `hasDerivAt_expectedObs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

/-! ### Reaction Rate Matrices and Single-Site Flip Rates -/

/-- Spontaneous conversion matrix `R0` (`n × n`) and nearest-neighbor-induced conversion tensor `R1`
(`n × n × n`) for a network CTMC with `n` discrete node states. -/
@[ext]
structure ReactionRates (n : ℕ) where
  /-- Spontaneous conversion rate `R0 a b` from species `a` to species `b`. -/
  R0 : Matrix (Fin n) (Fin n) ℝ
  /-- Nearest-neighbor-induced conversion rate `R1 a b c` from `a` to `b` per neighbor in `c`. -/
  R1 : Fin n → Fin n → Fin n → ℝ

/-- Off-diagonal nonnegativity of `r : ReactionRates n`: `R0 a b ≥ 0` and `R1 a b c ≥ 0` whenever
`a ≠ b`. -/
def ReactionRates.HasNonnegOffDiag {n : ℕ} (r : ReactionRates n) : Prop :=
  (∀ ⦃a b : Fin n⦄, a ≠ b → 0 ≤ r.R0 a b) ∧
    (∀ ⦃a b c : Fin n⦄, a ≠ b → 0 ≤ r.R1 a b c)

/-- Definitional expansion of `ReactionRates.HasNonnegOffDiag`. -/
theorem ReactionRates.hasNonnegOffDiag_def {n : ℕ} (r : ReactionRates n) :
    r.HasNonnegOffDiag =
      ((∀ ⦃a b : Fin n⦄, a ≠ b → 0 ≤ r.R0 a b) ∧
        (∀ ⦃a b c : Fin n⦄, a ≠ b → 0 ≤ r.R1 a b c)) := rfl

/-- Characterization of `ReactionRates.HasNonnegOffDiag`. -/
@[simp, grind =]
theorem ReactionRates.hasNonnegOffDiag_iff {n : ℕ} {r : ReactionRates n} :
    r.HasNonnegOffDiag ↔
      (∀ ⦃a b : Fin n⦄, a ≠ b → 0 ≤ r.R0 a b) ∧
        (∀ ⦃a b c : Fin n⦄, a ≠ b → 0 ≤ r.R1 a b c) := Iff.rfl

/-- Diagonal vanishing convention on `r : ReactionRates n`: `R0 a a = 0` and `R1 a a c = 0`. -/
def ReactionRates.IsZeroDiag {n : ℕ} (r : ReactionRates n) : Prop :=
  (∀ a : Fin n, r.R0 a a = 0) ∧ (∀ a c : Fin n, r.R1 a a c = 0)

/-- Definitional expansion of `ReactionRates.IsZeroDiag`. -/
theorem ReactionRates.isZeroDiag_def {n : ℕ} (r : ReactionRates n) :
    r.IsZeroDiag = ((∀ a : Fin n, r.R0 a a = 0) ∧ (∀ a c : Fin n, r.R1 a a c = 0)) := rfl

/-- Characterization of `ReactionRates.IsZeroDiag`. -/
@[simp, grind =]
theorem ReactionRates.isZeroDiag_iff {n : ℕ} {r : ReactionRates n} :
    r.IsZeroDiag ↔ (∀ a : Fin n, r.R0 a a = 0) ∧ (∀ a c : Fin n, r.R1 a a c = 0) := Iff.rfl

section Rates

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Transition rate `w_i(X → X_{i ↦ k})` for node `i` converting to species `k` via spontaneous
and nearest-neighbor reactions. -/
noncomputable def singleFlipRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) (i : V) (k : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ c : Fin n, r.R1 a k c * (if X i = a then 1 else 0) *
      (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (if X j = c then 1 else 0)) +
    ∑ a : Fin n, r.R0 a k * (if X i = a then 1 else 0)

/-- Definitional expansion of `singleFlipRate`. -/
theorem singleFlipRate_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) (i : V) (k : Fin n) :
    singleFlipRate G r X i k =
      ∑ a : Fin n, ∑ c : Fin n, r.R1 a k c * (if X i = a then 1 else 0) *
          (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (if X j = c then 1 else 0)) +
        ∑ a : Fin n, r.R0 a k * (if X i = a then 1 else 0) := rfl

/-- Simplified evaluation of `singleFlipRate G r X i k` summing over `c`-colored neighbors of
`i`. -/
theorem singleFlipRate_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) (i : V) (k : Fin n) :
    singleFlipRate G r X i k =
      r.R0 (X i) k + ∑ c : Fin n, r.R1 (X i) k c *
        ∑ j : V, if G.Adj i j ∧ X j = c then (1 : ℝ) else 0 := by
  rw [singleFlipRate_def]
  have h0 : ∑ a : Fin n, r.R0 a k * (if X i = a then (1 : ℝ) else 0) = r.R0 (X i) k := by
    rw [Finset.sum_eq_single (X i)]
    · simp
    · intro a _ ha; simp [ha.symm]
    · simp
  have h1 :
      ∑ a : Fin n, ∑ c : Fin n, r.R1 a k c * (if X i = a then (1 : ℝ) else 0) *
          (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (if X j = c then 1 else 0)) =
        ∑ c : Fin n, r.R1 (X i) k c *
          ∑ j : V, if G.Adj i j ∧ X j = c then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (X i)]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj i j <;> by_cases hc : X j = c <;> simp [hadj, hc]
    · intro a _ ha
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [ha.symm]
    · simp
  rw [h0, h1, add_comm]

/-- Off-diagonal reaction rates yield nonnegative single-site flip rates when `k ≠ X i`. -/
theorem singleFlipRate_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) (X : V → Fin n) {i : V} {k : Fin n}
    (hk : k ≠ X i) : 0 ≤ singleFlipRate G r X i k := by
  rw [singleFlipRate_eq]
  refine add_nonneg (hr.1 hk.symm) (Finset.sum_nonneg fun c _ ↦ mul_nonneg (hr.2 hk.symm) ?_)
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num

variable [DecidableEq V]

/-- Sparse full-state CTMC transition rate kernel `w(X → X')` supporting only single-node state
changes `X' = Function.update X i k` with `k ≠ X i`. -/
noncomputable def networkRate (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X X' : V → Fin n) : ℝ :=
  ∑ i : V, if X' i ≠ X i ∧ ∀ j ≠ i, X' j = X j then singleFlipRate G r X i (X' i) else 0

/-- Definitional expansion of `networkRate`. -/
theorem networkRate_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X X' : V → Fin n) :
    networkRate G r X X' =
      ∑ i : V, if X' i ≠ X i ∧ ∀ j ≠ i, X' j = X j then
        singleFlipRate G r X i (X' i) else 0 := rfl

/-- The diagonal transition rate `w(X → X)` vanishes identically. -/
@[simp, grind =]
theorem networkRate_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) : networkRate G r X X = 0 := by
  simp [networkRate]

/-- Updating a single node `i` to a distinct species `k ≠ X i` has transition rate
`singleFlipRate G r X i k`. -/
theorem networkRate_update_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) {i : V} {k : Fin n} (hk : k ≠ X i) :
    networkRate G r X (Function.update X i k) = singleFlipRate G r X i k := by
  rw [networkRate_def, Finset.sum_eq_single i]
  · rw [Function.update_self]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hk, fun j hj ↦ Function.update_of_ne hj k X⟩ hc
  · intro i' _ hi'
    have hfalse : ¬ Function.update X i k i' ≠ X i' := by simp [hi']
    simp [hfalse]
  · simp

/-- If `networkRate G r X X' ≠ 0`, then `X'` differs from `X` at a unique node `i` with new state
`k ≠ X i`. -/
theorem eq_update_of_networkRate_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} {X X' : V → Fin n} (hne : networkRate G r X X' ≠ 0) :
    ∃ (i : V) (k : Fin n), k ≠ X i ∧ X' = Function.update X i k := by
  rw [networkRate_def] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : X' i ≠ X i ∧ ∀ j ≠ i, X' j = X j
  · refine ⟨i, X' i, hc.1, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hc.2 j hj]
  · simp [hc] at hi

/-- Off-diagonal reaction-rate nonnegativity passes to `ProbabilityTheory.HasNonnegOffDiag` for
`networkRate G r`. -/
theorem ReactionRates.HasNonnegOffDiag.networkRate (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) :
    ProbabilityTheory.HasNonnegOffDiag (networkRate G r) := by
  intro X X' _
  rw [networkRate_def]
  exact Finset.sum_nonneg fun i _ ↦ by
    split_ifs with h
    · exact singleFlipRate_nonneg G hr X h.1
    · exact le_rfl

/-- Single-node expansion of `ProbabilityTheory.jumpGenerator (networkRate G r)`: only single-node
updates `Function.update X i k` contribute. -/
theorem jumpGenerator_networkRate_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (f : (V → Fin n) → ℝ) (X : V → Fin n) :
    ProbabilityTheory.jumpGenerator (networkRate G r) f X =
      ∑ i : V, ∑ k : Fin n, singleFlipRate G r X i k * (f (Function.update X i k) - f X) := by
  rw [ProbabilityTheory.jumpGenerator_apply]
  have hrw :
      ∑ X' : V → Fin n, networkRate G r X X' * (f X' - f X) =
        ∑ i : V, ∑ X' ∈ Finset.univ.filter (fun X' : V → Fin n ↦
            X' i ≠ X i ∧ ∀ j ≠ i, X' j = X j),
          singleFlipRate G r X i (X' i) * (f X' - f X) := by
    have hstep :
        ∑ X' : V → Fin n, networkRate G r X X' * (f X' - f X) =
          ∑ X' : V → Fin n, ∑ i : V,
            (if X' i ≠ X i ∧ ∀ j ≠ i, X' j = X j then
              singleFlipRate G r X i (X' i) * (f X' - f X) else 0) := by
      refine Finset.sum_congr rfl fun X' _ ↦ ?_
      rw [networkRate_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hrw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner :
      ∑ k : Fin n, singleFlipRate G r X i k * (f (Function.update X i k) - f X) =
        ∑ k ∈ Finset.univ.erase (X i),
          singleFlipRate G r X i k * (f (Function.update X i k) - f X) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X i))]
    simp
  rw [hinner]
  refine Finset.sum_bij' (fun X' _ ↦ X' i) (fun k _ ↦ Function.update X i k) ?_ ?_ ?_ ?_ ?_
  · intro X' hX'
    rw [Finset.mem_filter] at hX'
    exact Finset.mem_erase.mpr ⟨hX'.2.1, Finset.mem_univ _⟩
  · intro k hk
    rw [Finset.mem_erase] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j hj ↦ Function.update_of_ne hj k X⟩
    simp [hk.1]
  · intro X' hX'
    rw [Finset.mem_filter] at hX'
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hX'.2.2 j hj]
  · intro k _
    simp
  · intro X' hX'
    rw [Finset.mem_filter] at hX'
    have hupd : Function.update X i (X' i) = X' := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hX'.2.2 j hj]
    rw [hupd]

end Rates

/-! ### Kolmogorov Forward Evolution, Master Equation, and Expectation Derivatives -/

section MasterEquation

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Evolved probability mass `P(X, t)` at time `t` from initial distribution `P₀`, defined by
pairing `P₀` against `ProbabilityTheory.jumpSemigroup (networkRate G r) t` on the indicator of
`X`. -/
noncomputable def probDistAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (X : V → Fin n) : ℝ :=
  ∑ Y : V → Fin n,
    P₀ Y * ProbabilityTheory.jumpSemigroup (networkRate G r) t (fun Z ↦ if Z = X then 1 else 0) Y

/-- Definitional expansion of `probDistAt`. -/
theorem probDistAt_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (X : V → Fin n) :
    probDistAt G r P₀ t X = ∑ Y : V → Fin n, P₀ Y *
      ProbabilityTheory.jumpSemigroup (networkRate G r) t (fun Z ↦ if Z = X then 1 else 0) Y :=
  rfl

/-- Expected value `⟨f(X(t))⟩ = ∑ X, f X * P(X, t)` of an observable `f` at time `t`. -/
noncomputable def expectedObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (f : (V → Fin n) → ℝ) : ℝ :=
  ∑ X : V → Fin n, f X * probDistAt G r P₀ t X

/-- Definitional expansion of `expectedObs`. -/
theorem expectedObs_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (f : (V → Fin n) → ℝ) :
    expectedObs G r P₀ t f = ∑ X : V → Fin n, f X * probDistAt G r P₀ t X := rfl

/-- At `t = 0`, `probDistAt G r P₀ 0` equals the initial distribution `P₀`. -/
@[simp]
theorem probDistAt_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (X : V → Fin n) :
    probDistAt G r P₀ 0 X = P₀ X := by
  rw [probDistAt_def, Finset.sum_eq_single X]
  · simp
  · intro Y _ hYX
    simp [hYX]
  · simp

/-- Expectation duality between the forward distribution `probDistAt` and the backward Markov
semigroup `ProbabilityTheory.jumpSemigroup`. -/
theorem expectedObs_eq_sum_jumpSemigroup (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (f : (V → Fin n) → ℝ) :
    expectedObs G r P₀ t f =
      ∑ Y : V → Fin n, P₀ Y * ProbabilityTheory.jumpSemigroup (networkRate G r) t f Y := by
  have hf : f = ∑ X : V → Fin n, f X • (fun Z ↦ if Z = X then (1 : ℝ) else 0) := by
    ext Z
    rw [Finset.sum_apply, Finset.sum_eq_single Z]
    · simp
    · intro X _ hXZ
      simp [Ne.symm hXZ]
    · simp
  conv_rhs => rw [hf, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, expectedObs_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [probDistAt_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

/-- Under off-diagonal rate nonnegativity and `0 ≤ t`, `probDistAt G r P₀ t` maps probability
distributions to probability distributions. -/
theorem isProbDist_probDistAt (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ReactionRates n} (hr : r.HasNonnegOffDiag) {P₀ : (V → Fin n) → ℝ}
    (hP₀ : ProbabilityTheory.IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist (probDistAt G r P₀ t) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ Finset.sum_nonneg fun Y _ ↦ ?_, ?_⟩
  · refine mul_nonneg (hP₀.nonneg Y) ?_
    refine ProbabilityTheory.jumpSemigroup_nonneg (hr.networkRate G) ht (fun Z ↦ ?_) Y
    split_ifs <;> norm_num
  · have hsum : (∑ X : V → Fin n, probDistAt G r P₀ t X) = expectedObs G r P₀ t (fun _ ↦ 1) := by
      simp [expectedObs_def]
    rw [hsum, expectedObs_eq_sum_jumpSemigroup, ProbabilityTheory.jumpSemigroup_const]
    simpa only [mul_one] using hP₀.sum_eq_one

/-- Expectation linearity in the observable for `expectedObs`. -/
theorem expectedObs_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (f g : (V → Fin n) → ℝ) :
    expectedObs G r P₀ t (f + g) = expectedObs G r P₀ t f + expectedObs G r P₀ t g := by
  simp only [expectedObs_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `expectedObs` in the observable. -/
theorem expectedObs_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t c : ℝ) (f : (V → Fin n) → ℝ) :
    expectedObs G r P₀ t (c • f) = c * expectedObs G r P₀ t f := by
  simp only [expectedObs_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Subtraction linearity of `expectedObs` in the observable. -/
theorem expectedObs_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (f g : (V → Fin n) → ℝ) :
    expectedObs G r P₀ t (f - g) = expectedObs G r P₀ t f - expectedObs G r P₀ t g := by
  simp only [expectedObs_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- **Expectation dynamics from Kolmogorov's equation**: for every observable `f`,
`d/dt ⟨f(X(t))⟩ = ⟨(L f)(X(t))⟩`. -/
theorem hasDerivAt_expectedObs (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (f : (V → Fin n) → ℝ) :
    HasDerivAt (fun t ↦ expectedObs G r P₀ t f)
      (expectedObs G r P₀ t₀ (ProbabilityTheory.jumpGenerator (networkRate G r) f)) t₀ := by
  simp_rw [expectedObs_eq_sum_jumpSemigroup]
  exact HasDerivAt.fun_sum fun Y _ ↦
    (ProbabilityTheory.hasDerivAt_jumpSemigroup_backward (networkRate G r) f Y t₀).const_mul (P₀ Y)

/-- **Single-flip expectation dynamics**: `d/dt ⟨f(X(t))⟩` expressed in terms of single-node flip
rates `w_i(X → X_{i ↦ k})`. -/
theorem hasDerivAt_expectedObs_singleFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (f : (V → Fin n) → ℝ) :
    HasDerivAt (fun t ↦ expectedObs G r P₀ t f)
      (∑ i : V, ∑ k : Fin n, expectedObs G r P₀ t₀
        (fun X ↦ singleFlipRate G r X i k * (f (Function.update X i k) - f X))) t₀ := by
  have hd := hasDerivAt_expectedObs G r P₀ t₀ f
  have hrw :
      expectedObs G r P₀ t₀ (ProbabilityTheory.jumpGenerator (networkRate G r) f) =
        ∑ i : V, ∑ k : Fin n, expectedObs G r P₀ t₀
          (fun X ↦ singleFlipRate G r X i k * (f (Function.update X i k) - f X)) := by
    simp only [expectedObs_def, jumpGenerator_networkRate_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rwa [hrw] at hd

private lemma expectedObs_jumpGenerator_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (X : V → Fin n) :
    expectedObs G r P₀ t₀
        (ProbabilityTheory.jumpGenerator (networkRate G r) (fun Z ↦ if Z = X then 1 else 0)) =
      ∑ Y ∈ Finset.univ.erase X,
        (networkRate G r Y X * probDistAt G r P₀ t₀ Y -
          networkRate G r X Y * probDistAt G r P₀ t₀ X) := by
  let p := probDistAt G r P₀ t₀
  have hL_eq :
      ProbabilityTheory.jumpGenerator (networkRate G r) (fun Z ↦ if Z = X then 1 else 0) X =
        -∑ Y ∈ Finset.univ.erase X, networkRate G r X Y := by
    rw [ProbabilityTheory.jumpGenerator_eq_sum_erase, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    have hYX : Y ≠ X := Finset.ne_of_mem_erase hY
    simp [hYX]
  have hL_ne : ∀ Z ∈ Finset.univ.erase X,
      ProbabilityTheory.jumpGenerator (networkRate G r) (fun Z' ↦ if Z' = X then 1 else 0) Z =
        networkRate G r Z X := by
    intro Z hZ
    have hZX : Z ≠ X := Finset.ne_of_mem_erase hZ
    rw [ProbabilityTheory.jumpGenerator_apply, Finset.sum_eq_single X]
    · simp [hZX]
    · intro W _ hWX
      have hW : (if W = X then (1 : ℝ) else 0) - (if Z = X then 1 else 0) = 0 := by simp [hWX, hZX]
      rw [hW, mul_zero]
    · simp
  rw [expectedObs_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ X), hL_eq]
  have hsum_ne :
      ∑ Z ∈ Finset.univ.erase X,
          ProbabilityTheory.jumpGenerator (networkRate G r)
            (fun Z' ↦ if Z' = X then 1 else 0) Z * p Z =
        ∑ Y ∈ Finset.univ.erase X, networkRate G r Y X * p Y :=
    Finset.sum_congr rfl fun Z hZ ↦ by rw [hL_ne Z hZ]
  rw [hsum_ne, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
  dsimp only [p]
  rw [add_comm, sub_eq_add_neg]

/-- **Master equation (general form)**:
`d/dt P(X, t) = ∑_{Y ≠ X} (w(Y → X) P(Y, t) - w(X → Y) P(X, t))`. -/
theorem hasDerivAt_probDistAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (X : V → Fin n) :
    HasDerivAt (fun t ↦ probDistAt G r P₀ t X)
      (∑ Y ∈ Finset.univ.erase X,
        (networkRate G r Y X * probDistAt G r P₀ t₀ Y -
          networkRate G r X Y * probDistAt G r P₀ t₀ X)) t₀ := by
  have hd := hasDerivAt_expectedObs G r P₀ t₀ (fun Z ↦ if Z = X then (1 : ℝ) else 0)
  have heq : (fun t ↦ expectedObs G r P₀ t (fun Z ↦ if Z = X then (1 : ℝ) else 0)) =
      (fun t ↦ probDistAt G r P₀ t X) := by
    funext t
    rw [expectedObs_def, Finset.sum_eq_single X]
    · simp
    · intro Z _ hZX; simp [hZX]
    · simp
  rw [heq, expectedObs_jumpGenerator_indicator] at hd
  exact hd

/-- **Sparse single-node master equation**: summing only over single-node conversions `i ∈ V` and
target states `k ≠ X i`. -/
theorem hasDerivAt_probDistAt_singleFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (X : V → Fin n) :
    HasDerivAt (fun t ↦ probDistAt G r P₀ t X)
      (∑ i : V, ∑ k ∈ Finset.univ.erase (X i),
        (singleFlipRate G r (Function.update X i k) i (X i) *
            probDistAt G r P₀ t₀ (Function.update X i k) -
          singleFlipRate G r X i k * probDistAt G r P₀ t₀ X)) t₀ := by
  have hd := hasDerivAt_probDistAt G r P₀ t₀ X
  let flipSet : Finset (V → Fin n) :=
    (Finset.univ : Finset V).biUnion fun i ↦
      (Finset.univ.erase (X i)).image (fun k ↦ Function.update X i k)
  have hsub : flipSet ⊆ Finset.univ.erase X := by
    intro Y hY
    rcases Finset.mem_biUnion.mp hY with ⟨i, -, hk⟩
    rcases Finset.mem_image.mp hk with ⟨k, hkne, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hkne).1 ?_, Finset.mem_univ _⟩
    simpa using congrFun h i
  have hzero : ∀ Y ∈ Finset.univ.erase X, Y ∉ flipSet →
      networkRate G r Y X * probDistAt G r P₀ t₀ Y -
        networkRate G r X Y * probDistAt G r P₀ t₀ X = 0 := by
    intro Y _ hYnot
    have hr1 : networkRate G r X Y = 0 := by
      by_contra hnz
      obtain ⟨i, k, hk, rfl⟩ := eq_update_of_networkRate_ne_zero G hnz
      exact hYnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩⟩)
    have hr2 : networkRate G r Y X = 0 := by
      by_contra hnz
      obtain ⟨i, k, hk, hXY⟩ := eq_update_of_networkRate_ne_zero G hnz
      have hupd : Y = Function.update X i (Y i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · have hji := congrFun hXY j
          simpa [hj] using hji.symm
      have hYi : Y i ≠ X i := fun h ↦ hk (by simpa [h] using (congrFun hXY i).symm)
      exact hYnot (hupd ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨Y i, Finset.mem_erase.mpr ⟨hYi, Finset.mem_univ _⟩, rfl⟩⟩)
    simp [hr1, hr2]
  have hrestrict :
      ∑ Y ∈ Finset.univ.erase X,
          (networkRate G r Y X * probDistAt G r P₀ t₀ Y -
            networkRate G r X Y * probDistAt G r P₀ t₀ X) =
        ∑ Y ∈ flipSet,
          (networkRate G r Y X * probDistAt G r P₀ t₀ Y -
            networkRate G r X Y * probDistAt G r P₀ t₀ X) :=
    (Finset.sum_subset hsub hzero).symm
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset V) fun i ↦
        (Finset.univ.erase (X i)).image (fun k ↦ Function.update X i k) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro Y h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
    have hval := congrFun heq i₁
    simp only [Function.update_self, Function.update_of_ne hne] at hval
    exact (Finset.mem_erase.mp hk₁).1 hval.symm
  have hunfold :
      ∑ Y ∈ flipSet,
          (networkRate G r Y X * probDistAt G r P₀ t₀ Y -
            networkRate G r X Y * probDistAt G r P₀ t₀ X) =
        ∑ i : V, ∑ k ∈ Finset.univ.erase (X i),
          (singleFlipRate G r (Function.update X i k) i (X i) *
              probDistAt G r P₀ t₀ (Function.update X i k) -
            singleFlipRate G r X i k * probDistAt G r P₀ t₀ X) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ X i := (Finset.mem_erase.mp hk).1
      have hrev : Function.update (Function.update X i k) i (X i) = X := by
        funext j; by_cases hj : j = i <;> simp [hj]
      have h1 : networkRate G r (Function.update X i k) X =
          singleFlipRate G r (Function.update X i k) i (X i) := by
        rw [show networkRate G r (Function.update X i k) X =
            networkRate G r (Function.update X i k)
              (Function.update (Function.update X i k) i (X i))
          from congrArg (networkRate G r (Function.update X i k)) hrev.symm]
        exact networkRate_update_of_ne G r (Function.update X i k) (i := i) (k := X i)
          (by simpa using hk_ne.symm)
      rw [h1, networkRate_update_of_ne G r X hk_ne]
    · intro k₁ _ k₂ _ heq
      have h := congrFun heq i
      simpa using h
  rwa [hrestrict, hunfold] at hd

end MasterEquation

/-! ### SIS Reaction Rates and Concrete Cycle-Graph Witness -/

section SISReaction

/-- Spontaneous and infection reaction matrices for two-state SIS epidemic spreading
(`0 = susceptible`, `1 = infected`) with recovery rate `γ` (`R0 1 0 = γ`) and infection rate `β`
(`R1 0 1 1 = β`). -/
def sisRates (β γ : ℝ) : ReactionRates 2 where
  R0 := Matrix.of fun a b ↦ if a = 1 ∧ b = 0 then γ else 0
  R1 a b c := if a = 0 ∧ b = 1 ∧ c = 1 then β else 0

@[simp, grind =]
lemma sisRates_R0 (β γ : ℝ) (a b : Fin 2) :
    (sisRates β γ).R0 a b = if a = 1 ∧ b = 0 then γ else 0 := rfl

@[simp, grind =]
lemma sisRates_R1 (β γ : ℝ) (a b c : Fin 2) :
    (sisRates β γ).R1 a b c = if a = 0 ∧ b = 1 ∧ c = 1 then β else 0 := rfl

/-- For `0 ≤ β` and `0 ≤ γ`, `sisRates β γ` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_sisRates {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (sisRates β γ).HasNonnegOffDiag := by
  rw [ReactionRates.hasNonnegOffDiag_iff]
  refine ⟨fun a b _ ↦ ?_, fun a b c _ ↦ ?_⟩ <;> simp only [sisRates_R0, sisRates_R1]
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-- `sisRates β γ` satisfies the zero-diagonal convention for all `β, γ`. -/
theorem isZeroDiag_sisRates (β γ : ℝ) : (sisRates β γ).IsZeroDiag := by
  rw [ReactionRates.isZeroDiag_iff]
  constructor <;> intro a <;> fin_cases a <;> simp

/-- Under `sisRates β γ`, a susceptible node `i` (`X i = 0`) flips to infected (`1`) at rate
`β` times its infected-neighbor count. -/
theorem singleFlipRate_sisRates_infect {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) {X : V → Fin 2} {i : V} (hi : X i = 0) :
    singleFlipRate G (sisRates β γ) X i 1 =
      β * ∑ j : V, if G.Adj i j ∧ X j = 1 then 1 else 0 := by
  rw [singleFlipRate_eq, hi, Fin.sum_univ_two]
  simp

/-- Under `sisRates β γ`, an infected node `i` (`X i = 1`) recovers to susceptible (`0`) at rate
`γ`. -/
theorem singleFlipRate_sisRates_recover {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) {X : V → Fin 2} {i : V} (hi : X i = 1) :
    singleFlipRate G (sisRates β γ) X i 0 = γ := by
  rw [singleFlipRate_eq, hi, Fin.sum_univ_two]
  simp

/-- Non-vacuity witness on `SimpleGraph.cycleGraph 4`: the SIS dynamics with `β = 2, γ = 1` from
point mass at `!(0, 1, 0, 0)` remains a valid probability distribution at `t = 1` satisfying the
single-site master equation and giving infection rate `2` at vertex `0` (`adj` to `1`). -/
theorem sis_cycleGraph_four_witness :
    let G := SimpleGraph.cycleGraph 4
    let r := sisRates 2 1
    let X₀ : Fin 4 → Fin 2 := ![0, 1, 0, 0]
    let P₀ : (Fin 4 → Fin 2) → ℝ := fun X ↦ if X = X₀ then 1 else 0
    r.HasNonnegOffDiag ∧
      r.IsZeroDiag ∧
      ProbabilityTheory.IsProbDist (probDistAt G r P₀ 1) ∧
      singleFlipRate G r X₀ 0 1 = 2 := by
  refine ⟨hasNonnegOffDiag_sisRates (by norm_num) (by norm_num), isZeroDiag_sisRates 2 1,
    isProbDist_probDistAt (SimpleGraph.cycleGraph 4)
      (hasNonnegOffDiag_sisRates (by norm_num) (by norm_num))
      (ProbabilityTheory.isProbDist_ite_eq ![0, 1, 0, 0]) zero_le_one, ?_⟩
  rw [singleFlipRate_sisRates_infect _ _ _ (by decide)]
  rw [Fin.sum_univ_four]
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h02 : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
  have h03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
  simp [h01, h02, h03]

end SISReaction

end Papers.arxiv_2111_07643
