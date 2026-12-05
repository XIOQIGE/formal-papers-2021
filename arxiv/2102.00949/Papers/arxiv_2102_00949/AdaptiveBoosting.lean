module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Daróczy, Katalin Friedl, László
   Kabódi, Attila Pereszlényi, Dániel Szabó, "Quantum Inspired Adaptive Boosting",
   arXiv:2102.00949, https://arxiv.org/abs/2102.00949. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2102_00949.Defs
public import Papers.arxiv_2102_00949.PowerIteration

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Adaptive Stochastic Boosting, Matrix Formulation, Counterexamples & Convergence

This module formalizes Section 4.1 of Bálint Daróczy, Katalin Friedl, László Kabódi, Attila
Pereszlényi, and Dániel Szabó, *"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`,
`main.tex:444-534`), including Algorithm 3 (``), its matrix formulation,
combinatorial interpretations of `M' M` and `M M'`, counterexamples to the unguarded convergence
claim of Theorem 4.1, and the sharp repaired convergence theorem with explicit exponential rate
and complete combinatorial characterization.

## Main definitions

* `Papers.arxiv_2102_00949.errorMatrix` (`M`) and `accuracyMatrix` (`M'`): the `N × W` error
  matrix and `W × N` accuracy matrix (`main.tex:509-513`).
* `Papers.arxiv_2102_00949.sampleWeightIter`, `learnerWeightIter`, `aggrWeightIter`: the
  matrix-form iterative weight vectors `p^{(t)}`, `w^{(t)}`, and `w_aggr^{(t)}`
  (`main.tex:474-491, 514-518`).
* `Papers.arxiv_2102_00949.weightedScore` and `finalClassifier`: Algorithm 3's final
  threshold classifier `h_f(x) = 1 ⇔ ∑_θ h_θ(x) w_θ > 0.5` (`main.tex:499-503`).
* `Papers.arxiv_2102_00949.correctnessProfile`: the boolean correctness vector of sample `i`
  across all weak learners.

## Main results

* `Papers.arxiv_2102_00949.accuracyMulError_apply`,
  `Papers.arxiv_2102_00949.errorMulAccuracy_apply`,
  `Papers.arxiv_2102_00949.errorMulAccuracy_isHermitian`,
  `Papers.arxiv_2102_00949.pow_accuracyMulError_eq`: matrix identities and symmetry of `M M'`
  under negation pairing (`main.tex:520-528`).
* `Papers.arxiv_2102_00949.thm_boosting_counterexample_oscillating` and
  `Papers.arxiv_2102_00949.thm_boosting_counterexample_zero_matrix`: compiling counterexamples
  showing literal Theorem 4.1 (`main.tex:529-533`) fails under negation pairing alone (period-2
  oscillation when `M M'` is an unbalanced complete bipartite graph, and zero matrix when all
  samples share one correctness profile).
* `Papers.arxiv_2102_00949.thm_boosting_converges_of_spectral_gap`: repaired Theorem 4.1 with
  explicit exponential convergence rate `O((Λ₂ / Λ)^t)` under the strict active eigenvalue-gap
  condition `eigProj hSym (-Λ) p₀ = 0`.
* `Papers.arxiv_2102_00949.thm_boosting_converges_of_three_profiles`: unconditional convergence
  with exponential rate whenever at least `3` distinct sample correctness profiles occur.
* `Papers.arxiv_2102_00949.thm_boosting_converges_iff`: complete `iff` characterization for
  `M M' ≠ 0` (converges iff `≥ 3` profiles or `2` equal-sized profiles).
* `Papers.arxiv_2102_00949.thm_boosting_nonvacuity`: intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2102_00949

open Finset Filter Matrix
open scoped Topology

section Matrices

variable {X : Type*} {N W : ℕ}

/-- The `N × W` error matrix `M` with entries `M_{i,θ} = 1 - a_{i,θ}` (`main.tex:509-511`). -/
def errorMatrix (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    Matrix (Fin N) (Fin W) ℝ :=
  Matrix.of fun i θ ↦ 1 - correctness x y (h θ) i

/-- The `W × N` accuracy matrix `M'` with entries `M'_{θ,i} = a_{i,θ}` (`main.tex:512-513`). -/
def accuracyMatrix (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    Matrix (Fin W) (Fin N) ℝ :=
  Matrix.of fun θ i ↦ correctness x y (h θ) i

theorem errorMatrix_apply (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i : Fin N) (θ : Fin W) :
    errorMatrix x y h i θ = 1 - correctness x y (h θ) i := by
  rfl

theorem accuracyMatrix_apply (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (θ : Fin W) (i : Fin N) :
    accuracyMatrix x y h θ i = correctness x y (h θ) i := by
  rfl

theorem accuracyMatrix_eq_one_sub_transpose (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (θ : Fin W) (i : Fin N) :
    accuracyMatrix x y h θ i = 1 - (errorMatrix x y h)ᵀ θ i := by
  rw [accuracyMatrix_apply, Matrix.transpose_apply, errorMatrix_apply]
  ring

theorem errorMatrix_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i : Fin N) (θ : Fin W) :
    0 ≤ errorMatrix x y h i θ := by
  rw [errorMatrix_apply]
  linarith [correctness_le_one x y (h θ) i]

theorem accuracyMatrix_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (θ : Fin W) (i : Fin N) :
    0 ≤ accuracyMatrix x y h θ i :=
  correctness_nonneg x y (h θ) i

theorem errorMatrix_le_one (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i : Fin N) (θ : Fin W) :
    errorMatrix x y h i θ ≤ 1 := by
  rw [errorMatrix_apply]
  linarith [correctness_nonneg x y (h θ) i]

theorem accuracyMatrix_le_one (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (θ : Fin W) (i : Fin N) :
    accuracyMatrix x y h θ i ≤ 1 :=
  correctness_le_one x y (h θ) i

/-- Combinatorial interpretation of `(M' M)_{θ₁, θ₂}` (`main.tex:520-521`): the number of
training samples where `h_{θ₁}` is correct and `h_{θ₂}` errs. -/
theorem accuracyMulError_apply (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (θ₁ θ₂ : Fin W) :
    (accuracyMatrix x y h * errorMatrix x y h) θ₁ θ₂ =
      ((univ.filter fun i : Fin N ↦ h θ₁ (x i) = y i ∧ h θ₂ (x i) ≠ y i).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ i : Fin N,
      accuracyMatrix x y h θ₁ i * errorMatrix x y h i θ₂ =
        if h θ₁ (x i) = y i ∧ h θ₂ (x i) ≠ y i then 1 else 0 := by
    intro i
    rw [accuracyMatrix_apply, errorMatrix_apply, correctness_eq_ite, one_sub_correctness_eq_ite]
    by_cases h1 : h θ₁ (x i) = y i <;> by_cases h2 : h θ₂ (x i) = y i <;> simp [h1, h2]
  simp_rw [hterm]
  simp

/-- Combinatorial interpretation of `(M M')_{i, j}` (`main.tex:522-523`): the number of weak
learners that err on `x_i` and are correct on `x_j`. -/
theorem errorMulAccuracy_apply (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i j : Fin N) :
    (errorMatrix x y h * accuracyMatrix x y h) i j =
      ((univ.filter fun θ : Fin W ↦ h θ (x i) ≠ y i ∧ h θ (x j) = y j).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ θ : Fin W,
      errorMatrix x y h i θ * accuracyMatrix x y h θ j =
        if h θ (x i) ≠ y i ∧ h θ (x j) = y j then 1 else 0 := by
    intro θ
    rw [errorMatrix_apply, accuracyMatrix_apply, one_sub_correctness_eq_ite, correctness_eq_ite]
    by_cases h1 : h θ (x i) = y i <;> by_cases h2 : h θ (x j) = y j <;> simp [h1, h2]
  simp_rw [hterm]
  simp

theorem errorMulAccuracy_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i j : Fin N) :
    0 ≤ (errorMatrix x y h * accuracyMatrix x y h) i j := by
  rw [errorMulAccuracy_apply]
  exact Nat.cast_nonneg _

theorem errorMulAccuracy_diag_eq_zero (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (i : Fin N) :
    (errorMatrix x y h * accuracyMatrix x y h) i i = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun θ _ ↦ ?_
  rw [errorMatrix_apply, accuracyMatrix_apply, mul_comm, correctness_mul_one_sub]

/-- `M' M` need not be symmetric even under negation pairing (`main.tex:522`). -/
theorem accuracyMulError_not_always_symm :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Bool) (h : Fin 2 → ℝ → Bool),
      HasNegationPairing h ∧
        (accuracyMatrix x y h * errorMatrix x y h) 0 1 ≠
          (accuracyMatrix x y h * errorMatrix x y h) 1 0 := by
  let x : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 3 → Bool := ![false, false, true]
  let h : Fin 2 → ℝ → Bool := fun θ _ ↦ θ == 1
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm (Equiv.swap 0 1) fun θ _ ↦ by fin_cases θ <;> rfl
  refine ⟨x, y, h, hp, ?_⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_three, accuracyMatrix_apply, errorMatrix_apply, correctness_eq_ite, y, h]
  norm_num

/-- Correctness profile of sample `i` across all `W` weak learners. -/
def correctnessProfile (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) (i : Fin N) :
    Fin W → Bool :=
  fun θ ↦ decide (h θ (x i) = y i)

/-- Under negation pairing, `M M'` is symmetric (`main.tex:524`). -/
theorem errorMulAccuracy_isHermitian {x : Fin N → X} {y : Fin N → Bool} {h : Fin W → X → Bool}
    (hp : HasNegationPairing h) :
    (errorMatrix x y h * accuracyMatrix x y h).IsHermitian := by
  rcases (hasNegationPairing_iff h).mp hp with ⟨σ, hσ⟩
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, errorMatrix_apply,
    accuracyMatrix_apply]
  rw [← Equiv.sum_comp σ fun θ ↦ (1 - correctness x y (h θ) j) * correctness x y (h θ) i]
  refine sum_congr rfl fun θ _ ↦ ?_
  have hfun : h (σ θ) = fun z ↦ !(h θ z) := funext (hσ θ)
  rw [hfun, correctness_not, correctness_not]
  ring

/-- Under negation pairing, `(M M')_{i,j}` equals half the Hamming distance between the
correctness profiles of samples `i` and `j`. -/
theorem two_mul_errorMulAccuracy_eq_hamming {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h) (i j : Fin N) :
    2 * (errorMatrix x y h * accuracyMatrix x y h) i j =
      ((univ.filter fun θ : Fin W ↦
        correctnessProfile x y h i θ ≠ correctnessProfile x y h j θ).card : ℝ) := by
  have hsym : (errorMatrix x y h * accuracyMatrix x y h) j i =
      (errorMatrix x y h * accuracyMatrix x y h) i j := by
    have hH := errorMulAccuracy_isHermitian (x := x) (y := y) hp
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hH
    simpa [Matrix.conjTranspose_apply] using hij
  have h2 :
      2 * (errorMatrix x y h * accuracyMatrix x y h) i j =
        (errorMatrix x y h * accuracyMatrix x y h) i j +
          (errorMatrix x y h * accuracyMatrix x y h) j i := by linarith
  rw [h2, errorMulAccuracy_apply, errorMulAccuracy_apply, ← Nat.cast_add]
  congr 1
  have hdisj :
      Disjoint
        (univ.filter fun θ : Fin W ↦ h θ (x i) ≠ y i ∧ h θ (x j) = y j)
        (univ.filter fun θ : Fin W ↦ h θ (x j) ≠ y j ∧ h θ (x i) = y i) := by
    rw [Finset.disjoint_filter]
    intro θ _ h1 h2
    exact h1.1 h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext θ
  simp only [mem_union, mem_filter, mem_univ, true_and, correctnessProfile, ne_eq,
    decide_eq_decide]
  by_cases h1 : h θ (x i) = y i <;> by_cases h2 : h θ (x j) = y j <;> simp [h1, h2]

theorem errorMulAccuracy_pos_iff {x : Fin N → X} {y : Fin N → Bool} {h : Fin W → X → Bool}
    (hp : HasNegationPairing h) (i j : Fin N) :
    0 < (errorMatrix x y h * accuracyMatrix x y h) i j ↔
      correctnessProfile x y h i ≠ correctnessProfile x y h j := by
  have h2 := two_mul_errorMulAccuracy_eq_hamming (x := x) (y := y) hp i j
  constructor
  · intro hpos hEq
    have hcard :
        (univ.filter fun θ : Fin W ↦
          correctnessProfile x y h i θ ≠ correctnessProfile x y h j θ).card = 0 := by
      simp [hEq]
    rw [hcard, Nat.cast_zero] at h2
    linarith
  · intro hne
    have hex : ∃ θ : Fin W, correctnessProfile x y h i θ ≠ correctnessProfile x y h j θ :=
      Function.ne_iff.mp hne
    rcases hex with ⟨θ, hθ⟩
    have hcard_pos :
        0 < (univ.filter fun ϑ : Fin W ↦
          correctnessProfile x y h i ϑ ≠ correctnessProfile x y h j ϑ).card :=
      Finset.card_pos.mpr ⟨θ, mem_filter.mpr ⟨mem_univ _, hθ⟩⟩
    have hreal : (0 : ℝ) <
        ((univ.filter fun ϑ : Fin W ↦
          correctnessProfile x y h i ϑ ≠ correctnessProfile x y h j ϑ).card : ℝ) :=
      Nat.cast_pos.mpr hcard_pos
    linarith

/-- Matrix power identity `(M' M)^t = M' (M M')^{t-1} M` for `t ≥ 1` (`main.tex:527`). -/
theorem pow_accuracyMulError_eq (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    ∀ t : ℕ, 1 ≤ t →
      (accuracyMatrix x y h * errorMatrix x y h) ^ t =
        accuracyMatrix x y h * (errorMatrix x y h * accuracyMatrix x y h) ^ (t - 1) *
          errorMatrix x y h := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  clear ht
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]

theorem pow_accuracyMulError_mul_accuracy (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (t : ℕ) :
    (accuracyMatrix x y h * errorMatrix x y h) ^ t * accuracyMatrix x y h =
      accuracyMatrix x y h * (errorMatrix x y h * accuracyMatrix x y h) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']
      simp only [Matrix.mul_assoc]

end Matrices

section Algorithm3AndIterations

variable {X : Type*} {N W : ℕ}

/-- Initial uniform sample distribution `p^{(1)}_i = 1 / N` (`main.tex:518`). -/
noncomputable def uniformSampleWeight (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ (N : ℝ)⁻¹

theorem uniformSampleWeight_nonneg (N : ℕ) (i : Fin N) : 0 ≤ uniformSampleWeight N i :=
  inv_nonneg.mpr (Nat.cast_nonneg N)

theorem uniformSampleWeight_pos [NeZero N] (i : Fin N) : 0 < uniformSampleWeight N i :=
  inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))

theorem uniformSampleWeight_ne_zero [NeZero N] : uniformSampleWeight N ≠ 0 := by
  intro h0
  have hi := congrArg (fun f : Fin N → ℝ ↦ f ⟨0, NeZero.pos N⟩) h0
  exact (uniformSampleWeight_pos ⟨0, NeZero.pos N⟩).ne' hi

/-- Matrix-form sample weight vector `p^{(t+1)}` (with `t = 0` corresponding to `p^{(1)} = 1/N`)
from Section 4.1 (`main.tex:514-518`). -/
noncomputable def sampleWeightIter (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    ℕ → Fin N → ℝ
  | 0 => uniformSampleWeight N
  | t + 1 =>
      l1Normalize (errorMatrix x y h *ᵥ
        l1Normalize (accuracyMatrix x y h *ᵥ sampleWeightIter x y h t))

/-- Matrix-form weak-learner weight vector `w^{(t+1)}` (`main.tex:481, 514-518`). -/
noncomputable def learnerWeightIter (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (t : ℕ) : Fin W → ℝ :=
  l1Normalize (accuracyMatrix x y h *ᵥ sampleWeightIter x y h t)

/-- Aggregated weak-learner weight vector `w_aggr^{(t+1)}` from Algorithm 3 (`main.tex:475, 483`),
starting at `w_aggr^{(1)} = 0` (`t = 0`). -/
noncomputable def aggrWeightIter (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    ℕ → Fin W → ℝ
  | 0 => 0
  | t + 1 => l1Normalize (aggrWeightIter x y h t + learnerWeightIter x y h t)

/-- Weighted ensemble score `∑_θ h_θ(x_new) * w_θ` (`main.tex:499`). -/
def weightedScore (h : Fin W → X → Bool) (w : Fin W → ℝ) (x_new : X) : ℝ :=
  ∑ θ : Fin W, boolToReal (h θ x_new) * w θ

/-- Final threshold classifier `h_f(x_new) = 1 ⇔ ∑_θ h_θ(x_new) * w_θ > 0.5` of Algorithm 3
(`main.tex:499-503`). -/
noncomputable def finalClassifier (h : Fin W → X → Bool) (w : Fin W → ℝ) (x_new : X) : Bool :=
  decide ((1 / 2 : ℝ) < weightedScore h w x_new)

/-- **Sampling-to-matrix bridge (`main.tex:479, 488, 517`)**: If sample indices are drawn
independently from `p : PMF (Fin N)`, the expected single-sample correctness of `h_θ` equals
`(M' *ᵥ p_real) θ`, so the expected accuracy sum over `N` draws equals `N * (M' *ᵥ p_real) θ`. -/
theorem expected_sampling_accuracy_eq_mulVec (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (p : PMF (Fin N)) (θ : Fin W) :
    (∑ _k : Fin N, ∑ i : Fin N, (p i).toReal * correctness x y (h θ) i) =
      (N : ℝ) * (accuracyMatrix x y h *ᵥ fun i ↦ (p i).toReal) θ := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.mulVec, dotProduct,
    accuracyMatrix_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma mulVec_errorMatrix_nonneg (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) {w : Fin W → ℝ} (hw : ∀ θ, 0 ≤ w θ) (i : Fin N) :
    0 ≤ (errorMatrix x y h *ᵥ w) i := by
  rw [Matrix.mulVec, dotProduct]
  exact sum_nonneg fun θ _ ↦ mul_nonneg (errorMatrix_nonneg x y h i θ) (hw θ)

private lemma mulVec_accuracyMatrix_nonneg (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (θ : Fin W) :
    0 ≤ (accuracyMatrix x y h *ᵥ p) θ := by
  rw [Matrix.mulVec, dotProduct]
  exact sum_nonneg fun i _ ↦ mul_nonneg (accuracyMatrix_nonneg x y h θ i) (hp i)

theorem sampleWeightIter_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (t : ℕ) (i : Fin N) :
    0 ≤ sampleWeightIter x y h t i := by
  induction t generalizing i with
  | zero => exact uniformSampleWeight_nonneg N i
  | succ t ih =>
      rw [sampleWeightIter]
      refine l1Normalize_nonneg (fun j ↦ ?_) i
      exact mulVec_errorMatrix_nonneg x y h
        (fun θ ↦ l1Normalize_nonneg (mulVec_accuracyMatrix_nonneg x y h ih) θ) j

theorem learnerWeightIter_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (t : ℕ) (θ : Fin W) :
    0 ≤ learnerWeightIter x y h t θ :=
  l1Normalize_nonneg (mulVec_accuracyMatrix_nonneg x y h (sampleWeightIter_nonneg x y h t)) θ

theorem aggrWeightIter_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (t : ℕ) (θ : Fin W) :
    0 ≤ aggrWeightIter x y h t θ := by
  induction t generalizing θ with
  | zero => simp [aggrWeightIter]
  | succ t ih =>
      rw [aggrWeightIter]
      exact l1Normalize_nonneg
        (fun ϑ ↦ add_nonneg (ih ϑ) (learnerWeightIter_nonneg x y h t ϑ)) θ

private lemma mulVec_accuracy_pow_ne_zero {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) (t : ℕ) :
    accuracyMatrix x y h *ᵥ
      ((errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ uniformSampleWeight N) ≠ 0 := by
  have hSym := errorMulAccuracy_isHermitian (x := x) (y := y) hp
  intro h0
  have hpow := mulVec_pow_ne_zero hSym hAv (t + 1)
  apply hpow
  rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- Exact power-iteration formula for `p^{(t+1)}` (`main.tex:517-518`):
`sampleWeightIter x y h t = l1Normalize ((M M')^t *ᵥ p^{(1)})`. -/
theorem sampleWeightIter_eq_l1Normalize_pow [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) (t : ℕ) :
    sampleWeightIter x y h t =
      l1Normalize ((errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ uniformSampleWeight N) := by
  have hSym := errorMulAccuracy_isHermitian (x := x) (y := y) hp
  induction t with
  | zero =>
      ext i
      rw [sampleWeightIter, pow_zero, Matrix.one_mulVec, l1Normalize_apply,
        l1Norm_eq_sum_of_nonneg (uniformSampleWeight_nonneg N)]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hsum : ∑ _j : Fin N, uniformSampleWeight N _j = 1 := by
        simp only [uniformSampleWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hNne
      rw [hsum, div_one]
  | succ t ih =>
      rw [sampleWeightIter, ih]
      set v := (errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ uniformSampleWeight N
      have hv_ne : v ≠ 0 := mulVec_pow_ne_zero hSym hAv t
      have hnv_pos : 0 < l1Norm v := l1Norm_pos_of_ne_zero hv_ne
      have hMv_ne : accuracyMatrix x y h *ᵥ v ≠ 0 := mulVec_accuracy_pow_ne_zero hp hAv t
      have h1 : accuracyMatrix x y h *ᵥ l1Normalize v =
          (l1Norm v)⁻¹ • (accuracyMatrix x y h *ᵥ v) := by
        rw [l1Normalize_eq_smul v, Matrix.mulVec_smul]
      rw [h1, l1Normalize_smul_pos (inv_pos.mpr hnv_pos),
        l1Normalize_eq_smul (accuracyMatrix x y h *ᵥ v), Matrix.mulVec_smul,
        l1Normalize_smul_pos (inv_pos.mpr (l1Norm_pos_of_ne_zero hMv_ne)),
        Matrix.mulVec_mulVec]
      simp only [v, Matrix.mulVec_mulVec, ← pow_succ']

/-- Exact power-iteration formula for `w^{(t+1)}` (`main.tex:518`):
`learnerWeightIter x y h t = l1Normalize (M' *ᵥ ((M M')^t *ᵥ p^{(1)}))` and
`learnerWeightIter x y h t = l1Normalize ((M' M)^t *ᵥ w^{(1)})`. -/
theorem learnerWeightIter_eq_l1Normalize_accuracy_pow [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) (t : ℕ) :
    learnerWeightIter x y h t =
      l1Normalize (accuracyMatrix x y h *ᵥ
        ((errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ uniformSampleWeight N)) := by
  have hSym := errorMulAccuracy_isHermitian (x := x) (y := y) hp
  rw [learnerWeightIter, sampleWeightIter_eq_l1Normalize_pow hp hAv t]
  set v := (errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ uniformSampleWeight N
  have hnv_pos : 0 < l1Norm v := l1Norm_pos_of_ne_zero (mulVec_pow_ne_zero hSym hAv t)
  rw [l1Normalize_eq_smul v, Matrix.mulVec_smul, l1Normalize_smul_pos (inv_pos.mpr hnv_pos)]

theorem learnerWeightIter_eq_l1Normalize_pow [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) (t : ℕ) :
    learnerWeightIter x y h t =
      l1Normalize ((accuracyMatrix x y h * errorMatrix x y h) ^ t *ᵥ
        learnerWeightIter x y h 0) := by
  rw [learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv t,
    learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv 0]
  simp only [pow_zero, Matrix.one_mulVec]
  have hM0_ne : accuracyMatrix x y h *ᵥ uniformSampleWeight N ≠ 0 := by
    simpa only [pow_zero, Matrix.one_mulVec] using mulVec_accuracy_pow_ne_zero hp hAv 0
  have hnorm_pos : 0 < l1Norm (accuracyMatrix x y h *ᵥ uniformSampleWeight N) :=
    l1Norm_pos_of_ne_zero hM0_ne
  rw [l1Normalize_eq_smul (accuracyMatrix x y h *ᵥ uniformSampleWeight N), Matrix.mulVec_smul,
    l1Normalize_smul_pos (inv_pos.mpr hnorm_pos), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    pow_accuracyMulError_mul_accuracy]

theorem learnerWeightIter_ne_zero [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) (t : ℕ) :
    learnerWeightIter x y h t ≠ 0 := by
  rw [learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv t]
  have hne := mulVec_accuracy_pow_ne_zero hp hAv t
  have hpos := l1Norm_pos_of_ne_zero hne
  intro h0
  have h1 := l1Norm_l1Normalize_eq_one hne
  rw [h0, (l1Norm_eq_zero_iff 0).mpr rfl] at h1
  norm_num at h1

theorem aggrWeightIter_one_eq [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) :
    aggrWeightIter x y h 1 = learnerWeightIter x y h 0 := by
  rw [aggrWeightIter, aggrWeightIter, zero_add]
  have hne := learnerWeightIter_ne_zero hp hAv 0
  have h1 : l1Norm (learnerWeightIter x y h 0) = 1 := by
    rw [learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv 0]
    exact l1Norm_l1Normalize_eq_one (mulVec_accuracy_pow_ne_zero hp hAv 0)
  ext θ
  rw [l1Normalize_apply, h1, div_one]

theorem l1Norm_aggrWeightIter_eq_one [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0) :
    ∀ t : ℕ, 1 ≤ t → l1Norm (aggrWeightIter x y h t) = 1 := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [aggrWeightIter]
  refine l1Norm_l1Normalize_eq_one fun hzero ↦ ?_
  have hw_ne := learnerWeightIter_ne_zero hp hAv k
  apply hw_ne
  ext θ
  have h0 := congrArg (fun f : Fin W → ℝ ↦ f θ) hzero
  simp only [Pi.add_apply, Pi.zero_apply] at h0 ⊢
  linarith [aggrWeightIter_nonneg x y h k θ, learnerWeightIter_nonneg x y h k θ]

/-- For `t ≥ 1`, `aggrWeightIter` satisfies the exact geometric moving average recurrence
`w_aggr^{(t+2)} = (1/2) • w_aggr^{(t+1)} + (1/2) • w^{(t+1)}`. -/
theorem aggrWeightIter_succ_eq_avg [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0)
    (t : ℕ) (ht : 1 ≤ t) :
    aggrWeightIter x y h (t + 1) =
      (1 / 2 : ℝ) • aggrWeightIter x y h t + (1 / 2 : ℝ) • learnerWeightIter x y h t := by
  have hna : l1Norm (aggrWeightIter x y h t) = 1 := l1Norm_aggrWeightIter_eq_one hp hAv t ht
  have hnw : l1Norm (learnerWeightIter x y h t) = 1 := by
    rw [learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv t]
    exact l1Norm_l1Normalize_eq_one (mulVec_accuracy_pow_ne_zero hp hAv t)
  have hnsum : l1Norm (aggrWeightIter x y h t + learnerWeightIter x y h t) = 2 := by
    rw [l1Norm_eq_sum_of_nonneg (v := aggrWeightIter x y h t + learnerWeightIter x y h t)
          (fun θ ↦ add_nonneg (aggrWeightIter_nonneg x y h t θ)
            (learnerWeightIter_nonneg x y h t θ))]
    simp only [Pi.add_apply, sum_add_distrib,
      ← l1Norm_eq_sum_of_nonneg (aggrWeightIter_nonneg x y h t),
      ← l1Norm_eq_sum_of_nonneg (learnerWeightIter_nonneg x y h t), hna, hnw]
    norm_num
  ext θ
  rw [aggrWeightIter, l1Normalize_apply, hnsum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Algorithm3AndIterations

section Counterexamples

/-- **Counterexample 1 to literal Theorem 4.1 (`main.tex:525-533`)**: On a non-degenerate
3-sample dataset in `ℝ` with 2 distinct negation-paired weak learners (`M M' ≠ 0`, `M M' p₀ ≠ 0`,
strictly positive iterates with no division by zero), NONE of `sampleWeightIter`,
`learnerWeightIter`, or `aggrWeightIter` converges: `sampleWeightIter` alternates between
`(1/3, 1/3, 1/3)` and `(1/4, 1/4, 1/2)`, `learnerWeightIter` alternates between `(2/3, 1/3)` and
`(1/2, 1/2)`, and `aggrWeightIter` has distinct even/odd limit points `(11/18, 7/18)` and
`(5/9, 4/9)`. -/
theorem thm_boosting_counterexample_oscillating :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Bool) (h : Fin 2 → ℝ → Bool),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight 3 ≠ 0 ∧
        (∀ t i, 0 < sampleWeightIter x y h t i) ∧
        (∀ t θ, 0 < learnerWeightIter x y h t θ) ∧
        (¬ ∃ L : Fin 3 → ℝ, Tendsto (sampleWeightIter x y h) atTop (𝓝 L)) ∧
        (¬ ∃ L : Fin 2 → ℝ, Tendsto (learnerWeightIter x y h) atTop (𝓝 L)) ∧
        (¬ ∃ L : Fin 2 → ℝ, Tendsto (aggrWeightIter x y h) atTop (𝓝 L)) := by
  let x : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 3 → Bool := ![false, false, true]
  let h : Fin 2 → ℝ → Bool := fun θ _ ↦ θ == 1
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : Function.Injective h := by
    intro a b hab
    have h0 := congrFun hab 0
    fin_cases a <;> fin_cases b <;> simp [h] at h0 ⊢
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm (Equiv.swap 0 1) fun θ _ ↦ by fin_cases θ <;> rfl
  have hM'p0 : accuracyMatrix x y h *ᵥ uniformSampleWeight 3 = ![2 / 3, 1 / 3] := by
    ext θ
    fin_cases θ <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, accuracyMatrix_apply,
          correctness_eq_ite, uniformSampleWeight, y, h, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
  have hw0 : learnerWeightIter x y h 0 = ![2 / 3, 1 / 3] := by
    rw [learnerWeightIter, sampleWeightIter, hM'p0]
    have hnorm : l1Norm (![2 / 3, 1 / 3] : Fin 2 → ℝ) = 1 := by
      rw [l1Norm_eq_sum_abs, Fin.sum_univ_two]
      norm_num
    ext θ
    rw [l1Normalize_apply, hnorm, div_one]
  have hMw0 : errorMatrix x y h *ᵥ ![2 / 3, 1 / 3] = ![1 / 3, 1 / 3, 2 / 3] := by
    ext i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, errorMatrix_apply,
          correctness_eq_ite, y, h, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight 3 ≠ 0 := by
    rw [← Matrix.mulVec_mulVec, hM'p0, hMw0]
    intro h0
    have h00 := congrArg (fun f : Fin 3 → ℝ ↦ f 0) h0
    norm_num at h00
  have hp1 : sampleWeightIter x y h 1 = ![1 / 4, 1 / 4, 1 / 2] := by
    change l1Normalize (errorMatrix x y h *ᵥ learnerWeightIter x y h 0) = ![1 / 4, 1 / 4, 1 / 2]
    rw [hw0, hMw0]
    have hnorm : l1Norm (![1 / 3, 1 / 3, 2 / 3] : Fin 3 → ℝ) = 4 / 3 := by
      rw [l1Norm_eq_sum_abs, Fin.sum_univ_three]
      norm_num
    ext i
    rw [l1Normalize_apply, hnorm]
    fin_cases i <;> norm_num
  have hM'p1 : accuracyMatrix x y h *ᵥ ![1 / 4, 1 / 4, 1 / 2] = ![1 / 2, 1 / 2] := by
    ext θ
    fin_cases θ <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, accuracyMatrix_apply,
          correctness_eq_ite, y, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
  have hw1 : learnerWeightIter x y h 1 = ![1 / 2, 1 / 2] := by
    rw [learnerWeightIter, hp1, hM'p1]
    have hnorm : l1Norm (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 1 := by
      rw [l1Norm_eq_sum_abs, Fin.sum_univ_two]
      norm_num
    ext θ
    rw [l1Normalize_apply, hnorm, div_one]
  have hMw1 : errorMatrix x y h *ᵥ ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, errorMatrix_apply,
          correctness_eq_ite, y, h, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have hp2 : sampleWeightIter x y h 2 = uniformSampleWeight 3 := by
    change l1Normalize (errorMatrix x y h *ᵥ learnerWeightIter x y h 1) = uniformSampleWeight 3
    rw [hw1, hMw1]
    have hnorm : l1Norm (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℝ) = 3 / 2 := by
      rw [l1Norm_eq_sum_abs, Fin.sum_univ_three]
      norm_num
    ext i
    rw [l1Normalize_apply, hnorm, uniformSampleWeight]
    fin_cases i <;> norm_num
  have hperiod_p : ∀ t : ℕ, sampleWeightIter x y h (t + 2) = sampleWeightIter x y h t := by
    intro t
    induction t with
    | zero => exact hp2
    | succ t ih =>
        rw [sampleWeightIter, ih]
        rfl
  have hperiod_w : ∀ t : ℕ, learnerWeightIter x y h (t + 2) = learnerWeightIter x y h t := by
    intro t
    rw [learnerWeightIter, hperiod_p, learnerWeightIter]
  have hp_even : ∀ k : ℕ, sampleWeightIter x y h (2 * k) = uniformSampleWeight 3 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2, hperiod_p, ih]
  have hp_odd : ∀ k : ℕ, sampleWeightIter x y h (2 * k + 1) = ![1 / 4, 1 / 4, 1 / 2] := by
    intro k
    induction k with
    | zero => exact hp1
    | succ k ih =>
        have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [h2, hperiod_p, ih]
  have hw_even : ∀ k : ℕ, learnerWeightIter x y h (2 * k) = ![2 / 3, 1 / 3] := by
    intro k
    induction k with
    | zero => exact hw0
    | succ k ih =>
        have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2, hperiod_w, ih]
  have hw_odd : ∀ k : ℕ, learnerWeightIter x y h (2 * k + 1) = ![1 / 2, 1 / 2] := by
    intro k
    induction k with
    | zero => exact hw1
    | succ k ih =>
        have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [h2, hperiod_w, ih]
  have hp_pos : ∀ t i, 0 < sampleWeightIter x y h t i := by
    intro t i
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · rw [hp_even k]
      exact uniformSampleWeight_pos i
    · rw [hp_odd k]
      fin_cases i <;> norm_num
  have hw_pos : ∀ t θ, 0 < learnerWeightIter x y h t θ := by
    intro t θ
    rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
    · rw [hw_even k]
      fin_cases θ <;> norm_num
    · rw [hw_odd k]
      fin_cases θ <;> norm_num
  have hno_p : ¬ ∃ L : Fin 3 → ℝ, Tendsto (sampleWeightIter x y h) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have ht0 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have ht1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h1 : Tendsto (fun k : ℕ ↦ sampleWeightIter x y h (2 * k)) atTop (𝓝 L) := hL.comp ht0
    have h2 : Tendsto (fun k : ℕ ↦ sampleWeightIter x y h (2 * k + 1)) atTop (𝓝 L) := hL.comp ht1
    simp_rw [hp_even] at h1
    simp_rw [hp_odd] at h2
    have hEq : uniformSampleWeight 3 = ![1 / 4, 1 / 4, 1 / 2] :=
      (tendsto_nhds_unique tendsto_const_nhds h1).trans (tendsto_nhds_unique h2 tendsto_const_nhds)
    have h0 := congrArg (fun f : Fin 3 → ℝ ↦ f 0) hEq
    norm_num [uniformSampleWeight] at h0
  have hno_w : ¬ ∃ L : Fin 2 → ℝ, Tendsto (learnerWeightIter x y h) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have ht0 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have ht1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have h1 : Tendsto (fun k : ℕ ↦ learnerWeightIter x y h (2 * k)) atTop (𝓝 L) := hL.comp ht0
    have h2 : Tendsto (fun k : ℕ ↦ learnerWeightIter x y h (2 * k + 1)) atTop (𝓝 L) := hL.comp ht1
    simp_rw [hw_even] at h1
    simp_rw [hw_odd] at h2
    have hEq : (![2 / 3, 1 / 3] : Fin 2 → ℝ) = ![1 / 2, 1 / 2] :=
      (tendsto_nhds_unique tendsto_const_nhds h1).trans (tendsto_nhds_unique h2 tendsto_const_nhds)
    have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0) hEq
    norm_num at h0
  have hno_aggr : ¬ ∃ L : Fin 2 → ℝ, Tendsto (aggrWeightIter x y h) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hL0 := tendsto_pi_nhds.mp hL 0
    have ht1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have ht2 : Tendsto (fun k : ℕ ↦ 2 * k + 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have ht3 : Tendsto (fun k : ℕ ↦ 2 * k + 3) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have heven1 : Tendsto (fun k : ℕ ↦ aggrWeightIter x y h (2 * k + 1) 0) atTop (𝓝 (L 0)) :=
      hL0.comp ht1
    have heven2 : Tendsto (fun k : ℕ ↦ aggrWeightIter x y h (2 * k + 2) 0) atTop (𝓝 (L 0)) :=
      hL0.comp ht2
    have heven3 : Tendsto (fun k : ℕ ↦ aggrWeightIter x y h (2 * k + 3) 0) atTop (𝓝 (L 0)) :=
      hL0.comp ht3
    have hrec1 : ∀ k : ℕ, aggrWeightIter x y h (2 * k + 2) 0 =
        (1 / 2 : ℝ) * aggrWeightIter x y h (2 * k + 1) 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
      intro k
      have hstep := congrArg (fun f : Fin 2 → ℝ ↦ f 0)
        (aggrWeightIter_succ_eq_avg hp hAv (2 * k + 1) (by omega))
      rw [hw_odd k] at hstep
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using hstep
    have hrec2 : ∀ k : ℕ, aggrWeightIter x y h (2 * k + 3) 0 =
        (1 / 2 : ℝ) * aggrWeightIter x y h (2 * k + 2) 0 + (1 / 2 : ℝ) * (2 / 3 : ℝ) := by
      intro k
      have hstep := congrArg (fun f : Fin 2 → ℝ ↦ f 0)
        (aggrWeightIter_succ_eq_avg hp hAv (2 * k + 2) (by omega))
      have h2k : 2 * k + 2 = 2 * (k + 1) := by ring
      have h2k3 : 2 * k + 3 = 2 * (k + 1) + 1 := by ring
      rw [h2k, hw_even (k + 1)] at hstep
      rw [h2k3, h2k]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using hstep
    have hlim1 : Tendsto (fun k : ℕ ↦ aggrWeightIter x y h (2 * k + 2) 0) atTop
        (𝓝 ((1 / 2 : ℝ) * L 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ))) := by
      simp_rw [hrec1]
      exact (heven1.const_mul (1 / 2)).add tendsto_const_nhds
    have hlim2 : Tendsto (fun k : ℕ ↦ aggrWeightIter x y h (2 * k + 3) 0) atTop
        (𝓝 ((1 / 2 : ℝ) * L 0 + (1 / 2 : ℝ) * (2 / 3 : ℝ))) := by
      simp_rw [hrec2]
      exact (heven2.const_mul (1 / 2)).add tendsto_const_nhds
    have hEq1 : L 0 = (1 / 2 : ℝ) * L 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
      tendsto_nhds_unique heven2 hlim1
    have hEq2 : L 0 = (1 / 2 : ℝ) * L 0 + (1 / 2 : ℝ) * (2 / 3 : ℝ) :=
      tendsto_nhds_unique heven3 hlim2
    linarith
  exact ⟨x, y, h, hx, hh, hp, hAv, hp_pos, hw_pos, hno_p, hno_w, hno_aggr⟩

/-- **Counterexample 2 (Degenerate `M M' = 0`)**: On a 2-sample negation-paired dataset where
both samples share the same label and correctness profile, `M M' = 0` so Step 8 divides by zero. -/
theorem thm_boosting_counterexample_zero_matrix :
    ∃ (x : Fin 2 → ℝ) (y : Fin 2 → Bool) (h : Fin 2 → ℝ → Bool),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        errorMatrix x y h * accuracyMatrix x y h = 0 := by
  let x : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 2 → Bool := ![false, false]
  let h : Fin 2 → ℝ → Bool := fun θ _ ↦ θ == 1
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : Function.Injective h := by
    intro a b hab
    have h0 := congrFun hab 0
    fin_cases a <;> fin_cases b <;> simp [h] at h0 ⊢
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm (Equiv.swap 0 1) fun θ _ ↦ by fin_cases θ <;> rfl
  refine ⟨x, y, h, hx, hh, hp, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;>
    · simp only [Fin.sum_univ_two, errorMatrix_apply, accuracyMatrix_apply, correctness_eq_ite,
        y, h]
      norm_num

end Counterexamples

section RepairedTheorem41

variable {X : Type*} {N W : ℕ}

private lemma l1Norm_mulVec_accuracy_le (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (u : Fin N → ℝ) :
    l1Norm (accuracyMatrix x y h *ᵥ u) ≤ (W : ℝ) * l1Norm u := by
  rw [l1Norm_eq_sum_abs]
  calc
    ∑ θ : Fin W, |(accuracyMatrix x y h *ᵥ u) θ|
        ≤ ∑ _θ : Fin W, l1Norm u := by
          refine sum_le_sum fun θ _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, l1Norm_eq_sum_abs]
          calc
            |∑ i : Fin N, accuracyMatrix x y h θ i * u i|
                ≤ ∑ i : Fin N, |accuracyMatrix x y h θ i * u i| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin N, |u i| := by
                  refine sum_le_sum fun i _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg (accuracyMatrix_nonneg x y h θ i)]
                  calc
                    accuracyMatrix x y h θ i * |u i| ≤ 1 * |u i| :=
                      mul_le_mul_of_nonneg_right (accuracyMatrix_le_one x y h θ i) (abs_nonneg _)
                    _ = |u i| := one_mul _
    _ = (W : ℝ) * l1Norm u := by simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Repaired Theorem 4.1 (Spectral Version, `main.tex:529-533`)**: Under negation pairing,
non-degeneracy `(M M') *ᵥ p₀ ≠ 0`, and the strict active eigenvalue-magnitude gap condition
`eigProj hSym (-Λ) p₀ = 0`, all three weight sequences `sampleWeightIter`, `learnerWeightIter`,
and `aggrWeightIter` converge, the limit `w*` is an eigenvector of `M' M` with eigenvalue `Λ`,
and `learnerWeightIter` converges at explicit exponential rate `O((Λ₂ / Λ)^t)`. -/
theorem thm_boosting_converges_of_spectral_gap [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hAv : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N ≠ 0)
    (hgap :
      eigProj (errorMulAccuracy_isHermitian (x := x) (y := y) hp)
        (-(activeSpectralRadius (errorMulAccuracy_isHermitian (x := x) (y := y) hp)
          (uniformSampleWeight N)))
        (uniformSampleWeight N) = 0) :
    let hSym := errorMulAccuracy_isHermitian (x := x) (y := y) hp
    let Λ := activeSpectralRadius hSym (uniformSampleWeight N)
    let Λ₂ := subdominantActiveRadius hSym (uniformSampleWeight N)
    let pStar := l1Normalize (eigProj hSym Λ (uniformSampleWeight N))
    let wStar := l1Normalize (accuracyMatrix x y h *ᵥ pStar)
    0 < Λ ∧ Λ₂ < Λ ∧
      (accuracyMatrix x y h * errorMatrix x y h) *ᵥ wStar = Λ • wStar ∧
      Tendsto (sampleWeightIter x y h) atTop (𝓝 pStar) ∧
      Tendsto (learnerWeightIter x y h) atTop (𝓝 wStar) ∧
      Tendsto (aggrWeightIter x y h) atTop (𝓝 wStar) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
        l1Norm (learnerWeightIter x y h t - wStar) ≤ C * (Λ₂ / Λ) ^ t := by
  intro hSym Λ Λ₂ pStar wStar
  have hΛpos : 0 < Λ := activeSpectralRadius_pos hSym hAv
  have hΛ₂_lt : Λ₂ < Λ := subdominantActiveRadius_lt hSym hAv
  have hu_prop :=
    eigProj_pos_nonneg_and_ne_zero hSym (errorMulAccuracy_nonneg x y h)
      (uniformSampleWeight_nonneg N) hAv
  have hpStar_eig : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ pStar = Λ • pStar := by
    dsimp only [pStar]
    rw [l1Normalize_eq_smul, Matrix.mulVec_smul, mulVec_eigProj, smul_comm]
  have hpStar_ne : pStar ≠ 0 := by
    intro h0
    have h1 := l1Norm_l1Normalize_eq_one hu_prop.2
    rw [show l1Normalize (eigProj hSym Λ (uniformSampleWeight N)) = pStar from rfl, h0,
      (l1Norm_eq_zero_iff 0).mpr rfl] at h1
    norm_num at h1
  have hM'pStar_ne : accuracyMatrix x y h *ᵥ pStar ≠ 0 := by
    intro h0
    have hmul : (errorMatrix x y h * accuracyMatrix x y h) *ᵥ pStar = 0 := by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rw [hpStar_eig] at hmul
    exact smul_ne_zero hΛpos.ne' hpStar_ne hmul
  have hwStar_eig : (accuracyMatrix x y h * errorMatrix x y h) *ᵥ wStar = Λ • wStar := by
    dsimp only [wStar]
    rw [l1Normalize_eq_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hpStar_eig, Matrix.mulVec_smul, smul_comm]
  have htend_p : Tendsto (sampleWeightIter x y h) atTop (𝓝 pStar) := by
    have hpow := tendsto_l1Normalize_pow_of_gap hSym (errorMulAccuracy_nonneg x y h)
      (uniformSampleWeight_nonneg N) hAv hgap
    have hfun : sampleWeightIter x y h =
        fun t ↦ l1Normalize ((errorMatrix x y h * accuracyMatrix x y h) ^ t *ᵥ
          uniformSampleWeight N) :=
      funext (sampleWeightIter_eq_l1Normalize_pow hp hAv)
    rw [hfun]
    exact hpow
  rcases exists_exp_rate_l1Normalize_pow hSym (errorMulAccuracy_nonneg x y h)
      (uniformSampleWeight_nonneg N) hAv hgap with ⟨Cp, hCp0, hCp⟩
  have hexp_w : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
      l1Norm (learnerWeightIter x y h t - wStar) ≤ C * (Λ₂ / Λ) ^ t := by
    have hnm_pos : 0 < l1Norm (accuracyMatrix x y h *ᵥ pStar) :=
      l1Norm_pos_of_ne_zero hM'pStar_ne
    refine ⟨2 * (W : ℝ) * Cp / l1Norm (accuracyMatrix x y h *ᵥ pStar), by positivity,
      fun t ht ↦ ?_⟩
    have hMt_ne : accuracyMatrix x y h *ᵥ sampleWeightIter x y h t ≠ 0 := by
      rw [sampleWeightIter_eq_l1Normalize_pow hp hAv t, l1Normalize_eq_smul, Matrix.mulVec_smul]
      exact smul_ne_zero
        (inv_ne_zero (l1Norm_pos_of_ne_zero (mulVec_pow_ne_zero hSym hAv t)).ne')
        (mulVec_accuracy_pow_ne_zero hp hAv t)
    have hsub : accuracyMatrix x y h *ᵥ sampleWeightIter x y h t -
        accuracyMatrix x y h *ᵥ pStar =
        accuracyMatrix x y h *ᵥ (sampleWeightIter x y h t - pStar) := by
      rw [Matrix.mulVec_sub]
    calc
      l1Norm (learnerWeightIter x y h t - wStar)
          = l1Norm (l1Normalize (accuracyMatrix x y h *ᵥ sampleWeightIter x y h t) -
              l1Normalize (accuracyMatrix x y h *ᵥ pStar)) := rfl
      _ ≤ 2 * l1Norm (accuracyMatrix x y h *ᵥ sampleWeightIter x y h t -
            accuracyMatrix x y h *ᵥ pStar) / l1Norm (accuracyMatrix x y h *ᵥ pStar) :=
          l1Norm_l1Normalize_sub_le hMt_ne hM'pStar_ne
      _ ≤ 2 * ((W : ℝ) * l1Norm (sampleWeightIter x y h t - pStar)) /
            l1Norm (accuracyMatrix x y h *ᵥ pStar) := by
          rw [hsub]
          gcongr
          exact l1Norm_mulVec_accuracy_le x y h _
      _ ≤ 2 * ((W : ℝ) * (Cp * (Λ₂ / Λ) ^ t)) / l1Norm (accuracyMatrix x y h *ᵥ pStar) := by
          have hpt := hCp t ht
          rw [← sampleWeightIter_eq_l1Normalize_pow hp hAv t] at hpt
          gcongr
      _ = 2 * (W : ℝ) * Cp / l1Norm (accuracyMatrix x y h *ᵥ pStar) * (Λ₂ / Λ) ^ t := by ring
  have htend_w : Tendsto (learnerWeightIter x y h) atTop (𝓝 wStar) := by
    rcases hexp_w with ⟨Cw, _, hCw⟩
    have hratio0 : 0 ≤ Λ₂ / Λ := div_nonneg (subdominantActiveRadius_nonneg _ _) hΛpos.le
    have hratio1 : Λ₂ / Λ < 1 := (div_lt_one hΛpos).mpr hΛ₂_lt
    rw [← tendsto_l1Norm_zero_iff]
    have hpow0 : Tendsto (fun t : ℕ ↦ Cw * (Λ₂ / Λ) ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1).const_mul Cw
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ l1Norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, hCw⟩) hpow0
  have htend_aggr : Tendsto (aggrWeightIter x y h) atTop (𝓝 wStar) := by
    have hshift : Tendsto (fun t : ℕ ↦ learnerWeightIter x y h (t - 1)) atTop (𝓝 wStar) :=
      htend_w.comp (tendsto_sub_atTop_nat 1)
    refine tendsto_geomAvg hshift fun t ht ↦ ?_
    have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    rw [hsub]
    exact aggrWeightIter_succ_eq_avg hp hAv t ht
  exact ⟨hΛpos, hΛ₂_lt, hwStar_eig, htend_p, htend_w, htend_aggr, hexp_w⟩

/-- If there are at least 3 distinct sample correctness profiles, then `(M M')^2` is entrywise
strictly positive under negation pairing. -/
theorem sq_errorMulAccuracy_pos_of_three_profiles {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (h3 : 3 ≤ (univ.image (correctnessProfile x y h)).card) (i j : Fin N) :
    0 < (((errorMatrix x y h * accuracyMatrix x y h) ^ 2 : Matrix (Fin N) (Fin N) ℝ)) i j := by
  set S := univ.image (correctnessProfile x y h)
  have hsub_card : (S \ {correctnessProfile x y h i, correctnessProfile x y h j}).card ≥ 1 := by
    have hpair_le : ({correctnessProfile x y h i, correctnessProfile x y h j} :
        Finset (Fin W → Bool)).card ≤ 2 := Finset.card_le_two
    have hdiff := Finset.le_card_sdiff {correctnessProfile x y h i, correctnessProfile x y h j} S
    omega
  rcases Finset.card_pos.mp (by omega : 0 <
      (S \ {correctnessProfile x y h i, correctnessProfile x y h j}).card) with ⟨c, hc⟩
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases Finset.mem_image.mp hc.1 with ⟨k, _, hk⟩
  have hki : correctnessProfile x y h i ≠ correctnessProfile x y h k := by
    rw [hk]; exact Ne.symm hc.2.1
  have hkj : correctnessProfile x y h k ≠ correctnessProfile x y h j := by
    rw [hk]; exact hc.2.2
  have hik_pos : 0 < (errorMatrix x y h * accuracyMatrix x y h) i k :=
    (errorMulAccuracy_pos_iff hp i k).mpr hki
  have hkj_pos : 0 < (errorMatrix x y h * accuracyMatrix x y h) k j :=
    (errorMulAccuracy_pos_iff hp k j).mpr hkj
  rw [pow_two, Matrix.mul_apply]
  calc
    0 < (errorMatrix x y h * accuracyMatrix x y h) i k *
          (errorMatrix x y h * accuracyMatrix x y h) k j := mul_pos hik_pos hkj_pos
    _ ≤ ∑ l : Fin N, (errorMatrix x y h * accuracyMatrix x y h) i l *
          (errorMatrix x y h * accuracyMatrix x y h) l j :=
        Finset.single_le_sum
          (fun l _ ↦ mul_nonneg (errorMulAccuracy_nonneg x y h i l)
            (errorMulAccuracy_nonneg x y h l j)) (mem_univ k)

/-- **Repaired Theorem 4.1 (Combinatorial Sufficiency)**: Whenever negation pairing holds and the
training set exhibits at least `3` distinct sample correctness profiles, `(M M')^2` is strictly
positive, the spectral gap condition holds automatically, and `sampleWeightIter`,
`learnerWeightIter`, and `aggrWeightIter` all converge unconditionally at exponential rate
`O((Λ₂ / Λ)^t)`. -/
theorem thm_boosting_converges_of_three_profiles [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (h3 : 3 ≤ (univ.image (correctnessProfile x y h)).card) :
    let hSym := errorMulAccuracy_isHermitian (x := x) (y := y) hp
    let Λ := activeSpectralRadius hSym (uniformSampleWeight N)
    let Λ₂ := subdominantActiveRadius hSym (uniformSampleWeight N)
    let pStar := l1Normalize (eigProj hSym Λ (uniformSampleWeight N))
    let wStar := l1Normalize (accuracyMatrix x y h *ᵥ pStar)
    0 < Λ ∧ Λ₂ < Λ ∧
      (accuracyMatrix x y h * errorMatrix x y h) *ᵥ wStar = Λ • wStar ∧
      Tendsto (sampleWeightIter x y h) atTop (𝓝 pStar) ∧
      Tendsto (learnerWeightIter x y h) atTop (𝓝 wStar) ∧
      Tendsto (aggrWeightIter x y h) atTop (𝓝 wStar) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t →
        l1Norm (learnerWeightIter x y h t - wStar) ≤ C * (Λ₂ / Λ) ^ t := by
  have hsq : ∀ i j : Fin N,
      0 < (((errorMatrix x y h * accuracyMatrix x y h) ^ 2 : Matrix (Fin N) (Fin N) ℝ)) i j :=
    sq_errorMulAccuracy_pos_of_three_profiles hp h3
  have hpf := eigProj_neg_eq_zero_of_sq_pos (errorMulAccuracy_isHermitian (x := x) (y := y) hp)
    (errorMulAccuracy_nonneg x y h) hsq (uniformSampleWeight_nonneg N)
    (uniformSampleWeight_ne_zero (N := N))
  exact thm_boosting_converges_of_spectral_gap hp hpf.1 hpf.2

/-- **Complete `iff` Characterization of Convergence for Nonzero `M M'`**:
Under negation pairing with `M M' ≠ 0`, `learnerWeightIter` converges if and only if
`sampleWeightIter` converges, if and only if either there are at least `3` distinct sample
correctness profiles or there are exactly `2` distinct profiles of equal size. -/
theorem thm_boosting_converges_iff [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h)
    (hMne : errorMatrix x y h * accuracyMatrix x y h ≠ 0) :
    (∃ L : Fin W → ℝ, Tendsto (learnerWeightIter x y h) atTop (𝓝 L)) ↔
      3 ≤ (univ.image (correctnessProfile x y h)).card ∨
        ((univ.image (correctnessProfile x y h)).card = 2 ∧
          ∀ c₁ ∈ univ.image (correctnessProfile x y h),
          ∀ c₂ ∈ univ.image (correctnessProfile x y h),
            (univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₁).card =
              (univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₂).card) := by
  set A := errorMatrix x y h * accuracyMatrix x y h
  set p₀ := uniformSampleWeight N
  set S := univ.image (correctnessProfile x y h)
  have hSym : A.IsHermitian := errorMulAccuracy_isHermitian (x := x) (y := y) hp
  have hAv : A *ᵥ p₀ ≠ 0 := by
    intro h0
    apply hMne
    ext i j
    have hi := congrArg (fun f : Fin N → ℝ ↦ f i) h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    have hzero_term :=
      (sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (errorMulAccuracy_nonneg x y h i k) (uniformSampleWeight_nonneg N k)).mp hi j
          (mem_univ j)
    exact (mul_eq_zero.mp hzero_term).resolve_right (uniformSampleWeight_pos j).ne'
  have hS_ge_2 : 2 ≤ S.card := by
    have hex : ∃ i j : Fin N, A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hMne
      ext i j
      exact hall i j
    rcases hex with ⟨i, j, hij⟩
    have hpos : 0 < A i j := lt_of_le_of_ne (errorMulAccuracy_nonneg x y h i j) (Ne.symm hij)
    have hne : correctnessProfile x y h i ≠ correctnessProfile x y h j :=
      (errorMulAccuracy_pos_iff hp i j).mp hpos
    have hsub : {correctnessProfile x y h i, correctnessProfile x y h j} ⊆ S := by
      intro c hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    calc
      2 = ({correctnessProfile x y h i, correctnessProfile x y h j} :
            Finset (Fin W → Bool)).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  constructor
  · rintro ⟨Lw, hLw⟩
    by_cases h3 : 3 ≤ S.card
    · exact Or.inl h3
    · right
      have h2 : S.card = 2 := by omega
      refine ⟨h2, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
      by_cases hcEq : c₁ = c₂
      · rw [hcEq]
      · have hS_eq : S = {c₁, c₂} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro c hc
            simp only [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact hc₁
            · exact hc₂
          · rw [Finset.card_pair hcEq, h2]
        have hpart : ∀ i : Fin N,
            correctnessProfile x y h i = c₁ ∨ correctnessProfile x y h i = c₂ := by
          intro i
          have hi : correctnessProfile x y h i ∈ S := mem_image_of_mem _ (mem_univ i)
          rw [hS_eq, mem_insert, mem_singleton] at hi
          exact hi
        let C₁ := univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₁
        let C₂ := univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₂
        have hC₁_ne : C₁.Nonempty := by
          rcases mem_image.mp hc₁ with ⟨i, _, hi⟩
          exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
        have hC₂_ne : C₂.Nonempty := by
          rcases mem_image.mp hc₂ with ⟨i, _, hi⟩
          exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
        rcases hC₁_ne with ⟨i₁, hi₁⟩
        rcases hC₂_ne with ⟨i₂, hi₂⟩
        have hp_i₁ : correctnessProfile x y h i₁ = c₁ := (mem_filter.mp hi₁).2
        have hp_i₂ : correctnessProfile x y h i₂ = c₂ := (mem_filter.mp hi₂).2
        set d : ℝ := A i₁ i₂
        have hd_pos : 0 < d := by
          rw [show d = A i₁ i₂ from rfl, errorMulAccuracy_pos_iff hp, hp_i₁, hp_i₂]
          exact hcEq
        have hA_val : ∀ i j : Fin N,
            A i j = if correctnessProfile x y h i = correctnessProfile x y h j then 0 else d := by
          intro i j
          have h2ij := two_mul_errorMulAccuracy_eq_hamming (x := x) (y := y) hp i j
          have h2ref := two_mul_errorMulAccuracy_eq_hamming (x := x) (y := y) hp i₁ i₂
          by_cases hij : correctnessProfile x y h i = correctnessProfile x y h j
          · simp only [hij, ↓reduceIte]
            have h0 : (univ.filter fun θ : Fin W ↦
                correctnessProfile x y h j θ ≠ correctnessProfile x y h j θ).card = 0 := by simp
            rw [hij, h0, Nat.cast_zero] at h2ij
            linarith
          · simp only [hij, ↓reduceIte]
            have hcards :
                (univ.filter fun θ : Fin W ↦
                  correctnessProfile x y h i θ ≠ correctnessProfile x y h j θ) =
                (univ.filter fun θ : Fin W ↦
                  correctnessProfile x y h i₁ θ ≠ correctnessProfile x y h i₂ θ) := by
              ext θ
              simp only [mem_filter, mem_univ, true_and, hp_i₁, hp_i₂]
              rcases hpart i with hi | hi <;> rcases hpart j with hj | hj
              · exact absurd (hi.trans hj.symm) hij
              · rw [hi, hj]
              · rw [hi, hj, ne_comm]
              · exact absurd (hi.trans hj.symm) hij
            rw [hcards] at h2ij
            linarith
        have hAp₀ : ∀ i : Fin N,
            (A *ᵥ p₀) i =
              if correctnessProfile x y h i = c₁ then d * (C₂.card : ℝ) / N
              else d * (C₁.card : ℝ) / N := by
          intro i
          rw [Matrix.mulVec, dotProduct]
          simp_rw [hA_val]
          have hp₀_val : ∀ j : Fin N, p₀ j = (N : ℝ)⁻¹ := fun _ ↦ rfl
          simp_rw [hp₀_val]
          by_cases hi : correctnessProfile x y h i = c₁
          · simp only [hi, ↓reduceIte]
            have hfilt :
                (∑ j : Fin N, (if c₁ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹) =
                  ∑ j ∈ C₂, d * (N : ℝ)⁻¹ := by
              have hterm : ∀ j : Fin N,
                  (if c₁ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹ =
                    if j ∈ C₂ then d * (N : ℝ)⁻¹ else 0 := by
                intro j
                simp only [C₂, mem_filter, mem_univ, true_and]
                rcases hpart j with hj | hj <;> simp [hj, hcEq]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
            rw [hfilt, sum_const, nsmul_eq_mul]
            ring
          · have hi2 : correctnessProfile x y h i = c₂ := (hpart i).resolve_left hi
            rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hi), hi2]
            have hfilt :
                (∑ j : Fin N, (if c₂ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹) =
                  ∑ j ∈ C₁, d * (N : ℝ)⁻¹ := by
              have hterm : ∀ j : Fin N,
                  (if c₂ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹ =
                    if j ∈ C₁ then d * (N : ℝ)⁻¹ else 0 := by
                intro j
                simp only [C₁, mem_filter, mem_univ, true_and]
                rcases hpart j with hj | hj <;> simp [hj, Ne.symm hcEq]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
            rw [hfilt, sum_const, nsmul_eq_mul]
            ring
        have hA2p₀ : A ^ 2 *ᵥ p₀ = (d ^ 2 * (C₁.card : ℝ) * (C₂.card : ℝ)) • p₀ := by
          ext i
          rw [pow_two, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Pi.smul_apply,
            smul_eq_mul]
          simp_rw [hA_val, hAp₀]
          have hp₀_i : p₀ i = (N : ℝ)⁻¹ := rfl
          by_cases hi : correctnessProfile x y h i = c₁
          · simp only [hi]
            have hfilt :
                (∑ j : Fin N, (if c₁ = correctnessProfile x y h j then 0 else d) *
                    (if correctnessProfile x y h j = c₁ then d * (C₂.card : ℝ) / N
                      else d * (C₁.card : ℝ) / N)) =
                  ∑ j ∈ C₂, d * (d * (C₁.card : ℝ) / N) := by
              have hterm : ∀ j : Fin N,
                  (if c₁ = correctnessProfile x y h j then 0 else d) *
                    (if correctnessProfile x y h j = c₁ then d * (C₂.card : ℝ) / N
                      else d * (C₁.card : ℝ) / N) =
                  if j ∈ C₂ then d * (d * (C₁.card : ℝ) / N) else 0 := by
                intro j
                simp only [C₂, mem_filter, mem_univ, true_and]
                rcases hpart j with hj | hj <;> simp [hj, hcEq, Ne.symm hcEq]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
            rw [hfilt, sum_const, nsmul_eq_mul, hp₀_i]
            ring
          · have hi2 : correctnessProfile x y h i = c₂ := (hpart i).resolve_left hi
            simp only [hi2]
            have hfilt :
                (∑ j : Fin N, (if c₂ = correctnessProfile x y h j then 0 else d) *
                    (if correctnessProfile x y h j = c₁ then d * (C₂.card : ℝ) / N
                      else d * (C₁.card : ℝ) / N)) =
                  ∑ j ∈ C₁, d * (d * (C₂.card : ℝ) / N) := by
              have hterm : ∀ j : Fin N,
                  (if c₂ = correctnessProfile x y h j then 0 else d) *
                    (if correctnessProfile x y h j = c₁ then d * (C₂.card : ℝ) / N
                      else d * (C₁.card : ℝ) / N) =
                  if j ∈ C₁ then d * (d * (C₂.card : ℝ) / N) else 0 := by
                intro j
                simp only [C₁, mem_filter, mem_univ, true_and]
                rcases hpart j with hj | hj <;> simp [hj, Ne.symm hcEq]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
            rw [hfilt, sum_const, nsmul_eq_mul, hp₀_i]
            ring
        have hC₁_pos : (0 : ℝ) < C₁.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₁, hi₁⟩)
        have hC₂_pos : (0 : ℝ) < C₂.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₂, hi₂⟩)
        have hscale_pos : 0 < d ^ 2 * (C₁.card : ℝ) * (C₂.card : ℝ) :=
          mul_pos (mul_pos (sq_pos_of_pos hd_pos) hC₁_pos) hC₂_pos
        have hp_per2 : sampleWeightIter x y h 2 = sampleWeightIter x y h 0 := by
          rw [sampleWeightIter_eq_l1Normalize_pow hp hAv 2,
            sampleWeightIter_eq_l1Normalize_pow hp hAv 0, hA2p₀,
            l1Normalize_smul_pos hscale_pos, pow_zero, Matrix.one_mulVec]
        have hperiod_p : ∀ t : ℕ, sampleWeightIter x y h (t + 2) = sampleWeightIter x y h t := by
          intro t
          induction t with
          | zero => exact hp_per2
          | succ t ih => rw [sampleWeightIter, ih]; rfl
        have hperiod_w : ∀ t : ℕ, learnerWeightIter x y h (t + 2) = learnerWeightIter x y h t := by
          intro t
          rw [learnerWeightIter, hperiod_p, learnerWeightIter]
        have hw_even : ∀ k : ℕ, learnerWeightIter x y h (2 * k) = learnerWeightIter x y h 0 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
              rw [h2k, hperiod_w, ih]
        have hw_odd : ∀ k : ℕ, learnerWeightIter x y h (2 * k + 1) = learnerWeightIter x y h 1 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
              rw [h2k, hperiod_w, ih]
        have he1 : Tendsto (fun k : ℕ ↦ learnerWeightIter x y h (2 * k)) atTop (𝓝 Lw) :=
          hLw.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
        have ho1 : Tendsto (fun k : ℕ ↦ learnerWeightIter x y h (2 * k + 1)) atTop (𝓝 Lw) :=
          hLw.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
        simp_rw [hw_even] at he1
        simp_rw [hw_odd] at ho1
        have hw01 : learnerWeightIter x y h 0 = learnerWeightIter x y h 1 :=
          (tendsto_nhds_unique tendsto_const_nhds he1).trans
            (tendsto_nhds_unique ho1 tendsto_const_nhds)
        have hp12 : sampleWeightIter x y h 1 = sampleWeightIter x y h 2 := by
          change l1Normalize (errorMatrix x y h *ᵥ learnerWeightIter x y h 0) =
            l1Normalize (errorMatrix x y h *ᵥ learnerWeightIter x y h 1)
          rw [hw01]
        have hp01 : sampleWeightIter x y h 0 = sampleWeightIter x y h 1 :=
          hp_per2.symm.trans hp12.symm
        rw [sampleWeightIter_eq_l1Normalize_pow hp hAv 0,
          sampleWeightIter_eq_l1Normalize_pow hp hAv 1, pow_zero, Matrix.one_mulVec,
          pow_one] at hp01
        have hEq_i₁ := congrArg (fun f : Fin N → ℝ ↦ f i₁) hp01
        have hEq_i₂ := congrArg (fun f : Fin N → ℝ ↦ f i₂) hp01
        rw [l1Normalize_apply, l1Normalize_apply] at hEq_i₁ hEq_i₂
        have hAp1 : ((errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N) i₁ =
            d * (C₂.card : ℝ) / N := by
          simpa [A, p₀, hp_i₁] using hAp₀ i₁
        have hAp2 : ((errorMatrix x y h * accuracyMatrix x y h) *ᵥ uniformSampleWeight N) i₂ =
            d * (C₁.card : ℝ) / N := by
          simpa [A, p₀, hp_i₂, Ne.symm hcEq] using hAp₀ i₂
        rw [hAp1] at hEq_i₁
        rw [hAp2] at hEq_i₂
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        have hnAp0 : l1Norm (A *ᵥ p₀) ≠ 0 := (l1Norm_pos_of_ne_zero hAv).ne'
        have hp0_eq : uniformSampleWeight N i₁ = uniformSampleWeight N i₂ := rfl
        have hnum_eq : d * (C₂.card : ℝ) / N = d * (C₁.card : ℝ) / N := by
          have h1 : d * (C₂.card : ℝ) / N / l1Norm (A *ᵥ p₀) =
              d * (C₁.card : ℝ) / N / l1Norm (A *ᵥ p₀) := by
            rw [← hEq_i₁, hp0_eq, hEq_i₂]
          exact (div_left_inj₀ hnAp0).mp h1
        have hcard_real : (C₂.card : ℝ) = (C₁.card : ℝ) := by
          have h1 := (div_left_inj₀ hNpos.ne').mp hnum_eq
          exact (mul_right_inj' hd_pos.ne').mp h1
        exact Nat.cast_injective hcard_real.symm
  · rintro (h3 | ⟨h2, hbal⟩)
    · have hconv := thm_boosting_converges_of_three_profiles hp h3
      exact ⟨_, hconv.2.2.2.2.1⟩
    · rcases Finset.card_eq_two.mp h2 with ⟨c₁, c₂, hcEq, hS_eq⟩
      have hc₁ : c₁ ∈ S := by rw [hS_eq]; simp
      have hc₂ : c₂ ∈ S := by rw [hS_eq]; simp
      have hpart : ∀ i : Fin N,
          correctnessProfile x y h i = c₁ ∨ correctnessProfile x y h i = c₂ := by
        intro i
        have hi : correctnessProfile x y h i ∈ S := mem_image_of_mem _ (mem_univ i)
        rw [hS_eq, mem_insert, mem_singleton] at hi
        exact hi
      let C₁ := univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₁
      let C₂ := univ.filter fun i : Fin N ↦ correctnessProfile x y h i = c₂
      have hcard_eq : C₁.card = C₂.card := hbal c₁ hc₁ c₂ hc₂
      rcases mem_image.mp hc₁ with ⟨i₁, _, hp_i₁⟩
      rcases mem_image.mp hc₂ with ⟨i₂, _, hp_i₂⟩
      set d : ℝ := A i₁ i₂
      have hd_pos : 0 < d := by
        rw [show d = A i₁ i₂ from rfl, errorMulAccuracy_pos_iff hp, hp_i₁, hp_i₂]
        exact hcEq
      have hA_val : ∀ i j : Fin N,
          A i j = if correctnessProfile x y h i = correctnessProfile x y h j then 0 else d := by
        intro i j
        have h2ij := two_mul_errorMulAccuracy_eq_hamming (x := x) (y := y) hp i j
        have h2ref := two_mul_errorMulAccuracy_eq_hamming (x := x) (y := y) hp i₁ i₂
        by_cases hij : correctnessProfile x y h i = correctnessProfile x y h j
        · simp only [hij, ↓reduceIte]
          have h0 : (univ.filter fun θ : Fin W ↦
              correctnessProfile x y h j θ ≠ correctnessProfile x y h j θ).card = 0 := by simp
          rw [hij, h0, Nat.cast_zero] at h2ij
          linarith
        · simp only [hij, ↓reduceIte]
          have hcards :
              (univ.filter fun θ : Fin W ↦
                correctnessProfile x y h i θ ≠ correctnessProfile x y h j θ) =
              (univ.filter fun θ : Fin W ↦
                correctnessProfile x y h i₁ θ ≠ correctnessProfile x y h i₂ θ) := by
            ext θ
            simp only [mem_filter, mem_univ, true_and, hp_i₁, hp_i₂]
            rcases hpart i with hi | hi <;> rcases hpart j with hj | hj
            · exact absurd (hi.trans hj.symm) hij
            · rw [hi, hj]
            · rw [hi, hj, ne_comm]
            · exact absurd (hi.trans hj.symm) hij
          rw [hcards] at h2ij
          linarith
      have hAp₀_eig : A *ᵥ p₀ = (d * (C₁.card : ℝ)) • p₀ := by
        ext i
        rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        simp_rw [hA_val]
        have hp₀_val : ∀ j : Fin N, p₀ j = (N : ℝ)⁻¹ := fun _ ↦ rfl
        simp_rw [hp₀_val]
        by_cases hi : correctnessProfile x y h i = c₁
        · simp only [hi]
          have hfilt :
              (∑ j : Fin N, (if c₁ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹) =
                ∑ j ∈ C₂, d * (N : ℝ)⁻¹ := by
            have hterm : ∀ j : Fin N,
                (if c₁ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹ =
                  if j ∈ C₂ then d * (N : ℝ)⁻¹ else 0 := by
              intro j
              simp only [C₂, mem_filter, mem_univ, true_and]
              rcases hpart j with hj | hj <;> simp [hj, hcEq]
            simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
          rw [hfilt, sum_const, nsmul_eq_mul, hcard_eq]
          ring
        · have hi2 : correctnessProfile x y h i = c₂ := (hpart i).resolve_left hi
          simp only [hi2]
          have hfilt :
              (∑ j : Fin N, (if c₂ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹) =
                ∑ j ∈ C₁, d * (N : ℝ)⁻¹ := by
            have hterm : ∀ j : Fin N,
                (if c₂ = correctnessProfile x y h j then 0 else d) * (N : ℝ)⁻¹ =
                  if j ∈ C₁ then d * (N : ℝ)⁻¹ else 0 := by
              intro j
              simp only [C₁, mem_filter, mem_univ, true_and]
              rcases hpart j with hj | hj <;> simp [hj, Ne.symm hcEq]
            simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
          rw [hfilt, sum_const, nsmul_eq_mul]
          ring
      have hC₁_pos : (0 : ℝ) < C₁.card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ i₁, hp_i₁⟩⟩)
      have hpow_const : ∀ t : ℕ, A ^ t *ᵥ p₀ = (d * (C₁.card : ℝ)) ^ t • p₀ := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAp₀_eig, smul_smul,
              mul_comm, pow_succ']
      have hw_const : ∀ t : ℕ, learnerWeightIter x y h t = learnerWeightIter x y h 0 := by
        intro t
        rw [learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv t,
          learnerWeightIter_eq_l1Normalize_accuracy_pow hp hAv 0, hpow_const t, pow_zero,
          Matrix.one_mulVec, Matrix.mulVec_smul,
          l1Normalize_smul_pos (pow_pos (mul_pos hd_pos hC₁_pos) t)]
      refine ⟨learnerWeightIter x y h 0, ?_⟩
      have hfun : learnerWeightIter x y h = fun _ ↦ learnerWeightIter x y h 0 := funext hw_const
      rw [hfun]
      exact tendsto_const_nhds

/-- Intended-domain joint non-vacuity witness for repaired Theorem 4.1: on a non-degenerate
3-sample dataset in `ℝ` with 4 distinct negation-paired decision stumps producing 3 distinct
correctness profiles, all three weight sequences converge unconditionally at exponential rate. -/
theorem thm_boosting_nonvacuity :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Bool) (h : Fin 4 → ℝ → Bool),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        3 ≤ (univ.image (correctnessProfile x y h)).card ∧
        ∃ wStar : Fin 4 → ℝ,
          Tendsto (learnerWeightIter x y h) atTop (𝓝 wStar) ∧
          Tendsto (aggrWeightIter x y h) atTop (𝓝 wStar) := by
  let x : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 3 → Bool := ![false, true, false]
  let h : Fin 4 → ℝ → Bool := fun θ z ↦
    match θ with
    | ⟨0, _⟩ => decide (z ≤ 0.5)
    | ⟨1, _⟩ => !decide (z ≤ 0.5)
    | ⟨2, _⟩ => decide (z ≤ 1.5)
    | ⟨3, _⟩ => !decide (z ≤ 1.5)
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : Function.Injective h := by
    intro a b hab
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (norm_num [h] at h0; done)
      | norm_num [h] at h1
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 3 := by decide
  have hσ3 : σ 3 = 2 := by decide
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm σ fun θ z ↦ by
      fin_cases θ <;> simp [hσ0, hσ1, hσ2, hσ3, h]
  have h01 : correctnessProfile x y h 0 ≠ correctnessProfile x y h 1 := by
    intro hEq
    have h2 := congrFun hEq 2
    norm_num [correctnessProfile, x, y, h] at h2
  have h02 : correctnessProfile x y h 0 ≠ correctnessProfile x y h 2 := by
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [correctnessProfile, x, y, h] at h0
  have h12 : correctnessProfile x y h 1 ≠ correctnessProfile x y h 2 := by
    intro hEq
    have h0 := congrFun hEq 0
    norm_num [correctnessProfile, x, y, h] at h0
  have h3 : 3 ≤ (univ.image (correctnessProfile x y h)).card := by
    have hinj : Function.Injective (correctnessProfile x y h) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij h02
      · exact absurd hij.symm h01
      · rfl
      · exact absurd hij h12
      · exact absurd hij.symm h02
      · exact absurd hij.symm h12
      · rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hconv := thm_boosting_converges_of_three_profiles (x := x) (y := y) hp h3
  exact ⟨x, y, h, hx, hh, hp, h3, _, hconv.2.2.2.2.1, hconv.2.2.2.2.2.1⟩

end RepairedTheorem41

end Papers.arxiv_2102_00949
