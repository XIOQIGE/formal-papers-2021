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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_00949.Defs
public import Papers.arxiv_2102_00949.QuantumClassifier
public import Papers.arxiv_2102_00949.RejectionSampling

import Cslib.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sections 3.2–3.3: Linear-Time and Constant-Time Classical Equivalent Classifiers

This module formalizes Sections 3.2 and 3.3 of Bálint Daróczy, Katalin Friedl, László Kabódi,
Attila Pereszlényi, and Dániel Szabó, *"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`).

## Main definitions

* `Papers.arxiv_2102_00949.classicalChi`: normalization `χ_g = ∑_θ g(a_θ)`.
* `Papers.arxiv_2102_00949.classicalSingleStep`, `classicalOutputPMF`: Algorithm 1
  (``, `main.tex:369-382`), using `MeasureTheory.volume` on `[0, 1]` for
  the uniform threshold test `r ≤ g(a_θ)` (`uniformUnitAcceptProb`).
* `Papers.arxiv_2102_00949.constantTimeSingleStep`, `constantTimeOutputPMF`: Algorithm 2
  (``, `main.tex:424-434`).

## Main results

* `Papers.arxiv_2102_00949.uniformUnitAcceptProb_eq`: Lebesgue probability of `r ∈ [0, 1]`
  satisfying `r ≤ p` equals `p` for `p ∈ [0, 1]`.
* `Papers.arxiv_2102_00949.thm_classical_output_prob`,
  `Papers.arxiv_2102_00949.thm_classical_expected_trials_le`,
  `Papers.arxiv_2102_00949.thm_classical_expected_time_isBigO`,
  `Papers.arxiv_2102_00949.thm_classical_classify_prob`: Theorem 3.3 (`main.tex:385-402`),
  requiring the non-degeneracy hypothesis `0 < g (1 / 2)` for the `O(N)` expected-time bound.
* `Papers.arxiv_2102_00949.thm_classical_counterexample_zero_at_half`: counterexample showing
  that without `0 < g (1 / 2)` (even for continuous surjective monotone `g : [0, 1] → [0, 1]`),
  `χ_g = 0` and Algorithm 1 rejects with probability `1`.
* `Papers.arxiv_2102_00949.remark_classical_eq_quantum`: Remark 3.4 (`main.tex:411-413`),
  showing Algorithm 1 with `g(a) = sin²(π a / 2)` matches the quantum algorithm of Section 3.1.
* `Papers.arxiv_2102_00949.constantTime_output_prob`,
  `Papers.arxiv_2102_00949.constantTime_expected_trials`,
  `Papers.arxiv_2102_00949.constantTime_eq_classical_id`: Section 3.3 results
  (`main.tex:436-442`).
-/

public section

namespace Papers.arxiv_2102_00949

open Finset MeasureTheory
open scoped ENNReal

section LinearTimeClassical

variable {X : Type*}

/-- Uniform acceptance probability `volume ({r ∈ [0, 1] | r ≤ p})` for Step 3–4 of Algorithm 1
(`main.tex:379-380`). -/
noncomputable def uniformUnitAcceptProb (p : ℝ) : ℝ≥0∞ :=
  volume (Set.Icc (0 : ℝ) 1 ∩ Set.Iic p)

theorem uniformUnitAcceptProb_eq {p : ℝ} (hp1 : p ≤ 1) :
    uniformUnitAcceptProb p = ENNReal.ofReal p := by
  have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iic p = Set.Icc (0 : ℝ) p := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨hr0, _⟩, hrp⟩
      exact ⟨hr0, hrp⟩
    · rintro ⟨hr0, hrp⟩
      exact ⟨⟨hr0, hrp.trans hp1⟩, hrp⟩
  rw [uniformUnitAcceptProb, hset, Real.volume_Icc, sub_zero]

theorem uniformUnitAcceptProb_le_one {p : ℝ} (hp1 : p ≤ 1) :
    uniformUnitAcceptProb p ≤ 1 := by
  rw [uniformUnitAcceptProb_eq hp1]
  exact ENNReal.ofReal_le_one.mpr hp1

/-- Normalization constant `χ = ∑_{ϑ=1}^W g(a_ϑ)` from Theorem 3.3 (`main.tex:391`). -/
noncomputable def classicalChi {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ) : ℝ :=
  ∑ θ : Fin W, g (accuracy x y (h θ))

theorem classicalChi_nonneg {N W : ℕ} {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ classicalChi x y h g :=
  sum_nonneg fun θ _ ↦ (hg _ (accuracy_mem_Icc x y (h θ))).1

theorem classicalChi_le_card {N W : ℕ} {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) :
    classicalChi x y h g ≤ W := by
  calc
    classicalChi x y h g ≤ ∑ _θ : Fin W, (1 : ℝ) :=
      sum_le_sum fun θ _ ↦ (hg _ (accuracy_mem_Icc x y (h θ))).2
    _ = W := by simp

private noncomputable def bernoulliPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then p else 1 - p, by
    convert hasSum_fintype (fun b : Bool ↦ if b then p else 1 - p) using 1
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact (add_tsub_cancel_of_le hp).symm⟩

private lemma bernoulliPMF_apply (p : ℝ≥0∞) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = if b then p else 1 - p :=
  rfl

/-- Single round of Algorithm 1 (``, `main.tex:375-381`): pick `θ ∈ [W]`
uniformly at random, draw `r ∈ [0, 1]` uniformly, accept and output `some θ` if `r ≤ g(a_θ)`,
and reject (`none`) otherwise. -/
noncomputable def classicalSingleStep {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) : PMF (Option (Fin W)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin W)).bind fun θ ↦
    let hmem := hg (accuracy x y (h θ)) (accuracy_mem_Icc x y (h θ))
    let p : ℝ≥0∞ := uniformUnitAcceptProb (g (accuracy x y (h θ)))
    have hp : p ≤ 1 := uniformUnitAcceptProb_le_one hmem.2
    (bernoulliPMF p hp).map fun acc ↦ if acc then some θ else none

theorem classicalSingleStep_some {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) (θ : Fin W) :
    classicalSingleStep x y h g hg (some θ) = ENNReal.ofReal (g (accuracy x y (h θ)) / W) := by
  classical
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hmem := hg (accuracy x y (h θ)) (accuracy_mem_Icc x y (h θ))
  rw [classicalSingleStep, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single θ]
  · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.map_apply,
      tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      bernoulliPMF_apply, add_zero]
    rw [uniformUnitAcceptProb_eq hmem.2, ENNReal.ofReal_div_of_pos hWpos, div_eq_mul_inv,
      mul_comm, ENNReal.ofReal_natCast]
  · intro ϑ _ hne
    dsimp only
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [hne.symm]
  · simp

theorem classicalSingleStep_some_toReal {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) (θ : Fin W) :
    (classicalSingleStep x y h g hg (some θ)).toReal = g (accuracy x y (h θ)) / W := by
  have hmem := hg (accuracy x y (h θ)) (accuracy_mem_Icc x y (h θ))
  rw [classicalSingleStep_some, ENNReal.toReal_ofReal (div_nonneg hmem.1 (Nat.cast_nonneg W))]

theorem classicalSingleStep_acceptProb {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) :
    acceptProb (classicalSingleStep x y h g hg) = ENNReal.ofReal (classicalChi x y h g / W) := by
  rw [acceptProb_eq_tsum, tsum_fintype]
  simp_rw [classicalSingleStep_some]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun θ _ ↦ div_nonneg (hg _ (accuracy_mem_Icc x y (h θ))).1 (Nat.cast_nonneg W)),
    classicalChi, Finset.sum_div]

theorem classicalSingleStep_none_toReal {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) :
    (classicalSingleStep x y h g hg none).toReal = 1 - classicalChi x y h g / W := by
  have h1 := step_none_add_acceptProb (classicalSingleStep x y h g hg)
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (step_none_ne_top _) (acceptProb_ne_top _), ENNReal.toReal_one,
    classicalSingleStep_acceptProb,
    ENNReal.toReal_ofReal (div_nonneg (classicalChi_nonneg hg) (Nat.cast_nonneg W))] at h2
  linarith

theorem classicalSingleStep_none_lt_one {N W : ℕ} [NeZero W] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hchi : 0 < classicalChi x y h g) :
    classicalSingleStep x y h g hg none < 1 := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  apply step_none_lt_one_of_acceptProb_pos
  rw [classicalSingleStep_acceptProb]
  exact ENNReal.ofReal_pos.mpr (div_pos hchi hWpos)

/-- Output distribution of Algorithm 1 (`main.tex:369-382`) repeating until `r ≤ g(a_θ)`. -/
noncomputable def classicalOutputPMF {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hchi : 0 < classicalChi x y h g) : PMF (Fin W) :=
  rejectionPMF (classicalSingleStep x y h g hg) (classicalSingleStep_none_lt_one hg hchi)

/-- **Theorem 3.3 (Part 1, `main.tex:385-393`)**: Algorithm 1 outputs weak learner `θ` with
probability `g(a_θ) / χ`. -/
theorem thm_classical_output_prob {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hchi : 0 < classicalChi x y h g) (θ : Fin W) :
    (classicalOutputPMF x y h g hg hchi θ).toReal =
      g (accuracy x y (h θ)) / classicalChi x y h g := by
  have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  rw [classicalOutputPMF, rejectionPMF_toReal, classicalSingleStep_some_toReal,
    classicalSingleStep_none_toReal]
  have hsub : 1 - (1 - classicalChi x y h g / W) = classicalChi x y h g / W := by ring
  rw [hsub]
  field_simp [hWne, hchi.ne']

/-- **Theorem 3.3 (Part 2a, repaired with `0 < g (1 / 2)`, `main.tex:394`)**: Under negation
pairing and monotonicity of `g : [0, 1] → [0, 1]` with `g (1 / 2) > 0`, `χ > 0` holds
automatically and the expected number of trials is bounded by the constant `2 / g (1 / 2)`. -/
theorem classicalChi_pos_of_negationPairing {N W : ℕ} [NeZero N] [NeZero W] {x : Fin N → X}
    {y : Fin N → Bool} {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hp : HasNegationPairing h)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_half : 0 < g (1 / 2)) :
    0 < classicalChi x y h g := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hge := sum_comp_accuracy_ge_of_negationPairing (x := x) (y := y) hp hg_mono
    (fun a ha ↦ (hg a ha).1)
  have hpos : 0 < (W : ℝ) * g (1 / 2) / 2 := by positivity
  exact lt_of_lt_of_le hpos hge

theorem thm_classical_expected_trials_le {N W : ℕ} [NeZero N] [NeZero W] {x : Fin N → X}
    {y : Fin N → Bool} {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hp : HasNegationPairing h)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_half : 0 < g (1 / 2)) :
    expectedTrials (classicalSingleStep x y h g hg)
      (classicalSingleStep_none_lt_one hg
        (classicalChi_pos_of_negationPairing hp hg hg_mono hg_half)) ≤
      2 / g (1 / 2) := by
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hge := sum_comp_accuracy_ge_of_negationPairing (x := x) (y := y) hp hg_mono
    (fun a ha ↦ (hg a ha).1)
  have hacc : g (1 / 2) / 2 ≤ 1 - (classicalSingleStep x y h g hg none).toReal := by
    rw [classicalSingleStep_none_toReal]
    have hdiv : g (1 / 2) / 2 ≤ classicalChi x y h g / W := by
      rw [le_div_iff₀ hWpos]
      change g (1 / 2) / 2 * W ≤ ∑ θ : Fin W, g (accuracy x y (h θ))
      linarith
    linarith
  calc
    expectedTrials (classicalSingleStep x y h g hg) _
        ≤ (g (1 / 2) / 2)⁻¹ := expectedTrials_le _ (by positivity) hacc
    _ = 2 / g (1 / 2) := by rw [inv_div]

/-- Number of elementary operations per round of Algorithm 1: `N` classifier evaluations to compute
`a_θ`, plus `O(1)` overhead to sample `θ`, `r`, and evaluate `g(a_θ)`. -/
def classicalTrialCost (N : ℕ) : ℕ :=
  N + 3

/-- **Theorem 3.3 (Part 2b, repaired with `0 < g (1 / 2)`, `main.tex:394`)**: Assuming `g` is
monotone on `[0, 1]` with `g (1 / 2) > 0` and computable in constant time `c`, the expected running
time of Algorithm 1 on any family of negation-paired instances is `O(N)`. -/
theorem thm_classical_expected_time_isBigO {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_half : 0 < g (1 / 2))
    (W : ℕ → ℕ) [∀ N, NeZero (W N)]
    (x : ∀ N, Fin N → X) (y : ∀ N, Fin N → Bool) (h : ∀ N, Fin (W N) → X → Bool)
    (hp : ∀ N, HasNegationPairing (h N)) :
    Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦
        if hN : N = 0 then (0 : ℝ)
        else
          have : NeZero N := ⟨hN⟩
          have hchi := classicalChi_pos_of_negationPairing (x := x N) (y := y N) (hp N) hg
            hg_mono hg_half
          expectedTrials (classicalSingleStep (x N) (y N) (h N) g hg)
            (classicalSingleStep_none_lt_one hg hchi) *
            (c * (classicalTrialCost N : ℝ)))
      (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 / g (1 / 2)) * (4 * c), Filter.eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩⟩
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  simp only [hN0, ↓reduceDIte]
  have : NeZero N := ⟨hN0⟩
  have hacc : classicalSingleStep (x N) (y N) (h N) g hg none < 1 :=
    classicalSingleStep_none_lt_one hg
      (classicalChi_pos_of_negationPairing (x := x N) (y := y N) (hp N) hg hg_mono hg_half)
  have htrials : expectedTrials (classicalSingleStep (x N) (y N) (h N) g hg) hacc ≤
      2 / g (1 / 2) :=
    thm_classical_expected_trials_le (x := x N) (y := y N) (hp N) hg hg_mono hg_half
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hcost : c * (classicalTrialCost N : ℝ) ≤ 4 * c * (N : ℝ) := by
    rw [classicalTrialCost]
    push_cast
    nlinarith
  have hnonneg :
      0 ≤ expectedTrials (classicalSingleStep (x N) (y N) (h N) g hg) hacc *
        (c * (classicalTrialCost N : ℝ)) :=
    mul_nonneg (expectedTrials_nonneg _ hacc) (by positivity)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc
    expectedTrials (classicalSingleStep (x N) (y N) (h N) g hg) hacc *
        (c * (classicalTrialCost N : ℝ))
        ≤ (2 / g (1 / 2)) * (4 * c * (N : ℝ)) :=
      mul_le_mul htrials hcost (by positivity) (by positivity)
    _ = (2 / g (1 / 2)) * (4 * c) * (N : ℝ) := by ring

/-- **Theorem 3.3 (Part 3, `main.tex:395-401`)**: Probability that Algorithm 1 classifies an
unknown input `x_new` as `1`. -/
theorem thm_classical_classify_prob {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1)
    (hchi : 0 < classicalChi x y h g) (x_new : X) :
    ∑ θ ∈ univ.filter (fun θ : Fin W ↦ h θ x_new = true),
        (classicalOutputPMF x y h g hg hchi θ).toReal =
      (1 / classicalChi x y h g) *
        ∑ θ ∈ univ.filter (fun θ : Fin W ↦ h θ x_new = true),
          g (accuracy x y (h θ)) := by
  simp_rw [thm_classical_output_prob x y h g hg hchi, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- **Counterexample to unguarded Theorem 3.3 (`main.tex:372-402`)**: There exist a continuous,
monotone increasing, surjective function `g : [0, 1] → [0, 1]` (specifically `max 0 (2a - 1)`)
and a non-degenerate negation-paired dataset `(N = 2, W = 2)` where `χ_g = 0` and every single
round of Algorithm 1 rejects with probability `1` (so the algorithm never halts). -/
theorem thm_classical_counterexample_zero_at_half :
    ∃ (x : Fin 2 → ℝ) (y : Fin 2 → Bool) (h : Fin 2 → ℝ → Bool) (g : ℝ → ℝ),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        (∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1) ∧
        MonotoneOn g (Set.Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
        classicalChi x y h g = 0 ∧
        ∀ hg : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1,
          classicalSingleStep x y h g hg none = 1 := by
  let x : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let y : Fin 2 → Bool := ![false, true]
  let h : Fin 2 → ℝ → Bool := fun θ _ ↦ θ == 1
  let g : ℝ → ℝ := fun a ↦ max 0 (2 * a - 1)
  have hx : Function.Injective x := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hh : Function.Injective h := by
    intro a b hab
    have h0 := congrFun hab 0
    fin_cases a <;> fin_cases b <;> simp [h] at h0 ⊢
  have hp : HasNegationPairing h :=
    hasNegationPairing_of_perm (Equiv.swap 0 1) fun θ _ ↦ by fin_cases θ <;> rfl
  have hg_maps : ∀ a ∈ Set.Icc (0 : ℝ) 1, g a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ⟨ha0, ha1⟩
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    intro a _ b _ hab
    exact max_le_max_left 0 (by linarith)
  have ha0 : accuracy x y (h 0) = 1 / 2 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_two, correctness_eq_ite, y, h]
    norm_num
  have ha1 : accuracy x y (h 1) = 1 / 2 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_two, correctness_eq_ite, y, h]
    norm_num
  have hchi0 : classicalChi x y h g = 0 := by
    rw [classicalChi, Fin.sum_univ_two, ha0, ha1]
    norm_num [g]
  refine ⟨x, y, h, g, hx, hh, hp, hg_maps, hg_mono, by norm_num [g], by norm_num [g], hchi0, ?_⟩
  intro hg
  have hacc0 : acceptProb (classicalSingleStep x y h g hg) = 0 := by
    rw [classicalSingleStep_acceptProb, hchi0, zero_div, ENNReal.ofReal_zero]
  have h1 := step_none_add_acceptProb (classicalSingleStep x y h g hg)
  rwa [hacc0, add_zero] at h1

/-- The quantum weight function `g(a) = sin²(π a / 2)` from Remark 3.4 (`main.tex:411-413`). -/
noncomputable def quantumWeightFn (a : ℝ) : ℝ :=
  Real.sin (Real.pi * a / 2) ^ 2

theorem quantumWeightFn_mapsTo (a : ℝ) (_ha : a ∈ Set.Icc (0 : ℝ) 1) :
    quantumWeightFn a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

theorem quantumWeightFn_monotoneOn : MonotoneOn quantumWeightFn (Set.Icc 0 1) := by
  intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_mem : Real.pi * a / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith
  have hb_mem : Real.pi * b / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith
  have hsin_le : Real.sin (Real.pi * a / 2) ≤ Real.sin (Real.pi * b / 2) :=
    Real.strictMonoOn_sin.monotoneOn ha_mem hb_mem (by nlinarith)
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * a / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  exact pow_le_pow_left₀ hsin_nonneg hsin_le 2

theorem quantumWeightFn_half : quantumWeightFn (1 / 2) = 1 / 2 := by
  rw [quantumWeightFn]
  have harg : Real.pi * (1 / 2) / 2 = Real.pi / 4 := by ring
  rw [harg, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem classicalChi_quantumWeightFn {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    classicalChi x y h quantumWeightFn = quantumChi x y h := by
  rw [classicalChi, quantumChi_eq_sum]
  rfl

/-- **Remark 3.4 (`main.tex:411-413`)**: Algorithm 1 with `g(a) = sin²(π a / 2)` has the exact
same single-round acceptance distribution and post-selected output distribution as the quantum
ensemble classifier of Section 3.1. -/
theorem remark_classical_eq_quantum_step {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) :
    classicalSingleStep x y h quantumWeightFn quantumWeightFn_mapsTo =
      quantumSingleStep x y h := by
  ext o
  cases o with
  | some θ =>
      rw [classicalSingleStep_some, quantumSingleStep_some, quantumWeightFn]
  | none =>
      have h1 := step_none_add_acceptProb
        (classicalSingleStep x y h quantumWeightFn quantumWeightFn_mapsTo)
      have h2 := step_none_add_acceptProb (quantumSingleStep x y h)
      have hacc_eq :
          acceptProb (classicalSingleStep x y h quantumWeightFn quantumWeightFn_mapsTo) =
            acceptProb (quantumSingleStep x y h) := by
        rw [classicalSingleStep_acceptProb, quantumSingleStep_acceptProb,
          classicalChi_quantumWeightFn]
      rw [hacc_eq] at h1
      have hne : acceptProb (quantumSingleStep x y h) ≠ ⊤ := acceptProb_ne_top _
      exact (ENNReal.add_left_inj hne).mp (h1.trans h2.symm)

theorem remark_classical_eq_quantum {N W : ℕ} [NeZero W] (x : Fin N → X) (y : Fin N → Bool)
    (h : Fin W → X → Bool) (hchi : 0 < quantumChi x y h) :
    classicalOutputPMF x y h quantumWeightFn quantumWeightFn_mapsTo
        (by rwa [classicalChi_quantumWeightFn]) =
      quantumOutputPMF x y h hchi := by
  ext θ
  rw [classicalOutputPMF, rejectionPMF_apply, quantumOutputPMF_apply,
    remark_classical_eq_quantum_step]

end LinearTimeClassical

section ConstantTimeClassical

variable {X : Type*}

/-- Single round of Algorithm 2 (``, `main.tex:424-434`): pick `(i, θ)`
uniformly and independently from `[N] × [W]`, outputting `some θ` if `a_{i,θ} = 1` (i.e.
`h_θ(x_i) = y_i`) and rejecting (`none`) otherwise. -/
noncomputable def constantTimeSingleStep {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) : PMF (Option (Fin W)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin N × Fin W)).map fun p ↦
    if h p.2 (x p.1) = y p.1 then some p.2 else none

theorem constantTimeSingleStep_some {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) (θ : Fin W) :
    constantTimeSingleStep x y h (some θ) = ENNReal.ofReal (accuracy x y (h θ) / W) := by
  classical
  have hNWpos : (0 : ℝ) < (N * W : ℕ) :=
    Nat.cast_pos.mpr (mul_pos (NeZero.pos N) (NeZero.pos W))
  rw [constantTimeSingleStep, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hsum :
      (∑ i : Fin N, ∑ ϑ : Fin W,
        if some θ = (if h ϑ (x i) = y i then some ϑ else none) then
          Cslib.Probability.PMF.uniformOfFintype (Fin N × Fin W) (i, ϑ)
        else 0) =
        ∑ i : Fin N,
          if h θ (x i) = y i then ((N * W : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single θ]
    · by_cases hEq : h θ (x i) = y i <;>
        simp [hEq, Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro ϑ _ hne
      by_cases hEq : h ϑ (x i) = y i <;> simp [hEq, hne.symm]
    · simp
  have hcongr :
      (∑ x_1 : Fin N, ∑ y_1 : Fin W,
        if some θ = (if h (x_1, y_1).2 (x (x_1, y_1).1) = y (x_1, y_1).1
          then some (x_1, y_1).2 else none) then
          Cslib.Probability.PMF.uniformOfFintype (Fin N × Fin W) (x_1, y_1)
        else 0) =
        ∑ i : Fin N, if h θ (x i) = y i then ((N * W : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    convert hsum using 1
  convert hcongr.trans ?_ using 1
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun ϑ _ ↦ ?_
    by_cases hEq : some θ = (if h ϑ (x i) = y i then some ϑ else none) <;> simp [hEq]
  · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
    rw [accuracy_eq_card_div, div_div, ← Nat.cast_mul,
      ENNReal.ofReal_div_of_pos hNWpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem constantTimeSingleStep_some_toReal {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) (θ : Fin W) :
    (constantTimeSingleStep x y h (some θ)).toReal = accuracy x y (h θ) / W := by
  rw [constantTimeSingleStep_some,
    ENNReal.toReal_ofReal (div_nonneg (accuracy_nonneg x y (h θ)) (Nat.cast_nonneg W))]

theorem constantTimeSingleStep_eq_classical_id {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    constantTimeSingleStep x y h =
      classicalSingleStep x y h id (fun _ ha ↦ ha) := by
  ext o
  cases o with
  | some θ =>
      rw [constantTimeSingleStep_some, classicalSingleStep_some, id_eq]
  | none =>
      have h1 := step_none_add_acceptProb (constantTimeSingleStep x y h)
      have h2 := step_none_add_acceptProb (classicalSingleStep x y h id (fun _ ha ↦ ha))
      have hacc :
          acceptProb (constantTimeSingleStep x y h) =
            acceptProb (classicalSingleStep x y h id (fun _ ha ↦ ha)) := by
        rw [acceptProb_eq_tsum, acceptProb_eq_tsum]
        congr 1
        ext θ
        rw [constantTimeSingleStep_some, classicalSingleStep_some, id_eq]
      rw [hacc] at h1
      exact (ENNReal.add_left_inj (acceptProb_ne_top _)).mp (h1.trans h2.symm)

theorem classicalChi_id {N W : ℕ} (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool) :
    classicalChi x y h id = ∑ θ : Fin W, accuracy x y (h θ) := by
  rfl

theorem constantTimeSingleStep_none_lt_one {N W : ℕ} [NeZero N] [NeZero W]
    {x : Fin N → X} {y : Fin N → Bool} {h : Fin W → X → Bool}
    (hsum : 0 < ∑ θ : Fin W, accuracy x y (h θ)) :
    constantTimeSingleStep x y h none < 1 := by
  rw [constantTimeSingleStep_eq_classical_id]
  have hchi : 0 < classicalChi x y h id := by rwa [classicalChi_id]
  exact classicalSingleStep_none_lt_one (fun _ ha ↦ ha) hchi

/-- Output distribution of Algorithm 2 (``, `main.tex:424-434`). -/
noncomputable def constantTimeOutputPMF {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (hsum : 0 < ∑ θ : Fin W, accuracy x y (h θ)) : PMF (Fin W) :=
  rejectionPMF (constantTimeSingleStep x y h) (constantTimeSingleStep_none_lt_one hsum)

theorem constantTime_eq_classical_id {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (hsum : 0 < ∑ θ : Fin W, accuracy x y (h θ)) :
    constantTimeOutputPMF x y h hsum =
      classicalOutputPMF x y h id (fun _ ha ↦ ha) (by rwa [classicalChi_id]) := by
  ext θ
  rw [constantTimeOutputPMF, classicalOutputPMF, rejectionPMF_apply, rejectionPMF_apply,
    constantTimeSingleStep_eq_classical_id]

/-- **Section 3.3 Output Formula (`main.tex:436-442`)**: Algorithm 2 outputs weak learner `θ` with
probability `a_θ / ∑_ϑ a_ϑ`, matching Algorithm 1 with `g(a) = a`. -/
theorem constantTime_output_prob {N W : ℕ} [NeZero N] [NeZero W]
    (x : Fin N → X) (y : Fin N → Bool) (h : Fin W → X → Bool)
    (hsum : 0 < ∑ θ : Fin W, accuracy x y (h θ)) (θ : Fin W) :
    (constantTimeOutputPMF x y h hsum θ).toReal =
      accuracy x y (h θ) / ∑ ϑ : Fin W, accuracy x y (h ϑ) := by
  rw [constantTime_eq_classical_id x y h hsum, thm_classical_output_prob, classicalChi_id, id_eq]

/-- **Section 3.3 Constant Expected Running Time (`main.tex:418-422`)**: Under negation pairing,
Algorithm 2 accepts with probability `1 / 2` per round, so its expected number of rounds is
exactly `2` (constant, independent of both `N` and `W`, with one `h_θ(x_i)` evaluation per
round). -/
theorem constantTime_expected_trials {N W : ℕ} [NeZero N] [NeZero W]
    {x : Fin N → X} {y : Fin N → Bool} {h : Fin W → X → Bool}
    (hp : HasNegationPairing h) :
    expectedTrials (constantTimeSingleStep x y h)
      (constantTimeSingleStep_none_lt_one (by
        rw [sum_accuracy_of_negationPairing hp]
        exact div_pos (Nat.cast_pos.mpr (NeZero.pos W)) (by norm_num))) = 2 := by
  have hWne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  rw [expectedTrials_eq]
  have hnone : (constantTimeSingleStep x y h none).toReal = 1 / 2 := by
    rw [constantTimeSingleStep_eq_classical_id, classicalSingleStep_none_toReal]
    have hchi : classicalChi x y h id = (W : ℝ) / 2 := sum_accuracy_of_negationPairing hp
    rw [hchi]
    field_simp [hWne]
    ring
  rw [hnone]
  norm_num

/-- Intended-domain joint non-vacuity witness for Theorem 3.3 and Algorithm 2. -/
theorem thm_classical_nonvacuity :
    ∃ (x : Fin 3 → ℝ) (y : Fin 3 → Bool) (h : Fin 2 → ℝ → Bool),
      Function.Injective x ∧ Function.Injective h ∧ HasNegationPairing h ∧
        ∃ hsum : 0 < ∑ θ : Fin 2, accuracy x y (h θ),
          (constantTimeOutputPMF x y h hsum 0).toReal = 2 / 3 ∧
          (constantTimeOutputPMF x y h hsum 1).toReal = 1 / 3 := by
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
  have ha0 : accuracy x y (h 0) = 2 / 3 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_three, correctness_eq_ite, y, h]
    norm_num
  have ha1 : accuracy x y (h 1) = 1 / 3 := by
    rw [accuracy_eq_sum_div]
    simp only [Fin.sum_univ_three, correctness_eq_ite, y, h]
    norm_num
  have hsum_eq : ∑ θ : Fin 2, accuracy x y (h θ) = 1 := by
    rw [sum_accuracy_of_negationPairing hp]
    norm_num
  have hsum : 0 < ∑ θ : Fin 2, accuracy x y (h θ) := by linarith
  refine ⟨x, y, h, hx, hh, hp, hsum, ?_, ?_⟩
  · rw [constantTime_output_prob, ha0, hsum_eq, div_one]
  · rw [constantTime_output_prob, ha1, hsum_eq, div_one]

end ConstantTimeClassical

end Papers.arxiv_2102_00949
