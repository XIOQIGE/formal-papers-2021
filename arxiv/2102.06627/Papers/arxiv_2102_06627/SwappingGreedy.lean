/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wu, Peng Chen, Omar Ghattas, "An
   efficient method for goal-oriented linear Bayesian optimal experimental design: Application
   to optimal sensor placement", arXiv:2102.06627, https://arxiv.org/abs/2102.06627. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2102_06627.LinearInverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Swapping Greedy Optimization for Goal-Oriented Sensor Placement

This module formalizes Section 3.4 (Equations (3.36)–(3.37), Algorithm 3.1, lines 532–583) of
Wu, Chen, and Ghattas (`arXiv:2102.06627v2`):

1. **Sensor leverage scores (Equation (3.36))**:
   - Row norm squared $\ell_s(U_k) = \|U_k(s,:)\|_2^2 = \sum_{j=1}^k U_k(s,j)^2$ of the dominant
     eigenvector matrix $U_k \in \mathbb{R}^{d \times k}$, bridged to `Matrix.leverageScore` and
     proving $\ell_s(U_k) \ge 0$, $\ell_s(U_k) \le 1$, and $\sum_{s=1}^d \ell_s(U_k) = k$ when
     $U_k^T U_k = \mathbf{I}_k$.
2. **Sequential leverage-score initialization (Equation (3.36), Algorithm 3.1 line 3)**:
   - Greedy selection $s_i = \arg\max_{s \in S \setminus S_{i-1}} \|U_k(s,:)\|_2$ for
     $i = 1, \dots, r$, proving duplicate-freeness, exact cardinality $|S^0| = r$ for $r \le d$,
     nestedness $S_{r_1} \subseteq S_{r_2}$ for $r_1 \le r_2$, and step-by-step maximality.
3. **Single-slot swap and swapping greedy algorithm (Equation (3.37), Algorithm 3.1)**:
   - Single-sensor replacement
     $s^* = \arg\max_{s \in \{s_t\} \cup (S \setminus S^{t-1})}
     \mathrm{obj}((S^{t-1} \setminus \{s_t\}) \cup \{s\})$,
     outer sweep across all $r$ slots of the current sensor set, and well-founded outer loop
     terminating in a 1-swap local optimum with cardinality $r$ and objective value at least that
     of the leverage-score initialization.
4. **Bridge to Boolean sensor design matrices and approximate EIG (Equation (3.17))**:
   - Construction of `designMatrixOfFinset S` satisfying `IsSensorDesignMatrix`, equivalence of the
     approximate goal-oriented EIG $\hat{\Psi}^\rho(W)$ with its Cholesky-factored form, and a
     concrete non-vacuity witness on `Fin 3`.

## Main declarations

- `sensorLeverageScore`, `sensorLeverageScore_eq_matrix_leverageScore`,
  `sensorLeverageScore_nonneg`, `sum_sensorLeverageScore_eq_rank`, `sensorLeverageScore_le_one`,
  `rowNorm_le_iff_sensorLeverageScore_le`.
- `leverageScoreInitList`, `leverageScoreInit`, `leverageScoreInitList_nodup`,
  `leverageScoreInit_card`, `leverageScoreInitList_greedy_step`, `leverageScoreInit_subset`.
- `swapOneSensor`, `swapOneSensor_card`, `swapOneSensor_monotone`, `swapOneSensor_ne_imp_lt`,
  `swapOneSensor_eq_self_iff`, `swapOneSensor_argmax`.
- `swappingSweep`, `swappingPass`, `swappingPass_card`, `swappingPass_monotone`,
  `swappingPass_ne_imp_lt`, `swappingPass_eq_self_iff_local_opt`.
- `swappingGreedyLoop`, `swappingGreedyAlg`, `swappingGreedyAlg_card`,
  `swappingGreedyAlg_ge_init`, `swappingGreedyAlg_local_opt`.
- `designMatrixOfFinset`, `isSensorDesignMatrix_designMatrixOfFinset`,
  `designMatrixOfFinset_mem_iff`, `approxGoalEIGOfSet`, `approxGoalEIGOfSet_eq_cholesky`,
  `swappingGreedyAlg_approxGoalEIG_ge_init`, `swappingGreedyAlg_approxGoalEIG_local_opt`,
  `swappingGreedyAlg_fin_three_witness`.

## Source correspondence

`paper.tex` (`arXiv:2102.06627v2`, Section 3.4, lines 532–583):
- Equation (3.36) (lines 549–553): `sensorLeverageScore`, `leverageScoreInitList`,
  `leverageScoreInit`, `leverageScoreInit_card`, `leverageScoreInitList_greedy_step`.
- Equation (3.37) (lines 555–559): `swapOneSensor`, `swapOneSensor_card`,
  `swapOneSensor_monotone`, `swapOneSensor_eq_self_iff`, `swapOneSensor_argmax`.
- Algorithm 3.1 (lines 562–583): `swappingSweep`, `swappingPass`,
  `swappingPass_eq_self_iff_local_opt`, `swappingGreedyLoop`, `swappingGreedyAlg`,
  `swappingGreedyAlg_card`, `swappingGreedyAlg_ge_init`, `swappingGreedyAlg_local_opt`.
- Equation (3.17) (line 360) and Equation (2.10) (line 172): `designMatrixOfFinset`,
  `isSensorDesignMatrix_designMatrixOfFinset`, `approxGoalEIGOfSet`,
  `approxGoalEIGOfSet_eq_cholesky`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2102_06627

/-! ### 1. Sensor Leverage Scores (`\label{eq:InitS}`) -/

section LeverageScores

/-- The leverage score $\|U_k(s,:)\|_2^2 = \sum_{j=1}^k U_k(s,j)^2$ of candidate sensor $s$
for the dominant eigenvector matrix $U_k \in \mathbb{R}^{d \times k}$ (`\label{eq:InitS}`). -/
@[expose] def sensorLeverageScore {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (s : Fin d) : ℝ :=
  ∑ j : Fin k, Uk s j ^ 2

/-- Unfolding lemma for `sensorLeverageScore`. -/
lemma sensorLeverageScore_def {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (s : Fin d) :
    sensorLeverageScore Uk s = ∑ j : Fin k, Uk s j ^ 2 :=
  rfl

/-- Bridge between `sensorLeverageScore` and `Matrix.leverageScore`. -/
theorem sensorLeverageScore_eq_matrix_leverageScore {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) (s : Fin d) :
    sensorLeverageScore Uk s = Matrix.leverageScore Uk s := by
  simp only [sensorLeverageScore_def, Matrix.leverageScore_def, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of sensor leverage scores. -/
theorem sensorLeverageScore_nonneg {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (s : Fin d) :
    0 ≤ sensorLeverageScore Uk s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When $U_k$ has orthonormal columns ($U_k^T U_k = \mathbf{I}_k$), the sensor leverage scores
sum to the rank $k$. -/
theorem sum_sensorLeverageScore_eq_rank {d k : ℕ} {Uk : Matrix (Fin d) (Fin k) ℝ}
    (hUk : Ukᵀ * Uk = 1) :
    ∑ s : Fin d, sensorLeverageScore Uk s = (k : ℝ) := by
  simp_rw [sensorLeverageScore_eq_matrix_leverageScore]
  have hUkH : Ukᴴ * Uk = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUk
  simpa only [Fintype.card_fin] using Matrix.sum_leverageScore_eq_card hUkH

/-- When $U_k$ has orthonormal columns ($U_k^T U_k = \mathbf{I}_k$), every sensor leverage score
is bounded above by $1$. -/
theorem sensorLeverageScore_le_one {d k : ℕ} {Uk : Matrix (Fin d) (Fin k) ℝ}
    (hUk : Ukᵀ * Uk = 1) (s : Fin d) :
    sensorLeverageScore Uk s ≤ 1 := by
  rw [sensorLeverageScore_eq_matrix_leverageScore]
  have hUkH : Ukᴴ * Uk = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hUk
  exact Matrix.leverageScore_le_one hUkH s

/-- Ordering of Euclidean row norms $\|U_k(s,:)\|_2 = \sqrt{\ell_s(U_k)}$ is equivalent to
ordering of leverage scores $\ell_s(U_k)$. -/
theorem rowNorm_le_iff_sensorLeverageScore_le {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) (s₁ s₂ : Fin d) :
    Real.sqrt (sensorLeverageScore Uk s₁) ≤ Real.sqrt (sensorLeverageScore Uk s₂) ↔
      sensorLeverageScore Uk s₁ ≤ sensorLeverageScore Uk s₂ :=
  Real.sqrt_le_sqrt_iff (sensorLeverageScore_nonneg Uk s₂)

end LeverageScores

/-! ### 2. Sequential Leverage-Score Initialization (`\label{eq:InitS}`) -/

section LeverageScoreInitialization

/-- Sequential list of the first $r$ candidate sensors selected greedily by largest row norm
(leverage score) of $U_k$ (`\label{eq:InitS}`, `\label{alg:swapping}`). -/
noncomputable def leverageScoreInitList {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) : ℕ → List (Fin d)
  | 0 => []
  | i + 1 =>
    let prev := leverageScoreInitList Uk i
    if h : (Finset.univ \ prev.toFinset).Nonempty then
      let sStar := Classical.choose
        (Finset.exists_max_image (Finset.univ \ prev.toFinset) (sensorLeverageScore Uk) h)
      prev ++ [sStar]
    else
      prev

/-- Initial sensor set $S^0 = \{s_1, \dots, s_r\}$ chosen by sequential leverage-score
maximization (`\label{eq:InitS}`). -/
@[expose] noncomputable def leverageScoreInit {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) : Finset (Fin d) :=
  (leverageScoreInitList Uk r).toFinset

/-- Unfolding lemma for `leverageScoreInit`. -/
lemma leverageScoreInit_def {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    leverageScoreInit Uk r = (leverageScoreInitList Uk r).toFinset :=
  rfl

/-- At budget $r = 0$, `leverageScoreInit` returns the empty set $S_0 = \emptyset$. -/
@[simp]
lemma leverageScoreInit_zero {d k : ℕ} (Uk : Matrix (Fin d) (Fin k) ℝ) :
    leverageScoreInit Uk 0 = ∅ := by
  simp [leverageScoreInit_def, leverageScoreInitList]

/-- The sequential leverage-score list contains no duplicate sensor indices. -/
theorem leverageScoreInitList_nodup {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    (leverageScoreInitList Uk r).Nodup := by
  induction r with
  | zero => simp [leverageScoreInitList]
  | succ i ih =>
    simp only [leverageScoreInitList]
    split_ifs with h
    · set sStar := Classical.choose
        (Finset.exists_max_image (Finset.univ \ (leverageScoreInitList Uk i).toFinset)
          (sensorLeverageScore Uk) h)
      have hsStar_mem : sStar ∈ Finset.univ \ (leverageScoreInitList Uk i).toFinset :=
        (Classical.choose_spec
          (Finset.exists_max_image (Finset.univ \ (leverageScoreInitList Uk i).toFinset)
            (sensorLeverageScore Uk) h)).1
      have hsStar_notMem : sStar ∉ leverageScoreInitList Uk i := by
        simpa [Finset.mem_sdiff, List.mem_toFinset] using hsStar_mem
      rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton sStar, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb
      exact hsStar_notMem (hab ▸ ha)
    · exact ih

/-- Length of `leverageScoreInitList Uk r` is `min r d`. -/
theorem leverageScoreInitList_length {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    (leverageScoreInitList Uk r).length = min r d := by
  induction r with
  | zero => simp [leverageScoreInitList]
  | succ i ih =>
    simp only [leverageScoreInitList]
    have hcard : (leverageScoreInitList Uk i).toFinset.card = min i d := by
      rw [List.toFinset_card_of_nodup (leverageScoreInitList_nodup Uk i), ih]
    split_ifs with h
    · have hlt : (leverageScoreInitList Uk i).toFinset.card < d := by
        have hsub : (leverageScoreInitList Uk i).toFinset ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, ?_⟩
          intro heq
          rw [heq, Finset.sdiff_self] at h
          exact Finset.not_nonempty_empty h
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hsub
      rw [hcard] at hlt
      have hid : i < d := by
        by_contra! hdi
        rw [Nat.min_eq_right hdi] at hlt
        exact lt_irrefl d hlt
      rw [List.length_append, List.length_singleton, ih, Nat.min_eq_left hid.le,
        Nat.min_eq_left (Nat.succ_le_of_lt hid)]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have hge : d ≤ (leverageScoreInitList Uk i).toFinset.card := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card h
      rw [hcard] at hge
      have hdi : d ≤ i := le_trans hge (Nat.min_le_left i d)
      rw [ih, Nat.min_eq_right hdi, Nat.min_eq_right (le_trans hdi (Nat.le_succ i))]

/-- **Initialization cardinality (`\label{eq:InitS}`)**: for budget $r \le d$, the initial
sensor set $S^0$ has exact cardinality $r$. -/
theorem leverageScoreInit_card {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) {r : ℕ} (hr : r ≤ d) :
    (leverageScoreInit Uk r).card = r := by
  rw [leverageScoreInit_def, List.toFinset_card_of_nodup (leverageScoreInitList_nodup Uk r),
    leverageScoreInitList_length, Nat.min_eq_left hr]

/-- **Greedy step optimality (`\label{eq:InitS}`)**: at each step $i < d$, the newly selected
sensor $s_{i+1} \notin S_i$ maximizes both the sensor leverage score and the Euclidean row norm
$\|U_k(s,:)\|_2$ over all remaining candidate sensors $s \notin S_i$. -/
theorem leverageScoreInitList_greedy_step {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) {i : ℕ} (hi : i < d) :
    ∃ s_i ∉ (leverageScoreInitList Uk i).toFinset,
      leverageScoreInitList Uk (i + 1) = leverageScoreInitList Uk i ++ [s_i] ∧
      (∀ s ∉ (leverageScoreInitList Uk i).toFinset,
        sensorLeverageScore Uk s ≤ sensorLeverageScore Uk s_i) ∧
      (∀ s ∉ (leverageScoreInitList Uk i).toFinset,
        Real.sqrt (sensorLeverageScore Uk s) ≤ Real.sqrt (sensorLeverageScore Uk s_i)) := by
  have hcard : (leverageScoreInitList Uk i).toFinset.card = i := by
    rw [List.toFinset_card_of_nodup (leverageScoreInitList_nodup Uk i),
      leverageScoreInitList_length, Nat.min_eq_left hi.le]
  have hne : (Finset.univ \ (leverageScoreInitList Uk i).toFinset).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff]
    have hsub : (leverageScoreInitList Uk i).toFinset ∩ Finset.univ =
        (leverageScoreInitList Uk i).toFinset := Finset.inter_univ _
    rw [hsub, Finset.card_univ, Fintype.card_fin, hcard]
    exact Nat.sub_pos_of_lt hi
  let hex := Finset.exists_max_image
    (Finset.univ \ (leverageScoreInitList Uk i).toFinset) (sensorLeverageScore Uk) hne
  refine ⟨Classical.choose hex, ?_, ?_, ?_, ?_⟩
  · have hmem := (Classical.choose_spec hex).1
    simpa [Finset.mem_sdiff] using hmem
  · simp only [leverageScoreInitList, dite_eq_left hne]
  · intro s hs
    have hmem : s ∈ Finset.univ \ (leverageScoreInitList Uk i).toFinset := by
      simpa [Finset.mem_sdiff] using hs
    exact (Classical.choose_spec hex).2 s hmem
  · intro s hs
    rw [rowNorm_le_iff_sensorLeverageScore_le]
    have hmem : s ∈ Finset.univ \ (leverageScoreInitList Uk i).toFinset := by
      simpa [Finset.mem_sdiff] using hs
    exact (Classical.choose_spec hex).2 s hmem

/-- Monotonicity of the initialized sensor set with respect to the sensor budget $r$. -/
theorem leverageScoreInit_subset {d k : ℕ}
    (Uk : Matrix (Fin d) (Fin k) ℝ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    leverageScoreInit Uk r₁ ⊆ leverageScoreInit Uk r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    refine Finset.Subset.trans ih ?_
    simp only [leverageScoreInit_def, leverageScoreInitList]
    split_ifs with hne
    · intro x hx
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx ⊢
      exact Or.inl hx
    · exact Finset.Subset.rfl

end LeverageScoreInitialization

/-! ### 3. Single-Slot Swap (`\label{eq:UpdateS}`) -/

section SingleSlotSwap

/-- Single-slot sensor replacement (Equation (3.37), Algorithm 3.1 lines 8–9):
given a current sensor set $S$ and a slot element $s_t \in S$, replace $s_t$ with a maximizer
$s^* \in \{s_t\} \cup (S_{\mathrm{all}} \setminus S)$ of
$s \mapsto \mathrm{obj}((S \setminus \{s_t\}) \cup \{s\})$, keeping $S$ unchanged when no
candidate strictly improves the objective. -/
@[expose] noncomputable def swapOneSensor {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (s_t : Fin d) : Finset (Fin d) :=
  if h : s_t ∈ S ∧ ∃ s ∈ Finset.univ \ S, obj S < obj (insert s (S.erase s_t)) then
    let hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
    let sStar := Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne)
    insert sStar (S.erase s_t)
  else
    S

/-- Unfolding lemma for `swapOneSensor`. -/
lemma swapOneSensor_def {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (s_t : Fin d) :
    swapOneSensor obj S s_t =
      if h : s_t ∈ S ∧ ∃ s ∈ Finset.univ \ S, obj S < obj (insert s (S.erase s_t)) then
        let hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
        let sStar := Classical.choose
          (Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne)
        insert sStar (S.erase s_t)
      else
        S :=
  rfl

/-- Single-slot swapping preserves the sensor budget cardinality $|S|$. -/
theorem swapOneSensor_card {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (s_t : Fin d) :
    (swapOneSensor obj S s_t).card = S.card := by
  simp only [swapOneSensor_def]
  split_ifs with h
  · set hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
    set sStar := Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne)
    have hsStar_mem : sStar ∈ Finset.univ \ S :=
      (Classical.choose_spec
        (Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne)).1
    have hsStar_notMem : sStar ∉ S.erase s_t := by
      have hnotS : sStar ∉ S := (Finset.mem_sdiff.mp hsStar_mem).2
      exact fun hmem ↦ hnotS (Finset.mem_of_mem_erase hmem)
    rw [Finset.card_insert_of_notMem hsStar_notMem, Finset.card_erase_of_mem h.1]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨s_t, h.1⟩)
  · rfl

/-- Single-slot swapping never decreases the objective function. -/
theorem swapOneSensor_monotone {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (s_t : Fin d) :
    obj S ≤ obj (swapOneSensor obj S s_t) := by
  simp only [swapOneSensor_def]
  split_ifs with h
  · set hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
    set hex := Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne
    have hmax := (Classical.choose_spec hex).2 h.2.choose h.2.choose_spec.1
    exact le_of_lt (lt_of_lt_of_le h.2.choose_spec.2 hmax)
  · exact le_rfl

/-- Whenever `swapOneSensor` modifies $S$, the objective strictly increases. -/
theorem swapOneSensor_ne_imp_lt {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (s_t : Fin d) (hne_set : swapOneSensor obj S s_t ≠ S) :
    obj S < obj (swapOneSensor obj S s_t) := by
  by_cases h : s_t ∈ S ∧ ∃ s ∈ Finset.univ \ S, obj S < obj (insert s (S.erase s_t))
  · simp only [swapOneSensor_def, dite_eq_left h]
    set hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
    set hex := Finset.exists_max_image (Finset.univ \ S) (fun s ↦ obj (insert s (S.erase s_t))) hne
    have hmax := (Classical.choose_spec hex).2 h.2.choose h.2.choose_spec.1
    exact lt_of_lt_of_le h.2.choose_spec.2 hmax
  · exfalso
    apply hne_set
    simp only [swapOneSensor_def, dite_eq_right h]

/-- Fixed-point characterization of `swapOneSensor`: for $s_t \in S$, `swapOneSensor obj S s_t = S`
if and only if no outside sensor $s \notin S$ strictly improves `obj (insert s (S.erase s_t))`. -/
theorem swapOneSensor_eq_self_iff {d : ℕ} (obj : Finset (Fin d) → ℝ)
    {S : Finset (Fin d)} {s_t : Fin d} (hs : s_t ∈ S) :
    swapOneSensor obj S s_t = S ↔ ∀ s ∉ S, obj (insert s (S.erase s_t)) ≤ obj S := by
  constructor
  · intro heq s hs_not
    by_contra! hlt
    have hne : swapOneSensor obj S s_t ≠ S := by
      intro hsame
      have hex : s_t ∈ S ∧ ∃ s' ∈ Finset.univ \ S, obj S < obj (insert s' (S.erase s_t)) :=
        ⟨hs, s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs_not⟩, hlt⟩
      have hgt : obj S < obj (swapOneSensor obj S s_t) := by
        simp only [swapOneSensor_def, dite_eq_left hex]
        set hne_cand : (Finset.univ \ S).Nonempty := ⟨hex.2.choose, hex.2.choose_spec.1⟩
        set hmax_ex := Finset.exists_max_image (Finset.univ \ S)
          (fun s' ↦ obj (insert s' (S.erase s_t))) hne_cand
        have hmax := (Classical.choose_spec hmax_ex).2 hex.2.choose hex.2.choose_spec.1
        exact lt_of_lt_of_le hex.2.choose_spec.2 hmax
      rw [hsame] at hgt
      exact lt_irrefl _ hgt
    exact hne heq
  · intro hle
    have hnot : ¬ (s_t ∈ S ∧ ∃ s ∈ Finset.univ \ S, obj S < obj (insert s (S.erase s_t))) := by
      rintro ⟨_, s, hs_mem, hlt⟩
      exact not_lt_of_ge (hle s (Finset.mem_sdiff.mp hs_mem).2) hlt
    simp only [swapOneSensor_def, dite_eq_right hnot]

/-- **Argmax optimality of single-slot replacement (`\label{eq:UpdateS}`)**: for $s_t \in S$,
`swapOneSensor obj S s_t` achieves the maximum of
$s \mapsto \mathrm{obj}((S \setminus \{s_t\}) \cup \{s\})$
over all candidates $s \in \{s_t\} \cup (S_{\mathrm{all}} \setminus S)$. -/
theorem swapOneSensor_argmax {d : ℕ} (obj : Finset (Fin d) → ℝ)
    {S : Finset (Fin d)} {s_t : Fin d} (hs : s_t ∈ S)
    {s : Fin d} (hcand : s ∈ insert s_t (Finset.univ \ S)) :
    obj (insert s (S.erase s_t)) ≤ obj (swapOneSensor obj S s_t) := by
  rcases Finset.mem_insert.mp hcand with hst | hs_out
  · rw [hst, Finset.insert_erase hs]
    exact swapOneSensor_monotone obj S s_t
  · by_cases h : s_t ∈ S ∧ ∃ s' ∈ Finset.univ \ S, obj S < obj (insert s' (S.erase s_t))
    · simp only [swapOneSensor_def, dite_eq_left h]
      set hne : (Finset.univ \ S).Nonempty := ⟨h.2.choose, h.2.choose_spec.1⟩
      set hex := Finset.exists_max_image (Finset.univ \ S)
        (fun s' ↦ obj (insert s' (S.erase s_t))) hne
      exact (Classical.choose_spec hex).2 s hs_out
    · have heq : swapOneSensor obj S s_t = S := by
        simp only [swapOneSensor_def, dite_eq_right h]
      rw [heq]
      exact (swapOneSensor_eq_self_iff obj hs).mp heq s (Finset.mem_sdiff.mp hs_out).2

end SingleSlotSwap

/-! ### 4. Outer Sweep and Swapping Greedy Algorithm (`\label{alg:swapping}`) -/

section SwappingGreedyAlgorithm

/-- Sequential sweep applying `swapOneSensor` across a list of candidate slots
(`\label{alg:swapping}`, lines 7–10). -/
noncomputable def swappingSweep {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) : List (Fin d) → Finset (Fin d)
  | [] => S
  | x :: xs => swappingSweep obj (swapOneSensor obj S x) xs

/-- One full pass of the swapping loop over all elements of $S$ (`\label{alg:swapping}`,
lines 7–11). -/
@[expose] noncomputable def swappingPass {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) : Finset (Fin d) :=
  swappingSweep obj S S.toList

/-- Unfolding lemma for `swappingPass`. -/
lemma swappingPass_def {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    swappingPass obj S = swappingSweep obj S S.toList :=
  rfl

/-- `swappingSweep` preserves set cardinality. -/
theorem swappingSweep_card {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (L : List (Fin d)) :
    (swappingSweep obj S L).card = S.card := by
  induction L generalizing S with
  | nil => rfl
  | cons x xs ih =>
    simp only [swappingSweep]
    rw [ih, swapOneSensor_card]

/-- `swappingPass` preserves set cardinality. -/
theorem swappingPass_card {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    (swappingPass obj S).card = S.card :=
  swappingSweep_card obj S S.toList

/-- `swappingSweep` never decreases the objective function. -/
theorem swappingSweep_monotone {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (L : List (Fin d)) :
    obj S ≤ obj (swappingSweep obj S L) := by
  induction L generalizing S with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [swappingSweep]
    exact le_trans (swapOneSensor_monotone obj S x) (ih (swapOneSensor obj S x))

/-- `swappingPass` never decreases the objective function. -/
theorem swappingPass_monotone {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    obj S ≤ obj (swappingPass obj S) :=
  swappingSweep_monotone obj S S.toList

/-- Whenever `swappingSweep` changes $S$, the objective strictly increases. -/
theorem swappingSweep_ne_imp_lt {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (L : List (Fin d)) (hne : swappingSweep obj S L ≠ S) :
    obj S < obj (swappingSweep obj S L) := by
  induction L generalizing S with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    simp only [swappingSweep] at hne ⊢
    by_cases hstep : swapOneSensor obj S x = S
    · rw [hstep] at hne ⊢
      exact ih S hne
    · exact lt_of_lt_of_le (swapOneSensor_ne_imp_lt obj S x hstep)
        (swappingSweep_monotone obj (swapOneSensor obj S x) xs)

/-- Whenever `swappingPass` changes $S$, the objective strictly increases. -/
theorem swappingPass_ne_imp_lt {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (hne : swappingPass obj S ≠ S) :
    obj S < obj (swappingPass obj S) :=
  swappingSweep_ne_imp_lt obj S S.toList hne

private lemma swappingSweep_eq_self_imp {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (L : List (Fin d))
    (heq : swappingSweep obj S L = S) :
    ∀ x ∈ L, swapOneSensor obj S x = S := by
  induction L with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    simp only [swappingSweep] at heq
    have hx : swapOneSensor obj S x = S := by
      by_contra hne
      have hlt := lt_of_lt_of_le (swapOneSensor_ne_imp_lt obj S x hne)
        (swappingSweep_monotone obj (swapOneSensor obj S x) xs)
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    rw [hx] at heq
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact ih heq y hy'

private lemma swappingSweep_eq_self_of_forall {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) (L : List (Fin d))
    (hall : ∀ x ∈ L, swapOneSensor obj S x = S) :
    swappingSweep obj S L = S := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [swappingSweep]
    rw [hall x (List.mem_cons_self ..)]
    exact ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)

/-- **Exact 1-swap local optimality characterization (`\label{alg:swapping}`)**:
a full swapping pass leaves $S$ unchanged if and only if no single-sensor replacement
$s_{\mathrm{in}} \in S \mapsto s_{\mathrm{out}} \notin S$ strictly increases the objective. -/
theorem swappingPass_eq_self_iff_local_opt {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) :
    swappingPass obj S = S ↔
      ∀ s_in ∈ S, ∀ s_out ∉ S, obj (insert s_out (S.erase s_in)) ≤ obj S := by
  constructor
  · intro heq s_in hs_in s_out hs_out
    have hstep := swappingSweep_eq_self_imp obj S S.toList heq s_in (Finset.mem_toList.mpr hs_in)
    exact (swapOneSensor_eq_self_iff obj hs_in).mp hstep s_out hs_out
  · intro hopt
    refine swappingSweep_eq_self_of_forall obj S S.toList fun s_in hs_in ↦ ?_
    exact (swapOneSensor_eq_self_iff obj (Finset.mem_toList.mp hs_in)).mpr (hopt s_in
      (Finset.mem_toList.mp hs_in))

/-- Finite set of equal-cardinality sensor sets with strictly higher objective value than $S$,
used as the termination measure for the swapping greedy loop. -/
noncomputable def betterSensorSets {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun T : Finset (Fin d) ↦ T.card = S.card ∧ obj S < obj T

private lemma betterSensorSets_card_lt {d : ℕ} (obj : Finset (Fin d) → ℝ)
    {S : Finset (Fin d)} (hne : swappingPass obj S ≠ S) :
    (betterSensorSets obj (swappingPass obj S)).card < (betterSensorSets obj S).card := by
  set S' := swappingPass obj S
  have hcard : S'.card = S.card := swappingPass_card obj S
  have hlt : obj S < obj S' := swappingPass_ne_imp_lt obj S hne
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro T hT
    simp only [betterSensorSets, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨hT.1.trans hcard, lt_trans hlt hT.2⟩
  · intro hsub
    have hmem : S' ∈ betterSensorSets obj S := by
      simp only [betterSensorSets, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcard, hlt⟩
    have hmem' := hsub hmem
    simp only [betterSensorSets, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
    exact not_lt_of_ge le_rfl hmem'

/-- Iterative outer loop of the swapping greedy algorithm (`\label{alg:swapping}`, lines 5–13),
repeatedly applying `swappingPass` until a fixed point is reached. -/
noncomputable def swappingGreedyLoop {d : ℕ} (obj : Finset (Fin d) → ℝ)
    (S : Finset (Fin d)) : Finset (Fin d) :=
  let S' := swappingPass obj S
  if _h : S' = S then S
  else swappingGreedyLoop obj S'
termination_by (betterSensorSets obj S).card
decreasing_by
  exact betterSensorSets_card_lt obj ‹_›

/-- `swappingGreedyLoop` preserves the sensor set cardinality. -/
theorem swappingGreedyLoop_card {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    (swappingGreedyLoop obj S).card = S.card := by
  fun_induction swappingGreedyLoop obj S with
  | case1 S _ _ => rfl
  | case2 S _ _ ih => exact ih.trans (swappingPass_card obj S)

/-- `swappingGreedyLoop` monotonically improves the objective function. -/
theorem swappingGreedyLoop_monotone {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    obj S ≤ obj (swappingGreedyLoop obj S) := by
  fun_induction swappingGreedyLoop obj S with
  | case1 S _ _ => exact le_rfl
  | case2 S _ _ ih => exact le_trans (swappingPass_monotone obj S) ih

/-- `swappingGreedyLoop` terminates at a fixed point of `swappingPass`. -/
theorem swappingGreedyLoop_fixed_point {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    swappingPass obj (swappingGreedyLoop obj S) = swappingGreedyLoop obj S := by
  fun_induction swappingGreedyLoop obj S with
  | case1 S _ h => exact h
  | case2 S _ _ ih => exact ih

/-- Every output of `swappingGreedyLoop` is a 1-swap local optimum of `obj`. -/
theorem swappingGreedyLoop_local_opt {d : ℕ} (obj : Finset (Fin d) → ℝ) (S : Finset (Fin d)) :
    ∀ s_in ∈ swappingGreedyLoop obj S, ∀ s_out ∉ swappingGreedyLoop obj S,
      obj (insert s_out ((swappingGreedyLoop obj S).erase s_in)) ≤ obj (swappingGreedyLoop obj S) :=
  (swappingPass_eq_self_iff_local_opt obj (swappingGreedyLoop obj S)).mp
    (swappingGreedyLoop_fixed_point obj S)

/-- **Swapping greedy algorithm (`\label{alg:swapping}`)**: initializes the sensor set via
`leverageScoreInit Uk r` (`\label{eq:InitS}`) and iteratively performs single-sensor swaps
(`\label{eq:UpdateS}`) until convergence. -/
@[expose] noncomputable def swappingGreedyAlg {d k : ℕ} (obj : Finset (Fin d) → ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) : Finset (Fin d) :=
  swappingGreedyLoop obj (leverageScoreInit Uk r)

/-- Unfolding lemma for `swappingGreedyAlg`. -/
lemma swappingGreedyAlg_def {d k : ℕ} (obj : Finset (Fin d) → ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    swappingGreedyAlg obj Uk r = swappingGreedyLoop obj (leverageScoreInit Uk r) :=
  rfl

/-- **Cardinality preservation (`\label{alg:swapping}`, line 2)**: for any budget $r \le d$,
`swappingGreedyAlg` outputs a sensor set of exact cardinality $r$. -/
theorem swappingGreedyAlg_card {d k : ℕ} (obj : Finset (Fin d) → ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) {r : ℕ} (hr : r ≤ d) :
    (swappingGreedyAlg obj Uk r).card = r := by
  rw [swappingGreedyAlg_def, swappingGreedyLoop_card, leverageScoreInit_card Uk hr]

/-- **Objective improvement over leverage-score initialization (`\label{alg:swapping}`)**:
the final sensor set selected by `swappingGreedyAlg` achieves an objective value at least as large
as the initial leverage-score sensor set $S^0$. -/
theorem swappingGreedyAlg_ge_init {d k : ℕ} (obj : Finset (Fin d) → ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    obj (leverageScoreInit Uk r) ≤ obj (swappingGreedyAlg obj Uk r) :=
  swappingGreedyLoop_monotone obj (leverageScoreInit Uk r)

/-- **1-swap local optimality at convergence (`\label{alg:swapping}`)**: no single swap between
a chosen sensor $s_{\mathrm{in}} \in S^*$ and an unchosen candidate sensor
$s_{\mathrm{out}} \notin S^*$ strictly increases the objective `obj`. -/
theorem swappingGreedyAlg_local_opt {d k : ℕ} (obj : Finset (Fin d) → ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    ∀ s_in ∈ swappingGreedyAlg obj Uk r, ∀ s_out ∉ swappingGreedyAlg obj Uk r,
      obj (insert s_out ((swappingGreedyAlg obj Uk r).erase s_in)) ≤
        obj (swappingGreedyAlg obj Uk r) :=
  swappingGreedyLoop_local_opt obj (leverageScoreInit Uk r)

end SwappingGreedyAlgorithm

/-! ### 5. Bridge to Boolean Design Matrices and Approximate EIG (`\label{eq:Psihat}`) -/

section DesignMatrixBridge

/-- Boolean sensor placement design matrix $W_S \in \{0, 1\}^{|S| \times d}$ associated with a
subset of candidate sensors $S \subseteq \{1, \dots, d\}$ (`\label{eq:W}`). -/
@[expose] def designMatrixOfFinset {d : ℕ} (S : Finset (Fin d)) : Matrix (Fin S.card) (Fin d) ℝ :=
  designMatrixOfEmb ((S.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _))

/-- Unfolding lemma for `designMatrixOfFinset`. -/
lemma designMatrixOfFinset_def {d : ℕ} (S : Finset (Fin d)) :
    designMatrixOfFinset S =
      designMatrixOfEmb ((S.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)) :=
  rfl

/-- Every sensor subset $S \subseteq \{1, \dots, d\}$ induces a valid Boolean sensor placement
design matrix $W_S \in \mathcal{W}$. -/
theorem isSensorDesignMatrix_designMatrixOfFinset {d : ℕ} (S : Finset (Fin d)) :
    IsSensorDesignMatrix (designMatrixOfFinset S) :=
  isSensorDesignMatrix_designMatrixOfEmb
    ((S.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _))

/-- A candidate sensor $j$ belongs to $S$ if and only if some row of `designMatrixOfFinset S`
has entry $1$ in column $j$. -/
theorem designMatrixOfFinset_mem_iff {d : ℕ} (S : Finset (Fin d)) (j : Fin d) :
    j ∈ S ↔ ∃ i : Fin S.card, designMatrixOfFinset S i j = 1 := by
  simp only [designMatrixOfFinset_def, designMatrixOfEmb_apply, Function.Embedding.trans_apply,
    Function.Embedding.coe_subtype]
  constructor
  · intro hj
    refine ⟨(S.orderIsoOfFin rfl).symm ⟨j, hj⟩, ?_⟩
    simp
  · rintro ⟨i, hi⟩
    split_ifs at hi with hij
    · rw [← hij]
      exact (S.orderIsoOfFin rfl i).2
    · norm_num at hi

/-- Subset-indexed approximate goal-oriented EIG objective
$\hat{\Psi}^\rho(W_S) = \frac{1}{2} \log \det (\mathbf{I}_{|S|} +
\hat{\mathbf{\Gamma}}_{\eta}(W_S)^{-1} W_S \hat{\mathbf{H}}_d^{\rho} W_S^T)$
evaluated on the Boolean design matrix $W_S = \mathrm{designMatrixOfFinset}(S)$
(`\label{eq:Psihat}`, `\label{eq:UpdateS}`). -/
@[expose] noncomputable def approxGoalEIGOfSet {d : ℕ}
    (Γnd ΔHdHat HdRhoHat : Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin d)) : ℝ :=
  let W := designMatrixOfFinset S
  let ΓηHat := W * (Γnd + ΔHdHat) * Wᵀ
  (1 / 2 : ℝ) * Real.log (1 + ΓηHat⁻¹ * (W * HdRhoHat * Wᵀ)).det

/-- Equivalence of `approxGoalEIGOfSet` with the Cholesky-factored formula
$\hat{\Psi}^\rho(W_S) = \frac{1}{2} \log \det
(\mathbf{I}_r + \hat{L}^T W_S \hat{\mathbf{H}}_d^{\rho} W_S^T \hat{L})$
when $\hat{\mathbf{\Gamma}}_{\eta}(W_S)^{-1} = \hat{L}\hat{L}^T$ (`\label{eq:Psihat}`). -/
theorem approxGoalEIGOfSet_eq_cholesky {d : ℕ}
    (Γnd ΔHdHat HdRhoHat : Matrix (Fin d) (Fin d) ℝ)
    (S : Finset (Fin d)) {Lhat : Matrix (Fin S.card) (Fin S.card) ℝ}
    (hchol : (designMatrixOfFinset S * (Γnd + ΔHdHat) * (designMatrixOfFinset S)ᵀ)⁻¹ =
      Lhat * Lhatᵀ) :
    approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat S =
      (1 / 2 : ℝ) *
        Real.log (1 + Lhatᵀ * designMatrixOfFinset S * HdRhoHat *
          (designMatrixOfFinset S)ᵀ * Lhat).det := by
  set W := designMatrixOfFinset S
  have hdet :
      (1 + (W * (Γnd + ΔHdHat) * Wᵀ)⁻¹ * (W * HdRhoHat * Wᵀ)).det =
        (1 + Lhatᵀ * W * HdRhoHat * Wᵀ * Lhat).det := by
    rw [hchol]
    have hmul1 :
        1 + (Lhat * Lhatᵀ) * (W * HdRhoHat * Wᵀ) =
          1 + Lhat * (Lhatᵀ * (W * HdRhoHat * Wᵀ)) := by
      simp only [Matrix.mul_assoc]
    have hmul2 :
        1 + (Lhatᵀ * (W * HdRhoHat * Wᵀ)) * Lhat =
          1 + Lhatᵀ * W * HdRhoHat * Wᵀ * Lhat := by
      simp only [Matrix.mul_assoc]
    rw [hmul1, ← Matrix.det_one_add_mul_comm (Lhatᵀ * (W * HdRhoHat * Wᵀ)) Lhat, hmul2]
  simp only [approxGoalEIGOfSet, W, hdet]

/-- Applying `swappingGreedyAlg` to the approximate goal-oriented EIG objective
$\hat{\Psi}^\rho(W_S)$ produces a sensor set of cardinality $r$ whose design matrix $W_{S^*}$
is a valid Boolean sensor placement matrix and achieves
$\hat{\Psi}^\rho(W_{S^0}) \le \hat{\Psi}^\rho(W_{S^*})$. -/
theorem swappingGreedyAlg_approxGoalEIG_ge_init {d k : ℕ}
    (Γnd ΔHdHat HdRhoHat : Matrix (Fin d) (Fin d) ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) {r : ℕ} (hr : r ≤ d) :
    let SStar := swappingGreedyAlg (approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat) Uk r
    SStar.card = r ∧
      IsSensorDesignMatrix (designMatrixOfFinset SStar) ∧
      approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat (leverageScoreInit Uk r) ≤
        approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat SStar :=
  ⟨swappingGreedyAlg_card _ Uk hr,
    isSensorDesignMatrix_designMatrixOfFinset _,
    swappingGreedyAlg_ge_init _ Uk r⟩

/-- The sensor set $S^*$ returned by `swappingGreedyAlg` on `approxGoalEIGOfSet` is a 1-swap
local maximizer of $\hat{\Psi}^\rho(W_S)$. -/
theorem swappingGreedyAlg_approxGoalEIG_local_opt {d k : ℕ}
    (Γnd ΔHdHat HdRhoHat : Matrix (Fin d) (Fin d) ℝ)
    (Uk : Matrix (Fin d) (Fin k) ℝ) (r : ℕ) :
    let SStar := swappingGreedyAlg (approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat) Uk r
    ∀ s_in ∈ SStar, ∀ s_out ∉ SStar,
      approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat (insert s_out (SStar.erase s_in)) ≤
        approxGoalEIGOfSet Γnd ΔHdHat HdRhoHat SStar :=
  swappingGreedyAlg_local_opt _ Uk r

/-- Concrete non-vacuity witness on `Fin 3` (`d = 3`, `k = 2`, `r = 2`):
verifies `leverageScoreInit`, `swappingGreedyAlg`, `IsSensorDesignMatrix`, strict objective
improvement over initialization, and 1-swap local optimality on a concrete orthonormal matrix
$U_2 \in \mathbb{R}^{3 \times 2}$. -/
theorem swappingGreedyAlg_fin_three_witness :
    let Uk : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![1, 0], ![0, Real.sqrt 3 / 2], ![0, 1 / 2]]
    let obj : Finset (Fin 3) → ℝ := fun S ↦
      (if (0 : Fin 3) ∈ S then 2 else 0) +
      (if (1 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S then 3 else 0)
    Ukᵀ * Uk = 1 ∧
      leverageScoreInit Uk 2 = ({0, 1} : Finset (Fin 3)) ∧
      swappingGreedyAlg obj Uk 2 = ({0, 2} : Finset (Fin 3)) ∧
      IsSensorDesignMatrix (designMatrixOfFinset (swappingGreedyAlg obj Uk 2)) ∧
      obj (leverageScoreInit Uk 2) < obj (swappingGreedyAlg obj Uk 2) := by
  intro Uk obj
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hUk : Ukᵀ * Uk = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uk, Matrix.mul_apply, Fin.sum_univ_three]; linarith [hsq3]
  have hscore0 : sensorLeverageScore Uk 0 = 1 := by
    simp [sensorLeverageScore_def, Uk, Fin.sum_univ_two]
  have hscore1 : sensorLeverageScore Uk 1 = 3 / 4 := by
    have h1 : sensorLeverageScore Uk 1 = (Real.sqrt 3 / 2) ^ 2 := by
      simp [sensorLeverageScore_def, Fin.sum_univ_two, Uk]
    exact h1.trans hsq3
  have hscore2 : sensorLeverageScore Uk 2 = 1 / 4 := by
    have h2 : sensorLeverageScore Uk 2 = (1 / 2 : ℝ) ^ 2 := by
      simp [sensorLeverageScore_def, Fin.sum_univ_two, Uk]
    rw [h2]
    norm_num
  have hstep0 : leverageScoreInitList Uk 1 = [0] := by
    obtain ⟨s0, _, heq0, hmax0, _⟩ := leverageScoreInitList_greedy_step Uk (by norm_num : 0 < 3)
    have hlist0 : leverageScoreInitList Uk 0 = [] := rfl
    rw [hlist0] at heq0 hmax0
    have hs0_eq : s0 = 0 := by
      fin_cases s0
      · rfl
      · have hle := hmax0 0 (by simp)
        change sensorLeverageScore Uk 0 ≤ sensorLeverageScore Uk 1 at hle
        linarith [hscore0, hscore1]
      · have hle := hmax0 0 (by simp)
        change sensorLeverageScore Uk 0 ≤ sensorLeverageScore Uk 2 at hle
        linarith [hscore0, hscore2]
    rw [heq0, hs0_eq]
    rfl
  have hstep1 : leverageScoreInitList Uk 2 = [0, 1] := by
    obtain ⟨s1, hs1_not, heq1, hmax1, _⟩ :=
      leverageScoreInitList_greedy_step Uk (by norm_num : 1 < 3)
    rw [hstep0] at hs1_not heq1 hmax1
    have hs1_eq : s1 = 1 := by
      fin_cases s1
      · simp at hs1_not
      · rfl
      · have hle := hmax1 1 (by simp)
        change sensorLeverageScore Uk 1 ≤ sensorLeverageScore Uk 2 at hle
        linarith [hscore1, hscore2]
    rw [heq1, hs1_eq]
    rfl
  have hinit : leverageScoreInit Uk 2 = ({0, 1} : Finset (Fin 3)) := by
    rw [leverageScoreInit_def, hstep1]
    ext x
    simp
  have halg : swappingGreedyAlg obj Uk 2 = ({0, 2} : Finset (Fin 3)) := by
    rw [swappingGreedyAlg_def, hinit]
    have hcard := swappingGreedyLoop_card obj ({0, 1} : Finset (Fin 3))
    have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [hcard01] at hcard
    set SStar := swappingGreedyLoop obj ({0, 1} : Finset (Fin 3))
    have hsub : SStar ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
      intro x _; fin_cases x <;> simp
    have hcases : SStar = {0, 1} ∨ SStar = {0, 2} ∨ SStar = {1, 2} := by
      have hcard_sdiff : (({0, 1, 2} : Finset (Fin 3)) \ SStar).card = 1 := by
        rw [Finset.card_sdiff]
        have hinter : SStar ∩ ({0, 1, 2} : Finset (Fin 3)) = SStar :=
          Finset.inter_eq_left.mpr hsub
        rw [hinter, hcard]
        decide
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hunion : SStar ∪ (({0, 1, 2} : Finset (Fin 3)) \ SStar) = {0, 1, 2} :=
        Finset.union_sdiff_of_subset hsub
      rw [hz, Finset.union_singleton] at hunion
      have hz_not : z ∉ SStar := by
        have hmem : z ∈ ({0, 1, 2} : Finset (Fin 3)) \ SStar := by
          rw [hz]
          exact Finset.mem_singleton_self z
        exact (Finset.mem_sdiff.mp hmem).2
      fin_cases z
      · change insert (0 : Fin 3) SStar = {0, 1, 2} at hunion
        change (0 : Fin 3) ∉ SStar at hz_not
        have h1_ins : (1 : Fin 3) ∈ insert 0 SStar := by rw [hunion]; simp
        have h2_ins : (2 : Fin 3) ∈ insert 0 SStar := by rw [hunion]; simp
        have h1 : (1 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h1_ins).resolve_left (by decide)
        have h2 : (2 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h2_ins).resolve_left (by decide)
        right; right
        ext x; fin_cases x <;> simp [hz_not, h1, h2]
      · change insert (1 : Fin 3) SStar = {0, 1, 2} at hunion
        change (1 : Fin 3) ∉ SStar at hz_not
        have h0_ins : (0 : Fin 3) ∈ insert 1 SStar := by rw [hunion]; simp
        have h2_ins : (2 : Fin 3) ∈ insert 1 SStar := by rw [hunion]; simp
        have h0 : (0 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h0_ins).resolve_left (by decide)
        have h2 : (2 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h2_ins).resolve_left (by decide)
        right; left
        ext x; fin_cases x <;> simp [hz_not, h0, h2]
      · change insert (2 : Fin 3) SStar = {0, 1, 2} at hunion
        change (2 : Fin 3) ∉ SStar at hz_not
        have h0_ins : (0 : Fin 3) ∈ insert 2 SStar := by rw [hunion]; simp
        have h1_ins : (1 : Fin 3) ∈ insert 2 SStar := by rw [hunion]; simp
        have h0 : (0 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h0_ins).resolve_left (by decide)
        have h1 : (1 : Fin 3) ∈ SStar :=
          (Finset.mem_insert.mp h1_ins).resolve_left (by decide)
        left
        ext x; fin_cases x <;> simp [hz_not, h0, h1]
    rcases hcases with h01 | h02 | h12
    · exfalso
      have hloc := swappingGreedyLoop_local_opt obj ({0, 1} : Finset (Fin 3))
      change ∀ s_in ∈ SStar, ∀ s_out ∉ SStar,
        obj (insert s_out (SStar.erase s_in)) ≤ obj SStar at hloc
      rw [h01] at hloc
      have hstep := hloc 1 (by simp) 2 (by simp)
      norm_num [obj] at hstep
    · exact h02
    · exfalso
      have hloc := swappingGreedyLoop_local_opt obj ({0, 1} : Finset (Fin 3))
      change ∀ s_in ∈ SStar, ∀ s_out ∉ SStar,
        obj (insert s_out (SStar.erase s_in)) ≤ obj SStar at hloc
      rw [h12] at hloc
      have hstep := hloc 1 (by simp) 0 (by simp)
      norm_num [obj] at hstep
  refine ⟨hUk, hinit, halg, ?_, ?_⟩
  · rw [halg]
    exact isSensorDesignMatrix_designMatrixOfFinset _
  · rw [hinit, halg]
    norm_num [obj]

end DesignMatrixBridge

end Papers.arxiv_2102_06627
