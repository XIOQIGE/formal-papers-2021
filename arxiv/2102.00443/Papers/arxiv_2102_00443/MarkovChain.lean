module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularPowers
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2102_00443.Automaton

/-!
# Automaton Markov Chain and Theorem 1.1(a) Avoidance Bounds

Formalizes the automaton count matrix, uniform Markov transition matrix `P_{v,k}`
(`\label{pxixi}`, `\label{Pxixi}`), uniform product-measure avoidance probability bound, and
Theorem 1.1(a) (`\label{BM_theorem}`, lines 185 and 446--512) of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms.

## Main declarations

- `automatonCountMatrix`, `automatonCountMatrix_def`, `automatonCountMatrix_apply`,
  `automatonCountMatrix_apply_eq_ite`, `automatonCountMatrix_diag`,
  `automatonCountMatrix_row_sum`, `automatonCountMatrix_isUpperTriangular`,
  `automatonCountMatrix_eq_zero_of_notMem_avoidStates`, `automatonCountMatrix_emptyState_diag`,
  `automatonCountMatrix_diag_le`, `pow_automatonCountMatrix_apply`,
  `card_exactOccWords_zero_eq_sum_pow_countMatrix`, `avoidSubmatrix`,
  `pow_avoidSubmatrix_apply`, `avoidSubmatrix_isUpperTriangular`.
- `automatonTransitionMatrix`, `automatonTransitionMatrix_def`, `automatonTransitionMatrix_apply`,
  `automatonTransitionMatrix_eq_ite`, `automatonTransitionMatrix_nonneg`,
  `automatonTransitionMatrix_row_sum`, `automatonTransitionMatrix_isUpperTriangular`,
  `automatonTransitionMatrix_emptyState_diag`, `automatonTransitionMatrix_diag_le`,
  `pow_automatonTransitionMatrix_apply`, `card_exactOccWords_zero_eq_pow_mul_sum_transition`,
  `uniformWordStateProb_eq_pow_transition`, `uniformWordStepProb_eq_mul_transition`,
  `uniformWordAvoidProb_eq_sum_pow_transition`, `uniformWordAvoidProb_le_triangularBinomBound`.
- `pow_sub_one_le_card_exactOccWords_zero`, `card_exactOccWords_zero_bounds_nat`,
  `card_exactOccWords_zero_bounds_real_nondiv`,
  `card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one`, `card_exactOccWords_zero_bounds_real`,
  `card_exactOccWords_zero_bounds_real_of_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`) Section 1
(`\label{BM_theorem}` part (a), line 185) and Section 3 (`\label{kn-sec}`,
`\label{pxixi}`, `\label{Pxixi}`, lines 446--512).

## Formalization notes

- Line 478 writes `ξ ∈ 𝒱_k(ξ)` for `ξ ∈ 𝒱_k(v)`.
- The divided ratio `(k - d + 1) / (d - 1)` in Theorem 1.1(a) (`main.tex:185`) requires
  `2 ≤ d < k`, whereas for `d = 1` the avoidance count vanishes once `n > (v.length - 1) * k`
  (`card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one`) and the pre-division binomial bound
  (`main.tex:509`) holds for all `1 ≤ d ≤ k` (`card_exactOccWords_zero_bounds_nat`,
  `card_exactOccWords_zero_bounds_real_nondiv`).
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section AutomatonMatrices

variable {α : Type*} [LinearOrder α]

/-- Computable decidability of the one-step extension relation `PatternStepRel v k ξ η`. -/
instance instDecidablePatternStepRel (v : List α) (k : ℕ) (ξ η : PatternState v k) :
    Decidable (PatternStepRel v k ξ η) :=
  decidable_of_iff (ξ ≠ η ∧ ∃ a : Fin k, η = patternStep v k ξ a) patternStepRel_def.symm

/-- Integer transition count matrix of the avoidance automaton on `PatternState v k`: entry
`(ξ, η)` counts letters `a : Fin k` satisfying `patternStep v k ξ a = η`. -/
def automatonCountMatrix (v : List α) (k : ℕ) :
    Matrix (PatternState v k) (PatternState v k) ℕ :=
  Matrix.of fun ξ η ↦ (Finset.univ.filter fun a : Fin k ↦ patternStep v k ξ a = η).card

/-- Definitional unfolding of `automatonCountMatrix`. -/
theorem automatonCountMatrix_def (v : List α) (k : ℕ) :
    automatonCountMatrix v k =
      Matrix.of fun ξ η ↦ (Finset.univ.filter fun a : Fin k ↦ patternStep v k ξ a = η).card :=
  rfl

/-- Entrywise evaluation of `automatonCountMatrix`. -/
@[simp, grind =]
theorem automatonCountMatrix_apply (v : List α) (k : ℕ) (ξ η : PatternState v k) :
    automatonCountMatrix v k ξ η =
      (Finset.univ.filter fun a : Fin k ↦ patternStep v k ξ a = η).card :=
  rfl

/-- Piecewise characterization of `automatonCountMatrix v k ξ η`: `1` on one-step extensions
`PatternStepRel v k ξ η`, `k - (extendLetters v k ξ).card` on the diagonal `η = ξ`, and `0`
otherwise. -/
theorem automatonCountMatrix_apply_eq_ite (v : List α) (k : ℕ) (ξ η : PatternState v k) :
    automatonCountMatrix v k ξ η =
      if PatternStepRel v k ξ η then 1
      else if η = ξ then k - (extendLetters v k ξ).card
      else 0 := by
  rw [automatonCountMatrix_apply]
  by_cases hstep : PatternStepRel v k ξ η
  · simp only [hstep, ↓reduceIte]
    obtain ⟨hne, a, ha⟩ := patternStepRel_def.mp hstep
    have hfilt : (Finset.univ.filter fun b : Fin k ↦ patternStep v k ξ b = η) = {a} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hb ↦ patternStepRel_unique_letter hne hb.symm ha, fun hb ↦ hb ▸ ha.symm⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [hstep, ↓reduceIte]
    by_cases heq : η = ξ
    · subst heq; simp only [↓reduceIte]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun a : Fin k ↦ patternStep v k η a = η)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      have hne_eq : (Finset.univ.filter fun a : Fin k ↦ ¬ patternStep v k η a = η) =
          extendLetters v k η := by rw [extendLetters_def]
      rw [hne_eq] at hsum; omega
    · simp only [heq, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ ha; exact hstep (patternStepRel_def.mpr ⟨Ne.symm heq, a, ha.symm⟩)

/-- Diagonal entries of `automatonCountMatrix v k` count non-extending letters
`k - (extendLetters v k ξ).card`. -/
@[grind =]
theorem automatonCountMatrix_diag (v : List α) (k : ℕ) (ξ : PatternState v k) :
    automatonCountMatrix v k ξ ξ = k - (extendLetters v k ξ).card := by
  have hnot : ¬ PatternStepRel v k ξ ξ := fun h ↦ (patternStepRel_def.mp h).1 rfl
  rw [automatonCountMatrix_apply_eq_ite]; simp [hnot]

/-- Every row of `automatonCountMatrix v k` sums to `k`. -/
theorem automatonCountMatrix_row_sum (v : List α) (k : ℕ) (ξ : PatternState v k) :
    ∑ η : PatternState v k, automatonCountMatrix v k ξ η = k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun a : Fin k ↦ patternStep v k ξ a) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm

/-- `automatonCountMatrix v k` is upper-triangular with respect to the weight-refined linear order
on `PatternState v k`. -/
theorem automatonCountMatrix_isUpperTriangular (v : List α) (k : ℕ) :
    (automatonCountMatrix v k).IsUpperTriangular := by
  intro ξ η hlt
  have hlt' : η < ξ := hlt
  have hnot : ¬ PatternStepRel v k ξ η := fun hstep ↦
    lt_asymm hlt' (PatternState.lt_of_stateWeight_lt (stateWeight_lt_of_patternStepRel hstep))
  rw [automatonCountMatrix_apply_eq_ite]; simp [hnot, ne_of_lt hlt']

/-- Reachable non-avoiding states have zero transitions into `avoidStates v k`. -/
theorem automatonCountMatrix_eq_zero_of_notMem_avoidStates {v : List α} {k : ℕ}
    {ξ η : PatternState v k} (hreach : ξ ∈ reachableStates v k) (hξ : ξ ∉ avoidStates v k)
    (hη : η ∈ avoidStates v k) :
    automatonCountMatrix v k ξ η = 0 := by
  rw [automatonCountMatrix_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha; exact patternStep_notMem_avoidStates_of_notMem hreach hξ a (ha.symm ▸ hη)

private lemma one_le_toFinset_card_of_ne_nil {v : List α} (hv : v ≠ []) :
    1 ≤ v.toFinset.card :=
  Finset.card_pos.mpr ⟨v[0]'(List.length_pos_of_ne_nil hv),
    List.mem_toFinset.mpr (List.getElem_mem _)⟩

/-- For nonempty `v` with `v.toFinset.card ≤ k`, the initial diagonal entry of
`automatonCountMatrix v k` equals `v.toFinset.card - 1`. -/
theorem automatonCountMatrix_emptyState_diag {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) :
    automatonCountMatrix v k (emptyState v k) (emptyState v k) = v.toFinset.card - 1 := by
  rw [automatonCountMatrix_diag, card_extendLetters_emptyState hv hdk]
  have := one_le_toFinset_card_of_ne_nil hv; omega

/-- Every avoiding state `ξ ∈ avoidStates v k` satisfies the diagonal bound
`automatonCountMatrix v k ξ ξ ≤ v.toFinset.card - 1` whenever `v.toFinset.card ≤ k`. -/
theorem automatonCountMatrix_diag_le {v : List α} {k : ℕ} (hdk : v.toFinset.card ≤ k)
    {ξ : PatternState v k} (hξ : ξ ∈ avoidStates v k) :
    automatonCountMatrix v k ξ ξ ≤ v.toFinset.card - 1 := by
  rw [automatonCountMatrix_diag]; have := card_extendLetters_ge_sub hdk hξ; omega

/-- Exact walk enumeration: entry `(ξ, η)` of `automatonCountMatrix v k ^ n` counts length-`n`
words over `Fin k` carrying state `ξ` to state `η` under `List.foldl (patternStep v k)`. -/
theorem pow_automatonCountMatrix_apply (v : List α) (k n : ℕ) (ξ η : PatternState v k) :
    (automatonCountMatrix v k ^ n) ξ η =
      ((wordsOn (Finset.univ : Finset (Fin k)) n).filter fun w ↦
        w.foldl (patternStep v k) ξ = η).card := by
  induction n generalizing ξ with
  | zero =>
    rw [pow_zero, wordsOn_zero, Finset.filter_singleton]
    by_cases h : ξ = η
    · subst h; simp
    · simp [Matrix.one_apply_ne h, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, wordsOn_succ]
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        fun a ↦ ((wordsOn (Finset.univ : Finset (Fin k)) n).image (a :: ·)).filter
          fun w ↦ w.foldl (patternStep v k) ξ = η := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun w ha hb ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
        obtain ⟨_, _, hw'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        exact hab (List.cons.inj hw').1.symm
    have hfilt : ((Finset.univ.biUnion fun a : Fin k ↦
          (wordsOn (Finset.univ : Finset (Fin k)) n).image (a :: ·)).filter
        fun w ↦ w.foldl (patternStep v k) ξ = η) =
      Finset.univ.biUnion fun a : Fin k ↦
        ((wordsOn (Finset.univ : Finset (Fin k)) n).image (a :: ·)).filter
          fun w ↦ w.foldl (patternStep v k) ξ = η := by
      ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨a, ha⟩, hf⟩ ↦ ⟨a, ha, hf⟩, fun ⟨a, ha, hf⟩ ↦ ⟨⟨a, ha⟩, hf⟩⟩
    rw [hfilt, Finset.card_biUnion hdisj]
    have hstep_card : ∀ a : Fin k,
        (((wordsOn (Finset.univ : Finset (Fin k)) n).image (a :: ·)).filter
          fun w ↦ w.foldl (patternStep v k) ξ = η).card =
        (automatonCountMatrix v k ^ n) (patternStep v k ξ a) η := fun a ↦ by
      rw [ih (patternStep v k ξ a)]
      have himg : ((wordsOn (Finset.univ : Finset (Fin k)) n).filter
            fun u ↦ u.foldl (patternStep v k) (patternStep v k ξ a) = η).image (a :: ·) =
          ((wordsOn (Finset.univ : Finset (Fin k)) n).image (a :: ·)).filter
            fun w ↦ w.foldl (patternStep v k) ξ = η := by
        ext w; simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨u, ⟨hu, hf⟩, h⟩ ↦ ⟨⟨u, hu, h⟩, by rw [← h, List.foldl_cons]; exact hf⟩,
          fun ⟨⟨u, hu, h⟩, hf⟩ ↦ ⟨u, ⟨hu, by rw [← h, List.foldl_cons] at hf; exact hf⟩, h⟩⟩
      rw [← himg, Finset.card_image_of_injective _ List.cons_injective]
    simp_rw [hstep_card]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun a : Fin k ↦ patternStep v k ξ a) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, smul_eq_mul, automatonCountMatrix_apply]

/-- Pattern-avoiding length-`n` words over `Fin k` are counted by summing row `emptyState v k` of
`automatonCountMatrix v k ^ n` over `avoidStates v k`. -/
theorem card_exactOccWords_zero_eq_sum_pow_countMatrix (v : List α) (k n : ℕ) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card =
      ∑ η ∈ avoidStates v k, (automatonCountMatrix v k ^ n) (emptyState v k) η := by
  have hset : exactOccWords v 0 (Finset.univ : Finset (Fin k)) n =
      (wordsOn (Finset.univ : Finset (Fin k)) n).filter fun w ↦
        w.foldl (patternStep v k) (emptyState v k) ∈ avoidStates v k := by
    ext w
    simp only [mem_exactOccWords, Finset.mem_filter, ← avoidsWordPattern_def,
      avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates, runAvoidanceAutomaton_def]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun w : List (Fin k) ↦ w.foldl (patternStep v k) (emptyState v k))
    (s := (wordsOn (Finset.univ : Finset (Fin k)) n).filter fun w ↦
      w.foldl (patternStep v k) (emptyState v k) ∈ avoidStates v k)
    (t := avoidStates v k) (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  rw [hset, hfib]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [pow_automatonCountMatrix_apply]
  congr 1; ext w; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hw, _⟩, hf⟩ ↦ ⟨hw, hf⟩, fun ⟨hw, hf⟩ ↦ ⟨⟨hw, hf.symm ▸ hη⟩, hf⟩⟩

/-- Uniform Markov chain transition matrix `P_{v,k}` on `PatternState v k`, with entry `(ξ, η)`
equal to `(automatonCountMatrix v k ξ η : ℝ) / (k : ℝ)`. -/
noncomputable def automatonTransitionMatrix (v : List α) (k : ℕ) :
    Matrix (PatternState v k) (PatternState v k) ℝ :=
  Matrix.of fun ξ η ↦ (automatonCountMatrix v k ξ η : ℝ) / (k : ℝ)

/-- Definitional unfolding of `automatonTransitionMatrix`. -/
theorem automatonTransitionMatrix_def (v : List α) (k : ℕ) :
    automatonTransitionMatrix v k =
      Matrix.of fun ξ η ↦ (automatonCountMatrix v k ξ η : ℝ) / (k : ℝ) :=
  rfl

/-- Entrywise evaluation of `automatonTransitionMatrix`. -/
@[simp, grind =]
theorem automatonTransitionMatrix_apply (v : List α) (k : ℕ) (ξ η : PatternState v k) :
    automatonTransitionMatrix v k ξ η = (automatonCountMatrix v k ξ η : ℝ) / (k : ℝ) :=
  rfl

/-- Piecewise characterization of the Markov transition probabilities `P_{v,k}(ξ, η)` for
`1 ≤ k`. -/
theorem automatonTransitionMatrix_eq_ite {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (ξ η : PatternState v k) :
    automatonTransitionMatrix v k ξ η =
      if PatternStepRel v k ξ η then (1 : ℝ) / (k : ℝ)
      else if η = ξ then 1 - ((extendLetters v k ξ).card : ℝ) / (k : ℝ)
      else 0 := by
  rw [automatonTransitionMatrix_apply, automatonCountMatrix_apply_eq_ite]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hstep : PatternStepRel v k ξ η
  · simp [hstep]
  · simp only [hstep, ↓reduceIte]
    by_cases heq : η = ξ
    · subst heq; simp only [↓reduceIte]
      have hle : (extendLetters v k η).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      rw [Nat.cast_sub hle, sub_div, div_self hk0]
    · simp [heq]

/-- Every entry of `automatonTransitionMatrix v k` is nonnegative. -/
theorem automatonTransitionMatrix_nonneg (v : List α) (k : ℕ) (ξ η : PatternState v k) :
    0 ≤ automatonTransitionMatrix v k ξ η := by
  rw [automatonTransitionMatrix_apply]; positivity

/-- For `1 ≤ k`, every row of `automatonTransitionMatrix v k` sums to `1`. -/
theorem automatonTransitionMatrix_row_sum {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (ξ : PatternState v k) :
    ∑ η : PatternState v k, automatonTransitionMatrix v k ξ η = 1 := by
  simp_rw [automatonTransitionMatrix_apply, ← Finset.sum_div, ← Nat.cast_sum,
    automatonCountMatrix_row_sum]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- `automatonTransitionMatrix v k` is upper-triangular. -/
theorem automatonTransitionMatrix_isUpperTriangular (v : List α) (k : ℕ) :
    (automatonTransitionMatrix v k).IsUpperTriangular := fun _ _ hlt ↦ by
  rw [automatonTransitionMatrix_apply, automatonCountMatrix_isUpperTriangular v k hlt]; simp

/-- For nonempty `v` with `v.toFinset.card ≤ k`, the initial diagonal transition probability equals
`((v.toFinset.card - 1 : ℕ) : ℝ) / (k : ℝ)`. -/
theorem automatonTransitionMatrix_emptyState_diag {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) :
    automatonTransitionMatrix v k (emptyState v k) (emptyState v k) =
      ((v.toFinset.card - 1 : ℕ) : ℝ) / (k : ℝ) := by
  rw [automatonTransitionMatrix_apply, automatonCountMatrix_emptyState_diag hv hdk]

/-- Every avoiding state `ξ ∈ avoidStates v k` has self-loop probability at most
`((v.toFinset.card - 1 : ℕ) : ℝ) / (k : ℝ)` whenever `1 ≤ k` and `v.toFinset.card ≤ k`. -/
theorem automatonTransitionMatrix_diag_le {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (hdk : v.toFinset.card ≤ k) {ξ : PatternState v k} (hξ : ξ ∈ avoidStates v k) :
    automatonTransitionMatrix v k ξ ξ ≤ ((v.toFinset.card - 1 : ℕ) : ℝ) / (k : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (automatonCountMatrix_diag_le hdk hξ))
    (Nat.cast_pos.mpr hk).le

/-- For `1 ≤ k`, the `n`-step transition probability matrix scales the `n`-th power of the integer
count matrix by `1 / k ^ n`. -/
theorem pow_automatonTransitionMatrix_apply {v : List α} {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (ξ η : PatternState v k) :
    (automatonTransitionMatrix v k ^ n) ξ η =
      ((automatonCountMatrix v k ^ n) ξ η : ℝ) / (k : ℝ) ^ n := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction n generalizing ξ with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, div_one]
    by_cases h : ξ = η
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [automatonTransitionMatrix_apply, ih ζ, Nat.cast_mul, pow_succ']; field_simp [hk0]

/-- Exact Markov walk identity: for `1 ≤ k`, the number of `v`-avoiding length-`n` words over
`Fin k` equals `k ^ n` times the `n`-step probability of remaining in `avoidStates v k`. -/
theorem card_exactOccWords_zero_eq_pow_mul_sum_transition {v : List α} {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) =
      (k : ℝ) ^ n *
        ∑ η ∈ avoidStates v k, (automatonTransitionMatrix v k ^ n) (emptyState v k) η := by
  have hkn : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  rw [card_exactOccWords_zero_eq_sum_pow_countMatrix, Nat.cast_sum]
  simp_rw [pow_automatonTransitionMatrix_apply hk, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ hkn]

private lemma card_filter_ofFn_eq_state (v : List α) (k n : ℕ) (η : PatternState v k) :
    (Finset.univ.filter fun X : Fin n → Fin k ↦
        runAvoidanceAutomaton v k (List.ofFn X) = η).card =
      (automatonCountMatrix v k ^ n) (emptyState v k) η := by
  rw [pow_automatonCountMatrix_apply]
  have himg : (Finset.univ.filter fun X : Fin n → Fin k ↦
        runAvoidanceAutomaton v k (List.ofFn X) = η).image List.ofFn =
      (wordsOn (Finset.univ : Finset (Fin k)) n).filter fun w ↦
        w.foldl (patternStep v k) (emptyState v k) = η := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_wordsOn]
    simp_rw [runAvoidanceAutomaton_def]
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟨List.length_ofFn, fun _ _ ↦ trivial⟩, hX⟩
    · rintro ⟨⟨hw, _⟩, hf⟩
      let X : Fin n → Fin k := fun i ↦ w[i.1]'(i.2.trans_eq hw.symm)
      have hof : List.ofFn X = w :=
        List.ext_getElem (by simp [hw]) (by simp [X])
      exact ⟨X, hof.symm ▸ hf, hof⟩
  rw [← himg, Finset.card_image_of_injective _ List.ofFn_injective]

/-- Under the uniform probability measure on `Fin n → Fin k` (`1 ≤ k`), the probability that the
avoidance automaton reaches state `η` after `n` steps equals `(P_{v,k}^n)(ξ_0, η)`. -/
theorem uniformWordStateProb_eq_pow_transition {v : List α} {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (η : PatternState v k) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin k))).real
        {X : Fin n → Fin k | runAvoidanceAutomaton v k (List.ofFn X) = η} =
      (automatonTransitionMatrix v k ^ n) (emptyState v k) η := by
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hnum : ∀ (dec : DecidablePred (fun X : Fin n → Fin k ↦
      X ∈ {Y : Fin n → Fin k | runAvoidanceAutomaton v k (List.ofFn Y) = η})),
      (@Finset.filter _ _ dec Finset.univ).card =
        (automatonCountMatrix v k ^ n) (emptyState v k) η := fun dec ↦ by
    rw [← card_filter_ofFn_eq_state v k n η]
    congr 1; ext X; simp
  have hden : (Finset.univ : Finset (Fin n → Fin k)).card = k ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hnum, hden, Nat.cast_pow, pow_automatonTransitionMatrix_apply hk n]

/-- Under the uniform probability measure on `Fin (n + 1) → Fin k` (`1 ≤ k`), the joint
probability that the automaton visits `ξ` after `n` steps and transitions to `η` on step `n + 1`
equals `(P_{v,k}^n)(ξ_0, ξ) * P_{v,k}(ξ, η)`. -/
theorem uniformWordStepProb_eq_mul_transition {v : List α} {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (ξ η : PatternState v k) :
    (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset (Fin (n + 1) → Fin k))).real
        {X : Fin (n + 1) → Fin k |
          runAvoidanceAutomaton v k (List.ofFn (Fin.init X)) = ξ ∧
            runAvoidanceAutomaton v k (List.ofFn X) = η} =
      (automatonTransitionMatrix v k ^ n) (emptyState v k) ξ *
        automatonTransitionMatrix v k ξ η := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkn : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n hk0
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hstep_iff : ∀ X : Fin (n + 1) → Fin k,
      (runAvoidanceAutomaton v k (List.ofFn (Fin.init X)) = ξ ∧
        runAvoidanceAutomaton v k (List.ofFn X) = η) ↔
      (runAvoidanceAutomaton v k (List.ofFn (Fin.init X)) = ξ ∧
        patternStep v k ξ (X (Fin.last n)) = η) := fun X ↦ by
    have hof : List.ofFn X = List.ofFn (Fin.init X) ++ [X (Fin.last n)] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    rw [hof, runAvoidanceAutomaton_snoc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩
  let S₁ : Finset (Fin n → Fin k) :=
    Finset.univ.filter fun Y : Fin n → Fin k ↦ runAvoidanceAutomaton v k (List.ofFn Y) = ξ
  let S₂ : Finset (Fin k) :=
    Finset.univ.filter fun a : Fin k ↦ patternStep v k ξ a = η
  let f : (Fin n → Fin k) × Fin k → (Fin (n + 1) → Fin k) := fun p ↦ Fin.snoc p.1 p.2
  have hinj : Function.Injective f := fun p q hpq ↦ Prod.ext
    (funext fun i ↦ by simpa [f, Fin.init_snoc] using congrFun (congrArg Fin.init hpq) i)
    (by simpa [f, Fin.snoc_last] using congrArg (fun X : Fin (n + 1) → Fin k ↦ X (Fin.last n)) hpq)
  have hnum : ∀ (dec : DecidablePred (fun X : Fin (n + 1) → Fin k ↦
      X ∈ {Y : Fin (n + 1) → Fin k |
        runAvoidanceAutomaton v k (List.ofFn (Fin.init Y)) = ξ ∧
          runAvoidanceAutomaton v k (List.ofFn Y) = η})),
      (@Finset.filter _ _ dec Finset.univ).card =
        (automatonCountMatrix v k ^ n) (emptyState v k) ξ * automatonCountMatrix v k ξ η := by
    intro dec
    have himg : (S₁ ×ˢ S₂).image f = @Finset.filter _ _ dec Finset.univ := by
      ext X
      simp only [Finset.mem_image, Finset.mem_product, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.exists, f]
      change (∃ a b, (runAvoidanceAutomaton v k (List.ofFn a) = ξ ∧ patternStep v k ξ b = η) ∧
          Fin.snoc a b = X) ↔
        (runAvoidanceAutomaton v k (List.ofFn (Fin.init X)) = ξ ∧
          runAvoidanceAutomaton v k (List.ofFn X) = η)
      rw [hstep_iff]
      constructor
      · rintro ⟨Y, a, ⟨hY, ha⟩, rfl⟩
        simpa [Fin.init_snoc, Fin.snoc_last] using ⟨hY, ha⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Fin.init X, X (Fin.last n), ⟨h1, h2⟩, Fin.snoc_init_self X⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product,
      card_filter_ofFn_eq_state v k n ξ, automatonCountMatrix_apply]
  have hden : (Finset.univ : Finset (Fin (n + 1) → Fin k)).card = k ^ (n + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hnum, hden, Nat.cast_mul, Nat.cast_pow, pow_succ', pow_automatonTransitionMatrix_apply hk n,
    automatonTransitionMatrix_apply]
  field_simp [hk0, hkn]

private lemma card_filter_ofFn_avoidStates (v : List α) (k n : ℕ) :
    (Finset.univ.filter fun X : Fin n → Fin k ↦
        runAvoidanceAutomaton v k (List.ofFn X) ∈ avoidStates v k).card =
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card := by
  have himg : (Finset.univ.filter fun X : Fin n → Fin k ↦
        runAvoidanceAutomaton v k (List.ofFn X) ∈ avoidStates v k).image List.ofFn =
      exactOccWords v 0 (Finset.univ : Finset (Fin k)) n := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_exactOccWords,
      mem_wordsOn, ← avoidsWordPattern_def,
      avoidsWordPattern_iff_runAvoidanceAutomaton_mem_avoidStates]
    refine ⟨fun ⟨X, hX, h⟩ ↦ ⟨⟨h ▸ List.length_ofFn, fun _ _ ↦ trivial⟩, h ▸ hX⟩,
      fun ⟨⟨hw, _⟩, hav⟩ ↦ ?_⟩
    have hof : List.ofFn (fun i : Fin n ↦ w.get (i.cast hw.symm)) = w :=
      List.ext_getElem (by simp [hw]) fun j _ _ ↦ by simp [List.get_eq_getElem]
    exact ⟨fun i ↦ w.get (i.cast hw.symm), hof.symm ▸ hav, hof⟩
  rw [← himg, Finset.card_image_of_injective _ List.ofFn_injective]

/-- Under the uniform probability measure on `Fin n → Fin k` (`1 ≤ k`), the probability that the
avoidance automaton remains in `avoidStates v k` after `n` steps equals the `n`-step row sum of
`automatonTransitionMatrix v k` over `avoidStates v k`. -/
theorem uniformWordAvoidProb_eq_sum_pow_transition {v : List α} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin k))).real
        {X : Fin n → Fin k | runAvoidanceAutomaton v k (List.ofFn X) ∈ avoidStates v k} =
      ∑ η ∈ avoidStates v k, (automatonTransitionMatrix v k ^ n) (emptyState v k) η := by
  have hkn : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.uniformOfFinset_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hnum : ∀ (dec : DecidablePred (fun X : Fin n → Fin k ↦
      X ∈ {Y : Fin n → Fin k |
        runAvoidanceAutomaton v k (List.ofFn Y) ∈ avoidStates v k})),
      (@Finset.filter _ _ dec Finset.univ).card =
        (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card := fun dec ↦ by
    rw [← card_filter_ofFn_avoidStates v k n]
    congr 1; ext X; simp
  have hden : (Finset.univ : Finset (Fin n → Fin k)).card = k ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hnum, hden, Nat.cast_pow, card_exactOccWords_zero_eq_pow_mul_sum_transition hk n,
    mul_div_cancel_left₀ _ hkn]

/-- Restriction of the automaton count matrix to `avoidStates v k`, cast into a semiring `R`.
-/
noncomputable def avoidSubmatrix (R : Type*) [Semiring R] (v : List α) (k : ℕ) :
    Matrix ↥(avoidStates v k) ↥(avoidStates v k) R :=
  Matrix.of fun ξ η ↦ (automatonCountMatrix v k ξ.1 η.1 : R)

/-- Definitional unfolding of `avoidSubmatrix`. -/
theorem avoidSubmatrix_def (R : Type*) [Semiring R] (v : List α) (k : ℕ) :
    avoidSubmatrix R v k = Matrix.of fun ξ η ↦ (automatonCountMatrix v k ξ.1 η.1 : R) := rfl

@[simp, grind =]
theorem avoidSubmatrix_apply (R : Type*) [Semiring R] (v : List α) (k : ℕ)
    (ξ η : ↥(avoidStates v k)) :
    avoidSubmatrix R v k ξ η = (automatonCountMatrix v k ξ.1 η.1 : R) := rfl

private lemma pow_automatonCountMatrix_eq_zero_of_hit {v : List α} {k : ℕ}
    {ξ η : PatternState v k} (hξ : ξ ∈ hitStates v k) (hη : η ∈ avoidStates v k) (n : ℕ) :
    (automatonCountMatrix v k ^ n) ξ η = 0 := by
  rw [pow_automatonCountMatrix_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hfold
  have hfold_hit : ∀ (u : List (Fin k)) (ζ : PatternState v k),
      ζ ∈ hitStates v k → u.foldl (patternStep v k) ζ ∈ hitStates v k := fun u ↦ by
    induction u with
    | nil => intro ζ hζ; exact hζ
    | cons a u ih => intro ζ hζ; exact ih _ (patternStep_mem_hitStates hζ a)
  obtain ⟨u, hu⟩ := (mem_hitStates.mp (hfold ▸ hfold_hit w ξ hξ)).2
  exact (mem_avoidStates.mp hη).2 u hu

/-- Matrix powers of `avoidSubmatrix R v k` match the cast powers of `automatonCountMatrix` on
`avoidStates v k` because `hitStates v k` is absorbing. -/
theorem pow_avoidSubmatrix_apply (R : Type*) [Semiring R] (v : List α) (k n : ℕ)
    [DecidableEq ↥(avoidStates v k)] (ξ η : ↥(avoidStates v k)) :
    (avoidSubmatrix R v k ^ n) ξ η = ((automatonCountMatrix v k ^ n) ξ.1 η.1 : R) := by
  induction n generalizing ξ with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases h : ξ = η
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun heq ↦ h (Subtype.ext heq))]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    simp_rw [ih, Nat.cast_mul, avoidSubmatrix, Matrix.of_apply]
    rw [Finset.sum_coe_sort (avoidStates v k)
      (fun ζ ↦ (automatonCountMatrix v k ξ.1 ζ : R) *
        ((automatonCountMatrix v k ^ n) ζ η.1 : R))]
    refine Finset.sum_subset (Finset.subset_univ _) fun ζ _ hζ ↦ ?_
    by_cases hreach : ζ ∈ reachableStates v k
    · have hhit : ζ ∈ hitStates v k := by
        rw [mem_avoidStates] at hζ; push Not at hζ
        exact mem_hitStates.mpr ⟨hreach, hζ hreach⟩
      rw [pow_automatonCountMatrix_eq_zero_of_hit hhit η.2 n, Nat.cast_zero, mul_zero]
    · have hzero : automatonCountMatrix v k ξ.1 ζ = 0 := by
        rw [automatonCountMatrix_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ ha
        exact hreach (ha ▸ patternStep_mem_reachableStates (mem_avoidStates.mp ξ.2).1 a)
      rw [hzero, Nat.cast_zero, zero_mul]

/-- `avoidSubmatrix R v k` is upper-triangular with respect to the state linear order. -/
theorem avoidSubmatrix_isUpperTriangular (R : Type*) [Semiring R] (v : List α) (k : ℕ) :
    (avoidSubmatrix R v k).IsUpperTriangular := by
  intro ξ η hlt
  have hlt' : η.1 < ξ.1 := hlt
  change (automatonCountMatrix v k ξ.1 η.1 : R) = 0
  rw [automatonCountMatrix_isUpperTriangular v k hlt', Nat.cast_zero]

end AutomatonMatrices

section AvoidanceBounds

variable {α : Type*} [LinearOrder α]

/-- Lower bound on `v`-avoiding length-`n` words over `Fin k`: every word using only the first
`v.toFinset.card - 1` letters avoids `v`. -/
theorem pow_sub_one_le_card_exactOccWords_zero {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) (n : ℕ) :
    (v.toFinset.card - 1) ^ n ≤
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card := by
  have hd : 1 ≤ v.toFinset.card := one_le_toFinset_card_of_ne_nil hv
  let A : Finset (Fin k) := Finset.Iio ⟨v.toFinset.card - 1, by omega⟩
  have hA_card : A.card = v.toFinset.card - 1 := by simp [A, Fin.card_Iio]
  have hsub : wordsOn A n ⊆ exactOccWords v 0 (Finset.univ : Finset (Fin k)) n := by
    intro w hw
    obtain ⟨hlen, hmem⟩ := mem_wordsOn.mp hw
    rw [mem_exactOccWords, mem_wordsOn, ← avoidsWordPattern_def]
    refine ⟨⟨hlen, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    by_contra hnot
    obtain ⟨u, hu_sub⟩ := not_avoidsWordPattern_iff_exists_instance_sublist.mp hnot
    have hle := Finset.card_le_card (fun x hx ↦ hmem x (hu_sub.mem (List.mem_toFinset.mp hx)))
    have := card_toFinset_of_mem_patternInstances u.2; omega
  calc
    (v.toFinset.card - 1) ^ n = A.card ^ n := by rw [hA_card]
    _ = (wordsOn A n).card := (card_wordsOn A n).symm
    _ ≤ (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card := Finset.card_le_card hsub

/-- Unconditional natural-number lower and truncated-binomial upper bounds on `v`-avoiding words of
length `n` over `Fin k` for every nonempty `v`, `v.toFinset.card ≤ k`, and every `n : ℕ`. -/
theorem card_exactOccWords_zero_bounds_nat {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) (n : ℕ) :
    (v.toFinset.card - 1) ^ n ≤
        (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card ∧
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card ≤
        Matrix.triangularBinomBound ℕ ((v.length - 1) * k.choose v.toFinset.card) n
          (v.toFinset.card - 1) (k - v.toFinset.card + 1) ∧
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card ≤
        Matrix.triangularBinomBound ℕ (v.length * k.choose v.toFinset.card) n
          (v.toFinset.card - 1) (k - v.toFinset.card + 1) := by
  have hd : 1 ≤ v.toFinset.card := one_le_toFinset_card_of_ne_nil hv
  let M : Matrix ↥(avoidStates v k) ↥(avoidStates v k) ℤ := avoidSubmatrix ℤ v k
  let h0 : ℕ := (v.length - 1) * k.choose v.toFinset.card
  let ht : ↥(avoidStates v k) → ℕ := fun ξ ↦ h0 - ξ.1.stateWeight
  let ρ : ℤ := ((v.toFinset.card - 1 : ℕ) : ℤ)
  let τ : ℤ := (k : ℤ)
  have hrow : ∀ ξ ∈ (Finset.univ : Finset ↥(avoidStates v k)), ∑ η ∈ Finset.univ, M ξ η ≤ τ := by
    intro ξ _
    have hsum : ∑ η : ↥(avoidStates v k), automatonCountMatrix v k ξ.1 η.1 ≤ k := by
      rw [Finset.sum_coe_sort (avoidStates v k) (fun η ↦ automatonCountMatrix v k ξ.1 η)]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)).trans_eq
        (automatonCountMatrix_row_sum v k ξ.1)
    simpa [M, avoidSubmatrix, τ] using (Nat.cast_le (α := ℤ)).mpr hsum
  have hht : ∀ ξ ∈ (Finset.univ : Finset ↥(avoidStates v k)),
      ∀ η ∈ (Finset.univ : Finset ↥(avoidStates v k)),
      ξ ≠ η → M ξ η ≠ 0 → ht η < ht ξ := by
    intro ξ _ η _ hne hM
    have hne_val : η.1 ≠ ξ.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    have hM_nat : automatonCountMatrix v k ξ.1 η.1 ≠ 0 := fun h0' ↦
      hM (by change (automatonCountMatrix v k ξ.1 η.1 : ℤ) = 0; rw [h0', Nat.cast_zero])
    have hstep : PatternStepRel v k ξ.1 η.1 := by
      by_contra hnot
      rw [automatonCountMatrix_apply_eq_ite] at hM_nat; simp [hnot, hne_val] at hM_nat
    have := stateWeight_lt_of_patternStepRel hstep
    have := stateWeight_le_of_mem_avoidStates η.2
    dsimp only [ht, h0]; omega
  let ξ₀ : ↥(avoidStates v k) := ⟨emptyState v k, emptyState_mem_avoidStates hv k⟩
  have hdom := Matrix.sum_pow_apply_le_triangularBinomBound (Q := M) (S := Finset.univ)
    (ht := ht) (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega) : ρ ≤ τ)
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ξ _ ↦ Nat.cast_le.mpr (automatonCountMatrix_diag_le hdk ξ.2)) hrow
    (fun _ hi _ _ ↦ False.elim (hi (Finset.mem_univ _))) hht n (Finset.mem_univ ξ₀)
  have hlhs : ∑ η ∈ (Finset.univ : Finset ↥(avoidStates v k)), (M ^ n) ξ₀ η =
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℤ) := by
    rw [card_exactOccWords_zero_eq_sum_pow_countMatrix, Nat.cast_sum,
      ← Finset.sum_coe_sort (avoidStates v k)]
    exact Finset.sum_congr rfl fun η _ ↦ pow_avoidSubmatrix_apply ℤ v k n ξ₀ η
  have hsub : τ - ρ = ((k - v.toFinset.card + 1 : ℕ) : ℤ) := by dsimp only [τ, ρ]; omega
  have hrhs : Matrix.triangularBinomBound ℤ h0 n ρ ((k - v.toFinset.card + 1 : ℕ) : ℤ) =
      ((Matrix.triangularBinomBound ℕ h0 n (v.toFinset.card - 1)
        (k - v.toFinset.card + 1) : ℕ) : ℤ) := by
    simp [Matrix.triangularBinomBound_def, ρ]
  rw [hlhs, show ht ξ₀ = h0 by simp [ht, ξ₀], hsub, hrhs] at hdom
  have hub1 : (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card ≤
      Matrix.triangularBinomBound ℕ h0 n (v.toFinset.card - 1) (k - v.toFinset.card + 1) :=
    Int.ofNat_le.mp hdom
  exact ⟨pow_sub_one_le_card_exactOccWords_zero hv hdk n, hub1, hub1.trans
    (Matrix.triangularBinomBound_mono_height (Nat.zero_le _) (Nat.zero_le _)
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) n)⟩

/-- Under the uniform probability measure on `Fin n → Fin k`, the probability that the avoidance
automaton stays in `avoidStates v k` is bounded above by the truncated binomial majorant of
height `v.length * k.choose v.toFinset.card`. -/
theorem uniformWordAvoidProb_le_triangularBinomBound {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) (n : ℕ) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin k))).real
        {X : Fin n → Fin k | runAvoidanceAutomaton v k (List.ofFn X) ∈ avoidStates v k} ≤
      Matrix.triangularBinomBound ℝ (v.length * k.choose v.toFinset.card) n
        (((v.toFinset.card - 1 : ℕ) : ℝ) / (k : ℝ))
        (((k - v.toFinset.card + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have hk : 1 ≤ k := (one_le_toFinset_card_of_ne_nil hv).trans hdk
  have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  rw [uniformWordAvoidProb_eq_sum_pow_transition hk n,
    show ∑ η ∈ avoidStates v k, (automatonTransitionMatrix v k ^ n) (emptyState v k) η =
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) / (k : ℝ) ^ n by
      rw [card_exactOccWords_zero_eq_pow_mul_sum_transition hk n,
        mul_div_cancel_left₀ _ hkn_pos.ne']]
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_exactOccWords_zero_bounds_nat hv hdk n).2.2) hkn_pos.le).trans_eq ?_
  rw [Matrix.triangularBinomBound_def, Matrix.triangularBinomBound_def, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmn : m ≤ n
  · have hsp : (k : ℝ) ^ n = (k : ℝ) ^ m * (k : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    push_cast; rw [hsp, div_pow, div_pow]; ring
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hmn)]

/-- For a constant-letter pattern (`v ≠ []`, `v.toFinset.card = 1`), no length-`n` word over
`Fin k` (`1 ≤ k`) avoids `v` once `n > (v.length - 1) * k`. -/
theorem card_exactOccWords_zero_eq_zero_of_toFinset_card_eq_one {v : List α} (hv : v ≠ [])
    {k : ℕ} (hd1 : v.toFinset.card = 1) (hk : 1 ≤ k) {n : ℕ} (hn : (v.length - 1) * k < n) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card = 0 := by
  have hub := (card_exactOccWords_zero_bounds_nat hv (hd1 ▸ hk) n).2.1
  rw [hd1, Nat.choose_one_right, Nat.sub_self, Matrix.triangularBinomBound_def] at hub
  simp only [Nat.cast_id] at hub
  have hzero : ∑ m ∈ Finset.range ((v.length - 1) * k + 1),
      n.choose m * (k - 1 + 1) ^ m * 0 ^ (n - m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [zero_pow (by omega), mul_zero]
  rw [hzero] at hub; exact Nat.eq_zero_of_le_zero hub

/-- Divided real-valued bounds on `v`-avoiding length-`n` words over `Fin k` for `2 ≤ d ≤ k` and
`v.length * k.choose d ≤ n`. -/
theorem card_exactOccWords_zero_bounds_real {v : List α} {k : ℕ}
    (hd : 2 ≤ v.toFinset.card) (hdk : v.toFinset.card ≤ k) {n : ℕ}
    (hn : v.length * k.choose v.toFinset.card ≤ n) :
    ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n ≤
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ∧
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
        ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n *
          ∑ i ∈ Finset.range (v.length * k.choose v.toFinset.card + 1),
            (n.choose i : ℝ) *
              (((k - v.toFinset.card + 1 : ℕ) : ℝ) / ((v.toFinset.card - 1 : ℕ) : ℝ)) ^ i := by
  have hv : v ≠ [] := by rintro rfl; simp at hd
  obtain ⟨hlb, _, hub⟩ := card_exactOccWords_zero_bounds_nat hv hdk n
  refine ⟨by exact_mod_cast hlb, ?_⟩
  refine ((Nat.cast_le (α := ℝ)).mpr hub).trans_eq ?_
  rw [Matrix.triangularBinomBound_def, Nat.cast_sum, Finset.mul_sum]
  have hd1_ne : ((v.toFinset.card - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn
  have hpow : ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n =
      ((v.toFinset.card - 1 : ℕ) : ℝ) ^ (n - i) * ((v.toFinset.card - 1 : ℕ) : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  push_cast; rw [hpow, div_pow]; field_simp [hd1_ne]

/-- Non-divided real-valued bounds on `v`-avoiding length-`n` words over `Fin k` for all nonempty
`v` (`d = v.toFinset.card ≥ 1`), `d ≤ k`, and every `n : ℕ` (pre-division form of
`main.tex:509`). -/
theorem card_exactOccWords_zero_bounds_real_nondiv {v : List α} (hv : v ≠ []) {k : ℕ}
    (hdk : v.toFinset.card ≤ k) (n : ℕ) :
    ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n ≤
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ∧
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
        Matrix.triangularBinomBound ℝ (v.length * k.choose v.toFinset.card) n
          ((v.toFinset.card - 1 : ℕ) : ℝ) ((k - v.toFinset.card + 1 : ℕ) : ℝ) := by
  obtain ⟨hlb, _, hub⟩ := card_exactOccWords_zero_bounds_nat hv hdk n
  refine ⟨by exact_mod_cast hlb, ?_⟩
  refine ((Nat.cast_le (α := ℝ)).mpr hub).trans_eq ?_
  rw [Matrix.triangularBinomBound_def, Matrix.triangularBinomBound_def]
  push_cast
  rfl

/-- Exact-hypothesis Theorem 1.1(a): real-valued two-sided bounds on the number of `v`-avoiding
length-`n` words over `Fin k` for `2 ≤ v.length`, `2 ≤ d = v.toFinset.card < k`, and
`n > v.length * k.choose d`. -/
theorem card_exactOccWords_zero_bounds_real_of_lt {v : List α} (hv : 2 ≤ v.length) {k : ℕ}
    (hd : 2 ≤ v.toFinset.card) (hdk : v.toFinset.card < k) {n : ℕ}
    (hn : v.length * k.choose v.toFinset.card < n) :
    ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n ≤
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ∧
      ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℝ) ≤
        ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n *
          ∑ i ∈ Finset.range (v.length * k.choose v.toFinset.card + 1),
            (n.choose i : ℝ) *
              (((k - v.toFinset.card + 1 : ℕ) : ℝ) / ((v.toFinset.card - 1 : ℕ) : ℝ)) ^ i := by
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le (by decide) hv)
  obtain ⟨hlb, hub⟩ := card_exactOccWords_zero_bounds_real_nondiv hv_ne hdk.le n
  refine ⟨hlb, hub.trans_eq ?_⟩
  rw [Matrix.triangularBinomBound_def, Finset.mul_sum]
  have hd1_ne : ((v.toFinset.card - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn.le
  have hpow : ((v.toFinset.card - 1 : ℕ) : ℝ) ^ n =
      ((v.toFinset.card - 1 : ℕ) : ℝ) ^ (n - i) * ((v.toFinset.card - 1 : ℕ) : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  rw [hpow, div_pow]; field_simp [hd1_ne]

end AvoidanceBounds

end Papers.arxiv_2102_00443
