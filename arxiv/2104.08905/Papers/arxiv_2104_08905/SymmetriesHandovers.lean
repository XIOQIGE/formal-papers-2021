module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08905.Symmetries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Handover Swaps, Reduction, and Continuous-Time Trajectory Invariance

This module formalizes the reduction theory for optimal `(n, k)`-schemes (`Theorem 3.18` and
`Remark 3.19`) of *The Biker-Hiker Problem* (`arXiv:2104.08905`), building on
`Papers.«arxiv-2104.08905».Symmetries`:

1. **Handover swaps (`Theorem 3.18`)**: the handover swap operator `handoverSwap` preserves
   `IsBinaryMatrix`, `IsKUniform`, and `IsOptimalKMatrix` on equal-prefix pairs
   `(i₁ ∈ partSet10, i₂ ∈ partSet01)` while strictly decreasing `excessHandovers` and
   `totalRides` by `1`.
2. **Continuous-time trajectory invariance (`Theorem 3.18`)**: predicates `isCyclingAt` and
   `isWalkingAt` and multiset snapshots `allPositions`, `cyclingPositions`, and
   `walkingPositions`; `handoverSwap` preserves `travellerPos`, `isCyclingAt`, and `isWalkingAt`
   up to a time-dependent traveller permutation (`handoverSwap_travellerPos_perm`), hence leaves
   all three multisets invariant at every time `t`. Strong induction yields
   `exists_reduced_of_isOptimalKMatrix`.
3. **Strict handover inequalities and counterexample (`Remark 3.19`)**:
   `isReduced_iff_forall_optimalAssignment_strict`, `unstalledArrival_lt_of_isReduced`, and the
   explicit `4 × 4` counterexample `exampleRemark3_19` showing that the existence of a strictly
   non-stalling assignment collection does not imply `IsReduced`.

## Main declarations

- `handoverSwap`, `isKUniform_handoverSwap`, `isOptimalKMatrix_handoverSwap`,
  `handoverSwap_excessHandovers`, `handoverSwap_totalRides`
- `isCyclingAt`, `isWalkingAt`, `allPositions`, `cyclingPositions`, `walkingPositions`
- `handoverSwap_travellerPos_le`, `handoverSwap_travellerPos_ge`,
  `handoverSwap_travellerPos_stage`, `handoverSwap_travellerPos_perm`,
  `handoverSwap_travellerPos_multiset`, `handoverSwap_cyclingPositions`,
  `handoverSwap_walkingPositions`, `exists_reduced_of_isOptimalKMatrix`
- `isReduced_iff_forall_optimalAssignment_strict`, `unstalledArrival_lt_of_isReduced`,
  `exampleRemark3_19`, `exampleRemark3_19_exists_strict_optimalAssignment`

## Source correspondence

- `main.tex`:
  - Theorem 3.18 -> `handoverSwap`, `isKUniform_handoverSwap`, `isOptimalKMatrix_handoverSwap`,
    `handoverSwap_excessHandovers`, `handoverSwap_totalRides`,
    `handoverSwap_travellerPos_multiset`, `handoverSwap_cyclingPositions`,
    `handoverSwap_walkingPositions`, `exists_reduced_of_isOptimalKMatrix`
  - Remark 3.19 -> `isReduced_iff_forall_optimalAssignment_strict`, `exampleRemark3_19`,
    `exampleRemark3_19_exists_strict_optimalAssignment`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_08905

/-! ### Handover swaps, reduction, and continuous-time trajectory invariance -/

/-- Swap the continuations of rows `i₁` and `i₂` strictly after column `j` (`l > j`), leaving
columns `l ≤ j` and all other rows unchanged. -/
def handoverSwap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (i₁ i₂ : Fin n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i l ↦ if l ≤ j then M i l else M (Equiv.swap i₁ i₂ i) l

/-- Definitional equation for `handoverSwap`. -/
theorem handoverSwap_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j i₁ i₂ : Fin n) :
    handoverSwap M j i₁ i₂ =
      Matrix.of fun i l ↦ if l ≤ j then M i l else M (Equiv.swap i₁ i₂ i) l := rfl

/-- Entrywise evaluation of `handoverSwap`. -/
@[simp]
theorem handoverSwap_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (j i₁ i₂ i l : Fin n) :
    handoverSwap M j i₁ i₂ i l = if l ≤ j then M i l else M (Equiv.swap i₁ i₂ i) l := rfl

/-- On columns `l ≤ j`, `handoverSwap M j i₁ i₂` agrees with `M`. -/
theorem handoverSwap_apply_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {j l : Fin n}
    (hl : l ≤ j) (i₁ i₂ i : Fin n) :
    handoverSwap M j i₁ i₂ i l = M i l := by simp [hl]

/-- On columns `j < l`, `handoverSwap M j i₁ i₂` permutes rows `i₁` and `i₂`. -/
theorem handoverSwap_apply_gt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {j l : Fin n}
    (hl : j < l) (i₁ i₂ i : Fin n) :
    handoverSwap M j i₁ i₂ i l = M (Equiv.swap i₁ i₂ i) l := by simp [not_le.mpr hl]

/-- `handoverSwap` preserves the binary-matrix property. -/
theorem IsBinaryMatrix.handoverSwap {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) (j i₁ i₂ : Fin n) :
    IsBinaryMatrix (handoverSwap M j i₁ i₂) := fun i l ↦ by
  dsimp [handoverSwap]; split_ifs
  · exact hbin i l
  · exact hbin (Equiv.swap i₁ i₂ i) l

/-- If `partialRowSum M i₁ j = partialRowSum M i₂ j`, `handoverSwap M j i₁ i₂` preserves
`k`-uniformity. -/
theorem isKUniform_handoverSwap {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsKUniform k M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) :
    IsKUniform k (handoverSwap M j i₁ i₂) := by
  refine ⟨hM.1.handoverSwap j i₁ i₂, fun i ↦ ?_, fun l ↦ ?_⟩
  · have hsplit : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n),
        ∑ l : Fin n, A x l = partialRowSum A x j + ∑ l ∈ (Finset.Iic j)ᶜ, A x l :=
      fun A x ↦ by rw [partialRowSum_def, Finset.sum_add_sum_compl]
    have hp1 : partialRowSum (handoverSwap M j i₁ i₂) i j = partialRowSum M i j :=
      Finset.sum_congr rfl fun l hl ↦
        handoverSwap_apply_le M (Finset.mem_Iic.mp hl) i₁ i₂ i
    have hp2 : ∑ l ∈ (Finset.Iic j)ᶜ, handoverSwap M j i₁ i₂ i l =
        ∑ l ∈ (Finset.Iic j)ᶜ, M (Equiv.swap i₁ i₂ i) l :=
      Finset.sum_congr rfl fun l hl ↦ by
        simp only [Finset.mem_compl, Finset.mem_Iic, not_le] at hl
        exact handoverSwap_apply_gt M hl i₁ i₂ i
    have hpeq : partialRowSum M i j = partialRowSum M (Equiv.swap i₁ i₂ i) j := by
      by_cases hi1 : i = i₁
      · subst hi1; simpa using hsum
      · by_cases hi2 : i = i₂
        · subst hi2; simpa using hsum.symm
        · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    rw [hsplit _ i, hp1, hp2, hpeq, ← hsplit M _, hM.rowSum]
  · by_cases hl : l ≤ j
    · simp only [handoverSwap_apply_le M hl i₁ i₂, hM.colSum l]
    · simp only [handoverSwap_apply_gt M (not_le.mp hl) i₁ i₂]
      exact (Equiv.sum_comp (Equiv.swap i₁ i₂) (fun i ↦ M i l)).trans (hM.colSum l)

/-- Partial row sums of `handoverSwap M j i₁ i₂` agree with `M` for columns `l ≤ j`. -/
theorem partialRowSum_handoverSwap_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {j l : Fin n} (hl : l ≤ j) (i₁ i₂ i : Fin n) :
    partialRowSum (handoverSwap M j i₁ i₂) i l = partialRowSum M i l :=
  Finset.sum_congr rfl fun _r hr ↦
    handoverSwap_apply_le M (le_trans (Finset.mem_Iic.mp hr) hl) i₁ i₂ i

/-- When `partialRowSum M i₁ j = partialRowSum M i₂ j`, partial row sums of
`handoverSwap M j i₁ i₂` for `j < l` equal those of row `Equiv.swap i₁ i₂ i` in `M`. -/
theorem partialRowSum_handoverSwap_gt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {j l : Fin n} (hl : j < l) {i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (i : Fin n) :
    partialRowSum (handoverSwap M j i₁ i₂) i l =
      partialRowSum M (Equiv.swap i₁ i₂ i) l := by
  have hsplit : ∀ A : Matrix (Fin n) (Fin n) ℤ, ∀ x : Fin n,
      partialRowSum A x l = partialRowSum A x j + ∑ r ∈ Finset.Ioc j l, A x r := fun A x ↦ by
    have hunion : Finset.Iic j ∪ Finset.Ioc j l = Finset.Iic l := by
      ext r; simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun hr ↦ le_trans hr hl.le) And.right,
        fun hr ↦ (le_or_gt r j).elim Or.inl fun hlt ↦ Or.inr ⟨hlt, hr⟩⟩
    have hdisj : Disjoint (Finset.Iic j) (Finset.Ioc j l) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; exact not_lt_of_ge h1 h2.1
    rw [partialRowSum_def, partialRowSum_def, ← hunion, Finset.sum_union hdisj]
  have hpeq : partialRowSum (handoverSwap M j i₁ i₂) i j =
      partialRowSum M (Equiv.swap i₁ i₂ i) j := by
    rw [partialRowSum_handoverSwap_le M le_rfl i₁ i₂ i]
    by_cases hi1 : i = i₁
    · subst hi1; simpa using hsum
    · by_cases hi2 : i = i₂
      · subst hi2; simpa using hsum.symm
      · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have htail : ∑ r ∈ Finset.Ioc j l, handoverSwap M j i₁ i₂ i r =
      ∑ r ∈ Finset.Ioc j l, M (Equiv.swap i₁ i₂ i) r :=
    Finset.sum_congr rfl fun r hr ↦
      handoverSwap_apply_gt M (Finset.mem_Ioc.mp hr).1 i₁ i₂ i
  rw [hsplit (handoverSwap M j i₁ i₂) i, hsplit M (Equiv.swap i₁ i₂ i), hpeq, htail]

private theorem partSet10_handoverSwap_eq_erase {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 M j hj) (hi₂ : i₂ ∈ partSet01 M j hj) :
    partSet10 (handoverSwap M j i₁ i₂) j hj = (partSet10 M j hj).erase i₁ := by
  have hne : i₁ ≠ i₂ := fun h ↦ Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj)
    hi₁ (h ▸ hi₂)
  have hi₂m := (mem_partSet01 M j hj i₂).mp hi₂
  ext i
  simp only [Finset.mem_erase, ne_eq, mem_partSet10, handoverSwap_apply_le M le_rfl,
    handoverSwap_apply_gt M (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self _)]
  by_cases h1 : i = i₁
  · subst h1; simp [hi₂m.2]
  · by_cases h2 : i = i₂
    · subst h2; simp [hne.symm, hi₂m.1]
    · simp [h1, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem partSet01_handoverSwap_eq_erase {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 M j hj) (hi₂ : i₂ ∈ partSet01 M j hj) :
    partSet01 (handoverSwap M j i₁ i₂) j hj = (partSet01 M j hj).erase i₂ := by
  have hne : i₁ ≠ i₂ := fun h ↦ Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj)
    hi₁ (h ▸ hi₂)
  have hi₁m := (mem_partSet10 M j hj i₁).mp hi₁
  ext i
  simp only [Finset.mem_erase, ne_eq, mem_partSet01, handoverSwap_apply_le M le_rfl,
    handoverSwap_apply_gt M (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self _)]
  by_cases h2 : i = i₂
  · subst h2; simp [hi₁m.2]
  · by_cases h1 : i = i₁
    · subst h1; simp [hne, hi₁m.1]
    · simp [h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem card_filter_handoverSwap_gt_bij {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j l : Fin n} (hl : l.val + 1 < n) (hgt : j < l) {i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j)
    (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun i : Fin n ↦
        handoverSwap M j i₁ i₂ i l = a ∧ handoverSwap M j i₁ i₂ i ⟨l.val + 1, hl⟩ = b).filter
        fun i ↦ P (partialRowSum (handoverSwap M j i₁ i₂) i l)).card =
      ((Finset.univ.filter fun i : Fin n ↦ M i l = a ∧ M i ⟨l.val + 1, hl⟩ = b).filter
        fun i ↦ P (partialRowSum M i l)).card := by
  have hls : j < ⟨l.val + 1, hl⟩ := lt_trans hgt (Nat.lt_succ_self _)
  let e := Equiv.swap i₁ i₂
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [handoverSwap_apply_gt M hgt, handoverSwap_apply_gt M hls,
      partialRowSum_handoverSwap_gt M hgt hsum] at hi
    exact hi
  · intro i hi
    refine ⟨e.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [handoverSwap_apply_gt M hgt, handoverSwap_apply_gt M hls,
      partialRowSum_handoverSwap_gt M hgt hsum]
    simpa [e] using hi

private theorem card_filter_partSet01_handoverSwap_gt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j l : Fin n} (hl : l.val + 1 < n) (hgt : j < l) {i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (P : ℤ → Prop) [DecidablePred P] :
    ((partSet01 (handoverSwap M j i₁ i₂) l hl).filter fun i ↦
        P (partialRowSum (handoverSwap M j i₁ i₂) i l)).card =
      ((partSet01 M l hl).filter fun i ↦ P (partialRowSum M i l)).card := by
  have h1 : partSet01 (handoverSwap M j i₁ i₂) l hl =
      Finset.univ.filter fun i : Fin n ↦
        handoverSwap M j i₁ i₂ i l = 0 ∧ handoverSwap M j i₁ i₂ i ⟨l.val + 1, hl⟩ = 1 := by
    ext i; simp only [mem_partSet01, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : partSet01 M l hl =
      Finset.univ.filter fun i : Fin n ↦ M i l = 0 ∧ M i ⟨l.val + 1, hl⟩ = 1 := by
    ext i; simp only [mem_partSet01, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2]
  exact card_filter_handoverSwap_gt_bij hl hgt hsum 0 1 P

private theorem card_filter_partSet10_handoverSwap_gt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {j l : Fin n} (hl : l.val + 1 < n) (hgt : j < l) {i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (P : ℤ → Prop) [DecidablePred P] :
    ((partSet10 (handoverSwap M j i₁ i₂) l hl).filter fun i ↦
        P (partialRowSum (handoverSwap M j i₁ i₂) i l)).card =
      ((partSet10 M l hl).filter fun i ↦ P (partialRowSum M i l)).card := by
  have h1 : partSet10 (handoverSwap M j i₁ i₂) l hl =
      Finset.univ.filter fun i : Fin n ↦
        handoverSwap M j i₁ i₂ i l = 1 ∧ handoverSwap M j i₁ i₂ i ⟨l.val + 1, hl⟩ = 0 := by
    ext i; simp only [mem_partSet10, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : partSet10 M l hl =
      Finset.univ.filter fun i : Fin n ↦ M i l = 1 ∧ M i ⟨l.val + 1, hl⟩ = 0 := by
    ext i; simp only [mem_partSet10, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h1, h2]
  exact card_filter_handoverSwap_gt_bij hl hgt hsum 1 0 P

/-- `handoverSwap` preserves `k`-optimality when `i₁ ∈ partSet10`, `i₂ ∈ partSet01`, and
`partialRowSum M i₁ j = partialRowSum M i₂ j`. -/
theorem isOptimalKMatrix_handoverSwap {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 M j hj) (hi₂ : i₂ ∈ partSet01 M j hj)
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) :
    IsOptimalKMatrix k (handoverSwap M j i₁ i₂) := by
  let M' := handoverSwap M j i₁ i₂
  obtain ⟨hK, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt
  have hK' : IsKUniform k M' := isKUniform_handoverSwap hK hsum
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mpr ⟨hK', fun l hl ↦ ?_⟩
  rw [exists_optimalAssignment_iff_forall_card_le hK'.isColKUniform hl]
  have hdom := (exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hl).mp (hassign l hl)
  intro s
  rcases lt_trichotomy l j with hlt | h_eq | hgt
  · have hls : ⟨l.val + 1, hl⟩ ≤ j := by change l.val + 1 ≤ j.val; exact hlt
    have h01 : (partSet01 M' l hl).filter (fun i ↦ s ≤ partialRowSum M' i l) =
        (partSet01 M l hl).filter (fun i ↦ s ≤ partialRowSum M i l) := by
      ext i; simp only [Finset.mem_filter, mem_partSet01, M']
      rw [handoverSwap_apply_le M hlt.le, handoverSwap_apply_le M hls,
        partialRowSum_handoverSwap_le M hlt.le]
    have h10 : (partSet10 M' l hl).filter (fun i ↦ s ≤ partialRowSum M' i l) =
        (partSet10 M l hl).filter (fun i ↦ s ≤ partialRowSum M i l) := by
      ext i; simp only [Finset.mem_filter, mem_partSet10, M']
      rw [handoverSwap_apply_le M hlt.le, handoverSwap_apply_le M hls,
        partialRowSum_handoverSwap_le M hlt.le]
    rw [h01, h10]; exact hdom s
  · subst h_eq
    have hps_eq : ∀ i, partialRowSum M' i l = partialRowSum M i l :=
      fun i ↦ partialRowSum_handoverSwap_le M le_rfl i₁ i₂ i
    simp_rw [hps_eq, show partSet10 M' l hl = (partSet10 M l hl).erase i₁ from
        partSet10_handoverSwap_eq_erase M hl hi₁ hi₂,
      show partSet01 M' l hl = (partSet01 M l hl).erase i₂ from
        partSet01_handoverSwap_eq_erase M hl hi₁ hi₂, Finset.filter_erase]
    by_cases hs : s ≤ partialRowSum M i₁ l
    · have hi₁f : i₁ ∈ (partSet10 M l hl).filter fun i ↦ s ≤ partialRowSum M i l :=
        Finset.mem_filter.mpr ⟨hi₁, hs⟩
      have hi₂f : i₂ ∈ (partSet01 M l hl).filter fun i ↦ s ≤ partialRowSum M i l :=
        Finset.mem_filter.mpr ⟨hi₂, hsum ▸ hs⟩
      rw [Finset.card_erase_of_mem hi₁f, Finset.card_erase_of_mem hi₂f]
      have hd := hdom s
      have hpos : 0 < ((partSet01 M l hl).filter fun i ↦ s ≤ partialRowSum M i l).card :=
        Finset.card_pos.mpr ⟨i₂, hi₂f⟩
      omega
    · have hi₁f : i₁ ∉ (partSet10 M l hl).filter fun i ↦ s ≤ partialRowSum M i l :=
        fun h ↦ hs (Finset.mem_filter.mp h).2
      have hi₂f : i₂ ∉ (partSet01 M l hl).filter fun i ↦ s ≤ partialRowSum M i l :=
        fun h ↦ hs (hsum ▸ (Finset.mem_filter.mp h).2)
      rw [Finset.erase_eq_of_notMem hi₁f, Finset.erase_eq_of_notMem hi₂f]
      exact hdom s
  · rw [card_filter_partSet01_handoverSwap_gt hl hgt hsum (fun x ↦ s ≤ x),
      card_filter_partSet10_handoverSwap_gt hl hgt hsum (fun x ↦ s ≤ x)]
    exact hdom s

/-- Performing a `handoverSwap` on an equal-arrival `(1, 0)` / `(0, 1)` pair strictly decreases
`excessHandovers` by exactly `1`. -/
theorem handoverSwap_excessHandovers {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hbin : IsBinaryMatrix M) {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 M j hj) (hi₂ : i₂ ∈ partSet01 M j hj)
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) :
    excessHandovers (handoverSwap M j i₁ i₂) + 1 = excessHandovers M := by
  let M' := handoverSwap M j i₁ i₂
  have hcol_eq : ∀ (l : Fin n) (hl : l.val + 1 < n), l ≠ j →
      excessHandoversAt M' l hl = excessHandoversAt M l hl := by
    intro l hl hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hls : ⟨l.val + 1, hl⟩ ≤ j := by change l.val + 1 ≤ j.val; exact hlt
      simp only [excessHandoversAt_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [excessHandoversAtSum_def, excessHandoversAtSum_def]
      have h10 : (partSet10 M' l hl).filter (fun i ↦ partialRowSum M' i l = s) =
          (partSet10 M l hl).filter (fun i ↦ partialRowSum M i l = s) := by
        ext i; simp only [Finset.mem_filter, mem_partSet10, M']
        rw [handoverSwap_apply_le M hlt.le, handoverSwap_apply_le M hls,
          partialRowSum_handoverSwap_le M hlt.le]
      have h01 : (partSet01 M' l hl).filter (fun i ↦ partialRowSum M' i l = s) =
          (partSet01 M l hl).filter (fun i ↦ partialRowSum M i l = s) := by
        ext i; simp only [Finset.mem_filter, mem_partSet01, M']
        rw [handoverSwap_apply_le M hlt.le, handoverSwap_apply_le M hls,
          partialRowSum_handoverSwap_le M hlt.le]
      rw [h10, h01]
    · simp only [excessHandoversAt_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [excessHandoversAtSum_def, excessHandoversAtSum_def,
        card_filter_partSet10_handoverSwap_gt hl hgt hsum (fun x ↦ x = s),
        card_filter_partSet01_handoverSwap_gt hl hgt hsum (fun x ↦ x = s)]
  have hj_drop : excessHandoversAt M' j hj + 1 = excessHandoversAt M j hj := by
    let s₀ := partialRowSum M i₁ j
    have hs₀_mem : s₀ ∈ Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1) :=
      Finset.mem_Icc.mpr ⟨partialRowSum_nonneg hbin i₁ j, partialRowSum_le_succ hbin i₁ j⟩
    have hps_eq : ∀ i, partialRowSum M' i j = partialRowSum M i j :=
      fun i ↦ partialRowSum_handoverSwap_le M le_rfl i₁ i₂ i
    have hsum_s0 : excessHandoversAtSum M' j hj s₀ + 1 = excessHandoversAtSum M j hj s₀ := by
      rw [excessHandoversAtSum_def, excessHandoversAtSum_def]
      simp_rw [hps_eq, show partSet10 M' j hj = (partSet10 M j hj).erase i₁ from
          partSet10_handoverSwap_eq_erase M hj hi₁ hi₂,
        show partSet01 M' j hj = (partSet01 M j hj).erase i₂ from
          partSet01_handoverSwap_eq_erase M hj hi₁ hi₂, Finset.filter_erase]
      have hm1 : i₁ ∈ (partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s₀ :=
        Finset.mem_filter.mpr ⟨hi₁, rfl⟩
      have hm2 : i₂ ∈ (partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s₀ :=
        Finset.mem_filter.mpr ⟨hi₂, hsum.symm⟩
      rw [Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hm2]
      have hpos1 : 0 < ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s₀).card :=
        Finset.card_pos.mpr ⟨i₁, hm1⟩
      have hpos2 : 0 < ((partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s₀).card :=
        Finset.card_pos.mpr ⟨i₂, hm2⟩
      omega
    have hsum_ne : ∀ s ∈ (Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1)).erase s₀,
        excessHandoversAtSum M' j hj s = excessHandoversAtSum M j hj s := by
      intro s hs
      have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      rw [excessHandoversAtSum_def, excessHandoversAtSum_def]
      simp_rw [hps_eq, show partSet10 M' j hj = (partSet10 M j hj).erase i₁ from
          partSet10_handoverSwap_eq_erase M hj hi₁ hi₂,
        show partSet01 M' j hj = (partSet01 M j hj).erase i₂ from
          partSet01_handoverSwap_eq_erase M hj hi₁ hi₂, Finset.filter_erase]
      have hm1 : i₁ ∉ (partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s :=
        fun h ↦ hne (Finset.mem_filter.mp h).2.symm
      have hm2 : i₂ ∉ (partSet01 M j hj).filter fun i ↦ partialRowSum M i j = s :=
        fun h ↦ hne ((hsum.trans (Finset.mem_filter.mp h).2).symm)
      rw [Finset.erase_eq_of_notMem hm1, Finset.erase_eq_of_notMem hm2]
    rw [excessHandoversAt_def, excessHandoversAt_def, ← Finset.add_sum_erase _ _ hs₀_mem,
      ← Finset.add_sum_erase _ _ hs₀_mem]
    have hcongr : ∑ x ∈ (Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1)).erase s₀,
        excessHandoversAtSum M' j hj x =
        ∑ x ∈ (Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1)).erase s₀,
        excessHandoversAtSum M j hj x := Finset.sum_congr rfl hsum_ne
    rw [hcongr, ← hsum_s0]; ring
  rw [excessHandovers_def, excessHandovers_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [hj, ↓reduceDIte]
  have hrest : ∑ l ∈ Finset.univ.erase j,
      (if hl : l.val + 1 < n then excessHandoversAt M' l hl else 0) =
      ∑ l ∈ Finset.univ.erase j,
      (if hl : l.val + 1 < n then excessHandoversAt M l hl else 0) :=
    Finset.sum_congr rfl fun l hl ↦ by
      split_ifs with hlt
      · exact hcol_eq l hlt (Finset.ne_of_mem_erase hl)
      · rfl
  rw [hrest, ← hj_drop]; ring

private theorem totalRides_eq_col_zero_add_sum_partSet01 {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    totalRides M =
      (Finset.univ.filter fun i : Fin n ↦
        if h : 0 < n then M i ⟨0, h⟩ = 1 else False).card +
      ∑ j : Fin n, if hj : j.val + 1 < n then (partSet01 M j hj).card else 0 := by
  rw [totalRides_def]
  simp_rw [rowRides_def, Finset.sum_add_distrib]
  congr 1
  · by_cases hn : 0 < n
    · have h0 : ∀ i : Fin n, (if h : 0 < n then (if M i ⟨0, h⟩ = 1 then 1 else 0) else 0) =
          if M i ⟨0, hn⟩ = 1 then 1 else 0 := fun i ↦ by simp [hn]
      simp_rw [h0, Finset.sum_boole]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ M i ⟨0, hn⟩ = 1).card =
          (Finset.univ.filter fun i : Fin n ↦
            if h : 0 < n then M i ⟨0, h⟩ = 1 else False).card := by
        congr 1; ext i; simp [hn]
      simpa using hcard
    · have hemp : Finset.univ.filter (fun i : Fin n ↦
          if h : 0 < n then M i ⟨0, h⟩ = 1 else False) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; simp [hn] at hi
      rw [hemp, Finset.card_empty]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hn]
  · have hswap : ∀ i : Fin n,
        ((Finset.univ : Finset (Fin n)).filter fun j ↦
          if hj : j.val + 1 < n then M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 else False).card =
        ∑ j : Fin n,
          if hj : j.val + 1 < n then (if M i j = 0 ∧ M i ⟨j.val + 1, hj⟩ = 1 then 1 else 0)
          else 0 := fun i ↦ by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hswap]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
    · simp

/-- Performing a `handoverSwap` on `(1, 0)` / `(0, 1)` riders at `j` strictly decreases
`totalRides` by `1`. -/
theorem handoverSwap_totalRides {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {j : Fin n} (hj : j.val + 1 < n) {i₁ i₂ : Fin n}
    (hi₁ : i₁ ∈ partSet10 M j hj) (hi₂ : i₂ ∈ partSet01 M j hj) :
    totalRides (handoverSwap M j i₁ i₂) + 1 = totalRides M := by
  let M' := handoverSwap M j i₁ i₂
  rw [totalRides_eq_col_zero_add_sum_partSet01 M', totalRides_eq_col_zero_add_sum_partSet01 M]
  have hn : 0 < n := by omega
  have hcol0 : (Finset.univ.filter fun i : Fin n ↦
      if h : 0 < n then M' i ⟨0, h⟩ = 1 else False).card =
      (Finset.univ.filter fun i : Fin n ↦
      if h : 0 < n then M i ⟨0, h⟩ = 1 else False).card :=
    congrArg Finset.card (Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn, ↓reduceDIte, M']
      rw [handoverSwap_apply_le M (Nat.zero_le _)])
  have hcol_eq : ∀ (l : Fin n) (hl : l.val + 1 < n), l ≠ j →
      (partSet01 M' l hl).card = (partSet01 M l hl).card := by
    intro l hl hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hls : ⟨l.val + 1, hl⟩ ≤ j := by change l.val + 1 ≤ j.val; exact hlt
      congr 1; ext i; simp only [mem_partSet01, M']
      rw [handoverSwap_apply_le M hlt.le, handoverSwap_apply_le M hls]
    · have hls : j < ⟨l.val + 1, hl⟩ := lt_trans hgt (Nat.lt_succ_self _)
      let e := Equiv.swap i₁ i₂
      refine Finset.card_bij (fun i _ ↦ e i)
        (fun i hi ↦ by
          simp only [mem_partSet01, M', handoverSwap_apply_gt M hgt,
            handoverSwap_apply_gt M hls] at hi ⊢
          exact hi)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun i hi ↦ ⟨e.symm i, by
          simp only [mem_partSet01, M', handoverSwap_apply_gt M hgt,
            handoverSwap_apply_gt M hls] at hi ⊢
          simpa [e] using hi, by simp⟩)
  have hj_drop : (partSet01 M' j hj).card + 1 = (partSet01 M j hj).card := by
    rw [partSet01_handoverSwap_eq_erase M hj hi₁ hi₂, Finset.card_erase_of_mem hi₂]
    have hpos : 0 < (partSet01 M j hj).card := Finset.card_pos.mpr ⟨i₂, hi₂⟩
    omega
  rw [hcol0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [hj, ↓reduceDIte]
  have hrest : ∑ l ∈ Finset.univ.erase j,
      (if hl : l.val + 1 < n then (partSet01 M' l hl).card else 0) =
      ∑ l ∈ Finset.univ.erase j,
      (if hl : l.val + 1 < n then (partSet01 M l hl).card else 0) :=
    Finset.sum_congr rfl fun l hl ↦ by
      split_ifs with hlt
      · exact hcol_eq l hlt (Finset.ne_of_mem_erase hl)
      · rfl
  rw [hrest, ← hj_drop]; ring

private theorem unstalledArrival_handoverSwap_le {n : ℕ} (vw vc : ℝ)
    (M : Matrix (Fin n) (Fin n) ℤ) (j i₁ i₂ i : Fin n) {p : Fin (n + 1)}
    (hp : p ≤ j.succ) :
    unstalledArrival vw vc (handoverSwap M j i₁ i₂) i p = unstalledArrival vw vc M i p := by
  rcases p with ⟨pv, hpv⟩
  rcases pv with _ | pv
  · simp [unstalledArrival_def]
  · have hlt : pv < n := by omega
    have hle : (⟨pv, hlt⟩ : Fin n) ≤ j := by change pv ≤ j.val; exact Nat.le_of_lt_succ hp
    rw [show (⟨pv + 1, hpv⟩ : Fin (n + 1)) = (⟨pv, hlt⟩ : Fin n).succ from rfl,
      unstalledArrival_succ, unstalledArrival_succ, partialRowSum_handoverSwap_le M hle]

private theorem unstalledArrival_handoverSwap_ge {n : ℕ} (vw vc : ℝ)
    (M : Matrix (Fin n) (Fin n) ℤ) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (i : Fin n) {p : Fin (n + 1)}
    (hp : j.succ ≤ p) :
    unstalledArrival vw vc (handoverSwap M j i₁ i₂) i p =
      unstalledArrival vw vc M (Equiv.swap i₁ i₂ i) p := by
  rcases p with ⟨pv, hpv⟩
  have hpos : 0 < pv := by change j.val + 1 ≤ pv at hp; omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let qf : Fin n := ⟨q, by omega⟩
  have hjq : j ≤ qf := by change j.val + 1 ≤ q + 1 at hp; change j.val ≤ q; omega
  rw [show (⟨q + 1, hpv⟩ : Fin (n + 1)) = qf.succ from rfl,
    unstalledArrival_succ, unstalledArrival_succ]
  rcases eq_or_lt_of_le hjq with h_eq | hlt
  · rw [show qf = j from h_eq.symm, partialRowSum_handoverSwap_le M le_rfl]
    by_cases hi1 : i = i₁
    · subst hi1; simp [hsum]
    · by_cases hi2 : i = i₂
      · subst hi2; simp [hsum]
      · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  · rw [partialRowSum_handoverSwap_gt M hlt hsum]

/-- Traveller `i` is cycling at time `t` under unstalled execution of `M` when `t` lies in the
half-open interval `[arr i l.castSucc, arr i l.succ)` of some stage `l` with `M i l = 1`. -/
def isCyclingAt {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (t : ℝ) : Prop :=
  ∃ l : Fin n,
    t ∈ Set.Ico (unstalledArrival vw vc M i l.castSucc) (unstalledArrival vw vc M i l.succ) ∧
      M i l = 1

/-- Definitional characterization of `isCyclingAt`. -/
theorem isCyclingAt_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) :
    isCyclingAt vw vc M i t ↔
      ∃ l : Fin n,
        t ∈ Set.Ico (unstalledArrival vw vc M i l.castSucc) (unstalledArrival vw vc M i l.succ) ∧
          M i l = 1 := Iff.rfl

/-- Traveller `i` is walking at time `t` under unstalled execution of `M` when `t` lies in the
half-open interval `[arr i l.castSucc, arr i l.succ)` of some stage `l` with `M i l = 0`. -/
def isWalkingAt {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (t : ℝ) : Prop :=
  ∃ l : Fin n,
    t ∈ Set.Ico (unstalledArrival vw vc M i l.castSucc) (unstalledArrival vw vc M i l.succ) ∧
      M i l = 0

/-- Definitional characterization of `isWalkingAt`. -/
theorem isWalkingAt_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (t : ℝ) :
    isWalkingAt vw vc M i t ↔
      ∃ l : Fin n,
        t ∈ Set.Ico (unstalledArrival vw vc M i l.castSucc) (unstalledArrival vw vc M i l.succ) ∧
          M i l = 0 := Iff.rfl

/-- Multiset of continuous-time positions of all travellers at time `t`. -/
noncomputable def allPositions {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (t : ℝ) :
    Multiset ℝ :=
  Finset.univ.val.map fun i ↦ travellerPos vw vc M i t

/-- Multiset of continuous-time positions of cycling travellers at time `t`. -/
noncomputable def cyclingPositions {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (t : ℝ) : Multiset ℝ := by
  classical
  exact (Finset.univ.filter fun i ↦ isCyclingAt vw vc M i t).val.map
    fun i ↦ travellerPos vw vc M i t

/-- Multiset of continuous-time positions of walking travellers at time `t`. -/
noncomputable def walkingPositions {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    (t : ℝ) : Multiset ℝ := by
  classical
  exact (Finset.univ.filter fun i ↦ isWalkingAt vw vc M i t).val.map
    fun i ↦ travellerPos vw vc M i t

/-- Definitional equation for `allPositions`. -/
theorem allPositions_def {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (t : ℝ) :
    allPositions vw vc M t = Finset.univ.val.map fun i ↦ travellerPos vw vc M i t := rfl

private theorem castSucc_le_succ_of_le {n : ℕ} {l j : Fin n} (hl : l ≤ j) :
    l.castSucc ≤ j.succ := Nat.le_succ_of_le hl

private theorem stage_progress_handoverSwap_le {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    {j l : Fin n} (hl : l ≤ j) (i₁ i₂ i : Fin n) (t : ℝ) :
    max 0 (min 1 ((if handoverSwap M j i₁ i₂ i l = 1 then vc else vw) *
        (t - unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.castSucc))) =
      max 0 (min 1 ((if M i l = 1 then vc else vw) *
        (t - unstalledArrival vw vc M i l.castSucc))) := by
  rw [handoverSwap_apply_le M hl,
    unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (castSucc_le_succ_of_le hl)]

private theorem stage_progress_handoverSwap_gt {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    {j l : Fin n} (hl : j < l) {i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (i : Fin n) (t : ℝ) :
    max 0 (min 1 ((if handoverSwap M j i₁ i₂ i l = 1 then vc else vw) *
        (t - unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.castSucc))) =
      max 0 (min 1 ((if M (Equiv.swap i₁ i₂ i) l = 1 then vc else vw) *
        (t - unstalledArrival vw vc M (Equiv.swap i₁ i₂ i) l.castSucc))) := by
  have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hl
  rw [handoverSwap_apply_gt M hl, unstalledArrival_handoverSwap_ge vw vc M hsum i hc]

/-- Before or at the swap arrival time `unstalledArrival vw vc M i₁ j.succ`, every traveller's
continuous position under `handoverSwap` equals their original position under `M`. -/
theorem handoverSwap_travellerPos_le {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw) (hvc : 0 ≤ vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (i : Fin n) {t : ℝ}
    (ht : t ≤ unstalledArrival vw vc M i₁ j.succ) :
    travellerPos vw vc (handoverSwap M j i₁ i₂) i t = travellerPos vw vc M i t := by
  let M' := handoverSwap M j i₁ i₂
  by_cases hi : i = i₁ ∨ i = i₂
  · have har_i : unstalledArrival vw vc M i j.succ = unstalledArrival vw vc M i₁ j.succ := by
      rcases hi with rfl | rfl <;> simp [unstalledArrival_succ, hsum]
    have har_i' : unstalledArrival vw vc M' i j.succ = unstalledArrival vw vc M i₁ j.succ := by
      rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i le_rfl, har_i]
    rw [travellerPos_def, travellerPos_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases le_or_gt l j with hle | hgt
    · exact stage_progress_handoverSwap_le vw vc M hle i₁ i₂ i t
    · have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
      have h1 : t ≤ unstalledArrival vw vc M' i l.castSucc :=
        le_trans ht (har_i' ▸ unstalledArrival_mono hvw hvc (hbin.handoverSwap j i₁ i₂) i hc)
      have h2 : t ≤ unstalledArrival vw vc M i l.castSucc :=
        le_trans ht (har_i ▸ unstalledArrival_mono hvw hvc hbin i hc)
      have hv1 : 0 ≤ if M' i l = 1 then vc else vw := by split_ifs <;> assumption
      have hv2 : 0 ≤ if M i l = 1 then vc else vw := by split_ifs <;> assumption
      rw [max_eq_left (le_trans (min_le_right _ _) (mul_nonpos_of_nonneg_of_nonpos hv1
            (sub_nonpos.mpr h1))),
        max_eq_left (le_trans (min_le_right _ _) (mul_nonpos_of_nonneg_of_nonpos hv2
            (sub_nonpos.mpr h2)))]
  · push Not at hi
    have hsw : Equiv.swap i₁ i₂ i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
    rw [travellerPos_def, travellerPos_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases le_or_gt l j with hle | hgt
    · exact stage_progress_handoverSwap_le vw vc M hle i₁ i₂ i t
    · have hs := stage_progress_handoverSwap_gt vw vc M hgt hsum i t
      rwa [hsw] at hs

/-- At or after the swap arrival time `unstalledArrival vw vc M i₁ j.succ`, every traveller's
continuous position under `handoverSwap` equals the position of `Equiv.swap i₁ i₂ i` under `M`. -/
theorem handoverSwap_travellerPos_ge {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (i : Fin n) {t : ℝ}
    (ht : unstalledArrival vw vc M i₁ j.succ ≤ t) :
    travellerPos vw vc (handoverSwap M j i₁ i₂) i t =
      travellerPos vw vc M (Equiv.swap i₁ i₂ i) t := by
  let M' := handoverSwap M j i₁ i₂
  let e := Equiv.swap i₁ i₂
  by_cases hi : i = i₁ ∨ i = i₂
  · have hei : e i = i₁ ∨ e i = i₂ := by
      rcases hi with rfl | rfl <;> [exact Or.inr (Equiv.swap_apply_left _ _);
        exact Or.inl (Equiv.swap_apply_right _ _)]
    have har_i' : unstalledArrival vw vc M' i j.succ = unstalledArrival vw vc M i₁ j.succ := by
      rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i le_rfl]
      rcases hi with rfl | rfl <;> simp [unstalledArrival_succ, hsum]
    have har_ei : unstalledArrival vw vc M (e i) j.succ = unstalledArrival vw vc M i₁ j.succ := by
      rcases hei with h | h
      · rw [h]
      · rw [h]; simp [unstalledArrival_succ, hsum]
    rw [travellerPos_def, travellerPos_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases le_or_gt l j with hle | hgt
    · have hlsucc : l.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hle
      have h1 : unstalledArrival vw vc M' i l.succ ≤ t :=
        le_trans (unstalledArrival_mono hvw.le hvc.le (hbin.handoverSwap j i₁ i₂) i hlsucc)
          (har_i'.symm ▸ ht)
      have h2 : unstalledArrival vw vc M (e i) l.succ ≤ t :=
        le_trans (unstalledArrival_mono hvw.le hvc.le hbin (e i) hlsucc) (har_ei.symm ▸ ht)
      have hs1 : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsBinaryMatrix A) (x : Fin n),
          unstalledArrival vw vc A x l.succ ≤ t →
          max (0 : ℝ) (min 1 ((if A x l = 1 then vc else vw) *
            (t - unstalledArrival vw vc A x l.castSucc))) = 1 := by
        intro A hA x htx
        have hv : 0 < if A x l = 1 then vc else vw := by split_ifs <;> assumption
        have hstep : unstalledArrival vw vc A x l.succ - unstalledArrival vw vc A x l.castSucc =
            if A x l = 1 then 1 / vc else 1 / vw := by
          rw [unstalledArrival_succ_eq_add vw vc hA x l]; ring
        have hid : (if A x l = 1 then vc else vw) *
            (if A x l = 1 then 1 / vc else 1 / vw) = 1 := by split_ifs <;> field_simp
        have hmul := mul_le_mul_of_nonneg_left
          (show (if A x l = 1 then 1 / vc else 1 / vw) ≤ t - unstalledArrival vw vc A x l.castSucc
            by linarith) hv.le
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [hs1 M' (hbin.handoverSwap j i₁ i₂) i h1, hs1 M hbin (e i) h2]
    · exact stage_progress_handoverSwap_gt vw vc M hgt hsum i t
  · push Not at hi
    have hsw : e i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
    rw [hsw, travellerPos_def, travellerPos_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases le_or_gt l j with hle | hgt
    · exact stage_progress_handoverSwap_le vw vc M hle i₁ i₂ i t
    · have hs := stage_progress_handoverSwap_gt vw vc M hgt hsum i t
      rwa [hsw] at hs

/-- On each fixed stage `l : Fin n`, there exists a permutation `e` (`1` for `l ≤ j` and
`Equiv.swap i₁ i₂` for `j < l`) identifying the stage-`l` entries and progress functions of
`handoverSwap M j i₁ i₂` and `M` for all travellers `i` and times `t`. -/
theorem handoverSwap_travellerPos_stage {n : ℕ} (vw vc : ℝ) (M : Matrix (Fin n) (Fin n) ℤ)
    {j i₁ i₂ : Fin n} (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (l : Fin n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i t,
      handoverSwap M j i₁ i₂ i l = M (e i) l ∧
      max 0 (min 1 ((if handoverSwap M j i₁ i₂ i l = 1 then vc else vw) *
        (t - unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.castSucc))) =
      max 0 (min 1 ((if M (e i) l = 1 then vc else vw) *
        (t - unstalledArrival vw vc M (e i) l.castSucc))) := by
  rcases le_or_gt l j with hle | hgt
  · exact ⟨1, fun i t ↦ ⟨handoverSwap_apply_le M hle i₁ i₂ i,
      stage_progress_handoverSwap_le vw vc M hle i₁ i₂ i t⟩⟩
  · exact ⟨Equiv.swap i₁ i₂, fun i t ↦ ⟨handoverSwap_apply_gt M hgt i₁ i₂ i,
      stage_progress_handoverSwap_gt vw vc M hgt hsum i t⟩⟩

private theorem isCycling_walking_handoverSwap_lt {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw)
    (hvc : 0 ≤ vc) {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M)
    {j i₁ i₂ : Fin n} (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j)
    (i : Fin n) {t : ℝ} (ht : t < unstalledArrival vw vc M i₁ j.succ) (c : ℤ) :
    (∃ l, t ∈ Set.Ico (unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.castSucc)
      (unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.succ) ∧
      handoverSwap M j i₁ i₂ i l = c) ↔
    (∃ l, t ∈ Set.Ico (unstalledArrival vw vc M i l.castSucc)
      (unstalledArrival vw vc M i l.succ) ∧ M i l = c) := by
  constructor <;> rintro ⟨l, htl, hml⟩
  · rcases le_or_gt l j with hle | hgt
    · exact ⟨l, by
        rwa [← unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (castSucc_le_succ_of_le hle),
          ← unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (Fin.succ_le_succ_iff.mpr hle)],
        by rwa [← handoverSwap_apply_le M hle i₁ i₂ i]⟩
    · by_cases hi : i = i₁ ∨ i = i₂
      · exfalso
        have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
        have har_i' : unstalledArrival vw vc (handoverSwap M j i₁ i₂) i j.succ =
            unstalledArrival vw vc M i₁ j.succ := by
          rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i le_rfl]
          rcases hi with rfl | rfl <;> simp [unstalledArrival_succ, hsum]
        exact not_le_of_gt (lt_of_lt_of_le ht
          (har_i' ▸ unstalledArrival_mono hvw hvc (hbin.handoverSwap j i₁ i₂) i hc)) htl.1
      · push Not at hi
        have hsw : Equiv.swap i₁ i₂ i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
        have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
        have hs : j.succ ≤ l.succ := le_trans hc (Fin.castSucc_le_succ l)
        exact ⟨l, by
          rwa [← hsw, ← unstalledArrival_handoverSwap_ge vw vc M hsum i hc,
            ← unstalledArrival_handoverSwap_ge vw vc M hsum i hs],
          by rwa [← hsw, ← handoverSwap_apply_gt M hgt i₁ i₂ i]⟩
  · rcases le_or_gt l j with hle | hgt
    · exact ⟨l, by
        rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (castSucc_le_succ_of_le hle),
          unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (Fin.succ_le_succ_iff.mpr hle)]
        exact htl,
        by rw [handoverSwap_apply_le M hle i₁ i₂ i]; exact hml⟩
    · by_cases hi : i = i₁ ∨ i = i₂
      · exfalso
        have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
        have har_i : unstalledArrival vw vc M i j.succ = unstalledArrival vw vc M i₁ j.succ := by
          rcases hi with rfl | rfl <;> simp [unstalledArrival_succ, hsum]
        exact not_le_of_gt (lt_of_lt_of_le ht
          (har_i ▸ unstalledArrival_mono hvw hvc hbin i hc)) htl.1
      · push Not at hi
        have hsw : Equiv.swap i₁ i₂ i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
        have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
        have hs : j.succ ≤ l.succ := le_trans hc (Fin.castSucc_le_succ l)
        exact ⟨l, by
          rw [unstalledArrival_handoverSwap_ge vw vc M hsum i hc,
            unstalledArrival_handoverSwap_ge vw vc M hsum i hs, hsw]
          exact htl,
          by rw [handoverSwap_apply_gt M hgt i₁ i₂ i, hsw]; exact hml⟩

private theorem isCycling_walking_handoverSwap_ge {n : ℕ} {vw vc : ℝ} (hvw : 0 ≤ vw)
    (hvc : 0 ≤ vc) {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M)
    {j i₁ i₂ : Fin n} (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j)
    (i : Fin n) {t : ℝ} (ht : unstalledArrival vw vc M i₁ j.succ ≤ t) (c : ℤ) :
    (∃ l, t ∈ Set.Ico (unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.castSucc)
      (unstalledArrival vw vc (handoverSwap M j i₁ i₂) i l.succ) ∧
      handoverSwap M j i₁ i₂ i l = c) ↔
    (∃ l, t ∈ Set.Ico (unstalledArrival vw vc M (Equiv.swap i₁ i₂ i) l.castSucc)
      (unstalledArrival vw vc M (Equiv.swap i₁ i₂ i) l.succ) ∧
      M (Equiv.swap i₁ i₂ i) l = c) := by
  let e := Equiv.swap i₁ i₂
  constructor <;> rintro ⟨l, htl, hml⟩
  · rcases le_or_gt l j with hle | hgt
    · by_cases hi : i = i₁ ∨ i = i₂
      · exfalso
        have har_i' : unstalledArrival vw vc (handoverSwap M j i₁ i₂) i j.succ =
            unstalledArrival vw vc M i₁ j.succ := by
          rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i le_rfl]
          rcases hi with rfl | rfl <;> simp [unstalledArrival_succ, hsum]
        exact not_le_of_gt htl.2 (le_trans (unstalledArrival_mono hvw hvc
          (hbin.handoverSwap j i₁ i₂) i (Fin.succ_le_succ_iff.mpr hle)) (har_i'.symm ▸ ht))
      · push Not at hi
        have hsw : e i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
        exact ⟨l, by
          rw [hsw, ← unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i
              (castSucc_le_succ_of_le hle),
            ← unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i
              (Fin.succ_le_succ_iff.mpr hle)]
          exact htl,
          by rwa [hsw, ← handoverSwap_apply_le M hle i₁ i₂ i]⟩
    · have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
      have hs : j.succ ≤ l.succ := le_trans hc (Fin.castSucc_le_succ l)
      exact ⟨l, by
        rwa [← unstalledArrival_handoverSwap_ge vw vc M hsum i hc,
          ← unstalledArrival_handoverSwap_ge vw vc M hsum i hs],
        by rwa [← handoverSwap_apply_gt M hgt i₁ i₂ i]⟩
  · rcases le_or_gt l j with hle | hgt
    · by_cases hi : i = i₁ ∨ i = i₂
      · exfalso
        have hei : e i = i₁ ∨ e i = i₂ := by
          rcases hi with rfl | rfl <;> [exact Or.inr (Equiv.swap_apply_left _ _);
            exact Or.inl (Equiv.swap_apply_right _ _)]
        have har_ei : unstalledArrival vw vc M (e i) j.succ =
            unstalledArrival vw vc M i₁ j.succ := by
          rcases hei with h | h
          · rw [h]
          · rw [h]; simp [unstalledArrival_succ, hsum]
        exact not_le_of_gt htl.2 (le_trans (unstalledArrival_mono hvw hvc hbin
          (e i) (Fin.succ_le_succ_iff.mpr hle)) (har_ei.symm ▸ ht))
      · push Not at hi
        have hsw : e i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
        exact ⟨l, by
          rw [unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (castSucc_le_succ_of_le hle),
            unstalledArrival_handoverSwap_le vw vc M j i₁ i₂ i (Fin.succ_le_succ_iff.mpr hle),
            ← hsw]
          exact htl,
          by rw [handoverSwap_apply_le M hle i₁ i₂ i, ← hsw]; exact hml⟩
    · have hc : j.succ ≤ l.castSucc := by change j.val + 1 ≤ l.val; exact hgt
      have hs : j.succ ≤ l.succ := le_trans hc (Fin.castSucc_le_succ l)
      exact ⟨l, by
        rw [unstalledArrival_handoverSwap_ge vw vc M hsum i hc,
          unstalledArrival_handoverSwap_ge vw vc M hsum i hs]
        exact htl,
        by rw [handoverSwap_apply_gt M hgt i₁ i₂ i]; exact hml⟩

/-- At every instant `t : ℝ`, `handoverSwap` preserves `travellerPos`, `isCyclingAt`, and
`isWalkingAt` up to a permutation `e` of the travellers (`1` before the handover time and
`Equiv.swap i₁ i₂` at or after it). -/
theorem handoverSwap_travellerPos_perm {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (t : ℝ) :
    ∃ e : Equiv.Perm (Fin n), ∀ i,
      travellerPos vw vc (handoverSwap M j i₁ i₂) i t = travellerPos vw vc M (e i) t ∧
      (isCyclingAt vw vc (handoverSwap M j i₁ i₂) i t ↔ isCyclingAt vw vc M (e i) t) ∧
      (isWalkingAt vw vc (handoverSwap M j i₁ i₂) i t ↔ isWalkingAt vw vc M (e i) t) := by
  by_cases ht : t < unstalledArrival vw vc M i₁ j.succ
  · exact ⟨1, fun i ↦ ⟨handoverSwap_travellerPos_le hvw.le hvc.le hbin hsum i ht.le,
      isCycling_walking_handoverSwap_lt hvw.le hvc.le hbin hsum i ht 1,
      isCycling_walking_handoverSwap_lt hvw.le hvc.le hbin hsum i ht 0⟩⟩
  · have hge := not_lt.mp ht
    exact ⟨Equiv.swap i₁ i₂, fun i ↦ ⟨handoverSwap_travellerPos_ge hvw hvc hbin hsum i hge,
      isCycling_walking_handoverSwap_ge hvw.le hvc.le hbin hsum i hge 1,
      isCycling_walking_handoverSwap_ge hvw.le hvc.le hbin hsum i hge 0⟩⟩

private theorem multiset_map_filter_equiv {n : ℕ} (e : Equiv.Perm (Fin n))
    (f₁ f₂ : Fin n → ℝ) (P₁ P₂ : Fin n → Prop) [DecidablePred P₁] [DecidablePred P₂]
    (hf : ∀ i, f₁ i = f₂ (e i)) (hP : ∀ i, P₁ i ↔ P₂ (e i)) :
    (Finset.univ.filter P₁).val.map f₁ = (Finset.univ.filter P₂).val.map f₂ := by
  have hmap : (Finset.univ.filter P₁).map e.toEmbedding = Finset.univ.filter P₂ := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ (hP a).mp ha,
      fun hx ↦ ⟨e.symm x, (hP (e.symm x)).mpr (by simpa using hx), by simp⟩⟩
  rw [← hmap, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hf i

/-- `handoverSwap` preserves the multiset of all traveller positions at every time `t`. -/
theorem handoverSwap_travellerPos_multiset {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (t : ℝ) :
    allPositions vw vc (handoverSwap M j i₁ i₂) t = allPositions vw vc M t := by
  obtain ⟨e, he⟩ := handoverSwap_travellerPos_perm hvw hvc hbin hsum t
  have heq : (fun i ↦ travellerPos vw vc (handoverSwap M j i₁ i₂) i t) =
      (fun i ↦ travellerPos vw vc M (e i) t) := funext fun i ↦ (he i).1
  rw [allPositions_def, allPositions_def, heq]
  have hperm : (Finset.univ : Finset (Fin n)).map e.toEmbedding = Finset.univ := by ext x; simp
  have hval := congrArg (fun s : Finset (Fin n) ↦ s.val.map fun i ↦ travellerPos vw vc M i t) hperm
  rw [Finset.map_val, Multiset.map_map] at hval; exact hval

/-- `handoverSwap` preserves the multiset of cycling traveller positions at every time `t`. -/
theorem handoverSwap_cyclingPositions {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (t : ℝ) :
    cyclingPositions vw vc (handoverSwap M j i₁ i₂) t = cyclingPositions vw vc M t := by
  classical
  obtain ⟨e, he⟩ := handoverSwap_travellerPos_perm hvw hvc hbin hsum t
  exact multiset_map_filter_equiv e _ _ _ _ (fun i ↦ (he i).1) (fun i ↦ (he i).2.1)

/-- `handoverSwap` preserves the multiset of walking traveller positions at every time `t`. -/
theorem handoverSwap_walkingPositions {n : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : 0 < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hbin : IsBinaryMatrix M) {j i₁ i₂ : Fin n}
    (hsum : partialRowSum M i₁ j = partialRowSum M i₂ j) (t : ℝ) :
    walkingPositions vw vc (handoverSwap M j i₁ i₂) t = walkingPositions vw vc M t := by
  classical
  obtain ⟨e, he⟩ := handoverSwap_travellerPos_perm hvw hvc hbin hsum t
  exact multiset_map_filter_equiv e _ _ _ _ (fun i ↦ (he i).1) (fun i ↦ (he i).2.2)

/-- Every `k`-optimal matrix can be reduced by repeated handover swaps to a reduced `k`-optimal
matrix saving `excessHandovers M` total rides while preserving all continuous-time position
multisets (overall, cycling, and walking) at every instant `t`. -/
theorem exists_reduced_of_isOptimalKMatrix {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) :
    ∃ M' : Matrix (Fin n) (Fin n) ℤ,
      IsKUniform k M' ∧ IsOptimalKMatrix k M' ∧ IsReduced M' ∧
      totalRides M' + excessHandovers M = totalRides M ∧
      ∀ {vw vc : ℝ}, 0 < vw → vw < vc → ∀ t : ℝ,
        allPositions vw vc M' t = allPositions vw vc M t ∧
        cyclingPositions vw vc M' t = cyclingPositions vw vc M t ∧
        walkingPositions vw vc M' t = walkingPositions vw vc M t := by
  have hrec : ∀ m (A : Matrix (Fin n) (Fin n) ℤ),
      excessHandovers A = m → IsOptimalKMatrix k A →
      ∃ M' : Matrix (Fin n) (Fin n) ℤ,
        IsKUniform k M' ∧ IsOptimalKMatrix k M' ∧ IsReduced M' ∧
        totalRides M' + excessHandovers A = totalRides A ∧
        ∀ {vw vc : ℝ}, 0 < vw → vw < vc → ∀ t : ℝ,
          allPositions vw vc M' t = allPositions vw vc A t ∧
          cyclingPositions vw vc M' t = cyclingPositions vw vc A t ∧
          walkingPositions vw vc M' t = walkingPositions vw vc A t := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A hm hA
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨A, hA.isKUniform, hA, hm, by omega, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
      · have hnot : ¬ IsReduced A := by rwa [isReduced_def, hm]
        have hex : ∃ (j : Fin n) (hj : j.val + 1 < n) (i₁ : Fin n) (hi₁ : i₁ ∈ partSet10 A j hj)
            (i₂ : Fin n), i₂ ∈ partSet01 A j hj ∧ partialRowSum A i₁ j = partialRowSum A i₂ j := by
          by_contra hno; push Not at hno; exact hnot ((isReduced_iff_forall_ne hA.1).mpr hno)
        obtain ⟨j, hj, i₁, hi₁, i₂, hi₂, hsum⟩ := hex
        let A₁ := handoverSwap A j i₁ i₂
        have hA₁ := isOptimalKMatrix_handoverSwap hA hj hi₁ hi₂ hsum
        have hex₁ : excessHandovers A₁ + 1 = excessHandovers A :=
          handoverSwap_excessHandovers hA.1 hj hi₁ hi₂ hsum
        have htr₁ : totalRides A₁ + 1 = totalRides A :=
          handoverSwap_totalRides A hj hi₁ hi₂
        obtain ⟨M', hK', hopt', hred', htr', hpos'⟩ :=
          ih (excessHandovers A₁) (by omega) A₁ rfl hA₁
        refine ⟨M', hK', hopt', hred', ?_, ?_⟩
        · change totalRides M' + excessHandovers A₁ = totalRides A₁ at htr'
          omega
        · intro vw vc hvw hvc t
          obtain ⟨ha1, hc1, hw1⟩ := hpos' hvw hvc t
          have hvc_pos : 0 < vc := lt_trans hvw hvc
          exact ⟨ha1.trans (handoverSwap_travellerPos_multiset hvw hvc_pos hA.1 hsum t),
            hc1.trans (handoverSwap_cyclingPositions hvw hvc_pos hA.1 hsum t),
            hw1.trans (handoverSwap_walkingPositions hvw hvc_pos hA.1 hsum t)⟩
  exact hrec (excessHandovers M) M rfl hopt

/-! ### Strict handover inequalities and counterexample (`Remark 3.19`) -/

/-- A `k`-optimal matrix `M` is reduced if and only if every optimal assignment mapping at every
intermediate staging post satisfies strict prefix-sum inequality `partialRowSum M i' j <
partialRowSum M i j` for all non-continuing pairs `i ≠ i'`. -/
theorem isReduced_iff_forall_optimalAssignment_strict {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hopt : IsOptimalKMatrix k M) :
    IsReduced M ↔
      ∀ (j : Fin n) (hj : j.val + 1 < n) (φ : Fin n ≃. Fin n),
        IsOptimalAssignment M j hj φ →
        ∀ i i', φ i = some i' → i ≠ i' → partialRowSum M i' j < partialRowSum M i j := by
  have hK := hopt.isKUniform
  rw [isReduced_iff_forall_ne hK.1]
  constructor
  · intro hne j hj φ hφ i i' hii' hne_ii'
    have hm := hφ.1.eq_one_of_eq_some hii'
    have hi10 : i ∈ partSet10 M j hj := (mem_partSet10 M j hj i).mpr ⟨hm.1, by
      rcases hK.1 i ⟨j.val + 1, hj⟩ with h0 | h1
      · exact h0
      · exfalso
        have hfix : φ i = some i := (hφ.2.1 i).mpr ⟨hm.1, h1⟩
        exact hne_ii' (Option.some.inj (hii'.symm.trans hfix)).symm⟩
    have hi'01 : i' ∈ partSet01 M j hj := (mem_partSet01 M j hj i').mpr ⟨by
      rcases hK.1 i' j with h0 | h1
      · exact h0
      · exfalso
        have hfix : φ i' = some i' := (hφ.2.1 i').mpr ⟨h1, hm.2⟩
        have h1' := ((φ.eq_some_iff).mpr hii').symm.trans ((φ.eq_some_iff).mpr hfix)
        exact hne_ii' (Option.some.inj h1'), hm.2⟩
    exact lt_of_le_of_ne (hφ.2.2 i i' hii') (hne j hj i hi10 i' hi'01).symm
  · intro hstrict j hj i₁ hi₁ i₂ hi₂ heq
    obtain ⟨_, hassign⟩ := (isOptimalKMatrix_iff_exists_optimalAssignment_of_le hopt.k_le).mp hopt
    obtain ⟨ψ, hψ⟩ := hassign j hj
    have hi₁m := (mem_partSet10 M j hj i₁).mp hi₁
    have hi₂m := (mem_partSet01 M j hj i₂).mp hi₂
    obtain ⟨i₂', hi₂'⟩ := Option.isSome_iff_exists.mp ((hψ.1.1 i₁).mpr hi₁m.1)
    obtain ⟨i₁', hi₁'_symm⟩ := Option.isSome_iff_exists.mp ((hψ.1.2 i₂).mpr hi₂m.2)
    have hi₁' : ψ i₁' = some i₂ := (ψ.eq_some_iff).mp hi₁'_symm
    have hne₁₂ : i₁ ≠ i₂ :=
      fun h ↦ Finset.disjoint_left.mp (disjoint_partSet10_partSet01 M j hj) hi₁ (h ▸ hi₂)
    have hi₁'_10 := mem_partSet10_of_symm_eq_some hK.1 hψ.1 hψ.2.1 hi₂ hi₁'_symm
    by_cases hsame : i₁ = i₁'
    · subst hsame; have hlt := hstrict j hj ψ hψ i₁ i₂ hi₁' hne₁₂; omega
    · let s := Equiv.swap i₁ i₁'
      let φ : Fin n ≃. Fin n := s.toPEquiv.trans ψ
      have hφ_apply : ∀ x, φ x = ψ (s x) := fun x ↦ by simp [φ, PEquiv.trans, Option.bind_some]
      have hφ_symm : ∀ y, φ.symm y = (ψ.symm y).map s := fun y ↦ by
        ext x; simp only [PEquiv.eq_some_iff, hφ_apply, Option.map_eq_some_iff]
        exact ⟨fun hx ↦ ⟨s x, hx, by simp [s]⟩,
          fun ⟨a, ha, hax⟩ ↦ by subst hax; simpa [s] using ha⟩
      have hφ_opt : IsOptimalAssignment M j hj φ := by
        refine ⟨⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
        · rw [hφ_apply, hψ.1.1 (s x)]
          by_cases hx1 : x = i₁
          · rw [hx1, show s i₁ = i₁' from Equiv.swap_apply_left _ _]
            simp [hi₁m.1, ((mem_partSet10 M j hj i₁').mp hi₁'_10).1]
          · by_cases hx2 : x = i₁'
            · rw [hx2, show s i₁' = i₁ from Equiv.swap_apply_right _ _]
              simp [hi₁m.1, ((mem_partSet10 M j hj i₁').mp hi₁'_10).1]
            · simp [s, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
        · rw [hφ_symm]
          have his : ((ψ.symm y).map s).isSome = (ψ.symm y).isSome := by cases ψ.symm y <;> rfl
          rw [his, hψ.1.2 y]
        · rw [hφ_apply]
          by_cases hx1 : x = i₁
          · rw [hx1, show s i₁ = i₁' from Equiv.swap_apply_left _ _, hi₁']
            have hnot11 : ¬(M i₁ j = 1 ∧ M i₁ ⟨j.val + 1, hj⟩ = 1) :=
              fun h ↦ absurd h.2 (by simp [hi₁m.2])
            simp only [Option.some.injEq, hnot11, iff_false]; exact hne₁₂.symm
          · by_cases hx2 : x = i₁'
            · rw [hx2, show s i₁' = i₁ from Equiv.swap_apply_right _ _, hi₂']
              have hi₁'m := (mem_partSet10 M j hj i₁').mp hi₁'_10
              have hnot11 : ¬(M i₁' j = 1 ∧ M i₁' ⟨j.val + 1, hj⟩ = 1) :=
                fun h ↦ absurd h.2 (by simp [hi₁'m.2])
              have hi₂'01 := mem_partSet01_of_eq_some hK.1 hψ.1 hψ.2.1 hi₁ hi₂'
              have hne_i₂'₁' : i₂' ≠ i₁' := fun h ↦ Finset.disjoint_left.mp
                (disjoint_partSet10_partSet01 M j hj) hi₁'_10 (h ▸ hi₂'01)
              simp only [Option.some.injEq, hnot11, iff_false]; exact hne_i₂'₁'
            · simp [s, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hψ.2.1 x]
        · rw [hφ_apply] at hxy
          by_cases hx1 : x = i₁
          · rw [hx1, show s i₁ = i₁' from Equiv.swap_apply_left _ _, hi₁',
              Option.some.injEq] at hxy
            rw [hx1, ← hxy, heq]
          · by_cases hx2 : x = i₁'
            · rw [hx2, show s i₁' = i₁ from Equiv.swap_apply_right _ _, hi₂',
                Option.some.injEq] at hxy
              rw [hx2, ← hxy]
              linarith [hψ.2.2 i₁ i₂' hi₂', hψ.2.2 i₁' i₂ hi₁']
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hxy; exact hψ.2.2 x y hxy
      have hlt := hstrict j hj φ hφ_opt i₁ i₂ (by simp [hφ_apply, s, hi₁']) hne₁₂
      omega

/-- In a reduced `k`-optimal scheme with `0 < vw < vc`, every bicycle handover between distinct
travellers finishes strictly before the next cyclist arrives at the staging post. -/
theorem unstalledArrival_lt_of_isReduced {n k : ℕ} {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc)
    {M : Matrix (Fin n) (Fin n) ℤ} (hopt : IsOptimalKMatrix k M) (hred : IsReduced M)
    {j : Fin n} {hj : j.val + 1 < n} {φ : Fin n ≃. Fin n}
    (hφ : IsOptimalAssignment M j hj φ) {i i' : Fin n} (hmap : φ i = some i')
    (hne : i ≠ i') :
    unstalledArrival vw vc M i j.succ < unstalledArrival vw vc M i' j.succ :=
  (unstalledArrival_succ_lt_iff hvw hvc M i i' j).mpr
    ((isReduced_iff_forall_optimalAssignment_strict hopt).mp hred j hj φ hφ i i' hmap hne)

/-- Concrete `4 × 4` `2`-uniform optimal matrix `[[1,1,0,0],[0,1,0,1],[1,0,1,0],[0,0,1,1]]`
admitting a collection of optimal assignment mappings with strictly decreasing non-trivial
partial sums even though the matrix is not reduced. -/
def exampleRemark3_19 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 0, 1 => 1
    | 1, 1 | 1, 3 => 1
    | 2, 0 | 2, 2 => 1
    | 3, 2 | 3, 3 => 1
    | _, _ => 0

/-- `exampleRemark3_19` is `2`-uniform. -/
theorem exampleRemark3_19_isKUniform : IsKUniform 2 exampleRemark3_19 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩ <;>
    [fin_cases i <;> fin_cases j <;> decide; fin_cases i <;> decide; fin_cases j <;> decide]

/-- `exampleRemark3_19` is `2`-optimal (as `4 ≤ 5`). -/
theorem exampleRemark3_19_isOptimalKMatrix : IsOptimalKMatrix 2 exampleRemark3_19 :=
  isKUniform_optimal_of_n_le_five (by omega) (by omega) exampleRemark3_19_isKUniform

/-- `exampleRemark3_19` is not reduced (it has `1` excess handover at `j = 1`, `s = 1`). -/
theorem exampleRemark3_19_not_isReduced : ¬ IsReduced exampleRemark3_19 := by
  rw [isReduced_iff_forall_ne exampleRemark3_19_isKUniform.1]
  push Not
  refine ⟨1, by decide, 1, by decide, 2, by decide, ?_⟩
  have hIic : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  rw [partialRowSum_def, partialRowSum_def, hIic]; decide

private def phiRemark0 : Fin 4 ≃. Fin 4 where
  toFun i := match i.val with | 0 => some 0 | 2 => some 1 | _ => none
  invFun i' := match i'.val with | 0 => some 0 | 1 => some 2 | _ => none
  inv i i' := by fin_cases i <;> fin_cases i' <;> decide

private def phiRemark1 : Fin 4 ≃. Fin 4 where
  toFun i := match i.val with | 0 => some 2 | 1 => some 3 | _ => none
  invFun i' := match i'.val with | 2 => some 0 | 3 => some 1 | _ => none
  inv i i' := by fin_cases i <;> fin_cases i' <;> decide

private def phiRemark2 : Fin 4 ≃. Fin 4 where
  toFun i := match i.val with | 3 => some 3 | 2 => some 1 | _ => none
  invFun i' := match i'.val with | 3 => some 3 | 1 => some 2 | _ => none
  inv i i' := by fin_cases i <;> fin_cases i' <;> decide

private theorem phiRemark0_opt :
    IsOptimalAssignment exampleRemark3_19 0 (by decide) phiRemark0 ∧
    ∀ i i', phiRemark0 i = some i' → i ≠ i' →
      partialRowSum exampleRemark3_19 i' 0 < partialRowSum exampleRemark3_19 i 0 := by
  have hIic0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h00 : partialRowSum exampleRemark3_19 0 0 = 1 := by rw [partialRowSum_def, hIic0]; decide
  have h10 : partialRowSum exampleRemark3_19 1 0 = 0 := by rw [partialRowSum_def, hIic0]; decide
  have h20 : partialRowSum exampleRemark3_19 2 0 = 1 := by rw [partialRowSum_def, hIic0]; decide
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> decide, fun i' ↦ by fin_cases i' <;> decide⟩,
    fun i ↦ by fin_cases i <;> decide, fun i i' h ↦ ?_⟩, fun i i' h hne ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases i' <;> simp_all [phiRemark0]

private theorem phiRemark1_opt :
    IsOptimalAssignment exampleRemark3_19 1 (by decide) phiRemark1 ∧
    ∀ i i', phiRemark1 i = some i' → i ≠ i' →
      partialRowSum exampleRemark3_19 i' 1 < partialRowSum exampleRemark3_19 i 1 := by
  have hIic1 : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have h01 : partialRowSum exampleRemark3_19 0 1 = 2 := by rw [partialRowSum_def, hIic1]; decide
  have h11 : partialRowSum exampleRemark3_19 1 1 = 1 := by rw [partialRowSum_def, hIic1]; decide
  have h21 : partialRowSum exampleRemark3_19 2 1 = 1 := by rw [partialRowSum_def, hIic1]; decide
  have h31 : partialRowSum exampleRemark3_19 3 1 = 0 := by rw [partialRowSum_def, hIic1]; decide
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> decide, fun i' ↦ by fin_cases i' <;> decide⟩,
    fun i ↦ by fin_cases i <;> decide, fun i i' h ↦ ?_⟩, fun i i' h hne ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases i' <;> simp_all [phiRemark1]

private theorem phiRemark2_opt :
    IsOptimalAssignment exampleRemark3_19 2 (by decide) phiRemark2 ∧
    ∀ i i', phiRemark2 i = some i' → i ≠ i' →
      partialRowSum exampleRemark3_19 i' 2 < partialRowSum exampleRemark3_19 i 2 := by
  have hIic2 : Finset.Iic (2 : Fin 4) = {0, 1, 2} := by decide
  have h12 : partialRowSum exampleRemark3_19 1 2 = 1 := by rw [partialRowSum_def, hIic2]; decide
  have h22 : partialRowSum exampleRemark3_19 2 2 = 2 := by rw [partialRowSum_def, hIic2]; decide
  have h32 : partialRowSum exampleRemark3_19 3 2 = 1 := by rw [partialRowSum_def, hIic2]; decide
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> decide, fun i' ↦ by fin_cases i' <;> decide⟩,
    fun i ↦ by fin_cases i <;> decide, fun i i' h ↦ ?_⟩, fun i i' h hne ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases i' <;> simp_all [phiRemark2]

/-- `exampleRemark3_19` admits a collection of optimal assignment mappings at all intermediate
staging posts satisfying strict inequalities for all `i ≠ i'`, while not being reduced. -/
theorem exampleRemark3_19_exists_strict_optimalAssignment :
    (∃ φ : ∀ (j : Fin 4), j.val + 1 < 4 → Fin 4 ≃. Fin 4,
      ∀ (j : Fin 4) (hj : j.val + 1 < 4),
        IsOptimalAssignment exampleRemark3_19 j hj (φ j hj) ∧
        ∀ i i', (φ j hj) i = some i' → i ≠ i' →
          partialRowSum exampleRemark3_19 i' j < partialRowSum exampleRemark3_19 i j) ∧
      ¬ IsReduced exampleRemark3_19 := by
  let φ : ∀ (j : Fin 4), j.val + 1 < 4 → Fin 4 ≃. Fin 4 :=
    fun j _ ↦ match j.val with | 0 => phiRemark0 | 1 => phiRemark1 | _ => phiRemark2
  refine ⟨⟨φ, fun j hj ↦ ?_⟩, exampleRemark3_19_not_isReduced⟩
  fin_cases j
  · exact phiRemark0_opt
  · exact phiRemark1_opt
  · exact phiRemark2_opt
  · exfalso; revert hj; decide

end Papers.arxiv_2104_08905
