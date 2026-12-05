module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Malencia, Vijay Kumar, George
   Pappas, Amanda Prorok, "Fair Robust Assignment using Redundancy", arXiv:2102.06265v1,
   https://arxiv.org/abs/2102.06265v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Supermodularity, Marginal Decrease, and Expected-Minimum Costs

Formalization of Appendix A (`\label{supermod}`, `main.tex:406-432`) and the first-come
first-to-serve expected-minimum task cost function (`main.tex:216, 327, 373`) of
*Fair Robust Assignment using Redundancy* (`arXiv:2102.06265`).

## Main definitions

* `Papers.«arxiv-2102.06265».marginalDecrease`: marginal decrease `Δ_J(x | A) = J(A) - J(A ∪ {x})`
  (Appendix A, Definition `\label{marginal_decr}`, `main.tex:409-414`).
* `Papers.«arxiv-2102.06265».IsSupermodular`: diminishing-returns supermodularity of a set function
  `J : Finset α → β` (Appendix A, Definition `\label{supermod_def}`, `main.tex:416-421`).
* `Papers.«arxiv-2102.06265».assignedAgents`: set of agents assigned to a task `j` by `A`.
* `Papers.«arxiv-2102.06265».expectedMinCost`: first-come first-to-serve expected minimum waiting
  time `J_j(A) = E[min { C_{i,j} | (i, j) ∈ A ∪ O }]` (`main.tex:216, 327`).

## Main results

* `isSupermodular_iff_neg_isSubmodular` and `isSupermodular_iff_neg_tauCeti_isSubmodular`:
  exact equivalences with `Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S ↦ -J S)` and
  `TauCeti.IsSubmodular (fun S ↦ -J S)` (`main.tex:417`, Footnote 11).
* `IsSupermodular.max_const`, `isSupermodular_sum`, `IsSupermodular.mul_nonneg_left`: closure of
  antitone supermodular functions under lower truncation `max (J A) ξ`, finite sums, and
  nonnegative scaling (`main.tex:262`).
* `not_isSupermodular_maxCost_of_witness` and `exists_not_isSupermodular_maxCost`: Appendix A,
  Lemma 1 (`\label{supermod_lemma}`, `main.tex:423-432`), showing that the pointwise maximum of
  supermodular functions is not in general supermodular.
* `antitone_expectedMinCost` and `isSupermodular_expectedMinCost`: the first-come first-to-serve
  expected-minimum cost function is antitone and supermodular (`main.tex:216, 327`).
-/

public section

namespace Papers.arxiv_2102_06265

open Cslib.Algorithms.Lean.Submodular (IsSubmodular marginalGain isSubmodular_iff_marginalGain_le
  isSubmodular_const isSubmodular_sum)

/-! ## Marginal decrease and supermodularity (Appendix A) -/

section Supermodularity

variable {α β : Type*} [DecidableEq α]

/-- Marginal decrease `Δ_J(x | A) = J(A) - J(A ∪ {x})` of a set function `J` at `A` with respect
to `x` (`main.tex:409-414`, `\label{marginal_decr}`). -/
def marginalDecrease [Sub β] (J : Finset α → β) (A : Finset α) (x : α) : β :=
  J A - J (insert x A)

/-- Bridge to `Cslib.Algorithms.Lean.Submodular.marginalGain`: the marginal decrease of `J` equals
the marginal gain of `-J`. -/
theorem marginalDecrease_eq_marginalGain_neg [AddCommGroup β] (J : Finset α → β)
    (A : Finset α) (x : α) :
    marginalDecrease J A x = marginalGain (fun S ↦ -J S) A x := by
  simp only [marginalDecrease, marginalGain, sub_neg_eq_add, neg_add_eq_sub]

/-- Marginal decrease of an already-present element is zero. -/
@[simp] theorem marginalDecrease_of_mem [AddCommGroup β] (J : Finset α → β)
    {A : Finset α} {x : α} (hx : x ∈ A) :
    marginalDecrease J A x = 0 := by
  simp only [marginalDecrease, Finset.insert_eq_of_mem hx, sub_self]

/-- Antitonicity implies nonnegative marginal decrease. -/
theorem marginalDecrease_nonneg_of_antitone [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} (hanti : Antitone J) (A : Finset α) (x : α) :
    0 ≤ marginalDecrease J A x :=
  sub_nonneg.mpr (hanti (Finset.subset_insert x A))

/-- Semantic comparison lemma: if inserting `e` yields cost at most inserting `x`, then the
marginal decrease of `x` is at most `J A - J (insert e A)`. -/
theorem marginalDecrease_le_sub_of_le [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {J : Finset α → β} {A : Finset α} {e x : α} (hle : J (insert e A) ≤ J (insert x A)) :
    marginalDecrease J A x ≤ J A - J (insert e A) :=
  sub_le_sub_left hle (J A)

/-- Supermodularity of a set function `J : Finset α → β` via diminishing marginal decrease:
for all `A ⊆ B` and `x ∉ B`, `Δ_J(x | A) ≥ Δ_J(x | B)`
(`main.tex:416-421`, `\label{supermod_def}`). -/
def IsSupermodular [Sub β] [LE β] (J : Finset α → β) : Prop :=
  ∀ ⦃A B : Finset α⦄ (x : α), A ⊆ B → x ∉ B → marginalDecrease J B x ≤ marginalDecrease J A x

/-- Exact equivalence between `IsSupermodular J` and
`Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S ↦ -J S)`
(`main.tex:417`, Footnote 11). -/
theorem isSupermodular_iff_neg_isSubmodular [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} :
    IsSupermodular J ↔ IsSubmodular (fun S ↦ -J S) := by
  rw [isSubmodular_iff_marginalGain_le]
  refine forall₂_congr fun A B ↦ forall₃_congr fun x _ _ ↦ ?_
  rw [marginalDecrease_eq_marginalGain_neg, marginalDecrease_eq_marginalGain_neg]

/-- Lattice-inequality characterization of supermodularity:
`J A + J B ≤ J (A ∪ B) + J (A ∩ B)` for all finite sets `A, B`. -/
theorem isSupermodular_iff_union_inter [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} :
    IsSupermodular J ↔ ∀ A B : Finset α, J A + J B ≤ J (A ∪ B) + J (A ∩ B) := by
  rw [isSupermodular_iff_neg_isSubmodular]
  refine forall₂_congr fun A B ↦ ?_
  change -J (A ∪ B) + -J (A ∩ B) ≤ -J A + -J B ↔ J A + J B ≤ J (A ∪ B) + J (A ∩ B)
  rw [← neg_add, ← neg_add, neg_le_neg_iff]

/-- Exact equivalence between `IsSupermodular J` and `TauCeti.IsSubmodular (fun S ↦ -J S)`. -/
theorem isSupermodular_iff_neg_tauCeti_isSubmodular [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} :
    IsSupermodular J ↔ TauCeti.IsSubmodular (fun S ↦ -J S) := by
  rw [isSupermodular_iff_neg_isSubmodular, TauCeti.isSubmodular_def]
  rfl

/-- Antitone supermodular functions satisfy diminishing marginal decrease even without `x ∉ B`. -/
theorem IsSupermodular.marginalDecrease_le_of_antitone [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} (hJ : IsSupermodular J) (hanti : Antitone J)
    ⦃A B : Finset α⦄ (x : α) (hAB : A ⊆ B) :
    marginalDecrease J B x ≤ marginalDecrease J A x := by
  have hsub : IsSubmodular (fun S ↦ -J S) := isSupermodular_iff_neg_isSubmodular.mp hJ
  have hmono : Monotone (fun S ↦ -J S) := fun S T hST ↦ neg_le_neg (hanti hST)
  simpa only [marginalDecrease_eq_marginalGain_neg] using
    hsub.marginalGain_le_of_monotone hmono x hAB

/-- Subadditivity of marginal decreases for antitone supermodular functions:
`J S - J T ≤ ∑ x ∈ T \ S, Δ_J(x | S)`. -/
theorem IsSupermodular.sub_le_sum_marginalDecrease_of_antitone [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] {J : Finset α → β} (hJ : IsSupermodular J) (hanti : Antitone J)
    (S T : Finset α) :
    J S - J T ≤ ∑ x ∈ T \ S, marginalDecrease J S x := by
  have hsub : IsSubmodular (fun A ↦ -J A) := isSupermodular_iff_neg_isSubmodular.mp hJ
  have hmono : Monotone (fun A ↦ -J A) := fun A B hAB ↦ neg_le_neg (hanti hAB)
  have h := hsub.sub_le_sum_marginalGain_of_monotone hmono S T
  have hLHS : -J T - -J S = J S - J T := by rw [sub_neg_eq_add, neg_add_eq_sub]
  rw [hLHS] at h
  refine h.trans_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
  exact (marginalDecrease_eq_marginalGain_neg J S x).symm

/-- Constant set functions are supermodular. -/
theorem isSupermodular_const [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] (c : β) :
    IsSupermodular (fun _ : Finset α ↦ c) := by
  rw [isSupermodular_iff_neg_isSubmodular]
  exact isSubmodular_const (-c)

/-- Pointwise sums of two supermodular functions are supermodular. -/
theorem IsSupermodular.add [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {J₁ J₂ : Finset α → β} (h₁ : IsSupermodular J₁) (h₂ : IsSupermodular J₂) :
    IsSupermodular (fun A ↦ J₁ A + J₂ A) := by
  rw [isSupermodular_iff_neg_isSubmodular] at h₁ h₂ ⊢
  have heq : (fun S ↦ -(J₁ S + J₂ S)) = (fun S ↦ -J₁ S + -J₂ S) := by
    ext S
    exact neg_add (J₁ S) (J₂ S)
  rw [heq]
  exact h₁.add h₂

/-- Finite sums of supermodular functions are supermodular. -/
theorem isSupermodular_sum {ι : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    (s : Finset ι) {J : ι → Finset α → β} (hJ : ∀ j ∈ s, IsSupermodular (J j)) :
    IsSupermodular (fun A ↦ ∑ j ∈ s, J j A) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using isSupermodular_const (α := α) (0 : β)
  | insert j s' hj ih =>
    have h1 := hJ j (Finset.mem_insert_self j s')
    have h2 := ih fun k hk ↦ hJ k (Finset.mem_insert_of_mem hk)
    have hsum : (fun A ↦ ∑ k ∈ insert j s', J k A) = (fun A ↦ J j A + ∑ k ∈ s', J k A) := by
      ext A
      exact Finset.sum_insert hj
    rw [hsum]
    exact h1.add h2

/-- Scaling a real-valued supermodular function by a nonnegative constant preserves
supermodularity. -/
theorem IsSupermodular.mul_nonneg_left {J : Finset α → ℝ} (hJ : IsSupermodular J)
    {c : ℝ} (hc : 0 ≤ c) :
    IsSupermodular (fun A ↦ c * J A) := by
  rw [isSupermodular_iff_union_inter] at hJ ⊢
  intro A B
  have h := mul_le_mul_of_nonneg_left (hJ A B) hc
  linarith

/-- Dividing a real-valued supermodular function by a nonnegative constant preserves
supermodularity. -/
theorem IsSupermodular.div_nonneg_right {J : Finset α → ℝ} (hJ : IsSupermodular J)
    {c : ℝ} (hc : 0 ≤ c) :
    IsSupermodular (fun A ↦ J A / c) := by
  have heq : (fun A ↦ J A / c) = (fun A ↦ c⁻¹ * J A) := by
    ext A
    rw [div_eq_inv_mul]
  rw [heq]
  exact hJ.mul_nonneg_left (inv_nonneg.mpr hc)

/-- Lower truncation `fun A ↦ max (J A) ξ` preserves supermodularity for antitone supermodular
functions (`main.tex:262`), proved directly via
`Cslib.Algorithms.Lean.Submodular.IsSubmodular.min_const`. -/
theorem IsSupermodular.max_const [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {J : Finset α → β} (hJ : IsSupermodular J) (hanti : Antitone J) (ξ : β) :
    IsSupermodular (fun A ↦ max (J A) ξ) := by
  rw [isSupermodular_iff_neg_isSubmodular] at hJ ⊢
  have hmono : Monotone (fun S ↦ -J S) := fun S T hST ↦ neg_le_neg (hanti hST)
  have heq : (fun S ↦ -max (J S) ξ) = (fun S ↦ min (-J S) (-ξ)) := by
    ext S
    rcases le_total (J S) ξ with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  rw [heq]
  exact hJ.min_const hmono (-ξ)

end Supermodularity

/-- Lower truncation `fun A ↦ max (J A) ξ` preserves antitonicity (`main.tex:262`). -/
theorem antitone_max_const {α β : Type*} [LinearOrder β] {J : Finset α → β}
    (hanti : Antitone J) (ξ : β) :
    Antitone (fun A ↦ max (J A) ξ) :=
  fun _ _ hAB ↦ max_le_max_right ξ (hanti hAB)

/-! ## Lemma 1: The maximum of supermodular functions is not supermodular (Appendix A) -/

section MaxNotSupermodular

variable {α ι : Type*} [Fintype ι]

/-- Pointwise maximum `max_j J_j(A)` over a nonempty finite family of tasks. -/
def maxCost [Nonempty ι] (J : ι → Finset α → ℝ) (A : Finset α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ J j A)

/-- Characterization of `maxCost J A ≤ ξ`. -/
theorem maxCost_le_iff [Nonempty ι] (J : ι → Finset α → ℝ) (A : Finset α) (ξ : ℝ) :
    maxCost J A ≤ ξ ↔ ∀ j : ι, J j A ≤ ξ := by
  simp only [maxCost, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Each task cost is bounded above by `maxCost`. -/
theorem le_maxCost [Nonempty ι] (J : ι → Finset α → ℝ) (A : Finset α) (j : ι) :
    J j A ≤ maxCost J A :=
  Finset.le_sup' (fun k ↦ J k A) (Finset.mem_univ j)

/-- Existence of a task attaining `maxCost`. -/
theorem exists_eq_maxCost [Nonempty ι] (J : ι → Finset α → ℝ) (A : Finset α) :
    ∃ j : ι, J j A = maxCost J A := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ J k A)
  exact ⟨j, hj.symm⟩

/-- Pointwise maximum of antitone functions is antitone (`main.tex:373`). -/
theorem antitone_maxCost [Nonempty ι] {J : ι → Finset α → ℝ} (hanti : ∀ j, Antitone (J j)) :
    Antitone (maxCost J) := by
  intro A B hAB
  rw [maxCost_le_iff]
  intro j
  exact (hanti j hAB).trans (le_maxCost J A j)

/-- Specialization of `maxCost` to a two-task family `Fin 2 → Finset α → ℝ`. -/
theorem maxCost_fin2 (J : Fin 2 → Finset α → ℝ) (A : Finset α) :
    maxCost J A = max (J 0 A) (J 1 A) := by
  refine le_antisymm ?_ (max_le (le_maxCost J A 0) (le_maxCost J A 1))
  rw [maxCost_le_iff]
  intro j
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- General witness criterion reproducing the proof of Appendix A, Lemma 1
(`\label{supermod_lemma}`, `main.tex:423-432`): if adding `x` to `A` does not change
`max_j J_j(A)`, while adding `x` to a superset `B ⊇ A` strictly decreases `max_j J_j(B)`,
then `max_j J_j` is not supermodular. -/
theorem not_isSupermodular_maxCost_of_witness [DecidableEq α] [Nonempty ι] {J : ι → Finset α → ℝ}
    {A B : Finset α} {x : α} (hAB : A ⊆ B) (hxB : x ∉ B)
    (hA : maxCost J (insert x A) = maxCost J A)
    (hB : maxCost J (insert x B) < maxCost J B) :
    ¬ IsSupermodular (maxCost J) := by
  intro hsup
  have hineq := hsup x hAB hxB
  simp only [marginalDecrease, hA, sub_self] at hineq
  linarith

/-- **Appendix A, Lemma 1** (`\label{supermod_lemma}`, `main.tex:423-432`): the pointwise maximum
of a finite set of (even antitone, positive integer-valued) supermodular functions need not be
supermodular. -/
theorem exists_not_isSupermodular_maxCost :
    ∃ J : Fin 2 → Finset (Fin 2) → ℝ,
      (∀ j, IsSupermodular (J j)) ∧
      (∀ j, Antitone (J j)) ∧
      (∀ j A, ∃ n : ℕ, 1 ≤ n ∧ J j A = n) ∧
      ¬ IsSupermodular (maxCost J) := by
  let J : Fin 2 → Finset (Fin 2) → ℝ := fun j A ↦
    if j.val = 0 then (if (0 : Fin 2) ∈ A then 1 else 2)
    else (if (1 : Fin 2) ∈ A then 1 else 3)
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [isSupermodular_iff_union_inter]
    intro A B
    fin_cases j
    · by_cases h0A : (0 : Fin 2) ∈ A <;> by_cases h0B : (0 : Fin 2) ∈ B <;>
        simp only [J, Finset.mem_union, Finset.mem_inter, h0A, h0B,
          or_true, or_false, and_true, and_false, ↓reduceIte] <;> norm_num
    · by_cases h1A : (1 : Fin 2) ∈ A <;> by_cases h1B : (1 : Fin 2) ∈ B <;>
        simp only [J, one_ne_zero, Finset.mem_union, Finset.mem_inter, h1A, h1B,
          or_true, or_false, and_true, and_false, ↓reduceIte] <;> norm_num
  · intro j A B hAB
    fin_cases j
    · by_cases h0A : (0 : Fin 2) ∈ A
      · simp [J, h0A, hAB h0A]
      · by_cases h0B : (0 : Fin 2) ∈ B <;> simp [J, h0A, h0B]
    · by_cases h1A : (1 : Fin 2) ∈ A
      · simp [J, h1A, hAB h1A]
      · by_cases h1B : (1 : Fin 2) ∈ B <;> simp [J, h1A, h1B]
  · intro j A
    fin_cases j
    · dsimp only [J]
      simp only [↓reduceIte]
      split_ifs
      · exact ⟨1, le_rfl, by norm_num⟩
      · exact ⟨2, by omega, by norm_num⟩
    · dsimp only [J]
      simp only [one_ne_zero, ↓reduceIte]
      split_ifs
      · exact ⟨1, le_rfl, by norm_num⟩
      · exact ⟨3, by omega, by norm_num⟩
  · have hmax_eq : ∀ S : Finset (Fin 2), maxCost J S = max (J 0 S) (J 1 S) := fun S ↦ by
      unfold maxCost
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      simp [huniv]
    refine not_isSupermodular_maxCost_of_witness (A := ∅) (B := {1}) (x := 0)
      (Finset.empty_subset _) (by decide) ?_ ?_
    · rw [hmax_eq, hmax_eq]
      norm_num [J]
    · rw [hmax_eq, hmax_eq]
      norm_num [J]

end MaxNotSupermodular

/-! ## First-come first-to-serve expected-minimum cost function (`main.tex:216, 327`) -/

section ExpectedMinCost

variable {α τ Ω : Type*} [DecidableEq α] [DecidableEq τ]

/-- Agents assigned to task `j` by an edge set `A : Finset (α × τ)`. -/
def assignedAgents (A : Finset (α × τ)) (j : τ) : Finset α :=
  (A.filter fun e ↦ e.2 = j).image Prod.fst

/-- Membership characterization for `assignedAgents`. -/
theorem mem_assignedAgents_iff {A : Finset (α × τ)} {j : τ} {i : α} :
    i ∈ assignedAgents A j ↔ (i, j) ∈ A := by
  simp only [assignedAgents, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨i, j, ⟨h, rfl⟩, rfl⟩

/-- `assignedAgents` is monotone in the edge set `A`. -/
theorem assignedAgents_mono {A B : Finset (α × τ)} (hAB : A ⊆ B) (j : τ) :
    assignedAgents A j ⊆ assignedAgents B j := by
  intro i hi
  exact mem_assignedAgents_iff.mpr (hAB (mem_assignedAgents_iff.mp hi))

/-- `assignedAgents` preserves finite unions. -/
theorem assignedAgents_union (A B : Finset (α × τ)) (j : τ) :
    assignedAgents (A ∪ B) j = assignedAgents A j ∪ assignedAgents B j := by
  ext i
  simp only [Finset.mem_union, mem_assignedAgents_iff]

/-- `assignedAgents` distributes over inserting an edge `(i, k)`. -/
theorem assignedAgents_insert (A : Finset (α × τ)) (i : α) (k j : τ) :
    assignedAgents (insert (i, k) A) j =
      if k = j then insert i (assignedAgents A j) else assignedAgents A j := by
  split_ifs with hkj
  · subst hkj
    ext a
    simp only [mem_assignedAgents_iff, Finset.mem_insert, Prod.mk.injEq, and_true]
  · ext a
    simp only [mem_assignedAgents_iff, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact absurd h.symm hkj
      · exact h
    · exact Or.inr

/-- Deterministic minimum cost over a nonempty finite set of agents satisfies diminishing
marginal decrease. -/
private theorem inf'_sub_inf'_insert_antitone (c : α → ℝ) {S T : Finset α}
    (hST : S ⊆ T) (hS : S.Nonempty) (i : α) :
    T.inf' (hS.mono hST) c - (insert i T).inf' (hS.mono (hST.trans (Finset.subset_insert i T))) c ≤
      S.inf' hS c - (insert i S).inf' (hS.mono (Finset.subset_insert i S)) c := by
  have hTS : T.inf' (hS.mono hST) c ≤ S.inf' hS c := Finset.inf'_mono c hST hS
  rw [Finset.inf'_insert (hS.mono hST) c, Finset.inf'_insert hS c]
  rcases le_total (c i) (T.inf' (hS.mono hST) c) with h1 | h1
  · have h2 : c i ≤ S.inf' hS c := h1.trans hTS
    rw [min_eq_left h1, min_eq_left h2]
    linarith
  · rw [min_eq_right h1, sub_self]
    exact sub_nonneg.mpr (min_le_right (c i) (S.inf' hS c))

/-- Deterministic minimum cost over the agents assigned to task `j` in `A ∪ O`, given that every
task already has at least one agent in the initial assignment `O`. -/
def detMinCost (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (c : α → τ → ℝ) (j : τ) (A : Finset (α × τ)) : ℝ :=
  (assignedAgents (A ∪ O) j).inf'
    ((hO j).mono (assignedAgents_mono Finset.subset_union_right j))
    (fun i ↦ c i j)

/-- Upper bound for `detMinCost`: any agent assigned to `j` in `A ∪ O` bounds `detMinCost` above. -/
theorem detMinCost_le (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (c : α → τ → ℝ) (j : τ) (A : Finset (α × τ)) {i : α} (hi : (i, j) ∈ A ∪ O) :
    detMinCost O hO c j A ≤ c i j :=
  Finset.inf'_le (fun a ↦ c a j) (mem_assignedAgents_iff.mpr hi)

/-- Lower bound for `detMinCost`: if every agent assigned to `j` in `A ∪ O` has cost at least `b`,
then `b ≤ detMinCost`. -/
theorem le_detMinCost (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (c : α → τ → ℝ) (j : τ) (A : Finset (α × τ)) {b : ℝ}
    (hb : ∀ i, (i, j) ∈ A ∪ O → b ≤ c i j) :
    b ≤ detMinCost O hO c j A :=
  Finset.le_inf' _ _ fun i hi ↦ hb i (mem_assignedAgents_iff.mp hi)

/-- Deterministic minimum task cost is antitone in the redundant assignment `A`. -/
theorem antitone_detMinCost (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (c : α → τ → ℝ) (j : τ) :
    Antitone (detMinCost O hO c j) := by
  intro A B hAB
  exact Finset.inf'_mono (fun i ↦ c i j)
    (assignedAgents_mono (Finset.union_subset_union_left hAB) j)
    ((hO j).mono (assignedAgents_mono Finset.subset_union_right j))

/-- Deterministic minimum task cost is supermodular in the redundant assignment `A`. -/
theorem isSupermodular_detMinCost (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (c : α → τ → ℝ) (j : τ) :
    IsSupermodular (detMinCost O hO c j) := by
  intro A B e hAB _
  rcases e with ⟨i, k⟩
  simp only [marginalDecrease, detMinCost, Finset.insert_union, assignedAgents_insert]
  split_ifs with hkj
  · subst hkj
    exact inf'_sub_inf'_insert_antitone (fun a ↦ c a k)
      (assignedAgents_mono (Finset.union_subset_union_left hAB) k)
      ((hO k).mono (assignedAgents_mono Finset.subset_union_right k)) i
  · simp only [sub_self, le_rfl]

/-- First-come first-to-serve expected minimum waiting time (`main.tex:216, 327`) over a finite
probability space `(Ω, p)`: `J_j(A) = ∑ ω, p ω * min_{(i, j) ∈ A ∪ O} C_{i,j}(ω)`. -/
def expectedMinCost [Fintype Ω] (O : Finset (α × τ)) (hO : ∀ j, (assignedAgents O j).Nonempty)
    (p : Ω → ℝ) (C : Ω → α → τ → ℝ) (j : τ) (A : Finset (α × τ)) : ℝ :=
  ∑ ω : Ω, p ω * detMinCost O hO (C ω) j A

/-- Expansion of `expectedMinCost` as a finite weighted sum of deterministic minimum costs. -/
theorem expectedMinCost_eq_sum [Fintype Ω] (O : Finset (α × τ))
    (hO : ∀ j, (assignedAgents O j).Nonempty) (p : Ω → ℝ) (C : Ω → α → τ → ℝ) (j : τ)
    (A : Finset (α × τ)) :
    expectedMinCost O hO p C j A = ∑ ω : Ω, p ω * detMinCost O hO (C ω) j A := by
  rfl

/-- Expected-minimum task cost is antitone when probabilities are nonnegative (`main.tex:216`). -/
theorem antitone_expectedMinCost [Fintype Ω] (O : Finset (α × τ))
    (hO : ∀ j, (assignedAgents O j).Nonempty) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (C : Ω → α → τ → ℝ) (j : τ) :
    Antitone (expectedMinCost O hO p C j) := by
  intro A B hAB
  exact Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (antitone_detMinCost O hO (C ω) j hAB) (hp ω)

/-- Expected-minimum task cost is supermodular for arbitrary (possibly correlated) cost
distributions with nonnegative probabilities (`main.tex:216, 327`). -/
theorem isSupermodular_expectedMinCost [Fintype Ω] (O : Finset (α × τ))
    (hO : ∀ j, (assignedAgents O j).Nonempty) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (C : Ω → α → τ → ℝ) (j : τ) :
    IsSupermodular (expectedMinCost O hO p C j) := by
  refine isSupermodular_sum Finset.univ fun ω _ ↦ ?_
  exact (isSupermodular_detMinCost O hO (C ω) j).mul_nonneg_left (hp ω)

/-- Strictly positive edge costs yield strictly positive expected-minimum task costs. -/
theorem expectedMinCost_pos [Fintype Ω] (O : Finset (α × τ))
    (hO : ∀ j, (assignedAgents O j).Nonempty) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp_sum : ∑ ω : Ω, p ω = 1) {C : Ω → α → τ → ℝ}
    (hC : ∀ ω i j, 0 < C ω i j) (j : τ) (A : Finset (α × τ)) :
    0 < expectedMinCost O hO p C j A := by
  have hex : ∃ ω : Ω, 0 < p ω := by
    by_contra hall
    push Not at hall
    have hzero : ∑ ω : Ω, p ω = 0 :=
      Finset.sum_eq_zero fun ω _ ↦ le_antisymm (hall ω) (hp ω)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  have hdet_pos : ∀ ω, 0 < detMinCost O hO (C ω) j A := fun ω ↦ by
    unfold detMinCost
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hC ω i j
  exact Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hp ω) (hdet_pos ω).le)
    ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (hdet_pos ω₀)⟩

end ExpectedMinCost

/-- Redundant assignments never worsen either the average task cost or the maximum task cost
(`main.tex:373`). -/
theorem avg_and_max_improve_of_antitone {α τ : Type*} [Fintype τ] [Nonempty τ]
    {J : τ → Finset (α × τ) → ℝ} (hanti : ∀ j, Antitone (J j)) (A : Finset (α × τ)) :
    (∑ j : τ, J j A) / Fintype.card τ ≤ (∑ j : τ, J j ∅) / Fintype.card τ ∧
      maxCost J A ≤ maxCost J ∅ := by
  refine ⟨?_, antitone_maxCost hanti (Finset.empty_subset A)⟩
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ hanti j (Finset.empty_subset A))
    (Nat.cast_nonneg _)

end Papers.arxiv_2102_06265
