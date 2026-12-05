module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José C. Rosales, M. B. Branco, Márcio A.
   Traesel, "Numerical semigroups with concentration two", arXiv:2103.16723,
   https://arxiv.org/abs/2103.16723. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_16723.Wilf

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Rooted Tree of Elementary Numerical Semigroups with Concentration Two

Formalization of the second part of Section 4 of José C. Rosales, M. B. Branco, and
Márcio A. Traesel, "Numerical semigroups with concentration two" (`arXiv:2103.16723`), in Lean with
standard axioms.

## Main declarations

- **Elementary concentration-two families and subset parametrization**:
  `elemConcTwoFixedMult`, `elemConcTwoFixedMult_def`, `mem_elemConcTwoFixedMult_iff`,
  `elemConcLeTwoFixedMult`, `elemConcLeTwoFixedMult_def`, `mem_elemConcLeTwoFixedMult_iff`,
  `halfLineSemigroup_mem_elemConcLeTwoFixedMult`, `elemFromSubset`, `elemFromSubset_def`,
  `mem_elemFromSubset_iff`, `coe_elemFromSubset_of_subset`, `numericalMultiplicity_elemFromSubset`,
  `isElementaryNumerical_elemFromSubset`, `eq_elemFromSubset_of_isElementaryNumerical`,
  `isElementaryNumerical_and_multiplicity_iff_exists_subset_Icc`.
- **Iterated Frobenius insertion and the rooted tree**:
  `elemConcLeTwoFixedMult_eq_union`, `insertFrobenius_mem_elemConcLeTwoFixedMult`,
  `insertFrobIter_mem_elemConcLeTwoFixedMult`, `exists_insertFrobIter_eq_halfLineSemigroup_elem`,
  `elemConcLeTwoTreeDigraph`, `elemConcLeTwoTreeDigraph_def`, `elemConcLeTwoTreeDigraph_adj`,
  `elemConcLeTwoTreeDigraph_adj_iff`, `eraseMinGen_mem_elemConcLeTwoFixedMult`,
  `isStrictRootedInTree_elemConcLeTwoTreeDigraph`, `isRootedInTree_elemConcLeTwoTreeDigraph`,
  `isRootedTree_reverse_elemConcLeTwoTreeDigraph`,
  `isTree_toSimpleGraphInclusive_elemConcLeTwoTreeDigraph`,
  `inTreeDepth_elemConcLeTwoTreeDigraph`, `mem_childrenSet_elemConcLeTwoTreeDigraph_iff`,
  `coe_childrenSet_elemConcLeTwoTreeDigraph`.
- **Explicit tree for multiplicity four**: `elemConcLeTwoFixedMult_four_eq`,
  `example_twentyfive_tree_four`, `prop_twentyfour_typo_witness`.

## Source correspondence

- `\label{S4}` (Section 4, part 2):
  - Elementary concentration-two families (`lines 396–408`): `elemConcTwoFixedMult`,
    `elemConcTwoFixedMult_def`, `mem_elemConcTwoFixedMult_iff`, `elemConcLeTwoFixedMult`,
    `elemConcLeTwoFixedMult_def`, `mem_elemConcLeTwoFixedMult_iff`,
    `halfLineSemigroup_mem_elemConcLeTwoFixedMult`.
  - `\label{21}`: `elemFromSubset`, `elemFromSubset_def`, `mem_elemFromSubset_iff`,
    `coe_elemFromSubset_of_subset`, `numericalMultiplicity_elemFromSubset`,
    `isElementaryNumerical_elemFromSubset`, `eq_elemFromSubset_of_isElementaryNumerical`,
    `isElementaryNumerical_and_multiplicity_iff_exists_subset_Icc`.
  - `\label{22}`–`\label{23}`: `elemConcLeTwoFixedMult_eq_union`,
    `insertFrobenius_mem_elemConcLeTwoFixedMult`, `insertFrobIter_mem_elemConcLeTwoFixedMult`,
    `exists_insertFrobIter_eq_halfLineSemigroup_elem`.
  - `\label{24}`: `elemConcLeTwoTreeDigraph`, `elemConcLeTwoTreeDigraph_def`,
    `elemConcLeTwoTreeDigraph_adj`, `elemConcLeTwoTreeDigraph_adj_iff`,
    `eraseMinGen_mem_elemConcLeTwoFixedMult`, `isStrictRootedInTree_elemConcLeTwoTreeDigraph`,
    `isRootedInTree_elemConcLeTwoTreeDigraph`, `isRootedTree_reverse_elemConcLeTwoTreeDigraph`,
    `isTree_toSimpleGraphInclusive_elemConcLeTwoTreeDigraph`,
    `inTreeDepth_elemConcLeTwoTreeDigraph`, `mem_childrenSet_elemConcLeTwoTreeDigraph_iff`,
    `coe_childrenSet_elemConcLeTwoTreeDigraph`, `prop_twentyfour_typo_witness`.
  - `\label{25}`: `elemConcLeTwoFixedMult_four_eq`, `example_twentyfive_tree_four`.

## Formalization Notes

- In Proposition 24 (`\label{24}`, `main.tex`, line 441), the lower
  bound on the minimal generator `x` is printed as `F(T) + 2 ≤ x` with an unbound `T`; comparing
  with Proposition 8 (`\label{8}`, line 233) and the proof structure, this is a typographical slip
  for `F(S) + 2 ≤ x` (since for `T = S \ {x}` one has `F(T) = x`, witnessed explicitly on
  `S = ⟨4, 5, 6, 7⟩` and `T = ⟨4, 6, 7, 9⟩` by `prop_twentyfour_typo_witness`). We formalize the
  intended condition `S.1.numericalFrobenius + 2 ≤ (x : ℤ)`.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section SectionFourElementaryConcTwo

/-- Elementary numerical semigroups with concentration `2` and multiplicity `m` (`EC₂[m]`). -/
def elemConcTwoFixedMult (m : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S ∈ concTwoFixedMult m ∧ IsElementaryNumerical S}

/-- Definitional unfolding of `elemConcTwoFixedMult`. -/
lemma elemConcTwoFixedMult_def (m : ℕ) :
    elemConcTwoFixedMult m = {S | S ∈ concTwoFixedMult m ∧ IsElementaryNumerical S} := rfl

/-- Membership characterization of `elemConcTwoFixedMult`. -/
@[simp, grind =]
theorem mem_elemConcTwoFixedMult_iff {m : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ elemConcTwoFixedMult m ↔ S ∈ concTwoFixedMult m ∧ IsElementaryNumerical S := .rfl

/-- The set `EC₂≤[m]` of elementary numerical semigroups with concentration at most `2` and
multiplicity `m`. -/
def elemConcLeTwoFixedMult (m : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S ∈ concLeTwoFixedMult m ∧ IsElementaryNumerical S}

/-- Definitional unfolding of `elemConcLeTwoFixedMult`. -/
lemma elemConcLeTwoFixedMult_def (m : ℕ) :
    elemConcLeTwoFixedMult m = {S | S ∈ concLeTwoFixedMult m ∧ IsElementaryNumerical S} := rfl

/-- Membership characterization of `elemConcLeTwoFixedMult`. -/
@[simp, grind =]
theorem mem_elemConcLeTwoFixedMult_iff {m : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ elemConcLeTwoFixedMult m ↔ S ∈ concLeTwoFixedMult m ∧ IsElementaryNumerical S := .rfl

/-- For `0 < m`, `halfLineSemigroup m ∈ elemConcLeTwoFixedMult m`. -/
theorem halfLineSemigroup_mem_elemConcLeTwoFixedMult {m : ℕ} (hm : 0 < m) :
    halfLineSemigroup m ∈ elemConcLeTwoFixedMult m :=
  ⟨halfLineSemigroup_mem_concLeTwoFixedMult hm, isElementaryNumerical_halfLineSemigroup m⟩

/-- The elementary numerical semigroup `{0, m} ∪ (A ∩ [m + 1, 2m - 1]) ∪ [2m, ∞)`. -/
def elemFromSubset (m : ℕ) (A : Set ℕ) : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ n = m ∨ (n ∈ A ∧ m + 1 ≤ n ∧ n ≤ 2 * m - 1) ∨ 2 * m ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa using ha
      · rcases ha with rfl | rfl | ⟨_, _, _⟩ | _ <;> rcases hb with rfl | rfl | ⟨_, _, _⟩ | _ <;>
          first | exact absurd rfl ha0 | exact absurd rfl hb0 |
            exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Definitional carrier unfolding of `elemFromSubset`. -/
lemma elemFromSubset_def (m : ℕ) (A : Set ℕ) :
    (elemFromSubset m A : Set ℕ) =
      {n | n = 0 ∨ n = m ∨ (n ∈ A ∧ m + 1 ≤ n ∧ n ≤ 2 * m - 1) ∨ 2 * m ≤ n} := rfl

/-- Membership characterization of `elemFromSubset`. -/
@[simp, grind =]
theorem mem_elemFromSubset_iff {m : ℕ} {A : Set ℕ} {n : ℕ} :
    n ∈ elemFromSubset m A ↔
      n = 0 ∨ n = m ∨ (n ∈ A ∧ m + 1 ≤ n ∧ n ≤ 2 * m - 1) ∨ 2 * m ≤ n := .rfl

/-- When `A ⊆ Set.Icc (m + 1) (2 * m - 1)`, `elemFromSubset m A` has underlying set
`{0, m} ∪ A ∪ Set.Ici (2 * m)`. -/
theorem coe_elemFromSubset_of_subset {m : ℕ} {A : Set ℕ}
    (hA : A ⊆ Set.Icc (m + 1) (2 * m - 1)) :
    (elemFromSubset m A : Set ℕ) = ({0, m} : Set ℕ) ∪ A ∪ Set.Ici (2 * m) := by
  ext n
  simp only [SetLike.mem_coe, mem_elemFromSubset_iff, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_Ici]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨hnA, -, -⟩ | h2m)
    exacts [Or.inl (Or.inl (Or.inl rfl)), Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inr hnA),
      Or.inr h2m]
  · rintro (((rfl | rfl) | hnA) | h2m)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl ⟨hnA, (hA hnA).1, (hA hnA).2⟩)), Or.inr (Or.inr (Or.inr h2m))]

/-- For `2 ≤ m` and any `A : Set ℕ`, `elemFromSubset m A` has multiplicity `m`. -/
theorem numericalMultiplicity_elemFromSubset {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    (elemFromSubset m A).numericalMultiplicity = m := by
  have hnum : (elemFromSubset m A).IsNumericalSemigroup :=
    isNumericalSemigroup_of_forall_ge (2 * m) fun _ hn ↦
      mem_elemFromSubset_iff.mpr (Or.inr (Or.inr (Or.inr hn)))
  refine numericalMultiplicity_eq_of_forall_mem_imp hnum
    (mem_elemFromSubset_iff.mpr (Or.inr (Or.inl rfl))) (by omega) fun n hn hn0 ↦ ?_
  rw [mem_elemFromSubset_iff] at hn
  omega

/-- For `2 ≤ m` and any `A : Set ℕ`, `elemFromSubset m A` is an elementary numerical semigroup. -/
theorem isElementaryNumerical_elemFromSubset {m : ℕ} (hm : 2 ≤ m) (A : Set ℕ) :
    IsElementaryNumerical (elemFromSubset m A) := by
  have hnum : (elemFromSubset m A).IsNumericalSemigroup :=
    isNumericalSemigroup_of_forall_ge (2 * m) fun _ hn ↦
      mem_elemFromSubset_iff.mpr (Or.inr (Or.inr (Or.inr hn)))
  have hcond : (elemFromSubset m A).numericalConductor ≤ 2 * m :=
    (numericalConductor_le_iff hnum).mpr fun _ hn ↦
      mem_elemFromSubset_iff.mpr (Or.inr (Or.inr (Or.inr hn)))
  have h1 := numericalFrobenius_add_one (elemFromSubset m A)
  rw [isElementaryNumerical_iff, numericalMultiplicity_elemFromSubset hm A]
  exact ⟨hnum, by omega⟩

/-- Every elementary numerical semigroup `S` of multiplicity `m` equals
`elemFromSubset m ((S : Set ℕ) ∩ Set.Icc (m + 1) (2 * m - 1))`. -/
theorem eq_elemFromSubset_of_isElementaryNumerical {S : AddSubmonoid ℕ}
    (hS : IsElementaryNumerical S) {m : ℕ} (hmS : S.numericalMultiplicity = m) :
    S = elemFromSubset m ((S : Set ℕ) ∩ Set.Icc (m + 1) (2 * m - 1)) := by
  rcases isElementaryNumerical_iff.mp hS with ⟨hnum, hF⟩
  have hm_mem : m ∈ S := hmS ▸ numericalMultiplicity_mem hnum
  have hm_pos : 0 < m := hmS ▸ numericalMultiplicity_pos hnum
  ext n
  rw [mem_elemFromSubset_iff, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Icc]
  refine ⟨fun hnS ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · have hmn : m ≤ n := hmS ▸ numericalMultiplicity_le hnS (Nat.pos_of_ne_zero hn0)
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · rcases lt_or_ge n (2 * m) with hn2m | hn2m
        · exact Or.inr (Or.inr (Or.inl ⟨⟨hnS, by omega, by omega⟩, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr hn2m))
  · rintro (rfl | rfl | ⟨⟨hnS, _⟩, _, _⟩ | hn2m)
    exacts [S.zero_mem, hm_mem, hnS, mem_of_numericalFrobenius_lt hnum (by omega)]

/-- For `2 ≤ m`, an additive submonoid `S` of `ℕ` is an elementary numerical semigroup of
multiplicity `m` if and only if `S = elemFromSubset m A` for some subset
`A ⊆ Set.Icc (m + 1) (2 * m - 1)`. -/
theorem isElementaryNumerical_and_multiplicity_iff_exists_subset_Icc {m : ℕ} (hm : 2 ≤ m)
    {S : AddSubmonoid ℕ} :
    IsElementaryNumerical S ∧ S.numericalMultiplicity = m ↔
      ∃ A ⊆ Set.Icc (m + 1) (2 * m - 1), S = elemFromSubset m A := by
  refine ⟨fun ⟨hS, hmS⟩ ↦ ⟨(S : Set ℕ) ∩ Set.Icc (m + 1) (2 * m - 1), Set.inter_subset_right,
    eq_elemFromSubset_of_isElementaryNumerical hS hmS⟩, ?_⟩
  rintro ⟨A, -, rfl⟩
  exact ⟨isElementaryNumerical_elemFromSubset hm A, numericalMultiplicity_elemFromSubset hm A⟩

/-- For `2 ≤ m`, `elemConcLeTwoFixedMult m` is the union of `elemConcTwoFixedMult m` and the
singleton `{halfLineSemigroup m}`. -/
theorem elemConcLeTwoFixedMult_eq_union {m : ℕ} (hm : 2 ≤ m) :
    elemConcLeTwoFixedMult m = elemConcTwoFixedMult m ∪ {halfLineSemigroup m} := by
  ext S
  simp only [mem_elemConcLeTwoFixedMult_iff, Set.mem_union, mem_elemConcTwoFixedMult_iff,
    Set.mem_singleton_iff]
  have hconc := Set.ext_iff.mp (concLeTwoFixedMult_eq_union hm) S
  simp only [Set.mem_union, Set.mem_singleton_iff] at hconc
  refine ⟨fun ⟨hS_le, hS_el⟩ ↦ (hconc.mp hS_le).imp (fun h ↦ ⟨h, hS_el⟩) id, ?_⟩
  rintro (⟨hS_eq, hS_el⟩ | rfl)
  exacts [⟨hconc.mpr (Or.inl hS_eq), hS_el⟩,
    ⟨hconc.mpr (Or.inr rfl), isElementaryNumerical_halfLineSemigroup m⟩]

/-- Adjoining the Frobenius number of any `S ∈ elemConcTwoFixedMult m` (`2 ≤ m`) produces an
element of `elemConcLeTwoFixedMult m`. -/
theorem insertFrobenius_mem_elemConcLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ elemConcTwoFixedMult m) : S.insertFrobenius ∈ elemConcLeTwoFixedMult m := by
  obtain ⟨hS_c2, hS_el⟩ := mem_elemConcTwoFixedMult_iff.mp hS
  have hS_ins := insertFrobenius_mem_concLeTwoFixedMult hm hS_c2
  have hne : S ≠ ⊤ := fun htop ↦ by
    have hm1 := hS_c2.2.2
    rw [htop, numericalMultiplicity_top] at hm1
    omega
  have hF_lt := numericalFrobenius_insertFrobenius_lt hS_c2.1 hne
  refine ⟨hS_ins, hS_ins.1, ?_⟩
  rw [hS_ins.2.2]
  have hF_S := hS_el.2
  rw [hS_c2.2.2] at hF_S
  exact hF_lt.trans hF_S

/-- Every iterate `insertFrobIter m S n` starting in `elemConcLeTwoFixedMult m` stays inside
`elemConcLeTwoFixedMult m`. -/
theorem insertFrobIter_mem_elemConcLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ elemConcLeTwoFixedMult m) :
    ∀ n : ℕ, insertFrobIter m S n ∈ elemConcLeTwoFixedMult m := by
  classical
  intro n
  induction n with
  | zero => exact hS
  | succ n ih =>
    by_cases hhalf : insertFrobIter m S n = halfLineSemigroup m
    · rw [insertFrobIter_succ_of_eq hhalf]
      exact halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)
    · rw [insertFrobIter_succ_of_ne hhalf]
      rw [elemConcLeTwoFixedMult_eq_union hm] at ih
      exact insertFrobenius_mem_elemConcLeTwoFixedMult hm (ih.resolve_right hhalf)

/-- Iterated Frobenius insertion from any `S ∈ elemConcLeTwoFixedMult m` (`2 ≤ m`) eventually
reaches `halfLineSemigroup m`. -/
theorem exists_insertFrobIter_eq_halfLineSemigroup_elem {m : ℕ} (hm : 2 ≤ m)
    {S : AddSubmonoid ℕ} (hS : S ∈ elemConcLeTwoFixedMult m) :
    ∃ k : ℕ, insertFrobIter m S k = halfLineSemigroup m :=
  exists_insertFrobIter_eq_halfLineSemigroup hm hS.1

/-- The parent-oriented digraph on `elemConcLeTwoFixedMult m`, with an arc `S → T` whenever `T`
(embedded in `ℤ`) equals `S` with `S.numericalFrobenius` adjoined. -/
def elemConcLeTwoTreeDigraph (m : ℕ) :
    Digraph {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m} where
  Adj S T :=
    (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
      insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ))

/-- Definitional unfolding of `elemConcLeTwoTreeDigraph`. -/
lemma elemConcLeTwoTreeDigraph_def (m : ℕ) :
    elemConcLeTwoTreeDigraph m = ⟨fun S T ↦
      (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
        insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ))⟩ :=
  rfl

/-- Adjacency characterization for `elemConcLeTwoTreeDigraph`. -/
@[simp, grind =]
theorem elemConcLeTwoTreeDigraph_adj {m : ℕ}
    (S T : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m}) :
    (elemConcLeTwoTreeDigraph m).Adj S T ↔
      (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
        insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ)) :=
  .rfl

/-- For `2 ≤ m`, adjacency `S → T` in `elemConcLeTwoTreeDigraph m` holds if and only if
`S.1 ≠ halfLineSemigroup m` and `T.1 = S.1.insertFrobenius`. -/
theorem elemConcLeTwoTreeDigraph_adj_iff {m : ℕ} (hm : 2 ≤ m)
    {S T : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m}} :
    (elemConcLeTwoTreeDigraph m).Adj S T ↔
      S.1 ≠ halfLineSemigroup m ∧ T.1 = S.1.insertFrobenius := by
  have hAdj := concLeTwoTreeDigraph_adj_iff hm (S := ⟨S.1, S.2.1⟩) (T := ⟨T.1, T.2.1⟩)
  rw [elemConcLeTwoTreeDigraph_adj]
  rwa [concLeTwoTreeDigraph_adj] at hAdj

/-- Erasing a minimal generator `x` satisfying `S.numericalFrobenius + 2 ≤ x ≤ 2 * m - 1` from
`S ∈ elemConcLeTwoFixedMult m` (`2 ≤ m`) produces an element of `elemConcLeTwoFixedMult m`. -/
theorem eraseMinGen_mem_elemConcLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ elemConcLeTwoFixedMult m) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hge : S.numericalFrobenius + 2 ≤ (x : ℤ)) (hxle : x ≤ 2 * m - 1) :
    S.eraseMinGen x ∈ elemConcLeTwoFixedMult m := by
  have hconc := eraseMinGen_mem_concLeTwoFixedMult hm hS.1 hx hge
  refine ⟨hconc, hconc.1, ?_⟩
  rw [numericalFrobenius_eraseMinGen_of_gt hS.1.1 hx (by omega), hconc.2.2]
  omega

private lemma elemConcLeTwoTreeDigraph_parent_spec {m : ℕ} (hm : 2 ≤ m) :
    let r : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m} :=
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)⟩
    let parent : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m} →
        {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m} :=
      fun S ↦ ⟨insertFrobIter m S.1 1, insertFrobIter_mem_elemConcLeTwoFixedMult hm S.2 1⟩
    (∀ u v, (elemConcLeTwoTreeDigraph m).Adj u v ↔ u ≠ r ∧ parent u = v) ∧
      (∀ u, u ≠ r → (parent u).1.numericalGenus < u.1.numericalGenus) := by
  intro r parent
  refine ⟨fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [elemConcLeTwoTreeDigraph_adj_iff hm, Subtype.ext_iff]
    have hne : u ≠ r ↔ u.1 ≠ halfLineSemigroup m :=
      not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    refine ⟨fun ⟨hne1, hv⟩ ↦ ⟨hne.mpr hne1, ?_⟩, fun ⟨hne1, hv⟩ ↦ ⟨hne.mp hne1, ?_⟩⟩
    · change insertFrobIter m u.1 1 = v.1
      rw [insertFrobIter_succ_of_ne (by simpa using hne1)]
      exact hv.symm
    · have hne1' := hne.mp hne1
      change insertFrobIter m u.1 1 = v.1 at hv
      rw [insertFrobIter_succ_of_ne (by simpa using hne1')] at hv
      exact hv.symm
  · have hne1 : u.1 ≠ halfLineSemigroup m := fun h ↦ hu (Subtype.ext h)
    have htop : u.1 ≠ ⊤ := fun htop ↦ by
      have hm1 := u.2.1.2.2
      rw [htop, numericalMultiplicity_top] at hm1
      omega
    have hgen := numericalGenus_insertFrobenius u.2.1.1 htop
    change (insertFrobIter m u.1 1).numericalGenus < u.1.numericalGenus
    rw [insertFrobIter_succ_of_ne (by simpa using hne1), insertFrobIter_zero]
    omega

/-- For `2 ≤ m`, `elemConcLeTwoTreeDigraph m` is a strict rooted in-tree at
`halfLineSemigroup m`. -/
theorem isStrictRootedInTree_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (elemConcLeTwoTreeDigraph m).IsStrictRootedInTree
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)⟩ :=
  Digraph.isStrictRootedInTree_of_parentMap (elemConcLeTwoTreeDigraph m) _
    (fun S ↦ ⟨insertFrobIter m S.1 1, insertFrobIter_mem_elemConcLeTwoFixedMult hm S.2 1⟩)
    (fun S ↦ S.1.numericalGenus)
    (elemConcLeTwoTreeDigraph_parent_spec hm).1 (elemConcLeTwoTreeDigraph_parent_spec hm).2

/-- For `2 ≤ m`, `elemConcLeTwoTreeDigraph m` is a rooted in-tree at `halfLineSemigroup m`. -/
theorem isRootedInTree_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (elemConcLeTwoTreeDigraph m).IsRootedInTree
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)⟩ :=
  (isStrictRootedInTree_elemConcLeTwoTreeDigraph hm).isRootedInTree

/-- Reversing the arcs of `elemConcLeTwoTreeDigraph m` yields a `Digraph.IsRootedTree`. -/
theorem isRootedTree_reverse_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (elemConcLeTwoTreeDigraph m).reverse.IsRootedTree :=
  (isStrictRootedInTree_elemConcLeTwoTreeDigraph hm).isRootedTree_reverse

/-- The inclusive underlying simple graph of `elemConcLeTwoTreeDigraph m` is an undirected tree. -/
theorem isTree_toSimpleGraphInclusive_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (elemConcLeTwoTreeDigraph m).toSimpleGraphInclusive.IsTree :=
  (isStrictRootedInTree_elemConcLeTwoTreeDigraph hm).isTree_toSimpleGraphInclusive

/-- In `elemConcLeTwoTreeDigraph m`, the in-tree depth of `S` relative to `halfLineSemigroup m`
is `S.1.numericalGenus - (m - 1)`. -/
theorem inTreeDepth_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m}) :
    (elemConcLeTwoTreeDigraph m).inTreeDepth
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)⟩ S =
      S.1.numericalGenus - (m - 1) := by
  let r : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by omega)⟩
  have hT := isStrictRootedInTree_elemConcLeTwoTreeDigraph hm
  have hmain : ∀ n (X : {S // S ∈ elemConcLeTwoFixedMult m}),
      X.1.numericalGenus - (m - 1) = n → (elemConcLeTwoTreeDigraph m).inTreeDepth r X = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX
      by_cases hXr : X = r
      · subst hXr
        rw [Digraph.inTreeDepth_root, ← hX]
        dsimp [r]
        rw [numericalGenus_halfLineSemigroup m, Nat.sub_self]
      · have hne1 : X.1 ≠ halfLineSemigroup m := fun h ↦ hXr (Subtype.ext h)
        have htop : X.1 ≠ ⊤ := fun htop ↦ by
          have hm1 := X.2.1.2.2
          rw [htop, numericalMultiplicity_top] at hm1
          omega
        have hgen := numericalGenus_insertFrobenius X.2.1.1 htop
        have hX_c2 : X.1 ∈ concTwoFixedMult m :=
          (concLeTwoFixedMult_eq_union hm ▸ X.2.1).resolve_right hne1
        let Y : {S // S ∈ elemConcLeTwoFixedMult m} :=
          ⟨X.1.insertFrobenius, insertFrobenius_mem_elemConcLeTwoFixedMult hm ⟨hX_c2, X.2.2⟩⟩
        have hY_gen : Y.1.numericalGenus + 1 = X.1.numericalGenus := hgen
        have hadj : (elemConcLeTwoTreeDigraph m).Adj X Y :=
          (elemConcLeTwoTreeDigraph_adj_iff hm).mpr ⟨hne1, rfl⟩
        have hge : m - 1 ≤ Y.1.numericalGenus := by
          have hsub := sub_one_le_numericalGenus Y.2.1.1
          rwa [Y.2.1.2.2] at hsub
        rw [hT.inTreeDepth_eq_succ_of_adj hadj,
          ih (Y.1.numericalGenus - (m - 1)) (by omega) Y rfl]
        omega
  exact hmain (S.1.numericalGenus - (m - 1)) S rfl

/-- Characterization of children of `S` in `elemConcLeTwoTreeDigraph m`: `Q` is a child of `S`
if and only if `Q.1 = S.1.eraseMinGen x` for some `x ∈ S.1.minimalGenerators` satisfying
`S.1.numericalFrobenius + 2 ≤ (x : ℤ)` and `x ≤ 2 * m - 1`. -/
theorem mem_childrenSet_elemConcLeTwoTreeDigraph_iff {m : ℕ} (hm : 2 ≤ m)
    {S Q : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m}} :
    Q ∈ (elemConcLeTwoTreeDigraph m).childrenSet S ↔
      ∃ x ∈ S.1.minimalGenerators,
        S.1.numericalFrobenius + 2 ≤ (x : ℤ) ∧ x ≤ 2 * m - 1 ∧ Q.1 = S.1.eraseMinGen x := by
  have hconc_ch := mem_childrenSet_concLeTwoTreeDigraph_iff hm
    (S := ⟨S.1, S.2.1⟩) (Q := ⟨Q.1, Q.2.1⟩)
  rw [Digraph.mem_childrenSet_iff, elemConcLeTwoTreeDigraph_adj_iff hm]
  rw [Digraph.mem_childrenSet_iff, concLeTwoTreeDigraph_adj_iff hm] at hconc_ch
  dsimp only at hconc_ch
  refine ⟨fun hadj ↦ ?_, fun ⟨x, hx, hge, _, hQ_er⟩ ↦ hconc_ch.mpr ⟨x, hx, hge, hQ_er⟩⟩
  obtain ⟨x, hx, hge, hQ_er⟩ := hconc_ch.mp hadj
  have hF_Q : Q.1.numericalFrobenius = x :=
    hQ_er ▸ numericalFrobenius_eraseMinGen_of_gt S.2.1.1 hx (by omega)
  have hQ_el := Q.2.2.2
  rw [Q.2.1.2.2, hF_Q] at hQ_el
  exact ⟨x, hx, hge, by omega, hQ_er⟩

/-- Image of the children set of `S` in `elemConcLeTwoTreeDigraph m` as additive submonoids of
`ℕ`. -/
theorem coe_childrenSet_elemConcLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ elemConcLeTwoFixedMult m}) :
    Subtype.val '' (elemConcLeTwoTreeDigraph m).childrenSet S =
      {Q | ∃ x ∈ S.1.minimalGenerators,
        S.1.numericalFrobenius + 2 ≤ (x : ℤ) ∧ x ≤ 2 * m - 1 ∧ Q = S.1.eraseMinGen x} := by
  ext Q
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT, hch, rfl⟩
    exact (mem_childrenSet_elemConcLeTwoTreeDigraph_iff hm (Q := ⟨T, hT⟩)).mp hch
  · rintro ⟨x, hx, hge, hxle, rfl⟩
    exact ⟨S.1.eraseMinGen x, eraseMinGen_mem_elemConcLeTwoFixedMult hm S.2 hx hge hxle,
      (mem_childrenSet_elemConcLeTwoTreeDigraph_iff hm).mpr ⟨x, hx, hge, hxle, rfl⟩, rfl⟩

end SectionFourElementaryConcTwo

section SectionFourExampleTwentyFive

private lemma closure_four_eq_of_mem {A B : Finset ℕ} (h4 : 4 ∈ A)
    (hAB : ∀ x ∈ A, x = 0 ∨ x = 4 ∨ (x ∈ B ∧ 5 ≤ x ∧ x ≤ 7) ∨ 8 ≤ x)
    (hB : ∀ x ∈ B, x ∈ AddSubmonoid.closure (A : Set ℕ))
    (h8 : 8 ∈ AddSubmonoid.closure (A : Set ℕ)) (h9 : 9 ∈ AddSubmonoid.closure (A : Set ℕ))
    (h10 : 10 ∈ AddSubmonoid.closure (A : Set ℕ)) (h11 : 11 ∈ AddSubmonoid.closure (A : Set ℕ)) :
    AddSubmonoid.closure (A : Set ℕ) = elemFromSubset 4 (B : Set ℕ) := by
  apply le_antisymm
  · exact AddSubmonoid.closure_le.mpr fun x hx ↦
      mem_elemFromSubset_iff.mpr (by simpa using hAB x (Finset.mem_coe.mp hx))
  · intro n hn
    rcases mem_elemFromSubset_iff.mp hn with rfl | rfl | ⟨hnB, _, _⟩ | hn8
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure h4
    · exact hB n hnB
    · refine mem_closure_of_ge h4 (by decide) (fun k hk1 hk2 ↦ ?_) hn8
      interval_cases k
      exacts [h8, h9, h10, h11]

private lemma cadd {A : Set ℕ} (a b : ℕ) (ha : a ∈ A := by simp) (hb : b ∈ A := by simp) :
    a + b ∈ AddSubmonoid.closure A :=
  add_mem (AddSubmonoid.subset_closure ha) (AddSubmonoid.subset_closure hb)

private lemma closure_4567_eq_elem :
    AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) =
      elemFromSubset 4 (({5, 6, 7} : Finset ℕ) : Set ℕ) := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    closure_four_eq_of_mem (A := {4, 5, 6, 7}) (B := {5, 6, 7}) (by decide) (by decide)
      (fun x hx ↦ by fin_cases hx <;> exact AddSubmonoid.subset_closure (by simp))
      (cadd 4 4) (cadd 4 5) (cadd 4 6) (cadd 4 7)

private lemma closure_four_five_six_seven_eq :
    AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) = halfLineSemigroup 4 := by
  rw [closure_4567_eq_elem]; ext n; rw [mem_elemFromSubset_iff, mem_halfLineSemigroup_iff]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma closure_4679_eq_elem :
    AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) =
      elemFromSubset 4 (({6, 7} : Finset ℕ) : Set ℕ) := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    closure_four_eq_of_mem (A := {4, 6, 7, 9}) (B := {6, 7}) (by decide) (by decide)
      (fun x hx ↦ by fin_cases hx <;> exact AddSubmonoid.subset_closure (by simp))
      (cadd 4 4) (AddSubmonoid.subset_closure (by simp)) (cadd 4 6) (cadd 4 7)

private lemma closure_457_eq_elem :
    AddSubmonoid.closure ({4, 5, 7} : Set ℕ) =
      elemFromSubset 4 (({5, 7} : Finset ℕ) : Set ℕ) := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    closure_four_eq_of_mem (A := {4, 5, 7}) (B := {5, 7}) (by decide) (by decide)
      (fun x hx ↦ by fin_cases hx <;> exact AddSubmonoid.subset_closure (by simp))
      (cadd 4 4) (cadd 4 5) (cadd 5 5) (cadd 4 7)

private lemma closure_456_eq_elem :
    AddSubmonoid.closure ({4, 5, 6} : Set ℕ) =
      elemFromSubset 4 (({5, 6} : Finset ℕ) : Set ℕ) := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    closure_four_eq_of_mem (A := {4, 5, 6}) (B := {5, 6}) (by decide) (by decide)
      (fun x hx ↦ by fin_cases hx <;> exact AddSubmonoid.subset_closure (by simp))
      (cadd 4 4) (cadd 4 5) (cadd 4 6) (cadd 5 6)

private lemma closure_46911_eq_elem :
    AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) =
      elemFromSubset 4 (({6} : Finset ℕ) : Set ℕ) := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    closure_four_eq_of_mem (A := {4, 6, 9, 11}) (B := {6}) (by decide) (by decide)
      (fun x hx ↦ by fin_cases hx; exact AddSubmonoid.subset_closure (by simp))
      (cadd 4 4) (AddSubmonoid.subset_closure (by simp)) (cadd 4 6)
      (AddSubmonoid.subset_closure (by simp))

private lemma minimalGenerators_closure_elem_four {A B : Finset ℕ}
    (hclos : AddSubmonoid.closure (A : Set ℕ) = elemFromSubset 4 (B : Set ℕ))
    (hfilt : A.filter (fun x ↦ 0 < x ∧ ∀ a ∈ Finset.Ico 1 x,
      (a = 0 ∨ a = 4 ∨ (a ∈ B ∧ 5 ≤ a ∧ a ≤ 7) ∨ 8 ≤ a) →
      (x - a = 0 ∨ x - a = 4 ∨ (x - a ∈ B ∧ 5 ≤ x - a ∧ x - a ≤ 7) ∨ 8 ≤ x - a) →
      False) = A) :
    (AddSubmonoid.closure (A : Set ℕ)).minimalGenerators = (A : Set ℕ) := by
  rw [minimalGenerators_eq_of_closure_finset (S := AddSubmonoid.closure (A : Set ℕ))
    (A := A) rfl (P := fun n ↦ n = 0 ∨ n = 4 ∨ (n ∈ B ∧ 5 ≤ n ∧ n ≤ 7) ∨ 8 ≤ n)
    (fun n ↦ by rw [hclos, mem_elemFromSubset_iff]; simp), hfilt]

private lemma minimalGenerators_four_five_six_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).minimalGenerators = {4, 5, 6, 7} := by
  rw [closure_four_five_six_seven_eq, minimalGenerators_halfLineSemigroup (by decide)]
  ext n; simp; omega

private lemma minimalGenerators_four_six_seven_nine :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).minimalGenerators = {4, 6, 7, 9} := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    minimalGenerators_closure_elem_four (A := {4, 6, 7, 9}) (B := {6, 7})
      (by simpa [Finset.coe_insert, Finset.coe_singleton] using closure_4679_eq_elem) (by decide)

private lemma minimalGenerators_four_five_seven :
    (AddSubmonoid.closure ({4, 5, 7} : Set ℕ)).minimalGenerators = {4, 5, 7} := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    minimalGenerators_closure_elem_four (A := {4, 5, 7}) (B := {5, 7})
      (by simpa [Finset.coe_insert, Finset.coe_singleton] using closure_457_eq_elem) (by decide)

private lemma minimalGenerators_four_five_six :
    (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)).minimalGenerators = {4, 5, 6} := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    minimalGenerators_closure_elem_four (A := {4, 5, 6}) (B := {5, 6})
      (by simpa [Finset.coe_insert, Finset.coe_singleton] using closure_456_eq_elem) (by decide)

private lemma minimalGenerators_four_six_nine_eleven :
    (AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ)).minimalGenerators = {4, 6, 9, 11} := by
  simpa [Finset.coe_insert, Finset.coe_singleton] using
    minimalGenerators_closure_elem_four (A := {4, 6, 9, 11}) (B := {6})
      (by simpa [Finset.coe_insert, Finset.coe_singleton] using closure_46911_eq_elem) (by decide)

private lemma numericalFrobenius_elemFromSubset_four {S : AddSubmonoid ℕ} {B : Finset ℕ}
    (hS : S = elemFromSubset 4 (B : Set ℕ)) (f : ℕ) (hf_bounds : 5 ≤ f ∧ f ≤ 7)
    (hf_not : f ∉ B) (hgt : ∀ k, f < k → k ≤ 7 → k ∈ B) :
    S.numericalFrobenius = f := by
  rw [hS]
  refine numericalFrobenius_eq_of_notMem_of_forall_gt ?_ fun k hk ↦ ?_
  · rw [mem_elemFromSubset_iff]; simp [hf_not]; omega
  · rw [mem_elemFromSubset_iff]
    by_cases hk7 : k ≤ 7
    · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_coe.mpr (hgt k hk hk7), by omega, hk7⟩))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private lemma numericalFrobenius_four_five_six_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 := by
  rw [closure_four_five_six_seven_eq, numericalFrobenius_halfLineSemigroup (by decide)]; norm_num

private lemma numericalFrobenius_four_six_seven_nine :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).numericalFrobenius = 5 :=
  numericalFrobenius_elemFromSubset_four closure_4679_eq_elem 5 ⟨by omega, by omega⟩ (by decide)
    (fun k hk1 hk2 ↦ by interval_cases k <;> decide)

private lemma numericalFrobenius_four_five_seven :
    (AddSubmonoid.closure ({4, 5, 7} : Set ℕ)).numericalFrobenius = 6 :=
  numericalFrobenius_elemFromSubset_four closure_457_eq_elem 6 ⟨by omega, by omega⟩ (by decide)
    (fun k hk1 hk2 ↦ by interval_cases k; decide)

private lemma numericalFrobenius_four_five_six :
    (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)).numericalFrobenius = 7 :=
  numericalFrobenius_elemFromSubset_four closure_456_eq_elem 7 ⟨by omega, by omega⟩ (by decide)
    (fun _ _ _ ↦ by omega)

private lemma numericalFrobenius_four_six_nine_eleven :
    (AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ)).numericalFrobenius = 7 :=
  numericalFrobenius_elemFromSubset_four closure_46911_eq_elem 7 ⟨by omega, by omega⟩ (by decide)
    (fun _ _ _ ↦ by omega)

private lemma eraseMinGen_elemFromSubset_four {S T : AddSubmonoid ℕ} {B B' : Finset ℕ}
    {x : ℕ} (hx : x ∈ S.minimalGenerators) (hS : S = elemFromSubset 4 (B : Set ℕ))
    (hT : T = elemFromSubset 4 (B' : Set ℕ)) (hx_bounds : 5 ≤ x ∧ x ≤ 7)
    (hiff : ∀ n ∈ Finset.Icc 5 7, (n ∈ B ∧ n ≠ x) ↔ n ∈ B') :
    S.eraseMinGen x = T := by
  apply SetLike.coe_injective
  ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff hx, hS, hT,
    mem_elemFromSubset_iff, mem_elemFromSubset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨(rfl | rfl | ⟨hnB, hn5, hn7⟩ | hn8), hnx⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl ⟨Finset.mem_coe.mpr
        ((hiff n (Finset.mem_Icc.mpr ⟨hn5, hn7⟩)).mp ⟨Finset.mem_coe.mp hnB, hnx⟩), hn5, hn7⟩)),
      Or.inr (Or.inr (Or.inr hn8))]
  · rintro (rfl | rfl | ⟨hnB', hn5, hn7⟩ | hn8)
    · exact ⟨Or.inl rfl, by omega⟩
    · exact ⟨Or.inr (Or.inl rfl), by omega⟩
    · have h := (hiff n (Finset.mem_Icc.mpr ⟨hn5, hn7⟩)).mpr (Finset.mem_coe.mp hnB')
      exact ⟨Or.inr (Or.inr (Or.inl ⟨Finset.mem_coe.mpr h.1, hn5, hn7⟩)), h.2⟩
    · exact ⟨Or.inr (Or.inr (Or.inr hn8)), by omega⟩

private lemma eraseMinGen_four_five_six_seven_five :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 5 =
      AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) :=
  eraseMinGen_elemFromSubset_four (by rw [minimalGenerators_four_five_six_seven]; simp)
    closure_4567_eq_elem closure_4679_eq_elem ⟨by decide, by decide⟩ (by decide)

private lemma eraseMinGen_four_five_six_seven_six :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 6 =
      AddSubmonoid.closure ({4, 5, 7} : Set ℕ) :=
  eraseMinGen_elemFromSubset_four (by rw [minimalGenerators_four_five_six_seven]; simp)
    closure_4567_eq_elem closure_457_eq_elem ⟨by decide, by decide⟩ (by decide)

private lemma eraseMinGen_four_five_six_seven_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 7 =
      AddSubmonoid.closure ({4, 5, 6} : Set ℕ) :=
  eraseMinGen_elemFromSubset_four (by rw [minimalGenerators_four_five_six_seven]; simp)
    closure_4567_eq_elem closure_456_eq_elem ⟨by decide, by decide⟩ (by decide)

private lemma eraseMinGen_four_six_seven_nine_seven :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).eraseMinGen 7 =
      AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) :=
  eraseMinGen_elemFromSubset_four (by rw [minimalGenerators_four_six_seven_nine]; simp)
    closure_4679_eq_elem closure_46911_eq_elem ⟨by decide, by decide⟩ (by decide)

private lemma elemConcLeTwo_four_elements :
    AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 ∧
      AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 ∧
      AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 ∧
      AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 ∧
      AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 := by
  have h0 : AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 :=
    closure_four_five_six_seven_eq ▸ halfLineSemigroup_mem_elemConcLeTwoFixedMult (by decide)
  have hF0 := numericalFrobenius_four_five_six_seven
  have h1 : AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 :=
    eraseMinGen_four_five_six_seven_five ▸ eraseMinGen_mem_elemConcLeTwoFixedMult (by decide) h0
      (by rw [minimalGenerators_four_five_six_seven]; simp) (by omega) (by decide)
  have h2 : AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 :=
    eraseMinGen_four_five_six_seven_six ▸ eraseMinGen_mem_elemConcLeTwoFixedMult (by decide) h0
      (by rw [minimalGenerators_four_five_six_seven]; simp) (by omega) (by decide)
  have h3 : AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 :=
    eraseMinGen_four_five_six_seven_seven ▸ eraseMinGen_mem_elemConcLeTwoFixedMult (by decide) h0
      (by rw [minimalGenerators_four_five_six_seven]; simp) (by omega) (by decide)
  have hF1 := numericalFrobenius_four_six_seven_nine
  have h4 : AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) ∈ elemConcLeTwoFixedMult 4 :=
    eraseMinGen_four_six_seven_nine_seven ▸ eraseMinGen_mem_elemConcLeTwoFixedMult (by decide) h1
      (by rw [minimalGenerators_four_six_seven_nine]; simp) (by omega) (by decide)
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma childrenSet_elemConc_four_eq_empty_of_le
    {S : {S // S ∈ elemConcLeTwoFixedMult 4}}
    (hF : ∀ x ∈ S.1.minimalGenerators, S.1.numericalFrobenius + 2 ≤ (x : ℤ) → ¬ x ≤ 7) :
    (elemConcLeTwoTreeDigraph 4).childrenSet S = ∅ := by
  ext Q
  rw [mem_childrenSet_elemConcLeTwoTreeDigraph_iff (by decide)]
  simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun x hx hge hx7 _ ↦ hF x hx hge hx7

private lemma elemConcLeTwo_four_children_facts :
    let h := elemConcLeTwo_four_elements
    let v0 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨closure ({4, 5, 6, 7} : Set ℕ), h.1⟩
    let v1 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨closure ({4, 6, 7, 9} : Set ℕ), h.2.1⟩
    let v2 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨closure ({4, 5, 7} : Set ℕ), h.2.2.1⟩
    let v3 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨closure ({4, 5, 6} : Set ℕ), h.2.2.2.1⟩
    let v4 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨closure ({4, 6, 9, 11} : Set ℕ), h.2.2.2.2⟩
    Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v0 = {v1.1, v2.1, v3.1} ∧
      Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v1 = {v4.1} ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v2 = ∅ ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v3 = ∅ ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v4 = ∅ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_childrenSet_elemConcLeTwoTreeDigraph (by decide)]
    ext Q
    simp only [Set.mem_ofPred_eq, numericalFrobenius_four_five_six_seven,
      minimalGenerators_four_five_six_seven, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl, hge, _, rfl⟩
      · simp at hge
      · exact Or.inl eraseMinGen_four_five_six_seven_five
      · exact Or.inr (Or.inl eraseMinGen_four_five_six_seven_six)
      · exact Or.inr (Or.inr eraseMinGen_four_five_six_seven_seven)
    · rintro (rfl | rfl | rfl)
      exacts [⟨5, by simp, by omega, by decide, eraseMinGen_four_five_six_seven_five.symm⟩,
        ⟨6, by simp, by omega, by decide, eraseMinGen_four_five_six_seven_six.symm⟩,
        ⟨7, by simp, by omega, by decide, eraseMinGen_four_five_six_seven_seven.symm⟩]
  · rw [coe_childrenSet_elemConcLeTwoTreeDigraph (by decide)]
    ext Q
    simp only [Set.mem_ofPred_eq, numericalFrobenius_four_six_seven_nine,
      minimalGenerators_four_six_seven_nine, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨7, by simp, by omega, by decide,
      eraseMinGen_four_six_seven_nine_seven.symm⟩⟩
    rintro ⟨x, rfl | rfl | rfl | rfl, hge, hx7, rfl⟩
    · simp at hge
    · simp at hge
    · exact eraseMinGen_four_six_seven_nine_seven
    · omega
  · exact childrenSet_elemConc_four_eq_empty_of_le fun x hx hge _ ↦ by
      rw [minimalGenerators_four_five_seven] at hx; rw [numericalFrobenius_four_five_seven] at hge
      rcases hx with rfl | rfl | rfl <;> omega
  · exact childrenSet_elemConc_four_eq_empty_of_le fun x hx hge _ ↦ by
      rw [minimalGenerators_four_five_six] at hx; rw [numericalFrobenius_four_five_six] at hge
      rcases hx with rfl | rfl | rfl <;> omega
  · exact childrenSet_elemConc_four_eq_empty_of_le fun x hx hge _ ↦ by
      rw [minimalGenerators_four_six_nine_eleven] at hx
      rw [numericalFrobenius_four_six_nine_eleven] at hge
      rcases hx with rfl | rfl | rfl | rfl <;> omega

/-- Complete explicit enumeration of `elemConcLeTwoFixedMult 4`:
`{⟨4, 5, 6, 7⟩, ⟨4, 6, 7, 9⟩, ⟨4, 5, 7⟩, ⟨4, 5, 6⟩, ⟨4, 6, 9, 11⟩}`. -/
theorem elemConcLeTwoFixedMult_four_eq :
    elemConcLeTwoFixedMult 4 =
      {AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ),
        AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 6} : Set ℕ),
        AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ)} := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := elemConcLeTwo_four_elements
  obtain ⟨hch0, hch1, hch2, hch3, hch4⟩ := elemConcLeTwo_four_children_facts
  let r : {S // S ∈ elemConcLeTwoFixedMult 4} :=
    ⟨halfLineSemigroup 4, halfLineSemigroup_mem_elemConcLeTwoFixedMult (by decide)⟩
  let v0 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨_, h0⟩
  let v1 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨_, h1⟩
  let v2 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨_, h2⟩
  let v3 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨_, h3⟩
  let v4 : {S // S ∈ elemConcLeTwoFixedMult 4} := ⟨_, h4⟩
  have hT := isStrictRootedInTree_elemConcLeTwoTreeDigraph (m := 4) (by decide)
  have hreach : ∀ k (X : {S // S ∈ elemConcLeTwoFixedMult 4}),
      (elemConcLeTwoTreeDigraph 4).inTreeDepth r X = k →
        X = v0 ∨ X = v1 ∨ X = v2 ∨ X = v3 ∨ X = v4 := by
    intro k
    induction k with
    | zero =>
      intro X hk
      have hX0 : X ∈ (elemConcLeTwoTreeDigraph 4).inTreeLevel r 0 :=
        Digraph.mem_inTreeLevel_iff.mpr hk
      rw [Digraph.inTreeLevel_zero hT.isRootedInTree, Set.mem_singleton_iff] at hX0
      exact Or.inl (hX0.trans (Subtype.ext closure_four_five_six_seven_eq.symm))
    | succ k ih =>
      intro X hk
      have hXk : X ∈ (elemConcLeTwoTreeDigraph 4).inTreeLevel r (k + 1) :=
        Digraph.mem_inTreeLevel_iff.mpr hk
      rw [hT.inTreeLevel_succ k] at hXk
      obtain ⟨Y, hY, hXY⟩ := hXk
      rcases ih Y (Digraph.mem_inTreeLevel_iff.mp hY) with rfl | rfl | rfl | rfl | rfl
      · have hmem : X.1 ∈ Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v0 :=
          ⟨X, Digraph.mem_childrenSet_iff.mpr hXY, rfl⟩
        rw [hch0] at hmem
        rcases hmem with h | h | h
        exacts [Or.inr (Or.inl (Subtype.ext h)), Or.inr (Or.inr (Or.inl (Subtype.ext h))),
          Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))]
      · have hmem : X.1 ∈ Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v1 :=
          ⟨X, Digraph.mem_childrenSet_iff.mpr hXY, rfl⟩
        rw [hch1, Set.mem_singleton_iff] at hmem
        exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext hmem))))
      · exact absurd (Digraph.mem_childrenSet_iff.mpr hXY) (by rw [hch2]; simp)
      · exact absurd (Digraph.mem_childrenSet_iff.mpr hXY) (by rw [hch3]; simp)
      · exact absurd (Digraph.mem_childrenSet_iff.mpr hXY) (by rw [hch4]; simp)
  ext S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hS ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  rcases hreach _ ⟨S, hS⟩ rfl with h | h | h | h | h
  exacts [Or.inl (congrArg Subtype.val h), Or.inr (Or.inl (congrArg Subtype.val h)),
    Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))),
    Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (congrArg Subtype.val h))))]

private lemma adj_of_mem_children_image {m : ℕ}
    {S T : {S // S ∈ elemConcLeTwoFixedMult m}}
    (hmem : T.1 ∈ Subtype.val '' (elemConcLeTwoTreeDigraph m).childrenSet S) :
    (elemConcLeTwoTreeDigraph m).Adj T S := by
  obtain ⟨w, hw, hweq⟩ := hmem
  exact (Subtype.ext hweq : w = T) ▸ Digraph.mem_childrenSet_iff.mp hw

/-- Complete verification of the rooted tree `elemConcLeTwoTreeDigraph 4`: all 5 vertices, all 4
parent arcs (corresponding to erasing `5`, `6`, `7` from `⟨4, 5, 6, 7⟩` and `7` from
`⟨4, 6, 7, 9⟩`), all 5 children sets, and pairwise distinctness. -/
theorem example_twentyfive_tree_four :
    ∃ (h0 : AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4)
      (h1 : AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ∈ elemConcLeTwoFixedMult 4)
      (h2 : AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ∈ elemConcLeTwoFixedMult 4)
      (h3 : AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ∈ elemConcLeTwoFixedMult 4)
      (h4 : AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) ∈ elemConcLeTwoFixedMult 4),
      let v0 : {S // S ∈ elemConcLeTwoFixedMult 4} :=
        ⟨AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ), h0⟩
      let v1 : {S // S ∈ elemConcLeTwoFixedMult 4} :=
        ⟨AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ), h1⟩
      let v2 : {S // S ∈ elemConcLeTwoFixedMult 4} :=
        ⟨AddSubmonoid.closure ({4, 5, 7} : Set ℕ), h2⟩
      let v3 : {S // S ∈ elemConcLeTwoFixedMult 4} :=
        ⟨AddSubmonoid.closure ({4, 5, 6} : Set ℕ), h3⟩
      let v4 : {S // S ∈ elemConcLeTwoFixedMult 4} :=
        ⟨AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ), h4⟩
      (elemConcLeTwoTreeDigraph 4).Adj v1 v0 ∧
      (elemConcLeTwoTreeDigraph 4).Adj v2 v0 ∧
      (elemConcLeTwoTreeDigraph 4).Adj v3 v0 ∧
      (elemConcLeTwoTreeDigraph 4).Adj v4 v1 ∧
      v1.1 = v0.1.eraseMinGen 5 ∧
      v2.1 = v0.1.eraseMinGen 6 ∧
      v3.1 = v0.1.eraseMinGen 7 ∧
      v4.1 = v1.1.eraseMinGen 7 ∧
      Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v0 = {v1.1, v2.1, v3.1} ∧
      Subtype.val '' (elemConcLeTwoTreeDigraph 4).childrenSet v1 = {v4.1} ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v2 = ∅ ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v3 = ∅ ∧
      (elemConcLeTwoTreeDigraph 4).childrenSet v4 = ∅ ∧
      List.Pairwise (· ≠ ·) [v0.1, v1.1, v2.1, v3.1, v4.1] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := elemConcLeTwo_four_elements
  obtain ⟨hch0, hch1, hch2, hch3, hch4⟩ := elemConcLeTwo_four_children_facts
  refine ⟨h0, h1, h2, h3, h4, ?_⟩
  dsimp only
  have h5_1 : (5 : ℕ) ∉ AddSubmonoid.closure {4, 6, 7, 9} := by rw [closure_4679_eq_elem]; simp
  have h5_4 : (5 : ℕ) ∉ AddSubmonoid.closure {4, 6, 9, 11} := by rw [closure_46911_eq_elem]; simp
  have h6_2 : (6 : ℕ) ∉ AddSubmonoid.closure {4, 5, 7} := by rw [closure_457_eq_elem]; simp
  have h7_3 : (7 : ℕ) ∉ AddSubmonoid.closure {4, 5, 6} := by rw [closure_456_eq_elem]; simp
  have h7_4 : (7 : ℕ) ∉ AddSubmonoid.closure {4, 6, 9, 11} := by rw [closure_46911_eq_elem]; simp
  have hdist : List.Pairwise (· ≠ ·)
      [AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ), AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 7} : Set ℕ), AddSubmonoid.closure ({4, 5, 6} : Set ℕ),
        AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ)] := by
    simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨⟨fun h ↦ h5_1 (h ▸ subset_closure (by simp)),
      fun h ↦ h6_2 (h ▸ subset_closure (by simp)), fun h ↦ h7_3 (h ▸ subset_closure (by simp)),
      fun h ↦ h5_4 (h ▸ subset_closure (by simp))⟩,
      ⟨fun h ↦ h5_1 (h.symm ▸ subset_closure (by simp)),
      fun h ↦ h5_1 (h.symm ▸ subset_closure (by simp)),
      fun h ↦ h7_4 (h ▸ subset_closure (by simp))⟩,
      ⟨fun h ↦ h6_2 (h.symm ▸ subset_closure (by simp)),
      fun h ↦ h7_4 (h ▸ subset_closure (by simp))⟩,
      ⟨fun h ↦ h5_4 (h ▸ subset_closure (by simp)), ⟨nofun, trivial⟩⟩⟩
  exact ⟨adj_of_mem_children_image (hch0.symm ▸ Set.mem_insert _ _),
    adj_of_mem_children_image (hch0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    adj_of_mem_children_image (hch0.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
    adj_of_mem_children_image (hch1.symm ▸ rfl),
    eraseMinGen_four_five_six_seven_five.symm, eraseMinGen_four_five_six_seven_six.symm,
    eraseMinGen_four_five_six_seven_seven.symm, eraseMinGen_four_six_seven_nine_seven.symm,
    hch0, hch1, hch2, hch3, hch4, hdist⟩

/-- For `S = ⟨4, 5, 6, 7⟩` and `T = ⟨4, 6, 7, 9⟩` in `elemConcLeTwoFixedMult 4`, `T` is a child of
`S` in `elemConcLeTwoTreeDigraph 4` obtained by erasing the minimal generator `5` of `S`, and `5`
satisfies `F(S) + 2 ≤ 5` while failing `F(T) + 2 ≤ 5`. -/
theorem prop_twentyfour_typo_witness :
    let S := AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)
    let T := AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)
    ∃ (hS : S ∈ elemConcLeTwoFixedMult 4) (hT : T ∈ elemConcLeTwoFixedMult 4),
      ⟨T, hT⟩ ∈ (elemConcLeTwoTreeDigraph 4).childrenSet ⟨S, hS⟩ ∧
      5 ∈ S.minimalGenerators ∧ T = S.eraseMinGen 5 ∧
      S.numericalFrobenius + 2 ≤ (5 : ℤ) ∧ ¬ (T.numericalFrobenius + 2 ≤ (5 : ℤ)) := by
  dsimp only
  obtain ⟨hS, hT, -⟩ := elemConcLeTwo_four_elements
  have h5 : 5 ∈ (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).minimalGenerators := by
    rw [minimalGenerators_four_five_six_seven]; simp
  have hFS : (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius + 2 ≤ (5 : ℤ) := by
    rw [numericalFrobenius_four_five_six_seven]; omega
  have hFT :
      ¬ ((AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).numericalFrobenius + 2 ≤ (5 : ℤ)) := by
    rw [numericalFrobenius_four_six_seven_nine]; omega
  exact ⟨hS, hT, (mem_childrenSet_elemConcLeTwoTreeDigraph_iff (by decide)).mpr
    ⟨5, h5, hFS, by decide, eraseMinGen_four_five_six_seven_five.symm⟩,
    h5, eraseMinGen_four_five_six_seven_five.symm, hFS, hFT⟩

end SectionFourExampleTwentyFive

end Papers.arxiv_2103_16723
