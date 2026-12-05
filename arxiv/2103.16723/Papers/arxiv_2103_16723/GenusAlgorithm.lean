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

public import Papers.arxiv_2103_16723.Concentration

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Genus Distribution and Genus-Level Algorithm for Concentration Two

Formalization of Section 3 of José C. Rosales, M. B. Branco, and Márcio A. Traesel,
"Numerical semigroups with concentration two" (`arXiv:2103.16723`), under standard Lean axioms.

## Main declarations

- **Minimum genus and genus-`m` layer**:
  `Papers.arxiv_2103_16723.le_numericalGenus_of_mem_concTwoFixedMult`,
  `Papers.arxiv_2103_16723.setOf_mem_concTwoFixedMult_numericalGenus_eq`,
  `Papers.arxiv_2103_16723.setOf_mem_concTwoFixedMult_numericalGenus_eq_sdiff`.
- **Over-semigroup finiteness, parity dichotomy, and even-multiplicity genera**:
  `Papers.arxiv_2103_16723.oversemigroupSet_finite`,
  `Papers.arxiv_2103_16723.evenFamily`,
  `Papers.arxiv_2103_16723.evenFamily_def`,
  `Papers.arxiv_2103_16723.mem_evenFamily_iff`,
  `Papers.arxiv_2103_16723.isNumericalSemigroup_evenFamily`,
  `Papers.arxiv_2103_16723.numericalMultiplicity_evenFamily`,
  `Papers.arxiv_2103_16723.numericalFrobenius_evenFamily`,
  `Papers.arxiv_2103_16723.numericalGenus_evenFamily`,
  `Papers.arxiv_2103_16723.evenFamily_mem_concTwoFixedMult`,
  `Papers.arxiv_2103_16723.concTwoFixedMult_finite_iff`,
  `Papers.arxiv_2103_16723.concLeTwoFixedMult_finite_iff`,
  `Papers.arxiv_2103_16723.numericalGenus_image_concTwoFixedMult_of_even`.
- **Tree height and level structure**:
  `Papers.arxiv_2103_16723.treeHeight`,
  `Papers.arxiv_2103_16723.treeHeight_def`,
  `Papers.arxiv_2103_16723.le_treeHeight_of_nonempty`,
  `Papers.arxiv_2103_16723.inTreeLevel_eq_empty_of_treeHeight_lt`,
  `Papers.arxiv_2103_16723.bddAbove_nonempty_inTreeLevel_of_finite`,
  `Papers.arxiv_2103_16723.bddAbove_nonempty_inTreeLevel_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.one_le_treeHeight_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.mem_inTreeLevel_concLeTwoTreeDigraph_iff`,
  `Papers.arxiv_2103_16723.coe_inTreeLevel_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.inTreeLevel_succ_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.coe_inTreeLevel_succ_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.numericalGenus_image_concTwoFixedMult_of_odd`.
- **Fixed-genus algorithm and trace**:
  `Papers.arxiv_2103_16723.concLeTwoChildren`,
  `Papers.arxiv_2103_16723.concLeTwoChildren_def`,
  `Papers.arxiv_2103_16723.mem_concLeTwoChildren_iff`,
  `Papers.arxiv_2103_16723.coe_childrenSet_concLeTwoTreeDigraph_eq`,
  `Papers.arxiv_2103_16723.closure_Icc_eq_halfLineSemigroup`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_def`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_zero`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_succ`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_succ_of_eq_empty`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_eq_empty_of_le`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_eq_coe_inTreeLevel`,
  `Papers.arxiv_2103_16723.algConcLeTwoStep_eq`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus_def`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus_of_le`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus_of_lt`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus_eq`,
  `Papers.arxiv_2103_16723.algConcLeTwoByGenus_eq_empty_of_step_eq_empty`,
  `Papers.arxiv_2103_16723.example_sixteen_children_four_five_six_seven`,
  `Papers.arxiv_2103_16723.example_sixteen_children_four_six_seven_nine`,
  `Papers.arxiv_2103_16723.example_sixteen_children_four_five_seven`,
  `Papers.arxiv_2103_16723.example_sixteen_children_four_five_six`,
  `Papers.arxiv_2103_16723.example_sixteen_algConcLeTwoStep_one`,
  `Papers.arxiv_2103_16723.example_sixteen_algConcLeTwoStep_two`,
  `Papers.arxiv_2103_16723.example_sixteen_algConcLeTwoByGenus_four_five`,
  `Papers.arxiv_2103_16723.example_sixteen_concLeTwoFixedMult_four_genus_five`.

## Source correspondence

- `\label{S3}` (Section 3):
  - `\label{10}`: `le_numericalGenus_of_mem_concTwoFixedMult`,
    `setOf_mem_concTwoFixedMult_numericalGenus_eq`,
    `setOf_mem_concTwoFixedMult_numericalGenus_eq_sdiff`.
  - `\label{11}`: `oversemigroupSet_finite` (re-exporting
    `AddSubmonoid.IsNumericalSemigroup.finite_oversemigroupSet`).
  - `\label{12}`: `evenFamily`, `evenFamily_def`, `mem_evenFamily_iff`,
    `isNumericalSemigroup_evenFamily`, `numericalMultiplicity_evenFamily`,
    `numericalFrobenius_evenFamily`, `numericalGenus_evenFamily`,
    `evenFamily_mem_concTwoFixedMult`, `concTwoFixedMult_finite_iff`,
    `concLeTwoFixedMult_finite_iff`.
  - `\label{13}`: `numericalGenus_image_concTwoFixedMult_of_even`.
  - `\label{14}`: `treeHeight`, `treeHeight_def`, `le_treeHeight_of_nonempty`,
    `inTreeLevel_eq_empty_of_treeHeight_lt`, `bddAbove_nonempty_inTreeLevel_of_finite`,
    `bddAbove_nonempty_inTreeLevel_concLeTwoTreeDigraph`,
    `one_le_treeHeight_concLeTwoTreeDigraph`, `mem_inTreeLevel_concLeTwoTreeDigraph_iff`,
    `coe_inTreeLevel_concLeTwoTreeDigraph`, `inTreeLevel_succ_concLeTwoTreeDigraph`,
    `coe_inTreeLevel_succ_concLeTwoTreeDigraph`, `numericalGenus_image_concTwoFixedMult_of_odd`.
  - `\label{15}`: `concLeTwoChildren`, `concLeTwoChildren_def`, `mem_concLeTwoChildren_iff`,
    `coe_childrenSet_concLeTwoTreeDigraph_eq`, `closure_Icc_eq_halfLineSemigroup`,
    `algConcLeTwoStep`, `algConcLeTwoStep_def`, `algConcLeTwoStep_zero`,
    `algConcLeTwoStep_succ`, `algConcLeTwoStep_succ_of_eq_empty`,
    `algConcLeTwoStep_eq_empty_of_le`, `algConcLeTwoStep_eq_coe_inTreeLevel`,
    `algConcLeTwoStep_eq`, `algConcLeTwoByGenus`, `algConcLeTwoByGenus_def`,
    `algConcLeTwoByGenus_of_le`, `algConcLeTwoByGenus_of_lt`, `algConcLeTwoByGenus_eq`,
    `algConcLeTwoByGenus_eq_empty_of_step_eq_empty`.
  - `\label{16}`: `example_sixteen_children_four_five_six_seven`,
    `example_sixteen_children_four_six_seven_nine`,
    `example_sixteen_children_four_five_seven`, `example_sixteen_children_four_five_six`,
    `example_sixteen_algConcLeTwoStep_one`, `example_sixteen_algConcLeTwoStep_two`,
    `example_sixteen_algConcLeTwoByGenus_four_five`,
    `example_sixteen_concLeTwoFixedMult_four_genus_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section MinimumGenus

private lemma ne_halfLine_of_mem_concTwo {m : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedMult m) : S ≠ halfLineSemigroup m := by
  intro hEq
  have hconc1 : numericalConcentration (halfLineSemigroup m) = 1 :=
    numericalConcentration_halfLineSemigroup m
  have hconc2 : numericalConcentration S = 2 := (mem_concTwoFixedMult_iff.mp hS).2.1
  rw [hEq, hconc1] at hconc2
  omega

/-- Every numerical semigroup `S` of multiplicity `m ≥ 2` and concentration `2` has genus at least
`m`. -/
theorem le_numericalGenus_of_mem_concTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedMult m) : m ≤ S.numericalGenus := by
  have hS_ns : S.IsNumericalSemigroup := (mem_concTwoFixedMult_iff.mp hS).1
  have hmS : S.numericalMultiplicity = m := (mem_concTwoFixedMult_iff.mp hS).2.2
  have hsub : m - 1 ≤ S.numericalGenus := by
    have h1 := sub_one_le_numericalGenus hS_ns
    rwa [hmS] at h1
  by_contra! hlt
  have hgen : S.numericalGenus = m - 1 := by omega
  have hSle : S ∈ concLeTwoFixedMult m :=
    (concLeTwoFixedMult_eq_union hm).symm ▸ Or.inl hS
  let root : {T : AddSubmonoid ℕ // T ∈ concLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
  have hdepth : (concLeTwoTreeDigraph m).inTreeDepth root ⟨S, hSle⟩ = 0 := by
    rw [inTreeDepth_concLeTwoTreeDigraph hm ⟨S, hSle⟩, hgen, Nat.sub_self]
  have hmem0 : (⟨S, hSle⟩ : {T : AddSubmonoid ℕ // T ∈ concLeTwoFixedMult m}) ∈
      (concLeTwoTreeDigraph m).inTreeLevel root 0 := by
    rw [Digraph.mem_inTreeLevel_iff]
    exact hdepth
  rw [Digraph.inTreeLevel_zero (isStrictRootedInTree_concLeTwoTreeDigraph hm).isRootedInTree,
    Set.mem_singleton_iff] at hmem0
  exact ne_halfLine_of_mem_concTwo hS (congrArg Subtype.val hmem0)

private lemma mem_minimalGenerators_halfLine_of_Icc {m i : ℕ} (hm : 2 ≤ m)
    (hi : i ∈ Set.Icc 1 (m - 1)) :
    m + i ∈ (halfLineSemigroup m).minimalGenerators ∧
      (halfLineSemigroup m).numericalFrobenius + 2 ≤ ((m + i : ℕ) : ℤ) := by
  rw [minimalGenerators_halfLineSemigroup (by omega), Set.mem_Icc,
    numericalFrobenius_halfLineSemigroup hm]
  rw [Set.mem_Icc] at hi
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- For `2 ≤ m`, the elements of `concTwoFixedMult m` of minimum genus `m` are precisely the
erasure children `(halfLineSemigroup m).eraseMinGen (m + i)` for `1 ≤ i ≤ m - 1`. -/
theorem setOf_mem_concTwoFixedMult_numericalGenus_eq {m : ℕ} (hm : 2 ≤ m) :
    {S ∈ concTwoFixedMult m | S.numericalGenus = m} =
      (fun i ↦ (halfLineSemigroup m).eraseMinGen (m + i)) '' Set.Icc 1 (m - 1) := by
  let root : {T : AddSubmonoid ℕ // T ∈ concLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
  ext S
  simp only [Set.mem_sep_iff, Set.mem_image]
  constructor
  · rintro ⟨hS2, hgen⟩
    have hSle : S ∈ concLeTwoFixedMult m :=
      (concLeTwoFixedMult_eq_union hm).symm ▸ Or.inl hS2
    have hmem1 : (⟨S, hSle⟩ : {T // T ∈ concLeTwoFixedMult m}) ∈
        (concLeTwoTreeDigraph m).inTreeLevel root 1 := by
      rw [Digraph.mem_inTreeLevel_iff, inTreeDepth_concLeTwoTreeDigraph hm ⟨S, hSle⟩, hgen]
      omega
    rw [(isStrictRootedInTree_concLeTwoTreeDigraph hm).inTreeLevel_succ 0,
      Set.mem_ofPred_eq] at hmem1
    obtain ⟨T, hT0, hadj⟩ := hmem1
    rw [Digraph.inTreeLevel_zero (isStrictRootedInTree_concLeTwoTreeDigraph hm).isRootedInTree,
      Set.mem_singleton_iff] at hT0
    subst hT0
    have hch : (⟨S, hSle⟩ : {T // T ∈ concLeTwoFixedMult m}) ∈
        (concLeTwoTreeDigraph m).childrenSet root :=
      Digraph.mem_childrenSet_iff.mpr hadj
    obtain ⟨x, hx_min, hx_ge, hS_eq⟩ := (mem_childrenSet_concLeTwoTreeDigraph_iff hm).mp hch
    rw [minimalGenerators_halfLineSemigroup (by omega), Set.mem_Icc] at hx_min
    rw [numericalFrobenius_halfLineSemigroup hm] at hx_ge
    refine ⟨x - m, ⟨by omega, by omega⟩, ?_⟩
    rw [show m + (x - m) = x by omega]
    exact hS_eq.symm
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hx_min, hx_ge⟩ := mem_minimalGenerators_halfLine_of_Icc hm hi
    have hmem_le := eraseMinGen_mem_concLeTwoFixedMult hm
      (halfLineSemigroup_mem_concLeTwoFixedMult (by omega)) hx_min hx_ge
    have hgen : ((halfLineSemigroup m).eraseMinGen (m + i)).numericalGenus = m := by
      rw [numericalGenus_eraseMinGen (isNumericalSemigroup_halfLineSemigroup m) hx_min,
        numericalGenus_halfLineSemigroup m]
      omega
    have hne : (halfLineSemigroup m).eraseMinGen (m + i) ≠ halfLineSemigroup m := by
      intro hEq
      have hgen_hl := numericalGenus_halfLineSemigroup m
      rw [hEq, hgen_hl] at hgen
      omega
    rw [concLeTwoFixedMult_eq_union hm] at hmem_le
    exact ⟨hmem_le.resolve_right hne, hgen⟩

/-- Set-difference characterization of the genus-`m` layer in `concTwoFixedMult m` (`2 ≤ m`). -/
theorem setOf_mem_concTwoFixedMult_numericalGenus_eq_sdiff {m : ℕ} (hm : 2 ≤ m) :
    {S ∈ concTwoFixedMult m | S.numericalGenus = m} =
      {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ ∃ i ∈ Set.Icc 1 (m - 1),
        (S : Set ℕ) = (halfLineSemigroup m : Set ℕ) \ {m + i}} := by
  rw [setOf_mem_concTwoFixedMult_numericalGenus_eq hm]
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hx_min, _⟩ := mem_minimalGenerators_halfLine_of_Icc hm hi
    exact ⟨isNumericalSemigroup_eraseMinGen (isNumericalSemigroup_halfLineSemigroup m) _,
      i, hi, coe_eraseMinGen hx_min⟩
  · rintro ⟨_, i, hi, hcoe⟩
    obtain ⟨hx_min, _⟩ := mem_minimalGenerators_halfLine_of_Icc hm hi
    refine ⟨i, hi, SetLike.coe_injective ?_⟩
    rw [coe_eraseMinGen hx_min, hcoe]

end MinimumGenus

section FinitenessAndEvenFamily

/-- For any numerical semigroup `S`, the set of numerical semigroups containing `S` is finite
(re-exporting `AddSubmonoid.IsNumericalSemigroup.finite_oversemigroupSet`). -/
theorem oversemigroupSet_finite {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    {T : AddSubmonoid ℕ | T.IsNumericalSemigroup ∧ S ≤ T}.Finite :=
  hS.finite_oversemigroupSet

/-- Explicit infinite family of numerical semigroups with concentration `2` and even multiplicity
`m`: `{0} ∪ {n ≥ m | Even n ∨ m + 2 * k + 1 ≤ n}`. -/
def evenFamily (m k : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ (m ≤ n ∧ (Even n ∨ m + 2 * k + 1 ≤ n))}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨hma, ha⟩
    · simpa using hb
    · rcases hb with rfl | ⟨hmb, hb⟩
      · simpa using Or.inr ⟨hma, ha⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rcases ha with ha_even | ha_ge
        · rcases hb with hb_even | hb_ge
          · exact Or.inl (ha_even.add hb_even)
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)

/-- Definitional carrier characterization of `evenFamily`. -/
lemma evenFamily_def (m k : ℕ) :
    (evenFamily m k : Set ℕ) =
      {n : ℕ | n = 0 ∨ (m ≤ n ∧ (Even n ∨ m + 2 * k + 1 ≤ n))} := rfl

/-- Membership characterization for `evenFamily`. -/
@[simp, grind =]
theorem mem_evenFamily_iff {m k n : ℕ} :
    n ∈ evenFamily m k ↔ n = 0 ∨ (m ≤ n ∧ (Even n ∨ m + 2 * k + 1 ≤ n)) := .rfl

/-- Every `evenFamily m k` is a numerical semigroup. -/
theorem isNumericalSemigroup_evenFamily (m k : ℕ) : (evenFamily m k).IsNumericalSemigroup :=
  isNumericalSemigroup_of_forall_ge (m + 2 * k + 1) fun _ hn ↦
    mem_evenFamily_iff.mpr (Or.inr ⟨by omega, Or.inr hn⟩)

/-- For `2 ≤ m` and `Even m`, `evenFamily m k` has multiplicity `m`. -/
theorem numericalMultiplicity_evenFamily {m k : ℕ} (hm : 2 ≤ m) (hm_even : Even m) :
    (evenFamily m k).numericalMultiplicity = m :=
  numericalMultiplicity_eq_of_forall_mem_imp (isNumericalSemigroup_evenFamily m k)
    (mem_evenFamily_iff.mpr (Or.inr ⟨le_rfl, Or.inl hm_even⟩)) (by omega)
    fun n hn hn0 ↦ by
      rw [mem_evenFamily_iff] at hn
      rcases hn with rfl | ⟨hmn, _⟩
      · exact absurd rfl hn0.ne'
      · exact hmn

/-- For `2 ≤ m`, `Even m`, and `1 ≤ k`, `evenFamily m k` has Frobenius number `m + 2 * k - 1`. -/
theorem numericalFrobenius_evenFamily {m k : ℕ} (hm : 2 ≤ m) (hm_even : Even m) (hk : 1 ≤ k) :
    (evenFamily m k).numericalFrobenius = (m : ℤ) + 2 * k - 1 := by
  obtain ⟨j, rfl⟩ := hm_even
  have hf_nat : (evenFamily (j + j) k).numericalFrobenius = ((j + j + 2 * k - 1 : ℕ) : ℤ) := by
    refine numericalFrobenius_eq_of_notMem_of_forall_gt ?_ ?_
    · rw [mem_evenFamily_iff]
      rintro (h0 | ⟨_, h_even | h_ge⟩)
      · omega
      · have hnot : ¬ Even (2 * (j + k - 1) + 1) := Nat.not_even_two_mul_add_one _
        exact hnot (by convert h_even using 1; omega)
      · omega
    · intro n hn
      rw [mem_evenFamily_iff]
      rcases eq_or_lt_of_le (show j + j + 2 * k ≤ n by omega) with rfl | hgt
      · refine Or.inr ⟨by omega, Or.inl ?_⟩
        exact ⟨j + k, by omega⟩
      · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  rw [hf_nat]
  omega

/-- For `2 ≤ m` and `Even m`, `evenFamily m k` has genus `m - 1 + k`. -/
theorem numericalGenus_evenFamily {m k : ℕ} (hm : 2 ≤ m) (hm_even : Even m) :
    (evenFamily m k).numericalGenus = m - 1 + k := by
  obtain ⟨j, rfl⟩ := hm_even
  let G : Finset ℕ := Finset.Ico 1 (j + j) ∪ (Finset.range k).image (fun i ↦ (j + j) + 2 * i + 1)
  have hgaps : (evenFamily (j + j) k).numericalGaps = (G : Set ℕ) := by
    ext n
    simp only [mem_numericalGaps, mem_evenFamily_iff, Finset.mem_coe, Finset.mem_union,
      Finset.mem_Ico, Finset.mem_image, Finset.mem_range, G]
    constructor
    · intro hn
      by_cases hn0 : n = 0
      · exact absurd (Or.inl hn0) hn
      · by_cases hlt : n < j + j
        · exact Or.inl ⟨by omega, hlt⟩
        · have hnot_even : ¬ Even n := fun hev ↦ hn (Or.inr ⟨by omega, Or.inl hev⟩)
          have hlt2 : n < j + j + 2 * k + 1 :=
            lt_of_not_ge fun hge ↦ hn (Or.inr ⟨by omega, Or.inr hge⟩)
          have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_even
          obtain ⟨r, rfl⟩ := hodd
          refine Or.inr ⟨r - j, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
      · rintro (rfl | ⟨h3, _⟩) <;> omega
      · rintro (h0 | ⟨_, h_even | h_ge⟩)
        · omega
        · exact Nat.not_even_two_mul_add_one (j + i) (by convert h_even using 1; omega)
        · omega
  have hdisj : Disjoint (Finset.Ico 1 (j + j))
      ((Finset.range k).image (fun i ↦ (j + j) + 2 * i + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1
    rw [Finset.mem_image] at hx2
    obtain ⟨i, -, rfl⟩ := hx2
    omega
  have hinj : Function.Injective (fun i : ℕ ↦ (j + j) + 2 * i + 1) := fun a b hab ↦ by
    dsimp only at hab
    omega
  rw [numericalGenus_eq_card_of_numericalGaps_eq hgaps, Finset.card_union_of_disjoint hdisj,
    Nat.card_Ico, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- For `2 ≤ m`, `Even m`, and `1 ≤ k`, `evenFamily m k` belongs to `concTwoFixedMult m`. -/
theorem evenFamily_mem_concTwoFixedMult {m k : ℕ} (hm : 2 ≤ m) (hm_even : Even m) (hk : 1 ≤ k) :
    evenFamily m k ∈ concTwoFixedMult m := by
  have hns := isNumericalSemigroup_evenFamily m k
  have hm_eq := numericalMultiplicity_evenFamily (k := k) hm hm_even
  have hnot_hl : ¬ IsHalfLineNumerical (evenFamily m k) := by
    intro hhl
    have hEq := (isHalfLineNumerical_iff_eq_halfLine_multiplicity hns).mp hhl
    have hm1 : m + 1 ∈ evenFamily m k := by
      rw [hEq, hm_eq, mem_halfLineSemigroup_iff]
      exact Or.inr (by omega)
    rw [mem_evenFamily_iff] at hm1
    rcases hm1 with h0 | ⟨_, h_even | h_ge⟩
    · omega
    · obtain ⟨j, rfl⟩ := hm_even
      exact Nat.not_even_two_mul_add_one j (by convert h_even using 1; omega)
    · omega
  have hle2 : numericalConcentration (evenFamily m k) ≤ 2 := by
    rw [numericalConcentration_le_two_iff_forall_mem hns]
    intro s hs hs0
    rw [mem_evenFamily_iff] at hs
    rcases hs with rfl | ⟨hms, hs_even | hs_ge⟩
    · exact absurd rfl hs0
    · refine Or.inr (mem_evenFamily_iff.mpr (Or.inr ⟨by omega, Or.inl ?_⟩))
      exact hs_even.add (even_two)
    · exact Or.inl (mem_evenFamily_iff.mpr (Or.inr ⟨by omega, Or.inr (by omega)⟩))
  have hge2 := two_le_numericalConcentration_of_not_isHalfLineNumerical hns hnot_hl
  exact mem_concTwoFixedMult_iff.mpr ⟨hns, le_antisymm hle2 hge2, hm_eq⟩

private lemma coprime_add_two_of_odd {m : ℕ} (hm_odd : Odd m) : m.Coprime (m + 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : m.gcd (m + 2) ∣ m := Nat.gcd_dvd_left m (m + 2)
  have hd2 : m.gcd (m + 2) ∣ m + 2 := Nat.gcd_dvd_right m (m + 2)
  have hd_two : m.gcd (m + 2) ∣ 2 := (Nat.dvd_add_right hd1).mp hd2
  have hne2 : m.gcd (m + 2) ≠ 2 := fun hEq ↦ by
    obtain ⟨r, rfl⟩ := hm_odd
    have h2 := hd1
    rw [hEq] at h2
    omega
  have hle : m.gcd (m + 2) ≤ 2 := Nat.le_of_dvd (by decide) hd_two
  have hpos : 0 < m.gcd (m + 2) := Nat.gcd_pos_of_pos_right m (by omega)
  omega

/-- For `2 ≤ m`, `concLeTwoFixedMult m` is finite if and only if `m` is odd. -/
theorem concLeTwoFixedMult_finite_iff {m : ℕ} (hm : 2 ≤ m) :
    (concLeTwoFixedMult m).Finite ↔ Odd m := by
  constructor
  · intro hfin
    by_contra hnot_odd
    have hm_even : Even m := Nat.not_odd_iff_even.mp hnot_odd
    let f : ℕ → AddSubmonoid ℕ := fun k ↦ evenFamily m (k + 1)
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hga := numericalGenus_evenFamily (k := a + 1) hm hm_even
      have hgb := numericalGenus_evenFamily (k := b + 1) hm hm_even
      have hgen_eq := congrArg AddSubmonoid.numericalGenus hab
      change (evenFamily m (a + 1)).numericalGenus =
        (evenFamily m (b + 1)).numericalGenus at hgen_eq
      omega
    have hsub : Set.range f ⊆ concLeTwoFixedMult m := by
      rintro _ ⟨k, rfl⟩
      exact (concLeTwoFixedMult_eq_union hm).symm ▸
        Or.inl (evenFamily_mem_concTwoFixedMult hm hm_even (by omega))
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
  · intro hm_odd
    let S₁ : AddSubmonoid ℕ := AddSubmonoid.closure ({m, m + 1} : Set ℕ)
    let S₂ : AddSubmonoid ℕ := AddSubmonoid.closure ({m, m + 2} : Set ℕ)
    have hS₁ : S₁.IsNumericalSemigroup :=
      (isNumericalSemigroup_closure_pair_iff m (m + 1)).mpr (Nat.coprime_self_add_right.mpr
        (Nat.coprime_one_right m))
    have hS₂ : S₂.IsNumericalSemigroup :=
      (isNumericalSemigroup_closure_pair_iff m (m + 2)).mpr (coprime_add_two_of_odd hm_odd)
    have hsub : concLeTwoFixedMult m ⊆
        {T : AddSubmonoid ℕ | T.IsNumericalSemigroup ∧ S₁ ≤ T} ∪
          {T : AddSubmonoid ℕ | T.IsNumericalSemigroup ∧ S₂ ≤ T} := by
      intro S hS
      rw [mem_concLeTwoFixedMult_iff] at hS
      have hm_mem : m ∈ S := hS.2.2 ▸ numericalMultiplicity_mem hS.1
      have hstep := (numericalConcentration_le_two_iff_forall_mem hS.1).mp hS.2.1 m hm_mem
        (by omega)
      rcases hstep with hm1 | hm2
      · refine Or.inl ⟨hS.1, AddSubmonoid.closure_le.mpr ?_⟩
        rintro x (rfl | rfl) <;> assumption
      · refine Or.inr ⟨hS.1, AddSubmonoid.closure_le.mpr ?_⟩
        rintro x (rfl | rfl) <;> assumption
    exact ((oversemigroupSet_finite hS₁).union (oversemigroupSet_finite hS₂)).subset hsub

/-- For `2 ≤ m`, `concTwoFixedMult m` is finite if and only if `m` is odd. -/
theorem concTwoFixedMult_finite_iff {m : ℕ} (hm : 2 ≤ m) :
    (concTwoFixedMult m).Finite ↔ Odd m := by
  have hEq : concLeTwoFixedMult m = concTwoFixedMult m ∪ {halfLineSemigroup m} :=
    concLeTwoFixedMult_eq_union hm
  rw [← concLeTwoFixedMult_finite_iff hm, hEq, Set.finite_union]
  simp [Set.finite_singleton]

/-- For `2 ≤ m` and `Even m`, the genera realized by `concTwoFixedMult m` are precisely
`Set.Ici m`. -/
theorem numericalGenus_image_concTwoFixedMult_of_even {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) :
    {g : ℕ | ∃ S ∈ concTwoFixedMult m, S.numericalGenus = g} = Set.Ici m := by
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact le_numericalGenus_of_mem_concTwoFixedMult hm hS
  · intro hg
    refine ⟨evenFamily m (g - (m - 1)), evenFamily_mem_concTwoFixedMult hm hm_even (by omega), ?_⟩
    rw [numericalGenus_evenFamily hm hm_even]
    omega

end FinitenessAndEvenFamily

section TreeHeightAndLevels

/-- Height of a rooted digraph `(D, r)`, defined as `sSup {k : ℕ | (D.inTreeLevel r k).Nonempty}`
(defaulting to `0` when unbounded). -/
noncomputable def treeHeight {V : Type*} (D : Digraph V) (r : V) : ℕ :=
  sSup {k : ℕ | (D.inTreeLevel r k).Nonempty}

/-- Definitional unfolding of `treeHeight`. -/
lemma treeHeight_def {V : Type*} (D : Digraph V) (r : V) :
    treeHeight D r = sSup {k : ℕ | (D.inTreeLevel r k).Nonempty} := rfl

/-- When the set of nonempty levels is bounded above, any depth `k` with
`(D.inTreeLevel r k).Nonempty` satisfies `k ≤ treeHeight D r`. -/
theorem le_treeHeight_of_nonempty {V : Type*} {D : Digraph V} {r : V} {k : ℕ}
    (hbdd : BddAbove {j : ℕ | (D.inTreeLevel r j).Nonempty}) (hne : (D.inTreeLevel r k).Nonempty) :
    k ≤ treeHeight D r :=
  le_csSup hbdd hne

/-- Any depth strictly above `treeHeight D r` has an empty level set (under boundedness). -/
theorem inTreeLevel_eq_empty_of_treeHeight_lt {V : Type*} {D : Digraph V} {r : V}
    (hbdd : BddAbove {j : ℕ | (D.inTreeLevel r j).Nonempty}) {k : ℕ}
    (hk : treeHeight D r < k) : D.inTreeLevel r k = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    absurd (le_treeHeight_of_nonempty hbdd ⟨v, hv⟩) (not_le_of_gt hk)

/-- On a finite vertex type, the set of nonempty depth levels is bounded above. -/
theorem bddAbove_nonempty_inTreeLevel_of_finite {V : Type*} [Finite V] (D : Digraph V) (r : V) :
    BddAbove {k : ℕ | (D.inTreeLevel r k).Nonempty} := by
  refine (Set.finite_range (D.inTreeDepth r)).bddAbove.mono ?_
  rintro k ⟨v, hv⟩
  rw [Digraph.mem_inTreeLevel_iff] at hv
  exact ⟨v, hv⟩

/-- For `2 ≤ m` and `Odd m`, the set of nonempty depth levels of `concLeTwoTreeDigraph m` is
bounded above. -/
theorem bddAbove_nonempty_inTreeLevel_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m)
    (hm_odd : Odd m) :
    BddAbove {k : ℕ | ((concLeTwoTreeDigraph m).inTreeLevel
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k).Nonempty} := by
  have hfin : (concLeTwoFixedMult m).Finite := (concLeTwoFixedMult_finite_iff hm).mpr hm_odd
  refine (hfin.image (fun S : AddSubmonoid ℕ ↦ S.numericalGenus - (m - 1))).bddAbove.mono ?_
  rintro k ⟨S, hS⟩
  rw [Digraph.mem_inTreeLevel_iff, inTreeDepth_concLeTwoTreeDigraph hm S] at hS
  exact ⟨S.1, S.2, hS⟩

/-- For `2 ≤ m` and `Odd m`, `concLeTwoTreeDigraph m` has tree height at least `1`. -/
theorem one_le_treeHeight_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) (hm_odd : Odd m) :
    1 ≤ treeHeight (concLeTwoTreeDigraph m)
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ := by
  have hbdd := bddAbove_nonempty_inTreeLevel_concLeTwoTreeDigraph hm hm_odd
  have hmin : m + 1 ∈ (halfLineSemigroup m).minimalGenerators := by
    rw [minimalGenerators_halfLineSemigroup (by omega), Set.mem_Icc]
    omega
  have hge : (halfLineSemigroup m).numericalFrobenius + 2 ≤ ((m + 1 : ℕ) : ℤ) := by
    rw [numericalFrobenius_halfLineSemigroup hm]
    omega
  let S₁ := (halfLineSemigroup m).eraseMinGen (m + 1)
  have hS₁_le : S₁ ∈ concLeTwoFixedMult m := eraseMinGen_mem_concLeTwoFixedMult hm
    (halfLineSemigroup_mem_concLeTwoFixedMult (by omega)) hmin hge
  have hS₁_gen : S₁.numericalGenus = m := by
    dsimp [S₁]
    rw [numericalGenus_eraseMinGen (isNumericalSemigroup_halfLineSemigroup m) hmin,
      numericalGenus_halfLineSemigroup m]
    omega
  refine le_treeHeight_of_nonempty hbdd ⟨⟨S₁, hS₁_le⟩, ?_⟩
  rw [Digraph.mem_inTreeLevel_iff, inTreeDepth_concLeTwoTreeDigraph hm ⟨S₁, hS₁_le⟩, hS₁_gen]
  omega

/-- Pointwise characterization of depth level `k` in `concLeTwoTreeDigraph m`: `S` lies in level
`k` if and only if `S.1.numericalGenus = m - 1 + k`. -/
theorem mem_inTreeLevel_concLeTwoTreeDigraph_iff {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}) (k : ℕ) :
    S ∈ (concLeTwoTreeDigraph m).inTreeLevel
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k ↔
      S.1.numericalGenus = m - 1 + k := by
  rw [Digraph.mem_inTreeLevel_iff, inTreeDepth_concLeTwoTreeDigraph hm S]
  have hle : m - 1 ≤ S.1.numericalGenus := by
    have h1 := sub_one_le_numericalGenus S.2.1
    rwa [S.2.2.2] at h1
  omega

/-- Level `k` of `concLeTwoTreeDigraph m` consists precisely of all `S ∈ concLeTwoFixedMult m` with
genus `m - 1 + k`. -/
theorem coe_inTreeLevel_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    Subtype.val '' ((concLeTwoTreeDigraph m).inTreeLevel
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k) =
      {S ∈ concLeTwoFixedMult m | S.numericalGenus = m - 1 + k} := by
  ext S
  simp only [Set.mem_image, Subtype.exists, Set.mem_sep_iff]
  constructor
  · rintro ⟨T, hT, hlev, rfl⟩
    exact ⟨hT, (mem_inTreeLevel_concLeTwoTreeDigraph_iff hm ⟨T, hT⟩ k).mp hlev⟩
  · rintro ⟨hS, hgen⟩
    exact ⟨S, hS, (mem_inTreeLevel_concLeTwoTreeDigraph_iff hm ⟨S, hS⟩ k).mpr hgen, rfl⟩

/-- Level `k + 1` of `concLeTwoTreeDigraph m` consists of the children of vertices in level `k`.
-/
theorem inTreeLevel_succ_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (concLeTwoTreeDigraph m).inTreeLevel
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ (k + 1) =
      {S | ∃ T ∈ (concLeTwoTreeDigraph m).inTreeLevel
          ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k,
        S ∈ (concLeTwoTreeDigraph m).childrenSet T} := by
  rw [(isStrictRootedInTree_concLeTwoTreeDigraph hm).inTreeLevel_succ k]
  simp only [Digraph.mem_childrenSet_iff]

/-- Submonoid image of level `k + 1` of `concLeTwoTreeDigraph m` as the union of children sets of
level `k`. -/
theorem coe_inTreeLevel_succ_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    Subtype.val '' ((concLeTwoTreeDigraph m).inTreeLevel
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ (k + 1)) =
      {S | ∃ T ∈ (concLeTwoTreeDigraph m).inTreeLevel
          ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k,
        S ∈ Subtype.val '' (concLeTwoTreeDigraph m).childrenSet T} := by
  rw [inTreeLevel_succ_concLeTwoTreeDigraph hm k]
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, ⟨T, hT, hQT⟩, rfl⟩
    exact ⟨T, hT, Q, hQT, rfl⟩
  · rintro ⟨T, hT, Q, hQT, rfl⟩
    exact ⟨Q, ⟨T, hT, hQT⟩, rfl⟩

private lemma inTreeLevel_nonempty_of_le_treeHeight {V : Type*} {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (hbdd : BddAbove {k : ℕ | (D.inTreeLevel r k).Nonempty})
    {k : ℕ} (hk : k ≤ treeHeight D r) : (D.inTreeLevel r k).Nonempty := by
  have hmax : (D.inTreeLevel r (treeHeight D r)).Nonempty :=
    Nat.sSup_mem (s := {k : ℕ | (D.inTreeLevel r k).Nonempty})
      ⟨0, r, D.self_mem_inTreeLevel_zero r⟩ hbdd
  have hstep : ∀ d : ℕ, (D.inTreeLevel r (treeHeight D r - d)).Nonempty := by
    intro d
    induction d with
    | zero => simpa using hmax
    | succ d ih =>
      rcases le_or_gt (treeHeight D r) d with hle | hlt
      · rw [Nat.sub_eq_zero_of_le (by omega)]
        exact ⟨r, D.self_mem_inTreeLevel_zero r⟩
      · have heq : treeHeight D r - d = (treeHeight D r - (d + 1)) + 1 := by omega
        rw [heq, hT.inTreeLevel_succ] at ih
        obtain ⟨u, v, hv, -⟩ := ih
        exact ⟨v, hv⟩
  have hsub : treeHeight D r - (treeHeight D r - k) = k := by omega
  rw [← hsub]
  exact hstep (treeHeight D r - k)

/-- For `2 ≤ m` and `Odd m`, the genera realized by `concTwoFixedMult m` form the integer
interval `Set.Icc m (m + treeHeight (concLeTwoTreeDigraph m) root - 1)`. -/
theorem numericalGenus_image_concTwoFixedMult_of_odd {m : ℕ} (hm : 2 ≤ m) (hm_odd : Odd m) :
    {g : ℕ | ∃ S ∈ concTwoFixedMult m, S.numericalGenus = g} =
      Set.Icc m (m + treeHeight (concLeTwoTreeDigraph m)
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ - 1) := by
  let root : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
  have hbdd := bddAbove_nonempty_inTreeLevel_concLeTwoTreeDigraph hm hm_odd
  have h1 := one_le_treeHeight_concLeTwoTreeDigraph hm hm_odd
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨S, hS2, rfl⟩
    have hm_le := le_numericalGenus_of_mem_concTwoFixedMult hm hS2
    have hSle : S ∈ concLeTwoFixedMult m :=
      (concLeTwoFixedMult_eq_union hm).symm ▸ Or.inl hS2
    have hmem : (⟨S, hSle⟩ : {T // T ∈ concLeTwoFixedMult m}) ∈
        (concLeTwoTreeDigraph m).inTreeLevel root (S.numericalGenus - (m - 1)) := by
      rw [mem_inTreeLevel_concLeTwoTreeDigraph_iff hm ⟨S, hSle⟩]
      dsimp only
      omega
    have hle_h := le_treeHeight_of_nonempty hbdd ⟨⟨S, hSle⟩, hmem⟩
    exact ⟨hm_le, by omega⟩
  · rintro ⟨hmg, hgh⟩
    have hk_le : g - (m - 1) ≤ treeHeight (concLeTwoTreeDigraph m) root := by
      dsimp only [root]
      omega
    obtain ⟨⟨S, hSle⟩, hS_lev⟩ :=
      inTreeLevel_nonempty_of_le_treeHeight (isStrictRootedInTree_concLeTwoTreeDigraph hm)
        hbdd hk_le
    have hgen : S.numericalGenus = g := by
      rw [mem_inTreeLevel_concLeTwoTreeDigraph_iff hm ⟨S, hSle⟩] at hS_lev
      dsimp only at hS_lev
      omega
    have hne : S ≠ halfLineSemigroup m := by
      intro hEq
      have hgen_hl := numericalGenus_halfLineSemigroup m
      rw [hEq, hgen_hl] at hgen
      omega
    rw [concLeTwoFixedMult_eq_union hm] at hSle
    exact ⟨S, hSle.resolve_right hne, hgen⟩

end TreeHeightAndLevels

section GenusAlgorithm

/-- Children set `B_S = {S.eraseMinGen x | x ∈ S.minimalGenerators, F(S) + 2 ≤ x}` of `S` in the
algorithm for computing concentration-`≤ 2` numerical semigroups by genus. -/
def concLeTwoChildren (S : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {T | ∃ x ∈ S.minimalGenerators, S.numericalFrobenius + 2 ≤ (x : ℤ) ∧ T = S.eraseMinGen x}

/-- Definitional unfolding of `concLeTwoChildren`. -/
lemma concLeTwoChildren_def (S : AddSubmonoid ℕ) :
    concLeTwoChildren S =
      {T | ∃ x ∈ S.minimalGenerators, S.numericalFrobenius + 2 ≤ (x : ℤ) ∧ T = S.eraseMinGen x} :=
  rfl

/-- Membership characterization for `concLeTwoChildren`. -/
@[simp, grind =]
theorem mem_concLeTwoChildren_iff {S T : AddSubmonoid ℕ} :
    T ∈ concLeTwoChildren S ↔
      ∃ x ∈ S.minimalGenerators, S.numericalFrobenius + 2 ≤ (x : ℤ) ∧ T = S.eraseMinGen x :=
  .rfl

/-- The image of `(concLeTwoTreeDigraph m).childrenSet S` in `AddSubmonoid ℕ` coincides with
`concLeTwoChildren S.1`. -/
theorem coe_childrenSet_concLeTwoTreeDigraph_eq {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}) :
    Subtype.val '' (concLeTwoTreeDigraph m).childrenSet S = concLeTwoChildren S.1 :=
  coe_childrenSet_concLeTwoTreeDigraph hm S

/-- For `0 < m`, `⟨m, m + 1, ..., 2 * m - 1⟩ = halfLineSemigroup m`. -/
theorem closure_Icc_eq_halfLineSemigroup {m : ℕ} (hm : 0 < m) :
    AddSubmonoid.closure (Set.Icc m (2 * m - 1)) = halfLineSemigroup m := by
  rw [← minimalGenerators_halfLineSemigroup hm, AddSubmonoid.closure_minimalGenerators]

/-- `k`-th step set of the fixed-genus algorithm, starting at `{halfLineSemigroup m}` and mapping
`A ↦ ⋃ S ∈ A, concLeTwoChildren S` (preserving `∅` to model early exit when `⋃ S ∈ A, B_S = ∅`).
-/
noncomputable def algConcLeTwoStep (m k : ℕ) : Set (AddSubmonoid ℕ) :=
  Nat.rec {halfLineSemigroup m} (fun _ A ↦ ⋃ S ∈ A, concLeTwoChildren S) k

/-- Definitional unfolding of `algConcLeTwoStep`. -/
lemma algConcLeTwoStep_def (m k : ℕ) :
    algConcLeTwoStep m k =
      Nat.rec {halfLineSemigroup m} (fun _ A ↦ ⋃ S ∈ A, concLeTwoChildren S) k := rfl

/-- Step `0` of `algConcLeTwoStep` is `{halfLineSemigroup m}`. -/
@[simp, grind =]
theorem algConcLeTwoStep_zero (m : ℕ) : algConcLeTwoStep m 0 = {halfLineSemigroup m} := rfl

/-- Step `k + 1` of `algConcLeTwoStep` is the union of `concLeTwoChildren S` over `S` in step `k`.
-/
@[simp, grind =]
theorem algConcLeTwoStep_succ (m k : ℕ) :
    algConcLeTwoStep m (k + 1) = ⋃ S ∈ algConcLeTwoStep m k, concLeTwoChildren S := rfl

/-- When step `k` of `algConcLeTwoStep` is empty, step `k + 1` is also empty. -/
theorem algConcLeTwoStep_succ_of_eq_empty {m k : ℕ} (h : algConcLeTwoStep m k = ∅) :
    algConcLeTwoStep m (k + 1) = ∅ := by
  rw [algConcLeTwoStep_succ, h]
  simp

/-- Emptiness at step `j` propagates to every step `k ≥ j` (modeling early termination). -/
theorem algConcLeTwoStep_eq_empty_of_le {m j k : ℕ} (hjk : j ≤ k)
    (h : algConcLeTwoStep m j = ∅) : algConcLeTwoStep m k = ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← add_assoc]
    exact algConcLeTwoStep_succ_of_eq_empty (ih (by omega))

/-- For `2 ≤ m`, step `k` of `algConcLeTwoStep` equals the submonoid image of level `k` of
`concLeTwoTreeDigraph m`. -/
theorem algConcLeTwoStep_eq_coe_inTreeLevel {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    algConcLeTwoStep m k = Subtype.val '' ((concLeTwoTreeDigraph m).inTreeLevel
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ k) := by
  let root : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
  induction k with
  | zero =>
    rw [algConcLeTwoStep_zero,
      Digraph.inTreeLevel_zero (isStrictRootedInTree_concLeTwoTreeDigraph hm).isRootedInTree,
      Set.image_singleton]
  | succ k ih =>
    rw [algConcLeTwoStep_succ, ih, coe_inTreeLevel_succ_concLeTwoTreeDigraph hm k]
    ext S
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, ⟨T, hT_lev, rfl⟩, hSA⟩
      rw [← coe_childrenSet_concLeTwoTreeDigraph_eq hm T] at hSA
      exact ⟨T, hT_lev, hSA⟩
    · rintro ⟨T, hT_lev, hST⟩
      rw [coe_childrenSet_concLeTwoTreeDigraph_eq hm T] at hST
      exact ⟨T.1, ⟨T, hT_lev, rfl⟩, hST⟩

/-- For `2 ≤ m`, step `k` of `algConcLeTwoStep` computes
`{S ∈ concLeTwoFixedMult m | S.numericalGenus = m - 1 + k}`. -/
theorem algConcLeTwoStep_eq {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    algConcLeTwoStep m k = {S ∈ concLeTwoFixedMult m | S.numericalGenus = m - 1 + k} :=
  (algConcLeTwoStep_eq_coe_inTreeLevel hm k).trans (coe_inTreeLevel_concLeTwoTreeDigraph hm k)

/-- Algorithm output for computing `{S ∈ concLeTwoFixedMult m | S.numericalGenus = g}` when
`1 ≤ m - 1 ≤ g` (defaulting to `∅` when `g < m - 1`). -/
noncomputable def algConcLeTwoByGenus (m g : ℕ) : Set (AddSubmonoid ℕ) :=
  if m - 1 ≤ g then algConcLeTwoStep m (g - (m - 1)) else ∅

/-- Definitional unfolding of `algConcLeTwoByGenus`. -/
lemma algConcLeTwoByGenus_def (m g : ℕ) :
    algConcLeTwoByGenus m g =
      if m - 1 ≤ g then algConcLeTwoStep m (g - (m - 1)) else ∅ := rfl

/-- Reduction of `algConcLeTwoByGenus m g` when `m - 1 ≤ g`. -/
theorem algConcLeTwoByGenus_of_le {m g : ℕ} (hg : m - 1 ≤ g) :
    algConcLeTwoByGenus m g = algConcLeTwoStep m (g - (m - 1)) := by
  rw [algConcLeTwoByGenus_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hg hnot

/-- Reduction of `algConcLeTwoByGenus m g` when `g < m - 1`. -/
theorem algConcLeTwoByGenus_of_lt {m g : ℕ} (hg : g < m - 1) :
    algConcLeTwoByGenus m g = ∅ := by
  rw [algConcLeTwoByGenus_def, ite_eq_right_iff]
  intro hle
  omega

/-- Soundness and completeness of the fixed-genus algorithm: for `2 ≤ m` and `m - 1 ≤ g`,
`algConcLeTwoByGenus m g = {S ∈ concLeTwoFixedMult m | S.numericalGenus = g}`. -/
theorem algConcLeTwoByGenus_eq {m g : ℕ} (hm : 2 ≤ m) (hg : m - 1 ≤ g) :
    algConcLeTwoByGenus m g = {S ∈ concLeTwoFixedMult m | S.numericalGenus = g} := by
  rw [algConcLeTwoByGenus_of_le hg, algConcLeTwoStep_eq hm]
  have hsum : m - 1 + (g - (m - 1)) = g := by omega
  rw [hsum]

/-- If any intermediate step `j ≤ g - (m - 1)` is empty, both `algConcLeTwoByGenus m g` and
`{S ∈ concLeTwoFixedMult m | S.numericalGenus = g}` are empty. -/
theorem algConcLeTwoByGenus_eq_empty_of_step_eq_empty {m g j : ℕ} (hm : 2 ≤ m) (hg : m - 1 ≤ g)
    (hj : j ≤ g - (m - 1)) (hempty : algConcLeTwoStep m j = ∅) :
    algConcLeTwoByGenus m g = ∅ ∧ {S ∈ concLeTwoFixedMult m | S.numericalGenus = g} = ∅ := by
  have h1 : algConcLeTwoByGenus m g = ∅ := by
    rw [algConcLeTwoByGenus_of_le hg]
    exact algConcLeTwoStep_eq_empty_of_le hj hempty
  exact ⟨h1, (algConcLeTwoByGenus_eq hm hg).symm.trans h1⟩

end GenusAlgorithm

section ExampleSixteen

private lemma mem_closure_finset_iff_of_two_sum {A : Finset ℕ} {P : ℕ → Prop}
    {a c : ℕ} (ha : a ∈ A) (hapos : 0 < a)
    (hP0 : P 0) (hPA : ∀ x ∈ A, P x) (hPadd : ∀ x y, P x → P y → P (x + y))
    (hPc : ∀ k, c ≤ k → P k)
    (hsmall : ∀ n ∈ Finset.range (c + a),
      P n → n = 0 ∨ n ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x + y = n) (n : ℕ) :
    n ∈ AddSubmonoid.closure (A : Set ℕ) ↔ P n := by
  have hmem : ∀ k < c + a, P k → k ∈ AddSubmonoid.closure (A : Set ℕ) := by
    intro k hk hPk
    rcases hsmall k (Finset.mem_range.mpr hk) hPk with rfl | hkA | ⟨x, hxA, y, hyA, rfl⟩
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure hkA
    · exact add_mem (AddSubmonoid.subset_closure hxA) (AddSubmonoid.subset_closure hyA)
  exact mem_closure_iff_of_add_of_ge hP0 (fun x hx ↦ hPA x hx) hPadd ha hapos
    (fun k hk hPk ↦ hmem k (by omega) hPk) (fun k hk hlt ↦ hmem k hlt (hPc k hk)) n

private lemma minimalGenerators_eq_of_finset_decide {A : Finset ℕ} {P : ℕ → Prop}
    [DecidablePred P] (hP : ∀ n, n ∈ AddSubmonoid.closure (A : Set ℕ) ↔ P n)
    (hfilt : A.filter (fun x ↦ 0 < x ∧ ∀ a ∈ Finset.Ico 1 x, P a → P (x - a) → False) = A) :
    (AddSubmonoid.closure (A : Set ℕ)).minimalGenerators = (A : Set ℕ) := by
  rw [minimalGenerators_eq_of_closure_finset rfl hP, hfilt]

private lemma eraseMinGen_eq_of_iff {S T : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.minimalGenerators) {P Q : ℕ → Prop}
    (hS : ∀ n, n ∈ S ↔ P n) (hT : ∀ n, n ∈ T ↔ Q n)
    (hiff : ∀ n, (P n ∧ n ≠ x) ↔ Q n) :
    S.eraseMinGen x = T := by
  apply SetLike.coe_injective
  ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff hx, hS, hT]
  exact hiff n

private lemma closure_four_five_six_seven_eq_halfLine :
    AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) = halfLineSemigroup 4 := by
  have hIcc : ({4, 5, 6, 7} : Set ℕ) = Set.Icc 4 (2 * 4 - 1) := by
    ext n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
    omega
  rw [hIcc, closure_Icc_eq_halfLineSemigroup (by decide)]

private lemma mem_closure_four_five_six_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ 4 ≤ n := by
  rw [closure_four_five_six_seven_eq_halfLine, mem_halfLineSemigroup_iff]

private lemma mem_closure_four_six_seven_nine_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ 6 ≤ n := by
  have hcoe : (({4, 6, 7, 9} : Finset ℕ) : Set ℕ) = {4, 6, 7, 9} := by simp
  rw [← hcoe]
  exact mem_closure_finset_iff_of_two_sum (A := {4, 6, 7, 9})
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ 6 ≤ n) (a := 4) (c := 6) (by decide) (by decide) (by decide)
    (by decide) (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega) (by decide) n

private lemma mem_closure_four_five_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 7} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 5 ∨ 7 ≤ n := by
  have hcoe : (({4, 5, 7} : Finset ℕ) : Set ℕ) = {4, 5, 7} := by simp
  rw [← hcoe]
  exact mem_closure_finset_iff_of_two_sum (A := {4, 5, 7})
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 5 ∨ 7 ≤ n) (a := 4) (c := 7) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega) (by decide) n

private lemma mem_closure_four_five_six_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 5, 6} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  have hcoe : (({4, 5, 6} : Finset ℕ) : Set ℕ) = {4, 5, 6} := by simp
  rw [← hcoe]
  exact mem_closure_finset_iff_of_two_sum (A := {4, 5, 6})
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n) (a := 4) (c := 8) (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (by decide) n

private lemma mem_closure_four_six_nine_eleven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n := by
  have hcoe : (({4, 6, 9, 11} : Finset ℕ) : Set ℕ) = {4, 6, 9, 11} := by simp
  rw [← hcoe]
  exact mem_closure_finset_iff_of_two_sum (A := {4, 6, 9, 11})
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n) (a := 4) (c := 8) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega) (by decide) n

private lemma mem_closure_four_six_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({4, 6, 7} : Set ℕ) ↔
      n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n := by
  have hcoe : (({4, 6, 7} : Finset ℕ) : Set ℕ) = {4, 6, 7} := by simp
  rw [← hcoe]
  exact mem_closure_finset_iff_of_two_sum (A := {4, 6, 7})
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n) (a := 4) (c := 10) (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ _ ↦ by omega) (fun _ _ ↦ by omega)
    (by decide) n

private lemma minimalGenerators_closure_four_five_six_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).minimalGenerators = {4, 5, 6, 7} := by
  rw [closure_four_five_six_seven_eq_halfLine, minimalGenerators_halfLineSemigroup (by decide)]
  ext n
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma minimalGenerators_closure_four_six_seven_nine :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).minimalGenerators = {4, 6, 7, 9} := by
  have hcoe : (({4, 6, 7, 9} : Finset ℕ) : Set ℕ) = {4, 6, 7, 9} := by simp
  rw [← hcoe]
  exact minimalGenerators_eq_of_finset_decide (P := fun n ↦ n = 0 ∨ n = 4 ∨ 6 ≤ n)
    (fun n ↦ by rw [hcoe]; exact mem_closure_four_six_seven_nine_iff n) (by decide)

private lemma minimalGenerators_closure_four_five_seven :
    (AddSubmonoid.closure ({4, 5, 7} : Set ℕ)).minimalGenerators = {4, 5, 7} := by
  have hcoe : (({4, 5, 7} : Finset ℕ) : Set ℕ) = {4, 5, 7} := by simp
  rw [← hcoe]
  exact minimalGenerators_eq_of_finset_decide (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 5 ∨ 7 ≤ n)
    (fun n ↦ by rw [hcoe]; exact mem_closure_four_five_seven_iff n) (by decide)

private lemma minimalGenerators_closure_four_five_six :
    (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)).minimalGenerators = {4, 5, 6} := by
  have hcoe : (({4, 5, 6} : Finset ℕ) : Set ℕ) = {4, 5, 6} := by simp
  rw [← hcoe]
  exact minimalGenerators_eq_of_finset_decide
    (P := fun n ↦ n = 0 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n)
    (fun n ↦ by rw [hcoe]; exact mem_closure_four_five_six_iff n) (by decide)

private lemma numericalFrobenius_closure_four_five_six_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 := by
  rw [closure_four_five_six_seven_eq_halfLine, numericalFrobenius_halfLineSemigroup (by decide)]
  norm_num

private lemma numericalFrobenius_closure_four_six_seven_nine :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).numericalFrobenius = 5 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 5)
    (fun h ↦ by rw [mem_closure_four_six_seven_nine_iff] at h; omega)
    (fun k hk ↦ (mem_closure_four_six_seven_nine_iff k).mpr (by omega))

private lemma numericalFrobenius_closure_four_five_seven :
    (AddSubmonoid.closure ({4, 5, 7} : Set ℕ)).numericalFrobenius = 6 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 6)
    (fun h ↦ by rw [mem_closure_four_five_seven_iff] at h; omega)
    (fun k hk ↦ (mem_closure_four_five_seven_iff k).mpr (by omega))

private lemma numericalFrobenius_closure_four_five_six :
    (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)).numericalFrobenius = 7 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 7)
    (fun h ↦ by rw [mem_closure_four_five_six_iff] at h; omega)
    (fun k hk ↦ (mem_closure_four_five_six_iff k).mpr (by omega))

private lemma eraseMinGen_four_five_six_seven_five :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 5 =
      AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ) :=
  eraseMinGen_eq_of_iff (by rw [minimalGenerators_closure_four_five_six_seven]; simp)
    mem_closure_four_five_six_seven_iff mem_closure_four_six_seven_nine_iff (fun _ ↦ by omega)

private lemma eraseMinGen_four_five_six_seven_six :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 6 =
      AddSubmonoid.closure ({4, 5, 7} : Set ℕ) :=
  eraseMinGen_eq_of_iff (by rw [minimalGenerators_closure_four_five_six_seven]; simp)
    mem_closure_four_five_six_seven_iff mem_closure_four_five_seven_iff (fun _ ↦ by omega)

private lemma eraseMinGen_four_five_six_seven_seven :
    (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)).eraseMinGen 7 =
      AddSubmonoid.closure ({4, 5, 6} : Set ℕ) :=
  eraseMinGen_eq_of_iff (by rw [minimalGenerators_closure_four_five_six_seven]; simp)
    mem_closure_four_five_six_seven_iff mem_closure_four_five_six_iff (fun _ ↦ by omega)

private lemma eraseMinGen_four_six_seven_nine_seven :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).eraseMinGen 7 =
      AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ) :=
  eraseMinGen_eq_of_iff (by rw [minimalGenerators_closure_four_six_seven_nine]; simp)
    mem_closure_four_six_seven_nine_iff mem_closure_four_six_nine_eleven_iff (fun _ ↦ by omega)

private lemma eraseMinGen_four_six_seven_nine_nine :
    (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)).eraseMinGen 9 =
      AddSubmonoid.closure ({4, 6, 7} : Set ℕ) :=
  eraseMinGen_eq_of_iff (by rw [minimalGenerators_closure_four_six_seven_nine]; simp)
    mem_closure_four_six_seven_nine_iff mem_closure_four_six_seven_iff (fun _ ↦ by omega)

/-- First branching trace in `⟨4, 5, 6, 7⟩`:
`B_{⟨4,5,6,7⟩} = {⟨4,6,7,9⟩, ⟨4,5,7⟩, ⟨4,5,6⟩}`. -/
theorem example_sixteen_children_four_five_six_seven :
    concLeTwoChildren (AddSubmonoid.closure ({4, 5, 6, 7} : Set ℕ)) =
      {AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ), AddSubmonoid.closure ({4, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 6} : Set ℕ)} := by
  ext T
  simp only [mem_concLeTwoChildren_iff, minimalGenerators_closure_four_five_six_seven,
    numericalFrobenius_closure_four_five_six_seven, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hge, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl
    · norm_num at hge
    · exact Or.inl eraseMinGen_four_five_six_seven_five
    · exact Or.inr (Or.inl eraseMinGen_four_five_six_seven_six)
    · exact Or.inr (Or.inr eraseMinGen_four_five_six_seven_seven)
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by simp, by norm_num, eraseMinGen_four_five_six_seven_five.symm⟩
    · exact ⟨6, by simp, by norm_num, eraseMinGen_four_five_six_seven_six.symm⟩
    · exact ⟨7, by simp, by norm_num, eraseMinGen_four_five_six_seven_seven.symm⟩

/-- Second-level branching trace for `⟨4, 6, 7, 9⟩`:
`B_{⟨4,6,7,9⟩} = {⟨4,6,9,11⟩, ⟨4,6,7⟩}`. -/
theorem example_sixteen_children_four_six_seven_nine :
    concLeTwoChildren (AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)) =
      {AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ), AddSubmonoid.closure ({4, 6, 7} : Set ℕ)} := by
  ext T
  simp only [mem_concLeTwoChildren_iff, minimalGenerators_closure_four_six_seven_nine,
    numericalFrobenius_closure_four_six_seven_nine, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hge, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num at hge
    · exact Or.inl eraseMinGen_four_six_seven_nine_seven
    · exact Or.inr eraseMinGen_four_six_seven_nine_nine
  · rintro (rfl | rfl)
    · exact ⟨7, by simp, by norm_num, eraseMinGen_four_six_seven_nine_seven.symm⟩
    · exact ⟨9, by simp, by norm_num, eraseMinGen_four_six_seven_nine_nine.symm⟩

/-- Leaf verification for `⟨4, 5, 7⟩`: `B_{⟨4,5,7⟩} = ∅`. -/
theorem example_sixteen_children_four_five_seven :
    concLeTwoChildren (AddSubmonoid.closure ({4, 5, 7} : Set ℕ)) = ∅ := by
  ext T
  simp only [mem_concLeTwoChildren_iff, minimalGenerators_closure_four_five_seven,
    numericalFrobenius_closure_four_five_seven, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  rintro x (rfl | rfl | rfl) hge <;> norm_num at hge

/-- Leaf verification for `⟨4, 5, 6⟩`: `B_{⟨4,5,6⟩} = ∅`. -/
theorem example_sixteen_children_four_five_six :
    concLeTwoChildren (AddSubmonoid.closure ({4, 5, 6} : Set ℕ)) = ∅ := by
  ext T
  simp only [mem_concLeTwoChildren_iff, minimalGenerators_closure_four_five_six,
    numericalFrobenius_closure_four_five_six, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  rintro x (rfl | rfl | rfl) hge <;> norm_num at hge

/-- First loop state of the fixed-genus algorithm for `m = 4`:
`algConcLeTwoStep 4 1 = {⟨4,6,7,9⟩, ⟨4,5,7⟩, ⟨4,5,6⟩}`. -/
theorem example_sixteen_algConcLeTwoStep_one :
    algConcLeTwoStep 4 1 =
      {AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ), AddSubmonoid.closure ({4, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({4, 5, 6} : Set ℕ)} := by
  rw [algConcLeTwoStep_succ, algConcLeTwoStep_zero]
  simp only [Set.biUnion_singleton, ← closure_four_five_six_seven_eq_halfLine]
  exact example_sixteen_children_four_five_six_seven

/-- Second loop state of the fixed-genus algorithm for `m = 4`:
`algConcLeTwoStep 4 2 = {⟨4,6,9,11⟩, ⟨4,6,7⟩}`. -/
theorem example_sixteen_algConcLeTwoStep_two :
    algConcLeTwoStep 4 2 =
      {AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ), AddSubmonoid.closure ({4, 6, 7} : Set ℕ)} := by
  rw [algConcLeTwoStep_succ, example_sixteen_algConcLeTwoStep_one]
  ext T
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, rfl | rfl | rfl, hTS⟩
    · rwa [example_sixteen_children_four_six_seven_nine] at hTS
    · rw [example_sixteen_children_four_five_seven] at hTS
      exact absurd hTS (Set.notMem_empty _)
    · rw [example_sixteen_children_four_five_six] at hTS
      exact absurd hTS (Set.notMem_empty _)
  · intro hT
    refine ⟨AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ), Or.inl rfl, ?_⟩
    rwa [example_sixteen_children_four_six_seven_nine]

/-- Output of the fixed-genus algorithm at `(m, g) = (4, 5)`: `{⟨4,6,9,11⟩, ⟨4,6,7⟩}`. -/
theorem example_sixteen_algConcLeTwoByGenus_four_five :
    algConcLeTwoByGenus 4 5 =
      {AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ), AddSubmonoid.closure ({4, 6, 7} : Set ℕ)} := by
  rw [algConcLeTwoByGenus_of_le (by decide)]
  exact example_sixteen_algConcLeTwoStep_two

/-- Verification of `{S ∈ concLeTwoFixedMult 4 | S.numericalGenus = 5} = {⟨4,6,9,11⟩, ⟨4,6,7⟩}`.
-/
theorem example_sixteen_concLeTwoFixedMult_four_genus_five :
    {S ∈ concLeTwoFixedMult 4 | S.numericalGenus = 5} =
      {AddSubmonoid.closure ({4, 6, 9, 11} : Set ℕ), AddSubmonoid.closure ({4, 6, 7} : Set ℕ)} :=
  (algConcLeTwoByGenus_eq (m := 4) (g := 5) (by decide) (by decide)).symm.trans
    example_sixteen_algConcLeTwoByGenus_four_five

end ExampleSixteen

end Papers.arxiv_2103_16723
