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

public import PaperLib.NumberTheory.NumericalSemigroup.Varieties
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.MaximalEmbedding
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Numerical Semigroups with Concentration Two

Formalization of Sections 1–2 of José C. Rosales, M. B. Branco, and Márcio A. Traesel,
"Numerical semigroups with concentration two" (`arXiv:2103.16723`), under standard Lean axioms.

## Main declarations

- **Evaluation helpers**: `Papers.arxiv_2103_16723.mem_closure_of_ge`,
  `Papers.arxiv_2103_16723.mem_closure_iff_of_add_of_ge`,
  `Papers.arxiv_2103_16723.isNumericalSemigroup_of_forall_ge`,
  `Papers.arxiv_2103_16723.numericalMultiplicity_eq_of_forall_mem_imp`,
  `Papers.arxiv_2103_16723.numericalFrobenius_eq_of_notMem_of_forall_gt`,
  `Papers.arxiv_2103_16723.numericalConductor_eq_of_notMem_of_forall_gt`,
  `Papers.arxiv_2103_16723.numericalConductor_eq_of_sub_one_notMem_of_forall_ge`,
  `Papers.arxiv_2103_16723.numericalGenus_eq_card_of_numericalGaps_eq`,
  `Papers.arxiv_2103_16723.numericalGaps_eq_filter_range`,
  `Papers.arxiv_2103_16723.numericalGenus_eq_card_filter_range`,
  `Papers.arxiv_2103_16723.isMinimalGenerator_iff_forall_Ico`,
  `Papers.arxiv_2103_16723.minimalGenerators_eq_of_closure_finset`,
  `Papers.arxiv_2103_16723.sub_one_le_numericalGenus`.
- **Section 1 (Concentration and half-line semigroups)**: `Papers.arxiv_2103_16723.nextIn`,
  `Papers.arxiv_2103_16723.numericalConcentration`,
  `Papers.arxiv_2103_16723.halfLineSemigroup`,
  `Papers.arxiv_2103_16723.IsHalfLineNumerical`,
  `Papers.arxiv_2103_16723.numericalConcentration_eq_one_iff_isHalfLineNumerical`,
  `Papers.arxiv_2103_16723.concTwoFixedMult`,
  `Papers.arxiv_2103_16723.concLeTwoFixedMult`.
- **Section 2 (Characterizations and the rooted tree for fixed multiplicity)**:
  `Papers.arxiv_2103_16723.numericalConcentration_le_two_iff_forall_notMem`,
  `Papers.arxiv_2103_16723.numericalConcentration_le_two_iff_forall_mem`,
  `Papers.arxiv_2103_16723.numericalConcentration_le_two_iff_forall_minimalGenerators`,
  `Papers.arxiv_2103_16723.numericalConcentration_eq_two_tfae`,
  `Papers.arxiv_2103_16723.example_two_closure_five_seven_nine`,
  `Papers.arxiv_2103_16723.concLeTwoFixedMult_eq_union`,
  `Papers.arxiv_2103_16723.insertFrobenius_mem_concLeTwoFixedMult`,
  `Papers.arxiv_2103_16723.insertFrobIter`,
  `Papers.arxiv_2103_16723.exists_insertFrobIter_eq_halfLineSemigroup`,
  `Papers.arxiv_2103_16723.concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.isStrictRootedInTree_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.inTreeDepth_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.isNumericalSemigroup_sdiff_singleton_iff_mem_minimalGenerators`,
  `Papers.arxiv_2103_16723.eraseMinGen_mem_concLeTwoFixedMult`,
  `Papers.arxiv_2103_16723.coe_childrenSet_concLeTwoTreeDigraph`,
  `Papers.arxiv_2103_16723.concLeTwoFixedMult_three_eq`,
  `Papers.arxiv_2103_16723.example_nine_tree_three`.

## Source correspondence

- `\label{S1}` (Section 1): `nextIn`, `numericalConcentration`, `halfLineSemigroup`,
  `IsHalfLineNumerical`, `numericalConcentration_eq_one_iff_isHalfLineNumerical`,
  `concTwoFixedMult`, `concLeTwoFixedMult`.
- `\label{S2}` (Section 2):
  - `\label{1}`: `numericalConcentration_eq_two_tfae`,
    `numericalConcentration_eq_two_iff_forall_notMem`,
    `numericalConcentration_eq_two_iff_forall_mem`,
    `numericalConcentration_eq_two_iff_forall_minimalGenerators`.
  - `\label{2}`: `example_two_closure_five_seven_nine`.
  - `\label{3}`: `concLeTwoFixedMult_eq_union`.
  - `\label{4}`: `insertFrobenius_mem_concLeTwoFixedMult`.
  - `\label{5}`: `insertFrobIter`, `insertFrobIter_zero`, `insertFrobIter_succ`,
    `insertFrobIter_mem_concLeTwoFixedMult`, `exists_insertFrobIter_eq_halfLineSemigroup`.
  - `\label{6}`: `concLeTwoTreeDigraph`, `concLeTwoTreeDigraph_adj_iff`,
    `isStrictRootedInTree_concLeTwoTreeDigraph`, `isRootedInTree_concLeTwoTreeDigraph`,
    `isRootedTree_reverse_concLeTwoTreeDigraph`,
    `isTree_toSimpleGraphInclusive_concLeTwoTreeDigraph`, `inTreeDepth_concLeTwoTreeDigraph`.
  - `\label{7}`: `isNumericalSemigroup_sdiff_singleton_iff_mem_minimalGenerators`.
  - `\label{8}`: `eraseMinGen_mem_concLeTwoFixedMult`,
    `mem_childrenSet_concLeTwoTreeDigraph_iff`, `coe_childrenSet_concLeTwoTreeDigraph`.
  - `\label{9}`: `concLeTwoFixedMult_three_eq`, `example_nine_tree_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section EvaluationHelpers

/-- If `a ∈ s` is positive and `AddSubmonoid.closure s` contains the interval `[c, c + a)`, then
`AddSubmonoid.closure s` contains every natural number `n ≥ c`. -/
theorem mem_closure_of_ge {s : Set ℕ} {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ AddSubmonoid.closure s) {n : ℕ} (hn : c ≤ n) :
    n ∈ AddSubmonoid.closure s := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k (c + a) with hk | hk
    · exact hbase k hn hk
    · simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using
        add_mem (ih (k - a) (by omega) (by omega)) (AddSubmonoid.subset_closure ha)

/-- Explicit membership characterization for `AddSubmonoid.closure s` from generator containment,
additivity of `P`, a base step `a ∈ s`, and membership of `[c, c + a)` together with elements `< c`.
-/
theorem mem_closure_iff_of_add_of_ge {s : Set ℕ} {P : ℕ → Prop} (hP0 : P 0)
    (hPs : ∀ x ∈ s, P x) (hPadd : ∀ a b, P a → P b → P (a + b))
    {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbelow : ∀ n, n < c → P n → n ∈ AddSubmonoid.closure s)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ AddSubmonoid.closure s) (n : ℕ) :
    n ∈ AddSubmonoid.closure s ↔ P n := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · induction hn using closure_induction with
    | mem x hx => exact hPs x hx
    | zero => exact hP0
    | add _ _ _ _ iha ihb => exact hPadd _ _ iha ihb
  · rcases lt_or_ge n c with hlt | hge
    · exact hbelow n hlt hn
    · exact mem_closure_of_ge ha hapos hbase hge

/-- An additive submonoid of `ℕ` containing all `n ≥ c` is a numerical semigroup. -/
theorem isNumericalSemigroup_of_forall_ge {S : AddSubmonoid ℕ} (c : ℕ)
    (hc : ∀ n, c ≤ n → n ∈ S) : S.IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound S).mpr ⟨c, hc⟩

/-- Characterization of `S.numericalMultiplicity = m` by membership and lower-bound minimality
among positive elements of `S`. -/
theorem numericalMultiplicity_eq_of_forall_mem_imp {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hmpos : 0 < m)
    (hmin : ∀ n ∈ S, 0 < n → m ≤ n) : S.numericalMultiplicity = m :=
  le_antisymm (numericalMultiplicity_le hm hmpos)
    (hmin _ (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS))

/-- If `f ∉ S` and every integer `k > f` belongs to `S`, then `S.numericalFrobenius = f`. -/
theorem numericalFrobenius_eq_of_notMem_of_forall_gt {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hgt : ∀ k, f < k → k ∈ S) : S.numericalFrobenius = f :=
  (numericalFrobenius_eq_natCast_iff S f).mpr ⟨hf, hgt⟩

/-- If `f ∉ S` and every integer `k > f` belongs to `S`, then `S.numericalConductor = f + 1`. -/
theorem numericalConductor_eq_of_notMem_of_forall_gt {S : AddSubmonoid ℕ} {f : ℕ}
    (hf : f ∉ S) (hgt : ∀ k, f < k → k ∈ S) : S.numericalConductor = f + 1 := by
  have h1 := numericalFrobenius_add_one S
  have hF := numericalFrobenius_eq_of_notMem_of_forall_gt hf hgt
  omega

/-- If `0 < c`, `c - 1 ∉ S`, and all `n ≥ c` lie in `S`, then `S.numericalConductor = c`. -/
theorem numericalConductor_eq_of_sub_one_notMem_of_forall_ge {S : AddSubmonoid ℕ} {c : ℕ}
    (hc : 0 < c) (hnot : c - 1 ∉ S) (hge : ∀ n, c ≤ n → n ∈ S) : S.numericalConductor = c := by
  have hc1 := numericalConductor_eq_of_notMem_of_forall_gt hnot fun k hk ↦ hge k (by omega)
  omega

/-- When `S.numericalGaps` equals a `Finset`, `S.numericalGenus` equals its cardinality. -/
theorem numericalGenus_eq_card_of_numericalGaps_eq {S : AddSubmonoid ℕ} {G : Finset ℕ}
    (hG : S.numericalGaps = G) : S.numericalGenus = G.card := by
  rw [numericalGenus_def, hG, Set.ncard_coe_finset]

/-- Gap set as a filtered `Finset.range c` given a decidable membership characterization `P`
holding for all `n ≥ c`. -/
theorem numericalGaps_eq_filter_range {S : AddSubmonoid ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ n, n ∈ S ↔ P n) {c : ℕ} (hc : ∀ n, c ≤ n → P n) :
    S.numericalGaps = ((Finset.range c).filter (fun n ↦ ¬ P n) : Set ℕ) := by
  ext n
  simp only [mem_numericalGaps, hP, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hn ↦ ⟨by_contra fun hge ↦ hn (hc n (Nat.not_lt.mp hge)), hn⟩, fun h ↦ h.2⟩

/-- Genus as the cardinality of a filtered `Finset.range c` given a decidable membership
characterization `P` holding for all `n ≥ c`. -/
theorem numericalGenus_eq_card_filter_range {S : AddSubmonoid ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ n, n ∈ S ↔ P n) {c : ℕ} (hc : ∀ n, c ≤ n → P n) :
    S.numericalGenus = ((Finset.range c).filter (fun n ↦ ¬ P n)).card :=
  numericalGenus_eq_card_of_numericalGaps_eq (numericalGaps_eq_filter_range hP hc)

/-- Bounded characterization of minimal generators using `Finset.Ico 1 x`. -/
theorem isMinimalGenerator_iff_forall_Ico {S : AddSubmonoid ℕ} {x : ℕ} :
    S.IsMinimalGenerator x ↔
      x ∈ S ∧ 0 < x ∧ ∀ a ∈ Finset.Ico 1 x, a ∈ S → x - a ∈ S → False := by
  rw [isMinimalGenerator_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ha haS hsub ↦ ?_, ?_⟩
  · rw [Finset.mem_Ico] at ha
    exact h a haS (x - a) hsub (by omega) (by omega) (by omega)
  · intro h a ha b hb hap hbpos hab
    exact h a (Finset.mem_Ico.mpr ⟨hap, by omega⟩) ha (by rwa [hab, Nat.add_sub_cancel_left])

/-- Minimal generating set of `AddSubmonoid.closure (A : Set ℕ)` as a filter on `A` using a
decidable membership characterization `P`. -/
theorem minimalGenerators_eq_of_closure_finset {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hclos : AddSubmonoid.closure (A : Set ℕ) = S) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ n, n ∈ S ↔ P n) :
    S.minimalGenerators =
      ((A.filter fun x ↦ 0 < x ∧ ∀ a ∈ Finset.Ico 1 x, P a → P (x - a) → False) : Set ℕ) := by
  ext x
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff_forall_Ico, Finset.mem_coe,
    Finset.mem_filter]
  constructor
  · intro hx
    have hxA : x ∈ A := by
      have hsub := minimalGenerators_subset_of_closure_eq hclos ((mem_minimalGenerators_iff S).mpr
        (isMinimalGenerator_iff_forall_Ico.mpr hx))
      simpa using hsub
    exact ⟨hxA, hx.2.1, fun a ha hPa hPsub ↦
      hx.2.2 a ha ((hP a).mpr hPa) ((hP (x - a)).mpr hPsub)⟩
  · rintro ⟨hxA, hxpos, hnd⟩
    have hxS : x ∈ S := hclos ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hxA)
    exact ⟨hxS, hxpos, fun a ha haS hsub ↦ hnd a ha ((hP a).mp haS) ((hP (x - a)).mp hsub)⟩

/-- For any numerical semigroup `S` of multiplicity `m`, `m - 1 ≤ S.numericalGenus`. -/
theorem sub_one_le_numericalGenus {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.numericalMultiplicity - 1 ≤ S.numericalGenus := by
  have hgaps : Set.Ico 1 S.numericalMultiplicity ⊆ S.numericalGaps := fun n hn ↦ by
    rw [mem_numericalGaps]
    intro hnS
    have hle := numericalMultiplicity_le hnS hn.1
    exact absurd hle (not_le_of_gt hn.2)
  have hcard : (Set.Ico 1 S.numericalMultiplicity).ncard = S.numericalMultiplicity - 1 := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
  rw [← hcard, numericalGenus_def]
  exact Set.ncard_le_ncard hgaps hS.finite_numericalGaps

end EvaluationHelpers

section SectionOne

/-- The least element of `S : AddSubmonoid ℕ` strictly greater than `s` (defaulting to `0` when
no such element exists). -/
noncomputable def nextIn (S : AddSubmonoid ℕ) (s : ℕ) : ℕ :=
  sInf {x : ℕ | x ∈ S ∧ s < x}

/-- Definitional unfolding of `nextIn`. -/
lemma nextIn_def (S : AddSubmonoid ℕ) (s : ℕ) :
    nextIn S s = sInf {x : ℕ | x ∈ S ∧ s < x} := rfl

private lemma nonempty_nextIn_set {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (s : ℕ) :
    {x : ℕ | x ∈ S ∧ s < x}.Nonempty :=
  ⟨max S.numericalConductor (s + 1),
    mem_of_numericalConductor_le hS (le_max_left _ _), by omega⟩

/-- For a numerical semigroup `S`, `nextIn S s` belongs to `S`. -/
theorem nextIn_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (s : ℕ) :
    nextIn S s ∈ S :=
  (Nat.sInf_mem (nonempty_nextIn_set hS s)).1

/-- For a numerical semigroup `S`, `s < nextIn S s`. -/
theorem lt_nextIn {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (s : ℕ) :
    s < nextIn S s :=
  (Nat.sInf_mem (nonempty_nextIn_set hS s)).2

/-- Any element `x ∈ S` strictly greater than `s` bounds `nextIn S s` from above. -/
theorem nextIn_le {S : AddSubmonoid ℕ} {s x : ℕ} (hx : x ∈ S) (hsx : s < x) :
    nextIn S s ≤ x :=
  Nat.sInf_le ⟨hx, hsx⟩

/-- Every integer strictly between `s` and `nextIn S s` is outside `S`. -/
theorem notMem_of_lt_nextIn {S : AddSubmonoid ℕ} {s x : ℕ} (hsx : s < x)
    (hxlt : x < nextIn S s) : x ∉ S :=
  fun hxS ↦ absurd (nextIn_le hxS hsx) (not_le_of_gt hxlt)

/-- For a numerical semigroup `S`, `nextIn S s` is the least element of `{x ∈ S | s < x}`. -/
theorem isLeast_nextIn {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (s : ℕ) :
    IsLeast {x : ℕ | x ∈ S ∧ s < x} (nextIn S s) :=
  ⟨⟨nextIn_mem hS s, lt_nextIn hS s⟩, fun _ hx ↦ nextIn_le hx.1 hx.2⟩

/-- Characterization of `nextIn S s = t` for a numerical semigroup `S`. -/
theorem nextIn_eq_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (s t : ℕ) :
    nextIn S s = t ↔ t ∈ S ∧ s < t ∧ ∀ x ∈ S, s < x → t ≤ x :=
  ⟨fun h ↦ h ▸ ⟨nextIn_mem hS s, lt_nextIn hS s, fun _ hx hsx ↦ nextIn_le hx hsx⟩,
    fun ⟨htS, hst, hmin⟩ ↦
      le_antisymm (nextIn_le htS hst) (hmin _ (nextIn_mem hS s) (lt_nextIn hS s))⟩

/-- Whenever `s + 1 ∈ S`, `nextIn S s = s + 1`. -/
theorem nextIn_succ_of_succ_mem {S : AddSubmonoid ℕ} {s : ℕ} (hs1 : s + 1 ∈ S) :
    nextIn S s = s + 1 :=
  le_antisymm (nextIn_le hs1 (Nat.lt_succ_self s))
    (Nat.sInf_mem (s := {x : ℕ | x ∈ S ∧ s < x}) ⟨s + 1, hs1, Nat.lt_succ_self s⟩).2

/-- Whenever `s + 1 ∉ S` and `s + 2 ∈ S`, `nextIn S s = s + 2`. -/
theorem nextIn_eq_add_two_of_notMem_of_mem {S : AddSubmonoid ℕ} {s : ℕ} (h1 : s + 1 ∉ S)
    (h2 : s + 2 ∈ S) : nextIn S s = s + 2 := by
  have hmem := Nat.sInf_mem (s := {x : ℕ | x ∈ S ∧ s < x}) ⟨s + 2, h2, by omega⟩
  change nextIn S s ∈ S ∧ s < nextIn S s at hmem
  have hne : nextIn S s ≠ s + 1 := fun heq ↦ h1 (heq ▸ hmem.1)
  have hle : nextIn S s ≤ s + 2 := nextIn_le h2 (by omega)
  omega

/-- Above the conductor of a numerical semigroup `S`, `nextIn S s = s + 1`. -/
theorem nextIn_of_numericalConductor_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : S.numericalConductor ≤ s) : nextIn S s = s + 1 :=
  nextIn_succ_of_succ_mem (mem_of_numericalConductor_le hS (by omega))

/-- For `⊤ : AddSubmonoid ℕ`, `nextIn ⊤ s = s + 1`. -/
@[simp, grind =]
theorem nextIn_top (s : ℕ) : nextIn ⊤ s = s + 1 :=
  nextIn_succ_of_succ_mem trivial

/-- The concentration `C(S) = max {nextIn S s - s | s ∈ S \ {0}}` of an additive submonoid
`S : AddSubmonoid ℕ` (defaulting to `0` when `S = ⊥`). -/
noncomputable def numericalConcentration (S : AddSubmonoid ℕ) : ℕ :=
  sSup {k : ℕ | ∃ s ∈ S, s ≠ 0 ∧ k = nextIn S s - s}

/-- Definitional unfolding of `numericalConcentration`. -/
lemma numericalConcentration_def (S : AddSubmonoid ℕ) :
    numericalConcentration S = sSup {k : ℕ | ∃ s ∈ S, s ≠ 0 ∧ k = nextIn S s - s} := rfl

/-- For any numerical semigroup `S`, the gap-difference set defining `numericalConcentration S`
is bounded above (by `S.numericalMultiplicity`). -/
theorem bddAbove_concentrationSet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    BddAbove {k : ℕ | ∃ s ∈ S, s ≠ 0 ∧ k = nextIn S s - s} := by
  refine ⟨S.numericalMultiplicity, ?_⟩
  rintro _ ⟨s, hs, -, rfl⟩
  have hm_mem : S.numericalMultiplicity ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hle : nextIn S s ≤ s + S.numericalMultiplicity :=
    nextIn_le (S.add_mem hs hm_mem) (by omega)
  omega

/-- For any numerical semigroup `S`, the gap-difference set defining `numericalConcentration S`
is nonempty. -/
theorem nonempty_concentrationSet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    {k : ℕ | ∃ s ∈ S, s ≠ 0 ∧ k = nextIn S s - s}.Nonempty :=
  ⟨nextIn S S.numericalMultiplicity - S.numericalMultiplicity, S.numericalMultiplicity,
    numericalMultiplicity_mem hS, (numericalMultiplicity_pos hS).ne', rfl⟩

/-- Every nonzero `s ∈ S` satisfies `nextIn S s - s ≤ numericalConcentration S`. -/
theorem sub_le_numericalConcentration {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {s : ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) : nextIn S s - s ≤ numericalConcentration S :=
  le_csSup (bddAbove_concentrationSet hS) ⟨s, hs, hs0, rfl⟩

/-- Every numerical semigroup has concentration at least `1`. -/
theorem one_le_numericalConcentration {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    1 ≤ numericalConcentration S := by
  have hm := numericalMultiplicity_mem hS
  have hm0 : S.numericalMultiplicity ≠ 0 := (numericalMultiplicity_pos hS).ne'
  have hlt := lt_nextIn hS S.numericalMultiplicity
  exact le_trans (by omega) (sub_le_numericalConcentration hS hm hm0)

/-- The concentration of a numerical semigroup never exceeds its multiplicity. -/
theorem numericalConcentration_le_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : numericalConcentration S ≤ S.numericalMultiplicity := by
  refine csSup_le (nonempty_concentrationSet hS) ?_
  rintro _ ⟨s, hs, -, rfl⟩
  have hle := nextIn_le (S.add_mem hs (numericalMultiplicity_mem hS))
    (Nat.lt_add_of_pos_right (numericalMultiplicity_pos hS))
  omega

/-- Every numerical semigroup attains its concentration at some nonzero element `s ∈ S`. -/
theorem exists_mem_nextIn_sub_eq_numericalConcentration {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∃ s ∈ S, s ≠ 0 ∧ nextIn S s - s = numericalConcentration S := by
  obtain ⟨s, hs, hs0, hEq⟩ :=
    Nat.sSup_mem (nonempty_concentrationSet hS) (bddAbove_concentrationSet hS)
  exact ⟨s, hs, hs0, hEq.symm⟩

/-- Upper-bound characterization of `numericalConcentration S ≤ k`. -/
theorem numericalConcentration_le_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {k : ℕ} :
    numericalConcentration S ≤ k ↔ ∀ s ∈ S, s ≠ 0 → nextIn S s - s ≤ k := by
  refine ⟨fun h _ hs hs0 ↦ (sub_le_numericalConcentration hS hs hs0).trans h, fun h ↦ ?_⟩
  refine csSup_le (nonempty_concentrationSet hS) ?_
  rintro _ ⟨s, hs, hs0, rfl⟩
  exact h s hs hs0

/-- The full numerical semigroup `⊤` has concentration `1`. -/
@[simp, grind =]
theorem numericalConcentration_top : numericalConcentration ⊤ = 1 :=
  le_antisymm
    ((numericalConcentration_le_iff isNumericalSemigroup_top).mpr fun s _ _ ↦ by simp)
    (one_le_numericalConcentration isNumericalSemigroup_top)

/-- The half-line (ordinary) numerical semigroup `△(m) = {0, m, m + 1, ...}` for `m ≥ 1`, defined
via `deltaSemigroup (m - 1)` (equal to `⊤` at `m = 0, 1`). -/
def halfLineSemigroup (m : ℕ) : AddSubmonoid ℕ := deltaSemigroup (m - 1)

/-- Definitional unfolding of `halfLineSemigroup`. -/
lemma halfLineSemigroup_def (m : ℕ) : halfLineSemigroup m = deltaSemigroup (m - 1) := rfl

/-- At `m = 0`, `halfLineSemigroup 0 = ⊤`. -/
@[simp] theorem halfLineSemigroup_zero : halfLineSemigroup 0 = ⊤ := by
  rw [halfLineSemigroup_def]; simp

/-- At `m = 1`, `halfLineSemigroup 1 = ⊤`. -/
@[simp] theorem halfLineSemigroup_one : halfLineSemigroup 1 = ⊤ := by
  rw [halfLineSemigroup_def]; simp

/-- Membership characterization of `halfLineSemigroup m`. -/
@[simp, grind =]
theorem mem_halfLineSemigroup_iff {m n : ℕ} : n ∈ halfLineSemigroup m ↔ n = 0 ∨ m ≤ n := by
  rw [halfLineSemigroup_def, mem_deltaSemigroup_iff]; omega

/-- For every `m : ℕ`, `halfLineSemigroup m` is a numerical semigroup. -/
theorem isNumericalSemigroup_halfLineSemigroup (m : ℕ) :
    (halfLineSemigroup m).IsNumericalSemigroup :=
  isNumericalSemigroup_deltaSemigroup (m - 1)

/-- For `0 < m`, `halfLineSemigroup m` has multiplicity `m`. -/
theorem numericalMultiplicity_halfLineSemigroup {m : ℕ} (hm : 0 < m) :
    (halfLineSemigroup m).numericalMultiplicity = m := by
  rw [halfLineSemigroup_def, numericalMultiplicity_deltaSemigroup]; omega

/-- For `2 ≤ m`, `halfLineSemigroup m` has Frobenius number `m - 1`. -/
theorem numericalFrobenius_halfLineSemigroup {m : ℕ} (hm : 2 ≤ m) :
    (halfLineSemigroup m).numericalFrobenius = ((m - 1 : ℕ) : ℤ) := by
  rw [halfLineSemigroup_def, numericalFrobenius_deltaSemigroup (by omega)]

/-- `halfLineSemigroup m` has genus `m - 1`. -/
theorem numericalGenus_halfLineSemigroup (m : ℕ) :
    (halfLineSemigroup m).numericalGenus = m - 1 := by
  rw [halfLineSemigroup_def, numericalGenus_deltaSemigroup]

/-- For `0 < m`, the minimal generating set of `halfLineSemigroup m` is `Set.Icc m (2 * m - 1)`. -/
theorem minimalGenerators_halfLineSemigroup {m : ℕ} (hm : 0 < m) :
    (halfLineSemigroup m).minimalGenerators = Set.Icc m (2 * m - 1) := by
  rw [halfLineSemigroup_def, minimalGenerators_deltaSemigroup]
  congr 1 <;> omega

/-- Every `halfLineSemigroup m` has concentration `1`. -/
theorem numericalConcentration_halfLineSemigroup (m : ℕ) :
    numericalConcentration (halfLineSemigroup m) = 1 := by
  have hns := isNumericalSemigroup_halfLineSemigroup m
  refine le_antisymm ((numericalConcentration_le_iff hns).mpr fun s hs hs0 ↦ ?_)
    (one_le_numericalConcentration hns)
  rw [mem_halfLineSemigroup_iff] at hs
  have hs1 : s + 1 ∈ halfLineSemigroup m := mem_halfLineSemigroup_iff.mpr (Or.inr (by omega))
  rw [nextIn_succ_of_succ_mem hs1]; omega

/-- Predicate asserting that `S` is a half-line (ordinary) numerical semigroup `△(m)` for some
positive `m : ℕ`. -/
def IsHalfLineNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ ∃ m : ℕ, 0 < m ∧ S = halfLineSemigroup m

/-- Definitional unfolding of `IsHalfLineNumerical`. -/
lemma isHalfLineNumerical_def (S : AddSubmonoid ℕ) :
    IsHalfLineNumerical S =
      (S.IsNumericalSemigroup ∧ ∃ m : ℕ, 0 < m ∧ S = halfLineSemigroup m) := rfl

/-- Characterization of `IsHalfLineNumerical`. -/
@[simp, grind =]
theorem isHalfLineNumerical_iff {S : AddSubmonoid ℕ} :
    IsHalfLineNumerical S ↔ S.IsNumericalSemigroup ∧ ∃ m : ℕ, 0 < m ∧ S = halfLineSemigroup m :=
  .rfl

/-- A numerical semigroup `S` is half-line iff `S = halfLineSemigroup S.numericalMultiplicity`. -/
theorem isHalfLineNumerical_iff_eq_halfLine_multiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsHalfLineNumerical S ↔ S = halfLineSemigroup S.numericalMultiplicity := by
  rw [isHalfLineNumerical_iff]
  refine ⟨fun ⟨_, m, hm, hEq⟩ ↦ ?_, fun hEq ↦ ⟨hS, S.numericalMultiplicity,
    numericalMultiplicity_pos hS, hEq⟩⟩
  subst hEq; rw [numericalMultiplicity_halfLineSemigroup hm]

/-- The full submonoid `⊤` is half-line (`⊤ = halfLineSemigroup 1`). -/
theorem isHalfLineNumerical_top : IsHalfLineNumerical ⊤ :=
  isHalfLineNumerical_iff.mpr ⟨isNumericalSemigroup_top, 1, one_pos, halfLineSemigroup_one.symm⟩

/-- Every `halfLineSemigroup m` is a half-line numerical semigroup. -/
theorem isHalfLineNumerical_halfLineSemigroup (m : ℕ) :
    IsHalfLineNumerical (halfLineSemigroup m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using isHalfLineNumerical_top
  · exact isHalfLineNumerical_iff.mpr ⟨isNumericalSemigroup_halfLineSemigroup m, m, hm, rfl⟩

/-- A numerical semigroup has concentration `1` if and only if it is half-line. -/
theorem numericalConcentration_eq_one_iff_isHalfLineNumerical {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalConcentration S = 1 ↔ IsHalfLineNumerical S := by
  constructor
  · intro hconc
    rw [isHalfLineNumerical_iff_eq_halfLine_multiplicity hS]
    have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
    have hge_mem : ∀ k : ℕ, S.numericalMultiplicity + k ∈ S := by
      intro k; induction k with
      | zero => simpa using numericalMultiplicity_mem hS
      | succ k ih =>
        have hsub := (numericalConcentration_le_iff hS).mp hconc.le
          (S.numericalMultiplicity + k) ih (by omega)
        have hlt := lt_nextIn hS (S.numericalMultiplicity + k)
        have hnext : nextIn S (S.numericalMultiplicity + k) = S.numericalMultiplicity + (k + 1) :=
          by omega
        rw [← hnext]; exact nextIn_mem hS (S.numericalMultiplicity + k)
    ext n; rw [mem_halfLineSemigroup_iff]
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr (numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0))
    · rcases h with rfl | hmn
      · exact S.zero_mem
      · have hadd : S.numericalMultiplicity + (n - S.numericalMultiplicity) = n := by omega
        rw [← hadd]; exact hge_mem (n - S.numericalMultiplicity)
  · intro hhalf
    obtain ⟨_, m, _, rfl⟩ := isHalfLineNumerical_iff.mp hhalf
    exact numericalConcentration_halfLineSemigroup m

/-- Any non-half-line numerical semigroup has concentration at least `2`. -/
theorem two_le_numericalConcentration_of_not_isHalfLineNumerical {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : ¬ IsHalfLineNumerical S) :
    2 ≤ numericalConcentration S := by
  have h1 := one_le_numericalConcentration hS
  have hne1 : numericalConcentration S ≠ 1 :=
    (numericalConcentration_eq_one_iff_isHalfLineNumerical hS).not.mpr hne
  omega

/-- The set `C₂[m]` of numerical semigroups with concentration `2` and multiplicity `m`. -/
def concTwoFixedMult (m : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalMultiplicity = m}

/-- Definitional unfolding of `concTwoFixedMult`. -/
lemma concTwoFixedMult_def (m : ℕ) :
    concTwoFixedMult m =
      {S | S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalMultiplicity = m} :=
  rfl

/-- Membership characterization of `concTwoFixedMult`. -/
@[simp, grind =]
theorem mem_concTwoFixedMult_iff {m : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ concTwoFixedMult m ↔
      S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalMultiplicity = m := .rfl

/-- The set `C₂≤[m]` of numerical semigroups with concentration at most `2` and multiplicity `m`. -/
def concLeTwoFixedMult (m : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | S.IsNumericalSemigroup ∧ numericalConcentration S ≤ 2 ∧ S.numericalMultiplicity = m}

/-- Definitional unfolding of `concLeTwoFixedMult`. -/
lemma concLeTwoFixedMult_def (m : ℕ) :
    concLeTwoFixedMult m =
      {S | S.IsNumericalSemigroup ∧ numericalConcentration S ≤ 2 ∧ S.numericalMultiplicity = m} :=
  rfl

/-- Membership characterization of `concLeTwoFixedMult`. -/
@[simp, grind =]
theorem mem_concLeTwoFixedMult_iff {m : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ concLeTwoFixedMult m ↔
      S.IsNumericalSemigroup ∧ numericalConcentration S ≤ 2 ∧ S.numericalMultiplicity = m := .rfl

end SectionOne

section SectionTwo

private lemma concentration_le_two_imp_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hconc : numericalConcentration S ≤ 2) :
    ∀ h, h ∉ S → S.numericalMultiplicity < h → h + 1 ∈ S := by
  intro h hh_not hmh
  let A : Set ℕ := {x ∈ S | x < h}
  have hneA : A.Nonempty := ⟨S.numericalMultiplicity, numericalMultiplicity_mem hS, hmh⟩
  have hbddA : BddAbove A := ⟨h, fun _ hx ↦ hx.2.le⟩
  let s := sSup A
  have hs_mem : s ∈ A := Nat.sSup_mem hneA hbddA
  have hm_le : S.numericalMultiplicity ≤ s :=
    le_csSup hbddA ⟨numericalMultiplicity_mem hS, hmh⟩
  have hs_ne0 : s ≠ 0 := by have := numericalMultiplicity_pos hS; omega
  have hsub : nextIn S s - s ≤ 2 := (numericalConcentration_le_iff hS).mp hconc s hs_mem.1 hs_ne0
  have hnext_gt : h < nextIn S s := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hh_not (heq ▸ nextIn_mem hS s)
    · have hle_s : nextIn S s ≤ s := le_csSup hbddA ⟨nextIn_mem hS s, hlt⟩
      have hs_lt := lt_nextIn hS s
      omega
  have hs_lt_h : s < h := hs_mem.2
  have hnext_eq : nextIn S s = h + 1 := by omega
  exact hnext_eq ▸ nextIn_mem hS s

private lemma notMem_imp_mem_add {S : AddSubmonoid ℕ}
    (hnot : ∀ h, h ∉ S → S.numericalMultiplicity < h → h + 1 ∈ S) :
    ∀ s ∈ S, s ≠ 0 → s + 1 ∈ S ∨ s + 2 ∈ S := by
  intro s hs hs0
  by_cases hs1 : s + 1 ∈ S
  · exact Or.inl hs1
  · have hm_le : S.numericalMultiplicity ≤ s := numericalMultiplicity_le hs (Nat.pos_of_ne_zero hs0)
    exact Or.inr (hnot (s + 1) hs1 (by omega))

private lemma minimalGenerators_imp_concentration_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hmin : ∀ x ∈ S.minimalGenerators, x + 1 ∈ S ∨ x + 2 ∈ S) :
    numericalConcentration S ≤ 2 := by
  refine (numericalConcentration_le_iff hS).mpr fun s hs hs0 ↦ ?_
  have hclos : s ∈ AddSubmonoid.closure S.minimalGenerators := S.closure_minimalGenerators.symm ▸ hs
  have hstep : ∀ t ∈ AddSubmonoid.closure S.minimalGenerators,
      t = 0 ∨ (t + 1 ∈ S ∨ t + 2 ∈ S) := by
    intro t ht
    induction ht using closure_induction with
    | mem x hx => exact Or.inr (hmin x hx)
    | zero => exact Or.inl rfl
    | add a b ha hb iha ihb =>
      rcases iha with rfl | (ha1 | ha2)
      · simpa using ihb
      · have hbS : b ∈ S := S.closure_minimalGenerators ▸ hb
        exact Or.inr (Or.inl ((show a + 1 + b = a + b + 1 by omega) ▸ S.add_mem ha1 hbS))
      · have hbS : b ∈ S := S.closure_minimalGenerators ▸ hb
        exact Or.inr (Or.inr ((show a + 2 + b = a + b + 2 by omega) ▸ S.add_mem ha2 hbS))
  rcases (hstep s hclos).resolve_left hs0 with hs1 | hs2
  · have hle := nextIn_le hs1 (Nat.lt_succ_self s); omega
  · have hle := nextIn_le hs2 (by omega : s < s + 2); omega

/-- Characterization of `numericalConcentration S ≤ 2` via gaps above multiplicity. -/
theorem numericalConcentration_le_two_iff_forall_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalConcentration S ≤ 2 ↔ ∀ h, h ∉ S → S.numericalMultiplicity < h → h + 1 ∈ S :=
  ⟨concentration_le_two_imp_notMem hS, fun h ↦
    minimalGenerators_imp_concentration_le_two hS fun x hx ↦
      notMem_imp_mem_add h x (minimalGenerators_subset S hx)
        ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.1.ne'⟩

/-- Characterization of `numericalConcentration S ≤ 2` via nonzero elements of `S`. -/
theorem numericalConcentration_le_two_iff_forall_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalConcentration S ≤ 2 ↔ ∀ s ∈ S, s ≠ 0 → s + 1 ∈ S ∨ s + 2 ∈ S :=
  ⟨fun h ↦ notMem_imp_mem_add (concentration_le_two_imp_notMem hS h), fun h ↦
    minimalGenerators_imp_concentration_le_two hS fun x hx ↦
      h x (minimalGenerators_subset S hx)
        ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.1.ne'⟩

/-- Characterization of `numericalConcentration S ≤ 2` via minimal generators of `S`. -/
theorem numericalConcentration_le_two_iff_forall_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    numericalConcentration S ≤ 2 ↔ ∀ x ∈ S.minimalGenerators, x + 1 ∈ S ∨ x + 2 ∈ S :=
  ⟨fun h x hx ↦ (numericalConcentration_le_two_iff_forall_mem hS).mp h x
      (minimalGenerators_subset S hx)
      ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.1.ne',
    minimalGenerators_imp_concentration_le_two hS⟩

private lemma numericalConcentration_eq_two_iff_le_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : ¬ IsHalfLineNumerical S) :
    numericalConcentration S = 2 ↔ numericalConcentration S ≤ 2 :=
  have h2 := two_le_numericalConcentration_of_not_isHalfLineNumerical hS hne
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h h2⟩

/-- For a non-half-line numerical semigroup `S`, `numericalConcentration S = 2` holds iff
`h + 1 ∈ S` for every gap `h > S.numericalMultiplicity`. -/
theorem numericalConcentration_eq_two_iff_forall_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : ¬ IsHalfLineNumerical S) :
    numericalConcentration S = 2 ↔ ∀ h, h ∉ S → S.numericalMultiplicity < h → h + 1 ∈ S :=
  (numericalConcentration_eq_two_iff_le_two hS hne).trans
    (numericalConcentration_le_two_iff_forall_notMem hS)

/-- For a non-half-line numerical semigroup `S`, `numericalConcentration S = 2` holds iff
`s + 1 ∈ S ∨ s + 2 ∈ S` for every nonzero `s ∈ S`. -/
theorem numericalConcentration_eq_two_iff_forall_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : ¬ IsHalfLineNumerical S) :
    numericalConcentration S = 2 ↔ ∀ s ∈ S, s ≠ 0 → s + 1 ∈ S ∨ s + 2 ∈ S :=
  (numericalConcentration_eq_two_iff_le_two hS hne).trans
    (numericalConcentration_le_two_iff_forall_mem hS)

/-- For a non-half-line numerical semigroup `S`, `numericalConcentration S = 2` holds iff
`x + 1 ∈ S ∨ x + 2 ∈ S` for every minimal generator `x ∈ S.minimalGenerators`. -/
theorem numericalConcentration_eq_two_iff_forall_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : ¬ IsHalfLineNumerical S) :
    numericalConcentration S = 2 ↔ ∀ x ∈ S.minimalGenerators, x + 1 ∈ S ∨ x + 2 ∈ S :=
  (numericalConcentration_eq_two_iff_le_two hS hne).trans
    (numericalConcentration_le_two_iff_forall_minimalGenerators hS)

/-- Four-way equivalence characterizing concentration `2` for non-half-line numerical semigroups. -/
theorem numericalConcentration_eq_two_tfae {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : ¬ IsHalfLineNumerical S) :
    List.TFAE
      [ numericalConcentration S = 2,
        ∀ h, h ∉ S → S.numericalMultiplicity < h → h + 1 ∈ S,
        ∀ s ∈ S, s ≠ 0 → s + 1 ∈ S ∨ s + 2 ∈ S,
        ∀ x ∈ S.minimalGenerators, x + 1 ∈ S ∨ x + 2 ∈ S ] := by
  refine List.tfae_of_forall (b := numericalConcentration S = 2) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (numericalConcentration_eq_two_iff_forall_notMem hS hne).symm
  · exact (numericalConcentration_eq_two_iff_forall_mem hS hne).symm
  · exact (numericalConcentration_eq_two_iff_forall_minimalGenerators hS hne).symm

private lemma mem_closure_add {s : Set ℕ} (a b : ℕ) {c : ℕ} (h : c = a + b)
    (ha : a ∈ s) (hb : b ∈ s) : c ∈ AddSubmonoid.closure s :=
  h ▸ add_mem (AddSubmonoid.subset_closure ha) (AddSubmonoid.subset_closure hb)

private lemma mem_closure_add3 {s : Set ℕ} (a b c : ℕ) {d : ℕ} (h : d = a + b + c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : d ∈ AddSubmonoid.closure s :=
  h ▸ add_mem (add_mem (AddSubmonoid.subset_closure ha) (AddSubmonoid.subset_closure hb))
    (AddSubmonoid.subset_closure hc)

private lemma mem_closure_five_seven_nine_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({5, 7, 9} : Set ℕ) ↔
      n = 0 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ 14 ≤ n := by
  refine mem_closure_iff_of_add_of_ge
    (P := fun k ↦ k = 0 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ 14 ≤ k)
    (a := 5) (c := 14) (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> omega)
    (fun _ _ _ _ ↦ by omega) (by simp) (by decide) ?_ ?_ n
  · rintro k hk (rfl | rfl | rfl | rfl | rfl | rfl | hk14)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact mem_closure_add 5 5 rfl (by simp) (by simp)
    · exact mem_closure_add 5 7 rfl (by simp) (by simp)
    · omega
  · intro k h14 h19; interval_cases k
    · exact mem_closure_add 7 7 rfl (by simp) (by simp)
    · exact mem_closure_add3 5 5 5 rfl (by simp) (by simp) (by simp)
    · exact mem_closure_add 7 9 rfl (by simp) (by simp)
    · exact mem_closure_add3 5 5 7 rfl (by simp) (by simp) (by simp)
    · exact mem_closure_add 9 9 rfl (by simp) (by simp)

/-- The numerical semigroup `⟨5, 7, 9⟩` has concentration `2` and multiplicity `5`. -/
theorem example_two_closure_five_seven_nine :
    let S := AddSubmonoid.closure ({5, 7, 9} : Set ℕ)
    S.IsNumericalSemigroup ∧ numericalConcentration S = 2 ∧ S.numericalMultiplicity = 5 := by
  intro S
  have hS : S.IsNumericalSemigroup :=
    isNumericalSemigroup_of_forall_ge 14 fun n hn ↦
      (mem_closure_five_seven_nine_iff n).mpr (by omega)
  have hm : S.numericalMultiplicity = 5 :=
    numericalMultiplicity_eq_of_forall_mem_imp hS (AddSubmonoid.subset_closure (by simp))
      (by decide) fun n hn hn0 ↦ by rw [mem_closure_five_seven_nine_iff] at hn; omega
  have hne : ¬ IsHalfLineNumerical S := by
    intro hhalf
    have hEq := (isHalfLineNumerical_iff_eq_halfLine_multiplicity hS).mp hhalf
    have h6 : (6 : ℕ) ∈ S := by rw [hEq, hm, mem_halfLineSemigroup_iff]; omega
    rw [mem_closure_five_seven_nine_iff] at h6; omega
  refine ⟨hS, (numericalConcentration_eq_two_iff_forall_minimalGenerators hS hne).mpr ?_, hm⟩
  intro x hx
  have hxA := minimalGenerators_subset_of_closure_eq rfl hx
  rcases hxA with rfl | rfl | rfl
  · exact Or.inr (AddSubmonoid.subset_closure (by simp))
  · exact Or.inr (AddSubmonoid.subset_closure (by simp))
  · exact Or.inl ((mem_closure_five_seven_nine_iff 10).mpr (by omega))

/-- For `2 ≤ m`, `concLeTwoFixedMult m` is the union of `concTwoFixedMult m` and the singleton
`{halfLineSemigroup m}`. -/
theorem concLeTwoFixedMult_eq_union {m : ℕ} (hm : 2 ≤ m) :
    concLeTwoFixedMult m = concTwoFixedMult m ∪ {halfLineSemigroup m} := by
  ext S
  simp only [mem_concLeTwoFixedMult_iff, Set.mem_union, mem_concTwoFixedMult_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hS, hle, hmS⟩
    have h1 := one_le_numericalConcentration hS
    rcases eq_or_lt_of_le hle with h2 | hlt
    · exact Or.inl ⟨hS, h2, hmS⟩
    · have hhalf := (numericalConcentration_eq_one_iff_isHalfLineNumerical hS).mp (by omega)
      exact Or.inr (((isHalfLineNumerical_iff_eq_halfLine_multiplicity hS).mp hhalf).trans
        (by rw [hmS]))
  · rintro (⟨hS, h2, hmS⟩ | rfl)
    · exact ⟨hS, h2.le, hmS⟩
    · exact ⟨isNumericalSemigroup_halfLineSemigroup m,
        by rw [numericalConcentration_halfLineSemigroup]; decide,
        numericalMultiplicity_halfLineSemigroup (by omega)⟩

private lemma ne_top_of_numericalMultiplicity_ge_two {S : AddSubmonoid ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hmS : S.numericalMultiplicity = m) : S ≠ ⊤ := by
  rintro rfl; simp at hmS; omega

private lemma multiplicity_lt_frobenius_of_mem_concTwo {S : AddSubmonoid ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hS : S ∈ concTwoFixedMult m) : (S.numericalMultiplicity : ℤ) < S.numericalFrobenius := by
  obtain ⟨hnum, hconc, hmS⟩ := mem_concTwoFixedMult_iff.mp hS
  have hne : S ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm hmS
  by_contra! hle
  have hne_f : S.numericalFrobenius ≠ (S.numericalMultiplicity : ℤ) := fun hEq ↦
    numericalFrobenius_toNat_notMem hnum hne
      ((show S.numericalFrobenius.toNat = S.numericalMultiplicity by omega) ▸
        numericalMultiplicity_mem hnum)
  have hS_eq : S = halfLineSemigroup S.numericalMultiplicity := by
    ext n; rw [mem_halfLineSemigroup_iff]
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr (numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0))
    · rcases h with rfl | hmn
      · exact S.zero_mem
      · exact mem_of_numericalFrobenius_lt hnum (by omega)
  have h1 : numericalConcentration S = 1 :=
    (numericalConcentration_eq_one_iff_isHalfLineNumerical hnum).mpr
      ((isHalfLineNumerical_iff_eq_halfLine_multiplicity hnum).mpr hS_eq)
  omega

/-- Adjoining the Frobenius number of any `S ∈ concTwoFixedMult m` (`2 ≤ m`) produces an element
of `concLeTwoFixedMult m`. -/
theorem insertFrobenius_mem_concLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoFixedMult m) : S.insertFrobenius ∈ concLeTwoFixedMult m := by
  obtain ⟨hnum, hconc, hmS⟩ := mem_concTwoFixedMult_iff.mp hS
  have hne : S ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm hmS
  have hnum' := isNumericalSemigroup_insertFrobenius hnum
  have hmf : (S.numericalMultiplicity : ℤ) < S.numericalFrobenius :=
    multiplicity_lt_frobenius_of_mem_concTwo hm hS
  refine ⟨hnum', ?_, (numericalMultiplicity_insertFrobenius hnum hne hmf).trans hmS⟩
  rw [numericalConcentration_le_two_iff_forall_mem hnum']
  intro s hs hs0
  rw [mem_insertFrobenius_iff hnum hne] at hs
  rcases hs with rfl | hsS
  · have hfn := numericalFrobenius_nonneg hnum hne
    exact Or.inl ((mem_insertFrobenius_iff hnum hne).mpr
      (Or.inr (mem_of_numericalFrobenius_lt hnum (by omega))))
  · rcases (numericalConcentration_le_two_iff_forall_mem hnum).mp hconc.le s hsS hs0 with h1 | h2
    · exact Or.inl ((mem_insertFrobenius_iff hnum hne).mpr (Or.inr h1))
    · exact Or.inr ((mem_insertFrobenius_iff hnum hne).mpr (Or.inr h2))

/-- Iterated Frobenius insertion stabilizing at `halfLineSemigroup m`. -/
noncomputable def insertFrobIter (m : ℕ) (S : AddSubmonoid ℕ) (n : ℕ) : AddSubmonoid ℕ :=
  Nat.rec S (fun _ T ↦
    @ite (AddSubmonoid ℕ) (T = halfLineSemigroup m) (Classical.propDecidable _)
      (halfLineSemigroup m) T.insertFrobenius) n

/-- Definitional unfolding of `insertFrobIter`. -/
lemma insertFrobIter_def (m : ℕ) (S : AddSubmonoid ℕ) (n : ℕ) :
    insertFrobIter m S n = Nat.rec S (fun _ T ↦
      @ite (AddSubmonoid ℕ) (T = halfLineSemigroup m) (Classical.propDecidable _)
        (halfLineSemigroup m) T.insertFrobenius) n := rfl

/-- Base case `n = 0` of `insertFrobIter`. -/
@[simp, grind =]
theorem insertFrobIter_zero (m : ℕ) (S : AddSubmonoid ℕ) : insertFrobIter m S 0 = S := rfl

/-- Step equation `n + 1` of `insertFrobIter`. -/
@[simp, grind =]
theorem insertFrobIter_succ (m : ℕ) (S : AddSubmonoid ℕ) (n : ℕ) :
    insertFrobIter m S (n + 1) =
      @ite (AddSubmonoid ℕ) (insertFrobIter m S n = halfLineSemigroup m) (Classical.propDecidable _)
        (halfLineSemigroup m) (insertFrobIter m S n).insertFrobenius := rfl

/-- Step simplification of `insertFrobIter` when the current term is `halfLineSemigroup m`. -/
theorem insertFrobIter_succ_of_eq {m : ℕ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : insertFrobIter m S n = halfLineSemigroup m) :
    insertFrobIter m S (n + 1) = halfLineSemigroup m := by
  classical
  rw [insertFrobIter_succ, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

/-- Step simplification of `insertFrobIter` when the current term differs from
`halfLineSemigroup m`. -/
theorem insertFrobIter_succ_of_ne {m : ℕ} {S : AddSubmonoid ℕ} {n : ℕ}
    (h : insertFrobIter m S n ≠ halfLineSemigroup m) :
    insertFrobIter m S (n + 1) = (insertFrobIter m S n).insertFrobenius := by
  classical
  rw [insertFrobIter_succ, ite_eq_right_iff]; exact fun hp ↦ absurd hp h

/-- For `0 < m`, `halfLineSemigroup m ∈ concLeTwoFixedMult m`. -/
theorem halfLineSemigroup_mem_concLeTwoFixedMult {m : ℕ} (hm : 0 < m) :
    halfLineSemigroup m ∈ concLeTwoFixedMult m :=
  ⟨isNumericalSemigroup_halfLineSemigroup m,
    by rw [numericalConcentration_halfLineSemigroup]; decide,
    numericalMultiplicity_halfLineSemigroup hm⟩

private lemma insertFrob_mem_of_ne {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concLeTwoFixedMult m) (hne : S ≠ halfLineSemigroup m) :
    S.insertFrobenius ∈ concLeTwoFixedMult m := by
  rw [concLeTwoFixedMult_eq_union hm] at hS
  exact insertFrobenius_mem_concLeTwoFixedMult hm (hS.resolve_right hne)

/-- Every iterate `insertFrobIter m S n` stays inside `concLeTwoFixedMult m`. -/
theorem insertFrobIter_mem_concLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concLeTwoFixedMult m) : ∀ n : ℕ, insertFrobIter m S n ∈ concLeTwoFixedMult m := by
  classical
  intro n; induction n with
  | zero => exact hS
  | succ n ih =>
    by_cases hhalf : insertFrobIter m S n = halfLineSemigroup m
    · rw [insertFrobIter_succ_of_eq hhalf]
      exact halfLineSemigroup_mem_concLeTwoFixedMult (by omega)
    · rw [insertFrobIter_succ_of_ne hhalf]; exact insertFrob_mem_of_ne hm ih hhalf

private lemma insertFrobIter_succ_eq_apply {m : ℕ} (S : AddSubmonoid ℕ) (n : ℕ) :
    insertFrobIter m S (n + 1) = insertFrobIter m (insertFrobIter m S 1) n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : insertFrobIter m S (n + 1) = halfLineSemigroup m
    · have h1 : insertFrobIter m (insertFrobIter m S 1) n = halfLineSemigroup m := by rwa [← ih]
      rw [insertFrobIter_succ_of_eq h, insertFrobIter_succ_of_eq h1]
    · have h1 : insertFrobIter m (insertFrobIter m S 1) n ≠ halfLineSemigroup m := by rwa [← ih]
      rw [insertFrobIter_succ_of_ne h, ih, insertFrobIter_succ_of_ne h1]

/-- Iterated Frobenius insertion from any `S ∈ concLeTwoFixedMult m` (`2 ≤ m`) eventually reaches
`halfLineSemigroup m`. -/
theorem exists_insertFrobIter_eq_halfLineSemigroup {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concLeTwoFixedMult m) :
    ∃ k : ℕ, insertFrobIter m S k = halfLineSemigroup m := by
  have hmain : ∀ g : ℕ, ∀ T ∈ concLeTwoFixedMult m, T.numericalGenus = g →
      ∃ k : ℕ, insertFrobIter m T k = halfLineSemigroup m := by
    intro g; induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro T hT hg
      by_cases hhalf : T = halfLineSemigroup m
      · exact ⟨0, by simp [hhalf]⟩
      · have hne : T ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm hT.2.2
        have hgen : T.insertFrobenius.numericalGenus + 1 = T.numericalGenus :=
          numericalGenus_insertFrobenius hT.1 hne
        have hT' := insertFrob_mem_of_ne hm hT hhalf
        obtain ⟨k, hk⟩ := ih T.insertFrobenius.numericalGenus (by omega) T.insertFrobenius hT' rfl
        refine ⟨k + 1, ?_⟩
        rw [insertFrobIter_succ_eq_apply, insertFrobIter_succ_of_ne (by simpa using hhalf)]
        exact hk
  exact hmain S.numericalGenus S hS rfl

/-- The parent-oriented digraph on `concLeTwoFixedMult m`, with an arc `S → T` whenever `T`
(embedded in `ℤ`) equals `S` with `S.numericalFrobenius` adjoined. -/
def concLeTwoTreeDigraph (m : ℕ) :
    Digraph {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} where
  Adj S T :=
    (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
      insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ))

/-- Definitional unfolding of `concLeTwoTreeDigraph`. -/
lemma concLeTwoTreeDigraph_def (m : ℕ) :
    concLeTwoTreeDigraph m = ⟨fun S T ↦
      (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
        insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ))⟩ := rfl

/-- Adjacency characterization for `concLeTwoTreeDigraph`. -/
@[simp, grind =]
theorem concLeTwoTreeDigraph_adj {m : ℕ}
    (S T : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}) :
    (concLeTwoTreeDigraph m).Adj S T ↔
      (Nat.cast '' (T.1 : Set ℕ) : Set ℤ) =
        insert S.1.numericalFrobenius (Nat.cast '' (S.1 : Set ℕ)) := .rfl

/-- For `2 ≤ m`, adjacency `S → T` in `concLeTwoTreeDigraph m` holds if and only if
`S.1 ≠ halfLineSemigroup m` and `T.1 = S.1.insertFrobenius`. -/
theorem concLeTwoTreeDigraph_adj_iff {m : ℕ} (hm : 2 ≤ m)
    {S T : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}} :
    (concLeTwoTreeDigraph m).Adj S T ↔ S.1 ≠ halfLineSemigroup m ∧ T.1 = S.1.insertFrobenius := by
  have hS := S.2.1
  have hSne : S.1 ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm S.2.2.2
  have hf : (S.1.numericalFrobenius.toNat : ℤ) = S.1.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hSne)
  rw [concLeTwoTreeDigraph_adj]
  constructor
  · intro hEq
    have hT_eq : T.1 = S.1.insertFrobenius := by
      apply SetLike.coe_injective
      rw [coe_insertFrobenius hS hSne]
      have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := fun _ _ h ↦ by omega
      apply Set.image_injective.mpr hinj
      rw [hEq, Set.image_insert_eq, hf]
    refine ⟨fun hhalf ↦ ?_, hT_eq⟩
    have hm1_mem : m - 1 ∈ T.1 := by
      rw [hT_eq, mem_insertFrobenius_iff hS hSne, hhalf, numericalFrobenius_halfLineSemigroup hm,
        Int.toNat_natCast]
      exact Or.inl rfl
    have hle := T.2.2.2 ▸ numericalMultiplicity_le hm1_mem (by omega)
    omega
  · rintro ⟨_, hT_eq⟩
    rw [hT_eq, coe_insertFrobenius hS hSne, Set.image_insert_eq, hf]

private lemma concLeTwoTreeDigraph_parent_spec {m : ℕ} (hm : 2 ≤ m) :
    let r : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} :=
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
    let parent : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} →
        {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} :=
      fun S ↦ ⟨insertFrobIter m S.1 1, insertFrobIter_mem_concLeTwoFixedMult hm S.2 1⟩
    (∀ u v, (concLeTwoTreeDigraph m).Adj u v ↔ u ≠ r ∧ parent u = v) ∧
      (∀ u, u ≠ r → (parent u).1.numericalGenus < u.1.numericalGenus) := by
  intro r parent
  refine ⟨fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [concLeTwoTreeDigraph_adj_iff hm, Subtype.ext_iff]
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
    have htop : u.1 ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm u.2.2.2
    have hgen := numericalGenus_insertFrobenius u.2.1 htop
    change (insertFrobIter m u.1 1).numericalGenus < u.1.numericalGenus
    rw [insertFrobIter_succ_of_ne (by simpa using hne1), insertFrobIter_zero]
    omega

/-- For `2 ≤ m`, `concLeTwoTreeDigraph m` is a strict rooted in-tree at `halfLineSemigroup m`. -/
theorem isStrictRootedInTree_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (concLeTwoTreeDigraph m).IsStrictRootedInTree
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ :=
  Digraph.isStrictRootedInTree_of_parentMap (concLeTwoTreeDigraph m) _
    (fun S ↦ ⟨insertFrobIter m S.1 1, insertFrobIter_mem_concLeTwoFixedMult hm S.2 1⟩)
    (fun S ↦ S.1.numericalGenus)
    (concLeTwoTreeDigraph_parent_spec hm).1 (concLeTwoTreeDigraph_parent_spec hm).2

/-- For `2 ≤ m`, `concLeTwoTreeDigraph m` is a rooted in-tree at `halfLineSemigroup m`. -/
theorem isRootedInTree_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (concLeTwoTreeDigraph m).IsRootedInTree
      ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ :=
  (isStrictRootedInTree_concLeTwoTreeDigraph hm).isRootedInTree

/-- Reversing the arcs of `concLeTwoTreeDigraph m` yields a `Digraph.IsRootedTree`. -/
theorem isRootedTree_reverse_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (concLeTwoTreeDigraph m).reverse.IsRootedTree :=
  (isStrictRootedInTree_concLeTwoTreeDigraph hm).isRootedTree_reverse

/-- The inclusive underlying simple graph of `concLeTwoTreeDigraph m` is an undirected tree. -/
theorem isTree_toSimpleGraphInclusive_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m) :
    (concLeTwoTreeDigraph m).toSimpleGraphInclusive.IsTree :=
  (isStrictRootedInTree_concLeTwoTreeDigraph hm).isTree_toSimpleGraphInclusive

/-- In `concLeTwoTreeDigraph m`, the in-tree depth of `S` relative to `halfLineSemigroup m` is
`S.1.numericalGenus - (m - 1)`. -/
theorem inTreeDepth_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}) :
    (concLeTwoTreeDigraph m).inTreeDepth
        ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩ S =
      S.1.numericalGenus - (m - 1) := by
  let r : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m} :=
    ⟨halfLineSemigroup m, halfLineSemigroup_mem_concLeTwoFixedMult (by omega)⟩
  have hT := isStrictRootedInTree_concLeTwoTreeDigraph hm
  have hmain : ∀ n (X : {S // S ∈ concLeTwoFixedMult m}),
      X.1.numericalGenus - (m - 1) = n → (concLeTwoTreeDigraph m).inTreeDepth r X = n := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX
      by_cases hXr : X = r
      · subst hXr
        rw [Digraph.inTreeDepth_root, ← hX]
        dsimp [r]; rw [numericalGenus_halfLineSemigroup m, Nat.sub_self]
      · have hne1 : X.1 ≠ halfLineSemigroup m := fun h ↦ hXr (Subtype.ext h)
        have htop : X.1 ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm X.2.2.2
        have hgen := numericalGenus_insertFrobenius X.2.1 htop
        let Y : {S // S ∈ concLeTwoFixedMult m} :=
          ⟨X.1.insertFrobenius, insertFrob_mem_of_ne hm X.2 hne1⟩
        have hY_gen : Y.1.numericalGenus + 1 = X.1.numericalGenus := hgen
        have hadj : (concLeTwoTreeDigraph m).Adj X Y :=
          (concLeTwoTreeDigraph_adj_iff hm).mpr ⟨hne1, rfl⟩
        have hge : m - 1 ≤ Y.1.numericalGenus := by
          have hsub := sub_one_le_numericalGenus Y.2.1
          rwa [Y.2.2.2] at hsub
        rw [hT.inTreeDepth_eq_succ_of_adj hadj,
          ih (Y.1.numericalGenus - (m - 1)) (by omega) Y rfl]
        omega
  exact hmain (S.1.numericalGenus - (m - 1)) S rfl

/-- Removing `x ∈ S` from a numerical semigroup `S` yields a numerical semigroup if and only if
`x ∈ S.minimalGenerators`. -/
theorem isNumericalSemigroup_sdiff_singleton_iff_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S) :
    (∃ T : AddSubmonoid ℕ, T.IsNumericalSemigroup ∧ (T : Set ℕ) = (S : Set ℕ) \ {x}) ↔
      x ∈ S.minimalGenerators :=
  hS.sdiff_singleton_iff_mem_minimalGenerators hx

private lemma sub_one_le_numericalFrobenius_of_mem_concLeTwo {m : ℕ} (hm : 2 ≤ m)
    {S : AddSubmonoid ℕ} (hS : S ∈ concLeTwoFixedMult m) :
    ((m - 1 : ℕ) : ℤ) ≤ S.numericalFrobenius := by
  rw [concLeTwoFixedMult_eq_union hm] at hS
  rcases hS with h2 | rfl
  · have hmf := multiplicity_lt_frobenius_of_mem_concTwo hm h2
    rw [h2.2.2] at hmf; omega
  · rw [numericalFrobenius_halfLineSemigroup hm]

/-- Erasing a minimal generator `x ≥ F(S) + 2` from `S ∈ concLeTwoFixedMult m` (`2 ≤ m`) produces
an element of `concLeTwoFixedMult m`. -/
theorem eraseMinGen_mem_concLeTwoFixedMult {m : ℕ} (hm : 2 ≤ m) {S : AddSubmonoid ℕ}
    (hS : S ∈ concLeTwoFixedMult m) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hge : S.numericalFrobenius + 2 ≤ (x : ℤ)) : S.eraseMinGen x ∈ concLeTwoFixedMult m := by
  have hnum := hS.1
  have hF_ge := sub_one_le_numericalFrobenius_of_mem_concLeTwo hm hS
  have hxne : x ≠ S.numericalMultiplicity := by rw [hS.2.2]; omega
  have hnum' := isNumericalSemigroup_eraseMinGen hnum x
  have hm' : (S.eraseMinGen x).numericalMultiplicity = m :=
    (numericalMultiplicity_eraseMinGen_of_ne hnum hxne).trans hS.2.2
  refine ⟨hnum', ?_, hm'⟩
  rw [numericalConcentration_le_two_iff_forall_notMem hnum']
  intro h hh_not hmh
  rw [mem_eraseMinGen_iff hx] at hh_not
  push Not at hh_not
  by_cases hhS : h ∈ S
  · have hhx : h = x := hh_not hhS
    subst hhx
    exact (mem_eraseMinGen_iff hx).mpr ⟨mem_of_numericalFrobenius_lt hnum (by omega), by omega⟩
  · have hlt : S.numericalMultiplicity < h := by
      rw [numericalMultiplicity_eraseMinGen_of_ne hnum hxne] at hmh; exact hmh
    have hh1S := (numericalConcentration_le_two_iff_forall_notMem hnum).mp hS.2.1 h hhS hlt
    have hh_le_F : (h : ℤ) ≤ S.numericalFrobenius := by
      by_contra! hgt
      exact hhS (mem_of_numericalFrobenius_lt hnum hgt)
    exact (mem_eraseMinGen_iff hx).mpr ⟨hh1S, by omega⟩

/-- Characterization of children of `S` in `concLeTwoTreeDigraph m`: `Q` is a child of `S` iff
`Q.1 = S.1.eraseMinGen x` for some `x ∈ S.1.minimalGenerators` with `S.1.numericalFrobenius + 2 ≤
x`. -/
theorem mem_childrenSet_concLeTwoTreeDigraph_iff {m : ℕ} (hm : 2 ≤ m)
    {S Q : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}} :
    Q ∈ (concLeTwoTreeDigraph m).childrenSet S ↔
      ∃ x ∈ S.1.minimalGenerators,
        S.1.numericalFrobenius + 2 ≤ (x : ℤ) ∧ Q.1 = S.1.eraseMinGen x := by
  rw [Digraph.mem_childrenSet_iff, concLeTwoTreeDigraph_adj_iff hm]
  constructor
  · rintro ⟨hQne, hS_eq⟩
    have hQ_ns := Q.2.1
    have hQne_top : Q.1 ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm Q.2.2.2
    let x := Q.1.numericalFrobenius.toNat
    have hx_cast : (x : ℤ) = Q.1.numericalFrobenius :=
      Int.toNat_of_nonneg (numericalFrobenius_nonneg hQ_ns hQne_top)
    have hx_min : x ∈ S.1.minimalGenerators :=
      hS_eq ▸ numericalFrobenius_toNat_mem_minimalGenerators_insertFrobenius hQ_ns hQne_top
    have hQ_er : Q.1 = S.1.eraseMinGen x := by
      rw [hS_eq, eraseMinGen_insertFrobenius hQ_ns hQne_top]
    have hQ_union : Q.1 ∈ concTwoFixedMult m ∪ {halfLineSemigroup m} :=
      concLeTwoFixedMult_eq_union hm ▸ Q.2
    have hQ2 : Q.1 ∈ concTwoFixedMult m := hQ_union.resolve_right hQne
    have hm_lt_x : m < x := by
      have hmf := multiplicity_lt_frobenius_of_mem_concTwo hm hQ2
      rw [hQ2.2.2] at hmf; omega
    have hx1_memQ : x - 1 ∈ Q.1 := by
      by_contra hx1_not
      have hm_lt_sub : Q.1.numericalMultiplicity < x - 1 := by
        rw [Q.2.2.2]
        by_contra! hle
        have hxm : x - 1 = Q.1.numericalMultiplicity := by rw [Q.2.2.2]; omega
        exact hx1_not (hxm ▸ numericalMultiplicity_mem hQ_ns)
      have hx_mem :=
        (numericalConcentration_le_two_iff_forall_notMem hQ_ns).mp Q.2.2.1 (x - 1) hx1_not hm_lt_sub
      rw [show x - 1 + 1 = x by omega] at hx_mem
      exact numericalFrobenius_toNat_notMem hQ_ns hQne_top hx_mem
    have hx1_memS : x - 1 ∈ S.1 := by
      rw [hS_eq, mem_insertFrobenius_iff hQ_ns hQne_top]; exact Or.inr hx1_memQ
    have hSne : S.1 ≠ ⊤ := ne_top_of_numericalMultiplicity_ge_two hm S.2.2.2
    have hFS_lt : S.1.numericalFrobenius < Q.1.numericalFrobenius :=
      hS_eq ▸ numericalFrobenius_insertFrobenius_lt hQ_ns hQne_top
    have hFS_ne : S.1.numericalFrobenius ≠ ((x - 1 : ℕ) : ℤ) := fun heq ↦
      numericalFrobenius_toNat_notMem S.2.1 hSne (by
        have hnat : S.1.numericalFrobenius.toNat = x - 1 := by omega
        rwa [hnat])
    exact ⟨x, hx_min, by omega, hQ_er⟩
  · rintro ⟨x, hx_min, hge, hQ_er⟩
    have hS_ns := S.2.1
    have hF_ge := sub_one_le_numericalFrobenius_of_mem_concLeTwo hm S.2
    have hS_eq : Q.1.insertFrobenius = S.1 :=
      hQ_er ▸ insertFrobenius_eraseMinGen hS_ns hx_min (by omega)
    have hFQ : Q.1.numericalFrobenius = (x : ℤ) :=
      hQ_er ▸ numericalFrobenius_eraseMinGen_of_gt hS_ns hx_min (by omega)
    have hQne : Q.1 ≠ halfLineSemigroup m := fun hhalf ↦ by
      rw [hhalf, numericalFrobenius_halfLineSemigroup hm] at hFQ; omega
    exact ⟨hQne, hS_eq.symm⟩

/-- Image of the children set of `S` in `concLeTwoTreeDigraph m` as submonoids of `ℕ`. -/
theorem coe_childrenSet_concLeTwoTreeDigraph {m : ℕ} (hm : 2 ≤ m)
    (S : {S : AddSubmonoid ℕ // S ∈ concLeTwoFixedMult m}) :
    Subtype.val '' (concLeTwoTreeDigraph m).childrenSet S =
      {Q | ∃ x ∈ S.1.minimalGenerators,
        S.1.numericalFrobenius + 2 ≤ (x : ℤ) ∧ Q = S.1.eraseMinGen x} := by
  ext Q
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨T, hT, hch, rfl⟩
    exact (mem_childrenSet_concLeTwoTreeDigraph_iff hm (Q := ⟨T, hT⟩)).mp hch
  · rintro ⟨x, hx, hge, rfl⟩
    exact ⟨S.1.eraseMinGen x, eraseMinGen_mem_concLeTwoFixedMult hm S.2 hx hge,
      (mem_childrenSet_concLeTwoTreeDigraph_iff hm).mpr ⟨x, hx, hge, rfl⟩, rfl⟩

private lemma mem_closure_three_four_five_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ↔ n = 0 ∨ 3 ≤ n := by
  refine mem_closure_iff_of_add_of_ge (P := fun k ↦ k = 0 ∨ 3 ≤ k) (a := 3) (c := 3)
    (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> omega) (fun _ _ _ _ ↦ by omega)
    (by simp) (by decide) (fun _ _ h ↦ h.elim (fun h0 ↦ h0 ▸ zero_mem _) (by omega))
    (fun k _ _ ↦ by interval_cases k <;> exact AddSubmonoid.subset_closure (by simp)) n

private lemma mem_closure_three_five_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ 5 ≤ n := by
  refine mem_closure_iff_of_add_of_ge (P := fun k ↦ k = 0 ∨ k = 3 ∨ 5 ≤ k) (a := 3) (c := 5)
    (Or.inl rfl) (by rintro x (rfl | rfl | rfl) <;> omega) (fun _ _ _ _ ↦ by omega)
    (by simp) (by decide) ?_ ?_ n
  · rintro _ hk (rfl | rfl | h5)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · omega
  · intro k _ _; interval_cases k
    · exact AddSubmonoid.subset_closure (by simp)
    · exact mem_closure_add 3 3 rfl (by simp) (by simp)
    · exact AddSubmonoid.subset_closure (by simp)

private lemma mem_closure_three_four_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 4} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n := by
  refine mem_closure_iff_of_add_of_ge (P := fun k ↦ k = 0 ∨ k = 3 ∨ k = 4 ∨ 6 ≤ k) (a := 3) (c := 6)
    (Or.inl rfl) (by rintro x (rfl | rfl) <;> omega) (fun _ _ _ _ ↦ by omega)
    (by simp) (by decide) ?_ ?_ n
  · rintro _ hk (rfl | rfl | rfl | h6)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · omega
  · intro k _ _; interval_cases k
    · exact mem_closure_add 3 3 rfl (by simp) (by simp)
    · exact mem_closure_add 3 4 rfl (by simp) (by simp)
    · exact mem_closure_add 4 4 rfl (by simp) (by simp)

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  refine mem_closure_iff_of_add_of_ge (P := fun k ↦ k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ 8 ≤ k)
    (a := 3) (c := 8) (Or.inl rfl) (by rintro x (rfl | rfl) <;> omega)
    (fun _ _ _ _ ↦ by omega) (by simp) (by decide) ?_ ?_ n
  · rintro _ hk (rfl | rfl | rfl | rfl | h8)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact mem_closure_add 3 3 rfl (by simp) (by simp)
    · omega
  · intro k _ _; interval_cases k
    · exact mem_closure_add 3 5 rfl (by simp) (by simp)
    · exact mem_closure_add3 3 3 3 rfl (by simp) (by simp) (by simp)
    · exact mem_closure_add 5 5 rfl (by simp) (by simp)

private lemma closure_three_four_five_eq_halfLine :
    AddSubmonoid.closure ({3, 4, 5} : Set ℕ) = halfLineSemigroup 3 := by
  ext n; rw [mem_closure_three_four_five_iff, mem_halfLineSemigroup_iff]

private lemma minimalGenerators_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).minimalGenerators = {3, 4, 5} := by
  rw [closure_three_four_five_eq_halfLine, minimalGenerators_halfLineSemigroup (by decide)]
  ext n; simp; omega

private lemma minimalGenerators_closure_three_five_seven :
    (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)).minimalGenerators = {3, 5, 7} := by
  rw [minimalGenerators_eq_of_closure_finset (S := AddSubmonoid.closure ({3, 5, 7} : Set ℕ))
    (A := {3, 5, 7}) (by simp) mem_closure_three_five_seven_iff,
    show ({3, 5, 7} : Set ℕ) = (({3, 5, 7} : Finset ℕ) : Set ℕ) by simp, Finset.coe_inj]
  decide

private lemma minimalGenerators_closure_three_four :
    (AddSubmonoid.closure ({3, 4} : Set ℕ)).minimalGenerators = {3, 4} := by
  rw [minimalGenerators_eq_of_closure_finset (S := AddSubmonoid.closure ({3, 4} : Set ℕ))
    (A := {3, 4}) (by simp) mem_closure_three_four_iff,
    show ({3, 4} : Set ℕ) = (({3, 4} : Finset ℕ) : Set ℕ) by simp, Finset.coe_inj]
  decide

private lemma minimalGenerators_closure_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).minimalGenerators = {3, 5} := by
  rw [minimalGenerators_eq_of_closure_finset (S := AddSubmonoid.closure ({3, 5} : Set ℕ))
    (A := {3, 5}) (by simp) mem_closure_three_five_iff,
    show ({3, 5} : Set ℕ) = (({3, 5} : Finset ℕ) : Set ℕ) by simp, Finset.coe_inj]
  decide

private lemma numericalFrobenius_closure_three_four_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).numericalFrobenius = 2 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 2)
    (fun h ↦ by rw [mem_closure_three_four_five_iff] at h; omega)
    (fun k hk ↦ (mem_closure_three_four_five_iff k).mpr (by omega))

private lemma numericalFrobenius_closure_three_five_seven :
    (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)).numericalFrobenius = 4 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 4)
    (fun h ↦ by rw [mem_closure_three_five_seven_iff] at h; omega)
    (fun k hk ↦ (mem_closure_three_five_seven_iff k).mpr (by omega))

private lemma numericalFrobenius_closure_three_four :
    (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalFrobenius = 5 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 5)
    (fun h ↦ by rw [mem_closure_three_four_iff] at h; omega)
    (fun k hk ↦ (mem_closure_three_four_iff k).mpr (by omega))

private lemma numericalFrobenius_closure_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalFrobenius = 7 :=
  numericalFrobenius_eq_of_notMem_of_forall_gt (f := 7)
    (fun h ↦ by rw [mem_closure_three_five_iff] at h; omega)
    (fun k hk ↦ (mem_closure_three_five_iff k).mpr (by omega))

private lemma eraseMinGen_three_four_five_four :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).eraseMinGen 4 =
      AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := by
  apply SetLike.coe_injective; ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff
    (by rw [minimalGenerators_closure_three_four_five]; simp),
    mem_closure_three_four_five_iff, mem_closure_three_five_seven_iff]
  omega

private lemma eraseMinGen_three_four_five_five :
    (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)).eraseMinGen 5 =
      AddSubmonoid.closure ({3, 4} : Set ℕ) := by
  apply SetLike.coe_injective; ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff
    (by rw [minimalGenerators_closure_three_four_five]; simp),
    mem_closure_three_four_five_iff, mem_closure_three_four_iff]
  omega

private lemma eraseMinGen_three_five_seven_seven :
    (AddSubmonoid.closure ({3, 5, 7} : Set ℕ)).eraseMinGen 7 =
      AddSubmonoid.closure ({3, 5} : Set ℕ) := by
  apply SetLike.coe_injective; ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff
    (by rw [minimalGenerators_closure_three_five_seven]; simp),
    mem_closure_three_five_seven_iff, mem_closure_three_five_iff]
  omega

private lemma concLeTwo_three_elements :
    AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ∈ concLeTwoFixedMult 3 ∧
      AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ∈ concLeTwoFixedMult 3 ∧
      AddSubmonoid.closure ({3, 4} : Set ℕ) ∈ concLeTwoFixedMult 3 ∧
      AddSubmonoid.closure ({3, 5} : Set ℕ) ∈ concLeTwoFixedMult 3 := by
  have h0 : AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ∈ concLeTwoFixedMult 3 := by
    rw [closure_three_four_five_eq_halfLine]
    exact halfLineSemigroup_mem_concLeTwoFixedMult (by decide)
  have hF0 := numericalFrobenius_closure_three_four_five
  have h1 : AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ∈ concLeTwoFixedMult 3 := by
    rw [← eraseMinGen_three_four_five_four]
    exact eraseMinGen_mem_concLeTwoFixedMult (by decide) h0
      (by rw [minimalGenerators_closure_three_four_five]; simp) (by omega)
  have h2 : AddSubmonoid.closure ({3, 4} : Set ℕ) ∈ concLeTwoFixedMult 3 := by
    rw [← eraseMinGen_three_four_five_five]
    exact eraseMinGen_mem_concLeTwoFixedMult (by decide) h0
      (by rw [minimalGenerators_closure_three_four_five]; simp) (by omega)
  have hF1 := numericalFrobenius_closure_three_five_seven
  have h3 : AddSubmonoid.closure ({3, 5} : Set ℕ) ∈ concLeTwoFixedMult 3 := by
    rw [← eraseMinGen_three_five_seven_seven]
    exact eraseMinGen_mem_concLeTwoFixedMult (by decide) h1
      (by rw [minimalGenerators_closure_three_five_seven]; simp) (by omega)
  exact ⟨h0, h1, h2, h3⟩

private lemma concLeTwo_three_children_facts :
    let h := concLeTwo_three_elements
    let v0 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4, 5} : Set ℕ), h.1⟩
    let v1 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5, 7} : Set ℕ), h.2.1⟩
    let v2 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4} : Set ℕ), h.2.2.1⟩
    let v3 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5} : Set ℕ), h.2.2.2⟩
    Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v0 = {v1.1, v2.1} ∧
      Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v1 = {v3.1} ∧
      (concLeTwoTreeDigraph 3).childrenSet v2 = ∅ ∧
      (concLeTwoTreeDigraph 3).childrenSet v3 = ∅ := by
  dsimp only
  have hF0 := numericalFrobenius_closure_three_four_five
  have hF1 := numericalFrobenius_closure_three_five_seven
  have hF2 := numericalFrobenius_closure_three_four
  have hF3 := numericalFrobenius_closure_three_five
  have hm0 := minimalGenerators_closure_three_four_five
  have hm1 := minimalGenerators_closure_three_five_seven
  have hm2 := minimalGenerators_closure_three_four
  have hm3 := minimalGenerators_closure_three_five
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coe_childrenSet_concLeTwoTreeDigraph (by decide)]
    ext Q; simp only [Set.mem_ofPred_eq, hF0, hm0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, hge, rfl⟩
      rcases hx with rfl | rfl | rfl
      · simp at hge
      · exact Or.inl eraseMinGen_three_four_five_four
      · exact Or.inr eraseMinGen_three_four_five_five
    · rintro (rfl | rfl)
      · exact ⟨4, by simp, by omega, eraseMinGen_three_four_five_four.symm⟩
      · exact ⟨5, by simp, by omega, eraseMinGen_three_four_five_five.symm⟩
  · rw [coe_childrenSet_concLeTwoTreeDigraph (by decide)]
    ext Q; simp only [Set.mem_ofPred_eq, hF1, hm1, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, hge, rfl⟩
      rcases hx with rfl | rfl | rfl
      · simp at hge
      · simp at hge
      · exact eraseMinGen_three_five_seven_seven
    · rintro rfl; exact ⟨7, by simp, by omega, eraseMinGen_three_five_seven_seven.symm⟩
  · ext Q; rw [mem_childrenSet_concLeTwoTreeDigraph_iff (by decide)]
    simp only [hF2, hm2, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx hge _; rcases hx with rfl | rfl <;> omega
  · ext Q; rw [mem_childrenSet_concLeTwoTreeDigraph_iff (by decide)]
    simp only [hF3, hm3, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx hge _; rcases hx with rfl | rfl <;> omega

/-- Complete explicit enumeration of `concLeTwoFixedMult 3`:
`{⟨3, 4, 5⟩, ⟨3, 5, 7⟩, ⟨3, 4⟩, ⟨3, 5⟩}`. -/
theorem concLeTwoFixedMult_three_eq :
    concLeTwoFixedMult 3 =
      {AddSubmonoid.closure ({3, 4, 5} : Set ℕ), AddSubmonoid.closure ({3, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({3, 4} : Set ℕ), AddSubmonoid.closure ({3, 5} : Set ℕ)} := by
  obtain ⟨h0, h1, h2, h3⟩ := concLeTwo_three_elements
  obtain ⟨hch0, hch1, hch2, hch3⟩ := concLeTwo_three_children_facts
  let r : {S // S ∈ concLeTwoFixedMult 3} :=
    ⟨halfLineSemigroup 3, halfLineSemigroup_mem_concLeTwoFixedMult (by decide)⟩
  let v0 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4, 5} : Set ℕ), h0⟩
  let v1 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5, 7} : Set ℕ), h1⟩
  let v2 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4} : Set ℕ), h2⟩
  let v3 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5} : Set ℕ), h3⟩
  have hT := isStrictRootedInTree_concLeTwoTreeDigraph (m := 3) (by decide)
  have hreach : ∀ k (X : {S // S ∈ concLeTwoFixedMult 3}),
      (concLeTwoTreeDigraph 3).inTreeDepth r X = k → X = v0 ∨ X = v1 ∨ X = v2 ∨ X = v3 := by
    intro k; induction k with
    | zero =>
      intro X hk
      have hX0 : X ∈ (concLeTwoTreeDigraph 3).inTreeLevel r 0 := hk
      rw [Digraph.inTreeLevel_zero hT.isRootedInTree, Set.mem_singleton_iff] at hX0
      exact Or.inl (hX0.trans (Subtype.ext closure_three_four_five_eq_halfLine.symm))
    | succ k ih =>
      intro X hk
      have hXk : X ∈ (concLeTwoTreeDigraph 3).inTreeLevel r (k + 1) := hk
      rw [hT.inTreeLevel_succ k] at hXk
      obtain ⟨Y, hY, hXY⟩ := hXk
      rcases ih Y hY with rfl | rfl | rfl | rfl
      · have hmem : X.1 ∈ Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v0 :=
          ⟨X, Digraph.mem_childrenSet_iff.mpr hXY, rfl⟩
        rw [hch0] at hmem
        rcases hmem with h | h <;> [exact Or.inr (Or.inl (Subtype.ext h));
          exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))]
      · have hmem : X.1 ∈ Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v1 :=
          ⟨X, Digraph.mem_childrenSet_iff.mpr hXY, rfl⟩
        rw [hch1, Set.mem_singleton_iff] at hmem
        exact Or.inr (Or.inr (Or.inr (Subtype.ext hmem)))
      · exact absurd (Digraph.mem_childrenSet_iff.mpr hXY) (by rw [hch2]; simp)
      · exact absurd (Digraph.mem_childrenSet_iff.mpr hXY) (by rw [hch3]; simp)
  ext S; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hS
    rcases hreach _ ⟨S, hS⟩ rfl with h | h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Complete verification of the rooted tree `concLeTwoTreeDigraph 3`: all 4 vertices, all 3
parent arcs (corresponding to erasing `4`, `5`, and `7`), and all 4 children sets. -/
theorem example_nine_tree_three :
    ∃ (h0 : AddSubmonoid.closure ({3, 4, 5} : Set ℕ) ∈ concLeTwoFixedMult 3)
      (h1 : AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ∈ concLeTwoFixedMult 3)
      (h2 : AddSubmonoid.closure ({3, 4} : Set ℕ) ∈ concLeTwoFixedMult 3)
      (h3 : AddSubmonoid.closure ({3, 5} : Set ℕ) ∈ concLeTwoFixedMult 3),
      let v0 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4, 5} : Set ℕ), h0⟩
      let v1 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5, 7} : Set ℕ), h1⟩
      let v2 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 4} : Set ℕ), h2⟩
      let v3 : {S // S ∈ concLeTwoFixedMult 3} := ⟨AddSubmonoid.closure ({3, 5} : Set ℕ), h3⟩
      (concLeTwoTreeDigraph 3).Adj v1 v0 ∧
      (concLeTwoTreeDigraph 3).Adj v2 v0 ∧
      (concLeTwoTreeDigraph 3).Adj v3 v1 ∧
      v1.1 = v0.1.eraseMinGen 4 ∧
      v2.1 = v0.1.eraseMinGen 5 ∧
      v3.1 = v1.1.eraseMinGen 7 ∧
      Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v0 = {v1.1, v2.1} ∧
      Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet v1 = {v3.1} ∧
      (concLeTwoTreeDigraph 3).childrenSet v2 = ∅ ∧
      (concLeTwoTreeDigraph 3).childrenSet v3 = ∅ ∧
      List.Pairwise (· ≠ ·) [v0.1, v1.1, v2.1, v3.1] := by
  obtain ⟨h0, h1, h2, h3⟩ := concLeTwo_three_elements
  obtain ⟨hch0, hch1, hch2, hch3⟩ := concLeTwo_three_children_facts
  refine ⟨h0, h1, h2, h3, ?_⟩
  dsimp only
  have hadj10 : (concLeTwoTreeDigraph 3).Adj ⟨_, h1⟩ ⟨_, h0⟩ := by
    obtain ⟨w, hw, hweq⟩ := (hch0.symm ▸ Set.mem_insert _ _ :
      AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ∈
        Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet ⟨_, h0⟩)
    exact (Subtype.ext hweq : w = ⟨_, h1⟩) ▸ Digraph.mem_childrenSet_iff.mp hw
  have hadj20 : (concLeTwoTreeDigraph 3).Adj ⟨_, h2⟩ ⟨_, h0⟩ := by
    obtain ⟨w, hw, hweq⟩ := (hch0.symm ▸ Set.mem_insert_of_mem _ rfl :
      AddSubmonoid.closure ({3, 4} : Set ℕ) ∈
        Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet ⟨_, h0⟩)
    exact (Subtype.ext hweq : w = ⟨_, h2⟩) ▸ Digraph.mem_childrenSet_iff.mp hw
  have hadj31 : (concLeTwoTreeDigraph 3).Adj ⟨_, h3⟩ ⟨_, h1⟩ := by
    obtain ⟨w, hw, hweq⟩ := (hch1.symm ▸ rfl :
      AddSubmonoid.closure ({3, 5} : Set ℕ) ∈
        Subtype.val '' (concLeTwoTreeDigraph 3).childrenSet ⟨_, h1⟩)
    exact (Subtype.ext hweq : w = ⟨_, h3⟩) ▸ Digraph.mem_childrenSet_iff.mp hw
  have hdist : List.Pairwise (· ≠ ·)
      [AddSubmonoid.closure ({3, 4, 5} : Set ℕ), AddSubmonoid.closure ({3, 5, 7} : Set ℕ),
        AddSubmonoid.closure ({3, 4} : Set ℕ), AddSubmonoid.closure ({3, 5} : Set ℕ)] := by
    have hF0 := numericalFrobenius_closure_three_four_five
    have hF1 := numericalFrobenius_closure_three_five_seven
    have hF2 := numericalFrobenius_closure_three_four
    have hF3 := numericalFrobenius_closure_three_five
    have hf : ∀ S T : AddSubmonoid ℕ, S = T → S.numericalFrobenius = T.numericalFrobenius :=
      fun _ _ h ↦ congrArg AddSubmonoid.numericalFrobenius h
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) .nil)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl) heq <;> exact absurd (hf _ _ heq) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) heq <;> exact absurd (hf _ _ heq) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ rfl heq; exact absurd (hf _ _ heq) (by omega)
  exact ⟨hadj10, hadj20, hadj31, eraseMinGen_three_four_five_four.symm,
    eraseMinGen_three_four_five_five.symm, eraseMinGen_three_five_seven_seven.symm,
    hch0, hch1, hch2, hch3, hdist⟩

end SectionTwo

end Papers.arxiv_2103_16723
