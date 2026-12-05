module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Reviriego, Alfonso Sánchez-Macián,
   Stefan Walzer, Peter C. Dillinger, "Approximate Membership Query Filters with a False
   Positive Free Set", arXiv:2111.06856, https://arxiv.org/abs/2111.06856. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate Membership Query Filters with a False Positive Free Set

This module formalizes the foundational definitions from Sections 2.3 and 3.1–3.2 of
Reviriego, Sánchez-Macián, Walzer, and Dillinger, *"Approximate Membership Query Filters with a
False Positive Free Set"* (`arXiv:2111.06856`, `main.tex`).

## Main definitions

* `Papers.arxiv_2111_06856.FPFSFilter`: randomized filter with a false positive free set
  (Section 3.1, `main.tex:197-206`), satisfying conditions (i), (ii), and (iii).
* `Papers.arxiv_2111_06856.CombFPFSFilter`: deterministic combinatorial FPFS filter satisfying
  conditions (i), (ii), and (iii') (Section 3.2, `main.tex:209-212`).
* `Papers.arxiv_2111_06856.xorEval`, `Papers.arxiv_2111_06856.xorQuery`: XOR probing filter
  evaluation and membership query on `Cslib.BitString` (`main.tex:154-160`).
* `Papers.arxiv_2111_06856.PeelingOrder`, `Papers.arxiv_2111_06856.buildFromPeeling`:
  peeling-order specification and constructive back-substitution table builder for XOR probing
  filters.

## Main results

* `Papers.arxiv_2111_06856.FPFSFilter.exact_of_fpp_zero` and
  `Papers.arxiv_2111_06856.FPFSFilter.exact_of_cover`: exact set representation when `fpp = 0`
  or `S ∪ T = U` (`main.tex:205`).
* `Papers.arxiv_2111_06856.FPFSFilter.toStaticQuerySpec`: specialization to `T = ∅` realizes
  `Cslib.DataStructure.ApproximateMembership.spec` for query-only suffixes (`main.tex:205`).
* `Papers.arxiv_2111_06856.xorEval_buildFromPeeling`: constructive correctness of XOR probing
  filters built from a valid peeling order.
* `Papers.arxiv_2111_06856.xorEval_append`: bit-concatenation of two XOR tables sharing the
  same probe set commutes with evaluation (used by the Integrated Filter construction).
-/

public section

namespace Papers.arxiv_2111_06856

open Cslib Cslib.BitString Finset

/-- A randomized approximate membership query filter with a false positive free set over a finite
universe `U` (Section 3.1, `main.tex:199-204`). Given disjoint sets `S, T ⊆ U` of cardinalities
`s` and `t`, the construction produces a distribution `build` over memory states `M` such that:
(i) every `x ∈ S` queries positive with certainty;
(ii) every `x ∈ T` queries negative with certainty;
(iii) every `x ∈ U \ (S ∪ T)` queries positive with probability at most `fpp`. -/
structure FPFSFilter (U : Type*) [Fintype U] [DecidableEq U]
    (s t : ℕ) (fpp : ℝ) (M : Type*) [Fintype M] where
  /-- Randomized construction algorithm mapping valid disjoint `(S, T)` to a distribution on `M`. -/
  build : (S T : Finset U) → Disjoint S T → S.card = s → T.card = t → PMF M
  /-- Deterministic membership query function on a memory state `m : M`. -/
  query : M → U → Bool
  /-- Condition (i): zero false negatives on `S`. -/
  no_false_negatives : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t) (m : M), m ∈ (build S T hST hS hT).support →
    ∀ x ∈ S, query m x = true
  /-- Condition (ii): zero false positives on `T`. -/
  false_positive_free : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t) (m : M), m ∈ (build S T hST hS hT).support →
    ∀ x ∈ T, query m x = false
  /-- Condition (iii): per-element false positive probability bound outside `S ∪ T`. -/
  false_positive_bound : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t) (x : U), x ∉ S ∪ T →
    ((build S T hST hS hT).toOuterMeasure {m | query m x = true}).toReal ≤ fpp

/-- A deterministic combinatorial FPFS filter over a finite universe `U` (Section 3.2,
`main.tex:209-212`), satisfying (i) no false negatives on `S`, (ii) no false positives on `T`, and
(iii') the fraction of false positives in `U \ (S ∪ T)` is at most `fpp`. -/
structure CombFPFSFilter (U : Type*) [Fintype U] [DecidableEq U]
    (s t : ℕ) (fpp : ℝ) (M : Type*) [Fintype M] where
  /-- Deterministic encoding of disjoint `(S, T)` into a memory state `m : M`. -/
  encode : (S T : Finset U) → Disjoint S T → S.card = s → T.card = t → M
  /-- Membership query function on a memory state `m : M`. -/
  query : M → U → Bool
  /-- Condition (i): zero false negatives on `S`. -/
  no_false_negatives : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t), ∀ x ∈ S, query (encode S T hST hS hT) x = true
  /-- Condition (ii): zero false positives on `T`. -/
  false_positive_free : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t), ∀ x ∈ T, query (encode S T hST hS hT) x = false
  /-- Condition (iii'): total false positives in `U \ (S ∪ T)` bounded by
  `fpp * (|U| - s - t)`. -/
  comb_false_positive_bound : ∀ (S T : Finset U) (hST : Disjoint S T) (hS : S.card = s)
    (hT : T.card = t),
    ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ query (encode S T hST hS hT) x = true).card : ℝ) ≤
      fpp * ((Fintype.card U - s - t : ℕ) : ℝ)

/-- The set `P` of all universe elements for which memory state `m` queries positive. -/
def positiveSet {U M : Type*} [Fintype U] (query : M → U → Bool) (m : M) : Finset U :=
  Finset.univ.filter fun x ↦ query m x = true

/-- Membership characterization for `positiveSet`. -/
@[simp]
theorem mem_positiveSet_iff {U M : Type*} [Fintype U] (query : M → U → Bool) (m : M) (x : U) :
    x ∈ positiveSet query m ↔ query m x = true := by
  simp [positiveSet]

section CombFPFSFilterAPI

variable {U M : Type*} [Fintype U] [DecidableEq U] [Fintype M]
  {s t : ℕ} {fpp : ℝ}

/-- Every element of `S` lies in `positiveSet` of the encoded state. -/
theorem CombFPFSFilter.subset_positiveSet (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t) :
    S ⊆ positiveSet C.query (C.encode S T hST hS hT) := by
  intro x hx
  rw [mem_positiveSet_iff]
  exact C.no_false_negatives S T hST hS hT x hx

/-- Every element of `T` lies outside `positiveSet` of the encoded state. -/
theorem CombFPFSFilter.disjoint_positiveSet (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t) :
    Disjoint T (positiveSet C.query (C.encode S T hST hS hT)) := by
  rw [Finset.disjoint_left]
  intro x hxT hxP
  rw [mem_positiveSet_iff] at hxP
  have hf := C.false_positive_free S T hST hS hT x hxT
  simp [hf] at hxP

/-- Condition (iii') in ratio form (`main.tex:211`): when `s + t < |U|`, the fraction of elements in
`U \ (S ∪ T)` that query positive is at most `fpp`. -/
theorem CombFPFSFilter.comb_false_positive_ratio_le (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t)
    (hu : s + t < Fintype.card U) :
    ((Finset.univ.filter fun x ↦ x ∉ S ∪ T ∧ query C (C.encode S T hST hS hT) x = true).card : ℝ) /
      ((Fintype.card U - s - t : ℕ) : ℝ) ≤ fpp := by
  have hpos : (0 : ℝ) < ((Fintype.card U - s - t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card U - s - t)
  rw [div_le_iff₀ hpos]
  exact C.comb_false_positive_bound S T hST hS hT

/-- Decomposition of the positive set cardinality as `|P| = s + |{x ∉ S ∪ T | q(x) = 1}|`. -/
theorem CombFPFSFilter.card_positiveSet_eq (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t) :
    (positiveSet C.query (C.encode S T hST hS hT)).card =
      s + (Finset.univ.filter fun x ↦
        x ∉ S ∪ T ∧ C.query (C.encode S T hST hS hT) x = true).card := by
  set m := C.encode S T hST hS hT
  have hsub : S ⊆ positiveSet C.query m := C.subset_positiveSet hST hS hT
  have hdisj : Disjoint T (positiveSet C.query m) := C.disjoint_positiveSet hST hS hT
  have hsdiff : positiveSet C.query m \ S =
      Finset.univ.filter (fun x ↦ x ∉ S ∪ T ∧ C.query m x = true) := by
    ext x
    simp only [Finset.mem_sdiff, mem_positiveSet_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hq, hxS⟩
      refine ⟨⟨hxS, ?_⟩, hq⟩
      intro hxT
      exact Finset.disjoint_left.mp hdisj hxT (by rw [mem_positiveSet_iff]; exact hq)
    · rintro ⟨⟨hxS, _⟩, hq⟩
      exact ⟨hq, hxS⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hsdiff]
  omega

/-- Upper bound on the positive set cardinality: `|P| ≤ s + fpp * (|U| - s - t)`. -/
theorem CombFPFSFilter.card_positiveSet_le (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t) :
    ((positiveSet C.query (C.encode S T hST hS hT)).card : ℝ) ≤
      (s : ℝ) + fpp * ((Fintype.card U - s - t : ℕ) : ℝ) := by
  rw [C.card_positiveSet_eq hST hS hT, Nat.cast_add]
  linarith [C.comb_false_positive_bound S T hST hS hT]

/-- Lower and upper cardinality bounds `s ≤ |P| ≤ |U| - t` for any valid state. -/
theorem CombFPFSFilter.card_positiveSet_bounds (C : CombFPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t) :
    s ≤ (positiveSet C.query (C.encode S T hST hS hT)).card ∧
      (positiveSet C.query (C.encode S T hST hS hT)).card ≤ Fintype.card U - t := by
  set m := C.encode S T hST hS hT
  have hsub : S ⊆ positiveSet C.query m := C.subset_positiveSet hST hS hT
  have hdisj : Disjoint T (positiveSet C.query m) := C.disjoint_positiveSet hST hS hT
  constructor
  · have hle := Finset.card_le_card hsub
    omega
  · have hunion : (T ∪ positiveSet C.query m).card ≤ Fintype.card U := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    omega

end CombFPFSFilterAPI

section SpecialCases

variable {U M : Type*} [Fintype U] [DecidableEq U] [Fintype M]

/-- Special case `fpp = 0` (`main.tex:205`): an FPFS filter with false positive probability `0`
is an exact set data structure for `S`. -/
theorem FPFSFilter.exact_of_fpp_zero {s t : ℕ} (F : FPFSFilter U s t 0 M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t)
    {m : M} (hm : m ∈ (F.build S T hST hS hT).support) (x : U) :
    F.query m x = true ↔ x ∈ S := by
  constructor
  · intro hq
    by_contra hxS
    by_cases hxT : x ∈ T
    · have hf := F.false_positive_free S T hST hS hT m hm x hxT
      simp [hf] at hq
    · have hxUT : x ∉ S ∪ T := by simp [hxS, hxT]
      have hbound := F.false_positive_bound S T hST hS hT x hxUT
      have hpos : 0 < ((F.build S T hST hS hT).toOuterMeasure {m' | F.query m' x = true}).toReal :=
        (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).2 ⟨m, hq, hm⟩
      linarith
  · exact F.no_false_negatives S T hST hS hT m hm x

/-- Special case `U = S ∪ T` (`s + t = |U|`, `main.tex:205`): when `S` and `T` partition `U`,
an FPFS filter is an exact set data structure for `S` regardless of `fpp`. -/
theorem FPFSFilter.exact_of_cover {s t : ℕ} {fpp : ℝ} (F : FPFSFilter U s t fpp M)
    {S T : Finset U} (hST : Disjoint S T) (hS : S.card = s) (hT : T.card = t)
    (hcover : s + t = Fintype.card U)
    {m : M} (hm : m ∈ (F.build S T hST hS hT).support) (x : U) :
    F.query m x = true ↔ x ∈ S := by
  have huniv : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hST, hS, hT, hcover]
  constructor
  · intro hq
    have hxmem : x ∈ S ∪ T := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hxmem with hxS | hxT
    · exact hxS
    · have hf := F.false_positive_free S T hST hS hT m hm x hxT
      simp [hf] at hq
  · exact F.no_false_negatives S T hST hS hT m hm x

/-- Build an approximate-membership transcript for insertion prefix `insOps` followed by query
list `queries` using a static query function `q`. -/
def staticQueryTrace {u : ℕ} (q : Fin u → Bool)
    (insOps : List (Cslib.DataStructure.ApproximateMembership.Op u))
    (queries : List (Fin u)) :
    List (Cslib.DataStructure.ApproximateMembership.Label u) :=
  insOps.map (fun o : Cslib.DataStructure.ApproximateMembership.Op u ↦
    match o with
    | .insert x => (⟨.insert x, PUnit.unit⟩ : Cslib.DataStructure.ApproximateMembership.Label u)
    | .delete x => (⟨.delete x, PUnit.unit⟩ : Cslib.DataStructure.ApproximateMembership.Label u)
    | .query x => (⟨.query x, q x⟩ : Cslib.DataStructure.ApproximateMembership.Label u)) ++
  queries.map (fun x ↦ (⟨.query x, q x⟩ : Cslib.DataStructure.ApproximateMembership.Label u))

/-- Special case `T = ∅` (`main.tex:205`): an FPFS filter with `t = 0` satisfies the
`Cslib.DataStructure.ApproximateMembership.spec` contract on any operation sequence consisting of
insertions of the elements of `S` followed by arbitrary membership queries. -/
theorem FPFSFilter.toStaticQuerySpec {u s : ℕ} {fpp : ℝ}
    (F : FPFSFilter (Fin u) s 0 fpp M)
    {S : Finset (Fin u)} (hS : S.card = s)
    (insOps : List (Cslib.DataStructure.ApproximateMembership.Op u))
    (hins : ∀ o ∈ insOps, ∃ x, o = .insert x)
    (hact : Cslib.DataStructure.ApproximateMembership.activeSet insOps = S)
    (queries : List (Fin u)) :
    (Cslib.DataStructure.ApproximateMembership.spec u s (ENNReal.ofReal fpp)).Contract
      (insOps ++ queries.map Cslib.DataStructure.ApproximateMembership.Op.query)
      ((F.build S ∅ (Finset.disjoint_empty_right S) hS rfl).map fun m ↦
        staticQueryTrace (F.query m) insOps queries) := by
  set ops := insOps ++ queries.map Cslib.DataStructure.ApproximateMembership.Op.query
  set dist := F.build S ∅ (Finset.disjoint_empty_right S) hS rfl
  let mkTr : M → List (Cslib.DataStructure.ApproximateMembership.Label u) :=
    fun m ↦ staticQueryTrace (F.query m) insOps queries
  have hact_after : ∀ k, Cslib.DataStructure.ApproximateMembership.activeSetBefore ops
      (insOps.length + k) = S := by
    intro k
    unfold Cslib.DataStructure.ApproximateMembership.activeSetBefore
    unfold Cslib.DataStructure.ApproximateMembership.activeSet
    have htake : ops.take (insOps.length + k) =
        insOps ++ (queries.map Cslib.DataStructure.ApproximateMembership.Op.query).take k := by
      simp [ops, List.take_append, List.take_of_length_le]
    rw [htake, Cslib.DataStructure.ApproximateMembership.activeSetFrom_append]
    have h1 : Cslib.DataStructure.ApproximateMembership.activeSetFrom ∅ insOps = S := hact
    rw [h1]
    have hq_inv : ∀ (qs : List (Fin u)) (A : Finset (Fin u)),
        Cslib.DataStructure.ApproximateMembership.activeSetFrom A
          (qs.map Cslib.DataStructure.ApproximateMembership.Op.query) = A := by
      intro qs
      induction qs with
      | nil => intro A; rfl
      | cons q rest ih =>
        intro A
        simp [Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons, ih]
    rw [← List.map_take, hq_inv]
  constructor
  · intro tr htr
    rw [PMF.mem_support_map_iff] at htr
    rcases htr with ⟨m, hm, rfl⟩
    constructor
    · change (mkTr m).map Sigma.fst = ops
      simp only [mkTr, staticQueryTrace, ops, List.map_append, List.map_map]
      congr 1
      have hid : (Sigma.fst ∘ fun o : Cslib.DataStructure.ApproximateMembership.Op u ↦
          match o with
          | .insert x =>
            (⟨.insert x, PUnit.unit⟩ : Cslib.DataStructure.ApproximateMembership.Label u)
          | .delete x =>
            (⟨.delete x, PUnit.unit⟩ : Cslib.DataStructure.ApproximateMembership.Label u)
          | .query x =>
            (⟨.query x, F.query m x⟩ :
              Cslib.DataStructure.ApproximateMembership.Label u)) = id := by
        funext o
        cases o <;> rfl
      rw [hid, List.map_id]
    · intro idx hidx x hop hxS
      by_cases hlt : idx < insOps.length
      · have h1 : ops[idx]? = insOps[idx]? := by simp [ops, List.getElem?_append_left hlt]
        rw [h1, List.getElem?_eq_getElem hlt] at hop
        have hmem : insOps[idx] ∈ insOps := List.getElem_mem hlt
        rcases hins _ hmem with ⟨y, hy⟩
        rw [hy] at hop
        cases hop
      · have hge : insOps.length ≤ idx := Nat.le_of_not_lt hlt
        have hk : idx - insOps.length < queries.length := by
          simp only [ops, List.length_append, List.length_map] at hidx; omega
        have h1 : ops[idx]? = (queries.map
            Cslib.DataStructure.ApproximateMembership.Op.query)[idx - insOps.length]? := by
          simp [ops, List.getElem?_append_right hge]
        rw [h1, List.getElem?_map, List.getElem?_eq_getElem hk] at hop
        simp only [Option.map_some, Option.some.injEq,
          Cslib.DataStructure.ApproximateMembership.Op.query.injEq] at hop
        have hidx_eq : idx = insOps.length + (idx - insOps.length) := by omega
        rw [hidx_eq, hact_after] at hxS
        have h2 : (mkTr m)[idx]? = (queries.map
            (fun y ↦ (⟨.query y, F.query m y⟩ :
              Cslib.DataStructure.ApproximateMembership.Label u)))[idx - insOps.length]? := by
          simp only [mkTr, staticQueryTrace]
          rw [List.getElem?_append_right (by simp [hge]), List.length_map]
        rw [h2, List.getElem?_map, List.getElem?_eq_getElem hk]
        simp only [Option.map_some, Option.some.injEq, hop]
        have htrue := F.no_false_negatives S ∅ (Finset.disjoint_empty_right S) hS rfl m hm x hxS
        rw [htrue]
  · intro idx hidx x hop hxNotS
    by_cases hlt : idx < insOps.length
    · have h1 : ops[idx]? = insOps[idx]? := by simp [ops, List.getElem?_append_left hlt]
      rw [h1, List.getElem?_eq_getElem hlt] at hop
      rcases hins _ (List.getElem_mem hlt) with ⟨y, hy⟩
      rw [hy] at hop
      cases hop
    · have hge : insOps.length ≤ idx := Nat.le_of_not_lt hlt
      have hk : idx - insOps.length < queries.length := by
        simp only [ops, List.length_append, List.length_map] at hidx; omega
      have h1 : ops[idx]? = (queries.map
          Cslib.DataStructure.ApproximateMembership.Op.query)[idx - insOps.length]? := by
        simp [ops, List.getElem?_append_right hge]
      rw [h1, List.getElem?_map, List.getElem?_eq_getElem hk] at hop
      simp only [Option.map_some, Option.some.injEq,
        Cslib.DataStructure.ApproximateMembership.Op.query.injEq] at hop
      have hidx_eq : idx = insOps.length + (idx - insOps.length) := by omega
      rw [hidx_eq, hact_after] at hxNotS
      have hpre : mkTr ⁻¹' {tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx x}
          = {m | F.query m x = true} := by
        ext m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq,
          Cslib.DataStructure.ApproximateMembership.FalsePositiveAt]
        have h2 : (mkTr m)[idx]? = (queries.map
            (fun y ↦ (⟨.query y, F.query m y⟩ :
              Cslib.DataStructure.ApproximateMembership.Label u)))[idx - insOps.length]? := by
          simp only [mkTr, staticQueryTrace]
          rw [List.getElem?_append_right (by simp [hge]), List.length_map]
        rw [h2, List.getElem?_map, List.getElem?_eq_getElem hk]
        simp [hop]
      have hmap : (dist.map mkTr).toOuterMeasure
          {tr | Cslib.DataStructure.ApproximateMembership.FalsePositiveAt tr idx x} =
          dist.toOuterMeasure {m | F.query m x = true} := by
        rw [PMF.toOuterMeasure_map_apply, hpre]
      rw [hmap]
      have hbound := F.false_positive_bound S ∅ (Finset.disjoint_empty_right S) hS rfl x
        (by simpa using hxNotS)
      have hntop : dist.toOuterMeasure {m | F.query m x = true} ≠ ⊤ :=
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hntop]
      exact ENNReal.ofReal_le_ofReal hbound

end SpecialCases

section XorProbing

/-- Evaluate an `r`-bit XOR probing filter table on element `x` by XOR-summing the table entries at
all positions in `probeSet x` (Section 2.3, `main.tex:156`). Since `Cslib.BitString r` inherits
coordinatewise XOR as `+` from `BooleanRing Bool`, `∑` computes the bitwise XOR. -/
def xorEval {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (x : U) : BitString r :=
  ∑ p ∈ probeSet x, table p

/-- Membership query on an `r`-bit XOR probing filter: returns `true` iff `xorEval` matches the
element's fingerprint `fp x` (`main.tex:156-158`). -/
def xorQuery {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (fp : U → BitString r) (x : U) : Bool :=
  decide (xorEval probeSet table x = fp x)

/-- Characterization of `xorQuery` returning `true`. -/
@[simp]
theorem xorQuery_eq_true_iff {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (fp : U → BitString r) (x : U) :
    xorQuery probeSet table fp x = true ↔ xorEval probeSet table x = fp x := by
  simp [xorQuery]

/-- Characterization of `xorQuery` returning `false`. -/
@[simp]
theorem xorQuery_eq_false_iff {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (fp : U → BitString r) (x : U) :
    xorQuery probeSet table fp x = false ↔ xorEval probeSet table x ≠ fp x := by
  simp [xorQuery]

/-- Coordinatewise evaluation of `xorEval`. -/
theorem xorEval_apply {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString r) (x : U) (i : Fin r) :
    xorEval probeSet table x i = ∑ p ∈ probeSet x, table p i := by
  simp [xorEval, Finset.sum_apply]

/-- `xorEval` depends only on table entries inside `probeSet x`. -/
theorem xorEval_congr {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    {t₁ t₂ : Fin m → BitString r} {x : U} (h : ∀ p ∈ probeSet x, t₁ p = t₂ p) :
    xorEval probeSet t₁ x = xorEval probeSet t₂ x :=
  Finset.sum_congr rfl h

/-- Extracting the prefix `r₁` bits commutes with `xorEval`. -/
theorem fstBits_xorEval {U : Type*} {m r₁ r₂ : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString (r₁ + r₂)) (x : U) :
    fstBits (xorEval probeSet table x) = xorEval probeSet (fun p ↦ fstBits (table p)) x := by
  funext i
  rw [fstBits_apply, xorEval_apply, xorEval_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fstBits_apply]

/-- Extracting the suffix `r₂` bits commutes with `xorEval`. -/
theorem sndBits_xorEval {U : Type*} {m r₁ r₂ : ℕ} (probeSet : U → Finset (Fin m))
    (table : Fin m → BitString (r₁ + r₂)) (x : U) :
    sndBits (xorEval probeSet table x) = xorEval probeSet (fun p ↦ sndBits (table p)) x := by
  funext i
  rw [sndBits_apply, xorEval_apply, xorEval_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sndBits_apply]

/-- Bit-concatenation of two XOR tables sharing the same `probeSet` commutes with `xorEval`
(formalizing single-pass concatenated lookups in Section 3.6, `main.tex:347, 369`). -/
theorem xorEval_append {U : Type*} {m r₁ r₂ : ℕ} (probeSet : U → Finset (Fin m))
    (t₁ : Fin m → BitString r₁) (t₂ : Fin m → BitString r₂) (x : U) :
    xorEval probeSet (fun p ↦ Fin.append (t₁ p) (t₂ p)) x =
      Fin.append (xorEval probeSet t₁ x) (xorEval probeSet t₂ x) := by
  rw [← append_fstBits_sndBits (xorEval probeSet (fun p ↦ Fin.append (t₁ p) (t₂ p)) x)]
  rw [fstBits_xorEval, sndBits_xorEval]
  simp [fstBits_append, sndBits_append]

/-- Flip bit `0` of an `r`-bit string (producing a distinct bit string whenever `r > 0`). -/
def flipBitZero {r : ℕ} (v : BitString r) : BitString r :=
  v + fun i ↦ decide (i.val = 0)

/-- Flipping bit `0` always yields a distinct bit string when `0 < r`. -/
theorem flipBitZero_ne {r : ℕ} (hr : 0 < r) (v : BitString r) : flipBitZero v ≠ v := by
  intro heq
  have h0 := congr_fun heq ⟨0, hr⟩
  simp only [flipBitZero, Pi.add_apply, decide_true] at h0
  cases hv : v ⟨0, hr⟩ <;> simp [hv] at h0

/-- A valid peeling order `L` of key set `K` under probe map `probeSet`:
1. The keys in `L` have no duplicates and form `K`;
2. Each peeled pair `(x, p)` selects a position `p ∈ probeSet x`;
3. For every `(x, p)` preceding `(y, _)` in `L`, position `p` does not occur in `probeSet y`. -/
structure PeelingOrder {U : Type*} [DecidableEq U] {m : ℕ}
    (probeSet : U → Finset (Fin m)) (K : Finset U) (L : List (U × Fin m)) : Prop where
  /-- Keys in `L` are pairwise distinct. -/
  nodup_keys : (L.map Prod.fst).Nodup
  /-- The set of keys in `L` equals `K`. -/
  keys_eq : (L.map Prod.fst).toFinset = K
  /-- Each peeled position belongs to its key's probe set. -/
  mem_probeSet : ∀ xp ∈ L, xp.2 ∈ probeSet xp.1
  /-- Each peeled position is absent from the probe sets of all subsequent keys. -/
  peel_disjoint : L.Pairwise fun a b ↦ a.2 ∉ probeSet b.1

/-- Constructive back-substitution builder for an XOR probing filter from a peeling order `L`,
starting from an arbitrary initial table `init` (which may hold random values for unused slots). -/
def buildFromPeeling {U : Type*} {m r : ℕ} (probeSet : U → Finset (Fin m))
    (target : U → BitString r) (init : Fin m → BitString r) :
    List (U × Fin m) → (Fin m → BitString r)
  | [] => init
  | (x, p) :: rest =>
    let t := buildFromPeeling probeSet target init rest
    Function.update t p (target x + ∑ q ∈ (probeSet x).erase p, t q)

private theorem xorEval_buildFromPeeling_aux {U : Type*} {m r : ℕ}
    (probeSet : U → Finset (Fin m)) (target : U → BitString r) (init : Fin m → BitString r) :
    ∀ (L : List (U × Fin m)),
      (∀ xp ∈ L, xp.2 ∈ probeSet xp.1) →
      (L.Pairwise fun a b ↦ a.2 ∉ probeSet b.1) →
      ∀ xp ∈ L, xorEval probeSet (buildFromPeeling probeSet target init L) xp.1 = target xp.1
  | [], _, _, _, hmem => by cases hmem
  | (x, p) :: rest, hprobe, hpair, yq, hmem => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hhead, htail⟩
    have hprobe_rest : ∀ ab ∈ rest, ab.2 ∈ probeSet ab.1 :=
      fun ab hab ↦ hprobe ab (List.mem_cons_of_mem _ hab)
    have ih := xorEval_buildFromPeeling_aux probeSet target init rest hprobe_rest htail
    set t := buildFromPeeling probeSet target init rest
    have hp : p ∈ probeSet x := hprobe (x, p) List.mem_cons_self
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · set val : BitString r := target x + ∑ q' ∈ (probeSet x).erase p, t q'
      change ∑ q ∈ probeSet x, Function.update t p val q = target x
      rw [← Finset.insert_erase hp, Finset.sum_insert (Finset.notMem_erase p (probeSet x))]
      rw [Function.update_self]
      have hsum : ∑ q ∈ (probeSet x).erase p, Function.update t p val q =
          ∑ q ∈ (probeSet x).erase p, t q := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hq) _ t
      rw [hsum]
      exact Cslib.BitString.add_cancel_right (target x) (∑ q ∈ (probeSet x).erase p, t q)
    · have hp_not : p ∉ probeSet yq.1 := hhead yq hmem_rest
      have hagree : xorEval probeSet
          (Function.update t p (target x + ∑ q' ∈ (probeSet x).erase p, t q')) yq.1 =
          xorEval probeSet t yq.1 := by
        refine xorEval_congr probeSet fun q hq ↦ ?_
        exact Function.update_of_ne (fun hqp ↦ hp_not (by rwa [← hqp])) _ t
      exact hagree.trans (ih yq hmem_rest)

/-- Constructive correctness of XOR probing filters: given any valid peeling order `L` for key set
`K`, back-substitution produces a table matching `target x` on every `x ∈ K`. -/
theorem xorEval_buildFromPeeling {U : Type*} [DecidableEq U] {m r : ℕ}
    {probeSet : U → Finset (Fin m)} {K : Finset U} {L : List (U × Fin m)}
    (hL : PeelingOrder probeSet K L) (target : U → BitString r) (init : Fin m → BitString r)
    {x : U} (hx : x ∈ K) :
    xorEval probeSet (buildFromPeeling probeSet target init L) x = target x := by
  have hx' : x ∈ (L.map Prod.fst).toFinset := hL.keys_eq.symm ▸ hx
  rw [List.mem_toFinset, List.mem_map] at hx'
  rcases hx' with ⟨⟨x', p⟩, hmem, rfl⟩
  exact xorEval_buildFromPeeling_aux probeSet target init L hL.mem_probeSet hL.peel_disjoint
    (x', p) hmem

/-- `buildFromPeeling` depends only on the restriction of `target` to the peeled key set `K`. -/
theorem buildFromPeeling_congr_target {U : Type*} [DecidableEq U] {m r : ℕ}
    {probeSet : U → Finset (Fin m)} {K : Finset U} {L : List (U × Fin m)}
    (hL : PeelingOrder probeSet K L) {target₁ target₂ : U → BitString r}
    (ht : ∀ x ∈ K, target₁ x = target₂ x) (init : Fin m → BitString r) :
    buildFromPeeling probeSet target₁ init L = buildFromPeeling probeSet target₂ init L := by
  have haux : ∀ (L' : List (U × Fin m)),
      (∀ xp ∈ L', target₁ xp.1 = target₂ xp.1) →
      buildFromPeeling probeSet target₁ init L' = buildFromPeeling probeSet target₂ init L' := by
    intro L'
    induction L' with
    | nil => intro _; rfl
    | cons xp rest ih =>
      intro h'
      simp only [buildFromPeeling]
      rw [h' xp List.mem_cons_self, ih (fun yq hyq ↦ h' yq (List.mem_cons_of_mem _ hyq))]
  refine haux L fun xp hxp ↦ ht xp.1 ?_
  rw [← hL.keys_eq, List.mem_toFinset, List.mem_map]
  exact ⟨xp, hxp, rfl⟩

/-- Any injective single-position map gives a valid peeling order on any finite key set `K`. -/
theorem exists_peelingOrder_of_injOn {U : Type*} [DecidableEq U] {m : ℕ}
    (pos : U → Fin m) {K : Finset U} (hinj : Set.InjOn pos (K : Set U)) :
    ∃ L : List (U × Fin m), PeelingOrder (fun x ↦ {pos x}) K L := by
  refine ⟨K.toList.map (fun x ↦ (x, pos x)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using K.nodup_toList
  · ext x
    simp [Function.comp_def]
  · intro xp hxp
    rcases List.mem_map.mp hxp with ⟨x, _, rfl⟩
    simp
  · rw [List.pairwise_map]
    refine K.nodup_toList.imp_of_mem fun {a b} ha hb hab ↦ ?_
    simp only [Finset.mem_singleton]
    intro hEq
    exact hab (hinj (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hEq)

end XorProbing

end Papers.arxiv_2111_06856
