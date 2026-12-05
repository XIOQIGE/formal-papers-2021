module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Feng, Xuanlong Ma, Huiling Xu,
   "Completeness-resolvable graphs", arXiv:2101.02838, https://arxiv.org/abs/2101.02838, DOI:
   https://doi.org/10.1007/s00373-021-02447-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Papers.arxiv_2101_02838.PosetC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Upper-Bound Extremal Family $\mathcal{Q}_k$ and Graph $\mathbb{Q}_k$ in $\mathcal{C}_k$

Second half of Subsection 4.2 of Min Feng, Xuanlong Ma, and Huiling Xu, *Completeness-resolvable
graphs* (`arXiv:2101.02838`): edge choice sets $\epsilon_i(x)$ (`edgeChoiceSet`), pairwise
disjointness (`disjoint_edgeChoiceSet`, `\label{epsilonix}`), the extremal family $\mathcal{Q}_k$
(`InFamilyQ`, `familyQ`, `\label{qk}`), the deleted grid graph $\mathbb{Q}_k$ (`graphQ`), and the
characterization of all $k$-minimal graphs attaining the upper edge-count bound
$k(3^{k-1} + 2^{k-1})$ (`isCMinimal_card_edgeFinset_eq_upper_iff`).

## Main declarations

* **Edge choice sets**: `edgeChoiceSet`, `edgeChoiceSet_def`, `mem_edgeChoiceSet`,
  `edgeChoiceSet_subset_bipartiteC`, `edgeChoiceSet_subset_bipartiteD`,
  `edgeChoiceSet_subset_bipartiteC_union_bipartiteD`, `edgeChoiceSet_nonempty`,
  `disjoint_edgeChoiceSet`, `edgeChoiceSet_inter_eq_empty_of_ne`.
* **Extremal family $\mathcal{Q}_k$**: `InFamilyQ`, `inFamilyQ_def`, `inFamilyQ_iff`,
  `familyQ`, `familyQ_def`, `mem_familyQ_iff`, `isCMinimal_of_mem_familyQ`,
  `card_edgeFinset_of_mem_familyQ`.
* **The graph $\mathbb{Q}_k$**: `graphQ`, `graphQ_def`, `graphQ_adj_boxPower`, `graphQ_adj`,
  `instDecidableRelGraphQAdj`, `graphQ_mem_familyQ`, `isCMinimal_graphQ`, `graphQ_mem_familyC`,
  `card_edgeFinset_graphQ`.
* **Upper-bound characterization**: `isCMinimal_card_edgeFinset_eq_upper_iff`.

## Source correspondence

`main.tex`, Subsection 4.2 (`lines 854–953`):
* `lines 856–880`: `edgeChoiceSet`.
* `\label{epsilonix}` (`lines 882–904`): `disjoint_edgeChoiceSet`.
* `\label{qk}` (`lines 906–919`): `InFamilyQ`, `familyQ`, `isCMinimal_of_mem_familyQ`,
  `card_edgeFinset_of_mem_familyQ`.
* `lines 921–924`: `graphQ`, `graphQ_mem_familyQ`.
* `lines 931–953`: `isCMinimal_card_edgeFinset_eq_upper_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_02838

open Finset SimpleGraph

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
private lemma fin3_succ_pair {a b : Fin 3} (h : a.val + 1 = b.val) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by fin_cases a <;> fin_cases b <;> simp_all
private lemma fin3_of_natAbs_two {a b : Fin 3} (ha : a = 2)
    (h : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1) (hne : b ≠ 2) : b = 1 := by
  fin_cases b <;> simp_all
private lemma fin3_of_natAbs_zero {a b : Fin 3} (ha : a = 0)
    (h : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1) (hne : b ≠ 0) : b = 1 := by
  fin_cases b <;> simp_all
private lemma fin3_of_natAbs_zero_left {a b : Fin 3} (hb : b = 0) (ha : a = 1 ∨ a = 2)
    (h : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ 1) : a = 1 := by fin_cases a <;> simp_all
private lemma edgeSet_fromEdgeSet_of_disjoint {V : Type*} {E : Set (Sym2 V)}
    (h : Disjoint E Sym2.diagSet) : (fromEdgeSet E).edgeSet = E := by
  rw [edgeSet_fromEdgeSet, h.sdiff_eq_left]
private lemma sym2_eq_of_mem {α : Type*} {x : α} {e : Sym2 α} (hx : x ∈ e) :
    ∃ y, e = s(x, y) := by
  induction e using Sym2.ind with | _ a b =>
    rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exacts [⟨b, rfl⟩, ⟨a, Sym2.eq_swap⟩]
private lemma eq_of_sum_eq_of_le {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hsum : ∑ x ∈ s, f x = ∑ x ∈ s, g x) : ∀ x ∈ s, f x = g x :=
  fun x hx ↦ by
    by_contra hne; have := Finset.sum_lt_sum hle ⟨x, hx, lt_of_le_of_ne (hle x hx) hne⟩; omega

private lemma pairwiseDisjoint_of_card_biUnion_eq_sum {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (hcard : (s.biUnion f).card = ∑ i ∈ s, (f i).card) :
    (s : Set ι).PairwiseDisjoint f := by
  classical
  intro i hi j hj hij
  have hi' : i ∈ s := hi; have hj' : j ∈ s := hj
  set T : Finset α := (s.erase i).biUnion f
  have hbi : (s.biUnion f).card = (f i ∪ T).card :=
    congrArg Finset.card (by rw [← Finset.insert_erase hi', Finset.biUnion_insert])
  have hT_le : T.card ≤ ∑ x ∈ s.erase i, (f x).card := Finset.card_biUnion_le
  have hsum : ∑ x ∈ s, (f x).card = (f i).card + ∑ x ∈ s.erase i, (f x).card :=
    (Finset.add_sum_erase s (fun x ↦ (f x).card) hi').symm
  have hinter := Finset.card_union_add_card_inter (f i) T
  have hzero : (f i ∩ T).card = 0 := by omega
  exact (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)).mono_right
    (Finset.subset_biUnion_of_mem f (Finset.mem_erase.mpr ⟨hij.symm, hj'⟩))

/-! ### 1. Edge Choice Sets $\epsilon_i(x)$ and Pairwise Disjointness -/

section EdgeChoiceSets

/-- The set of candidate covering edges `edgeChoiceSet i x` ($\epsilon_i(x)$) at coordinate `i`
and vertex `x ∈ [3]_i^k(2) ∪ S_i^k`. Here `{0, 1, 2}` on `Fin 3` represents `{1, 2, 3}`. -/
def edgeChoiceSet {k : ℕ} (i : Fin k) (x : Fin k → Fin 3) : Set (Sym2 (Fin k → Fin 3)) :=
  {e | x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧
    ∃ x' : Fin k → Fin 3, e = s(x, x') ∧ (x' i).val + 1 = (x i).val ∧
      ∀ t : Fin k, t ≠ i →
        (x ∈ topTwoThreeSlice k i → x' t = x t) ∧
        (x ∈ sliceX k ∩ coordSliceSingleVal i 1 →
          (x t = 1 → x' t = 1 ∨ x' t = 2) ∧ (x t = 2 → x' t = 2)) ∧
        (x ∉ sliceX k ∧ x ∈ coordSliceSingleVal i 1 →
          (x t = 0 → x' t = 0) ∧ ((x t = 1 ∨ x t = 2) → x' t = 1 ∨ x' t = 2))}

theorem edgeChoiceSet_def {k : ℕ} (i : Fin k) (x : Fin k → Fin 3) :
    edgeChoiceSet i x =
      {e | x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧
        ∃ x' : Fin k → Fin 3, e = s(x, x') ∧ (x' i).val + 1 = (x i).val ∧
          ∀ t : Fin k, t ≠ i →
            (x ∈ topTwoThreeSlice k i → x' t = x t) ∧
            (x ∈ sliceX k ∩ coordSliceSingleVal i 1 →
              (x t = 1 → x' t = 1 ∨ x' t = 2) ∧ (x t = 2 → x' t = 2)) ∧
            (x ∉ sliceX k ∧ x ∈ coordSliceSingleVal i 1 →
              (x t = 0 → x' t = 0) ∧ ((x t = 1 ∨ x t = 2) → x' t = 1 ∨ x' t = 2))} := by
  rw [edgeChoiceSet]

theorem mem_edgeChoiceSet {k : ℕ} {i : Fin k} {x : Fin k → Fin 3}
    {e : Sym2 (Fin k → Fin 3)} :
    e ∈ edgeChoiceSet i x ↔
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧
        ∃ x' : Fin k → Fin 3, e = s(x, x') ∧ (x' i).val + 1 = (x i).val ∧
          ∀ t : Fin k, t ≠ i →
            (x ∈ topTwoThreeSlice k i → x' t = x t) ∧
            (x ∈ sliceX k ∩ coordSliceSingleVal i 1 →
              (x t = 1 → x' t = 1 ∨ x' t = 2) ∧ (x t = 2 → x' t = 2)) ∧
            (x ∉ sliceX k ∧ x ∈ coordSliceSingleVal i 1 →
              (x t = 0 → x' t = 0) ∧ ((x t = 1 ∨ x t = 2) → x' t = 1 ∨ x' t = 2)) := by
  rw [edgeChoiceSet_def]; rfl

private lemma edgeChoiceSet_not_isDiag {k : ℕ} {i : Fin k} {x : Fin k → Fin 3}
    {e : Sym2 (Fin k → Fin 3)} (he : e ∈ edgeChoiceSet i x) : ¬ e.IsDiag := by
  obtain ⟨_, x', rfl, hx'i, _⟩ := mem_edgeChoiceSet.mp he
  rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg (fun f ↦ (f i).val) h; omega

/-- For `x ∈ [3]_i^k(2)`, every edge in `edgeChoiceSet i x` belongs to `bipartiteC k i`. -/
theorem edgeChoiceSet_subset_bipartiteC {k : ℕ} {i : Fin k} {x : Fin k → Fin 3}
    (hx : x ∈ coordSliceSingleVal i 1) : edgeChoiceSet i x ⊆ (bipartiteC k i).edgeSet := by
  intro e he
  obtain ⟨_, x', rfl, hx'i, hrest⟩ := mem_edgeChoiceSet.mp he
  have hxi : x i = 1 := mem_coordSliceSingleVal.mp hx
  have hx'i0 : x' i = 0 :=
    (fin3_succ_pair hx'i).elim (·.1) fun h ↦ absurd (h.2.symm.trans hxi) (by decide)
  rw [mem_edgeSet, bipartiteC_adj]
  refine ⟨Or.inr ⟨hx'i0, hxi⟩, fun t hti ↦ ?_⟩
  have ht := hrest t hti
  by_cases hxX : x ∈ sliceX k
  · have ht2 := ht.2.1 ⟨hxX, hx⟩
    rcases mem_sliceX.mp hxX t with h1 | h2
    · rcases ht2.1 h1 with h' | h' <;> simp [h1, h']
    · simp [h2, ht2.2 h2]
  · have ht3 := ht.2.2 ⟨hxX, hx⟩
    rcases fin3_cases (x t) with h0 | h1 | h2
    · simp [h0, ht3.1 h0]
    · rcases ht3.2 (.inl h1) with h' | h' <;> simp [h1, h']
    · rcases ht3.2 (.inr h2) with h' | h' <;> simp [h2, h']

/-- For `x ∈ S_i^k`, every edge in `edgeChoiceSet i x` belongs to `bipartiteD k i`. -/
theorem edgeChoiceSet_subset_bipartiteD {k : ℕ} {i : Fin k} {x : Fin k → Fin 3}
    (hx : x ∈ topTwoThreeSlice k i) : edgeChoiceSet i x ⊆ (bipartiteD k i).edgeSet := by
  intro e he
  obtain ⟨_, x', rfl, hx'i, hrest⟩ := mem_edgeChoiceSet.mp he
  have hxi : x i = 2 := (mem_topTwoThreeSlice.mp hx).2
  have hx'i1 : x' i = 1 := (fin3_succ_pair hx'i).elim (fun h ↦ absurd (h.2.symm.trans hxi)
    (by decide)) (fun h ↦ h.1)
  rw [mem_edgeSet, bipartiteD_adj]
  exact ⟨Or.inr ⟨hx'i1, hxi⟩, fun t hti ↦ by simp [(hrest t hti).1 hx]⟩

/-- Every edge in `edgeChoiceSet i x` belongs to
`(bipartiteC k i).edgeSet ∪ (bipartiteD k i).edgeSet`. -/
theorem edgeChoiceSet_subset_bipartiteC_union_bipartiteD {k : ℕ} (i : Fin k) (x : Fin k → Fin 3) :
    edgeChoiceSet i x ⊆ (bipartiteC k i).edgeSet ∪ (bipartiteD k i).edgeSet := by
  intro e he
  rcases (mem_edgeChoiceSet.mp he).1 with hxC | hxD
  · exact Or.inl (edgeChoiceSet_subset_bipartiteC hxC he)
  · exact Or.inr (edgeChoiceSet_subset_bipartiteD hxD he)

/-- For every `x ∈ [3]_i^k(2) ∪ S_i^k`, `edgeChoiceSet i x` is nonempty. -/
theorem edgeChoiceSet_nonempty {k : ℕ} {i : Fin k} {x : Fin k → Fin 3}
    (hx : x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i) : (edgeChoiceSet i x).Nonempty := by
  have hpos : 0 < (x i).val := by
    rcases hx with hxC | hxD
    · simp [mem_coordSliceSingleVal.mp hxC]
    · simp [(mem_topTwoThreeSlice.mp hxD).2]
  let x' : Fin k → Fin 3 := Function.update x i ⟨(x i).val - 1, by omega⟩
  refine ⟨s(x, x'), mem_edgeChoiceSet.mpr ⟨hx, x', rfl, ?_, fun t hti ↦ ?_⟩⟩
  · simp [x']; omega
  · have htx : x' t = x t := by simp [x', hti]
    refine ⟨fun _ ↦ htx, fun _ ↦ ⟨fun h ↦ .inl (htx.trans h), fun h ↦ htx.trans h⟩,
      fun _ ↦ ⟨fun h ↦ htx.trans h, fun h ↦ htx ▸ h⟩⟩

/-- Distinct pairs `(i, x) ≠ (j, y)` have disjoint edge choice sets. -/
theorem disjoint_edgeChoiceSet {k : ℕ} {i j : Fin k} {x y : Fin k → Fin 3}
    (hx : x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i)
    (hy : y ∈ coordSliceSingleVal j 1 ∪ topTwoThreeSlice k j)
    (hne : (i, x) ≠ (j, y)) :
    Disjoint (edgeChoiceSet i x) (edgeChoiceSet j y) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨_, x', rfl, hx'i, hxt⟩ := mem_edgeChoiceSet.mp he₁
  obtain ⟨_, y', heq, hy'j, hyt⟩ := mem_edgeChoiceSet.mp he₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hij : i ≠ j := fun h ↦ hne (Prod.ext h rfl)
    have hxtj := hxt j hij.symm
    rcases hx with hxC | hxD
    · by_cases hxX : x ∈ sliceX k
      · have hj := hxtj.2.1 ⟨hxX, hxC⟩
        rcases mem_sliceX.mp hxX j with h1 | h2
        · rcases hj.1 h1 with h' | h' <;> simp [h1, h'] at hy'j
        · simp [h2, hj.2 h2] at hy'j
      · have hj := hxtj.2.2 ⟨hxX, hxC⟩
        rcases fin3_cases (x j) with h0 | h1 | h2
        · simp [h0, hj.1 h0] at hy'j
        · rcases hj.2 (.inl h1) with h' | h' <;> simp [h1, h'] at hy'j
        · have hyD : x ∈ topTwoThreeSlice k j := by
            rcases hy with hyC | hyD
            · exact absurd ((mem_coordSliceSingleVal.mp hyC).symm.trans h2) (by decide)
            · exact hyD
          exact hxX (mem_sliceX.mpr (mem_topTwoThreeSlice.mp hyD).1)
    · have := hxtj.1 hxD; simp [this] at hy'j
  · by_cases hij : i = j
    · subst hij; omega
    · rcases hx with hxC | hxD
      · have hxi : x i = 1 := mem_coordSliceSingleVal.mp hxC
        have hyi : x' i = 0 := (fin3_succ_pair hx'i).elim (·.1) fun h ↦
          absurd (h.2.symm.trans hxi) (by decide)
        have hxtj := hxt j (Ne.symm hij)
        have hyj2 : x' j = 2 := by
          rcases fin3_succ_pair hy'j with ⟨hxj, hx'j⟩ | ⟨_, hx'j⟩
          · exfalso
            by_cases hxX : x ∈ sliceX k
            · rcases mem_sliceX.mp hxX j with h | h <;> exact absurd (hxj.symm.trans h) (by decide)
            · have := (hxtj.2.2 ⟨hxX, hxC⟩).1 hxj
              exact absurd (hx'j.symm.trans this) (by decide)
          · exact hx'j
        have hyD : x' ∈ topTwoThreeSlice k j := by
          rcases hy with hyC | hyD
          · exact absurd ((mem_coordSliceSingleVal.mp hyC).symm.trans hyj2) (by decide)
          · exact hyD
        have heq_i := (hyt i hij).1 hyD
        exact absurd (hxi.symm.trans (heq_i.trans hyi)) (by decide)
      · have := (hxt j (Ne.symm hij)).1 hxD; simp [this] at hy'j

/-- Intersection of distinct edge choice sets is empty. -/
theorem edgeChoiceSet_inter_eq_empty_of_ne {k : ℕ} {i j : Fin k} {x y : Fin k → Fin 3}
    (hne : (i, x) ≠ (j, y)) : edgeChoiceSet i x ∩ edgeChoiceSet j y = ∅ := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro he₁ he₂
  exact Set.disjoint_left.mp
    (disjoint_edgeChoiceSet (mem_edgeChoiceSet.mp he₁).1 (mem_edgeChoiceSet.mp he₂).1 hne)
    he₁ he₂

end EdgeChoiceSets

/-! ### 2. The Upper-Bound Extremal Family $\mathcal{Q}_k$ -/

section FamilyQ

/-- Predicate characterizing graphs in the upper-bound extremal family $\mathcal{Q}_k$. -/
def InFamilyQ (k : ℕ) (H₂ : SimpleGraph (Fin k → Fin 3)) : Prop :=
  ∃ E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3),
    (∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x) ∧
      H₂ = fromEdgeSet {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
        x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x}

theorem inFamilyQ_def (k : ℕ) (H₂ : SimpleGraph (Fin k → Fin 3)) :
    InFamilyQ k H₂ =
      (∃ E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3),
        (∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x) ∧
          H₂ = fromEdgeSet {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
            x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x}) := by
  rw [InFamilyQ]

theorem inFamilyQ_iff (k : ℕ) (H₂ : SimpleGraph (Fin k → Fin 3)) :
    InFamilyQ k H₂ ↔
      ∃ E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3),
        (∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x) ∧
          H₂ = fromEdgeSet {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
            x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x} := by
  rw [inFamilyQ_def]

/-- The upper-bound extremal family $\mathcal{Q}_k$. -/
def familyQ (k : ℕ) : Set (SimpleGraph (Fin k → Fin 3)) := {H₂ | InFamilyQ k H₂}

theorem familyQ_def (k : ℕ) : familyQ k = {H₂ | InFamilyQ k H₂} := by rw [familyQ]

@[simp, grind =] theorem mem_familyQ_iff {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)} :
    H₂ ∈ familyQ k ↔ InFamilyQ k H₂ := by rw [familyQ_def]; rfl

private lemma edgeSet_of_inFamilyQ {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    {E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3)}
    (hE : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x)
    (hH₂ : H₂ = fromEdgeSet {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x}) :
    H₂.edgeSet = {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x} := by
  subst hH₂
  refine edgeSet_fromEdgeSet_of_disjoint (Set.disjoint_left.mpr fun e he hdiag ↦ ?_)
  obtain ⟨i, x, hx, rfl⟩ := he
  exact edgeChoiceSet_not_isDiag (hE i x hx) hdiag

private def slicePairsFinset (k : ℕ) : Finset ((_ : Fin k) × (Fin k → Fin 3)) :=
  Finset.univ.sigma fun i : Fin k ↦
    Finset.univ.filter fun x : Fin k → Fin 3 ↦
      x i = 1 ∨ ((∀ t : Fin k, x t = 1 ∨ x t = 2) ∧ x i = 2)

private lemma mem_slicePairsFinset {k : ℕ} {p : (_ : Fin k) × (Fin k → Fin 3)} :
    p ∈ slicePairsFinset k ↔ p.2 ∈ coordSliceSingleVal p.1 1 ∪ topTwoThreeSlice k p.1 := by
  simp [slicePairsFinset]

private lemma card_slicePairsFinset (k : ℕ) :
    (slicePairsFinset k).card = k * (3 ^ (k - 1) + 2 ^ (k - 1)) := by
  classical
  rw [slicePairsFinset, Finset.card_sigma, Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hset : (Finset.univ.filter fun x : Fin k → Fin 3 ↦
        x i = 1 ∨ ((∀ t : Fin k, x t = 1 ∨ x t = 2) ∧ x i = 2)) =
      (coordSliceSingleVal i (1 : Fin 3)).toFinset ∪ (topTwoThreeSlice k i).toFinset := by
    ext x; simp
  have hdisj : Disjoint (coordSliceSingleVal i (1 : Fin 3)).toFinset
      (topTwoThreeSlice k i).toFinset := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_toFinset, mem_coordSliceSingleVal, mem_topTwoThreeSlice] at hx1 hx2
    exact absurd (hx1.symm.trans hx2.2) (by decide)
  have h1 : (coordSliceSingleVal i (1 : Fin 3)).toFinset.card = 3 ^ (k - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_coordSliceSingleVal]
  have h2 : (topTwoThreeSlice k i).toFinset.card = 2 ^ (k - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_topTwoThreeSlice]
  rw [hset, Finset.card_union_of_disjoint hdisj, h1, h2]

private lemma injOn_slicePairsFinset {k : ℕ}
    (E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3))
    (hE : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x) :
    Set.InjOn (fun p : (_ : Fin k) × (Fin k → Fin 3) ↦ E p.1 p.2) (slicePairsFinset k) := by
  intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
  by_contra hne
  have hne' : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := fun h ↦
    hne (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
  rw [Finset.mem_coe, mem_slicePairsFinset] at hp₁ hp₂
  exact Set.disjoint_left.mp (disjoint_edgeChoiceSet hp₁ hp₂ hne')
    (hE p₁.1 p₁.2 hp₁) (by rw [heq]; exact hE p₂.1 p₂.2 hp₂)

private lemma coe_image_slicePairsFinset {k : ℕ}
    (E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3)) :
    (((slicePairsFinset k).image fun p ↦ E p.1 p.2 : Finset (Sym2 (Fin k → Fin 3))) :
      Set (Sym2 (Fin k → Fin 3))) =
        {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
          x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x} := by
  ext e
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_slicePairsFinset, Sigma.exists,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, x, hx, he⟩ ↦ ⟨i, x, hx, he.symm⟩, fun ⟨i, x, hx, he⟩ ↦ ⟨i, x, hx, he.symm⟩⟩

private lemma edge_eq_of_mem_edgeSubsetM_of_inFamilyQ {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    {E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3)}
    (hE : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x)
    (hedge : H₂.edgeSet = {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x})
    {i : Fin k} {x : Fin k → Fin 3} (hx : x ∈ coordSliceSingleVal i 1)
    {f : Sym2 (Fin k → Fin 3)} (hfM : f ∈ edgeSubsetM H₂ i) (hxf : x ∈ f) :
    f = E i x := by
  have hfE : f ∈ H₂.edgeSet := edgeSubsetM_subset_edgeSet H₂ i hfM
  have hfC : f ∈ (bipartiteC k i).edgeSet := edgeSubsetM_subset_bipartiteC H₂ i hfM
  rw [hedge] at hfE
  obtain ⟨j, y, hy, rfl⟩ := hfE
  obtain ⟨_, y', heq, hy'j, hyt⟩ := mem_edgeChoiceSet.mp (hE j y hy)
  rw [heq] at hfC hxf ⊢
  have hxi : x i = 1 := mem_coordSliceSingleVal.mp hx
  rw [mem_edgeSet, bipartiteC_adj] at hfC
  rw [Sym2.mem_iff] at hxf
  rcases hxf with rfl | rfl
  · by_cases hij : j = i
    · subst hij; exact heq.symm
    · have hy'i : y' i = 0 := by rcases hfC.1 with ⟨_, _⟩ | ⟨h0, _⟩ <;> simp_all
      have hti := hyt i (Ne.symm hij)
      rcases hy with hyC | hyD
      · by_cases hyX : x ∈ sliceX k
        · rcases (hti.2.1 ⟨hyX, hyC⟩).1 hxi with h1 | h2 <;> simp_all
        · rcases (hti.2.2 ⟨hyX, hyC⟩).2 (.inl hxi) with h1 | h2 <;> simp_all
      · have := hti.1 hyD; simp_all
  · by_cases hij : j = i
    · subst hij; have hyj : y j = 0 := by rcases hfC.1 with ⟨h0, _⟩ | ⟨_, _⟩ <;> simp_all
      simp [hyj] at hy'j
    · have hyi : y i = 0 := by rcases hfC.1 with ⟨h0, _⟩ | ⟨_, _⟩ <;> simp_all
      have hti := hyt i (Ne.symm hij)
      rcases hy with hyC | hyD
      · have hyX : y ∉ sliceX k := fun hX ↦ by rcases mem_sliceX.mp hX i with h | h <;> simp_all
        have := (hti.2.2 ⟨hyX, hyC⟩).1 hyi; simp_all
      · have := hti.1 hyD; simp_all

private lemma edge_eq_of_mem_edgeSubsetN_of_inFamilyQ {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    {E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3)}
    (hE : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i → E i x ∈ edgeChoiceSet i x)
    (hedge : H₂.edgeSet = {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x})
    {i : Fin k} {x : Fin k → Fin 3} (hx : x ∈ topTwoThreeSlice k i)
    {f : Sym2 (Fin k → Fin 3)} (hfN : f ∈ edgeSubsetN H₂ i) (hxf : x ∈ f) :
    f = E i x := by
  have hfE : f ∈ H₂.edgeSet := edgeSubsetN_subset_edgeSet H₂ i hfN
  have hfD : f ∈ (bipartiteD k i).edgeSet := edgeSubsetN_subset_bipartiteD H₂ i hfN
  rw [hedge] at hfE
  obtain ⟨j, y, hy, rfl⟩ := hfE
  obtain ⟨_, y', heq, hy'j, hyt⟩ := mem_edgeChoiceSet.mp (hE j y hy)
  rw [heq] at hfD hxf ⊢
  obtain ⟨hxX, hxi⟩ := mem_topTwoThreeSlice.mp hx
  rw [mem_edgeSet, bipartiteD_adj] at hfD
  rw [Sym2.mem_iff] at hxf
  rcases hxf with rfl | rfl
  · by_cases hij : j = i
    · subst hij; exact heq.symm
    · have hy'i : y' i = 1 := by rcases hfD.1 with ⟨_, _⟩ | ⟨h1, _⟩ <;> simp_all
      have hti := hyt i (Ne.symm hij)
      rcases hy with hyC | hyD
      · have := (hti.2.1 ⟨mem_sliceX.mpr hxX, hyC⟩).2 hxi; simp_all
      · have := hti.1 hyD; simp_all
  · by_cases hij : j = i
    · subst hij; exfalso; have := (y j).isLt; simp [hxi] at hy'j; omega
    · have hyi : y i = 1 := by rcases hfD.1 with ⟨h1, _⟩ | ⟨_, _⟩ <;> simp_all
      have hti := hyt i (Ne.symm hij)
      have hyj : y j = 2 := by
        rcases hxX j with h1 | h2
        · rcases fin3_cases (y j) with h' | h' | h' <;> simp_all
        · exfalso; have := (y j).isLt; simp [h2] at hy'j; omega
      have hyD : y ∈ topTwoThreeSlice k j := by
        rcases hy with hyC | hyD
        · exact absurd ((mem_coordSliceSingleVal.mp hyC).symm.trans hyj) (by decide)
        · exact hyD
      have := hti.1 hyD; simp_all

/-- Every graph in `familyQ k` is $k$-minimal. -/
theorem isCMinimal_of_mem_familyQ {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    (hmem : H₂ ∈ familyQ k) : IsCMinimal H₂ := by
  obtain ⟨E, hE, hH₂⟩ := (inFamilyQ_iff k H₂).mp (mem_familyQ_iff.mp hmem)
  have hedge := edgeSet_of_inFamilyQ hE hH₂
  have hmemC : circGraph (⊥ : SimpleGraph (Fin k)) H₂ ∈ familyC k := by
    rw [circGraph_bot_mem_familyC_iff]
    refine ⟨fun e he ↦ ?_, fun i ↦ ⟨edgeSubsetM_subset_bipartiteC _ i, fun x hx ↦ ?_⟩,
      fun i ↦ ⟨edgeSubsetN_subset_bipartiteD _ i, fun x hx ↦ ?_⟩⟩
    · rw [hedge] at he; obtain ⟨i, x, hx, rfl⟩ := he
      exact Set.mem_iUnion.mpr ⟨i, edgeChoiceSet_subset_bipartiteC_union_bipartiteD i x (hE i x hx)⟩
    · have hc := hE i x (.inl hx)
      refine ⟨E i x, ⟨hedge ▸ ⟨i, x, .inl hx, rfl⟩, edgeChoiceSet_subset_bipartiteC hx hc⟩, ?_⟩
      obtain ⟨_, x', heq, _⟩ := mem_edgeChoiceSet.mp hc; exact heq ▸ Sym2.mem_mk_left x x'
    · have hd := hE i x (.inr hx)
      refine ⟨E i x, ⟨hedge ▸ ⟨i, x, .inr hx, rfl⟩, edgeChoiceSet_subset_bipartiteD hx hd⟩, ?_⟩
      obtain ⟨_, x', heq, _⟩ := mem_edgeChoiceSet.mp hd; exact heq ▸ Sym2.mem_mk_left x x'
  rw [isCMinimal_iff_edgeCovering]
  refine ⟨hmemC, fun e he ↦ ?_⟩
  have he' := he; rw [hedge] at he'
  obtain ⟨i, x, hx, rfl⟩ := he'
  rcases hx with hxC | hxD
  · refine ⟨i, .inl fun hcov ↦ ?_⟩
    obtain ⟨f, ⟨hfM, hfne⟩, hxf⟩ := hcov.exists_mem hxC
    exact hfne (edge_eq_of_mem_edgeSubsetM_of_inFamilyQ hE hedge hxC hfM hxf)
  · refine ⟨i, .inr fun hcov ↦ ?_⟩
    obtain ⟨f, ⟨hfN, hfne⟩, hxf⟩ := hcov.exists_mem hxD
    exact hfne (edge_eq_of_mem_edgeSubsetN_of_inFamilyQ hE hedge hxD hfN hxf)

/-- Every graph in `familyQ k` has `k * (3 ^ (k - 1) + 2 ^ (k - 1))` edges. -/
theorem card_edgeFinset_of_mem_familyQ {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    [Fintype H₂.edgeSet] (hmem : H₂ ∈ familyQ k) :
    #H₂.edgeFinset = k * (3 ^ (k - 1) + 2 ^ (k - 1)) := by
  classical
  obtain ⟨E, hE, hH₂⟩ := (inFamilyQ_iff k H₂).mp (mem_familyQ_iff.mp hmem)
  have hfin : H₂.edgeFinset = (slicePairsFinset k).image fun p ↦ E p.1 p.2 :=
    Finset.coe_injective (by
      rw [coe_edgeFinset, edgeSet_of_inFamilyQ hE hH₂, coe_image_slicePairsFinset])
  rw [hfin, Finset.card_image_of_injOn (injOn_slicePairsFinset E hE), card_slicePairsFinset]

end FamilyQ

/-! ### 3. The Extremal Graph $\mathbb{Q}_k$ -/

section GraphQ

/-- The upper-bound extremal graph $\mathbb{Q}_k$ obtained from `boxPower k (pathGraph 3)` by
deleting edges `{x, x'}` with `(x i = 1 ∧ x' i = 2) ∨ (x i = 2 ∧ x' i = 1)` and `x j = 0 ∧ x' j = 0`
for some `i, j : Fin k`. -/
def graphQ (k : ℕ) : SimpleGraph (Fin k → Fin 3) where
  Adj x x' := (boxPower k (pathGraph 3)).Adj x x' ∧
    ¬ ∃ i j : Fin k, ((x i = 1 ∧ x' i = 2) ∨ (x i = 2 ∧ x' i = 1)) ∧ x j = 0 ∧ x' j = 0
  symm := ⟨fun _ _ ⟨hadj, hforb⟩ ↦ ⟨hadj.symm, fun ⟨i, j, hi, hj⟩ ↦
    hforb ⟨i, j, hi.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩), hj.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (boxPower k (pathGraph 3)).loopless.irrefl _ hadj⟩

theorem graphQ_def (k : ℕ) :
    graphQ k =
      { Adj := fun x x' ↦ (boxPower k (pathGraph 3)).Adj x x' ∧
          ¬ ∃ i j : Fin k, ((x i = 1 ∧ x' i = 2) ∨ (x i = 2 ∧ x' i = 1)) ∧ x j = 0 ∧ x' j = 0
        symm := ⟨fun _ _ ⟨hadj, hforb⟩ ↦ ⟨hadj.symm, fun ⟨i, j, hi, hj⟩ ↦
          hforb ⟨i, j, hi.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩), hj.symm⟩⟩⟩
        loopless := ⟨fun _ ⟨hadj, _⟩ ↦ (boxPower k (pathGraph 3)).loopless.irrefl _ hadj⟩ } := by
  rw [graphQ]

/-- Box-power characterization of adjacency in `graphQ k`. -/
theorem graphQ_adj_boxPower {k : ℕ} {x x' : Fin k → Fin 3} :
    (graphQ k).Adj x x' ↔
      (boxPower k (pathGraph 3)).Adj x x' ∧
        ¬ ∃ i j : Fin k, ((x i = 1 ∧ x' i = 2) ∨ (x i = 2 ∧ x' i = 1)) ∧ x j = 0 ∧ x' j = 0 := by
  rw [graphQ_def]

@[simp, grind =] theorem graphQ_adj {k : ℕ} {x x' : Fin k → Fin 3} :
    (graphQ k).Adj x x' ↔
      (∃ i : Fin k, (pathGraph 3).Adj (x i) (x' i) ∧ ∀ j : Fin k, j ≠ i → x j = x' j) ∧
        ∀ i j : Fin k, x j = 0 → x' j = 0 → (x i = 1 → x' i ≠ 2) ∧ (x i = 2 → x' i ≠ 1) := by
  rw [graphQ_adj_boxPower, boxPower_adj]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i j hj0 hj0' ↦
    ⟨fun hi h2' ↦ h2 ⟨i, j, .inl ⟨hi, h2'⟩, hj0, hj0'⟩,
     fun hi h1' ↦ h2 ⟨i, j, .inr ⟨hi, h1'⟩, hj0, hj0'⟩⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨i, j, h⟩ ↦ ?_⟩⟩
  rcases h.1 with ⟨h1', h2'⟩ | ⟨h2', h1'⟩
  · exact (h2 i j h.2.1 h.2.2).1 h1' h2'
  · exact (h2 i j h.2.1 h.2.2).2 h2' h1'

/-- Decidable adjacency instance for `graphQ`. -/
instance instDecidableRelGraphQAdj (k : ℕ) : DecidableRel (graphQ k).Adj := fun _ _ ↦
  decidable_of_iff' _ graphQ_adj_boxPower

/-- `graphQ k` belongs to `familyQ k` for every `k : ℕ`. -/
theorem graphQ_mem_familyQ (k : ℕ) : graphQ k ∈ familyQ k := by
  rw [mem_familyQ_iff, inFamilyQ_iff]
  let E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3) := fun i x ↦
    s(x, Function.update x i ⟨(x i).val - 1, by omega⟩)
  have hE : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i →
      E i x ∈ edgeChoiceSet i x := fun i x hx ↦ by
    have hpos : 0 < (x i).val := by
      rcases hx with hxC | hxD
      · simp [mem_coordSliceSingleVal.mp hxC]
      · simp [(mem_topTwoThreeSlice.mp hxD).2]
    refine mem_edgeChoiceSet.mpr ⟨hx, _, rfl, ?_, fun t hti ↦ ?_⟩
    · simp; omega
    · have htx : Function.update x i ⟨(x i).val - 1, by omega⟩ t = x t := by simp [hti]
      refine ⟨fun _ ↦ htx, fun _ ↦ ⟨fun h ↦ .inl (htx.trans h), fun h ↦ htx.trans h⟩,
        fun _ ↦ ⟨fun h ↦ htx.trans h, fun h ↦ htx ▸ h⟩⟩
  refine ⟨E, hE, ?_⟩
  have hdisj : Disjoint {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x} Sym2.diagSet :=
    Set.disjoint_left.mpr fun _ ⟨i, x, hx, he⟩ hdiag ↦
      edgeChoiceSet_not_isDiag (he ▸ hE i x hx) hdiag
  apply edgeSet_inj.mp
  rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
  ext e
  induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, graphQ_adj_boxPower, boxPower_adj]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, hi_adj, hrest⟩, hforb⟩
      rw [pathGraph_adj] at hi_adj
      suffices ∀ u v : Fin k → Fin 3, (v i).val + 1 = (u i).val → (∀ t ≠ i, u t = v t) →
          (¬ ∃ p q : Fin k, ((u p = 1 ∧ v p = 2) ∨ (u p = 2 ∧ v p = 1)) ∧
            u q = 0 ∧ v q = 0) →
          u ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ s(u, v) = E i u by
        rcases hi_adj with hlt | hgt
        · obtain ⟨hb, heq⟩ := this b a hlt (fun t ht ↦ (hrest t ht).symm)
            fun ⟨p, q, hp, hq1, hq2⟩ ↦ hforb ⟨p, q, hp.elim (fun h ↦ .inr ⟨h.2, h.1⟩)
              (fun h ↦ .inl ⟨h.2, h.1⟩), hq2, hq1⟩
          exact ⟨i, b, hb, Sym2.eq_swap.trans heq⟩
        · obtain ⟨ha, heq⟩ := this a b hgt hrest hforb
          exact ⟨i, a, ha, heq⟩
      intro u v hvu hrest' hforb'
      have hv_eq : v = Function.update u i ⟨(u i).val - 1, by omega⟩ := funext fun t ↦ by
        by_cases hti : t = i
        · subst hti; apply Fin.ext; simp only [Function.update_self]; omega
        · simp [hti, (hrest' t hti).symm]
      refine ⟨?_, by simp [E, hv_eq]⟩
      rcases fin3_cases (u i) with h0 | h1 | h2
      · simp [h0] at hvu
      · exact Or.inl (mem_coordSliceSingleVal.mpr h1)
      · refine Or.inr (mem_topTwoThreeSlice.mpr ⟨fun t ↦ ?_, h2⟩)
        by_contra hnot
        have hut0 : u t = 0 := by rcases fin3_cases (u t) with h | h | h <;> simp_all
        have hti : t ≠ i := fun h ↦ by simp [h, h2] at hut0
        have hvt0 : v t = 0 := (hrest' t hti).symm.trans hut0
        have hvi1 : v i = 1 := by rcases fin3_cases (v i) with h | h | h <;> simp_all
        exact hforb' ⟨i, t, .inr ⟨h2, hvi1⟩, hut0, hvt0⟩
    · rintro ⟨i, x, hx, heq⟩
      let y : Fin k → Fin 3 := Function.update x i ⟨(x i).val - 1, by omega⟩
      have hadj : (boxPower k (pathGraph 3)).Adj x y ∧
          ¬ ∃ p q : Fin k, ((x p = 1 ∧ y p = 2) ∨ (x p = 2 ∧ y p = 1)) ∧ x q = 0 ∧ y q = 0 := by
        have hpos : 0 < (x i).val := by
          rcases hx with hxC | hxD
          · simp [mem_coordSliceSingleVal.mp hxC]
          · simp [(mem_topTwoThreeSlice.mp hxD).2]
        refine ⟨boxPower_adj.mpr ⟨i, pathGraph_adj.mpr (.inr (by simp [y]; omega)),
          fun j hj ↦ by simp [y, hj]⟩, ?_⟩
        rintro ⟨p, q, hp, hq0, _⟩
        by_cases hpi : p = i
        · subst hpi
          rcases hp with ⟨h1, h2⟩ | ⟨h2, _⟩
          · simp [y, h1] at h2
          · rcases hx with hxC | hxD
            · exact absurd ((mem_coordSliceSingleVal.mp hxC).symm.trans h2) (by decide)
            · rcases (mem_topTwoThreeSlice.mp hxD).1 q with hq1 | hq2 <;> simp_all
        · have hyp : y p = x p := by simp [y, hpi]
          rw [hyp] at hp
          rcases hp with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact absurd (h1.symm.trans h2) (by decide)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨boxPower_adj.mp hadj.1, hadj.2⟩
      · refine ⟨boxPower_adj.mp hadj.1.symm, fun ⟨p, q, hp, hq1, hq2⟩ ↦
          hadj.2 ⟨p, q, hp.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩), hq2, hq1⟩⟩

/-- `graphQ k` is $k$-minimal for every `k : ℕ`. -/
theorem isCMinimal_graphQ (k : ℕ) : IsCMinimal (graphQ k) :=
  isCMinimal_of_mem_familyQ (graphQ_mem_familyQ k)

/-- `circGraph ⊥ (graphQ k)` belongs to `familyC k` for every `k : ℕ`. -/
theorem graphQ_mem_familyC (k : ℕ) :
    circGraph (⊥ : SimpleGraph (Fin k)) (graphQ k) ∈ familyC k :=
  (isCMinimal_graphQ k).1

/-- Exact edge count of `graphQ k`: `k * (3 ^ (k - 1) + 2 ^ (k - 1))`. -/
theorem card_edgeFinset_graphQ (k : ℕ) [Fintype (graphQ k).edgeSet] :
    #(graphQ k).edgeFinset = k * (3 ^ (k - 1) + 2 ^ (k - 1)) :=
  card_edgeFinset_of_mem_familyQ (graphQ_mem_familyQ k)

end GraphQ

/-! ### 4. Upper-Bound Attainment Characterization -/

section UpperBoundCharacterization

private lemma exists_unique_of_card_ess_eq {V : Type*}
    (B : SimpleGraph V) (S : Finset V) (Ef Eess : Finset (Sym2 V))
    (hcov : IsEdgeCovering B (S : Set V) Ef) (hsub : Eess ⊆ Ef)
    (hess : ∀ e ∈ Eess, ¬ IsEdgeCovering B (S : Set V) ((Ef : Set (Sym2 V)) \ {e})) :
    Eess.card ≤ S.card ∧
      (Eess.card = S.card → ∀ x ∈ S, ∃ e ∈ Eess, x ∈ e ∧ ∀ f ∈ Ef, x ∈ f → f = e) := by
  classical
  have hex : ∀ e ∈ Eess, ∃ x ∈ S, x ∈ e ∧ ∀ f ∈ (Ef : Set (Sym2 V)) \ {e}, x ∉ f := fun e he ↦ by
    have hnot := hess e he
    rw [isEdgeCovering_iff, not_and_or] at hnot
    rcases hnot with hbad | hnot
    · exact absurd (Set.sdiff_subset.trans hcov.subset_edgeSet) hbad
    · push Not at hnot
      obtain ⟨x, hxS, hxnot⟩ := hnot
      obtain ⟨g, hgE, hxg⟩ := hcov.exists_mem (Finset.mem_coe.mpr hxS)
      exact ⟨x, hxS, (by by_contra hne; exact hxnot g ⟨hgE, hne⟩ hxg : g = e) ▸ hxg, hxnot⟩
  let ψ : Eess → S := fun e ↦
    ⟨Classical.choose (hex e.1 e.2), (Classical.choose_spec (hex e.1 e.2)).1⟩
  have hψ_inj : Function.Injective ψ := fun e₁ e₂ heq ↦ by
    have hs₁ := Classical.choose_spec (hex e₁.1 e₁.2)
    have hs₂ := Classical.choose_spec (hex e₂.1 e₂.2)
    by_contra hne
    have hveq : (ψ e₁).1 = (ψ e₂).1 := congrArg Subtype.val heq
    dsimp [ψ] at hveq
    exact hs₁.2.2 e₂ ⟨Finset.mem_coe.mpr (hsub e₂.2), fun h ↦ hne (Subtype.ext h.symm)⟩
      (hveq ▸ hs₂.2.1)
  refine ⟨by simpa using Fintype.card_le_of_injective ψ hψ_inj, fun hcard x hxS ↦ ?_⟩
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [hcard]⟩
  obtain ⟨⟨e, he⟩, hψe⟩ := hbij.2 ⟨x, hxS⟩
  have hs := Classical.choose_spec (hex e he)
  have hxv : x = Classical.choose (hex e he) := (congrArg Subtype.val hψe).symm
  refine ⟨e, he, hxv ▸ hs.2.1, fun f hfEf hxf ↦ ?_⟩
  by_contra hne
  exact hs.2.2 f ⟨Finset.mem_coe.mpr hfEf, hne⟩ (hxv ▸ hxf)

private lemma exists_other_coord_of_not_mem_edgeChoiceSet {k : ℕ} {i : Fin k}
    {x x' : Fin k → Fin 3} (hx : x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i)
    (hxi' : (x' i).val + 1 = (x i).val)
    (hdiff : ∀ t : Fin k, Int.natAbs ((x t : ℤ) - (x' t : ℤ)) ≤ 1)
    (hnot : s(x, x') ∉ edgeChoiceSet i x) :
    ∃ t ≠ i, ∃ z ∈ s(x, x'),
      (z ∈ coordSliceSingleVal t 1 ∧ s(x, x') ∈ (bipartiteC k t).edgeSet) ∨
      (z ∈ topTwoThreeSlice k t ∧ s(x, x') ∈ (bipartiteD k t).edgeSet) := by
  by_contra hnone; push Not at hnone
  apply hnot
  refine mem_edgeChoiceSet.mpr ⟨hx, x', rfl, hxi', fun t hti ↦ ?_⟩
  have hrest (u : Fin k) (_ : u ≠ t) : Int.natAbs ((x u : ℤ) - (x' u : ℤ)) ≤ 1 := hdiff u
  have hdt := hdiff t
  have hnoC := fun z hz hzs hC ↦ (hnone t hti z hzs).1 hz hC
  have hnoD := fun z hz hzs hD ↦ (hnone t hti z hzs).2 hz hD
  refine ⟨fun hxD ↦ by_contra fun hne_t ↦ ?_,
    fun ⟨hxX, _⟩ ↦ ⟨fun ht1 ↦ by_contra fun hnot' ↦ ?_, fun ht2 ↦ by_contra fun hnot' ↦ ?_⟩,
    fun _ ↦ ⟨fun ht0 ↦ by_contra fun hnot' ↦ ?_, fun ht12 ↦ by_contra fun hnot' ↦ ?_⟩⟩
  · have hxX := (mem_topTwoThreeSlice.mp hxD).1
    rcases hxX t with ht1 | ht2
    · rcases fin3_cases (x' t) with h0 | h1 | h2'
      · exact hnoC x (mem_coordSliceSingleVal.mpr ht1) (Sym2.mem_mk_left x x')
          ((mem_edgeSet _).mpr (bipartiteC_adj.mpr ⟨.inr ⟨h0, ht1⟩, hrest⟩))
      · exact hne_t (h1.trans ht1.symm)
      · by_cases hx'X : x' ∈ sliceX k
        · exact hnoD x' (mem_topTwoThreeSlice.mpr ⟨mem_sliceX.mp hx'X, h2'⟩)
            (Sym2.mem_mk_right x x') ((mem_edgeSet _).mpr
              (bipartiteD_adj.mpr ⟨.inl ⟨ht1, h2'⟩, hrest⟩))
        · rw [mem_sliceX] at hx'X; push Not at hx'X
          obtain ⟨u, hu⟩ := hx'X
          have hx'u : x' u = 0 := by
            rcases fin3_cases (x' u) with h | h | h
            exacts [h, absurd h hu.1, absurd h hu.2]
          have hui : u ≠ i := fun h ↦ by
            have hxi : x i = 2 := (mem_topTwoThreeSlice.mp hxD).2
            have hx'i : x' i = 1 := (fin3_succ_pair hxi').elim (fun h ↦
              absurd (h.2.symm.trans hxi) (by decide)) (·.1)
            exact absurd ((h ▸ hx'u).symm.trans hx'i) (by decide)
          have hxu : x u = 1 := by
            rcases hxX u with h | h
            · exact h
            · have := hdiff u; rw [h, hx'u] at this; contradiction
          exact (hnone u hui x (Sym2.mem_mk_left x x')).1 (mem_coordSliceSingleVal.mpr hxu)
            ((mem_edgeSet _).mpr (bipartiteC_adj.mpr ⟨.inr ⟨hx'u, hxu⟩, fun v _ ↦ hdiff v⟩))
    · have hx't : x' t = 1 := fin3_of_natAbs_two ht2 hdt fun h ↦ hne_t (h.trans ht2.symm)
      exact hnoD x (mem_topTwoThreeSlice.mpr ⟨hxX, ht2⟩) (Sym2.mem_mk_left x x')
        ((mem_edgeSet _).mpr (bipartiteD_adj.mpr ⟨.inr ⟨hx't, ht2⟩, hrest⟩))
  · have hx't : x' t = 0 := by
      rcases fin3_cases (x' t) with h0 | h1 | h2'
      exacts [h0, absurd (.inl h1) hnot', absurd (.inr h2') hnot']
    exact hnoC x (mem_coordSliceSingleVal.mpr ht1) (Sym2.mem_mk_left x x')
      ((mem_edgeSet _).mpr (bipartiteC_adj.mpr ⟨.inr ⟨hx't, ht1⟩, hrest⟩))
  · have hx't : x' t = 1 := fin3_of_natAbs_two ht2 hdt hnot'
    exact hnoD x (mem_topTwoThreeSlice.mpr ⟨mem_sliceX.mp hxX, ht2⟩) (Sym2.mem_mk_left x x')
      ((mem_edgeSet _).mpr (bipartiteD_adj.mpr ⟨.inr ⟨hx't, ht2⟩, hrest⟩))
  · have hx't : x' t = 1 := fin3_of_natAbs_zero ht0 hdt hnot'
    exact hnoC x' (mem_coordSliceSingleVal.mpr hx't) (Sym2.mem_mk_right x x')
      ((mem_edgeSet _).mpr (bipartiteC_adj.mpr ⟨.inl ⟨ht0, hx't⟩, hrest⟩))
  · have hx't : x' t = 0 := by
      rcases fin3_cases (x' t) with h0 | h1 | h2'
      exacts [h0, absurd (.inl h1) hnot', absurd (.inr h2') hnot']
    have hxt1 : x t = 1 := fin3_of_natAbs_zero_left hx't ht12 hdt
    exact hnoC x (mem_coordSliceSingleVal.mpr hxt1) (Sym2.mem_mk_left x x')
      ((mem_edgeSet _).mpr (bipartiteC_adj.mpr ⟨.inr ⟨hx't, hxt1⟩, hrest⟩))

/-- Upper-bound attainment characterization: for a $k$-minimal graph `H₂`,
`#H₂.edgeFinset = k * (3 ^ (k - 1) + 2 ^ (k - 1))` if and only if `H₂ ∈ familyQ k`. -/
theorem isCMinimal_card_edgeFinset_eq_upper_iff {k : ℕ}
    {H₂ : SimpleGraph (Fin k → Fin 3)} [Fintype H₂.edgeSet] (hmin : IsCMinimal H₂) :
    #H₂.edgeFinset = k * (3 ^ (k - 1) + 2 ^ (k - 1)) ↔ H₂ ∈ familyQ k := by
  refine ⟨fun hcard ↦ ?_, card_edgeFinset_of_mem_familyQ⟩
  classical
  have hcov := (circGraph_bot_mem_familyC_iff H₂).mp hmin.1
  let essM (i : Fin k) := (edgeFinsetM H₂ i).filter fun e ↦
    ¬ IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (edgeSubsetM H₂ i \ {e})
  let essN (i : Fin k) := (edgeFinsetN H₂ i).filter fun e ↦
    ¬ IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (edgeSubsetN H₂ i \ {e})
  have hbi : H₂.edgeFinset = Finset.univ.biUnion fun i ↦ essM i ∪ essN i := by
    have hm := (isCMinimal_iff_edgeCovering.mp hmin).2
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, essM, essN,
      Finset.mem_filter, mem_edgeFinsetM, mem_edgeFinsetN, mem_edgeFinset]
    refine ⟨fun he ↦ ?_, fun ⟨i, h⟩ ↦ h.elim (fun hM ↦ edgeSubsetM_subset_edgeSet H₂ i hM.1)
      (fun hN ↦ edgeSubsetN_subset_edgeSet H₂ i hN.1)⟩
    obtain ⟨i, hi | hi⟩ := hm e he <;> [refine ⟨i, .inl ⟨?_, hi⟩⟩; refine ⟨i, .inr ⟨?_, hi⟩⟩] <;>
      by_contra h <;> rw [Set.sdiff_singleton_eq_self h] at hi <;>
      [exact hi (hcov.2.1 i); exact hi (hcov.2.2 i)]
  have hM_spec (i : Fin k) := exists_unique_of_card_ess_eq (bipartiteC k i)
    (coordSliceSingleVal i (1 : Fin 3)).toFinset (edgeFinsetM H₂ i) (essM i)
    (by simpa using hcov.2.1 i) (Finset.filter_subset _ _)
    fun _ h ↦ by simpa using (Finset.mem_filter.mp h).2
  have hN_spec (i : Fin k) := exists_unique_of_card_ess_eq (bipartiteD k i)
    (topTwoThreeSlice k i).toFinset (edgeFinsetN H₂ i) (essN i)
    (by simpa using hcov.2.2 i) (Finset.filter_subset _ _)
    fun _ h ↦ by simpa using (Finset.mem_filter.mp h).2
  have hSM_card (i : Fin k) : (coordSliceSingleVal i (1 : Fin 3)).toFinset.card = 3 ^ (k - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_coordSliceSingleVal]
  have hSN_card (i : Fin k) : (topTwoThreeSlice k i).toFinset.card = 2 ^ (k - 1) := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset, ncard_topTwoThreeSlice]
  have hM_le (i : Fin k) : (essM i).card ≤ 3 ^ (k - 1) := hSM_card i ▸ (hM_spec i).1
  have hN_le (i : Fin k) : (essN i).card ≤ 2 ^ (k - 1) := hSN_card i ▸ (hN_spec i).1
  have hle1 : (Finset.univ.biUnion fun i ↦ essM i ∪ essN i).card ≤
      ∑ i : Fin k, (essM i ∪ essN i).card := Finset.card_biUnion_le
  have hle2 : ∑ i : Fin k, (essM i ∪ essN i).card ≤
      ∑ i : Fin k, ((essM i).card + (essN i).card) :=
    Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _
  have hle3 : ∑ i : Fin k, ((essM i).card + (essN i).card) ≤
      k * (3 ^ (k - 1) + 2 ^ (k - 1)) :=
    (Finset.sum_le_sum fun i _ ↦ Nat.add_le_add (hM_le i) (hN_le i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  rw [hbi] at hcard
  have heq_bi : (Finset.univ.biUnion fun i ↦ essM i ∪ essN i).card =
      ∑ i : Fin k, (essM i ∪ essN i).card := by omega
  have heq_sum3 : ∑ i : Fin k, ((essM i).card + (essN i).card) =
      ∑ _ : Fin k, (3 ^ (k - 1) + 2 ^ (k - 1)) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (by omega : ∑ i : Fin k, ((essM i).card + (essN i).card) =
        k * (3 ^ (k - 1) + 2 ^ (k - 1)))
  have hdisj_idx := pairwiseDisjoint_of_card_biUnion_eq_sum Finset.univ
    (fun i ↦ essM i ∪ essN i) heq_bi
  have hcard_eq : ∀ i : Fin k, (essM i).card = 3 ^ (k - 1) ∧ (essN i).card = 2 ^ (k - 1) :=
    fun i ↦ by
      have hi := eq_of_sum_eq_of_le (fun j _ ↦ Nat.add_le_add (hM_le j) (hN_le j)) heq_sum3 i
        (Finset.mem_univ i)
      have := hM_le i; have := hN_le i; omega
  have huniqM (i : Fin k) {x : Fin k → Fin 3} (hx : x ∈ coordSliceSingleVal i 1) :
      ∃ e ∈ essM i, x ∈ e ∧ ∀ f ∈ edgeSubsetM H₂ i, x ∈ f → f = e := by
    obtain ⟨e, he, hxe, huniq⟩ := (hM_spec i).2 ((hcard_eq i).1.trans (hSM_card i).symm) x
      (Set.mem_toFinset.mpr hx)
    exact ⟨e, he, hxe, fun f hf hxf ↦ huniq f (mem_edgeFinsetM.mpr hf) hxf⟩
  have huniqN (i : Fin k) {x : Fin k → Fin 3} (hx : x ∈ topTwoThreeSlice k i) :
      ∃ e ∈ essN i, x ∈ e ∧ ∀ f ∈ edgeSubsetN H₂ i, x ∈ f → f = e := by
    obtain ⟨e, he, hxe, huniq⟩ := (hN_spec i).2 ((hcard_eq i).2.trans (hSN_card i).symm) x
      (Set.mem_toFinset.mpr hx)
    exact ⟨e, he, hxe, fun f hf hxf ↦ huniq f (mem_edgeFinsetN.mpr hf) hxf⟩
  let E : Fin k → (Fin k → Fin 3) → Sym2 (Fin k → Fin 3) := fun i x ↦
    if hxC : x ∈ coordSliceSingleVal i 1 then Classical.choose (huniqM i hxC)
    else if hxD : x ∈ topTwoThreeSlice k i then Classical.choose (huniqN i hxD)
    else s(x, x)
  have hE_M : ∀ (i : Fin k) {x : Fin k → Fin 3} (hx : x ∈ coordSliceSingleVal i 1),
      E i x ∈ essM i ∧ x ∈ E i x ∧ ∀ f ∈ edgeSubsetM H₂ i, x ∈ f → f = E i x := fun i x hx ↦ by
    dsimp only [E]; split_ifs; exact Classical.choose_spec (huniqM i hx)
  have hE_N : ∀ (i : Fin k) {x : Fin k → Fin 3} (hx : x ∈ topTwoThreeSlice k i),
      E i x ∈ essN i ∧ x ∈ E i x ∧ ∀ f ∈ edgeSubsetN H₂ i, x ∈ f → f = E i x := fun i x hx ↦ by
    dsimp only [E]; split_ifs with hxC
    · exact absurd ((mem_coordSliceSingleVal.mp hxC).symm.trans (mem_topTwoThreeSlice.mp hx).2)
        (by decide)
    · exact Classical.choose_spec (huniqN i hx)
  have hE_mem : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i →
      E i x ∈ essM i ∪ essN i ∧ x ∈ E i x := fun i x hx ↦ by
    rcases hx with hxC | hxD
    · obtain ⟨h1, h2, _⟩ := hE_M i hxC; exact ⟨Finset.mem_union.mpr (.inl h1), h2⟩
    · obtain ⟨h1, h2, _⟩ := hE_N i hxD; exact ⟨Finset.mem_union.mpr (.inr h1), h2⟩
  have hE_choice : ∀ i x, x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i →
      E i x ∈ edgeChoiceSet i x := fun i x hx ↦ by
    by_contra hnot
    obtain ⟨hmem, hxE⟩ := hE_mem i x hx
    obtain ⟨x', heq⟩ := sym2_eq_of_mem hxE
    have hE_edge : s(x, x') ∈ H₂.edgeSet := heq ▸ mem_edgeFinset.mp (hbi ▸ Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, hmem⟩)
    have hdiff : (x' i).val + 1 = (x i).val ∧
        ∀ t : Fin k, Int.natAbs ((x t : ℤ) - (x' t : ℤ)) ≤ 1 := by
      rcases hx with hxC | hxD
      · have hC : s(x, x') ∈ (bipartiteC k i).edgeSet := heq ▸ edgeSubsetM_subset_bipartiteC H₂ i
          (mem_edgeFinsetM.mp (Finset.mem_filter.mp (hE_M i hxC).1).1)
        rw [mem_edgeSet, bipartiteC_adj] at hC
        have hxi : x i = 1 := mem_coordSliceSingleVal.mp hxC
        have hx'i : x' i = 0 :=
          hC.1.elim (fun h ↦ absurd (hxi.symm.trans h.1) (by decide)) (·.1)
        exact ⟨by simp [hxi, hx'i], fun t ↦ bipartiteC_adj_natAbs_le hC t⟩
      · have hD : s(x, x') ∈ (bipartiteD k i).edgeSet := heq ▸ edgeSubsetN_subset_bipartiteD H₂ i
          (mem_edgeFinsetN.mp (Finset.mem_filter.mp (hE_N i hxD).1).1)
        rw [mem_edgeSet, bipartiteD_adj] at hD
        have hxi : x i = 2 := (mem_topTwoThreeSlice.mp hxD).2
        have hx'i : x' i = 1 :=
          hD.1.elim (fun h ↦ absurd (hxi.symm.trans h.1) (by decide)) (·.1)
        exact ⟨by simp [hxi, hx'i], fun t ↦ bipartiteD_adj_natAbs_le hD t⟩
    obtain ⟨t, hti, z, hzs, hCD⟩ :=
      exists_other_coord_of_not_mem_edgeChoiceSet hx hdiff.1 hdiff.2 (heq ▸ hnot)
    have ht_ess : s(x, x') ∈ essM t ∪ essN t := by
      rcases hCD with ⟨hz, hC⟩ | ⟨hz, hD⟩
      · rw [(hE_M t hz).2.2 s(x, x') ⟨hE_edge, hC⟩ hzs]
        exact Finset.mem_union.mpr (.inl (hE_M t hz).1)
      · rw [(hE_N t hz).2.2 s(x, x') ⟨hE_edge, hD⟩ hzs]
        exact Finset.mem_union.mpr (.inr (hE_N t hz).1)
    exact Finset.disjoint_left.mp (hdisj_idx (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ t)) hti.symm) (heq ▸ hmem) ht_ess
  rw [mem_familyQ_iff, inFamilyQ_iff]
  refine ⟨E, hE_choice, ?_⟩
  let F_E : Finset (Sym2 (Fin k → Fin 3)) := (slicePairsFinset k).image fun p ↦ E p.1 p.2
  have hFE_sub : F_E ⊆ H₂.edgeFinset := fun e he ↦ by
    obtain ⟨⟨i, x⟩, hp, rfl⟩ := Finset.mem_image.mp he
    rw [mem_slicePairsFinset] at hp
    exact hbi ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hE_mem i x hp).1⟩
  have hFE_eq : F_E = H₂.edgeFinset :=
    Finset.eq_of_subset_of_card_le hFE_sub
      (by rw [Finset.card_image_of_injOn (injOn_slicePairsFinset E hE_choice),
        card_slicePairsFinset, hbi]; exact hcard.le)
  apply edgeSet_inj.mp
  have hdisj_diag : Disjoint {e | ∃ (i : Fin k) (x : Fin k → Fin 3),
      x ∈ coordSliceSingleVal i 1 ∪ topTwoThreeSlice k i ∧ e = E i x} Sym2.diagSet :=
    Set.disjoint_left.mpr fun _ ⟨i, x, hx, he⟩ hdiag ↦
      edgeChoiceSet_not_isDiag (he ▸ hE_choice i x hx) hdiag
  rw [edgeSet_fromEdgeSet, hdisj_diag.sdiff_eq_left, ← coe_edgeFinset, ← hFE_eq,
    coe_image_slicePairsFinset]

end UpperBoundCharacterization

end Papers.arxiv_2101_02838
