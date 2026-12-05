module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.CycleQuotient
public import Papers.arxiv_2108_01443.InertiaPrelims

import Mathlib.Tactic.Linarith

/-!
# Main Inertia Bounds, Component Decomposition, Deletion, and Unicyclic Forcing

This module proves Theorem 3.1 and Lemmas 3.3–3.6 (`\label{le:3.3}`–
`\label{le:3.6}`), together with global cycle-type forcing for `p`- and `n`-optimal unit gain
graphs, from Section 3 of Lu and Wu (*Inertia indices of a complex unit gain graph in terms of
matching number*, `arXiv:2108.01443v1`), all inside `Papers.arxiv_2108_01443`.

## Main declarations

1. **Main inertia bounds (`th:3.1`)**:
   `theorem_3_1_a`, `theorem_3_1_b`, `theorem_3_1` (generalized to arbitrary finite unit gain
   graphs without requiring connectedness).
2. **Connected-component optimality decomposition (`le:3.3`)**:
   `lemma_3_3_a`, `lemma_3_3_b`, `lemma_3_3`, `lemma_3_3_n_a`, `lemma_3_3_n_b`, `lemma_3_3_n`.
3. **Vertex deletion on cycle vertices and pendant pruning (`le:3.4`, `le:3.5`)**:
   `lemma_3_4_a`, `lemma_3_4_b`, `pairwiseDisjointCycles_of_isPLowerOptimal`,
   `pairwiseDisjointCycles_of_isPUpperOptimal`, `lemma_3_4_c`, `lemma_3_4_n_a`, `lemma_3_4_n_b`,
   `lemma_3_4_n_c`, `lemma_3_5`, `lemma_3_5_n`.
4. **Unicyclic and global cycle-type forcing (`le:3.6`)**:
   `one_le_cyclomaticNumber_of_not_isAcyclic`,
   `subsingleton_simpleCycle_of_cyclomaticNumber_eq_one`, `lemma_3_6`, `lemma_3_6_of_isUnicyclic`,
   `lemma_3_6_n`, `cycleType_eq_typeA_of_isPLowerOptimal`,
   `cycleType_eq_typeC_of_isPUpperOptimal`, `cycleType_eq_typeA_of_isNLowerOptimal`,
   `cycleType_eq_typeD_of_isNUpperOptimal`.

## Source correspondence

Corresponds to Section 3 (`main.tex:190-309`) of `main.tex`:
* `\label{th:3.1}` (`main.tex:190-229`): `theorem_3_1_a`, `theorem_3_1_b`, `theorem_3_1`.
* `\label{le:3.3}` (`main.tex:233-259`): `lemma_3_3_a`, `lemma_3_3_b`, `lemma_3_3`.
* `\label{le:3.4}` (`main.tex:261-278`): `lemma_3_4_a`, `lemma_3_4_b`, `lemma_3_4_c`.
* `\label{le:3.5}` (`main.tex:281-292`): `lemma_3_5`.
* `\label{le:3.6}` (`main.tex:295-308`): `lemma_3_6`, `lemma_3_6_of_isUnicyclic`.

## Formalization notes

Lemma 3.4(c) relies on the repaired theta-branch lemma
`exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint` rather than the
refuted Lemma 2.6(c); Lemma 3.5 obtains `y ∉ O(G)` via Lemma 3.4(c) before applying Lemma 2.6(a).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Main Inertia Bounds (`th:3.1`) -/

section MainBoundsThm31

private lemma theorem_3_1_a_aux : ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain), G.cyclomaticNumber ≤ n →
    (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤ (posInertiaIndex φ : ℤ) ∧
      (posInertiaIndex φ : ℤ) ≤ (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ φ hle
    have hc0 : G.cyclomaticNumber = 0 := Nat.le_zero.mp hle
    have hacyc : G.IsAcyclic := G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hc0
    have h := lemma_2_10 hacyc φ
    rw [hc0, h.1]; simp
  | succ n ih =>
    intro V _ G _ φ hle
    by_cases hc0 : G.cyclomaticNumber = 0
    · have hacyc : G.IsAcyclic := G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hc0
      have h := lemma_2_10 hacyc φ
      rw [hc0, h.1]; simp
    · classical
      have hnot : ¬ G.IsAcyclic :=
        fun hacyc ↦ hc0 (G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc)
      simp only [IsAcyclic] at hnot; push Not at hnot
      obtain ⟨v, c, hc⟩ := hnot
      have hv : v ∈ cycleVertSet G :=
        mem_cycleVertSet_iff_exists_walk.mpr ⟨v, c, hc, Walk.start_mem_support _⟩
      have hcb := lemma_2_6_b G hv
      have hc_le : (G.induce ({v}ᶜ : Set V)).cyclomaticNumber ≤ n := by
        have heq := cyclomaticNumber_congr_decidable (G := G.induce ({v}ᶜ : Set V))
          inferInstance inferInstance
        have heqG := cyclomaticNumber_congr_decidable (G := G) inferInstance inferInstance
        omega
      have hih := ih (unitGainInduce φ ({v}ᶜ : Set V)) hc_le
      have hm := lemma_2_1 G v
      have hp := (lemma_2_12 φ v).1
      have hci := cyclomaticNumber_congr_decidable (G := G.induce ({v}ᶜ : Set V))
        inferInstance inferInstance
      have hciG := cyclomaticNumber_congr_decidable (G := G) inferInstance inferInstance
      omega

/-- **Theorem 3.1(a)**: for any finite complex unit gain graph `G^φ`
(generalizing Lu–Wu by not requiring `G.Connected`), `m(G) - c(G) ≤ p(G^φ) ≤ m(G) + c(G)`. -/
theorem theorem_3_1_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) :
    (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤ (posInertiaIndex φ : ℤ) ∧
      (posInertiaIndex φ : ℤ) ≤ (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) :=
  theorem_3_1_a_aux G.cyclomaticNumber φ le_rfl

/-- **Theorem 3.1(b)**: for any finite complex unit gain graph `G^φ`
(generalizing Lu–Wu by not requiring `G.Connected`), `m(G) - c(G) ≤ n(G^φ) ≤ m(G) + c(G)`. -/
theorem theorem_3_1_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) :
    (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤ (negInertiaIndex φ : ℤ) ∧
      (negInertiaIndex φ : ℤ) ≤ (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) := by
  simpa [posInertiaIndex_neg] using theorem_3_1_a (-φ)

/-- **Theorem 3.1**: combined positive and negative inertia bounds
`m(G) - c(G) ≤ p(G^φ), n(G^φ) ≤ m(G) + c(G)` for any finite complex unit gain graph. -/
theorem theorem_3_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) :
    ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤ (posInertiaIndex φ : ℤ) ∧
        (posInertiaIndex φ : ℤ) ≤ (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) ∧
      ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤ (negInertiaIndex φ : ℤ) ∧
        (negInertiaIndex φ : ℤ) ≤ (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) :=
  ⟨theorem_3_1_a φ, theorem_3_1_b φ⟩

end MainBoundsThm31

/-! ### 2. Connected-Component Decomposition of Optimality (`le:3.3`) -/

section ComponentOptimality

private def componentIsoInduce {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g G.induce c.supp where
  toFun v := ⟨v.1, (ConnectedComponent.mem_supp_iff c v.1).mp v.2⟩
  invFun v := ⟨v.1, (ConnectedComponent.mem_supp_iff c v.1).mpr v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {a b} ↦ (c.toSimpleGraph_adj a.2 b.2).symm

private lemma maxMatchingSize_sum_components_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    (G.maxMatchingSize : ℤ) =
      ∑ c : G.ConnectedComponent, ((G.induce c.supp).maxMatchingSize : ℤ) := by
  classical
  have _ : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite c
  have h := maxMatchingSize_eq_sum_connectedComponents G
  have hcongr : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.maxMatchingSize = (G.induce c.supp).maxMatchingSize :=
    fun c ↦ maxMatchingSize_congr (componentIsoInduce c)
  have heq : (G.maxMatchingSize : ℤ) =
      ↑(∑ c : G.ConnectedComponent, c.toSimpleGraph.maxMatchingSize) := by
    exact_mod_cast h
  rw [heq]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ congrArg Nat.cast ?_
  convert hcongr c

private lemma cyclomaticNumber_sum_components_induce {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    (G.cyclomaticNumber : ℤ) =
      ∑ c : G.ConnectedComponent, ((G.induce c.supp).cyclomaticNumber : ℤ) := by
  classical
  have _ : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite c
  have h := cyclomaticNumber_eq_sum_connectedComponents G
  have hcongr : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.cyclomaticNumber = (G.induce c.supp).cyclomaticNumber :=
    fun c ↦ (componentIsoInduce c).cyclomaticNumber_eq
  have hG : G.cyclomaticNumber =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.cyclomaticNumber := by
    convert h
  rw [hG]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ congrArg Nat.cast ?_
  convert hcongr c

/-- **Lemma 3.3(a)**: `G^φ` is `p`-lower optimal if and only if each
connected component `(G[c], φ|_c)` is `p`-lower optimal. -/
theorem lemma_3_3_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    IsPLowerOptimal φ ↔ ∀ c : G.ConnectedComponent, IsPLowerOptimal (unitGainInduce φ c.supp) := by
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hm_sum := maxMatchingSize_sum_components_induce G
  have hc_sum := cyclomaticNumber_sum_components_induce G
  have hp_sum : (posInertiaIndex φ : ℤ) =
      ∑ c : G.ConnectedComponent, (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) := by
    classical
    have h := posInertiaIndex_eq_sum_connectedComponents φ
    have hcongr : (posInertiaIndex φ : ℤ) =
        ∑ c : G.ConnectedComponent, (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) := by
      exact_mod_cast h
    convert hcongr
  have hle : ∀ c : G.ConnectedComponent,
      ((G.induce c.supp).maxMatchingSize : ℤ) - ((G.induce c.supp).cyclomaticNumber : ℤ) ≤
        (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) :=
    fun c ↦ (theorem_3_1_a (unitGainInduce φ c.supp)).1
  rw [isPLowerOptimal_def, hp_sum, hm_sum, hc_sum, ← Finset.sum_sub_distrib]
  simp_rw [isPLowerOptimal_def]
  exact ⟨fun hsum c ↦ ((Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hle d)).mp
      hsum.symm c (Finset.mem_univ c)).symm,
    fun h ↦ Finset.sum_congr rfl fun c _ ↦ h c⟩

/-- **Lemma 3.3(b)**: `G^φ` is `p`-upper optimal if and only if each
connected component `(G[c], φ|_c)` is `p`-upper optimal. -/
theorem lemma_3_3_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    IsPUpperOptimal φ ↔ ∀ c : G.ConnectedComponent, IsPUpperOptimal (unitGainInduce φ c.supp) := by
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hm_sum := maxMatchingSize_sum_components_induce G
  have hc_sum := cyclomaticNumber_sum_components_induce G
  have hp_sum : (posInertiaIndex φ : ℤ) =
      ∑ c : G.ConnectedComponent, (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) := by
    classical
    have h := posInertiaIndex_eq_sum_connectedComponents φ
    have hcongr : (posInertiaIndex φ : ℤ) =
        ∑ c : G.ConnectedComponent, (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) := by
      exact_mod_cast h
    convert hcongr
  have hle : ∀ c : G.ConnectedComponent,
      (posInertiaIndex (unitGainInduce φ c.supp) : ℤ) ≤
        ((G.induce c.supp).maxMatchingSize : ℤ) + ((G.induce c.supp).cyclomaticNumber : ℤ) :=
    fun c ↦ (theorem_3_1_a (unitGainInduce φ c.supp)).2
  rw [isPUpperOptimal_def, hp_sum, hm_sum, hc_sum, ← Finset.sum_add_distrib]
  simp_rw [isPUpperOptimal_def]
  exact ⟨fun hsum c ↦ (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hle d)).mp
      hsum c (Finset.mem_univ c),
    fun h ↦ Finset.sum_congr rfl fun c _ ↦ h c⟩

/-- **Lemma 3.3**: combined component decomposition for `p`-lower and
`p`-upper optimality. -/
theorem lemma_3_3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    (IsPLowerOptimal φ ↔
        ∀ c : G.ConnectedComponent, IsPLowerOptimal (unitGainInduce φ c.supp)) ∧
      (IsPUpperOptimal φ ↔
        ∀ c : G.ConnectedComponent, IsPUpperOptimal (unitGainInduce φ c.supp)) :=
  ⟨lemma_3_3_a φ, lemma_3_3_b φ⟩

/-- Negative-inertia component decomposition for `IsNLowerOptimal`. -/
theorem lemma_3_3_n_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    IsNLowerOptimal φ ↔ ∀ c : G.ConnectedComponent, IsNLowerOptimal (unitGainInduce φ c.supp) := by
  simpa only [isNLowerOptimal_iff_isPLowerOptimal_neg, unitGainInduce_neg] using lemma_3_3_a (-φ)

/-- Negative-inertia component decomposition for `IsNUpperOptimal`. -/
theorem lemma_3_3_n_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    IsNUpperOptimal φ ↔ ∀ c : G.ConnectedComponent, IsNUpperOptimal (unitGainInduce φ c.supp) := by
  simpa only [isNUpperOptimal_iff_isPUpperOptimal_neg, unitGainInduce_neg] using lemma_3_3_b (-φ)

/-- Combined negative-inertia component decomposition for `IsNLowerOptimal` and
`IsNUpperOptimal`. -/
theorem lemma_3_3_n {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [∀ c : G.ConnectedComponent, Fintype c.supp] :
    (IsNLowerOptimal φ ↔
        ∀ c : G.ConnectedComponent, IsNLowerOptimal (unitGainInduce φ c.supp)) ∧
      (IsNUpperOptimal φ ↔
        ∀ c : G.ConnectedComponent, IsNUpperOptimal (unitGainInduce φ c.supp)) :=
  ⟨lemma_3_3_n_a φ, lemma_3_3_n_b φ⟩

end ComponentOptimality

/-! ### 3. Deletion at Cycle Vertices (`le:3.4`) and Pendant Pruning (`le:3.5`) -/

section CycleVertexAndPendantDeletion

/-- **Lemma 3.4(a)**: deleting a cycle vertex `v` from a `p`-lower optimal
unit gain graph preserves `p` and `p`-lower optimality while decreasing both `c` and `m` by `1`. -/
theorem lemma_3_4_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G) [Fintype ({v}ᶜ : Set V)]
    (hopt : IsPLowerOptimal φ) :
    posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      IsPLowerOptimal (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      G.cyclomaticNumber = (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ∧
      G.maxMatchingSize = (G.induce ({v}ᶜ : Set V)).maxMatchingSize + 1 := by
  rw [isPLowerOptimal_def] at hopt ⊢
  have hm : (G.maxMatchingSize : ℤ) - 1 ≤ ((G.induce ({v}ᶜ : Set V)).maxMatchingSize : ℤ) ∧
      (G.induce ({v}ᶜ : Set V)).maxMatchingSize ≤ G.maxMatchingSize := by
    convert lemma_2_1 G v
  have hc : (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ≤ G.cyclomaticNumber := by
    classical
    convert lemma_2_6_b G hv
  have hp : (posInertiaIndex φ : ℤ) - 1 ≤
        (posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) : ℤ) ∧
      posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) ≤ posInertiaIndex φ := by
    convert (lemma_2_12 φ v).1
  have hth : ((G.induce ({v}ᶜ : Set V)).maxMatchingSize : ℤ) -
        ((G.induce ({v}ᶜ : Set V)).cyclomaticNumber : ℤ) ≤
      (posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) : ℤ) :=
    (theorem_3_1_a (unitGainInduce φ ({v}ᶜ : Set V))).1
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Lemma 3.4(b)**: deleting a cycle vertex `v` from a `p`-upper optimal
unit gain graph decreases `p` and `c` by `1`, preserves `m`, and preserves `p`-upper optimality. -/
theorem lemma_3_4_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G) [Fintype ({v}ᶜ : Set V)]
    (hopt : IsPUpperOptimal φ) :
    posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) + 1 ∧
      IsPUpperOptimal (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      G.cyclomaticNumber = (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ∧
      G.maxMatchingSize = (G.induce ({v}ᶜ : Set V)).maxMatchingSize := by
  rw [isPUpperOptimal_def] at hopt ⊢
  have hm : (G.maxMatchingSize : ℤ) - 1 ≤ ((G.induce ({v}ᶜ : Set V)).maxMatchingSize : ℤ) ∧
      (G.induce ({v}ᶜ : Set V)).maxMatchingSize ≤ G.maxMatchingSize := by
    convert lemma_2_1 G v
  have hc : (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ≤ G.cyclomaticNumber := by
    classical
    convert lemma_2_6_b G hv
  have hp : (posInertiaIndex φ : ℤ) - 1 ≤
        (posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) : ℤ) ∧
      posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) ≤ posInertiaIndex φ := by
    convert (lemma_2_12 φ v).1
  have hth : (posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) : ℤ) ≤
      ((G.induce ({v}ᶜ : Set V)).maxMatchingSize : ℤ) +
        ((G.induce ({v}ᶜ : Set V)).cyclomaticNumber : ℤ) :=
    (theorem_3_1_a (unitGainInduce φ ({v}ᶜ : Set V))).2
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Every `p`-lower optimal unit gain graph has pairwise vertex-disjoint simple cycles. -/
theorem pairwiseDisjointCycles_of_isPLowerOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hopt : IsPLowerOptimal φ) :
    PairwiseDisjointCycles G := by
  rw [pairwiseDisjointCycles_iff]
  intro C₁ C₂ hne
  by_contra hnd
  classical
  obtain ⟨w, hw, hle⟩ :=
    exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint G hne hnd
  have hw_cyc : w ∈ cycleVertSet G := mem_cycleVertSet_iff.mpr ⟨C₁, hw⟩
  have h34 : G.cyclomaticNumber = (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 1 := by
    convert (lemma_3_4_a φ hw_cyc hopt).2.2.1
  omega

/-- Every `p`-upper optimal unit gain graph has pairwise vertex-disjoint simple cycles. -/
theorem pairwiseDisjointCycles_of_isPUpperOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hopt : IsPUpperOptimal φ) :
    PairwiseDisjointCycles G := by
  rw [pairwiseDisjointCycles_iff]
  intro C₁ C₂ hne
  by_contra hnd
  classical
  obtain ⟨w, hw, hle⟩ :=
    exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint G hne hnd
  have hw_cyc : w ∈ cycleVertSet G := mem_cycleVertSet_iff.mpr ⟨C₁, hw⟩
  have h34 : G.cyclomaticNumber = (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 1 := by
    convert (lemma_3_4_b φ hw_cyc hopt).2.2.1
  omega

/-- **Lemma 3.4(c)**: if `G^φ` is `p`-lower or `p`-upper optimal, every cycle
vertex `v` lies on a unique simple cycle and is not a quasi-pendant vertex. -/
theorem lemma_3_4_c {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G)
    (hopt : IsPLowerOptimal φ ∨ IsPUpperOptimal φ) :
    (∃! C : SimpleCycle G, v ∈ C.vertSet) ∧ ¬ IsQuasiPendant G v := by
  have hdisj : PairwiseDisjointCycles G := hopt.elim
    pairwiseDisjointCycles_of_isPLowerOptimal pairwiseDisjointCycles_of_isPUpperOptimal
  obtain ⟨C, hC⟩ := mem_cycleVertSet_iff.mp hv
  refine ⟨⟨C, hC, fun C' hC' ↦ by_contra fun hne ↦
    Set.disjoint_left.mp ((pairwiseDisjointCycles_iff.mp hdisj) C' C hne) hC' hC⟩, fun hq ↦ ?_⟩
  obtain ⟨x, hx, hxv⟩ := isQuasiPendant_iff.mp hq
  have _ : Fintype ({v}ᶜ : Set V) := Fintype.ofFinite _
  have hm : G.maxMatchingSize = (G.induce ({v}ᶜ : Set V)).maxMatchingSize + 1 := by
    classical
    convert (lemma_2_3 hx hxv).1
  have hp : posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) + 1 := by
    classical
    convert (lemma_2_11 φ hx hxv).1.1
  rcases hopt with hL | hU
  · have h34 := (lemma_3_4_a φ hv hL).1; omega
  · have h34 := (lemma_3_4_b φ hv hU).2.2.2; omega

/-- Negative-inertia analog of Lemma 3.4(a). -/
theorem lemma_3_4_n_a {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G) [Fintype ({v}ᶜ : Set V)]
    (hopt : IsNLowerOptimal φ) :
    negInertiaIndex φ = negInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      IsNLowerOptimal (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      G.cyclomaticNumber = (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ∧
      G.maxMatchingSize = (G.induce ({v}ᶜ : Set V)).maxMatchingSize + 1 := by
  have h := lemma_3_4_a (-φ) hv ((isNLowerOptimal_iff_isPLowerOptimal_neg φ).mp hopt)
  simpa only [posInertiaIndex_neg, unitGainInduce_neg, isNLowerOptimal_iff_isPLowerOptimal_neg]
    using h

/-- Negative-inertia analog of Lemma 3.4(b). -/
theorem lemma_3_4_n_b {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G) [Fintype ({v}ᶜ : Set V)]
    (hopt : IsNUpperOptimal φ) :
    negInertiaIndex φ = negInertiaIndex (unitGainInduce φ ({v}ᶜ : Set V)) + 1 ∧
      IsNUpperOptimal (unitGainInduce φ ({v}ᶜ : Set V)) ∧
      G.cyclomaticNumber = (G.induce ({v}ᶜ : Set V)).cyclomaticNumber + 1 ∧
      G.maxMatchingSize = (G.induce ({v}ᶜ : Set V)).maxMatchingSize := by
  have h := lemma_3_4_b (-φ) hv ((isNUpperOptimal_iff_isPUpperOptimal_neg φ).mp hopt)
  simpa only [posInertiaIndex_neg, unitGainInduce_neg, isNUpperOptimal_iff_isPUpperOptimal_neg]
    using h

/-- Negative-inertia analog of Lemma 3.4(c). -/
theorem lemma_3_4_n_c {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {v : V} (hv : v ∈ cycleVertSet G)
    (hopt : IsNLowerOptimal φ ∨ IsNUpperOptimal φ) :
    (∃! C : SimpleCycle G, v ∈ C.vertSet) ∧ ¬ IsQuasiPendant G v :=
  lemma_3_4_c (-φ) hv (hopt.elim (fun h ↦ Or.inl ((isNLowerOptimal_iff_isPLowerOptimal_neg φ).mp h))
    fun h ↦ Or.inr ((isNUpperOptimal_iff_isPUpperOptimal_neg φ).mp h))

/-- Deleting a vertex outside every cycle and its neighbor (also outside every cycle) preserves the
cyclomatic number. -/
private lemma cyclomaticNumber_induce_compl_pair_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hne : x ≠ y)
    (hx : x ∉ cycleVertSet G) (hy : y ∉ cycleVertSet G) [Fintype ({x, y}ᶜ : Set V)] :
    (G.induce ({x, y}ᶜ : Set V)).cyclomaticNumber = G.cyclomaticNumber := by
  classical
  let G₁ := G.induce ({x}ᶜ : Set V)
  let y' : ({x}ᶜ : Set V) := ⟨y, hne.symm⟩
  have hy' : y' ∉ cycleVertSet G₁ := fun hyc ↦ by
    obtain ⟨u, c, hc, hmem⟩ := mem_cycleVertSet_iff_exists_walk.mp hyc
    exact hy (mem_cycleVertSet_iff_exists_walk.mpr ⟨u.1, c.map (Embedding.induce _).toHom,
      hc.map Subtype.val_injective,
      (Walk.support_map _ c).symm ▸ List.mem_map.mpr ⟨y', hmem, rfl⟩⟩)
  have h1 : G₁.cyclomaticNumber = G.cyclomaticNumber := lemma_2_6_a G hx
  have h2 : (G₁.induce ({y'}ᶜ : Set ({x}ᶜ : Set V))).cyclomaticNumber = G₁.cyclomaticNumber :=
    lemma_2_6_a G₁ hy'
  let iso : G₁.induce ({y'}ᶜ : Set ({x}ᶜ : Set V)) ≃g G.induce ({x, y}ᶜ : Set V) :=
    ⟨⟨fun ⟨⟨z, hzx⟩, hzy'⟩ ↦ ⟨z, fun | .inl h => hzx h | .inr h => hzy' (Subtype.ext h)⟩,
      fun ⟨z, hz⟩ ↦ ⟨⟨z, fun h ↦ hz (.inl h)⟩, fun h ↦ hz (.inr (congrArg Subtype.val h))⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have h3 := iso.cyclomaticNumber_eq
  convert h3.symm.trans (h2.trans h1)

/-- **Lemma 3.5**: deleting a pendant vertex `x` and its unique neighbor `y`
preserves both `p`-lower optimality and `p`-upper optimality. -/
theorem lemma_3_5 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y)
    [Fintype ({x, y}ᶜ : Set V)] :
    (IsPLowerOptimal φ → IsPLowerOptimal (unitGainInduce φ ({x, y}ᶜ : Set V))) ∧
      (IsPUpperOptimal φ → IsPUpperOptimal (unitGainInduce φ ({x, y}ᶜ : Set V))) := by
  have hx_out : x ∉ cycleVertSet G := fun hxc ↦ by
    obtain ⟨_, c, hc, hxs⟩ := mem_cycleVertSet_iff_exists_walk.mp hxc
    have h2 := two_le_degree_of_mem_cycle_support hc hxs
    have h1 := isPendant_iff.mp hx
    omega
  have hm : G.maxMatchingSize = (G.induce ({x, y}ᶜ : Set V)).maxMatchingSize + 1 := by
    classical
    convert (lemma_2_3 hx hxy).2
  have hp : posInertiaIndex φ = posInertiaIndex (unitGainInduce φ ({x, y}ᶜ : Set V)) + 1 := by
    classical
    convert (lemma_2_11 φ hx hxy).1.2
  refine ⟨fun hL ↦ ?_, fun hU ↦ ?_⟩
  · have hy_out : y ∉ cycleVertSet G := fun hyc ↦
      (lemma_3_4_c φ hyc (Or.inl hL)).2 (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
    have hcyc : (G.induce ({x, y}ᶜ : Set V)).cyclomaticNumber = G.cyclomaticNumber := by
      convert cyclomaticNumber_induce_compl_pair_eq hxy.ne hx_out hy_out
    rw [isPLowerOptimal_def] at hL ⊢; omega
  · have hy_out : y ∉ cycleVertSet G := fun hyc ↦
      (lemma_3_4_c φ hyc (Or.inr hU)).2 (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
    have hcyc : (G.induce ({x, y}ᶜ : Set V)).cyclomaticNumber = G.cyclomaticNumber := by
      convert cyclomaticNumber_induce_compl_pair_eq hxy.ne hx_out hy_out
    rw [isPUpperOptimal_def] at hU ⊢; omega

/-- Negative-inertia analog of Lemma 3.5. -/
theorem lemma_3_5_n {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y)
    [Fintype ({x, y}ᶜ : Set V)] :
    (IsNLowerOptimal φ → IsNLowerOptimal (unitGainInduce φ ({x, y}ᶜ : Set V))) ∧
      (IsNUpperOptimal φ → IsNUpperOptimal (unitGainInduce φ ({x, y}ᶜ : Set V))) := by
  have h := lemma_3_5 (-φ) hx hxy
  simpa only [isNLowerOptimal_iff_isPLowerOptimal_neg, isNUpperOptimal_iff_isPUpperOptimal_neg,
    unitGainInduce_neg] using h

end CycleVertexAndPendantDeletion

/-! ### 4. Unicyclic Cycle-Type Forcing (`le:3.6`) and Global Cycle-Type Corollaries -/

section UnicyclicAndCycleTypeForcing

/-- Any finite simple graph containing a cycle has `1 ≤ G.cyclomaticNumber`. -/
theorem one_le_cyclomaticNumber_of_not_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hnot : ¬ G.IsAcyclic) : 1 ≤ G.cyclomaticNumber :=
  Nat.pos_of_ne_zero fun hc0 ↦ hnot (G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hc0)

/-- Any finite simple graph with `G.cyclomaticNumber = 1` has at most one simple cycle. -/
theorem subsingleton_simpleCycle_of_cyclomaticNumber_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hcyc : G.cyclomaticNumber = 1) :
    Subsingleton (SimpleCycle G) := by
  classical
  refine ⟨fun C₁ C₂ ↦ by_contra fun hne ↦ ?_⟩
  by_cases hdisj : Disjoint C₁.vertSet C₂.vertSet
  · obtain ⟨u, c₁, hc₁, rfl⟩ := C₁.exists_ofWalk_eq
    have hu : u ∈ (SimpleCycle.ofWalk c₁ hc₁).vertSet :=
      (SimpleCycle.mem_vertSet_ofWalk_iff c₁ hc₁).mpr (Walk.start_mem_support _)
    have hdisj' : ∀ w ∈ C₂.vertSet, w ≠ u := fun w hw heq ↦
      Set.disjoint_left.mp hdisj hu (heq ▸ hw)
    obtain ⟨v, c₂, hc₂, rfl⟩ := C₂.exists_ofWalk_eq
    have hsupp : ∀ w ∈ c₂.support, w ∈ ({u}ᶜ : Set V) :=
      fun w hw ↦ hdisj' w ((SimpleCycle.mem_vertSet_ofWalk_iff c₂ hc₂).mpr hw)
    have hcyc' : (c₂.induce ({u}ᶜ : Set V) hsupp).IsCycle :=
      .of_map (by rw [Walk.map_induce]; exact hc₂)
    have h1 : 1 ≤ (G.induce ({u}ᶜ : Set V)).cyclomaticNumber :=
      one_le_cyclomaticNumber_of_not_isAcyclic (G.induce ({u}ᶜ : Set V))
        fun hacyc ↦ hacyc _ hcyc'
    have h2 : (G.induce ({u}ᶜ : Set V)).cyclomaticNumber + 1 ≤ G.cyclomaticNumber := by
      let dec : DecidableRel G.Adj := Classical.decRel G.Adj
      convert lemma_2_6_b G (mem_cycleVertSet_iff.mpr ⟨_, hu⟩)
    omega
  · obtain ⟨w, _, hle⟩ := by
      let dec : DecidableRel G.Adj := Classical.decRel G.Adj
      exact exists_mem_cycle_cyclomaticNumber_induce_compl_add_two_le_of_not_disjoint G hne hdisj
    have hle' : (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 2 ≤ G.cyclomaticNumber := by
      convert hle
    omega

private lemma degree_le_degree_cycleQuotient_of_not_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (cycleQuotient G).Adj]
    (hsub : Subsingleton (SimpleCycle G)) {v : V} (hv : v ∉ cycleVertSet G) :
    G.degree v ≤ (cycleQuotient G).degree (.nonCyclic ⟨v, hv⟩) := by
  let _ : DecidableEq V := Classical.decEq V
  let toQuot : G.neighborFinset v → (cycleQuotient G).neighborFinset (.nonCyclic ⟨v, hv⟩) :=
    fun ⟨w, hw⟩ ↦ by
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwc : w ∈ cycleVertSet G
      · let C := (mem_cycleVertSet_iff.mp hwc).choose
        have hC : w ∈ C.vertSet := (mem_cycleVertSet_iff.mp hwc).choose_spec
        refine ⟨.cyclic C, ((cycleQuotient G).mem_neighborFinset _ _).mpr
          (cycleQuotient_adj_iff.mpr ⟨by rintro ⟨⟩, v,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, w,
            (cycleQuotientFiber_cyclic G C).symm ▸ hC, hadj⟩)⟩
      · refine ⟨.nonCyclic ⟨w, hwc⟩, ((cycleQuotient G).mem_neighborFinset _ _).mpr
          (cycleQuotient_adj_iff.mpr ⟨fun heq ↦ hadj.ne (congrArg (fun
            | .nonCyclic z => z.1 | .cyclic _ => v) heq), v,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, w,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, hadj⟩)⟩
  have hinj : Function.Injective toQuot := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦ by
    have hval : (toQuot ⟨w₁, hw₁⟩).1 = (toQuot ⟨w₂, hw₂⟩).1 := congrArg Subtype.val heq
    by_cases h1 : w₁ ∈ cycleVertSet G <;> by_cases h2 : w₂ ∈ cycleVertSet G <;>
      simp only [toQuot, h1, h2, ↓reduceDIte] at hval
    · let C := (mem_cycleVertSet_iff.mp h1).choose
      have hw1C : w₁ ∈ C.vertSet := (mem_cycleVertSet_iff.mp h1).choose_spec
      have hC_eq : (mem_cycleVertSet_iff.mp h2).choose = C := hsub.elim _ _
      have hw2C : w₂ ∈ C.vertSet := hC_eq ▸ (mem_cycleVertSet_iff.mp h2).choose_spec
      by_contra hne
      have hne' : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext h)
      obtain ⟨c, hc, hC_eq'⟩ := exists_cycle_walk_start_eq C hw1C
      have hw2_supp : w₂ ∈ c.support :=
        (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp (hC_eq'.symm ▸ hw2C)
      let p : G.Walk w₁ w₂ := c.takeUntil w₂ hw2_supp
      have hp_path : p.IsPath := hc.isPath_takeUntil hw2_supp
      have hv_not : v ∉ p.support := fun hvs ↦ hv (mem_cycleVertSet_iff.mpr
        ⟨SimpleCycle.ofWalk c hc, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr
          (Walk.support_takeUntil_subset_support c hw2_supp hvs)⟩)
      have hvw1 : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have hw2v : G.Adj w₂ v := ((G.mem_neighborFinset v w₂).mp hw₂).symm
      have hcyc : (Walk.cons hvw1 (p.concat hw2v)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hp_path.concat hv_not hw2v, fun hm ↦ ?_⟩
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
        rcases hm with hmem | hsym
        · exact hv_not (Walk.fst_mem_support_of_mem_edges _ hmem)
        · rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact hvw1.ne h.symm
          · exact hne' h
      exact hv (mem_cycleVertSet_iff_exists_walk.mpr ⟨v, _, hcyc, Walk.start_mem_support _⟩)
    · cases hval
    · cases hval
    · rw [CycleQuotientVert.nonCyclic.injEq, Subtype.ext_iff] at hval
      exact Subtype.ext hval
  simpa only [← card_neighborFinset_eq_degree, Fintype.card_coe] using
    Fintype.card_le_of_injective toQuot hinj

private lemma cycleQuotient_eq_bot_of_cyclomaticNumber_eq_one_of_no_pendant {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : G.cyclomaticNumber = 1)
    (hnopend : ∀ v : V, ¬ G.IsPendant v) : cycleQuotient G = ⊥ := by
  have _ : DecidableRel (cycleQuotient G).Adj := Classical.decRel _
  have hsub := subsingleton_simpleCycle_of_cyclomaticNumber_eq_one G hcyc
  have hdisj : PairwiseDisjointCycles G :=
    pairwiseDisjointCycles_iff.mpr fun _ _ hne ↦ absurd (hsub.elim _ _) hne
  have hT_acyc := isAcyclic_cycleQuotient_of_pairwiseDisjointCycles hdisj
  by_contra hbot
  have hadj : ∃ p₀ q₀, (cycleQuotient G).Adj p₀ q₀ := by
    by_contra! hno
    exact hbot (SimpleGraph.ext (funext fun p ↦ funext fun q ↦ propext ⟨hno p q, False.elim⟩))
  obtain ⟨p₀, q₀, hpq⟩ := hadj
  let K := (cycleQuotient G).connectedComponentMk p₀
  have hK_tree : K.toSimpleGraph.IsTree := by
    refine (isTree_iff _).mpr ⟨K.connected_toSimpleGraph, ?_⟩
    have hK_acyc := hT_acyc.induce K.supp
    intro u w hw
    let emb : K.toSimpleGraph ↪g (cycleQuotient G).induce K.supp :=
      ⟨⟨id, Function.injective_id⟩, fun {a b} ↦ (K.toSimpleGraph_adj a.2 b.2).symm⟩
    exact hK_acyc _ (hw.map (f := emb.toHom) emb.injective)
  have hqK : q₀ ∈ K := ConnectedComponent.sound hpq.reachable.symm
  have hpK : p₀ ∈ K := rfl
  have _ : Fintype K := Fintype.ofFinite _
  have _ : DecidableRel K.toSimpleGraph.Adj := Classical.decRel _
  have hcard2 : 2 ≤ Fintype.card K := by
    have h1 : ({⟨p₀, hpK⟩, ⟨q₀, hqK⟩} : Finset K).card = 2 :=
      Finset.card_pair (fun h ↦ hpq.ne (congrArg Subtype.val h))
    exact h1 ▸ Finset.card_le_univ _
  have hdeg_pos : ∀ x : K, 1 ≤ K.toSimpleGraph.degree x := fun x ↦ by
    obtain ⟨y, hy⟩ : ∃ y : K, y ≠ x := by
      by_contra! huniq
      have : Fintype.card K ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (huniq a).trans (huniq b).symm
      omega
    obtain ⟨w, hw⟩ := (K.connected_toSimpleGraph x y).exists_isPath
    cases w with
    | nil => exact absurd rfl hy
    | @cons _ z _ hxz _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (K.toSimpleGraph.mem_neighborFinset x z).mpr hxz⟩
  have hhand := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
  have htree_edge : K.toSimpleGraph.edgeFinset.card + 1 = Fintype.card K := by
    classical
    simpa only [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] using
      hK_tree.ncard_edgeSet_add_one
  have hlt_two : 2 ≤ (Finset.univ.filter fun x : K ↦ K.toSimpleGraph.degree x = 1).card := by
    by_contra! hlt
    let L := Finset.univ.filter fun x : K ↦ K.toSimpleGraph.degree x = 1
    let R := Finset.univ.filter fun x : K ↦ K.toSimpleGraph.degree x ≠ 1
    have hR : ∀ x ∈ R, 2 ≤ K.toSimpleGraph.degree x := fun x hx ↦ by
      have h1 := hdeg_pos x
      have hne := (Finset.mem_filter.mp hx).2
      omega
    have hsum_R : ∑ x ∈ R, K.toSimpleGraph.degree x ≥ ∑ _x ∈ R, 2 := Finset.sum_le_sum hR
    have hsum_L : ∑ x ∈ L, K.toSimpleGraph.degree x ≥ ∑ _x ∈ L, 1 :=
      Finset.sum_le_sum fun x _ ↦ hdeg_pos x
    have hsplit : L.card + R.card = Fintype.card K :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : K ↦ K.toSimpleGraph.degree x = 1)
    have hsplit_sum :
        ∑ x ∈ L, K.toSimpleGraph.degree x + ∑ x ∈ R, K.toSimpleGraph.degree x =
          ∑ x : K, K.toSimpleGraph.degree x :=
      Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (fun x : K ↦ K.toSimpleGraph.degree x = 1) _
    have hL_lt : L.card < 2 := hlt
    simp only [Finset.sum_const, smul_eq_mul] at hsum_R hsum_L
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt_two
  have hdeg_T : ∀ z : K, K.toSimpleGraph.degree z = 1 →
      (cycleQuotient G).degree z.1 = 1 := fun z hz ↦ by
    rw [← hz, ← K.toSimpleGraph.card_neighborFinset_eq_degree,
      ← (cycleQuotient G).card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun (w : K) _ ↦ w.1)
      (fun (w : K) hw ↦ ((cycleQuotient G).mem_neighborFinset _ _).mpr
        ((K.toSimpleGraph_adj z.2 w.2).mpr ((K.toSimpleGraph.mem_neighborFinset _ _).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    have hadj : (cycleQuotient G).Adj z.1 w := ((cycleQuotient G).mem_neighborFinset _ _).mp hw
    have hwK : w ∈ K := z.2.symm ▸ (ConnectedComponent.sound hadj.reachable).symm
    exact ⟨⟨w, hwK⟩, (K.toSimpleGraph.mem_neighborFinset _ _).mpr
      ((K.toSimpleGraph_adj z.2 hwK).mp hadj), rfl⟩
  have hcheck : ∀ z : CycleQuotientVert G, (cycleQuotient G).degree z = 1 →
      ∀ v hv, z = .nonCyclic ⟨v, hv⟩ → False := fun z hz v hv heq ↦ by
    rw [heq] at hz
    have hle := (degree_le_degree_cycleQuotient_of_not_mem hsub hv).trans_eq hz
    have hpos : 0 < G.degree v := by
      have hdeg_pos' : 0 < (cycleQuotient G).degree (.nonCyclic ⟨v, hv⟩) := hz ▸ Nat.zero_lt_one
      rw [← (cycleQuotient G).card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos'
      obtain ⟨q, hq⟩ := hdeg_pos'
      obtain ⟨_, a, ha, b, _, hab⟩ :=
        cycleQuotient_adj_iff.mp (((cycleQuotient G).mem_neighborFinset _ _).mp hq)
      rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at ha
      subst ha
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab⟩
    exact hnopend v (isPendant_iff.mpr (by omega))
  rcases hx' : x.1 with ⟨v, hv⟩ | C1
  · exact hcheck x.1 (hdeg_T x (Finset.mem_filter.mp hx).2) v hv hx'
  · rcases hy' : y.1 with ⟨v, hv⟩ | C2
    · exact hcheck y.1 (hdeg_T y (Finset.mem_filter.mp hy).2) v hv hy'
    · exact hxy (Subtype.ext
        (hx'.trans ((congrArg CycleQuotientVert.cyclic (hsub.elim C1 C2)).trans hy'.symm)))

private lemma typeA_of_inertia_eq_sub_one {n : ℕ} (hn : 3 ≤ n) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    (C : SimpleCycle G) (hlen : C.length = n)
    (hp : (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) - 1) :
    cycleType φ C = .typeA := by
  have hm : G.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr e).trans (maxMatchingSize_cycleGraph n)
  have h8 := lemma_2_8 hn e φ C
  cases hct : cycleType φ C <;> simp only [hct] at h8
  · rfl
  · have hp' := congrArg Prod.fst h8; dsimp only at hp'; rw [hp', hm] at hp; omega
  · have hp' := congrArg Prod.fst h8; dsimp only at hp'; rw [hp', hm] at hp; omega
  · obtain ⟨k, hk⟩ := hlen ▸ odd_length_of_cycleType_eq_typeD hct
    have hp' := congrArg Prod.fst h8; dsimp only at hp'; rw [hp', hm] at hp; omega
  · obtain ⟨k, hk⟩ := hlen ▸ odd_length_of_cycleType_eq_typeE hct
    have hp' := congrArg Prod.fst h8; dsimp only at hp'; rw [hp', hm] at hp; omega

private lemma typeC_of_inertia_eq_add_one {n : ℕ} (hn : 3 ≤ n) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G ≃g cycleGraph n) (φ : G.UnitGain)
    (C : SimpleCycle G) (hp : (posInertiaIndex φ : ℤ) = (G.maxMatchingSize : ℤ) + 1) :
    cycleType φ C = .typeC := by
  have hm : G.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr e).trans (maxMatchingSize_cycleGraph n)
  have h8 := lemma_2_8 hn e φ C
  cases hct : cycleType φ C <;> simp only [hct] at h8 <;>
    have hp' := congrArg Prod.fst h8 <;> dsimp only at hp' <;> rw [hp', hm] at hp <;> omega

private lemma cycleType_induce_of_subset {V : Type*} {G : SimpleGraph V} (φ : G.UnitGain)
    {s : Set V} {C : SimpleCycle G} (hs : C.vertSet ⊆ s) :
    ∃ C' : SimpleCycle (G.induce s),
      C'.length = C.length ∧ cycleType (unitGainInduce φ s) C' = cycleType φ C := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hsupp : ∀ w ∈ c.support, w ∈ s :=
    fun _ hw ↦ hs ((SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr hw)
  let c' := c.induce s hsupp
  have hc' : c'.IsCycle := .of_map (by rw [Walk.map_induce]; exact hc)
  refine ⟨SimpleCycle.ofWalk c' hc', ?_, ?_⟩
  · rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk,
      ← Walk.length_map (Embedding.induce s).toHom c', Walk.map_induce]
    rfl
  · rw [unitGainInduce_def, cycleType_pullback_embedding (Embedding.induce s) φ c' hc']
    congr 1
    refine SimpleCycle.ext (Finset.ext fun e ↦ ?_)
    have hed : (c'.map (Embedding.induce s).toHom).edges = c.edges :=
      congrArg Walk.edges (c.map_induce hsupp)
    simp only [SimpleCycle.mem_edges_ofWalk_iff, hed]

private lemma lemma_3_6_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain), Fintype.card V ≤ m → G.cyclomaticNumber = 1 →
    (IsPLowerOptimal φ ∨ IsPUpperOptimal φ) →
    ∀ C : SimpleCycle G,
      (IsPLowerOptimal φ → cycleType φ C = .typeA) ∧
        (IsPUpperOptimal φ → cycleType φ C = .typeC) := by
  intro m
  induction m with
  | zero =>
    intro V _ G _ φ hcard _ _ C
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard)
    obtain ⟨u, _, _⟩ := C.exists_ofWalk_eq
    exact isEmptyElim u
  | succ m ih =>
    intro V _ G _ φ hcard hcyc hopt C
    by_cases hpend : ∃ u : V, G.IsPendant u
    · obtain ⟨u, hu⟩ := hpend
      obtain ⟨v, huv, _⟩ := hu.existsUnique_adj
      have hx_out : u ∉ cycleVertSet G := fun huc ↦ by
        obtain ⟨_, c, hc, hmem⟩ := mem_cycleVertSet_iff_exists_walk.mp huc
        have h2 := two_le_degree_of_mem_cycle_support hc hmem
        have h1 := isPendant_iff.mp hu
        omega
      have hy_out : v ∉ cycleVertSet G := fun hvc ↦
        (lemma_3_4_c φ hvc hopt).2 (isQuasiPendant_iff.mpr ⟨u, hu, huv⟩)
      have hc_le : C.vertSet ⊆ ({u, v}ᶜ : Set V) := fun w hw hmem ↦ by
        rcases hmem with rfl | rfl
        · exact hx_out (mem_cycleVertSet_iff.mpr ⟨C, hw⟩)
        · exact hy_out (mem_cycleVertSet_iff.mpr ⟨C, hw⟩)
      have _ : Fintype ({u, v}ᶜ : Set V) := Fintype.ofFinite _
      have hcard_H : Fintype.card ({u, v}ᶜ : Set V) ≤ m := by
        have hlt : Fintype.card ({u, v}ᶜ : Set V) < Fintype.card V :=
          Fintype.card_lt_of_injective_of_notMem
            (f := fun z : ({u, v}ᶜ : Set V) ↦ z.1) Subtype.val_injective (b := u)
            (fun ⟨z, hz⟩ ↦ z.2 (Or.inl hz))
        omega
      have hcyc_H : (G.induce ({u, v}ᶜ : Set V)).cyclomaticNumber = 1 :=
        (cyclomaticNumber_induce_compl_pair_eq huv.ne hx_out hy_out).trans hcyc
      have h35 := lemma_3_5 φ hu huv
      have hopt_H : IsPLowerOptimal (unitGainInduce φ ({u, v}ᶜ : Set V)) ∨
          IsPUpperOptimal (unitGainInduce φ ({u, v}ᶜ : Set V)) :=
        hopt.elim (fun h ↦ Or.inl (h35.1 h)) (fun h ↦ Or.inr (h35.2 h))
      obtain ⟨C', _, hC'_ct⟩ := cycleType_induce_of_subset φ hc_le
      have hih := ih (unitGainInduce φ ({u, v}ᶜ : Set V)) hcard_H hcyc_H hopt_H C'
      exact ⟨fun hL ↦ hC'_ct.symm.trans (hih.1 (h35.1 hL)),
        fun hU ↦ hC'_ct.symm.trans (hih.2 (h35.2 hU))⟩
    · push Not at hpend
      have hbot := cycleQuotient_eq_bot_of_cyclomaticNumber_eq_one_of_no_pendant hcyc hpend
      have hsub := subsingleton_simpleCycle_of_cyclomaticNumber_eq_one G hcyc
      have hdisj : PairwiseDisjointCycles G :=
        pairwiseDisjointCycles_iff.mpr fun _ _ hne ↦ absurd (hsub.elim _ _) hne
      have hadj_in : ∀ {a b : V}, G.Adj a b → a ∈ C.vertSet ∧ b ∈ C.vertSet := fun {a b} hab ↦ by
        classical
        have ha : a ∈ cycleVertSet G := by
          by_contra ha_out
          have hne : CycleQuotientVert.nonCyclic ⟨a, ha_out⟩ ≠
              (if hb : b ∈ cycleVertSet G then .cyclic (mem_cycleVertSet_iff.mp hb).choose
                else .nonCyclic ⟨b, hb⟩) := by
            split_ifs with hb
            · rintro ⟨⟩
            · intro h; exact hab.ne (congrArg Subtype.val (CycleQuotientVert.nonCyclic.inj h))
          have hadjT : (cycleQuotient G).Adj (.nonCyclic ⟨a, ha_out⟩)
              (if hb : b ∈ cycleVertSet G then .cyclic (mem_cycleVertSet_iff.mp hb).choose
                else .nonCyclic ⟨b, hb⟩) := by
            refine cycleQuotient_adj_iff.mpr ⟨hne, a,
              (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, b, ?_, hab⟩
            split_ifs with hb
            · exact (cycleQuotientFiber_cyclic G _).symm ▸ (mem_cycleVertSet_iff.mp hb).choose_spec
            · exact (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl
          rw [hbot] at hadjT; exact hadjT
        have hb : b ∈ cycleVertSet G := by
          by_contra hb_out
          have hne : CycleQuotientVert.nonCyclic ⟨b, hb_out⟩ ≠ .cyclic C := by rintro ⟨⟩
          obtain ⟨C', hC'⟩ := mem_cycleVertSet_iff.mp ha
          have hC_eq : C' = C := hsub.elim C' C
          have hadjT : (cycleQuotient G).Adj (.nonCyclic ⟨b, hb_out⟩) (.cyclic C) :=
            cycleQuotient_adj_iff.mpr ⟨hne, b, (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, a,
              (cycleQuotientFiber_cyclic G C).symm ▸ (hC_eq ▸ hC'), hab.symm⟩
          rw [hbot] at hadjT; exact hadjT
        obtain ⟨Ca, hCa⟩ := mem_cycleVertSet_iff.mp ha
        obtain ⟨Cb, hCb⟩ := mem_cycleVertSet_iff.mp hb
        exact ⟨hsub.elim Ca C ▸ hCa, hsub.elim Cb C ▸ hCb⟩
      classical
      let eqv : (C.vertSet : Set V) ⊕ ((C.vertSet : Set V)ᶜ : Set V) ≃ V :=
        { toFun := fun | .inl x => x.1 | .inr y => y.1
          invFun := fun x ↦ if hx : x ∈ C.vertSet then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
          left_inv := fun
            | .inl x => by simp [x.2]
            | .inr y => by have hy : y.1 ∉ C.vertSet := y.2; simp [hy]
          right_inv := fun x ↦ by by_cases hx : x ∈ C.vertSet <;> simp [hx] }
      let iso : G.induce C.vertSet ⊕g (⊥ : SimpleGraph ((C.vertSet : Set V)ᶜ : Set V)) ≃g G :=
        { toEquiv := eqv
          map_rel_iff' := by
            rintro (a | a) (b | b)
            · rfl
            · simp only [sum_adj, Equiv.coe_fn_mk, eqv, iff_false]
              intro hab; exact b.2 (hadj_in hab).2
            · simp only [sum_adj, Equiv.coe_fn_mk, eqv, iff_false]
              intro hab; exact a.2 (hadj_in hab).1
            · simp only [sum_adj, bot_adj, Equiv.coe_fn_mk, eqv, iff_false]
              intro hab; exact a.2 (hadj_in hab).1 }
      have hpb : φ.pullback iso.toHom =
          unitGainSum (unitGainInduce φ C.vertSet)
            (1 : (⊥ : SimpleGraph ((C.vertSet : Set V)ᶜ : Set V)).UnitGain) := by
        refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
        rcases a with a | a <;> rcases b with b | b
        · have h' : (G.induce C.vertSet).Adj a b := hab
          rw [UnitGain.pullback_apply, unitGainSum_apply_inl]
          exact (unitGainInduce_apply φ C.vertSet h').symm
        · cases hab
        · cases hab
        · cases hab
      have _ : Fintype (C.vertSet : Set V) := Fintype.ofFinite _
      have _ : Fintype ((C.vertSet : Set V)ᶜ : Set V) := Fintype.ofFinite _
      have hp_eq : posInertiaIndex φ = posInertiaIndex (unitGainInduce φ C.vertSet) := by
        have h1 := (posInertiaIndex_pullback_iso iso φ).symm
        rw [hpb, posInertiaIndex_unitGainSum, posInertiaIndex_bot, add_zero] at h1
        exact h1.trans (posInertiaIndex_congr_decidable _ _ _)
      have hm_eq : G.maxMatchingSize = (G.induce C.vertSet).maxMatchingSize := by
        have h1 := (maxMatchingSize_congr iso).symm
        rw [maxMatchingSize_sum] at h1
        have hbot_m : (⊥ : SimpleGraph ((C.vertSet : Set V)ᶜ : Set V)).maxMatchingSize = 0 := by
          obtain ⟨M, hM, hcard⟩ :=
            (⊥ : SimpleGraph ((C.vertSet : Set V)ᶜ : Set V))
              |>.exists_isMatchingSet_card_eq_maxMatchingSize
          rw [← hcard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind
          exact hM.1 he
        omega
      have hchord := isChordless_of_pairwiseDisjointCycles hdisj C
      obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce hchord
      obtain ⟨C', hC'_len, hC'_ct⟩ := cycleType_induce_of_subset φ (s := C.vertSet) Set.Subset.rfl
      refine ⟨fun hL ↦ ?_, fun hU ↦ ?_⟩
      · have hp1 : (posInertiaIndex (unitGainInduce φ C.vertSet) : ℤ) =
            ((G.induce C.vertSet).maxMatchingSize : ℤ) - 1 := by
          have hL' : (posInertiaIndex φ : ℤ) =
              (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) := by
            convert (isPLowerOptimal_def φ).mp hL
          have hp_eq' : posInertiaIndex φ = posInertiaIndex (unitGainInduce φ C.vertSet) := by
            convert hp_eq
          omega
        exact hC'_ct.symm.trans
          (typeA_of_inertia_eq_sub_one C.three_le_length eC.symm _ C' hC'_len hp1)
      · have hp1 : (posInertiaIndex (unitGainInduce φ C.vertSet) : ℤ) =
            ((G.induce C.vertSet).maxMatchingSize : ℤ) + 1 := by
          have hU' : (posInertiaIndex φ : ℤ) =
              (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) := by
            convert (isPUpperOptimal_def φ).mp hU
          have hp_eq' : posInertiaIndex φ = posInertiaIndex (unitGainInduce φ C.vertSet) := by
            convert hp_eq
          omega
        exact hC'_ct.symm.trans (typeC_of_inertia_eq_add_one C.three_le_length eC.symm _ C' hp1)

/-- **Lemma 3.6**: for any unit gain graph `G^φ` with `c(G) = 1` and cycle `C`,
if `G^φ` is `p`-lower optimal then `C` is of Type A, and if `G^φ` is `p`-upper optimal then `C` is
of Type C. -/
theorem lemma_3_6 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (hcyc : G.cyclomaticNumber = 1) (C : SimpleCycle G) :
    (IsPLowerOptimal φ → cycleType φ C = .typeA) ∧
      (IsPUpperOptimal φ → cycleType φ C = .typeC) :=
  ⟨fun hL ↦ (lemma_3_6_aux (Fintype.card V) φ le_rfl hcyc (Or.inl hL) C).1 hL,
   fun hU ↦ (lemma_3_6_aux (Fintype.card V) φ le_rfl hcyc (Or.inr hU) C).2 hU⟩

/-- **Lemma 3.6** specialized to connected unicyclic graphs (`G.IsUnicyclic`).
-/
theorem lemma_3_6_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (hG : G.IsUnicyclic) (C : SimpleCycle G) :
    (IsPLowerOptimal φ → cycleType φ C = .typeA) ∧
      (IsPUpperOptimal φ → cycleType φ C = .typeC) :=
  lemma_3_6 φ hG.cyclomaticNumber_eq_one C

/-- Negative-inertia analog of Lemma 3.6 for graphs with `c(G) = 1`. -/
theorem lemma_3_6_n {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) (hcyc : G.cyclomaticNumber = 1) (C : SimpleCycle G) :
    (IsNLowerOptimal φ → cycleType φ C = .typeA) ∧
      (IsNUpperOptimal φ → cycleType φ C = .typeD) := by
  have h := lemma_3_6 (-φ) hcyc C
  simp only [cycleType_neg_eq_typeA_iff, cycleType_neg_eq_typeC_iff] at h
  exact ⟨fun hL ↦ h.1 ((isNLowerOptimal_iff_isPLowerOptimal_neg φ).mp hL),
    fun hU ↦ h.2 ((isNUpperOptimal_iff_isPUpperOptimal_neg φ).mp hU)⟩

private lemma exists_mem_cycleVertSet_not_mem_of_two_le_cyclomaticNumber_of_disj {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hdisj : PairwiseDisjointCycles G)
    (hc_ge2 : ∀ w ∈ cycleVertSet G, ∀ [Fintype ({w}ᶜ : Set V)],
      G.cyclomaticNumber = (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 1)
    (h2 : 2 ≤ G.cyclomaticNumber) (C : SimpleCycle G) :
    ∃ w ∈ cycleVertSet G, w ∉ C.vertSet := by
  by_contra! hsub
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hu : u ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr (Walk.start_mem_support _)
  have hu_cyc : u ∈ cycleVertSet G := mem_cycleVertSet_iff.mpr ⟨_, hu⟩
  have hacyc : (G.induce ({u}ᶜ : Set V)).IsAcyclic := by
    intro x p hp
    let C' := SimpleCycle.ofWalk (p.map (Embedding.induce _).toHom) (hp.map Subtype.val_injective)
    have hxC' : x.1 ∈ C'.vertSet := (SimpleCycle.mem_vertSet_ofWalk_iff _ _).mpr
      ((Walk.support_map _ p).symm ▸ List.mem_map.mpr ⟨x, Walk.start_mem_support _, rfl⟩)
    have hx_sub : x.1 ∈ (SimpleCycle.ofWalk c hc).vertSet :=
      hsub x.1 (mem_cycleVertSet_iff.mpr ⟨C', hxC'⟩)
    have hnot_disj : ¬ Disjoint C'.vertSet (SimpleCycle.ofWalk c hc).vertSet :=
      Set.not_disjoint_iff.mpr ⟨x.1, hxC', hx_sub⟩
    have heq : C' = SimpleCycle.ofWalk c hc := by
      by_contra hne; exact hnot_disj ((pairwiseDisjointCycles_iff.mp hdisj) C' _ hne)
    have hu_in : u ∈ C'.vertSet := heq ▸ hu
    obtain ⟨e, he, hue⟩ := C'.mem_vertSet_iff.mp hu_in
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at he
    obtain ⟨e', _, rfl⟩ := he
    obtain ⟨z, _, hzu⟩ := Sym2.mem_map.mp hue
    exact z.2 hzu
  have _ : Fintype ({u}ᶜ : Set V) := Fintype.ofFinite _
  have hc0 : (G.induce ({u}ᶜ : Set V)).cyclomaticNumber = 0 :=
    (G.induce ({u}ᶜ : Set V)).cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc
  have heq1 := hc_ge2 u hu_cyc
  omega

private lemma cycleType_of_isPLowerOptimal_aux : ∀ (n : ℕ) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain), G.cyclomaticNumber ≤ n →
    IsPLowerOptimal φ → ∀ C : SimpleCycle G, cycleType φ C = .typeA := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ φ hle _ C
    have hacyc := G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp (Nat.le_zero.mp hle)
    obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
    exact absurd hc (hacyc _)
  | succ n ih =>
    intro V _ G _ φ hle hL C
    have h1 : 1 ≤ G.cyclomaticNumber := one_le_cyclomaticNumber_of_not_isAcyclic G fun hacyc ↦ by
      obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
      exact hacyc _ hc
    by_cases hc1 : G.cyclomaticNumber = 1
    · exact (lemma_3_6 φ hc1 C).1 hL
    · have h2 : 2 ≤ G.cyclomaticNumber := by omega
      have hdisj := pairwiseDisjointCycles_of_isPLowerOptimal hL
      have hcw : ∀ w ∈ cycleVertSet G, ∀ [Fintype ({w}ᶜ : Set V)],
          G.cyclomaticNumber = (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 1 :=
        fun w hw _ ↦ (lemma_3_4_a φ hw hL).2.2.1
      obtain ⟨w, hw, hw_not⟩ :=
        exists_mem_cycleVertSet_not_mem_of_two_le_cyclomaticNumber_of_disj hdisj hcw h2 C
      have _ : Fintype ({w}ᶜ : Set V) := Fintype.ofFinite _
      have h34 := lemma_3_4_a φ hw hL
      have hc_H : (G.induce ({w}ᶜ : Set V)).cyclomaticNumber ≤ n := by omega
      obtain ⟨C', _, hC'⟩ := cycleType_induce_of_subset φ (s := ({w}ᶜ : Set V)) (C := C)
        fun z hz hzw ↦ hw_not (hzw ▸ hz)
      exact hC'.symm.trans (ih (unitGainInduce φ ({w}ᶜ : Set V)) hc_H h34.2.1 C')

private lemma cycleType_of_isPUpperOptimal_aux : ∀ (n : ℕ) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain), G.cyclomaticNumber ≤ n →
    IsPUpperOptimal φ → ∀ C : SimpleCycle G, cycleType φ C = .typeC := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ φ hle _ C
    have hacyc := G.cyclomaticNumber_eq_zero_iff_isAcyclic.mp (Nat.le_zero.mp hle)
    obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
    exact absurd hc (hacyc _)
  | succ n ih =>
    intro V _ G _ φ hle hU C
    have h1 : 1 ≤ G.cyclomaticNumber := one_le_cyclomaticNumber_of_not_isAcyclic G fun hacyc ↦ by
      obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
      exact hacyc _ hc
    by_cases hc1 : G.cyclomaticNumber = 1
    · exact (lemma_3_6 φ hc1 C).2 hU
    · have h2 : 2 ≤ G.cyclomaticNumber := by omega
      have hdisj := pairwiseDisjointCycles_of_isPUpperOptimal hU
      have hcw : ∀ w ∈ cycleVertSet G, ∀ [Fintype ({w}ᶜ : Set V)],
          G.cyclomaticNumber = (G.induce ({w}ᶜ : Set V)).cyclomaticNumber + 1 :=
        fun w hw _ ↦ (lemma_3_4_b φ hw hU).2.2.1
      obtain ⟨w, hw, hw_not⟩ :=
        exists_mem_cycleVertSet_not_mem_of_two_le_cyclomaticNumber_of_disj hdisj hcw h2 C
      have _ : Fintype ({w}ᶜ : Set V) := Fintype.ofFinite _
      have h34 := lemma_3_4_b φ hw hU
      have hc_H : (G.induce ({w}ᶜ : Set V)).cyclomaticNumber ≤ n := by omega
      obtain ⟨C', _, hC'⟩ := cycleType_induce_of_subset φ (s := ({w}ᶜ : Set V)) (C := C)
        fun z hz hzw ↦ hw_not (hzw ▸ hz)
      exact hC'.symm.trans (ih (unitGainInduce φ ({w}ᶜ : Set V)) hc_H h34.2.1 C')

/-- Every cycle of a `p`-lower optimal complex unit gain graph is of Type A. -/
theorem cycleType_eq_typeA_of_isPLowerOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hL : IsPLowerOptimal φ) (C : SimpleCycle G) :
    cycleType φ C = .typeA :=
  cycleType_of_isPLowerOptimal_aux G.cyclomaticNumber φ le_rfl hL C

/-- Every cycle of a `p`-upper optimal complex unit gain graph is of Type C. -/
theorem cycleType_eq_typeC_of_isPUpperOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hU : IsPUpperOptimal φ) (C : SimpleCycle G) :
    cycleType φ C = .typeC :=
  cycleType_of_isPUpperOptimal_aux G.cyclomaticNumber φ le_rfl hU C

/-- Every cycle of an `n`-lower optimal complex unit gain graph is of Type A. -/
theorem cycleType_eq_typeA_of_isNLowerOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hL : IsNLowerOptimal φ) (C : SimpleCycle G) :
    cycleType φ C = .typeA :=
  (cycleType_neg_eq_typeA_iff φ C).mp
    (cycleType_eq_typeA_of_isPLowerOptimal ((isNLowerOptimal_iff_isPLowerOptimal_neg φ).mp hL) C)

/-- Every cycle of an `n`-upper optimal complex unit gain graph is of Type D. -/
theorem cycleType_eq_typeD_of_isNUpperOptimal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {φ : G.UnitGain} (hU : IsNUpperOptimal φ) (C : SimpleCycle G) :
    cycleType φ C = .typeD :=
  (cycleType_neg_eq_typeC_iff φ C).mp
    (cycleType_eq_typeC_of_isPUpperOptimal ((isNUpperOptimal_iff_isPUpperOptimal_neg φ).mp hU) C)

end UnicyclicAndCycleTypeForcing

end Papers.arxiv_2108_01443
