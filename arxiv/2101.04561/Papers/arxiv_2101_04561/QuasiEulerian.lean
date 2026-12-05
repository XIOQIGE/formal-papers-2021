module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateja Šajna, Andrew Wagner, "Covering
   hypergraphs are eulerian", arXiv:2101.04561 (v1), https://arxiv.org/abs/2101.04561. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04561.Defs

import Papers.arxiv_2101_04561.IncidenceGraph

import PaperLib.Combinatorics.Graph.CycleMatroid
import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Existence of Euler Incidence Subgraphs and Quasi-Eulerianity for Covering 3-Hypergraphs

This module proves that every covering `3`-hypergraph `H` with at least two edges admits a
spanning subgraph `G'` of `H.leviGraph` in which every `e`-vertex has degree `2` and every
`v`-vertex has even degree (`IsEulerIncidenceSubgraph H G'`), and hence is quasi-eulerian
(`cor:quasieuleriancovering`), using only standard Lean axioms.

## Main declarations

- `exists_isEulerIncidenceSubgraph_of_isCovering`: every covering `3`-hypergraph `H` with
  `2 ≤ #H.edges` admits `G' : SimpleGraph (H.verts ⊕ H.edges)` satisfying
  `IsEulerIncidenceSubgraph H G'`.
- `covering3_isQuasiEulerian`: every covering `3`-hypergraph `H` with `2 ≤ #H.edges` is
  quasi-eulerian (`[BS2, Cor 5.3]`).

## Source correspondence

- `CoveringPaper.tex`:
  - Section 4.1 (``, L172):
    `exists_isEulerIncidenceSubgraph_of_isCovering`, `covering3_isQuasiEulerian`.
-/

public section

namespace Papers.arxiv_2101_04561

open scoped Finset Graph Matroid
open Set

section ExcludedGraph

variable {V E : Type*}

/-- Subgraph of `H.leviGraph` obtained by omitting, for each edge `e`, the incidence to `d e`. -/
private def excludedGraph (H : MultiHypergraph V E)
    (d : H.edges → H.verts) : SimpleGraph (H.verts ⊕ H.edges) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v.1 ∈ H.inc e.1 ∧ v ≠ d e
    | Sum.inr e, Sum.inl v => v.1 ∈ H.inc e.1 ∧ v ≠ d e
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma excludedGraph_le_leviGraph (H : MultiHypergraph V E)
    (d : H.edges → H.verts) : excludedGraph H d ≤ H.leviGraph := by
  intro x y hxy
  rcases x with v | e <;> rcases y with w | f
  · exact False.elim hxy
  · exact hxy.1
  · exact hxy.1
  · exact False.elim hxy

private def excludedNeighborInrEquiv (H : MultiHypergraph V E)
    (d : H.edges → H.verts) (e : H.edges) :
    ↥((excludedGraph H d).neighborSet (Sum.inr e)) ≃
      {v : H.verts // v.1 ∈ H.inc e.1 ∧ v ≠ d e} where
  toFun
    | ⟨Sum.inl v, hv⟩ => ⟨v, hv⟩
    | ⟨Sum.inr _, h⟩ => False.elim h
  invFun v := ⟨Sum.inl v.1, v.2⟩
  left_inv
    | ⟨Sum.inl _, _⟩ => rfl
    | ⟨Sum.inr _, h⟩ => False.elim h
  right_inv _ := rfl

private def excludedNeighborInlEquiv (H : MultiHypergraph V E)
    (d : H.edges → H.verts) (v : H.verts) :
    ↥((excludedGraph H d).neighborSet (Sum.inl v)) ≃
      {e : H.edges // v.1 ∈ H.inc e.1 ∧ v ≠ d e} where
  toFun
    | ⟨Sum.inr e, he⟩ => ⟨e, he⟩
    | ⟨Sum.inl _, h⟩ => False.elim h
  invFun e := ⟨Sum.inr e.1, e.2⟩
  left_inv
    | ⟨Sum.inr _, _⟩ => rfl
    | ⟨Sum.inl _, h⟩ => False.elim h
  right_inv _ := rfl

private lemma ncard_neighborSet_excludedGraph_inr (H : MultiHypergraph V E)
    (hU : H.IsUniform 3) (d : H.edges → H.verts)
    (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1) (e : H.edges) :
    ((excludedGraph H d).neighborSet (Sum.inr e)).ncard = 2 := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (excludedNeighborInrEquiv H d e),
    Nat.card_eq_fintype_card]
  have heq : Fintype.card {v : H.verts // v.1 ∈ H.inc e.1 ∧ v ≠ d e} =
      #((H.inc e.1).erase (d e).1) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv1, hv2⟩ ↦
          ⟨v.1, Finset.mem_erase.mpr ⟨fun h ↦ hv2 (Subtype.ext h), hv1⟩⟩
        invFun := fun ⟨u, hu⟩ ↦
          ⟨⟨u, H.inc_subset_verts e.2 (Finset.mem_of_mem_erase hu)⟩,
            (Finset.mem_erase.mp hu).2,
            fun h ↦ (Finset.mem_erase.mp hu).1 (congrArg Subtype.val h)⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Finset.card_erase_of_mem (hd e), hU e.1 e.2]

private noncomputable def degInl (H : MultiHypergraph V E)
    (d : H.edges → H.verts) (v : H.verts) : ℕ :=
  ((excludedGraph H d).neighborSet (Sum.inl v)).ncard

private lemma degInl_eq_card_filter [DecidableEq V]
    (H : MultiHypergraph V E) (d : H.edges → H.verts) (v : H.verts) :
    degInl H d v =
      #(Finset.univ.filter (fun e : H.edges ↦ v.1 ∈ H.inc e.1 ∧ v ≠ d e)) := by
  rw [degInl, ← Nat.card_coe_set_eq, Nat.card_congr (excludedNeighborInlEquiv H d v),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma isEulerIncidenceSubgraph_excludedGraph (H : MultiHypergraph V E)
    (hU : H.IsUniform 3) (d : H.edges → H.verts)
    (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1)
    (heven : ∀ v : H.verts, Even (degInl H d v)) :
    IsEulerIncidenceSubgraph H (excludedGraph H d) := by
  rw [isEulerIncidenceSubgraph_def]
  exact ⟨excludedGraph_le_leviGraph H d,
    ncard_neighborSet_excludedGraph_inr H hU d hd, heven⟩

private noncomputable def oddVerts (H : MultiHypergraph V E)
    (d : H.edges → H.verts) : Finset H.verts :=
  @Finset.filter H.verts (fun v ↦ Odd (degInl H d v)) (Classical.decPred _) Finset.univ

@[simp]
private lemma mem_oddVerts_iff {H : MultiHypergraph V E} {d : H.edges → H.verts}
    {v : H.verts} : v ∈ oddVerts H d ↔ Odd (degInl H d v) := by
  simp [oddVerts]

private lemma sum_degInl_eq (H : MultiHypergraph V E) (hU : H.IsUniform 3)
    (d : H.edges → H.verts) (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1) :
    ∑ v : H.verts, degInl H d v = 2 * #H.edges := by
  classical
  have h1 : ∀ v : H.verts, degInl H d v =
      ∑ e : H.edges, if v.1 ∈ H.inc e.1 ∧ v ≠ d e then 1 else 0 := by
    intro v
    rw [degInl_eq_card_filter, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e : H.edges,
      (∑ v : H.verts, if v.1 ∈ H.inc e.1 ∧ v ≠ d e then 1 else 0) = 2 := by
    intro e
    have heq : (∑ v : H.verts, if v.1 ∈ H.inc e.1 ∧ v ≠ d e then 1 else 0) =
        Fintype.card {v : H.verts // v.1 ∈ H.inc e.1 ∧ v ≠ d e} := by
      rw [← Finset.card_filter, Fintype.card_subtype]
    rw [heq, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (excludedNeighborInrEquiv H d e), Nat.card_coe_set_eq]
    exact ncard_neighborSet_excludedGraph_inr H hU d hd e
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma even_sum_iff_even_card_inter {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℕ) (ht : ∀ x, x ∈ t ↔ Odd (f x)) :
    Even (∑ x ∈ s, f x) ↔ Even #(s ∩ t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    by_cases ha : a ∈ t
    · have hins : insert a s ∩ t = insert a (s ∩ t) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, hx⟩ ↦ h.elim Or.inl (fun h ↦ Or.inr ⟨h, hx⟩),
          fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ ha⟩) (fun ⟨h, hx⟩ ↦ ⟨Or.inr h, hx⟩)⟩
      have haNotEven : ¬ Even (f a) := Nat.not_even_iff_odd.mpr ((ht a).mp ha)
      rw [hins, Finset.card_insert_of_notMem (fun h ↦ has (Finset.mem_inter.mp h).1),
        Nat.even_add, Nat.even_add_one, ih]
      tauto
    · have hins : insert a s ∩ t = s ∩ t := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, hx⟩ ↦ ⟨h.resolve_left (fun h' ↦ ha (h' ▸ hx)), hx⟩,
          fun ⟨h, hx⟩ ↦ ⟨Or.inr h, hx⟩⟩
      have haEven : Even (f a) :=
        (Nat.even_or_odd (f a)).resolve_right (fun h ↦ ha ((ht a).mpr h))
      rw [hins, Nat.even_add, ih]
      tauto

private lemma even_card_oddVerts (H : MultiHypergraph V E) (hU : H.IsUniform 3)
    (d : H.edges → H.verts) (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1) :
    Even #(oddVerts H d) := by
  classical
  have hsum : Even (∑ v : H.verts, degInl H d v) := by
    rw [sum_degInl_eq H hU d hd]
    exact ⟨#H.edges, by ring⟩
  rw [← Finset.univ_inter (oddVerts H d)]
  exact (even_sum_iff_even_card_inter Finset.univ (oddVerts H d) (degInl H d)
    (fun _ ↦ mem_oddVerts_iff)).mp hsum

end ExcludedGraph

section CaseThreeVerts

variable {V E : Type*}

private lemma inc_eq_verts_of_card_eq_three {H : MultiHypergraph V E}
    (hU : H.IsUniform 3) (hv3 : #H.verts = 3) (e : H.edges) :
    H.inc e.1 = H.verts := by
  apply Finset.eq_of_subset_of_card_le (H.inc_subset_verts e.2)
  rw [hU e.1 e.2, hv3]

private lemma exists_eulerIncidence_of_card_verts_eq_three
    {H : MultiHypergraph V E} (hH : IsCovering H 3) (hE : 2 ≤ #H.edges)
    (hv3 : #H.verts = 3) :
    ∃ G' : SimpleGraph (H.verts ⊕ H.edges), IsEulerIncidenceSubgraph H G' := by
  classical
  have hinc : ∀ e : H.edges, H.inc e.1 = H.verts :=
    inc_eq_verts_of_card_eq_three hH.isUniform hv3
  by_cases hEven : Even #H.edges
  · obtain ⟨v₀_val, hv₀⟩ := hH.verts_nonempty
    let v₀ : H.verts := ⟨v₀_val, hv₀⟩
    let d : H.edges → H.verts := fun _ ↦ v₀
    refine ⟨excludedGraph H d, isEulerIncidenceSubgraph_excludedGraph H hH.isUniform d ?_ ?_⟩
    · intro e; rw [hinc e]; exact hv₀
    · intro v
      rw [degInl_eq_card_filter]
      by_cases hv : v = v₀
      · subst hv
        have hemp :
            Finset.univ.filter (fun e : H.edges ↦ v₀.1 ∈ H.inc e.1 ∧ v₀ ≠ d e) = ∅ := by
          ext e; simp [d]
        rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
      · have hall : Finset.univ.filter (fun e : H.edges ↦ v.1 ∈ H.inc e.1 ∧ v ≠ d e) =
            Finset.univ := by
          ext e; simp [d, hinc e, v.2, hv]
        rw [hall, Finset.card_univ, Fintype.card_coe]; exact hEven
  · have hOdd : Odd #H.edges := Nat.not_even_iff_odd.mp hEven
    have heV : H.verts ≃ Fin 3 :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hv3])
    let v₀ : H.verts := heV.symm 0
    let v₁ : H.verts := heV.symm 1
    let v₂ : H.verts := heV.symm 2
    have h01 : v₀ ≠ v₁ := heV.symm.injective.ne (by decide)
    have h02 : v₀ ≠ v₂ := heV.symm.injective.ne (by decide)
    have h12 : v₁ ≠ v₂ := heV.symm.injective.ne (by decide)
    obtain ⟨e₁_val, he₁, e₂_val, he₂, hene⟩ := Finset.one_lt_card.mp (by omega : 1 < #H.edges)
    let e₁ : H.edges := ⟨e₁_val, he₁⟩
    let e₂ : H.edges := ⟨e₂_val, he₂⟩
    have he12 : e₁ ≠ e₂ := fun h ↦ hene (congrArg Subtype.val h)
    let d : H.edges → H.verts :=
      fun e ↦ if e = e₁ then v₁ else if e = e₂ then v₂ else v₀
    refine ⟨excludedGraph H d, isEulerIncidenceSubgraph_excludedGraph H hH.isUniform d ?_ ?_⟩
    · intro e; rw [hinc e]; exact (d e).2
    · intro v
      rw [degInl_eq_card_filter]
      have hcard_even : Even (#H.edges - 1) := by obtain ⟨k, hk⟩ := hOdd; exact ⟨k, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, v = heV.symm j :=
        ⟨heV v, (heV.symm_apply_apply v).symm⟩
      subst hj
      fin_cases j
      · have hfilt : Finset.univ.filter (fun e : H.edges ↦ v₀.1 ∈ H.inc e.1 ∧ v₀ ≠ d e) =
            {e₁, e₂} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc e, v₀.2,
            Finset.mem_insert, Finset.mem_singleton, d]
          split_ifs with h1 h2
          · subst h1; simp [h01]
          · subst h2; simp [h02]
          · simp [h1, h2]
        change Even #(Finset.univ.filter (fun e : H.edges ↦ v₀.1 ∈ H.inc e.1 ∧ v₀ ≠ d e))
        rw [hfilt, Finset.card_pair he12]; exact ⟨1, rfl⟩
      · have hfilt : Finset.univ.filter (fun e : H.edges ↦ v₁.1 ∈ H.inc e.1 ∧ v₁ ≠ d e) =
            Finset.univ.erase e₁ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc e, v₁.2,
            Finset.mem_erase, d]
          split_ifs with h1 h2
          · subst h1; simp
          · subst h2; simp [he12.symm, h12]
          · simp [h1, h01.symm]
        change Even #(Finset.univ.filter (fun e : H.edges ↦ v₁.1 ∈ H.inc e.1 ∧ v₁ ≠ d e))
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ e₁), Finset.card_univ,
          Fintype.card_coe]
        exact hcard_even
      · have hfilt : Finset.univ.filter (fun e : H.edges ↦ v₂.1 ∈ H.inc e.1 ∧ v₂ ≠ d e) =
            Finset.univ.erase e₂ := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc e, v₂.2,
            Finset.mem_erase, d]
          split_ifs with h1 h2
          · subst h1; simp [he12, h12.symm]
          · subst h2; simp
          · simp [h2, h02.symm]
        change Even #(Finset.univ.filter (fun e : H.edges ↦ v₂.1 ∈ H.inc e.1 ∧ v₂ ≠ d e))
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ e₂), Finset.card_univ,
          Fintype.card_coe]
        exact hcard_even

end CaseThreeVerts

section CrossingBound

variable {V E C : Type*}

private lemma sum_sq_le_of_bounds (S : Finset C) (f : C → ℕ) (n : ℕ)
    (h1 : ∀ i ∈ S, 1 ≤ f i) (hsum : ∑ i ∈ S, f i = n) (hle : #S ≤ n) :
    (#S - 1) * (#S + 2 * (n - #S)) ≤ ∑ i ∈ S, f i * (n - f i) := by
  classical
  let k := #S
  let d := n - k
  have hn_eq : n = k + d := (Nat.add_sub_cancel' hle).symm
  have hup : ∀ i ∈ S, f i ≤ d + 1 := by
    intro i hi
    have hrest : k - 1 ≤ ∑ j ∈ S.erase i, f j := by
      have h1sum : ∑ j ∈ S.erase i, 1 ≤ ∑ j ∈ S.erase i, f j :=
        Finset.sum_le_sum fun j hj ↦ h1 j (Finset.mem_of_mem_erase hj)
      simpa [Finset.card_erase_of_mem hi] using h1sum
    have hsplit : f i + ∑ j ∈ S.erase i, f j = n := by
      rw [← Finset.add_sum_erase S f hi] at hsum
      exact hsum
    omega
  have hterm : ∀ i ∈ S, f i * f i + (d + 1) ≤ (d + 2) * f i := by
    intro i hi
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (h1 i hi)
    have hle_b : a + 1 ≤ d + 1 := ha ▸ hup i hi
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hle_b
    have hid : (a + 1) * (a + 1) + (a + 1 + b) + a * b = (a + 1 + b + 1) * (a + 1) := by ring
    have hd1 : d + 1 = a + 1 + b := by omega
    have hd2 : d + 2 = a + 1 + b + 1 := by omega
    rw [ha, hd1, hd2, ← hid]
    exact Nat.le_add_right _ _
  have hsum_term : ∑ i ∈ S, f i * f i + k * (d + 1) ≤ (d + 2) * n := by
    have hle_sum : ∑ i ∈ S, (f i * f i + (d + 1)) ≤ ∑ i ∈ S, (d + 2) * f i :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum] at hle_sum
    exact hle_sum
  have hP_sum : ∑ i ∈ S, f i * (n - f i) + ∑ i ∈ S, f i * f i = n * n := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ i ∈ S, f i * (n - f i) + f i * f i = f i * n := by
      intro i hi
      have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨i, hi⟩
      have hfi_le : f i ≤ n := by have := hup i hi; omega
      rw [← Nat.mul_add, Nat.sub_add_cancel hfi_le]
    rw [Finset.sum_congr rfl heach, ← Finset.sum_mul, hsum]
  by_cases hk0 : k = 0
  · simp [k] at hk0; simp [hk0]
  · obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
    have hk_eq : k = k₁ + 1 := by omega
    have hsub : k - 1 = k₁ := by omega
    change (k - 1) * (k + 2 * d) ≤ ∑ i ∈ S, f i * (n - f i)
    rw [hsub, hk_eq]
    have hn1 : n = k₁ + 1 + d := by omega
    have hsum_term' : ∑ i ∈ S, f i * f i + (k₁ + 1) * (d + 1) ≤ (d + 2) * (k₁ + 1 + d) := by
      simpa only [k, hk_eq, hn1] using hsum_term
    have hP_sum' : ∑ i ∈ S, f i * (n - f i) + ∑ i ∈ S, f i * f i =
        (k₁ + 1 + d) * (k₁ + 1 + d) := by
      simpa only [hn1] using hP_sum
    have hident : (k₁ + 1 + d) * (k₁ + 1 + d) + (k₁ + 1) * (d + 1) =
        k₁ * (k₁ + 1 + 2 * d) + (d + 2) * (k₁ + 1 + d) := by ring
    omega

private lemma crossing_bound {H : MultiHypergraph V E} (hH : IsCovering H 3)
    (hn4 : 4 ≤ #H.verts) (κ : H.verts → C) :
    (Set.range κ).ncard - 1 ≤
      Nat.card {e : H.edges // ∃ x y : H.verts,
        x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1 ∧ κ x ≠ κ y} := by
  classical
  let S : Finset C := Finset.univ.image κ
  let crossEdges : Finset H.edges :=
    Finset.univ.filter (fun e : H.edges ↦ ∃ x y : H.verts,
      x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1 ∧ κ x ≠ κ y)
  have hS_ncard : (Set.range κ).ncard = #S := by
    have hcoe : (S : Set C) = Set.range κ := by
      simp [S]
    rw [← hcoe, Set.ncard_coe_finset]
  have hc_card : Nat.card {e : H.edges // ∃ x y : H.verts,
      x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1 ∧ κ x ≠ κ y} = #crossEdges := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hS_ncard, hc_card]
  by_cases hk1 : #S ≤ 1
  · omega
  have hk2 : 2 ≤ #S := by omega
  let n : ℕ := #H.verts
  have hk_le_n : #S ≤ n := by
    calc #S ≤ #(Finset.univ : Finset H.verts) := Finset.card_image_le
      _ = n := Fintype.card_coe H.verts
  let Vpart : C → Finset H.verts := fun i ↦ Finset.univ.filter (fun v ↦ κ v = i)
  have h1 : ∀ i ∈ S, 1 ≤ #(Vpart i) := by
    intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨v, by simp [Vpart]⟩
  have hdisj : (S : Set C).PairwiseDisjoint Vpart := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [Vpart, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have huniv_eq : S.biUnion Vpart = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Vpart, Finset.mem_filter, true_and,
      iff_true]
    exact ⟨κ v, Finset.mem_image_of_mem κ (Finset.mem_univ v), rfl⟩
  have hsum : ∑ i ∈ S, #(Vpart i) = n := by
    rw [← Finset.card_biUnion hdisj, huniv_eq, Finset.card_univ, Fintype.card_coe]
  let P : Finset (H.verts × H.verts) := Finset.univ.filter (fun p ↦ κ p.1 ≠ κ p.2)
  have hP_eq : #P = ∑ i ∈ S, #(Vpart i) * (n - #(Vpart i)) := by
    let Q : C → Finset (H.verts × H.verts) :=
      fun i ↦ Vpart i ×ˢ Finset.univ.filter (fun v ↦ κ v ≠ i)
    have hQdisj : (S : Set C).PairwiseDisjoint Q := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      simp only [Q, Finset.mem_product, Vpart, Finset.mem_filter, Finset.mem_univ,
        true_and] at hpi hpj
      exact hij (hpi.1.symm.trans hpj.1)
    have hPQ : P = S.biUnion Q := by
      ext p
      simp only [P, Q, Vpart, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_product]
      constructor
      · intro hp
        exact ⟨κ p.1, Finset.mem_image_of_mem κ (Finset.mem_univ p.1), rfl, hp.symm⟩
      · rintro ⟨i, _, rfl, hp2⟩
        exact hp2.symm
    rw [hPQ, Finset.card_biUnion hQdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_product]
    have hcompl : #(Finset.univ.filter (fun v : H.verts ↦ κ v ≠ i)) = n - #(Vpart i) := by
      have hpart : #(Vpart i) + #(Finset.univ.filter (fun v : H.verts ↦ κ v ≠ i)) = n := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
      omega
    rw [hcompl]
  have hP_lb : (#S - 1) * (#S + 2 * (n - #S)) ≤ #P := by
    rw [hP_eq]
    exact sum_sq_le_of_bounds S (fun i ↦ #(Vpart i)) n h1 hsum hk_le_n
  let Pe : H.edges → Finset (H.verts × H.verts) := fun e ↦
    Finset.univ.filter (fun p ↦ p.1.1 ∈ H.inc e.1 ∧ p.2.1 ∈ H.inc e.1 ∧ κ p.1 ≠ κ p.2)
  have hP_sub : P ⊆ crossEdges.biUnion Pe := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1.1 ≠ p.2.1 := fun h ↦ hp (congrArg κ (Subtype.ext h))
    obtain ⟨e, he, hu, hv⟩ := hH.exists_edge_pair p.1.2 p.2.2 hne
    refine Finset.mem_biUnion.mpr ⟨⟨e, he⟩, ?_, ?_⟩
    · simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.1, p.2, hu, hv, hp⟩
    · simp only [Pe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu, hv, hp⟩
  let Ve : H.edges → Finset H.verts := fun e ↦ Finset.univ.filter (fun v ↦ v.1 ∈ H.inc e.1)
  have hVe_card : ∀ e : H.edges, #(Ve e) = 3 := by
    intro e
    have heq : #(Ve e) = #(H.inc e.1) := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨⟨u, H.inc_subset_verts e.2 hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [heq, hH.isUniform e.1 e.2]
  have hPe_le_six : ∀ e : H.edges, #(Pe e) ≤ 6 := by
    intro e
    let De : Finset (H.verts × H.verts) := (Ve e).image (fun v ↦ (v, v))
    have hDe_card : #De = 3 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), hVe_card e]
    have hdisj_e : Disjoint (Pe e) De := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Pe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp2
      exact hp1.2.2 rfl
    have hunion_sub : Pe e ∪ De ⊆ Ve e ×ˢ Ve e := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · simp only [Pe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
        simp only [Finset.mem_product, Ve, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp1.1, hp1.2.1⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp2
        exact Finset.mem_product.mpr ⟨hv, hv⟩
    have hsum_le : #(Pe e) + 3 ≤ 9 := by
      calc #(Pe e) + 3 = #(Pe e) + #De := by rw [hDe_card]
        _ = #(Pe e ∪ De) := (Finset.card_union_of_disjoint hdisj_e).symm
        _ ≤ #(Ve e ×ˢ Ve e) := Finset.card_le_card hunion_sub
        _ = 9 := by rw [Finset.card_product, hVe_card e]
    omega
  have hP_ub_six : #P ≤ 6 * #crossEdges := by
    calc #P ≤ #(crossEdges.biUnion Pe) := Finset.card_le_card hP_sub
      _ ≤ ∑ e ∈ crossEdges, #(Pe e) := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ crossEdges, 6 := Finset.sum_le_sum fun e _ ↦ hPe_le_six e
      _ = 6 * #crossEdges := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  by_cases hk_eq2 : #S = 2
  · obtain ⟨i₁, i₂, hi12, hS_eq⟩ := Finset.card_eq_two.mp hk_eq2
    have hPe_le_four : ∀ e : H.edges, #(Pe e) ≤ 4 := by
      intro e
      let A := (Ve e).filter (fun v ↦ κ v = i₁)
      let B := (Ve e).filter (fun v ↦ κ v = i₂)
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        simp only [A, B, Finset.mem_filter] at hvA hvB
        exact hi12 (hvA.2.symm.trans hvB.2)
      have hAB_eq : A ∪ B = Ve e := by
        ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
        have hkS : κ v ∈ S := Finset.mem_image_of_mem κ (Finset.mem_univ v)
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hkS
        exact hkS.elim (fun h ↦ Or.inl ⟨hv, h⟩) (fun h ↦ Or.inr ⟨hv, h⟩)
      have hAB_sum : #A + #B = 3 := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_eq, hVe_card e]
      have hPe_sub : Pe e ⊆ (A ×ˢ B) ∪ (B ×ˢ A) := by
        intro p hp
        simp only [Pe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp1 : p.1 ∈ Ve e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩
        have hp2 : p.2 ∈ Ve e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩
        have hk1S : κ p.1 ∈ S := Finset.mem_image_of_mem κ (Finset.mem_univ p.1)
        have hk2S : κ p.2 ∈ S := Finset.mem_image_of_mem κ (Finset.mem_univ p.2)
        rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hk1S hk2S
        rcases hk1S with h1' | h1' <;> rcases hk2S with h2' | h2'
        · exact False.elim (hp.2.2 (h1'.trans h2'.symm))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hp1, h1'⟩, Finset.mem_filter.mpr ⟨hp2, h2'⟩⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hp1, h1'⟩, Finset.mem_filter.mpr ⟨hp2, h2'⟩⟩))
        · exact False.elim (hp.2.2 (h1'.trans h2'.symm))
      have hle_prod : #(Pe e) ≤ #A * #B + #B * #A := by
        calc #(Pe e) ≤ #((A ×ˢ B) ∪ (B ×ˢ A)) := Finset.card_le_card hPe_sub
          _ ≤ #(A ×ˢ B) + #(B ×ˢ A) := Finset.card_union_le _ _
          _ = #A * #B + #B * #A := by rw [Finset.card_product, Finset.card_product]
      have hB : #B = 3 - #A := by omega
      rw [hB] at hle_prod
      rcases (show #A = 0 ∨ #A = 1 ∨ #A = 2 ∨ #A = 3 by omega) with h | h | h | h <;>
        (rw [h] at hle_prod; exact hle_prod.trans (by decide))
    have hP_ub_four : #P ≤ 4 * #crossEdges := by
      calc #P ≤ #(crossEdges.biUnion Pe) := Finset.card_le_card hP_sub
        _ ≤ ∑ e ∈ crossEdges, #(Pe e) := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ crossEdges, 4 := Finset.sum_le_sum fun e _ ↦ hPe_le_four e
        _ = 4 * #crossEdges := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h6le : 6 ≤ (#S - 1) * (#S + 2 * (n - #S)) := by rw [hk_eq2]; omega
    omega
  · have hk3 : 3 ≤ #S := by omega
    by_cases hk_lt_n : #S < n
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk3
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' hk_lt_n
      have h6lt : 6 * (#S - 2) < (#S - 1) * (#S + 2 * (n - #S)) := by
        rw [(by omega : #S - 1 = m + 2), (by omega : #S - 2 = m + 1),
          (by omega : #S + 2 * (n - #S) = m + 5 + 2 * d')]
        have hcalc : (m + 2) * (m + 5 + 2 * d') =
            6 * (m + 1) + (m * m + m + 4 + 2 * (m + 2) * d') := by ring
        omega
      omega
    · have hk_eq_n : #S = n := le_antisymm hk_le_n (Nat.le_of_not_lt hk_lt_n)
      by_cases hn5 : 5 ≤ n
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ #S)
        have h6lt : 6 * (#S - 2) < (#S - 1) * (#S + 2 * (n - #S)) := by
          rw [(by omega : #S - 1 = m + 4), (by omega : #S - 2 = m + 3),
            (by omega : #S + 2 * (n - #S) = m + 5)]
          have hcalc : (m + 4) * (m + 5) = 6 * (m + 3) + (m * m + 3 * m + 2) := by ring
          omega
        omega
      · have hn4_eq : n = 4 := by omega
        have hk4 : #S = 4 := by omega
        have h12le : 12 ≤ #P := by simpa [hk4, hn4_eq] using hP_lb
        by_contra! hlt_three
        rcases (show #crossEdges = 0 ∨ #crossEdges = 1 ∨ #crossEdges = 2 by omega) with
            hc0 | hc1 | hc2_eq
        · rw [hc0] at hP_ub_six; omega
        · rw [hc1] at hP_ub_six; omega
        · obtain ⟨e₁, e₂, he12, hc_eq⟩ := Finset.card_eq_two.mp hc2_eq
          have hP_sub2 : P ⊆ Pe e₁ ∪ Pe e₂ := by
            intro p hp; have hmem := hP_sub hp; rw [hc_eq] at hmem; simpa using hmem
          have hinter_ge2 : 2 ≤ #(H.inc e₁.1 ∩ H.inc e₂.1) := by
            have hunion_le4 : #(H.inc e₁.1 ∪ H.inc e₂.1) ≤ 4 :=
              (Finset.card_le_card (Finset.union_subset
                (H.inc_subset_verts e₁.2) (H.inc_subset_verts e₂.2))).trans hn4_eq.le
            have hadd := Finset.card_union_add_card_inter (H.inc e₁.1) (H.inc e₂.1)
            rw [hH.isUniform e₁.1 e₁.2, hH.isUniform e₂.1 e₂.2] at hadd
            omega
          obtain ⟨x_val, hx_mem, y_val, hy_mem, hxy⟩ := Finset.one_lt_card.mp hinter_ge2
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx_mem
          obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy_mem
          let x : H.verts := ⟨x_val, H.inc_subset_verts e₁.2 hx1⟩
          let y : H.verts := ⟨y_val, H.inc_subset_verts e₁.2 hy1⟩
          have hinj : Function.Injective κ := by
            have hcard_eq : #(Finset.univ.image κ) = #(Finset.univ : Finset H.verts) := by
              rw [Finset.card_univ, Fintype.card_coe]; exact hk_eq_n
            exact fun a b hab ↦
              Finset.card_image_iff.mp hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
          have hκxy : κ x ≠ κ y := fun h ↦ hxy (congrArg Subtype.val (hinj h))
          have hmem_inter : (x, y) ∈ Pe e₁ ∩ Pe e₂ := by
            simp only [Pe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨hx1, hy1, hκxy⟩, ⟨hx2, hy2, hκxy⟩⟩
          have hinter_pos : 1 ≤ #(Pe e₁ ∩ Pe e₂) := Finset.card_pos.mpr ⟨(x, y), hmem_inter⟩
          have hunion_add := Finset.card_union_add_card_inter (Pe e₁) (Pe e₂)
          have h6_1 := hPe_le_six e₁
          have h6_2 := hPe_le_six e₂
          have hle_union : #P ≤ #(Pe e₁ ∪ Pe e₂) := Finset.card_le_card hP_sub2
          omega

end CrossingBound

section SpanningTreeAndFlip

variable {V E : Type*}

private def auxGraph (H : MultiHypergraph V E) (d : H.edges → H.verts) :
    Graph H.verts (H.edges × H.verts) where
  vertexSet := Set.univ
  edgeSet := {p : H.edges × H.verts | p.2.1 ∈ H.inc p.1.1 ∧ p.2 ≠ d p.1}
  IsLink p a b := p.2.1 ∈ H.inc p.1.1 ∧ p.2 ≠ d p.1 ∧
    ((a = d p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = d p.1))
  isLink_symm p _ := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by tauto⟩⟩
  eq_or_eq_of_isLink_of_isLink p a b c e h1 h2 := by
    rcases h1.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  edge_mem_iff_exists_isLink p :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨d p.1, p.2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩,
      fun ⟨_, _, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma exists_spanningTree_auxGraph {H : MultiHypergraph V E} (hH : IsCovering H 3)
    (hn4 : 4 ≤ #H.verts) (d : H.edges → H.verts) :
    ∃ I : Set (H.edges × H.verts),
      I ⊆ E(auxGraph H d) ∧
      (∀ p₁ ∈ I, ∀ p₂ ∈ I, p₁.1 = p₂.1 → p₁ = p₂) ∧
      ((auxGraph H d).restrict I).Connected := by
  classical
  let Gstar := auxGraph H d
  let P : H.edges → Set (H.edges × H.verts) := fun e ↦ {p | p.1 = e}
  have hP : Pairwise (Function.onFun Disjoint P) := by
    intro e₁ e₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    exact hne (hp1.symm.trans hp2)
  let M₁ : Matroid (H.edges × H.verts) :=
    Matroid.partitionMatroid E(Gstar) P (fun _ ↦ 1) hP
  let M₂ : Matroid (H.edges × H.verts) := Gstar.cycleMatroid
  have hcov : E(Gstar) ⊆ ⋃ e, P e := fun p _ ↦ Set.mem_iUnion.mpr ⟨p.1, rfl⟩
  have hrk : ∀ X ⊆ M₁.E, #H.verts - 1 ≤ M₁.rk X + M₂.rk (M₁.E \ X) := by
    intro X hXE
    have hXE' : X ⊆ E(Gstar) := by simpa [M₁] using hXE
    let R : Set (H.edges × H.verts) := M₁.E \ X
    have hR : R ⊆ E(Gstar) := Set.sdiff_subset.trans (by simp [M₁])
    let GR := Gstar.restrict R
    have hV_ncard : V(GR).ncard = #H.verts := by
      change (Set.univ : Set H.verts).ncard = #H.verts
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hM₂_rk : M₂.rk R = #H.verts - GR.componentCount := by
      have h1 : M₂.rk R = (M₂ ↾ R).rk (M₂ ↾ R).E := by
        rw [Matroid.restrict_ground_eq, Matroid.restrict_rk_eq M₂ (Set.Subset.rfl)]
      rw [h1, Matroid.rk_ground, ← Graph.cycleMatroid_restrict hR,
        Graph.cycleMatroid_rank_eq, hV_ncard]
    have hk_le : GR.componentCount ≤ #H.verts :=
      hV_ncard ▸ Graph.componentCount_le_ncard_vertexSet
    have hk_pos : 1 ≤ GR.componentCount := by
      by_contra! hlt
      have hVemp : V(GR) = ∅ := Graph.componentCount_eq_zero_iff.mp (by omega)
      obtain ⟨v₀, hv₀⟩ := hH.verts_nonempty
      exact Set.notMem_empty (⟨v₀, hv₀⟩ : H.verts) (hVemp ▸ Set.mem_univ _)
    by_cases hk1 : GR.componentCount = 1
    · rw [hM₂_rk, hk1]; omega
    · have hk2 : 2 ≤ GR.componentCount := by omega
      let κ : H.verts → GR.ConnectedComponent :=
        fun v ↦ GR.connectedComponentOf v (Set.mem_univ v)
      have hκ_surj : Function.Surjective κ := by
        intro C
        obtain ⟨v, hv⟩ := C.property.connected.nonempty
        exact ⟨v, (C.eq_connectedComponentOf hv).symm⟩
      have hS_eq : (Set.range κ).ncard = GR.componentCount := by
        rw [Set.range_eq_univ.mpr hκ_surj, Set.ncard_univ, Graph.componentCount_def]
      let crossEdges : Finset H.edges :=
        Finset.univ.filter (fun e : H.edges ↦ ∃ x y : H.verts,
          x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1 ∧ κ x ≠ κ y)
      have hc_card : Nat.card {e : H.edges // ∃ x y : H.verts,
          x.1 ∈ H.inc e.1 ∧ y.1 ∈ H.inc e.1 ∧ κ x ≠ κ y} = #crossEdges := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcross_ge : GR.componentCount - 1 ≤ #crossEdges := by
        rw [← hS_eq, ← hc_card]
        exact crossing_bound hH hn4 κ
      have hex_pick : ∀ e ∈ crossEdges, ∃ z : H.verts, (e, z) ∈ X := by
        intro e he
        simp only [crossEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨x, y, hx, hy, hκxy⟩ := he
        have hz : ∃ z : H.verts, z.1 ∈ H.inc e.1 ∧ κ z ≠ κ (d e) := by
          by_cases hxd : κ x = κ (d e)
          · exact ⟨y, hy, fun hyd ↦ hκxy (hxd.trans hyd.symm)⟩
          · exact ⟨x, hx, hxd⟩
        obtain ⟨z, hz_inc, hκzd⟩ := hz
        have hzne : z ≠ d e := fun h ↦ hκzd (congrArg κ h)
        have hpE : (e, z) ∈ E(Gstar) := ⟨hz_inc, hzne⟩
        have hpM₁ : (e, z) ∈ M₁.E := by simpa [M₁] using hpE
        have hp_notR : (e, z) ∉ R := by
          intro hpR
          have hlink : GR.IsLink (e, z) (d e) z := ⟨hpR, hz_inc, hzne, Or.inl ⟨rfl, rfl⟩⟩
          exact hκzd ((Graph.connectedComponentOf_eq_connectedComponentOf_iff
            (Set.mem_univ (d e)) (Set.mem_univ z)).mpr hlink.reachable).symm
        exact ⟨z, by_contra fun hx_not ↦ hp_notR ⟨hpM₁, hx_not⟩⟩
      choose z_of hz_of using hex_pick
      let J : Set (H.edges × H.verts) := {p | ∃ he : p.1 ∈ crossEdges, p.2 = z_of p.1 he}
      have hJX : J ⊆ X := by
        rintro ⟨e, y⟩ ⟨he, hy⟩; dsimp only at he hy; rw [hy]; exact hz_of e he
      have hJM₁ : M₁.Indep J := by
        rw [Matroid.partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨hJX.trans hXE', fun e ↦ ?_⟩
        have hsub : (J ∩ P e).Subsingleton := by
          rintro ⟨e₁, y₁⟩ ⟨⟨h₁, hy₁⟩, he₁⟩ ⟨e₂, y₂⟩ ⟨⟨h₂, hy₂⟩, he₂⟩
          simp only [P, Set.mem_ofPred_eq] at he₁ he₂
          dsimp only at h₁ hy₁ h₂ hy₂; subst he₁; subst he₂; rw [hy₁, hy₂]
        simpa using Set.encard_le_one_iff_subsingleton.mpr hsub
      have hJ_card : J.ncard = #crossEdges := by
        rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr
          { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, hp.choose⟩
            invFun := fun ⟨e, he⟩ ↦ ⟨(e, z_of e he), ⟨he, rfl⟩⟩
            left_inv := fun ⟨_, hp⟩ ↦ Subtype.ext (Prod.ext rfl hp.choose_spec.symm)
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hM₁_rk : #crossEdges ≤ M₁.rk X := by
        rw [← hJ_card, ← hJM₁.rk_eq_ncard]; exact M₁.rk_mono hJX
      rw [hM₂_rk]; omega
  obtain ⟨I, hI₁, hI₂, hIcard⟩ :=
    (Matroid.exists_common_indep_ncard_eq_iff M₁ M₂ (#H.verts - 1)).mpr hrk
  have hIE : I ⊆ E(Gstar) := (Graph.cycleMatroid_indep_iff.mp hI₂).1
  have hIForest : (Gstar.restrict I).IsForest := (Graph.cycleMatroid_indep_iff.mp hI₂).2
  have hI_inj : ∀ p₁ ∈ I, ∀ p₂ ∈ I, p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ hp1 p₂ hp2 hp_eq
    have hcap := ((Matroid.partitionMatroid_indep_iff_of_subset hcov).mp hI₁).2 p₁.1
    have hsub : ({p₁, p₂} : Set (H.edges × H.verts)) ⊆ I ∩ P p₁.1 := by
      rintro q (rfl | rfl)
      · exact ⟨hp1, rfl⟩
      · exact ⟨hp2, hp_eq.symm⟩
    have hle1 : ({p₁, p₂} : Set (H.edges × H.verts)).encard ≤ 1 :=
      (Set.encard_le_encard hsub).trans (by simpa using hcap)
    by_contra hne
    rw [Set.encard_pair hne] at hle1; norm_num at hle1
  have hT_conn : (Gstar.restrict I).Connected := by
    have hV_T : V(Gstar.restrict I).ncard = #H.verts := by
      change (Set.univ : Set H.verts).ncard = #H.verts
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hE_T : E(Gstar.restrict I).ncard = #H.verts - 1 := by
      rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hIE, hIcard]
    exact (Graph.isTree_iff_isForest_and_ncard_vertexSet_eq.mpr
      ⟨hIForest, by rw [hV_T, hE_T]; omega⟩).connected
  exact ⟨I, hIE, hI_inj, hT_conn⟩

private def isOdd (n : ℕ) : Bool := decide (n % 2 = 1)

private lemma isOdd_true_iff (n : ℕ) : isOdd n = true ↔ Odd n := by
  simp [isOdd, Nat.odd_iff]

private lemma isOdd_succ (n : ℕ) : isOdd (n + 1) = !(isOdd n) := by
  simp only [isOdd]
  by_cases h : n % 2 = 1
  · have : (n + 1) % 2 = 0 := by omega
    simp [h, this]
  · have : (n + 1) % 2 = 1 := by omega
    simp [h, this]

private noncomputable def eqBool {α : Type*} (a b : α) : Bool :=
  @decide (a = b) (Classical.propDecidable (a = b))

private lemma eqBool_true {α : Type*} {a b : α} (h : a = b) : eqBool a b = true := by
  simp [eqBool, h]

private lemma eqBool_false {α : Type*} {a b : α} (h : a ≠ b) : eqBool a b = false := by
  simp [eqBool, h]

private lemma eqBool_self {α : Type*} (a : α) : eqBool a a = true :=
  eqBool_true rfl

private noncomputable def updateEdge {H : MultiHypergraph V E}
    (d : H.edges → H.verts) (e₀ : H.edges) (y₀ : H.verts) : H.edges → H.verts :=
  fun e ↦ @ite _ (e = e₀) (Classical.propDecidable (e = e₀)) y₀ (d e)

private lemma updateEdge_self {H : MultiHypergraph V E}
    (d : H.edges → H.verts) (e₀ : H.edges) (y₀ : H.verts) :
    updateEdge d e₀ y₀ e₀ = y₀ := by
  simp [updateEdge]

private lemma updateEdge_of_ne {H : MultiHypergraph V E}
    (d : H.edges → H.verts) (e₀ : H.edges) (y₀ : H.verts) {e : H.edges} (h : e ≠ e₀) :
    updateEdge d e₀ y₀ e = d e := by
  simp [updateEdge, h]

private lemma degInl_update_parity (H : MultiHypergraph V E) (d : H.edges → H.verts)
    (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1) (e₀ : H.edges) (y₀ : H.verts)
    (hy₀ : y₀.1 ∈ H.inc e₀.1) (hne : y₀ ≠ d e₀) (v : H.verts) :
    isOdd (degInl H (updateEdge d e₀ y₀) v) =
      (isOdd (degInl H d v) ^^ eqBool v (d e₀) ^^ eqBool v y₀) := by
  classical
  let d' := updateEdge d e₀ y₀
  change isOdd (degInl H d' v) = (isOdd (degInl H d v) ^^ eqBool v (d e₀) ^^ eqBool v y₀)
  by_cases hvd : v = d e₀
  · subst hvd
    have hvy : d e₀ ≠ y₀ := hne.symm
    have hset : (excludedGraph H d').neighborSet (Sum.inl (d e₀)) =
        insert (Sum.inr e₀) ((excludedGraph H d).neighborSet (Sum.inl (d e₀))) := by
      ext (w | e)
      · simp [SimpleGraph.mem_neighborSet, excludedGraph]
      · simp only [SimpleGraph.mem_neighborSet, excludedGraph, Set.mem_insert_iff, Sum.inr.injEq]
        by_cases he : e = e₀
        · subst he
          simp only [d', updateEdge_self, ne_self_iff_false, and_false, or_false, iff_true]
          exact ⟨hd e, hvy⟩
        · simp [d', updateEdge_of_ne d e₀ y₀ he, he]
    have hnot : Sum.inr e₀ ∉ (excludedGraph H d).neighborSet (Sum.inl (d e₀)) := by
      simp [SimpleGraph.mem_neighborSet, excludedGraph]
    have hdeg : degInl H d' (d e₀) = degInl H d (d e₀) + 1 := by
      rw [degInl, hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), degInl]
    rw [hdeg, isOdd_succ, eqBool_self, eqBool_false hvy]
    cases isOdd (degInl H d (d e₀)) <;> rfl
  · by_cases hvy : v = y₀
    · subst v
      have hset : (excludedGraph H d).neighborSet (Sum.inl y₀) =
          insert (Sum.inr e₀) ((excludedGraph H d').neighborSet (Sum.inl y₀)) := by
        ext (w | e)
        · simp [SimpleGraph.mem_neighborSet, excludedGraph]
        · simp only [SimpleGraph.mem_neighborSet, excludedGraph, Set.mem_insert_iff,
            Sum.inr.injEq]
          by_cases he : e = e₀
          · subst he
            simp only [d', updateEdge_self, ne_self_iff_false, and_false, or_false, iff_true]
            exact ⟨hy₀, hne⟩
          · simp [d', updateEdge_of_ne d e₀ y₀ he, he]
      have hnot : Sum.inr e₀ ∉ (excludedGraph H d').neighborSet (Sum.inl y₀) := by
        simp [SimpleGraph.mem_neighborSet, excludedGraph, d', updateEdge_self]
      have hdeg : degInl H d y₀ = degInl H d' y₀ + 1 := by
        rw [degInl, hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _), degInl]
      rw [hdeg, isOdd_succ, eqBool_false hvd, eqBool_self]
      cases isOdd (degInl H d' y₀) <;> rfl
    · have hset : (excludedGraph H d').neighborSet (Sum.inl v) =
          (excludedGraph H d).neighborSet (Sum.inl v) := by
        ext (w | e)
        · simp [SimpleGraph.mem_neighborSet, excludedGraph]
        · simp only [SimpleGraph.mem_neighborSet, excludedGraph]
          by_cases he : e = e₀
          · subst he; simp [d', updateEdge_self, hvd, hvy]
          · simp [d', updateEdge_of_ne d e₀ y₀ he]
      rw [degInl, hset, ← degInl, eqBool_false hvd, eqBool_false hvy]
      cases isOdd (degInl H d v) <;> rfl

private noncomputable def flipWalk (H : MultiHypergraph V E) (d : H.edges → H.verts)
    {G₀ : Graph H.verts (H.edges × H.verts)} (hle : G₀ ≤ auxGraph H d) :
    ∀ {u w : H.verts}, G₀.Walk u w → (H.edges → H.verts)
  | _, _, .nil => d
  | _, _, .cons q _ rest => updateEdge (flipWalk H d hle rest) q.1 q.2

private lemma flipWalk_mem_inc (H : MultiHypergraph V E) (d : H.edges → H.verts)
    (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1)
    {G₀ : Graph H.verts (H.edges × H.verts)} (hle : G₀ ≤ auxGraph H d)
    {u w : H.verts} (p : G₀.Walk u w) (e : H.edges) :
    (flipWalk H d hle p e).1 ∈ H.inc e.1 := by
  induction p with
  | nil => exact hd e
  | @cons x y z q hq rest ih =>
    dsimp [flipWalk]
    by_cases he : e = q.1
    · subst he; rw [updateEdge_self]; exact (hle.isLink_mono hq).1
    · rw [updateEdge_of_ne _ _ _ he]; exact ih

private lemma flipWalk_eq_of_notMem (H : MultiHypergraph V E) (d : H.edges → H.verts)
    {G₀ : Graph H.verts (H.edges × H.verts)} (hle : G₀ ≤ auxGraph H d)
    {u w : H.verts} (p : G₀.Walk u w) {e : H.edges}
    (he : e ∉ p.edges.map Prod.fst) :
    flipWalk H d hle p e = d e := by
  induction p with
  | nil => rfl
  | @cons x y z q hq rest ih =>
    simp only [Graph.Walk.edges_cons, List.map_cons, List.mem_cons, not_or] at he
    dsimp [flipWalk]; rw [updateEdge_of_ne _ _ _ he.1, ih he.2]

private lemma flipWalk_parity (H : MultiHypergraph V E) (d : H.edges → H.verts)
    (hd : ∀ e : H.edges, (d e).1 ∈ H.inc e.1)
    {G₀ : Graph H.verts (H.edges × H.verts)} (hle : G₀ ≤ auxGraph H d)
    {u w : H.verts} (p : G₀.Walk u w) (hnodup : (p.edges.map Prod.fst).Nodup)
    (v : H.verts) :
    isOdd (degInl H (flipWalk H d hle p) v) =
      (isOdd (degInl H d v) ^^ eqBool v u ^^ eqBool v w) := by
  induction p with
  | nil =>
    dsimp [flipWalk]; cases isOdd (degInl H d v) <;> cases eqBool v _ <;> rfl
  | @cons x y z q hq rest ih =>
    rcases q with ⟨e, y₀⟩
    simp only [Graph.Walk.edges_cons, List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨he_not, hnodup_rest⟩ := hnodup
    obtain ⟨hy₀_inc, hy₀_ne, hxz⟩ := hle.isLink_mono hq
    let d_rest := flipWalk H d hle rest
    have hd_rest_e : d_rest e = d e := flipWalk_eq_of_notMem H d hle rest he_not
    have hstep := degInl_update_parity H d_rest (flipWalk_mem_inc H d hd hle rest)
      e y₀ hy₀_inc (hd_rest_e ▸ hy₀_ne) v
    have hih := ih hnodup_rest
    have hend : (eqBool v (d e) ^^ eqBool v y₀) = (eqBool v x ^^ eqBool v y) := by
      rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Bool.xor_comm _ _
    dsimp [flipWalk]
    change isOdd (degInl H (updateEdge d_rest e y₀) v) =
      (isOdd (degInl H d v) ^^ eqBool v x ^^ eqBool v z)
    rw [hstep, hd_rest_e, Bool.xor_assoc, hend, hih]
    cases isOdd (degInl H d v) <;> cases eqBool v x <;>
      cases eqBool v y <;> cases eqBool v z <;> rfl

private lemma nodup_map_of_injOn {α β : Type*} (f : α → β) (l : List α)
    (hnodup : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons, List.map_cons] at hnodup ⊢
    refine ⟨?_, ih hnodup.2 (fun x hx y hy ↦
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact hnodup.1 ((hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfab) ▸ hb)

private lemma exists_eulerIncidence_of_four_le_verts {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hn4 : 4 ≤ #H.verts) :
    ∃ G' : SimpleGraph (H.verts ⊕ H.edges), IsEulerIncidenceSubgraph H G' := by
  classical
  have hex_d0 : ∀ e : H.edges, ∃ v : H.verts, v.1 ∈ H.inc e.1 := fun e ↦ by
    obtain ⟨v_val, hv_inc⟩ := Finset.card_pos.mp (by rw [hH.isUniform e.1 e.2]; omega)
    exact ⟨⟨v_val, H.inc_subset_verts e.2 hv_inc⟩, hv_inc⟩
  choose d₀ hd₀ using hex_d0
  have hdescent : ∀ (m : ℕ) (d : H.edges → H.verts),
      (∀ e : H.edges, (d e).1 ∈ H.inc e.1) → #(oddVerts H d) = m →
      ∃ G' : SimpleGraph (H.verts ⊕ H.edges), IsEulerIncidenceSubgraph H G' := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro d hd hm
      by_cases hm0 : m = 0
      · subst hm0; rw [Finset.card_eq_zero] at hm
        have heven : ∀ v : H.verts, Even (degInl H d v) := fun v ↦ by_contra fun hnot ↦
          Finset.notMem_empty v (hm ▸ mem_oddVerts_iff.mpr (Nat.not_even_iff_odd.mp hnot))
        exact ⟨excludedGraph H d,
          isEulerIncidenceSubgraph_excludedGraph H hH.isUniform d hd heven⟩
      · have hEvenM : Even m := hm ▸ even_card_oddVerts H hH.isUniform d hd
        have h2le : 2 ≤ m := by obtain ⟨k, hk⟩ := hEvenM; omega
        obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < #(oddVerts H d))
        obtain ⟨I, hIE, hIinj, hTconn⟩ := exists_spanningTree_auxGraph hH hn4 d
        obtain ⟨p, hp⟩ := (hTconn.reachable (Set.mem_univ u) (Set.mem_univ w)).exists_isPath
        have hp_nodup : (p.edges.map Prod.fst).Nodup := by
          refine nodup_map_of_injOn Prod.fst p.edges ((Graph.Walk.isTrail_def p).mp hp.isTrail) ?_
          intro x hx y hy hxy
          exact hIinj x (Graph.edgeSet_restrict (auxGraph H d) I ▸ p.edges_subset_edgeSet hx).2
            y (Graph.edgeSet_restrict (auxGraph H d) I ▸ p.edges_subset_edgeSet hy).2 hxy
        let d' := flipWalk H d Graph.restrict_le p
        have hd' : ∀ e : H.edges, (d' e).1 ∈ H.inc e.1 :=
          flipWalk_mem_inc H d hd Graph.restrict_le p
        have hodd_eq : oddVerts H d' = ((oddVerts H d).erase u).erase w := by
          ext v
          simp only [mem_oddVerts_iff, ← isOdd_true_iff, Finset.mem_erase]
          rw [flipWalk_parity H d hd Graph.restrict_le p hp_nodup v]
          by_cases hvu : v = u
          · subst hvu
            have hu_odd : isOdd (degInl H d v) = true :=
              (isOdd_true_iff _).mpr (mem_oddVerts_iff.mp hu)
            simp [hu_odd, eqBool_self, eqBool_false huw]
          · by_cases hvw : v = w
            · subst hvw
              have hw_odd : isOdd (degInl H d v) = true :=
                (isOdd_true_iff _).mpr (mem_oddVerts_iff.mp hw)
              simp [hw_odd, eqBool_false hvu, eqBool_self]
            · simp [hvu, hvw, eqBool_false hvu, eqBool_false hvw]
        have hw_erase : w ∈ (oddVerts H d).erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
        have hcard_d' : #(oddVerts H d') = m - 2 := by
          rw [hodd_eq, Finset.card_erase_of_mem hw_erase, Finset.card_erase_of_mem hu, hm]; omega
        exact ih (m - 2) (by omega) d' hd' hcard_d'
  exact hdescent #(oddVerts H d₀) d₀ hd₀ rfl

end SpanningTreeAndFlip

section MainTheorem

/-- Any covering `3`-hypergraph `H` with at least two edges admits a spanning subgraph `G'` of
its Levi incidence graph `H.leviGraph` in which every `e`-vertex has degree `2` and every
`v`-vertex has even degree. -/
theorem exists_isEulerIncidenceSubgraph_of_isCovering {V E : Type*}
    {H : MultiHypergraph V E} (hH : IsCovering H 3) (hE : 2 ≤ #H.edges) :
    ∃ G' : SimpleGraph (H.verts ⊕ H.edges), IsEulerIncidenceSubgraph H G' := by
  have hv3le : 3 ≤ #H.verts := hH.le_card_verts
  by_cases hv3 : #H.verts = 3
  · exact exists_eulerIncidence_of_card_verts_eq_three hH hE hv3
  · exact exists_eulerIncidence_of_four_le_verts hH (by omega)

/-- Every covering `3`-hypergraph `H` with at least two edges is quasi-eulerian
(`[BS2, Corollary 5.3]`). -/
theorem covering3_isQuasiEulerian {V E : Type*} {H : MultiHypergraph V E}
    (hH : IsCovering H 3) (hE : 2 ≤ #H.edges) : IsQuasiEulerian H :=
  (isQuasiEulerian_iff_exists_isEulerIncidenceSubgraph H).mpr
    (exists_isEulerIncidenceSubgraph_of_isCovering hH hE)

end MainTheorem

end Papers.arxiv_2101_04561
