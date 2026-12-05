module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica De Silva, Adam B. Dionne, Aidan
   Dunkelberg, Pamela E. Harris, "Very Well-Covered Graphs with the Erd\H{o}s-Ko-Rado Property",
   arXiv:2106.09067, https://arxiv.org/abs/2106.09067, DOI:
   https://doi.org/10.2140/involve.2023.16.35. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WellCovered
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Pendant Path Star Recurrence, Reflection Symmetry, and Shifted Fibonacci Counts

Formalizes the pendant-graph very well-coveredness and Estrugo–Pastine star-dominance setup of
Section 1 and the star recurrence, symmetry, and top-slice Fibonacci formulas of Section 3 of
De Silva, Dionne, Dunkelberg, and Harris, *Very well-covered graphs with the Erdős–Ko–Rado
property* (`arXiv:2106.09067`).

## Main declarations

- `isVeryWellCovered_coronaK1_paper`, `card_indepStar_coronaK1_le_pendant`: Section 1 corona
  very well-coveredness and pendant star dominance.
- `card_indepStar_coronaK1_pathGraph_inl_le_inr`, `card_indepStar_coronaK1_pathGraph_inr_rev`,
  `card_indepStar_coronaK1_pathGraph_recurrence`, `card_indepStar_coronaK1_pathGraph_symmetry`:
  star inequalities, reflection symmetry, and four-term recurrence on `P_n^*`.
- `shiftedFib`, `shiftedFib_eq_fib_add_two`, `card_indepSetsOfCard_coronaK1_pathGraph_self`,
  `card_indepStar_coronaK1_pathGraph_self`, `shiftedFib_prod_le_second`,
  `card_indepStar_coronaK1_pathGraph_self_le_second`: shifted Fibonacci counts and `r = n` maximum.

## Source correspondence

`Well_Covered_Graphs_with_the_EKR_Property.tex`:
- Very well-coveredness and pendant star dominance on `G^*` (Section 1, lines 149–154):
  `isVeryWellCovered_coronaK1_paper`, `card_indepStar_coronaK1_le_pendant`.
- `\label{bigrecur}`, `\label{bigrecrelation}` (Section 3, lines 333–354):
  `card_indepStar_coronaK1_pathGraph_recurrence`,
  `card_indepStarZ_coronaK1_pathGraph_recurrence`.
- `\label{symmetry}` (Section 3, lines 358–364): `pathGraphRevIso`, `coronaK1Iso`,
  `card_indepStar_coronaK1_pathGraph_inr_rev`, `card_indepStar_coronaK1_pathGraph_symmetry`.
- `\label{injections}` (Section 3, lines 368–378):
  `card_indepStar_coronaK1_pathGraph_inl_le_inr`.
- Shifted Fibonacci definition and `\label{fibo}` (Section 3, lines 381–401): `shiftedFib`,
  `shiftedFib_eq_fib_add_two`, `card_indepSetsOfCard_coronaK1_pathGraph_self`.
- `\label{countInd}` (Section 3, lines 402–428): `card_indepStar_coronaK1_pathGraph_self`.
- `\label{FiboMaximum}` (Section 3, lines 433–526): `not_two_le_one_and_sub_one_eq_zero`,
  `shiftedFib_mul_le_two_mul_shiftedFib`, `shiftedFib_prod_le_second`.
- `\label{cor:nmax}` (Section 3, lines 530–533):
  `card_indepStar_coronaK1_pathGraph_self_le_second`.

## Formalization Notes

See `README.md#formalization-notes`: at `n = 1` and `1 ≤ k ≤ n`, the indices `k = 2` and
`n - 1 = 0` lie outside `{1, ..., n}` and the single-vertex path `P_1` has no second outermost
vertices (`not_two_le_one_and_sub_one_eq_zero`). Adding `2 ≤ n` repairs `\label{FiboMaximum}` and
`\label{cor:nmax}` sharply.
-/

@[expose] public section

namespace Papers.arxiv_2106_09067

open SimpleGraph

/-! ### 1. Very Well-Coveredness and Pendant Star Dominance on `G^*` -/

section CoronaSetup

/-- Every finite unit-leaf corona `G^* = G.coronaK1` is very well-covered and satisfies
`2 * μ(G^*) = |V(G^*)|`. -/
theorem isVeryWellCovered_coronaK1_paper {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.coronaK1.IsVeryWellCovered ∧ 2 * G.coronaK1.minMaximalIndepCard = Fintype.card (V ⊕ V) :=
  ⟨G.isVeryWellCovered_coronaK1, G.isVeryWellCovered_coronaK1.2.2⟩

/-- In any finite unit-leaf corona `G^* = G.coronaK1`, every `r`-star is dominated in cardinality
by an `r`-star centered at some pendant vertex `.inr p`. -/
theorem card_indepStar_coronaK1_le_pendant {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (v : V ⊕ V) :
    ∃ p : V, (G.coronaK1.indepStar r v).card ≤ (G.coronaK1.indepStar r (.inr p)).card :=
  G.exists_inr_card_indepStar_coronaK1_le r v

/-- On `P_n^* = (pathGraph n).coronaK1`, every base-vertex `r`-star is dominated in cardinality by
its corresponding pendant `r`-star. -/
theorem card_indepStar_coronaK1_pathGraph_inl_le_inr (n r : ℕ) (i : Fin n) :
    (((pathGraph n).coronaK1).indepStar r (.inl i)).card ≤
      (((pathGraph n).coronaK1).indepStar r (.inr i)).card :=
  (pathGraph n).card_indepStar_coronaK1_inl_le_inr r i

end CoronaSetup

/-! ### 2. Reflection Symmetry and the Four-Term Star Recurrence on `P_n^*` -/

section PathStarRecurrence

/-- Vertex reversal `i ↦ i.rev` is an automorphism of `pathGraph n`. -/
def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' {a b} := by
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    omega

/-- Any graph isomorphism `e : G ≃g H` lifts canonically to `G.coronaK1 ≃g H.coronaK1`. -/
def coronaK1Iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.coronaK1 ≃g H.coronaK1 where
  toEquiv := Equiv.sumCongr e.toEquiv e.toEquiv
  map_rel_iff' {x y} := by
    rcases x with a | a <;> rcases y with b | b
    · simp [e.map_adj_iff]
    · simp [e.injective.eq_iff]
    · simp [e.injective.eq_iff]
    · simp

/-- Reflection symmetry of pendant `r`-stars on `P_n^*`: `|\mathcal{I}_{p_{n-1-i}}^{(r)}(P_n^*)|
= |\mathcal{I}_{p_i}^{(r)}(P_n^*)|` (0-indexed). -/
theorem card_indepStar_coronaK1_pathGraph_inr_rev (n r : ℕ) (i : Fin n) :
    (((pathGraph n).coronaK1).indepStar r (.inr i.rev)).card =
      (((pathGraph n).coronaK1).indepStar r (.inr i)).card :=
  ((coronaK1Iso (pathGraphRevIso n)).card_indepStar r (.inr i)).symm

private def embStep1 (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) ↪ Fin (m + 2) ⊕ Fin (m + 2) :=
  Function.Embedding.sumMap Fin.castSuccEmb Fin.castSuccEmb

private def embTwo (m : ℕ) : Fin m ⊕ Fin m ↪ Fin (m + 2) ⊕ Fin (m + 2) :=
  Function.Embedding.sumMap (Fin.castAddEmb 2) (Fin.castAddEmb 2)

private lemma adj_embStep1_iff {m : ℕ} (x y : Fin (m + 1) ⊕ Fin (m + 1)) :
    ((pathGraph (m + 2)).coronaK1).Adj (embStep1 m x) (embStep1 m y) ↔
      ((pathGraph (m + 1)).coronaK1).Adj x y := by
  rcases x with a | a <;> rcases y with b | b <;> simp [embStep1, pathGraph_adj]

private lemma adj_embTwo_iff {m : ℕ} (x y : Fin m ⊕ Fin m) :
    ((pathGraph (m + 2)).coronaK1).Adj (embTwo m x) (embTwo m y) ↔
      ((pathGraph m).coronaK1).Adj x y := by
  rcases x with a | a <;> rcases y with b | b <;> simp [embTwo, pathGraph_adj]

private lemma notMem_map_embStep1_last {m : ℕ} (T : Finset (Fin (m + 1) ⊕ Fin (m + 1))) :
    (.inr (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ T.map (embStep1 m) ∧
      (.inl (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ T.map (embStep1 m) := by
  simp only [Finset.mem_map, embStep1]
  refine ⟨?_, ?_⟩
  · rintro ⟨a | a, _, h⟩
    · exact Sum.inl_ne_inr h
    · have : (a : ℕ) = m + 1 := congrArg Fin.val (Sum.inr.inj h)
      have := a.isLt; omega
  · rintro ⟨a | a, _, h⟩
    · have : (a : ℕ) = m + 1 := congrArg Fin.val (Sum.inl.inj h)
      have := a.isLt; omega
    · exact Sum.inr_ne_inl h

private lemma notMem_map_embTwo_tail {m : ℕ} (T : Finset (Fin m ⊕ Fin m)) :
    (.inl (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ T.map (embTwo m) ∧
      (.inr ⟨m, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) ∉ T.map (embTwo m) := by
  simp only [Finset.mem_map, embTwo]
  refine ⟨?_, ?_⟩
  · rintro ⟨a | a, _, h⟩
    · have : (a : ℕ) = m + 1 := congrArg Fin.val (Sum.inl.inj h)
      have := a.isLt; omega
    · exact Sum.inr_ne_inl h
  · rintro ⟨a | a, _, h⟩
    · exact Sum.inl_ne_inr h
    · have : (a : ℕ) = m := congrArg Fin.val (Sum.inr.inj h)
      have := a.isLt; omega

private lemma isIndepSet_map_embStep1 {m : ℕ} {T : Finset (Fin (m + 1) ⊕ Fin (m + 1))}
    (hT : ((pathGraph (m + 1)).coronaK1).IsIndepSet (T : Set (Fin (m + 1) ⊕ Fin (m + 1)))) :
    ((pathGraph (m + 2)).coronaK1).IsIndepSet
      ((T.map (embStep1 m) : Finset _) : Set (Fin (m + 2) ⊕ Fin (m + 2))) := by
  intro u hu v hv hne hadj
  obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  exact hT hu' hv' (fun h ↦ hne (congrArg (embStep1 m) h)) ((adj_embStep1_iff u' v').mp hadj)

private lemma isIndepSet_insert_pLast_embStep1 {m : ℕ}
    {T : Finset (Fin (m + 1) ⊕ Fin (m + 1))}
    (hT : ((pathGraph (m + 1)).coronaK1).IsIndepSet (T : Set (Fin (m + 1) ⊕ Fin (m + 1)))) :
    ((pathGraph (m + 2)).coronaK1).IsIndepSet
      ((insert (.inr (Fin.last (m + 1))) (T.map (embStep1 m)) : Finset _) :
        Set (Fin (m + 2) ⊕ Fin (m + 2))) := by
  intro u hu v hv hne hadj
  simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe] at hu hv
  rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
  · exact hne rfl
  · rcases v' with b | b <;> simp [embStep1, Fin.ext_iff] at hadj; have := b.isLt; omega
  · rcases u' with a | a <;> simp [embStep1, Fin.ext_iff] at hadj; have := a.isLt; omega
  · exact isIndepSet_map_embStep1 hT (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hu'))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv')) hne hadj

private lemma isIndepSet_insert_xLast_embTwo {m : ℕ} {T : Finset (Fin m ⊕ Fin m)}
    (hT : ((pathGraph m).coronaK1).IsIndepSet (T : Set (Fin m ⊕ Fin m))) :
    ((pathGraph (m + 2)).coronaK1).IsIndepSet
      ((insert (.inl (Fin.last (m + 1))) (T.map (embTwo m)) : Finset _) :
        Set (Fin (m + 2) ⊕ Fin (m + 2))) := by
  intro u hu v hv hne hadj
  simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe] at hu hv
  rcases hu with rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | ⟨v', hv', rfl⟩
  · exact hne rfl
  · rcases v' with b | b <;> simp [embTwo, pathGraph_adj, Fin.ext_iff] at hadj <;>
      (have := b.isLt; omega)
  · rcases u' with a | a <;> simp [embTwo, pathGraph_adj, Fin.ext_iff] at hadj <;>
      (have := a.isLt; omega)
  · exact hT hu' hv' (fun h ↦ hne (congrArg (embTwo m) h)) ((adj_embTwo_iff u' v').mp hadj)

private lemma isIndepSet_insert_xLast_pPrev_embTwo {m : ℕ} {T : Finset (Fin m ⊕ Fin m)}
    (hT : ((pathGraph m).coronaK1).IsIndepSet (T : Set (Fin m ⊕ Fin m))) :
    ((pathGraph (m + 2)).coronaK1).IsIndepSet
      ((insert (.inl (Fin.last (m + 1)))
        (insert (.inr ⟨m, by omega⟩) (T.map (embTwo m))) : Finset _) :
        Set (Fin (m + 2) ⊕ Fin (m + 2))) := by
  intro u hu v hv hne hadj
  simp only [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
    Finset.mem_coe] at hu hv
  rcases hu with rfl | rfl | ⟨u', hu', rfl⟩ <;> rcases hv with rfl | rfl | ⟨v', hv', rfl⟩
  · exact hne rfl
  · simp [Fin.ext_iff] at hadj
  · rcases v' with b | b <;> simp [embTwo, pathGraph_adj, Fin.ext_iff] at hadj <;>
      (have := b.isLt; omega)
  · simp [Fin.ext_iff] at hadj
  · exact hne rfl
  · rcases v' with b | b <;> simp [embTwo, Fin.ext_iff] at hadj; have := b.isLt; omega
  · rcases u' with a | a <;> simp [embTwo, pathGraph_adj, Fin.ext_iff] at hadj <;>
      (have := a.isLt; omega)
  · rcases u' with a | a <;> simp [embTwo, Fin.ext_iff] at hadj; have := a.isLt; omega
  · exact hT hu' hv' (fun h ↦ hne (congrArg (embTwo m) h)) ((adj_embTwo_iff u' v').mp hadj)

private lemma preimage_embStep1_spec {m : ℕ} {U : Finset (Fin (m + 2) ⊕ Fin (m + 2))}
    (hU : ((pathGraph (m + 2)).coronaK1).IsIndepSet (U : Set (Fin (m + 2) ⊕ Fin (m + 2))))
    (hx_not : (.inl (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U)
    (hp_not : (.inr (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U) :
    let T := U.preimage (embStep1 m) (embStep1 m).injective.injOn
    T.map (embStep1 m) = U ∧
      ((pathGraph (m + 1)).coronaK1).IsIndepSet (T : Set (Fin (m + 1) ⊕ Fin (m + 1))) ∧
      T.card = U.card := by
  intro T
  have hsub : ∀ u ∈ U, u ∈ Set.range (embStep1 m) := by
    intro u hu; rcases u with a | a
    · have hval : (a : ℕ) ≠ m + 1 := fun h ↦ hx_not (by convert hu; ext; exact h.symm)
      have := a.isLt
      exact ⟨.inl ⟨a, by omega⟩, by simp [embStep1]⟩
    · have hval : (a : ℕ) ≠ m + 1 := fun h ↦ hp_not (by convert hu; ext; exact h.symm)
      have := a.isLt
      exact ⟨.inr ⟨a, by omega⟩, by simp [embStep1]⟩
  have hmap : T.map (embStep1 m) = U := by
    ext u; simp only [T, Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ let ⟨v, hv⟩ := hsub u hu; ⟨v, hv ▸ hu, hv⟩⟩
  refine ⟨hmap, fun u hu v hv hne hadj ↦ ?_, by rw [← Finset.card_map (embStep1 m), hmap]⟩
  rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
  exact hU hu hv ((embStep1 m).injective.ne hne) ((adj_embStep1_iff u v).mpr hadj)

private lemma preimage_embTwo_spec {m : ℕ} {U : Finset (Fin (m + 2) ⊕ Fin (m + 2))}
    (hU : ((pathGraph (m + 2)).coronaK1).IsIndepSet (U : Set (Fin (m + 2) ⊕ Fin (m + 2))))
    (hxL : (.inl (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U)
    (hpL : (.inr (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U)
    (hxP : (.inl ⟨m, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U)
    (hpP : (.inr ⟨m, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) ∉ U) :
    let T := U.preimage (embTwo m) (embTwo m).injective.injOn
    T.map (embTwo m) = U ∧
      ((pathGraph m).coronaK1).IsIndepSet (T : Set (Fin m ⊕ Fin m)) ∧
      T.card = U.card := by
  intro T
  have hsub : ∀ u ∈ U, u ∈ Set.range (embTwo m) := by
    intro u hu; rcases u with a | a
    · have h1 : (a : ℕ) ≠ m + 1 := fun h ↦ hxL (by convert hu; ext; exact h.symm)
      have h2 : (a : ℕ) ≠ m := fun h ↦ hxP (congrArg Sum.inl (Fin.ext h : a = ⟨m, by omega⟩) ▸ hu)
      have := a.isLt
      exact ⟨.inl ⟨a, by omega⟩, by simp [embTwo]⟩
    · have h1 : (a : ℕ) ≠ m + 1 := fun h ↦ hpL (by convert hu; ext; exact h.symm)
      have h2 : (a : ℕ) ≠ m := fun h ↦ hpP (congrArg Sum.inr (Fin.ext h : a = ⟨m, by omega⟩) ▸ hu)
      have := a.isLt
      exact ⟨.inr ⟨a, by omega⟩, by simp [embTwo]⟩
  have hmap : T.map (embTwo m) = U := by
    ext u; simp only [T, Finset.mem_map, Finset.mem_preimage]
    exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ hv, fun hu ↦ let ⟨v, hv⟩ := hsub u hu; ⟨v, hv ▸ hu, hv⟩⟩
  refine ⟨hmap, fun u hu v hv hne hadj ↦ ?_, by rw [← Finset.card_map (embTwo m), hmap]⟩
  rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
  exact hU hu hv ((embTwo m).injective.ne hne) ((adj_embTwo_iff u v).mpr hadj)

private lemma card_filter_inr_last_eq {m r i : ℕ} (hr : 1 ≤ r) (hi : i < m) :
    ((((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).filter
      (fun S ↦ Sum.inr (Fin.last (m + 1)) ∈ S)).card =
      (((pathGraph (m + 1)).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card := by
  let pLast : Fin (m + 2) ⊕ Fin (m + 2) := .inr (Fin.last (m + 1))
  let xLast : Fin (m + 2) ⊕ Fin (m + 2) := .inl (Fin.last (m + 1))
  refine Finset.card_bij (fun (T : Finset (Fin (m + 1) ⊕ Fin (m + 1))) _ ↦
      insert pLast (T.map (embStep1 m))) ?_ ?_ ?_ |>.symm
  · intro T hT
    obtain ⟨⟨hT_ind, hT_card⟩, hiT⟩ := mem_indepStar_iff.mp hT
    rw [Finset.mem_filter, mem_indepStar_iff, isNIndepSet_iff]
    refine ⟨⟨⟨isIndepSet_insert_pLast_embStep1 hT_ind, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_insert_of_notMem (notMem_map_embStep1_last T).1, Finset.card_map, hT_card,
        Nat.sub_add_cancel hr]
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨.inr ⟨i, by omega⟩, hiT, rfl⟩)
  · intro T₁ _ T₂ _ heq
    have herase := congrArg (fun S ↦ S.erase pLast) heq
    rw [Finset.erase_insert (notMem_map_embStep1_last T₁).1,
      Finset.erase_insert (notMem_map_embStep1_last T₂).1] at herase
    exact Finset.map_injective (embStep1 m) herase
  · intro S hS
    obtain ⟨hS_star, hpS⟩ := Finset.mem_filter.mp hS
    obtain ⟨⟨hS_ind, hS_card⟩, hiS⟩ := mem_indepStar_iff.mp hS_star
    have hx_not : xLast ∉ S := fun hxS ↦
      hS_ind hxS hpS (by simp [xLast]) (by simp [xLast])
    obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embStep1_spec
      (hS_ind.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      (fun h ↦ hx_not (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
    rw [Finset.card_erase_of_mem hpS, hS_card] at hT_card
    refine ⟨_, ?_, by rw [hmap, Finset.insert_erase hpS]⟩
    rw [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_preimage]
    refine ⟨⟨hT_ind, hT_card⟩, Finset.mem_erase.mpr ⟨?_, hiS⟩⟩
    intro h; have : i = m + 1 := congrArg Fin.val (Sum.inr.inj h); omega

private lemma card_filter_both_notMem_last_eq {m r i : ℕ} (hi : i < m) :
    ((((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).filter
      (fun S ↦ Sum.inr (Fin.last (m + 1)) ∉ S ∧ Sum.inl (Fin.last (m + 1)) ∉ S)).card =
      (((pathGraph (m + 1)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).card := by
  refine Finset.card_bij (fun (T : Finset (Fin (m + 1) ⊕ Fin (m + 1))) _ ↦ T.map (embStep1 m))
    ?_ (fun _ _ _ _ h ↦ Finset.map_injective (embStep1 m) h) ?_ |>.symm
  · intro T hT
    obtain ⟨⟨hT_ind, hT_card⟩, hiT⟩ := mem_indepStar_iff.mp hT
    rw [Finset.mem_filter, mem_indepStar_iff, isNIndepSet_iff]
    exact ⟨⟨⟨isIndepSet_map_embStep1 hT_ind, by rw [Finset.card_map, hT_card]⟩,
      Finset.mem_map.mpr ⟨.inr ⟨i, by omega⟩, hiT, rfl⟩⟩,
      (notMem_map_embStep1_last T).1, (notMem_map_embStep1_last T).2⟩
  · intro S hS
    obtain ⟨hS_star, hp_not, hx_not⟩ := Finset.mem_filter.mp hS
    obtain ⟨⟨hS_ind, hS_card⟩, hiS⟩ := mem_indepStar_iff.mp hS_star
    obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embStep1_spec hS_ind hx_not hp_not
    refine ⟨_, ?_, hmap⟩
    rw [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_preimage]
    exact ⟨⟨hT_ind, hT_card.trans hS_card⟩, hiS⟩

private lemma card_filter_inl_last_notMem_prev_eq {m r i : ℕ} (hr : 1 ≤ r) (hi : i < m) :
    ((((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).filter
      (fun S ↦ Sum.inl (Fin.last (m + 1)) ∈ S ∧ Sum.inr ⟨m, by omega⟩ ∉ S)).card =
      (((pathGraph m).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card := by
  let xLast : Fin (m + 2) ⊕ Fin (m + 2) := .inl (Fin.last (m + 1))
  let pLast : Fin (m + 2) ⊕ Fin (m + 2) := .inr (Fin.last (m + 1))
  let xPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inl ⟨m, by omega⟩
  let pPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inr ⟨m, by omega⟩
  refine Finset.card_bij (fun (T : Finset (Fin m ⊕ Fin m)) _ ↦
      insert xLast (T.map (embTwo m))) ?_ ?_ ?_ |>.symm
  · intro T hT
    obtain ⟨⟨hT_ind, hT_card⟩, hiT⟩ := mem_indepStar_iff.mp hT
    rw [Finset.mem_filter, mem_indepStar_iff, isNIndepSet_iff]
    refine ⟨⟨⟨isIndepSet_insert_xLast_embTwo hT_ind, ?_⟩, ?_⟩,
      Finset.mem_insert_self _ _, by simp [xLast, (notMem_map_embTwo_tail T).2]⟩
    · rw [Finset.card_insert_of_notMem (notMem_map_embTwo_tail T).1, Finset.card_map, hT_card,
        Nat.sub_add_cancel hr]
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨.inr ⟨i, by omega⟩, hiT, rfl⟩)
  · intro T₁ _ T₂ _ heq
    have herase := congrArg (fun S ↦ S.erase xLast) heq
    rw [Finset.erase_insert (notMem_map_embTwo_tail T₁).1,
      Finset.erase_insert (notMem_map_embTwo_tail T₂).1] at herase
    exact Finset.map_injective (embTwo m) herase
  · intro S hS
    obtain ⟨hS_star, hxS, hpPrev_not⟩ := Finset.mem_filter.mp hS
    obtain ⟨⟨hS_ind, hS_card⟩, hiS⟩ := mem_indepStar_iff.mp hS_star
    have hpLast_not : pLast ∉ S := fun hpS ↦
      hS_ind hxS hpS (by simp [pLast]) (by simp [pLast])
    have hxPrev_not : xPrev ∉ S := fun hxPS ↦
      hS_ind hxS hxPS (by simp [xPrev, Fin.ext_iff]) (by simp [xPrev, pathGraph_adj])
    obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embTwo_spec
      (hS_ind.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      (Finset.notMem_erase _ _) (fun h ↦ hpLast_not (Finset.mem_of_mem_erase h))
      (fun h ↦ hxPrev_not (Finset.mem_of_mem_erase h))
      (fun h ↦ hpPrev_not (Finset.mem_of_mem_erase h))
    rw [Finset.card_erase_of_mem hxS, hS_card] at hT_card
    refine ⟨_, ?_, by rw [hmap, Finset.insert_erase hxS]⟩
    rw [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_preimage]
    exact ⟨⟨hT_ind, hT_card⟩, Finset.mem_erase.mpr ⟨by simp [embTwo], hiS⟩⟩

private lemma card_filter_inl_last_mem_prev_eq {m r i : ℕ} (hi : i < m) :
    ((((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).filter
      (fun S ↦ Sum.inl (Fin.last (m + 1)) ∈ S ∧ Sum.inr ⟨m, by omega⟩ ∈ S)).card =
      (((pathGraph m).coronaK1).indepStar (r - 2) (.inr ⟨i, by omega⟩)).card := by
  let xLast : Fin (m + 2) ⊕ Fin (m + 2) := .inl (Fin.last (m + 1))
  let pLast : Fin (m + 2) ⊕ Fin (m + 2) := .inr (Fin.last (m + 1))
  let xPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inl ⟨m, by omega⟩
  let pPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inr ⟨m, by omega⟩
  rcases r with _ | _ | r'
  · simp
  · have hemp : (((pathGraph (m + 2)).coronaK1).indepStar 1 (.inr ⟨i, by omega⟩)).filter
        (fun S ↦ xLast ∈ S ∧ pPrev ∈ S) = ∅ := by
      ext S; simp only [Finset.mem_filter, mem_indepStar_iff, isNIndepSet_iff, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨⟨_, hcard⟩, _⟩ hxS hpS
      have h2 := Finset.card_le_card
        (Finset.insert_subset hxS (Finset.singleton_subset_iff.mpr hpS))
      rw [Finset.card_pair (by simp [xLast, pPrev]), hcard] at h2; omega
    simp
  · set r := r' + 2
    refine Finset.card_bij (fun (T : Finset (Fin m ⊕ Fin m)) _ ↦
        insert xLast (insert pPrev (T.map (embTwo m)))) ?_ ?_ ?_ |>.symm
    · intro T hT
      obtain ⟨⟨hT_ind, hT_card⟩, hiT⟩ := mem_indepStar_iff.mp hT
      have hx_not : xLast ∉ insert pPrev (T.map (embTwo m)) := by
        simp [xLast, pPrev, (notMem_map_embTwo_tail T).1]
      rw [Finset.mem_filter, mem_indepStar_iff, isNIndepSet_iff]
      refine ⟨⟨⟨isIndepSet_insert_xLast_pPrev_embTwo hT_ind, ?_⟩, ?_⟩,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · rw [Finset.card_insert_of_notMem hx_not,
          Finset.card_insert_of_notMem (notMem_map_embTwo_tail T).2,
          Finset.card_map, hT_card, show r - 2 + 1 + 1 = r by omega]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨.inr ⟨i, by omega⟩, hiT, rfl⟩))
    · intro T₁ _ T₂ _ heq
      have h1 : xLast ∉ insert pPrev (T₁.map (embTwo m)) := by
        simp [xLast, pPrev, (notMem_map_embTwo_tail T₁).1]
      have h2 : xLast ∉ insert pPrev (T₂.map (embTwo m)) := by
        simp [xLast, pPrev, (notMem_map_embTwo_tail T₂).1]
      have herase := congrArg (fun S ↦ (S.erase xLast).erase pPrev) heq
      rw [Finset.erase_insert h1, Finset.erase_insert (notMem_map_embTwo_tail T₁).2,
        Finset.erase_insert h2, Finset.erase_insert (notMem_map_embTwo_tail T₂).2] at herase
      exact Finset.map_injective (embTwo m) herase
    · intro S hS
      obtain ⟨hS_star, hxS, hpPrevS⟩ := Finset.mem_filter.mp hS
      obtain ⟨⟨hS_ind, hS_card⟩, hiS⟩ := mem_indepStar_iff.mp hS_star
      have hpLast_not : pLast ∉ S := fun hpS ↦
        hS_ind hxS hpS (by simp [pLast]) (by simp [pLast])
      have hxPrev_not : xPrev ∉ S := fun hxPS ↦
        hS_ind hxS hxPS (by simp [xPrev, Fin.ext_iff]) (by simp [xPrev, pathGraph_adj])
      let U := (S.erase xLast).erase pPrev
      have hU_sub : U ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embTwo_spec
        (hS_ind.mono (Finset.coe_subset.mpr hU_sub))
        (fun h ↦ Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h))
        (fun h ↦ hpLast_not (hU_sub h))
        (fun h ↦ hxPrev_not (hU_sub h))
        (Finset.notMem_erase _ _)
      have hpPrev_er : pPrev ∈ S.erase xLast :=
        Finset.mem_erase.mpr ⟨by simp [pPrev, xLast], hpPrevS⟩
      rw [Finset.card_erase_of_mem hpPrev_er, Finset.card_erase_of_mem hxS, hS_card] at hT_card
      refine ⟨_, ?_, by rw [hmap, Finset.insert_erase hpPrev_er, Finset.insert_erase hxS]⟩
      rw [mem_indepStar_iff, isNIndepSet_iff, Finset.mem_preimage]
      refine ⟨⟨hT_ind, hT_card⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
      · intro h; have : i = m := congrArg Fin.val (Sum.inr.inj h); omega
      · exact Finset.mem_erase.mpr ⟨by simp [embTwo], hiS⟩

/-- **Four-term star recurrence on `P_n^*`**: for all `1 ≤ r` and `i + 2 < n` (in 0-indexed
`Fin n`, i.e., `1 ≤ i ≤ n - 2` in 1-indexed notation),
`|\mathcal{I}_{p_i}^{(r)}(P_n^*)| = |\mathcal{I}_{p_i}^{(r)}(P_{n-1}^*)| +
|\mathcal{I}_{p_i}^{(r-1)}(P_{n-1}^*)| + |\mathcal{I}_{p_i}^{(r-1)}(P_{n-2}^*)| +
|\mathcal{I}_{p_i}^{(r-2)}(P_{n-2}^*)|`. -/
theorem card_indepStar_coronaK1_pathGraph_recurrence {n r i : ℕ} (hr : 1 ≤ r) (hi : i + 2 < n) :
    (((pathGraph n).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).card =
      (((pathGraph (n - 1)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 1)).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 2) (.inr ⟨i, by omega⟩)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change (((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).card =
    (((pathGraph (m + 1)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)).card +
    (((pathGraph (m + 1)).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card +
    (((pathGraph m).coronaK1).indepStar (r - 1) (.inr ⟨i, by omega⟩)).card +
    (((pathGraph m).coronaK1).indepStar (r - 2) (.inr ⟨i, by omega⟩)).card
  let ℱ := ((pathGraph (m + 2)).coronaK1).indepStar r (.inr ⟨i, by omega⟩)
  let pLast : Fin (m + 2) ⊕ Fin (m + 2) := .inr (Fin.last (m + 1))
  let xLast : Fin (m + 2) ⊕ Fin (m + 2) := .inl (Fin.last (m + 1))
  let pPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inr ⟨m, by omega⟩
  have h1 : ℱ.card = (ℱ.filter (pLast ∈ ·)).card + (ℱ.filter (pLast ∉ ·)).card :=
    (Finset.card_filter_add_card_filter_not (s := ℱ) (pLast ∈ ·)).symm
  have h2 : (ℱ.filter (pLast ∉ ·)).card =
      (ℱ.filter (fun S ↦ pLast ∉ S ∧ xLast ∉ S)).card +
      (ℱ.filter (fun S ↦ pLast ∉ S ∧ xLast ∈ S)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := ℱ.filter (pLast ∉ ·)) (xLast ∉ ·)]
    congr 1 <;> exact congrArg Finset.card (by ext S; simp [and_assoc])
  have h3 : (ℱ.filter (fun S ↦ pLast ∉ S ∧ xLast ∈ S)).card =
      (ℱ.filter (fun S ↦ xLast ∈ S ∧ pPrev ∉ S)).card +
      (ℱ.filter (fun S ↦ xLast ∈ S ∧ pPrev ∈ S)).card := by
    have heq : ℱ.filter (fun S ↦ pLast ∉ S ∧ xLast ∈ S) = ℱ.filter (xLast ∈ ·) := by
      ext S; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hS, _, hx⟩ ↦ ⟨hS, hx⟩, fun ⟨hS, hx⟩ ↦ ⟨hS, fun hp ↦ ?_, hx⟩⟩
      exact (mem_indepStar_iff.mp hS).1.isIndepSet hx hp (by simp [xLast, pLast])
        (by rw [coronaK1_adj_inl_inr])
    rw [heq, ← Finset.card_filter_add_card_filter_not (s := ℱ.filter (xLast ∈ ·)) (pPrev ∉ ·)]
    congr 1 <;> exact congrArg Finset.card (by ext S; simp [and_assoc])
  have ha := card_filter_inr_last_eq (m := m) (r := r) (i := i) hr (by omega)
  have hb := card_filter_both_notMem_last_eq (m := m) (r := r) (i := i) (by omega)
  have hc := card_filter_inl_last_notMem_prev_eq (m := m) (r := r) (i := i) hr (by omega)
  have hd := card_filter_inl_last_mem_prev_eq (m := m) (r := r) (i := i) (by omega)
  dsimp only [ℱ, pLast, xLast, pPrev] at h1 h2 h3
  omega

/-- Totalized-subtraction-free `ℤ`-indexed star recurrence on `P_n^*` for `1 ≤ r` and
`i + 2 < n`. -/
theorem card_indepStarZ_coronaK1_pathGraph_recurrence {n r i : ℕ} (hr : 1 ≤ r) (hi : i + 2 < n) :
    (((pathGraph n).coronaK1).indepStarZ r (.inr ⟨i, by omega⟩)).card =
      (((pathGraph (n - 1)).coronaK1).indepStarZ r (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 1)).coronaK1).indepStarZ ((r : ℤ) - 1) (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStarZ ((r : ℤ) - 1) (.inr ⟨i, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStarZ ((r : ℤ) - 2) (.inr ⟨i, by omega⟩)).card := by
  have h1 : (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) := by omega
  have hrec := card_indepStar_coronaK1_pathGraph_recurrence hr hi
  simp only [indepStarZ_natCast, h1]
  rw [hrec]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp [indepStarZ_of_neg]
  · have h2 : (r : ℤ) - 2 = ((r - 2 : ℕ) : ℤ) := by omega
    simp only [h2, indepStarZ_natCast]

/-- **Reflection symmetry recurrences for `p_n` and `p_{n-1}`**: for `4 ≤ n` and `1 ≤ r`, both
`p_n` (0-indexed `n - 1`) and `p_{n-1}` (0-indexed `n - 2`) satisfy the reflected four-term
recurrences in terms of `p_1` (`0`) and `p_2` (`1`). -/
theorem card_indepStar_coronaK1_pathGraph_symmetry {n r : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r) :
    (((pathGraph n).coronaK1).indepStar r (.inr ⟨n - 1, by omega⟩)).card =
      (((pathGraph (n - 1)).coronaK1).indepStar r (.inr ⟨0, by omega⟩)).card +
      (((pathGraph (n - 1)).coronaK1).indepStar (r - 1) (.inr ⟨0, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 1) (.inr ⟨0, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 2) (.inr ⟨0, by omega⟩)).card ∧
    (((pathGraph n).coronaK1).indepStar r (.inr ⟨n - 2, by omega⟩)).card =
      (((pathGraph (n - 1)).coronaK1).indepStar r (.inr ⟨1, by omega⟩)).card +
      (((pathGraph (n - 1)).coronaK1).indepStar (r - 1) (.inr ⟨1, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 1) (.inr ⟨1, by omega⟩)).card +
      (((pathGraph (n - 2)).coronaK1).indepStar (r - 2) (.inr ⟨1, by omega⟩)).card := by
  have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp
  have hrev1 : (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ := by ext; simp
  refine ⟨?_, ?_⟩
  · rw [← hrev0, card_indepStar_coronaK1_pathGraph_inr_rev]
    exact card_indepStar_coronaK1_pathGraph_recurrence hr (by omega)
  · rw [← hrev1, card_indepStar_coronaK1_pathGraph_inr_rev]
    exact card_indepStar_coronaK1_pathGraph_recurrence hr (by omega)

end PathStarRecurrence

/-! ### 3. Shifted Fibonacci Numbers, Top-Slice Counts, and Maximum Product -/

section ShiftedFibonacci

/-- Shifted Fibonacci numbers `F(0) = 1`, `F(1) = 2`, `F(n + 2) = F(n + 1) + F(n)`. -/
def shiftedFib : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => shiftedFib (n + 1) + shiftedFib n

@[simp] theorem shiftedFib_zero : shiftedFib 0 = 1 := rfl
@[simp] theorem shiftedFib_one : shiftedFib 1 = 2 := rfl
@[simp] theorem shiftedFib_add_two (n : ℕ) :
    shiftedFib (n + 2) = shiftedFib (n + 1) + shiftedFib n := rfl

/-- Connection to Mathlib's `Nat.fib`: `shiftedFib n = Nat.fib (n + 2)`. -/
theorem shiftedFib_eq_fib_add_two : ∀ n : ℕ, shiftedFib n = Nat.fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [shiftedFib_add_two, shiftedFib_eq_fib_add_two (n + 1), shiftedFib_eq_fib_add_two n,
      show n + 2 + 2 = (n + 2) + 1 + 1 by omega, Nat.fib_add_two (n := n + 2),
      show n + 1 + 2 = n + 2 + 1 by omega]
    exact add_comm (Nat.fib (n + 2 + 1)) (Nat.fib (n + 2))

/-- Every shifted Fibonacci number is at least `1`. -/
theorem shiftedFib_pos : ∀ n : ℕ, 1 ≤ shiftedFib n
  | 0 => le_rfl
  | 1 => by decide
  | n + 2 => by have := shiftedFib_pos (n + 1); rw [shiftedFib_add_two]; omega

/-- Monotonicity of `shiftedFib`. -/
theorem shiftedFib_mono {a b : ℕ} (h : a ≤ b) : shiftedFib a ≤ shiftedFib b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rcases m with _ | m'
    · exact ih.trans (by decide)
    · rw [shiftedFib_add_two]; omega

/-- **Top-slice independent-set count on `P_n^*`**: `|\mathcal{I}^{(n)}(P_n^*)| = F(n)` for all
`n : ℕ`. -/
theorem card_indepSetsOfCard_coronaK1_pathGraph_self :
    ∀ n : ℕ, (((pathGraph n).coronaK1).indepSetsOfCard n).card = shiftedFib n
  | 0 => by simp
  | 1 => by
    have heq : ((pathGraph 1).coronaK1).indepSetsOfCard 1 = {{.inl 0}, {.inr 0}} := by
      ext S
      simp only [mem_indepSetsOfCard_iff, isNIndepSet_iff, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, hcard⟩ ↦ ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        rcases x with i | i <;> fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨by simp [IsIndepSet], Finset.card_singleton _⟩
    rw [heq, Finset.card_pair (by decide), shiftedFib_one]
  | m + 2 => by
    set ℐ := ((pathGraph (m + 2)).coronaK1).indepSetsOfCard (m + 2)
    let pLast : Fin (m + 2) ⊕ Fin (m + 2) := .inr (Fin.last (m + 1))
    let xLast : Fin (m + 2) ⊕ Fin (m + 2) := .inl (Fin.last (m + 1))
    let pPrev : Fin (m + 2) ⊕ Fin (m + 2) := .inr ⟨m, by omega⟩
    have hpart : ℐ.card = (ℐ.filter (pLast ∈ ·)).card + (ℐ.filter (pLast ∉ ·)).card :=
      (Finset.card_filter_add_card_filter_not (s := ℐ) (pLast ∈ ·)).symm
    have h1 : (ℐ.filter (pLast ∈ ·)).card =
        (((pathGraph (m + 1)).coronaK1).indepSetsOfCard (m + 1)).card := by
      refine Finset.card_bij (fun (T : Finset (Fin (m + 1) ⊕ Fin (m + 1))) _ ↦
          insert pLast (T.map (embStep1 m))) ?_ ?_ ?_ |>.symm
      · intro T hT
        obtain ⟨hT_ind, hT_card⟩ := mem_indepSetsOfCard_iff.mp hT
        rw [Finset.mem_filter, mem_indepSetsOfCard_iff, isNIndepSet_iff]
        exact ⟨⟨isIndepSet_insert_pLast_embStep1 hT_ind,
          by rw [Finset.card_insert_of_notMem (notMem_map_embStep1_last T).1,
            Finset.card_map, hT_card]⟩, Finset.mem_insert_self _ _⟩
      · intro T₁ _ T₂ _ heq
        have herase := congrArg (fun S ↦ S.erase pLast) heq
        rw [Finset.erase_insert (notMem_map_embStep1_last T₁).1,
          Finset.erase_insert (notMem_map_embStep1_last T₂).1] at herase
        exact Finset.map_injective (embStep1 m) herase
      · intro S hS
        obtain ⟨hS_mem, hpS⟩ := Finset.mem_filter.mp hS
        obtain ⟨hS_ind, hS_card⟩ := mem_indepSetsOfCard_iff.mp hS_mem
        have hx_not : xLast ∉ S := fun hxS ↦
          hS_ind hxS hpS (by simp [xLast, pLast]) (by simp [xLast, pLast])
        obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embStep1_spec
          (hS_ind.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
          (fun h ↦ hx_not (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)
        rw [Finset.card_erase_of_mem hpS, hS_card] at hT_card
        refine ⟨_, ?_, by rw [hmap, Finset.insert_erase hpS]⟩
        rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]; exact ⟨hT_ind, hT_card⟩
    have h2 : (ℐ.filter (pLast ∉ ·)).card =
        (((pathGraph m).coronaK1).indepSetsOfCard m).card := by
      refine Finset.card_bij (fun (T : Finset (Fin m ⊕ Fin m)) _ ↦
          insert xLast (insert pPrev (T.map (embTwo m)))) ?_ ?_ ?_ |>.symm
      · intro T hT
        obtain ⟨hT_ind, hT_card⟩ := mem_indepSetsOfCard_iff.mp hT
        have hx_not : xLast ∉ insert pPrev (T.map (embTwo m)) := by
          simp [xLast, pPrev, (notMem_map_embTwo_tail T).1]
        rw [Finset.mem_filter, mem_indepSetsOfCard_iff, isNIndepSet_iff]
        refine ⟨⟨isIndepSet_insert_xLast_pPrev_embTwo hT_ind,
          by rw [Finset.card_insert_of_notMem hx_not,
            Finset.card_insert_of_notMem (notMem_map_embTwo_tail T).2,
            Finset.card_map, hT_card]⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
        refine ⟨by simp [pLast, xLast], by simp [pLast, pPrev, Fin.ext_iff], ?_⟩
        rintro (j | j) _ h
        · exact Sum.inl_ne_inr h
        · have : (j : ℕ) = m + 1 := congrArg Fin.val (Sum.inr.inj h)
          have := j.isLt; omega
      · intro T₁ _ T₂ _ heq
        have h1' : xLast ∉ insert pPrev (T₁.map (embTwo m)) := by
          simp [xLast, pPrev, (notMem_map_embTwo_tail T₁).1]
        have h2' : xLast ∉ insert pPrev (T₂.map (embTwo m)) := by
          simp [xLast, pPrev, (notMem_map_embTwo_tail T₂).1]
        have herase := congrArg (fun S ↦ (S.erase xLast).erase pPrev) heq
        rw [Finset.erase_insert h1', Finset.erase_insert (notMem_map_embTwo_tail T₁).2,
          Finset.erase_insert h2', Finset.erase_insert (notMem_map_embTwo_tail T₂).2] at herase
        exact Finset.map_injective (embTwo m) herase
      · intro S hS
        obtain ⟨hS_mem, hpLast_not⟩ := Finset.mem_filter.mp hS
        have hS_cor : ((pathGraph (m + 2)).coronaK1).indepSetsOfCard
            (Fintype.card (Fin (m + 2))) = ℐ := by simp [ℐ]
        obtain ⟨hS_ind, hxor⟩ := mem_indepSetsOfCard_card_coronaK1_iff.mp (hS_cor ▸ hS_mem)
        have hxS : xLast ∈ S := by
          rcases hxor (Fin.last (m + 1)) with ⟨hl, _⟩ | ⟨_, hr⟩
          exacts [hl, (hpLast_not hr).elim]
        have hxPrev_not : (.inl ⟨m, by omega⟩ : Fin (m + 2) ⊕ Fin (m + 2)) ∉ S := fun hxPS ↦
          hS_ind hxS hxPS (by simp [xLast, Fin.ext_iff]) (by simp [xLast, pathGraph_adj])
        have hpPrevS : pPrev ∈ S := by
          rcases hxor ⟨m, by omega⟩ with ⟨hl, _⟩ | ⟨_, hr⟩
          exacts [(hxPrev_not hl).elim, hr]
        let U := (S.erase xLast).erase pPrev
        have hU_sub : U ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        obtain ⟨hmap, hT_ind, hT_card⟩ := preimage_embTwo_spec
          (hS_ind.mono (Finset.coe_subset.mpr hU_sub))
          (fun h ↦ Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h))
          (fun h ↦ hpLast_not (hU_sub h))
          (fun h ↦ hxPrev_not (hU_sub h))
          (Finset.notMem_erase _ _)
        have hpPrev_er : pPrev ∈ S.erase xLast :=
          Finset.mem_erase.mpr ⟨by simp [pPrev, xLast], hpPrevS⟩
        rw [Finset.card_erase_of_mem hpPrev_er, Finset.card_erase_of_mem hxS,
          (mem_indepSetsOfCard_iff.mp hS_mem).card_eq] at hT_card
        refine ⟨_, ?_, by rw [hmap, Finset.insert_erase hpPrev_er, Finset.insert_erase hxS]⟩
        rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]; exact ⟨hT_ind, hT_card⟩
    rw [hpart, h1, h2, card_indepSetsOfCard_coronaK1_pathGraph_self (m + 1),
      card_indepSetsOfCard_coronaK1_pathGraph_self m, shiftedFib_add_two]

private def embLeft {n : ℕ} (k : Fin n) : Fin k ⊕ Fin k ↪ Fin n ⊕ Fin n :=
  Function.Embedding.sumMap ⟨fun j ↦ ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    ⟨fun j ↦ ⟨j, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private def embRight {n : ℕ} (k : Fin n) :
    Fin (n - 1 - k) ⊕ Fin (n - 1 - k) ↪ Fin n ⊕ Fin n :=
  Function.Embedding.sumMap
    ⟨fun j ↦ ⟨k + 1 + j, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    ⟨fun j ↦ ⟨k + 1 + j, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

@[simp] private lemma embLeft_inl {n : ℕ} (k : Fin n) (j : Fin k) :
    embLeft k (.inl j) = .inl ⟨j, by omega⟩ := rfl

@[simp] private lemma embLeft_inr {n : ℕ} (k : Fin n) (j : Fin k) :
    embLeft k (.inr j) = .inr ⟨j, by omega⟩ := rfl

@[simp] private lemma embRight_inl {n : ℕ} (k : Fin n) (j : Fin (n - 1 - k)) :
    embRight k (.inl j) = .inl ⟨k + 1 + j, by omega⟩ := rfl

@[simp] private lemma embRight_inr {n : ℕ} (k : Fin n) (j : Fin (n - 1 - k)) :
    embRight k (.inr j) = .inr ⟨k + 1 + j, by omega⟩ := rfl

private lemma adj_embLeft_iff {n : ℕ} (k : Fin n) (x y : Fin k ⊕ Fin k) :
    ((pathGraph n).coronaK1).Adj (embLeft k x) (embLeft k y) ↔
      ((pathGraph k).coronaK1).Adj x y := by
  rcases x with a | a <;> rcases y with b | b <;>
    simp [embLeft_inl, embLeft_inr, pathGraph_adj, Fin.ext_iff]

private lemma adj_embRight_iff {n : ℕ} (k : Fin n)
    (x y : Fin (n - 1 - k) ⊕ Fin (n - 1 - k)) :
    ((pathGraph n).coronaK1).Adj (embRight k x) (embRight k y) ↔
      ((pathGraph (n - 1 - k)).coronaK1).Adj x y := by
  rcases x with a | a <;> rcases y with b | b <;>
    simp [embRight_inl, embRight_inr, pathGraph_adj] <;> omega

private lemma notMem_embLeft_union_embRight {n : ℕ} (k : Fin n)
    (A : Finset (Fin k ⊕ Fin k)) (B : Finset (Fin (n - 1 - k) ⊕ Fin (n - 1 - k))) :
    (.inr k : Fin n ⊕ Fin n) ∉ A.map (embLeft k) ∪ B.map (embRight k) := by
  simp only [Finset.mem_union, Finset.mem_map]
  rintro (⟨a | a, _, h⟩ | ⟨b | b, _, h⟩) <;> simp [Fin.ext_iff] at h
  · have := a.isLt; omega
  · have := b.isLt; omega

/-- **Top-slice pendant star product formula on `P_n^*`**: for all `k : Fin n` (0-indexed),
`|\mathcal{I}^{(n)}_{p_k}(P_n^*)| = F(k) \cdot F(n - 1 - k)`. -/
theorem card_indepStar_coronaK1_pathGraph_self (n : ℕ) (k : Fin n) :
    (((pathGraph n).coronaK1).indepStar n (.inr k)).card =
      shiftedFib k * shiftedFib (n - 1 - k) := by
  rw [← card_indepSetsOfCard_coronaK1_pathGraph_self k,
    ← card_indepSetsOfCard_coronaK1_pathGraph_self (n - 1 - k), ← Finset.card_product]
  refine Finset.card_bij
    (fun (p : Finset (Fin k ⊕ Fin k) × Finset (Fin (n - 1 - k) ⊕ Fin (n - 1 - k))) _ ↦
      insert (.inr k) (p.1.map (embLeft k) ∪ p.2.map (embRight k))) ?_ ?_ ?_ |>.symm
  · rintro ⟨A, B⟩ hAB
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    obtain ⟨hA_ind, hA_card⟩ := mem_indepSetsOfCard_iff.mp hA
    obtain ⟨hB_ind, hB_card⟩ := mem_indepSetsOfCard_iff.mp hB
    have hdisj_AB : Disjoint (A.map (embLeft k)) (B.map (embRight k)) := by
      rw [Finset.disjoint_left]; intro u huA huB
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp huA
      obtain ⟨b, _, heq⟩ := Finset.mem_map.mp huB
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Fin.ext_iff] at heq <;> (have := a.isLt; omega)
    rw [mem_indepStar_iff, isNIndepSet_iff]
    refine ⟨⟨fun u hu v hv hne hadj ↦ ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_map, Set.mem_insert_iff,
        Set.mem_union, Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with rfl | ⟨u', hu', rfl⟩ | ⟨u', hu', rfl⟩ <;>
        rcases hv with rfl | ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩
      · exact hne rfl
      · rcases v' with b | b <;> simp [Fin.ext_iff] at hadj; have := b.isLt; omega
      · rcases v' with b | b <;> simp [Fin.ext_iff] at hadj; have := b.isLt; omega
      · rcases u' with a | a <;> simp [Fin.ext_iff] at hadj; have := a.isLt; omega
      · exact hA_ind hu' hv' (fun h ↦ hne (congrArg (embLeft k) h))
          ((adj_embLeft_iff k u' v').mp hadj)
      · rcases u' with a | a <;> rcases v' with b | b <;>
          simp [pathGraph_adj, Fin.ext_iff] at hadj <;> (have := a.isLt; omega)
      · rcases u' with a | a <;> simp [Fin.ext_iff] at hadj; have := a.isLt; omega
      · rcases u' with a | a <;> rcases v' with b | b <;>
          simp [pathGraph_adj, Fin.ext_iff] at hadj <;> (have := b.isLt; omega)
      · exact hB_ind hu' hv' (fun h ↦ hne (congrArg (embRight k) h))
          ((adj_embRight_iff k u' v').mp hadj)
    · rw [Finset.card_insert_of_notMem (notMem_embLeft_union_embRight k A B),
        Finset.card_union_of_disjoint hdisj_AB, Finset.card_map, Finset.card_map,
        hA_card, hB_card]
      have := k.isLt; omega
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    have herase := congrArg (fun S ↦ S.erase (.inr k)) heq
    rw [Finset.erase_insert (notMem_embLeft_union_embRight k A₁ B₁),
      Finset.erase_insert (notMem_embLeft_union_embRight k A₂ B₂)] at herase
    have hL_eq : A₁.map (embLeft k) = A₂.map (embLeft k) := by
      ext u; have hu := congrArg (u ∈ ·) herase
      simp only [Finset.mem_union] at hu
      refine ⟨fun h ↦ (hu.mp (Or.inl h)).resolve_right fun hB ↦ ?_,
        fun h ↦ (hu.mpr (Or.inl h)).resolve_right fun hB ↦ ?_⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hB
        rcases a with a | a <;> rcases b with b | b <;>
          simp [Fin.ext_iff] at hb <;> (have := a.isLt; omega)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hB
        rcases a with a | a <;> rcases b with b | b <;>
          simp [Fin.ext_iff] at hb <;> (have := a.isLt; omega)
    have hR_eq : B₁.map (embRight k) = B₂.map (embRight k) := by
      ext u; have hu := congrArg (u ∈ ·) herase
      simp only [Finset.mem_union] at hu
      refine ⟨fun h ↦ (hu.mp (Or.inr h)).resolve_left fun hA ↦ ?_,
        fun h ↦ (hu.mpr (Or.inr h)).resolve_left fun hA ↦ ?_⟩
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h; obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hA
        rcases a with a | a <;> rcases b with b | b <;>
          simp [Fin.ext_iff] at ha <;> (have := a.isLt; omega)
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h; obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hA
        rcases a with a | a <;> rcases b with b | b <;>
          simp [Fin.ext_iff] at ha <;> (have := a.isLt; omega)
    exact Prod.ext
      (Finset.map_injective (embLeft k) hL_eq) (Finset.map_injective (embRight k) hR_eq)
  · intro S hS
    obtain ⟨hS_mem, hkS⟩ := mem_indepStar_iff.mp hS
    have hS_cor : ((pathGraph n).coronaK1).indepSetsOfCard (Fintype.card (Fin n)) =
        ((pathGraph n).coronaK1).indepSetsOfCard n := by simp
    obtain ⟨hS_ind, hxor⟩ := mem_indepSetsOfCard_card_coronaK1_iff.mp
      (Eq.mp (congrArg (S ∈ ·) hS_cor.symm) (mem_indepSetsOfCard_iff.mpr hS_mem))
    let idxVal : Fin n ⊕ Fin n → ℕ := Sum.elim (fun x ↦ (x : ℕ)) (fun x ↦ (x : ℕ))
    let A := S.preimage (embLeft k) (embLeft k).injective.injOn
    let B := S.preimage (embRight k) (embRight k).injective.injOn
    have hA_map : A.map (embLeft k) = S.filter (fun u ↦ idxVal u < (k : ℕ)) := by
      ext u; simp only [A, idxVal, Finset.mem_map, Finset.mem_preimage, Finset.mem_filter]
      rcases u with a | a <;> constructor
      · rintro ⟨j | j, hj, h⟩
        · have haj : (j : ℕ) = a := congrArg Fin.val (Sum.inl.inj h)
          have hjlt := j.isLt
          have heq : embLeft k (.inl j) = .inl a := congrArg Sum.inl (Fin.ext haj)
          exact ⟨heq ▸ hj, by dsimp; omega⟩
        · exact absurd h Sum.inr_ne_inl
      · rintro ⟨ha, hlt⟩; exact ⟨.inl ⟨a, hlt⟩, ha, rfl⟩
      · rintro ⟨j | j, hj, h⟩
        · exact absurd h Sum.inl_ne_inr
        · have haj : (j : ℕ) = a := congrArg Fin.val (Sum.inr.inj h)
          have hjlt := j.isLt
          have heq : embLeft k (.inr j) = .inr a := congrArg Sum.inr (Fin.ext haj)
          exact ⟨heq ▸ hj, by dsimp; omega⟩
      · rintro ⟨ha, hlt⟩; exact ⟨.inr ⟨a, hlt⟩, ha, rfl⟩
    have hB_map : B.map (embRight k) = S.filter (fun u ↦ (k : ℕ) < idxVal u) := by
      ext u; simp only [B, idxVal, Finset.mem_map, Finset.mem_preimage, Finset.mem_filter]
      rcases u with a | a <;> constructor
      · rintro ⟨j | j, hj, h⟩
        · have haj : (k : ℕ) + 1 + j = a := congrArg Fin.val (Sum.inl.inj h)
          have heq : embRight k (.inl j) = .inl a := congrArg Sum.inl (Fin.ext haj)
          exact ⟨heq ▸ hj, by dsimp; omega⟩
        · exact absurd h Sum.inr_ne_inl
      · rintro ⟨ha, hgt⟩; dsimp at hgt; have := a.isLt
        have heq : embRight k (.inl ⟨(a : ℕ) - ((k : ℕ) + 1), by omega⟩) = .inl a :=
          congrArg Sum.inl (Fin.ext (by change (k : ℕ) + 1 + ((a : ℕ) - ((k : ℕ) + 1)) = a; omega))
        exact ⟨.inl ⟨(a : ℕ) - ((k : ℕ) + 1), by omega⟩, heq ▸ ha, heq⟩
      · rintro ⟨j | j, hj, h⟩
        · exact absurd h Sum.inl_ne_inr
        · have haj : (k : ℕ) + 1 + j = a := congrArg Fin.val (Sum.inr.inj h)
          have heq : embRight k (.inr j) = .inr a := congrArg Sum.inr (Fin.ext haj)
          exact ⟨heq ▸ hj, by dsimp; omega⟩
      · rintro ⟨ha, hgt⟩; dsimp at hgt; have := a.isLt
        have heq : embRight k (.inr ⟨(a : ℕ) - ((k : ℕ) + 1), by omega⟩) = .inr a :=
          congrArg Sum.inr (Fin.ext (by change (k : ℕ) + 1 + ((a : ℕ) - ((k : ℕ) + 1)) = a; omega))
        exact ⟨.inr ⟨(a : ℕ) - ((k : ℕ) + 1), by omega⟩, heq ▸ ha, heq⟩
    have hS_eq : insert (.inr k) (A.map (embLeft k) ∪ B.map (embRight k)) = S := by
      rw [hA_map, hB_map]; ext u
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, idxVal]
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro (rfl | ⟨hu, _⟩ | ⟨hu, _⟩) <;> assumption
      · rcases u with a | a
        · rcases lt_trichotomy (a : ℕ) k with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hu, hlt⟩)
          · have hak : a = k := Fin.ext heq
            exact absurd (hak ▸ hu) fun hl ↦ hS_ind hl hkS Sum.inl_ne_inr (by simp)
          · exact Or.inr (Or.inr ⟨hu, hgt⟩)
        · rcases lt_trichotomy (a : ℕ) k with hlt | heq | hgt
          · exact Or.inr (Or.inl ⟨hu, hlt⟩)
          · exact Or.inl (congrArg Sum.inr (Fin.ext heq))
          · exact Or.inr (Or.inr ⟨hu, hgt⟩)
    have hidx_inj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, idxVal u₁ = idxVal u₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      rcases u₁ with a | a <;> rcases u₂ with b | b
      · exact congrArg Sum.inl (Fin.ext heq)
      · exfalso; have hab : a = b := Fin.ext heq
        exact hS_ind hu₁ (hab ▸ hu₂) Sum.inl_ne_inr (by simp)
      · exfalso; have hab : a = b := Fin.ext heq
        exact hS_ind hu₁ (hab ▸ hu₂) Sum.inr_ne_inl (by simp)
      · exact congrArg Sum.inr (Fin.ext heq)
    refine ⟨(A, B), Finset.mem_product.mpr ⟨?_, ?_⟩, hS_eq⟩
    · rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]
      refine ⟨fun u hu v hv hne hadj ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
        exact hS_ind hu hv ((embLeft k).injective.ne hne) ((adj_embLeft_iff k u v).mpr hadj)
      · rw [← Finset.card_map (embLeft k), hA_map]
        conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
        refine Finset.card_bij
          (fun (u : Fin n ⊕ Fin n) (hu : u ∈ S.filter (fun u ↦ idxVal u < (k : ℕ))) ↦
            (⟨idxVal u, (Finset.mem_filter.mp hu).2⟩ : Fin k))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq ↦
            hidx_inj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1
              (Fin.mk.inj heq))
          (fun j _ ↦ ?_)
        have hjlt : (j : ℕ) < n := by have := j.isLt; omega
        rcases hxor ⟨j, hjlt⟩ with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact ⟨.inl ⟨j, hjlt⟩, Finset.mem_filter.mpr ⟨hl, by simp [idxVal]⟩, Fin.ext rfl⟩
        · exact ⟨.inr ⟨j, hjlt⟩, Finset.mem_filter.mpr ⟨hr, by simp [idxVal]⟩, Fin.ext rfl⟩
    · rw [mem_indepSetsOfCard_iff, isNIndepSet_iff]
      refine ⟨fun u hu v hv hne hadj ↦ ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
        exact hS_ind hu hv ((embRight k).injective.ne hne) ((adj_embRight_iff k u v).mpr hadj)
      · rw [← Finset.card_map (embRight k), hB_map]
        conv_rhs => rw [← Fintype.card_fin (n - 1 - k), ← Finset.card_univ]
        refine Finset.card_bij
          (fun (u : Fin n ⊕ Fin n) (hu : u ∈ S.filter (fun u ↦ (k : ℕ) < idxVal u)) ↦
            (⟨idxVal u - (k + 1), by
              have hlt : idxVal u < n := by rcases u with a | a <;> exact a.isLt
              have hgt := (Finset.mem_filter.mp hu).2
              omega⟩ : Fin (n - 1 - k)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
          (fun j _ ↦ ?_)
        · have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2
          have hv := Fin.mk.inj heq
          exact hidx_inj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1 (by omega)
        · have hjlt : (k : ℕ) + 1 + (j : ℕ) < n := by have := j.isLt; omega
          rcases hxor ⟨k + 1 + j, hjlt⟩ with ⟨hl, _⟩ | ⟨_, hr⟩
          · refine ⟨.inl ⟨k + 1 + j, hjlt⟩,
              Finset.mem_filter.mpr ⟨hl, by simp [idxVal]; omega⟩, Fin.ext ?_⟩
            dsimp [idxVal]; omega
          · refine ⟨.inr ⟨k + 1 + j, hjlt⟩,
              Finset.mem_filter.mpr ⟨hr, by simp [idxVal]; omega⟩, Fin.ext ?_⟩
            dsimp [idxVal]; omega

/-- At `n = 1` and `1 ≤ k ≤ n`, both `k = 2` and `n - 1 = 0` lie outside `{1, ..., n}`. -/
theorem not_two_le_one_and_sub_one_eq_zero : ¬ (2 ≤ 1) ∧ 1 - 1 = 0 := ⟨by decide, rfl⟩

/-- Elementary Fibonacci product bound: `F(a) * F(b) ≤ 2 * F(a + b - 1)` for all `1 ≤ a, b`. -/
theorem shiftedFib_mul_le_two_mul_shiftedFib :
    ∀ a : ℕ, 1 ≤ a → ∀ b : ℕ, 1 ≤ b → shiftedFib a * shiftedFib b ≤ 2 * shiftedFib (a + b - 1)
  | 0, ha, _, _ => by omega
  | 1, _, b, _ => by simp
  | 2, _, b, hb => by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rcases m with _ | m'
    · decide
    · rw [show 2 + (m' + 1 + 1) - 1 = (m' + 1) + 2 by omega, shiftedFib_add_two (m' + 1),
        shiftedFib_add_two m']
      have h2 : shiftedFib 2 = 3 := rfl
      rw [h2]
      have hm := shiftedFib_mono (by omega : m' ≤ m' + 1)
      omega
  | a' + 3, _, b, hb => by
    have h1 := shiftedFib_mul_le_two_mul_shiftedFib (a' + 2) (by omega) b hb
    have h2 := shiftedFib_mul_le_two_mul_shiftedFib (a' + 1) (by omega) b hb
    rw [shiftedFib_add_two (a' + 1), show a' + 1 + 1 = a' + 2 by omega, Nat.add_mul,
      show a' + 3 + b - 1 = (a' + 1 + b - 1) + 2 by omega,
      shiftedFib_add_two (a' + 1 + b - 1),
      show a' + 1 + b - 1 + 1 = a' + 2 + b - 1 by omega, Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- **Maximization of `f(k) = F(k - 1) * F(n - k)` at `k = 2` and `k = n - 1`**: for all `2 ≤ n`
and `1 ≤ k ≤ n`, `f(k) ≤ f(2) = f(n - 1) = 2 * F(n - 2)`. -/
theorem shiftedFib_prod_le_second {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    shiftedFib (k - 1) * shiftedFib (n - k) ≤ shiftedFib (2 - 1) * shiftedFib (n - 2) ∧
      shiftedFib (2 - 1) * shiftedFib (n - 2) =
        shiftedFib ((n - 1) - 1) * shiftedFib (n - (n - 1)) := by
  have hsymm : shiftedFib (2 - 1) * shiftedFib (n - 2) =
      shiftedFib ((n - 1) - 1) * shiftedFib (n - (n - 1)) := by
    rw [show 2 - 1 = 1 by omega, show n - (n - 1) = 1 by omega, show n - 1 - 1 = n - 2 by omega,
      Nat.mul_comm]
  refine ⟨?_, hsymm⟩
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [Nat.sub_self, shiftedFib_zero, one_mul, show 2 - 1 = 1 by omega, shiftedFib_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    rcases m with _ | m'
    · decide
    · rw [shiftedFib_add_two]; have := shiftedFib_mono (by omega : m' ≤ m' + 1); omega
  · rcases eq_or_lt_of_le hkn with rfl | hkn1
    · simp only [Nat.sub_self, shiftedFib_zero, mul_one, show 2 - 1 = 1 by omega, shiftedFib_one]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rcases m with _ | m'
      · decide
      · rw [shiftedFib_add_two]; have := shiftedFib_mono (by omega : m' ≤ m' + 1); omega
    · have h := shiftedFib_mul_le_two_mul_shiftedFib (k - 1) (by omega) (n - k) (by omega)
      rw [show k - 1 + (n - k) - 1 = n - 2 by omega] at h
      rw [show 2 - 1 = 1 by omega, shiftedFib_one]
      exact h

/-- **Maximum `n`-stars of `P_n^*`**: for `2 ≤ n`, the pendant `n`-stars at the second outermost
vertices (`1` and `n - 2` in 0-indexed `Fin n`) achieve maximum cardinality among all `n`-stars of
`P_n^*`. -/
theorem card_indepStar_coronaK1_pathGraph_self_le_second {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n ⊕ Fin n) :
    (((pathGraph n).coronaK1).indepStar n v).card ≤
      (((pathGraph n).coronaK1).indepStar n (.inr ⟨1, by omega⟩)).card ∧
    (((pathGraph n).coronaK1).indepStar n (.inr ⟨n - 2, by omega⟩)).card =
      (((pathGraph n).coronaK1).indepStar n (.inr ⟨1, by omega⟩)).card := by
  have hrev : (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ := by ext; simp
  have heq : (((pathGraph n).coronaK1).indepStar n (.inr ⟨n - 2, by omega⟩)).card =
      (((pathGraph n).coronaK1).indepStar n (.inr ⟨1, by omega⟩)).card := by
    rw [← hrev, card_indepStar_coronaK1_pathGraph_inr_rev]
  refine ⟨?_, heq⟩
  obtain ⟨k, hk⟩ := card_indepStar_coronaK1_le_pendant (pathGraph n) n v
  refine hk.trans ?_
  rw [card_indepStar_coronaK1_pathGraph_self n k,
    card_indepStar_coronaK1_pathGraph_self n ⟨1, by omega⟩]
  have hprod := (shiftedFib_prod_le_second hn (by omega : 1 ≤ (k : ℕ) + 1) (by omega)).1
  rw [show (k : ℕ) + 1 - 1 = (k : ℕ) by omega,
    show n - ((k : ℕ) + 1) = n - 1 - (k : ℕ) by omega,
    show 2 - 1 = 1 by omega] at hprod
  exact hprod

end ShiftedFibonacci

end Papers.arxiv_2106_09067

end
