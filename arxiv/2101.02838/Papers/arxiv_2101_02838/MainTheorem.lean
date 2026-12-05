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

public import Papers.arxiv_2101_02838.Constructions
public import Papers.arxiv_2101_02838.Resolving

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Completeness-Resolvable Graph Classification

This module establishes the complete structural characterization of finite completeness-resolvable
graphs, formalizing Section 3 and the main classification theorem (`\label{main}`) of Min Feng,
Xuanlong Ma, and Huiling Xu, *Completeness-resolvable graphs* (`arXiv:2101.02838`):

1. **Canonical resolving subset (`inlFinset`)**: the left-summand vertex subset `[k]`
   inside `Fin k ⊕ α`, with `inlFinset_def`, `mem_inlFinset`, and `card_inlFinset`.
2. **Characterization of `(k, 2)`-CRGs**: connectedness and exact cross-distances for graphs in
   `familyB k` (`1 ≤ k`), verification that `inlFinset k (Fin k → Fin 2)` is a `(k, 2)`-CRS,
   and the classification of `(k, 2)`-CRGs (`2 ≤ k`) as graphs isomorphic to members of `familyB k`.
3. **Characterization of `(k, 3)`-CRGs**: connectedness and exact cross-distances for graphs in
   `familyC k` (`1 ≤ k`), verification that `inlFinset k (Fin k → Fin 3)` is a `(k, 3)`-CRS,
   the null-induced-subgraph and coordinate-Lipschitz conditions on `(k, 3)`-CRSs, and the
   classification of `(k, 3)`-CRGs (`2 ≤ k`) as graphs isomorphic to members of `familyC k`.
4. **Boundary cases and full classification**: characterizations of `(1, m)`-CRGs (`pathGraph`)
   and `(k, 1)`-CRGs (graphs with a universal vertex), exclusion of `m ≥ 4` when `k ≥ 2`, the
   main classification theorem `isCompletenessResolvable_iff`, and concrete `k = 2`
   non-vacuity witnesses.

## Main declarations

* `inlFinset`, `inlFinset_def`, `mem_inlFinset`, `card_inlFinset`.
* `connected_of_mem_familyB`, `dist_of_mem_familyB`,
  `isKMCompletenessResolvingSet_inlFinset_of_mem_familyB`,
  `isKMCompletenessResolvable_of_mem_familyB`, `isKMCompletenessResolvable_two_iff_mem_familyB`.
* `connected_of_mem_familyC`, `dist_of_mem_familyC`,
  `isKMCompletenessResolvingSet_inlFinset_of_mem_familyC`,
  `isKMCompletenessResolvable_of_mem_familyC`,
  `induce_eq_bot_of_isKMCompletenessResolvingSet_three`, `natAbs_dist_sub_le_one_of_adj`,
  `isKMCompletenessResolvable_three_iff_mem_familyC`.
* `isKMCompletenessResolvable_one_left_iff`, `exists_isKMCompletenessResolvable_one_left_iff`,
  `isKMCompletenessResolvable_one_right_iff`, `exists_isKMCompletenessResolvable_one_right_iff`,
  `eq_two_or_three_of_isKMCompletenessResolvable`, `isCompletenessResolvable_iff`.
* `isKMCompletenessResolvable_circGraph_top_top_two`,
  `isCompletenessResolvable_circGraph_top_top_two`,
  `isKMCompletenessResolvable_circGraph_bot_iSup_two`,
  `isCompletenessResolvable_circGraph_bot_iSup_two`,
  `not_exists_isUniversal_circGraph_bot_iSup_two`,
  `not_iso_pathGraph_circGraph_bot_iSup_two`, `isCompletenessResolvable_pathGraph_four`,
  `isCompletenessResolvable_starGraph_four`, `not_isCompletenessResolvable_bot_fin_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.02838`):

* Section 3.1 (`\label{verifyb}`, `\label{bk}`, `lines 258-308`):
  `connected_of_mem_familyB`, `dist_of_mem_familyB`,
  `isKMCompletenessResolvingSet_inlFinset_of_mem_familyB`,
  `isKMCompletenessResolvable_of_mem_familyB`, `isKMCompletenessResolvable_two_iff_mem_familyB`.
* Section 3.2 (`\label{verifyc}`, `\label{null}`, `\label{ck}`, `lines 310-380`):
  `connected_of_mem_familyC`, `dist_of_mem_familyC`,
  `isKMCompletenessResolvingSet_inlFinset_of_mem_familyC`,
  `isKMCompletenessResolvable_of_mem_familyC`,
  `induce_eq_bot_of_isKMCompletenessResolvingSet_three`, `natAbs_dist_sub_le_one_of_adj`,
  `isKMCompletenessResolvable_three_iff_mem_familyC`.
* Section 3.3 (`\label{k=1}`, `\label{m=1}`, `\label{lemma}`, `lines 381-413`) and Section 1
  (`\label{main}`, `lines 124-126`):
  `isKMCompletenessResolvable_one_left_iff`, `exists_isKMCompletenessResolvable_one_left_iff`,
  `isKMCompletenessResolvable_one_right_iff`, `exists_isKMCompletenessResolvable_one_right_iff`,
  `eq_two_or_three_of_isKMCompletenessResolvable`, `isCompletenessResolvable_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02838

open SimpleGraph

/-! ### Canonical `[k]` vertex subset inside `Fin k ⊕ α` -/

section InlFinset

/-- The canonical left-summand `Finset` embedding `Fin k` into `Fin k ⊕ α`. -/
def inlFinset (k : ℕ) (α : Type*) : Finset (Fin k ⊕ α) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Definitional expansion of `inlFinset`. -/
theorem inlFinset_def (k : ℕ) (α : Type*) :
    inlFinset k α = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl

@[simp, grind =]
theorem mem_inlFinset {k : ℕ} {α : Type*} {u : Fin k ⊕ α} :
    u ∈ inlFinset k α ↔ ∃ i : Fin k, u = .inl i := by
  simp [inlFinset, eq_comm]

@[simp]
theorem card_inlFinset (k : ℕ) (α : Type*) : (inlFinset k α).card = k := by
  simp [inlFinset]

private lemma inlFinset_nonempty {k : ℕ} (hk : 1 ≤ k) (α : Type*) :
    (inlFinset k α).Nonempty :=
  ⟨.inl ⟨0, hk⟩, by simp⟩

private lemma inlFinset_ne_univ (k : ℕ) (α : Type*) [Fintype α] [Nonempty α] :
    inlFinset k α ≠ Finset.univ := by
  intro heq
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hmem : (Sum.inr x : Fin k ⊕ α) ∈ inlFinset k α := by rw [heq]; exact Finset.mem_univ _
  simp at hmem

end InlFinset

/-! ### Shared walk and `circGraph` isomorphism helpers -/

section Helpers

private lemma exists_adj_adj_of_dist_eq_two {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (h : G.dist u v = 2) :
    ∃ x : V, G.Adj u x ∧ G.Adj x v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ x _ hux p1 =>
    cases p1 with
    | nil => simp at hp
    | @cons _ y _ hxy p2 =>
      cases p2 with
      | nil => exact ⟨x, hux, hxy⟩
      | cons _ _ => simp at hp

private lemma exists_adj_adj_adj_of_dist_eq_three {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (h : G.dist u v = 3) :
    ∃ x y : V, G.Adj u x ∧ G.Adj x y ∧ G.Adj y v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ x _ hux p1 =>
    cases p1 with
    | nil => simp at hp
    | @cons _ y _ hxy p2 =>
      cases p2 with
      | nil => simp at hp
      | @cons _ z _ hyz p3 =>
        cases p3 with
        | nil => exact ⟨x, y, hux, hxy, hyz⟩
        | cons _ _ => simp at hp

private lemma isKMCompletenessResolvingSet_inlFinset_of_dist {k m : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) {H : SimpleGraph (Fin k ⊕ (Fin k → Fin m))} (hconn : H.Connected)
    (hdist : ∀ (i : Fin k) (x : Fin k → Fin m), H.dist (.inl i) (.inr x) = (x i).val + 1) :
    IsKMCompletenessResolvingSet H k m (inlFinset k (Fin k → Fin m)) := by
  have : Nonempty (Fin k → Fin m) := ⟨fun _ ↦ ⟨0, hm⟩⟩
  have hrad : distRadius H (inlFinset k (Fin k → Fin m)) = m := by
    refine le_antisymm ?_ ?_
    · refine distRadius_le_iff.mpr fun w hw u _ ↦ ?_
      obtain ⟨i, rfl⟩ := mem_inlFinset.mp hw
      rcases u with j | x
      · exact False.elim (by simp_all)
      · rw [hdist i x]
        exact (x i).isLt
    · let i₀ : Fin k := ⟨0, hk⟩
      let x₀ : Fin k → Fin m := fun _ ↦ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hle := dist_le_distRadius (G := H) (W := inlFinset k (Fin k → Fin m))
        (w := .inl i₀) (u := .inr x₀) (by simp) (by simp)
      rw [hdist i₀ x₀] at hle
      simpa [x₀, Nat.sub_add_cancel hm] using hle
  refine ⟨(connected_isCompletenessResolvingSet_iff hconn).mpr
    ⟨inlFinset_nonempty hk _, inlFinset_ne_univ k _, ?_⟩, card_inlFinset k _, hrad⟩
  constructor
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ hvec
    rcases u with i | x
    · exact False.elim (hu (by simp))
    · rcases v with j | y
      · exact False.elim (hv (by simp))
      · refine Subtype.ext (congrArg Sum.inr (funext fun i ↦ ?_))
        have hstep := congrArg Subtype.val
          (congrFun hvec ⟨.inl i, by simp⟩)
        simp only [distCodeVec_apply_val, hdist i x, hdist i y] at hstep
        exact Fin.ext (by omega)
  · intro c
    let x : Fin k → Fin m := fun i ↦
      ⟨(c ⟨.inl i, by simp⟩).1 - 1, by
        have hlt : (c ⟨.inl i, by simp⟩).1 ≤ m :=
          le_trans (c ⟨.inl i, by simp⟩).2.2 hrad.le
        omega⟩
    refine ⟨⟨.inr x, by simp⟩, ?_⟩
    ext ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := mem_inlFinset.mp hw
    have h1 : 1 ≤ (c ⟨.inl i, hw⟩).1 := (c ⟨.inl i, hw⟩).2.1
    simp only [distCodeVec_apply_val, hdist i x]
    dsimp [x]
    omega

private lemma exists_circGraph_iso_of_isKMCompletenessResolvingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k m : ℕ} (hm : 1 ≤ m) {W : Finset V}
    (hW : IsKMCompletenessResolvingSet G k m W) :
    ∃ (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin m)),
      Nonempty (G ≃g circGraph H₁ H₂) ∧
        IsKMCompletenessResolvingSet (circGraph H₁ H₂) k m (inlFinset k (Fin k → Fin m)) ∧
        ∀ (i : Fin k) (x : Fin k → Fin m),
          (circGraph H₁ H₂).dist (.inl i) (.inr x) = (x i).val + 1 := by
  classical
  obtain ⟨hW_crs, hW_card, hW_rad⟩ := hW
  have ⟨hconn, _, _, hbij⟩ := hW_crs
  let eW : W ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW_card])
  let eCode : (W → Set.Icc 1 (distRadius G W)) ≃ (Fin k → Fin m) :=
    { toFun := fun c i ↦ ⟨(c (eW.symm i)).1 - 1, by
        have hlt : (c (eW.symm i)).1 ≤ m := hW_rad ▸ (c (eW.symm i)).2.2
        omega⟩
      invFun := fun x w ↦ ⟨(x (eW w)).val + 1, by
        have hlt := (x (eW w)).isLt
        rw [hW_rad]
        exact ⟨by omega, by omega⟩⟩
      left_inv := fun c ↦ by
        ext w
        have h1 := (c w).2.1
        simp only [Equiv.symm_apply_apply]
        omega
      right_inv := fun x ↦ by
        ext i
        simp }
  let eCompl : {u : V // u ∉ W} ≃ (Fin k → Fin m) := (Equiv.ofBijective _ hbij).trans eCode
  have heCompl : ∀ (u : {u : V // u ∉ W}) (i : Fin k),
      (eCompl u i).val + 1 = G.dist (eW.symm i).1 u.1 := by
    intro u i
    have h1 : 1 ≤ G.dist (eW.symm i).1 u.1 :=
      hconn.pos_dist_of_ne fun h ↦ u.2 (h ▸ (eW.symm i).2)
    change (G.dist (eW.symm i).1 u.1 - 1) + 1 = G.dist (eW.symm i).1 u.1
    omega
  let eV : V ≃ Fin k ⊕ (Fin k → Fin m) :=
    { toFun := fun u ↦ if hu : u ∈ W then .inl (eW ⟨u, hu⟩) else .inr (eCompl ⟨u, hu⟩)
      invFun := Sum.elim (fun i ↦ (eW.symm i).1) (fun x ↦ (eCompl.symm x).1)
      left_inv := fun u ↦ by by_cases hu : u ∈ W <;> simp [hu]
      right_inv := fun z ↦ by
        rcases z with i | x
        · simp [(eW.symm i).2]
        · simp [(eCompl.symm x).2] }
  let H₁ : SimpleGraph (Fin k) := G.comap fun i ↦ (eW.symm i).1
  let H₂ : SimpleGraph (Fin k → Fin m) := G.comap fun x ↦ (eCompl.symm x).1
  let f : G ≃g circGraph H₁ H₂ :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        by_cases hu : u ∈ W <;> by_cases hv : v ∈ W
        · simp [eV, hu, hv, H₁]
        · simp only [eV, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, circGraph_adj_inl_inr]
          have hdist := heCompl ⟨v, hv⟩ (eW ⟨u, hu⟩)
          simp only [Equiv.symm_apply_apply] at hdist
          rw [← dist_eq_one_iff_adj]
          omega
        · simp only [eV, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, circGraph_adj_inr_inl]
          have hdist := heCompl ⟨u, hu⟩ (eW ⟨v, hv⟩)
          simp only [Equiv.symm_apply_apply] at hdist
          rw [dist_comm] at hdist
          rw [← dist_eq_one_iff_adj]
          omega
        · simp [eV, hu, hv, H₂] }
  have hmap : W.map f.toEquiv.toEmbedding = inlFinset k (Fin k → Fin m) := by
    ext z
    rcases z with i | x
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_inlFinset, Sum.inl.injEq,
        exists_eq', iff_true]
      exact ⟨(eW.symm i).1, (eW.symm i).2, by simp [f, eV, (eW.symm i).2]⟩
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_inlFinset, reduceCtorEq,
        exists_false, iff_false, not_exists, not_and]
      intro w hw
      simp [f, eV, hw]
  have hcrs := (iso_isKMCompletenessResolvingSet_iff f W).mpr ⟨hW_crs, hW_card, hW_rad⟩
  rw [hmap] at hcrs
  refine ⟨H₁, H₂, ⟨f⟩, hcrs, fun i x ↦ ?_⟩
  have hfi : f (eW.symm i).1 = .inl i := by simp [f, eV, (eW.symm i).2]
  have hfx : f (eCompl.symm x).1 = .inr x := by simp [f, eV, (eCompl.symm x).2]
  rw [← hfi, ← hfx, f.dist_eq]
  have hdist := heCompl (eCompl.symm x) i
  simpa using hdist.symm

private lemma connected_circGraph_of_forall_reachable {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin m)}
    (hreach : ∀ x : Fin k → Fin m, (circGraph H₁ H₂).Reachable (.inl ⟨0, hk⟩) (.inr x)) :
    (circGraph H₁ H₂).Connected := by
  let z : Fin k → Fin m := fun _ ↦ ⟨0, hm⟩
  have h0z : (circGraph H₁ H₂).Reachable (.inr z) (.inl ⟨0, hk⟩) :=
    (Adj.reachable (by simp [z])).symm
  have hreach_z : ∀ u : Fin k ⊕ (Fin k → Fin m), (circGraph H₁ H₂).Reachable (.inr z) u := by
    rintro (i | x)
    · exact (Adj.reachable (by simp [z])).symm
    · exact h0z.trans (hreach x)
  refine connected_iff _ |>.mpr ⟨fun u v ↦ ?_, ⟨.inr z⟩⟩
  exact (hreach_z u).symm.trans (hreach_z v)

end Helpers

/-! ### Subsection 3.1: Graphs in $\mathcal{B}_k$ and `(k, 2)`-CRGs -/

section FamilyBClassification

private lemma exists_walk_len_le_two_of_mem_familyB {k : ℕ}
    {H₁ : SimpleGraph (Fin k)} {H₂ : SimpleGraph (Fin k → Fin 2)}
    (hcov : ∀ i : Fin k,
      IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i))
    (i : Fin k) (x : Fin k → Fin 2) :
    ∃ p : (circGraph H₁ H₂).Walk (.inl i) (.inr x), p.length ≤ 2 := by
  by_cases hxi : (x i).val = 0
  · exact ⟨Walk.cons (by simp [hxi]) .nil, by simp⟩
  · have hxi1 : x i = 1 := by omega
    by_cases hx : x ∈ coordSlice (closedNbr H₁ i) {1}
    · obtain ⟨e, he, hxe⟩ := (hcov i).exists_mem hx
      induction e using Sym2.ind with
      | _ a b =>
        rw [mk_mem_edgeSubsetL] at he
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · have hy0 : (b i).val = 0 := by have := he.2; omega
          exact ⟨Walk.cons (v := .inr b) (by simp [hy0])
            (Walk.cons (v := .inr x) (by simp [he.1.symm]) .nil), by simp⟩
        · have hy0 : (a i).val = 0 := by have := he.2; omega
          exact ⟨Walk.cons (v := .inr a) (by simp [hy0])
            (Walk.cons (v := .inr x) (by simp [he.1]) .nil), by simp⟩
    · rw [mem_coordSlice] at hx
      push Not at hx
      obtain ⟨t, ht_nbr, hxt⟩ := hx
      have hxt0 : (x t).val = 0 := by simp only [Set.mem_singleton_iff] at hxt; omega
      rcases (mem_closedNbr H₁ i t).mp ht_nbr with rfl | hadj
      · exact False.elim (hxt (by simp [hxi1]))
      · exact ⟨Walk.cons (v := .inl t) (by simp [hadj])
          (Walk.cons (v := .inr x) (by simp [hxt0]) .nil), by simp⟩

private lemma exists_covL_of_mem_familyB {k : ℕ}
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) :
    ∃ (H₁ : SimpleGraph (Fin k)) (H₂ : SimpleGraph (Fin k → Fin 2)),
      H = circGraph H₁ H₂ ∧
        ∀ i : Fin k, IsEdgeCovering (bipartiteB k i) (coordSlice (closedNbr H₁ i) {1})
          (edgeSubsetL H₂ i) := by
  rw [mem_familyB_iff, inFamilyB_iff] at hH
  obtain ⟨H₁, E, hcov, rfl⟩ := hH
  let H₂ := fromEdgeSet (⋃ i : Fin k, E i)
  have hmem : circGraph H₁ H₂ ∈ familyB k := by
    rw [mem_familyB_iff, inFamilyB_iff]
    exact ⟨H₁, E, hcov, rfl⟩
  exact ⟨H₁, H₂, rfl, (circGraph_mem_familyB_iff H₁ H₂).mp hmem⟩

/-- Every graph in `familyB k` is connected whenever `1 ≤ k`. -/
theorem connected_of_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) : H.Connected := by
  obtain ⟨H₁, H₂, rfl, hcovL⟩ := exists_covL_of_mem_familyB hH
  exact connected_circGraph_of_forall_reachable hk (by decide) fun x ↦
    let ⟨p, _⟩ := exists_walk_len_le_two_of_mem_familyB hcovL ⟨0, hk⟩ x
    ⟨p⟩

/-- For `1 ≤ k`, the shortest-path distance in `H ∈ familyB k` from `.inl i` to `.inr x`
equals `(x i).val + 1`. -/
theorem dist_of_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k)
    (i : Fin k) (x : Fin k → Fin 2) :
    H.dist (.inl i) (.inr x) = (x i).val + 1 := by
  have hconn := connected_of_mem_familyB hk hH
  obtain ⟨H₁, H₂, rfl, hcovL⟩ := exists_covL_of_mem_familyB hH
  by_cases hxi : (x i).val = 0
  · rw [hxi, zero_add]
    exact dist_eq_one_iff_adj.mpr (by simp [hxi])
  · have hxi1 : (x i).val = 1 := by omega
    have hgt : 1 < (circGraph H₁ H₂).dist (.inl i) (.inr x) :=
      hconn.one_lt_dist_of_ne_of_not_adj (by simp) (by simp [hxi])
    obtain ⟨p, hp⟩ := exists_walk_len_le_two_of_mem_familyB hcovL i x
    have hle : (circGraph H₁ H₂).dist (.inl i) (.inr x) ≤ 2 := (dist_le p).trans hp
    omega

/-- For `1 ≤ k`, the canonical left summand `inlFinset k (Fin k → Fin 2)` is a
`(k, 2)`-completeness-resolving set for every graph in `familyB k`. -/
theorem isKMCompletenessResolvingSet_inlFinset_of_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) :
    IsKMCompletenessResolvingSet H k 2 (inlFinset k (Fin k → Fin 2)) :=
  isKMCompletenessResolvingSet_inlFinset_of_dist hk (by decide)
    (connected_of_mem_familyB hk hH) (dist_of_mem_familyB hk hH)

/-- Every graph in `familyB k` (`1 ≤ k`) is `(k, 2)`-completeness-resolvable. -/
theorem isKMCompletenessResolvable_of_mem_familyB {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 2))} (hH : H ∈ familyB k) :
    IsKMCompletenessResolvable H k 2 :=
  ⟨inlFinset k (Fin k → Fin 2), isKMCompletenessResolvingSet_inlFinset_of_mem_familyB hk hH⟩

/-- For `2 ≤ k`, a finite graph `G` is `(k, 2)`-completeness-resolvable if and only if it is
isomorphic to a graph in `familyB k`. -/
theorem isKMCompletenessResolvable_two_iff_mem_familyB {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) :
    IsKMCompletenessResolvable G k 2 ↔ ∃ H ∈ familyB k, Nonempty (G ≃g H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW⟩
    obtain ⟨H₁, H₂, ⟨f⟩, hcrs, hdist⟩ :=
      exists_circGraph_iso_of_isKMCompletenessResolvingSet (by decide) hW
    refine ⟨circGraph H₁ H₂, ?_, ⟨f⟩⟩
    rw [circGraph_mem_familyB_iff]
    intro i
    refine ⟨edgeSubsetL_subset_bipartiteB _ i, fun x hx ↦ ?_⟩
    have hxi : x i = 1 := by simpa using hx i (self_mem_closedNbr H₁ i)
    have hdist2 : (circGraph H₁ H₂).dist (.inl i) (.inr x) = 2 := by
      rw [hdist i x, hxi]; decide
    obtain ⟨u, hu1, hu2⟩ := exists_adj_adj_of_dist_eq_two hcrs.1.connected hdist2
    rcases u with j | y
    · have hadj1 : H₁.Adj i j := by simpa using hu1
      have hj_mem : j ∈ closedNbr H₁ i := (mem_closedNbr H₁ i j).mpr (.inr hadj1)
      have hxj1 : x j = 1 := by simpa using hx j hj_mem
      have hxj0 : (x j).val = 0 := by simpa using hu2
      omega
    · have hyi0 : (y i).val = 0 := by simpa using hu1
      have hxy : H₂.Adj x y := by simpa using hu2.symm
      refine ⟨s(x, y), ?_, Sym2.mem_mk_left _ _⟩
      rw [mk_mem_edgeSubsetL]
      exact ⟨hxy, fun heq ↦ by have : (x i).val = 0 := heq ▸ hyi0; rw [hxi] at this; simp at this⟩
  · rintro ⟨H, hH, ⟨f⟩⟩
    exact (iso_isKMCompletenessResolvable_iff f).mp
      (isKMCompletenessResolvable_of_mem_familyB (by omega) hH)

end FamilyBClassification

/-! ### Subsection 3.2: Graphs in $\mathcal{C}_k$ and `(k, 3)`-CRGs -/

section FamilyCClassification

private lemma exists_adj_coord_zero_of_covC {k : ℕ} {H₂ : SimpleGraph (Fin k → Fin 3)}
    (hcovC : ∀ i : Fin k,
      IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (edgeSubsetM H₂ i))
    {i : Fin k} {x : Fin k → Fin 3} (hxi1 : x i = 1) :
    ∃ y : Fin k → Fin 3, H₂.Adj y x ∧ (y i).val = 0 := by
  obtain ⟨e, he, hxe⟩ := (hcovC i).exists_mem (by simpa using hxi1)
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_edgeSubsetM] at he
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · rcases he.2.1 with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact absurd (hxi1.symm.trans h0) (by decide)
      · exact ⟨b, he.1.symm, by simp [h0]⟩
    · rcases he.2.1 with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact ⟨a, he.1, by simp [h0]⟩
      · exact absurd (hxi1.symm.trans h0) (by decide)

private lemma exists_walk_len_le_two_of_mem_familyC {k : ℕ}
    {H₂ : SimpleGraph (Fin k → Fin 3)}
    (hcovC : ∀ i : Fin k,
      IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (edgeSubsetM H₂ i))
    {i : Fin k} {x : Fin k → Fin 3} (hxi1 : x i = 1) :
    ∃ q : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).Walk (.inl i) (.inr x), q.length ≤ 2 := by
  obtain ⟨y, hyx, hyi0⟩ := exists_adj_coord_zero_of_covC hcovC hxi1
  exact ⟨Walk.cons (v := .inr y) (by simp [hyi0])
    (Walk.cons (v := .inr x) (by simp [hyx]) .nil), by simp⟩

private lemma exists_walk_len_le_three_of_mem_familyC {k : ℕ}
    {H₂ : SimpleGraph (Fin k → Fin 3)}
    (hcovC : ∀ i : Fin k,
      IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1) (edgeSubsetM H₂ i))
    (hcovD : ∀ i : Fin k,
      IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i) (edgeSubsetN H₂ i))
    (i : Fin k) (x : Fin k → Fin 3) :
    ∃ p : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).Walk (.inl i) (.inr x), p.length ≤ 3 := by
  by_cases hxi0 : (x i).val = 0
  · exact ⟨Walk.cons (by simp [hxi0]) .nil, by simp⟩
  · by_cases hxi1 : x i = 1
    · obtain ⟨q, hq⟩ := exists_walk_len_le_two_of_mem_familyC hcovC hxi1
      exact ⟨q, by omega⟩
    · have hxi2 : x i = 2 := by omega
      by_cases hxS : x ∈ topTwoThreeSlice k i
      · obtain ⟨e, he, hxe⟩ := (hcovD i).exists_mem hxS
        have hstepD : ∃ z : Fin k → Fin 3, H₂.Adj z x ∧ z i = 1 := by
          induction e using Sym2.ind with
          | _ a b =>
            rw [mk_mem_edgeSubsetN] at he
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · rcases he.2.1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (hxi2.symm.trans h1) (by decide)
              · exact ⟨b, he.1.symm, h1⟩
            · rcases he.2.1 with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ⟨a, he.1, h1⟩
              · exact absurd (hxi2.symm.trans h1) (by decide)
        obtain ⟨z, hzx, hzi1⟩ := hstepD
        obtain ⟨v, hvz, hvi0⟩ := exists_adj_coord_zero_of_covC hcovC hzi1
        exact ⟨Walk.cons (v := .inr v) (by simp [hvi0])
          (Walk.cons (v := .inr z) (by simp [hvz])
            (Walk.cons (v := .inr x) (by simp [hzx]) .nil)), by simp⟩
      · have hex0 : ∃ t : Fin k, (x t).val = 0 := by
          by_contra! hall
          exact hxS (mem_topTwoThreeSlice.mpr ⟨fun t ↦ by have := hall t; omega, hxi2⟩)
        obtain ⟨t, hxt0⟩ := hex0
        let z : Fin k → Fin 3 := fun _ ↦ 0
        exact ⟨Walk.cons (v := .inr z) (by simp [z])
          (Walk.cons (v := .inl t) (by simp [z])
            (Walk.cons (v := .inr x) (by simp [hxt0]) .nil)), by simp⟩

private lemma exists_covCD_of_mem_familyC {k : ℕ}
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) :
    ∃ H₂ : SimpleGraph (Fin k → Fin 3),
      H = circGraph (⊥ : SimpleGraph (Fin k)) H₂ ∧
        H₂.edgeSet ⊆ (⋃ i : Fin k, (bipartiteC k i).edgeSet ∪ (bipartiteD k i).edgeSet) ∧
        (∀ i : Fin k, IsEdgeCovering (bipartiteC k i) (coordSliceSingleVal i 1)
          (edgeSubsetM H₂ i)) ∧
        (∀ i : Fin k, IsEdgeCovering (bipartiteD k i) (topTwoThreeSlice k i)
          (edgeSubsetN H₂ i)) := by
  rw [mem_familyC_iff, inFamilyC_iff] at hH
  obtain ⟨E, F, hcovE, hcovF, rfl⟩ := hH
  let H₂ := fromEdgeSet (⋃ i : Fin k, E i ∪ F i)
  have hmem : circGraph (⊥ : SimpleGraph (Fin k)) H₂ ∈ familyC k := by
    rw [mem_familyC_iff, inFamilyC_iff]
    exact ⟨E, F, hcovE, hcovF, rfl⟩
  obtain ⟨hsub, hcovC, hcovD⟩ := (circGraph_bot_mem_familyC_iff H₂).mp hmem
  exact ⟨H₂, rfl, hsub, hcovC, hcovD⟩

/-- Every graph in `familyC k` is connected whenever `1 ≤ k`. -/
theorem connected_of_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) : H.Connected := by
  obtain ⟨H₂, rfl, _, hcovC, hcovD⟩ := exists_covCD_of_mem_familyC hH
  exact connected_circGraph_of_forall_reachable hk (by decide) fun x ↦
    let ⟨p, _⟩ := exists_walk_len_le_three_of_mem_familyC hcovC hcovD ⟨0, hk⟩ x
    ⟨p⟩

/-- For `1 ≤ k`, the shortest-path distance in `H ∈ familyC k` from `.inl i` to `.inr x`
equals `(x i).val + 1`. -/
theorem dist_of_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k)
    (i : Fin k) (x : Fin k → Fin 3) :
    H.dist (.inl i) (.inr x) = (x i).val + 1 := by
  have hconn := connected_of_mem_familyC hk hH
  obtain ⟨H₂, rfl, hsub, hcovC, hcovD⟩ := exists_covCD_of_mem_familyC hH
  by_cases hxi0 : (x i).val = 0
  · rw [hxi0, zero_add]
    exact dist_eq_one_iff_adj.mpr (by simp [hxi0])
  · by_cases hxi1 : x i = 1
    · have hgt : 1 < (circGraph (⊥ : SimpleGraph (Fin k)) H₂).dist (.inl i) (.inr x) :=
        hconn.one_lt_dist_of_ne_of_not_adj (by simp) (by simp [hxi0])
      obtain ⟨q, hq⟩ := exists_walk_len_le_two_of_mem_familyC hcovC hxi1
      have hle := (dist_le q).trans hq
      have hval : (x i).val = 1 := congrArg Fin.val hxi1
      omega
    · have hxi2 : (x i).val = 2 := by omega
      obtain ⟨p_ub, hp_ub⟩ := exists_walk_len_le_three_of_mem_familyC hcovC hcovD i x
      have hle : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).dist (.inl i) (.inr x) ≤ 3 :=
        (dist_le p_ub).trans hp_ub
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (.inl i) (.inr x)
      have hge : 3 ≤ p.length := by
        by_contra hlt
        cases p with
        | @cons _ u₁ _ h₁ p1 =>
          cases p1 with
          | nil =>
            have h0 : (x i).val = 0 := by simpa using h₁
            omega
          | @cons _ u₂ _ h₂ p2 =>
            cases p2 with
            | nil =>
              rcases u₁ with j | y
              · simp at h₁
              · have hyi0 : (y i).val = 0 := by simpa using h₁
                have hyx : H₂.Adj y x := (circGraph_adj_inr_inr _ H₂ y x).mp h₂
                have hedge : s(y, x) ∈
                    (⋃ j : Fin k, (bipartiteC k j).edgeSet ∪ (bipartiteD k j).edgeSet) :=
                  hsub hyx
                have hdiff :=
                  (mem_iUnion_edgeSet_bipartiteC_union_bipartiteD.mp hedge).2 i
                omega
            | cons _ _ => simp at hlt
      omega

/-- For `1 ≤ k`, the canonical left summand `inlFinset k (Fin k → Fin 3)` is a
`(k, 3)`-completeness-resolving set for every graph in `familyC k`. -/
theorem isKMCompletenessResolvingSet_inlFinset_of_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) :
    IsKMCompletenessResolvingSet H k 3 (inlFinset k (Fin k → Fin 3)) :=
  isKMCompletenessResolvingSet_inlFinset_of_dist hk (by decide)
    (connected_of_mem_familyC hk hH) (dist_of_mem_familyC hk hH)

/-- Every graph in `familyC k` (`1 ≤ k`) is `(k, 3)`-completeness-resolvable. -/
theorem isKMCompletenessResolvable_of_mem_familyC {k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k ⊕ (Fin k → Fin 3))} (hH : H ∈ familyC k) :
    IsKMCompletenessResolvable H k 3 :=
  ⟨inlFinset k (Fin k → Fin 3), isKMCompletenessResolvingSet_inlFinset_of_mem_familyC hk hH⟩

/-- Every `(k, 3)`-completeness-resolving set induces an edgeless subgraph `⊥`. -/
theorem induce_eq_bot_of_isKMCompletenessResolvingSet_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {W : Finset V}
    (hW : IsKMCompletenessResolvingSet G k 3 W) :
    G.induce (W : Set V) = ⊥ := by
  classical
  ext ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  simp only [induce_adj, bot_adj, iff_false]
  intro hadj
  have hne : w₁ ≠ w₂ := hadj.ne
  let c : W → Set.Icc 1 3 := fun w ↦ if w.1 = w₁ then ⟨3, by decide⟩ else ⟨1, by decide⟩
  obtain ⟨u, ⟨_, hu⟩, _⟩ := hW.existsUnique_dist c
  have hu1 : G.dist w₁ u = 3 := by simpa [c] using hu ⟨w₁, hw₁⟩
  have hu2 : G.dist w₂ u = 1 := by simpa [c, hne.symm] using hu ⟨w₂, hw₂⟩
  have htri : G.dist w₁ u ≤ G.dist w₁ w₂ + G.dist w₂ u := hW.1.connected.dist_triangle
  have hadj1 : G.dist w₁ w₂ = 1 := dist_eq_one_iff_adj.mpr hadj
  omega

/-- On a connected graph, adjacent vertices have shortest-path distances differing by at most `1`
from any reference vertex. -/
theorem natAbs_dist_sub_le_one_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (hadj : G.Adj u v) (w : V) :
    Int.natAbs ((G.dist w u : ℤ) - (G.dist w v : ℤ)) ≤ 1 := by
  have h1 : G.dist w u ≤ G.dist w v + 1 :=
    hconn.dist_triangle.trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
  have h2 : G.dist w v ≤ G.dist w u + 1 :=
    hconn.dist_triangle.trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
  omega

/-- For `2 ≤ k`, a finite graph `G` is `(k, 3)`-completeness-resolvable if and only if it is
isomorphic to a graph in `familyC k`. -/
theorem isKMCompletenessResolvable_three_iff_mem_familyC {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) :
    IsKMCompletenessResolvable G k 3 ↔ ∃ H ∈ familyC k, Nonempty (G ≃g H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW⟩
    obtain ⟨H₁, H₂, ⟨f⟩, hcrs, hdist⟩ :=
      exists_circGraph_iso_of_isKMCompletenessResolvingSet (by decide) hW
    have hind := induce_eq_bot_of_isKMCompletenessResolvingSet_three hcrs
    have hH1 : H₁ = ⊥ := by
      ext i j
      simp only [bot_adj, iff_false]
      intro hij
      have hadj : ((circGraph H₁ H₂).induce (inlFinset k (Fin k → Fin 3) : Set _)).Adj
          ⟨.inl i, by simp⟩ ⟨.inl j, by simp⟩ := by
        simpa [induce_adj] using hij
      rw [hind] at hadj
      exact hadj
    subst hH1
    have hconn := hcrs.1.connected
    have hadj_diff : ∀ {x y : Fin k → Fin 3}, H₂.Adj x y →
        ∀ t : Fin k, Int.natAbs ((x t : ℤ) - (y t : ℤ)) ≤ 1 := by
      intro x y hxy t
      have hadjH : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).Adj (.inr x) (.inr y) := by
        simpa using hxy
      have hd := natAbs_dist_sub_le_one_of_adj hconn hadjH (.inl t)
      rw [hdist t x, hdist t y] at hd
      omega
    refine ⟨circGraph (⊥ : SimpleGraph (Fin k)) H₂, ?_, ⟨f⟩⟩
    rw [circGraph_bot_mem_familyC_iff]
    refine ⟨?_, fun i ↦ ⟨edgeSubsetM_subset_bipartiteC _ i, fun x hx ↦ ?_⟩,
        fun i ↦ ⟨edgeSubsetN_subset_bipartiteD _ i, fun y hy ↦ ?_⟩⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he
        exact mem_iUnion_edgeSet_bipartiteC_union_bipartiteD.mpr ⟨he.ne, hadj_diff he⟩
    · have hxi : x i = 1 := by simpa using hx
      have hdist2 : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).dist (.inl i) (.inr x) = 2 := by
        rw [hdist i x, hxi]; decide
      obtain ⟨u, hu1, hu2⟩ := exists_adj_adj_of_dist_eq_two hconn hdist2
      rcases u with j | y
      · simp at hu1
      · have hyi0 : (y i).val = 0 := by simpa using hu1
        have hxy : H₂.Adj x y := by simpa using hu2.symm
        have hy0 : y i = 0 := Fin.ext hyi0
        have hC : (bipartiteC k i).Adj x y :=
          ⟨.inr ⟨hy0, hxi⟩, fun t _ ↦ hadj_diff hxy t⟩
        exact ⟨s(x, y), (mk_mem_edgeSubsetM H₂ i x y).mpr ⟨hxy, hC⟩, Sym2.mem_mk_left _ _⟩
    · have hy_mem := mem_topTwoThreeSlice.mp hy
      have hyi : y i = 2 := hy_mem.2
      have hdist3 : (circGraph (⊥ : SimpleGraph (Fin k)) H₂).dist (.inl i) (.inr y) = 3 := by
        rw [hdist i y, hyi]; decide
      obtain ⟨u₁, u₂, hu1, hu2, hu3⟩ := exists_adj_adj_adj_of_dist_eq_three hconn hdist3
      rcases u₁ with j | y''
      · simp at hu1
      · rcases u₂ with t | y'
        · have hyt0 : (y t).val = 0 := by simpa using hu3
          rcases hy_mem.1 t with ht1 | ht2 <;> omega
        · have hy''i : (y'' i).val = 0 := by simpa using hu1
          have hy''y' : H₂.Adj y'' y' := by simpa using hu2
          have hy'y : H₂.Adj y' y := by simpa using hu3
          have hd1 := hadj_diff hy''y' i
          have hd2 := hadj_diff hy'y i
          have hy'i : y' i = 1 := Fin.ext (by
            have hyi_val : (y i).val = 2 := congrArg Fin.val hyi
            omega)
          have hD : (bipartiteD k i).Adj y y' :=
            ⟨.inr ⟨hy'i, hyi⟩, fun t _ ↦ hadj_diff hy'y.symm t⟩
          exact ⟨s(y, y'), (mk_mem_edgeSubsetN H₂ i y y').mpr ⟨hy'y.symm, hD⟩,
            Sym2.mem_mk_left _ _⟩
  · rintro ⟨H, hH, ⟨f⟩⟩
    exact (iso_isKMCompletenessResolvable_iff f).mp
      (isKMCompletenessResolvable_of_mem_familyC (by omega) hH)

end FamilyCClassification

/-! ### Subsection 3.3: Boundary cases and main classification -/

section MainClassification

/-- A nontrivial finite graph `G` is `(1, m)`-completeness-resolvable if and only if
`Fintype.card V = m + 1` and `G` is isomorphic to `pathGraph (m + 1)`. -/
theorem isKMCompletenessResolvable_one_left_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {m : ℕ} :
    IsKMCompletenessResolvable G 1 m ↔
      Fintype.card V = m + 1 ∧ Nonempty (G ≃g pathGraph (m + 1)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW⟩
    have hcard := hW.card_verts
    rw [pow_one] at hcard
    have hle : G.metricDim ≤ 1 :=
      (metricDim_le_of_isMetricGenerator hW.1.isMetricGenerator).trans_eq hW.2.1
    have hge : 1 ≤ G.metricDim := one_le_metricDim_of_nontrivial G
    have hdim : G.metricDim = 1 := le_antisymm hle hge
    obtain ⟨f⟩ := (metricDim_eq_one_iff_iso_pathGraph hW.1.connected).mp hdim
    have hfcard : Fintype.card V = m + 1 := by omega
    exact ⟨hfcard, ⟨hfcard ▸ f⟩⟩
  · rintro ⟨hcard, ⟨f⟩⟩
    have hm1 : 1 ≤ m := by
      have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      omega
    rw [← iso_isKMCompletenessResolvable_iff f]
    let W : Finset (Fin (m + 1)) := {0}
    have hconn : (pathGraph (m + 1)).Connected := connected_pathGraph.mpr (by omega)
    have hrad : distRadius (pathGraph (m + 1)) W = m := by
      refine le_antisymm ?_ ?_
      · refine distRadius_le_iff.mpr fun w hw u _ ↦ ?_
        obtain rfl : w = 0 := Finset.mem_singleton.mp hw
        rw [dist_pathGraph]
        simp only [Fin.val_zero]
        omega
      · let um : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hum : um ∉ W := by simp [W, um, Fin.ext_iff]; omega
        have hle := dist_le_distRadius (G := pathGraph (m + 1)) (W := W)
          (Finset.mem_singleton_self 0) hum
        rw [dist_pathGraph] at hle
        simpa [um] using hle
    refine ⟨W, (connected_isCompletenessResolvingSet_iff hconn).mpr
      ⟨Finset.singleton_nonempty 0, ?_, ?_⟩, Finset.card_singleton 0, hrad⟩
    · intro heq
      have h1 : (⟨1, by omega⟩ : Fin (m + 1)) ∈ W := by rw [heq]; exact Finset.mem_univ _
      simp only [W, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero] at h1
      omega
    · constructor
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ hvec
        have h0 := congrArg Subtype.val (congrFun hvec ⟨0, Finset.mem_singleton_self 0⟩)
        rw [distCodeVec_apply_val, distCodeVec_apply_val, dist_pathGraph, dist_pathGraph] at h0
        change Int.natAbs (((0 : Fin (m + 1)).val : ℤ) - (u.val : ℤ)) =
          Int.natAbs (((0 : Fin (m + 1)).val : ℤ) - (v.val : ℤ)) at h0
        simp only [Fin.val_zero] at h0
        refine Subtype.ext (Fin.ext ?_)
        dsimp
        omega
      · intro y
        let d := (y ⟨0, Finset.mem_singleton_self 0⟩).1
        have hd1 : 1 ≤ d := (y ⟨0, Finset.mem_singleton_self 0⟩).2.1
        have hd2 : d ≤ m := le_trans (y ⟨0, Finset.mem_singleton_self 0⟩).2.2 hrad.le
        let u : Fin (m + 1) := ⟨d, by omega⟩
        have hu : u ∉ W := by simp [W, u, Fin.ext_iff]; omega
        refine ⟨⟨u, hu⟩, ?_⟩
        ext ⟨w, hw⟩
        obtain rfl : w = 0 := Finset.mem_singleton.mp hw
        simp only [distCodeVec_apply_val, dist_pathGraph, Fin.val_zero, u]
        have hc : (⟨0, hw⟩ : W) = ⟨0, Finset.mem_singleton_self 0⟩ := rfl
        dsimp [d]
        omega

/-- A nontrivial finite graph `G` is `(1, m)`-completeness-resolvable for some `m : ℕ` if and
only if `G` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem exists_isKMCompletenessResolvable_one_left_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    (∃ m : ℕ, IsKMCompletenessResolvable G 1 m) ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨hcard, hiso⟩ := isKMCompletenessResolvable_one_left_iff.mp hm
    exact hcard ▸ hiso
  · rintro ⟨f⟩
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    let m := Fintype.card V - 1
    have hcard : Fintype.card V = m + 1 := by omega
    exact ⟨m, isKMCompletenessResolvable_one_left_iff.mpr ⟨hcard, ⟨hcard ▸ f⟩⟩⟩

/-- A nontrivial finite graph `G` is `(k, 1)`-completeness-resolvable if and only if
`Fintype.card V = k + 1` and `G` possesses a universal vertex. -/
theorem isKMCompletenessResolvable_one_right_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {k : ℕ} :
    IsKMCompletenessResolvable G k 1 ↔ Fintype.card V = k + 1 ∧ ∃ u : V, G.IsUniversal u := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW⟩
    have hcard := hW.card_verts
    rw [one_pow] at hcard
    have hcompl : (Finset.univ \ W).card = 1 := by rw [hW.card_compl, one_pow]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨hcard, u, fun v huv ↦ ?_⟩
    have hvW : v ∈ W := by
      by_contra hnv
      have hv_mem : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩
      rw [hu, Finset.mem_singleton] at hv_mem
      exact huv hv_mem.symm
    have huW : u ∉ W := by
      have hu_mem : u ∈ Finset.univ \ W := by rw [hu]; exact Finset.mem_singleton_self u
      exact (Finset.mem_sdiff.mp hu_mem).2
    have hle : G.dist v u ≤ 1 := (dist_le_distRadius hvW huW).trans_eq hW.2.2
    have hpos : 0 < G.dist v u := hW.1.connected.pos_dist_of_ne huv.symm
    exact (dist_eq_one_iff_adj.mp (by omega)).symm
  · rintro ⟨hcard, u, hu⟩
    let W : Finset V := Finset.univ.erase u
    have hconn : G.Connected := Connected.of_isUniversal hu
    have hWne : W.Nonempty := by
      obtain ⟨w, hw⟩ := exists_ne u
      exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
    have hWnu : W ≠ Finset.univ := fun h ↦ by
      have : u ∈ W := by rw [h]; exact Finset.mem_univ u
      exact Finset.notMem_erase u Finset.univ this
    have hWcard : W.card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hnot_mem : ∀ v ∉ W, v = u := fun v hv ↦ by
      by_contra hne
      exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
    have hrad : distRadius G W = 1 := by
      refine le_antisymm ?_ ?_
      · refine distRadius_le_iff.mpr fun w hw v hv ↦ ?_
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw
        rw [hnot_mem v hv]
        exact (dist_eq_one_iff_adj.mpr (hu hwu.symm).symm).le
      · obtain ⟨w, hw⟩ := hWne
        have hwu : w ≠ u := Finset.ne_of_mem_erase hw
        have h1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr (hu hwu.symm).symm
        exact h1 ▸ dist_le_distRadius hw (Finset.notMem_erase u Finset.univ)
    refine ⟨W, (connected_isCompletenessResolvingSet_iff hconn).mpr ⟨hWne, hWnu, ?_⟩,
      hWcard, hrad⟩
    constructor
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ _
      exact Subtype.ext ((hnot_mem v₁ hv₁).trans (hnot_mem v₂ hv₂).symm)
    · intro y
      refine ⟨⟨u, Finset.notMem_erase u Finset.univ⟩, ?_⟩
      ext ⟨w, hw⟩
      have h1 : 1 ≤ (y ⟨w, hw⟩).1 := (y ⟨w, hw⟩).2.1
      have h2 : (y ⟨w, hw⟩).1 ≤ 1 := le_trans (y ⟨w, hw⟩).2.2 hrad.le
      have hwu : w ≠ u := Finset.ne_of_mem_erase hw
      have hdist1 : G.dist w u = 1 := dist_eq_one_iff_adj.mpr (hu hwu.symm).symm
      simp only [distCodeVec_apply_val, hdist1]
      omega

/-- A nontrivial finite graph `G` is `(k, 1)`-completeness-resolvable for some `k : ℕ` if and
only if `G` possesses a universal vertex. -/
theorem exists_isKMCompletenessResolvable_one_right_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    (∃ k : ℕ, IsKMCompletenessResolvable G k 1) ↔ ∃ u : V, G.IsUniversal u := by
  refine ⟨fun ⟨_, hk⟩ ↦ (isKMCompletenessResolvable_one_right_iff.mp hk).2, fun hu ↦ ?_⟩
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let k := Fintype.card V - 1
  exact ⟨k, isKMCompletenessResolvable_one_right_iff.mpr ⟨by omega, hu⟩⟩

/-- Any `(k, m)`-completeness-resolvable finite graph with `2 ≤ k` and `2 ≤ m` must satisfy
`m = 2` or `m = 3`. -/
theorem eq_two_or_three_of_isKMCompletenessResolvable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hkm : IsKMCompletenessResolvable G k m) :
    m = 2 ∨ m = 3 := by
  classical
  by_contra hnot
  have hm4 : 4 ≤ m := by omega
  obtain ⟨W, hW⟩ := hkm
  have hWcard : W.card = k := hW.2.1
  have h1lt : 1 < W.card := by omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h1lt
  let c₁ : W → Set.Icc 1 m := fun _ ↦ ⟨1, by omega, by omega⟩
  let c₂ : W → Set.Icc 1 m := fun w ↦
    if w.1 = w₁ then ⟨4, by omega, by omega⟩ else ⟨1, by omega, by omega⟩
  obtain ⟨u, ⟨_, hu⟩, _⟩ := hW.existsUnique_dist c₁
  obtain ⟨v, ⟨_, hv⟩, _⟩ := hW.existsUnique_dist c₂
  have hu1 : G.dist w₁ u = 1 := by simpa [c₁] using hu ⟨w₁, hw₁⟩
  have hu2 : G.dist w₂ u = 1 := by simpa [c₁] using hu ⟨w₂, hw₂⟩
  have hv1 : G.dist w₁ v = 4 := by simpa [c₂] using hv ⟨w₁, hw₁⟩
  have hv2 : G.dist w₂ v = 1 := by simpa [c₂, hne.symm] using hv ⟨w₂, hw₂⟩
  have htri1 : G.dist w₁ v ≤ G.dist w₁ u + G.dist u v := hW.1.connected.dist_triangle
  have htri2 : G.dist u v ≤ G.dist u w₂ + G.dist w₂ v := hW.1.connected.dist_triangle
  rw [dist_comm (u := u) (v := w₂)] at htri2
  omega

/-- Classification of completeness-resolvable graphs: a nontrivial finite graph `G` is
completeness-resolvable if and only if it is isomorphic to a path graph, admits a universal
vertex, or is isomorphic to a graph in `familyB k` or `familyC k` for some `k ≥ 2`. -/
theorem isCompletenessResolvable_iff {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    IsCompletenessResolvable G ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        (∃ u : V, G.IsUniversal u) ∨
        (∃ k ≥ 2, ∃ H ∈ familyB k, Nonempty (G ≃g H)) ∨
        (∃ k ≥ 2, ∃ H ∈ familyC k, Nonempty (G ≃g H)) := by
  refine ⟨?_, ?_⟩
  · intro hG
    obtain ⟨k, m, hkm⟩ := isCompletenessResolvable_iff_exists_km.mp hG
    obtain ⟨W, hW⟩ := hkm
    have hk_pos := hW.pos_k
    have hm_pos := hW.pos_m
    rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
    · exact .inl ((exists_isKMCompletenessResolvable_one_left_iff G).mp ⟨m, ⟨W, hW⟩⟩)
    · rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · exact .inr (.inl ((exists_isKMCompletenessResolvable_one_right_iff G).mp ⟨k, ⟨W, hW⟩⟩))
      · rcases eq_two_or_three_of_isKMCompletenessResolvable hk2 hm2 ⟨W, hW⟩ with rfl | rfl
        · exact .inr (.inr (.inl
            ⟨k, hk2, (isKMCompletenessResolvable_two_iff_mem_familyB hk2).mp ⟨W, hW⟩⟩))
        · exact .inr (.inr (.inr
            ⟨k, hk2, (isKMCompletenessResolvable_three_iff_mem_familyC hk2).mp ⟨W, hW⟩⟩))
  · rintro (hpath | huniv | ⟨k, hk, hB⟩ | ⟨k, hk, hC⟩)
    · obtain ⟨m, hm⟩ := (exists_isKMCompletenessResolvable_one_left_iff G).mpr hpath
      exact isCompletenessResolvable_iff_exists_km.mpr ⟨1, m, hm⟩
    · obtain ⟨k, hk⟩ := (exists_isKMCompletenessResolvable_one_right_iff G).mpr huniv
      exact isCompletenessResolvable_iff_exists_km.mpr ⟨k, 1, hk⟩
    · exact isCompletenessResolvable_iff_exists_km.mpr
        ⟨k, 2, (isKMCompletenessResolvable_two_iff_mem_familyB hk).mpr hB⟩
    · exact isCompletenessResolvable_iff_exists_km.mpr
        ⟨k, 3, (isKMCompletenessResolvable_three_iff_mem_familyC hk).mpr hC⟩

end MainClassification

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete `k = 2` witness in `familyB 2`: `circGraph ⊤ ⊤` is `(2, 2)`-completeness-resolvable. -/
theorem isKMCompletenessResolvable_circGraph_top_top_two :
    IsKMCompletenessResolvable (circGraph (⊤ : SimpleGraph (Fin 2))
      (⊤ : SimpleGraph (Fin 2 → Fin 2))) 2 2 :=
  (isKMCompletenessResolvable_two_iff_mem_familyB (by decide)).mpr
    ⟨_, circGraph_top_top_mem_familyB 2, ⟨.refl⟩⟩

/-- Concrete `k = 2` witness in `familyB 2`: `circGraph ⊤ ⊤` satisfies
`isCompletenessResolvable_iff`. -/
theorem isCompletenessResolvable_circGraph_top_top_two :
    IsCompletenessResolvable (circGraph (⊤ : SimpleGraph (Fin 2))
      (⊤ : SimpleGraph (Fin 2 → Fin 2))) :=
  (isCompletenessResolvable_iff _).mpr
    (.inr (.inr (.inl ⟨2, by decide, _, circGraph_top_top_mem_familyB 2, ⟨.refl⟩⟩)))

/-- Concrete `k = 2` witness in `familyC 2`:
`circGraph ⊥ (⨆ i, bipartiteC 2 i ⊔ bipartiteD 2 i)` is `(2, 3)`-completeness-resolvable. -/
theorem isKMCompletenessResolvable_circGraph_bot_iSup_two :
    IsKMCompletenessResolvable (circGraph (⊥ : SimpleGraph (Fin 2))
      (⨆ i : Fin 2, bipartiteC 2 i ⊔ bipartiteD 2 i)) 2 3 :=
  (isKMCompletenessResolvable_three_iff_mem_familyC (by decide)).mpr
    ⟨_, circGraph_bot_iSup_mem_familyC 2, ⟨.refl⟩⟩

/-- Concrete `k = 2` witness in `familyC 2`:
`circGraph ⊥ (⨆ i, bipartiteC 2 i ⊔ bipartiteD 2 i)` satisfies `isCompletenessResolvable_iff`. -/
theorem isCompletenessResolvable_circGraph_bot_iSup_two :
    IsCompletenessResolvable (circGraph (⊥ : SimpleGraph (Fin 2))
      (⨆ i : Fin 2, bipartiteC 2 i ⊔ bipartiteD 2 i)) :=
  (isCompletenessResolvable_iff _).mpr
    (.inr (.inr (.inr ⟨2, by decide, _, circGraph_bot_iSup_mem_familyC 2, ⟨.refl⟩⟩)))

/-- Non-degeneracy witness: `circGraph ⊥ (⨆ i, bipartiteC 2 i ⊔ bipartiteD 2 i)` has no
universal vertex. -/
theorem not_exists_isUniversal_circGraph_bot_iSup_two :
    ¬ ∃ u : Fin 2 ⊕ (Fin 2 → Fin 3),
      (circGraph (⊥ : SimpleGraph (Fin 2))
        (⨆ i : Fin 2, bipartiteC 2 i ⊔ bipartiteD 2 i)).IsUniversal u := by
  rintro ⟨u, hu⟩
  rcases u with i | x
  · have hadj := hu (Sum.inl_ne_inr (a := i) (b := fun _ ↦ (2 : Fin 3)))
    simp at hadj
  · by_cases hx0 : (x 0).val = 0
    · let z : Fin 2 → Fin 3 := fun _ ↦ 2
      have hne : (Sum.inr x : Fin 2 ⊕ (Fin 2 → Fin 3)) ≠ .inr z := fun h ↦ by
        have hval := congrFun (Sum.inr.inj h) 0
        have hz0 : (z 0).val = 2 := rfl
        omega
      have hadj := hu hne
      simp only [circGraph_adj_inr_inr, iSup_adj, sup_adj] at hadj
      obtain ⟨j, hC | hD⟩ := hadj
      · have hd := bipartiteC_adj_natAbs_le hC 0
        have hz0 : (z 0).val = 2 := rfl
        omega
      · have hd := bipartiteD_adj_natAbs_le hD 0
        have hz0 : (z 0).val = 2 := rfl
        omega
    · have hadj := hu (w := .inl 0) (by simp)
      simp only [circGraph_adj_inr_inl] at hadj
      exact hx0 hadj

/-- Non-degeneracy witness: `circGraph ⊥ (⨆ i, bipartiteC 2 i ⊔ bipartiteD 2 i)` is not
isomorphic to `pathGraph 11`. -/
theorem not_iso_pathGraph_circGraph_bot_iSup_two :
    ¬ Nonempty ((circGraph (⊥ : SimpleGraph (Fin 2))
      (⨆ i : Fin 2, bipartiteC 2 i ⊔ bipartiteD 2 i)) ≃g pathGraph 11) := by
  rintro ⟨f⟩
  let x : Fin 3 → Fin 2 → Fin 3 := fun c j ↦ if j = 0 then 0 else c
  have ha : ∀ c : Fin 3, (pathGraph 11).Adj (f (.inl 0)) (f (.inr (x c))) := fun c ↦
    f.map_rel_iff.mpr (by simp [x])
  have hv : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → (f (.inr (x c₁))).val ≠ (f (.inr (x c₂))).val :=
    fun {c₁ c₂} hne heq ↦ hne (by
      have h := congrFun (Sum.inr.inj (f.injective (Fin.ext heq))) 1
      simpa [x] using h)
  have h0 := pathGraph_adj.mp (ha 0)
  have h1 := pathGraph_adj.mp (ha 1)
  have h2 := pathGraph_adj.mp (ha 2)
  have h01 := hv (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hv (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hv (by decide : (1 : Fin 3) ≠ 2)
  omega

/-- Path-branch witness: `pathGraph 4` is `(1, 3)`-completeness-resolvable and satisfies
`isCompletenessResolvable_iff`. -/
theorem isCompletenessResolvable_pathGraph_four :
    IsKMCompletenessResolvable (pathGraph 4) 1 3 ∧ IsCompletenessResolvable (pathGraph 4) := by
  have h13 : IsKMCompletenessResolvable (pathGraph 4) 1 3 :=
    isKMCompletenessResolvable_one_left_iff.mpr ⟨by simp, ⟨.refl⟩⟩
  exact ⟨h13, (isCompletenessResolvable_iff (pathGraph 4)).mpr
    (.inl (by rw [Fintype.card_fin]; exact ⟨.refl⟩))⟩

/-- Universal-vertex witness: `starGraph (0 : Fin 4)` is `(3, 1)`-completeness-resolvable and
satisfies `isCompletenessResolvable_iff`. -/
theorem isCompletenessResolvable_starGraph_four :
    IsKMCompletenessResolvable (starGraph (0 : Fin 4)) 3 1 ∧
      IsCompletenessResolvable (starGraph (0 : Fin 4)) := by
  have h31 : IsKMCompletenessResolvable (starGraph (0 : Fin 4)) 3 1 :=
    isKMCompletenessResolvable_one_right_iff.mpr
      ⟨by simp, 0, isUniversal_starGraph_self⟩
  exact ⟨h31, (isCompletenessResolvable_iff (starGraph (0 : Fin 4))).mpr
    (.inr (.inl ⟨0, isUniversal_starGraph_self⟩))⟩

/-- Negative witness: the disconnected graph `⊥ : SimpleGraph (Fin 4)` is not
completeness-resolvable. -/
theorem not_isCompletenessResolvable_bot_fin_four :
    ¬ IsCompletenessResolvable (⊥ : SimpleGraph (Fin 4)) := by
  rintro ⟨W, hW⟩
  exact not_connected_bot hW.connected

end Witnesses

end Papers.arxiv_2101_02838
