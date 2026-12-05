module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A heuristic for listing
   almost-clique minimal separators of a graph", arXiv:2108.07551,
   https://arxiv.org/abs/2108.07551. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07551.ChordalTriangulations

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Clique Separator Decompositions and Treewidth Reductions

This module formalizes Section 2.5 of Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`).

## Main results

* `prop_clique_sep`: for any clique separator `S` of a finite graph `G`,
  `tw(G) = max (|S| - 1) (⨆ C, tw(G[C ∪ N_G(C)]))` where `C` ranges over the connected
  components of `G \ S` (`prop:clique-sep`, `main.tex:600-605`).
* `cor_clique_minsep`: for any clique minimal separator `S` of a finite graph `G`,
  `tw(G) = ⨆ C, tw(G[C ∪ N_G(C)])` (`cor:clique-minsep`, `main.tex:607-611`).
* `treewidth_eq_iSup_bag_of_clique_inter`, `prop_clique_dec`: for any finite
  clique-separator decomposition `(T, X)` of `G`, `tw(G)` equals the maximum of `tw(G[X i])`
  over all atoms `G[X i]` (`prop:clique-dec`, `main.tex:628-633`).
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

section CliqueSeparatorReduction

variable {V I : Type*}

/-- Canonical graph isomorphism between a nested induced subgraph `(G.induce U).induce W` and
`G.induce (Subtype.val '' W)`. -/
private noncomputable def induceInduceIso (G : SimpleGraph V) (U : Set V) (W : Set U) :
    (G.induce U).induce W ≃g G.induce (Subtype.val '' W) where
  toFun x := ⟨x.1.1, x.1, x.2, rfl⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact (Exists.choose_spec (⟨x.1, x.2, rfl⟩ : ∃ a ∈ W, a.1 = x.1.1)).2
  right_inv y := by
    apply Subtype.ext
    exact y.2.choose_spec.2
  map_rel_iff' := Iff.rfl

/-- Canonical graph isomorphism `G.induce Set.univ ≃g G`. -/
private def induceUnivIso (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toFun x := x.1
  invFun v := ⟨v, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Congruence of induced-subgraph treewidth under set equality. -/
private theorem treewidth_induce_congr [Finite V] (G : SimpleGraph V) {U₁ U₂ : Set V}
    (h : U₁ = U₂) : (G.induce U₁).treewidth = (G.induce U₂).treewidth := by
  subst h; rfl

/-- Treewidth of `G.induce U` is at most `G.treewidth`. -/
theorem treewidth_induce_le [Finite V] (G : SimpleGraph V) (U : Set V) :
    (G.induce U).treewidth ≤ G.treewidth :=
  (isMinor_induce G U).treewidth_le

/-- If `K ⊆ V` is a finite clique of `G`, then `K.ncard - 1 ≤ G.treewidth`. -/
theorem ncard_sub_one_le_treewidth_of_isClique [Finite V] {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K) : K.ncard - 1 ≤ G.treewidth := by
  have htop : G.induce K = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj]
    exact ⟨fun h hEq ↦ h.ne (congrArg Subtype.val hEq),
      fun hne ↦ hK hu hv (fun h ↦ hne (Subtype.ext h))⟩
  have htw : (G.induce K).treewidth = K.ncard - 1 := by
    rw [htop, treewidth_top, Nat.card_coe_set_eq]
  rw [← htw]
  exact treewidth_induce_le G K

/-- Treewidth bound for a union `S ∪ ⋃ C ∈ ℱ, C` of a clique `S` and a finite family `ℱ` of
components of `G \ S`. -/
private theorem treewidth_induce_union_components_le [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsClique S) {k : ℕ} (hkS : S.ncard - 1 ≤ k)
    (hkC : ∀ C : Set V, IsComponentOf G Sᶜ C →
      (G.induce (C ∪ externalNeighborhood G C)).treewidth ≤ k) :
    ∀ ℱ : Finset (Set V), (∀ C ∈ ℱ, IsComponentOf G Sᶜ C) →
      (G.induce (S ∪ ⋃ C ∈ ℱ, C)).treewidth ≤ k := by
  classical
  intro ℱ
  induction ℱ using Finset.induction_on with
  | empty =>
    intro _
    have heq : (S ∪ ⋃ C ∈ (∅ : Finset (Set V)), C) = S := by simp
    rw [treewidth_induce_congr G heq]
    have htop : G.induce S = ⊤ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, top_adj]
      exact ⟨fun h hEq ↦ h.ne (congrArg Subtype.val hEq),
        fun hne ↦ hS hu hv (fun h ↦ hne (Subtype.ext h))⟩
    rw [htop, treewidth_top, Nat.card_coe_set_eq]
    exact hkS
  | @insert C ℱ hCnot ih =>
    intro hℱ
    have hC : IsComponentOf G Sᶜ C := hℱ C (Finset.mem_insert_self C ℱ)
    have hℱ' : ∀ D ∈ ℱ, IsComponentOf G Sᶜ D := fun D hD ↦ hℱ D (Finset.mem_insert_of_mem hD)
    have hIH := ih hℱ'
    let U : Set V := S ∪ ⋃ D ∈ insert C ℱ, D
    let U' : Set V := S ∪ ⋃ D ∈ ℱ, D
    have hU_eq : U = C ∪ U' := by
      ext v
      simp only [U, U', Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
      constructor
      · rintro (h | ⟨D, rfl | hD, hvD⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl hvD
        · exact Or.inr (Or.inr ⟨D, hD, hvD⟩)
      · rintro (hvC | h | ⟨D, hD, hvD⟩)
        · exact Or.inr ⟨C, Or.inl rfl, hvC⟩
        · exact Or.inl h
        · exact Or.inr ⟨D, Or.inr hD, hvD⟩
    have hC_disj_U' : Disjoint C U' := by
      rw [Set.disjoint_left]
      intro v hvC hvU'
      rcases hvU' with hvS | hvD
      · exact hC.subset hvC hvS
      · simp only [Set.mem_iUnion] at hvD
        obtain ⟨D, hDℱ, hvD⟩ := hvD
        have hD := hℱ' D hDℱ
        have hne : C ≠ D := fun heq ↦ hCnot (heq ▸ hDℱ)
        have hdisj := (hC.eq_or_disjoint hD).resolve_left hne
        exact Set.disjoint_left.mp hdisj hvC hvD
    let N : Set V := externalNeighborhood G C
    have hN_sub_S : N ⊆ S := hC.externalNeighborhood_subset
    have hN_sub_U' : N ⊆ U' := hN_sub_S.trans Set.subset_union_left
    let A : Set U := {x | x.1 ∈ C}
    let S' : Set U := {x | x.1 ∈ N}
    let B : Set U := {x | x.1 ∈ U' \ N}
    have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp hC_disj_U' hxA hxB.1
    have hdisjAS' : Disjoint A S' := Set.disjoint_left.mpr fun x hxA hxS' ↦
      hC.subset hxA (hN_sub_S hxS')
    have hdisjBS' : Disjoint B S' := Set.disjoint_left.mpr fun _ hxB hxS' ↦ hxB.2 hxS'
    have hcov : A ∪ B ∪ S' = Set.univ := by
      ext ⟨v, hv⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, iff_true, A, B, S']
      rw [hU_eq] at hv
      rcases hv with hvC | hvU'
      · exact Or.inl (Or.inl hvC)
      · by_cases hvN : v ∈ N
        · exact Or.inr hvN
        · exact Or.inl (Or.inr ⟨hvU', hvN⟩)
    have hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ (G.induce U).Adj x y := by
      intro x hxA y hyB hadj
      have hadjG : G.Adj x.1 y.1 := hadj
      rcases hyB.1 with hyS | hyD
      · exact hyB.2 (mem_externalNeighborhood_iff.mpr
          ⟨fun hyC ↦ hC.subset hyC hyS, x.1, hxA, hadjG⟩)
      · simp only [Set.mem_iUnion] at hyD
        obtain ⟨D, hDℱ, hyD⟩ := hyD
        have hD := hℱ' D hDℱ
        have hne : C ≠ D := fun heq ↦ hCnot (heq ▸ hDℱ)
        have hdisj := (hC.eq_or_disjoint hD).resolve_left hne
        exact hC.not_adj hxA ⟨hD.subset hyD, Set.disjoint_right.mp hdisj hyD⟩ hadjG
    have hS'_cl : (G.induce U).IsClique S' :=
      fun x hx y hy hne ↦ hS (hN_sub_S hx) (hN_sub_S hy) (fun h ↦ hne (Subtype.ext h))
    have htw_split := treewidth_of_clique_partition hdisjAB hdisjAS' hdisjBS' hcov hanti hS'_cl
    have himgA : Subtype.val '' (A ∪ S') = C ∪ N := by
      ext v
      constructor
      · rintro ⟨x, hxA | hxS', rfl⟩
        · exact Or.inl hxA
        · exact Or.inr hxS'
      · rintro (hvC | hvN)
        · exact ⟨⟨v, hU_eq ▸ Or.inl hvC⟩, Or.inl hvC, rfl⟩
        · exact ⟨⟨v, hU_eq ▸ Or.inr (hN_sub_U' hvN)⟩, Or.inr hvN, rfl⟩
    have himgB : Subtype.val '' (B ∪ S') = U' := by
      ext v
      constructor
      · rintro ⟨x, hxB | hxS', rfl⟩
        · exact hxB.1
        · exact hN_sub_U' hxS'
      · intro hvU'
        by_cases hvN : v ∈ N
        · exact ⟨⟨v, hU_eq ▸ Or.inr hvU'⟩, Or.inr hvN, rfl⟩
        · exact ⟨⟨v, hU_eq ▸ Or.inr hvU'⟩, Or.inl ⟨hvU', hvN⟩, rfl⟩
    have htwA : ((G.induce U).induce (A ∪ S')).treewidth ≤ k := by
      rw [(induceInduceIso G U (A ∪ S')).treewidth_eq, treewidth_induce_congr G himgA]
      exact hkC C hC
    have htwB : ((G.induce U).induce (B ∪ S')).treewidth ≤ k := by
      rw [(induceInduceIso G U (B ∪ S')).treewidth_eq, treewidth_induce_congr G himgB]
      exact hIH
    change (G.induce U).treewidth ≤ k
    rw [htw_split]
    exact max_le htwA htwB

/-- **Proposition (`prop:clique-sep`, `main.tex:600-605`)**:
Let `S` be a clique separator of a finite graph `G`. Then `tw(G)` is the larger of `|S| - 1` and
the maximum of `tw(G[C ∪ N_G(C)])` over all components `C` of `S` in `G`. -/
theorem prop_clique_sep [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsCliqueSeparator G S) :
    G.treewidth =
      max (S.ncard - 1)
        (⨆ C : {C : Set V // IsComponentOf G Sᶜ C},
          (G.induce (C.1 ∪ externalNeighborhood G C.1)).treewidth) := by
  classical
  have hSsep : IsSeparator G S := (isCliqueSeparator_iff.mp hS).1
  have hScl : G.IsClique S := (isCliqueSeparator_iff.mp hS).2
  obtain ⟨C₀, _, hC₀, _, _⟩ := isSeparator_iff.mp hSsep
  have hne : Nonempty {C : Set V // IsComponentOf G Sᶜ C} := ⟨⟨C₀, hC₀⟩⟩
  have hfin_comp : Finite {C : Set V // IsComponentOf G Sᶜ C} := Subtype.finite
  have hbdd : BddAbove (Set.range fun C : {C : Set V // IsComponentOf G Sᶜ C} ↦
      (G.induce (C.1 ∪ externalNeighborhood G C.1)).treewidth) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · -- Upper bound via finite union of all components of `G \ S`.
    let ℱ : Finset (Set V) := (Set.toFinite {C : Set V | IsComponentOf G Sᶜ C}).toFinset
    have hℱ : ∀ C ∈ ℱ, IsComponentOf G Sᶜ C := fun C hC ↦
      (Set.Finite.mem_toFinset _).mp hC
    have huniv : S ∪ ⋃ C ∈ ℱ, C = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        obtain ⟨C, hC, hvC⟩ := exists_isComponentOf_mem G (U := Sᶜ) hvS
        exact ⟨C, (Set.Finite.mem_toFinset _).mpr hC, hvC⟩
    have hle := treewidth_induce_union_components_le hScl (le_max_left _ _)
      (fun C hC ↦ (le_ciSup hbdd ⟨C, hC⟩).trans (le_max_right _ _)) ℱ hℱ
    rw [treewidth_induce_congr G huniv, (induceUnivIso G).treewidth_eq] at hle
    exact hle
  · -- Lower bound: `|S| - 1 ≤ tw(G)` and `tw(G[C ∪ N_G(C)]) ≤ tw(G)` for every component `C`.
    refine max_le (ncard_sub_one_le_treewidth_of_isClique hScl) ?_
    exact ciSup_le fun C ↦ treewidth_induce_le G (C.1 ∪ externalNeighborhood G C.1)

/-- **Corollary (`cor:clique-minsep`, `main.tex:607-611`)**:
Let `S` be a clique minimal separator of a finite graph `G`. Then `tw(G)` is the maximum of
`tw(G[C ∪ N_G(C)])` over all components `C` of `S` in `G`. -/
theorem cor_clique_minsep [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsCliqueMinimalSeparator G S) :
    G.treewidth =
      ⨆ C : {C : Set V // IsComponentOf G Sᶜ C},
        (G.induce (C.1 ∪ externalNeighborhood G C.1)).treewidth := by
  have hcs : IsCliqueSeparator G S := isCliqueSeparator_of_isCliqueMinimalSeparator hS
  have hSmin : IsMinimalSeparator G S := (isCliqueMinimalSeparator_iff.mp hS).1
  have hScl : G.IsClique S := (isCliqueMinimalSeparator_iff.mp hS).2
  rw [prop_clique_sep hcs]
  obtain ⟨C₀, _, hC₀, _, _⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hSmin
  have hbdd : BddAbove (Set.range fun C : {C : Set V // IsComponentOf G Sᶜ C} ↦
      (G.induce (C.1 ∪ externalNeighborhood G C.1)).treewidth) :=
    (Set.finite_range _).bddAbove
  have hS_le : S.ncard - 1 ≤ (G.induce (C₀ ∪ externalNeighborhood G C₀)).treewidth := by
    let Ssub : Set (C₀ ∪ externalNeighborhood G C₀ : Set V) := {x | x.1 ∈ S}
    have hSsub_cl : (G.induce (C₀ ∪ externalNeighborhood G C₀)).IsClique Ssub :=
      fun x hx y hy hne ↦ hScl hx hy (fun h ↦ hne (Subtype.ext h))
    have hcard : Ssub.ncard = S.ncard := by
      have himg : Subtype.val '' Ssub = S := by
        ext v
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hvS
          exact ⟨⟨v, Or.inr (hC₀.externalNeighborhood_eq.symm ▸ hvS)⟩, hvS, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [← hcard]
    exact ncard_sub_one_le_treewidth_of_isClique hSsub_cl
  exact max_eq_right (hS_le.trans (le_ciSup hbdd ⟨C₀, hC₀.isComponentOf⟩))

end CliqueSeparatorReduction

section CliqueSeparatorDecomposition

variable {V I : Type*}

/-- Every finite tree on at least two vertices has a leaf (a vertex with a unique neighbor). -/
private theorem exists_leaf_of_isTree [Finite I] [Nontrivial I] {T : SimpleGraph I}
    (hT : T.IsTree) :
    ∃ ℓ p : I, T.Adj ℓ p ∧ ∀ w : I, T.Adj ℓ w → w = p := by
  by_contra hno
  push Not at hno
  have hnoterm : T.HasNoTerminalVertices := by
    rw [hasNoTerminalVertices_def]
    intro v hv
    rw [isTerminalVertex_def] at hv
    obtain ⟨p, hp, huniq⟩ := hv
    obtain ⟨w, hvw, hwne⟩ := hno v p hp
    exact hwne (huniq w hvw)
  have : Infinite I := hT.infinite_of_hasNoTerminalVertices hnoterm
  exact not_finite I

/-- Removing a leaf `ℓ` from a tree `T` produces a tree on `{ℓ}ᶜ`. -/
private theorem isTree_delete_leaf {T : SimpleGraph I} (hT : T.IsTree) {ℓ p : I}
    (hℓp : T.Adj ℓ p) (huniq : ∀ w : I, T.Adj ℓ w → w = p) :
    (T.induce ({ℓ}ᶜ : Set I)).IsTree := by
  have hne : Nonempty ({ℓ}ᶜ : Set I) := ⟨⟨p, hℓp.ne.symm⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · obtain ⟨q, hq, _⟩ := hT.existsUnique_path a.1 b.1
    have hℓ_not : ℓ ∉ q.support := by
      -- An internal vertex of a path has two distinct neighbors in `T`, impossible for a leaf `ℓ`.
      have haux : ∀ {u v : I} (r : T.Walk u v), r.IsPath → u ≠ ℓ → v ≠ ℓ → ℓ ∉ r.support := by
        intro u v r hr hu hv
        induction r with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton]
          exact hu.symm
        | @cons x y z hxy r' ih =>
          simp only [Walk.support_cons, List.mem_cons, not_or]
          refine ⟨hu.symm, ?_⟩
          by_cases hyℓ : y = ℓ
          · subst hyℓ
            cases r' with
            | nil => exact False.elim (hv rfl)
            | @cons _ w _ hyw r'' =>
              have hx_eq : x = p := huniq x hxy.symm
              have hw_eq : w = p := huniq w hyw
              have hnodup := hr.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
              exact False.elim (hnodup.1.2 (hx_eq.trans hw_eq.symm ▸ Walk.start_mem_support r''))
          · exact ih hr.of_cons hyℓ hv
      exact haux q hq a.2 b.2
    exact ⟨q.induce ({ℓ}ᶜ : Set I) fun w hw hℓw ↦ hℓ_not (hℓw ▸ hw)⟩
  · intro v c hc
    have hmap := hc.map (f := (Embedding.induce ({ℓ}ᶜ : Set I)).toHom) Subtype.val_injective
    exact hT.isAcyclic _ hmap

/-- In a tree `T`, the leaf-side `T(ℓ, p)` of a leaf `ℓ` with unique neighbor `p` is `{ℓ}`. -/
private theorem treeSide_leaf_eq_singleton {T : SimpleGraph I} {ℓ p : I}
    (huniq : ∀ w : I, T.Adj ℓ w → w = p) : treeSide T ℓ p = {ℓ} := by
  ext t
  rw [mem_treeSide_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q⟩
    cases q with
    | nil => rfl
    | cons hℓw _ =>
      have hwp := huniq _ hℓw.1
      exact False.elim (hℓw.2 ⟨by simp [hwp], hℓw.1.ne⟩)
  · rintro rfl
    exact Reachable.refl _

/-- In a tree `T`, the non-leaf side `T(p, ℓ)` of a leaf `ℓ` with unique neighbor `p` is `{ℓ}ᶜ`. -/
private theorem treeSide_parent_eq_compl {T : SimpleGraph I} (hT : T.IsTree) {ℓ p : I}
    (hℓp : T.Adj ℓ p) (huniq : ∀ w : I, T.Adj ℓ w → w = p) : treeSide T p ℓ = {ℓ}ᶜ := by
  have hdisj := treeSide_disjoint hT hℓp
  have hunion := treeSide_union_eq_univ hT hℓp
  have hleaf := treeSide_leaf_eq_singleton huniq
  rw [hleaf] at hdisj hunion
  ext t
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro ht hEq
    subst hEq
    exact Set.disjoint_left.mp hdisj rfl ht
  · intro hne
    have hmem : t ∈ ({ℓ} : Set I) ∪ treeSide T p ℓ := by rw [hunion]; trivial
    exact hmem.resolve_left hne

/-- General form of `prop:clique-dec`: for any finite tree-decomposition `(T, X)` of a finite
graph `G` whose adjacent bags intersect in cliques of `G`, `tw(G) = ⨆ i, tw(G[X i])`. -/
theorem treewidth_eq_iSup_bag_of_clique_inter [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    (hcl : ∀ ⦃i j : I⦄, T.Adj i j → G.IsClique (X i ∩ X j)) :
    G.treewidth = ⨆ i : I, (G.induce (X i)).treewidth := by
  -- Prove by strong induction on `n = Nat.card I`, quantifying over `V` and `I` at fixed `u`?
  -- Better: induct on `n : ℕ` for subsets `U : Set V` and `J : Set I` (staying in the same
  -- universe without changing types!).
  suffices hmain : ∀ (n : ℕ) (U : Set V) (J : Set I),
      J.ncard = n →
      ∀ (X' : J → Set U),
        (G.induce U).IsTreeDecomposition (T.induce J) X' →
        (∀ ⦃i j : J⦄, (T.induce J).Adj i j → (G.induce U).IsClique (X' i ∩ X' j)) →
        (G.induce U).treewidth = ⨆ i : J, ((G.induce U).induce (X' i)).treewidth by
    let X₀ : ↑(Set.univ : Set I) → Set ↑(Set.univ : Set V) := fun i ↦ {v | v.1 ∈ X i.1}
    let hT_iso : T.induce (Set.univ : Set I) ≃g T := induceUnivIso T
    have hTD₀ : (G.induce Set.univ).IsTreeDecomposition (T.induce Set.univ) X₀ := by
      have h1 : (T.induce (Set.univ : Set I)).IsTree := by
        refine ⟨?_, ?_⟩
        · have : Nonempty ↑(Set.univ : Set I) :=
            let ⟨i⟩ := hTD.isTree.1.nonempty; ⟨⟨i, trivial⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨q⟩ := hTD.isTree.1.preconnected a.1 b.1
          exact ⟨(q.map hT_iso.symm.toHom).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        · intro v c hc
          exact hTD.isTree.isAcyclic _ (hc.map (f := hT_iso.toHom) hT_iso.injective)
      rw [isTreeDecomposition_iff]
      refine ⟨h1, ?_, ?_, ?_⟩
      · ext ⟨v, _⟩
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X₀, Set.mem_ofPred_eq]
        obtain ⟨i, hi⟩ := hTD.exists_mem_of_vertex v
        exact ⟨⟨i, trivial⟩, hi⟩
      · intro u v huv
        obtain ⟨i, hu, hv⟩ := hTD.exists_bag_of_adj huv
        exact ⟨⟨i, trivial⟩, hu, hv⟩
      · intro v ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨q⟩ := hTD.preconnected_fiber v.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩
        let f : (T.induce {t : I | v.1 ∈ X t}) →g
            ((T.induce Set.univ).induce {t : ↑(Set.univ : Set I) | v ∈ X₀ t}) :=
          ⟨fun z ↦ ⟨⟨z.1, trivial⟩, z.2⟩, fun h ↦ h⟩
        exact ⟨q.map f⟩
    have hcl₀ : ∀ ⦃i j : ↑(Set.univ : Set I)⦄, (T.induce Set.univ).Adj i j →
        (G.induce Set.univ).IsClique (X₀ i ∩ X₀ j) := by
      intro i j hij x hx y hy hne
      exact hcl hij hx hy (fun h ↦ hne (Subtype.ext h))
    have hres := hmain (Set.univ : Set I).ncard Set.univ Set.univ rfl X₀ hTD₀ hcl₀
    rw [(induceUnivIso G).treewidth_eq] at hres
    rw [hres]
    have hbdd_I : BddAbove (Set.range fun i : I ↦ (G.induce (X i)).treewidth) :=
      (Set.finite_range _).bddAbove
    have hbdd_J : BddAbove (Set.range fun i : ↑(Set.univ : Set I) ↦
        ((G.induce Set.univ).induce (X₀ i)).treewidth) := (Set.finite_range _).bddAbove
    have hbag_eq : ∀ i : ↑(Set.univ : Set I),
        ((G.induce Set.univ).induce (X₀ i)).treewidth = (G.induce (X i.1)).treewidth := by
      intro i
      rw [(induceInduceIso G Set.univ (X₀ i)).treewidth_eq]
      have himg : Subtype.val '' (X₀ i) = X i.1 := by
        ext v; constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hv; exact ⟨⟨v, trivial⟩, hv, rfl⟩
      exact treewidth_induce_congr G himg
    have : Nonempty I := hTD.isTree.1.nonempty
    have : Nonempty ↑(Set.univ : Set I) := let ⟨i⟩ := ‹Nonempty I›; ⟨⟨i, trivial⟩⟩
    apply le_antisymm
    · exact ciSup_le fun i ↦ (hbag_eq i).le.trans (le_ciSup hbdd_I i.1)
    · exact ciSup_le fun i ↦ (hbag_eq ⟨i, trivial⟩).ge.trans (le_ciSup hbdd_J ⟨i, trivial⟩)
  intro n
  induction n with
  | zero =>
    intro U J hcard _ hTD' _
    exfalso
    have hemp : J = ∅ := (Set.ncard_eq_zero (Set.toFinite J)).mp hcard
    obtain ⟨⟨i, hi⟩⟩ := hTD'.isTree.1.nonempty
    rw [hemp] at hi
    exact hi
  | succ k ih =>
    intro U J hcard X' hTD' hcl'
    by_cases hk : k = 0
    · subst hk
      -- Single-bag tree decomposition: the unique bag covers `Set.univ`.
      obtain ⟨i₀, hi₀_eq⟩ := Set.ncard_eq_one.mp hcard
      have hi₀J : i₀ ∈ J := hi₀_eq ▸ Set.mem_singleton i₀
      have huniqJ : ∀ i : J, i = ⟨i₀, hi₀J⟩ := fun i ↦ by
        apply Subtype.ext
        have hi : i.1 ∈ ({i₀} : Set I) := hi₀_eq ▸ i.2
        exact Set.mem_singleton_iff.mp hi
      have hX_univ : X' ⟨i₀, hi₀J⟩ = Set.univ := by
        ext v
        simp only [Set.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := hTD'.exists_mem_of_vertex v
        rwa [huniqJ i] at hi
      have : Unique J := ⟨⟨⟨i₀, hi₀J⟩⟩, huniqJ⟩
      rw [ciSup_unique, huniqJ default, treewidth_induce_congr (G.induce U) hX_univ,
        (induceUnivIso _).treewidth_eq]
    · have hnt : Nontrivial J := by
        have hcardJ : 1 < Nat.card J := by rw [Nat.card_coe_set_eq]; omega
        exact Finite.one_lt_card_iff_nontrivial.mp hcardJ
      obtain ⟨ℓ, p, hℓp, huniq⟩ := exists_leaf_of_isTree hTD'.isTree
      let J' : Set I := J \ {ℓ.1}
      have hJ'_card : J'.ncard = k := by
        rw [Set.ncard_sdiff_singleton_of_mem ℓ.2, hcard]
        simp
      have hsep := prop_edge_separator hTD' hℓp
      have hleaf_side : treeSide (T.induce J) ℓ p = {ℓ} := treeSide_leaf_eq_singleton huniq
      have hpar_side : treeSide (T.induce J) p ℓ = {ℓ}ᶜ :=
        treeSide_parent_eq_compl hTD'.isTree hℓp huniq
      have hside_ℓ : sideVertices (T.induce J) X' ℓ p = X' ℓ := by
        ext v
        simp [mem_sideVertices_iff, hleaf_side]
      let W : Set U := sideVertices (T.induce J) X' p ℓ
      let S : Set U := X' ℓ ∩ X' p
      have hinter_eq : X' ℓ ∩ W = S := by
        rw [← hside_ℓ]
        exact hsep.1
      have hunion_eq : X' ℓ ∪ W = Set.univ := by
        ext v
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex v
        by_cases htl : t = ℓ
        · exact Or.inl (htl ▸ ht)
        · exact Or.inr (mem_sideVertices_iff.mpr ⟨t, by rw [hpar_side]; exact htl, ht⟩)
      -- Split `G.induce U` across the clique `S = X' ℓ ∩ X' p` into `X' ℓ \ S` and `W \ S`.
      let A : Set U := X' ℓ \ S
      let B : Set U := W \ S
      have hdisjAB : Disjoint A B := by
        rw [Set.disjoint_left]
        intro v hvA hvB
        exact hvA.2 (hinter_eq ▸ ⟨hvA.1, hvB.1⟩)
      have hdisjAS : Disjoint A S := Set.disjoint_sdiff_left
      have hdisjBS : Disjoint B S := Set.disjoint_sdiff_left
      have hcov : A ∪ B ∪ S = Set.univ := by
        ext v
        have hv : v ∈ X' ℓ ∪ W := by rw [hunion_eq]; trivial
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true, A, B]
        rcases hv with hv | hv <;> by_cases hvS : v ∈ S <;> simp [hv, hvS]
      have hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ (G.induce U).Adj x y := by
        intro x hxA y hyB hadj
        have hx_side : x ∈ sideVertices (T.induce J) X' ℓ p \ sideVertices (T.induce J) X' p ℓ := by
          rw [hside_ℓ]
          exact ⟨hxA.1, fun hxW ↦ hxA.2 (hinter_eq ▸ ⟨hxA.1, hxW⟩)⟩
        have hy_side : y ∈ sideVertices (T.induce J) X' p ℓ \ sideVertices (T.induce J) X' ℓ p := by
          rw [hside_ℓ]
          exact ⟨hyB.1, fun hyX ↦ hyB.2 (hinter_eq ▸ ⟨hyX, hyB.1⟩)⟩
        exact (hsep.2 x hx_side y hy_side).not_adj hadj
      have hAS : A ∪ S = X' ℓ := Set.sdiff_union_of_subset Set.inter_subset_left
      have hBS : B ∪ S = W := by
        have hSW : S ⊆ W := hinter_eq ▸ Set.inter_subset_right
        exact Set.sdiff_union_of_subset hSW
      have htw_split := treewidth_of_clique_partition hdisjAB hdisjAS hdisjBS hcov hanti (hcl' hℓp)
      rw [treewidth_induce_congr (G.induce U) hAS,
        treewidth_induce_congr (G.induce U) hBS] at htw_split
      -- Apply the induction hypothesis to `U' := Subtype.val '' W` and `J' := J \ {ℓ.1}`.
      let U' : Set V := Subtype.val '' W
      let eW : (G.induce U).induce W ≃g G.induce U' := induceInduceIso G U W
      let eJ' : T.induce J' ≃g (T.induce J).induce ({ℓ}ᶜ : Set J) :=
        { toFun := fun i ↦ ⟨⟨i.1, i.2.1⟩, fun h ↦ i.2.2 (congrArg Subtype.val h)⟩
          invFun := fun i ↦ ⟨i.1.1, i.1.2, fun h ↦ i.2 (Subtype.ext h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hT'_tree : (T.induce J').IsTree := by
        have hdel := isTree_delete_leaf hTD'.isTree hℓp huniq
        refine ⟨?_, ?_⟩
        · have : Nonempty J' := ⟨⟨p.1, p.2, fun h ↦ hℓp.ne (Subtype.ext h.symm)⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          obtain ⟨q⟩ := hdel.1.preconnected (eJ' a) (eJ' b)
          exact ⟨(q.map eJ'.symm.toHom).copy (eJ'.symm_apply_apply a) (eJ'.symm_apply_apply b)⟩
        · intro v c hc
          exact hdel.isAcyclic _ (hc.map (f := eJ'.toHom) eJ'.injective)
      let X'' : J' → Set U' := fun i ↦ {u | ∃ hu : u.1 ∈ U, ⟨u.1, hu⟩ ∈ X' ⟨i.1, i.2.1⟩}
      have hTD'' : (G.induce U').IsTreeDecomposition (T.induce J') X'' := by
        rw [isTreeDecomposition_iff]
        refine ⟨hT'_tree, ?_, ?_, ?_⟩
        · ext ⟨v, x, hxW, rfl⟩
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X'', Set.mem_ofPred_eq]
          rw [mem_sideVertices_iff, hpar_side] at hxW
          obtain ⟨t, ht_ne, hvXt⟩ := hxW
          have htJ' : t.1 ∈ J' := ⟨t.2, fun h ↦ ht_ne (Subtype.ext h)⟩
          exact ⟨⟨t.1, htJ'⟩, x.2, hvXt⟩
        · intro u v huv
          obtain ⟨xu, hxuW, hxu_eq⟩ := u.2
          obtain ⟨xv, hxvW, hxv_eq⟩ := v.2
          have hadj_U : (G.induce U).Adj xu xv := by
            change G.Adj xu.1 xv.1
            rw [hxu_eq, hxv_eq]
            exact huv
          obtain ⟨t, htu, htv⟩ := hTD'.exists_bag_of_adj hadj_U
          have huU : u.1 ∈ U := hxu_eq ▸ xu.2
          have hvU : v.1 ∈ U := hxv_eq ▸ xv.2
          have hxu_sub : xu = ⟨u.1, huU⟩ := Subtype.ext hxu_eq
          have hxv_sub : xv = ⟨v.1, hvU⟩ := Subtype.ext hxv_eq
          by_cases htl : t = ℓ
          · rw [htl] at htu htv
            have hxuS : xu ∈ S := hinter_eq ▸ ⟨htu, hxuW⟩
            have hxvS : xv ∈ S := hinter_eq ▸ ⟨htv, hxvW⟩
            have hpJ' : p.1 ∈ J' := ⟨p.2, fun h ↦ hℓp.ne (Subtype.ext h.symm)⟩
            exact ⟨⟨p.1, hpJ'⟩, ⟨huU, hxu_sub ▸ hxuS.2⟩, ⟨hvU, hxv_sub ▸ hxvS.2⟩⟩
          · have htJ' : t.1 ∈ J' := ⟨t.2, fun h ↦ htl (Subtype.ext h)⟩
            exact ⟨⟨t.1, htJ'⟩, ⟨huU, hxu_sub ▸ htu⟩, ⟨hvU, hxv_sub ▸ htv⟩⟩
        · intro u
          rw [hT'_tree.preconnected_induce_iff_forall_isPath_subset]
          intro a b ha hb q hq w hw
          obtain ⟨x, hxW, hx_eq⟩ := u.2
          have huU : u.1 ∈ U := hx_eq ▸ x.2
          have hx_sub : x = ⟨u.1, huU⟩ := Subtype.ext hx_eq
          have ha' : ⟨a.1, a.2.1⟩ ∈ {t : J | x ∈ X' t} := by
            obtain ⟨hxU, hxXa⟩ := ha
            have : x = ⟨u.1, hxU⟩ := Subtype.ext hx_eq
            exact this ▸ hxXa
          have hb' : ⟨b.1, b.2.1⟩ ∈ {t : J | x ∈ X' t} := by
            obtain ⟨hxU, hxXb⟩ := hb
            have : x = ⟨u.1, hxU⟩ := Subtype.ext hx_eq
            exact this ▸ hxXb
          let ι : T.induce J' →g T.induce J := ⟨fun z ↦ ⟨z.1, z.2.1⟩, fun h ↦ h⟩
          have hι_inj : Function.Injective ι :=
            fun z₁ z₂ h ↦ Subtype.ext (congrArg (fun z : J ↦ z.1) h)
          have hq_map : (q.map ι).IsPath := hq.map hι_inj
          have hw_map : ι w ∈ (q.map ι).support := by
            have hmem_map : ∀ {c d : J'} (r : (T.induce J').Walk c d) {z : J'},
                z ∈ r.support → ι z ∈ (r.map ι).support := by
              intro c d r z hz
              induction r with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hz
                simp [hz]
              | cons _ r' ih =>
                simp only [Walk.support_cons, Walk.map_cons, List.mem_cons] at hz ⊢
                rcases hz with rfl | hz
                · exact Or.inl rfl
                · exact Or.inr (ih hz)
            exact hmem_map q hw
          have hxXw := (hTD'.isTree.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD'.preconnected_fiber x)) ha' hb' hq_map hw_map
          exact ⟨huU, hx_sub ▸ hxXw⟩
      have hcl'' : ∀ ⦃i j : J'⦄, (T.induce J').Adj i j →
          (G.induce U').IsClique (X'' i ∩ X'' j) := by
        intro i j hij u hu v hv hne
        obtain ⟨huU, huXi⟩ := hu.1
        obtain ⟨_, huXj⟩ := hu.2
        obtain ⟨hvU, hvXi⟩ := hv.1
        obtain ⟨_, hvXj⟩ := hv.2
        exact hcl' (show (T.induce J).Adj ⟨i.1, i.2.1⟩ ⟨j.1, j.2.1⟩ from hij)
          ⟨huXi, huXj⟩ ⟨hvXi, hvXj⟩
          (fun h ↦ hne (Subtype.ext (congrArg (fun z : U ↦ z.1) h)))
      have hIH := ih U' J' hJ'_card X'' hTD'' hcl''
      have htwW : ((G.induce U).induce W).treewidth =
          ⨆ i : J', ((G.induce U').induce (X'' i)).treewidth := by
        rw [eW.treewidth_eq, hIH]
      have hbag_match : ∀ i : J',
          ((G.induce U').induce (X'' i)).treewidth =
            ((G.induce U).induce (X' ⟨i.1, i.2.1⟩)).treewidth := by
        intro i
        rw [(induceInduceIso G U' (X'' i)).treewidth_eq,
          (induceInduceIso G U (X' ⟨i.1, i.2.1⟩)).treewidth_eq]
        have himg : Subtype.val '' (X'' i) = Subtype.val '' (X' ⟨i.1, i.2.1⟩) := by
          ext v
          constructor
          · rintro ⟨u, ⟨huU, huX⟩, rfl⟩
            exact ⟨⟨u.1, huU⟩, huX, rfl⟩
          · rintro ⟨x, hxX, rfl⟩
            have hxW : x ∈ W := by
              rw [mem_sideVertices_iff, hpar_side]
              exact ⟨⟨i.1, i.2.1⟩, fun h ↦ i.2.2 (congrArg Subtype.val h), hxX⟩
            exact ⟨⟨x.1, x, hxW, rfl⟩, ⟨x.2, hxX⟩, rfl⟩
        exact treewidth_induce_congr G himg
      have hbdd_J : BddAbove (Set.range fun i : J ↦ ((G.induce U).induce (X' i)).treewidth) :=
        (Set.finite_range _).bddAbove
      have hbdd_J' : BddAbove (Set.range fun i : J' ↦ ((G.induce U').induce (X'' i)).treewidth) :=
        (Set.finite_range _).bddAbove
      have : Nonempty J := ⟨ℓ⟩
      have : Nonempty J' := ⟨⟨p.1, p.2, fun h ↦ hℓp.ne (Subtype.ext h.symm)⟩⟩
      rw [htw_split, htwW]
      apply le_antisymm
      · refine max_le (le_ciSup hbdd_J ℓ) ?_
        exact ciSup_le fun i ↦ (hbag_match i).le.trans (le_ciSup hbdd_J ⟨i.1, i.2.1⟩)
      · exact ciSup_le fun i ↦ by
          by_cases hil : i = ℓ
          · subst hil; exact le_max_left _ _
          · have hiJ' : i.1 ∈ J' := ⟨i.2, fun h ↦ hil (Subtype.ext h)⟩
            exact ((hbag_match ⟨i.1, hiJ'⟩).ge.trans
              (le_ciSup hbdd_J' ⟨i.1, hiJ'⟩)).trans (le_max_right _ _)

/-- **Proposition (`prop:clique-dec`, `main.tex:628-633`)**:
Let `(T, X)` be a finite clique-separator decomposition of a finite graph `G`.
Then `tw(G)` is the maximum of `tw(G[X i])` over all atoms `G[X i]` of `(T, X)`. -/
theorem prop_clique_dec [Finite V] [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hCSD : IsCliqueSeparatorDecomp G T X) :
    G.treewidth = ⨆ i : I, (G.induce (X i)).treewidth :=
  treewidth_eq_iSup_bag_of_clique_inter
    (isCliqueSeparatorDecomp_iff.mp hCSD).1
    (fun _ _ hij ↦ (isCliqueMinimalSeparator_iff.mp
      ((isCliqueSeparatorDecomp_iff.mp hCSD).2.1 hij)).2)

end CliqueSeparatorDecomposition

end Papers.arxiv_2108_07551
