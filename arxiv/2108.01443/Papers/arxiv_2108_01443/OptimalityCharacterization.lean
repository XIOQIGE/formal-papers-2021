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

public import Papers.arxiv_2108_01443.OptimalMatchings

import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Characterization of `p`-Optimal and `n`-Optimal Complex Unit Gain Graphs

This module proves the four main optimality characterization theorems from Section 3 of Lu and Wu
(*Inertia indices of a complex unit gain graph in terms of matching number*, `arXiv:2108.01443v1`),
both for arbitrary finite complex unit gain graphs and specialized to connected graphs inside
`Papers.arxiv_2108_01443`.

## Main declarations

1. **`p`-Lower optimality**:
   `theorem_3_9`, `theorem_3_9_of_connected`.
2. **`p`-Upper optimality**:
   `theorem_3_10`, `theorem_3_10_of_connected`.
3. **`n`-Lower and `n`-Upper optimality**:
   `theorem_3_11`, `theorem_3_11_of_connected`, `theorem_3_12`, `theorem_3_12_of_connected`.

## Source correspondence

Corresponds to Theorems 3.9–3.12 (`\label{th:3.9}`–`\label{th:3.12}`, `main.tex:377-551`) of
`main.tex`.

## Formalization notes

None in Theorems 3.9–3.12 beyond the upstream `le:2.6`(c) rescue and `le:3.7`(f) vertex-set typo
documented in `README.md` (`## Formalization Notes`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Shared Structural Helpers for Theorems 3.9–3.12 -/

section SharedHelpers

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma maxMatchingSize_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.maxMatchingSize = 0 := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  rw [← hcard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ a b =>
  exact (hM.1 he).ne (Subsingleton.elim a b)

private lemma maxMatchingSize_cycleQuotient_eq_compl_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  have hcyc_empty : IsEmpty (SimpleCycle G) := ⟨fun C ↦ by
    obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
    exact hacyc c hc⟩
  let iso : cycleQuotient G ≃g G.induce (cycleVertSet G)ᶜ :=
    { toFun := fun
        | .nonCyclic v => v
        | .cyclic C => hcyc_empty.elim C
      invFun := CycleQuotientVert.nonCyclic
      left_inv := fun
        | .nonCyclic _ => rfl
        | .cyclic C => hcyc_empty.elim C
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {p q} ↦ by
        rcases p with v | C
        · rcases q with w | D
          · simp only [cycleQuotient_adj_iff, ne_eq, CycleQuotientVert.nonCyclic.injEq,
              Subtype.ext_iff, cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff, exists_eq_left,
              induce_adj]
            exact ⟨fun h ↦ ⟨G.ne_of_adj h, h⟩, And.right⟩
          · exact hcyc_empty.elim D
        · exact hcyc_empty.elim C }
  exact maxMatchingSize_congr iso

private lemma maxMatchingSize_cycleQuotient_eq_compl_of_iso_cycleGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (eC : G ≃g cycleGraph n)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  have _ := subsingleton_simpleCycle_cycleGraph hn
  have hsubC : Subsingleton (SimpleCycle G) :=
    (mapSimpleCycleIso eC).injective.subsingleton
  obtain ⟨u₀, c₀, hc₀⟩ := exists_isCycle_cycleGraph hn
  let γ₀ := SimpleCycle.ofWalk c₀ hc₀
  have hmem_all : ∀ x : V, x ∈ cycleVertSet G := fun x ↦ by
    have hm := (simpleCycle_cycleGraph_vertSet_eq_univ hn γ₀).symm ▸ Set.mem_univ (eC x)
    exact (mem_cycleVertSet_iso_iff eC x).mpr (mem_cycleVertSet_iff.mpr ⟨γ₀, hm⟩)
  have _ : IsEmpty ((cycleVertSet G)ᶜ : Set V) := ⟨fun x ↦ x.2 (hmem_all x.1)⟩
  have _ : Subsingleton (CycleQuotientVert G) := ⟨fun
    | .nonCyclic v, _ => False.elim (v.2 (hmem_all v.1))
    | _, .nonCyclic w => False.elim (w.2 (hmem_all w.1))
    | .cyclic C₁, .cyclic C₂ => congrArg CycleQuotientVert.cyclic (hsubC.elim C₁ C₂)⟩
  rw [maxMatchingSize_eq_zero_of_subsingleton (cycleQuotient G),
    maxMatchingSize_eq_zero_of_subsingleton (G.induce (cycleVertSet G)ᶜ)]

private lemma pairwiseDisjointCycles_induce {V : Type*} {G : SimpleGraph V} (s : Set V)
    (hdisj : PairwiseDisjointCycles G) : PairwiseDisjointCycles (G.induce s) := by
  rw [pairwiseDisjointCycles_iff] at hdisj ⊢
  intro C₁ C₂ hne
  let emb : Sym2 s ↪ Sym2 V := mapSym2Emb ⟨Subtype.val, Subtype.val_injective⟩
  let mapC : SimpleCycle (G.induce s) → SimpleCycle G := fun C ↦ ⟨C.edges.map emb, by
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨(Embedding.induce s).toHom u, c.map (Embedding.induce s).toHom,
      hc.map Subtype.val_injective, fun e ↦ ?_⟩
    simp only [Finset.mem_map, Walk.edges_map, List.mem_map, SimpleCycle.mem_edges_ofWalk_iff]
    rfl⟩
  have hmap_ne : mapC C₁ ≠ mapC C₂ := fun heq ↦
    hne (SimpleCycle.ext (Finset.map_injective emb (congrArg SimpleCycle.edges heq)))
  have hmem_map : ∀ (C : SimpleCycle (G.induce s)) (x : s),
      x ∈ C.vertSet → x.1 ∈ (mapC C).vertSet := fun C x hx ↦ by
    obtain ⟨e, he, hxe⟩ := C.mem_vertSet_iff.mp hx
    exact (mapC C).mem_vertSet_iff.mpr
      ⟨emb e, Finset.mem_map.mpr ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩
  exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp (hdisj _ _ hmap_ne) (hmem_map C₁ x hx₁) (hmem_map C₂ x hx₂)

private lemma forall_cycleType_induce {V : Type*} {G : SimpleGraph V} (φ : G.UnitGain)
    (s : Set V) (P : CycleType → Prop) (h : ∀ C : SimpleCycle G, P (cycleType φ C)) :
    ∀ C' : SimpleCycle (G.induce s), P (cycleType (unitGainInduce φ s) C') := by
  intro C'
  obtain ⟨u, c, hc, rfl⟩ := C'.exists_ofWalk_eq
  rw [unitGainInduce_def, cycleType_pullback_embedding (Embedding.induce s) φ c hc]
  exact h _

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

private lemma not_mem_cycleVertSet_of_isPendant {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V} (hx : G.IsPendant x) : x ∉ cycleVertSet G := by
  intro hxc
  obtain ⟨_, c, hc, hxs⟩ := mem_cycleVertSet_iff_exists_walk.mp hxc
  have h2 := two_le_degree_of_mem_cycle_support hc hxs
  have h1 := isPendant_iff.mp hx
  omega

private lemma pendant_pair_quotient_compl_matching_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y)
    (hy_out : y ∉ cycleVertSet G)
    [Fintype ((cycleVertSet G)ᶜ : Set V)]
    [Fintype ((cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ : Set ({x, y}ᶜ : Set V))] :
    (cycleQuotient G).maxMatchingSize =
        (cycleQuotient (G.induce ({x, y}ᶜ : Set V))).maxMatchingSize + 1 ∧
      (G.induce (cycleVertSet G)ᶜ).maxMatchingSize =
        ((G.induce ({x, y}ᶜ : Set V)).induce
          (cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ).maxMatchingSize + 1 := by
  classical
  have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
  have hx_out : x ∉ cycleVertSet G := not_mem_cycleVertSet_of_isPendant hx
  let x_Q : CycleQuotientVert G := .nonCyclic ⟨x, hx_out⟩
  let y_Q : CycleQuotientVert G := .nonCyclic ⟨y, hy_out⟩
  have hadj_Q : (cycleQuotient G).Adj x_Q y_Q :=
    cycleQuotient_adj_iff.mpr
      ⟨fun h ↦ hxy.ne (congrArg Subtype.val (CycleQuotientVert.nonCyclic.inj h)),
        x, (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl,
        y, (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, hxy⟩
  have hx_pend_Q : (cycleQuotient G).IsPendant x_Q := by
    rw [isPendant_iff, ← (cycleQuotient G).card_neighborFinset_eq_degree]
    have hnbr : (cycleQuotient G).neighborFinset x_Q = {y_Q} := Finset.ext fun q ↦ by
      rw [(cycleQuotient G).mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hxq
        obtain ⟨_, a, ha, b, hb, hab⟩ := cycleQuotient_adj_iff.mp hxq
        rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at ha
        subst ha
        obtain rfl : b = y := hx.existsUnique_adj.unique hab hxy
        rcases q with z | C
        · rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at hb
          exact congrArg CycleQuotientVert.nonCyclic (Subtype.ext hb.symm)
        · rw [cycleQuotientFiber_cyclic] at hb
          exact False.elim (hy_out (mem_cycleVertSet_iff.mpr ⟨C, hb⟩))
      · rintro rfl; exact hadj_Q
    rw [hnbr, Finset.card_singleton]
  have h23_Q := (lemma_2_3 hx_pend_Q hadj_Q).2
  let s : Set V := {x, y}
  have hs : s ⊆ (cycleVertSet G)ᶜ := by
    rintro z (rfl | rfl) <;> assumption
  obtain ⟨iso_Q⟩ := cycleQuotient_induce_compl_nonCyclic_iso hs
  let S_Q : Set (CycleQuotientVert G) :=
    CycleQuotientVert.nonCyclic '' {v : {z : V // z ∉ cycleVertSet G} | v.1 ∈ s}
  have hmem_S_Q : ∀ p : CycleQuotientVert G, p ∈ S_Q ↔ p ∈ ({x_Q, y_Q} : Set _) := fun p ↦ by
    constructor
    · rintro ⟨v, hvs, rfl⟩
      rcases hvs with h | h
      · exact Or.inl (congrArg CycleQuotientVert.nonCyclic (Subtype.ext h))
      · exact Or.inr (congrArg CycleQuotientVert.nonCyclic (Subtype.ext h))
    · rintro (rfl | rfl)
      · exact ⟨⟨x, hx_out⟩, Or.inl rfl, rfl⟩
      · exact ⟨⟨y, hy_out⟩, Or.inr rfl, rfl⟩
  let iso_subQ : (cycleQuotient G).induce (S_Qᶜ : Set _) ≃g
      (cycleQuotient G).induce ({x_Q, y_Q}ᶜ : Set _) :=
    ⟨⟨fun ⟨p, hp⟩ ↦ ⟨p, fun h ↦ hp ((hmem_S_Q p).mpr h)⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, fun h ↦ hp ((hmem_S_Q p).mp h)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hQ_eq : (cycleQuotient G).maxMatchingSize =
      (cycleQuotient (G.induce ({x, y}ᶜ : Set V))).maxMatchingSize + 1 := by
    have hcongr : (cycleQuotient (G.induce ({x, y}ᶜ : Set V))).maxMatchingSize =
        ((cycleQuotient G).induce ({x_Q, y_Q}ᶜ : Set _)).maxMatchingSize := by
      convert maxMatchingSize_congr (iso_Q.trans iso_subQ)
    rw [hcongr]
    exact h23_Q
  let G_O := G.induce (cycleVertSet G)ᶜ
  let x_O : ((cycleVertSet G)ᶜ : Set V) := ⟨x, hx_out⟩
  let y_O : ((cycleVertSet G)ᶜ : Set V) := ⟨y, hy_out⟩
  have hadj_O : G_O.Adj x_O y_O := hxy
  have hx_pend_O : G_O.IsPendant x_O := by
    rw [isPendant_iff, ← G_O.card_neighborFinset_eq_degree]
    have hnbr : G_O.neighborFinset x_O = {y_O} := Finset.ext fun z ↦ by
      rw [G_O.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h ↦ Subtype.ext (hx.existsUnique_adj.unique h hxy), fun h ↦ h ▸ hadj_O⟩
    rw [hnbr, Finset.card_singleton]
  have h23_O := (lemma_2_3 hx_pend_O hadj_O).2
  have hcyc_xy_iff : ∀ z : ({x, y}ᶜ : Set V),
      z ∈ cycleVertSet (G.induce ({x, y}ᶜ : Set V)) ↔ z.1 ∈ cycleVertSet G := fun z ↦ by
    simp only [mem_cycleVertSet_iff_exists_walk]
    constructor
    · rintro ⟨u, c, hc, hz⟩
      exact ⟨u.1, c.map (Embedding.induce _).toHom, hc.map Subtype.val_injective,
        (Walk.support_map _ c).symm ▸ List.mem_map.mpr ⟨z, hz, rfl⟩⟩
    · rintro ⟨u, c, hc, hz⟩
      have hsupp : ∀ w ∈ c.support, w ∈ ({x, y}ᶜ : Set V) := fun w hw hm ↦ by
        have hwc : w ∈ cycleVertSet G := mem_cycleVertSet_iff_exists_walk.mpr ⟨u, c, hc, hw⟩
        rcases hm with rfl | rfl
        · exact hx_out hwc
        · exact hy_out hwc
      let c' := c.induce ({x, y}ᶜ : Set V) hsupp
      refine ⟨⟨u, hsupp u (Walk.start_mem_support _)⟩, c',
        .of_map (by rw [Walk.map_induce]; exact hc), ?_⟩
      have hmap : z.1 ∈ (c'.map (Embedding.induce ({x, y}ᶜ : Set V)).toHom).support := by
        rwa [Walk.map_induce]
      rw [Walk.support_map, List.mem_map] at hmap
      obtain ⟨z', hz', hzeq⟩ := hmap
      exact Subtype.ext hzeq ▸ hz'
  let iso_O : G_O.induce ({x_O, y_O}ᶜ : Set _) ≃g
      (G.induce ({x, y}ᶜ : Set V)).induce (cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ :=
    { toFun := fun ⟨⟨z, hzc⟩, hzxy⟩ ↦
        ⟨⟨z, fun h ↦ hzxy (h.elim (fun h1 ↦ Or.inl (Subtype.ext h1))
            (fun h2 ↦ Or.inr (Subtype.ext h2)))⟩,
          fun h ↦ hzc ((hcyc_xy_iff _).mp h)⟩
      invFun := fun ⟨⟨z, hzxy⟩, hzc⟩ ↦
        ⟨⟨z, fun h ↦ hzc ((hcyc_xy_iff ⟨z, hzxy⟩).mpr h)⟩,
          fun h ↦ h.elim (fun h1 ↦ hzxy (Or.inl (congrArg Subtype.val h1)))
            (fun h2 ↦ hzxy (Or.inr (congrArg Subtype.val h2)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hO_eq : (G.induce (cycleVertSet G)ᶜ).maxMatchingSize =
      ((G.induce ({x, y}ᶜ : Set V)).induce
        (cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ).maxMatchingSize + 1 := by
    have hcongr := maxMatchingSize_congr iso_O
    convert h23_O.trans (by rw [hcongr])
  exact ⟨hQ_eq, hO_eq⟩

private lemma cycleGraph_cyclomaticNumber_eq_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).cyclomaticNumber = 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg :
      ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * Fintype.card (Fin (m + 3)) :=
    (Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le).trans (by simp [mul_comm])
  have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
  have hc := hconn.cyclomaticNumber_eq
  omega

private lemma isPLowerOptimal_of_iso_cycleGraph_typeA {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n) (eC : G ≃g cycleGraph n) (φ : G.UnitGain)
    (hA : ∀ C : SimpleCycle G, cycleType φ C = .typeA) : IsPLowerOptimal φ := by
  obtain ⟨u, c, hc⟩ := exists_isCycle_cycleGraph hn
  let γ : SimpleCycle G := (mapSimpleCycleIso eC).symm (SimpleCycle.ofWalk c hc)
  have hγ := hA γ
  have hlen_γ : γ.length = n := by
    have eV : γ.vertSet ≃ ((mapSimpleCycleIso eC γ).vertSet : Set (Fin n)) :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨eC x, (mem_vertSet_mapSimpleCycleIso eC γ (eC x)).mpr (by simpa using hx)⟩,
       fun ⟨y, hy⟩ ↦ ⟨eC.symm y, (mem_vertSet_mapSimpleCycleIso eC γ y).mp hy⟩,
       fun ⟨x, _⟩ ↦ Subtype.ext (eC.symm_apply_apply x),
       fun ⟨y, _⟩ ↦ Subtype.ext (eC.apply_symm_apply y)⟩
    have heq : γ.length = (mapSimpleCycleIso eC γ).length := by
      rw [← γ.card_vertSet, ← (mapSimpleCycleIso eC γ).card_vertSet]
      exact Nat.card_congr eV
    rw [heq, (mapSimpleCycleIso eC).apply_symm_apply, ← (SimpleCycle.ofWalk c hc).card_vertSet,
      simpleCycle_cycleGraph_vertSet_eq_univ hn _, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hev : Even n := hlen_γ ▸ even_length_of_cycleType_eq_typeA hγ
  have hp := (lemma_2_8_typeA hn eC φ hγ).1
  have hm : G.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr eC).trans (maxMatchingSize_cycleGraph n)
  have hc1 : G.cyclomaticNumber = 1 := by
    classical
    have he1 := eC.cyclomaticNumber_eq
    have he2 := cycleGraph_cyclomaticNumber_eq_one hn
    convert he1.trans he2
  rw [isPLowerOptimal_def, hp, hm, hc1]
  obtain ⟨k, hk⟩ := hev
  omega

private lemma isPUpperOptimal_of_iso_cycleGraph_typeC {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 3 ≤ n) (eC : G ≃g cycleGraph n) (φ : G.UnitGain)
    (hC : ∀ C : SimpleCycle G, cycleType φ C = .typeC) : IsPUpperOptimal φ := by
  obtain ⟨u, c, hc⟩ := exists_isCycle_cycleGraph hn
  let γ : SimpleCycle G := (mapSimpleCycleIso eC).symm (SimpleCycle.ofWalk c hc)
  have hγ := hC γ
  have hlen_γ : γ.length = n := by
    have eV : γ.vertSet ≃ ((mapSimpleCycleIso eC γ).vertSet : Set (Fin n)) :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨eC x, (mem_vertSet_mapSimpleCycleIso eC γ (eC x)).mpr (by simpa using hx)⟩,
       fun ⟨y, hy⟩ ↦ ⟨eC.symm y, (mem_vertSet_mapSimpleCycleIso eC γ y).mp hy⟩,
       fun ⟨x, _⟩ ↦ Subtype.ext (eC.symm_apply_apply x),
       fun ⟨y, _⟩ ↦ Subtype.ext (eC.apply_symm_apply y)⟩
    have heq : γ.length = (mapSimpleCycleIso eC γ).length := by
      rw [← γ.card_vertSet, ← (mapSimpleCycleIso eC γ).card_vertSet]
      exact Nat.card_congr eV
    rw [heq, (mapSimpleCycleIso eC).apply_symm_apply, ← (SimpleCycle.ofWalk c hc).card_vertSet,
      simpleCycle_cycleGraph_vertSet_eq_univ hn _, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hodd : Odd n := hlen_γ ▸ odd_length_of_cycleType_eq_typeC hγ
  have hp := (lemma_2_8_typeC hn eC φ hγ).1
  have hm : G.maxMatchingSize = n / 2 :=
    (maxMatchingSize_congr eC).trans (maxMatchingSize_cycleGraph n)
  have hc1 : G.cyclomaticNumber = 1 := by
    classical
    have he1 := eC.cyclomaticNumber_eq
    have he2 := cycleGraph_cyclomaticNumber_eq_one hn
    convert he1.trans he2
  rw [isPUpperOptimal_def, hp, hm, hc1]
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma isClassG_of_connected_of_not_acyc_of_not_cycleGraph {V : Type*}
    {G : SimpleGraph V} (hConn : G.Connected) (hdisj : PairwiseDisjointCycles G)
    (hnot : ¬ G.IsAcyclic) (hnoC : ¬ ∃ C : SimpleCycle G, Nonempty (G ≃g cycleGraph C.length)) :
    IsClassG G := by
  refine isClassG_iff.mpr ⟨hnot, hdisj, fun hc ↦ ?_⟩
  obtain ⟨u₀⟩ := hConn.nonempty
  let comp := G.connectedComponentMk u₀
  have hcomp_univ : ∀ v : V, v ∈ comp := fun v ↦ ConnectedComponent.sound (hConn v u₀)
  let iso : comp.toSimpleGraph ≃g G :=
    ⟨⟨Subtype.val, fun v ↦ ⟨v, hcomp_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun {a b} ↦ comp.toSimpleGraph_adj a.2 b.2⟩
  rcases hc comp with htree | ⟨n, hn, ⟨eC⟩⟩
  · exact hnot fun x c hxc ↦ htree.isAcyclic (c.map iso.symm.toHom) (hxc.map iso.symm.injective)
  · obtain ⟨u, c, hc₀⟩ := exists_isCycle_cycleGraph hn
    let eCG : cycleGraph n ≃g G := eC.symm.trans iso
    let γ : SimpleCycle G := SimpleCycle.ofWalk (c.map eCG.toHom) (hc₀.map eCG.injective)
    have hlen : γ.length = n := by
      have hlen1 := simpleCycle_cycleGraph_vertSet_eq_univ hn (SimpleCycle.ofWalk c hc₀)
      have hlen2 : (SimpleCycle.ofWalk c hc₀).length = n := by
        rw [← (SimpleCycle.ofWalk c hc₀).card_vertSet, hlen1, Nat.card_coe_set_eq, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      simpa [γ, SimpleCycle.length_ofWalk] using hlen2
    exact hnoC ⟨γ, ⟨iso.symm.trans (hlen ▸ eC)⟩⟩

private lemma mem_cycleVertSet_joinByEdge_inl' {V₁ V₂ : Type*} {C : SimpleGraph V₁}
    {H : SimpleGraph V₂} {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n) (u w : V₁) (v : V₂) :
    Sum.inl w ∈ cycleVertSet (joinByEdge C H u v) := by
  obtain ⟨u₀, c, hc⟩ := exists_isCycle_cycleGraph hn
  let emb : cycleGraph n ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inl ∘ eC.symm, Sum.inl_injective.comp eC.symm.injective⟩,
      fun {_ _} ↦ (joinByEdge_adj_inl_inl C H u v _ _).trans eC.symm.map_rel_iff⟩
  have hwin : eC w ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (simpleCycle_cycleGraph_vertSet_eq_univ hn (SimpleCycle.ofWalk c hc)).symm ▸ Set.mem_univ _
  refine mem_cycleVertSet_iff_exists_walk.mpr
    ⟨emb u₀, c.map emb.toHom, hc.map emb.injective, ?_⟩
  rw [Walk.support_map, List.mem_map]
  exact ⟨eC w, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hwin, by simp [emb]⟩

private lemma odd_of_forall_cycleType_typeC_joinByEdge {V₁ V₂ : Type*}
    {C : SimpleGraph V₁} {H : SimpleGraph V₂} {n : ℕ} (hn : 3 ≤ n) (eC : C ≃g cycleGraph n)
    (φ_C : C.UnitGain) (φ_H : H.UnitGain) (u : V₁) (v : V₂) (z : Circle)
    (hC : ∀ γ : SimpleCycle (joinByEdge C H u v),
      cycleType (joinByEdgeGain φ_C φ_H u v z) γ = .typeC) : Odd n := by
  obtain ⟨w, c, hc⟩ := exists_isCycle_cycleGraph hn
  have hlen1 := simpleCycle_cycleGraph_vertSet_eq_univ hn (SimpleCycle.ofWalk c hc)
  have hlen_c : c.length = n := by
    have heq : (SimpleCycle.ofWalk c hc).length = n := by
      rw [← (SimpleCycle.ofWalk c hc).card_vertSet, hlen1, Nat.card_coe_set_eq, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    simpa [SimpleCycle.length_ofWalk] using heq
  let emb : cycleGraph n ↪g joinByEdge C H u v :=
    ⟨⟨Sum.inl ∘ eC.symm, Sum.inl_injective.comp eC.symm.injective⟩,
      fun {_ _} ↦ (joinByEdge_adj_inl_inl C H u v _ _).trans eC.symm.map_rel_iff⟩
  let γ := SimpleCycle.ofWalk (c.map emb.toHom) (hc.map emb.injective)
  have hodd := odd_length_of_cycleType_eq_typeC (hC γ)
  simpa [γ, SimpleCycle.length_ofWalk, hlen_c] using hodd

private lemma card_compl_pair_lt {V : Type*} [Fintype V] (x y : V)
    [Fintype ({x, y}ᶜ : Set V)] : Fintype.card ({x, y}ᶜ : Set V) < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
    (b := x) (by rintro ⟨⟨_, hz⟩, hzx⟩; exact hz (hzx ▸ .inl rfl))

private lemma pendant_pair_quotient_compl_matching_eq_of_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} (hx : G.IsPendant x) (hxy : G.Adj x y)
    (hy_out : y ∉ cycleVertSet G) [Fintype ((cycleVertSet G)ᶜ : Set V)]
    [Fintype ((cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ : Set ({x, y}ᶜ : Set V))]
    (hT : (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) :
    (cycleQuotient (G.induce ({x, y}ᶜ : Set V))).maxMatchingSize =
      ((G.induce ({x, y}ᶜ : Set V)).induce
        (cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ).maxMatchingSize := by
  have hp := pendant_pair_quotient_compl_matching_eq hx hxy hy_out
  have h1 : (cycleQuotient G).maxMatchingSize =
      (cycleQuotient (G.induce ({x, y}ᶜ : Set V))).maxMatchingSize + 1 := by
    convert hp.1
  have h2 : (G.induce (cycleVertSet G)ᶜ).maxMatchingSize =
      ((G.induce ({x, y}ᶜ : Set V)).induce
        (cycleVertSet (G.induce ({x, y}ᶜ : Set V)))ᶜ).maxMatchingSize + 1 := by
    convert hp.2
  omega

private lemma pendant_pair_inertia_matching_cyclomatic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G.UnitGain) {x y : V}
    (hx : G.IsPendant x) (hxy : G.Adj x y) (hx_out : x ∉ cycleVertSet G)
    (hy_out : y ∉ cycleVertSet G) [Fintype ({x, y}ᶜ : Set V)] :
    (G.maxMatchingSize : ℤ) = ((G.induce ({x, y}ᶜ : Set V)).maxMatchingSize : ℤ) + 1 ∧
      (posInertiaIndex φ : ℤ) =
        (posInertiaIndex (unitGainInduce φ ({x, y}ᶜ : Set V)) : ℤ) + 1 ∧
      ((G.induce ({x, y}ᶜ : Set V)).cyclomaticNumber : ℤ) = (G.cyclomaticNumber : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · classical
    have h := congrArg (Nat.cast : ℕ → ℤ) (lemma_2_3 hx hxy).2
    push_cast at h
    convert h
  · classical
    have h := congrArg (Nat.cast : ℕ → ℤ) (lemma_2_11 φ hx hxy).1.2
    push_cast at h
    convert h
  · have h := cyclomaticNumber_induce_compl_pair_eq hxy.ne hx_out hy_out
    convert congrArg (Nat.cast : ℕ → ℤ) h

private lemma not_connected_cycleQuotient_eq_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hConn : ¬ G.Connected) (φ : G.UnitGain)
    [Fintype ((cycleVertSet G)ᶜ : Set V)]
    (hstep : ∀ (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
      (iso : (G.induce S) ⊕g (G.induce (Sᶜ : Set V)) ≃g G),
      Fintype.card S < Fintype.card V → Fintype.card (Sᶜ : Set V) < Fintype.card V →
      UnitGain.pullback iso.toHom φ =
        unitGainSum (unitGainInduce φ S) (unitGainInduce φ (Sᶜ : Set V)) →
      ∀ [Fintype ((cycleVertSet (G.induce S))ᶜ : Set S)]
        [Fintype ((cycleVertSet (G.induce (Sᶜ : Set V)))ᶜ : Set (Sᶜ : Set V))],
        (cycleQuotient (G.induce S)).maxMatchingSize =
            ((G.induce S).induce (cycleVertSet (G.induce S))ᶜ).maxMatchingSize ∧
          (cycleQuotient (G.induce (Sᶜ : Set V))).maxMatchingSize =
            ((G.induce (Sᶜ : Set V)).induce
              (cycleVertSet (G.induce (Sᶜ : Set V)))ᶜ).maxMatchingSize) :
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  classical
  by_cases hneV : Nonempty V
  · obtain ⟨S, _, _, iso, hS_lt, hSc_lt, hpb⟩ :=
      exists_compl_sum_iso_of_not_connected hConn φ
    have _ : Fintype ((cycleVertSet (G.induce S))ᶜ : Set S) := Fintype.ofFinite _
    have _ : Fintype ((cycleVertSet (G.induce (Sᶜ : Set V)))ᶜ : Set (Sᶜ : Set V)) :=
      Fintype.ofFinite _
    have _ : Fintype ((cycleVertSet ((G.induce S) ⊕g (G.induce (Sᶜ : Set V))))ᶜ :
        Set (S ⊕ (Sᶜ : Set V))) := Fintype.ofFinite _
    obtain ⟨hT₁, hT₂⟩ := hstep S iso hS_lt hSc_lt hpb
    exact (maxMatchingSize_cycleQuotient_eq_compl_iso_iff iso).mp
      ((maxMatchingSize_cycleQuotient_eq_compl_sum_iff
        (G.induce S) (G.induce (Sᶜ : Set V))).mpr ⟨hT₁, hT₂⟩)
  · have _ : IsEmpty V := not_nonempty_iff.mp hneV
    exact maxMatchingSize_cycleQuotient_eq_compl_of_isAcyclic fun u _ _ ↦ isEmptyElim u

private lemma not_connected_suff_cases {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hConn : ¬ G.Connected) (φ : G.UnitGain)
    (hdisj : PairwiseDisjointCycles G) (t : CycleType)
    (hct : ∀ C : SimpleCycle G, cycleType φ C = t)
    [Fintype ((cycleVertSet G)ᶜ : Set V)]
    (hT : (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize)
    {P : Prop} (hEmpty : G.IsAcyclic → P)
    (hNonempty : ∀ (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
      (iso : (G.induce S) ⊕g (G.induce (Sᶜ : Set V)) ≃g G),
      Fintype.card S < Fintype.card V → Fintype.card (Sᶜ : Set V) < Fintype.card V →
      UnitGain.pullback iso.toHom φ =
        unitGainSum (unitGainInduce φ S) (unitGainInduce φ (Sᶜ : Set V)) →
      PairwiseDisjointCycles (G.induce S) → PairwiseDisjointCycles (G.induce (Sᶜ : Set V)) →
      (∀ C : SimpleCycle (G.induce S), cycleType (unitGainInduce φ S) C = t) →
      (∀ C : SimpleCycle (G.induce (Sᶜ : Set V)),
        cycleType (unitGainInduce φ (Sᶜ : Set V)) C = t) →
      ∀ [Fintype ((cycleVertSet (G.induce S))ᶜ : Set S)]
        [Fintype ((cycleVertSet (G.induce (Sᶜ : Set V)))ᶜ : Set (Sᶜ : Set V))],
        (cycleQuotient (G.induce S)).maxMatchingSize =
          ((G.induce S).induce (cycleVertSet (G.induce S))ᶜ).maxMatchingSize →
        (cycleQuotient (G.induce (Sᶜ : Set V))).maxMatchingSize =
          ((G.induce (Sᶜ : Set V)).induce
            (cycleVertSet (G.induce (Sᶜ : Set V)))ᶜ).maxMatchingSize →
        P) : P := by
  classical
  by_cases hneV : Nonempty V
  · obtain ⟨S, _, _, iso, hS_lt, hSc_lt, hpb⟩ :=
      exists_compl_sum_iso_of_not_connected hConn φ
    let G₁ := G.induce S
    let G₂ := G.induce (Sᶜ : Set V)
    let φ₁ := unitGainInduce φ S
    let φ₂ := unitGainInduce φ (Sᶜ : Set V)
    have _ : Fintype ((cycleVertSet G₁)ᶜ : Set S) := Fintype.ofFinite _
    have _ : Fintype ((cycleVertSet G₂)ᶜ : Set (Sᶜ : Set V)) := Fintype.ofFinite _
    have _ : Fintype ((cycleVertSet (G₁ ⊕g G₂))ᶜ : Set (S ⊕ (Sᶜ : Set V))) :=
      Fintype.ofFinite _
    obtain ⟨hdisj₁, hdisj₂⟩ :=
      pairwiseDisjointCycles_sum_iff.mp ((pairwiseDisjointCycles_iso_iff iso).mpr hdisj)
    have hct_sum : ∀ C : SimpleCycle (G₁ ⊕g G₂), cycleType (unitGainSum φ₁ φ₂) C = t :=
      hpb ▸ (forall_cycleType_pullback_iso_iff iso φ (· = t)).mpr hct
    obtain ⟨hct₁, hct₂⟩ := (forall_cycleType_unitGainSum_iff φ₁ φ₂ (· = t)).mp hct_sum
    have hT_sum : (cycleQuotient (G₁ ⊕g G₂)).maxMatchingSize =
        ((G₁ ⊕g G₂).induce (cycleVertSet (G₁ ⊕g G₂))ᶜ).maxMatchingSize :=
      (maxMatchingSize_cycleQuotient_eq_compl_iso_iff iso).mpr hT
    obtain ⟨hT₁, hT₂⟩ := (maxMatchingSize_cycleQuotient_eq_compl_sum_iff G₁ G₂).mp hT_sum
    exact hNonempty S iso hS_lt hSc_lt hpb hdisj₁ hdisj₂ hct₁ hct₂ hT₁ hT₂
  · have _ : IsEmpty V := not_nonempty_iff.mp hneV
    exact hEmpty fun u _ _ ↦ isEmptyElim u

end SharedHelpers

/-! ### 2. `p`-Lower Optimality Characterization (`th:3.9`) -/

section Theorem39

private lemma theorem_3_9_suff_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)],
    Fintype.card V ≤ m → PairwiseDisjointCycles G →
    (∀ C : SimpleCycle G, cycleType φ C = .typeA) →
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize →
    IsPLowerOptimal φ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ φ _ hcard hdisj hA hT
    classical
    by_cases hacyc : G.IsAcyclic
    · rw [isPLowerOptimal_def, (lemma_2_10 hacyc φ).1,
        G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc]
      simp
    · by_cases hConn : G.Connected
      · by_cases hC : ∃ C : SimpleCycle G, Nonempty (G ≃g cycleGraph C.length)
        · obtain ⟨C, ⟨eC⟩⟩ := hC
          exact isPLowerOptimal_of_iso_cycleGraph_typeA C.three_le_length eC φ hA
        · have hG := isClassG_of_connected_of_not_acyc_of_not_cycleGraph hConn hdisj hacyc hC
          have h213 := lemma_2_13 hG hT
          obtain ⟨x, hx⟩ := h213.1
          obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
          have hx_out : x ∉ cycleVertSet G := not_mem_cycleVertSet_of_isPendant hx
          have hy_out : y ∉ cycleVertSet G := h213.2 y (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
          let H := G.induce ({x, y}ᶜ : Set V)
          have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
          have _ : Fintype ((cycleVertSet H)ᶜ : Set ({x, y}ᶜ : Set V)) := Fintype.ofFinite _
          have hopt_H := ih _ ((card_compl_pair_lt x y).trans_le hcard)
            (unitGainInduce φ ({x, y}ᶜ : Set V)) le_rfl (pairwiseDisjointCycles_induce _ hdisj)
            (forall_cycleType_induce φ _ (· = .typeA) hA)
            (pendant_pair_quotient_compl_matching_eq_of_eq hx hxy hy_out hT)
          obtain ⟨hm, hp, hc⟩ :=
            pendant_pair_inertia_matching_cyclomatic φ hx hxy hx_out hy_out
          rw [isPLowerOptimal_def] at hopt_H ⊢
          have hopt_H' : (posInertiaIndex (unitGainInduce φ ({x, y}ᶜ : Set V)) : ℤ) =
              (H.maxMatchingSize : ℤ) - (H.cyclomaticNumber : ℤ) := by
            convert hopt_H
          omega
      · refine not_connected_suff_cases hConn φ hdisj .typeA hA hT
          (fun hacyc' ↦ by
            rw [isPLowerOptimal_def, (lemma_2_10 hacyc' φ).1,
              G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc']
            simp)
          fun S _ _ iso hS_lt hSc_lt hpb hdisj₁ hdisj₂ hA₁ hA₂ _ _ hT₁ hT₂ ↦ ?_
        have hopt₁ := ih _ (by omega) (unitGainInduce φ S) le_rfl hdisj₁ hA₁ hT₁
        have hopt₂ := ih _ (by omega) (unitGainInduce φ (Sᶜ : Set V)) le_rfl hdisj₂ hA₂ hT₂
        exact (isPLowerOptimal_pullback_iso_iff iso φ).mp
          (hpb ▸ (isPLowerOptimal_unitGainSum_iff _ _).mpr ⟨hopt₁, hopt₂⟩)

private lemma theorem_3_9_nec_c_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)],
    Fintype.card V ≤ m → IsPLowerOptimal φ →
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ φ _ hcard hopt
    classical
    by_cases hacyc : G.IsAcyclic
    · exact maxMatchingSize_cycleQuotient_eq_compl_of_isAcyclic hacyc
    · by_cases hConn : G.Connected
      · have hdisj := pairwiseDisjointCycles_of_isPLowerOptimal hopt
        rcases exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected
            hConn hdisj hacyc with ⟨x, hx⟩ | ⟨C, hC⟩ | ⟨C, ⟨eC⟩⟩
        · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
          have hy_out : y ∉ cycleVertSet G := fun hyc ↦
            (lemma_3_4_c φ hyc (Or.inl hopt)).2 (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
          let H := G.induce ({x, y}ᶜ : Set V)
          have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
          have _ : Fintype ((cycleVertSet H)ᶜ : Set ({x, y}ᶜ : Set V)) := Fintype.ofFinite _
          have hopt_H := (lemma_3_5 φ hx hxy).1 hopt
          have hT_H := ih _ ((card_compl_pair_lt x y).trans_le hcard)
            (unitGainInduce φ ({x, y}ᶜ : Set V)) le_rfl
            ((isPLowerOptimal_congr_decidable _ _ _).mp hopt_H)
          have hp := pendant_pair_quotient_compl_matching_eq hx hxy hy_out
          omega
        · obtain ⟨u, v, z, iso, hpb⟩ := iso_joinByEdge_of_isPendantCycle φ hC
          let C_G := G.induce C.vertSet
          let H_G := G.induce (C.vertSetᶜ : Set V)
          let J := joinByEdge C_G H_G u v
          let φ_C := unitGainInduce φ C.vertSet
          let φ_H := unitGainInduce φ (C.vertSetᶜ : Set V)
          let φ_J := joinByEdgeGain φ_C φ_H u v z
          have hopt_J : IsPLowerOptimal φ_J := by
            have hopt_pb := (isPLowerOptimal_pullback_iso_iff iso φ).mpr hopt
            rw [hpb] at hopt_pb
            exact hopt_pb
          obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce (isPendantCycle_iff.mp hC).1
          let S_K : Set (C.vertSet ⊕ (C.vertSetᶜ : Set V)) :=
            insert (Sum.inl u) (Set.range (Sum.inr : _ → _))
          have _ : Fintype S_K := Fintype.ofFinite _
          have hopt_Hu := lemma_3_7_f C.three_le_length eC.symm φ_C φ_H u v z hopt_J
          let H_bot := joinByEdge (⊥ : SimpleGraph Unit) H_G () v
          let φ_bot := joinByEdgeGain (1 : (⊥ : SimpleGraph Unit).UnitGain) φ_H () v z
          let eqvK : Unit ⊕ (C.vertSetᶜ : Set V) ≃ S_K :=
            { toFun := fun
                | .inl () => ⟨.inl u, Or.inl rfl⟩
                | .inr y => ⟨.inr y, Or.inr ⟨y, rfl⟩⟩
              invFun := fun ⟨w, hw⟩ ↦ match w with
                | .inl _ => .inl ()
                | .inr y => .inr y
              left_inv := fun
                | .inl () => rfl
                | .inr _ => rfl
              right_inv := fun ⟨w, hw⟩ ↦ by
                rcases w with a | y
                · rcases hw with ha | ⟨_, hc⟩
                  · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj ha.symm))
                  · cases hc
                · rfl }
          let isoK : H_bot ≃g J.induce S_K :=
            { toEquiv := eqvK
              map_rel_iff' := by
                rintro (⟨⟩ | a) (⟨⟩ | b) <;>
                  simp [eqvK, H_bot, J] }
          have hpb_bot : (unitGainInduce φ_J S_K).pullback isoK.toHom = φ_bot := by
            refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
            have hab' := induce_adj.mp (isoK.map_rel_iff.mpr hab)
            rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
            · exact absurd ((joinByEdge_adj_inl_inl _ _ _ _ _ _).mp hab) (by simp)
            · have hadj1 : J.Adj (.inl u) (.inr b) := hab'
              rw [UnitGain.pullback_apply, unitGainInduce_apply]
              change φ_J.toFun (.inl u) (.inr b) hadj1 = φ_bot.toFun (.inl ()) (.inr b) hab
              rw [joinByEdgeGain_apply_inl_inr, joinByEdgeGain_apply_inl_inr]
            · have hadj1 : J.Adj (.inr a) (.inl u) := hab'
              rw [UnitGain.pullback_apply, unitGainInduce_apply]
              change φ_J.toFun (.inr a) (.inl u) hadj1 = φ_bot.toFun (.inr a) (.inl ()) hab
              rw [joinByEdgeGain_apply_inr_inl, joinByEdgeGain_apply_inr_inl]
            · have hadj1 : J.Adj (.inr a) (.inr b) := hab'
              rw [UnitGain.pullback_apply, unitGainInduce_apply]
              change φ_J.toFun (.inr a) (.inr b) hadj1 = φ_bot.toFun (.inr a) (.inr b) hab
              rw [joinByEdgeGain_apply_inr_inr, joinByEdgeGain_apply_inr_inr]
          have hopt_bot : IsPLowerOptimal φ_bot := by
            have hopt_pb := (isPLowerOptimal_pullback_iso_iff isoK _).mpr hopt_Hu
            rw [hpb_bot] at hopt_pb
            exact hopt_pb
          have hcard_bot : Fintype.card (Unit ⊕ (C.vertSetᶜ : Set V)) < m := by
            have hsum_V : Fintype.card (C.vertSet : Set V) +
                Fintype.card (C.vertSetᶜ : Set V) = Fintype.card V := by
              rw [← Fintype.card_sum]
              exact Fintype.card_congr iso.toEquiv
            have hcard_C : Fintype.card (C.vertSet : Set V) = C.length := by
              rw [← C.card_vertSet, Nat.card_eq_fintype_card]
            have h3 := C.three_le_length
            rw [Fintype.card_sum, Fintype.card_unit]
            omega
          have _ : Fintype ((cycleVertSet H_bot)ᶜ : Set _) := Fintype.ofFinite _
          have _ : Fintype ((cycleVertSet J)ᶜ : Set _) := Fintype.ofFinite _
          have _ : Fintype (SimpleCycle H_bot) := Fintype.ofFinite _
          have _ : Fintype (SimpleCycle J) := Fintype.ofFinite _
          have _ : Fintype (SimpleCycle H_G) := Fintype.ofFinite _
          have _ : Fintype (SimpleCycle C_G) := Fintype.ofFinite _
          have _ : Fintype (SimpleCycle (⊥ : SimpleGraph Unit)) := Fintype.ofFinite _
          have _ : ∀ γ : SimpleCycle H_bot, Fintype γ.vertSet := fun _ ↦ Fintype.ofFinite _
          have _ : ∀ γ : SimpleCycle J, Fintype γ.vertSet := fun _ ↦ Fintype.ofFinite _
          have _ : ∀ γ : SimpleCycle H_G, Fintype γ.vertSet := fun _ ↦ Fintype.ofFinite _
          have _ : ∀ γ : SimpleCycle C_G, Fintype γ.vertSet := fun _ ↦ Fintype.ofFinite _
          have hT_bot := ih _ hcard_bot φ_bot le_rfl hopt_bot
          have h_iso_T : cycleQuotient J ≃g cycleQuotient H_bot :=
            cycleQuotient_joinByEdge_cycleGraph_iso C.three_le_length eC.symm u v
          have hT_eq : (cycleQuotient J).maxMatchingSize =
              (cycleQuotient H_bot).maxMatchingSize := maxMatchingSize_congr h_iso_T
          have h38_bot := (lemma_3_8 φ_bot hopt_bot).2
          have h38_J := (lemma_3_8 φ_J hopt_J).2
          have hm_bot : H_bot.maxMatchingSize = H_G.maxMatchingSize := by
            have hcongr := maxMatchingSize_congr isoK
            have h37d := lemma_3_7_d C.three_le_length eC.symm φ_C φ_H u v z hopt_J
            convert hcongr.trans h37d
          have heven : Even C.length :=
            even_length_of_cycleType_eq_typeA (cycleType_eq_typeA_of_isPLowerOptimal hopt C)
          have hm_J : J.maxMatchingSize = C_G.maxMatchingSize + H_G.maxMatchingSize :=
            lemma_2_2 C_G H_G u v C.three_le_length heven ⟨eC.symm⟩
          have hbot_empty : IsEmpty (SimpleCycle (⊥ : SimpleGraph Unit)) := ⟨fun γ ↦ by
            obtain ⟨w, c, hc, _⟩ := γ.exists_ofWalk_eq
            have hlen := three_le_length_of_isCycle hc
            cases c with
            | nil => simp at hlen
            | @cons _ _ _ h _ => exact h⟩
          have hsum_bot : ∑ γ : SimpleCycle H_bot, (H_bot.induce γ.vertSet).maxMatchingSize =
              ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize := by
            let eqv := simpleCycleJoinByEdgeEquiv (⊥ : SimpleGraph Unit) H_G () v
            have hsum := Fintype.sum_equiv eqv.symm
              (fun p : SimpleCycle (⊥ : SimpleGraph Unit) ⊕ SimpleCycle H_G ↦ match p with
                | .inl _ => 0
                | .inr γ₂ => (H_G.induce γ₂.vertSet).maxMatchingSize)
              (fun γ : SimpleCycle H_bot ↦ (H_bot.induce γ.vertSet).maxMatchingSize)
              (fun p ↦ by
                rcases p with γ₁ | γ₂
                · exact hbot_empty.elim γ₁
                · let iso_γ : H_bot.induce (eqv.symm (.inr γ₂)).vertSet ≃g H_G.induce γ₂.vertSet :=
                    { toFun := fun ⟨x, hx⟩ ↦ match x with
                        | .inl _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                        | .inr b => ⟨b, by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨b', hb', heq⟩ := hx
                            exact Sum.inr.inj heq ▸ hb'⟩
                      invFun := fun ⟨b, hb⟩ ↦ ⟨.inr b,
                        (mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr _ H_G () v γ₂ _).mpr
                          ⟨b, hb, rfl⟩⟩
                      left_inv := fun ⟨x, hx⟩ ↦ match x with
                        | .inl _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                        | .inr _ => rfl
                      right_inv := fun _ ↦ rfl
                      map_rel_iff' := by
                        rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
                        rcases x₁ with _ | b₁
                        · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at h₁
                          obtain ⟨_, _, hc⟩ := h₁; cases hc
                        · rcases x₂ with _ | b₂
                          · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at h₂
                            obtain ⟨_, _, hc⟩ := h₂; cases hc
                          · simp only [induce_adj]
                            exact (joinByEdge_adj_inr_inr _ H_G () v b₁ b₂).symm }
                  convert (maxMatchingSize_congr iso_γ).symm)
            rw [← hsum]
            simp [Fintype.sum_sum_type]
          have hsum_J : ∑ γ : SimpleCycle J, (J.induce γ.vertSet).maxMatchingSize =
              C_G.maxMatchingSize +
                ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize := by
            let eqv := simpleCycleJoinByEdgeEquiv C_G H_G u v
            have _ := subsingleton_simpleCycle_cycleGraph C.three_le_length
            have hsubC : Subsingleton (SimpleCycle C_G) :=
              (mapSimpleCycleIso eC.symm).injective.subsingleton
            obtain ⟨w₀, c₀, hc₀⟩ := exists_isCycle_cycleGraph C.three_le_length
            let C₀ : SimpleCycle C_G := mapSimpleCycleIso eC (SimpleCycle.ofWalk c₀ hc₀)
            have _ : Unique (SimpleCycle C_G) := ⟨⟨C₀⟩, fun γ ↦ hsubC.elim γ C₀⟩
            have hsum := Fintype.sum_equiv eqv.symm
              (fun p : SimpleCycle C_G ⊕ SimpleCycle H_G ↦ match p with
                | .inl _ => C_G.maxMatchingSize
                | .inr γ₂ => (H_G.induce γ₂.vertSet).maxMatchingSize)
              (fun γ : SimpleCycle J ↦ (J.induce γ.vertSet).maxMatchingSize)
              (fun p ↦ by
                rcases p with γ₁ | γ₂
                · have hγ₁_univ : ∀ a : C.vertSet, a ∈ γ₁.vertSet := fun a ↦ by
                    have hiso : mapSimpleCycleIso eC.symm γ₁ = SimpleCycle.ofWalk c₀ hc₀ :=
                      (subsingleton_simpleCycle_cycleGraph C.three_le_length).elim _ _
                    have hm := (mem_vertSet_mapSimpleCycleIso eC.symm γ₁ (eC.symm a)).mp
                      (hiso ▸ (simpleCycle_cycleGraph_vertSet_eq_univ C.three_le_length _).symm ▸
                        Set.mem_univ _)
                    simpa using hm
                  let iso_γ : J.induce (eqv.symm (.inl γ₁)).vertSet ≃g C_G :=
                    { toFun := fun ⟨x, hx⟩ ↦ match x with
                        | .inl a => a
                        | .inr _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                      invFun := fun a ↦ ⟨.inl a,
                        (mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl C_G H_G u v γ₁ _).mpr
                          ⟨a, hγ₁_univ a, rfl⟩⟩
                      left_inv := fun ⟨x, hx⟩ ↦ match x with
                        | .inl _ => rfl
                        | .inr _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                      right_inv := fun _ ↦ rfl
                      map_rel_iff' := by
                        rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
                        rcases x₁ with a₁ | _
                        · rcases x₂ with a₂ | _
                          · change C_G.Adj a₁ a₂ ↔ J.Adj (.inl a₁) (.inl a₂)
                            exact (joinByEdge_adj_inl_inl C_G H_G u v a₁ a₂).symm
                          · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl] at h₂
                            obtain ⟨_, _, hc⟩ := h₂; cases hc
                        · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl] at h₁
                          obtain ⟨_, _, hc⟩ := h₁; cases hc }
                  convert (maxMatchingSize_congr iso_γ).symm
                · let iso_γ : J.induce (eqv.symm (.inr γ₂)).vertSet ≃g H_G.induce γ₂.vertSet :=
                    { toFun := fun ⟨x, hx⟩ ↦ match x with
                        | .inl _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                        | .inr b => ⟨b, by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨b', hb', heq⟩ := hx
                            exact Sum.inr.inj heq ▸ hb'⟩
                      invFun := fun ⟨b, hb⟩ ↦ ⟨.inr b,
                        (mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr C_G H_G u v γ₂ _).mpr
                          ⟨b, hb, rfl⟩⟩
                      left_inv := fun ⟨x, hx⟩ ↦ match x with
                        | .inl _ => False.elim <| by
                            rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at hx
                            obtain ⟨_, _, hc⟩ := hx; cases hc
                        | .inr _ => rfl
                      right_inv := fun _ ↦ rfl
                      map_rel_iff' := by
                        rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩
                        rcases x₁ with _ | b₁
                        · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at h₁
                          obtain ⟨_, _, hc⟩ := h₁; cases hc
                        · rcases x₂ with _ | b₂
                          · rw [mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr] at h₂
                            obtain ⟨_, _, hc⟩ := h₂; cases hc
                          · simp only [induce_adj]
                            exact (joinByEdge_adj_inr_inr C_G H_G u v b₁ b₂).symm }
                  convert (maxMatchingSize_congr iso_γ).symm)
            rw [← hsum]
            simp [Fintype.sum_sum_type]
          have hT_bot' : (cycleQuotient H_bot).maxMatchingSize =
              (H_bot.induce (cycleVertSet H_bot)ᶜ).maxMatchingSize := by
            convert hT_bot
          have hbot_eq : H_bot.maxMatchingSize =
              (cycleQuotient H_bot).maxMatchingSize +
                ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize := by
            have h38 : H_bot.maxMatchingSize =
                (H_bot.induce (cycleVertSet H_bot)ᶜ).maxMatchingSize +
                  ∑ γ : SimpleCycle H_bot, (H_bot.induce γ.vertSet).maxMatchingSize := by
              convert h38_bot
            rw [h38, hT_bot']
            exact congrArg (_ + ·) (by convert hsum_bot)
          have hJ_eq : J.maxMatchingSize =
              (J.induce (cycleVertSet J)ᶜ).maxMatchingSize +
                (C_G.maxMatchingSize +
                  ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize) := by
            have h38 : J.maxMatchingSize =
                (J.induce (cycleVertSet J)ᶜ).maxMatchingSize +
                  ∑ γ : SimpleCycle J, (J.induce γ.vertSet).maxMatchingSize := by
              convert h38_J
            rw [h38]
            exact congrArg (_ + ·) (by convert hsum_J)
          have hT_J : (cycleQuotient J).maxMatchingSize =
              (J.induce (cycleVertSet J)ᶜ).maxMatchingSize := by
            have heq1 : J.maxMatchingSize =
                (cycleQuotient J).maxMatchingSize +
                  (C_G.maxMatchingSize +
                    ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize) := by
              linarith [hm_J, hm_bot, hbot_eq, hT_eq]
            have heq2 : (J.induce (cycleVertSet J)ᶜ).maxMatchingSize +
                  (C_G.maxMatchingSize +
                    ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize) =
                (cycleQuotient J).maxMatchingSize +
                  (C_G.maxMatchingSize +
                    ∑ γ : SimpleCycle H_G, (H_G.induce γ.vertSet).maxMatchingSize) := by
              linarith [hJ_eq, heq1]
            exact (Nat.add_right_cancel heq2).symm
          exact (maxMatchingSize_cycleQuotient_eq_compl_iso_iff iso).mp hT_J
        · exact maxMatchingSize_cycleQuotient_eq_compl_of_iso_cycleGraph C.three_le_length eC
      · refine not_connected_cycleQuotient_eq_compl hConn φ
          fun S _ _ iso hS_lt hSc_lt hpb _ _ ↦ ?_
        obtain ⟨hopt₁, hopt₂⟩ := (isPLowerOptimal_unitGainSum_iff _ _).mp
          (hpb ▸ (isPLowerOptimal_pullback_iso_iff iso φ).mpr hopt)
        exact ⟨ih _ (by omega) _ le_rfl hopt₁, ih _ (by omega) _ le_rfl hopt₂⟩

/-- **Theorem 3.9**: a finite complex unit gain graph `G^φ` (generalizing Lu–Wu
by not requiring `G.Connected`) is `p`-lower optimal if and only if any two cycles share no common
vertices, every cycle is of Type A, and `m(T_G) = m(G - O(G))`. -/
theorem theorem_3_9 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsPLowerOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeA) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  ⟨fun hopt ↦ ⟨pairwiseDisjointCycles_of_isPLowerOptimal hopt,
      cycleType_eq_typeA_of_isPLowerOptimal hopt,
      theorem_3_9_nec_c_aux (Fintype.card V) φ le_rfl hopt⟩,
   fun ⟨hdisj, hA, hT⟩ ↦ theorem_3_9_suff_aux (Fintype.card V) φ le_rfl hdisj hA hT⟩

/-- **Theorem 3.9**: connected complex unit gain graph version matching Lu–Wu
verbatim. -/
theorem theorem_3_9_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_ : G.Connected) (φ : G.UnitGain)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsPLowerOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeA) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  theorem_3_9 φ

end Theorem39

/-! ### 3. `p`-Upper Optimality Characterization (`th:3.10`) -/

section Theorem310

private lemma theorem_3_10_suff_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)],
    Fintype.card V ≤ m → PairwiseDisjointCycles G →
    (∀ C : SimpleCycle G, cycleType φ C = .typeC) →
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize →
    IsPUpperOptimal φ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ φ _ hcard hdisj hC hT
    classical
    by_cases hacyc : G.IsAcyclic
    · rw [isPUpperOptimal_def, (lemma_2_10 hacyc φ).1,
        G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc]
      simp
    · by_cases hConn : G.Connected
      · by_cases hiso : ∃ C : SimpleCycle G, Nonempty (G ≃g cycleGraph C.length)
        · obtain ⟨C, ⟨eC⟩⟩ := hiso
          exact isPUpperOptimal_of_iso_cycleGraph_typeC C.three_le_length eC φ hC
        · have hG := isClassG_of_connected_of_not_acyc_of_not_cycleGraph hConn hdisj hacyc hiso
          have h213 := lemma_2_13 hG hT
          obtain ⟨x, hx⟩ := h213.1
          obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
          have hx_out : x ∉ cycleVertSet G := not_mem_cycleVertSet_of_isPendant hx
          have hy_out : y ∉ cycleVertSet G := h213.2 y (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
          let H := G.induce ({x, y}ᶜ : Set V)
          have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
          have _ : Fintype ((cycleVertSet H)ᶜ : Set ({x, y}ᶜ : Set V)) := Fintype.ofFinite _
          have hopt_H := ih _ ((card_compl_pair_lt x y).trans_le hcard)
            (unitGainInduce φ ({x, y}ᶜ : Set V)) le_rfl (pairwiseDisjointCycles_induce _ hdisj)
            (forall_cycleType_induce φ _ (· = .typeC) hC)
            (pendant_pair_quotient_compl_matching_eq_of_eq hx hxy hy_out hT)
          obtain ⟨hm, hp, hc⟩ :=
            pendant_pair_inertia_matching_cyclomatic φ hx hxy hx_out hy_out
          rw [isPUpperOptimal_def] at hopt_H ⊢
          have hopt_H' : (posInertiaIndex (unitGainInduce φ ({x, y}ᶜ : Set V)) : ℤ) =
              (H.maxMatchingSize : ℤ) + (H.cyclomaticNumber : ℤ) := by
            convert hopt_H
          omega
      · refine not_connected_suff_cases hConn φ hdisj .typeC hC hT
          (fun hacyc' ↦ by
            rw [isPUpperOptimal_def, (lemma_2_10 hacyc' φ).1,
              G.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hacyc']
            simp)
          fun S _ _ iso hS_lt hSc_lt hpb hdisj₁ hdisj₂ hC₁ hC₂ _ _ hT₁ hT₂ ↦ ?_
        have hopt₁ := ih _ (by omega) (unitGainInduce φ S) le_rfl hdisj₁ hC₁ hT₁
        have hopt₂ := ih _ (by omega) (unitGainInduce φ (Sᶜ : Set V)) le_rfl hdisj₂ hC₂ hT₂
        exact (isPUpperOptimal_pullback_iso_iff iso φ).mp
          (hpb ▸ (isPUpperOptimal_unitGainSum_iff _ _).mpr ⟨hopt₁, hopt₂⟩)

private lemma theorem_3_10_nec_c_aux : ∀ (m : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)],
    Fintype.card V ≤ m → IsPUpperOptimal φ →
    (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G _ φ _ hcard hopt
    classical
    by_cases hacyc : G.IsAcyclic
    · exact maxMatchingSize_cycleQuotient_eq_compl_of_isAcyclic hacyc
    · by_cases hConn : G.Connected
      · have hdisj := pairwiseDisjointCycles_of_isPUpperOptimal hopt
        rcases exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected
            hConn hdisj hacyc with ⟨x, hx⟩ | ⟨C, hC⟩ | ⟨C, ⟨eC⟩⟩
        · obtain ⟨y, hxy, _⟩ := hx.existsUnique_adj
          have hy_out : y ∉ cycleVertSet G := fun hyc ↦
            (lemma_3_4_c φ hyc (Or.inr hopt)).2 (isQuasiPendant_iff.mpr ⟨x, hx, hxy⟩)
          let H := G.induce ({x, y}ᶜ : Set V)
          have _ : Fintype ({x, y}ᶜ : Set V) := Fintype.ofFinite _
          have _ : Fintype ((cycleVertSet H)ᶜ : Set ({x, y}ᶜ : Set V)) := Fintype.ofFinite _
          have hopt_H := (lemma_3_5 φ hx hxy).2 hopt
          have hT_H := ih _ ((card_compl_pair_lt x y).trans_le hcard)
            (unitGainInduce φ ({x, y}ᶜ : Set V)) le_rfl
            ((isPUpperOptimal_congr_decidable _ _ _).mp hopt_H)
          have hp := pendant_pair_quotient_compl_matching_eq hx hxy hy_out
          omega
        · obtain ⟨u, v, z, iso, hpb⟩ := iso_joinByEdge_of_isPendantCycle φ hC
          let C_G := G.induce C.vertSet
          let H_G := G.induce (C.vertSetᶜ : Set V)
          let J := joinByEdge C_G H_G u v
          let φ_C := unitGainInduce φ C.vertSet
          let φ_H := unitGainInduce φ (C.vertSetᶜ : Set V)
          let φ_J := joinByEdgeGain φ_C φ_H u v z
          have hopt_J : IsPUpperOptimal φ_J := by
            have hopt_pb := (isPUpperOptimal_pullback_iso_iff iso φ).mpr hopt
            rw [hpb] at hopt_pb
            exact hopt_pb
          obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce (isPendantCycle_iff.mp hC).1
          have hC_J : ∀ γ : SimpleCycle J, cycleType φ_J γ = .typeC :=
            cycleType_eq_typeC_of_isPUpperOptimal hopt_J
          have hodd_C : Odd C.length := odd_of_forall_cycleType_typeC_joinByEdge C.three_le_length
            eC.symm φ_C φ_H u v z hC_J
          have _ : Fintype ({Sum.inl u}ᶜ : Set (C.vertSet ⊕ (C.vertSetᶜ : Set V))) :=
            Fintype.ofFinite _
          have _ : Fintype ({u}ᶜ : Set C.vertSet) := Fintype.ofFinite _
          have hu_cyc : Sum.inl u ∈ cycleVertSet J :=
            mem_cycleVertSet_joinByEdge_inl' C.three_le_length eC.symm u u v
          have h34b := lemma_3_4_b φ_J hu_cyc hopt_J
          let eqv_del : ({u}ᶜ : Set C.vertSet) ⊕ (C.vertSetᶜ : Set V) ≃
              ({Sum.inl u}ᶜ : Set (C.vertSet ⊕ (C.vertSetᶜ : Set V))) :=
            { toFun := fun
                | .inl x => ⟨.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
                | .inr y => ⟨.inr y, by simp⟩
              invFun := fun ⟨x, hx⟩ ↦ match x with
                | .inl w => .inl ⟨w, fun h ↦ hx (congrArg Sum.inl h)⟩
                | .inr y => .inr y
              left_inv := fun
                | .inl _ => rfl
                | .inr _ => rfl
              right_inv := fun ⟨x, _⟩ ↦ match x with
                | .inl _ => rfl
                | .inr _ => rfl }
          let iso_del : (C_G.induce ({u}ᶜ : Set C.vertSet)) ⊕g H_G ≃g
              J.induce ({Sum.inl u}ᶜ : Set (C.vertSet ⊕ (C.vertSetᶜ : Set V))) :=
            { toEquiv := eqv_del
              map_rel_iff' := by
                rintro (a | a) (b | b)
                · simp only [eqv_del, Equiv.coe_fn_mk, induce_adj, J, joinByEdge_adj_inl_inl,
                    sum_adj]
                · simp only [eqv_del, Equiv.coe_fn_mk, induce_adj, J, joinByEdge_adj_inl_inr,
                    sum_adj]
                  exact ⟨fun h ↦ absurd h.1 a.2, False.elim⟩
                · simp only [eqv_del, Equiv.coe_fn_mk, induce_adj, J, joinByEdge_adj_inr_inl,
                    sum_adj]
                  exact ⟨fun h ↦ absurd h.2 b.2, False.elim⟩
                · simp only [eqv_del, Equiv.coe_fn_mk, induce_adj, J, joinByEdge_adj_inr_inr,
                    sum_adj] }
          have hpb_del : (unitGainInduce φ_J ({Sum.inl u}ᶜ : Set _)).pullback iso_del.toHom =
              unitGainSum (unitGainInduce φ_C ({u}ᶜ : Set C.vertSet)) φ_H := by
            refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
            rcases a with a | a <;> rcases b with b | b
            · have h' : (C_G.induce ({u}ᶜ : Set C.vertSet)).Adj a b := hab
              rw [UnitGain.pullback_apply, unitGainInduce_apply]
              dsimp only [iso_del, eqv_del]
              rw [unitGainSum_apply_inl]
              exact (joinByEdgeGain_apply_inl_inl φ_C φ_H u v z _).trans
                ((unitGainInduce_apply φ_C ({u}ᶜ : Set C.vertSet) h').symm)
            · cases hab
            · cases hab
            · have h' : H_G.Adj a b := hab
              rw [UnitGain.pullback_apply, unitGainInduce_apply]
              dsimp only [iso_del, eqv_del]
              rw [unitGainSum_apply_inr]
              exact joinByEdgeGain_apply_inr_inr φ_C φ_H u v z _
          have hopt_sum :
              IsPUpperOptimal (unitGainSum (unitGainInduce φ_C ({u}ᶜ : Set C.vertSet)) φ_H) := by
            have hopt_pb := (isPUpperOptimal_pullback_iso_iff iso_del _).mpr h34b.2.1
            rw [hpb_del] at hopt_pb
            exact hopt_pb
          have hopt_H : IsPUpperOptimal φ_H :=
            (isPUpperOptimal_unitGainSum_iff _ _).mp hopt_sum |>.2
          have hcard_H : Fintype.card (C.vertSetᶜ : Set V) < m := by
            have hlt : Fintype.card (C.vertSetᶜ : Set V) < Fintype.card V :=
              Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := u.1) (by rintro ⟨w, hwu⟩; exact w.2 (hwu ▸ u.2))
            omega
          have _ : Fintype ((cycleVertSet H_G)ᶜ : Set (C.vertSetᶜ : Set V)) := Fintype.ofFinite _
          have hT_H := ih _ hcard_H φ_H le_rfl hopt_H
          have hdisj_H := pairwiseDisjointCycles_of_isPUpperOptimal hopt_H
          have hodd_H : ∀ γ : SimpleCycle H_G, Odd γ.length := fun γ ↦
            odd_length_of_cycleType_eq_typeC (cycleType_eq_typeC_of_isPUpperOptimal hopt_H γ)
          obtain ⟨M_H, hM_H, hM_H_card, hdisj_MH⟩ := (lemma_2_4 H_G hdisj_H hodd_H).mp hT_H
          obtain ⟨M_C, hM_C, hM_C_card⟩ := C_G.exists_isMatchingSet_card_eq_maxMatchingSize
          obtain ⟨M_J, hM_J, hM_J_card, hdisj_MJ⟩ :=
            disjoint_cycleIncidentEdgeSet_joinByEdge_of_matching C.three_le_length eC.symm u v
              hM_C hM_H hdisj_MH
          have h_mCu : (C_G.induce ({u}ᶜ : Set C.vertSet)).maxMatchingSize =
              C_G.maxMatchingSize := by
            let eCu : C_G.induce ({u}ᶜ : Set C.vertSet) ≃g
                (cycleGraph C.length).induce ({eC.symm u}ᶜ : Set (Fin C.length)) :=
              ⟨⟨fun ⟨a, ha⟩ ↦ ⟨eC.symm a, fun h ↦ ha (eC.symm.injective h)⟩,
                fun ⟨i, hi⟩ ↦ ⟨eC i, fun h ↦ hi (by simpa using congrArg eC.symm h)⟩,
                fun _ ↦ Subtype.ext (eC.apply_symm_apply _),
                fun _ ↦ Subtype.ext (eC.symm_apply_apply _)⟩, eC.symm.map_rel_iff⟩
            obtain ⟨eP⟩ :=
              cycleGraph_induce_compl_singleton_iso_pathGraph C.three_le_length (eC.symm u)
            have hmCu := (maxMatchingSize_congr (eCu.trans eP)).trans
              (maxMatchingSize_pathGraph (C.length - 1))
            have hmC := (maxMatchingSize_congr eC.symm).trans (maxMatchingSize_cycleGraph C.length)
            obtain ⟨k, hk⟩ := hodd_C
            rw [hmCu, hmC, hk]
            omega
          have hM_J_max : M_J.card = J.maxMatchingSize := by
            have hcongr := maxMatchingSize_congr iso_del
            rw [maxMatchingSize_sum, h_mCu] at hcongr
            rw [hM_J_card, hM_C_card, hM_H_card, h34b.2.2.2, ← hcongr]
          have _ : Fintype ((cycleVertSet J)ᶜ : Set _) := Fintype.ofFinite _
          have hdisj_J := pairwiseDisjointCycles_of_isPUpperOptimal hopt_J
          have hodd_J : ∀ γ : SimpleCycle J, Odd γ.length :=
            fun γ ↦ odd_length_of_cycleType_eq_typeC (hC_J γ)
          have hT_J := (lemma_2_4 J hdisj_J hodd_J).mpr ⟨M_J, hM_J, hM_J_max, hdisj_MJ⟩
          exact (maxMatchingSize_cycleQuotient_eq_compl_iso_iff iso).mp hT_J
        · exact maxMatchingSize_cycleQuotient_eq_compl_of_iso_cycleGraph C.three_le_length eC
      · refine not_connected_cycleQuotient_eq_compl hConn φ
          fun S _ _ iso hS_lt hSc_lt hpb _ _ ↦ ?_
        obtain ⟨hopt₁, hopt₂⟩ := (isPUpperOptimal_unitGainSum_iff _ _).mp
          (hpb ▸ (isPUpperOptimal_pullback_iso_iff iso φ).mpr hopt)
        exact ⟨ih _ (by omega) _ le_rfl hopt₁, ih _ (by omega) _ le_rfl hopt₂⟩

/-- **Theorem 3.10**: a finite complex unit gain graph `G^φ` (generalizing
Lu–Wu by not requiring `G.Connected`) is `p`-upper optimal if and only if any two cycles share no
common vertices, every cycle is of Type C, and `m(T_G) = m(G - O(G))`. -/
theorem theorem_3_10 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsPUpperOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeC) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  ⟨fun hopt ↦ ⟨pairwiseDisjointCycles_of_isPUpperOptimal hopt,
      cycleType_eq_typeC_of_isPUpperOptimal hopt,
      theorem_3_10_nec_c_aux (Fintype.card V) φ le_rfl hopt⟩,
   fun ⟨hdisj, hC, hT⟩ ↦ theorem_3_10_suff_aux (Fintype.card V) φ le_rfl hdisj hC hT⟩

/-- **Theorem 3.10**: connected complex unit gain graph version matching Lu–Wu
verbatim. -/
theorem theorem_3_10_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_ : G.Connected) (φ : G.UnitGain)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsPUpperOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeC) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  theorem_3_10 φ

end Theorem310

/-! ### 4. `n`-Lower and `n`-Upper Optimality Characterizations (`th:3.11`, `th:3.12`) -/

section Theorems311And312

/-- **Theorem 3.11**: a finite complex unit gain graph `G^φ` (generalizing
Lu–Wu by not requiring `G.Connected`) is `n`-lower optimal if and only if any two cycles share no
common vertices, every cycle is of Type A, and `m(T_G) = m(G - O(G))`. -/
theorem theorem_3_11 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsNLowerOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeA) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [isNLowerOptimal_iff_isPLowerOptimal_neg, theorem_3_9 (-φ)]
  simp only [cycleType_neg_eq_typeA_iff]

/-- **Theorem 3.11**: connected complex unit gain graph version matching Lu–Wu
verbatim. -/
theorem theorem_3_11_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_ : G.Connected) (φ : G.UnitGain)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsNLowerOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeA) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  theorem_3_11 φ

/-- **Theorem 3.12**: a finite complex unit gain graph `G^φ` (generalizing
Lu–Wu by not requiring `G.Connected`) is `n`-upper optimal if and only if any two cycles share no
common vertices, every cycle is of Type D, and `m(T_G) = m(G - O(G))`. -/
theorem theorem_3_12 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : G.UnitGain) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsNUpperOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeD) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [isNUpperOptimal_iff_isPUpperOptimal_neg, theorem_3_10 (-φ)]
  simp only [cycleType_neg_eq_typeC_iff]

/-- **Theorem 3.12**: connected complex unit gain graph version matching Lu–Wu
verbatim. -/
theorem theorem_3_12_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (_ : G.Connected) (φ : G.UnitGain)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    IsNUpperOptimal φ ↔
      PairwiseDisjointCycles G ∧
        (∀ C : SimpleCycle G, cycleType φ C = .typeD) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize :=
  theorem_3_12 φ

end Theorems311And312

end Papers.arxiv_2108_01443
