module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.Energy

import Papers.arxiv_2106_07042.Division
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Complete-Bipartite-Plus-Isolated-Vertices Structure and First Energy Lower Bound

Formalization of the first part of Section 7 Part 2A ("Sharp bounds for energy") of Cardoso,
Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`),
under standard Lean axioms, establishing the complete-bipartite-plus-isolated-vertices predicate
and spectrum, the second spectral moment lower bounds in terms of average degree, Zagreb index, and
largest eigenvalue, the square-energy second-moment lower bound with its exact equality
characterization, and the first parameter-based energy lower bound with its equality
characterization and disconnected witness.

## Main declarations

- **Complete-bipartite-plus-isolated-vertices predicate & spectrum**:
  `Hypergraph.IsAtMostOneCompleteBipartite`, `Hypergraph.isAtMostOneCompleteBipartite_def`,
  `Hypergraph.isAtMostOneCompleteBipartite_iff`, `Hypergraph.bot_isAtMostOneCompleteBipartite`,
  `Hypergraph.trivialOn_isAtMostOneCompleteBipartite`,
  `Hypergraph.isAtMostOneCompleteBipartite_of_edgeSet_eq_empty`,
  `Hypergraph.IsAtMostOneCompleteBipartite.isUniform_two`,
  `Hypergraph.Iso.isAtMostOneCompleteBipartite_iff`,
  `Hypergraph.isIsolated_of_notMem_union_bipartite`,
  `Hypergraph.union_mem_components_of_bipartite`,
  `Hypergraph.energy_of_bipartite_edges`,
  `Hypergraph.sum_adjEigenvalues_sq_of_bipartite_edges`.
- **Second spectral moment lower bounds**:
  `Hypergraph.order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq`,
  `Hypergraph.coRank_sub_one_sq_div_order_mul_zagrebIndex_le_sum_adjEigenvalues_sq`,
  `Hypergraph.coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq`,
  `Hypergraph.order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq`.
- **Square-energy second-moment lower bound & equality characterization**:
  `Hypergraph.two_mul_sum_adjEigenvalues_sq_le_energy_sq`,
  `Hypergraph.energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff`.
- **First energy lower bound (average degree) & disconnected witness**:
  `Hypergraph.sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_iff`,
  `Hypergraph.edgePlusIsolatedThree`,
  `Hypergraph.edgePlusIsolatedThree_equality_and_componentCount`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{bounds}` (lines 797–832 &
886–902):
- `\label{lema-cota1}` (lines 800–815): `Hypergraph.two_mul_sum_adjEigenvalues_sq_le_energy_sq`,
  `Hypergraph.energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff`.
- `\label{cota-inf1}` (lines 822–831):
  `Hypergraph.sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_le_energy`,
  `Hypergraph.energy_eq_sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_iff`,
  `Hypergraph.edgePlusIsolatedThree`.
- `\label{obs-cota-inf}` (lines 886–902):
  `Hypergraph.order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq`,
  `Hypergraph.coRank_sub_one_sq_div_order_mul_zagrebIndex_le_sum_adjEigenvalues_sq`,
  `Hypergraph.coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq`,
  `Hypergraph.order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq`.

## Formalization Notes

None in this module (see `LowerBounds` for the `\label{cota-inf2}` errata).
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial _root_.Matrix

namespace Hypergraph

open _root_.Hypergraph

/-! ### 1. Complete-Bipartite-Plus-Isolated-Vertices Predicate, Structure & Spectrum -/

section CompleteBipartitePlusIsolated

variable {V W : Type*}

/-- A hypergraph `H` *has at most one `2`-uniform complete bipartite connected component* (plus
possibly isolated vertices) if there exist disjoint subsets `A, B ⊆ V(H)` such that `E(H)` consists
precisely of all pairs `{a, b}` with `a ∈ A` and `b ∈ B`. (Choosing `A = ∅` or `B = ∅` yields
`E(H) = ∅`.) -/
def IsAtMostOneCompleteBipartite (H : Hypergraph V) : Prop :=
  ∃ A B : Set V, A ⊆ V(H) ∧ B ⊆ V(H) ∧ Disjoint A B ∧
    E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}}

/-- Definitional unfolding of `Hypergraph.IsAtMostOneCompleteBipartite`. -/
lemma isAtMostOneCompleteBipartite_def (H : Hypergraph V) :
    IsAtMostOneCompleteBipartite H ↔
      ∃ A B : Set V, A ⊆ V(H) ∧ B ⊆ V(H) ∧ Disjoint A B ∧
        E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}} := Iff.rfl

@[grind =]
theorem isAtMostOneCompleteBipartite_iff {H : Hypergraph V} :
    IsAtMostOneCompleteBipartite H ↔
      ∃ A B : Set V, A ⊆ V(H) ∧ B ⊆ V(H) ∧ Disjoint A B ∧
        E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}} := Iff.rfl

@[simp]
theorem bot_isAtMostOneCompleteBipartite : IsAtMostOneCompleteBipartite (⊥ : Hypergraph V) :=
  ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, disjoint_bot_left, by ext; simp⟩

@[simp]
theorem trivialOn_isAtMostOneCompleteBipartite (s : Set V) :
    IsAtMostOneCompleteBipartite (trivialOn s) :=
  ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, disjoint_bot_left, by ext; simp⟩

/-- Every edgeless hypergraph satisfies `IsAtMostOneCompleteBipartite`. -/
theorem isAtMostOneCompleteBipartite_of_edgeSet_eq_empty {H : Hypergraph V} (h : E(H) = ∅) :
    IsAtMostOneCompleteBipartite H :=
  ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, disjoint_bot_left, by ext; simp [h]⟩

/-- Every hypergraph satisfying `IsAtMostOneCompleteBipartite` is `2`-uniform. -/
theorem IsAtMostOneCompleteBipartite.isUniform_two {H : Hypergraph V}
    (h : IsAtMostOneCompleteBipartite H) : H.IsUniform 2 := by
  obtain ⟨A, B, -, -, hdisj, hE⟩ := h
  intro e he
  rw [hE] at he
  obtain ⟨a, ha, b, hb, rfl⟩ := he
  have hab : a ≠ b := fun h' ↦ Set.disjoint_left.mp hdisj ha (h' ▸ hb)
  exact ⟨(Set.finite_singleton b).insert a, Set.ncard_pair hab⟩

private lemma Iso.isAtMostOneCompleteBipartite_of_iso {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) (hG : IsAtMostOneCompleteBipartite G) :
    IsAtMostOneCompleteBipartite H := by
  obtain ⟨A, B, hAV, hBV, hdisj, hE⟩ := hG
  refine ⟨φ.mapSet A, φ.mapSet B, φ.mapSet_subset_vertexSet A, φ.mapSet_subset_vertexSet B,
    Set.disjoint_left.mpr fun w hwA hwB ↦ ?_, ?_⟩
  · obtain ⟨_, hxA⟩ := φ.mem_mapSet_iff.mp hwA
    obtain ⟨_, hxB⟩ := φ.mem_mapSet_iff.mp hwB
    exact Set.disjoint_left.mp hdisj hxA hxB
  · ext f
    constructor
    · intro hf
      have hsym : φ.symm.mapSet f ∈ E(G) := φ.symm_mapSet_mem_edgeSet hf
      rw [hE] at hsym
      obtain ⟨a, ha, b, hb, hab⟩ := hsym
      let a' : V(H) := φ.toEquiv ⟨a, hAV ha⟩
      let b' : V(H) := φ.toEquiv ⟨b, hBV hb⟩
      refine ⟨a'.1, φ.apply_mem_mapSet_iff.mpr ha, b'.1, φ.apply_mem_mapSet_iff.mpr hb, ?_⟩
      have hf_eq := φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf)
      rw [hab] at hf_eq
      rw [← hf_eq]
      ext w
      simp only [Iso.mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, hwa | hwb⟩
        · left
          have h1 : φ.toEquiv ⟨(φ.toEquiv.symm ⟨w, hw⟩ : V), (φ.toEquiv.symm ⟨w, hw⟩).2⟩ =
              ⟨w, hw⟩ := φ.toEquiv.apply_symm_apply _
          have hsub : (⟨(φ.toEquiv.symm ⟨w, hw⟩ : V), (φ.toEquiv.symm ⟨w, hw⟩).2⟩ : V(G)) =
              ⟨a, hAV ha⟩ := Subtype.ext hwa
          rw [hsub] at h1
          exact (congrArg Subtype.val h1).symm
        · right
          have h1 : φ.toEquiv ⟨(φ.toEquiv.symm ⟨w, hw⟩ : V), (φ.toEquiv.symm ⟨w, hw⟩).2⟩ =
              ⟨w, hw⟩ := φ.toEquiv.apply_symm_apply _
          have hsub : (⟨(φ.toEquiv.symm ⟨w, hw⟩ : V), (φ.toEquiv.symm ⟨w, hw⟩).2⟩ : V(G)) =
              ⟨b, hBV hb⟩ := Subtype.ext hwb
          rw [hsub] at h1
          exact (congrArg Subtype.val h1).symm
      · rintro (rfl | rfl)
        · exact ⟨a'.2, Or.inl (by simp [a'])⟩
        · exact ⟨b'.2, Or.inr (by simp [b'])⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨hw₁V, hx₁⟩ := φ.mem_mapSet_iff.mp hw₁
      obtain ⟨hw₂V, hx₂⟩ := φ.mem_mapSet_iff.mp hw₂
      have hsub : ({w₁, w₂} : Set W) ⊆ V(H) :=
        Set.insert_subset hw₁V (Set.singleton_subset_iff.mpr hw₂V)
      rw [← φ.mapSet_symm_mapSet hsub]
      refine φ.mapSet_mem_edgeSet ?_
      rw [hE]
      refine ⟨(φ.toEquiv.symm ⟨w₁, hw₁V⟩ : V), hx₁, (φ.toEquiv.symm ⟨w₂, hw₂V⟩ : V), hx₂, ?_⟩
      ext x
      simp only [φ.symm.mem_mapSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxV, h1 | h2⟩
        · left
          have h0 : φ.toEquiv.symm ⟨(φ.toEquiv ⟨x, hxV⟩ : W), (φ.toEquiv ⟨x, hxV⟩).2⟩ =
              ⟨x, hxV⟩ := φ.toEquiv.symm_apply_apply _
          have hsub' : (⟨(φ.toEquiv ⟨x, hxV⟩ : W), (φ.toEquiv ⟨x, hxV⟩).2⟩ : V(H)) =
              ⟨w₁, hw₁V⟩ := Subtype.ext h1
          rw [hsub'] at h0
          exact (congrArg Subtype.val h0).symm
        · right
          have h0 : φ.toEquiv.symm ⟨(φ.toEquiv ⟨x, hxV⟩ : W), (φ.toEquiv ⟨x, hxV⟩).2⟩ =
              ⟨x, hxV⟩ := φ.toEquiv.symm_apply_apply _
          have hsub' : (⟨(φ.toEquiv ⟨x, hxV⟩ : W), (φ.toEquiv ⟨x, hxV⟩).2⟩ : V(H)) =
              ⟨w₂, hw₂V⟩ := Subtype.ext h2
          rw [hsub'] at h0
          exact (congrArg Subtype.val h0).symm
      · rintro (rfl | rfl)
        · exact ⟨(φ.toEquiv.symm ⟨w₁, hw₁V⟩).2, Or.inl (by simp)⟩
        · exact ⟨(φ.toEquiv.symm ⟨w₂, hw₂V⟩).2, Or.inr (by simp)⟩

/-- Hypergraph isomorphisms preserve and reflect `IsAtMostOneCompleteBipartite`. -/
theorem Iso.isAtMostOneCompleteBipartite_iff {G : Hypergraph V} {H : Hypergraph W}
    (φ : G.Iso H) :
    IsAtMostOneCompleteBipartite G ↔ IsAtMostOneCompleteBipartite H :=
  ⟨Iso.isAtMostOneCompleteBipartite_of_iso φ, Iso.isAtMostOneCompleteBipartite_of_iso φ.symm⟩

/-- Every vertex outside `A ∪ B` in a complete-bipartite hypergraph on `(A, B)` is isolated. -/
theorem isIsolated_of_notMem_union_bipartite {H : Hypergraph V} {A B : Set V}
    (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}}) {v : V} (hv : v ∉ A ∪ B) :
    H.IsIsolated v := by
  intro e he hve
  rw [hE] at he
  obtain ⟨a, ha, b, hb, rfl⟩ := he
  rcases Set.mem_insert_iff.mp hve with rfl | hvb
  · exact hv (Set.mem_union_left _ ha)
  · rw [Set.mem_singleton_iff] at hvb
    exact hv (hvb ▸ Set.mem_union_right _ hb)

/-- When `A` and `B` are nonempty subsets with `A ⊆ V(H)` and
`E(H) = {{a, b} | a ∈ A, b ∈ B}`, `A ∪ B` is a connected component of `H`. -/
theorem union_mem_components_of_bipartite {H : Hypergraph V} {A B : Set V}
    (hAV : A ⊆ V(H)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}}) :
    A ∪ B ∈ H.components := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hcomp : H.componentOf a₀ = A ∪ B := by
    ext v
    rw [mem_componentOf_iff]
    constructor
    · rintro ⟨-, -, hrel⟩
      have key : ∀ {x y : V}, Relation.ReflTransGen H.Adj x y → x ∈ A ∪ B → y ∈ A ∪ B := by
        intro x y hr hx
        induction hr with
        | refl => exact hx
        | @tail z w _ hadj _ =>
          obtain ⟨e, he, _, hwe⟩ := hadj
          rw [hE] at he
          obtain ⟨a, ha, b, hb, rfl⟩ := he
          rcases Set.mem_insert_iff.mp hwe with rfl | hwb
          · exact Set.mem_union_left _ ha
          · rw [Set.mem_singleton_iff] at hwb
            exact hwb ▸ Set.mem_union_right _ hb
      exact key hrel (Set.mem_union_left _ ha₀)
    · rintro (hvA | hvB)
      · have he₁ : ({a₀, b₀} : Set V) ∈ E(H) := by rw [hE]; exact ⟨a₀, ha₀, b₀, hb₀, rfl⟩
        have he₂ : ({v, b₀} : Set V) ∈ E(H) := by rw [hE]; exact ⟨v, hvA, b₀, hb₀, rfl⟩
        have hr₁ : H.VertReachable a₀ b₀ :=
          VertReachable.of_mem_edgeSet he₁ (Set.mem_insert a₀ {b₀}) (Set.mem_insert_of_mem a₀ rfl)
        have hr₂ : H.VertReachable v b₀ :=
          VertReachable.of_mem_edgeSet he₂ (Set.mem_insert v {b₀}) (Set.mem_insert_of_mem v rfl)
        exact hr₁.trans hr₂.symm
      · have he : ({a₀, v} : Set V) ∈ E(H) := by rw [hE]; exact ⟨a₀, ha₀, v, hvB, rfl⟩
        exact VertReachable.of_mem_edgeSet he (Set.mem_insert a₀ {v}) (Set.mem_insert_of_mem a₀ rfl)
  rw [← hcomp]
  exact H.componentOf_mem_components (hAV ha₀)

private def threeWayVertEquiv {α : Type*} (s₁ s₂ : Set α) [DecidablePred (· ∈ s₁)]
    [DecidablePred (· ∈ s₂)] (hdisj : Disjoint s₁ s₂) :
    (↥s₁ ⊕ ↥s₂) ⊕ {x : α // x ∉ s₁ ∧ x ∉ s₂} ≃ α where
  toFun | Sum.inl (Sum.inl x) => x.1 | Sum.inl (Sum.inr x) => x.1 | Sum.inr x => x.1
  invFun x :=
    if h1 : x ∈ s₁ then Sum.inl (Sum.inl ⟨x, h1⟩)
    else if h2 : x ∈ s₂ then Sum.inl (Sum.inr ⟨x, h2⟩) else Sum.inr ⟨x, ⟨h1, h2⟩⟩
  left_inv
    | Sum.inl (Sum.inl ⟨x, hx⟩) => by simp [hx]
    | Sum.inl (Sum.inr ⟨x, hx⟩) => by simp [Set.disjoint_right.mp hdisj hx, hx]
    | Sum.inr ⟨x, ⟨hx1, hx2⟩⟩ => by simp [hx1, hx2]
  right_inv x := by by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂ <;> simp [h1, h2]

/-- Pair degree of distinct vertices `u ≠ v` in a hypergraph whose edges are the complete
bipartite pairs between disjoint sets `A` and `B`. -/
lemma setDegree_pair_of_bipartite_edges {H : Hypergraph V} {A B : Set V}
    (hdisj : Disjoint A B) (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}})
    {u v : V} (huv : u ≠ v) :
    setDegree H {u, v} =
      by classical exact if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then 1 else 0 := by
  classical
  by_cases hc : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
  · have hset : {e ∈ E(H) | {u, v} ⊆ e} = {{u, v}} := by
      ext e
      simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨he, hsub⟩
        rw [hE] at he
        obtain ⟨a, ha, b, hb, rfl⟩ := he
        have hab : a ≠ b := fun h' ↦ Set.disjoint_left.mp hdisj ha (h' ▸ hb)
        exact (Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair hab, Set.ncard_pair huv])
          ((Set.finite_singleton b).insert a)).symm
      · rintro rfl
        refine ⟨?_, Set.Subset.rfl⟩
        rw [hE]
        rcases hc with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact ⟨u, huA, v, hvB, rfl⟩
        · exact ⟨v, hvA, u, huB, Set.pair_comm u v⟩
    rw [ite_eq_left hc, setDegree_def, hset, Set.ncard_singleton]
  · have hset : {e ∈ E(H) | {u, v} ⊆ e} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun e ⟨he, hsub⟩ ↦ by
        rw [hE] at he
        obtain ⟨a, ha, b, hb, rfl⟩ := he
        have hu := hsub (Set.mem_insert u {v})
        have hv := hsub (Set.mem_insert_of_mem u rfl)
        rcases Set.mem_insert_iff.mp hu with rfl | hub <;>
          rcases Set.mem_insert_iff.mp hv with rfl | hvb
        · exact huv rfl
        · rw [Set.mem_singleton_iff] at hvb; subst hvb; exact hc (Or.inl ⟨ha, hb⟩)
        · rw [Set.mem_singleton_iff] at hub; subst hub; exact hc (Or.inr ⟨hb, ha⟩)
        · rw [Set.mem_singleton_iff] at hub hvb; exact huv (hub.trans hvb.symm)
    rw [ite_eq_right hc, setDegree_def, hset, Set.ncard_empty]

private lemma adjMatrix_apply_of_bipartite_edges {H : Hypergraph V} {A B : Set V}
    (hdisj : Disjoint A B) (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}})
    (x y : V(H)) :
    adjMatrix H x y =
      by classical exact
        if ((x : V) ∈ A ∧ (y : V) ∈ B) ∨ ((x : V) ∈ B ∧ (y : V) ∈ A) then 1 else 0 := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have hnot : ¬ (((x : V) ∈ A ∧ (x : V) ∈ B) ∨ ((x : V) ∈ B ∧ (x : V) ∈ A)) := by
      rintro (⟨h1, h2⟩ | ⟨h2, h1⟩) <;> exact Set.disjoint_left.mp hdisj h1 h2
    rw [adjMatrix_apply_self H, ite_eq_right hnot]
  · rw [adjMatrix_apply_of_ne H hxy,
      setDegree_pair_of_bipartite_edges hdisj hE (fun h ↦ hxy (Subtype.ext h))]
    split_ifs <;> simp

/-- Adjacency energy of a finite complete-bipartite-plus-isolated-vertices hypergraph:
`energy H = 2 * √(|A| |B|)`. -/
theorem energy_of_bipartite_edges {H : Hypergraph V} (hV : V(H).Finite) {A B : Set V}
    (hAV : A ⊆ V(H)) (hBV : B ⊆ V(H)) (hdisj : Disjoint A B)
    (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}}) :
    energy H = 2 * Real.sqrt ((A.ncard : ℝ) * (B.ncard : ℝ)) := by
  classical
  let _ : Fintype V(H) := hV.fintype
  have hAfin : A.Finite := hV.subset hAV
  have hBfin : B.Finite := hV.subset hBV
  let S₁ : Set V(H) := {x : V(H) | (x : V) ∈ A}
  let S₂ : Set V(H) := {x : V(H) | (x : V) ∈ B}
  let R := {x : V(H) // x ∉ S₁ ∧ x ∉ S₂}
  have hdisjS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp hdisj hx₁ hx₂
  have hA_card : #hAfin.toFinset = A.ncard := (Set.ncard_eq_toFinset_card A hAfin).symm
  have hB_card : #hBfin.toFinset = B.ncard := (Set.ncard_eq_toFinset_card B hBfin).symm
  let eq₁ : Fin A.ncard ≃ ↥S₁ := (finCongr hA_card.symm).trans <| hAfin.toFinset.equivFin.symm.trans
    ⟨fun x ↦ ⟨⟨x.1, hAV (hAfin.mem_toFinset.mp x.2)⟩, hAfin.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1.1, hAfin.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eq₂ : Fin B.ncard ≃ ↥S₂ := (finCongr hB_card.symm).trans <| hBfin.toFinset.equivFin.symm.trans
    ⟨fun x ↦ ⟨⟨x.1, hBV (hBfin.mem_toFinset.mp x.2)⟩, hBfin.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1.1, hBfin.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqAll : (Fin A.ncard ⊕ Fin B.ncard) ⊕ R ≃ V(H) :=
    (Equiv.sumCongr (Equiv.sumCongr eq₁ eq₂) (Equiv.refl R)).trans (threeWayVertEquiv S₁ S₂ hdisjS)
  have hsub : (adjMatrix H).submatrix eqAll eqAll =
      Matrix.fromBlocks (Matrix.bipartiteOnesBlock A.ncard B.ncard)
        (0 : Matrix (Fin A.ncard ⊕ Fin B.ncard) R ℝ)
        (0 : Matrix R (Fin A.ncard ⊕ Fin B.ncard) ℝ) 0 := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j
      · simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
          adjMatrix_apply_of_bipartite_edges hdisj hE, Matrix.bipartiteOnesBlock_def,
          Set.disjoint_left.mp hdisj (eq₁ i).2, Set.disjoint_left.mp hdisj (eq₁ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
          adjMatrix_apply_of_bipartite_edges hdisj hE, Matrix.bipartiteOnesBlock_def,
          show ((eq₁ i).1 : V) ∈ A from (eq₁ i).2, show ((eq₂ j).1 : V) ∈ B from (eq₂ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
          adjMatrix_apply_of_bipartite_edges hdisj hE, Matrix.bipartiteOnesBlock_def,
          show ((eq₂ i).1 : V) ∈ B from (eq₂ i).2, show ((eq₁ j).1 : V) ∈ A from (eq₁ j).2]
      · simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
          adjMatrix_apply_of_bipartite_edges hdisj hE, Matrix.bipartiteOnesBlock_def,
          Set.disjoint_right.mp hdisj (eq₂ i).2, Set.disjoint_right.mp hdisj (eq₂ j).2]
    · rcases i with i | i <;> simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
        adjMatrix_apply_of_bipartite_edges hdisj hE,
        show (j.1 : V) ∉ A from j.2.1, show (j.1 : V) ∉ B from j.2.2]
    · rcases j with j | j <;> simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
        adjMatrix_apply_of_bipartite_edges hdisj hE,
        show (i.1 : V) ∉ A from i.2.1, show (i.1 : V) ∉ B from i.2.2]
    · simp [Matrix.submatrix_apply, eqAll, threeWayVertEquiv,
        adjMatrix_apply_of_bipartite_edges hdisj hE,
        show (i.1 : V) ∉ A from i.2.1, show (i.1 : V) ∉ B from i.2.2]
  rw [energy_eq_nuclearNorm_adjMatrix H,
    ← Matrix.nuclearNorm_submatrix_equiv eqAll eqAll (adjMatrix H), hsub,
    Matrix.nuclearNorm_fromBlocks_zero, Matrix.nuclearNorm_zero, add_zero,
    Matrix.nuclearNorm_bipartiteOnesBlock]

/-- Second spectral moment of a finite complete-bipartite-plus-isolated-vertices hypergraph:
`∑ i, adjEigenvalues H i ^ 2 = 2 * |A| * |B|`. -/
theorem sum_adjEigenvalues_sq_of_bipartite_edges {H : Hypergraph V} (hV : V(H).Finite)
    {A B : Set V} (hAV : A ⊆ V(H)) (hBV : B ⊆ V(H)) (hdisj : Disjoint A B)
    (hE : E(H) = {e | ∃ a ∈ A, ∃ b ∈ B, e = {a, b}}) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 = 2 * (A.ncard : ℝ) * (B.ncard : ℝ) := by
  classical
  have hAfin : A.Finite := hV.subset hAV
  have hBfin : B.Finite := hV.subset hBV
  rw [sum_adjEigenvalues_sq_eq hV]
  have hrow : ∀ u ∈ hV.toFinset,
      (∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ) ^ 2) =
        (if u ∈ A then (B.ncard : ℝ) else 0) + (if u ∈ B then (A.ncard : ℝ) else 0) := by
    intro u _
    have hterm : ∀ w ∈ hV.toFinset.filter (· ≠ u),
        (setDegree H {u, w} : ℝ) ^ 2 =
          if (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A) then 1 else 0 := fun w hw ↦ by
      have hwu : u ≠ w := (Finset.mem_filter.mp hw).2.symm
      rw [setDegree_pair_of_bipartite_edges hdisj hE hwu]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    by_cases huA : u ∈ A
    · have huB : u ∉ B := Set.disjoint_left.mp hdisj huA
      have hfilt : (hV.toFinset.filter (· ≠ u)).filter
          (fun w ↦ (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) = hBfin.toFinset := by
        ext w
        simp only [Finset.mem_filter, hV.mem_toFinset, hBfin.mem_toFinset, huA, huB, true_and,
          false_and, or_false]
        exact ⟨fun h ↦ h.2, fun hwB ↦ ⟨⟨hBV hwB, fun hwu ↦ huB (hwu ▸ hwB)⟩, hwB⟩⟩
      rw [ite_eq_left huA, ite_eq_right huB, add_zero, ← Finset.sum_filter, hfilt,
        Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card B hBfin]
    · by_cases huB : u ∈ B
      · have hfilt : (hV.toFinset.filter (· ≠ u)).filter
            (fun w ↦ (u ∈ A ∧ w ∈ B) ∨ (u ∈ B ∧ w ∈ A)) = hAfin.toFinset := by
          ext w
          simp only [Finset.mem_filter, hV.mem_toFinset, hAfin.mem_toFinset, huA, huB, true_and,
            false_and, false_or]
          exact ⟨fun h ↦ h.2, fun hwA ↦ ⟨⟨hAV hwA, fun hwu ↦ huA (hwu ▸ hwA)⟩, hwA⟩⟩
        rw [ite_eq_right huA, ite_eq_left huB, zero_add, ← Finset.sum_filter, hfilt,
          Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card A hAfin]
      · rw [ite_eq_right huA, ite_eq_right huB, add_zero]
        exact Finset.sum_eq_zero fun w _ ↦ by simp [huA, huB]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hsumA : (∑ u ∈ hV.toFinset, if u ∈ A then (B.ncard : ℝ) else 0) =
      (A.ncard : ℝ) * (B.ncard : ℝ) := by
    have hf : hV.toFinset.filter (· ∈ A) = hAfin.toFinset := by
      ext u; simp only [Finset.mem_filter, hV.mem_toFinset, hAfin.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAV h, h⟩⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card A hAfin]
  have hsumB : (∑ u ∈ hV.toFinset, if u ∈ B then (A.ncard : ℝ) else 0) =
      (B.ncard : ℝ) * (A.ncard : ℝ) := by
    have hf : hV.toFinset.filter (· ∈ B) = hBfin.toFinset := by
      ext u; simp only [Finset.mem_filter, hV.mem_toFinset, hBfin.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hBV h, h⟩⟩
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card B hBfin]
  rw [hsumA, hsumB]; ring

end CompleteBipartitePlusIsolated

/-! ### 2. Second Spectral Moment Lower Bounds -/

section SecondMomentLowerBounds

private lemma lagrange_sum_sq_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
    have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hmid : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    rw [sq, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmid]; ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [lagrange_sum_sq_sub s f]

variable {V : Type*}

private lemma sum_setDegree_le_sum_setDegree_sq_nat {H : Hypergraph V} (hV : V(H).Finite) (u : V) :
    (by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w}) ≤
      by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 := by
  classical
  exact Finset.sum_le_sum fun w _ ↦ by rw [sq]; exact Nat.le_mul_self _

/-- Second spectral moment lower bound in terms of order, co-rank, and average degree:
for any hypergraph `H` with finite `V(H)`,
`(H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H ≤ ∑ i, adjEigenvalues H i ^ 2`. -/
theorem order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq {H : Hypergraph V}
    (hV : V(H).Finite) :
    (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  classical
  rcases V(H).eq_empty_or_nonempty with hVemp | hVne
  · have hn0 : (H.order : ℝ) = 0 := by simp [order_def, hVemp]
    rw [hn0, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rcases Nat.eq_zero_or_pos (coRank H) with hs0 | hspos
    · rw [hs0, Nat.cast_zero, zero_sub, mul_neg, mul_one, neg_mul]
      have hnn : 0 ≤ (H.order : ℝ) * avgDegree H :=
        mul_nonneg (Nat.cast_nonneg _) (avgDegree_nonneg H)
      exact (neg_nonpos.mpr hnn).trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · rw [sum_adjEigenvalues_sq_eq hV, mul_right_comm, order_mul_avgDegree hV hVne]
      have hnat : (coRank H - 1) * ∑ v ∈ hV.toFinset, H.degree v ≤
          ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun u _ ↦
          (coRank_sub_one_mul_degree_le_sum_setDegree hV u).trans
            (sum_setDegree_le_sum_setDegree_sq_nat hV u)
      have hcast : (((coRank H - 1) * ∑ v ∈ hV.toFinset, H.degree v : ℕ) : ℝ) ≤
          ((∑ u ∈ hV.toFinset,
            ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_sub hspos, Nat.cast_one, Nat.cast_sum, Nat.cast_pow,
        mul_comm ((coRank H : ℝ) - 1)] using hcast

/-- Number of vertices in `hV.toFinset` distinct from a given vertex `u ∈ hV.toFinset`. -/
lemma card_filter_ne_of_mem {H : Hypergraph V} [DecidableEq V] (hV : V(H).Finite) {u : V}
    (hu : u ∈ hV.toFinset) :
    #(hV.toFinset.filter (· ≠ u)) = H.order - 1 := by
  have hfilt : hV.toFinset.filter (· ≠ u) = hV.toFinset.erase u := by
    ext w; simp [Finset.mem_erase, and_comm]
  rw [hfilt, Finset.card_erase_of_mem hu, ← Set.ncard_eq_toFinset_card V(H) hV, ← order_def]

/-- Cauchy–Schwarz row lower bound `((s - 1) d(u))^2 / (n - 1) ≤ ∑_{w ≠ u} d({u, w})^2` at a
vertex `u ∈ V(H)`. -/
lemma row_cs_order_sub_one {H : Hypergraph V} (hV : V(H).Finite) (hspos : 1 ≤ coRank H)
    (hgt1 : 1 < H.order) {u : V} (hu : u ∈ hV.toFinset) :
    (((coRank H : ℝ) - 1) * (H.degree u : ℝ)) ^ 2 / ((H.order : ℝ) - 1) ≤
      by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ) ^ 2 := by
  classical
  have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hgt1
    linarith
  have h1 : ((coRank H : ℝ) - 1) * (H.degree u : ℝ) ≤
      ∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ) := by
    have hcast : (((coRank H - 1) * H.degree u : ℕ) : ℝ) ≤
        ((∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} : ℕ) : ℝ) := by
      exact_mod_cast coRank_sub_one_mul_degree_le_sum_setDegree hV u
    simpa only [Nat.cast_mul, Nat.cast_sub hspos, Nat.cast_one, Nat.cast_sum] using hcast
  have hnn : 0 ≤ ((coRank H : ℝ) - 1) * (H.degree u : ℝ) := by
    have : (1 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hspos
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hsq : (((coRank H : ℝ) - 1) * (H.degree u : ℝ)) ^ 2 ≤
      (∑ w ∈ hV.toFinset.filter (· ≠ u), (setDegree H {u, w} : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn h1 2
  have hcs := sq_sum_le_card_mul_sum_sq (hV.toFinset.filter (· ≠ u))
    (fun w ↦ (setDegree H {u, w} : ℝ))
  have hc : (#(hV.toFinset.filter (· ≠ u)) : ℝ) = (H.order : ℝ) - 1 := by
    rw [card_filter_ne_of_mem hV hu, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc] at hcs
  exact (div_le_iff₀ hn1_pos).mpr ((hsq.trans hcs).trans_eq (mul_comm _ _))

/-- Sharper `(n - 1)`-denominator second spectral moment lower bound in terms of co-rank and
Zagreb index: for any hypergraph `H` with finite `V(H)` and nonempty hyperedges
(`H.HasNonemptyEdges`),
`((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ) ≤`
`∑ i, adjEigenvalues H i ^ 2`. -/
theorem coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * (zagrebIndex H : ℝ) ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  classical
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [(zagrebIndex_eq_zero_iff hV hne).mpr hemp, Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rcases le_or_gt H.order 1 with hle1 | hgt1
    · have hzero : ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) = 0 := by
        have hord_cases : H.order = 0 ∨ H.order = 1 := by omega
        rcases hord_cases with h0 | h1
        · obtain ⟨v₀, hv₀⟩ := hne e₀ he₀
          have hpos : 0 < H.order :=
            (Set.ncard_pos hV).mpr ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀⟩
          omega
        · rw [show (H.order : ℝ) = 1 by exact_mod_cast h1, sub_self, div_zero]
      rw [hzero, zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hspos : 1 ≤ coRank H := le_coRank_of_forall ⟨e₀, he₀⟩ fun e he ↦
        (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mpr (hne e he)
      rw [sum_adjEigenvalues_sq_eq hV, zagrebIndex_eq_sum hV, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [show ((coRank H : ℝ) - 1) ^ 2 / ((H.order : ℝ) - 1) * ((H.degree u ^ 2 : ℕ) : ℝ) =
        (((coRank H : ℝ) - 1) * (H.degree u : ℝ)) ^ 2 / ((H.order : ℝ) - 1) by push_cast; ring]
      exact row_cs_order_sub_one hV hspos hgt1 hu

/-- Second spectral moment lower bound in terms of co-rank, order, and Zagreb index:
for any hypergraph `H` with finite `V(H)` and nonempty hyperedges (`H.HasNonemptyEdges`),
`((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) ≤ ∑ i, adjEigenvalues H i ^ 2`. -/
theorem coRank_sub_one_sq_div_order_mul_zagrebIndex_le_sum_adjEigenvalues_sq
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · rw [(zagrebIndex_eq_zero_iff hV hne).mpr hemp, Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rcases le_or_gt H.order 1 with hle1 | hgt1
    · have hs1 : 1 ≤ coRank H := le_coRank_of_forall ⟨e₀, he₀⟩ fun e he ↦
        (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mpr (hne e he)
      have hs_eq1 : coRank H = 1 := le_antisymm
        ((coRank_le_of_mem he₀).trans
          ((Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV).trans
            (order_def H ▸ hle1))) hs1
      rw [hs_eq1, Nat.cast_one, sub_self, zero_pow (by omega), zero_div, zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)).trans
        (coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_sum_adjEigenvalues_sq hV hne)
      have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hgt1
        linarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) hn1_pos (by linarith)

/-- Second spectral moment lower bound in terms of order and largest adjacency eigenvalue:
for any hypergraph `H`,
`(H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 ≤ ∑ i, adjEigenvalues H i ^ 2`. -/
theorem order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq
    (H : Hypergraph V) :
    (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  rcases le_or_gt H.order 1 with hle1 | hgt1
  · have hzero : (H.order : ℝ) / ((H.order : ℝ) - 1) = 0 := by
      have hc : H.order = 0 ∨ H.order = 1 := by omega
      rcases hc with h0 | h1
      · rw [show (H.order : ℝ) = 0 by exact_mod_cast h0, zero_div]
      · rw [show (H.order : ℝ) = 1 by exact_mod_cast h1, sub_self, div_zero]
    rw [hzero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hpos : 0 < H.order := by omega
    have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hgt1
      linarith
    let i₀ : Fin H.order := ⟨0, hpos⟩
    let s : Finset (Fin H.order) := Finset.univ.erase i₀
    have hc : (#s : ℝ) = (H.order : ℝ) - 1 := by
      have hcard : #s = H.order - 1 := by simp [s]
      rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
    have hsum_s : ∑ i ∈ s, adjEigenvalues H i = -maxEigenvalue H := by
      have hadd := Finset.add_sum_erase Finset.univ (adjEigenvalues H) (Finset.mem_univ i₀)
      rw [sum_adjEigenvalues_eq_zero H, ← maxEigenvalue_eq_adjEigenvalues_zero hpos] at hadd
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq s (adjEigenvalues H)
    rw [hc, hsum_s, neg_sq] at hcs
    have htail : maxEigenvalue H ^ 2 / ((H.order : ℝ) - 1) ≤ ∑ i ∈ s, adjEigenvalues H i ^ 2 :=
      (div_le_iff₀ hn1_pos).mpr (hcs.trans_eq (mul_comm _ _))
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ adjEigenvalues H i ^ 2)
      (Finset.mem_univ i₀)
    rw [← maxEigenvalue_eq_adjEigenvalues_zero hpos] at hsplit
    have hcomb : (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 =
        maxEigenvalue H ^ 2 + maxEigenvalue H ^ 2 / ((H.order : ℝ) - 1) := by
      field_simp [hn1_pos.ne']; ring
    linarith

end SecondMomentLowerBounds

/-! ### 3. Square-Energy Second-Moment Lower Bound & Equality Characterization -/

section SquareEnergyLowerBound

variable {V : Type*}

/-- Off-diagonal expansion of `energy H ^ 2 - 2 * ∑ i, adjEigenvalues H i ^ 2` into nonnegative
terms `|λ_i λ_j| + λ_i λ_j`. -/
lemma energy_sq_sub_two_mul_sum_sq (H : Hypergraph V) :
    energy H ^ 2 - 2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 =
      ∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
        (|adjEigenvalues H i * adjEigenvalues H j| +
          adjEigenvalues H i * adjEigenvalues H j) := by
  have h1 : energy H ^ 2 = ∑ i : Fin H.order, ∑ j : Fin H.order,
      |adjEigenvalues H i * adjEigenvalues H j| := by
    rw [energy_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (abs_mul _ _).symm
  have h2 : (0 : ℝ) = ∑ i : Fin H.order, ∑ j : Fin H.order,
      adjEigenvalues H i * adjEigenvalues H j := by
    have hz : (∑ i : Fin H.order, adjEigenvalues H i) ^ 2 = 0 := by
      rw [sum_adjEigenvalues_eq_zero H, zero_pow (by omega)]
    rw [← hz, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsplit1 : ∀ i : Fin H.order,
      ∑ j : Fin H.order, |adjEigenvalues H i * adjEigenvalues H j| =
        adjEigenvalues H i ^ 2 +
          ∑ j ∈ Finset.univ.erase i, |adjEigenvalues H i * adjEigenvalues H j| := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), abs_mul, ← sq, sq_abs]
  have hsplit2 : ∀ i : Fin H.order,
      ∑ j : Fin H.order, adjEigenvalues H i * adjEigenvalues H j =
        adjEigenvalues H i ^ 2 +
          ∑ j ∈ Finset.univ.erase i, adjEigenvalues H i * adjEigenvalues H j := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sq]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit1 i, Finset.sum_add_distrib] at h1
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit2 i, Finset.sum_add_distrib] at h2
  have hsum_add : (∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
        |adjEigenvalues H i * adjEigenvalues H j|) +
      (∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
        adjEigenvalues H i * adjEigenvalues H j) =
      ∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
        (|adjEigenvalues H i * adjEigenvalues H j| +
          adjEigenvalues H i * adjEigenvalues H j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm
  linarith

/-- Square-energy second-moment lower bound: for every hypergraph `H`,
`2 * ∑ i, adjEigenvalues H i ^ 2 ≤ energy H ^ 2`. -/
theorem two_mul_sum_adjEigenvalues_sq_le_energy_sq (H : Hypergraph V) :
    2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤ energy H ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
      (|adjEigenvalues H i * adjEigenvalues H j| +
        adjEigenvalues H i * adjEigenvalues H j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      by linarith [neg_abs_le (adjEigenvalues H i * adjEigenvalues H j)]
  linarith [energy_sq_sub_two_mul_sum_sq H]

private lemma bipartite_of_rank_two_pq {H : Hypergraph V} (hV : V(H).Finite)
    (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) {c : ℝ} (hc_pos : 0 < c) (p q : V(H) → ℝ)
    (hadj : ∀ x y : V(H), adjMatrix H x y = c * (p x * q y + q x * p y)) :
    IsAtMostOneCompleteBipartite H := by
  have hpq_zero : ∀ x : V(H), p x * q x = 0 := fun x ↦ by
    have hdiag := adjMatrix_apply_self H x
    rw [hadj x x] at hdiag
    nlinarith
  let A : Set V := {x : V | ∃ hx : x ∈ V(H), p ⟨x, hx⟩ ≠ 0}
  let B : Set V := {y : V | ∃ hy : y ∈ V(H), q ⟨y, hy⟩ ≠ 0}
  have hAV : A ⊆ V(H) := fun _ ⟨hx, _⟩ ↦ hx
  have hBV : B ⊆ V(H) := fun _ ⟨hy, _⟩ ↦ hy
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x ⟨hx, hp⟩ ⟨_, hq⟩ ↦
    mul_ne_zero hp hq (hpq_zero ⟨x, hx⟩)
  have hadj_zero_of_same : ∀ x y : V(H),
      (((x : V) ∈ A ∧ (y : V) ∈ A) ∨ ((x : V) ∈ B ∧ (y : V) ∈ B) ∨
        ((x : V) ∉ A ∧ (x : V) ∉ B)) → adjMatrix H x y = 0 := by
    intro x y hcase
    rw [hadj x y]
    rcases hcase with ⟨⟨_, hpx⟩, ⟨_, hpy⟩⟩ | ⟨⟨_, hqx⟩, ⟨_, hqy⟩⟩ | ⟨hxA, hxB⟩
    · have hqx : q x = 0 := (mul_eq_zero.mp (hpq_zero x)).resolve_left hpx
      have hqy : q y = 0 := (mul_eq_zero.mp (hpq_zero y)).resolve_left hpy
      simp [hqx, hqy]
    · have hpx : p x = 0 := (mul_eq_zero.mp (hpq_zero x)).resolve_right hqx
      have hpy : p y = 0 := (mul_eq_zero.mp (hpq_zero y)).resolve_right hqy
      simp [hpx, hpy]
    · have hpx : p x = 0 := by_contra fun h ↦ hxA ⟨x.2, h⟩
      have hqx : q x = 0 := by_contra fun h ↦ hxB ⟨x.2, h⟩
      simp [hpx, hqx]
  have hsetDeg_zero : ∀ u v : V, u ∈ V(H) → v ∈ V(H) → u ≠ v →
      ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∉ A ∧ u ∉ B)) → setDegree H {u, v} = 0 := by
    intro u v hu hv huv hcase
    have h0 := hadj_zero_of_same ⟨u, hu⟩ ⟨v, hv⟩ hcase
    rw [adjMatrix_apply_of_ne H (fun h ↦ huv (congrArg Subtype.val h))] at h0
    exact_mod_cast h0
  have hnot_superset : ∀ {e : Set V}, e ∈ E(H) → ∀ {u v : V}, u ∈ e → v ∈ e → u ≠ v →
      ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∉ A ∧ u ∉ B)) := by
    intro e he u v hue hve huv hcase
    have huV := H.mem_vertexSet_of_mem_edgeSet he hue
    have hvV := H.mem_vertexSet_of_mem_edgeSet he hve
    have hd_pos : 0 < setDegree H {u, v} :=
      (Set.ncard_pos (finite_edges_superset hV {u, v})).mpr
        ⟨e, he, Set.insert_subset hue (Set.singleton_subset_iff.mpr hve)⟩
    have hd0 := hsetDeg_zero u v huV hvV huv hcase
    omega
  have hedge_form : ∀ e ∈ E(H), ∃ a ∈ A, ∃ b ∈ B, e = {a, b} := by
    intro e he
    have he_fin : e.Finite := H.finite_of_mem_edgeSet hV he
    have he2 : 1 < e.ncard := by have := hE e he; omega
    obtain ⟨u, v, hue, hve, huv⟩ := (Set.one_lt_ncard_iff he_fin).mp he2
    have hu_in : u ∈ A ∪ B := by_contra fun hnot ↦
      hnot_superset he hue hve huv (Or.inr (Or.inr ⟨fun h ↦ hnot (Set.mem_union_left _ h),
        fun h ↦ hnot (Set.mem_union_right _ h)⟩))
    have hv_in : v ∈ A ∪ B := by_contra fun hnot ↦
      hnot_superset he hve hue huv.symm (Or.inr (Or.inr ⟨fun h ↦ hnot (Set.mem_union_left _ h),
        fun h ↦ hnot (Set.mem_union_right _ h)⟩))
    have hall_AB : ∀ w ∈ e, w ∈ A ∪ B := fun w hwe ↦ by
      by_cases hwu : w = u
      · exact hwu ▸ hu_in
      · exact by_contra fun hnot ↦ hnot_superset he hwe hue hwu
          (Or.inr (Or.inr ⟨fun h ↦ hnot (Set.mem_union_left _ h),
            fun h ↦ hnot (Set.mem_union_right _ h)⟩))
    rcases hu_in with huA | huB <;> rcases hv_in with hvA | hvB
    · exact False.elim (hnot_superset he hue hve huv (Or.inl ⟨huA, hvA⟩))
    · refine ⟨u, huA, v, hvB, Set.Subset.antisymm (fun w hwe ↦ ?_)
        (Set.insert_subset hue (Set.singleton_subset_iff.mpr hve))⟩
      rcases hall_AB w hwe with hwA | hwB
      · by_cases hwu : w = u
        · exact hwu ▸ Set.mem_insert u {v}
        · exact False.elim (hnot_superset he hwe hue hwu (Or.inl ⟨hwA, huA⟩))
      · by_cases hwv : w = v
        · exact Set.mem_insert_of_mem u (Set.mem_singleton_iff.mpr hwv)
        · exact False.elim (hnot_superset he hwe hve hwv (Or.inr (Or.inl ⟨hwB, hvB⟩)))
    · refine ⟨v, hvA, u, huB, Set.Subset.antisymm (fun w hwe ↦ ?_)
        (Set.insert_subset hve (Set.singleton_subset_iff.mpr hue))⟩
      rcases hall_AB w hwe with hwA | hwB
      · by_cases hwv : w = v
        · exact hwv ▸ Set.mem_insert v {u}
        · exact False.elim (hnot_superset he hwe hve hwv (Or.inl ⟨hwA, hvA⟩))
      · by_cases hwu : w = u
        · exact Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr hwu)
        · exact False.elim (hnot_superset he hwe hue hwu (Or.inr (Or.inl ⟨hwB, huB⟩)))
    · exact False.elim (hnot_superset he hue hve huv (Or.inr (Or.inl ⟨huB, hvB⟩)))
  rcases A.eq_empty_or_nonempty with hAemp | ⟨a₀, ha₀⟩
  · refine isAtMostOneCompleteBipartite_of_edgeSet_eq_empty
      (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
    obtain ⟨a, ha, -, -, -⟩ := hedge_form e he
    exact Set.notMem_empty a (hAemp ▸ ha)
  · rcases B.eq_empty_or_nonempty with hBemp | ⟨b₀, hb₀⟩
    · refine isAtMostOneCompleteBipartite_of_edgeSet_eq_empty
        (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
      obtain ⟨-, -, b, hb, -⟩ := hedge_form e he
      exact Set.notMem_empty b (hBemp ▸ hb)
    · refine ⟨A, B, hAV, hBV, hdisj, Set.Subset.antisymm hedge_form ?_⟩
      rintro _ ⟨a, ⟨haV, hpa⟩, b, ⟨hbV, hqb⟩, rfl⟩
      let a' : V(H) := ⟨a, haV⟩
      let b' : V(H) := ⟨b, hbV⟩
      let a₀' : V(H) := ⟨a₀, hAV ha₀⟩
      let b₀' : V(H) := ⟨b₀, hBV hb₀⟩
      obtain ⟨_, hpa₀⟩ := ha₀
      obtain ⟨_, hqb₀⟩ := hb₀
      have hqa : q a' = 0 := (mul_eq_zero.mp (hpq_zero a')).resolve_left hpa
      have hpb : p b' = 0 := (mul_eq_zero.mp (hpq_zero b')).resolve_right hqb
      have hqa₀ : q a₀' = 0 := (mul_eq_zero.mp (hpq_zero a₀')).resolve_left hpa₀
      have hpb₀ : p b₀' = 0 := (mul_eq_zero.mp (hpq_zero b₀')).resolve_right hqb₀
      have hentry : ∀ (x y : V(H)), q x = 0 → p y = 0 →
          0 ≤ c * (p x * q y) := fun x y hqx hpy ↦ by
        have hnn := adjMatrix_apply_nonneg H x y
        rw [hadj x y, hqx, hpy, zero_mul, add_zero] at hnn
        exact hnn
      have h1 : 0 < p a₀' * q b₀' := by
        have hnn : 0 ≤ p a₀' * q b₀' := by nlinarith [hentry a₀' b₀' hqa₀ hpb₀, hc_pos]
        exact lt_of_le_of_ne hnn (mul_ne_zero hpa₀ hqb₀).symm
      have h2 : 0 < p a' * q b₀' := by
        have hnn : 0 ≤ p a' * q b₀' := by nlinarith [hentry a' b₀' hqa hpb₀, hc_pos]
        exact lt_of_le_of_ne hnn (mul_ne_zero hpa hqb₀).symm
      have h3 : 0 < p a₀' * q b' := by
        have hnn : 0 ≤ p a₀' * q b' := by nlinarith [hentry a₀' b' hqa₀ hpb, hc_pos]
        exact lt_of_le_of_ne hnn (mul_ne_zero hpa₀ hqb).symm
      have hprod_pos : 0 < (p a' * q b₀') * (p a₀' * q b') := mul_pos h2 h3
      have hsq_pos : 0 < (p a₀' * q b₀') * (p a' * q b') := by
        linarith [show (p a' * q b₀') * (p a₀' * q b') = (p a₀' * q b₀') * (p a' * q b') by ring]
      have hpq_pos : 0 < p a' * q b' := by nlinarith [h1, hsq_pos]
      have hab_val : a ≠ b := fun h ↦
        Set.disjoint_left.mp hdisj ⟨haV, hpa⟩ (h.symm ▸ ⟨hbV, hqb⟩)
      have hab_ne : a' ≠ b' := fun h ↦ hab_val (congrArg Subtype.val h)
      have hadj_pos : 0 < adjMatrix H a' b' := by
        rw [hadj a' b', hqa, hpb, zero_mul, add_zero]
        exact mul_pos hc_pos hpq_pos
      rw [adjMatrix_apply_of_ne H hab_ne] at hadj_pos
      have hdeg_pos : 0 < setDegree H {a, b} := by exact_mod_cast hadj_pos
      obtain ⟨e, he, hsub⟩ :=
        (Set.ncard_pos (finite_edges_superset hV {a, b})).mp (setDegree_def H {a, b} ▸ hdeg_pos)
      obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hedge_form e he
      have ha1b1 : a₁ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj ha₁ (h ▸ hb₁)
      have heq : ({a, b} : Set V) = {a₁, b₁} :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair ha1b1, Set.ncard_pair hab_val])
          ((Set.finite_singleton b₁).insert a₁)
      rwa [heq]

private lemma bipartite_of_eigenvalues_mul_nonpos {H : Hypergraph V} (hV : V(H).Finite)
    (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hmul : ∀ i j : Fin H.order, i ≠ j → adjEigenvalues H i * adjEigenvalues H j ≤ 0) :
    IsAtMostOneCompleteBipartite H := by
  classical
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · exact isAtMostOneCompleteBipartite_of_edgeSet_eq_empty hemp
  · let _ : Fintype V(H) := hV.fintype
    have henergy_pos : 0 < energy H := by
      refine lt_of_le_of_ne (energy_nonneg H) fun h0 ↦ ?_
      exact Set.nonempty_iff_ne_empty.mp ⟨e₀, he₀⟩
        ((energy_eq_zero_iff_edgeSet_eq_empty hV hE).mp h0.symm)
    let ev := (isHermitian_adjMatrix H).eigenvalues
    let U : Matrix V(H) V(H) ℝ := (isHermitian_adjMatrix H).eigenvectorUnitary
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
    let idxEquiv : V(H) ≃ Fin H.order := e.symm.trans (finCongr (card_vertexSet_eq_order hV))
    have hev_eq : ∀ k : V(H), ev k = adjEigenvalues H (idxEquiv k) := fun k ↦ by
      rw [adjEigenvalues_eq_eigenvalues₀ H]
      have hcast : finCongr (card_vertexSet_eq_order (Set.toFinite V(H))).symm (idxEquiv k) =
          e.symm k := by
        ext; simp [idxEquiv]
      rw [hcast]
      rfl
    have hmul_V : ∀ k₁ k₂ : V(H), k₁ ≠ k₂ → ev k₁ * ev k₂ ≤ 0 := fun k₁ k₂ hne ↦ by
      rw [hev_eq k₁, hev_eq k₂]
      exact hmul _ _ (fun h ↦ hne (idxEquiv.injective h))
    have hsum_ev : ∑ k : V(H), ev k = 0 := by
      have h := sum_adjEigenvalues_eq H fun t ↦ t
      rw [sum_adjEigenvalues_eq_zero H] at h
      exact h.symm
    have hsum_abs_ev : ∑ k : V(H), |ev k| = energy H := by
      rw [energy_def]
      exact (sum_adjEigenvalues_eq H abs).symm
    obtain ⟨k_pos, hk_pos⟩ : ∃ k : V(H), 0 < ev k := by
      by_contra hno; push Not at hno
      have hall0 : ∀ k : V(H), ev k = 0 := fun k ↦ by
        by_contra hnz
        have hlt : ev k < 0 := lt_of_le_of_ne (hno k) hnz
        have hle := Finset.sum_lt_sum (f := ev) (g := fun _ ↦ (0 : ℝ))
          (fun x _ ↦ hno x) ⟨k, Finset.mem_univ k, hlt⟩
        rw [Finset.sum_const_zero] at hle
        linarith
      simp [hall0] at hsum_abs_ev
      linarith
    obtain ⟨k_neg, hk_neg⟩ : ∃ k : V(H), ev k < 0 := by
      by_contra hno; push Not at hno
      have hgt : 0 < ∑ x : V(H), ev x :=
        Finset.sum_pos' (fun x _ ↦ hno x) ⟨k_pos, Finset.mem_univ k_pos, hk_pos⟩
      linarith
    have hk_ne : k_pos ≠ k_neg := fun h ↦ by subst h; linarith
    have hother_zero : ∀ k : V(H), k ≠ k_pos → k ≠ k_neg → ev k = 0 := fun k h1 h2 ↦ by
      have hp := hmul_V k k_pos h1
      have hn := hmul_V k k_neg h2
      nlinarith
    set μ := ev k_pos
    have hneg_eq : ev k_neg = -μ := by
      have h1 := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ k_pos)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k_pos) ev
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k_neg⟩)
      have h3 : ∑ x ∈ (Finset.univ.erase k_pos).erase k_neg, ev x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          exact hother_zero x hx2.1 hx1.1
      linarith
    let u : V(H) → ℝ := fun x ↦ U x k_pos
    let v : V(H) → ℝ := fun x ↦ U x k_neg
    have hadj_pq : ∀ x y : V(H),
        adjMatrix H x y = (μ / 2) * ((u x + v x) * (u y - v y) + (u x - v x) * (u y + v y)) := by
      intro x y
      have hexp := (isHermitian_adjMatrix H).apply_eq_sum_eigenvalues x y
      simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial] at hexp
      rw [hexp]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun k : V(H) ↦ ev k * U x k * U y k) (Finset.mem_univ k_pos)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k_pos)
        (fun k : V(H) ↦ ev k * U x k * U y k)
        (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k_neg⟩)
      have h3 : ∑ k ∈ (Finset.univ.erase k_pos).erase k_neg, ev k * U x k * U y k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk1 := Finset.mem_erase.mp hk
          have hk2 := Finset.mem_erase.mp hk1.2
          simp [hother_zero k hk2.1 hk1.1]
      change ∑ k : V(H), ev k * U x k * U y k =
        (μ / 2) * ((u x + v x) * (u y - v y) + (u x - v x) * (u y + v y))
      rw [← h1, ← h2, h3, add_zero, hneg_eq]
      dsimp only [μ, u, v]
      ring
    exact bipartite_of_rank_two_pq hV hE (half_pos hk_pos) (fun x ↦ u x + v x)
      (fun x ↦ u x - v x) hadj_pq

/-- Exact equality characterization for the square-energy second-moment lower bound:
when `V(H)` is finite and every hyperedge has cardinality at least `2`,
`energy H ^ 2 = 2 * ∑ i, adjEigenvalues H i ^ 2` holds if and only if
`IsAtMostOneCompleteBipartite H`. -/
theorem energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H ^ 2 = 2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ↔
      IsAtMostOneCompleteBipartite H := by
  constructor
  · intro heq
    have hid := energy_sq_sub_two_mul_sum_sq H
    have hzero : ∑ i : Fin H.order, ∑ j ∈ Finset.univ.erase i,
        (|adjEigenvalues H i * adjEigenvalues H j| +
          adjEigenvalues H i * adjEigenvalues H j) = 0 := by linarith
    refine bipartite_of_eigenvalues_mul_nonpos hV hE fun i j hij ↦ ?_
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦
        by linarith [neg_abs_le (adjEigenvalues H a * adjEigenvalues H b)]).mp
      hzero i (Finset.mem_univ i)
    have hpair := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      by linarith [neg_abs_le (adjEigenvalues H i * adjEigenvalues H b)]).mp
      hrow j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    linarith [le_abs_self (adjEigenvalues H i * adjEigenvalues H j)]
  · rintro ⟨A, B, hAV, hBV, hdisj, hE_eq⟩
    rw [energy_of_bipartite_edges hV hAV hBV hdisj hE_eq,
      sum_adjEigenvalues_sq_of_bipartite_edges hV hAV hBV hdisj hE_eq, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring

end SquareEnergyLowerBound

/-! ### 4. First Energy Lower Bound (Average Degree) & Disconnected Equality Witness -/

section FirstEnergyLowerBound

variable {V : Type*}

/-- First energy lower bound in terms of order, co-rank, and average degree:
for any hypergraph `H` with finite `V(H)`,
`√(2 n (s - 1) d(H)) ≤ energy H`. -/
theorem sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_le_energy {H : Hypergraph V}
    (hV : V(H).Finite) :
    Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) ≤ energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := mul_le_mul_of_nonneg_left
    (order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq hV) (by norm_num : (0 : ℝ) ≤ 2)
  linarith [two_mul_sum_adjEigenvalues_sq_le_energy_sq H]

/-- Exact equality characterization for the average-degree energy lower bound:
when `V(H)` is finite and every hyperedge has cardinality at least `2`,
`energy H = √(2 n (s - 1) d(H))` holds if and only if `IsAtMostOneCompleteBipartite H`. -/
theorem energy_eq_sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_iff {H : Hypergraph V}
    (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) ↔
      IsAtMostOneCompleteBipartite H := by
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · exact isAtMostOneCompleteBipartite_of_edgeSet_eq_empty hemp
    · have hs2 : 2 ≤ coRank H := le_coRank_of_forall ⟨e₀, he₀⟩ hE
      have hrad_nn : 0 ≤ 2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H := by
        have hs_real : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs2
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (avgDegree_nonneg H)
      have hsq : energy H ^ 2 = 2 * ((H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) := by
        have h := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt hrad_nn] at h
        linarith
      have hlo1 := order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq hV
      have hlo2 := two_mul_sum_adjEigenvalues_sq_le_energy_sq H
      exact (energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff hV hE).mp (by linarith)
  · rintro ⟨A, B, hAV, hBV, hdisj, hE_eq⟩
    have hb : IsAtMostOneCompleteBipartite H := ⟨A, B, hAV, hBV, hdisj, hE_eq⟩
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · have he0 : energy H = 0 := (energy_eq_zero_iff_edgeSet_eq_empty hV hE).mpr hemp
      have hs0 : coRank H = 0 := coRank_eq_zero_of_edgeSet_eq_empty hemp
      have hrad_nonpos : 2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H ≤ 0 := by
        rw [hs0, Nat.cast_zero, zero_sub, mul_neg, mul_one, neg_mul, neg_nonpos]
        exact mul_nonneg (by positivity) (avgDegree_nonneg H)
      rw [he0, Real.sqrt_eq_zero_of_nonpos hrad_nonpos]
    · have hu2 : H.IsUniform 2 := hb.isUniform_two
      have hs2 : coRank H = 2 := IsUniform.coRank_eq hu2 ⟨e₀, he₀⟩
      obtain ⟨v₀, hv₀⟩ := (hu2.hasNonemptyEdges (by omega)) e₀ he₀
      have hVne : V(H).Nonempty := ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀⟩
      have hhand : (H.order : ℝ) * avgDegree H = 2 * (H.size : ℝ) := by
        rw [order_mul_avgDegree hV hVne]
        exact_mod_cast hu2.sum_degree_eq_mul_size hV
      have hsize : H.size = A.ncard * B.ncard := by
        rw [size_def, ← Set.ncard_prod]
        refine (Set.ncard_congr (fun p _ ↦ ({p.1, p.2} : Set V))
          (fun p hp ↦ by rw [hE_eq]; exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩)
          (fun p₁ p₂ hp₁ hp₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
        · have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Set V) := heq ▸ Set.mem_insert p₁.1 {p₁.2}
          have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Set V) := heq ▸ Set.mem_insert_of_mem p₁.1 rfl
          rcases Set.mem_insert_iff.mp h1 with h11 | h12
          · rcases Set.mem_insert_iff.mp h2 with h21 | h22
            · exact False.elim (Set.disjoint_left.mp hdisj hp₁.1 (h11.symm ▸ h21.symm ▸ hp₁.2))
            · rw [Set.mem_singleton_iff] at h22; exact Prod.ext h11 h22
          · rw [Set.mem_singleton_iff] at h12
            exact False.elim (Set.disjoint_left.mp hdisj hp₁.1 (h12 ▸ hp₂.2))
        · rw [hE_eq] at he; obtain ⟨a, ha, b, hb, rfl⟩ := he
          exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      rw [hsize] at hhand
      rw [energy_of_bipartite_edges hV hAV hBV hdisj hE_eq, hs2]
      have hrad : 2 * (H.order : ℝ) * (((2 : ℕ) : ℝ) - 1) * avgDegree H =
          (2 * Real.sqrt ((A.ncard : ℝ) * (B.ncard : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast at hhand ⊢
        linarith
      rw [hrad, Real.sqrt_sq (by positivity)]

/-- Concrete `3`-vertex hypergraph on `Fin 3` with `V = Set.univ` and single edge `{0, 1}` (leaving
vertex `2` isolated). -/
def edgePlusIsolatedThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma edgePlusIsolatedThree_def :
    edgePlusIsolatedThree = ⟨Set.univ, {{0, 1}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem edgePlusIsolatedThree_vertexSet : V(edgePlusIsolatedThree) = Set.univ := rfl

@[simp]
theorem edgePlusIsolatedThree_edgeSet : E(edgePlusIsolatedThree) = {{0, 1}} := rfl

/-- `edgePlusIsolatedThree` has `2` connected components (`{0, 1}` and isolated vertex `{2}`), yet
attains exact equality in the first energy lower bound (`E(H) = 2 = √(2 · 3 · 1 · (2/3))`). -/
theorem edgePlusIsolatedThree_equality_and_componentCount :
    IsAtMostOneCompleteBipartite edgePlusIsolatedThree ∧
      edgePlusIsolatedThree.IsIsolated 2 ∧
      edgePlusIsolatedThree.componentCount = 2 ∧
      energy edgePlusIsolatedThree = 2 ∧
      energy edgePlusIsolatedThree =
        Real.sqrt (2 * (edgePlusIsolatedThree.order : ℝ) *
          ((coRank edgePlusIsolatedThree : ℝ) - 1) * avgDegree edgePlusIsolatedThree) := by
  have hbip_edges : E(edgePlusIsolatedThree) =
      {e | ∃ a ∈ ({0} : Set (Fin 3)), ∃ b ∈ ({1} : Set (Fin 3)), e = {a, b}} := by
    ext e; simp
  have hdisj : Disjoint ({0} : Set (Fin 3)) {1} := by simp
  have hbip : IsAtMostOneCompleteBipartite edgePlusIsolatedThree :=
    ⟨{0}, {1}, Set.subset_univ _, Set.subset_univ _, hdisj, hbip_edges⟩
  have hiso2 : edgePlusIsolatedThree.IsIsolated 2 :=
    isIsolated_of_notMem_union_bipartite hbip_edges (by simp)
  have hspan : edgePlusIsolatedThree = edgePlusIsolatedThree.spanningSub {{0, 1}} := by
    ext <;> simp
  have hcomp : edgePlusIsolatedThree.componentCount = 2 := by
    have h1 := edgePlusIsolatedThree.componentCount_spanningSub_singleton (Set.toFinite _)
      (by simp : ({0, 1} : Set (Fin 3)) ∈ E(edgePlusIsolatedThree)) ⟨0, by simp⟩
    rw [← hspan, show edgePlusIsolatedThree.order = 3 by simp [order_def],
      Set.ncard_pair (by decide)] at h1
    exact h1
  have henergy : energy edgePlusIsolatedThree = 2 := by
    rw [energy_of_bipartite_edges (Set.toFinite _) (Set.subset_univ _) (Set.subset_univ _)
      hdisj hbip_edges, Set.ncard_singleton, Set.ncard_singleton]
    norm_num
  have hE2 : ∀ e ∈ E(edgePlusIsolatedThree), 2 ≤ e.ncard := fun e he ↦ by
    rw [edgePlusIsolatedThree_edgeSet, Set.mem_singleton_iff] at he
    rw [he, Set.ncard_pair (by decide)]
  exact ⟨hbip, hiso2, hcomp, henergy,
    (energy_eq_sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_iff
      (Set.toFinite _) hE2).mpr hbip⟩

end FirstEnergyLowerBound

end Hypergraph

end Papers.arxiv_2106_07042
