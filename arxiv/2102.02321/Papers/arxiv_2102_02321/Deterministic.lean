module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2102_02321.Defs

import Papers.arxiv_2102_02321.Components
import Papers.arxiv_2102_02321.CycleSurgery

/-!
# Deterministic Hamiltonicity Construction in Hypergrid Perturbations

This module formalizes the deterministic assembly of a Hamiltonian cycle in `H ⊔ rggGraph d n r X`
when `r ≥ 2 √d / m` and the vertex configuration `X : Fin n → [0, 1]^d` has sufficiently few
sparse cells, sufficiently few connected components in the dense-cell friend graph, and
sufficiently few `{u, v}`-unlinked cells for every vertex pair `(u, v)`.

Concretely, the construction proceeds in four stages:
1. **Component-bridging spanning tree**: iteratively adds `H`-bridges between distinct connected
   components of the dense-cell friend graph while avoiding already used cells and sole-remaining
   component cells, producing a spanning tree on the dense-cell components with pairwise disjoint
   bridge cells.
2. **Sparse-cell internal paths**: orders the vertices inside each nonempty sparse cell into a
   simple `rggGraph`-path (a single vertex for singleton cells, or a clique path when at least two
   vertices are present).
3. **Absorber host cells**: assigns to each nonempty sparse cell a distinct unused dense host cell
   that is `{u, v}`-linked in `H` to the endpoints of its internal path.
4. **Component cycles, tree merging, and absorber splicing**: builds a spanning cycle in each
   dense-cell component preserving all prescribed bridge and host edges, merges those cycles along
   the bridge tree into a single cycle covering all dense cells, and splices in the absorber paths
   for all nonempty sparse cells to obtain a Hamiltonian cycle of `H ⊔ rggGraph d n r X`.

## Main declarations

- `Papers.arxiv_2102_02321.isHamiltonian_of_deterministic_bounds`:
  deterministic sufficient condition for `(H ⊔ rggGraph d n r X).IsHamiltonian` in terms of
  `sparseCellCount`, the number of connected components of the dense-cell friend graph, and an
  upper bound `U` on `{u, v}`-unlinked cell counts.
- `Papers.arxiv_2102_02321.isHamiltonian_of_sparse_and_unlinked_bounds`:
  deterministic sufficient condition eliminating the dense-cell component count via
  `card_connectedComponents_le`.

## Source correspondence

- `main.tex` (arXiv:2102.02321), `` and
  `` (deterministic construction in Steps 1–4): formalized in
  `isHamiltonian_of_deterministic_bounds` and `isHamiltonian_of_sparse_and_unlinked_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02321

/-! ### 1. Disjointness of Cell Vertex Sets and Unforbidden Linked Cell Selection -/

section CellHelpers

private lemma disjoint_cellVerts_of_ne {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : Fin d → Fin m} (hne : c₁ ≠ c₂) :
    Disjoint (cellVerts d m n X c₁) (cellVerts d m n X c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_cellVerts_iff] at hw₁ hw₂
  exact Set.disjoint_left.mp (pairwise_disjoint_cellSet d m hne) hw₁ hw₂

private lemma cell_eq_of_mem_cellVerts {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : Fin d → Fin m} {w : Fin n}
    (hw₁ : w ∈ cellVerts d m n X c₁) (hw₂ : w ∈ cellVerts d m n X c₂) :
    c₁ = c₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_cellVerts_of_ne X hne) hw₁ hw₂

private lemma cell_eq_of_sym2_eq {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {c₁ c₂ : Fin d → Fin m} {a₁ b₁ a₂ b₂ : Fin n}
    (ha₁ : a₁ ∈ cellVerts d m n X c₁)
    (ha₂ : a₂ ∈ cellVerts d m n X c₂) (hb₂ : b₂ ∈ cellVerts d m n X c₂)
    (heq : s(a₁, b₁) = s(a₂, b₂)) :
    c₁ = c₂ := by
  have hmem : a₁ ∈ s(a₂, b₂) := heq ▸ Sym2.mem_mk_left a₁ b₁
  rw [Sym2.mem_iff] at hmem
  rcases hmem with rfl | rfl
  · exact cell_eq_of_mem_cellVerts X ha₁ ha₂
  · exact cell_eq_of_mem_cellVerts X ha₁ hb₂

private lemma exists_unforbidden_linked_cell {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (bad : Finset (Fin d → Fin m)) (u v : Fin n)
    (hcard : (bad.card : ℝ) + U < (m : ℝ) ^ d) :
    ∃ c : Fin d → Fin m, c ∉ bad ∧ IsLinkedCell H X u v c := by
  classical
  let unl : Finset (Fin d → Fin m) :=
    Finset.univ.filter (fun c : Fin d → Fin m ↦ ¬ IsLinkedCell H X u v c)
  have hunl_set : (unl : Set (Fin d → Fin m)) =
      {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} := by
    ext c; simp [unl]
  have hunl_le : (unl.card : ℝ) ≤ U := by
    rw [← Set.ncard_coe_finset unl, hunl_set]
    exact hunlinked u v
  have hlt_real : ((bad ∪ unl).card : ℝ) < ((Finset.univ : Finset (Fin d → Fin m)).card : ℝ) := by
    have hunion : ((bad ∪ unl).card : ℝ) ≤ (bad.card : ℝ) + (unl.card : ℝ) := by
      exact_mod_cast Finset.card_union_le bad unl
    have huniv : ((Finset.univ : Finset (Fin d → Fin m)).card : ℝ) = (m : ℝ) ^ d := by
      simp [Fintype.card_fin]
    linarith
  have hlt_nat : (bad ∪ unl).card < (Finset.univ : Finset (Fin d → Fin m)).card := by
    exact_mod_cast hlt_real
  have hsdiff_ne : (Finset.univ \ (bad ∪ unl)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact absurd (Finset.card_le_card hemp) (by omega)
  obtain ⟨c, hc⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hc
  refine ⟨c, hc.2.1, ?_⟩
  by_contra hnl
  exact hc.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnl⟩)

end CellHelpers

/-! ### 2. Acyclic Edge Addition and Component Merging -/

section AcyclicStep

private lemma isAcyclic_and_card_sup_edge {K : Type*} [Finite K] {A : _root_.SimpleGraph K}
    (hacyc : A.IsAcyclic) {k₁ k₂ : K} (hnr : ¬ A.Reachable k₁ k₂) :
    (A ⊔ _root_.SimpleGraph.edge k₁ k₂).IsAcyclic ∧
      (A ⊔ _root_.SimpleGraph.edge k₁ k₂).edgeSet.ncard = A.edgeSet.ncard + 1 ∧
      Nat.card (A ⊔ _root_.SimpleGraph.edge k₁ k₂).ConnectedComponent + 1 =
        Nat.card A.ConnectedComponent := by
  have hacyc' : (A ⊔ _root_.SimpleGraph.edge k₁ k₂).IsAcyclic :=
    hacyc.sup_edge_of_not_reachable hnr
  have hne : k₁ ≠ k₂ := fun h ↦ hnr (h ▸ _root_.SimpleGraph.Reachable.rfl)
  have hnadj : ¬ A.Adj k₁ k₂ := fun h ↦ hnr h.reachable
  have hedge_eq : (A ⊔ _root_.SimpleGraph.edge k₁ k₂).edgeSet = insert s(k₁, k₂) A.edgeSet := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    simp only [Set.mem_insert_iff, _root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.sup_adj,
      _root_.SimpleGraph.edge_adj, Sym2.eq_iff]
    constructor
    · rintro (hab | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩)
      · exact Or.inr hab
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hab)
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
      · exact Or.inl hab
  have hnot_mem : s(k₁, k₂) ∉ A.edgeSet := by rw [_root_.SimpleGraph.mem_edgeSet]; exact hnadj
  have hncard : (A ⊔ _root_.SimpleGraph.edge k₁ k₂).edgeSet.ncard = A.edgeSet.ncard + 1 := by
    rw [hedge_eq, Set.ncard_insert_of_notMem hnot_mem]
  have hsum1 := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hsum2 := hacyc'.ncard_edgeSet_add_card_connectedComponent
  exact ⟨hacyc', hncard, by omega⟩

end AcyclicStep

/-! ### 3. Spanning Tree and Bridge Edges Between Dense Components -/

section Step1BridgeTree

private abbrev denseFriendGraph (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    _root_.SimpleGraph {c : Fin d → Fin m // IsDenseCell d m n X c} :=
  (friendGraph d m).induce {c : Fin d → Fin m | IsDenseCell d m n X c}

private abbrev DenseComp (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Type :=
  (denseFriendGraph d m n X).ConnectedComponent

private noncomputable def cellsOf {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (β : A.ConnectedComponent) :
    Finset (Fin d → Fin m) := by
  classical
  exact Finset.univ.filter fun c : Fin d → Fin m ↦
    ∃ hc : IsDenseCell d m n X c,
      A.connectedComponentMk ((denseFriendGraph d m n X).connectedComponentMk ⟨c, hc⟩) = β

private lemma mem_cellsOf_iff {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (β : A.ConnectedComponent)
    (c : Fin d → Fin m) :
    c ∈ cellsOf X A β ↔
      ∃ hc : IsDenseCell d m n X c,
        A.connectedComponentMk
          ((denseFriendGraph d m n X).connectedComponentMk ⟨c, hc⟩) = β := by
  classical
  simp [cellsOf]

private lemma disjoint_cellsOf_of_ne {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) {β₁ β₂ : A.ConnectedComponent} (hne : β₁ ≠ β₂) :
    Disjoint (cellsOf X A β₁) (cellsOf X A β₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_cellsOf_iff] at hc₁ hc₂
  obtain ⟨_, rfl⟩ := hc₁
  obtain ⟨_, h2⟩ := hc₂
  exact hne h2

private noncomputable def fStar {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m)) :
    Finset (Fin d → Fin m) := by
  classical
  exact (Finset.univ \ F).filter fun c : Fin d → Fin m ↦
    ∃ hc : IsDenseCell d m n X c,
      (cellsOf X A (A.connectedComponentMk
        ((denseFriendGraph d m n X).connectedComponentMk ⟨c, hc⟩)) \ F).card = 1

private lemma mem_fStar_iff {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m))
    (c : Fin d → Fin m) :
    c ∈ fStar X A F ↔
      c ∉ F ∧ ∃ hc : IsDenseCell d m n X c,
        (cellsOf X A (A.connectedComponentMk
          ((denseFriendGraph d m n X).connectedComponentMk ⟨c, hc⟩)) \ F).card = 1 := by
  classical
  simp [fStar]

private lemma card_fStar_le {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m)) :
    (fStar X A F).card ≤ Nat.card A.ConnectedComponent := by
  classical
  by_cases hne : (fStar X A F).Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    rw [mem_fStar_iff] at hc₀
    obtain ⟨hc₀_d, -⟩ := hc₀.2
    let Γ := denseFriendGraph d m n X
    let β₀ : A.ConnectedComponent := A.connectedComponentMk (Γ.connectedComponentMk ⟨c₀, hc₀_d⟩)
    let _ : Fintype A.ConnectedComponent := Fintype.ofFinite A.ConnectedComponent
    let φ : (Fin d → Fin m) → A.ConnectedComponent := fun c ↦
      if hc : IsDenseCell d m n X c then
        A.connectedComponentMk (Γ.connectedComponentMk ⟨c, hc⟩)
      else β₀
    have hinj : Set.InjOn φ (fStar X A F : Set (Fin d → Fin m)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, mem_fStar_iff] at ha hb
      obtain ⟨haF, hca, ha1⟩ := ha
      obtain ⟨hbF, hcb, -⟩ := hb
      simp only [φ, hca, hcb, ↓reduceDIte] at hab
      let β_a := A.connectedComponentMk (Γ.connectedComponentMk ⟨a, hca⟩)
      have ha_mem : a ∈ cellsOf X A β_a \ F :=
        Finset.mem_sdiff.mpr ⟨(mem_cellsOf_iff X A β_a a).mpr ⟨hca, rfl⟩, haF⟩
      have hb_mem : b ∈ cellsOf X A β_a \ F :=
        Finset.mem_sdiff.mpr ⟨(mem_cellsOf_iff X A β_a b).mpr ⟨hcb, hab.symm⟩, hbF⟩
      exact Finset.card_le_one.mp ha1.le a ha_mem b hb_mem
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma exists_min_comp_and_bridge_target {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget : 2 * sparseCellCount d m n X + 3 * (Nat.card (DenseComp d m n X) : ℝ) + U <
      ((m : ℝ) ^ d) / 2)
    (sparse : Finset (Fin d → Fin m))
    (hsparse : ∀ c : Fin d → Fin m, c ∈ sparse ↔ IsSparseCell d m n X c)
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m))
    (hacyc : A.IsAcyclic) (hsp_sub : sparse ⊆ F)
    (hF_card : F.card = sparse.card + 2 * A.edgeSet.ncard)
    (hrem_pos : ∀ β : A.ConnectedComponent, 1 ≤ (cellsOf X A β \ F).card)
    (hcomp_ge : 2 ≤ Nat.card A.ConnectedComponent) :
    ∃ (c₁ c₂ : Fin d → Fin m) (u v x y : Fin n)
      (hc₁ : IsDenseCell d m n X c₁) (hc₂ : IsDenseCell d m n X c₂),
      c₁ ∉ F ∧ c₂ ∉ F ∧ c₁ ≠ c₂ ∧
      ¬ A.Reachable
        ((denseFriendGraph d m n X).connectedComponentMk ⟨c₁, hc₁⟩)
        ((denseFriendGraph d m n X).connectedComponentMk ⟨c₂, hc₂⟩) ∧
      u ∈ cellVerts d m n X c₁ ∧ v ∈ cellVerts d m n X c₁ ∧ u ≠ v ∧
      x ∈ cellVerts d m n X c₂ ∧ y ∈ cellVerts d m n X c₂ ∧ x ≠ y ∧
      H.Adj u x ∧ H.Adj v y ∧
      2 ≤ (cellsOf X A (A.connectedComponentMk
        ((denseFriendGraph d m n X).connectedComponentMk ⟨c₂, hc₂⟩)) \ F).card := by
  classical
  let Γ := denseFriendGraph d m n X
  let _ : Fintype A.ConnectedComponent := Fintype.ofFinite A.ConnectedComponent
  have hfintype_A : 2 ≤ Fintype.card A.ConnectedComponent := by rwa [← Nat.card_eq_fintype_card]
  have hne_univ : (Finset.univ : Finset A.ConnectedComponent).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨β₁, -, hβ₁_min⟩ := Finset.exists_min_image Finset.univ
    (fun β : A.ConnectedComponent ↦ (cellsOf X A β).card) hne_univ
  have hnontriv : Nontrivial A.ConnectedComponent :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨β_other, hβ_other_ne⟩ := exists_ne β₁
  have hβ₁_half : ((cellsOf X A β₁).card : ℝ) ≤ ((m : ℝ) ^ d) / 2 := by
    have hdisj := disjoint_cellsOf_of_ne X A hβ_other_ne.symm
    have hle_other := hβ₁_min β_other (Finset.mem_univ β_other)
    have hunion_le : (cellsOf X A β₁ ∪ cellsOf X A β_other).card ≤ m ^ d :=
      (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_fin])
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    have h2 : (2 : ℝ) * ((cellsOf X A β₁).card : ℝ) ≤ (m : ℝ) ^ d := by
      exact_mod_cast (by omega : 2 * (cellsOf X A β₁).card ≤ m ^ d)
    linarith
  obtain ⟨c₁, hc₁_sdiff⟩ := Finset.card_pos.mp (hrem_pos β₁)
  rw [Finset.mem_sdiff] at hc₁_sdiff
  obtain ⟨hc₁_dense, hk₁_mk⟩ := (mem_cellsOf_iff X A β₁ c₁).mp hc₁_sdiff.1
  let k₁ : DenseComp d m n X := Γ.connectedComponentMk ⟨c₁, hc₁_dense⟩
  have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
  have hcv_gt : 1 < (cellVerts d m n X c₁).card := by
    have := (isDenseCell_iff d m n X c₁).mp hc₁_dense; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcv_gt
  let bad : Finset (Fin d → Fin m) := F ∪ fStar X A F ∪ cellsOf X A β₁
  have hbad_budget : (bad.card : ℝ) + U < (m : ℝ) ^ d := by
    have hedge_sum := hacyc.ncard_edgeSet_add_card_connectedComponent
    have hFStar_card := card_fStar_le X A F
    have hsp_eq : sparse = Finset.univ.filter (fun c ↦ IsSparseCell d m n X c) := by
      ext c; simp [hsparse]
    have hsp_real : (sparse.card : ℝ) = sparseCellCount d m n X := by
      rw [hsp_eq, sparseCellCount_def]
    have h1 : (bad.card : ℝ) ≤
        ((F.card + (fStar X A F).card : ℕ) : ℝ) + ((cellsOf X A β₁).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : ((F.card + (fStar X A F).card : ℕ) : ℝ) ≤
        (sparse.card : ℝ) + 3 * (Nat.card (DenseComp d m n X) : ℝ) := by
      exact_mod_cast (by omega : F.card + (fStar X A F).card ≤
        sparse.card + 3 * Nat.card (DenseComp d m n X))
    have hsp_nn : 0 ≤ sparseCellCount d m n X := by rw [← hsp_real]; positivity
    linarith
  obtain ⟨c₂, hc₂_nbad, hc₂_link⟩ :=
    exists_unforbidden_linked_cell H X hunlinked bad u v hbad_budget
  simp only [bad, Finset.mem_union, not_or] at hc₂_nbad
  obtain ⟨⟨hc₂_nF, hc₂_nFStar⟩, hc₂_nβ₁⟩ := hc₂_nbad
  have hc₂_dense : IsDenseCell d m n X c₂ := by
    rw [isDenseCell_iff_not_isSparseCell, ← hsparse]
    exact fun hsp ↦ hc₂_nF (hsp_sub hsp)
  let k₂ : DenseComp d m n X := Γ.connectedComponentMk ⟨c₂, hc₂_dense⟩
  let β₂ : A.ConnectedComponent := A.connectedComponentMk k₂
  have hc₂_β₂ : c₂ ∈ cellsOf X A β₂ := (mem_cellsOf_iff X A β₂ c₂).mpr ⟨hc₂_dense, rfl⟩
  have hβ_ne : β₁ ≠ β₂ := fun h ↦ hc₂_nβ₁ (h ▸ hc₂_β₂)
  have hnr : ¬ A.Reachable k₁ k₂ := fun hr ↦
    hβ_ne (hk₁_mk.symm.trans (_root_.SimpleGraph.ConnectedComponent.eq.mpr hr))
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hc₂_nβ₁ (h ▸ hc₁_sdiff.1)
  have hβ₂_ge2 : 2 ≤ (cellsOf X A β₂ \ F).card := by
    have hge1 := hrem_pos β₂
    have hne1 : (cellsOf X A β₂ \ F).card ≠ 1 := fun h1 ↦
      hc₂_nFStar ((mem_fStar_iff X A F c₂).mpr ⟨hc₂_nF, hc₂_dense, h1⟩)
    omega
  obtain ⟨x, y, hxy, -, -, -, -, hxc₂, hyc₂, hux, hvy⟩ :=
    (isLinkedCell_iff H X u v c₂).mp hc₂_link
  exact ⟨c₁, c₂, u, v, x, y, hc₁_dense, hc₂_dense, hc₁_sdiff.2, hc₂_nF, hc_ne, hnr,
    hu, hv, huv, (mem_cellVerts_iff X c₂ x).mpr hxc₂,
    (mem_cellVerts_iff X c₂ y).mpr hyc₂, hxy, hux, hvy, hβ₂_ge2⟩

private lemma rem_pos_sup_edge {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m))
    {c₁ c₂ : Fin d → Fin m} (hc₁ : IsDenseCell d m n X c₁) (hc₂ : IsDenseCell d m n X c₂)
    {k₁ k₂ : DenseComp d m n X}
    (hk₁ : (denseFriendGraph d m n X).connectedComponentMk ⟨c₁, hc₁⟩ = k₁)
    (hk₂ : (denseFriendGraph d m n X).connectedComponentMk ⟨c₂, hc₂⟩ = k₂)
    (hrem_pos : ∀ β : A.ConnectedComponent, 1 ≤ (cellsOf X A β \ F).card)
    (hnr : ¬ A.Reachable k₁ k₂)
    (hβ₂_ge2 : 2 ≤ (cellsOf X A (A.connectedComponentMk k₂) \ F).card)
    (β' : (A ⊔ _root_.SimpleGraph.edge k₁ k₂).ConnectedComponent) :
    1 ≤ (cellsOf X (A ⊔ _root_.SimpleGraph.edge k₁ k₂) β' \ insert c₁ (insert c₂ F)).card := by
  let Γ := denseFriendGraph d m n X
  let A' := A ⊔ _root_.SimpleGraph.edge k₁ k₂
  let F' := insert c₁ (insert c₂ F)
  let β₁ := A.connectedComponentMk k₁
  let β₂ := A.connectedComponentMk k₂
  have hc₁_β₁ : c₁ ∈ cellsOf X A β₁ := (mem_cellsOf_iff X A β₁ c₁).mpr ⟨hc₁, hk₁ ▸ rfl⟩
  have hc₂_β₂ : c₂ ∈ cellsOf X A β₂ := (mem_cellsOf_iff X A β₂ c₂).mpr ⟨hc₂, hk₂ ▸ rfl⟩
  have hβ_ne : β₁ ≠ β₂ := fun h ↦ hnr (_root_.SimpleGraph.ConnectedComponent.eq.mp h)
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hnr (h ▸ _root_.SimpleGraph.Reachable.rfl)
  obtain ⟨k, rfl⟩ := β'.exists_rep
  have hadj_k₁k₂ : A'.Adj k₁ k₂ := by
    rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hk_ne⟩
  by_cases hk₂_r : A'.Reachable k k₂
  · have hsub : (cellsOf X A β₂ \ F) \ {c₂} ⊆
        cellsOf X A' (A'.connectedComponentMk k) \ F' := by
      intro c hc
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at hc
      obtain ⟨⟨hc_β₂, hc_nF⟩, hc_nc₂⟩ := hc
      obtain ⟨hc_d, hc_mk⟩ := (mem_cellsOf_iff X A β₂ c).mp hc_β₂
      have hr_A' : A'.Reachable (Γ.connectedComponentMk ⟨c, hc_d⟩) k :=
        ((_root_.SimpleGraph.ConnectedComponent.eq.mp hc_mk).mono le_sup_left).trans hk₂_r.symm
      refine Finset.mem_sdiff.mpr ⟨(mem_cellsOf_iff X A' _ c).mpr
        ⟨hc_d, _root_.SimpleGraph.ConnectedComponent.eq.mpr hr_A'⟩, ?_⟩
      simp only [F', Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_cellsOf_of_ne X A hβ_ne)
        (heq ▸ hc₁_β₁) hc_β₂, hc_nc₂, hc_nF⟩
    have hcard_ge1 : 1 ≤ ((cellsOf X A β₂ \ F) \ {c₂}).card := by
      have hge : 2 ≤ (cellsOf X A β₂ \ F).card := hβ₂_ge2
      have := Finset.card_le_card_sdiff_add_card (s := cellsOf X A β₂ \ F) (t := {c₂})
      rw [Finset.card_singleton] at this; omega
    exact hcard_ge1.trans (Finset.card_le_card hsub)
  · let β := A.connectedComponentMk k
    have hβ_ne₂ : β ≠ β₂ := fun h ↦
      hk₂_r ((_root_.SimpleGraph.ConnectedComponent.eq.mp h).mono le_sup_left)
    have hβ_ne₁ : β ≠ β₁ := fun h ↦
      hk₂_r (((_root_.SimpleGraph.ConnectedComponent.eq.mp h).mono le_sup_left).trans
        hadj_k₁k₂.reachable)
    have hsub : cellsOf X A β \ F ⊆ cellsOf X A' (A'.connectedComponentMk k) \ F' := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      obtain ⟨hc_d, hc_mk⟩ := (mem_cellsOf_iff X A β c).mp hc.1
      have hr_A := _root_.SimpleGraph.ConnectedComponent.eq.mp hc_mk
      refine Finset.mem_sdiff.mpr ⟨(mem_cellsOf_iff X A' _ c).mpr
        ⟨hc_d, _root_.SimpleGraph.ConnectedComponent.eq.mpr (hr_A.mono le_sup_left)⟩, ?_⟩
      simp only [F', Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ Finset.disjoint_left.mp (disjoint_cellsOf_of_ne X A hβ_ne₁)
        hc.1 (heq ▸ hc₁_β₁), fun heq ↦ Finset.disjoint_left.mp
        (disjoint_cellsOf_of_ne X A hβ_ne₂) hc.1 (heq ▸ hc₂_β₂), hc.2⟩
    exact (hrem_pos β).trans (Finset.card_le_card hsub)

private lemma step1_single_step {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget : 2 * sparseCellCount d m n X + 3 * (Nat.card (DenseComp d m n X) : ℝ) + U <
      ((m : ℝ) ^ d) / 2)
    (sparse : Finset (Fin d → Fin m))
    (hsparse : ∀ c : Fin d → Fin m, c ∈ sparse ↔ IsSparseCell d m n X c)
    (A : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m))
    (bCell : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
    (bU bV : DenseComp d m n X → DenseComp d m n X → Fin n)
    (hacyc : A.IsAcyclic) (hsp_sub : sparse ⊆ F)
    (hF_card : F.card = sparse.card + 2 * A.edgeSet.ncard)
    (hrem_pos : ∀ β : A.ConnectedComponent, 1 ≤ (cellsOf X A β \ F).card)
    (hb_cell : ∀ {k₁ k₂}, A.Adj k₁ k₂ → bCell k₁ k₂ ∈ F ∧
      ∃ hc : IsDenseCell d m n X (bCell k₁ k₂),
        (denseFriendGraph d m n X).connectedComponentMk ⟨bCell k₁ k₂, hc⟩ = k₁)
    (hb_verts : ∀ {k₁ k₂}, A.Adj k₁ k₂ →
      bU k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧
      bV k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧ bU k₁ k₂ ≠ bV k₁ k₂)
    (hb_adj : ∀ {k₁ k₂}, A.Adj k₁ k₂ →
      H.Adj (bU k₁ k₂) (bU k₂ k₁) ∧ H.Adj (bV k₁ k₂) (bV k₂ k₁))
    (hb_inj : ∀ {k₁ k₂ k₁' k₂'}, A.Adj k₁ k₂ → A.Adj k₁' k₂' →
      bCell k₁ k₂ = bCell k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂')
    {rem : ℕ} (hcomp_card : Nat.card A.ConnectedComponent = rem + 2) :
    ∃ (A' : _root_.SimpleGraph (DenseComp d m n X)) (F' : Finset (Fin d → Fin m))
      (bCell' : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
      (bU' bV' : DenseComp d m n X → DenseComp d m n X → Fin n),
      A'.IsAcyclic ∧ sparse ⊆ F' ∧ F'.card = sparse.card + 2 * A'.edgeSet.ncard ∧
      (∀ β' : A'.ConnectedComponent, 1 ≤ (cellsOf X A' β' \ F').card) ∧
      (∀ {k₁ k₂}, A'.Adj k₁ k₂ → bCell' k₁ k₂ ∈ F' ∧
        ∃ hc : IsDenseCell d m n X (bCell' k₁ k₂),
          (denseFriendGraph d m n X).connectedComponentMk ⟨bCell' k₁ k₂, hc⟩ = k₁) ∧
      (∀ {k₁ k₂}, A'.Adj k₁ k₂ →
        bU' k₁ k₂ ∈ cellVerts d m n X (bCell' k₁ k₂) ∧
        bV' k₁ k₂ ∈ cellVerts d m n X (bCell' k₁ k₂) ∧ bU' k₁ k₂ ≠ bV' k₁ k₂) ∧
      (∀ {k₁ k₂}, A'.Adj k₁ k₂ →
        H.Adj (bU' k₁ k₂) (bU' k₂ k₁) ∧ H.Adj (bV' k₁ k₂) (bV' k₂ k₁)) ∧
      (∀ {k₁ k₂ k₁' k₂'}, A'.Adj k₁ k₂ → A'.Adj k₁' k₂' →
        bCell' k₁ k₂ = bCell' k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂') ∧
      Nat.card A'.ConnectedComponent = rem + 1 := by
  classical
  obtain ⟨c₁, c₂, u, v, x, y, hc₁_dense, hc₂_dense, hc₁_nF, hc₂_nF, hc_ne, hnr,
    hu, hv, huv, hx, hy, hxy, hux, hvy, hβ₂_ge2⟩ :=
    exists_min_comp_and_bridge_target H X hunlinked hbudget sparse hsparse A F hacyc
      hsp_sub hF_card hrem_pos (by omega)
  let Γ := denseFriendGraph d m n X
  let k₁ : DenseComp d m n X := Γ.connectedComponentMk ⟨c₁, hc₁_dense⟩
  let k₂ : DenseComp d m n X := Γ.connectedComponentMk ⟨c₂, hc₂_dense⟩
  have hnr' : ¬ A.Reachable k₁ k₂ := hnr
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hnr' (h ▸ _root_.SimpleGraph.Reachable.rfl)
  have hnadj : ¬ A.Adj k₁ k₂ := fun h ↦ hnr' h.reachable
  let A' := A ⊔ _root_.SimpleGraph.edge k₁ k₂
  let F' := insert c₁ (insert c₂ F)
  let bCell' : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m := fun a b ↦
    if a = k₁ ∧ b = k₂ then c₁ else if a = k₂ ∧ b = k₁ then c₂ else bCell a b
  let bU' : DenseComp d m n X → DenseComp d m n X → Fin n := fun a b ↦
    if a = k₁ ∧ b = k₂ then u else if a = k₂ ∧ b = k₁ then x else bU a b
  let bV' : DenseComp d m n X → DenseComp d m n X → Fin n := fun a b ↦
    if a = k₁ ∧ b = k₂ then v else if a = k₂ ∧ b = k₁ then y else bV a b
  obtain ⟨hacyc', hncard', hcomp'⟩ := isAcyclic_and_card_sup_edge hacyc hnr'
  have hF'_card : F'.card = sparse.card + 2 * A'.edgeSet.ncard := by
    have hc₁_nins : c₁ ∉ insert c₂ F := by rw [Finset.mem_insert, not_or]; exact ⟨hc_ne, hc₁_nF⟩
    rw [Finset.card_insert_of_notMem hc₁_nins, Finset.card_insert_of_notMem hc₂_nF, hF_card,
      hncard']; ring
  have hadj_cases : ∀ {a b : DenseComp d m n X}, A'.Adj a b →
      (a = k₁ ∧ b = k₂) ∨ (a = k₂ ∧ b = k₁) ∨
        (A.Adj a b ∧ ¬ (a = k₁ ∧ b = k₂) ∧ ¬ (a = k₂ ∧ b = k₁)) := by
    intro a b hab
    rw [_root_.SimpleGraph.sup_adj, _root_.SimpleGraph.edge_adj] at hab
    rcases hab with habA | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · refine Or.inr (Or.inr ⟨habA, ?_, ?_⟩)
      · rintro ⟨rfl, rfl⟩; exact hnadj habA
      · rintro ⟨rfl, rfl⟩; exact hnadj habA.symm
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨A', F', bCell', bU', bV', hacyc',
    hsp_sub.trans ((Finset.subset_insert c₂ F).trans (Finset.subset_insert c₁ _)),
    hF'_card, rem_pos_sup_edge X A F hc₁_dense hc₂_dense rfl rfl hrem_pos hnr' hβ₂_ge2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rcases hadj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habA, h1, h2⟩
    · simp only [bCell', and_self, ↓reduceIte, F', Finset.mem_insert_self, true_and]
      exact ⟨hc₁_dense, rfl⟩
    · simp only [bCell', hk_ne.symm, false_and, ↓reduceIte, and_self, F', Finset.mem_insert,
        true_or, or_true, true_and]
      exact ⟨hc₂_dense, rfl⟩
    · simp only [bCell', h1, h2, ↓reduceIte]
      obtain ⟨hmem, hcomp_a⟩ := hb_cell habA
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem), hcomp_a⟩
  · intro a b hab
    rcases hadj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habA, h1, h2⟩
    · simp [bCell', bU', bV', hu, hv, huv]
    · simp [bCell', bU', bV', hk_ne.symm, hx, hy, hxy]
    · simp only [bCell', bU', bV', h1, h2, ↓reduceIte]; exact hb_verts habA
  · intro a b hab
    rcases hadj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habA, h1, h2⟩
    · simp [bU', bV', hk_ne.symm, hux, hvy]
    · simp [bU', bV', hk_ne.symm, hux.symm, hvy.symm]
    · have hba1 : ¬ (b = k₁ ∧ a = k₂) := fun ⟨hb1, ha2⟩ ↦ hnadj (ha2 ▸ hb1 ▸ habA.symm)
      have hba2 : ¬ (b = k₂ ∧ a = k₁) := fun ⟨hb2, ha1⟩ ↦ hnadj (ha1 ▸ hb2 ▸ habA)
      simp only [bU', bV', h1, h2, hba1, hba2, ↓reduceIte]; exact hb_adj habA
  · intro a b a' b' hab hab' heq
    rcases hadj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habA, h1, h2⟩ <;>
      rcases hadj_cases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨habA', h1', h2'⟩
    · exact ⟨rfl, rfl⟩
    · simp only [bCell', and_self, hk_ne.symm, false_and, ↓reduceIte] at heq
      exact absurd heq hc_ne
    · simp only [bCell', and_self, h1', h2', ↓reduceIte] at heq
      exact absurd (heq ▸ (hb_cell habA').1) hc₁_nF
    · simp only [bCell', and_self, hk_ne.symm, false_and, ↓reduceIte] at heq
      exact absurd heq.symm hc_ne
    · exact ⟨rfl, rfl⟩
    · simp only [bCell', and_self, hk_ne.symm, false_and, h1', h2', ↓reduceIte] at heq
      exact absurd (heq ▸ (hb_cell habA').1) hc₂_nF
    · simp only [bCell', and_self, h1, h2, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ (hb_cell habA).1) hc₁_nF
    · simp only [bCell', and_self, hk_ne.symm, false_and, h1, h2, ↓reduceIte] at heq
      exact absurd (heq.symm ▸ (hb_cell habA).1) hc₂_nF
    · simp only [bCell', h1, h2, h1', h2', ↓reduceIte] at heq; exact hb_inj habA habA' heq
  · have hcc : Nat.card A'.ConnectedComponent + 1 = Nat.card A.ConnectedComponent := hcomp'
    omega

private lemma exists_bridge_tree {d m n : ℕ} (hn : 1 ≤ n)
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget : 2 * sparseCellCount d m n X + 3 * (Nat.card (DenseComp d m n X) : ℝ) + U <
      ((m : ℝ) ^ d) / 2)
    (sparse : Finset (Fin d → Fin m))
    (hsparse : ∀ c : Fin d → Fin m, c ∈ sparse ↔ IsSparseCell d m n X c) :
    ∃ (T : _root_.SimpleGraph (DenseComp d m n X)) (F : Finset (Fin d → Fin m))
      (bCell : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
      (bU bV : DenseComp d m n X → DenseComp d m n X → Fin n),
      T.IsTree ∧ sparse ⊆ F ∧ F.card ≤ sparse.card + 2 * Nat.card (DenseComp d m n X) ∧
      (∀ {k₁ k₂}, T.Adj k₁ k₂ → bCell k₁ k₂ ∈ F ∧
        ∃ hc : IsDenseCell d m n X (bCell k₁ k₂),
          (denseFriendGraph d m n X).connectedComponentMk ⟨bCell k₁ k₂, hc⟩ = k₁) ∧
      (∀ {k₁ k₂}, T.Adj k₁ k₂ →
        bU k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧
        bV k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧ bU k₁ k₂ ≠ bV k₁ k₂) ∧
      (∀ {k₁ k₂}, T.Adj k₁ k₂ →
        H.Adj (bU k₁ k₂) (bU k₂ k₁) ∧ H.Adj (bV k₁ k₂) (bV k₂ k₁)) ∧
      (∀ {k₁ k₂ k₁' k₂'}, T.Adj k₁ k₂ → T.Adj k₁' k₂' →
        bCell k₁ k₂ = bCell k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂') := by
  classical
  let Γ := denseFriendGraph d m n X
  have hU_nn : 0 ≤ U := (Nat.cast_nonneg _).trans (hunlinked ⟨0, hn⟩ ⟨0, hn⟩)
  have hsp_eq : sparse = Finset.univ.filter (fun c ↦ IsSparseCell d m n X c) := by
    ext c; simp [hsparse]
  have hsp_real : (sparse.card : ℝ) = sparseCellCount d m n X := by
    rw [hsp_eq, sparseCellCount_def]
  have hsp_lt : sparse.card < (Finset.univ : Finset (Fin d → Fin m)).card := by
    have huniv : ((Finset.univ : Finset (Fin d → Fin m)).card : ℝ) = (m : ℝ) ^ d := by
      simp [Fintype.card_fin]
    have h1 : (0 : ℝ) ≤ (Nat.card (DenseComp d m n X) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (sparse.card : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show (sparse.card : ℝ) < ((Finset.univ : Finset (Fin d → Fin m)).card : ℝ) by
      rw [hsp_real, huniv]; linarith)
  have hsdiff_ne : (Finset.univ \ sparse).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact absurd (Finset.card_le_card hemp) (by omega)
  obtain ⟨c₀, hc₀⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, hsparse, ← isDenseCell_iff_not_isSparseCell] at hc₀
  have hComp_ne : Nonempty (DenseComp d m n X) := ⟨Γ.connectedComponentMk ⟨c₀, hc₀.2⟩⟩
  have ht_pos : 1 ≤ Nat.card (DenseComp d m n X) := Nat.card_pos
  have hind : ∀ rem : ℕ, ∀ (A : _root_.SimpleGraph (DenseComp d m n X))
      (F : Finset (Fin d → Fin m))
      (bCell : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
      (bU bV : DenseComp d m n X → DenseComp d m n X → Fin n),
      A.IsAcyclic → sparse ⊆ F → F.card = sparse.card + 2 * A.edgeSet.ncard →
      (∀ β : A.ConnectedComponent, 1 ≤ (cellsOf X A β \ F).card) →
      (∀ {k₁ k₂}, A.Adj k₁ k₂ → bCell k₁ k₂ ∈ F ∧
        ∃ hc : IsDenseCell d m n X (bCell k₁ k₂),
          Γ.connectedComponentMk ⟨bCell k₁ k₂, hc⟩ = k₁) →
      (∀ {k₁ k₂}, A.Adj k₁ k₂ →
        bU k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧
        bV k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧ bU k₁ k₂ ≠ bV k₁ k₂) →
      (∀ {k₁ k₂}, A.Adj k₁ k₂ → H.Adj (bU k₁ k₂) (bU k₂ k₁) ∧ H.Adj (bV k₁ k₂) (bV k₂ k₁)) →
      (∀ {k₁ k₂ k₁' k₂'}, A.Adj k₁ k₂ → A.Adj k₁' k₂' →
        bCell k₁ k₂ = bCell k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂') →
      Nat.card A.ConnectedComponent = rem + 1 →
      ∃ (T : _root_.SimpleGraph (DenseComp d m n X)) (F_end : Finset (Fin d → Fin m))
        (bCell_end : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
        (bU_end bV_end : DenseComp d m n X → DenseComp d m n X → Fin n),
        T.IsTree ∧ sparse ⊆ F_end ∧ F_end.card ≤ sparse.card + 2 * Nat.card (DenseComp d m n X) ∧
        (∀ {k₁ k₂}, T.Adj k₁ k₂ → bCell_end k₁ k₂ ∈ F_end ∧
          ∃ hc : IsDenseCell d m n X (bCell_end k₁ k₂),
            Γ.connectedComponentMk ⟨bCell_end k₁ k₂, hc⟩ = k₁) ∧
        (∀ {k₁ k₂}, T.Adj k₁ k₂ →
          bU_end k₁ k₂ ∈ cellVerts d m n X (bCell_end k₁ k₂) ∧
          bV_end k₁ k₂ ∈ cellVerts d m n X (bCell_end k₁ k₂) ∧
          bU_end k₁ k₂ ≠ bV_end k₁ k₂) ∧
        (∀ {k₁ k₂}, T.Adj k₁ k₂ →
          H.Adj (bU_end k₁ k₂) (bU_end k₂ k₁) ∧ H.Adj (bV_end k₁ k₂) (bV_end k₂ k₁)) ∧
        (∀ {k₁ k₂ k₁' k₂'}, T.Adj k₁ k₂ → T.Adj k₁' k₂' →
          bCell_end k₁ k₂ = bCell_end k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂') := by
    intro rem
    induction rem with
    | zero =>
      intro A F bCell bU bV hacyc hsp_sub hF_card _ hb_cell hb_verts hb_adj hb_inj hcomp1
      have hconn := _root_.SimpleGraph.card_connectedComponent_eq_one_iff.mp hcomp1
      have hsum := hacyc.ncard_edgeSet_add_card_connectedComponent
      exact ⟨A, F, bCell, bU, bV, ⟨hconn, hacyc⟩, hsp_sub, by omega,
        hb_cell, hb_verts, hb_adj, hb_inj⟩
    | succ rem ih =>
      intro A F bCell bU bV hacyc hsp_sub hF_card hrem_pos hb_cell hb_verts hb_adj hb_inj hcomp
      obtain ⟨A', F', bCell', bU', bV', hacyc', hsp', hFc', hrem', hbc', hbv', hba', hbi', hc'⟩ :=
        step1_single_step H X hunlinked hbudget sparse hsparse A F bCell bU bV hacyc hsp_sub
          hF_card hrem_pos hb_cell hb_verts hb_adj hb_inj hcomp
      exact ih A' F' bCell' bU' bV' hacyc' hsp' hFc' hrem' hbc' hbv' hba' hbi' hc'
  have hbot_comp : Nat.card (⊥ : _root_.SimpleGraph (DenseComp d m n X)).ConnectedComponent =
      Nat.card (DenseComp d m n X) :=
    Nat.card_congr
      { toFun := Quot.lift id fun a b h ↦ by
          rcases h with ⟨w⟩; cases w with | nil => rfl | cons hadj _ => exact False.elim hadj
        invFun := (⊥ : _root_.SimpleGraph (DenseComp d m n X)).connectedComponentMk
        left_inv := fun β ↦ by obtain ⟨k, rfl⟩ := β.exists_rep; rfl
        right_inv := fun _ ↦ rfl }
  have hbot_edges : (⊥ : _root_.SimpleGraph (DenseComp d m n X)).edgeSet.ncard = 0 := by simp
  have hbot_rem : ∀ β : (⊥ : _root_.SimpleGraph (DenseComp d m n X)).ConnectedComponent,
      1 ≤ (cellsOf X (⊥ : _root_.SimpleGraph (DenseComp d m n X)) β \ sparse).card := fun β ↦ by
    obtain ⟨k, rfl⟩ := β.exists_rep; obtain ⟨⟨c, hc_d⟩, rfl⟩ := k.exists_rep
    refine Finset.card_pos.mpr ⟨c, Finset.mem_sdiff.mpr ⟨(mem_cellsOf_iff X _ _ c).mpr ⟨hc_d, rfl⟩,
      ?_⟩⟩
    rw [hsparse]; exact (isDenseCell_iff_not_isSparseCell d m n X c).mp hc_d
  exact hind (Nat.card (DenseComp d m n X) - 1) ⊥ sparse (fun _ _ ↦ c₀) (fun _ _ ↦ ⟨0, hn⟩)
    (fun _ _ ↦ ⟨0, hn⟩) _root_.SimpleGraph.isAcyclic_bot (Finset.Subset.refl sparse)
    (by rw [hbot_edges]; omega) hbot_rem (fun h ↦ False.elim h) (fun h ↦ False.elim h)
    (fun h ↦ False.elim h) (fun h _ _ ↦ False.elim h) (by rw [hbot_comp]; omega)

end Step1BridgeTree

/-! ### 4. Sparse-Cell Spanning Paths and Absorber Host Cells -/

section Step2And3Absorbers

private lemma exists_sparse_cell_path {d m n : ℕ} (hm : 0 < m)
    {r : ℝ} (hr : 2 * Real.sqrt d / (m : ℝ) ≤ r)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin d → Fin m)
    (hne : (cellVerts d m n X s).Nonempty) :
    ∃ P : List (Fin n), P ≠ [] ∧ P.Nodup ∧
      (∀ w : Fin n, w ∈ P ↔ w ∈ cellVerts d m n X s) ∧
      (∀ k : Fin (P.length - 1),
        (rggGraph d n r X).Adj (P.get ⟨k.val, by omega⟩) (P.get ⟨k.val + 1, by omega⟩)) := by
  by_cases h1 : (cellVerts d m n X s).card = 1
  · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
    refine ⟨[v₀], List.cons_ne_nil _ _, List.nodup_singleton v₀, fun w ↦ ?_, fun k ↦ k.elim0⟩
    rw [hv₀, List.mem_singleton, Finset.mem_singleton]
  · have hgt1 : 1 < (cellVerts d m n X s).card := by
      have hpos : 0 < (cellVerts d m n X s).card := Finset.card_pos.mpr hne
      omega
    obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := Finset.one_lt_card.mp hgt1
    let mid : List (Fin n) := (cellVerts d m n X s \ {u₀, v₀}).toList
    let P : List (Fin n) := u₀ :: (mid ++ [v₀])
    have hu_nmid : u₀ ∉ mid := by
      simp [mid, Finset.mem_sdiff, Finset.mem_insert]
    have hv_nmid : v₀ ∉ mid := by
      simp [mid, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    have hnodup_tail : (mid ++ [v₀]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.nodup_toList _, List.nodup_singleton v₀, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb
      exact hv_nmid (hb ▸ heq ▸ ha)
    have hnodup : P.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hnodup_tail⟩
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hu_nmid, huv⟩
    have hmem : ∀ w : Fin n, w ∈ P ↔ w ∈ cellVerts d m n X s := by
      intro w
      simp only [P, mid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hw, -⟩ | rfl)
        · exact hu₀
        · exact hw
        · exact hv₀
      · intro hw
        by_cases hwu : w = u₀
        · exact Or.inl hwu
        · by_cases hwv : w = v₀
          · exact Or.inr (Or.inr hwv)
          · exact Or.inr (Or.inl ⟨hw, not_or.mpr ⟨hwu, hwv⟩⟩)
    refine ⟨P, List.cons_ne_nil _ _, hnodup, hmem, fun k ↦ ?_⟩
    have hne_adj : P.get ⟨k.val, by omega⟩ ≠ P.get ⟨k.val + 1, by omega⟩ := fun heq ↦ by
      have hinj := (List.Nodup.getElem_inj_iff hnodup).mp (by simpa using heq)
      omega
    have hw1 : X (P.get ⟨k.val, by omega⟩) ∈ cellSet d m s :=
      (mem_cellVerts_iff X s _).mp ((hmem _).mp (List.get_mem P _))
    have hw2 : X (P.get ⟨k.val + 1, by omega⟩) ∈ cellSet d m s :=
      (mem_cellVerts_iff X s _).mp ((hmem _).mp (List.get_mem P _))
    exact rggGraph_adj_of_mem_cellSet hm hne_adj hw1 hw2 (Or.inl rfl) hr

private lemma exists_absorber_hosts {d m n : ℕ} (hn : 1 ≤ n)
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget : 2 * sparseCellCount d m n X + 3 * (Nat.card (DenseComp d m n X) : ℝ) + U <
      ((m : ℝ) ^ d) / 2)
    (sparse F_step1 : Finset (Fin d → Fin m))
    (hsparse : ∀ c : Fin d → Fin m, c ∈ sparse ↔ IsSparseCell d m n X c)
    (hF1_card : F_step1.card ≤ sparse.card + 2 * Nat.card (DenseComp d m n X))
    (P : (Fin d → Fin m) → List (Fin n))
    (C_star : Finset (Fin d → Fin m))
    (hC_sub : C_star ⊆ sparse)
    (hP_ne : ∀ s ∈ C_star, P s ≠ [])
    (S : Finset (Fin d → Fin m)) (hS : S ⊆ C_star) :
    ∃ (F_cur : Finset (Fin d → Fin m))
      (host : (Fin d → Fin m) → (Fin d → Fin m))
      (ax ay : (Fin d → Fin m) → Fin n),
      F_step1 ⊆ F_cur ∧ F_cur.card = F_step1.card + S.card ∧
      (∀ s ∈ S, host s ∈ F_cur \ F_step1) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, host s₁ = host s₂ → s₁ = s₂) ∧
      (∀ s ∈ S, ax s ∈ cellVerts d m n X (host s) ∧
        ay s ∈ cellVerts d m n X (host s) ∧ ax s ≠ ay s) ∧
      (∀ (s : Fin d → Fin m) (hs : s ∈ S),
        H.Adj (ax s) ((P s).head (hP_ne s (hS hs))) ∧
        H.Adj ((P s).getLast (hP_ne s (hS hs))) (ay s)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F_step1, id, fun _ ↦ ⟨0, hn⟩, fun _ ↦ ⟨0, hn⟩, Finset.Subset.refl _, by simp,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h _ _ _ ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a S ha ih =>
    have hS_sub : S ⊆ C_star := (Finset.subset_insert a S).trans hS
    have ha_C : a ∈ C_star := hS (Finset.mem_insert_self a S)
    obtain ⟨F_cur, host, ax, ay, hF_sub, hF_card, hhost_mem, hhost_inj, haxy_mem, haxy_adj⟩ :=
      ih hS_sub
    have hS_lt_sp : S.card ≤ sparse.card := by
      have := Finset.card_le_card (hS.trans hC_sub)
      rw [Finset.card_insert_of_notMem ha] at this
      omega
    have hsp_eq : sparse = Finset.univ.filter (fun c ↦ IsSparseCell d m n X c) := by
      ext c; simp [hsparse]
    have hsp_real : (sparse.card : ℝ) = sparseCellCount d m n X := by
      rw [hsp_eq, sparseCellCount_def]
    have hF_budget : (F_cur.card : ℝ) + U < (m : ℝ) ^ d := by
      have hnat : F_cur.card ≤ 2 * sparse.card + 3 * Nat.card (DenseComp d m n X) := by omega
      have hreal : (F_cur.card : ℝ) ≤
          2 * sparseCellCount d m n X + 3 * (Nat.card (DenseComp d m n X) : ℝ) := by
        rw [← hsp_real]; exact_mod_cast hnat
      have hmd_nn : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
      linarith
    let u_a := (P a).head (hP_ne a ha_C)
    let v_a := (P a).getLast (hP_ne a ha_C)
    obtain ⟨c', hc'_nF, hc'_link⟩ :=
      exists_unforbidden_linked_cell H X hunlinked F_cur u_a v_a hF_budget
    obtain ⟨x_a, y_a, hxy_a, -, -, -, -, hxc', hyc', hux_a, hvy_a⟩ :=
      (isLinkedCell_iff H X u_a v_a c').mp hc'_link
    let F_new := insert c' F_cur
    let host' : (Fin d → Fin m) → (Fin d → Fin m) := fun s ↦ if s = a then c' else host s
    let ax' : (Fin d → Fin m) → Fin n := fun s ↦ if s = a then x_a else ax s
    let ay' : (Fin d → Fin m) → Fin n := fun s ↦ if s = a then y_a else ay s
    refine ⟨F_new, host', ax', ay', hF_sub.trans (Finset.subset_insert c' F_cur),
      by rw [Finset.card_insert_of_notMem hc'_nF, Finset.card_insert_of_notMem ha, hF_card]; ring,
      ?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hsS
      · simp only [host', ↓reduceIte, F_new, Finset.mem_sdiff, Finset.mem_insert_self, true_and]
        exact fun hc1 ↦ hc'_nF (hF_sub hc1)
      · have hne : s ≠ a := fun h ↦ ha (h ▸ hsS)
        simp only [host', hne, ↓reduceIte, F_new]
        have hm_s := hhost_mem s hsS
        rw [Finset.mem_sdiff] at hm_s ⊢
        exact ⟨Finset.mem_insert_of_mem hm_s.1, hm_s.2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      by_cases h1 : s₁ = a <;> by_cases h2 : s₂ = a
      · exact h1.trans h2.symm
      · have hs₂S : s₂ ∈ S := (Finset.mem_insert.mp hs₂).resolve_left h2
        simp only [host', h1, h2, ↓reduceIte] at heq
        exact absurd (heq ▸ (Finset.mem_sdiff.mp (hhost_mem s₂ hs₂S)).1) hc'_nF
      · have hs₁S : s₁ ∈ S := (Finset.mem_insert.mp hs₁).resolve_left h1
        simp only [host', h1, h2, ↓reduceIte] at heq
        exact absurd (heq.symm ▸ (Finset.mem_sdiff.mp (hhost_mem s₁ hs₁S)).1) hc'_nF
      · simp only [host', h1, h2, ↓reduceIte] at heq
        exact hhost_inj s₁ ((Finset.mem_insert.mp hs₁).resolve_left h1)
          s₂ ((Finset.mem_insert.mp hs₂).resolve_left h2) heq
    · intro s hs
      by_cases hsa : s = a
      · subst hsa
        simp [host', ax', ay', (mem_cellVerts_iff X c' x_a).mpr hxc',
          (mem_cellVerts_iff X c' y_a).mpr hyc', hxy_a]
      · simp only [host', ax', ay', hsa, ↓reduceIte]
        exact haxy_mem s ((Finset.mem_insert.mp hs).resolve_left hsa)
    · intro s hs
      by_cases hsa : s = a
      · subst hsa; simp only [ax', ay', ↓reduceIte]; exact ⟨hux_a.symm, hvy_a⟩
      · simp only [ax', ay', hsa, ↓reduceIte]
        exact haxy_adj s ((Finset.mem_insert.mp hs).resolve_left hsa)

end Step2And3Absorbers

/-! ### 5. Component Cycles and Final Assembly of the Hamiltonian Cycle -/

section Step4Assembly

private lemma degree_toSimpleGraph_le {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (k : DenseComp d m n X) [_root_.SimpleGraph.LocallyFinite k.toSimpleGraph] (x : k) :
    k.toSimpleGraph.degree x ≤ 3 ^ d - 1 := by
  classical
  let φ : k → (Fin d → Fin m) := fun y ↦ y.1.1
  have hinj : Function.Injective φ := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hsub : (k.toSimpleGraph.neighborFinset x).image φ ⊆
      (friendGraph d m).neighborFinset x.1.1 := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    rw [_root_.SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  calc
    k.toSimpleGraph.degree x = (k.toSimpleGraph.neighborFinset x).card :=
      (k.toSimpleGraph.card_neighborFinset_eq_degree x).symm
    _ = ((k.toSimpleGraph.neighborFinset x).image φ).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((friendGraph d m).neighborFinset x.1.1).card := Finset.card_le_card hsub
    _ = (friendGraph d m).degree x.1.1 :=
      (friendGraph d m).card_neighborFinset_eq_degree x.1.1
    _ ≤ 3 ^ d - 1 := degree_friendGraph_le d m x.1.1

private lemma exists_dense_component_cycles {d m n : ℕ} (hm_pos : 0 < m)
    {r : ℝ} (hr : 2 * Real.sqrt d / (m : ℝ) ≤ r)
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (T_bridge : _root_.SimpleGraph (DenseComp d m n X))
    (F_step1 : Finset (Fin d → Fin m))
    (bCell : DenseComp d m n X → DenseComp d m n X → Fin d → Fin m)
    (bU bV : DenseComp d m n X → DenseComp d m n X → Fin n)
    (hb_cell : ∀ {k₁ k₂}, T_bridge.Adj k₁ k₂ → bCell k₁ k₂ ∈ F_step1 ∧
      ∃ hc : IsDenseCell d m n X (bCell k₁ k₂),
        (denseFriendGraph d m n X).connectedComponentMk ⟨bCell k₁ k₂, hc⟩ = k₁)
    (hb_verts : ∀ {k₁ k₂}, T_bridge.Adj k₁ k₂ →
      bU k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧
      bV k₁ k₂ ∈ cellVerts d m n X (bCell k₁ k₂) ∧ bU k₁ k₂ ≠ bV k₁ k₂)
    (hb_inj : ∀ {k₁ k₂ k₁' k₂'}, T_bridge.Adj k₁ k₂ → T_bridge.Adj k₁' k₂' →
      bCell k₁ k₂ = bCell k₁' k₂' → k₁ = k₁' ∧ k₂ = k₂')
    (C_star F_final : Finset (Fin d → Fin m))
    (host : (Fin d → Fin m) → (Fin d → Fin m))
    (ax ay : (Fin d → Fin m) → Fin n)
    (hhost_mem : ∀ s ∈ C_star, host s ∈ F_final \ F_step1)
    (hhost_inj : ∀ s₁ ∈ C_star, ∀ s₂ ∈ C_star, host s₁ = host s₂ → s₁ = s₂)
    (haxy_mem : ∀ s ∈ C_star, ax s ∈ cellVerts d m n X (host s) ∧
      ay s ∈ cellVerts d m n X (host s) ∧ ax s ≠ ay s)
    (hhost_dense : ∀ s ∈ C_star, IsDenseCell d m n X (host s)) :
    ∃ L : DenseComp d m n X → List (Fin n),
      (∀ k, IsCycleList (H ⊔ rggGraph d n r X) (L k)) ∧
      (∀ k w, w ∈ L k ↔ ∃ c : k, w ∈ cellVerts d m n X c.1.1) ∧
      (∀ {k₁ k₂}, T_bridge.Adj k₁ k₂ → HasCycleEdge (L k₁) s(bU k₁ k₂, bV k₁ k₂)) ∧
      (∀ {s : Fin d → Fin m}, s ∈ C_star →
        ∃ k : DenseComp d m n X, HasCycleEdge (L k) s(ax s, ay s)) := by
  classical
  let presc : (Fin d → Fin m) → Option (Fin n × Fin n) := fun c ↦
    if h1 : ∃ p : DenseComp d m n X × DenseComp d m n X,
        T_bridge.Adj p.1 p.2 ∧ bCell p.1 p.2 = c then
      some (bU h1.choose.1 h1.choose.2, bV h1.choose.1 h1.choose.2)
    else if h2 : ∃ s ∈ C_star, host s = c then
      some (ax h2.choose, ay h2.choose)
    else none
  have hpresc_valid : ∀ (c : Fin d → Fin m) (a b : Fin n),
      presc c = some (a, b) →
        a ∈ cellVerts d m n X c ∧ b ∈ cellVerts d m n X c ∧ a ≠ b := by
    intro c a b hpc; dsimp only [presc] at hpc; split_ifs at hpc with h1 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (Option.some.inj hpc).symm
      obtain ⟨hadj, heq⟩ := h1.choose_spec
      rw [← heq, ha, hb]; exact hb_verts hadj
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (Option.some.inj hpc).symm
      obtain ⟨hs, heq⟩ := h2.choose_spec
      rw [← heq, ha, hb]; exact haxy_mem h2.choose hs
  have hpresc_bridge : ∀ {k₁ k₂ : DenseComp d m n X}, T_bridge.Adj k₁ k₂ →
      presc (bCell k₁ k₂) = some (bU k₁ k₂, bV k₁ k₂) := by
    intro k₁ k₂ hadj
    have h1 : ∃ p : DenseComp d m n X × DenseComp d m n X,
        T_bridge.Adj p.1 p.2 ∧ bCell p.1 p.2 = bCell k₁ k₂ := ⟨(k₁, k₂), hadj, rfl⟩
    simp only [presc, h1, ↓reduceDIte]
    obtain ⟨hadj', heq'⟩ := h1.choose_spec
    obtain ⟨hk1, hk2⟩ := hb_inj hadj' hadj heq'
    rw [hk1, hk2]
  have hpresc_host : ∀ {s : Fin d → Fin m}, s ∈ C_star →
      presc (host s) = some (ax s, ay s) := by
    intro s hs
    have hnot1 : ¬ ∃ p : DenseComp d m n X × DenseComp d m n X,
        T_bridge.Adj p.1 p.2 ∧ bCell p.1 p.2 = host s := by
      rintro ⟨p, hadj, heq⟩
      exact (Finset.mem_sdiff.mp (hhost_mem s hs)).2 (heq ▸ (hb_cell hadj).1)
    have h2 : ∃ s' ∈ C_star, host s' = host s := ⟨s, hs, rfl⟩
    simp only [presc, hnot1, h2, ↓reduceDIte]
    obtain ⟨hs', heq'⟩ := h2.choose_spec
    rw [hhost_inj h2.choose hs' s hs heq']
  have hpow : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by decide)
  have hcomp_cyc : ∀ k : DenseComp d m n X,
      ∃ Lk : List (Fin n), IsCycleList (H ⊔ rggGraph d n r X) Lk ∧
        (∀ w : Fin n, w ∈ Lk ↔ ∃ c : k, w ∈ cellVerts d m n X c.1.1) ∧
        (∀ (c : k) (a b : Fin n), presc c.1.1 = some (a, b) → HasCycleEdge Lk s(a, b)) := by
    intro k
    refine exists_component_cycleList k.connected_toSimpleGraph
      (fun c : k ↦ cellVerts d m n X c.1.1)
      (fun c₁ c₂ hne ↦ disjoint_cellVerts_of_ne X fun h ↦ hne (Subtype.ext (Subtype.ext h)))
      (fun c₁ c₂ hrel u hu v hv huv ↦ Or.inr (rggGraph_adj_of_mem_cellSet hm_pos huv
        ((mem_cellVerts_iff X _ u).mp hu) ((mem_cellVerts_iff X _ v).mp hv)
        (hrel.imp (fun h ↦ congrArg (fun x : k ↦ x.1.1) h) id) hr))
      (fun c : k ↦ presc c.1.1)
      (fun c a b hpc ↦ hpresc_valid c.1.1 a b hpc)
      (fun c ↦ ?_) (fun c ↦ ?_)
    · have := (isDenseCell_iff d m n X c.1.1).mp c.1.2; omega
    · have := (isDenseCell_iff d m n X c.1.1).mp c.1.2
      have hdeg := degree_toSimpleGraph_le X k c; omega
  choose L hL_cyc hL_mem hL_presc using hcomp_cyc
  refine ⟨L, hL_cyc, hL_mem, fun {k₁ k₂} hadj ↦ ?_, fun {s} hs ↦ ?_⟩
  · obtain ⟨_, hc_d, hc_mk⟩ := hb_cell hadj
    exact hL_presc k₁ ⟨⟨bCell k₁ k₂, hc_d⟩, hc_mk⟩ _ _ (hpresc_bridge hadj)
  · have hc_host := hhost_dense s hs
    exact ⟨(denseFriendGraph d m n X).connectedComponentMk ⟨host s, hc_host⟩,
      hL_presc _ ⟨⟨host s, hc_host⟩, rfl⟩ _ _ (hpresc_host hs)⟩

/-- Deterministic sufficient condition for Hamiltonicity of `H ⊔ rggGraph d n r X`: when `m ≥ 2`,
`n ≥ 1`, `r ≥ 2 √d / m`, all vertex positions `X v` lie in `[0, 1]^d`, every vertex pair `(u, v)`
has at most `U` unlinked cells, and `2 * sparseCellCount + 3 * (# dense components) + U < m^d / 2`,
the perturbed graph `H ⊔ rggGraph d n r X` is Hamiltonian. -/
theorem isHamiltonian_of_deterministic_bounds {d m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) {r : ℝ} (hr : 2 * Real.sqrt d / (m : ℝ) ≤ r)
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hX_cube : ∀ v : Fin n, X v ∈ unitCube d)
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget :
      2 * sparseCellCount d m n X +
        3 * (Nat.card ((friendGraph d m).induce
          {c : Fin d → Fin m | IsDenseCell d m n X c}).ConnectedComponent : ℝ) + U <
        ((m : ℝ) ^ d) / 2) :
    (H ⊔ rggGraph d n r X).IsHamiltonian := by
  classical
  let sparse : Finset (Fin d → Fin m) := Finset.univ.filter (fun c ↦ IsSparseCell d m n X c)
  have hsparse : ∀ c : Fin d → Fin m, c ∈ sparse ↔ IsSparseCell d m n X c := fun c ↦ by
    simp [sparse]
  obtain ⟨T_bridge, F_step1, bCell, bU, bV, hT_tree, hsp_sub1, hF1_card, hb_cell, hb_verts,
    hb_adj, hb_inj⟩ := exists_bridge_tree hn H X hunlinked hbudget sparse hsparse
  let C_star : Finset (Fin d → Fin m) := sparse.filter (fun c ↦ (cellVerts d m n X c).Nonempty)
  have hC_sub : C_star ⊆ sparse := Finset.filter_subset _ _
  have hm_pos : 0 < m := by omega
  have hP_all : ∀ s : Fin d → Fin m, ∃ Ps : List (Fin n),
      (cellVerts d m n X s).Nonempty → Ps ≠ [] ∧ Ps.Nodup ∧
        (∀ w : Fin n, w ∈ Ps ↔ w ∈ cellVerts d m n X s) ∧
        (∀ k : Fin (Ps.length - 1),
          (rggGraph d n r X).Adj (Ps.get ⟨k.val, by omega⟩) (Ps.get ⟨k.val + 1, by omega⟩)) :=
    fun s ↦ if hs : (cellVerts d m n X s).Nonempty then
      let ⟨Ps, hPs⟩ := exists_sparse_cell_path hm_pos hr X s hs; ⟨Ps, fun _ ↦ hPs⟩
    else ⟨[], fun h ↦ False.elim (hs h)⟩
  choose P hP_raw using hP_all
  have hP_spec : ∀ s ∈ C_star, P s ≠ [] ∧ (P s).Nodup ∧
      (∀ w : Fin n, w ∈ P s ↔ w ∈ cellVerts d m n X s) ∧
      (∀ k : Fin ((P s).length - 1),
        (rggGraph d n r X).Adj ((P s).get ⟨k.val, by omega⟩)
          ((P s).get ⟨k.val + 1, by omega⟩)) := fun s hs ↦ hP_raw s (Finset.mem_filter.mp hs).2
  have hP_ne : ∀ s ∈ C_star, P s ≠ [] := fun s hs ↦ (hP_spec s hs).1
  obtain ⟨F_final, host, ax, ay, _, _, hhost_mem, hhost_inj, haxy_mem, haxy_adj⟩ :=
    exists_absorber_hosts hn H X hunlinked hbudget sparse F_step1 hsparse hF1_card P C_star
      hC_sub hP_ne C_star (Finset.Subset.refl C_star)
  have hhost_dense : ∀ s ∈ C_star, IsDenseCell d m n X (host s) := fun s hs ↦ by
    rw [isDenseCell_iff_not_isSparseCell, ← hsparse]
    exact fun hsp ↦ (Finset.mem_sdiff.mp (hhost_mem s hs)).2 (hsp_sub1 hsp)
  obtain ⟨L, hL_cyc, hL_mem, hL_bridge, hL_host⟩ :=
    exists_dense_component_cycles hm_pos hr H X T_bridge F_step1 bCell bU bV hb_cell hb_verts
      hb_inj C_star F_final host ax ay hhost_mem hhost_inj haxy_mem hhost_dense
  let R : Finset (Sym2 (Fin n)) := C_star.image (fun s ↦ s(ax s, ay s))
  obtain ⟨L_dense, hLd_cyc, hLd_mem, hLd_R⟩ :=
    exists_cycleList_of_tree_of_cycles hT_tree L hL_cyc
      (fun k₁ k₂ hne w hw₁ hw₂ ↦ by
        obtain ⟨c₁, hc₁⟩ := (hL_mem k₁ w).mp hw₁; obtain ⟨c₂, hc₂⟩ := (hL_mem k₂ w).mp hw₂
        have heq_sub : c₁.1 = c₂.1 := Subtype.ext (cell_eq_of_mem_cellVerts X hc₁ hc₂)
        exact hne (c₁.2.symm.trans (heq_sub ▸ c₂.2)))
      bU bV hL_bridge
      (fun {k₁ k₂} hadj ↦ ⟨Or.inl (hb_adj hadj).1, Or.inl (hb_adj hadj).2⟩)
      (fun k k₁ k₂ hadj₁ hadj₂ hne heq ↦ by
        have hcell := cell_eq_of_sym2_eq X (hb_verts hadj₁).1 (hb_verts hadj₂).1
          (hb_verts hadj₂).2.1 heq
        exact hne (hb_inj hadj₁ hadj₂ hcell).2)
      R
      (fun e heR k₁ k₂ hadj heq ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp heR
        have hcell := cell_eq_of_sym2_eq X (haxy_mem s hs).1 (hb_verts hadj).1
          (hb_verts hadj).2.1 heq
        exact (Finset.mem_sdiff.mp (hhost_mem s hs)).2 (hcell ▸ (hb_cell hadj).1))
  obtain ⟨L_fin, hLf_cyc, hLf_mem⟩ :=
    exists_cycleList_of_absorbers hLd_cyc C_star ax ay P
      (fun s hs ↦ hLd_R s(ax s, ay s) (Finset.mem_image_of_mem _ hs) (hL_host hs))
      (fun s₁ hs₁ s₂ hs₂ hne heq ↦ hne (hhost_inj s₁ hs₁ s₂ hs₂
        (cell_eq_of_sym2_eq X (haxy_mem s₁ hs₁).1 (haxy_mem s₂ hs₂).1 (haxy_mem s₂ hs₂).2.1 heq)))
      hP_ne (fun s hs ↦ (hP_spec s hs).2.1)
      (fun s hs w hwP hwLd ↦ by
        have hws : w ∈ cellVerts d m n X s := ((hP_spec s hs).2.2.1 w).mp hwP
        obtain ⟨k, hwk⟩ := (hLd_mem w).mp hwLd; obtain ⟨c, hwc⟩ := (hL_mem k w).mp hwk
        have hsc : s = c.1.1 := cell_eq_of_mem_cellVerts X hws hwc
        exact (isDenseCell_iff_not_isSparseCell d m n X c.1.1).mp c.1.2
          ((hsparse c.1.1).mp (hsc ▸ hC_sub hs)))
      (fun s₁ hs₁ s₂ hs₂ hne w hw₁ hw₂ ↦ hne (cell_eq_of_mem_cellVerts X
        (((hP_spec s₁ hs₁).2.2.1 w).mp hw₁) (((hP_spec s₂ hs₂).2.2.1 w).mp hw₂)))
      (fun s hs j ↦ Or.inr ((hP_spec s hs).2.2.2 j))
      (fun s hs ↦ Or.inl (haxy_adj s hs).1)
      (fun s hs ↦ Or.inl (haxy_adj s hs).2)
  refine isHamiltonian_of_isCycleList hLf_cyc fun v ↦ ?_
  have hv_union : X v ∈ ⋃ c : Fin d → Fin m, cellSet d m c := by
    rw [iUnion_cellSet_eq_unitCube d m hm_pos]; exact hX_cube v
  obtain ⟨c, hvc⟩ := Set.mem_iUnion.mp hv_union
  have hvc_verts : v ∈ cellVerts d m n X c := (mem_cellVerts_iff X c v).mpr hvc
  rw [hLf_mem]
  by_cases hc_d : IsDenseCell d m n X c
  · left; rw [hLd_mem]
    refine ⟨(denseFriendGraph d m n X).connectedComponentMk ⟨c, hc_d⟩, ?_⟩
    rw [hL_mem]; exact ⟨⟨⟨c, hc_d⟩, rfl⟩, hvc_verts⟩
  · right
    have hc_sp : c ∈ sparse := (hsparse c).mpr
      (not_not.mp ((not_iff_not.mpr (isDenseCell_iff_not_isSparseCell d m n X c)).mp hc_d))
    have hc_C : c ∈ C_star := Finset.mem_filter.mpr ⟨hc_sp, ⟨v, hvc_verts⟩⟩
    exact ⟨c, hc_C, ((hP_spec c hc_C).2.2.1 v).mpr hvc_verts⟩

/-- Deterministic sufficient condition for Hamiltonicity of `H ⊔ rggGraph d n r X` solely in terms
of `sparseCellCount` and the `{u, v}`-unlinked cell upper bound `U`, eliminating the dense-cell
component count via `card_connectedComponents_le`. -/
theorem isHamiltonian_of_sparse_and_unlinked_bounds {d m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn : 1 ≤ n) {r : ℝ} (hr : 2 * Real.sqrt d / (m : ℝ) ≤ r)
    (H : _root_.SimpleGraph (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hX_cube : ∀ v : Fin n, X v ∈ unitCube d)
    {U : ℝ}
    (hunlinked : ∀ u v : Fin n,
      (Set.ncard {c : Fin d → Fin m | ¬ IsLinkedCell H X u v c} : ℝ) ≤ U)
    (hbudget :
      (2 + 3 * (2 ^ d : ℝ)) * sparseCellCount d m n X +
        6 * (m : ℝ) ^ (d - 1) + U < ((m : ℝ) ^ d) / 2) :
    (H ⊔ rggGraph d n r X).IsHamiltonian := by
  classical
  let dense : Finset (Fin d → Fin m) :=
    Finset.univ.filter (fun c ↦ IsDenseCell d m n X c)
  have hset : (dense : Set (Fin d → Fin m)) = {c : Fin d → Fin m | IsDenseCell d m n X c} := by
    ext c; simp [dense]
  have hcomp := card_connectedComponents_le hd hm (G := friendGraph d m)
    (fun c₁ c₂ ↦ by rw [friendGraph_adj, areFriends_iff]) dense
  have hcard_eq :
      Nat.card ((friendGraph d m).induce (dense : Set (Fin d → Fin m))).ConnectedComponent =
        Nat.card ((friendGraph d m).induce
          {c : Fin d → Fin m | IsDenseCell d m n X c}).ConnectedComponent :=
    congrArg (fun s : Set (Fin d → Fin m) ↦
      Nat.card ((friendGraph d m).induce s).ConnectedComponent) hset
  have hsdiff : Finset.univ \ dense = Finset.univ.filter (fun c ↦ IsSparseCell d m n X c) := by
    ext c; simp [dense]
  rw [hcard_eq, hsdiff, ← sparseCellCount_def d m n X] at hcomp
  exact isHamiltonian_of_deterministic_bounds hm hn hr H X hX_cube hunlinked (by linarith)

end Step4Assembly

end Papers.arxiv_2102_02321
