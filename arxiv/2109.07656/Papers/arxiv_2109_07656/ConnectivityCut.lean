module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.Defs
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Mathlib.Data.Matrix.Mul

import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianEigenvector
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminary Spectral Identities and Vertex-Cut Structure for `arXiv:2109.07656`

This module formalizes the preliminary signless Laplacian eigenvector identities, the edge-count
upper bound on the signless Laplacian spectral radius, the general vertex-cut partition and
clique-join embedding for non-$k$-connected graphs of minimum degree at least $\delta$, the
edge-count sufficient condition for $k$-vertex-connectedness up to subgraphs of $A(n, k, \delta)$,
and the classification of minimum-degree-$\delta$ subgraphs of $A(n, k, \delta)$ as edge deletions
inside $E(Y \cup Z)$ from Zhang, Feng, Liu, and Zhang ("The $Q$-index and connectivity of graphs",
`arXiv:2109.07656v1`). All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Coordinatewise eigenvector equations and Das-type spectral upper bound -/

section EigenvecAndDasBound

/-- Coordinatewise signless Laplacian eigenvector equation at the spectral radius:
`(q(G) - d(i)) z_i = ∑_{j ∈ N(i)} z_j`. -/
theorem signlessLap_eigenvec_sub_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℝ}
    (hz : G.signlessLapMatrix ℝ *ᵥ z = G.signlessLapSpectralRadius • z) (i : V) :
    (G.signlessLapSpectralRadius - (G.degree i : ℝ)) * z i =
      ∑ j ∈ G.neighborFinset i, z j :=
  G.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hz i

/-- Two-vertex difference identity for an eigenvector `z` of the signless Laplacian matrix at the
signless Laplacian spectral radius. -/
theorem lemma21 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℝ}
    (hz : G.signlessLapMatrix ℝ *ᵥ z = G.signlessLapSpectralRadius • z) (i j : V) :
    (G.signlessLapSpectralRadius - (G.degree i : ℝ)) * (z i - z j) =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) * z j +
        ∑ k ∈ G.neighborFinset i \ G.neighborFinset j, z k -
        ∑ l ∈ G.neighborFinset j \ G.neighborFinset i, z l :=
  G.signlessLapMatrix_mulVec_eq_smul_diff_apply hz i j

/-- Upper bound on the signless Laplacian spectral radius in terms of vertex count and edge count:
`q(G) ≤ 2m / (n - 1) + n - 2` for every finite graph on at least `2` vertices. -/
theorem lemma22 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 :=
  G.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add hn

end EigenvecAndDasBound

/-! ### General vertex-cut partition and clique-join embedding -/

section VertexCutDecomposition

/-- Equivalence `V ≃ Fin s ⊕ (Fin a ⊕ Fin b)` induced by a pairwise disjoint three-part partition
`S ∪ C₁ ∪ C₂ = Finset.univ` of `V` with cardinalities `s`, `a`, and `b`. -/
private noncomputable def partitionThreeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {S C₁ C₂ : Finset V} {s a b : ℕ}
    (hSC₁ : Disjoint S C₁) (hSC₂ : Disjoint S C₂) (hC₁C₂ : Disjoint C₁ C₂)
    (hunion : S ∪ C₁ ∪ C₂ = Finset.univ)
    (hs : S.card = s) (ha : C₁.card = a) (hb : C₂.card = b) :
    V ≃ Fin s ⊕ (Fin a ⊕ Fin b) :=
  let eS : S ≃ Fin s := S.equivFinOfCardEq hs
  let eC₁ : C₁ ≃ Fin a := C₁.equivFinOfCardEq ha
  let eC₂ : C₂ ≃ Fin b := C₂.equivFinOfCardEq hb
  have hmemC₂ : ∀ v : V, v ∉ S → v ∉ C₁ → v ∈ C₂ := fun v hvS hvC₁ ↦ by
    have hv : v ∈ S ∪ C₁ ∪ C₂ := hunion.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvSC₁ | hvC₂
    · rcases Finset.mem_union.mp hvSC₁ with h | h
      · exact False.elim (hvS h)
      · exact False.elim (hvC₁ h)
    · exact hvC₂
  { toFun := fun v ↦
      if hvS : v ∈ S then .inl (eS ⟨v, hvS⟩)
      else if hvC₁ : v ∈ C₁ then .inr (.inl (eC₁ ⟨v, hvC₁⟩))
      else .inr (.inr (eC₂ ⟨v, hmemC₂ v hvS hvC₁⟩))
    invFun := fun
      | .inl i => (eS.symm i).1
      | .inr (.inl i) => (eC₁.symm i).1
      | .inr (.inr i) => (eC₂.symm i).1
    left_inv := fun v ↦ by
      by_cases hvS : v ∈ S
      · simp [hvS]
      · by_cases hvC₁ : v ∈ C₁
        · simp [hvS, hvC₁]
        · simp [hvS, hvC₁]
    right_inv := fun
      | .inl i => by
        have hi : (eS.symm i).1 ∈ S := (eS.symm i).2
        simp [hi]
      | .inr (.inl i) => by
        have hiC₁ : (eC₁.symm i).1 ∈ C₁ := (eC₁.symm i).2
        have hiS : (eC₁.symm i).1 ∉ S := Finset.disjoint_right.mp hSC₁ hiC₁
        simp [hiS, hiC₁]
      | .inr (.inr i) => by
        have hiC₂ : (eC₂.symm i).1 ∈ C₂ := (eC₂.symm i).2
        have hiS : (eC₂.symm i).1 ∉ S := Finset.disjoint_right.mp hSC₂ hiC₂
        have hiC₁ : (eC₂.symm i).1 ∉ C₁ := Finset.disjoint_right.mp hC₁C₂ hiC₂
        simp [hiS, hiC₁] }

private theorem partitionThreeEquiv_symm_inr_inl_mem {V : Type*} [Fintype V] [DecidableEq V]
    {S C₁ C₂ : Finset V} {s a b : ℕ}
    (hSC₁ : Disjoint S C₁) (hSC₂ : Disjoint S C₂) (hC₁C₂ : Disjoint C₁ C₂)
    (hunion : S ∪ C₁ ∪ C₂ = Finset.univ)
    (hs : S.card = s) (ha : C₁.card = a) (hb : C₂.card = b) (i : Fin a) :
    (partitionThreeEquiv hSC₁ hSC₂ hC₁C₂ hunion hs ha hb).symm (.inr (.inl i)) ∈ C₁ :=
  ((C₁.equivFinOfCardEq ha).symm i).2

private theorem partitionThreeEquiv_symm_inr_inr_mem {V : Type*} [Fintype V] [DecidableEq V]
    {S C₁ C₂ : Finset V} {s a b : ℕ}
    (hSC₁ : Disjoint S C₁) (hSC₂ : Disjoint S C₂) (hC₁C₂ : Disjoint C₁ C₂)
    (hunion : S ∪ C₁ ∪ C₂ = Finset.univ)
    (hs : S.card = s) (ha : C₁.card = a) (hb : C₂.card = b) (i : Fin b) :
    (partitionThreeEquiv hSC₁ hSC₂ hC₁C₂ hunion hs ha hb).symm (.inr (.inr i)) ∈ C₂ :=
  ((C₂.equivFinOfCardEq hb).symm i).2

/-- A three-part vertex partition `S ∪ C₁ ∪ C₂ = Finset.univ` with no edges between `C₁` and `C₂`
embeds `G` as a spanning subgraph of `K_s ∨ (K_a ∪ K_b)`. -/
private theorem exists_le_join_sum_of_partition_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S C₁ C₂ : Finset V} {s a b : ℕ}
    (hSC₁ : Disjoint S C₁) (hSC₂ : Disjoint S C₂) (hC₁C₂ : Disjoint C₁ C₂)
    (hunion : S ∪ C₁ ∪ C₂ = Finset.univ)
    (hs : S.card = s) (ha : C₁.card = a) (hb : C₂.card = b)
    (hno_adj : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) :
    ∃ H ≤ (⊤ : SimpleGraph (Fin s)).join ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))),
      Nonempty (G ≃g H) := by
  let e := partitionThreeEquiv hSC₁ hSC₂ hC₁C₂ hunion hs ha hb
  refine ⟨G.comap e.symm, ?_, ⟨{ e with map_rel_iff' := fun {u v} ↦ by simp }⟩⟩
  intro x y hadj
  have hxy : x ≠ y := fun h ↦ G.ne_of_adj hadj (congrArg e.symm h)
  rcases x with u | u | u <;> rcases y with v | v | v
  · simp only [join_adj_inl, top_adj]; exact fun h ↦ hxy (congrArg Sum.inl h)
  · exact join_adj_inl_inr u (Sum.inl v)
  · exact join_adj_inl_inr u (Sum.inr v)
  · exact join_adj_inr_inl (Sum.inl u) v
  · simp only [join_adj_inr, sum_adj_inl, top_adj]
    exact fun h ↦ hxy (congrArg (fun z ↦ Sum.inr (Sum.inl z)) h)
  · exfalso
    exact hno_adj _ (partitionThreeEquiv_symm_inr_inl_mem hSC₁ hSC₂ hC₁C₂ hunion hs ha hb u)
      _ (partitionThreeEquiv_symm_inr_inr_mem hSC₁ hSC₂ hC₁C₂ hunion hs ha hb v) hadj
  · exact join_adj_inr_inl (Sum.inr u) v
  · exfalso
    exact hno_adj _ (partitionThreeEquiv_symm_inr_inl_mem hSC₁ hSC₂ hC₁C₂ hunion hs ha hb v)
      _ (partitionThreeEquiv_symm_inr_inr_mem hSC₁ hSC₂ hC₁C₂ hunion hs ha hb u) hadj.symm
  · simp only [join_adj_inr, sum_adj_inr, top_adj]
    exact fun h ↦ hxy (congrArg (fun z ↦ Sum.inr (Sum.inr z)) h)

/-- Every connected graph `G` of order `n > k` and minimum degree at least `δ` that is not
`k`-vertex-connected admits a pairwise disjoint vertex partition `S ∪ C₁ ∪ C₂ = Finset.univ` into
a nonempty cut `S` of size at most `k - 1` and separated parts `C₁`, `C₂` satisfying
`δ - |S| + 1 ≤ |C₁| ≤ |C₂|` and `|E(G)| + |C₁| * |C₂| ≤ n.choose 2`. -/
theorem exists_cut_partition_of_not_isVertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k δ : ℕ}
    (hG : G.Connected) (hcard : Fintype.card V = n) (hkn : k < n)
    (hmin : δ ≤ G.minDegree) (hnot : ¬ G.IsVertexConnected k) :
    ∃ S C₁ C₂ : Finset V,
      Disjoint S C₁ ∧ Disjoint S C₂ ∧ Disjoint C₁ C₂ ∧
      S ∪ C₁ ∪ C₂ = Finset.univ ∧
      1 ≤ S.card ∧ S.card ≤ k - 1 ∧
      δ - S.card + 1 ≤ C₁.card ∧ C₁.card ≤ C₂.card ∧
      C₁.card + C₂.card = n - S.card ∧
      (∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v) ∧
      G.edgeFinset.card + C₁.card * C₂.card ≤ n.choose 2 := by
  classical
  have hencard_V : (k : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card, hcard]
    exact_mod_cast (by omega : k + 1 ≤ n)
  rw [isVertexConnected_iff, not_and, not_forall] at hnot
  obtain ⟨s, hs_not_imp⟩ := hnot hencard_V
  rw [not_imp] at hs_not_imp
  obtain ⟨hs_lt, hs_not_pre⟩ := hs_not_imp
  let S : Finset V := Finset.univ.filter (· ∈ s)
  have hS_coe : (S : Set V) = s := by ext x; simp [S]
  have hS_lt_k : S.card < k := by
    rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard] at hs_lt
    exact_mod_cast hs_lt
  have hSk : S.card ≤ k - 1 := by omega
  have hS_pos : 1 ≤ S.card := by
    by_contra hS0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hs_empty : s = ∅ := by rw [← hS_coe, hS_empty]; simp
    apply hs_not_pre
    intro x y
    obtain ⟨p⟩ := hG.preconnected x.1 y.1
    have liftWalk : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ sᶜ) (hb : b ∈ sᶜ),
        (G.induce sᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w ha hb
      induction w with
      | nil => exact Reachable.rfl
      | @cons a c b hadj _ ih =>
        have hc : c ∈ sᶜ := by simp [hs_empty]
        have hadj' : (G.induce sᶜ).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
        exact hadj'.reachable.trans (ih hc hb)
    exact liftWalk p x.2 y.2
  simp only [Preconnected, not_forall] at hs_not_pre
  obtain ⟨x₀, y₀, hnot_reach⟩ := hs_not_pre
  let W := ↥(sᶜ)
  let H : SimpleGraph W := G.induce sᶜ
  let compFinset : W → Finset V := fun w ↦
    (Finset.univ.filter fun u : W ↦ H.Reachable w u).map ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨w₁, -, hw₁_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset W) (fun w ↦ (compFinset w).card)
      ⟨x₀, Finset.mem_univ x₀⟩
  let C₁ : Finset V := compFinset w₁
  let C₂ : Finset V := (Finset.univ \ S) \ C₁
  have hw_sub : ∀ w : W, compFinset w ⊆ Finset.univ \ S := by
    intro w v hv
    simp only [compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, -, rfl⟩ := hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter]
    exact u.2
  have hC₁_sub : C₁ ⊆ Finset.univ \ S := hw_sub w₁
  have hC₂_sub : C₂ ⊆ Finset.univ \ S := Finset.sdiff_subset
  have hSC₁ : Disjoint S C₁ :=
    Finset.disjoint_left.mpr fun v hvS hvC₁ ↦ (Finset.mem_sdiff.mp (hC₁_sub hvC₁)).2 hvS
  have hSC₂ : Disjoint S C₂ :=
    Finset.disjoint_left.mpr fun v hvS hvC₂ ↦ (Finset.mem_sdiff.mp (hC₂_sub hvC₂)).2 hvS
  have hC₁C₂ : Disjoint C₁ C₂ := Finset.disjoint_sdiff
  have hC₁_union_C₂ : C₁ ∪ C₂ = Finset.univ \ S := Finset.union_sdiff_of_subset hC₁_sub
  have hunion : S ∪ C₁ ∪ C₂ = Finset.univ := by
    rw [Finset.union_assoc, hC₁_union_C₂, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hC_sum : C₁.card + C₂.card = n - S.card := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, hcard] at hsdiff
    rw [← Finset.card_union_of_disjoint hC₁C₂, hC₁_union_C₂]
    omega
  have hw₂_exists : ∃ w₂ : W, ¬ H.Reachable w₁ w₂ := by
    by_cases hwx : H.Reachable w₁ x₀
    · refine ⟨y₀, fun hwy ↦ hnot_reach (hwx.symm.trans hwy)⟩
    · exact ⟨x₀, hwx⟩
  obtain ⟨w₂, hw₂_unreach⟩ := hw₂_exists
  have hw₂_sub_C₂ : compFinset w₂ ⊆ C₂ := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨hw_sub w₂ hv, fun hvC₁ ↦ ?_⟩
    simp only [C₁, compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv hvC₁
    obtain ⟨u₂, hu₂, rfl⟩ := hv
    obtain ⟨u₁, hu₁, hu_eq⟩ := hvC₁
    have hEq : u₁ = u₂ := Subtype.ext hu_eq
    exact hw₂_unreach (hu₁.trans (hEq ▸ hu₂.symm))
  have hC₁_le_C₂ : C₁.card ≤ C₂.card :=
    (hw₁_min w₂ (Finset.mem_univ w₂)).trans (Finset.card_le_card hw₂_sub_C₂)
  have hno_adj : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
    intro u hu v hv hadj
    simp only [C₁, compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    obtain ⟨u', hu'_reach, rfl⟩ := hu
    have hv_not_S : v ∉ S := (Finset.mem_sdiff.mp (hC₂_sub hv)).2
    have hv_not_s : v ∉ s := by rw [← hS_coe]; exact hv_not_S
    let v' : W := ⟨v, hv_not_s⟩
    have hv'_reach : H.Reachable w₁ v' := hu'_reach.trans (Adj.reachable hadj)
    have hv_mem_C₁ : v ∈ C₁ := by
      simp only [C₁, compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v', hv'_reach, rfl⟩
    exact (Finset.mem_sdiff.mp hv).2 hv_mem_C₁
  have hw₁_mem : w₁.1 ∈ C₁ := by
    simp only [C₁, compFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w₁, Reachable.rfl, rfl⟩
  have hnb_sub : G.neighborFinset w₁.1 ⊆ C₁.erase w₁.1 ∪ S := by
    intro z hz
    rw [mem_neighborFinset] at hz
    have hne : z ≠ w₁.1 := (G.ne_of_adj hz).symm
    by_cases hzS : z ∈ S
    · exact Finset.mem_union_right _ hzS
    · have hz_univ : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
      rw [← hC₁_union_C₂, Finset.mem_union] at hz_univ
      rcases hz_univ with hzC₁ | hzC₂
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hzC₁⟩)
      · exact False.elim (hno_adj w₁.1 hw₁_mem z hzC₂ hz)
  have hC₁_pos : 1 ≤ C₁.card := Finset.card_pos.mpr ⟨w₁.1, hw₁_mem⟩
  have hdeg_le : δ ≤ C₁.card - 1 + S.card := by
    calc δ ≤ G.minDegree := hmin
      _ ≤ G.degree w₁.1 := G.minDegree_le_degree w₁.1
      _ = (G.neighborFinset w₁.1).card := (G.card_neighborFinset_eq_degree w₁.1).symm
      _ ≤ (C₁.erase w₁.1 ∪ S).card := Finset.card_le_card hnb_sub
      _ ≤ (C₁.erase w₁.1).card + S.card := Finset.card_union_le _ _
      _ = C₁.card - 1 + S.card := by rw [Finset.card_erase_of_mem hw₁_mem]
  have hC₁_ge : δ - S.card + 1 ≤ C₁.card := by omega
  let M : Finset (Sym2 V) := (C₁ ×ˢ C₂).image fun p ↦ s(p.1, p.2)
  have hM_card : M.card = C₁.card * C₂.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hC₁C₂ h₁.1 h₂.2)
  have hM_sub_top : M ⊆ (⊤ : SimpleGraph V).edgeFinset := by
    intro e he
    simp only [M, Finset.mem_image, Finset.mem_product] at he
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := he
    rw [mem_edgeFinset, mem_edgeSet, top_adj]
    exact fun h ↦ Finset.disjoint_left.mp hC₁C₂ hu (h ▸ hv)
  have hG_sub_top : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    edgeFinset_mono le_top
  have hdisj_GM : Disjoint G.edgeFinset M := by
    rw [Finset.disjoint_right]
    intro e heM heG
    simp only [M, Finset.mem_image, Finset.mem_product] at heM
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := heM
    rw [mem_edgeFinset, mem_edgeSet] at heG
    exact hno_adj u hu v hv heG
  have hedge : G.edgeFinset.card + C₁.card * C₂.card ≤ n.choose 2 := by
    calc G.edgeFinset.card + C₁.card * C₂.card
        = G.edgeFinset.card + M.card := by rw [hM_card]
      _ = (G.edgeFinset ∪ M).card := (Finset.card_union_of_disjoint hdisj_GM).symm
      _ ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
          Finset.card_le_card (Finset.union_subset hG_sub_top hM_sub_top)
      _ = (Fintype.card V).choose 2 := card_edgeFinset_top_eq_card_choose_two
      _ = n.choose 2 := by rw [hcard]
  exact ⟨S, C₁, C₂, hSC₁, hSC₂, hC₁C₂, hunion, hS_pos, hSk, hC₁_ge, hC₁_le_C₂, hC_sum,
    hno_adj, hedge⟩

/-- Every connected graph `G` of order `n > k` and minimum degree at least `δ ≥ k` that is not
`k`-vertex-connected embeds as a spanning subgraph of
`K_{k-1} ∨ (K_a ∪ K_{n - k + 1 - a})` for some `a` satisfying `δ - k + 2 ≤ a`,
`2 * a ≤ n - k + 1`, `2 * a ≤ n - 1`, and `a ≤ n - δ - 1`. -/
theorem exists_le_join_sum_of_not_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k δ : ℕ}
    (hG : G.Connected) (hcard : Fintype.card V = n) (hkδ : k ≤ δ) (hkn : k < n)
    (hmin : δ ≤ G.minDegree) (hnot : ¬ G.IsVertexConnected k) :
    ∃ a : ℕ, δ - k + 2 ≤ a ∧ 2 * a ≤ n - k + 1 ∧ 2 * a ≤ n - 1 ∧ a ≤ n - δ - 1 ∧
      ∃ H ≤ (⊤ : SimpleGraph (Fin (k - 1))).join
        ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin (n - k + 1 - a)))),
        Nonempty (G ≃g H) := by
  classical
  obtain ⟨S, C₁, C₂, hSC₁, hSC₂, hC₁C₂, hunion, hS_pos, hSk, hC₁_ge, hC₁_le_C₂, hC_sum,
    hno_adj, -⟩ := exists_cut_partition_of_not_isVertexConnected hG hcard hkn hmin hnot
  have hsub_le : k - 1 - S.card ≤ C₂.card := by omega
  obtain ⟨T, hTC₂, hTcard⟩ := Finset.exists_subset_card_eq hsub_le
  let S' : Finset V := S ∪ T
  let C₂' : Finset V := C₂ \ T
  have hST : Disjoint S T := Disjoint.mono_right hTC₂ hSC₂
  have hS'_card : S'.card = k - 1 := by
    rw [Finset.card_union_of_disjoint hST, hTcard]; omega
  have hC₂'_card : C₂'.card = C₂.card - (k - 1 - S.card) := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hTC₂
    rw [hTcard] at hsdiff
    dsimp [C₂']; omega
  have hS'C₁ : Disjoint S' C₁ :=
    Finset.disjoint_union_left.mpr ⟨hSC₁, Disjoint.mono_left hTC₂ hC₁C₂.symm⟩
  have hS'C₂' : Disjoint S' C₂' :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono_right Finset.sdiff_subset hSC₂, Finset.disjoint_sdiff⟩
  have hC₁C₂' : Disjoint C₁ C₂' := Disjoint.mono_right Finset.sdiff_subset hC₁C₂
  have hunion' : S' ∪ C₁ ∪ C₂' = Finset.univ := by
    ext v
    have hv := hunion.symm ▸ Finset.mem_univ v
    simp only [S', C₂', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true] at hv ⊢
    by_cases hvT : v ∈ T
    · exact Or.inl (Or.inl (Or.inr hvT))
    · rcases hv with (hvS | hvC₁) | hvC₂
      · exact Or.inl (Or.inl (Or.inl hvS))
      · exact Or.inl (Or.inr hvC₁)
      · exact Or.inr ⟨hvC₂, hvT⟩
  have hno_adj' : ∀ u ∈ C₁, ∀ v ∈ C₂', ¬ G.Adj u v :=
    fun u hu v hv ↦ hno_adj u hu v (Finset.sdiff_subset hv)
  have hC₁_lb : δ - k + 2 ≤ C₁.card := by omega
  have hC₂'_lb : δ - k + 2 ≤ C₂'.card := by omega
  have hsum' : C₁.card + C₂'.card = n - k + 1 := by omega
  by_cases hle : C₁.card ≤ C₂'.card
  · refine ⟨C₁.card, hC₁_lb, by omega, by omega, by omega, ?_⟩
    exact exists_le_join_sum_of_partition_eq hS'C₁ hS'C₂' hC₁C₂' hunion'
      hS'_card rfl (by omega) hno_adj'
  · have hunion_swap : S' ∪ C₂' ∪ C₁ = Finset.univ := by
      rw [Finset.union_assoc, Finset.union_comm C₂' C₁, ← Finset.union_assoc, hunion']
    refine ⟨C₂'.card, hC₂'_lb, by omega, by omega, by omega, ?_⟩
    exact exists_le_join_sum_of_partition_eq hS'C₂' hS'C₁ hC₁C₂'.symm hunion_swap
      hS'_card rfl (by omega) (fun u hu v hv hadj ↦ hno_adj' v hv u hu hadj.symm)

end VertexCutDecomposition

/-! ### Edge-count sufficient condition for `k`-vertex-connectedness -/

section EdgeCountSufficiency

/-- Edge-count sufficient condition for `k`-vertex-connectedness under minimum degree at least `δ`:
if `G` is connected of order `n ≥ 2δ - k + 5` with `δ(G) ≥ δ ≥ k ≥ 2` and
`|E(G)| > n(n - 1)/2 - (δ - k + 3)(n - δ - 2)`, then `G` is `k`-vertex-connected or isomorphic
to a spanning subgraph of `extGraphA n k δ`. -/
theorem lemma23_of_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hG : G.Connected) (hcard : Fintype.card V = n)
    (hk : 2 ≤ k) (hkδ : k ≤ δ) (hn : 2 * δ - k + 5 ≤ n)
    (hmin : δ ≤ G.minDegree)
    (hm : (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) -
        ((δ : ℝ) - (k : ℝ) + 3) * ((n : ℝ) - (δ : ℝ) - 2) <
      (G.edgeFinset.card : ℝ)) :
    G.IsVertexConnected k ∨ ∃ H ≤ extGraphA n k δ, Nonempty (G ≃g H) := by
  classical
  by_cases hconn : G.IsVertexConnected k
  · exact Or.inl hconn
  · refine Or.inr ?_
    have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
    have hkn : k < n := by omega
    have hδn : δ + 2 ≤ n := by omega
    obtain ⟨S, C₁, C₂, hSC₁, hSC₂, hC₁C₂, hunion, hS_pos, hSk, hC₁_ge, hC₁_le_C₂, hC_sum,
      hno_adj, hedge⟩ := exists_cut_partition_of_not_isVertexConnected hG hcard hkn hmin hconn
    have hC₁_le : C₁.card ≤ δ - k + 2 := by
      by_contra hlt
      have hge3 : δ - k + 3 ≤ C₁.card := by omega
      have hprod_nat : (δ - k + 3) * (n - δ - 2) ≤ C₁.card * C₂.card := by
        set c₁ : ℤ := (C₁.card : ℤ)
        set c₂ : ℤ := (C₂.card : ℤ)
        set a₃ : ℤ := ((δ - k + 3 : ℕ) : ℤ)
        have hc₁_ge : a₃ ≤ c₁ := by dsimp [a₃, c₁]; exact_mod_cast hge3
        have hc₂_ge : c₁ ≤ c₂ := by dsimp [c₁, c₂]; exact_mod_cast hC₁_le_C₂
        have ha₃_nonneg : 0 ≤ a₃ := by dsimp [a₃]; omega
        have hsum_ge : ((n - δ - 2 : ℕ) : ℤ) ≤ c₁ + c₂ - a₃ := by
          dsimp [c₁, c₂, a₃]; omega
        have hquad : a₃ * (c₁ + c₂ - a₃) ≤ c₁ * c₂ := by
          have h0 : 0 ≤ (c₁ - a₃) * (c₂ - a₃) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hmul_le : a₃ * ((n - δ - 2 : ℕ) : ℤ) ≤ a₃ * (c₁ + c₂ - a₃) :=
          mul_le_mul_of_nonneg_left hsum_ge ha₃_nonneg
        have htotal : (((δ - k + 3) * (n - δ - 2) : ℕ) : ℤ) ≤ ((C₁.card * C₂.card : ℕ) : ℤ) := by
          simpa [Nat.cast_mul, c₁, c₂, a₃] using hmul_le.trans hquad
        exact_mod_cast htotal
      have hedge_nat : G.edgeFinset.card + (δ - k + 3) * (n - δ - 2) ≤ n.choose 2 :=
        (Nat.add_le_add_left hprod_nat _).trans hedge
      have hedge_real : (G.edgeFinset.card : ℝ) +
          ((δ - k + 3 : ℕ) : ℝ) * ((n - δ - 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by
        exact_mod_cast hedge_nat
      have hchoose_two : (n.choose 2 : ℝ) = (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
        have hmul2 : n.choose 2 * 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
        have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
          congrArg Nat.cast hmul2
        rw [Nat.cast_mul, Nat.cast_two, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one] at hcast
        linarith
      have hcast1 : ((δ - k + 3 : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) + 3 := by
        have : ((δ - k + 3 : ℕ) : ℝ) = ((δ - k : ℕ) : ℝ) + 3 := by push_cast; ring
        rw [this, Nat.cast_sub hkδ]
      have hcast2 : ((n - δ - 2 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) - 2 := by
        have h1 : n - δ - 2 = n - (δ + 2) := rfl
        rw [h1, Nat.cast_sub hδn]
        push_cast; ring
      rw [hcast1, hcast2, hchoose_two] at hedge_real
      linarith
    have hC₁_eq : C₁.card = δ - k + 2 := by omega
    have hS_eq : S.card = k - 1 := by omega
    have hC₂_eq : C₂.card = n - δ - 1 := by
      have := hk1; omega
    rw [extGraphA_def]
    exact exists_le_join_sum_of_partition_eq hSC₁ hSC₂ hC₁C₂ hunion hS_eq hC₁_eq hC₂_eq hno_adj

/-- Edge-count sufficient condition for `k`-vertex-connectedness of a connected graph `G` of order
`n ≥ 2δ - k + 5` and minimum degree `δ(G) = δ ≥ k ≥ 2`: if
`|E(G)| > n(n - 1)/2 - (δ - k + 3)(n - δ - 2)`, then `G` is `k`-vertex-connected or isomorphic
to a spanning subgraph of `extGraphA n k δ`. -/
theorem lemma23 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hG : G.Connected) (hcard : Fintype.card V = n)
    (hk : 2 ≤ k) (hkδ : k ≤ δ) (hn : 2 * δ - k + 5 ≤ n)
    (hmin : G.minDegree = δ)
    (hm : (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) -
        ((δ : ℝ) - (k : ℝ) + 3) * ((n : ℝ) - (δ : ℝ) - 2) <
      (G.edgeFinset.card : ℝ)) :
    G.IsVertexConnected k ∨ ∃ H ≤ extGraphA n k δ, Nonempty (G ≃g H) :=
  lemma23_of_le_minDegree hG hcard hk hkδ hn hmin.ge hm

end EdgeCountSufficiency

/-! ### Classification of minimum-degree-`δ` subgraphs of `A(n, k, δ)` as `yzEdges` deletions -/

section SubgraphDeleteEdges

/-- Every spanning subgraph `H ≤ extGraphA n k δ` in which every vertex of `vertX n k δ` has degree
at least `δ` is obtained from `extGraphA n k δ` by deleting a subset `E' ⊆ yzEdges n k δ`. -/
theorem exists_subset_yzEdges_eq_deleteEdges_of_le_extGraphA {n k δ : ℕ}
    (hk : 1 ≤ k) (hkδ : k ≤ δ) {H : SimpleGraph (ExtVert n k δ)} [DecidableRel H.Adj]
    (hHA : H ≤ extGraphA n k δ) (hdeg : ∀ x ∈ vertX n k δ, δ ≤ H.degree x) :
    ∃ E' ⊆ yzEdges n k δ,
      H = (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ))) := by
  let E' : Finset (Sym2 (ExtVert n k δ)) := (extGraphA n k δ).edgeFinset \ H.edgeFinset
  have hsub : E' ⊆ yzEdges n k δ := by
    intro e he
    rw [Finset.mem_sdiff] at he
    refine mem_yzEdges_iff.mpr ⟨he.1, fun v hv ↦ ?_⟩
    rw [← notMem_vertX_iff_mem_vertYZ]
    intro hvX
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet] at he
    have hnot_deg : ∀ x y : ExtVert n k δ, x ∈ vertX n k δ →
        (extGraphA n k δ).Adj x y → ¬ H.Adj x y → False := by
      intro x y hxX hadjA hnadjH
      have hnb_sub : H.neighborFinset x ⊆ (extGraphA n k δ).neighborFinset x := by
        intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hHA hw
      have hyA : y ∈ (extGraphA n k δ).neighborFinset x := by
        rw [mem_neighborFinset]; exact hadjA
      have hyH : y ∉ H.neighborFinset x := by
        rw [mem_neighborFinset]; exact hnadjH
      have hssub : H.neighborFinset x ⊂ (extGraphA n k δ).neighborFinset x :=
        Finset.ssubset_iff_of_subset hnb_sub |>.mpr ⟨y, hyA, hyH⟩
      have hlt : H.degree x < (extGraphA n k δ).degree x := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_lt_card hssub
      rw [degree_extGraphA_vertX hk hkδ hxX] at hlt
      exact absurd (hdeg x hxX) (not_le_of_gt hlt)
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hnot_deg v b hvX he.1 he.2
    · exact hnot_deg v a hvX he.1.symm (mt Adj.symm he.2)
  refine ⟨E', hsub, ?_⟩
  ext u w
  simp only [deleteEdges_adj, Finset.mem_coe, E', Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun hH ↦ ⟨hHA hH, fun ⟨_, hnH⟩ ↦ hnH hH⟩,
    fun ⟨hA, hnot⟩ ↦ by_contra fun hnH ↦ hnot ⟨hA, hnH⟩⟩

/-- Any finite graph `G` with minimum degree at least `δ` that is isomorphic to a spanning subgraph
of `extGraphA n k δ` is isomorphic to `(extGraphA n k δ).deleteEdges (E' : Set _)` for some
`E' ⊆ yzEdges n k δ`. -/
theorem exists_subset_yzEdges_iso_deleteEdges_of_le_extGraphA {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k δ : ℕ}
    (hk : 1 ≤ k) (hkδ : k ≤ δ) (hmin : δ ≤ G.minDegree)
    (hsub : ∃ H ≤ extGraphA n k δ, Nonempty (G ≃g H)) :
    ∃ E' ⊆ yzEdges n k δ,
      Nonempty (G ≃g (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by
  classical
  obtain ⟨H, hHA, ⟨e⟩⟩ := hsub
  have hdeg : ∀ x ∈ vertX n k δ, δ ≤ H.degree x := fun x _ ↦ by
    calc δ ≤ G.minDegree := hmin
      _ = H.minDegree := e.minDegree_eq
      _ ≤ H.degree x := H.minDegree_le_degree x
  obtain ⟨E', hE', rfl⟩ := exists_subset_yzEdges_eq_deleteEdges_of_le_extGraphA hk hkδ hHA hdeg
  exact ⟨E', hE', ⟨e⟩⟩

end SubgraphDeleteEdges

end Papers.arxiv_2109_07656
