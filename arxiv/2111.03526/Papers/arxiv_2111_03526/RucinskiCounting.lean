module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.RucinskiGraph

/-!
# Subgraph Copy Finsets and Counting Bounds for Isolated-Free Graphs

Develops the finite subgraph copy family `copySubgraphs n G₀`, vertex/edge finsets
`subVertFinset`/`subEdgeFinset`, the exact indicator decomposition of `SimpleGraph.copyCount` on
`bondOpenGraph ω`, and uniform upper and gluing lower bounds for subgraph copy counting.

## Main declarations

* `copySubgraphs`, `subEdgeFinset`, `subVertFinset`, `edgeSubInd`, `edgeVerts`: finite sets of
  isomorphic subgraphs of `⊤ : SimpleGraph (Fin n)`, their edge/vertex finsets, and open-edge
  indicators.
* `copyCount_bondOpenGraph_eq_sum`: exact indicator decomposition of `copyCount` on
  `bondOpenGraph ω`.
* `card_copySubgraphs_le`, `exists_pos_mul_pow_le_card_copySubgraphs`,
  `card_filter_copySubgraphs_edge_nonempty_le`, `card_filter_copySubgraphs_two_edges_le`,
  `pulledSubgraph`, `card_edgeSet_pulledSubgraph`,
  `card_filter_copySubgraphs_pulledSubgraph_le`, `card_tuple_vertUnion_le`,
  `exists_pos_mul_pow_le_card_pair_glue`, `exists_pos_mul_pow_le_card_singleEdgePairs`:
  counting upper and lower bounds for copies of isolated-free `G₀` in `Fin n`.

## Source correspondence

* `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`
  (graph-theoretic counting estimates adapted from Ruciński 1988).

## Source notes

No source divergences.
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph
open scoped BigOperators Finset

/-! ### 1. Subgraph finsets, vertex/edge cardinalities, and `copyCount` decomposition -/

section SubgraphFinsets

/-- Finset of subgraphs `H ≤ (⊤ : SimpleGraph (Fin n))` isomorphic to `G₀`. -/
@[expose]
noncomputable def copySubgraphs (n : ℕ) {W : Type*} (G₀ : SimpleGraph W) :
    Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
  @Finset.filter _ (fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (G₀ ≃g H.coe))
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))

theorem copySubgraphs_def (n : ℕ) {W : Type*} (G₀ : SimpleGraph W) :
    copySubgraphs n G₀ =
      @Finset.filter _ (fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (G₀ ≃g H.coe))
        (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _)) := rfl

@[simp, grind =]
theorem mem_copySubgraphs {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} :
    H ∈ copySubgraphs n G₀ ↔ Nonempty (G₀ ≃g H.coe) := by
  classical
  rw [copySubgraphs_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- Finset of edges of `(⊤ : SimpleGraph (Fin n))` belonging to a subgraph `H`. -/
@[expose]
noncomputable def subEdgeFinset {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset ((⊤ : SimpleGraph (Fin n)).edgeSet) :=
  @Finset.filter _ (fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ e.1 ∈ H.edgeSet)
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))

theorem subEdgeFinset_def {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    subEdgeFinset H =
      @Finset.filter _ (fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ e.1 ∈ H.edgeSet)
        (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _)) := rfl

@[simp, grind =]
theorem mem_subEdgeFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} :
    e ∈ subEdgeFinset H ↔ e.1 ∈ H.edgeSet := by
  classical
  rw [subEdgeFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- Finset of vertices of `H : (⊤ : SimpleGraph (Fin n)).Subgraph`. -/
@[expose]
noncomputable def subVertFinset {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : Finset (Fin n) :=
  @Finset.filter _ (fun v : Fin n ↦ v ∈ H.verts) (Classical.decPred _) Finset.univ

theorem subVertFinset_def {n : ℕ} (H : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    subVertFinset H =
      @Finset.filter _ (fun v : Fin n ↦ v ∈ H.verts) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_subVertFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph} {v : Fin n} :
    v ∈ subVertFinset H ↔ v ∈ H.verts := by
  classical
  rw [subVertFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- Indicator of all edges in `E` being open in `ω`. -/
@[expose]
def edgeSubInd {n : ℕ} (E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet))
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) : ℝ :=
  if ∀ e ∈ E, ω e = true then 1 else 0

theorem edgeSubInd_def {n : ℕ} (E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet))
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    edgeSubInd E ω = if ∀ e ∈ E, ω e = true then 1 else 0 := rfl

@[simp, grind =]
theorem edgeSubInd_of_forall {n : ℕ} {E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)}
    {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool} (h : ∀ e ∈ E, ω e = true) :
    edgeSubInd E ω = 1 :=
  ite_eq_left_iff.mpr fun hno ↦ absurd h hno

@[grind =]
theorem edgeSubInd_of_not_forall {n : ℕ} {E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)}
    {ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool} (h : ¬ ∀ e ∈ E, ω e = true) :
    edgeSubInd E ω = 0 :=
  ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h

theorem edgeSubInd_nonneg {n : ℕ} (E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet))
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) : 0 ≤ edgeSubInd E ω := by
  rw [edgeSubInd_def]
  split_ifs <;> norm_num

theorem edgeSubInd_le_one {n : ℕ} (E : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet))
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) : edgeSubInd E ω ≤ 1 := by
  rw [edgeSubInd_def]
  split_ifs <;> norm_num

/-- Two-element endpoint finset of an edge `e : (⊤ : SimpleGraph (Fin n)).edgeSet`. -/
@[expose]
def edgeVerts {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) : Finset (Fin n) :=
  e.1.toFinset

theorem edgeVerts_def {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    edgeVerts e = e.1.toFinset := rfl

@[simp, grind =]
theorem mem_edgeVerts {n : ℕ} {e : (⊤ : SimpleGraph (Fin n)).edgeSet} {v : Fin n} :
    v ∈ edgeVerts e ↔ v ∈ e.1 :=
  Sym2.mem_toFinset

theorem edgeVerts_mk {n : ℕ} {a b : Fin n} (h : s(a, b) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    edgeVerts ⟨s(a, b), h⟩ = {a, b} := by
  ext v
  simp only [mem_edgeVerts, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]

theorem card_edgeVerts {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    #(edgeVerts e) = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, top_adj] at he
  rw [edgeVerts_mk _, Finset.card_pair he]

theorem card_union_edgeVerts_ge_three {n : ℕ}
    {e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet} (hne : e₁ ≠ e₂) :
    3 ≤ #(edgeVerts e₁ ∪ edgeVerts e₂) := by
  have hsub : edgeVerts e₁ ≠ edgeVerts e₂ := by
    intro heq
    apply hne
    apply Subtype.ext
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    rw [mem_edgeSet, top_adj] at he₁ he₂
    rw [edgeVerts_mk _, edgeVerts_mk _] at heq
    have ha : a = c ∨ a = d := by
      simpa using (Finset.ext_iff.mp heq a).mp (Finset.mem_insert_self a {b})
    have hb : b = c ∨ b = d := by
      simpa using (Finset.ext_iff.mp heq b).mp
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl he₁
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl he₁
  have hne_sub : ¬ (edgeVerts e₁ ⊆ edgeVerts e₂) := fun hs ↦
    hsub (Finset.eq_of_subset_of_card_le hs (by rw [card_edgeVerts, card_edgeVerts]))
  obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.mp hne_sub
  have hsub_ins : insert v (edgeVerts e₂) ⊆ edgeVerts e₁ ∪ edgeVerts e₂ :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hv1, Finset.subset_union_right⟩
  have hcard : #(insert v (edgeVerts e₂)) = 3 := by
    rw [Finset.card_insert_of_notMem hv2, card_edgeVerts]
  exact hcard ▸ Finset.card_le_card hsub_ins

theorem edgeVerts_subset_subVertFinset {n : ℕ} {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} (he : e ∈ subEdgeFinset H) :
    edgeVerts e ⊆ subVertFinset H := by
  intro v hv
  rcases e with ⟨e, _⟩
  induction e using Sym2.ind with | _ a b =>
  have hH : H.Adj a b := Subgraph.mem_edgeSet.mp (mem_subEdgeFinset.mp he)
  rw [mem_edgeVerts, Sym2.mem_iff] at hv
  rw [mem_subVertFinset]
  rcases hv with rfl | rfl
  · exact H.edge_vert hH
  · exact H.edge_vert hH.symm

theorem support_eq_verts_of_no_isolated {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hH : H ∈ copySubgraphs n G₀) : H.support = H.verts := by
  obtain ⟨iso⟩ := mem_copySubgraphs.mp hH
  refine Set.Subset.antisymm H.support_subset_verts fun v hv ↦ ?_
  obtain ⟨u, hu⟩ := hno (iso.symm ⟨v, hv⟩)
  have hadj : H.coe.Adj (iso (iso.symm ⟨v, hv⟩)) (iso u) := iso.map_rel_iff.mpr hu
  rw [iso.apply_symm_apply] at hadj
  exact ⟨(iso u).1, hadj⟩

theorem subEdgeFinset_injOn_of_no_isolated {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    Set.InjOn (subEdgeFinset (n := n)) (copySubgraphs n G₀) := by
  intro H₁ hH₁ H₂ hH₂ heq
  have hedge : H₁.edgeSet = H₂.edgeSet := by
    ext e
    by_cases htop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
    · have hmem := Finset.ext_iff.mp heq ⟨e, htop⟩
      simpa only [mem_subEdgeFinset] using hmem
    · exact ⟨fun h ↦ absurd (H₁.edgeSet_subset h) htop, fun h ↦ absurd (H₂.edgeSet_subset h) htop⟩
  have hadj : H₁.Adj = H₂.Adj := by
    ext u v
    rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hedge]
  refine Subgraph.ext ?_ hadj
  rw [← support_eq_verts_of_no_isolated hno (Finset.mem_coe.mp hH₁),
    ← support_eq_verts_of_no_isolated hno (Finset.mem_coe.mp hH₂)]
  ext v
  simp only [Subgraph.mem_support, hadj]

theorem card_subEdgeFinset {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : H ∈ copySubgraphs n G₀) :
    #(subEdgeFinset H) = Nat.card G₀.edgeSet := by
  classical
  obtain ⟨iso⟩ := mem_copySubgraphs.mp hH
  have h1 : #(subEdgeFinset H) = Nat.card H.edgeSet := by
    rw [← Fintype.card_coe (subEdgeFinset H), ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun e : subEdgeFinset H ↦
        (⟨e.1.1, mem_subEdgeFinset.mp e.2⟩ : H.edgeSet)) ⟨?_, ?_⟩)
    · intro a b hab
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
    · rintro ⟨e, he⟩
      exact ⟨⟨⟨e, H.edgeSet_subset he⟩, mem_subEdgeFinset.mpr he⟩, rfl⟩
  have h2 : Nat.card H.coe.edgeSet = Nat.card H.edgeSet := by
    rw [← H.image_coe_edgeSet_coe]
    exact (Nat.card_image_of_injective (Sym2.map.injective Subtype.val_injective) _).symm
  have h3 : Nat.card G₀.edgeSet = Nat.card H.coe.edgeSet := Nat.card_congr iso.mapEdgeSet
  omega

theorem card_subVertFinset {n : ℕ} {W : Type*} [Fintype W] {G₀ : SimpleGraph W}
    {H : (⊤ : SimpleGraph (Fin n)).Subgraph} (hH : H ∈ copySubgraphs n G₀) :
    #(subVertFinset H) = Fintype.card W := by
  obtain ⟨iso⟩ := mem_copySubgraphs.mp hH
  have h1 : #(subVertFinset H) = Nat.card H.verts := by
    rw [← Fintype.card_coe (subVertFinset H), ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun v ↦ ⟨v.1, mem_subVertFinset.mp v.2⟩
        invFun := fun v ↦ ⟨v.1, mem_subVertFinset.mpr v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 : Nat.card W = Nat.card H.verts := Nat.card_congr iso.toEquiv
  rw [h1, ← h2, Nat.card_eq_fintype_card]

theorem two_le_card_of_no_isolated {W : Type*} [Fintype W] [Nonempty W] {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) : 2 ≤ Fintype.card W := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨u, hwu⟩ := hno w
  have : Nontrivial W := ⟨⟨w, u, hwu.ne⟩⟩
  exact Fintype.one_lt_card

theorem one_le_card_edgeSet_of_no_isolated {W : Type*} [Finite W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    1 ≤ Nat.card G₀.edgeSet := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨u, hwu⟩ := hno w
  have : Nonempty G₀.edgeSet := ⟨⟨s(w, u), G₀.mem_edgeSet.mpr hwu⟩⟩
  exact Nat.card_pos

theorem mem_subVertFinset_iff_exists_mem_subEdgeFinset {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hH : H ∈ copySubgraphs n G₀) (v : Fin n) :
    v ∈ subVertFinset H ↔ ∃ e ∈ subEdgeFinset H, v ∈ edgeVerts e := by
  rw [mem_subVertFinset, ← support_eq_verts_of_no_isolated hno hH, Subgraph.mem_support]
  constructor
  · rintro ⟨u, huv⟩
    have htop : s(v, u) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := H.edgeSet_subset huv
    exact ⟨⟨s(v, u), htop⟩, mem_subEdgeFinset.mpr (H.mem_edgeSet.mpr huv),
      mem_edgeVerts.mpr (Sym2.mem_mk_left v u)⟩
  · rintro ⟨⟨e, he_top⟩, he_H, hve⟩
    rw [mem_edgeVerts] at hve
    induction e using Sym2.ind with | _ a b =>
    rw [mem_subEdgeFinset, Subgraph.mem_edgeSet] at he_H
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, he_H⟩
    · exact ⟨a, he_H.symm⟩

/-- Exact edge-indicator sum for `copyCount` on `bondOpenGraph ω`. -/
theorem copyCount_bondOpenGraph_eq_sum {n : ℕ} {W : Type*} (G₀ : SimpleGraph W)
    (ω : (⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :
    (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G₀ : ℝ) =
      ∑ H ∈ copySubgraphs n G₀, edgeSubInd (subEdgeFinset H) ω := by
  classical
  let F := (⊤ : SimpleGraph (Fin n)).bondOpenGraph ω
  let S := @Finset.filter _ (fun F' : F.Subgraph ↦ Nonempty (G₀ ≃g F'.coe))
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))
  let T := (copySubgraphs n G₀).filter fun H ↦ ∀ e ∈ subEdgeFinset H, ω e = true
  have hcopy : F.copyCount G₀ = #S := by
    rw [copyCount]
    congr 1
    ext F'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbij : #S = #T := by
    let φ : F.Subgraph → (⊤ : SimpleGraph (Fin n)).Subgraph :=
      Subgraph.map (Copy.ofLE F ⊤ le_top).toHom
    refine Finset.card_bij (fun F' _ ↦ φ F') (fun F' hF' ↦ ?_) (fun F₁ _ F₂ _ h ↦ ?_)
      (fun H hH ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hF'
      have hiso : Nonempty (F'.coe ≃g (φ F').coe) :=
        ⟨(Copy.ofLE F ⊤ le_top).isoSubgraphMap F'⟩
      have hmem : φ F' ∈ copySubgraphs n G₀ := mem_copySubgraphs.mpr ⟨hF'.some.trans hiso.some⟩
      refine Finset.mem_filter.mpr ⟨hmem, fun e he ↦ ?_⟩
      rw [mem_subEdgeFinset] at he
      rcases e with ⟨e, he_top⟩
      induction e using Sym2.ind with | _ u v =>
      change (φ F').Adj u v at he
      have hF'adj : F'.Adj u v := by simpa [φ] using he
      have hFadj : F.Adj u v := F'.adj_sub hF'adj
      rw [bondOpenGraph_adj] at hFadj
      exact hFadj.2
    · have hv : F₁.verts = F₂.verts := by
        simpa [φ] using congrArg Subgraph.verts h
      have ha : F₁.Adj = F₂.Adj := by
        ext u v
        have h12 := congrFun (congrFun (congrArg Subgraph.Adj h) u) v
        simpa [φ] using h12
      exact Subgraph.ext hv ha
    · rw [Finset.mem_filter, mem_copySubgraphs] at hH
      let F' : F.Subgraph :=
        { verts := H.verts
          Adj := H.Adj
          adj_sub := fun {u v} huv ↦ by
            have htop : (⊤ : SimpleGraph (Fin n)).Adj u v := H.adj_sub huv
            have he : ⟨s(u, v), (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr htop⟩ ∈
                subEdgeFinset H :=
              mem_subEdgeFinset.mpr (H.mem_edgeSet.mpr huv)
            exact (bondOpenGraph_adj _ _ _ _).mpr ⟨htop, hH.2 _ he⟩
          edge_vert := fun huv ↦ H.edge_vert huv
          symm := H.symm }
      refine ⟨F', ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hH.1
      · refine Subgraph.ext (by simp [φ, F']) ?_
        ext u v
        simp [φ, F']
  have hsum : ∑ H ∈ copySubgraphs n G₀, edgeSubInd (subEdgeFinset H) ω = (#T : ℝ) := by
    simp_rw [edgeSubInd_def]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_zero, add_zero]
  rw [hsum, ← hbij, ← hcopy]

end SubgraphFinsets

/-! ### 2. Subgraph counting bounds for isolated-free `G₀` -/

section SubgraphCounting

private noncomputable def finsetEquivFin {α : Type*} (s : Finset α) : Fin #s ≃ s :=
  (finCongr (Fintype.card_coe s)).symm.trans (Fintype.equivFin s).symm

private noncomputable def chooseIso {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph) (hH : H ∈ copySubgraphs n G₀) : G₀ ≃g H.coe :=
  Classical.choice (mem_copySubgraphs.mp hH)

private lemma subgraph_eq_of_iso_val_eq {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    {H₁ H₂ : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (e₁ : G₀ ≃g H₁.coe) (e₂ : G₀ ≃g H₂.coe)
    (heq : (fun w : W ↦ (e₁ w).1) = (fun w : W ↦ (e₂ w).1)) : H₁ = H₂ := by
  have hv : H₁.verts = H₂.verts := by
    ext v
    constructor
    · intro hv
      let w := e₁.symm ⟨v, hv⟩
      have hw : (e₁ w).1 = v := congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv⟩)
      rw [← hw, congrFun heq w]
      exact (e₂ w).2
    · intro hv
      let w := e₂.symm ⟨v, hv⟩
      have hw : (e₂ w).1 = v := congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv⟩)
      rw [← hw, ← congrFun heq w]
      exact (e₁ w).2
  have ha : H₁.Adj = H₂.Adj := by
    ext u v
    constructor
    · intro huv
      let a := e₁.symm ⟨u, H₁.edge_vert huv⟩
      let b := e₁.symm ⟨v, H₁.edge_vert huv.symm⟩
      have ha_eq : (e₂ a).1 = u :=
        (congrFun heq a).symm.trans (congrArg Subtype.val (e₁.apply_symm_apply _))
      have hb_eq : (e₂ b).1 = v :=
        (congrFun heq b).symm.trans (congrArg Subtype.val (e₁.apply_symm_apply _))
      have h2 : H₂.Adj (e₂ a).1 (e₂ b).1 := e₂.map_rel_iff.mpr (e₁.symm.map_rel_iff.mpr huv)
      rwa [ha_eq, hb_eq] at h2
    · intro huv
      let a := e₂.symm ⟨u, H₂.edge_vert huv⟩
      let b := e₂.symm ⟨v, H₂.edge_vert huv.symm⟩
      have ha_eq : (e₁ a).1 = u :=
        (congrFun heq a).trans (congrArg Subtype.val (e₂.apply_symm_apply _))
      have hb_eq : (e₁ b).1 = v :=
        (congrFun heq b).trans (congrArg Subtype.val (e₂.apply_symm_apply _))
      have h1 : H₁.Adj (e₁ a).1 (e₁ b).1 := e₁.map_rel_iff.mpr (e₂.symm.map_rel_iff.mpr huv)
      rwa [ha_eq, hb_eq] at h1
  exact Subgraph.ext hv ha

private lemma chooseIso_val_injective {n : ℕ} {W : Type*} {G₀ : SimpleGraph W} :
    Set.InjOn (fun H : {H // H ∈ copySubgraphs n G₀} ↦ fun w : W ↦
      (chooseIso H.1 H.2 w).1) Set.univ := by
  rintro ⟨H₁, hH₁⟩ _ ⟨H₂, hH₂⟩ _ heq
  exact Subtype.ext (subgraph_eq_of_iso_val_eq (chooseIso H₁ hH₁) (chooseIso H₂ hH₂) heq)

/-- General fixed-target vertex counting upper bound for copies of `G₀` in `Fin n`. -/
theorem card_filter_copySubgraphs_verts_subset_le {n : ℕ} {W : Type*} [Fintype W]
    (G₀ : SimpleGraph W) (T : Finset W) (S : Finset (Fin n)) :
    #(@Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ S)
        (Classical.decPred _) (copySubgraphs n G₀)) ≤
      (#S) ^ #T * n ^ (Fintype.card W - #T) := by
  classical
  let F := @Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ S)
    (Classical.decPred _) (copySubgraphs n G₀)
  let dom := Fintype.piFinset fun w : W ↦
    (if w ∈ T then S else Finset.univ).map Fin.castSuccEmb
  let toMap (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : W → Fin (n + 1) :=
    if hH : H ∈ F then
      let e := Classical.choose (Finset.mem_filter.mp hH).2
      fun w ↦ (e w).1.castSucc
    else fun _ ↦ 0
  have hmaps : Set.MapsTo toMap F dom := by
    intro H hH
    have hH' : H ∈ F := Finset.mem_coe.mp hH
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro w
    dsimp only [toMap]
    rw [dite_eq_left hH', Finset.mem_map]
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hH').2
    refine ⟨(Classical.choose (Finset.mem_filter.mp hH').2 w).1, ?_, rfl⟩
    by_cases hw : w ∈ T
    · simp only [hw, ↓reduceIte]; exact hspec w hw
    · simp only [hw, ↓reduceIte, Finset.mem_univ]
  have hinj : Set.InjOn toMap F := by
    intro H₁ hH₁ H₂ hH₂ heq
    have h₁ := Finset.mem_coe.mp hH₁
    have h₂ := Finset.mem_coe.mp hH₂
    dsimp only [toMap] at heq
    rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    refine subgraph_eq_of_iso_val_eq (Classical.choose (Finset.mem_filter.mp h₁).2)
      (Classical.choose (Finset.mem_filter.mp h₂).2) (funext fun w ↦ ?_)
    exact Fin.castSucc_injective n (congrFun heq w)
  have hcard_dom : #dom = (#S) ^ #T * n ^ (Fintype.card W - #T) := by
    rw [Fintype.card_piFinset]
    have hpt (w : W) : #((if w ∈ T then S else Finset.univ).map Fin.castSuccEmb) =
        if w ∈ T then #S else n := by
      rw [Finset.card_map]
      by_cases hw : w ∈ T <;> simp [hw]
    simp_rw [hpt]
    have hsplit := Finset.prod_mul_prod_compl T (fun w ↦ if w ∈ T then #S else n)
    have hprod1 : ∏ w ∈ T, (if w ∈ T then #S else n) = (#S) ^ #T := by
      calc ∏ w ∈ T, (if w ∈ T then #S else n)
          = ∏ _w ∈ T, #S := Finset.prod_congr rfl fun w hw ↦ ite_eq_left_iff.mpr (absurd hw)
        _ = (#S) ^ #T := by simp
    have hprod2 : ∏ w ∈ Tᶜ, (if w ∈ T then #S else n) = n ^ (Fintype.card W - #T) := by
      calc ∏ w ∈ Tᶜ, (if w ∈ T then #S else n)
          = ∏ _w ∈ Tᶜ, n := Finset.prod_congr rfl fun w hw ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hw)
        _ = n ^ #Tᶜ := by simp
        _ = n ^ (Fintype.card W - #T) := by rw [Finset.card_compl]
    rw [← hsplit, hprod1, hprod2]
  exact (Finset.card_le_card_of_injOn toMap hmaps hinj).trans_eq hcard_dom

/-- Upper bound `#(copySubgraphs n G₀) ≤ n ^ Fintype.card W`. -/
theorem card_copySubgraphs_le {n : ℕ} {W : Type*} [Fintype W] (G₀ : SimpleGraph W) :
    #(copySubgraphs n G₀) ≤ n ^ Fintype.card W := by
  have h := card_filter_copySubgraphs_verts_subset_le (n := n) G₀ ∅ (∅ : Finset (Fin n))
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, Finset.card_empty, pow_zero,
    Nat.sub_zero, one_mul] at h
  refine le_trans (Finset.card_le_card fun H hH ↦ ?_) h
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨hH, (mem_copySubgraphs.mp hH).some, fun w hw ↦ False.elim (Finset.notMem_empty w hw)⟩

private lemma real_pow_div_two_le_descFactorial {n m : ℕ} (hn : 2 * m ≤ n) :
    (n : ℝ) ^ m / (2 : ℝ) ^ m ≤ (n.descFactorial m : ℝ) := by
  have hpow : ((n : ℝ) * (2 : ℝ)⁻¹) ^ m = ∏ _i ∈ Finset.range m, ((n : ℝ) * (2 : ℝ)⁻¹) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, div_eq_mul_inv, ← inv_pow, ← mul_pow, hpow]
  simp only [Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hle : i ≤ n := by omega
  rw [Nat.cast_sub hle]
  have hni : (2 * i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
  linarith

private noncomputable def embToSubgraph {n : ℕ} {W : Type*} (G₀ : SimpleGraph W)
    (g : W ↪ Fin n) : (⊤ : SimpleGraph (Fin n)).Subgraph :=
  (⊤ : G₀.Subgraph).map { toFun := g, map_rel' := fun h ↦ g.injective.ne h.ne }

private lemma embToSubgraph_mem {n : ℕ} {W : Type*} (G₀ : SimpleGraph W) (g : W ↪ Fin n) :
    embToSubgraph G₀ g ∈ copySubgraphs n G₀ := by
  rw [mem_copySubgraphs]
  let φ : G₀ ≃g (⊤ : G₀.Subgraph).coe :=
    { toFun := fun w ↦ ⟨w, trivial⟩
      invFun := fun w ↦ w.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp }
  let cpy : Copy G₀ (⊤ : SimpleGraph (Fin n)) :=
    ⟨{ toFun := g, map_rel' := fun h ↦ g.injective.ne h.ne }, g.injective⟩
  exact ⟨φ.trans (cpy.isoSubgraphMap ⊤)⟩

/-- Lower bound `c * n ^ Fintype.card W ≤ #(copySubgraphs n G₀)` for `n ≥ 2 * Fintype.card W`. -/
theorem exists_pos_mul_pow_le_card_copySubgraphs {W : Type*} [Fintype W] (G₀ : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ Fintype.card W ≤ (#(copySubgraphs n G₀) : ℝ) := by
  classical
  let v₀ := Fintype.card W
  let M : ℝ := ((v₀ + 1 : ℕ) : ℝ) ^ v₀ * (2 : ℝ) ^ v₀
  refine ⟨M⁻¹, by positivity, 2 * v₀, fun n hn ↦ ?_⟩
  have hfiber : ∀ H ∈ copySubgraphs n G₀,
      #((Finset.univ : Finset (W ↪ Fin n)).filter fun g ↦ embToSubgraph G₀ g = H) ≤
        (v₀ + 1) ^ v₀ := by
    intro H hH
    let V := subVertFinset H
    have hV : #V = v₀ := card_subVertFinset hH
    let eV : Fin #V ≃ V := finsetEquivFin V
    let toF (g : W ↪ Fin n) (w : W) : Fin (v₀ + 1) :=
      if hg : embToSubgraph G₀ g = H then
        let hv : g w ∈ V := by
          rw [mem_subVertFinset, ← hg]
          exact ⟨w, trivial, rfl⟩
        ⟨(eV.symm ⟨g w, hv⟩).1, lt_of_lt_of_le (eV.symm ⟨g w, hv⟩).2 (by omega)⟩
      else 0
    have hinj : Set.InjOn toF
        ((Finset.univ : Finset (W ↪ Fin n)).filter fun g ↦ embToSubgraph G₀ g = H) := by
      intro g₁ hg₁ g₂ hg₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg₂)).2
      ext1 w
      have hw := congrFun heq w
      dsimp only [toF] at hw
      rw [dite_eq_left h1, dite_eq_left h2] at hw
      have hval := congrArg Fin.val hw
      dsimp only at hval
      exact congrArg Subtype.val (eV.symm.injective (Fin.ext hval))
    calc #((Finset.univ : Finset (W ↪ Fin n)).filter fun g ↦ embToSubgraph G₀ g = H)
        ≤ #(Finset.univ : Finset (W → Fin (v₀ + 1))) :=
          Finset.card_le_card_of_injOn toF (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = (v₀ + 1) ^ v₀ := by simp [Fintype.card_pi, v₀]
  have hcard_emb : #(Finset.univ : Finset (W ↪ Fin n)) ≤ (v₀ + 1) ^ v₀ * #(copySubgraphs n G₀) :=
    by
    rw [Finset.card_eq_sum_card_fiberwise (f := embToSubgraph G₀) (t := copySubgraphs n G₀)
      fun g _ ↦ embToSubgraph_mem G₀ g]
    refine (Finset.sum_le_sum hfiber).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hemb_eq : #(Finset.univ : Finset (W ↪ Fin n)) = n.descFactorial v₀ := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  have hdesc_real : (n : ℝ) ^ v₀ / (2 : ℝ) ^ v₀ ≤ ((v₀ + 1 : ℕ) : ℝ) ^ v₀ *
      (#(copySubgraphs n G₀) : ℝ) :=
    (real_pow_div_two_le_descFactorial hn).trans (by exact_mod_cast hemb_eq ▸ hcard_emb)
  rw [show M⁻¹ * (n : ℝ) ^ v₀ = ((n : ℝ) ^ v₀ / (2 : ℝ) ^ v₀) / ((v₀ + 1 : ℕ) : ℝ) ^ v₀ by
    simp only [M]; field_simp]
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma card_filter_copySubgraphs_verts_biUnion_le {n m : ℕ} {W : Type*} [Fintype W]
    (G₀ : SimpleGraph W) (V_Z : Finset (Fin n))
    {P : (⊤ : SimpleGraph (Fin n)).Subgraph → Prop} [DecidablePred P]
    (hcov : ∀ H ∈ copySubgraphs n G₀, P H →
      ∃ T : Finset W, #T = m ∧ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ V_Z) :
    #((copySubgraphs n G₀).filter P) ≤
      (#V_Z) ^ m * 2 ^ Fintype.card W * n ^ (Fintype.card W - m) := by
  classical
  let Tset := (Finset.univ : Finset (Finset W)).filter fun T ↦ #T = m
  have hsub : (copySubgraphs n G₀).filter P ⊆
      Tset.biUnion fun T ↦
        @Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ V_Z)
          (Classical.decPred _) (copySubgraphs n G₀) := by
    intro H hH
    rw [Finset.mem_filter] at hH
    obtain ⟨T, hTm, e, he⟩ := hcov H hH.1 hH.2
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTm⟩, ?_⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨hH.1, e, he⟩
  calc #((copySubgraphs n G₀).filter P)
      ≤ #(Tset.biUnion fun T ↦
          @Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ V_Z)
            (Classical.decPred _) (copySubgraphs n G₀)) := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ Tset, #(@Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ V_Z)
          (Classical.decPred _) (copySubgraphs n G₀)) := Finset.card_biUnion_le
    _ ≤ ∑ T ∈ Tset, (#V_Z) ^ #T * n ^ (Fintype.card W - #T) :=
          Finset.sum_le_sum fun T _ ↦ card_filter_copySubgraphs_verts_subset_le G₀ T V_Z
    _ = ∑ _T ∈ Tset, (#V_Z) ^ m * n ^ (Fintype.card W - m) :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]
    _ = #Tset * ((#V_Z) ^ m * n ^ (Fintype.card W - m)) := by
          rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ Fintype.card W * ((#V_Z) ^ m * n ^ (Fintype.card W - m)) := by
          refine Nat.mul_le_mul_right _ ?_
          have h1 : #Tset ≤ #(Finset.univ : Finset (Finset W)) := Finset.card_filter_le _ _
          rw [Finset.card_univ, Fintype.card_finset] at h1
          exact h1
    _ = (#V_Z) ^ m * 2 ^ Fintype.card W * n ^ (Fintype.card W - m) := by ring

/-- Uniform upper bound on copies of `G₀` sharing at least one edge with `Z` (`#Z ≤ K`). -/
theorem card_filter_copySubgraphs_edge_nonempty_le {n K : ℕ} {W : Type*} [Fintype W]
    (G₀ : SimpleGraph W) (Z : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)) (hZ : #Z ≤ K) :
    #((copySubgraphs n G₀).filter fun H ↦ ¬ Disjoint (subEdgeFinset H) Z) ≤
      (2 * K) ^ 2 * 2 ^ Fintype.card W * n ^ (Fintype.card W - 2) := by
  classical
  let V_Z : Finset (Fin n) := Z.biUnion edgeVerts
  have hVZ : #V_Z ≤ 2 * K := by
    calc #V_Z ≤ ∑ e ∈ Z, #(edgeVerts e) := Finset.card_biUnion_le
      _ = ∑ _e ∈ Z, 2 := Finset.sum_congr rfl fun e _ ↦ card_edgeVerts e
      _ = #Z * 2 := by simp
      _ ≤ 2 * K := by omega
  have hle := card_filter_copySubgraphs_verts_biUnion_le G₀ V_Z
      (P := fun H ↦ ¬ Disjoint (subEdgeFinset H) Z) fun H hH hnd ↦ by
    obtain ⟨e₀, he₀H, he₀Z⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨iso⟩ := mem_copySubgraphs.mp hH
    rcases e₀ with ⟨e₀, he₀_top⟩
    induction e₀ using Sym2.ind with | _ u v =>
    rw [mem_subEdgeFinset, Subgraph.mem_edgeSet] at he₀H
    let a := iso.symm ⟨u, H.edge_vert he₀H⟩
    let b := iso.symm ⟨v, H.edge_vert he₀H.symm⟩
    have h1 : (iso a).1 = u := congrArg Subtype.val (iso.apply_symm_apply ⟨u, H.edge_vert he₀H⟩)
    have h2 : (iso b).1 = v :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨v, H.edge_vert he₀H.symm⟩)
    have hab : a ≠ b := fun h ↦ he₀H.ne (by rw [← h1, ← h2, h])
    refine ⟨{a, b}, Finset.card_pair hab, iso, fun w hw ↦ ?_⟩
    refine Finset.mem_biUnion.mpr ⟨⟨s(u, v), he₀_top⟩, he₀Z, ?_⟩
    rw [edgeVerts_mk _]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rw [h1]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hw', h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine hle.trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hVZ 2))

/-- Uniform upper bound on copies of `G₀` sharing at least 2 edges with `Z` (`#Z ≤ K`). -/
theorem card_filter_copySubgraphs_two_edges_le {n K : ℕ} {W : Type*} [Fintype W]
    (G₀ : SimpleGraph W) (Z : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)) (hZ : #Z ≤ K) :
    #((copySubgraphs n G₀).filter fun H ↦ 2 ≤ #(subEdgeFinset H ∩ Z)) ≤
      (2 * K) ^ 3 * 2 ^ Fintype.card W * n ^ (Fintype.card W - 3) := by
  classical
  let V_Z : Finset (Fin n) := Z.biUnion edgeVerts
  have hVZ : #V_Z ≤ 2 * K := by
    calc #V_Z ≤ ∑ e ∈ Z, #(edgeVerts e) := Finset.card_biUnion_le
      _ = ∑ _e ∈ Z, 2 := Finset.sum_congr rfl fun e _ ↦ card_edgeVerts e
      _ = #Z * 2 := by simp
      _ ≤ 2 * K := by omega
  have hle := card_filter_copySubgraphs_verts_biUnion_le G₀ V_Z
      (P := fun H ↦ 2 ≤ #(subEdgeFinset H ∩ Z)) fun H hH h2 ↦ by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp h2
    obtain ⟨iso⟩ := mem_copySubgraphs.mp hH
    let U : Finset (Fin n) := edgeVerts e₁ ∪ edgeVerts e₂
    have hU_sub_H : ∀ v ∈ U, v ∈ H.verts := fun v hv ↦ by
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact mem_subVertFinset.mp
          (edgeVerts_subset_subVertFinset (Finset.mem_inter.mp he₁).1 hv1)
      · exact mem_subVertFinset.mp
          (edgeVerts_subset_subVertFinset (Finset.mem_inter.mp he₂).1 hv2)
    have hU_sub_VZ : U ⊆ V_Z := Finset.union_subset
      (Finset.subset_biUnion_of_mem edgeVerts (Finset.mem_inter.mp he₁).2)
      (Finset.subset_biUnion_of_mem edgeVerts (Finset.mem_inter.mp he₂).2)
    obtain ⟨U₃, hU₃_sub, hU₃_card⟩ :=
      Finset.exists_subset_card_eq (card_union_edgeVerts_ge_three hne)
    let T := U₃.attach.image fun v ↦ iso.symm ⟨v.1, hU_sub_H v.1 (hU₃_sub v.2)⟩
    have hT_card : #T = 3 := by
      dsimp only [T]
      rw [Finset.card_image_of_injective U₃.attach
        (fun a b h ↦ Subtype.ext (Subtype.mk.inj (iso.symm.injective h))),
        Finset.card_attach, hU₃_card]
    refine ⟨T, hT_card, iso, fun w hw ↦ ?_⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    have happ : (iso (iso.symm ⟨v.1, hU_sub_H v.1 (hU₃_sub v.2)⟩)).1 = v.1 :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨v.1, hU_sub_H v.1 (hU₃_sub v.2)⟩)
    rw [happ]
    exact hU_sub_VZ (hU₃_sub v.2)
  refine hle.trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hVZ 3))

/-- Subgraph of `G₀` pulled back from `subEdgeFinset H ∩ Z` via `chooseIso H hH`. -/
noncomputable def pulledSubgraph {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (Z : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)) (H : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (hH : H ∈ copySubgraphs n G₀) : G₀.Subgraph where
  verts := {w : W | ∃ u : W, G₀.Adj w u ∧
    ∃ htop : (⊤ : SimpleGraph (Fin n)).Adj ((chooseIso H hH w).1) ((chooseIso H hH u).1),
      (⟨s((chooseIso H hH w).1, (chooseIso H hH u).1),
        (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr htop⟩ :
        (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ Z}
  Adj w u := G₀.Adj w u ∧
    ∃ htop : (⊤ : SimpleGraph (Fin n)).Adj ((chooseIso H hH w).1) ((chooseIso H hH u).1),
      (⟨s((chooseIso H hH w).1, (chooseIso H hH u).1),
        (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr htop⟩ :
        (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ Z
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun {w u} ⟨hadj, htop, hz⟩ ↦ ⟨hadj.symm, htop.symm, by
    simpa only [Sym2.eq_swap] using hz⟩⟩

theorem card_edgeSet_pulledSubgraph {n : ℕ} {W : Type*} {G₀ : SimpleGraph W}
    (Z : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)) {H : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hH : H ∈ copySubgraphs n G₀) :
    Nat.card (pulledSubgraph Z H hH).edgeSet = #(subEdgeFinset H ∩ Z) := by
  classical
  let iso := chooseIso H hH
  let φ : (pulledSubgraph Z H hH).edgeSet → ↥(subEdgeFinset H ∩ Z) := fun e ↦
    ⟨⟨Sym2.map (fun w ↦ (iso w).1) e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ w u =>
      change (pulledSubgraph Z H hH).Adj w u at he
      exact (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr he.2.1⟩, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ w u =>
      change (pulledSubgraph Z H hH).Adj w u at he
      refine Finset.mem_inter.mpr ⟨mem_subEdgeFinset.mpr ?_, he.2.2⟩
      exact H.mem_edgeSet.mpr (iso.map_rel_iff.mpr he.1)⟩
  rw [← Fintype.card_coe (subEdgeFinset H ∩ Z), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro a b hab
    ext1
    exact Sym2.map.injective (Subtype.val_injective.comp iso.injective)
      (congrArg Subtype.val (Subtype.ext_iff.mp hab))
  · rintro ⟨⟨e, he_top⟩, he_mem⟩
    obtain ⟨heH, heZ⟩ := Finset.mem_inter.mp he_mem
    rw [mem_subEdgeFinset] at heH
    induction e using Sym2.ind with | _ x y =>
    rw [Subgraph.mem_edgeSet] at heH
    let a := iso.symm ⟨x, H.edge_vert heH⟩
    let b := iso.symm ⟨y, H.edge_vert heH.symm⟩
    have ha_eq : (iso a).1 = x :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨x, H.edge_vert heH⟩)
    have hb_eq : (iso b).1 = y :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨y, H.edge_vert heH.symm⟩)
    have hadj₀ : G₀.Adj a b := iso.symm.map_rel_iff.mpr heH
    have htop' : (⊤ : SimpleGraph (Fin n)).Adj (iso a).1 (iso b).1 := by
      rw [ha_eq, hb_eq]; exact (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp he_top
    have hz' : (⟨s((iso a).1, (iso b).1),
        (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr htop'⟩ :
        (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ Z := by
      convert heZ using 2
      simp [ha_eq, hb_eq]
    refine ⟨⟨s(a, b), (pulledSubgraph Z H hH).mem_edgeSet.mpr ⟨hadj₀, htop', hz'⟩⟩, ?_⟩
    ext1
    simp [φ, ha_eq, hb_eq]

theorem card_filter_copySubgraphs_pulledSubgraph_le {n : ℕ} {W : Type*} [Fintype W]
    (G₀ : SimpleGraph W) (Z : Finset ((⊤ : SimpleGraph (Fin n)).edgeSet)) (K_sub : G₀.Subgraph) :
    #(@Finset.filter _ (fun H ↦
        ∃ hH : H ∈ copySubgraphs n G₀, pulledSubgraph Z H hH = K_sub)
        (Classical.decPred _) (copySubgraphs n G₀)) ≤
      (2 * #Z) ^ Nat.card K_sub.verts * n ^ (Fintype.card W - Nat.card K_sub.verts) := by
  classical
  let V_Z : Finset (Fin n) := Z.biUnion edgeVerts
  have hVZ : #V_Z ≤ 2 * #Z := by
    calc #V_Z ≤ ∑ e ∈ Z, #(edgeVerts e) := Finset.card_biUnion_le
      _ = ∑ _e ∈ Z, 2 := Finset.sum_congr rfl fun e _ ↦ card_edgeVerts e
      _ = #Z * 2 := by simp
      _ = 2 * #Z := by ring
  let T : Finset W := Finset.univ.filter fun w ↦ w ∈ K_sub.verts
  have hT_card : #T = Nat.card K_sub.verts := by
    rw [← Fintype.card_coe T, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
        invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hsub : @Finset.filter _ (fun H ↦
        ∃ hH : H ∈ copySubgraphs n G₀, pulledSubgraph Z H hH = K_sub)
        (Classical.decPred _) (copySubgraphs n G₀) ⊆
      @Finset.filter _ (fun H ↦ ∃ e : G₀ ≃g H.coe, ∀ w ∈ T, (e w).1 ∈ V_Z)
        (Classical.decPred _) (copySubgraphs n G₀) := by
    intro H hH
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hH ⊢
    obtain ⟨hH₁, hH₂, hpull⟩ := hH
    refine ⟨hH₁, chooseIso H hH₂, fun w hw ↦ ?_⟩
    have hwK : w ∈ (pulledSubgraph Z H hH₂).verts := by
      rw [hpull]
      exact (Finset.mem_filter.mp hw).2
    obtain ⟨u, _, htop, hz⟩ := hwK
    refine Finset.mem_biUnion.mpr ⟨⟨s((chooseIso H hH₂ w).1, (chooseIso H hH₂ u).1),
      (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr htop⟩, hz, ?_⟩
    rw [edgeVerts_mk _]
    exact Finset.mem_insert_self _ _
  refine (Finset.card_le_card hsub).trans ?_
  refine (card_filter_copySubgraphs_verts_subset_le G₀ T V_Z).trans ?_
  rw [hT_card]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hVZ _)

/-- Vertex-union cardinality bound on `k`-tuples of copies of `G₀`. -/
theorem card_tuple_vertUnion_le {n k M : ℕ} {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    #((Fintype.piFinset fun _ : Fin k ↦ copySubgraphs n G₀).filter fun χ ↦
        #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i)) ≤ M) ≤
      M ^ (k * Fintype.card W) * n ^ M := by
  classical
  let F := (Fintype.piFinset fun _ : Fin k ↦ copySubgraphs n G₀).filter fun χ ↦
    #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i)) ≤ M
  let Tgt := (Fintype.piFinset fun _ : Fin M ↦
      (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) ×ˢ
    (Finset.univ : Finset (Fin k → W → Fin M))
  have hm_pos (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) (hχ : χ ∈ F) :
      0 < #(Finset.univ.biUnion fun i ↦ subVertFinset (χ i)) := by
    have hH0 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hχ).1 ⟨0, hk⟩
    have hcard0 : 0 < #(subVertFinset (χ ⟨0, hk⟩)) := by
      rw [card_subVertFinset hH0]
      exact Fintype.card_pos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard0
    exact Finset.Nonempty.card_pos ⟨v, Finset.mem_biUnion.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, hv⟩⟩
  let encode : (Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) →
      (Fin M → Fin (n + 1)) × (Fin k → W → Fin M) := fun χ ↦
    if hχ : χ ∈ F then
      let V := Finset.univ.biUnion fun i ↦ subVertFinset (χ i)
      let e : Fin #V ≃ V := finsetEquivFin V
      let v₀ : Fin (n + 1) := (e ⟨0, hm_pos χ hχ⟩).1.castSucc
      let f : Fin M → Fin (n + 1) := fun j ↦
        if hj : j.1 < #V then (e ⟨j.1, hj⟩).1.castSucc else v₀
      let g : Fin k → W → Fin M := fun i w ↦
        let hHi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hχ).1 i
        let hv : (chooseIso (χ i) hHi w).1 ∈ V :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            mem_subVertFinset.mpr (chooseIso (χ i) hHi w).2⟩
        let idx := e.symm ⟨(chooseIso (χ i) hHi w).1, hv⟩
        ⟨idx.1, lt_of_lt_of_le idx.2 (Finset.mem_filter.mp hχ).2⟩
      (f, g)
    else (fun _ ↦ 0, fun _ _ ↦ ⟨0, hM⟩)
  have hinj : Set.InjOn encode F := by
    intro χ₁ hχ₁ χ₂ hχ₂ heq
    have h₁ := Finset.mem_coe.mp hχ₁
    have h₂ := Finset.mem_coe.mp hχ₂
    dsimp only [encode] at heq
    rw [dite_eq_left h₁, dite_eq_left h₂] at heq
    have h_fg : ∀ i w,
        (chooseIso (χ₁ i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₁).1 i) w).1 =
        (chooseIso (χ₂ i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₂).1 i) w).1 := by
      intro i w
      have hf_eq := congrArg Prod.fst heq
      have hg_eq := congrArg Prod.snd heq
      let V₁ := Finset.univ.biUnion fun i ↦ subVertFinset (χ₁ i)
      let e₁ : Fin #V₁ ≃ V₁ := finsetEquivFin V₁
      let V₂ := Finset.univ.biUnion fun i ↦ subVertFinset (χ₂ i)
      let e₂ : Fin #V₂ ≃ V₂ := finsetEquivFin V₂
      have hHi₁ : χ₁ i ∈ copySubgraphs n G₀ :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₁).1 i
      have hHi₂ : χ₂ i ∈ copySubgraphs n G₀ :=
        Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₂).1 i
      have hv₁ : (chooseIso (χ₁ i) hHi₁ w).1 ∈ V₁ :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          mem_subVertFinset.mpr (chooseIso (χ₁ i) hHi₁ w).2⟩
      have hv₂ : (chooseIso (χ₂ i) hHi₂ w).1 ∈ V₂ :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          mem_subVertFinset.mpr (chooseIso (χ₂ i) hHi₂ w).2⟩
      let idx₁ := e₁.symm ⟨(chooseIso (χ₁ i) hHi₁ w).1, hv₁⟩
      let idx₂ := e₂.symm ⟨(chooseIso (χ₂ i) hHi₂ w).1, hv₂⟩
      have hidx : idx₁.1 = idx₂.1 :=
        congrArg Fin.val (congrFun (congrFun hg_eq i) w)
      have happ1 : (e₁ idx₁).1 = (chooseIso (χ₁ i) hHi₁ w).1 :=
        congrArg Subtype.val (e₁.apply_symm_apply _)
      have happ2 : (e₂ idx₂).1 = (chooseIso (χ₂ i) hHi₂ w).1 :=
        congrArg Subtype.val (e₂.apply_symm_apply _)
      have hf_idx := congrFun hf_eq ⟨idx₁.1, lt_of_lt_of_le idx₁.2 (Finset.mem_filter.mp h₁).2⟩
      dsimp only at hf_idx
      rw [dite_eq_left idx₁.2] at hf_idx
      have hlt2 : idx₁.1 < #V₂ := hidx ▸ idx₂.2
      rw [dite_eq_left hlt2] at hf_idx
      have hidx_fin : (⟨idx₁.1, hlt2⟩ : Fin #V₂) = idx₂ := Fin.ext hidx
      have hcast_eq : (e₁ idx₁).1 = (e₂ idx₂).1 :=
        Fin.castSucc_injective n (hf_idx.trans (congrArg (fun x ↦ (e₂ x).1.castSucc) hidx_fin))
      rw [← happ1, hcast_eq, happ2]
    ext1 i
    have hmem₁ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₁).1 i
    have hmem₂ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp h₂).1 i
    exact congrArg Subtype.val (@chooseIso_val_injective n W G₀ ⟨χ₁ i, hmem₁⟩ (Set.mem_univ _)
      ⟨χ₂ i, hmem₂⟩ (Set.mem_univ _) (funext (h_fg i)))
  have hmaps : Set.MapsTo encode F Tgt := by
    intro χ hχ
    have hχ' := Finset.mem_coe.mp hχ
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun j ↦ ?_, Finset.mem_univ _⟩
    dsimp only [encode]
    rw [dite_eq_left hχ', Finset.mem_map]
    let V := Finset.univ.biUnion fun i ↦ subVertFinset (χ i)
    let e : Fin #V ≃ V := finsetEquivFin V
    by_cases hj : j.1 < #V
    · refine ⟨(e ⟨j.1, hj⟩).1, Finset.mem_univ _, ?_⟩
      dsimp only; rw [dite_eq_left hj]; rfl
    · refine ⟨(e ⟨0, hm_pos χ hχ'⟩).1, Finset.mem_univ _, ?_⟩
      dsimp only; rw [dite_eq_right hj]; rfl
  have hcard : #Tgt = M ^ (k * Fintype.card W) * n ^ M := by
    simp only [Tgt, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
    rw [← pow_mul, mul_comm (Fintype.card W) k, mul_comm (n ^ M)]
  exact (Finset.card_le_card_of_injOn encode hmaps hinj).trans_eq hcard

/-- Gluing lower bound for pairs of copies sharing at least `K : G₀.Subgraph`
with `#(V(H₀) ∪ V(H₁)) = 2 * |W| - |V(K)|`. -/
theorem exists_pos_mul_pow_le_card_pair_glue {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    (K : G₀.Subgraph) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) ≤
        (#((Fintype.piFinset fun _ : Fin 2 ↦ copySubgraphs n G₀).filter fun y ↦
          Nat.card K.edgeSet ≤ #(subEdgeFinset (y 0) ∩ subEdgeFinset (y 1)) ∧
            #(subVertFinset (y 0) ∪ subVertFinset (y 1)) =
              2 * Fintype.card W - Nat.card K.verts) : ℝ) := by
  classical
  let v₀ := Fintype.card W
  let v_K := Nat.card K.verts
  let V_K : Finset W := Finset.univ.filter fun w ↦ w ∈ K.verts
  have hVK_card : #V_K = v_K := by
    rw [← Fintype.card_coe V_K, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
        invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hvK_le : v_K ≤ v₀ := hVK_card ▸ Finset.card_le_univ V_K
  let U := V_K ⊕ (V_Kᶜ : Finset W) ⊕ (V_Kᶜ : Finset W)
  have hU_card : Fintype.card U = 2 * v₀ - v_K := by
    simp only [U, Fintype.card_sum, Fintype.card_coe, Finset.card_compl, hVK_card]
    omega
  let ι₁ : W → U := fun w ↦
    if hw : w ∈ V_K then Sum.inl ⟨w, hw⟩ else Sum.inr (Sum.inl ⟨w, Finset.mem_compl.mpr hw⟩)
  let ι₂ : W → U := fun w ↦
    if hw : w ∈ V_K then Sum.inl ⟨w, hw⟩ else Sum.inr (Sum.inr ⟨w, Finset.mem_compl.mpr hw⟩)
  have hι₁ : Function.Injective ι₁ := fun a b hab ↦ by
    dsimp only [ι₁] at hab
    by_cases ha : a ∈ V_K <;> by_cases hb : b ∈ V_K
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext_iff.mp (Sum.inl.inj hab)
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hab))
  have hι₂ : Function.Injective ι₂ := fun a b hab ↦ by
    dsimp only [ι₂] at hab
    by_cases ha : a ∈ V_K <;> by_cases hb : b ∈ V_K
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext_iff.mp (Sum.inl.inj hab)
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab; cases hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Subtype.ext_iff.mp (Sum.inr.inj (Sum.inr.inj hab))
  let m := 2 * v₀ - v_K
  let M : ℝ := ((2 * v₀ + 1 : ℕ) : ℝ) ^ m * (2 : ℝ) ^ m
  refine ⟨M⁻¹, by positivity, 2 * m, fun n hn ↦ ?_⟩
  let Inj := U ↪ Fin n
  let pairOf (f : Inj) : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph := fun i ↦
    if i = 0 then embToSubgraph G₀ ⟨f ∘ ι₁, f.injective.comp hι₁⟩
    else embToSubgraph G₀ ⟨f ∘ ι₂, f.injective.comp hι₂⟩
  let target := (Fintype.piFinset fun _ : Fin 2 ↦ copySubgraphs n G₀).filter fun y ↦
    Nat.card K.edgeSet ≤ #(subEdgeFinset (y 0) ∩ subEdgeFinset (y 1)) ∧
      #(subVertFinset (y 0) ∪ subVertFinset (y 1)) = m
  have hmaps : Set.MapsTo pairOf (Finset.univ : Finset Inj) target := by
    intro f _
    let g₁ : W ↪ Fin n := ⟨f ∘ ι₁, f.injective.comp hι₁⟩
    let g₂ : W ↪ Fin n := ⟨f ∘ ι₂, f.injective.comp hι₂⟩
    have hedge_le : Nat.card K.edgeSet ≤
        #(subEdgeFinset (embToSubgraph G₀ g₁) ∩ subEdgeFinset (embToSubgraph G₀ g₂)) := by
      have hcardK : Nat.card K.edgeSet = #((Finset.univ : Finset K.edgeSet)) := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      rw [hcardK]
      let mapE (e : K.edgeSet) : (⊤ : SimpleGraph (Fin n)).edgeSet :=
        ⟨Sym2.map g₁ e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet] at he
          exact (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr (g₁.injective.ne he.ne)⟩
      refine Finset.card_le_card_of_injOn mapE (fun e _ ↦ ?_) (fun e₁ _ e₂ _ heq ↦ ?_)
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        rw [Subgraph.mem_edgeSet] at he
        have haK : a ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.edge_vert he⟩
        have hbK : b ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.edge_vert he.symm⟩
        have h1a : g₁ a = g₂ a := by simp [g₁, g₂, ι₁, ι₂, haK]
        have h1b : g₁ b = g₂ b := by simp [g₁, g₂, ι₁, ι₂, hbK]
        rw [Finset.mem_coe, Finset.mem_inter, mem_subEdgeFinset, mem_subEdgeFinset]
        refine ⟨?_, ?_⟩
        · change (embToSubgraph G₀ g₁).Adj (g₁ a) (g₁ b)
          exact ⟨a, b, K.adj_sub he, rfl, rfl⟩
        · change (embToSubgraph G₀ g₂).Adj (g₁ a) (g₁ b)
          rw [h1a, h1b]
          exact ⟨a, b, K.adj_sub he, rfl, rfl⟩
      · exact Subtype.ext (Sym2.map.injective g₁.injective (congrArg Subtype.val heq))
    have hvert_eq :
        #(subVertFinset (embToSubgraph G₀ g₁) ∪ subVertFinset (embToSubgraph G₀ g₂)) = m := by
      have hsub :
          subVertFinset (embToSubgraph G₀ g₁) ∪ subVertFinset (embToSubgraph G₀ g₂) =
            (Finset.univ : Finset U).image f := by
        ext v
        rw [Finset.mem_union, mem_subVertFinset, mem_subVertFinset, Finset.mem_image]
        constructor
        · rintro (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩)
          · exact ⟨ι₁ w, Finset.mem_univ _, rfl⟩
          · exact ⟨ι₂ w, Finset.mem_univ _, rfl⟩
        · rintro ⟨u, _, rfl⟩
          rcases u with ⟨w, hw⟩ | (⟨w, hw⟩ | ⟨w, hw⟩)
          · left; exact ⟨w, trivial, by simp [g₁, ι₁, hw]⟩
          · left; exact ⟨w, trivial, by simp [g₁, ι₁, Finset.mem_compl.mp hw]⟩
          · right; exact ⟨w, trivial, by simp [g₂, ι₂, Finset.mem_compl.mp hw]⟩
      rw [hsub, Finset.card_image_of_injective _ f.injective, Finset.card_univ, hU_card]
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i
      · change embToSubgraph G₀ g₁ ∈ copySubgraphs n G₀; exact embToSubgraph_mem G₀ g₁
      · change embToSubgraph G₀ g₂ ∈ copySubgraphs n G₀; exact embToSubgraph_mem G₀ g₂
    · simpa [pairOf] using hedge_le
    · simpa [pairOf] using hvert_eq
  have hfiber : ∀ y ∈ target,
      #((Finset.univ : Finset Inj).filter fun f ↦ pairOf f = y) ≤ (2 * v₀ + 1) ^ m := by
    intro y hy
    let Uset := subVertFinset (y 0) ∪ subVertFinset (y 1)
    have hUset_le : #Uset ≤ 2 * v₀ := (Finset.mem_filter.mp hy).2.2.le.trans (Nat.sub_le _ _)
    let eU : Fin #Uset ≃ Uset := finsetEquivFin Uset
    have memU (f : Inj) (hf : pairOf f = y) (u : U) : f u ∈ Uset := by
      rcases u with ⟨w, hw⟩ | (⟨w, hw⟩ | ⟨w, hw⟩)
      · have h0 : f (ι₁ w) ∈ subVertFinset (y 0) := by
          rw [← hf, mem_subVertFinset]; exact ⟨w, trivial, rfl⟩
        rw [show ι₁ w = Sum.inl ⟨w, hw⟩ from dite_eq_left hw] at h0
        exact Finset.mem_union_left _ h0
      · have hw' : w ∉ V_K := Finset.mem_compl.mp hw
        have h0 : f (ι₁ w) ∈ subVertFinset (y 0) := by
          rw [← hf, mem_subVertFinset]; exact ⟨w, trivial, rfl⟩
        rw [show ι₁ w = Sum.inr (Sum.inl ⟨w, hw⟩) from dite_eq_right hw'] at h0
        exact Finset.mem_union_left _ h0
      · have hw' : w ∉ V_K := Finset.mem_compl.mp hw
        have h1 : f (ι₂ w) ∈ subVertFinset (y 1) := by
          rw [← hf, mem_subVertFinset]; exact ⟨w, trivial, rfl⟩
        rw [show ι₂ w = Sum.inr (Sum.inr ⟨w, hw⟩) from dite_eq_right hw'] at h1
        exact Finset.mem_union_right _ h1
    let toF (f : Inj) (u : U) : Fin (2 * v₀ + 1) :=
      if hf : pairOf f = y then
        let idx := eU.symm ⟨f u, memU f hf u⟩
        ⟨idx.1, lt_of_lt_of_le idx.2 (by omega)⟩
      else 0
    have hinj : Set.InjOn toF ((Finset.univ : Finset Inj).filter fun f ↦ pairOf f = y) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2
      ext1 u
      have hu := congrFun heq u
      dsimp only [toF] at hu
      rw [dite_eq_left h1, dite_eq_left h2] at hu
      have hval := congrArg Fin.val hu
      dsimp only at hval
      exact congrArg Subtype.val (eU.symm.injective (Fin.ext hval))
    calc #((Finset.univ : Finset Inj).filter fun f ↦ pairOf f = y)
        ≤ #(Finset.univ : Finset (U → Fin (2 * v₀ + 1))) :=
          Finset.card_le_card_of_injOn toF (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
      _ = (2 * v₀ + 1) ^ m := by simp [Fintype.card_pi, hU_card, m]
  have hcard_emb : #(Finset.univ : Finset Inj) ≤ (2 * v₀ + 1) ^ m * #target := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pairOf) (t := target)
      fun f hf ↦ Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hf))]
    refine (Finset.sum_le_sum hfiber).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hemb_eq : #(Finset.univ : Finset Inj) = n.descFactorial m := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, hU_card]
  have hdesc_real : (n : ℝ) ^ m / (2 : ℝ) ^ m ≤
      ((2 * v₀ + 1 : ℕ) : ℝ) ^ m * (#target : ℝ) :=
    (real_pow_div_two_le_descFactorial hn).trans (by exact_mod_cast hemb_eq ▸ hcard_emb)
  rw [show M⁻¹ * (n : ℝ) ^ m = ((n : ℝ) ^ m / (2 : ℝ) ^ m) / ((2 * v₀ + 1 : ℕ) : ℝ) ^ m by
    simp only [M]; field_simp]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Lower bound on pairs `(H₀, H₁)` sharing a unique edge (`#(V(H₀) ∩ V(H₁)) = 2`). -/
theorem exists_pos_mul_pow_le_card_singleEdgePairs {W : Type*} [Fintype W] [Nonempty W]
    (G₀ : SimpleGraph W) (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 * Fintype.card W - 2) ≤
        (#((Fintype.piFinset fun _ : Fin 2 ↦ copySubgraphs n G₀).filter fun y ↦
          ¬ Disjoint (subEdgeFinset (y 0)) (subEdgeFinset (y 1)) ∧
            #(subVertFinset (y 0) ∩ subVertFinset (y 1)) = 2) : ℝ) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨u, hwu⟩ := hno w
  let K := G₀.subgraphOfAdj hwu
  have hKv : Nat.card K.verts = 2 := by
    have hV : K.verts = ({w, u} : Set W) := by simp [K]
    have hfin : Nat.card ({w, u} : Set W) = #({w, u} : Finset W) := by
      rw [← Fintype.card_coe ({w, u} : Finset W), ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.1, (Set.mem_insert_iff.mp x.2).elim
            (fun h ↦ Finset.mem_insert.mpr (Or.inl h))
            (fun h ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_insert.mp x.2).elim
            (fun h ↦ Set.mem_insert_iff.mpr (Or.inl h))
            (fun h ↦ Set.mem_insert_iff.mpr (Or.inr (Finset.mem_singleton.mp h)))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hV, hfin, Finset.card_pair hwu.ne]
  have hKe : Nat.card K.edgeSet = 1 := by
    rw [edgeSet_subgraphOfAdj]
    simp
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_pair_glue G₀ K
  rw [hKv, hKe] at hN₀
  refine ⟨c, hc0, N₀, fun n hn ↦ (hN₀ n hn).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun y hy ↦ ?_)
  rw [Finset.mem_filter] at hy ⊢
  refine ⟨hy.1, ?_, ?_⟩
  · rw [Finset.not_disjoint_iff_nonempty_inter, ← Finset.card_pos]
    exact hy.2.1
  · have hnd := Finset.card_pos.mp hy.2.1
    obtain ⟨e, he⟩ := Finset.not_disjoint_iff.mp (Finset.not_disjoint_iff_nonempty_inter.mpr hnd)
    have hmem0 := Fintype.mem_piFinset.mp hy.1 0
    have hmem1 := Fintype.mem_piFinset.mp hy.1 1
    have hsub_e : edgeVerts e ⊆ subVertFinset (y 0) ∩ subVertFinset (y 1) :=
      Finset.subset_inter (edgeVerts_subset_subVertFinset he.1)
        (edgeVerts_subset_subVertFinset he.2)
    have hge2 : 2 ≤ #(subVertFinset (y 0) ∩ subVertFinset (y 1)) :=
      (card_edgeVerts e).symm.trans_le (Finset.card_le_card hsub_e)
    have hcu := Finset.card_union_add_card_inter (subVertFinset (y 0)) (subVertFinset (y 1))
    have hc0' : #(subVertFinset (y 0)) = Fintype.card W := card_subVertFinset hmem0
    have hc1' : #(subVertFinset (y 1)) = Fintype.card W := card_subVertFinset hmem1
    have heq := hy.2.2
    have hle2 : 2 ≤ Fintype.card W := two_le_card_of_no_isolated hno
    omega

end SubgraphCounting

end Papers.arxiv_2111_03526
