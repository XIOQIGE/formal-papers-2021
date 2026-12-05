module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegreeRealizations
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Forest, Tree, and Caterpillar Ensemble Realizations

Formalization of Theorems `theo:tree-realizations` and `theo:caterpillar-realizations` from
Section 3 of Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and Varun Srikanth,
*Constructing bounded degree graphs with prescribed degree and neighbor degree sequences*
(`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Forest realizations (`theo:tree-realizations`)**: `isForestEnsembleRealizable_iff_cond`,
  `isForestEnsembleRealizable_iff_unbounded`, `isForestEnsembleRealizable_iff_of_fintype`,
  `isForestEnsembleRealizable_iff_cond_of_fintype`.
- **Tree realizations (`theo:tree-realizations`)**: `isTreeEnsembleRealizable_iff_forest_and_sum`,
  `isTreeEnsembleRealizable_iff_cond`, `isTreeEnsembleRealizable_iff_unbounded`,
  `isTreeEnsembleRealizable_iff_of_fintype`.
- **Caterpillar realizations (`theo:caterpillar-realizations`)**:
  `isCaterpillarEnsembleRealizable_iff_filter`, `isCaterpillarEnsembleRealizable_iff_tree`,
  `isCaterpillarEnsembleRealizable_iff_of_fintype`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`):
- Section 3, Theorem `\label{theo:tree-realizations}` (`main.tex:411-441`):
  `isForestEnsembleRealizable_iff_cond`, `isForestEnsembleRealizable_iff_unbounded`,
  `isForestEnsembleRealizable_iff_of_fintype`, `isTreeEnsembleRealizable_iff_forest_and_sum`,
  `isTreeEnsembleRealizable_iff_cond`, `isTreeEnsembleRealizable_iff_unbounded`,
  `isTreeEnsembleRealizable_iff_of_fintype`.
- Section 3, Theorem `\label{theo:caterpillar-realizations}` (`main.tex:446-453`):
  `isCaterpillarEnsembleRealizable_iff_filter`, `isCaterpillarEnsembleRealizable_iff_tree`,
  `isCaterpillarEnsembleRealizable_iff_of_fintype`.

## Formalization Notes

- Trees require a nonempty vertex set (`1 ≤ n` / `1 ≤ Fintype.card V`), so
  `isTreeEnsembleRealizable_iff_forest_and_sum` and its corollaries include `1 ≤ Fintype.card V`
  (or `1 ≤ n`), since on the empty graph the degree sum `0` equals `2 * 0 - 2` in `ℕ`.
- `isCaterpillarEnsembleRealizable_iff_tree` similarly includes `1 ≤ Fintype.card V`.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2

universe u v

/-! ### 1. Transport Along Equivalences -/

section EquivTransport

private lemma simpleStubLabels_comap {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph W) (v : V) :
    simpleStubLabels (G.comap e) v = simpleStubLabels G (e v) := by
  classical
  have hdeg : ∀ u : V, ((G.comap e).neighborSet u).ncard = (G.neighborSet (e u)).ncard :=
    fun u ↦ by
      have hset : (G.comap e).neighborSet u = e.symm '' G.neighborSet (e u) := by
        ext x
        simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
        exact ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩,
          fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
      rw [hset, Set.ncard_image_of_injective _ e.symm.injective]
  have hfin : (Set.toFinite ((G.comap e).neighborSet v)).toFinset =
      (Set.toFinite (G.neighborSet (e v))).toFinset.map e.symm.toEmbedding := by
    ext x
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [simpleStubLabels_def, simpleStubLabels_def, hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ ↦ by simpa [Function.comp_def] using hdeg (e.symm w)

private lemma isSimpleEnsembleRealization_comap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) {G : SimpleGraph W} {S : W → StubStar} (hG : IsSimpleEnsembleRealization G S) :
    IsSimpleEnsembleRealization (G.comap e) (S ∘ e) := by
  rw [isSimpleEnsembleRealization_iff] at hG ⊢
  intro v
  rw [simpleStubLabels_comap, hG (e v), Function.comp_apply]

private lemma isForestEnsembleRealizable_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (S : W → StubStar) :
    IsForestEnsembleRealizable (S ∘ e) ↔ IsForestEnsembleRealizable S := by
  rw [isForestEnsembleRealizable_iff, isForestEnsembleRealizable_iff]
  constructor
  · rintro ⟨G, hAcyc, hReal⟩
    refine ⟨G.comap e.symm, hAcyc.of_comap e.symm.toEmbedding, ?_⟩
    have hcomp := isSimpleEnsembleRealization_comap e.symm hReal
    simpa [Function.comp_def] using hcomp
  · rintro ⟨G, hAcyc, hReal⟩
    exact ⟨G.comap e, hAcyc.of_comap e.toEmbedding, isSimpleEnsembleRealization_comap e hReal⟩

private lemma isMultigraphEnsembleRealizable_comap {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] (e : V ≃ W) {T : W → StubStar}
    (hT : IsMultigraphEnsembleRealizable T) :
    IsMultigraphEnsembleRealizable (T ∘ e) := by
  classical
  obtain ⟨β, G, hG⟩ := isMultigraphEnsembleRealizable_iff.mp hT
  obtain ⟨_, hE, hStub⟩ := isMultigraphEnsembleRealization_iff.mp hG
  let M : Matrix V V ℕ := Matrix.of fun a b ↦ G.edgeMultiplicity (e a) (e b)
  have hM : M.IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, G.edgeMultiplicity_symm]
  let H := multigraphOfSymmMatrix M hM
  have hmult : ∀ a b : V, H.edgeMultiplicity a b = G.edgeMultiplicity (e a) (e b) :=
    fun a b ↦ by simp [H, M]
  have hdeg : ∀ a : V, H.degree a = G.degree (e a) := fun a ↦ by
    rw [degree_multigraphOfSymmMatrix M hM a,
      degree_eq_two_mul_edgeMultiplicity_add_sum hE (e a)]
    simp only [M, Matrix.of_apply]
    congr 1
    refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun z hz ↦ ⟨e.symm z, ?_, by simp⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact e.injective.ne hw
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
      exact fun h ↦ hz (by simp [← h])
  refine isMultigraphEnsembleRealizable_iff.mpr
    ⟨_, H, isMultigraphEnsembleRealization_iff.mpr
      ⟨vertexSet_multigraphOfSymmMatrix M hM, finite_edgeSet_multigraphOfSymmMatrix M hM,
        fun a ↦ ?_⟩⟩
  refine Multiset.ext.mpr fun k ↦ ?_
  rw [Function.comp_apply, ← hStub (e a),
    count_multigraphStubLabels H a k, count_multigraphStubLabels G (e a) k]
  refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun z hz ↦ ⟨e.symm z, ?_, by simp⟩) (fun w _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [← hdeg w]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    simpa [hdeg] using hz
  · by_cases hwa : w = a
    · subst hwa; simp [hmult w w]
    · simp [hwa, e.injective.ne hwa, hmult a w]

private lemma isMultigraphEnsembleRealizable_comp_equiv {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] (e : V ≃ W) (S : W → StubStar) :
    IsMultigraphEnsembleRealizable (S ∘ e) ↔ IsMultigraphEnsembleRealizable S := by
  constructor
  · intro h
    have h' := isMultigraphEnsembleRealizable_comap e.symm h
    simpa [Function.comp_def] using h'
  · exact isMultigraphEnsembleRealizable_comap e

end EquivTransport

/-! ### 2. Color-Preserving Two-Edge Swap and Bridge-Separation Lemmas -/

section SwapAndBridges

private def stubColor {V : Type*} (S : V → StubStar) (a b : V) : Sym2 ℕ :=
  s((S a).degree, (S b).degree)

private def sym2StubColor {V : Type*} (S : V → StubStar) : Sym2 V → Sym2 ℕ :=
  Sym2.lift ⟨stubColor S, fun _ _ ↦ Sym2.eq_swap⟩

@[simp] private lemma sym2StubColor_mk {V : Type*} (S : V → StubStar) (a b : V) :
    sym2StubColor S s(a, b) = stubColor S a b := rfl

private lemma stubColor_mem_colorSet {V : Type*} [Fintype V] {Δ : ℕ} {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S)
    (hdeg : ∀ v, (S v).degree ≤ Δ) {a b : V} (hab : G.Adj a b) :
    stubColor S a b ∈ colorSet Δ := by
  rw [stubColor, mk_mem_colorSet_iff]
  have ha : 0 < (S a).degree := by
    rw [← hG.ncard_neighborSet_eq a]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hab⟩
  have hb : 0 < (S b).degree := by
    rw [← hG.ncard_neighborSet_eq b]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, hab.symm⟩
  exact ⟨⟨ha, hdeg a⟩, ⟨hb, hdeg b⟩⟩

private lemma colorInducedSubgraph_adj_iff_realization {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S)
    (I : Finset (Sym2 ℕ)) (a b : V) :
    (colorInducedSubgraph G I).Adj a b ↔ G.Adj a b ∧ stubColor S a b ∈ I := by
  rw [colorInducedSubgraph_adj, hG.ncard_neighborSet_eq a, hG.ncard_neighborSet_eq b, stubColor]

private noncomputable def swapTwoEdges {V : Type*} (G : SimpleGraph V) (u₁ u₂ x y : V) :
    SimpleGraph V :=
  G.deleteEdges {s(u₁, u₂), s(x, y)} ⊔ SimpleGraph.edge u₁ y ⊔ SimpleGraph.edge u₂ x

private lemma swap_distinct_and_nonadj {V : Type*} {G : SimpleGraph V} {v₀ u₁ u₂ x y : V}
    (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y) (hv0_u : G.Reachable v₀ u₁)
    (hv0_x : ¬ G.Reachable v₀ x) :
    u₁ ≠ u₂ ∧ x ≠ y ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ u₂ ≠ x ∧ u₂ ≠ y ∧
      ¬ G.Adj u₁ x ∧ ¬ G.Adj u₁ y ∧ ¬ G.Adj u₂ x ∧ ¬ G.Adj u₂ y := by
  have hv0_u2 : G.Reachable v₀ u₂ := hv0_u.trans h12.reachable
  have hv0_y : ¬ G.Reachable v₀ y := fun h ↦ hv0_x (h.trans hxy.symm.reachable)
  have h1x : u₁ ≠ x := fun h ↦ hv0_x (h ▸ hv0_u)
  have h1y : u₁ ≠ y := fun h ↦ hv0_y (h ▸ hv0_u)
  have h2x : u₂ ≠ x := fun h ↦ hv0_x (h ▸ hv0_u2)
  have h2y : u₂ ≠ y := fun h ↦ hv0_y (h ▸ hv0_u2)
  refine ⟨h12.ne, hxy.ne, h1x, h1y, h2x, h2y, fun h ↦ hv0_x (hv0_u.trans h.reachable),
    fun h ↦ hv0_y (hv0_u.trans h.reachable), fun h ↦ hv0_x (hv0_u2.trans h.reachable),
    fun h ↦ hv0_y (hv0_u2.trans h.reachable)⟩

private lemma swapTwoEdges_adj_iff {V : Type*} {G : SimpleGraph V} {u₁ u₂ x y a b : V}
    (hne : u₁ ≠ u₂ ∧ x ≠ y ∧ u₁ ≠ x ∧ u₁ ≠ y ∧ u₂ ≠ x ∧ u₂ ≠ y ∧
      ¬ G.Adj u₁ x ∧ ¬ G.Adj u₁ y ∧ ¬ G.Adj u₂ x ∧ ¬ G.Adj u₂ y) :
    (swapTwoEdges G u₁ u₂ x y).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u₁, u₂) ∧ s(a, b) ≠ s(x, y)) ∨
        s(a, b) = s(u₁, y) ∨ s(a, b) = s(u₂, x) := by
  rcases hne with ⟨_, _, _, h1y, h2x, _⟩
  simp only [swapTwoEdges, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, SimpleGraph.edge_adj]
  constructor
  · rintro ((⟨hG, hne1, hne2⟩ | ⟨h1, _⟩) | ⟨h2, _⟩)
    · exact Or.inl ⟨hG, hne1, hne2⟩
    · exact Or.inr (Or.inl (Sym2.eq_iff.mpr h1))
    · exact Or.inr (Or.inr (Sym2.eq_iff.mpr h2))
  · rintro (⟨hG, hne1, hne2⟩ | h1 | h2)
    · exact Or.inl (Or.inl ⟨hG, hne1, hne2⟩)
    · refine Or.inl (Or.inr ⟨Sym2.eq_iff.mp h1, ?_⟩)
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1y
      · exact h1y.symm
    · refine Or.inr ⟨Sym2.eq_iff.mp h2, ?_⟩
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2x
      · exact h2x.symm

private lemma swapTwoEdges_isRealization {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) {v₀ u₁ u₂ x y : V}
    (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y) (hv0_u : G.Reachable v₀ u₁)
    (hv0_x : ¬ G.Reachable v₀ x)
    (hdeg1 : (S u₁).degree = (S x).degree) (hdeg2 : (S u₂).degree = (S y).degree) :
    IsSimpleEnsembleRealization (swapTwoEdges G u₁ u₂ x y) S := by
  classical
  let G' := swapTwoEdges G u₁ u₂ x y
  have hne := swap_distinct_and_nonadj h12 hxy hv0_u hv0_x
  rcases hne with ⟨h12_ne, hxy_ne, h1x, h1y, h2x, h2y, hn1x, hn1y, hn2x, hn2y⟩
  have hadj : ∀ a b : V, G'.Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u₁, u₂) ∧ s(a, b) ≠ s(x, y)) ∨
        s(a, b) = s(u₁, y) ∨ s(a, b) = s(u₂, x) := fun a b ↦
    swapTwoEdges_adj_iff ⟨h12_ne, hxy_ne, h1x, h1y, h2x, h2y, hn1x, hn1y, hn2x, hn2y⟩
  have s_disj : ∀ {a b c d : V}, a ≠ c → a ≠ d → s(a, b) ≠ s(c, d) := fun hac had h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have s_mem_l : ∀ {a b z : V}, a ≠ b → s(a, z) = s(a, b) → z = b := fun hab h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨h', _⟩
    · rfl
    · exact absurd h' hab
  have s_mem_r : ∀ {a b z : V}, a ≠ b → s(a, z) = s(b, a) → z = b := fun hab h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, rfl⟩
    · exact absurd h' hab
    · rfl
  have hNu1 : G'.neighborFinset u₁ = insert y ((G.neighborFinset u₁).erase u₂) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro (⟨hGz, hne1, _⟩ | h1y' | h2x')
      · exact Or.inr ⟨fun h ↦ hne1 (by rw [h]), hGz⟩
      · exact Or.inl (s_mem_l h1y h1y')
      · exact absurd h2x' (s_disj h12_ne h1x)
    · rintro (rfl | ⟨hzu2, hGz⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hGz, fun h ↦ hzu2 (s_mem_l h12_ne h), s_disj h1x h1y⟩
  have hNu2 : G'.neighborFinset u₂ = insert x ((G.neighborFinset u₂).erase u₁) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro (⟨hGz, hne1, _⟩ | h1y' | h2x')
      · exact Or.inr ⟨fun h ↦ hne1 (by rw [h, Sym2.eq_swap]), hGz⟩
      · exact absurd h1y' (s_disj h12_ne.symm h2y)
      · exact Or.inl (s_mem_l h2x h2x')
    · rintro (rfl | ⟨hzu1, hGz⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hGz, fun h ↦ hzu1 (s_mem_r h12_ne.symm h), s_disj h2x h2y⟩
  have hNx : G'.neighborFinset x = insert u₂ ((G.neighborFinset x).erase y) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro (⟨hGz, _, hne2⟩ | h1y' | h2x')
      · exact Or.inr ⟨fun h ↦ hne2 (by rw [h]), hGz⟩
      · exact absurd h1y' (s_disj h1x.symm hxy_ne)
      · exact Or.inl (s_mem_r h2x.symm h2x')
    · rintro (rfl | ⟨hzy, hGz⟩)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inl ⟨hGz, s_disj h1x.symm h2x.symm, fun h ↦ hzy (s_mem_l hxy_ne h)⟩
  have hNy : G'.neighborFinset y = insert u₁ ((G.neighborFinset y).erase x) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro (⟨hGz, _, hne2⟩ | h1y' | h2x')
      · exact Or.inr ⟨fun h ↦ hne2 (by rw [h, Sym2.eq_swap]), hGz⟩
      · exact Or.inl (s_mem_r h1y.symm h1y')
      · exact absurd h2x' (s_disj h2y.symm hxy_ne.symm)
    · rintro (rfl | ⟨hzx, hGz⟩)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl ⟨hGz, s_disj h1y.symm h2y.symm, fun h ↦ hzx (s_mem_r hxy_ne.symm h)⟩
  have hNrest : ∀ z, z ≠ u₁ → z ≠ u₂ → z ≠ x → z ≠ y →
      G'.neighborFinset z = G.neighborFinset z := by
    intro z hz1 hz2 hzx hzy
    ext w
    rw [SimpleGraph.mem_neighborFinset, hadj, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, fun hGz ↦ Or.inl ⟨hGz, s_disj hz1 hz2, s_disj hzx hzy⟩⟩
    rintro (⟨hGz, _⟩ | h1y' | h2x')
    · exact hGz
    · exact absurd h1y' (s_disj hz1 hzy)
    · exact absurd h2x' (s_disj hz2 hzx)
  have hdegG : ∀ z : V, G'.degree z = G.degree z := by
    intro z
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hz1 : z = u₁
    · subst hz1
      have hpos : 0 < (G.neighborFinset z).card :=
        Finset.card_pos.mpr ⟨u₂, (SimpleGraph.mem_neighborFinset ..).mpr h12⟩
      rw [hNu1, Finset.card_insert_of_notMem
          (fun h ↦ hn1y ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h))),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr h12)]
      omega
    · by_cases hz2 : z = u₂
      · subst hz2
        have hpos : 0 < (G.neighborFinset z).card :=
          Finset.card_pos.mpr ⟨u₁, (SimpleGraph.mem_neighborFinset ..).mpr h12.symm⟩
        rw [hNu2, Finset.card_insert_of_notMem
            (fun h ↦ hn2x ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h))),
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr h12.symm)]
        omega
      · by_cases hzx : z = x
        · subst hzx
          have hpos : 0 < (G.neighborFinset z).card :=
            Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset ..).mpr hxy⟩
          rw [hNx, Finset.card_insert_of_notMem
              (fun h ↦ hn2x ((SimpleGraph.mem_neighborFinset ..).mp
                (Finset.mem_of_mem_erase h)).symm),
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hxy)]
          omega
        · by_cases hzy : z = y
          · subst hzy
            have hpos : 0 < (G.neighborFinset z).card :=
              Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset ..).mpr hxy.symm⟩
            rw [hNy, Finset.card_insert_of_notMem
                (fun h ↦ hn1y ((SimpleGraph.mem_neighborFinset ..).mp
                  (Finset.mem_of_mem_erase h)).symm),
              Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hxy.symm)]
            omega
          · rw [hNrest z hz1 hz2 hzx hzy]
  have hswap_labels : ∀ {a b c : V}, b ∈ G.neighborFinset a →
      c ∉ (G.neighborFinset a).erase b → G.degree c = G.degree b →
      ((insert c ((G.neighborFinset a).erase b)).val.map fun w ↦ G.degree w) =
        (G.neighborFinset a).val.map fun w ↦ G.degree w := by
    intro a b c hmem hnot hcd
    rw [Finset.insert_val_of_notMem hnot, Finset.erase_val, Multiset.map_cons, hcd]
    have hcons := Multiset.cons_erase (Finset.mem_val.mpr hmem)
    conv_rhs => rw [← hcons]
    simp
  rw [isSimpleEnsembleRealization_iff]
  intro z
  rw [← isSimpleEnsembleRealization_iff.mp hG z, simpleStubLabels_eq_map_degree,
    simpleStubLabels_eq_map_degree]
  have hmap : ((G'.neighborFinset z).val.map fun w ↦ G'.degree w) =
      ((G'.neighborFinset z).val.map fun w ↦ G.degree w) :=
    Multiset.map_congr rfl fun w _ ↦ hdegG w
  rw [hmap]
  have hd_eq : ∀ w : V, G.degree w = (S w).degree := fun w ↦ by
    rw [← G.ncard_neighborSet w, hG.ncard_neighborSet_eq w]
  by_cases hz1 : z = u₁
  · subst hz1; rw [hNu1]
    exact hswap_labels ((SimpleGraph.mem_neighborFinset ..).mpr h12)
      (fun h ↦ hn1y ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h)))
      (by rw [hd_eq y, hd_eq u₂, hdeg2])
  · by_cases hz2 : z = u₂
    · subst hz2; rw [hNu2]
      exact hswap_labels ((SimpleGraph.mem_neighborFinset ..).mpr h12.symm)
        (fun h ↦ hn2x ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h)))
        (by rw [hd_eq x, hd_eq u₁, hdeg1])
    · by_cases hzx : z = x
      · subst hzx; rw [hNx]
        exact hswap_labels ((SimpleGraph.mem_neighborFinset ..).mpr hxy)
          (fun h ↦ hn2x ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h)).symm)
          (by rw [hd_eq u₂, hd_eq y, hdeg2])
      · by_cases hzy : z = y
        · subst hzy; rw [hNy]
          exact hswap_labels ((SimpleGraph.mem_neighborFinset ..).mpr hxy.symm)
            (fun h ↦ hn1y ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase h)).symm)
            (by rw [hd_eq u₁, hd_eq x, hdeg1])
        · rw [hNrest z hz1 hz2 hzx hzy]

private lemma swapTwoEdges_colorInducedSubgraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) {v₀ u₁ u₂ x y : V}
    (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y) (hv0_u : G.Reachable v₀ u₁)
    (hv0_x : ¬ G.Reachable v₀ x)
    (hdeg1 : (S u₁).degree = (S x).degree) (hdeg2 : (S u₂).degree = (S y).degree)
    {I : Finset (Sym2 ℕ)} (hc : stubColor S u₁ u₂ ∉ I) :
    colorInducedSubgraph (swapTwoEdges G u₁ u₂ x y) I = colorInducedSubgraph G I := by
  have hG' := swapTwoEdges_isRealization hG h12 hxy hv0_u hv0_x hdeg1 hdeg2
  have hne := swap_distinct_and_nonadj h12 hxy hv0_u hv0_x
  have hcol_xy : stubColor S x y = stubColor S u₁ u₂ := by
    simp [stubColor, hdeg1, hdeg2]
  have hcol_1y : stubColor S u₁ y = stubColor S u₁ u₂ := by
    simp [stubColor, hdeg2]
  have hcol_2x : stubColor S u₂ x = stubColor S u₁ u₂ := by
    simp [stubColor, hdeg1, Sym2.eq_swap]
  ext a b
  rw [colorInducedSubgraph_adj_iff_realization hG', colorInducedSubgraph_adj_iff_realization hG]
  refine and_congr_left fun hmem ↦ ?_
  rw [swapTwoEdges_adj_iff hne]
  have hnot12 : s(a, b) ≠ s(u₁, u₂) := fun h ↦ hc <| by
    have := congrArg (sym2StubColor S) h
    rw [sym2StubColor_mk, sym2StubColor_mk] at this
    exact this ▸ hmem
  have hnotxy : s(a, b) ≠ s(x, y) := fun h ↦ hc <| by
    have := congrArg (sym2StubColor S) h
    rw [sym2StubColor_mk, sym2StubColor_mk, hcol_xy] at this
    exact this ▸ hmem
  have hnot1y : s(a, b) ≠ s(u₁, y) := fun h ↦ hc <| by
    have := congrArg (sym2StubColor S) h
    rw [sym2StubColor_mk, sym2StubColor_mk, hcol_1y] at this
    exact this ▸ hmem
  have hnot2x : s(a, b) ≠ s(u₂, x) := fun h ↦ hc <| by
    have := congrArg (sym2StubColor S) h
    rw [sym2StubColor_mk, sym2StubColor_mk, hcol_2x] at this
    exact this ▸ hmem
  simp [hnot12, hnotxy, hnot1y, hnot2x]

private lemma reachable_deleteEdges_or_of_adj {V : Type*} {H : SimpleGraph V} {a b : V}
    (hab : H.Adj a b) {z : V} (hz : H.Reachable a z) :
    (H.deleteEdges {s(a, b)}).Reachable a z ∨ (H.deleteEdges {s(a, b)}).Reachable b z := by
  suffices hwalk : ∀ {y z : V} (p : H.Walk y z),
      (H.deleteEdges {s(a, b)}).Reachable y z ∨
        (H.deleteEdges {s(a, b)}).Reachable a z ∨
        (H.deleteEdges {s(a, b)}).Reachable b z by
    obtain ⟨p⟩ := hz
    rcases hwalk p with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  intro y z p
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons u v w huv q ih =>
    rcases ih with hvw | haw | hbw
    · by_cases he : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inr hvw)
        · exact Or.inr (Or.inl hvw)
      · exact Or.inl (SimpleGraph.Reachable.trans
          (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩)) hvw)
    · exact Or.inr (Or.inl haw)
    · exact Or.inr (Or.inr hbw)

private lemma reachable_deleteEdges_pair_of_disjoint {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} {c d a z : V} (hcd : G.Adj c d)
    (hdisj : ¬ G.Reachable a c) (hdel : (G.deleteEdges {e}).Reachable a z) :
    (G.deleteEdges {e, s(c, d)}).Reachable a z := by
  obtain ⟨p⟩ := hdel
  have hwalk : ∀ {u w : V} (q : (G.deleteEdges {e}).Walk u w),
      G.Reachable a u → (G.deleteEdges {e, s(c, d)}).Reachable u w := by
    intro u w q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons u₁ u₂ u₃ hu₁₂ r ih =>
      intro hau₁
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hu₁₂
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
        (ih (hau₁.trans hu₁₂.1.reachable))
      rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hu₁₂.1, hu₁₂.2, fun he ↦ ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj hau₁
      · exact hdisj (hau₁.trans hcd.symm.reachable)
  exact hwalk p (SimpleGraph.Reachable.refl a)

private lemma reachable_deleteEdges_pair_of_outside {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ x y a z : V} (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y)
    (hnu : ¬ G.Reachable a u₁) (hnx : ¬ G.Reachable a x) (h : G.Reachable a z) :
    (G.deleteEdges {s(u₁, u₂), s(x, y)}).Reachable a z := by
  obtain ⟨p⟩ := h
  have hwalk : ∀ {u w : V} (q : G.Walk u w),
      G.Reachable a u → (G.deleteEdges {s(u₁, u₂), s(x, y)}).Reachable u w := by
    intro u w q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons v₁ v₂ v₃ hv₁₂ r ih =>
      intro hav₁
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_)
        (ih (hav₁.trans hv₁₂.reachable))
      rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hv₁₂, fun he ↦ ?_, fun he ↦ ?_⟩
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnu hav₁
        · exact hnu (hav₁.trans h12.symm.reachable)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnx hav₁
        · exact hnx (hav₁.trans hxy.symm.reachable)
  exact hwalk p (SimpleGraph.Reachable.refl a)

private lemma swapTwoEdges_le_of_deleteEdges {V : Type*} (G : SimpleGraph V) (u₁ u₂ x y : V) :
    G.deleteEdges {s(u₁, u₂), s(x, y)} ≤ swapTwoEdges G u₁ u₂ x y :=
  le_sup_of_le_left le_sup_left

private lemma swapTwoEdges_component_map {V : Type*} {G : SimpleGraph V} {v₀ u₁ u₂ x y : V}
    (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y) (hv0_u : G.Reachable v₀ u₁)
    (hv0_x : ¬ G.Reachable v₀ x) :
    ∃ φ : G.ConnectedComponent → (swapTwoEdges G u₁ u₂ x y).ConnectedComponent,
      Function.Surjective φ ∧
      φ (G.connectedComponentMk u₁) = (swapTwoEdges G u₁ u₂ x y).connectedComponentMk u₁ ∧
      φ (G.connectedComponentMk x) = (swapTwoEdges G u₁ u₂ x y).connectedComponentMk x := by
  classical
  let G' := swapTwoEdges G u₁ u₂ x y
  let φ : G.ConnectedComponent → G'.ConnectedComponent := fun C ↦
    if C = G.connectedComponentMk u₁ then G'.connectedComponentMk u₁
    else if C = G.connectedComponentMk x then G'.connectedComponentMk x
    else G'.connectedComponentMk C.exists_rep.choose
  have hne := swap_distinct_and_nonadj h12 hxy hv0_u hv0_x
  have hadj := fun a b ↦ swapTwoEdges_adj_iff (a := a) (b := b) hne
  have hG'1y : G'.Adj u₁ y := (hadj u₁ y).mpr (Or.inr (Or.inl rfl))
  have hG'x2 : G'.Adj x u₂ := (hadj x u₂).mpr (Or.inr (Or.inr Sym2.eq_swap))
  have hCux : G.connectedComponentMk u₁ ≠ G.connectedComponentMk x := fun heq ↦
    hv0_x (hv0_u.trans (SimpleGraph.ConnectedComponent.eq.mp heq))
  have hle : G.deleteEdges {s(u₁, u₂), s(x, y)} ≤ G' := swapTwoEdges_le_of_deleteEdges G u₁ u₂ x y
  have hpair : ({s(x, y), s(u₁, u₂)} : Set (Sym2 V)) = {s(u₁, u₂), s(x, y)} := Set.pair_comm _ _
  refine ⟨φ, fun C' ↦ ?_, by simp [φ, G'], by simp [φ, G', hCux.symm]⟩
  obtain ⟨z, hz⟩ := C'.exists_rep
  subst hz
  by_cases hzu : G.connectedComponentMk z = G.connectedComponentMk u₁
  · have hruz : G.Reachable u₁ z := (SimpleGraph.ConnectedComponent.eq.mp hzu).symm
    rcases reachable_deleteEdges_or_of_adj h12 hruz with h1z | h2z
    · have h' : G'.Reachable u₁ z := (reachable_deleteEdges_pair_of_disjoint hxy
        (fun h ↦ hv0_x (hv0_u.trans h)) h1z).mono hle
      exact ⟨G.connectedComponentMk u₁, by
        simp only [φ, ↓reduceIte]
        exact SimpleGraph.ConnectedComponent.eq.mpr h'⟩
    · have h' : G'.Reachable u₂ z := (reachable_deleteEdges_pair_of_disjoint hxy
        (fun h ↦ hv0_x (hv0_u.trans (h12.reachable.trans h))) h2z).mono hle
      exact ⟨G.connectedComponentMk x, by
        simp only [φ, hCux.symm, ↓reduceIte]
        exact SimpleGraph.ConnectedComponent.eq.mpr (hG'x2.reachable.trans h')⟩
  · by_cases hzx : G.connectedComponentMk z = G.connectedComponentMk x
    · have hrxz : G.Reachable x z := (SimpleGraph.ConnectedComponent.eq.mp hzx).symm
      rcases reachable_deleteEdges_or_of_adj hxy hrxz with hxz | hyz
      · have hdel : (G.deleteEdges {s(u₁, u₂), s(x, y)}).Reachable x z := hpair ▸
          reachable_deleteEdges_pair_of_disjoint h12 (fun h ↦ hv0_x (hv0_u.trans h.symm)) hxz
        exact ⟨G.connectedComponentMk x, by
          simp only [φ, hCux.symm, ↓reduceIte]
          exact SimpleGraph.ConnectedComponent.eq.mpr (hdel.mono hle)⟩
      · have hdel : (G.deleteEdges {s(u₁, u₂), s(x, y)}).Reachable y z := hpair ▸
          reachable_deleteEdges_pair_of_disjoint h12
            (fun h ↦ hv0_x (hv0_u.trans (h.symm.trans hxy.symm.reachable))) hyz
        exact ⟨G.connectedComponentMk u₁, by
          simp only [φ, ↓reduceIte]
          exact SimpleGraph.ConnectedComponent.eq.mpr (hG'1y.reachable.trans (hdel.mono hle))⟩
    · let C := G.connectedComponentMk z
      let w := C.exists_rep.choose
      have hCw : G.connectedComponentMk w = C := C.exists_rep.choose_spec
      have hrwz : G.Reachable w z := SimpleGraph.ConnectedComponent.eq.mp hCw
      have hnu : ¬ G.Reachable w u₁ := fun h ↦
        hzu (SimpleGraph.ConnectedComponent.eq.mpr (hrwz.symm.trans h))
      have hnx : ¬ G.Reachable w x := fun h ↦
        hzx (SimpleGraph.ConnectedComponent.eq.mpr (hrwz.symm.trans h))
      have h' : G'.Reachable w z :=
        (reachable_deleteEdges_pair_of_outside h12 hxy hnu hnx hrwz).mono hle
      exact ⟨C, by
        simp only [φ, C, hzu, hzx, ↓reduceIte]
        exact SimpleGraph.ConnectedComponent.eq.mpr h'⟩

private lemma swapTwoEdges_card_connectedComponent_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v₀ u₁ u₂ x y : V} (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y)
    (hv0_u : G.Reachable v₀ u₁) (hv0_x : ¬ G.Reachable v₀ x) :
    Fintype.card (swapTwoEdges G u₁ u₂ x y).ConnectedComponent ≤
      Fintype.card G.ConnectedComponent := by
  classical
  obtain ⟨φ, hsurj, _⟩ := swapTwoEdges_component_map h12 hxy hv0_u hv0_x
  exact Fintype.card_le_of_surjective φ hsurj

private lemma swapTwoEdges_card_connectedComponent_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v₀ u₁ u₂ x y : V} (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y)
    (hv0_u : G.Reachable v₀ u₁) (hv0_x : ¬ G.Reachable v₀ x)
    (hnb : ¬ G.IsBridge s(u₁, u₂) ∨ ¬ G.IsBridge s(x, y)) :
    Fintype.card (swapTwoEdges G u₁ u₂ x y).ConnectedComponent <
      Fintype.card G.ConnectedComponent := by
  classical
  let G' := swapTwoEdges G u₁ u₂ x y
  obtain ⟨φ, hsurj, hφu, hφx⟩ := swapTwoEdges_component_map h12 hxy hv0_u hv0_x
  have hne := swap_distinct_and_nonadj h12 hxy hv0_u hv0_x
  have hadj := fun a b ↦ swapTwoEdges_adj_iff (a := a) (b := b) hne
  have hG'1y : G'.Adj u₁ y := (hadj u₁ y).mpr (Or.inr (Or.inl rfl))
  have hG'2x : G'.Adj u₂ x := (hadj u₂ x).mpr (Or.inr (Or.inr rfl))
  have hle : G.deleteEdges {s(u₁, u₂), s(x, y)} ≤ G' := swapTwoEdges_le_of_deleteEdges G u₁ u₂ x y
  have hpair : ({s(x, y), s(u₁, u₂)} : Set (Sym2 V)) = {s(u₁, u₂), s(x, y)} := Set.pair_comm _ _
  have hCux : G.connectedComponentMk u₁ ≠ G.connectedComponentMk x := fun heq ↦
    hv0_x (hv0_u.trans (SimpleGraph.ConnectedComponent.eq.mp heq))
  have hφ_eq : φ (G.connectedComponentMk u₁) = φ (G.connectedComponentMk x) := by
    rw [hφu, hφx]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    rcases hnb with hnb1 | hnb2
    · rw [SimpleGraph.isBridge_iff, not_not] at hnb1
      have h' : G'.Reachable u₁ u₂ := (reachable_deleteEdges_pair_of_disjoint hxy
        (fun h ↦ hv0_x (hv0_u.trans h)) hnb1).mono hle
      exact h'.trans hG'2x.reachable
    · rw [SimpleGraph.isBridge_iff, not_not] at hnb2
      have hdel : (G.deleteEdges {s(u₁, u₂), s(x, y)}).Reachable x y := hpair ▸
        reachable_deleteEdges_pair_of_disjoint h12 (fun h ↦ hv0_x (hv0_u.trans h.symm)) hnb2
      exact hG'1y.reachable.trans (hdel.mono hle).symm
  let ψ : {C : G.ConnectedComponent // C ≠ G.connectedComponentMk u₁} → G'.ConnectedComponent :=
    fun C ↦ φ C.1
  have hψ_surj : Function.Surjective ψ := fun C' ↦ by
    obtain ⟨C, rfl⟩ := hsurj C'
    by_cases hC : C = G.connectedComponentMk u₁
    · exact ⟨⟨G.connectedComponentMk x, hCux.symm⟩, by dsimp only [ψ]; rw [hC, hφ_eq]⟩
    · exact ⟨⟨C, hC⟩, rfl⟩
  have hcard_lt : Fintype.card {C : G.ConnectedComponent // C ≠ G.connectedComponentMk u₁} <
      Fintype.card G.ConnectedComponent := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card G.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk v₀⟩
    omega
  exact lt_of_le_of_lt (Fintype.card_le_of_surjective ψ hψ_surj) hcard_lt

private lemma swapTwoEdges_separated_of_bridges {V : Type*} {G : SimpleGraph V}
    {v₀ u₁ u₂ x y a b : V} (h12 : G.Adj u₁ u₂) (hxy : G.Adj x y)
    (hv0_u : G.Reachable v₀ u₁) (hv0_x : ¬ G.Reachable v₀ x)
    (hb1 : G.IsBridge s(u₁, u₂)) (hb2 : G.IsBridge s(x, y))
    (hsep : ((G.deleteEdges {s(u₁, u₂)}).Reachable u₁ a ∧
        (G.deleteEdges {s(u₁, u₂)}).Reachable u₂ b) ∨
      ((G.deleteEdges {s(u₁, u₂)}).Reachable u₂ a ∧
        (G.deleteEdges {s(u₁, u₂)}).Reachable u₁ b)) :
    ¬ (swapTwoEdges G u₁ u₂ x y).Reachable a b := by
  let G' := swapTwoEdges G u₁ u₂ x y
  let G_del := G.deleteEdges {s(u₁, u₂), s(x, y)}
  let S_set : Set V := {z | G_del.Reachable u₁ z ∨ G_del.Reachable y z}
  have hG_del_le : G_del ≤ G := SimpleGraph.deleteEdges_le _
  have hG_del_le1 : G_del ≤ G.deleteEdges {s(u₁, u₂)} :=
    SimpleGraph.deleteEdges_anti (by simp)
  have hG_del_le2 : G_del ≤ G.deleteEdges {s(x, y)} :=
    SimpleGraph.deleteEdges_anti (by simp)
  have hu2_not : u₂ ∉ S_set := by
    rintro (h12' | hy2)
    · exact (SimpleGraph.isBridge_iff.mp hb1) (h12'.mono hG_del_le1)
    · exact hv0_x (hv0_u.trans ((h12.reachable.trans (hy2.mono hG_del_le).symm).trans
        hxy.symm.reachable))
  have hx_not : x ∉ S_set := by
    rintro (h1x | hyx)
    · exact hv0_x (hv0_u.trans (h1x.mono hG_del_le))
    · exact (SimpleGraph.isBridge_iff.mp hb2) (hyx.symm.mono hG_del_le2)
  have hne := swap_distinct_and_nonadj h12 hxy hv0_u hv0_x
  have hclosed : ∀ {z w : V}, z ∈ S_set → G'.Adj z w → w ∈ S_set := by
    intro z w hz hzw
    rw [swapTwoEdges_adj_iff hne] at hzw
    rcases hzw with ⟨hGzw, hne1, hne2⟩ | h1y | h2x
    · have hdel : G_del.Adj z w := SimpleGraph.deleteEdges_adj.mpr ⟨hGzw, by simp [hne1, hne2]⟩
      rcases hz with h1z | hyz
      · exact Or.inl (h1z.trans hdel.reachable)
      · exact Or.inr (hyz.trans hdel.reachable)
    · rcases Sym2.eq_iff.mp h1y with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl _)
      · exact Or.inl (SimpleGraph.Reachable.refl _)
    · rcases Sym2.eq_iff.mp h2x with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hz hu2_not
      · exact absurd hz hx_not
  have hreach_iff : ∀ {z w : V}, G'.Reachable z w → (z ∈ S_set ↔ w ∈ S_set) := by
    intro z w hzw
    have hdir : ∀ {p q : V}, G'.Reachable p q → p ∈ S_set → q ∈ S_set := by
      intro p q ⟨r⟩
      induction r with
      | nil => exact id
      | @cons p₁ p₂ p₃ hp₁₂ _ ih => exact fun hp₁ ↦ ih (hclosed hp₁ hp₁₂)
    exact ⟨hdir hzw, hdir hzw.symm⟩
  have h1_in : ∀ {z : V}, (G.deleteEdges {s(u₁, u₂)}).Reachable u₁ z → z ∈ S_set := fun h ↦
    Or.inl (reachable_deleteEdges_pair_of_disjoint hxy (fun h' ↦ hv0_x (hv0_u.trans h')) h)
  have h2_out : ∀ {z : V}, (G.deleteEdges {s(u₁, u₂)}).Reachable u₂ z → z ∉ S_set := by
    intro z hz hzin
    have hz' : G_del.Reachable u₂ z := reachable_deleteEdges_pair_of_disjoint hxy
      (fun h' ↦ hv0_x (hv0_u.trans (h12.reachable.trans h'))) hz
    rcases hzin with h1z | hyz
    · exact hu2_not (Or.inl (h1z.trans hz'.symm))
    · exact hu2_not (Or.inr (hyz.trans hz'.symm))
  intro hreach
  have hiff := hreach_iff hreach
  rcases hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact h2_out hb (hiff.mp (h1_in ha))
  · exact h2_out ha (hiff.mpr (h1_in hb))

private lemma walk_split_at_mem_edges {V : Type*} {H : SimpleGraph V} {u₁ u₂ : V} :
    ∀ {a b : V} (w : H.Walk a b), w.edges.Nodup → s(u₁, u₂) ∈ w.edges →
      ((H.deleteEdges {s(u₁, u₂)}).Reachable u₁ a ∧
          (H.deleteEdges {s(u₁, u₂)}).Reachable u₂ b) ∨
        ((H.deleteEdges {s(u₁, u₂)}).Reachable u₂ a ∧
          (H.deleteEdges {s(u₁, u₂)}).Reachable u₁ b)
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, @SimpleGraph.Walk.cons _ _ _ v _ hav r, hnodup, hmem => by
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    rcases hmem with hhead | htail
    · have hnot : s(u₁, u₂) ∉ r.edges := fun h ↦ hnodup.1 (hhead ▸ h)
      have hrb : (H.deleteEdges {s(u₁, u₂)}).Reachable v b :=
        ⟨r.transfer (H.deleteEdges {s(u₁, u₂)}) fun e he ↦ by
          rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨r.edges_subset_edgeSet he, fun heq ↦ hnot (heq ▸ he)⟩⟩
      rcases Sym2.eq_iff.mp hhead.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hrb⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hrb⟩
    · have hne : s(a, v) ≠ s(u₁, u₂) := fun heq ↦ hnodup.1 (heq ▸ htail)
      have hdel_va : (H.deleteEdges {s(u₁, u₂)}).Adj v a :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hav.symm, fun h ↦ hne (Sym2.eq_swap.trans h)⟩
      rcases walk_split_at_mem_edges r hnodup.2 htail with ⟨h1v, h2b⟩ | ⟨h2v, h1b⟩
      · exact Or.inl ⟨h1v.trans hdel_va.reachable, h2b⟩
      · exact Or.inr ⟨h2v.trans hdel_va.reachable, h1b⟩

end SwapAndBridges

/-! ### 3. Forest and Tree Realizations (`theo:tree-realizations`) -/

section ForestAndTree

private lemma simple_realizable_of_forest_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ)
    (hmulti : IsMultigraphEnsembleRealizable S)
    (hfor : ∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S)) :
    IsSimpleEnsembleRealizable S := by
  classical
  have hcond : EnsembleMultigraphCond Δ S :=
    (isMultigraphEnsembleRealizable_iff_cond hdeg hlab).mp hmulti
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, hlab v⟩
  obtain ⟨_, hcross⟩ := (ensembleMultigraphCond_iff_degSeq hsub).mp hcond
  refine (isSimpleEnsembleRealizable_iff_cond hdeg hlab).mpr (ensembleSimpleCond_iff.mpr
    ⟨hcond, ?_, ?_⟩)
  · intro i hi k _
    have hsubI : ({s(i, i)} : Finset (Sym2 ℕ)) ⊆ colorSet Δ := by
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      exact mk_mem_colorSet_iff.mpr ⟨Finset.mem_Icc.mp hi, Finset.mem_Icc.mp hi⟩
    have hgi := (hfor {s(i, i)} hsubI).isGraphical
    have hseq : multiChromaticDegSeq {s(i, i)} S = monoDegSeq i S := by
      ext v; simp
    rw [hseq] at hgi
    exact ((SimpleGraph.isGraphical_comp_equiv (Tuple.sortDesc (monoDegSeq i S))
      (monoDegSeq i S)).mpr hgi).isErdosGallaiPrefix k
  · intro i hi j hj hij k hk
    have hright_le : ∀ w, bipartiteDegRight i j S w ≤ Δ := fun w ↦ by
      rw [bipartiteDegRight_apply]
      split_ifs
      · rw [StubStar.count_def]
        exact (Multiset.count_le_card i (S w).labels).trans
          (by rw [← StubStar.degree_def]; exact hdeg w)
      · exact Nat.zero_le Δ
    have hsubI : ({s(i, j)} : Finset (Sym2 ℕ)) ⊆ colorSet Δ := by
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      exact mk_mem_colorSet_iff.mpr ⟨Finset.mem_Icc.mp hi, Finset.mem_Icc.mp hj⟩
    obtain ⟨_, hsum_le⟩ :=
      (SimpleGraph.isForestRealizable_iff_even_and_sum_le _).mp (hfor {s(i, j)} hsubI)
    have hdeg_eq : ∀ v, multiChromaticDegSeq {s(i, j)} S v =
        bipartiteDegLeft i j S v + bipartiteDegRight i j S v := fun v ↦ by
      simp only [multiChromaticDegSeq_apply, multiChromaticDeg_singleton, chromaticDeg_def,
        bipartiteDegLeft_apply, bipartiteDegRight_apply]
      by_cases hvi : (S v).degree = i
      · simp [hvi, hij]
      · by_cases hvj : (S v).degree = j <;> simp [hvi, hvj, hij.symm]
    have hsum_eq : ∑ v, multiChromaticDegSeq {s(i, j)} S v =
        2 * ∑ v, bipartiteDegLeft i j S v := by
      simp_rw [hdeg_eq, Finset.sum_add_distrib, ← hcross i hi j hj hij, two_mul]
    have hcard_le : (Finset.univ.filter fun v ↦ 0 < multiChromaticDegSeq {s(i, j)} S v).card ≤
        (Finset.univ.filter fun v ↦ 0 < bipartiteDegLeft i j S v).card +
          (Finset.univ.filter fun v ↦ 0 < bipartiteDegRight i j S v).card := by
      have hsubF : Finset.univ.filter (fun v ↦ 0 < multiChromaticDegSeq {s(i, j)} S v) ⊆
          Finset.univ.filter (fun v ↦ 0 < bipartiteDegLeft i j S v) ∪
            Finset.univ.filter (fun v ↦ 0 < bipartiteDegRight i j S v) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_eq] at hv
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact (Finset.card_le_card hsubF).trans (Finset.card_union_le _ _)
    rw [hsum_eq] at hsum_le
    have hbip_for : SimpleGraph.IsBipartiteForestRealizable
        (bipartiteDegLeft i j S) (bipartiteDegRight i j S) := by
      rw [SimpleGraph.isBipartiteForestRealizable_iff_sum_eq_and_le]
      refine ⟨hcross i hi j hj hij, ?_⟩
      rcases hsum_le with h0 | hle
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hbip_gr := (SimpleGraph.isBipartiteGraphical_iff_galeRyser_le _ _ hright_le).mp
      hbip_for.isBipartiteGraphical
    exact hbip_gr.2 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

private def edgeColors {V : Type*} [DecidableEq V] (S : V → StubStar)
    (es : List (Sym2 V)) : Finset (Sym2 ℕ) :=
  es.toFinset.image (sym2StubColor S)

private lemma mem_edgeColors_of_mem {V : Type*} [DecidableEq V] {S : V → StubStar}
    {es : List (Sym2 V)} {a b : V} (h : s(a, b) ∈ es) :
    stubColor S a b ∈ edgeColors S es :=
  Finset.mem_image.mpr ⟨s(a, b), List.mem_toFinset.mpr h, sym2StubColor_mk S a b⟩

private lemma edgeColors_subset_colorSet {V : Type*} [Fintype V] [DecidableEq V] {Δ : ℕ}
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S)
    (hdeg : ∀ v, (S v).degree ≤ Δ) {a b : V} (p : G.Walk a b) :
    edgeColors S p.edges ⊆ colorSet Δ := by
  intro c hc
  rw [edgeColors] at hc
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
  rw [List.mem_toFinset] at he
  induction e using Sym2.ind with | _ x y =>
  have hadj : G.Adj x y := p.edges_subset_edgeSet he
  exact stubColor_mem_colorSet hG hdeg hadj

private lemma exists_edge_of_mem_edgeColors {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : V → StubStar} {a b : V} {p : G.Walk a b} {c : Sym2 ℕ} (hc : c ∈ edgeColors S p.edges) :
    ∃ u₁ u₂ : V, s(u₁, u₂) ∈ p.edges ∧ G.Adj u₁ u₂ ∧ stubColor S u₁ u₂ = c := by
  rw [edgeColors] at hc
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
  rw [List.mem_toFinset] at he
  induction e using Sym2.ind with | _ u₁ u₂ =>
  exact ⟨u₁, u₂, he, p.edges_subset_edgeSet he, rfl⟩

private lemma reachable_of_mem_edges {V : Type*} {H : SimpleGraph V} {u₁ u₂ : V} :
    ∀ {a b : V} (w : H.Walk a b), s(u₁, u₂) ∈ w.edges → H.Reachable a u₁
  | _, _, .nil, h => by simp at h
  | _, _, .cons hav r, h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with hhead | htail
    · rcases Sym2.eq_iff.mp hhead.symm with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact SimpleGraph.Reachable.refl _
      · exact hav.reachable
    · exact hav.reachable.trans (reachable_of_mem_edges r htail)

private lemma isCycle_transfer {V : Type*} {G H : SimpleGraph V} {v₀ : V}
    {p : G.Walk v₀ v₀} (hp : p.IsCycle) (h : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    (p.transfer H h).IsCycle :=
  hp.transfer h

private def walkToComp {V : Type*} {H : SimpleGraph V} (C : H.ConnectedComponent) :
    ∀ {u v : V} (hu : u ∈ C) (hv : v ∈ C), H.Walk u v →
      C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, _, _, .nil => .nil
  | _, _, hu, hv, .cons hadj q =>
    .cons ((C.toSimpleGraph_adj hu (C.mem_supp_of_adj_mem_supp hu hadj)).mpr hadj)
      (walkToComp C (C.mem_supp_of_adj_mem_supp hu hadj) hv q)

private lemma walkToComp_map {V : Type*} {H : SimpleGraph V} (C : H.ConnectedComponent) :
    ∀ {u v : V} (hu : u ∈ C) (hv : v ∈ C) (p : H.Walk u v),
      (walkToComp C hu hv p).map C.toSimpleGraph_hom = p
  | _, _, _, _, .nil => rfl
  | _, _, hu, hv, .cons hadj q => by
    rw [walkToComp, SimpleGraph.Walk.map_cons,
      walkToComp_map C (C.mem_supp_of_adj_mem_supp hu hadj) hv q]
    rfl

private lemma not_isAcyclic_comp_of_isCycle {V : Type*} {H : SimpleGraph V} {v₀ : V}
    {p : H.Walk v₀ v₀} (hp : p.IsCycle) :
    ¬ (H.connectedComponentMk v₀).toSimpleGraph.IsAcyclic := by
  let C := H.connectedComponentMk v₀
  have hv₀ : v₀ ∈ C := rfl
  let p' := walkToComp C hv₀ hv₀ p
  have hmap : p'.map C.toSimpleGraph_hom = p := walkToComp_map C hv₀ hv₀ p
  have htrail : p'.IsTrail := by
    rw [← SimpleGraph.Walk.isTrail_map_iff_of_injective (f := C.toSimpleGraph_hom)
      Subtype.val_injective, hmap]
    exact hp.isTrail
  have hne : p' ≠ .nil := by
    intro hnil
    apply hp.ne_nil
    rw [← hmap, hnil]
    rfl
  have hnodup : p'.support.tail.Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    have hsup : (p'.support.map Subtype.val) = p.support := by
      have hs := SimpleGraph.Walk.support_map C.toSimpleGraph_hom p'
      rw [hmap] at hs
      simpa [C.toSimpleGraph_hom_apply] using hs.symm
    rw [List.map_tail, hsup]
    exact hp.support_nodup
  have hp' : p'.IsCycle := (SimpleGraph.Walk.isCycle_def p').mpr ⟨htrail, hne, hnodup⟩
  intro hacyc
  exact hacyc p' hp'

private lemma euler_outside_edge_of_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S)
    {I : Finset (Sym2 ℕ)} (hfor : SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S))
    {v₀ : V} (p₀ : G.Walk v₀ v₀) (hp₀ : p₀.IsCycle) (hp₀I : edgeColors S p₀.edges ⊆ I) :
    ∃ x y : V, (colorInducedSubgraph G I).Adj x y ∧
      ¬ (colorInducedSubgraph G I).Reachable v₀ x := by
  classical
  let H := colorInducedSubgraph G I
  have hsub : ∀ e ∈ p₀.edges, e ∈ H.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hc : stubColor S a b ∈ I := hp₀I (mem_edgeColors_of_mem he)
    exact (colorInducedSubgraph_adj_iff_realization hG I a b).mpr
      ⟨p₀.edges_subset_edgeSet he, hc⟩
  let pH := p₀.transfer H hsub
  have hpH : pH.IsCycle := isCycle_transfer hp₀ hsub
  by_contra hno
  push Not at hno
  have hdegH : ∀ v : V, H.degree v = multiChromaticDegSeq I S v := fun v ↦ by
    rw [← H.ncard_neighborSet v, simpleDeg_colorInducedSubgraph_of_realization hG I v]
  let C := H.connectedComponentMk v₀
  let Cfin : Finset V := Finset.univ.filter fun v ↦ v ∈ C
  have hreach_Cfin : ∀ {v : V}, 0 < H.degree v → v ∈ Cfin := fun {v} hv ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hv
    obtain ⟨w, hw⟩ := hv
    have hr := hno v w ((SimpleGraph.mem_neighborFinset ..).mp hw)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      (C.mem_supp_iff v).mpr (SimpleGraph.ConnectedComponent.sound hr.symm)⟩
  have hsupp_sub : Finset.univ.filter (fun v ↦ 0 < multiChromaticDegSeq I S v) ⊆ Cfin :=
    fun v hv ↦ hreach_Cfin (by
      rw [hdegH v]
      exact (Finset.mem_filter.mp hv).2)
  have hsum_Cfin : ∑ v : V, multiChromaticDegSeq I S v = ∑ v ∈ Cfin, H.degree v := by
    simp_rw [← hdegH]
    exact (Finset.sum_subset (Finset.subset_univ Cfin) fun v _ hv ↦
      Nat.eq_zero_of_not_pos fun hpos ↦ hv (hreach_Cfin hpos)).symm
  have hpH_pos : 0 < H.degree v₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    have hnn : ¬ pH.Nil := SimpleGraph.Walk.eq_nil_iff_nil.not.mp hpH.ne_nil
    exact ⟨pH.snd, (SimpleGraph.mem_neighborFinset ..).mpr (pH.adj_snd hnn)⟩
  have hsum_ne : ∑ v : V, multiChromaticDegSeq I S v ≠ 0 := by
    rw [hsum_Cfin]
    have hv₀_mem : v₀ ∈ Cfin := hreach_Cfin hpH_pos
    have hle := Finset.single_le_sum (f := fun v ↦ H.degree v)
      (fun _ _ ↦ Nat.zero_le _) hv₀_mem
    omega
  obtain ⟨_, hsum_le⟩ := (SimpleGraph.isForestRealizable_iff_even_and_sum_le _).mp hfor
  have hsum_ub : ∑ v : V, multiChromaticDegSeq I S v + 2 ≤ 2 * Cfin.card := by
    rcases hsum_le with h0 | hle
    · exact absurd h0 hsum_ne
    · exact hle.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsupp_sub))
  have hnot_tree : ¬ C.toSimpleGraph.IsTree := fun ht ↦
    not_isAcyclic_comp_of_isCycle hpH ht.isAcyclic
  have hconn := C.connected_toSimpleGraph
  have hcard_ne : Nat.card C.toSimpleGraph.edgeSet + 1 ≠ Nat.card C := fun heq ↦
    hnot_tree (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, heq⟩)
  have hcard_le : Nat.card C ≤ Nat.card C.toSimpleGraph.edgeSet := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    omega
  have hcard_fin : Cfin.card ≤ C.toSimpleGraph.edgeFinset.card := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hcard_le
  have hdeg_comp : ∀ u : C, C.toSimpleGraph.degree u = H.degree u.1 := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · rw [SimpleGraph.mem_neighborFinset] at hz
      have hzC : z ∈ C := C.mem_supp_of_adj_mem_supp u.2 hz
      exact ⟨⟨z, hzC⟩, (SimpleGraph.mem_neighborFinset ..).mpr hz, rfl⟩
  have hsum_comp : ∑ u : C, C.toSimpleGraph.degree u = ∑ v ∈ Cfin, H.degree v := by
    simp_rw [hdeg_comp]
    have heq := Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp [Cfin]))
      (fun u : C ↦ H.degree u.1) (fun u : Cfin ↦ H.degree u.1) (fun _ ↦ rfl)
    rw [heq]
    exact Finset.sum_coe_sort Cfin (fun v ↦ H.degree v)
  have htwice := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
  omega

private lemma colorInducedSubgraph_eq_of_subset {V : Type*} [Fintype V]
    {G G' : SimpleGraph V} {S : V → StubStar}
    (hG : IsSimpleEnsembleRealization G S) (hG' : IsSimpleEnsembleRealization G' S)
    {I I' : Finset (Sym2 ℕ)} (hII' : I ⊆ I')
    (heq : colorInducedSubgraph G' I' = colorInducedSubgraph G I') :
    colorInducedSubgraph G' I = colorInducedSubgraph G I := by
  ext a b
  rw [colorInducedSubgraph_adj_iff_realization hG', colorInducedSubgraph_adj_iff_realization hG]
  have hiff : (colorInducedSubgraph G' I').Adj a b ↔ (colorInducedSubgraph G I').Adj a b := by
    rw [heq]
  rw [colorInducedSubgraph_adj_iff_realization hG',
    colorInducedSubgraph_adj_iff_realization hG] at hiff
  constructor
  · rintro ⟨hG'ab, hmem⟩
    exact ⟨(hiff.mp ⟨hG'ab, hII' hmem⟩).1, hmem⟩
  · rintro ⟨hGab, hmem⟩
    exact ⟨(hiff.mpr ⟨hGab, hII' hmem⟩).1, hmem⟩

private lemma forest_sufficiency_of_realizable {V : Type*} [Fintype V] {Δ : ℕ}
    {S : V → StubStar} (hdeg : ∀ v, (S v).degree ≤ Δ)
    (hfor : ∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S))
    (hSimple : IsSimpleEnsembleRealizable S) :
    IsForestEnsembleRealizable S := by
  classical
  have hex : ∃ m : ℕ, ∃ G : SimpleGraph V,
      IsSimpleEnsembleRealization G S ∧ Fintype.card G.ConnectedComponent = m := by
    obtain ⟨G, hG⟩ := isSimpleEnsembleRealizable_iff.mp hSimple
    exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, hG_real, hG_card⟩ := Nat.find_spec hex
  have hG_min : ∀ G' : SimpleGraph V, IsSimpleEnsembleRealization G' S →
      Fintype.card G.ConnectedComponent ≤ Fintype.card G'.ConnectedComponent := fun G' hG' ↦ by
    rw [hG_card]
    exact Nat.find_min' hex ⟨G', hG', rfl⟩
  by_cases hAcyc : G.IsAcyclic
  · exact isForestEnsembleRealizable_iff.mpr ⟨G, hAcyc, hG_real⟩
  exfalso
  obtain ⟨v₀, p₀, hp₀⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hAcyc
  let I₀ : Finset (Sym2 ℕ) := edgeColors S p₀.edges
  have hI₀Δ : I₀ ⊆ colorSet Δ := edgeColors_subset_colorSet hG_real hdeg p₀
  let Good : Finset (Sym2 ℕ) → Prop := fun I ↦
    ∀ G' : SimpleGraph V, IsSimpleEnsembleRealization G' S →
      Fintype.card G'.ConnectedComponent ≤ Fintype.card G.ConnectedComponent →
      colorInducedSubgraph G' I = colorInducedSubgraph G I →
      ¬ ∃ x y : V, (colorInducedSubgraph G' I).Adj x y ∧ ¬ G'.Reachable v₀ x
  have hmatch : ∀ {G' : SimpleGraph V} {u₁ u₂ x y : V},
      G'.Adj x y → ¬ G'.Reachable v₀ x → stubColor S u₁ u₂ = stubColor S x y →
      ∃ x' y' : V, G'.Adj x' y' ∧ ¬ G'.Reachable v₀ x' ∧
        (S u₁).degree = (S x').degree ∧ (S u₂).degree = (S y').degree := by
    intro G' u₁ u₂ x y hxy hv0_x hcol
    rcases Sym2.eq_iff.mp hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, hxy, hv0_x, h1, h2⟩
    · exact ⟨y, x, hxy.symm, fun hy ↦ hv0_x (hy.trans hxy.symm.reachable), h1, h2⟩
  have hgood_I₀ : Good I₀ := by
    rintro G' hG' hcard' hsub' ⟨x, y, hxy_sub, hv0_x⟩
    rw [colorInducedSubgraph_adj_iff_realization hG'] at hxy_sub
    rcases hxy_sub with ⟨hxy, hcol_mem⟩
    obtain ⟨u₁, u₂, he_mem, _, hcol_eq⟩ := exists_edge_of_mem_edgeColors hcol_mem
    have hp₀_sub : ∀ e ∈ p₀.edges, e ∈ G'.edgeSet := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have hc : stubColor S a b ∈ I₀ :=
        Finset.mem_image.mpr ⟨s(a, b), List.mem_toFinset.mpr he, sym2StubColor_mk S a b⟩
      have hadj_G : (colorInducedSubgraph G I₀).Adj a b :=
        (colorInducedSubgraph_adj_iff_realization hG_real I₀ a b).mpr
          ⟨p₀.edges_subset_edgeSet he, hc⟩
      rw [← hsub'] at hadj_G
      exact (colorInducedSubgraph_le G' I₀ hadj_G)
    let p₀' := p₀.transfer G' hp₀_sub
    have hp₀'_cyc : p₀'.IsCycle := isCycle_transfer hp₀ hp₀_sub
    have he_mem' : s(u₁, u₂) ∈ p₀'.edges := by
      simpa [p₀', SimpleGraph.Walk.edges_transfer] using he_mem
    have h12 : G'.Adj u₁ u₂ := p₀'.edges_subset_edgeSet he_mem'
    have hv0_u1 : G'.Reachable v₀ u₁ := reachable_of_mem_edges p₀' he_mem'
    have hnb : ¬ G'.IsBridge s(u₁, u₂) := fun hb ↦
      (SimpleGraph.isBridge_iff_forall_cycle_notMem (p₀'.edges_subset_edgeSet he_mem')).mp hb p₀'
        hp₀'_cyc he_mem'
    obtain ⟨x', y', hxy', hv0_x', hdeg1, hdeg2⟩ := hmatch hxy hv0_x hcol_eq
    have hG'' := swapTwoEdges_isRealization hG' h12 hxy' hv0_u1 hv0_x' hdeg1 hdeg2
    have hlt := swapTwoEdges_card_connectedComponent_lt h12 hxy' hv0_u1 hv0_x' (Or.inl hnb)
    have hmin := hG_min (swapTwoEdges G' u₁ u₂ x' y') hG''
    omega
  have hgood_step : ∀ I : Finset (Sym2 ℕ), I₀ ⊆ I → I ⊆ colorSet Δ → Good I →
      ∃ I', I ⊂ I' ∧ I' ⊆ colorSet Δ ∧ Good I' := by
    intro I hI₀ hIΔ hgood
    obtain ⟨x₀, y₀, hx₀y₀_sub, hnot_reach_I⟩ :=
      euler_outside_edge_of_cycle hG_real (hfor I hIΔ) p₀ hp₀ hI₀
    have hv0_x₀ : G.Reachable v₀ x₀ := by
      by_contra hnot
      exact hgood G hG_real le_rfl rfl ⟨x₀, y₀, hx₀y₀_sub, hnot⟩
    obtain ⟨q, hq_path⟩ := hv0_x₀.exists_isPath
    let I' : Finset (Sym2 ℕ) := I ∪ edgeColors S q.edges
    have hss : I ⊂ I' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦ ?_⟩
      have hqI : edgeColors S q.edges ⊆ I := heq ▸ Finset.subset_union_right
      have hq_sub : ∀ e ∈ q.edges, e ∈ (colorInducedSubgraph G I).edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have hc : stubColor S a b ∈ I := hqI (Finset.mem_image.mpr
          ⟨s(a, b), List.mem_toFinset.mpr he, sym2StubColor_mk S a b⟩)
        exact (colorInducedSubgraph_adj_iff_realization hG_real I a b).mpr
          ⟨q.edges_subset_edgeSet he, hc⟩
      exact hnot_reach_I ⟨q.transfer (colorInducedSubgraph G I) hq_sub⟩
    have hI'Δ : I' ⊆ colorSet Δ :=
      Finset.union_subset hIΔ (edgeColors_subset_colorSet hG_real hdeg q)
    refine ⟨I', hss, hI'Δ, fun G' hG' hcard' hsub' ⟨x, y, hxy_sub, hv0_x⟩ ↦ ?_⟩
    have hsub_I : colorInducedSubgraph G' I = colorInducedSubgraph G I :=
      colorInducedSubgraph_eq_of_subset hG_real hG' Finset.subset_union_left hsub'
    rw [colorInducedSubgraph_adj_iff_realization hG'] at hxy_sub
    rcases hxy_sub with ⟨hxy, hcol_I'⟩
    by_cases hcol_I : stubColor S x y ∈ I
    · exact hgood G' hG' hcard' hsub_I
        ⟨x, y, (colorInducedSubgraph_adj_iff_realization hG' I x y).mpr ⟨hxy, hcol_I⟩, hv0_x⟩
    · have hcol_q : stubColor S x y ∈ edgeColors S q.edges :=
        (Finset.mem_union.mp hcol_I').resolve_left hcol_I
      obtain ⟨u₁, u₂, he_mem, _, hcol_eq⟩ := exists_edge_of_mem_edgeColors hcol_q
      have hq_sub : ∀ e ∈ q.edges, e ∈ G'.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have hc : stubColor S a b ∈ I' := Finset.mem_union_right I
          (Finset.mem_image.mpr ⟨s(a, b), List.mem_toFinset.mpr he, sym2StubColor_mk S a b⟩)
        have hadj_G : (colorInducedSubgraph G I').Adj a b :=
          (colorInducedSubgraph_adj_iff_realization hG_real I' a b).mpr
            ⟨q.edges_subset_edgeSet he, hc⟩
        rw [← hsub'] at hadj_G
        exact colorInducedSubgraph_le G' I' hadj_G
      let q' := q.transfer G' hq_sub
      have hq'_trail : q'.IsTrail := (SimpleGraph.Walk.isTrail_transfer hq_sub).mpr hq_path.isTrail
      have he_mem' : s(u₁, u₂) ∈ q'.edges := by
        simpa [q', SimpleGraph.Walk.edges_transfer] using he_mem
      have h12 : G'.Adj u₁ u₂ := q'.edges_subset_edgeSet he_mem'
      have hv0_u1 : G'.Reachable v₀ u₁ := reachable_of_mem_edges q' he_mem'
      obtain ⟨x', y', hxy', hv0_x', hdeg1, hdeg2⟩ := hmatch hxy hv0_x hcol_eq
      let G'' := swapTwoEdges G' u₁ u₂ x' y'
      have hG'' := swapTwoEdges_isRealization hG' h12 hxy' hv0_u1 hv0_x' hdeg1 hdeg2
      by_cases hnb : ¬ G'.IsBridge s(u₁, u₂) ∨ ¬ G'.IsBridge s(x', y')
      · have hlt := swapTwoEdges_card_connectedComponent_lt h12 hxy' hv0_u1 hv0_x' hnb
        have hmin := hG_min G'' hG''
        dsimp only [G''] at hmin
        omega
      · rw [not_or, not_not, not_not] at hnb
        have hcard'' : Fintype.card G''.ConnectedComponent ≤ Fintype.card G.ConnectedComponent :=
          (swapTwoEdges_card_connectedComponent_le h12 hxy' hv0_u1 hv0_x').trans hcard'
        have hc_notI : stubColor S u₁ u₂ ∉ I := by
          rw [hcol_eq]
          exact hcol_I
        have hsub_G'' : colorInducedSubgraph G'' I = colorInducedSubgraph G I := by
          rw [swapTwoEdges_colorInducedSubgraph_eq hG' h12 hxy' hv0_u1 hv0_x' hdeg1 hdeg2 hc_notI,
            hsub_I]
        have hx₀y₀_G'' : (colorInducedSubgraph G'' I).Adj x₀ y₀ := by
          rw [hsub_G'']
          exact hx₀y₀_sub
        have hsep := walk_split_at_mem_edges q' hq'_trail.edges_nodup he_mem'
        have hnot_reach_G'' : ¬ G''.Reachable v₀ x₀ :=
          swapTwoEdges_separated_of_bridges h12 hxy' hv0_u1 hv0_x' hnb.1 hnb.2 hsep
        exact hgood G'' hG'' hcard'' hsub_G'' ⟨x₀, y₀, hx₀y₀_G'', hnot_reach_G''⟩
  have hdescent : ∀ (N : ℕ) (I : Finset (Sym2 ℕ)),
      I₀ ⊆ I → I ⊆ colorSet Δ → (colorSet Δ).card - I.card = N → Good I → False := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro I hI₀ hIΔ hN hgood
      obtain ⟨I', hss, hI'Δ, hgood'⟩ := hgood_step I hI₀ hIΔ hgood
      have hlt : I.card < I'.card := Finset.card_lt_card hss
      have hle : I'.card ≤ (colorSet Δ).card := Finset.card_le_card hI'Δ
      exact ih ((colorSet Δ).card - I'.card) (by omega) I' (hI₀.trans hss.le) hI'Δ rfl hgood'
  exact hdescent ((colorSet Δ).card - I₀.card) I₀ Finset.Subset.rfl hI₀Δ rfl hgood_I₀

private lemma forest_necessity_aux {V : Type u} [Fintype V] {S : V → StubStar}
    (h : IsForestEnsembleRealizable S) :
    IsMultigraphEnsembleRealizable S ∧
      ∀ I : Finset (Sym2 ℕ), SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
  obtain ⟨G, hAcyc, hG⟩ := isForestEnsembleRealizable_iff.mp h
  refine ⟨?_, fun I ↦ (SimpleGraph.isForestRealizable_iff _).mpr
    ⟨colorInducedSubgraph G I, hAcyc.anti (colorInducedSubgraph_le G I),
      fun _ ↦ Set.toFinite _, simpleDeg_colorInducedSubgraph_of_realization hG I⟩⟩
  obtain ⟨β, H, _, hH⟩ := (isSimpleEnsembleRealizable_iff_graphSimple S).mp
    (isSimpleEnsembleRealizable_iff.mpr ⟨G, hG⟩)
  exact isMultigraphEnsembleRealizable_iff.mpr ⟨β, H, hH⟩

/-- **Forest realizability (`theo:tree-realizations`, `main.tex:411-441`)**: a bounded-degree
labeled stub-star ensemble `S : Fin n → StubStar` is forest realizable iff it is multigraph
realizable and for every color subset `I ⊆ colorSet Δ`, the multichromatic degree sequence
`multiChromaticDegSeq I S` is forest realizable. -/
theorem isForestEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsForestEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        ∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
  refine ⟨fun h ↦ ?_, fun ⟨hmulti, hfor⟩ ↦ ?_⟩
  · obtain ⟨hm, hf⟩ := forest_necessity_aux h
    exact ⟨hm, fun I _ ↦ hf I⟩
  · exact forest_sufficiency_of_realizable hdeg hfor
      (simple_realizable_of_forest_cond hdeg hlab hmulti hfor)

/-- Unbounded-degree forest realizability (`theo:tree-realizations`): `S : Fin n → StubStar` is
forest realizable iff it is multigraph realizable and `multiChromaticDegSeq I S` is forest
realizable for every finite color subset `I : Finset (Sym2 ℕ)`. -/
theorem isForestEnsembleRealizable_iff_unbounded {n : ℕ} (S : Fin n → StubStar) :
    IsForestEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        ∀ I : Finset (Sym2 ℕ), SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
  refine ⟨forest_necessity_aux, fun ⟨hmulti, hfor⟩ ↦ ?_⟩
  let Δ := Finset.univ.sup fun v : Fin n ↦ (S v).degree
  have hdeg : ∀ v, (S v).degree ≤ Δ := fun v ↦
    Finset.le_sup (f := fun v : Fin n ↦ (S v).degree) (Finset.mem_univ v)
  obtain ⟨hlab, _, _⟩ := ensembleMultigraphCondUnbounded_bounds hdeg
    ((isMultigraphEnsembleRealizable_iff_unbounded S).mp hmulti)
  exact (isForestEnsembleRealizable_iff_cond hdeg fun v x hx ↦ (hlab v x hx).2).mpr
    ⟨hmulti, fun I _ ↦ hfor I⟩

/-- Arbitrary-fintype unbounded forest realizability (`theo:tree-realizations`). -/
theorem isForestEnsembleRealizable_iff_of_fintype {V : Type u} [Fintype V] (S : V → StubStar) :
    IsForestEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        ∀ I : Finset (Sym2 ℕ), SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← isForestEnsembleRealizable_comp_equiv e S,
    ← isMultigraphEnsembleRealizable_comp_equiv e S,
    isForestEnsembleRealizable_iff_unbounded (S ∘ e)]
  refine and_congr_right fun _ ↦ forall_congr' fun I ↦ ?_
  have hcomp : multiChromaticDegSeq I (S ∘ e) = multiChromaticDegSeq I S ∘ e := by
    ext v; simp [multiChromaticDegSeq_apply]
  rw [hcomp, SimpleGraph.isForestRealizable_comp_equiv]

/-- Arbitrary-fintype bounded forest realizability (`theo:tree-realizations`). -/
theorem isForestEnsembleRealizable_iff_cond_of_fintype {V : Type u} [Fintype V] {Δ : ℕ}
    {S : V → StubStar} (hdeg : ∀ v, (S v).degree ≤ Δ)
    (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsForestEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        ∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hdeg' : ∀ v, ((S ∘ e) v).degree ≤ Δ := fun v ↦ hdeg (e v)
  have hlab' : ∀ v x, x ∈ ((S ∘ e) v).labels → x ≤ Δ := fun v x hx ↦ hlab (e v) x hx
  rw [← isForestEnsembleRealizable_comp_equiv e S,
    ← isMultigraphEnsembleRealizable_comp_equiv e S,
    isForestEnsembleRealizable_iff_cond hdeg' hlab']
  refine and_congr_right fun _ ↦ forall₂_congr fun I _ ↦ ?_
  have hcomp : multiChromaticDegSeq I (S ∘ e) = multiChromaticDegSeq I S ∘ e := by
    ext v; simp [multiChromaticDegSeq_apply]
  rw [hcomp, SimpleGraph.isForestRealizable_comp_equiv]

private lemma sum_degree_eq_twice_ncard_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : V → StubStar} (hG : IsSimpleEnsembleRealization G S) :
    ∑ v : V, (S v).degree = 2 * G.edgeSet.ncard := by
  classical
  have hdeg : ∀ v : V, (S v).degree = G.degree v := fun v ↦ by
    rw [← hG.ncard_neighborSet_eq v, G.ncard_neighborSet v]
  simp_rw [hdeg]
  rw [G.sum_degrees_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- **Tree-to-forest reduction (`theo:tree-realizations`)**: on a nonempty finite vertex type
(`1 ≤ Fintype.card V`), an ensemble `S` is tree realizable iff it is forest realizable and
`∑ v, (S v).degree = 2 * Fintype.card V - 2`. -/
theorem isTreeEnsembleRealizable_iff_forest_and_sum {V : Type*} [Fintype V] (S : V → StubStar)
    (hV : 1 ≤ Fintype.card V) :
    IsTreeEnsembleRealizable S ↔
      IsForestEnsembleRealizable S ∧ ∑ v : V, (S v).degree = 2 * Fintype.card V - 2 := by
  rw [isTreeEnsembleRealizable_iff, isForestEnsembleRealizable_iff]
  constructor
  · rintro ⟨G, htree, hG⟩
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
      Nat.card_eq_fintype_card] at htree
    refine ⟨⟨G, htree.1, hG⟩, ?_⟩
    rw [sum_degree_eq_twice_ncard_edgeSet hG]
    omega
  · rintro ⟨⟨G, hAcyc, hG⟩, hsum⟩
    refine ⟨G, ?_, hG⟩
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
      Nat.card_eq_fintype_card]
    rw [sum_degree_eq_twice_ncard_edgeSet hG] at hsum
    exact ⟨hAcyc, by omega⟩

/-- **Bounded-degree tree realizability (`theo:tree-realizations`, `main.tex:411-441`)**: for a
nonempty ensemble `S : Fin n → StubStar` (`1 ≤ n`) with degrees and labels bounded by `Δ`,
`IsTreeEnsembleRealizable S` holds iff `IsMultigraphEnsembleRealizable S`,
`multiChromaticDegSeq I S` is forest realizable for all `I ⊆ colorSet Δ`, and
`∑ v, (S v).degree = 2 * n - 2`. -/
theorem isTreeEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hn : 1 ≤ n) (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsTreeEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        (∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S)) ∧
        ∑ v, (S v).degree = 2 * n - 2 := by
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [isTreeEnsembleRealizable_iff_forest_and_sum S hcard,
    isForestEnsembleRealizable_iff_cond hdeg hlab, Fintype.card_fin, and_assoc]

/-- Unbounded-degree tree realizability (`theo:tree-realizations`) on `Fin n` with `1 ≤ n`. -/
theorem isTreeEnsembleRealizable_iff_unbounded {n : ℕ} (hn : 1 ≤ n) (S : Fin n → StubStar) :
    IsTreeEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        (∀ I : Finset (Sym2 ℕ), SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S)) ∧
        ∑ v, (S v).degree = 2 * n - 2 := by
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [isTreeEnsembleRealizable_iff_forest_and_sum S hcard,
    isForestEnsembleRealizable_iff_unbounded S, Fintype.card_fin, and_assoc]

/-- Arbitrary-fintype tree realizability (`theo:tree-realizations`) with `1 ≤ Fintype.card V`. -/
theorem isTreeEnsembleRealizable_iff_of_fintype {V : Type u} [Fintype V] (S : V → StubStar)
    (hV : 1 ≤ Fintype.card V) :
    IsTreeEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        (∀ I : Finset (Sym2 ℕ), SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S)) ∧
        ∑ v : V, (S v).degree = 2 * Fintype.card V - 2 := by
  rw [isTreeEnsembleRealizable_iff_forest_and_sum S hV,
    isForestEnsembleRealizable_iff_of_fintype S, and_assoc]

end ForestAndTree

/-! ### 4. Caterpillar Realizations (`theo:caterpillar-realizations`) -/

section Caterpillar

private lemma card_filter_two_le_degree_eq_filter_labels {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : V → StubStar}
    (hG : IsSimpleEnsembleRealization G S) (v : V) :
    ((G.neighborFinset v).filter fun w ↦ 2 ≤ G.degree w).card =
      ((S v).labels.filter fun j ↦ 1 < j).card := by
  rw [← isSimpleEnsembleRealization_iff.mp hG v, simpleStubLabels_eq_map_degree,
    Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_def]
  congr 2

private lemma isCaterpillar_iff_filter_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : V → StubStar}
    (hG : IsSimpleEnsembleRealization G S) (htree : G.IsTree) :
    G.IsCaterpillar ↔ ∀ v : V, ((S v).labels.filter fun j ↦ 1 < j).card ≤ 2 := by
  classical
  rw [SimpleGraph.isCaterpillar_iff, SimpleGraph.isCaterpillarForest_iff]
  have hcard_iff : ∀ v : V, ((G.neighborFinset v).filter fun w ↦ 2 ≤ G.degree w).card ≤ 2 ↔
      ∀ u₁ u₂ u₃ : V, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
        (G.neighborSet u₁).Nontrivial → (G.neighborSet u₂).Nontrivial →
        (G.neighborSet u₃).Nontrivial → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
    intro v
    let F : Finset V := (G.neighborFinset v).filter fun w ↦ 2 ≤ G.degree w
    have hmem : ∀ w : V, w ∈ F ↔ G.Adj v w ∧ (G.neighborSet w).Nontrivial := fun w ↦ by
      simp only [F, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        ← SimpleGraph.isNonLeaf_iff_two_le_degree, SimpleGraph.isNonLeaf_iff]
    constructor
    · intro hle u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3
      by_contra hne
      push Not at hne
      rcases hne with ⟨h12, h13, h23⟩
      have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ F := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hu1 | hu2 | hu3
        · rw [hu1]; exact (hmem u₁).mpr ⟨h1, hn1⟩
        · rw [hu2]; exact (hmem u₂).mpr ⟨h2, hn2⟩
        · rw [hu3]; exact (hmem u₃).mpr ⟨h3, hn3⟩
      have h3card : ({u₁, u₂, u₃} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hle' := Finset.card_le_card hsub
      dsimp only [F] at hle'
      omega
    · intro hfor
      by_contra hgt
      have h2lt : 2 < F.card := Nat.lt_of_not_le hgt
      obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h2lt
      rw [hmem] at hu₁ hu₂ hu₃
      rcases hfor u₁ u₂ u₃ hu₁.1 hu₂.1 hu₃.1 hu₁.2 hu₂.2 hu₃.2 with rfl | rfl | rfl
      · exact h12 rfl
      · exact h13 rfl
      · exact h23 rfl
  constructor
  · rintro ⟨_, _, hfor⟩ v
    rw [← card_filter_two_le_degree_eq_filter_labels hG v]
    exact (hcard_iff v).mpr (hfor v)
  · intro hle
    refine ⟨htree, htree.isAcyclic, fun v ↦ (hcard_iff v).mp ?_⟩
    rw [card_filter_two_le_degree_eq_filter_labels hG v]
    exact hle v

private lemma sum_count_Icc_two_eq_card_filter {Δ : ℕ} {s : StubStar}
    (hlab : ∀ x ∈ s.labels, x ≤ Δ) :
    ∑ j ∈ Finset.Icc 2 Δ, s.count j = (s.labels.filter fun j ↦ 1 < j).card := by
  let f := s.labels.filter fun j ↦ 1 < j
  have hsub : f.toFinset ⊆ Finset.Icc 2 Δ := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hx
    exact Finset.mem_Icc.mpr ⟨hx.2, hlab x hx.1⟩
  rw [← Multiset.toFinset_sum_count_eq f]
  rw [Finset.sum_subset hsub fun _ _ hnot ↦ Multiset.count_eq_zero.mpr
    (Multiset.mem_toFinset.not.mp hnot)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 < j := (Finset.mem_Icc.mp hj).1
  rw [StubStar.count_def, Multiset.count_filter_of_pos hj1]

/-- **Caterpillar realizability (`theo:caterpillar-realizations`, `main.tex:446-453`, `Δ`-free
form)**: a finite stub-star ensemble `S` is caterpillar realizable iff it is tree realizable and
every vertex has at most `2` stub labels strictly greater than `1`. -/
theorem isCaterpillarEnsembleRealizable_iff_filter {V : Type*} [Fintype V] (S : V → StubStar) :
    IsCaterpillarEnsembleRealizable S ↔
      IsTreeEnsembleRealizable S ∧ ∀ v : V, ((S v).labels.filter fun j ↦ 1 < j).card ≤ 2 := by
  rw [isCaterpillarEnsembleRealizable_iff, isTreeEnsembleRealizable_iff]
  constructor
  · rintro ⟨G, hcat, hG⟩
    exact ⟨⟨G, hcat.isTree, hG⟩, (isCaterpillar_iff_filter_of_isTree hG hcat.isTree).mp hcat⟩
  · rintro ⟨⟨G, htree, hG⟩, hle⟩
    exact ⟨G, (isCaterpillar_iff_filter_of_isTree hG htree).mpr hle, hG⟩

/-- **Bounded-label caterpillar realizability (`theo:caterpillar-realizations`)**: when all
stub labels are bounded by `Δ`, `IsCaterpillarEnsembleRealizable S` holds iff
`IsTreeEnsembleRealizable S` and `∑ j ∈ Finset.Icc 2 Δ, (S v).count j ≤ 2` for every `v`. -/
theorem isCaterpillarEnsembleRealizable_iff_tree {V : Type*} [Fintype V] {Δ : ℕ}
    (S : V → StubStar) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsCaterpillarEnsembleRealizable S ↔
      IsTreeEnsembleRealizable S ∧ ∀ v : V, (∑ j ∈ Finset.Icc 2 Δ, (S v).count j) ≤ 2 := by
  rw [isCaterpillarEnsembleRealizable_iff_filter]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [sum_count_Icc_two_eq_card_filter (hlab v)]

/-- **Caterpillar realizability in forest-and-sum form (`theo:caterpillar-realizations`,
`main.tex:446-453`)**: on a nonempty finite vertex type (`1 ≤ Fintype.card V`), `S` is caterpillar
realizable iff it is forest realizable, `∑ v, (S v).degree = 2 * Fintype.card V - 2`, and every
vertex has at most `2` stub labels strictly greater than `1`. -/
theorem isCaterpillarEnsembleRealizable_iff_of_fintype {V : Type*} [Fintype V] (S : V → StubStar)
    (hV : 1 ≤ Fintype.card V) :
    IsCaterpillarEnsembleRealizable S ↔
      IsForestEnsembleRealizable S ∧ ∑ v : V, (S v).degree = 2 * Fintype.card V - 2 ∧
        ∀ v : V, ((S v).labels.filter fun j ↦ 1 < j).card ≤ 2 := by
  rw [isCaterpillarEnsembleRealizable_iff_filter,
    isTreeEnsembleRealizable_iff_forest_and_sum S hV, and_assoc]

/-- **Bounded-degree caterpillar realizability (`theo:caterpillar-realizations`,
`main.tex:446-453`)**: for a nonempty ensemble `S : Fin n → StubStar` (`1 ≤ n`) with degrees
and labels bounded by `Δ`, `IsCaterpillarEnsembleRealizable S` holds iff
`IsMultigraphEnsembleRealizable S`, `multiChromaticDegSeq I S` is forest realizable for all
`I ⊆ colorSet Δ`, `∑ v, (S v).degree = 2 * n - 2`, and
`∑ j ∈ Finset.Icc 2 Δ, (S v).count j ≤ 2` for all `v`. -/
theorem isCaterpillarEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hn : 1 ≤ n) (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsCaterpillarEnsembleRealizable S ↔
      IsMultigraphEnsembleRealizable S ∧
        (∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S)) ∧
        ∑ v, (S v).degree = 2 * n - 2 ∧
        ∀ v, (∑ j ∈ Finset.Icc 2 Δ, (S v).count j) ≤ 2 := by
  rw [isCaterpillarEnsembleRealizable_iff_tree S hlab,
    isTreeEnsembleRealizable_iff_cond hn hdeg hlab, and_assoc, and_assoc]

end Caterpillar

end Papers.arxiv_2109_12993
