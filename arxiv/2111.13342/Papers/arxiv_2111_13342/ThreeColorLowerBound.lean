module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2111_13342.MultipartiteInequality
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Color Lower Bound and Extremal Case `M(17, 3) = 24`

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the 3-color lower bound
(`Lemma `) and the small-$n$ remark $M(17, 3) = 24 > \lceil \frac{1}{6}
\binom{17}{2} \rceil = 23$ from Sammy Luo's paper *On connected components with many edges*
(`main.tex`, Section 3.3, lines 384–407, 134, and 438, and
Figure 1 `3colorwithkey2.png`).

## Main declarations

- `exists_three_coloring_component_ge_ceil_sixth`, `ceil_sixth_le_maxMonoCompEdges_three`:
  ``, proving $M(n, 3) \ge \lceil \frac{1}{6}\binom{n}{2} \rceil$ for all `n`.
- `threeColorWitness17Color`, `threeColorWitness17` (with `threeColorWitness17_def`,
  `threeColorWitness17_get`, `threeColorWitness17_maxCompEdges_le`): explicit 3-coloring of `K₁₇`
  on parts of sizes `5, 4, 4, 4` witnessing `maxCompEdges ≤ 24`.
- `maxMonoCompEdges_seventeen_three`, `ceil_sixth_lt_maxMonoCompEdges_seventeen_three`:
  `maxMonoCompEdges 17 3 = 24` and `23 < 24` (lines 134 and 438).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`, Section 1 line 134,
Section 3.3 lines 384–407 and 438, and Figure 1 `3colorwithkey2.png`):
- `` (lines 384–407, ``):
  `exists_three_coloring_component_ge_ceil_sixth`, `ceil_sixth_le_maxMonoCompEdges_three`.
- Extremal `n = 17` analysis (lines 134 and 438): `threeColorWitness17Color`,
  `threeColorWitness17`, `threeColorWitness17_maxCompEdges_le`,
  `maxMonoCompEdges_seventeen_three`, `ceil_sixth_lt_maxMonoCompEdges_seventeen_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph
open scoped Papers.arxiv_2111_13342

/-! ### Graph, ceiling, and component edge-counting helpers -/

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩

private lemma ceil_sixth_le_iff (N M : ℕ) : Nat.ceil ((N : ℝ) / 6) ≤ M ↔ N ≤ 6 * M := by
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  exact ⟨fun h ↦ by exact_mod_cast (show (N : ℝ) ≤ ((6 * M : ℕ) : ℝ) by push_cast; linarith),
    fun h ↦ by have h' : (N : ℝ) ≤ ((6 * M : ℕ) : ℝ) := by exact_mod_cast h
               push_cast at h'; linarith⟩

private lemma sum_ncard_edgeSet_labelGraph {V K : Type*} [Fintype V] [Fintype K]
    (C : TopEdgeLabeling V K) :
    ∑ k : K, (C.labelGraph k).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
  classical
  have hsum : ∑ k : K, #(C.labelGraph k).edgeFinset = #(⊤ : SimpleGraph V).edgeFinset := by
    rw [← Finset.card_biUnion fun _ _ _ _ hne ↦
      disjoint_edgeFinset.mpr (C.pairwise_disjoint_labelGraph hne)]
    congr 1; ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_edgeFinset]
    refine ⟨fun ⟨k, hk⟩ ↦ edgeSet_mono (C.labelGraph_le (k := k)) hk, fun he ↦ ⟨C ⟨e, he⟩, ?_⟩⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]; exact ⟨he, rfl⟩
  rw [card_edgeFinset_top_eq_card_choose_two] at hsum
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hsum; exact hsum

private lemma exists_other_two_colors {K : Type*} [Fintype K]
    (hK : Fintype.card K = 3) (k₀ : K) :
    ∃ k₁ k₂ : K, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ ∀ k : K, k = k₀ ∨ k = k₁ ∨ k = k₂ := by
  classical
  have hcard : #(Finset.univ.erase k₀) = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, hK]
  obtain ⟨k₁, k₂, hne, heq⟩ := Finset.card_eq_two.mp hcard
  have h1 : k₁ ∈ Finset.univ.erase k₀ := heq ▸ Finset.mem_insert_self k₁ {k₂}
  have h2 : k₂ ∈ Finset.univ.erase k₀ :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂)
  refine ⟨k₁, k₂, (Finset.mem_erase.mp h1).1.symm, (Finset.mem_erase.mp h2).1.symm, hne, fun k ↦ ?_⟩
  by_cases hk : k = k₀
  · exact Or.inl hk
  · have hmem : k ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem; exact Or.inr hmem

private lemma two_mul_ncard_edgeSet_le_supp_mul {V : Type*} [Finite V]
    {H : SimpleGraph V} (c : H.ConnectedComponent) :
    2 * c.toSimpleGraph.edgeSet.ncard ≤ c.supp.ncard * (c.supp.ncard - 1) := by
  classical
  let _ : Fintype c := Fintype.ofFinite c
  rw [← card_edgeFinset_toSimpleGraph_eq_ncard c, ← two_mul_choose_two c.supp.ncard,
    c.ncard_supp, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left 2 c.toSimpleGraph.card_edgeFinset_le_card_choose_two

private lemma exists_component_ncard_eq_of_connected {V : Type*} [Finite V] [Nonempty V]
    {H : SimpleGraph V} (hH : H.Connected) :
    ∃ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsub : Subsingleton H.ConnectedComponent :=
    subsingleton_connectedComponent_iff.mpr hH.preconnected
  let c := H.connectedComponentMk (Classical.arbitrary V)
  have hsum := H.sum_connectedComponent_ncard_edgeSet
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)
    (fun c' _ hne ↦ False.elim (hne (Subsingleton.elim c' c)))] at hsum
  exact ⟨c, hsum⟩

private lemma exists_component_superset_ncard_le {V : Type*} [Finite V]
    {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) (c₁ : H₁.ConnectedComponent) :
    ∃ c₂ : H₂.ConnectedComponent,
      c₁.supp ⊆ c₂.supp ∧ c₁.toSimpleGraph.edgeSet.ncard ≤ c₂.toSimpleGraph.edgeSet.ncard := by
  let c₂ : H₂.ConnectedComponent := c₁.map (Hom.ofLE hle)
  have hsub : c₁.supp ⊆ c₂.supp := by
    obtain ⟨v, hv⟩ := c₁.exists_rep; change H₁.connectedComponentMk v = c₁ at hv
    intro w hw; rw [ConnectedComponent.mem_supp_iff, ← hv, ConnectedComponent.eq] at hw
    have hc₂ : c₂ = H₂.connectedComponentMk v := by dsimp only [c₂]; rw [← hv]; rfl
    rw [ConnectedComponent.mem_supp_iff, hc₂, ConnectedComponent.eq]; exact hw.mono hle
  let f : c₁.toSimpleGraph →g c₂.toSimpleGraph :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, hsub hv⟩, map_rel' := fun hab ↦ hle hab }
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun p : c₂ ↦ p.1) h)
  refine ⟨c₂, hsub, ?_⟩
  rw [← Set.ncard_image_of_injective c₁.toSimpleGraph.edgeSet (Sym2.map.injective hinj)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact f.map_adj he'

private lemma ncard_induce_add_cross_le_component {V : Type*} [Finite V]
    {H : SimpleGraph V} {c : H.ConnectedComponent} {P Q : Finset V}
    (hdisj : Disjoint P Q) (hP : (P : Set V) ⊆ c.supp) (hQ : (Q : Set V) ⊆ c.supp)
    (hcross : ∀ p ∈ P, ∀ q ∈ Q, H.Adj p q) :
    (H.induce (P : Set V)).edgeSet.ncard + #P * #Q ≤ c.toSimpleGraph.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := c.supp.toFinset
  have hS_coe : (S : Set V) = c.supp := Set.coe_toFinset c.supp
  have hPS : P ⊆ S := fun v hv ↦ Set.mem_toFinset.mpr (hP hv)
  have hQS : Q ⊆ S := fun v hv ↦ Set.mem_toFinset.mpr (hQ hv)
  let E_int : Finset (Sym2 V) := {e ∈ H.edgeFinset | e.toFinset ⊆ P}
  let E_cross : Finset (Sym2 V) := (P ×ˢ Q).image (fun pq ↦ s(pq.1, pq.2))
  let E_c : Finset (Sym2 V) := {e ∈ H.edgeFinset | e.toFinset ⊆ S}
  have hE_int : #E_int = (H.induce (P : Set V)).edgeSet.ncard := by
    rw [card_filter_edgeFinset_toFinset_subset, edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hE_c : #E_c = c.toSimpleGraph.edgeSet.ncard := by
    rw [card_filter_edgeFinset_toFinset_subset, edgeFinset_card, Set.fintypeCard_eq_ncard, hS_coe]
    rfl
  have hE_cross : #E_cross = #P * #Q := by
    rw [← Finset.card_product P Q]; refine Finset.card_image_of_injOn ?_
    rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ heq
    rw [Finset.coe_product, Set.mem_prod] at hpq₁ hpq₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim ((Finset.disjoint_left.mp hdisj) hpq₁.1 hpq₂.2)
  have hdisjE : Disjoint E_int E_cross := by
    rw [Finset.disjoint_left]; intro e he_int he_cross
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he_cross
    rw [Finset.mem_product] at hpq
    exact (Finset.disjoint_left.mp hdisj) ((Finset.mem_filter.mp he_int).2 (by simp)) hpq.2
  have hsubE : E_int ∪ E_cross ⊆ E_c := by
    intro e he; rcases Finset.mem_union.mp he with he_int | he_cross
    · obtain ⟨heH, heP⟩ := Finset.mem_filter.mp he_int
      exact Finset.mem_filter.mpr ⟨heH, heP.trans hPS⟩
    · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he_cross
      rw [Finset.mem_product] at hpq
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hcross p hpq.1 q hpq.2), fun z hz ↦ ?_⟩
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> [exact hPS hpq.1; exact hQS hpq.2]
  rw [← hE_int, ← hE_cross, ← hE_c, ← Finset.card_union_of_disjoint hdisjE]
  exact Finset.card_le_card hsubE

/-! ### Structural dichotomy for 3-colorings (`lem:3lb` and `n = 17`) -/

private lemma connected_color_dichotomy {V K : Type*} [Fintype V] [Nonempty V] [Fintype K]
    (hK : Fintype.card K = 3) (C : TopEdgeLabeling V K)
    (k : K) (hconn : (C.labelGraph k).Connected) (t : ℕ)
    (ht : ∀ (k' : K) (c' : (C.labelGraph k').ConnectedComponent),
      c'.toSimpleGraph.edgeSet.ncard ≤ t) :
    (C.labelGraph k).edgeSet.ncard ≤ t ∧
      ∃ e : ℕ, Nat.choose (Fintype.card V) 2 ≤ (C.labelGraph k).edgeSet.ncard + 2 * e ∧
        e ^ 2 ≤ t * Nat.choose (Fintype.card V) 2 := by
  classical
  obtain ⟨c, hc⟩ := exists_component_ncard_eq_of_connected hconn
  have hEk_le : (C.labelGraph k).edgeSet.ncard ≤ t := hc ▸ ht k c
  obtain ⟨k₁, k₂, hk1, hk2, hne, huniv⟩ := exists_other_two_colors hK k
  have hsum : (C.labelGraph k).edgeSet.ncard + (C.labelGraph k₁).edgeSet.ncard +
      (C.labelGraph k₂).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
    rw [← sum_ncard_edgeSet_labelGraph C]
    have hsplit : (Finset.univ : Finset K) = {k, k₁, k₂} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact huniv j
    rw [hsplit, Finset.sum_insert (by simp [hk1, hk2]), Finset.sum_pair hne, add_assoc]
  let k_big := if (C.labelGraph k₁).edgeSet.ncard ≤ (C.labelGraph k₂).edgeSet.ncard then k₂ else k₁
  have hbig_bound : Nat.choose (Fintype.card V) 2 ≤
      (C.labelGraph k).edgeSet.ncard + 2 * (C.labelGraph k_big).edgeSet.ncard := by
    dsimp only [k_big]; split_ifs <;> omega
  obtain ⟨c', hc'⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
    (IsCompleteMultipartite.top (α := V)) (C.labelGraph_le (k := k_big))
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, card_edgeFinset_toSimpleGraph_eq_ncard,
    card_edgeFinset_top_eq_card_choose_two] at hc'
  exact ⟨hEk_le, (C.labelGraph k_big).edgeSet.ncard, hbig_bound,
    hc'.trans (Nat.mul_le_mul_right _ (ht k_big c'))⟩

private lemma max_avg_degree_component_bounds {V K : Type*} [Fintype V] [Nonempty V] [Fintype K]
    (hK : Fintype.card K = 3) (C : TopEdgeLabeling V K) :
    ∃ (k₀ : K) (c₀ : (C.labelGraph k₀).ConnectedComponent),
      Fintype.card V + 2 ≤ 3 * c₀.supp.ncard ∧
      Nat.choose (Fintype.card V) 2 * c₀.supp.ncard ≤
        3 * c₀.toSimpleGraph.edgeSet.ncard * Fintype.card V := by
  classical
  have hK_ne : (Finset.univ : Finset K).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hK]; omega
  obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_max_image
    (fun k : K ↦ (C.labelGraph k).edgeSet.ncard) hK_ne
  let H := C.labelGraph k₀
  have hH_ge : Nat.choose (Fintype.card V) 2 ≤ 3 * H.edgeSet.ncard := by
    calc Nat.choose (Fintype.card V) 2
        = ∑ k : K, (C.labelGraph k).edgeSet.ncard := (sum_ncard_edgeSet_labelGraph C).symm
      _ ≤ ∑ _ : K, H.edgeSet.ncard := Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
      _ = 3 * H.edgeSet.ncard := by rw [Finset.sum_const, Finset.card_univ, hK, smul_eq_mul]
  obtain ⟨c₀, _, hc₀⟩ := Finset.univ.exists_max_image
    (fun c : H.ConnectedComponent ↦ (c.toSimpleGraph.edgeSet.ncard : ℚ) / c.supp.ncard)
    ⟨H.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
  have hc_pos : ∀ c : H.ConnectedComponent, 0 < c.supp.ncard :=
    fun c ↦ c.nonempty_supp.ncard_pos (Set.toFinite _)
  have hcross : ∀ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard * c₀.supp.ncard ≤
      c₀.toSimpleGraph.edgeSet.ncard * c.supp.ncard := fun c ↦ by
    have hq := hc₀ c (Finset.mem_univ c)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hc_pos c)) (Nat.cast_pos.mpr (hc_pos c₀))] at hq
    exact_mod_cast hq
  have hsum_le : H.edgeSet.ncard * c₀.supp.ncard ≤
      c₀.toSimpleGraph.edgeSet.ncard * Fintype.card V := by
    calc H.edgeSet.ncard * c₀.supp.ncard
        = (∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard) * c₀.supp.ncard := by
          rw [H.sum_connectedComponent_ncard_edgeSet]
      _ = ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard * c₀.supp.ncard :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ c : H.ConnectedComponent, c₀.toSimpleGraph.edgeSet.ncard * c.supp.ncard :=
          Finset.sum_le_sum fun c _ ↦ hcross c
      _ = c₀.toSimpleGraph.edgeSet.ncard * Fintype.card V := by
          rw [← Finset.mul_sum, H.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
  have hc₀_choose : Nat.choose (Fintype.card V) 2 * c₀.supp.ncard ≤
      3 * c₀.toSimpleGraph.edgeSet.ncard * Fintype.card V := by nlinarith [hH_ge, hsum_le]
  have hdeg' : 2 * H.edgeSet.ncard ≤ (c₀.supp.ncard - 1) * Fintype.card V :=
    Nat.le_of_mul_le_mul_right
      (by nlinarith [hsum_le, two_mul_ncard_edgeSet_le_supp_mul c₀]) (hc_pos c₀)
  have hV_le : Fintype.card V * (Fintype.card V - 1) ≤
      Fintype.card V * (3 * (c₀.supp.ncard - 1)) := by
    rw [← two_mul_choose_two]; nlinarith [hH_ge, hdeg']
  have hV_le' := Nat.le_of_mul_le_mul_left hV_le Fintype.card_pos
  have hv_pos := Fintype.card_pos (α := V); have hc₀_pos := hc_pos c₀
  exact ⟨k₀, c₀, by omega, hc₀_choose⟩

private lemma bipartite_cross_ncard {V : Type*} [Finite V] {V₁ V₂ : Finset V}
    (hdisj : Disjoint V₁ V₂) {G' : SimpleGraph V}
    (hG' : ∀ u v, G'.Adj u v ↔ (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)) :
    G'.edgeSet.ncard = #V₁ * #V₂ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card]
  have h2 := G'.two_mul_card_edgeFinset
  have hset : (Finset.univ.filter fun p : V × V ↦ G'.Adj p.1 p.2) = (V₁ ×ˢ V₂) ∪ (V₂ ×ˢ V₁) := by
    ext ⟨u, v⟩; simp [hG', Finset.mem_product, Finset.mem_union]
  have hdisjP : Disjoint (V₁ ×ˢ V₂) (V₂ ×ˢ V₁) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ hu hv; rw [Finset.mem_product] at hu hv
    exact (Finset.disjoint_left.mp hdisj) hu.1 hv.1
  rw [hset, Finset.card_union_of_disjoint hdisjP, Finset.card_product, Finset.card_product,
    Nat.mul_comm #V₂ #V₁, ← two_mul] at h2; omega

private lemma bipartite_covers_side {V K : Type*} [Finite V] [Nonempty V]
    (C : TopEdgeLabeling V K) {k₁ k₂ : K} {G' : SimpleGraph V}
    (hdisjG : Disjoint (G' ⊓ C.labelGraph k₁) (G' ⊓ C.labelGraph k₂))
    (hsupG : (G' ⊓ C.labelGraph k₁) ⊔ (G' ⊓ C.labelGraph k₂) = G')
    (hconn₁ : ¬ (C.labelGraph k₁).Connected)
    (C₁ : (G' ⊓ C.labelGraph k₁).ConnectedComponent)
    {X Y : Finset V} (hXY_adj : ∀ u v, G'.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    (hXY_cov : ∀ v, v ∉ X → v ∈ Y) (hXY_complete : ∀ x ∈ X, ∀ y ∈ Y, G'.Adj x y)
    (hX_sub : (X : Set V) ⊆ C₁.supp) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      G'.edgeSet.ncard ≤ 2 * c.toSimpleGraph.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G'₁ := G' ⊓ C.labelGraph k₁; let G'₂ := G' ⊓ C.labelGraph k₂
  obtain ⟨w, hw_not⟩ : ∃ w : V, w ∉ C₁.supp := by
    by_contra! hall
    exact hconn₁ ⟨fun u v ↦ (C₁.reachable_of_mem_supp (hall u) (hall v)).mono inf_le_right⟩
  have hwY : w ∈ Y := hXY_cov w (fun hw ↦ hw_not (hX_sub hw))
  let C₂ : G'₂.ConnectedComponent := G'₂.connectedComponentMk w
  have hX_sub₂ : (X : Set V) ⊆ C₂.supp := fun x hx ↦ by
    have hn1 : ¬ G'₁.Adj w x := fun hadj ↦ hw_not ((C₁.mem_supp_congr_adj hadj).mpr (hX_sub hx))
    have h12 : G'₁.Adj w x ∨ G'₂.Adj w x := by
      rw [← sup_adj, hsupG]; exact (hXY_complete x hx w hwY).symm
    rw [ConnectedComponent.mem_supp_iff, eq_comm]
    exact ConnectedComponent.connectedComponentMk_eq_of_adj (h12.resolve_left hn1)
  have hsupp_of : ∀ (H' : SimpleGraph V) (C' : H'.ConnectedComponent),
      H' ≤ G' → (X : Set V) ⊆ C'.supp → H'.support ⊆ C'.supp := fun _ C' hle hXC' u ⟨v, huv⟩ ↦ by
    rcases hXY_adj u v (hle huv) with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact hXC' hu
    · exact (C'.mem_supp_congr_adj huv).mpr (hXC' hv)
  have hcard₁ : C₁.toSimpleGraph.edgeSet.ncard = G'₁.edgeSet.ncard := by
    have h1 := card_edgeFinset_induce_of_support_subset (hsupp_of G'₁ C₁ inf_le_left hX_sub)
    simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at h1; exact h1
  have hcard₂ : C₂.toSimpleGraph.edgeSet.ncard = G'₂.edgeSet.ncard := by
    have h2 := card_edgeFinset_induce_of_support_subset (hsupp_of G'₂ C₂ inf_le_left hX_sub₂)
    simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at h2; exact h2
  have hsumG' : G'₁.edgeSet.ncard + G'₂.edgeSet.ncard = G'.edgeSet.ncard := by
    rw [← Set.ncard_union_eq (disjoint_edgeSet.mpr hdisjG) (Set.toFinite _) (Set.toFinite _),
      ← edgeSet_sup, hsupG]
  rcases le_total C₁.toSimpleGraph.edgeSet.ncard C₂.toSimpleGraph.edgeSet.ncard with hle | hle
  · obtain ⟨c, _, hc⟩ := exists_component_superset_ncard_le (inf_le_right : G'₂ ≤ C.labelGraph k₂)
      C₂
    exact ⟨k₂, c, by omega⟩
  · obtain ⟨c, _, hc⟩ := exists_component_superset_ncard_le (inf_le_right : G'₁ ≤ C.labelGraph k₁)
      C₁
    exact ⟨k₁, c, by omega⟩

private def ColorBipartition {V : Type*} (H : SimpleGraph V)
    (X₁ Y₁ X₂ Y₂ : Finset V) (c₁ c₂ : H.ConnectedComponent) : Prop :=
  c₁ ≠ c₂ ∧ (∀ c, c = c₁ ∨ c = c₂) ∧
    (X₁ : Set V) ⊆ c₁.supp ∧ (Y₁ : Set V) ⊆ c₁.supp ∧
    (X₂ : Set V) ⊆ c₂.supp ∧ (Y₂ : Set V) ⊆ c₂.supp ∧
    (∀ x ∈ X₁, ∀ y ∈ Y₁, H.Adj x y) ∧ (∀ x ∈ X₂, ∀ y ∈ Y₂, H.Adj x y)

private lemma colorBipartition_sum_eq {V : Type*} [Finite V] {H : SimpleGraph V}
    {X₁ Y₁ X₂ Y₂ : Finset V} {c₁ c₂ : H.ConnectedComponent}
    (B : ColorBipartition H X₁ Y₁ X₂ Y₂ c₁ c₂) :
    c₁.toSimpleGraph.edgeSet.ncard + c₂.toSimpleGraph.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [← H.sum_connectedComponent_ncard_edgeSet]
  have hset : (Finset.univ : Finset H.ConnectedComponent) = {c₁, c₂} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact B.2.1 c
  rw [hset, Finset.sum_pair B.1]

private lemma two_components_of_bipartite_cross {V : Type*} [Nonempty V]
    {H : SimpleGraph V} (hdisc : ¬ H.Connected)
    {X₁ Y₁ X₂ Y₂ : Finset V} (hx₁ : X₁.Nonempty) (hx₂ : X₂.Nonempty)
    (hy₁ : Y₁.Nonempty) (hy₂ : Y₂.Nonempty)
    (hcov : ∀ v : V, v ∈ X₁ ∨ v ∈ Y₁ ∨ v ∈ X₂ ∨ v ∈ Y₂)
    (h₁ : ∀ x ∈ X₁, ∀ y ∈ Y₁, H.Adj x y) (h₂ : ∀ x ∈ X₂, ∀ y ∈ Y₂, H.Adj x y) :
    ∃ c₁ c₂, ColorBipartition H X₁ Y₁ X₂ Y₂ c₁ c₂ := by
  obtain ⟨x₁₀, hx₁₀⟩ := hx₁; obtain ⟨y₁₀, hy₁₀⟩ := hy₁
  obtain ⟨x₂₀, hx₂₀⟩ := hx₂; obtain ⟨y₂₀, hy₂₀⟩ := hy₂
  let c₁ := H.connectedComponentMk x₁₀; let c₂ := H.connectedComponentMk x₂₀
  have hX₁ : (X₁ : Set V) ⊆ c₁.supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (h₁ x hx y₁₀ hy₁₀).reachable.trans (h₁ x₁₀ hx₁₀ y₁₀ hy₁₀).reachable.symm
  have hY₁ : (Y₁ : Set V) ⊆ c₁.supp := fun y hy ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (h₁ x₁₀ hx₁₀ y hy).symm.reachable
  have hX₂ : (X₂ : Set V) ⊆ c₂.supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (h₂ x hx y₂₀ hy₂₀).reachable.trans (h₂ x₂₀ hx₂₀ y₂₀ hy₂₀).reachable.symm
  have hY₂ : (Y₂ : Set V) ⊆ c₂.supp := fun y hy ↦ by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (h₂ x₂₀ hx₂₀ y hy).symm.reachable
  have hne : c₁ ≠ c₂ := fun heq ↦ hdisc ⟨fun a b ↦ by
    have mem_c₁ : ∀ v : V, v ∈ c₁.supp := fun v ↦ by
      rcases hcov v with hv | hv | hv | hv
      · exact hX₁ hv
      · exact hY₁ hv
      · exact heq ▸ hX₂ hv
      · exact heq ▸ hY₂ hv
    exact c₁.reachable_of_mem_supp (mem_c₁ a) (mem_c₁ b)⟩
  have huniv : ∀ c : H.ConnectedComponent, c = c₁ ∨ c = c₂ := fun c ↦ by
    obtain ⟨v, hv⟩ := c.exists_rep; change H.connectedComponentMk v = c at hv
    have hvs : v ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff, hv]
    rcases hcov v with hv' | hv' | hv' | hv'
    · exact Or.inl (ConnectedComponent.eq_of_common_vertex hvs (hX₁ hv'))
    · exact Or.inl (ConnectedComponent.eq_of_common_vertex hvs (hY₁ hv'))
    · exact Or.inr (ConnectedComponent.eq_of_common_vertex hvs (hX₂ hv'))
    · exact Or.inr (ConnectedComponent.eq_of_common_vertex hvs (hY₂ hv'))
  exact ⟨c₁, c₂, hne, huniv, hX₁, hY₁, hX₂, hY₂, h₁, h₂⟩

private lemma adj_third_color {V K : Type*} (C : TopEdgeLabeling V K) {kc ka kb : K}
    (hun : ∀ k, k = kc ∨ k = ka ∨ k = kb) {x y : V} (hne : x ≠ y)
    (hna : ¬ (C.labelGraph ka).Adj x y) (hnb : ¬ (C.labelGraph kb).Adj x y) :
    (C.labelGraph kc).Adj x y := by
  rw [TopEdgeLabeling.labelGraph_adj]; refine ⟨hne, ?_⟩
  rcases hun (C.get x y hne) with rfl | rfl | rfl
  · rfl
  · exact False.elim (hna ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hne, rfl⟩))
  · exact False.elim (hnb ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hne, rfl⟩))

private lemma not_adj_of_ne_component {V : Type*} {H : SimpleGraph V}
    {c₁ c₂ : H.ConnectedComponent} (hne : c₁ ≠ c₂) {x y : V}
    (hx : x ∈ c₁.supp) (hy : y ∈ c₂.supp) : ¬ H.Adj x y :=
  fun h ↦ hne (ConnectedComponent.eq_of_common_vertex ((c₁.mem_supp_congr_adj h).mp hx) hy)

private lemma disconnected_3coloring_dichotomy {V K : Type*} [Fintype V] [Nonempty V] [Fintype K]
    (hK : Fintype.card K = 3) (C : TopEdgeLabeling V K)
    (hdisc : ∀ k : K, ¬ (C.labelGraph k).Connected) :
    (∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      Fintype.card V + 2 ≤ 3 * c.supp.ncard ∧
      Nat.choose (Fintype.card V) 2 * c.supp.ncard ≤
        3 * c.toSimpleGraph.edgeSet.ncard * Fintype.card V ∧
      Fintype.card V < 2 * c.supp.ncard) ∨
    (∃ (k : K) (c : (C.labelGraph k).ConnectedComponent) (v₁ v₂ : ℕ),
      Fintype.card V + 2 ≤ 3 * v₁ ∧ 2 * v₁ ≤ Fintype.card V ∧ v₁ + v₂ = Fintype.card V ∧
      v₁ * v₂ ≤ 2 * c.toSimpleGraph.edgeSet.ncard) ∨
    (∃ (k₀ k₁ k₂ : K) (A₁ A₂ B₁ B₂ : Finset V) (r₁ r₂ : (C.labelGraph k₀).ConnectedComponent)
      (g₁ g₂ : (C.labelGraph k₁).ConnectedComponent) (b₁ b₂ : (C.labelGraph k₂).ConnectedComponent),
      (k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧ ∀ k : K, k = k₀ ∨ k = k₁ ∨ k = k₂) ∧
      (A₁.Nonempty ∧ A₂.Nonempty ∧ B₁.Nonempty ∧ B₂.Nonempty) ∧
      (∀ v : V, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ B₁ ∨ v ∈ B₂) ∧
      (Disjoint A₁ A₂ ∧ Disjoint A₁ B₁ ∧ Disjoint A₁ B₂ ∧
        Disjoint A₂ B₁ ∧ Disjoint A₂ B₂ ∧ Disjoint B₁ B₂) ∧
      ColorBipartition (C.labelGraph k₀) A₁ A₂ B₁ B₂ r₁ r₂ ∧
      ColorBipartition (C.labelGraph k₁) A₁ B₁ A₂ B₂ g₁ g₂ ∧
      ColorBipartition (C.labelGraph k₂) A₁ B₂ A₂ B₁ b₁ b₂ ∧
      Fintype.card V + 2 ≤ 3 * (#A₁ + #A₂) ∧ 2 * (#A₁ + #A₂) ≤ Fintype.card V) := by
  classical
  obtain ⟨k₀, c₀, hV1_lo, havg⟩ := max_avg_degree_component_bounds hK C
  by_cases hV1_hi : Fintype.card V < 2 * c₀.supp.ncard
  · exact Or.inl ⟨k₀, c₀, hV1_lo, havg, hV1_hi⟩
  push Not at hV1_hi
  let V₁ : Finset V := c₀.supp.toFinset
  let V₂ : Finset V := V₁ᶜ
  have hV₁_card : #V₁ = c₀.supp.ncard := by
    rw [← Set.ncard_coe_finset V₁, Set.coe_toFinset c₀.supp]
  have hV₁_pos : 0 < #V₁ := hV₁_card ▸ c₀.nonempty_supp.ncard_pos (Set.toFinite _)
  have hV₂_card : #V₁ + #V₂ = Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_add_card_compl V₁
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hV₁_pos
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < #V₂)
  have huv_ne : u₁ ≠ v₂ := fun heq ↦ (Finset.mem_compl.mp hv₂) (heq ▸ hu₁)
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ (u ∈ V₁ ∧ v ∈ V₂) ∨ (u ∈ V₂ ∧ v ∈ V₁)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨a, b⟩ ↦ (Finset.mem_compl.mp b) a)
        (fun ⟨a, b⟩ ↦ (Finset.mem_compl.mp a) b)⟩ }
  have hG'_card : G'.edgeSet.ncard = #V₁ * #V₂ :=
    bipartite_cross_ncard disjoint_compl_right (fun _ _ ↦ Iff.rfl)
  have hG'_not_red : ∀ u v, G'.Adj u v → ¬ (C.labelGraph k₀).Adj u v := fun u v huv hadj ↦ by
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact (Finset.mem_compl.mp hv) (Set.mem_toFinset.mpr
        ((c₀.mem_supp_congr_adj hadj).mp (Set.mem_toFinset.mp hu)))
    · exact (Finset.mem_compl.mp hu) (Set.mem_toFinset.mpr
        ((c₀.mem_supp_congr_adj hadj.symm).mp (Set.mem_toFinset.mp hv)))
  let k₁ : K := C.get u₁ v₂ huv_ne
  have hk01 : k₀ ≠ k₁ := fun heq ↦ hG'_not_red u₁ v₂ (Or.inl ⟨hu₁, hv₂⟩)
    ((TopEdgeLabeling.labelGraph_adj u₁ v₂).mpr ⟨huv_ne, heq.symm⟩)
  obtain ⟨ka, kb, hka, hkb, hkab, hkab_univ⟩ := exists_other_two_colors hK k₀
  obtain ⟨k₂, hk20, hk21, hk_univ⟩ :
      ∃ k₂, k₂ ≠ k₀ ∧ k₂ ≠ k₁ ∧ ∀ k, k = k₀ ∨ k = k₁ ∨ k = k₂ := by
    rcases hkab_univ k₁ with h | rfl | rfl
    · exact False.elim (hk01 h.symm)
    · exact ⟨kb, hkb.symm, hkab.symm, hkab_univ⟩
    · exact ⟨ka, hka.symm, hkab, fun k ↦ by rcases hkab_univ k with h | h | h <;> tauto⟩
  let G'₁ := G' ⊓ C.labelGraph k₁; let G'₂ := G' ⊓ C.labelGraph k₂
  have hdisjG : Disjoint G'₁ G'₂ := by
    rw [SimpleGraph.disjoint_left]; intro u v h1 h2
    exact (C.pairwise_disjoint_labelGraph hk21.symm).le_bot ⟨h1.2, h2.2⟩
  have hsupG : G'₁ ⊔ G'₂ = G' := by
    ext u v; rw [sup_adj, inf_adj, inf_adj]
    refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
    have hnot0 : C.get u v huv.ne ≠ k₀ := fun heq ↦
      hG'_not_red u v huv ((TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv.ne, heq⟩)
    rcases hk_univ (C.get u v huv.ne) with h0 | h1 | h2
    · exact False.elim (hnot0 h0)
    · exact Or.inl ⟨huv, (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv.ne, h1⟩⟩
    · exact Or.inr ⟨huv, (TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv.ne, h2⟩⟩
  let C₁ : G'₁.ConnectedComponent := G'₁.connectedComponentMk u₁
  let S₁ : Finset V := C₁.supp.toFinset
  let A₁ := V₁ ∩ S₁; let A₂ := V₁ \ S₁; let B₁ := V₂ ∩ S₁; let B₂ := V₂ \ S₁
  have hG'₁_uv : G'₁.Adj u₁ v₂ :=
    ⟨Or.inl ⟨hu₁, hv₂⟩, (TopEdgeLabeling.labelGraph_adj u₁ v₂).mpr ⟨huv_ne, rfl⟩⟩
  by_cases hcov : A₂ = ∅ ∨ B₂ = ∅
  · refine Or.inr (Or.inl ?_)
    rcases hcov with hA₂ | hB₂
    · have hsub : (V₁ : Set V) ⊆ C₁.supp := fun x hx ↦ by
        by_contra hxn
        exact Finset.notMem_empty x (hA₂ ▸ Finset.mem_sdiff.mpr ⟨hx, by simpa [S₁] using hxn⟩)
      obtain ⟨k, c, hc⟩ := bipartite_covers_side C hdisjG hsupG (hdisc k₁) C₁
        (fun _ _ h ↦ h) (fun v hv ↦ Finset.mem_compl.mpr hv) (fun x hx y hy ↦ Or.inl ⟨hx, hy⟩)
        hsub
      exact ⟨k, c, #V₁, #V₂, hV₁_card ▸ hV1_lo, hV₁_card ▸ hV1_hi, hV₂_card, hG'_card ▸ hc⟩
    · have hsub : (V₂ : Set V) ⊆ C₁.supp := fun x hx ↦ by
        by_contra hxn
        exact Finset.notMem_empty x (hB₂ ▸ Finset.mem_sdiff.mpr ⟨hx, by simpa [S₁] using hxn⟩)
      obtain ⟨k, c, hc⟩ := bipartite_covers_side C hdisjG hsupG (hdisc k₁) C₁
        (fun _ _ h ↦ Or.symm h) (fun v hv ↦ by simpa [V₂] using hv)
        (fun x hx y hy ↦ Or.inr ⟨hx, hy⟩) hsub
      exact ⟨k, c, #V₁, #V₂, hV₁_card ▸ hV1_lo, hV₁_card ▸ hV1_hi, hV₂_card, hG'_card ▸ hc⟩
  · push Not at hcov
    obtain ⟨hA₂_ne, hB₂_ne⟩ := hcov
    have hA₁_ne : A₁.Nonempty := ⟨u₁, Finset.mem_inter.mpr ⟨hu₁, Set.mem_toFinset.mpr rfl⟩⟩
    have hB₁_ne : B₁.Nonempty := ⟨v₂, Finset.mem_inter.mpr
      ⟨hv₂, Set.mem_toFinset.mpr (ConnectedComponent.connectedComponentMk_eq_of_adj hG'₁_uv).symm⟩⟩
    have h_part : ∀ v : V, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ B₁ ∨ v ∈ B₂ := fun v ↦ by
      by_cases hv1 : v ∈ V₁ <;> by_cases hvS : v ∈ S₁
      · exact Or.inl (Finset.mem_inter.mpr ⟨hv1, hvS⟩)
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hv1, hvS⟩))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hv1, hvS⟩)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hv1, hvS⟩)))
    have hnotG1 : ∀ {x y : V}, x ∈ S₁ → y ∉ S₁ → ¬ G'₁.Adj x y := fun hx hy hadj ↦
      hy (Set.mem_toFinset.mpr ((C₁.mem_supp_congr_adj hadj).mp (Set.mem_toFinset.mp hx)))
    have hcross_blue1 : ∀ a ∈ A₁, ∀ b ∈ B₂, (C.labelGraph k₂).Adj a b := fun a ha b hb ↦ by
      have h12 : G'₁.Adj a b ∨ G'₂.Adj a b := by
        rw [← sup_adj, hsupG]; exact Or.inl ⟨Finset.inter_subset_left ha, Finset.sdiff_subset hb⟩
      exact (h12.resolve_left (hnotG1 (Finset.mem_inter.mp ha).2 (Finset.mem_sdiff.mp hb).2)).2
    have hcross_blue2 : ∀ a ∈ A₂, ∀ b ∈ B₁, (C.labelGraph k₂).Adj a b := fun a ha b hb ↦ by
      have h12 : G'₁.Adj a b ∨ G'₂.Adj a b := by
        rw [← sup_adj, hsupG]; exact Or.inl ⟨Finset.sdiff_subset ha, Finset.inter_subset_left hb⟩
      exact (h12.resolve_left (fun h ↦
        hnotG1 (Finset.mem_inter.mp hb).2 (Finset.mem_sdiff.mp ha).2 h.symm)).2
    obtain ⟨b₁, b₂, blue⟩ := two_components_of_bipartite_cross (hdisc k₂) hA₁_ne hA₂_ne
      hB₂_ne hB₁_ne (fun v ↦ by rcases h_part v with h | h | h | h <;> tauto)
      hcross_blue1 hcross_blue2
    have hcross_green1 : ∀ a ∈ A₁, ∀ b ∈ B₁, (C.labelGraph k₁).Adj a b := fun a ha b hb ↦
      adj_third_color C (fun k ↦ by rcases hk_univ k with h | h | h <;> tauto)
        (fun h ↦ (Finset.mem_compl.mp (Finset.inter_subset_left hb))
          (h ▸ Finset.inter_subset_left ha))
        (hG'_not_red a b (Or.inl ⟨Finset.inter_subset_left ha, Finset.inter_subset_left hb⟩))
        (not_adj_of_ne_component blue.1 (blue.2.2.1 ha) (blue.2.2.2.2.2.1 hb))
    have hcross_green2 : ∀ a ∈ A₂, ∀ b ∈ B₂, (C.labelGraph k₁).Adj a b := fun a ha b hb ↦
      adj_third_color C (fun k ↦ by rcases hk_univ k with h | h | h <;> tauto)
        (fun h ↦ (Finset.mem_compl.mp (Finset.sdiff_subset hb)) (h ▸ Finset.sdiff_subset ha))
        (hG'_not_red a b (Or.inl ⟨Finset.sdiff_subset ha, Finset.sdiff_subset hb⟩))
        (not_adj_of_ne_component blue.1.symm (blue.2.2.2.2.1 ha) (blue.2.2.2.1 hb))
    obtain ⟨g₁, g₂, green⟩ := two_components_of_bipartite_cross (hdisc k₁) hA₁_ne hA₂_ne
      hB₁_ne hB₂_ne (fun v ↦ by rcases h_part v with h | h | h | h <;> tauto)
      hcross_green1 hcross_green2
    have hcross_redA : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, (C.labelGraph k₀).Adj a₁ a₂ := fun x hx y hy ↦
      adj_third_color C hk_univ
        (fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ (Finset.mem_inter.mp hx).2))
        (not_adj_of_ne_component green.1 (green.2.2.1 hx) (green.2.2.2.2.1 hy))
        (not_adj_of_ne_component blue.1 (blue.2.2.1 hx) (blue.2.2.2.2.1 hy))
    have hcross_redB : ∀ b₁' ∈ B₁, ∀ b₂' ∈ B₂, (C.labelGraph k₀).Adj b₁' b₂' := fun x hx y hy ↦
      adj_third_color C hk_univ
        (fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ (Finset.mem_inter.mp hx).2))
        (not_adj_of_ne_component green.1 (green.2.2.2.1 hx) (green.2.2.2.2.2.1 hy))
        (not_adj_of_ne_component blue.1.symm (blue.2.2.2.2.2.1 hx) (blue.2.2.2.1 hy))
    obtain ⟨r₁, r₂, red⟩ := two_components_of_bipartite_cross (hdisc k₀) hA₁_ne hB₁_ne hA₂_ne
      hB₂_ne (fun v ↦ by rcases h_part v with h | h | h | h <;> tauto) hcross_redA hcross_redB
    have hd_side : ∀ {X Y : Finset V}, X ⊆ V₁ → Y ⊆ V₂ → Disjoint X Y :=
      fun hX hY ↦ Finset.disjoint_left.mpr fun x hx hy ↦ (Finset.mem_compl.mp (hY hy)) (hX hx)
    have hd12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd34 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hV₁_eq : #A₁ + #A₂ = #V₁ := by
      rw [← Finset.card_union_of_disjoint hd12]; congr 1; ext v
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    exact Or.inr (Or.inr ⟨k₀, k₁, k₂, A₁, A₂, B₁, B₂, r₁, r₂, g₁, g₂, b₁, b₂,
      ⟨hk01, hk20.symm, hk21.symm, hk_univ⟩, ⟨hA₁_ne, hA₂_ne, hB₁_ne, hB₂_ne⟩, h_part,
      ⟨hd12, hd_side Finset.inter_subset_left Finset.inter_subset_left,
        hd_side Finset.inter_subset_left Finset.sdiff_subset,
        hd_side Finset.sdiff_subset Finset.inter_subset_left,
        hd_side Finset.sdiff_subset Finset.sdiff_subset, hd34⟩,
      red, green, blue, hV₁_eq ▸ hV₁_card ▸ hV1_lo, hV₁_eq ▸ hV₁_card ▸ hV1_hi⟩)

/-! ### Lemma `lem:3lb`: 3-color lower bound -/

/-- Every 3-edge-coloring of the complete graph on a finite nonempty vertex type `V` contains a
monochromatic connected component with at least `Nat.ceil ((Nat.choose (Fintype.card V) 2 : ℝ) / 6)`
edges. -/
theorem exists_three_coloring_component_ge_ceil_sixth {V K : Type*} [Fintype V] [Nonempty V]
    [Fintype K] (hK : Fintype.card K = 3) (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      Nat.ceil ((Nat.choose (Fintype.card V) 2 : ℝ) / 6) ≤ #c.toSimpleGraph.edgeFinset := by
  classical
  have h_to_nat : ∀ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      Nat.ceil ((Nat.choose (Fintype.card V) 2 : ℝ) / 6) ≤ #c.toSimpleGraph.edgeFinset ↔
        Nat.choose (Fintype.card V) 2 ≤ 6 * c.toSimpleGraph.edgeSet.ncard := fun k c ↦ by
    rw [card_edgeFinset_toSimpleGraph_eq_ncard, ceil_sixth_le_iff]
  by_cases hn : Fintype.card V ≤ 1
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K)
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨k, (C.labelGraph k).connectedComponentMk v, ?_⟩
    rw [h_to_nat, Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have hn2 : 2 ≤ Fintype.card V := by omega
  have hch_pos : 0 < Nat.choose (Fintype.card V) 2 := Nat.choose_pos hn2
  by_contra! hnone
  have hlt : ∀ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      6 * c.toSimpleGraph.edgeSet.ncard < Nat.choose (Fintype.card V) 2 := fun k c ↦ by
    have := Nat.not_le.mpr (hnone k c); rwa [h_to_nat, not_le] at this
  let t : ℕ := (Nat.choose (Fintype.card V) 2 - 1) / 6
  have ht_le : ∀ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      c.toSimpleGraph.edgeSet.ncard ≤ t := fun k c ↦ by have := hlt k c; omega
  have hdisc : ∀ k : K, ¬ (C.labelGraph k).Connected := by
    intro k hconn
    obtain ⟨_, e, hsum_le, he_sq⟩ := connected_color_dichotomy hK C k hconn t ht_le
    obtain ⟨c, hc⟩ := exists_component_ncard_eq_of_connected hconn
    have hEk_lt : 6 * (C.labelGraph k).edgeSet.ncard < Nat.choose (Fintype.card V) 2 := hc ▸ hlt k c
    have he_ge : 5 * Nat.choose (Fintype.card V) 2 < 12 * e := by omega
    have hm1 : 25 * (Nat.choose (Fintype.card V) 2) ^ 2 < 144 * e ^ 2 := by nlinarith
    have hm2 := Nat.mul_le_mul_left 144 he_sq
    have hm3 : 144 * t < 24 * Nat.choose (Fintype.card V) 2 := by omega
    nlinarith
  rcases disconnected_3coloring_dichotomy hK C hdisc with
    ⟨k, c, _, havg, hV1_hi⟩ | ⟨k, c, v₁, v₂, hlo, hhi, hsum, hle⟩ |
      ⟨k₀, k₁, k₂, _, _, _, _, r₁, r₂, g₁, g₂, b₁, b₂, hk, _, _, _, hred, hgreen, hblue, _, _⟩
  · have hlt_c := hlt k c
    have h1 : Nat.choose (Fintype.card V) 2 * (Fintype.card V + 1) ≤
        6 * c.toSimpleGraph.edgeSet.ncard * Fintype.card V := by nlinarith [havg, hV1_hi]
    nlinarith
  · have h9 : 2 * Fintype.card V ^ 2 ≤ 9 * (v₁ * v₂) := by
      have hsq : (3 * (v₁ : ℤ) - Fintype.card V) * (2 * Fintype.card V - 3 * v₁) ≥ 0 := by
        nlinarith [hlo, hhi]
      zify [show 0 ≤ Fintype.card V by omega]; nlinarith
    have h2ch : 2 * Nat.choose (Fintype.card V) 2 < Fintype.card V ^ 2 := by
      rw [two_mul_choose_two]; zify [show 1 ≤ Fintype.card V by omega]; nlinarith
    have hlt_c := hlt k c; omega
  · have hK_set : (Finset.univ : Finset K) = {k₀, k₁, k₂} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hk.2.2.2 k
    have hsumK := sum_ncard_edgeSet_labelGraph C
    rw [hK_set, Finset.sum_insert (by simp [hk.1, hk.2.1]), Finset.sum_pair hk.2.2.1] at hsumK
    have hsum6 : r₁.toSimpleGraph.edgeSet.ncard + r₂.toSimpleGraph.edgeSet.ncard +
        g₁.toSimpleGraph.edgeSet.ncard + g₂.toSimpleGraph.edgeSet.ncard +
        b₁.toSimpleGraph.edgeSet.ncard + b₂.toSimpleGraph.edgeSet.ncard =
        Nat.choose (Fintype.card V) 2 := by
      linarith [colorBipartition_sum_eq hred, colorBipartition_sum_eq hgreen,
        colorBipartition_sum_eq hblue]
    have h1 := hlt k₀ r₁; have h2 := hlt k₀ r₂; have h3 := hlt k₁ g₁
    have h4 := hlt k₁ g₂; have h5 := hlt k₂ b₁; have h6 := hlt k₂ b₂
    omega

/-- `M(n, 3) ≥ Nat.ceil ((Nat.choose n 2 : ℝ) / 6)` for every `n : ℕ`. -/
theorem ceil_sixth_le_maxMonoCompEdges_three (n : ℕ) :
    Nat.ceil ((Nat.choose n 2 : ℝ) / 6) ≤ maxMonoCompEdges n 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨C, hC⟩ :=
    (maxMonoCompEdges_le_iff (n := n) (m := maxMonoCompEdges n 3) (by omega : 1 ≤ 3)).mp le_rfl
  obtain ⟨k, c, hc⟩ := exists_three_coloring_component_ge_ceil_sixth (Fintype.card_fin 3) C
  rw [Fintype.card_fin] at hc
  exact hc.trans ((card_connectedComponent_edgeFinset_le_maxCompEdges C k c).trans hC)

/-! ### Small-`n` extremal case `M(17, 3) = 24` -/

private lemma labelGraph_pullback_subtype {V K : Type*} (C : TopEdgeLabeling V K)
    (P : Finset V) (k : K) :
    (C.labelGraph k).induce (P : Set V) =
      ((C.pullback (Function.Embedding.subtype (· ∈ P))).labelGraph k) := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.induce_adj, TopEdgeLabeling.labelGraph_adj]
  have hget : ∀ H : (⟨x, hx⟩ : P) ≠ ⟨y, hy⟩,
      (C.pullback (Function.Embedding.subtype (· ∈ P))).get ⟨x, hx⟩ ⟨y, hy⟩ H =
        C.get x y (Subtype.coe_ne_coe.mpr H) := fun H ↦ by
    simp only [EdgeLabeling.get_eq, TopEdgeLabeling.pullback, EdgeLabeling.pullback_apply]; congr 2
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne, (hget _).trans h⟩,
    fun ⟨hne, h⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne, (hget hne).symm.trans h⟩⟩

private lemma fig1_induce_sum {V K : Type*} [Finite V] [Fintype K]
    (C : TopEdgeLabeling V K) (P : Finset V) :
    ∑ k : K, ((C.labelGraph k).induce (P : Set V)).edgeSet.ncard = Nat.choose #P 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hsum := sum_ncard_edgeSet_labelGraph (C.pullback (Function.Embedding.subtype (· ∈ P)))
  simp_rw [← labelGraph_pullback_subtype C P] at hsum
  rwa [Fintype.card_coe] at hsum

private lemma size5_part_ge_24 (C : TopEdgeLabeling (Fin 17) (Fin 3))
    {k₀ k₁ k₂ : Fin 3} (hk01 : k₀ ≠ k₁) (hk02 : k₀ ≠ k₂) (hk12 : k₁ ≠ k₂)
    (hk_univ : ∀ k, k = k₀ ∨ k = k₁ ∨ k = k₂)
    {P Q₀ Q₁ Q₂ : Finset (Fin 17)} (hP : #P = 5) (hQ₀ : #Q₀ = 4) (hQ₁ : #Q₁ = 4) (hQ₂ : #Q₂ = 4)
    (hd₀ : Disjoint P Q₀) (hd₁ : Disjoint P Q₁) (hd₂ : Disjoint P Q₂)
    {c₀ : (C.labelGraph k₀).ConnectedComponent} {c₁ : (C.labelGraph k₁).ConnectedComponent}
    {c₂ : (C.labelGraph k₂).ConnectedComponent}
    (hP₀ : (P : Set (Fin 17)) ⊆ c₀.supp) (hQ₀s : (Q₀ : Set (Fin 17)) ⊆ c₀.supp)
    (hP₁ : (P : Set (Fin 17)) ⊆ c₁.supp) (hQ₁s : (Q₁ : Set (Fin 17)) ⊆ c₁.supp)
    (hP₂ : (P : Set (Fin 17)) ⊆ c₂.supp) (hQ₂s : (Q₂ : Set (Fin 17)) ⊆ c₂.supp)
    (ha₀ : ∀ p ∈ P, ∀ q ∈ Q₀, (C.labelGraph k₀).Adj p q)
    (ha₁ : ∀ p ∈ P, ∀ q ∈ Q₁, (C.labelGraph k₁).Adj p q)
    (ha₂ : ∀ p ∈ P, ∀ q ∈ Q₂, (C.labelGraph k₂).Adj p q) :
    24 ≤ c₀.toSimpleGraph.edgeSet.ncard ∨ 24 ≤ c₁.toSimpleGraph.edgeSet.ncard ∨
      24 ≤ c₂.toSimpleGraph.edgeSet.ncard := by
  have hsum := fig1_induce_sum C P
  have hK_split : (Finset.univ : Finset (Fin 3)) = {k₀, k₁, k₂} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hk_univ j
  rw [hK_split, Finset.sum_insert (by simp [hk01, hk02]), Finset.sum_pair hk12, hP,
    show Nat.choose 5 2 = 10 by decide] at hsum
  have h4 : 4 ≤ ((C.labelGraph k₀).induce (P : Set (Fin 17))).edgeSet.ncard ∨
      4 ≤ ((C.labelGraph k₁).induce (P : Set (Fin 17))).edgeSet.ncard ∨
      4 ≤ ((C.labelGraph k₂).induce (P : Set (Fin 17))).edgeSet.ncard := by omega
  rcases h4 with h | h | h
  · exact Or.inl (by
      have := ncard_induce_add_cross_le_component hd₀ hP₀ hQ₀s ha₀; rw [hP, hQ₀] at this; omega)
  · exact Or.inr (Or.inl (by
      have := ncard_induce_add_cross_le_component hd₁ hP₁ hQ₁s ha₁; rw [hP, hQ₁] at this; omega))
  · exact Or.inr (Or.inr (by
      have := ncard_induce_add_cross_le_component hd₂ hP₂ hQ₂s ha₂; rw [hP, hQ₂] at this; omega))

private lemma seventeen_lower_bound_aux (C : TopEdgeLabeling (Fin 17) (Fin 3)) :
    24 ≤ maxCompEdges C := by
  classical
  rw [le_maxCompEdges_iff]
  by_contra! hnone
  have hlt : ∀ (k : Fin 3) (c : (C.labelGraph k).ConnectedComponent),
      c.toSimpleGraph.edgeSet.ncard ≤ 23 := fun k c ↦ by have := hnone k c; omega
  have h17 : Nat.choose 17 2 = 136 := by decide
  have hdisc : ∀ k : Fin 3, ¬ (C.labelGraph k).Connected := by
    intro k hconn
    obtain ⟨_, e, hsum_le, he_sq⟩ := connected_color_dichotomy (Fintype.card_fin 3) C k hconn 23 hlt
    rw [Fintype.card_fin, h17] at hsum_le he_sq
    obtain ⟨c, hc⟩ := exists_component_ncard_eq_of_connected hconn
    have hEk_le : (C.labelGraph k).edgeSet.ncard ≤ 23 := hc ▸ hlt k c
    nlinarith
  rcases disconnected_3coloring_dichotomy (Fintype.card_fin 3) C hdisc with
    ⟨k, c, hlo, havg, hV1_hi⟩ | ⟨k, c, v₁, v₂, hlo, hhi, hsum, hle⟩ |
      ⟨k₀, k₁, k₂, A₁, A₂, B₁, B₂, r₁, r₂, g₁, g₂, b₁, b₂, hk, hne, hpart, hdisj,
        hred, hgreen, hblue, hlo, hhi⟩
  · rw [Fintype.card_fin] at hlo havg hV1_hi; rw [h17] at havg
    have hlt_c := hlt k c; nlinarith
  · rw [Fintype.card_fin] at hlo hhi hsum
    have hlt_c := hlt k c; nlinarith
  · rw [Fintype.card_fin] at hlo hhi
    have hU : A₁ ∪ A₂ ∪ B₁ ∪ B₂ = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart v with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hd2 : Disjoint (A₁ ∪ A₂) B₁ := Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2.2.1⟩
    have hd3 : Disjoint (A₁ ∪ A₂ ∪ B₁) B₂ := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj.2.2.1, hdisj.2.2.2.2.1⟩, hdisj.2.2.2.2.2⟩
    have hpart17 : #A₁ + #A₂ + #B₁ + #B₂ = 17 := by
      have hcardU := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hdisj.1, Finset.card_univ, Fintype.card_fin] at hcardU
      exact hcardU
    have ha1_pos := hne.1.card_pos; have ha2_pos := hne.2.1.card_pos
    have hb1_pos := hne.2.2.1.card_pos; have hb2_pos := hne.2.2.2.card_pos
    have hprod : ∀ {k : Fin 3} {c : (C.labelGraph k).ConnectedComponent} {P Q : Finset (Fin 17)},
        Disjoint P Q → (P : Set (Fin 17)) ⊆ c.supp → (Q : Set (Fin 17)) ⊆ c.supp →
        (∀ p ∈ P, ∀ q ∈ Q, (C.labelGraph k).Adj p q) → #P * #Q ≤ 23 :=
      fun {k c _ _} hd hP hQ ha ↦ by
        have h1 := ncard_induce_add_cross_le_component hd hP hQ ha; have h2 := hlt k c; omega
    have h_a12 := hprod hdisj.1 hred.2.2.1 hred.2.2.2.1 hred.2.2.2.2.2.2.1
    have h_b12 := hprod hdisj.2.2.2.2.2 hred.2.2.2.2.1 hred.2.2.2.2.2.1 hred.2.2.2.2.2.2.2
    have h_a1b1 := hprod hdisj.2.1 hgreen.2.2.1 hgreen.2.2.2.1 hgreen.2.2.2.2.2.2.1
    have h_a2b2 := hprod hdisj.2.2.2.2.1 hgreen.2.2.2.2.1 hgreen.2.2.2.2.2.1 hgreen.2.2.2.2.2.2.2
    have h_a1b2 := hprod hdisj.2.2.1 hblue.2.2.1 hblue.2.2.2.1 hblue.2.2.2.2.2.2.1
    have h_a2b1 := hprod hdisj.2.2.2.1 hblue.2.2.2.2.1 hblue.2.2.2.2.2.1 hblue.2.2.2.2.2.2.2
    have hsizes : #A₁ = 4 ∧ #A₂ = 4 ∧ ((#B₁ = 5 ∧ #B₂ = 4) ∨ (#B₁ = 4 ∧ #B₂ = 5)) := by
      by_cases hA_sum : #A₁ + #A₂ = 7
      · have hA_max : 4 ≤ #A₁ ∨ 4 ≤ #A₂ := by omega
        by_cases hB5 : #B₁ = 5 ∧ #B₂ = 5
        · nlinarith
        · have hB_max : 6 ≤ #B₁ ∨ 6 ≤ #B₂ := by omega
          rcases hA_max with hA | hA <;> rcases hB_max with hB | hB <;> nlinarith
      · have hB_max : 5 ≤ #B₁ ∨ 5 ≤ #B₂ := by omega
        have hA_max : 4 ≤ #A₁ ∨ 4 ≤ #A₂ := by omega
        have hB_lt6 : #B₁ ≤ 5 ∧ #B₂ ≤ 5 := by
          constructor <;> by_contra! hbig <;> rcases hA_max with hA | hA <;> nlinarith
        have hA_lt5 : #A₁ ≤ 4 ∧ #A₂ ≤ 4 := by
          constructor <;> by_contra! hbig <;> rcases hB_max with hB | hB <;> nlinarith
        omega
    rcases hsizes with ⟨ha1, ha2, ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩⟩
    · have hge := size5_part_ge_24 C hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
        hb1 hb2 ha1 ha2 hdisj.2.2.2.2.2 hdisj.2.1.symm hdisj.2.2.2.1.symm
        hred.2.2.2.2.1 hred.2.2.2.2.2.1 hgreen.2.2.2.1 hgreen.2.2.1
        hblue.2.2.2.2.2.1 hblue.2.2.2.2.1 hred.2.2.2.2.2.2.2
        (fun b hb a ha ↦ (hgreen.2.2.2.2.2.2.1 a ha b hb).symm)
        (fun b hb a ha ↦ (hblue.2.2.2.2.2.2.2 a ha b hb).symm)
      rcases hge with h | h | h
      · exact absurd h (by have := hlt k₀ r₂; omega)
      · exact absurd h (by have := hlt k₁ g₁; omega)
      · exact absurd h (by have := hlt k₂ b₂; omega)
    · have hge := size5_part_ge_24 C hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
        hb2 hb1 ha2 ha1 hdisj.2.2.2.2.2.symm hdisj.2.2.2.2.1.symm hdisj.2.2.1.symm
        hred.2.2.2.2.2.1 hred.2.2.2.2.1 hgreen.2.2.2.2.2.1 hgreen.2.2.2.2.1
        hblue.2.2.2.1 hblue.2.2.1
        (fun b₂' hb₂' b₁' hb₁' ↦ (hred.2.2.2.2.2.2.2 b₁' hb₁' b₂' hb₂').symm)
        (fun b₂' hb₂' a₂' ha₂' ↦ (hgreen.2.2.2.2.2.2.2 a₂' ha₂' b₂' hb₂').symm)
        (fun b₂' hb₂' a₁' ha₁' ↦ (hblue.2.2.2.2.2.2.1 a₁' ha₁' b₂' hb₂').symm)
      rcases hge with h | h | h
      · exact absurd h (by have := hlt k₀ r₂; omega)
      · exact absurd h (by have := hlt k₁ g₂; omega)
      · exact absurd h (by have := hlt k₂ b₁; omega)

/-- Symmetric color assignment on `Fin 17` partitioning vertices into `{0..4}`, `{5..8}`, `{9..12}`,
`{13..16}` with pairwise-disjoint two-block cross-colorings and internal part color budgets
`(4,3,3)`, `(0,3,3)`, `(2,1,3)`, `(2,4,0)`. -/
@[expose] def threeColorWitness17Color (x y : Fin 17) : Fin 3 :=
  let a := min x.1 y.1; let b := max x.1 y.1
  if b < 5 then (if a = 0 then 0 else if a = 1 then 1 else 2)
  else if a < 5 then (if b < 9 then 0 else if b < 13 then 1 else 2)
  else if b < 9 then (if a = 5 then 1 else 2)
  else if a < 9 then (if b < 13 then 2 else 1)
  else if b < 13 then (if a = 9 ∧ b ≤ 11 then 0 else if a = 9 then 1 else 2)
  else if a < 13 then 0 else (if a = 13 ∧ b ≤ 15 then 0 else 1)

/-- Explicit 3-edge-coloring of `K₁₇` witnessing `maxCompEdges ≤ 24`. -/
@[expose] def threeColorWitness17 : TopEdgeLabeling (Fin 17) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ ↦ threeColorWitness17Color x y)
    (fun x y _ ↦ by simp only [threeColorWitness17Color, min_comm, max_comm])

/-- Definitional unfolding of `threeColorWitness17`. -/
theorem threeColorWitness17_def :
    threeColorWitness17 =
      EdgeLabeling.mk (fun x y _ ↦ threeColorWitness17Color x y)
        (fun x y _ ↦ by simp only [threeColorWitness17Color, min_comm, max_comm]) :=
  rfl

/-- Edge-color evaluation for `threeColorWitness17`. -/
@[simp]
theorem threeColorWitness17_get (x y : Fin 17) (h : x ≠ y) :
    threeColorWitness17.get x y h = threeColorWitness17Color x y :=
  rfl

private lemma witness17_component_le_24 (k : Fin 3) (S : Finset (Fin 17))
    (hcut : ∀ x ∈ S, ∀ y ∈ Sᶜ, x ≠ y → threeColorWitness17Color x y ≠ k)
    (hS : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ threeColorWitness17Color p.1 p.2 = k} ≤ 48)
    (hSc : #{p ∈ Sᶜ ×ˢ Sᶜ | p.1 ≠ p.2 ∧ threeColorWitness17Color p.1 p.2 = k} ≤ 48)
    (c : (threeColorWitness17.labelGraph k).ConnectedComponent) :
    c.toSimpleGraph.edgeSet.ncard ≤ 24 := by
  classical
  let H := threeColorWitness17.labelGraph k
  have hadj_iff : ∀ x y, H.Adj x y ↔ x ≠ y ∧ threeColorWitness17Color x y = k := fun x y ↦ by
    rw [TopEdgeLabeling.labelGraph_adj]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hcut' : ∀ x ∈ S, ∀ y ∉ S, ¬ H.Adj x y := fun x hx y hy hadj ↦
    hcut x hx y (Finset.mem_compl.mpr hy) hadj.ne ((hadj_iff x y).mp hadj).2
  have walk_stay : ∀ {P : Fin 17 → Prop}, (∀ a b, H.Adj a b → P a → P b) →
      ∀ {u w : Fin 17}, H.Walk u w → P u → P w := fun hstep _ _ q hu ↦ by
    induction q with
    | nil => exact hu
    | @cons a b _ hab _ ih => exact ih (hstep a b hab hu)
  have hsub : c.supp ⊆ (S : Set (Fin 17)) ∨ c.supp ⊆ ((Sᶜ : Finset (Fin 17)) : Set (Fin 17)) := by
    obtain ⟨v, hv⟩ := c.exists_rep; change H.connectedComponentMk v = c at hv
    have hv_supp : v ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff, hv]
    by_cases hvS : v ∈ S
    · exact Or.inl fun w hw ↦ let ⟨p⟩ := c.reachable_of_mem_supp hv_supp hw
        walk_stay (fun a b hab ha ↦ by by_contra hb; exact hcut' a ha b hb hab) p hvS
    · exact Or.inr fun w hw ↦ let ⟨p⟩ := c.reachable_of_mem_supp hv_supp hw
        Finset.mem_compl.mpr
          (walk_stay (fun a b hab ha hb ↦ hcut' b hb a ha hab.symm) p hvS)
  have hbound : ∀ T : Finset (Fin 17), c.supp ⊆ (T : Set (Fin 17)) →
      #{p ∈ T ×ˢ T | p.1 ≠ p.2 ∧ threeColorWitness17Color p.1 p.2 = k} ≤ 48 →
      c.toSimpleGraph.edgeSet.ncard ≤ 24 := fun T hsubT hT48 ↦ by
    let f : c.toSimpleGraph →g H.induce (T : Set (Fin 17)) :=
      { toFun := fun x ↦ ⟨x.1, hsubT x.2⟩, map_rel' := fun h ↦ h }
    have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun p ↦ p.1) h)
    have hle1 : c.toSimpleGraph.edgeSet.ncard ≤ (H.induce (T : Set (Fin 17))).edgeSet.ncard := by
      rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact f.map_adj he'
    have h2 : 2 * (H.induce (T : Set (Fin 17))).edgeSet.ncard =
        #{p ∈ T ×ˢ T | p.1 ≠ p.2 ∧ threeColorWitness17Color p.1 p.2 = k} := by
      rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, SimpleGraph.two_mul_card_edgeFinset]
      refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, (hadj_iff _ _).mp hp⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun p hp ↦ by
          obtain ⟨hpT, hpA⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpT
          exact ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hadj_iff _ _).mpr hpA⟩, rfl⟩)
    omega
  rcases hsub with h1 | h2 <;> [exact hbound S h1 hS; exact hbound Sᶜ h2 hSc]

/-- Every monochromatic connected component of `threeColorWitness17` has at most `24` edges. -/
theorem threeColorWitness17_maxCompEdges_le : maxCompEdges threeColorWitness17 ≤ 24 := by
  rw [maxCompEdges_le_iff]; intro k c; fin_cases k
  · exact witness17_component_le_24 0 (Finset.univ.filter fun x : Fin 17 ↦ x.1 < 9)
      (by decide) (by decide) (by decide) c
  · exact witness17_component_le_24 1
      (Finset.univ.filter fun x : Fin 17 ↦ x.1 < 5 ∨ (9 ≤ x.1 ∧ x.1 < 13))
      (by decide) (by decide) (by decide) c
  · exact witness17_component_le_24 2
      (Finset.univ.filter fun x : Fin 17 ↦ x.1 < 5 ∨ 13 ≤ x.1)
      (by decide) (by decide) (by decide) c

/-- Exact extremal value `maxMonoCompEdges 17 3 = 24`. -/
theorem maxMonoCompEdges_seventeen_three : maxMonoCompEdges 17 3 = 24 :=
  (maxMonoCompEdges_eq_iff (by omega : 1 ≤ 3)).mpr
    ⟨seventeen_lower_bound_aux, ⟨threeColorWitness17, threeColorWitness17_maxCompEdges_le⟩⟩

/-- Strict separation `Nat.ceil ((Nat.choose 17 2 : ℝ) / 6) < maxMonoCompEdges 17 3` (`23 < 24`). -/
theorem ceil_sixth_lt_maxMonoCompEdges_seventeen_three :
    Nat.ceil ((Nat.choose 17 2 : ℝ) / 6) < maxMonoCompEdges 17 3 := by
  rw [maxMonoCompEdges_seventeen_three, show Nat.choose 17 2 = 136 by decide]
  have hle : Nat.ceil (((136 : ℕ) : ℝ) / 6) ≤ 23 := by
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]; norm_num
  omega

end Papers.arxiv_2111_13342
