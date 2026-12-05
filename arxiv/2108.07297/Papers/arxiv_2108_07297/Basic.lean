module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "K_4-free graphs have
   sparse halves", arXiv:2108.07297, https://arxiv.org/abs/2108.07297, DOI:
   https://doi.org/10.1112/blms.12782. Original paper copyright (c) 2022 Christian Reiher,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RamseyTuran.SubsetEdges
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph

/-!
# Extremal Graphs for the Sparse Halves Conjecture: Basic Properties and Inequalities

This module introduces the extremal graph predicate `IsSparseHalvesExtremal` for the
sparse halves conjecture on `K₄`-free graphs and develops its core API, small-order impossibilities,
tripartite Turán witnesses, small-set induced edge lower bound, independence number upper bound,
analytic stability inequality, and two-independent-set cut upper bound:

1. **Extremal graph predicate and complete API**: `IsSparseHalvesExtremal` (`K₄`-free
   and every `⌊|V|/2⌋`-element subset induces at least `|V|² / 18` edges), characterizations
   (`isSparseHalvesExtremal_def`, `isSparseHalvesExtremal_iff`, `isSparseHalvesExtremal_iff_nat`),
   projections, isomorphism transport, global Turán upper and subset-averaging lower bounds
   (`(2 / 9) * |V|² ≤ e(G) ≤ |V|² / 3`), small-order impossibilities (`|V| ∉ {1, 2, 4}`, so every
   nonempty even-order extremal graph satisfies `6 ≤ |V|`), and tripartite Turán witnesses
   `turanGraph (6 * k) 3` together with non-vacuity and non-tautology witnesses.
2. **Small-set induced edge bound**: for an even-order extremal graph `G` and any subset `X` with
   `|V| / 3 ≤ |X| ≤ |V| / 2`, `((3 * |X| - |V|) * (6 * |X| - |V|)) / 18 ≤ e(X)`.
3. **Independence number bound**: every even-order extremal graph satisfies `3 * α(G) ≤ |V|`.
4. **Analytic stability inequality**: `sparseHalvesQuad ξ = (3 * ξ - 1) * (6 * ξ - 1)` satisfies
   `(ξ * (1 + 2 * γ) - 8 * γ²) / (1 - 2 * γ)³ ≤ sparseHalvesQuad ξ ^ 2 / ξ` on
   `ξ ∈ [1 / 3, 1 / 2]` and `γ ∈ [7 / 24, 1 / 3]`.
5. **Two disjoint independent sets cut bound**: for any two disjoint independent sets `A, B` in an
   even-order extremal graph `G`, `cut(A, B) ≤ e(G) - (2 / 9) * |V|²`.

## Main declarations

- **Predicate & API**: `IsSparseHalvesExtremal`,
  `isSparseHalvesExtremal_def`, `isSparseHalvesExtremal_iff`,
  `isSparseHalvesExtremal_iff_nat`,
  `IsSparseHalvesExtremal.cliqueFree`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_ge`,
  `IsSparseHalvesExtremal.card_edgeFinset_induce_ge_nat`,
  `isSparseHalvesExtremal_iff_of_iso`, `IsSparseHalvesExtremal.iso`,
  `IsSparseHalvesExtremal.card_edgeFinset_le_sq_div_three`,
  `IsSparseHalvesExtremal.card_edgeFinset_ge_two_ninths_sq`,
  `IsSparseHalvesExtremal.card_ne_one`,
  `IsSparseHalvesExtremal.card_ne_two`,
  `IsSparseHalvesExtremal.card_ne_four`,
  `IsSparseHalvesExtremal.six_le_card_of_even_pos`.
- **Witnesses**: `isSparseHalvesExtremal_turanGraph_six_mul`,
  `exists_nontrivial_isSparseHalvesExtremal`,
  `exists_nontrivial_not_isSparseHalvesExtremal`,
  `not_isSparseHalvesExtremal_turanGraph_three`.
- **Small-set & independence bounds**:
  `IsSparseHalvesExtremal.card_edgeFinset_induce_ge_small`,
  `IsSparseHalvesExtremal.card_le_div_three_of_isIndepSet`,
  `IsSparseHalvesExtremal.indepNum_le_card_div_three`,
  `IsSparseHalvesExtremal.indepNum_le_card_div_three_real`.
- **Analytic inequality**: `sparseHalvesQuad`, `sparseHalvesQuad_def`,
  `sparseHalvesQuad_apply`, `sparseHalvesQuad_sq_div_ge`.
- **Two-independent-set cut bound**:
  `IsSparseHalvesExtremal.cutEdgeCount_le_card_edgeFinset_sub`.

## Source correspondence

Corresponds to `arXiv:2108.07297v2`:
- Definition of an extremal graph (Section 1): `IsSparseHalvesExtremal`.
- Lemma 2.6: `IsSparseHalvesExtremal.card_edgeFinset_induce_ge_small`.
- Corollary 2.7: `IsSparseHalvesExtremal.indepNum_le_card_div_three`,
  `IsSparseHalvesExtremal.indepNum_le_card_div_three_real`.
- Fact 2.8: `sparseHalvesQuad`, `sparseHalvesQuad_sq_div_ge`.
- Lemma 3.1: `IsSparseHalvesExtremal.cutEdgeCount_le_card_edgeFinset_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph Finset

namespace Papers.arxiv_2108_07297

/-! ### 1. Extremal Graph Predicate and Core API -/

section ExtremalPredicate

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` is *sparse-halves extremal* if it is `K₄`-free and every vertex
subset of size `⌊|V| / 2⌋` induces at least `|V|² / 18` edges. -/
def IsSparseHalvesExtremal (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 4 ∧
    ∀ X : Finset V, X.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)

theorem isSparseHalvesExtremal_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSparseHalvesExtremal G ↔
      G.CliqueFree 4 ∧
        ∀ X : Finset V, X.card = Fintype.card V / 2 →
          (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem isSparseHalvesExtremal_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsSparseHalvesExtremal G ↔
      G.CliqueFree 4 ∧
        ∀ X : Finset V, X.card = Fintype.card V / 2 →
          (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ) :=
  Iff.rfl

/-- Natural-number characterization of `IsSparseHalvesExtremal`: a finite simple graph
is sparse-halves extremal iff it is `K₄`-free and every `⌊|V| / 2⌋`-element subset `X` satisfies
`|V|² ≤ 18 * e(X)`. -/
theorem isSparseHalvesExtremal_iff_nat {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsSparseHalvesExtremal G ↔
      G.CliqueFree 4 ∧
        ∀ X : Finset V, X.card = Fintype.card V / 2 →
          Fintype.card V ^ 2 ≤ 18 * (G.induce (X : Set V)).edgeFinset.card := by
  rw [isSparseHalvesExtremal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun X _ ↦ ?_
  constructor
  · intro h
    have h18 : (Fintype.card V : ℝ) ^ 2 ≤ 18 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
      linarith
    exact_mod_cast h18
  · intro h
    have h18 : (Fintype.card V : ℝ) ^ 2 ≤ 18 * ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast h
    linarith

/-- Every sparse-halves extremal graph is `K₄`-free. -/
theorem IsSparseHalvesExtremal.cliqueFree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) : G.CliqueFree 4 :=
  hG.1

/-- In a sparse-halves extremal graph `G`, every vertex subset `X` of size `⌊|V| / 2⌋` induces at
least `|V|² / 18` edges. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_induce_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) {X : Finset V} (hX : X.card = Fintype.card V / 2) :
    (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ) :=
  hG.2 X hX

/-- Natural-number form of `IsSparseHalvesExtremal.card_edgeFinset_induce_ge`: every
`⌊|V| / 2⌋`-element subset `X` satisfies `|V|² ≤ 18 * e(X)`. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_induce_ge_nat {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) {X : Finset V}
    (hX : X.card = Fintype.card V / 2) :
    Fintype.card V ^ 2 ≤ 18 * (G.induce (X : Set V)).edgeFinset.card :=
  (isSparseHalvesExtremal_iff_nat.mp hG).2 X hX

private lemma iso_induce_map_card_edgeFinset {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (X : Finset V) :
    (H.induce ((X.map e.toEquiv.toEmbedding : Finset W) : Set W)).edgeFinset.card =
      (G.induce (X : Set V)).edgeFinset.card := by
  let f : G.induce (X : Set V) ≃g
      H.induce ((X.map e.toEquiv.toEmbedding : Finset W) : Set W) :=
    { toFun := fun v ↦ ⟨e v.1, Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨v.1, Finset.mem_coe.mp v.2, rfl⟩)⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        obtain ⟨v, hvX, hv⟩ := Finset.mem_map.mp (Finset.mem_coe.mp w.2)
        have hveq : e.symm w.1 = v := by rw [← hv]; exact e.symm_apply_apply v
        exact hveq ▸ Finset.mem_coe.mpr hvX⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_rel_iff' := fun {u v} ↦ e.map_rel_iff }
  exact f.card_edgeFinset_eq.symm

/-- Graph isomorphisms preserve `IsSparseHalvesExtremal`. -/
theorem isSparseHalvesExtremal_iff_of_iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsSparseHalvesExtremal G ↔ IsSparseHalvesExtremal H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor
  · intro hG
    refine ⟨hG.cliqueFree.comap e.symm.isContained, fun Y hY ↦ ?_⟩
    let X : Finset V := Y.map e.symm.toEquiv.toEmbedding
    have hX : X.card = Fintype.card V / 2 := by
      rw [Finset.card_map, hY, hcard]
    have hbound := hG.card_edgeFinset_induce_ge hX
    have heq := iso_induce_map_card_edgeFinset e.symm Y
    dsimp only [X] at hbound
    rw [hcard, heq] at hbound
    exact hbound
  · intro hH
    refine ⟨hH.cliqueFree.comap e.isContained, fun X hX ↦ ?_⟩
    let Y : Finset W := X.map e.toEquiv.toEmbedding
    have hY : Y.card = Fintype.card W / 2 := by
      rw [Finset.card_map, hX, hcard]
    have hbound := hH.card_edgeFinset_induce_ge hY
    have heq := iso_induce_map_card_edgeFinset e X
    dsimp only [Y] at hbound
    rw [← hcard, heq] at hbound
    exact hbound

/-- Transport `IsSparseHalvesExtremal` forward along a graph isomorphism. -/
theorem IsSparseHalvesExtremal.iso {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : IsSparseHalvesExtremal G) (e : G ≃g H) : IsSparseHalvesExtremal H :=
  (isSparseHalvesExtremal_iff_of_iso e).mp hG

/-- Every sparse-halves extremal graph has at most `|V|² / 3` edges (by Turán's theorem for
`K₄`-free graphs). -/
theorem IsSparseHalvesExtremal.card_edgeFinset_le_sq_div_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 3 := by
  have h := hG.cliqueFree.card_edgeFinset_induce_le_sq_div_three_real Finset.univ
  rwa [G.card_edgeFinset_induce_univ, Finset.card_univ] at h

/-- Every even-order sparse-halves extremal graph has at least `(2 / 9) * |V|²` edges. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_ge_two_ninths_sq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) :
    (2 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨m, hm⟩ := heven
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0 : Fintype.card V = 0 := by omega
    rw [h0]
    norm_num
  · have hdiv : Fintype.card V / 2 = m := by omega
    have hV : (Fintype.card V : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast (by omega : Fintype.card V = 2 * m)
    refine G.real_mul_sq_le_card_edgeFinset_of_forall_card_eq (k := m) (by omega) (by omega)
      (by norm_num) ?_
    intro X hX
    have hge := hG.card_edgeFinset_induce_ge (hX.trans hdiv.symm)
    rw [hV] at hge
    linarith

/-- No sparse-halves extremal graph has `1` vertex. -/
theorem IsSparseHalvesExtremal.card_ne_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) : Fintype.card V ≠ 1 := by
  intro h1
  have h0 := hG.card_edgeFinset_induce_ge_nat (X := ∅) (by rw [h1]; simp)
  rw [h1, G.card_edgeFinset_induce_empty] at h0
  omega

/-- No sparse-halves extremal graph has `2` vertices. -/
theorem IsSparseHalvesExtremal.card_ne_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) : Fintype.card V ≠ 2 := by
  intro h2
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have h0 := hG.card_edgeFinset_induce_ge_nat (X := {v}) (by rw [h2]; simp)
  rw [h2, G.card_edgeFinset_induce_singleton] at h0
  omega

/-- No sparse-halves extremal graph has `4` vertices. -/
theorem IsSparseHalvesExtremal.card_ne_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) : Fintype.card V ≠ 4 := by
  classical
  intro h4
  have hpair_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hge := hG.card_edgeFinset_induce_ge_nat (X := {u, v})
      (by rw [Finset.card_pair huv, h4])
    rw [h4] at hge
    have hpos : 0 < (G.induce (({u, v} : Finset V) : Set V)).edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet, induce_adj] at he
    have ha := Finset.mem_coe.mp a.2
    have hb := Finset.mem_coe.mp b.2
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      first | exact (he.ne (ha.trans hb.symm)).elim | rwa [ha, hb] at he |
        exact (ha ▸ hb ▸ he).symm
  have hclique : G.IsNClique 4 Finset.univ := by
    refine ⟨?_, by rw [Finset.card_univ, h4]⟩
    intro u _ v _ huv
    exact hpair_adj u v huv
  exact hG.cliqueFree Finset.univ hclique

/-- Every nonempty even-order sparse-halves extremal graph has at least `6` vertices. -/
theorem IsSparseHalvesExtremal.six_le_card_of_even_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V) :
    6 ≤ Fintype.card V := by
  have h2 := hG.card_ne_two
  have h4 := hG.card_ne_four
  obtain ⟨m, hm⟩ := heven
  omega

end ExtremalPredicate

/-! ### 2. Tripartite Turán Witnesses, Non-Vacuity, and Non-Tautology -/

section Witnesses

private lemma card_filter_mod_three_le (k r : ℕ) (hr : r < 3) :
    ((Finset.univ : Finset (Fin (6 * k))).filter fun v ↦ v.1 % 3 = r).card ≤ 2 * k := by
  let f : Fin (2 * k) → Fin (6 * k) := fun i ↦ ⟨3 * i.1 + r, by omega⟩
  have hsub : ((Finset.univ : Finset (Fin (6 * k))).filter fun v ↦ v.1 % 3 = r) ⊆
      Finset.univ.image f := by
    intro v hv
    have hmod : v.1 % 3 = r := (Finset.mem_filter.mp hv).2
    refine Finset.mem_image.mpr ⟨⟨v.1 / 3, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp [f]
    omega
  calc ((Finset.univ : Finset (Fin (6 * k))).filter fun v ↦ v.1 % 3 = r).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_image_le
    _ = 2 * k := by rw [Finset.card_univ, Fintype.card_fin]

private lemma sum_sq_le_five_mul_sq_of_three_parts {k a b c : ℤ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) (hc : c ≤ 2 * k)
    (hsum : a + b + c = 3 * k) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 5 * k ^ 2 := by
  have hordered : ∀ x y z : ℤ, 0 ≤ z → z ≤ y → y ≤ x → x ≤ 2 * k → x + y + z = 3 * k →
      x ^ 2 + y ^ 2 + z ^ 2 ≤ 5 * k ^ 2 := by
    intro x y z hz0 hzy hyx hx hxyz
    have hid : 5 * k ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) =
        2 * ((2 * k - x) * (x - k) + z * (k - z) + (2 * k - x) * z) := by
      have hy : y = 3 * k - x - z := by linarith
      rw [hy]
      ring
    have hxk : k ≤ x := by linarith
    have hzk : z ≤ k := by linarith
    have hnonneg : 0 ≤ (2 * k - x) * (x - k) + z * (k - z) + (2 * k - x) * z := by
      nlinarith
    linarith
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · linarith [hordered c b a ha0 hab hbc hc (by linarith)]
    · rcases le_total a c with hac | hca
      · linarith [hordered b c a ha0 hac hcb hb (by linarith)]
      · linarith [hordered b a c hc0 hca hab hb (by linarith)]
  · rcases le_total a c with hac | hca
    · linarith [hordered c a b hb0 hba hac hc (by linarith)]
    · rcases le_total b c with hbc | hcb
      · linarith [hordered a c b hb0 hbc hca ha (by linarith)]
      · linarith [hordered a b c hc0 hcb hba ha (by linarith)]

/-- Every balanced tripartite Turán graph `turanGraph (6 * k) 3` is sparse-halves extremal. -/
theorem isSparseHalvesExtremal_turanGraph_six_mul (k : ℕ) :
    IsSparseHalvesExtremal (turanGraph (6 * k) 3) := by
  rw [isSparseHalvesExtremal_iff_nat]
  refine ⟨turanGraph_cliqueFree (by norm_num), fun X hX ↦ ?_⟩
  rw [Fintype.card_fin] at hX ⊢
  have hXcard : X.card = 3 * k := by omega
  let P (r : ℕ) : Finset (Fin (6 * k)) := X.filter fun v ↦ v.1 % 3 = r
  have hP_le : ∀ r < 3, (P r).card ≤ 2 * k := fun r hr ↦ by
    refine (Finset.card_le_card ?_).trans (card_filter_mod_three_le k r hr)
    exact Finset.filter_subset_filter _ (Finset.subset_univ X)
  have hdisj01 : Disjoint (P 0) (P 1) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    have h0 := (Finset.mem_filter.mp hv0).2
    have h1 := (Finset.mem_filter.mp hv1).2
    omega
  have hdisj012 : Disjoint (P 0 ∪ P 1) (P 2) := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    have h2 := (Finset.mem_filter.mp hv2).2
    rcases Finset.mem_union.mp hv01 with hv0 | hv1
    · have := (Finset.mem_filter.mp hv0).2; omega
    · have := (Finset.mem_filter.mp hv1).2; omega
  have hunion : P 0 ∪ P 1 ∪ P 2 = X := by
    ext v
    simp only [P, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv, fun hv ↦ ?_⟩
    have hmod : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨hv, h0⟩)
    · exact Or.inl (Or.inr ⟨hv, h1⟩)
    · exact Or.inr ⟨hv, h2⟩
  have hsum_card : (P 0).card + (P 1).card + (P 2).card = 3 * k := by
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
      hunion, hXcard]
  have hdeg : ∀ v ∈ X,
      (turanGraph (6 * k) 3).degreeIn X v + (P (v.1 % 3)).card = X.card := by
    intro v _
    rw [(turanGraph (6 * k) 3).degreeIn_def, (turanGraph (6 * k) 3).neighborFinsetIn_def]
    have hfilt : (X.filter ((turanGraph (6 * k) 3).Adj v)) =
        X.filter fun w ↦ ¬ w.1 % 3 = v.1 % 3 := by
      ext w
      simp only [Finset.mem_filter, turanGraph_adj]
      exact and_congr_right fun _ ↦ ne_comm
    have hadd := Finset.card_filter_add_card_filter_not (s := X)
      (p := fun w : Fin (6 * k) ↦ w.1 % 3 = v.1 % 3)
    rw [hfilt]
    dsimp only [P]
    omega
  have hhand := (turanGraph (6 * k) 3).sum_degreeIn_eq_two_mul_card_edgeFinset_induce X
  have hsum_P : ∑ v ∈ X, (P (v.1 % 3)).card =
      (P 0).card ^ 2 + (P 1).card ^ 2 + (P 2).card ^ 2 := by
    have hsplit : ∑ v ∈ X, (P (v.1 % 3)).card =
        (∑ v ∈ P 0, (P (v.1 % 3)).card) + (∑ v ∈ P 1, (P (v.1 % 3)).card) +
          ∑ v ∈ P 2, (P (v.1 % 3)).card := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    rw [hsplit]
    have hterm : ∀ r : ℕ, ∑ v ∈ P r, (P (v.1 % 3)).card = (P r).card ^ 2 := fun r ↦ by
      have hcongr : ∑ v ∈ P r, (P (v.1 % 3)).card = ∑ _v ∈ P r, (P r).card :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
      rw [hcongr, Finset.sum_const, smul_eq_mul, sq]
    rw [hterm 0, hterm 1, hterm 2]
  have htot : 2 * ((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card +
      ((P 0).card ^ 2 + (P 1).card ^ 2 + (P 2).card ^ 2) = X.card ^ 2 := by
    rw [← hhand, ← hsum_P, ← Finset.sum_add_distrib]
    trans ∑ _v ∈ X, X.card
    · exact Finset.sum_congr rfl hdeg
    · rw [Finset.sum_const, smul_eq_mul, sq]
  have hsq : ((P 0).card : ℤ) ^ 2 + ((P 1).card : ℤ) ^ 2 + ((P 2).card : ℤ) ^ 2 ≤
      5 * (k : ℤ) ^ 2 :=
    sum_sq_le_five_mul_sq_of_three_parts (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast hP_le 0 (by norm_num))
      (by exact_mod_cast hP_le 1 (by norm_num)) (by exact_mod_cast hP_le 2 (by norm_num))
      (by exact_mod_cast hsum_card)
  have htot_int : 2 * ((((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card :
      ℕ) : ℤ) + (((P 0).card : ℤ) ^ 2 + ((P 1).card : ℤ) ^ 2 + ((P 2).card : ℤ) ^ 2) =
      (3 * (k : ℤ)) ^ 2 := by
    have hcast : ((2 * ((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card +
        ((P 0).card ^ 2 + (P 1).card ^ 2 + (P 2).card ^ 2) : ℕ) : ℤ) =
        ((X.card ^ 2 : ℕ) : ℤ) := congrArg Nat.cast htot
    rw [hXcard] at hcast
    push_cast at hcast
    linarith
  have hedge_int : 2 * (k : ℤ) ^ 2 ≤
      (((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card : ℤ) := by
    linarith
  have hedge_nat : 2 * k ^ 2 ≤
      ((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card := by
    exact_mod_cast hedge_int
  nlinarith

/-- Non-vacuity witness: there exists a sparse-halves extremal graph on the nontrivial type
`Fin 6` (namely `turanGraph 6 3`). -/
theorem exists_nontrivial_isSparseHalvesExtremal :
    ∃ G : SimpleGraph (Fin 6), ∃ (_ : DecidableRel G.Adj), IsSparseHalvesExtremal G :=
  ⟨turanGraph 6 3, inferInstance, isSparseHalvesExtremal_turanGraph_six_mul 1⟩

/-- Non-tautology witness: there exists a non-extremal graph on the nontrivial type `Fin 6`
(namely the empty graph `⊥`). -/
theorem exists_nontrivial_not_isSparseHalvesExtremal :
    ∃ G : SimpleGraph (Fin 6), ∃ (_ : DecidableRel G.Adj), ¬ IsSparseHalvesExtremal G := by
  refine ⟨⊥, inferInstance, fun hG ↦ ?_⟩
  have hge := hG.card_edgeFinset_induce_ge_nat (X := {0, 1, 2}) (by decide)
  have h0 : ((⊥ : SimpleGraph (Fin 6)).induce
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))).edgeFinset.card = 0 := by decide
  rw [Fintype.card_fin, h0] at hge
  omega

/-- Non-tautology witness: the triangle `turanGraph 3 3` is `K₄`-free yet fails to be
sparse-halves extremal. -/
theorem not_isSparseHalvesExtremal_turanGraph_three :
    ¬ IsSparseHalvesExtremal (turanGraph 3 3) := by
  intro hG
  have hge := hG.card_edgeFinset_induce_ge_nat (X := {0}) (by decide)
  rw [Fintype.card_fin, (turanGraph 3 3).card_edgeFinset_induce_singleton] at hge
  omega

end Witnesses

/-! ### 3. Small-Set Edge Bound and Independence Number Upper Bound -/

section SmallSetAndIndepNum

variable {V : Type*} [Fintype V]

/-- **Small-set induced edge bound.** Let `G` be an even-order sparse-halves extremal graph and let
`X` be a vertex subset with `|V| / 3 ≤ |X| ≤ |V| / 2`. Then `X` induces at least
`((3 * |X| - |V|) * (6 * |X| - |V|)) / 18` edges. -/
theorem IsSparseHalvesExtremal.card_edgeFinset_induce_ge_small {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (X : Finset V) (hlo : (Fintype.card V : ℝ) / 3 ≤ X.card)
    (hhi : (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2) :
    ((3 * (X.card : ℝ) - (Fintype.card V : ℝ)) *
        (6 * (X.card : ℝ) - (Fintype.card V : ℝ))) / 18 ≤
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have hm_eq : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  have hX_le_m : X.card ≤ m := by
    have : (X.card : ℝ) ≤ (m : ℝ) := by
      have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
      linarith
    exact_mod_cast this
  have h3X_ge_n : n ≤ 3 * X.card := by
    have : (n : ℝ) ≤ 3 * (X.card : ℝ) := by linarith
    exact_mod_cast this
  set t : ℕ := m - X.card
  have ht_real : (t : ℝ) = (n : ℝ) / 2 - (X.card : ℝ) := by
    have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    have ht_nat : (t : ℝ) = (m : ℝ) - (X.card : ℝ) := Nat.cast_sub hX_le_m
    linarith
  have hquad_id : ((3 * (X.card : ℝ) - (n : ℝ)) * (6 * (X.card : ℝ) - (n : ℝ))) / 18 =
      (n : ℝ) ^ 2 / 18 - (t : ℝ) * (X.card : ℝ) := by
    rw [ht_real]; ring
  rw [hquad_id]
  let Low : Finset V := (Finset.univ \ X).filter fun a ↦ 3 * G.degreeIn X a ≤ 2 * X.card
  let High : Finset V := (Finset.univ \ X).filter fun b ↦ ¬ 3 * G.degreeIn X b ≤ 2 * X.card
  by_cases hLow : t ≤ Low.card
  · obtain ⟨A, hALow, hAcard⟩ := Finset.exists_subset_card_eq hLow
    have hA_disj : Disjoint A X := by
      rw [Finset.disjoint_left]
      intro a ha
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hALow ha)).1).2
    have hAX_card : (A ∪ X).card = n / 2 := by
      rw [Finset.card_union_of_disjoint hA_disj, hAcard, hdiv]
      omega
    have hAX_ge : (n : ℝ) ^ 2 / 18 ≤
        ((G.induce ((A ∪ X : Finset V) : Set V)).edgeFinset.card : ℝ) :=
      hG.card_edgeFinset_induce_ge hAX_card
    have hsplit : ((G.induce ((A ∪ X : Finset V) : Set V)).edgeFinset.card : ℝ) =
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount A X : ℝ) +
          ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast G.card_edgeFinset_induce_union hA_disj
    have hA_tur : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤ (A.card : ℝ) ^ 2 / 3 :=
      hG.cliqueFree.card_edgeFinset_induce_le_sq_div_three_real A
    have hA_le_X : (A.card : ℝ) ≤ (X.card : ℝ) := by
      rw [hAcard]
      exact_mod_cast (show t ≤ X.card by omega)
    have hA_mul : (A.card : ℝ) ^ 2 / 3 ≤ (A.card : ℝ) * (X.card : ℝ) / 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
    have hcut_nat : 3 * G.cutEdgeCount A X ≤ 2 * A.card * X.card := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_left A X, Finset.mul_sum]
      calc ∑ a ∈ A, 3 * G.degreeIn X a
          ≤ ∑ _a ∈ A, 2 * X.card := Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp (hALow ha)).2
        _ = A.card * (2 * X.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * A.card * X.card := by ring
    have hcut_real : (G.cutEdgeCount A X : ℝ) ≤ 2 * (A.card : ℝ) * (X.card : ℝ) / 3 := by
      have : 3 * (G.cutEdgeCount A X : ℝ) ≤ 2 * (A.card : ℝ) * (X.card : ℝ) := by
        exact_mod_cast hcut_nat
      linarith
    have hA_eq_t : (A.card : ℝ) = (t : ℝ) := by exact_mod_cast hAcard
    rw [hA_eq_t] at hA_tur hA_mul hcut_real
    linarith
  · push Not at hLow
    have hLowHigh : Low.card + High.card = n - X.card := by
      have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ \ X)
        (p := fun a ↦ 3 * G.degreeIn X a ≤ 2 * X.card)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ] at hcard
      exact hcard
    have hm_le_High : m ≤ High.card := by omega
    obtain ⟨B, hBHigh, hBcard⟩ := Finset.exists_subset_card_eq hm_le_High
    have hB_disj : Disjoint B X := by
      rw [Finset.disjoint_left]
      intro b hb
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBHigh hb)).1).2
    have hB_tri_free : (G.induce (B : Set V)).CliqueFree 3 := by
      intro s hs
      obtain ⟨b₁, b₂, b₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
      have hdeg_gt : ∀ b ∈ B, 2 * X.card < 3 * G.degreeIn X b := fun b hb ↦ by
        have hnot := (Finset.mem_filter.mp (hBHigh hb)).2
        omega
      have hd1 := hdeg_gt b₁.1 (Finset.mem_coe.mp b₁.2)
      have hd2 := hdeg_gt b₂.1 (Finset.mem_coe.mp b₂.2)
      have hd3 := hdeg_gt b₃.1 (Finset.mem_coe.mp b₃.2)
      have hsum_gt : 2 * X.card <
          ∑ x ∈ X, ((if G.Adj b₁.1 x then 1 else 0) + (if G.Adj b₂.1 x then 1 else 0) +
            (if G.Adj b₃.1 x then 1 else 0)) := by
        have hdeg_sum : ∀ b : V, G.degreeIn X b = ∑ x ∈ X, if G.Adj b x then 1 else 0 := fun b ↦ by
          rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hdeg_sum, ← hdeg_sum, ← hdeg_sum]
        omega
      have hex : ∃ x ∈ X, 3 ≤ (if G.Adj b₁.1 x then 1 else 0) + (if G.Adj b₂.1 x then 1 else 0) +
          (if G.Adj b₃.1 x then 1 else 0) := by
        by_contra hall
        push Not at hall
        have hle : ∑ x ∈ X, ((if G.Adj b₁.1 x then 1 else 0) + (if G.Adj b₂.1 x then 1 else 0) +
            (if G.Adj b₃.1 x then 1 else 0)) ≤ ∑ _x ∈ X, 2 :=
          Finset.sum_le_sum fun x hx ↦ by have := hall x hx; omega
        rw [Finset.sum_const, smul_eq_mul] at hle
        omega
      obtain ⟨x, hxX, hx3⟩ := hex
      have hxb1 : G.Adj b₁.1 x := by
        by_contra h; simp only [h, ↓reduceIte, zero_add] at hx3; split_ifs at hx3 <;> omega
      have hxb2 : G.Adj b₂.1 x := by
        by_contra h; simp only [h, ↓reduceIte, add_zero] at hx3; split_ifs at hx3 <;> omega
      have hxb3 : G.Adj b₃.1 x := by
        by_contra h; simp only [h, ↓reduceIte, add_zero, hxb1, hxb2] at hx3; omega
      have hcl := hs.isClique
      rw [hs_eq] at hcl
      have ha12 : G.Adj b₁.1 b₂.1 := hcl (by simp) (by simp) h12
      have ha13 : G.Adj b₁.1 b₃.1 := hcl (by simp) (by simp) h13
      have ha23 : G.Adj b₂.1 b₃.1 := hcl (by simp) (by simp) h23
      have hx_not_B : x ∉ B := Finset.disjoint_right.mp hB_disj hxX
      have hne1x : b₁.1 ≠ x := fun h ↦ hx_not_B (h ▸ Finset.mem_coe.mp b₁.2)
      have hne2x : b₂.1 ≠ x := fun h ↦ hx_not_B (h ▸ Finset.mem_coe.mp b₂.2)
      have hne3x : b₃.1 ≠ x := fun h ↦ hx_not_B (h ▸ Finset.mem_coe.mp b₃.2)
      let K : Finset V := {b₁.1, b₂.1, b₃.1, x}
      have hK_card : K.card = 4 := by
        simp [K, Subtype.coe_ne_coe.mpr h12, Subtype.coe_ne_coe.mpr h13,
          Subtype.coe_ne_coe.mpr h23, hne1x, hne2x, hne3x]
      have hK_cl : G.IsClique (K : Set V) := by
        intro u hu v hv huv
        simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact (huv rfl).elim | exact ha12 | exact ha12.symm | exact ha13 |
            exact ha13.symm | exact ha23 | exact ha23.symm | exact hxb1 | exact hxb1.symm |
            exact hxb2 | exact hxb2.symm | exact hxb3 | exact hxb3.symm
      exact hG.cliqueFree K ⟨hK_cl, hK_card⟩
    have hm_pos : 0 < m := by omega
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨bstar, hbstarB, hbstar_max⟩ := B.exists_max_image (G.degreeIn B) hB_ne
    have hB_edges_nat : n ^ 2 ≤ 18 * (G.induce (B : Set V)).edgeFinset.card :=
      hG.card_edgeFinset_induce_ge_nat (X := B) (hBcard.trans hdiv.symm)
    have hhand := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce B
    have hsum_le : ∑ b ∈ B, G.degreeIn B b ≤ m * G.degreeIn B bstar := by
      calc ∑ b ∈ B, G.degreeIn B b
          ≤ ∑ _b ∈ B, G.degreeIn B bstar := Finset.sum_le_sum hbstar_max
        _ = B.card * G.degreeIn B bstar := by rw [Finset.sum_const, smul_eq_mul]
        _ = m * G.degreeIn B bstar := by rw [hBcard]
    have hdeg_ge : 9 * G.degreeIn B bstar ≥ 2 * n := by
      have hn2 : n ^ 2 = 2 * n * m := by rw [hm_eq]; ring
      have h9 : 9 * (m * G.degreeIn B bstar) ≥ 2 * n * m := by
        have h3 := Nat.mul_le_mul_left 18 hsum_le
        omega
      exact Nat.le_of_mul_le_mul_left (by linarith : m * (2 * n) ≤ m * (9 * G.degreeIn B bstar))
        hm_pos
    have ht_le_deg : t ≤ (G.neighborFinsetIn B bstar).card := by
      rw [← G.degreeIn_def B bstar]; omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq ht_le_deg
    have hWB : W ⊆ B := hWsub.trans (G.neighborFinsetIn_subset B bstar)
    have hW_disj : Disjoint W X := hB_disj.mono_left hWB
    have hW_indep : G.IsIndepSet (W : Set V) := by
      intro u hu v hv huv hadj
      have huN := G.mem_neighborFinsetIn.mp (hWsub (Finset.mem_coe.mp hu))
      have hvN := G.mem_neighborFinsetIn.mp (hWsub (Finset.mem_coe.mp hv))
      let u' : (B : Set V) := ⟨u, Finset.mem_coe.mpr huN.1⟩
      let v' : (B : Set V) := ⟨v, Finset.mem_coe.mpr hvN.1⟩
      let b' : (B : Set V) := ⟨bstar, Finset.mem_coe.mpr hbstarB⟩
      have hub : u' ≠ b' := fun h ↦ huN.2.ne (congrArg Subtype.val h).symm
      have hvb : v' ≠ b' := fun h ↦ hvN.2.ne (congrArg Subtype.val h).symm
      have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
      let T : Finset (B : Set V) := {b', u', v'}
      have hTcard : T.card = 3 := by simp [T, hub.symm, hvb.symm, huv']
      have hTcl : (G.induce (B : Set V)).IsClique (T : Set (B : Set V)) := by
        intro p hp q hq hpq
        simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first | exact (hpq rfl).elim | exact huN.2 | exact huN.2.symm | exact hvN.2 |
            exact hvN.2.symm | exact hadj | exact hadj.symm
      exact hB_tri_free T ⟨hTcl, hTcard⟩
    have hWX_card : (W ∪ X).card = n / 2 := by
      rw [Finset.card_union_of_disjoint hW_disj, hWcard, hdiv]
      omega
    have hWX_ge : (n : ℝ) ^ 2 / 18 ≤
        ((G.induce ((W ∪ X : Finset V) : Set V)).edgeFinset.card : ℝ) :=
      hG.card_edgeFinset_induce_ge hWX_card
    have hsplit : ((G.induce ((W ∪ X : Finset V) : Set V)).edgeFinset.card : ℝ) =
        (G.cutEdgeCount W X : ℝ) + ((G.induce (X : Set V)).edgeFinset.card : ℝ) := by
      have h := G.card_edgeFinset_induce_union hW_disj
      rw [G.card_edgeFinset_induce_eq_zero_of_isIndepSet hW_indep, zero_add] at h
      exact_mod_cast h
    have hcut_le : (G.cutEdgeCount W X : ℝ) ≤ (W.card : ℝ) * (X.card : ℝ) := by
      have hnat : G.cutEdgeCount W X ≤ W.card * X.card := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left W X]
        calc ∑ w ∈ W, G.degreeIn X w
            ≤ ∑ _w ∈ W, X.card := Finset.sum_le_sum fun w _ ↦ G.degreeIn_le_card X w
          _ = W.card * X.card := by rw [Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    have hW_eq_t : (W.card : ℝ) = (t : ℝ) := by exact_mod_cast hWcard
    rw [hW_eq_t] at hcut_le
    linarith

/-- Every independent finset `I` in an even-order sparse-halves extremal graph `G` satisfies
`3 * |I| ≤ |V|`. -/
theorem IsSparseHalvesExtremal.card_le_div_three_of_isIndepSet {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : 3 * I.card ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have hn_pos : 0 < n := by
    have : 0 < I.card := by omega
    exact lt_of_lt_of_le this (Finset.card_le_univ I)
  have h6 : 6 ≤ n := hG.six_le_card_of_even_pos ⟨m, hm⟩ hn_pos
  have hk_le_I : min I.card m ≤ I.card := Nat.min_le_left _ _
  obtain ⟨X, hXI, hXcard⟩ := Finset.exists_subset_card_eq hk_le_I
  have hX_indep : G.IsIndepSet (X : Set V) := hI.mono (Finset.coe_subset.mpr hXI)
  have hX_zero : (G.induce (X : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hX_indep
  have h3X_gt : n < 3 * X.card := by
    rw [hXcard]
    rcases le_total I.card m with h | h
    · rw [Nat.min_eq_left h]; exact hlt
    · rw [Nat.min_eq_right h]; omega
  have hX_le_m : X.card ≤ m := hXcard ▸ Nat.min_le_right _ _
  have hlo : (n : ℝ) / 3 ≤ (X.card : ℝ) := by
    have : (n : ℝ) < 3 * (X.card : ℝ) := by exact_mod_cast h3X_gt
    linarith
  have hhi : (X.card : ℝ) ≤ (n : ℝ) / 2 := by
    have h1 : (X.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hX_le_m
    have h2 : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
    linarith
  have hge := hG.card_edgeFinset_induce_ge_small ⟨m, hm⟩ X hlo hhi
  rw [hX_zero, Nat.cast_zero] at hge
  have hpos1 : (0 : ℝ) < 3 * (X.card : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < 3 * (X.card : ℝ) := by exact_mod_cast h3X_gt
    linarith
  have hpos2 : (0 : ℝ) < 6 * (X.card : ℝ) - (n : ℝ) := by
    have : (0 : ℝ) < (X.card : ℝ) := by
      have : 0 < X.card := by omega
      exact_mod_cast this
    linarith
  have hprod_pos : (0 : ℝ) < (3 * (X.card : ℝ) - (n : ℝ)) * (6 * (X.card : ℝ) - (n : ℝ)) / 18 :=
    div_pos (mul_pos hpos1 hpos2) (by norm_num)
  linarith

/-- **Independence number bound (natural-number form).** Every even-order sparse-halves extremal
graph satisfies `3 * α(G) ≤ |V|`. -/
theorem IsSparseHalvesExtremal.indepNum_le_card_div_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) :
    3 * G.indepNum ≤ Fintype.card V := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact hG.card_le_div_three_of_isIndepSet heven hI.isIndepSet

/-- **Independence number bound (real form).** Every even-order sparse-halves extremal graph
satisfies `α(G) ≤ |V| / 3`. -/
theorem IsSparseHalvesExtremal.indepNum_le_card_div_three_real {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) / 3 := by
  have h : 3 * (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hG.indepNum_le_card_div_three heven
  linarith

end SmallSetAndIndepNum

/-! ### 4. Analytic Stability Inequality -/

section AnalyticInequality

/-- The quadratic polynomial `ξ ↦ (3 * ξ - 1) * (6 * ξ - 1)` governing the small-set induced edge
lower bound in the stability analysis of sparse-halves extremal graphs. -/
def sparseHalvesQuad (ξ : ℝ) : ℝ :=
  (3 * ξ - 1) * (6 * ξ - 1)

theorem sparseHalvesQuad_def (ξ : ℝ) : sparseHalvesQuad ξ = (3 * ξ - 1) * (6 * ξ - 1) := rfl

@[simp, grind =]
theorem sparseHalvesQuad_apply (ξ : ℝ) : sparseHalvesQuad ξ = (3 * ξ - 1) * (6 * ξ - 1) := rfl

/-- **Analytic stability inequality.** For every `ξ ∈ [1 / 3, 1 / 2]` and `γ ∈ [7 / 24, 1 / 3]`,
`(ξ * (1 + 2 * γ) - 8 * γ²) / (1 - 2 * γ)³ ≤ sparseHalvesQuad ξ ^ 2 / ξ`. -/
theorem sparseHalvesQuad_sq_div_ge {ξ γ : ℝ} (hξ : ξ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2))
    (hγ : γ ∈ Set.Icc (7 / 24 : ℝ) (1 / 3)) :
    (ξ * (1 + 2 * γ) - 8 * γ ^ 2) / (1 - 2 * γ) ^ 3 ≤ sparseHalvesQuad ξ ^ 2 / ξ := by
  obtain ⟨hξ_lo, hξ_hi⟩ := hξ
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ
  have hξ_pos : 0 < ξ := by linarith
  have hden_pos : 0 < (1 - 2 * γ) ^ 3 := pow_pos (by linarith) 3
  -- Step 1: monotonicity in `γ`, i.e., `F(γ, ξ) ≤ F(7 / 24, ξ)`.
  have hmono : (ξ * (1 + 2 * γ) - 8 * γ ^ 2) / (1 - 2 * γ) ^ 3 ≤
      (ξ * (1 + 2 * (7 / 24 : ℝ)) - 8 * (7 / 24 : ℝ) ^ 2) / (1 - 2 * (7 / 24 : ℝ)) ^ 3 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < (1 - 2 * (7 / 24 : ℝ)) ^ 3)]
    set t : ℝ := γ - 7 / 24 with ht_def
    set u : ℝ := 1 / 2 - ξ with hu_def
    have ht0 : 0 ≤ t := by linarith [ht_def]
    have ht_hi : t ≤ 1 / 24 := by linarith [ht_def]
    have hu0 : 0 ≤ u := by linarith [hu_def]
    have hident :
        5184 * ((ξ * (1 + 2 * (7 / 24 : ℝ)) - 8 * (7 / 24 : ℝ) ^ 2) * (1 - 2 * γ) ^ 3 -
          (ξ * (1 + 2 * γ) - 8 * γ ^ 2) * (1 - 2 * (7 / 24 : ℝ)) ^ 3) =
        t * ((775 + t * (5880 - 4608 * t)) + u * (9300 - 41040 * t + 65664 * t ^ 2)) := by
      have hγ_eq : γ = 7 / 24 + t := by linarith [ht_def]
      have hξ_eq : ξ = 1 / 2 - u := by linarith [hu_def]
      rw [hγ_eq, hξ_eq]
      ring
    have hp1 : 0 ≤ 775 + t * (5880 - 4608 * t) := by nlinarith
    have hp2 : 0 ≤ 9300 - 41040 * t + 65664 * t ^ 2 := by nlinarith
    have hprod : 0 ≤ t * ((775 + t * (5880 - 4608 * t)) +
        u * (9300 - 41040 * t + 65664 * t ^ 2)) :=
      mul_nonneg ht0 (add_nonneg hp1 (mul_nonneg hu0 hp2))
    linarith
  -- Step 2: evaluate at `γ = 7 / 24` and compare with `sparseHalvesQuad ξ ^ 2 / ξ`.
  have hF7 : (ξ * (1 + 2 * (7 / 24 : ℝ)) - 8 * (7 / 24 : ℝ) ^ 2) /
      (1 - 2 * (7 / 24 : ℝ)) ^ 3 = (24 / 25 : ℝ) * ((114 * ξ - 49) / 5) := by
    ring
  have hquad_nonneg : 0 ≤ sparseHalvesQuad ξ ^ 2 / ξ := div_nonneg (sq_nonneg _) hξ_pos.le
  by_cases hsign : 114 * ξ - 49 ≤ 0
  · have hle0 : (ξ * (1 + 2 * (7 / 24 : ℝ)) - 8 * (7 / 24 : ℝ) ^ 2) /
        (1 - 2 * (7 / 24 : ℝ)) ^ 3 ≤ 0 := by
      rw [hF7]; linarith
    exact (hmono.trans hle0).trans hquad_nonneg
  · push Not at hsign
    have h25 : (ξ * (1 + 2 * (7 / 24 : ℝ)) - 8 * (7 / 24 : ℝ) ^ 2) /
        (1 - 2 * (7 / 24 : ℝ)) ^ 3 ≤ (114 * ξ - 49) / 5 := by
      rw [hF7]; linarith
    have hamgm : 4 * (sparseHalvesQuad ξ - ξ) ≤ sparseHalvesQuad ξ ^ 2 / ξ := by
      rw [le_div_iff₀ hξ_pos]
      nlinarith [sq_nonneg (sparseHalvesQuad ξ - 2 * ξ)]
    have hpoly : 100 * (sparseHalvesQuad ξ - ξ) =
        2 * (30 * ξ - 13) ^ 2 + (7 - 10 * ξ) + 5 * (114 * ξ - 49) := by
      rw [sparseHalvesQuad_apply]; ring
    have hstep : (114 * ξ - 49) / 5 ≤ 4 * (sparseHalvesQuad ξ - ξ) := by
      nlinarith [sq_nonneg (30 * ξ - 13)]
    exact hmono.trans (h25.trans (hstep.trans hamgm))

end AnalyticInequality

/-! ### 5. Two Disjoint Independent Sets Cut Bound -/

section TwoIndependentSets

variable {V : Type*} [Fintype V]

/-- **Two disjoint independent sets cut bound.** In any even-order sparse-halves extremal graph `G`,
every pair of disjoint independent vertex finsets `A` and `B` satisfies
`G.cutEdgeCount A B ≤ G.edgeFinset.card - (2 / 9) * |V|²`. -/
theorem IsSparseHalvesExtremal.cutEdgeCount_le_card_edgeFinset_sub {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {A B : Finset V} (hAB : Disjoint A B) (hA : G.IsIndepSet (A : Set V))
    (hB : G.IsIndepSet (B : Set V)) :
    (G.cutEdgeCount A B : ℝ) ≤
      (G.edgeFinset.card : ℝ) - (2 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hA0 : A = ∅ := Finset.eq_empty_of_isEmpty A
    rw [hA0, G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_empty, Nat.cast_zero, hn0]
    norm_num
  · obtain ⟨m, hm⟩ := heven
    have h6 : 6 ≤ n := hG.six_le_card_of_even_pos ⟨m, hm⟩ hn_pos
    have hm_eq : n = 2 * m := by omega
    have hdiv : n / 2 = m := by omega
    have h3A : 3 * A.card ≤ n := hG.card_le_div_three_of_isIndepSet ⟨m, hm⟩ hA
    have h3B : 3 * B.card ≤ n := hG.card_le_div_three_of_isIndepSet ⟨m, hm⟩ hB
    let C : Finset V := Finset.univ \ (A ∪ B)
    have hAB_sub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
    have hC_card : C.card = n - A.card - B.card := by
      have h1 : C.card = n - (A ∪ B).card := by
        rw [Finset.card_sdiff_of_subset hAB_sub, Finset.card_univ]
      rw [h1, Finset.card_union_of_disjoint hAB]
      omega
    have hC_disj_AB : Disjoint C (A ∪ B) := disjoint_sdiff_self_left
    have hA_disj_C : Disjoint A C := (hC_disj_AB.mono_right Finset.subset_union_left).symm
    have hB_disj_C : Disjoint B C := (hC_disj_AB.mono_right Finset.subset_union_right).symm
    have hC_pos_nat : 2 ≤ C.card := by omega
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hC_real : (C.card : ℝ) = (n : ℝ) - (A.card : ℝ) - (B.card : ℝ) := by
      have hle : A.card + B.card ≤ n := by omega
      have h1 : (C.card : ℝ) = (n : ℝ) - ((A.card + B.card : ℕ) : ℝ) := by
        rw [show C.card = n - (A.card + B.card) by omega]
        exact Nat.cast_sub hle
      push_cast at h1
      linarith
    have hpart_bound : ∀ S : Finset V, Disjoint S C → G.IsIndepSet (S : Set V) →
        3 * S.card ≤ n → m - S.card ≤ C.card →
        (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * ((n : ℝ) - 2 * (S.card : ℝ))) ≤
          (G.cutEdgeCount S C : ℝ) +
            (((n : ℝ) / 2 - (S.card : ℝ)) / (C.card : ℝ)) *
              ((G.induce (C : Set V)).edgeFinset.card : ℝ) := by
      intro S hSC hS_indep h3S hk_le_C
      set k : ℕ := m - S.card
      have hk_ge1 : 1 ≤ k := by omega
      have hk_real : (k : ℝ) = (n : ℝ) / 2 - (S.card : ℝ) := by
        have h1 : (k : ℝ) = (m : ℝ) - (S.card : ℝ) := Nat.cast_sub (by omega)
        have h2 : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS0 : (G.induce (S : Set V)).edgeFinset.card = 0 :=
        G.card_edgeFinset_induce_eq_zero_of_isIndepSet hS_indep
      have havg : (n : ℝ) ^ 2 / 18 ≤
          ((k : ℝ) / (C.card : ℝ)) * (G.cutEdgeCount S C : ℝ) +
            ((k : ℝ) / (C.card : ℝ)) ^ 2 * ((G.induce (C : Set V)).edgeFinset.card : ℝ) := by
        rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
        · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hSC
            (by omega) (q := (n : ℝ) ^ 2 / 18) fun Z hZ ↦ by
              obtain ⟨hZC, hZcard⟩ := Finset.mem_powersetCard.mp hZ
              have hSZ : (S ∪ Z).card = n / 2 := by
                rw [Finset.card_union_of_disjoint (hSC.mono_right hZC), hZcard, hdiv]
                omega
              exact hG.card_edgeFinset_induce_ge hSZ
          rw [hS0, Nat.cast_zero, zero_add] at h1
          have hk_eq1 : (k : ℝ) = 1 := by exact_mod_cast hk1.symm
          have heC_nonneg : (0 : ℝ) ≤ ((G.induce (C : Set V)).edgeFinset.card : ℝ) :=
            Nat.cast_nonneg _
          have hsq_nonneg : (0 : ℝ) ≤ ((k : ℝ) / (C.card : ℝ)) ^ 2 *
              ((G.induce (C : Set V)).edgeFinset.card : ℝ) :=
            mul_nonneg (sq_nonneg _) heC_nonneg
          rw [hk_eq1, one_div] at hsq_nonneg ⊢
          have : (G.cutEdgeCount S C : ℝ) / (C.card : ℝ) =
              (C.card : ℝ)⁻¹ * (G.cutEdgeCount S C : ℝ) := by ring
          linarith
        · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hSC
            hk2 hk_le_C (q := (n : ℝ) ^ 2 / 18) fun Z hZ ↦ by
              obtain ⟨hZC, hZcard⟩ := Finset.mem_powersetCard.mp hZ
              have hSZ : (S ∪ Z).card = n / 2 := by
                rw [Finset.card_union_of_disjoint (hSC.mono_right hZC), hZcard, hdiv]
                omega
              exact hG.card_edgeFinset_induce_ge hSZ
          rw [hS0, Nat.cast_zero, zero_add] at h2
          have hC1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_pos_nat
            linarith
          have hfrac_le : (k : ℝ) * ((k : ℝ) - 1) / ((C.card : ℝ) * ((C.card : ℝ) - 1)) ≤
              ((k : ℝ) / (C.card : ℝ)) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ (mul_pos hC_pos hC1_pos) (sq_pos_of_pos hC_pos)]
            have hkC_real : (k : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hk_le_C
            have hdiff : (k : ℝ) ^ 2 * ((C.card : ℝ) * ((C.card : ℝ) - 1)) -
                (k : ℝ) * ((k : ℝ) - 1) * (C.card : ℝ) ^ 2 =
                (k : ℝ) * (C.card : ℝ) * ((C.card : ℝ) - (k : ℝ)) := by ring
            have hnonneg : 0 ≤ (k : ℝ) * (C.card : ℝ) * ((C.card : ℝ) - (k : ℝ)) :=
              mul_nonneg (mul_nonneg hk_pos.le hC_pos.le) (sub_nonneg.mpr hkC_real)
            linarith
          have heC_nonneg : (0 : ℝ) ≤ ((G.induce (C : Set V)).edgeFinset.card : ℝ) :=
            Nat.cast_nonneg _
          have hmul_le := mul_le_mul_of_nonneg_right hfrac_le heC_nonneg
          linarith
      have hscaled := mul_le_mul_of_nonneg_left havg (div_nonneg hC_pos.le hk_pos.le)
      have hden_pos : 0 < 9 * ((n : ℝ) - 2 * (S.card : ℝ)) := by linarith
      have hlhs : (C.card : ℝ) / (k : ℝ) * ((n : ℝ) ^ 2 / 18) =
          (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * ((n : ℝ) - 2 * (S.card : ℝ))) := by
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk_pos.ne' (by norm_num)) hden_pos.ne',
          hk_real]
        ring
      have hrhs : (C.card : ℝ) / (k : ℝ) *
          (((k : ℝ) / (C.card : ℝ)) * (G.cutEdgeCount S C : ℝ) +
            ((k : ℝ) / (C.card : ℝ)) ^ 2 * ((G.induce (C : Set V)).edgeFinset.card : ℝ)) =
          (G.cutEdgeCount S C : ℝ) +
            (((n : ℝ) / 2 - (S.card : ℝ)) / (C.card : ℝ)) *
              ((G.induce (C : Set V)).edgeFinset.card : ℝ) := by
        have hinv : (C.card : ℝ) / (k : ℝ) * ((k : ℝ) / (C.card : ℝ)) = 1 := by
          rw [div_mul_div_comm, mul_comm (C.card : ℝ),
            div_self (mul_ne_zero hk_pos.ne' hC_pos.ne')]
        rw [← hk_real, mul_add, ← mul_assoc, hinv, one_mul, sq, ← mul_assoc, ← mul_assoc, hinv,
          one_mul]
      rwa [hlhs, hrhs] at hscaled
    have hA_est := hpart_bound A hA_disj_C hA h3A (by omega)
    have hB_est := hpart_bound B hB_disj_C hB h3B (by omega)
    have htot_edges : G.edgeFinset.card =
        G.cutEdgeCount A B + G.cutEdgeCount A C + G.cutEdgeCount B C +
          (G.induce (C : Set V)).edgeFinset.card := by
      have hbip : IsBipartition (A ∪ B) C :=
        ⟨hC_disj_AB.symm, Finset.union_sdiff_of_subset hAB_sub⟩
      have h1 := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip
      rw [G.cutEdgeCount_union_left hAB C, G.card_edgeFinset_induce_union_of_isIndepSet hAB hA hB]
        at h1
      omega
    have hsum_rhs :
        ((G.cutEdgeCount A C : ℝ) +
          (((n : ℝ) / 2 - (A.card : ℝ)) / (C.card : ℝ)) *
            ((G.induce (C : Set V)).edgeFinset.card : ℝ)) +
        ((G.cutEdgeCount B C : ℝ) +
          (((n : ℝ) / 2 - (B.card : ℝ)) / (C.card : ℝ)) *
            ((G.induce (C : Set V)).edgeFinset.card : ℝ)) =
        (G.edgeFinset.card : ℝ) - (G.cutEdgeCount A B : ℝ) := by
      have hcoef : ((n : ℝ) / 2 - (A.card : ℝ)) / (C.card : ℝ) +
          ((n : ℝ) / 2 - (B.card : ℝ)) / (C.card : ℝ) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hC_pos.ne']
        linarith [hC_real]
      have htot_real : (G.edgeFinset.card : ℝ) =
          (G.cutEdgeCount A B : ℝ) + (G.cutEdgeCount A C : ℝ) + (G.cutEdgeCount B C : ℝ) +
            ((G.induce (C : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast htot_edges
      have hsum_e :
          ((n : ℝ) / 2 - (A.card : ℝ)) / (C.card : ℝ) *
            ((G.induce (C : Set V)).edgeFinset.card : ℝ) +
          ((n : ℝ) / 2 - (B.card : ℝ)) / (C.card : ℝ) *
            ((G.induce (C : Set V)).edgeFinset.card : ℝ) =
          ((G.induce (C : Set V)).edgeFinset.card : ℝ) := by
        rw [← add_mul, hcoef, one_mul]
      linarith
    have hda_pos : (0 : ℝ) < (n : ℝ) - 2 * (A.card : ℝ) := by
      have : 3 * (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3A
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hdb_pos : (0 : ℝ) < (n : ℝ) - 2 * (B.card : ℝ) := by
      have : 3 * (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3B
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hharm : (2 / 9 : ℝ) * (n : ℝ) ^ 2 ≤
        (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * ((n : ℝ) - 2 * (A.card : ℝ))) +
          (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * ((n : ℝ) - 2 * (B.card : ℝ))) := by
      set a : ℝ := (n : ℝ) - 2 * (A.card : ℝ) with ha_def
      set b : ℝ := (n : ℝ) - 2 * (B.card : ℝ) with hb_def
      have hab : a + b = 2 * (C.card : ℝ) := by linarith [hC_real, ha_def, hb_def]
      have h4ab : 4 / (a + b) ≤ 1 / a + 1 / b := by
        have hpos_ab : 0 < a + b := add_pos hda_pos hdb_pos
        rw [one_div_add_one_div hda_pos.ne' hdb_pos.ne',
          div_le_div_iff₀ hpos_ab (mul_pos hda_pos hdb_pos)]
        nlinarith [sq_nonneg (a - b)]
      have h2C : 2 / (C.card : ℝ) ≤ 1 / a + 1 / b := by
        have h4eq : 4 / (a + b) = 2 / (C.card : ℝ) := by
          rw [hab, div_eq_div_iff (mul_ne_zero (by norm_num) hC_pos.ne') hC_pos.ne']
          ring
        rwa [← h4eq]
      have hscale := mul_le_mul_of_nonneg_left h2C
        (div_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) hC_pos.le) (by norm_num : (0 : ℝ) ≤ 9))
      have hl : (n : ℝ) ^ 2 * (C.card : ℝ) / 9 * (2 / (C.card : ℝ)) =
          (2 / 9 : ℝ) * (n : ℝ) ^ 2 := by
        rw [div_mul_div_comm, show (2 / 9 : ℝ) * (n : ℝ) ^ 2 = (2 * (n : ℝ) ^ 2) / 9 by ring,
          div_eq_div_iff (mul_ne_zero (by norm_num) hC_pos.ne') (by norm_num)]
        ring
      have hr : (n : ℝ) ^ 2 * (C.card : ℝ) / 9 * (1 / a + 1 / b) =
          (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * a) + (n : ℝ) ^ 2 * (C.card : ℝ) / (9 * b) := by
        rw [mul_add, div_mul_div_comm, div_mul_div_comm, mul_one]
      rwa [hl, hr] at hscale
    linarith

end TwoIndependentSets

end Papers.arxiv_2108_07297
