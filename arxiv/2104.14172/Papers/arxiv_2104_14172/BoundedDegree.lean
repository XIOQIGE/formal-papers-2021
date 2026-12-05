module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, "Lower Bounds and properties for the average number of colors in the
   non-equivalent colorings of a graph", arXiv:2104.14172 (v1),
   https://arxiv.org/abs/2104.14172, DOI: https://doi.org/10.1016/j.dam.2022.08.011. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14172.Conjectures
public import Papers.arxiv_2104_14172.Chordal
public import Papers.arxiv_2104_14172.OddCycleExpansions

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lower Bounds for Graphs of Maximum Degree at Most Two (Section 5.2)

Formalization of Section 5.2 of Alain Hertz, Hadrien Mélot, Sébastien Bonte, and Gauvain
Devillez, *Lower Bounds and properties for the average number of colors in the non-equivalent
colorings of a graph* (`avcolLB.tex`, `arXiv:2104.14172v1`).
The intermediate path-vs-cycle and odd-cycle tail-triangle expansions (`lem_12` through
`cor_avcolC3Cx`) live in `Papers.«arxiv-2104.14172».OddCycleExpansions` and are re-exported here.

## Main declarations

* **Maximum degree `≤ 1`**:
  `Papers.«arxiv-2104.14172».maxDegree_eq_zero_conj`,
  `Papers.«arxiv-2104.14172».thm_lb_delta1`.
* **Maximum degree `≤ 2` conjecture resolutions**:
  `Papers.«arxiv-2104.14172».thm_lb_delta2a`,
  `Papers.«arxiv-2104.14172».thm_lb_delta2b`,
  `Papers.«arxiv-2104.14172».conjChiFor_of_maxDegree_le_two`,
  `Papers.«arxiv-2104.14172».conjDeltaFor_of_maxDegree_le_two`,
  `Papers.«arxiv-2104.14172».conjEmptyFor_of_maxDegree_le_two`.
* **Concrete non-vacuity checks**:
  `Papers.«arxiv-2104.14172».cycleGraph_four_conjWitness`,
  `Papers.«arxiv-2104.14172».cycleGraph_five_sum_bot_conjWitness`,
  `Papers.«arxiv-2104.14172».top_two_sum_bot_two_delta1Witness`.

## Source correspondence

* `\label{thm:lb_delta1}` (lines 761–772): `thm_lb_delta1`, alongside `maxDegree_eq_zero_conj`.
* `\label{thm:lb_delta2a}` (lines 895–908): `thm_lb_delta2a`.
* `\label{thm:lb_delta2b}` (lines 910–920): `thm_lb_delta2b`, together with unified `≤ 2`
  corollaries `conjChiFor_of_maxDegree_le_two`, `conjDeltaFor_of_maxDegree_le_two`, and
  `conjEmptyFor_of_maxDegree_le_two`.

## Formalization notes

* **`\label{lem:12}` (lines 776–780) and edge-deletion steps in `\label{thm:lb_delta2a}` /
  `\label{thm:lb_delta2b}` (lines 904, 919)**: When `V` is empty and `n = 4`,
  $\mathcal{A}(G \oplus_g P_4) = \mathcal{A}(G \oplus_g C_4) = 3$, so strict inequality requires
  `Nonempty V ∨ n ≠ 4` (`lem_12`), while weak inequality `lem_12_le` holds unconditionally.
  Accordingly, the proofs of `thm_lb_delta2a` and `thm_lb_delta2b` handle $C_4$ via `lem_12_le`
  together with strict inequalities on the resulting acyclic graph $P_4$ rather than claiming a
  strict drop on deleting an edge of $C_4$.
* **`\label{cor:ncolkC3K1}` (lines 835–842) and `\label{cor:avcolC3Cx}` (lines 885–886)**:
  The literal coefficient formula $\alpha_i$ in the source has a shifted index and swapped parity
  (`paperAlpha` in `Papers.«arxiv-2104.14172».Errata`), making $\alpha_0 = 0$. Using the repaired
  coefficients `tailTriangleDiffCoeff` restores both `cor_ncolkC3K1` and `cor_avcolC3Cx`.
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Nat Finset

section Helpers

private lemma bell_three_eq : Nat.bell 3 = 5 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]; simp

private lemma bell_four_eq : Nat.bell 4 = 15 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp [bell_three_eq]

private lemma bell_five_eq : Nat.bell 5 = 52 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hch : Nat.choose 4 2 = 6 := by decide
  simp [bell_three_eq, bell_four_eq, hch]

private lemma lowerBoundClique_four_two : lowerBoundClique 4 2 = 27 / 10 := by
  rw [lowerBoundClique_eq (by omega)]
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by ext k; simp; omega
  have hS0 : Nat.stirlingSecond 2 0 = 0 := rfl
  have hS1 : Nat.stirlingSecond 2 1 = 1 := rfl
  have hS2 : Nat.stirlingSecond 2 2 = 1 := rfl
  have hS3 : Nat.stirlingSecond 2 3 = 0 := rfl
  have hS4 : Nat.stirlingSecond 2 4 = 0 := rfl
  rw [hIcc]
  simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4]

private lemma lowerBoundStar_four_three : lowerBoundStar 4 3 = 20 / 7 := by
  rw [lowerBoundStar_eq (by omega)]
  simp [Finset.sum_range_succ, bell_three_eq, bell_four_eq]

private def isoEmptyLeftSum {V W : Type*} [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H) ≃g H where
  toFun := Sum.elim isEmptyElim id
  invFun := Sum.inr
  left_inv := fun | .inl v => isEmptyElim v | .inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (v₁ | w₁) (v₂ | w₂)
    · exact isEmptyElim v₁
    · exact isEmptyElim v₁
    · exact isEmptyElim v₂
    · rfl

private noncomputable def isoBotFinOfCard {V : Type*} [Fintype V] {m : ℕ}
    (hm : Fintype.card V = m) :
    (⊥ : SimpleGraph V) ≃g (⊥ : SimpleGraph (Fin m)) where
  toEquiv := Fintype.equivFinOfCardEq hm
  map_rel_iff' := by simp

private def isoCycleThreeTop : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

private def isoTopFinTwoStar :
    (⊤ : SimpleGraph (Fin 2)) ≃g completeBipartiteGraph Unit (Fin 1) where
  toFun x := if x.val = 0 then Sum.inl () else Sum.inr 0
  invFun := fun
    | Sum.inl () => 0
    | Sum.inr _ => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv := by
    rintro (⟨⟩ | j)
    · rfl
    · fin_cases j; rfl
  map_rel_iff' {x y} := by fin_cases x <;> fin_cases y <;> simp [completeBipartiteGraph_adj]

private lemma degree_bot_eq_zero {V : Type*} (v : V)
    [Fintype ((⊥ : SimpleGraph V).neighborSet v)] :
    (⊥ : SimpleGraph V).degree v = 0 := by
  rw [← card_neighborSet_eq_degree, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h⟩

private lemma degree_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V)
    [Fintype ((G ⊕g H).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let f : G.neighborSet v → (G ⊕g H).neighborSet (.inl v) :=
    fun ⟨u, hu⟩ ↦ ⟨.inl u, sum_adj_inl (H := H).mpr hu⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨u₁, _⟩ ⟨u₂, _⟩ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨u | w, h⟩
    · exact ⟨⟨u, sum_adj_inl (H := H).mp h⟩, rfl⟩
    · exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w h)
  exact (Fintype.card_of_bijective hbij).symm

private lemma degree_sum_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let f : H.neighborSet w → (G ⊕g H).neighborSet (.inr w) :=
    fun ⟨u, hu⟩ ↦ ⟨.inr u, sum_adj_inr (G := G).mpr hu⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨u₁, _⟩ ⟨u₂, _⟩ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨v | u, h⟩
    · exact False.elim (not_adj_sum_inl_inr (G := G) (H := H) v w h.symm)
    · exact ⟨⟨u, sum_adj_inr (G := G).mp h⟩, rfl⟩
  exact (Fintype.card_of_bijective hbij).symm

private lemma forall_degree_sum_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (hG : ∀ v : V, G.degree v ≤ k) (hH : ∀ w : W, H.degree w ≤ k) :
    ∀ z : V ⊕ W, (G ⊕g H).degree z ≤ k
  | .inl v => by rw [degree_sum_inl]; exact hG v
  | .inr w => by rw [degree_sum_inr]; exact hH w

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun y hy ↦ ?_) Subtype.coe_injective.injOn
  simpa only [Finset.mem_coe, mem_neighborFinset, induce_adj] using hy

private lemma isAcyclic_of_degree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 1) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  let f : Bool → G.neighborSet u := fun b ↦
    if b then ⟨c.snd, c.adj_snd hc.not_nil⟩
    else ⟨c.penultimate, (c.adj_penultimate hc.not_nil).symm⟩
  have hinj : Function.Injective f := fun a b h ↦ by
    cases a <;> cases b
    · rfl
    · exact False.elim (hc.snd_ne_penultimate (congrArg Subtype.val h).symm)
    · exact False.elim (hc.snd_ne_penultimate (congrArg Subtype.val h))
    · rfl
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_bool, card_neighborSet_eq_degree] at hcard
  have hu := hdeg u
  omega

private lemma isSimplicial_of_degree_le_one {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] (hdeg : G.degree v ≤ 1) : G.IsSimplicial v := by
  rw [isSimplicial_iff]
  intro x hx y hy hne
  let f : Bool → G.neighborSet v := fun b ↦ if b then ⟨x, hx⟩ else ⟨y, hy⟩
  have hinj : Function.Injective f := fun a b h ↦ by
    cases a <;> cases b
    · rfl
    · exact False.elim (hne (congrArg Subtype.val h).symm)
    · exact False.elim (hne (congrArg Subtype.val h))
    · rfl
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_bool, card_neighborSet_eq_degree] at hcard
  omega

private lemma isChordal_of_maxDegree_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 1) : G.IsChordal :=
  (isAcyclic_of_degree_le_one G fun v ↦ (G.degree_le_maxDegree v).trans hΔ).isChordal

end Helpers

section MaxDegreeAtMostOne

/-- A nonempty finite graph with `G.maxDegree = 0` is edgeless (`G = ⊥`) and satisfies all three
lower-bound conjectures. -/
theorem maxDegree_eq_zero_conj {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) :
    G = ⊥ ∧ ConjChiFor G ∧ ConjDeltaFor G ∧ ConjEmptyFor G := by
  have hbot : G = ⊥ := maxDegree_eq_zero_iff.mp hΔ
  have hchord : G.IsChordal := hbot ▸ isChordal_bot
  exact ⟨hbot, IsChordal.conjChiFor hchord, IsChordal.conjDeltaFor hchord,
    IsChordal.conjEmptyFor hchord⟩

/-- For any nonempty finite graph `G` with `G.maxDegree = 1`, we have
$L_2(n, \chi(G)) = L_3(n, \Delta(G) + 1) \le \mathcal{A}(G)$, with equality if and only if
$G \simeq_g K_2 \oplus_g (n - 2) K_1$. -/
theorem thm_lb_delta1 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 1) :
    lowerBoundClique (Fintype.card V) G.chromaticNumber.toNat =
        lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ∧
      lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ≤ G.avgColorCount ∧
      (G.avgColorCount = lowerBoundStar (Fintype.card V) (G.maxDegree + 1) ↔
        Nonempty (G ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g
          (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))))) := by
  have hacyc : G.IsAcyclic :=
    isAcyclic_of_degree_le_one G fun v ↦ (G.degree_le_maxDegree v).trans hΔ.le
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  obtain ⟨w₀, hadj⟩ := (G.degree_pos_iff_exists_adj v₀).mp (by rw [← hv₀, hΔ]; decide)
  have hchi : G.chromaticNumber = 2 :=
    le_antisymm (chromaticNumber_le_two_iff_isBipartite.mpr hacyc.isBipartite)
      (two_le_chromaticNumber_of_adj hadj)
  have hchi_nat : G.chromaticNumber.toNat = 2 := by rw [hchi]; rfl
  have hiso_lb :
      ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) ≃g
        (completeBipartiteGraph Unit (Fin 1) ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - 2)))) :=
    Iso.sumCongr isoTopFinTwoStar Iso.refl
  have heq_lb :
      lowerBoundClique (Fintype.card V) G.chromaticNumber.toNat =
        lowerBoundStar (Fintype.card V) (G.maxDegree + 1) := by
    rw [hchi_nat, hΔ, lowerBoundClique_def, lowerBoundStar_def, show (1 + 1 - 1 : ℕ) = 1 from rfl,
      show (1 + 1 : ℕ) = 2 from rfl]
    exact hiso_lb.avgColorCount_eq
  have h2 : lowerBoundClique (Fintype.card V) 2 =
      lowerBoundStar (Fintype.card V) (G.maxDegree + 1) := by rwa [← hchi_nat]
  have hchi_conj := IsChordal.conjChiFor hacyc.isChordal
  rw [conjChiFor_def, Nat.card_eq_fintype_card, hchi_nat, h2] at hchi_conj
  exact ⟨heq_lb, hchi_conj.1, hchi_conj.2⟩

end MaxDegreeAtMostOne

section MaxDegreeTwoHelpers

private lemma card_edgeSet_deleteEdges_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    {v w : V} (hadj : G.Adj v w) :
    Nat.card (G.deleteEdges {s(v, w)}).edgeSet < Nat.card G.edgeSet := by
  classical
  have hfin1 : Fintype G.edgeSet := Fintype.ofFinite _
  have hfin2 : Fintype (G.deleteEdges {s(v, w)}).edgeSet := Fintype.ofFinite _
  let f : (G.deleteEdges {s(v, w)}).edgeSet → G.edgeSet := fun e ↦
    ⟨e.1, edgeSet_mono (G.deleteEdges_le {s(v, w)}) e.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hnot : (⟨s(v, w), hadj⟩ : G.edgeSet) ∉ Set.range f := by
    rintro ⟨⟨e, he⟩, heq⟩
    have he' : e = s(v, w) := Subtype.mk.inj heq
    rw [he', mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at he
    exact he.2 rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hinj hnot

private lemma degree_pathGraph_le_two {m : ℕ} (v : Fin m) : (pathGraph m).degree v ≤ 2 := by
  let s1 : Finset (Fin m) := if h : v.val + 1 < m then {⟨v.val + 1, h⟩} else ∅
  let s2 : Finset (Fin m) := if h : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅
  have hsub : (pathGraph m).neighborFinset v ⊆ s1 ∪ s2 := by
    intro u hu
    rw [mem_neighborFinset, pathGraph_adj] at hu
    rw [Finset.mem_union]
    rcases hu with huv | hvu
    · left
      have hlt : v.val + 1 < m := by have := u.isLt; omega
      simp only [s1, hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp only; omega)
    · right
      have hpos : 0 < v.val := by omega
      simp only [s2, hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp only; omega)
  have hs1 : #s1 ≤ 1 := by dsimp [s1]; split_ifs <;> simp
  have hs2 : #s2 ≤ 1 := by dsimp [s2]; split_ifs <;> simp
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le s1 s2).trans (by omega))

private lemma degree_pathGraph_one_eq_two {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph m).degree ⟨1, by omega⟩ = 2 := by
  have hsub : {(⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩} ⊆
      (pathGraph m).neighborFinset ⟨1, by omega⟩ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset, pathGraph_adj]
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree] at hle
  exact le_antisymm (degree_pathGraph_le_two _) hle

private lemma maxDegree_sum_pathGraph_eq_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) {m : ℕ} (hm : 3 ≤ m) :
    (G ⊕g pathGraph m).maxDegree = 2 := by
  have hle := forall_degree_sum_le G (pathGraph m) 2 hdeg degree_pathGraph_le_two
  have h2 : (G ⊕g pathGraph m).degree (.inr ⟨1, by omega⟩) = 2 := by
    rw [degree_sum_inr]; exact degree_pathGraph_one_eq_two hm
  exact le_antisymm ((G ⊕g pathGraph m).maxDegree_le_of_forall_degree_le 2 hle)
    (h2.ge.trans ((G ⊕g pathGraph m).degree_le_maxDegree (.inr ⟨1, by omega⟩)))

private lemma nonempty_iso_sum_of_connectedComponent {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    Nonempty (G ≃g (G.induce (C.suppᶜ : Set V) ⊕g C.toSimpleGraph)) := by
  classical
  let e : V ≃ (C.suppᶜ : Set V) ⊕ C :=
    { toFun := fun v ↦ if hv : v ∈ C.supp then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ C.supp <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · have hv' : v ∉ C.supp := hv
          simp [hv']
        · have hv' : v ∈ C.supp := hv
          simp [hv'] }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  by_cases hu : u ∈ C.supp <;> by_cases hv : v ∈ C.supp <;>
    simp only [e, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, sum_adj, induce_adj,
      ConnectedComponent.toSimpleGraph_adj]
  · exact iff_of_false False.elim fun hadj ↦ hv ((C.mem_supp_congr_adj hadj).mp hu)
  · exact iff_of_false False.elim fun hadj ↦ hu ((C.mem_supp_congr_adj hadj).mpr hv)

private lemma reachable_of_mem_support {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {x : V}, x ∈ p.support → G.Reachable a x
  | _, _, .nil, _, hx => by
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ Reachable.refl _
  | _, _, .cons hadj q, _, hx => by
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Reachable.refl _
    · exact hadj.reachable.trans (reachable_of_mem_support q hx')

private lemma exists_cycleComponent_of_not_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) (hnot : ¬ G.IsAcyclic) :
    ∃ C₀ : G.ConnectedComponent,
      3 ≤ Nat.card C₀ ∧ Nonempty (C₀.toSimpleGraph ≃g cycleGraph (Nat.card C₀)) := by
  rw [not_isAcyclic_iff_exists_isCycle] at hnot
  obtain ⟨u, c, hc⟩ := hnot
  let C₀ := G.connectedComponentMk u
  have hsupp : ∀ x ∈ c.support, x ∈ C₀.supp := fun x hx ↦ by
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.eq.mpr (reachable_of_mem_support c hx)).symm
  let c₀ : C₀.toSimpleGraph.Walk ⟨u, hsupp u c.start_mem_support⟩
      ⟨u, hsupp u c.start_mem_support⟩ := c.induce C₀.supp hsupp
  have hc₀ : c₀.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsupp).symm ▸ hc)
  have hnot_acyc : ¬ C₀.toSimpleGraph.IsAcyclic := fun ha ↦ ha c₀ hc₀
  rcases C₀.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hpath | ⟨h3, hcyc⟩
  · obtain ⟨e⟩ := hpath
    have : Nonempty C₀ := C₀.nonempty_supp.to_subtype
    have htree : (pathGraph (Nat.card C₀)).IsTree := isTree_pathGraph.mpr Nat.card_pos.ne'
    exact False.elim (hnot_acyc (e.isAcyclic_iff.mpr htree.isAcyclic))
  · exact ⟨C₀, h3, hcyc⟩

private lemma card_edgeSet_sum_path_lt_cycle {U : Type*} [Finite U] (G' : SimpleGraph U)
    {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (G' ⊕g pathGraph m).edgeSet < Nat.card (G' ⊕g cycleGraph m).edgeSet := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hdel : (G' ⊕g cycleGraph (k + 3)).deleteEdges
      {s(Sum.inr 0, Sum.inr (Fin.last (k + 2)))} = G' ⊕g pathGraph (k + 3) := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · simp [deleteEdges_adj]
    · simp [deleteEdges_adj]
    · simp [deleteEdges_adj]
    · rw [deleteEdges_adj, Set.mem_singleton_iff, sum_adj_inr, sum_adj_inr,
        ← deleteEdges_cycleGraph_zero_last k, deleteEdges_adj, Set.mem_singleton_iff]
      exact and_congr_right fun _ ↦ by simp
  have hadj : (G' ⊕g cycleGraph (k + 3)).Adj (Sum.inr 0) (Sum.inr (Fin.last (k + 2))) := by
    rw [sum_adj_inr, adj_comm]
    have h1 := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ k + 3) (Fin.last (k + 2))
    have hlast : Fin.last (k + 2) + (1 : Fin (k + 3)) = 0 := Fin.ext <| by
      have h1val : (1 : Fin (k + 3)).val = 1 := by simp
      rw [Fin.val_add, h1val, Fin.val_last, Fin.val_zero, show k + 2 + 1 = k + 3 by omega,
        Nat.mod_self]
    rwa [hlast] at h1
  rw [← hdel]
  exact card_edgeSet_deleteEdges_lt (G' ⊕g cycleGraph (k + 3)) hadj

private lemma colorable_two_of_maxDegree_two_cycle_even {U : Type*} (G' : SimpleGraph U)
    {m : ℕ} (hm3 : 3 ≤ m) (hcol : (G' ⊕g cycleGraph m).Colorable 2) :
    4 ≤ m ∧ (G' ⊕g pathGraph m).Colorable 2 := by
  have hcyc_col : (cycleGraph m).Colorable 2 := (colorable_sum.mp hcol).2
  have heven : Even m := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hle2 := hcyc_col.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd m (by omega) hodd] at hle2
    exact absurd hle2 (by decide)
  rcases heven with ⟨r, rfl⟩
  exact ⟨by omega, colorable_sum.mpr ⟨(colorable_sum.mp hcol).1, IsBipartite.pathGraph (r + r)⟩⟩

private lemma not_iso_top_two_sum_bot_of_maxDegree_two {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) :
    ¬ Nonempty (G ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph W))) := by
  classical
  rintro ⟨e⟩
  have : Finite W :=
    Finite.of_injective (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  have : Fintype W := Fintype.ofFinite W
  have hle := forall_degree_sum_le (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph W) 1
    (fun a ↦ by fin_cases a <;> decide) (fun b ↦ (degree_bot_eq_zero b).le.trans (by omega))
  have hmax : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph W)).maxDegree ≤ 1 :=
    maxDegree_le_of_forall_degree_le _ 1 hle
  rw [← e.maxDegree_eq, hΔ] at hmax
  omega

private lemma lowerBoundStar_four_three_lt_three : lowerBoundStar 4 3 < (3 : ℚ) := by
  rw [lowerBoundStar_four_three]
  norm_num

private lemma chromaticNumber_eq_two_of_maxDegree_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) (hcol : G.Colorable 2) :
    G.chromaticNumber = 2 := by
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  obtain ⟨w₀, hadj⟩ := (G.degree_pos_iff_exists_adj v₀).mp (by rw [← hv₀, hΔ]; decide)
  exact le_antisymm hcol.chromaticNumber_le (two_le_chromaticNumber_of_adj hadj)

private lemma conjChiFor_of_bipartite_aux :
    ∀ e_cnt : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Nat.card G.edgeSet = e_cnt → G.maxDegree = 2 → G.Colorable 2 →
        lowerBoundClique (Nat.card V) 2 < G.avgColorCount := by
  classical
  intro e_cnt
  induction e_cnt using Nat.strongRecOn with
  | ind e_cnt ih =>
    intro V _ _ G _ hm hΔ hcol
    by_cases hacyc : G.IsAcyclic
    · have hconj := IsChordal.conjChiFor hacyc.isChordal
      have hchi_nat : G.chromaticNumber.toNat = 2 := by
        rw [chromaticNumber_eq_two_of_maxDegree_two G hΔ hcol]; rfl
      rw [conjChiFor_def, hchi_nat] at hconj
      exact lt_of_le_of_ne hconj.1 fun heq ↦
        not_iso_top_two_sum_bot_of_maxDegree_two G hΔ (hconj.2.mp heq.symm)
    · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ.le
      obtain ⟨C₀, hm3, ⟨eC⟩⟩ := exists_cycleComponent_of_not_isAcyclic G hdeg hacyc
      let m := Nat.card C₀
      obtain ⟨eSum⟩ := nonempty_iso_sum_of_connectedComponent G C₀
      let G' := G.induce (C₀.suppᶜ : Set V)
      have heG : G ≃g (G' ⊕g cycleGraph m) := eSum.trans (Iso.sumCongr Iso.refl eC)
      obtain ⟨_, hcolH⟩ := colorable_two_of_maxDegree_two_cycle_even G' hm3
        (hcol.of_hom heG.symm.toHom)
      let H := G' ⊕g pathGraph m
      have hdegG' : ∀ u : (C₀.suppᶜ : Set V), G'.degree u ≤ 2 := fun u ↦
        (degree_induce_le G _ u).trans (hdeg u.1)
      have hΔH : H.maxDegree = 2 := maxDegree_sum_pathGraph_eq_two G' hdegG' hm3
      have hlt_edges : Nat.card H.edgeSet < e_cnt := by
        rw [← hm, Nat.card_congr heG.mapEdgeSet]
        exact card_edgeSet_sum_path_lt_cycle G' hm3
      have : Nonempty ((C₀.suppᶜ : Set V) ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
      have hIH := ih (Nat.card H.edgeSet) hlt_edges H rfl hΔH hcolH
      have hcard_eq : Nat.card ((C₀.suppᶜ : Set V) ⊕ Fin m) = Nat.card V :=
        (Nat.card_congr heG.toEquiv).symm
      have hle_avg : H.avgColorCount ≤ (G' ⊕g cycleGraph m).avgColorCount := lem_12_le G' hm3
      rw [hcard_eq] at hIH
      rw [← heG.avgColorCount_eq] at hle_avg
      exact hIH.trans_le hle_avg

private lemma colorable_three_of_degree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) : G.Colorable 3 := by
  rw [colorable_iff_forall_connectedComponent]
  intro C
  rcases C.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hpath | ⟨h3, hcyc⟩
  · obtain ⟨e⟩ := hpath
    exact ((IsBipartite.pathGraph (Nat.card C)).mono (by omega)).of_hom e.toHom
  · obtain ⟨e⟩ := hcyc
    exact ((cycleGraph.tricoloring (Nat.card C)).colorable).of_hom e.toHom

private lemma exists_odd_cycleComponent_of_not_colorable_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2)
    (hnot : ¬ G.Colorable 2) :
    ∃ C₀ : G.ConnectedComponent,
      3 ≤ Nat.card C₀ ∧ Odd (Nat.card C₀) ∧
        Nonempty (C₀.toSimpleGraph ≃g cycleGraph (Nat.card C₀)) := by
  rw [colorable_iff_forall_connectedComponent] at hnot
  push Not at hnot
  obtain ⟨C₀, hC₀⟩ := hnot
  rcases C₀.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hpath | ⟨h3, hcyc⟩
  · obtain ⟨e⟩ := hpath
    exact False.elim (hC₀ ((IsBipartite.pathGraph (Nat.card C₀)).of_hom e.toHom))
  · obtain ⟨e⟩ := hcyc
    refine ⟨C₀, h3, ?_, ⟨e⟩⟩
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    exact hC₀ ((IsBipartite.cycleGraph_of_even heven).of_hom e.toHom)

private lemma oddCycle_sum_conjChi_aux {x : ℕ} (hx3 : 3 ≤ x) (hxodd : Odd x) :
    ∀ e_cnt : ℕ, ∀ {U : Type*} [Fintype U] (G' : SimpleGraph U) [DecidableRel G'.Adj],
      Nat.card G'.edgeSet = e_cnt → (∀ u : U, G'.degree u ≤ 2) →
        lowerBoundClique (Fintype.card U + x) 3 ≤ (G' ⊕g cycleGraph x).avgColorCount ∧
          (G' = ⊥ ∧ x = 3 →
            (G' ⊕g cycleGraph x).avgColorCount = lowerBoundClique (Fintype.card U + x) 3) ∧
          (G' ≠ ⊥ ∨ x ≠ 3 →
            lowerBoundClique (Fintype.card U + x) 3 < (G' ⊕g cycleGraph x).avgColorCount) := by
  classical
  intro e_cnt
  induction e_cnt using Nat.strongRecOn with
  | ind e_cnt ih =>
    intro U _ G' _ hm hdeg
    by_cases hbot : G' = ⊥
    · have heIsoBot : G' ≃g (⊥ : SimpleGraph (Fin (Fintype.card U))) := by
        subst hbot; exact isoBotFinOfCard rfl
      have heSum : (G' ⊕g cycleGraph x) ≃g
          (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (Fintype.card U)))) :=
        (Iso.sumCongr heIsoBot Iso.refl).trans Iso.sumComm
      by_cases hxeq : x = 3
      · subst hxeq
        have heFin : (⊥ : SimpleGraph (Fin (Fintype.card U))) ≃g
            (⊥ : SimpleGraph (Fin (Fintype.card U + 3 - 3))) :=
          isoBotFinOfCard (by rw [Fintype.card_fin]; omega)
        have heTop : (G' ⊕g cycleGraph 3) ≃g
            ((⊤ : SimpleGraph (Fin 3)) ⊕g
              (⊥ : SimpleGraph (Fin (Fintype.card U + 3 - 3)))) :=
          heSum.trans (Iso.sumCongr isoCycleThreeTop heFin)
        have havg : (G' ⊕g cycleGraph 3).avgColorCount =
            lowerBoundClique (Fintype.card U + 3) 3 := by
          rw [lowerBoundClique_def]; exact heTop.avgColorCount_eq
        refine ⟨havg.ge, fun _ ↦ havg, fun hne ↦
          False.elim (hne.elim (fun h ↦ h hbot) (fun h ↦ h rfl))⟩
      · have hx5 : 5 ≤ x := by rcases hxodd with ⟨r, rfl⟩; omega
        let n := Fintype.card U + x
        have hxn : x ≤ n := by dsimp [n]; omega
        have he3 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (n - 3)))) ≃g
            (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (n - 3)))) :=
          Iso.sumCongr isoCycleThreeTop.symm Iso.refl
        have hex : (G' ⊕g cycleGraph x) ≃g
            (cycleGraph x ⊕g (⊥ : SimpleGraph (Fin (n - x)))) :=
          heSum.trans
            (Iso.sumCongr Iso.refl (isoBotFinOfCard (by rw [Fintype.card_fin]; dsimp [n]; omega)))
        have hlt := cor_avcolC3Cx hx5 hxodd hxn
        rw [← he3.avgColorCount_eq, ← lowerBoundClique_def, ← hex.avgColorCount_eq] at hlt
        exact ⟨hlt.le, fun h ↦ False.elim (hxeq h.2), fun _ ↦ hlt⟩
    · have hlt : lowerBoundClique (Fintype.card U + x) 3 < (G' ⊕g cycleGraph x).avgColorCount := by
        by_cases hacyc : G'.IsAcyclic
        · obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hbot
          let C₁ := G'.connectedComponentMk a
          have haC : a ∈ C₁.supp := rfl
          have hbC : b ∈ C₁.supp := (C₁.mem_supp_congr_adj hab).mp haC
          have : Nontrivial C₁ := ⟨⟨⟨a, haC⟩, ⟨b, hbC⟩, fun h ↦
            G'.ne_of_adj hab (congrArg Subtype.val h)⟩⟩
          have hT : C₁.toSimpleGraph.IsTree := ⟨C₁.connected_toSimpleGraph, hacyc.induce C₁.supp⟩
          obtain ⟨v₁, hv₁⟩ := hT.exists_vert_degree_one_of_nontrivial
          have hv_deg : G'.degree v₁.1 = 1 := by
            rw [← hv₁, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
            refine Fintype.card_congr
              ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (C₁.mem_supp_congr_adj hy).mp v₁.2⟩, hy⟩,
               fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          obtain ⟨w, hvw, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hv_deg
          let G'' := G'.deleteEdges {s(v₁.1, w)}
          have hdeg'' : ∀ u : U, G''.degree u ≤ 2 := fun u ↦
            (degree_le_of_le (G'.deleteEdges_le {s(v₁.1, w)})).trans (hdeg u)
          have hlt_edges : Nat.card G''.edgeSet < e_cnt := by
            rw [← hm]; exact card_edgeSet_deleteEdges_lt G' hvw
          have hIH := (ih (Nat.card G''.edgeSet) hlt_edges G'' rfl hdeg'').1
          have hsim : (G' ⊕g cycleGraph x).IsSimplicial (Sum.inl v₁.1) :=
            isSimplicial_of_degree_le_one _ _ (by rw [degree_sum_inl, hv_deg])
          have hdel_eq : (G' ⊕g cycleGraph x).deleteEdges {s(Sum.inl v₁.1, Sum.inl w)} =
              G'' ⊕g cycleGraph x := by
            ext (p | p) (q | q) <;> simp [G'', deleteEdges_adj]
          have hlt_avg := avgColorCount_deleteEdges_lt_of_isSimplicial (G' ⊕g cycleGraph x)
            (Sum.inl v₁.1) hsim (sum_adj_inl.mpr hvw)
          rw [hdel_eq] at hlt_avg
          exact hIH.trans_lt hlt_avg
        · obtain ⟨C₁, hm3, ⟨eC⟩⟩ := exists_cycleComponent_of_not_isAcyclic G' hdeg hacyc
          let k := Nat.card C₁
          obtain ⟨eSum⟩ := nonempty_iso_sum_of_connectedComponent G' C₁
          let G'' := G'.induce (C₁.suppᶜ : Set U)
          have heG' : G' ≃g (G'' ⊕g cycleGraph k) := eSum.trans (Iso.sumCongr Iso.refl eC)
          let H' := G'' ⊕g pathGraph k
          have hdegH' := forall_degree_sum_le G'' (pathGraph k) 2
            (fun u ↦ (degree_induce_le G' _ u).trans (hdeg u.1)) degree_pathGraph_le_two
          have hlt_edges : Nat.card H'.edgeSet < e_cnt := by
            rw [← hm, Nat.card_congr heG'.mapEdgeSet]
            exact card_edgeSet_sum_path_lt_cycle G'' hm3
          have hIH := (ih (Nat.card H'.edgeSet) hlt_edges H' rfl hdegH').1
          rw [(Fintype.card_congr heG'.toEquiv).symm] at hIH
          have he1 : (G' ⊕g cycleGraph x) ≃g ((G'' ⊕g cycleGraph x) ⊕g cycleGraph k) :=
            (Iso.sumCongr heG' Iso.refl).trans <| Iso.sumAssoc.trans <|
              (Iso.sumCongr Iso.refl Iso.sumComm).trans Iso.sumAssoc.symm
          have he2 : (H' ⊕g cycleGraph x) ≃g ((G'' ⊕g cycleGraph x) ⊕g pathGraph k) :=
            Iso.sumAssoc.trans <| (Iso.sumCongr Iso.refl Iso.sumComm).trans Iso.sumAssoc.symm
          have hne_right : Nonempty ((C₁.suppᶜ : Set U) ⊕ Fin x) := ⟨Sum.inr ⟨0, by omega⟩⟩
          have hlt_avg := lem_12 (G'' ⊕g cycleGraph x) hm3 (Or.inl hne_right)
          rw [← he1.avgColorCount_eq, ← he2.avgColorCount_eq] at hlt_avg
          exact hIH.trans_lt hlt_avg
      exact ⟨hlt.le, fun h ↦ False.elim (hbot h.1), fun _ ↦ hlt⟩

end MaxDegreeTwoHelpers

section MaxDegreeTwoTheorems

/-- Chromatic-number lower bound conjecture for graphs of maximum degree `2`
(`\label{thm:lb_delta2a}`): for any nonempty finite graph `G` with `G.maxDegree = 2`,
`ConjChiFor G` holds. -/
theorem thm_lb_delta2a {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) : ConjChiFor G := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ.le
  by_cases hcol2 : G.Colorable 2
  · have hchi_nat : G.chromaticNumber.toNat = 2 := by
      rw [chromaticNumber_eq_two_of_maxDegree_two G hΔ hcol2]; rfl
    have hlt := conjChiFor_of_bipartite_aux (Nat.card G.edgeSet) G rfl hΔ hcol2
    rw [conjChiFor_def, hchi_nat]
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨e⟩ ↦
      False.elim (not_iso_top_two_sum_bot_of_maxDegree_two G hΔ ⟨e⟩)⟩⟩
  · have hcol3 : G.Colorable 3 := colorable_three_of_degree_le_two G hdeg
    have hnot_le2 : ¬ G.chromaticNumber ≤ 2 := fun hle ↦
      hcol2 (chromaticNumber_le_iff_colorable.mp hle)
    have h3 : (3 : ℕ∞) ≤ G.chromaticNumber := by
      rcases lt_or_ge (2 : ℕ∞) G.chromaticNumber with hgt | hle
      · exact Order.succ_le_of_lt hgt
      · exact False.elim (hnot_le2 hle)
    have hchi_nat : G.chromaticNumber.toNat = 3 := by
      rw [le_antisymm hcol3.chromaticNumber_le h3]; rfl
    obtain ⟨C₀, hx3, hxodd, ⟨eC⟩⟩ :=
      exists_odd_cycleComponent_of_not_colorable_two G hdeg hcol2
    set x := Nat.card C₀
    obtain ⟨eSum⟩ := nonempty_iso_sum_of_connectedComponent G C₀
    let G' := G.induce (C₀.suppᶜ : Set V)
    have heG : G ≃g (G' ⊕g cycleGraph x) := eSum.trans (Iso.sumCongr Iso.refl eC)
    have hdeg' : ∀ u : (C₀.suppᶜ : Set V), G'.degree u ≤ 2 := fun u ↦
      (degree_induce_le G _ u).trans (hdeg u.1)
    have haux := oddCycle_sum_conjChi_aux hx3 hxodd (Nat.card G'.edgeSet) G' rfl hdeg'
    have hcardV : Fintype.card (C₀.suppᶜ : Set V) + x = Nat.card V := by
      rw [Nat.card_congr heG.toEquiv, Nat.card_sum, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [conjChiFor_def, hchi_nat, ← hcardV, heG.avgColorCount_eq]
    refine ⟨haux.1, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
    · by_cases hcase : G' = ⊥ ∧ x = 3
      · obtain ⟨hbot', hx'⟩ := hcase
        have heG3 : G ≃g (G' ⊕g cycleGraph 3) := hx' ▸ heG
        have heBot : G' ≃g
            (⊥ : SimpleGraph (Fin (Fintype.card (C₀.suppᶜ : Set V) + x - 3))) := by
          rw [hbot']; exact isoBotFinOfCard (by rw [hx']; simp)
        exact ⟨heG3.trans ((Iso.sumCongr heBot isoCycleThreeTop).trans Iso.sumComm)⟩
      · rw [not_and_or] at hcase
        exact absurd heq (haux.2.2 hcase).ne'
    · rw [← heG.avgColorCount_eq, lowerBoundClique_def]
      exact e.avgColorCount_eq

private lemma conjDeltaFor_maxDegree_two_aux :
    ∀ e_cnt : ℕ, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Nat.card G.edgeSet = e_cnt → G.maxDegree = 2 → ConjDeltaFor G := by
  classical
  intro e_cnt
  induction e_cnt using Nat.strongRecOn with
  | ind e_cnt ih =>
    intro V _ _ G _ hm hΔ
    by_cases hacyc : G.IsAcyclic
    · exact IsChordal.conjDeltaFor hacyc.isChordal
    · have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ.le
      obtain ⟨C₀, hm3, ⟨eC⟩⟩ := exists_cycleComponent_of_not_isAcyclic G hdeg hacyc
      let m := Nat.card C₀
      obtain ⟨eSum⟩ := nonempty_iso_sum_of_connectedComponent G C₀
      let G' := G.induce (C₀.suppᶜ : Set V)
      have heG : G ≃g (G' ⊕g cycleGraph m) := eSum.trans (Iso.sumCongr Iso.refl eC)
      have hcardV : Fintype.card ((C₀.suppᶜ : Set V) ⊕ Fin m) = Fintype.card V :=
        (Fintype.card_congr heG.toEquiv).symm
      have hstrict : lowerBoundStar (Fintype.card V) (G.maxDegree + 1) < G.avgColorCount := by
        by_cases hcond : Nonempty (C₀.suppᶜ : Set V) ∨ m ≠ 4
        · let H := G' ⊕g pathGraph m
          have hdegG' : ∀ u : (C₀.suppᶜ : Set V), G'.degree u ≤ 2 := fun u ↦
            (degree_induce_le G _ u).trans (hdeg u.1)
          have hΔH : H.maxDegree = 2 := maxDegree_sum_pathGraph_eq_two G' hdegG' hm3
          have hlt_edges : Nat.card H.edgeSet < e_cnt := by
            rw [← hm, Nat.card_congr heG.mapEdgeSet]
            exact card_edgeSet_sum_path_lt_cycle G' hm3
          have : Nonempty ((C₀.suppᶜ : Set V) ⊕ Fin m) := ⟨Sum.inr ⟨0, by omega⟩⟩
          have hIH := ih (Nat.card H.edgeSet) hlt_edges H rfl hΔH
          rw [conjDeltaFor_def, hcardV, hΔH] at hIH
          have hlt_avg := lem_12 G' hm3 hcond
          rw [hΔ, heG.avgColorCount_eq]
          exact hIH.1.trans_lt hlt_avg
        · rw [not_or, not_nonempty_iff, not_ne_iff] at hcond
          rcases hcond with ⟨hemp, hm4⟩
          have heG4 : G ≃g (G' ⊕g cycleGraph 4) := hm4 ▸ heG
          have hcard4 : Fintype.card V = 4 := by
            rw [← hcardV, Fintype.card_sum, Fintype.card_eq_zero, zero_add, Fintype.card_fin, hm4]
          have he4 : G ≃g cycleGraph 4 := heG4.trans (isoEmptyLeftSum G' (cycleGraph 4))
          rw [hΔ, hcard4, he4.avgColorCount_eq, avgColorCount_cycleGraph_four]
          exact lowerBoundStar_four_three_lt_three
      rw [conjDeltaFor_def]
      refine ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne', fun ⟨e⟩ ↦ ?_⟩⟩
      have heq : G.avgColorCount = lowerBoundStar (Fintype.card V) (G.maxDegree + 1) := by
        rw [lowerBoundStar_def, show G.maxDegree + 1 - 1 = G.maxDegree by omega]
        exact e.avgColorCount_eq
      exact absurd heq hstrict.ne'

/-- Maximum-degree lower bound conjecture for graphs of maximum degree `2`
(`\label{thm:lb_delta2b}`): for any nonempty finite graph `G` with `G.maxDegree = 2`,
`ConjDeltaFor G` holds. -/
theorem thm_lb_delta2b {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 2) : ConjDeltaFor G :=
  conjDeltaFor_maxDegree_two_aux (Nat.card G.edgeSet) G rfl hΔ

/-- Unified chromatic-number lower bound for all finite graphs of maximum degree at most `2`. -/
theorem conjChiFor_of_maxDegree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : ConjChiFor G := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · have hacyc : G.IsAcyclic := fun u ↦ isEmptyElim u
    exact IsChordal.conjChiFor hacyc.isChordal
  · rcases (by omega : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2) with h0 | h1 | h2
    · exact (maxDegree_eq_zero_conj G h0).2.1
    · exact IsChordal.conjChiFor (isChordal_of_maxDegree_le_one G h1.le)
    · exact thm_lb_delta2a G h2

/-- Unified maximum-degree lower bound for all nonempty finite graphs of maximum degree at most
`2`. -/
theorem conjDeltaFor_of_maxDegree_le_two {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : ConjDeltaFor G := by
  rcases (by omega : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2) with h0 | h1 | h2
  · exact (maxDegree_eq_zero_conj G h0).2.2.1
  · exact IsChordal.conjDeltaFor (isChordal_of_maxDegree_le_one G h1.le)
  · exact thm_lb_delta2b G h2

/-- Unified empty-graph lower bound for all finite graphs of maximum degree at most `2`. -/
theorem conjEmptyFor_of_maxDegree_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : ConjEmptyFor G :=
  conjEmptyFor_of_conjChiFor (conjChiFor_of_maxDegree_le_two G hΔ)

end MaxDegreeTwoTheorems

section Witnesses

/-- Non-vacuity witness on `cycleGraph 4`: it is non-chordal with $\Delta(C_4) = 2$ and
$\chi(C_4) = 2$, satisfies all three conjectures via `thm_lb_delta2a` and `thm_lb_delta2b`, and
satisfies the strict chain
$L_1(4) = 37 / 15 < L_2(4, 2) = 27 / 10 < L_3(4, 3) = 20 / 7 < \mathcal{A}(C_4) = 3$. -/
theorem cycleGraph_four_conjWitness :
    (cycleGraph 4).maxDegree = 2 ∧
      ¬ (cycleGraph 4).IsChordal ∧
      (cycleGraph 4).chromaticNumber = 2 ∧
      ConjChiFor (cycleGraph 4) ∧ ConjDeltaFor (cycleGraph 4) ∧ ConjEmptyFor (cycleGraph 4) ∧
      lowerBoundEmpty 4 = 37 / 15 ∧
      lowerBoundClique 4 2 = 27 / 10 ∧
      lowerBoundStar 4 3 = 20 / 7 ∧
      (cycleGraph 4).avgColorCount = 3 ∧
      lowerBoundEmpty 4 < lowerBoundClique 4 2 ∧
      lowerBoundClique 4 2 < lowerBoundStar 4 3 ∧
      lowerBoundStar 4 3 < (cycleGraph 4).avgColorCount := by
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v = 2 := by decide
  have hΔ : (cycleGraph 4).maxDegree = 2 :=
    le_antisymm ((cycleGraph 4).maxDegree_le_of_forall_degree_le 2 (fun v ↦ (hdeg v).le))
      ((hdeg 0) ▸ (cycleGraph 4).degree_le_maxDegree 0)
  have hnot_chord : ¬ (cycleGraph 4).IsChordal := by
    rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    exact fun h ↦ (h 4 (by omega)).false Embedding.refl
  have hchi : (cycleGraph 4).chromaticNumber = 2 :=
    chromaticNumber_cycleGraph_of_even 4 (by omega) (by decide)
  have hL1 : lowerBoundEmpty 4 = 37 / 15 := by
    rw [lowerBoundEmpty_eq, bell_four_eq, bell_five_eq]; norm_num
  have hL2 := lowerBoundClique_four_two
  have hL3 := lowerBoundStar_four_three
  have havg : (cycleGraph 4).avgColorCount = 3 := avgColorCount_cycleGraph_four
  refine ⟨hΔ, hnot_chord, hchi, thm_lb_delta2a (cycleGraph 4) hΔ,
    thm_lb_delta2b (cycleGraph 4) hΔ, conjEmptyFor_of_maxDegree_le_two (cycleGraph 4) hΔ.le,
    hL1, hL2, hL3, havg, ?_, ?_, ?_⟩ <;> linarith

/-- Non-vacuity witness on `cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))`: it is disconnected and
non-chordal with $\Delta = 2$ and $\chi = 3$, satisfies all three conjectures, and achieves strict
inequality above both $L_2(6, 3)$ and $L_3(6, 3)$. -/
theorem cycleGraph_five_sum_bot_conjWitness :
    let G := cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1))
    G.maxDegree = 2 ∧
      ¬ G.IsChordal ∧
      G.chromaticNumber = 3 ∧
      ConjChiFor G ∧ ConjDeltaFor G ∧ ConjEmptyFor G ∧
      lowerBoundClique 6 3 < G.avgColorCount ∧
      lowerBoundStar 6 3 < G.avgColorCount := by
  intro G
  have hdeg5 : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := by decide
  have hdeg_le := forall_degree_sum_le (cycleGraph 5) (⊥ : SimpleGraph (Fin 1)) 2
    (fun v ↦ (hdeg5 v).le) (fun u ↦ (degree_bot_eq_zero u).le.trans (by omega))
  have hΔ : G.maxDegree = 2 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le 2 hdeg_le) ?_
    refine le_trans ?_ (G.degree_le_maxDegree (Sum.inl 0))
    dsimp only [G]; rw [degree_sum_inl, hdeg5 0]
  have hnot_chord : ¬ G.IsChordal := by
    rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
    exact fun h ↦ (h 5 (by omega)).false Embedding.sumInl
  have hchi : G.chromaticNumber = 3 := by
    dsimp only [G]
    rw [chromaticNumber_sum, chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide),
      chromaticNumber_bot]
    norm_num
  have hchi_conj := thm_lb_delta2a G hΔ
  have hdelta_conj := thm_lb_delta2b G hΔ
  have hempty_conj := conjEmptyFor_of_maxDegree_le_two G hΔ.le
  have hlt_chi : lowerBoundClique 6 3 < G.avgColorCount := by
    have he3 : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin (6 - 3)))) ≃g
        (cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin (6 - 3)))) :=
      Iso.sumCongr isoCycleThreeTop.symm Iso.refl
    have hC := cor_avcolC3Cx (n := 6) (x := 5) (by omega) (by decide) (by omega)
    rwa [← he3.avgColorCount_eq, ← lowerBoundClique_def] at hC
  have hlt_delta : lowerBoundStar 6 3 < G.avgColorCount := by
    rw [conjDeltaFor_def, show Fintype.card (Fin 5 ⊕ Fin 1) = 6 by decide, hΔ] at hdelta_conj
    refine lt_of_le_of_ne hdelta_conj.1 fun heq ↦ ?_
    obtain ⟨e⟩ := hdelta_conj.2.mp heq.symm
    have hcol : (completeBipartiteGraph Unit (Fin 2) ⊕g (⊥ : SimpleGraph (Fin (6 - 3)))).Colorable
        2 :=
      colorable_sum.mpr ⟨(CompleteBipartiteGraph.bicoloring Unit (Fin 2)).colorable,
        ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) (fun h ↦ False.elim h)⟩⟩
    have hle2 := (hcol.of_hom e.toHom).chromaticNumber_le
    rw [hchi] at hle2
    exact absurd hle2 (by decide)
  exact ⟨hΔ, hnot_chord, hchi, hchi_conj, hdelta_conj, hempty_conj, hlt_chi, hlt_delta⟩

/-- Equality witness for `thm_lb_delta1`: $K_2 \oplus_g 2 K_1$ has $\Delta = 1$ and $\chi = 2$,
satisfies all three conjectures, and achieves equality
$\mathcal{A}(K_2 \oplus_g 2 K_1) = L_3(4, 2) = L_2(4, 2) = 27 / 10$. -/
theorem top_two_sum_bot_two_delta1Witness :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))
    G.maxDegree = 1 ∧
      G.chromaticNumber = 2 ∧
      lowerBoundClique 4 2 = lowerBoundStar 4 2 ∧
      G.avgColorCount = lowerBoundStar 4 2 ∧
      G.avgColorCount = 27 / 10 ∧
      ConjChiFor G ∧ ConjDeltaFor G ∧ ConjEmptyFor G := by
  intro G
  have hdeg_le := forall_degree_sum_le (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 1
    (fun a ↦ by fin_cases a <;> decide) (fun b ↦ (degree_bot_eq_zero b).le.trans (by omega))
  have hΔ : G.maxDegree = 1 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le 1 hdeg_le) ?_
    refine le_trans ?_ (G.degree_le_maxDegree (Sum.inl 0))
    dsimp only [G]; rw [degree_sum_inl]; decide
  have hchi : G.chromaticNumber = 2 := by
    dsimp only [G]; rw [chromaticNumber_sum, chromaticNumber_top, chromaticNumber_bot]; norm_num
  have h1 := thm_lb_delta1 G hΔ
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have h2 : (2 : ℕ∞).toNat = 2 := rfl
  rw [hcard, hchi, h2, hΔ] at h1
  have heq : G.avgColorCount = lowerBoundStar 4 2 := h1.2.2.mpr ⟨Iso.refl⟩
  have havg : G.avgColorCount = 27 / 10 := by rw [heq, ← h1.1, lowerBoundClique_four_two]
  exact ⟨hΔ, hchi, h1.1, heq, havg, conjChiFor_of_maxDegree_le_two G (by omega),
    conjDeltaFor_of_maxDegree_le_two G (by omega),
    conjEmptyFor_of_maxDegree_le_two G (by omega)⟩

end Witnesses

end Papers.arxiv_2104_14172
