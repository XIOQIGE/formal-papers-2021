module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.MainTheorem
public import Papers.arxiv_2110_03842.PhylogeneticTreeBridge

/-!
# Running Example of Section 2 and Section 3 Bijection Comparisons

This module provides end-to-end formal verifications for the running example in Section 2
(Figures 1--3, lines 140--194) and the Section 3 map comparisons (line 237) of Michael Fuchs,
Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child Networks"*
(`arXiv:2110.03842v1`):

1. **Section 2 running example ($n = 7, k = 2$, Figures 1--3)**:
   - Explicit evaluation of the tree reduction, leaf-sorted path decomposition (`indexedPath`),
     raw path word $\tilde{\omega} = [4, 3, 1, 7, 3, 6, 6, 4, 1, 5, 5, 7]$, unary label set
     $\tilde{A} = \{1, 6\}$, canonical word $cadfabbacdbeef \in \mathcal{H}_{6, 2}$, and
     reticulation tuple $(6, 1) \in \{1, \dots, 7\}^{\underline{2}}$ on `exampleOTCDAG72`.
   - `forwardMap_exampleOTCNetwork72`:
     `forwardMap exampleOTCNetwork72 = (exampleHWord62, exampleKTuple72)`.
   - `inverseMap_example72`: `inverseMap _ (exampleHWord62, exampleKTuple72) = exampleOTCNetwork72`.
   - `splitSubword_exampleWord60`: recovery of the five subwords $cadf, abb, cde, e, f$ from
     `splitSubword`.
2. **Section 3 bijection comparisons (line 237)**:
   - At $k = 0$, `forwardMap` has trivial second component `default : KTuple n 0` and agrees
     with the Pons--Batle word bijection `treeChildNetworkZeroEquivCWordZero`.
   - At $k = n - 1$, every image word `(forwardMap N).1` in $\mathcal{H}_{n-1, n-1}$ places the
     third occurrence of every letter immediately after its second occurrence
     (`forwardMap_max_reticulations_adjacent`), whereas grouping all third occurrences at the
     end (`w₀ ++ List.finRange m`) yields a word in
     $\mathcal{C}_{m, m} \setminus \mathcal{H}_{m, m}$ for every $m \ge 2$
     (`isCWord_append_finRange`, `not_isHWord_append_finRange`), concretely witnessed by
     $[0, 1, 0, 1, 0, 1]$ (`exists_cWord_self_not_isHWord`).

## Main declarations

- `exampleKTuple72`, `rawPathWord_exampleOTCDAG72`, `rawUnaryFinset_exampleOTCDAG72`
- `forwardMap_exampleOTCNetwork72`, `inverseMap_example72`, `splitSubword_exampleWord60`
- `forwardMap_zero_snd`, `forwardMap_zero_fst_eq_treeChildNetworkZeroEquivCWordZero`
- `forwardMap_max_reticulations_adjacent`, `isCWord_append_finRange`,
  `not_isHWord_append_finRange`, `append_finRange_not_mem_range_forwardMap`,
  `exists_cWord_self_not_isHWord`

## Source correspondence

- `bij-OTCs.tex`:
  - Section 2, Figures 1--3 and lines 140--194: `exampleKTuple72`,
    `rawPathWord_exampleOTCDAG72`, `forwardMap_exampleOTCNetwork72`, `inverseMap_example72`,
    `splitSubword_exampleWord60`.
  - Section 3, line 237: `forwardMap_zero_snd`,
    `forwardMap_zero_fst_eq_treeChildNetworkZeroEquivCWordZero`,
    `forwardMap_max_reticulations_adjacent`, `isCWord_append_finRange`,
    `not_isHWord_append_finRange`, `exists_cWord_self_not_isHWord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph
open scoped KTuple

/-! ### Section 1: End-to-End Verification of the Section 2 Running Example ($n = 7, k = 2$) -/

/-- The concrete ordered $2$-tuple $(6, 1) \in \{1, \dots, 7\}^{\underline{2}}$ from Section 2,
lines 159 and 168 of `arXiv:2110.03842v1`. -/
def exampleKTuple72 : KTuple 7 2 where
  toFun i := if i.1 = 0 then ⟨6, by decide⟩ else ⟨1, by decide⟩
  inj' := by decide

section Example72Computation

private abbrev h72 := isOneComponentTreeChildDAG_exampleOTCDAG72

private theorem strictMono_fin_eq_of_image {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (himg : ∀ x, (∃ i, f i = x) ↔ (∃ j, g j = x)) : f = g := by
  ext i
  suffices h : ∀ k (hk : k < m), f ⟨k, hk⟩ = g ⟨k, hk⟩ from h i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    obtain ⟨j₁, hj₁⟩ := (himg (f ⟨k, hk⟩)).mp ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (himg (g ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, rfl⟩
    have hle1 : k ≤ j₁.1 := by
      by_contra hlt
      have hlt' : j₁.1 < k := by omega
      have hfl := hf (show (⟨j₁.1, j₁.2⟩ : Fin m) < ⟨k, hk⟩ from hlt')
      rw [ih j₁.1 hlt' j₁.2, hj₁] at hfl
      exact lt_irrefl _ hfl
    have hle2 : k ≤ j₂.1 := by
      by_contra hlt
      have hlt' : j₂.1 < k := by omega
      have hgl := hg (show (⟨j₂.1, j₂.2⟩ : Fin m) < ⟨k, hk⟩ from hlt')
      rw [← ih j₂.1 hlt' j₂.2, hj₂] at hgl
      exact lt_irrefl _ hgl
    exact le_antisymm (hj₂ ▸ hf.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₂ from hle2))
      (hj₁ ▸ hg.monotone (show (⟨k, hk⟩ : Fin m) ≤ j₁ from hle1))

private def tvOf (v : ExampleOTCVert72) (hv : ¬ IsReticulationNode exampleOTCDAG72 v ∧
    ¬ ∃ r, IsReticulationNode exampleOTCDAG72 r ∧ exampleOTCDAG72.Adj r v) :
    {u : ExampleOTCVert72 // h72.IsTreeVert u} :=
  ⟨v, h72.isTreeVert_iff.mpr hv⟩

private abbrev tvRoot : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .root (by decide)
private abbrev tvVc : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .v_c (by decide)
private abbrev tvVa : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .v_a (by decide)
private abbrev tvUd1 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .u_d1 (by decide)
private abbrev tvUb1 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .u_b1 (by decide)
private abbrev tvUb2 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .u_b2 (by decide)
private abbrev tvUd2 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .u_d2 (by decide)
private abbrev tvVf : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .v_f (by decide)
private abbrev tvVe : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .v_e (by decide)
private abbrev tvLeaf2 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .leaf2 (by decide)
private abbrev tvLeaf3 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .leaf3 (by decide)
private abbrev tvLeaf4 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .leaf4 (by decide)
private abbrev tvLeaf5 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .leaf5 (by decide)
private abbrev tvLeaf7 : {u : ExampleOTCVert72 // h72.IsTreeVert u} := tvOf .leaf7 (by decide)

private theorem treeRoot_h72 : h72.treeRoot = tvRoot := by
  apply Subtype.ext
  rw [h72.treeRoot_coe]
  exact (h72.1.eq_root_of_isRootNode (show IsRootNode exampleOTCDAG72 .root by decide)).symm

private theorem retLeafFinset_h72 :
    h72.retLeafFinset = ({⟨1, by decide⟩, ⟨6, by decide⟩} : Finset (Finset.Icc 1 7)) := by
  ext x
  have hmem := Finset.ext_iff.mp retLeafFinset_exampleOTCDAG72 x.1
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  constructor
  · intro hx
    rcases hmem.mp ⟨x.1, x.2, hx, rfl⟩ with h | h <;> simp [Subtype.ext_iff, h]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx
    obtain ⟨a, ha, hxa, heq⟩ := hmem.mpr hx
    have hax : (⟨a, ha⟩ : Finset.Icc 1 7) = x := Subtype.ext heq
    exact hax ▸ hxa

private theorem treeLeafFinset_h72 :
    h72.treeLeafFinset = ({⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
      ⟨5, by decide⟩, ⟨7, by decide⟩} : Finset (Finset.Icc 1 7)) := by
  ext x
  have hmem := Finset.ext_iff.mp treeLeafFinset_exampleOTCDAG72 x.1
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    Finset.mem_insert, Finset.mem_singleton] at hmem
  constructor
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    exact hmem.mp ⟨x.1, x.2, hx, rfl⟩
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx
    obtain ⟨a, ha, hxa, heq⟩ := hmem.mpr hx
    have hax : (⟨a, ha⟩ : Finset.Icc 1 7) = x := Subtype.ext heq
    exact hax ▸ hxa

private def sortedLeafSeq72 : Fin 5 → Finset.Icc 1 7 :=
  ![⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]

private theorem sortedTreeLeaf_h72 (i : Fin 5) :
    (h72.sortedTreeLeaf i).1 = sortedLeafSeq72 i := by
  have heq : (fun j : Fin 5 ↦ (h72.sortedTreeLeaf j).1) = sortedLeafSeq72 := by
    refine strictMono_fin_eq_of_image (fun _ _ hab ↦ h72.sortedTreeLeaf_strictMono hab)
      (by decide) fun x ↦ ?_
    have h1 : (∃ j : Fin 5, (h72.sortedTreeLeaf j).1 = x) ↔ x ∈ h72.treeLeafFinset := by
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (h72.sortedTreeLeaf j).2, fun hx ↦ ?_⟩
      obtain ⟨j, hj⟩ := h72.sortedTreeLeaf_surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
    rw [h1, treeLeafFinset_h72]
    clear h1
    rcases x with ⟨k, hk⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    interval_cases k <;> decide
  exact congrFun heq i

private theorem treeLeafVert_h72_0 : h72.treeLeafVert 0 = tvLeaf2 := by
  apply Subtype.ext
  change exampleOTCLeaf72 (h72.sortedTreeLeaf 0).1 = .leaf2
  rw [sortedTreeLeaf_h72 0]; rfl

private theorem treeLeafVert_h72_1 : h72.treeLeafVert 1 = tvLeaf3 := by
  apply Subtype.ext
  change exampleOTCLeaf72 (h72.sortedTreeLeaf 1).1 = .leaf3
  rw [sortedTreeLeaf_h72 1]; rfl

private theorem treeLeafVert_h72_2 : h72.treeLeafVert 2 = tvLeaf4 := by
  apply Subtype.ext
  change exampleOTCLeaf72 (h72.sortedTreeLeaf 2).1 = .leaf4
  rw [sortedTreeLeaf_h72 2]; rfl

private theorem treeLeafVert_h72_3 : h72.treeLeafVert 3 = tvLeaf5 := by
  apply Subtype.ext
  change exampleOTCLeaf72 (h72.sortedTreeLeaf 3).1 = .leaf5
  rw [sortedTreeLeaf_h72 3]; rfl

private theorem treeLeafVert_h72_4 : h72.treeLeafVert 4 = tvLeaf7 := by
  apply Subtype.ext
  change exampleOTCLeaf72 (h72.sortedTreeLeaf 4).1 = .leaf7
  rw [sortedTreeLeaf_h72 4]; rfl

private theorem chain_rootVerts_eq_h72 {v : {u : ExampleOTCVert72 // h72.IsTreeVert u}}
    {L : List {u : ExampleOTCVert72 // h72.IsTreeVert u}}
    (hchain : L.IsChain h72.removedReticulationTree.Adj)
    (hhead : L.head? = some h72.treeRoot) (hlast : L.getLast? = some v) :
    h72.rootVerts v = L := by
  let eqv := arrowWalkEquiv h72.removedReticulationTree h72.treeRoot v
  let q := eqv.symm ⟨L, hchain, hhead, hlast⟩
  have heq : h72.rootWalk v = q := ((h72.uniqueArrowWalkFromTreeRoot v).uniq q).symm
  change (h72.rootWalk v).vertices = L
  rw [heq, ← arrowWalkEquiv_apply_coe (p := q)]
  exact congrArg Subtype.val (eqv.apply_symm_apply _)

private theorem fullInternalPath_h72_0 :
    h72.fullInternalPath 0 = [tvVc, tvVa, tvUd1, tvVf] := by
  have hrv : h72.rootVerts (h72.treeLeafVert 0) =
      [tvRoot, tvVc, tvVa, tvUd1, tvVf, tvLeaf2] := by
    refine chain_rootVerts_eq_h72 ?_ (congrArg some treeRoot_h72.symm)
      (by rw [treeLeafVert_h72_0]; rfl)
    simp only [List.isChain_cons_cons, IsOneComponentTreeChildDAG.removedReticulationTree_adj,
      List.IsChain.singleton, and_true]
    decide
  change ((h72.rootVerts (h72.treeLeafVert 0)).tail).dropLast = _
  rw [hrv]; rfl

private theorem fullInternalPath_h72_1 :
    h72.fullInternalPath 1 = [tvVc, tvVa, tvUb1, tvUb2] := by
  have hrv : h72.rootVerts (h72.treeLeafVert 1) =
      [tvRoot, tvVc, tvVa, tvUb1, tvUb2, tvLeaf3] := by
    refine chain_rootVerts_eq_h72 ?_ (congrArg some treeRoot_h72.symm)
      (by rw [treeLeafVert_h72_1]; rfl)
    simp only [List.isChain_cons_cons, IsOneComponentTreeChildDAG.removedReticulationTree_adj,
      List.IsChain.singleton, and_true]
    decide
  change ((h72.rootVerts (h72.treeLeafVert 1)).tail).dropLast = _
  rw [hrv]; rfl

private theorem fullInternalPath_h72_2 :
    h72.fullInternalPath 2 = [tvVc, tvUd2, tvVe] := by
  have hrv : h72.rootVerts (h72.treeLeafVert 2) =
      [tvRoot, tvVc, tvUd2, tvVe, tvLeaf4] := by
    refine chain_rootVerts_eq_h72 ?_ (congrArg some treeRoot_h72.symm)
      (by rw [treeLeafVert_h72_2]; rfl)
    simp only [List.isChain_cons_cons, IsOneComponentTreeChildDAG.removedReticulationTree_adj,
      List.IsChain.singleton, and_true]
    decide
  change ((h72.rootVerts (h72.treeLeafVert 2)).tail).dropLast = _
  rw [hrv]; rfl

private theorem fullInternalPath_h72_3 :
    h72.fullInternalPath 3 = [tvVc, tvUd2, tvVe] := by
  have hrv : h72.rootVerts (h72.treeLeafVert 3) =
      [tvRoot, tvVc, tvUd2, tvVe, tvLeaf5] := by
    refine chain_rootVerts_eq_h72 ?_ (congrArg some treeRoot_h72.symm)
      (by rw [treeLeafVert_h72_3]; rfl)
    simp only [List.isChain_cons_cons, IsOneComponentTreeChildDAG.removedReticulationTree_adj,
      List.IsChain.singleton, and_true]
    decide
  change ((h72.rootVerts (h72.treeLeafVert 3)).tail).dropLast = _
  rw [hrv]; rfl

private theorem fullInternalPath_h72_4 :
    h72.fullInternalPath 4 = [tvVc, tvVa, tvUd1, tvVf] := by
  have hrv : h72.rootVerts (h72.treeLeafVert 4) =
      [tvRoot, tvVc, tvVa, tvUd1, tvVf, tvLeaf7] := by
    refine chain_rootVerts_eq_h72 ?_ (congrArg some treeRoot_h72.symm)
      (by rw [treeLeafVert_h72_4]; rfl)
    simp only [List.isChain_cons_cons, IsOneComponentTreeChildDAG.removedReticulationTree_adj,
      List.IsChain.singleton, and_true]
    decide
  change ((h72.rootVerts (h72.treeLeafVert 4)).tail).dropLast = _
  rw [hrv]; rfl

private theorem mem_coveredBefore_1_iff (v : {u : ExampleOTCVert72 // h72.IsTreeVert u}) :
    v ∈ h72.coveredBefore 1 ↔ v.1 ∈ ([.v_c, .v_a, .u_d1, .v_f] : List ExampleOTCVert72) := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have hj0 : j = 0 := by fin_cases j <;> first | rfl | exact absurd hj (by decide)
    rw [hj0, fullInternalPath_h72_0] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
      tvVc, tvVa, tvUd1, tvVf, tvOf] at hv ⊢
    exact hv
  · intro hv
    refine ⟨0, by decide, ?_⟩
    rw [fullInternalPath_h72_0]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
      tvVc, tvVa, tvUd1, tvVf, tvOf] at hv ⊢
    exact hv

private theorem mem_coveredBefore_2_iff (v : {u : ExampleOTCVert72 // h72.IsTreeVert u}) :
    v ∈ h72.coveredBefore 2 ↔
      v.1 ∈ ([.v_c, .v_a, .u_d1, .v_f, .u_b1, .u_b2] : List ExampleOTCVert72) := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have hj' : j = 0 ∨ j = 1 := by
      fin_cases j <;> first | exact .inl rfl | exact .inr rfl | exact absurd hj (by decide)
    rcases hj' with rfl | rfl
    · rw [fullInternalPath_h72_0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvVa, tvUd1, tvVf, tvOf] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
    · rw [fullInternalPath_h72_1] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvVa, tvUb1, tvUb2, tvOf] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
  · intro hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVc, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVa, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvUd1, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVf, tvOf, h]⟩
    · exact ⟨1, by decide, by rw [fullInternalPath_h72_1]; simp [Subtype.ext_iff, tvUb1, tvOf, h]⟩
    · exact ⟨1, by decide, by rw [fullInternalPath_h72_1]; simp [Subtype.ext_iff, tvUb2, tvOf, h]⟩

private theorem mem_coveredBefore_3_iff (v : {u : ExampleOTCVert72 // h72.IsTreeVert u}) :
    v ∈ h72.coveredBefore 3 ↔
      v.1 ∈ ([.v_c, .v_a, .u_d1, .v_f, .u_b1, .u_b2, .u_d2, .v_e] : List ExampleOTCVert72) := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j <;> first
        | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
        | exact absurd hj (by decide)
    rcases hj' with rfl | rfl | rfl
    · rw [fullInternalPath_h72_0] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvVa, tvUd1, tvVf, tvOf] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
    · rw [fullInternalPath_h72_1] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvVa, tvUb1, tvUb2, tvOf] at hv ⊢
      rcases hv with h | h | h | h <;> simp [h]
    · rw [fullInternalPath_h72_2] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvUd2, tvVe, tvOf] at hv ⊢
      rcases hv with h | h | h <;> simp [h]
  · intro hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVc, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVa, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvUd1, tvOf, h]⟩
    · exact ⟨0, by decide, by rw [fullInternalPath_h72_0]; simp [Subtype.ext_iff, tvVf, tvOf, h]⟩
    · exact ⟨1, by decide, by rw [fullInternalPath_h72_1]; simp [Subtype.ext_iff, tvUb1, tvOf, h]⟩
    · exact ⟨1, by decide, by rw [fullInternalPath_h72_1]; simp [Subtype.ext_iff, tvUb2, tvOf, h]⟩
    · exact ⟨2, by decide, by rw [fullInternalPath_h72_2]; simp [Subtype.ext_iff, tvUd2, tvOf, h]⟩
    · exact ⟨2, by decide, by rw [fullInternalPath_h72_2]; simp [Subtype.ext_iff, tvVe, tvOf, h]⟩

private theorem mem_coveredBefore_4_iff (v : {u : ExampleOTCVert72 // h72.IsTreeVert u}) :
    v ∈ h72.coveredBefore 4 ↔
      v.1 ∈ ([.v_c, .v_a, .u_d1, .v_f, .u_b1, .u_b2, .u_d2, .v_e] : List ExampleOTCVert72) := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      fin_cases j <;> first
        | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
        | exact .inr (.inr (.inr rfl)) | exact absurd hj (by decide)
    rcases hj' with rfl | rfl | rfl | rfl
    · exact (mem_coveredBefore_3_iff v).mp ⟨0, by decide, hv⟩
    · exact (mem_coveredBefore_3_iff v).mp ⟨1, by decide, hv⟩
    · exact (mem_coveredBefore_3_iff v).mp ⟨2, by decide, hv⟩
    · rw [fullInternalPath_h72_3] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff,
        tvVc, tvUd2, tvVe, tvOf] at hv ⊢
      rcases hv with h | h | h <;> simp [h]
  · intro hv
    obtain ⟨j, hj, hvj⟩ := (mem_coveredBefore_3_iff v).mpr hv
    exact ⟨j, lt_trans hj (by decide), hvj⟩

private theorem junction_h72_1 : h72.junction 1 (by decide) = tvVa := by
  classical
  change ((h72.fullInternalPath 1).filter (fun v ↦ v ∈ h72.coveredBefore 1)).getLast _ = tvVa
  have hfilt : (h72.fullInternalPath 1).filter (fun v ↦ decide (v ∈ h72.coveredBefore 1)) =
      [tvVc, tvVa] := by
    rw [fullInternalPath_h72_1]
    simp only [List.filter_cons, mem_coveredBefore_1_iff]
    norm_num
    rfl
  simp_rw [hfilt]
  rfl

private theorem junction_h72_2 : h72.junction 2 (by decide) = tvVc := by
  classical
  change ((h72.fullInternalPath 2).filter (fun v ↦ v ∈ h72.coveredBefore 2)).getLast _ = tvVc
  have hfilt : (h72.fullInternalPath 2).filter (fun v ↦ decide (v ∈ h72.coveredBefore 2)) =
      [tvVc] := by
    rw [fullInternalPath_h72_2]
    simp only [List.filter_cons, mem_coveredBefore_2_iff]
    norm_num
    rfl
  simp_rw [hfilt]
  rfl

private theorem junction_h72_3 : h72.junction 3 (by decide) = tvVe := by
  classical
  change ((h72.fullInternalPath 3).filter (fun v ↦ v ∈ h72.coveredBefore 3)).getLast _ = tvVe
  have hfilt : (h72.fullInternalPath 3).filter (fun v ↦ decide (v ∈ h72.coveredBefore 3)) =
      [tvVc, tvUd2, tvVe] := by
    rw [fullInternalPath_h72_3]
    simp only [List.filter_cons, mem_coveredBefore_3_iff]
    norm_num
    rfl
  simp_rw [hfilt]
  rfl

private theorem junction_h72_4 : h72.junction 4 (by decide) = tvVf := by
  classical
  change ((h72.fullInternalPath 4).filter (fun v ↦ v ∈ h72.coveredBefore 4)).getLast _ = tvVf
  have hfilt : (h72.fullInternalPath 4).filter (fun v ↦ decide (v ∈ h72.coveredBefore 4)) =
      [tvVc, tvVa, tvUd1, tvVf] := by
    rw [fullInternalPath_h72_4]
    simp only [List.filter_cons, mem_coveredBefore_4_iff]
    norm_num
    rfl
  simp_rw [hfilt]
  rfl

private theorem indexedPath_h72_0 : h72.indexedPath 0 = [tvVc, tvVa, tvUd1, tvVf] := by
  rw [h72.indexedPath_of_eq_zero rfl, fullInternalPath_h72_0]

private theorem indexedPath_h72_1 : h72.indexedPath 1 = [tvVa, tvUb1, tvUb2] := by
  classical
  change dite (0 < (1 : Fin 5).1) _ _ = _
  rw [dite_eq_left (by decide), junction_h72_1, fullInternalPath_h72_1]
  simp only [List.filter_cons, mem_coveredBefore_1_iff]
  norm_num
  rfl

private theorem indexedPath_h72_2 : h72.indexedPath 2 = [tvVc, tvUd2, tvVe] := by
  classical
  change dite (0 < (2 : Fin 5).1) _ _ = _
  rw [dite_eq_left (by decide), junction_h72_2, fullInternalPath_h72_2]
  simp only [List.filter_cons, mem_coveredBefore_2_iff]
  norm_num
  rfl

private theorem indexedPath_h72_3 : h72.indexedPath 3 = [tvVe] := by
  classical
  change dite (0 < (3 : Fin 5).1) _ _ = _
  rw [dite_eq_left (by decide), junction_h72_3, fullInternalPath_h72_3]
  simp only [List.filter_cons, mem_coveredBefore_3_iff]
  norm_num
  rfl

private theorem indexedPath_h72_4 : h72.indexedPath 4 = [tvVf] := by
  classical
  change dite (0 < (4 : Fin 5).1) _ _ = _
  rw [dite_eq_left (by decide), junction_h72_4, fullInternalPath_h72_4]
  simp only [List.filter_cons, mem_coveredBefore_4_iff]
  norm_num
  rfl

private theorem nodeLabel_retParent (u : {v : ExampleOTCVert72 // h72.IsTreeVert v})
    (r : ExampleOTCVert72) (hr : IsReticulationNode exampleOTCDAG72 r)
    (hur : exampleOTCDAG72.Adj u.1 r) (x : Finset.Icc 1 7)
    (hrx : exampleOTCDAG72.Adj r (exampleOTCLeaf72 x)) :
    h72.nodeLabel u = x.1 := by
  have hp : IsReticulationParent exampleOTCDAG72 u.1 := ⟨r, hr, hur⟩
  rw [h72.nodeLabel_of_isReticulationParent hp, h72.retParentLabel_def]
  have hrc : h72.retChild ⟨u.1, hp⟩ = ⟨r, hr⟩ := (h72.retChild_eq_iff).mpr hur
  have hrl : h72.retLeaf ⟨r, hr⟩ = x := (h72.retLeaf_eq_iff).mpr hrx
  rw [hrc, hrl]

private theorem nodeLabel_tvVc : h72.nodeLabel tvVc = 4 := by
  rw [← junction_h72_2, h72.nodeLabel_junction, sortedTreeLeaf_h72 2]; rfl

private theorem nodeLabel_tvVa : h72.nodeLabel tvVa = 3 := by
  rw [← junction_h72_1, h72.nodeLabel_junction, sortedTreeLeaf_h72 1]; rfl

private theorem nodeLabel_tvVe : h72.nodeLabel tvVe = 5 := by
  rw [← junction_h72_3, h72.nodeLabel_junction, sortedTreeLeaf_h72 3]; rfl

private theorem nodeLabel_tvVf : h72.nodeLabel tvVf = 7 := by
  rw [← junction_h72_4, h72.nodeLabel_junction, sortedTreeLeaf_h72 4]; rfl

private theorem nodeLabel_tvUd1 : h72.nodeLabel tvUd1 = 1 :=
  nodeLabel_retParent tvUd1 .r_d (by decide) (by decide) ⟨1, by decide⟩ (by decide)

private theorem nodeLabel_tvUd2 : h72.nodeLabel tvUd2 = 1 :=
  nodeLabel_retParent tvUd2 .r_d (by decide) (by decide) ⟨1, by decide⟩ (by decide)

private theorem nodeLabel_tvUb1 : h72.nodeLabel tvUb1 = 6 :=
  nodeLabel_retParent tvUb1 .r_b (by decide) (by decide) ⟨6, by decide⟩ (by decide)

private theorem nodeLabel_tvUb2 : h72.nodeLabel tvUb2 = 6 :=
  nodeLabel_retParent tvUb2 .r_b (by decide) (by decide) ⟨6, by decide⟩ (by decide)

end Example72Computation

/-- Evaluating `rawPathWord` on the Figure 1(a) DAG `isOneComponentTreeChildDAG_exampleOTCDAG72`
recovers `exampleRawPathWord72` (`[4, 3, 1, 7, 3, 6, 6, 4, 1, 5, 5, 7]`). -/
theorem rawPathWord_exampleOTCDAG72 :
    isOneComponentTreeChildDAG_exampleOTCDAG72.rawPathWord = exampleRawPathWord72 := by
  unfold IsOneComponentTreeChildDAG.rawPathWord IsOneComponentTreeChildDAG.allIndexedPathVerts
  rw [show List.finRange 5 = [0, 1, 2, 3, 4] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, indexedPath_h72_0,
    indexedPath_h72_1, indexedPath_h72_2, indexedPath_h72_3, indexedPath_h72_4, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, nodeLabel_tvVc, nodeLabel_tvVa, nodeLabel_tvUd1,
    nodeLabel_tvVf, nodeLabel_tvUb1, nodeLabel_tvUb2, nodeLabel_tvUd2, nodeLabel_tvVe]
  rfl

/-- Evaluating `rawUnaryFinset` on `isOneComponentTreeChildDAG_exampleOTCDAG72` recovers
`exampleRawUnarySet72` (`{1, 6}`). -/
theorem rawUnaryFinset_exampleOTCDAG72 :
    isOneComponentTreeChildDAG_exampleOTCDAG72.rawUnaryFinset = exampleRawUnarySet72 := by
  unfold IsOneComponentTreeChildDAG.rawUnaryFinset
  rw [retLeafFinset_h72]
  decide

/-- Evaluating `forwardMap` on the Figure 1(a) network `exampleOTCNetwork72` gives
`(exampleHWord62, exampleKTuple72)` (`cadfabbacdbeef` and `(6, 1)`), matching Section 2,
line 168 of `arXiv:2110.03842v1`. -/
theorem forwardMap_exampleOTCNetwork72 :
    forwardMap exampleOTCNetwork72 = (exampleHWord62, exampleKTuple72) := by
  unfold exampleOTCNetwork72
  rw [forwardMap_ofDAG]
  have hcw : h72.forwardCWord = ⟨exampleWord60, isCWord_exampleWord60⟩ := by
    ext1
    change canonicalSecondOccRename 6 h72.rawPathWord = exampleWord60
    rw [rawPathWord_exampleOTCDAG72]
    decide
  have hsub : h72.forwardUnarySubset = ⟨exampleSet62, by decide⟩ := by
    ext1; ext a
    rw [h72.mem_forwardUnarySubset_iff, rawPathWord_exampleOTCDAG72,
      rawUnaryFinset_exampleOTCDAG72]
    revert a; decide
  have hhword : h72.forwardHWord = exampleHWord62 := by
    apply (hWordEquivCWordZeroProdPowersetCard 6 2).injective
    rw [h72.hWordEquiv_forwardHWord, hcw, hsub]
    ext1 <;> ext1
    · exact hWordEquiv_exampleHWord62.1.symm
    · exact hWordEquiv_exampleHWord62.2.symm
  have hktup : h72.forwardKTuple = exampleKTuple72 := by
    have hidxS : h72.rawSecondOccIdxFinset = ({6, 8} : Finset ℕ) := by
      rw [IsOneComponentTreeChildDAG.rawSecondOccIdxFinset, rawUnaryFinset_exampleOTCDAG72,
        rawPathWord_exampleOTCDAG72]
      decide
    let seq : Fin 2 → ℕ := ![6, 8]
    have hemb :
        (h72.rawSecondOccIdxFinset.orderEmbOfFin h72.card_rawSecondOccIdxFinset : Fin 2 → ℕ) =
          seq := by
      refine strictMono_fin_eq_of_image
        (h72.rawSecondOccIdxFinset.orderEmbOfFin h72.card_rawSecondOccIdxFinset).strictMono
        (by decide) fun idx ↦ ?_
      have h1 : (∃ r : Fin 2,
          h72.rawSecondOccIdxFinset.orderEmbOfFin h72.card_rawSecondOccIdxFinset r = idx) ↔
          idx ∈ h72.rawSecondOccIdxFinset := by
        refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem _ _ r, fun hidx ↦ ?_⟩
        let iso := h72.rawSecondOccIdxFinset.orderIsoOfFin h72.card_rawSecondOccIdxFinset
        refine ⟨iso.symm ⟨idx, hidx⟩, ?_⟩
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val (iso.apply_symm_apply ⟨idx, hidx⟩)
      rw [h1, hidxS]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue,
        IsEmpty.exists_iff, or_false, seq, Matrix.cons_val_zero, Matrix.cons_val_succ, eq_comm]
    ext j
    have hidx_j : (h72.rawSecondOccIdxFinset.orderEmbOfFin
        h72.card_rawSecondOccIdxFinset) j = seq j := congrFun hemb j
    have hopt : some (h72.forwardKTuple j).1 = some (exampleKTuple72 j).1 := by
      have h1 : some (h72.forwardKTuple j).1 =
          h72.rawPathWord[(h72.rawSecondOccIdxFinset.orderEmbOfFin
            h72.card_rawSecondOccIdxFinset) j]? :=
        (List.getElem?_eq_getElem _).symm
      rw [h1, rawPathWord_exampleOTCDAG72, hidx_j]
      fin_cases j <;> rfl
    exact Option.some.inj hopt
  exact Prod.ext hhword hktup

/-- Applying `inverseMap` to `(exampleHWord62, exampleKTuple72)` recovers `exampleOTCNetwork72`
(Section 2, Figure 3(b) and line 193 of `arXiv:2110.03842v1`). -/
theorem inverseMap_example72 :
    inverseMap (by decide : 2 < 7) (exampleHWord62, exampleKTuple72) = exampleOTCNetwork72 := by
  rw [← forwardMap_exampleOTCNetwork72, inverseMap_forwardMap]

/-- Splitting `exampleWord60` ($cadfabbcdeef \in \mathcal{C}_{6,0}$) at the second occurrences
of $B = \{0, 2, 4, 5\}$ recovers `exampleSubwords72` (`cadf, abb, cde, e, f`, Section 2,
line 181). -/
theorem splitSubword_exampleWord60 :
    (List.ofFn (splitSubword exampleWord60 exampleSet62
        (by decide : exampleSet62.card = 2))).map (List.map Fin.val) =
      exampleSubwords72 := by
  let hcard : exampleSet62.card = 2 := by decide
  let seq : Fin 4 → Fin 6 := ![0, 2, 4, 5]
  have hemb : (compOrderEmb exampleSet62 hcard : Fin 4 → Fin 6) = seq := by
    refine strictMono_fin_eq_of_image (compOrderEmb exampleSet62 hcard).strictMono
      (by decide) fun x ↦ ?_
    have h1 : (∃ i : Fin 4, compOrderEmb exampleSet62 hcard i = x) ↔
        x ∈ Finset.univ \ exampleSet62 := by
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem _ _ i, fun hx ↦ ?_⟩
      let iso := (Finset.univ \ exampleSet62).orderIsoOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hcard])
      refine ⟨iso.symm ⟨x, hx⟩, ?_⟩
      rw [compOrderEmb, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    rw [h1]
    clear h1
    fin_cases x <;> decide
  have hcut0 : splitCutPos exampleWord60 exampleSet62 hcard 0 = 0 := rfl
  have hcut1 : splitCutPos exampleWord60 exampleSet62 hcard 1 = 4 := by
    have hs : splitCutPos exampleWord60 exampleSet62 hcard 1 = secondOccIdx exampleWord60 0 := by
      simp only [splitCutPos, Nat.one_ne_zero, ↓reduceIte,
        dite_eq_left (by decide : 1 - 1 < 6 - 2)]
      exact congrArg (secondOccIdx exampleWord60) (congrFun hemb 0)
    rw [hs]; decide
  have hcut2 : splitCutPos exampleWord60 exampleSet62 hcard 2 = 7 := by
    have hs : splitCutPos exampleWord60 exampleSet62 hcard 2 = secondOccIdx exampleWord60 2 := by
      simp only [splitCutPos, OfNat.ofNat_ne_zero, ↓reduceIte,
        dite_eq_left (by decide : 2 - 1 < 6 - 2)]
      exact congrArg (secondOccIdx exampleWord60) (congrFun hemb 1)
    rw [hs]; decide
  have hcut3 : splitCutPos exampleWord60 exampleSet62 hcard 3 = 10 := by
    have hs : splitCutPos exampleWord60 exampleSet62 hcard 3 = secondOccIdx exampleWord60 4 := by
      simp only [splitCutPos, OfNat.ofNat_ne_zero, ↓reduceIte,
        dite_eq_left (by decide : 3 - 1 < 6 - 2)]
      exact congrArg (secondOccIdx exampleWord60) (congrFun hemb 2)
    rw [hs]; decide
  have hcut4 : splitCutPos exampleWord60 exampleSet62 hcard 4 = 11 := by
    have hs : splitCutPos exampleWord60 exampleSet62 hcard 4 = secondOccIdx exampleWord60 5 := by
      simp only [splitCutPos, OfNat.ofNat_ne_zero, ↓reduceIte,
        dite_eq_left (by decide : 4 - 1 < 6 - 2)]
      exact congrArg (secondOccIdx exampleWord60) (congrFun hemb 3)
    rw [hs]; decide
  have hcut5 : splitCutPos exampleWord60 exampleSet62 hcard 5 = 12 := rfl
  change (List.ofFn (splitSubword exampleWord60 exampleSet62 hcard)).map (List.map Fin.val) =
    exampleSubwords72
  simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, splitSubword,
    Fin.val_zero, Fin.val_succ, hcut0, hcut1, hcut2, hcut3, hcut4, hcut5]
  decide

/-! ### Section 2: Section 3 Bijection Comparisons ($k = 0$ and $k = n - 1$) -/

/-- At $k = 0$, the tuple component of `forwardMap N` is canonically trivial (`default`). -/
theorem forwardMap_zero_snd {n : ℕ} (N : OneComponentTreeChildNetwork n 0) :
    (forwardMap N).2 = default :=
  Unique.eq_default _

/-- At $k = 0$, `forwardMap` coincides with the Pons--Batle word bijection
`treeChildNetworkZeroEquivCWordZero` (Section 3, line 237 of `arXiv:2110.03842v1`). -/
theorem forwardMap_zero_fst_eq_treeChildNetworkZeroEquivCWordZero {n : ℕ} (hn : 1 ≤ n)
    (N : OneComponentTreeChildNetwork n 0) :
    hWordZeroEquivCWordZero (n - 1) (forwardMap N).1 =
      treeChildNetworkZeroEquivCWordZero hn N.toTreeChildNetwork := by
  rw [treeChildNetworkZeroEquivCWordZero_apply]
  have hsymm :
      (oneComponentTreeChildNetworkZeroEquiv n).symm N.toTreeChildNetwork = N :=
    (oneComponentTreeChildNetworkZeroEquiv n).left_inv N
  rw [hsymm, oneComponentTreeChildNetworkEquiv_apply]

/-- **Section 3 maximal-reticulation characterization (line 237)**: in the word
`(forwardMap N).1` arising from any OTC with $n = m + 1$ leaves and $k = m$ reticulations, the
third occurrence of every letter $j \in \mathrm{Fin}\ m$ appears immediately after its second
occurrence. -/
theorem forwardMap_max_reticulations_adjacent {m : ℕ}
    (N : OneComponentTreeChildNetwork (m + 1) m) (j : Fin m) :
    ∃ p s : List (Fin m), (forwardMap N).1.1 = p ++ [j, j] ++ s ∧ (p ++ [j]).count j = 2 :=
  (forwardMap N).1.exists_adjacent_second_third j

/-- Placing all third occurrences at the end of `w₀ : CWord m 0` (`w₀ ++ List.finRange m`) produces
a valid word in $\mathcal{C}_{m, m}$. -/
theorem isCWord_append_finRange {m : ℕ} {w₀ : List (Fin m)} (hw₀ : IsCWord m 0 w₀) :
    IsCWord m m (w₀ ++ List.finRange m) := by
  have hcnt : ∀ a : Fin m, (w₀ ++ List.finRange m).count a = 3 := fun a ↦ by
    rw [List.count_append, (isCWord_zero_iff.mp hw₀).1 a, List.count_finRange]
  refine ⟨?_, ?_, fun p hp i j hij ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun a : Fin m ↦ (w₀ ++ List.finRange m).count a = 3) =
        Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hcnt a
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  · have hfilt : (Finset.univ.filter fun a : Fin m ↦ (w₀ ++ List.finRange m).count a = 2) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro a _; rw [hcnt a]; decide
    rw [hfilt, Finset.card_empty, Nat.sub_self]
  · by_cases hlen : p.length ≤ w₀.length
    · have hp0 : p <+: w₀ := prefix_of_prefix_length_le hp ⟨List.finRange m, rfl⟩ hlen
      exact hw₀.2.2 p hp0 i j hij
    · have hw₀p : w₀ <+: p := prefix_of_prefix_length_le ⟨List.finRange m, rfl⟩ hp (by omega)
      rcases hw₀p with ⟨s, hs⟩
      subst hs
      have hsp : s <+: List.finRange m := by
        obtain ⟨u, hu⟩ := hp
        exact ⟨u, (List.append_right_inj w₀).mp (by simpa [List.append_assoc] using hu)⟩
      have hc0 : ∀ x : Fin m, s.count x ≤ 1 := fun x ↦
        (hsp.count_le x).trans (by rw [List.count_finRange])
      have hi_ge : 2 ≤ (w₀ ++ s).count i := by
        rw [List.count_append, (isCWord_zero_iff.mp hw₀).1 i]; omega
      right
      rw [List.count_append, List.count_append, (isCWord_zero_iff.mp hw₀).1 i,
        (isCWord_zero_iff.mp hw₀).1 j]
      by_cases hj : j ∈ s
      · obtain ⟨t, ht⟩ := hsp
        obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hj
        have hopt_j : some j = (List.finRange m)[idx]? := by
          rw [← ht, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, hval]
        have hidx_len : idx < (List.finRange m).length := by
          rw [← ht, List.length_append]; omega
        rw [List.getElem?_eq_getElem hidx_len, List.getElem_finRange, Option.some.injEq] at hopt_j
        have hjs_lt : j.1 < s.length := by
          have := congrArg Fin.val hopt_j; dsimp at this; rw [this]; exact hidx
        have his_lt : i.1 < s.length := lt_trans (Fin.lt_def.mp hij) hjs_lt
        have hi_mem : i ∈ s := by
          have hilen : i.1 < (List.finRange m).length := by simp
          have hopt_i : some (s[i.1]'his_lt) = some i := by
            calc some (s[i.1]'his_lt)
                = (s ++ t)[i.1]? := by
                  rw [List.getElem?_append_left his_lt, List.getElem?_eq_getElem his_lt]
              _ = (List.finRange m)[i.1]? := by rw [ht]
              _ = some i := by
                  rw [List.getElem?_eq_getElem hilen, List.getElem_finRange]
                  rfl
          exact (Option.some.inj hopt_i) ▸ List.getElem_mem his_lt
        have hsi : s.count i = 1 :=
          Nat.le_antisymm (hc0 i) (List.count_pos_iff.mpr hi_mem)
        have hsj : s.count j = 1 :=
          Nat.le_antisymm (hc0 j) (List.count_pos_iff.mpr hj)
        rw [hsi, hsj]
      · rw [List.count_eq_zero.mpr hj]; omega

/-- For $m \ge 2$ ($n \ge 3$), grouping all third occurrences at the end yields a word in
$\mathcal{C}_{m, m} \setminus \mathcal{H}_{m, m}$, proving the Section 3 distinction between
Theorem 1 and the maximal-reticulation bijection of Fuchs--Yu--Zhang (line 237). -/
theorem not_isHWord_append_finRange {m : ℕ} (hm : 2 ≤ m) {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) : ¬ IsHWord m m (w₀ ++ List.finRange m) := by
  intro hh
  let a : Fin m := ⟨m - 2, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  let pref : List (Fin m) := (List.finRange (m - 2)).map (Fin.castLE (by omega))
  have hfin : List.finRange m = pref ++ [a, b] := by
    refine List.ext_getElem (by simp [pref]; omega) fun idx hi₁ hi₂ ↦ ?_
    simp only [List.getElem_finRange]
    by_cases h1 : idx < m - 2
    · rw [List.getElem_append_left (by simp [pref, h1]), List.getElem_map, List.getElem_finRange]
      rfl
    · have hlen_pref : pref.length = m - 2 := by simp [pref]
      have hi_lt : idx < m := by simpa using hi₁
      have hopt : (pref ++ [a, b])[idx]? = some (if idx = m - 2 then a else b) := by
        rw [List.getElem?_append_right (by omega), hlen_pref]
        rcases show idx = m - 2 ∨ idx = m - 1 by omega with rfl | rfl
        · simp
        · have : m - 1 - (m - 2) = 1 := by omega
          simp [this, show m - 1 ≠ m - 2 by omega]
      rw [List.getElem?_eq_getElem hi₂, Option.some.injEq] at hopt
      rw [hopt]
      apply Fin.ext
      rcases show idx = m - 2 ∨ idx = m - 1 by omega with rfl | rfl
      · simp [a]
      · simp [b, show m - 1 ≠ m - 2 by omega]
  let p := w₀ ++ pref
  have hpref : p ++ [a, b] <+: w₀ ++ List.finRange m := by
    rw [hfin]; simp only [p, List.append_assoc]; exact List.prefix_rfl
  have hb_pref : b ∉ pref := by
    simp only [pref, List.mem_map, List.mem_finRange, true_and, not_exists, Fin.ext_iff,
      Fin.val_castLE]
    intro x hxb
    have : x.1 < m - 2 := x.2
    simp only [b] at hxb
    omega
  have ha_pref : a ∉ pref := by
    simp only [pref, List.mem_map, List.mem_finRange, true_and, not_exists, Fin.ext_iff,
      Fin.val_castLE]
    intro x hxa
    have : x.1 < m - 2 := x.2
    simp only [a] at hxa
    omega
  have hb3 : (p ++ [a, b]).count b = 3 := by
    have hab : a ≠ b := by simp [Fin.ext_iff, a, b]; omega
    simp only [p, List.append_assoc, List.count_append, (isCWord_zero_iff.mp hw₀).1 b,
      List.count_eq_zero.mpr hb_pref, List.count_cons, beq_iff_eq, hab, ↓reduceIte,
      List.count_nil]
  have ha2 := hh.2 p a b hpref hb3
  have ha3 : (p ++ [a]).count a = 3 := by
    simp only [p, List.append_assoc, List.count_append, (isCWord_zero_iff.mp hw₀).1 a,
      List.count_eq_zero.mpr ha_pref, List.count_singleton_self]
  omega

/-- No word of the form `w₀ ++ List.finRange m` ($m \ge 2$) arises in the first projection of
`forwardMap` on `OneComponentTreeChildNetwork (m + 1) m`. -/
theorem append_finRange_not_mem_range_forwardMap {m : ℕ} (hm : 2 ≤ m) {w₀ : List (Fin m)}
    (hw₀ : IsCWord m 0 w₀) :
    w₀ ++ List.finRange m ∉
      Set.range (fun N : OneComponentTreeChildNetwork (m + 1) m ↦ (forwardMap N).1.1) := by
  rintro ⟨N, hN⟩
  exact not_isHWord_append_finRange hm hw₀ (hN ▸ (forwardMap N).1.2)

/-- Concrete separation $\mathcal{H}_{2, 2} \subsetneq \mathcal{C}_{2, 2}$ at $n = 3, k = 2$:
the word `[0, 1, 0, 1, 0, 1]` belongs to `CWord 2 2` but not `IsHWord 2 2`. -/
theorem exists_cWord_self_not_isHWord : ∃ w : CWord 2 2, ¬ IsHWord 2 2 w.1 :=
  ⟨⟨[0, 1, 0, 1, 0, 1], by decide⟩, by decide⟩

end Papers.arxiv_2110_03842
