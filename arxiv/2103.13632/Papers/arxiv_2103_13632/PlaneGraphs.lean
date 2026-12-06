module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.PlaneGraph
public import Papers.arxiv_2103_13632.CycleCounting
public import Papers.arxiv_2103_13632.MixedGraphs

import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Ring

/-!
# Switching Class Sizes of Mixed Plane Graphs

This module formalizes the plane-graph switching-equivalence characterization and exact
switching-class counting theorems from Section 4 (`main.tex:553-598, 692-709`) of Monu Kadyan and
Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of mixed graphs*
(`arXiv:2103.13632`), under standard Lean axioms:

- **Shared inner-face edge sets and gains (`main.tex:555-563`)**: `innerEdgeCard` ($n_{pq}$),
  `dartGain`, and `sharedInnerGain` ($\zeta_{G^\phi}(E_{pq})$), with conjugation symmetry,
  fourth-root membership, and inner-face walk factorization.
- **Inner-face characterization of switching equivalence (`main.tex:559-567`)**: two mixed
  orientations on a 2-connected plane graph are switching equivalent if and only if they have the
  same gain on every inner face walk.
- **Admissible face-gain matrices (`main.tex:569-598`)**: `IsPlaneGainMatrix` ($\Gamma_G(y)$),
  `PlaneGainMatrices`, `faceGainVec`, `planeGainMap` ($T : [G^\phi] \to \Gamma_G(y)$), and
  surjectivity `planeGainMap_surjective`.
- **Main counting theorems (`main.tex:692-709`)**: Theorem 4.8 (`card_switchingClass_planeGraph`)
  giving the exact formula for `|[G^\phi]|`, and `card_switchingClasses_planeGraph` equating
  `|\Omega_{\mathcal{M}}(G)|` with the number of fourth-root vectors `y` having nonempty
  $\Gamma_G(y)$.

## Main declarations

- `Papers.arxiv_2103_13632.innerEdgeCard`, `Papers.arxiv_2103_13632.dartGain`,
  `Papers.arxiv_2103_13632.sharedInnerGain`, `Papers.arxiv_2103_13632.faceGainVec`.
- `Papers.arxiv_2103_13632.MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk`.
- `Papers.arxiv_2103_13632.IsPlaneGainMatrix`, `Papers.arxiv_2103_13632.PlaneGainMatrices`,
  `Papers.arxiv_2103_13632.planeGainMap`,
  `Papers.arxiv_2103_13632.planeGainMap_surjective`.
- `Papers.arxiv_2103_13632.card_fiber_planeGainMap`,
  `Papers.arxiv_2103_13632.card_switchingClass_planeGraph`,
  `Papers.arxiv_2103_13632.card_switchingClasses_planeGraph`.

## Source correspondence

- Shared inner-face edge gains (`main.tex:555-563`): `innerEdgeCard`, `dartGain`,
  `sharedInnerGain`, `sharedInnerGain_symm`, `prod_sharedInnerGain_eq_walkGain`.
- Inner-face switching criterion (`main.tex:559-567`):
  `MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk`.
- Admissible face-gain matrices & surjectivity (`main.tex:569-598`): `IsPlaneGainMatrix`,
  `PlaneGainMatrices`, `faceGainVec`, `planeGainMap`, `planeGainMap_surjective`.
- Theorem 4.8 (`main.tex:692-700`): `card_switchingClass_planeGraph`.
- Counting switching classes (`main.tex:702-709`): `card_switchingClasses_planeGraph`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph
open Complex Matrix
open scoped Finset

section SharedInnerGains

variable {V : Type*} {G : SimpleGraph V}

/-- The cardinality `n_{pq} = |E_{pq}|` of the edge set shared by inner faces `p` and `q` (or
lying only on `p` when `p = q`). -/
@[expose] noncomputable def innerEdgeCard (P : G.PlaneGraph) (p q : P.InnerFace) : ℕ :=
  Nat.card (P.sharedInnerEdges p q)

theorem innerEdgeCard_def (P : G.PlaneGraph) (p q : P.InnerFace) :
    innerEdgeCard P p q = Nat.card (P.sharedInnerEdges p q) := rfl

/-- Shared inner-face edge cardinalities are symmetric: `n_{pq} = n_{qp}`. -/
theorem innerEdgeCard_comm (P : G.PlaneGraph) (p q : P.InnerFace) :
    innerEdgeCard P p q = innerEdgeCard P q p := by
  rw [innerEdgeCard_def, innerEdgeCard_def, P.sharedInnerEdges_comm]

/-- The finite set of darts in `P.sharedInnerDarts p q`. -/
@[expose] noncomputable def sharedInnerDartFinset (P : G.PlaneGraph) (p q : P.InnerFace) :
    Finset G.Dart := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  exact (P.sharedInnerDarts p q).toFinset

theorem sharedInnerDartFinset_def (P : G.PlaneGraph) (p q : P.InnerFace) :
    sharedInnerDartFinset P p q = by
      classical
      let _ : Finite G.Dart := P.finite_dart
      let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
      exact (P.sharedInnerDarts p q).toFinset := rfl

@[simp, grind =]
theorem mem_sharedInnerDartFinset_iff (P : G.PlaneGraph) (p q : P.InnerFace) (d : G.Dart) :
    d ∈ sharedInnerDartFinset P p q ↔ d ∈ P.sharedInnerDarts p q := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  change d ∈ (P.sharedInnerDarts p q).toFinset ↔ d ∈ P.sharedInnerDarts p q
  exact Set.mem_toFinset

/-- The finite set of edges in `P.sharedInnerEdges p q`. -/
@[expose] noncomputable def sharedInnerEdgeFinset (P : G.PlaneGraph) (p q : P.InnerFace) :
    Finset (Sym2 V) := by
  classical
  exact (sharedInnerDartFinset P p q).image Dart.edge

theorem sharedInnerEdgeFinset_def (P : G.PlaneGraph) (p q : P.InnerFace) :
    sharedInnerEdgeFinset P p q = by
      classical
      exact (sharedInnerDartFinset P p q).image Dart.edge := rfl

@[simp, grind =]
theorem mem_sharedInnerEdgeFinset_iff (P : G.PlaneGraph) (p q : P.InnerFace) (e : Sym2 V) :
    e ∈ sharedInnerEdgeFinset P p q ↔ e ∈ P.sharedInnerEdges p q := by
  classical
  rw [sharedInnerEdgeFinset_def, Finset.mem_image, ← P.image_edge_sharedInnerDarts p q]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (mem_sharedInnerDartFinset_iff P p q d).mp hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, (mem_sharedInnerDartFinset_iff P p q d).mpr hd, rfl⟩

/-- The cardinality of `sharedInnerDartFinset P p q` equals `innerEdgeCard P p q` when `G` is
2-connected. -/
theorem card_sharedInnerDartFinset (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (p q : P.InnerFace) : (sharedInnerDartFinset P p q).card = innerEdgeCard P p q := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rw [innerEdgeCard_def, ← P.image_edge_sharedInnerDarts p q,
    Nat.card_image_of_injOn (P.injOn_edge_sharedInnerDarts h2 p q), Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (sharedInnerDartFinset P p q)
    (fun d ↦ mem_sharedInnerDartFinset_iff P p q d)).symm

/-- The gain `H(G^\phi)(d.fst, d.snd)` assigned by a mixed graph `M` to a directed dart `d`. -/
@[expose] noncomputable def dartGain (M : MixedGraph G) (d : G.Dart) : ℂ :=
  M.hermitianMatrix d.fst d.snd

theorem dartGain_def (M : MixedGraph G) (d : G.Dart) :
    dartGain M d = M.hermitianMatrix d.fst d.snd := rfl

@[simp]
theorem dartGain_symm (M : MixedGraph G) (d : G.Dart) :
    dartGain M d.symm = star (dartGain M d) := by
  rw [dartGain_def, dartGain_def, Dart.fst_symm]
  have hs : d.symm.snd = d.fst := rfl
  rw [hs]
  exact (M.hermitianMatrix_isHermitian.apply d.snd d.fst).symm

/-- Every dart gain of a mixed graph lies in `mixedGainFinset = {1, i, -i}`. -/
theorem dartGain_mem_mixedGainFinset (M : MixedGraph G) (d : G.Dart) :
    dartGain M d ∈ mixedGainFinset :=
  M.hermitianMatrix_apply_mem_mixedGainFinset d.adj

/-- Opposite darts of any edge have inverse gains in a mixed graph. -/
theorem dartGain_mul_symm (M : MixedGraph G) (d : G.Dart) :
    dartGain M d * dartGain M d.symm = 1 := by
  rw [dartGain_def, dartGain_def, Dart.fst_symm]
  have hs : d.symm.snd = d.fst := rfl
  rw [hs]
  exact M.hermitianMatrix_inHermitianGainSet.mul_swap_eq_one_of_ne_zero
    (M.hermitianMatrix_inHermitianGainSet.matrixGraph_adj_iff.mp
      (M.matrixGraph_hermitianMatrix.symm ▸ d.adj))

/-- The walk gain of any walk equals the product of matrix entries along its darts. -/
theorem walkGain_eq_prod_darts (A : Matrix V V ℂ) {u v : V} (w : G.Walk u v) :
    walkGain A w = (w.darts.map fun d ↦ A d.fst d.snd).prod := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.darts_cons, walkGain_cons, ih]

/-- The shared edge-set gain `\zeta_{G^\phi}(E_{pq})` equal to the product of dart gains over
`sharedInnerDartFinset P p q`. -/
@[expose] noncomputable def sharedInnerGain (P : G.PlaneGraph) (M : MixedGraph G)
    (p q : P.InnerFace) : ℂ :=
  ∏ d ∈ sharedInnerDartFinset P p q, dartGain M d

theorem sharedInnerGain_def (P : G.PlaneGraph) (M : MixedGraph G) (p q : P.InnerFace) :
    sharedInnerGain P M p q = ∏ d ∈ sharedInnerDartFinset P p q, dartGain M d := rfl

/-- If `n_{pq} = 0`, then `\zeta_{G^\phi}(E_{pq}) = 1`. -/
theorem sharedInnerGain_empty (P : G.PlaneGraph) (M : MixedGraph G) {p q : P.InnerFace}
    (h : innerEdgeCard P p q = 0) : sharedInnerGain P M p q = 1 := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hfin : (P.sharedInnerEdges p q).Finite :=
    P.image_edge_sharedInnerDarts p q ▸ (Set.toFinite _).image Dart.edge
  have hsub : Subsingleton (P.sharedInnerEdges p q) := by
    by_contra hnot
    have hem : (P.sharedInnerEdges p q).Nonempty := by
      by_contra hem'
      rw [Set.not_nonempty_iff_eq_empty] at hem'
      exact hnot (hem' ▸ inferInstance)
    have hpos : 0 < innerEdgeCard P p q := by
      rw [innerEdgeCard_def, Nat.card_pos_iff]
      exact ⟨hem.to_subtype, hfin.to_subtype⟩
    omega
  have hempty : sharedInnerDartFinset P p q = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rw [mem_sharedInnerDartFinset_iff] at hd
    have hed : d.edge ∈ P.sharedInnerEdges p q :=
      P.image_edge_sharedInnerDarts p q ▸ ⟨d, hd, rfl⟩
    have hcard1 : innerEdgeCard P p q = 1 := by
      rw [innerEdgeCard_def]
      let _ : Unique (P.sharedInnerEdges p q) := ⟨⟨⟨d.edge, hed⟩⟩, fun x ↦ hsub.elim _ _⟩
      exact Nat.card_unique
    omega
  rw [sharedInnerGain_def, hempty, Finset.prod_empty]

/-- For distinct inner faces `p ≠ q`, reversing orientation conjugates the shared edge-set gain:
`\overline{\zeta_{G^\phi}(E_{pq})} = \zeta_{G^\phi}(E_{qp})`. -/
theorem sharedInnerGain_symm (h2 : G.IsVertexConnected 2) (P : G.PlaneGraph)
    (M : MixedGraph G) {p q : P.InnerFace} (hpq : p ≠ q) :
    star (sharedInnerGain P M p q) = sharedInnerGain P M q p := by
  rw [sharedInnerGain_def, sharedInnerGain_def, star_prod]
  refine Finset.prod_bij (fun d _ ↦ d.symm)
    (fun d hd ↦ by
      rw [mem_sharedInnerDartFinset_iff] at hd ⊢
      exact (P.symm_mem_sharedInnerDarts_iff h2 hpq).mpr hd)
    (fun _ _ _ _ h ↦ Dart.symm_involutive.injective h)
    (fun d hd ↦ ⟨d.symm, by
      rw [mem_sharedInnerDartFinset_iff] at hd ⊢
      exact (P.symm_mem_sharedInnerDarts_iff h2 hpq.symm).mpr hd, Dart.symm_symm d⟩)
    (fun d _ ↦ (dartGain_symm M d).symm)

/-- When `n_{pq} = 1`, the shared edge-set gain `\zeta_{G^\phi}(E_{pq})` lies in `{1, i, -i}`. -/
theorem sharedInnerGain_mem_mixedGainFinset_of_card_eq_one (h2 : G.IsVertexConnected 2)
    (P : G.PlaneGraph) (M : MixedGraph G) {p q : P.InnerFace}
    (h : innerEdgeCard P p q = 1) : sharedInnerGain P M p q ∈ mixedGainFinset := by
  have hcard : (sharedInnerDartFinset P p q).card = 1 :=
    (card_sharedInnerDartFinset P h2 p q).trans h
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
  rw [sharedInnerGain_def, hd, Finset.prod_singleton]
  exact dartGain_mem_mixedGainFinset M d

/-- Every shared inner-face edge-set gain belongs to `fourthRootsSubgroup` (in `ℂ`). -/
theorem sharedInnerGain_mem_fourthRootsSubgroup (P : G.PlaneGraph) (M : MixedGraph G)
    (p q : P.InnerFace) : ∃ g : fourthRootsSubgroup, (g : ℂ) = sharedInnerGain P M p q := by
  classical
  let g : G.Dart → fourthRootsSubgroup := fun d ↦
    (mixedGainFinset_subset_fourthRootsSubgroup (dartGain_mem_mixedGainFinset M d)).choose
  have hg : ∀ d : G.Dart, ((g d : Circle) : ℂ) = dartGain M d := fun d ↦
    (mixedGainFinset_subset_fourthRootsSubgroup (dartGain_mem_mixedGainFinset M d)).choose_spec
  refine ⟨∏ d ∈ sharedInnerDartFinset P p q, g d, ?_⟩
  rw [sharedInnerGain_def]
  induction (sharedInnerDartFinset P p q) using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Subgroup.coe_mul, Circle.coe_mul, hg a, ih]

/-- Every shared inner-face edge-set gain is a fourth root of unity in `ℂ`. -/
theorem sharedInnerGain_mem_fourthRoots (P : G.PlaneGraph) (M : MixedGraph G)
    (p q : P.InnerFace) : sharedInnerGain P M p q ∈ Set.range fourthRoot := by
  obtain ⟨g, hg⟩ := sharedInnerGain_mem_fourthRootsSubgroup P M p q
  obtain ⟨k, hk⟩ := mem_fourthRootsSubgroup_iff_exists_fourthRoot.mp g.2
  exact ⟨k, hk.symm.trans hg⟩

/-- The product of `sharedInnerGain P M p q` over all inner faces `q` equals the gain of the
inner face cycle `P.innerFaceWalk p`. -/
theorem prod_sharedInnerGain_eq_walkGain (h2 : G.IsVertexConnected 2) (P : G.PlaneGraph)
    [Fintype P.InnerFace] (M : MixedGraph G) (p : P.InnerFace) :
    ∏ q : P.InnerFace, sharedInnerGain P M p q =
      walkGain M.hermitianMatrix (P.innerFaceWalk p) := by
  classical
  have hnodup : (P.innerFaceWalk p).darts.Nodup :=
    List.Nodup.of_map Dart.edge
      ((P.innerFaceWalk p).edges_eq_map_darts ▸ (P.isCycle_innerFaceWalk h2 p).edges_nodup)
  have hwalk : walkGain M.hermitianMatrix (P.innerFaceWalk p) =
      ∏ d ∈ (P.innerFaceWalk p).darts.toFinset, dartGain M d := by
    rw [walkGain_eq_prod_darts]
    exact (List.prod_toFinset (dartGain M) hnodup).symm
  have hbi : Finset.univ.biUnion (fun q : P.InnerFace ↦ sharedInnerDartFinset P p q) =
      (P.innerFaceWalk p).darts.toFinset := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sharedInnerDartFinset_iff,
      List.mem_toFinset]
    have hiU := congrArg (d ∈ ·) (P.iUnion_sharedInnerDarts_eq_darts h2 p)
    simpa [Set.mem_iUnion] using hiU
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset P.InnerFace)
      (fun q ↦ sharedInnerDartFinset P p q) := by
    intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ ?_
    rw [mem_sharedInnerDartFinset_iff] at hd₁ hd₂
    exact (Set.disjoint_left.mp (P.pairwise_disjoint_sharedInnerDarts_right h2 p hne)) hd₁ hd₂
  rw [hwalk, ← hbi, Finset.prod_biUnion hpw]
  rfl

end SharedInnerGains

section InnerFaceSwitching

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def regionBoundaryDartFinset (P : G.PlaneGraph) (Ψ : Set P.Face) :
    Finset G.Dart := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  exact (P.regionBoundaryDarts Ψ).toFinset

private lemma mem_regionBoundaryDartFinset_iff (P : G.PlaneGraph) (Ψ : Set P.Face) (d : G.Dart) :
    d ∈ regionBoundaryDartFinset P Ψ ↔ d ∈ P.regionBoundaryDarts Ψ := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  change d ∈ (P.regionBoundaryDarts Ψ).toFinset ↔ d ∈ P.regionBoundaryDarts Ψ
  exact Set.mem_toFinset

private lemma prod_innerFaceWalk_eq_prod_regionBoundaryDarts (h2 : G.IsVertexConnected 2)
    (P : G.PlaneGraph) (M : MixedGraph G) (S : Finset P.InnerFace) :
    ∏ p ∈ S, walkGain M.hermitianMatrix (P.innerFaceWalk p) =
      ∏ d ∈ regionBoundaryDartFinset P (Subtype.val '' (S : Set P.InnerFace)), dartGain M d := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let Ψ : Set P.Face := Subtype.val '' (S : Set P.InnerFace)
  have hdart_face : ∀ (p : P.InnerFace) (d : G.Dart),
      d ∈ (P.innerFaceWalk p).darts ↔ P.faceOfDart d = p.1 := by
    intro p d
    have hiU := congrArg (d ∈ ·) (P.iUnion_sharedInnerDarts_eq_darts h2 p)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hiU
    rw [← hiU]
    constructor
    · rintro ⟨q, hq⟩
      exact ((P.mem_sharedInnerDarts_iff_faceOfDart h2).mp hq).1
    · intro hfp
      by_cases hout : P.faceOfDart d.symm = P.outerFace
      · exact ⟨p, (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨hfp, by simp [hout]⟩⟩
      · let q : P.InnerFace := ⟨P.faceOfDart d.symm, hout⟩
        have hpq : p ≠ q := fun h ↦
          P.faceOfDart_symm_ne h2 d (hfp ▸ (congrArg Subtype.val h).symm)
        exact ⟨q, (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨hfp, by simp [hpq, q]⟩⟩
  have hface_prod : ∀ p : P.InnerFace,
      walkGain M.hermitianMatrix (P.innerFaceWalk p) =
        ∏ d ∈ (P.innerFaceWalk p).darts.toFinset, dartGain M d := fun p ↦ by
    have hnodup : (P.innerFaceWalk p).darts.Nodup :=
      List.Nodup.of_map Dart.edge
        ((P.innerFaceWalk p).edges_eq_map_darts ▸ (P.isCycle_innerFaceWalk h2 p).edges_nodup)
    rw [walkGain_eq_prod_darts]
    exact (List.prod_toFinset (dartGain M) hnodup).symm
  let D_S : Finset G.Dart := Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ
  have hbi : S.biUnion (fun p ↦ (P.innerFaceWalk p).darts.toFinset) = D_S := by
    ext d
    simp only [Finset.mem_biUnion, List.mem_toFinset, hdart_face, D_S, Finset.mem_filter,
      Finset.mem_univ, true_and, Ψ, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨p, hp, hdp⟩ ↦ ⟨p, hp, hdp.symm⟩, fun ⟨p, hp, hdp⟩ ↦ ⟨p, hp, hdp.symm⟩⟩
  have hpw : Set.PairwiseDisjoint (S : Set P.InnerFace)
      (fun p ↦ (P.innerFaceWalk p).darts.toFinset) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦ ?_
    rw [List.mem_toFinset, hdart_face] at hd₁ hd₂
    exact hne (Subtype.ext (hd₁.symm.trans hd₂))
  have hlhs : ∏ p ∈ S, walkGain M.hermitianMatrix (P.innerFaceWalk p) =
      ∏ d ∈ D_S, dartGain M d := by
    calc ∏ p ∈ S, walkGain M.hermitianMatrix (P.innerFaceWalk p)
        = ∏ p ∈ S, ∏ d ∈ (P.innerFaceWalk p).darts.toFinset, dartGain M d :=
          Finset.prod_congr rfl fun p _ ↦ hface_prod p
      _ = ∏ d ∈ D_S, dartGain M d := by rw [← hbi, Finset.prod_biUnion hpw]
  let B_S := regionBoundaryDartFinset P Ψ
  let I_S := D_S.filter fun d : G.Dart ↦ P.faceOfDart d.symm ∈ Ψ
  have hsplit : B_S ∪ I_S = D_S := by
    ext d
    simp only [Finset.mem_union, B_S, mem_regionBoundaryDartFinset_iff,
      P.mem_regionBoundaryDarts_iff, I_S, D_S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint B_S I_S := by
    rw [Finset.disjoint_left]
    intro d hB hI
    rw [mem_regionBoundaryDartFinset_iff, P.mem_regionBoundaryDarts_iff] at hB
    rw [Finset.mem_filter] at hI
    exact hB.2 hI.2
  have hI_one : ∏ d ∈ I_S, dartGain M d = 1 := by
    refine Finset.prod_involution (fun d _ ↦ d.symm)
      (fun d _ ↦ dartGain_mul_symm M d)
      (fun d _ _ hsym ↦ by
        have hfst : d.snd = d.fst := congrArg (fun x : G.Dart ↦ x.fst) hsym
        exact d.adj.ne hfst.symm)
      (fun d hd ↦ by
        simp only [I_S, D_S, Finset.mem_filter, Finset.mem_univ, true_and, Dart.symm_symm] at hd ⊢
        exact ⟨hd.2, hd.1⟩)
      (fun d _ ↦ Dart.symm_symm d)
  rw [hlhs, ← hsplit, Finset.prod_union hdisj, hI_one, mul_one]

/-- **Inner-face characterization of switching equivalence on 2-connected plane graphs**: two
mixed graphs with the same 2-connected plane underlying graph `G` are switching equivalent if and
only if they have the same walk gain on every inner face cycle `P.innerFaceWalk p`. -/
theorem MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk
    [Fintype V] [DecidableEq V] (h2 : G.IsVertexConnected 2) (P : G.PlaneGraph)
    {M₁ M₂ : MixedGraph G} :
    M₁.IsSwitchingEquiv M₂ ↔
      ∀ p : P.InnerFace,
        walkGain M₁.hermitianMatrix (P.innerFaceWalk p) =
          walkGain M₂.hermitianMatrix (P.innerFaceWalk p) := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  constructor
  · intro hsw p
    exact hsw.walkGain_eq_of_closed (P.innerFaceWalk p)
  · intro hall
    rw [MixedGraph.isSwitchingEquiv_iff_forall_cycle]
    intro u Q hQ
    obtain ⟨S₀, hS₀, -⟩ := P.existsUnique_innerFaceSet_of_isCycle hQ
    let S : Finset P.InnerFace := S₀.toFinset
    have hS_coe : (S : Set P.InnerFace) = S₀ := Set.coe_toFinset S₀
    let Ψ : Set P.Face := Subtype.val '' (S : Set P.InnerFace)
    have hΨ : P.faceSumEdges Ψ = {e | e ∈ Q.edges} := by
      simpa [Ψ, hS_coe] using hS₀
    have hprod_eq :
        ∏ p ∈ S, walkGain M₁.hermitianMatrix (P.innerFaceWalk p) =
          ∏ p ∈ S, walkGain M₂.hermitianMatrix (P.innerFaceWalk p) :=
      Finset.prod_congr rfl fun p _ ↦ hall p
    rw [prod_innerFaceWalk_eq_prod_regionBoundaryDarts h2 P M₁ S,
      prod_innerFaceWalk_eq_prod_regionBoundaryDarts h2 P M₂ S] at hprod_eq
    have hbdry_eval : ∀ (M : MixedGraph G) {w : V} (C : G.Walk w w), C.IsCycle →
        P.regionBoundaryDarts Ψ = {d | d ∈ C.darts} →
        ∏ d ∈ regionBoundaryDartFinset P Ψ, dartGain M d = walkGain M.hermitianMatrix C := by
      intro M w C hC hB
      have hfin : regionBoundaryDartFinset P Ψ = C.darts.toFinset := by
        ext d
        rw [mem_regionBoundaryDartFinset_iff, List.mem_toFinset]
        have hmem := congrArg (d ∈ ·) hB
        change (d ∈ P.regionBoundaryDarts Ψ) = (d ∈ C.darts) at hmem
        exact hmem.to_iff
      have hnodup : C.darts.Nodup :=
        List.Nodup.of_map Dart.edge (C.edges_eq_map_darts ▸ hC.edges_nodup)
      rw [hfin, List.prod_toFinset (dartGain M) hnodup, walkGain_eq_prod_darts]
      rfl
    rcases P.regionBoundaryDarts_eq_darts_or_reverse hQ hΨ with hfwd | hrev
    · rwa [hbdry_eval M₁ Q hQ hfwd, hbdry_eval M₂ Q hQ hfwd] at hprod_eq
    · have hQrev : Q.reverse.IsCycle := hQ.reverse
      rw [hbdry_eval M₁ Q.reverse hQrev hrev, hbdry_eval M₂ Q.reverse hQrev hrev,
        walkGain_reverse M₁.hermitianMatrix_isHermitian Q,
        walkGain_reverse M₂.hermitianMatrix_isHermitian Q] at hprod_eq
      exact star_injective hprod_eq

end InnerFaceSwitching

section PlaneGainMatricesAndCounting

variable {V : Type*} {G : SimpleGraph V}

/-- The vector of inner face walk gains `y_p = \zeta_{G^\phi}(C_{n_p})` of a mixed plane graph
`M`. -/
@[expose] noncomputable def faceGainVec (P : G.PlaneGraph) (M : MixedGraph G) :
    P.InnerFace → ℂ :=
  fun p ↦ walkGain M.hermitianMatrix (P.innerFaceWalk p)

theorem faceGainVec_def (P : G.PlaneGraph) (M : MixedGraph G) :
    faceGainVec P M = fun p ↦ walkGain M.hermitianMatrix (P.innerFaceWalk p) := rfl

@[simp, grind =]
theorem faceGainVec_apply (P : G.PlaneGraph) (M : MixedGraph G) (p : P.InnerFace) :
    faceGainVec P M p = walkGain M.hermitianMatrix (P.innerFaceWalk p) := rfl

/-- Every entry of `faceGainVec P M` belongs to `fourthRootsSubgroup`. -/
theorem faceGainVec_mem_fourthRootsSubgroup (P : G.PlaneGraph) (M : MixedGraph G)
    (p : P.InnerFace) : ∃ g : fourthRootsSubgroup, (g : ℂ) = faceGainVec P M p := by
  have hw := walkGain_mem_subgroup M.hermitianMatrix_inHermitianGainSet
    ((P.innerFaceWalk p).mapLe M.matrixGraph_hermitianMatrix.ge)
  simpa [faceGainVec_apply] using hw

/-- Every entry of `faceGainVec P M` is a fourth root of unity. -/
theorem faceGainVec_mem_fourthRoots (P : G.PlaneGraph) (M : MixedGraph G) (p : P.InnerFace) :
    faceGainVec P M p ∈ Set.range fourthRoot := by
  obtain ⟨g, hg⟩ := faceGainVec_mem_fourthRootsSubgroup P M p
  obtain ⟨k, hk⟩ := mem_fourthRootsSubgroup_iff_exists_fourthRoot.mp g.2
  exact ⟨k, hk.symm.trans hg⟩

/-- Predicate defining the admissible face-gain matrices `X ∈ \Gamma_G(y)` (`main.tex:569-576`):
(1) `x_{pq} = 0` if `n_{pq} = 0`, `x_{pq} ∈ {1, i, -i}` if `n_{pq} = 1`, and
    `x_{pq} ∈ {1, -1, i, -i}` if `n_{pq} > 1`;
(2) `∏_{q, n_{pq} ≠ 0} x_{pq} = y_p` for every inner face `p`;
(3) `x_{pq} = \overline{x_{qp}}` for all `p ≠ q`. -/
def IsPlaneGainMatrix (P : G.PlaneGraph) (y : P.InnerFace → ℂ)
    (X : Matrix P.InnerFace P.InnerFace ℂ) : Prop := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  exact
    (∀ p q : P.InnerFace,
      (innerEdgeCard P p q = 0 → X p q = 0) ∧
      (innerEdgeCard P p q = 1 → X p q ∈ mixedGainFinset) ∧
      (1 < innerEdgeCard P p q → X p q ∈ Set.range fourthRoot)) ∧
    (∀ p : P.InnerFace,
      (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0), X p q) = y p) ∧
    (∀ p q : P.InnerFace, p ≠ q → X p q = star (X q p))

theorem isPlaneGainMatrix_iff (P : G.PlaneGraph) [Fintype P.InnerFace]
    (y : P.InnerFace → ℂ) (X : Matrix P.InnerFace P.InnerFace ℂ) :
    IsPlaneGainMatrix P y X ↔
      (∀ p q : P.InnerFace,
        (innerEdgeCard P p q = 0 → X p q = 0) ∧
        (innerEdgeCard P p q = 1 → X p q ∈ mixedGainFinset) ∧
        (1 < innerEdgeCard P p q → X p q ∈ Set.range fourthRoot)) ∧
      (∀ p : P.InnerFace,
        (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0), X p q) = y p) ∧
      (∀ p q : P.InnerFace, p ≠ q → X p q = star (X q p)) := by
  classical
  dsimp [IsPlaneGainMatrix]
  convert Iff.rfl

/-- The set `\Gamma_G(y)` (as a subtype) of admissible face-gain matrices for `y`. -/
abbrev PlaneGainMatrices (P : G.PlaneGraph) (y : P.InnerFace → ℂ) : Type _ :=
  {X : Matrix P.InnerFace P.InnerFace ℂ // IsPlaneGainMatrix P y X}

/-- `PlaneGainMatrices P y` is finite because every matrix entry lies in `{0, 1, -1, i, -i}`. -/
noncomputable instance instFinitePlaneGainMatrices (P : G.PlaneGraph) (y : P.InnerFace → ℂ) :
    Finite (PlaneGainMatrices P y) := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let A : Finset ℂ := {0, 1, -1, Complex.I, -Complex.I}
  let f : PlaneGainMatrices P y → (P.InnerFace × P.InnerFace → A) := fun X pq ↦
    ⟨X.1 pq.1 pq.2, by
      obtain ⟨h1, _, _⟩ := (isPlaneGainMatrix_iff P y X.1).mp X.2
      obtain ⟨hz, ho, hgt⟩ := h1 pq.1 pq.2
      rcases Nat.lt_trichotomy (innerEdgeCard P pq.1 pq.2) 1 with h0 | h1e | h1gt
      · have h0' : innerEdgeCard P pq.1 pq.2 = 0 := by omega
        rw [hz h0']; simp [A]
      · have hm := ho h1e
        rcases mem_mixedGainFinset.mp hm with heq | heq | heq <;> simp [A, heq]
      · obtain ⟨k, hk⟩ := hgt h1gt
        rw [← hk]
        fin_cases k <;> simp [A, fourthRoot_zero, fourthRoot_one, fourthRoot_two,
          fourthRoot_three]⟩
  refine Finite.of_injective f fun X₁ X₂ hEq ↦ ?_
  ext p q
  exact congrArg Subtype.val (congrFun hEq (p, q))

private lemma prod_mixedGainFinset_surjective_of_two_le (n : ℕ) (hn : 2 ≤ n) (x : ℂ)
    (hx : x ∈ Set.range fourthRoot) :
    ∃ z : Fin n → mixedGainFinset, ∏ j : Fin n, (z j : ℂ) = x := by
  classical
  obtain ⟨k, rfl⟩ := hx
  have hpos := alphaCount_pos_of_two_le hn k
  change 0 < ((mixedGainTuples n).filter (fun w ↦ tupleGain w = fourthRoot k)).card at hpos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, mem_mixedGainTuples] at hw
  refine ⟨fun j ↦ ⟨w j, hw.1 j⟩, ?_⟩
  rw [← tupleGain_def w]
  exact hw.2

/-- The canonical map `T : [G^\phi] → \Gamma_G(y)` sending a mixed graph `M` in the switching
class of `M₀` to the matrix `(y_{pq})` where `y_{pq} = \zeta_{G^\gamma}(E_{pq})` if
`n_{pq} ≥ 1` and `0` otherwise (`main.tex:579-583`). -/
@[expose] noncomputable def planeGainMap (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] (M₀ : MixedGraph G) (M : M₀.switchingClass) :
    PlaneGainMatrices P (faceGainVec P M₀) :=
  ⟨Matrix.of fun p q ↦ if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M.1 p q, by
    classical
    let _ : Finite P.InnerFace := inferInstance
    let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
    rw [isPlaneGainMatrix_iff]
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · refine ⟨fun h0 ↦ by simp [h0], fun h1 ↦ ?_, fun hgt ↦ ?_⟩
      · have hne : innerEdgeCard P p q ≠ 0 := by omega
        simp only [Matrix.of_apply, hne, ↓reduceIte]
        exact sharedInnerGain_mem_mixedGainFinset_of_card_eq_one h2 P M.1 h1
      · have hne : innerEdgeCard P p q ≠ 0 := by omega
        simp only [Matrix.of_apply, hne, ↓reduceIte]
        exact sharedInnerGain_mem_fourthRoots P M.1 p q
    · have hprod_all :
          (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0),
            (if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M.1 p q)) =
          ∏ q : P.InnerFace, sharedInnerGain P M.1 p q := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun q ↦ innerEdgeCard P p q ≠ 0) (fun q ↦ sharedInnerGain P M.1 p q)]
        have h1 : (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0),
            if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M.1 p q) =
            ∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0),
              sharedInnerGain P M.1 p q := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hne := (Finset.mem_filter.mp hq).2
          simp [hne]
        have h2' : (∏ q ∈ Finset.univ.filter (fun q ↦ ¬ innerEdgeCard P p q ≠ 0),
            sharedInnerGain P M.1 p q) = 1 := by
          refine Finset.prod_eq_one fun q hq ↦ ?_
          have h0 : innerEdgeCard P p q = 0 := by simpa using (Finset.mem_filter.mp hq).2
          exact sharedInnerGain_empty P M.1 h0
        rw [h1, h2', mul_one]
      simp only [Matrix.of_apply]
      rw [hprod_all, prod_sharedInnerGain_eq_walkGain h2 P M.1 p, faceGainVec_apply]
      exact (M.2.walkGain_eq_of_closed (P.innerFaceWalk p)).symm
    · simp only [Matrix.of_apply]
      rw [innerEdgeCard_comm P q p]
      split_ifs with h0
      · simp
      · rw [← sharedInnerGain_symm h2 P M.1 hpq.symm]⟩

@[simp, grind =]
theorem planeGainMap_apply (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] (M₀ : MixedGraph G) (M : M₀.switchingClass)
    (p q : P.InnerFace) :
    (planeGainMap P h2 M₀ M).1 p q =
      if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M.1 p q := rfl

private theorem sharedInnerDartFinset_eq_map_edge (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (p q : P.InnerFace) :
    ∃ (eDart : sharedInnerEdgeFinset P p q ≃ sharedInnerDartFinset P p q),
      ∀ e : sharedInnerEdgeFinset P p q, (eDart e).1.edge = e.1 := by
  classical
  have hmem : ∀ e : sharedInnerEdgeFinset P p q,
      ∃! d : sharedInnerDartFinset P p q, d.1.edge = e.1 := by
    intro e
    have he' := (mem_sharedInnerEdgeFinset_iff P p q e.1).mp e.2
    rw [← P.image_edge_sharedInnerDarts p q] at he'
    obtain ⟨d, hd, hde⟩ := he'
    refine ⟨⟨d, (mem_sharedInnerDartFinset_iff P p q d).mpr hd⟩, hde, fun d' hd' ↦ ?_⟩
    exact Subtype.ext (P.injOn_edge_sharedInnerDarts h2 p q
      ((mem_sharedInnerDartFinset_iff P p q d'.1).mp d'.2) hd (hd'.trans hde.symm))
  let toFun : sharedInnerEdgeFinset P p q → sharedInnerDartFinset P p q := fun e ↦ (hmem e).choose
  have hto : ∀ e, (toFun e).1.edge = e.1 := fun e ↦ (hmem e).choose_spec.1
  let invFun : sharedInnerDartFinset P p q → sharedInnerEdgeFinset P p q := fun d ↦
    ⟨d.1.edge, (mem_sharedInnerEdgeFinset_iff P p q d.1.edge).mpr
      (P.image_edge_sharedInnerDarts p q ▸ ⟨d.1, (mem_sharedInnerDartFinset_iff P p q d.1).mp d.2,
        rfl⟩)⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, hto⟩
  · intro e; exact Subtype.ext (hto e)
  · intro d
    have hspec := (hmem (invFun d)).choose_spec.2 d rfl
    exact hspec.symm

private noncomputable def sharedInnerDartOfEdge (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (p q : P.InnerFace) (e : sharedInnerEdgeFinset P p q) :
    sharedInnerDartFinset P p q :=
  (sharedInnerDartFinset_eq_map_edge P h2 p q).choose e

private lemma edge_sharedInnerDartOfEdge (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (p q : P.InnerFace) (e : sharedInnerEdgeFinset P p q) :
    (sharedInnerDartOfEdge P h2 p q e).1.edge = e.1 :=
  (sharedInnerDartFinset_eq_map_edge P h2 p q).choose_spec e

/-- The undirected edge-pair index set `{s(p, q) | p, q : P.InnerFace ∧ n_{pq} ≠ 0}`. -/
private noncomputable def activeInnerPairs (P : G.PlaneGraph) :
    Finset (Sym2 P.InnerFace) := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  exact Finset.univ.filter fun u : Sym2 P.InnerFace ↦
    Sym2.lift ⟨fun p q ↦ innerEdgeCard P p q ≠ 0,
      fun p q ↦ propext (by dsimp only; rw [innerEdgeCard_comm P p q])⟩ u

private lemma mem_activeInnerPairs_mk (P : G.PlaneGraph) (p q : P.InnerFace) :
    s(p, q) ∈ activeInnerPairs P ↔ innerEdgeCard P p q ≠ 0 := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  simp [activeInnerPairs]

private noncomputable def pairEdgesFinset (P : G.PlaneGraph) :
    Sym2 P.InnerFace → Finset (Sym2 V) :=
  Sym2.lift ⟨fun p q ↦ sharedInnerEdgeFinset P p q, fun p q ↦ by
    ext e
    simp only [mem_sharedInnerEdgeFinset_iff, P.sharedInnerEdges_comm]⟩

private lemma pairEdgesFinset_mk (P : G.PlaneGraph) (p q : P.InnerFace) :
    pairEdgesFinset P s(p, q) = sharedInnerEdgeFinset P p q := rfl

private noncomputable def activePairRep (P : G.PlaneGraph) (u : activeInnerPairs P) :
    P.InnerFace × P.InnerFace :=
  (by
    classical
    have hex : ∃ pq : P.InnerFace × P.InnerFace, s(pq.1, pq.2) = u.1 := by
      rcases u with ⟨u, _⟩
      induction u using Sym2.ind with | _ p q => exact ⟨(p, q), rfl⟩
    exact hex.choose)

private lemma activePairRep_eq (P : G.PlaneGraph) (u : activeInnerPairs P) :
    s((activePairRep P u).1, (activePairRep P u).2) = u.1 := by
  classical
  dsimp only [activePairRep]
  generalize_proofs hex
  exact hex.choose_spec

private lemma activePairRep_card_ne_zero (P : G.PlaneGraph) (u : activeInnerPairs P) :
    innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2 ≠ 0 := by
  have hm := u.2
  rw [← activePairRep_eq P u, mem_activeInnerPairs_mk] at hm
  exact hm

private noncomputable def edgeToActivePair (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype G.edgeSet] (e : G.edgeFinset) : activeInnerPairs P := by
  classical
  have hex : ∃ p q : P.InnerFace, e.1 ∈ P.sharedInnerEdges p q :=
    P.exists_sharedInnerEdges_of_mem_edgeSet h2 (mem_edgeFinset.mp e.2)
  let p := hex.choose
  let q := hex.choose_spec.choose
  have hepq : e.1 ∈ P.sharedInnerEdges p q := hex.choose_spec.choose_spec
  have hne : innerEdgeCard P p q ≠ 0 := by
    intro h0
    have hd := (mem_sharedInnerEdgeFinset_iff P p q e.1).mpr hepq
    have hpos : 0 < (sharedInnerEdgeFinset P p q).card := Finset.card_pos.mpr ⟨e.1, hd⟩
    rw [sharedInnerEdgeFinset_def, Finset.card_image_of_injOn (fun _ hd₁ _ hd₂ heq ↦
      P.injOn_edge_sharedInnerDarts h2 p q ((mem_sharedInnerDartFinset_iff P p q _).mp hd₁)
        ((mem_sharedInnerDartFinset_iff P p q _).mp hd₂) heq),
      card_sharedInnerDartFinset P h2 p q, h0] at hpos
    omega
  exact ⟨s(p, q), (mem_activeInnerPairs_mk P p q).mpr hne⟩

private lemma mem_pairEdgesFinset_edgeToActivePair (P : G.PlaneGraph)
    (h2 : G.IsVertexConnected 2) [Fintype G.edgeSet] (e : G.edgeFinset) :
    e.1 ∈ pairEdgesFinset P (edgeToActivePair P h2 e).1 := by
  classical
  dsimp only [edgeToActivePair]
  generalize_proofs hex
  rw [pairEdgesFinset_mk, mem_sharedInnerEdgeFinset_iff]
  exact hex.choose_spec.choose_spec

private lemma edgeToActivePair_unique (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype G.edgeSet] {e : G.edgeFinset} {u : activeInnerPairs P}
    (hu : e.1 ∈ pairEdgesFinset P u.1) : u = edgeToActivePair P h2 e := by
  apply Subtype.ext
  rw [← activePairRep_eq P u]
  rw [← activePairRep_eq P u, pairEdgesFinset_mk, mem_sharedInnerEdgeFinset_iff] at hu
  have hm := mem_pairEdgesFinset_edgeToActivePair P h2 e
  rw [← activePairRep_eq P (edgeToActivePair P h2 e), pairEdgesFinset_mk,
    mem_sharedInnerEdgeFinset_iff] at hm
  rw [← activePairRep_eq P (edgeToActivePair P h2 e)]
  exact P.sym2_eq_of_mem_sharedInnerEdges h2 hu hm

/-- Canonical bijection between `MixedGraph G` and assignments of edge gains in
`mixedGainFinset = {1, i, -i}` to the canonical directed darts `sharedInnerDartFinset P p_u q_u`
over all active unordered inner-face pairs `u ∈ activeInnerPairs P`. -/
private noncomputable def mixedGraphEquivDartTuple (P : G.PlaneGraph)
    (h2 : G.IsVertexConnected 2) :
    MixedGraph G ≃
      ∀ u : activeInnerPairs P,
        sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 →
          mixedGainFinset := by
  classical
  let _ : Finite V := P.finite_vertex
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let dartToPair : G.Dart → Σ u : activeInnerPairs P, Bool ×
      sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 := fun d ↦
    let e : G.edgeFinset := ⟨d.edge, mem_edgeFinset.mpr d.edge_mem⟩
    let u := edgeToActivePair P h2 e
    let p := (activePairRep P u).1
    let q := (activePairRep P u).2
    let d₀ := sharedInnerDartOfEdge P h2 p q ⟨e.1, by
      have hm := mem_pairEdgesFinset_edgeToActivePair P h2 e
      rwa [← activePairRep_eq P u, pairEdgesFinset_mk] at hm⟩
    let b : Bool := decide (d = d₀.1)
    ⟨u, b, d₀⟩
  have hdart_spec : ∀ d : G.Dart,
      let r := dartToPair d
      r.2.2.1.edge = d.edge ∧
      (r.2.1 = true → d = r.2.2.1) ∧ (r.2.1 = false → d = r.2.2.1.symm) := fun d ↦ by
    dsimp only [dartToPair]
    set e : G.edgeFinset := ⟨d.edge, mem_edgeFinset.mpr d.edge_mem⟩
    set u := edgeToActivePair P h2 e
    set p := (activePairRep P u).1
    set q := (activePairRep P u).2
    let hemem : e.1 ∈ sharedInnerEdgeFinset P p q := by
      have hm := mem_pairEdgesFinset_edgeToActivePair P h2 e
      rwa [← activePairRep_eq P u, pairEdgesFinset_mk] at hm
    set d₀ := sharedInnerDartOfEdge P h2 p q ⟨e.1, hemem⟩
    have hedge : d₀.1.edge = d.edge := edge_sharedInnerDartOfEdge P h2 p q ⟨e.1, hemem⟩
    refine ⟨hedge, fun ht ↦ ?_, fun hf ↦ ?_⟩
    · exact of_decide_eq_true ht
    · have hne : d ≠ d₀.1 := of_decide_eq_false hf
      rcases (dart_edge_eq_iff d d₀.1).mp hedge.symm with h1 | h2'
      · exact (hne h1).elim
      · exact h2'
  let toFun : MixedGraph G →
      ∀ u : activeInnerPairs P,
        sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 →
          mixedGainFinset := fun M u d ↦
    ⟨dartGain M d.1, dartGain_mem_mixedGainFinset M d.1⟩
  let matOfTuple :
      (∀ u : activeInnerPairs P,
        sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 →
          mixedGainFinset) → Matrix V V ℂ := fun g ↦
    Matrix.of fun a b ↦
      if hab : G.Adj a b then
        let d : G.Dart := ⟨(a, b), hab⟩
        let r := dartToPair d
        if r.2.1 then (g r.1 r.2.2 : ℂ) else star (g r.1 r.2.2 : ℂ)
      else 0
  let invFun :
      (∀ u : activeInnerPairs P,
        sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 →
          mixedGainFinset) → MixedGraph G := fun g ↦
    let A := matOfTuple g
    have hA_herm : A.IsHermitian := by
      ext a b
      rw [Matrix.conjTranspose_apply]
      by_cases hab : G.Adj a b
      · have hba : G.Adj b a := hab.symm
        let d : G.Dart := ⟨(a, b), hab⟩
        let ds : G.Dart := ⟨(b, a), hba⟩
        have hds_eq : ds = d.symm := rfl
        have hspec_d := hdart_spec d
        have hspec_ds := hdart_spec ds
        dsimp only at hspec_d hspec_ds
        have hu : (dartToPair ds).1 = (dartToPair d).1 := by
          have hm1 : d.edge ∈ pairEdgesFinset P (dartToPair d).1.1 := by
            rw [← activePairRep_eq P (dartToPair d).1, pairEdgesFinset_mk,
              ← hspec_d.1, mem_sharedInnerEdgeFinset_iff, ← P.image_edge_sharedInnerDarts]
            exact ⟨(dartToPair d).2.2.1,
              (mem_sharedInnerDartFinset_iff P _ _ _).mp (dartToPair d).2.2.2, rfl⟩
          have hm2 : ds.edge ∈ pairEdgesFinset P (dartToPair ds).1.1 := by
            rw [← activePairRep_eq P (dartToPair ds).1, pairEdgesFinset_mk,
              ← hspec_ds.1, mem_sharedInnerEdgeFinset_iff, ← P.image_edge_sharedInnerDarts]
            exact ⟨(dartToPair ds).2.2.1,
              (mem_sharedInnerDartFinset_iff P _ _ _).mp (dartToPair ds).2.2.2, rfl⟩
          rw [hds_eq, Dart.edge_symm] at hm2
          exact (edgeToActivePair_unique P h2
            (e := ⟨d.edge, mem_edgeFinset.mpr d.edge_mem⟩) hm2).trans
            (edgeToActivePair_unique P h2
              (e := ⟨d.edge, mem_edgeFinset.mpr d.edge_mem⟩) hm1).symm
        rcases hdp_s : dartToPair ds with ⟨u2, b2, d2⟩
        rcases hdp : dartToPair d with ⟨u1, b1, d1⟩
        have hspec_d' : d1.1.edge = d.edge ∧
            (b1 = true → d = d1.1) ∧ (b1 = false → d = d1.1.symm) := by
          rw [hdp] at hspec_d
          exact hspec_d
        have hspec_ds' : d2.1.edge = ds.edge ∧
            (b2 = true → ds = d2.1) ∧ (b2 = false → ds = d2.1.symm) := by
          rw [hdp_s] at hspec_ds
          exact hspec_ds
        have hu' : u2 = u1 := by simpa [hdp_s, hdp] using hu
        subst hu'
        have hd₀ : d2 = d1 := by
          apply Subtype.ext
          have hedge : d2.1.edge = d1.1.edge := by
            rw [hspec_ds'.1, hspec_d'.1, hds_eq, Dart.edge_symm]
          exact P.injOn_edge_sharedInnerDarts h2 _ _
            ((mem_sharedInnerDartFinset_iff P _ _ _).mp d2.2)
            ((mem_sharedInnerDartFinset_iff P _ _ _).mp d1.2) hedge
        subst hd₀
        have hbool : b2 = !b1 := by
          cases hb1 : b1 <;> cases hb2 : b2
          · have h1 := hspec_d'.2.2 hb1
            have h2' := hspec_ds'.2.2 hb2
            have heq : d = d.symm := by
              calc d = d2.1.symm := h1
                _ = ds := h2'.symm
                _ = d.symm := hds_eq
            exact absurd heq.symm (Dart.symm_ne d)
          · rfl
          · rfl
          · have h1 := hspec_d'.2.1 hb1
            have h2' := hspec_ds'.2.1 hb2
            have heq : d = d.symm := by
              calc d = d2.1 := h1
                _ = ds := h2'.symm
                _ = d.symm := hds_eq
            exact absurd heq.symm (Dart.symm_ne d)
        simp only [A, matOfTuple, Matrix.of_apply, hab, hba, ↓reduceDIte]
        change star (if (dartToPair ds).2.1 then (g (dartToPair ds).1 (dartToPair ds).2.2 : ℂ)
            else star (g (dartToPair ds).1 (dartToPair ds).2.2 : ℂ)) =
          (if (dartToPair d).2.1 then (g (dartToPair d).1 (dartToPair d).2.2 : ℂ)
            else star (g (dartToPair d).1 (dartToPair d).2.2 : ℂ))
        rw [hdp_s, hdp]
        dsimp only
        rw [hbool]
        cases b1 <;> simp
      · have hba : ¬ G.Adj b a := fun h ↦ hab h.symm
        simp [A, matOfTuple, hab, hba]
    have hA_0 : ∀ a b, ¬ G.Adj a b → A a b = 0 := fun a b hab ↦ by
      simp [A, matOfTuple, hab]
    have hA_mix : ∀ a b, G.Adj a b → A a b ∈ mixedGainFinset := fun a b hab ↦ by
      simp only [A, matOfTuple, Matrix.of_apply, hab, ↓reduceDIte]
      split_ifs
      · exact (g _ _).2
      · exact star_mem_mixedGainFinset_iff.mpr (g _ _).2
    have hA_in := MixedGraph.inHermitianGainSet_of_mixed hA_herm hA_0 hA_mix
    have hA_graph := MixedGraph.matrixGraph_of_mixed hA_in hA_0 hA_mix
    MixedGraph.ofHermitianMatrix hA_in hA_graph hA_mix
  refine ⟨toFun, invFun, fun M ↦ ?_, fun g ↦ ?_⟩
  · apply MixedGraph.hermitianMatrix_injective
    ext a b
    by_cases hab : G.Adj a b
    · let d : G.Dart := ⟨(a, b), hab⟩
      have hspec := hdart_spec d
      dsimp only at hspec
      simp only [invFun, MixedGraph.hermitianMatrix_ofHermitianMatrix, matOfTuple,
        Matrix.of_apply, hab, ↓reduceDIte]
      cases hb : (dartToPair d).2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, toFun, dartGain_def]
        have hd_eq : d = (dartToPair d).2.2.1.symm := hspec.2.2 hb
        have heval : M.hermitianMatrix (dartToPair d).2.2.1.fst (dartToPair d).2.2.1.snd =
            star (M.hermitianMatrix a b) := by
          have hd_sym : (dartToPair d).2.2.1 = d.symm := by
            calc (dartToPair d).2.2.1 = (dartToPair d).2.2.1.symm.symm :=
                  (Dart.symm_symm _).symm
              _ = d.symm := congrArg Dart.symm hd_eq.symm
          rw [hd_sym]
          change M.hermitianMatrix d.symm.fst d.symm.snd = star (M.hermitianMatrix d.fst d.snd)
          rw [Dart.fst_symm]
          have hsnd : d.symm.snd = d.fst := rfl
          rw [hsnd]
          exact (M.hermitianMatrix_isHermitian.apply d.snd d.fst).symm
        rw [heval, star_star]
      · simp only [↓reduceIte, toFun, dartGain_def]
        rw [← hspec.2.1 hb]
    · simp only [invFun, MixedGraph.hermitianMatrix_ofHermitianMatrix, matOfTuple,
        Matrix.of_apply, hab, ↓reduceDIte]
      exact (MixedGraph.hermitianMatrix_apply_of_not_adj hab).symm
  · funext u d
    apply Subtype.ext
    change dartGain (invFun g) d.1 = (g u d : ℂ)
    rw [dartGain_def]
    have hspec := hdart_spec d.1
    dsimp only at hspec
    have hu : (dartToPair d.1).1 = u := by
      have hm : d.1.edge ∈ pairEdgesFinset P (dartToPair d.1).1.1 := by
        rw [← activePairRep_eq P (dartToPair d.1).1, pairEdgesFinset_mk,
          ← hspec.1, mem_sharedInnerEdgeFinset_iff, ← P.image_edge_sharedInnerDarts]
        exact ⟨(dartToPair d.1).2.2.1,
          (mem_sharedInnerDartFinset_iff P _ _ _).mp (dartToPair d.1).2.2.2, rfl⟩
      have hm_u : d.1.edge ∈ pairEdgesFinset P u.1 := by
        rw [← activePairRep_eq P u, pairEdgesFinset_mk, mem_sharedInnerEdgeFinset_iff,
          ← P.image_edge_sharedInnerDarts]
        exact ⟨d.1, (mem_sharedInnerDartFinset_iff P _ _ d.1).mp d.2, rfl⟩
      exact (edgeToActivePair_unique P h2 (e := ⟨d.1.edge, mem_edgeFinset.mpr d.1.edge_mem⟩)
        hm).trans (edgeToActivePair_unique P h2
          (e := ⟨d.1.edge, mem_edgeFinset.mpr d.1.edge_mem⟩) hm_u).symm
    rcases hdp : dartToPair d.1 with ⟨u1, b1, d1⟩
    have hspec' : d1.1.edge = d.1.edge ∧
        (b1 = true → d.1 = d1.1) ∧ (b1 = false → d.1 = d1.1.symm) := by
      rw [hdp] at hspec
      exact hspec
    have hu' : u1 = u := by simpa [hdp] using hu
    subst hu'
    have hd1 : d1 = d := by
      apply Subtype.ext
      exact P.injOn_edge_sharedInnerDarts h2 _ _
        ((mem_sharedInnerDartFinset_iff P _ _ _).mp d1.2)
        ((mem_sharedInnerDartFinset_iff P _ _ _).mp d.2) hspec'.1
    subst hd1
    have hb : b1 = true := by
      cases hb' : b1
      · exact (Dart.symm_ne d1.1 (hspec'.2.2 hb').symm).elim
      · rfl
    subst hb
    simp only [invFun, MixedGraph.hermitianMatrix_ofHermitianMatrix, matOfTuple,
      Matrix.of_apply]
    split_ifs with hadj hb'
    · have hdd : (⟨(d1.1.fst, d1.1.snd), hadj⟩ : G.Dart) = d1.1 := rfl
      rw [hdd, hdp]
    · have hdd : (⟨(d1.1.fst, d1.1.snd), hadj⟩ : G.Dart) = d1.1 := rfl
      rw [hdd, hdp] at hb'
      exact (hb' rfl).elim
    · exact absurd d1.1.adj hadj

private lemma sharedInnerGain_invFun_rep (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (g : ∀ u : activeInnerPairs P,
      sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 → mixedGainFinset)
    (u : activeInnerPairs P) :
    sharedInnerGain P ((mixedGraphEquivDartTuple P h2).symm g)
        (activePairRep P u).1 (activePairRep P u).2 =
      ∏ d : sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2,
        (g u d : ℂ) := by
  have heq : (mixedGraphEquivDartTuple P h2 ((mixedGraphEquivDartTuple P h2).symm g)) = g :=
    (mixedGraphEquivDartTuple P h2).apply_symm_apply g
  have hcoord : ∀ d : sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2,
      dartGain ((mixedGraphEquivDartTuple P h2).symm g) d.1 = (g u d : ℂ) := fun d ↦
    congrArg Subtype.val (congrFun (congrFun heq u) d)
  rw [sharedInnerGain_def, ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun d _ ↦ hcoord d

private lemma sharedInnerGain_toTuple (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    (M : MixedGraph G) (u : activeInnerPairs P) :
    sharedInnerGain P M (activePairRep P u).1 (activePairRep P u).2 =
      ∏ d : sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2,
        ((mixedGraphEquivDartTuple P h2 M u d : ℂ)) := by
  rw [sharedInnerGain_def, ← Finset.prod_coe_sort]
  rfl

private noncomputable def tupleForEntry (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    {y : P.InnerFace → ℂ} (X : PlaneGainMatrices P y) (u : activeInnerPairs P) :
    sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 → mixedGainFinset :=
  let p := (activePairRep P u).1
  let q := (activePairRep P u).2
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let hcond := (isPlaneGainMatrix_iff P y X.1).mp X.2
  let h1 := hcond.1 p q
  if h1eq : innerEdgeCard P p q = 1 then
    fun _ ↦ ⟨X.1 p q, h1.2.1 h1eq⟩
  else
    let hne : innerEdgeCard P p q ≠ 0 := activePairRep_card_ne_zero P u
    let h2le : 2 ≤ innerEdgeCard P p q := by omega
    let hgt : 1 < innerEdgeCard P p q := by omega
    let hcard : (sharedInnerDartFinset P p q).card = innerEdgeCard P p q :=
      card_sharedInnerDartFinset P h2 p q
    let eFin : Fin (innerEdgeCard P p q) ≃ sharedInnerDartFinset P p q :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let hex := prod_mixedGainFinset_surjective_of_two_le (innerEdgeCard P p q) h2le
      (X.1 p q) (h1.2.2 hgt)
    fun d ↦ hex.choose (eFin.symm d)

private lemma prod_tupleForEntry (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    {y : P.InnerFace → ℂ} (X : PlaneGainMatrices P y) (u : activeInnerPairs P) :
    ∏ d : sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2,
        (tupleForEntry P h2 X u d : ℂ) =
      X.1 (activePairRep P u).1 (activePairRep P u).2 := by
  classical
  dsimp only [tupleForEntry]
  set p := (activePairRep P u).1
  set q := (activePairRep P u).2
  split_ifs with h1eq
  · have hcard : (sharedInnerDartFinset P p q).card = innerEdgeCard P p q :=
      card_sharedInnerDartFinset P h2 p q
    have hc1 : Fintype.card (sharedInnerDartFinset P p q) = 1 := by
      rw [Fintype.card_coe, hcard, h1eq]
    obtain ⟨d₀, hd₀⟩ := Fintype.card_eq_one_iff.mp hc1
    rw [Finset.prod_eq_single_of_mem d₀ (Finset.mem_univ _)]
    · intro d _ hd
      exact (hd (hd₀ d)).elim
  · set _ : Finite P.InnerFace := inferInstance
    set _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
    have hcard : (sharedInnerDartFinset P p q).card = innerEdgeCard P p q :=
      card_sharedInnerDartFinset P h2 p q
    have hne : innerEdgeCard P p q ≠ 0 := activePairRep_card_ne_zero P u
    have h2le : 2 ≤ innerEdgeCard P p q := by
      rcases Nat.lt_trichotomy (innerEdgeCard P p q) 1 with h0 | h1 | hgt
      · exact absurd (by omega) hne
      · exact absurd h1 h1eq
      · omega
    have hgt : 1 < innerEdgeCard P p q := by omega
    have hcond := (isPlaneGainMatrix_iff P y X.1).mp X.2
    let eFin : Fin (innerEdgeCard P p q) ≃ sharedInnerDartFinset P p q :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hspec := Classical.choose_spec
      (prod_mixedGainFinset_surjective_of_two_le (innerEdgeCard P p q) h2le
        (X.1 p q) ((hcond.1 p q).2.2 hgt))
    have hprod := Fintype.prod_equiv eFin.symm
      (fun d : sharedInnerDartFinset P p q ↦
        (Classical.choose (prod_mixedGainFinset_surjective_of_two_le (innerEdgeCard P p q) h2le
          (X.1 p q) ((hcond.1 p q).2.2 hgt)) (eFin.symm d) : ℂ))
      (fun j ↦
        (Classical.choose (prod_mixedGainFinset_surjective_of_two_le (innerEdgeCard P p q) h2le
          (X.1 p q) ((hcond.1 p q).2.2 hgt)) j : ℂ))
      (fun _ ↦ rfl)
    exact hprod.trans hspec

private lemma exists_mixedGraph_realizing_planeGainMatrix (P : G.PlaneGraph)
    (h2 : G.IsVertexConnected 2) {y : P.InnerFace → ℂ} (X : PlaneGainMatrices P y) :
    ∃ M : MixedGraph G,
      faceGainVec P M = y ∧
      ∀ p q : P.InnerFace,
        (if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M p q) = X.1 p q := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let M : MixedGraph G := (mixedGraphEquivDartTuple P h2).symm (tupleForEntry P h2 X)
  have hshared : ∀ p q : P.InnerFace,
      (if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M p q) = X.1 p q := by
    intro p q
    have hcond := (isPlaneGainMatrix_iff P y X.1).mp X.2
    by_cases h0 : innerEdgeCard P p q = 0
    · simp [h0, (hcond.1 p q).1 h0]
    · simp only [h0, ↓reduceIte]
      let u : activeInnerPairs P := ⟨s(p, q), (mem_activeInnerPairs_mk P p q).mpr h0⟩
      have hrep_prod : sharedInnerGain P M (activePairRep P u).1 (activePairRep P u).2 =
          X.1 (activePairRep P u).1 (activePairRep P u).2 := by
        rw [sharedInnerGain_invFun_rep P h2 (tupleForEntry P h2 X) u, prod_tupleForEntry]
      have hsym : s((activePairRep P u).1, (activePairRep P u).2) = s(p, q) :=
        activePairRep_eq P u
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rwa [h1, h2'] at hrep_prod
      · by_cases hpq : p = q
        · subst hpq
          rw [h1, h2'] at hrep_prod
          exact hrep_prod
        · have hstar : star (X.1 q p) = X.1 p q := (hcond.2.2 p q hpq).symm
          calc sharedInnerGain P M p q
              = star (sharedInnerGain P M q p) := by
                rw [← sharedInnerGain_symm h2 P M hpq, star_star]
            _ = star (sharedInnerGain P M (activePairRep P u).1 (activePairRep P u).2) := by
                rw [h1, h2']
            _ = star (X.1 (activePairRep P u).1 (activePairRep P u).2) := by rw [hrep_prod]
            _ = star (X.1 q p) := by rw [h1, h2']
            _ = X.1 p q := hstar
  have hface : faceGainVec P M = y := by
    funext p
    have hcond := (isPlaneGainMatrix_iff P y X.1).mp X.2
    rw [faceGainVec_apply, ← prod_sharedInnerGain_eq_walkGain h2 P M p]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun q ↦ innerEdgeCard P p q ≠ 0) (fun q ↦ sharedInnerGain P M p q)]
    have h1 : (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0),
          sharedInnerGain P M p q) =
        ∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0), X.1 p q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hne := (Finset.mem_filter.mp hq).2
      have hsh := hshared p q
      simpa [hne] using hsh
    have h2' : (∏ q ∈ Finset.univ.filter (fun q ↦ ¬ innerEdgeCard P p q ≠ 0),
        sharedInnerGain P M p q) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have h0 : innerEdgeCard P p q = 0 := by simpa using (Finset.mem_filter.mp hq).2
      exact sharedInnerGain_empty P M h0
    rw [h1, h2', mul_one]
    exact hcond.2.1 p
  exact ⟨M, hface, hshared⟩

/-- Every admissible face-gain matrix `X ∈ \Gamma_G(y)` (with `y = faceGainVec P M₀`) is realized
by some mixed graph in `M₀.switchingClass`. -/
theorem exists_mixedGraph_planeGainMap_eq (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] (M₀ : MixedGraph G)
    (X : PlaneGainMatrices P (faceGainVec P M₀)) :
    ∃ M : M₀.switchingClass, planeGainMap P h2 M₀ M = X := by
  obtain ⟨M, hface, hshared⟩ := exists_mixedGraph_realizing_planeGainMatrix P h2 X
  have hsw : M₀.IsSwitchingEquiv M := by
    rw [MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk h2 P]
    intro p
    exact (congrFun hface p).symm
  refine ⟨⟨M, hsw⟩, Subtype.ext ?_⟩
  ext p q
  exact hshared p q

/-- The map `planeGainMap P h2 M₀ : M₀.switchingClass → PlaneGainMatrices P (faceGainVec P M₀)`
is surjective (`main.tex:593`). -/
theorem planeGainMap_surjective (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] (M₀ : MixedGraph G) :
    Function.Surjective (planeGainMap P h2 M₀) :=
  exists_mixedGraph_planeGainMap_eq P h2 M₀

/-- Conjugation preserves `alphaCount` and `sharedInnerGain` compatibility on active pairs. -/
private lemma alphaCount_activePairRep_eq {P : G.PlaneGraph}
    {y : P.InnerFace → ℂ} (X : PlaneGainMatrices P y) {p q : P.InnerFace} (u : activeInnerPairs P)
    (hsym : s(p, q) = u.1) :
    alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
        (X.1 (activePairRep P u).1 (activePairRep P u).2) =
      alphaCount (innerEdgeCard P p q) (X.1 p q) := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  have hrep : s((activePairRep P u).1, (activePairRep P u).2) = s(p, q) :=
    (activePairRep_eq P u).trans hsym.symm
  rcases Sym2.eq_iff.mp hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · have hcond := (isPlaneGainMatrix_iff P y X.1).mp X.2
    rw [h1, h2, innerEdgeCard_comm P q p]
    by_cases hpq : q = p
    · rw [hpq]
    · rw [hcond.2.2 q p hpq, alphaCount_conj]

/-- **Fiber cardinality of `planeGainMap`** (`main.tex:696-698`): for any admissible matrix
`X ∈ \Gamma_G(y)` with `y = faceGainVec P M₀`, the fiber `(planeGainMap P h2 M₀)⁻¹(X)` has
cardinality `∏_{p ≤ q, n_{pq} ≠ 0} \alpha_{x_{pq}}(n_{pq})`. -/
theorem card_fiber_planeGainMap (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] [Fintype P.InnerFace] [LinearOrder P.InnerFace]
    (M₀ : MixedGraph G) (X : PlaneGainMatrices P (faceGainVec P M₀)) :
    Nat.card {M : M₀.switchingClass // planeGainMap P h2 M₀ M = X} =
      ∏ p : P.InnerFace,
        ∏ q ∈ (Finset.univ : Finset P.InnerFace).filter (fun q ↦ p ≤ q ∧ innerEdgeCard P p q ≠ 0),
          alphaCount (innerEdgeCard P p q) (X.1 p q) := by
  classical
  let F := {M : M₀.switchingClass // planeGainMap P h2 M₀ M = X}
  let G_u (u : activeInnerPairs P) :
      Finset (sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2 →
        mixedGainFinset) :=
    (Fintype.piFinset fun _ ↦ Finset.univ).filter fun f ↦
      ∏ d : sharedInnerDartFinset P (activePairRep P u).1 (activePairRep P u).2, (f d : ℂ) =
        X.1 (activePairRep P u).1 (activePairRep P u).2
  have hmem_fiber : ∀ M : MixedGraph G,
      (∃ hsw : M₀.IsSwitchingEquiv M, planeGainMap P h2 M₀ ⟨M, hsw⟩ = X) ↔
        ∀ u : activeInnerPairs P, mixedGraphEquivDartTuple P h2 M u ∈ G_u u := by
    intro M
    constructor
    · rintro ⟨_, hmap⟩ u
      simp only [G_u, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
        true_and]
      rw [← sharedInnerGain_toTuple P h2 M u]
      have hne := activePairRep_card_ne_zero P u
      have hentry := congrArg (fun Y : PlaneGainMatrices P (faceGainVec P M₀) ↦
        Y.1 (activePairRep P u).1 (activePairRep P u).2) hmap
      simpa [planeGainMap_apply, hne] using hentry
    · intro hG
      have hshared : ∀ p q : P.InnerFace,
          (if innerEdgeCard P p q = 0 then 0 else sharedInnerGain P M p q) = X.1 p q := by
        intro p q
        have hcond := (isPlaneGainMatrix_iff P (faceGainVec P M₀) X.1).mp X.2
        by_cases h0 : innerEdgeCard P p q = 0
        · simp [h0, (hcond.1 p q).1 h0]
        · simp only [h0, ↓reduceIte]
          let u : activeInnerPairs P := ⟨s(p, q), (mem_activeInnerPairs_mk P p q).mpr h0⟩
          have hu_prod : sharedInnerGain P M (activePairRep P u).1 (activePairRep P u).2 =
              X.1 (activePairRep P u).1 (activePairRep P u).2 := by
            rw [sharedInnerGain_toTuple P h2 M u]
            exact (Finset.mem_filter.mp (hG u)).2
          have hsym := activePairRep_eq P u
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rwa [h1, h2'] at hu_prod
          · by_cases hpq : p = q
            · subst hpq
              rw [h1, h2'] at hu_prod
              exact hu_prod
            · have hstar : star (X.1 q p) = X.1 p q := (hcond.2.2 p q hpq).symm
              calc sharedInnerGain P M p q
                  = star (sharedInnerGain P M q p) := by
                    rw [← sharedInnerGain_symm h2 P M hpq, star_star]
                _ = star (sharedInnerGain P M (activePairRep P u).1 (activePairRep P u).2) := by
                    rw [h1, h2']
                _ = star (X.1 (activePairRep P u).1 (activePairRep P u).2) := by rw [hu_prod]
                _ = star (X.1 q p) := by rw [h1, h2']
                _ = X.1 p q := hstar
      have hsw : M₀.IsSwitchingEquiv M := by
        rw [MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk h2 P]
        intro p
        have hcond := (isPlaneGainMatrix_iff P (faceGainVec P M₀) X.1).mp X.2
        rw [← prod_sharedInnerGain_eq_walkGain h2 P M p]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun q ↦ innerEdgeCard P p q ≠ 0) (fun q ↦ sharedInnerGain P M p q)]
        have h1 : (∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0),
              sharedInnerGain P M p q) =
            ∏ q ∈ Finset.univ.filter (fun q ↦ innerEdgeCard P p q ≠ 0), X.1 p q := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hne := (Finset.mem_filter.mp hq).2
          have hsh := hshared p q
          simpa [hne] using hsh
        have h2' : (∏ q ∈ Finset.univ.filter (fun q ↦ ¬ innerEdgeCard P p q ≠ 0),
            sharedInnerGain P M p q) = 1 := by
          refine Finset.prod_eq_one fun q hq ↦ ?_
          have h0 : innerEdgeCard P p q = 0 := by simpa using (Finset.mem_filter.mp hq).2
          exact sharedInnerGain_empty P M h0
        rw [h1, h2', mul_one, hcond.2.1 p, faceGainVec_apply]
      refine ⟨hsw, Subtype.ext ?_⟩
      ext p q
      exact hshared p q
  let e : F ≃ ∀ u : activeInnerPairs P, G_u u :=
    { toFun := fun ⟨⟨M, hsw⟩, hmap⟩ u ↦
        ⟨mixedGraphEquivDartTuple P h2 M u, (hmem_fiber M).mp ⟨hsw, hmap⟩ u⟩
      invFun := fun f ↦
        let M := (mixedGraphEquivDartTuple P h2).symm fun u ↦ (f u).1
        have hG : ∀ u : activeInnerPairs P,
            mixedGraphEquivDartTuple P h2 M u ∈ G_u u := fun u ↦ by
          have heq := congrFun ((mixedGraphEquivDartTuple P h2).apply_symm_apply
            fun u ↦ (f u).1) u
          rw [heq]
          exact (f u).2
        have hM := (hmem_fiber M).mpr hG
        ⟨⟨M, hM.choose⟩, hM.choose_spec⟩
      left_inv := fun ⟨⟨M, hsw⟩, hmap⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (mixedGraphEquivDartTuple P h2).left_inv M
      right_inv := fun f ↦ by
        funext u
        apply Subtype.ext
        exact congrFun ((mixedGraphEquivDartTuple P h2).apply_symm_apply fun u ↦ (f u).1) u }
  have hcard_Gu : ∀ u : activeInnerPairs P,
      Fintype.card (G_u u) =
        alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
          (X.1 (activePairRep P u).1 (activePairRep P u).2) := fun u ↦ by
    set p := (activePairRep P u).1
    set q := (activePairRep P u).2
    rw [Fintype.card_coe]
    let ι := sharedInnerDartFinset P p q
    have hcard_ι : Fintype.card ι = innerEdgeCard P p q := by
      rw [Fintype.card_coe, card_sharedInnerDartFinset P h2 p q]
    rw [← card_filter_piFinset_prod_eq (ι := ι) hcard_ι (X.1 p q)]
    refine Finset.card_bij (fun f _ d ↦ (f d : ℂ))
      (fun f hf ↦ by
        simp only [G_u, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
        exact ⟨fun d ↦ (f d).2, hf.2⟩)
      (fun f₁ _ f₂ _ hEq ↦ by funext d; exact Subtype.ext (congrFun hEq d))
      (fun f hf ↦ by
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
        exact ⟨fun d ↦ ⟨f d, hf.1 d⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _, hf.2⟩,
          funext fun d ↦ rfl⟩)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hprod_u : (∏ u : activeInnerPairs P, Fintype.card (G_u u)) =
      ∏ u ∈ (activeInnerPairs P).attach,
        alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
          (X.1 (activePairRep P u).1 (activePairRep P u).2) := by
    calc (∏ u : activeInnerPairs P, Fintype.card (G_u u))
        = ∏ u : activeInnerPairs P,
            alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
              (X.1 (activePairRep P u).1 (activePairRep P u).2) :=
          Fintype.prod_congr _ _ hcard_Gu
      _ = ∏ u ∈ (activeInnerPairs P).attach,
            alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
              (X.1 (activePairRep P u).1 (activePairRep P u).2) := by
          simp
  rw [hprod_u]
  let S_pairs : Finset (P.InnerFace × P.InnerFace) :=
    (Finset.univ.product Finset.univ).filter fun pq ↦ pq.1 ≤ pq.2 ∧ innerEdgeCard P pq.1 pq.2 ≠ 0
  have hprod_pairs :
      (∏ p : P.InnerFace,
        ∏ q ∈ (Finset.univ : Finset P.InnerFace).filter (fun q ↦ p ≤ q ∧ innerEdgeCard P p q ≠ 0),
          alphaCount (innerEdgeCard P p q) (X.1 p q)) =
      ∏ pq ∈ S_pairs, alphaCount (innerEdgeCard P pq.1 pq.2) (X.1 pq.1 pq.2) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_nbij (fun x : Σ _ : P.InnerFace, P.InnerFace ↦ (x.1, x.2))
      (fun x hx ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hx⟩)
      (fun x₁ _ x₂ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun pq hpq ↦ by
        have hpq' : pq.1 ≤ pq.2 ∧ innerEdgeCard P pq.1 pq.2 ≠ 0 :=
          (Finset.mem_filter.mp hpq).2
        exact ⟨⟨pq.1, pq.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq'⟩⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_pairs]
  let fSym2 : Sym2 P.InnerFace → ℕ :=
    Sym2.lift ⟨fun p q ↦ alphaCount (innerEdgeCard P p q) (X.1 p q), fun p q ↦ by
      dsimp only
      have hcond := (isPlaneGainMatrix_iff P (faceGainVec P M₀) X.1).mp X.2
      rw [innerEdgeCard_comm P p q]
      by_cases hpq : p = q
      · rw [hpq]
      · rw [hcond.2.2 p q hpq, alphaCount_conj]⟩
  have hfSym2_eq : ∀ (u : activeInnerPairs P),
      fSym2 u.1 =
        alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
          (X.1 (activePairRep P u).1 (activePairRep P u).2) := fun u ↦ by
    have hsym := activePairRep_eq P u
    rw [← hsym]
    rfl
  have hprod_attach :
      ∏ u ∈ (activeInnerPairs P).attach,
        alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
          (X.1 (activePairRep P u).1 (activePairRep P u).2) =
      ∏ u ∈ activeInnerPairs P, fSym2 u := by
    calc ∏ u ∈ (activeInnerPairs P).attach,
          alphaCount (innerEdgeCard P (activePairRep P u).1 (activePairRep P u).2)
            (X.1 (activePairRep P u).1 (activePairRep P u).2)
        = ∏ u ∈ (activeInnerPairs P).attach, fSym2 u.1 :=
          Finset.prod_congr rfl fun u _ ↦ (hfSym2_eq u).symm
      _ = ∏ u ∈ activeInnerPairs P, fSym2 u :=
          Finset.prod_attach (activeInnerPairs P) fSym2
  rw [hprod_attach]
  refine (Finset.prod_nbij (fun pq : P.InnerFace × P.InnerFace ↦ s(pq.1, pq.2))
    (fun pq hpq ↦ by
      have hpq' : pq.1 ≤ pq.2 ∧ innerEdgeCard P pq.1 pq.2 ≠ 0 :=
        (Finset.mem_filter.mp hpq).2
      exact Finset.mem_coe.mpr ((mem_activeInnerPairs_mk P pq.1 pq.2).mpr hpq'.2))
    (fun pq₁ hpq₁ pq₂ hpq₂ hsym ↦ by
      have h1' : pq₁.1 ≤ pq₁.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq₁)).2.1
      have h2'' : pq₂.1 ≤ pq₂.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq₂)).2.1
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact Prod.ext h1 h2'
      · have hle : pq₂.2 ≤ pq₂.1 := by
          calc pq₂.2 = pq₁.1 := h1.symm
            _ ≤ pq₁.2 := h1'
            _ = pq₂.1 := h2'
        have hpq2 : pq₂.1 = pq₂.2 := le_antisymm h2'' hle
        exact Prod.ext (h1.trans hpq2.symm) (h2'.trans hpq2))
    (fun u hu ↦ by
      have hu' : u ∈ activeInnerPairs P := Finset.mem_coe.mp hu
      let p := (activePairRep P ⟨u, hu'⟩).1
      let q := (activePairRep P ⟨u, hu'⟩).2
      have hne : innerEdgeCard P p q ≠ 0 := activePairRep_card_ne_zero P ⟨u, hu'⟩
      have hsym : s(p, q) = u := activePairRep_eq P ⟨u, hu'⟩
      rcases le_total p q with hpq | hqp
      · refine ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hpq, hne⟩), hsym⟩
      · refine ⟨(q, p), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hqp,
            by rwa [innerEdgeCard_comm]⟩), (Sym2.eq_swap.trans hsym)⟩)
    (fun _ _ ↦ rfl)).symm

/-- **Main plane-graph switching class size formula** (Theorem 4.8,
`main.tex:692-700`): for a mixed graph `M₀` on a 2-connected plane graph `P : G.PlaneGraph` with
inner face gain vector `y = faceGainVec P M₀`,
`|[G^\phi]| = ∑_{X ∈ \Gamma_G(y)} ∏_{p ≤ q, n_{pq} ≠ 0} \alpha_{x_{pq}}(n_{pq})`. -/
theorem card_switchingClass_planeGraph (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] [Fintype P.InnerFace] [LinearOrder P.InnerFace]
    (M₀ : MixedGraph G) [Fintype (PlaneGainMatrices P (faceGainVec P M₀))] :
    Nat.card M₀.switchingClass =
      ∑ X : PlaneGainMatrices P (faceGainVec P M₀),
        ∏ p : P.InnerFace,
          ∏ q ∈ (Finset.univ : Finset P.InnerFace).filter
              (fun q ↦ p ≤ q ∧ innerEdgeCard P p q ≠ 0),
            alphaCount (innerEdgeCard P p q) (X.1 p q) := by
  classical
  let _ : Finite M₀.switchingClass := inferInstance
  let _ : Fintype M₀.switchingClass := Fintype.ofFinite M₀.switchingClass
  have hpart :
      M₀.switchingClass ≃
        Σ X : PlaneGainMatrices P (faceGainVec P M₀),
          {M : M₀.switchingClass // planeGainMap P h2 M₀ M = X} :=
    (Equiv.sigmaFiberEquiv (planeGainMap P h2 M₀)).symm
  rw [Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact card_fiber_planeGainMap P h2 M₀ X

/-- **Number of switching equivalence classes of a 2-connected plane graph** (`main.tex:702-709`):
`|\Omega_{\mathcal{M}}(G)|` equals the number of fourth-root vectors `y : P.InnerFace → \Gamma_4`
for which `\Gamma_G(y)` is nonempty. -/
theorem card_switchingClasses_planeGraph (P : G.PlaneGraph) (h2 : G.IsVertexConnected 2)
    [Fintype V] [DecidableEq V] :
    Nat.card (SwitchingClasses G) =
      Nat.card {y : P.InnerFace → fourthRootsSubgroup //
        Nonempty (PlaneGainMatrices P (fun p ↦ ((y p : Circle) : ℂ)))} := by
  classical
  let _ : Finite P.InnerFace := inferInstance
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  let W := {y : P.InnerFace → fourthRootsSubgroup //
    Nonempty (PlaneGainMatrices P (fun p ↦ ((y p : Circle) : ℂ)))}
  let faceRoot (M : MixedGraph G) (p : P.InnerFace) : fourthRootsSubgroup :=
    (faceGainVec_mem_fourthRootsSubgroup P M p).choose
  have hfaceRoot (M : MixedGraph G) (p : P.InnerFace) :
      ((faceRoot M p : Circle) : ℂ) = faceGainVec P M p :=
    (faceGainVec_mem_fourthRootsSubgroup P M p).choose_spec
  have hface_nonempty (M : MixedGraph G) :
      Nonempty (PlaneGainMatrices P (fun p ↦ ((faceRoot M p : Circle) : ℂ))) := by
    have hvec : (fun p ↦ ((faceRoot M p : Circle) : ℂ)) = faceGainVec P M :=
      funext (hfaceRoot M)
    rw [hvec]
    exact ⟨planeGainMap P h2 M ⟨M, MixedGraph.IsSwitchingEquiv.refl M⟩⟩
  let toFun : SwitchingClasses G → W :=
    Quotient.lift
      (fun M ↦ ⟨faceRoot M, hface_nonempty M⟩)
      (fun M₁ M₂ hsw ↦ by
        apply Subtype.ext
        funext p
        apply Subtype.ext
        apply Circle.coe_injective
        rw [hfaceRoot M₁ p, hfaceRoot M₂ p, faceGainVec_apply, faceGainVec_apply]
        exact (MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk h2 P).mp hsw p)
  have hinj : Function.Injective toFun := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h M₁ =>
      induction q₂ using Quotient.inductionOn with
      | h M₂ =>
        apply Quotient.sound
        change M₁.IsSwitchingEquiv M₂
        rw [MixedGraph.isSwitchingEquiv_iff_forall_innerFaceWalk h2 P]
        intro p
        have hp := congrArg (fun x : W ↦ ((x.1 p : Circle) : ℂ)) hq
        change ((faceRoot M₁ p : Circle) : ℂ) = ((faceRoot M₂ p : Circle) : ℂ) at hp
        simpa [hfaceRoot M₁ p, hfaceRoot M₂ p] using hp
  have hsurj : Function.Surjective toFun := by
    rintro ⟨y, ⟨X⟩⟩
    obtain ⟨M, hface, -⟩ := exists_mixedGraph_realizing_planeGainMatrix P h2 X
    refine ⟨Quotient.mk _ M, Subtype.ext (funext fun p ↦ Subtype.ext (Circle.coe_injective ?_))⟩
    change ((faceRoot M p : Circle) : ℂ) = ((y p : Circle) : ℂ)
    rw [hfaceRoot M p, congrFun hface p]
  exact Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

end PlaneGainMatricesAndCounting

attribute [nolint defsWithUnderscore] IsPlaneGainMatrix PlaneGainMatrices dartGain faceGainVec
  innerEdgeCard planeGainMap sharedInnerDartFinset sharedInnerEdgeFinset sharedInnerGain

end Papers.arxiv_2103_13632
