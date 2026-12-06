module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.PolyTimeBFS

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Phase 1 for Metric $2$-GBST (Minimum-Threshold Spanning Tree)

This module implements Phase 1 of the polynomial-time $3$-approximation algorithm for metric
$2$-GBST (**Theorem 5**, `main.tex:307-318`):

* `gbstBestThresh`, `gbstBestRoot`, `gbstPhase1Table`, `gbstRestrictClusters`: locate the smallest
  distance threshold `wstar` at which some connected component hits every cluster, and build a BFS
  spanning tree table `T₁` on that component.
* `computableInPolyTime_gbstBestRoot`, `computableInPolyTime_gbstPhase1Table`,
  `computableInPolyTime_gbstRestrictClusters`: uniform multi-tape TM polynomial-time certificates.
* `gbstPhase1_spec`: certifies that `T₁` hits all clusters, every tree edge has weight `≤ wstar`,
  and `wstar ≤ graphBottleneckNat D opt` for every feasible $2$-GBST solution `opt`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Phase 1 definitions -/

/-- All pairwise distance entries `matGet D i j` (`i, j < D.length`). -/
@[expose] def gbstAllWeights (D : List (List ℕ)) : List ℕ :=
  (List.range D.length).flatMap fun i => (List.range D.length).map fun j => matGet D i j

/-- All pairwise distance entries sorted in non-decreasing order. -/
@[expose] def gbstSortedWeights (D : List (List ℕ)) : List ℕ :=
  (gbstAllWeights D).insertionSort (· ≤ ·)

/-- Undirected edges `(i, j)` (`i < j < D.length`) with weight `matGet D i j ≤ w`. -/
@[expose] def gbstThreshEdges (D : List (List ℕ)) (w : ℕ) : List (ℕ × ℕ) :=
  (List.range D.length).flatMap fun i =>
    ((List.range D.length).filter fun j => decide (i < j) && decide (matGet D i j ≤ w)).map
      fun j => (i, j)

/-- Test whether `comp` contains at least one vertex from every cluster in `clusters`. -/
@[expose] def gbstHitsAll (clusters : List (List ℕ)) (comp : List ℕ) : Bool :=
  clusters.all fun C => C.any fun v => decide (v ∈ comp)

/-- First start vertex `s < D.length` whose threshold-`w` component hits all clusters. -/
@[expose] def gbstGoodStart (D : List (List ℕ)) (clusters : List (List ℕ)) (w : ℕ) : Option ℕ :=
  (List.range D.length).find? fun s =>
    gbstHitsAll clusters (bfsReach (List.range D.length) (gbstThreshEdges D w) s)

/-- Smallest weight `w` in `D` for which some threshold-`w` component hits all clusters. -/
@[expose] def gbstBestThresh (D : List (List ℕ)) (clusters : List (List ℕ)) : ℕ :=
  ((gbstSortedWeights D).find? fun w => (gbstGoodStart D clusters w).isSome).getD 0

/-- Root vertex of the winning threshold component for `(D, clusters)`. -/
@[expose] def gbstBestRoot (D : List (List ℕ)) (clusters : List (List ℕ)) : ℕ :=
  (gbstGoodStart D clusters (gbstBestThresh D clusters)).getD 0

/-- Phase-1 BFS spanning tree table `T₁` for `(D, clusters)`. -/
@[expose] def gbstPhase1Table (D : List (List ℕ)) (clusters : List (List ℕ)) :
    List ((ℕ × ℕ) × ℕ) :=
  bfsTable (List.range D.length) (gbstThreshEdges D (gbstBestThresh D clusters))
    (gbstBestRoot D clusters)

/-- Restrict every cluster in `clusters` to vertices in `S₁`. -/
@[expose] def gbstRestrictClusters (clusters : List (List ℕ)) (S₁ : List ℕ) : List (List ℕ) :=
  clusters.map fun C => C.filter fun v => decide (v ∈ S₁)

theorem gbstRestrictClusters_length (clusters : List (List ℕ)) (S₁ : List ℕ) :
    (gbstRestrictClusters clusters S₁).length = clusters.length :=
  List.length_map _

theorem gbstRestrictClusters_getElem (clusters : List (List ℕ)) (S₁ : List ℕ)
    {i : ℕ} (hi : i < (gbstRestrictClusters clusters S₁).length) :
    (gbstRestrictClusters clusters S₁)[i] =
      (clusters[i]'(by rwa [gbstRestrictClusters_length] at hi)).filter fun v => decide (v ∈ S₁) :=
  List.getElem_map _

theorem gbstRestrictClusters_cons (C : List ℕ) (tl : List (List ℕ)) (S₁ : List ℕ) :
    gbstRestrictClusters (C :: tl) S₁ =
      (C.filter fun v => decide (v ∈ S₁)) :: gbstRestrictClusters tl S₁ :=
  rfl

theorem mem_flatten_gbstRestrictClusters {clusters : List (List ℕ)} {S₁ : List ℕ} {v : ℕ} :
    v ∈ (gbstRestrictClusters clusters S₁).flatten ↔ (∃ C ∈ clusters, v ∈ C) ∧ v ∈ S₁ := by
  simp only [gbstRestrictClusters, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hv⟩
    obtain ⟨hvC, hvS⟩ := List.mem_filter.mp hv
    exact ⟨⟨C, hC, hvC⟩, of_decide_eq_true hvS⟩
  · rintro ⟨⟨C, hC, hvC⟩, hvS⟩
    exact ⟨_, ⟨C, hC, rfl⟩, List.mem_filter.mpr ⟨hvC, decide_eq_true hvS⟩⟩

/-! ### Polynomial-time computability (`ComputableInPolyTime`) -/

/-- Producing `List.range (f x)` in binary list encoding from a unary-encoded length `f x`. -/
theorem computableInPolyTime_rangeNat {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have hu : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encNat :=
    unary_to_binary.comp (snd encIn encUnary)
  have h := mapWithInput (f := fun (_ : α) (n : ℕ) => n) (range.comp hf) hu
  have hEq : (fun x => (List.range (f x)).map fun n : ℕ => n) = fun x => List.range (f x) := by
    funext x; exact List.map_id _
  exact hEq ▸ h

private theorem computableInPolyTime_gbstAllWeights :
    ComputableInPolyTime gbstAllWeights KCenter.encDistMatrix (encList encNat) := by
  let encD := KCenter.encDistMatrix
  let encP := encPair encD encNat
  have hrD : ComputableInPolyTime (fun D : List (List ℕ) => List.range D.length)
      encD (encList encNat) := computableInPolyTime_rangeNat (length (encList encNat))
  have hinner : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ => (List.range p.1.length).map fun j => matGet p.1 p.2 j)
      encP (encList encNat) := by
    have hrP : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => List.range p.1.length)
        encP (encList encNat) := hrD.comp (fst encD encNat)
    exact mapWithInput hrP (computableInPolyTime_matGet.comp id')
  exact flatMapWithInput hrD hinner

private theorem computableInPolyTime_gbstSortedWeights :
    ComputableInPolyTime gbstSortedWeights KCenter.encDistMatrix (encList encNat) := by
  let encD := KCenter.encDistMatrix
  let encCmp := encCapturedComparison encD encNat
  have hl : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.1.2) encCmp encNat :=
    (snd encD encNat).comp (fst (encPair encD encNat) encNat)
  have hr : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => q.2) encCmp encNat :=
    snd (encPair encD encNat) encNat
  have hrel : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => decide (q.1.2 ≤ q.2))
      encCmp encBool := computableInPolyTime_binary_le' hl hr
  exact insertionSortWithInput (r := fun _ a b => a ≤ b) computableInPolyTime_gbstAllWeights hrel

private theorem computableInPolyTime_gbstThreshEdges :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => gbstThreshEdges p.1 p.2)
      (encPair KCenter.encDistMatrix encNat) (encList (encPair encNat encNat)) := by
  let encD := KCenter.encDistMatrix
  let encP := encPair encD encNat
  let encQ := encPair encP encNat
  let encR := encPair encQ encNat
  have hrP : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => List.range p.1.length)
      encP (encList encNat) :=
    computableInPolyTime_rangeNat ((length (encList encNat)).comp (fst encD encNat))
  have hinner : ComputableInPolyTime
      (fun q : (List (List ℕ) × ℕ) × ℕ =>
        ((List.range q.1.1.length).filter fun j =>
          decide (q.2 < j) && decide (matGet q.1.1 q.2 j ≤ q.1.2)).map fun j => (q.2, j))
      encQ (encList (encPair encNat encNat)) := by
    have hrQ : ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × ℕ => List.range q.1.1.length)
        encQ (encList encNat) := hrP.comp (fst encP encNat)
    have hD : ComputableInPolyTime (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1)
        encR encD := (fst encD encNat).comp ((fst encP encNat).comp (fst encQ encNat))
    have hw : ComputableInPolyTime (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2)
        encR encNat := (snd encD encNat).comp ((fst encP encNat).comp (fst encQ encNat))
    have hi : ComputableInPolyTime (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
        encR encNat := (snd encP encNat).comp (fst encQ encNat)
    have hj : ComputableInPolyTime (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ => r.2)
        encR encNat := snd encQ encNat
    have hget : ComputableInPolyTime
        (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ => matGet r.1.1.1 r.1.2 r.2) encR encNat :=
      computableInPolyTime_matGet.comp ((hD.prod hi).prod hj)
    have htest : ComputableInPolyTime
        (fun r : ((List (List ℕ) × ℕ) × ℕ) × ℕ =>
          decide (r.1.2 < r.2) && decide (matGet r.1.1.1 r.1.2 r.2 ≤ r.1.1.2)) encR encBool :=
      bool_and' (binary_lt' hi hj) (computableInPolyTime_binary_le' hget hw)
    have hfilt := filterWithInput
      (test := fun q j => decide (q.2 < j) && decide (matGet q.1.1 q.2 j ≤ q.1.2)) hrQ htest
    exact mapWithInput hfilt (hi.prod hj)
  exact flatMapWithInput hrP hinner

private theorem computableInPolyTime_gbstHitsAll :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => gbstHitsAll p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) encBool := by
  let encC := encList (encList encNat)
  let encP := encPair encC (encList encNat)
  let encQ := encPair encP (encList encNat)
  let encR := encPair encQ encNat
  have hcomp : ComputableInPolyTime (fun r : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => r.1.1.2)
      encR (encList encNat) := (snd encC (encList encNat)).comp ((fst encP (encList encNat)).comp
        (fst encQ encNat))
  have hany : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × List ℕ => q.2.any fun v => decide (v ∈ q.1.2))
      (encPair encP (encList encNat)) encBool :=
    anyWithInput (test := fun q v => decide (v ∈ q.1.2)) (snd encP (encList encNat))
      (decide_mem hcomp (snd encQ encNat))
  exact allWithInput (test := fun p C => C.any fun v => decide (v ∈ p.2))
    (fst encC (encList encNat)) hany

private theorem computableInPolyTime_gbstGoodStart :
    ComputableInPolyTime
      (fun p : (List (List ℕ) × List (List ℕ)) × ℕ => gbstGoodStart p.1.1 p.1.2 p.2)
      (encPair encGBSTInstance encNat) (encOption encNat) := by
  let encD := KCenter.encDistMatrix
  let encC := encList (encList encNat)
  let encP := encPair encGBSTInstance encNat
  let encQ := encPair encP encNat
  have hD : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × ℕ => p.1.1)
      encP encD := (fst encD encC).comp (fst encGBSTInstance encNat)
  have hrP : ComputableInPolyTime (fun p : (List (List ℕ) × List (List ℕ)) × ℕ =>
      List.range p.1.1.length) encP (encList encNat) :=
    computableInPolyTime_rangeNat ((length (encList encNat)).comp hD)
  have htest : ComputableInPolyTime
      (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ =>
        gbstHitsAll q.1.1.2 (bfsReach (List.range q.1.1.1.length)
          (gbstThreshEdges q.1.1.1 q.1.2) q.2))
      (encPair encP encNat) encBool := by
    have hqD : ComputableInPolyTime (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => q.1.1.1)
        encQ encD := hD.comp (fst encP encNat)
    have hqC : ComputableInPolyTime (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => q.1.1.2)
        encQ encC := (snd encD encC).comp ((fst encGBSTInstance encNat).comp (fst encP encNat))
    have hqw : ComputableInPolyTime (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => q.1.2)
        encQ encNat := (snd encGBSTInstance encNat).comp (fst encP encNat)
    have hqs : ComputableInPolyTime (fun q : ((List (List ℕ) × List (List ℕ)) × ℕ) × ℕ => q.2)
        encQ encNat := snd encP encNat
    have hV := hrP.comp (fst encP encNat)
    have hE := computableInPolyTime_gbstThreshEdges.comp (hqD.prod hqw)
    have hR := computableInPolyTime_bfsReach.comp ((hV.prod hE).prod hqs)
    exact computableInPolyTime_gbstHitsAll.comp (hqC.prod hR)
  exact findWithInput
    (test := fun p s =>
      gbstHitsAll p.1.2 (bfsReach (List.range p.1.1.length) (gbstThreshEdges p.1.1 p.2) s))
    hrP htest

/-- `gbstBestThresh` is computable in polynomial time. -/
theorem computableInPolyTime_gbstBestThresh :
    ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
        gbstBestThresh inst.1 inst.2)
      encGBSTInstance encNat :=
  optionGetDWithInput
    (findWithInput (test := fun inst w => (gbstGoodStart inst.1 inst.2 w).isSome)
      (computableInPolyTime_gbstSortedWeights.comp
        (fst KCenter.encDistMatrix (encList (encList encNat))))
      (optionIsSome computableInPolyTime_gbstGoodStart))
    (const 0)

/-- `gbstBestRoot` is computable in polynomial time. -/
theorem computableInPolyTime_gbstBestRoot :
    ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
        gbstBestRoot inst.1 inst.2)
      encGBSTInstance encNat :=
  optionGetDWithInput
    (computableInPolyTime_gbstGoodStart.comp (id'.prod computableInPolyTime_gbstBestThresh))
    (const 0)

/-- `gbstPhase1Table` is computable in polynomial time. -/
theorem computableInPolyTime_gbstPhase1Table :
    ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
        gbstPhase1Table inst.1 inst.2)
      encGBSTInstance (encList encBfsEntry) := by
  let encD := KCenter.encDistMatrix
  let encC := encList (encList encNat)
  have hV : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      List.range inst.1.length) encGBSTInstance (encList encNat) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_rangeNat ((length (encList encNat)).comp (fst encD encC))
  have hE : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      gbstThreshEdges inst.1 (gbstBestThresh inst.1 inst.2))
      encGBSTInstance (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_gbstThreshEdges.comp
        ((fst encD encC).prod computableInPolyTime_gbstBestThresh)
  have harg : ComputableInPolyTime (fun inst : List (List ℕ) × List (List ℕ) =>
      ((List.range inst.1.length, gbstThreshEdges inst.1 (gbstBestThresh inst.1 inst.2)),
        gbstBestRoot inst.1 inst.2))
      encGBSTInstance (encPair encVertsEdges encNat) :=
    (hV.prod hE).prod computableInPolyTime_gbstBestRoot
  simpa only [gbstPhase1Table, Function.comp_def] using computableInPolyTime_bfsTable.comp harg

/-- `gbstRestrictClusters` is computable in polynomial time. -/
theorem computableInPolyTime_gbstRestrictClusters :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ => gbstRestrictClusters p.1 p.2)
      (encPair (encList (encList encNat)) (encList encNat)) (encList (encList encNat)) := by
  let encL := encList encNat
  let encC := encList encL
  let encP := encPair encC encL
  let encQ := encPair encP encL
  have hS : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List ℕ) × List ℕ) × ℕ => r.1.1.2) (encPair encQ encNat) encL :=
    (snd encC encL).comp ((fst encP encL).comp (fst encQ encNat))
  have hinner : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × List ℕ => q.2.filter fun v => decide (v ∈ q.1.2))
      encQ encL :=
    filterWithInput (test := fun q v => decide (v ∈ q.1.2))
      (snd encP encL) (decide_mem hS (snd encQ encNat))
  exact mapWithInput (fst encC encL) hinner

/-! ### Phase 1 correctness and optimality lower bound -/

private theorem mem_gbstThreshEdges_iff (D : List (List ℕ)) (w : ℕ) (e : ℕ × ℕ) :
    e ∈ gbstThreshEdges D w ↔
      e.1 < D.length ∧ e.2 < D.length ∧ e.1 < e.2 ∧ matGet D e.1 e.2 ≤ w := by
  simp only [gbstThreshEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hlt, hle⟩, rfl⟩; exact ⟨hi, hj, hlt, hle⟩
  · rintro ⟨hi, hj, hlt, hle⟩; exact ⟨e.1, hi, e.2, ⟨hj, hlt, hle⟩, Prod.eta e⟩

/-- Phase 1 specification: `gbstPhase1Table` produces a BFS spanning tree `T₁` on `S₁` hitting
every cluster with all edge weights `≤ gbstBestThresh D clusters ≤ opt`. -/
theorem gbstPhase1_spec {D : List (List ℕ)} {clusters : List (List ℕ)}
    (hinst : IsEncodedMetricTwoGBSTInstance D clusters) (hpos : 0 < D.length) :
    let wstar := gbstBestThresh D clusters
    let root := gbstBestRoot D clusters
    let tbl := gbstPhase1Table D clusters
    let S₁ := bfsVerts tbl
    root < D.length ∧
    S₁.Nodup ∧
    root ∈ S₁ ∧
    (∀ v ∈ S₁, v < D.length) ∧
    (∀ C ∈ clusters, ∃ v ∈ C, v ∈ S₁) ∧
    bfsDepth tbl root = 0 ∧
    bfsParent tbl root = root ∧
    (∀ v ∈ S₁, v ≠ root →
      bfsParent tbl v ∈ S₁ ∧
      bfsDepth tbl (bfsParent tbl v) + 1 = bfsDepth tbl v ∧
      matGet D v (bfsParent tbl v) ≤ wstar) ∧
    (∀ verts edges, IsFeasibleEncodedGBST D clusters verts edges →
      wstar ≤ graphBottleneckNat D (edgeListGraph D verts edges)) := by
  dsimp only
  set wstar := gbstBestThresh D clusters
  set root := gbstBestRoot D clusters
  set tbl := gbstPhase1Table D clusters
  set S₁ := bfsVerts tbl
  obtain ⟨hK, h2inst⟩ := isEncodedMetricTwoGBSTInstance_iff.mp hinst
  have hVnd : (List.range D.length).Nodup := List.nodup_range
  have hVb : ∀ v ∈ List.range D.length, v < D.length := fun v hv => List.mem_range.mp hv
  have hgood_of_feas : ∀ verts edges, IsFeasibleEncodedGBST D clusters verts edges →
      let B := graphBottleneckNat D (edgeListGraph D verts edges)
      B ∈ gbstSortedWeights D ∧ (gbstGoodStart D clusters B).isSome = true := by
    intro verts edges hfeas
    obtain ⟨hT, hhits⟩ := isFeasibleEncodedGBST_iff.mp hfeas
    dsimp only
    set B := graphBottleneckNat D (edgeListGraph D verts edges)
    have hperm := List.perm_insertionSort (· ≤ ·) (gbstAllWeights D)
    have hB_mem : B ∈ gbstSortedWeights D := by
      refine hperm.symm.subset ?_
      simp only [gbstAllWeights, List.mem_flatMap, List.mem_range, List.mem_map]
      by_cases h2 : 2 ≤ Fintype.card (selectedVerts D verts)
      · have hex : ∃ x y : selectedVerts D verts,
            (edgeListGraph D verts edges).Adj x y ∧ TSP.finDist D x.1 y.1 = B := by
          by_contra hall
          push Not at hall
          have hB_pos : 0 < B := by
            by_contra h0
            have hBz : B = 0 := by omega
            obtain ⟨x, y, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 <
              Fintype.card (selectedVerts D verts))
            obtain ⟨p⟩ := hT.1 x y
            cases p with
            | nil => exact hne rfl
            | cons hab _ =>
              have hle := graphBottleneckNat_le_iff.mp le_rfl _ _ hab
              exact hall _ _ hab (by omega)
          have hle : B ≤ B - 1 := graphBottleneckNat_le_iff.mpr fun x y hxy => by
            have := graphBottleneckNat_le_iff.mp le_rfl x y hxy; have := hall x y hxy; omega
          omega
        obtain ⟨x, y, _, hxy⟩ := hex
        exact ⟨x.1.1, x.1.2, y.1.1, y.1.2, hxy⟩
      · have hsub : Subsingleton (selectedVerts D verts) :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hBz : B = 0 := Nat.eq_zero_of_le_zero <| graphBottleneckNat_le_iff.mpr fun x y hxy =>
          absurd (Subsingleton.elim x y) hxy.ne
        exact ⟨0, hpos, 0, hpos, by rw [hBz]; exact hK.dist_self 0 hpos⟩
    refine ⟨hB_mem, ?_⟩
    obtain ⟨v0⟩ := hT.1.nonempty
    have hv0_sel : (v0.1 : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
      mem_selectedVerts.mpr (List.mem_range.mpr v0.1.2)
    have hhits_v0 : gbstHitsAll clusters
        (bfsReach (List.range D.length) (gbstThreshEdges D B) v0.1.1) = true := by
      simp only [gbstHitsAll, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
      intro C hC
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨x, ⟨hxV, hxC⟩, _⟩ := hhits ⟨idx, hidx⟩
      refine ⟨x.1, hxC, ?_⟩
      have hx_sel : x ∈ selectedVerts D (List.range D.length) :=
        mem_selectedVerts.mpr (List.mem_range.mpr x.2)
      rw [mem_bfsReach_iff_reachable hVb ⟨v0.1, hv0_sel⟩ ⟨x, hx_sel⟩]
      have hwalk : ∀ {u w : selectedVerts D verts}
          (p : (edgeListGraph D verts edges).Walk u w),
          (edgeListGraph D (List.range D.length) (gbstThreshEdges D B)).Reachable
            ⟨u.1, mem_selectedVerts.mpr (List.mem_range.mpr u.1.2)⟩
            ⟨w.1, mem_selectedVerts.mpr (List.mem_range.mpr w.1.2)⟩ := by
        intro u w p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab q ih =>
          have hle : matGet D a.1.1 b.1.1 ≤ B := graphBottleneckNat_le_iff.mp le_rfl a b hab
          have ha_sel : a.1 ∈ selectedVerts D (List.range D.length) :=
            mem_selectedVerts.mpr (List.mem_range.mpr a.1.2)
          have hb_sel : b.1 ∈ selectedVerts D (List.range D.length) :=
            mem_selectedVerts.mpr (List.mem_range.mpr b.1.2)
          have hne : (⟨a.1, ha_sel⟩ : selectedVerts D (List.range D.length)) ≠ ⟨b.1, hb_sel⟩ :=
            fun h => hab.ne (Subtype.ext (congrArg (fun z : selectedVerts D (List.range D.length) =>
              z.1) h))
          have hne_val : a.1.1 ≠ b.1.1 := fun h => hne (Subtype.ext (Fin.ext h))
          have hadj : (edgeListGraph D (List.range D.length) (gbstThreshEdges D B)).Adj
              ⟨a.1, ha_sel⟩ ⟨b.1, hb_sel⟩ := by
            refine edgeListGraph_adj.mpr ⟨hne, ?_⟩
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · exact Or.inl ((mem_gbstThreshEdges_iff D B _).mpr ⟨a.1.2, b.1.2, hlt, hle⟩)
            · have hsym : matGet D b.1.1 a.1.1 = matGet D a.1.1 b.1.1 :=
                h2inst.dist_ok.symm b.1.1 b.1.2 a.1.1 a.1.2
              exact Or.inr ((mem_gbstThreshEdges_iff D B _).mpr
                ⟨b.1.2, a.1.2, hgt, by rw [hsym]; exact hle⟩)
          exact hadj.reachable.trans ih
      obtain ⟨p⟩ := hT.1 v0 ⟨x, hxV⟩
      exact hwalk p
    cases hf : gbstGoodStart D clusters B with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf v0.1.1 (List.mem_range.mpr v0.1.2)
      rw [hhits_v0] at hnone; simp at hnone
    | some _ => rfl
  have hex_good : ∃ w ∈ gbstSortedWeights D, (gbstGoodStart D clusters w).isSome = true := by
    have hne : (Finset.univ : Finset (Fin D.length × Fin D.length)).Nonempty :=
      ⟨(⟨0, hpos⟩, ⟨0, hpos⟩), Finset.mem_univ _⟩
    obtain ⟨pmax, _, hpmax⟩ := Finset.exists_max_image _ (fun p : Fin D.length × Fin D.length =>
      matGet D p.1.1 p.2.1) hne
    set w := matGet D pmax.1.1 pmax.2.1
    have hw_mem : w ∈ gbstAllWeights D := by
      simp only [gbstAllWeights, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨pmax.1.1, pmax.1.2, pmax.2.1, pmax.2.2, rfl⟩
    have hperm := List.perm_insertionSort (· ≤ ·) (gbstAllWeights D)
    refine ⟨w, hperm.symm.subset hw_mem, ?_⟩
    have hhits0 : gbstHitsAll clusters
        (bfsReach (List.range D.length) (gbstThreshEdges D w) 0) = true := by
      simp only [gbstHitsAll, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
      intro C hC
      obtain ⟨hsz1, _, _⟩ := h2inst.clusters_size C hC
      obtain ⟨v, _, hvC⟩ := List.exists_cons_of_ne_nil (l := C)
        (by intro h; rw [h] at hsz1; simp at hsz1)
      have hv_in : v ∈ C := hvC ▸ List.mem_cons_self
      have hv_lt : v < D.length := h2inst.clusters_bounds C hC v hv_in
      refine ⟨v, hv_in, ?_⟩
      have h0_sel : (⟨0, hpos⟩ : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
        mem_selectedVerts.mpr (List.mem_range.mpr hpos)
      have hv_sel : (⟨v, hv_lt⟩ : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
        mem_selectedVerts.mpr (List.mem_range.mpr hv_lt)
      rw [mem_bfsReach_iff_reachable hVb ⟨⟨0, hpos⟩, h0_sel⟩ ⟨⟨v, hv_lt⟩, hv_sel⟩]
      by_cases hv0 : v = 0
      · subst hv0; exact SimpleGraph.Reachable.refl _
      · have h0v : matGet D 0 v ≤ w := hpmax (⟨0, hpos⟩, ⟨v, hv_lt⟩) (Finset.mem_univ _)
        have hne_v : (⟨⟨0, hpos⟩, h0_sel⟩ : selectedVerts D (List.range D.length)) ≠
            ⟨⟨v, hv_lt⟩, hv_sel⟩ := fun h => hv0 (congrArg (fun z => z.1.1) h).symm
        exact (edgeListGraph_adj.mpr ⟨hne_v, Or.inl ((mem_gbstThreshEdges_iff D w _).mpr
          ⟨hpos, hv_lt, Nat.pos_of_ne_zero hv0, h0v⟩)⟩).reachable
    cases hf : gbstGoodStart D clusters w with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf 0 (List.mem_range.mpr hpos)
      rw [hhits0] at hnone; simp at hnone
    | some _ => rfl
  have hfind_w : (gbstSortedWeights D).find? (fun w => (gbstGoodStart D clusters w).isSome) =
      some wstar := by
    cases hf : (gbstSortedWeights D).find? (fun w => (gbstGoodStart D clusters w).isSome) with
    | none =>
      exfalso
      obtain ⟨w, hw_mem, hw_ok⟩ := hex_good
      have hnone := List.find?_eq_none.mp hf w hw_mem
      rw [hw_ok] at hnone; simp at hnone
    | some w =>
      have hw_eq : wstar = w := by simp [wstar, gbstBestThresh, hf]
      rw [hw_eq]
  have hgood_wstar : (gbstGoodStart D clusters wstar).isSome = true :=
    List.find?_some (p := fun w => (gbstGoodStart D clusters w).isSome) hfind_w
  have hfind_r : gbstGoodStart D clusters wstar = some root := by
    cases hf : gbstGoodStart D clusters wstar with
    | none => rw [hf] at hgood_wstar; simp at hgood_wstar
    | some r =>
      have hr_eq : root = r := by simp [root, gbstBestRoot, wstar, hf]
      rw [hr_eq]
  have hroot_lt : root < D.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind_r)
  have hroot_hits : gbstHitsAll clusters
      (bfsReach (List.range D.length) (gbstThreshEdges D wstar) root) = true :=
    List.find?_some (p := fun s =>
      gbstHitsAll clusters (bfsReach (List.range D.length) (gbstThreshEdges D wstar) s)) hfind_r
  have hroot_sel : (⟨root, hroot_lt⟩ : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
    mem_selectedVerts.mpr (List.mem_range.mpr hroot_lt)
  obtain ⟨hSnd, hSsub, hSreach, hd0, hp0, hSstep⟩ :=
    bfsTable_spec hVnd hVb ⟨⟨root, hroot_lt⟩, hroot_sel⟩
  have hmem_S1_iff : ∀ v : ℕ, v ∈ S₁ ↔ v ∈ bfsReach (List.range D.length)
      (gbstThreshEdges D wstar) root := by
    intro v
    constructor
    · intro hv
      have hv_lt : v < D.length := List.mem_range.mp (hSsub v hv)
      have hv_sel : (⟨v, hv_lt⟩ : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
        mem_selectedVerts.mpr (List.mem_range.mpr hv_lt)
      exact (mem_bfsReach_iff_reachable hVb ⟨⟨root, hroot_lt⟩, hroot_sel⟩
        ⟨⟨v, hv_lt⟩, hv_sel⟩).mpr ((hSreach ⟨⟨v, hv_lt⟩, hv_sel⟩).mp hv)
    · intro hv
      have hv_lt : v < D.length := List.mem_range.mp
        (bfsReach_subset (List.mem_range.mpr hroot_lt) v hv)
      have hv_sel : (⟨v, hv_lt⟩ : Fin D.length) ∈ selectedVerts D (List.range D.length) :=
        mem_selectedVerts.mpr (List.mem_range.mpr hv_lt)
      exact (hSreach ⟨⟨v, hv_lt⟩, hv_sel⟩).mpr
        ((mem_bfsReach_iff_reachable hVb ⟨⟨root, hroot_lt⟩, hroot_sel⟩
          ⟨⟨v, hv_lt⟩, hv_sel⟩).mp hv)
  refine ⟨hroot_lt, hSnd,
    (hSreach ⟨⟨root, hroot_lt⟩, hroot_sel⟩).mpr (SimpleGraph.Reachable.refl _),
    fun v hv => List.mem_range.mp (hSsub v hv), ?_, hd0, hp0, ?_, ?_⟩
  · intro C hC
    simp only [gbstHitsAll, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hroot_hits
    obtain ⟨v, hvC, hvR⟩ := hroot_hits C hC
    exact ⟨v, hvC, (hmem_S1_iff v).mpr hvR⟩
  · intro v hv hne
    obtain ⟨hp_mem, hp_d, hp_e⟩ := hSstep v hv hne
    refine ⟨hp_mem, hp_d, ?_⟩
    rcases hp_e with h1 | h2
    · exact ((mem_gbstThreshEdges_iff D wstar _).mp h1).2.2.2
    · have h2' := (mem_gbstThreshEdges_iff D wstar _).mp h2
      have hsym : matGet D (bfsParent tbl v) v = matGet D v (bfsParent tbl v) :=
        h2inst.dist_ok.symm (bfsParent tbl v) h2'.1 v h2'.2.1
      rw [← hsym]
      exact h2'.2.2.2
  · intro verts edges hfeas
    obtain ⟨hB_mem, hB_ok⟩ := hgood_of_feas verts edges hfeas
    have hpair : (gbstSortedWeights D).Pairwise (· ≤ ·) :=
      List.pairwise_insertionSort (· ≤ ·) (gbstAllWeights D)
    have hfirst_le : ∀ (L : List ℕ) (p : ℕ → Bool) (w B : ℕ),
        L.Pairwise (· ≤ ·) → L.find? p = some w → B ∈ L → p B = true → w ≤ B := by
      intro L p w B hp hfind hB hpB
      induction L with
      | nil => simp at hB
      | cons a t ih =>
        rw [List.find?_cons] at hfind
        cases hpa : p a
        · rw [hpa] at hfind
          rcases List.mem_cons.mp hB with rfl | hBt
          · rw [hpa] at hpB; simp at hpB
          · exact ih (List.pairwise_cons.mp hp).2 hfind hBt
        · rw [hpa] at hfind
          injection hfind with haw
          subst haw
          rcases List.mem_cons.mp hB with rfl | hBt
          · exact le_rfl
          · exact (List.pairwise_cons.mp hp).1 B hBt
    exact hfirst_le (gbstSortedWeights D) (fun w => (gbstGoodStart D clusters w).isSome)
      wstar _ hpair hfind_w hB_mem hB_ok

end Papers.arxiv_2111_05780
