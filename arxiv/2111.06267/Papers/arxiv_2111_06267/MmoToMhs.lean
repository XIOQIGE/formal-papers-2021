module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MinMaxOutdegreePolyTime

/-!
# Reduction `MinMaxOutdegree → MajorityHarmlessSet` (Section 4, Theorem 3)

This module defines the polynomial-time reduction `mmoToMHS` from `MinMaxOutdegree` to
`MajorityHarmlessSet` (`main.tex:702–1223`) and proves its combinatorial correctness
(`mmoToMHS_mem_iff`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

section Construction

/-- Fixed NO instance of `MajorityHarmlessSet`: `K_3` with target `1`. -/
@[expose] def mhsNoInstance : MajorityHarmlessSetInstance :=
  ⟨⟨[0, 1, 2], [(0, 1), (0, 2), (1, 2)]⟩, 1⟩

theorem mhsNoInstance_not_mem : mhsNoInstance ∉ MajorityHarmlessSet := by
  classical
  rintro ⟨S, hS, hcard⟩
  have hcard1 : 1 ≤ S.card := hcard
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard1)
  have hne : ∃ v : {v // v ∈ mhsNoInstance.graph.vertices}, v ≠ u := by
    have h01 : (0 : ℕ) ∈ mhsNoInstance.graph.vertices := by simp [mhsNoInstance]
    have h1 : (1 : ℕ) ∈ mhsNoInstance.graph.vertices := by simp [mhsNoInstance]
    by_cases hu0 : u.val = 0
    · exact ⟨⟨1, h1⟩, fun h => by have hv := congrArg Subtype.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, h01⟩, fun h => hu0 (congrArg Subtype.val h).symm⟩
  obtain ⟨v, hvu⟩ := hne
  have hdegv : mhsNoInstance.toSimpleGraph.degree v = 2 := by
    have hsub : (mhsNoInstance.toSimpleGraph.neighborFinset v) =
        Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      rcases v with ⟨vv, hvv⟩; rcases w with ⟨vw, hvw⟩
      simp only [mhsNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hvv hvw
      rw [MajorityHarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj,
        Graph.toSimpleGraph_adj]
      rcases hvv with rfl | rfl | rfl <;> rcases hvw with rfl | rfl | rfl <;>
        simp [mhsNoInstance, Subtype.ext_iff]
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hc : Fintype.card {v // v ∈ mhsNoInstance.graph.vertices} = 3 := by
      simpa [mhsNoInstance] using mhsNoInstance.graph.card_vertexSubtype
    rw [Finset.card_univ, hc]
  have htv : majorityThreshold mhsNoInstance.toSimpleGraph v = 1 := by
    rw [majorityThreshold_def]
    rw [hdegv]
  have hlt := hS v
  rw [htv, degIn_eq_card_filter] at hlt
  have hadj : mhsNoInstance.toSimpleGraph.Adj v u := by
    rw [MajorityHarmlessSetInstance.toSimpleGraph_def, Graph.induced_adj,
      Graph.toSimpleGraph_adj]
    rcases v with ⟨vv, hvv⟩; rcases u with ⟨vu, hvu'⟩
    have hvv' : vv = 0 ∨ vv = 1 ∨ vv = 2 := by simpa [mhsNoInstance] using hvv
    have hvu'' : vu = 0 ∨ vu = 1 ∨ vu = 2 := by simpa [mhsNoInstance] using hvu'
    have hne' : vv ≠ vu := fun h => hvu (Subtype.ext h)
    rcases hvv' with rfl | rfl | rfl <;> rcases hvu'' with rfl | rfl | rfl <;>
      simp_all [mhsNoInstance]
  have hpos : 0 < (S.filter (mhsNoInstance.toSimpleGraph.Adj v)).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  omega

theorem mhsNoInstance_treewidth_le : mhsNoInstance.toSimpleGraph.treewidth ≤ 2 := by
  have hc : Nat.card {v // v ∈ mhsNoInstance.graph.vertices} = 3 := by
    simpa [mhsNoInstance] using mhsNoInstance.graph.natCard_vertexSubtype
  exact (treewidth_le_natCard_sub_one _).trans (by rw [hc])

/-- Executable check for `x.ValidWeights`: `1 ≤ x.r` and every adjacent pair has
`edgeWeight ≥ 1`. -/
@[expose] def validMMOBool (x : MinMaxOutdegreeInstance) : Bool :=
  let N := x.graph.distinctVertices.length
  decide (1 ≤ x.r) && (List.range N).all fun ia =>
    (List.range N).all fun ib =>
      let u := x.graph.distinctVertices.getD ia 0
      let v := x.graph.distinctVertices.getD ib 0
      !decide (ia ≠ ib && x.graph.adjBool u v) || decide (1 ≤ x.edgeWeight u v)

theorem validMMOBool_eq_true_iff (x : MinMaxOutdegreeInstance) :
    validMMOBool x = true ↔ x.ValidWeights := by
  let N := x.graph.distinctVertices.length
  unfold validMMOBool
  rw [MinMaxOutdegreeInstance.ValidWeights_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, hall⟩
    refine ⟨hr, fun u v hadj => ?_⟩
    let ia := x.graph.vertexEquiv.symm u
    let ib := x.graph.vertexEquiv.symm v
    have h1 := hall ia.val ia.isLt ib.val ib.isLt
    have hua : x.graph.distinctVertices.getD ia.val 0 = u.val := by
      have := x.graph.vertexEquiv_apply ia
      simp only [Equiv.apply_symm_apply, ia] at this
      exact this.symm
    have hvb : x.graph.distinctVertices.getD ib.val 0 = v.val := by
      have := x.graph.vertexEquiv_apply ib
      simp only [Equiv.apply_symm_apply, ib] at this
      exact this.symm
    have hne : ia.val ≠ ib.val := fun heq =>
      hadj.ne (x.graph.vertexEquiv.symm.injective (Fin.ext heq))
    have hadjBool : x.graph.adjBool u.val v.val = true := by
      rw [Graph.adjBool_eq_true_iff]
      exact Graph.induced_adj.mp hadj
    rw [hua, hvb] at h1
    rcases h1 with hfalse | hge
    · exact absurd ⟨hne, hadjBool⟩ hfalse
    · exact hge
  · rintro ⟨hr, hval⟩
    refine ⟨hr, fun ia hia ib hib => ?_⟩
    by_cases hcond : ia ≠ ib ∧
        x.graph.adjBool (x.graph.distinctVertices.getD ia 0)
          (x.graph.distinctVertices.getD ib 0) = true
    · right
      let u := x.graph.vertexEquiv ⟨ia, hia⟩
      let v := x.graph.vertexEquiv ⟨ib, hib⟩
      have hua := x.graph.vertexEquiv_apply ⟨ia, hia⟩
      have hvb := x.graph.vertexEquiv_apply ⟨ib, hib⟩
      have hadj : x.toSimpleGraph.Adj u v := by
        rw [MinMaxOutdegreeInstance.toSimpleGraph_def, Graph.induced_adj,
          ← Graph.adjBool_eq_true_iff, hua, hvb]
        exact hcond.2
      rw [← hua, ← hvb]
      exact hval u v hadj
    · left
      exact hcond

/-- Canonical ordered edge list `((u, v), w)` on `0 ≤ u < v < N` for `MinMaxOutdegreeInstance`. -/
@[expose] def mhsEdges (x : MinMaxOutdegreeInstance) : List ((ℕ × ℕ) × ℕ) :=
  let N := x.graph.distinctVertices.length
  (List.range N).flatMap fun u =>
    ((List.range N).filter fun v =>
      decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
        (x.graph.distinctVertices.getD v 0)).map fun v =>
      ((u, v), x.edgeWeight (x.graph.distinctVertices.getD u 0)
        (x.graph.distinctVertices.getD v 0))

/-- Weighted degree of vertex index `u < N` in `mhsEdges x`. -/
@[expose] def mhsDw (x : MinMaxOutdegreeInstance) (u : ℕ) : ℕ :=
  (mhsEdges x).foldl (fun acc p => acc + if p.1.1 = u ∨ p.1.2 = u then p.2 else 0) 0

/-- Strict upper bound on edge weights in `mhsEdges x`. -/
@[expose] def mhsWMax (x : MinMaxOutdegreeInstance) : ℕ :=
  (mhsEdges x).foldl (fun acc p => max acc p.2) 0 + 1

/-- Strict upper bound on weighted degrees in `mhsEdges x`. -/
@[expose] def mhsDMax (x : MinMaxOutdegreeInstance) : ℕ :=
  (mhsEdges x).foldl (fun acc p => acc + p.2) 0 + 1

/-- Upper bound on the number of gadget triangles attached to any core vertex. -/
@[expose] def mhsTriCap (x : MinMaxOutdegreeInstance) : ℕ :=
  2 * (x.r + 1) + (x.r + 2) + 6

/-- Non-triangle degree of `t₁` vertex `(eIdx, side, i)` in an edge of weight `w`. -/
@[expose] def mhsNT1 (w i : ℕ) : ℕ :=
  2 + (if i + 1 < w then 1 else 0) + (if 0 < i then 1 else 0)

/-- Starting vertex ID offset for `t₁` gadget vertices. -/
@[expose] def mhsOffT1 (x : MinMaxOutdegreeInstance) : ℕ :=
  x.graph.distinctVertices.length

/-- Starting vertex ID offset for `t₂` gadget vertices. -/
@[expose] def mhsOffT2 (x : MinMaxOutdegreeInstance) : ℕ :=
  mhsOffT1 x + 2 * (mhsEdges x).length * mhsWMax x

/-- Starting vertex ID offset for pendant vertices. -/
@[expose] def mhsOffPend (x : MinMaxOutdegreeInstance) : ℕ :=
  mhsOffT2 x + 3 * (mhsEdges x).length * mhsWMax x

/-- Starting vertex ID offset for degree-forcing triangle vertices. -/
@[expose] def mhsOffTri (x : MinMaxOutdegreeInstance) : ℕ :=
  mhsOffPend x + x.graph.distinctVertices.length * mhsDMax x

/-- Vertex ID of original vertex `u`. -/
@[expose] def mhsVOrig (u : ℕ) : ℕ := u

/-- Vertex ID of `t₁` vertex `(eIdx, side, i)`. -/
@[expose] def mhsVT1 (x : MinMaxOutdegreeInstance) (eIdx side i : ℕ) : ℕ :=
  mhsOffT1 x + (eIdx * 2 + side) * mhsWMax x + i

/-- Vertex ID of `t₂` vertex `(eIdx, kind, i)`. -/
@[expose] def mhsVT2 (x : MinMaxOutdegreeInstance) (eIdx kind i : ℕ) : ℕ :=
  mhsOffT2 x + (eIdx * 3 + kind) * mhsWMax x + i

/-- Vertex ID of the `j`-th pendant vertex attached to original vertex `u`. -/
@[expose] def mhsVPend (x : MinMaxOutdegreeInstance) (u j : ℕ) : ℕ :=
  mhsOffPend x + u * mhsDMax x + j

/-- Vertex ID of the first vertex `A` in the `tIdx`-th triangle attached to core vertex `z`. -/
@[expose] def mhsVTriA (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) : ℕ :=
  mhsOffTri x + 3 * (z * mhsTriCap x + tIdx)

/-- Vertex ID of the second vertex `B` in the `tIdx`-th triangle attached to core vertex `z`. -/
@[expose] def mhsVTriB (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) : ℕ :=
  mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 1

/-- Vertex ID of the third vertex `C` in the `tIdx`-th triangle attached to core vertex `z`. -/
@[expose] def mhsVTriC (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) : ℕ :=
  mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 2

/-- Core (non-triangle) vertices of `mmoToMHSMain x`, paired with their triangle count. -/
@[expose] def mhsCoreWithTris (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  let N := x.graph.distinctVertices.length
  let es := mhsEdges x
  let lOrig := (List.range N).map fun u =>
    let dw := mhsDw x u
    let tris := if decide (2 * (x.r + 1) < dw) then x.r + 2
      else 2 * ((x.r + 1) - (dw + 1) / 2)
    (mhsVOrig u, tris)
  let lPend := (List.range N).flatMap fun u =>
    let dw := mhsDw x u
    if decide (2 * (x.r + 1) < dw) then
      (List.range (dw - x.r)).map fun j => (mhsVPend x u j, 2)
    else []
  let lT1 := (List.range es.length).flatMap fun eIdx =>
    let w := (es.getD eIdx ((0, 0), 0)).2
    (List.range 2).flatMap fun side =>
      (List.range w).map fun i => (mhsVT1 x eIdx side i, mhsNT1 w i + 1)
  let lT2 := (List.range es.length).flatMap fun eIdx =>
    let w := (es.getD eIdx ((0, 0), 0)).2
    let k0 := (List.range w).map fun i => (mhsVT2 x eIdx 0 i, 1)
    let k1 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 1 i, 1)
    let k2 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 2 i, 1)
    k0 ++ k1 ++ k2
  lOrig ++ lPend ++ lT1 ++ lT2

/-- Edge list of the main gadget `mmoToMHSMain x`. -/
@[expose] def mhsMainEdges (x : MinMaxOutdegreeInstance) : List (ℕ × ℕ) :=
  let N := x.graph.distinctVertices.length
  let es := mhsEdges x
  let eOrigT1 := (List.range es.length).flatMap fun eIdx =>
    let p := es.getD eIdx ((0, 0), 0)
    let u := p.1.1
    let v := p.1.2
    let w := p.2
    (List.range w).flatMap fun i =>
      [(mhsVOrig u, mhsVT1 x eIdx 0 i), (mhsVOrig v, mhsVT1 x eIdx 1 i)]
  let eOrigPend := (List.range N).flatMap fun u =>
    let dw := mhsDw x u
    if decide (2 * (x.r + 1) < dw) then
      (List.range (dw - x.r)).map fun j => (mhsVOrig u, mhsVPend x u j)
    else []
  let eT1T2 := (List.range es.length).flatMap fun eIdx =>
    let w := (es.getD eIdx ((0, 0), 0)).2
    let e0 := (List.range w).flatMap fun i =>
      [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 0 i), (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 0 i)]
    let e1 := (List.range (w - 1)).flatMap fun i =>
      [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 1 i), (mhsVT1 x eIdx 1 (i + 1), mhsVT2 x eIdx 1 i)]
    let e2 := (List.range (w - 1)).flatMap fun i =>
      [(mhsVT1 x eIdx 0 (i + 1), mhsVT2 x eIdx 2 i), (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 2 i)]
    e0 ++ e1 ++ e2
  let eTris := (mhsCoreWithTris x).flatMap fun zc =>
    let z := zc.1
    let tc := zc.2
    (List.range tc).flatMap fun tIdx =>
      let a := mhsVTriA x z tIdx
      let b := mhsVTriB x z tIdx
      let c := mhsVTriC x z tIdx
      [(z, a), (a, b), (a, c), (b, c)]
  eOrigT1 ++ eOrigPend ++ eT1T2 ++ eTris

/-- Target harmless set size `k` for `mmoToMHSMain x`. -/
@[expose] def mhsMainTarget (x : MinMaxOutdegreeInstance) : ℕ :=
  let N := x.graph.distinctVertices.length
  let es := mhsEdges x
  let wSum := es.foldl (fun acc p => acc + p.2) 0
  let t2Sum := es.foldl (fun acc p => acc + (3 * p.2 - 2)) 0
  let pendSum := (List.range N).foldl (fun acc u =>
    let dw := mhsDw x u
    acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0
  N + wSum + t2Sum + pendSum

/-- Main reduction gadget instance for valid `MinMaxOutdegreeInstance`. -/
@[expose] def mmoToMHSMain (x : MinMaxOutdegreeInstance) : MajorityHarmlessSetInstance :=
  let core := mhsCoreWithTris x
  let coreVerts := core.map (·.1)
  let triVerts := core.flatMap fun zc =>
    (List.range zc.2).flatMap fun tIdx =>
      [mhsVTriA x zc.1 tIdx, mhsVTriB x zc.1 tIdx, mhsVTriC x zc.1 tIdx]
  ⟨⟨coreVerts ++ triVerts, mhsMainEdges x⟩, mhsMainTarget x⟩

/-- Polynomial-time reduction `MinMaxOutdegree → MajorityHarmlessSet` (`main.tex:706–744`). -/
@[expose] def mmoToMHS (x : MinMaxOutdegreeInstance) : MajorityHarmlessSetInstance :=
  if validMMOBool x then mmoToMHSMain x else mhsNoInstance

end Construction

section StructuralLemmas

lemma foldl_max_ge_init (l : List ((ℕ × ℕ) × ℕ)) (init : ℕ) :
    init ≤ l.foldl (fun acc p => max acc p.2) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init a.2).trans (ih _)

lemma foldl_max_ge_mem (l : List ((ℕ × ℕ) × ℕ)) (init : ℕ) {p : (ℕ × ℕ) × ℕ}
    (hp : p ∈ l) : p.2 ≤ l.foldl (fun acc q => max acc q.2) init := by
  induction l generalizing init with
  | nil => simp at hp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (le_max_right init p.2).trans (foldl_max_ge_init xs _)
    · exact ih _ hp'

lemma foldl_sum_eq_sum_pairs (l : List ((ℕ × ℕ) × ℕ)) (f : ((ℕ × ℕ) × ℕ) → ℕ) (init : ℕ) :
    l.foldl (fun acc p => acc + f p) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; omega

lemma mem_mhsEdges_iff {x : MinMaxOutdegreeInstance} {u v w : ℕ} :
    ((u, v), w) ∈ mhsEdges x ↔
      u < x.graph.distinctVertices.length ∧ v < x.graph.distinctVertices.length ∧ u < v ∧
      x.graph.adjBool (x.graph.distinctVertices.getD u 0)
        (x.graph.distinctVertices.getD v 0) = true ∧
      w = x.edgeWeight (x.graph.distinctVertices.getD u 0)
        (x.graph.distinctVertices.getD v 0) := by
  unfold mhsEdges
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨ha, hb, hab, hadj, rfl⟩
  · rintro ⟨hu, hv, huv, hadj, rfl⟩
    exact ⟨u, hu, v, ⟨hv, huv, hadj⟩, ⟨rfl, rfl⟩, rfl⟩

lemma mhsEdges_nodup_fst (x : MinMaxOutdegreeInstance) :
    ((mhsEdges x).map (·.1)).Nodup := by
  unfold mhsEdges
  have heq : ((List.range x.graph.distinctVertices.length).flatMap fun u =>
      ((List.range x.graph.distinctVertices.length).filter fun v =>
        decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).map fun v =>
        ((u, v), x.edgeWeight (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0))).map (·.1) =
      (List.range x.graph.distinctVertices.length).flatMap fun u =>
        ((List.range x.graph.distinctVertices.length).filter fun v =>
          decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)).map fun v => (u, v) := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [heq]
  refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
  · intro u _
    exact (List.nodup_range.filter _).map fun v₁ v₂ h => by
      simp only [Prod.mk.injEq] at h; exact h.2
  · intro u₁ _ u₂ _ hne p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, h2⟩ := hp₂
    simp only [Prod.mk.injEq] at h2
    exact hne h2.1.symm

lemma mhsEdges_props {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {eIdx : ℕ} (he : eIdx < (mhsEdges x).length) :
    let p := (mhsEdges x)[eIdx]'he
    p.1.1 < x.graph.distinctVertices.length ∧
    p.1.2 < x.graph.distinctVertices.length ∧
    p.1.1 < p.1.2 ∧
    (∃ hu hv, x.finGraph.Adj ⟨p.1.1, hu⟩ ⟨p.1.2, hv⟩ ∧
      p.2 = x.finWeight ⟨p.1.1, hu⟩ ⟨p.1.2, hv⟩) ∧
    1 ≤ p.2 ∧ p.2 < mhsWMax x ∧ p.2 < mhsDMax x := by
  intro p
  have hmem : ((p.1.1, p.1.2), p.2) ∈ mhsEdges x := by
    simpa only [Prod.mk.eta, p] using List.getElem_mem he
  obtain ⟨hu, hv, huv, hadj, hw⟩ := mem_mhsEdges_iff.mp hmem
  have hadjS : x.toSimpleGraph.Adj (x.graph.vertexEquiv ⟨p.1.1, hu⟩)
      (x.graph.vertexEquiv ⟨p.1.2, hv⟩) := by
    rw [MinMaxOutdegreeInstance.toSimpleGraph_def, Graph.induced_adj,
      ← Graph.adjBool_eq_true_iff, x.graph.vertexEquiv_apply, x.graph.vertexEquiv_apply]
    exact hadj
  have hw1 : 1 ≤ p.2 := by
    rw [hw, ← x.graph.vertexEquiv_apply ⟨p.1.1, hu⟩, ← x.graph.vertexEquiv_apply ⟨p.1.2, hv⟩]
    exact hx.2 _ _ hadjS
  have hwm : p.2 < mhsWMax x := by
    unfold mhsWMax
    exact Nat.lt_succ_of_le (foldl_max_ge_mem _ 0 (List.getElem_mem he))
  have hdm : p.2 < mhsDMax x := by
    unfold mhsDMax
    rw [foldl_sum_eq_sum_pairs, Nat.zero_add]
    exact Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map.mpr ⟨_, List.getElem_mem he, rfl⟩))
  refine ⟨hu, hv, huv, ⟨hu, hv, hadjS, ?_⟩, hw1, hwm, hdm⟩
  change p.2 = x.edgeWeight (x.graph.vertexEquiv ⟨p.1.1, hu⟩).val
    (x.graph.vertexEquiv ⟨p.1.2, hv⟩).val
  rw [x.graph.vertexEquiv_apply, x.graph.vertexEquiv_apply]
  exact hw

lemma mhsEdges_getD_eq {x : MinMaxOutdegreeInstance} {eIdx : ℕ}
    (he : eIdx < (mhsEdges x).length) :
    (mhsEdges x).getD eIdx ((0, 0), 0) = (mhsEdges x)[eIdx]'he := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]

lemma mhsEdges_exists_idx {x : MinMaxOutdegreeInstance}
    {u v : Fin x.graph.distinctVertices.length} (hadj : x.finGraph.Adj u v) (huv : u.val < v.val) :
    ∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length),
      (mhsEdges x)[eIdx]'he = ((u.val, v.val), x.finWeight u v) := by
  have hadjB : x.graph.adjBool (x.graph.distinctVertices.getD u.val 0)
      (x.graph.distinctVertices.getD v.val 0) = true := by
    rw [Graph.adjBool_eq_true_iff, ← x.graph.vertexEquiv_apply u, ← x.graph.vertexEquiv_apply v]
    exact Graph.induced_adj.mp hadj
  have hw : x.finWeight u v =
      x.edgeWeight (x.graph.distinctVertices.getD u.val 0)
        (x.graph.distinctVertices.getD v.val 0) := by
    rw [MinMaxOutdegreeInstance.finWeight_def]
    have hu_eq : (x.finGraphIso u).val = x.graph.distinctVertices.getD u.val 0 :=
      x.graph.vertexEquiv_apply u
    have hv_eq : (x.finGraphIso v).val = x.graph.distinctVertices.getD v.val 0 :=
      x.graph.vertexEquiv_apply v
    rw [hu_eq, hv_eq]
  have hmem : ((u.val, v.val), x.finWeight u v) ∈ mhsEdges x :=
    mem_mhsEdges_iff.mpr ⟨u.isLt, v.isLt, huv, hadjB, hw⟩
  obtain ⟨eIdx, he, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨eIdx, he, heq⟩

lemma mhsDw_lt_dMax (x : MinMaxOutdegreeInstance) (u : ℕ) :
    mhsDw x u < mhsDMax x := by
  unfold mhsDw mhsDMax
  rw [foldl_sum_eq_sum_pairs, foldl_sum_eq_sum_pairs, Nat.zero_add, Nat.zero_add]
  apply Nat.lt_succ_of_le
  have hle : ∀ l : List ((ℕ × ℕ) × ℕ),
      (l.map fun p => if p.1.1 = u ∨ p.1.2 = u then p.2 else 0).sum ≤ (l.map (·.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> omega
  exact hle (mhsEdges x)

lemma mhsDw_eq_list_sum (x : MinMaxOutdegreeInstance) (u : ℕ) :
    mhsDw x u =
      ((List.range (mhsEdges x).length).map fun eIdx =>
        let p := (mhsEdges x).getD eIdx ((0, 0), 0)
        if p.1.1 = u ∨ p.1.2 = u then p.2 else 0).sum := by
  unfold mhsDw
  rw [foldl_sum_eq_sum_pairs, Nat.zero_add]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.length_map] at hi1
  simp only [List.getElem_map, List.getElem_range, mhsEdges_getD_eq hi1]

lemma mhsDw_eq_sum_fin {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    [DecidableRel x.finGraph.Adj] (u : Fin x.graph.distinctVertices.length) :
    mhsDw x u.val =
      ∑ v : Fin x.graph.distinctVertices.length,
        if x.finGraph.Adj u v then x.finWeight u v else 0 := by
  classical
  let f : Fin x.graph.distinctVertices.length → ℕ := fun v =>
    if x.finGraph.Adj u v then x.finWeight u v else 0
  have hsplit : ∑ v : Fin x.graph.distinctVertices.length, f v =
      (∑ v ∈ Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => u.val < v.val,
        f v) +
      (∑ v ∈ Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => v.val < u.val,
        f v) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => u.val < v.val)
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => v.val < u.val) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2; omega
    have hunion :
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => u.val < v.val) ∪
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => v.val < u.val) =
        Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
      exact ⟨fun h => h.elim Nat.ne_of_gt Nat.ne_of_lt,
        fun h => (Nat.lt_or_gt.mp h).symm⟩
    have hu0 : f u = 0 := by simp [f]
    rw [← Finset.sum_union hdisj, hunion, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
      hu0, Nat.zero_add]
  have hdw_eq : mhsDw x u.val =
      (∑ eIdx : Fin (mhsEdges x).length,
        if (mhsEdges x)[eIdx.val].1.1 = u.val then (mhsEdges x)[eIdx.val].2 else 0) +
      (∑ eIdx : Fin (mhsEdges x).length,
        if (mhsEdges x)[eIdx.val].1.2 = u.val then (mhsEdges x)[eIdx.val].2 else 0) := by
    rw [mhsDw_eq_list_sum, list_map_sum_eq_finset_sum List.nodup_range]
    have hbij : ∑ i ∈ (List.range (mhsEdges x).length).toFinset,
        (let p := (mhsEdges x).getD i ((0, 0), 0)
         if p.1.1 = u.val ∨ p.1.2 = u.val then p.2 else 0) =
        ∑ eIdx : Fin (mhsEdges x).length,
          if (mhsEdges x)[eIdx.val].1.1 = u.val ∨ (mhsEdges x)[eIdx.val].1.2 = u.val then
            (mhsEdges x)[eIdx.val].2 else 0 := by
      refine Finset.sum_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_toFinset.mp hi)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => congrArg Fin.val h)
        (fun b _ => ⟨b.val, List.mem_toFinset.mpr (List.mem_range.mpr b.isLt), rfl⟩)
        (fun a ha => by
          have ha' := List.mem_range.mp (List.mem_toFinset.mp ha)
          simp only [mhsEdges_getD_eq ha'])
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun eIdx _ => ?_
    have hlt : (mhsEdges x)[eIdx.val].1.1 < (mhsEdges x)[eIdx.val].1.2 :=
      (mhsEdges_props hx eIdx.isLt).2.2.1
    by_cases h1 : (mhsEdges x)[eIdx.val].1.1 = u.val <;>
        by_cases h2 : (mhsEdges x)[eIdx.val].1.2 = u.val
    · omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hdw_eq, hsplit]
  have h1 : ∑ eIdx : Fin (mhsEdges x).length,
        (if (mhsEdges x)[eIdx.val].1.1 = u.val then (mhsEdges x)[eIdx.val].2 else 0) =
      ∑ v ∈ Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => u.val < v.val,
        f v := by
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          u.val < v.val) =
        Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          x.finGraph.Adj u v ∧ u.val < v.val) ∪
        Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          ¬ x.finGraph.Adj u v ∧ u.val < v.val) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length =>
          x.finGraph.Adj u v ∧ u.val < v.val)
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length =>
          ¬ x.finGraph.Adj u v ∧ u.val < v.val) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2; exact hv2.2.1 hv1.2.1
    rw [hsub, Finset.sum_union hdisj]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
        ¬ x.finGraph.Adj u v ∧ u.val < v.val), f v = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      simp only [Finset.mem_filter] at hv; simp [f, hv.2.1]
    rw [hzero, Nat.add_zero]
    refine Finset.sum_bij
      (fun eIdx _ => ⟨(mhsEdges x)[eIdx.val].1.2, (mhsEdges_props hx eIdx.isLt).2.1⟩)
      (fun eIdx he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        obtain ⟨_, _, huv, ⟨hu1, _, hadj, _⟩, _⟩ := mhsEdges_props hx eIdx.isLt
        have hu_eq : u = ⟨(mhsEdges x)[eIdx.val].1.1, hu1⟩ := Fin.ext he.symm
        refine ⟨?_, by omega⟩
        rw [hu_eq]
        exact hadj)
      (fun a ha b hb hab => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have heq1 : ((mhsEdges x).map (·.1))[a.val]'(by simp) =
            ((mhsEdges x).map (·.1))[b.val]'(by simp) := by
          rw [List.getElem_map, List.getElem_map]
          exact Prod.ext (ha.trans hb.symm) (congrArg Fin.val hab)
        exact Fin.ext ((mhsEdges_nodup_fst x).getElem_inj_iff.mp heq1))
      (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨eIdx, he, heq⟩ := mhsEdges_exists_idx hv.1 hv.2
        refine ⟨⟨eIdx, he⟩, ?_, Fin.ext (by simp [heq])⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq])
      (fun eIdx he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨_, _, _, ⟨hu1, hv1, hadj, hw⟩, _⟩ := mhsEdges_props hx eIdx.isLt
        have hu_eq : u = ⟨(mhsEdges x)[eIdx.val].1.1, hu1⟩ := Fin.ext he.symm
        have hv_eq : (⟨(mhsEdges x)[eIdx.val].1.2, (mhsEdges_props hx eIdx.isLt).2.1⟩ :
            Fin x.graph.distinctVertices.length) =
            ⟨(mhsEdges x)[eIdx.val].1.2, hv1⟩ := rfl
        have hadj' : x.finGraph.Adj u ⟨(mhsEdges x)[eIdx.val].1.2,
            (mhsEdges_props hx eIdx.isLt).2.1⟩ := by
          rw [hu_eq, hv_eq]; exact hadj
        simp only [f, hadj', ↓reduceIte]
        exact hw.trans (by rw [hu_eq, hv_eq]))
  have h2 : ∑ eIdx : Fin (mhsEdges x).length,
        (if (mhsEdges x)[eIdx.val].1.2 = u.val then (mhsEdges x)[eIdx.val].2 else 0) =
      ∑ v ∈ Finset.univ.filter fun v : Fin x.graph.distinctVertices.length => v.val < u.val,
        f v := by
    rw [← Finset.sum_filter]
    have hsub : Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          v.val < u.val) =
        Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          x.finGraph.Adj u v ∧ v.val < u.val) ∪
        Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
          ¬ x.finGraph.Adj u v ∧ v.val < u.val) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length =>
          x.finGraph.Adj u v ∧ v.val < u.val)
        (Finset.univ.filter fun v : Fin x.graph.distinctVertices.length =>
          ¬ x.finGraph.Adj u v ∧ v.val < u.val) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2; exact hv2.2.1 hv1.2.1
    rw [hsub, Finset.sum_union hdisj]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : Fin x.graph.distinctVertices.length =>
        ¬ x.finGraph.Adj u v ∧ v.val < u.val), f v = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      simp only [Finset.mem_filter] at hv; simp [f, hv.2.1]
    rw [hzero, Nat.add_zero]
    refine Finset.sum_bij
      (fun eIdx _ => ⟨(mhsEdges x)[eIdx.val].1.1, (mhsEdges_props hx eIdx.isLt).1⟩)
      (fun eIdx he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        obtain ⟨_, _, huv, ⟨_, hv1, hadj, _⟩, _⟩ := mhsEdges_props hx eIdx.isLt
        have hu_eq : u = ⟨(mhsEdges x)[eIdx.val].1.2, hv1⟩ := Fin.ext he.symm
        refine ⟨?_, by omega⟩
        rw [hu_eq]
        exact hadj.symm)
      (fun a ha b hb hab => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have heq1 : ((mhsEdges x).map (·.1))[a.val]'(by simp) =
            ((mhsEdges x).map (·.1))[b.val]'(by simp) := by
          rw [List.getElem_map, List.getElem_map]
          exact Prod.ext (congrArg Fin.val hab) (ha.trans hb.symm)
        exact Fin.ext ((mhsEdges_nodup_fst x).getElem_inj_iff.mp heq1))
      (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨eIdx, he, heq⟩ := mhsEdges_exists_idx hv.1.symm hv.2
        refine ⟨⟨eIdx, he⟩, ?_, Fin.ext (by simp [heq])⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq])
      (fun eIdx he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨_, _, _, ⟨hu1, hv1, hadj, hw⟩, _⟩ := mhsEdges_props hx eIdx.isLt
        have hu_eq : u = ⟨(mhsEdges x)[eIdx.val].1.2, hv1⟩ := Fin.ext he.symm
        have hv_eq : (⟨(mhsEdges x)[eIdx.val].1.1, (mhsEdges_props hx eIdx.isLt).1⟩ :
            Fin x.graph.distinctVertices.length) =
            ⟨(mhsEdges x)[eIdx.val].1.1, hu1⟩ := rfl
        have hadj' : x.finGraph.Adj u ⟨(mhsEdges x)[eIdx.val].1.1,
            (mhsEdges_props hx eIdx.isLt).1⟩ := by
          rw [hu_eq, hv_eq]; exact hadj.symm
        simp only [f, hadj', ↓reduceIte]
        exact hw.trans (by
          rw [hu_eq, hv_eq]
          simp only [MinMaxOutdegreeInstance.finWeight_def]
          exact x.edgeWeight_comm _ _))
  rw [h1, h2]

lemma mhsVOrig_lt {x : MinMaxOutdegreeInstance} {u : ℕ}
    (hu : u < x.graph.distinctVertices.length) : mhsVOrig u < mhsOffT1 x := hu

lemma mhsVT1_range {x : MinMaxOutdegreeInstance} {eIdx side i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hs : side < 2) (hi : i < mhsWMax x) :
    mhsOffT1 x ≤ mhsVT1 x eIdx side i ∧ mhsVT1 x eIdx side i < mhsOffT2 x := by
  have h1 : eIdx * 2 + side < 2 * (mhsEdges x).length := by omega
  have h2 : (eIdx * 2 + side) * mhsWMax x + i < 2 * (mhsEdges x).length * mhsWMax x := by
    nlinarith
  unfold mhsVT1 mhsOffT2
  omega

lemma mhsVT2_range {x : MinMaxOutdegreeInstance} {eIdx kind i : ℕ}
    (he : eIdx < (mhsEdges x).length) (hk : kind < 3) (hi : i < mhsWMax x) :
    mhsOffT2 x ≤ mhsVT2 x eIdx kind i ∧ mhsVT2 x eIdx kind i < mhsOffPend x := by
  have h1 : eIdx * 3 + kind < 3 * (mhsEdges x).length := by omega
  have h2 : (eIdx * 3 + kind) * mhsWMax x + i < 3 * (mhsEdges x).length * mhsWMax x := by
    nlinarith
  unfold mhsVT2 mhsOffPend
  omega

lemma mhsVPend_range {x : MinMaxOutdegreeInstance} {u j : ℕ}
    (hu : u < x.graph.distinctVertices.length) (hj : j < mhsDMax x) :
    mhsOffPend x ≤ mhsVPend x u j ∧ mhsVPend x u j < mhsOffTri x := by
  have h1 : u * mhsDMax x + j < x.graph.distinctVertices.length * mhsDMax x := by nlinarith
  unfold mhsVPend mhsOffTri
  omega

lemma mhsCoreWithTris_props {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) {z tc : ℕ}
    (hzc : (z, tc) ∈ mhsCoreWithTris x) :
    z < mhsOffTri x ∧ tc < mhsTriCap x ∧
    ((∃ u < x.graph.distinctVertices.length, z = mhsVOrig u) ∨
     (∃ u < x.graph.distinctVertices.length, 2 * (x.r + 1) < mhsDw x u ∧
       ∃ j < mhsDw x u - x.r, z = mhsVPend x u j ∧ tc = 2) ∨
     (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (side : ℕ) (_hs : side < 2)
       (i : ℕ) (_hi : i < ((mhsEdges x)[eIdx]'he).2),
       z = mhsVT1 x eIdx side i ∧ tc = mhsNT1 ((mhsEdges x)[eIdx]'he).2 i + 1) ∨
     (∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (kind : ℕ) (_hk : kind < 3)
       (i : ℕ), z = mhsVT2 x eIdx kind i ∧ tc = 1 ∧
         (kind = 0 → i < ((mhsEdges x)[eIdx]'he).2) ∧
         (kind ≠ 0 → i + 1 < ((mhsEdges x)[eIdx]'he).2))) := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  unfold mhsCoreWithTris at hzc
  dsimp only at hzc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, Prod.mk.injEq]
    at hzc
  rcases hzc with ((⟨u, hu, rfl, rfl⟩ | ⟨u, hu, hpend⟩) |
      ⟨eIdx, he, side, hs, i, hi, rfl, rfl⟩) | ⟨eIdx, he, hkind⟩
  · have htc : (if decide (2 * (x.r + 1) < mhsDw x u) then x.r + 2
        else 2 * (x.r + 1 - (mhsDw x u + 1) / 2)) < mhsTriCap x := by
      unfold mhsTriCap; split_ifs <;> omega
    exact ⟨lt_of_lt_of_le (mhsVOrig_lt hu) (ht1.trans (ht2.trans htp)), htc,
      Or.inl ⟨u, hu, rfl⟩⟩
  · by_cases h4 : 2 * (x.r + 1) < mhsDw x u
    · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range, Prod.mk.injEq]
        at hpend
      obtain ⟨j, hj, rfl, rfl⟩ := hpend
      have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      have hrg := mhsVPend_range hu hjm
      have htc : 2 < mhsTriCap x := by unfold mhsTriCap; omega
      exact ⟨hrg.2, htc, Or.inr (Or.inl ⟨u, hu, h4, j, hj, rfl, rfl⟩)⟩
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hpend
  · rw [mhsEdges_getD_eq he] at hi ⊢
    have hp := mhsEdges_props hx he
    have hrg := mhsVT1_range he hs (hi.trans hp.2.2.2.2.2.1)
    have hnt : mhsNT1 (mhsEdges x)[eIdx].2 i + 1 < mhsTriCap x := by
      unfold mhsNT1 mhsTriCap; split_ifs <;> omega
    exact ⟨hrg.2.trans_le (ht2.trans htp), hnt,
      Or.inr (Or.inr (Or.inl ⟨eIdx, he, side, hs, i, hi, rfl, rfl⟩))⟩
  · rw [mhsEdges_getD_eq he] at hkind
    have hp := mhsEdges_props hx he
    have htc : 1 < mhsTriCap x := by unfold mhsTriCap; omega
    rcases hkind with (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨i, hi, rfl, rfl⟩
    · have hrg := mhsVT2_range he (by omega : 0 < 3) (hi.trans hp.2.2.2.2.2.1)
      exact ⟨hrg.2.trans_le htp, htc, Or.inr (Or.inr (Or.inr
        ⟨eIdx, he, 0, by omega, i, rfl, rfl, fun _ => hi, fun h => absurd rfl h⟩))⟩
    · have hi' : i < (mhsEdges x)[eIdx].2 := by omega
      have hrg := mhsVT2_range he (by omega : 1 < 3) (hi'.trans hp.2.2.2.2.2.1)
      exact ⟨hrg.2.trans_le htp, htc, Or.inr (Or.inr (Or.inr
        ⟨eIdx, he, 1, by omega, i, rfl, rfl, fun h => absurd h (by omega), fun _ => by omega⟩))⟩
    · have hi' : i < (mhsEdges x)[eIdx].2 := by omega
      have hrg := mhsVT2_range he (by omega : 2 < 3) (hi'.trans hp.2.2.2.2.2.1)
      exact ⟨hrg.2.trans_le htp, htc, Or.inr (Or.inr (Or.inr
        ⟨eIdx, he, 2, by omega, i, rfl, rfl, fun h => absurd h (by omega), fun _ => by omega⟩))⟩

lemma mhsVPend_inj {x : MinMaxOutdegreeInstance} {u₁ j₁ u₂ j₂ : ℕ}
    (hj₁ : j₁ < mhsDMax x) (hj₂ : j₂ < mhsDMax x)
    (heq : mhsVPend x u₁ j₁ = mhsVPend x u₂ j₂) : u₁ = u₂ ∧ j₁ = j₂ := by
  unfold mhsVPend at heq
  exact pairCode_inj hj₁ hj₂ (by omega)

lemma mhsVT1_inj {x : MinMaxOutdegreeInstance} {e₁ s₁ i₁ e₂ s₂ i₂ : ℕ}
    (hs₁ : s₁ < 2) (hs₂ : s₂ < 2) (hi₁ : i₁ < mhsWMax x) (hi₂ : i₂ < mhsWMax x)
    (heq : mhsVT1 x e₁ s₁ i₁ = mhsVT1 x e₂ s₂ i₂) : e₁ = e₂ ∧ s₁ = s₂ ∧ i₁ = i₂ := by
  unfold mhsVT1 at heq
  exact tripleCode_inj hs₁ hs₂ hi₁ hi₂ (by omega)

lemma mhsVT2_inj {x : MinMaxOutdegreeInstance} {e₁ k₁ i₁ e₂ k₂ i₂ : ℕ}
    (hk₁ : k₁ < 3) (hk₂ : k₂ < 3) (hi₁ : i₁ < mhsWMax x) (hi₂ : i₂ < mhsWMax x)
    (heq : mhsVT2 x e₁ k₁ i₁ = mhsVT2 x e₂ k₂ i₂) : e₁ = e₂ ∧ k₁ = k₂ ∧ i₁ = i₂ := by
  unfold mhsVT2 at heq
  exact tripleCode_inj hk₁ hk₂ hi₁ hi₂ (by omega)

lemma mhsCoreWithTris_nodup {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights) :
    ((mhsCoreWithTris x).map (·.1)).Nodup := by
  unfold mhsCoreWithTris
  dsimp only
  simp only [List.map_append]
  have ndOrig : (((List.range x.graph.distinctVertices.length).map fun u =>
      (mhsVOrig u, if decide (2 * (x.r + 1) < mhsDw x u) then x.r + 2
        else 2 * ((x.r + 1) - (mhsDw x u + 1) / 2))).map (·.1)).Nodup := by
    rw [List.map_map]; exact List.nodup_range.map (fun _ _ h => h)
  have ndPend : (((List.range x.graph.distinctVertices.length).flatMap fun u =>
      if decide (2 * (x.r + 1) < mhsDw x u) then
        (List.range (mhsDw x u - x.r)).map fun j => (mhsVPend x u j, 2)
      else []).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro u _
      by_cases h : 2 * (x.r + 1) < mhsDw x u
      · simp only [h, decide_true, ↓reduceIte, List.map_map]
        exact List.nodup_range.map fun a b heq => by
          dsimp only [Function.comp_def] at heq; unfold mhsVPend at heq; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nodup_nil]
    · intro u₁ _ u₂ _ hne z hz₁ hz₂
      by_cases h1 : 2 * (x.r + 1) < mhsDw x u₁ <;> by_cases h2 : 2 * (x.r + 1) < mhsDw x u₂
      · simp only [h1, h2, decide_true, ↓reduceIte, List.mem_map, List.mem_range] at hz₁ hz₂
        obtain ⟨_, ⟨j₁, hj₁, rfl⟩, rfl⟩ := hz₁
        obtain ⟨_, ⟨j₂, hj₂, rfl⟩, heq⟩ := hz₂
        have hj1' : j₁ < mhsDMax x := by have := mhsDw_lt_dMax x u₁; omega
        have hj2' : j₂ < mhsDMax x := by have := mhsDw_lt_dMax x u₂; omega
        exact hne (mhsVPend_inj hj1' hj2' heq.symm).1
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.not_mem_nil] at hz₂
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.not_mem_nil] at hz₁
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil,
          List.not_mem_nil] at hz₁
  have ndT1 : (((List.range (mhsEdges x).length).flatMap fun eIdx =>
      let w := ((mhsEdges x).getD eIdx ((0, 0), 0)).2
      (List.range 2).flatMap fun side =>
        (List.range w).map fun i => (mhsVT1 x eIdx side i, mhsNT1 w i + 1)).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro eIdx he
      rw [List.mem_range] at he
      rw [mhsEdges_getD_eq he]
      have hw := (mhsEdges_props hx he).2.2.2.2.2.1
      rw [List.map_flatMap]
      refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
      · intro s _
        rw [List.map_map]; exact List.nodup_range.map fun a b heq => by
          dsimp only [Function.comp_def] at heq; unfold mhsVT1 at heq; omega
      · intro s₁ hs₁ s₂ hs₂ hnes z hz₁ hz₂
        rw [List.mem_range] at hs₁ hs₂
        simp only [List.mem_map, List.mem_range] at hz₁ hz₂
        obtain ⟨_, ⟨i₁, hi₁, rfl⟩, rfl⟩ := hz₁
        obtain ⟨_, ⟨i₂, hi₂, rfl⟩, heq⟩ := hz₂
        exact hnes (mhsVT1_inj hs₁ hs₂ (hi₁.trans hw) (hi₂.trans hw) heq.symm).2.1
    · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
      rw [List.mem_range] at he₁ he₂
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hz₁ hz₂
      obtain ⟨_, ⟨side₁, hs₁, i₁, hi₁, rfl⟩, rfl⟩ := hz₁
      obtain ⟨_, ⟨side₂, hs₂, i₂, hi₂, rfl⟩, heq⟩ := hz₂
      rw [mhsEdges_getD_eq he₁] at hi₁
      rw [mhsEdges_getD_eq he₂] at hi₂
      have hw1 := (mhsEdges_props hx he₁).2.2.2.2.2.1
      have hw2 := (mhsEdges_props hx he₂).2.2.2.2.2.1
      exact hne (mhsVT1_inj hs₁ hs₂ (hi₁.trans hw1) (hi₂.trans hw2) heq.symm).1
  have ndT2 : (((List.range (mhsEdges x).length).flatMap fun eIdx =>
      let w := ((mhsEdges x).getD eIdx ((0, 0), 0)).2
      let k0 := (List.range w).map fun i => (mhsVT2 x eIdx 0 i, 1)
      let k1 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 1 i, 1)
      let k2 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 2 i, 1)
      k0 ++ k1 ++ k2).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro eIdx he
      rw [List.mem_range] at he
      rw [mhsEdges_getD_eq he]
      have hw := (mhsEdges_props hx he).2.2.2.2.2.1
      simp only [List.map_append, List.map_map, Function.comp_def]
      refine List.Nodup.append (List.Nodup.append
        (List.nodup_range.map fun a b h => by unfold mhsVT2 at h; omega)
        (List.nodup_range.map fun a b h => by unfold mhsVT2 at h; omega)
        fun z hz₁ hz₂ => ?_)
        (List.nodup_range.map fun a b h => by unfold mhsVT2 at h; omega)
        fun z hz₁ hz₂ => ?_
      · simp only [List.mem_map, List.mem_range] at hz₁ hz₂
        obtain ⟨i₁, hi₁, rfl⟩ := hz₁
        obtain ⟨i₂, hi₂, heq⟩ := hz₂
        have hk := (mhsVT2_inj (by omega) (by omega) (hi₁.trans hw)
          ((by omega : i₂ < (mhsEdges x)[eIdx].2).trans hw) heq.symm).2.1
        omega
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hz₁ hz₂
        obtain ⟨i₂, hi₂, heq2⟩ := hz₂
        rcases hz₁ with ⟨i₁, hi₁, rfl⟩ | ⟨i₁, hi₁, rfl⟩
        · have hk := (mhsVT2_inj (by omega) (by omega) (hi₁.trans hw)
            ((by omega : i₂ < (mhsEdges x)[eIdx].2).trans hw) heq2.symm).2.1
          omega
        · have hk := (mhsVT2_inj (by omega) (by omega)
            ((by omega : i₁ < (mhsEdges x)[eIdx].2).trans hw)
            ((by omega : i₂ < (mhsEdges x)[eIdx].2).trans hw) heq2.symm).2.1
          omega
    · intro e₁ he₁ e₂ he₂ hne z hz₁ hz₂
      rw [List.mem_range] at he₁ he₂
      have unpack : ∀ e (he : e < (mhsEdges x).length),
          z ∈ ((((List.range ((mhsEdges x).getD e ((0, 0), 0)).2).map fun i =>
            (mhsVT2 x e 0 i, 1)) ++
            ((List.range (((mhsEdges x).getD e ((0, 0), 0)).2 - 1)).map fun i =>
              (mhsVT2 x e 1 i, 1)) ++
            ((List.range (((mhsEdges x).getD e ((0, 0), 0)).2 - 1)).map fun i =>
              (mhsVT2 x e 2 i, 1))).map fun p : ℕ × ℕ => p.1) →
          ∃ kind < 3, ∃ i < mhsWMax x, z = mhsVT2 x e kind i := by
        intro e hee hz
        rw [mhsEdges_getD_eq hee] at hz
        have hw := (mhsEdges_props hx hee).2.2.2.2.2.1
        simp only [List.mem_map, List.mem_append, List.mem_range] at hz
        rcases hz with ⟨_, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩, rfl⟩
        · exact ⟨0, by omega, i, hi.trans hw, rfl⟩
        · exact ⟨1, by omega, i, (by omega : i < (mhsEdges x)[e].2).trans hw, rfl⟩
        · exact ⟨2, by omega, i, (by omega : i < (mhsEdges x)[e].2).trans hw, rfl⟩
      obtain ⟨k₁, hk₁, i₁, hi₁, rfl⟩ := unpack e₁ he₁ hz₁
      obtain ⟨k₂, hk₂, i₂, hi₂, heq⟩ := unpack e₂ he₂ hz₂
      exact hne (mhsVT2_inj hk₁ hk₂ hi₁ hi₂ heq).1
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append ndOrig ndPend
    fun z hz1 hz2 => ?_) ndT1 fun z hz1 hz2 => ?_) ndT2 fun z hz1 hz2 => ?_
  · simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hz1 hz2
    obtain ⟨_, ⟨u1, hu1, rfl⟩, rfl⟩ := hz1
    obtain ⟨_, ⟨u2, hu2, hp2⟩, heq⟩ := hz2
    by_cases h4 : 2 * (x.r + 1) < mhsDw x u2
    · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range] at hp2
      obtain ⟨j, hj, rfl⟩ := hp2
      have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u2; omega
      have hrg := mhsVPend_range hu2 hjm
      have hu1' := mhsVOrig_lt hu1
      dsimp only at heq
      omega
    · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp2
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hz1 hz2
    obtain ⟨_, ⟨eIdx, he, side, hs, i, hi, rfl⟩, heq2⟩ := hz2
    rw [mhsEdges_getD_eq he] at hi
    have hrg := mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
    dsimp only at heq2
    rcases hz1 with ⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, hp1⟩, rfl⟩
    · have := mhsVOrig_lt hu; omega
    · by_cases h4 : 2 * (x.r + 1) < mhsDw x u
      · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range] at hp1
        obtain ⟨j, hj, rfl⟩ := hp1
        have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
        have := mhsVPend_range hu hjm
        omega
      · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp1
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hz1 hz2
    obtain ⟨_, ⟨eIdx, he, hk⟩, heq2⟩ := hz2
    rw [mhsEdges_getD_eq he] at hk
    have hw := (mhsEdges_props hx he).2.2.2.2.2.1
    have hrg2 : mhsOffT2 x ≤ z ∧ z < mhsOffPend x := by
      rcases hk with (⟨i, hi, hp⟩ | ⟨i, hi, hp⟩) | ⟨i, hi, hp⟩
      · have hze : z = mhsVT2 x eIdx 0 i := by rw [← heq2, ← hp]
        rw [hze]; exact mhsVT2_range he (by omega) (hi.trans hw)
      · have hze : z = mhsVT2 x eIdx 1 i := by rw [← heq2, ← hp]
        rw [hze]; exact mhsVT2_range he (by omega) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
      · have hze : z = mhsVT2 x eIdx 2 i := by rw [← heq2, ← hp]
        rw [hze]; exact mhsVT2_range he (by omega) ((by omega : i < (mhsEdges x)[eIdx].2).trans hw)
    rcases hz1 with (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, hp1⟩, rfl⟩) |
        ⟨_, ⟨e1, he1, s1, hs1, i1, hi1, rfl⟩, rfl⟩
    · have := mhsVOrig_lt hu; omega
    · by_cases h4 : 2 * (x.r + 1) < mhsDw x u
      · simp only [h4, decide_true, ↓reduceIte, List.mem_map, List.mem_range] at hp1
        obtain ⟨j, hj, rfl⟩ := hp1
        have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
        have := mhsVPend_range hu hjm
        omega
      · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hp1
    · rw [mhsEdges_getD_eq he1] at hi1
      have := mhsVT1_range he1 hs1 (hi1.trans (mhsEdges_props hx he1).2.2.2.2.2.1)
      omega

end StructuralLemmas

section EquationLemmas

/-- Equation lemma for `validMMOBool`. -/
theorem validMMOBool_def (x : MinMaxOutdegreeInstance) :
    validMMOBool x =
      let N := x.graph.distinctVertices.length
      decide (1 ≤ x.r) && (List.range N).all fun ia =>
        (List.range N).all fun ib =>
          let u := x.graph.distinctVertices.getD ia 0
          let v := x.graph.distinctVertices.getD ib 0
          !decide (ia ≠ ib && x.graph.adjBool u v) || decide (1 ≤ x.edgeWeight u v) := rfl

/-- Function-level equation lemma for `validMMOBool`. -/
theorem validMMOBool_fun :
    validMMOBool = fun x =>
      let N := x.graph.distinctVertices.length
      decide (1 ≤ x.r) && (List.range N).all fun ia =>
        (List.range N).all fun ib =>
          let u := x.graph.distinctVertices.getD ia 0
          let v := x.graph.distinctVertices.getD ib 0
          !decide (ia ≠ ib && x.graph.adjBool u v) || decide (1 ≤ x.edgeWeight u v) := rfl

/-- Equation lemma for `mhsEdges`. -/
theorem mhsEdges_def (x : MinMaxOutdegreeInstance) :
    mhsEdges x =
      let N := x.graph.distinctVertices.length
      (List.range N).flatMap fun u =>
        ((List.range N).filter fun v =>
          decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)).map fun v =>
          ((u, v), x.edgeWeight (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)) := rfl

/-- Function-level equation lemma for `mhsEdges`. -/
theorem mhsEdges_fun :
    mhsEdges = fun x =>
      let N := x.graph.distinctVertices.length
      (List.range N).flatMap fun u =>
        ((List.range N).filter fun v =>
          decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)).map fun v =>
          ((u, v), x.edgeWeight (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)) := rfl

/-- Equation lemma for `mhsDw`. -/
theorem mhsDw_def (x : MinMaxOutdegreeInstance) (u : ℕ) :
    mhsDw x u =
      (mhsEdges x).foldl (fun acc p => acc + if p.1.1 = u ∨ p.1.2 = u then p.2 else 0) 0 := rfl

/-- Equation lemma for `mhsWMax`. -/
theorem mhsWMax_def (x : MinMaxOutdegreeInstance) :
    mhsWMax x = (mhsEdges x).foldl (fun acc p => max acc p.2) 0 + 1 := rfl

/-- Equation lemma for `mhsDMax`. -/
theorem mhsDMax_def (x : MinMaxOutdegreeInstance) :
    mhsDMax x = (mhsEdges x).foldl (fun acc p => acc + p.2) 0 + 1 := rfl

/-- Equation lemma for `mhsTriCap`. -/
theorem mhsTriCap_def (x : MinMaxOutdegreeInstance) :
    mhsTriCap x = 2 * (x.r + 1) + (x.r + 2) + 6 := rfl

/-- Function-level equation lemma for `mhsTriCap`. -/
theorem mhsTriCap_fun :
    mhsTriCap = fun x => 2 * (x.r + 1) + (x.r + 2) + 6 := rfl

/-- Equation lemma for `mhsNT1`. -/
theorem mhsNT1_def (w i : ℕ) :
    mhsNT1 w i = 2 + (if i + 1 < w then 1 else 0) + (if 0 < i then 1 else 0) := rfl

/-- Equation lemma for `mhsOffT2`. -/
theorem mhsOffT2_def (x : MinMaxOutdegreeInstance) :
    mhsOffT2 x = mhsOffT1 x + 2 * (mhsEdges x).length * mhsWMax x := rfl

/-- Function-level equation lemma for `mhsOffT2`. -/
theorem mhsOffT2_fun :
    mhsOffT2 = fun x => mhsOffT1 x + 2 * (mhsEdges x).length * mhsWMax x := rfl

/-- Equation lemma for `mhsOffPend`. -/
theorem mhsOffPend_def (x : MinMaxOutdegreeInstance) :
    mhsOffPend x = mhsOffT2 x + 3 * (mhsEdges x).length * mhsWMax x := rfl

/-- Function-level equation lemma for `mhsOffPend`. -/
theorem mhsOffPend_fun :
    mhsOffPend = fun x => mhsOffT2 x + 3 * (mhsEdges x).length * mhsWMax x := rfl

/-- Equation lemma for `mhsOffTri`. -/
theorem mhsOffTri_def (x : MinMaxOutdegreeInstance) :
    mhsOffTri x = mhsOffPend x + x.graph.distinctVertices.length * mhsDMax x := rfl

/-- Function-level equation lemma for `mhsOffTri`. -/
theorem mhsOffTri_fun :
    mhsOffTri = fun x => mhsOffPend x + x.graph.distinctVertices.length * mhsDMax x := rfl

/-- Equation lemma for `mhsVOrig`. -/
theorem mhsVOrig_def (u : ℕ) : mhsVOrig u = u := rfl

/-- Equation lemma for `mhsVT1`. -/
theorem mhsVT1_def (x : MinMaxOutdegreeInstance) (eIdx side i : ℕ) :
    mhsVT1 x eIdx side i = mhsOffT1 x + (eIdx * 2 + side) * mhsWMax x + i := rfl

/-- Equation lemma for `mhsVTriA`. -/
theorem mhsVTriA_def (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) :
    mhsVTriA x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) := rfl

/-- Equation lemma for `mhsVTriB`. -/
theorem mhsVTriB_def (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) :
    mhsVTriB x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 1 := rfl

/-- Equation lemma for `mhsVTriC`. -/
theorem mhsVTriC_def (x : MinMaxOutdegreeInstance) (z tIdx : ℕ) :
    mhsVTriC x z tIdx = mhsOffTri x + 3 * (z * mhsTriCap x + tIdx) + 2 := rfl

/-- Equation lemma for `mhsCoreWithTris`. -/
theorem mhsCoreWithTris_def (x : MinMaxOutdegreeInstance) :
    mhsCoreWithTris x =
      let N := x.graph.distinctVertices.length
      let es := mhsEdges x
      let lOrig := (List.range N).map fun u =>
        let dw := mhsDw x u
        let tris := if decide (2 * (x.r + 1) < dw) then x.r + 2
          else 2 * ((x.r + 1) - (dw + 1) / 2)
        (mhsVOrig u, tris)
      let lPend := (List.range N).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then
          (List.range (dw - x.r)).map fun j => (mhsVPend x u j, 2)
        else []
      let lT1 := (List.range es.length).flatMap fun eIdx =>
        let w := (es.getD eIdx ((0, 0), 0)).2
        (List.range 2).flatMap fun side =>
          (List.range w).map fun i => (mhsVT1 x eIdx side i, mhsNT1 w i + 1)
      let lT2 := (List.range es.length).flatMap fun eIdx =>
        let w := (es.getD eIdx ((0, 0), 0)).2
        let k0 := (List.range w).map fun i => (mhsVT2 x eIdx 0 i, 1)
        let k1 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 1 i, 1)
        let k2 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 2 i, 1)
        k0 ++ k1 ++ k2
      lOrig ++ lPend ++ lT1 ++ lT2 := rfl

/-- Function-level equation lemma for `mhsCoreWithTris`. -/
theorem mhsCoreWithTris_fun :
    mhsCoreWithTris = fun x =>
      let N := x.graph.distinctVertices.length
      let es := mhsEdges x
      let lOrig := (List.range N).map fun u =>
        let dw := mhsDw x u
        let tris := if decide (2 * (x.r + 1) < dw) then x.r + 2
          else 2 * ((x.r + 1) - (dw + 1) / 2)
        (mhsVOrig u, tris)
      let lPend := (List.range N).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then
          (List.range (dw - x.r)).map fun j => (mhsVPend x u j, 2)
        else []
      let lT1 := (List.range es.length).flatMap fun eIdx =>
        let w := (es.getD eIdx ((0, 0), 0)).2
        (List.range 2).flatMap fun side =>
          (List.range w).map fun i => (mhsVT1 x eIdx side i, mhsNT1 w i + 1)
      let lT2 := (List.range es.length).flatMap fun eIdx =>
        let w := (es.getD eIdx ((0, 0), 0)).2
        let k0 := (List.range w).map fun i => (mhsVT2 x eIdx 0 i, 1)
        let k1 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 1 i, 1)
        let k2 := (List.range (w - 1)).map fun i => (mhsVT2 x eIdx 2 i, 1)
        k0 ++ k1 ++ k2
      lOrig ++ lPend ++ lT1 ++ lT2 := rfl

/-- Equation lemma for `mhsMainEdges`. -/
theorem mhsMainEdges_def (x : MinMaxOutdegreeInstance) :
    mhsMainEdges x =
      let N := x.graph.distinctVertices.length
      let es := mhsEdges x
      let eOrigT1 := (List.range es.length).flatMap fun eIdx =>
        let p := es.getD eIdx ((0, 0), 0)
        let u := p.1.1
        let v := p.1.2
        let w := p.2
        (List.range w).flatMap fun i =>
          [(mhsVOrig u, mhsVT1 x eIdx 0 i), (mhsVOrig v, mhsVT1 x eIdx 1 i)]
      let eOrigPend := (List.range N).flatMap fun u =>
        let dw := mhsDw x u
        if decide (2 * (x.r + 1) < dw) then
          (List.range (dw - x.r)).map fun j => (mhsVOrig u, mhsVPend x u j)
        else []
      let eT1T2 := (List.range es.length).flatMap fun eIdx =>
        let w := (es.getD eIdx ((0, 0), 0)).2
        let e0 := (List.range w).flatMap fun i =>
          [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 0 i), (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 0 i)]
        let e1 := (List.range (w - 1)).flatMap fun i =>
          [(mhsVT1 x eIdx 0 i, mhsVT2 x eIdx 1 i), (mhsVT1 x eIdx 1 (i + 1), mhsVT2 x eIdx 1 i)]
        let e2 := (List.range (w - 1)).flatMap fun i =>
          [(mhsVT1 x eIdx 0 (i + 1), mhsVT2 x eIdx 2 i), (mhsVT1 x eIdx 1 i, mhsVT2 x eIdx 2 i)]
        e0 ++ e1 ++ e2
      let eTris := (mhsCoreWithTris x).flatMap fun zc =>
        let z := zc.1
        let tc := zc.2
        (List.range tc).flatMap fun tIdx =>
          let a := mhsVTriA x z tIdx
          let b := mhsVTriB x z tIdx
          let c := mhsVTriC x z tIdx
          [(z, a), (a, b), (a, c), (b, c)]
      eOrigT1 ++ eOrigPend ++ eT1T2 ++ eTris := rfl

/-- Equation lemma for `mhsMainTarget`. -/
theorem mhsMainTarget_def (x : MinMaxOutdegreeInstance) :
    mhsMainTarget x =
      let N := x.graph.distinctVertices.length
      let es := mhsEdges x
      let wSum := es.foldl (fun acc p => acc + p.2) 0
      let t2Sum := es.foldl (fun acc p => acc + (3 * p.2 - 2)) 0
      let pendSum := (List.range N).foldl (fun acc u =>
        let dw := mhsDw x u
        acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0
      N + wSum + t2Sum + pendSum := rfl

/-- Equation lemma for `mmoToMHSMain`. -/
theorem mmoToMHSMain_def (x : MinMaxOutdegreeInstance) :
    mmoToMHSMain x =
      let core := mhsCoreWithTris x
      let coreVerts := core.map (·.1)
      let triVerts := core.flatMap fun zc =>
        (List.range zc.2).flatMap fun tIdx =>
          [mhsVTriA x zc.1 tIdx, mhsVTriB x zc.1 tIdx, mhsVTriC x zc.1 tIdx]
      ⟨⟨coreVerts ++ triVerts, mhsMainEdges x⟩, mhsMainTarget x⟩ := rfl

/-- Function-level equation lemma for `mmoToMHSMain`. -/
theorem mmoToMHSMain_fun :
    mmoToMHSMain = fun x =>
      let core := mhsCoreWithTris x
      let coreVerts := core.map (·.1)
      let triVerts := core.flatMap fun zc =>
        (List.range zc.2).flatMap fun tIdx =>
          [mhsVTriA x zc.1 tIdx, mhsVTriB x zc.1 tIdx, mhsVTriC x zc.1 tIdx]
      ⟨⟨coreVerts ++ triVerts, mhsMainEdges x⟩, mhsMainTarget x⟩ := rfl

/-- Equation lemma for `mmoToMHS`. -/
theorem mmoToMHS_def (x : MinMaxOutdegreeInstance) :
    mmoToMHS x = if validMMOBool x then mmoToMHSMain x else mhsNoInstance := rfl

/-- Function-level equation lemma for `mmoToMHS`. -/
theorem mmoToMHS_fun :
    mmoToMHS = fun x => if validMMOBool x then mmoToMHSMain x else mhsNoInstance := rfl

end EquationLemmas

end Papers.arxiv_2111_06267
