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

public import Papers.arxiv_2111_06267.MinMaxOutdegree

/-!
# Equation Lemmas for `MinMaxOutdegree`

Public equation lemmas for `MinMaxOutdegree` instance projections and `cliqueToMMO` gadget
helpers exported outside `MinMaxOutdegree.lean`.
-/

public section

namespace Papers.arxiv_2111_06267

open Cslib.Complexity

/-- Equation lemma for `MinMaxOutdegreeInstance.toSimpleGraph`. -/
theorem MinMaxOutdegreeInstance.toSimpleGraph_def (x : MinMaxOutdegreeInstance) :
    x.toSimpleGraph = x.graph.induced := rfl

/-- Equation lemma for `MinMaxOutdegreeInstance.edgeWeight`. -/
theorem MinMaxOutdegreeInstance.edgeWeight_def (x : MinMaxOutdegreeInstance) (u v : ℕ) :
    x.edgeWeight u v =
      let idxs := (List.range x.graph.edges.length).filter fun idx =>
        let e := x.graph.edges.getD idx (0, 0)
        decide (e = (u, v) ∨ e = (v, u))
      match idxs.head? with
      | some idx => x.weights.getD idx 0
      | none => 0 := rfl

/-- Equation lemma for `MinMaxOutdegreeInstance.finWeight`. -/
theorem MinMaxOutdegreeInstance.finWeight_def (x : MinMaxOutdegreeInstance)
    (i j : Fin x.graph.distinctVertices.length) :
    x.finWeight i j = x.edgeWeight (x.finGraphIso i).val (x.finGraphIso j).val := rfl

/-- Equation lemma for `MinMaxOutdegreeInstance.ValidWeights`. -/
theorem MinMaxOutdegreeInstance.ValidWeights_def (x : MinMaxOutdegreeInstance) :
    x.ValidWeights = (1 ≤ x.r ∧ ∀ u v : {v // v ∈ x.graph.vertices},
      x.toSimpleGraph.Adj u v → 1 ≤ x.edgeWeight u.val v.val) := rfl

/-- Equation lemma for `mirrorAdjBool`. -/
theorem mirrorAdjBool_def (H₀ : Cslib.Complexity.Graph) (N₀ u v : ℕ) :
    mirrorAdjBool H₀ N₀ u v =
      if decide (u < N₀ ∧ v < N₀) then
        decide (u ≠ v) && H₀.adjBool (H₀.distinctVertices.getD u 0) (H₀.distinctVertices.getD v 0)
      else if decide (N₀ ≤ u ∧ u < 2 * N₀ ∧ N₀ ≤ v ∧ v < 2 * N₀) then
        decide (u ≠ v) &&
          H₀.adjBool (H₀.distinctVertices.getD (2 * N₀ - 1 - u) 0)
            (H₀.distinctVertices.getD (2 * N₀ - 1 - v) 0)
      else false := rfl

/-- Equation lemma for `mmoOrdEdges`. -/
theorem mmoOrdEdges_def (H₀ : Cslib.Complexity.Graph) :
    mmoOrdEdges H₀ =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => mirrorAdjBool H₀ N₀ u v).map fun v => (u, v) := rfl

/-- Equation lemma for `mmoSB`. -/
theorem mmoSB_def (H₀ : Cslib.Complexity.Graph) :
    mmoSB H₀ =
      let n := 2 * H₀.distinctVertices.length
      (mmoOrdEdges H₀).foldl (fun acc uv => acc + (n - uv.1)) 0 := rfl

/-- Equation lemma for `mmoCoreEnd`. -/
theorem mmoCoreEnd_def (m : ℕ) : mmoCoreEnd m = m + 3 * m * m := rfl

/-- Equation lemma for `mmoVS`. -/
theorem mmoVS_def (i : ℕ) : mmoVS i = i := rfl

/-- Equation lemma for `mmoVB`. -/
theorem mmoVB_def (m i j : ℕ) : mmoVB m i j = m + (i * m + j) := rfl

/-- Equation lemma for `mmoVBbar`. -/
theorem mmoVBbar_def (m i j : ℕ) : mmoVBbar m i j = m + m * m + (i * m + j) := rfl

/-- Equation lemma for `mmoVT`. -/
theorem mmoVT_def (m i j : ℕ) : mmoVT m i j = m + 2 * m * m + (i * m + j) := rfl

/-- Equation lemma for `mmoVG`. -/
theorem mmoVG_def (m n i v : ℕ) : mmoVG m n i v = mmoCoreEnd m + (i * n + v) := rfl

/-- Equation lemma for `mmoVH`. -/
theorem mmoVH_def (m n E₂ i j idx : ℕ) :
    mmoVH m n E₂ i j idx = mmoCoreEnd m + m * n + (i * m + j) * E₂ + idx := rfl

/-- Equation lemma for `mmoNBase`. -/
theorem mmoNBase_def (m n E₂ : ℕ) :
    mmoNBase m n E₂ = mmoCoreEnd m + m * n + m * m * E₂ := rfl

/-- Equation lemma for `mmoVY`. -/
theorem mmoVY_def (N_base z : ℕ) : mmoVY N_base z = N_base + 4 * z := rfl

/-- Equation lemma for `mmoVU1`. -/
theorem mmoVU1_def (N_base z : ℕ) : mmoVU1 N_base z = N_base + 4 * z + 1 := rfl

/-- Equation lemma for `mmoVU2`. -/
theorem mmoVU2_def (N_base z : ℕ) : mmoVU2 N_base z = N_base + 4 * z + 2 := rfl

/-- Equation lemma for `mmoVU3`. -/
theorem mmoVU3_def (N_base z : ℕ) : mmoVU3 N_base z = N_base + 4 * z + 3 := rfl

/-- Equation lemma for `mmoParams`. -/
theorem mmoParams_def (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    mmoParams H₀ m =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      let Wg := (m - 1) * (n + 1)
      let Wh := 2 * (n + 1)
      let SB := mmoSB H₀
      let KB := n * (n + 1) / 2 + SB - n - 1
      let r := max Wg (max Wh KB) + 1
      (Wg, Wh, KB, r) := rfl

/-- Equation lemma for `mmoBaseWithCap`. -/
theorem mmoBaseWithCap_def (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    mmoBaseWithCap H₀ m =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      let E₂ := (mmoOrdEdges H₀).length
      let ps := mmoParams H₀ m
      let Wg := ps.1
      let Wh := ps.2.1
      let KB := ps.2.2.1
      let lS := (List.range m).map fun i => (mmoVS i, Wg)
      let lB := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i ≠ j)).map fun j => (mmoVB m i j, KB)
      let lBbar := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i ≠ j)).map fun j => (mmoVBbar m i j, KB)
      let lT := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).map fun j => (mmoVT m i j, Wh)
      let lG := (List.range m).flatMap fun i =>
        (List.range n).map fun v => (mmoVG m n i v, Wg)
      let lH := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, Wh)
      (((lS ++ lB) ++ lBbar) ++ lT) ++ (lG ++ lH) := rfl

/-- Equation lemma for `mmoWeightedEdges`. -/
theorem mmoWeightedEdges_def (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    mmoWeightedEdges H₀ m =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      let ordEdges := mmoOrdEdges H₀
      let E₂ := ordEdges.length
      let N_base := mmoNBase m n E₂
      let ps := mmoParams H₀ m
      let Wg := ps.1
      let Wh := ps.2.1
      let r := ps.2.2.2
      let e1 := (List.range m).flatMap fun i =>
        (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg)
      let e2 := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
          (List.range n).flatMap fun v =>
            [((mmoVB m i j, mmoVG m n i v), v + 1),
             ((mmoVBbar m i j, mmoVG m n i v), n - v)]
      let e3 := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh)
      let e4 := (List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).flatMap fun idx =>
            let uv := ordEdges.getD idx (0, 0)
            [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
             ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
             ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
             ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)]
      let e5 := (mmoBaseWithCap H₀ m).flatMap fun zc =>
        let z := zc.1
        let cz := zc.2
        [((z, mmoVY N_base z), r - cz),
         ((mmoVY N_base z, mmoVU1 N_base z), r),
         ((mmoVU1 N_base z, mmoVU2 N_base z), r),
         ((mmoVU1 N_base z, mmoVU3 N_base z), r),
         ((mmoVU2 N_base z, mmoVU3 N_base z), r)]
      (((e1 ++ e2) ++ e3) ++ e4) ++ e5 := rfl

/-- Equation lemma for `cliqueToMMOMain`. -/
theorem cliqueToMMOMain_def (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    cliqueToMMOMain H₀ m =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      let E₂ := (mmoOrdEdges H₀).length
      let N_base := mmoNBase m n E₂
      let r := (mmoParams H₀ m).2.2.2
      let baseVerts := (mmoBaseWithCap H₀ m).map (·.1)
      let verts := baseVerts ++ baseVerts.flatMap fun z =>
        [mmoVY N_base z, mmoVU1 N_base z, mmoVU2 N_base z, mmoVU3 N_base z]
      let wes := mmoWeightedEdges H₀ m
      ⟨⟨verts, wes.map (·.1)⟩, wes.map (·.2), r⟩ := rfl

/-- Equation lemma for `cliqueToMMO`. -/
theorem cliqueToMMO_def (x : CliqueInstance) :
    cliqueToMMO x =
      let N₀ := x.graph.distinctVertices.length
      let m := min (N₀ + 2) x.m
      if decide (m = 0) then mmoYesInstance
      else if decide (N₀ < m) then mmoNoInstance
      else if decide (m = 1) then mmoYesInstance
      else if decide ((mmoOrdEdges x.graph).length = 0) then mmoNoInstance
      else cliqueToMMOMain x.graph m := rfl

/-- Function-level equation lemma for `mmoOrdEdges`. -/
theorem mmoOrdEdges_fun :
    mmoOrdEdges = fun H₀ =>
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => mirrorAdjBool H₀ N₀ u v).map fun v => (u, v) := rfl

/-- Function-level equation lemma for `cliqueToMMO`. -/
theorem cliqueToMMO_fun :
    cliqueToMMO = fun x =>
      let N₀ := x.graph.distinctVertices.length
      let m := min (N₀ + 2) x.m
      if decide (m = 0) then mmoYesInstance
      else if decide (N₀ < m) then mmoNoInstance
      else if decide (m = 1) then mmoYesInstance
      else if decide ((mmoOrdEdges x.graph).length = 0) then mmoNoInstance
      else cliqueToMMOMain x.graph m := rfl

end Papers.arxiv_2111_06267
