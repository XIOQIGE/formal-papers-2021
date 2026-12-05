module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeVPT
public import Papers.arxiv_2105_12093.TreeHull
public import Papers.arxiv_2105_12093.SpineSubtrees
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Spine-Subtree Dynamic Programming Algorithms

This module defines executable, self-contained dynamic programming algorithms
(`solveBoundedSpineDC` and `solveBoundedSpineVPT`) on `Cslib.Complexity.Graph` together with
bitmask/hull/reachability primitives and spine-graph extraction invariants. Full DP correctness is
proved in `Papers.arxiv_2105_12093.BoundedSpineTreeCorrect`, and the `n^{O(d_G)}` multi-tape
Turing machine complexity bounds (Theorem `thm:boundedspinetree`, `main.tex:576-595`) are
established in `Papers.arxiv_2105_12093.BoundedSpineTree`.

## Main definitions

* `extractSpineData`: extracts `(n, m, d, leafWts, spineAdj)` from `G : Cslib.Complexity.Graph`.
* `execSpineLeafCount`: executable spine-tree leaf count on `Cslib.Complexity.Graph`.
* `powNat`, `decodeBaseMask`, `pruneHull`, `enumSubtrees`, `bucketSortMasks`: executable
  enumeration of all connected induced subtrees of `spineTree G` via leaf-pruning tree hulls.
* `reachMask`, `dpStepDC`, `dpStepVPT`, `solveBoundedSpineDC`, `solveBoundedSpineVPT`: bottom-up
  dynamic programming over all connected spine subtrees for `DC-value` and `VPT-sum`.

## Main results

* `dcValue_le_cube_of_isTree`, `vptSum_le_sq_of_connected`: unconditional polynomial upper bounds
  on `dcValue` and `vptSum` for trees and connected graphs.
* `pruneHull_eq_treeHull`: repeated leaf-pruning computes the exact tree convex hull.
* `reachMask_eq_component`: bounded-round reachability computes exact connected components.
* `execSpineLeafCount_eq_of_isTree`: on every tree `G`, `execSpineLeafCount G` equals
  `spineLeafCount G.induced`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph Cslib.Complexity Cslib.GenericRAM

universe u

/-! ### Polynomial Upper Bounds for `DC-value` and `VPT-sum` on Trees -/

/-- For any finite tree `G` on `n` vertices, `dcValue G ≤ n ^ 3`. -/
theorem dcValue_le_cube_of_isTree {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hTree : G.IsTree) : dcValue G ≤ Fintype.card V ^ 3 := by
  classical
  suffices ∀ (k : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W},
      Fintype.card W ≤ k → H.IsTree → dcValue H ≤ Fintype.card W ^ 3 from
    this (Fintype.card V) le_rfl hTree
  intro k
  induction k with
  | zero =>
    intro W _ H hle hH
    have := Fintype.card_pos_iff.mpr hH.connected.nonempty
    omega
  | succ k ih =>
    intro W _ H hle hH
    by_cases h1 : Fintype.card W ≤ 1
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp h1
      have : Nonempty W := hH.connected.nonempty
      rw [dcValue_of_subsingleton]; exact Nat.zero_le _
    · have h2 : 2 ≤ Fintype.card W := by omega
      have hne_e : H.edgeFinset.Nonempty := by
        have hc := hH.card_edgeFinset
        exact Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne_e
      rw [← eptSum_eq_dcValue hH.connected, eptSum_eq_rec hH.connected ⟨e, he⟩]
      refine (Finset.inf'_le _ he).trans ?_
      dsimp only
      let _ : Fintype (H.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
      have hlt : ∀ C : (H.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; Fintype.card C < Fintype.card W) := by
        intro C
        let _ : Fintype C := Fintype.ofFinite _
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeFinset.mp he
          have hne_ab : (H.deleteEdges {s(a, b)}).connectedComponentMk a ≠
              (H.deleteEdges {s(a, b)}).connectedComponentMk b := by
            intro h_same
            obtain ⟨q⟩ := ConnectedComponent.exact h_same
            let emb : H.deleteEdges {s(a, b)} →g H := ⟨id, fun h => (deleteEdges_adj.mp h).1⟩
            have hp1 : (q.toPath.1.map emb).IsPath := q.toPath.2.map Function.injective_id
            have hp2 : hab.toWalk.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])
            have heqp : Walk.map emb q.toPath.1 = hab.toWalk := congrArg Subtype.val
              ((hH.isAcyclic.subsingleton_path a b).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
            have hmem_e : s(a, b) ∈ (q.toPath.1.map emb).edges := by rw [heqp]; simp [emb]
            rw [Walk.edges_map, List.mem_map] at hmem_e
            rcases hmem_e with ⟨e', he', heq'⟩
            have hnot : s(a, b) ∉ q.toPath.1.edges := fun h =>
              (deleteEdges_adj.mp (SimpleGraph.Walk.edges_subset_edgeSet q.toPath.1 h)).2 rfl
            have : e' = s(a, b) := by
              induction e' using Sym2.ind with
              | _ u' w' => simpa [emb] using heq'
            exact hnot (this ▸ he')
          have hex_out : ∃ z : W, (H.deleteEdges {s(a, b)}).connectedComponentMk z ≠ C := by
            by_cases ha : (H.deleteEdges {s(a, b)}).connectedComponentMk a = C
            · exact ⟨b, fun hb => hne_ab (ha.trans hb.symm)⟩
            · exact ⟨a, ha⟩
          obtain ⟨z, hz⟩ := hex_out
          have hsub : (Finset.univ.filter fun w : W =>
              (H.deleteEdges {s(a, b)}).connectedComponentMk w = C) ⊆ Finset.univ.erase z := by
            intro w hw
            refine Finset.mem_erase.mpr ⟨fun h => hz (h ▸ (Finset.mem_filter.mp hw).2),
              Finset.mem_univ _⟩
          have hcard_eq : Fintype.card C = (Finset.univ.filter fun w : W =>
              (H.deleteEdges {s(a, b)}).connectedComponentMk w = C).card :=
            Finset.card_bij (fun x _ => x.1)
              (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
          have hle_er := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle_er
          omega
      have hsum_card : (∑ C : (H.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; Fintype.card C)) = Fintype.card W := by
        have hbi : (∑ C : (H.deleteEdges {e}).ConnectedComponent,
            (Finset.univ.filter fun w : W =>
              (H.deleteEdges {e}).connectedComponentMk w = C).card) = Fintype.card W := by
          rw [← Finset.card_biUnion]
          · convert Finset.card_univ; ext w; simp
          · intro C₁ _ C₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro w h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← hbi]
        refine Finset.sum_congr rfl fun C _ => ?_
        let _ : Fintype C := Fintype.ofFinite _
        exact Finset.card_bij (fun x _ => x.1)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      have hsum_le : (∑ C : (H.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph)) ≤
          ∑ C : (H.deleteEdges {e}).ConnectedComponent,
            (have : Fintype C := Fintype.ofFinite _;
             Fintype.card C * (Fintype.card W - 1) ^ 2) := by
        refine Finset.sum_le_sum fun C _ => ?_
        let _ : Fintype C := Fintype.ofFinite _
        have hC_tree : C.toSimpleGraph.IsTree :=
          (hH.isAcyclic.anti (deleteEdges_le _)).isTree_connectedComponent C
        have hC_lt := hlt C
        have hih := ih (by omega) hC_tree
        rw [eptSum_eq_dcValue C.connected_toSimpleGraph]
        have hsq : Fintype.card C ^ 2 ≤ (Fintype.card W - 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        calc dcValue C.toSimpleGraph ≤ Fintype.card C ^ 3 := hih
          _ = Fintype.card C * Fintype.card C ^ 2 := by ring
          _ ≤ Fintype.card C * (Fintype.card W - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
      have hpull : (∑ C : (H.deleteEdges {e}).ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; Fintype.card C * (Fintype.card W - 1) ^ 2)) =
          Fintype.card W * (Fintype.card W - 1) ^ 2 := by
        rw [← Finset.sum_mul, hsum_card]
      have hbound : Fintype.card W + Fintype.card W * (Fintype.card W - 1) ^ 2 ≤
          Fintype.card W ^ 3 := by
        set n := Fintype.card W
        have hn : 2 ≤ n := h2
        have : n = (n - 1) + 1 := by omega
        set m := n - 1
        have hm : 1 ≤ m := by omega
        rw [this]
        nlinarith
      exact (Nat.add_le_add_left (hsum_le.trans_eq hpull) _).trans hbound

/-- For any finite connected graph `G` on `n` vertices, `vptSum G ≤ n ^ 2`. -/
theorem vptSum_le_sq_of_connected {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : vptSum G ≤ Fintype.card V ^ 2 := by
  classical
  have hdepth : ∀ {W : Type u} {H : SimpleGraph W}
      (T : VertexPartitionTree H) [Fintype W] (v : W), T.vertexDepth v ≤ Fintype.card W := by
    intro W H T
    induction T with
    | @node W H r hH children ih =>
      intro _ v
      rw [VertexPartitionTree.vertexDepth_node]
      split_ifs with hvr
      · exact Fintype.card_pos_iff.mpr ⟨r⟩
      · set C := (H.induce ({r}ᶜ : Set W)).connectedComponentMk ⟨v, hvr⟩
        let _ : Fintype C := Fintype.ofFinite _
        have hstep := ih C ⟨⟨v, hvr⟩, rfl⟩
        have hcard_lt : Fintype.card C < Fintype.card W := by
          let f : C → W := fun x => x.1.1
          have hf : Function.Injective f := fun a b hab => Subtype.ext (Subtype.ext hab)
          have hsub : Finset.univ.image f ⊆ Finset.univ.erase r := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨x.1.2, Finset.mem_univ _⟩
          calc Fintype.card C
              = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf).symm
            _ ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
            _ < Fintype.card W := Finset.card_erase_lt_of_mem (Finset.mem_univ r)
        change 1 + (children C).vertexDepth ⟨⟨v, hvr⟩, rfl⟩ ≤ Fintype.card W
        omega
  obtain ⟨T⟩ := VertexPartitionTree.nonempty_of_connected hconn
  have hle : vptSum G ≤ T.vptSum := vptSum_le T
  have hsum : T.vptSum ≤ ∑ _v : V, Fintype.card V := by
    rw [T.vptSum_eq_sum]
    exact Finset.sum_le_sum fun v _ => hdepth T v
  exact hle.trans (by simpa [Finset.sum_const, Finset.card_univ, sq] using hsum)

/-! ### Executable Primitives on `Cslib.Complexity.Graph` -/

/-- Executable exponentiation `m ^ d` via `d` multiplications. -/
@[expose] def powNat (m d : ℕ) : ℕ :=
  (List.range d).foldl (fun acc _ => acc * m) 1

/-- `powNat m d` equals `m ^ d`. -/
theorem powNat_eq (m d : ℕ) : powNat m d = m ^ d := by
  unfold powNat
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ]

/-- Degree of vertex `v` in `G.distinctVertices` via `G.adjBool`. -/
@[expose] def execDeg (G : Cslib.Complexity.Graph) (verts : List ℕ) (v : ℕ) : ℕ :=
  verts.countP fun w => G.adjBool v w

/-- Spine vertices of `G` (declared distinct vertices of degree `≥ 2`). -/
@[expose] def execSpineVerts (G : Cslib.Complexity.Graph) : List ℕ :=
  let verts := G.distinctVertices
  verts.filter fun v => decide (2 ≤ execDeg G verts v)

/-- Leaf-neighbor counts `[deg_leaf(u_0), …, deg_leaf(u_{m-1})]` for each spine vertex of `G`. -/
@[expose] def execLeafWts (G : Cslib.Complexity.Graph) : List ℕ :=
  let verts := G.distinctVertices
  let sp := execSpineVerts G
  sp.map fun u => verts.countP fun v => decide (execDeg G verts v = 1) && G.adjBool v u

/-- Adjacency matrix (`m × m` bitstrings) of the spine graph of `G`. -/
@[expose] def execSpineAdj (G : Cslib.Complexity.Graph) : List (List Bool) :=
  let sp := execSpineVerts G
  sp.map fun u => sp.map fun v => G.adjBool u v

/-- Executable spine-tree leaf count `d_G` on `Cslib.Complexity.Graph`. -/
@[expose] def execSpineLeafCount (G : Cslib.Complexity.Graph) : ℕ :=
  let adj := execSpineAdj G
  adj.countP fun row => decide (row.countP id = 1)

/-- Bundled spine preprocessing output `(((n, m), d), (leafWts, spineAdj))`, where
`d = max 1 (execSpineLeafCount G)`. -/
@[expose] def extractSpineData (G : Cslib.Complexity.Graph) :
    ((ℕ × ℕ) × ℕ) × (List ℕ × List (List Bool)) :=
  let n := G.distinctVertices.length
  let sp := execSpineVerts G
  let m := sp.length
  let adj := execSpineAdj G
  let d := max 1 (adj.countP fun row => decide (row.countP id = 1))
  (((n, m), d), (execLeafWts G, adj))

/-- Set position `r` of a bitmask `mask` of length `m` to `true`. -/
@[expose] def setMaskBit (m : ℕ) (mask : List Bool) (r : ℕ) : List Bool :=
  (List.range m).map fun i => mask.getD i false || decide (i = r)

/-- Decode a binary index `idx` into `d` base-`m` digits and return their indicator bitmask of
length `m`. -/
@[expose] def decodeBaseMask (m d idx : ℕ) : List Bool :=
  ((List.range d).foldl
    (fun (st : ℕ × List Bool) _ => (st.1 / m, setMaskBit m st.2 (st.1 % m)))
    (idx, List.replicate m false)).2

/-- One round of leaf-pruning on `mask` preserving `A`: drop vertices outside `A` with `< 2`
neighbors inside `mask`. -/
@[expose] def pruneStep (m : ℕ) (adj : List (List Bool)) (A mask : List Bool) : List Bool :=
  (List.range m).map fun u =>
    mask.getD u false &&
      (A.getD u false ||
        decide (2 ≤ (List.range m).countP fun v =>
          mask.getD v false && (adj.getD u []).getD v false))

/-- Repeated leaf-pruning (`m` rounds) computing the tree convex hull of `A` inside `adj`. -/
@[expose] def pruneHull (m : ℕ) (adj : List (List Bool)) (A : List Bool) : List Bool :=
  (List.range m).foldl (fun mask _ => pruneStep m adj A mask) (List.replicate m true)

/-- One step of `IndexFold` enumerating deduplicated leaf-pruning hulls of `d`-tuples. -/
@[expose] def enumSubtreesBody (m d : ℕ) (adj : List (List Bool))
    (idx : ℕ) (acc : List (List Bool)) : List (List Bool) :=
  let S := pruneHull m adj (decodeBaseMask m d idx)
  if acc.any (fun T => decide (T = S)) then acc else S :: acc

/-- Enumerate all connected subtrees of `adj` (up to `m ^ d` hulls), deduplicated. -/
@[expose] def enumSubtrees (n m d : ℕ) (adj : List (List Bool)) : List (List Bool) :=
  let count := if n ≤ 2 ∨ m ≤ 1 then 0 else powNat m d
  (IndexFold.run (fun p : ℕ × List (List Bool) => enumSubtreesBody m d adj p.1 p.2) count []).2

/-- Bucket-sort masks of length `m` in nondecreasing order of cardinality `1, 2, …, m`. -/
@[expose] def bucketSortMasks (m : ℕ) (masks : List (List Bool)) : List (List Bool) :=
  (List.range m).flatMap fun k => masks.filter fun S => decide (S.countP id = k + 1)

/-- One BFS-propagation step inside mask `S`, avoiding the undirected edge `(fu, fv)` (pass
`fu = m, fv = m` to avoid no edge). -/
@[expose] def reachStep (m : ℕ) (adj : List (List Bool)) (S : List Bool)
    (fu fv : ℕ) (vis : List Bool) : List Bool :=
  (List.range m).map fun w =>
    vis.getD w false ||
      (S.getD w false &&
        (List.range m).any fun u =>
          vis.getD u false && (adj.getD u []).getD w false &&
            !(decide (u = fu) && decide (w = fv)) &&
            !(decide (u = fv) && decide (w = fu)))

/-- Reachability mask from `start` inside `S` avoiding undirected edge `(fu, fv)` (`m` rounds). -/
@[expose] def reachMask (m : ℕ) (adj : List (List Bool)) (S : List Bool)
    (fu fv start : ℕ) : List Bool :=
  (List.range m).foldl (fun vis _ => reachStep m adj S fu fv vis)
    (setMaskBit m (List.replicate m false) start)

/-- Erase vertex `x` from mask `S` of length `m`. -/
@[expose] def eraseMaskBit (m : ℕ) (S : List Bool) (x : ℕ) : List Bool :=
  (List.range m).map fun i => S.getD i false && !decide (i = x)

/-- Distinct connected component masks of mask `S'` in `adj`. -/
@[expose] def compMasks (m : ℕ) (adj : List (List Bool)) (S' : List Bool) : List (List Bool) :=
  (List.range m).foldl
    (fun acc y =>
      if S'.getD y false then
        let C := reachMask m adj S' m m y
        if acc.any (fun T => decide (T = C)) then acc else C :: acc
      else acc)
    []

/-- Lookup a mask key in a DP association list (returning `0` if absent). -/
@[expose] def tableLookup (table : List (List Bool × ℕ)) (key : List Bool) : ℕ :=
  ((table.find? fun kv => decide (kv.1 = key)).map Prod.snd).getD 0

/-- Sum of `1 + leafWts[i]` over vertices `i` selected by mask `S`. -/
@[expose] def augWeight (m : ℕ) (leafWts : List ℕ) (S : List Bool) : ℕ :=
  (List.range m).foldl (fun acc i => if S.getD i false then acc + (1 + leafWts.getD i 0) else acc) 0

/-- Minimum of a list of natural numbers with fallback `cap`. -/
@[expose] def listMin (cap : ℕ) (l : List ℕ) : ℕ :=
  l.foldl min cap

/-- One bottom-up DP step for `DC-value` on a connected spine-subtree mask `S`. -/
@[expose] def dpStepDC (n m : ℕ) (leafWts : List ℕ) (adj : List (List Bool))
    (table : List (List Bool × ℕ)) (S : List Bool) : List (List Bool × ℕ) :=
  let cap := n * n * n + 1
  let wt := augWeight m leafWts S
  let val :=
    if S.countP id ≤ 1 then
      wt * (wt + 1) / 2 - 1
    else
      let edgeVals := (List.range m).flatMap fun u =>
        if S.getD u false then
          (List.range m).flatMap fun v =>
            if S.getD v false && (adj.getD u []).getD v false then
              let Su := reachMask m adj S u v u
              let Sv := reachMask m adj S u v v
              [tableLookup table Su + tableLookup table Sv]
            else []
        else []
      wt + listMin cap edgeVals
  (S, min val cap) :: table

/-- One bottom-up DP step for `VPT-sum` on a connected spine-subtree mask `S`. -/
@[expose] def dpStepVPT (n m : ℕ) (leafWts : List ℕ) (adj : List (List Bool))
    (table : List (List Bool × ℕ)) (S : List Bool) : List (List Bool × ℕ) :=
  let cap := n * n + 1
  let wt := augWeight m leafWts S
  let vertVals := (List.range m).flatMap fun x =>
    if S.getD x false then
      let S' := eraseMaskBit m S x
      let comps := compMasks m adj S'
      let sumComps := comps.foldl (fun acc C => acc + tableLookup table C) 0
      [leafWts.getD x 0 + sumComps]
    else []
  let val := wt + listMin cap vertVals
  (S, min val cap) :: table

/-- Executable bounded-spine-tree DP algorithm for `DC-value` (`thm:boundedspinetree`). -/
@[expose] def solveBoundedSpineDC (G : Cslib.Complexity.Graph) : ℕ :=
  let (((n, m), d), (leafWts, adj)) := extractSpineData G
  if n ≤ 2 ∨ m ≤ 1 then
    if n ≤ 1 then 0 else n * (n + 1) / 2 - 1
  else
    let ordered := bucketSortMasks m (enumSubtrees n m d adj)
    let table := ordered.foldl (dpStepDC n m leafWts adj) []
    tableLookup table (List.replicate m true)

/-- Executable bounded-spine-tree DP algorithm for `VPT-sum` (`thm:boundedspinetree`). -/
@[expose] def solveBoundedSpineVPT (G : Cslib.Complexity.Graph) : ℕ :=
  let (((n, m), d), (leafWts, adj)) := extractSpineData G
  if n ≤ 2 ∨ m ≤ 1 then
    if n ≤ 1 then n else 2 * n - 1
  else
    let ordered := bucketSortMasks m (enumSubtrees n m d adj)
    let table := ordered.foldl (dpStepVPT n m leafWts adj) []
    tableLookup table (List.replicate m true)

/-! ### Bitmask Helpers and Correctness of Leaf-Pruning Hull and Reachability -/

/-- Length of `setMaskBit m mask r` is `m`. -/
theorem setMaskBit_length (m : ℕ) (mask : List Bool) (r : ℕ) :
    (setMaskBit m mask r).length = m := by
  simp [setMaskBit]

/-- Entry `i < m` of `setMaskBit m mask r`. -/
theorem setMaskBit_getD (m : ℕ) (mask : List Bool) (r i : ℕ) (hi : i < m) :
    (setMaskBit m mask r).getD i false = (mask.getD i false || decide (i = r)) := by
  simp only [setMaskBit]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Length of `decodeBaseMask m d idx` is `m`. -/
theorem decodeBaseMask_length (m d idx : ℕ) :
    (decodeBaseMask m d idx).length = m := by
  unfold decodeBaseMask
  suffices ∀ (k : ℕ) (st : ℕ × List Bool), st.2.length = m →
      ((List.range k).foldl
        (fun (s : ℕ × List Bool) _ => (s.1 / m, setMaskBit m s.2 (s.1 % m))) st).2.length = m from
    this d (idx, List.replicate m false) (List.length_replicate)
  intro k
  induction k with
  | zero => intro st h; simpa using h
  | succ k ih =>
    intro st h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact setMaskBit_length m _ _

/-- Entry `i < m` of `decodeBaseMask m d idx` is `true` iff `i` appears among the `d` base-`m`
digits of `idx`. -/
theorem decodeBaseMask_getD_iff (m d idx : ℕ) (i : ℕ) (hi : i < m) :
    (decodeBaseMask m d idx).getD i false = true ↔
      ∃ j < d, (idx / m ^ j) % m = i := by
  unfold decodeBaseMask
  suffices ∀ (k : ℕ) (q : ℕ) (init : List Bool), init.length = m →
      (((List.range k).foldl
        (fun (s : ℕ × List Bool) _ => (s.1 / m, setMaskBit m s.2 (s.1 % m))) (q, init)).1 =
          q / m ^ k) ∧
      ∀ i < m, (((List.range k).foldl
        (fun (s : ℕ × List Bool) _ => (s.1 / m, setMaskBit m s.2 (s.1 % m))) (q, init)).2.getD i
          false = true ↔ init.getD i false = true ∨ ∃ j < k, (q / m ^ j) % m = i) by
    have h := (this d idx (List.replicate m false) List.length_replicate).2 i hi
    have hfalse : (List.replicate m false).getD i false = false := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
    simpa [hfalse] using h
  intro k
  induction k with
  | zero =>
    intro q init _
    exact ⟨by simp, fun i _ => by simp⟩
  | succ k ih =>
    intro q init hlen
    obtain ⟨hq, hget⟩ := ih q init hlen
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun i' hi' => ?_⟩
    · dsimp only
      rw [hq, Nat.div_div_eq_div_mul, pow_succ]
    · dsimp only
      rw [setMaskBit_getD m _ _ i' hi', Bool.or_eq_true, decide_eq_true_eq, hget i' hi', hq]
      constructor
      · rintro ((h0 | ⟨j, hj, heq⟩) | heq)
        · exact Or.inl h0
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, heq⟩
        · exact Or.inr ⟨k, Nat.lt_succ_self k, heq.symm⟩
      · rintro (h0 | ⟨j, hj, heq⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hjk : j < k
          · exact Or.inl (Or.inr ⟨j, hjk, heq⟩)
          · have : j = k := by omega
            subst this
            exact Or.inr heq.symm

/-- Every tuple `t : Fin d → Fin m` is realized by `decodeBaseMask m d idx` for some `idx < m ^ d`.
-/
theorem exists_decodeBaseMask_eq {m d : ℕ} (hm : 0 < m) (t : Fin d → Fin m) :
    ∃ idx < m ^ d, ∀ i : Fin m, (decodeBaseMask m d idx).getD i.1 false = true ↔
      ∃ j : Fin d, t j = i := by
  suffices ∀ (k : ℕ) (f : Fin k → Fin m),
      ∃ idx < m ^ k, ∀ j : Fin k, (idx / m ^ j.1) % m = (f j).1 by
    obtain ⟨idx, hlt, hdig⟩ := this d t
    refine ⟨idx, hlt, fun i => ?_⟩
    rw [decodeBaseMask_getD_iff m d idx i.1 i.2]
    constructor
    · rintro ⟨j, hj, heq⟩
      exact ⟨⟨j, hj⟩, Fin.ext ((hdig ⟨j, hj⟩).symm.trans heq)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, hdig j⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro f
    obtain ⟨idx', hlt', hdig'⟩ := ih (fun j : Fin k => f j.succ)
    refine ⟨(f 0).1 + m * idx', ?_, fun j => ?_⟩
    · have h0 := (f 0).2
      have h1 : idx' + 1 ≤ m ^ k := hlt'
      rw [pow_succ']
      nlinarith
    · refine Fin.cases ?_ ?_ j
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).2]
      · intro j'
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (f 0).2, zero_add]
        exact hdig' j'

/-- Length of `pruneStep m adj A mask` is `m`. -/
theorem pruneStep_length (m : ℕ) (adj : List (List Bool)) (A mask : List Bool) :
    (pruneStep m adj A mask).length = m := by
  simp [pruneStep]

/-- Length of `pruneHull m adj A` is `m`. -/
theorem pruneHull_length (m : ℕ) (adj : List (List Bool)) (A : List Bool) :
    (pruneHull m adj A).length = m := by
  unfold pruneHull
  suffices ∀ (k : ℕ) (init : List Bool), init.length = m →
      ((List.range k).foldl (fun mask _ => pruneStep m adj A mask) init).length = m from
    this m (List.replicate m true) List.length_replicate
  intro k
  induction k with
  | zero => intro init h; simpa using h
  | succ k ih =>
    intro init h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact pruneStep_length m adj A _

/-- Convert a bitmask `mask : List Bool` to a `Finset (Fin m)`. -/
def maskToFinset (m : ℕ) (mask : List Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => mask.getD i.1 false = true

/-- Membership characterization for `maskToFinset`. -/
theorem mem_maskToFinset_iff {m : ℕ} {mask : List Bool} {i : Fin m} :
    i ∈ maskToFinset m mask ↔ mask.getD i.1 false = true := by
  simp [maskToFinset]

/-- Convert a `Finset (Fin m)` to a canonical bitmask of length `m`. -/
def finsetToMask (m : ℕ) (S : Finset (Fin m)) : List Bool :=
  (List.range m).map fun i => if h : i < m then decide (⟨i, h⟩ ∈ S) else false

/-- Length of `finsetToMask m S` is `m`. -/
theorem finsetToMask_length (m : ℕ) (S : Finset (Fin m)) :
    (finsetToMask m S).length = m := by
  simp [finsetToMask]

/-- `maskToFinset` is a left inverse of `finsetToMask`. -/
theorem maskToFinset_finsetToMask (m : ℕ) (S : Finset (Fin m)) :
    maskToFinset m (finsetToMask m S) = S := by
  ext i
  rw [mem_maskToFinset_iff, finsetToMask,
    List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
  simp [i.2]

/-- `finsetToMask` is a left inverse of `maskToFinset` on bitmasks of length `m`. -/
theorem finsetToMask_maskToFinset {m : ℕ} {mask : List Bool} (hlen : mask.length = m) :
    finsetToMask m (maskToFinset m mask) = mask := by
  refine List.ext_getElem (by simp [finsetToMask, hlen]) fun i hi1 hi2 => ?_
  have him : i < m := by omega
  simp only [finsetToMask, List.getElem_map, List.getElem_range, him, ↓reduceDIte,
    mem_maskToFinset_iff]
  rw [List.getD_eq_getElem _ _ hi2]
  cases mask[i] <;> rfl

/-- `mask.countP id` equals `(maskToFinset m mask).card` for length-`m` bitmasks. -/
theorem countP_id_eq_card_maskToFinset {m : ℕ} {mask : List Bool} (hlen : mask.length = m) :
    mask.countP id = (maskToFinset m mask).card := by
  have h1 : mask.countP id =
      ((List.finRange m).filter fun i : Fin m => mask.getD i.1 false).length := by
    rw [List.countP_eq_length_filter]
    have hmap : (List.finRange m).map (fun i : Fin m => mask.getD i.1 false) = mask := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      exact List.getD_eq_getElem _ _ hi2
    conv_lhs => rw [← hmap]
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1]
  have hnd : ((List.finRange m).filter fun i : Fin m => mask.getD i.1 false).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_maskToFinset_iff]

/-- Repeated leaf-pruning `pruneHull` computes `treeHull T (maskToFinset m A)` whenever `adj`
represents a tree `T` on `Fin m` and `A` is nonempty. -/
theorem pruneHull_eq_treeHull {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {adj : List (List Bool)}
    (hadj : ∀ u v : Fin m, (adj.getD u.1 []).getD v.1 false = true ↔ T.Adj u v)
    {A : List Bool} (hA_ne : (maskToFinset m A).Nonempty) :
    maskToFinset m (pruneHull m adj A) = treeHull T (maskToFinset m A) := by
  classical
  let Aset := maskToFinset m A
  let step : List Bool → List Bool := pruneStep m adj A
  let iter (k : ℕ) : List Bool :=
    (List.range k).foldl (fun mask _ => step mask) (List.replicate m true)
  have hiter_zero : iter 0 = List.replicate m true := rfl
  have hiter_succ : ∀ k, iter (k + 1) = step (iter k) := fun k => by
    simp [iter, List.range_succ]
  have hiter_len : ∀ k, (iter k).length = m := fun k => by
    induction k with
    | zero => exact List.length_replicate
    | succ k _ => rw [hiter_succ]; exact pruneStep_length m adj A _
  have hstep_mem : ∀ (mask : List Bool) (u : Fin m),
      u ∈ maskToFinset m (step mask) ↔
        u ∈ maskToFinset m mask ∧
          (u ∈ Aset ∨ 2 ≤ ((maskToFinset m mask).filter fun v => T.Adj u v).card) := by
    intro mask u
    simp only [maskToFinset, step, pruneStep, Finset.mem_filter, Finset.mem_univ, true_and, Aset]
    rw [List.getD_eq_getElem _ _ (by simp [u.2]), List.getElem_map, List.getElem_range]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    have hcnt : ((List.range m).countP fun v =>
          mask.getD v false && (adj.getD u.1 []).getD v false) =
        ((Finset.univ.filter fun v : Fin m => mask.getD v.1 false = true).filter
          fun v => T.Adj u v).card := by
      have h1 : ((List.range m).countP fun v =>
          mask.getD v false && (adj.getD u.1 []).getD v false) =
          ((List.finRange m).filter fun v : Fin m =>
            mask.getD v.1 false && (adj.getD u.1 []).getD v.1 false).length := by
        rw [List.countP_eq_length_filter]
        have hr : List.range m = (List.finRange m).map Fin.val := by
          refine List.ext_getElem (by simp) fun i h1 h2 => by simp
        rw [hr, List.filter_map, List.length_map]; rfl
      rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1; ext v
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Finset.mem_filter, Finset.mem_univ, hadj u v]
    rw [hcnt]
  -- 1. Monotonicity: `iter (k + 1) ⊆ iter k`
  have hmono : ∀ k, maskToFinset m (iter (k + 1)) ⊆ maskToFinset m (iter k) := fun k u hu => by
    rw [hiter_succ, hstep_mem] at hu; exact hu.1
  -- 2. Invariant: `treeHull T Aset ⊆ iter k`
  have hsub_hull : ∀ k, treeHull T Aset ⊆ maskToFinset m (iter k) := by
    intro k
    induction k with
    | zero =>
      intro w _
      simp only [maskToFinset, hiter_zero, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_replicate]
    | succ k ih =>
      intro w hw
      rw [hiter_succ, hstep_mem]
      refine ⟨ih hw, ?_⟩
      by_cases hwA : w ∈ Aset
      · exact Or.inl hwA
      · right
        obtain ⟨u, huA, v, hvA, p, hp, hw_supp⟩ := mem_treeHull_iff.mp hw
        have hwu : w ≠ u := fun h => hwA (h ▸ huA)
        have hwv : w ≠ v := fun h => hwA (h ▸ hvA)
        let p1 := (p.takeUntil w hw_supp).reverse
        let p2 := p.dropUntil w hw_supp
        cases hp1 : p1 with
        | nil => exact absurd rfl hwu
        | @cons _ c₁ _ hwc₁ rest₁ =>
          cases hp2 : p2 with
          | nil => exact absurd rfl hwv
          | @cons _ c₂ _ hwc₂ rest₂ =>
            have hc₁_supp : c₁ ∈ p.support := by
              have : c₁ ∈ (p.takeUntil w hw_supp).support := by
                have hmem : c₁ ∈ p1.support := by rw [hp1]; simp
                simpa [p1] using hmem
              exact Walk.support_takeUntil_subset_support p hw_supp this
            have hc₂_supp : c₂ ∈ p.support := by
              have hmem : c₂ ∈ p2.support := by rw [hp2]; simp
              exact Walk.support_dropUntil_subset_support p hw_supp hmem
            have hc₁_ne_c₂ : c₁ ≠ c₂ := by
              intro heq
              subst heq
              have hcat := p.take_spec hw_supp
              have hnodup : p.support.Nodup := hp.support_nodup
              rw [← hcat, Walk.support_append] at hnodup
              have h1 : c₁ ∈ (p.takeUntil w hw_supp).support := by
                have hmem : c₁ ∈ p1.support := by rw [hp1]; simp
                simpa [p1] using hmem
              have h2 : c₁ ∈ (p.dropUntil w hw_supp).support.tail := by
                change c₁ ∈ p2.support.tail
                rw [hp2]; simp
              exact (List.disjoint_of_nodup_append hnodup) h1 h2
            have hc₁_in : c₁ ∈ (maskToFinset m (iter k)).filter (fun x => T.Adj w x) :=
              Finset.mem_filter.mpr
                ⟨ih (mem_treeHull_iff.mpr ⟨u, huA, v, hvA, p, hp, hc₁_supp⟩), hwc₁⟩
            have hc₂_in : c₂ ∈ (maskToFinset m (iter k)).filter (fun x => T.Adj w x) :=
              Finset.mem_filter.mpr
                ⟨ih (mem_treeHull_iff.mpr ⟨u, huA, v, hvA, p, hp, hc₂_supp⟩), hwc₂⟩
            have hpair : ({c₁, c₂} : Finset (Fin m)) ⊆
                (maskToFinset m (iter k)).filter (fun x => T.Adj w x) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hcard := Finset.card_le_card hpair
            rw [Finset.card_pair hc₁_ne_c₂] at hcard
            exact hcard
  -- 3. Fixed point at `k = m`: `step (iter m) = iter m`
  have hfix : maskToFinset m (step (iter m)) = maskToFinset m (iter m) := by
    have hex_eq : ∃ r < m, maskToFinset m (iter (r + 1)) = maskToFinset m (iter r) := by
      by_contra hall
      push Not at hall
      have hdec : ∀ k ≤ m, (maskToFinset m (iter k)).card + k ≤ m := by
        intro k
        induction k with
        | zero =>
          intro _
          have : (maskToFinset m (iter 0)).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
          simpa using this
        | succ k ih =>
          intro hkm
          have hssub : maskToFinset m (iter (k + 1)) ⊂ maskToFinset m (iter k) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hall k (by omega)⟩
          have hlt := Finset.card_lt_card hssub
          have := ih (by omega)
          omega
      have hcard_m := hdec m le_rfl
      have hpos : 1 ≤ (maskToFinset m (iter m)).card :=
        Finset.card_pos.mpr (hA_ne.mono ((subset_treeHull Aset).trans (hsub_hull m)))
      omega
    obtain ⟨r, hrm, hreq⟩ := hex_eq
    have hstep_eq : iter (r + 1) = iter r := by
      rw [← finsetToMask_maskToFinset (hiter_len (r + 1)),
        ← finsetToMask_maskToFinset (hiter_len r), hreq]
    have hconst : ∀ j, iter (r + j) = iter r := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [show r + (j + 1) = (r + j) + 1 by omega, hiter_succ, ih, ← hiter_succ, hstep_eq]
    have hm_eq : iter m = iter r := by
      have := hconst (m - r)
      rwa [show r + (m - r) = m by omega] at this
    rw [hm_eq, ← hiter_succ, hreq]
  -- 4. Reverse inclusion: `maskToFinset m (iter m) ⊆ treeHull T Aset`
  apply Finset.Subset.antisymm _ (hsub_hull m)
  by_contra hnsub
  have hD_ne : (maskToFinset m (iter m) \ treeHull T Aset).Nonempty := by
    rw [Finset.not_subset] at hnsub
    obtain ⟨w, hw1, hw2⟩ := hnsub
    exact ⟨w, Finset.mem_sdiff.mpr ⟨hw1, hw2⟩⟩
  obtain ⟨u₀, hu₀⟩ := hA_ne
  let pathT : ∀ (a b : Fin m), T.Path a b := fun a b => (hT.connected a b).some.toPath
  obtain ⟨w, hwD, hmax⟩ := Finset.exists_max_image (maskToFinset m (iter m) \ treeHull T Aset)
    (fun x => (pathT u₀ x).1.length) hD_ne
  have hwM : w ∈ maskToFinset m (iter m) := (Finset.mem_sdiff.mp hwD).1
  have hwNH : w ∉ treeHull T Aset := (Finset.mem_sdiff.mp hwD).2
  have hwNA : w ∉ Aset := fun h => hwNH (subset_treeHull Aset h)
  have hwu₀ : w ≠ u₀ := fun h => hwNA (h ▸ hu₀)
  have hdeg_ge2 : 2 ≤ ((maskToFinset m (iter m)).filter fun v => T.Adj w v).card := by
    have hw_fix : w ∈ maskToFinset m (step (iter m)) := hfix.symm ▸ hwM
    exact ((hstep_mem (iter m) w).mp hw_fix).2.resolve_left hwNA
  let prevPath : T.Path w u₀ := ⟨(pathT u₀ w).1.reverse, (pathT u₀ w).2.reverse⟩
  cases hp : prevPath.1 with
  | nil => exact absurd rfl hwu₀
  | @cons _ prev _ hw_prev rest =>
    have hex_z : ∃ z ∈ (maskToFinset m (iter m)).filter (fun v => T.Adj w v), z ≠ prev := by
      by_contra hall
      push Not at hall
      have hsub : ((maskToFinset m (iter m)).filter fun v => T.Adj w v) ⊆ {prev} := fun z hz =>
        Finset.mem_singleton.mpr (hall z hz)
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton prev)
      omega
    obtain ⟨z, hz_mem, hz_ne⟩ := hex_z
    have hzM : z ∈ maskToFinset m (iter m) := (Finset.mem_filter.mp hz_mem).1
    have hwz : T.Adj w z := (Finset.mem_filter.mp hz_mem).2
    have hz_not_supp : z ∉ prevPath.1.support := by
      intro hmem
      let q := prevPath.1.takeUntil z hmem
      have hq_path : q.IsPath := prevPath.2.takeUntil hmem
      have hq_eq : q = hwz.toWalk := congrArg Subtype.val
        ((hT.isAcyclic.subsingleton_path w z).elim ⟨q, hq_path⟩
          ⟨hwz.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by simp [hwz.ne])⟩)
      have hmem_rest : z ∈ rest.support := by
        rw [hp, Walk.support_cons, List.mem_cons] at hmem
        exact hmem.resolve_left hwz.ne.symm
      have hq_cons : q = Walk.cons hw_prev (rest.takeUntil z hmem_rest) := by
        change prevPath.1.takeUntil z hmem = _
        have : (Walk.cons hw_prev rest).takeUntil z (hp ▸ hmem) =
            Walk.cons hw_prev (rest.takeUntil z hmem_rest) := by
          simp [Walk.takeUntil, hwz.ne]
        simpa [hp] using this
      rw [hq_cons] at hq_eq
      have hlen := congrArg Walk.length hq_eq
      simp only [Walk.length_cons, Adj.toWalk, Walk.length_nil] at hlen
      have hzero : (rest.takeUntil z hmem_rest).length = 0 := by omega
      cases hrt : rest.takeUntil z hmem_rest with
      | nil => exact hz_ne rfl
      | cons _ _ => simp [hrt] at hzero
    let extRev : T.Path z u₀ :=
      ⟨Walk.cons hwz.symm prevPath.1, Walk.IsPath.cons prevPath.2 hz_not_supp⟩
    let extFwd : T.Path u₀ z := ⟨extRev.1.reverse, extRev.2.reverse⟩
    have hpeq : pathT u₀ z = extFwd := (hT.isAcyclic.subsingleton_path u₀ z).elim _ _
    have hzNH : z ∉ treeHull T Aset := by
      intro hzH
      have hH_conn := (mem_connectedSubtrees_iff.mp (treeHull_mem_connectedSubtrees hT ⟨u₀, hu₀⟩)).2
      obtain ⟨qH⟩ := hH_conn ⟨u₀, subset_treeHull Aset hu₀⟩ ⟨z, hzH⟩
      let emb : T.induce (treeHull T Aset : Set (Fin m)) →g T := ⟨Subtype.val, fun h => h⟩
      have heq' : extFwd = ⟨qH.toPath.1.map emb, qH.toPath.2.map Subtype.val_injective⟩ :=
        (hT.isAcyclic.subsingleton_path u₀ z).elim _ _
      have hw_in : w ∈ extFwd.1.support := by simp [extFwd, extRev, prevPath]
      rw [congrArg Subtype.val heq', Walk.support_map] at hw_in
      rcases List.mem_map.mp hw_in with ⟨x, _, hx⟩
      exact hwNH (hx ▸ x.2)
    have hle := hmax z (Finset.mem_sdiff.mpr ⟨hzM, hzNH⟩)
    rw [hpeq] at hle
    simp only [extFwd, extRev, prevPath, Walk.length_reverse, Walk.length_cons] at hle
    omega

/-- Length of `reachStep m adj S fu fv vis` is `m`. -/
theorem reachStep_length (m : ℕ) (adj : List (List Bool)) (S : List Bool)
    (fu fv : ℕ) (vis : List Bool) : (reachStep m adj S fu fv vis).length = m := by
  simp [reachStep]

/-- Length of `reachMask` is `m`. -/
theorem reachMask_length (m : ℕ) (adj : List (List Bool)) (S : List Bool)
    (fu fv start : ℕ) : (reachMask m adj S fu fv start).length = m := by
  unfold reachMask
  suffices ∀ (k : ℕ) (init : List Bool), init.length = m →
      ((List.range k).foldl (fun vis _ => reachStep m adj S fu fv vis) init).length = m from
    this m _ (setMaskBit_length m _ _)
  intro k
  induction k with
  | zero => intro init h; simpa using h
  | succ k _ =>
    intro init _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact reachStep_length m adj S fu fv _

/-- `reachMask` computes the exact connected component of `start` inside `T[S]` after deleting
undirected edge `(fu, fv)` (or with no deleted edge when `fu = m, fv = m`). -/
theorem reachMask_eq_component {m : ℕ} {T : SimpleGraph (Fin m)}
    {adj : List (List Bool)}
    (hadj : ∀ u v : Fin m, (adj.getD u.1 []).getD v.1 false = true ↔ T.Adj u v)
    {S : List Bool} {fu fv : ℕ} {start : Fin m} (hstart : start ∈ maskToFinset m S) :
    let H := (T.induce (maskToFinset m S : Set (Fin m))).deleteEdges
      (if h : fu < m ∧ fv < m then
        if h' : (⟨fu, h.1⟩ : Fin m) ∈ maskToFinset m S ∧ (⟨fv, h.2⟩ : Fin m) ∈ maskToFinset m S
        then {s(⟨⟨fu, h.1⟩, h'.1⟩, ⟨⟨fv, h.2⟩, h'.2⟩)} else ∅ else ∅)
    ∀ w : Fin m, w ∈ maskToFinset m (reachMask m adj S fu fv start.1) ↔
      ∃ hw : w ∈ maskToFinset m S,
        H.connectedComponentMk ⟨w, hw⟩ = H.connectedComponentMk ⟨start, hstart⟩ := by
  classical
  intro H
  let Sset := maskToFinset m S
  let step := reachStep m adj S fu fv
  let init := setMaskBit m (List.replicate m false) start.1
  let iter (k : ℕ) := (List.range k).foldl (fun vis _ => step vis) init
  have hinit_mem : ∀ w : Fin m, w ∈ maskToFinset m init ↔ w = start := by
    intro w
    rw [mem_maskToFinset_iff]
    change (setMaskBit m (List.replicate m false) start.1).getD w.1 false = true ↔ w = start
    rw [setMaskBit_getD m _ _ w.1 w.2]
    have hf : (List.replicate m false).getD w.1 false = false := by
      rw [List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_replicate]
    rw [hf]
    simp [Fin.ext_iff]
  have hiter_succ : ∀ k, iter (k + 1) = step (iter k) := fun k => by
    simp [iter, List.range_succ]
  have hadj_H_iff : ∀ (u w : Fin m) (hu : u ∈ Sset) (hw : w ∈ Sset),
      H.Adj ⟨u, hu⟩ ⟨w, hw⟩ ↔
        T.Adj u w ∧ ¬(u.1 = fu ∧ w.1 = fv) ∧ ¬(u.1 = fv ∧ w.1 = fu) := by
    intro u w hu hw
    simp only [H, deleteEdges_adj]
    split_ifs with h1 h2
    · simp only [Set.mem_singleton_iff, Sym2.eq_iff, Subtype.ext_iff, Fin.ext_iff,
        SimpleGraph.induce_adj]
      tauto
    · simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true, SimpleGraph.induce_adj]
      exact ⟨fun h => ⟨h, fun ⟨h1', h2'⟩ => h2 ⟨h1' ▸ hu, h2' ▸ hw⟩,
        fun ⟨h1', h2'⟩ => h2 ⟨h2' ▸ hw, h1' ▸ hu⟩⟩, fun h => h.1⟩
    · simp only [Set.mem_empty_iff_false, not_false_eq_true, and_true, SimpleGraph.induce_adj]
      exact ⟨fun h => ⟨h, fun ⟨h1', h2'⟩ => h1 ⟨h1' ▸ u.2, h2' ▸ w.2⟩,
        fun ⟨h1', h2'⟩ => h1 ⟨h2' ▸ w.2, h1' ▸ u.2⟩⟩, fun h => h.1⟩
  have hstep_mem : ∀ (vis : List Bool), maskToFinset m vis ⊆ Sset →
      ∀ w : Fin m, w ∈ maskToFinset m (step vis) ↔
        w ∈ maskToFinset m vis ∨
          ∃ hw : w ∈ Sset, ∃ u : Fin m, ∃ hu : u ∈ Sset,
            u ∈ maskToFinset m vis ∧ H.Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro vis hvis_sub w
    rw [mem_maskToFinset_iff]
    change (reachStep m adj S fu fv vis).getD w.1 false = true ↔ _
    simp only [reachStep]
    rw [List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map, List.getElem_range]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · rintro (hv | ⟨hwS, u, hu_lt, ⟨⟨⟨hu_vis, huw⟩, hne1⟩, hne2⟩⟩)
      · exact Or.inl (mem_maskToFinset_iff.mpr hv)
      · have hu_vis' : (⟨u, hu_lt⟩ : Fin m) ∈ maskToFinset m vis :=
          mem_maskToFinset_iff.mpr hu_vis
        have huS : (⟨u, hu_lt⟩ : Fin m) ∈ Sset := hvis_sub hu_vis'
        have hwS' : w ∈ Sset := mem_maskToFinset_iff.mpr hwS
        refine Or.inr ⟨hwS', ⟨u, hu_lt⟩, huS, hu_vis', (hadj_H_iff ⟨u, hu_lt⟩ w huS hwS').mpr ?_⟩
        refine ⟨(hadj ⟨u, hu_lt⟩ w).mp huw, ?_, ?_⟩
        · rintro ⟨h1, h2⟩; rcases hne1 with h | h <;> contradiction
        · rintro ⟨h1, h2⟩; rcases hne2 with h | h <;> contradiction
    · rintro (hv | ⟨hwS, u, huS, hu_vis, hadjH⟩)
      · exact Or.inl (mem_maskToFinset_iff.mp hv)
      · obtain ⟨htadj, hne1, hne2⟩ := (hadj_H_iff u w huS hwS).mp hadjH
        right
        refine ⟨mem_maskToFinset_iff.mp hwS, u.1, u.2, ⟨⟨⟨mem_maskToFinset_iff.mp hu_vis,
          (hadj u w).mpr htadj⟩, ?_⟩, ?_⟩⟩
        · by_cases h : u.1 = fu
          · exact Or.inr fun h' => hne1 ⟨h, h'⟩
          · exact Or.inl h
        · by_cases h : u.1 = fv
          · exact Or.inr fun h' => hne2 ⟨h, h'⟩
          · exact Or.inl h
  -- Invariant: `iter k ⊆ Sset` and every `w ∈ iter k` is in the component of `start`
  have hsound : ∀ k, ∀ w ∈ maskToFinset m (iter k),
      ∃ hw : w ∈ Sset, H.connectedComponentMk ⟨w, hw⟩ = H.connectedComponentMk ⟨start, hstart⟩ := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hws : w = start := (hinit_mem w).mp hw
      subst hws
      exact ⟨hstart, rfl⟩
    | succ k ih =>
      have hsub_k : maskToFinset m (iter k) ⊆ Sset := fun u hu => (ih u hu).1
      intro w hw
      rw [hiter_succ, hstep_mem _ hsub_k] at hw
      rcases hw with hw' | ⟨hwS, u, huS, hu_vis, hadjH⟩
      · exact ih w hw'
      · obtain ⟨_, hu_comp⟩ := ih u hu_vis
        exact ⟨hwS, (ConnectedComponent.sound hadjH.symm.reachable).trans hu_comp⟩
  have hsub_all : ∀ k, maskToFinset m (iter k) ⊆ Sset := fun k u hu => (hsound k u hu).1
  -- Completeness: every walk of length `≤ k` from `start` reaches a vertex in `iter k`
  have hwalk_reach : ∀ {k : ℕ} {w : (Sset : Set (Fin m))} (q : H.Walk ⟨start, hstart⟩ w),
      q.length ≤ k → w.1 ∈ maskToFinset m (iter k) := by
    intro k
    induction k with
    | zero =>
      intro w q hlen
      cases q with
      | nil => exact (hinit_mem start).mpr rfl
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro w q hlen
      cases q_rev : q.reverse with
      | nil =>
        have hmono_k : ∀ j, start ∈ maskToFinset m (iter j) := fun j => by
          induction j with
          | zero => exact (hinit_mem start).mpr rfl
          | succ j ihj => rw [hiter_succ, hstep_mem _ (hsub_all j)]; exact Or.inl ihj
        exact hmono_k (k + 1)
      | @cons _ prev _ hw_prev rest =>
        have hlen_rest : rest.reverse.length ≤ k := by
          have h1 : q.reverse.length = rest.length + 1 := by rw [q_rev]; simp
          rw [Walk.length_reverse] at h1 ⊢
          omega
        have hprev_in : prev.1 ∈ maskToFinset m (iter k) := ih rest.reverse hlen_rest
        rw [hiter_succ, hstep_mem _ (hsub_all k)]
        exact Or.inr ⟨w.2, prev.1, prev.2, hprev_in, hw_prev.symm⟩
  intro w
  constructor
  · exact hsound m w
  · rintro ⟨hwS, hcomp⟩
    obtain ⟨q⟩ := ConnectedComponent.exact hcomp.symm
    let p := q.toPath
    have hlen_lt : p.1.length < m := by
      have hnd := p.2.support_nodup
      have hcard_le : p.1.support.length ≤ Fintype.card (Sset : Set (Fin m)) :=
        hnd.length_le_card
      have hle_m : Fintype.card (Sset : Set (Fin m)) ≤ m := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]
        exact (Finset.card_le_univ Sset).trans_eq (by simp)
      have hsupp := p.1.length_support
      omega
    exact hwalk_reach p.1 (le_of_lt hlen_lt)

/-! ### Correctness of `extractSpineData`, `compMasks`, `enumSubtrees`, and DP Loops -/

/-- Lookup in a cons cell of an association list. -/
theorem tableLookup_cons (k : List Bool) (v : ℕ) (rest : List (List Bool × ℕ))
    (key : List Bool) :
    tableLookup ((k, v) :: rest) key = if k = key then v else tableLookup rest key := by
  unfold tableLookup
  by_cases h : k = key
  · subst h; simp
  · simp [h]

/-- `listMin cap l` is bounded above by `cap` and by every element of `l`. -/
theorem listMin_le (cap : ℕ) (l : List ℕ) :
    listMin cap l ≤ cap ∧ ∀ x ∈ l, listMin cap l ≤ x := by
  unfold listMin
  induction l generalizing cap with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (min cap a)
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hxtl

/-- Lower bound for `listMin cap l`. -/
theorem le_listMin {cap b : ℕ} {l : List ℕ} (hb : b ≤ cap) (hl : ∀ x ∈ l, b ≤ x) :
    b ≤ listMin cap l := by
  unfold listMin
  induction l generalizing cap with
  | nil => exact hb
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (le_min hb (hl a List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem a hx)

/-- When `l` is nonempty and bounded by `cap`, `listMin cap l` equals `l.toFinset.inf'`. -/
theorem listMin_eq_inf' {cap : ℕ} {l : List ℕ} (hl : l ≠ [])
    (hcap : ∀ x ∈ l, x ≤ cap) :
    have hne : l.toFinset.Nonempty := by
      cases l with
      | nil => exact absurd rfl hl
      | cons a tl => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
    listMin cap l = l.toFinset.inf' hne id := by
  intro hne
  apply le_antisymm
  · refine Finset.le_inf' hne _ fun x hx => (listMin_le cap l).2 x (List.mem_toFinset.mp hx)
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    have hle_cap : l.toFinset.inf' hne id ≤ cap :=
      (Finset.inf'_le id (List.mem_toFinset.mpr ha)).trans (hcap a ha)
    exact le_listMin hle_cap fun x hx => Finset.inf'_le id (List.mem_toFinset.mpr hx)

/-- `execDeg G G.distinctVertices v` equals `G.induced.degree ⟨v, hv⟩`. -/
theorem execDeg_eq_degree (G : Cslib.Complexity.Graph) {v : ℕ} (hv : v ∈ G.vertices) :
    execDeg G G.distinctVertices v = G.induced.degree ⟨v, hv⟩ := by
  classical
  unfold execDeg
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _), SimpleGraph.degree]
  refine Finset.card_bij (fun w hw => ⟨w, G.mem_distinctVertices.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
  · intro w hw
    have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
    exact (G.induced.mem_neighborFinset ⟨v, hv⟩ _).mpr
      (G.induced_adj.mpr ((G.adjBool_eq_true_iff v w).mp hw'.2))
  · intro w₁ _ w₂ _ heq; exact congrArg Subtype.val heq
  · intro x hx
    have hadj : G.adjBool v x.1 = true := (G.adjBool_eq_true_iff v x.1).mpr
      (G.induced_adj.mp ((G.induced.mem_neighborFinset _ _).mp hx))
    exact ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr x.2, hadj⟩),
      Subtype.ext rfl⟩

/-- `execSpineVerts G` has `Nodup` and lists precisely the spine vertices of `G.induced` when
`G.induced` is a tree on `≥ 3` vertices. -/
theorem execSpineVerts_spec (G : Cslib.Complexity.Graph)
    (hTree : G.induced.IsTree) (hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices}) :
    (execSpineVerts G).Nodup ∧
      ∀ v : ℕ, v ∈ execSpineVerts G ↔
        ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {w // w ∈ G.vertices}) ∈ spineVertices G.induced := by
  classical
  refine ⟨G.nodup_distinctVertices.filter _, fun v => ?_⟩
  simp only [execSpineVerts, List.mem_filter, decide_eq_true_eq, G.mem_distinctVertices]
  constructor
  · rintro ⟨hv, hdeg⟩
    rw [execDeg_eq_degree G hv] at hdeg
    refine ⟨hv, mem_spineVertices_iff.mpr (fun hL => ?_)⟩
    have := mem_treeLeaves_iff.mp hL
    omega
  · rintro ⟨hv, hsp⟩
    refine ⟨hv, ?_⟩
    rw [execDeg_eq_degree G hv]
    have hpos := degree_pos_of_isTree hTree (by omega) ⟨v, hv⟩
    have hne1 : G.induced.degree ⟨v, hv⟩ ≠ 1 := fun h =>
      (mem_spineVertices_iff.mp hsp) (mem_treeLeaves_iff.mpr h)
    omega

/-- Simple graph on `Fin m` decoded from an `m × m` Boolean adjacency matrix. -/
noncomputable def spineGraphOfAdj (m : ℕ) (adj : List (List Bool)) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel fun u v => (adj.getD u.1 []).getD v.1 false = true

/-- Isomorphism between `spineTree G.induced` and `spineGraphOfAdj m (execSpineAdj G)` on any
tree `G` with `≥ 3` vertices, preserving vertex IDs, leaf weights, and spine leaf count. -/
theorem spineGraphOfAdj_adj_iff (G : Cslib.Complexity.Graph)
    (hTree : G.induced.IsTree) (hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices}) :
    let sp := execSpineVerts G
    let m := sp.length
    let adj := execSpineAdj G
    ∃ φ : spineTree G.induced ≃g spineGraphOfAdj m adj,
      (∀ u v : Fin m, (adj.getD u.1 []).getD v.1 false = true ↔ (spineGraphOfAdj m adj).Adj u v) ∧
      (∀ i : Fin m, (φ.symm i).1.1 = sp.getD i.1 0) ∧
      (∀ i : Fin m, (execLeafWts G).getD i.1 0 = spineLeafDeg G.induced (φ.symm i)) ∧
      execSpineLeafCount G = spineLeafCount G.induced := by
  classical
  intro sp m adj
  obtain ⟨hnd, hmem_sp⟩ := execSpineVerts_spec G hTree hcard
  have hadj_get : ∀ i j : Fin m,
      (adj.getD i.1 []).getD j.1 false = G.adjBool (sp.getD i.1 0) (sp.getD j.1 0) := by
    intro i j
    have hi : i.1 < sp.length := i.2
    have hj : j.1 < sp.length := j.2
    have hadj_i : adj.getD i.1 [] = sp.map (fun v => G.adjBool (sp[i.1]'hi) v) := by
      change (sp.map (fun u => sp.map fun v => G.adjBool u v)).getD i.1 [] = _
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    rw [hadj_i, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have hadj_symm : ∀ i j : Fin m,
      (adj.getD i.1 []).getD j.1 false = true ↔
        G.toSimpleGraph.Adj (sp.getD i.1 0) (sp.getD j.1 0) := by
    intro i j
    rw [hadj_get i j, G.adjBool_eq_true_iff]
  have hadj_iff : ∀ u v : Fin m,
      (adj.getD u.1 []).getD v.1 false = true ↔ (spineGraphOfAdj m adj).Adj u v := by
    intro u v
    simp only [spineGraphOfAdj, SimpleGraph.fromRel_adj, hadj_symm]
    constructor
    · intro h
      have hne : u ≠ v := fun heq => by subst heq; exact h.ne rfl
      exact ⟨hne, Or.inl h⟩
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
  let eqv : Fin m ≃ {x : {v // v ∈ G.vertices} // x ∈ spineVertices G.induced} :=
    { toFun := fun i =>
        have hi_mem : sp[i.1]'i.2 ∈ sp := List.getElem_mem i.2
        have hsp_i := (hmem_sp _).mp hi_mem
        ⟨⟨sp[i.1]'i.2, hsp_i.1⟩, hsp_i.2⟩
      invFun := fun x =>
        have hx_mem : x.1.1 ∈ sp := (hmem_sp x.1.1).mpr ⟨x.1.2, x.2⟩
        ⟨sp.idxOf x.1.1, List.idxOf_lt_length_of_mem hx_mem⟩
      left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.1 i.2)
      right_inv := fun x => by
        have hx_mem : x.1.1 ∈ sp := (hmem_sp x.1.1).mpr ⟨x.1.2, x.2⟩
        exact Subtype.ext (Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_mem))) }
  let φ : spineTree G.induced ≃g spineGraphOfAdj m adj :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {a b} => by
        rw [← hadj_iff, hadj_symm, spineTree_adj, G.induced_adj]
        have ha : sp.getD (eqv.symm a).1 0 = a.1.1 := by
          rw [List.getD_eq_getElem _ _ (eqv.symm a).2]
          exact List.getElem_idxOf
            (List.idxOf_lt_length_of_mem ((hmem_sp a.1.1).mpr ⟨a.1.2, a.2⟩))
        have hb : sp.getD (eqv.symm b).1 0 = b.1.1 := by
          rw [List.getD_eq_getElem _ _ (eqv.symm b).2]
          exact List.getElem_idxOf
            (List.idxOf_lt_length_of_mem ((hmem_sp b.1.1).mpr ⟨b.1.2, b.2⟩))
        rw [ha, hb] }
  refine ⟨φ, hadj_iff, fun i => ?_, fun i => ?_, ?_⟩
  · change sp[i.1]'i.2 = sp.getD i.1 0
    rw [List.getD_eq_getElem _ _ i.2]
  · have hi : i.1 < sp.length := i.2
    change (sp.map fun u => G.distinctVertices.countP fun v =>
      decide (execDeg G G.distinctVertices v = 1) && G.adjBool v u).getD i.1 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    rw [spineLeafDeg_eq_card, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
    refine Finset.card_bij
      (fun w hw => ⟨w, G.mem_distinctVertices.mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
      ?_ ?_ ?_
    · intro w hw
      have hw' := List.mem_filter.mp (List.mem_toFinset.mp hw)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
      have hvw : w ∈ G.vertices := G.mem_distinctVertices.mp hw'.1
      have hdeg1 : G.induced.degree ⟨w, hvw⟩ = 1 := by
        rw [← execDeg_eq_degree G hvw]; exact hw'.2.1
      have hadj_w : G.induced.Adj ⟨w, hvw⟩ (φ.symm i).1 := by
        change G.toSimpleGraph.Adj w sp[i.1]
        exact (G.adjBool_eq_true_iff w sp[i.1]).mp hw'.2.2
      exact Finset.mem_filter.mpr ⟨mem_treeLeaves_iff.mpr hdeg1, hadj_w⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxL, hx_adj⟩
      have hdeg1 : execDeg G G.distinctVertices x.1 = 1 := by
        rw [execDeg_eq_degree G x.2]; exact mem_treeLeaves_iff.mp hxL
      have hadj_b : G.adjBool x.1 sp[i.1] = true :=
        (G.adjBool_eq_true_iff x.1 sp[i.1]).mpr (G.induced_adj.mp hx_adj)
      refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr x.2, ?_⟩),
        Subtype.ext rfl⟩
      simp [hdeg1, hadj_b]
  · -- `execSpineLeafCount G = spineLeafCount G.induced`
    rw [spineLeafCount_eq_card]
    unfold execSpineLeafCount
    have hrow_deg : ∀ i : Fin m,
        (adj.getD i.1 []).countP id = (spineGraphOfAdj m adj).degree i := by
      intro i
      have hi : i.1 < sp.length := i.2
      have hlen_row : (adj.getD i.1 []).length = m := by
        change ((sp.map fun u => sp.map fun v => G.adjBool u v).getD i.1 []).length = sp.length
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.length_map]
      rw [countP_id_eq_card_maskToFinset hlen_row, SimpleGraph.degree]
      congr 1; ext j
      rw [mem_maskToFinset_iff, SimpleGraph.mem_neighborFinset]
      exact hadj_iff i j
    have hcnt : adj.countP (fun row => decide (row.countP id = 1)) =
        (Finset.univ.filter fun i : Fin m => (spineGraphOfAdj m adj).degree i = 1).card := by
      rw [List.countP_eq_length_filter]
      have hadj_len : adj.length = m := List.length_map _
      have hmap : (List.finRange m).map (fun i : Fin m => adj.getD i.1 []) = adj := by
        refine List.ext_getElem (by simp [hadj_len]) fun i h1 h2 => ?_
        simp only [List.getElem_map, List.getElem_finRange]
        exact List.getD_eq_getElem _ _ h2
      conv_lhs => rw [← hmap]
      rw [List.filter_map, List.length_map,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1; ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, hrow_deg i]
    rw [hcnt]
    refine Finset.card_bij (fun i _ => φ.symm i) ?_ ?_ ?_
    · intro i hi
      have hdeg1 := (Finset.mem_filter.mp hi).2
      refine mem_treeLeaves_iff.mpr ?_
      have hiso_deg :
          (spineTree G.induced).degree (φ.symm i) = (spineGraphOfAdj m adj).degree i :=
        φ.symm.degree_eq i
      rw [hiso_deg, hdeg1]
    · intro i₁ _ i₂ _ h; exact φ.symm.injective h
    · intro x hx
      refine ⟨φ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.symm_apply_apply x⟩
      have hiso_deg : (spineGraphOfAdj m adj).degree (φ x) = (spineTree G.induced).degree x :=
        φ.degree_eq x
      rw [hiso_deg, mem_treeLeaves_iff.mp hx]

/-- On every finite tree `G : Cslib.Complexity.Graph`, `execSpineLeafCount G` equals
`spineLeafCount G.induced`. -/
theorem execSpineLeafCount_eq_of_isTree {G : Cslib.Complexity.Graph} (hTree : G.induced.IsTree) :
    execSpineLeafCount G = spineLeafCount G.induced := by
  classical
  by_cases hcard : 3 ≤ Fintype.card {v // v ∈ G.vertices}
  · exact (spineGraphOfAdj_adj_iff G hTree hcard).choose_spec.2.2.2
  · -- When `|V| ≤ 2`, `execSpineVerts G = []` and `spineTree G.induced` has `≤ 1` vertex.
    have hno_sp : execSpineVerts G = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hv
      simp only [execSpineVerts, List.mem_filter, decide_eq_true_eq, G.mem_distinctVertices] at hv
      rw [execDeg_eq_degree G hv.1] at hv
      have hsub : G.induced.neighborFinset ⟨v, hv.1⟩ ⊆ Finset.univ.erase ⟨v, hv.1⟩ := fun z hz =>
        Finset.mem_erase.mpr
          ⟨((G.induced.mem_neighborFinset _ z).mp hz).ne.symm, Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle
      have := Fintype.card_pos_iff.mpr ⟨(⟨v, hv.1⟩ : {w // w ∈ G.vertices})⟩
      rw [SimpleGraph.degree] at hv
      omega
    have hlhs : execSpineLeafCount G = 0 := by
      simp [execSpineLeafCount, execSpineAdj, hno_sp]
    have hrhs : spineLeafCount G.induced = 0 := by
      rw [spineLeafCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hdeg1 : (spineTree G.induced).degree x = 1 := mem_treeLeaves_iff.mp hx
      have hpos_v : 0 < Fintype.card {v // v ∈ G.vertices} :=
        Fintype.card_pos_iff.mpr hTree.connected.nonempty
      by_cases h1 : Fintype.card {v // v ∈ G.vertices} = 1
      · have hsub : Subsingleton {v // v ∈ G.vertices} :=
          Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hnb_empty : (spineTree G.induced).neighborFinset x = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hadj := ((spineTree G.induced).mem_neighborFinset x y).mp hy
          exact hadj.ne (Subtype.ext (Subsingleton.elim x.1 y.1))
        rw [SimpleGraph.degree, hnb_empty, Finset.card_empty] at hdeg1
        omega
      · have h2 : 2 ≤ Fintype.card {v // v ∈ G.vertices} := by omega
        have hpos_d : 1 ≤ G.induced.degree x.1 := degree_pos_of_isTree hTree h2 x.1
        have hsub : G.induced.neighborFinset x.1 ⊆ Finset.univ.erase x.1 := fun z hz =>
          Finset.mem_erase.mpr
            ⟨((G.induced.mem_neighborFinset _ z).mp hz).ne.symm, Finset.mem_univ _⟩
        have hle_d := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle_d
        have hdeg_x : G.induced.degree x.1 = 1 := by
          rw [SimpleGraph.degree] at hpos_d ⊢; omega
        exact (mem_spineVertices_iff.mp x.2) (mem_treeLeaves_iff.mpr hdeg_x)
    rw [hlhs, hrhs]

/-- Length of `eraseMaskBit m S x` is `m`. -/
theorem eraseMaskBit_length (m : ℕ) (S : List Bool) (x : ℕ) :
    (eraseMaskBit m S x).length = m := by
  simp [eraseMaskBit]

/-- Entry `i < m` of `eraseMaskBit m S x`. -/
theorem eraseMaskBit_getD (m : ℕ) (S : List Bool) (x i : ℕ) (hi : i < m) :
    (eraseMaskBit m S x).getD i false = (S.getD i false && !decide (i = x)) := by
  simp only [eraseMaskBit]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- One step of `enumSubtreesBody` adds at most one mask to the accumulator. -/
theorem enumSubtreesBody_length_le (m d : ℕ) (adj : List (List Bool)) (idx : ℕ)
    (acc : List (List Bool)) : (enumSubtreesBody m d adj idx acc).length ≤ acc.length + 1 := by
  dsimp only [enumSubtreesBody]
  split_ifs <;> simp

/-- `enumSubtreesBody` preserves the length-`m` invariant on all accumulated masks. -/
theorem mem_enumSubtreesBody_length (m d : ℕ) (adj : List (List Bool)) (idx : ℕ)
    (acc : List (List Bool)) (hacc : ∀ S ∈ acc, S.length = m) :
    ∀ S ∈ enumSubtreesBody m d adj idx acc, S.length = m := by
  intro S hS
  dsimp only [enumSubtreesBody] at hS
  split_ifs at hS
  · exact hacc S hS
  · rcases List.mem_cons.mp hS with rfl | hSin
    · exact pruneHull_length _ _ _
    · exact hacc S hSin

/-- Membership characterization for `enumSubtreesBody`. -/
theorem mem_enumSubtreesBody_iff (m d : ℕ) (adj : List (List Bool)) (idx : ℕ)
    (acc : List (List Bool)) (U : List Bool) :
    U ∈ enumSubtreesBody m d adj idx acc ↔
      U = pruneHull m adj (decodeBaseMask m d idx) ∨ U ∈ acc := by
  dsimp only [enumSubtreesBody]
  split_ifs with hmem
  · rcases List.any_eq_true.mp hmem with ⟨V, hV, hVS⟩
    have hVS' : V = pruneHull m adj (decodeBaseMask m d idx) := of_decide_eq_true hVS
    exact ⟨Or.inr, fun h => h.elim (fun hU => hU ▸ hVS' ▸ hV) id⟩
  · exact List.mem_cons

/-- `enumSubtreesBody` preserves `Nodup`. -/
theorem nodup_enumSubtreesBody (m d : ℕ) (adj : List (List Bool)) (idx : ℕ)
    {acc : List (List Bool)} (hnd : acc.Nodup) :
    (enumSubtreesBody m d adj idx acc).Nodup := by
  dsimp only [enumSubtreesBody]
  split_ifs with hmem
  · exact hnd
  · refine List.nodup_cons.mpr
      ⟨fun h => hmem (List.any_eq_true.mpr ⟨_, h, decide_eq_true rfl⟩), hnd⟩

/-- When `¬(n ≤ 2 ∨ m ≤ 1)`, `enumSubtrees` equals folding `enumSubtreesBody` over
`List.range (m ^ d)`. -/
theorem enumSubtrees_eq_foldl {n m d : ℕ} {adj : List (List Bool)} (h : ¬(n ≤ 2 ∨ m ≤ 1)) :
    enumSubtrees n m d adj =
      (List.range (m ^ d)).foldl (fun acc i => enumSubtreesBody m d adj i acc) [] := by
  simp only [enumSubtrees, h, ↓reduceIte, powNat_eq]
  exact IndexFold.run_accumulator _ _ _

/-- Membership characterization for `bucketSortMasks`. -/
theorem mem_bucketSortMasks_iff (m : ℕ) (masks : List (List Bool)) (S : List Bool) :
    S ∈ bucketSortMasks m masks ↔ S ∈ masks ∧ 1 ≤ S.countP id ∧ S.countP id ≤ m := by
  simp only [bucketSortMasks, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hSm, hcnt⟩
    exact ⟨hSm, by omega, by omega⟩
  · rintro ⟨hSm, h1, hle⟩
    exact ⟨S.countP id - 1, by omega, hSm, by omega⟩

/-- `bucketSortMasks` does not increase the number of masks. -/
theorem bucketSortMasks_length_le (m : ℕ) (masks : List (List Bool)) :
    (bucketSortMasks m masks).length ≤ masks.length := by
  unfold bucketSortMasks
  have hsum : ∀ k, ((List.range k).flatMap fun j =>
      masks.filter fun S => decide (S.countP id = j + 1)).length =
      ∑ j ∈ Finset.range k, (masks.filter fun S => decide (S.countP id = j + 1)).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        Finset.sum_range_succ, ih]
  have htot : ∀ (l : List (List Bool)),
      (∑ k ∈ Finset.range m,
        (l.filter fun S => decide (S.countP id = k + 1)).length) ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons, List.length_cons]
      have hstep : (∑ k ∈ Finset.range m,
          (if decide (a.countP id = k + 1) = true then
            a :: (tl.filter fun S => decide (S.countP id = k + 1))
           else tl.filter fun S => decide (S.countP id = k + 1)).length) =
          (∑ k ∈ Finset.range m, (tl.filter fun S => decide (S.countP id = k + 1)).length) +
            (∑ k ∈ Finset.range m, if a.countP id = k + 1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases heq : a.countP id = k + 1 <;> simp [heq]
      have h1 : (∑ k ∈ Finset.range m, if a.countP id = k + 1 then 1 else 0) ≤ 1 := by
        by_cases hpos : 1 ≤ a.countP id ∧ a.countP id ≤ m
        · rw [Finset.sum_eq_single (a.countP id - 1)]
          · split_ifs <;> omega
          · intro k _ hne; split_ifs with heq <;> [omega; rfl]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [Finset.sum_eq_zero]
          · omega
          · intro k hk; rw [Finset.mem_range] at hk; split_ifs with heq <;> [omega; rfl]
      rw [hstep]; omega
  exact (hsum m) ▸ htot masks

/-- `augWeight` equals the `Finset` sum of `1 + leafWts[i]` over `maskToFinset m S`. -/
theorem augWeight_eq_sum (m : ℕ) (leafWts : List ℕ) (S : List Bool) :
    augWeight m leafWts S =
      ∑ i ∈ maskToFinset m S, (1 + leafWts.getD i.1 0) := by
  classical
  unfold augWeight
  have hfold : ∀ (k : ℕ) (init : ℕ),
      (List.range k).foldl
        (fun acc i => if S.getD i false then acc + (1 + leafWts.getD i 0) else acc) init =
      init + ∑ i ∈ (Finset.range k).filter (fun i => S.getD i false = true),
        (1 + leafWts.getD i 0) := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih init,
        Finset.range_add_one, Finset.filter_insert]
      split_ifs with hk
      · rw [Finset.sum_insert (by simp)]
        omega
      · rfl
  rw [hfold m 0, zero_add]
  refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_maskToFinset_iff.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro i hi
    exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, mem_maskToFinset_iff.mp hi⟩,
      Fin.ext rfl⟩

/-- `tableLookup` returns `0` when `find?` returns `none`. -/
theorem tableLookup_eq_zero_of_find?_none {table : List (List Bool × ℕ)} {key : List Bool}
    (h : table.find? (fun kv => decide (kv.1 = key)) = none) :
    tableLookup table key = 0 := by
  simp [tableLookup, h]

/-- `tableLookup` returns `kv.2` when `find?` returns `some kv`. -/
theorem tableLookup_eq_of_find?_some {table : List (List Bool × ℕ)} {key : List Bool}
    {kv : List Bool × ℕ} (h : table.find? (fun kv => decide (kv.1 = key)) = some kv) :
    tableLookup table key = kv.2 := by
  simp [tableLookup, h]

end Papers.arxiv_2105_12093

