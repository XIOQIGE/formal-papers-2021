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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.PCP.Approximation.KCenter
public import Papers.arxiv_2111_05780.Defs

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD

/-!
# NP-Hardness and Inapproximability of $2$-GBST (Section 3, Theorem 4 & Corollary 1)

This module formalizes Section 3 (**Theorem 4**, `main.tex:264-287`, and
**Corollary 1**, `main.tex:289-294`) of Biniaz, Maheshwari, and Smid
(`arXiv:2111.05780`):

* `IsSymmetricDistMatrix`, `IsEncodedTwoGBSTInstance`, `IsEncodedMetricTwoGBSTInstance`,
  `IsFeasibleEncodedGBST`, `graphBottleneckNat`: encoded finite-graph model for $2$-GBST reusing
  `Cslib.Complexity.KCenter.encDistMatrix`, `KCenter.IsInstance`, and `TSP.finDist`.
* `gbstReduceRaw` and `gbstReduceThreeSAT`: the polynomial-time reduction from `ThreeSAT`
  (`Cslib.Complexity.ThreeSAT_npComplete`) with off-edge weight `W ≥ 2`.
* `metricTwoGBSTDecision_npHard`: deciding whether a metric $2$-GBST instance admits a tree of
  bottleneck at most `1` is `NP`-hard.
* `P_eq_NP_of_metric_twoGBST_approx` (**Theorem 4**): unless `P = NP`,
  no polynomial-time algorithm approximates metric $2$-GBST within any factor `ρ < 2`.
* `P_eq_NP_of_nonmetric_twoGBST_approx` (**Corollary 1**): unless
  `P = NP`, no polynomial-time algorithm approximates non-metric $2$-GBST within any constant
  factor `c`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoded $2$-GBST model -/

/-- Binary encoding of a $2$-GBST instance `(D, clusters)`: a distance matrix
(`KCenter.encDistMatrix`) paired with a list of clusters (lists of binary vertex indices). -/
abbrev encGBSTInstance : List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair KCenter.encDistMatrix (encList (encList encNat))

/-- Binary encoding of a $2$-GBST output `(verts, edges)`: selected vertex indices paired with
edge pairs. -/
abbrev encGBSTOutput : List ℕ × List (ℕ × ℕ) ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encNat encNat))

/-- A symmetric, zero-diagonal square matrix of natural-number edge weights (the non-metric
distance model for Corollary 1 and Corollary 2). -/
structure IsSymmetricDistMatrix (D : List (List ℕ)) : Prop where
  /-- Every row lists weights to all `D.length` vertices. -/
  length_row : ∀ row ∈ D, row.length = D.length
  /-- Self-distances are `0`. -/
  dist_self : ∀ i < D.length, TSP.dist D i i = 0
  /-- Edge weights are symmetric. -/
  symm : ∀ i < D.length, ∀ j < D.length, TSP.dist D i j = TSP.dist D j i

/-- Every metric distance matrix (`KCenter.IsInstance`) is a symmetric distance matrix. -/
theorem IsSymmetricDistMatrix.of_kCenter {D : List (List ℕ)} (h : KCenter.IsInstance D) :
    IsSymmetricDistMatrix D :=
  ⟨h.length_row, h.dist_self, h.isMetric.symm⟩

/-- A valid encoded (non-metric) $2$-GBST instance `(D, clusters)`: a symmetric weight matrix `D`
whose vertices `0, …, D.length - 1` are partitioned into clusters of size `1` or `2`. -/
structure IsEncodedTwoGBSTInstance (D : List (List ℕ)) (clusters : List (List ℕ)) : Prop where
  /-- `D` is a symmetric zero-diagonal square weight matrix. -/
  dist_ok : IsSymmetricDistMatrix D
  /-- Every cluster has size `1` or `2` and no duplicates. -/
  clusters_size : ∀ C ∈ clusters, 1 ≤ C.length ∧ C.length ≤ 2 ∧ C.Nodup
  /-- Every vertex named in a cluster is a valid index `< D.length`. -/
  clusters_bounds : ∀ C ∈ clusters, ∀ x ∈ C, x < D.length
  /-- Every vertex `v < D.length` belongs to a unique cluster. -/
  clusters_partition : ∀ v < D.length, ∃! i : Fin clusters.length, v ∈ clusters[i]

/-- A valid encoded **metric** $2$-GBST instance: `D` additionally satisfies the triangle
inequality (`KCenter.IsInstance D`). -/
def IsEncodedMetricTwoGBSTInstance (D : List (List ℕ)) (clusters : List (List ℕ)) : Prop :=
  KCenter.IsInstance D ∧ IsEncodedTwoGBSTInstance D clusters

/-- Characterization of `IsEncodedMetricTwoGBSTInstance`. -/
theorem isEncodedMetricTwoGBSTInstance_iff {D : List (List ℕ)} {clusters : List (List ℕ)} :
    IsEncodedMetricTwoGBSTInstance D clusters ↔
      KCenter.IsInstance D ∧ IsEncodedTwoGBSTInstance D clusters :=
  Iff.rfl

/-- The finite set of vertices of `D` selected by a vertex list `verts`. -/
def selectedVerts (D : List (List ℕ)) (verts : List ℕ) : Finset (Fin D.length) :=
  Finset.univ.filter fun i : Fin D.length => (i : ℕ) ∈ verts

/-- Membership characterization for `selectedVerts`. -/
theorem mem_selectedVerts {D : List (List ℕ)} {verts : List ℕ} {i : Fin D.length} :
    i ∈ selectedVerts D verts ↔ (i : ℕ) ∈ verts := by
  simp [selectedVerts]

/-- The undirected graph induced on `selectedVerts D verts` by an edge list `edges`. -/
def edgeListGraph (D : List (List ℕ)) (verts : List ℕ) (edges : List (ℕ × ℕ)) :
    SimpleGraph (selectedVerts D verts) where
  Adj x y := x ≠ y ∧ (((x.1 : ℕ), (y.1 : ℕ)) ∈ edges ∨ ((y.1 : ℕ), (x.1 : ℕ)) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `edgeListGraph`. -/
theorem edgeListGraph_adj {D : List (List ℕ)} {verts : List ℕ} {edges : List (ℕ × ℕ)}
    {x y : selectedVerts D verts} :
    (edgeListGraph D verts edges).Adj x y ↔
      x ≠ y ∧ (((x.1 : ℕ), (y.1 : ℕ)) ∈ edges ∨ ((y.1 : ℕ), (x.1 : ℕ)) ∈ edges) :=
  Iff.rfl

/-- Feasibility of a $2$-GBST output `(verts, edges)` on `(D, clusters)`: the edge list forms a
tree on `selectedVerts D verts`, which contains exactly one vertex from each cluster. -/
def IsFeasibleEncodedGBST (D : List (List ℕ)) (clusters : List (List ℕ))
    (verts : List ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  (edgeListGraph D verts edges).IsTree ∧
    ∀ i : Fin clusters.length,
      ∃! x : Fin D.length, x ∈ selectedVerts D verts ∧ (x : ℕ) ∈ clusters[i]

/-- Characterization of `IsFeasibleEncodedGBST`. -/
theorem isFeasibleEncodedGBST_iff {D : List (List ℕ)} {clusters : List (List ℕ)}
    {verts : List ℕ} {edges : List (ℕ × ℕ)} :
    IsFeasibleEncodedGBST D clusters verts edges ↔
      (edgeListGraph D verts edges).IsTree ∧
        ∀ i : Fin clusters.length,
          ∃! x : Fin D.length, x ∈ selectedVerts D verts ∧ (x : ℕ) ∈ clusters[i] :=
  Iff.rfl

/-- Bottleneck weight (in `ℕ`) of a graph `G` on a vertex subset `S ⊆ Fin D.length` under the
weight matrix `D`. -/
noncomputable def graphBottleneckNat (D : List (List ℕ)) {S : Finset (Fin D.length)}
    (G : SimpleGraph S) : ℕ := by
  classical
  exact Finset.univ.sup fun p : S × S => if G.Adj p.1 p.2 then TSP.finDist D p.1.1 p.2.1 else 0

theorem graphBottleneckNat_le_iff {D : List (List ℕ)} {S : Finset (Fin D.length)}
    {G : SimpleGraph S} {B : ℕ} :
    graphBottleneckNat D G ≤ B ↔ ∀ x y : S, G.Adj x y → TSP.finDist D x.1 y.1 ≤ B := by
  classical
  simp only [graphBottleneckNat, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    Prod.forall]
  constructor
  · intro h x y hxy
    have h1 := h x y
    simpa [hxy] using h1
  · intro h x y
    split_ifs with hxy
    · exact h x y hxy
    · exact Nat.zero_le B

/-- Decision version of metric $2$-GBST: metric $2$-GBST instances admitting a feasible tree of
bottleneck at most `1`. -/
def MetricTwoGBSTDecision : Set (List (List ℕ) × List (List ℕ)) :=
  {inst | IsEncodedMetricTwoGBSTInstance inst.1 inst.2 ∧
    ∃ verts edges, IsFeasibleEncodedGBST inst.1 inst.2 verts edges ∧
      graphBottleneckNat inst.1 (edgeListGraph inst.1 verts edges) ≤ 1}

/-! ### Reduction from `ThreeSAT` (`main.tex:268-294`) -/

/-- Directed unit-weight adjacency test for the $3$-SAT-to-$2$-GBST reduction (`main.tex:281`):
vertex `0` is root `r`, vertices `1 .. n` are positive literals `v_i`, vertices `1 + n .. 2n`
are negative literals `¬v_i`, and vertices `1 + 2n .. 2n + m` are clause vertices `p_j`. -/
@[expose] def gbstUnitAdjDir (φ : CNF ℕ) (u v : ℕ) : Bool :=
  let vars := φ.distinctVars
  let n := vars.length
  let m := φ.length
  (decide (u = 0) && decide (1 ≤ v) && decide (v < 1 + 2 * n)) ||
  (decide (1 ≤ u) && decide (u < 1 + n) && decide (1 + 2 * n ≤ v) &&
    decide (v < 1 + 2 * n + m) &&
    decide ((vars.getD (u - 1) 0, true) ∈ φ.getD (v - (1 + 2 * n)) [])) ||
  (decide (1 + n ≤ u) && decide (u < 1 + 2 * n) && decide (1 + 2 * n ≤ v) &&
    decide (v < 1 + 2 * n + m) &&
    decide ((vars.getD (u - (1 + n)) 0, false) ∈ φ.getD (v - (1 + 2 * n)) []))

/-- Entry `(u, v)` of the reduction distance matrix with off-edge weight `W`. -/
@[expose] def gbstEntry (W : ℕ) (φ : CNF ℕ) (u v : ℕ) : ℕ :=
  if u = v then 0 else if gbstUnitAdjDir φ u v || gbstUnitAdjDir φ v u then 1 else W

/-- Raw reduction from a CNF formula `φ` to a $2$-GBST instance `(D, clusters)` with off-edge
weight `W` (`W = 2` for metric Theorem 4; `W = c + 1` for non-metric Corollary 1). -/
@[expose] def gbstReduceRaw (W : ℕ) (φ : CNF ℕ) : List (List ℕ) × List (List ℕ) :=
  let n := φ.distinctVars.length
  let m := φ.length
  let N := 1 + 2 * n + m
  let D := (List.range N).map fun u => (List.range N).map fun v => gbstEntry W φ u v
  let clusters :=
    [0] :: (((List.range n).map fun i => [1 + i, 1 + n + i]) ++
      ((List.range m).map fun j => [1 + 2 * n + j]))
  (D, clusters)

/-- Fixed valid NO-instance with off-edge weight `W ≥ 2`: two singleton clusters at distance `W`. -/
@[expose] def gbstNoInstance (W : ℕ) : List (List ℕ) × List (List ℕ) :=
  ([[0, W], [W, 0]], [[0], [1]])

/-- Guarded reduction from `ThreeSAT` to `2`-GBST: returns `gbstReduceRaw W φ` when every clause
has width at most `3`, and `gbstNoInstance W` otherwise. -/
@[expose] def gbstReduceThreeSAT (W : ℕ) (φ : CNF ℕ) : List (List ℕ) × List (List ℕ) :=
  if φ.all fun c => decide (c.length ≤ 3) then gbstReduceRaw W φ else gbstNoInstance W

private theorem length_gbstReduceRaw_fst (W : ℕ) (φ : CNF ℕ) :
    (gbstReduceRaw W φ).1.length = 1 + 2 * φ.distinctVars.length + φ.length := by
  simp [gbstReduceRaw]

private theorem length_gbstReduceRaw_snd (W : ℕ) (φ : CNF ℕ) :
    (gbstReduceRaw W φ).2.length = 1 + φ.distinctVars.length + φ.length := by
  simp [gbstReduceRaw]; omega

private theorem gbstReduceRaw_clusters_getElem (W : ℕ) (φ : CNF ℕ)
    (idx : Fin (gbstReduceRaw W φ).2.length) :
    (gbstReduceRaw W φ).2[idx] =
      if idx.1 = 0 then [0]
      else if idx.1 < 1 + φ.distinctVars.length then
        [1 + (idx.1 - 1), 1 + φ.distinctVars.length + (idx.1 - 1)]
      else [1 + 2 * φ.distinctVars.length + (idx.1 - (1 + φ.distinctVars.length))] := by
  rcases idx with ⟨idx, hidx⟩
  have hlen := length_gbstReduceRaw_snd W φ
  cases idx with
  | zero => simp [gbstReduceRaw]
  | succ k =>
    have hsucc_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [Fin.getElem_fin, hsucc_ne, ↓reduceIte]
    simp only [gbstReduceRaw, List.getElem_cons_succ]
    by_cases hk : k < φ.distinctVars.length
    · have hk' : k + 1 < 1 + φ.distinctVars.length := by omega
      rw [ite_eq_left hk', List.getElem_append_left (by simp; omega)]
      simp
    · have hk' : ¬ (k + 1 < 1 + φ.distinctVars.length) := by omega
      rw [ite_eq_right hk', List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1; congr 1; omega

private theorem dist_gbstReduceRaw (W : ℕ) (φ : CNF ℕ) {u v : ℕ}
    (hu : u < 1 + 2 * φ.distinctVars.length + φ.length)
    (hv : v < 1 + 2 * φ.distinctVars.length + φ.length) :
    TSP.dist (gbstReduceRaw W φ).1 u v = gbstEntry W φ u v := by
  simp only [gbstReduceRaw, TSP.dist, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, List.getElem?_range hv, Option.map_some, Option.getD_some]

private theorem gbstEntry_symm (W : ℕ) (φ : CNF ℕ) (u v : ℕ) :
    gbstEntry W φ u v = gbstEntry W φ v u := by
  simp only [gbstEntry]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, Bool.or_comm]

/-- For every `W`, `gbstReduceRaw W φ` is a valid encoded $2$-GBST instance. -/
theorem isEncodedTwoGBSTInstance_gbstReduceRaw (W : ℕ) (φ : CNF ℕ) :
    IsEncodedTwoGBSTInstance (gbstReduceRaw W φ).1 (gbstReduceRaw W φ).2 := by
  set n := φ.distinctVars.length
  set m := φ.length
  set N := 1 + 2 * n + m
  have hlen : (gbstReduceRaw W φ).1.length = N := length_gbstReduceRaw_fst W φ
  have hcl_len : (gbstReduceRaw W φ).2.length = 1 + n + m := length_gbstReduceRaw_snd W φ
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    rw [hlen]; simp [N, n, m]
  · intro i hi
    rw [hlen] at hi
    rw [dist_gbstReduceRaw W φ hi hi, gbstEntry]
    simp
  · intro i hi j hj
    rw [hlen] at hi hj
    rw [dist_gbstReduceRaw W φ hi hj, dist_gbstReduceRaw W φ hj hi, gbstEntry_symm]
  · intro C hC
    simp only [gbstReduceRaw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hC
    rcases hC with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · simp
    · refine ⟨by simp, by simp, ?_⟩
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true, List.not_mem_nil,
        not_false_eq_true]
      omega
    · simp
  · intro C hC x hx
    rw [hlen]
    simp only [gbstReduceRaw, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hC
    rcases hC with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [List.mem_singleton] at hx; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    · simp only [List.mem_singleton] at hx; omega
  · intro v hv
    rw [hlen] at hv
    have hn_eq : φ.distinctVars.length = n := rfl
    by_cases hv0 : v = 0
    · refine ⟨⟨0, by omega⟩, ?_, fun j hj => ?_⟩
      · dsimp only; rw [gbstReduceRaw_clusters_getElem]; simp [hv0]
      · dsimp only at hj; rw [gbstReduceRaw_clusters_getElem] at hj
        split_ifs at hj with h0 h1
        · exact Fin.ext h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
        · simp only [List.mem_singleton] at hj; omega
    · by_cases hv1 : v < 1 + n
      · refine ⟨⟨v, by omega⟩, ?_, fun j hj => ?_⟩
        · dsimp only; rw [gbstReduceRaw_clusters_getElem]
          simp only [hv0, hv1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, n]
          left; omega
        · dsimp only at hj; rw [gbstReduceRaw_clusters_getElem] at hj
          split_ifs at hj with h0 h1
          · simp only [List.mem_singleton] at hj; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            apply Fin.ext; dsimp only; omega
          · simp only [List.mem_singleton] at hj; omega
      · by_cases hv2 : v < 1 + 2 * n
        · refine ⟨⟨v - n, by omega⟩, ?_, fun j hj => ?_⟩
          · dsimp only; rw [gbstReduceRaw_clusters_getElem]
            have hne0 : v - n ≠ 0 := by omega
            have hlt : v - n < 1 + n := by omega
            simp only [hne0, hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, n]
            right; omega
          · dsimp only at hj; rw [gbstReduceRaw_clusters_getElem] at hj
            split_ifs at hj with h0 h1
            · simp only [List.mem_singleton] at hj; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              apply Fin.ext; dsimp only; omega
            · simp only [List.mem_singleton] at hj; omega
        · refine ⟨⟨1 + n + (v - (1 + 2 * n)), by omega⟩, ?_, fun j hj => ?_⟩
          · dsimp only; rw [gbstReduceRaw_clusters_getElem]
            have hne0 : 1 + n + (v - (1 + 2 * n)) ≠ 0 := by omega
            have hge : ¬ (1 + n + (v - (1 + 2 * n)) < 1 + n) := by omega
            simp only [hne0, hge, ↓reduceIte, List.mem_singleton, n]
            omega
          · dsimp only at hj; rw [gbstReduceRaw_clusters_getElem] at hj
            split_ifs at hj with h0 h1
            · simp only [List.mem_singleton] at hj; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
            · simp only [List.mem_singleton] at hj; apply Fin.ext; dsimp only; omega

/-- For `W = 2`, `gbstReduceRaw 2 φ` is a valid **metric** $2$-GBST instance (`main.tex:281`). -/
theorem isEncodedMetricTwoGBSTInstance_gbstReduceRaw (φ : CNF ℕ) :
    IsEncodedMetricTwoGBSTInstance (gbstReduceRaw 2 φ).1 (gbstReduceRaw 2 φ).2 := by
  have hbase := isEncodedTwoGBSTInstance_gbstReduceRaw 2 φ
  refine ⟨⟨hbase.dist_ok.length_row, hbase.dist_ok.dist_self, ⟨hbase.dist_ok.symm, ?_⟩⟩, hbase⟩
  intro i hi j hj l hl
  rw [length_gbstReduceRaw_fst] at hi hj hl
  rw [dist_gbstReduceRaw 2 φ hi hl, dist_gbstReduceRaw 2 φ hi hj, dist_gbstReduceRaw 2 φ hj hl]
  simp only [gbstEntry]
  by_cases hil : i = l
  · rw [ite_eq_left hil]; omega
  · rw [ite_eq_right hil]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_right hil]; omega
    · by_cases hjl : j = l
      · subst hjl; rw [ite_eq_left rfl, ite_eq_right hij]; omega
      · rw [ite_eq_right hij, ite_eq_right hjl]
        split_ifs <;> omega

/-- `gbstNoInstance 2` is a valid metric $2$-GBST instance. -/
theorem isEncodedMetricTwoGBSTInstance_gbstNoInstance :
    IsEncodedMetricTwoGBSTInstance (gbstNoInstance 2).1 (gbstNoInstance 2).2 := by
  refine ⟨⟨?_, ?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro row hrow
    simp only [gbstNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> rfl
  · intro i hi; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [gbstNoInstance, TSP.dist]
  · intro i hi j hj; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [gbstNoInstance, TSP.dist]
  · intro i hi j hj l hl; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hi hj hl
    interval_cases i <;> interval_cases j <;> interval_cases l <;> simp [gbstNoInstance, TSP.dist]
  · intro row hrow
    simp only [gbstNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> rfl
  · intro i hi; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [gbstNoInstance, TSP.dist]
  · intro i hi j hj; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [gbstNoInstance, TSP.dist]
  · intro C hC
    simp only [gbstNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp
  · intro C hC x hx
    simp only [gbstNoInstance, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp only [gbstNoInstance, List.mem_singleton, List.length_cons,
      List.length_nil] at hx ⊢ <;> omega
  · intro v hv; simp only [gbstNoInstance, List.length_cons, List.length_nil] at hv
    interval_cases v
    · refine ⟨⟨0, by decide⟩, by simp [gbstNoInstance], fun j hj => ?_⟩
      fin_cases j
      · rfl
      · simp [gbstNoInstance] at hj
    · refine ⟨⟨1, by decide⟩, by simp [gbstNoInstance], fun j hj => ?_⟩
      fin_cases j
      · simp [gbstNoInstance] at hj
      · rfl

/-- Every feasible solution on `gbstNoInstance W` (`W ≥ 2`) has bottleneck at least `W`. -/
theorem gbstNoInstance_not_bottleneck_lt {W : ℕ} (_hW : 2 ≤ W) {verts : List ℕ}
    {edges : List (ℕ × ℕ)}
    (hfeas : IsFeasibleEncodedGBST (gbstNoInstance W).1 (gbstNoInstance W).2 verts edges) :
    W ≤ graphBottleneckNat (gbstNoInstance W).1
      (edgeListGraph (gbstNoInstance W).1 verts edges) := by
  have hlen1 : (gbstNoInstance W).1.length = 2 := rfl
  have hlen2 : (gbstNoInstance W).2.length = 2 := rfl
  let v0 : Fin (gbstNoInstance W).1.length := ⟨0, by omega⟩
  let v1 : Fin (gbstNoInstance W).1.length := ⟨1, by omega⟩
  have h0_mem : v0 ∈ selectedVerts (gbstNoInstance W).1 verts := by
    obtain ⟨x, ⟨hxS, hxC⟩, _⟩ := hfeas.2 ⟨0, by omega⟩
    have hx0 : (x : ℕ) = 0 := by simpa [gbstNoInstance] using hxC
    exact (Fin.ext hx0 : x = v0) ▸ hxS
  have h1_mem : v1 ∈ selectedVerts (gbstNoInstance W).1 verts := by
    obtain ⟨x, ⟨hxS, hxC⟩, _⟩ := hfeas.2 ⟨1, by omega⟩
    have hx1 : (x : ℕ) = 1 := by simpa [gbstNoInstance] using hxC
    exact (Fin.ext hx1 : x = v1) ▸ hxS
  obtain ⟨p⟩ := hfeas.1.connected ⟨v0, h0_mem⟩ ⟨v1, h1_mem⟩
  generalize hs : (⟨v0, h0_mem⟩ : selectedVerts (gbstNoInstance W).1 verts) = s at p
  generalize ht : (⟨v1, h1_mem⟩ : selectedVerts (gbstNoInstance W).1 verts) = t at p
  cases p with
  | nil =>
    have h01 : (0 : ℕ) = 1 := congrArg (fun z : selectedVerts (gbstNoInstance W).1 verts =>
      (z.1 : ℕ)) (hs.trans ht.symm)
    omega
  | @cons _ b c hab _ =>
    have hle : TSP.finDist (gbstNoInstance W).1 s.1 b.1 ≤
        graphBottleneckNat (gbstNoInstance W).1
          (edgeListGraph (gbstNoInstance W).1 verts edges) :=
      graphBottleneckNat_le_iff.mp le_rfl s b hab
    have hne : s.1 ≠ b.1 := fun h => hab.1 (Subtype.ext h)
    have ha0 : s.1.1 = 0 := congrArg (fun z : selectedVerts (gbstNoInstance W).1 verts =>
      (z.1 : ℕ)) hs.symm
    have hb1 : b.1.1 = 1 := by
      have hblt : b.1.1 < 2 := b.1.2
      have hne' : s.1.1 ≠ b.1.1 := fun h => hne (Fin.ext h)
      omega
    have hdist : TSP.finDist (gbstNoInstance W).1 s.1 b.1 = W := by
      simp [TSP.finDist, TSP.dist, gbstNoInstance, ha0, hb1]
    omega

/-! ### Correctness of the reduction (`main.tex:283-286`) -/

/-- Truth assignment read from the selected vertex list `verts` of `gbstReduceRaw W φ`: variable
`x` is `true` iff its positive literal vertex `1 + φ.distinctVars.idxOf x` is selected. -/
@[expose] def gbstAssignment (φ : CNF ℕ) (verts : List ℕ) (x : ℕ) : Bool :=
  decide (1 + φ.distinctVars.idxOf x ∈ verts)

/-- Forward direction (`main.tex:283`): if `φ` is satisfiable, then `gbstReduceRaw W φ` admits a
feasible $2$-GBST solution of bottleneck at most `1`. -/
theorem exists_feasible_gbst_of_satisfiable (W : ℕ) {φ : CNF ℕ} (hsat : φ.Satisfiable) :
    ∃ verts edges,
      IsFeasibleEncodedGBST (gbstReduceRaw W φ).1 (gbstReduceRaw W φ).2 verts edges ∧
      graphBottleneckNat (gbstReduceRaw W φ).1
        (edgeListGraph (gbstReduceRaw W φ).1 verts edges) ≤ 1 := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  set vars := φ.distinctVars
  set n := vars.length
  set m := φ.length
  set N := 1 + 2 * n + m
  have hlen : (gbstReduceRaw W φ).1.length = N := length_gbstReduceRaw_fst W φ
  have hcl_len : (gbstReduceRaw W φ).2.length = 1 + n + m := length_gbstReduceRaw_snd W φ
  let litVert : ℕ → ℕ := fun i => if σ (vars.getD i 0) then 1 + i else 1 + n + i
  have hclause_lit : ∀ j : ℕ, j < m →
      ∃ i < n, (vars.getD i 0, σ (vars.getD i 0)) ∈ φ.getD j [] := by
    intro j hj
    have hc_mem : φ[j] ∈ φ := List.getElem_mem hj
    have hc_true : φ[j].eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ φ[j] hc_mem
    obtain ⟨l, hl_mem, hl_val⟩ := (Clause.eval_eq_true_iff σ φ[j]).mp hc_true
    have hv_vars : l.1 ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨l, ⟨φ[j], hc_mem, hl_mem⟩, rfl⟩
    have hv_dist : l.1 ∈ vars := CNF.mem_distinctVars.mpr hv_vars
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hv_dist
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hget, hl_val]
    exact hl_mem
  let clauseParent : ℕ → ℕ := fun j =>
    if h : j < m then litVert (hclause_lit j h).choose else 0
  let verts : List ℕ :=
    [0] ++ ((List.range n).map litVert) ++ ((List.range m).map fun j => 1 + 2 * n + j)
  let edges : List (ℕ × ℕ) :=
    ((List.range n).map fun i => (litVert i, 0)) ++
      ((List.range m).map fun j => (1 + 2 * n + j, clauseParent j))
  have hmem_verts : ∀ u : ℕ, u ∈ verts ↔
      u = 0 ∨ (∃ i < n, u = litVert i) ∨ (∃ j < m, u = 1 + 2 * n + j) := by
    intro u
    simp only [verts, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range]
    constructor
    · rintro ((rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
    · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨j, hj, rfl⟩
  have hlit_bounds : ∀ i < n, 1 ≤ litVert i ∧ litVert i < 1 + 2 * n := by
    intro i hi; dsimp only [litVert]; split_ifs <;> omega
  let S := selectedVerts (gbstReduceRaw W φ).1 verts
  have h0_S : (⟨0, by omega⟩ : Fin (gbstReduceRaw W φ).1.length) ∈ S := by
    simp [S, selectedVerts, hmem_verts]
  let par : S → S := fun x =>
    if hx0 : (x.1 : ℕ) = 0 then ⟨⟨0, by omega⟩, h0_S⟩
    else if hxl : (x.1 : ℕ) < 1 + 2 * n then ⟨⟨0, by omega⟩, h0_S⟩
    else
      have hj : (x.1 : ℕ) - (1 + 2 * n) < m := by have := x.1.2; omega
      have hcp_lt : clauseParent ((x.1 : ℕ) - (1 + 2 * n)) < (gbstReduceRaw W φ).1.length := by
        dsimp only [clauseParent]
        rw [dite_eq_left hj]
        have := hlit_bounds _ (hclause_lit _ hj).choose_spec.1
        omega
      have hcp_mem : (⟨clauseParent ((x.1 : ℕ) - (1 + 2 * n)), hcp_lt⟩ :
          Fin (gbstReduceRaw W φ).1.length) ∈ S := by
        simp only [S, selectedVerts, Finset.mem_filter, Finset.mem_univ, true_and, hmem_verts]
        right; left
        refine ⟨(hclause_lit _ hj).choose, (hclause_lit _ hj).choose_spec.1, ?_⟩
        simp [clauseParent, hj]
      ⟨⟨clauseParent ((x.1 : ℕ) - (1 + 2 * n)), hcp_lt⟩, hcp_mem⟩
  let rk : S → ℕ := fun x =>
    if (x.1 : ℕ) = 0 then 0 else if (x.1 : ℕ) < 1 + 2 * n then 1 else 2
  have hpar_tree : (SimpleGraph.parentGraph par).IsTree := by
    refine isTree_parentGraph_of_rank_lt ⟨⟨0, by omega⟩, h0_S⟩ par rk (by simp [par]) ?_
    intro x hx
    have hx0 : (x.1 : ℕ) ≠ 0 := fun h => hx (Subtype.ext (Fin.ext h))
    by_cases hxl : (x.1 : ℕ) < 1 + 2 * n
    · simp only [par, rk, hx0, hxl, ↓reduceDIte, ↓reduceIte]; omega
    · have hj : (x.1 : ℕ) - (1 + 2 * n) < m := by have := x.1.2; omega
      have hcp_b := hlit_bounds _ (hclause_lit _ hj).choose_spec.1
      have hcp_ne0 : clauseParent ((x.1 : ℕ) - (1 + 2 * n)) ≠ 0 := by
        simp only [clauseParent, hj, ↓reduceDIte]; omega
      have hcp_lt : clauseParent ((x.1 : ℕ) - (1 + 2 * n)) < 1 + 2 * n := by
        simp only [clauseParent, hj, ↓reduceDIte]; omega
      simp only [par, rk, hx0, hxl, ↓reduceDIte, ↓reduceIte, hcp_ne0, hcp_lt]
      omega
  have hmem_edges_iff : ∀ a b : S,
      (((a.1 : ℕ), (b.1 : ℕ)) ∈ edges) ↔ (a.1 : ℕ) ≠ 0 ∧ (b.1 : ℕ) = (par a).1.1 := by
    intro a b
    have ha_v : (a.1 : ℕ) ∈ verts := (Finset.mem_filter.mp a.2).2
    simp only [edges, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨i, hi, ha_eq, hb_eq⟩ | ⟨j, hj, ha_eq, hb_eq⟩)
      · have hlb := hlit_bounds i hi
        have ha0 : (a.1 : ℕ) ≠ 0 := by omega
        have hal : (a.1 : ℕ) < 1 + 2 * n := by omega
        refine ⟨ha0, ?_⟩
        simp only [par, ha0, hal, ↓reduceDIte]; exact hb_eq.symm
      · have ha0 : (a.1 : ℕ) ≠ 0 := by omega
        have hal : ¬ ((a.1 : ℕ) < 1 + 2 * n) := by omega
        refine ⟨ha0, ?_⟩
        simp only [par, ha0, hal, ↓reduceDIte]
        have hj_eq : (a.1 : ℕ) - (1 + 2 * n) = j := by omega
        rw [hj_eq, hb_eq]
    · rintro ⟨ha0, hbp⟩
      rcases (hmem_verts a.1.1).mp ha_v with h0 | ⟨i, hi, hai⟩ | ⟨j, hj, haj⟩
      · exact absurd h0 ha0
      · have hlb := hlit_bounds i hi
        have hal : (a.1 : ℕ) < 1 + 2 * n := by omega
        simp only [par, ha0, hal, ↓reduceDIte] at hbp
        exact Or.inl ⟨i, hi, hai.symm, hbp.symm⟩
      · have hal : ¬ ((a.1 : ℕ) < 1 + 2 * n) := by omega
        simp only [par, ha0, hal, ↓reduceDIte] at hbp
        have hj_eq : (a.1 : ℕ) - (1 + 2 * n) = j := by omega
        rw [hj_eq] at hbp
        exact Or.inr ⟨j, hj, haj.symm, hbp.symm⟩
  have hgraph_eq :
      edgeListGraph (gbstReduceRaw W φ).1 verts edges = SimpleGraph.parentGraph par := by
    ext x y
    simp only [edgeListGraph, SimpleGraph.parentGraph_adj, hmem_edges_iff]
    constructor
    · rintro ⟨hne, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact ⟨hne, Or.inl (Subtype.ext (Fin.ext h.symm))⟩
      · exact ⟨hne, Or.inr (Subtype.ext (Fin.ext h.symm))⟩
    · rintro ⟨hne, h | h⟩
      · have hx0 : (x.1 : ℕ) ≠ 0 := fun h0 => hne (by
          rw [← h]; apply Subtype.ext; apply Fin.ext; simp [par, h0])
        exact ⟨hne, Or.inl ⟨hx0, congrArg (fun z : S => (z.1 : ℕ)) h.symm⟩⟩
      · have hy0 : (y.1 : ℕ) ≠ 0 := fun h0 => hne (by
          rw [← h]; apply Subtype.ext; apply Fin.ext; simp [par, h0])
        exact ⟨hne, Or.inr ⟨hy0, congrArg (fun z : S => (z.1 : ℕ)) h.symm⟩⟩
  refine ⟨verts, edges, ⟨hgraph_eq ▸ hpar_tree, ?_⟩, ?_⟩
  · intro ⟨idx, hidx⟩
    by_cases h0 : idx = 0
    · subst h0
      refine ⟨⟨0, by omega⟩, ⟨h0_S, by rw [gbstReduceRaw_clusters_getElem]; simp⟩,
        fun y ⟨_, hyC⟩ => ?_⟩
      rw [gbstReduceRaw_clusters_getElem] at hyC
      simp only [↓reduceIte, List.mem_singleton] at hyC
      exact Fin.ext hyC
    · by_cases h1 : idx < 1 + n
      · set i := idx - 1
        have hi : i < n := by omega
        have hlb := hlit_bounds i hi
        have hcl_eq : (gbstReduceRaw W φ).2[(⟨idx, hidx⟩ : Fin _)] = [1 + i, 1 + n + i] := by
          rw [gbstReduceRaw_clusters_getElem, ite_eq_right h0, ite_eq_left h1]
        refine ⟨⟨litVert i, by omega⟩, ⟨?_, ?_⟩, fun y ⟨hyS, hyC⟩ => ?_⟩
        · simp only [selectedVerts, Finset.mem_filter, Finset.mem_univ, true_and, hmem_verts]
          exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
        · rw [hcl_eq]; dsimp only [litVert]; split_ifs <;> simp
        · rw [hcl_eq, List.mem_cons, List.mem_singleton] at hyC
          have hy_v : (y : ℕ) ∈ verts := (Finset.mem_filter.mp hyS).2
          rcases (hmem_verts y.1).mp hy_v with h0' | ⟨i', hi', hyi'⟩ | ⟨j, hj, hyj⟩
          · omega
          · apply Fin.ext
            dsimp only [litVert] at hyi' ⊢
            split_ifs at hyi' with hσ'
            · have hi_eq : i' = i := by omega
              subst hi_eq; rw [hyi', ite_eq_left hσ']
            · have hi_eq : i' = i := by omega
              subst hi_eq; rw [hyi', ite_eq_right hσ']
          · omega
      · set j := idx - (1 + n)
        have hj : j < m := by omega
        have hcl_eq : (gbstReduceRaw W φ).2[(⟨idx, hidx⟩ : Fin _)] = [1 + 2 * n + j] := by
          rw [gbstReduceRaw_clusters_getElem, ite_eq_right h0, ite_eq_right h1]
        refine ⟨⟨1 + 2 * n + j, by omega⟩, ⟨?_, ?_⟩, fun y ⟨_, hyC⟩ => ?_⟩
        · simp only [selectedVerts, Finset.mem_filter, Finset.mem_univ, true_and, hmem_verts]
          exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
        · rw [hcl_eq]; simp
        · rw [hcl_eq, List.mem_singleton] at hyC; exact Fin.ext hyC
  · rw [graphBottleneckNat_le_iff]
    intro x y hxy
    have hstep : ∀ a b : S, (a.1 : ℕ) ≠ (b.1 : ℕ) → ((a.1 : ℕ), (b.1 : ℕ)) ∈ edges →
        TSP.finDist (gbstReduceRaw W φ).1 a.1 b.1 ≤ 1 := by
      intro a b hne hab
      have ha_lt : (a.1 : ℕ) < N := hlen ▸ a.1.2
      have hb_lt : (b.1 : ℕ) < N := hlen ▸ b.1.2
      rw [TSP.finDist, dist_gbstReduceRaw W φ ha_lt hb_lt, gbstEntry, ite_eq_right hne]
      simp only [edges, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at hab
      rcases hab with ⟨i, hi, ha_eq, hb_eq⟩ | ⟨j, hj, ha_eq, hb_eq⟩
      · have hlb := hlit_bounds i hi
        have hdir : gbstUnitAdjDir φ b.1.1 a.1.1 = true := by
          simp only [gbstUnitAdjDir, ← hb_eq, decide_true, Bool.true_and, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq]
          left; left; dsimp only [n, vars] at hlb; exact ⟨by omega, by omega⟩
        simp [hdir]
      · set i := (hclause_lit j hj).choose
        have hi : i < n := (hclause_lit j hj).choose_spec.1
        have hmem_c : (vars.getD i 0, σ (vars.getD i 0)) ∈ φ.getD j [] :=
          (hclause_lit j hj).choose_spec.2
        have hb_lit : (b.1 : ℕ) = litVert i := by
          rw [← hb_eq]; simp [clauseParent, hj, i]
        have hdir : gbstUnitAdjDir φ b.1.1 a.1.1 = true := by
          simp only [gbstUnitAdjDir, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          have hn_eq : φ.distinctVars.length = n := rfl
          have hm_eq : φ.length = m := rfl
          cases hσi : σ (vars.getD i 0)
          · right
            have hbi : (b.1 : ℕ) = 1 + n + i := by
              dsimp only [litVert] at hb_lit; rw [hσi] at hb_lit; simpa using hb_lit
            have hsub1 : (b.1 : ℕ) - (1 + n) = i := by omega
            have hsub2 : (a.1 : ℕ) - (1 + 2 * n) = j := by omega
            refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
            change (vars.getD ((b.1 : ℕ) - (1 + n)) 0, false) ∈ φ.getD ((a.1 : ℕ) - (1 + 2 * n)) []
            rw [hsub1, hsub2, ← hσi]
            exact hmem_c
          · left; right
            have hbi : (b.1 : ℕ) = 1 + i := by
              dsimp only [litVert] at hb_lit; rw [hσi] at hb_lit; simpa using hb_lit
            have hsub1 : (b.1 : ℕ) - 1 = i := by omega
            have hsub2 : (a.1 : ℕ) - (1 + 2 * n) = j := by omega
            refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
            change (vars.getD ((b.1 : ℕ) - 1) 0, true) ∈ φ.getD ((a.1 : ℕ) - (1 + 2 * n)) []
            rw [hsub1, hsub2, ← hσi]
            exact hmem_c
        simp [hdir]
    rcases hxy with ⟨hne, h1 | h2⟩
    · exact hstep x y (fun h => hne (Subtype.ext (Fin.ext h))) h1
    · have h1 := hstep y x (fun h => hne (Subtype.ext (Fin.ext h.symm))) h2
      have hsymm :=
        (isEncodedTwoGBSTInstance_gbstReduceRaw W φ).dist_ok.symm x.1.1 x.1.2 y.1.1 y.1.2
      simpa [TSP.finDist, hsymm] using h1

/-- Reverse direction (`main.tex:285`): if `W ≥ 2` and `(verts, edges)` is a feasible $2$-GBST
solution for `gbstReduceRaw W φ` whose bottleneck is strictly less than `W`, then
`gbstAssignment φ verts` satisfies `φ`. -/
theorem eval_gbstAssignment_of_bottleneck_lt {W : ℕ} (_hW : 2 ≤ W) {φ : CNF ℕ}
    {verts : List ℕ} {edges : List (ℕ × ℕ)}
    (hfeas : IsFeasibleEncodedGBST (gbstReduceRaw W φ).1 (gbstReduceRaw W φ).2 verts edges)
    (hbn : graphBottleneckNat (gbstReduceRaw W φ).1
      (edgeListGraph (gbstReduceRaw W φ).1 verts edges) < W) :
    φ.eval (gbstAssignment φ verts) = true := by
  set vars := φ.distinctVars
  set n := vars.length
  set m := φ.length
  set N := 1 + 2 * n + m
  have hlen : (gbstReduceRaw W φ).1.length = N := length_gbstReduceRaw_fst W φ
  have hcl_len : (gbstReduceRaw W φ).2.length = 1 + n + m := length_gbstReduceRaw_snd W φ
  rw [CNF.eval_eq_true_iff]
  intro C hC
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
  let v0 : Fin (gbstReduceRaw W φ).1.length := ⟨0, by omega⟩
  let vpj : Fin (gbstReduceRaw W φ).1.length := ⟨1 + 2 * n + j, by omega⟩
  have h0_mem : v0 ∈ selectedVerts (gbstReduceRaw W φ).1 verts := by
    obtain ⟨x, ⟨hxS, hxC⟩, _⟩ := hfeas.2 ⟨0, by omega⟩
    rw [gbstReduceRaw_clusters_getElem] at hxC
    simp only [↓reduceIte, List.mem_singleton] at hxC
    exact (Fin.ext hxC : x = v0) ▸ hxS
  have hpj_mem : vpj ∈ selectedVerts (gbstReduceRaw W φ).1 verts := by
    let clIdx : Fin (gbstReduceRaw W φ).2.length := ⟨1 + n + j, by omega⟩
    obtain ⟨x, ⟨hxS, hxC⟩, _⟩ := hfeas.2 clIdx
    have hcl_eq : (gbstReduceRaw W φ).2[clIdx] = [1 + 2 * n + j] := by
      have hn_eq : φ.distinctVars.length = n := rfl
      rw [gbstReduceRaw_clusters_getElem, ite_eq_right (by dsimp only [clIdx]; omega),
        ite_eq_right (by dsimp only [clIdx]; omega)]
      congr 1; congr 1; dsimp only [clIdx]; omega
    rw [hcl_eq, List.mem_singleton] at hxC
    exact (Fin.ext hxC : x = vpj) ▸ hxS
  obtain ⟨p⟩ := hfeas.1.connected ⟨vpj, hpj_mem⟩ ⟨v0, h0_mem⟩
  generalize hs : (⟨vpj, hpj_mem⟩ : selectedVerts (gbstReduceRaw W φ).1 verts) = s at p
  generalize ht : (⟨v0, h0_mem⟩ : selectedVerts (gbstReduceRaw W φ).1 verts) = t at p
  cases p with
  | nil =>
    have hEq : (1 + 2 * n + j : ℕ) = 0 := congrArg
      (fun z : selectedVerts (gbstReduceRaw W φ).1 verts => (z.1 : ℕ)) (hs.trans ht.symm)
    omega
  | @cons _ b c hab _ =>
    have hn_eq : φ.distinctVars.length = n := rfl
    have hm_eq : φ.length = m := rfl
    have ha_eq : (s.1 : ℕ) = 1 + 2 * n + j := congrArg
      (fun z : selectedVerts (gbstReduceRaw W φ).1 verts => (z.1 : ℕ)) hs.symm
    have hab_ne : (s.1 : ℕ) ≠ (b.1 : ℕ) := fun h => hab.1 (Subtype.ext (Fin.ext h))
    have hdist_lt : TSP.finDist (gbstReduceRaw W φ).1 s.1 b.1 < W :=
      lt_of_le_of_lt (graphBottleneckNat_le_iff.mp le_rfl s b hab) hbn
    have ha_lt : (s.1 : ℕ) < N := hlen ▸ s.1.2
    have hb_lt : (b.1 : ℕ) < N := hlen ▸ b.1.2
    rw [TSP.finDist, dist_gbstReduceRaw W φ ha_lt hb_lt, gbstEntry, ite_eq_right hab_ne] at hdist_lt
    have hadj_or : (gbstUnitAdjDir φ s.1.1 b.1.1 || gbstUnitAdjDir φ b.1.1 s.1.1) = true := by
      by_contra hfalse
      have hf : (gbstUnitAdjDir φ s.1.1 b.1.1 || gbstUnitAdjDir φ b.1.1 s.1.1) = false :=
        Bool.eq_false_iff.mpr hfalse
      rw [hf] at hdist_lt
      simp at hdist_lt
    have hdir_a : gbstUnitAdjDir φ s.1.1 b.1.1 = false := by
      simp only [gbstUnitAdjDir, ha_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · left; left; omega
      · left; left; left; right; omega
      · left; left; left; right; omega
    rw [hdir_a, Bool.false_or] at hadj_or
    simp only [gbstUnitAdjDir, ha_eq, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hadj_or
    have hb_in_verts : (b.1 : ℕ) ∈ verts := (Finset.mem_filter.mp b.2).2
    rw [Clause.eval_eq_true_iff]
    rcases hadj_or with (⟨⟨_, _⟩, hlt⟩ | ⟨⟨⟨⟨hb1, hb2⟩, _⟩, _⟩, hmem_l⟩) |
        ⟨⟨⟨⟨hb1, hb2⟩, _⟩, _⟩, hmem_l⟩
    · omega
    · set i := (b.1 : ℕ) - 1
      have hi : i < n := by omega
      have hsub : (1 + 2 * n + j) - (1 + 2 * n) = j := by omega
      change (vars.getD i 0, true) ∈ φ.getD ((1 + 2 * n + j) - (1 + 2 * n)) [] at hmem_l
      rw [hsub, List.getD_eq_getElem _ _ hj] at hmem_l
      refine ⟨(vars.getD i 0, true), hmem_l, ?_⟩
      simp only [gbstAssignment, decide_eq_true_eq]
      have hidx_eq : vars.idxOf (vars.getD i 0) = i := by
        rw [List.getD_eq_getElem _ _ hi]
        exact (CNF.nodup_distinctVars φ).idxOf_getElem i hi
      rw [hidx_eq]
      have : 1 + i = (b.1 : ℕ) := by omega
      rw [this]
      exact hb_in_verts
    · set i := (b.1 : ℕ) - (1 + n)
      have hi : i < n := by omega
      have hsub : (1 + 2 * n + j) - (1 + 2 * n) = j := by omega
      change (vars.getD i 0, false) ∈ φ.getD ((1 + 2 * n + j) - (1 + 2 * n)) [] at hmem_l
      rw [hsub, List.getD_eq_getElem _ _ hj] at hmem_l
      refine ⟨(vars.getD i 0, false), hmem_l, ?_⟩
      simp only [gbstAssignment, decide_eq_false_iff_not]
      have hidx_eq : vars.idxOf (vars.getD i 0) = i := by
        rw [List.getD_eq_getElem _ _ hi]
        exact (CNF.nodup_distinctVars φ).idxOf_getElem i hi
      rw [hidx_eq]
      intro hpos_mem
      let clIdx : Fin (gbstReduceRaw W φ).2.length := ⟨1 + i, by omega⟩
      obtain ⟨u, _, huniq⟩ := hfeas.2 clIdx
      have hcl_eq : (gbstReduceRaw W φ).2[clIdx] = [1 + i, 1 + n + i] := by
        rw [gbstReduceRaw_clusters_getElem, ite_eq_right (by dsimp only [clIdx]; omega),
          ite_eq_left (by dsimp only [clIdx]; omega)]
        simp [clIdx, n, vars]
      have hu1 : (⟨1 + i, by omega⟩ : Fin (gbstReduceRaw W φ).1.length) = u :=
        huniq ⟨1 + i, by omega⟩ ⟨by simp [selectedVerts, hpos_mem], by rw [hcl_eq]; simp⟩
      have hu2 : b.1 = u :=
        huniq b.1 ⟨b.2, by rw [hcl_eq, List.mem_cons, List.mem_singleton]; right; omega⟩
      have hEq : (1 + i : ℕ) = (b.1 : ℕ) := congrArg Fin.val (hu1.trans hu2.symm)
      omega

/-- Exact YES-instance equivalence for `gbstReduceThreeSAT W φ` (`W ≥ 2`). -/
theorem mem_ThreeSAT_iff_gbstReduceThreeSAT {W : ℕ} (hW : 2 ≤ W) (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔
      ∃ verts edges,
        IsFeasibleEncodedGBST (gbstReduceThreeSAT W φ).1 (gbstReduceThreeSAT W φ).2 verts edges ∧
        graphBottleneckNat (gbstReduceThreeSAT W φ).1
          (edgeListGraph (gbstReduceThreeSAT W φ).1 verts edges) ≤ 1 := by
  by_cases hw : (φ.all fun c => decide (c.length ≤ 3)) = true
  · have hEq : gbstReduceThreeSAT W φ = gbstReduceRaw W φ := by
      simp [gbstReduceThreeSAT, hw]
    rw [hEq]
    simp only [ThreeSAT, Set.mem_ofPred_eq]
    have hwidth : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hw
    constructor
    · rintro ⟨_, hsat⟩
      exact exists_feasible_gbst_of_satisfiable W hsat
    · rintro ⟨verts, edges, hfeas, hbn⟩
      exact ⟨hwidth, ⟨gbstAssignment φ verts,
        eval_gbstAssignment_of_bottleneck_lt hW hfeas (by omega)⟩⟩
  · have hEq : gbstReduceThreeSAT W φ = gbstNoInstance W := by
      simp [gbstReduceThreeSAT, hw]
    rw [hEq]
    simp only [ThreeSAT, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwidth, _⟩
      exact absurd (List.all_eq_true.mpr fun c hc => decide_eq_true (hwidth c hc)) hw
    · rintro ⟨verts, edges, hfeas, hbn⟩
      have hge := gbstNoInstance_not_bottleneck_lt hW hfeas
      omega

/-! ### Polynomial-time computability of the reduction and decider -/

private theorem computableInPolyTime_gbstUnitAdjDir :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => gbstUnitAdjDir p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
  let encIn := encPair (encPair encCNF encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1) encIn encCNF :=
    (fst encCNF encUnary).comp (fst _ _)
  have hφL : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1)
      encIn (encList (encList (encPair encNat encBool))) := hφ
  have hu : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd encCNF encUnary).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    snd _ _
  have hvars : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.distinctVars)
      encIn (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hφ
  have hn : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.distinctVars.length)
      encIn encUnary :=
    (length encNat).comp hvars
  have hm : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.length) encIn encUnary :=
    (length (encList (encPair encNat encBool))).comp hφL
  have h1n : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 1 + p.1.1.distinctVars.length)
      encIn encUnary :=
    unary_add.comp ((const 1).prod hn)
  have h2n : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 2 * p.1.1.distinctVars.length)
      encIn encUnary :=
    unary_mul.comp ((const 2).prod hn)
  have h12n : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => 1 + 2 * p.1.1.distinctVars.length)
      encIn encUnary :=
    unary_add.comp ((const 1).prod h2n)
  have hN : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => 1 + 2 * p.1.1.distinctVars.length + p.1.1.length)
      encIn encUnary :=
    unary_add.comp (h12n.prod hm)
  have hclause : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1.getD (p.2 - (1 + 2 * p.1.1.distinctVars.length)) [])
      encIn (encList (encPair encNat encBool)) :=
    listGetDWithInput hφL (unary_sub.comp (hv.prod h12n)) []
  have hlit_pos : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => (p.1.1.distinctVars.getD (p.1.2 - 1) 0, true))
      encIn (encPair encNat encBool) :=
    (listGetDWithInput hvars (unary_sub.comp (hu.prod (const 1))) 0).prod (const true)
  have hlit_neg : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        (p.1.1.distinctVars.getD (p.1.2 - (1 + p.1.1.distinctVars.length)) 0, false))
      encIn (encPair encNat encBool) :=
    (listGetDWithInput hvars (unary_sub.comp (hu.prod h1n)) 0).prod (const false)
  have hb1 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        decide (p.1.2 = 0) && decide (1 ≤ p.2) &&
          decide (p.2 < 1 + 2 * p.1.1.distinctVars.length)) encIn encBool :=
    bool_and' (bool_and' (decide_eq' hu (const 0)) (unary_le' (const 1) hv)) (unary_lt' hv h12n)
  have hb2 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        decide (1 ≤ p.1.2) && decide (p.1.2 < 1 + p.1.1.distinctVars.length) &&
        decide (1 + 2 * p.1.1.distinctVars.length ≤ p.2) &&
        decide (p.2 < 1 + 2 * p.1.1.distinctVars.length + p.1.1.length) &&
        decide ((p.1.1.distinctVars.getD (p.1.2 - 1) 0, true) ∈
          p.1.1.getD (p.2 - (1 + 2 * p.1.1.distinctVars.length)) [])) encIn encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (unary_le' (const 1) hu) (unary_lt' hu h1n))
      (unary_le' h12n hv)) (unary_lt' hv hN)) (decide_mem hclause hlit_pos)
  have hb3 : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ =>
        decide (1 + p.1.1.distinctVars.length ≤ p.1.2) &&
        decide (p.1.2 < 1 + 2 * p.1.1.distinctVars.length) &&
        decide (1 + 2 * p.1.1.distinctVars.length ≤ p.2) &&
        decide (p.2 < 1 + 2 * p.1.1.distinctVars.length + p.1.1.length) &&
        decide ((p.1.1.distinctVars.getD (p.1.2 - (1 + p.1.1.distinctVars.length)) 0, false) ∈
          p.1.1.getD (p.2 - (1 + 2 * p.1.1.distinctVars.length)) [])) encIn encBool :=
    bool_and' (bool_and' (bool_and' (bool_and' (unary_le' h1n hu) (unary_lt' hu h12n))
      (unary_le' h12n hv)) (unary_lt' hv hN)) (decide_mem hclause hlit_neg)
  exact bool_or.comp ((bool_or.comp (hb1.prod hb2)).prod hb3)

/-- The raw reduction `gbstReduceRaw W` is computable in polynomial time for any fixed `W : ℕ`. -/
theorem computableInPolyTime_gbstReduceRaw (W : ℕ) :
    ComputableInPolyTime (gbstReduceRaw W) encCNF encGBSTInstance := by
  have hφL : ComputableInPolyTime (fun φ : CNF ℕ => φ)
      encCNF (encList (encList (encPair encNat encBool))) := id'
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    (length encNat).comp SAT.computableInPolyTime_distinctVars
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    (length (encList (encPair encNat encBool))).comp hφL
  have h12n : ComputableInPolyTime (fun φ : CNF ℕ => 1 + 2 * φ.distinctVars.length)
      encCNF encUnary :=
    unary_add.comp ((const 1).prod (unary_mul.comp ((const 2).prod hn)))
  have hN : ComputableInPolyTime
      (fun φ : CNF ℕ => 1 + 2 * φ.distinctVars.length + φ.length) encCNF encUnary :=
    unary_add.comp (h12n.prod hm)
  have hrangeN : ComputableInPolyTime
      (fun φ : CNF ℕ => List.range (1 + 2 * φ.distinctVars.length + φ.length))
      encCNF (encList encUnary) :=
    range.comp hN
  have hdir1 := computableInPolyTime_gbstUnitAdjDir
  have hswap : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => ((p.1.1, p.2), p.1.2))
      (encPair (encPair encCNF encUnary) encUnary)
      (encPair (encPair encCNF encUnary) encUnary) :=
    (((fst encCNF encUnary).comp (fst _ _)).prod (snd _ _)).prod
      ((snd encCNF encUnary).comp (fst _ _))
  have hdir2 := hdir1.comp hswap
  have hentry : ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ => gbstEntry W p.1.1 p.1.2 p.2)
      (encPair (encPair encCNF encUnary) encUnary) encNat := by
    unfold gbstEntry
    exact ite_decide (decide_eq' ((snd encCNF encUnary).comp (fst _ _)) (snd _ _)) (const 0)
      ((bool_or.comp (hdir1.prod hdir2)).ite (const 1) (const W))
  have hrow : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        (List.range (1 + 2 * p.1.distinctVars.length + p.1.length)).map
          fun v => gbstEntry W p.1 p.2 v)
      (encPair encCNF encUnary) (encList encNat) :=
    mapWithInput (hrangeN.comp (fst _ _)) hentry
  have hD : ComputableInPolyTime (fun φ : CNF ℕ => (gbstReduceRaw W φ).1)
      encCNF KCenter.encDistMatrix :=
    mapWithInput hrangeN hrow
  have hcl_var : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range φ.distinctVars.length).map fun i => [1 + i, 1 + φ.distinctVars.length + i])
      encCNF (encList (encList encNat)) := by
    have hitem : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => [1 + p.2, 1 + p.1.distinctVars.length + p.2])
        (encPair encCNF encUnary) (encList encNat) := by
      have ha : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 1 + p.2)
          (encPair encCNF encUnary) encNat :=
        unary_to_binary.comp (unary_add.comp ((const 1).prod (snd _ _)))
      have hb : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 1 + p.1.distinctVars.length + p.2)
          (encPair encCNF encUnary) encNat :=
        unary_to_binary.comp (unary_add.comp
          ((unary_add.comp ((const 1).prod (hn.comp (fst _ _)))).prod (snd _ _)))
      exact cons' ha (cons' hb (const []))
    exact mapWithInput (range.comp hn) hitem
  have hcl_cl : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range φ.length).map fun j => [1 + 2 * φ.distinctVars.length + j])
      encCNF (encList (encList encNat)) := by
    have hitem : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => [1 + 2 * p.1.distinctVars.length + p.2])
        (encPair encCNF encUnary) (encList encNat) := by
      have ha : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 1 + 2 * p.1.distinctVars.length + p.2)
          (encPair encCNF encUnary) encNat :=
        unary_to_binary.comp (unary_add.comp ((h12n.comp (fst _ _)).prod (snd _ _)))
      exact cons' ha (const [])
    exact mapWithInput (range.comp hm) hitem
  have hcl : ComputableInPolyTime (fun φ : CNF ℕ => (gbstReduceRaw W φ).2)
      encCNF (encList (encList encNat)) :=
    cons' (const [0]) (listAppend' hcl_var hcl_cl)
  exact hD.prod hcl

/-- The guarded reduction `gbstReduceThreeSAT W` is computable in polynomial time. -/
theorem computableInPolyTime_gbstReduceThreeSAT (W : ℕ) :
    ComputableInPolyTime (gbstReduceThreeSAT W) encCNF encGBSTInstance := by
  have hφL : ComputableInPolyTime (fun φ : CNF ℕ => φ)
      encCNF (encList (encList (encPair encNat encBool))) := id'
  have hguard : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3)) encCNF encBool :=
    allWithInput hφL
      (unary_le' ((length (encPair encNat encBool)).comp (snd _ _)) (const 3))
  unfold gbstReduceThreeSAT
  exact hguard.ite (computableInPolyTime_gbstReduceRaw W) (const (gbstNoInstance W))

/-- **Decision NP-hardness of metric $2$-GBST**: deciding whether a metric $2$-GBST instance admits
a feasible tree of bottleneck at most `1` is `NP`-hard. -/
theorem metricTwoGBSTDecision_npHard : NPHard encGBSTInstance MetricTwoGBSTDecision := by
  refine ThreeSAT_npHard.trans ⟨gbstReduceThreeSAT 2, computableInPolyTime_gbstReduceThreeSAT 2,
    fun φ => ?_⟩
  simp only [MetricTwoGBSTDecision, Set.mem_ofPred_eq]
  have hvalid : IsEncodedMetricTwoGBSTInstance
      (gbstReduceThreeSAT 2 φ).1 (gbstReduceThreeSAT 2 φ).2 := by
    unfold gbstReduceThreeSAT
    split_ifs
    · exact isEncodedMetricTwoGBSTInstance_gbstReduceRaw φ
    · exact isEncodedMetricTwoGBSTInstance_gbstNoInstance
  exact (mem_ThreeSAT_iff_gbstReduceThreeSAT (by omega : 2 ≤ 2) φ).trans
    ⟨fun h => ⟨hvalid, h⟩, fun h => h.2⟩

/-- Decider for `ThreeSAT` built from a $2$-GBST algorithm `A` using off-edge weight `W`: verify
clause width `≤ 3` and evaluate `φ` on the assignment read from `A (gbstReduceRaw W φ)`. -/
@[expose] def decideThreeSATFromGBST (W : ℕ)
    (A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ)) (φ : CNF ℕ) : Bool :=
  (φ.all fun c => decide (c.length ≤ 3)) && φ.eval (gbstAssignment φ (A (gbstReduceRaw W φ)).1)

theorem computableInPolyTime_decideThreeSATFromGBST (W : ℕ)
    {A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ)}
    (hA : ComputableInPolyTime A encGBSTInstance encGBSTOutput) :
    ComputableInPolyTime (decideThreeSATFromGBST W A) encCNF encBool := by
  have hφL : ComputableInPolyTime (fun φ : CNF ℕ => φ)
      encCNF (encList (encList (encPair encNat encBool))) := id'
  have hguard : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3)) encCNF encBool :=
    allWithInput hφL
      (unary_le' ((length (encPair encNat encBool)).comp (snd _ _)) (const 3))
  have hverts : ComputableInPolyTime (fun φ : CNF ℕ => (A (gbstReduceRaw W φ)).1)
      encCNF (encList encNat) :=
    (fst (encList encNat) (encList (encPair encNat encNat))).comp
      (hA.comp (computableInPolyTime_gbstReduceRaw W))
  have hassign : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => gbstAssignment p.1 (A (gbstReduceRaw W p.1)).1 p.2)
      (encPair encCNF encNat) encBool := by
    unfold gbstAssignment
    have hidx : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 1 + p.1.distinctVars.idxOf p.2)
        (encPair encCNF encNat) encNat :=
      unary_to_binary.comp (unary_add.comp ((const 1).prod
        (idxOfWithInput (SAT.computableInPolyTime_distinctVars.comp (fst _ _)) (snd _ _))))
    exact decide_mem (hverts.comp (fst _ _)) hidx
  have heval : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.eval (gbstAssignment φ (A (gbstReduceRaw W φ)).1))
      encCNF encBool :=
    CNF.computableInPolyTime_eval id' hassign
  unfold decideThreeSATFromGBST
  exact bool_and' hguard heval

/-! ### Theorem 4 and Corollary 1 -/

/-- **Theorem 4 (`\label{2GBST-hardness}`, `main.tex:264-287`)**: Unless `P = NP`, there is no
polynomial-time algorithm that approximates the metric $2$-GBST problem by a factor `ρ < 2`. -/
theorem P_eq_NP_of_metric_twoGBST_approx
    {A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ)} {ρ : ℝ} (hρ : ρ < 2)
    (hA : ComputableInPolyTime A encGBSTInstance encGBSTOutput)
    (hfeas : ∀ D clusters, IsEncodedMetricTwoGBSTInstance D clusters →
      IsFeasibleEncodedGBST D clusters (A (D, clusters)).1 (A (D, clusters)).2)
    (happrox : ∀ D clusters, IsEncodedMetricTwoGBSTInstance D clusters →
      ∀ verts edges, IsFeasibleEncodedGBST D clusters verts edges →
        (graphBottleneckNat D
            (edgeListGraph D (A (D, clusters)).1 (A (D, clusters)).2) : ℝ) ≤
          ρ * (graphBottleneckNat D (edgeListGraph D verts edges) : ℝ))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  refine ThreeSAT_npComplete.P_eq_NP_of_mem_P
    ⟨decideThreeSATFromGBST 2 A, computableInPolyTime_decideThreeSATFromGBST 2 hA, fun φ => ?_⟩ enc
  simp only [decideThreeSATFromGBST, ThreeSAT, Set.mem_ofPred_eq, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hwidth, hsat⟩
    refine ⟨hwidth, ?_⟩
    obtain ⟨v0, e0, hf0, hbn0⟩ := exists_feasible_gbst_of_satisfiable 2 hsat
    have hinst := isEncodedMetricTwoGBSTInstance_gbstReduceRaw φ
    have hA_feas := hfeas _ _ hinst
    have hA_bn_r := happrox _ _ hinst v0 e0 hf0
    have hbn0_r : (graphBottleneckNat (gbstReduceRaw 2 φ).1
        (edgeListGraph (gbstReduceRaw 2 φ).1 v0 e0) : ℝ) ≤ 1 := by exact_mod_cast hbn0
    have hlt2 : (graphBottleneckNat (gbstReduceRaw 2 φ).1
        (edgeListGraph (gbstReduceRaw 2 φ).1 (A (gbstReduceRaw 2 φ)).1
          (A (gbstReduceRaw 2 φ)).2) : ℝ) < 2 := by
      by_cases hρ0 : ρ ≤ 0
      · have hle0 : ρ * (graphBottleneckNat (gbstReduceRaw 2 φ).1
            (edgeListGraph (gbstReduceRaw 2 φ).1 v0 e0) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hρ0 (Nat.cast_nonneg _)
        linarith
      · push Not at hρ0
        have hmul : ρ * (graphBottleneckNat (gbstReduceRaw 2 φ).1
            (edgeListGraph (gbstReduceRaw 2 φ).1 v0 e0) : ℝ) ≤ ρ * 1 :=
          mul_le_mul_of_nonneg_left hbn0_r hρ0.le
        linarith
    have hlt2_nat : graphBottleneckNat (gbstReduceRaw 2 φ).1
        (edgeListGraph (gbstReduceRaw 2 φ).1 (A (gbstReduceRaw 2 φ)).1
          (A (gbstReduceRaw 2 φ)).2) < 2 := by exact_mod_cast hlt2
    exact eval_gbstAssignment_of_bottleneck_lt (by omega) hA_feas hlt2_nat
  · rintro ⟨hwidth, heval⟩
    exact ⟨hwidth, ⟨gbstAssignment φ (A (gbstReduceRaw 2 φ)).1, heval⟩⟩

/-- **Corollary 1 (`\label{2GBST-hardness-cor}`, `main.tex:289-294`)**: Unless `P = NP`, there is no
polynomial-time algorithm that approximates the non-metric $2$-GBST problem within any constant
factor `c : ℝ`. -/
theorem P_eq_NP_of_nonmetric_twoGBST_approx
    {A : List (List ℕ) × List (List ℕ) → List ℕ × List (ℕ × ℕ)} {c : ℝ}
    (hA : ComputableInPolyTime A encGBSTInstance encGBSTOutput)
    (hfeas : ∀ D clusters, IsEncodedTwoGBSTInstance D clusters →
      IsFeasibleEncodedGBST D clusters (A (D, clusters)).1 (A (D, clusters)).2)
    (happrox : ∀ D clusters, IsEncodedTwoGBSTInstance D clusters →
      ∀ verts edges, IsFeasibleEncodedGBST D clusters verts edges →
        (graphBottleneckNat D
            (edgeListGraph D (A (D, clusters)).1 (A (D, clusters)).2) : ℝ) ≤
          c * (graphBottleneckNat D (edgeListGraph D verts edges) : ℝ))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  set W : ℕ := max 2 (Nat.ceil c + 1)
  have hW_ge2 : 2 ≤ W := le_max_left _ _
  have hc_lt_W : c < (W : ℝ) := by
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : (Nat.ceil c + 1 : ℕ) ≤ W := le_max_right _ _
    have h2r : ((Nat.ceil c : ℝ) + 1) ≤ (W : ℝ) := by exact_mod_cast h2
    linarith
  refine ThreeSAT_npComplete.P_eq_NP_of_mem_P
    ⟨decideThreeSATFromGBST W A, computableInPolyTime_decideThreeSATFromGBST W hA, fun φ => ?_⟩ enc
  simp only [decideThreeSATFromGBST, ThreeSAT, Set.mem_ofPred_eq, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hwidth, hsat⟩
    refine ⟨hwidth, ?_⟩
    obtain ⟨v0, e0, hf0, hbn0⟩ := exists_feasible_gbst_of_satisfiable W hsat
    have hinst := isEncodedTwoGBSTInstance_gbstReduceRaw W φ
    have hA_feas := hfeas _ _ hinst
    have hA_bn_r := happrox _ _ hinst v0 e0 hf0
    have hbn0_r : (graphBottleneckNat (gbstReduceRaw W φ).1
        (edgeListGraph (gbstReduceRaw W φ).1 v0 e0) : ℝ) ≤ 1 := by exact_mod_cast hbn0
    have hltW : (graphBottleneckNat (gbstReduceRaw W φ).1
        (edgeListGraph (gbstReduceRaw W φ).1 (A (gbstReduceRaw W φ)).1
          (A (gbstReduceRaw W φ)).2) : ℝ) < (W : ℝ) := by
      by_cases hc0 : c ≤ 0
      · have hle0 : c * (graphBottleneckNat (gbstReduceRaw W φ).1
            (edgeListGraph (gbstReduceRaw W φ).1 v0 e0) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc0 (Nat.cast_nonneg _)
        have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
        linarith
      · push Not at hc0
        have hmul : c * (graphBottleneckNat (gbstReduceRaw W φ).1
            (edgeListGraph (gbstReduceRaw W φ).1 v0 e0) : ℝ) ≤ c * 1 :=
          mul_le_mul_of_nonneg_left hbn0_r hc0.le
        linarith
    have hltW_nat : graphBottleneckNat (gbstReduceRaw W φ).1
        (edgeListGraph (gbstReduceRaw W φ).1 (A (gbstReduceRaw W φ)).1
          (A (gbstReduceRaw W φ)).2) < W := by exact_mod_cast hltW
    exact eval_gbstAssignment_of_bottleneck_lt hW_ge2 hA_feas hltW_nat
  · rintro ⟨hwidth, heval⟩
    exact ⟨hwidth, ⟨gbstAssignment φ (A (gbstReduceRaw W φ)).1, heval⟩⟩

end Papers.arxiv_2111_05780
