module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.BasisSplitting
public import TauCeti.Combinatorics.Graph.Incidence.Basic

import Papers.arxiv_2111_02471.ChineseRemainder

/-!
# Complete Collapse Stage Graphs, Star-LCM Weights, and Stage Kernels

Formalizes star-LCM incident edge weights (`stLcm`), complete collapse stage graphs and edge
weights (`collapseStageGraph`, `collapseStageWeight`), stage kernels (`collapseStageKer`), and
canonical star-LCM stage kernel generators (`collapseStageGen`) (Section 4 of Lauren L. Rose and
Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`,
`journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.stLcm`, `Papers.arxiv_2111_02471.stLcm_eq`,
  `Papers.arxiv_2111_02471.stLcm_of_not_finite`,
  `Papers.arxiv_2111_02471.stLcm_eq_of_finite`, `Papers.arxiv_2111_02471.stLcm_pos`,
  `Papers.arxiv_2111_02471.dvd_stLcm_of_inc`, `Papers.arxiv_2111_02471.stLcm_dvd_iff`,
  `Papers.arxiv_2111_02471.stLcm_congr_weights`,
  `Papers.arxiv_2111_02471.stLcm_eq_one_of_incidenceSet_empty`: least common multiple of
  incident edge weights at a vertex.
* `Papers.arxiv_2111_02471.collapseStageGraph`,
  `Papers.arxiv_2111_02471.collapseStageGraph_def`,
  `Papers.arxiv_2111_02471.collapseStageWeight`,
  `Papers.arxiv_2111_02471.collapseStageWeight_def`,
  `Papers.arxiv_2111_02471.collapseStageGraph_simple`,
  `Papers.arxiv_2111_02471.collapseStageGraph_finite_vertexSet`,
  `Papers.arxiv_2111_02471.collapseStageGraph_finite_edgeSet`,
  `Papers.arxiv_2111_02471.collapseStage_isPosWeight`,
  `Papers.arxiv_2111_02471.vertexSet_collapseStageGraph`,
  `Papers.arxiv_2111_02471.mem_vertexSet_collapseStageGraph_iff`,
  `Papers.arxiv_2111_02471.collapseStageGraph_zero_edgeSet_empty`,
  `Papers.arxiv_2111_02471.collapseStageGraph_zero_stLcm_eq_one`: stage graphs and edge weights
  of a complete collapse sequence.
* `Papers.arxiv_2111_02471.collapseStageKer`,
  `Papers.arxiv_2111_02471.collapseStageKer_def`,
  `Papers.arxiv_2111_02471.mem_collapseStageKer_iff`,
  `Papers.arxiv_2111_02471.collapseStageKer_zero`,
  `Papers.arxiv_2111_02471.eq_zero_of_mem_collapseStageKer_ne`,
  `Papers.arxiv_2111_02471.collapseStageKer_eq_ker_collapseVertexRestrict`: stage kernel
  submodules and their characterization via single-vertex collapse restriction.
* `Papers.arxiv_2111_02471.collapseStageGen`,
  `Papers.arxiv_2111_02471.collapseStageGen_apply_self`,
  `Papers.arxiv_2111_02471.collapseStageGen_apply_ne`,
  `Papers.arxiv_2111_02471.collapseStageGen_zero_apply`,
  `Papers.arxiv_2111_02471.collapseStageGen_ne_zero`: canonical star-LCM kernel generators.

## Source correspondence

Anchored strictly to `journal.tex` (Section 4, lines 525–545):

* Definition 4.2 (lines 525–529): `collapseStageGraph`, `collapseStageWeight`.
* Theorem `\label{thm:completecollapse}` (setup and item 3, lines 531–545): `stLcm`,
  `collapseStageKer`, `collapseStageGen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section StageCollapse

variable {α β : Type*}

/-- Least common multiple of the weights of all edges incident with vertex `v` in `G` (returning
`1` when infinitely many edges are incident with `v`, or when `v` has degree `0`). -/
noncomputable def stLcm (G : Graph α β) (A : β → ℕ) (v : α) : ℕ := by
  classical
  exact if h : (G.incidenceSet v).Finite then h.toFinset.lcm A else 1

/-- Evaluation of `stLcm` given an explicit finiteness witness for `G.incidenceSet v`. -/
theorem stLcm_eq (G : Graph α β) (A : β → ℕ) (v : α) (h : (G.incidenceSet v).Finite) :
    stLcm G A v = h.toFinset.lcm A := by
  classical
  change (if h' : (G.incidenceSet v).Finite then h'.toFinset.lcm A else 1) = _
  simp [h]

/-- Evaluation of `stLcm` when `G.incidenceSet v` is infinite. -/
theorem stLcm_of_not_finite (G : Graph α β) (A : β → ℕ) (v : α)
    (h : ¬ (G.incidenceSet v).Finite) :
    stLcm G A v = 1 := by
  classical
  change (if h' : (G.incidenceSet v).Finite then h'.toFinset.lcm A else 1) = 1
  simp [h]

/-- Evaluation of `stLcm` when `E(G)` is finite. -/
theorem stLcm_eq_of_finite (G : Graph α β) [Finite E(G)] (A : β → ℕ) (v : α) :
    stLcm G A v = (G.finite_incidenceSet v).toFinset.lcm A :=
  stLcm_eq G A v (G.finite_incidenceSet v)

/-- Under positive edge weights, `stLcm G A v` is strictly positive for every `v`. -/
theorem stLcm_pos {G : Graph α β} {A : β → ℕ} (hA : IsPosWeight G A) (v : α) :
    0 < stLcm G A v := by
  by_cases hfin : (G.incidenceSet v).Finite
  · rw [stLcm_eq G A v hfin]
    exact finsetLcm_pos fun e he ↦
      hA.pos (G.incidenceSet_subset_edgeSet v (hfin.mem_toFinset.mp he))
  · rw [stLcm_of_not_finite G A v hfin]
    exact Nat.one_pos

/-- Every edge `e` incident with `v` has weight dividing `stLcm G A v` when `E(G)` is finite. -/
theorem dvd_stLcm_of_inc {G : Graph α β} [Finite E(G)] (A : β → ℕ) {v : α} {e : β}
    (he : G.Inc e v) :
    A e ∣ stLcm G A v := by
  rw [stLcm_eq_of_finite G A v]
  exact Finset.dvd_lcm
    ((G.finite_incidenceSet v).mem_toFinset.mpr ((G.mem_incidenceSet v e).mpr he))

/-- Divisibility characterization for `stLcm G A v` when `E(G)` is finite. -/
theorem stLcm_dvd_iff {G : Graph α β} [Finite E(G)] (A : β → ℕ) {v : α} {m : ℕ} :
    stLcm G A v ∣ m ↔ ∀ e, G.Inc e v → A e ∣ m := by
  rw [stLcm_eq_of_finite G A v, Finset.lcm_dvd_iff]
  simp only [(G.finite_incidenceSet v).mem_toFinset, Graph.mem_incidenceSet]

/-- `stLcm` depends only on the weights of actual edges in `E(G)`. -/
theorem stLcm_congr_weights {G : Graph α β} {A₁ A₂ : β → ℕ}
    (hA : ∀ e ∈ E(G), A₁ e = A₂ e) (v : α) :
    stLcm G A₁ v = stLcm G A₂ v := by
  by_cases hfin : (G.incidenceSet v).Finite
  · rw [stLcm_eq G A₁ v hfin, stLcm_eq G A₂ v hfin]
    exact Finset.lcm_congr rfl fun e he ↦
      hA e (G.incidenceSet_subset_edgeSet v (hfin.mem_toFinset.mp he))
  · rw [stLcm_of_not_finite G A₁ v hfin, stLcm_of_not_finite G A₂ v hfin]

/-- When no edges are incident with `v`, `stLcm G A v = 1`. -/
theorem stLcm_eq_one_of_incidenceSet_empty (G : Graph α β) (A : β → ℕ) {v : α}
    (h : G.incidenceSet v = ∅) :
    stLcm G A v = 1 := by
  have hfin : (G.incidenceSet v).Finite := by rw [h]; exact Set.finite_empty
  have hto : hfin.toFinset = ∅ := by ext e; simp [h]
  rw [stLcm_eq G A v hfin, hto, Finset.lcm_empty]

/-- The `k`-th graph in the complete collapse sequence of `(G, A)` along `v : Fin n ≃ V(G)`,
retaining vertices `v 0, …, v k` (`k = 0` is a single vertex; `k = n - 1` has all `n` vertices). -/
@[expose]
noncomputable def collapseStageGraph (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) : Graph α (Sym2 α) :=
  (collapseVertexList G A (reverseTailVertexList v (k.1 + 1))).1

/-- Definitional expansion of `collapseStageGraph`. -/
theorem collapseStageGraph_def (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    collapseStageGraph G A v k =
      (collapseVertexList G A (reverseTailVertexList v (k.1 + 1))).1 :=
  rfl

/-- The edge weights of the `k`-th graph in the complete collapse sequence of `(G, A)` along
`v : Fin n ≃ V(G)`. -/
@[expose]
noncomputable def collapseStageWeight (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) : Sym2 α → ℕ :=
  (collapseVertexList G A (reverseTailVertexList v (k.1 + 1))).2

/-- Definitional expansion of `collapseStageWeight`. -/
theorem collapseStageWeight_def (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    collapseStageWeight G A v k =
      (collapseVertexList G A (reverseTailVertexList v (k.1 + 1))).2 :=
  rfl

/-- Every stage graph `collapseStageGraph G A v k` is simple. -/
theorem collapseStageGraph_simple (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    (collapseStageGraph G A v k).Simple :=
  collapseVertexList_simple G A (reverseTailVertexList v (k.1 + 1))

/-- Every stage graph `collapseStageGraph G A v k` has finitely many actual vertices. -/
theorem collapseStageGraph_finite_vertexSet (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    Finite V(collapseStageGraph G A v k) :=
  Finite.of_equiv _ (prefixOrdering G A v (Nat.succ_le_of_lt k.isLt))

/-- Every stage graph `collapseStageGraph G A v k` has finitely many actual edges. -/
theorem collapseStageGraph_finite_edgeSet (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    Finite E(collapseStageGraph G A v k) := by
  have hV : Finite V(G) := Finite.of_equiv _ v
  exact collapseVertexList_finite_edgeSet G A (reverseTailVertexList v (k.1 + 1))

/-- Positivity of edge weights is preserved on every stage graph. -/
theorem collapseStage_isPosWeight (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    IsPosWeight (collapseStageGraph G A v k) (collapseStageWeight G A v k) :=
  collapseVertexList_isPosWeight hA (reverseTailVertexList v (k.1 + 1))

/-- Vertex set of `collapseStageGraph G A v k`. -/
theorem vertexSet_collapseStageGraph (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    V(collapseStageGraph G A v k) = V(G) \ {x | x ∈ reverseTailVertexList v (k.1 + 1)} :=
  vertexSet_collapseVertexList G A (reverseTailVertexList v (k.1 + 1))

/-- Membership of `v j` in `V(collapseStageGraph G A v k)`. -/
theorem mem_vertexSet_collapseStageGraph_iff (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k j : Fin n) :
    (v j).1 ∈ V(collapseStageGraph G A v k) ↔ (j : ℕ) ≤ k.1 := by
  rw [vertexSet_collapseStageGraph G A v k]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, val_mem_reverseTailVertexList_iff,
    Equiv.symm_apply_apply, Subtype.coe_prop, true_and]
  omega

/-- At stage `k.1 = 0`, `collapseStageGraph G A v k` is a single-vertex graph with no edges. -/
theorem collapseStageGraph_zero_edgeSet_empty (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) {k : Fin n} (hk : k.1 = 0) :
    E(collapseStageGraph G A v k) = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  obtain ⟨x, y, hxy⟩ := (collapseStageGraph G A v k).exists_isLink_of_mem_edgeSet he
  have hx_mem : x ∈ V(G) \ {z | z ∈ reverseTailVertexList v (k.1 + 1)} := by
    rw [← vertexSet_collapseStageGraph G A v k]
    exact hxy.left_mem
  have hy_mem : y ∈ V(G) \ {z | z ∈ reverseTailVertexList v (k.1 + 1)} := by
    rw [← vertexSet_collapseStageGraph G A v k]
    exact hxy.right_mem
  have hx_not := hx_mem.2
  have hy_not := hy_mem.2
  simp only [Set.mem_ofPred_eq, mem_reverseTailVertexList_iff, not_exists, not_le] at hx_not hy_not
  have hx0 : (v.symm ⟨x, hx_mem.1⟩ : ℕ) = 0 := by have := hx_not hx_mem.1; omega
  have hy0 : (v.symm ⟨y, hy_mem.1⟩ : ℕ) = 0 := by have := hy_not hy_mem.1; omega
  have hv_eq : v.symm ⟨x, hx_mem.1⟩ = v.symm ⟨y, hy_mem.1⟩ := Fin.ext (hx0.trans hy0.symm)
  have hxy_eq : x = y := congrArg Subtype.val (v.symm.injective hv_eq)
  have hL : (collapseStageGraph G A v k).Loopless :=
    (collapseStageGraph_simple G A v k).toLoopless
  exact hxy.ne hxy_eq

/-- At stage `k.1 = 0`, the star LCM at `(v k).1` in `collapseStageGraph G A v k` is `1`. -/
theorem collapseStageGraph_zero_stLcm_eq_one (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) {k : Fin n} (hk : k.1 = 0) :
    stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 = 1 := by
  refine stLcm_eq_one_of_incidenceSet_empty (collapseStageGraph G A v k)
    (collapseStageWeight G A v k) ?_
  exact Set.subset_empty_iff.mp <|
    ((collapseStageGraph G A v k).incidenceSet_subset_edgeSet (v k).1).trans
      (collapseStageGraph_zero_edgeSet_empty G A v hk).subset

/-- The `k`-th stage kernel submodule of
`splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k)`,
consisting of stage splines vanishing on `v 0, …, v (k - 1)`. -/
@[expose]
def collapseStageKer (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    Submodule ℤ (splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k)) where
  carrier := {g | ∀ (j : Fin n) (hj : (j : ℕ) < k.1),
    g.1 ⟨(v j).1, (mem_vertexSet_collapseStageGraph_iff G A v k j).mpr hj.le⟩ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  smul_mem' c _ ha j hj := by simp [ha j hj]

/-- Definitional carrier characterization of `collapseStageKer`. -/
theorem collapseStageKer_def (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G)) (k : Fin n) :
    (collapseStageKer G A v k :
        Set (splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k))) =
      {g | ∀ (j : Fin n) (hj : (j : ℕ) < k.1),
        g.1 ⟨(v j).1, (mem_vertexSet_collapseStageGraph_iff G A v k j).mpr hj.le⟩ = 0} :=
  rfl

/-- Membership characterization for `collapseStageKer`. -/
@[simp, grind =]
theorem mem_collapseStageKer_iff (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n)
    (g : splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k)) :
    g ∈ collapseStageKer G A v k ↔
      ∀ (j : Fin n) (hj : (j : ℕ) < k.1),
        g.1 ⟨(v j).1, (mem_vertexSet_collapseStageGraph_iff G A v k j).mpr hj.le⟩ = 0 :=
  Iff.rfl

/-- At stage `k.1 = 0`, `collapseStageKer G A v k` is the entire spline module `⊤`. -/
theorem collapseStageKer_zero (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    {k : Fin n} (hk : k.1 = 0) :
    collapseStageKer G A v k = ⊤ := by
  ext g
  simp [hk]

/-- Every element of `collapseStageKer G A v k` vanishes at all stage vertices other than
`(v k).1`. -/
theorem eq_zero_of_mem_collapseStageKer_ne (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n)
    {g : splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k)}
    (hg : g ∈ collapseStageKer G A v k) {x : V(collapseStageGraph G A v k)}
    (hx : x.1 ≠ (v k).1) :
    g.1 x = 0 := by
  have hx_mem : x.1 ∈ V(G) \ {z | z ∈ reverseTailVertexList v (k.1 + 1)} := by
    rw [← vertexSet_collapseStageGraph G A v k]
    exact x.2
  have hx_not := hx_mem.2
  simp only [Set.mem_ofPred_eq, mem_reverseTailVertexList_iff, not_exists, not_le] at hx_not
  have hlt_succ : (v.symm ⟨x.1, hx_mem.1⟩ : ℕ) < k.1 + 1 := hx_not hx_mem.1
  have hne_fin : v.symm ⟨x.1, hx_mem.1⟩ ≠ k := fun hEq ↦ hx (by
    have := congrArg (fun idx ↦ (v idx).1) hEq
    simpa using this)
  have hlt : (v.symm ⟨x.1, hx_mem.1⟩ : ℕ) < k.1 := by
    have : (v.symm ⟨x.1, hx_mem.1⟩ : ℕ) ≠ k.1 := fun h ↦ hne_fin (Fin.ext h)
    omega
  have hgx := (mem_collapseStageKer_iff G A v k g).mp hg (v.symm ⟨x.1, hx_mem.1⟩) hlt
  have hx_eq : (⟨(v (v.symm ⟨x.1, hx_mem.1⟩)).1,
      (mem_vertexSet_collapseStageGraph_iff G A v k _).mpr hlt.le⟩ :
      V(collapseStageGraph G A v k)) = x := by
    ext
    simp
  rwa [hx_eq] at hgx

/-- `collapseStageKer G A v k` coincides with the kernel of `collapseVertexRestrict` removing
`(v k).1` from `collapseStageGraph G A v k`. -/
theorem collapseStageKer_eq_ker_collapseVertexRestrict (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    collapseStageKer G A v k =
      LinearMap.ker (@collapseVertexRestrict _ _ (collapseStageGraph G A v k)
        (collapseStageGraph_simple G A v k) (collapseStageGraph_finite_vertexSet G A v k)
        (collapseStageWeight G A v k) (v k).1) := by
  ext g
  rw [mem_collapseStageKer_iff, @mem_ker_collapseVertexRestrict_iff _ _
    (collapseStageGraph G A v k) (collapseStageGraph_simple G A v k)
    (collapseStageGraph_finite_vertexSet G A v k)]
  refine ⟨fun hg _ hxk ↦ eq_zero_of_mem_collapseStageKer_ne G A v k hg hxk, fun hg j hj ↦ ?_⟩
  refine hg _ fun hEq ↦ ?_
  have hjk : (j : ℕ) = k.1 := congrArg Fin.val (v.injective (Subtype.ext hEq))
  omega

private noncomputable def collapseStageGenFun (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) (x : V(collapseStageGraph G A v k)) : ℤ := by
  classical
  exact if x.1 = (v k).1 then
    (stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 : ℤ)
  else 0

private theorem collapseStageGenFun_mem_splineSubmodule (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    collapseStageGenFun G A v k ∈
      splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k) := by
  classical
  have hS : (collapseStageGraph G A v k).Simple := collapseStageGraph_simple G A v k
  have hL : (collapseStageGraph G A v k).Loopless := hS.toLoopless
  have hE : Finite E(collapseStageGraph G A v k) := collapseStageGraph_finite_edgeSet G A v k
  rw [mem_splineSubmodule_iff]
  intro e x y h
  have hxy : x ≠ y := h.ne
  dsimp only [collapseStageGenFun]
  split_ifs with hx hy hy
  · exact absurd (hx.trans hy.symm) hxy
  · refine Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr ?_)
    rw [← hx]
    exact dvd_stLcm_of_inc (collapseStageWeight G A v k) h.inc_left
  · refine (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr ?_)).symm
    rw [← hy]
    exact dvd_stLcm_of_inc (collapseStageWeight G A v k) h.inc_right
  · exact Int.ModEq.rfl

private theorem collapseStageGenFun_mem_ker (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    (⟨collapseStageGenFun G A v k, collapseStageGenFun_mem_splineSubmodule G A v k⟩ :
        splineSubmodule (collapseStageGraph G A v k) (collapseStageWeight G A v k)) ∈
      collapseStageKer G A v k := by
  classical
  rw [mem_collapseStageKer_iff]
  intro j hj
  dsimp only [collapseStageGenFun]
  split_ifs with hEq
  · have hjk : j = k := v.injective (Subtype.ext hEq)
    have : (j : ℕ) = k.1 := congrArg Fin.val hjk
    omega
  · rfl

/-- The canonical generator of `collapseStageKer G A v k`, assigning the star-LCM of incident edge
weights in `collapseStageGraph G A v k` to `(v k).1` (which equals `1` when `k.1 = 0`) and `0` to
all preceding vertices. -/
noncomputable def collapseStageGen (G : Graph α β) (A : β → ℕ) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) : collapseStageKer G A v k :=
  ⟨⟨collapseStageGenFun G A v k, collapseStageGenFun_mem_splineSubmodule G A v k⟩,
    collapseStageGenFun_mem_ker G A v k⟩

@[simp]
theorem collapseStageGen_apply_self (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) :
    (collapseStageGen G A v k).1.1
        ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩ =
      (stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 : ℤ) := by
  classical
  change (if (v k).1 = (v k).1 then _ else _) = _
  simp only [↓reduceIte]

@[simp]
theorem collapseStageGen_apply_ne (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    (k : Fin n) {x : V(collapseStageGraph G A v k)} (hx : x.1 ≠ (v k).1) :
    (collapseStageGen G A v k).1.1 x = 0 := by
  classical
  change (if x.1 = (v k).1 then _ else _) = 0
  simp only [hx, ↓reduceIte]

/-- At stage `k.1 = 0`, `collapseStageGen G A v k` is the constant-`1` spline `(1)`. -/
theorem collapseStageGen_zero_apply (G : Graph α β) (A : β → ℕ) {n : ℕ} (v : Fin n ≃ V(G))
    {k : Fin n} (hk : k.1 = 0) (x : V(collapseStageGraph G A v k)) :
    (collapseStageGen G A v k).1.1 x = 1 := by
  have hx_mem : x.1 ∈ V(G) \ {z | z ∈ reverseTailVertexList v (k.1 + 1)} := by
    rw [← vertexSet_collapseStageGraph G A v k]
    exact x.2
  have hx_not := hx_mem.2
  simp only [Set.mem_ofPred_eq, mem_reverseTailVertexList_iff, not_exists, not_le] at hx_not
  have hx0 : (v.symm ⟨x.1, hx_mem.1⟩ : ℕ) = 0 := by have := hx_not hx_mem.1; omega
  have hvk : v.symm ⟨x.1, hx_mem.1⟩ = k := Fin.ext (hx0.trans hk.symm)
  have hx_eq : x = ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩ := by
    ext
    have := congrArg (fun idx ↦ (v idx).1) hvk
    simpa using this
  rw [hx_eq, collapseStageGen_apply_self G A v k, collapseStageGraph_zero_stLcm_eq_one G A v hk]
  rfl

/-- Under positive edge weights, `collapseStageGen G A v k` is nonzero. -/
theorem collapseStageGen_ne_zero (G : Graph α β) {A : β → ℕ} (hA : IsPosWeight G A) {n : ℕ}
    (v : Fin n ≃ V(G)) (k : Fin n) :
    collapseStageGen G A v k ≠ 0 := by
  intro h0
  have hval := congrArg (fun g : collapseStageKer G A v k ↦
    g.1.1 ⟨(v k).1, (mem_vertexSet_collapseStageGraph_iff G A v k k).mpr le_rfl⟩) h0
  rw [collapseStageGen_apply_self G A v k] at hval
  change _ = (0 : ℤ) at hval
  have hpos : 0 < stLcm (collapseStageGraph G A v k) (collapseStageWeight G A v k) (v k).1 :=
    stLcm_pos (collapseStage_isPosWeight G hA v k) (v k).1
  omega

end StageCollapse

end Papers.arxiv_2111_02471

end
