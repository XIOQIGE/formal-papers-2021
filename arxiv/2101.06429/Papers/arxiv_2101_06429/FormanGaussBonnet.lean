module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Saucan, "Hypernetworks: From Posets to
   Geometry", arXiv:2101.06429, https://arxiv.org/abs/2101.06429. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Combinatorics.GraphCurvature.FormanRicci

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forman–Ricci Curvature and Combinatorial Gauss–Bonnet for 2-Complexes

Formalization of Sections 2.4–2.5 ("Forman Curvature" and "The Gauss-Bonnet formula") of Emil
Saucan, *Hypernetworks: From Posets to Geometry* (`arXiv:2101.06429`).

We formalize standard XOR edge parallelism `IsParallel`, Forman–Ricci curvature `ricF`, the exact
edge-degree and triangle-incidence formula `ricF = 4 + 3·#{t > e} - (deg u + deg v)`, the bridge to
`SimpleGraph.augmentedFormanLengthLe 3` when all `3`-cliques of the `1`-skeleton are faces, the
auxiliary functions `auxA0`, `auxB2`, vertex and triangle curvature terms `curvR0`, `curvR2 = 10`,
the repaired combinatorial Gauss–Bonnet identities for finite `2`-dimensional abstract simplicial
complexes, and non-degenerate intended-domain witnesses (filled triangle, triangulated square, and
hollow tetrahedron).

## Main declarations

- `Papers.arxiv_2101_06429.faceFinset`, `Papers.arxiv_2101_06429.vertexDegree`,
  `Papers.arxiv_2101_06429.vertexDegree_top`,
  `Papers.arxiv_2101_06429.trianglesContainingEdge`: `k`-face finsets, vertex degrees, and
  co-triangular incidence finsets on a finite `AbstractSimplicialComplex`.
- `Papers.arxiv_2101_06429.IsParallel`, `Papers.arxiv_2101_06429.parallelEdges`,
  `Papers.arxiv_2101_06429.ricF`, `Papers.arxiv_2101_06429.ricF_eq`,
  `Papers.arxiv_2101_06429.ricF_eq_augmentedFormanLengthLe_three`: Forman XOR edge parallelism,
  combinatorial Forman–Ricci curvature, closed-form evaluation, and augmented `1`-skeleton bridge.
- `Papers.arxiv_2101_06429.auxA0`, `Papers.arxiv_2101_06429.auxB2`,
  `Papers.arxiv_2101_06429.curvR0`, `Papers.arxiv_2101_06429.curvR2`,
  `Papers.arxiv_2101_06429.curvR2_eq_ten`: Bloch's auxiliary and `0`/`2`-curvature functions.
- `Papers.arxiv_2101_06429.combinatorial_gauss_bonnet`,
  `Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_plus`,
  `Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_expanded`,
  `Papers.arxiv_2101_06429.combinatorial_gauss_bonnet_vertex`: repaired combinatorial
  Gauss–Bonnet formulas for finite `2`-dimensional simplicial complexes.

## Source correspondence

- `main.tex` (§2.4–§2.5, lines 198–268):
  - `` (lines 200–204): `IsParallel`, `parallelEdges`, `ricF`, `ricF_eq`.
  - `` (line 217): `combinatorial_gauss_bonnet`.
  - `` and `` (lines 223–236): `auxA0`, `auxB2`, `curvR0`,
    `curvR2`.
  - `` (line 241–244, repaired): `curvR0_singleton`, `curvR2_eq_ten`.
  - `` and `` (lines 250–262, repaired):
    `combinatorial_gauss_bonnet_plus`, `combinatorial_gauss_bonnet_expanded`,
    `combinatorial_gauss_bonnet_vertex`.

## Formalization Notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean` for compiling
counterexamples to the inclusive-OR wording for parallelism (line 204), `R_2(t) = 1 + 6·3 + 3^2 =
24` (`eq:R0R2+`, line 243), and the misindexed/wrong-sign/constant-`24` sums in
`eq:Bloch-GaussBonnet+` (lines 251–253) and `eq:Bloch-GaussBonnet++` (lines 259–261).
-/

@[expose] public section

namespace Papers.arxiv_2101_06429

section FacesAndDegrees

variable {ι : Type*}

/-- The finset `F_k(K)` of `k`-dimensional faces (cardinality `k + 1`) of a finite abstract
simplicial complex `K`. -/
noncomputable def faceFinset (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (k : ℕ) : Finset (Finset ι) := by
  classical exact hK.toFinset.filter fun σ ↦ σ.card = k + 1

/-- Definitional unfolding of `faceFinset`. -/
lemma faceFinset_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (k : ℕ) :
    faceFinset K hK k = by classical exact hK.toFinset.filter fun σ ↦ σ.card = k + 1 := rfl

/-- Membership characterization for `faceFinset K hK k`. -/
@[simp, grind =]
theorem mem_faceFinset_iff {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite} {k : ℕ}
    {σ : Finset ι} :
    σ ∈ faceFinset K hK k ↔ σ ∈ K ∧ σ.card = k + 1 := by
  classical
  rw [faceFinset_def, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- The cardinality of `faceFinset K hK k` equals `K.faceCount k`. -/
@[simp]
theorem card_faceFinset_eq_faceCount (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (k : ℕ) : (faceFinset K hK k).card = K.faceCount k := by
  classical
  rw [K.faceCount_eq_card_filter hK k, faceFinset_def]

/-- Over a finite vertex type, `faceFinset K hK 0` has cardinality `Fintype.card ι`. -/
theorem card_faceFinset_zero [Fintype ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) : (faceFinset K hK 0).card = Fintype.card ι := by
  classical
  refine (Finset.card_bij (fun (v : ι) _ ↦ ({v} : Finset ι))
    (fun v _ ↦ mem_faceFinset_iff.mpr ⟨K.singleton_mem v, Finset.card_singleton v⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun x hx ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp (mem_faceFinset_iff.mp hx).2
      ⟨v, Finset.mem_univ _, hv.symm⟩)).symm.trans (Finset.card_univ)

/-- The degree `deg_K(v)` of a vertex `v : ι` in `K`: number of edges (`1`-faces) containing `v`.
-/
noncomputable def vertexDegree (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (v : ι) : ℕ := by
  classical exact ((faceFinset K hK 1).filter fun e ↦ v ∈ e).card

/-- Definitional unfolding of `vertexDegree`. -/
lemma vertexDegree_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (v : ι) :
    vertexDegree K hK v =
      by classical exact ((faceFinset K hK 1).filter fun e ↦ v ∈ e).card := rfl

/-- Over a finite vertex type, `vertexDegree K hK v` equals `K.oneSkeleton.degree v`. -/
theorem vertexDegree_eq_oneSkeleton_degree [Fintype ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) [DecidableRel K.oneSkeleton.Adj] (v : ι) :
    vertexDegree K hK v = K.oneSkeleton.degree v := by
  classical
  rw [vertexDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ ↦ ({v, w} : Finset ι)) ?_ ?_ ?_).symm
  · intro w hw
    have hadj : K.oneSkeleton.Adj v w := (K.oneSkeleton.mem_neighborFinset v w).mp hw
    obtain ⟨hne, hmem⟩ := K.oneSkeleton_adj.mp hadj
    exact Finset.mem_filter.mpr
      ⟨mem_faceFinset_iff.mpr ⟨hmem, Finset.card_pair hne⟩, Finset.mem_insert_self v {w}⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hne1 : v ≠ w₁ := ((K.oneSkeleton.mem_neighborFinset v w₁).mp hw₁).ne
    have hw1 : w₁ ∈ ({v, w₂} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hw1 with h | h
    · exact (hne1 h.symm).elim
    · exact Finset.mem_singleton.mp h
  · intro e he
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨heK, hec⟩ := mem_faceFinset_iff.mp heF
    have he1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hec]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he1
    have hne : v ≠ w := fun h ↦ by
      subst h
      exact Finset.notMem_erase v e (hw ▸ Finset.mem_singleton_self v)
    have hevw : ({v, w} : Finset ι) = e := by
      rw [← hw, Finset.insert_erase hve]
    refine ⟨w, (K.oneSkeleton.mem_neighborFinset v w).mpr
      (K.oneSkeleton_adj.mpr ⟨hne, hevw ▸ heK⟩), hevw⟩

/-- Over a finite vertex type `ι`, every vertex in the full complex `⊤` has degree
`Fintype.card ι - 1`. -/
theorem vertexDegree_top [Fintype ι] (v : ι) :
    vertexDegree (⊤ : AbstractSimplicialComplex ι) (Set.toFinite _) v = Fintype.card ι - 1 := by
  classical
  rw [vertexDegree_def]
  refine (Finset.card_bij (s := Finset.univ.erase v)
    (fun (w : ι) _ ↦ ({v, w} : Finset ι)) ?_ ?_ ?_).symm.trans ?_
  · intro w hw
    have hne : v ≠ w := (Finset.mem_erase.mp hw).1.symm
    exact Finset.mem_filter.mpr
      ⟨mem_faceFinset_iff.mpr ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr ⟨v, by simp⟩,
        Finset.card_pair hne⟩, Finset.mem_insert_self v {w}⟩
  · intro w₁ hw₁ w₂ _ heq
    have h1 : v ≠ w₁ := (Finset.mem_erase.mp hw₁).1.symm
    have hw1 : w₁ ∈ ({v, w₂} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hw1 with h | h
    · exact (h1 h.symm).elim
    · exact Finset.mem_singleton.mp h
  · intro e he
    obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
    have hec : e.card = 2 := (mem_faceFinset_iff.mp heF).2
    have he1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hec]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he1
    have hvw : v ≠ w := fun h ↦ by
      subst h
      exact Finset.notMem_erase v e (hw ▸ Finset.mem_singleton_self v)
    refine ⟨w, Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ _⟩, ?_⟩
    rw [← hw, Finset.insert_erase hve]
  · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- The finset `{t ∈ F_2(K) | e ⊆ t}` of triangles in `K` containing `e`. -/
noncomputable def trianglesContainingEdge (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) : Finset (Finset ι) := by
  classical exact (faceFinset K hK 2).filter fun t ↦ e ⊆ t

/-- Definitional unfolding of `trianglesContainingEdge`. -/
lemma trianglesContainingEdge_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) :
    trianglesContainingEdge K hK e =
      by classical exact (faceFinset K hK 2).filter fun t ↦ e ⊆ t := rfl

/-- Membership characterization for `trianglesContainingEdge K hK e`. -/
@[simp, grind =]
theorem mem_trianglesContainingEdge_iff {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {e t : Finset ι} :
    t ∈ trianglesContainingEdge K hK e ↔ t ∈ K ∧ t.card = 3 ∧ e ⊆ t := by
  classical
  rw [trianglesContainingEdge_def, Finset.mem_filter, mem_faceFinset_iff]
  simp only [Nat.reduceAdd, and_assoc]

/-- If `e = {u, v}` is an edge of `K` and every `3`-clique of `K.oneSkeleton` belongs to `K`, then
`#(trianglesContainingEdge K hK {u, v})` equals `(K.oneSkeleton.commonNeighbors u v).ncard`. -/
theorem card_trianglesContainingEdge_eq_commonNeighbors
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) [DecidableEq ι]
    (htri : ∀ ⦃τ : Finset ι⦄, K.oneSkeleton.IsNClique 3 τ → τ ∈ K)
    {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    (trianglesContainingEdge K hK {u, v}).card =
      (K.oneSkeleton.commonNeighbors u v).ncard := by
  classical
  have hcnFin : (K.oneSkeleton.commonNeighbors u v).Finite := by
    have hsub : K.oneSkeleton.commonNeighbors u v ⊆ ⋃ σ ∈ K.faces, (σ : Set ι) := by
      intro w hw
      rw [SimpleGraph.mem_commonNeighbors] at hw
      obtain ⟨_, hmemuw⟩ := K.oneSkeleton_adj.mp hw.1
      exact Set.mem_biUnion hmemuw
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
    exact (hK.biUnion fun σ _ ↦ σ.finite_toSet).subset hsub
  have hc : (K.oneSkeleton.commonNeighbors u v).ncard = hcnFin.toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hc]
  refine (Finset.card_bij (fun w _ ↦ ({u, v, w} : Finset ι)) ?_ ?_ ?_).symm
  · intro w hw
    have hw' := hcnFin.mem_toFinset.mp hw
    rw [SimpleGraph.mem_commonNeighbors] at hw'
    obtain ⟨hau, hav⟩ := hw'
    have huvAdj : K.oneSkeleton.Adj u v := K.oneSkeleton_adj.mpr ⟨huv, hmem⟩
    have hcard : ({u, v, w} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hav.ne]
      simp [huv, hau.ne]
    have hcl : K.oneSkeleton.IsNClique 3 {u, v, w} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨huvAdj, hau, hav⟩
    refine mem_trianglesContainingEdge_iff.mpr ⟨htri hcl, hcard, ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> tauto
  · intro w₁ hw₁ w₂ _ heq
    have hw₁' := hcnFin.mem_toFinset.mp hw₁
    rw [SimpleGraph.mem_commonNeighbors] at hw₁'
    have h1u : u ≠ w₁ := hw₁'.1.ne
    have h1v : v ≠ w₁ := hw₁'.2.ne
    have hw1 : w₁ ∈ ({u, v, w₂} : Finset ι) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with h | h | h
    · exact (h1u h.symm).elim
    · exact (h1v h.symm).elim
    · exact h
  · intro t ht
    obtain ⟨htK, ht3, huvt⟩ := mem_trianglesContainingEdge_iff.mp ht
    have hsub : (t \ {u, v}).card = 1 := by
      rw [Finset.card_sdiff_of_subset huvt, ht3, Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsub
    have hwt : w ∈ t := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hwnot : w ∉ ({u, v} : Finset ι) :=
      (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
    have huw : u ≠ w := fun h ↦ hwnot (by simp [h])
    have hvw : v ≠ w := fun h ↦ hwnot (by simp [h])
    have huwt : ({u, w} : Finset ι) ∈ K :=
      (K.isRelLowerSet_faces htK).2 (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxu | hxw
        · rw [hxu]
          exact huvt (Finset.mem_insert_self u {v})
        · rw [hxw]
          exact hwt) ⟨u, by simp⟩
    have hvwt : ({v, w} : Finset ι) ∈ K :=
      (K.isRelLowerSet_faces htK).2 (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxv | hxw
        · rw [hxv]
          exact huvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        · rw [hxw]
          exact hwt) ⟨v, by simp⟩
    have hteq : ({u, v, w} : Finset ι) = t := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxu | hxv | hxw
        · rw [hxu]
          exact huvt (Finset.mem_insert_self u {v})
        · rw [hxv]
          exact huvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        · rw [hxw]
          exact hwt
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hvw, ht3]
        simp [huv, huw]
    refine ⟨w, hcnFin.mem_toFinset.mpr ?_, hteq⟩
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨K.oneSkeleton_adj.mpr ⟨huw, huwt⟩, K.oneSkeleton_adj.mpr ⟨hvw, hvwt⟩⟩

end FacesAndDegrees

section FormanParallelismAndCurvature

variable {ι : Type*}

/-- Standard Forman edge parallelism on `K`: two distinct edges `e₁, e₂ ∈ F_1(K)` are parallel iff
they share either a common parent triangle `t ∈ F_2(K)` or a common child vertex `v`, **but not
both** (`Xor`). -/
def IsParallel (K : AbstractSimplicialComplex ι) (e₁ e₂ : Finset ι) : Prop :=
  e₁ ∈ K ∧ e₂ ∈ K ∧ e₁.card = 2 ∧ e₂.card = 2 ∧ e₁ ≠ e₂ ∧
    Xor (∃ t ∈ K, t.card = 3 ∧ e₁ ⊆ t ∧ e₂ ⊆ t) (∃ v : ι, v ∈ e₁ ∧ v ∈ e₂)

/-- Definitional unfolding of `IsParallel`. -/
lemma isParallel_def (K : AbstractSimplicialComplex ι) (e₁ e₂ : Finset ι) :
    IsParallel K e₁ e₂ ↔
      e₁ ∈ K ∧ e₂ ∈ K ∧ e₁.card = 2 ∧ e₂.card = 2 ∧ e₁ ≠ e₂ ∧
        Xor (∃ t ∈ K, t.card = 3 ∧ e₁ ⊆ t ∧ e₂ ⊆ t) (∃ v : ι, v ∈ e₁ ∧ v ∈ e₂) := Iff.rfl

/-- In a simplicial complex, any two distinct edges inside a common triangle `t` (`t.card = 3`)
share a vertex; hence XOR parallelism holds iff `e₁` and `e₂` share a vertex without lying in a
common triangle of `K`. -/
theorem isParallel_iff_shared_vertex_and_not_shared_triangle
    {K : AbstractSimplicialComplex ι} {e₁ e₂ : Finset ι} :
    IsParallel K e₁ e₂ ↔
      e₁ ∈ K ∧ e₂ ∈ K ∧ e₁.card = 2 ∧ e₂.card = 2 ∧ e₁ ≠ e₂ ∧
        (∃ v : ι, v ∈ e₁ ∧ v ∈ e₂) ∧ ¬ (∃ t ∈ K, t.card = 3 ∧ e₁ ⊆ t ∧ e₂ ⊆ t) := by
  classical
  rw [isParallel_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ and_congr_right fun _ ↦ ?_
  have himp : (∃ t ∈ K, t.card = 3 ∧ e₁ ⊆ t ∧ e₂ ⊆ t) → (∃ v : ι, v ∈ e₁ ∧ v ∈ e₂) := by
    rintro ⟨t, _, ht3, he1t, he2t⟩
    by_contra hdisj
    push Not at hdisj
    have hdisj' : Disjoint e₁ e₂ := Finset.disjoint_left.mpr hdisj
    have hle : (e₁ ∪ e₂).card ≤ t.card := Finset.card_le_card (Finset.union_subset he1t he2t)
    rw [Finset.card_union_of_disjoint hdisj', h1, h2, ht3] at hle
    omega
  constructor
  · rintro (⟨hT, hnV⟩ | ⟨hV, hnT⟩)
    · exact absurd (himp hT) hnV
    · exact ⟨hV, hnT⟩
  · rintro ⟨hV, hnT⟩
    exact Or.inr ⟨hV, hnT⟩

/-- Symmetry of Forman edge parallelism. -/
theorem IsParallel.symm {K : AbstractSimplicialComplex ι} {e₁ e₂ : Finset ι}
    (h : IsParallel K e₁ e₂) : IsParallel K e₂ e₁ := by
  rcases h with ⟨h1, h2, hc1, hc2, hne, hxor⟩
  refine ⟨h2, h1, hc2, hc1, hne.symm, ?_⟩
  rcases hxor with ⟨⟨t, ht, htc, h1t, h2t⟩, hnv⟩ | ⟨⟨v, hv1, hv2⟩, hnt⟩
  · exact Or.inl ⟨⟨t, ht, htc, h2t, h1t⟩, fun ⟨v, hv2, hv1⟩ ↦ hnv ⟨v, hv1, hv2⟩⟩
  · exact Or.inr ⟨⟨v, hv2, hv1⟩, fun ⟨t, ht, htc, h2t, h1t⟩ ↦ hnt ⟨t, ht, htc, h1t, h2t⟩⟩

/-- The finset of edges `ê ∈ F_1(K)` parallel to `e`. -/
noncomputable def parallelEdges (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) : Finset (Finset ι) := by
  classical exact (faceFinset K hK 1).filter fun ê ↦ IsParallel K e ê

/-- Definitional unfolding of `parallelEdges`. -/
lemma parallelEdges_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (e : Finset ι) :
    parallelEdges K hK e =
      by classical exact (faceFinset K hK 1).filter fun ê ↦ IsParallel K e ê := rfl

/-- Membership characterization for `parallelEdges K hK e`. -/
@[simp, grind =]
theorem mem_parallelEdges_iff {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {e ê : Finset ι} :
    ê ∈ parallelEdges K hK e ↔ ê ∈ K ∧ ê.card = 2 ∧ IsParallel K e ê := by
  classical
  rw [parallelEdges_def, Finset.mem_filter, mem_faceFinset_iff]
  simp only [Nat.reduceAdd, and_assoc]

/-- Combinatorial Forman–Ricci curvature of an edge `e`:
`\mathrm{Ric_F}(e) = #{t^2 > e} - #{ê : ê ∥ e} + 2`. -/
noncomputable def ricF (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (e : Finset ι) : ℤ :=
  ((trianglesContainingEdge K hK e).card : ℤ) - ((parallelEdges K hK e).card : ℤ) + 2

/-- Definitional unfolding of `ricF`. -/
lemma ricF_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (e : Finset ι) :
    ricF K hK e =
      ((trianglesContainingEdge K hK e).card : ℤ) - ((parallelEdges K hK e).card : ℤ) + 2 := rfl

private lemma card_sharedVertexEdges_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K)
    [DecidablePred fun ê : Finset ι ↦ ê ≠ ({u, v} : Finset ι) ∧
      ∃ x : ι, x ∈ ({u, v} : Finset ι) ∧ x ∈ ê] :
    ((faceFinset K hK 1).filter fun ê ↦ ê ≠ ({u, v} : Finset ι) ∧
        ∃ x : ι, x ∈ ({u, v} : Finset ι) ∧ x ∈ ê).card + 2 =
      vertexDegree K hK u + vertexDegree K hK v := by
  classical
  rw [Finset.filter_congr_decidable]
  let A := ((faceFinset K hK 1).filter fun ê ↦ u ∈ ê).erase {u, v}
  let B := ((faceFinset K hK 1).filter fun ê ↦ v ∈ ê).erase {u, v}
  have hunion : ((faceFinset K hK 1).filter fun ê ↦ ê ≠ ({u, v} : Finset ι) ∧
      ∃ x : ι, x ∈ ({u, v} : Finset ι) ∧ x ∈ ê) = A ∪ B := by
    ext ê
    simp only [A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hê, hne, x, rfl | rfl, hx⟩
      · exact Or.inl ⟨hne, hê, hx⟩
      · exact Or.inr ⟨hne, hê, hx⟩
    · rintro (⟨hne, hê, hu⟩ | ⟨hne, hê, hv⟩)
      · exact ⟨hê, hne, u, Or.inl rfl, hu⟩
      · exact ⟨hê, hne, v, Or.inr rfl, hv⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ê hA hB
    obtain ⟨hne, hêF, hu⟩ := Finset.mem_erase.mp hA |>.imp_right Finset.mem_filter.mp
    obtain ⟨_, _, hv⟩ := Finset.mem_erase.mp hB |>.imp_right Finset.mem_filter.mp
    have hêc : ê.card = 2 := (mem_faceFinset_iff.mp hêF).2
    have hsub : ({u, v} : Finset ι) ⊆ ê := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hêc, Finset.card_pair huv])).symm
  have hmem_F1 : ({u, v} : Finset ι) ∈ faceFinset K hK 1 :=
    mem_faceFinset_iff.mpr ⟨hmem, Finset.card_pair huv⟩
  have hAc : A.card + 1 = vertexDegree K hK u := by
    rw [vertexDegree_def, Finset.filter_congr_decidable]
    exact Finset.card_erase_add_one
      (Finset.mem_filter.mpr ⟨hmem_F1, Finset.mem_insert_self u {v}⟩)
  have hBc : B.card + 1 = vertexDegree K hK v := by
    rw [vertexDegree_def, Finset.filter_congr_decidable]
    exact Finset.card_erase_add_one
      (Finset.mem_filter.mpr
        ⟨hmem_F1, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

private lemma card_sharedTriangleEdges_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) {u v : ι} (huv : u ≠ v)
    [DecidablePred fun ê : Finset ι ↦ ê ≠ ({u, v} : Finset ι) ∧
      ∃ t ∈ K, t.card = 3 ∧ ({u, v} : Finset ι) ⊆ t ∧ ê ⊆ t] :
    ((faceFinset K hK 1).filter fun ê ↦ ê ≠ ({u, v} : Finset ι) ∧
        ∃ t ∈ K, t.card = 3 ∧ ({u, v} : Finset ι) ⊆ t ∧ ê ⊆ t).card =
      2 * (trianglesContainingEdge K hK {u, v}).card := by
  classical
  rw [Finset.filter_congr_decidable]
  let T := trianglesContainingEdge K hK {u, v}
  have hbij :
      (T ×ˢ (Finset.univ : Finset Bool)).card =
        ((faceFinset K hK 1).filter fun ê ↦ ê ≠ ({u, v} : Finset ι) ∧
          ∃ t ∈ K, t.card = 3 ∧ ({u, v} : Finset ι) ⊆ t ∧ ê ⊆ t).card := by
    refine Finset.card_bij (fun (p : Finset ι × Bool) _ ↦ p.1.erase (if p.2 then u else v)) ?_ ?_ ?_
    · rintro ⟨t, b⟩ hp
      have ht := mem_trianglesContainingEdge_iff.mp (Finset.mem_product.mp hp).1
      have hxu : (if b then u else v) ∈ t := by
        cases b <;> exact ht.2.2 (by simp)
      have hcard : (t.erase (if b then u else v)).card = 2 := by
        rw [Finset.card_erase_of_mem hxu, ht.2.1]
      have hmemK : t.erase (if b then u else v) ∈ K :=
        (K.isRelLowerSet_faces ht.1).2 (Finset.erase_subset _ t) (Finset.card_pos.mp (by omega))
      have hne : t.erase (if b then u else v) ≠ ({u, v} : Finset ι) := by
        intro heq
        have hnot := Finset.notMem_erase (if b then u else v) t
        rw [heq] at hnot
        cases b <;> exact hnot (by simp)
      exact Finset.mem_filter.mpr ⟨mem_faceFinset_iff.mpr ⟨hmemK, hcard⟩, hne,
        t, ht.1, ht.2.1, ht.2.2, Finset.erase_subset _ t⟩
    · rintro ⟨t₁, b₁⟩ hp₁ ⟨t₂, b₂⟩ hp₂ heq
      have ht1 := mem_trianglesContainingEdge_iff.mp (Finset.mem_product.mp hp₁).1
      have ht2 := mem_trianglesContainingEdge_iff.mp (Finset.mem_product.mp hp₂).1
      have hb : b₁ = b₂ := by
        by_contra hne
        cases b₁ <;> cases b₂
        · exact hne rfl
        · have hv2 : v ∈ t₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, ht2.2.2 (by simp)⟩
          have heq' : t₁.erase v = t₂.erase u := by simpa using heq
          rw [← heq'] at hv2
          exact Finset.notMem_erase v t₁ hv2
        · have hu2 : u ∈ t₂.erase v := Finset.mem_erase.mpr ⟨huv, ht2.2.2 (by simp)⟩
          have heq' : t₁.erase u = t₂.erase v := by simpa using heq
          rw [← heq'] at hu2
          exact Finset.notMem_erase u t₁ hu2
        · exact hne rfl
      subst hb
      have hx1 : (if b₁ then u else v) ∈ t₁ := by cases b₁ <;> exact ht1.2.2 (by simp)
      have hx2 : (if b₁ then u else v) ∈ t₂ := by cases b₁ <;> exact ht2.2.2 (by simp)
      have htEq : t₁ = t₂ := by
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
      exact Prod.ext htEq rfl
    · intro ê hê
      obtain ⟨hêF, hne, t, htK, ht3, huvt, hêt⟩ := Finset.mem_filter.mp hê
      have hêc : ê.card = 2 := (mem_faceFinset_iff.mp hêF).2
      have hnotboth : ¬ (u ∈ ê ∧ v ∈ ê) := fun ⟨hu, hv⟩ ↦ by
        have hsub : ({u, v} : Finset ι) ⊆ ê := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hêc, Finset.card_pair huv])).symm
      have hu_or_hv : u ∉ ê ∨ v ∉ ê := not_and_or.mp hnotboth
      rcases hu_or_hv with hu | hv
      · refine ⟨⟨t, true⟩, Finset.mem_product.mpr
          ⟨mem_trianglesContainingEdge_iff.mpr ⟨htK, ht3, huvt⟩, Finset.mem_univ _⟩, ?_⟩
        exact (Finset.eq_of_subset_of_card_le (by simpa using Finset.subset_erase.mpr ⟨hêt, hu⟩)
          (by simp only [↓reduceIte]
              rw [Finset.card_erase_of_mem (huvt (by simp)), ht3, hêc])).symm
      · refine ⟨⟨t, false⟩, Finset.mem_product.mpr
          ⟨mem_trianglesContainingEdge_iff.mpr ⟨htK, ht3, huvt⟩, Finset.mem_univ _⟩, ?_⟩
        exact (Finset.eq_of_subset_of_card_le (by simpa using Finset.subset_erase.mpr ⟨hêt, hv⟩)
          (by simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.card_erase_of_mem (huvt (by simp)), ht3, hêc])).symm
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Parallel-edge count along an edge `{u, v} ∈ F_1(K)`:
`#{ê ∥ {u, v}} = deg_K(u) + deg_K(v) - 2 - 2 * #{t ∈ F_2(K) | {u, v} ⊆ t}`. -/
theorem card_parallelEdges_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    ((parallelEdges K hK {u, v}).card : ℤ) =
      (vertexDegree K hK u : ℤ) + (vertexDegree K hK v : ℤ) - 2 -
        2 * ((trianglesContainingEdge K hK {u, v}).card : ℤ) := by
  classical
  let S := (faceFinset K hK 1).filter fun ê ↦
    ê ≠ ({u, v} : Finset ι) ∧ ∃ x : ι, x ∈ ({u, v} : Finset ι) ∧ x ∈ ê
  let P := parallelEdges K hK {u, v}
  let Q := (faceFinset K hK 1).filter fun ê ↦
    ê ≠ ({u, v} : Finset ι) ∧ ∃ t ∈ K, t.card = 3 ∧ ({u, v} : Finset ι) ⊆ t ∧ ê ⊆ t
  have hS_part : S = P ∪ Q := by
    ext ê
    simp only [S, P, Q, Finset.mem_union, Finset.mem_filter, mem_parallelEdges_iff,
      mem_faceFinset_iff, isParallel_iff_shared_vertex_and_not_shared_triangle]
    constructor
    · rintro ⟨⟨hêK, hê2⟩, hne, hV⟩
      by_cases hT : ∃ t ∈ K, t.card = 3 ∧ ({u, v} : Finset ι) ⊆ t ∧ ê ⊆ t
      · exact Or.inr ⟨⟨hêK, hê2⟩, hne, hT⟩
      · refine Or.inl ⟨hêK, hê2, hmem, hêK, Finset.card_pair huv, hê2, hne.symm, hV, ?_⟩
        rintro ⟨t, htK, ht3, huvt, hêt⟩
        exact hT ⟨t, htK, ht3, huvt, hêt⟩
    · rintro (⟨hêK, hê2, _, _, _, _, hne, hV, _⟩ | ⟨⟨hêK, hê2⟩, hne, t, htK, ht3, huvt, hêt⟩)
      · exact ⟨⟨hêK, hê2⟩, hne.symm, hV⟩
      · refine ⟨⟨hêK, hê2⟩, hne, ?_⟩
        by_contra hdisj
        push Not at hdisj
        have hle : (({u, v} : Finset ι) ∪ ê).card ≤ t.card :=
          Finset.card_le_card (Finset.union_subset huvt hêt)
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdisj),
          Finset.card_pair huv, hê2, ht3] at hle
        omega
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro ê hP hQ
    obtain ⟨_, _, _, _, _, _, hnT⟩ :=
      isParallel_iff_shared_vertex_and_not_shared_triangle.mp (mem_parallelEdges_iff.mp hP).2.2
    exact hnT (Finset.mem_filter.mp hQ).2.2
  have hS_card : S.card + 2 = vertexDegree K hK u + vertexDegree K hK v :=
    card_sharedVertexEdges_eq K hK huv hmem
  have hQ_card : Q.card = 2 * (trianglesContainingEdge K hK {u, v}).card :=
    card_sharedTriangleEdges_eq K hK huv
  have hPQ_card : S.card = P.card + Q.card := by
    rw [hS_part, Finset.card_union_of_disjoint hPQ_disj]
  change (P.card : ℤ) = _
  omega

/-- Closed-form Forman–Ricci curvature along an edge `{u, v} ∈ F_1(K)`:
`\mathrm{Ric_F}({u, v}) = 4 + 3 * #{t ∈ F_2(K) | {u, v} ⊆ t} - (deg_K(u) + deg_K(v))`. -/
theorem ricF_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    ricF K hK {u, v} =
      4 + 3 * ((trianglesContainingEdge K hK {u, v}).card : ℤ) -
        ((vertexDegree K hK u : ℤ) + (vertexDegree K hK v : ℤ)) := by
  rw [ricF_def, card_parallelEdges_eq K hK huv hmem]
  ring

/-- Bridge to `PaperLib.Combinatorics.GraphCurvature.FormanRicci`: on a finite complex `K` whose
`1`-skeleton triangles are all faces of `K` (e.g., any flag complex or `2`-skeleton of a flag
complex), `ricF K hK {u, v}` equals `K.oneSkeleton.augmentedFormanLengthLe 3 s(u, v)`. -/
theorem ricF_eq_augmentedFormanLengthLe_three [Fintype ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (htri : ∀ ⦃τ : Finset ι⦄, K.oneSkeleton.IsNClique 3 τ → τ ∈ K)
    {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    ricF K hK {u, v} = K.oneSkeleton.augmentedFormanLengthLe 3 s(u, v) := by
  classical
  let _ : DecidableRel K.oneSkeleton.Adj := Classical.decRel _
  have hadj : K.oneSkeleton.Adj u v := K.oneSkeleton_adj.mpr ⟨huv, hmem⟩
  rw [ricF_eq K hK huv hmem, SimpleGraph.augmentedFormanLengthLe_three_eq K.oneSkeleton hadj,
    SimpleGraph.formanRicciEdge_mk, vertexDegree_eq_oneSkeleton_degree K hK u,
    vertexDegree_eq_oneSkeleton_degree K hK v,
    card_trianglesContainingEdge_eq_commonNeighbors K hK htri huv hmem]
  ring

end FormanParallelismAndCurvature

section GaussBonnet

variable {ι : Type*}

/-- Bloch's auxiliary function `A_0(x) = #{e ∈ F_1(K) | x ⊂ e}` for a `0`-face `x`. -/
noncomputable def auxA0 (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (x : Finset ι) : ℕ := by
  classical exact ((faceFinset K hK 1).filter fun e ↦ x ⊂ e).card

/-- Definitional unfolding of `auxA0`. -/
lemma auxA0_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (x : Finset ι) :
    auxA0 K hK x = by classical exact ((faceFinset K hK 1).filter fun e ↦ x ⊂ e).card := rfl

/-- On a singleton `0`-face `{v}`, `auxA0 K hK {v}` equals `vertexDegree K hK v`. -/
@[simp]
theorem auxA0_singleton (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (v : ι) :
    auxA0 K hK {v} = vertexDegree K hK v := by
  classical
  rw [auxA0_def, vertexDegree_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_faceFinset_iff]
  refine and_congr_right fun ⟨_, he2⟩ ↦
    ⟨fun h ↦ h.1 (Finset.mem_singleton_self v), fun hv ↦ Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hv, fun heq ↦ by
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton] at hc
        omega⟩⟩

/-- Bloch's auxiliary function `B_2(t) = #{e ∈ F_1(K) | e ⊂ t}` for a `2`-face `t`. -/
noncomputable def auxB2 (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (t : Finset ι) : ℕ := by
  classical exact ((faceFinset K hK 1).filter fun e ↦ e ⊂ t).card

/-- Definitional unfolding of `auxB2`. -/
lemma auxB2_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (t : Finset ι) :
    auxB2 K hK t = by classical exact ((faceFinset K hK 1).filter fun e ↦ e ⊂ t).card := rfl

/-- Every triangle `t ∈ F_2(K)` contains exactly `3` edges of `K`. -/
@[simp]
theorem auxB2_eq_three {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {t : Finset ι} (ht : t ∈ faceFinset K hK 2) : auxB2 K hK t = 3 := by
  classical
  obtain ⟨htK, ht3⟩ := mem_faceFinset_iff.mp ht
  have hfilt : ((faceFinset K hK 1).filter fun e ↦ e ⊂ t) = t.powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, mem_faceFinset_iff, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨_, hc⟩, hsub⟩ ↦ ⟨hsub.1, hc⟩, fun ⟨hsub, hc⟩ ↦ ⟨⟨?_, hc⟩, ?_⟩⟩
    · exact (K.isRelLowerSet_faces htK).2 hsub (Finset.card_pos.mp (by omega))
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq, ht3] at hc; omega⟩
  rw [auxB2_def, hfilt, Finset.card_powersetCard, ht3]
  decide

/-- For any triangle `t ∈ F_2(K)`, filtering `F_1(K)` by `e ⊆ t` also has cardinality `3`. -/
theorem auxB2_eq_card_filter_subset {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {t : Finset ι} (ht : t ∈ faceFinset K hK 2)
    [DecidablePred fun e : Finset ι ↦ e ⊆ t] :
    ((faceFinset K hK 1).filter fun e ↦ e ⊆ t).card = 3 := by
  classical
  have ht3 : t.card = 3 := (mem_faceFinset_iff.mp ht).2
  rw [← auxB2_eq_three ht, auxB2_def]
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_faceFinset_iff]
  exact and_congr_right fun ⟨_, he2⟩ ↦
    ⟨fun h ↦ Finset.ssubset_iff_subset_ne.mpr ⟨h, fun heq ↦ by rw [heq, ht3] at he2; omega⟩,
      fun h ↦ h.1⟩

/-- `0`-dimensional Bloch curvature term `R_0(x) = 1 + (3 / 2) * A_0(x) - A_0(x)^2`. -/
noncomputable def curvR0 (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (x : Finset ι) : ℚ :=
  1 + (3 : ℚ) / 2 * (auxA0 K hK x : ℚ) - (auxA0 K hK x : ℚ) ^ 2

/-- Definitional unfolding of `curvR0`. -/
lemma curvR0_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (x : Finset ι) :
    curvR0 K hK x = 1 + (3 : ℚ) / 2 * (auxA0 K hK x : ℚ) - (auxA0 K hK x : ℚ) ^ 2 := rfl

/-- Evaluation of `curvR0` at a vertex `0`-face `{v}` in terms of `vertexDegree`. -/
theorem curvR0_singleton (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (v : ι) :
    curvR0 K hK {v} =
      1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) - (vertexDegree K hK v : ℚ) ^ 2 := by
  rw [curvR0_def, auxA0_singleton]

/-- `2`-dimensional Bloch curvature term `R_2(t) = 1 + 6 * B_2(t) - B_2(t)^2`. -/
noncomputable def curvR2 (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (t : Finset ι) : ℚ :=
  1 + 6 * (auxB2 K hK t : ℚ) - (auxB2 K hK t : ℚ) ^ 2

/-- Definitional unfolding of `curvR2`. -/
lemma curvR2_def (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) (t : Finset ι) :
    curvR2 K hK t = 1 + 6 * (auxB2 K hK t : ℚ) - (auxB2 K hK t : ℚ) ^ 2 := rfl

/-- On any triangle `t ∈ F_2(K)`, `curvR2 K hK t = 1 + 6 * 3 - 3^2 = 10` (correcting the
preprint's `1 + 6·3 + 3^2 = 24`). -/
@[simp]
theorem curvR2_eq_ten {K : AbstractSimplicialComplex ι} {hK : K.faces.Finite}
    {t : Finset ι} (ht : t ∈ faceFinset K hK 2) : curvR2 K hK t = 10 := by
  rw [curvR2_def, auxB2_eq_three ht]
  norm_num

private lemma sum_auxA0_eq_two_mul_edges (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite) :
    (∑ x ∈ faceFinset K hK 0, (auxA0 K hK x : ℚ)) = 2 * ((faceFinset K hK 1).card : ℚ) := by
  classical
  have h1 : ∀ x ∈ faceFinset K hK 0,
      (auxA0 K hK x : ℚ) = ∑ e ∈ faceFinset K hK 1, if x ⊂ e then (1 : ℚ) else 0 := by
    intro x _
    rw [auxA0_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> norm_num
  have h2 : ∀ e ∈ faceFinset K hK 1,
      (∑ x ∈ faceFinset K hK 0, if x ⊂ e then (1 : ℚ) else 0) = 2 := by
    intro e he
    obtain ⟨heK, he2⟩ := mem_faceFinset_iff.mp he
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : ((faceFinset K hK 0).filter fun x ↦ x ⊂ e) = e.powersetCard 1 := by
      ext x
      simp only [Finset.mem_filter, mem_faceFinset_iff, Finset.mem_powersetCard]
      refine ⟨fun ⟨⟨_, hx1⟩, hsub⟩ ↦ ⟨hsub.1, hx1⟩, fun ⟨hsub, hx1⟩ ↦ ⟨⟨?_, hx1⟩, ?_⟩⟩
      · exact (K.isRelLowerSet_faces heK).2 hsub (Finset.card_pos.mp (by omega))
      · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [heq, he2] at hx1; omega⟩
    rw [hfilt, Finset.card_powersetCard, he2]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

private lemma sum_edge_sum_auxA0_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    (∑ e ∈ faceFinset K hK 1, ∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e),
        (auxA0 K hK x : ℚ)) =
      ∑ x ∈ faceFinset K hK 0, (auxA0 K hK x : ℚ) ^ 2 := by
  have hrew : ∀ e ∈ faceFinset K hK 1,
      (∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e), (auxA0 K hK x : ℚ)) =
        ∑ x ∈ faceFinset K hK 0, if x ⊆ e then (auxA0 K hK x : ℚ) else 0 := by
    intro e _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.card = 1 := (mem_faceFinset_iff.mp hx).2
  have hfeq : ((faceFinset K hK 1).filter (fun e ↦ x ⊆ e)).card = auxA0 K hK x := by
    classical
    rw [auxA0_def, Finset.filter_congr_decidable]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_faceFinset_iff]
    exact and_congr_right fun ⟨_, he2⟩ ↦
      ⟨fun h ↦ Finset.ssubset_iff_subset_ne.mpr ⟨h, fun heq ↦ by rw [← heq, hx1] at he2; omega⟩,
        fun h ↦ h.1⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfeq]
  ring

private lemma sum_trianglesContainingEdge_eq (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    (∑ e ∈ faceFinset K hK 1, ((trianglesContainingEdge K hK e).card : ℚ)) =
      3 * ((faceFinset K hK 2).card : ℚ) := by
  classical
  have h1 : ∀ e ∈ faceFinset K hK 1,
      ((trianglesContainingEdge K hK e).card : ℚ) =
        ∑ t ∈ faceFinset K hK 2, if e ⊆ t then (1 : ℚ) else 0 := by
    intro e _
    rw [trianglesContainingEdge_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> norm_num
  have h2 : ∀ t ∈ faceFinset K hK 2,
      (∑ e ∈ faceFinset K hK 1, if e ⊆ t then (1 : ℚ) else 0) = 3 := by
    intro t ht
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      auxB2_eq_card_filter_subset ht]
    norm_num
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

private lemma sum_ricF_edges_eq (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) :
    (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) =
      4 * ((faceFinset K hK 1).card : ℚ) + 9 * ((faceFinset K hK 2).card : ℚ) -
        ∑ x ∈ faceFinset K hK 0, (auxA0 K hK x : ℚ) ^ 2 := by
  classical
  have hterm : ∀ e ∈ faceFinset K hK 1,
      (ricF K hK e : ℚ) =
        4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
          ∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e), (auxA0 K hK x : ℚ) := by
    intro e he
    obtain ⟨heK, he2⟩ := mem_faceFinset_iff.mp he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hfilt : ((faceFinset K hK 0).filter fun x ↦ x ⊆ ({u, v} : Finset ι)) = {{u}, {v}} := by
      ext x
      simp only [Finset.mem_filter, mem_faceFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hx1⟩, hsub⟩
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hx1
        have hw : w ∈ ({u, v} : Finset ι) := hsub (Finset.mem_singleton_self w)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨⟨K.singleton_mem u, Finset.card_singleton u⟩, by simp⟩
        · exact ⟨⟨K.singleton_mem v, Finset.card_singleton v⟩, by simp⟩
    have hne : ({u} : Finset ι) ≠ {v} := fun h ↦ huv (Finset.singleton_injective h)
    rw [hfilt, Finset.sum_pair hne, auxA0_singleton, auxA0_singleton, ricF_eq K hK huv heK]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, sum_trianglesContainingEdge_eq, sum_edge_sum_auxA0_eq]
  ring

private lemma eulerChar_eq_two_dim_alternating (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (K.eulerChar : ℚ) =
      ((faceFinset K hK 0).card : ℚ) - ((faceFinset K hK 1).card : ℚ) +
        ((faceFinset K hK 2).card : ℚ) := by
  have he : K.eulerChar =
      ((faceFinset K hK 0).card : ℤ) - ((faceFinset K hK 1).card : ℤ) +
        ((faceFinset K hK 2).card : ℤ) := by
    rw [K.eulerChar_eq_sum_faceCount hK hdim]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      card_faceFinset_eq_faceCount]
    ring
  exact_mod_cast he

/-- **Combinatorial Gauss–Bonnet Theorem for 2-dimensional simplicial complexes** (repaired
`eq:Bloch-GaussBonnet`): for any finite `2`-dimensional abstract simplicial complex `K`,
`∑_{v ∈ F_0} R_0(v) - ∑_{e ∈ F_1} Ric_F(e) + ∑_{t ∈ F_2} R_2(t) = χ(K)`. -/
theorem combinatorial_gauss_bonnet (K : AbstractSimplicialComplex ι) (hK : K.faces.Finite)
    (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
        (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) +
        (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) =
      (K.eulerChar : ℚ) := by
  classical
  have hR0 :
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) =
        ((faceFinset K hK 0).card : ℚ) + 3 * ((faceFinset K hK 1).card : ℚ) -
          ∑ v ∈ faceFinset K hK 0, (auxA0 K hK v : ℚ) ^ 2 := by
    simp_rw [curvR0_def]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_auxA0_eq_two_mul_edges]
    ring
  have hR2 :
      (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 10 * ((faceFinset K hK 2).card : ℚ) := by
    rw [Finset.sum_congr rfl fun t ht ↦ curvR2_eq_ten ht, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hR0, sum_ricF_edges_eq, hR2, eulerChar_eq_two_dim_alternating K hK hdim]
  ring

/-- **Repaired combinatorial Forman–Gauss–Bonnet formula** (`eq:Bloch-GaussBonnet+` with edge sum
over `F_1` and triangle contribution `10 * |F_2|` replacing `+ 24`): over `[Fintype ι]`,
`χ(K) = ∑_{v ∈ F_0} (1 + (3/2) deg(v) - deg(v)^2) - ∑_{e ∈ F_1} Ric_F(e) + 10 * |F_2|`. -/
theorem combinatorial_gauss_bonnet_plus [Fintype ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (K.eulerChar : ℚ) =
      (∑ v : ι, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) - (vertexDegree K hK v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) +
        10 * ((faceFinset K hK 2).card : ℚ) := by
  classical
  have hgb := (combinatorial_gauss_bonnet K hK hdim).symm
  have hvsum :
      (∑ x ∈ faceFinset K hK 0, curvR0 K hK x) =
        ∑ v : ι, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) -
          (vertexDegree K hK v : ℚ) ^ 2) := by
    refine (Finset.sum_bij (fun (v : ι) _ ↦ ({v} : Finset ι))
      (fun v _ ↦ mem_faceFinset_iff.mpr ⟨K.singleton_mem v, Finset.card_singleton v⟩)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun x hx ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp (mem_faceFinset_iff.mp hx).2
        ⟨v, Finset.mem_univ _, hv.symm⟩)
      (fun v _ ↦ (curvR0_singleton K hK v).symm)).symm
  have hR2 :
      (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 10 * ((faceFinset K hK 2).card : ℚ) := by
    rw [Finset.sum_congr rfl fun t ht ↦ curvR2_eq_ten ht, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [hgb, hvsum, hR2]

/-- **Expanded combinatorial Gauss–Bonnet formula** (repaired `eq:Bloch-GaussBonnet+` and
`eq:Bloch-GaussBonnet++`), written explicitly in terms of vertex degrees, edge-triangle
incidences, and `+ 10 * |F_2|`. -/
theorem combinatorial_gauss_bonnet_expanded [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (K.eulerChar : ℚ) =
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
        (∑ e ∈ faceFinset K hK 1,
          (4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
            ∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e), (auxA0 K hK x : ℚ))) +
        10 * ((faceFinset K hK 2).card : ℚ) := by
  have hgb := (combinatorial_gauss_bonnet K hK hdim).symm
  have hR2 :
      (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 10 * ((faceFinset K hK 2).card : ℚ) := by
    rw [Finset.sum_congr rfl fun t ht ↦ curvR2_eq_ten ht, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  have hE :
      (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) =
        ∑ e ∈ faceFinset K hK 1,
          (4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
            ∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e), (auxA0 K hK x : ℚ)) := by
    rw [sum_ricF_edges_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, sum_trianglesContainingEdge_eq, sum_edge_sum_auxA0_eq]
    ring
  rw [hgb, hR2, hE]

/-- Vertex-indexed expanded combinatorial Gauss–Bonnet formula over `[Fintype ι]`, expressing
`curvR0` and edge endpoint degree sums directly via `vertexDegree K hK v`. -/
theorem combinatorial_gauss_bonnet_vertex [Fintype ι] (K : AbstractSimplicialComplex ι)
    (hK : K.faces.Finite) (hdim : ∀ σ ∈ K, σ.card ≤ 3) :
    (K.eulerChar : ℚ) =
      (∑ v : ι, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) - (vertexDegree K hK v : ℚ) ^ 2)) -
        (∑ e ∈ faceFinset K hK 1,
          (4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
            ∑ v ∈ e, (vertexDegree K hK v : ℚ))) +
        10 * ((faceFinset K hK 2).card : ℚ) := by
  classical
  have hvsum :
      (∑ x ∈ faceFinset K hK 0, curvR0 K hK x) =
        ∑ v : ι, (1 + (3 : ℚ) / 2 * (vertexDegree K hK v : ℚ) -
          (vertexDegree K hK v : ℚ) ^ 2) := by
    refine (Finset.sum_bij (fun (v : ι) _ ↦ ({v} : Finset ι))
      (fun v _ ↦ mem_faceFinset_iff.mpr ⟨K.singleton_mem v, Finset.card_singleton v⟩)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun x hx ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp (mem_faceFinset_iff.mp hx).2
        ⟨v, Finset.mem_univ _, hv.symm⟩)
      (fun v _ ↦ (curvR0_singleton K hK v).symm)).symm
  have hesum :
      (∑ e ∈ faceFinset K hK 1,
          (4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
            ∑ x ∈ (faceFinset K hK 0).filter (fun x ↦ x ⊆ e), (auxA0 K hK x : ℚ))) =
        ∑ e ∈ faceFinset K hK 1,
          (4 + 3 * ((trianglesContainingEdge K hK e).card : ℚ) -
            ∑ v ∈ e, (vertexDegree K hK v : ℚ)) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    symm
    refine Finset.sum_bij (fun (v : ι) _ ↦ ({v} : Finset ι))
      (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_faceFinset_iff.mpr
        ⟨K.singleton_mem v, Finset.card_singleton v⟩, Finset.singleton_subset_iff.mpr hv⟩)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h)
      (fun x hx ↦ by
        obtain ⟨hxF, hxe⟩ := Finset.mem_filter.mp hx
        obtain ⟨v, hvx⟩ := Finset.card_eq_one.mp (mem_faceFinset_iff.mp hxF).2
        rw [hvx] at hxe
        have hv : v ∈ e := Finset.singleton_subset_iff.mp hxe
        exact ⟨v, hv, hvx.symm⟩)
      (fun v _ ↦ by simp)
  rw [combinatorial_gauss_bonnet_expanded K hK hdim, hvsum, hesum]

end GaussBonnet

section NonVacuityWitnesses

/-- The full `2`-simplex `⊤` on `Fin 3` (`|F_0| = 3`, `|F_1| = 3`, `|F_2| = 1`, `χ = 1`)
satisfies the Gauss–Bonnet hypothesis bundle and `ricF = 3` on every edge. -/
theorem filledTriangle_gauss_bonnet_witness :
    let K := (⊤ : AbstractSimplicialComplex (Fin 3))
    let hK : K.faces.Finite := Set.toFinite _
    (∀ σ ∈ K, σ.card ≤ 3) ∧
      K.eulerChar = 1 ∧
      (faceFinset K hK 2).card = 1 ∧
      ricF K hK {0, 1} = 3 ∧
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
          (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) +
          (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 1 := by
  intro K hK
  have hdim : ∀ σ ∈ K, σ.card ≤ 3 := fun σ _ ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ σ
  have hgb := combinatorial_gauss_bonnet K hK hdim
  have hpre :
      K.toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.simplex Finset.univ := by
    ext σ
    change σ ∈ K ↔ σ ∈ PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 3))
    rw [TauCeti.AbstractSimplicialComplex.mem_top_iff, PreAbstractSimplicialComplex.mem_simplex]
    simp [Finset.subset_univ]
  have he : K.eulerChar = 1 := by
    rw [K.eulerChar_def, hpre, PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty]
  have hf2 : (faceFinset K hK 2).card = 1 := by
    rw [card_faceFinset_eq_faceCount, K.faceCount_def, hpre,
      PreAbstractSimplicialComplex.faceCount_simplex]
    norm_num
  have hdeg0 : vertexDegree K hK 0 = 2 := by
    simpa [K] using vertexDegree_top (0 : Fin 3)
  have hdeg1 : vertexDegree K hK 1 = 2 := by
    simpa [K] using vertexDegree_top (1 : Fin 3)
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ K :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)
  have htri : (trianglesContainingEdge K hK {0, 1}).card = 1 := by
    rw [card_trianglesContainingEdge_eq_commonNeighbors K hK
      (fun τ hτ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (Finset.card_pos.mp (by rw [hτ.card_eq]; omega))) (by decide) h01,
      AbstractSimplicialComplex.oneSkeleton_top]
    have hcn : (⊤ : SimpleGraph (Fin 3)).commonNeighbors 0 1 = {2} := by
      ext w
      fin_cases w <;> simp [SimpleGraph.mem_commonNeighbors]
    rw [hcn, Set.ncard_singleton]
  have hric : ricF K hK {0, 1} = 3 := by
    rw [ricF_eq K hK (by decide) h01, htri, hdeg0, hdeg1]
    norm_num
  refine ⟨hdim, he, hf2, hric, ?_⟩
  rw [hgb, he]
  norm_num

/-- The hollow tetrahedron `(⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2` (`|F_0| = 4`,
`|F_1| = 6`, `|F_2| = 4`, `χ = 2`, `deg = 3`, `ricF = 4`) satisfies `combinatorial_gauss_bonnet`.
-/
theorem hollowTetrahedron_gauss_bonnet_witness :
    let K := (⊤ : AbstractSimplicialComplex (Fin 4)).skeleton 2
    let hK : K.faces.Finite := Set.toFinite _
    (∀ σ ∈ K, σ.card ≤ 3) ∧
      K.eulerChar = 2 ∧
      (faceFinset K hK 0).card = 4 ∧
      (faceFinset K hK 1).card = 6 ∧
      (faceFinset K hK 2).card = 4 ∧
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
          (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) +
          (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 2 := by
  intro K hK
  have hdim : ∀ σ ∈ K, σ.card ≤ 3 := fun σ hσ ↦
    AbstractSimplicialComplex.card_le_three_of_mem_skeleton_two ⊤ hσ
  have hf0 : (faceFinset K hK 0).card = 4 := by
    rw [card_faceFinset_zero]
    simp
  have hf1 : (faceFinset K hK 1).card = 6 := by
    rw [card_faceFinset_eq_faceCount, AbstractSimplicialComplex.faceCount_def]
    have hfin : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        hK.toFinset.filter (fun σ ↦ σ.card = 2) := by
      ext σ
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter,
        Set.Finite.mem_toFinset]
      change σ.card = 2 ↔ σ ∈ K ∧ σ.card = 2
      refine ⟨fun hc ↦ ⟨?_, hc⟩, fun h ↦ h.2⟩
      exact AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.card_pos.mp (by omega)),
          by omega⟩
    rw [PreAbstractSimplicialComplex.faceCount_eq_card_filter hK 1, ← hfin,
      Finset.card_powersetCard]
    decide
  have hf2 : (faceFinset K hK 2).card = 4 := by
    rw [card_faceFinset_eq_faceCount, AbstractSimplicialComplex.faceCount_def]
    have hfin : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
        hK.toFinset.filter (fun σ ↦ σ.card = 3) := by
      ext σ
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter,
        Set.Finite.mem_toFinset]
      change σ.card = 3 ↔ σ ∈ K ∧ σ.card = 3
      refine ⟨fun hc ↦ ⟨?_, hc⟩, fun h ↦ h.2⟩
      exact AbstractSimplicialComplex.mem_skeleton.mpr
        ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.card_pos.mp (by omega)),
          by omega⟩
    rw [PreAbstractSimplicialComplex.faceCount_eq_card_filter hK 2, ← hfin,
      Finset.card_powersetCard]
    decide
  have he : K.eulerChar = 2 := by
    have hq := eulerChar_eq_two_dim_alternating K hK hdim
    rw [hf0, hf1, hf2] at hq
    exact_mod_cast hq
  have hgb := combinatorial_gauss_bonnet K hK hdim
  rw [he] at hgb
  exact ⟨hdim, he, hf0, hf1, hf2, by simpa using hgb⟩

/-- A triangulated square on `Fin 4` (two triangles `{0, 1, 2}` and `{0, 2, 3}` sharing the
diagonal `{0, 2}`) provides a non-regular `2`-complex witness (`deg 0 = 3`, `deg 1 = 2`,
`χ = 1`) satisfying `combinatorial_gauss_bonnet`. -/
theorem triangulatedSquare_gauss_bonnet_witness :
    let G : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let K := G.cliqueComplex
    let hK : K.faces.Finite := Set.toFinite _
    (∀ σ ∈ K, σ.card ≤ 3) ∧
      vertexDegree K hK 0 = 3 ∧
      vertexDegree K hK 1 = 2 ∧
      K.eulerChar = 1 ∧
      (∑ v ∈ faceFinset K hK 0, curvR0 K hK v) -
          (∑ e ∈ faceFinset K hK 1, (ricF K hK e : ℚ)) +
          (∑ t ∈ faceFinset K hK 2, curvR2 K hK t) = 1 := by
  intro G K hK
  have hdim : ∀ σ ∈ K, σ.card ≤ 3 := by
    intro σ hσ
    obtain ⟨_, hcl⟩ := SimpleGraph.mem_cliqueComplex_iff.mp hσ
    by_contra! hgt
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ σ := fun x _ ↦ by
      by_contra hnot
      have hle : σ.card ≤ (Finset.univ.erase x : Finset (Fin 4)).card :=
        Finset.card_le_card fun y hy ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hy), Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
      omega
    exact (hcl (hsub (Finset.mem_univ 1)) (hsub (Finset.mem_univ 3)) (by decide)).2
      (Or.inl ⟨rfl, rfl⟩)
  have hf0 : (faceFinset K hK 0).card = 4 := by
    rw [card_faceFinset_zero]
    simp
  have hF1 : faceFinset K hK 1 = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}} := by
    ext σ
    rw [mem_faceFinset_iff]
    change σ ∈ K ∧ σ.card = 2 ↔ σ ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}} :
      Finset (Finset (Fin 4)))
    rw [SimpleGraph.mem_cliqueComplex_iff]
    constructor
    · rintro ⟨⟨_, hcl⟩, hc⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      have hadj := hcl (Finset.mem_insert_self a {b})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
      fin_cases a <;> fin_cases b <;> dsimp only [G] at hadj <;>
        first | exact absurd rfl hab | exact absurd hadj (by decide) | decide
    · intro hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨⟨Finset.insert_nonempty _ _, fun a ha b hb hne ↦ ?_⟩, by decide⟩ <;>
        fin_cases a <;> fin_cases b <;> simp_all [G]
  have hf1 : (faceFinset K hK 1).card = 5 := by
    rw [hF1]
    decide
  have hdeg0 : vertexDegree K hK 0 = 3 := by
    rw [vertexDegree_def]
    have hfilt : ((faceFinset K hK 1).filter fun e ↦ (0 : Fin 4) ∈ e) =
        {{0, 1}, {0, 2}, {0, 3}} := by
      ext e
      rw [Finset.mem_filter, hF1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h0⟩ <;> simp at h0 ⊢
      · rintro (rfl | rfl | rfl) <;> refine ⟨?_, by simp⟩ <;> simp
    rw [(Finset.filter_congr_decidable _ _ _).trans hfilt]
    decide
  have hdeg1 : vertexDegree K hK 1 = 2 := by
    rw [vertexDegree_def]
    have hfilt : ((faceFinset K hK 1).filter fun e ↦ (1 : Fin 4) ∈ e) = {{0, 1}, {1, 2}} := by
      ext e
      rw [Finset.mem_filter, hF1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h1⟩ <;> simp at h1 ⊢
      · rintro (rfl | rfl) <;> refine ⟨?_, by simp⟩ <;> simp
    rw [(Finset.filter_congr_decidable _ _ _).trans hfilt]
    decide
  have hf2 : (faceFinset K hK 2).card = 2 := by
    rw [card_faceFinset_eq_faceCount, AbstractSimplicialComplex.faceCount_def,
      PreAbstractSimplicialComplex.faceCount_eq_card_filter hK 2]
    have hfilt : hK.toFinset.filter (fun σ ↦ σ.card = 3) = {{0, 1, 2}, {0, 2, 3}} := by
      ext σ
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      change σ ∈ K ∧ σ.card = 3 ↔ σ ∈ ({{0, 1, 2}, {0, 2, 3}} : Finset (Finset (Fin 4)))
      rw [SimpleGraph.mem_cliqueComplex_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hcl⟩, hc⟩
        have hn13 : ¬ (1 ∈ σ ∧ 3 ∈ σ) := fun ⟨h1, h3⟩ ↦
          (hcl h1 h3 (by decide)).2 (Or.inl ⟨rfl, rfl⟩)
        have hsub : σ ⊆ {0, 1, 2, 3} := fun x _ ↦ by fin_cases x <;> simp
        by_cases h1 : 1 ∈ σ
        · have h3 : 3 ∉ σ := fun h3 ↦ hn13 ⟨h1, h3⟩
          have hsub' : σ ⊆ {0, 1, 2} := fun x hx ↦ by
            fin_cases x <;> simp_all
          exact Or.inl (Finset.eq_of_subset_of_card_le hsub' (by rw [hc]; decide))
        · have hsub' : σ ⊆ {0, 2, 3} := fun x hx ↦ by
            fin_cases x <;> simp_all
          exact Or.inr (Finset.eq_of_subset_of_card_le hsub' (by rw [hc]; decide))
      · rintro (rfl | rfl) <;>
          refine ⟨⟨Finset.insert_nonempty _ _, fun a ha b hb hne ↦ ?_⟩, by decide⟩ <;>
          fin_cases a <;> fin_cases b <;> simp_all [G]
    rw [hfilt]
    decide
  have he : K.eulerChar = 1 := by
    have hq := eulerChar_eq_two_dim_alternating K hK hdim
    rw [hf0, hf1, hf2] at hq
    exact_mod_cast hq
  have hgb := combinatorial_gauss_bonnet K hK hdim
  rw [he] at hgb
  exact ⟨hdim, hdeg0, hdeg1, he, by simpa using hgb⟩

end NonVacuityWitnesses

end Papers.arxiv_2101_06429
