module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gemma Rosell-Tarragó, Albert Díaz-Guilera,
   "Quasi-symmetries in complex networks: a dynamical model approach", arXiv:2109.00413 (v1),
   https://arxiv.org/abs/2109.00413, DOI: https://doi.org/10.1093/comnet/cnab025. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Network Symmetries, Commutation Criteria, and Equitable Partitions

Formalizes Section 2, Subsection 2.1, and Appendix B of Rosell-Tarragó & Díaz-Guilera
(arXiv:2109.00413v1):
- Graph automorphisms (`G ≃g G`), permutation matrices (`Equiv.Perm.permMatrix R σ`), and the
  adjacency commutation criterion `A * P = P * A ↔ ∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)`.
- Automorphism orbits, fixed-point core `V₀`, symmetric motif partition, and the exact
  characterization `D * P = P * D ↔ ∀ i, d (σ i) = d i` for diagonal matrices commuting with
  permutation matrices (Appendix B), yielding `P * L = L * P` for every `σ : G ≃g G`.
- Equitable partitions, the orbit-induced equitable partition, and the Klickstein–Sorrentino
  quotient-graph feasibility and edge-count identities (Subsection 2.1).

## Main declarations

- `Papers.arxiv_2109_00413.SameOrbit`, `orbitSetoid`, `orbitOf`, `fixedCore`, `symmMotifNodes`
- `Papers.arxiv_2109_00413.adjMatrix_mul_permMatrix_eq_iff`,
  `Papers.arxiv_2109_00413.diagonal_mul_permMatrix_eq_iff`,
  `Papers.arxiv_2109_00413.degMatrix_mul_permMatrix`,
  `Papers.arxiv_2109_00413.lapMatrix_mul_permMatrix`
- `Papers.arxiv_2109_00413.EquitablePartition`, `orbitEquitablePartition`, and feasibility /
  edge-counting theorems (`two_dvd_partSize_mul_intraDeg`, `intraDeg_add_one_le_partSize`,
  `partSize_mul_weight_comm`, `weight_le_partSize`, `two_mul_edgeCard_eq_equitablePartition`)

## Source correspondence

- `sec:Symmetries` (Eqs. 1–3): `SameOrbit`, `orbitOf`, `fixedCore`, `symmMotifNodes`,
  `adjMatrix_mul_permMatrix_eq_iff`.
- `subsec:BuildingSymmetries` (Eqs. 4–8): `EquitablePartition`, `orbitEquitablePartition`,
  and the quotient feasibility / edge-count theorems.
- `ap:commute` (`proof:LaplacianCommutes`) & Eq. (11): `diagonal_mul_permMatrix_eq_iff`,
  `diagonal_commute_aut_of_orbit_const`, `degMatrix_mul_permMatrix`, `lapMatrix_mul_permMatrix`.

## Formalization Notes

- In Subsection 2.1, the inline edge-count expression writes `n_i s_i / s` in place of
  `n_i s_i / 2`; `two_mul_edgeCard_eq_equitablePartition` states the exact identity with factor `2`.
-/

public section

namespace Papers.arxiv_2109_00413

open Finset Matrix

section Orbits

variable {V : Type*} (G : SimpleGraph V)

/-- Two vertices `u` and `v` lie in the same orbit of `Aut(G)` when some graph automorphism
maps `u` to `v`. -/
def SameOrbit (u v : V) : Prop :=
  ∃ σ : G ≃g G, σ u = v

@[simp]
theorem sameOrbit_iff {u v : V} : SameOrbit G u v ↔ ∃ σ : G ≃g G, σ u = v :=
  Iff.rfl

theorem sameOrbit_refl (u : V) : SameOrbit G u u :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

theorem sameOrbit_symm {u v : V} (h : SameOrbit G u v) : SameOrbit G v u := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, σ.symm_apply_apply u⟩

theorem sameOrbit_trans {u v w : V} (huv : SameOrbit G u v) (hvw : SameOrbit G v w) :
    SameOrbit G u w := by
  obtain ⟨σ, rfl⟩ := huv
  obtain ⟨τ, rfl⟩ := hvw
  exact ⟨τ.comp σ, rfl⟩

/-- The `Aut(G)`-orbit equivalence relation on the vertex set of `G`. -/
def orbitSetoid : Setoid V where
  r := SameOrbit G
  iseqv := ⟨sameOrbit_refl G, @sameOrbit_symm V G, @sameOrbit_trans V G⟩

@[simp]
theorem orbitSetoid_rel {u v : V} : (orbitSetoid G).r u v ↔ SameOrbit G u v :=
  Iff.rfl

/-- The orbit of a vertex `u` under `Aut(G)`. -/
def orbitOf (u : V) : Set V :=
  {v : V | SameOrbit G u v}

@[simp]
theorem mem_orbitOf_iff {u v : V} : v ∈ orbitOf G u ↔ SameOrbit G u v :=
  Iff.rfl

theorem mem_orbitOf_self (u : V) : u ∈ orbitOf G u :=
  sameOrbit_refl G u

theorem orbitOf_eq_iff {u v : V} : orbitOf G u = orbitOf G v ↔ SameOrbit G u v := by
  constructor
  · intro h
    have hv : v ∈ orbitOf G u := h ▸ mem_orbitOf_self G v
    exact (mem_orbitOf_iff G).mp hv
  · intro huv
    ext w
    simp only [mem_orbitOf_iff]
    exact ⟨fun huw ↦ sameOrbit_trans G (sameOrbit_symm G huv) huw,
      fun hvw ↦ sameOrbit_trans G huv hvw⟩

/-- The asymmetric fixed-point core `V₀` of `G`: vertices fixed by every automorphism of `G`. -/
def fixedCore : Set V :=
  {v : V | ∀ σ : G ≃g G, σ v = v}

@[simp]
theorem mem_fixedCore_iff {v : V} : v ∈ fixedCore G ↔ ∀ σ : G ≃g G, σ v = v :=
  Iff.rfl

theorem mem_fixedCore_iff_orbitOf_eq_singleton {v : V} :
    v ∈ fixedCore G ↔ orbitOf G v = {v} := by
  constructor
  · intro hv
    ext w
    simp only [mem_orbitOf_iff, sameOrbit_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨σ, rfl⟩; exact hv σ, by rintro rfl; exact ⟨.refl, rfl⟩⟩
  · intro h σ
    have hmem : σ v ∈ orbitOf G v := ⟨σ, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    exact hmem

/-- The union of all nontrivial symmetric motifs `V \ V₀`. -/
def symmMotifNodes : Set V :=
  (fixedCore G)ᶜ

@[simp]
theorem mem_symmMotifNodes_iff {v : V} : v ∈ symmMotifNodes G ↔ ∃ σ : G ≃g G, σ v ≠ v := by
  simp [symmMotifNodes, mem_fixedCore_iff]

theorem fixedCore_disjoint_symmMotifNodes : Disjoint (fixedCore G) (symmMotifNodes G) :=
  disjoint_compl_right

theorem fixedCore_union_symmMotifNodes : fixedCore G ∪ symmMotifNodes G = Set.univ :=
  Set.union_compl_self (fixedCore G)

end Orbits

section MatrixCommutation

private lemma permMatrix_apply_eq {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) (i j : V) :
    Equiv.Perm.permMatrix R σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma mul_permMatrix_apply {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (M : Matrix V V R) (σ : Equiv.Perm V) (i j : V) :
    (M * Equiv.Perm.permMatrix R σ) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : V, M i k * Equiv.Perm.permMatrix R σ k j =
      ∑ k : V, if k = σ.symm j then M i k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMatrix_apply_eq]
    by_cases hk : k = σ.symm j
    · subst hk; simp
    · have hne : σ k ≠ j := fun heq ↦ hk (by rw [← heq, Equiv.symm_apply_apply])
      simp [hk, hne]
  rw [hsum, Finset.sum_ite_eq']
  simp

private lemma permMatrix_mul_apply {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : Equiv.Perm V) (M : Matrix V V R) (i j : V) :
    (Equiv.Perm.permMatrix R σ * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply]
  have hsum : ∑ k : V, Equiv.Perm.permMatrix R σ i k * M k j =
      ∑ k : V, if σ i = k then M k j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [permMatrix_apply_eq]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq]
  simp

/-- A permutation `σ` commutes with the adjacency matrix of `G` (over any nontrivial semiring `R`)
if and only if `σ` preserves adjacency (i.e., defines an automorphism of `G`). -/
theorem adjMatrix_mul_permMatrix_eq_iff {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NonAssocSemiring R] [Nontrivial R]
    (σ : Equiv.Perm V) :
    G.adjMatrix R * Equiv.Perm.permMatrix R σ = Equiv.Perm.permMatrix R σ * G.adjMatrix R ↔
      ∀ i j : V, G.Adj i j ↔ G.Adj (σ i) (σ j) := by
  constructor
  · intro h i j
    have hij := congrArg (fun M : Matrix V V R ↦ M i (σ j)) h
    rw [mul_permMatrix_apply, permMatrix_mul_apply, Equiv.symm_apply_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply] at hij
    by_cases h1 : G.Adj i j <;> by_cases h2 : G.Adj (σ i) (σ j)
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp only [h1, h2, ↓reduceIte] at hij
      exact False.elim (one_ne_zero hij)
    · simp only [h1, h2, ↓reduceIte] at hij
      exact False.elim (one_ne_zero hij.symm)
    · exact ⟨fun h' ↦ False.elim (h1 h'), fun h' ↦ False.elim (h2 h')⟩
  · intro h
    ext i j
    rw [mul_permMatrix_apply, permMatrix_mul_apply,
      SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    obtain ⟨k, rfl⟩ := σ.surjective j
    rw [Equiv.symm_apply_apply]
    by_cases hik : G.Adj i k
    · have hs : G.Adj (σ i) (σ k) := (h i k).mp hik
      simp [hik, hs]
    · have hs : ¬ G.Adj (σ i) (σ k) := fun h' ↦ hik ((h i k).mpr h')
      simp [hik, hs]

/-- For any graph automorphism `σ : G ≃g G`, `G.adjMatrix R` commutes with
`Equiv.Perm.permMatrix R σ.toEquiv`. -/
theorem adjMatrix_mul_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    G.adjMatrix R * Equiv.Perm.permMatrix R σ.toEquiv =
      Equiv.Perm.permMatrix R σ.toEquiv * G.adjMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  obtain ⟨k, rfl⟩ := σ.toEquiv.surjective j
  rw [Equiv.symm_apply_apply, RelIso.coe_fn_toEquiv]
  by_cases hik : G.Adj i k
  · have hs : G.Adj (σ i) (σ k) := σ.map_adj_iff.mpr hik
    simp [hik, hs]
  · have hs : ¬ G.Adj (σ i) (σ k) := fun h' ↦ hik (σ.map_adj_iff.mp h')
    simp [hik, hs]

/-- **Appendix B (`ap:commute`)**: a diagonal matrix `Matrix.diagonal m` commutes with the
permutation matrix `Equiv.Perm.permMatrix R σ` if and only if `m (σ i) = m i` for all `i`. -/
theorem diagonal_mul_permMatrix_eq_iff {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (m : V → R) (σ : Equiv.Perm V) :
    Matrix.diagonal m * Equiv.Perm.permMatrix R σ =
        Equiv.Perm.permMatrix R σ * Matrix.diagonal m ↔
      ∀ i : V, m (σ i) = m i := by
  constructor
  · intro h i
    have hi := congrArg (fun M : Matrix V V R ↦ M i (σ i)) h
    rw [mul_permMatrix_apply, permMatrix_mul_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hi
    exact hi.symm
  · intro h
    ext i j
    rw [mul_permMatrix_apply, permMatrix_mul_apply]
    by_cases hij : σ i = j
    · subst hij
      rw [Equiv.symm_apply_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact (h i).symm
    · have hne : i ≠ σ.symm j := fun heq ↦ hij (by rw [heq, Equiv.apply_symm_apply])
      rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hij]

/-- Any diagonal matrix whose diagonal entries are constant on every `Aut(G)`-orbit commutes
with the permutation matrix of every graph automorphism `σ : G ≃g G`. -/
theorem diagonal_commute_aut_of_orbit_const {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (G : SimpleGraph V) (m : V → R)
    (hm : ∀ u v : V, SameOrbit G u v → m u = m v) (σ : G ≃g G) :
    Matrix.diagonal m * Equiv.Perm.permMatrix R σ.toEquiv =
      Equiv.Perm.permMatrix R σ.toEquiv * Matrix.diagonal m :=
  (diagonal_mul_permMatrix_eq_iff m σ.toEquiv).mpr fun i ↦
    hm (σ i) i ⟨σ.symm, σ.symm_apply_apply i⟩

/-- Vertices in the same `Aut(G)`-orbit have equal degree. -/
theorem degree_eq_of_sameOrbit {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {u v : V}
    (h : SameOrbit G u v) : G.degree u = G.degree v := by
  obtain ⟨σ, rfl⟩ := h
  exact (σ.degree_eq u).symm

/-- The degree matrix `G.degMatrix R` commutes with `Equiv.Perm.permMatrix R σ.toEquiv` for
every `σ : G ≃g G`. -/
theorem degMatrix_mul_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NonAssocSemiring R] (σ : G ≃g G) :
    G.degMatrix R * Equiv.Perm.permMatrix R σ.toEquiv =
      Equiv.Perm.permMatrix R σ.toEquiv * G.degMatrix R :=
  diagonal_commute_aut_of_orbit_const G (fun v ↦ (G.degree v : R))
    (fun _ _ huv ↦ by rw [degree_eq_of_sameOrbit G huv]) σ

/-- The graph Laplacian `G.lapMatrix R` commutes with `Equiv.Perm.permMatrix R σ.toEquiv` for
every `σ : G ≃g G` (Eq. 11). -/
theorem lapMatrix_mul_permMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [NonAssocRing R] (σ : G ≃g G) :
    G.lapMatrix R * Equiv.Perm.permMatrix R σ.toEquiv =
      Equiv.Perm.permMatrix R σ.toEquiv * G.lapMatrix R := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mul, Matrix.mul_sub,
    degMatrix_mul_permMatrix G σ, adjMatrix_mul_permMatrix G σ]

end MatrixCommutation

section EquitablePartition

/-- An equitable partition of a finite simple graph `G` into nonempty clusters indexed by `ι`,
recording the cluster assignment `cluster : V → ι` and uniform cluster-to-cluster neighbor counts
`weight : ι → ι → ℕ` (Section 2.1). -/
structure EquitablePartition {V : Type*} (G : SimpleGraph V) (ι : Type*) where
  /-- Assignment of each vertex to its cluster index. -/
  cluster : V → ι
  /-- Every cluster index is inhabited by at least one vertex. -/
  surjective : Function.Surjective cluster
  /-- Uniform number of neighbors in cluster `j` for any vertex in cluster `i`. -/
  weight : ι → ι → ℕ
  /-- Every vertex in cluster `i` has exactly `weight i j` neighbors in cluster `j`. -/
  degree_cluster_eq :
    ∀ i j : ι, ∀ v : V, cluster v = i →
      ({w : V | G.Adj v w ∧ cluster w = j}).ncard = weight i j

namespace EquitablePartition

section API

variable {V ι : Type*} {G : SimpleGraph V} (P : EquitablePartition G ι)

/-- The set of vertices in cluster `i`. -/
def clusterSet (i : ι) : Set V :=
  {v : V | P.cluster v = i}

@[simp]
theorem mem_clusterSet {i : ι} {v : V} : v ∈ P.clusterSet i ↔ P.cluster v = i :=
  Iff.rfl

/-- The size `n_i` of cluster `i`. -/
noncomputable def partSize (i : ι) : ℕ :=
  (P.clusterSet i).ncard

theorem partSize_def (i : ι) : P.partSize i = (P.clusterSet i).ncard := by rfl

/-- Every cluster of an equitable partition is nonempty (`0 < n_i`). -/
theorem partSize_pos [Finite V] (i : ι) : 0 < P.partSize i := by
  obtain ⟨v, hv⟩ := P.surjective i
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, P.mem_clusterSet.mpr hv⟩

/-- The intra-cluster degree `s_i = f_{ii}` of cluster `i`. -/
def intraDeg (i : ι) : ℕ :=
  P.weight i i

theorem intraDeg_def (i : ι) : P.intraDeg i = P.weight i i := by rfl

/-- The total number of directed edges `m_{ij}` from cluster `i` to cluster `j`. -/
noncomputable def cutEdgeCount (i j : ι) : ℕ :=
  ({p : V × V | P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2}).ncard

theorem cutEdgeCount_def (i j : ι) :
    P.cutEdgeCount i j =
      ({p : V × V | P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2}).ncard := by
  rfl

/-- Feasibility identity (Eq. 7): `m_{ij} = n_i * f_{ij}`. -/
theorem partSize_mul_weight_eq_cutEdgeCount [Finite V] (i j : ι) :
    P.partSize i * P.weight i j = P.cutEdgeCount i j := by
  classical
  let _ := Fintype.ofFinite V
  rw [cutEdgeCount_def, partSize_def]
  have hncard_cluster :
      (P.clusterSet i).ncard = (Finset.univ.filter (· ∈ P.clusterSet i)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hncard_cut :
      ({p : V × V | P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2}).ncard =
        ((Finset.univ : Finset (V × V)).filter
          (fun p ↦ P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hncard_cluster, hncard_cut]
  have hsum :
      ((Finset.univ : Finset (V × V)).filter
          (fun p ↦ P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2)).card =
        ∑ v ∈ Finset.univ.filter (· ∈ P.clusterSet i), P.weight i j := by
    have hsplit :
        ((Finset.univ : Finset (V × V)).filter
            (fun p ↦ P.cluster p.1 = i ∧ P.cluster p.2 = j ∧ G.Adj p.1 p.2)).card =
          ∑ v ∈ Finset.univ.filter (· ∈ P.clusterSet i),
            (Finset.univ.filter (fun w : V ↦ G.Adj v w ∧ P.cluster w = j)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ P.clusterSet i
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hvi : P.cluster v = i := (mem_clusterSet P).mp hv
        simp [hvi, and_comm]
      · simp only [hv, ↓reduceIte]
        exact Finset.sum_eq_zero fun w _ ↦ by
          have hne : P.cluster v ≠ i := fun h ↦ hv ((mem_clusterSet P).mpr h)
          simp [hne]
    rw [hsplit]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : P.cluster v = i := by simpa [mem_clusterSet] using hv
    rw [← P.degree_cluster_eq i j v hv', ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  rw [hsum, Finset.sum_const, smul_eq_mul]

/-- Symmetry of cut edge counts: `m_{ij} = m_{ji}`. -/
theorem cutEdgeCount_symm (i j : ι) :
    P.cutEdgeCount i j = P.cutEdgeCount j i := by
  rw [cutEdgeCount_def, cutEdgeCount_def]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ ⟨(p.2, p.1), ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩)

/-- Feasibility identity (Eq. 7): `n_i * f_{ij} = n_j * f_{ji}`. -/
theorem partSize_mul_weight_comm [Finite V] (i j : ι) :
    P.partSize i * P.weight i j = P.partSize j * P.weight j i := by
  rw [partSize_mul_weight_eq_cutEdgeCount, partSize_mul_weight_eq_cutEdgeCount, cutEdgeCount_symm]

/-- Feasibility inequality (Eq. 8): `f_{ij} ≤ n_j`. -/
theorem weight_le_partSize [Finite V] (i j : ι) : P.weight i j ≤ P.partSize j := by
  obtain ⟨v, hv⟩ := P.surjective i
  rw [← P.degree_cluster_eq i j v hv, partSize_def]
  exact Set.ncard_le_ncard (fun w hw ↦ hw.2) (Set.toFinite _)

/-- Feasibility inequality (Eq. 6): `s_i + 1 ≤ n_i`. -/
theorem intraDeg_add_one_le_partSize [Finite V] (i : ι) : P.intraDeg i + 1 ≤ P.partSize i := by
  obtain ⟨v, hv⟩ := P.surjective i
  rw [intraDeg_def, ← P.degree_cluster_eq i i v hv, partSize_def]
  set s : Set V := {w : V | G.Adj v w ∧ P.cluster w = i}
  have hnot : v ∉ s := fun h ↦ G.loopless.irrefl v h.1
  have hsub : insert v s ⊆ P.clusterSet i := by
    intro w hw
    rcases hw with rfl | hw'
    · exact P.mem_clusterSet.mpr hv
    · exact P.mem_clusterSet.mpr hw'.2
  calc
    s.ncard + 1 = (insert v s).ncard := (Set.ncard_insert_of_notMem hnot (Set.toFinite s)).symm
    _ ≤ (P.clusterSet i).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Feasibility parity constraint (Eq. 6): `2 ∣ n_i * s_i`. -/
theorem two_dvd_partSize_mul_intraDeg [Finite V] (i : ι) : 2 ∣ P.partSize i * P.intraDeg i := by
  classical
  let _ := Fintype.ofFinite V
  let S := {v : V // P.cluster v = i}
  let H : SimpleGraph S := G.induce {v : V | P.cluster v = i}
  have hshake : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hdeg : ∀ v : S, H.degree v = P.intraDeg i := fun v ↦ by
    rw [← H.card_neighborFinset_eq_degree, intraDeg_def, ← P.degree_cluster_eq i i v.1 v.2]
    have hcard : ({w : V | G.Adj v.1 w ∧ P.cluster w = i}).ncard =
        (Finset.univ.filter fun w : V ↦ G.Adj v.1 w ∧ P.cluster w = i).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp
    rw [hcard]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)
    · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.induce_adj] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hw, w.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w, hw.2⟩, by simp [H, hw.1], rfl⟩
  have hcardS : Fintype.card S = P.partSize i := by
    rw [partSize_def, Set.ncard_def, ← Nat.card_eq_fintype_card]
    rfl
  rw [Finset.sum_congr rfl (fun v _ ↦ hdeg v), Finset.sum_const, Finset.card_univ, hcardS,
    smul_eq_mul] at hshake
  exact ⟨H.edgeFinset.card, hshake⟩

/-- Sum of cluster sizes equals the number of vertices of `G`. -/
theorem sum_partSize_eq_card [Finite V] [Fintype ι] :
    ∑ i : ι, P.partSize i = Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hpart (i : ι) : P.partSize i = (Finset.univ.filter (· ∈ P.clusterSet i)).card := by
    rw [partSize_def, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  simp_rw [hpart]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun v _ hvi hvj ↦
    hij (hvi.symm.trans hvj))]
  congr 1
  ext v
  simp

/-- Total edge-count identity for an equitable partition (correcting Subsection 2.1's `n_i s_i / s`
to the exact factor `2`): `∑ i, n_i * s_i + ∑ i, ∑ j ≠ i, m_{ij} = 2 * |E(G)|`. -/
theorem two_mul_edgeCard_eq_equitablePartition [Fintype V] [DecidableRel G.Adj]
    [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, P.partSize i * P.intraDeg i) +
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i), P.cutEdgeCount i j) =
      2 * G.edgeFinset.card := by
  classical
  have hshake := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hcut (i j : ι) :
      P.cutEdgeCount i j =
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ P.cluster v = i),
          (Finset.univ.filter (fun w : V ↦ G.Adj v w ∧ P.cluster w = j)).card := by
    rw [← P.partSize_mul_weight_eq_cutEdgeCount i j]
    have h1 : P.partSize i = (Finset.univ.filter (fun v : V ↦ P.cluster v = i)).card := by
      rw [partSize_def, ← Set.ncard_coe_finset]
      congr 1
      ext v
      simp
    rw [h1]
    have h2 :
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ P.cluster v = i),
            (Finset.univ.filter (fun w : V ↦ G.Adj v w ∧ P.cluster w = j)).card =
          ∑ _v ∈ Finset.univ.filter (fun v : V ↦ P.cluster v = i), P.weight i j := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' : P.cluster v = i := (Finset.mem_filter.mp hv).2
      rw [← P.degree_cluster_eq i j v hv', ← Set.ncard_coe_finset]
      congr 1
      ext w
      simp
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hdeg_split (v : V) :
      G.degree v = ∑ j : ι, (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ P.cluster w = j).card := by
    rw [← G.card_neighborFinset_eq_degree,
      ← Finset.card_biUnion (fun j₁ _ j₂ _ hj ↦ Finset.disjoint_filter.mpr fun w _ h1 h2 ↦
        hj (h1.2.symm.trans h2.2))]
    congr 1
    ext w
    simp
  have hsplit_all :
      (∑ v : V, G.degree v) =
        ∑ i : ι, ∑ j : ι, P.cutEdgeCount i j := by
    simp_rw [hdeg_split]
    rw [Finset.sum_comm]
    calc
      ∑ j : ι, ∑ v : V,
          (Finset.univ.filter fun w : V ↦ G.Adj v w ∧ P.cluster w = j).card
          = ∑ j : ι, ∑ i : ι, P.cutEdgeCount i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have huniv :
                (Finset.univ : Finset V) =
                  Finset.univ.biUnion
                    (fun i : ι ↦ Finset.univ.filter (fun v : V ↦ P.cluster v = i)) := by
              ext v; simp
            conv_lhs => enter [1]; rw [huniv]
            rw [Finset.sum_biUnion (fun i₁ _ i₂ _ hi ↦ Finset.disjoint_filter.mpr fun v _ h1 h2 ↦
              hi (h1.symm.trans h2))]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (hcut i j).symm
      _ = ∑ i : ι, ∑ j : ι, P.cutEdgeCount i j := Finset.sum_comm
  rw [← hshake, hsplit_all]
  have hrow (i : ι) :
      (∑ j : ι, P.cutEdgeCount i j) =
        P.partSize i * P.intraDeg i +
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ j ≠ i), P.cutEdgeCount i j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      intraDeg_def, P.partSize_mul_weight_eq_cutEdgeCount i i]
    congr 1
    refine Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  simp_rw [hrow, Finset.sum_add_distrib]

end API

end EquitablePartition

/-- Every finite graph's `Aut(G)`-orbits form an equitable partition indexed by
`Quotient (orbitSetoid G)`. -/
noncomputable def orbitEquitablePartition {V : Type*} (G : SimpleGraph V) :
    EquitablePartition G (Quotient (orbitSetoid G)) where
  cluster := Quotient.mk (orbitSetoid G)
  surjective := Quotient.mk_surjective
  weight i j :=
    ({w : V | G.Adj i.out w ∧ Quotient.mk (orbitSetoid G) w = j}).ncard
  degree_cluster_eq i j v hv := by
    have huv : SameOrbit G v i.out := by
      have hmk : Quotient.mk (orbitSetoid G) v = Quotient.mk (orbitSetoid G) i.out := by
        rw [hv, Quotient.out_eq]
      exact Quotient.exact hmk
    obtain ⟨σ, hσ⟩ := huv
    refine Set.ncard_congr (fun w _ ↦ σ w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun w' hw' ↦ ?_)
    · refine ⟨?_, ?_⟩
      · rw [← hσ]
        exact σ.map_adj_iff.mpr hw.1
      · rw [← hw.2]
        exact Quotient.sound ⟨σ.symm, σ.symm_apply_apply w⟩
    · refine ⟨σ.symm w', ⟨?_, ?_⟩, σ.apply_symm_apply w'⟩
      · have h1 : G.Adj (σ v) (σ (σ.symm w')) := by
          rw [hσ, σ.apply_symm_apply]
          exact hw'.1
        exact σ.map_adj_iff.mp h1
      · rw [← hw'.2]
        exact Quotient.sound ⟨σ, σ.apply_symm_apply w'⟩

end EquitablePartition

end Papers.arxiv_2109_00413
