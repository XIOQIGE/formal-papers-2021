module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preliminaries: Degree Moments, Adjacency Matrix, and Eigenvalues of Hypergraphs

This module formalizes Section 2 (Preliminaries) combinatorial and adjacency-spectrum foundations
of Cardoso, Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs*
(`arXiv:2106.07042v1`), built on `Hypergraph V` under standard Lean axioms.

## Main declarations

- **Structural & degree invariants (`Hypergraph`)**:
  `coRank`, `completeUniformOn`, `completeUniform`, `HasIsolatedEdges`, `avgDegree`,
  `zagrebIndex`, `setDegree`, `sum_setDegree_pair_eq`, `coRank_sub_one_mul_degree_le_sum_setDegree`,
  `sum_setDegree_le_maxRank_sub_one_mul_degree`.
- **Adjacency matrix, eigenvalues, determinant & spectral radius (`Hypergraph`)**:
  `adjMatrixInt`, `adjMatrix`, `vecSum`, `mulVec_adjMatrix_apply`, `charpolyInt`, `charpoly`,
  `adjEigenvalues`, `sum_adjEigenvalues_eq_zero`, `sum_adjEigenvalues_sq_eq`, `adjDet`,
  `maxEigenvalue`, `quadForm_le_maxEigenvalue_mul_sum_sq`, `adjSpectralRadius`,
  `adjSpectralRadius_eq_maxEigenvalue`, `isIntegral_adjEigenvalues`,
  `isIntegral_of_eval_charpoly_eq_zero`, `exists_int_of_eval_charpoly_rat_eq_zero`.

## Source correspondence

Corresponds to `Energia_hipergrafos.tex`:
- Section 2 (lines 111–136): co-rank, complete `k`-graphs, average degree, set degree
  `d(α)`, adjacency matrix `A(H)`, characteristic polynomial `P_A(λ)`, ordered eigenvalues
  `λ_1(A) ≥ ⋯ ≥ λ_n(A)`, spectral radius `ρ(A)`, and `(A(H) x)_u = ∑_{e ∈ E_[u]} x(e \ {u})`.
- Remark 4.5 (lines 380–382): algebraic integrality and integrality of rational eigenvalues
  from the monic integer characteristic polynomial.
- Section 7, Definition 7.1 (lines 721–723): Zagreb index `Z(H) = ∑_{v ∈ V(H)} d(v)^2`.
-/

public section

namespace Papers.arxiv_2106_07042

open _root_.Hypergraph
open scoped _root_.Hypergraph Finset Polynomial Matrix

namespace Hypergraph

/-! ### 1. Co-rank, Complete Uniform Hypergraphs, Isolated Edges, Average Degree & Zagreb Index -/

section CombinatorialInvariants

variable {V W : Type*}

/-- The *co-rank* of a hypergraph `H`: the infimum `sInf (Set.ncard '' E(H))` of the natural
cardinalities of its hyperedges (`0` when `E(H) = ∅`). -/
@[expose] noncomputable def coRank (H : Hypergraph V) : ℕ :=
  sInf (Set.ncard '' E(H))

/-- Definitional unfolding of `Hypergraph.coRank`. -/
lemma coRank_def (H : Hypergraph V) : (coRank H) = sInf (Set.ncard '' E(H)) := rfl
@[simp] theorem bot_coRank : (coRank (⊥ : Hypergraph V)) = 0 := by simp [coRank_def]
@[simp] theorem trivialOn_coRank (s : Set V) : (coRank (trivialOn s)) = 0 := by simp [coRank_def]

/-- Every edgeless hypergraph has co-rank `0`. -/
theorem coRank_eq_zero_of_edgeSet_eq_empty {H : Hypergraph V} (h : E(H) = ∅) :
    (coRank H) = 0 := by simp [coRank_def, h]

/-- Every hyperedge `e ∈ E(H)` has cardinality at least `H.coRank`. -/
theorem coRank_le_of_mem {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) : (coRank H) ≤ e.ncard :=
  Nat.sInf_le (Set.mem_image_of_mem Set.ncard he)

/-- If `E(H)` is nonempty and every hyperedge has cardinality at least `k`, then `k ≤ H.coRank`. -/
theorem le_coRank_of_forall {H : Hypergraph V} {k : ℕ} (hne : E(H).Nonempty)
    (hk : ∀ e ∈ E(H), k ≤ e.ncard) : k ≤ (coRank H) := by
  rw [coRank_def]; refine le_csInf (hne.image Set.ncard) ?_; rintro _ ⟨e, he, rfl⟩; exact hk e he

/-- In a hypergraph with finitely many hyperedges, `H.coRank ≤ H.maxRank`. -/
theorem coRank_le_maxRank {H : Hypergraph V} (hE : E(H).Finite) : (coRank H) ≤ H.maxRank := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · simp [coRank_def, maxRank_def, hemp]
  · exact ((coRank_le_of_mem (H := H)) he).trans (H.le_maxRank_of_mem hE he)

/-- Every nonempty `r`-uniform hypergraph has co-rank `r`. -/
theorem IsUniform.coRank_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : (coRank H) = r := by
  refine le_antisymm ?_ ((le_coRank_of_forall (H := H)) hne fun e he ↦ (hu.ncard_eq he).ge)
  obtain ⟨e, he⟩ := hne; exact ((coRank_le_of_mem (H := H)) he).trans_eq (hu.ncard_eq he)

/-- The *complete `k`-uniform hypergraph* on a vertex set `s : Set V`, whose hyperedges are all
finite subsets of `s` of cardinality `k`. -/
@[expose] def completeUniformOn (s : Set V) (k : ℕ) : Hypergraph V where
  vertexSet := s
  edgeSet := {e | e ⊆ s ∧ e.Finite ∧ e.ncard = k}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

lemma completeUniformOn_def (s : Set V) (k : ℕ) :
    completeUniformOn s k = ⟨s, {e | e ⊆ s ∧ e.Finite ∧ e.ncard = k}, fun _ he ↦ he.1⟩ := rfl
@[simp] theorem completeUniformOn_vertexSet (s : Set V) (k : ℕ) :
    V(completeUniformOn s k) = s := rfl
@[simp, grind =] theorem mem_completeUniformOn_edgeSet_iff {s : Set V} {k : ℕ} {e : Set V} :
    e ∈ E(completeUniformOn s k) ↔ e ⊆ s ∧ e.Finite ∧ e.ncard = k := Iff.rfl

/-- `completeUniformOn s k` is `k`-uniform. -/
theorem isUniform_completeUniformOn (s : Set V) (k : ℕ) :
    (completeUniformOn s k).IsUniform k := fun _ he ↦ ⟨he.2.1, he.2.2⟩

/-- The *complete `k`-graph* `K_n^[k]` on `Fin n` (`V = Set.univ`). -/
@[expose] def completeUniform (n k : ℕ) : Hypergraph (Fin n) := completeUniformOn Set.univ k
lemma completeUniform_def (n k : ℕ) : completeUniform n k = completeUniformOn Set.univ k := rfl
@[simp] theorem completeUniform_vertexSet (n k : ℕ) : V(completeUniform n k) = Set.univ := rfl
@[simp] theorem completeUniform_order (n k : ℕ) : (completeUniform n k).order = n := by
  simp [order_def, completeUniform_def]
@[simp, grind =] theorem mem_completeUniform_edgeSet_iff {n k : ℕ} {e : Set (Fin n)} :
    e ∈ E(completeUniform n k) ↔ e.ncard = k := by simp [completeUniform_def, Set.toFinite e]

/-- `completeUniform n k` is `k`-uniform. -/
theorem isUniform_completeUniform (n k : ℕ) :
    (completeUniform n k).IsUniform k := isUniform_completeUniformOn Set.univ k

/-- A hypergraph `H` *has isolated edges* if any two distinct hyperedges in `E(H)` are disjoint. -/
@[expose]
def HasIsolatedEdges (H : Hypergraph V) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ E(H) → ∀ ⦃e₂⦄, e₂ ∈ E(H) → e₁ ≠ e₂ → Disjoint e₁ e₂
lemma hasIsolatedEdges_def (H : Hypergraph V) :
    (HasIsolatedEdges H) ↔ ∀ ⦃e₁⦄, e₁ ∈ E(H) → ∀ ⦃e₂⦄, e₂ ∈ E(H) → e₁ ≠ e₂ → Disjoint e₁ e₂ :=
      Iff.rfl
@[grind =] theorem hasIsolatedEdges_iff {H : Hypergraph V} :
    (HasIsolatedEdges H) ↔ ∀ ⦃e₁⦄, e₁ ∈ E(H) → ∀ ⦃e₂⦄, e₂ ∈ E(H) → e₁ ≠ e₂ → Disjoint e₁ e₂ :=
      Iff.rfl
@[simp] theorem bot_hasIsolatedEdges : (HasIsolatedEdges (⊥ : Hypergraph V)) := by
  simp [hasIsolatedEdges_def]
@[simp] theorem trivialOn_hasIsolatedEdges (s : Set V) : (HasIsolatedEdges (trivialOn s)) := by
  simp [hasIsolatedEdges_def]

/-- Every hypergraph with isolated edges is linear. -/
theorem HasIsolatedEdges.isLinear {H : Hypergraph V} (h : (HasIsolatedEdges H)) : H.IsLinear := by
  rw [isLinear_def]; intro e₁ he₁ e₂ he₂ hne x hx _ _
  exact False.elim ((Set.disjoint_left.mp (h he₁ he₂ hne)) hx.1 hx.2)

/-- The *average degree* `d(H) = (1 / |V(H)|) ∑_{v ∈ V(H)} d(v)` of a hypergraph `H`. -/
@[expose] noncomputable def avgDegree (H : Hypergraph V) : ℝ :=
  (∑ᶠ v ∈ V(H), (H.degree v : ℝ)) / (H.order : ℝ)

lemma avgDegree_def (H : Hypergraph V) :
    (avgDegree H) = (∑ᶠ v ∈ V(H), (H.degree v : ℝ)) / (H.order : ℝ) := rfl
@[simp] theorem bot_avgDegree : (avgDegree (⊥ : Hypergraph V)) = 0 := by simp [avgDegree_def]
@[simp] theorem trivialOn_avgDegree (s : Set V) : (avgDegree (trivialOn s)) = 0 := by
  simp [avgDegree_def]

/-- Average degree `H.avgDegree` is nonnegative. -/
theorem avgDegree_nonneg (H : Hypergraph V) : 0 ≤ (avgDegree H) := by
  rw [avgDegree_def]; rcases V(H).finite_or_infinite with hV | hinf
  · rw [finsum_mem_eq_finite_toFinset_sum _ hV]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp [order_def, hinf.ncard]

/-- On a finite vertex set `V(H)`, `H.avgDegree` is `(∑_{v ∈ V(H)} d(v)) / |V(H)|`. -/
theorem avgDegree_eq_sum_div {H : Hypergraph V} (hV : V(H).Finite) :
    (avgDegree H) = (∑ v ∈ hV.toFinset, (H.degree v : ℝ)) / (H.order : ℝ) := by
  rw [avgDegree_def, finsum_mem_eq_finite_toFinset_sum _ hV]

/-- On a finite nonempty vertex set `V(H)`, `|V(H)| * H.avgDegree = ∑_{v ∈ V(H)} d(v)`. -/
theorem order_mul_avgDegree {H : Hypergraph V} (hV : V(H).Finite) (hne : V(H).Nonempty) :
    (H.order : ℝ) * (avgDegree H) = ∑ v ∈ hV.toFinset, (H.degree v : ℝ) := by
  have hpos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr hne
  rw [(avgDegree_eq_sum_div (H := H)) hV, mul_div_cancel₀ _ hpos.ne']

/-- Every finite nonempty `d`-regular hypergraph has average degree `d`. -/
theorem IsRegularOfDegree.avgDegree_eq {H : Hypergraph V} {d : ℕ} (hV : V(H).Finite)
    (hne : V(H).Nonempty) (hreg : H.IsRegularOfDegree d) : (avgDegree H) = (d : ℝ) := by
  have hpos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr hne
  rw [(avgDegree_eq_sum_div (H := H)) hV, Finset.sum_congr rfl fun v hv ↦ by
    rw [hreg v (hV.mem_toFinset.mp hv)], Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card V(H) hV, ← order_def, mul_div_cancel_left₀ _ hpos.ne']

/-- The *Zagreb index* `Z(H) = ∑_{v ∈ V(H)} d(v)^2` of a hypergraph `H`. -/
@[expose] noncomputable def zagrebIndex (H : Hypergraph V) : ℕ := ∑ᶠ v ∈ V(H), H.degree v ^ 2
lemma zagrebIndex_def (H : Hypergraph V) : (zagrebIndex H) = ∑ᶠ v ∈ V(H), H.degree v ^ 2 := rfl
@[simp] theorem bot_zagrebIndex : (zagrebIndex (⊥ : Hypergraph V)) = 0 := by simp [zagrebIndex_def]
@[simp] theorem trivialOn_zagrebIndex (s : Set V) : (zagrebIndex (trivialOn s)) = 0 := by
  simp [zagrebIndex_def]

/-- On a finite vertex set `V(H)`, `H.zagrebIndex = ∑_{v ∈ V(H)} d(v)^2`. -/
theorem zagrebIndex_eq_sum {H : Hypergraph V} (hV : V(H).Finite) :
    (zagrebIndex H) = ∑ v ∈ hV.toFinset, H.degree v ^ 2 := by
  rw [zagrebIndex_def, finsum_mem_eq_finite_toFinset_sum _ hV]

/-- On a finite hypergraph with nonempty hyperedges, `H.zagrebIndex = 0 ↔ E(H) = ∅`. -/
theorem zagrebIndex_eq_zero_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : (zagrebIndex H) = 0 ↔ E(H) = ∅ := by
  rw [(zagrebIndex_eq_sum (H := H)) hV, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_, fun h v _ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hne e he
    have hvV : v ∈ hV.toFinset := hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hv)
    exact pow_ne_zero 2 (H.degree_pos_of_mem_edge hV he hv).ne' (h v hvV)
  · simp [show H.degree v = 0 by simp [degree_def, incEdges_def, h]]

/-- Every finite `d`-regular hypergraph has Zagreb index `H.order * d ^ 2`. -/
theorem IsRegularOfDegree.zagrebIndex_eq {H : Hypergraph V} {d : ℕ} (hV : V(H).Finite)
    (hreg : H.IsRegularOfDegree d) : (zagrebIndex H) = H.order * d ^ 2 := by
  rw [(zagrebIndex_eq_sum (H := H)) hV, Finset.sum_congr rfl fun v hv ↦ by
    rw [hreg v (hV.mem_toFinset.mp hv)], Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card V(H) hV, ← order_def]

/-! ### 2. Set Degree `d(α)` and Vertex-Codegree Handshaking Identities -/

/-- The *degree of a vertex subset* `s : Set V` in `H`: the number of hyperedges `e ∈ E(H)`
containing all vertices of `s`. -/
@[expose] noncomputable def setDegree (H : Hypergraph V) (s : Set V) : ℕ := {e ∈ E(H) | s ⊆ e}.ncard
lemma setDegree_def (H : Hypergraph V) (s : Set V) :
    (setDegree H) s = {e ∈ E(H) | s ⊆ e}.ncard := rfl
@[simp] theorem bot_setDegree (s : Set V) : (setDegree (⊥ : Hypergraph V)) s = 0 := by
  simp [setDegree_def]
@[simp] theorem trivialOn_setDegree (t s : Set V) : (setDegree (trivialOn t)) s = 0 := by
  simp [setDegree_def]
@[simp] theorem setDegree_singleton (H : Hypergraph V) (v : V) :
    (setDegree H) {v} = H.degree v := by simp [setDegree_def, degree_def, incEdges_def]

/-- Pair degree `H.setDegree {u, v}` is symmetric in `u` and `v`. -/
theorem setDegree_pair_comm (H : Hypergraph V) (u v : V) :
    (setDegree H) {u, v} = (setDegree H) {v, u} := by rw [Set.pair_comm]

/-- When `V(H)` is finite, the set of hyperedges containing `s` is finite. -/
theorem finite_edges_superset {H : Hypergraph V} (hV : V(H).Finite) (s : Set V) :
    {e ∈ E(H) | s ⊆ e}.Finite :=
  (H.finite_edgeSet_of_finite_vertexSet hV).subset fun _ h ↦ h.1

/-- On a finite vertex set `V(H)`, `H.setDegree` is antitone with respect to set inclusion. -/
theorem setDegree_mono_anti {H : Hypergraph V} (hV : V(H).Finite) {s₁ s₂ : Set V}
    (hsub : s₁ ⊆ s₂) : (setDegree H) s₂ ≤ (setDegree H) s₁ :=
  Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, hsub.trans h.2⟩) ((finite_edges_superset (H := H)) hV s₁)

/-- On a finite vertex set `V(H)`, `H.setDegree {u, v} ≤ H.degree u`. -/
theorem setDegree_pair_le_degree_left {H : Hypergraph V} (hV : V(H).Finite) (u v : V) :
    (setDegree H) {u, v} ≤ H.degree u :=
  setDegree_singleton H u ▸ (setDegree_mono_anti (H :=
    H)) hV (Set.singleton_subset_iff.mpr (by simp))

/-- Every subset has `setDegree` zero in an edgeless hypergraph. -/
theorem setDegree_eq_zero_of_edgeSet_eq_empty {H : Hypergraph V} (h : E(H) = ∅) (s : Set V) :
    (setDegree H) s = 0 := by simp [setDegree_def, h]

/-- Double-counting identity for off-diagonal pair degrees at a vertex `v ∈ V(H)`:
`∑_{w ∈ V(H), w ≠ v} d({v, w}) = ∑_{e ∈ E_[v]} (|e| - 1)`. -/
theorem sum_setDegree_pair_eq {H : Hypergraph V} (hV : V(H).Finite) (v : V) :
    (by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ v), (setDegree H) {v, w}) =
      ∑ e ∈ (H.finite_incEdges hV v).toFinset, (e.ncard - 1) := by
  classical
  let Wf := hV.toFinset.filter (· ≠ v)
  let Ef := (H.finite_incEdges hV v).toFinset
  have hL : ∀ w ∈ Wf, (setDegree H) {v, w} = ∑ e ∈ Ef, if w ∈ e then 1 else 0 := fun w _ ↦ by
    have hset : {e ∈ E(H) | {v, w} ⊆ e} = ↑(Ef.filter (w ∈ ·)) := by
      ext e
      simp only [Set.mem_sep_iff, Finset.mem_coe, Finset.mem_filter, Ef,
        Set.Finite.mem_toFinset, mem_incEdges_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      tauto
    rw [setDegree_def, hset, Set.ncard_coe_finset, Finset.card_filter]
  have hR : ∀ e ∈ Ef, e.ncard - 1 = ∑ w ∈ Wf, if w ∈ e then 1 else 0 := fun e he ↦ by
    have he_mem : e ∈ H.incEdges v := (H.finite_incEdges hV v).mem_toFinset.mp he
    have he_fin : e.Finite := H.finite_of_mem_edgeSet hV he_mem.1
    have hsub : (e \ {v}).Finite := he_fin.sdiff
    have heq : hsub.toFinset = Wf.filter (· ∈ e) := by
      ext w
      simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff, Wf,
        Finset.mem_filter]
      exact ⟨fun ⟨hwe, hwv⟩ ↦ ⟨⟨H.mem_vertexSet_of_mem_edgeSet he_mem.1 hwe, hwv⟩, hwe⟩,
        fun ⟨⟨_, hwv⟩, hwe⟩ ↦ ⟨hwe, hwv⟩⟩
    have hcard : (e \ {v}).ncard = e.ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem he_mem.2
    rw [← hcard, Set.ncard_eq_toFinset_card _ hsub, heq, Finset.card_filter]
  change ∑ w ∈ Wf, (setDegree H) {v, w} = ∑ e ∈ Ef, (e.ncard - 1)
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

/-- Lower bound `(s - 1) d(v) ≤ ∑_{w ≠ v} d({v, w})` at every vertex `v`. -/
theorem coRank_sub_one_mul_degree_le_sum_setDegree {H : Hypergraph V} (hV : V(H).Finite)
    (v : V) :
    ((coRank H) - 1) * H.degree v ≤
      by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ v), (setDegree H) {v, w} := by
  classical
  rw [Hypergraph.sum_setDegree_pair_eq hV v]
  have hdeg : H.degree v = #(H.finite_incEdges hV v).toFinset := by
    rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v)]
  rw [hdeg, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have heE : e ∈ E(H) := ((H.finite_incEdges hV v).mem_toFinset.mp he).1
  exact Nat.sub_le_sub_right ((coRank_le_of_mem (H := H)) heE) 1

/-- Upper bound `∑_{w ≠ v} d({v, w}) ≤ (r - 1) d(v)` at every vertex `v`. -/
theorem sum_setDegree_le_maxRank_sub_one_mul_degree {H : Hypergraph V} (hV : V(H).Finite)
    (v : V) :
    (by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ v), (setDegree H) {v, w}) ≤
      (H.maxRank - 1) * H.degree v := by
  classical
  rw [Hypergraph.sum_setDegree_pair_eq hV v]
  have hdeg : H.degree v = #(H.finite_incEdges hV v).toFinset := by
    rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v)]
  rw [hdeg, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have heE : e ∈ E(H) := ((H.finite_incEdges hV v).mem_toFinset.mp he).1
  exact Nat.sub_le_sub_right (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) heE) 1

/-- In an `r`-uniform hypergraph (`1 ≤ r`), `∑_{w ≠ v} d({v, w}) = (r - 1) d(v)`. -/
theorem IsUniform.sum_setDegree_pair_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hV : V(H).Finite) (v : V) :
    (by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ v), (setDegree H) {v, w}) =
      (r - 1) * H.degree v := by
  classical
  rw [Hypergraph.sum_setDegree_pair_eq hV v]
  have hdeg : H.degree v = #(H.finite_incEdges hV v).toFinset := by
    rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV v)]
  rw [Finset.sum_congr rfl fun e he ↦ by
    rw [hu.ncard_eq (((H.finite_incEdges hV v).mem_toFinset.mp he).1)],
    Finset.sum_const, smul_eq_mul, mul_comm, ← hdeg]

end CombinatorialInvariants

/-! ### 3. Adjacency Matrix, Eigenvalues, Spectral Radius, Determinant & Energy of `Hypergraph` -/

section AdjacencySpectrum

variable {V W : Type*}

/-- The integer adjacency matrix `A_ℤ(H) : Matrix V(H) V(H) ℤ` of a hypergraph `H`, with `0` on the
diagonal and `(H.setDegree {i, j} : ℤ)` off the diagonal. -/
@[expose] noncomputable def adjMatrixInt (H : Hypergraph V) : Matrix V(H) V(H) ℤ :=
  Matrix.of fun i j ↦
    by classical exact if (i : V) = (j : V) then 0 else ((setDegree H) {(i : V), (j : V)} : ℤ)

lemma adjMatrixInt_def (H : Hypergraph V) :
    (adjMatrixInt H) = Matrix.of fun i j ↦
      by classical exact if (i : V) = (j : V) then 0 else ((setDegree H) {(i : V), (j : V)} : ℤ) :=
  rfl

/-- The real *adjacency matrix* `A(H) : Matrix V(H) V(H) ℝ` of a hypergraph `H`, with `a_{ii} = 0`
and `a_{ij} = d({i, j})` for `i ≠ j`. -/
@[expose] noncomputable def adjMatrix (H : Hypergraph V) : Matrix V(H) V(H) ℝ :=
  Matrix.of fun i j ↦
    by classical exact if (i : V) = (j : V) then 0 else ((setDegree H) {(i : V), (j : V)} : ℝ)

lemma adjMatrix_def (H : Hypergraph V) :
    (adjMatrix H) = Matrix.of fun i j ↦
      by classical exact if (i : V) = (j : V) then 0 else ((setDegree H) {(i : V), (j : V)} : ℝ) :=
  rfl
theorem adjMatrix_apply (H : Hypergraph V) (i j : V(H)) :
    (adjMatrix H) i j =
      by classical exact if (i : V) = (j : V) then 0 else ((setDegree H) {(i : V), (j : V)} : ℝ) :=
  rfl
@[simp, grind =] theorem adjMatrix_apply_self (H : Hypergraph V) (i : V(H)) :
    (adjMatrix H) i i = 0 := by classical simp [adjMatrix_apply]

/-- Off-diagonal entry `H.adjMatrix i j` (`i ≠ j`) equals `H.setDegree {i, j}`. -/
theorem adjMatrix_apply_of_ne (H : Hypergraph V) {i j : V(H)} (hij : i ≠ j) :
    (adjMatrix H) i j = ((setDegree H) {(i : V), (j : V)} : ℝ) := by
  have hval : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h)
  classical simp [adjMatrix_apply, hval]

/-- Every entry of `H.adjMatrix` is nonnegative. -/
theorem adjMatrix_apply_nonneg (H : Hypergraph V) (i j : V(H)) : 0 ≤ (adjMatrix H) i j := by
  classical
  rw [adjMatrix_apply]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]

/-- `H.adjMatrix` is the cast of the integer matrix `H.adjMatrixInt` to `ℝ`. -/
theorem adjMatrix_eq_map_adjMatrixInt (H : Hypergraph V) :
    (adjMatrix H) = (adjMatrixInt H).map (Int.castRingHom ℝ) := by
  ext i j; classical
  simp only [adjMatrix_def, adjMatrixInt_def, Matrix.map_apply, Matrix.of_apply,
    Int.coe_castRingHom]
  split_ifs <;> simp

/-- `H.adjMatrix` is symmetric. -/
theorem isSymm_adjMatrix (H : Hypergraph V) : (adjMatrix H).IsSymm := by
  ext i j; classical
  simp only [Matrix.transpose_apply, adjMatrix_apply]
  by_cases hij : (i : V) = (j : V)
  · simp [hij]
  · simp [hij, Ne.symm hij, (setDegree_pair_comm H)]

/-- `H.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix (H : Hypergraph V) : (adjMatrix H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_adjMatrix H)
@[simp] theorem trace_adjMatrix (H : Hypergraph V) [Fintype V(H)] : (adjMatrix H).trace = 0 := by
  simp [Matrix.trace]

/-- An edgeless hypergraph has zero adjacency matrix. -/
theorem adjMatrix_eq_zero_of_edgeSet_eq_empty {H : Hypergraph V} (h : E(H) = ∅) :
    (adjMatrix H) = 0 := by
  ext i j; classical
  rw [adjMatrix_apply, Matrix.zero_apply]; split_ifs
  · rfl
  · simp [(setDegree_eq_zero_of_edgeSet_eq_empty (H := H)) h]

/-- Subset coordinate sum `x(α) = ∑_{w ∈ V(H), w ∈ α} x_w` for a vector `x : V(H) → ℝ`. -/
@[expose] noncomputable def vecSum (H : Hypergraph V) (s : Set V) (x : V(H) → ℝ) : ℝ :=
  ∑ᶠ w : V(H), by classical exact if (w : V) ∈ s then x w else 0
lemma vecSum_def (H : Hypergraph V) (s : Set V) (x : V(H) → ℝ) :
    (vecSum H) s x = ∑ᶠ w : V(H), by classical exact if (w : V) ∈ s then x w else 0 := rfl

/-- On `[Fintype V(H)]`, `H.vecSum s x` expands as a finite sum over `V(H)`. -/
theorem vecSum_eq_sum_fintype (H : Hypergraph V) [Fintype V(H)] (s : Set V) (x : V(H) → ℝ) :
    (vecSum H) s x = ∑ w : V(H), by classical exact if (w : V) ∈ s then x w else 0 := by
  rw [vecSum_def, finsum_eq_sum_of_fintype]

/-- Removing a vertex `u ∈ s` from `s` subtracts `x u` from `H.vecSum s x`. -/
theorem vecSum_diff_singleton {H : Hypergraph V} (hV : V(H).Finite) {s : Set V} {u : V(H)}
    (hu : (u : V) ∈ s) (x : V(H) → ℝ) :
    (vecSum H) (s \ {(u : V)}) x = (vecSum H) s x - x u := by
  classical
  let _ : Fintype V(H) := hV.fintype
  rw [(vecSum_eq_sum_fintype H), (vecSum_eq_sum_fintype H)]
  have hsplit : ∀ w : V(H), (if (w : V) ∈ s then x w else 0) =
      (if (w : V) ∈ s \ {(u : V)} then x w else 0) + (if w = u then x w else 0) := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; simp [hu]
    · simp [hwu, show (w : V) ≠ (u : V) from fun h ↦ hwu (Subtype.ext h)]
  rw [Finset.sum_congr rfl fun w _ ↦ hsplit w, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- Incidence-sum expansion of `(A(H) *ᵥ x)_u = ∑_{e ∈ E_[u]} x(e \ {u})`. -/
theorem mulVec_adjMatrix_apply {H : Hypergraph V} (hV : V(H).Finite) [Fintype V(H)]
    (x : V(H) → ℝ) (u : V(H)) :
    ((adjMatrix H) *ᵥ x) u =
      ∑ e ∈ (H.finite_incEdges hV u.1).toFinset, (vecSum H) (e \ {(u : V)}) x := by
  classical
  let Ef := (H.finite_incEdges hV u.1).toFinset
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ w : V(H),
      (adjMatrix H) u w * x w = ∑ e ∈ Ef, if (w : V) ∈ e \ {(u : V)} then x w else 0 := fun w ↦ by
    by_cases hwu : w = u
    · subst hwu; simp
    · have hne : u ≠ w := Ne.symm hwu
      have hval : (w : V) ≠ (u : V) := fun h ↦ hwu (Subtype.ext h)
      rw [(adjMatrix_apply_of_ne H) hne]
      have hset : {e ∈ E(H) | {(u : V), (w : V)} ⊆ e} = ↑(Ef.filter ((w : V) ∈ ·)) := by
        ext e
        simp only [Set.mem_sep_iff, Finset.mem_coe, Finset.mem_filter, Ef,
          Set.Finite.mem_toFinset, mem_incEdges_iff, Set.insert_subset_iff,
          Set.singleton_subset_iff]
        tauto
      have hdeg : (setDegree H) {(u : V), (w : V)} = #(Ef.filter ((w : V) ∈ ·)) := by
        rw [setDegree_def, hset, Set.ncard_coe_finset]
      rw [hdeg, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [hval]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [(vecSum_eq_sum_fintype H) (e \ {(u : V)}) x]
  exact Finset.sum_congr rfl fun w _ ↦ by congr

/-- Monic integer characteristic polynomial `P_{A}(X) ∈ ℤ[X]` of `H.adjMatrixInt` when `V(H)` is
finite (`1` when `V(H)` is infinite). -/
@[expose] noncomputable def charpolyInt (H : Hypergraph V) : ℤ[X] :=
  @dite _ V(H).Finite (Classical.dec _)
    (fun hV ↦ @Matrix.charpoly ℤ _ V(H) (Classical.decEq V(H)) hV.fintype (adjMatrixInt H))
    (fun _ ↦ 1)

lemma charpolyInt_def (H : Hypergraph V) :
    (charpolyInt H) = @dite _ V(H).Finite (Classical.dec _)
      (fun hV ↦ @Matrix.charpoly ℤ _ V(H) (Classical.decEq V(H)) hV.fintype (adjMatrixInt H))
      (fun _ ↦ 1) := rfl

/-- On `[Fintype V(H)]`, `H.charpolyInt` equals `H.adjMatrixInt.charpoly`. -/
theorem charpolyInt_eq_adjMatrixInt_charpoly (H : Hypergraph V) [Fintype V(H)] [DecidableEq V(H)] :
    (charpolyInt H) = (adjMatrixInt H).charpoly := by
  rw [charpolyInt_def, dite_eq_left (Set.toFinite V(H))]
  exact congrArg₂ (fun d f ↦ @Matrix.charpoly ℤ _ V(H) d f (adjMatrixInt H))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- `H.charpolyInt` is monic. -/
theorem monic_charpolyInt (H : Hypergraph V) : (charpolyInt H).Monic := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(charpolyInt_eq_adjMatrixInt_charpoly H)]; exact Matrix.charpoly_monic _
  · rw [charpolyInt_def, dite_eq_right hV]; exact Polynomial.monic_one

/-- Monic real *characteristic polynomial* `P_A(λ) = det(λ I - A(H)) ∈ ℝ[X]` of a hypergraph `H`
(`1` when `V(H)` is infinite). -/
@[expose] noncomputable def charpoly (H : Hypergraph V) : ℝ[X] :=
  @dite _ V(H).Finite (Classical.dec _)
    (fun hV ↦ @Matrix.charpoly ℝ _ V(H) (Classical.decEq V(H)) hV.fintype (adjMatrix H))
    (fun _ ↦ 1)
lemma charpoly_def (H : Hypergraph V) :
    (charpoly H) = @dite _ V(H).Finite (Classical.dec _)
      (fun hV ↦ @Matrix.charpoly ℝ _ V(H) (Classical.decEq V(H)) hV.fintype (adjMatrix H))
      (fun _ ↦ 1) := rfl

/-- On `[Fintype V(H)]`, `H.charpoly` equals `H.adjMatrix.charpoly`. -/
theorem charpoly_eq_adjMatrix_charpoly (H : Hypergraph V) [Fintype V(H)] [DecidableEq V(H)] :
    (charpoly H) = (adjMatrix H).charpoly := by
  rw [charpoly_def, dite_eq_left (Set.toFinite V(H))]
  exact congrArg₂ (fun d f ↦ @Matrix.charpoly ℝ _ V(H) d f (adjMatrix H))
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- `H.charpoly` is the image of `H.charpolyInt` under `ℤ →+* ℝ`. -/
theorem charpoly_eq_map_charpolyInt (H : Hypergraph V) :
    (charpoly H) = (charpolyInt H).map (Int.castRingHom ℝ) := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(charpoly_eq_adjMatrix_charpoly H), (charpolyInt_eq_adjMatrixInt_charpoly H),
      (adjMatrix_eq_map_adjMatrixInt H), Matrix.charpoly_map]
  · rw [charpoly_def, charpolyInt_def, dite_eq_right hV, dite_eq_right hV]; simp

/-- `H.charpoly` is monic. -/
theorem monic_charpoly (H : Hypergraph V) : (charpoly H).Monic :=
  (charpoly_eq_map_charpolyInt H) ▸ (monic_charpolyInt H).map (Int.castRingHom ℝ)

@[simp] theorem natDegree_charpoly (H : Hypergraph V) : (charpoly H).natDegree = H.order := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(charpoly_eq_adjMatrix_charpoly H), Matrix.charpoly_natDegree_eq_dim, order_def,
      Set.ncard_eq_toFinset_card V(H) hV]
    exact Fintype.card_of_finset' _ fun _ ↦ hV.mem_toFinset
  · have hinf : V(H).Infinite := hV
    rw [charpoly_def, dite_eq_right hV, Polynomial.natDegree_one, order_def, hinf.ncard]

/-- Every real root of `H.charpoly` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_of_eval_charpoly_eq_zero {H : Hypergraph V} {μ : ℝ}
    (hμ : (charpoly H).eval μ = 0) : IsIntegral ℤ μ := by
  refine ⟨(charpolyInt H), (monic_charpolyInt H), ?_⟩
  rw [show algebraMap ℤ ℝ = Int.castRingHom ℝ from RingHom.ext fun _ ↦ rfl,
    ← Polynomial.eval_map, ← (charpoly_eq_map_charpolyInt H), hμ]

/-- Every rational eigenvalue of `H` (`H.charpoly.eval (q : ℝ) = 0`) is an integer. -/
theorem exists_int_of_eval_charpoly_rat_eq_zero {H : Hypergraph V} {q : ℚ}
    (hq : (charpoly H).eval (q : ℝ) = 0) : ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z, hz⟩ := ((isIntegral_of_eval_charpoly_eq_zero (H :=
    H)) hq).mem_range_ratCast_iff.mp ⟨q, rfl⟩
  exact ⟨z, Rat.cast_injective (by simpa using hz)⟩

/-- On `[Fintype V(H)]`, `Fintype.card V(H)` equals `H.order`. -/
lemma card_vertexSet_eq_order {H : Hypergraph V} (hV : V(H).Finite) [Fintype V(H)] :
    Fintype.card V(H) = H.order := by
  rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]
  exact Fintype.card_of_finset' _ fun _ ↦ hV.mem_toFinset

/-- Ordered real *adjacency eigenvalues* `λ_1(H) ≥ ⋯ ≥ λ_n(H)` of a hypergraph `H`, indexed by
`Fin H.order` (`0` when `V(H)` is infinite, in which case `H.order = 0`). -/
@[expose] noncomputable def adjEigenvalues (H : Hypergraph V) : Fin H.order → ℝ :=
  @dite _ V(H).Finite (Classical.dec _)
    (fun hV ↦ by
      classical
      let _ : Fintype V(H) := hV.fintype
      exact (isHermitian_adjMatrix H).eigenvalues₀ ∘ finCongr (card_vertexSet_eq_order hV).symm)
    (fun hV i ↦ False.elim (Nat.not_lt_zero i.1 (by
      have hinf : V(H).Infinite := hV
      simpa [order_def, hinf.ncard] using i.2)))

lemma adjEigenvalues_def (H : Hypergraph V) :
    (adjEigenvalues H) = @dite _ V(H).Finite (Classical.dec _)
      (fun hV ↦ by
        classical
        let _ : Fintype V(H) := hV.fintype
        exact (isHermitian_adjMatrix H).eigenvalues₀ ∘ finCongr (card_vertexSet_eq_order hV).symm)
      (fun hV i ↦ False.elim (Nat.not_lt_zero i.1 (by
        have hinf : V(H).Infinite := hV
        simpa [order_def, hinf.ncard] using i.2))) := rfl

/-- Expresses `H.adjEigenvalues` via `H.isHermitian_adjMatrix.eigenvalues₀` on `[Fintype V(H)]`. -/
theorem adjEigenvalues_eq_eigenvalues₀ (H : Hypergraph V) [instF : Fintype V(H)] [DecidableEq V(H)]
    (i : Fin H.order) :
    (adjEigenvalues H) i =
      (isHermitian_adjMatrix H).eigenvalues₀
        (finCongr (card_vertexSet_eq_order (Set.toFinite V(H))).symm i) := by
  have hV : V(H).Finite := Set.toFinite V(H)
  rw [adjEigenvalues_def, dite_eq_left hV]
  cases Subsingleton.elim hV.fintype instF; dsimp only [Function.comp_apply]; congr

/-- Product over `H.adjEigenvalues` agrees with the product over `eigenvalues` on `V(H)`. -/
theorem prod_adjEigenvalues_eq (H : Hypergraph V) {M : Type*} [CommMonoid M]
    [Fintype V(H)] [DecidableEq V(H)] (f : ℝ → M) :
    ∏ i : Fin H.order, f ((adjEigenvalues H) i) =
      ∏ v : V(H), f ((isHermitian_adjMatrix H).eigenvalues v) := by
  have h1 : ∏ i : Fin H.order, f ((adjEigenvalues H) i) =
      ∏ j : Fin (Fintype.card V(H)), f ((isHermitian_adjMatrix H).eigenvalues₀ j) :=
    Fintype.prod_equiv (finCongr (card_vertexSet_eq_order (Set.toFinite V(H))).symm) _ _
      fun i ↦ by rw [(adjEigenvalues_eq_eigenvalues₀ H)]
  have h2 : ∏ v : V(H), f ((isHermitian_adjMatrix H).eigenvalues v) =
      ∏ j : Fin (Fintype.card V(H)), f ((isHermitian_adjMatrix H).eigenvalues₀ j) :=
    Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))).symm _ _
      fun _ ↦ rfl
  exact h1.trans h2.symm

/-- Sum over `H.adjEigenvalues` agrees with the sum over `eigenvalues` on `V(H)`. -/
theorem sum_adjEigenvalues_eq (H : Hypergraph V) {M : Type*} [AddCommMonoid M]
    [Fintype V(H)] [DecidableEq V(H)] (f : ℝ → M) :
    ∑ i : Fin H.order, f ((adjEigenvalues H) i) =
      ∑ v : V(H), f ((isHermitian_adjMatrix H).eigenvalues v) := by
  have h1 : ∑ i : Fin H.order, f ((adjEigenvalues H) i) =
      ∑ j : Fin (Fintype.card V(H)), f ((isHermitian_adjMatrix H).eigenvalues₀ j) :=
    Fintype.sum_equiv (finCongr (card_vertexSet_eq_order (Set.toFinite V(H))).symm) _ _
      fun i ↦ by rw [(adjEigenvalues_eq_eigenvalues₀ H)]
  have h2 : ∑ v : V(H), f ((isHermitian_adjMatrix H).eigenvalues v) =
      ∑ j : Fin (Fintype.card V(H)), f ((isHermitian_adjMatrix H).eigenvalues₀ j) :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))).symm _ _
      fun _ ↦ rfl
  exact h1.trans h2.symm

/-- `H.adjEigenvalues` is antitone (`λ_1(H) ≥ ⋯ ≥ λ_n(H)`). -/
theorem adjEigenvalues_antitone (H : Hypergraph V) : Antitone (adjEigenvalues H) := by
  intro i j hij; by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(adjEigenvalues_eq_eigenvalues₀ H), (adjEigenvalues_eq_eigenvalues₀ H)]
    exact (isHermitian_adjMatrix H).eigenvalues₀_antitone (by simpa using hij)
  · have hinf : V(H).Infinite := hV
    exact False.elim (Nat.not_lt_zero i.1 (by simpa [order_def, hinf.ncard] using i.2))

/-- Factorization of `H.charpoly` into linear factors over `H.adjEigenvalues`. -/
theorem charpoly_eq_prod_adjEigenvalues (H : Hypergraph V) :
    (charpoly H) = ∏ i : Fin H.order, (Polynomial.X - Polynomial.C ((adjEigenvalues H) i)) := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(charpoly_eq_adjMatrix_charpoly H), (isHermitian_adjMatrix H).charpoly_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      ((prod_adjEigenvalues_eq H) fun t ↦ Polynomial.X - Polynomial.C t).symm
  · have hinf : V(H).Infinite := hV
    have h0 : H.order = 0 := by rw [order_def, hinf.ncard]
    rw [charpoly_def, dite_eq_right hV]
    have hempty : IsEmpty (Fin H.order) := by rw [h0]; infer_instance
    exact (Finset.prod_eq_one fun i _ ↦ False.elim (hempty.false i)).symm

/-- The root multiset of `H.charpoly` equals the multiset of `H.adjEigenvalues`. -/
theorem roots_charpoly_eq_adjEigenvalues (H : Hypergraph V) :
    (charpoly H).roots = Multiset.map (adjEigenvalues H) Finset.univ.val := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(charpoly_eq_adjMatrix_charpoly H), (isHermitian_adjMatrix
      H).roots_charpoly_eq_eigenvalues₀]
    have hval : (Finset.univ : Finset (Fin (Fintype.card V(H)))).val =
        Multiset.map (finCongr (card_vertexSet_eq_order hV).symm) Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv (finCongr (card_vertexSet_eq_order hV).symm)).symm
    rw [hval, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ ((adjEigenvalues_eq_eigenvalues₀ H) i).symm
  · have hinf : V(H).Infinite := hV
    have h0 : H.order = 0 := by rw [order_def, hinf.ncard]
    rw [charpoly_def, dite_eq_right hV, Polynomial.roots_one]
    have hempty : IsEmpty (Fin H.order) := by rw [h0]; infer_instance
    simp

@[simp, grind =]
theorem eval_charpoly_adjEigenvalues (H : Hypergraph V) (i : Fin H.order) :
    (charpoly H).eval ((adjEigenvalues H) i) = 0 := by
  rw [(charpoly_eq_prod_adjEigenvalues H), Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every adjacency eigenvalue `H.adjEigenvalues i` of `H` is an algebraic integer. -/
theorem isIntegral_adjEigenvalues (H : Hypergraph V) (i : Fin H.order) :
    IsIntegral ℤ ((adjEigenvalues H) i) :=
  (isIntegral_of_eval_charpoly_eq_zero (H := H)) ((eval_charpoly_adjEigenvalues H) i)

/-- The sum of all adjacency eigenvalues of `H` is `0`. -/
@[simp]
theorem sum_adjEigenvalues_eq_zero (H : Hypergraph V) :
    ∑ i : Fin H.order, (adjEigenvalues H) i = 0 := by
  by_cases hV : V(H).Finite
  · classical
    let _ : Fintype V(H) := hV.fintype
    have hsum := (sum_adjEigenvalues_eq H) fun t ↦ t
    rw [hsum]
    simpa [(trace_adjMatrix H)] using (isHermitian_adjMatrix H).trace_eq_sum_eigenvalues.symm
  · have hinf : V(H).Infinite := hV
    have h0 : H.order = 0 := by rw [order_def, hinf.ncard]
    have hempty : IsEmpty (Fin H.order) := by rw [h0]; infer_instance
    exact Finset.sum_eq_zero fun i _ ↦ False.elim (hempty.false i)

/-- Second spectral moment: `∑_{i=1}^n λ_i^2 = ∑_{u, w ∈ V(H), u ≠ w} d({u, w})^2`. -/
theorem sum_adjEigenvalues_sq_eq {H : Hypergraph V} (hV : V(H).Finite) :
    ∑ i : Fin H.order, (adjEigenvalues H) i ^ 2 =
      by classical exact
        ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), ((setDegree H) {u, w} : ℝ) ^ 2 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  have htr : ((adjMatrix H) ^ 2).trace = ∑ v : V(H), (isHermitian_adjMatrix H).eigenvalues v ^ 2 :=
    by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (isHermitian_adjMatrix H).trace_pow_eq_sum_eigenvalues_pow 2
  have hsum := (sum_adjEigenvalues_eq H) fun t ↦ t ^ 2
  rw [hsum, ← htr, sq, Matrix.trace]
  have hdiag : ∀ u : V(H), ((adjMatrix H) * (adjMatrix H)).diag u =
      ∑ w : V(H), (adjMatrix H) u w * (adjMatrix H) w u := fun u ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun u _ ↦ hdiag u]
  have hbij : hV.toFinset =
      (Finset.univ : Finset V(H)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x; simp
  rw [hbij, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.filter_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwu : (w : V) = (u : V)
  · have hwueq : w = u := Subtype.ext hwu
    subst hwueq; simp
  · have hne : u ≠ w := fun h ↦ hwu (congrArg Subtype.val h).symm
    rw [ite_eq_left hwu, (adjMatrix_apply_of_ne H) hne, (adjMatrix_apply_of_ne H) hne.symm,
      (setDegree_pair_comm H) (w : V) (u : V), sq]

/-- The *determinant* `det A(H)` of the adjacency matrix of `H` (`1` when `V(H)` is infinite). -/
@[expose] noncomputable def adjDet (H : Hypergraph V) : ℝ :=
  ∏ i : Fin H.order, (adjEigenvalues H) i

lemma adjDet_def (H : Hypergraph V) : (adjDet H) = ∏ i : Fin H.order, (adjEigenvalues H) i := rfl

/-- On `[Fintype V(H)]`, `H.adjDet` equals `H.adjMatrix.det`. -/
theorem adjDet_eq_det_adjMatrix (H : Hypergraph V) [Fintype V(H)] [DecidableEq V(H)] :
    (adjDet H) = (adjMatrix H).det := by
  rw [adjDet_def, (prod_adjEigenvalues_eq H) fun t ↦ t,
    (isHermitian_adjMatrix H).det_eq_prod_eigenvalues]; simp

/-- The largest eigenvalue `λ_1(H)` of `A(H)` (`0` when `H.order = 0`). -/
@[expose] noncomputable def maxEigenvalue (H : Hypergraph V) : ℝ :=
  if h : 0 < H.order then (adjEigenvalues H) ⟨0, h⟩ else 0
lemma maxEigenvalue_def (H : Hypergraph V) :
    (maxEigenvalue H) = if h : 0 < H.order then (adjEigenvalues H) ⟨0, h⟩ else 0 := rfl

/-- When `0 < H.order`, `H.maxEigenvalue` equals `H.adjEigenvalues ⟨0, h⟩`. -/
theorem maxEigenvalue_eq_adjEigenvalues_zero {H : Hypergraph V} (h : 0 < H.order) :
    (maxEigenvalue H) = (adjEigenvalues H) ⟨0, h⟩ := dite_eq_left h

/-- Every adjacency eigenvalue `H.adjEigenvalues i` is at most `H.maxEigenvalue`. -/
theorem adjEigenvalues_le_maxEigenvalue {H : Hypergraph V} (i : Fin H.order) :
    (adjEigenvalues H) i ≤ (maxEigenvalue H) := by
  rw [(maxEigenvalue_eq_adjEigenvalues_zero (H := H)) (Nat.zero_lt_of_lt i.2)]
  exact (adjEigenvalues_antitone H) (Nat.zero_le i.1)

/-- `H.maxEigenvalue` is nonnegative. -/
theorem maxEigenvalue_nonneg (H : Hypergraph V) : 0 ≤ (maxEigenvalue H) := by
  rw [maxEigenvalue_def]; split_ifs with h
  · by_contra hneg; push Not at hneg
    have hle : ∑ i : Fin H.order, (adjEigenvalues H) i ≤
        ∑ _i : Fin H.order, (adjEigenvalues H) ⟨0, h⟩ :=
      Finset.sum_le_sum fun i _ ↦ (adjEigenvalues_antitone H) (Nat.zero_le i.1)
    have hconst : ∑ _i : Fin H.order, (adjEigenvalues H) ⟨0, h⟩ < 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr h) hneg
    exact lt_irrefl 0 ((sum_adjEigenvalues_eq_zero H) ▸ hle.trans_lt hconst)
  · exact le_rfl

/-- Rayleigh quotient upper bound for `H.adjMatrix`: for every `x : V(H) → ℝ`,
`x ⬝ᵥ (H.adjMatrix *ᵥ x) ≤ H.maxEigenvalue * ∑ u : V(H), x u ^ 2`. -/
theorem quadForm_le_maxEigenvalue_mul_sum_sq (H : Hypergraph V) [Fintype V(H)]
    (x : V(H) → ℝ) :
    x ⬝ᵥ ((adjMatrix H) *ᵥ x) ≤ (maxEigenvalue H) * ∑ u : V(H), x u ^ 2 := by
  classical
  have hV : V(H).Finite := Set.toFinite V(H)
  let w : EuclideanSpace ℝ V(H) := WithLp.toLp 2 x
  let b := (isHermitian_adjMatrix H).eigenvectorBasis
  let c : V(H) → ℝ := fun u ↦ inner ℝ (b u) w
  have hw_repr : ∑ u : V(H), c u • b u = w := b.sum_repr' w
  have hdot : x ⬝ᵥ ((adjMatrix H) *ᵥ x) = inner ℝ w ((adjMatrix H).toEuclideanLin w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
  have hquad : inner ℝ w ((adjMatrix H).toEuclideanLin w) =
      ∑ u : V(H), (isHermitian_adjMatrix H).eigenvalues u * c u ^ 2 := by
    conv_lhs => rw [← hw_repr]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      (isHermitian_adjMatrix H).inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hc_sum : ∑ u : V(H), c u ^ 2 = ∑ u : V(H), x u ^ 2 := by
    have hparseval := b.repr.norm_map w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at hparseval
    have hsq := congrArg (· ^ 2) hparseval
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, c, w,
      WithLp.ofLp_toLp] using hsq
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
  rw [hdot, hquad, ← hc_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hev : (isHermitian_adjMatrix H).eigenvalues u =
      (adjEigenvalues H) (finCongr (card_vertexSet_eq_order hV) (e.symm u)) := by
    rw [(adjEigenvalues_eq_eigenvalues₀ H), finCongr_apply, finCongr_apply,
      Fin.cast_cast, Fin.cast_eq_self]
    rfl
  rw [hev]
  exact (adjEigenvalues_le_maxEigenvalue (H := H)) _

/-- The *spectral radius* `ρ(A(H)) = max_i |λ_i(H)|` of the adjacency matrix of `H` (`0` when
`H.order = 0`). -/
@[expose] noncomputable def adjSpectralRadius (H : Hypergraph V) : ℝ := ‖(adjEigenvalues H)‖
lemma adjSpectralRadius_def (H : Hypergraph V) : (adjSpectralRadius H) = ‖(adjEigenvalues H)‖ := rfl

/-- `H.adjSpectralRadius` is nonnegative. -/
theorem adjSpectralRadius_nonneg (H : Hypergraph V) : 0 ≤ (adjSpectralRadius H) := norm_nonneg _

/-- Every adjacency eigenvalue satisfies `|H.adjEigenvalues i| ≤ H.adjSpectralRadius`. -/
theorem abs_adjEigenvalues_le_adjSpectralRadius (H : Hypergraph V) (i : Fin H.order) :
    |(adjEigenvalues H) i| ≤ (adjSpectralRadius H) := by
  simpa only [Real.norm_eq_abs, adjSpectralRadius_def] using norm_le_pi_norm (adjEigenvalues H) i

/-- On a finite nonempty vertex set, the spectral radius `ρ(A(H))` equals the largest adjacency
eigenvalue `λ_1(H) = H.maxEigenvalue`. -/
theorem adjSpectralRadius_eq_maxEigenvalue {H : Hypergraph V} (hV : V(H).Finite)
    (hne : V(H).Nonempty) :
    (adjSpectralRadius H) = (maxEigenvalue H) := by
  classical
  let _ : Fintype V(H) := hV.fintype
  have hpos : 0 < H.order := (Set.ncard_pos hV).mpr hne
  refine le_antisymm ?_ ?_
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin H.order))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) (fun k ↦ ‖(adjEigenvalues H) k‖₊)
    have hρ : (adjSpectralRadius H) = |(adjEigenvalues H) i| := by
      rw [adjSpectralRadius_def, Pi.norm_def]
      simpa only [Real.norm_eq_abs, coe_nnNorm] using congrArg ((↑) : NNReal → ℝ) hi
    rw [hρ, (adjEigenvalues_eq_eigenvalues₀ H)]
    set j : Fin (Fintype.card V(H)) := finCongr (card_vertexSet_eq_order hV).symm i
    set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
    set v : EuclideanSpace ℝ V(H) := (isHermitian_adjMatrix H).eigenvectorBasis (e j)
    have hv_sq : ∑ u : V(H), v.ofLp u ^ 2 = 1 := by
      have h1 := (isHermitian_adjMatrix H).eigenvectorBasis.norm_eq_one (e j)
      rw [EuclideanSpace.norm_eq] at h1
      have hsq := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hmulv : (adjMatrix H) *ᵥ v.ofLp = (isHermitian_adjMatrix H).eigenvalues₀ j • v.ofLp := by
      have h := (isHermitian_adjMatrix H).mulVec_eigenvectorBasis (e j)
      rwa [(isHermitian_adjMatrix H).eigenvalues_apply_equivOfCardEq] at h
    have hquad_v : (isHermitian_adjMatrix H).eigenvalues₀ j =
        ∑ u : V(H), ∑ x : V(H), (adjMatrix H) u x * (v.ofLp u * v.ofLp x) := by
      have hdot : v.ofLp ⬝ᵥ ((adjMatrix H) *ᵥ v.ofLp) = (isHermitian_adjMatrix H).eigenvalues₀ j :=
        by
        rw [hmulv, dotProduct_smul, smul_eq_mul, dotProduct]
        have hself : ∑ u : V(H), v.ofLp u * v.ofLp u = 1 := by simpa only [sq] using hv_sq
        rw [hself, mul_one]
      rw [← hdot, dotProduct]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have habs_le : |(isHermitian_adjMatrix H).eigenvalues₀ j| ≤
        (fun u : V(H) ↦ |v.ofLp u|) ⬝ᵥ ((adjMatrix H) *ᵥ fun u : V(H) ↦ |v.ofLp u|) := by
      have hquad_w :
          (fun u : V(H) ↦ |v.ofLp u|) ⬝ᵥ ((adjMatrix H) *ᵥ fun u : V(H) ↦ |v.ofLp u|) =
            ∑ u : V(H), ∑ x : V(H), (adjMatrix H) u x * (|v.ofLp u| * |v.ofLp x|) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hquad_v, hquad_w]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ((adjMatrix_apply_nonneg H) u x)]
    have hray := (quadForm_le_maxEigenvalue_mul_sum_sq H) (fun u : V(H) ↦ |v.ofLp u|)
    have habs_sq : ∑ u : V(H), |v.ofLp u| ^ 2 = 1 := by simpa only [sq_abs] using hv_sq
    rw [habs_sq, mul_one] at hray
    exact habs_le.trans hray
  · rw [(maxEigenvalue_eq_adjEigenvalues_zero (H := H)) hpos]
    exact (le_abs_self _).trans ((abs_adjEigenvalues_le_adjSpectralRadius H) ⟨0, hpos⟩)


end AdjacencySpectrum

end Hypergraph

end Papers.arxiv_2106_07042
