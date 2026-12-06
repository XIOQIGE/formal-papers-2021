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
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Papers.arxiv_2106_07042.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Adjacency Energy, Isomorphism Transport, and Multi-Hypergraph Spectra

This module formalizes the adjacency energy `E(H)` of hypergraphs and multi-hypergraphs from
Section 2 (Preliminaries) and Lemma 7 of Cardoso, Del-Vecchio, Portugal, and Trevisan,
*Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`), together with isomorphism invariance and
the canonical `Hypergraph.toMultiHypergraph` embedding under standard Lean axioms.

## Main declarations

- **Hypergraph adjacency energy (`Hypergraph`)**:
  `energy`, `energy_eq_nuclearNorm_adjMatrix`, `energy_eq_charpolyEnergy_adjMatrix`,
  `energy_eq_sum_abs_roots_charpoly`, `energy_eq_two_mul_sum_pos_eigenvalues`,
  `energy_eq_zero_iff_edgeSet_eq_empty`.
- **Isomorphism transport (`Hypergraph.Iso`)**:
  `Iso.charpoly_eq`, `Iso.adjEigenvalues_eq`, `Iso.energy_eq`, `Iso.adjDet_eq`,
  `Iso.maxEigenvalue_eq`, `Iso.adjSpectralRadius_eq`, `Iso.zagrebIndex_eq`, `Iso.avgDegree_eq`,
  `Iso.coRank_eq`, `Iso.maxRank_eq`, `Iso.degree_eq`.
- **`MultiHypergraph` spectral invariants & `toMultiHypergraph`**:
  `MultiHypergraph.setDegree`, `MultiHypergraph.adjMatrix`, `MultiHypergraph.charpoly`,
  `MultiHypergraph.adjEigenvalues`, `MultiHypergraph.energy`, `Hypergraph.toMultiHypergraph`,
  `Hypergraph.toMultiHypergraph_charpoly`, `Hypergraph.toMultiHypergraph_energy`.

## Source correspondence

Corresponds to `Energia_hipergrafos.tex`:
- Section 2 (lines 117–133): multi-hypergraphs, singular-value and eigenvalue-sum
  definitions of adjacency energy `E(H)`.
- Lemma 7 (lines 374–378): `E(H) = 2 ∑_{λ_i > 0} λ_i`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

namespace Hypergraph

open _root_.Hypergraph

section EnergyAndIso

variable {V W : Type*}

/-- The *(adjacency) energy* `E(H) = ∑_{i=1}^n |λ_i(H)|` of a hypergraph `H`. -/
@[expose]
noncomputable def energy (H : Hypergraph V) : ℝ := ∑ i : Fin H.order, |(adjEigenvalues H) i|
lemma energy_def (H : Hypergraph V) : (energy H) = ∑ i : Fin H.order, |(adjEigenvalues H) i| := rfl

/-- Hypergraph energy `H.energy` is nonnegative. -/
theorem energy_nonneg (H : Hypergraph V) : 0 ≤ (energy H) :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
@[simp] theorem bot_energy : (energy (⊥ : Hypergraph V)) = 0 := by simp [energy_def]

/-- Equivalence between hypergraph energy and the singular-value sum (`Matrix.nuclearNorm`) of
`H.adjMatrix`. -/
theorem energy_eq_nuclearNorm_adjMatrix (H : Hypergraph V) [Fintype V(H)] [DecidableEq V(H)] :
    (energy H) = Matrix.nuclearNorm (adjMatrix H) := by
  rw [energy_def, (isSymm_adjMatrix H).nuclearNorm_eq_sum_abs_eigenvalues,
    (sum_adjEigenvalues_eq H) abs]

/-- Equivalence between hypergraph energy and `Matrix.charpolyEnergy` of `H.adjMatrix`. -/
theorem energy_eq_charpolyEnergy_adjMatrix (H : Hypergraph V) [Fintype V(H)] [DecidableEq V(H)] :
    (energy H) = (adjMatrix H).charpolyEnergy := by
  rw [(energy_eq_nuclearNorm_adjMatrix H), (isSymm_adjMatrix H).nuclearNorm_eq_sum_abs_eigenvalues,
    ← (isHermitian_adjMatrix H).energy_def, (isHermitian_adjMatrix H).energy_eq_charpolyEnergy]

/-- `H.energy` equals the sum of absolute values of the roots of `H.charpoly`. -/
theorem energy_eq_sum_abs_roots_charpoly (H : Hypergraph V) :
    (energy H) = ((charpoly H).roots.map abs).sum := by
  rw [(roots_charpoly_eq_adjEigenvalues H), Multiset.map_map, energy_def,
    Finset.sum_eq_multiset_sum]
  rfl

/-- Positive-eigenvalue formula for hypergraph energy: `E(H) = 2 ∑_{λ_i > 0} λ_i`. -/
theorem energy_eq_two_mul_sum_pos_eigenvalues (H : Hypergraph V) :
    (energy H) = 2 * ∑ i : Fin H.order,
      (by classical exact if 0 < (adjEigenvalues H) i then (adjEigenvalues H) i else 0) := by
  classical
  have hzero := (sum_adjEigenvalues_eq_zero H)
  have h1 : ∀ i : Fin H.order, |(adjEigenvalues H) i| + (adjEigenvalues H) i =
      2 * (if 0 < (adjEigenvalues H) i then (adjEigenvalues H) i else 0) := fun i ↦ by
    by_cases hi : 0 < (adjEigenvalues H) i
    · rw [ite_eq_left hi, abs_of_pos hi, two_mul]
    · rw [ite_eq_right hi, abs_of_nonpos (not_lt.mp hi), neg_add_cancel, mul_zero]
  have hsum : ∑ i : Fin H.order, (|(adjEigenvalues H) i| + (adjEigenvalues H) i) =
      ∑ i : Fin H.order, 2 * (if 0 < (adjEigenvalues H) i then (adjEigenvalues H) i else 0) :=
    Finset.sum_congr rfl fun i _ ↦ h1 i
  rw [Finset.sum_add_distrib, ← energy_def, hzero, add_zero, ← Finset.mul_sum] at hsum
  exact hsum

@[simp] theorem trivialOn_energy (s : Set V) : (energy (trivialOn s)) = 0 := by
  by_cases hs : s.Finite
  · classical
    let _ : Fintype V(trivialOn s) := hs.fintype
    rw [(energy_eq_nuclearNorm_adjMatrix (trivialOn s)),
      (adjMatrix_eq_zero_of_edgeSet_eq_empty (H := (trivialOn s))) rfl, Matrix.nuclearNorm_zero]
  · have hinf : V(trivialOn s).Infinite := hs
    have h0 : (trivialOn s).order = 0 := by rw [order_def, hinf.ncard]
    have hempty : IsEmpty (Fin (trivialOn s).order) := by rw [h0]; infer_instance
    rw [energy_def]; exact Finset.sum_eq_zero fun i _ ↦ False.elim (hempty.false i)

/-- On a finite hypergraph whose hyperedges have size at least `2`, `H.energy = 0 ↔ E(H) = ∅`. -/
theorem energy_eq_zero_iff_edgeSet_eq_empty {H : Hypergraph V} (hV : V(H).Finite)
    (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) : (energy H) = 0 ↔ E(H) = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun hemp ↦ ?_⟩
  · have hall : ∀ i : Fin H.order, (adjEigenvalues H) i = 0 := fun i ↦ abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg ((adjEigenvalues H) j)).mp
        h0 i (Finset.mem_univ i))
    have hsq : ∑ i : Fin H.order, (adjEigenvalues H) i ^ 2 = 0 := by simp [hall]
    rw [(sum_adjEigenvalues_sq_eq (H := H)) hV] at hsq; classical
    by_contra hne
    obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff (H.finite_of_mem_edgeSet hV he)).mp
      (by have := hE e he; omega)
    have huV : u ∈ hV.toFinset := hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hu)
    have hvW : v ∈ hV.toFinset.filter (· ≠ u) :=
      Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hv), huv.symm⟩
    have hd_pos : 0 < (setDegree H) {u, v} :=
      (Set.ncard_pos ((finite_edges_superset (H := H)) hV {u, v})).mpr
        ⟨e, he, Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)⟩
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg ((setDegree H) {x, y} : ℝ)).mp hsq u huV
    have hpair := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      sq_nonneg ((setDegree H) {u, y} : ℝ)).mp hrow v hvW
    linarith [show (0 : ℝ) < ((setDegree H) {u, v} : ℝ) ^ 2 by positivity]
  · classical
    let _ : Fintype V(H) := hV.fintype
    rw [(energy_eq_nuclearNorm_adjMatrix H), (adjMatrix_eq_zero_of_edgeSet_eq_empty (H := H)) hemp,
      Matrix.nuclearNorm_zero]

/-! ### 4. Isomorphism Transport of Hypergraph Spectral & Degree Invariants -/

/-- Hypergraph isomorphisms preserve pair degrees `setDegree {u, v}`. -/
theorem Iso.setDegree_pair_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (u v : V(G)) :
    (setDegree G) {(u : V), (v : V)} = (setDegree H) {(φ.toEquiv u : W), (φ.toEquiv v : W)} := by
  let S₁ := {e ∈ E(G) | {(u : V), (v : V)} ⊆ e}
  let S₂ := {f ∈ E(H) | {(φ.toEquiv u : W), (φ.toEquiv v : W)} ⊆ f}
  change S₁.ncard = S₂.ncard
  refine Set.ncard_congr (fun e _ ↦ φ.mapSet e) (fun e he ↦ ?_) (fun e₁ e₂ he₁ he₂ h ↦ ?_)
    (fun f hf ↦ ?_)
  · refine ⟨φ.mapSet_mem_edgeSet he.1, Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_)⟩
    · exact φ.apply_mem_mapSet_iff.mpr (he.2 (Set.mem_insert _ _))
    · exact φ.apply_mem_mapSet_iff.mpr (he.2 (Set.mem_insert_of_mem _ rfl))
  · have h1 := congrArg φ.symm.mapSet h
    rwa [φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₁.1),
      φ.symm_mapSet_mapSet (G.subset_vertexSet_of_mem_edgeSet he₂.1)] at h1
  · refine ⟨φ.symm.mapSet f, ⟨φ.symm_mapSet_mem_edgeSet hf.1, ?_⟩,
      φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf.1)⟩
    refine Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_)
    · rw [← φ.apply_mem_mapSet_iff, φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf.1)]
      exact hf.2 (Set.mem_insert _ _)
    · rw [← φ.apply_mem_mapSet_iff, φ.mapSet_symm_mapSet (H.subset_vertexSet_of_mem_edgeSet hf.1)]
      exact hf.2 (Set.mem_insert_of_mem _ rfl)

/-- Hypergraph isomorphisms preserve vertex degrees. -/
theorem Iso.degree_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) (u : V(G)) :
    G.degree u.1 = H.degree (φ.toEquiv u).1 := by
  simpa only [Set.pair_eq_singleton, setDegree_singleton] using (Iso.setDegree_pair_eq φ) u u

/-- Reindexing `G.adjMatrix` along `φ.toEquiv` yields `H.adjMatrix`. -/
theorem Iso.reindex_adjMatrix {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    Matrix.reindex φ.toEquiv φ.toEquiv (adjMatrix G) = (adjMatrix H) := by
  ext x y; change (adjMatrix G) (φ.toEquiv.symm x) (φ.toEquiv.symm y) = (adjMatrix H) x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hsym : φ.toEquiv.symm x ≠ φ.toEquiv.symm y := fun h ↦ hxy (φ.toEquiv.symm.injective h)
    rw [(adjMatrix_apply_of_ne G) hsym, (adjMatrix_apply_of_ne H) hxy,
      (Iso.setDegree_pair_eq φ) (φ.toEquiv.symm x) (φ.toEquiv.symm y), φ.toEquiv.apply_symm_apply,
      φ.toEquiv.apply_symm_apply]

/-- Hypergraph isomorphisms preserve `charpoly`. -/
theorem Iso.charpoly_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (charpoly G) = (charpoly H) := by
  by_cases hVG : V(G).Finite
  · have hVH : V(H).Finite := by
      have : Finite V(G) := hVG.to_subtype
      have : Finite V(H) := Finite.of_equiv V(G) φ.toEquiv
      exact Set.toFinite V(H)
    classical
    let _ : Fintype V(G) := hVG.fintype; let _ : Fintype V(H) := hVH.fintype
    rw [(charpoly_eq_adjMatrix_charpoly G), (charpoly_eq_adjMatrix_charpoly H),
      ← (Iso.reindex_adjMatrix φ), Matrix.charpoly_reindex]
  · have hVH : ¬ V(H).Finite := fun hVH ↦ hVG (by
      have : Finite V(H) := hVH.to_subtype
      have : Finite V(G) := Finite.of_equiv V(H) φ.toEquiv.symm
      exact Set.toFinite V(G))
    rw [charpoly_def, charpoly_def, dite_eq_right hVG, dite_eq_right hVH]

/-- Hypergraph isomorphisms preserve ordered `adjEigenvalues`. -/
theorem Iso.adjEigenvalues_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (adjEigenvalues G) = (adjEigenvalues H) ∘ finCongr φ.order_eq := by
  by_cases hVG : V(G).Finite
  · have hVH : V(H).Finite := by
      have : Finite V(G) := hVG.to_subtype
      have : Finite V(H) := Finite.of_equiv V(G) φ.toEquiv
      exact Set.toFinite V(H)
    classical
    let _ : Fintype V(G) := hVG.fintype; let _ : Fintype V(H) := hVH.fintype
    have hlist : List.ofFn (isHermitian_adjMatrix H).eigenvalues₀ =
        List.ofFn (isHermitian_adjMatrix G).eigenvalues₀ := by
      rw [← (isHermitian_adjMatrix H).sort_roots_charpoly_eq_eigenvalues₀,
        ← (isHermitian_adjMatrix G).sort_roots_charpoly_eq_eigenvalues₀,
        ← (charpoly_eq_adjMatrix_charpoly G), ← (charpoly_eq_adjMatrix_charpoly H),
          (Iso.charpoly_eq φ)]
    funext i
    rw [(adjEigenvalues_eq_eigenvalues₀ G), Function.comp_apply, (adjEigenvalues_eq_eigenvalues₀ H)]
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist.symm
    have hiG : i.val < Fintype.card V(G) := (card_vertexSet_eq_order hVG).symm ▸ i.isLt
    have hiH : i.val < Fintype.card V(H) :=
      (card_vertexSet_eq_order hVH).symm ▸ (φ.order_eq ▸ i.isLt)
    simp only [List.getElem?_ofFn, hiG, hiH, ↓reduceDIte, Option.some.injEq] at hget
    exact (congrArg (isHermitian_adjMatrix G).eigenvalues₀ (Fin.ext rfl)).trans
      (hget.trans (congrArg (isHermitian_adjMatrix H).eigenvalues₀ (Fin.ext rfl)))
  · have hinf : V(G).Infinite := hVG
    have h0 : G.order = 0 := by rw [order_def, hinf.ncard]
    funext i; exact False.elim (Nat.not_lt_zero i.1 (h0 ▸ i.2))

/-- Hypergraph isomorphisms preserve `energy`. -/
theorem Iso.energy_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (energy G) = (energy H) := by
  rw [energy_def, energy_def, (Iso.adjEigenvalues_eq φ)]
  exact Fintype.sum_equiv (finCongr φ.order_eq) _ _ fun _ ↦ rfl

/-- Hypergraph isomorphisms preserve `adjDet`. -/
theorem Iso.adjDet_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (adjDet G) = (adjDet H) := by
  rw [adjDet_def, adjDet_def, (Iso.adjEigenvalues_eq φ)]
  exact Fintype.prod_equiv (finCongr φ.order_eq) _ _ fun _ ↦ rfl

/-- Hypergraph isomorphisms preserve `maxEigenvalue`. -/
theorem Iso.maxEigenvalue_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (maxEigenvalue G) = (maxEigenvalue H) := by
  rw [maxEigenvalue_def, maxEigenvalue_def]; by_cases h : 0 < G.order
  · rw [dite_eq_left h, dite_eq_left (φ.order_eq ▸ h), (Iso.adjEigenvalues_eq φ)]; rfl
  · rw [dite_eq_right h, dite_eq_right (φ.order_eq ▸ h)]

/-- Hypergraph isomorphisms preserve `adjSpectralRadius`. -/
theorem Iso.adjSpectralRadius_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (adjSpectralRadius G) = (adjSpectralRadius H) := by
  rw [adjSpectralRadius_def, adjSpectralRadius_def, (Iso.adjEigenvalues_eq φ)]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      norm_le_pi_norm (adjEigenvalues H) (finCongr φ.order_eq i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa using norm_le_pi_norm ((adjEigenvalues H) ∘ finCongr φ.order_eq)
        ((finCongr φ.order_eq).symm j))

/-- Hypergraph isomorphisms preserve `zagrebIndex`. -/
theorem Iso.zagrebIndex_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (zagrebIndex G) = (zagrebIndex H) := by
  rw [zagrebIndex_def, zagrebIndex_def, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv φ.toEquiv]
  exact finsum_congr fun u ↦ by simp [(Iso.degree_eq φ) u]

/-- Hypergraph isomorphisms preserve `avgDegree`. -/
theorem Iso.avgDegree_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (avgDegree G) = (avgDegree H) := by
  rw [avgDegree_def, avgDegree_def, φ.order_eq, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv φ.toEquiv]
  exact congrArg (· / _) (finsum_congr fun u ↦ by simp [(Iso.degree_eq φ) u])

/-- `φ.mapSet` preserves `Set.ncard` on subsets of `V(G)`. -/
lemma Iso.ncard_mapSet_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    {e : Set V} (he : e ⊆ V(G)) : (φ.mapSet e).ncard = e.ncard := by
  symm
  refine Set.ncard_congr (fun x hx ↦ (φ.toEquiv ⟨x, he hx⟩ : W))
    (fun x hx ↦ φ.apply_mem_mapSet_iff.mpr hx)
    (fun x y hx hy hxy ↦ Subtype.mk.inj (φ.toEquiv.injective (Subtype.ext hxy))) fun y hy ↦ ?_
  obtain ⟨hyV, hx⟩ := φ.mem_mapSet_iff.mp hy
  exact ⟨(φ.toEquiv.symm ⟨y, hyV⟩ : V), hx, by simp⟩

/-- Hypergraph isomorphisms preserve the set of hyperedge cardinalities `Set.ncard '' E(·)`. -/
lemma Iso.image_ncard_edgeSet_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    Set.ncard '' E(G) = Set.ncard '' E(H) := by
  ext k; simp only [Set.mem_image]
  exact ⟨fun ⟨e, he, hk⟩ ↦ ⟨φ.mapSet e, φ.mapSet_mem_edgeSet he,
      ((Iso.ncard_mapSet_eq φ) (G.subset_vertexSet_of_mem_edgeSet he)).trans hk⟩,
    fun ⟨f, hf, hk⟩ ↦ ⟨φ.symm.mapSet f, φ.symm_mapSet_mem_edgeSet hf,
      ((Iso.ncard_mapSet_eq φ.symm) (H.subset_vertexSet_of_mem_edgeSet hf)).trans hk⟩⟩

/-- Hypergraph isomorphisms preserve `coRank`. -/
theorem Iso.coRank_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    (coRank G) = (coRank H) := by rw [coRank_def, coRank_def, (Iso.image_ncard_edgeSet_eq φ)]

/-- Hypergraph isomorphisms preserve `maxRank`. -/
theorem Iso.maxRank_eq {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    G.maxRank = H.maxRank := by rw [maxRank_def, maxRank_def, (Iso.image_ncard_edgeSet_eq φ)]

end EnergyAndIso

end Hypergraph

/-! ### 5. Adjacency Matrix, Eigenvalues & Energy of `MultiHypergraph` and `toMultiHypergraph` -/

namespace MultiHypergraph

open _root_.MultiHypergraph

section Spectrum

variable {V E : Type*}

/-- The *degree of a vertex subset* `s : Set V` in a multi-hypergraph `M`: the number of active
edge indices `e ∈ M.edges` whose incident vertex set contains `s`. -/
@[expose] noncomputable def setDegree (M : MultiHypergraph V E) (s : Set V) : ℕ :=
  #(@Finset.filter E (fun e ↦ s ⊆ (M.inc e : Set V)) (Classical.decPred _) M.edges)

lemma setDegree_def (M : MultiHypergraph V E) (s : Set V) :
    (setDegree M) s =
      #(@Finset.filter E (fun e ↦ s ⊆ (M.inc e : Set V)) (Classical.decPred _) M.edges) := rfl

/-- Pair degree `M.setDegree {u, v}` in a multi-hypergraph is symmetric in `u` and `v`. -/
theorem setDegree_pair_comm (M : MultiHypergraph V E) (u v : V) :
    (setDegree M) {u, v} = (setDegree M) {v, u} := by rw [Set.pair_comm]

@[simp] theorem setDegree_singleton (M : MultiHypergraph V E) (v : V) :
    (setDegree M) {v} = M.degree v := by
  rw [setDegree_def, degree_def, incEdges_def]; congr 1; ext e
  simp only [@Finset.mem_filter E _ (Classical.decPred _) M.edges e, Set.singleton_subset_iff,
    Finset.mem_coe]

/-- The real *adjacency matrix* `A(M) : Matrix M.verts M.verts ℝ` of a multi-hypergraph `M`, with
`0` on the diagonal and `M.setDegree {i, j}` off the diagonal. -/
@[expose] noncomputable def adjMatrix (M : MultiHypergraph V E) : Matrix M.verts M.verts ℝ :=
  Matrix.of fun i j ↦
    by classical exact if (i : V) = (j : V) then 0 else ((setDegree M) {(i : V), (j : V)} : ℝ)
lemma adjMatrix_def (M : MultiHypergraph V E) :
    (adjMatrix M) = Matrix.of fun i j ↦
      by classical exact if (i : V) = (j : V) then 0 else ((setDegree M) {(i : V), (j : V)} : ℝ) :=
  rfl
theorem adjMatrix_apply (M : MultiHypergraph V E) (i j : M.verts) :
    (adjMatrix M) i j =
      by classical exact if (i : V) = (j : V) then 0 else ((setDegree M) {(i : V), (j : V)} : ℝ) :=
  rfl
@[simp, grind =] theorem adjMatrix_apply_self (M : MultiHypergraph V E) (i : M.verts) :
    (adjMatrix M) i i = 0 := by classical simp [adjMatrix_apply]

/-- Off-diagonal entry `M.adjMatrix i j` (`i ≠ j`) equals `M.setDegree {i, j}`. -/
theorem adjMatrix_apply_of_ne (M : MultiHypergraph V E) {i j : M.verts} (hij : i ≠ j) :
    (adjMatrix M) i j = ((setDegree M) {(i : V), (j : V)} : ℝ) := by
  have hval : (i : V) ≠ (j : V) := fun h ↦ hij (Subtype.ext h)
  classical simp [adjMatrix_apply, hval]

/-- `M.adjMatrix` is symmetric. -/
theorem isSymm_adjMatrix (M : MultiHypergraph V E) : (adjMatrix M).IsSymm := by
  ext i j; classical
  simp only [Matrix.transpose_apply, adjMatrix_apply]
  by_cases hij : (i : V) = (j : V)
  · simp [hij]
  · simp [hij, Ne.symm hij, (setDegree_pair_comm M)]

/-- `M.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix (M : MultiHypergraph V E) : (adjMatrix M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_adjMatrix M)
@[simp] theorem trace_adjMatrix (M : MultiHypergraph V E) : (adjMatrix M).trace = 0 := by
  simp [Matrix.trace]

/-- Monic real characteristic polynomial `det(λ I - A(M)) ∈ ℝ[X]` of a multi-hypergraph `M`. -/
@[expose] noncomputable def charpoly (M : MultiHypergraph V E) : ℝ[X] :=
  by classical exact (adjMatrix M).charpoly
lemma charpoly_def (M : MultiHypergraph V E) :
    (charpoly M) = by classical exact (adjMatrix M).charpoly := rfl

/-- On `[DecidableEq M.verts]`, `M.charpoly` equals `M.adjMatrix.charpoly`. -/
theorem charpoly_eq_adjMatrix_charpoly (M : MultiHypergraph V E) [DecidableEq M.verts] :
    (charpoly M) = (adjMatrix M).charpoly := by rw [charpoly_def]; congr

/-- Ordered real adjacency eigenvalues `λ_1(M) ≥ ⋯ ≥ λ_n(M)` of `M`, indexed by `Fin #M.verts`. -/
@[expose] noncomputable def adjEigenvalues (M : MultiHypergraph V E) : Fin #M.verts → ℝ :=
  by classical exact (isHermitian_adjMatrix M).eigenvalues₀ ∘ finCongr (Fintype.card_coe
    M.verts).symm
lemma adjEigenvalues_def (M : MultiHypergraph V E) :
    (adjEigenvalues M) = by
      classical exact
        (isHermitian_adjMatrix M).eigenvalues₀ ∘ finCongr (Fintype.card_coe M.verts).symm := rfl

/-- Expresses `M.adjEigenvalues` via `M.isHermitian_adjMatrix.eigenvalues₀`. -/
theorem adjEigenvalues_eq_eigenvalues₀ (M : MultiHypergraph V E) [DecidableEq M.verts]
    (i : Fin #M.verts) :
    (adjEigenvalues M) i =
      (isHermitian_adjMatrix M).eigenvalues₀ (finCongr (Fintype.card_coe M.verts).symm i) := by
  rw [adjEigenvalues_def]; dsimp only [Function.comp_apply]; congr

/-- Sum over `M.adjEigenvalues` agrees with the sum over `eigenvalues` on `M.verts`. -/
theorem sum_adjEigenvalues_eq {A : Type*} [AddCommMonoid A] (M : MultiHypergraph V E)
    [DecidableEq M.verts] (f : ℝ → A) :
    ∑ i : Fin #M.verts, f ((adjEigenvalues M) i) =
      ∑ v : M.verts, f ((isHermitian_adjMatrix M).eigenvalues v) := by
  have h1 : ∑ i : Fin #M.verts, f ((adjEigenvalues M) i) =
      ∑ j : Fin (Fintype.card M.verts), f ((isHermitian_adjMatrix M).eigenvalues₀ j) :=
    Fintype.sum_equiv (finCongr (Fintype.card_coe M.verts).symm) _ _
      fun i ↦ by rw [(adjEigenvalues_eq_eigenvalues₀ M)]
  have h2 : ∑ v : M.verts, f ((isHermitian_adjMatrix M).eigenvalues v) =
      ∑ j : Fin (Fintype.card M.verts), f ((isHermitian_adjMatrix M).eigenvalues₀ j) :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card M.verts))).symm _ _
      fun _ ↦ rfl
  exact h1.trans h2.symm

/-- `M.adjEigenvalues` is antitone. -/
theorem adjEigenvalues_antitone (M : MultiHypergraph V E) : Antitone (adjEigenvalues M) := by
  classical
  intro i j hij
  rw [(adjEigenvalues_eq_eigenvalues₀ M), (adjEigenvalues_eq_eigenvalues₀ M)]
  exact (isHermitian_adjMatrix M).eigenvalues₀_antitone (by simpa using hij)

@[simp] theorem sum_adjEigenvalues_eq_zero (M : MultiHypergraph V E) :
    ∑ i : Fin #M.verts, (adjEigenvalues M) i = 0 := by
  classical
  rw [(sum_adjEigenvalues_eq M) fun t ↦ t]
  simpa [(trace_adjMatrix M)] using (isHermitian_adjMatrix M).trace_eq_sum_eigenvalues.symm

/-- The *(adjacency) energy* `E(M) = ∑_{i=1}^n |λ_i(M)|` of a multi-hypergraph `M`. -/
@[expose]
noncomputable def energy (M : MultiHypergraph V E) : ℝ := ∑ i : Fin #M.verts, |(adjEigenvalues M) i|
lemma energy_def (M : MultiHypergraph V E) : (energy M) = ∑ i : Fin #M.verts, |(adjEigenvalues
  M) i| :=
  rfl

/-- Multi-hypergraph energy `M.energy` is nonnegative. -/
theorem energy_nonneg (M : MultiHypergraph V E) : 0 ≤ (energy M) :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Equivalence between `M.energy` and the singular-value sum `Matrix.nuclearNorm M.adjMatrix`. -/
theorem energy_eq_nuclearNorm_adjMatrix (M : MultiHypergraph V E) [DecidableEq M.verts] :
    (energy M) = Matrix.nuclearNorm (adjMatrix M) := by
  rw [energy_def, (isSymm_adjMatrix M).nuclearNorm_eq_sum_abs_eigenvalues,
    (sum_adjEigenvalues_eq M) abs]

/-- Equivalence between `M.energy` and `M.adjMatrix.charpolyEnergy`. -/
theorem energy_eq_charpolyEnergy_adjMatrix (M : MultiHypergraph V E) [DecidableEq M.verts] :
    (energy M) = (adjMatrix M).charpolyEnergy := by
  rw [(energy_eq_nuclearNorm_adjMatrix M), (isSymm_adjMatrix M).nuclearNorm_eq_sum_abs_eigenvalues,
    ← (isHermitian_adjMatrix M).energy_def, (isHermitian_adjMatrix M).energy_eq_charpolyEnergy]

/-- Positive-eigenvalue formula for multi-hypergraph energy: `E(M) = 2 ∑_{λ_i > 0} λ_i`. -/
theorem energy_eq_two_mul_sum_pos_eigenvalues (M : MultiHypergraph V E) :
    (energy M) = 2 * ∑ i : Fin #M.verts,
      (by classical exact if 0 < (adjEigenvalues M) i then (adjEigenvalues M) i else 0) := by
  classical
  have hzero := (sum_adjEigenvalues_eq_zero M)
  have h1 : ∀ i : Fin #M.verts, |(adjEigenvalues M) i| + (adjEigenvalues M) i =
      2 * (if 0 < (adjEigenvalues M) i then (adjEigenvalues M) i else 0) := fun i ↦ by
    by_cases hi : 0 < (adjEigenvalues M) i
    · rw [ite_eq_left hi, abs_of_pos hi, two_mul]
    · rw [ite_eq_right hi, abs_of_nonpos (not_lt.mp hi), neg_add_cancel, mul_zero]
  have hsum : ∑ i : Fin #M.verts, (|(adjEigenvalues M) i| + (adjEigenvalues M) i) =
      ∑ i : Fin #M.verts, 2 * (if 0 < (adjEigenvalues M) i then (adjEigenvalues M) i else 0) :=
    Finset.sum_congr rfl fun i _ ↦ h1 i
  rw [Finset.sum_add_distrib, ← energy_def, hzero, add_zero, ← Finset.mul_sum] at hsum
  exact hsum

end Spectrum
end MultiHypergraph

namespace Hypergraph

open _root_.Hypergraph

section ToMultiHypergraph

variable {V : Type*}

/-- Canonical embedding of a finite hypergraph `H` (`hV : V(H).Finite`) as an edge-indexed
multi-hypergraph `MultiHypergraph V (Set V)` indexed by `E(H)`. -/
@[expose] noncomputable def toMultiHypergraph (H : Hypergraph V) (hV : V(H).Finite) :
    MultiHypergraph V (Set V) where
  verts := hV.toFinset
  edges := (H.finite_edgeSet_of_finite_vertexSet hV).toFinset
  inc e := @dite _ (e ∈ E(H)) (Classical.dec _)
    (fun he ↦ (H.finite_of_mem_edgeSet hV he).toFinset) (fun _ ↦ ∅)
  inc_subset_verts e he v hv := by
    have heE : e ∈ E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).mem_toFinset.mp he
    rw [dite_eq_left heE, Set.Finite.mem_toFinset] at hv
    exact hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet heE hv)
  inc_eq_empty_of_notMem e he := by
    have heE : e ∉ E(H) := fun h ↦
      he ((H.finite_edgeSet_of_finite_vertexSet hV).mem_toFinset.mpr h)
    exact dite_eq_right heE

@[simp] theorem toMultiHypergraph_verts (H : Hypergraph V) (hV : V(H).Finite) :
    ((toMultiHypergraph H) hV).verts = hV.toFinset := rfl
@[simp] theorem mem_toMultiHypergraph_edges_iff (H : Hypergraph V) (hV : V(H).Finite) {e : Set V} :
    e ∈ ((toMultiHypergraph H) hV).edges ↔ e ∈ E(H) :=
  (H.finite_edgeSet_of_finite_vertexSet hV).mem_toFinset

/-- For `e ∈ E(H)`, `(H.toMultiHypergraph hV).inc e` is the `toFinset` of `e`. -/
theorem toMultiHypergraph_inc_of_mem (H : Hypergraph V) (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) : ((toMultiHypergraph H) hV).inc e = (H.finite_of_mem_edgeSet hV he).toFinset :=
  dite_eq_left he

@[simp] theorem coe_toMultiHypergraph_inc_of_mem (H : Hypergraph V) (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) : (((toMultiHypergraph H) hV).inc e : Set V) = e := by
  rw [(toMultiHypergraph_inc_of_mem H) hV he, Set.Finite.coe_toFinset]

@[simp] theorem toMultiHypergraph_setDegree (H : Hypergraph V) (hV : V(H).Finite) (s : Set V) :
    (MultiHypergraph.setDegree ((toMultiHypergraph H) hV)) s = (setDegree H) s := by
  rw [MultiHypergraph.setDegree_def, setDegree_def]
  have hset : {e ∈ E(H) | s ⊆ e} =
      ↑(@Finset.filter (Set V) (fun e ↦ s ⊆ (((toMultiHypergraph H) hV).inc e : Set V))
        (Classical.decPred _) ((toMultiHypergraph H) hV).edges) := by
    ext e
    simp only [Set.mem_sep_iff, Finset.mem_coe,
      @Finset.mem_filter (Set V) _ (Classical.decPred _) ((toMultiHypergraph H) hV).edges e,
      mem_toMultiHypergraph_edges_iff]
    exact and_congr_right fun he ↦ by rw [(coe_toMultiHypergraph_inc_of_mem H) hV he]
  rw [hset, Set.ncard_coe_finset]

/-- Equivalence between `(H.toMultiHypergraph hV).verts` and `V(H)`. -/
def toMultiHypergraphVertsEquiv (H : Hypergraph V) (hV : V(H).Finite) :
    ((toMultiHypergraph H) hV).verts ≃ V(H) where
  toFun u := ⟨u.1, hV.mem_toFinset.mp u.2⟩
  invFun u := ⟨u.1, hV.mem_toFinset.mpr u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing `(H.toMultiHypergraph hV).adjMatrix` along `toMultiHypergraphVertsEquiv` yields
`H.adjMatrix`. -/
theorem reindex_toMultiHypergraph_adjMatrix (H : Hypergraph V) (hV : V(H).Finite) :
    Matrix.reindex ((toMultiHypergraphVertsEquiv H) hV) ((toMultiHypergraphVertsEquiv H) hV)
      (MultiHypergraph.adjMatrix ((toMultiHypergraph H) hV)) = (adjMatrix H) := by
  ext u v
  change (MultiHypergraph.adjMatrix ((toMultiHypergraph H) hV)) (((toMultiHypergraphVertsEquiv
    H) hV).symm u)
    (((toMultiHypergraphVertsEquiv H) hV).symm v) = (adjMatrix H) u v
  by_cases huv : u = v
  · subst huv; rw [(MultiHypergraph.adjMatrix_apply_self ((toMultiHypergraph H) hV)),
    (adjMatrix_apply_self H)]
  · have hne : ((toMultiHypergraphVertsEquiv H) hV).symm u ≠
        ((toMultiHypergraphVertsEquiv H) hV).symm v :=
      fun h ↦ huv (((toMultiHypergraphVertsEquiv H) hV).symm.injective h)
    rw [(MultiHypergraph.adjMatrix_apply_of_ne ((toMultiHypergraph H) hV)) hne,
      (adjMatrix_apply_of_ne H) huv]
    change ((MultiHypergraph.setDegree ((toMultiHypergraph H) hV)) {(u : V), (v : V)} : ℝ) =
      ((setDegree H) {(u : V), (v : V)} : ℝ)
    rw [(toMultiHypergraph_setDegree H) hV]

@[simp] theorem toMultiHypergraph_charpoly (H : Hypergraph V) (hV : V(H).Finite) :
    (MultiHypergraph.charpoly ((toMultiHypergraph H) hV)) = (charpoly H) := by
  classical
  let _ : Fintype V(H) := hV.fintype
  rw [(MultiHypergraph.charpoly_eq_adjMatrix_charpoly ((toMultiHypergraph H) hV)),
    (charpoly_eq_adjMatrix_charpoly H),
    ← (reindex_toMultiHypergraph_adjMatrix H) hV, Matrix.charpoly_reindex]

/-- `H.toMultiHypergraph hV` has the same adjacency energy as `H`. -/
@[simp] theorem toMultiHypergraph_energy (H : Hypergraph V) (hV : V(H).Finite) :
    (MultiHypergraph.energy ((toMultiHypergraph H) hV)) = (energy H) := by
  classical
  let _ : Fintype V(H) := hV.fintype
  rw [(MultiHypergraph.energy_eq_charpolyEnergy_adjMatrix ((toMultiHypergraph H) hV)),
    (energy_eq_charpolyEnergy_adjMatrix H)]
  exact Matrix.charpolyEnergy_eq_of_charpoly_eq (by
    rw [← (MultiHypergraph.charpoly_eq_adjMatrix_charpoly ((toMultiHypergraph H) hV)),
      ← (charpoly_eq_adjMatrix_charpoly H), (toMultiHypergraph_charpoly H) hV])

theorem toMultiHypergraph_adj_iff (H : Hypergraph V) (hV : V(H).Finite) {u v : V} :
    ((toMultiHypergraph H) hV).Adj u v ↔ H.Adj u v := by
  rw [MultiHypergraph.adj_def, Hypergraph.Adj]
  refine ⟨fun ⟨e, he, hu, hv⟩ ↦ ?_, fun ⟨e, he, hu, hv⟩ ↦ ?_⟩
  · have heE := ((mem_toMultiHypergraph_edges_iff H) hV).mp he
    have hcoe := (coe_toMultiHypergraph_inc_of_mem H) hV heE
    exact ⟨e, heE, hcoe ▸ Finset.mem_coe.mpr hu, hcoe ▸ Finset.mem_coe.mpr hv⟩
  · have hcoe := (coe_toMultiHypergraph_inc_of_mem H) hV he
    exact ⟨e, ((mem_toMultiHypergraph_edges_iff H) hV).mpr he,
      Finset.mem_coe.mp (hcoe.symm ▸ hu), Finset.mem_coe.mp (hcoe.symm ▸ hv)⟩

theorem toMultiHypergraph_vertReachable_iff (H : Hypergraph V) (hV : V(H).Finite) {u v : V} :
    ((toMultiHypergraph H) hV).VertReachable u v ↔ H.VertReachable u v := by
  rw [MultiHypergraph.vertReachable_def, Hypergraph.vertReachable_def,
    toMultiHypergraph_verts, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  refine and_congr_right fun hu ↦ and_congr_right fun hv ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · clear hu hv
    induction h with
    | refl => exact .refl
    | tail _ ha ih => exact ih.tail (((toMultiHypergraph_adj_iff H) hV).mp ha)
  · clear hu hv
    induction h with
    | refl => exact .refl
    | tail _ ha ih => exact ih.tail (((toMultiHypergraph_adj_iff H) hV).mpr ha)

theorem toMultiHypergraph_isConnected_iff (H : Hypergraph V) (hV : V(H).Finite) :
    ((toMultiHypergraph H) hV).IsConnected ↔ H.IsConnected := by
  rw [MultiHypergraph.isConnected_def, Hypergraph.isConnected_def, toMultiHypergraph_verts,
    Set.Finite.toFinset_nonempty]
  exact and_congr_right fun _ ↦ ⟨fun h _ hu _ hv ↦
    ((toMultiHypergraph_vertReachable_iff H) hV).mp
      (h (hV.mem_toFinset.mpr hu) (hV.mem_toFinset.mpr hv)),
    fun h _ hu _ hv ↦ ((toMultiHypergraph_vertReachable_iff H) hV).mpr
      (h (hV.mem_toFinset.mp hu) (hV.mem_toFinset.mp hv))⟩

end ToMultiHypergraph

end Hypergraph

end Papers.arxiv_2106_07042
