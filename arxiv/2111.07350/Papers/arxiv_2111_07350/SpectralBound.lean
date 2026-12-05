module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.LeastEigenvalue
public import PaperLib.LinearAlgebra.Matrix.ChebyshevGossip

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Eisfeld / De Bruyn–Suzuki Eigenvalue Sandwich for Connected Regular Graphs

This module formalizes the spectral bounds and equality characterizations of Eisfeld and
De Bruyn–Suzuki for the number `N` of ordered pairs of adjacent vertices inside a vertex subset
`Y` of a finite connected `k`-regular simple graph `G` on `v` vertices, with second largest
adjacency eigenvalue `θ⁺` and least adjacency eigenvalue `θ⁻`.

## Main declarations

- **Ordered adjacent pairs**: `Papers.arxiv_2111_07350.orderedAdjPairs`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_def`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_card_filter`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_empty`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_sum_card_filter`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_two_mul_card_edgeFinset_induce`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_mulVec_dotProduct`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_dotProduct_mulVec`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_mulVec_dotProduct_ite`.
- **Extremal nontrivial eigenvalues**: `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue`,
  `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue_def`,
  `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue_eq_adjEigenvalues`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_def`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_eq_adjEigenvalues`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_le_secondLargestAdjEigenvalue`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_le_adjEigenvalues`,
  `Papers.arxiv_2111_07350.adjEigenvalues_le_secondLargestAdjEigenvalue`.
- **Top eigenvalue simplicity for connected regular graphs**:
  `Papers.arxiv_2111_07350.isRegularOfDegree_abs_adjEigenvalues_le`,
  `Papers.arxiv_2111_07350.connected_eq_of_adjMatrix_mulVec_eq_degree_smul`,
  `Papers.arxiv_2111_07350.connected_adjEigenvalues_zero_eq_of_isRegularOfDegree`,
  `Papers.arxiv_2111_07350.connected_adjEigenvalues_lt_degree_of_pos`,
  `Papers.arxiv_2111_07350.connected_secondLargestAdjEigenvalue_lt_of_isRegularOfDegree`,
  `Papers.arxiv_2111_07350.connected_leastAdjEigenvalue_lt_zero_of_isRegularOfDegree`,
  `Papers.arxiv_2111_07350.connected_leastAdjEigenvalue_lt_of_isRegularOfDegree`.
- **Eigenvalue sandwich and equality characterizations**:
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_le_orderedAdjPairs`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_bounds_of_isRegularOfDegree`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_le_orderedAdjPairs_of_nonempty`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add_of_nonempty`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_bounds_of_nonempty`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff`,
  `Papers.arxiv_2111_07350.indicator_sub_card_div_smul_one_ne_zero`.
- **Sharpness and non-vacuity witnesses on `cycleGraph 4`**:
  `Papers.arxiv_2111_07350.adjEigenvalues_cycleGraph_four`,
  `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue_cycleGraph_four`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_cycleGraph_four`,
  `Papers.arxiv_2111_07350.cycleGraph_four_lower_sharp_witness`,
  `Papers.arxiv_2111_07350.cycleGraph_four_upper_sharp_witness`,
  `Papers.arxiv_2111_07350.cycleGraph_four_strict_witness`.

## Source correspondence

Corresponds to `text12.tex`, Section 1:
- `\label{eq:Y}`: `Papers.arxiv_2111_07350.orderedAdjPairs`,
  `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_le_orderedAdjPairs`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_bounds_of_isRegularOfDegree`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_le_orderedAdjPairs_of_nonempty`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add_of_nonempty`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_bounds_of_nonempty`,
  `Papers.arxiv_2111_07350.leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff`,
  `Papers.arxiv_2111_07350.orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Finset
open SimpleGraph
open scoped InnerProductSpace Matrix Polynomial

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree V G l₁ d ↔ @IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl
  rfl

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @adjEigenvalues V _ d₁ G r₁ = @adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr
  rfl

private lemma eigenvalues₀_eq_of_orthonormalBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext
      intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congrFun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar :
      A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-! ### 1. Ordered Adjacent Pairs in a Vertex Subset -/

section OrderedAdjPairs

/-- The number `N` of ordered pairs `(u, v) ∈ Y × Y` of adjacent vertices in `G`. -/
noncomputable def orderedAdjPairs {V : Type*} (G : SimpleGraph V) (Y : Finset V) : ℕ :=
  Set.ncard {p : V × V | p.1 ∈ Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2}

/-- Definitional expansion of `Papers.arxiv_2111_07350.orderedAdjPairs`. -/
theorem orderedAdjPairs_def {V : Type*} (G : SimpleGraph V) (Y : Finset V) :
    orderedAdjPairs G Y = Set.ncard {p : V × V | p.1 ∈ Y ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2} :=
  rfl

/-- Under a decidable adjacency relation, `orderedAdjPairs G Y` equals the cardinality of
`(Y ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2`. -/
@[simp, grind =]
theorem orderedAdjPairs_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) :
    orderedAdjPairs G Y = ((Y ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card := by
  rw [orderedAdjPairs_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨u, v⟩
  simp [Finset.mem_product, and_assoc]

/-- The empty vertex subset has `0` ordered adjacent pairs. -/
@[simp]
theorem orderedAdjPairs_empty {V : Type*} (G : SimpleGraph V) :
    orderedAdjPairs G ∅ = 0 := by
  classical
  simp

/-- Row-sum formula for `orderedAdjPairs G Y` as `∑ u ∈ Y, (Y.filter (G.Adj u)).card`. -/
theorem orderedAdjPairs_eq_sum_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) :
    orderedAdjPairs G Y = ∑ u ∈ Y, (Y.filter (G.Adj u)).card := by
  rw [orderedAdjPairs_eq_card_filter, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter]

/-- Twice the number of undirected edges of the induced subgraph `G[Y]` equals
`orderedAdjPairs G Y`. -/
theorem orderedAdjPairs_eq_two_mul_card_edgeFinset_induce {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) :
    orderedAdjPairs G Y = 2 * (G.induce (Y : Set V)).edgeFinset.card := by
  rw [orderedAdjPairs_eq_sum_card_filter]
  have hdeg : ∑ u ∈ Y, (Y.filter (G.Adj u)).card =
      ∑ u : (Y : Set V), (G.induce (Y : Set V)).degree u := by
    rw [← Finset.sum_coe_sort Y]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have heq : Y.filter (G.Adj u.1) =
        ((G.induce (Y : Set V)).neighborFinset u).map (.subtype (· ∈ (Y : Set V))) := by
      ext v
      simp [and_comm]
    rw [heq, Finset.card_map, card_neighborFinset_eq_degree]
  rw [hdeg, (G.induce (Y : Set V)).sum_degrees_eq_twice_card_edges]

/-- Quadratic-form identity for `orderedAdjPairs G Y` with `(Y : Set V).indicator 1`. -/
theorem orderedAdjPairs_eq_mulVec_dotProduct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) :
    (G.adjMatrix ℝ *ᵥ (Y : Set V).indicator 1) ⬝ᵥ (Y : Set V).indicator 1 =
      (orderedAdjPairs G Y : ℝ) := by
  classical
  have hsum :
      (G.adjMatrix ℝ *ᵥ (Y : Set V).indicator 1) ⬝ᵥ (Y : Set V).indicator 1 =
        ∑ u ∈ Y, ∑ v ∈ Y, if G.Adj u v then (1 : ℝ) else 0 := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Set.indicator_apply, Pi.one_apply,
      Finset.mem_coe, mul_ite, mul_one, mul_zero]
    calc ∑ u : V, (if u ∈ Y then ∑ v : V, (if v ∈ Y then if G.Adj u v then (1 : ℝ) else 0 else 0)
            else 0)
        = ∑ u ∈ Y, ∑ v : V, (if v ∈ Y then if G.Adj u v then (1 : ℝ) else 0 else 0) := by
          simp [Finset.sum_ite_mem]
      _ = ∑ u ∈ Y, ∑ v ∈ Y, if G.Adj u v then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [Finset.sum_ite_mem]
  rw [hsum, orderedAdjPairs_eq_sum_card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Symmetric quadratic-form identity
`χ ⬝ᵥ (G.adjMatrix ℝ *ᵥ χ) = (orderedAdjPairs G Y : ℝ)`. -/
theorem orderedAdjPairs_eq_dotProduct_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) :
    (Y : Set V).indicator 1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ (Y : Set V).indicator 1) =
      (orderedAdjPairs G Y : ℝ) := by
  rw [dotProduct_comm, orderedAdjPairs_eq_mulVec_dotProduct]

/-- Quadratic-form identity for `orderedAdjPairs G Y` using `if v ∈ Y then 1 else 0` under
`[DecidableEq V]`. -/
theorem orderedAdjPairs_eq_mulVec_dotProduct_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    (G.adjMatrix ℝ *ᵥ fun v ↦ if v ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (fun v ↦ if v ∈ Y then (1 : ℝ) else 0) =
      (orderedAdjPairs G Y : ℝ) := by
  have hind : (Y : Set V).indicator (1 : V → ℝ) = fun v ↦ if v ∈ Y then 1 else 0 := by
    ext v
    simp [Set.indicator_apply]
  rw [← hind]
  exact orderedAdjPairs_eq_mulVec_dotProduct G Y

end OrderedAdjPairs

/-! ### 2. Second Largest and Least Adjacency Eigenvalues -/

section ExtremalEigenvalues

/-- The second largest real adjacency eigenvalue `θ⁺` of a finite simple graph `G` on at least
two vertices. -/
noncomputable def secondLargestAdjEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V)
    (_hcard : 1 < Fintype.card V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  Matrix.secondLargestEigenvalue G.isHermitian_adjMatrix_real

/-- Definitional expansion of `Papers.arxiv_2111_07350.secondLargestAdjEigenvalue`. -/
theorem secondLargestAdjEigenvalue_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 1 < Fintype.card V) :
    secondLargestAdjEigenvalue G hcard =
      let _ := Classical.decEq V
      let _ := Classical.decRel G.Adj
      G.adjEigenvalues ⟨1, hcard⟩ := by
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  rw [secondLargestAdjEigenvalue, Matrix.secondLargestEigenvalue_def,
    dite_eq_left (by omega : 2 ≤ Fintype.card V), ← SimpleGraph.adjEigenvalues_def]

/-- Under decidable vertex equality and adjacency, `secondLargestAdjEigenvalue G hcard` equals
`G.adjEigenvalues ⟨1, hcard⟩`. -/
@[simp, grind =]
theorem secondLargestAdjEigenvalue_eq_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 < Fintype.card V) :
    secondLargestAdjEigenvalue G hcard = G.adjEigenvalues ⟨1, hcard⟩ := by
  rw [secondLargestAdjEigenvalue_def]
  exact congrFun (adjEigenvalues_congr _ _ _ _) _

private lemma simpleGraph_leastAdjEigenvalue_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e₁ e₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @SimpleGraph.leastAdjEigenvalue V _ e₁ G r₁ =
      @SimpleGraph.leastAdjEigenvalue V _ e₂ G r₂ := by
  have he : e₁ = e₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst he
  exact SimpleGraph.leastAdjEigenvalue_congr r₁ r₂

/-- The least real adjacency eigenvalue `θ⁻` of a finite simple graph `G` on at least two
vertices. -/
noncomputable def leastAdjEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V)
    (_hcard : 1 < Fintype.card V) : ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  G.leastAdjEigenvalue

/-- Definitional expansion of `Papers.arxiv_2111_07350.leastAdjEigenvalue`. -/
theorem leastAdjEigenvalue_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 1 < Fintype.card V) :
    leastAdjEigenvalue G hcard =
      let _ := Classical.decEq V
      let _ := Classical.decRel G.Adj
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact SimpleGraph.leastAdjEigenvalue_eq_adjEigenvalues_last G

/-- Under decidable vertex equality and adjacency, `leastAdjEigenvalue G hcard` equals
`G.adjEigenvalues ⟨Fintype.card V - 1, _⟩`. -/
@[simp, grind =]
theorem leastAdjEigenvalue_eq_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 < Fintype.card V) :
    leastAdjEigenvalue G hcard =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [leastAdjEigenvalue, simpleGraph_leastAdjEigenvalue_congr _ ‹_› _ ‹_›,
    SimpleGraph.leastAdjEigenvalue_eq_adjEigenvalues_last]

/-- On any finite simple graph with at least two vertices, `θ⁻ ≤ θ⁺`. -/
theorem leastAdjEigenvalue_le_secondLargestAdjEigenvalue {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hcard : 1 < Fintype.card V) :
    leastAdjEigenvalue G hcard ≤ secondLargestAdjEigenvalue G hcard := by
  classical
  simp only [leastAdjEigenvalue_eq_adjEigenvalues, secondLargestAdjEigenvalue_eq_adjEigenvalues]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))

/-- Every real adjacency eigenvalue of `G` is at least `leastAdjEigenvalue G hcard`. -/
theorem leastAdjEigenvalue_le_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 < Fintype.card V)
    (i : Fin (Fintype.card V)) :
    leastAdjEigenvalue G hcard ≤ G.adjEigenvalues i := by
  rw [leastAdjEigenvalue_eq_adjEigenvalues]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Every real adjacency eigenvalue of `G` beyond index `0` is at most
`secondLargestAdjEigenvalue G hcard`. -/
theorem adjEigenvalues_le_secondLargestAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 < Fintype.card V)
    {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    G.adjEigenvalues i ≤ secondLargestAdjEigenvalue G hcard := by
  rw [secondLargestAdjEigenvalue_eq_adjEigenvalues]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hi)

end ExtremalEigenvalues

/-! ### 3. Simplicity of the Top Eigenvalue `k` for Connected Regular Graphs -/

section ConnectedRegularSpectrum

private lemma adjMatrix_mulVec_const_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
  ext v
  simpa [Pi.one_def] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)

private lemma spectral_quad_and_residual_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (y : V → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    (y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (inner ℝ (b j) yL) ^ 2) ∧
      (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
        ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (inner ℝ (b j) yL) ^ 2) ∧
      (‖Matrix.toEuclideanLin (G.adjMatrix ℝ) yL - μ • yL‖ ^ 2 =
        ∑ j : Fin (Fintype.card V), (G.adjEigenvalues j - μ) ^ 2 * (inner ℝ (b j) yL) ^ 2) := by
  intro e b yL
  let hA := G.isHermitian_adjMatrix_real
  have hnorm_eq : ∀ f : V → ℝ, ‖WithLp.toLp 2 f‖ ^ 2 = f ⬝ᵥ f := fun f ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hnorm_y : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V), (inner ℝ (b j) yL) ^ 2 := by
    rw [← hnorm_eq y, ← b.sum_sq_norm_inner_right yL]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
  let T := Matrix.toEuclideanLin (G.adjMatrix ℝ)
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hb_eig : ∀ j : Fin (Fintype.card V), T (b j) = G.adjEigenvalues j • b j := fun j ↦ by
    have heig_val : hA.eigenvalues (e j) = G.adjEigenvalues j := by
      simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def]
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
      hA.mulVec_eigenvectorBasis (e j)
  have hinner_T : ∀ j : Fin (Fintype.card V),
      inner ℝ (b j) (T yL) = G.adjEigenvalues j * inner ℝ (b j) yL := fun j ↦ by
    rw [← hT_symm (b j) yL, hb_eig j, inner_smul_left]
    simp
  have hquad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
      ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (inner ℝ (b j) yL) ^ 2 := by
    calc y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)
        = ⟪yL, T yL⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
          rfl
      _ = ⟪b.repr yL, b.repr (T yL)⟫_ℝ := (b.repr.inner_map_map _ _).symm
      _ = ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (inner ℝ (b j) yL) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, OrthonormalBasis.repr_apply_apply, hinner_T]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hres : ‖T yL - μ • yL‖ ^ 2 =
      ∑ j : Fin (Fintype.card V), (G.adjEigenvalues j - μ) ^ 2 * (inner ℝ (b j) yL) ^ 2 := by
    rw [← LinearIsometryEquiv.norm_map b.repr, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, OrthonormalBasis.repr_apply_apply, hinner_T]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm_y, hquad, hres⟩

/-- Every real adjacency eigenvalue of a `k`-regular finite simple graph satisfies `|θ| ≤ k`. -/
theorem isRegularOfDegree_abs_adjEigenvalues_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (k : ℝ) := by
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v : V → ℝ := ⇑(hA.eigenvectorBasis (e i))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hzero : hA.eigenvectorBasis (e i) = 0 := by
      ext u
      exact congrFun h0 u
    exact hA.eigenvectorBasis.orthonormal.ne_zero (e i) hzero
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hv_ne
  have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun x ↦ |v x|)
    hne_univ
  have hu_pos : 0 < |v u| := (abs_pos.mpr hv₀).trans_le (hu_max v₀ (Finset.mem_univ v₀))
  have heig : G.adjMatrix ℝ *ᵥ v = G.adjEigenvalues i • v := by
    simpa [v, Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def] using
      hA.mulVec_eigenvectorBasis (e i)
  have hrow : G.adjEigenvalues i * v u = ∑ w ∈ G.neighborFinset u, v w := by
    have hu := congrFun heig u
    simpa [SimpleGraph.adjMatrix_mulVec_apply] using hu.symm
  have hmul : |G.adjEigenvalues i| * |v u| ≤ (k : ℝ) * |v u| := by
    calc |G.adjEigenvalues i| * |v u|
        = |G.adjEigenvalues i * v u| := (abs_mul _ _).symm
      _ = |∑ w ∈ G.neighborFinset u, v w| := by rw [hrow]
      _ ≤ ∑ w ∈ G.neighborFinset u, |v w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ G.neighborFinset u, |v u| :=
          Finset.sum_le_sum fun w _ ↦ hu_max w (Finset.mem_univ w)
      _ = (k : ℝ) * |v u| := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq u, nsmul_eq_mul]
  exact le_of_mul_le_mul_right hmul hu_pos

/-- On a finite connected `k`-regular graph, every real `k`-eigenvector of `G.adjMatrix ℝ` is
constant across all vertices. -/
theorem connected_eq_of_adjMatrix_mulVec_eq_degree_smul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {f : V → ℝ} (hf : G.adjMatrix ℝ *ᵥ f = (k : ℝ) • f)
    (u v : V) :
    f u = f v := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀, -, hv₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) f Finset.univ_nonempty
  have hstep : ∀ a b : V, G.Adj a b → f a = f v₀ → f b = f v₀ := by
    intro a b hab ha
    have hrow : ∑ w ∈ G.neighborFinset a, f w = (k : ℝ) * f v₀ := by
      have hcon := congrFun hf a
      simpa [SimpleGraph.adjMatrix_mulVec_apply, ha] using hcon
    have hconst : ∑ _w ∈ G.neighborFinset a, f v₀ = (k : ℝ) * f v₀ := by
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg.degree_eq a, nsmul_eq_mul]
    have hdiff : ∑ w ∈ G.neighborFinset a, (f v₀ - f w) = 0 := by
      rw [Finset.sum_sub_distrib, hconst, hrow, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      sub_nonneg.mpr (hv₀_max w (Finset.mem_univ w))).mp hdiff b
      ((G.mem_neighborFinset a b).mpr hab)
    exact (sub_eq_zero.mp hterm).symm
  have hwalk : ∀ {a b : V}, G.Walk a b → f a = f v₀ → f b = f v₀ := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep _ _ hadj ha)
  have hfu : f u = f v₀ := by
    obtain ⟨p⟩ := hconn v₀ u
    exact hwalk p rfl
  have hfv : f v = f v₀ := by
    obtain ⟨p⟩ := hconn v₀ v
    exact hwalk p rfl
  exact hfu.trans hfv.symm

/-- For a finite connected `k`-regular graph, the largest real adjacency eigenvalue equals `k`. -/
theorem connected_adjEigenvalues_zero_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ = (k : ℝ) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩
  have hle : G.adjEigenvalues i₀ ≤ (k : ℝ) :=
    (le_abs_self _).trans (isRegularOfDegree_abs_adjEigenvalues_le hreg i₀)
  have hge : (k : ℝ) ≤ G.adjEigenvalues i₀ := by
    let ones : V → ℝ := 1
    have : Nonempty V := hconn.nonempty
    have hones_pos : 0 < ones ⬝ᵥ ones := by simp [ones, dotProduct, Fintype.card_pos]
    obtain ⟨hnorm, hquad, _⟩ := spectral_quad_and_residual_sq G 0 ones
    have hray : (k : ℝ) * (ones ⬝ᵥ ones) ≤ G.adjEigenvalues i₀ * (ones ⬝ᵥ ones) := by
      have hlhs : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) = (k : ℝ) * (ones ⬝ᵥ ones) := by
        rw [adjMatrix_mulVec_const_one hreg, dotProduct_smul, smul_eq_mul]
      rw [← hlhs, hquad, hnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
          (sq_nonneg _)
    exact le_of_mul_le_mul_right hray hones_pos
  exact le_antisymm hle hge

private lemma inner_eigenvectorBasis_zero_eq_zero_of_sum_zero {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {z : V → ℝ} (hz : ∑ v : V, z v = 0) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩
    inner ℝ (b i₀) (WithLp.toLp 2 z) = 0 := by
  intro e b i₀
  let hA := G.isHermitian_adjMatrix_real
  have hb0_eig : G.adjMatrix ℝ *ᵥ ⇑(b i₀) = (k : ℝ) • ⇑(b i₀) := by
    have hev := hA.mulVec_eigenvectorBasis (e i₀)
    have heig : hA.eigenvalues (e i₀) = (k : ℝ) := by
      have h0 := connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg
      simpa [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def] using h0
    simpa [b, OrthonormalBasis.reindex_apply, heig] using hev
  obtain ⟨v₀⟩ := hconn.nonempty
  have hb0_const : ∀ v : V, (b i₀) v = (b i₀) v₀ := fun v ↦
    connected_eq_of_adjMatrix_mulVec_eq_degree_smul hconn hreg hb0_eig v v₀
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  calc ∑ v : V, z v * (b i₀) v
      = ∑ v : V, z v * (b i₀) v₀ := Finset.sum_congr rfl fun v _ ↦ by rw [hb0_const v]
    _ = (∑ v : V, z v) * (b i₀) v₀ := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [hz, zero_mul]

/-- For a finite connected `k`-regular graph, every real adjacency eigenvalue beyond index `0` is
strictly less than `k`. -/
theorem connected_adjEigenvalues_lt_degree_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    G.adjEigenvalues i < (k : ℝ) := by
  have : Nonempty V := hconn.nonempty
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hle : G.adjEigenvalues i ≤ (k : ℝ) := by
    rw [← connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg]
    exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb0_eig : G.adjMatrix ℝ *ᵥ ⇑(b i₀) = (k : ℝ) • ⇑(b i₀) := by
    have hev := hA.mulVec_eigenvectorBasis (e i₀)
    have h0 := connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn hreg
    have heig : hA.eigenvalues (e i₀) = (k : ℝ) := by
      simpa [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def, i₀] using h0
    simpa [b, OrthonormalBasis.reindex_apply, heig] using hev
  have hbi_eig : G.adjMatrix ℝ *ᵥ ⇑(b i) = (k : ℝ) • ⇑(b i) := by
    have hev := hA.mulVec_eigenvectorBasis (e i)
    have heig : hA.eigenvalues (e i) = (k : ℝ) := by
      simpa [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def] using heq
    simpa [b, OrthonormalBasis.reindex_apply, heig] using hev
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hb0_const : ∀ v : V, (b i₀) v = (b i₀) v₀ := fun v ↦
    connected_eq_of_adjMatrix_mulVec_eq_degree_smul hconn hreg hb0_eig v v₀
  have hbi_const : ∀ v : V, (b i) v = (b i) v₀ := fun v ↦
    connected_eq_of_adjMatrix_mulVec_eq_degree_smul hconn hreg hbi_eig v v₀
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb0_norm : (Fintype.card V : ℝ) * (b i₀ v₀) ^ 2 = 1 := by
    have hn : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [hb0_const, Real.norm_eq_abs, sq_abs, Finset.sum_const, nsmul_eq_mul] using hn
  have hbi_norm : (Fintype.card V : ℝ) * (b i v₀) ^ 2 = 1 := by
    have hn : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn
    simpa [hbi_const, Real.norm_eq_abs, sq_abs, Finset.sum_const, nsmul_eq_mul] using hn
  have hine : i₀ ≠ i := fun h ↦ absurd (congrArg Fin.val h) hi.ne
  have horth : inner ℝ (b i₀) (b i) = 0 := b.orthonormal.2 hine
  rw [PiLp.inner_apply] at horth
  have hprod0 : (Fintype.card V : ℝ) * (b i v₀ * b i₀ v₀) = 0 := by
    simpa [RCLike.inner_apply, conj_trivial, hb0_const, hbi_const, Finset.sum_const,
      nsmul_eq_mul] using horth
  have hb0_ne : b i₀ v₀ ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero, mul_zero] at hb0_norm
    exact zero_ne_one hb0_norm
  have hbi_ne : b i v₀ ≠ 0 := by
    intro h0
    rw [h0, sq, mul_zero, mul_zero] at hbi_norm
    exact zero_ne_one hbi_norm
  have hmul_ne : (Fintype.card V : ℝ) * (b i v₀ * b i₀ v₀) ≠ 0 :=
    mul_ne_zero hcard_ne (mul_ne_zero hbi_ne hb0_ne)
  exact hmul_ne hprod0

/-- For a finite connected `k`-regular graph on at least two vertices, `θ⁺ < k`. -/
theorem connected_secondLargestAdjEigenvalue_lt_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) :
    secondLargestAdjEigenvalue G hcard < (k : ℝ) := by
  classical
  rw [secondLargestAdjEigenvalue_eq_adjEigenvalues]
  exact connected_adjEigenvalues_lt_degree_of_pos hconn ((isRegularOfDegree_congr _ _ k).mp hreg)
    (i := ⟨1, hcard⟩) zero_lt_one

/-- For a finite connected `k`-regular graph on at least two vertices, `θ⁻ < 0`. -/
theorem connected_leastAdjEigenvalue_lt_zero_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) :
    leastAdjEigenvalue G hcard < 0 := by
  classical
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    obtain ⟨v₀⟩ := hconn.nonempty
    have hdeg0 : G.degree v₀ = 0 := (hreg.degree_eq v₀).trans hk_eq
    have hnf_empty : G.neighborFinset v₀ = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hdeg0]
    have hsub : Subsingleton V := ⟨fun u v ↦ by
      have hu : u = v₀ := by
        obtain ⟨p⟩ := hconn v₀ u
        cases p with
        | nil => rfl
        | cons hadj _ =>
          have hmem : _ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset _ _).mpr hadj
          rw [hnf_empty] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      have hv : v = v₀ := by
        obtain ⟨p⟩ := hconn v₀ v
        cases p with
        | nil => rfl
        | cons hadj _ =>
          have hmem : _ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset _ _).mpr hadj
          rw [hnf_empty] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      exact hu.trans hv.symm⟩
    have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩
  have hsum := G.sum_adjEigenvalues_eq_zero
  rw [← Finset.add_sum_erase Finset.univ G.adjEigenvalues (Finset.mem_univ i₀),
    connected_adjEigenvalues_zero_eq_of_isRegularOfDegree hconn
      ((isRegularOfDegree_congr _ _ k).mp hreg)]
    at hsum
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have htail : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i < 0 := by linarith
  have hex : ∃ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i < 0 := by
    by_contra hnone
    push Not at hnone
    exact absurd (Finset.sum_nonneg hnone) htail.not_ge
  obtain ⟨i, _, hi_lt⟩ := hex
  exact (leastAdjEigenvalue_le_adjEigenvalues G hcard i).trans_lt hi_lt

/-- For a finite connected `k`-regular graph on at least two vertices, `θ⁻ < k`. -/
theorem connected_leastAdjEigenvalue_lt_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) :
    leastAdjEigenvalue G hcard < (k : ℝ) :=
  (leastAdjEigenvalue_le_secondLargestAdjEigenvalue G hcard).trans_lt
    (connected_secondLargestAdjEigenvalue_lt_of_isRegularOfDegree hconn hreg hcard)

end ConnectedRegularSpectrum

/-! ### 4. Eisfeld / De Bruyn–Suzuki Eigenvalue Sandwich and Equality Characterization -/

section EigenvalueSandwich

private lemma centered_indicator_identities {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (Y : Finset V) :
    let v : ℝ := Fintype.card V
    let y : ℝ := Y.card
    let z : V → ℝ := (Y : Set V).indicator 1 - (y / v) • (1 : V → ℝ)
    (∑ x : V, z x = 0) ∧
      (z ⬝ᵥ z = y - y ^ 2 / v) ∧
      (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = (orderedAdjPairs G Y : ℝ) - (k : ℝ) * y ^ 2 / v) := by
  classical
  intro v y z
  have : Nonempty V := hconn.nonempty
  have hv_pos : 0 < v := Nat.cast_pos.mpr Fintype.card_pos
  have hv_ne : v ≠ 0 := hv_pos.ne'
  let χ : V → ℝ := (Y : Set V).indicator 1
  have hχ_sum : ∑ x : V, χ x = y := by
    simp [χ, Set.indicator_apply, Finset.sum_ite_mem, y]
  have hχ_dot_χ : χ ⬝ᵥ χ = y := by
    have hmul : ∀ x : V, χ x * χ x = χ x := fun x ↦ by
      simp only [χ, Set.indicator_apply, Pi.one_apply]
      split_ifs <;> ring
    simp only [dotProduct, hmul, hχ_sum]
  have h1_dot_1 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = v := by simp [dotProduct, v]
  have hχ_dot_1 : χ ⬝ᵥ (1 : V → ℝ) = y := by simpa [dotProduct] using hχ_sum
  have hz_sum : ∑ x : V, z x = 0 := by
    have hsub : ∑ x : V, z x = (∑ x : V, χ x) - ∑ _x : V, y / v := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [z, χ]
    rw [hsub, hχ_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change y - v * (y / v) = 0
    field_simp [hv_ne]
    ring
  have hz_dot_1 : z ⬝ᵥ (1 : V → ℝ) = 0 := by simpa [dotProduct] using hz_sum
  have hχ_eq : χ = z + (y / v) • (1 : V → ℝ) := by
    ext x
    simp [z, χ]
  have hz_dot_z : z ⬝ᵥ z = y - y ^ 2 / v := by
    have hexp : χ ⬝ᵥ χ = z ⬝ᵥ z + 2 * (y / v) * (z ⬝ᵥ (1 : V → ℝ)) +
        (y / v) ^ 2 * ((1 : V → ℝ) ⬝ᵥ (1 : V → ℝ)) := by
      conv_lhs => rw [hχ_eq]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (1 : V → ℝ) z]
      ring
    rw [hχ_dot_χ, hz_dot_1, h1_dot_1] at hexp
    have hsq : (y / v) ^ 2 * v = y ^ 2 / v := by field_simp [hv_ne]
    linarith
  have hA1 : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) :=
    adjMatrix_mulVec_const_one hreg
  have hzA1 : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) = 0 := by
    rw [hA1, dotProduct_smul, smul_eq_mul, hz_dot_1, mul_zero]
  have h1Az : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = 0 := by
    rw [← (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hzA1]
  have hquad : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = (orderedAdjPairs G Y : ℝ) - (k : ℝ) * y ^ 2 / v := by
    have hexp : χ ⬝ᵥ (G.adjMatrix ℝ *ᵥ χ) =
        z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) + (y / v) * (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ))) +
          (y / v) * ((1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ z)) +
          (y / v) ^ 2 * ((1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : V → ℝ))) := by
      conv_lhs => rw [hχ_eq]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [orderedAdjPairs_eq_dotProduct_mulVec G Y, hzA1, h1Az, hA1, dotProduct_smul, smul_eq_mul,
      h1_dot_1] at hexp
    have hsq : (y / v) ^ 2 * ((k : ℝ) * v) = (k : ℝ) * y ^ 2 / v := by field_simp [hv_ne]
    linarith
  exact ⟨hz_sum, hz_dot_z, hquad⟩

private lemma centered_rayleigh_sandwich_and_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) {z : V → ℝ}
    (hz : ∑ v : V, z v = 0) :
    (leastAdjEigenvalue G hcard * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ∧
      z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ secondLargestAdjEigenvalue G hcard * (z ⬝ᵥ z)) ∧
    (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = leastAdjEigenvalue G hcard * (z ⬝ᵥ z) →
      G.adjMatrix ℝ *ᵥ z = leastAdjEigenvalue G hcard • z) ∧
    (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = secondLargestAdjEigenvalue G hcard * (z ⬝ᵥ z) →
      G.adjMatrix ℝ *ᵥ z = secondLargestAdjEigenvalue G hcard • z) := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  let zL : EuclideanSpace ℝ V := WithLp.toLp 2 z
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩
  have hb0 : inner ℝ (b i₀) zL = 0 :=
    inner_eigenvectorBasis_zero_eq_zero_of_sum_zero hconn hreg hz
  let θ_lo := leastAdjEigenvalue G hcard
  let θ_hi := secondLargestAdjEigenvalue G hcard
  obtain ⟨hnorm_lo, hquad_lo, hres_lo⟩ := spectral_quad_and_residual_sq G θ_lo z
  obtain ⟨_, _, hres_hi⟩ := spectral_quad_and_residual_sq G θ_hi z
  change z ⬝ᵥ z = ∑ j : Fin (Fintype.card V), (inner ℝ (b j) zL) ^ 2 at hnorm_lo
  change z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
    ∑ j : Fin (Fintype.card V), G.adjEigenvalues j * (inner ℝ (b j) zL) ^ 2 at hquad_lo
  change ‖Matrix.toEuclideanLin (G.adjMatrix ℝ) zL - θ_lo • zL‖ ^ 2 =
    ∑ j : Fin (Fintype.card V),
      (G.adjEigenvalues j - θ_lo) ^ 2 * (inner ℝ (b j) zL) ^ 2 at hres_lo
  change ‖Matrix.toEuclideanLin (G.adjMatrix ℝ) zL - θ_hi • zL‖ ^ 2 =
    ∑ j : Fin (Fintype.card V),
      (G.adjEigenvalues j - θ_hi) ^ 2 * (inner ℝ (b j) zL) ^ 2 at hres_hi
  have hnorm_erase : z ⬝ᵥ z = ∑ j ∈ Finset.univ.erase i₀, (inner ℝ (b j) zL) ^ 2 := by
    rw [hnorm_lo, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hb0]
    simp
  have hquad_erase : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) =
      ∑ j ∈ Finset.univ.erase i₀, G.adjEigenvalues j * (inner ℝ (b j) zL) ^ 2 := by
    rw [hquad_lo, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hb0]
    simp
  have hle_lo : ∀ j : Fin (Fintype.card V), θ_lo ≤ G.adjEigenvalues j :=
    leastAdjEigenvalue_le_adjEigenvalues G hcard
  have hle_hi : ∀ j ∈ Finset.univ.erase i₀, G.adjEigenvalues j ≤ θ_hi := fun j hj ↦ by
    have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0)
    exact adjEigenvalues_le_secondLargestAdjEigenvalue G hcard hj_pos
  have hlo : θ_lo * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
    rw [hnorm_erase, hquad_erase, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle_lo j) (sq_nonneg _)
  have hhi : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ θ_hi * (z ⬝ᵥ z) := by
    rw [hnorm_erase, hquad_erase, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hle_hi j hj) (sq_nonneg _)
  refine ⟨⟨hlo, hhi⟩, fun heq_lo ↦ ?_, fun heq_hi ↦ ?_⟩
  · have hdiff : ∑ j ∈ Finset.univ.erase i₀,
        (G.adjEigenvalues j - θ_lo) * (inner ℝ (b j) zL) ^ 2 = 0 := by
      have hsub : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) - θ_lo * (z ⬝ᵥ z) = 0 := sub_eq_zero.mpr heq_lo
      rw [hquad_erase, hnorm_erase, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
      simpa [sub_mul] using hsub
    have hterm : ∀ j ∈ Finset.univ.erase i₀,
        (G.adjEigenvalues j - θ_lo) * (inner ℝ (b j) zL) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hle_lo j)) (sq_nonneg _)).mp hdiff
    have hres0 : ‖Matrix.toEuclideanLin (G.adjMatrix ℝ) zL - θ_lo • zL‖ ^ 2 = 0 := by
      rw [hres_lo, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hb0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 := hterm j hj
      calc (G.adjEigenvalues j - θ_lo) ^ 2 * (inner ℝ (b j) zL) ^ 2
          = (G.adjEigenvalues j - θ_lo) *
              ((G.adjEigenvalues j - θ_lo) * (inner ℝ (b j) zL) ^ 2) := by
            ring
        _ = 0 := by rw [hj0, mul_zero]
    have hlin : Matrix.toEuclideanLin (G.adjMatrix ℝ) zL = θ_lo • zL :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hres0))
    exact funext fun v ↦ congrArg (fun x : EuclideanSpace ℝ V ↦ x v) hlin
  · have hdiff : ∑ j ∈ Finset.univ.erase i₀,
        (θ_hi - G.adjEigenvalues j) * (inner ℝ (b j) zL) ^ 2 = 0 := by
      have hsub : θ_hi * (z ⬝ᵥ z) - z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = 0 := sub_eq_zero.mpr heq_hi.symm
      rw [hnorm_erase, hquad_erase, Finset.mul_sum, ← Finset.sum_sub_distrib] at hsub
      simpa [sub_mul] using hsub
    have hterm : ∀ j ∈ Finset.univ.erase i₀,
        (θ_hi - G.adjEigenvalues j) * (inner ℝ (b j) zL) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (sub_nonneg.mpr (hle_hi j hj)) (sq_nonneg _)).mp hdiff
    have hres0 : ‖Matrix.toEuclideanLin (G.adjMatrix ℝ) zL - θ_hi • zL‖ ^ 2 = 0 := by
      rw [hres_hi, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hb0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 := hterm j hj
      calc (G.adjEigenvalues j - θ_hi) ^ 2 * (inner ℝ (b j) zL) ^ 2
          = (G.adjEigenvalues j - θ_hi) *
              -((θ_hi - G.adjEigenvalues j) * (inner ℝ (b j) zL) ^ 2) := by
            ring
        _ = 0 := by rw [hj0, neg_zero, mul_zero]
    have hlin : Matrix.toEuclideanLin (G.adjMatrix ℝ) zL = θ_hi • zL :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hres0))
    exact funext fun v ↦ congrArg (fun x : EuclideanSpace ℝ V ↦ x v) hlin

private lemma rayleigh_eq_iff_sandwich_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (Y : Finset V) (θ : ℝ) :
    let v : ℝ := Fintype.card V
    let y : ℝ := Y.card
    let z : V → ℝ := (Y : Set V).indicator 1 - (y / v) • (1 : V → ℝ)
    (θ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ↔
        θ * y + ((k : ℝ) - θ) / v * y ^ 2 ≤ (orderedAdjPairs G Y : ℝ)) ∧
      (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) ≤ θ * (z ⬝ᵥ z) ↔
        (orderedAdjPairs G Y : ℝ) ≤ θ * y + ((k : ℝ) - θ) / v * y ^ 2) ∧
      (z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = θ * (z ⬝ᵥ z) ↔
        θ * y + ((k : ℝ) - θ) / v * y ^ 2 = (orderedAdjPairs G Y : ℝ)) := by
  intro v y z
  have : Nonempty V := hconn.nonempty
  have hv_ne : v ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  obtain ⟨_, hz_dot, hz_quad⟩ := centered_indicator_identities G hconn hreg Y
  change z ⬝ᵥ z = y - y ^ 2 / v at hz_dot
  change z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = (orderedAdjPairs G Y : ℝ) - (k : ℝ) * y ^ 2 / v at hz_quad
  have halg : (orderedAdjPairs G Y : ℝ) - (k : ℝ) * y ^ 2 / v - θ * (y - y ^ 2 / v) =
      (orderedAdjPairs G Y : ℝ) - (θ * y + ((k : ℝ) - θ) / v * y ^ 2) := by
    field_simp [hv_ne]
    ring
  rw [hz_quad, hz_dot]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

/-- **Eisfeld / De Bruyn–Suzuki lower bound**: in a finite connected `k`-regular graph `G` on at
least two vertices, every subset `Y : Finset V` satisfies
`θ⁻ * |Y| + ((k - θ⁻) / |V|) * |Y|^2 ≤ N`. -/
theorem leastAdjEigenvalue_mul_add_le_orderedAdjPairs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) (Y : Finset V) :
    leastAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((k : ℝ) - leastAdjEigenvalue G hcard) / (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 ≤
      (orderedAdjPairs G Y : ℝ) := by
  classical
  obtain ⟨hz_sum, _, _⟩ :=
    centered_indicator_identities G hconn ((isRegularOfDegree_congr _ _ k).mp hreg) Y
  obtain ⟨⟨hlo, _⟩, _, _⟩ :=
    centered_rayleigh_sandwich_and_eq G hconn
      ((isRegularOfDegree_congr _ _ k).mp hreg) hcard hz_sum
  exact (rayleigh_eq_iff_sandwich_eq G hconn ((isRegularOfDegree_congr _ _ k).mp hreg) Y
    (leastAdjEigenvalue G hcard)).1.mp hlo

/-- **Eisfeld / De Bruyn–Suzuki upper bound**: in a finite connected `k`-regular graph `G` on at
least two vertices, every subset `Y : Finset V` satisfies
`N ≤ θ⁺ * |Y| + ((k - θ⁺) / |V|) * |Y|^2`. -/
theorem orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) (Y : Finset V) :
    (orderedAdjPairs G Y : ℝ) ≤
      secondLargestAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((k : ℝ) - secondLargestAdjEigenvalue G hcard) / (Fintype.card V : ℝ) *
          (Y.card : ℝ) ^ 2 := by
  classical
  obtain ⟨hz_sum, _, _⟩ :=
    centered_indicator_identities G hconn ((isRegularOfDegree_congr _ _ k).mp hreg) Y
  obtain ⟨⟨_, hhi⟩, _, _⟩ :=
    centered_rayleigh_sandwich_and_eq G hconn
      ((isRegularOfDegree_congr _ _ k).mp hreg) hcard hz_sum
  exact (rayleigh_eq_iff_sandwich_eq G hconn ((isRegularOfDegree_congr _ _ k).mp hreg) Y
    (secondLargestAdjEigenvalue G hcard)).2.1.mp hhi

/-- **Eisfeld / De Bruyn–Suzuki eigenvalue sandwich**: combined two-sided eigenvalue bound on `N`
for a finite connected `k`-regular graph on at least two vertices and any subset `Y : Finset V`.
-/
theorem orderedAdjPairs_bounds_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hcard : 1 < Fintype.card V) (Y : Finset V) :
    (leastAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((k : ℝ) - leastAdjEigenvalue G hcard) / (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 ≤
      (orderedAdjPairs G Y : ℝ)) ∧
    ((orderedAdjPairs G Y : ℝ) ≤
      secondLargestAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((k : ℝ) - secondLargestAdjEigenvalue G hcard) / (Fintype.card V : ℝ) *
          (Y.card : ℝ) ^ 2) :=
  ⟨leastAdjEigenvalue_mul_add_le_orderedAdjPairs G hconn hreg hcard Y,
    orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add G hconn hreg hcard Y⟩

/-- **Eisfeld / De Bruyn–Suzuki lower bound (nonempty proper subset form)**: derives
`1 < Fintype.card V` automatically from `Y.Nonempty` and `Y ⊂ Finset.univ`. -/
theorem leastAdjEigenvalue_mul_add_le_orderedAdjPairs_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {Y : Finset V} (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    leastAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - leastAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 ≤
      (orderedAdjPairs G Y : ℝ) :=
  leastAdjEigenvalue_mul_add_le_orderedAdjPairs G hconn hreg
    (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
      ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) Y

/-- **Eisfeld / De Bruyn–Suzuki upper bound (nonempty proper subset form)**: derives
`1 < Fintype.card V` automatically from `Y.Nonempty` and `Y ⊂ Finset.univ`. -/
theorem orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {Y : Finset V} (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    (orderedAdjPairs G Y : ℝ) ≤
      secondLargestAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - secondLargestAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 :=
  orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add G hconn hreg
    (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
      ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) Y

/-- **Eisfeld / De Bruyn–Suzuki eigenvalue sandwich (nonempty proper subset form)**: combined
two-sided bound deriving `1 < Fintype.card V` automatically from `Y.Nonempty` and
`Y ⊂ Finset.univ`. -/
theorem orderedAdjPairs_bounds_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {Y : Finset V} (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    (leastAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - leastAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 ≤
      (orderedAdjPairs G Y : ℝ)) ∧
    ((orderedAdjPairs G Y : ℝ) ≤
      secondLargestAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - secondLargestAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2) :=
  ⟨leastAdjEigenvalue_mul_add_le_orderedAdjPairs_of_nonempty G hconn hreg hYne hY,
    orderedAdjPairs_le_secondLargestAdjEigenvalue_mul_add_of_nonempty G hconn hreg hYne hY⟩

/-- For any nonempty proper subset `Y ⊂ Finset.univ`, the centered indicator vector
`1_Y - (|Y| / |V|) 1` is nonzero. -/
theorem indicator_sub_card_div_smul_one_ne_zero {V : Type*} [Fintype V] {Y : Finset V}
    (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    (Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ) ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := hYne
  have hlt : Y.card < Fintype.card V := (Finset.card_lt_card hY).trans_eq Finset.card_univ
  have hv_pos : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (lt_trans (Finset.card_pos.mpr ⟨u, hu⟩) hlt)
  have hu_eval := congrFun h0 u
  simp only [Pi.sub_apply, Set.indicator_of_mem (Finset.mem_coe.mpr hu), Pi.one_apply,
    Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, sub_eq_zero] at hu_eval
  have hdiv_lt : (Y.card : ℝ) / (Fintype.card V : ℝ) < 1 :=
    (div_lt_one hv_pos).mpr (Nat.cast_lt.mpr hlt)
  linarith

/-- **Lower-bound equality characterization**: for a nonempty proper subset `Y` of a finite
connected `k`-regular graph `G`, equality holds in the lower eigenvalue bound if and only if
`1_Y - (|Y| / |V|) 1` is a `θ⁻`-eigenvector of `G.adjMatrix ℝ`. -/
theorem leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {Y : Finset V} (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    leastAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - leastAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs G Y : ℝ) ↔
      G.adjMatrix ℝ *ᵥ
          ((Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)) =
        leastAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) •
          ((Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)) := by
  let hcard : 1 < Fintype.card V :=
    Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
      ((Finset.card_lt_card hY).trans_eq Finset.card_univ)
  let z : V → ℝ :=
    (Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)
  constructor
  · intro heq
    obtain ⟨hz_sum, _, _⟩ := centered_indicator_identities G hconn hreg Y
    obtain ⟨_, heq_eig, _⟩ := centered_rayleigh_sandwich_and_eq G hconn hreg hcard hz_sum
    have hray : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = leastAdjEigenvalue G hcard * (z ⬝ᵥ z) :=
      (rayleigh_eq_iff_sandwich_eq G hconn hreg Y (leastAdjEigenvalue G hcard)).2.2.mpr heq
    exact heq_eig hray
  · intro heig
    have hray : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = leastAdjEigenvalue G hcard * (z ⬝ᵥ z) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    exact (rayleigh_eq_iff_sandwich_eq G hconn hreg Y (leastAdjEigenvalue G hcard)).2.2.mp hray

/-- **Upper-bound equality characterization**: for a nonempty proper subset `Y` of a finite
connected `k`-regular graph `G`, equality holds in the upper eigenvalue bound if and only if
`1_Y - (|Y| / |V|) 1` is a `θ⁺`-eigenvector of `G.adjMatrix ℝ`. -/
theorem orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {Y : Finset V} (hYne : Y.Nonempty) (hY : Y ⊂ Finset.univ) :
    (orderedAdjPairs G Y : ℝ) =
      secondLargestAdjEigenvalue G
          (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
            ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) *
          (Y.card : ℝ) +
        ((k : ℝ) - secondLargestAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ))) /
          (Fintype.card V : ℝ) * (Y.card : ℝ) ^ 2 ↔
      G.adjMatrix ℝ *ᵥ
          ((Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)) =
        secondLargestAdjEigenvalue G
            (Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
              ((Finset.card_lt_card hY).trans_eq Finset.card_univ)) •
          ((Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)) := by
  let hcard : 1 < Fintype.card V :=
    Nat.lt_of_le_of_lt (Finset.card_pos.mpr hYne)
      ((Finset.card_lt_card hY).trans_eq Finset.card_univ)
  let z : V → ℝ :=
    (Y : Set V).indicator 1 - ((Y.card : ℝ) / (Fintype.card V : ℝ)) • (1 : V → ℝ)
  constructor
  · intro heq
    obtain ⟨hz_sum, _, _⟩ := centered_indicator_identities G hconn hreg Y
    obtain ⟨_, _, heq_eig⟩ := centered_rayleigh_sandwich_and_eq G hconn hreg hcard hz_sum
    have hray : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = secondLargestAdjEigenvalue G hcard * (z ⬝ᵥ z) :=
      (rayleigh_eq_iff_sandwich_eq G hconn hreg Y
        (secondLargestAdjEigenvalue G hcard)).2.2.mpr heq.symm
    exact heq_eig hray
  · intro heig
    have hray : z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = secondLargestAdjEigenvalue G hcard * (z ⬝ᵥ z) := by
      rw [heig, dotProduct_smul, smul_eq_mul]
    exact ((rayleigh_eq_iff_sandwich_eq G hconn hreg Y
      (secondLargestAdjEigenvalue G hcard)).2.2.mp hray).symm

end EigenvalueSandwich

/-! ### 5. Sharpness and Non-Vacuity Witnesses on `cycleGraph 4` -/

section CycleFourWitnesses

/-- The real adjacency eigenvalue tuple of the `4`-cycle `cycleGraph 4` is `(2, 0, 0, -2)`. -/
theorem adjEigenvalues_cycleGraph_four :
    (cycleGraph 4).adjEigenvalues = ![2, 0, 0, -2] := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![
    WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2, -1 / 2],
    WithLp.toLp 2 ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
    WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  ]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [v, Fin.sum_univ_four] <;> norm_num
  let B4 : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hv_orth
      (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let B : OrthonormalBasis (Fin (Fintype.card (Fin 4))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    B4.reindex (finCongr (Fintype.card_fin 4).symm)
  let lam : Fin (Fintype.card (Fin 4)) → ℝ :=
    fun i ↦ if i.1 = 0 then 2 else if i.1 = 3 then -2 else 0
  have hlam : Antitone lam := by
    intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    have hi_lt : i.1 < 4 := i.isLt.trans_eq (Fintype.card_fin 4)
    have hj_lt : j.1 < 4 := j.isLt.trans_eq (Fintype.card_fin 4)
    dsimp only [lam]
    split_ifs <;> norm_num <;> omega
  have hvec : ∀ j : Fin 4,
      (cycleGraph 4).adjMatrix ℝ *ᵥ ⇑(v j) = (![2, 0, 0, -2] : Fin 4 → ℝ) j • ⇑(v j) := by
    intro j
    fin_cases j <;> ext x <;> fin_cases x <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, v,
        show (cycleGraph 4).Adj 0 1 ↔ True by decide,
        show (cycleGraph 4).Adj 0 2 ↔ False by decide,
        show (cycleGraph 4).Adj 0 3 ↔ True by decide,
        show (cycleGraph 4).Adj 1 0 ↔ True by decide,
        show (cycleGraph 4).Adj 1 2 ↔ True by decide,
        show (cycleGraph 4).Adj 1 3 ↔ False by decide,
        show (cycleGraph 4).Adj 2 0 ↔ False by decide,
        show (cycleGraph 4).Adj 2 1 ↔ True by decide,
        show (cycleGraph 4).Adj 2 3 ↔ True by decide,
        show (cycleGraph 4).Adj 3 0 ↔ True by decide,
        show (cycleGraph 4).Adj 3 1 ↔ False by decide,
        show (cycleGraph 4).Adj 3 2 ↔ True by decide] <;> norm_num
  have hBeig : ∀ i : Fin (Fintype.card (Fin 4)),
      (cycleGraph 4).adjMatrix ℝ *ᵥ ⇑(B i) = lam i • ⇑(B i) := fun i ↦ by
    let j : Fin 4 := finCongr (Fintype.card_fin 4) i
    have hBi : B i = v j := by
      dsimp only [B, B4, j]
      simp [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    have hj_eq : (![2, 0, 0, -2] : Fin 4 → ℝ) j = lam i := by
      dsimp only [j, lam]
      fin_cases i <;> rfl
    rw [hBi, ← hj_eq]
    exact hvec j
  rw [adjEigenvalues_def,
    eigenvalues₀_eq_of_orthonormalBasis (cycleGraph 4).isHermitian_adjMatrix_real B lam hlam
      hBeig]
  ext i
  fin_cases i <;> rfl

/-- The second largest adjacency eigenvalue `θ⁺` of `cycleGraph 4` is `0`. -/
theorem secondLargestAdjEigenvalue_cycleGraph_four (hcard : 1 < Fintype.card (Fin 4)) :
    secondLargestAdjEigenvalue (cycleGraph 4) hcard = 0 := by
  rw [secondLargestAdjEigenvalue_eq_adjEigenvalues, adjEigenvalues_cycleGraph_four]
  rfl

/-- The least adjacency eigenvalue `θ⁻` of `cycleGraph 4` is `-2`. -/
theorem leastAdjEigenvalue_cycleGraph_four (hcard : 1 < Fintype.card (Fin 4)) :
    leastAdjEigenvalue (cycleGraph 4) hcard = -2 := by
  rw [leastAdjEigenvalue_eq_adjEigenvalues, adjEigenvalues_cycleGraph_four]
  rfl

/-- **Lower-bound sharpness witness on `cycleGraph 4`**: `cycleGraph 4` is `2`-regular and
connected with `θ⁻ = -2`, and the coclique `Y = {0, 2}` of size `2` has `N = 0` ordered adjacent
pairs, attaining equality in the lower eigenvalue bound while its centered indicator vector is a
`(-2)`-eigenvector of `(cycleGraph 4).adjMatrix ℝ`. -/
theorem cycleGraph_four_lower_sharp_witness :
    let G := cycleGraph 4
    let hcard : 1 < Fintype.card (Fin 4) := by decide
    let Y : Finset (Fin 4) := {0, 2}
    G.Connected ∧ G.IsRegularOfDegree 2 ∧ Y.Nonempty ∧ Y ⊂ Finset.univ ∧
      leastAdjEigenvalue G hcard = -2 ∧
      orderedAdjPairs G Y = 0 ∧
      leastAdjEigenvalue G hcard * (Y.card : ℝ) +
          ((2 : ℝ) - leastAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) *
            (Y.card : ℝ) ^ 2 =
        (orderedAdjPairs G Y : ℝ) ∧
      G.adjMatrix ℝ *ᵥ
          ((Y : Set (Fin 4)).indicator 1 -
            ((Y.card : ℝ) / (Fintype.card (Fin 4) : ℝ)) • (1 : Fin 4 → ℝ)) =
        (-2 : ℝ) •
          ((Y : Set (Fin 4)).indicator 1 -
            ((Y.card : ℝ) / (Fintype.card (Fin 4) : ℝ)) • (1 : Fin 4 → ℝ)) := by
  intro G hcard Y
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1)
  have hYne : Y.Nonempty := ⟨0, by simp [Y]⟩
  have hYss : Y ⊂ Finset.univ := by decide
  have hθ : leastAdjEigenvalue G hcard = -2 := leastAdjEigenvalue_cycleGraph_four hcard
  have hN : orderedAdjPairs G Y = 0 := by
    rw [orderedAdjPairs_eq_card_filter]
    decide
  have hYcard : Y.card = 2 := by decide
  have heq : leastAdjEigenvalue G hcard * (Y.card : ℝ) +
      ((2 : ℝ) - leastAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) * (Y.card : ℝ) ^ 2 =
      (orderedAdjPairs G Y : ℝ) := by
    rw [hθ, hN, hYcard, Fintype.card_fin]
    norm_num
  have heig_iff := leastAdjEigenvalue_mul_add_eq_orderedAdjPairs_iff G hconn hreg hYne hYss
  have heig := heig_iff.mp heq
  rw [leastAdjEigenvalue_cycleGraph_four] at heig
  exact ⟨hconn, hreg, hYne, hYss, hθ, hN, heq, heig⟩

/-- **Upper-bound sharpness witness on `cycleGraph 4`**: `cycleGraph 4` has `θ⁺ = 0`, and the
edge `Y = {0, 1}` of size `2` has `N = 2` ordered adjacent pairs, attaining equality in the upper
eigenvalue bound while its centered indicator vector is a `0`-eigenvector of
`(cycleGraph 4).adjMatrix ℝ`. -/
theorem cycleGraph_four_upper_sharp_witness :
    let G := cycleGraph 4
    let hcard : 1 < Fintype.card (Fin 4) := by decide
    let Y : Finset (Fin 4) := {0, 1}
    G.Connected ∧ G.IsRegularOfDegree 2 ∧ Y.Nonempty ∧ Y ⊂ Finset.univ ∧
      secondLargestAdjEigenvalue G hcard = 0 ∧
      orderedAdjPairs G Y = 2 ∧
      (orderedAdjPairs G Y : ℝ) =
        secondLargestAdjEigenvalue G hcard * (Y.card : ℝ) +
          ((2 : ℝ) - secondLargestAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) *
            (Y.card : ℝ) ^ 2 ∧
      G.adjMatrix ℝ *ᵥ
          ((Y : Set (Fin 4)).indicator 1 -
            ((Y.card : ℝ) / (Fintype.card (Fin 4) : ℝ)) • (1 : Fin 4 → ℝ)) =
        (0 : ℝ) •
          ((Y : Set (Fin 4)).indicator 1 -
            ((Y.card : ℝ) / (Fintype.card (Fin 4) : ℝ)) • (1 : Fin 4 → ℝ)) := by
  intro G hcard Y
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1)
  have hYne : Y.Nonempty := ⟨0, by simp [Y]⟩
  have hYss : Y ⊂ Finset.univ := by decide
  have hθ : secondLargestAdjEigenvalue G hcard = 0 :=
    secondLargestAdjEigenvalue_cycleGraph_four hcard
  have hN : orderedAdjPairs G Y = 2 := by
    rw [orderedAdjPairs_eq_card_filter]
    decide
  have hYcard : Y.card = 2 := by decide
  have heq : (orderedAdjPairs G Y : ℝ) =
      secondLargestAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((2 : ℝ) - secondLargestAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) *
          (Y.card : ℝ) ^ 2 := by
    rw [hθ, hN, hYcard, Fintype.card_fin]
    norm_num
  have heig_iff :=
    orderedAdjPairs_eq_secondLargestAdjEigenvalue_mul_add_iff G hconn hreg hYne hYss
  have heig := heig_iff.mp heq
  rw [secondLargestAdjEigenvalue_cycleGraph_four] at heig
  exact ⟨hconn, hreg, hYne, hYss, hθ, hN, heq, heig⟩

/-- **Strict-interior witness on `cycleGraph 4`**: the singleton `Y = {0}` satisfies strict
inequalities `-1 < 0 < 1 / 2` in both halves of the eigenvalue sandwich. -/
theorem cycleGraph_four_strict_witness :
    let G := cycleGraph 4
    let hcard : 1 < Fintype.card (Fin 4) := by decide
    let Y : Finset (Fin 4) := {0}
    leastAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((2 : ℝ) - leastAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) *
          (Y.card : ℝ) ^ 2 <
      (orderedAdjPairs G Y : ℝ) ∧
    (orderedAdjPairs G Y : ℝ) <
      secondLargestAdjEigenvalue G hcard * (Y.card : ℝ) +
        ((2 : ℝ) - secondLargestAdjEigenvalue G hcard) / (Fintype.card (Fin 4) : ℝ) *
          (Y.card : ℝ) ^ 2 := by
  intro G hcard Y
  have hN : orderedAdjPairs G Y = 0 := by
    rw [orderedAdjPairs_eq_card_filter]
    decide
  have hYcard : Y.card = 1 := by decide
  rw [leastAdjEigenvalue_cycleGraph_four, secondLargestAdjEigenvalue_cycleGraph_four, hN, hYcard,
    Fintype.card_fin]
  norm_num

end CycleFourWitnesses

end Papers.arxiv_2111_07350
