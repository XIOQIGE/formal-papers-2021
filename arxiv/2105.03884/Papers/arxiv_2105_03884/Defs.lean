module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng and Xian'an Jin,
   "Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs", arXiv:2105.03884 (v1),
   https://arxiv.org/abs/2105.03884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Arithmetic-Geometric Matrix, Index, and Spectral Radius of Finite Simple Graphs

This module develops the arithmetic-geometric ($AG$) index $AG(G)$, the arithmetic-geometric
matrix $A_{ag}(G)$, and the arithmetic-geometric spectral radius $\rho_{ag}(G)$ of a finite simple
graph $G$ as canonical specializations of `SimpleGraph.degreeTopologicalIndex`,
`SimpleGraph.weightedAdjMatrix`, and `SimpleGraph.weightedSpectralRadius` at the
arithmetic-geometric degree weight `SimpleGraph.agWeight`
($\phi_{AG}(x, y) = \frac{x + y}{2\sqrt{xy}}$).

We establish symmetry, nonnegativity, isomorphism invariance, regular-graph scaling, equivalence
between `SimpleGraph.agSpectralRadius` (largest eigenvalue on nonempty vertex sets) and
`(G.agMatrix).realSpectralRadius` / `Matrix.perronRoot`, Perron–Frobenius positivity and
irreducibility for connected graphs, and the closed-form evaluations
$\rho_{ag}(C_n) = 2$ ($n \ge 3$) and $\rho_{ag}(S_n) = n / 2$ ($n \ge 2$).

## Main declarations

- **Arithmetic-geometric invariants (`Papers.arxiv_2105_03884`)**: `agIndex`, `agMatrix`,
  `agEigenvalues`, `agSpectralRadius`, with `_def`, `_apply`, `_bot`, symmetry, nonnegativity,
  and `Iso` invariance lemmas.
- **Spectral radius bridges & Perron–Frobenius**:
  `agSpectralRadius_eq_perronRoot`, `agSpectralRadius_eq_maxEigenvalue`,
  `agSpectralRadius_eq_weightedSpectralRadius`, `connected_isIrreducible_agMatrix`,
  `connected_exists_pos_unit_eigenvector_agSpectralRadius`, `adjSpectralRadius_le_agSpectralRadius`.
- **Canonical graph families**:
  `agSpectralRadius_eq_adjSpectralRadius_of_isRegularOfDegree`, `adjSpectralRadius_cycleGraph`,
  `agSpectralRadius_cycleGraph`, `agSpectralRadius_starGraph`, `isUnicyclic_starPlusEdgeGraph`.

## Source correspondence

Corresponds to Section 1 (Introduction: definitions of $AG(G)$, $A_{ag}(G)$, $\rho_{ag}(G)$,
$S_n$, $C_n$, $S_n + e$) of Ruiling Zheng and Xian'an Jin, *Arithmetic-Geometric Spectral Radius
of Trees and Unicyclic Graphs* (`arXiv:2105.03884v1`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2105_03884

open SimpleGraph Matrix

section Definitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma degree_pos_of_adj_local {u v : V} (huv : G.Adj u v) : 0 < G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

/-- The **arithmetic-geometric ($AG$) index**
$AG(G) = \sum_{u v \in E(G)} \frac{\deg(u) + \deg(v)}{2\sqrt{\deg(u)\deg(v)}}$ of a finite simple
graph `G`, defined as `G.degreeTopologicalIndex agWeight`. -/
noncomputable def agIndex : ℝ :=
  G.degreeTopologicalIndex agWeight

/-- Definitional unfolding of `agIndex`. -/
theorem agIndex_def : agIndex G = G.degreeTopologicalIndex agWeight := rfl

/-- Unordered edge-sum representation of `agIndex`. -/
theorem agIndex_eq_sum_edgeFinset :
    agIndex G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ agWeight (G.degree u) (G.degree v), fun _ _ ↦ agWeight_comm _ _⟩ e :=
  G.degreeTopologicalIndex_eq_sum_edgeFinset agWeight agWeight_comm

/-- The **arithmetic-geometric ($AG$) matrix** $A_{ag}(G)$ of a finite simple graph `G`, whose
`(u, v)`-entry is $\frac{\deg(u) + \deg(v)}{2\sqrt{\deg(u)\deg(v)}}$ if `G.Adj u v` and `0`
otherwise, defined as `G.weightedAdjMatrix agWeight`. -/
noncomputable def agMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix agWeight

/-- Definitional unfolding of `agMatrix`. -/
theorem agMatrix_def : agMatrix G = G.weightedAdjMatrix agWeight := rfl

/-- Entrywise evaluation of `agMatrix`. -/
@[simp, grind =]
theorem agMatrix_apply (u v : V) :
    agMatrix G u v = if G.Adj u v then agWeight (G.degree u) (G.degree v) else 0 := rfl

/-- Diagonal entries of `agMatrix G` vanish. -/
theorem agMatrix_apply_self (u : V) : agMatrix G u u = 0 := by
  simp [agMatrix_apply]

/-- Every entry of `agMatrix G` is nonnegative. -/
theorem agMatrix_nonneg (u v : V) : 0 ≤ agMatrix G u v := by
  by_cases huv : G.Adj u v
  · simp only [agMatrix_apply, huv, ↓reduceIte]
    have hu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv)
    have hv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv.symm)
    exact (agWeight_pos hu hv).le
  · simp [agMatrix_apply, huv]

/-- For every adjacent pair `G.Adj u v`, the entry `agMatrix G u v` is at least `1`. -/
theorem one_le_agMatrix_of_adj {u v : V} (huv : G.Adj u v) : 1 ≤ agMatrix G u v := by
  simp only [agMatrix_apply, huv, ↓reduceIte]
  have hu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv)
  have hv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv.symm)
  exact one_le_agWeight hu hv

/-- For every adjacent pair `G.Adj u v`, `agMatrix G u v` is strictly positive. -/
theorem agMatrix_pos_of_adj {u v : V} (huv : G.Adj u v) : 0 < agMatrix G u v :=
  zero_lt_one.trans_le (one_le_agMatrix_of_adj G huv)

/-- Entrywise domination `G.adjMatrix ℝ u v ≤ agMatrix G u v` for every finite simple graph `G`. -/
theorem adjMatrix_le_agMatrix (u v : V) : G.adjMatrix ℝ u v ≤ agMatrix G u v := by
  by_cases huv : G.Adj u v
  · simp only [adjMatrix_apply, huv, ↓reduceIte]
    exact one_le_agMatrix_of_adj G huv
  · simp [adjMatrix_apply, agMatrix_apply, huv]

/-- Entrywise equality `agMatrix G u v = 1` on an edge `G.Adj u v` holds iff
`G.degree u = G.degree v`. -/
theorem agMatrix_eq_one_iff_of_adj {u v : V} (huv : G.Adj u v) :
    agMatrix G u v = 1 ↔ G.degree u = G.degree v := by
  simp only [agMatrix_apply, huv, ↓reduceIte]
  have hu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv)
  have hv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (degree_pos_of_adj_local G huv.symm)
  rw [agWeight_eq_one_iff hu hv]
  exact_mod_cast Iff.rfl

/-- `agMatrix G` is a symmetric real matrix. -/
theorem isSymm_agMatrix : (agMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix agWeight agWeight_comm

/-- `agMatrix G` is a real Hermitian matrix. -/
theorem isHermitian_agMatrix : (agMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix agWeight agWeight_comm

/-- On a `d`-regular graph with `1 ≤ d`, `agMatrix G` coincides with `G.adjMatrix ℝ`. -/
theorem agMatrix_eq_adjMatrix_of_isRegularOfDegree {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) : agMatrix G = G.adjMatrix ℝ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [agMatrix_def, G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree agWeight hreg,
    agWeight_self hd_pos, one_smul]

end Definitions

section Bot

variable {V : Type*} [Fintype V]

@[simp]
theorem agIndex_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    agIndex (⊥ : SimpleGraph V) = 0 :=
  degreeTopologicalIndex_bot agWeight

@[simp]
theorem agMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    agMatrix (⊥ : SimpleGraph V) = 0 :=
  weightedAdjMatrix_bot agWeight

end Bot

section Spectrum

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered real eigenvalues of `agMatrix G` in nonincreasing order. -/
noncomputable def agEigenvalues [DecidableEq V] : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues agWeight agWeight_comm

/-- Definitional unfolding of `agEigenvalues`. -/
theorem agEigenvalues_def [DecidableEq V] :
    agEigenvalues G = G.weightedAdjEigenvalues agWeight agWeight_comm := rfl

/-- The **arithmetic-geometric ($AG$) spectral radius** $\rho_{ag}(G)$ of a finite simple graph
`G`, defined as `(agMatrix G).realSpectralRadius` (which coincides with the largest eigenvalue
`G.weightedSpectralRadius agWeight agWeight_comm` whenever `V` is nonempty, without requiring a
`[DecidableEq V]` binder). -/
noncomputable def agSpectralRadius : ℝ :=
  (agMatrix G).realSpectralRadius

/-- Definitional unfolding of `agSpectralRadius`. -/
theorem agSpectralRadius_def : agSpectralRadius G = (agMatrix G).realSpectralRadius := rfl

/-- `agSpectralRadius` is independent of the `DecidableRel` instance on `G.Adj`. -/
theorem agSpectralRadius_congr {H : SimpleGraph V} (d₁ : DecidableRel H.Adj)
    (d₂ : DecidableRel H.Adj) :
    @agSpectralRadius V _ H d₁ = @agSpectralRadius V _ H d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

/-- `agSpectralRadius G` is nonnegative. -/
theorem agSpectralRadius_nonneg : 0 ≤ agSpectralRadius G :=
  (agMatrix G).realSpectralRadius_nonneg

@[simp]
theorem agSpectralRadius_isEmpty [IsEmpty V] : agSpectralRadius G = 0 :=
  (agMatrix G).realSpectralRadius_isEmpty

@[simp]
theorem agSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    agSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  rw [agSpectralRadius_def, agMatrix_bot, Matrix.realSpectralRadius_zero]

/-- Equivalence between `agSpectralRadius G` and `Matrix.perronRoot (agMatrix G)`. -/
theorem agSpectralRadius_eq_perronRoot :
    agSpectralRadius G = Matrix.perronRoot (agMatrix G) := by
  rw [agSpectralRadius_def, Matrix.realSpectralRadius_def, Matrix.perronRoot_def]
  rfl

/-- On a nonempty finite vertex set, `agSpectralRadius G` equals the largest eigenvalue
`(isSymm_agMatrix G).maxEigenvalue`. -/
theorem agSpectralRadius_eq_maxEigenvalue [Nonempty V] :
    agSpectralRadius G = (isSymm_agMatrix G).maxEigenvalue :=
  (isSymm_agMatrix G).realSpectralRadius_eq_maxEigenvalue_of_nonneg (agMatrix_nonneg G)

/-- On a nonempty finite vertex set, `agSpectralRadius G` coincides with
`G.weightedSpectralRadius agWeight agWeight_comm` (the largest eigenvalue of `A_{ag}(G)`). -/
theorem agSpectralRadius_eq_weightedSpectralRadius [DecidableEq V] [Nonempty V] :
    agSpectralRadius G = G.weightedSpectralRadius agWeight agWeight_comm := by
  rw [agSpectralRadius_eq_maxEigenvalue, (isSymm_agMatrix G).maxEigenvalue_eq_eigenvalues₀_zero,
    weightedSpectralRadius_def, weightedAdjEigenvalues_def]
  rfl

/-- On a nonempty finite vertex set, `agSpectralRadius G` equals the leading entry
`agEigenvalues G ⟨0, Fintype.card_pos⟩`. -/
theorem agSpectralRadius_eq_agEigenvalues_zero [DecidableEq V] [Nonempty V] :
    agSpectralRadius G = agEigenvalues G ⟨0, Fintype.card_pos⟩ :=
  agSpectralRadius_eq_weightedSpectralRadius G

/-- Rayleigh-quotient upper bound `x ⬝ᵥ (agMatrix G *ᵥ x) ≤ agSpectralRadius G * (x ⬝ᵥ x)`. -/
theorem agSpectralRadius_dotProduct_mulVec_le (x : V → ℝ) :
    x ⬝ᵥ (agMatrix G *ᵥ x) ≤ agSpectralRadius G * (x ⬝ᵥ x) := by
  rw [agSpectralRadius_eq_perronRoot]
  exact (isHermitian_agMatrix G).dotProduct_mulVec_le_perronRoot_mul_dotProduct x

/-- Rayleigh-quotient lower bound: if `x ≠ 0` and `r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (agMatrix G *ᵥ x)`, then
`r ≤ agSpectralRadius G`. -/
theorem le_agSpectralRadius_of_dotProduct_mulVec {x : V → ℝ} (hx : x ≠ 0) {r : ℝ}
    (hr : r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (agMatrix G *ᵥ x)) :
    r ≤ agSpectralRadius G := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact le_of_mul_le_mul_right (hr.trans (agSpectralRadius_dotProduct_mulVec_le G x)) hx_pos

/-- Every finite simple graph on a nonempty vertex set admits a nonnegative unit eigenvector for
`agSpectralRadius G`. -/
theorem exists_unit_nonneg_eigenvector_agSpectralRadius [Nonempty V] :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧ agMatrix G *ᵥ v = agSpectralRadius G • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (agMatrix_nonneg G)
  have hr_eq : agSpectralRadius G = r := by
    rw [agSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (_root_.spectralRadius ℂ ((agMatrix G).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nn : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun i ↦ mul_nonneg hs_nn (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

/-- For every finite simple graph `G`, `G.adjSpectralRadius ≤ agSpectralRadius G`. -/
theorem adjSpectralRadius_le_agSpectralRadius :
    G.adjSpectralRadius ≤ agSpectralRadius G := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [adjSpectralRadius_isEmpty, agSpectralRadius_isEmpty]
  · obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hray : G.adjSpectralRadius ≤ v ⬝ᵥ (agMatrix G *ᵥ v) := by
      have h1 : G.adjSpectralRadius = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (adjMatrix_le_agMatrix G i j) (hv_nn j))
        (hv_nn i)
    have hup := agSpectralRadius_dotProduct_mulVec_le G v
    rw [hv1, mul_one] at hup
    exact hray.trans hup

end Spectrum

section IsoAndConnected

/-- Graph isomorphisms preserve `agIndex`. -/
theorem iso_agIndex_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    agIndex G = agIndex H := by
  rw [agIndex_def, agIndex_def, degreeTopologicalIndex_def, degreeTopologicalIndex_def]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  have hadj : G.Adj u v ↔ H.Adj (e.toEquiv u) (e.toEquiv v) := e.map_adj_iff.symm
  have hdu : G.degree u = H.degree (e.toEquiv u) := (e.degree_eq u).symm
  have hdv : G.degree v = H.degree (e.toEquiv v) := (e.degree_eq v).symm
  simp only [hadj, hdu, hdv]

/-- Reindexing `agMatrix G` along a graph isomorphism `e : G ≃g H` yields `agMatrix H`. -/
theorem iso_agMatrix_reindex {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (agMatrix G) = agMatrix H :=
  e.weightedAdjMatrix_reindex agWeight

/-- Graph isomorphisms preserve `agSpectralRadius`. -/
theorem iso_agSpectralRadius_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    agSpectralRadius G = agSpectralRadius H := by
  classical
  rcases isEmpty_or_nonempty V with _ | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [agSpectralRadius_isEmpty, agSpectralRadius_isEmpty]
  · have : Nonempty W := hV.map e
    rw [agSpectralRadius_eq_weightedSpectralRadius, agSpectralRadius_eq_weightedSpectralRadius]
    exact e.weightedSpectralRadius_eq agWeight agWeight_comm

private noncomputable def walkToAgQuiverPath {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (agMatrix G).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (agMatrix G).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (agMatrix G).toQuiver
    (Quiver.Hom.toPath (PLift.up (agMatrix_pos_of_adj G hadj))).comp (walkToAgQuiverPath G w)

private lemma walkToAgQuiverPath_length {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (agMatrix G).toQuiver _ _ (walkToAgQuiverPath G w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (agMatrix G).toQuiver
    dsimp only [walkToAgQuiverPath]
    rw [@Quiver.Path.length_comp V (agMatrix G).toQuiver,
      @Quiver.Path.length_toPath V (agMatrix G).toQuiver,
      walkToAgQuiverPath_length G w, Walk.length_cons, Nat.add_comm]

/-- For a connected finite simple graph on a nontrivial vertex type, `agMatrix G` is irreducible. -/
theorem connected_isIrreducible_agMatrix {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (agMatrix G).IsIrreducible := by
  refine ⟨agMatrix_nonneg G, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hG i k
  obtain ⟨w₂⟩ := hG k j
  have hw₁_pos : 0 < w₁.length :=
    Nat.pos_iff_ne_zero.mpr fun hlen ↦ hki.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk i j := w₁.append w₂
  refine ⟨walkToAgQuiverPath G w, ?_⟩
  rw [walkToAgQuiverPath_length G w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- Every connected finite simple graph admits a strictly positive unit eigenvector for
`agSpectralRadius G`. -/
theorem connected_exists_pos_unit_eigenvector_agSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧ agMatrix G *ᵥ v = agSpectralRadius G • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_agSpectralRadius G
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  refine ⟨v, fun i ↦ ?_, hv1, heig⟩
  rcases subsingleton_or_nontrivial V with _ | _
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact Subsingleton.elim i j ▸ (hv_nn j).lt_of_ne' hj
  · exact (connected_isIrreducible_agMatrix hG).pos_of_mulVec_eq_smul hv_nn hv_ne heig i

end IsoAndConnected

section CanonicalFamilies

/-- On a `d`-regular finite simple graph with `1 ≤ d`, `agSpectralRadius G` equals
`G.adjSpectralRadius` (and equals `d` when `V` is nonempty). -/
theorem agSpectralRadius_eq_adjSpectralRadius_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    agSpectralRadius G = G.adjSpectralRadius := by
  rw [agSpectralRadius_def, adjSpectralRadius_def,
    agMatrix_eq_adjMatrix_of_isRegularOfDegree G hd hreg]

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectralRadius = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using IsRegularOfDegree.adjSpectralRadius_eq (isRegularOfDegree_cycleGraph hn)

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` has arithmetic-geometric spectral radius
`2`. -/
theorem agSpectralRadius_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    agSpectralRadius (cycleGraph n) = 2 := by
  rw [agSpectralRadius_eq_adjSpectralRadius_of_isRegularOfDegree (by norm_num)
      (isRegularOfDegree_cycleGraph hn),
    adjSpectralRadius_cycleGraph hn]

private lemma agSpectralRadius_starGraph_decEq {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : V) :
    agSpectralRadius (starGraph r) = (Fintype.card V : ℝ) / 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set n : ℕ := Fintype.card V
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    linarith
  have hdeg_r : (starGraph r).degree r = n - 1 := degree_starGraph_center
  have hdeg_ne : ∀ v : V, v ≠ r → (starGraph r).degree v = 1 := fun _ hv ↦
    degree_starGraph_of_ne_center hv
  let v : V → ℝ := fun x ↦ if x = r then Real.sqrt ((n : ℝ) - 1) else 1
  have hv_pos : ∀ x : V, 0 < v x := fun x ↦ by
    dsimp only [v]
    split_ifs
    · exact Real.sqrt_pos.mpr hn1
    · exact zero_lt_one
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1
  have hsq : Real.sqrt ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) = (n : ℝ) - 1 :=
    Real.mul_self_sqrt hn1.le
  have hw_leaf : agWeight ((n : ℝ) - 1) 1 = (n : ℝ) / (2 * Real.sqrt ((n : ℝ) - 1)) := by
    rw [agWeight_def, mul_one]
    congr 1
    ring
  have heig : agMatrix (starGraph r) *ᵥ v = ((n : ℝ) / 2) • v := by
    ext x
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hxr : x = r
    · subst hxr
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), agMatrix_apply_self, zero_mul, zero_add]
      have hterm : ∀ y ∈ Finset.univ.erase x,
          agMatrix (starGraph x) x y * v y = (n : ℝ) / (2 * Real.sqrt ((n : ℝ) - 1)) :=
        fun y hy ↦ by
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have hadj : (starGraph x).Adj x y := starGraph_center_adj hyx.symm
          simp only [agMatrix_apply, hadj, ↓reduceIte, hdeg_r, hdeg_ne y hyx, v, hyx, mul_one,
            Nat.cast_one]
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hw_leaf]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [v, ↓reduceIte]
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hsq_pos.ne')
      calc (((n : ℝ) - 1) * ((n : ℝ) / (2 * Real.sqrt ((n : ℝ) - 1)))) *
              (2 * Real.sqrt ((n : ℝ) - 1))
          = ((n : ℝ) - 1) * (n : ℝ) := by
            have hne : 2 * Real.sqrt ((n : ℝ) - 1) ≠ 0 := mul_ne_zero two_ne_zero hsq_pos.ne'
            field_simp [hne]
        _ = ((n : ℝ) / 2 * Real.sqrt ((n : ℝ) - 1)) * (2 * Real.sqrt ((n : ℝ) - 1)) := by
            nlinarith [hsq]
    · rw [Finset.sum_eq_single r]
      · have hadj : (starGraph r).Adj x r := starGraph_center_adj' (Ne.symm hxr)
        simp only [agMatrix_apply, hadj, ↓reduceIte, hdeg_ne x hxr, hdeg_r, v, hxr, Nat.cast_one]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, agWeight_comm, hw_leaf]
        have hne : 2 * Real.sqrt ((n : ℝ) - 1) ≠ 0 := mul_ne_zero two_ne_zero hsq_pos.ne'
        field_simp [hne]
      · intro y _ hyr
        have hnadj : ¬ (starGraph r).Adj x y := by simp [starGraph_adj, hxr, hyr]
        simp only [agMatrix_apply, hnadj, ↓reduceIte, zero_mul]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (agMatrix_nonneg (starGraph r)) hv_pos heig

/-- For every finite type `V` of cardinality `n ≥ 2` and center `r : V`, the star graph
`starGraph r` has arithmetic-geometric spectral radius `|V| / 2`. -/
theorem agSpectralRadius_starGraph {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) (r : V)
    [DecidableRel (starGraph r).Adj] :
    agSpectralRadius (starGraph r) = (Fintype.card V : ℝ) / 2 :=
  (agSpectralRadius_congr _
    (@instDecidableRelAdjStarGraphOfDecidableEq V (Classical.decEq V) r)).trans
    (@agSpectralRadius_starGraph_decEq V _ (Classical.decEq V) hcard r)

/-- For `3 ≤ n`, `starPlusEdgeGraph n` ($S_n + e$) is unicyclic. -/
theorem isUnicyclic_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).IsUnicyclic :=
  ⟨connected_starPlusEdgeGraph (by omega),
    (card_edgeFinset_starPlusEdgeGraph hn).trans (Fintype.card_fin n).symm⟩

end CanonicalFamilies

end Papers.arxiv_2105_03884
