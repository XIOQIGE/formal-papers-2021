module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Signless Laplacian Perron–Frobenius Theory, Edge Rotation, and Kelmans Monotonicity

This module develops Perron–Frobenius positivity, strict subgraph monotonicity, edge-rotation
perturbation, and Kelmans monotonicity for the signless Laplacian spectral radius
`SimpleGraph.signlessLapSpectralRadius` (`q(G)`) of finite simple graphs:

1. **Connected Perron–Frobenius positivity and strict subgraph monotonicity**:
   irreducibility of `G.signlessLapMatrix ℝ` for connected graphs on nontrivial vertex sets,
   strict positivity and spectral-radius identification for nonzero nonnegative eigenvectors,
   existence of a strictly positive unit Perron eigenvector, strict spanning-subgraph monotonicity,
   monotonicity under injective graph homomorphisms and induced subgraphs, strict monotonicity for
   proper nonempty induced subgraphs, and strict clique lower bounds.
2. **Signless Laplacian perturbations and the Hong–Zhang edge-rotation theorem (Lemma 3.3)**:
   bilinear and quadratic perturbation comparisons, the `edgeFinset` quadratic expansion of
   `x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)`, the exact edge-rotation quadratic difference formula
   for `G.rotateEdges u v S`, and the Hong–Zhang (2005) strict edge-rotation increase theorem
   (`\label{lemhz}`, Lemma 3.3), including the equality case `x u = x v`.
3. **Kelmans monotonicity (`\cite[Theorem 2.12]{LiBinlong}`)**:
   non-decreasing monotonicity
   `G.signlessLapSpectralRadius ≤ (G.kelmans u v).signlessLapSpectralRadius`
   for arbitrary finite simple graphs, together with connected neighborhood and non-isomorphism
   strict-increase criteria.
4. **Concrete `[Nontrivial]` and sharpness witnesses**:
   exact evaluation `q(P₃) = 3`, strict subgraph increase `q(P₃) < q(K₃)`, strict Kelmans
   increase on `P₄`, `x u = x v` Hong–Zhang witness on `P₄`, Kelmans isomorphism invariance on
   `P₃`, and connectedness necessity witnesses for irreducibility and strict subgraph monotonicity.

## Main declarations (all in `Papers.arxiv_2109_01973`)

- **Connected Perron–Frobenius & strict subgraph monotonicity**:
  `Connected.isIrreducible_signlessLapMatrix`,
  `Connected.pos_of_signlessLapMatrix_mulVec_eq_smul`,
  `Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius`,
  `Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right`,
  `Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_left`,
  `Connected.signlessLapSpectralRadius_lt_of_lt_right`,
  `Connected.signlessLapSpectralRadius_lt_of_lt_left`,
  `Connected.signlessLapSpectralRadius_lt_sup_edge`,
  `Hom.signlessLapSpectralRadius_le_of_injective`,
  `signlessLapSpectralRadius_induce_le`,
  `signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso`,
  `Connected.signlessLapSpectralRadius_induce_lt_of_ssubset`,
  `Connected.two_mul_card_sub_one_lt_signlessLapSpectralRadius_of_isClique`.
- **Signless Laplacian perturbations, eigen-identities & Hong–Zhang rotation**:
  `signlessLapSpectralRadius_sub_mul_dotProduct`,
  `signlessLapSpectralRadius_lt_of_dotProduct_sub_pos`,
  `signlessLapSpectralRadius_lt_of_quad_sub_pos`,
  `dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset`,
  `dotProduct_signlessLapMatrix_sub_mulVec_self_eq_sum_sdiff_edgeFinset`,
  `dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self`,
  `signlessLapSpectralRadius_lt_rotateEdges`,
  `Connected.signlessLapSpectralRadius_lt_rotateEdges`,
  `signlessLapSpectralRadius_mulVec_apply`,
  `signlessLap_eigenvector_sub_identity`.
- **Kelmans monotonicity (`\cite[Theorem 2.12]{LiBinlong}`)**:
  `signlessLapSpectralRadius_le_kelmans`,
  `Connected.signlessLapSpectralRadius_lt_kelmans`,
  `Connected.signlessLapSpectralRadius_lt_kelmans_of_not_iso`.
- **Concrete `[Nontrivial]` and sharpness witnesses**:
  `signlessLapSpectralRadius_pathGraph_three`,
  `signlessLapSpectralRadius_pathGraph_three_lt_completeGraph_fin_three`,
  `two_mul_card_sub_one_lt_signlessLapSpectralRadius_pathGraph_three`,
  `signlessLapSpectralRadius_pathGraph_four_lt_kelmans`,
  `signlessLapSpectralRadius_pathGraph_four_lt_rotateEdges_eq`,
  `kelmans_pathGraph_three_ne_self_and_iso_and_signlessLapSpectralRadius_eq`,
  `not_isIrreducible_signlessLapMatrix_bot_fin_two`,
  `exists_lt_signlessLapSpectralRadius_eq_of_not_connected`.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, final revised version 2021-12-20):
- Section 1 (`\cite[Theorem 2.12]{LiBinlong}`): `signlessLapSpectralRadius_le_kelmans`,
  `Connected.signlessLapSpectralRadius_lt_kelmans`,
  `Connected.signlessLapSpectralRadius_lt_kelmans_of_not_iso`.
- Section 3, Lemma 3.3 (`\label{lemhz}`, Hong–Zhang 2005):
  `dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self`,
  `signlessLapSpectralRadius_lt_rotateEdges`,
  `Connected.signlessLapSpectralRadius_lt_rotateEdges`.
- Section 4, Perron–Frobenius positivity and strict subgraph monotonicity for
  `q(G)`:
  `signlessLapSpectralRadius_mulVec_apply`,
  `signlessLap_eigenvector_sub_identity`,
  `Connected.isIrreducible_signlessLapMatrix`,
  `Connected.pos_of_signlessLapMatrix_mulVec_eq_smul`,
  `Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius`,
  `Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right`,
  `Connected.signlessLapSpectralRadius_lt_of_lt_right`,
  `Connected.signlessLapSpectralRadius_induce_lt_of_ssubset`,
  `Connected.two_mul_card_sub_one_lt_signlessLapSpectralRadius_of_isClique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open SimpleGraph
open scoped Matrix

/-! ### 1. Connected Perron–Frobenius Positivity and Strict Subgraph Monotonicity -/

section ConnectedPerronFrobenius

private noncomputable def walkToSignlessLapQuiverPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.signlessLapMatrix ℝ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.signlessLapMatrix ℝ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (G.signlessLapMatrix ℝ).toQuiver
    have hpos : (0 : ℝ) < G.signlessLapMatrix ℝ _ _ := by
      simp [signlessLapMatrix_apply_ne G ℝ (G.ne_of_adj hadj), hadj]
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToSignlessLapQuiverPath G w)

private lemma walkToSignlessLapQuiverPath_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (G.signlessLapMatrix ℝ).toQuiver _ _
        (walkToSignlessLapQuiverPath G w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (G.signlessLapMatrix ℝ).toQuiver
    dsimp only [walkToSignlessLapQuiverPath]
    rw [@Quiver.Path.length_comp V (G.signlessLapMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.signlessLapMatrix ℝ).toQuiver,
      walkToSignlessLapQuiverPath_length G w, Walk.length_cons, Nat.add_comm]

/-- For any connected simple graph on a nontrivial finite vertex type, `G.signlessLapMatrix ℝ`
is an irreducible nonnegative matrix. -/
theorem Connected.isIrreducible_signlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  refine ⟨G.signlessLapMatrix_nonneg, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hG i k
  obtain ⟨w₂⟩ := hG k j
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hki.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk i j := w₁.append w₂
  refine ⟨walkToSignlessLapQuiverPath G w, ?_⟩
  rw [walkToSignlessLapQuiverPath_length G w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

variable {V : Type*} [Fintype V]

/-- Every nonzero nonnegative eigenvector of the signless Laplacian matrix of a connected finite
simple graph has strictly positive entries. -/
theorem Connected.pos_of_signlessLapMatrix_mulVec_eq_smul [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    {r : ℝ} (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have hwj : 0 < w j := (hw j).lt_of_ne' hj
    exact Subsingleton.elim i j ▸ hwj
  · exact (Connected.isIrreducible_signlessLapMatrix hG).pos_of_mulVec_eq_smul hw hw0 heig i

/-- Every nonzero nonnegative eigenvector of the signless Laplacian matrix of a connected finite
simple graph corresponds to the eigenvalue `G.signlessLapSpectralRadius`. -/
theorem Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) :
    r = G.signlessLapSpectralRadius := by
  have : Nonempty V := hG.nonempty
  have hw_pos : ∀ i, 0 < w i :=
    Connected.pos_of_signlessLapMatrix_mulVec_eq_smul hG hw hw0 heig
  rw [G.signlessLapSpectralRadius_def]
  exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.signlessLapMatrix_nonneg hw_pos heig).symm

/-- Every connected finite simple graph admits a strictly positive unit eigenvector for its
signless Laplacian spectral radius `G.signlessLapSpectralRadius`. -/
theorem Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact ⟨v, Connected.pos_of_signlessLapMatrix_mulVec_eq_smul hG hv_nn hv_ne heig, hv1, heig⟩

private lemma dotProduct_signlessLapMatrix_mulVec_le_of_le_aux [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (x : V → ℝ) :
    x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) ≤ x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) := by
  rw [H.dotProduct_signlessLapMatrix_mulVec, G.dotProduct_signlessLapMatrix_mulVec]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    two_pos.le
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact sq_nonneg _
  · exact le_rfl

/-- **Strict monotonicity equality criterion (connected supergraph)**: if `H ≤ G` and `G` is
connected, then `H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G`. -/
theorem Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G := by
  classical
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ ?_⟩
  · have : Nonempty V := hG.nonempty
    obtain ⟨v, hv_nn, hv1, heigH⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hH_ray : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius := by
      rw [heigH, dotProduct_smul, smul_eq_mul, hv1, mul_one, heq]
    have hHG_le := dotProduct_signlessLapMatrix_mulVec_le_of_le_aux hHG v
    have hG_ray : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) ≤ G.signlessLapSpectralRadius := by
      simpa [hv1] using G.signlessLapSpectralRadius_dotProduct_mulVec_le v
    have hG_att : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
        (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue * (v ⬝ᵥ v) := by
      rw [← G.signlessLapSpectralRadius_eq_maxEigenvalue, hv1, mul_one]
      exact le_antisymm hG_ray (hH_ray ▸ hHG_le)
    have heigG : G.signlessLapMatrix ℝ *ᵥ v = G.signlessLapSpectralRadius • v := by
      rw [G.signlessLapSpectralRadius_eq_maxEigenvalue]
      exact (G.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hG_att
    have hv_pos : ∀ i, 0 < v i :=
      Connected.pos_of_signlessLapMatrix_mulVec_eq_smul hG hv_nn hv_ne heigG
    have hdiff_zero :
        v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) - v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = 0 := by
      rw [hH_ray, heigG, dotProduct_smul, smul_eq_mul, hv1, mul_one, sub_self]
    rw [G.dotProduct_signlessLapMatrix_mulVec v, H.dotProduct_signlessLapMatrix_mulVec v,
      ← sub_div, div_eq_zero_iff] at hdiff_zero
    have hsum_zero :
        (∑ i : V, ∑ j : V,
          ((if G.Adj i j then (v i + v j) ^ 2 else 0) -
            (if H.Adj i j then (v i + v j) ^ 2 else 0))) = 0 := by
      have hsub := hdiff_zero.resolve_right two_pos.ne'
      simpa only [← Finset.sum_sub_distrib] using hsub
    have hterm_nn : ∀ i j : V,
        0 ≤ (if G.Adj i j then (v i + v j) ^ 2 else 0) -
          (if H.Adj i j then (v i + v j) ^ 2 else 0) := fun i j ↦ by
      split_ifs with h1 h2 h2
      · exact sub_nonneg.mpr le_rfl
      · exact sub_nonneg.mpr (sq_nonneg _)
      · exact absurd (hHG h2) h1
      · simp
    have hrow_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp hsum_zero
    ext i j
    refine ⟨fun hij ↦ hHG hij, fun hij ↦ ?_⟩
    have hterm_ij :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
        (hrow_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    by_contra hnH
    simp only [hij, ↓reduceIte, hnH, sub_zero] at hterm_ij
    have hpos_ij : 0 < (v i + v j) ^ 2 := sq_pos_of_pos (add_pos (hv_pos i) (hv_pos j))
    linarith
  · subst h_eq
    exact signlessLapSpectralRadius_congr _ _

/-- **Strict monotonicity equality criterion (connected subgraph)**: if `H ≤ G` and `H` is
connected, then `H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G`. -/
theorem Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H ≤ G) :
    H.signlessLapSpectralRadius = G.signlessLapSpectralRadius ↔ H = G :=
  Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right (hH.mono hHG) hHG

/-- Strict subgraph monotonicity of `SimpleGraph.signlessLapSpectralRadius` when the supergraph
`G` is connected: `H < G → H.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_lt_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
  (signlessLapSpectralRadius_mono hHG.le).lt_of_ne
    (mt (Connected.signlessLapSpectralRadius_eq_iff_eq_of_le_right hG hHG.le).mp hHG.ne)

/-- Strict subgraph monotonicity of `SimpleGraph.signlessLapSpectralRadius` when the subgraph `H`
is connected: `H < G → H.signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_lt_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H < G) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius :=
  Connected.signlessLapSpectralRadius_lt_of_lt_right (hH.mono hHG.le) hHG

/-- Adding any non-edge `s(u, v)` (`u ≠ v`, `¬ G.Adj u v`) to a connected finite simple graph `G`
strictly increases its signless Laplacian spectral radius. -/
theorem Connected.signlessLapSpectralRadius_lt_sup_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj] :
    G.signlessLapSpectralRadius <
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).signlessLapSpectralRadius :=
  Connected.signlessLapSpectralRadius_lt_of_lt_left hG (G.lt_sup_edge u v huv hadj)

end ConnectedPerronFrobenius

/-! ### 2. Injective Homomorphism Monotonicity, Induced Subgraphs, and Cliques -/

section HomAndInduce

/-- Monotonicity of the signless Laplacian spectral radius under injective graph homomorphisms: if
`f : H →g G` is injective between finite simple graphs, then
`H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`. -/
theorem Hom.signlessLapSpectralRadius_le_of_injective {V W : Type*} [Fintype V] [Fintype W]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H →g G) (hf : Function.Injective f) :
    H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signlessLapSpectralRadius_isEmpty]
    exact signlessLapSpectralRadius_nonneg G
  · obtain ⟨v, -, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    let w : W → ℝ := Function.extend f v (fun _ ↦ 0)
    have hw_apply : ∀ u : V, w (f u) = v u := fun u ↦ hf.extend_apply v (fun _ ↦ 0) u
    have hw_notMem : ∀ y : W, y ∉ Set.range f → w y = 0 :=
      fun y hy ↦ Function.extend_apply' v (fun _ ↦ 0) y hy
    have hw_dot : w ⬝ᵥ w = 1 := by
      rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ y ∈ Set.range f)]
      have houtside : ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ Set.range f), w y * w y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [hw_notMem y (Finset.mem_filter.mp hy).2, mul_zero]
      have hinside :
          ∑ y ∈ Finset.univ.filter (fun y ↦ y ∈ Set.range f), w y * w y =
            ∑ u : V, v u * v u := by
        refine Finset.sum_nbij'
          (fun y ↦ if h : y ∈ Set.range f then h.choose else Classical.arbitrary V)
          (fun u ↦ f u) ?_ ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
        · intro y hy
          have hy' : y ∈ Set.range f := (Finset.mem_filter.mp hy).2
          simpa [hy'] using hy'.choose_spec
        · intro u _
          have hu : f u ∈ Set.range f := ⟨u, rfl⟩
          simpa [hu] using hf hu.choose_spec
        · intro y hy
          have hy' : y ∈ Set.range f := (Finset.mem_filter.mp hy).2
          have hy_eq : f hy'.choose = y := hy'.choose_spec
          simp only [hy', ↓reduceDIte]
          conv_lhs => rw [← hy_eq, hw_apply]
      rw [houtside, add_zero, hinside]
      exact hv1
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_dot
    have hH_ray : H.signlessLapSpectralRadius = v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hle_ray : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) ≤ w ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w) := by
      rw [H.dotProduct_signlessLapMatrix_mulVec v, G.dotProduct_signlessLapMatrix_mulVec w]
      refine div_le_div_of_nonneg_right ?_ two_pos.le
      calc
        ∑ a : V, ∑ b : V, (if H.Adj a b then (v a + v b) ^ 2 else 0)
            ≤ ∑ a : V, ∑ b : V, (if G.Adj (f a) (f b) then (w (f a) + w (f b)) ^ 2 else 0) := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              rw [hw_apply a, hw_apply b]
              split_ifs with h1 h2 h2
              · exact le_rfl
              · exact absurd (f.map_rel h1) h2
              · exact sq_nonneg _
              · exact le_rfl
        _ = ∑ a : V, ∑ y ∈ Finset.univ.image f,
              (if G.Adj (f a) y then (w (f a) + w y) ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
        _ ≤ ∑ a : V, ∑ y : W, (if G.Adj (f a) y then (w (f a) + w y) ^ 2 else 0) := by
              refine Finset.sum_le_sum fun a _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦ ?_
              split_ifs <;> positivity
        _ = ∑ x ∈ Finset.univ.image f, ∑ y : W, (if G.Adj x y then (w x + w y) ^ 2 else 0) := by
              rw [Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
        _ ≤ ∑ x : W, ∑ y : W, (if G.Adj x y then (w x + w y) ^ 2 else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
                Finset.sum_nonneg fun y _ ↦ ?_
              split_ifs <;> positivity
    have hG_le : H.signlessLapSpectralRadius * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w) := by
      rw [hw_dot, mul_one, hH_ray]
      exact hle_ray
    exact G.le_signlessLapSpectralRadius_of_dotProduct_mulVec hw_ne hG_le

/-- Signless Laplacian spectral radius monotonicity under passing to an induced subgraph on
`S : Set V`. -/
theorem signlessLapSpectralRadius_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius :=
  Hom.signlessLapSpectralRadius_le_of_injective (Embedding.induce S).toHom Subtype.val_injective

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := w) huw p, hu, hv => by
      by_cases hw : w ∈ S
      · exact exists_adj_mem_notMem_of_walk p hw hv
      · exact ⟨u, hu, w, hw, huw⟩

/-- Strict signless Laplacian spectral-radius monotonicity for non-isomorphic injective
homomorphisms into a connected finite simple graph on a nonempty domain vertex type. -/
theorem signlessLapSpectralRadius_lt_of_hom_injective_of_not_iso {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty V] {H : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected)
    (f : H →g G) (hf : Function.Injective f) (hnot : ¬ Nonempty (H ≃g G)) :
    H.signlessLapSpectralRadius < G.signlessLapSpectralRadius := by
  classical
  let H' : SimpleGraph W :=
    { Adj := fun x y ↦ ∃ a b : V, f a = x ∧ f b = y ∧ H.Adj a b
      symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
      loopless := ⟨fun _ ⟨a, b, ha, hb, hab⟩ ↦ H.loopless.irrefl a (hf (ha.trans hb.symm) ▸ hab)⟩ }
  have hH'_le : H' ≤ G := fun _ _ ⟨_, _, ha, hb, hab⟩ ↦ ha ▸ hb ▸ f.map_rel hab
  have hH'_lt : H' < G := by
    refine lt_of_le_of_ne hH'_le fun heq ↦ ?_
    by_cases hsurj : Set.range f = Set.univ
    · have hbij : Function.Bijective f :=
        ⟨hf, fun y ↦ (Set.ext_iff.mp hsurj y).mpr trivial⟩
      let e : H ≃g G :=
        { toEquiv := Equiv.ofBijective f hbij
          map_rel_iff' := fun {a b} ↦ by
            constructor
            · intro hadj
              have hadj' : H'.Adj (f a) (f b) := heq.symm ▸ hadj
              rcases hadj' with ⟨a', b', ha', hb', hab'⟩
              exact (hf ha') ▸ (hf hb') ▸ hab'
            · intro hab
              exact f.map_rel hab }
      exact hnot ⟨e⟩
    · obtain ⟨a₀⟩ := ‹Nonempty V›
      have hne : (Set.range f).Nonempty := ⟨f a₀, a₀, rfl⟩
      have hv_ex : ∃ y : W, y ∉ Set.range f := by
        by_contra hall
        push Not at hall
        exact hsurj (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨y, hy⟩ := hv_ex
      obtain ⟨p⟩ := hG (f a₀) y
      have hf0 : f a₀ ∈ Set.range f := ⟨a₀, rfl⟩
      obtain ⟨x, _, z, hz, hxz⟩ := exists_adj_mem_notMem_of_walk p hf0 hy
      have hadj' : H'.Adj x z := heq.symm ▸ hxz
      rcases hadj' with ⟨_, b, _, hb, _⟩
      exact hz ⟨b, hb⟩
  let f' : H →g H' := ⟨f, fun {a b} hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩
  exact lt_of_le_of_lt (Hom.signlessLapSpectralRadius_le_of_injective f' hf)
    (Connected.signlessLapSpectralRadius_lt_of_lt_right hG hH'_lt)

/-- Strict signless Laplacian spectral-radius monotonicity for proper nonempty induced subgraphs
of a connected finite simple graph: if `G` is connected, `S.Nonempty`, and `S ≠ Set.univ`, then
`(G.induce S).signlessLapSpectralRadius < G.signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_induce_lt_of_ssubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (hSne : S.Nonempty) (hSlt : S ≠ Set.univ) :
    (G.induce S).signlessLapSpectralRadius < G.signlessLapSpectralRadius := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.Adj a b
      symm := ⟨fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, hab.symm⟩⟩
      loopless := ⟨fun a ⟨_, _, haa⟩ ↦ G.loopless.irrefl a haa⟩ }
  have hHG_lt : H < G := by
    refine lt_of_le_of_ne (fun _ _ ⟨_, _, hab⟩ ↦ hab) fun heq ↦ ?_
    obtain ⟨u, hu⟩ := hSne
    have hv_ex : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hSlt (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hv_ex
    obtain ⟨p⟩ := hG u v
    obtain ⟨a, _, b, hb, hab⟩ := exists_adj_mem_notMem_of_walk p hu hv
    exact hb (heq.symm ▸ hab : H.Adj a b).2.1
  let f : G.induce S →g H := ⟨Subtype.val, fun {a b} hab ↦ ⟨a.2, b.2, hab⟩⟩
  exact lt_of_le_of_lt (Hom.signlessLapSpectralRadius_le_of_injective f Subtype.val_injective)
    (Connected.signlessLapSpectralRadius_lt_of_lt_right hG hHG_lt)

/-- Strict clique lower bound for the signless Laplacian spectral radius of a connected finite
simple graph: if `S` is a nonempty proper clique of a connected graph `G`, then
`2 * ((S.card : ℝ) - 1) < G.signlessLapSpectralRadius`. -/
theorem Connected.two_mul_card_sub_one_lt_signlessLapSpectralRadius_of_isClique {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {S : Finset V}
    (hSne : S.Nonempty) (hSlt : S.card < Fintype.card V) (hclique : G.IsClique (S : Set V)) :
    2 * ((S.card : ℝ) - 1) < G.signlessLapSpectralRadius := by
  classical
  have hS_ne : (S : Set V).Nonempty := hSne
  have hS_ne_univ : (S : Set V) ≠ Set.univ := fun huniv ↦ by
    have hfin : S = Finset.univ := by
      ext v
      simp [← Finset.mem_coe, huniv]
    subst hfin
    exact hSlt.ne Finset.card_univ
  have hlt := Connected.signlessLapSpectralRadius_induce_lt_of_ssubset hG hS_ne hS_ne_univ
  have : Nonempty (S : Set V) := hS_ne.to_subtype
  let e : G.induce (S : Set V) ≃g (⊤ : SimpleGraph (S : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.refl_apply, top_adj, comap_adj, Function.Embedding.coe_subtype]
        exact ⟨fun hne ↦ hclique a.2 b.2 (Subtype.coe_ne_coe.mpr hne),
          fun hab hne ↦ G.loopless.irrefl a.1 (congrArg Subtype.val hne ▸ hab)⟩ }
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have htop : (G.induce (S : Set V)).signlessLapSpectralRadius = 2 * ((S.card : ℝ) - 1) := by
    rw [e.signlessLapSpectralRadius_eq, signlessLapSpectralRadius_top, hcard]
  linarith

end HomAndInduce

/-! ### 3. Signless Laplacian Perturbations and the Hong–Zhang Edge-Rotation Theorem -/

section PerturbationsAndRotateEdges

variable {V : Type*} [Fintype V]

/-- Bilinear signless Laplacian spectral-radius difference identity for two finite simple graphs
`G` and `H` on a common vertex type `V` with eigenvectors `x` and `y` for their spectral radii:
`(q(H) - q(G)) (y ⬝ᵥ x) = y ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)`. -/
theorem signlessLapSpectralRadius_sub_mul_dotProduct [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V → ℝ}
    (hx : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hy : H.signlessLapMatrix ℝ *ᵥ y = H.signlessLapSpectralRadius • y) :
    (H.signlessLapSpectralRadius - G.signlessLapSpectralRadius) * (y ⬝ᵥ x) =
      y ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul]
  have hsym : y ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) = H.signlessLapSpectralRadius * (y ⬝ᵥ x) := by
    rw [(H.isSymm_signlessLapMatrix ℝ).dotProduct_mulVec_comm, hy, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  rw [hsym]
  ring

/-- Bilinear strict signless Laplacian spectral-radius comparison: if strictly positive
eigenvectors `x` of `Q(G)` and `y` of `Q(H)` satisfy `0 < y ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)`, then
`q(G) < q(H)`. -/
theorem signlessLapSpectralRadius_lt_of_dotProduct_sub_pos [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x y : V → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i)
    (hx : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hy : H.signlessLapMatrix ℝ *ᵥ y = H.signlessLapSpectralRadius • y)
    (hpos : 0 < y ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x)) :
    G.signlessLapSpectralRadius < H.signlessLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp at hpos
  · obtain ⟨i₀⟩ := hV
    have hyx_pos : 0 < y ⬝ᵥ x := by
      rw [dotProduct]
      exact lt_of_lt_of_le (mul_pos (hy_pos i₀) (hx_pos i₀))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hy_pos i).le (hx_pos i).le)
          (Finset.mem_univ i₀))
    rw [← signlessLapSpectralRadius_sub_mul_dotProduct hx hy] at hpos
    linarith [pos_of_mul_pos_left hpos hyx_pos.le]

/-- Quadratic strict signless Laplacian spectral-radius comparison: if a nonzero eigenvector `x`
of `Q(G)` for `q(G)` satisfies `0 < x ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)`, then `q(G) < q(H)`. -/
theorem signlessLapSpectralRadius_lt_of_quad_sub_pos [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {x : V → ℝ} (hx_ne : x ≠ 0)
    (hx : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hpos : 0 < x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x)) :
    G.signlessLapSpectralRadius < H.signlessLapSpectralRadius := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul] at hpos
  have hray := H.signlessLapSpectralRadius_dotProduct_mulVec_le x
  exact lt_of_mul_lt_mul_right (by linarith : G.signlessLapSpectralRadius * (x ⬝ᵥ x) < _)
    hxx_pos.le

/-- Edge-sum quadratic-form formula for `x ⬝ᵥ (Q(G) *ᵥ x)` over `G.edgeFinset`. -/
theorem dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun _ _ ↦ by ring⟩ e := by
  classical
  rw [G.dotProduct_signlessLapMatrix_mulVec x]
  have hdart :
      (∑ i : V, ∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) =
        ∑ d : G.Dart, (x d.fst + x d.snd) ^ 2 := by
    calc ∑ i : V, ∑ j : V, (if G.Adj i j then (x i + x j) ^ 2 else 0)
        = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
            (x p.1 + x p.2) ^ 2 := by
            rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ d : G.Dart, (x d.fst + x d.snd) ^ 2 := by
            refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
              (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun d _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
  have hfib_sum :
      ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = e),
        (x d.fst + x d.snd) ^ 2 =
      ∑ e ∈ G.edgeFinset,
        2 * Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun _ _ ↦ by ring⟩ e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      let d : G.Dart := ⟨(a, b), mem_edgeFinset.mp he⟩
      have hfib : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
        ext d'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact G.dart_edge_eq_iff d' d
      rw [hfib, Finset.sum_pair d.symm_ne.symm]
      simp [d]
      ring
  rw [hfib_sum, ← Finset.mul_sum]
  ring

/-- Edge-switching quadratic perturbation formula for the signless Laplacian:
`x ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)` equals the sum of `(x a + x b)^2` over added edges minus the sum
over deleted edges. -/
theorem dotProduct_signlessLapMatrix_sub_mulVec_self_eq_sum_sdiff_edgeFinset [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V → ℝ) :
    x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun _ _ ↦ by ring⟩ e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun _ _ ↦ by ring⟩ e := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun _ _ ↦ by ring⟩
  rw [Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset H x,
    dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset G x]
  change (∑ e ∈ H.edgeFinset, f e) - (∑ e ∈ G.edgeFinset, f e) =
    (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) - ∑ e ∈ G.edgeFinset \ H.edgeFinset, f e
  have hH : ∑ e ∈ H.edgeFinset, f e =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H.edgeFinset G.edgeFinset),
      Finset.sdiff_union_inter]
  have hG : ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ G.edgeFinset \ H.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [Finset.inter_comm,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter G.edgeFinset H.edgeFinset),
      Finset.sdiff_union_inter]
  linarith

omit [Fintype V] in
private lemma sym2_mk_injOn {p : V} {s : Set V} (hs : ∀ a ∈ s, a ≠ p) :
    Set.InjOn (fun w ↦ s(p, w)) s := fun a ha b _ hab ↦ by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
  rcases hab with ⟨_, rfl⟩ | ⟨_, h⟩
  · rfl
  · exact absurd h (hs a ha)

private lemma rotateEdges_edgeFinset_sdiff [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    (G.rotateEdges u v S).edgeFinset \ G.edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(u, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hrot, hnab⟩
      rcases hrot with
        ⟨hab, _⟩ | ⟨rfl, hbS, hvb, hbu, hnub⟩ | ⟨rfl, haS, hva, hau, hnua⟩
      · exact absurd hab hnab
      · exact ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, hwS, hvw, hwu, hnuw⟩), hnuw⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, hwS, hvw, hwu, hnuw⟩), fun h ↦ hnuw h.symm⟩

private lemma edgeFinset_sdiff_rotateEdges [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    G.edgeFinset \ (G.rotateEdges u v S).edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(v, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hab, hnrot1, _, _⟩
      by_contra hnot
      refine hnrot1 ⟨hab, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
      · rcases h1 with ⟨rfl, hbS, hvb, hbu, hnub⟩
        exact hnot ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rcases h2 with ⟨rfl, haS, hva, hau, hnua⟩
        exact hnot ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hvw,
          ⟨fun ⟨_, hndel, _⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw, fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl⟩⟩
      · exact ⟨hvw.symm,
          ⟨fun ⟨_, _, hndel⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl, fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw⟩⟩

private lemma rotateEdges_injOn_u (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(u, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_insert_iff, not_or] at ha
    exact ha.2.2.1

private lemma rotateEdges_injOn_v (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(v, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, mem_neighborSet] at ha
    exact ha.2.1.ne'

/-- Exact quadratic-form perturbation formula for the signless Laplacian under edge rotation
`G.rotateEdges u v S`:
`x ⬝ᵥ (((G.rotateEdges u v S).signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =`
`(x u - x v) * ∑ w ∈ T, (x u + x v + 2 * x w)`. -/
theorem dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (S : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] (x : V → ℝ) :
    x ⬝ᵥ (((G.rotateEdges u v S).signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      (x u - x v) *
        ∑ w ∈ Finset.univ.filter (fun w ↦
          w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))), (x u + x v + 2 * x w) := by
  classical
  rw [dotProduct_signlessLapMatrix_sub_mulVec_self_eq_sum_sdiff_edgeFinset,
    rotateEdges_edgeFinset_sdiff G u v S, edgeFinset_sdiff_rotateEdges G u v S,
    Finset.sum_image (rotateEdges_injOn_u G u v S),
    Finset.sum_image (rotateEdges_injOn_v G u v S)]
  simp only [Sym2.lift_mk, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- **Hong–Zhang (2005) edge-rotation theorem (positive-eigenvector form)**: if `x` is a strictly
positive eigenvector of `Q(G)` for `q(G)` with `x v ≤ x u`, and `S` is a nonempty subset of
`G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_lt_rotateEdges [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {S : Set V}
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    let _ := Classical.decRel (G.rotateEdges u v S).Adj
    G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius := by
  classical
  let H := G.rotateEdges u v S
  let Tfin : Finset V := Finset.univ.filter fun w ↦
    w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))
  obtain ⟨w₀, hw₀S⟩ := hS_ne
  have : Nonempty V := ⟨w₀⟩
  have hw₀T : w₀ ∈ Tfin :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ⟨hw₀S, hS hw₀S⟩⟩
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨w₀, (hx_pos w₀).ne'⟩
  have hsum_pos : 0 < ∑ w ∈ Tfin, (x u + x v + 2 * x w) := by
    have hterm_pos : ∀ w, 0 < x u + x v + 2 * x w := fun w ↦ by
      linarith [hx_pos u, hx_pos v, hx_pos w]
    exact lt_of_lt_of_le (hterm_pos w₀)
      (Finset.single_le_sum (fun w _ ↦ (hterm_pos w).le) hw₀T)
  have hquad : x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      (x u - x v) * ∑ w ∈ Tfin, (x u + x v + 2 * x w) :=
    dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self G u v S x
  rcases hvu.lt_or_eq with hlt | heq
  · exact signlessLapSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig
      (hquad ▸ mul_pos (sub_pos.mpr hlt) hsum_pos)
  · have hdiff0 : x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) = 0 := by
      rw [hquad, heq, sub_self, zero_mul]
    have hHquad : x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) = G.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hdiff0
      linarith
    refine lt_of_le_of_ne (H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hx_ne hHquad.ge)
      fun hρeq ↦ ?_
    have hH_att : x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) =
        (H.isSymm_signlessLapMatrix ℝ).maxEigenvalue * (x ⬝ᵥ x) := by
      rw [← H.signlessLapSpectralRadius_eq_maxEigenvalue, ← hρeq, hHquad]
    have hHeig : H.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
      rw [hρeq, H.signlessLapSpectralRadius_eq_maxEigenvalue]
      exact (H.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hH_att
    have hrow_eq : (H.signlessLapMatrix ℝ *ᵥ x) u = (G.signlessLapMatrix ℝ *ᵥ x) u := by
      rw [hHeig, hx_eig]
    rw [signlessLapMatrix_mulVec_apply, signlessLapMatrix_mulVec_apply] at hrow_eq
    have hnbr_u : H.neighborFinset u = G.neighborFinset u ∪ Tfin := by
      ext w
      simpa [H, Tfin, mem_neighborFinset] using Set.ext_iff.mp (G.rotateEdges_neighborSet_u u v S) w
    have hdisj : Disjoint (G.neighborFinset u) Tfin := by
      rw [Finset.disjoint_left]
      intro w hwu hwT
      simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_insert_iff, not_or] at hwT
      rw [mem_neighborFinset] at hwu
      exact hwT.2.2.2 hwu
    have hdeg_u : H.degree u = G.degree u + Tfin.card := by
      rw [← H.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree u,
        hnbr_u, Finset.card_union_of_disjoint hdisj]
    have hsum_u :
        ∑ w ∈ H.neighborFinset u, x w = (∑ w ∈ G.neighborFinset u, x w) + ∑ w ∈ Tfin, x w := by
      rw [hnbr_u, Finset.sum_union hdisj]
    rw [hdeg_u, Nat.cast_add, add_mul, hsum_u] at hrow_eq
    have hTcard_pos : (0 : ℝ) < (Tfin.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w₀, hw₀T⟩)
    have hTsum_pos : 0 < ∑ w ∈ Tfin, x w :=
      lt_of_lt_of_le (hx_pos w₀) (Finset.single_le_sum (fun w _ ↦ (hx_pos w).le) hw₀T)
    linarith [mul_pos hTcard_pos (hx_pos u)]

/-- **Hong–Zhang (2005) edge-rotation theorem (connected form)**: if `G` is connected, `x` is a
nonzero nonnegative eigenvector of `Q(G)` for `q(G)` with `x v ≤ x u`, and `S` is a nonempty
subset of `G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_rotateEdges [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {S : Set V}
    {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    let _ := Classical.decRel (G.rotateEdges u v S).Adj
    G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius :=
  Papers.arxiv_2109_01973.signlessLapSpectralRadius_lt_rotateEdges
    (Connected.pos_of_signlessLapMatrix_mulVec_eq_smul hG hx_nn hx_ne hx_eig) hx_eig hvu hS hS_ne

/-- Coordinatewise signless Laplacian eigen-equation expansion: if `G.signlessLapMatrix ℝ *ᵥ f =
r • f`, then `(r - (G.degree u : ℝ)) * f u = ∑ w ∈ G.neighborFinset u, f w`. -/
theorem signlessLapSpectralRadius_mulVec_apply [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℝ} {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ f = r • f) (u : V) :
    (r - (G.degree u : ℝ)) * f u = ∑ w ∈ G.neighborFinset u, f w := by
  have hu := congrFun heig u
  rw [SimpleGraph.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hu
  linarith

/-- Coordinate difference identity (`\label{eqeq6}`, Section 4) for any eigenvector `f` of
`G.signlessLapMatrix ℝ` with eigenvalue `r` and any vertices `u, v : V`:
`(r - (G.degree u : ℝ)) * (f u - f v) = ((G.degree u : ℝ) - (G.degree v : ℝ)) * f v +`
`(∑ s ∈ G.neighborFinset u \ G.neighborFinset v, f s) -`
`(∑ t ∈ G.neighborFinset v \ G.neighborFinset u, f t)`. -/
theorem signlessLap_eigenvector_sub_identity [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℝ} {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ f = r • f) (u v : V) :
    (r - (G.degree u : ℝ)) * (f u - f v) =
      ((G.degree u : ℝ) - (G.degree v : ℝ)) * f v +
        (∑ s ∈ G.neighborFinset u \ G.neighborFinset v, f s) -
        ∑ t ∈ G.neighborFinset v \ G.neighborFinset u, f t := by
  have hu := signlessLapSpectralRadius_mulVec_apply heig u
  have hv := signlessLapSpectralRadius_mulVec_apply heig v
  have hNu : ∑ s ∈ G.neighborFinset u, f s =
      (∑ s ∈ G.neighborFinset u \ G.neighborFinset v, f s) +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hNv : ∑ t ∈ G.neighborFinset v, f t =
      (∑ t ∈ G.neighborFinset v \ G.neighborFinset u, f t) +
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, f w := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  linarith

end PerturbationsAndRotateEdges

/-! ### 4. Kelmans Monotonicity for the Signless Laplacian Spectral Radius -/

section Kelmans

variable {V : Type*} [Fintype V]

private lemma signlessLapMatrix_congr_adj [DecidableEq V] {H G : SimpleGraph V}
    {dH : DecidableRel H.Adj} {dG : DecidableRel G.Adj} (hHG : H = G) :
    @signlessLapMatrix V H ℝ _ _ _ dH = @signlessLapMatrix V G ℝ _ _ _ dG := by
  subst hHG
  have hd : dH = dG := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd
  rfl

private lemma signlessLapSpectralRadius_le_kelmans_of_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x) (hba : x b ≤ x a) :
    let _ := Classical.decRel (G.kelmans a b).Adj
    G.signlessLapSpectralRadius ≤ (G.kelmans a b).signlessLapSpectralRadius := by
  classical
  let S := G.neighborSet b \ insert a (G.neighborSet a)
  have hcongr : (G.kelmans a b).signlessLapMatrix ℝ = (G.rotateEdges a b S).signlessLapMatrix ℝ :=
    signlessLapMatrix_congr_adj (G.kelmans_def a b)
  have hquad := dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self G a b S x
  have hnn : 0 ≤ x ⬝ᵥ (((G.kelmans a b).signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) := by
    rw [hcongr, hquad]
    refine mul_nonneg (sub_nonneg.mpr hba) (Finset.sum_nonneg fun w _ ↦ ?_)
    linarith [hx_nn a, hx_nn b, hx_nn w]
  rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hnn
  exact (G.kelmans a b).le_signlessLapSpectralRadius_of_dotProduct_mulVec hx_ne (by linarith)

/-- **Li–Ning (2016) Kelmans monotonicity for the signless Laplacian spectral radius**: for any
finite simple graph `G` and any vertices `u, v : V`, the Kelmans transformation does not decrease
the signless Laplacian spectral radius:
`G.signlessLapSpectralRadius ≤ (G.kelmans u v).signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_le_kelmans (G : SimpleGraph V) (u v : V)
    [DecidableRel G.Adj] :
    let _ := Classical.decRel (G.kelmans u v).Adj
    G.signlessLapSpectralRadius ≤ (G.kelmans u v).signlessLapSpectralRadius := by
  classical
  intro _
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signlessLapSpectralRadius_isEmpty, signlessLapSpectralRadius_isEmpty]
  · obtain ⟨x, hx_nn, hx1, hx_eig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    rcases le_total (x v) (x u) with hvu | huv
    · exact signlessLapSpectralRadius_le_kelmans_of_le hx_nn hx_ne hx_eig hvu
    · rw [(G.kelmansSymmIso u v).signlessLapSpectralRadius_eq (H := G.kelmans v u)]
      exact signlessLapSpectralRadius_le_kelmans_of_le hx_nn hx_ne hx_eig huv

private lemma signlessLapSpectralRadius_lt_kelmans_of_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hba : x b ≤ x a) (hb : (G.neighborSet b \ insert a (G.neighborSet a)).Nonempty) :
    let _ := Classical.decRel (G.kelmans a b).Adj
    G.signlessLapSpectralRadius < (G.kelmans a b).signlessLapSpectralRadius := by
  classical
  intro _
  let S := G.neighborSet b \ insert a (G.neighborSet a)
  have hlt := signlessLapSpectralRadius_lt_rotateEdges (G := G) (u := a) (v := b)
    (S := S) hx_pos hx_eig hba Set.Subset.rfl hb
  have heq : (G.rotateEdges a b S).signlessLapSpectralRadius =
      (G.kelmans a b).signlessLapSpectralRadius := by
    let e : G.rotateEdges a b S ≃g G.kelmans a b :=
      { toEquiv := Equiv.refl V
        map_rel_iff' := by rw [G.kelmans_def a b]; intro _ _; rfl }
    exact e.signlessLapSpectralRadius_eq
  exact heq ▸ hlt

/-- **Strict Kelmans monotonicity for the signless Laplacian (neighborhood form)**: if `G` is
connected and both `G.neighborSet v \ insert u (G.neighborSet u)` and
`G.neighborSet u \ insert v (G.neighborSet v)` are nonempty, then
`G.signlessLapSpectralRadius < (G.kelmans u v).signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_kelmans {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (hv : (G.neighborSet v \ insert u (G.neighborSet u)).Nonempty)
    (hu : (G.neighborSet u \ insert v (G.neighborSet v)).Nonempty) :
    let _ := Classical.decRel (G.kelmans u v).Adj
    G.signlessLapSpectralRadius < (G.kelmans u v).signlessLapSpectralRadius := by
  classical
  intro _
  obtain ⟨x, hx_pos, -, hx_eig⟩ :=
    Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius hG
  rcases le_total (x v) (x u) with hvu | huv
  · exact signlessLapSpectralRadius_lt_kelmans_of_le hx_pos hx_eig hvu hv
  · rw [(G.kelmansSymmIso u v).signlessLapSpectralRadius_eq (H := G.kelmans v u)]
    exact signlessLapSpectralRadius_lt_kelmans_of_le hx_pos hx_eig huv hu

/-- **Strict Kelmans monotonicity for the signless Laplacian (isomorphism form)**: if `G` is
connected and `G.kelmans u v` is not isomorphic to `G`, then
`G.signlessLapSpectralRadius < (G.kelmans u v).signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_kelmans_of_not_iso {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (hnot : ¬ Nonempty (G ≃g G.kelmans u v)) :
    let _ := Classical.decRel (G.kelmans u v).Adj
    G.signlessLapSpectralRadius < (G.kelmans u v).signlessLapSpectralRadius := by
  classical
  have hv : (G.neighborSet v \ insert u (G.neighborSet u)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have heq : G.kelmans u v = G := (G.kelmans_eq_self_iff u v).mpr (Set.sdiff_eq_empty.mp hempty)
    exact hnot ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := by simp [heq] }⟩
  have hu : (G.neighborSet u \ insert v (G.neighborSet v)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have heq : G.kelmans v u = G := (G.kelmans_eq_self_iff v u).mpr (Set.sdiff_eq_empty.mp hempty)
    exact hnot ⟨{ toEquiv := (G.kelmansSymmIso v u).toEquiv
                  map_rel_iff' := fun {a b} ↦ by
                    simpa [heq] using (G.kelmansSymmIso v u).map_rel_iff (a := a) (b := b) }⟩
  exact Connected.signlessLapSpectralRadius_lt_kelmans hG hv hu

end Kelmans

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- On `Fin 3`, the path graph `pathGraph 3` (`P₃`) has signless Laplacian spectral radius `3`. -/
theorem signlessLapSpectralRadius_pathGraph_three :
    (pathGraph 3).signlessLapSpectralRadius = 3 := by
  let v : Fin 3 → ℝ := ![1, 2, 1]
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [v] at this
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
  have heig : (pathGraph 3).signlessLapMatrix ℝ *ᵥ v = (3 : ℝ) • v := by
    ext i
    rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> dsimp
    · have hN0 : (pathGraph 3).neighborFinset 0 = {1} := by decide
      rw [hdeg0, hN0]
      norm_num [v]
    · have hN1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
      rw [hdeg1, hN1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      norm_num [v]
    · have hN2 : (pathGraph 3).neighborFinset 2 = {1} := by decide
      rw [hdeg2, hN2]
      norm_num [v]
  exact (Connected.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul
    (connected_pathGraph_add_one 2) hv_nn hv_ne heig).symm

/-- Concrete connected strict-increase witness:
`(pathGraph 3).signlessLapSpectralRadius < (completeGraph (Fin 3)).signlessLapSpectralRadius`
(`3 < 4`). -/
theorem signlessLapSpectralRadius_pathGraph_three_lt_completeGraph_fin_three :
    (pathGraph 3).signlessLapSpectralRadius < (completeGraph (Fin 3)).signlessLapSpectralRadius :=
  Connected.signlessLapSpectralRadius_lt_of_lt_left (connected_pathGraph_add_one 2)
    pathGraph_three_lt_completeGraph_fin_three

/-- Concrete strict clique lower-bound witness on `pathGraph 3` (`P₃`) with clique `{0, 1}`:
`2 * ((2 : ℝ) - 1) < (pathGraph 3).signlessLapSpectralRadius` (`2 < 3`). -/
theorem two_mul_card_sub_one_lt_signlessLapSpectralRadius_pathGraph_three :
    2 * ((({0, 1} : Finset (Fin 3)).card : ℝ) - 1) <
      (pathGraph 3).signlessLapSpectralRadius :=
  Connected.two_mul_card_sub_one_lt_signlessLapSpectralRadius_of_isClique
    (connected_pathGraph_add_one 2) ⟨0, by simp⟩ (by decide) fun a ha b hb _ ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp_all [pathGraph_adj]

/-- Strict Kelmans increase witness on `pathGraph 4` (`P₄`) with `u = 1, v = 2` (transforming
`P₄` into the star `K_{1, 3}`): `(pathGraph 4).signlessLapSpectralRadius <
((pathGraph 4).kelmans 1 2).signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_pathGraph_four_lt_kelmans :
    let _ := Classical.decRel ((pathGraph 4).kelmans 1 2).Adj
    (pathGraph 4).signlessLapSpectralRadius <
      ((pathGraph 4).kelmans 1 2).signlessLapSpectralRadius :=
  Connected.signlessLapSpectralRadius_lt_kelmans (connected_pathGraph_add_one 3)
    ⟨3, by simp [mem_neighborSet, pathGraph_adj]⟩
    ⟨0, by simp [mem_neighborSet, pathGraph_adj]⟩

/-- Concrete Hong–Zhang witness on `pathGraph 4` (`P₄`) in the tie case `x 1 = x 2`:
rotating `{2, 3}` to `{1, 3}` strictly increases the signless Laplacian spectral radius. -/
theorem signlessLapSpectralRadius_pathGraph_four_lt_rotateEdges_eq :
    let _ := Classical.decRel ((pathGraph 4).rotateEdges 1 2 {3}).Adj
    (pathGraph 4).signlessLapSpectralRadius <
      ((pathGraph 4).rotateEdges 1 2 {3}).signlessLapSpectralRadius := by
  classical
  obtain ⟨x, hx_pos, -, hx_eig⟩ :=
    Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius (connected_pathGraph_add_one 3)
  let σ : pathGraph 4 ≃g pathGraph 4 :=
    { toEquiv := Fin.revPerm
      map_rel_iff' := fun {a b} ↦ by
        simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
        omega }
  let y : Fin 4 → ℝ := fun i ↦ x (σ.toEquiv.symm i)
  have hy_pos : ∀ i, 0 < y i := fun i ↦ hx_pos (σ.toEquiv.symm i)
  have hy_ne : y ≠ 0 := Function.ne_iff.mpr ⟨0, (hy_pos 0).ne'⟩
  have hy_eig : (pathGraph 4).signlessLapMatrix ℝ *ᵥ y =
      (pathGraph 4).signlessLapSpectralRadius • y := by
    ext i
    have hmul : ((pathGraph 4).signlessLapMatrix ℝ *ᵥ y) i =
        ((pathGraph 4).signlessLapMatrix ℝ *ᵥ x) (σ.toEquiv.symm i) := by
      conv_lhs => rw [← σ.reindex_signlessLapMatrix ℝ]
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv σ.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, y]
      rfl
    rw [hmul, hx_eig]
    rfl
  have hirr := Connected.isIrreducible_signlessLapMatrix (connected_pathGraph_add_one 3)
  obtain ⟨c, hc_pos, hy_eq⟩ :=
    hirr.exists_pos_eq_smul_of_mulVec_eq_smul hx_pos hx_eig (fun i ↦ (hy_pos i).le) hy_ne hy_eig
  have hc_one : c = 1 := by
    have hdot : y ⬝ᵥ y = (c • x) ⬝ᵥ (c • x) := by rw [hy_eq]
    have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
      simpa only [dotProduct, y] using
        Fintype.sum_equiv σ.toEquiv.symm
          (fun i ↦ x (σ.toEquiv.symm i) * x (σ.toEquiv.symm i))
          (fun i ↦ x i * x i) fun _ ↦ rfl
    have hx_pos_dot : 0 < x ⬝ᵥ x :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hx_pos i) (hx_pos i)) Finset.univ_nonempty
    rw [hyy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
    have hcsq : c ^ 2 = 1 := by nlinarith
    nlinarith [hc_pos]
  have hx12 : x 1 = x 2 := by
    have h1 := congrFun hy_eq 1
    rw [hc_one, one_smul] at h1
    have hsym1 : σ.toEquiv.symm 1 = 2 := by decide
    simpa [y, hsym1] using h1.symm
  exact Connected.signlessLapSpectralRadius_lt_rotateEdges (connected_pathGraph_add_one 3)
    (fun i ↦ (hx_pos i).le) (Function.ne_iff.mpr ⟨0, (hx_pos 0).ne'⟩) hx_eig
    hx12.ge (fun w hw ↦ by
      simp only [Set.mem_singleton_iff] at hw
      subst hw
      simp [mem_neighborSet, pathGraph_adj])
    ⟨3, Set.mem_singleton 3⟩

/-- Sharpness witness for non-isomorphism in strict Kelmans monotonicity on `pathGraph 3` (`P₃`)
with `u = 0, v = 1`: `(pathGraph 3).kelmans 0 1 ≠ pathGraph 3`, yet
`Nonempty (pathGraph 3 ≃g (pathGraph 3).kelmans 0 1)` and the signless Laplacian spectral radius
is unchanged. -/
theorem kelmans_pathGraph_three_ne_self_and_iso_and_signlessLapSpectralRadius_eq :
    let _ := Classical.decRel ((pathGraph 3).kelmans 0 1).Adj
    (pathGraph 3).kelmans 0 1 ≠ pathGraph 3 ∧
      Nonempty (pathGraph 3 ≃g (pathGraph 3).kelmans 0 1) ∧
      ((pathGraph 3).kelmans 0 1).signlessLapSpectralRadius =
        (pathGraph 3).signlessLapSpectralRadius := by
  classical
  have hne : (pathGraph 3).kelmans 0 1 ≠ pathGraph 3 := fun heq ↦ by
    have hadj : ((pathGraph 3).kelmans 0 1).Adj 0 2 := by simp [kelmans_adj, pathGraph_adj]
    rw [heq] at hadj
    simp [pathGraph_adj] at hadj
  have h10 : (pathGraph 3).kelmans 1 0 = pathGraph 3 := by
    rw [kelmans_eq_self_iff]
    intro w hw
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff] at hw ⊢
    omega
  let e : pathGraph 3 ≃g (pathGraph 3).kelmans 0 1 :=
    { toEquiv := ((pathGraph 3).kelmansSymmIso 1 0).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simpa [h10] using ((pathGraph 3).kelmansSymmIso 1 0).map_rel_iff (a := a) (b := b) }
  exact ⟨hne, ⟨e⟩, e.signlessLapSpectralRadius_eq.symm⟩

/-- Connectedness is necessary for `Connected.isIrreducible_signlessLapMatrix`: on `Fin 2`, the
signless Laplacian matrix of the edgeless graph `⊥` is zero and not irreducible. -/
theorem not_isIrreducible_signlessLapMatrix_bot_fin_two :
    ¬ ((⊥ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ).IsIrreducible := by
  intro hirr
  let _ : Quiver (Fin 2) := ((⊥ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ).toQuiver
  obtain ⟨p, -⟩ := hirr.connected (0 : Fin 2) (1 : Fin 2)
  have heq : ∀ {a b : Fin 2}, Quiver.Path a b → a = b := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y _ e _ =>
      have hpos : (0 : ℝ) < (⊥ : SimpleGraph (Fin 2)).signlessLapMatrix ℝ x y := e.down
      rw [signlessLapMatrix_bot] at hpos
      simp at hpos
  exact (by decide : (0 : Fin 2) ≠ 1) (heq p)

/-- Connectedness is necessary for strict subgraph monotonicity of the signless Laplacian spectral
radius: on `Fin 4`, adding a disjoint edge (`K₂ ⊔ K₁ ⊔ K₁ < K₂ ⊔ K₂`) preserves
`signlessLapSpectralRadius = 2`. -/
theorem exists_lt_signlessLapSpectralRadius_eq_of_not_connected :
    ∃ (H G : SimpleGraph (Fin 4)) (dH : DecidableRel H.Adj) (dG : DecidableRel G.Adj),
      H < G ∧ @signlessLapSpectralRadius _ _ H dH = @signlessLapSpectralRadius _ _ G dG := by
  let H : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  let _ : DecidableRel H.Adj := fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ _))
  let _ : DecidableRel G.Adj := fun a b ↦
    inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ _))
  refine ⟨H, G, inferInstance, inferInstance, ?_, ?_⟩
  · refine lt_of_le_of_ne (fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)) fun heq ↦ ?_
    have hadj : G.Adj 2 3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [← heq] at hadj
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · have hH_ge : (2 : ℝ) ≤ H.signlessLapSpectralRadius := by
      let v : Fin 4 → ℝ := ![1, 1, 0, 0]
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have := congrFun h0 0
        norm_num [v] at this
      refine H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hv_ne ?_
      have hv1 : v ⬝ᵥ v = 2 := by
        simp only [v, dotProduct, Fin.sum_univ_four]
        norm_num
      have hHv : v ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ v) = 4 := by
        rw [H.dotProduct_signlessLapMatrix_mulVec v]
        simp only [Fin.sum_univ_four, H, v]
        norm_num
      rw [hv1, hHv]
      norm_num
    have hG_le : G.signlessLapSpectralRadius ≤ 2 := by
      obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
      have hG_ray : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = G.signlessLapSpectralRadius := by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
      have hquad : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
        have hG_eq :
            v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) = (v 0 + v 1) ^ 2 + (v 2 + v 3) ^ 2 := by
          rw [G.dotProduct_signlessLapMatrix_mulVec v]
          simp only [Fin.sum_univ_four, G]
          norm_num
          ring
        have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_four, sq]
        rw [hG_eq, hvv]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 2 - v 3)]
      linarith [hv1]
    have hmono : H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius :=
      signlessLapSpectralRadius_mono fun _ _ huv ↦ huv.elim Or.inl (Or.inr ∘ Or.inl)
    linarith

end Witnesses

end Papers.arxiv_2109_01973
