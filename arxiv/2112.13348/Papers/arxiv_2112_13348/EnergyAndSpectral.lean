/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianCheeger
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2112_13348.Models

/-!
# Spectral Lemmas, Quadratic Energy Identities, and Componentwise Lower Bounds

This module formalizes Section 3 (Lemmas 8–13) of Hsin-Lun Li,
*Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`, lines 174–254):

1. **Quadratic Lyapunov energy (Lemma 8)**: the exact profile-edge squared-norm
   dissipation identity for arbitrary update graphs $\tilde{G}(t)$, the graph-restricted clipped
   quadratic energy $Z_{\tilde{G}}(\epsilon, x)$ satisfying the sharp dissipation inequality for
   every fixed $\tilde{G}$, and the specialization to the complete graph $\tilde{G} = \top$.
2. **Spectral graph preliminaries (Lemmas 9, 10, 11, 12)**: Perron–Frobenius simplicity and strict
   positivity for generalized Laplacians of connected graphs, the Courant–Fischer variational
   formula for symmetric matrices, Cheeger's two-sided isoperimetric inequality, and kernel
   simplicity plus Rayleigh characterization for invertible-factor Laplacian Gram matrices.
3. **Componentwise $\delta$-nontrivial lower bound (Lemma 13)**:
   the quantitative $2\delta^2 (1 - \max_{i \in V(G)} \alpha_i(t))^2 / |V(G)|^8$ dissipation lower
   bound on any $\delta$-nontrivial connected component $G$ of $\tilde{G}(t) \cap \mathscr{G}(t)$,
   together with its pair-interaction matching counterpart.

## Main declarations

- **Spectral preliminaries**:
  `Papers.arxiv_2112_13348.perronFrobenius_generalizedLaplacian`,
  `Papers.arxiv_2112_13348.courantFischer_symmetric`,
  `Papers.arxiv_2112_13348.cheeger_inequality`,
  `Papers.arxiv_2112_13348.laplacian_gram_spectrum`.
- **Quadratic energy (Lemma 8)**:
  `Papers.arxiv_2112_13348.quadraticClippedEnergy`,
  `Papers.arxiv_2112_13348.graphClippedEnergy`,
  `Papers.arxiv_2112_13348.sum_profile_sq_sub_step_eq`,
  `Papers.arxiv_2112_13348.sum_profile_sq_sub_step_ge`,
  `Papers.arxiv_2112_13348.graphClippedEnergy_sub_step_ge`,
  `Papers.arxiv_2112_13348.graphClippedEnergy_antitone`,
  `Papers.arxiv_2112_13348.sum_norm_sub_trajectory_sq_le`,
  `Papers.arxiv_2112_13348.quadraticClippedEnergy_sub_step_ge_of_top`,
  `Papers.arxiv_2112_13348.quadraticClippedEnergy_antitone_of_top`,
  `Papers.arxiv_2112_13348.sum_norm_sub_trajectory_sq_le_of_top`.
- **$\delta$-nontrivial lower bounds (Lemma 13)**:
  `Papers.arxiv_2112_13348.sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn`,
  `Papers.arxiv_2112_13348.sum_norm_sub_mixedHKStep_sq_gt_of_pair`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.13348`):
- Lemma 8 (`\label{NL8}`, lines 176–181):
  `Papers.arxiv_2112_13348.quadraticClippedEnergy`,
  `Papers.arxiv_2112_13348.graphClippedEnergy`,
  `Papers.arxiv_2112_13348.sum_profile_sq_sub_step_eq`,
  `Papers.arxiv_2112_13348.graphClippedEnergy_sub_step_ge`,
  `Papers.arxiv_2112_13348.quadraticClippedEnergy_sub_step_ge_of_top`.
- Lemma 9 (`\label{L5}`, lines 183–187):
  `Papers.arxiv_2112_13348.perronFrobenius_generalizedLaplacian`.
- Lemma 10 (`\label{L6}`, lines 188–193):
  `Papers.arxiv_2112_13348.courantFischer_symmetric`.
- Lemma 11 (`\label{L7}`, lines 194–200):
  `Papers.arxiv_2112_13348.cheeger_inequality`.
- Lemma 12 (`\label{L10}`, lines 202–208):
  `Papers.arxiv_2112_13348.laplacian_gram_spectrum`.
- Lemma 13 (`\label{delta nontrivial lb}`, lines 211–254):
  `Papers.arxiv_2112_13348.sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn`.

## Formalization notes

In `main.tex` lines 176–181 (`arXiv:2112.13348`), Lemma 8 (`\label{NL8}`, cited from `[mHK]`)
states monotonicity and the lower bound for $Z(t) = \sum_{i, j \in [n]} \|x_i(t) - x_j(t)\|^2
\wedge \epsilon^2$ without restricting $\tilde{G}(t)$ to be the complete graph $K_n$; when
$\tilde{G}(t)$ is a proper subgraph of $K_n$, $Z(t)$ can strictly increase (see
`## Formalization Notes` in `Papers/arxiv_2112_13348/README.md`).
`Papers.arxiv_2112_13348.graphClippedEnergy_sub_step_ge` establishes the exact dissipation
inequality for the graph-restricted clipped energy $Z_{\tilde{G}}$ on any fixed graph $\tilde{G}$
(specializing to $Z$ when $\tilde{G} = \top$).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix ENNReal NNReal

namespace Papers.arxiv_2112_13348

/-! ### 1. Spectral Graph Preliminaries (Lemmas 9, 10, 11, 12) -/

section SpectralPreliminaries

/-- **Perron–Frobenius for generalized Laplacians**: on a connected finite simple graph, the
smallest eigenvalue of any generalized Laplacian `M` is simple (`dim = 1`) and admits a strictly
positive unit eigenvector. -/
theorem perronFrobenius_generalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGenLaplacian M) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (M - hM.isSymm.minEigenvalue • 1))) = 1 ∧
      ∃ u : V → ℝ, (∀ v : V, 0 < u v) ∧ u ⬝ᵥ u = 1 ∧ M *ᵥ u = hM.isSymm.minEigenvalue • u ∧
        ∀ w : V → ℝ, M *ᵥ w = hM.isSymm.minEigenvalue • w → ∃ a : ℝ, w = a • u :=
  ⟨hG.finrank_eigenspace_minEigenvalue hM, hG.exists_pos_unit_eigenvector_minEigenvalue hM⟩

/-- **Courant–Fischer variational characterization**: for any real symmetric matrix
`Q : Matrix (Fin n) (Fin n) ℝ` and index `k : Fin n`, the `k`-th smallest eigenvalue
`λ_k = hQh.eigenvalues₀ ⟨Fintype.card (Fin n) - 1 - k.1, _⟩` is attained as the minimum of
`x ⬝ᵥ (Q *ᵥ x)` over Euclidean unit vectors `x` orthogonal to the first `k` eigenvectors in an
orthonormal eigenbasis. -/
theorem courantFischer_symmetric {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (k : Fin n) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    let b := hQh.eigenvectorBasis
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let idx : Fin n → Fin (Fintype.card (Fin n)) :=
      fun j ↦ ⟨Fintype.card (Fin n) - 1 - j.1, by
        have := Fintype.card_fin n; have := j.2; omega⟩
    IsLeast
      {r : ℝ | ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧
        (∀ j : Fin n, j.1 < k.1 → (⇑(b (e (idx j)))) ⬝ᵥ x = 0) ∧
        r = x ⬝ᵥ (Q *ᵥ x)}
      (hQh.eigenvalues₀ (idx k)) := by
  intro hQh b e idx
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  let vk : Fin n → ℝ := ⇑(b (e (idx k)))
  have hvk_unit : vk ⬝ᵥ vk = 1 := by
    have h : ‖b (e (idx k))‖ ^ 2 = 1 := by rw [b.orthonormal.1 (e (idx k)), one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h
    simpa [vk, dotProduct, sq] using h
  have hvk_eig : Q *ᵥ vk = hQh.eigenvalues₀ (idx k) • vk := by
    have heig : hQh.eigenvalues (e (idx k)) = hQh.eigenvalues₀ (idx k) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    simpa [vk, heig] using hQh.mulVec_eigenvectorBasis (e (idx k))
  refine ⟨⟨vk, hvk_unit, fun j hj ↦ ?_, ?_⟩, ?_⟩
  · have hne : e (idx j) ≠ e (idx k) := by
      intro h
      have := congrArg Fin.val (e.injective h)
      dsimp [idx] at this; omega
    have horth := b.orthonormal.2 hne
    dsimp only at horth
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    exact horth
  · rw [hvk_eig, dotProduct_smul, smul_eq_mul, hvk_unit, mul_one]
  · rintro r ⟨x, hx_unit, hx_orth, rfl⟩
    let xe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hcoeff : ∀ j : Fin n, j.1 < k.1 → b.repr xe (e (idx j)) = 0 := by
      intro j hj
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
      exact hx_orth j hj
    have hsum1 : ∑ i : Fin n, (b.repr xe i) ^ 2 = 1 := by
      calc ∑ i : Fin n, (b.repr xe i) ^ 2 = ‖b.repr xe‖ ^ 2 :=
              (EuclideanSpace.real_norm_sq_eq (b.repr xe)).symm
        _ = ‖xe‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ = ∑ i : Fin n, x i ^ 2 := EuclideanSpace.real_norm_sq_eq xe
        _ = x ⬝ᵥ x := by simp [dotProduct, sq]
        _ = 1 := hx_unit
    have hrepr_Q : ∀ i : Fin n, b.repr (WithLp.toLp 2 (Q *ᵥ x)) i =
        hQh.eigenvalues i * b.repr xe i := by
      intro i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, xe]
      rw [dotProduct_comm, ← hQ.dotProduct_mulVec_comm, hQh.mulVec_eigenvectorBasis,
        dotProduct_smul, smul_eq_mul]
    have hquad : x ⬝ᵥ (Q *ᵥ x) = ∑ i : Fin n, hQh.eigenvalues i * (b.repr xe i) ^ 2 := by
      calc x ⬝ᵥ (Q *ᵥ x) = ⟪xe, WithLp.toLp 2 (Q *ᵥ x)⟫ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        _ = ⟪b.repr xe, b.repr (WithLp.toLp 2 (Q *ᵥ x))⟫ := (b.repr.inner_map_map _ _).symm
        _ = ∑ i : Fin n, hQh.eigenvalues i * (b.repr xe i) ^ 2 := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
              simp only [dotProduct, hrepr_Q]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc hQh.eigenvalues₀ (idx k)
        = hQh.eigenvalues₀ (idx k) * ∑ i : Fin n, (b.repr xe i) ^ 2 := by rw [hsum1, mul_one]
      _ = ∑ i : Fin n, hQh.eigenvalues₀ (idx k) * (b.repr xe i) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, hQh.eigenvalues i * (b.repr xe i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hlt : idx k < e.symm i
          · have hsi_lt : (e.symm i).1 < Fintype.card (Fin n) := (e.symm i).2
            have hk_lt : k.1 < Fintype.card (Fin n) := by have := k.2; omega
            have hlt_val : Fintype.card (Fin n) - 1 - k.1 < (e.symm i).1 := hlt
            let j : Fin n := ⟨Fintype.card (Fin n) - 1 - (e.symm i).1, by omega⟩
            have hj_lt : j.1 < k.1 := by dsimp [j]; omega
            have hidx_j : idx j = e.symm i := by ext; dsimp [idx, j]; omega
            have hij : e (idx j) = i := by rw [hidx_j, e.apply_symm_apply]
            have h0 : b.repr xe i = 0 := hij ▸ hcoeff j hj_lt
            simp [h0]
          · have hle_idx : e.symm i ≤ idx k := Nat.le_of_not_lt hlt
            have heig_le : hQh.eigenvalues₀ (idx k) ≤ hQh.eigenvalues i := by
              simpa [Matrix.IsHermitian.eigenvalues, e] using hQh.eigenvalues₀_antitone hle_idx
            exact mul_le_mul_of_nonneg_right heig_le (sq_nonneg _)
      _ = x ⬝ᵥ (Q *ᵥ x) := hquad.symm

/-- **Combinatorial Cheeger inequality**: for every finite simple graph `G`,
`i(G)^2 / (2 * Δ(G)) ≤ a(G) ≤ 2 * i(G)`. -/
theorem cheeger_inequality {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity ∧
      G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric :=
  ⟨G.edgeIsoperimetric_sq_div_two_mul_maxDegree_le_algebraicConnectivity,
    G.algebraicConnectivity_le_two_mul_isoperimetric⟩

/-- **Invertible-factor Laplacian Gram spectrum**: if `G` is a connected finite simple graph on
`2 ≤ Fintype.card V` vertices and `W * Q = G.lapMatrix ℝ` with `W` invertible, then `0` is a
simple eigenvalue of `Qᵀ * Q` (`dim ker(Qᵀ * Q) = 1`) with eigenvector `1`, and `λ₂(Qᵀ * Q)` is
the minimum of `u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)` over unit vectors `u` orthogonal to `1`. -/
theorem laplacian_gram_spectrum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {Q W : Matrix V V ℝ} (hW : IsUnit W)
    (hWQ : W * Q = G.lapMatrix ℝ) (hcard : 2 ≤ Fintype.card V) :
    (Qᵀ * Q) *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Qᵀ * Q))) = 1 ∧
      IsLeast {r : ℝ | ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u)}
        (Matrix.secondSmallestEigenvalue
          (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self Q)) hcard) :=
  ⟨G.transpose_mul_self_mulVec_const_of_mul_eq_lapMatrix hW hWQ 1,
    hG.finrank_ker_transpose_mul_self_of_mul_eq_lapMatrix hW hWQ,
    hG.isLeast_secondSmallestEigenvalue_transpose_mul_self hW hWQ hcard⟩

end SpectralPreliminaries

/-! ### 2. Quadratic Energy Identities and Clipped Energy (Lemma 8) -/

section QuadraticEnergy

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]

/-- The **clipped quadratic energy**
$Z(\epsilon, x) = \sum_{i, j \in V} \min(\|x_i - x_j\|^2, \epsilon^2)$. -/
noncomputable def quadraticClippedEnergy (ε : ℝ) (x : V → E) : ℝ :=
  ∑ i : V, ∑ j : V, min (‖x i - x j‖ ^ 2) (ε ^ 2)

theorem quadraticClippedEnergy_def (ε : ℝ) (x : V → E) :
    quadraticClippedEnergy ε x = ∑ i : V, ∑ j : V, min (‖x i - x j‖ ^ 2) (ε ^ 2) := rfl

theorem quadraticClippedEnergy_nonneg (ε : ℝ) (x : V → E) :
    0 ≤ quadraticClippedEnergy ε x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (sq_nonneg _)

/-- Universal upper bound $Z(\epsilon, x) \le |V|^2 \epsilon^2$. -/
theorem quadraticClippedEnergy_le_card_sq_mul_sq (ε : ℝ) (x : V → E) :
    quadraticClippedEnergy ε x ≤ (Fintype.card V : ℝ) ^ 2 * ε ^ 2 := by
  calc quadraticClippedEnergy ε x
      ≤ ∑ _i : V, ∑ _j : V, ε ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = (Fintype.card V : ℝ) ^ 2 * ε ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The **graph-restricted clipped quadratic energy**
$Z_G(\epsilon, x) = \sum_{i, j \in V} \mathbf{1}_{G.\mathrm{Adj}\ i\ j}
\min(\|x_i - x_j\|^2, \epsilon^2)$. -/
noncomputable def graphClippedEnergy (ε : ℝ) (G : SimpleGraph V) (x : V → E) : ℝ := by
  classical exact ∑ i : V, ∑ j : V, if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else 0

theorem graphClippedEnergy_def (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → E) :
    graphClippedEnergy ε G x =
      ∑ i : V, ∑ j : V, if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else 0 := by
  classical
  unfold graphClippedEnergy
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

theorem graphClippedEnergy_nonneg (ε : ℝ) (G : SimpleGraph V) (x : V → E) :
    0 ≤ graphClippedEnergy ε G x := by
  classical
  rw [graphClippedEnergy_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl

/-- Universal upper bound $Z_G(\epsilon, x) \le |V|^2 \epsilon^2$ for every graph `G`. -/
theorem graphClippedEnergy_le_card_sq_mul_sq (ε : ℝ) (G : SimpleGraph V) (x : V → E) :
    graphClippedEnergy ε G x ≤ (Fintype.card V : ℝ) ^ 2 * ε ^ 2 := by
  classical
  rw [graphClippedEnergy_def]
  calc (∑ i : V, ∑ j : V, if G.Adj i j then min (‖x i - x j‖ ^ 2) (ε ^ 2) else 0)
      ≤ ∑ _i : V, ∑ _j : V, ε ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
          split_ifs
          · exact min_le_right _ _
          · exact sq_nonneg _
    _ = (Fintype.card V : ℝ) ^ 2 * ε ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- On the complete graph `⊤`, `graphClippedEnergy` coincides with `quadraticClippedEnergy`. -/
@[simp] theorem graphClippedEnergy_top (ε : ℝ) (x : V → E) :
    graphClippedEnergy ε ⊤ x = quadraticClippedEnergy ε x := by
  classical
  rw [graphClippedEnergy_def, quadraticClippedEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [min_eq_left (sq_nonneg ε)]
  · simp [hij]

end QuadraticEnergy

section InnerProductEnergy

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact profile-edge squared-norm dissipation identity**: for any update graph `G_tilde` and
stubbornness `α : V → ℝ`, letting `Δ i = x i - x' i`,
$$\sum_{i, j} \mathbf{1}_{j \in \mathscr{N}_i}(\|x_i - x_j\|^2 - \|x_i^+ - x_j^+\|^2)
  = 4 \sum_{i : \alpha_i \ne 1} \frac{|\mathscr{N}_i|}{1 - \alpha_i} \|x_i - x_i^+\|^2
    - \sum_{i, j} \mathbf{1}_{j \in \mathscr{N}_i} \|(x_i - x_i^+) - (x_j - x_j^+)\|^2.$$ -/
theorem sum_profile_sq_sub_step_eq (ε : ℝ) (G_tilde : SimpleGraph V) (α : V → ℝ) (x : V → E) :
    let x' := mixedHKStep ε G_tilde α x
    (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
      (‖x i - x j‖ ^ 2 - ‖x' i - x' j‖ ^ 2)) =
      4 * (∑ i : V,
        (if α i = 1 then 0 else
          ((closedProfileNeighbors ε G_tilde x i).card : ℝ) / (1 - α i)) * ‖x i - x' i‖ ^ 2) -
      ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
        ‖(x i - x' i) - (x j - x' j)‖ ^ 2 := by
  intro x'
  let Δ : V → E := fun i ↦ x i - x' i
  have hpoint : ∀ i j : V, ‖x i - x j‖ ^ 2 - ‖x' i - x' j‖ ^ 2 =
      2 * ⟪Δ i - Δ j, x i - x j⟫ - ‖Δ i - Δ j‖ ^ 2 := fun i j ↦ by
    have hsplit : x' i - x' j = (x i - x j) - (Δ i - Δ j) := by dsimp [Δ]; abel
    conv_lhs => rhs; rw [hsplit, norm_sub_sq_real, real_inner_comm (Δ i - Δ j)]
    ring
  have hswap_sum : ∀ f : V → V → ℝ,
      (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, f i j) =
        ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, f j i := by
    intro f
    classical
    have hrewrite : ∀ g : V → V → ℝ,
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, g i j) =
          ∑ i : V, ∑ j : V, if j ∈ closedProfileNeighbors ε G_tilde x i then g i j else 0 := by
      intro g
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext j; simp
    rw [hrewrite f, hrewrite (fun i j ↦ f j i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : i ∈ closedProfileNeighbors ε G_tilde x j
    · have hmem' : j ∈ closedProfileNeighbors ε G_tilde x i := closedProfileNeighbors_symm.mp hmem
      simp [hmem, hmem']
    · have hmem' : j ∉ closedProfileNeighbors ε G_tilde x i :=
        fun h ↦ hmem (closedProfileNeighbors_symm.mp h)
      simp [hmem, hmem']
  have hcross1 :
      (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i - Δ j, x i - x j⟫) =
        2 * ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i, x i - x j⟫ := by
    have hlin :
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i - Δ j, x i - x j⟫) =
          (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i, x i - x j⟫) -
            ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ j, x i - x j⟫ := by
      simp_rw [inner_sub_left, Finset.sum_sub_distrib]
    rw [hlin, hswap_sum (fun i j ↦ ⟪Δ j, x i - x j⟫)]
    have hneg :
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i, x j - x i⟫) =
          -∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i, x i - x j⟫ := by
      have hterm : ∀ i j : V, ⟪Δ i, x j - x i⟫ = -⟪Δ i, x i - x j⟫ := fun i j ↦ by
        rw [← inner_neg_right, neg_sub]
      simp_rw [hterm, Finset.sum_neg_distrib]
    rw [hneg]; ring
  have htotal :
      (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
        (‖x i - x j‖ ^ 2 - ‖x' i - x' j‖ ^ 2)) =
        4 * (∑ i : V, ⟪Δ i, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, (x i - x j)⟫) -
          ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ‖Δ i - Δ j‖ ^ 2 := by
    have h1 :
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
          (‖x i - x j‖ ^ 2 - ‖x' i - x' j‖ ^ 2)) =
          2 * (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i - Δ j, x i - x j⟫) -
            ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ‖Δ i - Δ j‖ ^ 2 := by
      simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hinner :
        (∑ i : V, ⟪Δ i, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, (x i - x j)⟫) =
          ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ⟪Δ i, x i - x j⟫ :=
      Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    rw [h1, hcross1, hinner]
    ring
  rw [htotal]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : α i = 1
  · have hΔ0 : Δ i = 0 := by
      dsimp [Δ]; change x i - mixedHKStep ε G_tilde α x i = 0
      rw [mixedHKStep_of_stubborn ε G_tilde x h1, sub_self]
    simp [h1, hΔ0]
  · have hne : 1 - α i ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hcard_ne : ((closedProfileNeighbors ε G_tilde x i).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_closedProfileNeighbors_pos ε G_tilde x i)).ne'
    have hΔi : Δ i = ((1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ)) •
        ∑ j ∈ closedProfileNeighbors ε G_tilde x i, (x i - x j) :=
      sub_mixedHKStep_apply_eq_avg ε G_tilde α x i
    have hsum_eq :
        (∑ j ∈ closedProfileNeighbors ε G_tilde x i, (x i - x j)) =
          (((closedProfileNeighbors ε G_tilde x i).card : ℝ) / (1 - α i)) • Δ i := by
      rw [hΔi, smul_smul]
      have hprod :
          (((closedProfileNeighbors ε G_tilde x i).card : ℝ) / (1 - α i)) *
            ((1 - α i) / ((closedProfileNeighbors ε G_tilde x i).card : ℝ)) = 1 := by
        field_simp [hne, hcard_ne]
      rw [hprod, one_smul]
    rw [hsum_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    simp [h1, Δ, x']

/-- **Lower-bound form of the profile-edge energy dissipation identity** for `α i ∈ [0, 1]`:
$$\sum_{i, j} \mathbf{1}_{j \in \mathscr{N}_i}(\|x_i - x_j\|^2 - \|x_i^+ - x_j^+\|^2)
  \ge 4 \sum_{i \in V} \left(1 + |\mathscr{N}_i| \frac{\alpha_i}{1 - \alpha_i}
    \mathbf{1}_{\{\alpha_i < 1\}}\right) \|x_i - x_i^+\|^2.$$ -/
theorem sum_profile_sq_sub_step_ge (ε : ℝ) (G_tilde : SimpleGraph V) {α : V → ℝ}
    (hα : ∀ i : V, α i ∈ Set.Icc 0 1) (x : V → E) :
    let x' := mixedHKStep ε G_tilde α x
    4 * ∑ i : V,
      (1 + if α i < 1 then
        ((closedProfileNeighbors ε G_tilde x i).card : ℝ) * (α i / (1 - α i)) else 0) *
      ‖x i - x' i‖ ^ 2 ≤
      ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
        (‖x i - x j‖ ^ 2 - ‖x' i - x' j‖ ^ 2) := by
  intro x'
  classical
  let Δ : V → E := fun i ↦ x i - x' i
  have hquad_bound :
      (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ‖Δ i - Δ j‖ ^ 2) ≤
        4 * ∑ i : V, (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 := by
    have hpoint_le : ∀ i j : V, ‖Δ i - Δ j‖ ^ 2 ≤
        if j = i then 0 else 2 * (‖Δ i‖ ^ 2 + ‖Δ j‖ ^ 2) := by
      intro i j
      split_ifs with hij
      · subst hij; simp
      · have h1 : ‖Δ i - Δ j‖ ≤ ‖Δ i‖ + ‖Δ j‖ := norm_sub_le _ _
        have h2 : (‖Δ i‖ + ‖Δ j‖) ^ 2 ≤ 2 * (‖Δ i‖ ^ 2 + ‖Δ j‖ ^ 2) := by
          nlinarith [sq_nonneg (‖Δ i‖ - ‖Δ j‖)]
        nlinarith [norm_nonneg (Δ i - Δ j)]
    have hswap_sum : ∀ f : V → V → ℝ,
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, f i j) =
          ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, f j i := by
      intro f
      have hrewrite : ∀ g : V → V → ℝ,
          (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, g i j) =
            ∑ i : V, ∑ j : V, if j ∈ closedProfileNeighbors ε G_tilde x i then g i j else 0 := by
        intro g
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      rw [hrewrite f, hrewrite (fun i j ↦ f j i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hmem : i ∈ closedProfileNeighbors ε G_tilde x j
      · have hmem' : j ∈ closedProfileNeighbors ε G_tilde x i := closedProfileNeighbors_symm.mp hmem
        simp [hmem, hmem']
      · have hmem' : j ∉ closedProfileNeighbors ε G_tilde x i :=
          fun h ↦ hmem (closedProfileNeighbors_symm.mp h)
        simp [hmem, hmem']
    have hrow : ∀ i : V,
        (∑ j ∈ closedProfileNeighbors ε G_tilde x i,
          if j = i then (0 : ℝ) else 2 * (‖Δ i‖ ^ 2 + ‖Δ j‖ ^ 2)) =
          2 * (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 +
            2 * ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
              if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2 := by
      intro i
      have hself : i ∈ closedProfileNeighbors ε G_tilde x i :=
        self_mem_closedProfileNeighbors ε G_tilde x i
      rw [← Finset.add_sum_erase _ _ hself]
      have hconst :
          (∑ j ∈ (closedProfileNeighbors ε G_tilde x i).erase i,
            if j = i then (0 : ℝ) else 2 * (‖Δ i‖ ^ 2 + ‖Δ j‖ ^ 2)) =
            ∑ j ∈ (closedProfileNeighbors ε G_tilde x i).erase i,
              (2 * ‖Δ i‖ ^ 2 + 2 * ‖Δ j‖ ^ 2) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]; ring
      have herase_zero :
          (∑ j ∈ (closedProfileNeighbors ε G_tilde x i).erase i,
            if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2) =
            ∑ j ∈ (closedProfileNeighbors ε G_tilde x i).erase i, ‖Δ j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hconst, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem hself, nsmul_eq_mul,
        Nat.cast_sub (card_closedProfileNeighbors_pos ε G_tilde x i), Nat.cast_one,
        ← Finset.add_sum_erase _ _ hself, herase_zero, ← Finset.mul_sum]
      simp; ring
    have hdiag_sym :
        (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
          if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2) =
          ∑ i : V, (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 := by
      rw [hswap_sum (fun i j ↦ if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hself : i ∈ closedProfileNeighbors ε G_tilde x i :=
        self_mem_closedProfileNeighbors ε G_tilde x i
      rw [← Finset.add_sum_erase _ _ hself]
      have herase :
          (∑ j ∈ (closedProfileNeighbors ε G_tilde x i).erase i,
            if i = j then (0 : ℝ) else ‖Δ i‖ ^ 2) =
            ∑ _j ∈ (closedProfileNeighbors ε G_tilde x i).erase i, ‖Δ i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ by
          simp [Ne.symm (Finset.ne_of_mem_erase hj)]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem hself, nsmul_eq_mul,
        Nat.cast_sub (card_closedProfileNeighbors_pos ε G_tilde x i), Nat.cast_one]
      simp
    calc (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i, ‖Δ i - Δ j‖ ^ 2)
        ≤ ∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
            if j = i then (0 : ℝ) else 2 * (‖Δ i‖ ^ 2 + ‖Δ j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint_le i j
      _ = ∑ i : V, (2 * (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 +
            2 * ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
              if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = 2 * (∑ i : V, (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2) +
            2 * (∑ i : V, ∑ j ∈ closedProfileNeighbors ε G_tilde x i,
              if j = i then (0 : ℝ) else ‖Δ j‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
      _ = 4 * ∑ i : V, (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 := by
          rw [hdiag_sym]; ring
  rw [sum_profile_sq_sub_step_eq]
  have hmain :
      4 * ∑ i : V,
        (1 + if α i < 1 then
          ((closedProfileNeighbors ε G_tilde x i).card : ℝ) * (α i / (1 - α i)) else 0) *
        ‖Δ i‖ ^ 2 ≤
        4 * (∑ i : V,
          (if α i = 1 then 0 else
            ((closedProfileNeighbors ε G_tilde x i).card : ℝ) / (1 - α i)) * ‖Δ i‖ ^ 2) -
          4 * ∑ i : V, (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) * ‖Δ i‖ ^ 2 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    by_cases h1 : α i = 1
    · have hΔ0 : Δ i = 0 := by
        dsimp [Δ]; change x i - mixedHKStep ε G_tilde α x i = 0
        rw [mixedHKStep_of_stubborn ε G_tilde x h1, sub_self]
      simp [h1, hΔ0]
    · have hlt1 : α i < 1 := lt_of_le_of_ne (hα i).2 h1
      have h1sub : 0 < 1 - α i := sub_pos.mpr hlt1
      simp only [h1, hlt1, ↓reduceIte]
      have hcoeff_eq :
          1 + ((closedProfileNeighbors ε G_tilde x i).card : ℝ) * (α i / (1 - α i)) =
            ((closedProfileNeighbors ε G_tilde x i).card : ℝ) / (1 - α i) -
              (((closedProfileNeighbors ε G_tilde x i).card : ℝ) - 1) := by
        field_simp [h1sub.ne']; ring
      rw [hcoeff_eq]; ring_nf; exact le_rfl
  exact hmain.trans (sub_le_sub_left hquad_bound _)

/-- **Graph-restricted clipped quadratic energy dissipation** on any fixed update graph `G_tilde`
(`0 ≤ ε`, `α i ∈ [0, 1]`):
$$Z_{\tilde{G}}(\epsilon, x) - Z_{\tilde{G}}(\epsilon, x^+) \ge 4 \sum_{i \in V}
  \left(1 + |\mathscr{N}_i|\frac{\alpha_i}{1 - \alpha_i}\mathbf{1}_{\{\alpha_i < 1\}}\right)
  \|x_i - x_i^+\|^2.$$ -/
theorem graphClippedEnergy_sub_step_ge {ε : ℝ} (hε : 0 ≤ ε) (G_tilde : SimpleGraph V) {α : V → ℝ}
    (hα : ∀ i : V, α i ∈ Set.Icc 0 1) (x : V → E) :
    let x' := mixedHKStep ε G_tilde α x
    4 * ∑ i : V,
      (1 + if α i < 1 then
        ((closedProfileNeighbors ε G_tilde x i).card : ℝ) * (α i / (1 - α i)) else 0) *
      ‖x i - x' i‖ ^ 2 ≤
      graphClippedEnergy ε G_tilde x - graphClippedEnergy ε G_tilde x' := by
  intro x'
  classical
  refine (sum_profile_sq_sub_step_ge ε G_tilde hα x).trans ?_
  rw [graphClippedEnergy_def, graphClippedEnergy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ hj ↦ ?_)
  · rcases mem_closedProfileNeighbors.mp hj with rfl | hadj
    · simp
    · obtain ⟨hG, hle⟩ := profileGraph_adj.mp hadj
      have hsq : ‖x i - x j‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (x i - x j)]
      simp only [hG, ↓reduceIte, min_eq_left hsq]
      exact sub_le_sub_left (min_le_left (‖x' i - x' j‖ ^ 2) (ε ^ 2)) _
  · by_cases hG : G_tilde.Adj i j
    · have hgt : ε < ‖x i - x j‖ := by
        by_contra hle; push Not at hle
        exact hj (mem_closedProfileNeighbors.mpr (Or.inr (profileGraph_adj.mpr ⟨hG, hle⟩)))
      have hsq : ε ^ 2 ≤ ‖x i - x j‖ ^ 2 := by nlinarith
      simp only [hG, ↓reduceIte, min_eq_right hsq]
      exact sub_nonneg.mpr (min_le_right (‖x' i - x' j‖ ^ 2) (ε ^ 2))
    · simp [hG]

/-- **Monotonicity of `graphClippedEnergy`** along any fixed update graph `G_tilde` (`0 ≤ ε`,
`α t i ∈ [0, 1]`). -/
theorem graphClippedEnergy_antitone {ε : ℝ} (hε : 0 ≤ ε) (G_tilde : SimpleGraph V)
    {α : ℕ → V → ℝ} (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E) :
    Antitone fun t : ℕ ↦
      graphClippedEnergy ε G_tilde (mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀ t) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hstep := graphClippedEnergy_sub_step_ge hε G_tilde (hα t)
    (mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀ t)
  dsimp only at hstep
  rw [← mixedHKTrajectory_succ ε (fun _ ↦ G_tilde) α x₀ t] at hstep
  have hnn : (0 : ℝ) ≤ 4 * ∑ i : V,
      (1 + if α t i < 1 then
        ((closedProfileNeighbors ε G_tilde
          (mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀ t) i).card : ℝ) *
          (α t i / (1 - α t i)) else 0) *
      ‖mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀ t i -
        mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀ (t + 1) i‖ ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs with hlt1
    · have h1sub : 0 < 1 - α t i := sub_pos.mpr hlt1
      have hα_nn : 0 ≤ α t i := (hα t i).1
      positivity
    · norm_num
  linarith

/-- **Telescoping finite-energy bound for any fixed update graph `G_tilde`**: for every `N : ℕ`,
`4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * ε ^ 2`.
-/
theorem sum_norm_sub_trajectory_sq_le {ε : ℝ} (hε : 0 ≤ ε) (G_tilde : SimpleGraph V)
    {α : ℕ → V → ℝ} (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E) (N : ℕ) :
    let x := mixedHKTrajectory ε (fun _ ↦ G_tilde) α x₀
    4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * ε ^ 2 := by
  intro x
  have hstep : ∀ t : ℕ,
      4 * ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤
        graphClippedEnergy ε G_tilde (x t) - graphClippedEnergy ε G_tilde (x (t + 1)) := by
    intro t
    have h0 := graphClippedEnergy_sub_step_ge hε G_tilde (hα t) (x t)
    dsimp only at h0
    rw [← mixedHKTrajectory_succ ε (fun _ ↦ G_tilde) α x₀ t] at h0
    refine le_trans ?_ h0
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    split_ifs with hlt1
    · have h1sub : 0 < 1 - α t i := sub_pos.mpr hlt1
      have hα_nn : 0 ≤ α t i := (hα t i).1
      have hterm_nn : (0 : ℝ) ≤
          ((closedProfileNeighbors ε G_tilde (x t) i).card : ℝ) * (α t i / (1 - α t i)) := by
        positivity
      linarith
    · norm_num
  calc 4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2
      = ∑ t ∈ Finset.range N, 4 * ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ Finset.range N,
          (graphClippedEnergy ε G_tilde (x t) - graphClippedEnergy ε G_tilde (x (t + 1))) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = graphClippedEnergy ε G_tilde (x 0) - graphClippedEnergy ε G_tilde (x N) :=
        Finset.sum_range_sub' (fun t ↦ graphClippedEnergy ε G_tilde (x t)) N
    _ ≤ graphClippedEnergy ε G_tilde (x 0) :=
        sub_le_self _ (graphClippedEnergy_nonneg ε G_tilde (x N))
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ε ^ 2 :=
        graphClippedEnergy_le_card_sq_mul_sq ε G_tilde (x 0)

/-- **Clipped quadratic energy dissipation on the complete update graph `⊤`**: when `0 ≤ ε` and
`α i ∈ [0, 1]`, the clipped quadratic energy `Z(ε, x)` satisfies
$$Z(\epsilon, x) - Z(\epsilon, x^+) \ge 4 \sum_{i \in V}
  \left(1 + |\mathscr{N}_i|\frac{\alpha_i}{1 - \alpha_i}\mathbf{1}_{\{\alpha_i < 1\}}\right)
  \|x_i - x_i^+\|^2.$$ -/
theorem quadraticClippedEnergy_sub_step_ge_of_top {ε : ℝ} (hε : 0 ≤ ε) {α : V → ℝ}
    (hα : ∀ i : V, α i ∈ Set.Icc 0 1) (x : V → E) :
    let x' := mixedHKStep ε ⊤ α x
    4 * ∑ i : V,
      (1 + if α i < 1 then
        ((closedProfileNeighbors ε ⊤ x i).card : ℝ) * (α i / (1 - α i)) else 0) *
      ‖x i - x' i‖ ^ 2 ≤
      quadraticClippedEnergy ε x - quadraticClippedEnergy ε x' := by
  simpa only [graphClippedEnergy_top] using graphClippedEnergy_sub_step_ge hε ⊤ hα x

/-- **Monotonicity of `quadraticClippedEnergy` when `G_tilde = ⊤`** (`0 ≤ ε`, `α i ∈ [0, 1]`). -/
theorem quadraticClippedEnergy_antitone_of_top {ε : ℝ} (hε : 0 ≤ ε)
    {α : ℕ → V → ℝ} (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E) :
    Antitone fun t : ℕ ↦ quadraticClippedEnergy ε (mixedHKTrajectory ε (fun _ ↦ ⊤) α x₀ t) := by
  simpa only [graphClippedEnergy_top] using graphClippedEnergy_antitone hε ⊤ hα x₀

/-- **Telescoping finite-energy bound for `G_tilde = ⊤`**: for every `N : ℕ`,
`4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * ε ^ 2`.
-/
theorem sum_norm_sub_trajectory_sq_le_of_top {ε : ℝ} (hε : 0 ≤ ε)
    {α : ℕ → V → ℝ} (hα : ∀ t : ℕ, ∀ i : V, α t i ∈ Set.Icc 0 1) (x₀ : V → E) (N : ℕ) :
    let x := mixedHKTrajectory ε (fun _ ↦ ⊤) α x₀
    4 * ∑ t ∈ Finset.range N, ∑ i : V, ‖x t i - x (t + 1) i‖ ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * ε ^ 2 :=
  sum_norm_sub_trajectory_sq_le hε ⊤ hα x₀ N

end InnerProductEnergy

/-! ### 3. Componentwise $\delta$-Nontrivial Dissipation Lower Bound (Lemma 13) -/

section ComponentLowerBound

private lemma connected_induce_connectedComponent_supp {V : Type*} (H : SimpleGraph V)
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected where
  preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
    have hlift : ∀ {a b : V} (p : H.Walk a b) (ha : H.connectedComponentMk a = C),
        (H.induce C.supp).Reachable ⟨a, ha⟩
          ⟨b, ha ▸ (SimpleGraph.ConnectedComponent.sound p.reachable).symm⟩ := by
      intro a b p
      induction p with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj q ih =>
        intro hx
        have hy : H.connectedComponentMk y = C :=
          hx ▸ (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
        have hadj_ind : (H.induce C.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
        exact hadj_ind.reachable.trans (ih hy)
    exact hlift w hu
  nonempty := C.nonempty_supp.to_subtype

private lemma closedProfileNeighbors_component_bij {V E : Type*} [Fintype V]
    [SeminormedAddCommGroup E] (ε : ℝ) (G_tilde : SimpleGraph V) (x : V → E)
    (C : (profileGraph ε G_tilde x).ConnectedComponent) [DecidablePred (· ∈ C.supp)]
    (i : C.supp) :
    (closedProfileNeighbors ε G_tilde x i.1).card =
      (closedProfileNeighbors ε ((profileGraph ε G_tilde x).induce C.supp)
        (fun v : C.supp ↦ x v.1) i).card ∧
      ∀ f : V → E,
        (∑ j ∈ closedProfileNeighbors ε G_tilde x i.1, f j) =
          ∑ j ∈ closedProfileNeighbors ε ((profileGraph ε G_tilde x).induce C.supp)
            (fun v : C.supp ↦ x v.1) i, f j.1 := by
  classical
  let P := profileGraph ε G_tilde x
  let G_C := P.induce C.supp
  let x_C : C.supp → E := fun v ↦ x v.1
  have hmem_supp : ∀ j ∈ closedProfileNeighbors ε G_tilde x i.1, j ∈ C.supp := by
    intro j hj
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hi : P.connectedComponentMk i.1 = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C i.1).mp i.2
    rcases mem_closedProfileNeighbors.mp hj with rfl | hadj
    · exact hi
    · exact hi ▸ (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm
  have hiff : ∀ j : C.supp, j ∈ closedProfileNeighbors ε G_C x_C i ↔
      j.1 ∈ closedProfileNeighbors ε G_tilde x i.1 := by
    intro j
    simp only [mem_closedProfileNeighbors, profileGraph_adj, G_C, P, x_C, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype, Subtype.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨⟨hG, hle⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hG, hle⟩
    · rintro (h | ⟨hG, hle⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨hG, hle⟩, hle⟩
  have hbij :
      (closedProfileNeighbors ε G_C x_C i).image Subtype.val =
        closedProfileNeighbors ε G_tilde x i.1 := by
    ext j
    simp only [Finset.mem_image, hiff]
    exact ⟨fun ⟨v, hv, hval⟩ ↦ hval ▸ hv, fun hj ↦ ⟨⟨j, hmem_supp j hj⟩, hj, rfl⟩⟩
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
  · rw [← hbij, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]

/-- **Componentwise $\delta$-nontrivial step dissipation lower bound**: if a connected component
`C` of the profile graph `profileGraph ε G_tilde x` is `δ`-nontrivial (`0 ≤ δ`,
`¬ IsDeltaTrivialOn δ C.supp x`) and every agent `i ∈ C.supp` satisfies `α i < 1`
(with `α i ∈ [0, 1]`), then
$$\sum_{i \in C.\mathrm{supp}} \|x_i - x_i^+\|^2 >
  2 \delta^2 (1 - \max_{i \in C.\mathrm{supp}} \alpha_i)^2 / |C.\mathrm{supp}|^8.$$ -/
theorem sum_norm_sub_mixedHKStep_sq_gt_of_not_isDeltaTrivialOn {V : Type*} [Fintype V] {d : ℕ}
    {ε δ : ℝ} (hδ : 0 ≤ δ) (G_tilde : SimpleGraph V) {α : V → ℝ}
    (hα_mem : ∀ i : V, α i ∈ Set.Icc 0 1) (x : V → EuclideanSpace ℝ (Fin d))
    (C : (profileGraph ε G_tilde x).ConnectedComponent) [DecidablePred (· ∈ C.supp)]
    (hnontriv : ¬ IsDeltaTrivialOn δ C.supp x) (hα_lt : ∀ i ∈ C.supp, α i < 1) :
    let α_max := (Finset.univ.filter (· ∈ C.supp)).sup'
      (by
        obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩) α
    2 * δ ^ 2 * (1 - α_max) ^ 2 / ((Fintype.card C.supp : ℝ) ^ 8) <
      ∑ i : C.supp, ‖x i.1 - mixedHKStep ε G_tilde α x i.1‖ ^ 2 := by
  intro α_max
  classical
  let P := profileGraph ε G_tilde x
  let G_C : SimpleGraph C.supp := P.induce C.supp
  let x_C : C.supp → EuclideanSpace ℝ (Fin d) := fun v ↦ x v.1
  let α_C : C.supp → ℝ := fun v ↦ α v.1
  have hGC_conn : G_C.Connected := connected_induce_connectedComponent_supp P C
  -- 1. Extract two vertices in `C.supp` at distance `> δ` and deduce `2 ≤ Fintype.card C.supp`.
  have hex_pair : ∃ u₀ v₀ : C.supp, δ < ‖x_C u₀ - x_C v₀‖ := by
    rw [isDeltaTrivialOn_def] at hnontriv
    push Not at hnontriv
    obtain ⟨u, hu, v, hv, hgt⟩ := hnontriv
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hgt⟩
  obtain ⟨u₀, v₀, hgt₀⟩ := hex_pair
  have huv₀_ne : u₀ ≠ v₀ := by
    rintro rfl; simp at hgt₀; linarith
  have hcard2 : 2 ≤ Fintype.card C.supp :=
    Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀_ne⟩
  have hcard_pos : (0 : ℝ) < Fintype.card C.supp := Nat.cast_pos.mpr (by omega)
  -- 2. Center each coordinate via `Matrix.consensusProjMatrix` and establish
  --    `δ^2 / 2 < ∑ ‖u^(k)‖^2`.
  let proj_k : Fin d → C.supp → ℝ := fun k ↦
    Matrix.consensusProjMatrix C.supp *ᵥ fun v : C.supp ↦ (x_C v).ofLp k
  have hproj_sum0 : ∀ k : Fin d, ∑ v : C.supp, proj_k k v = 0 := fun k ↦ by
    simp only [proj_k, Matrix.consensusProjMatrix_mulVec_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card C.supp : ℝ) ≠ 0 := hcard_pos.ne'
    rw [mul_div_cancel₀ _ hne, sub_self]
  have hproj_diff : ∀ (k : Fin d) (u v : C.supp),
      (x_C u).ofLp k - (x_C v).ofLp k = proj_k k u - proj_k k v := fun k u v ↦ by
    simp only [proj_k, Matrix.consensusProjMatrix_mulVec_apply]; ring
  have hproj_energy : δ ^ 2 / 2 < ∑ k : Fin d, proj_k k ⬝ᵥ proj_k k := by
    have hsq_gt : δ ^ 2 < ‖x_C u₀ - x_C v₀‖ ^ 2 := by nlinarith
    have hnorm_expand : ‖x_C u₀ - x_C v₀‖ ^ 2 =
        ∑ k : Fin d, (proj_k k u₀ - proj_k k v₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hproj_diff]
    have hpair_le : ∀ k : Fin d,
        (proj_k k u₀ - proj_k k v₀) ^ 2 ≤ 2 * (proj_k k ⬝ᵥ proj_k k) := by
      intro k
      have h1 : (proj_k k u₀ - proj_k k v₀) ^ 2 ≤ 2 * (proj_k k u₀ ^ 2 + proj_k k v₀ ^ 2) := by
        nlinarith [sq_nonneg (proj_k k u₀ + proj_k k v₀)]
      have h2 : proj_k k u₀ ^ 2 + proj_k k v₀ ^ 2 ≤ proj_k k ⬝ᵥ proj_k k := by
        have hsub : ({u₀, v₀} : Finset C.supp) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair : ∑ w ∈ ({u₀, v₀} : Finset C.supp), proj_k k w ^ 2 =
            proj_k k u₀ ^ 2 + proj_k k v₀ ^ 2 := Finset.sum_pair huv₀_ne
        calc proj_k k u₀ ^ 2 + proj_k k v₀ ^ 2
            = ∑ w ∈ ({u₀, v₀} : Finset C.supp), proj_k k w ^ 2 := hsum_pair.symm
          _ ≤ ∑ w : C.supp, proj_k k w ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          _ = proj_k k ⬝ᵥ proj_k k := by simp [dotProduct, sq]
      linarith
    have hsum_le : ∑ k : Fin d, (proj_k k u₀ - proj_k k v₀) ^ 2 ≤
        2 * ∑ k : Fin d, proj_k k ⬝ᵥ proj_k k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hpair_le k
    linarith
  -- 3. Identify `mixedHKStep` on `C.supp` with `mixedHKStep` on the induced connected graph `G_C`.
  have hstep_C : ∀ i : C.supp,
      mixedHKStep ε G_tilde α x i.1 = mixedHKStep ε G_C α_C x_C i := by
    intro i
    rw [mixedHKStep_apply_eq_avg, mixedHKStep_apply_eq_avg]
    obtain ⟨hcard_eq, hsum_eq⟩ := closedProfileNeighbors_component_bij ε G_tilde x C i
    dsimp only [α_C, x_C]
    rw [hcard_eq, hsum_eq]
  have hprof_C : profileGraph ε G_C x_C = G_C := by
    ext u v
    simp only [profileGraph_adj, G_C, P, x_C, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype, and_iff_left_iff_imp]
    exact fun h ↦ h.2
  -- 4. Diagonal weight lower bound `c = (1 - α_max) / |C.supp| > 0` and Cheeger Gram coercivity.
  have hα_max_lt : α_max < 1 := by
    rw [Finset.sup'_lt_iff]
    intro v hv
    exact hα_lt v (Finset.mem_filter.mp hv).2
  have hα_le_max : ∀ v : C.supp, α_C v ≤ α_max := fun v ↦
    Finset.le_sup' α (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2⟩)
  let c : ℝ := (1 - α_max) / (Fintype.card C.supp : ℝ)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hα_max_lt) hcard_pos
  let w : C.supp → ℝ := fun v ↦ (1 - α_C v) / (1 + (G_C.degree v : ℝ))
  have hw_bound : ∀ v : C.supp, c ≤ |w v| := by
    intro v
    have h1sub : 0 < 1 - α_C v := sub_pos.mpr (hα_lt v v.2)
    have hdeg_pos : (0 : ℝ) < 1 + (G_C.degree v : ℝ) := by positivity
    have hdeg_le : 1 + (G_C.degree v : ℝ) ≤ Fintype.card C.supp := by
      have : G_C.degree v < Fintype.card C.supp := G_C.degree_lt_card_verts v
      exact_mod_cast (show 1 + G_C.degree v ≤ Fintype.card C.supp by omega)
    rw [abs_of_pos (div_pos h1sub hdeg_pos)]
    exact div_le_div₀ (sub_nonneg.mpr (hα_mem v.1).2) (sub_le_sub_left (hα_le_max v) 1)
      hdeg_pos hdeg_le
  -- 5. Express `∑_{i ∈ C} ‖x_i - x_i^+‖^2` via `Q = diag(w) * G_C.lapMatrix ℝ` and sum over `k`.
  let Q : Matrix C.supp C.supp ℝ := Matrix.diagonal w * G_C.lapMatrix ℝ
  have hQ_eq : 1 - mixedHKMatrix ε G_C α_C x_C = Q := by
    rw [one_sub_mixedHKMatrix_eq_lapMatrix, hprof_C, Matrix.diagonal_mul_diagonal]
    rfl
  have hcoord_step : ∀ (k : Fin d) (v : C.supp),
      (x_C v - mixedHKStep ε G_C α_C x_C v).ofLp k = (Q *ᵥ proj_k k) v := by
    intro k v
    rw [sub_mixedHKStep_ofLp_apply, hQ_eq]
    have hconst_vec : (fun u : C.supp ↦ (x_C u).ofLp k) =
        proj_k k + fun _ : C.supp ↦ (∑ u : C.supp, (x_C u).ofLp k) / Fintype.card C.supp := by
      ext u; simp [proj_k, Matrix.consensusProjMatrix_mulVec_apply]
    rw [hconst_vec, Matrix.mulVec_add]
    have hQconst : Q *ᵥ (fun _ : C.supp ↦ (∑ u : C.supp, (x_C u).ofLp k) / Fintype.card C.supp) =
        0 := by
      have h1 : (fun _ : C.supp ↦ (∑ u : C.supp, (x_C u).ofLp k) / Fintype.card C.supp) =
          ((∑ u : C.supp, (x_C u).ofLp k) / Fintype.card C.supp) • (1 : C.supp → ℝ) := by
        ext; simp
      dsimp only [Q]
      rw [h1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
        G_C.lapMatrix_mulVec_one_eq_zero ℝ, Matrix.mulVec_zero, smul_zero]
    rw [hQconst, Pi.add_apply, Pi.zero_apply, add_zero]
  have hgram_k : ∀ k : Fin d,
      c ^ 2 * G_C.algebraicConnectivity ^ 2 * (proj_k k ⬝ᵥ proj_k k) ≤
        ∑ v : C.supp, ((x_C v - mixedHKStep ε G_C α_C x_C v).ofLp k) ^ 2 := by
    intro k
    have hgram := G_C.mul_algebraicConnectivity_sq_le_diagonal_lapMatrix_gram hc_pos.le hw_bound
      (hproj_sum0 k)
    dsimp only at hgram
    have hquad_eq : proj_k k ⬝ᵥ ((Qᵀ * Q) *ᵥ proj_k k) =
        ∑ v : C.supp, ((x_C v - mixedHKStep ε G_C α_C x_C v).ofLp k) ^ 2 := by
      have h1 : proj_k k ⬝ᵥ ((Qᵀ * Q) *ᵥ proj_k k) = (Q *ᵥ proj_k k) ⬝ᵥ (Q *ᵥ proj_k k) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
      rw [h1]
      simp only [dotProduct, hcoord_step, sq]
    rwa [hquad_eq] at hgram
  have hcheeger : 2 / (Fintype.card C.supp : ℝ) ^ 3 < G_C.algebraicConnectivity :=
    hGC_conn.two_div_card_pow_three_lt_algebraicConnectivity hcard2
  have ha_pos : 0 < G_C.algebraicConnectivity :=
    lt_trans (div_pos zero_lt_two (pow_pos hcard_pos 3)) hcheeger
  have ha_sq : (2 / (Fintype.card C.supp : ℝ) ^ 3) ^ 2 < G_C.algebraicConnectivity ^ 2 := by
    nlinarith [div_pos zero_lt_two (pow_pos hcard_pos 3)]
  have hcoeff_gt :
      4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8 <
        c ^ 2 * G_C.algebraicConnectivity ^ 2 := by
    have heq_lhs : 4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8 =
        c ^ 2 * (2 / (Fintype.card C.supp : ℝ) ^ 3) ^ 2 := by
      dsimp only [c]; field_simp [hcard_pos.ne']; ring
    rw [heq_lhs]
    exact mul_lt_mul_of_pos_left ha_sq (sq_pos_of_pos hc_pos)
  have hsum_total :
      c ^ 2 * G_C.algebraicConnectivity ^ 2 * (∑ k : Fin d, proj_k k ⬝ᵥ proj_k k) ≤
        ∑ v : C.supp, ‖x v.1 - mixedHKStep ε G_tilde α x v.1‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k : Fin d, c ^ 2 * G_C.algebraicConnectivity ^ 2 * (proj_k k ⬝ᵥ proj_k k)
        ≤ ∑ k : Fin d, ∑ v : C.supp, ((x_C v - mixedHKStep ε G_C α_C x_C v).ofLp k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hgram_k k
      _ = ∑ v : C.supp, ∑ k : Fin d, ((x_C v - mixedHKStep ε G_C α_C x_C v).ofLp k) ^ 2 :=
          Finset.sum_comm
      _ = ∑ v : C.supp, ‖x v.1 - mixedHKStep ε G_tilde α x v.1‖ ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hstep_C v, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
  have hlhs_eq :
      2 * δ ^ 2 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8 =
        (4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8) * (δ ^ 2 / 2) := by
    field_simp [hcard_pos.ne']; ring
  rw [hlhs_eq]
  have hpos_factor : 0 < 4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8 := by
    have : 0 < 1 - α_max := sub_pos.mpr hα_max_lt
    positivity
  calc (4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8) * (δ ^ 2 / 2)
      ≤ (4 * (1 - α_max) ^ 2 / (Fintype.card C.supp : ℝ) ^ 8) *
          (∑ k : Fin d, proj_k k ⬝ᵥ proj_k k) :=
        mul_le_mul_of_nonneg_left hproj_energy.le hpos_factor.le
    _ < (c ^ 2 * G_C.algebraicConnectivity ^ 2) * (∑ k : Fin d, proj_k k ⬝ᵥ proj_k k) :=
        mul_lt_mul_of_pos_right hcoeff_gt (lt_of_le_of_lt (by positivity) hproj_energy)
    _ ≤ ∑ v : C.supp, ‖x v.1 - mixedHKStep ε G_tilde α x v.1‖ ^ 2 := hsum_total

/-- **Pair-interaction quantitative dissipation lower bound**: if `M` is a matching set in `G_t`
whose vertex support is `{i | α i < 1}`, and the pair-interaction profile
`profileGraph ε (pairUpdateGraph M G_t) x` is not componentwise `δ`-trivial (`0 ≤ δ`), then
`∑ k, ‖x k - x⁺ k‖ ^ 2 > (1 - maxActiveStubbornness α) ^ 2 * δ ^ 2 / 4`. -/
theorem sum_norm_sub_mixedHKStep_sq_gt_of_pair {V E : Type*} [Fintype V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ} (hδ : 0 ≤ δ)
    (G_t : SimpleGraph V) {M : Finset (Sym2 V)} (hM : G_t.IsMatchingSet (↑M : Set (Sym2 V)))
    {α : V → ℝ} (hsupp : matchingVerts M = {i : V | α i < 1}) (x : V → E)
    (hnontriv : ¬ AllComponentsDeltaTrivial δ (profileGraph ε (pairUpdateGraph M G_t) x) x) :
    (1 - maxActiveStubbornness α) ^ 2 * δ ^ 2 / 4 <
      ∑ k : V, ‖x k - mixedHKStep ε (pairUpdateGraph M G_t) α x k‖ ^ 2 := by
  classical
  let H := profileGraph ε (pairUpdateGraph M G_t) x
  rw [allComponentsDeltaTrivial_iff_reachable] at hnontriv
  push Not at hnontriv
  obtain ⟨u, v, hreach, hdist⟩ := hnontriv
  have hH_le : H ≤ matchingGraph M :=
    (profileGraph_le_left ε (pairUpdateGraph M G_t) x).trans
      (pairUpdateGraph_le_matchingGraph M G_t)
  rcases (reachable_of_le_matchingGraph_iff hM hH_le).mp hreach with rfl | hadj
  · simp at hdist; linarith
  · obtain ⟨hpair_adj, _⟩ := profileGraph_adj.mp hadj
    obtain ⟨hmemM, hG_adj⟩ := pairUpdateGraph_adj.mp hpair_adj
    have hu_vert : u ∈ matchingVerts M := ⟨s(u, v), hmemM, Sym2.mem_mk_left u v⟩
    have hv_vert : v ∈ matchingVerts M := ⟨s(u, v), hmemM, Sym2.mem_mk_right u v⟩
    have hu_lt : α u < 1 := by
      have : u ∈ {i : V | α i < 1} := hsupp ▸ hu_vert; exact this
    -- The closed profile neighborhood of `u` in `H` is `{u, v}`.
    have hNu : closedProfileNeighbors ε (pairUpdateGraph M G_t) x u = {u, v} := by
      ext k
      simp only [mem_closedProfileNeighbors, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun hk ↦ hk.elim Or.inl fun h ↦ Or.inr (h ▸ hadj)⟩
      rintro (rfl | hku)
      · exact Or.inl rfl
      · exact Or.inr (eq_of_matchingGraph_adj_left hM (hH_le hku) (hH_le hadj))
    have hstep_u :
        x u - mixedHKStep ε (pairUpdateGraph M G_t) α x u =
          ((1 - α u) / 2) • (x u - x v) := by
      rw [sub_mixedHKStep_apply_eq_avg, hNu, Finset.card_pair hG_adj.ne,
        Finset.sum_pair hG_adj.ne]
      simp
    have hnorm_u :
        ‖x u - mixedHKStep ε (pairUpdateGraph M G_t) α x u‖ ^ 2 =
          ((1 - α u) / 2) ^ 2 * ‖x u - x v‖ ^ 2 := by
      rw [hstep_u, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
    have hle_sum :
        ‖x u - mixedHKStep ε (pairUpdateGraph M G_t) α x u‖ ^ 2 ≤
          ∑ k : V, ‖x k - mixedHKStep ε (pairUpdateGraph M G_t) α x k‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun k : V ↦ ‖x k - mixedHKStep ε (pairUpdateGraph M G_t) α x k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
    have hαu_le : α u ≤ maxActiveStubbornness α := le_maxActiveStubbornness_of_lt_one hu_lt
    have hpos_coeff : 0 < ((1 - maxActiveStubbornness α) / 2) ^ 2 := by
      have : maxActiveStubbornness α < 1 := maxActiveStubbornness_lt_one α
      positivity
    have hcoeff_le : ((1 - maxActiveStubbornness α) / 2) ^ 2 ≤ ((1 - α u) / 2) ^ 2 := by
      nlinarith [sub_nonneg.mpr (maxActiveStubbornness_le_one α)]
    have hsq_gt : δ ^ 2 < ‖x u - x v‖ ^ 2 := by nlinarith
    calc (1 - maxActiveStubbornness α) ^ 2 * δ ^ 2 / 4
        = ((1 - maxActiveStubbornness α) / 2) ^ 2 * δ ^ 2 := by ring
      _ < ((1 - maxActiveStubbornness α) / 2) ^ 2 * ‖x u - x v‖ ^ 2 :=
          mul_lt_mul_of_pos_left hsq_gt hpos_coeff
      _ ≤ ((1 - α u) / 2) ^ 2 * ‖x u - x v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
      _ = ‖x u - mixedHKStep ε (pairUpdateGraph M G_t) α x u‖ ^ 2 := hnorm_u.symm
      _ ≤ ∑ k : V, ‖x k - mixedHKStep ε (pairUpdateGraph M G_t) α x k‖ ^ 2 := hle_sum

end ComponentLowerBound

end Papers.arxiv_2112_13348
