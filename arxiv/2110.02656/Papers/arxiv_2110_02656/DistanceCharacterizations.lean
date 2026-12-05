module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulong Wei, Rong-hua Li, Weihua Yang,
   "Biharmonic distance of graphs", arXiv:2110.02656, https://arxiv.org/abs/2110.02656. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02656.Preliminaries

import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Characterizations of the Biharmonic Distance of a Graph

Spectral, determinant/spanning-tree, and minimum-norm linear-system characterizations of the
biharmonic distance `biharmonicDist` on connected finite simple graphs, proved in Lean with
standard axioms:

1. **Spectral characterization**: expansion of `biharmonicDistSq G u v` and `biharmonicDist G u v`
   in any orthonormal Laplacian eigenbasis (`biharmonicDistSq_eq_sum_eigenbasis`,
   `biharmonicDist_eq_sqrt_sum_eigenbasis`) and in `lapEigenbasis G`
   (`biharmonicDist_eq_sqrt_sum_lapEigenbasis`), together with the closed-form evaluation
   $\sqrt{2} / n$ on complete graphs (`biharmonicDist_top_of_ne`,
   `biharmonicDist_of_iso_completeGraph`).
2. **Spectral bounds and equality characterizations**: the Laplacian eigenspace `lapEigenspace`, the
   index sets `sigmaTwo` ($\sigma_2$) and `sigmaMax` ($\sigma_n$), the sharp two-sided bounds
   $\sqrt{2}\lambda_n^{-1} \le d_B(u, v) \le \sqrt{2}\lambda_2^{-1}$
   (`sqrt_two_mul_inv_last_le_biharmonicDist`, `biharmonicDist_le_sqrt_two_mul_inv_one`), and
   their equality characterizations (`biharmonicDist_eq_sqrt_two_mul_inv_one_iff`,
   `biharmonicDist_eq_sqrt_two_mul_inv_last_iff`).
3. **Concrete examples ($K_4^-$ and $W_5$)**: full spectrum, eigenspace equations, and exact
   biharmonic distances on the diamond graph `diamondGraph` ($K_4^-$) and the 5-vertex wheel
   graph `wheelGraph5` ($W_5$).
4. **Determinant characterization**: inner-inverse (`{1}`-inverse) invariance for $(L^2)^-$
   (`biharmonicDistSq_eq_dotProduct_of_isInnerInverse`), the $(n - 1) \times (n - 1)$ principal
   minor of $L^2$ via Cauchy–Binet and Kirchhoff's Matrix-Tree Theorem
   (`det_submatrix_lapMatrix_sq_ne`), and the $(n - 2) \times (n - 2)$ principal minor formula for
   $d_B(u, v)$ (`biharmonicDist_eq_sqrt_det_div_spanningTree`).
5. **Minimum-norm linear system characterization**: identification of `biharmonicDist G u v` with
   the Euclidean norm of the unique minimum-norm solution of $L x = \delta_{uv}$
   (`minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec`,
   `biharmonicDist_eq_norm_of_minNorm_solution`,
   `biharmonicDist_eq_euclideanNorm_of_minNorm_solution`,
   `existsUnique_minNorm_lapMatrix_deltaVec`).

## Main declarations

- `biharmonicDistSq_eq_sum_eigenbasis`, `biharmonicDist_eq_sqrt_sum_eigenbasis`,
  `biharmonicDistSq_eq_sum_lapEigenbasis`, `biharmonicDist_eq_sqrt_sum_lapEigenbasis`,
  `biharmonicDist_top_of_ne`, `biharmonicDist_of_iso_completeGraph`.
- `lapEigenspace`, `lapEigenspace_def`, `mem_lapEigenspace_iff`,
  `mem_orthogonal_lapEigenspace_iff_eigenbasis`, `sigmaTwo`, `sigmaTwo_def`, `mem_sigmaTwo_iff`,
  `sigmaMax`, `sigmaMax_def`, `mem_sigmaMax_iff`,
  `sqrt_two_mul_inv_last_le_biharmonicDist`, `biharmonicDist_le_sqrt_two_mul_inv_one`,
  `biharmonicDist_eq_sqrt_two_mul_inv_one_iff`, `biharmonicDist_eq_sqrt_two_mul_inv_last_iff`.
- `diamondGraph`, `diamondGraph_def`, `diamondGraph_adj`, `connected_diamondGraph`,
  `not_nonempty_iso_completeGraph_diamondGraph`, `ascLapEigenvalue_diamondGraph`,
  `sigmaMax_diamondGraph`, `eq_zero_of_mem_lapEigenspace_diamondGraph`,
  `biharmonicDist_diamondGraph_zero_two`.
- `wheelGraph5`, `wheelGraph5_def`, `wheelGraph5_adj`, `connected_wheelGraph5`,
  `not_nonempty_iso_completeGraph_wheelGraph5`, `ascLapEigenvalue_wheelGraph5`,
  `sigmaTwo_wheelGraph5`, `eq_of_mem_lapEigenspace_wheelGraph5`,
  `biharmonicDist_wheelGraph5_one_three`.
- `biharmonicDistSq_eq_dotProduct_of_isInnerInverse`, `det_submatrix_lapMatrix_sq_ne`,
  `biharmonicDist_eq_sqrt_det_div_spanningTree`.
- `minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec`,
  `biharmonicDist_eq_norm_of_minNorm_solution`,
  `biharmonicDist_eq_euclideanNorm_of_minNorm_solution`,
  `existsUnique_minNorm_lapMatrix_deltaVec`.

## Source correspondence

Corresponds to Section 3 (``, lines 176–362) of
`Biharmonic-Distance.tex`:
- Theorem 3.1 (``, lines 184–199): `biharmonicDistSq_eq_sum_eigenbasis`,
  `biharmonicDist_eq_sqrt_sum_eigenbasis`, `biharmonicDist_eq_sqrt_sum_lapEigenbasis`.
- Line 220 complete-graph formula: `biharmonicDist_top_of_ne`,
  `biharmonicDist_of_iso_completeGraph`.
- Spectral index sets & eigenspaces (line 201): `lapEigenspace`, `sigmaTwo`, `sigmaMax`.
- Theorem 3.2 (``, lines 202–248): `sqrt_two_mul_inv_last_le_biharmonicDist`,
  `biharmonicDist_le_sqrt_two_mul_inv_one`, `biharmonicDist_eq_sqrt_two_mul_inv_one_iff`,
  `biharmonicDist_eq_sqrt_two_mul_inv_last_iff`.
- Example 3.1 (``, lines 258–262, Figure 1): `diamondGraph` and `wheelGraph5`
  sections.
- Lemma 3.3 (``, lines 267–289): `biharmonicDistSq_eq_dotProduct_of_isInnerInverse`.
- Theorem 3.4 (``, lines 291–342): `det_submatrix_lapMatrix_sq_ne`,
  `biharmonicDist_eq_sqrt_det_div_spanningTree`.
- Theorem 3.5 (``, lines 346–361):
  `minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec`,
  `biharmonicDist_eq_norm_of_minNorm_solution`,
  `biharmonicDist_eq_euclideanNorm_of_minNorm_solution`,
  `existsUnique_minNorm_lapMatrix_deltaVec`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2110_02656

/-! ### 1. Spectral Characterization and Complete-Graph Evaluation -/

section SpectralCharacterization

/-- Spectral sum expansion of `biharmonicDistSq G u v` in any orthonormal Laplacian eigenbasis `z`
matching `G.ascLapEigenvalue` on a connected graph `G`. -/
theorem biharmonicDistSq_eq_sum_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k)) (u v : V) :
    biharmonicDistSq G u v =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2 := by
  rw [biharmonicDistSq_eq_dotProduct, lapPseudoInvSq_eq_sum_vecMulVec hconn z hz,
    Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_deltaVec_mulVec_deltaVec (by rw [Matrix.IsSymm, Matrix.transpose_vecMulVec])]
  simp only [Matrix.vecMulVec_apply]
  ring

/-- Spectral sum formula for `biharmonicDist G u v` in any orthonormal Laplacian eigenbasis `z`
matching `G.ascLapEigenvalue` on a connected graph `G`. -/
theorem biharmonicDist_eq_sqrt_sum_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k)) (u v : V) :
    biharmonicDist G u v =
      Real.sqrt (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2) := by
  rw [biharmonicDist_def, biharmonicDistSq_eq_sum_eigenbasis hconn z hz]

/-- Spectral sum expansion of `biharmonicDistSq G u v` in the canonical eigenbasis `lapEigenbasis G`
on a connected graph `G`. -/
theorem biharmonicDistSq_eq_sum_lapEigenbasis {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    biharmonicDistSq G u v =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ ^ 2 * (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := by
  classical
  exact biharmonicDistSq_eq_sum_eigenbasis hconn (lapEigenbasis G)
    (lapMatrix_mulVec_lapEigenbasis G) u v

/-- Spectral sum formula for `biharmonicDist G u v` in the canonical eigenbasis `lapEigenbasis G`
on a connected graph `G`. -/
theorem biharmonicDist_eq_sqrt_sum_lapEigenbasis {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    biharmonicDist G u v =
      Real.sqrt (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        (G.ascLapEigenvalue k)⁻¹ ^ 2 * (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2) := by
  rw [biharmonicDist_def, biharmonicDistSq_eq_sum_lapEigenbasis hconn]

/-- On the complete graph `⊤ : SimpleGraph V`, any two distinct vertices have biharmonic distance
$\sqrt{2} / |V|$. -/
theorem biharmonicDist_top_of_ne {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    biharmonicDist (⊤ : SimpleGraph V) u v = Real.sqrt 2 / (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨u⟩
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [biharmonicDist_eq_sqrt_sum_lapEigenbasis hconn]
  have hsum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
        ((⊤ : SimpleGraph V).ascLapEigenvalue k)⁻¹ ^ 2 *
          (lapEigenbasis (⊤ : SimpleGraph V) k u - lapEigenbasis (⊤ : SimpleGraph V) k v) ^ 2 =
      ((Fintype.card V : ℝ)⁻¹ ^ 2) * 2 := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
          ((⊤ : SimpleGraph V).ascLapEigenvalue k)⁻¹ ^ 2 *
            (lapEigenbasis (⊤ : SimpleGraph V) k u - lapEigenbasis (⊤ : SimpleGraph V) k v) ^ 2
        = ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
            ((Fintype.card V : ℝ)⁻¹ ^ 2) *
              (lapEigenbasis (⊤ : SimpleGraph V) k u -
                lapEigenbasis (⊤ : SimpleGraph V) k v) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ascLapEigenvalue_top_of_one_le (Finset.mem_filter.mp hk).2]
      _ = ((Fintype.card V : ℝ)⁻¹ ^ 2) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 1 ≤ k.val),
              (lapEigenbasis (⊤ : SimpleGraph V) k u -
                lapEigenbasis (⊤ : SimpleGraph V) k v) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((Fintype.card V : ℝ)⁻¹ ^ 2) * 2 := by
          rw [sum_sq_sub_lapEigenbasis (⊤ : SimpleGraph V) huv]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hn_pos.le),
    inv_mul_eq_div]

/-- Any graph isomorphic to `SimpleGraph.completeGraph (Fin (Fintype.card V))` has biharmonic
distance $\sqrt{2} / |V|$ between any two distinct vertices. -/
theorem biharmonicDist_of_iso_completeGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V)))) {u v : V}
    (huv : u ≠ v) :
    biharmonicDist G u v = Real.sqrt 2 / (Fintype.card V : ℝ) := by
  rw [(eq_top_iff_nonempty_iso_completeGraph G).mpr hiso]
  exact biharmonicDist_top_of_ne huv

end SpectralCharacterization

/-! ### 2. Spectral Bounds and Equality Characterizations -/

section SpectralBounds

/-- The Laplacian eigenspace $V_\mu \subseteq \mathbb{R}^V$ of `G.lapMatrix ℝ` corresponding to
scalar $\mu \in \mathbb{R}$. -/
noncomputable def lapEigenspace {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  Module.End.eigenspace (Matrix.toEuclideanLin (G.lapMatrix ℝ)) μ

/-- Definitional unfolding of `lapEigenspace`. -/
theorem lapEigenspace_def {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) :
    lapEigenspace G μ =
      (let _ := Classical.decEq V
       let _ := Classical.decRel G.Adj
       Module.End.eigenspace (Matrix.toEuclideanLin (G.lapMatrix ℝ)) μ) := by
  unfold lapEigenspace; rfl

private lemma toEuclideanLin_lapMatrix_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    (let _ := d₁; let _ := r₁; Matrix.toEuclideanLin (G.lapMatrix ℝ)) =
      (let _ := d₂; let _ := r₂; Matrix.toEuclideanLin (G.lapMatrix ℝ)) := by
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- Membership characterization for `lapEigenspace G μ`: $x \in V_\mu \iff L x = \mu x$. -/
theorem mem_lapEigenspace_iff {V : Type*} [Fintype V] [instDecEq : DecidableEq V]
    (G : SimpleGraph V) [instDecAdj : DecidableRel G.Adj] {μ : ℝ} {x : EuclideanSpace ℝ V} :
    x ∈ lapEigenspace G μ ↔ G.lapMatrix ℝ *ᵥ ⇑x = μ • ⇑x := by
  rw [lapEigenspace_def]
  dsimp only
  rw [toEuclideanLin_lapMatrix_congr G (Classical.decEq V) instDecEq (Classical.decRel G.Adj)
    instDecAdj, Module.End.mem_eigenspace_iff]
  constructor
  · intro hx
    have h1 := congrArg WithLp.ofLp hx
    simpa [Matrix.toLpLin_apply] using h1
  · intro hx
    refine PiLp.ext fun v ↦ ?_
    simpa [Matrix.toLpLin_apply] using congr_fun hx v

/-- Orthogonality characterization against `lapEigenspace G μ` in terms of any orthonormal
Laplacian eigenbasis `z` matching `G.ascLapEigenvalue`. -/
theorem mem_orthogonal_lapEigenspace_iff_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (z : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (hz : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(z k) = G.ascLapEigenvalue k • ⇑(z k))
    (μ : ℝ) (w : EuclideanSpace ℝ V) :
    w ∈ (lapEigenspace G μ)ᗮ ↔ ∀ m, G.ascLapEigenvalue m = μ → ⟪w, z m⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun hw m hm ↦ ?_, fun hw x hx ↦ ?_⟩
  · have hzm : z m ∈ lapEigenspace G μ :=
      (mem_lapEigenspace_iff G).mpr (by rw [hz m, hm])
    exact hw (z m) hzm
  · have hsymm : (Matrix.toEuclideanLin (G.lapMatrix ℝ)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
    have hLx : Matrix.toEuclideanLin (G.lapMatrix ℝ) x = μ • x :=
      PiLp.ext fun v ↦ by
        simpa [Matrix.toLpLin_apply] using congr_fun ((mem_lapEigenspace_iff G).mp hx) v
    have hLzm : ∀ m, Matrix.toEuclideanLin (G.lapMatrix ℝ) (z m) =
        G.ascLapEigenvalue m • z m := fun m ↦
      PiLp.ext fun v ↦ by simpa [Matrix.toLpLin_apply] using congr_fun (hz m) v
    have hinner_zero : ∀ m, G.ascLapEigenvalue m ≠ μ → ⟪z m, x⟫_ℝ = 0 := fun m hne ↦ by
      have h1 : μ * ⟪z m, x⟫_ℝ = G.ascLapEigenvalue m * ⟪z m, x⟫_ℝ := by
        calc μ * ⟪z m, x⟫_ℝ = ⟪z m, μ • x⟫_ℝ := (inner_smul_right _ _ _).symm
          _ = ⟪z m, Matrix.toEuclideanLin (G.lapMatrix ℝ) x⟫_ℝ := by rw [hLx]
          _ = ⟪Matrix.toEuclideanLin (G.lapMatrix ℝ) (z m), x⟫_ℝ := (hsymm (z m) x).symm
          _ = ⟪G.ascLapEigenvalue m • z m, x⟫_ℝ := by rw [hLzm m]
          _ = G.ascLapEigenvalue m * ⟪z m, x⟫_ℝ := by
              rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have hmul : (μ - G.ascLapEigenvalue m) * ⟪z m, x⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
    have hx_sum : x = ∑ m, ⟪z m, x⟫_ℝ • z m := (z.sum_repr' x).symm
    rw [hx_sum, inner_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [inner_smul_right]
    by_cases hm : G.ascLapEigenvalue m = μ
    · rw [hw m hm, mul_zero]
    · rw [hinner_zero m hm, zero_mul]

/-- The index set $\sigma_2(G) = \{k \mid 2 \le k \text{ (0-indexed)} \land \lambda_2 < \lambda_k\}$
of eigenvalues strictly larger than the algebraic connectivity. -/
noncomputable def sigmaTwo {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Fin (Fintype.card V)) :=
  Finset.univ.filter fun k ↦
    2 ≤ k.val ∧ ∀ h : 1 < Fintype.card V, G.ascLapEigenvalue ⟨1, h⟩ < G.ascLapEigenvalue k

/-- Definitional unfolding of `sigmaTwo`. -/
theorem sigmaTwo_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sigmaTwo G = Finset.univ.filter (fun k : Fin (Fintype.card V) ↦
      2 ≤ k.val ∧ ∀ h : 1 < Fintype.card V, G.ascLapEigenvalue ⟨1, h⟩ < G.ascLapEigenvalue k) := by
  unfold sigmaTwo; rfl

/-- Membership characterization of `sigmaTwo G` when `1 < Fintype.card V`. -/
theorem mem_sigmaTwo_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h2 : 1 < Fintype.card V) (k : Fin (Fintype.card V)) :
    k ∈ sigmaTwo G ↔ 2 ≤ k.val ∧ G.ascLapEigenvalue ⟨1, h2⟩ < G.ascLapEigenvalue k := by
  simp only [sigmaTwo_def, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk, h h2⟩, fun ⟨hk, h⟩ ↦ ⟨hk, fun _ ↦ h⟩⟩

/-- The index set $\sigma_n(G) = \{k \mid 1 \le k \land k + 1 < n \text{ (0-indexed)} \land
\lambda_k < \lambda_n\}$ of positive Laplacian eigenvalues strictly smaller than the maximum
eigenvalue. -/
noncomputable def sigmaMax {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Fin (Fintype.card V)) :=
  Finset.univ.filter fun k ↦
    1 ≤ k.val ∧ k.val + 1 < Fintype.card V ∧
      ∀ h : 0 < Fintype.card V,
        G.ascLapEigenvalue k < G.ascLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩

/-- Definitional unfolding of `sigmaMax`. -/
theorem sigmaMax_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sigmaMax G = Finset.univ.filter (fun k : Fin (Fintype.card V) ↦
      1 ≤ k.val ∧ k.val + 1 < Fintype.card V ∧
        ∀ h : 0 < Fintype.card V,
          G.ascLapEigenvalue k <
            G.ascLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩) := by
  unfold sigmaMax; rfl

/-- Membership characterization of `sigmaMax G` when `0 < Fintype.card V`. -/
theorem mem_sigmaMax_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hpos : 0 < Fintype.card V) (k : Fin (Fintype.card V)) :
    k ∈ sigmaMax G ↔
      1 ≤ k.val ∧ k.val + 1 < Fintype.card V ∧
        G.ascLapEigenvalue k <
          G.ascLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
  simp only [sigmaMax_def, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h hpos⟩, fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, fun _ ↦ h⟩⟩

/-- Lower spectral bound on biharmonic distance for distinct vertices of a connected graph:
$\sqrt{2} \lambda_n^{-1} \le d_B(u, v)$. -/
theorem sqrt_two_mul_inv_last_le_biharmonicDist {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    Real.sqrt 2 *
        (G.ascLapEigenvalue ⟨Fintype.card V - 1,
          Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩)⁻¹ ≤
      biharmonicDist G u v := by
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt h1lt
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun k ↦ 1 ≤ k.val
  have hlast_pos : 0 < G.ascLapEigenvalue iLast :=
    ascLapEigenvalue_pos_of_connected hconn (by simp [iLast]; omega)
  have hterm_le : ∀ k ∈ S,
      (G.ascLapEigenvalue iLast)⁻¹ ^ 2 *
          (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 ≤
        (G.ascLapEigenvalue k)⁻¹ ^ 2 *
          (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hk_pos : 0 < G.ascLapEigenvalue k := ascLapEigenvalue_pos_of_connected hconn hk1
    have hle : G.ascLapEigenvalue k ≤ G.ascLapEigenvalue iLast :=
      G.ascLapEigenvalue_mono (by change k.val ≤ Fintype.card V - 1; have := k.isLt; omega)
    have hinv : (G.ascLapEigenvalue iLast)⁻¹ ≤ (G.ascLapEigenvalue k)⁻¹ :=
      inv_anti₀ hk_pos hle
    have hsq : (G.ascLapEigenvalue iLast)⁻¹ ^ 2 ≤ (G.ascLapEigenvalue k)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hlast_pos.le) hinv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsq_le : 2 * (G.ascLapEigenvalue iLast)⁻¹ ^ 2 ≤ biharmonicDistSq G u v := by
    rw [biharmonicDistSq_eq_sum_lapEigenbasis hconn]
    calc
      2 * (G.ascLapEigenvalue iLast)⁻¹ ^ 2
        = (G.ascLapEigenvalue iLast)⁻¹ ^ 2 *
            ∑ k ∈ S, (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := by
          rw [sum_sq_sub_lapEigenbasis G huv, mul_comm]
      _ = ∑ k ∈ S, (G.ascLapEigenvalue iLast)⁻¹ ^ 2 *
            (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ S, (G.ascLapEigenvalue k)⁻¹ ^ 2 *
            (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := Finset.sum_le_sum hterm_le
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (inv_nonneg.mpr hlast_pos.le),
    ← biharmonicDist_def] at hsqrt
  exact hsqrt

/-- Upper spectral bound on biharmonic distance for distinct vertices of a connected graph:
$d_B(u, v) \le \sqrt{2} \lambda_2^{-1}$. -/
theorem biharmonicDist_le_sqrt_two_mul_inv_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    biharmonicDist G u v ≤
      Real.sqrt 2 * (G.ascLapEigenvalue ⟨1, Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩⟩)⁻¹ := by
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  let iOne : Fin (Fintype.card V) := ⟨1, h1lt⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun k ↦ 1 ≤ k.val
  have hone_pos : 0 < G.ascLapEigenvalue iOne := ascLapEigenvalue_pos_of_connected hconn le_rfl
  have hterm_le : ∀ k ∈ S,
      (G.ascLapEigenvalue k)⁻¹ ^ 2 * (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 ≤
        (G.ascLapEigenvalue iOne)⁻¹ ^ 2 *
          (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hle : G.ascLapEigenvalue iOne ≤ G.ascLapEigenvalue k := G.ascLapEigenvalue_mono hk1
    have hinv : (G.ascLapEigenvalue k)⁻¹ ≤ (G.ascLapEigenvalue iOne)⁻¹ :=
      inv_anti₀ hone_pos hle
    have hsq : (G.ascLapEigenvalue k)⁻¹ ^ 2 ≤ (G.ascLapEigenvalue iOne)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (G.ascLapEigenvalue_nonneg k)) hinv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsq_le : biharmonicDistSq G u v ≤ 2 * (G.ascLapEigenvalue iOne)⁻¹ ^ 2 := by
    rw [biharmonicDistSq_eq_sum_lapEigenbasis hconn]
    calc
      ∑ k ∈ S, (G.ascLapEigenvalue k)⁻¹ ^ 2 * (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2
        ≤ ∑ k ∈ S, (G.ascLapEigenvalue iOne)⁻¹ ^ 2 *
            (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := Finset.sum_le_sum hterm_le
      _ = (G.ascLapEigenvalue iOne)⁻¹ ^ 2 *
            ∑ k ∈ S, (lapEigenbasis G k u - lapEigenbasis G k v) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 2 * (G.ascLapEigenvalue iOne)⁻¹ ^ 2 := by
          rw [sum_sq_sub_lapEigenbasis G huv, mul_comm]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [← biharmonicDist_def, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (inv_nonneg.mpr hone_pos.le)] at hsqrt
  exact hsqrt

/-- Equality characterization for the upper spectral bound on biharmonic distance:
$d_B(u, v) = \sqrt{2} \lambda_2^{-1}$ holds if and only if $G \cong K_n$ or $\delta_{uv} \in
V_{\lambda_k}^\bot$ for every $k \in \sigma_2(G)$. -/
theorem biharmonicDist_eq_sqrt_two_mul_inv_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    biharmonicDist G u v =
        Real.sqrt 2 * (G.ascLapEigenvalue ⟨1, Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩⟩)⁻¹ ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) ∨
        ∀ k ∈ sigmaTwo G,
          WithLp.toLp 2 (deltaVec u v) ∈ (lapEigenspace G (G.ascLapEigenvalue k))ᗮ := by
  classical
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  let iOne : Fin (Fintype.card V) := ⟨1, h1lt⟩
  let z := lapEigenbasis G
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun k ↦ 1 ≤ k.val
  have hone_pos : 0 < G.ascLapEigenvalue iOne := ascLapEigenvalue_pos_of_connected hconn le_rfl
  have hrhs_nn : 0 ≤ Real.sqrt 2 * (G.ascLapEigenvalue iOne)⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg 2) (inv_nonneg.mpr hone_pos.le)
  have hterm_le : ∀ k ∈ S,
      (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2 ≤
        (G.ascLapEigenvalue iOne)⁻¹ ^ 2 * (z k u - z k v) ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hinv : (G.ascLapEigenvalue k)⁻¹ ≤ (G.ascLapEigenvalue iOne)⁻¹ :=
      inv_anti₀ hone_pos (G.ascLapEigenvalue_mono hk1)
    have hsq : (G.ascLapEigenvalue k)⁻¹ ^ 2 ≤ (G.ascLapEigenvalue iOne)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (G.ascLapEigenvalue_nonneg k)) hinv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  constructor
  · intro heq
    right
    intro k hk
    have hk_mem := (mem_sigmaTwo_iff G h1lt k).mp hk
    rw [mem_orthogonal_lapEigenspace_iff_eigenbasis z (lapMatrix_mulVec_lapEigenbasis G)]
    intro m hm
    have hm_pos : 0 < G.ascLapEigenvalue m := by
      rw [hm]; exact hone_pos.trans hk_mem.2
    have hm_ge1 : 1 ≤ m.val :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        hm_pos.ne' ((ascLapEigenvalue_eq_zero_iff_of_connected hconn m).mpr h0)
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ge1⟩
    have hsq_eq : biharmonicDistSq G u v = 2 * (G.ascLapEigenvalue iOne)⁻¹ ^ 2 := by
      rw [← sq_biharmonicDist_eq_biharmonicDistSq, heq, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff_sum :
        ∑ j ∈ S,
          ((G.ascLapEigenvalue iOne)⁻¹ ^ 2 * (z j u - z j v) ^ 2 -
            (G.ascLapEigenvalue j)⁻¹ ^ 2 * (z j u - z j v) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_sub_lapEigenbasis G huv, mul_comm,
        ← biharmonicDistSq_eq_sum_lapEigenbasis hconn, hsq_eq, sub_self]
    have hdiff_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hterm_le j hj)).mp
        hdiff_sum m hm_mem
    have hinv_lt : (G.ascLapEigenvalue m)⁻¹ ^ 2 < (G.ascLapEigenvalue iOne)⁻¹ ^ 2 := by
      have hinv1 : (G.ascLapEigenvalue m)⁻¹ < (G.ascLapEigenvalue iOne)⁻¹ :=
        inv_strictAnti₀ hone_pos (hm ▸ hk_mem.2)
      have hnonneg : 0 ≤ (G.ascLapEigenvalue m)⁻¹ := inv_nonneg.mpr hm_pos.le
      nlinarith
    have hzm_sq : (z m u - z m v) ^ 2 = 0 := by
      have hfac : ((G.ascLapEigenvalue iOne)⁻¹ ^ 2 - (G.ascLapEigenvalue m)⁻¹ ^ 2) *
          (z m u - z m v) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hinv_lt.ne')
    have hzm : z m u - z m v = 0 := sq_eq_zero_iff.mp hzm_sq
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_deltaVec_right]
    exact hzm
  · rintro (hiso | horth)
    · rw [biharmonicDist_of_iso_completeGraph hiso huv,
        ascLapEigenvalue_eq_card_of_iso_completeGraph hiso le_rfl, div_eq_mul_inv]
    · have hsq_eq : biharmonicDistSq G u v = 2 * (G.ascLapEigenvalue iOne)⁻¹ ^ 2 := by
        rw [biharmonicDistSq_eq_sum_lapEigenbasis hconn]
        have hcongr :
            ∑ k ∈ S, (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2 =
              ∑ k ∈ S, (G.ascLapEigenvalue iOne)⁻¹ ^ 2 * (z k u - z k v) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
          rcases eq_or_lt_of_le (G.ascLapEigenvalue_mono (a := iOne) (b := k) hk1) with he | hlt
          · rw [he]
          · have hk2 : 2 ≤ k.val := by
              by_contra hk_lt
              have hk_eq : k = iOne := Fin.ext (by simp [iOne]; omega)
              rw [hk_eq] at hlt
              exact lt_irrefl _ hlt
            have hk_sig : k ∈ sigmaTwo G := (mem_sigmaTwo_iff G h1lt k).mpr ⟨hk2, hlt⟩
            have horth_k :=
              (mem_orthogonal_lapEigenspace_iff_eigenbasis z (lapMatrix_mulVec_lapEigenbasis G)
                (G.ascLapEigenvalue k) (WithLp.toLp 2 (deltaVec u v))).mp (horth k hk_sig) k rfl
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
              dotProduct_deltaVec_right] at horth_k
            rw [horth_k, zero_pow two_ne_zero, mul_zero, mul_zero]
        rw [hcongr, ← Finset.mul_sum, sum_sq_sub_lapEigenbasis G huv, mul_comm]
      rw [← sq_eq_sq₀ (biharmonicDist_nonneg G u v) hrhs_nn,
        sq_biharmonicDist_eq_biharmonicDistSq, hsq_eq, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Equality characterization for the lower spectral bound on biharmonic distance:
$d_B(u, v) = \sqrt{2} \lambda_n^{-1}$ holds if and only if $G \cong K_n$ or $\delta_{uv} \in
V_{\lambda_k}^\bot$ for every $k \in \sigma_n(G)$. -/
theorem biharmonicDist_eq_sqrt_two_mul_inv_last_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    biharmonicDist G u v =
        Real.sqrt 2 *
          (G.ascLapEigenvalue ⟨Fintype.card V - 1,
            Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos⟩)⁻¹ ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) ∨
        ∀ k ∈ sigmaMax G,
          WithLp.toLp 2 (deltaVec u v) ∈ (lapEigenspace G (G.ascLapEigenvalue k))ᗮ := by
  classical
  have h1lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt h1lt
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let z := lapEigenbasis G
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun k ↦ 1 ≤ k.val
  have hlast_pos : 0 < G.ascLapEigenvalue iLast :=
    ascLapEigenvalue_pos_of_connected hconn (by simp [iLast]; omega)
  have hrhs_nn : 0 ≤ Real.sqrt 2 * (G.ascLapEigenvalue iLast)⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg 2) (inv_nonneg.mpr hlast_pos.le)
  have hterm_le : ∀ k ∈ S,
      (G.ascLapEigenvalue iLast)⁻¹ ^ 2 * (z k u - z k v) ^ 2 ≤
        (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    have hk_pos : 0 < G.ascLapEigenvalue k := ascLapEigenvalue_pos_of_connected hconn hk1
    have hle : G.ascLapEigenvalue k ≤ G.ascLapEigenvalue iLast :=
      G.ascLapEigenvalue_mono (by change k.val ≤ Fintype.card V - 1; have := k.isLt; omega)
    have hinv : (G.ascLapEigenvalue iLast)⁻¹ ≤ (G.ascLapEigenvalue k)⁻¹ :=
      inv_anti₀ hk_pos hle
    have hsq : (G.ascLapEigenvalue iLast)⁻¹ ^ 2 ≤ (G.ascLapEigenvalue k)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hlast_pos.le) hinv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  constructor
  · intro heq
    right
    intro k hk
    have hk_mem := (mem_sigmaMax_iff G hpos k).mp hk
    have hk_pos : 0 < G.ascLapEigenvalue k := ascLapEigenvalue_pos_of_connected hconn hk_mem.1
    rw [mem_orthogonal_lapEigenspace_iff_eigenbasis z (lapMatrix_mulVec_lapEigenbasis G)]
    intro m hm
    have hm_pos : 0 < G.ascLapEigenvalue m := by rw [hm]; exact hk_pos
    have hm_ge1 : 1 ≤ m.val :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦
        hm_pos.ne' ((ascLapEigenvalue_eq_zero_iff_of_connected hconn m).mpr h0)
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_ge1⟩
    have hsq_eq : biharmonicDistSq G u v = 2 * (G.ascLapEigenvalue iLast)⁻¹ ^ 2 := by
      rw [← sq_biharmonicDist_eq_biharmonicDistSq, heq, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff_sum :
        ∑ j ∈ S,
          ((G.ascLapEigenvalue j)⁻¹ ^ 2 * (z j u - z j v) ^ 2 -
            (G.ascLapEigenvalue iLast)⁻¹ ^ 2 * (z j u - z j v) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← biharmonicDistSq_eq_sum_lapEigenbasis hconn, hsq_eq,
        ← Finset.mul_sum, sum_sq_sub_lapEigenbasis G huv, mul_comm, sub_self]
    have hdiff_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ sub_nonneg.mpr (hterm_le j hj)).mp
        hdiff_sum m hm_mem
    have hinv_lt : (G.ascLapEigenvalue iLast)⁻¹ ^ 2 < (G.ascLapEigenvalue m)⁻¹ ^ 2 := by
      have hinv1 : (G.ascLapEigenvalue iLast)⁻¹ < (G.ascLapEigenvalue m)⁻¹ :=
        inv_strictAnti₀ hm_pos (hm ▸ hk_mem.2.2)
      have hnonneg : 0 ≤ (G.ascLapEigenvalue iLast)⁻¹ := inv_nonneg.mpr hlast_pos.le
      nlinarith
    have hzm_sq : (z m u - z m v) ^ 2 = 0 := by
      have hfac : ((G.ascLapEigenvalue m)⁻¹ ^ 2 - (G.ascLapEigenvalue iLast)⁻¹ ^ 2) *
          (z m u - z m v) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hinv_lt.ne')
    have hzm : z m u - z m v = 0 := sq_eq_zero_iff.mp hzm_sq
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_deltaVec_right]
    exact hzm
  · rintro (hiso | horth)
    · have hle1 : 1 ≤ iLast.val := by simp [iLast]; omega
      rw [biharmonicDist_of_iso_completeGraph hiso huv,
        ascLapEigenvalue_eq_card_of_iso_completeGraph hiso hle1, div_eq_mul_inv]
    · have hsq_eq : biharmonicDistSq G u v = 2 * (G.ascLapEigenvalue iLast)⁻¹ ^ 2 := by
        rw [biharmonicDistSq_eq_sum_lapEigenbasis hconn]
        have hcongr :
            ∑ k ∈ S, (G.ascLapEigenvalue k)⁻¹ ^ 2 * (z k u - z k v) ^ 2 =
              ∑ k ∈ S, (G.ascLapEigenvalue iLast)⁻¹ ^ 2 * (z k u - z k v) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
          have hk_le : k ≤ iLast := by
            change k.val ≤ Fintype.card V - 1; have := k.isLt; omega
          rcases eq_or_lt_of_le (G.ascLapEigenvalue_mono hk_le) with he | hlt
          · rw [he]
          · have hk_lt : k.val + 1 < Fintype.card V := by
              by_contra hk_nlt
              have hk_eq : k = iLast := Fin.ext (by have := k.isLt; omega)
              rw [hk_eq] at hlt
              exact lt_irrefl _ hlt
            have hk_sig : k ∈ sigmaMax G := (mem_sigmaMax_iff G hpos k).mpr ⟨hk1, hk_lt, hlt⟩
            have horth_k :=
              (mem_orthogonal_lapEigenspace_iff_eigenbasis z (lapMatrix_mulVec_lapEigenbasis G)
                (G.ascLapEigenvalue k) (WithLp.toLp 2 (deltaVec u v))).mp (horth k hk_sig) k rfl
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
              dotProduct_deltaVec_right] at horth_k
            rw [horth_k, zero_pow two_ne_zero, mul_zero, mul_zero]
        rw [hcongr, ← Finset.mul_sum, sum_sq_sub_lapEigenbasis G huv, mul_comm]
      rw [← sq_eq_sq₀ (biharmonicDist_nonneg G u v) hrhs_nn,
        sq_biharmonicDist_eq_biharmonicDistSq, hsq_eq, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end SpectralBounds

/-! ### 3. Concrete Examples: $K_4^-$ (`diamondGraph`) and $W_5$ (`wheelGraph5`) -/

section ConcreteExamples

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simpa [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply] using
        congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- The diamond graph $K_4^-$ obtained from $K_4$ on `Fin 4` by deleting the edge `{1, 3}`, leaving
`0` and `2` as the two degree-3 vertices. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3)}

/-- Definitional unfolding of `diamondGraph`. -/
theorem diamondGraph_def :
    diamondGraph = (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(1, 3)} := by
  unfold diamondGraph; rfl

/-- Adjacency criterion in `diamondGraph`. -/
@[simp, grind =]
theorem diamondGraph_adj (i j : Fin 4) :
    diamondGraph.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s(1, 3) := by
  simp [diamondGraph_def]

private instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ s(i, j) ≠ s(1, 3)) (diamondGraph_adj i j).symm

/-- `diamondGraph` ($K_4^-$) is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 4, diamondGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `diamondGraph` ($K_4^-$) is not isomorphic to $K_4$. -/
theorem not_nonempty_iso_completeGraph_diamondGraph :
    ¬ Nonempty (diamondGraph ≃g SimpleGraph.completeGraph (Fin 4)) := by
  rintro ⟨e⟩
  have hne : (1 : Fin 4) ≠ 3 := by decide
  have h13 : diamondGraph.Adj 1 3 := (e.map_rel_iff (a := 1) (b := 3)).mp (e.injective.ne hne)
  simp [diamondGraph_adj] at h13

private lemma lapMatrix_diamondGraph :
    diamondGraph.lapMatrix ℝ =
      !![3, -1, -1, -1; -1, 2, -1, 0; -1, -1, 3, -1; -1, 0, -1, 2] := by
  have hdeg : ∀ v : Fin 4, (diamondGraph.degree v : ℝ) = ![3, 2, 3, 2] v := fun v ↦ by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_four]
    fin_cases v <;> simp [diamondGraph_adj] <;> norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hdeg,
      diamondGraph_adj]

/-- The ascending Laplacian eigenvalues of `diamondGraph` ($K_4^-$) are `0, 2, 4, 4`. -/
theorem ascLapEigenvalue_diamondGraph (k : Fin 4) :
    diamondGraph.ascLapEigenvalue k = ![0, 2, 4, 4] k := by
  let inv2 : ℝ := 1 / Real.sqrt 2
  have hinv2_sq : inv2 * inv2 = 1 / 2 := by
    dsimp only [inv2]
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  let Bvec : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j ↦
    match j with
    | 0 => WithLp.toLp 2 ![inv2, 0, -inv2, 0]
    | 1 => WithLp.toLp 2 ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
    | 2 => WithLp.toLp 2 ![0, inv2, 0, -inv2]
    | 3 => WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    fin_cases i <;> fin_cases j <;>
      simp [Bvec, dotProduct, Fin.sum_univ_four] <;> nlinarith [hinv2_sq]
  let B : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ j : Fin 4, B j = Bvec j := fun j ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]
  let lam : Fin 4 → ℝ := ![4, 4, 2, 0]
  have hBeig : ∀ j : Fin 4, diamondGraph.lapMatrix ℝ *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    rw [hBk j, lapMatrix_diamondGraph]
    fin_cases j <;> ext v <;> fin_cases v <;>
      simp [Bvec, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have heig0 : (diamondGraph.isHermitian_lapMatrix ℝ).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (diamondGraph.isHermitian_lapMatrix ℝ) B lam
      hlam_anti hBeig
  have hk_app := diamondGraph.ascLapEigenvalue_apply (k : Fin (Fintype.card (Fin 4)))
  rw [hk_app, heig0]
  fin_cases k <;> rfl

/-- In `diamondGraph`, $\sigma_4(K_4^-) = \{1\}$ (the index of eigenvalue `2` in 0-based `Fin 4`).
-/
theorem sigmaMax_diamondGraph : sigmaMax diamondGraph = {1} := by
  have h1 : diamondGraph.ascLapEigenvalue ⟨1, by decide⟩ = 2 := ascLapEigenvalue_diamondGraph 1
  have h2 : diamondGraph.ascLapEigenvalue ⟨2, by decide⟩ = 4 := ascLapEigenvalue_diamondGraph 2
  have h3 : diamondGraph.ascLapEigenvalue
      ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt (by decide) Nat.one_pos⟩ = 4 :=
    ascLapEigenvalue_diamondGraph 3
  ext k
  rw [mem_sigmaMax_iff diamondGraph (by decide)]
  fin_cases k
  · simp
  · rw [h1, h3]; simp [Fin.ext_iff]; norm_num
  · rw [h2, h3]; simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

/-- Any eigenvector $x \in V_2(K_4^-)$ satisfies $x_0 = 0$ and $x_2 = 0$. -/
theorem eq_zero_of_mem_lapEigenspace_diamondGraph {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ lapEigenspace diamondGraph 2) : x 0 = 0 ∧ x 2 = 0 := by
  have heig := (mem_lapEigenspace_iff diamondGraph).mp hx
  rw [lapMatrix_diamondGraph] at heig
  have h0 := congr_fun heig 0
  have h1 := congr_fun heig 1
  have h2 := congr_fun heig 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
  exact ⟨by linarith, by linarith⟩

/-- In `diamondGraph` ($K_4^-$), the biharmonic distance between the two degree-3 vertices `0` and
`2` is $\sqrt{2} / 4$. -/
theorem biharmonicDist_diamondGraph_zero_two :
    biharmonicDist diamondGraph 0 2 = Real.sqrt 2 / 4 := by
  have horth : ∀ k ∈ sigmaMax diamondGraph,
      WithLp.toLp 2 (deltaVec (0 : Fin 4) 2) ∈
        (lapEigenspace diamondGraph (diamondGraph.ascLapEigenvalue k))ᗮ := by
    intro k hk
    rw [sigmaMax_diamondGraph, Finset.mem_singleton] at hk
    subst hk
    have hlam : diamondGraph.ascLapEigenvalue 1 = 2 := ascLapEigenvalue_diamondGraph 1
    change WithLp.toLp 2 (deltaVec (0 : Fin 4) 2) ∈
      (lapEigenspace diamondGraph (diamondGraph.ascLapEigenvalue 1))ᗮ
    rw [hlam, Submodule.mem_orthogonal']
    intro x hx
    obtain ⟨hx0, hx2⟩ := eq_zero_of_mem_lapEigenspace_diamondGraph hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_deltaVec_right, hx0, hx2, sub_self]
  have hmain := (biharmonicDist_eq_sqrt_two_mul_inv_last_iff connected_diamondGraph
    (u := (0 : Fin 4)) (v := 2) (by decide)).mpr (Or.inr horth)
  have hlast : diamondGraph.ascLapEigenvalue ⟨Fintype.card (Fin 4) - 1,
      Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨(0 : Fin 4)⟩) Nat.one_pos⟩ = 4 :=
    ascLapEigenvalue_diamondGraph 3
  rw [hlast, ← div_eq_mul_inv] at hmain
  exact hmain

/-- The 5-vertex wheel graph $W_5$ on `Fin 5`: hub `0` adjacent to `1, 2, 3, 4` and rim 4-cycle
`1 ~ 2 ~ 3 ~ 4 ~ 1`, obtained by deleting the opposite rim diagonals `{1, 3}` and `{2, 4}` from
$K_5$. -/
def wheelGraph5 : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(1, 3), s(2, 4)}

/-- Definitional unfolding of `wheelGraph5`. -/
theorem wheelGraph5_def :
    wheelGraph5 = (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(1, 3), s(2, 4)} := by
  unfold wheelGraph5; rfl

/-- Adjacency criterion in `wheelGraph5`. -/
@[simp, grind =]
theorem wheelGraph5_adj (i j : Fin 5) :
    wheelGraph5.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s(1, 3) ∧ s(i, j) ≠ s(2, 4) := by
  simp [wheelGraph5_def, not_or]

private instance instDecidableRelWheelGraph5Adj : DecidableRel wheelGraph5.Adj :=
  fun i j ↦
    decidable_of_iff (i ≠ j ∧ s(i, j) ≠ s(1, 3) ∧ s(i, j) ≠ s(2, 4)) (wheelGraph5_adj i j).symm

/-- `wheelGraph5` ($W_5$) is connected. -/
theorem connected_wheelGraph5 : wheelGraph5.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 5, wheelGraph5.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `wheelGraph5` ($W_5$) is not isomorphic to $K_5$. -/
theorem not_nonempty_iso_completeGraph_wheelGraph5 :
    ¬ Nonempty (wheelGraph5 ≃g SimpleGraph.completeGraph (Fin 5)) := by
  rintro ⟨e⟩
  have hne : (1 : Fin 5) ≠ 3 := by decide
  have h13 : wheelGraph5.Adj 1 3 := (e.map_rel_iff (a := 1) (b := 3)).mp (e.injective.ne hne)
  simp [wheelGraph5_adj] at h13

private lemma lapMatrix_wheelGraph5 :
    wheelGraph5.lapMatrix ℝ =
      !![4, -1, -1, -1, -1;
         -1, 3, -1, 0, -1;
         -1, -1, 3, -1, 0;
         -1, 0, -1, 3, -1;
         -1, -1, 0, -1, 3] := by
  have hdeg : ∀ v : Fin 5, (wheelGraph5.degree v : ℝ) = ![4, 3, 3, 3, 3] v := fun v ↦ by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_five]
    fin_cases v <;> simp [wheelGraph5_adj] <;> norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hdeg,
      wheelGraph5_adj]

/-- The ascending Laplacian eigenvalues of `wheelGraph5` ($W_5$) are `0, 3, 3, 5, 5`. -/
theorem ascLapEigenvalue_wheelGraph5 (k : Fin 5) :
    wheelGraph5.ascLapEigenvalue k = ![0, 3, 3, 5, 5] k := by
  let inv2 : ℝ := 1 / Real.sqrt 2
  let inv5 : ℝ := 1 / Real.sqrt 5
  let inv20 : ℝ := 1 / Real.sqrt 20
  have hinv2_sq : inv2 * inv2 = 1 / 2 := by
    dsimp only [inv2]
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  have hinv5_sq : inv5 * inv5 = 1 / 5 := by
    dsimp only [inv5]
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  have hinv20_sq : inv20 * inv20 = 1 / 20 := by
    dsimp only [inv20]
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  let Bvec : Fin 5 → EuclideanSpace ℝ (Fin 5) := fun j ↦
    match j with
    | 0 => WithLp.toLp 2 ![0, 1 / 2, -1 / 2, 1 / 2, -1 / 2]
    | 1 => WithLp.toLp 2 ![4 * inv20, -inv20, -inv20, -inv20, -inv20]
    | 2 => WithLp.toLp 2 ![0, inv2, 0, -inv2, 0]
    | 3 => WithLp.toLp 2 ![0, 0, inv2, 0, -inv2]
    | 4 => WithLp.toLp 2 ![inv5, inv5, inv5, inv5, inv5]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    fin_cases i <;> fin_cases j <;>
      simp [Bvec, dotProduct, Fin.sum_univ_five] <;>
      nlinarith [hinv2_sq, hinv5_sq, hinv20_sq]
  let B : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ j : Fin 5, B j = Bvec j := fun j ↦ by
    dsimp [B]; rw [OrthonormalBasis.coe_mk]
  let lam : Fin 5 → ℝ := ![5, 5, 3, 3, 0]
  have hBeig : ∀ j : Fin 5, wheelGraph5.lapMatrix ℝ *ᵥ ⇑(B j) = lam j • ⇑(B j) := fun j ↦ by
    rw [hBk j, lapMatrix_wheelGraph5]
    fin_cases j <;> ext v <;> fin_cases v <;>
      simp [Bvec, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have heig0 : (wheelGraph5.isHermitian_lapMatrix ℝ).eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone (wheelGraph5.isHermitian_lapMatrix ℝ) B lam
      hlam_anti hBeig
  have hk_app := wheelGraph5.ascLapEigenvalue_apply (k : Fin (Fintype.card (Fin 5)))
  rw [hk_app, heig0]
  fin_cases k <;> rfl

/-- In `wheelGraph5`, $\sigma_2(W_5) = \{3, 4\}$ (the indices of eigenvalue `5` in 0-based
`Fin 5`). -/
theorem sigmaTwo_wheelGraph5 : sigmaTwo wheelGraph5 = {3, 4} := by
  have h1 : wheelGraph5.ascLapEigenvalue ⟨1, by decide⟩ = 3 := ascLapEigenvalue_wheelGraph5 1
  have h2 : wheelGraph5.ascLapEigenvalue ⟨2, by decide⟩ = 3 := ascLapEigenvalue_wheelGraph5 2
  have h3 : wheelGraph5.ascLapEigenvalue ⟨3, by decide⟩ = 5 := ascLapEigenvalue_wheelGraph5 3
  have h4 : wheelGraph5.ascLapEigenvalue ⟨4, by decide⟩ = 5 := ascLapEigenvalue_wheelGraph5 4
  ext k
  rw [mem_sigmaTwo_iff wheelGraph5 (by decide)]
  fin_cases k
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · rw [h1, h2]; simp [Fin.ext_iff]
  · rw [h1, h3]; simp [Fin.ext_iff]; norm_num
  · rw [h1, h4]; simp [Fin.ext_iff]; norm_num

/-- Any eigenvector $y \in V_5(W_5)$ satisfies $y_1 = y_3$. -/
theorem eq_of_mem_lapEigenspace_wheelGraph5 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ lapEigenspace wheelGraph5 5) : y 1 = y 3 := by
  have heig := (mem_lapEigenspace_iff wheelGraph5).mp hy
  rw [lapMatrix_wheelGraph5] at heig
  have h1 := congr_fun heig 1
  have h3 := congr_fun heig 3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h1 h3
  linarith

/-- In `wheelGraph5` ($W_5$), the biharmonic distance between the opposite rim vertices `1` and `3`
is $\sqrt{2} / 3$. -/
theorem biharmonicDist_wheelGraph5_one_three :
    biharmonicDist wheelGraph5 1 3 = Real.sqrt 2 / 3 := by
  have horth : ∀ k ∈ sigmaTwo wheelGraph5,
      WithLp.toLp 2 (deltaVec (1 : Fin 5) 3) ∈
        (lapEigenspace wheelGraph5 (wheelGraph5.ascLapEigenvalue k))ᗮ := by
    intro k hk
    rw [sigmaTwo_wheelGraph5, Finset.mem_insert, Finset.mem_singleton] at hk
    have hlam : wheelGraph5.ascLapEigenvalue k = 5 := by
      rcases hk with rfl | rfl
      · exact ascLapEigenvalue_wheelGraph5 3
      · exact ascLapEigenvalue_wheelGraph5 4
    rw [hlam, Submodule.mem_orthogonal']
    intro y hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_deltaVec_right, eq_of_mem_lapEigenspace_wheelGraph5 hy, sub_self]
  have hmain := (biharmonicDist_eq_sqrt_two_mul_inv_one_iff connected_wheelGraph5
    (u := (1 : Fin 5)) (v := 3) (by decide)).mpr (Or.inr horth)
  have hone : wheelGraph5.ascLapEigenvalue ⟨1,
      Fintype.one_lt_card_iff.mpr ⟨(1 : Fin 5), 3, by decide⟩⟩ = 3 :=
    ascLapEigenvalue_wheelGraph5 1
  rw [hone, ← div_eq_mul_inv] at hmain
  exact hmain

end ConcreteExamples

/-! ### 4. Determinant Characterization -/

section DeterminantCharacterization

/-- Squared biharmonic distance via any inner `{1}`-inverse $H$ of $L^2$:
$d_B^2(u, v) = \delta_{uv}^\top H \delta_{uv}$. -/
theorem biharmonicDistSq_eq_dotProduct_of_isInnerInverse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {H : Matrix V V ℝ}
    (hH : Matrix.IsInnerInverse ((G.lapMatrix ℝ) ^ 2) H) (u v : V) :
    (biharmonicDist G u v) ^ 2 = deltaVec u v ⬝ᵥ (H *ᵥ deltaVec u v) := by
  let z : V → ℝ := lapPseudoInvSq G *ᵥ deltaVec u v
  have hstep : (G.lapMatrix ℝ) ^ 2 *ᵥ z =
      G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ
        (G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ deltaVec u v))) := by
    calc
      (G.lapMatrix ℝ) ^ 2 *ᵥ z
        = ((G.lapMatrix ℝ * G.lapMatrix ℝ) *
            (lapPseudoInv G * lapPseudoInv G)) *ᵥ deltaVec u v := by
          dsimp only [z]
          rw [lapPseudoInvSq_eq_mul, sq, Matrix.mulVec_mulVec]
      _ = (G.lapMatrix ℝ * (G.lapMatrix ℝ * lapPseudoInv G) *
            lapPseudoInv G) *ᵥ deltaVec u v := by
          simp only [Matrix.mul_assoc]
      _ = (G.lapMatrix ℝ * (lapPseudoInv G * G.lapMatrix ℝ) *
            lapPseudoInv G) *ᵥ deltaVec u v := by
          rw [lapMatrix_mul_lapPseudoInv_comm G]
      _ = ((G.lapMatrix ℝ * lapPseudoInv G) *
            (G.lapMatrix ℝ * lapPseudoInv G)) *ᵥ deltaVec u v := by
          simp only [Matrix.mul_assoc]
      _ = (G.lapMatrix ℝ * lapPseudoInv G) *ᵥ
            ((G.lapMatrix ℝ * lapPseudoInv G) *ᵥ deltaVec u v) := by
          rw [← Matrix.mulVec_mulVec]
      _ = G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ
            (G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ deltaVec u v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hz : (G.lapMatrix ℝ) ^ 2 *ᵥ z = deltaVec u v := by
    rw [hstep, congrArg (fun x ↦ G.lapMatrix ℝ *ᵥ (lapPseudoInv G *ᵥ x))
      (lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v)]
    exact lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v
  have hL2_symm : ((G.lapMatrix ℝ) ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, (G.isSymm_lapMatrix ℝ).eq]
  rw [sq_biharmonicDist_eq_biharmonicDistSq, biharmonicDistSq_eq_dotProduct]
  change deltaVec u v ⬝ᵥ z = deltaVec u v ⬝ᵥ (H *ᵥ deltaVec u v)
  calc
    deltaVec u v ⬝ᵥ z = z ⬝ᵥ deltaVec u v := dotProduct_comm _ _
    _ = z ⬝ᵥ ((G.lapMatrix ℝ) ^ 2 *ᵥ z) := by rw [hz]
    _ = z ⬝ᵥ (((G.lapMatrix ℝ) ^ 2 * H * (G.lapMatrix ℝ) ^ 2) *ᵥ z) := by
        rw [hH.mul_mul_eq_self]
    _ = z ⬝ᵥ ((G.lapMatrix ℝ) ^ 2 *ᵥ (H *ᵥ ((G.lapMatrix ℝ) ^ 2 *ᵥ z))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ((G.lapMatrix ℝ) ^ 2 *ᵥ z) ⬝ᵥ (H *ᵥ ((G.lapMatrix ℝ) ^ 2 *ᵥ z)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL2_symm.eq, dotProduct_comm]
    _ = deltaVec u v ⬝ᵥ (H *ᵥ deltaVec u v) := by rw [hz]

private lemma det_submatrix_lapMatrix_sq_ne_of_linearOrder {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (((G.lapMatrix ℝ) ^ 2).submatrix (Subtype.val : {w : V // w ≠ v} → V) Subtype.val).det =
      (Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2 := by
  let L := G.lapMatrix ℝ
  let ψv : Fin (Fintype.card V - 1) ≃ {w : V // w ≠ v} :=
    Equiv.ofBijective
      (fun k ↦ ⟨SimpleGraph.eraseOrderEmb v k, SimpleGraph.eraseOrderEmb_ne v k⟩)
      ⟨fun _ _ h ↦ (SimpleGraph.eraseOrderEmb v).injective (by simpa using congrArg Subtype.val h),
        fun w ↦ by
          have hw : w.1 ∈ Finset.univ.image (SimpleGraph.eraseOrderEmb v) := by
            rw [SimpleGraph.image_eraseOrderEmb, Finset.mem_erase]
            exact ⟨w.2, Finset.mem_univ _⟩
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hw
          exact ⟨k, Subtype.ext hk⟩⟩
  have hψv : ∀ k, (ψv k).1 = SimpleGraph.eraseOrderEmb v k := fun _ ↦ rfl
  rw [← Matrix.det_submatrix_equiv_self ψv]
  have hsub_eq :
      (((L ^ 2).submatrix (Subtype.val : {w : V // w ≠ v} → V) Subtype.val).submatrix ψv ψv) =
        L.submatrix (SimpleGraph.eraseOrderEmb v) id *
          L.submatrix id (SimpleGraph.eraseOrderEmb v) := by
    ext i j
    simp [L, sq, Matrix.mul_apply, hψv]
  rw [hsub_eq, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
  have hnot_inj :
      ∑ f : Fin (Fintype.card V - 1) → V,
          (∏ i, (L.submatrix (SimpleGraph.eraseOrderEmb v) id) i (f i)) *
            ((L.submatrix id (SimpleGraph.eraseOrderEmb v)).submatrix f id).det =
        ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin (Fintype.card V - 1) → V) → Prop),
          (∏ i, (L.submatrix (SimpleGraph.eraseOrderEmb v) id) i (f i)) *
            ((L.submatrix id (SimpleGraph.eraseOrderEmb v)).submatrix f id).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf ↦ ?_).symm
    have hni : ¬ Function.Injective f := by simpa using hf
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hfeq, hij⟩ := hni
    rw [Matrix.det_zero_of_row_eq hij (by ext k; simp [hfeq]), mul_zero]
  rw [hnot_inj]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hmaps :
      ∀ f ∈ Finset.univ.filter (Function.Injective : (Fin (Fintype.card V - 1) → V) → Prop),
        ∃ w : V, Finset.univ.image f = Finset.univ.erase w := fun f hf ↦ by
    have hcard_img : (Finset.univ.image f).card = Fintype.card V - 1 := by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
        Fintype.card_fin]
    have hcard_sdiff : (Finset.univ \ Finset.univ.image f).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_img]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_sdiff
    refine ⟨w, ?_⟩
    ext x
    have hx : x ∈ Finset.univ \ Finset.univ.image f ↔ x = w := by rw [hw, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    simpa [not_not] using not_congr hx
  have hsdiff_ne : ∀ f : Fin (Fintype.card V - 1) → V,
      (Finset.univ \ Finset.univ.image f).Nonempty := fun f ↦ by
    refine Finset.card_pos.mp ?_
    have hle : (Finset.univ.image f).card ≤ Fintype.card V - 1 :=
      (Finset.card_image_le).trans (by simp)
    have hc : (Finset.univ \ Finset.univ.image f).card =
        Fintype.card V - (Finset.univ.image f).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  let hole : (Fin (Fintype.card V - 1) → V) → V := fun f ↦ Classical.choose (hsdiff_ne f)
  have hhole_eq :
      ∀ f ∈ Finset.univ.filter (Function.Injective : (Fin (Fintype.card V - 1) → V) → Prop),
        Finset.univ.image f = Finset.univ.erase (hole f) := fun f hf ↦ by
    obtain ⟨w, hw⟩ := hmaps f hf
    have hmem := Classical.choose_spec (hsdiff_ne f)
    change hole f ∈ Finset.univ \ Finset.univ.image f at hmem
    rw [Finset.mem_sdiff, hw, Finset.mem_erase] at hmem
    have : hole f = w := by by_contra hne; exact hmem.2 ⟨hne, Finset.mem_univ _⟩
    rw [this, hw]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hole) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hterm_w : ∀ w : V,
      (∑ f ∈ (Finset.univ.filter (Function.Injective :
            (Fin (Fintype.card V - 1) → V) → Prop)).filter (fun f ↦ hole f = w),
        (∏ i, (L.submatrix (SimpleGraph.eraseOrderEmb v) id) i (f i)) *
          ((L.submatrix id (SimpleGraph.eraseOrderEmb v)).submatrix f id).det) =
      (Nat.card G.SpanningTree : ℝ) ^ 2 := fun w ↦ by
    let ew := SimpleGraph.eraseOrderEmb w
    let ψw : Fin (Fintype.card V - 1) ≃ {x : V // x ≠ w} :=
      Equiv.ofBijective
        (fun k ↦ ⟨ew k, SimpleGraph.eraseOrderEmb_ne w k⟩)
        ⟨fun _ _ h ↦ ew.injective (by simpa using congrArg Subtype.val h), fun x ↦ by
          have hx : x.1 ∈ Finset.univ.image ew := by
            rw [SimpleGraph.image_eraseOrderEmb, Finset.mem_erase]
            exact ⟨x.2, Finset.mem_univ _⟩
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
          exact ⟨k, Subtype.ext hk⟩⟩
    have hbij :
        (∑ f ∈ (Finset.univ.filter (Function.Injective :
              (Fin (Fintype.card V - 1) → V) → Prop)).filter (fun f ↦ hole f = w),
            (∏ i, (L.submatrix (SimpleGraph.eraseOrderEmb v) id) i (f i)) *
              ((L.submatrix id (SimpleGraph.eraseOrderEmb v)).submatrix f id).det) =
          ∑ σ : Equiv.Perm (Fin (Fintype.card V - 1)),
            (∏ i, L (SimpleGraph.eraseOrderEmb v i) (ew (σ i))) *
              (L.submatrix (ew ∘ σ) (SimpleGraph.eraseOrderEmb v)).det := by
      symm
      refine Finset.sum_bij (fun σ _ ↦ ew ∘ σ) ?_ ?_ ?_ (fun σ _ ↦ ?_)
      · intro σ _
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ew.injective.comp σ.injective⟩, ?_⟩
        have himg : Finset.univ.image (ew ∘ σ) = Finset.univ.erase w := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
            Finset.mem_erase, ne_eq, and_true]
          refine ⟨by rintro ⟨i, rfl⟩; exact SimpleGraph.eraseOrderEmb_ne w (σ i), fun hx ↦ ?_⟩
          have hx' : x ∈ Finset.univ.image ew := by
            rw [SimpleGraph.image_eraseOrderEmb, Finset.mem_erase]
            exact ⟨hx, Finset.mem_univ _⟩
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx'
          exact ⟨σ.symm k, by simp [hk]⟩
        have himg2 := hhole_eq (ew ∘ σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ew.injective.comp σ.injective⟩)
        rw [himg] at himg2
        have hw_nmem : w ∉ Finset.univ.erase (hole (ew ∘ σ)) := by
          rw [← himg2]; exact Finset.notMem_erase w _
        by_contra hne
        exact hw_nmem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext fun i ↦ ew.injective (congrFun h i)
      · intro f hf
        have hf1 : f ∈ Finset.univ.filter
            (Function.Injective : (Fin (Fintype.card V - 1) → V) → Prop) :=
          (Finset.mem_filter.mp hf).1
        have hf2 : hole f = w := (Finset.mem_filter.mp hf).2
        have himg : Finset.univ.image f = Finset.univ.erase w := by
          rw [hhole_eq f hf1, hf2]
        let g : Fin (Fintype.card V - 1) → Fin (Fintype.card V - 1) := fun i ↦
          (ψw.symm ⟨f i, by
            have := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
            exact (Finset.mem_erase.mp this).1⟩)
        have hginj : Function.Injective g := fun i j hij ↦ by
          have := congrArg (fun k ↦ (ψw k).1) hij
          simp only [g, Equiv.apply_symm_apply] at this
          exact (Finset.mem_filter.mp hf1).2 this
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
          Finset.mem_univ _, funext fun i ↦ ?_⟩
        change ew (g i) = f i
        exact congrArg Subtype.val (ψw.apply_symm_apply ⟨f i, by
          have := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
          exact (Finset.mem_erase.mp this).1⟩)
      · rfl
    rw [hbij]
    have hperm : ∀ σ : Equiv.Perm (Fin (Fintype.card V - 1)),
        (∏ i, L (SimpleGraph.eraseOrderEmb v i) (ew (σ i))) *
          (L.submatrix (ew ∘ σ) (SimpleGraph.eraseOrderEmb v)).det =
        (L.submatrix ew (SimpleGraph.eraseOrderEmb v)).det *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i, L (SimpleGraph.eraseOrderEmb v i) (ew (σ i))) := fun σ ↦ by
      have hdet_perm :
          (L.submatrix (ew ∘ σ) (SimpleGraph.eraseOrderEmb v)).det =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (L.submatrix ew (SimpleGraph.eraseOrderEmb v)).det := by
        change ((L.submatrix ew (SimpleGraph.eraseOrderEmb v)).submatrix σ id).det = _
        rw [Matrix.det_permute]
      rw [hdet_perm]; ring
    simp_rw [hperm, ← Finset.mul_sum]
    have hdet_sum :
        (∑ σ : Equiv.Perm (Fin (Fintype.card V - 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i, L (SimpleGraph.eraseOrderEmb v i) (ew (σ i))) =
          (L.submatrix (SimpleGraph.eraseOrderEmb v) ew).det := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl
    have htrans :
        (L.submatrix ew (SimpleGraph.eraseOrderEmb v)).det =
          (L.submatrix (SimpleGraph.eraseOrderEmb v) ew).det := by
      rw [← Matrix.det_transpose]
      congr 1; ext i j
      exact (G.isSymm_lapMatrix ℝ).apply _ _
    rw [hdet_sum, htrans]
    have hcof := cofactor_lapMatrix_eq_card_spanningTree G v w
    have hsq_cof := congrArg (· ^ 2) hcof
    have hsign_sq : ((-1 : ℝ) ^ (SimpleGraph.ordRank v + SimpleGraph.ordRank w)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [mul_pow, hsign_sq, one_mul] at hsq_cof
    simpa [L, ew, sq] using hsq_cof
  rw [Finset.sum_congr rfl fun w _ ↦ hterm_w w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The $(n - 1) \times (n - 1)$ principal minor of $L^2$ obtained by deleting row and column
`v` equals $n \tau(G)^2$. -/
theorem det_submatrix_lapMatrix_sq_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (((G.lapMatrix ℝ) ^ 2).submatrix (Subtype.val : {w : V // w ≠ v} → V) Subtype.val).det =
      (Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2 := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  convert det_submatrix_lapMatrix_sq_ne_of_linearOrder G v

private lemma adjugate_submatrix_ne_eq_det_submatrix_ne_two {V : Type*} [Fintype V]
    [DecidableEq V] (M : Matrix V V ℝ) {u v : V} (huv : u ≠ v) :
    let ι := {w : V // w ≠ v}
    (M.submatrix (Subtype.val : ι → V) Subtype.val).adjugate ⟨u, huv⟩ ⟨u, huv⟩ =
      (M.submatrix (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det := by
  intro ι
  let C : Matrix ι ι ℝ := M.submatrix Subtype.val Subtype.val
  let u' : ι := ⟨u, huv⟩
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨u'⟩
  let k := Fintype.card ι - 1
  have hk : Fintype.card ι = k + 1 := by omega
  let e : ι ≃ Fin (k + 1) := (Fintype.equivFin ι).trans (finCongr hk)
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := C.submatrix e.symm e.symm
  have hadj : C.adjugate u' u' = A.adjugate (e u') (e u') := by
    simp [A]
  have hlap : A.adjugate (e u') (e u') =
      (A.submatrix (e u').succAbove (e u').succAbove).det := by
    rw [Matrix.adjugate_apply, Matrix.det_succ_row _ (e u'), Finset.sum_eq_single (e u')]
    · rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      have hsign : (-1 : ℝ) ^ ((e u').val + (e u').val) = 1 := by
        rw [← two_mul, pow_mul]; simp
      rw [hsign, one_mul]
      congr 1; ext i j
      exact congrFun (Matrix.updateRow_ne (Fin.succAbove_ne (e u') i)) ((e u').succAbove j)
    · intro j _ hj
      rw [Matrix.updateRow_self, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hadj, hlap]
  let p : Fin (k + 1) := e u'
  let ψ : Fin k ≃ {w : V // w ≠ u ∧ w ≠ v} :=
    { toFun := fun j ↦ ⟨(e.symm (p.succAbove j)).1,
        fun h ↦ Fin.succAbove_ne p j (by
          have he : e.symm (p.succAbove j) = u' := Subtype.ext h
          simpa [p] using congrArg e he),
        (e.symm (p.succAbove j)).2⟩
      invFun := fun w ↦
        (finSuccEquiv' p (e ⟨w.1, w.2.2⟩)).get (Option.isSome_iff_ne_none.mpr fun h ↦
          w.2.1 (by
            have he : e ⟨w.1, w.2.2⟩ = p := ((finSuccEquiv'_eq_none).mp h).symm
            exact congrArg Subtype.val (e.injective he)))
      left_inv := fun j ↦ by
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply, finSuccEquiv'_succAbove,
          Option.get_some]
      right_inv := fun w ↦ by
        apply Subtype.ext
        change (e.symm (p.succAbove ((finSuccEquiv' p (e ⟨w.1, w.2.2⟩)).get _))).1 = w.1
        have hsome : p.succAbove ((finSuccEquiv' p (e ⟨w.1, w.2.2⟩)).get
            (Option.isSome_iff_ne_none.mpr fun h ↦ w.2.1 (by
              have he : e ⟨w.1, w.2.2⟩ = p := ((finSuccEquiv'_eq_none).mp h).symm
              exact congrArg Subtype.val (e.injective he)))) = e ⟨w.1, w.2.2⟩ := by
          rw [← finSuccEquiv'_symm_some, Option.some_get, (finSuccEquiv' p).symm_apply_apply]
        rw [hsome, e.symm_apply_apply] }
  have hmat : A.submatrix p.succAbove p.succAbove =
      (M.submatrix (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).submatrix ψ ψ := rfl
  rw [show A.submatrix (e u').succAbove (e u').succAbove = A.submatrix p.succAbove p.succAbove
    from rfl, hmat, Matrix.det_submatrix_equiv_self ψ]

private lemma sum_subtype_ne_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (f : V → ℝ) :
    ∑ b : {w : V // w ≠ v}, f b.1 = ∑ x ∈ Finset.univ.erase v, f x :=
  Finset.sum_bij (fun b _ ↦ b.1) (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Determinant characterization of biharmonic distance: for any connected graph `G` with $n$
vertices and distinct vertices `u ≠ v`,
$d_B(u, v) = \sqrt{\det(L^2(u, v \mid u, v))} / (\sqrt{n} \tau(G))$. -/
theorem biharmonicDist_eq_sqrt_det_div_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    biharmonicDist G u v =
      Real.sqrt ((((G.lapMatrix ℝ) ^ 2).submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det) /
      (Real.sqrt (Fintype.card V) * (Nat.card G.SpanningTree : ℝ)) := by
  let L := G.lapMatrix ℝ
  let ι := {w : V // w ≠ v}
  let C : Matrix ι ι ℝ := (L ^ 2).submatrix Subtype.val Subtype.val
  have hC_det : C.det = (Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2 :=
    det_submatrix_lapMatrix_sq_ne v
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have htau_pos : (0 : ℝ) < (Nat.card G.SpanningTree : ℝ) :=
    Nat.cast_pos.mpr (card_spanningTree_pos_of_connected hconn)
  have hC_pos : 0 < C.det := by rw [hC_det]; positivity
  have hC_unit : IsUnit C.det := hC_pos.ne'.isUnit
  let H : Matrix V V ℝ := Matrix.of fun i j ↦
    if hi : i ≠ v then if hj : j ≠ v then C⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hL2_one : L ^ 2 *ᵥ (1 : V → ℝ) = 0 := by
    rw [sq, ← Matrix.mulVec_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, Matrix.mulVec_zero]
  have hmul_eq : ∀ x : V → ℝ, (L ^ 2 * H * L ^ 2) *ᵥ x = L ^ 2 *ᵥ x := fun x ↦ by
    let y : V → ℝ := x - x v • (1 : V → ℝ)
    have hy_v : y v = 0 := by simp [y]
    have hL2_xy : L ^ 2 *ᵥ x = L ^ 2 *ᵥ y := by
      simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hL2_one]
    let y' : ι → ℝ := fun w ↦ y w.1
    have hL2y_eq : ∀ a : V, (L ^ 2 *ᵥ y) a = ∑ b : ι, (L ^ 2) a b.1 * y' b := fun a ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hy_v,
        mul_zero, zero_add, ← sum_subtype_ne_eq_sum_erase v (fun b ↦ (L ^ 2) a b * y b)]
    have hL2y_sub : ∀ b : ι, (L ^ 2 *ᵥ y) b.1 = (C *ᵥ y') b := fun b ↦ by
      rw [hL2y_eq b.1]; rfl
    have hHL2y : H *ᵥ (L ^ 2 *ᵥ y) = y := by
      ext k
      by_cases hk : k = v
      · subst hk; simp [Matrix.mulVec, dotProduct, H, hy_v]
      · have hrow : (H *ᵥ (L ^ 2 *ᵥ y)) k = ∑ b : ι, C⁻¹ ⟨k, hk⟩ b * (C *ᵥ y') b := by
          rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          have hv0 : H k v * (L ^ 2 *ᵥ y) v = 0 := by simp [H]
          rw [hv0, zero_add, ← sum_subtype_ne_eq_sum_erase v (fun b ↦ H k b * (L ^ 2 *ᵥ y) b)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [H, Matrix.of_apply, hL2y_sub b]
          split_ifs with h1 h2
          · rfl
          · exact absurd b.2 h2
          · exact absurd hk h1
          · exact absurd hk h1
        rw [hrow, show (∑ b : ι, C⁻¹ ⟨k, hk⟩ b * (C *ᵥ y') b) = (C⁻¹ *ᵥ (C *ᵥ y')) ⟨k, hk⟩ from rfl,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC_unit, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL2_xy, hHL2y]
  have hH_inner : Matrix.IsInnerInverse (L ^ 2) H := by
    rw [Matrix.isInnerInverse_iff]
    refine Matrix.ext fun i j ↦ ?_
    simpa [Matrix.mulVec_single] using congr_fun (hmul_eq (Pi.single j 1)) i
  have hsq_dist := biharmonicDistSq_eq_dotProduct_of_isInnerInverse hconn hH_inner u v
  have hH_eval : deltaVec u v ⬝ᵥ (H *ᵥ deltaVec u v) = C⁻¹ ⟨u, huv⟩ ⟨u, huv⟩ := by
    rw [dotProduct_deltaVec_left]
    have hHv : (H *ᵥ deltaVec u v) v = 0 := by simp [Matrix.mulVec, dotProduct, H]
    have hHu : (H *ᵥ deltaVec u v) u = C⁻¹ ⟨u, huv⟩ ⟨u, huv⟩ := by
      rw [Matrix.mulVec]
      change (H u) ⬝ᵥ deltaVec u v = _
      rw [dotProduct_deltaVec_right]
      simp [H, huv]
    rw [hHu, hHv, sub_zero]
  have hinv_entry : C⁻¹ ⟨u, huv⟩ ⟨u, huv⟩ = C.adjugate ⟨u, huv⟩ ⟨u, huv⟩ / C.det := by
    rw [Matrix.nonsing_inv_apply C hC_unit, Matrix.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec, inv_mul_eq_div]
  have hminor : C.adjugate ⟨u, huv⟩ ⟨u, huv⟩ =
      (((G.lapMatrix ℝ) ^ 2).submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det :=
    adjugate_submatrix_ne_eq_det_submatrix_ne_two (L ^ 2) huv
  have hsq_final : (biharmonicDist G u v) ^ 2 =
      (((G.lapMatrix ℝ) ^ 2).submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det /
        ((Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2) := by
    rw [hsq_dist, hH_eval, hinv_entry, hminor, hC_det]
  have hdet_nn : 0 ≤ (((G.lapMatrix ℝ) ^ 2).submatrix
      (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det := by
    have : 0 ≤ (biharmonicDist G u v) ^ 2 *
        ((Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2) := by positivity
    have hmul : (((G.lapMatrix ℝ) ^ 2).submatrix
        (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det =
        (biharmonicDist G u v) ^ 2 *
          ((Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2) := by
      rw [hsq_final]; field_simp [hn_pos.ne', htau_pos.ne']
    linarith
  calc
    biharmonicDist G u v = Real.sqrt ((biharmonicDist G u v) ^ 2) :=
      (Real.sqrt_sq (biharmonicDist_nonneg G u v)).symm
    _ = Real.sqrt ((((G.lapMatrix ℝ) ^ 2).submatrix
          (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det /
          ((Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2)) := by
        rw [hsq_final]
    _ = Real.sqrt ((((G.lapMatrix ℝ) ^ 2).submatrix
          (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det) /
          Real.sqrt ((Fintype.card V : ℝ) * (Nat.card G.SpanningTree : ℝ) ^ 2) :=
        Real.sqrt_div hdet_nn _
    _ = Real.sqrt ((((G.lapMatrix ℝ) ^ 2).submatrix
          (Subtype.val : {w : V // w ≠ u ∧ w ≠ v} → V) Subtype.val).det) /
          (Real.sqrt (Fintype.card V) * (Nat.card G.SpanningTree : ℝ)) := by
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq htau_pos.le]

end DeterminantCharacterization

/-! ### 5. System of Linear Equations Characterization -/

section LinearSystemCharacterization

private lemma dotProduct_lapPseudoInv_deltaVec_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    (lapPseudoInv G *ᵥ deltaVec u v) ⬝ᵥ (1 : V → ℝ) = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_lapPseudoInv G).eq, lapPseudoInv_mulVec_one, zero_dotProduct]

private lemma norm_sq_add_const_of_dotProduct_one_eq_zero {V : Type*} [Fintype V]
    {f₀ : V → ℝ} (hf₀ : f₀ ⬝ᵥ (1 : V → ℝ) = 0) (c : ℝ) :
    (f₀ + c • (1 : V → ℝ)) ⬝ᵥ (f₀ + c • (1 : V → ℝ)) =
      f₀ ⬝ᵥ f₀ + c ^ 2 * (Fintype.card V : ℝ) := by
  have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) := by simp [dotProduct]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (1 : V → ℝ) f₀, hf₀, mul_zero, add_zero, zero_add, h11]
  ring

/-- Any minimum-Euclidean-norm solution of $L x = \delta_{uv}$ on a connected graph `G` equals
$L^+ \delta_{uv}$. -/
theorem minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (u v : V) {f : V → ℝ}
    (hf : G.lapMatrix ℝ *ᵥ f = deltaVec u v)
    (hmin : ∀ g : V → ℝ, G.lapMatrix ℝ *ᵥ g = deltaVec u v →
      Real.sqrt (f ⬝ᵥ f) ≤ Real.sqrt (g ⬝ᵥ g)) :
    f = lapPseudoInv G *ᵥ deltaVec u v := by
  let f₀ := lapPseudoInv G *ᵥ deltaVec u v
  have hf₀_sol : G.lapMatrix ℝ *ᵥ f₀ = deltaVec u v :=
    lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v
  have hker : G.lapMatrix ℝ *ᵥ (f - f₀) = 0 := by
    rw [Matrix.mulVec_sub, hf, hf₀_sol, sub_self]
  have hconst : ∀ w : V, f w - f₀ w = f u - f₀ u := fun w ↦
    (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) w u (hconn w u)
  let c : ℝ := f u - f₀ u
  have hf_eq : f = f₀ + c • (1 : V → ℝ) := by
    ext w
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, c]
    linarith [hconst w]
  have hf_le := hmin f₀ hf₀_sol
  have hf₀_nn : 0 ≤ f₀ ⬝ᵥ f₀ := by
    simpa [dotProduct] using Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (f₀ x)
  have hsq_le : f ⬝ᵥ f ≤ f₀ ⬝ᵥ f₀ := by
    rw [← Real.sqrt_le_sqrt_iff hf₀_nn]
    exact hf_le
  rw [hf_eq, norm_sq_add_const_of_dotProduct_one_eq_zero
    (dotProduct_lapPseudoInv_deltaVec_one G u v) c] at hsq_le
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩)
  have hc2 : c ^ 2 * (Fintype.card V : ℝ) ≤ 0 := by linarith
  have hc_sq_le : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hc2 hn_pos
  have hc0 : c = 0 := sq_eq_zero_iff.mp (le_antisymm hc_sq_le (sq_nonneg c))
  rw [hf_eq, hc0, zero_smul, add_zero]

/-- Minimum-norm linear system characterization of biharmonic distance: if `f` is a minimum-norm
solution of $L x = \delta_{uv}$ on a connected graph `G`, then $d_B(u, v) = \|f\|_2$. -/
theorem biharmonicDist_eq_norm_of_minNorm_solution {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (u v : V) {f : V → ℝ}
    (hf : G.lapMatrix ℝ *ᵥ f = deltaVec u v)
    (hmin : ∀ g : V → ℝ, G.lapMatrix ℝ *ᵥ g = deltaVec u v →
      Real.sqrt (f ⬝ᵥ f) ≤ Real.sqrt (g ⬝ᵥ g)) :
    biharmonicDist G u v = Real.sqrt (f ⬝ᵥ f) := by
  have hf_eq := minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec hconn u v hf hmin
  rw [biharmonicDist_eq_norm, ← hf_eq, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt ?_
  simp [dotProduct, sq, Real.norm_eq_abs]

/-- `EuclideanSpace` norm variant of the minimum-norm linear system characterization of biharmonic
distance. -/
theorem biharmonicDist_eq_euclideanNorm_of_minNorm_solution {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (u v : V) {f : V → ℝ}
    (hf : G.lapMatrix ℝ *ᵥ f = deltaVec u v)
    (hmin : ∀ g : V → ℝ, G.lapMatrix ℝ *ᵥ g = deltaVec u v →
      ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 g‖) :
    biharmonicDist G u v = ‖WithLp.toLp 2 f‖ := by
  have hnorm_eq : ∀ h : V → ℝ, ‖WithLp.toLp 2 h‖ = Real.sqrt (h ⬝ᵥ h) := fun h ↦ by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    simp [dotProduct, sq, Real.norm_eq_abs]
  rw [hnorm_eq f]
  exact biharmonicDist_eq_norm_of_minNorm_solution hconn u v hf fun g hg ↦ by
    simpa [hnorm_eq] using hmin g hg

/-- Existence and uniqueness of the minimum-norm solution of $L x = \delta_{uv}$ on a connected
graph `G`. -/
theorem existsUnique_minNorm_lapMatrix_deltaVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (u v : V) :
    ∃! f : V → ℝ, G.lapMatrix ℝ *ᵥ f = deltaVec u v ∧
      ∀ g : V → ℝ, G.lapMatrix ℝ *ᵥ g = deltaVec u v →
        Real.sqrt (f ⬝ᵥ f) ≤ Real.sqrt (g ⬝ᵥ g) := by
  let f₀ := lapPseudoInv G *ᵥ deltaVec u v
  refine ⟨f₀, ⟨lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v, fun g hg ↦ ?_⟩,
    fun f ⟨hf, hmin⟩ ↦ minNorm_solution_eq_lapPseudoInv_mulVec_deltaVec hconn u v hf hmin⟩
  have hf₀_sol : G.lapMatrix ℝ *ᵥ f₀ = deltaVec u v :=
    lapMatrix_mulVec_lapPseudoInv_deltaVec hconn u v
  have hker : G.lapMatrix ℝ *ᵥ (g - f₀) = 0 := by
    rw [Matrix.mulVec_sub, hg, hf₀_sol, sub_self]
  have hconst : ∀ w : V, g w - f₀ w = g u - f₀ u := fun w ↦
    (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) w u (hconn w u)
  let c : ℝ := g u - f₀ u
  have hg_eq : g = f₀ + c • (1 : V → ℝ) := by
    ext w
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, c]
    linarith [hconst w]
  refine Real.sqrt_le_sqrt ?_
  rw [hg_eq, norm_sq_add_const_of_dotProduct_one_eq_zero
    (dotProduct_lapPseudoInv_deltaVec_one G u v) c]
  have hn_nn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg c]

end LinearSystemCharacterization

end Papers.arxiv_2110_02656
