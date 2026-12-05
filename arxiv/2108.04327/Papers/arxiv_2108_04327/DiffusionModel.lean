module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Mikula, Michal Kollar, Aneta A.
   Ozvat, Martin Ambroz, Lucia Cahojova, Ivan Jarolimek, Jozef Sibik, Maria Sibikova, "Natural
   Numerical Networks for Natura 2000 habitats classification by satellite images",
   arXiv:2108.04327, https://arxiv.org/abs/2108.04327. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Natural Numerical Networks: Graph Diffusion Model and Semi-Implicit Solvability

This module formalizes Section 2 (mathematical model and numerical discretization) of Mikula et
al., *Natural Numerical Networks for Natura 2000 habitats classification by satellite images*
(`arXiv:2108.04327`).

## Main declarations

- **Complete graph, feature vectors, and diffusion coefficients**:
  `completeGraph`, `connected_completeGraph`, `edgeDiffVec`, `edgeLength`,
  `edgeLength_sq_eq_sum`, `isotropicDiffusionCoeff`, `anisotropicDiffusionCoeff`,
  `anisotropicDiffusionCoeff_const_eq_isotropic`, `thresholdedDiffusionCoeff`,
  `thresholdedDiffusionCoeff_eq_zero_iff`, `fbdSwitch`, `newcomerDiffusionCoeff`, and
  `WeightedGraph.IsGraphWeight` certificates in the forward regime.
- **Continuous graph diffusion ODE/PDE**:
  `stateCoord`, `stateVertex`, `stateSlice`, `isotropicVectorField`,
  `norm_inv_add_sq_smul_sub_le`, `lipschitzWith_isotropicVectorField`, `isotropicFlow`,
  `hasDerivAt_stateCoord_isotropicFlow`, `eq_isotropicFlow_of_coord_pde`,
  `sum_stateCoord_isotropicFlow` (mass conservation), and `norm_isotropicFlow_le`
  ($\ell^2$ energy dissipation).
- **Discrete flux balance and semi-implicit forward-mode step**:
  `diffusionFlux`, `sum_diffusionFlux_eq_graphLaplacian`, `weightedVertexLaplacian`,
  `weightedVertexLaplacian_one`, `semiImplicitMatrix`,
  `semiImplicitMatrix_mulVec_eq_resolventLeftCLM`, `semiImplicitMatrix_mulVec_eq_iff_fdStep`,
  `semiImplicitForwardStep`, `existsUnique_semiImplicitForwardStep`,
  `semiImplicitForwardStep_unitBox_invariant`, `sum_stateCoord_semiImplicitForwardStep`,
  `norm_semiImplicitForwardStep_le`, `abs_semiImplicitForwardStep_le_sup`.
- **Signed forward-backward solvability and Ostrowski--Reich SOR convergence**:
  `rowDomMargin_semiImplicitMatrix_eq`, `isStrictlyRowDiagDominant_semiImplicitMatrix`,
  `det_ne_zero_semiImplicitMatrix`, `isUnit_semiImplicitMatrix`,
  `mulVec_bijective_semiImplicitMatrix`, `norm_inv_mulVec_semiImplicitMatrix_le`,
  `isHermitian_semiImplicitMatrix`, `posDef_semiImplicitMatrix`,
  `spectralRadius_sorMatrix_semiImplicitMatrix_lt_one`,
  `spectralRadius_sorMatrix_fbd_lt_one`, and `spectralRadius_sorMatrix_newcomer_lt_one`.
- **Nontrivial and sharpness witnesses**:
  `exists_fin4_twoCluster_fbd_sor_witness`, `fin2_backward_sharpness_det_zero`,
  `fin2_backward_sharpness_not_posDef`, and `exists_fin2_backward_sharpness_witness`.

## Source correspondence

- `` and ``:
  `isotropicVectorField`, `isotropicFlow`, `hasDerivAt_stateCoord_isotropicFlow`,
  `eq_isotropicFlow_of_coord_pde`.
- ``: `isotropicDiffusionCoeff`.
- ``: `anisotropicDiffusionCoeff`.
- ``: `thresholdedDiffusionCoeff`, `thresholdedDiffusionCoeff_eq_zero_iff`.
- ``, ``, ``:
  `diffusionFlux`, `sum_diffusionFlux_eq_graphLaplacian`, `weightedVertexLaplacian`,
  `weightedVertexLaplacian_one`.
- ``, ``, ``:
  `semiImplicitMatrix`, `semiImplicitMatrix_mulVec_eq_iff_fdStep`, `semiImplicitForwardStep`.
- ``, ``, ``:
  `fbdSwitch`, `newcomerDiffusionCoeff`, `spectralRadius_sorMatrix_fbd_lt_one`,
  `spectralRadius_sorMatrix_newcomer_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2108_04327

/-! ### Graph Topology, Feature Space, and Diffusion Coefficients -/

section GraphAndFeatures

/-- The complete undirected graph $G = (V, E)$ on a vertex set $V$. -/
def completeGraph (V : Type*) : SimpleGraph V := (⊤ : SimpleGraph V)
lemma completeGraph_def (V : Type*) : completeGraph V = (⊤ : SimpleGraph V) := rfl
@[simp, grind =] lemma completeGraph_adj (V : Type*) (v u : V) :
    (completeGraph V).Adj v u ↔ v ≠ u := SimpleGraph.top_adj v u
/-- Every complete graph on a nonempty vertex set is connected. -/
theorem connected_completeGraph (V : Type*) [Nonempty V] : (completeGraph V).Connected := by
  rw [completeGraph_def]; exact SimpleGraph.connected_top

/-- The feature difference vector $l(e) = X(u) - X(v) \in \mathbb{R}^k$ along an edge from
$v$ to $u$. -/
def edgeDiffVec {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    EuclideanSpace ℝ (Fin k) := x u - x v
lemma edgeDiffVec_def {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeDiffVec x v u = x u - x v := rfl
@[simp, grind =] lemma edgeDiffVec_apply {V : Type*} {k : ℕ}
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) (i : Fin k) :
    edgeDiffVec x v u i = x u i - x v i := rfl
@[simp] lemma edgeDiffVec_self {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v : V) :
    edgeDiffVec x v v = 0 := by simp [edgeDiffVec_def]
lemma edgeDiffVec_swap {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeDiffVec x u v = -edgeDiffVec x v u := by simp [edgeDiffVec_def]

/-- The Euclidean edge length $L(\{v, u\}) = \|X(u) - X(v)\|_2$ in $\mathbb{R}^k$. -/
noncomputable def edgeLength {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k))
    (v u : V) : ℝ := ‖edgeDiffVec x v u‖
lemma edgeLength_def {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeLength x v u = ‖edgeDiffVec x v u‖ := rfl
lemma edgeLength_eq_dist {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeLength x v u = dist (x u) (x v) := by rw [edgeLength_def, edgeDiffVec_def, dist_eq_norm]
lemma edgeLength_nonneg {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    0 ≤ edgeLength x v u := norm_nonneg _
@[simp] lemma edgeLength_self {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v : V) :
    edgeLength x v v = 0 := by simp [edgeLength_def]
lemma edgeLength_symm {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeLength x v u = edgeLength x u v := by
  rw [edgeLength_def, edgeDiffVec_swap, norm_neg, ← edgeLength_def]
/-- Squared Euclidean edge length equals the coordinatewise sum of squared differences. -/
theorem edgeLength_sq_eq_sum {V : Type*} {k : ℕ} (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    edgeLength x v u ^ 2 = ∑ i : Fin k, (x u i - x v i) ^ 2 := by
  rw [edgeLength_def, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, edgeDiffVec_apply]

end GraphAndFeatures

section DiffusionCoefficients

variable {V α : Type*} {k : ℕ}

/-- Isotropic Perona--Malik graph diffusion coefficient
$g(v, u) = \varepsilon(v, u) / (1 + K \|X(u) - X(v)\|^2)$ for $v \ne u$, and $0$ on $v = u$. -/
noncomputable def isotropicDiffusionCoeff (eps : V → V → ℝ) (K : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) : ℝ := by
  classical exact if v = u then 0 else eps v u / (1 + K * ‖x u - x v‖ ^ 2)
lemma isotropicDiffusionCoeff_def (eps : V → V → ℝ) (K : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    isotropicDiffusionCoeff eps K x v u =
      by classical exact if v = u then 0 else eps v u / (1 + K * ‖x u - x v‖ ^ 2) := rfl
@[simp, grind =] lemma isotropicDiffusionCoeff_self (eps : V → V → ℝ) (K : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v : V) : isotropicDiffusionCoeff eps K x v v = 0 := by
  classical simp [isotropicDiffusionCoeff_def]
@[simp, grind =] lemma isotropicDiffusionCoeff_of_ne (eps : V → V → ℝ) (K : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (hvu : v ≠ u) :
    isotropicDiffusionCoeff eps K x v u = eps v u / (1 + K * ‖x u - x v‖ ^ 2) := by
  classical simp [isotropicDiffusionCoeff_def, hvu]
lemma isotropicDiffusionCoeff_eq_div_edgeLength (eps : V → V → ℝ) (K : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (hvu : v ≠ u) :
    isotropicDiffusionCoeff eps K x v u = eps v u / (1 + K * edgeLength x v u ^ 2) := by
  rw [isotropicDiffusionCoeff_of_ne eps K x hvu, edgeLength_def, edgeDiffVec_def]

/-- Symmetry of `isotropicDiffusionCoeff` when `eps` is symmetric. -/
theorem isotropicDiffusionCoeff_symm {eps : V → V → ℝ} (heps : ∀ v u, eps v u = eps u v)
    (K : ℝ) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    isotropicDiffusionCoeff eps K x v u = isotropicDiffusionCoeff eps K x u v := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu, isotropicDiffusionCoeff_of_ne _ _ _ (Ne.symm hvu),
      heps v u, norm_sub_rev]

private lemma one_add_mul_sq_ge_one {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : 1 ≤ 1 + K * r ^ 2 :=
  le_add_of_nonneg_right (mul_nonneg hK (sq_nonneg r))

/-- Nonnegativity of `isotropicDiffusionCoeff` for `0 ≤ eps v u` and `0 ≤ K`. -/
theorem isotropicDiffusionCoeff_nonneg {eps : V → V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : 0 ≤ eps v u) :
    0 ≤ isotropicDiffusionCoeff eps K x v u := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu]
    exact div_nonneg heps (by linarith [one_add_mul_sq_ge_one hK ‖x u - x v‖])

/-- Upper bound `isotropicDiffusionCoeff eps K x v u ≤ eps v u` for `0 ≤ eps v u` and `0 ≤ K`. -/
theorem isotropicDiffusionCoeff_le {eps : V → V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : 0 ≤ eps v u) :
    isotropicDiffusionCoeff eps K x v u ≤ eps v u := by
  by_cases hvu : v = u; · subst hvu; simp [heps]
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu]
    exact div_le_self heps (one_add_mul_sq_ge_one hK ‖x u - x v‖)

/-- Lower bound `eps v u ≤ isotropicDiffusionCoeff eps K x v u` for `eps v u ≤ 0` and `0 ≤ K`. -/
theorem le_isotropicDiffusionCoeff {eps : V → V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : eps v u ≤ 0) :
    eps v u ≤ isotropicDiffusionCoeff eps K x v u := by
  by_cases hvu : v = u; · subst hvu; simp [heps]
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu,
      le_div_iff₀ (by linarith [one_add_mul_sq_ge_one hK ‖x u - x v‖])]
    nlinarith [one_add_mul_sq_ge_one hK ‖x u - x v‖]

/-- On a finite vertex set, `isotropicDiffusionCoeff` forms a `WeightedGraph.IsGraphWeight`
whenever `eps` is nonnegative off the diagonal and symmetric and `0 ≤ K`. -/
theorem isGraphWeight_isotropicDiffusionCoeff [Finite V] {eps : V → V → ℝ}
    (hnonneg : ∀ v u, v ≠ u → 0 ≤ eps v u) (hsymm : ∀ v u, eps v u = eps u v) {K : ℝ}
    (hK : 0 ≤ K) (x : V → EuclideanSpace ℝ (Fin k)) :
    WeightedGraph.IsGraphWeight (isotropicDiffusionCoeff eps K x) :=
  (WeightedGraph.isGraphWeight_finite_iff _).mpr ⟨fun v u ↦ by
    by_cases hvu : v = u; · subst hvu; simp
    · exact isotropicDiffusionCoeff_nonneg hK x (hnonneg v u hvu),
    isotropicDiffusionCoeff_symm hsymm K x, isotropicDiffusionCoeff_self eps K x⟩

/-- When `0 < eps v u` on distinct pairs and `0 ≤ K`, the support graph of
`isotropicDiffusionCoeff eps K x` is `completeGraph V`. -/
theorem supportGraph_isotropicDiffusionCoeff_eq_completeGraph [Finite V] {eps : V → V → ℝ}
    (hpos : ∀ v u, v ≠ u → 0 < eps v u) (hsymm : ∀ v u, eps v u = eps u v) {K : ℝ}
    (hK : 0 ≤ K) (x : V → EuclideanSpace ℝ (Fin k)) :
    WeightedGraph.supportGraph (isotropicDiffusionCoeff eps K x)
      (isGraphWeight_isotropicDiffusionCoeff (fun v u h ↦ (hpos v u h).le) hsymm hK x) =
      completeGraph V := by
  ext v u; rw [WeightedGraph.supportGraph_adj, completeGraph_adj]
  by_cases hvu : v = u; · subst hvu; simp
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu]
    have hden : 0 < 1 + K * ‖x u - x v‖ ^ 2 := by
      linarith [one_add_mul_sq_ge_one hK ‖x u - x v‖]
    simp [hvu, div_pos (hpos v u hvu) hden]

/-- Anisotropic coordinate-weighted Perona--Malik graph diffusion coefficient
$g(v, u) = \varepsilon(v, u) / (1 + \sum_{i=1}^k K_i (x_i(u) - x_i(v))^2)$ for $v \ne u$, and
$0$ on $v = u$. -/
noncomputable def anisotropicDiffusionCoeff (eps : V → V → ℝ) (K : Fin k → ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) : ℝ := by
  classical exact if v = u then 0 else eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2)
lemma anisotropicDiffusionCoeff_def (eps : V → V → ℝ) (K : Fin k → ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    anisotropicDiffusionCoeff eps K x v u = by
      classical exact if v = u then 0 else eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) :=
  rfl
@[simp, grind =] lemma anisotropicDiffusionCoeff_self (eps : V → V → ℝ) (K : Fin k → ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v : V) : anisotropicDiffusionCoeff eps K x v v = 0 := by
  classical simp [anisotropicDiffusionCoeff_def]
@[simp, grind =] lemma anisotropicDiffusionCoeff_of_ne (eps : V → V → ℝ) (K : Fin k → ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (hvu : v ≠ u) :
    anisotropicDiffusionCoeff eps K x v u =
      eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) := by
  classical simp [anisotropicDiffusionCoeff_def, hvu]

/-- When all coordinate weights equal $K_0$, `anisotropicDiffusionCoeff` reduces to
`isotropicDiffusionCoeff`. -/
theorem anisotropicDiffusionCoeff_const_eq_isotropic (eps : V → V → ℝ) (K₀ : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    anisotropicDiffusionCoeff eps (fun _ ↦ K₀) x v u = isotropicDiffusionCoeff eps K₀ x v u := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [anisotropicDiffusionCoeff_of_ne _ _ _ hvu, isotropicDiffusionCoeff_of_ne _ _ _ hvu,
      show ∑ i : Fin k, K₀ * (x u i - x v i) ^ 2 = K₀ * ‖x u - x v‖ ^ 2 by
        rw [← Finset.mul_sum, ← edgeDiffVec_def, ← edgeLength_sq_eq_sum, edgeLength_def,
          edgeDiffVec_def]]

/-- Symmetry of `anisotropicDiffusionCoeff` when `eps` is symmetric. -/
theorem anisotropicDiffusionCoeff_symm {eps : V → V → ℝ} (heps : ∀ v u, eps v u = eps u v)
    (K : Fin k → ℝ) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    anisotropicDiffusionCoeff eps K x v u = anisotropicDiffusionCoeff eps K x u v := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [anisotropicDiffusionCoeff_of_ne _ _ _ hvu,
      anisotropicDiffusionCoeff_of_ne _ _ _ (Ne.symm hvu), heps v u]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma one_add_sum_aniso_ge_one {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    1 ≤ 1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK i) (sq_nonneg _))

/-- Nonnegativity of `anisotropicDiffusionCoeff` when `0 ≤ eps v u` and `∀ i, 0 ≤ K i`. -/
theorem anisotropicDiffusionCoeff_nonneg {eps : V → V → ℝ} {K : Fin k → ℝ}
    (hK : ∀ i, 0 ≤ K i) (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : 0 ≤ eps v u) :
    0 ≤ anisotropicDiffusionCoeff eps K x v u := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [anisotropicDiffusionCoeff_of_ne _ _ _ hvu]
    exact div_nonneg heps (by linarith [one_add_sum_aniso_ge_one hK x v u])

/-- Upper bound `anisotropicDiffusionCoeff eps K x v u ≤ eps v u` for `0 ≤ eps v u` and
`∀ i, 0 ≤ K i`. -/
theorem anisotropicDiffusionCoeff_le {eps : V → V → ℝ} {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : 0 ≤ eps v u) :
    anisotropicDiffusionCoeff eps K x v u ≤ eps v u := by
  by_cases hvu : v = u; · subst hvu; simp [heps]
  · rw [anisotropicDiffusionCoeff_of_ne _ _ _ hvu]
    exact div_le_self heps (one_add_sum_aniso_ge_one hK x v u)

/-- Lower bound `eps v u ≤ anisotropicDiffusionCoeff eps K x v u` for `eps v u ≤ 0` and
`∀ i, 0 ≤ K i`. -/
theorem le_anisotropicDiffusionCoeff {eps : V → V → ℝ} {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i)
    (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (heps : eps v u ≤ 0) :
    eps v u ≤ anisotropicDiffusionCoeff eps K x v u := by
  by_cases hvu : v = u; · subst hvu; simp [heps]
  · rw [anisotropicDiffusionCoeff_of_ne _ _ _ hvu,
      le_div_iff₀ (by linarith [one_add_sum_aniso_ge_one hK x v u])]
    nlinarith [one_add_sum_aniso_ge_one hK x v u]

/-- On a finite vertex set, `anisotropicDiffusionCoeff` forms a `WeightedGraph.IsGraphWeight`
when `eps` is nonnegative and symmetric and `∀ i, 0 ≤ K i`. -/
theorem isGraphWeight_anisotropicDiffusionCoeff [Finite V] {eps : V → V → ℝ}
    (hnonneg : ∀ v u, 0 ≤ eps v u) (hsymm : ∀ v u, eps v u = eps u v) {K : Fin k → ℝ}
    (hK : ∀ i, 0 ≤ K i) (x : V → EuclideanSpace ℝ (Fin k)) :
    WeightedGraph.IsGraphWeight (anisotropicDiffusionCoeff eps K x) :=
  (WeightedGraph.isGraphWeight_finite_iff _).mpr
    ⟨fun v u ↦ anisotropicDiffusionCoeff_nonneg hK x (hnonneg v u),
     anisotropicDiffusionCoeff_symm hsymm K x, anisotropicDiffusionCoeff_self eps K x⟩

/-- Thresholded $\delta$-diffusion neighborhood coefficient
$g(v, u) = \max(\varepsilon(v, u) / (1 + \sum_i K_i (x_i(u) - x_i(v))^2) - \delta, 0)$ for
$v \ne u$, and $0$ on $v = u$. -/
noncomputable def thresholdedDiffusionCoeff (eps : V → V → ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) : ℝ := by
  classical
  exact if v = u then 0 else
    max (eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) - delta) 0
lemma thresholdedDiffusionCoeff_def (eps : V → V → ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    thresholdedDiffusionCoeff eps K delta x v u = by
      classical
      exact if v = u then 0 else
        max (eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) - delta) 0 := rfl
@[simp, grind =] lemma thresholdedDiffusionCoeff_self (eps : V → V → ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (x : V → EuclideanSpace ℝ (Fin k)) (v : V) :
    thresholdedDiffusionCoeff eps K delta x v v = 0 := by
  classical simp [thresholdedDiffusionCoeff_def]
@[simp, grind =] lemma thresholdedDiffusionCoeff_of_ne (eps : V → V → ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (x : V → EuclideanSpace ℝ (Fin k)) {v u : V} (hvu : v ≠ u) :
    thresholdedDiffusionCoeff eps K delta x v u =
      max (eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) - delta) 0 := by
  classical simp [thresholdedDiffusionCoeff_def, hvu]
lemma thresholdedDiffusionCoeff_nonneg (eps : V → V → ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    0 ≤ thresholdedDiffusionCoeff eps K delta x v u := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [thresholdedDiffusionCoeff_of_ne _ _ _ _ hvu]; exact le_max_right _ _

/-- Symmetry of `thresholdedDiffusionCoeff` when `eps` is symmetric. -/
theorem thresholdedDiffusionCoeff_symm {eps : V → V → ℝ} (heps : ∀ v u, eps v u = eps u v)
    (K : Fin k → ℝ) (delta : ℝ) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    thresholdedDiffusionCoeff eps K delta x v u =
      thresholdedDiffusionCoeff eps K delta x u v := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [thresholdedDiffusionCoeff_of_ne _ _ _ _ hvu,
      thresholdedDiffusionCoeff_of_ne _ _ _ _ (Ne.symm hvu), heps v u]
    congr 4; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Upper bound by `anisotropicDiffusionCoeff` when `0 ≤ eps v u`, `∀ i, 0 ≤ K i`, and
`0 ≤ delta`. -/
theorem thresholdedDiffusionCoeff_le_anisotropic {eps : V → V → ℝ} {K : Fin k → ℝ}
    (hK : ∀ i, 0 ≤ K i) {delta : ℝ} (hdelta : 0 ≤ delta) (x : V → EuclideanSpace ℝ (Fin k))
    {v u : V} (heps : 0 ≤ eps v u) :
    thresholdedDiffusionCoeff eps K delta x v u ≤ anisotropicDiffusionCoeff eps K x v u := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [thresholdedDiffusionCoeff_of_ne _ _ _ _ hvu, anisotropicDiffusionCoeff_of_ne _ _ _ hvu]
    exact max_le (by linarith) (div_nonneg heps (by linarith [one_add_sum_aniso_ge_one hK x v u]))

/-- $\delta$-diffusion neighborhood characterization: `thresholdedDiffusionCoeff` vanishes
iff `v = u` or the unthresholded anisotropic coefficient is at most `delta`. -/
theorem thresholdedDiffusionCoeff_eq_zero_iff (eps : V → V → ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    thresholdedDiffusionCoeff eps K delta x v u = 0 ↔
      v = u ∨ eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) ≤ delta := by
  by_cases hvu : v = u; · subst hvu; simp
  · rw [thresholdedDiffusionCoeff_of_ne _ _ _ _ hvu]; simp [hvu]

/-- Strict positivity characterization of `thresholdedDiffusionCoeff` on the
$\delta$-diffusion neighborhood. -/
theorem thresholdedDiffusionCoeff_pos_iff (eps : V → V → ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    0 < thresholdedDiffusionCoeff eps K delta x v u ↔
      v ≠ u ∧ delta < eps v u / (1 + ∑ i : Fin k, K i * (x u i - x v i) ^ 2) := by
  have hnonneg := thresholdedDiffusionCoeff_nonneg eps K delta x v u
  have hle0 : thresholdedDiffusionCoeff eps K delta x v u ≤ 0 ↔
      thresholdedDiffusionCoeff eps K delta x v u = 0 :=
    ⟨fun h ↦ le_antisymm h hnonneg, fun h ↦ h.le⟩
  rw [← not_iff_not, not_lt, hle0, thresholdedDiffusionCoeff_eq_zero_iff]
  by_cases hvu : v = u <;> simp [hvu, not_lt]

/-- On a finite vertex set, `thresholdedDiffusionCoeff` forms a `WeightedGraph.IsGraphWeight`
whenever `eps` is symmetric. -/
theorem isGraphWeight_thresholdedDiffusionCoeff [Finite V] {eps : V → V → ℝ}
    (hsymm : ∀ v u, eps v u = eps u v) (K : Fin k → ℝ) (delta : ℝ)
    (x : V → EuclideanSpace ℝ (Fin k)) :
    WeightedGraph.IsGraphWeight (thresholdedDiffusionCoeff eps K delta x) :=
  (WeightedGraph.isGraphWeight_finite_iff _).mpr ⟨thresholdedDiffusionCoeff_nonneg eps K delta x,
    thresholdedDiffusionCoeff_symm hsymm K delta x, thresholdedDiffusionCoeff_self eps K delta x⟩

/-- Forward-backward diffusion switch $\varepsilon(v, u)$: equals `epsPlus` when $v$ and $u$
share the same cluster label and `epsMinus` when their cluster labels differ. -/
noncomputable def fbdSwitch (epsPlus epsMinus : ℝ) (label : V → α) (v u : V) : ℝ := by
  classical exact if label v = label u then epsPlus else epsMinus
lemma fbdSwitch_def (epsPlus epsMinus : ℝ) (label : V → α) (v u : V) :
    fbdSwitch epsPlus epsMinus label v u =
      by classical exact if label v = label u then epsPlus else epsMinus := rfl
lemma fbdSwitch_of_eq (epsPlus epsMinus : ℝ) (label : V → α) {v u : V}
    (h : label v = label u) : fbdSwitch epsPlus epsMinus label v u = epsPlus := by
  classical simp [fbdSwitch_def, h]
lemma fbdSwitch_of_ne (epsPlus epsMinus : ℝ) (label : V → α) {v u : V}
    (h : label v ≠ label u) : fbdSwitch epsPlus epsMinus label v u = epsMinus := by
  classical simp [fbdSwitch_def, h]
/-- Symmetry of `fbdSwitch` in its vertex arguments. -/
theorem fbdSwitch_symm (epsPlus epsMinus : ℝ) (label : V → α) (v u : V) :
    fbdSwitch epsPlus epsMinus label v u = fbdSwitch epsPlus epsMinus label u v := by
  classical simp [fbdSwitch_def, eq_comm]
lemma fbdSwitch_nonneg {epsPlus epsMinus : ℝ} (hp : 0 ≤ epsPlus) (hm : 0 ≤ epsMinus)
    (label : V → α) (v u : V) : 0 ≤ fbdSwitch epsPlus epsMinus label v u := by
  classical rw [fbdSwitch_def]; split_ifs <;> assumption

/-- Combined diffusion coefficient with a designated newcomer vertex `w`: edges incident to `w`
receive the forward thresholded coefficient (`thresholdedDiffusionCoeff`), while edges between
labeled vertices (`v ≠ w ∧ u ≠ w`) receive the forward-backward coefficient
(`anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label)`). -/
noncomputable def newcomerDiffusionCoeff (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) : ℝ := by
  classical
  exact if v = w ∨ u = w then thresholdedDiffusionCoeff (fun _ _ ↦ epsNew) K delta x v u
  else anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x v u
lemma newcomerDiffusionCoeff_def (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v u = by
      classical
      exact if v = w ∨ u = w then thresholdedDiffusionCoeff (fun _ _ ↦ epsNew) K delta x v u
      else anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x v u := rfl
@[simp, grind =] lemma newcomerDiffusionCoeff_self (epsPlus epsMinus epsNew : ℝ)
    (K : Fin k → ℝ) (delta : ℝ) (label : V → α) (w : V)
    (x : V → EuclideanSpace ℝ (Fin k)) (v : V) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v v = 0 := by
  classical rw [newcomerDiffusionCoeff_def]; split_ifs <;> simp

/-- Symmetry of `newcomerDiffusionCoeff` in `v` and `u`. -/
theorem newcomerDiffusionCoeff_symm (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ) (delta : ℝ)
    (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v u =
      newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x u v := by
  classical
  rw [newcomerDiffusionCoeff_def, newcomerDiffusionCoeff_def]
  by_cases h : v = w ∨ u = w
  · simp only [h, ↓reduceIte, Or.symm h]
    exact thresholdedDiffusionCoeff_symm (fun _ _ ↦ rfl) K delta x v u
  · have h' : ¬ (u = w ∨ v = w) := fun h1 ↦ h (Or.symm h1)
    simp only [h, ↓reduceIte, h']
    exact anisotropicDiffusionCoeff_symm (fbdSwitch_symm epsPlus epsMinus label) K x v u

lemma newcomerDiffusionCoeff_apply_newcomer_left (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) (u : V) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x w u =
      thresholdedDiffusionCoeff (fun _ _ ↦ epsNew) K delta x w u := by
  classical simp [newcomerDiffusionCoeff_def]
lemma newcomerDiffusionCoeff_apply_newcomer_right (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) (v : V) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v w =
      thresholdedDiffusionCoeff (fun _ _ ↦ epsNew) K delta x v w := by
  classical simp [newcomerDiffusionCoeff_def]
lemma newcomerDiffusionCoeff_apply_labeled (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) {v u : V}
    (hv : v ≠ w) (hu : u ≠ w) :
    newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v u =
      anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x v u := by
  classical simp [newcomerDiffusionCoeff_def, hv, hu]

/-- Edges incident to the newcomer `w` always carry a nonnegative diffusion coefficient. -/
theorem newcomerDiffusionCoeff_nonneg_of_newcomer (epsPlus epsMinus epsNew : ℝ) (K : Fin k → ℝ)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) {v u : V}
    (h : v = w ∨ u = w) :
    0 ≤ newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x v u := by
  classical simp only [newcomerDiffusionCoeff_def, h, ↓reduceIte]
  exact thresholdedDiffusionCoeff_nonneg _ K delta x v u

/-- In the all-forward regime (`0 ≤ epsPlus`, `0 ≤ epsMinus`, `∀ i, 0 ≤ K i`) on a finite vertex
set, `newcomerDiffusionCoeff` is a `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_newcomerDiffusionCoeff [Finite V] {epsPlus epsMinus : ℝ}
    (hp : 0 ≤ epsPlus) (hm : 0 ≤ epsMinus) (epsNew : ℝ) {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i)
    (delta : ℝ) (label : V → α) (w : V) (x : V → EuclideanSpace ℝ (Fin k)) :
    WeightedGraph.IsGraphWeight
      (newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x) := by
  classical
  refine (WeightedGraph.isGraphWeight_finite_iff _).mpr ⟨fun v u ↦ ?_,
    newcomerDiffusionCoeff_symm epsPlus epsMinus epsNew K delta label w x,
    newcomerDiffusionCoeff_self epsPlus epsMinus epsNew K delta label w x⟩
  rw [newcomerDiffusionCoeff_def]; split_ifs
  · exact thresholdedDiffusionCoeff_nonneg _ K delta x v u
  · exact anisotropicDiffusionCoeff_nonneg hK x (fbdSwitch_nonneg hp hm label v u)

end DiffusionCoefficients

/-! ### Continuous Graph Diffusion ODE/PDE -/

section ContinuousDiffusion

variable {V : Type*} {k : ℕ}

/-- Extracts coordinate `i` of vertex `v` from a state `X : EuclideanSpace ℝ (V × Fin k)`. -/
def stateCoord (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) : ℝ := X (v, i)
lemma stateCoord_def (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    stateCoord X v i = X (v, i) := rfl

/-- Extracts the feature vector in `EuclideanSpace ℝ (Fin k)` at vertex `v`. -/
noncomputable def stateVertex (X : EuclideanSpace ℝ (V × Fin k)) (v : V) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i : Fin k ↦ X (v, i)
lemma stateVertex_def (X : EuclideanSpace ℝ (V × Fin k)) (v : V) :
    stateVertex X v = WithLp.toLp 2 fun i : Fin k ↦ X (v, i) := rfl
@[simp, grind =] lemma stateVertex_apply (X : EuclideanSpace ℝ (V × Fin k)) (v : V)
    (i : Fin k) : stateVertex X v i = stateCoord X v i := rfl

/-- Extracts the scalar vertex profile in `EuclideanSpace ℝ V` for feature coordinate `i`. -/
noncomputable def stateSlice (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    EuclideanSpace ℝ V := WithLp.toLp 2 fun v : V ↦ X (v, i)
lemma stateSlice_def (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    stateSlice X i = WithLp.toLp 2 fun v : V ↦ X (v, i) := rfl
@[simp, grind =] lemma stateSlice_apply (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) (v : V) :
    stateSlice X i v = stateCoord X v i := rfl

lemma stateCoord_ext {X Y : EuclideanSpace ℝ (V × Fin k)}
    (h : ∀ v i, stateCoord X v i = stateCoord Y v i) : X = Y := by
  ext ⟨v, i⟩; exact h v i

/-- Squared Euclidean norm on `EuclideanSpace ℝ (V × Fin k)` decomposes over vertices. -/
theorem norm_sq_eq_sum_stateVertex [Fintype V] (X : EuclideanSpace ℝ (V × Fin k)) :
    ‖X‖ ^ 2 = ∑ v : V, ‖stateVertex X v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (V × Fin k)` decomposes over coordinates and
vertices. -/
theorem norm_sq_eq_sum_stateCoord [Fintype V] (X : EuclideanSpace ℝ (V × Fin k)) :
    ‖X‖ ^ 2 = ∑ i : Fin k, ∑ v : V, stateCoord X v i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs,
    stateCoord_def]
  exact Finset.sum_comm

/-- Vertex-norm bound `‖stateVertex X v‖ ≤ ‖X‖`. -/
theorem norm_stateVertex_le_norm [Fintype V] (X : EuclideanSpace ℝ (V × Fin k)) (v : V) :
    ‖stateVertex X v‖ ≤ ‖X‖ := by
  have hsq : ‖stateVertex X v‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_sum_stateVertex]
    exact Finset.single_le_sum (f := fun w : V ↦ ‖stateVertex X w‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v)
  nlinarith [norm_nonneg (stateVertex X v), norm_nonneg X]

/-- Slice-norm decomposition `‖X‖ ^ 2 = ∑ i, ‖stateSlice X i‖ ^ 2`. -/
theorem norm_sq_eq_sum_stateSlice [Fintype V] (X : EuclideanSpace ℝ (V × Fin k)) :
    ‖X‖ ^ 2 = ∑ i : Fin k, ‖stateSlice X i‖ ^ 2 := by
  rw [norm_sq_eq_sum_stateCoord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [stateSlice_apply, Real.norm_eq_abs, sq_abs]

/-- Continuous nonlinear isotropic graph diffusion vector field
$X \mapsto \nabla \cdot (g(X) \nabla X)$ on `EuclideanSpace ℝ (V × Fin k)`. -/
noncomputable def isotropicVectorField [Fintype V] (eps : V → V → ℝ) (K : ℝ)
    (X : EuclideanSpace ℝ (V × Fin k)) : EuclideanSpace ℝ (V × Fin k) :=
  WithLp.toLp 2 fun p : V × Fin k ↦
    WeightedGraph.graphLaplacian (isotropicDiffusionCoeff eps K (stateVertex X))
      (fun u ↦ stateCoord X u p.2) p.1
lemma isotropicVectorField_def [Fintype V] (eps : V → V → ℝ) (K : ℝ)
    (X : EuclideanSpace ℝ (V × Fin k)) :
    isotropicVectorField eps K X = WithLp.toLp 2 fun p : V × Fin k ↦
      WeightedGraph.graphLaplacian (isotropicDiffusionCoeff eps K (stateVertex X))
        (fun u ↦ stateCoord X u p.2) p.1 := rfl
@[simp, grind =] theorem stateCoord_isotropicVectorField [Fintype V] (eps : V → V → ℝ)
    (K : ℝ) (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    stateCoord (isotropicVectorField eps K X) v i =
      WeightedGraph.graphLaplacian (isotropicDiffusionCoeff eps K (stateVertex X))
        (fun u ↦ stateCoord X u i) v := rfl

/-- Vertex-vector form of `isotropicVectorField`. -/
theorem stateVertex_isotropicVectorField [Fintype V] (eps : V → V → ℝ) (K : ℝ)
    (X : EuclideanSpace ℝ (V × Fin k)) (v : V) :
    stateVertex (isotropicVectorField eps K X) v =
      ∑ u : V, (eps v u / (1 + K * ‖stateVertex X u - stateVertex X v‖ ^ 2)) •
        (stateVertex X u - stateVertex X v) := by
  ext i
  rw [stateVertex_apply, stateCoord_isotropicVectorField, WeightedGraph.graphLaplacian_apply]
  change _ = (∑ u : V, (eps v u / (1 + K * ‖stateVertex X u - stateVertex X v‖ ^ 2)) •
    (stateVertex X u - stateVertex X v)).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · rw [isotropicDiffusionCoeff_of_ne _ _ _ hvu]; simp [stateCoord_def]

/-- Elementary global Lipschitz bound for the Perona--Malik vector nonlinearity
$x \mapsto x / (1 + K \|x\|^2)$ on any real normed vector space for every $K \ge 0$. -/
theorem norm_inv_add_sq_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : 0 ≤ K) (x y : E) :
    ‖(1 + K * ‖x‖ ^ 2)⁻¹ • x - (1 + K * ‖y‖ ^ 2)⁻¹ • y‖ ≤ (5 / 2 : ℝ) * ‖x - y‖ := by
  set a : ℝ := ‖x‖; set b : ℝ := ‖y‖; set d₁ : ℝ := 1 + K * a ^ 2; set d₂ : ℝ := 1 + K * b ^ 2
  have hd₁ : 0 < d₁ := by linarith [one_add_mul_sq_ge_one hK a]
  have hd₂ : 0 < d₂ := by linarith [one_add_mul_sq_ge_one hK b]
  have hsplit : d₁⁻¹ • x - d₂⁻¹ • y = d₁⁻¹ • (x - y) + (d₁⁻¹ - d₂⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  have hdiff : d₁⁻¹ - d₂⁻¹ = K * (b - a) * (b + a) / (d₁ * d₂) := by
    rw [inv_sub_inv hd₁.ne' hd₂.ne']; dsimp [d₁, d₂]; ring
  have hba : |b - a| ≤ ‖x - y‖ := by simpa [a, b, norm_sub_rev] using abs_norm_sub_norm_le y x
  have hnorm1 : ‖d₁⁻¹ • (x - y)‖ ≤ d₁⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₁.le)]
  have hnorm2 : ‖(d₁⁻¹ - d₂⁻¹) • y‖ ≤ (K * (a + b) * b / (d₁ * d₂)) * ‖x - y‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg hK,
      abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x)),
      abs_of_nonneg (mul_pos hd₁ hd₂).le]
    have hdiv := div_le_div_of_nonneg_right
      (show K * |b - a| * (b + a) * b ≤ K * ‖x - y‖ * (b + a) * b by gcongr)
      (mul_pos hd₁ hd₂).le
    linarith [show K * |b - a| * (b + a) / (d₁ * d₂) * b =
      K * |b - a| * (b + a) * b / (d₁ * d₂) by ring,
      show K * ‖x - y‖ * (b + a) * b / (d₁ * d₂) =
      (K * (a + b) * b / (d₁ * d₂)) * ‖x - y‖ by ring]
  have hcoeff : d₁⁻¹ + K * (a + b) * b / (d₁ * d₂) ≤ 5 / 2 := by
    have hsum : d₁⁻¹ + K * (a + b) * b / (d₁ * d₂) =
        (1 + K * a * b + 2 * K * b ^ 2) / (d₁ * d₂) := by
      field_simp [hd₁.ne', hd₂.ne']; dsimp [d₂]; ring
    rw [hsum, div_le_div_iff₀ (mul_pos hd₁ hd₂) (by norm_num : (0 : ℝ) < 2)]
    dsimp [d₁, d₂]
    nlinarith [sq_nonneg (2 * a - b), mul_nonneg hK (mul_nonneg (norm_nonneg x) (norm_nonneg y)),
      mul_nonneg (sq_nonneg K) (mul_nonneg (sq_nonneg a) (sq_nonneg b))]
  calc ‖d₁⁻¹ • x - d₂⁻¹ • y‖
      ≤ ‖d₁⁻¹ • (x - y)‖ + ‖(d₁⁻¹ - d₂⁻¹) • y‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (d₁⁻¹ + K * (a + b) * b / (d₁ * d₂)) * ‖x - y‖ := by linarith
    _ ≤ (5 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- Global Lipschitz continuity of `isotropicVectorField` for every $K \ge 0$. -/
theorem lipschitzWith_isotropicVectorField [Fintype V] (eps : V → V → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    LipschitzWith ⟨5 * ∑ v : V, ∑ u : V, |eps v u|,
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        abs_nonneg _)⟩ (isotropicVectorField (k := k) eps K) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let c : V → ℝ := fun v ↦ 5 * ∑ u : V, |eps v u|; let L : ℝ := ∑ v : V, c v
  have hL_eq : 5 * ∑ v : V, ∑ u : V, |eps v u| = L := by dsimp [L, c]; rw [Finset.mul_sum]
  change ‖isotropicVectorField eps K X - isotropicVectorField eps K Y‖ ≤
    (5 * ∑ v : V, ∑ u : V, |eps v u|) * ‖X - Y‖
  rw [hL_eq]
  have hvertex : ∀ v : V,
      ‖stateVertex (isotropicVectorField eps K X) v -
        stateVertex (isotropicVectorField eps K Y) v‖ ≤ c v * ‖X - Y‖ := fun v ↦ by
    rw [stateVertex_isotropicVectorField, stateVertex_isotropicVectorField,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ u : V, ‖(eps v u / (1 + K * ‖stateVertex X u - stateVertex X v‖ ^ 2)) •
        (stateVertex X u - stateVertex X v) -
        (eps v u / (1 + K * ‖stateVertex Y u - stateVertex Y v‖ ^ 2)) •
        (stateVertex Y u - stateVertex Y v)‖ ≤ (5 * |eps v u|) * ‖X - Y‖ := fun u ↦ by
      have hfac : ∀ z : EuclideanSpace ℝ (Fin k),
          (eps v u / (1 + K * ‖z‖ ^ 2)) • z = eps v u • ((1 + K * ‖z‖ ^ 2)⁻¹ • z) :=
        fun z ↦ by rw [div_eq_mul_inv, mul_smul]
      rw [hfac, hfac, ← smul_sub, norm_smul, Real.norm_eq_abs]
      have hdiff : (stateVertex X u - stateVertex X v) - (stateVertex Y u - stateVertex Y v) =
          stateVertex (X - Y) u - stateVertex (X - Y) v := by
        ext i; simp only [PiLp.sub_apply, stateVertex_apply, stateCoord_def]; ring
      have hbd : ‖(stateVertex X u - stateVertex X v) - (stateVertex Y u - stateVertex Y v)‖ ≤
          2 * ‖X - Y‖ := by
        rw [hdiff]; exact (norm_sub_le _ _).trans (by
          linarith [norm_stateVertex_le_norm (X - Y) u, norm_stateVertex_le_norm (X - Y) v])
      have h1 := mul_le_mul_of_nonneg_left (norm_inv_add_sq_smul_sub_le hK
        (stateVertex X u - stateVertex X v) (stateVertex Y u - stateVertex Y v))
        (abs_nonneg (eps v u))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 5 / 2)) (abs_nonneg (eps v u))
      linarith [show |eps v u| * ((5 / 2 : ℝ) * (2 * ‖X - Y‖)) = (5 * |eps v u|) * ‖X - Y‖ by ring]
    calc ∑ u : V, ‖(eps v u / (1 + K * ‖stateVertex X u - stateVertex X v‖ ^ 2)) •
            (stateVertex X u - stateVertex X v) -
            (eps v u / (1 + K * ‖stateVertex Y u - stateVertex Y v‖ ^ 2)) •
            (stateVertex Y u - stateVertex Y v)‖
        ≤ ∑ u : V, (5 * |eps v u|) * ‖X - Y‖ := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = c v * ‖X - Y‖ := by rw [← Finset.sum_mul]; dsimp only [c]; rw [Finset.mul_sum]
  have hc_nn : ∀ v : V, 0 ≤ c v := fun v ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsum_sq : ∑ v : V, c v ^ 2 ≤ L ^ 2 := by
    dsimp [L]; rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun w _ ↦ hc_nn w) hv) (hc_nn v)
  have hnorm_sq : ‖isotropicVectorField eps K X - isotropicVectorField eps K Y‖ ^ 2 ≤
      (L * ‖X - Y‖) ^ 2 := by
    rw [norm_sq_eq_sum_stateVertex]
    have hpt : ∀ v : V, ‖stateVertex (isotropicVectorField eps K X -
        isotropicVectorField eps K Y) v‖ = ‖stateVertex (isotropicVectorField eps K X) v -
          stateVertex (isotropicVectorField eps K Y) v‖ := fun _ ↦ rfl
    simp_rw [hpt]
    calc ∑ v : V, ‖stateVertex (isotropicVectorField eps K X) v -
            stateVertex (isotropicVectorField eps K Y) v‖ ^ 2
        ≤ ∑ v : V, (c v * ‖X - Y‖) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hvertex v) 2
      _ = (∑ v : V, c v ^ 2) * ‖X - Y‖ ^ 2 := by simp_rw [mul_pow]; rw [← Finset.sum_mul]
      _ ≤ L ^ 2 * ‖X - Y‖ ^ 2 := mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
      _ = (L * ‖X - Y‖) ^ 2 := (mul_pow L ‖X - Y‖ 2).symm
  nlinarith [norm_nonneg (isotropicVectorField eps K X - isotropicVectorField eps K Y),
    mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun v _ ↦ hc_nn v) (norm_nonneg (X - Y))]

/-- The unique global solution flow $t \mapsto X(\cdot, t)$ of the continuous isotropic graph
diffusion PDE starting at `X₀`. -/
noncomputable def isotropicFlow [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (X₀ : EuclideanSpace ℝ (V × Fin k)) (t : ℝ) : EuclideanSpace ℝ (V × Fin k) :=
  ODE.globalSolution (isotropicVectorField eps K) (lipschitzWith_isotropicVectorField eps hK) X₀ t
@[simp] theorem isotropicFlow_zero [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (X₀ : EuclideanSpace ℝ (V × Fin k)) : isotropicFlow eps K hK X₀ 0 = X₀ :=
  ODE.globalSolution_zero _ _ X₀

/-- `isotropicFlow` solves the autonomous ODE `γ' = isotropicVectorField eps K ∘ γ` everywhere. -/
theorem hasDerivAt_isotropicFlow [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (X₀ : EuclideanSpace ℝ (V × Fin k)) (t : ℝ) :
    HasDerivAt (isotropicFlow eps K hK X₀)
      (isotropicVectorField eps K (isotropicFlow eps K hK X₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ X₀ t

/-- Coordinatewise PDE equation $\partial_t x_i(v, t) = \Delta_{g(X(t))} x_i(\cdot, t)(v)$ for
`isotropicFlow`. -/
theorem hasDerivAt_stateCoord_isotropicFlow [Fintype V] (eps : V → V → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (X₀ : EuclideanSpace ℝ (V × Fin k)) (t : ℝ) (v : V) (i : Fin k) :
    HasDerivAt (fun s ↦ stateCoord (isotropicFlow eps K hK X₀ s) v i)
      (WeightedGraph.graphLaplacian
        (isotropicDiffusionCoeff eps K (stateVertex (isotropicFlow eps K hK X₀ t)))
        (fun u ↦ stateCoord (isotropicFlow eps K hK X₀ t) u i) v) t := by
  have hproj : HasDerivAt (fun s ↦ stateCoord (isotropicFlow eps K hK X₀ s) v i)
      (stateCoord (isotropicVectorField eps K (isotropicFlow eps K hK X₀ t)) v i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (v, i)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_isotropicFlow eps K hK X₀ t)
  rwa [stateCoord_isotropicVectorField] at hproj

/-- Uniqueness of solutions to the continuous isotropic graph diffusion ODE. -/
theorem eq_isotropicFlow_of_hasDerivAt [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    {X₀ : EuclideanSpace ℝ (V × Fin k)} {γ : ℝ → EuclideanSpace ℝ (V × Fin k)} (hγ0 : γ 0 = X₀)
    (hγ : ∀ t, HasDerivAt γ (isotropicVectorField eps K (γ t)) t) :
    γ = isotropicFlow eps K hK X₀ := by
  have h := ODE.eq_globalSolution (isotropicVectorField eps K)
    (lipschitzWith_isotropicVectorField eps hK) hγ
  rwa [hγ0] at h

/-- Uniqueness of global solutions to the coordinatewise graph diffusion PDE. -/
theorem eq_isotropicFlow_of_coord_pde [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    {X₀ : EuclideanSpace ℝ (V × Fin k)} {γ : ℝ → EuclideanSpace ℝ (V × Fin k)} (hγ0 : γ 0 = X₀)
    (hγ : ∀ t v i, HasDerivAt (fun s ↦ stateCoord (γ s) v i)
      (WeightedGraph.graphLaplacian
        (isotropicDiffusionCoeff eps K (stateVertex (γ t)))
        (fun u ↦ stateCoord (γ t) u i) v) t) :
    γ = isotropicFlow eps K hK X₀ := by
  refine eq_isotropicFlow_of_hasDerivAt eps K hK hγ0 fun t ↦ ?_
  have hpi : HasDerivAt (fun s (p : V × Fin k) ↦ stateCoord (γ s) p.1 p.2)
      (fun p : V × Fin k ↦ stateCoord (isotropicVectorField eps K (γ t)) p.1 p.2) t :=
    hasDerivAt_pi.mpr fun p ↦ hγ t p.1 p.2
  exact ((EuclideanSpace.equiv (V × Fin k) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi)

/-- Continuous dependence on the initial state for `isotropicFlow`. -/
theorem dist_isotropicFlow_le [Fintype V] (eps : V → V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (X₀ Y₀ : EuclideanSpace ℝ (V × Fin k)) (t : ℝ) :
    dist (isotropicFlow eps K hK X₀ t) (isotropicFlow eps K hK Y₀ t) ≤
      dist X₀ Y₀ * Real.exp ((5 * ∑ v : V, ∑ u : V, |eps v u|) * |t|) :=
  ODE.dist_globalSolution_le _ _ X₀ Y₀ t

/-- Coordinatewise mass conservation $\sum_{v \in V} x_i(v, t) = \sum_{v \in V} x_i(v, 0)$ for
`isotropicFlow` whenever `eps` is symmetric. -/
theorem sum_stateCoord_isotropicFlow [Fintype V] {eps : V → V → ℝ}
    (hsymm : ∀ v u, eps v u = eps u v) (K : ℝ) (hK : 0 ≤ K)
    (X₀ : EuclideanSpace ℝ (V × Fin k)) (t : ℝ) (i : Fin k) :
    ∑ v : V, stateCoord (isotropicFlow eps K hK X₀ t) v i = ∑ v : V, stateCoord X₀ v i := by
  let Φ : ℝ → ℝ := fun s ↦ ∑ v : V, stateCoord (isotropicFlow eps K hK X₀ s) v i
  have hderiv : ∀ s : ℝ, HasDerivAt Φ 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset V)) fun v _ ↦
      hasDerivAt_stateCoord_isotropicFlow eps K hK X₀ s v i
    have hzero : ∑ v : V, WeightedGraph.graphLaplacian
        (isotropicDiffusionCoeff eps K (stateVertex (isotropicFlow eps K hK X₀ s)))
        (fun u ↦ stateCoord (isotropicFlow eps K hK X₀ s) u i) v = 0 :=
      WeightedGraph.sum_graphLaplacian_eq_zero (isotropicDiffusionCoeff_symm hsymm K _) _
    rw [hzero] at hsum; exact hsum
  have heq : Φ t = Φ 0 := by
    have hanti := antitone_of_hasDerivAt_nonpos hderiv le_rfl
    have hmono := monotone_of_hasDerivAt_nonneg hderiv le_rfl
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hanti ht) (hmono ht)
    · exact le_antisymm (hmono ht) (hanti ht)
  dsimp only [Φ] at heq; rwa [isotropicFlow_zero] at heq

/-- Forward-mode $\ell^2$ energy dissipation $\|X(\cdot, t)\| \le \|X_0\|$ for all $t \ge 0$ when
`eps` is symmetric and nonnegative. -/
theorem norm_isotropicFlow_le [Fintype V] {eps : V → V → ℝ}
    (hsymm : ∀ v u, eps v u = eps u v) (hnonneg : ∀ v u, 0 ≤ eps v u)
    (K : ℝ) (hK : 0 ≤ K) (X₀ : EuclideanSpace ℝ (V × Fin k)) {t : ℝ} (ht : 0 ≤ t) :
    ‖isotropicFlow eps K hK X₀ t‖ ≤ ‖X₀‖ := by
  let γ := isotropicFlow eps K hK X₀
  let L : ℝ → Fin k → V → ℝ := fun s i v ↦ WeightedGraph.graphLaplacian
    (isotropicDiffusionCoeff eps K (stateVertex (γ s))) (fun u ↦ stateCoord (γ s) u i) v
  let E : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ 2
  let dE : ℝ → ℝ := fun s ↦ ∑ i : Fin k, ∑ v : V, 2 * stateCoord (γ s) v i * L s i v
  have hderiv : ∀ s : ℝ, HasDerivAt E (dE s) s := fun s ↦ by
    have hE_eq : E = fun r ↦ ∑ i : Fin k, ∑ v : V, stateCoord (γ r) v i ^ 2 :=
      funext fun r ↦ norm_sq_eq_sum_stateCoord _
    rw [hE_eq]; refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
    have hpow := (hasDerivAt_stateCoord_isotropicFlow eps K hK X₀ s v i).fun_pow 2
    have hmul : (↑(2 : ℕ) : ℝ) * stateCoord (γ s) v i ^ (2 - 1) * L s i v =
        2 * stateCoord (γ s) v i * L s i v := by norm_num
    rwa [hmul] at hpow
  have hnonpos : dE ≤ 0 := fun s ↦ Finset.sum_nonpos fun i _ ↦ by
    have hwt := isGraphWeight_isotropicDiffusionCoeff (fun v u _ ↦ hnonneg v u) hsymm hK
      (stateVertex (γ s))
    have hlap := WeightedGraph.sum_mul_graphLaplacian_self_nonpos hwt (fun u ↦ stateCoord (γ s) u i)
    have h2 : ∑ v : V, 2 * stateCoord (γ s) v i * L s i v =
        2 * ∑ v : V, stateCoord (γ s) v i * L s i v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlap
  have hsq : ‖γ t‖ ^ 2 ≤ ‖X₀‖ ^ 2 := by
    simpa [E, γ] using antitone_of_hasDerivAt_nonpos hderiv hnonpos ht
  nlinarith [norm_nonneg (γ t), norm_nonneg X₀]

end ContinuousDiffusion

/-! ### Discrete Flux Balance, Semi-Implicit Systems, and SOR Solvability -/

section DiscreteFluxAndMatrix

variable {V : Type*}

/-- Diffusion flux $\mathcal{F}(v, \{v, u\}) = g(v, u) (f(u) - f(v))$ entering vertex $v$
along edge $\{v, u\}$. -/
def diffusionFlux (g : V → V → ℝ) (f : V → ℝ) (v u : V) : ℝ := g v u * (f u - f v)
lemma diffusionFlux_def (g : V → V → ℝ) (f : V → ℝ) (v u : V) :
    diffusionFlux g f v u = g v u * (f u - f v) := rfl
@[simp, grind =] lemma diffusionFlux_self (g : V → V → ℝ) (f : V → ℝ) (v : V) :
    diffusionFlux g f v v = 0 := by simp [diffusionFlux_def]

/-- Discrete flux balance: summing incoming diffusion fluxes at vertex $v$ recovers
`WeightedGraph.graphLaplacian g f v`. -/
theorem sum_diffusionFlux_eq_graphLaplacian [Fintype V] (g : V → V → ℝ) (f : V → ℝ) (v : V) :
    ∑ u : V, diffusionFlux g f v u = WeightedGraph.graphLaplacian g f v := by
  rw [WeightedGraph.graphLaplacian_apply]; rfl

/-- Vertex-measure weighted graph Laplacian $\nu(v)^{-1} \sum_u g(v, u)(f(u) - f(v))$. -/
noncomputable def weightedVertexLaplacian [Fintype V] (ν : V → ℝ) (g : V → V → ℝ) (f : V → ℝ)
    (v : V) : ℝ := (ν v)⁻¹ * WeightedGraph.graphLaplacian g f v
lemma weightedVertexLaplacian_def [Fintype V] (ν : V → ℝ) (g : V → V → ℝ) (f : V → ℝ)
    (v : V) : weightedVertexLaplacian ν g f v = (ν v)⁻¹ * WeightedGraph.graphLaplacian g f v :=
  rfl

/-- Unit vertex measure $\nu \equiv 1$ recovers `WeightedGraph.graphLaplacian`. -/
theorem weightedVertexLaplacian_one [Fintype V] (g : V → V → ℝ) (f : V → ℝ) (v : V) :
    weightedVertexLaplacian (fun _ ↦ 1) g f v = WeightedGraph.graphLaplacian g f v := by
  simp [weightedVertexLaplacian_def]

/-- Scaling relation $\nu(v) (\nabla \cdot (\nabla f))(v) = (\Delta_G f)(v)$ for nonzero vertex
measure $\nu(v) \ne 0$. -/
theorem mul_weightedVertexLaplacian [Fintype V] {ν : V → ℝ} (g : V → V → ℝ) (f : V → ℝ)
    {v : V} (hν : ν v ≠ 0) :
    ν v * weightedVertexLaplacian ν g f v = WeightedGraph.graphLaplacian g f v := by
  rw [weightedVertexLaplacian_def, mul_inv_cancel_left₀ hν]

/-- Semi-implicit linear system matrix $A = I - \tau \Delta_g$ on a finite vertex set $V$:
$A_{v, v} = 1 + \tau \sum_{u \ne v} g(v, u)$ and $A_{v, u} = -\tau g(v, u)$ for $v \ne u$. -/
def semiImplicitMatrix [Fintype V] [DecidableEq V] (g : V → V → ℝ) (τ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun v u ↦ if v = u then 1 + τ * ∑ w ∈ Finset.univ.erase v, g v w else -τ * g v u
lemma semiImplicitMatrix_def [Fintype V] [DecidableEq V] (g : V → V → ℝ) (τ : ℝ) :
    semiImplicitMatrix g τ = Matrix.of fun v u ↦
      if v = u then 1 + τ * ∑ w ∈ Finset.univ.erase v, g v w else -τ * g v u := rfl
@[simp, grind =] lemma semiImplicitMatrix_apply_eq [Fintype V] [DecidableEq V]
    (g : V → V → ℝ) (τ : ℝ) (v : V) :
    semiImplicitMatrix g τ v v = 1 + τ * ∑ w ∈ Finset.univ.erase v, g v w := by
  simp [semiImplicitMatrix_def]
@[simp, grind =] lemma semiImplicitMatrix_apply_ne [Fintype V] [DecidableEq V]
    (g : V → V → ℝ) (τ : ℝ) {v u : V} (hvu : v ≠ u) :
    semiImplicitMatrix g τ v u = -τ * g v u := by
  simp [semiImplicitMatrix_def, hvu]

/-- Action of `semiImplicitMatrix g τ` on any vector $f : V \to \mathbb{R}$. -/
theorem semiImplicitMatrix_mulVec_apply [Fintype V] [DecidableEq V] (g : V → V → ℝ) (τ : ℝ)
    (f : V → ℝ) (v : V) :
    (semiImplicitMatrix g τ *ᵥ f) v = f v - τ * WeightedGraph.graphLaplacian g f v := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.add_sum_erase Finset.univ
      (fun u ↦ semiImplicitMatrix g τ v u * f u) (Finset.mem_univ v),
    semiImplicitMatrix_apply_eq, WeightedGraph.graphLaplacian_apply, ← Finset.add_sum_erase
      Finset.univ (fun u ↦ g v u * (f u - f v)) (Finset.mem_univ v)]
  have hoff : ∑ u ∈ Finset.univ.erase v, semiImplicitMatrix g τ v u * f u =
      -τ * ∑ u ∈ Finset.univ.erase v, g v u * f u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by
      rw [semiImplicitMatrix_apply_ne g τ (Finset.ne_of_mem_erase hu).symm]; ring
  have hlap : ∑ u ∈ Finset.univ.erase v, g v u * (f u - f v) =
      (∑ u ∈ Finset.univ.erase v, g v u * f u) - (∑ u ∈ Finset.univ.erase v, g v u) * f v := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hoff, hlap]; simp only [sub_self, mul_zero, zero_add]; ring

/-- Exact equivalence between `semiImplicitMatrix g τ` and `WeightedGraph.resolventLeftCLM g τ`. -/
theorem semiImplicitMatrix_mulVec_eq_resolventLeftCLM [Fintype V] [DecidableEq V]
    (g : V → V → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ V) (v : V) :
    (semiImplicitMatrix g τ *ᵥ x) v = WeightedGraph.resolventLeftCLM g τ x v := by
  rw [semiImplicitMatrix_mulVec_apply, WeightedGraph.resolventLeftCLM_apply]

/-- For nonzero step size $\tau \ne 0$, solving `semiImplicitMatrix g τ *ᵥ fNext = fPrev` is
equivalent to the semi-implicit finite-difference scheme
$(f^{\mathrm{next}}(v) - f^{\mathrm{prev}}(v)) / \tau = (\Delta_g f^{\mathrm{next}})(v)$. -/
theorem semiImplicitMatrix_mulVec_eq_iff_fdStep [Fintype V] [DecidableEq V] (g : V → V → ℝ)
    {τ : ℝ} (hτ : τ ≠ 0) (fNext fPrev : V → ℝ) :
    semiImplicitMatrix g τ *ᵥ fNext = fPrev ↔
      ∀ v : V, (fNext v - fPrev v) / τ = WeightedGraph.graphLaplacian g fNext v := by
  rw [funext_iff]; refine forall_congr' fun v ↦ ?_
  rw [semiImplicitMatrix_mulVec_apply, div_eq_iff hτ]; constructor <;> intro h <;> linarith

end DiscreteFluxAndMatrix

section UnconditionalForwardStep

variable {V : Type*} {k : ℕ} [Fintype V]

/-- Unconditional forward-mode semi-implicit step on `EuclideanSpace ℝ (V × Fin k)` via
`WeightedGraph.graphResolvent` applied to each feature coordinate slice. -/
noncomputable def semiImplicitForwardStep (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) : EuclideanSpace ℝ (V × Fin k) :=
  WithLp.toLp 2 fun p : V × Fin k ↦ WeightedGraph.graphResolvent g hg hτ (stateSlice X p.2) p.1
lemma semiImplicitForwardStep_def (g : V → V → ℝ) (hg : WeightedGraph.IsGraphWeight g)
    {τ : ℝ} (hτ : 0 ≤ τ) (X : EuclideanSpace ℝ (V × Fin k)) :
    semiImplicitForwardStep (k := k) g hg hτ X = WithLp.toLp 2 fun p : V × Fin k ↦
      WeightedGraph.graphResolvent g hg hτ (stateSlice X p.2) p.1 := rfl
@[simp, grind =] lemma stateCoord_semiImplicitForwardStep (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    stateCoord (semiImplicitForwardStep g hg hτ X) v i =
      WeightedGraph.graphResolvent g hg hτ (stateSlice X i) v := rfl
@[simp, grind =] lemma stateSlice_semiImplicitForwardStep (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    stateSlice (semiImplicitForwardStep g hg hτ X) i =
      WeightedGraph.graphResolvent g hg hτ (stateSlice X i) := by ext v; rfl

/-- `semiImplicitForwardStep` inverts `WeightedGraph.resolventLeftCLM` on every feature slice. -/
theorem resolventLeftCLM_stateSlice_semiImplicitForwardStep (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    WeightedGraph.resolventLeftCLM g τ (stateSlice (semiImplicitForwardStep g hg hτ X) i) =
      stateSlice X i := by
  rw [stateSlice_semiImplicitForwardStep, WeightedGraph.resolventLeftCLM_graphResolvent]

/-- `semiImplicitForwardStep` solves the $k$-system of linear equations with
`semiImplicitMatrix g τ`. -/
theorem semiImplicitMatrix_mulVec_semiImplicitForwardStep [DecidableEq V] (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    semiImplicitMatrix g τ *ᵥ (fun v ↦ stateCoord (semiImplicitForwardStep g hg hτ X) v i) =
      fun v ↦ stateCoord X v i := by
  ext v
  change (semiImplicitMatrix g τ *ᵥ
    (stateSlice (semiImplicitForwardStep g hg hτ X) i)) v = stateSlice X i v
  rw [semiImplicitMatrix_mulVec_eq_resolventLeftCLM,
    resolventLeftCLM_stateSlice_semiImplicitForwardStep]

/-- For $\tau > 0$, `semiImplicitForwardStep` satisfies the semi-implicit finite difference
equation on every vertex and feature coordinate. -/
theorem semiImplicitForwardStep_fdStep (g : V → V → ℝ) (hg : WeightedGraph.IsGraphWeight g)
    {τ : ℝ} (hτ : 0 < τ) (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    (stateCoord (semiImplicitForwardStep g hg hτ.le X) v i - stateCoord X v i) / τ =
      WeightedGraph.graphLaplacian g
        (fun u ↦ stateCoord (semiImplicitForwardStep g hg hτ.le X) u i) v := by
  classical
  exact ((semiImplicitMatrix_mulVec_eq_iff_fdStep g hτ.ne' _ _).mp
    (semiImplicitMatrix_mulVec_semiImplicitForwardStep g hg hτ.le X i)) v

/-- Unconditional existence and uniqueness of the forward-mode semi-implicit update in linear
system form. -/
theorem existsUnique_semiImplicitForwardStep [DecidableEq V] (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) :
    ∃! XNext : EuclideanSpace ℝ (V × Fin k),
      ∀ i : Fin k, semiImplicitMatrix g τ *ᵥ (fun v ↦ stateCoord XNext v i) =
        fun v ↦ stateCoord X v i := by
  refine ⟨semiImplicitForwardStep g hg hτ X,
    semiImplicitMatrix_mulVec_semiImplicitForwardStep g hg hτ X, fun XNext hXNext ↦ ?_⟩
  refine stateCoord_ext fun v i ↦ ?_
  have hleft : WeightedGraph.resolventLeftCLM g τ (stateSlice XNext i) = stateSlice X i := by
    ext u; rw [← semiImplicitMatrix_mulVec_eq_resolventLeftCLM]; exact congr_fun (hXNext i) u
  have hslice := congrArg (WeightedGraph.graphResolvent g hg hτ) hleft
  rw [WeightedGraph.graphResolvent_resolventLeftCLM] at hslice
  exact congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hslice

/-- Unconditional existence and uniqueness of the forward-mode semi-implicit update in finite
difference form for $\tau > 0$. -/
theorem existsUnique_semiImplicitForwardStep_fd (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 < τ)
    (X : EuclideanSpace ℝ (V × Fin k)) :
    ∃! XNext : EuclideanSpace ℝ (V × Fin k),
      ∀ (v : V) (i : Fin k), (stateCoord XNext v i - stateCoord X v i) / τ =
        WeightedGraph.graphLaplacian g (fun u ↦ stateCoord XNext u i) v := by
  classical
  refine ⟨semiImplicitForwardStep g hg hτ.le X,
    semiImplicitForwardStep_fdStep g hg hτ X, fun XNext hXNext ↦ ?_⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_semiImplicitForwardStep g hg hτ.le X
  exact (huniq XNext fun i ↦ (semiImplicitMatrix_mulVec_eq_iff_fdStep g hτ.ne' _ _).mpr
    fun v ↦ hXNext v i).trans (huniq (semiImplicitForwardStep g hg hτ.le X)
      (semiImplicitMatrix_mulVec_semiImplicitForwardStep g hg hτ.le X)).symm

/-- Box invariance on `[a, b]^k` for `semiImplicitForwardStep`. -/
theorem semiImplicitForwardStep_mem_Icc (g : V → V → ℝ) (hg : WeightedGraph.IsGraphWeight g)
    {τ : ℝ} (hτ : 0 ≤ τ) {a b : ℝ} {X : EuclideanSpace ℝ (V × Fin k)}
    (hX : ∀ (v : V) (i : Fin k), stateCoord X v i ∈ Set.Icc a b) (v : V) (i : Fin k) :
    stateCoord (semiImplicitForwardStep g hg hτ X) v i ∈ Set.Icc a b := by
  rw [stateCoord_semiImplicitForwardStep]
  exact ⟨WeightedGraph.le_graphResolvent_of_forall_le g hg hτ (fun u ↦ (hX u i).1) v,
    WeightedGraph.graphResolvent_le_of_forall_le g hg hτ (fun u ↦ (hX u i).2) v⟩

/-- Normalized feature-box `[0, 1]^k` invariance of `semiImplicitForwardStep`. -/
theorem semiImplicitForwardStep_unitBox_invariant (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    {X : EuclideanSpace ℝ (V × Fin k)}
    (hX : ∀ (v : V) (i : Fin k), stateCoord X v i ∈ Set.Icc (0 : ℝ) 1)
    (v : V) (i : Fin k) :
    stateCoord (semiImplicitForwardStep g hg hτ X) v i ∈ Set.Icc (0 : ℝ) 1 :=
  semiImplicitForwardStep_mem_Icc g hg hτ hX v i

/-- Coordinatewise mass conservation for `semiImplicitForwardStep`. -/
theorem sum_stateCoord_semiImplicitForwardStep (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (i : Fin k) :
    ∑ v : V, stateCoord (semiImplicitForwardStep g hg hτ X) v i = ∑ v : V, stateCoord X v i := by
  simpa [stateCoord_semiImplicitForwardStep] using
    WeightedGraph.sum_graphResolvent g hg hτ (stateSlice X i)

/-- $\ell^2$ norm nonexpansiveness `‖step X‖ ≤ ‖X‖` for `semiImplicitForwardStep`. -/
theorem norm_semiImplicitForwardStep_le (g : V → V → ℝ) (hg : WeightedGraph.IsGraphWeight g)
    {τ : ℝ} (hτ : 0 ≤ τ) (X : EuclideanSpace ℝ (V × Fin k)) :
    ‖semiImplicitForwardStep g hg hτ X‖ ≤ ‖X‖ := by
  have hsq : ‖semiImplicitForwardStep g hg hτ X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_sum_stateSlice, norm_sq_eq_sum_stateSlice]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [stateSlice_semiImplicitForwardStep]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (WeightedGraph.norm_graphResolvent_le g hg hτ (stateSlice X i)) 2
  nlinarith [norm_nonneg (semiImplicitForwardStep g hg hτ X), norm_nonneg X]

/-- $\ell^2$ Lipschitz nonexpansiveness `‖step X - step Y‖ ≤ ‖X - Y‖` for
`semiImplicitForwardStep`. -/
theorem norm_semiImplicitForwardStep_sub_le (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X Y : EuclideanSpace ℝ (V × Fin k)) :
    ‖semiImplicitForwardStep g hg hτ X - semiImplicitForwardStep g hg hτ Y‖ ≤ ‖X - Y‖ := by
  have hsub : semiImplicitForwardStep g hg hτ X - semiImplicitForwardStep g hg hτ Y =
      semiImplicitForwardStep g hg hτ (X - Y) := by
    refine stateCoord_ext fun v i ↦ ?_
    have hslice : stateSlice (X - Y) i = stateSlice X i - stateSlice Y i := by ext u; rfl
    rw [stateCoord_def, PiLp.sub_apply]
    change stateCoord (semiImplicitForwardStep g hg hτ X) v i -
        stateCoord (semiImplicitForwardStep g hg hτ Y) v i =
      stateCoord (semiImplicitForwardStep g hg hτ (X - Y)) v i
    rw [stateCoord_semiImplicitForwardStep, stateCoord_semiImplicitForwardStep,
      stateCoord_semiImplicitForwardStep, hslice, map_sub, PiLp.sub_apply]
  rw [hsub]; exact norm_semiImplicitForwardStep_le g hg hτ (X - Y)

/-- Per-coordinate $\ell^\infty$ nonexpansiveness for `semiImplicitForwardStep`. -/
theorem abs_stateCoord_semiImplicitForwardStep_le_sup [Nonempty V] (g : V → V → ℝ)
    (hg : WeightedGraph.IsGraphWeight g) {τ : ℝ} (hτ : 0 ≤ τ)
    (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    |stateCoord (semiImplicitForwardStep g hg hτ X) v i| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ |stateCoord X u i|) := by
  simpa [stateCoord_semiImplicitForwardStep] using
    WeightedGraph.abs_graphResolvent_le_sup g hg hτ (stateSlice X i) v

/-- Global $\ell^\infty$ nonexpansiveness across all vertices and coordinates for
`semiImplicitForwardStep`. -/
theorem abs_semiImplicitForwardStep_le_sup (g : V → V → ℝ) (hg : WeightedGraph.IsGraphWeight g)
    {τ : ℝ} (hτ : 0 ≤ τ) (X : EuclideanSpace ℝ (V × Fin k)) (v : V) (i : Fin k) :
    |semiImplicitForwardStep g hg hτ X (v, i)| ≤
      Finset.univ.sup' ⟨(v, i), Finset.mem_univ (v, i)⟩ (fun q : V × Fin k ↦ |X q|) := by
  have hV : Nonempty V := ⟨v⟩
  refine (abs_stateCoord_semiImplicitForwardStep_le_sup g hg hτ X v i).trans ?_
  exact Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
    Finset.le_sup' (fun q : V × Fin k ↦ |X q|) (Finset.mem_univ (u, i))

end UnconditionalForwardStep

/-! ### Signed Forward-Backward Solvability and Ostrowski--Reich SOR Convergence -/

section SignedSolvabilityAndSOR

variable {V : Type*}

private lemma sum_pos_sub_neg_eq [Fintype V] (f : V → ℝ) :
    (∑ u : V, max (f u) 0) - ∑ u : V, max (-f u) 0 = ∑ u : V, f u := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases le_total 0 (f u) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

private lemma sum_pos_add_neg_eq_abs (s : Finset V) (f : V → ℝ) :
    (∑ u ∈ s, max (f u) 0) + ∑ u ∈ s, max (-f u) 0 = ∑ u ∈ s, |f u| := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases le_total 0 (f u) with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

private lemma sum_erase_eq_sum_of_diag_zero [Fintype V] [DecidableEq V] {f : V → ℝ}
    {v : V} (hv : f v = 0) : ∑ u ∈ Finset.univ.erase v, f u = ∑ u : V, f u := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v), hv, zero_add]

/-- Exact row diagonal-dominance margin of `semiImplicitMatrix g τ`: when $\tau \ge 0$,
$g(v, v) = 0$, and $2 \tau \sum_u \max(-g(v, u), 0) \le 1$, the $v$-th row margin equals
$1 - 2 \tau \sum_u \max(-g(v, u), 0)$. -/
theorem rowDomMargin_semiImplicitMatrix_eq [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    {v : V} (hb : 2 * τ * ∑ u : V, max (-g v u) 0 ≤ 1) :
    (semiImplicitMatrix g τ).rowDomMargin v = 1 - 2 * τ * ∑ u : V, max (-g v u) 0 := by
  let P : ℝ := ∑ u : V, max (g v u) 0
  let N : ℝ := ∑ u : V, max (-g v u) 0
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hsum_g : ∑ u ∈ Finset.univ.erase v, g v u = P - N := by
    rw [sum_erase_eq_sum_of_diag_zero (hdiag v), ← sum_pos_sub_neg_eq (g v)]
  have hdiag_val : semiImplicitMatrix g τ v v = 1 + τ * (P - N) := by
    rw [semiImplicitMatrix_apply_eq, hsum_g]
  have hdiag_pos : 0 < semiImplicitMatrix g τ v v := by
    rw [hdiag_val]; have hτN : τ * N ≤ 1 / 2 := by dsimp [N] at hb ⊢; linarith
    nlinarith [mul_nonneg hτ hP_nn]
  have hoff_sum : (semiImplicitMatrix g τ).offDiagRowSum v = τ * (P + N) := by
    rw [Matrix.offDiagRowSum_def]
    calc ∑ u ∈ Finset.univ.erase v, ‖semiImplicitMatrix g τ v u‖
        = ∑ u ∈ Finset.univ.erase v, τ * |g v u| := Finset.sum_congr rfl fun u hu ↦ by
          rw [semiImplicitMatrix_apply_ne g τ (Finset.ne_of_mem_erase hu).symm,
            Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hτ]
      _ = τ * ∑ u ∈ Finset.univ.erase v, |g v u| := (Finset.mul_sum _ _ _).symm
      _ = τ * ((∑ u ∈ Finset.univ.erase v, max (g v u) 0) +
            ∑ u ∈ Finset.univ.erase v, max (-g v u) 0) := by rw [sum_pos_add_neg_eq_abs]
      _ = τ * (P + N) := by
          rw [sum_erase_eq_sum_of_diag_zero (by simp [hdiag v]),
            sum_erase_eq_sum_of_diag_zero (by simp [hdiag v])]
  rw [Matrix.rowDomMargin_def, Real.norm_of_nonneg hdiag_pos.le, hdiag_val, hoff_sum]
  dsimp [N]; ring

/-- Strict row diagonal dominance of `semiImplicitMatrix g τ` in the signed forward-backward
regime when $\tau \ge 0$, $g(v, v) = 0$, and $2 \tau \sum_u \max(-g(v, u), 0) < 1$ for all $v$. -/
theorem isStrictlyRowDiagDominant_semiImplicitMatrix [Fintype V] [DecidableEq V]
    {g : V → V → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) :
    (semiImplicitMatrix g τ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun v ↦ by
    rw [rowDomMargin_semiImplicitMatrix_eq hτ hdiag (hb v).le]; exact sub_pos.mpr (hb v)

/-- Determinant nonvanishing of `semiImplicitMatrix g τ` in the signed FBD regime. -/
theorem det_ne_zero_semiImplicitMatrix [Fintype V] [DecidableEq V] {g : V → V → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) : (semiImplicitMatrix g τ).det ≠ 0 :=
  (isStrictlyRowDiagDominant_semiImplicitMatrix hτ hdiag hb).det_ne_zero

/-- Unit invertibility of `semiImplicitMatrix g τ` in the signed FBD regime. -/
theorem isUnit_semiImplicitMatrix [Fintype V] [DecidableEq V] {g : V → V → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) : IsUnit (semiImplicitMatrix g τ) :=
  (isStrictlyRowDiagDominant_semiImplicitMatrix hτ hdiag hb).isUnit

/-- Unique solvability (`Matrix.mulVec` bijectivity) of `semiImplicitMatrix g τ` in the signed
FBD regime. -/
theorem mulVec_bijective_semiImplicitMatrix [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) :
    Function.Bijective (semiImplicitMatrix g τ).mulVec :=
  (isStrictlyRowDiagDominant_semiImplicitMatrix hτ hdiag hb).mulVec_bijective

/-- Varah's $\ell^\infty$ inverse bound for the signed FBD matrix `semiImplicitMatrix g τ`. -/
theorem norm_inv_mulVec_semiImplicitMatrix_le [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0) (hδ : 0 < δ)
    (hb : ∀ v, δ ≤ 1 - 2 * τ * ∑ u : V, max (-g v u) 0) (y : V → ℝ) :
    ‖(semiImplicitMatrix g τ)⁻¹ *ᵥ y‖ ≤ δ⁻¹ * ‖y‖ := by
  have hmargin : ∀ v, δ ≤ (semiImplicitMatrix g τ).rowDomMargin v := fun v ↦ by
    have hlt : 2 * τ * ∑ u : V, max (-g v u) 0 < 1 := by linarith [hb v]
    rw [rowDomMargin_semiImplicitMatrix_eq hτ hdiag hlt.le]; exact hb v
  exact Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hmargin y

/-- Symmetry of `g` makes `semiImplicitMatrix g τ` Hermitian (symmetric). -/
theorem isHermitian_semiImplicitMatrix [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    (hsymm : ∀ v u, g v u = g u v) (τ : ℝ) : (semiImplicitMatrix g τ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun v u ↦ ?_
  by_cases hvu : v = u; · subst hvu; simp
  · simp [hvu, Ne.symm hvu, hsymm u v]

private lemma semiImplicitMatrix_diag_pos [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) (v : V) :
    0 < semiImplicitMatrix g τ v v := by
  have hsum : ∑ u ∈ Finset.univ.erase v, g v u =
      (∑ u : V, max (g v u) 0) - ∑ u : V, max (-g v u) 0 := by
    rw [sum_erase_eq_sum_of_diag_zero (hdiag v), ← sum_pos_sub_neg_eq (g v)]
  rw [semiImplicitMatrix_apply_eq, hsum]
  nlinarith [hb v, mul_nonneg hτ (Finset.sum_nonneg (s := Finset.univ) fun u _ ↦
    le_max_right (g v u) 0)]

/-- Positive definiteness of `semiImplicitMatrix g τ` for symmetric signed FBD weights with
$2 \tau \sum_u \max(-g(v, u), 0) < 1$. -/
theorem posDef_semiImplicitMatrix [Fintype V] [DecidableEq V] {g : V → V → ℝ}
    (hsymm : ∀ v u, g v u = g u v) {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ v, g v v = 0)
    (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1) :
    (semiImplicitMatrix g τ).PosDef :=
  (isHermitian_semiImplicitMatrix hsymm τ).posDef_of_isStrictlyRowDiagDominant
    (fun v ↦ by simpa using (semiImplicitMatrix_diag_pos hτ hdiag hb v).le)
    (isStrictlyRowDiagDominant_semiImplicitMatrix hτ hdiag hb)

/-- Ostrowski--Reich SOR convergence for the signed FBD semi-implicit matrix: for every
$\omega \in (0, 2)$,
`spectralRadius ℂ (((semiImplicitMatrix g τ).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1`. -/
theorem spectralRadius_sorMatrix_semiImplicitMatrix_lt_one [Fintype V] [LinearOrder V]
    {g : V → V → ℝ} (hsymm : ∀ v u, g v u = g u v) {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiag : ∀ v, g v v = 0) (hb : ∀ v, 2 * τ * ∑ u : V, max (-g v u) 0 < 1)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    spectralRadius ℂ (((semiImplicitMatrix g τ).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1 := by
  let A : Matrix V V ℂ := (semiImplicitMatrix g τ).map Complex.ofReal
  have hH : A.IsHermitian := Matrix.IsHermitian.ext fun v u ↦ by
    have hvu := (isHermitian_semiImplicitMatrix hsymm τ).apply v u
    simp only [A, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal hvu
  have hdom : A.IsStrictlyRowDiagDominant := fun v ↦ by
    have hdiag_norm : ‖A v v‖ = ‖semiImplicitMatrix g τ v v‖ := by
      simp only [A, Matrix.map_apply, Complex.norm_real]
    have hoff_norm : A.offDiagRowSum v = (semiImplicitMatrix g τ).offDiagRowSum v := by
      simp only [Matrix.offDiagRowSum_def, A, Matrix.map_apply, Complex.norm_real]
    rw [hdiag_norm, hoff_norm]
    exact isStrictlyRowDiagDominant_semiImplicitMatrix hτ hdiag hb v
  have hdiag_pos : ∀ v : V, 0 < A v v := fun v ↦
    RCLike.pos_iff.mpr ⟨by simpa [A] using semiImplicitMatrix_diag_pos hτ hdiag hb v, by simp [A]⟩
  have hpos : A.PosDef :=
    hH.posDef_of_isStrictlyRowDiagDominant (fun v ↦ (RCLike.pos_iff.mp (hdiag_pos v)).1.le) hdom
  exact (hH.spectralRadius_sorMatrix_lt_one_iff_posDef hdiag_pos hω).mpr hpos

private lemma max_neg_anisotropic_fbd_le {α : Type*} [DecidableEq α] {k : ℕ}
    (epsPlus epsMinus : ℝ) (hp : 0 ≤ epsPlus) (hm : epsMinus ≤ 0) (label : V → α)
    {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i) (x : V → EuclideanSpace ℝ (Fin k)) (v u : V) :
    max (-anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x v u) 0 ≤
      if label v ≠ label u then -epsMinus else 0 := by
  by_cases hl : label v = label u
  · simp only [ne_eq, hl, not_true_eq_false, ↓reduceIte]
    have hsw : 0 ≤ fbdSwitch epsPlus epsMinus label v u := by
      rw [fbdSwitch_of_eq _ _ _ hl]; exact hp
    exact max_le (neg_nonpos.mpr (anisotropicDiffusionCoeff_nonneg hK x hsw)) le_rfl
  · simp only [ne_eq, hl, not_false_eq_true, ↓reduceIte]
    have hsw : fbdSwitch epsPlus epsMinus label v u ≤ 0 := by
      rw [fbdSwitch_of_ne _ _ _ hl]; exact hm
    have hle := le_anisotropicDiffusionCoeff hK x hsw
    have hsw2 : fbdSwitch epsPlus epsMinus label v u = epsMinus := fbdSwitch_of_ne _ _ _ hl
    rw [hsw2] at hle; exact max_le (by linarith) (by linarith)

/-- End-to-end FBD SOR convergence corollary for the paper's cluster-switched anisotropic
diffusion coefficients when the backward-diffusion step size satisfies
$2 \tau |\{u \in V \mid \mathrm{label}(v) \ne \mathrm{label}(u)\}| (-\varepsilon_-) < 1$. -/
theorem spectralRadius_sorMatrix_fbd_lt_one {α : Type*} [DecidableEq α] {k : ℕ} [Fintype V]
    [LinearOrder V] {epsPlus epsMinus : ℝ} (hp : 0 ≤ epsPlus) (hm : epsMinus ≤ 0)
    (label : V → α) {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i) (x : V → EuclideanSpace ℝ (Fin k))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v : V, 2 * τ * ((Finset.univ.filter fun u ↦ label v ≠ label u).card : ℝ) *
      (-epsMinus) < 1)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    let g := anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x
    spectralRadius ℂ (((semiImplicitMatrix g τ).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1 := by
  let g := anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x
  have hsymm := anisotropicDiffusionCoeff_symm (fbdSwitch_symm epsPlus epsMinus label) K x
  have hdiag := anisotropicDiffusionCoeff_self (fbdSwitch epsPlus epsMinus label) K x
  have hneg_bound : ∀ v : V, 2 * τ * ∑ u : V, max (-g v u) 0 < 1 := fun v ↦ by
    have hsum : ∑ u : V, max (-g v u) 0 ≤
        ((Finset.univ.filter fun u ↦ label v ≠ label u).card : ℝ) * (-epsMinus) := by
      refine (Finset.sum_le_sum fun u _ ↦
        max_neg_anisotropic_fbd_le epsPlus epsMinus hp hm label hK x v u).trans_eq ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hmul : 2 * τ * ∑ u : V, max (-g v u) 0 ≤
        2 * τ * ((Finset.univ.filter fun u ↦ label v ≠ label u).card : ℝ) * (-epsMinus) := by
      rw [mul_assoc (2 * τ)]; exact mul_le_mul_of_nonneg_left hsum (by linarith)
    exact hmul.trans_lt (hb v)
  exact spectralRadius_sorMatrix_semiImplicitMatrix_lt_one hsymm hτ hdiag hneg_bound hω

/-- Application-phase SOR convergence for `newcomerDiffusionCoeff`: edges incident to the
newcomer `w` use nonnegative forward thresholded diffusion, so only pairs of distinct labeled
vertices (`v ≠ w ∧ u ≠ w`) with `label v ≠ label u` contribute to the backward-diffusion
step-size bound. -/
theorem spectralRadius_sorMatrix_newcomer_lt_one {α : Type*} [DecidableEq α] {k : ℕ} [Fintype V]
    [LinearOrder V] {epsPlus epsMinus : ℝ} (hp : 0 ≤ epsPlus) (hm : epsMinus ≤ 0) (epsNew : ℝ)
    {K : Fin k → ℝ} (hK : ∀ i, 0 ≤ K i) (delta : ℝ) (label : V → α) (w : V)
    (x : V → EuclideanSpace ℝ (Fin k)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v : V, 2 * τ * (if v = w then 0
        else (((Finset.univ.erase w).filter fun u ↦ label v ≠ label u).card : ℝ)) *
      (-epsMinus) < 1) {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    let g := newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x
    spectralRadius ℂ (((semiImplicitMatrix g τ).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1 := by
  let g := newcomerDiffusionCoeff epsPlus epsMinus epsNew K delta label w x
  have hsymm := newcomerDiffusionCoeff_symm epsPlus epsMinus epsNew K delta label w x
  have hdiag := newcomerDiffusionCoeff_self epsPlus epsMinus epsNew K delta label w x
  have hneg_bound : ∀ v : V, 2 * τ * ∑ u : V, max (-g v u) 0 < 1 := fun v ↦ by
    by_cases hvw : v = w
    · have h0 : ∑ u : V, max (-g v u) 0 = 0 := Finset.sum_eq_zero fun u _ ↦ max_eq_right
        (neg_nonpos.mpr
          (newcomerDiffusionCoeff_nonneg_of_newcomer _ _ _ K delta label w x (Or.inl hvw)))
      rw [h0, mul_zero]; norm_num
    · have hpt : ∀ u : V, max (-g v u) 0 ≤
          if u ∈ (Finset.univ.erase w).filter (fun u ↦ label v ≠ label u) then -epsMinus
          else 0 := fun u ↦ by
        by_cases huw : u = w
        · rw [huw]
          simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            ↓reduceIte]
          exact max_le (neg_nonpos.mpr
            (newcomerDiffusionCoeff_nonneg_of_newcomer _ _ _ K delta label w x (Or.inr rfl)))
            le_rfl
        · have hle := max_neg_anisotropic_fbd_le epsPlus epsMinus hp hm label hK x v u
          rw [← newcomerDiffusionCoeff_apply_labeled epsPlus epsMinus epsNew K delta label w x
            hvw huw] at hle
          simpa [Finset.mem_filter, Finset.mem_erase, huw] using hle
      have hsum : ∑ u : V, max (-g v u) 0 ≤
          (((Finset.univ.erase w).filter fun u ↦ label v ≠ label u).card : ℝ) * (-epsMinus) :=
        (Finset.sum_le_sum fun u _ ↦ hpt u).trans_eq (by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul])
      have hmul : 2 * τ * ∑ u : V, max (-g v u) 0 ≤
          2 * τ * (((Finset.univ.erase w).filter fun u ↦ label v ≠ label u).card : ℝ) *
            (-epsMinus) := by
        rw [mul_assoc (2 * τ)]; exact mul_le_mul_of_nonneg_left hsum (by linarith)
      have hbv := hb v
      simp only [hvw, ↓reduceIte] at hbv
      exact hmul.trans_lt hbv
  exact spectralRadius_sorMatrix_semiImplicitMatrix_lt_one hsymm hτ hdiag hneg_bound hω

end SignedSolvabilityAndSOR

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

private noncomputable def twoClusterPoints : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1 / 4, 0]
  | 2 => WithLp.toLp 2 ![1, 1]
  | 3 => WithLp.toLp 2 ![3 / 4, 1]

private def twoClusterLabel : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Positive nontrivial FBD witness on `Fin 4` with two separated clusters in $[0, 1]^2$:
forward attraction inside each cluster, backward repulsion across clusters, strict row diagonal
dominance, positive definiteness, and SOR convergence for every $\omega \in (0, 2)$. -/
theorem exists_fin4_twoCluster_fbd_sor_witness :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (label : Fin 4 → Fin 2)
      (K : Fin 2 → ℝ) (epsPlus epsMinus τ : ℝ),
      (∀ (v : Fin 4) (i : Fin 2), x v i ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < epsPlus ∧ epsMinus < 0 ∧ 0 < τ ∧
      label 0 = label 1 ∧ label 2 = label 3 ∧ label 0 ≠ label 2 ∧
      let g := anisotropicDiffusionCoeff (fbdSwitch epsPlus epsMinus label) K x
      0 < g 0 1 ∧ g 0 2 < 0 ∧
      (semiImplicitMatrix g τ).IsStrictlyRowDiagDominant ∧ (semiImplicitMatrix g τ).PosDef ∧
      ∀ ω : ℝ, ω ∈ Set.Ioo (0 : ℝ) 2 →
        spectralRadius ℂ (((semiImplicitMatrix g τ).map Complex.ofReal).sorMatrix (ω : ℂ)) < 1 := by
  refine ⟨twoClusterPoints, twoClusterLabel, fun _ ↦ 1, 1, -1 / 8, 1 / 2, ?_,
    by norm_num, by norm_num, by norm_num, rfl, rfl, by decide, ?_⟩
  · intro v i; fin_cases v <;> fin_cases i <;> simp [twoClusterPoints] <;> norm_num
  · dsimp only
    let g := anisotropicDiffusionCoeff (fbdSwitch 1 (-1 / 8) twoClusterLabel)
      (fun _ : Fin 2 ↦ (1 : ℝ)) twoClusterPoints
    have hK : ∀ i : Fin 2, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
    have hsymm := anisotropicDiffusionCoeff_symm
      (fbdSwitch_symm 1 (-1 / 8) twoClusterLabel) (fun _ : Fin 2 ↦ (1 : ℝ)) twoClusterPoints
    have hdiag := anisotropicDiffusionCoeff_self
      (fbdSwitch 1 (-1 / 8) twoClusterLabel) (fun _ : Fin 2 ↦ (1 : ℝ)) twoClusterPoints
    have h01 : twoClusterLabel 0 = twoClusterLabel 1 := rfl
    have h02 : twoClusterLabel 0 ≠ twoClusterLabel 2 := by decide
    have hg01 : 0 < g 0 1 := by
      dsimp only [g]
      rw [anisotropicDiffusionCoeff_of_ne _ _ _ (by decide), fbdSwitch_of_eq _ _ _ h01]
      exact div_pos one_pos (by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i : Fin 2 ↦ fun _ ↦
          mul_nonneg zero_le_one (sq_nonneg (twoClusterPoints 1 i - twoClusterPoints 0 i))])
    have hg02 : g 0 2 < 0 := by
      dsimp only [g]
      rw [anisotropicDiffusionCoeff_of_ne _ _ _ (by decide), fbdSwitch_of_ne _ _ _ h02]
      exact div_neg_of_neg_of_pos (by norm_num) (by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun i : Fin 2 ↦ fun _ ↦
          mul_nonneg zero_le_one (sq_nonneg (twoClusterPoints 2 i - twoClusterPoints 0 i))])
    have hneg_bound : ∀ v : Fin 4, 2 * (1 / 2 : ℝ) * ∑ u : Fin 4, max (-g v u) 0 < 1 := fun v ↦ by
      have hsum : ∑ u : Fin 4, max (-g v u) 0 ≤
          ∑ u : Fin 4, if twoClusterLabel v ≠ twoClusterLabel u then -(-1 / 8 : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ ↦ max_neg_anisotropic_fbd_le 1 (-1 / 8)
          (by norm_num) (by norm_num) twoClusterLabel hK twoClusterPoints v u
      have hsum_lt : (∑ u : Fin 4,
          if twoClusterLabel v ≠ twoClusterLabel u then -(-1 / 8 : ℝ) else 0) < 1 := by
        fin_cases v <;> simp [Fin.sum_univ_four, twoClusterLabel] <;> norm_num
      linarith
    exact ⟨hg01, hg02,
      isStrictlyRowDiagDominant_semiImplicitMatrix (by norm_num) hdiag hneg_bound,
      posDef_semiImplicitMatrix hsymm (by norm_num) hdiag hneg_bound,
      fun _ hω ↦ spectralRadius_sorMatrix_semiImplicitMatrix_lt_one hsymm (by norm_num) hdiag
        hneg_bound hω⟩

private lemma fin2_semiImplicitMatrix_entries {g : Fin 2 → Fin 2 → ℝ}
    (hsymm : ∀ v u, g v u = g u v) (τ : ℝ) :
    semiImplicitMatrix g τ 0 0 = 1 + τ * g 0 1 ∧ semiImplicitMatrix g τ 1 1 = 1 + τ * g 0 1 ∧
      semiImplicitMatrix g τ 0 1 = -τ * g 0 1 ∧ semiImplicitMatrix g τ 1 0 = -τ * g 0 1 := by
  have h10 : g 1 0 = g 0 1 := hsymm 1 0
  refine ⟨by simp [semiImplicitMatrix_apply_eq, Fin.sum_univ_two],
    by simp [semiImplicitMatrix_apply_eq, Fin.sum_univ_two, h10],
    semiImplicitMatrix_apply_ne g τ (by decide),
    by rw [semiImplicitMatrix_apply_ne g τ (by decide), h10]⟩

private lemma fin2_semiImplicitMatrix_det_eq {g : Fin 2 → Fin 2 → ℝ}
    (hsymm : ∀ v u, g v u = g u v) (hnonpos : g 0 1 ≤ 0) (τ : ℝ) :
    (semiImplicitMatrix g τ).det = 1 - 2 * τ * |g 0 1| := by
  obtain ⟨h00, h11, h01, h10⟩ := fin2_semiImplicitMatrix_entries hsymm τ
  rw [Matrix.det_fin_two, h00, h11, h01, h10, abs_of_nonpos hnonpos]; ring

private lemma fin2_semiImplicitMatrix_quad_form {g : Fin 2 → Fin 2 → ℝ}
    (hsymm : ∀ v u, g v u = g u v) (hnonpos : g 0 1 ≤ 0) (τ : ℝ) :
    let v : Fin 2 → ℝ := ![1, -1]
    star v ⬝ᵥ ((semiImplicitMatrix g τ) *ᵥ v) = 2 * (1 - 2 * τ * |g 0 1|) := by
  obtain ⟨h00, h11, h01, h10⟩ := fin2_semiImplicitMatrix_entries hsymm τ
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_trivial, h00, h11, h01, h10, abs_of_nonpos hnonpos]; ring

/-- Sharpness at threshold $2 \tau |g(0, 1)| = 1$ on `Fin 2`: the semi-implicit matrix becomes
singular ($\det = 0$, not a unit, not positive definite). -/
theorem fin2_backward_sharpness_det_zero {g : Fin 2 → Fin 2 → ℝ} (hsymm : ∀ v u, g v u = g u v)
    (hnonpos : g 0 1 ≤ 0) (τ : ℝ) (hcrit : 2 * τ * |g 0 1| = 1) :
    (semiImplicitMatrix g τ).det = 0 ∧ ¬ IsUnit (semiImplicitMatrix g τ) ∧
      ¬ (semiImplicitMatrix g τ).PosDef := by
  have hdet : (semiImplicitMatrix g τ).det = 0 := by
    rw [fin2_semiImplicitMatrix_det_eq hsymm hnonpos τ, hcrit, sub_self]
  have hnot_unit : ¬ IsUnit (semiImplicitMatrix g τ) := fun hu ↦
    ((semiImplicitMatrix g τ).isUnit_iff_isUnit_det.mp hu).ne_zero hdet
  exact ⟨hdet, hnot_unit, fun hp ↦ hnot_unit hp.isUnit⟩

/-- Sharpness beyond threshold $2 \tau |g(0, 1)| > 1$ on `Fin 2`: positive definiteness fails. -/
theorem fin2_backward_sharpness_not_posDef {g : Fin 2 → Fin 2 → ℝ} (hsymm : ∀ v u, g v u = g u v)
    (hnonpos : g 0 1 ≤ 0) (τ : ℝ) (hsuper : 1 < 2 * τ * |g 0 1|) :
    ¬ (semiImplicitMatrix g τ).PosDef := by
  intro hpos
  let v : Fin 2 → ℝ := ![1, -1]
  have hv : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [v] at h
  have hlt := Matrix.PosDef.dotProduct_mulVec_pos hpos hv
  have hval := fin2_semiImplicitMatrix_quad_form hsymm hnonpos τ
  dsimp only [v] at hlt hval; linarith

/-- Instantiated `Fin 2` backward-only sharpness witness using `isotropicDiffusionCoeff` with
$\varepsilon \equiv -1$ and $K = 0$: singular at $\tau = 1/2$ ($2 \tau |g(0, 1)| = 1$) and
non-positive-definite (yet invertible) at $\tau = 3/4$ ($2 \tau |g(0, 1)| = 3/2 > 1$). -/
theorem exists_fin2_backward_sharpness_witness :
    let g := isotropicDiffusionCoeff (fun _ _ : Fin 2 ↦ (-1 : ℝ)) 0
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    (2 * (1 / 2 : ℝ) * |g 0 1| = 1 ∧ (semiImplicitMatrix g (1 / 2)).det = 0 ∧
      ¬ IsUnit (semiImplicitMatrix g (1 / 2)) ∧ ¬ (semiImplicitMatrix g (1 / 2)).PosDef) ∧
    (1 < 2 * (3 / 4 : ℝ) * |g 0 1| ∧ (semiImplicitMatrix g (3 / 4)).det ≠ 0 ∧
      ¬ (semiImplicitMatrix g (3 / 4)).PosDef) := by
  let eps : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -1
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let g := isotropicDiffusionCoeff eps 0 x
  have hsymm : ∀ v u, g v u = g u v := isotropicDiffusionCoeff_symm (fun _ _ ↦ rfl) 0 x
  have hg01 : g 0 1 = -1 := by simp [g, eps, isotropicDiffusionCoeff_of_ne]
  have hnonpos : g 0 1 ≤ 0 := by rw [hg01]; norm_num
  have hcrit : 2 * (1 / 2 : ℝ) * |g 0 1| = 1 := by rw [hg01]; norm_num
  have hsuper : 1 < 2 * (3 / 4 : ℝ) * |g 0 1| := by rw [hg01]; norm_num
  have hdet_ne : (semiImplicitMatrix g (3 / 4)).det ≠ 0 := by
    rw [fin2_semiImplicitMatrix_det_eq hsymm hnonpos (3 / 4), hg01]; norm_num
  exact ⟨⟨hcrit, fin2_backward_sharpness_det_zero hsymm hnonpos (1 / 2) hcrit⟩,
    ⟨hsuper, hdet_ne, fin2_backward_sharpness_not_posDef hsymm hnonpos (3 / 4) hsuper⟩⟩

end Witnesses

end Papers.arxiv_2108_04327
