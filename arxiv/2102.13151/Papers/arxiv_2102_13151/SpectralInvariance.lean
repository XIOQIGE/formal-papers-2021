module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2102_13151.EquitablePartition

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Invariance and Block-Subspace Decomposition of the Infection Rate Matrix

This module formalizes the spectral invariance theory, the canonical zero/nonzero eigenvalue
subspace decomposition $\mathcal{V} = \mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$, the infection
rate matrix decomposition $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$, and the $3$-node weighted
equitable-partition decomposition example from Section 3 and Appendices A and B of Bastian Prasse,
Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a geometric
approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Quadratic scaling and linear $B$-invariance**:
   - Under `NimfaAssumption1 δ V` and `IsNimfaInvariantSubspace δ B V`, scaling $v \mapsto \gamma v$
     separates the linear and quadratic parts of $f_{\mathrm{NIMFA}}$, yielding
     $w^T \mathrm{diag}(v) B v = 0$ (`inner_diagVecMul_toEuclideanLin_eq_zero`), $w^T B v = 0$
     (`inner_toEuclideanLin_eq_zero_of_isNimfaInvariantSubspace`), $B(\mathcal{V}) \subseteq
     \mathcal{V}$ (`toEuclideanLin_mem_of_isNimfaInvariantSubspace`), and, when $B$ is symmetric,
     $B(\mathcal{V}^\perp) \subseteq \mathcal{V}^\perp$
     (`toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace`).
2. **Simultaneous eigenbasis of $\mathcal{V}$ and $\mathcal{V}^\perp$**:
   - Decreasingly ordered eigenvalues $\lambda_1 \ge \dots \ge \lambda_N$ (`orderedEigenvalues`) and
     permutation-indexed orthonormal eigenbasis spanning $\mathcal{V}$ on the first $m$ indices and
     $\mathcal{V}^\perp$ on the remaining $N - m$ indices
     (`exists_eigenbasis_perm_of_isNimfaInvariantSubspace`).
3. **Canonical subspaces $\mathcal{V}_0$ and $\mathcal{V}_{\neq 0}$**:
   - Intrinsic definitions $\mathcal{V}_0 = \mathcal{V} \cap \ker B$ (`invariantZeroSubspace`) and
     $\mathcal{V}_{\neq 0} = \mathcal{V} \cap \mathcal{V}_0^\perp$ (`invariantNonzeroSubspace`),
     orthogonal direct-sum decomposition $\mathcal{V} = \mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$,
     bijective action of $B$ on $\mathcal{V}_{\neq 0}$, and span characterizations in any Lemma 1
     eigenbasis.
4. **Block-subspace decomposition $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$ and $3$-node
   example**:
   - Mode-subspace matrix $Y M Y^T$ (`modeSubspaceMatrix`), additive decomposition
     $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$
     (`exists_matrix_decomposition_of_isNimfaInvariantSubspace`), invariance of NIMFA dynamics on
     $\mathcal{V}$ with respect to $B_{\mathcal{V}^\perp}$, and the $3$-node parametric matrix
     `example3Matrix` together with its equitable partition, quotient matrix, erratum witness, and
     explicit $B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$ splitting.

## Main declarations

* `Papers.«arxiv-2102.13151».inner_diagVecMul_toEuclideanLin_eq_zero`,
  `Papers.«arxiv-2102.13151».toEuclideanLin_mem_of_isNimfaInvariantSubspace`,
  `Papers.«arxiv-2102.13151».toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace`
* `Papers.«arxiv-2102.13151».orderedEigenvalues`,
  `Papers.«arxiv-2102.13151».exists_eigenbasis_perm_of_isNimfaInvariantSubspace`
* `Papers.«arxiv-2102.13151».invariantZeroSubspace`,
  `Papers.«arxiv-2102.13151».invariantNonzeroSubspace`,
  `Papers.«arxiv-2102.13151».invariantNonzeroSubspace_sup_invariantZeroSubspace`
* `Papers.«arxiv-2102.13151».modeSubspaceMatrix`,
  `Papers.«arxiv-2102.13151».exists_matrix_decomposition_of_isNimfaInvariantSubspace`,
  `Papers.«arxiv-2102.13151».nimfaField_eq_of_modeSubspaceMatrix_eq`
* `Papers.«arxiv-2102.13151».example3Matrix`, `Papers.«arxiv-2102.13151».example3Partition`,
  `Papers.«arxiv-2102.13151».example3OrthMode`,
  `Papers.«arxiv-2102.13151».quotientMatrix_example3Matrix`,
  `Papers.«arxiv-2102.13151».example3Matrix_quotientMatrix_erratum_counterexample`,
  `Papers.«arxiv-2102.13151».example3Matrix_eq_add_modeSubspaceMatrix`

## Source correspondence

* `\label{ljnljnlss}`, `\label{quadratic_condition}`, `\label{lkjnlsdassa}`
  (`main.tex:1080-1113`): `inner_toEuclideanLin_eq_inner_diagVecMul`,
  `inner_diagVecMul_toEuclideanLin_eq_zero`,
  `inner_toEuclideanLin_eq_zero_of_isNimfaInvariantSubspace`,
  `toEuclideanLin_mem_of_isNimfaInvariantSubspace`,
  `toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace`
* `\label{diag_B}`, `\label{lemma:invariance}` (`main.tex:315-327`, `main.tex:1113-1208`):
  `orderedEigenvalues`, `orderedEigenvalues_antitone`,
  `exists_eigenbasis_perm_of_isNimfaInvariantSubspace`,
  `exists_eigenbasis_perm_of_nimfaAssumption4`
* `\label{V_0_def}`, `\label{sdfasgrfasfasdfasdf}` (`main.tex:328-341`):
  `invariantZeroSubspace`, `invariantNonzeroSubspace`,
  `invariantNonzeroSubspace_sup_invariantZeroSubspace`,
  `disjoint_invariantNonzeroSubspace_invariantZeroSubspace`,
  `invariantNonzeroSubspace_eq_span_eigenbasis`,
  `invariantZeroSubspace_eq_span_eigenbasis`
* `\label{lemma:B_decomposition}` (`main.tex:342-369`, `main.tex:1209-1232`):
  `modeSubspaceMatrix`, `exists_matrix_decomposition_of_isNimfaInvariantSubspace`,
  `nimfaField_eq_of_toEuclideanLin_eq_on`, `nimfaField_eq_of_modeSubspaceMatrix_eq`
* `\label{ljnagergerg}` (`main.tex:371-416`): `example3Matrix`, `example3Partition`,
  `example3OrthMode`, `isEquitable_example3Matrix`, `quotientMatrix_example3Matrix`,
  `example3Matrix_quotientMatrix_erratum_counterexample`,
  `modeSubspaceMatrix_example3_V`, `modeSubspaceMatrix_example3_Vbot`,
  `example3Matrix_eq_add_modeSubspaceMatrix`, `toEuclideanLin_example3Matrix_orthMode`

## Formalization notes

* In Example 3 (`\label{ljnagergerg}`, `main.tex:383-386`), the $2 \times 2$ quotient matrix
  $B^\pi$ for $\pi = \{\{1, 2\}, \{3\}\}$ is displayed as
  $\begin{pmatrix} d_{11} & d_{12} \\ d_{12} & d_{22} \end{pmatrix}$. By `\label{khbrffdg}`
  ($(B^\pi)_{pl} = \sum_{k \in \mathcal{N}_l} \beta_{ik}$ for $i \in \mathcal{N}_p$), summing row
  $1$ or $2$ over $\mathcal{N}_1 = \{1, 2\}$ gives $(d_{11} + \xi) + (d_{11} - \xi) = 2 d_{11}$ and
  summing row $3$ over $\mathcal{N}_1$ gives $d_{12} + d_{12} = 2 d_{12}$, so
  $B^\pi = \begin{pmatrix} 2 d_{11} & d_{12} \\ 2 d_{12} & d_{22} \end{pmatrix}$
  (`quotientMatrix_example3Matrix`, `example3Matrix_quotientMatrix_erratum_counterexample`), while
  the subsequent $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$ formulas (`main.tex:390-413`) hold
  exactly as printed (`example3Matrix_eq_add_modeSubspaceMatrix`).
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix
open scoped RealInnerProductSpace

/-! ### Quadratic scaling and linear $B$-invariance of $\mathcal{V}$ and $\mathcal{V}^\perp$ -/

/-- Under `NimfaAssumption1 δ V` and `IsNimfaInvariantSubspace δ B V`, every $v \in \mathcal{V}$
and $w \in \mathcal{V}^\perp$ satisfy $w^T B v = w^T \mathrm{diag}(v) B v$. -/
theorem inner_toEuclideanLin_eq_inner_diagVecMul {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hinv : IsNimfaInvariantSubspace δ B V)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ V)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Vᗮ) :
    ⟪w, B.toEuclideanLin v⟫ = ⟪w, diagVecMul v (B.toEuclideanLin v)⟫ := by
  have hSv : (curingMatrix δ).toEuclideanLin v ∈ V := (nimfaAssumption1_iff δ V).mp h1 v hv
  have hwS : ⟪w, (curingMatrix δ).toEuclideanLin v⟫ = 0 :=
    (Submodule.mem_orthogonal' V w).mp hw _ hSv
  have hwf : ⟪w, nimfaField δ B v⟫ = 0 :=
    (isNimfaInvariantSubspace_iff_inner_orthogonal_eq_zero δ B V).mp hinv v hv w hw
  rw [nimfaField_eq_sub_diagVecMul, inner_sub_right, inner_sub_right, hwS, sub_zero,
    sub_eq_zero] at hwf
  exact hwf

/-- Quadratic orthogonality identity $w^T \mathrm{diag}(v) B v = 0$ for all $v \in \mathcal{V}$ and
$w \in \mathcal{V}^\perp$ when $\mathcal{V}$ is invariant under $S$ and $f_{\mathrm{NIMFA}}$. -/
theorem inner_diagVecMul_toEuclideanLin_eq_zero {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hinv : IsNimfaInvariantSubspace δ B V)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ V)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Vᗮ) :
    ⟪w, diagVecMul v (B.toEuclideanLin v)⟫ = 0 := by
  have h_one := inner_toEuclideanLin_eq_inner_diagVecMul h1 hinv hv hw
  have h_two := inner_toEuclideanLin_eq_inner_diagVecMul h1 hinv (V.smul_mem (2 : ℝ) hv) hw
  rw [map_smul, real_inner_smul_right, smul_diagVecMul, diagVecMul_smul, smul_smul,
    real_inner_smul_right] at h_two
  linarith

/-- Linear orthogonality identity $w^T B v = 0$ for all $v \in \mathcal{V}$ and
$w \in \mathcal{V}^\perp$ when $\mathcal{V}$ is invariant under $S$ and $f_{\mathrm{NIMFA}}$. -/
theorem inner_toEuclideanLin_eq_zero_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hinv : IsNimfaInvariantSubspace δ B V)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ V)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Vᗮ) :
    ⟪w, B.toEuclideanLin v⟫ = 0 := by
  rw [inner_toEuclideanLin_eq_inner_diagVecMul h1 hinv hv hw]
  exact inner_diagVecMul_toEuclideanLin_eq_zero h1 hinv hv hw

/-- Under `NimfaAssumption1 δ V`, any NIMFA-invariant subspace $\mathcal{V}$ is an invariant
subspace of the infection rate matrix $B$: $B v \in \mathcal{V}$ for all $v \in \mathcal{V}$. -/
theorem toEuclideanLin_mem_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hinv : IsNimfaInvariantSubspace δ B V)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ V) :
    B.toEuclideanLin v ∈ V := by
  rw [← Submodule.orthogonal_orthogonal V]
  refine (Submodule.mem_orthogonal' Vᗮ (B.toEuclideanLin v)).mpr fun w hw ↦ ?_
  rw [real_inner_comm]
  exact inner_toEuclideanLin_eq_zero_of_isNimfaInvariantSubspace h1 hinv hv hw

/-- When $B$ is symmetric and $\mathcal{V}$ satisfies `NimfaAssumption1 δ V` and
`IsNimfaInvariantSubspace δ B V`, the orthogonal complement $\mathcal{V}^\perp$ is also invariant
under $B$: $B w \in \mathcal{V}^\perp$ for all $w \in \mathcal{V}^\perp$. -/
theorem toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hB : B.IsSymm) (hinv : IsNimfaInvariantSubspace δ B V)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ Vᗮ) :
    B.toEuclideanLin w ∈ Vᗮ := by
  refine (Submodule.mem_orthogonal' V (B.toEuclideanLin w)).mpr fun v hv ↦ ?_
  rw [inner_toEuclideanLin_left_of_isSymm hB w v]
  exact inner_toEuclideanLin_eq_zero_of_isNimfaInvariantSubspace h1 hinv hv hw

/-! ### Simultaneous eigenbasis of $\mathcal{V}$ and $\mathcal{V}^\perp$ (Lemma 1) -/

/-- Decreasingly ordered real eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_N$ of a
symmetric $N \times N$ real matrix $B$, indexed by `Fin N`. -/
noncomputable def orderedEigenvalues {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    Fin N → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))

theorem orderedEigenvalues_def {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    orderedEigenvalues hB =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hB)).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) := by
  rfl

@[simp, grind =]
theorem orderedEigenvalues_apply {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm)
    (i : Fin N) :
    orderedEigenvalues hB i =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hB)).eigenvalues
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i := by
  rfl

/-- The eigenvalue sequence `orderedEigenvalues hB` is decreasing (`Antitone`):
$\lambda_i \ge \lambda_j$ whenever $i \le j$. -/
theorem orderedEigenvalues_antitone {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) :
    Antitone (orderedEigenvalues hB) := by
  rw [orderedEigenvalues_def]
  exact LinearMap.IsSymmetric.eigenvalues_antitone _ _

private theorem card_eigenvalue_fiber_eq_finrank_eigenspace {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm)
    {u : Fin N → EuclideanSpace ℝ (Fin N)} (hu : Orthonormal ℝ u)
    {μ : Fin N → ℝ} (hBu : ∀ k : Fin N, B.toEuclideanLin (u k) = μ k • u k) (r : ℝ) :
    Fintype.card {k : Fin N // μ k = r} =
      Module.finrank ℝ (Module.End.eigenspace B.toEuclideanLin r) := by
  by_cases hN : N = 0
  · subst hN
    rw [Fintype.card_eq_zero]
    symm
    exact Module.finrank_zero_of_subsingleton
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    have hdim : Fintype.card (Fin N) = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    let b : Module.Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
      basisOfOrthonormalOfCardEqFinrank hu hdim
    have hb_coe : (b : Fin N → EuclideanSpace ℝ (Fin N)) = u :=
      coe_basisOfOrthonormalOfCardEqFinrank hu hdim
    let g : {k : Fin N // μ k = r} → EuclideanSpace ℝ (Fin N) := fun k ↦ u k.1
    have hg_orth : Orthonormal ℝ g := hu.comp Subtype.val Subtype.val_injective
    have heig : Module.End.eigenspace B.toEuclideanLin r = Submodule.span ℝ (Set.range g) := by
      apply le_antisymm
      · intro v hv
        have hTv : B.toEuclideanLin v = r • v := Module.End.mem_eigenspace_iff.mp hv
        have hv_sum : ∑ k : Fin N, b.repr v k • u k = v := by
          simpa only [hb_coe, Finset.univ_eq_attach] using b.sum_repr v
        have hcoeff (k : Fin N) : b.repr v k = ⟪u k, v⟫ := by
          conv_rhs => rw [← hv_sum]
          exact (hu.inner_right_fintype (fun j ↦ b.repr v j) k).symm
        have hrepr : ∑ k : Fin N, ⟪u k, v⟫ • u k = v := by
          simpa only [hcoeff] using hv_sum
        rw [← hrepr]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        by_cases hkr : μ k = r
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hkr⟩, rfl⟩)
        · have horth : ⟪u k, v⟫ = 0 := by
            have h1 : ⟪B.toEuclideanLin (u k), v⟫ = μ k * ⟪u k, v⟫ := by
              rw [hBu k, real_inner_smul_left]
            have h2 : ⟪B.toEuclideanLin (u k), v⟫ = r * ⟪u k, v⟫ := by
              rw [inner_toEuclideanLin_left_of_isSymm hB, hTv, real_inner_smul_right]
            have hsub : (μ k - r) * ⟪u k, v⟫ = 0 := by linarith
            exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hkr)
          rw [horth, zero_smul]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨⟨k, rfl⟩, rfl⟩
        exact Module.End.mem_eigenspace_iff.mpr (hBu k)
    rw [heig, finrank_span_eq_card hg_orth.linearIndependent]

/-- **Lemma 1** (`\label{lemma:invariance}`): If $B$ is symmetric and $\mathcal{V} \subseteq
\mathbb{R}^N$ satisfies `NimfaAssumption1 δ V` and `IsNimfaInvariantSubspace δ B V`, then there
exist a permutation $\phi : \mathrm{Fin}\, N \simeq \mathrm{Fin}\, N$ and an orthonormal basis of
eigenvectors $x_1, \dots, x_N$ of $B$ corresponding to the decreasingly ordered eigenvalues
$\lambda_1 \ge \dots \ge \lambda_N$ (`orderedEigenvalues hB`) such that
$\mathcal{V} = \mathrm{span}\{x_{\phi(k)} \mid k < \dim \mathcal{V}\}$ and
$\mathcal{V}^\perp = \mathrm{span}\{x_{\phi(k)} \mid \dim \mathcal{V} \le k\}$. -/
theorem exists_eigenbasis_perm_of_isNimfaInvariantSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hB : B.IsSymm) (hinv : IsNimfaInvariantSubspace δ B V) :
    ∃ (φ : Fin N ≃ Fin N) (x : Fin N → EuclideanSpace ℝ (Fin N)),
      Orthonormal ℝ x ∧
      (∀ i : Fin N, B.toEuclideanLin (x i) = orderedEigenvalues hB i • x i) ∧
      V = Submodule.span ℝ {v | ∃ k : Fin N, k.val < Module.finrank ℝ V ∧ x (φ k) = v} ∧
      Vᗮ = Submodule.span ℝ {w | ∃ k : Fin N, Module.finrank ℝ V ≤ k.val ∧ x (φ k) = w} := by
  let hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hT_symm : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB_herm
  have hinvV : ∀ v ∈ V, B.toEuclideanLin v ∈ V :=
    fun _ hv ↦ toEuclideanLin_mem_of_isNimfaInvariantSubspace h1 hinv hv
  have hinvVbot : ∀ w ∈ Vᗮ, B.toEuclideanLin w ∈ Vᗮ :=
    fun _ hw ↦ toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace h1 hB hinv hw
  let m := Module.finrank ℝ V
  let n := Module.finrank ℝ Vᗮ
  have hmn : m + n = N := by
    simpa only [m, n, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal V
  have hT₁ : (B.toEuclideanLin.restrict hinvV).IsSymmetric := hT_symm.restrict_invariant hinvV
  have hT₂ : (B.toEuclideanLin.restrict hinvVbot).IsSymmetric :=
    hT_symm.restrict_invariant hinvVbot
  let b₁ : OrthonormalBasis (Fin m) ℝ V := hT₁.eigenvectorBasis rfl
  let μ₁ : Fin m → ℝ := hT₁.eigenvalues rfl
  let b₂ : OrthonormalBasis (Fin n) ℝ Vᗮ := hT₂.eigenvectorBasis rfl
  let μ₂ : Fin n → ℝ := hT₂.eigenvalues rfl
  let e : Fin N ≃ Fin m ⊕ Fin n :=
    (Fin.castOrderIso hmn.symm).toEquiv.trans finSumFinEquiv.symm
  let u : Fin N → EuclideanSpace ℝ (Fin N) := fun k ↦
    match e k with
    | Sum.inl i => (b₁ i : EuclideanSpace ℝ (Fin N))
    | Sum.inr j => (b₂ j : EuclideanSpace ℝ (Fin N))
  let μ : Fin N → ℝ := fun k ↦
    match e k with
    | Sum.inl i => μ₁ i
    | Sum.inr j => μ₂ j
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro k l
    have heq_iff : (k = l) ↔ (e k = e l) := e.injective.eq_iff.symm
    dsimp only [u]
    rcases hek : e k with i₁ | j₁ <;> rcases hel : e l with i₂ | j₂
    · have hkl : (k = l) ↔ (i₁ = i₂) := by rw [heq_iff, hek, hel, Sum.inl.injEq]
      simp only [hkl]
      simpa using orthonormal_iff_ite.mp b₁.orthonormal i₁ i₂
    · have hkl : k ≠ l := by intro h; rw [heq_iff, hek, hel] at h; cases h
      simp only [hkl, ↓reduceIte]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' V (b₂ j₂).1).mp (b₂ j₂).2 (b₁ i₁).1 (b₁ i₁).2
    · have hkl : k ≠ l := by intro h; rw [heq_iff, hek, hel] at h; cases h
      simp only [hkl, ↓reduceIte]
      exact (Submodule.mem_orthogonal' V (b₂ j₁).1).mp (b₂ j₁).2 (b₁ i₂).1 (b₁ i₂).2
    · have hkl : (k = l) ↔ (j₁ = j₂) := by rw [heq_iff, hek, hel, Sum.inr.injEq]
      simp only [hkl]
      simpa using orthonormal_iff_ite.mp b₂.orthonormal j₁ j₂
  have hBu : ∀ k : Fin N, B.toEuclideanLin (u k) = μ k • u k := by
    intro k
    dsimp only [u, μ]
    rcases e k with i | j
    · exact congr_arg Subtype.val (hT₁.apply_eigenvectorBasis rfl i)
    · exact congr_arg Subtype.val (hT₂.apply_eigenvectorBasis rfl j)
  have hdimN : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)
  let x₀ : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ (hT_symm.eigenvectorBasis hdimN) i
  have hx₀_orth : Orthonormal ℝ x₀ := (hT_symm.eigenvectorBasis hdimN).orthonormal
  have hBx₀ : ∀ i : Fin N, B.toEuclideanLin (x₀ i) = orderedEigenvalues hB i • x₀ i := by
    intro i
    rw [orderedEigenvalues_apply]
    exact hT_symm.apply_eigenvectorBasis hdimN i
  have hcard : ∀ r : ℝ,
      Fintype.card {k : Fin N // μ k = r} =
        Fintype.card {i : Fin N // orderedEigenvalues hB i = r} := fun r ↦
    (card_eigenvalue_fiber_eq_finrank_eigenspace hB hu_orth hBu r).trans
      (card_eigenvalue_fiber_eq_finrank_eigenspace hB hx₀_orth hBx₀ r).symm
  let φ : Fin N ≃ Fin N := Equiv.ofFiberEquiv fun r ↦ Fintype.equivOfCardEq (hcard r)
  have hφ_map : ∀ k : Fin N, orderedEigenvalues hB (φ k) = μ k :=
    Equiv.ofFiberEquiv_map _
  let x : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ u (φ.symm i)
  refine ⟨φ, x, hu_orth.comp φ.symm φ.symm.injective, ?_, ?_, ?_⟩
  · intro i
    dsimp only [x]
    rw [hBu (φ.symm i), ← hφ_map (φ.symm i), φ.apply_symm_apply]
  · have hset₁ : {v | ∃ k : Fin N, k.val < m ∧ x (φ k) = v} =
        Set.range (fun i : Fin m ↦ (b₁ i : EuclideanSpace ℝ (Fin N))) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range, x, φ.symm_apply_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hek : e k = Sum.inl ⟨k.val, hk⟩ := by
          apply e.symm.injective
          rw [e.symm_apply_apply]
          ext
          simp [e]
        exact ⟨⟨k.val, hk⟩, by simp [u, hek]⟩
      · rintro ⟨i, rfl⟩
        let k : Fin N := e.symm (Sum.inl i)
        have hk_val : k.val = i.val := by simp [k, e]
        exact ⟨k, hk_val ▸ i.isLt, by simp [u, k]⟩
    rw [hset₁]
    have hspan₁ := b₁.toBasis.span_eq
    have hmap := congr_arg (Submodule.map V.subtype) hspan₁
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      ← Set.range_comp] at hmap
    exact hmap.symm
  · have hset₂ : {w | ∃ k : Fin N, m ≤ k.val ∧ x (φ k) = w} =
        Set.range (fun j : Fin n ↦ (b₂ j : EuclideanSpace ℝ (Fin N))) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_range, x, φ.symm_apply_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hlt : k.val - m < n := by omega
        have hek : e k = Sum.inr ⟨k.val - m, hlt⟩ := by
          apply e.symm.injective
          rw [e.symm_apply_apply]
          ext
          simp [e]
          omega
        exact ⟨⟨k.val - m, hlt⟩, by simp [u, hek]⟩
      · rintro ⟨j, rfl⟩
        let k : Fin N := e.symm (Sum.inr j)
        have hk_val : k.val = m + j.val := by simp [k, e]
        exact ⟨k, by omega, by simp [u, k]⟩
    rw [hset₂]
    have hspan₂ := b₂.toBasis.span_eq
    have hmap := congr_arg (Submodule.map Vᗮ.subtype) hspan₂
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      ← Set.range_comp] at hmap
    exact hmap.symm

/-- Specialization of Lemma 1 under `NimfaAssumption4 B`. -/
theorem exists_eigenbasis_perm_of_nimfaAssumption4 {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (h4 : NimfaAssumption4 B)
    (hinv : IsNimfaInvariantSubspace δ B V) :
    ∃ (φ : Fin N ≃ Fin N) (x : Fin N → EuclideanSpace ℝ (Fin N)),
      Orthonormal ℝ x ∧
      (∀ i : Fin N, B.toEuclideanLin (x i) =
        orderedEigenvalues ((nimfaAssumption4_iff B).mp h4).1 i • x i) ∧
      V = Submodule.span ℝ {v | ∃ k : Fin N, k.val < Module.finrank ℝ V ∧ x (φ k) = v} ∧
      Vᗮ = Submodule.span ℝ {w | ∃ k : Fin N, Module.finrank ℝ V ≤ k.val ∧ x (φ k) = w} :=
  exists_eigenbasis_perm_of_isNimfaInvariantSubspace h1 ((nimfaAssumption4_iff B).mp h4).1 hinv

/-! ### Canonical zero and nonzero eigenvalue subspaces $\mathcal{V}_0$ and $\mathcal{V}_{\neq 0}$
-/

/-- The zero-eigenvalue subspace $\mathcal{V}_0 = \mathcal{V} \cap \ker B$ inside a subspace
$\mathcal{V} \subseteq \mathbb{R}^N$. -/
noncomputable def invariantZeroSubspace {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  V ⊓ LinearMap.ker B.toEuclideanLin

theorem invariantZeroSubspace_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantZeroSubspace B V = V ⊓ LinearMap.ker B.toEuclideanLin := by
  rfl

@[simp, grind =]
theorem mem_invariantZeroSubspace_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ invariantZeroSubspace B V ↔ v ∈ V ∧ B.toEuclideanLin v = 0 := by
  rfl

/-- The nonzero-eigenvalue subspace $\mathcal{V}_{\neq 0} = \mathcal{V} \cap \mathcal{V}_0^\perp$
inside a subspace $\mathcal{V} \subseteq \mathbb{R}^N$. -/
noncomputable def invariantNonzeroSubspace {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  V ⊓ (invariantZeroSubspace B V)ᗮ

theorem invariantNonzeroSubspace_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantNonzeroSubspace B V = V ⊓ (invariantZeroSubspace B V)ᗮ := by
  rfl

@[simp, grind =]
theorem mem_invariantNonzeroSubspace_iff {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ invariantNonzeroSubspace B V ↔ v ∈ V ∧ v ∈ (invariantZeroSubspace B V)ᗮ := by
  rfl

/-- $\mathcal{V}_0 \subseteq \mathcal{V}$. -/
theorem invariantZeroSubspace_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantZeroSubspace B V ≤ V :=
  inf_le_left

/-- $\mathcal{V}_0 \subseteq \ker B$. -/
theorem invariantZeroSubspace_le_ker {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantZeroSubspace B V ≤ LinearMap.ker B.toEuclideanLin :=
  inf_le_right

/-- $\mathcal{V}_{\neq 0} \subseteq \mathcal{V}$. -/
theorem invariantNonzeroSubspace_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantNonzeroSubspace B V ≤ V :=
  inf_le_left

/-- Every vector in $\mathcal{V}_{\neq 0}$ is orthogonal to every vector in $\mathcal{V}_0$. -/
theorem inner_eq_zero_of_mem_invariantNonzeroSubspace {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {u z : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ invariantNonzeroSubspace B V) (hz : z ∈ invariantZeroSubspace B V) :
    ⟪u, z⟫ = 0 :=
  (Submodule.mem_orthogonal' (invariantZeroSubspace B V) u).mp hu.2 z hz

/-- The subspaces $\mathcal{V}_{\neq 0}$ and $\mathcal{V}_0$ have trivial intersection. -/
theorem disjoint_invariantNonzeroSubspace_invariantZeroSubspace {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Disjoint (invariantNonzeroSubspace B V) (invariantZeroSubspace B V) := by
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_invariantNonzeroSubspace hx₁ hx₂)

/-- Orthogonal direct-sum decomposition
$\mathcal{V} = \mathcal{V}_{\neq 0} \oplus \mathcal{V}_0$. -/
theorem invariantNonzeroSubspace_sup_invariantZeroSubspace {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    invariantNonzeroSubspace B V ⊔ invariantZeroSubspace B V = V := by
  apply le_antisymm
  · exact sup_le (invariantNonzeroSubspace_le B V) (invariantZeroSubspace_le B V)
  · intro v hv
    let z : EuclideanSpace ℝ (Fin N) := (invariantZeroSubspace B V).starProjection v
    have hz₀ : z ∈ invariantZeroSubspace B V :=
      Submodule.starProjection_apply_mem (invariantZeroSubspace B V) v
    have hzV : z ∈ V := invariantZeroSubspace_le B V hz₀
    have hu : v - z ∈ invariantNonzeroSubspace B V :=
      ⟨V.sub_mem hv hzV, Submodule.sub_starProjection_mem_orthogonal v⟩
    have hsum : (v - z) + z = v := sub_add_cancel v z
    exact hsum ▸ Submodule.add_mem_sup hu hz₀

/-- Dimension identity $\dim \mathcal{V} = \dim \mathcal{V}_{\neq 0} + \dim \mathcal{V}_0$. -/
theorem finrank_eq_finrank_invariantNonzeroSubspace_add_invariantZeroSubspace {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Module.finrank ℝ V =
      Module.finrank ℝ (invariantNonzeroSubspace B V) +
        Module.finrank ℝ (invariantZeroSubspace B V) := by
  have hsup := invariantNonzeroSubspace_sup_invariantZeroSubspace B V
  have hinf : invariantNonzeroSubspace B V ⊓ invariantZeroSubspace B V = ⊥ :=
    (disjoint_invariantNonzeroSubspace_invariantZeroSubspace B V).eq_bot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (invariantNonzeroSubspace B V) (invariantZeroSubspace B V)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  exact hdim

/-- Under `NimfaAssumption1 δ V`, `B.IsSymm`, and `IsNimfaInvariantSubspace δ B V`, the infection
rate matrix $B$ maps $\mathcal{V}_{\neq 0}$ into $\mathcal{V}_{\neq 0}$. -/
theorem toEuclideanLin_mem_invariantNonzeroSubspace {N : ℕ} {δ : Fin N → ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (h1 : NimfaAssumption1 δ V) (hB : B.IsSymm) (hinv : IsNimfaInvariantSubspace δ B V)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ invariantNonzeroSubspace B V) :
    B.toEuclideanLin u ∈ invariantNonzeroSubspace B V := by
  refine ⟨toEuclideanLin_mem_of_isNimfaInvariantSubspace h1 hinv hu.1, ?_⟩
  refine (Submodule.mem_orthogonal' (invariantZeroSubspace B V) (B.toEuclideanLin u)).mpr
    fun z hz ↦ ?_
  rw [inner_toEuclideanLin_left_of_isSymm hB u z,
    ((mem_invariantZeroSubspace_iff B V z).mp hz).2, inner_zero_right]

/-- On $\mathcal{V}_{\neq 0}$, the linear operator $B$ has trivial kernel:
$B u = 0 \iff u = 0$. -/
theorem toEuclideanLin_eq_zero_iff_of_mem_invariantNonzeroSubspace {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ invariantNonzeroSubspace B V) :
    B.toEuclideanLin u = 0 ↔ u = 0 := by
  refine ⟨fun hBu ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hz : u ∈ invariantZeroSubspace B V := ⟨hu.1, hBu⟩
  exact inner_self_eq_zero.mp (inner_eq_zero_of_mem_invariantNonzeroSubspace hu hz)

/-- In any simultaneous eigenbasis $(\phi, x)$ of Lemma 1, the subspace $\mathcal{V}_{\neq 0}$ is
spanned by the eigenvectors $x_{\phi(k)}$ ($k < \dim \mathcal{V}$) with nonzero eigenvalue. -/
theorem invariantNonzeroSubspace_eq_span_eigenbasis {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hB : B.IsSymm)
    {φ : Fin N ≃ Fin N} {x : Fin N → EuclideanSpace ℝ (Fin N)}
    (hBx : ∀ i : Fin N, B.toEuclideanLin (x i) = orderedEigenvalues hB i • x i)
    (hV : V = Submodule.span ℝ {v | ∃ k : Fin N, k.val < Module.finrank ℝ V ∧ x (φ k) = v}) :
    invariantNonzeroSubspace B V =
      Submodule.span ℝ {v | ∃ k : Fin N,
        k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) ≠ 0 ∧ x (φ k) = v} := by
  let S_nz := Submodule.span ℝ {v | ∃ k : Fin N,
    k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) ≠ 0 ∧ x (φ k) = v}
  let S_z := Submodule.span ℝ {v | ∃ k : Fin N,
    k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) = 0 ∧ x (φ k) = v}
  have hS_nz_le : S_nz ≤ invariantNonzeroSubspace B V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, hne, rfl⟩
    have hxV : x (φ k) ∈ V := by
      rw [hV]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    refine ⟨hxV,
      (Submodule.mem_orthogonal' (invariantZeroSubspace B V) (x (φ k))).mpr fun z hz ↦ ?_⟩
    have hmul : orderedEigenvalues hB (φ k) * ⟪z, x (φ k)⟫ = 0 := by
      calc orderedEigenvalues hB (φ k) * ⟪z, x (φ k)⟫
        _ = ⟪z, orderedEigenvalues hB (φ k) • x (φ k)⟫ := (real_inner_smul_right _ _ _).symm
        _ = ⟪z, B.toEuclideanLin (x (φ k))⟫ := by rw [hBx (φ k)]
        _ = ⟪B.toEuclideanLin z, x (φ k)⟫ := (inner_toEuclideanLin_left_of_isSymm hB z _).symm
        _ = 0 := by rw [((mem_invariantZeroSubspace_iff B V z).mp hz).2, inner_zero_left]
    rw [real_inner_comm]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hS_z_le : S_z ≤ invariantZeroSubspace B V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, hz_ev, rfl⟩
    have hxV : x (φ k) ∈ V := by
      rw [hV]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact (mem_invariantZeroSubspace_iff B V _).mpr ⟨hxV, by rw [hBx (φ k), hz_ev, zero_smul]⟩
  have hV_le : V ≤ S_nz ⊔ S_z := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    by_cases hev : orderedEigenvalues hB (φ k) = 0
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, hev, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, hev, rfl⟩)
  apply le_antisymm
  · intro u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hV_le hu.1)
    have hb_nz : b ∈ invariantNonzeroSubspace B V := by
      have hdiff : (a + b) - a ∈ invariantNonzeroSubspace B V :=
        Submodule.sub_mem _ hu (hS_nz_le ha)
      simpa using hdiff
    have hb0 : b = 0 :=
      Submodule.disjoint_def.mp (disjoint_invariantNonzeroSubspace_invariantZeroSubspace B V)
        b hb_nz (hS_z_le hb)
    rw [hb0, add_zero]
    exact ha
  · exact hS_nz_le

/-- In any simultaneous eigenbasis $(\phi, x)$ of Lemma 1, the subspace $\mathcal{V}_0$ is spanned
by the eigenvectors $x_{\phi(k)}$ ($k < \dim \mathcal{V}$) with zero eigenvalue. -/
theorem invariantZeroSubspace_eq_span_eigenbasis {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hB : B.IsSymm)
    {φ : Fin N ≃ Fin N} {x : Fin N → EuclideanSpace ℝ (Fin N)}
    (hBx : ∀ i : Fin N, B.toEuclideanLin (x i) = orderedEigenvalues hB i • x i)
    (hV : V = Submodule.span ℝ {v | ∃ k : Fin N, k.val < Module.finrank ℝ V ∧ x (φ k) = v}) :
    invariantZeroSubspace B V =
      Submodule.span ℝ {v | ∃ k : Fin N,
        k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) = 0 ∧ x (φ k) = v} := by
  let S_nz := Submodule.span ℝ {v | ∃ k : Fin N,
    k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) ≠ 0 ∧ x (φ k) = v}
  let S_z := Submodule.span ℝ {v | ∃ k : Fin N,
    k.val < Module.finrank ℝ V ∧ orderedEigenvalues hB (φ k) = 0 ∧ x (φ k) = v}
  have hS_nz_le : S_nz ≤ invariantNonzeroSubspace B V := by
    dsimp only [S_nz]
    rw [← invariantNonzeroSubspace_eq_span_eigenbasis hB hBx hV]
  have hS_z_le : S_z ≤ invariantZeroSubspace B V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, hz_ev, rfl⟩
    have hxV : x (φ k) ∈ V := by
      rw [hV]
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    exact (mem_invariantZeroSubspace_iff B V _).mpr ⟨hxV, by rw [hBx (φ k), hz_ev, zero_smul]⟩
  have hV_le : V ≤ S_nz ⊔ S_z := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    by_cases hev : orderedEigenvalues hB (φ k) = 0
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, hev, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, hev, rfl⟩)
  apply le_antisymm
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hV_le hz.1)
    have ha_z : a ∈ invariantZeroSubspace B V := by
      have hdiff : (a + b) - b ∈ invariantZeroSubspace B V :=
        Submodule.sub_mem _ hz (hS_z_le hb)
      simpa using hdiff
    have ha0 : a = 0 :=
      Submodule.disjoint_def.mp (disjoint_invariantNonzeroSubspace_invariantZeroSubspace B V)
        a (hS_nz_le ha) ha_z
    rw [ha0, zero_add]
    exact hb
  · exact hS_z_le

/-! ### Block-subspace decomposition $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$ (Lemma 2) -/

/-- The $N \times N$ matrix $Y M Y^T$ synthesized from $m$ mode vectors
$y_1, \dots, y_m \in \mathbb{R}^N$ and an $m \times m$ coefficient matrix $M$:
$(Y M Y^T)_{ij} = \sum_{k=1}^m \sum_{l=1}^m (y_k)_i M_{kl} (y_l)_j$. -/
def modeSubspaceMatrix {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin m, ∑ l : Fin m, y k i * M k l * y l j

theorem modeSubspaceMatrix_def {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (M : Matrix (Fin m) (Fin m) ℝ) :
    modeSubspaceMatrix y M =
      Matrix.of fun i j ↦ ∑ k : Fin m, ∑ l : Fin m, y k i * M k l * y l j := by
  rfl

@[simp, grind =]
theorem modeSubspaceMatrix_apply {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin N) :
    modeSubspaceMatrix y M i j = ∑ k : Fin m, ∑ l : Fin m, y k i * M k l * y l j := by
  rfl

/-- If $M$ is symmetric, then the synthesized matrix $Y M Y^T$ is symmetric. -/
theorem isSymm_modeSubspaceMatrix {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    (modeSubspaceMatrix y M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, modeSubspaceMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hlk : M l k = M k l := congr_fun (congr_fun hM k) l
  rw [hlk]
  ring

/-- Action of `modeSubspaceMatrix y M` on a vector $v \in \mathbb{R}^N$:
$(Y M Y^T) v = \sum_{k=1}^m \left(\sum_{l=1}^m M_{kl} \langle y_l, v \rangle\right) y_k$. -/
theorem toEuclideanLin_modeSubspaceMatrix {N m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin N))
    (M : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    (modeSubspaceMatrix y M).toEuclideanLin v =
      ∑ k : Fin m, (∑ l : Fin m, M k l * ⟪y l, v⟫) • y k := by
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_sum, Finset.sum_apply, modeSubspaceMatrix_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The operator `modeSubspaceMatrix y M` maps every vector into
$\mathrm{span}\{y_1, \dots, y_m\}$. -/
theorem toEuclideanLin_modeSubspaceMatrix_mem_podSubspace {N m : ℕ}
    (y : Fin m → EuclideanSpace ℝ (Fin N)) (M : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (modeSubspaceMatrix y M).toEuclideanLin v ∈ podSubspace y := by
  rw [toEuclideanLin_modeSubspaceMatrix, ← podRecon_def]
  exact podRecon_mem_podSubspace y _

/-- The operator `modeSubspaceMatrix y M` vanishes on $(\mathrm{span}\{y_1, \dots, y_m\})^\perp$. -/
theorem toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal {N m : ℕ}
    (y : Fin m → EuclideanSpace ℝ (Fin N)) (M : Matrix (Fin m) (Fin m) ℝ)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ (podSubspace y)ᗮ) :
    (modeSubspaceMatrix y M).toEuclideanLin w = 0 := by
  rw [toEuclideanLin_modeSubspaceMatrix]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hsum : ∑ l : Fin m, M k l * ⟪y l, w⟫ = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have horth : ⟪y l, w⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' (podSubspace y) w).mp hw (y l) (mem_podSubspace_self y l)
    rw [horth, mul_zero]
  rw [hsum, zero_smul]

/-- **Lemma 2** (`\label{lemma:B_decomposition}`): Let $y : \mathrm{Fin}\, m \to \mathbb{R}^N$ and
$y_\perp : \mathrm{Fin}\, n \to \mathbb{R}^N$ be orthonormal mode families spanning
$\mathcal{V} = \mathrm{span}\{y_1, \dots, y_m\}$ and its orthogonal complement
$\mathcal{V}^\perp = \mathrm{span}\{y_{\perp,1}, \dots, y_{\perp,n}\}$. If $B$ is symmetric and
$\mathcal{V}$ satisfies `NimfaAssumption1 δ (podSubspace y)` and
`IsNimfaInvariantSubspace δ B (podSubspace y)`, then there exist symmetric matrices
$\tilde{B}_{\mathcal{V}} \in \mathbb{R}^{m \times m}$ and
$\tilde{B}_{\mathcal{V}^\perp} \in \mathbb{R}^{n \times n}$ such that
$B = Y \tilde{B}_{\mathcal{V}} Y^T + Y_\perp \tilde{B}_{\mathcal{V}^\perp} Y_\perp^T$. -/
theorem exists_matrix_decomposition_of_isNimfaInvariantSubspace {N m n : ℕ}
    {δ : Fin N → ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    {y : Fin m → EuclideanSpace ℝ (Fin N)} (hy : Orthonormal ℝ y)
    {yBot : Fin n → EuclideanSpace ℝ (Fin N)} (hyBot : Orthonormal ℝ yBot)
    (hVbot : (podSubspace y)ᗮ = podSubspace yBot)
    (h1 : NimfaAssumption1 δ (podSubspace y)) (hB : B.IsSymm)
    (hinv : IsNimfaInvariantSubspace δ B (podSubspace y)) :
    ∃ (B_V_tilde : Matrix (Fin m) (Fin m) ℝ) (B_Vbot_tilde : Matrix (Fin n) (Fin n) ℝ),
      B_V_tilde.IsSymm ∧ B_Vbot_tilde.IsSymm ∧
      (∀ k l : Fin m, B_V_tilde k l = ⟪y k, B.toEuclideanLin (y l)⟫) ∧
      (∀ k l : Fin n, B_Vbot_tilde k l = ⟪yBot k, B.toEuclideanLin (yBot l)⟫) ∧
      B = modeSubspaceMatrix y B_V_tilde + modeSubspaceMatrix yBot B_Vbot_tilde := by
  let M₁ : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ ⟪y k, B.toEuclideanLin (y l)⟫
  let M₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ ⟪yBot k, B.toEuclideanLin (yBot l)⟫
  have hM₁_symm : M₁.IsSymm := by
    ext k l
    simp only [M₁, Matrix.transpose_apply, Matrix.of_apply]
    rw [real_inner_comm, inner_toEuclideanLin_left_of_isSymm hB]
  have hM₂_symm : M₂.IsSymm := by
    ext k l
    simp only [M₂, Matrix.transpose_apply, Matrix.of_apply]
    rw [real_inner_comm, inner_toEuclideanLin_left_of_isSymm hB]
  refine ⟨M₁, M₂, hM₁_symm, hM₂_symm, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  apply Matrix.toEuclideanLin.injective
  ext z : 1
  let v : EuclideanSpace ℝ (Fin N) := (podSubspace y).starProjection z
  let w : EuclideanSpace ℝ (Fin N) := z - v
  have hv_mem : v ∈ podSubspace y := Submodule.starProjection_apply_mem (podSubspace y) z
  have hw_orth : w ∈ (podSubspace y)ᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hw_mem : w ∈ podSubspace yBot := hVbot ▸ hw_orth
  have hv_orth_bot : v ∈ (podSubspace yBot)ᗮ := by
    rw [← hVbot, Submodule.orthogonal_orthogonal]
    exact hv_mem
  have hz_eq : z = v + w := (add_sub_cancel v z).symm
  have hBv : (modeSubspaceMatrix y M₁).toEuclideanLin v = B.toEuclideanLin v := by
    have hBv_mem : B.toEuclideanLin v ∈ podSubspace y :=
      toEuclideanLin_mem_of_isNimfaInvariantSubspace h1 hinv hv_mem
    have hv_rec : v = ∑ l : Fin m, ⟪y l, v⟫ • y l := by
      simpa only [podRecon_def, podCoeff_def] using (podRecon_podCoeff_of_mem hy hv_mem).symm
    have hBv_rec : B.toEuclideanLin v = ∑ k : Fin m, ⟪y k, B.toEuclideanLin v⟫ • y k := by
      simpa only [podRecon_def, podCoeff_def] using (podRecon_podCoeff_of_mem hy hBv_mem).symm
    rw [toEuclideanLin_modeSubspaceMatrix, hBv_rec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    conv_rhs => rw [hv_rec, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    simp only [M₁, Matrix.of_apply]
    ring
  have hBw : (modeSubspaceMatrix yBot M₂).toEuclideanLin w = B.toEuclideanLin w := by
    have hBw_orth : B.toEuclideanLin w ∈ (podSubspace y)ᗮ :=
      toEuclideanLin_mem_orthogonal_of_isNimfaInvariantSubspace h1 hB hinv hw_orth
    have hBw_mem : B.toEuclideanLin w ∈ podSubspace yBot := hVbot ▸ hBw_orth
    have hw_rec : w = ∑ l : Fin n, ⟪yBot l, w⟫ • yBot l := by
      simpa only [podRecon_def, podCoeff_def] using (podRecon_podCoeff_of_mem hyBot hw_mem).symm
    have hBw_rec : B.toEuclideanLin w = ∑ k : Fin n, ⟪yBot k, B.toEuclideanLin w⟫ • yBot k := by
      simpa only [podRecon_def, podCoeff_def] using (podRecon_podCoeff_of_mem hyBot hBw_mem).symm
    rw [toEuclideanLin_modeSubspaceMatrix, hBw_rec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    conv_rhs => rw [hw_rec, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_right]
    simp only [M₂, Matrix.of_apply]
    ring
  calc B.toEuclideanLin z
    _ = B.toEuclideanLin v + B.toEuclideanLin w := by rw [hz_eq, map_add]
    _ = ((modeSubspaceMatrix y M₁).toEuclideanLin v +
          (modeSubspaceMatrix yBot M₂).toEuclideanLin v) +
        ((modeSubspaceMatrix y M₁).toEuclideanLin w +
          (modeSubspaceMatrix yBot M₂).toEuclideanLin w) := by
          rw [hBv, hBw,
            toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal y M₁ hw_orth,
            toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal yBot M₂ hv_orth_bot,
            add_zero, zero_add]
    _ = (modeSubspaceMatrix y M₁ + modeSubspaceMatrix yBot M₂).toEuclideanLin z := by
          rw [hz_eq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]

/-- If two infection rate matrices $B_1$ and $B_2$ agree linearly on $\mathcal{V}$, then their
NIMFA vector fields coincide at every viral state $v \in \mathcal{V}$. -/
theorem nimfaField_eq_of_toEuclideanLin_eq_on {N : ℕ} (δ : Fin N → ℝ)
    {B₁ B₂ : Matrix (Fin N) (Fin N) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hB : ∀ u ∈ V, B₁.toEuclideanLin u = B₂.toEuclideanLin u)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ V) :
    nimfaField δ B₁ v = nimfaField δ B₂ v := by
  rw [nimfaField_def, nimfaField_def, hB v hv]

/-- Two infection rate matrices $B_1 = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}^{(1)}$ and
$B_2 = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}^{(2)}$ sharing the same subspace component
$B_{\mathcal{V}}$ induce identical NIMFA vector fields on $\mathcal{V} = \mathrm{span}\{y\}$. -/
theorem nimfaField_eq_of_modeSubspaceMatrix_eq {N m n : ℕ} (δ : Fin N → ℝ)
    {y : Fin m → EuclideanSpace ℝ (Fin N)} {yBot : Fin n → EuclideanSpace ℝ (Fin N)}
    (hVbot : (podSubspace y)ᗮ = podSubspace yBot)
    (M : Matrix (Fin m) (Fin m) ℝ) (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ podSubspace y) :
    nimfaField δ (modeSubspaceMatrix y M + modeSubspaceMatrix yBot M₁) v =
      nimfaField δ (modeSubspaceMatrix y M + modeSubspaceMatrix yBot M₂) v := by
  refine nimfaField_eq_of_toEuclideanLin_eq_on δ (fun u hu ↦ ?_) hv
  have hu_orth : u ∈ (podSubspace yBot)ᗮ := by
    rw [← hVbot, Submodule.orthogonal_orthogonal]
    exact hu
  simp [map_add, toEuclideanLin_modeSubspaceMatrix_eq_zero_of_mem_orthogonal yBot _ hu_orth]

/-! ### Three-node weighted decomposition example (`\label{ljnagergerg}`) -/

/-- The $3 \times 3$ symmetric infection rate matrix
$B = \begin{pmatrix} d_{11} + \xi & d_{11} - \xi & d_{12} \\ d_{11} - \xi & d_{11} + \xi & d_{12} \\
d_{12} & d_{12} & d_{22} \end{pmatrix}$ of Section 3. -/
def example3Matrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![d₁₁ + ξ, d₁₁ - ξ, d₁₂], ![d₁₁ - ξ, d₁₁ + ξ, d₁₂], ![d₁₂, d₁₂, d₂₂]]

theorem example3Matrix_def (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    example3Matrix d₁₁ d₁₂ d₂₂ ξ =
      Matrix.of ![![d₁₁ + ξ, d₁₁ - ξ, d₁₂], ![d₁₁ - ξ, d₁₁ + ξ, d₁₂], ![d₁₂, d₁₂, d₂₂]] := by
  rfl

@[simp, grind =]
theorem example3Matrix_apply (d₁₁ d₁₂ d₂₂ ξ : ℝ) (i j : Fin 3) :
    example3Matrix d₁₁ d₁₂ d₂₂ ξ i j =
      Matrix.of ![![d₁₁ + ξ, d₁₁ - ξ, d₁₂], ![d₁₁ - ξ, d₁₁ + ξ, d₁₂], ![d₁₂, d₁₂, d₂₂]] i j := by
  rfl

/-- `example3Matrix d₁₁ d₁₂ d₂₂ ξ` is symmetric for all parameters $d_{11}, d_{12}, d_{22}, \xi$. -/
theorem isSymm_example3Matrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    (example3Matrix d₁₁ d₁₂ d₂₂ ξ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [example3Matrix_def]

/-- The $2$-cell partition $\pi = \{\{1, 2\}, \{3\}\}$ of the $3$-node network
(indexed in 0-based `Fin 3` as `{{0, 1}, {2}}`). -/
def example3Partition : NodePartition 3 2 where
  cell := ![{0, 1}, {2}]
  isNodePartition :=
    ⟨by decide, fun l p hne ↦ by fin_cases l <;> fin_cases p <;> first | contradiction | decide,
      by decide⟩

/-- First agitation mode $y_1 = \frac{1}{\sqrt{2}}(1, 1, 0)^T$ of `example3Partition`. -/
theorem example3Partition_agitationMode_zero :
    example3Partition.agitationMode 0 =
      WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] := by
  ext i
  fin_cases i <;> simp [example3Partition]

/-- Second agitation mode $y_2 = (0, 0, 1)^T$ of `example3Partition`. -/
theorem example3Partition_agitationMode_one :
    example3Partition.agitationMode 1 = WithLp.toLp 2 ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [example3Partition]

/-- Orthogonal complement mode $y_3 = \frac{1}{\sqrt{2}}(1, -1, 0)^T \in \mathcal{V}^\perp$ of
`example3Partition`. -/
noncomputable def example3OrthMode : Fin 1 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]]

theorem example3OrthMode_def :
    example3OrthMode = ![WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]] := by
  rfl

@[simp, grind =]
theorem example3OrthMode_zero :
    example3OrthMode 0 = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] := by
  rfl

private theorem vec_eq_three {α : Type*} {a b c : α} (i : Fin 3) :
    (![a, b, c] : Fin 3 → α) i =
      if i = 0 then a else if i = 1 then b else c := by
  fin_cases i <;> rfl

/-- The orthogonal mode $y_3 = \frac{1}{\sqrt{2}}(1, -1, 0)^T$ has unit Euclidean norm. -/
theorem orthonormal_example3OrthMode : Orthonormal ℝ example3OrthMode := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i
  fin_cases j
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  simp only [Fin.zero_eta, Fin.isValue, example3OrthMode_zero, PiLp.toLp_apply, RCLike.inner_apply,
    conj_trivial, vec_eq_three, ↓reduceIte, Fin.reduceEq]
  field_simp
  linarith

/-- The orthogonal complement of $\mathcal{V} = \mathrm{span}\{y_1, y_2\}$ in $\mathbb{R}^3$ equals
$\mathrm{span}\{y_3\}$. -/
theorem orthogonal_partitionSubspace_example3Partition :
    example3Partition.partitionSubspaceᗮ = podSubspace example3OrthMode := by
  ext w
  rw [Submodule.mem_orthogonal', mem_podSubspace_iff_exists_podRecon]
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  constructor
  · intro hw
    have hw0 := hw (example3Partition.agitationMode 0)
      (by rw [NodePartition.partitionSubspace_def]; exact mem_podSubspace_self _ 0)
    have hw1 := hw (example3Partition.agitationMode 1)
      (by rw [NodePartition.partitionSubspace_def]; exact mem_podSubspace_self _ 1)
    rw [example3Partition_agitationMode_zero, PiLp.inner_apply, Fin.sum_univ_three] at hw0
    rw [example3Partition_agitationMode_one, PiLp.inner_apply, Fin.sum_univ_three] at hw1
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, vec_eq_three,
      ↓reduceIte, Fin.reduceEq, zero_mul, one_mul, add_zero, zero_add] at hw0 hw1
    have hw01 : w 0 + w 1 = 0 := by
      have hmul : (w 0 + w 1) * (1 / Real.sqrt 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (one_div_ne_zero hne)
    refine ⟨![Real.sqrt 2 * w 0], ?_⟩
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, podRecon_apply,
        Fin.sum_univ_one, example3OrthMode_zero, PiLp.toLp_apply, vec_eq_three, ↓reduceIte,
        Fin.reduceEq, Matrix.cons_val_fin_one]
    · field_simp
    · have hw1_eq : w 1 = -w 0 := by linarith
      rw [hw1_eq]
      field_simp
    · linarith
  · rintro ⟨c, rfl⟩ u hu
    rw [NodePartition.partitionSubspace_def] at hu
    obtain ⟨d, rfl⟩ := (mem_podSubspace_iff_exists_podRecon _ u).mp hu
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, podRecon_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, example3Partition_agitationMode_zero, example3Partition_agitationMode_one,
      example3OrthMode_zero, PiLp.toLp_apply, vec_eq_three, ↓reduceIte, Fin.reduceEq]
    ring

private theorem sum_cell_example3Matrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) (p l : Fin 2) (i : Fin 3)
    (hi : i ∈ example3Partition.cell p) :
    ∑ k ∈ example3Partition.cell l, example3Matrix d₁₁ d₁₂ d₂₂ ξ i k =
      Matrix.of ![![2 * d₁₁, d₁₂], ![2 * d₁₂, d₂₂]] p l := by
  fin_cases p <;> fin_cases i <;>
    (try { simp [example3Partition] at hi }) <;>
    fin_cases l <;>
    simp [example3Partition] <;>
    ring

/-- `example3Partition` is an equitable partition of `example3Matrix d₁₁ d₁₂ d₂₂ ξ`. -/
theorem isEquitable_example3Matrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    example3Partition.IsEquitable (example3Matrix d₁₁ d₁₂ d₂₂ ξ) := by
  rw [NodePartition.isEquitable_iff]
  intro p l i hi j hj
  rw [sum_cell_example3Matrix d₁₁ d₁₂ d₂₂ ξ p l i hi,
    sum_cell_example3Matrix d₁₁ d₁₂ d₂₂ ξ p l j hj]

/-- The $2 \times 2$ quotient matrix $B^\pi$ of `example3Matrix d₁₁ d₁₂ d₂₂ ξ` for
$\pi = \{\{1, 2\}, \{3\}\}$ equals $\begin{pmatrix} 2 d_{11} & d_{12} \\ 2 d_{12} & d_{22}
\end{pmatrix}$. -/
theorem quotientMatrix_example3Matrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    example3Partition.quotientMatrix (example3Matrix d₁₁ d₁₂ d₂₂ ξ) =
      Matrix.of ![![2 * d₁₁, d₁₂], ![2 * d₁₂, d₂₂]] := by
  ext p l
  rw [NodePartition.quotientMatrix_apply]
  exact sum_cell_example3Matrix d₁₁ d₁₂ d₂₂ ξ p l
    (example3Partition.rep p) (example3Partition.rep_mem_cell p)

/-- Counterexample witnessing that the $2 \times 2$ quotient matrix $B^\pi$ displayed in Example 3
omits the factor $|\mathcal{N}_1| = 2$ in its first column: for $d_{11} = d_{12} = d_{22} = 1 > 0$
and $\xi = 0$, the matrix `example3Matrix 1 1 1 0` satisfies `NimfaAssumption4` (symmetric and
strictly positive, hence irreducible), yet $B^\pi = \begin{pmatrix} 2 & 1 \\ 2 & 1 \end{pmatrix}
\ne \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem example3Matrix_quotientMatrix_erratum_counterexample :
    ∃ (d₁₁ d₁₂ d₂₂ ξ : ℝ), 0 < d₁₁ ∧ 0 < d₁₂ ∧ 0 < d₂₂ ∧
      NimfaAssumption4 (example3Matrix d₁₁ d₁₂ d₂₂ ξ) ∧
      example3Partition.quotientMatrix (example3Matrix d₁₁ d₁₂ d₂₂ ξ) ≠
        Matrix.of ![![d₁₁, d₁₂], ![d₁₂, d₂₂]] := by
  refine ⟨1, 1, 1, 0, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · rw [nimfaAssumption4_iff]
    refine ⟨isSymm_example3Matrix 1 1 1 0, ?_⟩
    have hnonneg : ∀ i j : Fin 3, 0 ≤ example3Matrix 1 1 1 0 i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [example3Matrix_def]
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
    intro i j
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> norm_num [example3Matrix_def]
  · rw [quotientMatrix_example3Matrix]
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    norm_num at h00

private theorem mat_eq_two {α : Type*} {a b c d : α} (i j : Fin 2) :
    (![![a, b], ![c, d]] : Fin 2 → Fin 2 → α) i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit formula for the $\mathcal{V}$-component matrix $B_{\mathcal{V}}$ in Example 3:
$Y \begin{pmatrix} 2 d_{11} & \sqrt{2} d_{12} \\ \sqrt{2} d_{12} & d_{22} \end{pmatrix} Y^T =
\begin{pmatrix} d_{11} & d_{11} & d_{12} \\ d_{11} & d_{11} & d_{12} \\ d_{12} & d_{12} & d_{22}
\end{pmatrix}$. -/
theorem modeSubspaceMatrix_example3_V (d₁₁ d₁₂ d₂₂ : ℝ) :
    modeSubspaceMatrix example3Partition.agitationMode
      (Matrix.of ![![2 * d₁₁, Real.sqrt 2 * d₁₂], ![Real.sqrt 2 * d₁₂, d₂₂]]) =
      Matrix.of ![![d₁₁, d₁₁, d₁₂], ![d₁₁, d₁₁, d₁₂], ![d₁₂, d₁₂, d₂₂]] := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, modeSubspaceMatrix_apply,
      Fin.sum_univ_two, example3Partition_agitationMode_zero, example3Partition_agitationMode_one,
      PiLp.toLp_apply, Matrix.of_apply, vec_eq_three, mat_eq_two, ↓reduceIte,
      Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add] <;>
    field_simp <;>
    simp [hsqrt]

/-- Explicit formula for the $\mathcal{V}^\perp$-component matrix $B_{\mathcal{V}^\perp}$ in
Example 3:
$2 \xi y_3 y_3^T = \begin{pmatrix} \xi & -\xi & 0 \\ -\xi & \xi & 0 \\ 0 & 0 & 0 \end{pmatrix}$. -/
theorem modeSubspaceMatrix_example3_Vbot (ξ : ℝ) :
    modeSubspaceMatrix example3OrthMode (Matrix.of ![![2 * ξ]]) =
      Matrix.of ![![ξ, -ξ, 0], ![-ξ, ξ, 0], ![0, 0, 0]] := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, modeSubspaceMatrix_apply,
      Fin.sum_univ_one, example3OrthMode_zero, PiLp.toLp_apply, Matrix.of_apply, vec_eq_three,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero] <;>
    field_simp <;>
    simp [hsqrt]

/-- Additive decomposition $B = B_{\mathcal{V}} + B_{\mathcal{V}^\perp}$ in Example 3. -/
theorem example3Matrix_eq_add_modeSubspaceMatrix (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    example3Matrix d₁₁ d₁₂ d₂₂ ξ =
      modeSubspaceMatrix example3Partition.agitationMode
        (Matrix.of ![![2 * d₁₁, Real.sqrt 2 * d₁₂], ![Real.sqrt 2 * d₁₂, d₂₂]]) +
      modeSubspaceMatrix example3OrthMode (Matrix.of ![![2 * ξ]]) := by
  rw [modeSubspaceMatrix_example3_V, modeSubspaceMatrix_example3_Vbot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The orthogonal mode $y_3 = \frac{1}{\sqrt{2}}(1, -1, 0)^T$ is an eigenvector of
`example3Matrix d₁₁ d₁₂ d₂₂ ξ` with eigenvalue $2 \xi$. -/
theorem toEuclideanLin_example3Matrix_orthMode (d₁₁ d₁₂ d₂₂ ξ : ℝ) :
    (example3Matrix d₁₁ d₁₂ d₂₂ ξ).toEuclideanLin (example3OrthMode 0) =
      (2 * ξ) • example3OrthMode 0 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.toLpLin_apply,
      PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, example3Matrix_apply,
      Matrix.of_apply, example3OrthMode_zero, PiLp.smul_apply, smul_eq_mul, vec_eq_three,
      ↓reduceIte, Fin.reduceEq] <;>
    ring

end Papers.arxiv_2102_13151
