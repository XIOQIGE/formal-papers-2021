module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedi Xia, Vai Suliafu, Hangjie Ji, Tan M.
   Nguyen, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang, "Heavy Ball Neural Ordinary
   Differential Equations", arXiv:2110.04840 (v1), https://arxiv.org/abs/2110.04840. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spectrum Structure and Eigenvalue Pairing for HBNODE and GHBNODE

This module formalizes the block-matrix Bochner integral bridge, exact block characteristic
polynomial factorizations, eigenvalue pairing theorems, and real-part eigenvalue lower-bound counts
for Heavy Ball Neural Ordinary Differential Equations (HBNODE) and Generalized Heavy Ball Neural
Ordinary Differential Equations (GHBNODE) from *Heavy Ball Neural Ordinary Differential Equations*
(`arXiv:2110.04840v1`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_04840.blockDampedMatrix`,
  `Papers.arxiv_2110_04840.ghbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.hbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.ghbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.hbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.ghbnodeIntegralBlock`, and
  `Papers.arxiv_2110_04840.ghbnodeBlockMatrix`: block matrices governing backward adjoint
  gradient transport for HBNODE and GHBNODE.
* `Papers.arxiv_2110_04840.intervalIntegral_ghbnodeBlockMatrix_eq` and
  `Papers.arxiv_2110_04840.intervalIntegral_ghbnodeBlockMatrix_eq_ghbnodeIntegratedMatrix`:
  Bochner interval integral bridge expressing the integrated block matrix as
  $\int_T^t \mathrm{ghbnodeBlockMatrix}(\gamma, \xi, \bm{J}_\sigma(s), \bm{J}_h(s))\,ds$ and
  factoring out $(t - T)$ when $t \ne T$.
* `Papers.arxiv_2110_04840.charpoly_blockDampedMatrix`,
  `Papers.arxiv_2110_04840.charpoly_ghbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.charpoly_hbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.charpoly_neg_ghbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.charpoly_ghbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.eval_charpoly_ghbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.eval_charpoly_neg_ghbnodeIntegratedMatrix`, and
  `Papers.arxiv_2110_04840.charpoly_ghbnodeAvgMatrix_neg_counterexample`: exact block
  characteristic polynomial factorizations over commutative rings and a concrete counterexample
  to the spurious leading minus sign in Appendix D.
* `Papers.arxiv_2110_04840.quadraticRootPair`,
  `Papers.arxiv_2110_04840.roots_comp_mul_sub_C_eq_bind_quadraticRootPair`,
  `Papers.arxiv_2110_04840.exists_eigenvalue_pairs_blockDampedMatrix`,
  `Papers.arxiv_2110_04840.exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.exists_eigenvalue_pairs_ghbnodeAvgMatrix`,
  `Papers.arxiv_2110_04840.exists_eigenvalue_pairs_ghbnodeIntegratedMatrix`,
  `Papers.arxiv_2110_04840.re_ge_of_pair_sum_eq`, and
  `Papers.arxiv_2110_04840.card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix`: eigenvalue
  pairing theorems over $\mathbb{C}$ and real-part lower-bound counts for $-\bm{M}$.

## Source correspondence

* Section 4, Equation `\label{eq:HBNODE-gradient}`:
  `ghbnodeBlockMatrix`, `ghbnodeAvgMatrix`, `ghbnodeIntegratedMatrix`, `ghbnodeIntegralBlock`,
  `ghbnodeIntegralBlock_eq_ghbnodeIntegratedMatrix`, `intervalIntegral_ghbnodeBlockMatrix_eq`,
  `intervalIntegral_ghbnodeBlockMatrix_eq_ghbnodeIntegratedMatrix`.
* Section 4, Proposition 4 and Appendix D:
  `charpoly_blockDampedMatrix`, `charpoly_ghbnodeAvgMatrix`,
  `charpoly_neg_ghbnodeIntegratedMatrix`, `charpoly_ghbnodeAvgMatrix_neg_counterexample`,
  `exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix`,
  `exists_eigenvalue_pairs_ghbnodeAvgMatrix`, `exists_eigenvalue_pairs_ghbnodeIntegratedMatrix`,
  `re_ge_of_pair_sum_eq`, `card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix`.

## Formalization Notes

* **Erratum 6** (Appendix D, proof of Proposition 4, `arXiv:2110.04840v1`): the displayed
  identity writes $\chi_{\bm{H}}(\lambda) = -\chi_{\bm{J}\bm{F}}(\lambda(\lambda + \gamma))$
  with an extraneous leading minus sign. The exact identity is
  $\chi_{\bm{H}}(\lambda) = \chi_{\bm{J}\bm{F}}(\lambda(\lambda + \gamma))$
  (`charpoly_ghbnodeAvgMatrix`, `eval_charpoly_ghbnodeAvgMatrix`), and the negated sign fails
  already for $N = 1$, $\gamma = 0$, $\bm{J} = \bm{F} = 0$, $\lambda = 1$
  (`charpoly_ghbnodeAvgMatrix_neg_counterexample`).
-/

public section

namespace Papers.arxiv_2110_04840

open Matrix Polynomial MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Block Matrices and Bochner Integral Bridge for HBNODE and GHBNODE -/

/-- General $2 \times 2$ block matrix $\begin{bmatrix} 0 & A \\ B & c I \end{bmatrix}$ with zero
top-left block and scalar bottom-right block $c I$. -/
def blockDampedMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (c : R) (A B : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 A B (c • (1 : Matrix n n R))

@[simp, grind =]
theorem blockDampedMatrix_def {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (c : R) (A B : Matrix n n R) :
    blockDampedMatrix c A B = Matrix.fromBlocks 0 A B (c • (1 : Matrix n n R)) := by
  rfl

/-- Average block matrix $\bm{H} = \begin{bmatrix} 0 & \bm{J} \\ \bm{F} & -\gamma \bm{I}
\end{bmatrix}$ associated with the GHBNODE backward adjoint gradient transport over $[t, T]$. -/
def ghbnodeAvgMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (γ : R) (J F : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 J F (-γ • (1 : Matrix n n R))

@[simp, grind =]
theorem ghbnodeAvgMatrix_def {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (γ : R) (J F : Matrix n n R) :
    ghbnodeAvgMatrix γ J F = Matrix.fromBlocks 0 J F (-γ • (1 : Matrix n n R)) := by
  rfl

theorem ghbnodeAvgMatrix_eq_blockDampedMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (γ : R) (J F : Matrix n n R) :
    ghbnodeAvgMatrix γ J F = blockDampedMatrix (-γ) J F := by
  rfl

/-- Average block matrix $\begin{bmatrix} 0 & \bm{I} \\ \bm{F} & -\gamma \bm{I} \end{bmatrix}$
for HBNODE, corresponding to GHBNODE with identity momentum activation ($\bm{J} = \bm{I}$). -/
def hbnodeAvgMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (γ : R) (F : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  ghbnodeAvgMatrix γ 1 F

@[simp, grind =]
theorem hbnodeAvgMatrix_def {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (γ : R) (F : Matrix n n R) :
    hbnodeAvgMatrix γ F = ghbnodeAvgMatrix γ 1 F := by
  rfl

/-- Integrated block matrix $\bm{M} = (t - T)\bm{H}$ governing the GHBNODE adjoint state relation
$\begin{bmatrix} \partial \mathcal{L} / \partial \bm{h}_t &
\partial \mathcal{L} / \partial \bm{m}_t \end{bmatrix} =
\begin{bmatrix} \partial \mathcal{L} / \partial \bm{h}_T &
\partial \mathcal{L} / \partial \bm{m}_T \end{bmatrix} \exp(-\bm{M})$. -/
def ghbnodeIntegratedMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (t T γ : R) (J F : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  (t - T) • ghbnodeAvgMatrix γ J F

@[simp, grind =]
theorem ghbnodeIntegratedMatrix_def {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (t T γ : R) (J F : Matrix n n R) :
    ghbnodeIntegratedMatrix t T γ J F = (t - T) • ghbnodeAvgMatrix γ J F := by
  rfl

/-- Integrated block matrix $(t - T)\bm{H}$ for standard HBNODE ($\bm{J} = \bm{I}$). -/
def hbnodeIntegratedMatrix {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (t T γ : R) (F : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  (t - T) • hbnodeAvgMatrix γ F

@[simp, grind =]
theorem hbnodeIntegratedMatrix_def {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (t T γ : R) (F : Matrix n n R) :
    hbnodeIntegratedMatrix t T γ F = (t - T) • hbnodeAvgMatrix γ F := by
  rfl

/-- Direct integral block matrix $\begin{bmatrix} 0 & \int_T^t \frac{\partial \sigma}{\partial
\bm{m}}\,ds \\ \int_T^t (\frac{\partial f}{\partial \bm{h}} - \xi \bm{I})\,ds &
-(t - T)\gamma \bm{I} \end{bmatrix}$ before factoring out $(t - T)$. -/
def ghbnodeIntegralBlock {n : Type*} [DecidableEq n]
    (t T γ : ℝ) (intJσ intFξ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 intJσ intFξ ((-(t - T) * γ) • (1 : Matrix n n ℝ))

@[simp, grind =]
theorem ghbnodeIntegralBlock_def {n : Type*} [DecidableEq n]
    (t T γ : ℝ) (intJσ intFξ : Matrix n n ℝ) :
    ghbnodeIntegralBlock t T γ intJσ intFξ =
      Matrix.fromBlocks 0 intJσ intFξ ((-(t - T) * γ) • (1 : Matrix n n ℝ)) := by
  rfl

/-- Instantaneous GHBNODE adjoint block matrix
$\begin{bmatrix} 0 & \bm{J}_\sigma \\ \bm{J}_h - \xi \bm{I} & -\gamma \bm{I} \end{bmatrix}$
whose Bochner integral over $[T, t]$ produces the integrated adjoint transport matrix. -/
def ghbnodeBlockMatrix {n : Type*} [DecidableEq n]
    (γ ξ : ℝ) (Jσ Jh : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 Jσ (Jh - ξ • (1 : Matrix n n ℝ)) (-γ • (1 : Matrix n n ℝ))

@[simp, grind =]
theorem ghbnodeBlockMatrix_def {n : Type*} [DecidableEq n]
    (γ ξ : ℝ) (Jσ Jh : Matrix n n ℝ) :
    ghbnodeBlockMatrix γ ξ Jσ Jh =
      Matrix.fromBlocks 0 Jσ (Jh - ξ • (1 : Matrix n n ℝ)) (-γ • (1 : Matrix n n ℝ)) := by
  rfl

/-- Explicit block decomposition of the integrated matrix $\bm{M} = (t - T)\bm{H}$. -/
theorem ghbnodeIntegratedMatrix_eq_fromBlocks {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (t T γ : R) (J F : Matrix n n R) :
    ghbnodeIntegratedMatrix t T γ J F =
      Matrix.fromBlocks 0 ((t - T) • J) ((t - T) • F) ((-(t - T) * γ) • (1 : Matrix n n R)) := by
  ext (i | i) (j | j)
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
    ring

/-- Explicit block decomposition of the negated integrated matrix $-\bm{M} = -(t - T)\bm{H}$. -/
theorem neg_ghbnodeIntegratedMatrix_eq_fromBlocks {R : Type*} [CommRing R]
    {n : Type*} [DecidableEq n] (t T γ : R) (J F : Matrix n n R) :
    -ghbnodeIntegratedMatrix t T γ J F =
      Matrix.fromBlocks 0 (-(t - T) • J) (-(t - T) • F) (((t - T) * γ) • (1 : Matrix n n R)) := by
  ext (i | i) (j | j)
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
    ring
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
    ring
  · simp [ghbnodeIntegratedMatrix_def, ghbnodeAvgMatrix_def]
    ring

/-- Expression of $-\bm{M}$ as an instance of `blockDampedMatrix`. -/
theorem neg_ghbnodeIntegratedMatrix_eq_blockDampedMatrix {R : Type*} [CommRing R]
    {n : Type*} [DecidableEq n] (t T γ : R) (J F : Matrix n n R) :
    -ghbnodeIntegratedMatrix t T γ J F =
      blockDampedMatrix ((t - T) * γ) (-(t - T) • J) (-(t - T) • F) :=
  neg_ghbnodeIntegratedMatrix_eq_fromBlocks t T γ J F

/-- Expression of $\bm{M}$ as an instance of `blockDampedMatrix`. -/
theorem ghbnodeIntegratedMatrix_eq_blockDampedMatrix {R : Type*} [CommRing R]
    {n : Type*} [DecidableEq n] (t T γ : R) (J F : Matrix n n R) :
    ghbnodeIntegratedMatrix t T γ J F =
      blockDampedMatrix (-(t - T) * γ) ((t - T) • J) ((t - T) • F) :=
  ghbnodeIntegratedMatrix_eq_fromBlocks t T γ J F

/-- When $t \ne T$, the direct integral block matrix factors as $(t - T)\bm{H}$ with average
blocks $\bm{J} = (t - T)^{-1} \int_T^t \frac{\partial \sigma}{\partial \bm{m}}\,ds$ and
$\bm{F} = (t - T)^{-1} \int_T^t (\frac{\partial f}{\partial \bm{h}} - \xi \bm{I})\,ds$. -/
theorem ghbnodeIntegralBlock_eq_ghbnodeIntegratedMatrix {n : Type*} [DecidableEq n]
    {t T : ℝ} (htT : t ≠ T) (γ : ℝ) (intJσ intFξ : Matrix n n ℝ) :
    ghbnodeIntegralBlock t T γ intJσ intFξ =
      ghbnodeIntegratedMatrix t T γ ((t - T)⁻¹ • intJσ) ((t - T)⁻¹ • intFξ) := by
  have hsub : t - T ≠ 0 := sub_ne_zero.mpr htT
  rw [ghbnodeIntegratedMatrix_eq_fromBlocks, ghbnodeIntegralBlock_def,
    smul_inv_smul₀ hsub, smul_inv_smul₀ hsub]

private noncomputable def fromBlocks₁₂CLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  ({ toFun := fun A ↦ Matrix.fromBlocks 0 A 0 0
     map_add' := fun A B ↦ by ext (i | i) (j | j) <;> simp
     map_smul' := fun c A ↦ by ext (i | i) (j | j) <;> simp } :
    Matrix n n ℝ →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ).toContinuousLinearMap

private noncomputable def fromBlocks₂₁CLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  ({ toFun := fun B ↦ Matrix.fromBlocks 0 0 B 0
     map_add' := fun A B ↦ by ext (i | i) (j | j) <;> simp
     map_smul' := fun c A ↦ by ext (i | i) (j | j) <;> simp } :
    Matrix n n ℝ →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ).toContinuousLinearMap

/-- Bochner interval integral of the instantaneous GHBNODE block matrix equals the blockwise
integral matrix `ghbnodeIntegralBlock`. -/
theorem intervalIntegral_ghbnodeBlockMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    {t T : ℝ} (γ ξ : ℝ) {Jσ Jh : ℝ → Matrix n n ℝ}
    (hJσ : IntervalIntegrable Jσ volume T t)
    (hJh : IntervalIntegrable Jh volume T t) :
    (∫ s in T..t, ghbnodeBlockMatrix γ ξ (Jσ s) (Jh s)) =
      ghbnodeIntegralBlock t T γ
        (∫ s in T..t, Jσ s) (∫ s in T..t, (Jh s - ξ • (1 : Matrix n n ℝ))) := by
  let L₁₂ := fromBlocks₁₂CLM n
  let L₂₁ := fromBlocks₂₁CLM n
  let Cblk : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 0 0 (-γ • (1 : Matrix n n ℝ))
  have hdecomp : ∀ s : ℝ, ghbnodeBlockMatrix γ ξ (Jσ s) (Jh s) =
      L₁₂ (Jσ s) + L₂₁ (Jh s - ξ • (1 : Matrix n n ℝ)) + Cblk := by
    intro s
    ext (i | i) (j | j) <;> simp [ghbnodeBlockMatrix_def, L₁₂, L₂₁, Cblk, fromBlocks₁₂CLM,
      fromBlocks₂₁CLM]
  simp_rw [hdecomp]
  have hJh_sub : IntervalIntegrable (fun s ↦ Jh s - ξ • (1 : Matrix n n ℝ)) volume T t :=
    hJh.sub intervalIntegrable_const
  have h1 : IntervalIntegrable (fun s ↦ L₁₂ (Jσ s)) volume T t :=
    ⟨L₁₂.integrable_comp hJσ.1, L₁₂.integrable_comp hJσ.2⟩
  have h2 : IntervalIntegrable (fun s ↦ L₂₁ (Jh s - ξ • (1 : Matrix n n ℝ))) volume T t :=
    ⟨L₂₁.integrable_comp hJh_sub.1, L₂₁.integrable_comp hJh_sub.2⟩
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ Cblk) volume T t := intervalIntegrable_const
  rw [intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2,
    L₁₂.intervalIntegral_comp_comm hJσ,
    L₂₁.intervalIntegral_comp_comm hJh_sub,
    intervalIntegral.integral_const]
  ext (i | i) (j | j)
  · simp [ghbnodeIntegralBlock_def, L₁₂, L₂₁, Cblk, fromBlocks₁₂CLM, fromBlocks₂₁CLM]
  · simp [ghbnodeIntegralBlock_def, L₁₂, L₂₁, Cblk, fromBlocks₁₂CLM, fromBlocks₂₁CLM]
  · simp [ghbnodeIntegralBlock_def, L₁₂, L₂₁, Cblk, fromBlocks₁₂CLM, fromBlocks₂₁CLM]
  · simp only [ghbnodeIntegralBlock_def, L₁₂, L₂₁, Cblk, fromBlocks₁₂CLM, fromBlocks₂₁CLM,
      Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.zero_apply, smul_eq_mul, zero_add]
    ring

/-- When $t \ne T$, the Bochner interval integral of the instantaneous GHBNODE block matrix
factors as `ghbnodeIntegratedMatrix` evaluated at the averaged Jacobian blocks. -/
theorem intervalIntegral_ghbnodeBlockMatrix_eq_ghbnodeIntegratedMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    {t T : ℝ} (htT : t ≠ T) (γ ξ : ℝ) {Jσ Jh : ℝ → Matrix n n ℝ}
    (hJσ : IntervalIntegrable Jσ volume T t)
    (hJh : IntervalIntegrable Jh volume T t) :
    (∫ s in T..t, ghbnodeBlockMatrix γ ξ (Jσ s) (Jh s)) =
      ghbnodeIntegratedMatrix t T γ
        ((t - T)⁻¹ • ∫ s in T..t, Jσ s)
        ((t - T)⁻¹ • ∫ s in T..t, (Jh s - ξ • (1 : Matrix n n ℝ))) := by
  rw [intervalIntegral_ghbnodeBlockMatrix_eq γ ξ hJσ hJh,
    ghbnodeIntegralBlock_eq_ghbnodeIntegratedMatrix htT]

/-! ### Exact Block Characteristic Polynomial Identity -/

/-- For any square matrix $N$ over a commutative ring $R$ and any polynomial $p \in R[X]$,
$\det(p I - N) = \chi_N(p)$. -/
theorem det_scalar_sub_map_C {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n R) (p : R[X]) :
    (Matrix.scalar n p - N.map C).det = N.charpoly.comp p := by
  change (Matrix.scalar n p - N.map C).det = (Polynomial.eval₂RingHom C p) N.charmatrix.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, map_sub]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma charmatrix_blockDampedMatrix {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (c : R) (A B : Matrix n n R) :
    (blockDampedMatrix c A B).charmatrix =
      Matrix.fromBlocks (Matrix.scalar n X) (-A.map C) (-B.map C)
        (Matrix.scalar n (X - C c)) := by
  ext (i | i) (j | j) <;>
    by_cases hij : i = j <;>
    simp [Matrix.charmatrix, blockDampedMatrix_def, hij]

/-- The characteristic polynomial of the $2 \times 2$ block matrix
$\begin{bmatrix} 0 & A \\ B & c I \end{bmatrix}$ satisfies
$\chi(X) = \chi_{A B}(X(X - c))$ over any commutative ring $R$. -/
theorem charpoly_blockDampedMatrix {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (c : R) (A B : Matrix n n R) :
    (blockDampedMatrix c A B).charpoly = (A * B).charpoly.comp (X * (X - C c)) := by
  let q : R[X] := X - C c
  let M1 : Matrix (n ⊕ n) (n ⊕ n) R[X] :=
    Matrix.fromBlocks (Matrix.scalar n X) (-A.map C) (-B.map C) (Matrix.scalar n q)
  let M2 : Matrix (n ⊕ n) (n ⊕ n) R[X] :=
    Matrix.fromBlocks (Matrix.scalar n q) 0 (B.map C) 1
  have hM1 : (blockDampedMatrix c A B).charmatrix = M1 := charmatrix_blockDampedMatrix c A B
  have hmul : M1 * M2 =
      Matrix.fromBlocks (Matrix.scalar n (X * q) - (A * B).map C) (-A.map C)
        0 (Matrix.scalar n q) := by
    have h11 : Matrix.scalar n X * Matrix.scalar n q + -A.map C * B.map C =
        Matrix.scalar n (X * q) - (A * B).map C := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, sub_eq_add_neg]
    have h12 : Matrix.scalar n X * (0 : Matrix n n R[X]) + -A.map C * 1 = -A.map C := by
      simp
    have h21 : -B.map C * Matrix.scalar n q + Matrix.scalar n q * B.map C = 0 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    have h22 : -B.map C * (0 : Matrix n n R[X]) + Matrix.scalar n q * 1 =
        Matrix.scalar n q := by
      simp
    change Matrix.fromBlocks (Matrix.scalar n X) (-A.map C) (-B.map C) (Matrix.scalar n q) *
        Matrix.fromBlocks (Matrix.scalar n q) 0 (B.map C) 1 = _
    rw [Matrix.fromBlocks_multiply, h11, h12, h21, h22]
  have hdet_q : (Matrix.scalar n q).det = q ^ Fintype.card n := by
    simp [Matrix.scalar_apply, Matrix.det_diagonal]
  have hdet_M2 : M2.det = q ^ Fintype.card n := by
    change (Matrix.fromBlocks (Matrix.scalar n q) 0 (B.map C) 1).det = q ^ Fintype.card n
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, hdet_q]
  have hdet_mul : (M1 * M2).det =
      ((A * B).charpoly.comp (X * (X - C c))) * q ^ Fintype.card n := by
    rw [hmul, Matrix.det_fromBlocks_zero₂₁, det_scalar_sub_map_C, hdet_q]
  have hreg : IsRegular (q ^ Fintype.card n) :=
    ((monic_X_sub_C c).pow (Fintype.card n)).isRegular
  apply hreg.right.eq_iff.mp
  have hchar : (blockDampedMatrix c A B).charpoly = M1.det := by
    rw [Matrix.charpoly, hM1]
  rw [hchar]
  calc
    M1.det * q ^ Fintype.card n = M1.det * M2.det := by rw [hdet_M2]
    _ = (M1 * M2).det := (Matrix.det_mul M1 M2).symm
    _ = (A * B).charpoly.comp (X * (X - C c)) * q ^ Fintype.card n := hdet_mul

/-- The characteristic polynomial of the GHBNODE average matrix
$\bm{H} = \begin{bmatrix} 0 & \bm{J} \\ \bm{F} & -\gamma \bm{I} \end{bmatrix}$ satisfies
$\chi_{\bm{H}}(X) = \chi_{\bm{J}\bm{F}}(X(X + \gamma))$. -/
theorem charpoly_ghbnodeAvgMatrix {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (γ : R) (J F : Matrix n n R) :
    (ghbnodeAvgMatrix γ J F).charpoly = (J * F).charpoly.comp (X * (X + C γ)) := by
  rw [ghbnodeAvgMatrix_eq_blockDampedMatrix, charpoly_blockDampedMatrix, map_neg, sub_neg_eq_add]

/-- The characteristic polynomial of the HBNODE average matrix ($\bm{J} = \bm{I}$) satisfies
$\chi_{\bm{H}}(X) = \chi_{\bm{F}}(X(X + \gamma))$. -/
theorem charpoly_hbnodeAvgMatrix {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (γ : R) (F : Matrix n n R) :
    (hbnodeAvgMatrix γ F).charpoly = F.charpoly.comp (X * (X + C γ)) := by
  rw [hbnodeAvgMatrix_def, charpoly_ghbnodeAvgMatrix, Matrix.one_mul]

/-- The characteristic polynomial of $-\bm{M} = -(t - T)\bm{H}$ satisfies
$\chi_{-\bm{M}}(X) = \chi_{(t - T)^2 \bm{J}\bm{F}}(X(X - (t - T)\gamma))$. -/
theorem charpoly_neg_ghbnodeIntegratedMatrix {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (t T γ : R) (J F : Matrix n n R) :
    (-ghbnodeIntegratedMatrix t T γ J F).charpoly =
      ((t - T) ^ 2 • (J * F)).charpoly.comp (X * (X - C ((t - T) * γ))) := by
  rw [neg_ghbnodeIntegratedMatrix_eq_blockDampedMatrix, charpoly_blockDampedMatrix]
  congr 2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-- The characteristic polynomial of $\bm{M} = (t - T)\bm{H}$ satisfies
$\chi_{\bm{M}}(X) = \chi_{(t - T)^2 \bm{J}\bm{F}}(X(X + (t - T)\gamma))$. -/
theorem charpoly_ghbnodeIntegratedMatrix {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (t T γ : R) (J F : Matrix n n R) :
    (ghbnodeIntegratedMatrix t T γ J F).charpoly =
      ((t - T) ^ 2 • (J * F)).charpoly.comp (X * (X + C ((t - T) * γ))) := by
  rw [ghbnodeIntegratedMatrix_eq_blockDampedMatrix, charpoly_blockDampedMatrix]
  congr 2
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  · rw [neg_mul, map_neg, sub_neg_eq_add]

/-- Pointwise evaluation of the characteristic polynomial of $\bm{H}$:
$\chi_{\bm{H}}(\lambda) = \chi_{\bm{J}\bm{F}}(\lambda(\lambda + \gamma))$. -/
theorem eval_charpoly_ghbnodeAvgMatrix {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (γ : R) (J F : Matrix n n R) (μ : R) :
    (ghbnodeAvgMatrix γ J F).charpoly.eval μ = (J * F).charpoly.eval (μ * (μ + γ)) := by
  rw [charpoly_ghbnodeAvgMatrix, Polynomial.eval_comp]
  simp

/-- Pointwise evaluation of the characteristic polynomial of $-\bm{M}$:
$\chi_{-\bm{M}}(\mu) = \chi_{(t - T)^2 \bm{J}\bm{F}}(\mu(\mu - (t - T)\gamma))$. -/
theorem eval_charpoly_neg_ghbnodeIntegratedMatrix {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (t T γ : R) (J F : Matrix n n R) (μ : R) :
    (-ghbnodeIntegratedMatrix t T γ J F).charpoly.eval μ =
      ((t - T) ^ 2 • (J * F)).charpoly.eval (μ * (μ - (t - T) * γ)) := by
  rw [charpoly_neg_ghbnodeIntegratedMatrix, Polynomial.eval_comp]
  simp

/-- Counterexample showing that $\chi_{\bm{H}}(\mu) \ne -\chi_{\bm{J}\bm{F}}(\mu(\mu + \gamma))$:
for $n = 1$, $\gamma = 0$, $\bm{J} = \bm{F} = 0$, and $\mu = 1$, the left-hand side equals $1$
whereas the negated right-hand side equals $-1$. -/
theorem charpoly_ghbnodeAvgMatrix_neg_counterexample :
    (ghbnodeAvgMatrix (0 : ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 0).charpoly.eval 1 ≠
      -((0 * 0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly.eval (1 * (1 + 0))) := by
  rw [eval_charpoly_ghbnodeAvgMatrix]
  have hchar : (0 * 0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  rw [hchar]
  norm_num

/-! ### Eigenvalue Pairing and Real-Part Count for $\bm{H}$, $\bm{M}$, and $-\bm{M}$ -/

private lemma exists_sq_eq_complex (d : ℂ) : ∃ s : ℂ, s ^ 2 = d :=
  IsAlgClosed.exists_pow_nat_eq d zero_lt_two

/-- Canonical pair of complex roots $(\mu_1, \mu_2)$ of the monic quadratic polynomial
$X(X - c) - \rho = X^2 - c X - \rho$ satisfying $\mu_1 + \mu_2 = c$ and $\mu_1 \mu_2 = -\rho$. -/
noncomputable def quadraticRootPair (c ρ : ℂ) : ℂ × ℂ :=
  let s := Classical.choose (exists_sq_eq_complex (c ^ 2 + 4 * ρ))
  ((c + s) / 2, (c - s) / 2)

theorem quadraticRootPair_add (c ρ : ℂ) :
    (quadraticRootPair c ρ).1 + (quadraticRootPair c ρ).2 = c := by
  dsimp [quadraticRootPair]
  ring

theorem quadraticRootPair_mul (c ρ : ℂ) :
    (quadraticRootPair c ρ).1 * (quadraticRootPair c ρ).2 = -ρ := by
  dsimp [quadraticRootPair]
  have hs : (Classical.choose (exists_sq_eq_complex (c ^ 2 + 4 * ρ))) ^ 2 = c ^ 2 + 4 * ρ :=
    Classical.choose_spec (exists_sq_eq_complex (c ^ 2 + 4 * ρ))
  linear_combination -hs / 4

theorem quadraticRootPair_fst_quad (c ρ : ℂ) :
    (quadraticRootPair c ρ).1 * ((quadraticRootPair c ρ).1 - c) = ρ := by
  calc
    (quadraticRootPair c ρ).1 * ((quadraticRootPair c ρ).1 - c) =
        (quadraticRootPair c ρ).1 *
          ((quadraticRootPair c ρ).1 -
            ((quadraticRootPair c ρ).1 + (quadraticRootPair c ρ).2)) := by
      rw [quadraticRootPair_add]
    _ = -((quadraticRootPair c ρ).1 * (quadraticRootPair c ρ).2) := by ring
    _ = ρ := by rw [quadraticRootPair_mul, neg_neg]

theorem quadraticRootPair_snd_quad (c ρ : ℂ) :
    (quadraticRootPair c ρ).2 * ((quadraticRootPair c ρ).2 - c) = ρ := by
  calc
    (quadraticRootPair c ρ).2 * ((quadraticRootPair c ρ).2 - c) =
        (quadraticRootPair c ρ).2 *
          ((quadraticRootPair c ρ).2 -
            ((quadraticRootPair c ρ).1 + (quadraticRootPair c ρ).2)) := by
      rw [quadraticRootPair_add]
    _ = -((quadraticRootPair c ρ).1 * (quadraticRootPair c ρ).2) := by ring
    _ = ρ := by rw [quadraticRootPair_mul, neg_neg]

theorem quadratic_factor_eq_mul_quadraticRootPair (c ρ : ℂ) :
    (X * (X - C c) - C ρ : ℂ[X]) =
      (X - C (quadraticRootPair c ρ).1) * (X - C (quadraticRootPair c ρ).2) := by
  set p := quadraticRootPair c ρ
  have hsum : c = p.1 + p.2 := (quadraticRootPair_add c ρ).symm
  have hmul : ρ = -(p.1 * p.2) := by
    rw [← neg_neg ρ, ← quadraticRootPair_mul c ρ]
  rw [hsum, hmul]
  simp only [map_add, map_neg, map_mul]
  ring

theorem monic_quadratic_factor (c ρ : ℂ) :
    (X * (X - C c) - C ρ : ℂ[X]).Monic := by
  rw [quadratic_factor_eq_mul_quadraticRootPair]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

theorem roots_quadratic_factor (c ρ : ℂ) :
    (X * (X - C c) - C ρ : ℂ[X]).roots =
      {(quadraticRootPair c ρ).1, (quadraticRootPair c ρ).2} := by
  rw [quadratic_factor_eq_mul_quadraticRootPair]
  have hne : ((X - C (quadraticRootPair c ρ).1) * (X - C (quadraticRootPair c ρ).2)) ≠ 0 :=
    ((monic_X_sub_C _).mul (monic_X_sub_C _)).ne_zero
  rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma comp_prod_map_X_sub_C (s : Multiset ℂ) (q : ℂ[X]) :
    ((s.map (fun ρ : ℂ ↦ (X - C ρ : ℂ[X]))).prod).comp q =
      (s.map (fun ρ : ℂ ↦ q - C ρ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih]

private lemma monic_prod_map_quadratic_factor (c : ℂ) (s : Multiset ℂ) :
    ((s.map (fun ρ : ℂ ↦ (X * (X - C c) - C ρ : ℂ[X]))).prod).Monic := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (monic_quadratic_factor c a).mul ih

private lemma roots_prod_map_quadratic_factor (c : ℂ) (s : Multiset ℂ) :
    ((s.map (fun ρ : ℂ ↦ (X * (X - C c) - C ρ : ℂ[X]))).prod).roots =
      (s.map (quadraticRootPair c)).bind (fun p ↦ {p.1, p.2}) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hne : (X * (X - C c) - C a) *
        (s.map (fun ρ : ℂ ↦ (X * (X - C c) - C ρ : ℂ[X]))).prod ≠ 0 :=
      ((monic_quadratic_factor c a).mul (monic_prod_map_quadratic_factor c s)).ne_zero
    rw [Polynomial.roots_mul hne, roots_quadratic_factor, ih, Multiset.map_cons,
      Multiset.cons_bind]

/-- For any monic polynomial $p \in \mathbb{C}[X]$ and constant $c \in \mathbb{C}$, the roots of
$p(X(X - c))$ partition into $\deg(p)$ pairs $(\mu_1, \mu_2)$ mapped from the roots of $p$,
each summing to $c$. -/
theorem roots_comp_mul_sub_C_eq_bind_quadraticRootPair {p : ℂ[X]} (hp : p.Monic) (c : ℂ) :
    (p.comp (X * (X - C c))).roots =
      (p.roots.map (quadraticRootPair c)).bind (fun pair ↦ {pair.1, pair.2}) := by
  have hprod : (p.roots.map (fun ρ : ℂ ↦ (X - C ρ : ℂ[X]))).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
      IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← hprod]
  rw [comp_prod_map_X_sub_C, roots_prod_map_quadratic_factor]

/-- The eigenvalues (with algebraic multiplicity) of any $2n \times 2n$ block matrix
$\begin{bmatrix} 0 & A \\ B & c I \end{bmatrix}$ over $\mathbb{C}$ partition into $n$ pairs
$(\mu_1, \mu_2)$ such that $\mu_1 + \mu_2 = c$ and $\mu_1(\mu_1 - c) = \mu_2(\mu_2 - c) =
-\mu_1 \mu_2$ is an eigenvalue of $A B$. -/
theorem exists_eigenvalue_pairs_blockDampedMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (A B : Matrix n n ℂ) :
    ∃ pairs : Multiset (ℂ × ℂ),
      pairs.card = Fintype.card n ∧
      (blockDampedMatrix c A B).charpoly.roots = pairs.bind (fun p ↦ {p.1, p.2}) ∧
      (∀ p ∈ pairs, p.1 + p.2 = c) ∧
      pairs.map (fun p ↦ p.1 * (p.1 - c)) = (A * B).charpoly.roots := by
  refine ⟨(A * B).charpoly.roots.map (quadraticRootPair c), ?_, ?_, ?_, ?_⟩
  · rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim]
  · rw [charpoly_blockDampedMatrix,
      roots_comp_mul_sub_C_eq_bind_quadraticRootPair (Matrix.charpoly_monic (A * B)) c]
  · intro p hp
    rcases Multiset.mem_map.mp hp with ⟨ρ, _, rfl⟩
    exact quadraticRootPair_add c ρ
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' (A * B).charpoly.roots]
    refine Multiset.map_congr rfl fun ρ _ ↦ ?_
    exact quadraticRootPair_fst_quad c ρ

/-- Eigenvalue pairing theorem for $-\bm{M}$: the $2n$ complex eigenvalues of
$-\bm{M} = -\mathrm{ghbnodeIntegratedMatrix}(t, T, \gamma, \bm{J}, \bm{F})$ partition into $n$
pairs whose sum is $(t - T)\gamma$. -/
theorem exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix
    {n : Type*} [Fintype n] [DecidableEq n] (t T γ : ℂ) (J F : Matrix n n ℂ) :
    ∃ pairs : Multiset (ℂ × ℂ),
      pairs.card = Fintype.card n ∧
      (-ghbnodeIntegratedMatrix t T γ J F).charpoly.roots = pairs.bind (fun p ↦ {p.1, p.2}) ∧
      ∀ p ∈ pairs, p.1 + p.2 = (t - T) * γ := by
  rw [neg_ghbnodeIntegratedMatrix_eq_blockDampedMatrix]
  obtain ⟨pairs, hcard, hroots, hsum, _⟩ :=
    exists_eigenvalue_pairs_blockDampedMatrix ((t - T) * γ) (-(t - T) • J) (-(t - T) • F)
  exact ⟨pairs, hcard, hroots, hsum⟩

/-- Eigenvalue pairing theorem for $\bm{H}$: the $2n$ complex eigenvalues of
$\bm{H} = \mathrm{ghbnodeAvgMatrix}(\gamma, \bm{J}, \bm{F})$ partition into $n$ pairs whose sum is
$-\gamma$, with $\lambda(\lambda + \gamma)$ mapping the pairs bijectively (with multiplicity) onto
the eigenvalues of $\bm{J}\bm{F}$. -/
theorem exists_eigenvalue_pairs_ghbnodeAvgMatrix
    {n : Type*} [Fintype n] [DecidableEq n] (γ : ℂ) (J F : Matrix n n ℂ) :
    ∃ pairs : Multiset (ℂ × ℂ),
      pairs.card = Fintype.card n ∧
      (ghbnodeAvgMatrix γ J F).charpoly.roots = pairs.bind (fun p ↦ {p.1, p.2}) ∧
      (∀ p ∈ pairs, p.1 + p.2 = -γ) ∧
      pairs.map (fun p ↦ p.1 * (p.1 + γ)) = (J * F).charpoly.roots := by
  rw [ghbnodeAvgMatrix_eq_blockDampedMatrix]
  obtain ⟨pairs, hcard, hroots, hsum, hquad⟩ :=
    exists_eigenvalue_pairs_blockDampedMatrix (-γ) J F
  refine ⟨pairs, hcard, hroots, hsum, ?_⟩
  simpa [sub_neg_eq_add] using hquad

/-- Eigenvalue pairing theorem for $\bm{M}$: the $2n$ complex eigenvalues of
$\bm{M} = \mathrm{ghbnodeIntegratedMatrix}(t, T, \gamma, \bm{J}, \bm{F})$ partition into $n$ pairs
whose sum is $-(t - T)\gamma$. -/
theorem exists_eigenvalue_pairs_ghbnodeIntegratedMatrix
    {n : Type*} [Fintype n] [DecidableEq n] (t T γ : ℂ) (J F : Matrix n n ℂ) :
    ∃ pairs : Multiset (ℂ × ℂ),
      pairs.card = Fintype.card n ∧
      (ghbnodeIntegratedMatrix t T γ J F).charpoly.roots = pairs.bind (fun p ↦ {p.1, p.2}) ∧
      ∀ p ∈ pairs, p.1 + p.2 = -(t - T) * γ := by
  rw [ghbnodeIntegratedMatrix_eq_blockDampedMatrix]
  obtain ⟨pairs, hcard, hroots, hsum, _⟩ :=
    exists_eigenvalue_pairs_blockDampedMatrix (-(t - T) * γ) ((t - T) • J) ((t - T) • F)
  exact ⟨pairs, hcard, hroots, hsum⟩

/-- For $t \le T$ and $\gamma \le 2a$, any pair of complex numbers $(\mu_1, \mu_2)$ whose
sum equals $(t - T)\gamma$ contains at least one element with real part at least $(t - T)a$. -/
theorem re_ge_of_pair_sum_eq {t T γ a : ℝ} (htT : t ≤ T) (hγa : γ ≤ 2 * a)
    {μ₁ μ₂ : ℂ} (hsum : μ₁ + μ₂ = ((t - T : ℝ) : ℂ) * (γ : ℂ)) :
    (t - T) * a ≤ μ₁.re ∨ (t - T) * a ≤ μ₂.re := by
  have hre : μ₁.re + μ₂.re = (t - T) * γ := by
    have := congrArg Complex.re hsum
    simpa using this
  have hbound : 2 * ((t - T) * a) ≤ μ₁.re + μ₂.re := by
    rw [hre]
    have hsub : t - T ≤ 0 := sub_nonpos.mpr htT
    calc
      2 * ((t - T) * a) = (t - T) * (2 * a) := by ring
      _ ≤ (t - T) * γ := mul_le_mul_of_nonpos_left hγa hsub
  by_contra! h
  linarith [h.1, h.2]

private lemma card_le_card_filter_bind_pair {pairs : Multiset (ℂ × ℂ)} {P : ℂ → Prop}
    [DecidablePred P] (hP : ∀ p ∈ pairs, P p.1 ∨ P p.2) :
    pairs.card ≤ ((pairs.bind (fun p ↦ ({p.1, p.2} : Multiset ℂ))).filter P).card := by
  induction pairs using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : P p.1 ∨ P p.2 := hP p (Multiset.mem_cons_self p s)
    have hih := ih (fun q hq ↦ hP q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.card_cons, Multiset.cons_bind, Multiset.filter_add, Multiset.card_add]
    have hp_card : 1 ≤ (({p.1, p.2} : Multiset ℂ).filter P).card := by
      rcases hp with hp1 | hp2
      · refine Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨p.1, ?_⟩)
        simp [hp1]
      · refine Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨p.2, ?_⟩)
        simp [hp2]
    omega

/-- When $t \le T$ and $\gamma \le 2a$, at least $n = \mathrm{card}(n)$ eigenvalues (counted with
multiplicity) of $-\bm{M} = -\mathrm{ghbnodeIntegratedMatrix}(t, T, \gamma, \bm{J}, \bm{F})$ have
real part at least $(t - T)a$. -/
theorem card_eigenvalues_re_ge_of_neg_ghbnodeIntegratedMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    {t T γ a : ℝ} (htT : t ≤ T) (hγa : γ ≤ 2 * a) (J F : Matrix n n ℂ) :
    Fintype.card n ≤
      (((-ghbnodeIntegratedMatrix (t : ℂ) (T : ℂ) (γ : ℂ) J F).charpoly.roots).filter
        (fun μ : ℂ ↦ (t - T) * a ≤ μ.re)).card := by
  obtain ⟨pairs, hcard, hroots, hsum⟩ :=
    exists_eigenvalue_pairs_neg_ghbnodeIntegratedMatrix (t : ℂ) (T : ℂ) (γ : ℂ) J F
  rw [← hcard, hroots]
  refine card_le_card_filter_bind_pair fun p hp ↦ ?_
  have hp_sum : p.1 + p.2 = ((t - T : ℝ) : ℂ) * (γ : ℂ) := by
    simpa using hsum p hp
  exact re_ge_of_pair_sum_eq htT hγa hp_sum

end Papers.arxiv_2110_04840
