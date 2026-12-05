module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "Improved Wall-Normal
   Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids", arXiv:2101.11475 (v1),
   https://arxiv.org/abs/2101.11475. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11475.SimplexFVM

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Least-Squares Nodal, Face-Averaged, and Cell-Averaged Wall-Normal Derivative Formulae

This module formalizes the least-squares gradient-based wall-normal derivative approximations on
simplex-element grids together with their linear exactness, convex face-to-cell decomposition, and
high-frequency $L^2$-variance filtering properties, under standard Lean axioms.

Working over an arbitrary real inner product space `E` (requiring `[CompleteSpace E]` only where
Riesz-represented scalar `gradient`s are invoked, and imposing no finite-dimensionality restriction
on `E`), we establish:

1. **Nodal gradient wall-normal derivative (`nodalWallNormalDeriv`)**: Projection `⟪∇u_i, n̂_i⟫` of
   a nodal gradient onto an inward unit normal, its bilinearity and Cauchy–Schwarz error bounds,
   and exactness for differentiable scalar fields, continuous affine scalar fields `E →ᴬ[ℝ] ℝ`, and
   weighted linear least-squares (LSQ) reconstructed nodal gradients.
2. **Face-averaged nodal-gradient (F-ANG) wall-normal derivative (`fangWallNormalDeriv`)**:
   Boundary-face normal derivative `⟪faceAvgGrad nodes grad, n̂_j⟫`, its 2-node boundary-edge
   specialization `edgeFangWallNormalDeriv` and `d`-simplex boundary-facet specialization
   `simplexFangWallNormalDeriv`, commutativity of normal projection with arithmetic averaging, and
   unconditional linear exactness on continuous affine scalar fields and end-to-end LSQ stencils.
3. **Cell-averaged nodal-gradient (C-ANG) wall-normal derivative (`cangWallNormalDeriv`) and
   general affine-weight exactness**: Simplex cell-averaged gradient `cellAvgGrad` (specializing to
   `(1 / 3) • (grad 0 + grad 1 + grad 2)` on 2D triangles), boundary-facet C-ANG derivative
   `simplexCangWallNormalDeriv`, the exact convex decomposition relating C-ANG to `[d / (d + 1)]`
   times F-ANG plus `[1 / (d + 1)]` times the interior vertex gradient, and linear exactness of
   arbitrary unit-sum affine-weighted nodal averages `weightedAvgGrad`.
4. **High-frequency filtering and $L^2$-variance contraction**: Exact finite-stencil Pythagorean and
   pairwise-difference variance identities on `E`, non-expansiveness of face and cell averaging on
   both vector gradient errors and projected wall-normal derivative errors, strict noise reduction
   for non-constant stencil errors, exact cancellation of zero-mean and alternating `±δ` nodal
   oscillations, and the `1 / (d + 1) < 1 / d ≤ 1` variance-scaling hierarchy comparing cell
   averaging, boundary-facet averaging, and single-node evaluation.

## Main declarations

* `Papers.arxiv_2101_11475.nodalWallNormalDeriv`,
  `Papers.arxiv_2101_11475.abs_nodalWallNormalDeriv_le_norm`,
  `Papers.arxiv_2101_11475.nodalWallNormalDeriv_of_hasGradientAt`,
  `Papers.arxiv_2101_11475.nodalWallNormalDeriv_gradient`,
  `Papers.arxiv_2101_11475.nodalWallNormalDeriv_lsq_exact`
* `Papers.arxiv_2101_11475.fangWallNormalDeriv`,
  `Papers.arxiv_2101_11475.edgeFangWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexFangWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fangWallNormalDeriv_exact`,
  `Papers.arxiv_2101_11475.simplexFangWallNormalDeriv_exact`,
  `Papers.arxiv_2101_11475.simplexFangWallNormalDeriv_lsq_exact`
* `Papers.arxiv_2101_11475.cellAvgGrad`,
  `Papers.arxiv_2101_11475.cellAvgGrad_fin_three`,
  `Papers.arxiv_2101_11475.cangWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexCangWallNormalDeriv`,
  `Papers.arxiv_2101_11475.cellAvgGrad_eq_convex_faceAvgGrad_add_interior`,
  `Papers.arxiv_2101_11475.simplexCangWallNormalDeriv_eq_convex`,
  `Papers.arxiv_2101_11475.weightedAvgGrad`,
  `Papers.arxiv_2101_11475.inner_weightedAvgGrad_eq_fderiv`,
  `Papers.arxiv_2101_11475.simplexCangWallNormalDeriv_exact`
* `Papers.arxiv_2101_11475.norm_faceAvgGrad_sq_eq`,
  `Papers.arxiv_2101_11475.norm_faceAvgGrad_sq_le`,
  `Papers.arxiv_2101_11475.fangWallNormalDeriv_sub_sq_le`,
  `Papers.arxiv_2101_11475.norm_faceAvgGrad_sq_lt_of_exists_ne`,
  `Papers.arxiv_2101_11475.faceAvgGrad_add_zero_sum_eq`,
  `Papers.arxiv_2101_11475.edgeFangWallNormalDeriv_alternating_cancel`,
  `Papers.arxiv_2101_11475.norm_cellAvgGrad_sq_lt_norm_faceAvgGrad_sq`

## Source correspondence

* Hiroaki Nishikawa, *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive
  Simplex-Element Grids*, `arXiv:2101.11475v1`:
  - Section 3.1 (``), Eq. (3.1): nodal gradient wall-normal derivative
    `nodalWallNormalDeriv` and its exactness (`nodalWallNormalDeriv_of_hasGradientAt`,
    `nodalWallNormalDeriv_gradient`, `nodalWallNormalDeriv_lsq_exact`).
  - Section 3.2 (``), Eq. (3.2) and lines 310–311: face-averaged nodal
    gradient wall-normal derivative `fangWallNormalDeriv`, two-node boundary-edge formula
    `edgeFangWallNormalDeriv`, simplex boundary-facet formula `simplexFangWallNormalDeriv`, and
    linear exactness (`fangWallNormalDeriv_exact`, `simplexFangWallNormalDeriv_exact`).
  - Section 3.3 (``), Eq. (3.3) and lines 323–324: cell-averaged nodal
    gradient `cellAvgGrad` (with 3-node triangle formula `cellAvgGrad_fin_three`), wall-normal
    derivative `cangWallNormalDeriv` / `simplexCangWallNormalDeriv`, and convex face-plus-interior
    decomposition (`cellAvgGrad_eq_convex_faceAvgGrad_add_interior`,
    `simplexCangWallNormalDeriv_eq_convex`).
  - Section 4.1 (``), lines 488–494: linear exactness of averaged nodal
    gradients under arbitrary affine weights (`weightedAvgGrad`, `inner_weightedAvgGrad_eq_fderiv`)
    and high-frequency filtering / variance reduction from single-node to face-averaged to
    cell-averaged nodal gradients (`norm_faceAvgGrad_sq_eq`, `norm_faceAvgGrad_sq_lt_of_exists_ne`,
    `faceAvgGrad_add_zero_sum_eq`, `norm_cellAvgGrad_sq_lt_norm_faceAvgGrad_sq`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_11475

open scoped RealInnerProductSpace

/-! ### 1. Nodal Gradient Wall-Normal Derivative -/

section NodalGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Wall-normal derivative `⟪grad_i, n_hat_i⟫` computed at a boundary node by projecting the nodal
gradient `grad_i` onto the inward unit wall-normal vector `n_hat_i`. -/
def nodalWallNormalDeriv (grad_i n_hat_i : E) : ℝ :=
  ⟪grad_i, n_hat_i⟫

theorem nodalWallNormalDeriv_def (grad_i n_hat_i : E) :
    nodalWallNormalDeriv grad_i n_hat_i = ⟪grad_i, n_hat_i⟫ :=
  rfl

@[simp, grind =]
theorem nodalWallNormalDeriv_zero_left (n_hat_i : E) :
    nodalWallNormalDeriv (0 : E) n_hat_i = 0 := by
  rw [nodalWallNormalDeriv_def, inner_zero_left]

@[simp, grind =]
theorem nodalWallNormalDeriv_zero_right (grad_i : E) :
    nodalWallNormalDeriv grad_i (0 : E) = 0 := by
  rw [nodalWallNormalDeriv_def, inner_zero_right]

theorem nodalWallNormalDeriv_comm (g n : E) :
    nodalWallNormalDeriv g n = nodalWallNormalDeriv n g := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, real_inner_comm]

theorem nodalWallNormalDeriv_add_left (g₁ g₂ n_hat_i : E) :
    nodalWallNormalDeriv (g₁ + g₂) n_hat_i =
      nodalWallNormalDeriv g₁ n_hat_i + nodalWallNormalDeriv g₂ n_hat_i := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_add_left]

theorem nodalWallNormalDeriv_sub_left (g₁ g₂ n_hat_i : E) :
    nodalWallNormalDeriv (g₁ - g₂) n_hat_i =
      nodalWallNormalDeriv g₁ n_hat_i - nodalWallNormalDeriv g₂ n_hat_i := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_sub_left]

@[simp]
theorem nodalWallNormalDeriv_neg_left (g n_hat_i : E) :
    nodalWallNormalDeriv (-g) n_hat_i = -nodalWallNormalDeriv g n_hat_i := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_neg_left]

theorem nodalWallNormalDeriv_smul_left (c : ℝ) (g n_hat_i : E) :
    nodalWallNormalDeriv (c • g) n_hat_i = c * nodalWallNormalDeriv g n_hat_i := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_smul_left, RCLike.conj_to_real]

theorem nodalWallNormalDeriv_sum_left {ι : Type*} (S : Finset ι) (g : ι → E) (n_hat_i : E) :
    nodalWallNormalDeriv (∑ v ∈ S, g v) n_hat_i =
      ∑ v ∈ S, nodalWallNormalDeriv (g v) n_hat_i := by
  rw [nodalWallNormalDeriv_def, sum_inner]
  simp_rw [nodalWallNormalDeriv_def]

theorem nodalWallNormalDeriv_add_right (grad_i n₁ n₂ : E) :
    nodalWallNormalDeriv grad_i (n₁ + n₂) =
      nodalWallNormalDeriv grad_i n₁ + nodalWallNormalDeriv grad_i n₂ := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_add_right]

theorem nodalWallNormalDeriv_sub_right (grad_i n₁ n₂ : E) :
    nodalWallNormalDeriv grad_i (n₁ - n₂) =
      nodalWallNormalDeriv grad_i n₁ - nodalWallNormalDeriv grad_i n₂ := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_sub_right]

@[simp]
theorem nodalWallNormalDeriv_neg_right (grad_i n : E) :
    nodalWallNormalDeriv grad_i (-n) = -nodalWallNormalDeriv grad_i n := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_neg_right]

theorem nodalWallNormalDeriv_smul_right (c : ℝ) (grad_i n : E) :
    nodalWallNormalDeriv grad_i (c • n) = c * nodalWallNormalDeriv grad_i n := by
  rw [nodalWallNormalDeriv_def, nodalWallNormalDeriv_def, inner_smul_right]

/-- Reversing from the inward to the outward unit normal of a simplex facet negates the nodal
wall-normal derivative. -/
theorem nodalWallNormalDeriv_unitOutwardNormal {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad_i : E) :
    nodalWallNormalDeriv grad_i (unitOutwardNormal s i) =
      -nodalWallNormalDeriv grad_i (unitInwardNormal s i) := by
  rw [unitOutwardNormal_def, nodalWallNormalDeriv_neg_right]

/-- General Cauchy–Schwarz bound `|nodalWallNormalDeriv grad_i n_hat_i| ≤ ‖grad_i‖ * ‖n_hat_i‖`. -/
theorem abs_nodalWallNormalDeriv_le_mul_norm (grad_i n_hat_i : E) :
    |nodalWallNormalDeriv grad_i n_hat_i| ≤ ‖grad_i‖ * ‖n_hat_i‖ := by
  rw [nodalWallNormalDeriv_def]
  exact abs_real_inner_le_norm grad_i n_hat_i

/-- Unit-normal Cauchy–Schwarz bound: when `‖n_hat_i‖ = 1`, the magnitude of the nodal wall-normal
derivative is bounded by `‖grad_i‖`. -/
theorem abs_nodalWallNormalDeriv_le_norm (grad_i : E) {n_hat_i : E} (hn : ‖n_hat_i‖ = 1) :
    |nodalWallNormalDeriv grad_i n_hat_i| ≤ ‖grad_i‖ := by
  simpa [hn] using abs_nodalWallNormalDeriv_le_mul_norm grad_i n_hat_i

/-- On any boundary facet of a `d`-simplex (`d ≥ 1`), projecting `grad_i` onto
`unitInwardNormal s i` is bounded in absolute value by `‖grad_i‖`. -/
theorem abs_nodalWallNormalDeriv_unitInwardNormal_le {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (grad_i : E) :
    |nodalWallNormalDeriv grad_i (unitInwardNormal s i)| ≤ ‖grad_i‖ :=
  abs_nodalWallNormalDeriv_le_norm grad_i (norm_unitInwardNormal s i)

/-- Error-contraction bound for `nodalWallNormalDeriv`: for any unit normal `‖n_hat_i‖ = 1`, the
wall-normal derivative error is bounded by the Euclidean gradient error `‖g₁ - g₂‖`. -/
theorem abs_nodalWallNormalDeriv_sub_le (g₁ g₂ : E) {n_hat_i : E} (hn : ‖n_hat_i‖ = 1) :
    |nodalWallNormalDeriv g₁ n_hat_i - nodalWallNormalDeriv g₂ n_hat_i| ≤ ‖g₁ - g₂‖ := by
  rw [← nodalWallNormalDeriv_sub_left]
  exact abs_nodalWallNormalDeriv_le_norm (g₁ - g₂) hn

/-- Normal-aligned gradient identity: projecting `c • n_hat_i` onto a unit vector `n_hat_i`
recovers `c` (showing sharpness of `abs_nodalWallNormalDeriv_le_norm`). -/
theorem nodalWallNormalDeriv_smul_self {n_hat_i : E} (hn : ‖n_hat_i‖ = 1) (c : ℝ) :
    nodalWallNormalDeriv (c • n_hat_i) n_hat_i = c := by
  rw [nodalWallNormalDeriv_smul_left, nodalWallNormalDeriv_def, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one]

/-- If `u : E → ℝ` has gradient `g` at `x_i` (`HasGradientAt u g x_i`), then `nodalWallNormalDeriv`
of `g` along `n_hat_i` equals the Fréchet directional derivative `fderiv ℝ u x_i n_hat_i`. -/
theorem nodalWallNormalDeriv_of_hasGradientAt [CompleteSpace E] {u : E → ℝ} {g x_i : E}
    (hu : HasGradientAt u g x_i) (n_hat_i : E) :
    nodalWallNormalDeriv g n_hat_i = fderiv ℝ u x_i n_hat_i := by
  rw [nodalWallNormalDeriv_def, hu.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

/-- Projecting the Riesz gradient `gradient u x_i` onto `n_hat_i` equals `fderiv ℝ u x_i n_hat_i`.
-/
theorem nodalWallNormalDeriv_gradient_eq_fderiv [CompleteSpace E] (u : E → ℝ) (x_i n_hat_i : E) :
    nodalWallNormalDeriv (gradient u x_i) n_hat_i = fderiv ℝ u x_i n_hat_i := by
  rw [nodalWallNormalDeriv_def, inner_gradient_left]

/-- Directional-derivative exactness at a differentiable boundary node: if
`DifferentiableAt ℝ u x_i`, then `t ↦ u (x_i + t • n_hat_i)` has 1D derivative
`nodalWallNormalDeriv (gradient u x_i) n_hat_i` at `t = 0`. -/
theorem hasDerivAt_nodalWallNormalDeriv_gradient [CompleteSpace E] {u : E → ℝ} {x_i : E}
    (hu : DifferentiableAt ℝ u x_i) (n_hat_i : E) :
    HasDerivAt (fun t : ℝ ↦ u (x_i + t • n_hat_i))
      (nodalWallNormalDeriv (gradient u x_i) n_hat_i) 0 := by
  rw [nodalWallNormalDeriv_gradient_eq_fderiv]
  have hline : HasDerivAt (fun t : ℝ ↦ x_i + t • n_hat_i) n_hat_i 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const n_hat_i).const_add x_i
  have huf : HasFDerivAt u (fderiv ℝ u x_i) (x_i + (0 : ℝ) • n_hat_i) := by
    simpa using hu.hasFDerivAt
  exact huf.comp_hasDerivAt 0 hline

/-- Unconditional exactness of `nodalWallNormalDeriv (gradient u x_i) n_hat_i` for any continuous
affine scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem nodalWallNormalDeriv_gradient [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x_i n_hat_i : E) :
    nodalWallNormalDeriv (gradient u x_i) n_hat_i = fderiv ℝ u x_i n_hat_i :=
  nodalWallNormalDeriv_gradient_eq_fderiv u x_i n_hat_i

/-- Basepoint independence of `nodalWallNormalDeriv (gradient u x_i) n_hat_i` for a continuous
affine scalar field `u : E →ᴬ[ℝ] ℝ`: the nodal wall-normal derivative at `x_i` equals the
directional derivative `fderiv ℝ u y n_hat_i` at any evaluation point `y : E` as well as the exact
increment `u (y + n_hat_i) - u y`. -/
theorem nodalWallNormalDeriv_gradient_affine_eq [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_i y n_hat_i : E) :
    nodalWallNormalDeriv (gradient u x_i) n_hat_i = fderiv ℝ u y n_hat_i := by
  rw [nodalWallNormalDeriv_gradient, u.fderiv, u.fderiv]

theorem nodalWallNormalDeriv_gradient_affine_sub [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_i y n_hat_i : E) :
    nodalWallNormalDeriv (gradient u x_i) n_hat_i = u (y + n_hat_i) - u y := by
  rw [nodalWallNormalDeriv_gradient_affine_eq u x_i y n_hat_i, u.fderiv]
  simpa [vsub_eq_sub] using u.contLinear_apply_vsub (y + n_hat_i) y

/-- Exactness of the LSQ-reconstructed nodal wall-normal derivative on continuous affine scalar
fields: when stencil weights are positive and stencil offsets have trivial orthogonal complement,
any solution `grad_i` of the LSQ normal equations at `x_i` yields the exact wall-normal derivative
`fderiv ℝ u x_i n_hat_i`. -/
theorem nodalWallNormalDeriv_lsq_exact [CompleteSpace E] {ι : Type*} {S : Finset ι} {ω : ι → ℝ}
    (hω : ∀ c ∈ S, 0 < ω c) {x_c : ι → E} {x_i : E}
    (hspan : (Submodule.span ℝ ((fun c ↦ x_c c - x_i) '' (S : Set ι)))ᗮ = ⊥)
    (u : E →ᴬ[ℝ] ℝ) {grad_i : E}
    (hlsq : lsqNormalMap S ω x_c x_i grad_i =
      lsqRhs S ω x_c x_i (fun c ↦ u (x_c c)) (u x_i))
    (n_hat_i : E) :
    nodalWallNormalDeriv grad_i n_hat_i = fderiv ℝ u x_i n_hat_i := by
  rw [(lsqNormalMap_eq_lsqRhs_iff_eq_gradient hω hspan u grad_i).mp hlsq,
    nodalWallNormalDeriv_gradient]

end NodalGradient

/-! ### 2. Face-Averaged Nodal Gradient (F-ANG) Wall-Normal Derivative -/

section FaceAveragedNodalGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Face-averaged nodal-gradient (F-ANG) wall-normal derivative `⟪faceAvgGrad nodes grad, n_hat_j⟫`
at a boundary face `j` with vertex set `nodes` and inward unit normal `n_hat_j`. -/
noncomputable def fangWallNormalDeriv {ι : Type*} (nodes : Finset ι) (grad : ι → E)
    (n_hat_j : E) : ℝ :=
  ⟪faceAvgGrad nodes grad, n_hat_j⟫

theorem fangWallNormalDeriv_def {ι : Type*} (nodes : Finset ι) (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j = ⟪faceAvgGrad nodes grad, n_hat_j⟫ :=
  rfl

theorem fangWallNormalDeriv_eq_nodalWallNormalDeriv {ι : Type*} (nodes : Finset ι) (grad : ι → E)
    (n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j =
      nodalWallNormalDeriv (faceAvgGrad nodes grad) n_hat_j :=
  rfl

@[simp]
theorem fangWallNormalDeriv_empty {ι : Type*} (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv (∅ : Finset ι) grad n_hat_j = 0 := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_empty, inner_zero_left]

@[simp]
theorem fangWallNormalDeriv_singleton {ι : Type*} (a : ι) (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv {a} grad n_hat_j = nodalWallNormalDeriv (grad a) n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_singleton, ← nodalWallNormalDeriv_def]

@[simp]
theorem fangWallNormalDeriv_const {ι : Type*} {nodes : Finset ι} (hnodes : nodes.Nonempty)
    (g n_hat_j : E) :
    fangWallNormalDeriv nodes (fun _ ↦ g) n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_const hnodes, ← nodalWallNormalDeriv_def]

/-- Commutativity of normal projection and face averaging: projecting the face-averaged nodal
gradient onto `n_hat_j` equals the arithmetic average of the nodal wall-normal derivatives along
`n_hat_j`. -/
theorem fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv {ι : Type*} (nodes : Finset ι)
    (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j =
      (nodes.card : ℝ)⁻¹ * ∑ v ∈ nodes, nodalWallNormalDeriv (grad v) n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_def, inner_smul_left, RCLike.conj_to_real, sum_inner]
  simp_rw [nodalWallNormalDeriv_def]

/-- Operator form of projection-averaging commutativity: `fangWallNormalDeriv` equals `faceAvgGrad`
applied directly to the scalar nodal projections `v ↦ nodalWallNormalDeriv (grad v) n_hat_j`. -/
theorem fangWallNormalDeriv_eq_faceAvgGrad_nodalWallNormalDeriv {ι : Type*} (nodes : Finset ι)
    (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j =
      faceAvgGrad nodes (fun v ↦ nodalWallNormalDeriv (grad v) n_hat_j) := by
  rw [fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv, faceAvgGrad_def, smul_eq_mul]

/-- Two-node boundary-edge F-ANG wall-normal derivative `⟪edgeFaceAvgGrad grad_l grad_r, n_hat_j⟫`
averaging the nodal gradients at the left and right endpoints of a 2D boundary edge. -/
noncomputable def edgeFangWallNormalDeriv (grad_l grad_r n_hat_j : E) : ℝ :=
  ⟪edgeFaceAvgGrad grad_l grad_r, n_hat_j⟫

theorem edgeFangWallNormalDeriv_def (grad_l grad_r n_hat_j : E) :
    edgeFangWallNormalDeriv grad_l grad_r n_hat_j = ⟪edgeFaceAvgGrad grad_l grad_r, n_hat_j⟫ :=
  rfl

@[simp]
theorem edgeFangWallNormalDeriv_self (g n_hat_j : E) :
    edgeFangWallNormalDeriv g g n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [edgeFangWallNormalDeriv_def, edgeFaceAvgGrad_self, ← nodalWallNormalDeriv_def]

theorem edgeFangWallNormalDeriv_comm (grad_l grad_r n_hat_j : E) :
    edgeFangWallNormalDeriv grad_l grad_r n_hat_j =
      edgeFangWallNormalDeriv grad_r grad_l n_hat_j := by
  rw [edgeFangWallNormalDeriv_def, edgeFaceAvgGrad_comm, ← edgeFangWallNormalDeriv_def]

/-- On any two-node boundary edge `{a, b}` (`a ≠ b`), `fangWallNormalDeriv` reduces to
`edgeFangWallNormalDeriv (grad a) (grad b) n_hat_j`. -/
theorem fangWallNormalDeriv_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (grad : ι → E) (n_hat_j : E) :
    fangWallNormalDeriv {a, b} grad n_hat_j =
      edgeFangWallNormalDeriv (grad a) (grad b) n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_pair_eq_edgeFaceAvgGrad hab,
    ← edgeFangWallNormalDeriv_def]

/-- Arithmetic-mean expansion of `edgeFangWallNormalDeriv` as the average of the left and right
nodal wall-normal derivatives along `n_hat_j`. -/
theorem edgeFangWallNormalDeriv_eq_avg (grad_l grad_r n_hat_j : E) :
    edgeFangWallNormalDeriv grad_l grad_r n_hat_j =
      (nodalWallNormalDeriv grad_l n_hat_j + nodalWallNormalDeriv grad_r n_hat_j) / 2 := by
  rw [edgeFangWallNormalDeriv_def, edgeFaceAvgGrad_def, inner_smul_left, RCLike.conj_to_real,
    inner_add_left, ← nodalWallNormalDeriv_def, ← nodalWallNormalDeriv_def]
  ring

private lemma card_compl_singleton_fin {d : ℕ} (i : Fin (d + 1)) :
    (({i}ᶜ : Finset (Fin (d + 1))).card : ℕ) = d := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]

private lemma nonempty_compl_singleton_fin {d : ℕ} [NeZero d] (i : Fin (d + 1)) :
    ({i}ᶜ : Finset (Fin (d + 1))).Nonempty := by
  rw [← Finset.card_pos, card_compl_singleton_fin]
  exact Nat.pos_of_ne_zero (NeZero.ne d)

/-- Boundary-facet F-ANG wall-normal derivative on a `d`-simplex `s` (`d ≥ 1`) across the facet
opposite vertex `i`, averaging the `d` facet nodal gradients in `{i}ᶜ` and projecting onto
`unitInwardNormal s i`. -/
noncomputable def simplexFangWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) : ℝ :=
  fangWallNormalDeriv ({i}ᶜ : Finset (Fin (d + 1))) grad (unitInwardNormal s i)

theorem simplexFangWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) :
    simplexFangWallNormalDeriv s i grad =
      fangWallNormalDeriv ({i}ᶜ : Finset (Fin (d + 1))) grad (unitInwardNormal s i) :=
  rfl

/-- Expansion of `simplexFangWallNormalDeriv` as `(1 / d)` times the sum of nodal wall-normal
derivatives over the `d` vertices of the facet opposite `i`. -/
theorem simplexFangWallNormalDeriv_eq_sum {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) :
    simplexFangWallNormalDeriv s i grad =
      (d : ℝ)⁻¹ * ∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))),
        nodalWallNormalDeriv (grad k) (unitInwardNormal s i) := by
  rw [simplexFangWallNormalDeriv_def, fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv,
    card_compl_singleton_fin]

/-- On a 2D triangle (`d = 2`), the F-ANG wall-normal derivative across the boundary edge opposite
vertex `2` equals `edgeFangWallNormalDeriv (grad 0) (grad 1) (unitInwardNormal s 2)`. -/
theorem simplexFangWallNormalDeriv_triangle_two (s : Affine.Simplex ℝ E 2) (grad : Fin 3 → E) :
    simplexFangWallNormalDeriv s 2 grad =
      edgeFangWallNormalDeriv (grad 0) (grad 1) (unitInwardNormal s 2) := by
  have hcompl : ({(2 : Fin 3)}ᶜ : Finset (Fin 3)) = {0, 1} := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [simplexFangWallNormalDeriv_def, hcompl, fangWallNormalDeriv_pair h01]

/-- Linear exactness of `fangWallNormalDeriv` on continuous affine scalar fields: if `nodes` is
nonempty and every nodal gradient on `nodes` equals `gradient u (pts v)`, then
`fangWallNormalDeriv nodes grad n_hat_j = fderiv ℝ u x_j n_hat_j`. -/
theorem fangWallNormalDeriv_exact [CompleteSpace E] {ι : Type*} {nodes : Finset ι}
    (hnodes : nodes.Nonempty) (u : E →ᴬ[ℝ] ℝ) (pts : ι → E) {grad : ι → E}
    (hgrad : ∀ v ∈ nodes, grad v = gradient u (pts v)) (x_j n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j = fderiv ℝ u x_j n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_eq_gradient hnodes u pts hgrad x_j,
    inner_gradient_left]

/-- Linear exactness of the 2-node edge F-ANG wall-normal derivative on continuous affine scalar
fields. -/
theorem edgeFangWallNormalDeriv_exact [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x_l x_r x_j n_hat_j : E) :
    edgeFangWallNormalDeriv (gradient u x_l) (gradient u x_r) n_hat_j = fderiv ℝ u x_j n_hat_j := by
  rw [edgeFangWallNormalDeriv_def, edgeFaceAvgGrad_eq_gradient u x_l x_r x_j, inner_gradient_left]

/-- Unconditional linear exactness of `simplexFangWallNormalDeriv` at the boundary-facet centroid
`s.faceOppositeCentroid i` for any continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem simplexFangWallNormalDeriv_exact [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) :
    simplexFangWallNormalDeriv s i (fun k ↦ gradient u (s.points k)) =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  fangWallNormalDeriv_exact (nonempty_compl_singleton_fin i) u s.points (fun _ _ ↦ rfl)
    (s.faceOppositeCentroid i) (unitInwardNormal s i)

/-- End-to-end LSQ-to-F-ANG wall-normal derivative linear exactness: if at each face node
`v ∈ nodes` (`nodes.Nonempty`), `grad v` solves the positive-weight spanning LSQ normal equations
for `u : E →ᴬ[ℝ] ℝ`, then `fangWallNormalDeriv nodes grad n_hat_j = fderiv ℝ u x_j n_hat_j`. -/
theorem fangWallNormalDeriv_lsq_exact [CompleteSpace E] {ι κ : Type*} {nodes : Finset ι}
    (hnodes : nodes.Nonempty) (u : E →ᴬ[ℝ] ℝ) (stencil : ι → Finset κ) (ω : ι → κ → ℝ)
    (x_c : κ → E) (pts : ι → E) {grad : ι → E}
    (hω : ∀ v ∈ nodes, ∀ c ∈ stencil v, 0 < ω v c)
    (hspan : ∀ v ∈ nodes,
      (Submodule.span ℝ ((fun c ↦ x_c c - pts v) '' (stencil v : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ v ∈ nodes,
      lsqNormalMap (stencil v) (ω v) x_c (pts v) (grad v) =
        lsqRhs (stencil v) (ω v) x_c (pts v) (fun c ↦ u (x_c c)) (u (pts v)))
    (x_j n_hat_j : E) :
    fangWallNormalDeriv nodes grad n_hat_j = fderiv ℝ u x_j n_hat_j :=
  fangWallNormalDeriv_exact hnodes u pts
    (fun v hv ↦ (lsqNormalMap_eq_lsqRhs_iff_eq_gradient (hω v hv) (hspan v hv) u (grad v)).mp
      (hlsq v hv))
    x_j n_hat_j

/-- End-to-end LSQ-to-F-ANG wall-normal derivative linear exactness on a boundary facet of a
`d`-simplex `s` (`d ≥ 1`). -/
theorem simplexFangWallNormalDeriv_lsq_exact [CompleteSpace E] {κ : Type*} {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ)
    (stencil : Fin (d + 1) → Finset κ) (ω : Fin (d + 1) → κ → ℝ) (x_c : κ → E)
    {grad : Fin (d + 1) → E}
    (hω : ∀ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), ∀ c ∈ stencil k, 0 < ω k c)
    (hspan : ∀ k ∈ ({i}ᶜ : Finset (Fin (d + 1))),
      (Submodule.span ℝ ((fun c ↦ x_c c - s.points k) '' (stencil k : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ k ∈ ({i}ᶜ : Finset (Fin (d + 1))),
      lsqNormalMap (stencil k) (ω k) x_c (s.points k) (grad k) =
        lsqRhs (stencil k) (ω k) x_c (s.points k) (fun c ↦ u (x_c c)) (u (s.points k))) :
    simplexFangWallNormalDeriv s i grad =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  fangWallNormalDeriv_lsq_exact (nonempty_compl_singleton_fin i) u stencil ω x_c s.points
    hω hspan hlsq (s.faceOppositeCentroid i) (unitInwardNormal s i)

end FaceAveragedNodalGradient

/-! ### 3. Cell-Averaged Nodal Gradients (C-ANG) and General Affine-Weight Exactness -/

section CellAveragedAndWeightedGradients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cell-averaged nodal gradient `faceAvgGrad Finset.univ grad` over all `d + 1` vertices of a
`d`-simplex cell. -/
noncomputable def cellAvgGrad {d : ℕ} (grad : Fin (d + 1) → E) : E :=
  faceAvgGrad Finset.univ grad

theorem cellAvgGrad_def {d : ℕ} (grad : Fin (d + 1) → E) :
    cellAvgGrad grad = faceAvgGrad Finset.univ grad :=
  rfl

/-- Explicit arithmetic-mean expansion `((d + 1)⁻¹) • ∑ k, grad k` of `cellAvgGrad`. -/
theorem cellAvgGrad_eq_sum {d : ℕ} (grad : Fin (d + 1) → E) :
    cellAvgGrad grad = (d + 1 : ℝ)⁻¹ • ∑ k : Fin (d + 1), grad k := by
  rw [cellAvgGrad_def, faceAvgGrad_def, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one]

@[simp]
theorem cellAvgGrad_const {d : ℕ} (g : E) :
    cellAvgGrad (fun _ : Fin (d + 1) ↦ g) = g := by
  rw [cellAvgGrad_def, faceAvgGrad_const Finset.univ_nonempty]

theorem cellAvgGrad_add {d : ℕ} (g₁ g₂ : Fin (d + 1) → E) :
    cellAvgGrad (fun k ↦ g₁ k + g₂ k) = cellAvgGrad g₁ + cellAvgGrad g₂ := by
  rw [cellAvgGrad_eq_sum, cellAvgGrad_eq_sum, cellAvgGrad_eq_sum, Finset.sum_add_distrib, smul_add]

theorem cellAvgGrad_smul {d : ℕ} (c : ℝ) (grad : Fin (d + 1) → E) :
    cellAvgGrad (fun k ↦ c • grad k) = c • cellAvgGrad grad := by
  rw [cellAvgGrad_eq_sum, cellAvgGrad_eq_sum, ← Finset.smul_sum, smul_comm]

/-- Two-dimensional triangular-cell specialization (`d = 2`): `cellAvgGrad` averages the three
vertex gradients `(1 / 3) • (grad 0 + grad 1 + grad 2)`. -/
theorem cellAvgGrad_fin_three (grad : Fin 3 → E) :
    cellAvgGrad grad = (3 : ℝ)⁻¹ • (grad 0 + grad 1 + grad 2) := by
  rw [cellAvgGrad_eq_sum, Fin.sum_univ_three]
  norm_num

/-- Three-dimensional tetrahedral-cell specialization (`d = 3`): `cellAvgGrad` averages the four
vertex gradients `(1 / 4) • (grad 0 + grad 1 + grad 2 + grad 3)`. -/
theorem cellAvgGrad_fin_four (grad : Fin 4 → E) :
    cellAvgGrad grad = (4 : ℝ)⁻¹ • (grad 0 + grad 1 + grad 2 + grad 3) := by
  rw [cellAvgGrad_eq_sum, Fin.sum_univ_four]
  norm_num

/-- Cell-averaged nodal-gradient (C-ANG) wall-normal derivative `⟪cellAvgGrad grad, n_hat_j⟫`
evaluated along a boundary face normal `n_hat_j`. -/
noncomputable def cangWallNormalDeriv {d : ℕ} (grad : Fin (d + 1) → E) (n_hat_j : E) : ℝ :=
  ⟪cellAvgGrad grad, n_hat_j⟫

theorem cangWallNormalDeriv_def {d : ℕ} (grad : Fin (d + 1) → E) (n_hat_j : E) :
    cangWallNormalDeriv grad n_hat_j = ⟪cellAvgGrad grad, n_hat_j⟫ :=
  rfl

theorem cangWallNormalDeriv_eq_fangWallNormalDeriv {d : ℕ} (grad : Fin (d + 1) → E) (n_hat_j : E) :
    cangWallNormalDeriv grad n_hat_j = fangWallNormalDeriv Finset.univ grad n_hat_j :=
  rfl

@[simp]
theorem cangWallNormalDeriv_const {d : ℕ} (g n_hat_j : E) :
    cangWallNormalDeriv (fun _ : Fin (d + 1) ↦ g) n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [cangWallNormalDeriv_def, cellAvgGrad_const, ← nodalWallNormalDeriv_def]

/-- Expansion of `cangWallNormalDeriv` as the arithmetic average of all `d + 1` nodal wall-normal
derivatives along `n_hat_j`. -/
theorem cangWallNormalDeriv_eq_sum {d : ℕ} (grad : Fin (d + 1) → E) (n_hat_j : E) :
    cangWallNormalDeriv grad n_hat_j =
      (d + 1 : ℝ)⁻¹ * ∑ k : Fin (d + 1), nodalWallNormalDeriv (grad k) n_hat_j := by
  rw [cangWallNormalDeriv_eq_fangWallNormalDeriv, fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv,
    Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Two-dimensional triangular-cell expansion of `cangWallNormalDeriv` as the average of the three
vertex projections onto `n_hat_j`. -/
theorem cangWallNormalDeriv_fin_three (grad : Fin 3 → E) (n_hat_j : E) :
    cangWallNormalDeriv grad n_hat_j =
      (nodalWallNormalDeriv (grad 0) n_hat_j + nodalWallNormalDeriv (grad 1) n_hat_j +
        nodalWallNormalDeriv (grad 2) n_hat_j) / 3 := by
  rw [cangWallNormalDeriv_eq_sum, Fin.sum_univ_three]
  ring

/-- Boundary-facet C-ANG wall-normal derivative on a `d`-simplex `s` (`d ≥ 1`) across the facet
opposite vertex `i`, projecting the cell-averaged gradient onto `unitInwardNormal s i`. -/
noncomputable def simplexCangWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) : ℝ :=
  cangWallNormalDeriv grad (unitInwardNormal s i)

theorem simplexCangWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) :
    simplexCangWallNormalDeriv s i grad = cangWallNormalDeriv grad (unitInwardNormal s i) :=
  rfl

theorem simplexCangWallNormalDeriv_eq_sum {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) :
    simplexCangWallNormalDeriv s i grad =
      (d + 1 : ℝ)⁻¹ * ∑ k : Fin (d + 1), nodalWallNormalDeriv (grad k) (unitInwardNormal s i) :=
  cangWallNormalDeriv_eq_sum grad (unitInwardNormal s i)

/-- Exact convex decomposition of `cellAvgGrad` into `[d / (d + 1)]` times the opposite-facet
average `faceAvgGrad ({i}ᶜ) grad` plus `[1 / (d + 1)]` times the interior vertex gradient
`grad i`. -/
theorem cellAvgGrad_eq_convex_faceAvgGrad_add_interior {d : ℕ} (i : Fin (d + 1))
    (grad : Fin (d + 1) → E) :
    cellAvgGrad grad =
      ((d : ℝ) / (d + 1)) • faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) grad +
        ((1 : ℝ) / (d + 1)) • grad i := by
  by_cases hd : d = 0
  · subst hd
    rw [cellAvgGrad_eq_sum, Fin.sum_univ_one, Fin.eq_zero i]
    norm_num
  · have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hsplit : ∑ k : Fin (d + 1), grad k =
        (∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), grad k) + grad i := by
      rw [← Finset.sum_compl_add_sum {i}, Finset.sum_singleton]
    have hcoef : (d : ℝ) / ((d : ℝ) + 1) * (d : ℝ)⁻¹ = ((d : ℝ) + 1)⁻¹ := by
      field_simp [hdr]
    rw [cellAvgGrad_eq_sum, hsplit, smul_add, faceAvgGrad_def, card_compl_singleton_fin, smul_smul,
      hcoef, one_div]

/-- Exact convex decomposition of `simplexCangWallNormalDeriv` on a `d`-simplex (`d ≥ 1`) as a
convex combination with weights `d / (d + 1)` on `simplexFangWallNormalDeriv` and `1 / (d + 1)` on
the interior vertex derivative `nodalWallNormalDeriv (grad i) (unitInwardNormal s i)`. -/
theorem simplexCangWallNormalDeriv_eq_convex {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (grad : Fin (d + 1) → E) :
    simplexCangWallNormalDeriv s i grad =
      ((d : ℝ) / (d + 1)) * simplexFangWallNormalDeriv s i grad +
        ((1 : ℝ) / (d + 1)) * nodalWallNormalDeriv (grad i) (unitInwardNormal s i) := by
  rw [simplexCangWallNormalDeriv_def, cangWallNormalDeriv_def,
    cellAvgGrad_eq_convex_faceAvgGrad_add_interior i grad, inner_add_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, ← fangWallNormalDeriv_def,
    ← simplexFangWallNormalDeriv_def, ← nodalWallNormalDeriv_def]

/-- Two-dimensional triangular-cell specialization (`d = 2`) of the C-ANG / F-ANG decomposition:
`simplexCangWallNormalDeriv` weights the boundary-edge F-ANG derivative by `2 / 3` and the interior
vertex nodal derivative by `1 / 3`. -/
theorem simplexCangWallNormalDeriv_triangle_eq_convex (s : Affine.Simplex ℝ E 2) (i : Fin 3)
    (grad : Fin 3 → E) :
    simplexCangWallNormalDeriv s i grad =
      (2 / 3 : ℝ) * simplexFangWallNormalDeriv s i grad +
        (1 / 3 : ℝ) * nodalWallNormalDeriv (grad i) (unitInwardNormal s i) := by
  rw [simplexCangWallNormalDeriv_eq_convex s i grad]
  norm_num

/-- General affine-weighted nodal gradient `∑_{v ∈ S} w v • grad v` over a finite stencil `S` with
arbitrary real weights `w : ι → ℝ` (not restricted to uniform or nonnegative weights). -/
def weightedAvgGrad {ι : Type*} (S : Finset ι) (w : ι → ℝ) (grad : ι → E) : E :=
  ∑ v ∈ S, w v • grad v

theorem weightedAvgGrad_def {ι : Type*} (S : Finset ι) (w : ι → ℝ) (grad : ι → E) :
    weightedAvgGrad S w grad = ∑ v ∈ S, w v • grad v :=
  rfl

@[simp, grind =]
theorem weightedAvgGrad_empty {ι : Type*} (w : ι → ℝ) (grad : ι → E) :
    weightedAvgGrad (∅ : Finset ι) w grad = 0 := by
  rw [weightedAvgGrad_def, Finset.sum_empty]

@[simp]
theorem weightedAvgGrad_zero_weights {ι : Type*} (S : Finset ι) (grad : ι → E) :
    weightedAvgGrad S (fun _ ↦ (0 : ℝ)) grad = 0 := by
  rw [weightedAvgGrad_def]
  simp

/-- Uniform-weight specialization: `faceAvgGrad S grad` is `weightedAvgGrad` with equal weights
`(|S|)⁻¹`. -/
theorem faceAvgGrad_eq_weightedAvgGrad {ι : Type*} (S : Finset ι) (grad : ι → E) :
    faceAvgGrad S grad = weightedAvgGrad S (fun _ ↦ (S.card : ℝ)⁻¹) grad := by
  rw [faceAvgGrad_def, weightedAvgGrad_def, Finset.smul_sum]

/-- Any unit-sum weight family `∑_{v ∈ S} w v = 1` reproduces a constant vector `g` on `S`. -/
theorem weightedAvgGrad_eq_of_forall_eq {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∑ v ∈ S, w v = 1) {grad : ι → E} {g : E} (hgrad : ∀ v ∈ S, grad v = g) :
    weightedAvgGrad S w grad = g := by
  rw [weightedAvgGrad_def, Finset.sum_congr rfl fun v hv ↦ by rw [hgrad v hv], ← Finset.sum_smul,
    hw, one_smul]

/-- General affine-weight gradient linear exactness: for arbitrary (possibly non-uniform or signed)
weights satisfying `∑_{v ∈ S} w v = 1`, if every nodal gradient on `S` equals
`gradient u (pts v)` for a continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`, then
`weightedAvgGrad S w grad` equals `gradient u x_j`. -/
theorem weightedAvgGrad_eq_gradient [CompleteSpace E] {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∑ v ∈ S, w v = 1) (u : E →ᴬ[ℝ] ℝ) (pts : ι → E) {grad : ι → E}
    (hgrad : ∀ v ∈ S, grad v = gradient u (pts v)) (x_j : E) :
    weightedAvgGrad S w grad = gradient u x_j := by
  refine weightedAvgGrad_eq_of_forall_eq hw fun v hv ↦ ?_
  rw [hgrad v hv, gradient, gradient, u.fderiv, u.fderiv]

/-- General affine-weight wall-normal derivative linear exactness: for any weights with
`∑_{v ∈ S} w v = 1`, averaging exact nodal gradients of `u : E →ᴬ[ℝ] ℝ` reproduces
`fderiv ℝ u x_j n_hat_j` along any normal direction `n_hat_j`. -/
theorem inner_weightedAvgGrad_eq_fderiv [CompleteSpace E] {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∑ v ∈ S, w v = 1) (u : E →ᴬ[ℝ] ℝ) (pts : ι → E) {grad : ι → E}
    (hgrad : ∀ v ∈ S, grad v = gradient u (pts v)) (x_j n_hat_j : E) :
    ⟪weightedAvgGrad S w grad, n_hat_j⟫ = fderiv ℝ u x_j n_hat_j := by
  rw [weightedAvgGrad_eq_gradient hw u pts hgrad x_j, inner_gradient_left]

/-- End-to-end LSQ + arbitrary unit-sum affine-weight averaging linear exactness for wall-normal
derivatives of continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`. -/
theorem inner_weightedAvgGrad_lsq_exact [CompleteSpace E] {ι κ : Type*} {S : Finset ι} {w : ι → ℝ}
    (hw : ∑ v ∈ S, w v = 1) (u : E →ᴬ[ℝ] ℝ) (stencil : ι → Finset κ) (ω : ι → κ → ℝ)
    (x_c : κ → E) (pts : ι → E) {grad : ι → E}
    (hω : ∀ v ∈ S, ∀ c ∈ stencil v, 0 < ω v c)
    (hspan : ∀ v ∈ S,
      (Submodule.span ℝ ((fun c ↦ x_c c - pts v) '' (stencil v : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ v ∈ S,
      lsqNormalMap (stencil v) (ω v) x_c (pts v) (grad v) =
        lsqRhs (stencil v) (ω v) x_c (pts v) (fun c ↦ u (x_c c)) (u (pts v)))
    (x_j n_hat_j : E) :
    ⟪weightedAvgGrad S w grad, n_hat_j⟫ = fderiv ℝ u x_j n_hat_j :=
  inner_weightedAvgGrad_eq_fderiv hw u pts
    (fun v hv ↦ (lsqNormalMap_eq_lsqRhs_iff_eq_gradient (hω v hv) (hspan v hv) u (grad v)).mp
      (hlsq v hv))
    x_j n_hat_j

/-- Linear exactness of `cellAvgGrad` on continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`. -/
theorem cellAvgGrad_eq_gradient [CompleteSpace E] {d : ℕ} (u : E →ᴬ[ℝ] ℝ)
    (pts : Fin (d + 1) → E) {grad : Fin (d + 1) → E}
    (hgrad : ∀ k : Fin (d + 1), grad k = gradient u (pts k)) (x_j : E) :
    cellAvgGrad grad = gradient u x_j := by
  rw [cellAvgGrad_def, faceAvgGrad_eq_weightedAvgGrad]
  have hw : ∑ _ : Fin (d + 1), ((Finset.univ : Finset (Fin (d + 1))).card : ℝ)⁻¹ = 1 := by
    have hcard : ((Finset.univ : Finset (Fin (d + 1))).card : ℝ) ≠ 0 := by
      simp [Nat.cast_add_one_ne_zero]
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  exact weightedAvgGrad_eq_gradient hw u pts (fun k _ ↦ hgrad k) x_j

/-- Linear exactness of `cangWallNormalDeriv` on continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`. -/
theorem cangWallNormalDeriv_exact [CompleteSpace E] {d : ℕ} (u : E →ᴬ[ℝ] ℝ)
    (pts : Fin (d + 1) → E) {grad : Fin (d + 1) → E}
    (hgrad : ∀ k : Fin (d + 1), grad k = gradient u (pts k)) (x_j n_hat_j : E) :
    cangWallNormalDeriv grad n_hat_j = fderiv ℝ u x_j n_hat_j := by
  rw [cangWallNormalDeriv_def, cellAvgGrad_eq_gradient u pts hgrad x_j, inner_gradient_left]

/-- Unconditional linear exactness of `simplexCangWallNormalDeriv` at the boundary-facet centroid
`s.faceOppositeCentroid i` for any continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem simplexCangWallNormalDeriv_exact [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) :
    simplexCangWallNormalDeriv s i (fun k ↦ gradient u (s.points k)) =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  cangWallNormalDeriv_exact u s.points (fun _ ↦ rfl) (s.faceOppositeCentroid i)
    (unitInwardNormal s i)

/-- Consistency of C-ANG and F-ANG on continuous affine scalar fields: on any simplex boundary
facet, `simplexCangWallNormalDeriv` and `simplexFangWallNormalDeriv` coincide identically. -/
theorem simplexCangWallNormalDeriv_eq_simplexFangWallNormalDeriv_of_affine [CompleteSpace E]
    {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) :
    simplexCangWallNormalDeriv s i (fun k ↦ gradient u (s.points k)) =
      simplexFangWallNormalDeriv s i (fun k ↦ gradient u (s.points k)) := by
  rw [simplexCangWallNormalDeriv_exact, simplexFangWallNormalDeriv_exact]

/-- End-to-end LSQ-to-C-ANG wall-normal derivative linear exactness on a `d`-simplex (`d ≥ 1`). -/
theorem simplexCangWallNormalDeriv_lsq_exact [CompleteSpace E] {κ : Type*} {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ)
    (stencil : Fin (d + 1) → Finset κ) (ω : Fin (d + 1) → κ → ℝ) (x_c : κ → E)
    {grad : Fin (d + 1) → E}
    (hω : ∀ k : Fin (d + 1), ∀ c ∈ stencil k, 0 < ω k c)
    (hspan : ∀ k : Fin (d + 1),
      (Submodule.span ℝ ((fun c ↦ x_c c - s.points k) '' (stencil k : Set κ)))ᗮ = ⊥)
    (hlsq : ∀ k : Fin (d + 1),
      lsqNormalMap (stencil k) (ω k) x_c (s.points k) (grad k) =
        lsqRhs (stencil k) (ω k) x_c (s.points k) (fun c ↦ u (x_c c)) (u (s.points k))) :
    simplexCangWallNormalDeriv s i grad =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  cangWallNormalDeriv_exact u s.points
    (fun k ↦ (lsqNormalMap_eq_lsqRhs_iff_eq_gradient (hω k) (hspan k) u (grad k)).mp (hlsq k))
    (s.faceOppositeCentroid i) (unitInwardNormal s i)

end CellAveragedAndWeightedGradients

/-! ### 4. High-Frequency Filtering and $L^2$-Variance Contraction -/

section HighFrequencyFiltering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polynomial pairwise-difference identity on any finite stencil `S` in a real inner product space:
`∑_{v ∈ S} ∑_{w ∈ S} ‖e_v - e_w‖² = 2 |S| ∑_{v ∈ S} ‖e_v‖² - 2 ‖∑_{v ∈ S} e_v‖²`. -/
theorem sum_norm_sub_sq_eq {ι : Type*} (S : Finset ι) (err : ι → E) :
    ∑ v ∈ S, ∑ w ∈ S, ‖err v - err w‖ ^ 2 =
      2 * (S.card : ℝ) * (∑ v ∈ S, ‖err v‖ ^ 2) - 2 * ‖∑ v ∈ S, err v‖ ^ 2 := by
  have hexp : ∀ v w : ι, ‖err v - err w‖ ^ 2 =
      (‖err v‖ ^ 2 + ‖err w‖ ^ 2) - 2 * ⟪err v, err w⟫ := fun v w ↦ by
    rw [norm_sub_sq_real]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hinner : ∑ v ∈ S, ∑ w ∈ S, ⟪err v, err w⟫ = ‖∑ v ∈ S, err v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [inner_sum]
  rw [hinner]
  ring

/-- Exact finite-stencil Pythagorean / pairwise-difference variance identity on `E`: for any
nonempty node set `S` and nodal vector/error field `err : ι → E`, the squared norm of
`faceAvgGrad S err` equals the average squared nodal norm minus the nonnegative pairwise-difference
variance `(2 |S|²)⁻¹ ∑_{v ∈ S} ∑_{w ∈ S} ‖err v - err w‖²`. -/
theorem norm_faceAvgGrad_sq_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (err : ι → E) :
    ‖faceAvgGrad S err‖ ^ 2 =
      (S.card : ℝ)⁻¹ * (∑ v ∈ S, ‖err v‖ ^ 2) -
        (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ v ∈ S, ∑ w ∈ S, ‖err v - err w‖ ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hcard_nonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
  have hnorm : ‖faceAvgGrad S err‖ ^ 2 = ((S.card : ℝ)⁻¹) ^ 2 * ‖∑ v ∈ S, err v‖ ^ 2 := by
    rw [faceAvgGrad_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hcard_nonneg, mul_pow]
  rw [hnorm, sum_norm_sub_sq_eq]
  field_simp [hcard]
  ring

/-- Centered Pythagorean variance decomposition on `E`: the mean squared nodal norm splits into the
squared norm of `faceAvgGrad S err` plus the mean squared fluctuation around `faceAvgGrad S err`. -/
theorem mean_norm_sq_eq_norm_faceAvgGrad_sq_add {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (err : ι → E) :
    (S.card : ℝ)⁻¹ * (∑ v ∈ S, ‖err v‖ ^ 2) =
      ‖faceAvgGrad S err‖ ^ 2 +
        (S.card : ℝ)⁻¹ * ∑ v ∈ S, ‖err v - faceAvgGrad S err‖ ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  set g := faceAvgGrad S err
  have hsum : ∑ v ∈ S, err v = (S.card : ℝ) • g := by
    dsimp only [g]
    rw [faceAvgGrad_def, smul_smul, mul_inv_cancel₀ hcard, one_smul]
  have hexp : ∀ v : ι, ‖err v - g‖ ^ 2 = ‖err v‖ ^ 2 - 2 * ⟪err v, g⟫ + ‖g‖ ^ 2 :=
    fun v ↦ norm_sub_sq_real (err v) g
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    hsum, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, Finset.sum_const,
    nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Non-expansiveness ($L^2$ contraction) of `faceAvgGrad`: for any finite set `S`, the squared
Euclidean norm of the averaged vector/error field never exceeds the arithmetic mean of the squared
nodal norms. -/
theorem norm_faceAvgGrad_sq_le {ι : Type*} (S : Finset ι) (err : ι → E) :
    ‖faceAvgGrad S err‖ ^ 2 ≤ (S.card : ℝ)⁻¹ * ∑ v ∈ S, ‖err v‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [norm_faceAvgGrad_sq_eq hS]
    have hnonneg : 0 ≤ (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ v ∈ S, ∑ w ∈ S, ‖err v - err w‖ ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Non-expansiveness ($L^2$ contraction) of `cellAvgGrad` across the `d + 1` vertices of a simplex
cell. -/
theorem norm_cellAvgGrad_sq_le {d : ℕ} (err : Fin (d + 1) → E) :
    ‖cellAvgGrad err‖ ^ 2 ≤ (d + 1 : ℝ)⁻¹ * ∑ k : Fin (d + 1), ‖err k‖ ^ 2 := by
  simpa [cellAvgGrad_def, Nat.cast_add, Nat.cast_one] using
    norm_faceAvgGrad_sq_le (Finset.univ : Finset (Fin (d + 1))) err

/-- Exact variance identity for projected wall-normal derivative errors: for any nonempty node set
`S` and reference scalar value `exact`, the squared error of `fangWallNormalDeriv` equals the mean
squared nodal wall-normal error minus the pairwise nodal derivative variance. -/
theorem fangWallNormalDeriv_sub_sq_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (grad : ι → E) (n_hat_j : E) (exact : ℝ) :
    (fangWallNormalDeriv S grad n_hat_j - exact) ^ 2 =
      (S.card : ℝ)⁻¹ * (∑ v ∈ S, (nodalWallNormalDeriv (grad v) n_hat_j - exact) ^ 2) -
        (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ v ∈ S, ∑ w ∈ S,
          (nodalWallNormalDeriv (grad v) n_hat_j -
            nodalWallNormalDeriv (grad w) n_hat_j) ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  set e : ι → ℝ := fun v ↦ nodalWallNormalDeriv (grad v) n_hat_j - exact
  have havg : fangWallNormalDeriv S grad n_hat_j - exact = faceAvgGrad S e := by
    rw [fangWallNormalDeriv_eq_avg_nodalWallNormalDeriv, faceAvgGrad_def, smul_eq_mul]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  have hpyth := norm_faceAvgGrad_sq_eq hS e
  simp only [Real.norm_eq_abs, sq_abs] at hpyth
  rw [havg, hpyth]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only [e]
  ring

/-- Non-expansiveness of projected wall-normal derivative squared error under face averaging:
for any `S.Nonempty` and any exact target derivative `exact : ℝ`, the squared error of
`fangWallNormalDeriv` never exceeds the average nodal wall-normal squared error. -/
theorem fangWallNormalDeriv_sub_sq_le {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (grad : ι → E) (n_hat_j : E) (exact : ℝ) :
    (fangWallNormalDeriv S grad n_hat_j - exact) ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ v ∈ S, (nodalWallNormalDeriv (grad v) n_hat_j - exact) ^ 2 := by
  rw [fangWallNormalDeriv_sub_sq_eq hS]
  have hnonneg : 0 ≤ (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ v ∈ S, ∑ w ∈ S,
      (nodalWallNormalDeriv (grad v) n_hat_j - nodalWallNormalDeriv (grad w) n_hat_j) ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Non-expansiveness of projected wall-normal derivative squared error under cell averaging:
for any target derivative `exact : ℝ`, `(cangWallNormalDeriv grad n_hat_j - exact)²` never exceeds
the arithmetic mean of the `d + 1` squared nodal wall-normal errors. -/
theorem cangWallNormalDeriv_sub_sq_le {d : ℕ} (grad : Fin (d + 1) → E) (n_hat_j : E) (exact : ℝ) :
    (cangWallNormalDeriv grad n_hat_j - exact) ^ 2 ≤
      (d + 1 : ℝ)⁻¹ * ∑ k : Fin (d + 1), (nodalWallNormalDeriv (grad k) n_hat_j - exact) ^ 2 := by
  simpa [cangWallNormalDeriv_eq_fangWallNormalDeriv, Nat.cast_add, Nat.cast_one] using
    fangWallNormalDeriv_sub_sq_le (Finset.univ_nonempty (α := Fin (d + 1))) grad n_hat_j exact

/-- Combined Cauchy–Schwarz and averaging bound: when `‖n_hat_j‖ = 1` and `S.Nonempty`, the squared
wall-normal derivative error relative to `nodalWallNormalDeriv g_exact n_hat_j` is bounded by the
average squared Euclidean gradient error `(S.card)⁻¹ ∑_{v ∈ S} ‖grad v - g_exact‖²`. -/
theorem fangWallNormalDeriv_sub_sq_le_avg_norm_sq {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (grad : ι → E) (g_exact : E) {n_hat_j : E} (hn : ‖n_hat_j‖ = 1) :
    (fangWallNormalDeriv S grad n_hat_j - nodalWallNormalDeriv g_exact n_hat_j) ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ v ∈ S, ‖grad v - g_exact‖ ^ 2 := by
  refine (fangWallNormalDeriv_sub_sq_le hS grad n_hat_j _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_nodalWallNormalDeriv_sub_le (grad v) g_exact hn) 2

/-- Strict $L^2$ noise reduction under `faceAvgGrad`: whenever two nodes in `S` have distinct
error/gradient vectors (`∃ u ∈ S, ∃ v ∈ S, err u ≠ err v`), averaging strictly reduces the squared
norm below the nodal mean squared norm. -/
theorem norm_faceAvgGrad_sq_lt_of_exists_ne {ι : Type*} {S : Finset ι} {err : ι → E}
    (hne : ∃ u ∈ S, ∃ v ∈ S, err u ≠ err v) :
    ‖faceAvgGrad S err‖ ^ 2 < (S.card : ℝ)⁻¹ * ∑ v ∈ S, ‖err v‖ ^ 2 := by
  rcases hne with ⟨u, hu, v, hv, huv⟩
  have hS : S.Nonempty := ⟨u, hu⟩
  have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [norm_faceAvgGrad_sq_eq hS]
  have hterm_pos : 0 < ‖err u - err v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  have dinner_le : ‖err u - err v‖ ^ 2 ≤ ∑ w ∈ S, ‖err u - err w‖ ^ 2 :=
    Finset.single_le_sum (f := fun w ↦ ‖err u - err w‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hv
  have douter_le : ∑ w ∈ S, ‖err u - err w‖ ^ 2 ≤ ∑ a ∈ S, ∑ w ∈ S, ‖err a - err w‖ ^ 2 :=
    Finset.single_le_sum (f := fun a ↦ ∑ w ∈ S, ‖err a - err w‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu
  have hsum_pos : 0 < ∑ a ∈ S, ∑ w ∈ S, ‖err a - err w‖ ^ 2 :=
    hterm_pos.trans_le (dinner_le.trans douter_le)
  have hprod_pos : 0 < (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ w ∈ S, ‖err a - err w‖ ^ 2 :=
    mul_pos (by positivity) hsum_pos
  linarith

/-- Strict $L^2$ noise reduction under `cellAvgGrad` whenever two simplex vertices have distinct
error/gradient vectors. -/
theorem norm_cellAvgGrad_sq_lt_of_exists_ne {d : ℕ} {err : Fin (d + 1) → E}
    (hne : ∃ u v : Fin (d + 1), err u ≠ err v) :
    ‖cellAvgGrad err‖ ^ 2 < (d + 1 : ℝ)⁻¹ * ∑ k : Fin (d + 1), ‖err k‖ ^ 2 := by
  rcases hne with ⟨u, v, huv⟩
  simpa [cellAvgGrad_def, Nat.cast_add, Nat.cast_one] using
    norm_faceAvgGrad_sq_lt_of_exists_ne (S := Finset.univ)
      ⟨u, Finset.mem_univ u, v, Finset.mem_univ v, huv⟩

/-- Sharpness characterization of variance contraction: on a nonempty stencil `S`, equality
`‖faceAvgGrad S err‖² = |S|⁻¹ ∑_{v ∈ S} ‖err v‖²` holds if and only if `err` is constant on `S`. -/
theorem norm_faceAvgGrad_sq_eq_avg_iff {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (err : ι → E) :
    ‖faceAvgGrad S err‖ ^ 2 = (S.card : ℝ)⁻¹ * (∑ v ∈ S, ‖err v‖ ^ 2) ↔
      ∀ u ∈ S, ∀ v ∈ S, err u = err v := by
  constructor
  · intro heq
    by_contra hnot
    push Not at hnot
    exact (norm_faceAvgGrad_sq_lt_of_exists_ne hnot).ne heq
  · intro hall
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
    obtain ⟨u₀, hu₀⟩ := hS
    have hconst : ∀ v ∈ S, err v = err u₀ := fun v hv ↦ hall v hv u₀ hu₀
    rw [faceAvgGrad_eq_of_forall_eq ⟨u₀, hu₀⟩ hconst,
      Finset.sum_congr rfl fun v hv ↦ by rw [hconst v hv],
      Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

/-- Strict squared-error reduction for `fangWallNormalDeriv` whenever the nodal wall-normal
derivatives vary across `S`. -/
theorem fangWallNormalDeriv_sub_sq_lt_of_exists_ne {ι : Type*} {S : Finset ι} {grad : ι → E}
    {n_hat_j : E}
    (hne : ∃ u ∈ S, ∃ v ∈ S,
      nodalWallNormalDeriv (grad u) n_hat_j ≠ nodalWallNormalDeriv (grad v) n_hat_j)
    (exact : ℝ) :
    (fangWallNormalDeriv S grad n_hat_j - exact) ^ 2 <
      (S.card : ℝ)⁻¹ * ∑ v ∈ S, (nodalWallNormalDeriv (grad v) n_hat_j - exact) ^ 2 := by
  rcases hne with ⟨u, hu, v, hv, huv⟩
  have hS : S.Nonempty := ⟨u, hu⟩
  have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [fangWallNormalDeriv_sub_sq_eq hS]
  set d : ι → ℝ := fun w ↦ nodalWallNormalDeriv (grad w) n_hat_j
  have hterm_pos : 0 < (d u - d v) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
  have hinner : (d u - d v) ^ 2 ≤ ∑ w ∈ S, (d u - d w) ^ 2 :=
    Finset.single_le_sum (f := fun w ↦ (d u - d w) ^ 2) (fun _ _ ↦ sq_nonneg _) hv
  have houter : ∑ w ∈ S, (d u - d w) ^ 2 ≤ ∑ a ∈ S, ∑ w ∈ S, (d a - d w) ^ 2 :=
    Finset.single_le_sum (f := fun a ↦ ∑ w ∈ S, (d a - d w) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hu
  have hprod_pos : 0 < (2 * (S.card : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ w ∈ S, (d a - d w) ^ 2 :=
    mul_pos (by positivity) (hterm_pos.trans_le (hinner.trans houter))
  linarith

/-- Exact high-frequency filtering of zero-mean nodal perturbations: if `S` is nonempty and
`∑_{v ∈ S} noise v = 0`, `faceAvgGrad` eliminates `noise` completely and recovers `g`. -/
theorem faceAvgGrad_add_zero_sum_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (g : E)
    {noise : ι → E} (hnoise : ∑ v ∈ S, noise v = 0) :
    faceAvgGrad S (fun v ↦ g + noise v) = g := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [faceAvgGrad_def, Finset.sum_add_distrib, hnoise, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Exact cancellation of zero-mean nodal oscillations in `fangWallNormalDeriv`. -/
theorem fangWallNormalDeriv_add_zero_sum_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (g n_hat_j : E) {noise : ι → E} (hnoise : ∑ v ∈ S, noise v = 0) :
    fangWallNormalDeriv S (fun v ↦ g + noise v) n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [fangWallNormalDeriv_def, faceAvgGrad_add_zero_sum_eq hS g hnoise, ← nodalWallNormalDeriv_def]

/-- Exact cancellation of alternating high-frequency `+δ / -δ` perturbations across a 2-node
boundary edge for `edgeFaceAvgGrad`. -/
theorem edgeFaceAvgGrad_alternating_cancel (g δ : E) :
    edgeFaceAvgGrad (g + δ) (g - δ) = g := by
  have hsum : (g + δ) + (g - δ) = (2 : ℝ) • g := by
    rw [two_smul]
    abel
  rw [edgeFaceAvgGrad_def, hsum, smul_smul]
  norm_num

/-- Exact cancellation of alternating high-frequency `+δ / -δ` nodal oscillations across a 2-node
boundary edge in `edgeFangWallNormalDeriv`. -/
theorem edgeFangWallNormalDeriv_alternating_cancel (g δ n_hat_j : E) :
    edgeFangWallNormalDeriv (g + δ) (g - δ) n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [edgeFangWallNormalDeriv_def, edgeFaceAvgGrad_alternating_cancel, ← nodalWallNormalDeriv_def]

/-- Exact cancellation of zero-sum nodal oscillations across all `d + 1` vertices of a simplex cell
in `cellAvgGrad` and `cangWallNormalDeriv`. -/
theorem cellAvgGrad_add_zero_sum_eq {d : ℕ} (g : E) {noise : Fin (d + 1) → E}
    (hnoise : ∑ k : Fin (d + 1), noise k = 0) :
    cellAvgGrad (fun k ↦ g + noise k) = g :=
  faceAvgGrad_add_zero_sum_eq Finset.univ_nonempty g hnoise

theorem cangWallNormalDeriv_add_zero_sum_eq {d : ℕ} (g n_hat_j : E) {noise : Fin (d + 1) → E}
    (hnoise : ∑ k : Fin (d + 1), noise k = 0) :
    cangWallNormalDeriv (fun k ↦ g + noise k) n_hat_j = nodalWallNormalDeriv g n_hat_j := by
  rw [cangWallNormalDeriv_def, cellAvgGrad_add_zero_sum_eq g hnoise, ← nodalWallNormalDeriv_def]

/-- Pythagorean norm identity for `faceAvgGrad` of pairwise-orthogonal nodal fluctuations on `S`:
if `⟪noise u, noise v⟫ = 0` for distinct `u, v ∈ S`, then
`‖faceAvgGrad S noise‖² = |S|⁻² ∑_{v ∈ S} ‖noise v‖²`. -/
theorem norm_faceAvgGrad_sq_of_pairwise_orthog {ι : Type*} (S : Finset ι) {noise : ι → E}
    (horth : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪noise u, noise v⟫ = 0) :
    ‖faceAvgGrad S noise‖ ^ 2 = ((S.card : ℝ) ^ 2)⁻¹ * ∑ v ∈ S, ‖noise v‖ ^ 2 := by
  classical
  have hcard_nonneg : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
  rw [faceAvgGrad_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hcard_nonneg, mul_pow,
    inv_pow]
  congr 1
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [inner_sum, ← Finset.add_sum_erase _ _ hu, real_inner_self_eq_norm_sq]
  have hzero : ∑ v ∈ S.erase u, ⟪noise u, noise v⟫ = 0 :=
    Finset.sum_eq_zero fun v hv ↦ horth u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm
  rw [hzero, add_zero]

/-- Equal-amplitude `1 / |S|` variance scaling: if `S` is nonempty and `noise` consists of
pairwise-orthogonal nodal fluctuations of common amplitude `σ` (`‖noise v‖ = σ`), then
`‖faceAvgGrad S noise‖² = (1 / |S|) * σ²`. -/
theorem norm_faceAvgGrad_sq_of_orthog_eq_norm {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {noise : ι → E} (horth : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ⟪noise u, noise v⟫ = 0) {σ : ℝ}
    (hnorm : ∀ v ∈ S, ‖noise v‖ = σ) :
    ‖faceAvgGrad S noise‖ ^ 2 = (1 / (S.card : ℝ)) * σ ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [norm_faceAvgGrad_sq_of_pairwise_orthog S horth,
    Finset.sum_congr rfl fun v hv ↦ by rw [hnorm v hv], Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

/-- Strict hierarchy of nodal-averaging variance factors in spatial dimension `d ≥ 1`:
averaging over `d + 1` cell nodes scales variance by `1 / (d + 1)`, strictly smaller than the
`1 / d` factor of averaging over `d` boundary-facet nodes, which is at most the factor `1` of a
single boundary node (and strictly smaller than `1` for `d ≥ 2`). -/
theorem cell_lt_face_le_nodal_variance_factor {d : ℕ} [NeZero d] :
    0 < (1 : ℝ) / (d + 1) ∧ (1 : ℝ) / (d + 1) < (1 : ℝ) / d ∧ (1 : ℝ) / d ≤ 1 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  refine ⟨by positivity, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hd_pos (by linarith)
  · exact div_le_one_of_le₀ hd_ge hd_pos.le

theorem face_lt_nodal_variance_factor {d : ℕ} (hd : 2 ≤ d) :
    (1 : ℝ) / d < 1 := by
  have hd_gt : (1 : ℝ) < d := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact (div_lt_one (by linarith)).mpr hd_gt

/-- Face-to-cell variance comparison on a `d`-simplex (`d ≥ 1`): for pairwise-orthogonal nodal
perturbations of equal nonzero amplitude `σ` across the `d + 1` simplex vertices, the squared
error norm of `cellAvgGrad` (`σ² / (d + 1)`) is strictly smaller than that of the boundary-facet
average `faceAvgGrad ({i}ᶜ)` (`σ² / d`), which is at most the single-node squared norm `σ²`. -/
theorem norm_cellAvgGrad_sq_lt_norm_faceAvgGrad_sq {d : ℕ} [NeZero d] (i : Fin (d + 1))
    {noise : Fin (d + 1) → E}
    (horth : ∀ u v : Fin (d + 1), u ≠ v → ⟪noise u, noise v⟫ = 0)
    {σ : ℝ} (hσ : σ ≠ 0) (hnorm : ∀ k : Fin (d + 1), ‖noise k‖ = σ) :
    ‖cellAvgGrad noise‖ ^ 2 < ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) noise‖ ^ 2 ∧
      ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) noise‖ ^ 2 ≤ σ ^ 2 := by
  have hcell : ‖cellAvgGrad noise‖ ^ 2 = (1 / (d + 1 : ℝ)) * σ ^ 2 := by
    rw [cellAvgGrad_def,
      norm_faceAvgGrad_sq_of_orthog_eq_norm Finset.univ_nonempty (fun u _ v _ ↦ horth u v)
        (fun k _ ↦ hnorm k),
      Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hface : ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) noise‖ ^ 2 = (1 / (d : ℝ)) * σ ^ 2 := by
    rw [norm_faceAvgGrad_sq_of_orthog_eq_norm (nonempty_compl_singleton_fin i)
      (fun u _ v _ ↦ horth u v) (fun k _ ↦ hnorm k), card_compl_singleton_fin]
  have hfac := cell_lt_face_le_nodal_variance_factor (d := d)
  have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [hcell, hface]
  exact ⟨mul_lt_mul_of_pos_right hfac.2.1 hσ_pos,
    (mul_le_mul_of_nonneg_right hfac.2.2 hσ_pos.le).trans_eq (one_mul _)⟩

/-- Orthogonal face-vs-interior variance reduction on a `d`-simplex (`d ≥ 1`): whenever the
interior vertex fluctuation `err i` is orthogonal to `faceAvgGrad ({i}ᶜ) err` and has norm at most
`‖faceAvgGrad ({i}ᶜ) err‖` (with `faceAvgGrad ({i}ᶜ) err ≠ 0`), `cellAvgGrad err` has strictly
smaller norm than `faceAvgGrad ({i}ᶜ) err`. -/
theorem norm_cellAvgGrad_sq_lt_of_orthog_interior {d : ℕ} [NeZero d] (i : Fin (d + 1))
    {err : Fin (d + 1) → E}
    (horth : ⟪faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) err, err i⟫ = 0)
    (hbnd : ‖err i‖ ≤ ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) err‖)
    (hne : faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) err ≠ 0) :
    ‖cellAvgGrad err‖ ^ 2 < ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) err‖ ^ 2 := by
  set f := faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) err
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hpyth : ‖cellAvgGrad err‖ ^ 2 =
      ((d : ℝ) / (d + 1)) ^ 2 * ‖f‖ ^ 2 + ((1 : ℝ) / (d + 1)) ^ 2 * ‖err i‖ ^ 2 := by
    rw [cellAvgGrad_eq_convex_faceAvgGrad_add_interior i err, norm_add_sq_real,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth, mul_zero, mul_zero, mul_zero,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hle_sq : ‖err i‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbnd 2
  have hcoef_lt : ((d : ℝ) / (d + 1)) ^ 2 + ((1 : ℝ) / (d + 1)) ^ 2 < 1 := by
    rw [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    nlinarith
  calc
    ‖cellAvgGrad err‖ ^ 2
        ≤ ((d : ℝ) / (d + 1)) ^ 2 * ‖f‖ ^ 2 + ((1 : ℝ) / (d + 1)) ^ 2 * ‖f‖ ^ 2 := by
          rw [hpyth]
          gcongr
    _ = (((d : ℝ) / (d + 1)) ^ 2 + ((1 : ℝ) / (d + 1)) ^ 2) * ‖f‖ ^ 2 := by ring
    _ < 1 * ‖f‖ ^ 2 := mul_lt_mul_of_pos_right hcoef_lt hf_pos
    _ = ‖f‖ ^ 2 := one_mul _

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin (d + 1))`: the orthogonal basis perturbations
`k ↦ EuclideanSpace.single k σ` (`σ > 0`) inhabit the hypotheses of
`norm_cellAvgGrad_sq_lt_norm_faceAvgGrad_sq` for every dimension `d ≥ 1`. -/
theorem euclideanSpace_single_variance_hierarchy {d : ℕ} [NeZero d] (i : Fin (d + 1))
    {σ : ℝ} (hσ : 0 < σ) :
    let noise : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun k ↦ EuclideanSpace.single k σ
    ‖cellAvgGrad noise‖ ^ 2 < ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) noise‖ ^ 2 ∧
      ‖faceAvgGrad ({i}ᶜ : Finset (Fin (d + 1))) noise‖ ^ 2 ≤ σ ^ 2 := by
  intro noise
  refine norm_cellAvgGrad_sq_lt_norm_faceAvgGrad_sq i (fun u v huv ↦ ?_) hσ.ne' (fun k ↦ ?_)
  · simp [noise, EuclideanSpace.inner_single_right, huv.symm]
  · simp [noise, abs_of_pos hσ]

end HighFrequencyFiltering

end Papers.arxiv_2101_11475
