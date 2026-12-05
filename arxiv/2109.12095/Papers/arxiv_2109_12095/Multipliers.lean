module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl C. Cowen, Christopher Felder,
   "Convexity of the Berezin range", arXiv:2109.12095, https://arxiv.org/abs/2109.12095, DOI:
   https://doi.org/10.1016/j.laa.2022.04.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.Multiplier
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2109_12095.Composition

import PaperLib.Analysis.Matrix.NumericalRange
import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Szegő Kernels, Matrix Berezin Ranges, Multiplication Operators, and Berezin Radius Bounds

This module formalizes Sections 1, 2.1, 3.1, 3.2, and 5 of Carl C. Cowen and Christopher Felder,
*Convexity of the Berezin Range* (`arXiv:2109.12095`,
`Berezin_Range_Cowen_Felder.tex`, lines 109–280 and 539–550),
together with unified `RKHS.berezinSet` bridges for the Section 4 composition operators
formalized in `Papers.arxiv_2109_12095.Composition`, proved under standard Lean axioms.

## Main declarations

- **Hardy space Szegő kernel, elliptical range, and normalized-kernel obstruction
  (`Papers.arxiv_2109_12095`, Sections 1 & 2.1)**: `szego_scalarKer_apply`,
  `norm_sq_szego_scalarKer`, `rkhsBerezinRange_subset_numericalRange_hardySpace`,
  `exists_charpoly_eq_mul_fin_two`, `trace_conjTranspose_mul_self_sub_norm_sq_nonneg`,
  `numericalRange_complexMatrix_fin_two_eq_ellipticalDisk`, `hardyBasis_repr_normKerFun`,
  `smul_normKerFun_add_smul_ne_zero`, `normalize_smul_normKerFun_add_smul_notMem_range`,
  `normKerFun_zero_add_half_ne_zero`, `normalize_normKerFun_zero_add_half_notMem_range`,
  `normalize_normKerFun_add_self_mem_range`, `normalize_normKerFun_add_zero_smul_mem_range`.
- **Berezin radius vs. numerical radius (`Papers.arxiv_2109_12095`, Section 5)**:
  `shiftMatrixFinTwo`, `shiftMatrixFinTwo_def`, `shiftMatrixFinTwo_apply`,
  `numericalRange_shiftMatrixFinTwo`, `berezinRange_shiftMatrixFinTwo`,
  `berezinRadius_shiftMatrixFinTwo`, `numericalRadius_shiftMatrixFinTwo`,
  `berezinRadius_lt_numericalRadius_shiftFinTwo`.
- **Berezin range of complex matrices (`Papers.arxiv_2109_12095`, Section 3.1)**:
  `euclidean_kernel_eq_inner`, `euclidean_scalarKer_eq_normKerFun`, `berezinRange_complexMatrix`,
  `convex_berezinRange_complexMatrix_iff`, `complexMatrix_trace_eq_sum_berezinTransform`,
  `finite_berezinRange_complexMatrix`, `complexMatrix_trace_eq_sum_berezinRange`,
  `one_finTwo_trace_ne_sum_berezinRange`, `constDiagFinTwoMatrix`, `constDiagFinTwoMatrix_def`,
  `constDiagFinTwoMatrix_apply`, `constDiagFinTwoMatrix_ne_one`,
  `berezinRange_constDiagFinTwoMatrix`, `convex_berezinRange_constDiagFinTwoMatrix`,
  `diagDistinctFinTwoMatrix`, `diagDistinctFinTwoMatrix_def`, `diagDistinctFinTwoMatrix_apply`,
  `berezinRange_diagDistinctFinTwoMatrix`, `not_convex_berezinRange_diagDistinctFinTwoMatrix`,
  `diagDistinctFinTwoMatrix_trace_eq_sum_berezinRange`.
- **Multiplication operators and `H²(𝔻)` witnesses (`Papers.arxiv_2109_12095`, Section 3.2)**:
  `berezinTransform_complexMulOp`, `berezinRange_complexMulOp`,
  `convex_berezinRange_complexMulOp_iff`, `hardyCoordMultiplier`, `hardyCoordMultiplier_def`,
  `diskFunction_hardyCoordMultiplier`, `coe_hardyCoordMultiplier`,
  `hardyCoordMultiplier_mem_multipliers`, `berezinRange_mulOp_hardyCoordMultiplier`,
  `convex_berezinRange_mulOp_hardyCoordMultiplier`, `hardyQuadraticMultiplier`,
  `hardyQuadraticMultiplier_def`, `diskFunction_hardyQuadraticMultiplier`,
  `coe_hardyQuadraticMultiplier`, `hardyQuadraticMultiplier_mem_multipliers`,
  `not_convex_berezinRange_mulOp_hardyQuadraticMultiplier`.
- **Unified `RKHS` bridges (`Papers.arxiv_2109_12095`, Section 4)**:
  `convex_rkhsBerezinRange_ellipticCompositionOp_iff`,
  `re_rkhsBerezinTransform_blaschkeCompositionOp`,
  `im_rkhsBerezinTransform_blaschkeCompositionOp`,
  `conj_mem_rkhsBerezinRange_blaschkeCompositionOp`,
  `conj_image_rkhsBerezinRange_blaschkeCompositionOp`,
  `ofReal_re_rkhsBerezinTransform_mem_blaschke`,
  `convex_rkhsBerezinRange_blaschkeCompositionOp_iff`.

## Source correspondence

In `Berezin_Range_Cowen_Felder.tex` (`arXiv:2109.12095`):
- Section 1 (``, lines 109–166):
  - Szegő kernel $k_w(z) = (1 - \overline{w}z)^{-1}$ and squared norm
    $\|k_w\|_{H^2}^2 = (1 - |w|^2)^{-1}$ (lines 128–140): `szego_scalarKer_apply`,
    `norm_sq_szego_scalarKer`.
  - Berezin transform, Berezin range, and Berezin radius (`Definition`, lines 149–165):
    `RKHS.berezinSymbol`, `RKHS.berezinSet`, `RKHS.berezinNumber`
    (from `PaperLib.Analysis.ReproducingKernel.Berezin`).
- Section 2.1 (lines 196–224):
  - Inclusion $B(T) \subseteq W(T)$ (lines 198–201) and Toeplitz–Hausdorff convexity of $W(T)$
    (line 202): `RKHS.berezinSet_subset_numericalRange`,
    `rkhsBerezinRange_subset_numericalRange_hardySpace`,
    `ContinuousLinearMap.convex_numericalRange`.
  - Elliptical Range Theorem for $2 \times 2$ complex matrices (lines 216–217):
    `exists_charpoly_eq_mul_fin_two`, `trace_conjTranspose_mul_self_sub_norm_sq_nonneg`,
    `numericalRange_complexMatrix_fin_two_eq_ellipticalDisk`, and nilpotent shift corollary
    `numericalRange_shiftMatrixFinTwo`.
  - Normalized reproducing kernel superposition obstruction and hypothesis-sharpness witnesses
    (lines 218–222): `hardyBasis_repr_normKerFun`, `smul_normKerFun_add_smul_ne_zero`,
    `normalize_smul_normKerFun_add_smul_notMem_range`, `normKerFun_zero_add_half_ne_zero`,
    `normalize_normKerFun_zero_add_half_notMem_range`, `normalize_normKerFun_add_self_mem_range`,
    `normalize_normKerFun_add_zero_smul_mem_range`.
- Section 3.1 (lines 231–248):
  - Standard $\mathbb{C}^n$ RKHS kernel $k(i, j) = \langle e_j, e_i \rangle$, $k_j = \hat{k}_j$,
    and $B(A) = \{a_{jj}\}$ (lines 232–240): `euclidean_kernel_eq_inner`,
    `euclidean_scalarKer_eq_normKerFun`, `berezinRange_complexMatrix`.
  - Proposition 3.1 (lines 241–243): `convex_berezinRange_complexMatrix_iff`, together with
    concrete $2 \times 2$ witnesses `constDiagFinTwoMatrix_ne_one`,
    `convex_berezinRange_constDiagFinTwoMatrix`, and
    `not_convex_berezinRange_diagDistinctFinTwoMatrix`.
  - Trace recovery and diagonal-injectivity counterexample (line 244):
    `complexMatrix_trace_eq_sum_berezinTransform`, `finite_berezinRange_complexMatrix`,
    `complexMatrix_trace_eq_sum_berezinRange`,
    `diagDistinctFinTwoMatrix_trace_eq_sum_berezinRange`, and
    `one_finTwo_trace_ne_sum_berezinRange`.
- Section 3.2 (``, lines 253–277):
  - Multiplier space $\mathrm{Mult}(\mathcal{H})$ and multiplication operator $M_g$
    (lines 254–258): `RKHS.multipliers`, `RKHS.mulOp`.
  - Proposition 3.2 (``, lines 259–272): `berezinTransform_complexMulOp`,
    `berezinRange_complexMulOp`, `convex_berezinRange_complexMulOp_iff`, instantiated on
    $H^2(\mathbb{D})$ via `hardyCoordMultiplier` (`diskFunction_hardyCoordMultiplier`,
    `coe_hardyCoordMultiplier`) and `hardyQuadraticMultiplier`
    (`diskFunction_hardyQuadraticMultiplier`, `coe_hardyQuadraticMultiplier`).
- Section 4 (``, lines 285–468):
  - Unified `RKHS` forms of Theorem 4.1 (``), Lemma 4.2
    (``), Proposition 4.3 (``), Corollary 4.4, and
    Theorem 4.5 (``): `convex_rkhsBerezinRange_ellipticCompositionOp_iff`,
    `re_rkhsBerezinTransform_blaschkeCompositionOp`,
    `im_rkhsBerezinTransform_blaschkeCompositionOp`,
    `conj_mem_rkhsBerezinRange_blaschkeCompositionOp`,
    `conj_image_rkhsBerezinRange_blaschkeCompositionOp`,
    `ofReal_re_rkhsBerezinTransform_mem_blaschke`,
    `convex_rkhsBerezinRange_blaschkeCompositionOp_iff`.
- Section 5 (``, lines 539–545):
  - Inequality $b(T) \le w(T)$ (line 544): `RKHS.berezinNumber_le_numericalRadius`.
  - Strict separation $b(T) < w(T)$ in general (Karaev [MR3079840, Example 2], line 544):
    `shiftMatrixFinTwo`, `numericalRange_shiftMatrixFinTwo`, `berezinRadius_shiftMatrixFinTwo`,
    `numericalRadius_shiftMatrixFinTwo`, `berezinRadius_lt_numericalRadius_shiftFinTwo`.

## Formalization notes

1. **Section 3.1 (line 244)**: summing over the set $B(A) = \{a_{jj} : j = 1, \dots, n\}$ recovers
   $\mathrm{tr}(A)$ when the diagonal entries are pairwise distinct (`Function.Injective A.diag`,
   formalized in `complexMatrix_trace_eq_sum_berezinRange`); when diagonal entries repeat, distinct
   indices collapse in $B(A)$, as illustrated at $A = I_2$ in `one_finTwo_trace_ne_sum_berezinRange`
   ($\mathrm{tr}(I_2) = 2 \neq 1$). Summing the Berezin transform over the index set
   (`complexMatrix_trace_eq_sum_berezinTransform`) holds unconditionally.
2. **Proof notes**: in Section 2.1 (lines 218–222),
   `normalize_smul_normKerFun_add_smul_notMem_range` makes explicit the tacit nondegeneracy
   assumptions $w_1 \neq w_2$ and $c_1, c_2 \neq 0$; in the proof of Proposition 3.2
   (lines 263–270), any point with $k_x = 0$ satisfies $g(x) = \langle k_x, g \rangle = 0 =
   \tilde{M}_g(x)$ for $g \in \mathrm{Mult}(\mathcal{H}) \subseteq \mathcal{H}$, so
   `convex_berezinRange_complexMulOp_iff` holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12095

open Complex Metric Set
open scoped InnerProductSpace Matrix RKHS TauCeti.HardySpace

/-! ### Part 1: Szegő Kernel, Normalized-Kernel Obstruction, and Berezin Radius Separation -/

section HardyKernelAndObstruction

/-- Evaluation of the canonical `RKHS` scalar reproducing kernel of `TauCeti.HardySpace` (`H²(𝔻)`)
at `w, z ∈ Metric.ball (0 : ℂ) 1` gives the Szegő kernel `(1 - conj w * z)⁻¹`. -/
theorem szego_scalarKer_apply (w z : Metric.ball (0 : ℂ) 1) :
    (RKHS.scalarKer TauCeti.HardySpace w : Metric.ball (0 : ℂ) 1 → ℂ) z =
      (1 - starRingEnd ℂ (w : ℂ) * (z : ℂ))⁻¹ := by
  rw [TauCeti.HardySpace.coe_rkhs_apply, TauCeti.HardySpace.scalarKer_eq_reproducingKernel,
    TauCeti.HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp z.2)]

/-- The squared norm of the Szegő reproducing kernel `RKHS.scalarKer TauCeti.HardySpace w` at
`w ∈ Metric.ball (0 : ℂ) 1` equals `(1 - ‖(w : ℂ)‖ ^ 2)⁻¹`. -/
theorem norm_sq_szego_scalarKer (w : Metric.ball (0 : ℂ) 1) :
    ‖RKHS.scalarKer TauCeti.HardySpace w‖ ^ 2 = (1 - ‖(w : ℂ)‖ ^ 2)⁻¹ := by
  rw [TauCeti.HardySpace.scalarKer_eq_reproducingKernel,
    TauCeti.HardySpace.norm_reproducingKernel_sq]

/-- For every bounded linear operator `T` on `TauCeti.HardySpace`, its general `RKHS` Berezin
range is contained in its numerical range `T.numericalRange`. -/
theorem rkhsBerezinRange_subset_numericalRange_hardySpace
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    RKHS.berezinSet T ⊆ T.numericalRange :=
  RKHS.berezinSet_subset_numericalRange T

/-- The `n`-th `TauCeti.hardyBasis` coordinate of the normalized Szegő kernel `RKHS.normKerFun`
at `α ∈ Metric.ball (0 : ℂ) 1` is `√(1 - ‖(α : ℂ)‖ ^ 2) * (conj α) ^ n`. -/
theorem hardyBasis_repr_normKerFun (α : Metric.ball (0 : ℂ) 1) (n : ℕ) :
    TauCeti.hardyBasis.repr (RKHS.normKerFun TauCeti.HardySpace α) n =
      (√(1 - ‖(α : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (α : ℂ)) ^ n := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]

private lemma hankelQuad_smul_normKerFun_add_ne_zero {w₁ w₂ : Metric.ball (0 : ℂ) 1}
    (hw : w₁ ≠ w₂) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    let u : TauCeti.HardySpace :=
      c₁ • RKHS.normKerFun TauCeti.HardySpace w₁ +
        c₂ • RKHS.normKerFun TauCeti.HardySpace w₂
    TauCeti.hardyBasis.repr u 0 * TauCeti.hardyBasis.repr u 2 -
      (TauCeti.hardyBasis.repr u 1) ^ 2 ≠ 0 := by
  intro u
  have hw₁_pos : 0 < √(1 - ‖(w₁ : ℂ)‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp w₁.2, norm_nonneg (w₁ : ℂ)])
  have hw₂_pos : 0 < √(1 - ‖(w₂ : ℂ)‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [mem_ball_zero_iff.mp w₂.2, norm_nonneg (w₂ : ℂ)])
  have hconj_ne : starRingEnd ℂ (w₁ : ℂ) - starRingEnd ℂ (w₂ : ℂ) ≠ 0 := fun h ↦
    hw <| Subtype.ext <| by
      simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) (sub_eq_zero.mp h)
  have hrepr (n : ℕ) : TauCeti.hardyBasis.repr u n =
      c₁ * (√(1 - ‖(w₁ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₁ : ℂ)) ^ n +
        c₂ * (√(1 - ‖(w₂ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₂ : ℂ)) ^ n := by
    simp only [u, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hardyBasis_repr_normKerFun]; ring
  rw [hrepr 0, hrepr 1, hrepr 2, show
    (c₁ * (√(1 - ‖(w₁ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₁ : ℂ)) ^ 0 +
      c₂ * (√(1 - ‖(w₂ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₂ : ℂ)) ^ 0) *
    (c₁ * (√(1 - ‖(w₁ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₁ : ℂ)) ^ 2 +
      c₂ * (√(1 - ‖(w₂ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₂ : ℂ)) ^ 2) -
    (c₁ * (√(1 - ‖(w₁ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₁ : ℂ)) ^ 1 +
      c₂ * (√(1 - ‖(w₂ : ℂ)‖ ^ 2) : ℂ) * (starRingEnd ℂ (w₂ : ℂ)) ^ 1) ^ 2 =
    (c₁ * (√(1 - ‖(w₁ : ℂ)‖ ^ 2) : ℂ)) * (c₂ * (√(1 - ‖(w₂ : ℂ)‖ ^ 2) : ℂ)) *
      (starRingEnd ℂ (w₁ : ℂ) - starRingEnd ℂ (w₂ : ℂ)) ^ 2 by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ (Complex.ofReal_ne_zero.mpr hw₁_pos.ne'))
    (mul_ne_zero hc₂ (Complex.ofReal_ne_zero.mpr hw₂_pos.ne'))) (pow_ne_zero 2 hconj_ne)

/-- A nontrivial linear combination `c₁ • k̂_{w₁} + c₂ • k̂_{w₂}` of normalized Szegő kernels at
distinct points `w₁ ≠ w₂` of `Metric.ball (0 : ℂ) 1` with `c₁ ≠ 0` and `c₂ ≠ 0` is nonzero. -/
theorem smul_normKerFun_add_smul_ne_zero {w₁ w₂ : Metric.ball (0 : ℂ) 1} (hw : w₁ ≠ w₂)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    c₁ • RKHS.normKerFun TauCeti.HardySpace w₁ +
      c₂ • RKHS.normKerFun TauCeti.HardySpace w₂ ≠ 0 := by
  intro hu0
  have hne := hankelQuad_smul_normKerFun_add_ne_zero hw hc₁ hc₂
  dsimp only at hne; rw [hu0] at hne; simp at hne

/-- The normalization of a nontrivial linear combination `c₁ • k̂_{w₁} + c₂ • k̂_{w₂}` at distinct
points `w₁ ≠ w₂` of `Metric.ball (0 : ℂ) 1` (`c₁, c₂ ≠ 0`) does not lie in the range of
`RKHS.normKerFun TauCeti.HardySpace`. -/
theorem normalize_smul_normKerFun_add_smul_notMem_range {w₁ w₂ : Metric.ball (0 : ℂ) 1}
    (hw : w₁ ≠ w₂) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    NormedSpace.normalize
        (c₁ • RKHS.normKerFun TauCeti.HardySpace w₁ +
          c₂ • RKHS.normKerFun TauCeti.HardySpace w₂) ∉
      Set.range (RKHS.normKerFun TauCeti.HardySpace) := by
  let R := TauCeti.hardyBasis.repr
  let u : TauCeti.HardySpace :=
    c₁ • RKHS.normKerFun TauCeti.HardySpace w₁ + c₂ • RKHS.normKerFun TauCeti.HardySpace w₂
  have hu_ne : u ≠ 0 := smul_normKerFun_add_smul_ne_zero hw hc₁ hc₂
  have hinv_ne : ((‖u‖ : ℂ)⁻¹) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)))
  have hquad_u_ne : R u 0 * R u 2 - (R u 1) ^ 2 ≠ 0 :=
    hankelQuad_smul_normKerFun_add_ne_zero hw hc₁ hc₂
  rintro ⟨α, hα⟩
  have hnorm_eq : NormedSpace.normalize u = ((‖u‖ : ℂ)⁻¹) • u := by
    rw [NormedSpace.normalize, ← Complex.ofReal_inv]; exact (Complex.coe_smul (‖u‖⁻¹ : ℝ) u).symm
  have hrepr_norm (n : ℕ) : R (NormedSpace.normalize u) n = (‖u‖ : ℂ)⁻¹ * R u n := by
    rw [hnorm_eq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hquad_norm : R (NormedSpace.normalize u) 0 * R (NormedSpace.normalize u) 2 -
      (R (NormedSpace.normalize u) 1) ^ 2 = ((‖u‖ : ℂ)⁻¹) ^ 2 * (R u 0 * R u 2 - (R u 1) ^ 2) := by
    rw [hrepr_norm 0, hrepr_norm 1, hrepr_norm 2]; ring
  have hquad_α : R (RKHS.normKerFun TauCeti.HardySpace α) 0 *
      R (RKHS.normKerFun TauCeti.HardySpace α) 2 -
      (R (RKHS.normKerFun TauCeti.HardySpace α) 1) ^ 2 = 0 := by
    simp only [R, hardyBasis_repr_normKerFun]; ring
  have hzero : ((‖u‖ : ℂ)⁻¹) ^ 2 * (R u 0 * R u 2 - (R u 1) ^ 2) = 0 := by
    change ((‖u‖ : ℂ)⁻¹) ^ 2 *
      (TauCeti.hardyBasis.repr u 0 * TauCeti.hardyBasis.repr u 2 -
        (TauCeti.hardyBasis.repr u 1) ^ 2) = 0
    rw [← hquad_norm]
    change TauCeti.hardyBasis.repr (NormedSpace.normalize u) 0 *
      TauCeti.hardyBasis.repr (NormedSpace.normalize u) 2 -
      (TauCeti.hardyBasis.repr (NormedSpace.normalize u) 1) ^ 2 = 0
    rw [← hα]; exact hquad_α
  exact (mul_ne_zero hinv_ne hquad_u_ne) hzero

/-- Concrete witness on `TauCeti.HardySpace`: the sum `k̂_0 + k̂_{1/2}` of normalized Szegő
kernels is nonzero. -/
theorem normKerFun_zero_add_half_ne_zero :
    let w₁ : Metric.ball (0 : ℂ) 1 := ⟨(0 : ℂ), by simp⟩
    let w₂ : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by norm_num⟩
    RKHS.normKerFun TauCeti.HardySpace w₁ + RKHS.normKerFun TauCeti.HardySpace w₂ ≠ 0 := by
  intro w₁ w₂
  have hw : w₁ ≠ w₂ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [w₁, w₂] at hv
  simpa using smul_normKerFun_add_smul_ne_zero hw (one_ne_zero (α := ℂ)) one_ne_zero

/-- Concrete obstruction witness explaining why the Toeplitz–Hausdorff unit-superposition proof
fails for Berezin ranges: `NormedSpace.normalize (k̂_0 + k̂_{1/2})` is not a normalized Szegő
reproducing kernel. -/
theorem normalize_normKerFun_zero_add_half_notMem_range :
    let w₁ : Metric.ball (0 : ℂ) 1 := ⟨(0 : ℂ), by simp⟩
    let w₂ : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by norm_num⟩
    NormedSpace.normalize
        (RKHS.normKerFun TauCeti.HardySpace w₁ + RKHS.normKerFun TauCeti.HardySpace w₂) ∉
      Set.range (RKHS.normKerFun TauCeti.HardySpace) := by
  intro w₁ w₂
  have hw : w₁ ≠ w₂ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [w₁, w₂] at hv
  simpa using normalize_smul_normKerFun_add_smul_notMem_range hw (one_ne_zero (α := ℂ)) one_ne_zero

/-- Sharpness of the distinct-points hypothesis `w₁ ≠ w₂` in
`normalize_smul_normKerFun_add_smul_notMem_range`: at `w₀ = 0 ∈ Metric.ball (0 : ℂ) 1` with
nonzero coefficients `c₁ = c₂ = 1`, `NormedSpace.normalize (1 • k̂_{w₀} + 1 • k̂_{w₀})` equals
`k̂_{w₀}` and belongs to `Set.range (RKHS.normKerFun TauCeti.HardySpace)`. -/
theorem normalize_normKerFun_add_self_mem_range :
    let w₀ : Metric.ball (0 : ℂ) 1 := ⟨(0 : ℂ), by simp⟩
    NormedSpace.normalize
        ((1 : ℂ) • RKHS.normKerFun TauCeti.HardySpace w₀ +
          (1 : ℂ) • RKHS.normKerFun TauCeti.HardySpace w₀) ∈
      Set.range (RKHS.normKerFun TauCeti.HardySpace) := by
  intro w₀
  have hk₀ : ‖RKHS.normKerFun TauCeti.HardySpace w₀‖ = 1 := by
    rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
      TauCeti.HardySpace.norm_normalize_reproducingKernel]
  rw [one_smul, ← two_smul ℝ (RKHS.normKerFun TauCeti.HardySpace w₀), NormedSpace.normalize,
    norm_smul, Real.norm_of_nonneg zero_le_two, hk₀, mul_one, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]
  exact ⟨w₀, rfl⟩

/-- Sharpness of the nonzero-coefficient hypotheses in
`normalize_smul_normKerFun_add_smul_notMem_range`: at the distinct points `w₁ = 0` and `w₂ = 1 / 2`
of `Metric.ball (0 : ℂ) 1` with `c₁ = 1 ≠ 0` and `c₂ = 0`,
`NormedSpace.normalize (1 • k̂_{w₁} + 0 • k̂_{w₂})` belongs to
`Set.range (RKHS.normKerFun TauCeti.HardySpace)` (and symmetrically for `c₁ = 0, c₂ = 1` by
`add_comm`). -/
theorem normalize_normKerFun_add_zero_smul_mem_range :
    let w₁ : Metric.ball (0 : ℂ) 1 := ⟨(0 : ℂ), by simp⟩
    let w₂ : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by norm_num⟩
    NormedSpace.normalize
        ((1 : ℂ) • RKHS.normKerFun TauCeti.HardySpace w₁ +
          (0 : ℂ) • RKHS.normKerFun TauCeti.HardySpace w₂) ∈
      Set.range (RKHS.normKerFun TauCeti.HardySpace) := by
  intro w₁ w₂
  have hk₁ : ‖RKHS.normKerFun TauCeti.HardySpace w₁‖ = 1 := by
    rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
      TauCeti.HardySpace.norm_normalize_reproducingKernel]
  rw [one_smul, zero_smul, add_zero, NormedSpace.normalize, hk₁, inv_one, one_smul]
  exact ⟨w₁, rfl⟩

end HardyKernelAndObstruction

section EllipticalRange

private lemma toEuclideanCLM_numericalRange_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A).numericalRange = A.numericalRange := by
  have happ (x : EuclideanSpace ℂ n) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A) x = A.toEuclideanLin x := by
    rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  ext z
  simp only [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff, happ]

/-- The characteristic polynomial of any `2 × 2` complex matrix factors as a product of two monic
linear factors `(X - C μ₁) * (X - C μ₂)`. -/
theorem exists_charpoly_eq_mul_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ μ₁ μ₂ : ℂ,
      A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  refine ⟨(star U * A * U) 0 0, (star U * A * U) 1 1, ?_⟩
  rw [Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT, Fin.prod_univ_two]

private lemma eq_or_swap_of_X_sub_C_mul_eq {ν₁ ν₂ μ₁ μ₂ : ℂ}
    (h : (Polynomial.X - Polynomial.C ν₁) * (Polynomial.X - Polynomial.C ν₂) =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    (ν₁ = μ₁ ∧ ν₂ = μ₂) ∨ (ν₁ = μ₂ ∧ ν₂ = μ₁) := by
  have heval0 := congrArg (Polynomial.eval 0) h
  have heval1 := congrArg (Polynomial.eval 1) h
  have hevalμ := congrArg (Polynomial.eval μ₁) h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at heval0 heval1 hevalμ
  have hsum : ν₁ + ν₂ = μ₁ + μ₂ := by linear_combination heval0 - heval1
  have hroot : (μ₁ - ν₁) * (μ₁ - ν₂) = 0 := by linear_combination hevalμ
  rcases mul_eq_zero.mp hroot with h1 | h2
  · have hν₁ : ν₁ = μ₁ := by linear_combination -h1
    exact Or.inl ⟨hν₁, by linear_combination hsum - hν₁⟩
  · have hν₂ : ν₂ = μ₁ := by linear_combination -h2
    exact Or.inr ⟨by linear_combination hsum - hν₂, hν₂⟩

private lemma schur_upperTriangular_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} {μ₁ μ₂ : ℂ}
    (hchar : A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      T 1 0 = 0 ∧
      A.numericalRange = T.numericalRange ∧
      (Aᴴ * A).trace.re - ‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2 = ‖T 0 1‖ ^ 2 ∧
      ((T 0 0 = μ₁ ∧ T 1 1 = μ₂) ∨ (T 0 0 = μ₂ ∧ T 1 1 = μ₁)) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
  have hT10 : T 1 0 = 0 := hT (by decide : (0 : Fin 2) < 1)
  have hnum : A.numericalRange = T.numericalRange := by
    simpa only [Matrix.star_eq_conjTranspose, T] using
      (Matrix.numericalRange_conjTranspose_mul_mul_unitary hU A).symm
  have hprod : (Polynomial.X - Polynomial.C (T 0 0)) * (Polynomial.X - Polynomial.C (T 1 1)) =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
    have hc := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT
    rw [Fin.prod_univ_two] at hc
    exact hc.symm.trans hchar
  have hdiag := eq_or_swap_of_X_sub_C_mul_eq hprod
  have hU_right : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hTT_eq : Tᴴ * T = Uᴴ * (Aᴴ * A) * U := by
    simp only [T, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU_right, Matrix.one_mul]
  have htr_eq : (Aᴴ * A).trace = (Tᴴ * T).trace := by
    rw [hTT_eq, Matrix.trace_mul_cycle, hU_right, Matrix.one_mul]
  have hconj_re (w : ℂ) : (starRingEnd ℂ w * w).re = ‖w‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hT_tr : (Tᴴ * T).trace.re = ‖T 0 0‖ ^ 2 + ‖T 1 1‖ ^ 2 + ‖T 0 1‖ ^ 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, hT10, map_zero, mul_zero, add_zero, Complex.add_re, hconj_re]
    ring
  have hnorm_sum : ‖T 0 0‖ ^ 2 + ‖T 1 1‖ ^ 2 = ‖μ₁‖ ^ 2 + ‖μ₂‖ ^ 2 := by
    rcases hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, add_comm]
  exact ⟨T, hT10, hnum, by rw [htr_eq, hT_tr]; linarith, hdiag⟩

/-- Schur eigenvalue–Frobenius nonnegativity for `2 × 2` complex matrices: if `A.charpoly` factors
as `(X - C μ₁) * (X - C μ₂)`, then `(Aᴴ * A).trace.re - ‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2` (the squared minor
axis of `A`'s numerical-range ellipse) is nonnegative. -/
theorem trace_conjTranspose_mul_self_sub_norm_sq_nonneg {A : Matrix (Fin 2) (Fin 2) ℂ}
    {μ₁ μ₂ : ℂ}
    (hchar : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    0 ≤ (Aᴴ * A).trace.re - ‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2 := by
  obtain ⟨T, -, -, htr, -⟩ := schur_upperTriangular_fin_two hchar
  rw [htr]
  exact sq_nonneg ‖T 0 1‖

private lemma exists_unit_fin_two_bloch_iff (t : ℝ) (w : ℂ) :
    (∃ u : EuclideanSpace ℂ (Fin 2),
        ‖u‖ = 1 ∧ ‖u.ofLp 0‖ ^ 2 - ‖u.ofLp 1‖ ^ 2 = t ∧ 2 * star (u.ofLp 0) * u.ofLp 1 = w) ↔
      t ^ 2 + ‖w‖ ^ 2 = 1 := by
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h; exact h.symm
    have hw_sq : ‖2 * star (u.ofLp 0) * u.ofLp 1‖ ^ 2 = 4 * ‖u.ofLp 0‖ ^ 2 * ‖u.ofLp 1‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_star, Complex.norm_ofNat]; ring
    rw [hw_sq]; nlinarith
  · intro htw
    by_cases ht : t = -1
    · have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
      refine ⟨WithLp.toLp 2 ![(0 : ℂ), 1], ?_, by simp [ht], by simp [hw0]⟩
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2))]
    · have h1t_pos : 0 < 1 + t := lt_of_le_of_ne
        (by by_contra hneg; nlinarith [sq_nonneg ‖w‖]) fun h0 ↦ ht (by linarith)
      set r₀ : ℝ := √((1 + t) / 2)
      have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by linarith)
      have hr₀_sq : r₀ ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
      have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r₀ : ℂ), w / (2 * (r₀ : ℂ))]
      have hu0_sq : ‖u.ofLp 0‖ ^ 2 = (1 + t) / 2 := by
        change ‖(r₀ : ℂ)‖ ^ 2 = (1 + t) / 2
        rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le, hr₀_sq]
      have hu1_sq : ‖u.ofLp 1‖ ^ 2 = (1 - t) / 2 := by
        change ‖w / (2 * (r₀ : ℂ))‖ ^ 2 = (1 - t) / 2
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hr₀_pos.le, div_pow, mul_pow, hr₀_sq,
          show ‖w‖ ^ 2 = (1 - t) * (1 + t) by linarith]
        field_simp [h1t_pos.ne']
      refine ⟨u, ?_, by linarith, ?_⟩
      · have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hu0_sq, hu1_sq]; ring
        nlinarith [norm_nonneg u]
      · change 2 * star (r₀ : ℂ) * (w / (2 * (r₀ : ℂ))) = w
        rw [Complex.star_def, Complex.conj_ofReal]; field_simp [hr₀_ne]

private lemma mem_numericalRange_upperTriangular_fin_two_iff
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT10 : T 1 0 = 0) (z : ℂ) :
    z ∈ T.numericalRange ↔
      ∃ (t : ℝ) (w : ℂ),
        t ^ 2 + ‖w‖ ^ 2 = 1 ∧
          (T 0 0 + T 1 1) / 2 + ((T 0 0 - T 1 1) / 2) * (t : ℂ) + (T 0 1 / 2) * w = z := by
  have hquad (u : EuclideanSpace ℂ (Fin 2)) (hu : ‖u‖ = 1) :
      star u.ofLp ⬝ᵥ T *ᵥ u.ofLp =
        (T 0 0 + T 1 1) / 2 +
          ((T 0 0 - T 1 1) / 2) * ((‖u.ofLp 0‖ ^ 2 - ‖u.ofLp 1‖ ^ 2 : ℝ) : ℂ) +
          (T 0 1 / 2) * (2 * star (u.ofLp 0) * u.ofLp 1) := by
    have hu_sq : ((‖u.ofLp 0‖ ^ 2 : ℝ) : ℂ) + ((‖u.ofLp 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h; exact_mod_cast h.symm
    have h0 : star (u.ofLp 0) * (T 0 0 * u.ofLp 0) = T 0 0 * ((‖u.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : star (u.ofLp 1) * (T 1 1 * u.ofLp 1) = T 1 1 * ((‖u.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hT10, zero_mul,
      mul_add, h0, h1, Complex.ofReal_sub]
    linear_combination ((T 0 0 + T 1 1) / 2) * hu_sq
  rw [Matrix.mem_numericalRange_iff_exists_dotProduct]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨‖u.ofLp 0‖ ^ 2 - ‖u.ofLp 1‖ ^ 2, 2 * star (u.ofLp 0) * u.ofLp 1,
      (exists_unit_fin_two_bloch_iff _ _).mp ⟨u, hu, rfl, rfl⟩, (hquad u hu).symm.trans h⟩,
    fun ⟨t, w, htw, h⟩ ↦ let ⟨u, hu, ht, hw⟩ := (exists_unit_fin_two_bloch_iff t w).mpr htw
      ⟨u, hu, by rw [hquad u hu, ht, hw, h]⟩⟩

private lemma real_ellipse_focal_sum_iff {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (x v : ℝ) :
    (∃ t s y : ℝ, t ^ 2 + s ^ 2 + y ^ 2 = 1 ∧ x = c * t + b * s ∧ v = b * y) ↔
      √((x - c) ^ 2 + v ^ 2) + √((x + c) ^ 2 + v ^ 2) ≤ 2 * √(c ^ 2 + b ^ 2) := by
  set r₁ : ℝ := √((x - c) ^ 2 + v ^ 2)
  set r₂ : ℝ := √((x + c) ^ 2 + v ^ 2)
  set a : ℝ := √(c ^ 2 + b ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = (x - c) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (x + c) ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have ha_sq : a ^ 2 = c ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hpoly : (c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2) ^ 2 - (r₁ * r₂) ^ 2 =
      4 * ((c ^ 2 + b ^ 2) * b ^ 2 - b ^ 2 * x ^ 2 - (c ^ 2 + b ^ 2) * v ^ 2) := by
    rw [mul_pow, hr₁_sq, hr₂_sq]; ring
  have hsum_id : (2 * a) ^ 2 - (r₁ + r₂) ^ 2 =
      2 * ((c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2) - r₁ * r₂) := by
    have h1 : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
    have h2 : (r₁ + r₂) ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * (r₁ * r₂) := by ring
    rw [h1, h2, ha_sq, hr₁_sq, hr₂_sq]; ring
  constructor
  · rintro ⟨t, s, y, hsphere, hx, hv⟩
    have hM_eq : c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2 =
        (c * s - b * t) ^ 2 + b ^ 2 * (t ^ 2 + s ^ 2) + (c ^ 2 + b ^ 2) * y ^ 2 := by
      rw [hx, hv]; linear_combination (c ^ 2 + 2 * b ^ 2) * hsphere.symm
    have hM_nonneg : 0 ≤ c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2 := by rw [hM_eq]; positivity
    have hdiff_eq : (c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2) ^ 2 - (r₁ * r₂) ^ 2 =
        4 * b ^ 2 * (b * t - c * s) ^ 2 := by
      rw [hpoly, hx, hv]; linear_combination 4 * (c ^ 2 + b ^ 2) * b ^ 2 * hsphere.symm
    have hsq_le : (r₁ * r₂) ^ 2 ≤ (c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2) ^ 2 := by
      have hnn : 0 ≤ 4 * b ^ 2 * (b * t - c * s) ^ 2 := by positivity
      linarith
    have hprod_le : r₁ * r₂ ≤ c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hr₁ hr₂) hM_nonneg).mp hsq_le
    exact (sq_le_sq₀ (add_nonneg hr₁ hr₂) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).mp
      (by linarith [hsum_id])
  · intro hle
    have hsum_sq : (r₁ + r₂) ^ 2 ≤ (2 * a) ^ 2 :=
      (sq_le_sq₀ (add_nonneg hr₁ hr₂) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).mpr hle
    have hprod_le : r₁ * r₂ ≤ c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2 := by linarith [hsum_id]
    have hM_nonneg : 0 ≤ c ^ 2 + 2 * b ^ 2 - x ^ 2 - v ^ 2 :=
      (mul_nonneg hr₁ hr₂).trans hprod_le
    have hellipse : b ^ 2 * x ^ 2 + (c ^ 2 + b ^ 2) * v ^ 2 ≤ (c ^ 2 + b ^ 2) * b ^ 2 := by
      have hsq_le := (sq_le_sq₀ (mul_nonneg hr₁ hr₂) hM_nonneg).mpr hprod_le
      linarith [hpoly]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hx2 : x ^ 2 ≤ 0 := by linarith [hM_nonneg, sq_nonneg v]
        have hv2 : v ^ 2 ≤ 0 := by linarith [hM_nonneg, sq_nonneg x]
        have hx0 : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg x))
        have hv0 : v = 0 := sq_eq_zero_iff.mp (le_antisymm hv2 (sq_nonneg v))
        exact ⟨1, 0, 0, by norm_num, by simp [hx0], by simp [hv0]⟩
      · have hcv : c ^ 2 * v ^ 2 ≤ 0 := by linarith [hellipse]
        have hv0 : v = 0 := sq_eq_zero_iff.mp
          (le_antisymm (nonpos_of_mul_nonpos_right hcv (sq_pos_of_pos hc_pos)) (sq_nonneg v))
        have ht_le : (x / c) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (sq_pos_of_pos hc_pos)]; linarith [hM_nonneg, sq_nonneg v]
        refine ⟨x / c, √(1 - (x / c) ^ 2), 0, ?_, ?_, by simp [hv0]⟩
        · rw [Real.sq_sqrt (by linarith)]; ring
        · rw [zero_mul, add_zero, mul_div_cancel₀ x hc_pos.ne']
    · have ha2_pos : 0 < a ^ 2 := by rw [ha_sq]; positivity
      set y : ℝ := v / b
      have hv_eq : v = b * y := (mul_div_cancel₀ v hb_pos.ne').symm
      have hrad_nonneg : 0 ≤ a ^ 2 * (1 - y ^ 2) - x ^ 2 := by
        rw [hv_eq, ← ha_sq] at hellipse
        have hfac : b ^ 2 * (a ^ 2 * (1 - y ^ 2) - x ^ 2) =
            a ^ 2 * b ^ 2 - (b ^ 2 * x ^ 2 + a ^ 2 * (b * y) ^ 2) := by ring
        exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hb_pos)
      set q : ℝ := √(a ^ 2 * (1 - y ^ 2) - x ^ 2)
      have hq_sq : q ^ 2 = a ^ 2 * (1 - y ^ 2) - x ^ 2 := Real.sq_sqrt hrad_nonneg
      refine ⟨(c * x - b * q) / a ^ 2, (b * x + c * q) / a ^ 2, y, ?_, ?_, hv_eq⟩
      · have hnum : (c * x - b * q) ^ 2 + (b * x + c * q) ^ 2 = (a ^ 2) ^ 2 * (1 - y ^ 2) := by
          calc (c * x - b * q) ^ 2 + (b * x + c * q) ^ 2
              = a ^ 2 * (x ^ 2 + q ^ 2) := by rw [ha_sq]; ring
            _ = (a ^ 2) ^ 2 * (1 - y ^ 2) := by rw [hq_sq]; ring
        rw [div_pow, div_pow, ← add_div, hnum,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 ha2_pos.ne')]
        ring
      · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
          show c * (c * x - b * q) + b * (b * x + c * q) = a ^ 2 * x by rw [ha_sq]; ring,
          mul_div_cancel_left₀ x ha2_pos.ne']

private lemma exists_norm_eq_one_mul_self (z : ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ z = (‖z‖ : ℂ) * ω := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨z / (‖z‖ : ℂ), ?_, (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')).symm⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']

private lemma norm_eq_sqrt_re_sq_add_im_sq (ζ : ℂ) : ‖ζ‖ = √(ζ.re ^ 2 + ζ.im ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg ζ), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1; ring

private lemma numericalRange_upperTriangular_fin_two {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT10 : T 1 0 = 0) :
    T.numericalRange =
      {z : ℂ | ‖z - T 0 0‖ + ‖z - T 1 1‖ ≤ √(‖T 0 0 - T 1 1‖ ^ 2 + ‖T 0 1‖ ^ 2)} := by
  ext z
  rw [mem_numericalRange_upperTriangular_fin_two_iff hT10, Set.mem_ofPred_eq]
  set c₀ : ℂ := (T 0 0 + T 1 1) / 2
  set δ : ℂ := (T 0 0 - T 1 1) / 2
  set γ : ℂ := T 0 1 / 2
  obtain ⟨ω, hω, hδ⟩ := exists_norm_eq_one_mul_self δ
  obtain ⟨η, hη, hγ_rot⟩ := exists_norm_eq_one_mul_self (star ω * γ)
  rw [show ‖star ω * γ‖ = ‖γ‖ by rw [norm_mul, norm_star, hω, one_mul]] at hγ_rot
  have hω_star_mul : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω, Complex.ofReal_one, one_pow]
  have hω_mul_star : ω * star ω = 1 := by rw [mul_comm, hω_star_mul]
  have hη_mul_star : η * star η = 1 := by
    rw [mul_comm, Complex.star_def, Complex.conj_mul', hη, Complex.ofReal_one, one_pow]
  set x : ℝ := (star ω * (z - c₀)).re
  set v : ℝ := (star ω * (z - c₀)).im
  have hstar_δ : star ω * δ = (‖δ‖ : ℂ) := by
    calc star ω * δ = star ω * ((‖δ‖ : ℂ) * ω) := congrArg (star ω * ·) hδ
      _ = (‖δ‖ : ℂ) * (star ω * ω) := by ring
      _ = (‖δ‖ : ℂ) := by rw [hω_star_mul, mul_one]
  have hsub1 : ‖z - T 0 0‖ = √((x - ‖δ‖) ^ 2 + v ^ 2) := by
    calc ‖z - T 0 0‖ = ‖star ω‖ * ‖(z - c₀) - δ‖ := by
          rw [show z - T 0 0 = (z - c₀) - δ by dsimp only [c₀, δ]; ring, norm_star, hω, one_mul]
      _ = ‖star ω * (z - c₀) - (‖δ‖ : ℂ)‖ := by rw [← norm_mul, mul_sub, hstar_δ]
      _ = √((x - ‖δ‖) ^ 2 + v ^ 2) := by rw [norm_eq_sqrt_re_sq_add_im_sq]; simp [x, v]
  have hsub2 : ‖z - T 1 1‖ = √((x + ‖δ‖) ^ 2 + v ^ 2) := by
    calc ‖z - T 1 1‖ = ‖star ω‖ * ‖(z - c₀) + δ‖ := by
          rw [show z - T 1 1 = (z - c₀) + δ by dsimp only [c₀, δ]; ring, norm_star, hω, one_mul]
      _ = ‖star ω * (z - c₀) + (‖δ‖ : ℂ)‖ := by rw [← norm_mul, mul_add, hstar_δ]
      _ = √((x + ‖δ‖) ^ 2 + v ^ 2) := by rw [norm_eq_sqrt_re_sq_add_im_sq]; simp [x, v]
  have haxis : 2 * √(‖δ‖ ^ 2 + ‖γ‖ ^ 2) = √(‖T 0 0 - T 1 1‖ ^ 2 + ‖T 0 1‖ ^ 2) := by
    have hδ2 : ‖δ‖ = ‖T 0 0 - T 1 1‖ / 2 := by dsimp only [δ]; rw [norm_div, Complex.norm_ofNat]
    have hγ2 : ‖γ‖ = ‖T 0 1‖ / 2 := by dsimp only [γ]; rw [norm_div, Complex.norm_ofNat]
    have h2 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2, ← Real.sqrt_mul (by norm_num), hδ2, hγ2]; congr 1; ring
  rw [hsub1, hsub2, ← haxis, ← real_ellipse_focal_sum_iff (norm_nonneg δ) (norm_nonneg γ) x v]
  constructor
  · rintro ⟨t, w, htw, hz⟩
    let w' : ℂ := η * w
    have hw'_sq : w'.re ^ 2 + w'.im ^ 2 = ‖w‖ ^ 2 := by
      rw [show w'.re ^ 2 + w'.im ^ 2 = ‖w'‖ ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, norm_mul, hη, one_mul]
    have hrot : (‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w' = star ω * (z - c₀) := by
      have hzc : δ * (t : ℂ) + γ * w = z - c₀ := by linear_combination hz
      calc (‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * (η * w)
          = (star ω * δ) * (t : ℂ) + (star ω * γ) * w := by rw [hstar_δ, hγ_rot]; ring
        _ = star ω * (δ * (t : ℂ) + γ * w) := by ring
        _ = star ω * (z - c₀) := by rw [hzc]
    exact ⟨t, w'.re, w'.im, by linarith, by simpa [x] using (congrArg Complex.re hrot).symm,
      by simpa [v] using (congrArg Complex.im hrot).symm⟩
  · rintro ⟨t, s, y, hsph, hx, hv⟩
    let w' : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := star η * w'
    have hw_sq : ‖w‖ ^ 2 = s ^ 2 + y ^ 2 := by
      calc ‖w‖ ^ 2 = (‖star η‖ * ‖w'‖) ^ 2 := by rw [norm_mul]
        _ = w'.re ^ 2 + w'.im ^ 2 := by
          rw [norm_star, hη, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        _ = s ^ 2 + y ^ 2 := by simp [w']
    have hrot : (‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w' = star ω * (z - c₀) := by
      apply Complex.ext
      · change ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w').re = x; simp [w', hx]
      · change ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w').im = v; simp [w', hv]
    refine ⟨t, w, by linarith, ?_⟩
    have hγ_eq : γ = ω * ((‖γ‖ : ℂ) * η) := by
      calc γ = (ω * star ω) * γ := by rw [hω_mul_star, one_mul]
        _ = ω * (star ω * γ) := by ring
        _ = ω * ((‖γ‖ : ℂ) * η) := by rw [hγ_rot]
    have hleft : δ * (t : ℂ) + γ * w = ω * ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w') := by
      have h1 : δ * (t : ℂ) = ((‖δ‖ : ℂ) * ω) * (t : ℂ) := congrArg (· * (t : ℂ)) hδ
      have h2 : γ * w = (ω * ((‖γ‖ : ℂ) * η)) * (star η * w') := congrArg (· * w) hγ_eq
      calc δ * (t : ℂ) + γ * w
          = ((‖δ‖ : ℂ) * ω) * (t : ℂ) + (ω * ((‖γ‖ : ℂ) * η)) * (star η * w') := by rw [h1, h2]
        _ = ω * ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * ((η * star η) * w')) := by ring
        _ = ω * ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w') := by rw [hη_mul_star, one_mul]
    have hzc : δ * (t : ℂ) + γ * w = z - c₀ := by
      calc δ * (t : ℂ) + γ * w
          = ω * ((‖δ‖ : ℂ) * (t : ℂ) + (‖γ‖ : ℂ) * w') := hleft
        _ = ω * (star ω * (z - c₀)) := congrArg (ω * ·) hrot
        _ = (ω * star ω) * (z - c₀) := by ring
        _ = z - c₀ := by rw [hω_mul_star, one_mul]
    linear_combination hzc

/-- Elliptical Range Theorem for `2 × 2` complex matrices: if `A : Matrix (Fin 2) (Fin 2) ℂ` has
characteristic polynomial `(X - C μ₁) * (X - C μ₂)`, then the numerical range of
`Matrix.toEuclideanCLM A` on `EuclideanSpace ℂ (Fin 2)` is the closed elliptical disk with foci
`μ₁, μ₂`, focal distance `‖μ₁ - μ₂‖`, and minor axis `√((Aᴴ * A).trace.re - ‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)`.
-/
theorem numericalRange_complexMatrix_fin_two_eq_ellipticalDisk
    {A : Matrix (Fin 2) (Fin 2) ℂ} {μ₁ μ₂ : ℂ}
    (hchar : A.charpoly =
      (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A).numericalRange =
      {z : ℂ | ‖z - μ₁‖ + ‖z - μ₂‖ ≤
        √(‖μ₁ - μ₂‖ ^ 2 + ((Aᴴ * A).trace.re - ‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2))} := by
  obtain ⟨T, hT10, hnum, htr, hdiag⟩ := schur_upperTriangular_fin_two hchar
  rw [toEuclideanCLM_numericalRange_eq, hnum, numericalRange_upperTriangular_fin_two hT10, htr]
  rcases hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    ext z
    simp only [Set.mem_ofPred_eq, add_comm ‖z - μ₂‖ ‖z - μ₁‖, norm_sub_rev μ₂ μ₁]

end EllipticalRange

section RadiusSeparation

/-- The `2 × 2` nilpotent Jordan shift matrix `[[0, 1], [0, 0]]` over `ℂ`. -/
def shiftMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional formula for `shiftMatrixFinTwo`. -/
theorem shiftMatrixFinTwo_def :
    shiftMatrixFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [shiftMatrixFinTwo]

/-- Entrywise evaluation formula for `shiftMatrixFinTwo`. -/
@[simp, grind =]
theorem shiftMatrixFinTwo_apply (i j : Fin 2) :
    shiftMatrixFinTwo i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [shiftMatrixFinTwo, Matrix.of_apply]

private lemma toEuclideanCLM_shiftMatrixFinTwo_eq_jordanShiftFinTwo :
    Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo = ContinuousLinearMap.jordanShiftFinTwo := by
  ext v i
  rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_eq_sum]
  simp only [PiLp.smul_apply, PiLp.ofLp_single, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  fin_cases i <;> simp

/-- The numerical range of `shiftMatrixFinTwo` on `EuclideanSpace ℂ (Fin 2)` is the closed disk
`Metric.closedBall (0 : ℂ) (1 / 2)`, recovered from
`numericalRange_complexMatrix_fin_two_eq_ellipticalDisk` at `μ₁ = μ₂ = 0`. -/
theorem numericalRange_shiftMatrixFinTwo :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo).numericalRange =
      Metric.closedBall 0 (1 / 2) := by
  have htri : shiftMatrixFinTwo.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> simp at hji ⊢
  have hchar : shiftMatrixFinTwo.charpoly =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) := by
    rw [Matrix.charpoly_of_isUpperTriangular shiftMatrixFinTwo htri, Fin.prod_univ_two]
    simp
  have htr : (shiftMatrixFinTwoᴴ * shiftMatrixFinTwo).trace.re = 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.mul_apply]
  rw [numericalRange_complexMatrix_fin_two_eq_ellipticalDisk hchar, htr]
  ext z
  simp only [Set.mem_ofPred_eq, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, Real.sqrt_one, Metric.mem_closedBall, dist_zero_right]
  constructor <;> intro h <;> linarith

/-- The Berezin range of the `2 × 2` nilpotent Jordan shift `shiftMatrixFinTwo` on
`EuclideanSpace ℂ (Fin 2)` is `{0}`. -/
theorem berezinRange_shiftMatrixFinTwo :
    RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo) = {0} := by
  rw [RKHS.berezinSet_toEuclideanCLM]
  ext z
  simp only [Set.mem_range, Matrix.diag_apply, shiftMatrixFinTwo_apply, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, by rintro rfl; exact ⟨0, by simp⟩⟩

/-- The Berezin radius of `shiftMatrixFinTwo` on `EuclideanSpace ℂ (Fin 2)` is `0`. -/
@[simp]
theorem berezinRadius_shiftMatrixFinTwo :
    RKHS.berezinNumber (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo) = 0 := by
  rw [RKHS.berezinNumber_def, berezinRange_shiftMatrixFinTwo, Set.image_singleton, norm_zero,
    csSup_singleton]

/-- The numerical radius of `shiftMatrixFinTwo` on `EuclideanSpace ℂ (Fin 2)` is `1 / 2`. -/
@[simp]
theorem numericalRadius_shiftMatrixFinTwo :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo).numericalRadius = 1 / 2 := by
  rw [toEuclideanCLM_shiftMatrixFinTwo_eq_jordanShiftFinTwo,
    ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]

/-- Strict separation of Berezin radius and numerical radius: for the `2 × 2` nilpotent shift
`shiftMatrixFinTwo`, the Berezin radius (`0`) is strictly less than the numerical radius (`1 / 2`).
-/
theorem berezinRadius_lt_numericalRadius_shiftFinTwo :
    RKHS.berezinNumber (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo) <
      (Matrix.toEuclideanCLM (𝕜 := ℂ) shiftMatrixFinTwo).numericalRadius := by
  rw [berezinRadius_shiftMatrixFinTwo, numericalRadius_shiftMatrixFinTwo]; norm_num

end RadiusSeparation

/-! ### Part 2: Berezin Range of Complex Matrices -/

section ComplexMatrices

/-- On `EuclideanSpace ℂ (Fin n)`, the scalar reproducing kernel evaluates to the standard basis
inner product `k(i, j) = ⟪e_j, e_i⟫_ℂ`. -/
theorem euclidean_kernel_eq_inner (n : ℕ) (i j : Fin n) :
    RKHS.kernel (EuclideanSpace ℂ (Fin n)) i j 1 =
      ⟪EuclideanSpace.single j (1 : ℂ), EuclideanSpace.single i (1 : ℂ)⟫_ℂ := by
  rw [← RKHS.scalarKer_apply, RKHS.scalarKer_euclideanSpace]
  change (EuclideanSpace.single j (1 : ℂ)).ofLp i = _
  rw [PiLp.ofLp_single, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.ofLp_single]
  simp only [Pi.single_apply, eq_comm]

/-- On `EuclideanSpace ℂ (Fin n)`, the unnormalized reproducing kernel equals the normalized
reproducing kernel at every coordinate `j : Fin n`. -/
theorem euclidean_scalarKer_eq_normKerFun (n : ℕ) (j : Fin n) :
    RKHS.scalarKer (EuclideanSpace ℂ (Fin n)) j =
      RKHS.normKerFun (EuclideanSpace ℂ (Fin n)) j := by
  rw [RKHS.scalarKer_euclideanSpace, RKHS.normKerFun_euclideanSpace]

/-- The Berezin range of a complex `n × n` matrix acting on `EuclideanSpace ℂ (Fin n)` is the set
of its diagonal entries `Set.range A.diag`. -/
theorem berezinRange_complexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = Set.range A.diag :=
  RKHS.berezinSet_toEuclideanCLM A

/-- Characterization of convex Berezin range for complex matrices: for any
`A : Matrix (Fin n) (Fin n) ℂ`,
`RKHS.berezinSet (Matrix.toEuclideanCLM A)` is convex over `ℝ` if
and only if `A` has constant diagonal (`∀ i j : Fin n, A i i = A j j`). -/
theorem convex_berezinRange_complexMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Convex ℝ (RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) ↔
      ∀ i j : Fin n, A i i = A j j :=
  RKHS.convex_berezinSet_toEuclideanCLM_iff A

/-- The trace of a complex `n × n` matrix equals the sum of its Berezin transform over `Fin n`. -/
theorem complexMatrix_trace_eq_sum_berezinTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.trace = ∑ j : Fin n, RKHS.berezinSymbol (Matrix.toEuclideanCLM (𝕜 := ℂ) A) j :=
  RKHS.trace_eq_sum_berezinSymbol_toEuclideanCLM A

/-- The Berezin range of any complex `n × n` matrix is finite. -/
theorem finite_berezinRange_complexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) A)).Finite := by
  rw [berezinRange_complexMatrix]; exact Set.finite_range A.diag

/-- When the diagonal map `A.diag` is injective (all diagonal entries are distinct), the trace of
`A` equals the sum over the finite set
`RKHS.berezinSet (Matrix.toEuclideanCLM A)`. -/
theorem complexMatrix_trace_eq_sum_berezinRange {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hinj : Function.Injective A.diag) :
    A.trace = ∑ z ∈ (finite_berezinRange_complexMatrix A).toFinset, z := by
  have hset : (finite_berezinRange_complexMatrix A).toFinset = Finset.univ.image A.diag := by
    ext z; simp [eq_comm]
  rw [hset, Finset.sum_image (fun j _ k _ h ↦ hinj h)]; rfl

/-- Sharpness of `Function.Injective A.diag` in `complexMatrix_trace_eq_sum_berezinRange`: for the
`2 × 2` identity matrix `1`, the trace is `2` while the sum over its singleton Berezin range `{1}`
is `1`. -/
theorem one_finTwo_trace_ne_sum_berezinRange :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).trace ≠
      ∑ z ∈ (finite_berezinRange_complexMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)).toFinset, z := by
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  have hset :
      (finite_berezinRange_complexMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)).toFinset = {1} := by
    ext z; simp [eq_comm]
  rw [htr, hset, Finset.sum_singleton]; norm_num

/-- Concrete non-diagonal `2 × 2` matrix with constant diagonal `1` and `(0, 1)` entry `3`. -/
def constDiagFinTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then 3 else 0

/-- Definitional formula for `constDiagFinTwoMatrix`. -/
theorem constDiagFinTwoMatrix_def :
    constDiagFinTwoMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then 3 else 0 := by
  rw [constDiagFinTwoMatrix]

/-- Entrywise evaluation formula for `constDiagFinTwoMatrix`. -/
@[simp, grind =]
theorem constDiagFinTwoMatrix_apply (i j : Fin 2) :
    constDiagFinTwoMatrix i j = if i = j then 1 else if i = 0 then 3 else 0 := by
  rw [constDiagFinTwoMatrix, Matrix.of_apply]

/-- The constant-diagonal witness `constDiagFinTwoMatrix` is not the identity matrix. -/
theorem constDiagFinTwoMatrix_ne_one : constDiagFinTwoMatrix ≠ 1 := fun h ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h; norm_num at h01

/-- The Berezin range of `constDiagFinTwoMatrix` on `EuclideanSpace ℂ (Fin 2)` is `{1}`. -/
theorem berezinRange_constDiagFinTwoMatrix :
    RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) constDiagFinTwoMatrix) = {1} := by
  rw [berezinRange_complexMatrix]; ext z
  simp only [Set.mem_range, Matrix.diag_apply, constDiagFinTwoMatrix_apply, ↓reduceIte,
    exists_const, Set.mem_singleton_iff, eq_comm]

/-- Positive non-diagonal matrix witness: `constDiagFinTwoMatrix` has convex Berezin range
despite `constDiagFinTwoMatrix ≠ 1`. -/
theorem convex_berezinRange_constDiagFinTwoMatrix :
    Convex ℝ (RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) constDiagFinTwoMatrix)) := by
  rw [convex_berezinRange_complexMatrix_iff]; intro i j; simp

/-- Concrete `2 × 2` diagonal matrix `diag(1, 2)` with distinct diagonal entries. -/
def diagDistinctFinTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]

/-- Definitional formula for `diagDistinctFinTwoMatrix`. -/
theorem diagDistinctFinTwoMatrix_def : diagDistinctFinTwoMatrix = Matrix.diagonal ![1, 2] := by
  rw [diagDistinctFinTwoMatrix]

/-- Entrywise evaluation formula for `diagDistinctFinTwoMatrix`. -/
@[simp, grind =]
theorem diagDistinctFinTwoMatrix_apply (i j : Fin 2) :
    diagDistinctFinTwoMatrix i j = Matrix.diagonal ![1, 2] i j := by rw [diagDistinctFinTwoMatrix]

/-- The Berezin range of `diagDistinctFinTwoMatrix` on `EuclideanSpace ℂ (Fin 2)` is `{1, 2}`. -/
theorem berezinRange_diagDistinctFinTwoMatrix :
    RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) diagDistinctFinTwoMatrix) = {1, 2} := by
  rw [berezinRange_complexMatrix]; ext z
  simp only [Set.mem_range, Matrix.diag_apply, diagDistinctFinTwoMatrix_apply,
    Matrix.diagonal_apply_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
    by rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩]⟩

/-- Negative matrix witness: `diagDistinctFinTwoMatrix` (`diag(1, 2)`) has non-convex Berezin
range. -/
theorem not_convex_berezinRange_diagDistinctFinTwoMatrix :
    ¬ Convex ℝ (RKHS.berezinSet (Matrix.toEuclideanCLM (𝕜 := ℂ) diagDistinctFinTwoMatrix)) := by
  rw [convex_berezinRange_complexMatrix_iff]
  intro h; have h01 := h 0 1; norm_num [diagDistinctFinTwoMatrix_apply] at h01

/-- Concrete trace-recovery verification on `diagDistinctFinTwoMatrix`: its trace equals the sum
over its finite Berezin range `{1, 2}`. -/
theorem diagDistinctFinTwoMatrix_trace_eq_sum_berezinRange :
    diagDistinctFinTwoMatrix.trace =
      ∑ z ∈ (finite_berezinRange_complexMatrix diagDistinctFinTwoMatrix).toFinset, z := by
  refine complexMatrix_trace_eq_sum_berezinRange fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [diagDistinctFinTwoMatrix_apply] at hij ⊢

end ComplexMatrices

/-! ### Part 3: Multiplication Operators on Complex RKHSs and `H²(𝔻)` Witnesses -/

section ComplexMultipliers

section GeneralRKHS

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H X ℂ]

/-- For every intrinsic multiplier `g ∈ RKHS.multipliers H` on a complete complex scalar RKHS `H`,
the Berezin transform of `RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg)` at `x : X` recovers
`g x`. -/
theorem berezinTransform_complexMulOp {g : H} (hg : g ∈ RKHS.multipliers H) (x : X) :
    RKHS.berezinSymbol (RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg)) x = g x :=
  RKHS.berezinSymbol_mulOp_of_mem_multipliers hg x

/-- For every intrinsic multiplier `g ∈ RKHS.multipliers H` on a complete complex scalar RKHS `H`,
the Berezin range of `RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg)` equals `Set.range g`. -/
theorem berezinRange_complexMulOp {g : H} (hg : g ∈ RKHS.multipliers H) :
    RKHS.berezinSet (RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg)) = Set.range g :=
  RKHS.berezinSet_mulOp_of_mem_multipliers hg

/-- For every intrinsic multiplier `g ∈ RKHS.multipliers H` on a complete complex scalar RKHS `H`,
the Berezin range of the multiplication operator `RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg)`
is convex over `ℝ` if and only if `Set.range g` is convex over `ℝ`. -/
theorem convex_berezinRange_complexMulOp_iff {g : H} (hg : g ∈ RKHS.multipliers H) :
    Convex ℝ (RKHS.berezinSet (RKHS.mulOp H (RKHS.mem_multipliers_iff.mp hg))) ↔
      Convex ℝ (Set.range g) :=
  RKHS.convex_berezinSet_mulOp_of_mem_multipliers_iff hg

end GeneralRKHS

section HardyMultiplierWitnesses

/-- The coordinate multiplier `z ↦ z` on `Metric.ball (0 : ℂ) 1` as an element of
`TauCeti.HardySpace`. -/
def hardyCoordMultiplier : TauCeti.HardySpace := TauCeti.hardyBasis 1

/-- Definitional formula for `hardyCoordMultiplier`. -/
theorem hardyCoordMultiplier_def : hardyCoordMultiplier = TauCeti.hardyBasis 1 := by
  rw [hardyCoordMultiplier]

/-- Holomorphic disk evaluation of `hardyCoordMultiplier` at any `z : ℂ` is `z`. -/
@[simp, grind =]
theorem diskFunction_hardyCoordMultiplier (z : ℂ) :
    hardyCoordMultiplier.diskFunction z = z := by
  rw [hardyCoordMultiplier_def, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]

/-- Evaluation of `hardyCoordMultiplier` on `Metric.ball (0 : ℂ) 1` is `w ↦ (w : ℂ)`. -/
theorem coe_hardyCoordMultiplier (w : Metric.ball (0 : ℂ) 1) :
    hardyCoordMultiplier w = (w : ℂ) := by
  rw [TauCeti.HardySpace.coe_rkhs_apply, diskFunction_hardyCoordMultiplier]

/-- The coordinate function `hardyCoordMultiplier` belongs to
`RKHS.multipliers TauCeti.HardySpace`. -/
theorem hardyCoordMultiplier_mem_multipliers :
    hardyCoordMultiplier ∈ RKHS.multipliers TauCeti.HardySpace := by
  rw [hardyCoordMultiplier_def]; exact TauCeti.HardySpace.hardyBasis_one_mem_multipliers

/-- The Berezin range of multiplication by `hardyCoordMultiplier` (`z ↦ z`) on `H²(𝔻)` is the
open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem berezinRange_mulOp_hardyCoordMultiplier :
    RKHS.berezinSet
        (RKHS.mulOp TauCeti.HardySpace
          (RKHS.mem_multipliers_iff.mp hardyCoordMultiplier_mem_multipliers)) =
      Metric.ball (0 : ℂ) 1 := by
  rw [berezinRange_complexMulOp hardyCoordMultiplier_mem_multipliers]; ext z
  simp only [Set.mem_range, coe_hardyCoordMultiplier, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Positive infinite-dimensional multiplier witness: multiplication by `z ↦ z` on `H²(𝔻)` has
convex, nontrivial Berezin range `Metric.ball (0 : ℂ) 1`. -/
theorem convex_berezinRange_mulOp_hardyCoordMultiplier :
    Convex ℝ (RKHS.berezinSet
        (RKHS.mulOp TauCeti.HardySpace
          (RKHS.mem_multipliers_iff.mp hardyCoordMultiplier_mem_multipliers))) ∧
      Set.Nontrivial (RKHS.berezinSet
        (RKHS.mulOp TauCeti.HardySpace
          (RKHS.mem_multipliers_iff.mp hardyCoordMultiplier_mem_multipliers))) := by
  rw [berezinRange_mulOp_hardyCoordMultiplier]
  refine ⟨convex_ball (0 : ℂ) 1, (0 : ℂ), mem_ball_self one_pos, (1 / 2 : ℂ), ?_, by norm_num⟩
  rw [mem_ball_zero_iff]; norm_num

/-- The polynomial multiplier `z ↦ (1 + z) ^ 2 / 4` on `Metric.ball (0 : ℂ) 1` as an element of
`TauCeti.HardySpace`. -/
def hardyQuadraticMultiplier : TauCeti.HardySpace :=
  (1 / 4 : ℂ) • (TauCeti.hardyBasis 0 + (2 : ℂ) • TauCeti.hardyBasis 1 + TauCeti.hardyBasis 2)

/-- Definitional formula for `hardyQuadraticMultiplier`. -/
theorem hardyQuadraticMultiplier_def :
    hardyQuadraticMultiplier =
      (1 / 4 : ℂ) •
        (TauCeti.hardyBasis 0 + (2 : ℂ) • TauCeti.hardyBasis 1 + TauCeti.hardyBasis 2) := by
  rw [hardyQuadraticMultiplier]

/-- Holomorphic disk evaluation of `hardyQuadraticMultiplier` on `Metric.ball (0 : ℂ) 1` is
`w ↦ (1 + (w : ℂ)) ^ 2 / 4`. -/
@[simp, grind =]
theorem diskFunction_hardyQuadraticMultiplier (w : Metric.ball (0 : ℂ) 1) :
    hardyQuadraticMultiplier.diskFunction w = (1 + (w : ℂ)) ^ 2 / 4 := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  rw [hardyQuadraticMultiplier_def, TauCeti.HardySpace.diskFunction_smul,
    TauCeti.HardySpace.diskFunction_add _ _ hw, TauCeti.HardySpace.diskFunction_add _ _ hw,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis, TauCeti.HardySpace.diskFunction_hardyBasis]
  ring

/-- Evaluation of `hardyQuadraticMultiplier` on `Metric.ball (0 : ℂ) 1` is
`w ↦ (1 + (w : ℂ)) ^ 2 / 4`. -/
theorem coe_hardyQuadraticMultiplier (w : Metric.ball (0 : ℂ) 1) :
    hardyQuadraticMultiplier w = (1 + (w : ℂ)) ^ 2 / 4 := by
  rw [TauCeti.HardySpace.coe_rkhs_apply, diskFunction_hardyQuadraticMultiplier]

/-- The polynomial `hardyQuadraticMultiplier` belongs to `RKHS.multipliers TauCeti.HardySpace`. -/
theorem hardyQuadraticMultiplier_mem_multipliers :
    hardyQuadraticMultiplier ∈ RKHS.multipliers TauCeti.HardySpace := by
  rw [hardyQuadraticMultiplier_def]
  exact Submodule.smul_mem _ _ (add_mem (add_mem (TauCeti.HardySpace.hardyBasis_mem_multipliers 0)
    (Submodule.smul_mem _ _ (TauCeti.HardySpace.hardyBasis_mem_multipliers 1)))
    (TauCeti.HardySpace.hardyBasis_mem_multipliers 2))

/-- Negative infinite-dimensional multiplier witness: the multiplication operator on `H²(𝔻)` with
symbol `z ↦ (1 + z) ^ 2 / 4` does not have convex Berezin range. -/
theorem not_convex_berezinRange_mulOp_hardyQuadraticMultiplier :
    ¬ Convex ℝ (RKHS.berezinSet
      (RKHS.mulOp TauCeti.HardySpace
        (RKHS.mem_multipliers_iff.mp hardyQuadraticMultiplier_mem_multipliers))) := by
  rw [convex_berezinRange_complexMulOp_iff hardyQuadraticMultiplier_mem_multipliers]
  intro hconv
  let zPlus : ℂ := -1 / 2 + (3 / 4 : ℂ) * Complex.I
  let zMinus : ℂ := -1 / 2 - (3 / 4 : ℂ) * Complex.I
  have hzPlus_mem : zPlus ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖zPlus‖ ^ 2 < 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [zPlus]
    nlinarith [norm_nonneg zPlus]
  have hzMinus_mem : zMinus ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖zMinus‖ ^ 2 < 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [zMinus]
    nlinarith [norm_nonneg zMinus]
  have hmid := hconv ⟨⟨zPlus, hzPlus_mem⟩, rfl⟩ ⟨⟨zMinus, hzMinus_mem⟩, rfl⟩
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hvalPlus : hardyQuadraticMultiplier ⟨zPlus, hzPlus_mem⟩ =
      (-5 / 64 : ℂ) + (3 / 16 : ℂ) * Complex.I := by
    rw [coe_hardyQuadraticMultiplier]; linear_combination (9 / 64 : ℂ) * Complex.I_sq
  have hvalMinus : hardyQuadraticMultiplier ⟨zMinus, hzMinus_mem⟩ =
      (-5 / 64 : ℂ) - (3 / 16 : ℂ) * Complex.I := by
    rw [coe_hardyQuadraticMultiplier]; linear_combination (9 / 64 : ℂ) * Complex.I_sq
  have hmid_eq : (1 / 2 : ℝ) • hardyQuadraticMultiplier ⟨zPlus, hzPlus_mem⟩ +
      (1 / 2 : ℝ) • hardyQuadraticMultiplier ⟨zMinus, hzMinus_mem⟩ = (-5 / 64 : ℂ) := by
    rw [hvalPlus, hvalMinus, Complex.real_smul, Complex.real_smul]; push_cast; ring
  rw [hmid_eq] at hmid
  obtain ⟨z, hz⟩ := hmid
  rw [coe_hardyQuadraticMultiplier] at hz
  have hz_sq : (1 + (z : ℂ)) ^ 2 = (-5 / 16 : ℂ) := by linear_combination 4 * hz
  have hz_re_gt : -1 < (z : ℂ).re :=
    (abs_lt.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_lt (mem_ball_zero_iff.mp z.2))).1
  have hu_re_pos : 0 < (1 + (z : ℂ)).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hu_im_zero : (1 + (z : ℂ)).im = 0 := by
    have him0 : ((1 + (z : ℂ)) ^ 2).im = 0 := by rw [hz_sq]; simp
    have hu_im_sq : ((1 + (z : ℂ)) ^ 2).im = 2 * (1 + (z : ℂ)).re * (1 + (z : ℂ)).im := by
      simp [pow_two, Complex.mul_im]; ring
    rw [hu_im_sq] at him0; nlinarith
  have hre_nonneg : 0 ≤ ((1 + (z : ℂ)) ^ 2).re := by
    simpa [pow_two, Complex.mul_re, hu_im_zero] using sq_nonneg (1 + (z : ℂ)).re
  have hre_neg : ((1 + (z : ℂ)) ^ 2).re = -5 / 16 := by rw [hz_sq]; simp
  linarith

end HardyMultiplierWitnesses

end ComplexMultipliers

/-! ### Part 4: Unified `RKHS` Bridges for Composition Operators on `H²(𝔻)` -/

section CompositionBridges

/-- Unified `RKHS` form of the elliptic composition convexity characterization: for `‖ζ‖ = 1`,
`RKHS.berezinSet (ellipticCompositionOp hζ)` is convex over `ℝ` if and only
if `ζ = 1 ∨ ζ = -1`. -/
theorem convex_rkhsBerezinRange_ellipticCompositionOp_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Convex ℝ (RKHS.berezinSet (ellipticCompositionOp hζ)) ↔ ζ = 1 ∨ ζ = -1 := by
  rw [TauCeti.HardySpace.berezinSet_eq_berezinRange,
    convex_berezinRange_ellipticCompositionOp_iff hζ]

/-- Unified `RKHS` real-part formula for the Berezin transform of `blaschkeCompositionOp hα` at
`z : Metric.ball (0 : ℂ) 1`. -/
theorem re_rkhsBerezinTransform_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (z : Metric.ball (0 : ℂ) 1) :
    (RKHS.berezinSymbol (blaschkeCompositionOp hα) z).re =
      blaschkeBerezinConst α z *
        ((1 - ‖(z : ℂ)‖ ^ 2) * (1 - (starRingEnd ℂ α * (z : ℂ)).re) +
          2 * (starRingEnd ℂ α * (z : ℂ)).im ^ 2) := by
  rw [TauCeti.HardySpace.berezinSymbol_eq_berezinTransform,
    re_berezinTransform_blaschkeCompositionOp hα z.2]

/-- Unified `RKHS` imaginary-part formula for the Berezin transform of `blaschkeCompositionOp hα`
at `z : Metric.ball (0 : ℂ) 1`. -/
theorem im_rkhsBerezinTransform_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (z : Metric.ball (0 : ℂ) 1) :
    (RKHS.berezinSymbol (blaschkeCompositionOp hα) z).im =
      blaschkeBerezinConst α z * (starRingEnd ℂ α * (z : ℂ)).im *
        (1 + ‖(z : ℂ)‖ ^ 2 - 2 * (starRingEnd ℂ α * (z : ℂ)).re) := by
  rw [TauCeti.HardySpace.berezinSymbol_eq_berezinTransform,
    im_berezinTransform_blaschkeCompositionOp hα z.2]

/-- Unified `RKHS` conjugation closure for the Berezin range of `blaschkeCompositionOp hα`. -/
theorem conj_mem_rkhsBerezinRange_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∈ RKHS.berezinSet (blaschkeCompositionOp hα)) :
    starRingEnd ℂ w ∈ RKHS.berezinSet (blaschkeCompositionOp hα) := by
  rw [TauCeti.HardySpace.berezinSet_eq_berezinRange] at hw ⊢
  exact conj_mem_berezinRange_blaschkeCompositionOp hα hw

/-- Unified `RKHS` real-axis symmetry for the Berezin range of `blaschkeCompositionOp hα`. -/
theorem conj_image_rkhsBerezinRange_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    starRingEnd ℂ '' RKHS.berezinSet (blaschkeCompositionOp hα) =
      RKHS.berezinSet (blaschkeCompositionOp hα) := by
  rw [TauCeti.HardySpace.berezinSet_eq_berezinRange,
    conj_image_berezinRange_blaschkeCompositionOp hα]

/-- Unified `RKHS` real-part projection under convexity of the Berezin range of
`blaschkeCompositionOp hα`. -/
theorem ofReal_re_rkhsBerezinTransform_mem_blaschke
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (hconv : Convex ℝ (RKHS.berezinSet (blaschkeCompositionOp hα)))
    (z : Metric.ball (0 : ℂ) 1) :
    ((RKHS.berezinSymbol (blaschkeCompositionOp hα) z).re : ℂ) ∈
      RKHS.berezinSet (blaschkeCompositionOp hα) := by
  rw [TauCeti.HardySpace.berezinSet_eq_berezinRange] at hconv ⊢
  rw [TauCeti.HardySpace.berezinSymbol_eq_berezinTransform]
  exact ofReal_re_berezinTransform_mem_berezinRange_blaschke hα hconv z.2

/-- Unified `RKHS` form of the Blaschke composition convexity characterization: for
`α ∈ Metric.ball (0 : ℂ) 1`, `RKHS.berezinSet (blaschkeCompositionOp hα)` is
convex over `ℝ` if and only if `α = 0`. -/
theorem convex_rkhsBerezinRange_blaschkeCompositionOp_iff {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Convex ℝ (RKHS.berezinSet (blaschkeCompositionOp hα)) ↔ α = 0 := by
  rw [TauCeti.HardySpace.berezinSet_eq_berezinRange,
    convex_berezinRange_blaschkeCompositionOp_iff hα]

end CompositionBridges

end Papers.arxiv_2109_12095

end
