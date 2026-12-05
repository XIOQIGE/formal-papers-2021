module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Amp\`ere Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSplineHolder
public import PaperLib.NumericalAnalysis.Approximation.SchoenbergWhitney
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2104_11659.MongeAmpereODE

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Clamped B-Spline Collocation, Knot Averaging, and Integral Monge–Ampère Residuals

Formalizes Appendix A (Cox–de Boor B-splines, Schoenberg–Whitney spline collocation, uniform
$\mathcal{O}(h^{p+1})$ collocation error bounds, and clamped knot averaging with machine-checked
counterexample and sharp repair for the index-range shift in Equation (59)) together with
Section 4.5 (symplectic divergence reformulation of the hyperbolic Monge–Ampère equation,
rectangular control-volume boundary flux integrals, Gauss–Legendre quadrature error bounds, and
normalized residual convergence).

## Main declarations

- `Papers.arxiv_2104_11659.bspline_coxDeBoor_succ`,
  `Papers.arxiv_2104_11659.collocationCoeffs`, `Papers.arxiv_2104_11659.collocationSpline`,
  `Papers.arxiv_2104_11659.existsUnique_collocationSpline`,
  `Papers.arxiv_2104_11659.abs_sub_collocationSpline_le`: Cox–de Boor recursion bridge, unique
  interpolating B-spline collocation under the Schoenberg–Whitney conditions, and uniform
  $|g(x) - P(x)| \le C(p, \|\mathbf{A}^{-1}\|_\infty) \|g^{(p+1)}\|_{\infty, R} h^{p+1}$ error
  bound (with specializations to orders $2$, $3$, and $5$).
- `Papers.arxiv_2104_11659.counterexample_aptknt_middle_at_m`,
  `Papers.arxiv_2104_11659.clampedAvgKnots`,
  `Papers.arxiv_2104_11659.isClampedFinKnot_clampedAvgKnots`,
  `Papers.arxiv_2104_11659.clampedAvgKnots_schoenbergWhitney`,
  `Papers.arxiv_2104_11659.det_finCollocationMatrix_clampedAvgKnots_pos`,
  `Papers.arxiv_2104_11659.clampedAvgKnots_paper_example`: counterexample to the off-by-one
  branch range in Equation (59), sharp repaired clamped running-average knot constructor, proof of
  clamped Schoenberg–Whitney nonsingularity for arbitrary strictly increasing data sites, and exact
  verification of the worked example $\{1, 2, 4, 5, 7, 10\} \mapsto \{1, 1, 1, 3, 4.5, 6, 10, 10,
  10\}$.
- `Papers.arxiv_2104_11659.symplecticJVec`, `Papers.arxiv_2104_11659.symplecticJT`,
  `Papers.arxiv_2104_11659.div2D_symplecticJ_grad2D_eq_zero`,
  `Papers.arxiv_2104_11659.hma_symplectic_div_reformulations`,
  `Papers.arxiv_2104_11659.hmaFlux1`, `Papers.arxiv_2104_11659.hmaFlux2`,
  `Papers.arxiv_2104_11659.controlVolume_stokes_sum_eq_zero`,
  `Papers.arxiv_2104_11659.controlVolume_hma_integral_eq_zero`: symplectic curl-free identity,
  divergence reformulations $-f^2 = \nabla \cdot (p \mathbf{J} \nabla q)$ and
  $f^2 = \nabla \cdot (q \mathbf{J} \nabla p)$, conservative Stokes sum $I_1 + I_2 = 0$, and exact
  control-volume integral identity $I_k^N + I_k^S + I_k^W + I_k^E - \iint_{A_{i,j}} f^2 = 0$.
- `Papers.arxiv_2104_11659.gaussLegendreInterval`,
  `Papers.arxiv_2104_11659.gaussLegendreInterval_error_le`,
  `Papers.arxiv_2104_11659.gaussLegendre3_error_le`,
  `Papers.arxiv_2104_11659.normalizedCellResidual`,
  `Papers.arxiv_2104_11659.gridMaxResidual`,
  `Papers.arxiv_2104_11659.normalizedCellResidual_le_of_flux_approx`: affine-rescaled
  Gauss–Legendre quadrature, $\mathcal{O}((z_2 - z_1)^{2n+1})$ Taylor error bound, normalized
  control-volume residual $\epsilon_k(i, j)$ and grid maximum $\epsilon_k$, and order-$r$
  convergence transfer.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Appendix A (`ms.tex:3179–3283`), `\label{eqn:aptknt}`:
  `bspline_coxDeBoor_zero`, `bspline_coxDeBoor_succ`, `matrixInfNorm`, `collocationCoeffs`,
  `collocationSpline`, `existsUnique_collocationSpline`, `collocationErrorConst`,
  `abs_sub_collocationSpline_le`, `collocationSpline_error_order2`,
  `collocationSpline_error_order3`, `collocationSpline_error_order5`,
  `counterexample_aptknt_middle_at_m`, `clampedAvgKnots`, `isClampedFinKnot_clampedAvgKnots`,
  `hasInteriorMultLe_clampedAvgKnots`, `clampedAvgKnots_schoenbergWhitney`,
  `det_finCollocationMatrix_clampedAvgKnots_pos`, `clampedAvgKnots_paper_example`.
- Section 4.5 (`ms.tex:1818–1937`),
  `\label{eqn:epsilon_k}`: `symplecticJ`, `symplecticJVec`, `symplecticJT`,
  `symplecticJT_normals`, `grad2D`, `div2D`, `div2D_symplecticJ_grad2D_eq_zero`,
  `div2D_smul_vec`, `hma_symplectic_div_reformulations`, `hmaFlux1`, `hmaFlux2`,
  `hmaFlux_eq_ab`, `rectEdgeIntegralN`, `rectEdgeIntegralS`, `rectEdgeIntegralW`,
  `rectEdgeIntegralE`, `rectBoundaryFluxSum`, `rectBoundaryFluxSum_eq_double_integral`,
  `controlVolume_stokes_sum_eq_zero`, `controlVolume_hma_integral_eq_zero`,
  `gaussLegendreInterval`, `gaussLegendreInterval_eq_evalInterval`,
  `gaussLegendreInterval_error_le`, `gaussLegendre3_error_le`, `quadBoundaryFluxSum`,
  `quadAreaIntegralF2`, `normalizedCellResidual`, `gridMaxResidual`,
  `exactCellResidual_eq_zero`, `normalizedCellResidual_le_of_flux_approx`.

## Formalization Notes

- Appendix A, `\label{eqn:aptknt}` (`ms.tex:3220–3225`): in Equation (59), $n$ switches from spline
  degree to spline *order* $k = p + 1$ (as confirmed by the worked example `ms.tex:3229` with
  $n = 3$, $m = 6$), and the middle/right branch index bounds $i = n, \dots, m$ and
  $i = m + 1, \dots, m + n - 1$ (with $t_m$) are shifted by $1$: at $i = m = 6$ in the worked
  example, the printed middle branch gives $(7 + 10) / 2 = 8.5 \neq 10$. Refuted by
  `counterexample_aptknt_middle_at_m` and repaired in `clampedAvgKnots` (`i = k, \dots, m - 1` and
  `t_{m-1}` for `i = m, \dots, m + k - 1`), which reproduces $\{1, 1, 1, 3, 4.5, 6, 10, 10, 10\}$
  and satisfies clamped Schoenberg–Whitney nonsingularity (`README.md#formalization-notes`).
-/

public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2104_11659

/-! ### 1. Cox–de Boor Recursion, Spline Collocation, and Error Bounds (Appendix A) -/

/-- Base-case agreement of `BSpline.basis` with the piecewise-constant indicator $b_k^0(t)$ on
$[\xi_k, \xi_{k+1})$. -/
theorem bspline_coxDeBoor_zero (ξ : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    BSpline.basis ξ 0 k t = if ξ k ≤ t ∧ t < ξ (k + 1) then 1 else 0 :=
  BSpline.basis_zero_apply ξ k t

/-- **Cox–de Boor recursion bridge**: when $\xi_k \neq \xi_{k+p+1}$ and
$\xi_{k+1} \neq \xi_{k+p+2}$, `BSpline.basis ξ (p + 1) k t` equals
$\gamma_k^{p+1}(t) b_k^p(t) + (1 - \gamma_{k+1}^{p+1}(t)) b_{k+1}^p(t)$ with
$\gamma_k^{p+1}(t) = (t - \xi_k) / (\xi_{k+p+1} - \xi_k)$. -/
theorem bspline_coxDeBoor_succ (ξ : ℕ → ℝ) (p k : ℕ) (t : ℝ)
    (h1 : ξ (k + p + 1) ≠ ξ k) (h2 : ξ (k + p + 2) ≠ ξ (k + 1)) :
    let γ : ℕ → ℝ := fun j ↦ (t - ξ j) / (ξ (j + p + 1) - ξ j)
    BSpline.basis ξ (p + 1) k t =
      γ k * BSpline.basis ξ p k t + (1 - γ (k + 1)) * BSpline.basis ξ p (k + 1) t := by
  intro γ
  simp only [BSpline.basis_succ_apply, h1, h2, ↓reduceIte]
  have hidx : k + 1 + p + 1 = k + p + 2 := by omega
  have hden : ξ (k + p + 2) - ξ (k + 1) ≠ 0 := sub_ne_zero.mpr h2
  dsimp only [γ]
  rw [hidx]
  congr 1
  field_simp [hden]
  ring

/-- Row-sum infinity norm $\|\mathbf{M}\|_\infty = \max_i \sum_j |M_{i,j}|$ of a non-empty square
matrix $\mathbf{M} \in \mathbb{R}^{(s+1) \times (s+1)}$. -/
noncomputable def matrixInfNorm {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : Fin (s + 1), |M i j|

/-- Non-negativity of `matrixInfNorm`. -/
theorem matrixInfNorm_nonneg {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ) :
    0 ≤ matrixInfNorm M := by
  have h0 : (0 : ℝ) ≤ ∑ j : Fin (s + 1), |M 0 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact h0.trans (Finset.le_sup' (fun i ↦ ∑ j : Fin (s + 1), |M i j|) (Finset.mem_univ 0))

/-- Every row's absolute entry sum is bounded by `matrixInfNorm M`. -/
theorem row_sum_le_matrixInfNorm {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (i : Fin (s + 1)) :
    (∑ j : Fin (s + 1), |M i j|) ≤ matrixInfNorm M :=
  Finset.le_sup' (fun r ↦ ∑ j : Fin (s + 1), |M r j|) (Finset.mem_univ i)

/-- Entrywise bound $|(\mathbf{M} v)_i| \le \|\mathbf{M}\|_\infty B$ whenever $|v_j| \le B$ for all
$j$. -/
theorem abs_mulVec_le_matrixInfNorm {s : ℕ} (M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    {v : Fin (s + 1) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) (i : Fin (s + 1)) :
    |(M *ᵥ v) i| ≤ matrixInfNorm M * B := by
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin (s + 1), M i j * v j|
      ≤ ∑ j : Fin (s + 1), |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (s + 1), |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin (s + 1), |M i j| * B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin (s + 1), |M i j|) * B := (Finset.sum_mul ..).symm
    _ ≤ matrixInfNorm M * B := mul_le_mul_of_nonneg_right (row_sum_le_matrixInfNorm M i) hB0

/-- Collocation B-spline coefficients $\mathbf{c} = \mathbf{A}^{-1} \mathbf{g}$ solving
$\mathbf{A} \mathbf{c} = (g(t_j))_{j=0}^s$ for clamped knot vector `u` and sites `t`. -/
noncomputable def collocationCoeffs {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (g : ℝ → ℝ) : Fin (s + 1) → ℝ :=
  (BSpline.finCollocationMatrix u t)⁻¹ *ᵥ fun j ↦ g (t j)

/-- Interpolating clamped B-spline $P(x) = \sum_{k=0}^s c_k B_k^p(x)$ associated with `u`, `t`, and
`g`. -/
noncomputable def collocationSpline {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), collocationCoeffs u t g k * BSpline.finClampedBasis u k x

@[simp, grind =]
lemma collocationSpline_apply {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    collocationSpline u t g x =
      ∑ k : Fin (s + 1), collocationCoeffs u t g k * BSpline.finClampedBasis u k x := by rfl

/-- Interpolating clamped B-spline evaluated directly from discrete sample values
`vals : Fin (s + 1) → ℝ` at sites `t`. -/
noncomputable def collocationSplineVec {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (vals : Fin (s + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), ((BSpline.finCollocationMatrix u t)⁻¹ *ᵥ vals) k *
    BSpline.finClampedBasis u k x

@[simp, grind =]
lemma collocationSplineVec_apply {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (vals : Fin (s + 1) → ℝ) (x : ℝ) :
    collocationSplineVec u t vals x =
      ∑ k : Fin (s + 1), ((BSpline.finCollocationMatrix u t)⁻¹ *ᵥ vals) k *
        BSpline.finClampedBasis u k x := by rfl

/-- Evaluating `collocationSplineVec` on `(g (t j))` equals `collocationSpline u t g`. -/
lemma collocationSplineVec_comp {p s : ℕ} (u : Fin (s + p + 2) → ℝ)
    (t : Fin (s + 1) → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    collocationSplineVec u t (fun j ↦ g (t j)) x = collocationSpline u t g x := by rfl

/-- **Existence and uniqueness of the Schoenberg–Whitney interpolating spline**: under `1 ≤ p`,
`IsClampedFinKnot u a b`, `HasInteriorMultLe u a b p`, strictly increasing sites
`a = t_0 < ... < t_s = b`, and interior Schoenberg–Whitney interlacing `u_i < t_i < u_{i+p+1}`
(`1 ≤ i < s`), `collocationCoeffs u t g` is the unique coefficient vector solving
$\mathbf{A} \mathbf{c} = \mathbf{g}$, and `collocationSpline u t g` belongs to
`BSpline.finClampedSplineSpace u` and interpolates $g$ at all sites $t_j$. -/
theorem existsUnique_collocationSpline {p s : ℕ} {u : Fin (s + p + 2) → ℝ} {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (hp : 1 ≤ p) (hu : BSpline.IsClampedFinKnot u a b)
    (hmult : BSpline.HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + p + 1, by omega⟩)
    (g : ℝ → ℝ) :
    0 < (BSpline.finCollocationMatrix u t).det ∧
      (∃! c : Fin (s + 1) → ℝ,
        BSpline.finCollocationMatrix u t *ᵥ c = fun j ↦ g (t j)) ∧
      collocationSpline u t g ∈ BSpline.finClampedSplineSpace u ∧
      (∀ j : Fin (s + 1), collocationSpline u t g (t j) = g (t j)) := by
  let A := BSpline.finCollocationMatrix u t
  have hdet : 0 < A.det :=
    BSpline.det_finCollocationMatrix_pos_of_schoenbergWhitney hp hu hmult ht_mono ht0 hts hsw
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hc_sol : A *ᵥ collocationCoeffs u t g = fun j ↦ g (t j) := by
    dsimp only [collocationCoeffs, A]
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  refine ⟨hdet, ⟨collocationCoeffs u t g, hc_sol, fun c' hc' ↦ ?_⟩, ?_, fun j ↦ ?_⟩
  · calc
      c' = (A⁻¹ * A) *ᵥ c' := by rw [hinvA, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ c') := (Matrix.mulVec_mulVec ..).symm
      _ = collocationCoeffs u t g := by rw [hc']; rfl
  · rw [BSpline.mem_finClampedSplineSpace_iff]
    exact ⟨collocationCoeffs u t g, funext fun x ↦ by simp [collocationSpline_apply]⟩
  · have hj := congr_fun hc_sol j
    rw [collocationSpline_apply, ← hj]
    simp [A, Matrix.mulVec, dotProduct, mul_comm]

/-- Explicit collocation error constant
$C(p, M) = (1 + M) \frac{\mathrm{dualL1Const}(p, p + 1)}{p!} (p + 1)^{p + 1}$ depending solely on
the spline degree $p$ and inverse collocation norm $M = \|\mathbf{A}^{-1}\|_\infty$. -/
noncomputable def collocationErrorConst (p : ℕ) (invNorm : ℝ) : ℝ :=
  (1 + invNorm) * (BSpline.dualL1Const p ((p + 1 : ℕ) : ℝ) / (p.factorial : ℝ)) *
    ((p + 1 : ℕ) : ℝ) ^ (p + 1)

/-- Strict positivity of `collocationErrorConst p invNorm` whenever `0 ≤ invNorm`. -/
theorem collocationErrorConst_pos (p : ℕ) {invNorm : ℝ} (hM : 0 ≤ invNorm) :
    0 < collocationErrorConst p invNorm := by
  rw [collocationErrorConst]
  have hd : 0 < BSpline.dualL1Const p ((p + 1 : ℕ) : ℝ) :=
    BSpline.dualL1Const_pos p (by positivity)
  have h1 : 0 < 1 + invNorm := by linarith
  exact mul_pos (mul_pos h1 (div_pos hd (by positivity))) (by positivity)

/-- **Uniform $\mathcal{O}(h^{p+1})$ B-spline collocation error bound**: under the clamped
Schoenberg–Whitney hypotheses with knot step $u_{q+1} - u_q \le h$ and any
$g \in C^{p+1}(\mathbb{R})$ satisfying $|g^{(p+1)}(x)| \le G_{\max}$ on $R = [a, b]$, the
collocation spline $P = \mathrm{collocationSpline}\, u\, t\, g$ satisfies
$|g(x) - P(x)| \le C(p, \|\mathbf{A}^{-1}\|_\infty) G_{\max} h^{p+1}$ for all $x \in [a, b]$. -/
theorem abs_sub_collocationSpline_le {p s : ℕ} {u : Fin (s + p + 2) → ℝ} {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (hp : 1 ≤ p) (hu : BSpline.IsClampedFinKnot u a b)
    (hmult : BSpline.HasInteriorMultLe u a b p) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + p + 1, by omega⟩)
    {h G_max : ℝ} (hh0 : 0 ≤ h) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + p + 1),
      u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ h)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (p + 1 : ℕ) g)
    (hG : ∀ x ∈ Set.Icc a b, |iteratedDeriv (p + 1) g x| ≤ G_max)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let A := BSpline.finCollocationMatrix u t
    |g x - collocationSpline u t g x| ≤
      collocationErrorConst p (matrixInfNorm A⁻¹) * G_max * h ^ (p + 1) := by
  intro A
  let kseq : ℕ → ℝ := BSpline.extendFinSeq u
  have hk_mono : Monotone kseq := BSpline.monotone_extendFinSeq_iff.mpr hu.monotone
  have hps : p ≤ s := hu.le_degree
  have hab : a < b := hu.lt_endpoints
  have hkp : kseq p = a := by
    have hlt : p < s + p + 2 := by omega
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt]
    exact hu.left_eq le_rfl
  have hks1 : kseq (s + 1) = b := by
    have hlt : s + 1 < s + p + 2 := by omega
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt]
    exact hu.right_eq le_rfl
  have hks : kseq s < kseq (s + 1) := by
    have hlt : s < s + p + 2 := by omega
    rw [hks1]
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt]
    exact hu.last_interior_lt
  have hleft : ∀ j ≤ p, kseq j = kseq p := fun j hj ↦ by
    have hlt : j < s + p + 2 := by omega
    rw [hkp]
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt]
    exact hu.left_eq hj
  have hright : ∀ j, s + 1 ≤ j → j ≤ s + p + 1 → kseq j = kseq (s + 1) := fun j hj1 hj2 ↦ by
    have hlt : j < s + p + 2 := by omega
    rw [hks1]
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt]
    exact hu.right_eq hj1
  have hstep_k : ∀ q < s + p + 1, kseq (q + 1) - kseq q ≤ h := fun q hq ↦ by
    have hlt1 : q + 1 < s + p + 2 := by omega
    have hlt0 : q < s + p + 2 := by omega
    dsimp only [kseq]
    rw [BSpline.extendFinSeq_of_lt u hlt1, BSpline.extendFinSeq_of_lt u hlt0]
    exact hstep ⟨q, hq⟩
  have hholder : BSpline.HasHolderSmoothDerivOn g (kseq p) (kseq (s + 1)) p 1 G_max := by
    rw [hkp, hks1]
    have hh1 := BSpline.HasHolderSmoothDerivOn.of_contDiff hab hg hG0 hG zero_lt_one le_rfl
    simpa [sub_self, Real.rpow_zero, mul_one] using hh1
  set E_Q : ℝ := (BSpline.dualL1Const p ((p + 1 : ℕ) : ℝ) / (p.factorial : ℝ)) * G_max *
    (((p + 1 : ℕ) : ℝ) * h) ^ (p + 1)
  have hEQ_nn : 0 ≤ E_Q := by
    have hd := (BSpline.dualL1Const_pos p (by positivity : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ))).le
    exact mul_nonneg (mul_nonneg (div_nonneg hd (by positivity)) hG0) (by positivity)
  have hquasi_bound : ∀ y ∈ Set.Icc a b, |g y - BSpline.quasiInterp kseq p s g y| ≤ E_Q := by
    intro y hy
    have h1 := BSpline.abs_sub_quasiInterp_le_of_step_le hk_mono le_rfl hps hks hleft hright
      hh0 hstep_k hholder (by rwa [hkp, hks1])
    have hexp : (((p + 1 : ℕ) : ℝ) * h) ^ ((p : ℝ) + 1) =
        (((p + 1 : ℕ) : ℝ) * h) ^ (p + 1) := by
      exact_mod_cast Real.rpow_natCast (((p + 1 : ℕ) : ℝ) * h) (p + 1)
    rwa [hexp] at h1
  -- Express `Q` in `finClampedBasis u` and invert `A`:
  let qCoeff : Fin (s + 1) → ℝ := fun k ↦ BSpline.quasiInterpCoeff kseq p k.1 g
  have hQ_eq : ∀ y : ℝ, BSpline.quasiInterp kseq p s g y =
      ∑ k : Fin (s + 1), qCoeff k * BSpline.finClampedBasis u k y := fun y ↦ by
    rw [BSpline.quasiInterp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [BSpline.finClampedBasis_def]
  have hdet : 0 < A.det :=
    BSpline.det_finCollocationMatrix_pos_of_schoenbergWhitney hp hu hmult ht_mono ht0 hts hsw
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet.ne')
  have hAq : A *ᵥ qCoeff = fun j ↦ BSpline.quasiInterp kseq p s g (t j) := by
    ext j
    rw [hQ_eq (t j), Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [A, mul_comm]
  have hq_inv : qCoeff = A⁻¹ *ᵥ fun j ↦ BSpline.quasiInterp kseq p s g (t j) := by
    rw [← hAq, Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec]
  have hcdiff : collocationCoeffs u t g - qCoeff =
      A⁻¹ *ᵥ fun j ↦ g (t j) - BSpline.quasiInterp kseq p s g (t j) := by
    ext k
    have hk_sub := congr_fun (Matrix.mulVec_sub A⁻¹ (fun j ↦ g (t j))
      (fun j ↦ BSpline.quasiInterp kseq p s g (t j))) k
    dsimp only [collocationCoeffs]
    rw [hq_inv]
    exact hk_sub.symm
  have ht_mem : ∀ j : Fin (s + 1), t j ∈ Set.Icc a b := fun j ↦
    ⟨ht0 ▸ ht_mono.monotone (Fin.zero_le j), hts ▸ ht_mono.monotone (Fin.le_last j)⟩
  have hcoeff_bound : ∀ k : Fin (s + 1),
      |collocationCoeffs u t g k - qCoeff k| ≤ matrixInfNorm A⁻¹ * E_Q := fun k ↦ by
    have hk_eq := congr_fun hcdiff k
    rw [Pi.sub_apply] at hk_eq
    rw [hk_eq]
    exact abs_mulVec_le_matrixInfNorm A⁻¹ hEQ_nn (fun j ↦ hquasi_bound (t j) (ht_mem j)) k
  have hPQ_bound : |BSpline.quasiInterp kseq p s g x - collocationSpline u t g x| ≤
      matrixInfNorm A⁻¹ * E_Q := by
    rw [hQ_eq x, collocationSpline_apply, ← Finset.sum_sub_distrib]
    calc
      |∑ k : Fin (s + 1), (qCoeff k * BSpline.finClampedBasis u k x -
          collocationCoeffs u t g k * BSpline.finClampedBasis u k x)|
        ≤ ∑ k : Fin (s + 1), |(qCoeff k - collocationCoeffs u t g k) *
            BSpline.finClampedBasis u k x| := by
            simp_rw [← sub_mul]
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (s + 1), |collocationCoeffs u t g k - qCoeff k| *
            BSpline.finClampedBasis u k x := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (BSpline.finClampedBasis_nonneg hu k x)]
      _ ≤ ∑ k : Fin (s + 1), (matrixInfNorm A⁻¹ * E_Q) * BSpline.finClampedBasis u k x :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hcoeff_bound k) (BSpline.finClampedBasis_nonneg hu k x)
      _ = matrixInfNorm A⁻¹ * E_Q := by
            rw [← Finset.mul_sum, BSpline.sum_finClampedBasis_eq_one hu hx, mul_one]
  calc
    |g x - collocationSpline u t g x|
      = |(g x - BSpline.quasiInterp kseq p s g x) +
          (BSpline.quasiInterp kseq p s g x - collocationSpline u t g x)| := by ring_nf
    _ ≤ |g x - BSpline.quasiInterp kseq p s g x| +
          |BSpline.quasiInterp kseq p s g x - collocationSpline u t g x| := abs_add_le _ _
    _ ≤ E_Q + matrixInfNorm A⁻¹ * E_Q := add_le_add (hquasi_bound x hx) hPQ_bound
    _ = collocationErrorConst p (matrixInfNorm A⁻¹) * G_max * h ^ (p + 1) := by
          dsimp only [E_Q, collocationErrorConst]
          rw [mul_pow]
          ring

/-- Specialization of `abs_sub_collocationSpline_le` to splines of order $2$ (linear B-splines,
$p = 1$, error $\mathcal{O}(h^2)$) used with the forward Euler scheme. -/
theorem collocationSpline_error_order2 {s : ℕ} {u : Fin (s + 1 + 2) → ℝ} {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (hu : BSpline.IsClampedFinKnot (p := 1) u a b)
    (hmult : BSpline.HasInteriorMultLe u a b 1) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + 2, by omega⟩)
    {h G_max : ℝ} (hh0 : 0 ≤ h) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + 2), u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ h)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g)
    (hG : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 g x| ≤ G_max)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - collocationSpline u t g x| ≤
      collocationErrorConst 1 (matrixInfNorm (BSpline.finCollocationMatrix u t)⁻¹) *
        G_max * h ^ 2 :=
  abs_sub_collocationSpline_le (p := 1) le_rfl hu hmult ht_mono ht0 hts hsw hh0 hG0 hstep hg hG hx

/-- Specialization of `abs_sub_collocationSpline_le` to splines of order $3$ (quadratic B-splines,
$p = 2$, error $\mathcal{O}(h^3)$) used with the modified Euler scheme. -/
theorem collocationSpline_error_order3 {s : ℕ} {u : Fin (s + 2 + 2) → ℝ} {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (hu : BSpline.IsClampedFinKnot (p := 2) u a b)
    (hmult : BSpline.HasInteriorMultLe u a b 2) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + 3, by omega⟩)
    {h G_max : ℝ} (hh0 : 0 ≤ h) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + 3), u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ h)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (3 : ℕ) g)
    (hG : ∀ x ∈ Set.Icc a b, |iteratedDeriv 3 g x| ≤ G_max)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - collocationSpline u t g x| ≤
      collocationErrorConst 2 (matrixInfNorm (BSpline.finCollocationMatrix u t)⁻¹) *
        G_max * h ^ 3 :=
  abs_sub_collocationSpline_le (p := 2) (by decide) hu hmult ht_mono ht0 hts hsw hh0 hG0 hstep
    hg hG hx

/-- Specialization of `abs_sub_collocationSpline_le` to splines of order $5$ (quartic B-splines,
$p = 4$, error $\mathcal{O}(h^5)$) used with classic RK4 and residual flux interpolation. -/
theorem collocationSpline_error_order5 {s : ℕ} {u : Fin (s + 4 + 2) → ℝ} {a b : ℝ}
    {t : Fin (s + 1) → ℝ} (hu : BSpline.IsClampedFinKnot (p := 4) u a b)
    (hmult : BSpline.HasInteriorMultLe u a b 4) (ht_mono : StrictMono t)
    (ht0 : t 0 = a) (hts : t (Fin.last s) = b)
    (hsw : ∀ i : Fin (s + 1), 1 ≤ i.1 → i.1 < s →
      u ⟨i.1, by omega⟩ < t i ∧ t i < u ⟨i.1 + 5, by omega⟩)
    {h G_max : ℝ} (hh0 : 0 ≤ h) (hG0 : 0 ≤ G_max)
    (hstep : ∀ q : Fin (s + 5), u ⟨q.1 + 1, by omega⟩ - u ⟨q.1, by omega⟩ ≤ h)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (5 : ℕ) g)
    (hG : ∀ x ∈ Set.Icc a b, |iteratedDeriv 5 g x| ≤ G_max)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x - collocationSpline u t g x| ≤
      collocationErrorConst 4 (matrixInfNorm (BSpline.finCollocationMatrix u t)⁻¹) *
        G_max * h ^ 5 :=
  abs_sub_collocationSpline_le (p := 4) (by decide) hu hmult ht_mono ht0 hts hsw hh0 hG0 hstep
    hg hG hx

/-! ### 2. Clamped Knot Averaging (`aptknt`): Counterexample, Repair, and Worked Example -/

/-- **Counterexample to the literal $i = m$ middle-branch range in Equation (59)**: for the
worked example $t = (1, 2, 4, 5, 7, 10)$ ($m = 6$, spline order $n = 3$), evaluating the printed
middle formula $\frac{1}{n - 1} \sum_{j=1}^{n-1} t_{i - n + j}$ at $i = m = 6$ produces
$(7 + 10) / 2 = 17 / 2 = 8.5 \neq 10$, disagreeing with the required clamped knot $\xi_6 = 10$
stated on `ms.tex:3229`. -/
theorem counterexample_aptknt_middle_at_m :
    let t : Fin 6 → ℝ := ![1, 2, 4, 5, 7, 10]
    StrictMono t ∧
      (1 / ((3 : ℝ) - 1)) * (t ⟨6 - 3 + 1, by decide⟩ + t ⟨6 - 3 + 2, by decide⟩) = 17 / 2 ∧
      (1 / ((3 : ℝ) - 1)) * (t ⟨6 - 3 + 1, by decide⟩ + t ⟨6 - 3 + 2, by decide⟩) ≠ t 5 := by
  intro t
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ <;> norm_num,
    by norm_num [t], by norm_num [t]⟩

/-- **Sharp repaired clamped running-average knot sequence** (`aptknt`, spline degree $p \ge 1$,
order $k = p + 1$, $m = s + 1$ sites $t_0, \dots, t_s$):
- $\xi_i = t_0$ for $0 \le i \le p$,
- $\xi_i = \frac{1}{p} \sum_{j=0}^{p-1} t_{i - p + j}$ for $p + 1 \le i \le s$,
- $\xi_i = t_s$ for $s + 1 \le i \le s + p + 1$. -/
noncomputable def clampedAvgKnots (p : ℕ) {s : ℕ} (t : Fin (s + 1) → ℝ)
    (i : Fin (s + p + 2)) : ℝ :=
  if hi_lo : i.1 ≤ p then t 0
  else if hi_mid : i.1 ≤ s then
    (1 / (p : ℝ)) * ∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩
  else t (Fin.last s)

/-- Exact reproduction of the worked example in Appendix A (`ms.tex:3229`): for
$t = \{1, 2, 4, 5, 7, 10\}$ ($s = 5$, $m = 6$) and spline order $k = 3$ (degree $p = 2$),
`clampedAvgKnots 2 t` equals `![1, 1, 1, 3, 9 / 2, 6, 10, 10, 10]`. -/
theorem clampedAvgKnots_paper_example :
    clampedAvgKnots 2 (![1, 2, 4, 5, 7, 10] : Fin 6 → ℝ) =
      ![1, 1, 1, 3, 9 / 2, 6, 10, 10, 10] := by
  ext i
  fin_cases i <;>
    simp [clampedAvgKnots, Fin.sum_univ_two, Fin.last] <;>
    norm_num

private lemma clampedAvgKnots_interior_strictMono {p s : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t)
    {i₁ i₂ : Fin (s + p + 2)} (h1_lo : p + 1 ≤ i₁.1) (h12 : i₁ < i₂) (h2_hi : i₂.1 ≤ s) :
    clampedAvgKnots p t i₁ < clampedAvgKnots p t i₂ := by
  have hi1_not : ¬ i₁.1 ≤ p := by omega
  have hi1_mid : i₁.1 ≤ s := le_trans (Fin.le_def.mp h12.le) h2_hi
  have hi2_not : ¬ i₂.1 ≤ p := by have := Fin.lt_def.mp h12; omega
  simp only [clampedAvgKnots, hi1_not, hi1_mid, hi2_not, h2_hi, ↓reduceDIte]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hnonempty : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum_of_nonempty hnonempty fun j _ ↦
    ht (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp h12; omega))

/-- For `1 ≤ p ≤ s` and `StrictMono t`, `clampedAvgKnots p t` is a valid `(p + 1)`-clamped knot
vector on `[t 0, t (Fin.last s)]`. -/
theorem isClampedFinKnot_clampedAvgKnots {p s : ℕ} (hp : 1 ≤ p) (hps : p ≤ s)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t) :
    BSpline.IsClampedFinKnot (clampedAvgKnots p t) (t 0) (t (Fin.last s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hmid_bounds : ∀ i : Fin (s + p + 2), p + 1 ≤ i.1 → i.1 ≤ s →
      t 0 < clampedAvgKnots p t i ∧ clampedAvgKnots p t i < t (Fin.last s) := by
    intro i hi1 hi2
    have hnot : ¬ i.1 ≤ p := by omega
    simp only [clampedAvgKnots, hnot, hi2, ↓reduceDIte]
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨?_, ?_⟩
    · have hsum_gt : (p : ℝ) * t 0 < ∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩ := by
        calc
          (p : ℝ) * t 0 = ∑ _j : Fin p, t 0 := by simp
          _ < ∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩ :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
                ht (Fin.lt_def.mpr (by dsimp; omega))
      calc
        t 0 = (1 / (p : ℝ)) * ((p : ℝ) * t 0) := by field_simp [hp_ne]
        _ < (1 / (p : ℝ)) * ∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩ :=
            mul_lt_mul_of_pos_left hsum_gt (by positivity)
    · have hsum_lt : (∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩) <
          (p : ℝ) * t (Fin.last s) := by
        calc
          (∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩) < ∑ _j : Fin p, t (Fin.last s) :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
                ht (Fin.lt_def.mpr (by dsimp [Fin.last]; omega))
          _ = (p : ℝ) * t (Fin.last s) := by simp
      calc
        (1 / (p : ℝ)) * ∑ j : Fin p, t ⟨i.1 - p + j.1, by omega⟩
          < (1 / (p : ℝ)) * ((p : ℝ) * t (Fin.last s)) :=
            mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = t (Fin.last s) := by field_simp [hp_ne]
  have h0_lt_last : t 0 < t (Fin.last s) :=
    ht (Fin.lt_def.mpr (by dsimp [Fin.last]; omega))
  refine ⟨?_, fun k hk ↦ by simp [clampedAvgKnots, hk], ?_, ?_, fun k hk ↦ ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hi_lo : i.1 ≤ p
      · have hval_i : clampedAvgKnots p t i = t 0 := by simp [clampedAvgKnots, hi_lo]
        rw [hval_i]
        by_cases hj_lo : j.1 ≤ p
        · simp [clampedAvgKnots, hj_lo]
        · by_cases hj_mid : j.1 ≤ s
          · exact (hmid_bounds j (by omega) hj_mid).1.le
          · simp [clampedAvgKnots, hj_lo, hj_mid, h0_lt_last.le]
      · by_cases hi_mid : i.1 ≤ s
        · by_cases hj_mid : j.1 ≤ s
          · exact (clampedAvgKnots_interior_strictMono hp ht (by omega) hlt hj_mid).le
          · have hj_not_lo : ¬ j.1 ≤ p := by have := Fin.lt_def.mp hlt; omega
            have hval_j : clampedAvgKnots p t j = t (Fin.last s) := by
              simp [clampedAvgKnots, hj_not_lo, hj_mid]
            rw [hval_j]
            exact (hmid_bounds i (by omega) hi_mid).2.le
        · have hj_not_lo : ¬ j.1 ≤ p := by have := Fin.lt_def.mp hlt; omega
          have hj_not_mid : ¬ j.1 ≤ s := by have := Fin.lt_def.mp hlt; omega
          simp [clampedAvgKnots, hi_lo, hi_mid, hj_not_lo, hj_not_mid]
  · by_cases hp1_mid : p + 1 ≤ s
    · exact (hmid_bounds ⟨p + 1, by omega⟩ le_rfl hp1_mid).1
    · have hps_eq : p = s := by omega
      subst hps_eq
      simp [clampedAvgKnots, h0_lt_last]
  · by_cases hs_lo : s ≤ p
    · have hps_eq : p = s := by omega
      subst hps_eq
      simp [clampedAvgKnots, h0_lt_last]
    · have hs_gt : p + 1 ≤ s := by omega
      exact (hmid_bounds ⟨s, by omega⟩ hs_gt le_rfl).2
  · have hk_not_lo : ¬ k.1 ≤ p := by omega
    have hk_not_mid : ¬ k.1 ≤ s := by omega
    simp [clampedAvgKnots, hk_not_lo, hk_not_mid]

/-- Every interior knot of `clampedAvgKnots p t` is simple (multiplicity $\le 1 \le p$). -/
theorem hasInteriorMultLe_clampedAvgKnots {p s : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t) :
    BSpline.HasInteriorMultLe (clampedAvgKnots p t) (t 0) (t (Fin.last s)) p := by
  intro τ hτ
  rw [BSpline.finKnotMult_apply]
  have hcard_le_one :
      ((Finset.univ.filter fun k : Fin (s + p + 2) ↦ clampedAvgKnots p t k = τ).card) ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    have heq₁ := (Finset.mem_filter.mp hk₁).2
    have heq₂ := (Finset.mem_filter.mp hk₂).2
    have hk_mid : ∀ k : Fin (s + p + 2), clampedAvgKnots p t k = τ →
        p + 1 ≤ k.1 ∧ k.1 ≤ s := fun k heq ↦ by
      by_contra hnot
      by_cases hlo : k.1 ≤ p
      · simp [clampedAvgKnots, hlo] at heq
        linarith [hτ.1]
      · have hgt : ¬ k.1 ≤ s := by omega
        simp [clampedAvgKnots, hlo, hgt] at heq
        linarith [hτ.2]
    obtain ⟨h1_lo, h1_hi⟩ := hk_mid k₁ heq₁
    obtain ⟨h2_lo, h2_hi⟩ := hk_mid k₂ heq₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have := clampedAvgKnots_interior_strictMono hp ht h1_lo hlt h2_hi
      linarith
    · rfl
    · exfalso
      have := clampedAvgKnots_interior_strictMono hp ht h2_lo hgt h1_hi
      linarith
  exact hcard_le_one.trans hp

/-- **Strict interior Schoenberg–Whitney interlacing of `clampedAvgKnots`**: for `1 ≤ p`,
`StrictMono t`, and any interior index `1 ≤ r < s`,
`clampedAvgKnots p t r < t r ∧ t r < clampedAvgKnots p t (r + p + 1)`. -/
theorem clampedAvgKnots_schoenbergWhitney {p s : ℕ} (hp : 1 ≤ p)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t)
    (r : Fin (s + 1)) (hr1 : 1 ≤ r.1) (hrs : r.1 < s) :
    clampedAvgKnots p t ⟨r.1, by omega⟩ < t r ∧
      t r < clampedAvgKnots p t ⟨r.1 + p + 1, by omega⟩ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_⟩
  · by_cases hr_lo : r.1 ≤ p
    · simp only [clampedAvgKnots, hr_lo, ↓reduceDIte]
      exact ht (Fin.lt_def.mpr (by dsimp; omega))
    · have hr_mid : r.1 ≤ s := hrs.le
      simp only [clampedAvgKnots, hr_lo, hr_mid, ↓reduceDIte]
      have hsum_lt : (∑ j : Fin p, t ⟨r.1 - p + j.1, by omega⟩) < (p : ℝ) * t r := by
        calc
          (∑ j : Fin p, t ⟨r.1 - p + j.1, by omega⟩) < ∑ _j : Fin p, t r :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
                ht (Fin.lt_def.mpr (by dsimp; omega))
          _ = (p : ℝ) * t r := by simp
      calc
        (1 / (p : ℝ)) * ∑ j : Fin p, t ⟨r.1 - p + j.1, by omega⟩
          < (1 / (p : ℝ)) * ((p : ℝ) * t r) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = t r := by field_simp [hp_ne]
  · have hnot_lo : ¬ (r.1 + p + 1 ≤ p) := by omega
    by_cases hmid : r.1 + p + 1 ≤ s
    · simp only [clampedAvgKnots, hnot_lo, hmid, ↓reduceDIte]
      have hsum_gt : (p : ℝ) * t r <
          ∑ j : Fin p, t ⟨r.1 + p + 1 - p + j.1, by omega⟩ := by
        calc
          (p : ℝ) * t r = ∑ _j : Fin p, t r := by simp
          _ < ∑ j : Fin p, t ⟨r.1 + p + 1 - p + j.1, by omega⟩ :=
              Finset.sum_lt_sum_of_nonempty hne fun j _ ↦
                ht (Fin.lt_def.mpr (by dsimp; omega))
      calc
        t r = (1 / (p : ℝ)) * ((p : ℝ) * t r) := by field_simp [hp_ne]
        _ < (1 / (p : ℝ)) * ∑ j : Fin p, t ⟨r.1 + p + 1 - p + j.1, by omega⟩ :=
            mul_lt_mul_of_pos_left hsum_gt (by positivity)
    · simp only [clampedAvgKnots, hnot_lo, hmid, ↓reduceDIte]
      exact ht (Fin.lt_def.mpr (by dsimp [Fin.last]; omega))

/-- **Collocation nonsingularity of `clampedAvgKnots`**: for any `1 ≤ p ≤ s` and strictly
increasing data sites `t : Fin (s + 1) → ℝ`, the collocation matrix
`BSpline.finCollocationMatrix (clampedAvgKnots p t) t` has strictly positive determinant and is
invertible (`IsUnit`). -/
theorem det_finCollocationMatrix_clampedAvgKnots_pos {p s : ℕ} (hp : 1 ≤ p) (hps : p ≤ s)
    {t : Fin (s + 1) → ℝ} (ht : StrictMono t) :
    0 < (BSpline.finCollocationMatrix (clampedAvgKnots p t) t).det ∧
      IsUnit (BSpline.finCollocationMatrix (clampedAvgKnots p t) t) := by
  have hu := isClampedFinKnot_clampedAvgKnots hp hps ht
  have hmult := hasInteriorMultLe_clampedAvgKnots hp ht
  have hsw := clampedAvgKnots_schoenbergWhitney hp ht
  have hpos := BSpline.det_finCollocationMatrix_pos_of_schoenbergWhitney hp hu hmult ht rfl rfl hsw
  exact ⟨hpos, (BSpline.finCollocationMatrix (clampedAvgKnots p t) t).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hpos.ne')⟩

/-! ### 3. Symplectic Divergence and Rectangular Control-Volume Residuals (Section 4.5) -/

/-- The $2 \times 2$ symplectic matrix $\mathbf{J} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$.
-/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Action $\mathbf{J} v = (v_2, -v_1)$ on planar vectors $v \in \mathbb{R}^2$. -/
def symplecticJVec (v : ℝ × ℝ) : ℝ × ℝ := (v.2, -v.1)

/-- Transpose action $\mathbf{J}^T v = (-v_2, v_1)$ mapping outward unit normals $\hat{\mathbf{n}}$
to counterclockwise unit tangents $\hat{\pmb{\tau}}$. -/
def symplecticJT (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

@[simp, grind =] lemma symplecticJVec_apply (v : ℝ × ℝ) : symplecticJVec v = (v.2, -v.1) := by rfl
@[simp, grind =] lemma symplecticJT_apply (v : ℝ × ℝ) : symplecticJT v = (-v.2, v.1) := by rfl

/-- Counterclockwise unit tangents $\hat{\pmb{\tau}} = \mathbf{J}^T \hat{\mathbf{n}}$ on the West,
South, East, and North edges (Figure 5, `ms.tex:1916–1920`), plus the adjoint identity
$(\mathbf{J} v) \cdot n = v \cdot (\mathbf{J}^T n)$. -/
theorem symplecticJT_normals (v n : ℝ × ℝ) :
    dot2D (symplecticJVec v) n = dot2D v (symplecticJT n) ∧
      symplecticJT normalWest = (0, -1) ∧
      symplecticJT normalSouth = (1, 0) ∧
      symplecticJT normalEast = (0, 1) ∧
      symplecticJT normalNorth = (-1, 0) := by
  refine ⟨by simp [dot2D_apply]; ring, ?_, ?_, ?_, ?_⟩ <;>
    simp [symplecticJT_apply, normalWest_eq, normalSouth_eq, normalEast_eq, normalNorth_eq]

/-- Planar gradient $\nabla \phi = (\phi_x, \phi_y)$. -/
noncomputable def grad2D (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (partialX φ z, partialY φ z)

/-- Planar divergence $\nabla \cdot \mathbf{P} = P_{1,x} + P_{2,y}$. -/
noncomputable def div2D (P : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  partialX (fun q ↦ (P q).1) z + partialY (fun q ↦ (P q).2) z

@[simp, grind =]
lemma grad2D_apply (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    grad2D φ z = (partialX φ z, partialY φ z) := by rfl

@[simp, grind =]
lemma div2D_apply (P : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    div2D P z = partialX (fun q ↦ (P q).1) z + partialY (fun q ↦ (P q).2) z := by rfl

/-- Symplectic curl-free identity $\nabla \cdot (\mathbf{J} \nabla \phi) = 0$ for any $C^2$ scalar
function $\phi$ at $z$. -/
theorem div2D_symplecticJ_grad2D_eq_zero {φ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    div2D (fun q ↦ symplecticJVec (grad2D φ q)) z = 0 := by
  rcases z with ⟨x, y⟩
  rw [div2D_apply]
  simp only [symplecticJVec_apply, grad2D_apply]
  have hneg : deriv (fun s ↦ -partialX φ (x, s)) y = -deriv (fun s ↦ partialX φ (x, s)) y :=
    deriv.neg
  rw [partialY_apply (fun q ↦ -partialX φ q), hneg, ← partialY_apply,
    ← partialYX_apply, ← partialXY_apply, partialXY_eq_partialYX hφ]
  ring

/-- Product rule $\nabla \cdot (\phi \mathbf{P}) = \phi \nabla \cdot \mathbf{P} + \mathbf{P} \cdot
\nabla \phi$. -/
theorem div2D_smul_vec {φ : ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ z)
    (hP1 : DifferentiableAt ℝ (fun q ↦ (P q).1) z)
    (hP2 : DifferentiableAt ℝ (fun q ↦ (P q).2) z) :
    div2D (fun q ↦ (φ q * (P q).1, φ q * (P q).2)) z =
      φ z * div2D P z + dot2D (P z) (grad2D φ z) := by
  rcases z with ⟨x, y⟩
  have hφx : HasDerivAt (fun s ↦ φ (s, y)) (partialX φ (x, y)) x := by
    rw [partialX_eq_fderiv hφ]; exact hasDerivAt_sectionX hφ.hasFDerivAt
  have hφy : HasDerivAt (fun s ↦ φ (x, s)) (partialY φ (x, y)) y := by
    rw [partialY_eq_fderiv hφ]; exact hasDerivAt_sectionY hφ.hasFDerivAt
  have hP1x : HasDerivAt (fun s ↦ (P (s, y)).1) (partialX (fun q ↦ (P q).1) (x, y)) x := by
    rw [partialX_eq_fderiv hP1]; exact hasDerivAt_sectionX hP1.hasFDerivAt
  have hP2y : HasDerivAt (fun s ↦ (P (x, s)).2) (partialY (fun q ↦ (P q).2) (x, y)) y := by
    rw [partialY_eq_fderiv hP2]; exact hasDerivAt_sectionY hP2.hasFDerivAt
  have hm1 : HasDerivAt (fun s ↦ φ (s, y) * (P (s, y)).1) _ x := hφx.mul hP1x
  have hm2 : HasDerivAt (fun s ↦ φ (x, s) * (P (x, s)).2) _ y := hφy.mul hP2y
  rw [div2D_apply, partialX_apply, hm1.deriv, partialY_apply, hm2.deriv, div2D_apply,
    grad2D_apply, dot2D_apply]
  ring

/-- **Symplectic divergence reformulations of the Monge–Ampère operator** (`ms.tex:1826–1830`):
for any $C^3$ function $u$ at $z$ (with $p = u_x$, $q = u_y$),
$\nabla \cdot (p \mathbf{J} \nabla q) = u_{xx} u_{yy} - u_{xy}^2$ and
$\nabla \cdot (q \mathbf{J} \nabla p) = -(u_{xx} u_{yy} - u_{xy}^2)$, so $u$ solves
$u_{xx} u_{yy} - u_{xy}^2 + f^2 = 0$ at $z$ iff $\nabla \cdot (p \mathbf{J} \nabla q) = -f(z)^2$
and iff $\nabla \cdot (q \mathbf{J} \nabla p) = f(z)^2$. -/
theorem hma_symplectic_div_reformulations {u f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 u z) :
    let p := partialX u
    let q := partialY u
    let PJq : ℝ × ℝ → ℝ × ℝ := fun w ↦
      (p w * (symplecticJVec (grad2D q w)).1, p w * (symplecticJVec (grad2D q w)).2)
    let QJp : ℝ × ℝ → ℝ × ℝ := fun w ↦
      (q w * (symplecticJVec (grad2D p w)).1, q w * (symplecticJVec (grad2D p w)).2)
    div2D PJq z = mongeAmpereDet u z ∧
      div2D QJp z = -mongeAmpereDet u z ∧
      (mongeAmpereDet u z + f z ^ 2 = 0 ↔ div2D PJq z = -f z ^ 2) ∧
      (mongeAmpereDet u z + f z ^ 2 = 0 ↔ div2D QJp z = f z ^ 2) := by
  intro p q PJq QJp
  have hp2 : ContDiffAt ℝ 2 p z := contDiffAt_partialX (n := 2) hu
  have hq2 : ContDiffAt ℝ 2 q z := contDiffAt_partialY (n := 2) hu
  have hp1 : DifferentiableAt ℝ p z := hp2.differentiableAt two_ne_zero
  have hq1 : DifferentiableAt ℝ q z := hq2.differentiableAt two_ne_zero
  have hqx1 : DifferentiableAt ℝ (partialX q) z :=
    (contDiffAt_partialX (n := 1) hq2).differentiableAt one_ne_zero
  have hqy1 : DifferentiableAt ℝ (partialY q) z :=
    (contDiffAt_partialY (n := 1) hq2).differentiableAt one_ne_zero
  have hpx1 : DifferentiableAt ℝ (partialX p) z :=
    (contDiffAt_partialX (n := 1) hp2).differentiableAt one_ne_zero
  have hpy1 : DifferentiableAt ℝ (partialY p) z :=
    (contDiffAt_partialY (n := 1) hp2).differentiableAt one_ne_zero
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by decide)
  have hdiv1 : div2D PJq z = mongeAmpereDet u z := by
    rw [div2D_smul_vec hp1 hqy1 hqx1.neg, div2D_symplecticJ_grad2D_eq_zero hq2, mul_zero,
      zero_add]
    simp only [symplecticJVec_apply, grad2D_apply, dot2D_apply, p, q]
    rw [← partialXX_apply, ← partialXY_apply, ← partialYX_apply, ← partialYY_apply,
      ← partialXY_eq_partialYX hu2, mongeAmpereDet_apply]
    ring
  have hdiv2 : div2D QJp z = -mongeAmpereDet u z := by
    rw [div2D_smul_vec hq1 hpy1 hpx1.neg, div2D_symplecticJ_grad2D_eq_zero hp2, mul_zero,
      zero_add]
    simp only [symplecticJVec_apply, grad2D_apply, dot2D_apply, p, q]
    rw [← partialXX_apply, ← partialXY_apply, ← partialYX_apply, ← partialYY_apply,
      ← partialXY_eq_partialYX hu2, mongeAmpereDet_apply]
    ring
  refine ⟨hdiv1, hdiv2, ?_, ?_⟩
  · rw [hdiv1]; constructor <;> intro h <;> linarith
  · rw [hdiv2]; constructor <;> intro h <;> linarith

/-- Boundary flux field $\mathbf{H}_1 = -p \nabla q = (-p q_x, -p q_y)$. -/
noncomputable def hmaFlux1 (p q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-p z * partialX q z, -p z * partialY q z)

/-- Boundary flux field $\mathbf{H}_2 = q \nabla p = (q p_x, q p_y)$. -/
noncomputable def hmaFlux2 (p q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (q z * partialX p z, q z * partialY p z)

/-- Characteristic-slope representations $\mathbf{H}_1 = \frac{p f}{a - b}(a + b, -2)$ and
$\mathbf{H}_2 = \frac{q f}{a - b}(2 a b, -a - b)$ (`ms.tex:1870–1875`) without second derivatives.
-/
theorem hmaFlux_eq_ab {p q f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {r s t a b : ℝ}
    (hab : a ≠ b)
    (hr : r = 2 * a * b / (a - b) * f z)
    (hs : s = -(a + b) / (a - b) * f z)
    (ht : t = 2 * f z / (a - b))
    (hpx : partialX p z = r) (hpy : partialY p z = s)
    (hqx : partialX q z = s) (hqy : partialY q z = t) :
    hmaFlux1 p q z =
        (p z * f z / (a - b) * (a + b), p z * f z / (a - b) * (-2)) ∧
      hmaFlux2 p q z =
        (q z * f z / (a - b) * (2 * a * b), q z * f z / (a - b) * (-a - b)) := by
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [hmaFlux1, hmaFlux2, hpx, hpy, hqx, hqy, hr, hs, ht]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · field_simp [hsub]
  · field_simp [hsub]
  · field_simp [hsub]
  · field_simp [hsub]; ring

/-- Northern edge integral $I^N = -\int_{x_-}^{x_+} H_x(x, y_+)\, dx$. -/
noncomputable def rectEdgeIntegralN (x₁ x₂ y₂ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  -∫ x in x₁..x₂, (H (x, y₂)).1

/-- Southern edge integral $I^S = \int_{x_-}^{x_+} H_x(x, y_-)\, dx$. -/
noncomputable def rectEdgeIntegralS (x₁ x₂ y₁ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  ∫ x in x₁..x₂, (H (x, y₁)).1

/-- Western edge integral $I^W = -\int_{y_-}^{y_+} H_y(x_-, y)\, dy$. -/
noncomputable def rectEdgeIntegralW (x₁ y₁ y₂ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  -∫ y in y₁..y₂, (H (x₁, y)).2

/-- Eastern edge integral $I^E = \int_{y_-}^{y_+} H_y(x_+, y)\, dy$. -/
noncomputable def rectEdgeIntegralE (x₂ y₁ y₂ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  ∫ y in y₁..y₂, (H (x₂, y)).2

/-- Total counterclockwise rectangular boundary integral $I^N + I^S + I^W + I^E$ on
$A = [x_-, x_+] \times [y_-, y_+]$ (`ms.tex:1891–1902`). -/
noncomputable def rectBoundaryFluxSum (x₁ x₂ y₁ y₂ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  rectEdgeIntegralN x₁ x₂ y₂ H + rectEdgeIntegralS x₁ x₂ y₁ H +
    rectEdgeIntegralW x₁ y₁ y₂ H + rectEdgeIntegralE x₂ y₁ y₂ H

private lemma intervalIntegral_swap_rect {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂)) :
    (∫ x in x₁..x₂, ∫ y in y₁..y₂, g x y) = ∫ y in y₁..y₂, ∫ x in x₁..x₂, g x y := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  rw [Set.uIoc_of_le hx, Set.uIoc_of_le hy]
  exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- **Rectangular Green's / curl theorem**: for $x_1 \le x_2$, $y_1 \le y_2$, and $\mathbf{H}$ of
class $C^1$ on an open neighborhood $U$ of $A = [x_1, x_2] \times [y_1, y_2]$,
$I^N + I^S + I^W + I^E = \int_{x_1}^{x_2} \int_{y_1}^{y_2} (H_{y,x}(x, y) - H_{x,y}(x, y))\, dy\,
dx$. -/
theorem rectBoundaryFluxSum_eq_double_integral {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {H : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ ⊆ U)
    (hH1 : ContDiffOn ℝ 1 (fun z ↦ (H z).1) U)
    (hH2 : ContDiffOn ℝ 1 (fun z ↦ (H z).2) U) :
    rectBoundaryFluxSum x₁ x₂ y₁ y₂ H =
      ∫ x in x₁..x₂, ∫ y in y₁..y₂,
        (partialX (fun z ↦ (H z).2) (x, y) - partialY (fun z ↦ (H z).1) (x, y)) := by
  let A := Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂
  have hc_H1y : ContinuousOn (partialY fun z ↦ (H z).1) A := fun z hz ↦
    ((contDiffAt_partialY (n := 0) ((hH1 z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hc_H2x : ContinuousOn (partialX fun z ↦ (H z).2) A := fun z hz ↦
    ((contDiffAt_partialX (n := 0) ((hH2 z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hc_H1 : ContinuousOn (fun z ↦ (H z).1) A := hH1.continuousOn.mono hsub
  have hc_H2 : ContinuousOn (fun z ↦ (H z).2) A := hH2.continuousOn.mono hsub
  have hNS : rectEdgeIntegralN x₁ x₂ y₂ H + rectEdgeIntegralS x₁ x₂ y₁ H =
      -∫ x in x₁..x₂, ∫ y in y₁..y₂, partialY (fun z ↦ (H z).1) (x, y) := by
    rw [rectEdgeIntegralN, rectEdgeIntegralS]
    have hi2 : IntervalIntegrable (fun x ↦ (H (x, y₂)).1) MeasureTheory.volume x₁ x₂ :=
      (hc_H1.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx' ↦ ⟨hx', ⟨hy, le_rfl⟩⟩).intervalIntegrable_of_Icc hx
    have hi1 : IntervalIntegrable (fun x ↦ (H (x, y₁)).1) MeasureTheory.volume x₁ x₂ :=
      (hc_H1.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx' ↦ ⟨hx', ⟨le_rfl, hy⟩⟩).intervalIntegrable_of_Icc hx
    have hsub_int : (∫ x in x₁..x₂, (H (x, y₂)).1) - (∫ x in x₁..x₂, (H (x, y₁)).1) =
        ∫ x in x₁..x₂, ((H (x, y₂)).1 - (H (x, y₁)).1) :=
      (intervalIntegral.integral_sub hi2 hi1).symm
    have hcongr : (∫ x in x₁..x₂, ((H (x, y₂)).1 - (H (x, y₁)).1)) =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, partialY (fun z ↦ (H z).1) (x, y) := by
      refine intervalIntegral.integral_congr fun x hx_u ↦ ?_
      rw [Set.uIcc_of_le hx] at hx_u
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ (H (x, y)).1) (fun y hy_u ↦ ?_) ?_
      · rw [Set.uIcc_of_le hy] at hy_u
        have hd : DifferentiableAt ℝ (fun z ↦ (H z).1) (x, y) :=
          ((hH1 _ (hsub ⟨hx_u, hy_u⟩)).contDiffAt
            (hU.mem_nhds (hsub ⟨hx_u, hy_u⟩))).differentiableAt one_ne_zero
        rw [partialY_eq_fderiv hd]
        exact hasDerivAt_sectionY hd.hasFDerivAt
      · exact (hc_H1y.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy' ↦ ⟨hx_u, hy'⟩).intervalIntegrable_of_Icc hy
    linarith
  have hWE : rectEdgeIntegralW x₁ y₁ y₂ H + rectEdgeIntegralE x₂ y₁ y₂ H =
      ∫ x in x₁..x₂, ∫ y in y₁..y₂, partialX (fun z ↦ (H z).2) (x, y) := by
    rw [rectEdgeIntegralW, rectEdgeIntegralE]
    have hi2 : IntervalIntegrable (fun y ↦ (H (x₂, y)).2) MeasureTheory.volume y₁ y₂ :=
      (hc_H2.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy' ↦ ⟨⟨hx, le_rfl⟩, hy'⟩).intervalIntegrable_of_Icc hy
    have hi1 : IntervalIntegrable (fun y ↦ (H (x₁, y)).2) MeasureTheory.volume y₁ y₂ :=
      (hc_H2.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy' ↦ ⟨⟨le_rfl, hx⟩, hy'⟩).intervalIntegrable_of_Icc hy
    have hsub_int : (∫ y in y₁..y₂, (H (x₂, y)).2) - (∫ y in y₁..y₂, (H (x₁, y)).2) =
        ∫ y in y₁..y₂, ((H (x₂, y)).2 - (H (x₁, y)).2) :=
      (intervalIntegral.integral_sub hi2 hi1).symm
    have hcongr : (∫ y in y₁..y₂, ((H (x₂, y)).2 - (H (x₁, y)).2)) =
        ∫ y in y₁..y₂, ∫ x in x₁..x₂, partialX (fun z ↦ (H z).2) (x, y) := by
      refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
      rw [Set.uIcc_of_le hy] at hy_u
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ (H (x, y)).2) (fun x hx_u ↦ ?_) ?_
      · rw [Set.uIcc_of_le hx] at hx_u
        have hd : DifferentiableAt ℝ (fun z ↦ (H z).2) (x, y) :=
          ((hH2 _ (hsub ⟨hx_u, hy_u⟩)).contDiffAt
            (hU.mem_nhds (hsub ⟨hx_u, hy_u⟩))).differentiableAt one_ne_zero
        rw [partialX_eq_fderiv hd]
        exact hasDerivAt_sectionX hd.hasFDerivAt
      · exact (hc_H2x.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx' ↦ ⟨hx', hy_u⟩).intervalIntegrable_of_Icc hx
    have hswap := intervalIntegral_swap_rect hx hy
      (g := fun x y ↦ partialX (fun z ↦ (H z).2) (x, y)) hc_H2x
    linarith
  have hcomb : (∫ x in x₁..x₂, ∫ y in y₁..y₂,
        (partialX (fun z ↦ (H z).2) (x, y) - partialY (fun z ↦ (H z).1) (x, y))) =
      (∫ x in x₁..x₂, ∫ y in y₁..y₂, partialX (fun z ↦ (H z).2) (x, y)) -
        (∫ x in x₁..x₂, ∫ y in y₁..y₂, partialY (fun z ↦ (H z).1) (x, y)) := by
    have hf_int : MeasureTheory.Integrable (partialX fun z ↦ (H z).2)
        ((MeasureTheory.volume.restrict (Set.Ioc x₁ x₂)).prod
          (MeasureTheory.volume.restrict (Set.Ioc y₁ y₂))) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      exact (hc_H2x.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hg_int : MeasureTheory.Integrable (partialY fun z ↦ (H z).1)
        ((MeasureTheory.volume.restrict (Set.Ioc x₁ x₂)).prod
          (MeasureTheory.volume.restrict (Set.Ioc y₁ y₂))) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      exact (hc_H1y.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hy]
    exact MeasureTheory.integral_integral_sub hf_int hg_int
  rw [rectBoundaryFluxSum, hcomb]
  linarith

/-- **Stokes identity on rectangular control volumes** (`ms.tex:1854`): for any $C^1$ functions
$p, q$ on an open neighborhood $U$ of $[x_1, x_2] \times [y_1, y_2]$,
$\oint_{\partial A} (p \nabla q + q \nabla p) \cdot \hat{\pmb{\tau}}\, ds = 0$. -/
theorem controlVolume_stokes_sum_eq_zero {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {p q : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ ⊆ U)
    (hp : ContDiffOn ℝ 1 p U) (hq : ContDiffOn ℝ 1 q U) :
    rectBoundaryFluxSum x₁ x₂ y₁ y₂ (fun z ↦
        (p z * partialX q z + q z * partialX p z,
          p z * partialY q z + q z * partialY p z)) = 0 := by
  let G : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (p z * partialX q z + q z * partialX p z, p z * partialY q z + q z * partialY p z)
  have hcont_px : ContinuousOn (partialX p) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := fun z hz ↦
    ((contDiffAt_partialX (n := 0) ((hp z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hcont_py : ContinuousOn (partialY p) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := fun z hz ↦
    ((contDiffAt_partialY (n := 0) ((hp z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hcont_qx : ContinuousOn (partialX q) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := fun z hz ↦
    ((contDiffAt_partialX (n := 0) ((hq z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hcont_qy : ContinuousOn (partialY q) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := fun z hz ↦
    ((contDiffAt_partialY (n := 0) ((hq z (hsub hz)).contDiffAt
      (hU.mem_nhds (hsub hz)))).continuousAt).continuousWithinAt
  have hcont_p : ContinuousOn p (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := hp.continuousOn.mono hsub
  have hcont_q : ContinuousOn q (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := hq.continuousOn.mono hsub
  have hhoriz : ∀ y ∈ Set.Icc y₁ y₂,
      ∫ x in x₁..x₂, (G (x, y)).1 = p (x₂, y) * q (x₂, y) - p (x₁, y) * q (x₁, y) := by
    intro y hy'
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ p (x, y) * q (x, y)) (fun x hx_u ↦ ?_) ?_
    · rw [Set.uIcc_of_le hx] at hx_u
      have hp_d : DifferentiableAt ℝ p (x, y) :=
        ((hp _ (hsub ⟨hx_u, hy'⟩)).contDiffAt
          (hU.mem_nhds (hsub ⟨hx_u, hy'⟩))).differentiableAt one_ne_zero
      have hq_d : DifferentiableAt ℝ q (x, y) :=
        ((hq _ (hsub ⟨hx_u, hy'⟩)).contDiffAt
          (hU.mem_nhds (hsub ⟨hx_u, hy'⟩))).differentiableAt one_ne_zero
      have hpx : HasDerivAt (fun s ↦ p (s, y)) (partialX p (x, y)) x := by
        rw [partialX_eq_fderiv hp_d]; exact hasDerivAt_sectionX hp_d.hasFDerivAt
      have hqx : HasDerivAt (fun s ↦ q (s, y)) (partialX q (x, y)) x := by
        rw [partialX_eq_fderiv hq_d]; exact hasDerivAt_sectionX hq_d.hasFDerivAt
      have hm := hpx.mul hqx
      convert hm using 1; dsimp [G]; ring
    · have hc : ContinuousOn (fun x ↦ (G (x, y)).1) (Set.Icc x₁ x₂) :=
        ((hcont_p.mul hcont_qx).add (hcont_q.mul hcont_px)).comp
          (continuousOn_id.prodMk continuousOn_const) fun x hx' ↦ ⟨hx', hy'⟩
      exact hc.intervalIntegrable_of_Icc hx
  have hvert : ∀ x ∈ Set.Icc x₁ x₂,
      ∫ y in y₁..y₂, (G (x, y)).2 = p (x, y₂) * q (x, y₂) - p (x, y₁) * q (x, y₁) := by
    intro x hx'
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ p (x, y) * q (x, y)) (fun y hy_u ↦ ?_) ?_
    · rw [Set.uIcc_of_le hy] at hy_u
      have hp_d : DifferentiableAt ℝ p (x, y) :=
        ((hp _ (hsub ⟨hx', hy_u⟩)).contDiffAt
          (hU.mem_nhds (hsub ⟨hx', hy_u⟩))).differentiableAt one_ne_zero
      have hq_d : DifferentiableAt ℝ q (x, y) :=
        ((hq _ (hsub ⟨hx', hy_u⟩)).contDiffAt
          (hU.mem_nhds (hsub ⟨hx', hy_u⟩))).differentiableAt one_ne_zero
      have hpy : HasDerivAt (fun s ↦ p (x, s)) (partialY p (x, y)) y := by
        rw [partialY_eq_fderiv hp_d]; exact hasDerivAt_sectionY hp_d.hasFDerivAt
      have hqy : HasDerivAt (fun s ↦ q (x, s)) (partialY q (x, y)) y := by
        rw [partialY_eq_fderiv hq_d]; exact hasDerivAt_sectionY hq_d.hasFDerivAt
      have hm := hpy.mul hqy
      convert hm using 1; dsimp [G]; ring
    · have hc : ContinuousOn (fun y ↦ (G (x, y)).2) (Set.Icc y₁ y₂) :=
        ((hcont_p.mul hcont_qy).add (hcont_q.mul hcont_py)).comp
          (continuousOn_const.prodMk continuousOn_id) fun y hy' ↦ ⟨hx', hy'⟩
      exact hc.intervalIntegrable_of_Icc hy
  change rectBoundaryFluxSum x₁ x₂ y₁ y₂ G = 0
  rw [rectBoundaryFluxSum, rectEdgeIntegralN, rectEdgeIntegralS, rectEdgeIntegralW,
    rectEdgeIntegralE, hhoriz y₂ ⟨hy, le_rfl⟩, hhoriz y₁ ⟨le_rfl, hy⟩,
    hvert x₁ ⟨le_rfl, hx⟩, hvert x₂ ⟨hx, le_rfl⟩]
  ring

/-- **Exact control-volume Monge–Ampère integral identity** (`ms.tex:1891`): for any $C^3$
solution $u$ of $u_{xx} u_{yy} - u_{xy}^2 + f^2 = 0$ on an open neighborhood $U$ of
$A = [x_1, x_2] \times [y_1, y_2]$ ($x_1 \le x_2$, $y_1 \le y_2$), both $k = 1$ (`hmaFlux1`) and
$k = 2$ (`hmaFlux2`) satisfy
$I_k^N + I_k^S + I_k^W + I_k^E - \int_{x_1}^{x_2} \int_{y_1}^{y_2} f(x, y)^2\, dy\, dx = 0$. -/
theorem controlVolume_hma_integral_eq_zero {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {u f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ ⊆ U)
    (hu : ContDiffOn ℝ 3 u U)
    (hma : IsHyperbolicMASol f (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) u) :
    let p := partialX u
    let q := partialY u
    rectBoundaryFluxSum x₁ x₂ y₁ y₂ (hmaFlux1 p q) -
        (∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2) = 0 ∧
      rectBoundaryFluxSum x₁ x₂ y₁ y₂ (hmaFlux2 p q) -
        (∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2) = 0 := by
  intro p q
  have hp2 : ContDiffOn ℝ 2 p U := fun z hz ↦
    (contDiffAt_partialX (n := 2) ((hu z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hq2 : ContDiffOn ℝ 2 q U := fun z hz ↦
    (contDiffAt_partialY (n := 2) ((hu z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hqx1 : ContDiffOn ℝ 1 (partialX q) U := fun z hz ↦
    (contDiffAt_partialX (n := 1) ((hq2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hqy1 : ContDiffOn ℝ 1 (partialY q) U := fun z hz ↦
    (contDiffAt_partialY (n := 1) ((hq2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hpx1 : ContDiffOn ℝ 1 (partialX p) U := fun z hz ↦
    (contDiffAt_partialX (n := 1) ((hp2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hpy1 : ContDiffOn ℝ 1 (partialY p) U := fun z hz ↦
    (contDiffAt_partialY (n := 1) ((hp2 z hz).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  have hp1 : ContDiffOn ℝ 1 p U := hp2.of_le (by decide)
  have hq1 : ContDiffOn ℝ 1 q U := hq2.of_le (by decide)
  have hH1_1 : ContDiffOn ℝ 1 (fun z ↦ (hmaFlux1 p q z).1) U := hp1.neg.mul hqx1
  have hH1_2 : ContDiffOn ℝ 1 (fun z ↦ (hmaFlux1 p q z).2) U := hp1.neg.mul hqy1
  have hH2_1 : ContDiffOn ℝ 1 (fun z ↦ (hmaFlux2 p q z).1) U := hq1.mul hpx1
  have hH2_2 : ContDiffOn ℝ 1 (fun z ↦ (hmaFlux2 p q z).2) U := hq1.mul hpy1
  rw [isHyperbolicMASol_iff] at hma
  refine ⟨?_, ?_⟩
  · rw [rectBoundaryFluxSum_eq_double_integral hx hy hU hsub hH1_1 hH1_2]
    have hcongr : (∫ x in x₁..x₂, ∫ y in y₁..y₂,
          (partialX (fun z ↦ (hmaFlux1 p q z).2) (x, y) -
            partialY (fun z ↦ (hmaFlux1 p q z).1) (x, y))) =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx_u ↦ ?_
      rw [Set.uIcc_of_le hx] at hx_u
      refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
      rw [Set.uIcc_of_le hy] at hy_u
      have hu_z := (hu (x, y) (hsub ⟨hx_u, hy_u⟩)).contDiffAt (hU.mem_nhds (hsub ⟨hx_u, hy_u⟩))
      have hq_z : ContDiffAt ℝ 2 q (x, y) := contDiffAt_partialY (n := 2) hu_z
      have hp_d := (contDiffAt_partialX (n := 2) hu_z).differentiableAt two_ne_zero
      have hqx_d := (contDiffAt_partialX (n := 1) hq_z).differentiableAt one_ne_zero
      have hqy_d := (contDiffAt_partialY (n := 1) hq_z).differentiableAt one_ne_zero
      have ha1 : HasDerivAt (fun s ↦ -p (s, y)) (-partialX p (x, y)) x := by
        rw [partialX_eq_fderiv hp_d]; exact (hasDerivAt_sectionX hp_d.hasFDerivAt).neg
      have hb1 : HasDerivAt (fun s ↦ partialY q (s, y)) (partialX (partialY q) (x, y)) x := by
        rw [partialX_eq_fderiv hqy_d]; exact hasDerivAt_sectionX hqy_d.hasFDerivAt
      have hd1 : HasDerivAt (fun s ↦ -p (s, y) * partialY q (s, y)) _ x := ha1.mul hb1
      have ha2 : HasDerivAt (fun s ↦ -p (x, s)) (-partialY p (x, y)) y := by
        rw [partialY_eq_fderiv hp_d]; exact (hasDerivAt_sectionY hp_d.hasFDerivAt).neg
      have hb2 : HasDerivAt (fun s ↦ partialX q (x, s)) (partialY (partialX q) (x, y)) y := by
        rw [partialY_eq_fderiv hqx_d]; exact hasDerivAt_sectionY hqx_d.hasFDerivAt
      have hd2 : HasDerivAt (fun s ↦ -p (x, s) * partialX q (x, s)) _ y := ha2.mul hb2
      have hma_xy := hma (x, y) ⟨hx_u, hy_u⟩; rw [mongeAmpereDet_apply] at hma_xy
      simp only [hmaFlux1, partialX_apply (fun z ↦ -p z * partialY q z), hd1.deriv,
        partialY_apply (fun z ↦ -p z * partialX q z), hd2.deriv]
      rw [← partialYX_apply q, ← partialXY_apply q, partialXY_eq_partialYX hq_z]
      dsimp only [p, q]
      rw [← partialXX_apply u, ← partialXY_apply u, ← partialYX_apply u, ← partialYY_apply u,
        ← partialXY_eq_partialYX (hu_z.of_le (by decide))]
      linarith
    rw [hcongr, sub_self]
  · rw [rectBoundaryFluxSum_eq_double_integral hx hy hU hsub hH2_1 hH2_2]
    have hcongr : (∫ x in x₁..x₂, ∫ y in y₁..y₂,
          (partialX (fun z ↦ (hmaFlux2 p q z).2) (x, y) -
            partialY (fun z ↦ (hmaFlux2 p q z).1) (x, y))) =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx_u ↦ ?_
      rw [Set.uIcc_of_le hx] at hx_u
      refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
      rw [Set.uIcc_of_le hy] at hy_u
      have hu_z := (hu (x, y) (hsub ⟨hx_u, hy_u⟩)).contDiffAt (hU.mem_nhds (hsub ⟨hx_u, hy_u⟩))
      have hp_z : ContDiffAt ℝ 2 p (x, y) := contDiffAt_partialX (n := 2) hu_z
      have hq_d := (contDiffAt_partialY (n := 2) hu_z).differentiableAt two_ne_zero
      have hpx_d := (contDiffAt_partialX (n := 1) hp_z).differentiableAt one_ne_zero
      have hpy_d := (contDiffAt_partialY (n := 1) hp_z).differentiableAt one_ne_zero
      have ha1 : HasDerivAt (fun s ↦ q (s, y)) (partialX q (x, y)) x := by
        rw [partialX_eq_fderiv hq_d]; exact hasDerivAt_sectionX hq_d.hasFDerivAt
      have hb1 : HasDerivAt (fun s ↦ partialY p (s, y)) (partialX (partialY p) (x, y)) x := by
        rw [partialX_eq_fderiv hpy_d]; exact hasDerivAt_sectionX hpy_d.hasFDerivAt
      have hd1 : HasDerivAt (fun s ↦ q (s, y) * partialY p (s, y)) _ x := ha1.mul hb1
      have ha2 : HasDerivAt (fun s ↦ q (x, s)) (partialY q (x, y)) y := by
        rw [partialY_eq_fderiv hq_d]; exact hasDerivAt_sectionY hq_d.hasFDerivAt
      have hb2 : HasDerivAt (fun s ↦ partialX p (x, s)) (partialY (partialX p) (x, y)) y := by
        rw [partialY_eq_fderiv hpx_d]; exact hasDerivAt_sectionY hpx_d.hasFDerivAt
      have hd2 : HasDerivAt (fun s ↦ q (x, s) * partialX p (x, s)) _ y := ha2.mul hb2
      have hma_xy := hma (x, y) ⟨hx_u, hy_u⟩; rw [mongeAmpereDet_apply] at hma_xy
      simp only [hmaFlux2, partialX_apply (fun z ↦ q z * partialY p z), hd1.deriv,
        partialY_apply (fun z ↦ q z * partialX p z), hd2.deriv]
      rw [← partialYX_apply p, ← partialXY_apply p, partialXY_eq_partialYX hp_z]
      dsimp only [p, q]
      rw [← partialXX_apply u, ← partialXY_apply u, ← partialYX_apply u, ← partialYY_apply u,
        ← partialXY_eq_partialYX (hu_z.of_le (by decide))]
      linarith
    rw [hcongr, sub_self]

/-! ### 4. Gauss–Legendre Quadrature and Normalized Residual Convergence (Section 4.5) -/

/-- Paper-styled `(M + 1)`-point Gauss–Legendre quadrature on $[z_1, z_2]$ (`ms.tex:1929`),
related to $[-1, 1]$ nodes $\xi_i = 2 \tau_i - 1$ and weights $w_i = 2 \omega_i$. -/
noncomputable def gaussLegendreInterval (M : ℕ) (z₁ z₂ : ℝ) (g : ℝ → ℝ) : ℝ :=
  (z₂ - z₁) / 2 *
    ∑ i : Fin (M + 1),
      (2 * (Quadrature.gaussLegendreUnitRule M).weights i) *
        g ((z₂ - z₁) / 2 * (2 * Quadrature.gaussLegendreUnitNodes M i - 1) + (z₁ + z₂) / 2)

/-- Exact equivalence between `gaussLegendreInterval M z₁ z₂ g` and
`(Quadrature.gaussLegendreUnitRule M).evalInterval z₁ (z₂ - z₁) g`. -/
theorem gaussLegendreInterval_eq_evalInterval (M : ℕ) (z₁ z₂ : ℝ) (g : ℝ → ℝ) :
    gaussLegendreInterval M z₁ z₂ g =
      (Quadrature.gaussLegendreUnitRule M).evalInterval z₁ (z₂ - z₁) g := by
  rw [gaussLegendreInterval, Quadrature.UnitRule.evalInterval_eq_smul_eval,
    Quadrature.UnitRule.eval_apply]
  simp only [Quadrature.gaussLegendreUnitRule_nodes, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : (z₂ - z₁) / 2 * (2 * Quadrature.gaussLegendreUnitNodes M i - 1) + (z₁ + z₂) / 2 =
      z₁ + (z₂ - z₁) * Quadrature.gaussLegendreUnitNodes M i := by ring
  rw [hpt]
  ring

/-- **$\mathcal{O}((z_2 - z_1)^{2n+1})$ Gauss–Legendre quadrature error bound** (`ms.tex:1931`):
for $n = M + 1$ Gauss–Legendre points, $z_1 < z_2$, and $g \in C^{2n}([z_1, z_2])$ with
$|g^{(2n)}| \le B$ on $[z_1, z_2]$,
$|\int_{z_1}^{z_2} g(x)\, dx - Q_n(g)| \le \frac{2 B}{(2 n)!} (z_2 - z_1)^{2 n + 1}$. -/
theorem gaussLegendreInterval_error_le (M : ℕ) {z₁ z₂ B : ℝ} (hz : z₁ < z₂) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (2 * (M + 1) : ℕ) g (Set.Icc z₁ z₂))
    (hB : ∀ s ∈ Set.Icc z₁ z₂,
      |iteratedDerivWithin (2 * (M + 1)) g (Set.Icc z₁ z₂) s| ≤ B) :
    |(∫ x in z₁..z₂, g x) - gaussLegendreInterval M z₁ z₂ g| ≤
      2 * B / ((2 * (M + 1)).factorial : ℝ) * (z₂ - z₁) ^ (2 * (M + 1) + 1) := by
  rw [gaussLegendreInterval_eq_evalInterval]
  have hdt : 0 < z₂ - z₁ := sub_pos.mpr hz
  have hz_eq : z₁ + (z₂ - z₁) = z₂ := by ring
  have hdeg : 2 * M + 1 + 1 = 2 * (M + 1) := by omega
  have hdeg2 : 2 * M + 1 + 2 = 2 * (M + 1) + 1 := by omega
  have hmain := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (Quadrature.isInUnitInterval_gaussLegendreUnitRule M)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M)
    hdt (by rw [hz_eq]; convert hg using 2; exact_mod_cast hdeg)
    (fun s hs ↦ by rw [hz_eq, hdeg, Real.norm_eq_abs]; exact hB s (by rwa [hz_eq] at hs))
  rw [hz_eq, hdeg, hdeg2, Quadrature.weightNorm_gaussLegendreUnitRule M, Real.norm_eq_abs] at hmain
  exact hmain.trans_eq (by ring)

/-- Specialization to the $3$-point ($M = 2$) Gauss–Legendre rule (`ms.tex:1931`), achieving
seventh-order local quadrature accuracy $\mathcal{O}((z_2 - z_1)^7)$. -/
theorem gaussLegendre3_error_le {z₁ z₂ B : ℝ} (hz : z₁ < z₂) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (6 : ℕ) g (Set.Icc z₁ z₂))
    (hB : ∀ s ∈ Set.Icc z₁ z₂, |iteratedDerivWithin 6 g (Set.Icc z₁ z₂) s| ≤ B) :
    |(∫ x in z₁..z₂, g x) - gaussLegendreInterval 2 z₁ z₂ g| ≤
      (B / 360) * (z₂ - z₁) ^ 7 := by
  have h := gaussLegendreInterval_error_le 2 hz hg hB
  have hfac : ((2 * (2 + 1)).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpow : 2 * (2 + 1) + 1 = 7 := by decide
  rw [hfac, hpow] at h
  exact h.trans_eq (by ring)

/-- Quadrature approximation of $I^N + I^S + I^W + I^E$ on $[x_1, x_2] \times [y_1, y_2]$ using
`(M + 1)`-point Gauss–Legendre quadrature on each edge. -/
noncomputable def quadBoundaryFluxSum (M : ℕ) (x₁ x₂ y₁ y₂ : ℝ) (H : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  -gaussLegendreInterval M x₁ x₂ (fun x ↦ (H (x, y₂)).1) +
    gaussLegendreInterval M x₁ x₂ (fun x ↦ (H (x, y₁)).1) -
    gaussLegendreInterval M y₁ y₂ (fun y ↦ (H (x₁, y)).2) +
    gaussLegendreInterval M y₁ y₂ (fun y ↦ (H (x₂, y)).2)

/-- Iterated `(M + 1)`-point Gauss–Legendre quadrature of $f(x, y)^2$ over
$A_{i,j} = [x_1, x_2] \times [y_1, y_2]$. -/
noncomputable def quadAreaIntegralF2 (M : ℕ) (x₁ x₂ y₁ y₂ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  gaussLegendreInterval M x₁ x₂ fun x ↦ gaussLegendreInterval M y₁ y₂ fun y ↦ f (x, y) ^ 2

/-- Area-normalized control-volume residual $\epsilon_k(i, j)$ (`ms.tex:1932`). -/
noncomputable def normalizedCellResidual (M : ℕ) (x₁ x₂ y₁ y₂ : ℝ)
    (H_approx : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  |quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx - quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f| /
    ((x₂ - x₁) * (y₂ - y₁))

/-- Whole-grid interior maximum residual $\epsilon_k = \max_{i, j} \epsilon_k(i, j)$
(`ms.tex:1935`). -/
noncomputable def gridMaxResidual {n_x n_y : ℕ}
    (cellRes : Fin (n_x + 1) → Fin (n_y + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : Fin (n_x + 1) × Fin (n_y + 1) ↦
    cellRes ij.1 ij.2

/-- Exact un-discretized area-normalized residual vanishes on every $C^3$ solution of the standard
hyperbolic Monge–Ampère equation (`k = 1` and `k = 2`). -/
theorem exactCellResidual_eq_zero {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    {u f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ ⊆ U)
    (hu : ContDiffOn ℝ 3 u U)
    (hma : IsHyperbolicMASol f (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) u) :
    |rectBoundaryFluxSum x₁ x₂ y₁ y₂ (hmaFlux1 (partialX u) (partialY u)) -
        (∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2)| / ((x₂ - x₁) * (y₂ - y₁)) = 0 ∧
      |rectBoundaryFluxSum x₁ x₂ y₁ y₂ (hmaFlux2 (partialX u) (partialY u)) -
        (∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2)| / ((x₂ - x₁) * (y₂ - y₁)) = 0 := by
  obtain ⟨h1, h2⟩ := controlVolume_hma_integral_eq_zero hx.le hy.le hU hsub hu hma
  exact ⟨by rw [h1, abs_zero, zero_div], by rw [h2, abs_zero, zero_div]⟩

/-- **Order-$r$ convergence transfer for the normalized control-volume residual** (`ms.tex:2084`):
on a cell $A = [x_1, x_2] \times [y_1, y_2]$ with $c_x h_y \le x_2 - x_1$ and
$y_2 - y_1 = h_y$ ($0 < c_x$, $0 < h_y$), if the exact flux satisfies the Monge–Ampère integral
identity, the flux error $\delta \mathbf{H} = \widetilde{\mathbf{H}} - \mathbf{H}$ satisfies the
opposite-edge difference bounds
$|\delta H_x(x, y_2) - \delta H_x(x, y_1)| \le C_\Delta (y_2 - y_1) h_y^r$ and
$|\delta H_y(x_2, y) - \delta H_y(x_1, y)| \le C_\Delta (x_2 - x_1) h_y^r$ (e.g. whenever its
first derivatives are $\mathcal{O}(h_y^r)$), and the exact quadrature error is bounded by
$C_Q h_y^{r + 2}$, then dividing by $|A| = (x_2 - x_1)(y_2 - y_1)$ yields
$\epsilon_k(i, j) \le \left(2 C_\Delta + \frac{C_Q}{c_x}\right) h_y^r$. -/
theorem normalizedCellResidual_le_of_flux_approx (M : ℕ) {x₁ x₂ y₁ y₂ h_y c_x C_Δ C_Q : ℝ}
    {r : ℕ} {H_exact H_approx : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hhy : 0 < h_y) (hcx : 0 < c_x) (hCQ : 0 ≤ C_Q)
    (hy_len : y₂ - y₁ = h_y)
    (hx_lo : c_x * h_y ≤ x₂ - x₁)
    (hexact : rectBoundaryFluxSum x₁ x₂ y₁ y₂ H_exact -
      (∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2) = 0)
    (hdiff_NS : ∀ x ∈ Set.Icc x₁ x₂,
      |((H_approx (x, y₂)).1 - (H_exact (x, y₂)).1) -
        ((H_approx (x, y₁)).1 - (H_exact (x, y₁)).1)| ≤
        C_Δ * (y₂ - y₁) * h_y ^ r)
    (hdiff_EW : ∀ y ∈ Set.Icc y₁ y₂,
      |((H_approx (x₂, y)).2 - (H_exact (x₂, y)).2) -
        ((H_approx (x₁, y)).2 - (H_exact (x₁, y)).2)| ≤
        C_Δ * (x₂ - x₁) * h_y ^ r)
    (hquad_err :
      |(quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact - quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f) -
          (rectBoundaryFluxSum x₁ x₂ y₁ y₂ H_exact -
            ∫ x in x₁..x₂, ∫ y in y₁..y₂, f (x, y) ^ 2)| ≤
        C_Q * h_y ^ (r + 2)) :
    normalizedCellResidual M x₁ x₂ y₁ y₂ H_approx f ≤
      (2 * C_Δ + C_Q / c_x) * h_y ^ r := by
  have hdx_pos : 0 < x₂ - x₁ := lt_of_lt_of_le (mul_pos hcx hhy) hx_lo
  have hdy_pos : 0 < y₂ - y₁ := hy_len ▸ hhy
  have harea_pos : 0 < (x₂ - x₁) * (y₂ - y₁) := mul_pos hdx_pos hdy_pos
  have harea_lo : c_x * h_y ^ 2 ≤ (x₂ - x₁) * (y₂ - y₁) := by
    rw [hy_len, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx_lo hhy.le
  let Q := Quadrature.gaussLegendreUnitRule M
  have hQ_wn : Q.weightNorm = 1 := Quadrature.weightNorm_gaussLegendreUnitRule M
  have hQ_mem := Quadrature.isInUnitInterval_gaussLegendreUnitRule M
  let dNS : ℝ → ℝ := fun x ↦
    ((H_approx (x, y₂)).1 - (H_exact (x, y₂)).1) -
      ((H_approx (x, y₁)).1 - (H_exact (x, y₁)).1)
  let dEW : ℝ → ℝ := fun y ↦
    ((H_approx (x₂, y)).2 - (H_exact (x₂, y)).2) -
      ((H_approx (x₁, y)).2 - (H_exact (x₁, y)).2)
  have hNS_eq : -(gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_approx (x, y₂)).1) -
        gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_exact (x, y₂)).1)) +
      (gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_approx (x, y₁)).1) -
        gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_exact (x, y₁)).1)) =
      -Q.evalInterval x₁ (x₂ - x₁) dNS := by
    simp only [gaussLegendreInterval_eq_evalInterval,
      Quadrature.UnitRule.evalInterval_eq_smul_eval, Quadrature.UnitRule.eval_apply,
      smul_eq_mul, Q, dNS, Finset.mul_sum]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hEW_eq : -(gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_approx (x₁, y)).2) -
        gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_exact (x₁, y)).2)) +
      (gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_approx (x₂, y)).2) -
        gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_exact (x₂, y)).2)) =
      Q.evalInterval y₁ (y₂ - y₁) dEW := by
    simp only [gaussLegendreInterval_eq_evalInterval,
      Quadrature.UnitRule.evalInterval_eq_smul_eval, Quadrature.UnitRule.eval_apply,
      smul_eq_mul, Q, dEW, Finset.mul_sum]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hNS_le : |Q.evalInterval x₁ (x₂ - x₁) dNS| ≤
      (x₂ - x₁) * (y₂ - y₁) * C_Δ * h_y ^ r := by
    have hb := Q.norm_evalInterval_le (f := dNS) (t₀ := x₁) (dt := x₂ - x₁)
      (C := C_Δ * (y₂ - y₁) * h_y ^ r) hdx_pos.le fun j ↦ by
        rw [Real.norm_eq_abs]
        exact hdiff_NS (x₁ + (x₂ - x₁) * Q.nodes j)
          ⟨by nlinarith [(hQ_mem j).1], by nlinarith [(hQ_mem j).2]⟩
    rw [hQ_wn, mul_one, Real.norm_eq_abs] at hb
    exact hb.trans_eq (by ring)
  have hEW_le : |Q.evalInterval y₁ (y₂ - y₁) dEW| ≤
      (x₂ - x₁) * (y₂ - y₁) * C_Δ * h_y ^ r := by
    have hb := Q.norm_evalInterval_le (f := dEW) (t₀ := y₁) (dt := y₂ - y₁)
      (C := C_Δ * (x₂ - x₁) * h_y ^ r) hdy_pos.le fun j ↦ by
        rw [Real.norm_eq_abs]
        exact hdiff_EW (y₁ + (y₂ - y₁) * Q.nodes j)
          ⟨by nlinarith [(hQ_mem j).1], by nlinarith [(hQ_mem j).2]⟩
    rw [hQ_wn, mul_one, Real.norm_eq_abs] at hb
    exact hb.trans_eq (by ring)
  have hbd_diff : |quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
      quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact| ≤
      2 * ((x₂ - x₁) * (y₂ - y₁)) * C_Δ * h_y ^ r := by
    have hdecomp : quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
        quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact =
        -Q.evalInterval x₁ (x₂ - x₁) dNS + Q.evalInterval y₁ (y₂ - y₁) dEW := by
      have h1 : quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
          quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact =
          (-(gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_approx (x, y₂)).1) -
              gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_exact (x, y₂)).1)) +
            (gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_approx (x, y₁)).1) -
              gaussLegendreInterval M x₁ x₂ (fun x ↦ (H_exact (x, y₁)).1))) +
          (-(gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_approx (x₁, y)).2) -
              gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_exact (x₁, y)).2)) +
            (gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_approx (x₂, y)).2) -
              gaussLegendreInterval M y₁ y₂ (fun y ↦ (H_exact (x₂, y)).2))) := by
        dsimp only [quadBoundaryFluxSum]; ring
      rw [h1, hNS_eq, hEW_eq]
    rw [hdecomp]
    have ht := abs_add_le (-Q.evalInterval x₁ (x₂ - x₁) dNS) (Q.evalInterval y₁ (y₂ - y₁) dEW)
    rw [abs_neg] at ht
    linarith
  rw [hexact, sub_zero] at hquad_err
  rw [normalizedCellResidual, div_le_iff₀ harea_pos]
  have hsplit : quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
      quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f =
      (quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
        quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact) +
      (quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_exact -
        quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f) := by ring
  have hnum : |quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx -
      quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f| ≤
      2 * ((x₂ - x₁) * (y₂ - y₁)) * C_Δ * h_y ^ r + C_Q * h_y ^ (r + 2) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hbd_diff hquad_err)
  have hq_area : C_Q * h_y ^ (r + 2) ≤ (C_Q / c_x * h_y ^ r) * ((x₂ - x₁) * (y₂ - y₁)) := by
    have h1 : C_Q * h_y ^ (r + 2) = (C_Q / c_x * h_y ^ r) * (c_x * h_y ^ 2) := by
      have hne : c_x ≠ 0 := hcx.ne'
      field_simp [hne]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left harea_lo (by positivity)
  calc
    |quadBoundaryFluxSum M x₁ x₂ y₁ y₂ H_approx - quadAreaIntegralF2 M x₁ x₂ y₁ y₂ f|
      ≤ 2 * ((x₂ - x₁) * (y₂ - y₁)) * C_Δ * h_y ^ r + C_Q * h_y ^ (r + 2) := hnum
    _ ≤ 2 * ((x₂ - x₁) * (y₂ - y₁)) * C_Δ * h_y ^ r +
          (C_Q / c_x * h_y ^ r) * ((x₂ - x₁) * (y₂ - y₁)) := add_le_add le_rfl hq_area
    _ = (2 * C_Δ + C_Q / c_x) * h_y ^ r * ((x₂ - x₁) * (y₂ - y₁)) := by ring

end Papers.arxiv_2104_11659

end
