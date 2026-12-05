module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2107_12056.Defs
public import Papers.arxiv_2107_12056.RightPolynomials

import PaperLib.Analysis.Polynomial.MultivariateBernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Sonic Branch Selection, First-Order Bounds, and Recursive Matrix Invertibility

This module formalizes the first-order algebraic sonic system, the two Taylor solution branches
$(R_1, W_1)$ and $(R_2, W_2)$ with certified discriminant positivity and isothermal limits as
$\gamma \to 1^+$, sharp quantitative bounds on the Larson-Penston-Hunter (LPH) branch $(R_1, W_1)$,
and the quadratic determinant structure, coercivity, and $O(N^{-1})$ inverse bounds for the
recursive matrix $\mathcal{A}_N$ ($N \ge 2$) in `arxiv-2107.12056`.

## Main declarations

- `sonicRho1Quad`, `sonicOm1Quad`, `sonicRWLinear`,
  `sonicRQuad`, `rightAuxQMinus_eq_neg_omega_mul_sonicRQuad`:
  first-order sonic polynomials, reduced $R$-quadratic, and bridge to `rightAuxQMinus`.
- `sonicBranchDisc`, `sonicBranchDisc_pos`: repaired branch discriminant
  $s(\omega_0)$ and strict positivity on $[\frac{4 - 3\gamma}{3}, 2 - \gamma]$ for
  $\gamma \in (1, \frac{4}{3})$.
- `sonicBranchR1`, `sonicBranchR2`, `sonicBranchW1`,
  `sonicBranchW2`, `lphR1`, `lphW1`,
  `lphRho1`, `lphOmega1`: solution branches and $y_*$-indexed LPH
  first-order Taylor coefficients.
- `sonicBranchR1_lt_sonicBranchR2`, `sonicRQuad_eq_factor`,
  `sonicRQuad_pos_iff`, `sonicFirstOrder_iff_eq_branch`,
  `sonicFirstOrder_lph_iff`: complete classification of first-order sonic solutions.
- `tendsto_sonicBranchR1_one`, `tendsto_sonicBranchR2_one`,
  `tendsto_sonicBranchW1_one`, `tendsto_sonicBranchW1_one_of_le_half`,
  `lphR1_continuousOn`, `lphW1_continuousOn`,
  `lphRho1_continuousOn`, `lphOmega1_continuousOn`: isothermal limits as
  $\gamma \to 1^+$ and continuity across $y_* \in [y_f(\gamma), y_F(\gamma)]$.
- `neg_four_div_lt_sonicBranchR1`, `sonicBranchR1_lt_neg_one_div`,
  `sonicBranchR1_le_of_ten_ninths_le`,
  `sonicBranchR1_lt_of_ten_ninths_le_iff`, `sonicBranchR1_farField`,
  `sonicBranchW1_farField`, `sonicBranchW1_pos`,
  `prop_r1_w1`: sharp bounds on $(R_1, W_1)$ and `(lphR1, lphW1)`.
- `sonicMatrixA`, `sonicDetT2`, `sonicDetT1`,
  `sonicDetCN`, `det_sonicMatrixA`,
  `sonicDet_branch1_pos`, `exists_sonicMatrixA_det_bounds`,
  `isUnit_sonicMatrixA`, `sonicMatrixA_mulVec_eq_iff`,
  `exists_sonicMatrixA_inv_bounds`: recursive matrix $\mathcal{A}_N$, repaired
  quadratic determinant identity, uniform $N^2$ determinant bounds, invertibility, and inverse
  estimates for $N \ge 2$.

## Source correspondence

Corresponds to `arXiv:2107.12056v1`:
- Section 2.2 (Lemma 2.4, Lemma 2.6, Lemma 2.7).
- Section 2.3 (Lemma 2.8, Proposition 2.9, Proposition 2.10).
- Section 2.4 (Definition 2.12) and Appendix C.1–C.2.

## Formalization notes

- **Lemma 2.8**: Section 2.3 misprints the linear $\omega_0$ coefficient of $s(\omega_0)$ as
  $(\gamma - 1)(\gamma^2 - 5\gamma + 5) + \gamma^2 + 6\gamma - 3$, whereas the true discriminant —
  stated and used in Appendix C.1 — has linear coefficient
  $57 - 114\gamma + 73\gamma^2 - 12\gamma^3$ (`sonicBranchDisc`).
- **Lemma 2.7 and Proposition 2.10(i)**: The printed determinant formula omits $y_*^2$ on the
  right-hand side, and $A_2, A_1, A_0$ drop terms in $\omega_0 W$ and
  $4(4 - 3\gamma - 3\omega_0)\omega_0^3$, causing $\sum_{j=0}^2 A_j N^j$ to disagree with
  $y_*^{-2} \det \mathcal{A}_N$ on solutions $(R_i, W_i)$ (e.g. at $\gamma = 7/6$, $\omega_0 = 5/6$,
  $R_1 = -12/5$, $W_1 = 0$, $N = 0$, the printed $A_0$ is $-5975/648 \ne 0$ while
  $\det \mathcal{A}_0 = 0$; see `witness_sonicMatrixA_det_zero_and_two`). On any
  first-order solution $(R, W)$, $\det \mathcal{A}_N = y_*^2 (\mathrm{sonicDetT2}\, N^2 +
  \mathrm{sonicDetT1}\, N)$ (`det_sonicMatrixA`), satisfying $\mathrm{sonicDetT2} > 0$,
  $4\,\mathrm{sonicDetT2} + \mathrm{sonicDetT1} > 0$, and
  $4\,\mathrm{sonicDetT2} + 2\,\mathrm{sonicDetT1} > 0$ on Branch 1
  (`sonicDet_branch1_pos`).
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology Matrix

namespace Papers.arxiv_2107_12056

/-! ### 1. First-Order Sonic Polynomials and Bridge to `RightPolynomials` -/

section FirstOrderPolynomials

/-- First-order density Taylor polynomial (`\label{eq:rho1quad}`) in normalized variables
$R = y_* \rho_1 / \rho_0$ and $W = y_* \omega_1$. -/
def sonicRho1Quad (γ ω₀ R W : ℝ) : ℝ :=
  (γ - 1) * ω₀ ^ 2 * R ^ 2 - 2 * ω₀ * W * R + (γ - 1) * (ω₀ + 2 - γ) * R -
    2 * ω₀ * W + (γ - 1) * (2 - γ) * W / ω₀

theorem sonicRho1Quad_def (γ ω₀ R W : ℝ) :
    sonicRho1Quad γ ω₀ R W = (γ - 1) * ω₀ ^ 2 * R ^ 2 - 2 * ω₀ * W * R +
      (γ - 1) * (ω₀ + 2 - γ) * R - 2 * ω₀ * W + (γ - 1) * (2 - γ) * W / ω₀ := rfl

/-- First-order relative-velocity Taylor polynomial (`\label{eq:om1quad}`) in normalized variables
$R = y_* \rho_1 / \rho_0$ and $W = y_* \omega_1$. -/
def sonicOm1Quad (γ ω₀ R W : ℝ) : ℝ :=
  2 * ω₀ * W ^ 2 - (γ - 1) * ω₀ ^ 2 * R * W +
    W * (-2 * (4 - 3 * γ - 3 * ω₀) * ω₀ + (γ - 1) * (2 - γ)) +
    ((5 - 3 * γ) * ω₀ ^ 2 + (5 - 3 * γ) * (γ - 1) * ω₀ + (γ - 1) * (2 - γ)) * ω₀ * R -
    2 * (4 - 3 * γ - 3 * ω₀) * ω₀ ^ 2

theorem sonicOm1Quad_def (γ ω₀ R W : ℝ) :
    sonicOm1Quad γ ω₀ R W = 2 * ω₀ * W ^ 2 - (γ - 1) * ω₀ ^ 2 * R * W +
      W * (-2 * (4 - 3 * γ - 3 * ω₀) * ω₀ + (γ - 1) * (2 - γ)) +
      ((5 - 3 * γ) * ω₀ ^ 2 + (5 - 3 * γ) * (γ - 1) * ω₀ + (γ - 1) * (2 - γ)) * ω₀ * R -
      2 * (4 - 3 * γ - 3 * ω₀) * ω₀ ^ 2 := rfl

/-- Linear conservation constraint $R\omega_0 + W - (4 - 3\gamma - 3\omega_0)$
(`\label{eq:RWlinear}`). -/
def sonicRWLinear (γ ω₀ R W : ℝ) : ℝ := R * ω₀ + W - (4 - 3 * γ - 3 * ω₀)

theorem sonicRWLinear_def (γ ω₀ R W : ℝ) :
    sonicRWLinear γ ω₀ R W = R * ω₀ + W - (4 - 3 * γ - 3 * ω₀) := rfl

/-- Reduced quadratic polynomial in $R$ (`\label{eq:Rquadratic}`) after substituting
$W = 4 - 3\gamma - 3\omega_0 - \omega_0 R$. -/
def sonicRQuad (γ ω₀ R : ℝ) : ℝ :=
  (2 * ω₀ * (R + 1) - (γ - 1) * (2 - γ) / ω₀) * (4 - 3 * γ - 3 * ω₀ - ω₀ * R) -
    ((γ - 1) * ω₀ ^ 2 * R ^ 2 + (γ - 1) * (ω₀ + 2 - γ) * R)

theorem sonicRQuad_def (γ ω₀ R : ℝ) :
    sonicRQuad γ ω₀ R =
      (2 * ω₀ * (R + 1) - (γ - 1) * (2 - γ) / ω₀) * (4 - 3 * γ - 3 * ω₀ - ω₀ * R) -
        ((γ - 1) * ω₀ ^ 2 * R ^ 2 + (γ - 1) * (ω₀ + 2 - γ) * R) := rfl

@[simp, grind =]
theorem sonicRho1Quad_zero_right (γ ω₀ : ℝ) : sonicRho1Quad γ ω₀ 0 0 = 0 := by
  simp [sonicRho1Quad_def]

@[simp, grind =]
theorem sonicOm1Quad_zero_omega_zero_W (γ R : ℝ) : sonicOm1Quad γ 0 R 0 = 0 := by
  simp [sonicOm1Quad_def]

@[simp, grind =]
theorem sonicRWLinear_eq_zero_iff (γ ω₀ R W : ℝ) :
    sonicRWLinear γ ω₀ R W = 0 ↔ W = 4 - 3 * γ - 3 * ω₀ - ω₀ * R := by
  rw [sonicRWLinear_def]; constructor <;> intro h <;> linarith

/-- Along $W = 4 - 3\gamma - 3\omega_0 - \omega_0 R$, `sonicRho1Quad` equals `-sonicRQuad`. -/
theorem sonicRho1Quad_of_linear (γ ω₀ R : ℝ) :
    sonicRho1Quad γ ω₀ R (4 - 3 * γ - 3 * ω₀ - ω₀ * R) = -sonicRQuad γ ω₀ R := by
  rw [sonicRho1Quad_def, sonicRQuad_def]; ring

/-- Along $W = 4 - 3\gamma - 3\omega_0 - \omega_0 R$ with $\omega_0 \ne 0$, `sonicOm1Quad` equals
$-\omega_0 \cdot \mathrm{sonicRQuad}$. -/
theorem sonicOm1Quad_of_linear {γ ω₀ R : ℝ} (hω₀ : ω₀ ≠ 0) :
    sonicOm1Quad γ ω₀ R (4 - 3 * γ - 3 * ω₀ - ω₀ * R) = -ω₀ * sonicRQuad γ ω₀ R := by
  rw [sonicOm1Quad_def, sonicRQuad_def]; field_simp [hω₀]; ring

/-- Exact algebraic bridge between `rightAuxQMinus` and `sonicRQuad`: for $\gamma \ne 2$ and
$\omega_0 \ne 0$, $Q_m^-(\omega_0) = -\omega_0 \, \mathrm{sonicRQuad}(\gamma, \omega_0,
-m / (2 - \gamma))$. -/
theorem rightAuxQMinus_eq_neg_omega_mul_sonicRQuad {γ m ω₀ : ℝ} (hγ : γ ≠ 2) (hω₀ : ω₀ ≠ 0) :
    rightAuxQMinus γ m ω₀ = -ω₀ * sonicRQuad γ ω₀ (-m / (2 - γ)) := by
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [rightAuxQMinus_def, rightAuxQ_def, sonicRQuad_def]; field_simp [h2γ, hω₀]; ring

end FirstOrderPolynomials

/-! ### 2. Repaired Branch Discriminant $s(\omega_0)$ and Certified Strict Positivity -/

section BranchDiscriminant

open Polynomial

/-- Repaired branch discriminant $s(\omega_0)$ of `\label{eq:Rquadratic}` (`\label{L:BRANCHES}`,
Appendix C.1). -/
def sonicBranchDisc (γ ω₀ : ℝ) : ℝ :=
  -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) +
    (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3) * ω₀ -
    8 * (14 - 15 * γ + 3 * γ ^ 2) * ω₀ ^ 2 + 8 * (5 - 3 * γ) * ω₀ ^ 3

theorem sonicBranchDisc_def (γ ω₀ : ℝ) :
    sonicBranchDisc γ ω₀ = -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) +
      (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3) * ω₀ -
      8 * (14 - 15 * γ + 3 * γ ^ 2) * ω₀ ^ 2 + 8 * (5 - 3 * γ) * ω₀ ^ 3 := rfl

@[simp, grind =]
theorem sonicBranchDisc_one (ω₀ : ℝ) : sonicBranchDisc 1 ω₀ = 4 * ω₀ * (2 * ω₀ - 1) ^ 2 := by
  rw [sonicBranchDisc_def]; ring

@[simp, grind =]
theorem sonicBranchDisc_friedman (γ : ℝ) :
    sonicBranchDisc γ ((4 - 3 * γ) / 3) = (5 - 3 * γ) ^ 2 * (4 - 3 * γ) / 27 := by
  rw [sonicBranchDisc_def]; ring

private def certDiscS : List (List ℤ) :=
  [[32, -97, -18, 47], [57, 110, -47, -36], [-112, 0, 48], [40, -24]]

private def certDiscSw : List (List ℤ) :=
  [[57, 110, -47, -36], [-224, 0, 96], [120, -72]]

private def certDiscSg : List (List ℤ) :=
  [[-40, -40, 120, -48], [-114, 146, -36], [120, -48], [-24]]

private lemma eval_certDiscS (γ ω₀ : ℝ) :
    evalPoly2Int certDiscS (ω₀ + γ) γ = sonicBranchDisc γ ω₀ := by
  simp only [certDiscS, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons, evalPoly1Int_nil,
    sonicBranchDisc_def]; ring

private lemma eval_certDiscSw (γ ω₀ : ℝ) :
    evalPoly2Int certDiscSw (ω₀ + γ) γ = (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3) -
      16 * (14 - 15 * γ + 3 * γ ^ 2) * ω₀ + 24 * (5 - 3 * γ) * ω₀ ^ 2 := by
  simp only [certDiscSw, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]; ring

private lemma eval_certDiscSg (γ ω₀ : ℝ) :
    evalPoly2Int certDiscSg ω₀ γ = -8 * (6 * γ ^ 3 - 15 * γ ^ 2 + 5 * γ + 5) -
      (36 * γ ^ 2 - 146 * γ + 114) * ω₀ - 8 * (6 * γ - 15) * ω₀ ^ 2 - 24 * ω₀ ^ 3 := by
  simp only [certDiscSg, evalPoly2Int_cons, evalPoly2Int_nil, evalPoly1Int_cons,
    evalPoly1Int_nil]; ring

private lemma hasDerivAt_sonicBranchDisc_omega (γ x : ℝ) :
    HasDerivAt (sonicBranchDisc γ) (evalPoly2Int certDiscSw (x + γ) γ) x := by
  rw [funext (sonicBranchDisc_def γ), eval_certDiscSw]
  have h1 : HasDerivAt (fun w : ℝ ↦ -4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ) +
      (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3) * w)
      (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3) x := by
    simpa using ((hasDerivAt_id x).const_mul (57 - 114 * γ + 73 * γ ^ 2 - 12 * γ ^ 3)).const_add
      (-4 * (4 - 3 * γ) * (γ + 1) * (γ - 1) * (2 - γ))
  have h2 := (((hasDerivAt_id x).fun_pow 2).const_mul (8 * (14 - 15 * γ + 3 * γ ^ 2))).congr_deriv
    (show 8 * (14 - 15 * γ + 3 * γ ^ 2) * (2 * x ^ (2 - 1) * 1) =
      16 * (14 - 15 * γ + 3 * γ ^ 2) * x by ring)
  have h3 := (((hasDerivAt_id x).fun_pow 3).const_mul (8 * (5 - 3 * γ))).congr_deriv
    (show 8 * (5 - 3 * γ) * (3 * x ^ (3 - 1) * 1) = 24 * (5 - 3 * γ) * x ^ 2 by ring)
  exact (h1.fun_sub h2).fun_add h3

private lemma hasDerivAt_sonicBranchDisc_gamma (ω₀ g : ℝ) :
    HasDerivAt (fun γ ↦ sonicBranchDisc γ ω₀) (evalPoly2Int certDiscSg ω₀ g) g := by
  have hfun : (fun γ ↦ sonicBranchDisc γ ω₀) =
      fun γ ↦ (32 + 57 * ω₀ - 112 * ω₀ ^ 2 + 40 * ω₀ ^ 3) +
        (-40 - 114 * ω₀ + 120 * ω₀ ^ 2 - 24 * ω₀ ^ 3) * γ +
        (-20 + 73 * ω₀ - 24 * ω₀ ^ 2) * γ ^ 2 + (40 - 12 * ω₀) * γ ^ 3 - 12 * γ ^ 4 := by
    ext γ; rw [sonicBranchDisc_def]; ring
  rw [hfun, eval_certDiscSg]
  have h1 : HasDerivAt (fun γ : ℝ ↦ (32 + 57 * ω₀ - 112 * ω₀ ^ 2 + 40 * ω₀ ^ 3) +
      (-40 - 114 * ω₀ + 120 * ω₀ ^ 2 - 24 * ω₀ ^ 3) * γ)
      (-40 - 114 * ω₀ + 120 * ω₀ ^ 2 - 24 * ω₀ ^ 3) g := by
    simpa using ((hasDerivAt_id g).const_mul
      (-40 - 114 * ω₀ + 120 * ω₀ ^ 2 - 24 * ω₀ ^ 3)).const_add
      (32 + 57 * ω₀ - 112 * ω₀ ^ 2 + 40 * ω₀ ^ 3)
  have h2 := (((hasDerivAt_id g).fun_pow 2).const_mul (-20 + 73 * ω₀ - 24 * ω₀ ^ 2)).congr_deriv
    (show (-20 + 73 * ω₀ - 24 * ω₀ ^ 2) * (2 * g ^ (2 - 1) * 1) =
      2 * (-20 + 73 * ω₀ - 24 * ω₀ ^ 2) * g by ring)
  have h3 := (((hasDerivAt_id g).fun_pow 3).const_mul (40 - 12 * ω₀)).congr_deriv
    (show (40 - 12 * ω₀) * (3 * g ^ (3 - 1) * 1) = 3 * (40 - 12 * ω₀) * g ^ 2 by ring)
  have h4 := (((hasDerivAt_id g).fun_pow 4).const_mul 12).congr_deriv
    (show (12 : ℝ) * (4 * g ^ (4 - 1) * 1) = 48 * g ^ 3 by ring)
  exact (((h1.fun_add h2).fun_add h3).fun_sub h4).congr_deriv (by ring)

private lemma lt_of_hasDerivAt_pos_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hab : a < b) (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) :
    f a < f b := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x _ ↦ (hd x).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab hcont (fun x _ ↦ hd x)
  have hdiv : 0 < (f b - f a) / (b - a) := hslope ▸ hpos c (Set.Ioo_subset_Icc_self hc)
  rw [lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdiv; linarith

/-- Strict positivity of the branch discriminant $s(\omega_0)$ for all $\gamma \in (1, \frac{4}{3})$
and $\omega_0 \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ (`\label{L:BRANCHES}`, Appendix C.1). -/
theorem sonicBranchDisc_pos {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 < sonicBranchDisc γ ω₀ := by
  rcases hω₀ with ⟨hω_lo, hω_hi⟩
  by_cases hg_hi : 21 / 20 ≤ γ
  · have hend : 0 < sonicBranchDisc γ ((4 - 3 * γ) / 3) := by
      rw [sonicBranchDisc_friedman]
      exact div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by norm_num)
    rcases eq_or_lt_of_le hω_lo with h_eq | hω_gt
    · exact h_eq ▸ hend
    · linarith [lt_of_hasDerivAt_pos_Icc (hasDerivAt_sonicBranchDisc_omega γ) hω_gt
        (fun x hx ↦ evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
          (by decide) (by decide) (cs := certDiscSw) (Dx := 3) (Lx := 4) (Hx := 6)
          (Dy := 60) (Ly := 63) (Hy := 80) (by decide)
          (x := x + γ) (y := γ) (by norm_num; linarith [hx.1]) (by norm_num; linarith [hx.2])
          (by norm_num; linarith) (by norm_num; linarith))]
  · push Not at hg_hi
    by_cases hw_lo : ω₀ ≤ 2 / 5
    · have hp := evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
        (by decide) (by decide) (cs := certDiscS) (Dx := 60) (Lx := 80) (Hx := 87)
        (Dy := 20) (Ly := 20) (Hy := 21) (by decide)
        (x := ω₀ + γ) (y := γ) (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      rwa [eval_certDiscS] at hp
    · push Not at hw_lo
      have hbase : 0 ≤ sonicBranchDisc 1 ω₀ := by rw [sonicBranchDisc_one]; positivity
      linarith [lt_of_hasDerivAt_pos_Icc (hasDerivAt_sonicBranchDisc_gamma ω₀) hγ1
        (fun g hg ↦ evalPoly2Int_pos_of_checkBoxPos2Int (by decide) (by decide)
          (by decide) (by decide) (cs := certDiscSg) (Dx := 5) (Lx := 2) (Hx := 5)
          (Dy := 20) (Ly := 20) (Hy := 21) (by decide)
          (x := ω₀) (y := g) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith [hg.1]) (by norm_num; linarith [hg.2]))]

end BranchDiscriminant

/-! ### 3. Two Solution Branches, Isothermal Limits, and LPH First-Order Functions -/

section SolutionBranches

/-- First (physical LPH) branch $R_1(\gamma, \omega_0)$ solving `\label{eq:Rquadratic}`
(`\label{E:R1}`). -/
def sonicBranchR1 (γ ω₀ : ℝ) : ℝ :=
  ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 - Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) /
    (2 * ω₀ ^ 3 * (γ + 1))

theorem sonicBranchR1_def (γ ω₀ : ℝ) :
    sonicBranchR1 γ ω₀ =
      ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 - Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) /
        (2 * ω₀ ^ 3 * (γ + 1)) := rfl

/-- Second branch $R_2(\gamma, \omega_0)$ solving `\label{eq:Rquadratic}` (`\label{E:R2}`). -/
def sonicBranchR2 (γ ω₀ : ℝ) : ℝ :=
  ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 + Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) /
    (2 * ω₀ ^ 3 * (γ + 1))

theorem sonicBranchR2_def (γ ω₀ : ℝ) :
    sonicBranchR2 γ ω₀ =
      ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 + Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) /
        (2 * ω₀ ^ 3 * (γ + 1)) := rfl

/-- First branch $W_1(\gamma, \omega_0) = 4 - 3\gamma - 3\omega_0 - \omega_0 R_1(\gamma, \omega_0)$
(`\label{eq:W1(R1)}`). -/
def sonicBranchW1 (γ ω₀ : ℝ) : ℝ := 4 - 3 * γ - 3 * ω₀ - ω₀ * sonicBranchR1 γ ω₀

theorem sonicBranchW1_def (γ ω₀ : ℝ) :
    sonicBranchW1 γ ω₀ = 4 - 3 * γ - 3 * ω₀ - ω₀ * sonicBranchR1 γ ω₀ := rfl

/-- Second branch $W_2(\gamma, \omega_0) = 4 - 3\gamma - 3\omega_0 - \omega_0 R_2(\gamma, \omega_0)$
(`\label{eq:W1(R1)}`). -/
def sonicBranchW2 (γ ω₀ : ℝ) : ℝ := 4 - 3 * γ - 3 * ω₀ - ω₀ * sonicBranchR2 γ ω₀

theorem sonicBranchW2_def (γ ω₀ : ℝ) :
    sonicBranchW2 γ ω₀ = 4 - 3 * γ - 3 * ω₀ - ω₀ * sonicBranchR2 γ ω₀ := rfl

/-- $y_*$-indexed normalized first-order density coefficient $R_1(\gamma, \omega_0(\gamma, y_*))$
(`\label{def:LPH}`). -/
def lphR1 (γ y_star : ℝ) : ℝ := sonicBranchR1 γ (sonicOmega0 γ y_star)

theorem lphR1_def (γ y_star : ℝ) : lphR1 γ y_star = sonicBranchR1 γ (sonicOmega0 γ y_star) := rfl

/-- $y_*$-indexed normalized first-order velocity coefficient $W_1(\gamma, \omega_0(\gamma, y_*))$
(`\label{def:LPH}`). -/
def lphW1 (γ y_star : ℝ) : ℝ := sonicBranchW1 γ (sonicOmega0 γ y_star)

theorem lphW1_def (γ y_star : ℝ) : lphW1 γ y_star = sonicBranchW1 γ (sonicOmega0 γ y_star) := rfl

/-- First-order density Taylor coefficient $\rho_1 = \rho_0 R_1 / y_*$ (`\label{E:RWCOND}`). -/
def lphRho1 (γ y_star : ℝ) : ℝ := sonicRho0 γ y_star * lphR1 γ y_star / y_star

theorem lphRho1_def (γ y_star : ℝ) :
    lphRho1 γ y_star = sonicRho0 γ y_star * lphR1 γ y_star / y_star := rfl

/-- First-order relative-velocity Taylor coefficient $\omega_1 = W_1 / y_*$ (`\label{E:RWCOND}`). -/
def lphOmega1 (γ y_star : ℝ) : ℝ := lphW1 γ y_star / y_star

theorem lphOmega1_def (γ y_star : ℝ) : lphOmega1 γ y_star = lphW1 γ y_star / y_star := rfl

private lemma sonicOmega0_mem_explicit {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicOmega0 γ y_star ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := by
  have hm := sonicOmega0_mem_Icc hγ1 hγ2 hy
  rwa [friedmanOmega_def, farFieldOmega_def] at hm

/-- Exact root factorization of `sonicRQuad` whenever $\gamma + 1 \ne 0$, $\omega_0 \ne 0$, and
$\omega_0^3 s(\omega_0) \ge 0$. -/
theorem sonicRQuad_eq_factor_of_nonneg {γ ω₀ : ℝ} (R : ℝ)
    (hγ : γ + 1 ≠ 0) (hω₀ : ω₀ ≠ 0) (hdisc : 0 ≤ ω₀ ^ 3 * sonicBranchDisc γ ω₀) :
    sonicRQuad γ ω₀ R =
      -(γ + 1) * ω₀ ^ 2 * (R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀) := by
  have hD : 2 * ω₀ ^ 3 * (γ + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hω₀)) hγ
  have hprod : (R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀) =
      ((R * (2 * ω₀ ^ 3 * (γ + 1)) - ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3)) ^ 2 -
        Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀) ^ 2) / (2 * ω₀ ^ 3 * (γ + 1)) ^ 2 := by
    rw [sonicBranchR1_def, sonicBranchR2_def]; field_simp [hD]; ring
  rw [Real.sq_sqrt hdisc] at hprod
  rw [mul_assoc, hprod, sonicRQuad_def, sonicBranchDisc_def]; field_simp [hγ, hω₀]; ring

/-- Exact root factorization of `sonicRQuad` on $\gamma \in (1, \frac{4}{3})$ and
$\omega_0 \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ (`\label{L:BRANCHES}`). -/
theorem sonicRQuad_eq_factor {γ ω₀ : ℝ} (R : ℝ)
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicRQuad γ ω₀ R =
      -(γ + 1) * ω₀ ^ 2 * (R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀) := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  exact sonicRQuad_eq_factor_of_nonneg R (by linarith) hω_pos.ne'
    (mul_nonneg (pow_nonneg hω_pos.le 3) (sonicBranchDisc_pos hγ1 hγ2 hω₀).le)

/-- Strict separation $R_1(\gamma, \omega_0) < R_2(\gamma, \omega_0)$ (`\label{L:BRANCHES}`). -/
theorem sonicBranchR1_lt_sonicBranchR2 {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ < sonicBranchR2 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hrt : 0 < Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos hω_pos 3) (sonicBranchDisc_pos hγ1 hγ2 hω₀))
  have hden : 0 < 2 * ω₀ ^ 3 * (γ + 1) := mul_pos (mul_pos two_pos (pow_pos hω_pos 3)) (by linarith)
  rw [sonicBranchR1_def, sonicBranchR2_def, div_lt_div_iff_of_pos_right hden]; linarith

/-- Root characterization `sonicRQuad γ ω₀ R = 0 ↔ R = R_1 ∨ R = R_2`. -/
theorem sonicRQuad_eq_zero_iff {γ ω₀ R : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicRQuad γ ω₀ R = 0 ↔ R = sonicBranchR1 γ ω₀ ∨ R = sonicBranchR2 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hpre : -(γ + 1) * ω₀ ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by linarith)) (sq_pos_of_pos hω_pos).ne'
  rw [sonicRQuad_eq_factor R hγ1 hγ2 hω₀, mul_assoc, mul_eq_zero, or_iff_right hpre,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Positivity characterization `0 < sonicRQuad γ ω₀ R ↔ R_1 < R ∧ R < R_2`. -/
theorem sonicRQuad_pos_iff {γ ω₀ R : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 < sonicRQuad γ ω₀ R ↔ sonicBranchR1 γ ω₀ < R ∧ R < sonicBranchR2 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hlt := sonicBranchR1_lt_sonicBranchR2 hγ1 hγ2 hω₀
  have hpre : 0 < (γ + 1) * ω₀ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hω_pos)
  rw [sonicRQuad_eq_factor R hγ1 hγ2 hω₀,
    show -(γ + 1) * ω₀ ^ 2 * (R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀) =
      ((γ + 1) * ω₀ ^ 2) * ((R - sonicBranchR1 γ ω₀) * (sonicBranchR2 γ ω₀ - R)) by ring,
    mul_pos_iff_of_pos_left hpre, mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) (fun ⟨h1, h2⟩ ↦ by linarith),
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩⟩

/-- Negativity characterization `sonicRQuad γ ω₀ R < 0 ↔ R < R_1 ∨ R_2 < R`. -/
theorem sonicRQuad_neg_iff {γ ω₀ R : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicRQuad γ ω₀ R < 0 ↔ R < sonicBranchR1 γ ω₀ ∨ sonicBranchR2 γ ω₀ < R := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hlt := sonicBranchR1_lt_sonicBranchR2 hγ1 hγ2 hω₀
  have hpre : 0 < (γ + 1) * ω₀ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hω_pos)
  rw [sonicRQuad_eq_factor R hγ1 hγ2 hω₀,
    show -(γ + 1) * ω₀ ^ 2 * (R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀) =
      -((γ + 1) * ω₀ ^ 2 * ((R - sonicBranchR1 γ ω₀) * (R - sonicBranchR2 γ ω₀))) by ring,
    neg_lt_zero, mul_pos_iff_of_pos_left hpre, mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ Or.inr (by linarith)) (fun ⟨h1, _⟩ ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr ⟨by linarith, by linarith⟩)
      (fun h2 ↦ Or.inl ⟨by linarith, by linarith⟩)⟩

/-- Complete classification of solutions $(R, W)$ of the first-order sonic system
(`\label{L:BRANCHES}`). -/
theorem sonicFirstOrder_iff_eq_branch {γ ω₀ R W : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    (sonicRho1Quad γ ω₀ R W = 0 ∧ sonicOm1Quad γ ω₀ R W = 0 ∧ sonicRWLinear γ ω₀ R W = 0) ↔
      (R = sonicBranchR1 γ ω₀ ∧ W = sonicBranchW1 γ ω₀) ∨
        (R = sonicBranchR2 γ ω₀ ∧ W = sonicBranchW2 γ ω₀) := by
  have hω_ne : ω₀ ≠ 0 := by linarith [hω₀.1]
  rw [sonicRWLinear_eq_zero_iff]
  constructor
  · rintro ⟨hRho, _, rfl⟩
    rw [sonicRho1Quad_of_linear, neg_eq_zero, sonicRQuad_eq_zero_iff hγ1 hγ2 hω₀] at hRho
    exact hRho.imp (fun h ↦ ⟨h, h ▸ (sonicBranchW1_def γ ω₀).symm⟩)
      (fun h ↦ ⟨h, h ▸ (sonicBranchW2_def γ ω₀).symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hR0 := (sonicRQuad_eq_zero_iff hγ1 hγ2 hω₀).mpr (Or.inl rfl)
      rw [sonicBranchW1_def, sonicRho1Quad_of_linear, sonicOm1Quad_of_linear hω_ne, hR0]; simp
    · have hR0 := (sonicRQuad_eq_zero_iff hγ1 hγ2 hω₀).mpr (Or.inr rfl)
      rw [sonicBranchW2_def, sonicRho1Quad_of_linear, sonicOm1Quad_of_linear hω_ne, hR0]; simp

/-- $y_*$-indexed classification of first-order sonic solutions at
$\omega_0 = \mathrm{sonicOmega0}(\gamma, y_*)$ for $y_* \in [y_f(\gamma), y_F(\gamma)]$
(`\label{L:BRANCHES}`). -/
theorem sonicFirstOrder_lph_iff {γ y_star R W : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (sonicRho1Quad γ (sonicOmega0 γ y_star) R W = 0 ∧
        sonicOm1Quad γ (sonicOmega0 γ y_star) R W = 0 ∧
        sonicRWLinear γ (sonicOmega0 γ y_star) R W = 0) ↔
      (R = lphR1 γ y_star ∧ W = lphW1 γ y_star) ∨
        (R = sonicBranchR2 γ (sonicOmega0 γ y_star) ∧
          W = sonicBranchW2 γ (sonicOmega0 γ y_star)) := by
  rw [lphR1_def, lphW1_def]
  exact sonicFirstOrder_iff_eq_branch hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)

private lemma sqrt_omega_cube_disc_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Real.sqrt (ω₀ ^ 3 * sonicBranchDisc 1 ω₀) = 2 * ω₀ ^ 2 * |1 - 2 * ω₀| := by
  have heq : ω₀ ^ 3 * sonicBranchDisc 1 ω₀ = (2 * ω₀ ^ 2 * (1 - 2 * ω₀)) ^ 2 := by
    rw [sonicBranchDisc_one]; ring
  rw [heq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos (sq_pos_of_pos hω₀))]

private lemma continuousAt_sonicBranch_signed (s : ℝ) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ContinuousAt (fun γ ↦
      ((9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 + s * Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) /
        (2 * ω₀ ^ 3 * (γ + 1))) 1 := by
  have hc_disc : Continuous (fun γ ↦ sonicBranchDisc γ ω₀) := by
    rw [funext (fun γ ↦ sonicBranchDisc_def γ ω₀)]; fun_prop
  refine ContinuousAt.div ?_ (by fun_prop) (by positivity)
  exact (by fun_prop : Continuous fun γ : ℝ ↦ (9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3).continuousAt.add
    ((continuous_const.mul ((continuous_const.mul hc_disc).sqrt)).continuousAt)

/-- Isothermal limit $\gamma \to 1^+$ of $R_1(\gamma, \omega_0)$ for $\omega_0 > 0$
(`\label{subsec:LPH}`). -/
theorem tendsto_sonicBranchR1_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (fun γ ↦ sonicBranchR1 γ ω₀) (𝓝[>] 1)
      (𝓝 ((1 - 4 * ω₀ - |1 - 2 * ω₀|) / (2 * ω₀))) := by
  have hcont : ContinuousAt (fun γ ↦ sonicBranchR1 γ ω₀) 1 := by
    simpa [sonicBranchR1_def, sub_eq_add_neg] using continuousAt_sonicBranch_signed (-1) hω₀
  have hval : sonicBranchR1 1 ω₀ = (1 - 4 * ω₀ - |1 - 2 * ω₀|) / (2 * ω₀) := by
    rw [sonicBranchR1_def, sqrt_omega_cube_disc_one hω₀]; field_simp [hω₀.ne']; ring
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Isothermal limit $\gamma \to 1^+$ of $R_2(\gamma, \omega_0)$ for $\omega_0 > 0$
(`\label{subsec:LPH}`). -/
theorem tendsto_sonicBranchR2_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (fun γ ↦ sonicBranchR2 γ ω₀) (𝓝[>] 1)
      (𝓝 ((1 - 4 * ω₀ + |1 - 2 * ω₀|) / (2 * ω₀))) := by
  have hcont : ContinuousAt (fun γ ↦ sonicBranchR2 γ ω₀) 1 := by
    simpa [sonicBranchR2_def] using continuousAt_sonicBranch_signed 1 hω₀
  have hval : sonicBranchR2 1 ω₀ = (1 - 4 * ω₀ + |1 - 2 * ω₀|) / (2 * ω₀) := by
    rw [sonicBranchR2_def, sqrt_omega_cube_disc_one hω₀]; field_simp [hω₀.ne']; ring
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Isothermal limit $\gamma \to 1^+$ of $W_1(\gamma, \omega_0)$ for $\omega_0 > 0$
(`\label{subsec:LPH}`). -/
theorem tendsto_sonicBranchW1_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (fun γ ↦ sonicBranchW1 γ ω₀) (𝓝[>] 1)
      (𝓝 ((1 - 2 * ω₀ + |1 - 2 * ω₀|) / 2)) := by
  have h1 : Tendsto (fun γ : ℝ ↦ 4 - 3 * γ - 3 * ω₀) (𝓝[>] 1) (𝓝 (4 - 3 * 1 - 3 * ω₀)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds
  have hsub := h1.sub ((tendsto_const_nhds (x := ω₀)).mul (tendsto_sonicBranchR1_one hω₀))
  have heq : 4 - 3 * (1 : ℝ) - 3 * ω₀ - ω₀ * ((1 - 4 * ω₀ - |1 - 2 * ω₀|) / (2 * ω₀)) =
      (1 - 2 * ω₀ + |1 - 2 * ω₀|) / 2 := by field_simp [hω₀.ne']; ring
  rw [heq] at hsub
  simpa only [sonicBranchW1_def] using hsub

/-- On $\omega_0 \in (0, \frac{1}{2}]$, $W_1(\gamma, \omega_0) \to 1 - 2\omega_0$ as
$\gamma \to 1^+$ (`\label{subsec:LPH}`). -/
theorem tendsto_sonicBranchW1_one_of_le_half {ω₀ : ℝ} (hω₀ : 0 < ω₀) (hω_hi : ω₀ ≤ 1 / 2) :
    Tendsto (fun γ ↦ sonicBranchW1 γ ω₀) (𝓝[>] 1) (𝓝 (1 - 2 * ω₀)) := by
  have habs : (1 - 2 * ω₀ + |1 - 2 * ω₀|) / 2 = 1 - 2 * ω₀ := by
    rw [abs_of_nonneg (by linarith)]; ring
  exact habs ▸ tendsto_sonicBranchW1_one hω₀

/-- `sonicBranchR1 γ` is continuous on $(0, \infty)$ whenever $\gamma + 1 \ne 0$. -/
theorem sonicBranchR1_continuousOn {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    ContinuousOn (sonicBranchR1 γ) (Set.Ioi 0) := by
  rw [funext (sonicBranchR1_def γ)]
  have hc_disc : Continuous (sonicBranchDisc γ) := by
    rw [funext (sonicBranchDisc_def γ)]; fun_prop
  have hc_num : Continuous (fun ω₀ : ℝ ↦
      (9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3 - Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀)) :=
    (by fun_prop : Continuous fun ω₀ : ℝ ↦ (9 - 7 * γ) * ω₀ ^ 2 - 8 * ω₀ ^ 3).sub
      (((continuous_pow 3).mul hc_disc).sqrt)
  exact hc_num.continuousOn.div (by fun_prop) fun ω₀ hω₀ ↦
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_pos hω₀ 3).ne') hγ

/-- `sonicBranchW1 γ` is continuous on $(0, \infty)$ whenever $\gamma + 1 \ne 0$. -/
theorem sonicBranchW1_continuousOn {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    ContinuousOn (sonicBranchW1 γ) (Set.Ioi 0) := by
  rw [funext (sonicBranchW1_def γ)]
  exact (by fun_prop : ContinuousOn (fun ω₀ : ℝ ↦ 4 - 3 * γ - 3 * ω₀) (Set.Ioi 0)).sub
    (continuousOn_id.mul (sonicBranchR1_continuousOn hγ))

/-- `lphR1 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$ for $\gamma \in (1, \frac{4}{3})$. -/
theorem lphR1_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (lphR1 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :=
  (sonicBranchR1_continuousOn (by linarith)).comp (sonicOmega0_continuousOn hγ1 hγ2)
    fun _ hy ↦ sonicOmega0_pos hγ1 hγ2 hy

/-- `lphW1 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$ for $\gamma \in (1, \frac{4}{3})$. -/
theorem lphW1_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (lphW1 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :=
  (sonicBranchW1_continuousOn (by linarith)).comp (sonicOmega0_continuousOn hγ1 hγ2)
    fun _ hy ↦ sonicOmega0_pos hγ1 hγ2 hy

/-- `lphRho1 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$ for $\gamma \in (1, \frac{4}{3})$. -/
theorem lphRho1_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (lphRho1 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  rw [funext (lphRho1_def γ)]
  exact ((sonicRho0_continuousOn hγ1 hγ2).mul (lphR1_continuousOn hγ1 hγ2)).div continuousOn_id
    fun _ hy ↦ (lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1).ne'

/-- `lphOmega1 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$ for
$\gamma \in (1, \frac{4}{3})$. -/
theorem lphOmega1_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (lphOmega1 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  rw [funext (lphOmega1_def γ)]
  exact (lphW1_continuousOn hγ1 hγ2).div continuousOn_id
    fun _ hy ↦ (lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1).ne'

end SolutionBranches

/-! ### 4. Quantitative Estimates on $(R_1, W_1)$ (`\label{prop:R1W1}`) -/

section BranchBoundsProp

/-- Strict separation $R_1(\gamma, \omega_0) < -\frac{1}{2 - \gamma} < R_2(\gamma, \omega_0)$
(`\label{prop:R1W1}`). -/
theorem sonicBranchR1_lt_neg_one_div_and_lt_R2 {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ < -1 / (2 - γ) ∧ -1 / (2 - γ) < sonicBranchR2 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hq := rightAuxQMinus_one_neg hγ1 hγ2 hω₀.1 hω₀.2
  rw [rightAuxQMinus_eq_neg_omega_mul_sonicRQuad (by linarith) hω_pos.ne'] at hq
  exact (sonicRQuad_pos_iff hγ1 hγ2 hω₀).mp (by nlinarith)

/-- Upper bound $R_1(\gamma, \omega_0) < -\frac{1}{2 - \gamma}$ (`\label{prop:R1W1}`). -/
theorem sonicBranchR1_lt_neg_one_div {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ < -1 / (2 - γ) :=
  (sonicBranchR1_lt_neg_one_div_and_lt_R2 hγ1 hγ2 hω₀).1

/-- Negativity $R_1(\gamma, \omega_0) < 0$ on $[\frac{4 - 3\gamma}{3}, 2 - \gamma]$. -/
theorem sonicBranchR1_neg {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ < 0 := by
  linarith [sonicBranchR1_lt_neg_one_div hγ1 hγ2 hω₀,
    div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) (show 0 < 2 - γ by linarith)]

/-- Lower bound $-\frac{4}{(4 - 3\gamma)(2 - \gamma)} < R_1(\gamma, \omega_0)$
(`\label{prop:R1W1}`). -/
theorem neg_four_div_lt_sonicBranchR1 {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    -4 / ((4 - 3 * γ) * (2 - γ)) < sonicBranchR1 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have hq := rightAuxQMinus_critical_pos hγ1 hγ2 hω₀.1
  have harg : -(4 / (4 - 3 * γ)) / (2 - γ) = -4 / ((4 - 3 * γ) * (2 - γ)) := by
    rw [neg_div, div_div, neg_div]
  rw [rightAuxQMinus_eq_neg_omega_mul_sonicRQuad (by linarith) hω_pos.ne', harg] at hq
  rcases (sonicRQuad_neg_iff hγ1 hγ2 hω₀).mp (by nlinarith) with hlt | hgt
  · exact hlt
  · exfalso
    have hR2 := (sonicBranchR1_lt_neg_one_div_and_lt_R2 hγ1 hγ2 hω₀).2
    have h1 : 1 < 4 / (4 - 3 * γ) := by rw [one_lt_div h43]; linarith
    have hcmp : -4 / ((4 - 3 * γ) * (2 - γ)) < -1 / (2 - γ) := by
      rw [← harg, div_lt_div_iff_of_pos_right h2γ]; linarith
    linarith

private lemma rightAuxQMinus_ten_ninths_left :
    rightAuxQMinus (10 / 9) (2 * (10 / 9) / (10 / 9 + 1)) ((4 - 3 * (10 / 9)) / 3) = 0 := by
  linarith [rightAuxQMinus_left_endpoint (γ := (10 : ℝ) / 9)
    (m := 2 * (10 / 9) / (10 / 9 + 1)) (by norm_num)]

private lemma sonicBranchR1_ten_ninths_friedman :
    sonicBranchR1 (10 / 9) ((4 - 3 * (10 / 9)) / 3) =
      -2 * (10 / 9) / ((2 - 10 / 9) * (10 / 9 + 1)) := by
  have hmem : ((4 - 3 * (10 / 9 : ℝ)) / 3) ∈
      Set.Icc ((4 - 3 * (10 / 9 : ℝ)) / 3) (2 - 10 / 9) := ⟨le_rfl, by norm_num⟩
  have h0 := rightAuxQMinus_ten_ninths_left
  rw [rightAuxQMinus_eq_neg_omega_mul_sonicRQuad (by norm_num) (by norm_num)] at h0
  have harg : -(2 * (10 / 9 : ℝ) / (10 / 9 + 1)) / (2 - 10 / 9) =
      -2 * (10 / 9) / ((2 - 10 / 9) * (10 / 9 + 1)) := by norm_num
  rw [harg] at h0
  have hR0 : sonicRQuad (10 / 9) ((4 - 3 * (10 / 9)) / 3)
      (-2 * (10 / 9) / ((2 - 10 / 9) * (10 / 9 + 1))) = 0 := by linarith
  rcases (sonicRQuad_eq_zero_iff (by norm_num) (by norm_num) hmem).mp hR0 with heq | heq
  · exact heq.symm
  · exfalso
    linarith [(sonicBranchR1_lt_neg_one_div_and_lt_R2 (by norm_num) (by norm_num) hmem).2]

/-- Sharp refined upper bound $R_1(\gamma, \omega_0) < -\frac{2\gamma}{(2 - \gamma)(\gamma + 1)}$
for $\gamma \in [\frac{10}{9}, \frac{4}{3})$ (`\label{prop:R1W1}`). -/
theorem sonicBranchR1_lt_of_ten_ninths_le_iff {γ ω₀ : ℝ}
    (hγ109 : 10 / 9 ≤ γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ < -2 * γ / ((2 - γ) * (γ + 1)) ↔
      10 / 9 < γ ∨ (4 - 3 * γ) / 3 < ω₀ := by
  have hγ1 : 1 < γ := by linarith
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hgp1 : 0 < γ + 1 := by linarith
  have harg : -(2 * γ / (γ + 1)) / (2 - γ) = -2 * γ / ((2 - γ) * (γ + 1)) := by
    rw [neg_div, div_div, mul_comm (γ + 1) (2 - γ), ← neg_div, neg_mul]
  constructor
  · intro hlt
    by_contra hnot; push Not at hnot
    have hγ_eq : γ = 10 / 9 := le_antisymm hnot.1 hγ109
    have hω_eq : ω₀ = (4 - 3 * γ) / 3 := le_antisymm hnot.2 hω₀.1
    rw [hω_eq, hγ_eq, sonicBranchR1_ten_ninths_friedman] at hlt
    exact lt_irrefl _ hlt
  · intro hcond
    have hq_neg : rightAuxQMinus γ (2 * γ / (γ + 1)) ω₀ < 0 := by
      rcases eq_or_lt_of_le hγ109 with rfl | hgt
      · exact rightAuxQMinus_neg_of_le_at_left hγ1 hγ2 (by norm_num) le_rfl le_rfl
          rightAuxQMinus_ten_ninths_left.le (hcond.resolve_left (lt_irrefl _)) hω₀.2
      · obtain ⟨δ₀, hδ₀, hneg⟩ := rightAuxQMinus_neg_of_gt_ten_ninths hgt hγ2
        exact hneg ω₀ hω₀ (2 * γ / (γ + 1)) ⟨by rw [le_div_iff₀ hgp1]; linarith, by linarith⟩
    rw [rightAuxQMinus_eq_neg_omega_mul_sonicRQuad (by linarith) hω_pos.ne', harg] at hq_neg
    exact ((sonicRQuad_pos_iff hγ1 hγ2 hω₀).mp (by nlinarith)).1

/-- Non-strict refined upper bound $R_1(\gamma, \omega_0) \le -\frac{2\gamma}{(2 - \gamma)
(\gamma + 1)}$ for $\gamma \in [\frac{10}{9}, \frac{4}{3})$ (`\label{prop:R1W1}`). -/
theorem sonicBranchR1_le_of_ten_ninths_le {γ ω₀ : ℝ}
    (hγ109 : 10 / 9 ≤ γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicBranchR1 γ ω₀ ≤ -2 * γ / ((2 - γ) * (γ + 1)) := by
  by_cases hcond : 10 / 9 < γ ∨ (4 - 3 * γ) / 3 < ω₀
  · exact ((sonicBranchR1_lt_of_ten_ninths_le_iff hγ109 hγ2 hω₀).mpr hcond).le
  · push Not at hcond
    rw [le_antisymm hcond.2 hω₀.1, le_antisymm hcond.1 hγ109, sonicBranchR1_ten_ninths_friedman]

/-- Exact evaluation $R_1(\gamma, 2 - \gamma) = -\frac{2}{2 - \gamma}$ (`\label{prop:R1W1}`). -/
@[simp, grind =]
theorem sonicBranchR1_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicBranchR1 γ (2 - γ) = -2 / (2 - γ) := by
  have h2γ : 0 < 2 - γ := by linarith
  have hmem : 2 - γ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := ⟨by linarith, le_rfl⟩
  have hR0 : sonicRQuad γ (2 - γ) (-2 / (2 - γ)) = 0 := by
    rw [sonicRQuad_def]; field_simp [h2γ.ne']; ring
  rcases (sonicRQuad_eq_zero_iff hγ1 hγ2 hmem).mp hR0 with heq | heq
  · exact heq.symm
  · exfalso
    linarith [(sonicBranchR1_lt_neg_one_div_and_lt_R2 hγ1 hγ2 hmem).2,
      div_lt_div_of_pos_right (show (-2 : ℝ) < -1 by norm_num) h2γ]

/-- Exact evaluation $W_1(\gamma, 2 - \gamma) = 0$ (`\label{prop:R1W1}`). -/
@[simp, grind =]
theorem sonicBranchW1_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicBranchW1 γ (2 - γ) = 0 := by
  have h2γ : 2 - γ ≠ 0 := by linarith
  rw [sonicBranchW1_def, sonicBranchR1_farField hγ1 hγ2]; field_simp [h2γ]; ring

/-- Strict positivity $0 < W_1(\gamma, \omega_0)$ on $[\frac{4 - 3\gamma}{3}, 2 - \gamma)$
(`\label{prop:R1W1}`). -/
theorem sonicBranchW1_pos {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω_lo : (4 - 3 * γ) / 3 ≤ ω₀) (hω_lt : ω₀ < 2 - γ) :
    0 < sonicBranchW1 γ ω₀ := by
  have hω_pos : 0 < ω₀ := by linarith
  have hmem : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := ⟨hω_lo, hω_lt.le⟩
  rcases eq_or_lt_of_le hω_lo with h_eq | hω_gt
  · rw [sonicBranchW1_def, show 4 - 3 * γ - 3 * ω₀ = 0 by linarith, zero_sub, neg_pos]
    exact mul_neg_of_pos_of_neg hω_pos (sonicBranchR1_neg hγ1 hγ2 hmem)
  · set R_star : ℝ := (4 - 3 * γ - 3 * ω₀) / ω₀
    have hR_star_neg : R_star < 0 := div_neg_of_neg_of_pos (by linarith) hω_pos
    have hquad_pos : 0 < sonicRQuad γ ω₀ R_star := by
      have hid : sonicRQuad γ ω₀ R_star = -(γ - 1) * R_star * (2 - γ - ω₀) * (3 * ω₀ + 1) := by
        simp only [sonicRQuad_def, R_star]; field_simp [hω_pos.ne']; ring
      rw [hid]
      exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (by linarith) hR_star_neg) (by linarith))
        (by linarith)
    have hR1_lt := ((sonicRQuad_pos_iff hγ1 hγ2 hmem).mp hquad_pos).1
    have hmul : ω₀ * sonicBranchR1 γ ω₀ < 4 - 3 * γ - 3 * ω₀ := by
      simpa only [R_star, mul_div_cancel₀ _ hω_pos.ne'] using mul_lt_mul_of_pos_left hR1_lt hω_pos
    rw [sonicBranchW1_def]; linarith

/-- Nonnegativity $0 \le W_1(\gamma, \omega_0)$ across $[\frac{4 - 3\gamma}{3}, 2 - \gamma]$. -/
theorem sonicBranchW1_nonneg {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 ≤ sonicBranchW1 γ ω₀ := by
  rcases eq_or_lt_of_le hω₀.2 with rfl | hlt
  · exact (sonicBranchW1_farField hγ1 hγ2).ge
  · exact (sonicBranchW1_pos hγ1 hγ2 hω₀.1 hlt).le

/-- Lower bound $-\frac{4}{(4 - 3\gamma)(2 - \gamma)} < \mathrm{lphR1}(\gamma, y_*)$
(`\label{prop:R1W1}`). -/
theorem neg_four_div_lt_lphR1 {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    -4 / ((4 - 3 * γ) * (2 - γ)) < lphR1 γ y_star :=
  neg_four_div_lt_sonicBranchR1 hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)

/-- Upper bound $\mathrm{lphR1}(\gamma, y_*) < -\frac{1}{2 - \gamma}$ (`\label{prop:R1W1}`). -/
theorem lphR1_lt_neg_one_div {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    lphR1 γ y_star < -1 / (2 - γ) :=
  sonicBranchR1_lt_neg_one_div hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)

/-- Negativity $\mathrm{lphR1}(\gamma, y_*) < 0$ on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem lphR1_neg {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    lphR1 γ y_star < 0 :=
  sonicBranchR1_neg hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)

/-- Negativity $\mathrm{lphRho1}(\gamma, y_*) < 0$ on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem lphRho1_neg {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    lphRho1 γ y_star < 0 := by
  rw [lphRho1_def]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sonicRho0_pos hγ1 hγ2 hy) (lphR1_neg hγ1 hγ2 hy))
    (lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1)

/-- Refined upper bound $\mathrm{lphR1}(\gamma, y_*) \le -\frac{2\gamma}{(2 - \gamma)(\gamma + 1)}$
for $\gamma \in [\frac{10}{9}, \frac{4}{3})$ (`\label{prop:R1W1}`). -/
theorem lphR1_le_of_ten_ninths_le {γ y_star : ℝ} (hγ109 : 10 / 9 ≤ γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    lphR1 γ y_star ≤ -2 * γ / ((2 - γ) * (γ + 1)) :=
  sonicBranchR1_le_of_ten_ninths_le hγ109 hγ2 (sonicOmega0_mem_explicit (by linarith) hγ2 hy)

/-- Sharp characterization $\mathrm{lphR1}(\gamma, y_*) < -\frac{2\gamma}{(2 - \gamma)(\gamma + 1)}
\iff \frac{10}{9} < \gamma \lor y_* < y_F(\gamma)$ (`\label{prop:R1W1}`). -/
theorem lphR1_lt_of_ten_ninths_le_iff {γ y_star : ℝ} (hγ109 : 10 / 9 ≤ γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    lphR1 γ y_star < -2 * γ / ((2 - γ) * (γ + 1)) ↔
      10 / 9 < γ ∨ y_star < friedmanSonicPoint γ := by
  have hγ1 : 1 < γ := by linarith
  rw [lphR1_def,
    sonicBranchR1_lt_of_ten_ninths_le_iff hγ109 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)]
  have hF_mem : friedmanSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  rw [← friedmanOmega_def, ← sonicOmega0_friedman hγ1 hγ2]
  exact or_congr_right ⟨fun h ↦ lt_of_le_of_ne hy.2 (fun heq ↦ (heq ▸ h).false),
    fun h ↦ sonicOmega0_strictAntiOn hγ1 hγ2 hy hF_mem h⟩

/-- Exact evaluation $\mathrm{lphR1}(\gamma, y_f(\gamma)) = -\frac{2}{2 - \gamma}$
(`\label{prop:R1W1}`). -/
@[simp, grind =]
theorem lphR1_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphR1 γ (farFieldSonicPoint γ) = -2 / (2 - γ) := by
  rw [lphR1_def, sonicOmega0_farField hγ1 hγ2, farFieldOmega_def, sonicBranchR1_farField hγ1 hγ2]

/-- Exact evaluation $\mathrm{lphW1}(\gamma, y_f(\gamma)) = 0$ (`\label{prop:R1W1}`). -/
@[simp, grind =]
theorem lphW1_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphW1 γ (farFieldSonicPoint γ) = 0 := by
  rw [lphW1_def, sonicOmega0_farField hγ1 hγ2, farFieldOmega_def, sonicBranchW1_farField hγ1 hγ2]

/-- Exact evaluation $\mathrm{lphOmega1}(\gamma, y_f(\gamma)) = 0$. -/
@[simp, grind =]
theorem lphOmega1_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphOmega1 γ (farFieldSonicPoint γ) = 0 := by
  rw [lphOmega1_def, lphW1_farField hγ1 hγ2, zero_div]

/-- Strict positivity $0 < \mathrm{lphW1}(\gamma, y_*)$ for $y_* \in (y_f(\gamma), y_F(\gamma)]$
(`\label{prop:R1W1}`). -/
theorem lphW1_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_gt : farFieldSonicPoint γ < y_star) (hy_hi : y_star ≤ friedmanSonicPoint γ) :
    0 < lphW1 γ y_star := by
  have hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy_gt.le, hy_hi⟩
  have hyf : farFieldSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩
  have hlt := sonicOmega0_strictAntiOn hγ1 hγ2 hyf hy hy_gt
  rw [sonicOmega0_farField hγ1 hγ2, farFieldOmega_def] at hlt
  exact sonicBranchW1_pos hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy).1 hlt

/-- Nonnegativity $0 \le \mathrm{lphW1}(\gamma, y_*)$ on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem lphW1_nonneg {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 ≤ lphW1 γ y_star :=
  sonicBranchW1_nonneg hγ1 hγ2 (sonicOmega0_mem_explicit hγ1 hγ2 hy)

/-- Combined quantitative bounds on $(\mathrm{lphR1}, \mathrm{lphW1})$ across
$y_* \in [y_f(\gamma), y_F(\gamma)]$ (`\label{prop:R1W1}`). -/
theorem prop_r1_w1 {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (-4 / ((4 - 3 * γ) * (2 - γ)) < lphR1 γ y_star ∧ lphR1 γ y_star < -1 / (2 - γ)) ∧
    (10 / 9 ≤ γ → lphR1 γ y_star ≤ -2 * γ / ((2 - γ) * (γ + 1)) ∧
      (lphR1 γ y_star < -2 * γ / ((2 - γ) * (γ + 1)) ↔
        10 / 9 < γ ∨ y_star < friedmanSonicPoint γ)) ∧
    (farFieldSonicPoint γ < y_star → 0 < lphW1 γ y_star) ∧
    lphW1 γ (farFieldSonicPoint γ) = 0 :=
  ⟨⟨neg_four_div_lt_lphR1 hγ1 hγ2 hy, lphR1_lt_neg_one_div hγ1 hγ2 hy⟩,
    fun h109 ↦ ⟨lphR1_le_of_ten_ninths_le h109 hγ2 hy,
      lphR1_lt_of_ten_ninths_le_iff h109 hγ2 hy⟩,
    fun hgt ↦ lphW1_pos hγ1 hγ2 hgt hy.2, lphW1_farField hγ1 hγ2⟩

end BranchBoundsProp

/-! ### 5. Recursive Matrix $\mathcal{A}_N$, Repaired $\det \mathcal{A}_N$, and `\label{P:AN}` -/

section SonicMatrixA

/-- The $2 \times 2$ recursive matrix $\mathcal{A}_N$ governing the $N$-th Taylor coefficients
$(\rho_N, \omega_N)$ at a sonic point $y_*$ (`\label{def:calA}`,
`\label{E:A11}`–`\label{E:A22}`). -/
def sonicMatrixA (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        y_star * (((N : ℝ) + 1) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
          2 * (N : ℝ) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) - 1) * ω₀ ^ 2 +
          ((γ - 1) * ω₀ + (γ - 1) * (2 - γ)))
      else y_star * ρ₀ * (-2 * (y_star * ρ₁ / ρ₀) * ω₀ - 2 * ω₀ + (γ - 1) * (2 - γ) / ω₀)
    else
      if j = 0 then
        y_star / ρ₀ * (ω₀ ^ 2 * (γ - 1) * (y_star * ω₁ - (4 - 3 * γ - 3 * ω₀)) -
          ω₀ * (2 * ω₀ ^ 2 + (γ - 1) * ω₀ + (γ - 1) * (2 - γ)))
      else
        y_star * ((N : ℝ) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
          2 * ((N : ℝ) + 1) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) + 2) * ω₀ ^ 2 +
          2 * (4 - 3 * γ) * ω₀ - (γ - 1) * (2 - γ))

theorem sonicMatrixA_def (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) :
    sonicMatrixA γ y_star ρ₀ ω₀ ρ₁ ω₁ N = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then
          y_star * (((N : ℝ) + 1) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
            2 * (N : ℝ) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) - 1) * ω₀ ^ 2 +
            ((γ - 1) * ω₀ + (γ - 1) * (2 - γ)))
        else y_star * ρ₀ * (-2 * (y_star * ρ₁ / ρ₀) * ω₀ - 2 * ω₀ + (γ - 1) * (2 - γ) / ω₀)
      else
        if j = 0 then
          y_star / ρ₀ * (ω₀ ^ 2 * (γ - 1) * (y_star * ω₁ - (4 - 3 * γ - 3 * ω₀)) -
            ω₀ * (2 * ω₀ ^ 2 + (γ - 1) * ω₀ + (γ - 1) * (2 - γ)))
        else
          y_star * ((N : ℝ) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
            2 * ((N : ℝ) + 1) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) + 2) * ω₀ ^ 2 +
            2 * (4 - 3 * γ) * ω₀ - (γ - 1) * (2 - γ)) := rfl

@[simp, grind =]
theorem sonicMatrixA_zero_zero (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) :
    sonicMatrixA γ y_star ρ₀ ω₀ ρ₁ ω₁ N 0 0 =
      y_star * (((N : ℝ) + 1) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
        2 * (N : ℝ) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) - 1) * ω₀ ^ 2 +
        ((γ - 1) * ω₀ + (γ - 1) * (2 - γ))) := by simp [sonicMatrixA_def]

@[simp, grind =]
theorem sonicMatrixA_zero_one (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) :
    sonicMatrixA γ y_star ρ₀ ω₀ ρ₁ ω₁ N 0 1 =
      y_star * ρ₀ * (-2 * (y_star * ρ₁ / ρ₀) * ω₀ - 2 * ω₀ + (γ - 1) * (2 - γ) / ω₀) := by
  simp [sonicMatrixA_def]

@[simp, grind =]
theorem sonicMatrixA_one_zero (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) :
    sonicMatrixA γ y_star ρ₀ ω₀ ρ₁ ω₁ N 1 0 =
      y_star / ρ₀ * (ω₀ ^ 2 * (γ - 1) * (y_star * ω₁ - (4 - 3 * γ - 3 * ω₀)) -
        ω₀ * (2 * ω₀ ^ 2 + (γ - 1) * ω₀ + (γ - 1) * (2 - γ))) := by simp [sonicMatrixA_def]

@[simp, grind =]
theorem sonicMatrixA_one_one (γ y_star ρ₀ ω₀ ρ₁ ω₁ : ℝ) (N : ℕ) :
    sonicMatrixA γ y_star ρ₀ ω₀ ρ₁ ω₁ N 1 1 =
      y_star * ((N : ℝ) * (γ - 1) * ω₀ ^ 2 * (y_star * ρ₁ / ρ₀) -
        2 * ((N : ℝ) + 1) * y_star * ω₁ * ω₀ - 2 * ((N : ℝ) + 2) * ω₀ ^ 2 +
        2 * (4 - 3 * γ) * ω₀ - (γ - 1) * (2 - γ)) := by simp [sonicMatrixA_def]

/-- Repaired quadratic $N^2$-coefficient $T_2(\gamma, \omega_0, R, W)$ of
$y_*^{-2} \det \mathcal{A}_N$ (`\label{lemma:detAN}` repaired). -/
def sonicDetT2 (γ ω₀ R W : ℝ) : ℝ :=
  (-2 * (3 - γ) * ω₀ ^ 2 + (γ - 1) * (5 * γ - 9) * ω₀ - (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R +
    (-2 * (3 - γ) * ω₀ ^ 2 + 4 * (4 - 3 * γ) * ω₀ - (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W +
    4 * (4 - 3 * γ) * ω₀ ^ 3 - 8 * ω₀ ^ 4

theorem sonicDetT2_def (γ ω₀ R W : ℝ) :
    sonicDetT2 γ ω₀ R W =
      (-2 * (3 - γ) * ω₀ ^ 2 + (γ - 1) * (5 * γ - 9) * ω₀ -
          (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R +
        (-2 * (3 - γ) * ω₀ ^ 2 + 4 * (4 - 3 * γ) * ω₀ -
          (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W +
        4 * (4 - 3 * γ) * ω₀ ^ 3 - 8 * ω₀ ^ 4 := rfl

/-- Repaired linear $N$-coefficient $T_1(\gamma, \omega_0, R, W)$ of
$y_*^{-2} \det \mathcal{A}_N$ (`\label{lemma:detAN}` repaired). -/
def sonicDetT1 (γ ω₀ R W : ℝ) : ℝ :=
  -(2 * (3 - γ) * ω₀ ^ 2 + 2 * (γ - 1) * ω₀ + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R -
    (2 * (3 - γ) * ω₀ ^ 2 + 2 * (γ - 1) * ω₀ + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W -
    8 * ω₀ ^ 4 - 2 * (γ - 1) * ω₀ ^ 3

theorem sonicDetT1_def (γ ω₀ R W : ℝ) :
    sonicDetT1 γ ω₀ R W =
      -(2 * (3 - γ) * ω₀ ^ 2 + 2 * (γ - 1) * ω₀ + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ ^ 2 * R -
        (2 * (3 - γ) * ω₀ ^ 2 + 2 * (γ - 1) * ω₀ + (γ - 1) * (2 - γ) * (γ + 1)) * ω₀ * W -
        8 * ω₀ ^ 4 - 2 * (γ - 1) * ω₀ ^ 3 := rfl

/-- Leading diagonal $N$-slope $c_N = (\gamma - 1)\omega_0^2 R - 2\omega_0 W - 2\omega_0^2$ of
$y_*^{-1} \mathcal{A}_{11}$ and $y_*^{-1} \mathcal{A}_{22}$. -/
def sonicDetCN (γ ω₀ R W : ℝ) : ℝ := (γ - 1) * ω₀ ^ 2 * R - 2 * ω₀ * W - 2 * ω₀ ^ 2

theorem sonicDetCN_def (γ ω₀ R W : ℝ) :
    sonicDetCN γ ω₀ R W = (γ - 1) * ω₀ ^ 2 * R - 2 * ω₀ * W - 2 * ω₀ ^ 2 := rfl

/-- On any solution of `sonicRho1Quad = 0` and `sonicOm1Quad = 0` with $\omega_0 \ne 0$,
`sonicDetT2` equals `sonicDetCN ^ 2`. -/
theorem sonicDetT2_eq_sq {γ ω₀ R W : ℝ} (hω₀ : ω₀ ≠ 0)
    (hRho : sonicRho1Quad γ ω₀ R W = 0) (hOm : sonicOm1Quad γ ω₀ R W = 0) :
    sonicDetT2 γ ω₀ R W = sonicDetCN γ ω₀ R W ^ 2 := by
  have hid : sonicDetCN γ ω₀ R W ^ 2 - sonicDetT2 γ ω₀ R W =
      (γ - 1) * ω₀ ^ 2 * sonicRho1Quad γ ω₀ R W + 2 * ω₀ * sonicOm1Quad γ ω₀ R W := by
    rw [sonicDetCN_def, sonicDetT2_def, sonicRho1Quad_def, sonicOm1Quad_def]
    field_simp [hω₀]; ring
  rw [hRho, hOm] at hid; linarith

/-- On any solution of `sonicRho1Quad = 0` and `sonicOm1Quad = 0` with $\omega_0 \ne 0$,
`sonicDetT1` factors as `sonicDetCN * (sonicDetCN + (7 - 5 * γ) * ω₀)`. -/
theorem sonicDetT1_eq_mul {γ ω₀ R W : ℝ} (hω₀ : ω₀ ≠ 0)
    (hRho : sonicRho1Quad γ ω₀ R W = 0) (hOm : sonicOm1Quad γ ω₀ R W = 0) :
    sonicDetT1 γ ω₀ R W = sonicDetCN γ ω₀ R W * (sonicDetCN γ ω₀ R W + (7 - 5 * γ) * ω₀) := by
  have hT2 := sonicDetT2_eq_sq hω₀ hRho hOm
  have hdiff : sonicDetT1 γ ω₀ R W - sonicDetT2 γ ω₀ R W =
      sonicDetCN γ ω₀ R W * ((7 - 5 * γ) * ω₀) := by
    rw [sonicDetT1_def, sonicDetT2_def, sonicDetCN_def]; ring
  linarith [show sonicDetCN γ ω₀ R W ^ 2 + sonicDetCN γ ω₀ R W * ((7 - 5 * γ) * ω₀) =
    sonicDetCN γ ω₀ R W * (sonicDetCN γ ω₀ R W + (7 - 5 * γ) * ω₀) by ring]

/-- Repaired quadratic expansion of $\det \mathcal{A}_N$ (`\label{lemma:detAN}`): on any solution
$(R, W)$ of the first-order sonic system with $y_* \ne 0$, $\rho_0 \ne 0$, and $\omega_0 \ne 0$,
$\det \mathcal{A}_N = y_*^2 (T_2 N^2 + T_1 N)$ with identically zero constant term. -/
theorem det_sonicMatrixA {γ y_star ρ₀ ω₀ R W : ℝ} (N : ℕ)
    (hy : y_star ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hRho : sonicRho1Quad γ ω₀ R W = 0) (hOm : sonicOm1Quad γ ω₀ R W = 0)
    (hLin : sonicRWLinear γ ω₀ R W = 0) :
    (sonicMatrixA γ y_star ρ₀ ω₀ (ρ₀ * R / y_star) (W / y_star) N).det =
      y_star ^ 2 * (sonicDetT2 γ ω₀ R W * (N : ℝ) ^ 2 + sonicDetT1 γ ω₀ R W * (N : ℝ)) := by
  have hW : W = 4 - 3 * γ - 3 * ω₀ - ω₀ * R := (sonicRWLinear_eq_zero_iff γ ω₀ R W).mp hLin
  rw [sonicDetT2_eq_sq hω₀ hRho hOm, sonicDetT1_eq_mul hω₀ hRho hOm, Matrix.det_fin_two,
    sonicMatrixA_zero_zero, sonicMatrixA_zero_one, sonicMatrixA_one_zero, sonicMatrixA_one_one,
    sonicDetCN_def, hW]
  field_simp [hy, hρ₀, hω₀]; ring

/-- Strict negativity $c_N < -2\omega_0^2 < 0$ on Branch 1 $(R_1, W_1)$. -/
theorem sonicDetCN_branch1_lt {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) < -2 * ω₀ ^ 2 := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hW1_nn : 0 ≤ sonicBranchW1 γ ω₀ := sonicBranchW1_nonneg hγ1 hγ2 hω₀
  rw [sonicDetCN_def]
  linarith [mul_neg_of_pos_of_neg (mul_pos (show 0 < γ - 1 by linarith) (sq_pos_of_pos hω_pos))
    (sonicBranchR1_neg hγ1 hγ2 hω₀), mul_nonneg (mul_nonneg zero_le_two hω_pos.le) hW1_nn]

/-- Exact square identity $T_2(\gamma, \omega_0, R_1, W_1) = c_N^2$ on Branch 1. -/
theorem sonicDetT2_branch1_eq_sq {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) =
      sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) ^ 2 := by
  obtain ⟨hRho, hOm, _⟩ := (sonicFirstOrder_iff_eq_branch hγ1 hγ2 hω₀).mpr (Or.inl ⟨rfl, rfl⟩)
  exact sonicDetT2_eq_sq (by linarith [hω₀.1]) hRho hOm

/-- Exact identity $T_2 + T_1 = (-c_N) \sqrt{\omega_0^3 s(\omega_0)} / \omega_0$ on Branch 1. -/
theorem sonicDetT2_add_sonicDetT1_branch1 {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) +
        sonicDetT1 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) =
      -sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) *
        Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀) / ω₀ := by
  have hω_ne : ω₀ ≠ 0 := by linarith [hω₀.1]
  have hgp1 : γ + 1 ≠ 0 := by linarith
  obtain ⟨hRho, hOm, _⟩ := (sonicFirstOrder_iff_eq_branch hγ1 hγ2 hω₀).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [sonicDetT2_eq_sq hω_ne hRho hOm, sonicDetT1_eq_mul hω_ne hRho hOm]
  have hsum : 2 * sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) + (7 - 5 * γ) * ω₀ =
      -Real.sqrt (ω₀ ^ 3 * sonicBranchDisc γ ω₀) / ω₀ := by
    rw [sonicDetCN_def, sonicBranchW1_def, sonicBranchR1_def]; field_simp [hω_ne, hgp1]; ring
  linear_combination sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) * hsum

/-- Strict positivity $0 < T_2 + T_1$ on Branch 1. -/
theorem sonicDetT2_add_sonicDetT1_branch1_pos {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 < sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) +
      sonicDetT1 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hcN_lt : sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) < 0 := by
    linarith [sonicDetCN_branch1_lt hγ1 hγ2 hω₀, sq_pos_of_pos hω_pos]
  rw [sonicDetT2_add_sonicDetT1_branch1 hγ1 hγ2 hω₀]
  exact div_pos (mul_pos (neg_pos.mpr hcN_lt)
    (Real.sqrt_pos.mpr (mul_pos (pow_pos hω_pos 3) (sonicBranchDisc_pos hγ1 hγ2 hω₀)))) hω_pos

/-- Strict positivity of $T_2 > 0$, $4 T_2 + T_1 > 0$, and $4 T_2 + 2 T_1 > 0$ on Branch 1
(`\label{P:AN}`(i), `\label{ineq:A2}`–`\label{ineq:dNdetA0}`). -/
theorem sonicDet_branch1_pos {γ ω₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω₀ : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) :
    0 < sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) ∧
    0 < 4 * sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) +
      sonicDetT1 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) ∧
    0 < 4 * sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) +
      2 * sonicDetT1 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) := by
  have hω_pos : 0 < ω₀ := by linarith [hω₀.1]
  have hcN_lt : sonicDetCN γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) < 0 := by
    linarith [sonicDetCN_branch1_lt hγ1 hγ2 hω₀, sq_pos_of_pos hω_pos]
  have hT2 : 0 < sonicDetT2 γ ω₀ (sonicBranchR1 γ ω₀) (sonicBranchW1 γ ω₀) := by
    rw [sonicDetT2_branch1_eq_sq hγ1 hγ2 hω₀]; exact sq_pos_of_neg hcN_lt
  have hT21 := sonicDetT2_add_sonicDetT1_branch1_pos hγ1 hγ2 hω₀
  exact ⟨hT2, by linarith, by linarith⟩

/-- Uniform $O(N^2)$ lower and upper bounds on $\det \mathcal{A}_N$ across all
$y_* \in [y_f(\gamma), y_F(\gamma)]$ and $N \ge 2$, with $c_1, c_2 > 0$ depending only on $\gamma$
(`\label{P:AN}`(ii), `\label{E:ANBOUNDS}`). -/
theorem exists_sonicMatrixA_det_bounds {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ), ∀ N : ℕ, 2 ≤ N →
        c₁ * (N : ℝ) ^ 2 ≤
          (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
            (lphRho1 γ y_star) (lphOmega1 γ y_star) N).det ∧
        (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) N).det ≤ c₂ * (N : ℝ) ^ 2 := by
  have hyf_pos : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  have hab : farFieldSonicPoint γ ≤ friedmanSonicPoint γ :=
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le
  have h43_pos : 0 < (4 - 3 * γ) / 3 := by linarith
  set K := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  set c₁ : ℝ := 2 * farFieldSonicPoint γ ^ 2 * ((4 - 3 * γ) / 3) ^ 4
  set upperFun : ℝ → ℝ := fun y ↦ y ^ 2 *
    (|sonicDetT2 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)| +
      |sonicDetT1 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)|)
  have hωc := sonicOmega0_continuousOn hγ1 hγ2
  have hRc := lphR1_continuousOn hγ1 hγ2
  have hWc := lphW1_continuousOn hγ1 hγ2
  have hcont_T2 : ContinuousOn
      (fun y ↦ sonicDetT2 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)) K := by
    rw [show (fun y ↦ sonicDetT2 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)) = _ from
      funext fun y ↦ sonicDetT2_def _ _ _ _]; fun_prop
  have hcont_T1 : ContinuousOn
      (fun y ↦ sonicDetT1 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)) K := by
    rw [show (fun y ↦ sonicDetT1 γ (sonicOmega0 γ y) (lphR1 γ y) (lphW1 γ y)) = _ from
      funext fun y ↦ sonicDetT1_def _ _ _ _]; fun_prop
  have hcont_up : ContinuousOn upperFun K :=
    (continuousOn_id.pow 2).mul (hcont_T2.abs.add hcont_T1.abs)
  obtain ⟨y_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_up
  set c₂ : ℝ := upperFun y_max + 1
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ upperFun y_max := by simp only [upperFun]; positivity
    linarith
  refine ⟨c₁, by positivity, c₂, hc₂, fun y_star hy N hN ↦ ?_⟩
  have hy_pos : 0 < y_star := lt_of_lt_of_le hyf_pos hy.1
  have hρ₀_pos : 0 < sonicRho0 γ y_star := sonicRho0_pos hγ1 hγ2 hy
  have hω_mem := sonicOmega0_mem_explicit hγ1 hγ2 hy
  have hω_pos : 0 < sonicOmega0 γ y_star := by linarith [hω_mem.1]
  obtain ⟨hRho, hOm, hLin⟩ := (sonicFirstOrder_lph_iff hγ1 hγ2 hy).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [lphRho1_def, lphOmega1_def,
    det_sonicMatrixA N hy_pos.ne' hρ₀_pos.ne' hω_pos.ne' hRho hOm hLin]
  set T₂ := sonicDetT2 γ (sonicOmega0 γ y_star) (lphR1 γ y_star) (lphW1 γ y_star)
  set T₁ := sonicDetT1 γ (sonicOmega0 γ y_star) (lphR1 γ y_star) (lphW1 γ y_star)
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · have hcN_lt := sonicDetCN_branch1_lt hγ1 hγ2 hω_mem
    have hT2_ge : 4 * ((4 - 3 * γ) / 3) ^ 4 ≤ T₂ := by
      have hsq : (2 * sonicOmega0 γ y_star ^ 2) ^ 2 ≤ T₂ := by
        simp only [T₂, lphR1_def, lphW1_def, sonicDetT2_branch1_eq_sq hγ1 hγ2 hω_mem]
        nlinarith [sq_nonneg (sonicOmega0 γ y_star)]
      nlinarith [pow_le_pow_left₀ h43_pos.le hω_mem.1 4]
    have hT21_pos : 0 < T₂ + T₁ := by
      simpa only [T₂, T₁, lphR1_def, lphW1_def] using
        sonicDetT2_add_sonicDetT1_branch1_pos hγ1 hγ2 hω_mem
    have hquad_ge : 2 * ((4 - 3 * γ) / 3) ^ 4 * (N : ℝ) ^ 2 ≤
        T₂ * (N : ℝ) ^ 2 + T₁ * (N : ℝ) := by
      have hid : T₂ * (N : ℝ) ^ 2 + T₁ * (N : ℝ) - (T₂ / 2) * (N : ℝ) ^ 2 =
          (T₂ / 2) * (N : ℝ) * ((N : ℝ) - 2) + (T₂ + T₁) * (N : ℝ) := by ring
      have h1 : 0 ≤ (T₂ / 2) * (N : ℝ) * ((N : ℝ) - 2) :=
        mul_nonneg (mul_nonneg (by linarith [pow_pos h43_pos 4]) (by linarith)) (by linarith)
      have h2 : 0 ≤ (T₂ + T₁) * (N : ℝ) := mul_nonneg hT21_pos.le (by linarith)
      have h3 : 2 * ((4 - 3 * γ) / 3) ^ 4 * (N : ℝ) ^ 2 ≤ (T₂ / 2) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    calc c₁ * (N : ℝ) ^ 2 = farFieldSonicPoint γ ^ 2 *
          (2 * ((4 - 3 * γ) / 3) ^ 4 * (N : ℝ) ^ 2) := by simp only [c₁]; ring
      _ ≤ y_star ^ 2 * (T₂ * (N : ℝ) ^ 2 + T₁ * (N : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hyf_pos.le hy.1 2) hquad_ge (by positivity) (sq_nonneg _)
  · have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hquad_le : T₂ * (N : ℝ) ^ 2 + T₁ * (N : ℝ) ≤ (|T₂| + |T₁|) * (N : ℝ) ^ 2 := by
      have h1 : T₂ * (N : ℝ) ^ 2 ≤ |T₂| * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self T₂) (sq_nonneg _)
      have h2 : T₁ * (N : ℝ) ≤ |T₁| * (N : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self T₁) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hN_le_sq (abs_nonneg _))
      linarith
    have hup_le : upperFun y_star ≤ c₂ := by
      have := isMaxOn_iff.mp hmax y_star hy; simp only [c₂]; linarith
    calc y_star ^ 2 * (T₂ * (N : ℝ) ^ 2 + T₁ * (N : ℝ))
        ≤ y_star ^ 2 * ((|T₂| + |T₁|) * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_le (sq_nonneg _)
      _ = upperFun y_star * (N : ℝ) ^ 2 := by simp only [upperFun, T₂, T₁]; ring
      _ ≤ c₂ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hup_le (sq_nonneg _)

/-- Strict positivity of $\det \mathcal{A}_N$ on the LPH branch for $N \ge 2$ (`\label{P:AN}`(ii)).
-/
theorem det_sonicMatrixA_lph_pos {γ y_star : ℝ} {N : ℕ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hN : 2 ≤ N) :
    0 < (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
      (lphRho1 γ y_star) (lphOmega1 γ y_star) N).det := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_sonicMatrixA_det_bounds hγ1 hγ2
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    positivity
  exact lt_of_lt_of_le (mul_pos hc₁ hN_pos) (hbd y_star hy N hN).1

/-- Invertibility (`IsUnit`) of $\mathcal{A}_N$ on the LPH branch for $N \ge 2$
(`\label{P:AN}`(ii)). -/
theorem isUnit_sonicMatrixA {γ y_star : ℝ} {N : ℕ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hN : 2 ≤ N) :
    IsUnit (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
      (lphRho1 γ y_star) (lphOmega1 γ y_star) N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_sonicMatrixA_lph_pos hγ1 hγ2 hy hN).ne')

/-- Matrix-inverse characterization of $\mathcal{A}_N (\rho_N, \omega_N)^T =
(\mathcal{F}_N, \mathcal{G}_N)^T$ for $N \ge 2$ (`\label{E:RHONOMNDEF}`). -/
theorem sonicMatrixA_mulVec_eq_iff {γ y_star : ℝ} {N : ℕ} {ρ_N ω_N F_N G_N : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hN : 2 ≤ N) :
    sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
        (lphRho1 γ y_star) (lphOmega1 γ y_star) N *ᵥ ![ρ_N, ω_N] = ![F_N, G_N] ↔
      ![ρ_N, ω_N] =
        (sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
          (lphRho1 γ y_star) (lphOmega1 γ y_star) N)⁻¹ *ᵥ ![F_N, G_N] := by
  set A := sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
    (lphRho1 γ y_star) (lphOmega1 γ y_star) N
  have hdet : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (det_sonicMatrixA_lph_pos hγ1 hγ2 hy hN).ne'
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

/-- Explicit Cramer formulas (`\label{recR}`, `\label{recW}`) for $(\rho_N, \omega_N)$ solving
$\mathcal{A}_N (\rho_N, \omega_N)^T = (\mathcal{F}_N, \mathcal{G}_N)^T$. -/
theorem sonicMatrixA_cramer {A : Matrix (Fin 2) (Fin 2) ℝ} {ρ_N ω_N F_N G_N : ℝ}
    (hdet : A.det ≠ 0) (h : A *ᵥ ![ρ_N, ω_N] = ![F_N, G_N]) :
    ρ_N = (A 1 1 * F_N - A 0 1 * G_N) / A.det ∧
    ω_N = (A 0 0 * G_N - A 1 0 * F_N) / A.det := by
  have h0 : (A *ᵥ ![ρ_N, ω_N]) 0 = F_N := by rw [h]; simp
  have h1 : (A *ᵥ ![ρ_N, ω_N]) 1 = G_N := by rw [h]; simp
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  rw [eq_div_iff hdet, eq_div_iff hdet, Matrix.det_fin_two]
  exact ⟨by linear_combination A 1 1 * h0 - A 0 1 * h1,
    by linear_combination A 0 0 * h1 - A 1 0 * h0⟩

private lemma cramer_entry_bound {a b F G det M c₁ x : ℝ}
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hx : 0 < x) (hdet : c₁ * x ^ 2 ≤ det)
    (ha : |a| ≤ M * x) (hb : |b| ≤ M) :
    |(a * F - b * G) / det| ≤ ((M / c₁) / x) * (|F| + |G| / x) := by
  have hdet_pos : 0 < det := lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos hx)) hdet
  rw [abs_div, abs_of_pos hdet_pos]
  have hnum : |a * F - b * G| ≤ M * x * |F| + M * |G| :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  calc |a * F - b * G| / det
      ≤ (M * x * |F| + M * |G|) / det := div_le_div_of_nonneg_right hnum hdet_pos.le
    _ ≤ (M * x * |F| + M * |G|) / (c₁ * x ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ (sq_pos_of_pos hx)) hdet
    _ = ((M / c₁) / x) * (|F| + |G| / x) := by field_simp [hc₁.ne', hx.ne']

private lemma abs_linear_N_le {c b M x : ℝ} (hx : 2 ≤ x) (hcb : |c| + |b| ≤ M) :
    |x * c + b| ≤ M * x := by
  have h1 := abs_add_le (x * c) b
  rw [abs_mul, abs_of_pos (show 0 < x by linarith)] at h1
  nlinarith [abs_nonneg b]

/-- Uniform $O(N^{-1})$ inverse bounds on $(\rho_N, \omega_N)$ across all
$y_* \in [y_f(\gamma), y_F(\gamma)]$ and $N \ge 2$, with $\beta_0 > 0$ depending only on $\gamma$
(`\label{P:AN}`(iii), `\label{recR1}`–`\label{recW1}`). -/
theorem exists_sonicMatrixA_inv_bounds {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ β₀ > 0,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ), ∀ N : ℕ, 2 ≤ N →
        ∀ ρ_N ω_N F_N G_N : ℝ,
          sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
              (lphRho1 γ y_star) (lphOmega1 γ y_star) N *ᵥ ![ρ_N, ω_N] = ![F_N, G_N] →
            |ρ_N| ≤ (β₀ / (N : ℝ)) * (|F_N| + |G_N| / (N : ℝ)) ∧
            |ω_N| ≤ (β₀ / (N : ℝ)) * (|G_N| + |F_N| / (N : ℝ)) := by
  obtain ⟨c₁, hc₁, _, _, hdet_bd⟩ := exists_sonicMatrixA_det_bounds hγ1 hγ2
  have hab : farFieldSonicPoint γ ≤ friedmanSonicPoint γ :=
    (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le
  have hyf_pos : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  set K := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  set cN_fun : ℝ → ℝ := fun y ↦ y * ((γ - 1) * sonicOmega0 γ y ^ 2 * lphR1 γ y -
    2 * sonicOmega0 γ y * lphW1 γ y - 2 * sonicOmega0 γ y ^ 2)
  set b11_fun : ℝ → ℝ := fun y ↦ y * ((γ - 1) * sonicOmega0 γ y ^ 2 * lphR1 γ y +
    2 * sonicOmega0 γ y ^ 2 + (γ - 1) * sonicOmega0 γ y + (γ - 1) * (2 - γ))
  set b22_fun : ℝ → ℝ := fun y ↦ y * (-2 * lphW1 γ y * sonicOmega0 γ y -
    4 * sonicOmega0 γ y ^ 2 + 2 * (4 - 3 * γ) * sonicOmega0 γ y - (γ - 1) * (2 - γ))
  set a01_fun : ℝ → ℝ := fun y ↦ y * sonicRho0 γ y * (-2 * lphR1 γ y * sonicOmega0 γ y -
    2 * sonicOmega0 γ y + (γ - 1) * (2 - γ) / sonicOmega0 γ y)
  set a10_fun : ℝ → ℝ := fun y ↦ y / sonicRho0 γ y * (sonicOmega0 γ y ^ 2 * (γ - 1) *
      (lphW1 γ y - (4 - 3 * γ - 3 * sonicOmega0 γ y)) -
    sonicOmega0 γ y * (2 * sonicOmega0 γ y ^ 2 + (γ - 1) * sonicOmega0 γ y + (γ - 1) * (2 - γ)))
  set entryEnv : ℝ → ℝ := fun y ↦
    |cN_fun y| + |b11_fun y| + |b22_fun y| + |a01_fun y| + |a10_fun y|
  have hωc := sonicOmega0_continuousOn hγ1 hγ2
  have hρc := sonicRho0_continuousOn hγ1 hγ2
  have hRc := lphR1_continuousOn hγ1 hγ2
  have hWc := lphW1_continuousOn hγ1 hγ2
  have hcont_cN : ContinuousOn cN_fun K := by simp only [cN_fun]; fun_prop
  have hcont_b11 : ContinuousOn b11_fun K := by simp only [b11_fun]; fun_prop
  have hcont_b22 : ContinuousOn b22_fun K := by simp only [b22_fun]; fun_prop
  have hcont_a01 : ContinuousOn a01_fun K :=
    (continuousOn_id.mul hρc).mul
      ((((continuousOn_const.mul hRc).mul hωc).sub (continuousOn_const.mul hωc)).add
        (continuousOn_const.div hωc fun y hy ↦ (sonicOmega0_pos hγ1 hγ2 hy).ne'))
  have hcont_a10 : ContinuousOn a10_fun K :=
    (continuousOn_id.div hρc fun y hy ↦ (sonicRho0_pos hγ1 hγ2 hy).ne').mul (by fun_prop)
  have hcont_env : ContinuousOn entryEnv K :=
    (((hcont_cN.abs.add hcont_b11.abs).add hcont_b22.abs).add hcont_a01.abs).add hcont_a10.abs
  obtain ⟨y_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_env
  set M : ℝ := entryEnv y_max + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ entryEnv y_max := by simp only [entryEnv]; positivity
    linarith
  refine ⟨M / c₁, div_pos hM_pos hc₁, fun y_star hy N hN ρ_N ω_N F_N G_N hsys ↦ ?_⟩
  set A := sonicMatrixA γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star)
    (lphRho1 γ y_star) (lphOmega1 γ y_star) N
  have hy_pos : 0 < y_star := lt_of_lt_of_le hyf_pos hy.1
  have hρ₀_pos : 0 < sonicRho0 γ y_star := sonicRho0_pos hγ1 hγ2 hy
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdet_ge : c₁ * (N : ℝ) ^ 2 ≤ A.det := (hdet_bd y_star hy N hN).1
  have hdet_pos : 0 < A.det := lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos hN_pos)) hdet_ge
  obtain ⟨rfl, rfl⟩ := sonicMatrixA_cramer hdet_pos.ne' hsys
  have henv_le : entryEnv y_star ≤ M := by
    have := isMaxOn_iff.mp hmax y_star hy; simp only [M]; linarith
  have hA00_le : |A 0 0| ≤ M * (N : ℝ) := by
    have heq : A 0 0 = (N : ℝ) * cN_fun y_star + b11_fun y_star := by
      simp only [A, sonicMatrixA_zero_zero, lphRho1_def, lphOmega1_def, cN_fun, b11_fun]
      field_simp [hy_pos.ne', hρ₀_pos.ne']; ring
    rw [heq]; refine abs_linear_N_le hN_ge ?_
    simp only [entryEnv] at henv_le
    linarith [abs_nonneg (b22_fun y_star), abs_nonneg (a01_fun y_star), abs_nonneg (a10_fun y_star)]
  have hA11_le : |A 1 1| ≤ M * (N : ℝ) := by
    have heq : A 1 1 = (N : ℝ) * cN_fun y_star + b22_fun y_star := by
      simp only [A, sonicMatrixA_one_one, lphRho1_def, lphOmega1_def, cN_fun, b22_fun]
      field_simp [hy_pos.ne', hρ₀_pos.ne']; ring
    rw [heq]; refine abs_linear_N_le hN_ge ?_
    simp only [entryEnv] at henv_le
    linarith [abs_nonneg (b11_fun y_star), abs_nonneg (a01_fun y_star), abs_nonneg (a10_fun y_star)]
  have hA01_le : |A 0 1| ≤ M := by
    have heq : A 0 1 = a01_fun y_star := by
      simp only [A, sonicMatrixA_zero_one, lphRho1_def, a01_fun]
      field_simp [hy_pos.ne', hρ₀_pos.ne']
    rw [heq]; simp only [entryEnv] at henv_le
    linarith [abs_nonneg (cN_fun y_star), abs_nonneg (b11_fun y_star),
      abs_nonneg (b22_fun y_star), abs_nonneg (a10_fun y_star)]
  have hA10_le : |A 1 0| ≤ M := by
    have heq : A 1 0 = a10_fun y_star := by
      simp only [A, sonicMatrixA_one_zero, lphOmega1_def, a10_fun]
      field_simp [hy_pos.ne', hρ₀_pos.ne']
    rw [heq]; simp only [entryEnv] at henv_le
    linarith [abs_nonneg (cN_fun y_star), abs_nonneg (b11_fun y_star),
      abs_nonneg (b22_fun y_star), abs_nonneg (a01_fun y_star)]
  exact ⟨cramer_entry_bound hM_pos.le hc₁ hN_pos hdet_ge hA11_le hA01_le,
    cramer_entry_bound hM_pos.le hc₁ hN_pos hdet_ge hA00_le hA10_le⟩

end SonicMatrixA

/-! ### 6. Concrete Numerical Sanity and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete evaluation at $\gamma = 7/6$ and $\omega_0 = 5/6$:
$s(\omega_0) = 1445 / 216 > 0$, $R_1 = -12/5$, $W_1 = 0$, $R_2 = -54/65$, and $(R_1, W_1)$ solves
the first-order sonic system while $(0, 0)$ does not. -/
theorem witness_branches_seven_sixths :
    sonicBranchDisc (7 / 6) (5 / 6) = 1445 / 216 ∧
    sonicBranchR1 (7 / 6) (5 / 6) = -12 / 5 ∧
    sonicBranchW1 (7 / 6) (5 / 6) = 0 ∧
    sonicBranchR2 (7 / 6) (5 / 6) = -54 / 65 ∧
    (sonicRho1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 ∧
      sonicOm1Quad (7 / 6) (5 / 6) (-12 / 5) 0 = 0 ∧
      sonicRWLinear (7 / 6) (5 / 6) (-12 / 5) 0 = 0) ∧
    sonicRWLinear (7 / 6) (5 / 6) 0 0 ≠ 0 := by
  have hdisc : sonicBranchDisc (7 / 6) (5 / 6) = 1445 / 216 := by
    rw [sonicBranchDisc_def]; norm_num
  have hR1 : sonicBranchR1 (7 / 6) (5 / 6) = -12 / 5 := by
    linarith [sonicBranchR1_farField (γ := 7 / 6) (by norm_num) (by norm_num)]
  have hW1 : sonicBranchW1 (7 / 6) (5 / 6) = 0 := by
    linarith [sonicBranchW1_farField (γ := 7 / 6) (by norm_num) (by norm_num)]
  have hR2 : sonicBranchR2 (7 / 6) (5 / 6) = -54 / 65 := by
    have hmem : (5 / 6 : ℝ) ∈ Set.Icc ((4 - 3 * (7 / 6 : ℝ)) / 3) (2 - 7 / 6) :=
      ⟨by norm_num, by norm_num⟩
    have h0 : sonicRQuad (7 / 6) (5 / 6) (-54 / 65) = 0 := by rw [sonicRQuad_def]; norm_num
    rcases (sonicRQuad_eq_zero_iff (by norm_num) (by norm_num) hmem).mp h0 with heq | heq
    · linarith
    · exact heq.symm
  refine ⟨hdisc, hR1, hW1, hR2, ?_, ?_⟩
  · rw [sonicRho1Quad_def, sonicOm1Quad_def, sonicRWLinear_def]; norm_num
  · rw [sonicRWLinear_def]; norm_num

/-- Concrete determinant and `IsUnit` positive/negative witnesses on `Matrix (Fin 2) (Fin 2) ℝ` at
$\gamma = 7/6$, $\omega_0 = 5/6$, $R_1 = -12/5$, $W_1 = 0$, $y_* = 1$, $\rho_0 = 1$:
$\det \mathcal{A}_0 = 0$ (not invertible) whereas $\det \mathcal{A}_2 = 725 / 54 > 0$ (invertible).
-/
theorem witness_sonicMatrixA_det_zero_and_two :
    (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 0).det = 0 ∧
    ¬ IsUnit (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 0) ∧
    (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 2).det = 725 / 54 ∧
    IsUnit (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 2) := by
  have hdet0 : (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 0).det = 0 := by
    rw [Matrix.det_fin_two, sonicMatrixA_zero_zero, sonicMatrixA_zero_one,
      sonicMatrixA_one_zero, sonicMatrixA_one_one]; norm_num
  have hdet2 : (sonicMatrixA (7 / 6) 1 1 (5 / 6) (-12 / 5) 0 2).det = 725 / 54 := by
    rw [Matrix.det_fin_two, sonicMatrixA_zero_zero, sonicMatrixA_zero_one,
      sonicMatrixA_one_zero, sonicMatrixA_one_one]; norm_num
  refine ⟨hdet0, ?_, hdet2, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  · rw [Matrix.isUnit_iff_isUnit_det, hdet2, isUnit_iff_ne_zero]; norm_num

end Witnesses

end Papers.arxiv_2107_12056

end
