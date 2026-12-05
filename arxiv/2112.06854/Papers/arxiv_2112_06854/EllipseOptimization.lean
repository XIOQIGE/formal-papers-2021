module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Shafaet Islam, Qiqi Wang,
   "Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations",
   arXiv:2112.06854v1, https://arxiv.org/abs/2112.06854. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06854.SymmetricSRJ

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Complex Ellipse Minimax Optimization (`sec3-optimization.tex`)

Formalization of Section 3 (*Extension of SRJ schemes to nonsymmetric linear systems*) of
Mohammad Shafaet Islam and Qiqi Wang, *"Scheduled Relaxation Jacobi schemes for non-elliptic
partial differential equations"* (`arXiv:2112.06854v1`).

## Main declarations

- `Papers.«arxiv-2112.06854».srjEllipseSemiMajor`, `Papers.«arxiv-2112.06854».srjEllipseSemiMinor`,
  `Papers.«arxiv-2112.06854».srjEllipseCenter`, `Papers.«arxiv-2112.06854».srjFocalDistance`,
  `Papers.«arxiv-2112.06854».srjEllipse`, `Papers.«arxiv-2112.06854».mem_srjEllipse_iff_quad`,
  `Papers.«arxiv-2112.06854».srjEllipseSemiMajor_strictMonoOn`,
  `Papers.«arxiv-2112.06854».srjEllipseSemiMinor_strictMono_c`:
  Equations `(21)`–`(24)` (`eqn:ellipse-region`–`eqn:offset`) and monotonicity of the elliptical
  optimization region $\mathcal{E}(M, c)$ in $M$ and $c$ (`fig:vary M`, `fig:vary c`).
- `Papers.«arxiv-2112.06854».srjChebyshevPoly`, `Papers.«arxiv-2112.06854».srjChebyshevWeight`,
  `Papers.«arxiv-2112.06854».norm_eval_srjChebyshevPoly_le`,
  `Papers.«arxiv-2112.06854».norm_eval_srjChebyshevPoly_lt_one`,
  `Papers.«arxiv-2112.06854».srjChebyshevPoly_eq_srjAmplificationPoly`:
  Analytic Manteuffel–Chebyshev SRJ schemes on $\mathcal{E}(M, c)$, proving unconditional $< 1$
  amplification across $\mathcal{E}(M, c)$ (`fig:optimization-robustness`) and $[-1, 1)$.
- `Papers.«arxiv-2112.06854».srjMaxModulus`, `Papers.«arxiv-2112.06854».srjSignedRealSup`,
  `Papers.«arxiv-2112.06854».srjSignedRealSup_counterexample`,
  `Papers.«arxiv-2112.06854».third_le_srjMaxModulus_zero`,
  `Papers.«arxiv-2112.06854».srjMaxModulus_zero_chebyshev_eq_third`:
  Modulus-repaired minimax amplification objective (`eqn:minimization-srj-real`,
  `eqn:optimization-ellipse`), errata counterexample for omitting $|\cdot|$, and global Chebyshev
  equioscillation minimax optimality ($\ge 1/3$ for all length-$\le M$ real schedules, achieved with
  equality by the symmetric SRJ scheme).
- `Papers.«arxiv-2112.06854».srjSmoothObjective`,
  `Papers.«arxiv-2112.06854».hasFDerivAt_srjSmoothObjective`,
  `Papers.«arxiv-2112.06854».srjSmoothConstraint`,
  `Papers.«arxiv-2112.06854».srjMinimax_equiv_smoothConstrained`,
  `Papers.«arxiv-2112.06854».srjChebyshevExtremaNode`, `Papers.«arxiv-2112.06854».srjRealTestPoint`,
  `Papers.«arxiv-2112.06854».srjRealTestPointSet`,
  `Papers.«arxiv-2112.06854».card_srjRealTestPointSet`,
  `Papers.«arxiv-2112.06854».srjEllipseUpperTestPoint`,
  `Papers.«arxiv-2112.06854».srjEllipseLowerTestPoint`,
  `Papers.«arxiv-2112.06854».srjEllipseTestPointSet`,
  `Papers.«arxiv-2112.06854».card_srjEllipseTestPointSet_eq_two_mul`,
  `Papers.«arxiv-2112.06854».srjMaxModulus_srjEllipse_eq_sSup_boundary`:
  Equations `(25)`–`(31)` (`eqn:optimization-ellipse-smooth` through `eqn:constraint`), proving
  epigraph equivalence, the Fréchet derivative of $J(\vec{x}) = \bar{g}^2$, exact cardinalities
  $M + 1$ and $2M$ of the real and complex boundary test-point sets, and boundary reduction via the
  maximum modulus principle.
- `Papers.«arxiv-2112.06854».srjTable3M2`, `Papers.«arxiv-2112.06854».srjTable4M5`,
  `Papers.«arxiv-2112.06854».srjOptimizedM7Half`,
  `Papers.«arxiv-2112.06854».abs_eval_srjTable4M5_lt_one`,
  `Papers.«arxiv-2112.06854».srjSymM5_exceeds_one_on_halfEllipse`,
  `Papers.«arxiv-2112.06854».srjSymM7_exceeds_one_on_halfEllipse`:
  Tables 3–4 (`tab:srj-schemes-M2`, `tab:srj-schemes-M5`), real $[-1, 1)$ contraction of all five
  Table 4 schemes, and Figure 6 (`fig:amplification_comparison_ellipse`) for both the tabulated
  optimized schemes and closed-form Chebyshev polynomials at $M = 5$ and $M = 7$.

## Source correspondence

- `sec3-optimization.tex`
  (`\label{sec:srj-for-nonsymmetric-schemes}`):
  - `\label{eqn:minimization-srj-real}`, `\label{eqn:optimization-ellipse}`: `srjMaxModulus`,
    `srjSignedRealSup`, `srjSignedRealSup_counterexample`, `third_le_srjMaxModulus_zero`,
    `srjMaxModulus_zero_chebyshev_eq_third`.
  - `\label{eqn:ellipse-region}`, `\label{eqn:semi-major}`, `\label{eqn:semi-minor}`,
    `\label{eqn:offset}`: `srjEllipseSemiMajor`, `srjEllipseSemiMinor`, `srjEllipseCenter`,
    `srjEllipse`, `mem_srjEllipse_iff_quad`, `srjEllipseSemiMajor_strictMonoOn`,
    `srjEllipseSemiMinor_strictMono_c`.
  - `\label{eqn:optimization-ellipse-smooth}`, `\label{eqn:objective}`,
    `\label{eqn:objective-jacobian}`, `\label{eqn:constraint}`: `srjSmoothObjective`,
    `hasFDerivAt_srjSmoothObjective`, `srjSmoothConstraint`, `srjMinimax_equiv_smoothConstrained`.
  - `\label{eqn:real-test-points}`, `\label{eqn:ellipse-test-points}`: `srjChebyshevExtremaNode`,
    `srjRealTestPoint`, `eval_srjChebyshevPoly_zero_realTestPoint`, `srjEllipseUpperTestPoint`,
    `srjEllipseLowerTestPoint`, `srjEllipseTestPointSet`, `card_srjEllipseTestPointSet_eq_two_mul`,
    `srjMaxModulus_srjEllipse_eq_sSup_boundary`.
  - `\label{tab:srj-schemes-M2}`, `\label{tab:srj-schemes-M5}`,
    `\label{fig:optimization-robustness}`, `\label{fig:amplification_comparison_ellipse}`:
    `norm_eval_srjChebyshevPoly_lt_one`, `srjTable3M2`, `srjTable4M5`,
    `srjSymM5_exceeds_one_on_halfEllipse`, `srjSymM7_exceeds_one_on_halfEllipse`.

-/

public section

namespace Papers.arxiv_2112_06854

open Filter Polynomial Set
open scoped Topology

/-! ### 1. Elliptical Spectral Regions and Analytic Chebyshev-Ellipse Schemes (Eqs. 21–24) -/

section EllipseGeometryAndChebyshevScheme

/-- Equation `(22)` (`eqn:semi-major`): ellipse semi-major axis $a(M) = (\lambda_{\max}(M) + 1)/2$.
-/
noncomputable def srjEllipseSemiMajor (M : ℕ) : ℝ :=
  (srjLambdaMax M + 1) / 2

theorem srjEllipseSemiMajor_def (M : ℕ) :
    srjEllipseSemiMajor M = (srjLambdaMax M + 1) / 2 := by rfl

/-- Equation `(23)` (`eqn:semi-minor`): ellipse semi-minor axis $b(M, c) = c \cdot a(M)$. -/
noncomputable def srjEllipseSemiMinor (M : ℕ) (c : ℝ) : ℝ :=
  c * srjEllipseSemiMajor M

theorem srjEllipseSemiMinor_def (M : ℕ) (c : ℝ) :
    srjEllipseSemiMinor M c = c * srjEllipseSemiMajor M := by rfl

/-- Equation `(24)` (`eqn:offset`): ellipse horizontal center $x_c(M) = (\lambda_{\max}(M) - 1)/2$.
-/
noncomputable def srjEllipseCenter (M : ℕ) : ℝ :=
  (srjLambdaMax M - 1) / 2

theorem srjEllipseCenter_def (M : ℕ) :
    srjEllipseCenter M = (srjLambdaMax M - 1) / 2 := by rfl

/-- Focal half-distance $f(M, c) = \sqrt{a(M)^2 - b(M, c)^2}$ of $\mathcal{E}(M, c)$. -/
noncomputable def srjFocalDistance (M : ℕ) (c : ℝ) : ℝ :=
  manteuffelFocalDist (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c)

theorem srjFocalDistance_def (M : ℕ) (c : ℝ) :
    srjFocalDistance M c =
      manteuffelFocalDist (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c) := by rfl

/-- Equation `(21)` (`eqn:ellipse-region`): closed elliptical region $\mathcal{E}(M, c)$ centered
at $x_c(M)$ with semi-axes $a(M)$ and $b(M, c)$. -/
noncomputable def srjEllipse (M : ℕ) (c : ℝ) : Set ℂ :=
  Complex.shiftedClosedEllipse (srjEllipseCenter M) (srjEllipseSemiMajor M)
    (srjEllipseSemiMinor M c)

theorem srjEllipse_def (M : ℕ) (c : ℝ) :
    srjEllipse M c =
      Complex.shiftedClosedEllipse (srjEllipseCenter M) (srjEllipseSemiMajor M)
        (srjEllipseSemiMinor M c) := by rfl

theorem srjEllipseSemiMajor_eq (M : ℕ) :
    srjEllipseSemiMajor M = 2 / (1 + srjLambdaStar M) := by
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_le_srjLambdaStar M]
  rw [srjEllipseSemiMajor_def, srjLambdaMax_def]; field_simp [hden]; ring

theorem srjEllipseCenter_eq (M : ℕ) :
    srjEllipseCenter M = (1 - srjLambdaStar M) / (1 + srjLambdaStar M) := by
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_le_srjLambdaStar M]
  rw [srjEllipseCenter_def, srjLambdaMax_def]; field_simp [hden]; ring

theorem srjEllipseSemiMajor_pos {M : ℕ} (hM : 1 ≤ M) : 0 < srjEllipseSemiMajor M := by
  rw [srjEllipseSemiMajor_def]; linarith [neg_one_lt_srjLambdaMax hM]

private lemma srjEllipse_params_valid {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    0 ≤ srjEllipseSemiMinor M c ∧
      srjEllipseSemiMinor M c < srjEllipseSemiMajor M ∧
      srjEllipseCenter M + srjEllipseSemiMajor M < 1 ∧
      srjEllipseCenter M - srjEllipseSemiMajor M = -1 := by
  have ha : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  refine ⟨mul_nonneg hc0 ha.le, ?_, ?_, ?_⟩
  · rw [srjEllipseSemiMinor_def]; nlinarith
  · rw [srjEllipseCenter_def, srjEllipseSemiMajor_def]; linarith [srjLambdaMax_lt_one hM]
  · rw [srjEllipseCenter_def, srjEllipseSemiMajor_def]; ring

/-- Equations `(21)`–`(24)` (`eqn:ellipse-region`–`eqn:offset`): for $M \ge 1$ and $c > 0$, a
complex point $z = x + \mathrm{i} y$ belongs to `srjEllipse M c` if and only if
$(x - x_c(M))^2 / a(M)^2 + y^2 / b(M, c)^2 \le 1$. -/
theorem mem_srjEllipse_iff_quad {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) (z : ℂ) :
    z ∈ srjEllipse M c ↔
      (z.re - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2 +
        z.im ^ 2 / srjEllipseSemiMinor M c ^ 2 ≤ 1 := by
  have ha : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  exact Complex.mem_shiftedClosedEllipse_iff_sq ha (mul_pos hc ha) z

/-- Strict monotonicity of the SRJ semi-major axis $a(M)$ for $M \ge 1$ (`fig:vary M`). -/
theorem srjEllipseSemiMajor_strictMonoOn : StrictMonoOn srjEllipseSemiMajor {M : ℕ | 1 ≤ M} := by
  intro m hm n hn hmn
  have hlt := srjLambdaStar_strictAntiOn hm hn hmn
  have hm_pos : 0 < 1 + srjLambdaStar m := by linarith [one_lt_srjLambdaStar hm]
  have hn_pos : 0 < 1 + srjLambdaStar n := by linarith [one_lt_srjLambdaStar hn]
  rw [srjEllipseSemiMajor_eq, srjEllipseSemiMajor_eq]
  exact div_lt_div_of_pos_left two_pos hn_pos (by linarith)

/-- Strict monotonicity of the SRJ semi-minor axis $b(M, c)$ in $c$ for fixed $M \ge 1$
(`fig:vary c`). -/
theorem srjEllipseSemiMinor_strictMono_c {M : ℕ} (hM : 1 ≤ M) :
    StrictMono (srjEllipseSemiMinor M) := by
  intro c₁ c₂ hc
  rw [srjEllipseSemiMinor_def, srjEllipseSemiMinor_def]
  exact mul_lt_mul_of_pos_right hc (srjEllipseSemiMajor_pos hM)

/-- Manteuffel–Chebyshev SRJ amplification polynomial specialized to $\mathcal{E}(M, c)$. -/
noncomputable def srjChebyshevPoly (M : ℕ) (c : ℝ) : Polynomial ℝ :=
  manteuffelEllipsePoly M (srjEllipseCenter M) (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c)

theorem srjChebyshevPoly_def (M : ℕ) (c : ℝ) :
    srjChebyshevPoly M c =
      manteuffelEllipsePoly M (srjEllipseCenter M) (srjEllipseSemiMajor M)
        (srjEllipseSemiMinor M c) := by rfl

/-- $k$-th nodal relaxation weight of `srjChebyshevPoly M c`. -/
noncomputable def srjChebyshevWeight (M : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  manteuffelWeight M (srjEllipseCenter M) (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c) k

theorem srjChebyshevWeight_def (M : ℕ) (c : ℝ) (k : ℕ) :
    srjChebyshevWeight M c k =
      manteuffelWeight M (srjEllipseCenter M) (srjEllipseSemiMajor M)
        (srjEllipseSemiMinor M c) k := by rfl

/-- At $c = 0$, `srjChebyshevPoly M 0` coincides identically with Section 2's symmetric
amplification polynomial `srjSymChebyshevPoly M`. -/
@[simp, grind =]
theorem srjChebyshevPoly_zero (M : ℕ) :
    srjChebyshevPoly M 0 = srjSymChebyshevPoly M := by
  rw [srjChebyshevPoly_def, srjSymChebyshevPoly_def, srjEllipseCenter_def, srjEllipseSemiMajor_def,
    srjEllipseSemiMinor_def, zero_mul]

/-- Closed-form focal half-distance $f(M, c) = a(M) \sqrt{1 - c^2}$ for $M \ge 1$. -/
theorem srjFocalDistance_eq {M : ℕ} (hM : 1 ≤ M) (c : ℝ) :
    srjFocalDistance M c = srjEllipseSemiMajor M * Real.sqrt (1 - c ^ 2) := by
  have ha : 0 ≤ srjEllipseSemiMajor M := (srjEllipseSemiMajor_pos hM).le
  rw [srjFocalDistance_def, manteuffelFocalDist_def, srjEllipseSemiMinor_def,
    show srjEllipseSemiMajor M ^ 2 - (c * srjEllipseSemiMajor M) ^ 2 =
      srjEllipseSemiMajor M ^ 2 * (1 - c ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-- Explicit complex Chebyshev-ellipse bound on `srjEllipse M c` (`fig:optimization-robustness`):
for $M \ge 1$ and $0 \le c < 1$, $\|G_{M,c}^*(z)\| \le T_M(1/\sqrt{1-c^2}) /
T_M(\lambda^*(M)/\sqrt{1-c^2})$ throughout $\mathcal{E}(M, c)$. -/
theorem norm_eval_srjChebyshevPoly_le {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {z : ℂ} (hz : z ∈ srjEllipse M c) :
    ‖((srjChebyshevPoly M c).map Complex.ofRealHom).eval z‖ ≤
      (Chebyshev.T ℝ M).eval (1 / Real.sqrt (1 - c ^ 2)) /
        (Chebyshev.T ℝ M).eval (srjLambdaStar M / Real.sqrt (1 - c ^ 2)) := by
  obtain ⟨hb, hba, hx1, _⟩ := srjEllipse_params_valid hM hc0 hc1
  have hle := norm_eval_manteuffelEllipsePoly_le hM hb hba hx1 hz
  have ha_ne : srjEllipseSemiMajor M ≠ 0 := (srjEllipseSemiMajor_pos hM).ne'
  have hs_ne : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_lt_srjLambdaStar hM]
  have hf := srjFocalDistance_eq hM c
  rw [srjFocalDistance_def] at hf
  have harg1 : srjEllipseSemiMajor M /
      manteuffelFocalDist (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c) =
      1 / Real.sqrt (1 - c ^ 2) := by
    rw [hf]; field_simp [ha_ne, hs_ne]
  have harg2 : (1 - srjEllipseCenter M) /
      manteuffelFocalDist (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c) =
      srjLambdaStar M / Real.sqrt (1 - c ^ 2) := by
    rw [hf, srjEllipseCenter_eq, srjEllipseSemiMajor_eq]
    field_simp [hden, hs_ne]; ring
  rwa [← srjChebyshevPoly_def, harg1, harg2] at hle

/-- Strict contraction $\|G_{M,c}^*(z)\| < 1$ across `srjEllipse M c` for all $M \ge 1$ and
$0 \le c < 1$ (`fig:optimization-robustness`). -/
theorem norm_eval_srjChebyshevPoly_lt_one {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {z : ℂ} (hz : z ∈ srjEllipse M c) :
    ‖((srjChebyshevPoly M c).map Complex.ofRealHom).eval z‖ < 1 := by
  obtain ⟨hb, hba, hx1, _⟩ := srjEllipse_params_valid hM hc0 hc1
  exact norm_eval_manteuffelEllipsePoly_lt_one hM hb hba hx1 hz

/-- Real-axis attenuation $|G_{M,c}^*(x)| < 1$ on $[-1, 1)$ for all $M \ge 1$ and $0 \le c < 1$. -/
theorem abs_eval_srjChebyshevPoly_lt_one_of_mem_Ico {M : ℕ} (hM : 1 ≤ M) {c x : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hx_lo : -1 ≤ x) (hx_hi : x < 1) :
    |(srjChebyshevPoly M c).eval x| < 1 := by
  obtain ⟨hb, hba, hx1, hlo⟩ := srjEllipse_params_valid hM hc0 hc1
  exact abs_eval_manteuffelEllipsePoly_lt_one_of_mem_Ico hM hb hba hx1 (hlo.symm ▸ hx_lo) hx_hi

/-- Exact nodal product factorization of `srjChebyshevPoly M c` into `M` weights $> 1/2$. -/
theorem srjChebyshevPoly_eq_srjAmplificationPoly {M : ℕ} (hM : 1 ≤ M) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    srjChebyshevPoly M c =
      srjAmplificationPoly (List.ofFn fun k : Fin M ↦ srjChebyshevWeight M c k.1) ∧
      ∀ k : Fin M, 1 / 2 < srjChebyshevWeight M c k.1 := by
  obtain ⟨hb, hba, hx1, hlo⟩ := srjEllipse_params_valid hM hc0 hc1
  exact ⟨manteuffelEllipsePoly_eq_srjAmplificationPoly hM hb hba hx1,
    fun k ↦ half_lt_manteuffelWeight hM hb hba hlo.symm.le hx1 k.isLt⟩

end EllipseGeometryAndChebyshevScheme

/-! ### 2. Minimax Formulation, Smooth Epigraph Program, and Test Points (Eqs. 19–20, 25–31) -/

section MinimaxAndTestPoints

/-- Repaired minimax amplification objective (`eqn:minimization-srj-real`,
`eqn:optimization-ellipse`): supremum of $\|G_M(z; \omega)\|$ over $S \subseteq \mathbb{C}$. -/
noncomputable def srjMaxModulus (S : Set ℂ) (ω : List ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖) '' S)

theorem srjMaxModulus_def (S : Set ℂ) (ω : List ℝ) :
    srjMaxModulus S ω =
      sSup ((fun z : ℂ ↦ ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖) '' S) := by rfl

/-- Literal signed real supremum $\sup_{\lambda \in (-1, \lambda_{\max}(M))} G_M(\lambda; \omega)$
from Equation `(19)` (`eqn:minimization-srj-real`) before adding $|\cdot|$. -/
noncomputable def srjSignedRealSup (M : ℕ) (ω : List ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ (srjAmplificationPoly ω).eval x) '' Ioo (-1) (srjLambdaMax M))

/-- **Errata counterexample (`sec3-optimization.tex`, Equation `(19)`
`eqn:minimization-srj-real`)**: at $M = 1$, $\mathcal{R} = (-1, \lambda_{\max}(1)) = (-1, 0)$ is
nonempty, and for every $K \in \mathbb{R}$ there exists $\omega > 0$ such that the literal signed
supremum $\sup_{\lambda \in \mathcal{R}} G_1(\lambda; \omega) \le K - 1 < K$ is arbitrarily
negative while $|G_1(-1/2; \omega)| \ge \max(1, (3(-K) + 2)/2)$ grows unboundedly. -/
theorem srjSignedRealSup_counterexample (K : ℝ) :
    ∃ ω : ℝ, 0 < ω ∧
      srjSignedRealSup 1 [ω] ≤ K - 1 ∧
      (-1 / 2 : ℝ) ∈ Ioo (-1) (srjLambdaMax 1) ∧
      max 1 ((3 * (-K) + 2) / 2) ≤ |(srjAmplificationPoly [ω]).eval (-1 / 2)| := by
  let ω : ℝ := max 2 (2 - K)
  have hω_ge2 : 2 ≤ ω := le_max_left 2 (2 - K)
  have hω_geK : 2 - K ≤ ω := le_max_right 2 (2 - K)
  refine ⟨ω, by linarith, ?_, by rw [srjLambdaMax_one]; norm_num, ?_⟩
  · rw [srjSignedRealSup, srjLambdaMax_one]
    have hne : ((fun x : ℝ ↦ (srjAmplificationPoly [ω]).eval x) '' Ioo (-1 : ℝ) 0).Nonempty :=
      ⟨(srjAmplificationPoly [ω]).eval (-1 / 2), -1 / 2, by norm_num, rfl⟩
    have hle1 : sSup ((fun x : ℝ ↦ (srjAmplificationPoly [ω]).eval x) '' Ioo (-1 : ℝ) 0) ≤
        1 - ω := by
      refine csSup_le hne ?_
      rintro y ⟨x, ⟨hx1, hx0⟩, rfl⟩
      simp only [srjAmplificationPoly_eval, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      nlinarith
    linarith
  · simp only [srjAmplificationPoly_eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have hneg : (1 - ω) + ω * (-1 / 2 : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg, max_le_iff]
    constructor <;> linarith

/-- Maximum modulus reduction on `srjEllipse M c` (Section 3.2, line 78): for $M \ge 1$ and
$c > 0$, the supremum of $\|G_M(z; \omega)\|$ over $\mathcal{E}(M, c)$ equals its supremum over
$\partial \mathcal{E}(M, c)$. -/
theorem srjMaxModulus_srjEllipse_eq_sSup_boundary {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    (ω : List ℝ) :
    srjMaxModulus (srjEllipse M c) ω =
      srjMaxModulus
        (Complex.shiftedEllipseBoundary (srjEllipseCenter M) (srjEllipseSemiMajor M)
          (srjEllipseSemiMinor M c)) ω := by
  let P : Polynomial ℂ := srjAmplificationPoly (ω.map Complex.ofReal)
  let f : ℂ → ℝ := fun z ↦ ‖P.eval z‖
  have hf_cont : Continuous f := continuous_norm.comp P.continuous
  let E := srjEllipse M c
  let B := Complex.shiftedEllipseBoundary (srjEllipseCenter M) (srjEllipseSemiMajor M)
    (srjEllipseSemiMinor M c)
  have ha : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have hb : 0 < srjEllipseSemiMinor M c := mul_pos hc ha
  have hB_sub : B ⊆ E := Complex.shiftedEllipseBoundary_subset_shiftedClosedEllipse _ _ _
  have hB_nonempty : B.Nonempty := by
    refine ⟨((srjLambdaMax M : ℝ) : ℂ), ?_⟩
    rw [show (((srjLambdaMax M : ℝ) : ℂ) ∈ B) ↔ _ from
      Complex.mem_shiftedEllipseBoundary _ _ _ _]
    refine ⟨1, 0, by norm_num, ?_, by simp⟩
    rw [srjEllipseCenter_def, srjEllipseSemiMajor_def]; simp only [Complex.ofReal_re]; ring
  have hE_nonempty : E.Nonempty := hB_nonempty.mono hB_sub
  have hE_comp : IsCompact E := Complex.isCompact_shiftedClosedEllipse ha hb
  have hB_closed : IsClosed B := by
    have hEq : B = {z : ℂ | (z.re - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2 +
        z.im ^ 2 / srjEllipseSemiMinor M c ^ 2 = 1} := by
      ext z
      change z ∈ B ↔ (z.re - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2 +
        z.im ^ 2 / srjEllipseSemiMinor M c ^ 2 = 1
      rw [show (z ∈ B) ↔ _ from Complex.mem_shiftedEllipseBoundary _ _ _ _]
      constructor
      · rintro ⟨u, v, huv, hre, him⟩
        have hre' : z.re - srjEllipseCenter M = srjEllipseSemiMajor M * u := by linarith
        rw [hre', him, mul_pow, mul_pow, mul_div_cancel_left₀ _ (sq_pos_of_pos ha).ne',
          mul_div_cancel_left₀ _ (sq_pos_of_pos hb).ne']
        exact huv
      · intro hsq
        refine ⟨(z.re - srjEllipseCenter M) / srjEllipseSemiMajor M,
          z.im / srjEllipseSemiMinor M c, by rwa [div_pow, div_pow], ?_, ?_⟩
        · field_simp [ha.ne']; ring
        · field_simp [hb.ne']
    rw [hEq]
    exact isClosed_eq (by fun_prop) continuous_const
  have hB_comp : IsCompact B := IsCompact.of_isClosed_subset hE_comp hB_closed hB_sub
  refine le_antisymm ?_ (csSup_le_csSup (hE_comp.image hf_cont).bddAbove (hB_nonempty.image f)
    (Set.image_mono hB_sub))
  refine csSup_le (hE_nonempty.image f) ?_
  rintro y ⟨z, hz, rfl⟩
  let K : ℝ := sSup (f '' B)
  have hbound_frontier : ∀ w ∈ frontier (Complex.shiftedOpenEllipse (srjEllipseCenter M)
      (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c)), ‖P.eval w‖ ≤ K := fun w hw ↦
    le_csSup (hB_comp.image hf_cont).bddAbove
      ⟨w, Complex.frontier_shiftedOpenEllipse_subset ha hb hw, rfl⟩
  have hz_cl : z ∈ closure (Complex.shiftedOpenEllipse (srjEllipseCenter M)
      (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c)) := by
    rwa [Complex.closure_shiftedOpenEllipse ha hb]
  have h_bdd : Bornology.IsBounded (Complex.shiftedOpenEllipse (srjEllipseCenter M)
      (srjEllipseSemiMajor M) (srjEllipseSemiMinor M c)) :=
    hE_comp.isBounded.subset (Complex.shiftedOpenEllipse_subset_shiftedClosedEllipse _ _ _)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le h_bdd P.differentiable.diffContOnCl
    hbound_frontier hz_cl

/-- Equation `(29)` (`eqn:objective`): smooth scalar objective $J(\omega, \bar{g}) = \bar{g}^2$ on
`(Fin M → ℝ) × ℝ`. -/
def srjSmoothObjective (M : ℕ) (x : (Fin M → ℝ) × ℝ) : ℝ := x.2 ^ 2

theorem srjSmoothObjective_def (M : ℕ) (x : (Fin M → ℝ) × ℝ) :
    srjSmoothObjective M x = x.2 ^ 2 := by rfl

/-- Equation `(30)` (`eqn:objective-jacobian`): exact Fréchet derivative of $J(\omega, \bar{g}) =
\bar{g}^2$, vanishing on all $M$ weight coordinates and equal to $2 \bar{g}$ on the last coordinate.
-/
theorem hasFDerivAt_srjSmoothObjective (M : ℕ) (x : (Fin M → ℝ) × ℝ) :
    HasFDerivAt (srjSmoothObjective M)
      ((2 * x.2) • ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ) x := by
  have h := ((ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ).hasFDerivAt (x := x)).pow 2
  have heq : srjSmoothObjective M = fun y : (Fin M → ℝ) × ℝ ↦
      (ContinuousLinearMap.snd ℝ (Fin M → ℝ) ℝ y) ^ 2 := by
    funext y; rfl
  rw [heq]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, two_smul]
  ring

/-- Equation `(31)` (`eqn:constraint`): smooth inequality constraint function
$c_z(\omega, \bar{g}) = \bar{g}^2 - \|G_M(z; \omega)\|^2 \ge 0$ at test point $z \in \mathbb{C}$. -/
noncomputable def srjSmoothConstraint (M : ℕ) (z : ℂ) (x : (Fin M → ℝ) × ℝ) : ℝ :=
  x.2 ^ 2 - ‖(srjAmplificationPoly ((List.ofFn x.1).map Complex.ofReal)).eval z‖ ^ 2

theorem srjSmoothConstraint_def (M : ℕ) (z : ℂ) (x : (Fin M → ℝ) × ℝ) :
    srjSmoothConstraint M z x =
      x.2 ^ 2 - ‖(srjAmplificationPoly ((List.ofFn x.1).map Complex.ofReal)).eval z‖ ^ 2 := by rfl

/-- Equation `(25)` (`eqn:optimization-ellipse-smooth`) epigraph equivalence: for any finite
nonempty test-point set `T : Finset ℂ`, `∀ z ∈ T, 0 ≤ srjSmoothConstraint M z (ω, g)` holds for
`g ≥ 0` if and only if `srjMaxModulus (↑T) (List.ofFn ω) ≤ g`. -/
theorem srjMinimax_equiv_smoothConstrained {M : ℕ} {T : Finset ℂ} (hT : T.Nonempty)
    (ω : Fin M → ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (∀ z ∈ T, 0 ≤ srjSmoothConstraint M z (ω, g)) ↔
      srjMaxModulus (T : Set ℂ) (List.ofFn ω) ≤ g := by
  let fn : ℂ → ℝ := fun z ↦ ‖(srjAmplificationPoly ((List.ofFn ω).map Complex.ofReal)).eval z‖
  have hne : (fn '' (T : Set ℂ)).Nonempty := (Finset.coe_nonempty.mpr hT).image fn
  have hfin : (fn '' (T : Set ℂ)).Finite := T.finite_toSet.image fn
  constructor
  · intro hcon
    refine csSup_le hne ?_
    rintro y ⟨z, hz, rfl⟩
    exact (sq_le_sq₀ (norm_nonneg _) hg).mp (sub_nonneg.mp (hcon z hz))
  · intro hle z hz
    rw [srjSmoothConstraint_def, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_csSup hfin.bddAbove ⟨z, hz, rfl⟩).trans hle) 2

/-- Equation `(26)`: Chebyshev extremum node $x_i^{T_M} = \cos(i \pi / M)$ for $0 \le i \le M$. -/
noncomputable def srjChebyshevExtremaNode (M i : ℕ) : ℝ :=
  Real.cos ((i : ℝ) * Real.pi / (M : ℝ))

/-- Equation `(27)` (`eqn:real-test-points`): affine-mapped real test point
$x_i^{G_M} = g_M(\cos(i \pi / M))$ in $[-1, \lambda_{\max}(M)]$. -/
noncomputable def srjRealTestPoint (M i : ℕ) : ℝ :=
  srjInverseAffine M (srjChebyshevExtremaNode M i)

/-- At each of the $M + 1$ real test points $x_i^{G_M}$ ($0 \le i \le M$), the symmetric
polynomial $G_{M,0}^*$ attains exact alternating extrema $(-1)^i / 3$. -/
theorem eval_srjChebyshevPoly_zero_realTestPoint {M : ℕ} (hM : 1 ≤ M) (i : ℕ) :
    (srjChebyshevPoly M 0).eval (srjRealTestPoint M i) = (-1 : ℝ) ^ i / 3 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [srjChebyshevPoly_zero, srjSymChebyshevPoly_eval hM, srjRealTestPoint,
    (srjForwardAffine_comp_inverse M 0 _).1, srjChebyshevExtremaNode, Chebyshev.T_real_cos]
  have harg : ((M : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (M : ℝ)) = (i : ℝ) * Real.pi := by
    push_cast; field_simp [hM_ne]
  rw [harg, Real.cos_nat_mul_pi]

private lemma srjRealTestPoint_mem_and_anti {M : ℕ} (hM : 1 ≤ M) :
    (∀ i ≤ M, srjRealTestPoint M i ∈ Icc (-1) (srjLambdaMax M)) ∧
      StrictAntiOn (srjRealTestPoint M) {i : ℕ | i ≤ M} := by
  have hden_pos : 0 < 1 + srjLambdaStar M := by linarith [one_lt_srjLambdaStar hM]
  have hang_mem : ∀ i ≤ M, (i : ℝ) * Real.pi / (M : ℝ) ∈ Icc 0 Real.pi := fun i hi ↦
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (Nat.cast_nonneg _), by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM), mul_comm Real.pi]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) Real.pi_pos.le⟩
  refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · have hcos_lo : -1 ≤ srjChebyshevExtremaNode M i := Real.neg_one_le_cos _
    have hcos_hi : srjChebyshevExtremaNode M i ≤ 1 := Real.cos_le_one _
    refine ⟨?_, ?_⟩
    · rw [← srjInverseAffine_eval_neg_one M, srjRealTestPoint, srjInverseAffine_def,
        srjInverseAffine_def]
      have : 2 * (-1 : ℝ) / (1 + srjLambdaStar M) ≤
          2 * srjChebyshevExtremaNode M i / (1 + srjLambdaStar M) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      linarith
    · rw [← srjInverseAffine_eval_one M, srjRealTestPoint, srjInverseAffine_def,
        srjInverseAffine_def]
      have : 2 * srjChebyshevExtremaNode M i / (1 + srjLambdaStar M) ≤
          2 * 1 / (1 + srjLambdaStar M) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      linarith
  · have hang_lt : (i : ℝ) * Real.pi / (M : ℝ) < (j : ℝ) * Real.pi / (M : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos)
        (Nat.cast_pos.mpr hM)
    have hcos_lt : srjChebyshevExtremaNode M j < srjChebyshevExtremaNode M i :=
      Real.strictAntiOn_cos (hang_mem i hi) (hang_mem j hj) hang_lt
    rw [srjRealTestPoint, srjRealTestPoint, srjInverseAffine_def, srjInverseAffine_def]
    have : 2 * srjChebyshevExtremaNode M j / (1 + srjLambdaStar M) <
        2 * srjChebyshevExtremaNode M i / (1 + srjLambdaStar M) :=
      div_lt_div_of_pos_right (by linarith) hden_pos
    linarith

/-- Finite set of $M + 1$ real Chebyshev-mapped test points $\{x_0^{G_M}, \dots, x_M^{G_M}\}$ in
$[-1, \lambda_{\max}(M)]$ (`sec3-optimization.tex`, Equation `(27)` `eqn:real-test-points`, lines
76 & 98). -/
noncomputable def srjRealTestPointSet (M : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (M + 1)).image (srjRealTestPoint M)

@[simp] theorem mem_srjRealTestPointSet (M : ℕ) (x : ℝ) :
    x ∈ srjRealTestPointSet M ↔ ∃ i ≤ M, srjRealTestPoint M i = x := by
  classical
  change x ∈ (Finset.range (M + 1)).image (srjRealTestPoint M) ↔ _
  simp

/-- For every $M \ge 1$, `srjRealTestPointSet M` consists of exactly $M + 1$ distinct real test
points contained in $[-1, \lambda_{\max}(M)]$ (`sec3-optimization.tex`, lines 76 & 98). -/
theorem card_srjRealTestPointSet {M : ℕ} (hM : 1 ≤ M) :
    (srjRealTestPointSet M).card = M + 1 ∧
      ∀ x ∈ srjRealTestPointSet M, x ∈ Icc (-1) (srjLambdaMax M) := by
  classical
  obtain ⟨hmem, hanti⟩ := srjRealTestPoint_mem_and_anti hM
  have heq : srjRealTestPointSet M = (Finset.range (M + 1)).image (srjRealTestPoint M) := by
    dsimp [srjRealTestPointSet]
  rw [heq]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (M + 1)
    · intro i hi j hj hij
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact ((hanti hi' hj' hlt).ne' hij).elim
      · rfl
      · exact ((hanti hj' hi' hgt).ne hij).elim
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hmem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- **Global Chebyshev equioscillation minimax optimality at $c = 0$ (`sec3-optimization.tex`,
Equation `(19)` `eqn:minimization-srj-real`)**: for every $M \ge 1$ and every real schedule
`ω : List ℝ` of length `≤ M`, the maximum modulus of $G_M(\cdot; \omega)$ on
`srjEllipse M 0` ($= [-1, \lambda_{\max}(M)]$) is **at least $1/3$**, and the symmetric Chebyshev
schedule `srjChebyshevWeight M 0` attains $1/3$ with exact equality. -/
theorem third_le_srjMaxModulus_zero {M : ℕ} (hM : 1 ≤ M) {ω : List ℝ} (hlen : ω.length ≤ M) :
    1 / 3 ≤ srjMaxModulus (srjEllipse M 0) ω := by
  obtain ⟨hmem_Icc, hanti⟩ := srjRealTestPoint_mem_and_anti hM
  have ha : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have hminor0 : srjEllipseSemiMinor M 0 = 0 := by simp [srjEllipseSemiMinor_def]
  have hx_in_E : ∀ x ∈ Icc (-1) (srjLambdaMax M), (x : ℂ) ∈ srjEllipse M 0 := by
    intro x ⟨hx1, hx2⟩
    rw [srjEllipse_def, hminor0, Complex.mem_shiftedClosedEllipse_zero_minor ha.le]
    refine ⟨Complex.ofReal_im x, ?_⟩
    rw [Complex.ofReal_re, srjEllipseCenter_def, srjEllipseSemiMajor_def, abs_le]
    constructor <;> linarith
  let Q : Polynomial ℝ := srjAmplificationPoly ω
  let fn : ℂ → ℝ := fun z ↦ ‖(srjAmplificationPoly (ω.map Complex.ofReal)).eval z‖
  have hE_comp : IsCompact (srjEllipse M 0) := by
    have hEq : srjEllipse M 0 = Complex.ofReal '' Icc (-1) (srjLambdaMax M) := by
      ext z
      rw [srjEllipse_def, hminor0, Complex.mem_shiftedClosedEllipse_zero_minor ha.le]
      constructor
      · rintro ⟨him, hre⟩
        rw [srjEllipseCenter_def, srjEllipseSemiMajor_def, abs_le] at hre
        exact ⟨z.re, ⟨by linarith, by linarith⟩, Complex.ext rfl him.symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact (Complex.mem_shiftedClosedEllipse_zero_minor ha.le (x : ℂ)).mp
          (by simpa [srjEllipse_def, hminor0] using hx_in_E x hx)
    rw [hEq]
    exact isCompact_Icc.image Complex.continuous_ofReal
  have hbdd : BddAbove (fn '' srjEllipse M 0) :=
    (hE_comp.image (continuous_norm.comp (srjAmplificationPoly _).continuous)).bddAbove
  have hmap_list (l : List ℝ) : l.map Complex.ofReal = l.map Complex.ofRealHom :=
    List.map_congr_left fun x _ ↦ (Complex.ofRealHom_eq_coe x).symm
  have hQ_bound :
      ∀ x ∈ Icc (-1) (srjLambdaMax M), |Q.eval x| ≤ srjMaxModulus (srjEllipse M 0) ω := by
    intro x hx
    have hle := le_csSup hbdd ⟨(x : ℂ), hx_in_E x hx, rfl⟩
    have hmap :
        (srjAmplificationPoly (ω.map Complex.ofReal)).eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := by
      dsimp [Q]
      rw [hmap_list, ← srjAmplificationPoly_map Complex.ofRealHom ω,
        ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
    dsimp [fn] at hle
    rwa [hmap, Complex.norm_real, Real.norm_eq_abs] at hle
  by_contra! hlt
  let D : Polynomial ℝ := srjChebyshevPoly M 0 - Q
  have hD_sign : ∀ i ≤ M,
      (Even i → 0 < D.eval (srjRealTestPoint M i)) ∧
        (Odd i → D.eval (srjRealTestPoint M i) < 0) := by
    intro i hi
    have habs : |Q.eval (srjRealTestPoint M i)| < 1 / 3 :=
      (hQ_bound _ (hmem_Icc i hi)).trans_lt hlt
    rw [abs_lt] at habs
    have hP := eval_srjChebyshevPoly_zero_realTestPoint hM i
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · dsimp [D]; rw [eval_sub, hP, hev.neg_one_pow]; linarith
    · dsimp [D]; rw [eval_sub, hP, hodd.neg_one_pow]; linarith
  have hex_root : ∀ i : Fin M,
      ∃ r ∈ Ioo (srjRealTestPoint M (i.1 + 1)) (srjRealTestPoint M i.1), D.eval r = 0 := by
    intro i
    let a := srjRealTestPoint M (i.1 + 1)
    let b := srjRealTestPoint M i.1
    have hab : a < b := hanti (by omega : i.1 ≤ M) (by omega : i.1 + 1 ≤ M) (Nat.lt_succ_self i.1)
    have hsign_i := hD_sign i.1 (by omega)
    have hsign_s := hD_sign (i.1 + 1) (by omega)
    rcases Nat.even_or_odd i.1 with hev | hodd
    · have ha_neg : D.eval a < 0 := hsign_s.2 (hev.add_one)
      have hb_pos : 0 < D.eval b := hsign_i.1 hev
      have h0_mem : (0 : ℝ) ∈ (fun x ↦ D.eval x) '' Icc a b :=
        intermediate_value_Icc hab.le D.continuous.continuousOn ⟨ha_neg.le, hb_pos.le⟩
      rcases h0_mem with ⟨r, ⟨hra, hrb⟩, hr0⟩
      refine ⟨r, ⟨lt_of_le_of_ne hra ?_, lt_of_le_of_ne hrb ?_⟩, hr0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · have ha_pos : 0 < D.eval a := hsign_s.1 (Odd.add_odd hodd odd_one)
      have hb_neg : D.eval b < 0 := hsign_i.2 hodd
      have h0_mem : (0 : ℝ) ∈ (fun x ↦ D.eval x) '' Icc a b :=
        intermediate_value_Icc' hab.le D.continuous.continuousOn ⟨hb_neg.le, ha_pos.le⟩
      rcases h0_mem with ⟨r, ⟨hra, hrb⟩, hr0⟩
      refine ⟨r, ⟨lt_of_le_of_ne hra ?_, lt_of_le_of_ne hrb ?_⟩, hr0⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  choose rt hrt_mem hrt_zero using hex_root
  have hrt_inj : Function.Injective rt := by
    intro i j hij
    by_contra hne
    have hi_lt : i.1 < M := i.isLt
    have hj_lt : j.1 < M := j.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ij | hgt_ij
    · have hle_pt : srjRealTestPoint M j.1 ≤ srjRealTestPoint M (i.1 + 1) := by
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with heq | hlt'
        · rw [heq]
        · exact (hanti (show i.1 + 1 ≤ M by omega) (show j.1 ≤ M by omega) hlt').le
      linarith [(hrt_mem i).1, (hrt_mem j).2, hle_pt]
    · have hle_pt : srjRealTestPoint M i.1 ≤ srjRealTestPoint M (j.1 + 1) := by
        rcases eq_or_lt_of_le (show j.1 + 1 ≤ i.1 by omega) with heq | hlt'
        · rw [heq]
        · exact (hanti (show j.1 + 1 ≤ M by omega) (show i.1 ≤ M by omega) hlt').le
      linarith [(hrt_mem j).1, (hrt_mem i).2, hle_pt]
  have hrt_lt1 : ∀ i : Fin M, rt i < 1 := fun i ↦
    (hrt_mem i).2.trans ((hmem_Icc i.1 (by omega)).2.trans_lt (srjLambdaMax_lt_one hM))
  have hD_one : D.eval 1 = 0 := by
    obtain ⟨hb0, hba0, hx10, _⟩ := srjEllipse_params_valid hM le_rfl zero_lt_one
    dsimp [D, Q]
    rw [eval_sub, srjChebyshevPoly_def, manteuffelEllipsePoly_eval_one hM hb0 hba0 hx10,
      srjAmplificationPoly_eval_one, sub_self]
  have hD_ne : D ≠ 0 := by
    intro h0
    have := (hD_sign 0 (Nat.zero_le M)).1 Even.zero
    rw [h0, eval_zero] at this
    exact lt_irrefl 0 this
  have hD_deg : D.natDegree ≤ M := by
    have hP_deg : (srjChebyshevPoly M 0).natDegree = M := by
      have hlin_deg : (C ((srjLambdaStar M + 1) / 2) * X +
          C ((srjLambdaStar M - 1) / 2)).natDegree = 1 := by
        rw [natDegree_add_C, natDegree_C_mul (by linarith [one_lt_srjLambdaStar hM]), natDegree_X]
      rw [srjChebyshevPoly_zero, srjSymChebyshevPoly_eq_div_three hM,
        natDegree_C_mul (by norm_num), natDegree_comp, Chebyshev.natDegree_T, Int.natAbs_natCast,
        hlin_deg, mul_one]
    exact (natDegree_sub_le _ _).trans
      (max_le hP_deg.le ((natDegree_srjAmplificationPoly_le ω).trans hlen))
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image rt)
  have h1_not_mem : (1 : ℝ) ∉ Finset.univ.image rt := by
    rintro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; linarith [hrt_lt1 i]
  have hS_card : S.card = M + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_image_of_injective _ hrt_inj,
      Finset.card_fin]
  have hS_sub : S.val ⊆ D.roots := fun r hr ↦ by
    rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hr) with rfl | hr_img
    · exact hD_one
    · rcases Finset.mem_image.mp hr_img with ⟨i, _, rfl⟩
      exact hrt_zero i
  have hle_roots := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
  have : M + 1 ≤ M :=
    hS_card.symm.le.trans (hle_roots.trans ((Polynomial.card_roots' D).trans hD_deg))
  omega

/-- Exact minimax value $1/3$ attained on `srjEllipse M 0` by `srjChebyshevWeight M 0`. -/
theorem srjMaxModulus_zero_chebyshev_eq_third {M : ℕ} (hM : 1 ≤ M) :
    srjMaxModulus (srjEllipse M 0) (List.ofFn fun k : Fin M ↦ srjChebyshevWeight M 0 k.1) =
      1 / 3 := by
  let ws := List.ofFn fun k : Fin M ↦ srjChebyshevWeight M 0 k.1
  refine le_antisymm ?_ (third_le_srjMaxModulus_zero hM (by simp))
  have hfac := (srjChebyshevPoly_eq_srjAmplificationPoly hM le_rfl zero_lt_one).1
  have ha : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have hminor0 : srjEllipseSemiMinor M 0 = 0 := by simp [srjEllipseSemiMinor_def]
  have hne : ((fun z : ℂ ↦ ‖(srjAmplificationPoly (ws.map Complex.ofReal)).eval z‖) ''
      srjEllipse M 0).Nonempty := by
    refine ⟨_, (-1 : ℂ), ?_, rfl⟩
    rw [srjEllipse_def, hminor0, Complex.mem_shiftedClosedEllipse_zero_minor ha.le]
    refine ⟨by simp, ?_⟩
    rw [show (-1 : ℂ).re = -1 by simp, srjEllipseCenter_def, srjEllipseSemiMajor_def, abs_le]
    constructor <;> linarith [neg_one_lt_srjLambdaMax hM]
  refine csSup_le hne ?_
  rintro y ⟨z, hz, rfl⟩
  have hmap_ws : ws.map Complex.ofReal = ws.map Complex.ofRealHom :=
    List.map_congr_left fun x _ ↦ (Complex.ofRealHom_eq_coe x).symm
  dsimp only
  change ‖(srjAmplificationPoly (ws.map Complex.ofReal)).eval z‖ ≤ 1 / 3
  rw [hmap_ws, ← srjAmplificationPoly_map Complex.ofRealHom ws, ← hfac]
  have hle := norm_eval_srjChebyshevPoly_le hM le_rfl zero_lt_one hz
  simpa [eval_T_srjLambdaStar hM] using hle

/-- Equation `(28)` (`eqn:ellipse-test-points`): upper ellipse boundary test point
$x_j^{G_M} + \mathrm{i} b \sqrt{1 - (x_j^{G_M} - x_c)^2 / a^2}$. -/
noncomputable def srjEllipseUpperTestPoint (M : ℕ) (c : ℝ) (j : ℕ) : ℂ :=
  let x := srjRealTestPoint M j
  (x : ℂ) +
    ((srjEllipseSemiMinor M c *
      Real.sqrt (1 - (x - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2) : ℝ) : ℂ) *
      Complex.I

/-- Lower ellipse boundary test point
$x_j^{G_M} - \mathrm{i} b \sqrt{1 - (x_j^{G_M} - x_c)^2 / a^2}$ from Equation `(28)`. -/
noncomputable def srjEllipseLowerTestPoint (M : ℕ) (c : ℝ) (j : ℕ) : ℂ :=
  let x := srjRealTestPoint M j
  (x : ℂ) -
    ((srjEllipseSemiMinor M c *
      Real.sqrt (1 - (x - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2) : ℝ) : ℂ) *
      Complex.I

/-- Trigonometric identity and boundary membership for `srjEllipseUpperTestPoint` and
`srjEllipseLowerTestPoint` ($0 \le j \le M$). -/
theorem srjEllipseTestPoint_trig_and_mem_boundary {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M) (c : ℝ) :
    let θ := (j : ℝ) * Real.pi / (M : ℝ)
    srjEllipseUpperTestPoint M c j =
      ((srjEllipseCenter M + srjEllipseSemiMajor M * Real.cos θ : ℝ) : ℂ) +
        ((srjEllipseSemiMinor M c * Real.sin θ : ℝ) : ℂ) * Complex.I ∧
    srjEllipseLowerTestPoint M c j =
      ((srjEllipseCenter M + srjEllipseSemiMajor M * Real.cos θ : ℝ) : ℂ) -
        ((srjEllipseSemiMinor M c * Real.sin θ : ℝ) : ℂ) * Complex.I ∧
    srjEllipseUpperTestPoint M c j ∈
      Complex.shiftedEllipseBoundary (srjEllipseCenter M) (srjEllipseSemiMajor M)
        (srjEllipseSemiMinor M c) ∧
    srjEllipseLowerTestPoint M c j ∈
      Complex.shiftedEllipseBoundary (srjEllipseCenter M) (srjEllipseSemiMajor M)
        (srjEllipseSemiMinor M c) := by
  intro θ
  have ha_pos : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_lt_srjLambdaStar hM]
  have hx_eq : srjRealTestPoint M j = srjEllipseCenter M + srjEllipseSemiMajor M * Real.cos θ := by
    rw [srjRealTestPoint, srjInverseAffine_def, srjChebyshevExtremaNode, srjEllipseCenter_eq,
      srjEllipseSemiMajor_eq]
    dsimp [θ]; field_simp [hden]; ring
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le) (Nat.cast_nonneg M)
  have hθpi : θ ≤ Real.pi := by
    dsimp [θ]; rw [div_le_iff₀ (Nat.cast_pos.mpr hM), mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) Real.pi_pos.le
  have hrad : Real.sqrt
      (1 - (srjRealTestPoint M j - srjEllipseCenter M) ^ 2 / srjEllipseSemiMajor M ^ 2) =
      Real.sin θ := by
    rw [hx_eq, add_sub_cancel_left, mul_pow, mul_div_cancel_left₀ _ (sq_pos_of_pos ha_pos).ne',
      ← Real.sin_sq θ, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθpi⟩)]
  have hup : srjEllipseUpperTestPoint M c j =
      ((srjEllipseCenter M + srjEllipseSemiMajor M * Real.cos θ : ℝ) : ℂ) +
        ((srjEllipseSemiMinor M c * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    dsimp [srjEllipseUpperTestPoint]; rw [hrad, hx_eq]
  have hlo : srjEllipseLowerTestPoint M c j =
      ((srjEllipseCenter M + srjEllipseSemiMajor M * Real.cos θ : ℝ) : ℂ) -
        ((srjEllipseSemiMinor M c * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    dsimp [srjEllipseLowerTestPoint]; rw [hrad, hx_eq]
  refine ⟨hup, hlo, ?_, ?_⟩
  · rw [Complex.mem_shiftedEllipseBoundary]
    refine ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ, ?_, ?_⟩
    · rw [hup]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    · rw [hup]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  · rw [Complex.mem_shiftedEllipseBoundary]
    refine ⟨Real.cos θ, -Real.sin θ, by rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ, ?_, ?_⟩
    · rw [hlo]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    · rw [hlo]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_sub]
      ring

/-- Finite set of all complex ellipse boundary test points from Equation `(28)` (`j = 0, …, M`). -/
noncomputable def srjEllipseTestPointSet (M : ℕ) (c : ℝ) : Finset ℂ := by
  classical
  exact (Finset.range (M + 1)).image (srjEllipseUpperTestPoint M c) ∪
    (Finset.range (M + 1)).image (srjEllipseLowerTestPoint M c)

/-- Section 3.2 (line 83, `fig:test_points`): for every $M \ge 1$ and $c > 0$,
`srjEllipseTestPointSet M c` has **exact cardinality $2M$**. -/
theorem card_srjEllipseTestPointSet_eq_two_mul {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    (srjEllipseTestPointSet M c).card = 2 * M := by
  classical
  have ha_pos : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have hb_pos : 0 < srjEllipseSemiMinor M c := mul_pos hc ha_pos
  let U := (Finset.range (M + 1)).image (srjEllipseUpperTestPoint M c)
  let L := (Finset.range (M + 1)).image (srjEllipseLowerTestPoint M c)
  have hre_inj : ∀ j₁ ≤ M, ∀ j₂ ≤ M,
      (srjEllipseUpperTestPoint M c j₁).re = (srjEllipseUpperTestPoint M c j₂).re → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hre
    have h1 := (srjEllipseTestPoint_trig_and_mem_boundary hM hj₁ c).1
    have h2 := (srjEllipseTestPoint_trig_and_mem_boundary hM hj₂ c).1
    rw [h1, h2] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    have hcos : Real.cos ((j₁ : ℝ) * Real.pi / (M : ℝ)) =
        Real.cos ((j₂ : ℝ) * Real.pi / (M : ℝ)) :=
      mul_left_cancel₀ ha_pos.ne' (by linarith)
    have hmem (j : ℕ) (hj : j ≤ M) : (j : ℝ) * Real.pi / (M : ℝ) ∈ Icc 0 Real.pi :=
      ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (Nat.cast_nonneg _), by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hM), mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) Real.pi_pos.le⟩
    have heq := Real.injOn_cos (hmem j₁ hj₁) (hmem j₂ hj₂) hcos
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := congr_arg (fun t : ℝ ↦ t * (M : ℝ) / Real.pi) heq
    field_simp [hM_ne, Real.pi_pos.ne'] at hmul
    exact Nat.cast_injective hmul
  have hlo_re_eq : ∀ j ≤ M,
      (srjEllipseLowerTestPoint M c j).re = (srjEllipseUpperTestPoint M c j).re := fun j hj ↦ by
    have h := srjEllipseTestPoint_trig_and_mem_boundary hM hj c
    rw [h.1, h.2.1]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have hU_card : U.card = M + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (M + 1)
    · intro j₁ hj₁ j₂ hj₂ heq
      exact hre_inj j₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
        j₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)) (congr_arg Complex.re heq)
  have hL_card : L.card = M + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (M + 1)
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      have hj₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
      exact hre_inj j₁ hj₁' j₂ hj₂'
        ((hlo_re_eq j₁ hj₁').symm.trans ((congr_arg Complex.re heq).trans (hlo_re_eq j₂ hj₂')))
  have hinter : U ∩ L = {srjEllipseUpperTestPoint M c 0, srjEllipseUpperTestPoint M c M} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, U, L, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨j₁, hj₁, rfl⟩, ⟨j₂, hj₂, hz⟩⟩
      have hj₁' : j₁ ≤ M := Nat.lt_succ_iff.mp hj₁
      have hj₂' : j₂ ≤ M := Nat.lt_succ_iff.mp hj₂
      have h1 := srjEllipseTestPoint_trig_and_mem_boundary hM hj₁' c
      obtain rfl : j₁ = j₂ := hre_inj j₁ hj₁' j₂ hj₂'
        ((congr_arg Complex.re hz.symm).trans (hlo_re_eq j₂ hj₂'))
      have him := congr_arg Complex.im hz
      rw [h1.1, h1.2.1] at him
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        zero_sub] at him
      have hsin0 : Real.sin ((j₁ : ℝ) * Real.pi / (M : ℝ)) = 0 :=
        mul_left_cancel₀ hb_pos.ne' (by linarith)
      by_cases hj0 : j₁ = 0
      · left; subst hj0; rfl
      · right
        by_cases hjM : j₁ = M
        · subst hjM; rfl
        · exfalso
          have hpos_ang : 0 < (j₁ : ℝ) * Real.pi / (M : ℝ) :=
            div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) Real.pi_pos)
              (Nat.cast_pos.mpr hM)
          have hlt_ang : (j₁ : ℝ) * Real.pi / (M : ℝ) < Real.pi := by
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hM), mul_comm Real.pi]
            exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (lt_of_le_of_ne hj₁' hjM)) Real.pi_pos
          exact (Real.sin_pos_of_pos_of_lt_pi hpos_ang hlt_ang).ne' hsin0
    · have h0_eq : srjEllipseLowerTestPoint M c 0 = srjEllipseUpperTestPoint M c 0 := by
        have h := srjEllipseTestPoint_trig_and_mem_boundary hM (Nat.zero_le M) c
        rw [h.1, h.2.1]
        simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, mul_zero, Complex.ofReal_zero,
          zero_mul, add_zero, sub_zero]
      have hM_eq : srjEllipseLowerTestPoint M c M = srjEllipseUpperTestPoint M c M := by
        have h := srjEllipseTestPoint_trig_and_mem_boundary hM le_rfl c
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h.1, h.2.1, mul_div_cancel_left₀ _ hM_ne, Real.sin_pi]
        simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
      rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, rfl⟩, ⟨0, by omega, h0_eq⟩⟩
      · exact ⟨⟨M, by omega, rfl⟩, ⟨M, by omega, hM_eq⟩⟩
  have h0_ne_M : srjEllipseUpperTestPoint M c 0 ≠ srjEllipseUpperTestPoint M c M := fun heq ↦
    (by omega : 0 ≠ M) (hre_inj 0 (Nat.zero_le M) M le_rfl (congr_arg Complex.re heq))
  have hinter_card : (U ∩ L).card = 2 := by rw [hinter, Finset.card_pair h0_ne_M]
  have hunion : srjEllipseTestPointSet M c = U ∪ L := by dsimp [srjEllipseTestPointSet, U, L]
  rw [hunion]
  have hcard := Finset.card_union_add_card_inter U L
  omega

end MinimaxAndTestPoints

/-! ### 3. Tables 3–4 and Figure 6 Ellipse Comparison ($M = 5$ and $M = 7$) -/

section Section3TablesAndComparison

/-- Table 3 (`tab:srj-schemes-M2`): $M = 2$ SRJ schemes across $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$.
-/
def srjTable3M2 (idx : Fin 5) : List ℝ :=
  match idx with
  | 0 => [1.70710678, 0.56903559]
  | 1 => [1.6985778, 0.56998629]
  | 2 => [1.67329915, 0.57289385]
  | 3 => [1.61475726, 0.58009431]
  | 4 => [1.50541883, 0.59563558]

@[simp] theorem srjTable3M2_zero : srjTable3M2 0 = [1.70710678, 0.56903559] := by rfl
@[simp] theorem srjTable3M2_one : srjTable3M2 1 = [1.6985778, 0.56998629] := by rfl
@[simp] theorem srjTable3M2_two : srjTable3M2 2 = [1.67329915, 0.57289385] := by rfl
@[simp] theorem srjTable3M2_three : srjTable3M2 3 = [1.61475726, 0.58009431] := by rfl
@[simp] theorem srjTable3M2_four : srjTable3M2 4 = [1.50541883, 0.59563558] := by rfl

/-- Table 4 (`tab:srj-schemes-M5`): $M = 5$ SRJ schemes across $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$.
-/
def srjTable4M5 (idx : Fin 5) : List ℝ :=
  match idx with
  | 0 => [9.23070078, 0.62486986, 0.51215172, 2.17132939, 0.97045898]
  | 1 => [2.15794366, 8.85298329, 0.62598725, 0.51336697, 0.9704587]
  | 2 => [0.97045888, 2.11836786, 7.87621951, 0.62939827, 0.51708554]
  | 3 => [2.02782132, 0.52636836, 0.97045899, 6.20847021, 0.63786058]
  | 4 => [0.54674459, 4.31270705, 0.65617569, 0.97045902, 1.86254896]

@[simp] theorem srjTable4M5_zero :
    srjTable4M5 0 = [9.23070078, 0.62486986, 0.51215172, 2.17132939, 0.97045898] := by rfl
@[simp] theorem srjTable4M5_one :
    srjTable4M5 1 = [2.15794366, 8.85298329, 0.62598725, 0.51336697, 0.9704587] := by rfl
@[simp] theorem srjTable4M5_two :
    srjTable4M5 2 = [0.97045888, 2.11836786, 7.87621951, 0.62939827, 0.51708554] := by rfl
@[simp] theorem srjTable4M5_three :
    srjTable4M5 3 = [2.02782132, 0.52636836, 0.97045899, 6.20847021, 0.63786058] := by rfl
@[simp] theorem srjTable4M5_four :
    srjTable4M5 4 = [0.54674459, 4.31270705, 0.65617569, 0.97045902, 1.86254896] := by rfl

private lemma mem_srjEllipse_nine_twentieths_I {M : ℕ} (hM : 5 ≤ M) :
    (((9 / 20 : ℝ) : ℂ) * Complex.I) ∈ srjEllipse M (1 / 2) := by
  have hM1 : 1 ≤ M := by omega
  have hls5 : srjLambdaStar 5 < 16 / 15 := by
    have h := srjSymTable1M5.1
    rw [abs_lt] at h; linarith
  have hls_lt : srjLambdaStar M < 16 / 15 := by
    rcases eq_or_lt_of_le hM with rfl | hgt
    · exact hls5
    · exact (srjLambdaStar_strictAntiOn (by decide : 1 ≤ 5) hM1 hgt).trans hls5
  have hls_gt : 1 < srjLambdaStar M := one_lt_srjLambdaStar hM1
  rw [mem_srjEllipse_iff_quad hM1 (by norm_num)]
  have hz_re : (((9 / 20 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  have hz_im : (((9 / 20 : ℝ) : ℂ) * Complex.I).im = 9 / 20 := by simp
  rw [hz_re, hz_im, srjEllipseCenter_eq, srjEllipseSemiMinor_def, srjEllipseSemiMajor_eq]
  have hden : 0 < 1 + srjLambdaStar M := by linarith
  have h1 : (0 - (1 - srjLambdaStar M) / (1 + srjLambdaStar M)) ^ 2 /
      (2 / (1 + srjLambdaStar M)) ^ 2 = ((srjLambdaStar M - 1) / 2) ^ 2 := by
    field_simp [hden.ne']; ring
  have h2 : (9 / 20 : ℝ) ^ 2 / (1 / 2 * (2 / (1 + srjLambdaStar M))) ^ 2 =
      (9 / 20 * (1 + srjLambdaStar M)) ^ 2 := by
    field_simp [hden.ne']
  rw [h1, h2]
  nlinarith

private def intPolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * intPolyEval cs x

private def intPolyAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: intPolyAdd as bs

private def intPolyNeg (cs : List ℤ) : List ℤ :=
  cs.map (-·)

private def intPolyScale (k : ℤ) (cs : List ℤ) : List ℤ :=
  cs.map (k * ·)

private def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, ds => intPolyAdd (intPolyScale c ds) (0 :: intPolyMul cs ds)

private def intL1 : List ℤ → ℤ
  | [] => 0
  | c :: cs => (if 0 ≤ c then c else -c) + intL1 cs

private def intSrjPoly (scale : ℤ) (ws : List ℤ) : List ℤ :=
  ws.foldr (fun w acc ↦ intPolyMul [scale - w, w] acc) [1]

private def intEllipseSqPoly (scale d xcN aN bN : ℤ) (ws : List ℤ) : List ℤ :=
  ws.foldr
    (fun w acc ↦
      let al := d * (scale - w) + xcN * w
      let be := aN * w
      let ga := bN * w
      intPolyMul [al * al + ga * ga, 2 * al * be, be * be - ga * ga] acc)
    [1]

private def intPolyGapCert (δ scaleSq : ℤ) (f p q : List ℤ) : Bool :=
  let s := intPolyScale scaleSq
    (intPolyAdd (intPolyMul p p) (intPolyMul [1, 0, -1] (intPolyMul q q)))
  match intPolyAdd f (intPolyNeg s) with
  | [] => false
  | r0 :: rt => decide (intL1 rt + δ ≤ r0)

private lemma intPolyEval_add (as bs : List ℤ) (x : ℝ) :
    intPolyEval (intPolyAdd as bs) x = intPolyEval as x + intPolyEval bs x := by
  induction as generalizing bs with
  | nil => simp [intPolyAdd, intPolyEval]
  | cons a as ih =>
    cases bs with
    | nil => simp [intPolyAdd, intPolyEval]
    | cons b bs =>
      dsimp only [intPolyAdd, intPolyEval]
      push_cast; rw [ih bs]; ring

private lemma intPolyEval_neg (cs : List ℤ) (x : ℝ) :
    intPolyEval (intPolyNeg cs) x = -intPolyEval cs x := by
  induction cs with
  | nil => simp [intPolyNeg, intPolyEval]
  | cons c cs ih =>
    rw [show intPolyNeg (c :: cs) = (-c) :: intPolyNeg cs from rfl]
    dsimp only [intPolyEval]; push_cast; rw [ih]; ring

private lemma intPolyEval_scale (k : ℤ) (ds : List ℤ) (x : ℝ) :
    intPolyEval (intPolyScale k ds) x = (k : ℝ) * intPolyEval ds x := by
  induction ds with
  | nil => simp [intPolyScale, intPolyEval]
  | cons d ds ih =>
    rw [show intPolyScale k (d :: ds) = (k * d) :: intPolyScale k ds from rfl]
    dsimp only [intPolyEval]; push_cast; rw [ih]; ring

private lemma intPolyEval_mul (as bs : List ℤ) (x : ℝ) :
    intPolyEval (intPolyMul as bs) x = intPolyEval as x * intPolyEval bs x := by
  induction as with
  | nil => simp [intPolyMul, intPolyEval]
  | cons a as ih =>
    dsimp only [intPolyMul]
    rw [intPolyEval_add, intPolyEval_scale]
    dsimp only [intPolyEval]
    rw [ih]; push_cast; ring

private lemma abs_intPolyEval_le_l1 (rt : List ℤ) {u : ℝ} (hu : |u| ≤ 1) :
    |intPolyEval rt u| ≤ (intL1 rt : ℝ) := by
  induction rt with
  | nil => simp [intPolyEval, intL1]
  | cons c cs ih =>
    dsimp only [intPolyEval, intL1]; push_cast
    have hc_abs : (if 0 ≤ c then (c : ℝ) else -(c : ℝ)) = |(c : ℝ)| := by
      by_cases hc : 0 ≤ c
      · simp only [hc, ↓reduceIte]; exact (abs_of_nonneg (by exact_mod_cast hc)).symm
      · simp only [hc, ↓reduceIte]; exact (abs_of_neg (by exact_mod_cast not_le.mp hc)).symm
    rw [hc_abs]
    have h1 := (abs_add_le (c : ℝ) (u * intPolyEval cs u)).trans (by rw [abs_mul])
    linarith [mul_le_mul hu ih (abs_nonneg _) zero_le_one]

private lemma le_intPolyEval_of_gapCert {δ scaleSq : ℤ} (hs_pos : 0 ≤ scaleSq) (f p q : List ℤ)
    (hcert : intPolyGapCert δ scaleSq f p q = true) {u : ℝ} (hu : |u| ≤ 1) :
    (δ : ℝ) ≤ intPolyEval f u := by
  let s := intPolyScale scaleSq
    (intPolyAdd (intPolyMul p p) (intPolyMul [1, 0, -1] (intPolyMul q q)))
  have hs_nn : 0 ≤ intPolyEval s u := by
    have h1m : intPolyEval [1, 0, -1] u = 1 - u ^ 2 := by
      dsimp only [intPolyEval]; push_cast; ring
    have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.mp hu]
    have hsq_nn : (0 : ℝ) ≤ (scaleSq : ℝ) := by exact_mod_cast hs_pos
    dsimp [s]
    rw [intPolyEval_scale, intPolyEval_add, intPolyEval_mul, intPolyEval_mul, intPolyEval_mul,
      h1m]
    exact mul_nonneg hsq_nn
      (by nlinarith [sq_nonneg (intPolyEval p u), sq_nonneg (intPolyEval q u)])
  dsimp [intPolyGapCert] at hcert
  revert hcert
  cases hr : intPolyAdd f (intPolyNeg s) with
  | nil => simp
  | cons r0 rt =>
    intro hcert
    have hle_z : intL1 rt + δ ≤ r0 := of_decide_eq_true hcert
    have hle_r : (intL1 rt : ℝ) + (δ : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hle_z
    have hfeq : intPolyEval f u - intPolyEval s u = (r0 : ℝ) + u * intPolyEval rt u := by
      have h := congr_arg (fun l ↦ intPolyEval l u) hr
      rw [intPolyEval_add, intPolyEval_neg] at h
      dsimp only [intPolyEval] at h
      linarith
    have hub : |u * intPolyEval rt u| ≤ (intL1 rt : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hu (abs_intPolyEval_le_l1 rt hu) (abs_nonneg _) zero_le_one).trans
        (by simp)
    linarith [(abs_le.mp hub).1]

private def intDivOneSubXGo (cur : ℤ) : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | c :: cs => (cur + c) :: intDivOneSubXGo (cur + c) cs

private lemma intPolyEval_intSrjPoly {scale : ℤ} (hsc : (scale : ℝ) ≠ 0) (ws : List ℤ) (x : ℝ) :
    intPolyEval (intSrjPoly scale ws) x =
      (scale : ℝ) ^ ws.length *
        (srjAmplificationPoly (ws.map fun w : ℤ ↦ (w : ℝ) / (scale : ℝ))).eval x := by
  induction ws with
  | nil => simp [intSrjPoly, intPolyEval]
  | cons w ws ih =>
    rw [show intSrjPoly scale (w :: ws) = intPolyMul [scale - w, w] (intSrjPoly scale ws) from rfl,
      intPolyEval_mul, ih]
    simp only [List.length_cons, pow_succ', List.map_cons, srjAmplificationPoly_cons, eval_mul,
      eval_add, eval_C, eval_X]
    have hlin : intPolyEval [scale - w, w] x =
        (scale : ℝ) * ((1 - (w : ℝ) / (scale : ℝ)) + (w : ℝ) / (scale : ℝ) * x) := by
      dsimp only [intPolyEval]; push_cast; field_simp [hsc]; ring
    rw [hlin]; ring

private lemma intPolyEval_intEllipseSqPoly {scale d : ℤ} (hsc : (scale : ℝ) ≠ 0)
    (hd : (d : ℝ) ≠ 0) (xcN aN bN : ℤ) (ws : List ℤ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    let z : ℂ := (((xcN : ℝ) / (d : ℝ) + (aN : ℝ) / (d : ℝ) * u : ℝ) : ℂ) +
      (((bN : ℝ) / (d : ℝ) * v : ℝ) : ℂ) * Complex.I
    intPolyEval (intEllipseSqPoly scale d xcN aN bN ws) u =
      ((d : ℝ) * (scale : ℝ)) ^ (2 * ws.length) *
        ‖(srjAmplificationPoly
          ((ws.map fun w : ℤ ↦ (w : ℝ) / (scale : ℝ)).map Complex.ofReal)).eval z‖ ^ 2 := by
  intro z
  induction ws with
  | nil => simp [intEllipseSqPoly, intPolyEval]
  | cons w ws ih =>
    let al : ℤ := d * (scale - w) + xcN * w
    let be : ℤ := aN * w
    let ga : ℤ := bN * w
    rw [show intEllipseSqPoly scale d xcN aN bN (w :: ws) =
        intPolyMul [al * al + ga * ga, 2 * al * be, be * be - ga * ga]
          (intEllipseSqPoly scale d xcN aN bN ws) from rfl,
      intPolyEval_mul, ih]
    simp only [List.length_cons, mul_add, mul_one, pow_add, List.map_cons,
      srjAmplificationPoly_cons, eval_mul, eval_add, eval_C, eval_X, norm_mul, mul_pow]
    have hquad : intPolyEval [al * al + ga * ga, 2 * al * be, be * be - ga * ga] u =
        ((d : ℝ) * (scale : ℝ)) ^ 2 *
          ‖(1 - (((w : ℝ) / (scale : ℝ) : ℝ) : ℂ)) +
            (((w : ℝ) / (scale : ℝ) : ℝ) : ℂ) * z‖ ^ 2 := by
      have hre_f : (1 - (w : ℝ) / (scale : ℝ)) +
          (w : ℝ) / (scale : ℝ) * ((xcN : ℝ) / (d : ℝ) + (aN : ℝ) / (d : ℝ) * u) =
          ((al : ℝ) + (be : ℝ) * u) / ((d : ℝ) * (scale : ℝ)) := by
        dsimp only [al, be]; push_cast; field_simp [hsc, hd]; ring
      have him_f : (w : ℝ) / (scale : ℝ) * ((bN : ℝ) / (d : ℝ) * v) =
          ((ga : ℝ) * v) / ((d : ℝ) * (scale : ℝ)) := by
        dsimp only [ga]; push_cast; field_simp [hsc, hd]
      have hfac : (1 - (((w : ℝ) / (scale : ℝ) : ℝ) : ℂ)) +
          (((w : ℝ) / (scale : ℝ) : ℝ) : ℂ) * z =
          ((((al : ℝ) + (be : ℝ) * u) / ((d : ℝ) * (scale : ℝ)) : ℝ) : ℂ) +
            ((((ga : ℝ) * v) / ((d : ℝ) * (scale : ℝ)) : ℝ) : ℂ) * Complex.I := by
        rw [← hre_f, ← him_f]; dsimp only [z]; push_cast; ring
      rw [← Complex.normSq_eq_norm_sq, hfac, Complex.normSq_add_mul_I]
      have hv2 : v ^ 2 = 1 - u ^ 2 := by linarith
      dsimp only [intPolyEval]; push_cast
      field_simp [mul_ne_zero hd hsc]
      rw [hv2]; ring
    rw [hquad]; ring

/-- Every tabulated $M = 5$ SRJ schedule in Table 4 (`srjTable4M5 idx`, $c \in \{0, 1/10, 1/5,
1/3, 1/2\}$) satisfies $|G_5(x; \omega)| < 1$ across the entire half-open real interval
$[-1, 1)$. -/
theorem abs_eval_srjTable4M5_lt_one (idx : Fin 5) {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    |(srjAmplificationPoly (srjTable4M5 idx)).eval x| < 1 := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hxu : |x| ≤ 1 := abs_le.mpr ⟨hx_lo, hx_hi.le⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx_hi
  have hsc : ((10 ^ 8 : ℤ) : ℝ) ≠ 0 := by norm_num
  have hrow : ∀ (ws pB qB pA qA : List ℤ),
      let P := intSrjPoly (10 ^ 8) ws
      let D := intPolyAdd [10 ^ 40] (intPolyNeg P)
      let A := intDivOneSubXGo 0 D
      ws.length = 5 →
      srjTable4M5 idx = (ws.map fun w : ℤ ↦ (w : ℝ) / ((10 ^ 8 : ℤ) : ℝ)) →
      intPolyGapCert (10 ^ 39) (10 ^ 36) (intPolyAdd [10 ^ 40] P) pB qB = true →
      intPolyMul [1, -1] A = D →
      intPolyGapCert (10 ^ 39) (10 ^ 36) A pA qA = true →
      |(srjAmplificationPoly (srjTable4M5 idx)).eval x| < 1 := by
    intro ws pB qB pA qA P D A hlen hws hcertB hdivA hcertA
    rw [hws]
    set g := (srjAmplificationPoly (ws.map fun w : ℤ ↦ (w : ℝ) / ((10 ^ 8 : ℤ) : ℝ))).eval x
    have h10 : ((10 ^ 8 : ℤ) : ℝ) ^ 5 = (10 : ℝ) ^ 40 := by norm_num
    have hP : intPolyEval P x = (10 : ℝ) ^ 40 * g := by
      dsimp only [P]; rw [intPolyEval_intSrjPoly hsc ws x, hlen, h10]
    have hB := le_intPolyEval_of_gapCert (by norm_num) _ pB qB hcertB hxu
    have hB0 : intPolyEval [10 ^ 40] x = (10 : ℝ) ^ 40 := by
      dsimp only [intPolyEval]; push_cast; ring
    rw [intPolyEval_add, hB0, hP] at hB
    push_cast at hB
    have hA := le_intPolyEval_of_gapCert (by norm_num) A pA qA hcertA hxu
    push_cast at hA
    have hmulA := congr_arg (fun l ↦ intPolyEval l x) hdivA
    dsimp only [D] at hmulA
    rw [intPolyEval_mul, intPolyEval_add, intPolyEval_neg, hB0, hP] at hmulA
    have h1mx : intPolyEval [1, -1] x = 1 - x := by dsimp only [intPolyEval]; push_cast; ring
    rw [h1mx] at hmulA
    have hpos_prod : 0 < (1 - x) * intPolyEval A x := mul_pos h1x (by linarith)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  fin_cases idx <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hrow ⊢
  · exact hrow [923070078, 62486986, 51215172, 217132939, 97045898]
      [72, 123, -34, -515, 47, 432] [27, -11, -299, 47, 432]
      [67, -52, -156, 202, 302] [49, -5, 202, 302] rfl
      (by rw [srjTable4M5_zero]; norm_num) (by decide) (by decide) (by decide)
  · exact hrow [215794366, 885298329, 62598725, 51336697, 97045870]
      [73, 113, -30, -479, 41, 406] [26, -9, -276, 41, 406]
      [66, -48, -146, 195, 291] [50, 0, 195, 291] rfl
      (by rw [srjTable4M5_one]; norm_num) (by decide) (by decide) (by decide)
  · exact hrow [97045888, 211836786, 787621951, 62939827, 51708554]
      [75, 90, -21, -394, 29, 346] [22, -6, -221, 29, 346]
      [64, -37, -120, 177, 260] [51, 10, 177, 260] rfl
      (by rw [srjTable4M5_two]; norm_num) (by decide) (by decide) (by decide)
  · exact hrow [202782132, 52636836, 97045899, 620847021, 63786058]
      [79, 56, -11, -270, 15, 258] [18, -3, -141, 15, 258]
      [59, -18, -76, 144, 207] [54, 28, 144, 207] rfl
      (by rw [srjTable4M5_three]; norm_num) (by decide) (by decide) (by decide)
  · exact hrow [54674459, 431270705, 65617569, 97045902, 186254896]
      [83, 26, -4, -148, 4, 169] [16, -2, -64, 4, 169]
      [54, 4, -27, 105, 146] [56, 46, 105, 146] rfl
      (by rw [srjTable4M5_four]; norm_num) (by decide) (by decide) (by decide)

/-- Tabulated $M = 7, c = 1/2$ optimized SRJ parameter schedule from Appendix C
(`appendix3-srjSchemes.tex`, line 229, `\label{tab:srj-schemes-c1_2}`). -/
def srjOptimizedM7Half : List ℝ :=
  [0.54149044, 0.59447669, 5.41652909, 1.54840168, 0.9845544, 0.72173662, 2.86349551]

@[simp] theorem srjOptimizedM7Half_def :
    srjOptimizedM7Half =
      [0.54149044, 0.59447669, 5.41652909, 1.54840168, 0.9845544, 0.72173662, 2.86349551] := by
  rfl

private lemma norm_eval_lt_one_on_shiftedClosedEllipse {x₀ a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r < 1) (P : Polynomial ℂ)
    (hbnd : ∀ w ∈ Complex.shiftedEllipseBoundary x₀ a b, ‖P.eval w‖ ≤ r)
    {z : ℂ} (hz : z ∈ Complex.shiftedClosedEllipse x₀ a b) :
    ‖P.eval z‖ < 1 := by
  have hfront : ∀ w ∈ frontier (Complex.shiftedOpenEllipse x₀ a b), ‖P.eval w‖ ≤ r :=
    fun w hw ↦ hbnd w (Complex.frontier_shiftedOpenEllipse_subset ha hb hw)
  have hz_cl : z ∈ closure (Complex.shiftedOpenEllipse x₀ a b) := by
    rwa [Complex.closure_shiftedOpenEllipse ha hb]
  have hbdd : Bornology.IsBounded (Complex.shiftedOpenEllipse x₀ a b) :=
    (Complex.isCompact_shiftedClosedEllipse ha hb).isBounded.subset
      (Complex.shiftedOpenEllipse_subset_shiftedClosedEllipse x₀ a b)
  exact (Complex.norm_le_of_forall_mem_frontier_norm_le hbdd P.differentiable.diffContOnCl
    hfront hz_cl).trans_lt hr

private lemma srjEllipse_half_subset_of_lambdaMax_le {M : ℕ} (hM : 1 ≤ M) {lamHi : ℝ}
    (hlam : srjLambdaMax M ≤ lamHi) :
    srjEllipse M (1 / 2) ⊆
      Complex.shiftedClosedEllipse ((lamHi - 1) / 2) ((lamHi + 1) / 2)
        ((1 / 2) * ((lamHi + 1) / 2)) := by
  intro z hz
  rw [srjEllipse_def, Complex.mem_shiftedClosedEllipse] at hz
  rcases hz with ⟨u₁, v₁, huv₁, hre₁, him₁⟩
  have haM : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have haHi_ge : srjEllipseSemiMajor M ≤ (lamHi + 1) / 2 := by
    rw [srjEllipseSemiMajor_def]; linarith
  have haHi : 0 < (lamHi + 1) / 2 := lt_of_lt_of_le haM haHi_ge
  let t : ℝ := srjEllipseSemiMajor M / ((lamHi + 1) / 2)
  have ht0 : 0 ≤ t := div_nonneg haM.le haHi.le
  have ht1 : t ≤ 1 := (div_le_one haHi).mpr haHi_ge
  have hu₁_ge : -1 ≤ u₁ := by nlinarith [sq_nonneg v₁, sq_nonneg (u₁ + 1)]
  rw [Complex.mem_shiftedClosedEllipse]
  refine ⟨t * u₁ - (1 - t), t * v₁, ?_, ?_, ?_⟩
  · have hid : 1 - ((t * u₁ - (1 - t)) ^ 2 + (t * v₁) ^ 2) =
        t ^ 2 * (1 - u₁ ^ 2 - v₁ ^ 2) + 2 * t * (1 - t) * (1 + u₁) := by ring
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - u₁ ^ 2 - v₁ ^ 2 by linarith),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * t) (by linarith : 0 ≤ 1 - t))
        (by linarith : 0 ≤ 1 + u₁)]
  · have hmul : ((lamHi + 1) / 2) * t = srjEllipseSemiMajor M := mul_div_cancel₀ _ haHi.ne'
    rw [hre₁, srjEllipseCenter_def, srjEllipseSemiMajor_def] at *
    nlinarith
  · have hmul : ((lamHi + 1) / 2) * t = srjEllipseSemiMajor M := mul_div_cancel₀ _ haHi.ne'
    rw [him₁, srjEllipseSemiMinor_def]
    linear_combination (1 / 2 : ℝ) * v₁ * hmul.symm

private lemma srjLambdaMax_seven_le : srjLambdaMax 7 ≤ 1938 / 2000 := by
  have hT7 (x : ℝ) :
      (Chebyshev.T ℝ ((7 : ℕ) : ℤ)).eval x = 64 * x ^ 7 - 112 * x ^ 5 + 56 * x ^ 3 - 7 * x := by
    have h3 : Chebyshev.T ℝ 3 = 2 * X * Chebyshev.T ℝ 2 - Chebyshev.T ℝ 1 :=
      Chebyshev.T_add_two ℝ 1
    have h4 : Chebyshev.T ℝ 4 = 2 * X * Chebyshev.T ℝ 3 - Chebyshev.T ℝ 2 :=
      Chebyshev.T_add_two ℝ 2
    have h5 : Chebyshev.T ℝ 5 = 2 * X * Chebyshev.T ℝ 4 - Chebyshev.T ℝ 3 :=
      Chebyshev.T_add_two ℝ 3
    have h6 : Chebyshev.T ℝ 6 = 2 * X * Chebyshev.T ℝ 5 - Chebyshev.T ℝ 4 :=
      Chebyshev.T_add_two ℝ 4
    have h7 : Chebyshev.T ℝ 7 = 2 * X * Chebyshev.T ℝ 6 - Chebyshev.T ℝ 5 :=
      Chebyshev.T_add_two ℝ 5
    change (Chebyshev.T ℝ 7).eval x = _
    rw [h7, h6, h5, h4, h3, Chebyshev.T_two, Chebyshev.T_one]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]; ring
  have hls_gt : (2031 / 1969 : ℝ) < srjLambdaStar 7 := by
    by_contra! hle
    have hls1 : 1 ≤ srjLambdaStar 7 := one_le_srjLambdaStar 7
    let α := Real.arcosh (srjLambdaStar 7)
    let β := Real.arcosh (2031 / 1969)
    have hα0 : 0 ≤ α := Real.arcosh_nonneg hls1
    have hβ0 : 0 ≤ β := Real.arcosh_nonneg (by norm_num)
    have hαβ : α ≤ β := by
      by_contra! hgt
      have hlt_cosh := Real.cosh_strictMonoOn hβ0 hα0 hgt
      rw [Real.cosh_arcosh (by norm_num), Real.cosh_arcosh hls1] at hlt_cosh
      linarith
    have hcosh : Real.cosh (((7 : ℕ) : ℤ) * α) ≤ Real.cosh (((7 : ℕ) : ℤ) * β) := by
      rcases eq_or_lt_of_le hαβ with heq | hlt
      · rw [heq]
      · exact (Real.cosh_strictMonoOn
          (mem_Ici.mpr (mul_nonneg (by norm_num) hα0))
          (mem_Ici.mpr (mul_nonneg (by norm_num) hβ0))
          (mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < ((7 : ℕ) : ℤ)))).le
    have h1 : (Chebyshev.T ℝ ((7 : ℕ) : ℤ)).eval (srjLambdaStar 7) =
        Real.cosh (((7 : ℕ) : ℤ) * α) := by
      rw [← Real.cosh_arcosh hls1, Chebyshev.T_real_cosh]
    have h2 : (Chebyshev.T ℝ ((7 : ℕ) : ℤ)).eval (2031 / 1969 : ℝ) =
        Real.cosh (((7 : ℕ) : ℤ) * β) := by
      rw [← Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2031 / 1969), Chebyshev.T_real_cosh]
    rw [← h1, ← h2, eval_T_srjLambdaStar (by decide), hT7] at hcosh
    norm_num at hcosh
  have hden : 0 < 1 + srjLambdaStar 7 := by linarith [one_le_srjLambdaStar 7]
  rw [srjLambdaMax_def, div_le_iff₀ hden]
  linarith

/-- The tabulated $M = 5, c = 1/2$ optimized SRJ schedule `srjTable4M5 4` satisfies
$\|G_5(z; \omega)\| < 1$ at every complex point $z \in \mathcal{E}(5, 1/2)$. -/
theorem norm_eval_srjTable4M5_four_lt_one {z : ℂ} (hz : z ∈ srjEllipse 5 (1 / 2)) :
    ‖(srjAmplificationPoly ((srjTable4M5 4).map Complex.ofReal)).eval z‖ < 1 := by
  have hlam5 : srjLambdaMax 5 ≤ 188 / 200 := by linarith [(abs_lt.mp srjSymTable1M5.2.2).2]
  have hz_hi := srjEllipse_half_subset_of_lambdaMax_le (by decide) hlam5 hz
  rw [show ((188 / 200 : ℝ) - 1) / 2 = (-6 : ℝ) / 200 by norm_num,
    show ((188 / 200 : ℝ) + 1) / 2 = (194 : ℝ) / 200 by norm_num,
    show (1 / 2 : ℝ) * (194 / 200) = (97 : ℝ) / 200 by norm_num] at hz_hi
  let ws5 : List ℤ := [54674459, 431270705, 65617569, 97045902, 186254896]
  have hws5 : srjTable4M5 4 = (ws5.map fun w : ℤ ↦ (w : ℝ) / ((10 ^ 8 : ℤ) : ℝ)) := by
    rw [srjTable4M5_four]; dsimp [ws5]; norm_num
  rw [hws5]
  refine norm_eval_lt_one_on_shiftedClosedEllipse (by norm_num) (by norm_num)
    (r := Real.sqrt (19 / 20))
    (by rw [Real.sqrt_lt' zero_lt_one]; norm_num) _ (fun w hw ↦ ?_) hz_hi
  rw [Complex.mem_shiftedEllipseBoundary] at hw
  rcases hw with ⟨u, v, huv, hre, him⟩
  have hw_eq : w = (((((-6 : ℤ) : ℝ) / ((200 : ℤ) : ℝ) +
      ((194 : ℤ) : ℝ) / ((200 : ℤ) : ℝ) * u : ℝ)) : ℂ) +
      (((((97 : ℤ) : ℝ) / ((200 : ℤ) : ℝ) * v : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre, him]
  have hu : |u| ≤ 1 := by nlinarith [sq_nonneg v, sq_abs u]
  let S10 : ℤ := (200 * 10 ^ 8) ^ 10
  have hcert : intPolyGapCert (S10 / 20) (S10 / 10000)
      (intPolyAdd [S10] (intPolyNeg (intEllipseSqPoly (10 ^ 8) 200 (-6) 194 97 ws5)))
      [46, 0, -15, 0, 117, -2, -328, 2, 375, -1, -150]
      [0, -3, 0, 47, -1, -197, 2, 300, -1, -150] = true := by decide
  have hgap := le_intPolyEval_of_gapCert (by norm_num) _ _ _ hcert hu
  rw [intPolyEval_add, intPolyEval_neg,
    intPolyEval_intEllipseSqPoly (by norm_num) (by norm_num) (-6) 194 97 ws5 huv, ← hw_eq] at hgap
  have hS10 : intPolyEval [S10] u = (200 * 10 ^ 8 : ℝ) ^ 10 := by
    dsimp only [intPolyEval, S10]; push_cast; ring
  have hlen : 2 * ws5.length = 10 := rfl
  have hdel : ((S10 / 20 : ℤ) : ℝ) = (1 / 20 : ℝ) * (200 * 10 ^ 8 : ℝ) ^ 10 := by
    dsimp only [S10]; norm_num
  have hcast : (((200 : ℤ) : ℝ) * ((10 ^ 8 : ℤ) : ℝ)) = 200 * 10 ^ 8 := by norm_num
  rw [hS10, hlen, hdel, hcast] at hgap
  have hposS : (0 : ℝ) < (200 * 10 ^ 8 : ℝ) ^ 10 := by positivity
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- The tabulated $M = 7, c = 1/2$ optimized SRJ schedule `srjOptimizedM7Half` satisfies
$\|G_7(z; \omega)\| < 1$ at every complex point $z \in \mathcal{E}(7, 1/2)$. -/
theorem norm_eval_srjOptimizedM7Half_lt_one {z : ℂ} (hz : z ∈ srjEllipse 7 (1 / 2)) :
    ‖(srjAmplificationPoly (srjOptimizedM7Half.map Complex.ofReal)).eval z‖ < 1 := by
  have hz_hi := srjEllipse_half_subset_of_lambdaMax_le (by decide) srjLambdaMax_seven_le hz
  rw [show ((1938 / 2000 : ℝ) - 1) / 2 = (-62 : ℝ) / 4000 by norm_num,
    show ((1938 / 2000 : ℝ) + 1) / 2 = (3938 : ℝ) / 4000 by norm_num,
    show (1 / 2 : ℝ) * (3938 / 4000) = (1969 : ℝ) / 4000 by norm_num] at hz_hi
  let ws7 : List ℤ := [54149044, 59447669, 541652909, 154840168, 98455440, 72173662, 286349551]
  have hws7 : srjOptimizedM7Half = (ws7.map fun w : ℤ ↦ (w : ℝ) / ((10 ^ 8 : ℤ) : ℝ)) := by
    rw [srjOptimizedM7Half_def]; dsimp [ws7]; norm_num
  rw [hws7]
  refine norm_eval_lt_one_on_shiftedClosedEllipse (by norm_num) (by norm_num)
    (r := Real.sqrt (19 / 20))
    (by rw [Real.sqrt_lt' zero_lt_one]; norm_num) _ (fun w hw ↦ ?_) hz_hi
  rw [Complex.mem_shiftedEllipseBoundary] at hw
  rcases hw with ⟨u, v, huv, hre, him⟩
  have hw_eq : w = (((((-62 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) +
      ((3938 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) * u : ℝ)) : ℂ) +
      (((((1969 : ℤ) : ℝ) / ((4000 : ℤ) : ℝ) * v : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre, him]
  have hu : |u| ≤ 1 := by nlinarith [sq_nonneg v, sq_abs u]
  let S14 : ℤ := (4000 * 10 ^ 8) ^ 14
  have hcert : intPolyGapCert (S14 / 20) (S14 / 10 ^ 6)
      (intPolyAdd [S14] (intPolyNeg (intEllipseSqPoly (10 ^ 8) 4000 (-62) 3938 1969 ws7)))
      [565, -1, -35, 0, 548, -6, -3290, 23, 9402, -43, -13797, 38, 10039, -14, -2870]
      [-1, -6, -1, 156, -3, -1410, 11, 5371, -29, -9854, 31, 8604, -14, -2870] = true := by decide
  have hgap := le_intPolyEval_of_gapCert (by norm_num) _ _ _ hcert hu
  rw [intPolyEval_add, intPolyEval_neg,
    intPolyEval_intEllipseSqPoly (by norm_num) (by norm_num) (-62) 3938 1969 ws7 huv,
    ← hw_eq] at hgap
  have hS14 : intPolyEval [S14] u = (4000 * 10 ^ 8 : ℝ) ^ 14 := by
    dsimp only [intPolyEval, S14]; push_cast; ring
  have hlen : 2 * ws7.length = 14 := rfl
  have hdel : ((S14 / 20 : ℤ) : ℝ) = (1 / 20 : ℝ) * (4000 * 10 ^ 8 : ℝ) ^ 14 := by
    dsimp only [S14]; norm_num
  have hcast : (((4000 : ℤ) : ℝ) * ((10 ^ 8 : ℤ) : ℝ)) = 4000 * 10 ^ 8 := by norm_num
  rw [hS14, hlen, hdel, hcast] at hgap
  have hposS : (0 : ℝ) < (4000 * 10 ^ 8 : ℝ) ^ 14 := by positivity
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Figure 6 (`fig:amplification_comparison_ellipse`, $M = 5$): inside $\mathcal{E}(5, 1/2)$,
the original symmetric $M = 5, c = 0$ scheme (`srjTable4M5 0`) exceeds $1$ in magnitude, whereas
both the tabulated optimized $M = 5, c = 1/2$ scheme (`srjTable4M5 4`) and Manteuffel's closed-form
`srjChebyshevPoly 5 (1 / 2)` are strictly bounded by $1$ throughout $\mathcal{E}(5, 1/2)$. -/
theorem srjSymM5_exceeds_one_on_halfEllipse :
    (∃ z ∈ srjEllipse 5 (1 / 2),
        1 < ‖(srjAmplificationPoly ((srjTable4M5 0).map Complex.ofReal)).eval z‖) ∧
      (∀ z ∈ srjEllipse 5 (1 / 2),
        ‖(srjAmplificationPoly ((srjTable4M5 4).map Complex.ofReal)).eval z‖ < 1) ∧
      ∀ z ∈ srjEllipse 5 (1 / 2),
        ‖((srjChebyshevPoly 5 (1 / 2)).map Complex.ofRealHom).eval z‖ < 1 := by
  refine ⟨⟨((9 / 20 : ℝ) : ℂ) * Complex.I, mem_srjEllipse_nine_twentieths_I le_rfl, ?_⟩,
    fun z hz ↦ norm_eval_srjTable4M5_four_lt_one hz,
    fun z hz ↦ norm_eval_srjChebyshevPoly_lt_one (by decide) (by norm_num) (by norm_num) hz⟩
  let z₀ : ℂ := ((9 / 20 : ℝ) : ℂ) * Complex.I
  have hns (w : ℝ) : Complex.normSq ((1 - (w : ℂ)) + (w : ℂ) * z₀) =
      (1 - w) ^ 2 + (w * (9 / 20)) ^ 2 := by
    rw [show (1 - (w : ℂ)) + (w : ℂ) * z₀ =
      ((1 - w : ℝ) : ℂ) + ((w * (9 / 20) : ℝ) : ℂ) * Complex.I by dsimp [z₀]; push_cast; ring,
      Complex.normSq_add_mul_I]
  have hsq : 1 < ‖(srjAmplificationPoly ((srjTable4M5 0).map Complex.ofReal)).eval z₀‖ ^ 2 := by
    rw [srjTable4M5_zero]
    simp only [List.map_cons, List.map_nil, srjAmplificationPoly_eval, List.prod_cons,
      List.prod_nil, mul_one, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
    rw [hns, hns, hns, hns, hns]; norm_num
  nlinarith [norm_nonneg ((srjAmplificationPoly ((srjTable4M5 0).map Complex.ofReal)).eval z₀)]

/-- Figure 6 (`fig:amplification_comparison_ellipse`, $M = 7$): inside $\mathcal{E}(7, 1/2)$,
the original symmetric $M = 7, c = 0$ scheme (`srjSymTable2Schemes 7`) exceeds $1$ in magnitude,
whereas both the tabulated optimized $M = 7, c = 1/2$ scheme (`srjOptimizedM7Half`) and
Manteuffel's closed-form `srjChebyshevPoly 7 (1 / 2)` are strictly bounded by $1$ throughout
$\mathcal{E}(7, 1/2)$. -/
theorem srjSymM7_exceeds_one_on_halfEllipse :
    (∃ z ∈ srjEllipse 7 (1 / 2),
        1 < ‖(srjAmplificationPoly ((srjSymTable2Schemes 7).map Complex.ofReal)).eval z‖) ∧
      (∀ z ∈ srjEllipse 7 (1 / 2),
        ‖(srjAmplificationPoly (srjOptimizedM7Half.map Complex.ofReal)).eval z‖ < 1) ∧
      ∀ z ∈ srjEllipse 7 (1 / 2),
        ‖((srjChebyshevPoly 7 (1 / 2)).map Complex.ofRealHom).eval z‖ < 1 := by
  refine ⟨⟨((9 / 20 : ℝ) : ℂ) * Complex.I, mem_srjEllipse_nine_twentieths_I (by decide), ?_⟩,
    fun z hz ↦ norm_eval_srjOptimizedM7Half_lt_one hz,
    fun z hz ↦ norm_eval_srjChebyshevPoly_lt_one (by decide) (by norm_num) (by norm_num) hz⟩
  let z₀ : ℂ := ((9 / 20 : ℝ) : ℂ) * Complex.I
  have hns (w : ℝ) : Complex.normSq ((1 - (w : ℂ)) + (w : ℂ) * z₀) =
      (1 - w) ^ 2 + (w * (9 / 20)) ^ 2 := by
    rw [show (1 - (w : ℂ)) + (w : ℂ) * z₀ =
      ((1 - w : ℝ) : ℂ) + ((w * (9 / 20) : ℝ) : ℂ) * Complex.I by dsimp [z₀]; push_cast; ring,
      Complex.normSq_add_mul_I]
  have hsq : 1 <
      ‖(srjAmplificationPoly ((srjSymTable2Schemes 7).map Complex.ofReal)).eval z₀‖ ^ 2 := by
    rw [srjSymTable2Schemes_seven]
    simp only [List.map_cons, List.map_nil, srjAmplificationPoly_eval, List.prod_cons,
      List.prod_nil, mul_one, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
    rw [hns, hns, hns, hns, hns, hns, hns]; norm_num
  nlinarith
    [norm_nonneg ((srjAmplificationPoly ((srjSymTable2Schemes 7).map Complex.ofReal)).eval z₀)]

end Section3TablesAndComparison

end Papers.arxiv_2112_06854

end

