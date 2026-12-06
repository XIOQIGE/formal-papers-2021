module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Heidari, Maryam Mohammadi, Stefano
   De Marchi, "A shape preserving quasi-interpolation operator based on a new transcendental
   RBF", arXiv:2106.05714 (v1), https://arxiv.org/abs/2106.05714. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_05714.QuasiInterpolation
public import Papers.arxiv_2106_05714.PlaneCurveGeometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shape Preservation, Curvature Limits, and Counterexamples for MQ and RTH Quasi-Interpolation

This module formalizes the calculus, curvature, shape-preservation, and counterexample results for
the Wu–Schaback multiquadric (MQ) and hyperbolic tangent (RTH) quasi-interpolation operators from
Sections 1 and 2.2 of Heidari, Mohammadi, and De Marchi (`arXiv:2106.05714v1`) in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2106_05714.hasDerivAt_wuSchabackQuasiInterp`,
  `Papers.arxiv_2106_05714.deriv_mqQuasiInterp`,
  `Papers.arxiv_2106_05714.deriv_rthQuasiInterp`.
* `Papers.arxiv_2106_05714.hasDerivAt_deriv_wuSchabackQuasiInterp`,
  `Papers.arxiv_2106_05714.deriv_deriv_mqQuasiInterp`,
  `Papers.arxiv_2106_05714.deriv_deriv_rthQuasiInterp`.
* `Papers.arxiv_2106_05714.isMonotonicityPreserving_mqQuasiInterp`,
  `Papers.arxiv_2106_05714.isConvexityPreserving_mqQuasiInterp`.
* `Papers.arxiv_2106_05714.tendsto_graphCurvature_mqQuasiInterp_nhdsGT_zero`,
  `Papers.arxiv_2106_05714.tendsto_graphCurvature_rthQuasiInterp_nhdsGT_zero`,
  `Papers.arxiv_2106_05714.tendsto_abs_graphCurvature_mq_sub_rth_nhdsGT_zero`.
* `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_not_convexityPreserving_small_c`,
  `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_not_monotonicityPreserving_small_c`,
  `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_not_convexityPreservingOn_Ioo_small_c`,
  `Papers.arxiv_2106_05714.counterexample_rthQuasiInterp_smooth_strictMono_deriv_neg_small_c`.
* `Papers.arxiv_2106_05714.deriv_deriv_rthQuasiInterp_eq_zero_of_divDiff2_eq_zero`,
  `Papers.arxiv_2106_05714.isConvexityPreservingOn_rthQuasiInterp_of_span_le`,
  `Papers.arxiv_2106_05714.isMonotonicityPreservingOn_rthQuasiInterp_of_span_le`,
  `Papers.arxiv_2106_05714.tendsto_deriv_rthQuasiInterp_nhdsGT_zero_of_mem_Ioo`,
  `Papers.arxiv_2106_05714.eventually_deriv_rthQuasiInterp_pos_of_divDiff1_pos`,
  `Papers.arxiv_2106_05714.eventually_deriv_rthQuasiInterp_neg_of_divDiff1_neg`.

## Source correspondence

Corresponds to `TANH10.tex` (`arXiv:2106.05714v1`, Section 1,
lines 177–199, and Section 2.2, lines 617–664).

## Formalization Notes

* Statement discrepancy in `arXiv:2106.05714v1`, Section 2.2, lines 617–663:
  The proof establishes that at every evaluation point $t$ distinct from the interior centers
  $x_1, \dots, x_{n-1}$, both graph curvatures $\kappa_{\mathcal{L}_{MQ}}(t)$ and
  $\kappa_{\mathcal{L}_{RTH}}(t)$ converge to $0$ as $c \to 0^+$. However, vanishing pointwise
  unsigned curvature in the $c \to 0^+$ limit does not imply nonnegativity of
  $(\mathcal{L}_{RTH} f)''$ or $(\mathcal{L}_{RTH} f)'$ on $[x_0, x_n]$ or $(x_0, x_n)$ for small
  $c > 0$, because `rthBasis c x_j` is concave outside $[x_j - c \xi, x_j + c \xi]$ and its slope
  exceeds $1$ in magnitude outside $[x_j - c t^*, x_j + c t^*]$:
  1. On nodes $![0, 1, 2, 3]$ with $f(y) = y^2$ ($C^\infty$, all second divided differences equal
     to $1 > 0$), $(\mathcal{L}_{RTH} f)''(0) < 0$ for every $c \in (0, 4/5]$
     (`counterexample_rthQuasiInterp_not_convexityPreserving_small_c`), and at the interior
     non-node point $1 / 5 \in (0, 3) \setminus \{0, 1, 2, 3\}$,
     $(\mathcal{L}_{RTH} f)''(1 / 5) < 0$ for every $c \in (0, 1 / 2]$
     (`counterexample_rthQuasiInterp_not_convexityPreservingOn_Ioo_small_c`).
  2. On nodes $![0, 1, 2, 3]$ with $f(y) = \min(y, 1)$ (all first divided differences $\ge 0$),
     $(\mathcal{L}_{RTH} f)'(1 + c) < 0$ at $1 + c \in [0, 3]$ for every $c \in (0, 2]$
     (`counterexample_rthQuasiInterp_not_monotonicityPreserving_small_c`); moreover, for the
     globally $C^\infty$, strictly increasing function $f(y) = \tanh(4 y)$ ($f' > 0$ everywhere,
     all adjacent first divided differences strictly positive), $(\mathcal{L}_{RTH} f)'(1 + c) < 0$
     at the interior non-node point $1 + c \in (0, 3) \setminus \{0, 1, 2, 3\}$ for every
     $c \in (0, 1 / 2]$ (`counterexample_rthQuasiInterp_smooth_strictMono_deriv_neg_small_c`).
  Convexity preservation on $[x_0, x_n]$ holds whenever $x_n - x_0 \le c \xi$
  (`isConvexityPreservingOn_rthQuasiInterp_of_span_le`), monotonicity preservation on $[x_0, x_n]$
  holds whenever $x_n - x_0 \le c t^*$ (`isMonotonicityPreservingOn_rthQuasiInterp_of_span_le`),
  and at any point $t \in (x_j, x_{j+1})$ where $f[x_j, x_{j+1}] > 0$ (respectively $< 0$),
  $(\mathcal{L}_{RTH} f)'(t) > 0$ (respectively $< 0$) holds eventually as $c \to 0^+$
  (`eventually_deriv_rthQuasiInterp_pos_of_divDiff1_pos`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2106_05714

/-! ### 1. First and Second Derivatives of Wu–Schaback Operators -/

private lemma hasDerivAt_mqApprox {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (mqApprox c) (u / mqApprox c u) u := by
  have h := hasDerivAt_mqBasis hc 0 u
  have hfn : mqBasis c 0 = mqApprox c := funext fun s ↦ by rw [mqBasis_eq_mqApprox, sub_zero]
  rw [hfn] at h
  simpa only [mqBasis_eq_mqApprox, sub_zero] using h

private lemma hasDerivAt_deriv_mqApprox {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (fun s ↦ s / mqApprox c s) (c ^ 2 / (mqApprox c u) ^ 3) u := by
  have hpos : 0 < u ^ 2 + c ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hc)
  have hne : mqApprox c u ≠ 0 := by
    rw [mqApprox_def]; exact (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (mqApprox c u) ^ 2 = u ^ 2 + c ^ 2 := by
    rw [mqApprox_def]; exact Real.sq_sqrt hpos.le
  refine ((hasDerivAt_id u).fun_div (hasDerivAt_mqApprox hc u) hne).congr_deriv ?_
  have hdiv : (1 * mqApprox c u - id u * (u / mqApprox c u)) / (mqApprox c u) ^ 2 =
      ((mqApprox c u) ^ 2 - u ^ 2) / (mqApprox c u) ^ 3 := by
    field_simp [hne]; simp [id]; ring
  rw [hdiv, hsq]
  ring

private lemma hasDerivAt_rthApprox {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (rthApprox c) (Real.tanh (u / c) + (u / c) * (1 - (Real.tanh (u / c)) ^ 2)) u := by
  have h := hasDerivAt_rthBasis hc 0 u
  have hfn : rthBasis c 0 = rthApprox c := funext fun s ↦ by rw [rthBasis_eq_rthApprox, sub_zero]
  rw [hfn, sub_zero] at h
  exact h

private lemma hasDerivAt_deriv_rthApprox {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    HasDerivAt (fun s ↦ Real.tanh (s / c) + (s / c) * (1 - (Real.tanh (s / c)) ^ 2))
      (2 * (1 / c) * (1 - (Real.tanh (u / c)) ^ 2) -
        2 * (u / c ^ 2) * Real.tanh (u / c) * (1 - (Real.tanh (u / c)) ^ 2)) u := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / c) (1 / c) u := by
    simpa using (hasDerivAt_id' u).div_const c
  have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh (s / c))
      ((1 - (Real.tanh (u / c)) ^ 2) * (1 / c)) u := by
    have h0 : HasDerivAt Real.tanh (1 - (Real.tanh (u / c)) ^ 2) (u / c) := by
      have hdiv := (Real.hasDerivAt_sinh (u / c)).fun_div (Real.hasDerivAt_cosh (u / c))
        (Real.cosh_pos _).ne'
      have hfn' : (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh :=
        funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
      rw [hfn'] at hdiv
      refine hdiv.congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcosh : Real.cosh (u / c) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hcosh]
    exact h0.comp u hlin
  have h1sub : HasDerivAt (fun s ↦ 1 - (Real.tanh (s / c)) ^ 2)
      (-(2 * Real.tanh (u / c) * ((1 - (Real.tanh (u / c)) ^ 2) * (1 / c)))) u :=
    ((htanh.fun_pow 2).const_sub 1).congr_deriv (by ring)
  refine (htanh.fun_add (hlin.fun_mul h1sub)).congr_deriv ?_
  field_simp [hc]; ring

private lemma hasDerivAt_wuSchabackQuasiInterp_aux {φ φ' : ℝ → ℝ}
    (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) {m : ℕ} (x : Fin (m + 2) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (wuSchabackQuasiInterp φ x f)
      ((1 / 2) * (∑ i : Fin m,
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ' (t - x i.castSucc.succ)) +
        (1 / 2) * divDiff1 f (x 0) (x 1) +
        (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1)))) t := by
  have hsum : HasDerivAt (fun s ↦ (1 / 2) * ∑ i : Fin m,
      divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
        (x i.succ.succ - x i.castSucc.castSucc) * φ (s - x i.castSucc.succ))
      ((1 / 2) * ∑ i : Fin m,
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ' (t - x i.castSucc.succ)) t := by
    refine HasDerivAt.const_mul (1 / 2) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    exact (((hφ (t - x i.castSucc.succ)).comp t
      ((hasDerivAt_id' t).sub_const _)).const_mul _).congr_deriv (by ring)
  have hlin1 : HasDerivAt (fun s ↦ (1 / 2) * divDiff1 f (x 0) (x 1) * (s - x 0))
      ((1 / 2) * divDiff1 f (x 0) (x 1)) t :=
    (((hasDerivAt_id' t).sub_const (x 0)).const_mul _).congr_deriv (by ring)
  have hlin2 : HasDerivAt
      (fun s ↦ (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
        (x (Fin.last (m + 1)) - s))
      (-(1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1)))) t :=
    (((hasDerivAt_const t (x (Fin.last (m + 1)))).fun_sub (hasDerivAt_id' t)).const_mul
      _).congr_deriv (by ring)
  have htot := ((hsum.add_const ((f (x 0) + f (x (Fin.last (m + 1)))) / 2)).fun_add
    hlin1).fun_sub hlin2
  have hfn : (fun s ↦ (1 / 2) * (∑ i : Fin m,
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ (s - x i.castSucc.succ)) +
        (f (x 0) + f (x (Fin.last (m + 1)))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x 1) * (s - x 0) -
        (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
          (x (Fin.last (m + 1)) - s)) = wuSchabackQuasiInterp φ x f := by
    ext s; exact (wuSchabackQuasiInterp_succ φ x f s).symm
  rw [← hfn]
  exact htot.congr_deriv (by ring)

/-- Exact first derivative `HasDerivAt` formula for `wuSchabackQuasiInterp φ x f` for $n \ge 1$
when $\varphi$ is everywhere differentiable with derivative $\varphi'$. -/
theorem hasDerivAt_wuSchabackQuasiInterp {φ φ' : ℝ → ℝ}
    (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (wuSchabackQuasiInterp φ x f)
      ((1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            φ' (t - x ⟨(i : ℕ) + 1, by omega⟩)) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n))) t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact hasDerivAt_wuSchabackQuasiInterp_aux hφ x f t

/-- Closed-form first derivative `HasDerivAt` for `mqQuasiInterp c x f` when $c \ne 0$ and
$n \ge 1$. -/
theorem hasDerivAt_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (mqQuasiInterp c x f)
      ((1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n))) t := by
  have h := hasDerivAt_wuSchabackQuasiInterp (hasDerivAt_mqApprox hc) hn x f t
  have hfn : wuSchabackQuasiInterp (mqApprox c) x f = mqQuasiInterp c x f := by
    ext s; exact (mqQuasiInterp_def c x f s).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  have heq : ∀ i : Fin (n - 1),
      ((t - x ⟨(i : ℕ) + 1, by omega⟩) / mqApprox c (t - x ⟨(i : ℕ) + 1, by omega⟩)) =
        deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t := fun i ↦ by
    rw [deriv_mqBasis hc, mqBasis_eq_mqApprox]
  simp only [heq]

/-- Closed-form first derivative `deriv (mqQuasiInterp c x f) t` for $c \ne 0$ and $n \ge 1$. -/
theorem deriv_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (mqQuasiInterp c x f) t =
      (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) :=
  (hasDerivAt_mqQuasiInterp hc hn x f t).deriv

/-- Closed-form first derivative `HasDerivAt` for `rthQuasiInterp c x f` when $c \ne 0$ and
$n \ge 1$. -/
theorem hasDerivAt_rthQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (rthQuasiInterp c x f)
      ((1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n))) t := by
  have h := hasDerivAt_wuSchabackQuasiInterp (hasDerivAt_rthApprox hc) hn x f t
  have hfn : wuSchabackQuasiInterp (rthApprox c) x f = rthQuasiInterp c x f := by
    ext s; exact (rthQuasiInterp_def c x f s).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  have heq : ∀ i : Fin (n - 1),
      (Real.tanh ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c) +
        ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c) *
          (1 - (Real.tanh ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c)) ^ 2)) =
        deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t := fun i ↦
    (deriv_rthBasis hc (x ⟨(i : ℕ) + 1, by omega⟩) t).symm
  simp only [heq]

/-- Closed-form first derivative `deriv (rthQuasiInterp c x f) t` for $c \ne 0$ and $n \ge 1$. -/
theorem deriv_rthQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (rthQuasiInterp c x f) t =
      (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) :=
  (hasDerivAt_rthQuasiInterp hc hn x f t).deriv

/-- Exact second derivative `HasDerivAt (deriv (wuSchabackQuasiInterp φ x f))` formula for
$n \ge 1$ when $\varphi$ is everywhere twice differentiable with derivatives
$\varphi', \varphi''$. -/
theorem hasDerivAt_deriv_wuSchabackQuasiInterp {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) (hφ' : ∀ u : ℝ, HasDerivAt φ' (φ'' u) u)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (wuSchabackQuasiInterp φ x f))
      ((1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            φ'' (t - x ⟨(i : ℕ) + 1, by omega⟩)) t := by
  have hderiv_eq : deriv (wuSchabackQuasiInterp φ x f) =
      fun s ↦ (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            φ' (s - x ⟨(i : ℕ) + 1, by omega⟩)) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) := by
    ext s; exact (hasDerivAt_wuSchabackQuasiInterp hφ hn x f s).deriv
  rw [hderiv_eq]
  have hsum : HasDerivAt (fun s ↦ (1 / 2) * ∑ i : Fin (n - 1),
      divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          φ' (s - x ⟨(i : ℕ) + 1, by omega⟩))
      ((1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            φ'' (t - x ⟨(i : ℕ) + 1, by omega⟩)) t := by
    refine HasDerivAt.const_mul (1 / 2) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    exact (((hφ' (t - x ⟨(i : ℕ) + 1, by omega⟩)).comp t
      ((hasDerivAt_id' t).sub_const _)).const_mul _).congr_deriv (by ring)
  simpa only [add_zero] using
    (hsum.add_const ((1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩))).add_const
      ((1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)))

/-- Closed-form second derivative `HasDerivAt` for `deriv (mqQuasiInterp c x f)` when
$c \ne 0$ and $n \ge 1$. -/
theorem hasDerivAt_deriv_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (mqQuasiInterp c x f))
      ((1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t) t := by
  have h := hasDerivAt_deriv_wuSchabackQuasiInterp
    (hasDerivAt_mqApprox hc) (hasDerivAt_deriv_mqApprox hc) hn x f t
  have hfn : wuSchabackQuasiInterp (mqApprox c) x f = mqQuasiInterp c x f := by
    ext s; exact (mqQuasiInterp_def c x f s).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  have heq : ∀ i : Fin (n - 1),
      (c ^ 2 / (mqApprox c (t - x ⟨(i : ℕ) + 1, by omega⟩)) ^ 3) =
        deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t := fun i ↦ by
    rw [deriv_deriv_mqBasis hc, mqBasis_eq_mqApprox]
  simp only [heq]

/-- Closed-form second derivative `deriv (deriv (mqQuasiInterp c x f)) t` when $c \ne 0$ and
$n \ge 1$. -/
theorem deriv_deriv_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (mqQuasiInterp c x f)) t =
      (1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t :=
  (hasDerivAt_deriv_mqQuasiInterp hc hn x f t).deriv

/-- Closed-form second derivative `HasDerivAt` for `deriv (rthQuasiInterp c x f)` when
$c \ne 0$ and $n \ge 1$. -/
theorem hasDerivAt_deriv_rthQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (rthQuasiInterp c x f))
      ((1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t) t := by
  have h := hasDerivAt_deriv_wuSchabackQuasiInterp
    (hasDerivAt_rthApprox hc) (hasDerivAt_deriv_rthApprox hc) hn x f t
  have hfn : wuSchabackQuasiInterp (rthApprox c) x f = rthQuasiInterp c x f := by
    ext s; exact (rthQuasiInterp_def c x f s).symm
  rw [hfn] at h
  refine h.congr_deriv ?_
  have heq : ∀ i : Fin (n - 1),
      (2 * (1 / c) * (1 - (Real.tanh ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c)) ^ 2) -
        2 * ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c ^ 2) *
          Real.tanh ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c) *
          (1 - (Real.tanh ((t - x ⟨(i : ℕ) + 1, by omega⟩) / c)) ^ 2)) =
        deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t := fun i ↦
    (deriv_deriv_rthBasis hc (x ⟨(i : ℕ) + 1, by omega⟩) t).symm
  simp only [heq]

/-- Closed-form second derivative `deriv (deriv (rthQuasiInterp c x f)) t` when $c \ne 0$ and
$n \ge 1$. -/
theorem deriv_deriv_rthQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (rthQuasiInterp c x f)) t =
      (1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t :=
  (hasDerivAt_deriv_rthQuasiInterp hc hn x f t).deriv

/-- Every Wu–Schaback operator `wuSchabackQuasiInterp φ x f` is smooth ($C^\infty$) on $\mathbb{R}$
whenever $\varphi$ is smooth ($C^\infty$) and $n \ge 1$. -/
theorem contDiff_wuSchabackQuasiInterp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    ContDiff ℝ ⊤ (wuSchabackQuasiInterp φ x f) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hfun : wuSchabackQuasiInterp φ x f = fun t ↦
      (1 / 2) * (∑ i : Fin m,
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ)) +
        (f (x 0) + f (x (Fin.last (m + 1)))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x 1) * (t - x 0) -
        (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
          (x (Fin.last (m + 1)) - t) := by
    ext t; exact wuSchabackQuasiInterp_succ φ x f t
  rw [hfun]
  have hsum : ContDiff ℝ ⊤ (fun t ↦ ∑ i : Fin m,
      divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
        (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ)) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const))
  exact (((contDiff_const.mul hsum).add contDiff_const).add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
    (contDiff_const.mul (contDiff_const.sub contDiff_id))

private lemma sum_sub_castSucc_succ_mul {N : ℕ} (a : Fin (N + 2) → ℝ) (w : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), (a i.succ - a i.castSucc) * w i) =
      a (Fin.last (N + 1)) * w (Fin.last N) - a 0 * w 0 +
        ∑ j : Fin N, (w j.castSucc - w j.succ) * a j.castSucc.succ := by
  induction N with
  | zero =>
    simp [Fin.last]; ring
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcomp := ih (a ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hcomp
    have hlhs : (∑ i : Fin (N + 1),
        (a i.castSucc.succ - a i.castSucc.castSucc) * w i.castSucc) =
        ∑ i : Fin (N + 1), (a i.succ.castSucc - a i.castSucc.castSucc) * w i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    have hrhs : (∑ j : Fin N,
        (w j.castSucc.castSucc - w j.succ.castSucc) * a j.castSucc.succ.castSucc) =
        ∑ j : Fin N,
          (w j.castSucc.castSucc - w j.succ.castSucc) * a j.castSucc.castSucc.succ :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2
    rw [hlhs, hcomp, hrhs, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
    ring

/-- Exact summation-by-parts identity rewriting `deriv (wuSchabackQuasiInterp φ x f) t` for
$n \ge 2$ in terms of adjacent first divided differences $f[x_j, x_{j+1}]$ weighted by
$\frac{1}{2}(1 - \varphi'(t - x_1))$, $\frac{1}{2}(\varphi'(t - x_j) - \varphi'(t - x_{j+1}))$,
and $\frac{1}{2}(1 + \varphi'(t - x_{n-1}))$. -/
theorem deriv_wuSchabackQuasiInterp_eq_divDiff1_sum {φ φ' : ℝ → ℝ}
    (hφ : ∀ u : ℝ, HasDerivAt φ (φ' u) u) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    deriv (wuSchabackQuasiInterp φ x f) t =
      (1 / 2) * (1 - φ' (t - x ⟨1, by omega⟩)) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * (1 + φ' (t - x ⟨n - 1, by omega⟩)) *
          divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) +
        (1 / 2) * ∑ j : Fin (n - 2),
          (φ' (t - x ⟨(j : ℕ) + 1, by omega⟩) - φ' (t - x ⟨(j : ℕ) + 2, by omega⟩)) *
            divDiff1 f (x ⟨(j : ℕ) + 1, by omega⟩) (x ⟨(j : ℕ) + 2, by omega⟩) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [(hasDerivAt_wuSchabackQuasiInterp hφ (by omega) x f t).deriv]
  let a : Fin (N + 2) → ℝ := fun k ↦ divDiff1 f (x k.castSucc) (x k.succ)
  let w : Fin (N + 1) → ℝ := fun i ↦ φ' (t - x i.castSucc.succ)
  have hsum : (∑ i : Fin (N + 2 - 1),
      divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          φ' (t - x ⟨(i : ℕ) + 1, by omega⟩)) =
      ∑ i : Fin (N + 1), (a i.succ - a i.castSucc) * w i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : x ⟨i, by omega⟩ < x ⟨(i : ℕ) + 2, by omega⟩ :=
      hx (Fin.lt_def.mpr (by dsimp; omega))
    have hdiv := divDiff2_mul_sub f (x ⟨(i : ℕ) + 1, by omega⟩) hlt.ne
    have ha1 : a i.succ = divDiff1 f (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) :=
      rfl
    have ha0 : a i.castSucc = divDiff1 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) := rfl
    have hw : w i = φ' (t - x ⟨(i : ℕ) + 1, by omega⟩) := rfl
    rw [hdiv, ha1, ha0, hw]
  rw [hsum, sum_sub_castSucc_succ_mul a w]
  have ha0 : a 0 = divDiff1 f (x 0) (x ⟨1, by omega⟩) := rfl
  have halast : a (Fin.last (N + 1)) =
      divDiff1 f (x ⟨N + 2 - 1, by omega⟩) (x (Fin.last (N + 2))) := by
    congr 1
  have hw0 : w 0 = φ' (t - x ⟨1, by omega⟩) := rfl
  have hwlast : w (Fin.last N) = φ' (t - x ⟨N + 2 - 1, by omega⟩) := rfl
  have hmid : (∑ j : Fin N, (w j.castSucc - w j.succ) * a j.castSucc.succ) =
      ∑ j : Fin (N + 2 - 2),
        (φ' (t - x ⟨(j : ℕ) + 1, by omega⟩) - φ' (t - x ⟨(j : ℕ) + 2, by omega⟩)) *
          divDiff1 f (x ⟨(j : ℕ) + 1, by omega⟩) (x ⟨(j : ℕ) + 2, by omega⟩) := rfl
  rw [ha0, halast, hw0, hwlast, hmid]
  ring

/-- Exact summation-by-parts identity for `deriv (mqQuasiInterp c x f) t` for $n \ge 2$ and
$c \ne 0$. -/
theorem deriv_mqQuasiInterp_eq_divDiff1_sum {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    deriv (mqQuasiInterp c x f) t =
      (1 / 2) * (1 - deriv (mqBasis c (x ⟨1, by omega⟩)) t) *
          divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * (1 + deriv (mqBasis c (x ⟨n - 1, by omega⟩)) t) *
          divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) +
        (1 / 2) * ∑ j : Fin (n - 2),
          (deriv (mqBasis c (x ⟨(j : ℕ) + 1, by omega⟩)) t -
              deriv (mqBasis c (x ⟨(j : ℕ) + 2, by omega⟩)) t) *
            divDiff1 f (x ⟨(j : ℕ) + 1, by omega⟩) (x ⟨(j : ℕ) + 2, by omega⟩) := by
  have h := deriv_wuSchabackQuasiInterp_eq_divDiff1_sum (hasDerivAt_mqApprox hc) hn hx f t
  have hfn : wuSchabackQuasiInterp (mqApprox c) x f = mqQuasiInterp c x f := by
    ext s; exact (mqQuasiInterp_def c x f s).symm
  rw [hfn] at h
  have hdb : ∀ y : ℝ, (t - y) / mqApprox c (t - y) = deriv (mqBasis c y) t := fun y ↦ by
    rw [deriv_mqBasis hc, mqBasis_eq_mqApprox]
  simpa only [hdb] using h

private lemma abs_deriv_mqBasis_le_one {c : ℝ} (hc : c ≠ 0) (y t : ℝ) :
    |deriv (mqBasis c y) t| ≤ 1 := by
  rw [deriv_mqBasis hc y t, mqBasis_eq_mqApprox]
  have hpos : 0 < mqApprox c (t - y) := by
    rw [mqApprox_def]
    exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc))
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_le_mqApprox c (t - y)

private lemma antitone_deriv_mqBasis_center {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    Antitone (fun y ↦ deriv (mqBasis c y) t) := by
  intro y₁ y₂ hle
  change deriv (mqBasis c y₂) t ≤ deriv (mqBasis c y₁) t
  rw [deriv_mqBasis hc y₁ t, deriv_mqBasis hc y₂ t, mqBasis_def, mqBasis_def]
  have hp₁ : 0 < (t - y₁) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hp₂ : 0 < (t - y₂) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hsq₁ : Real.sqrt ((t - y₁) ^ 2 + c ^ 2) > 0 := Real.sqrt_pos.mpr hp₁
  have hsq₂ : Real.sqrt ((t - y₂) ^ 2 + c ^ 2) > 0 := Real.sqrt_pos.mpr hp₂
  rw [div_le_div_iff₀ hsq₂ hsq₁]
  set u₁ : ℝ := t - y₁
  set u₂ : ℝ := t - y₂
  have hu : u₂ ≤ u₁ := sub_le_sub_left hle t
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rcases le_total 0 u₂ with h2nn | h2np
  · have h1nn : 0 ≤ u₁ := h2nn.trans hu
    have hsq_le : u₂ ^ 2 * (u₁ ^ 2 + c ^ 2) ≤ u₁ ^ 2 * (u₂ ^ 2 + c ^ 2) := by
      have : u₂ ^ 2 ≤ u₁ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h2nn, abs_of_nonneg h1nn]; exact hu)
      nlinarith
    have hsq_sqrt : (u₂ * Real.sqrt (u₁ ^ 2 + c ^ 2)) ^ 2 ≤
        (u₁ * Real.sqrt (u₂ ^ 2 + c ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hp₁.le, Real.sq_sqrt hp₂.le]; exact hsq_le
    nlinarith [mul_nonneg h2nn hsq₁.le, mul_nonneg h1nn hsq₂.le]
  · rcases le_total 0 u₁ with h1nn | h1np
    · exact (mul_nonpos_of_nonpos_of_nonneg h2np hsq₁.le).trans
        (mul_nonneg h1nn hsq₂.le)
    · have hsq_le : u₁ ^ 2 * (u₂ ^ 2 + c ^ 2) ≤ u₂ ^ 2 * (u₁ ^ 2 + c ^ 2) := by
        have : u₁ ^ 2 ≤ u₂ ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonpos h1np, abs_of_nonpos h2np]; linarith)
        nlinarith
      have hsq_sqrt : (u₁ * Real.sqrt (u₂ ^ 2 + c ^ 2)) ^ 2 ≤
          (u₂ * Real.sqrt (u₁ ^ 2 + c ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp₁.le, Real.sq_sqrt hp₂.le]; exact hsq_le
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1np hsq₂.le,
        mul_nonpos_of_nonpos_of_nonneg h2np hsq₁.le]

/-- Monotonicity preservation of `mqQuasiInterp c x` on all of $\mathbb{R}$ for every $c \ne 0$
and every strictly increasing node sequence $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with
$n \ge 1$. -/
theorem isMonotonicityPreserving_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    IsMonotonicityPreserving (fun f t ↦ mqQuasiInterp c x f t) x := by
  rw [isMonotonicityPreserving_iff, isMonotonicityPreservingOn_iff]
  intro f
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hderiv : ∀ t : ℝ, deriv (mqQuasiInterp c x f) t = divDiff1 f (x 0) (x 1) := fun t ↦ by
      rw [deriv_mqQuasiInterp hc le_rfl x f t]
      simp [Fin.last]; ring
    refine ⟨fun hf t _ ↦ ?_, fun hf t _ ↦ ?_⟩
    · rw [hderiv t]; simpa [Fin.castSucc_zero] using hf 0
    · rw [hderiv t]; simpa [Fin.castSucc_zero] using hf 0
  · have hw0 : ∀ t : ℝ, 0 ≤ (1 / 2) * (1 - deriv (mqBasis c (x ⟨1, by omega⟩)) t) := fun t ↦ by
      have hb := abs_le.mp (abs_deriv_mqBasis_le_one hc (x ⟨1, by omega⟩) t); linarith
    have hwlast : ∀ t : ℝ,
        0 ≤ (1 / 2) * (1 + deriv (mqBasis c (x ⟨n - 1, by omega⟩)) t) := fun t ↦ by
      have hb := abs_le.mp (abs_deriv_mqBasis_le_one hc (x ⟨n - 1, by omega⟩) t); linarith
    have hwmid : ∀ (t : ℝ) (j : Fin (n - 2)),
        0 ≤ deriv (mqBasis c (x ⟨(j : ℕ) + 1, by omega⟩)) t -
          deriv (mqBasis c (x ⟨(j : ℕ) + 2, by omega⟩)) t := fun t j ↦
      sub_nonneg.mpr (antitone_deriv_mqBasis_center hc t
        (hx (Fin.lt_def.mpr (by dsimp; omega))).le)
    refine ⟨fun hf t _ ↦ ?_, fun hf t _ ↦ ?_⟩
    · rw [deriv_mqQuasiInterp_eq_divDiff1_sum hc hn2 hx f t]
      have h0 : 0 ≤ divDiff1 f (x 0) (x ⟨1, by omega⟩) := hf ⟨0, by omega⟩
      have hlast : 0 ≤ divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) := by
        have hlast_eq : x (Fin.last n) = x (⟨n - 1, by omega⟩ : Fin n).succ := by
          congr 1; ext; simp [Fin.last]; omega
        rw [hlast_eq]
        exact hf ⟨n - 1, by omega⟩
      exact add_nonneg (add_nonneg (mul_nonneg (hw0 t) h0) (mul_nonneg (hwlast t) hlast))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hwmid t j) (hf ⟨(j : ℕ) + 1, by omega⟩)))
    · rw [deriv_mqQuasiInterp_eq_divDiff1_sum hc hn2 hx f t]
      have h0 : divDiff1 f (x 0) (x ⟨1, by omega⟩) ≤ 0 := hf ⟨0, by omega⟩
      have hlast : divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) ≤ 0 := by
        have hlast_eq : x (Fin.last n) = x (⟨n - 1, by omega⟩ : Fin n).succ := by
          congr 1; ext; simp [Fin.last]; omega
        rw [hlast_eq]
        exact hf ⟨n - 1, by omega⟩
      exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hw0 t) h0)
          (mul_nonpos_of_nonneg_of_nonpos (hwlast t) hlast))
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hwmid t j) (hf ⟨(j : ℕ) + 1, by omega⟩)))

/-- Convexity preservation of `mqQuasiInterp c x` on all of $\mathbb{R}$ for every $c \ne 0$
and every strictly increasing node sequence $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with
$n \ge 1$. -/
theorem isConvexityPreserving_mqQuasiInterp {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    IsConvexityPreserving (fun f t ↦ mqQuasiInterp c x f t) x := by
  rw [isConvexityPreserving_iff, isConvexityPreservingOn_iff]
  intro f
  have h2_pos : ∀ (t : ℝ) (i : Fin (n - 1)),
      0 < deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t := fun t i ↦ by
    have hpos : 0 < (t - x ⟨(i : ℕ) + 1, by omega⟩) ^ 2 + c ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
    rw [deriv_deriv_mqBasis hc, mqBasis_def]
    exact div_pos (sq_pos_of_ne_zero hc) (pow_pos (Real.sqrt_pos.mpr hpos) 3)
  refine ⟨fun hf t _ ↦ ?_, fun hf t _ ↦ ?_, fun hf t _ ↦ ?_⟩
  · rw [deriv_deriv_mqQuasiInterp hc hn x f t]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hspan : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    exact mul_nonneg (mul_nonneg (hf i (by omega)) hspan.le) (h2_pos t i).le
  · rw [deriv_deriv_mqQuasiInterp hc hn x f t]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ ↦ ?_)
    have hspan : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hf i (by omega)) hspan.le) (h2_pos t i).le
  · rw [deriv_deriv_mqQuasiInterp hc hn x f t]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [hf i (by omega)]; ring

/-! ### 3. Pointwise Graph Curvature Limits Away from Interior Nodes -/

private lemma tendsto_deriv_deriv_mqBasis_nhdsNE_zero {x₀ t : ℝ} (ht : t ≠ x₀) :
    Tendsto (fun c : ℝ ↦ deriv (deriv (mqBasis c x₀)) t) (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto (fun c : ℝ ↦ c ^ 2 / (mqBasis c x₀ t) ^ 3) (𝓝 0)
      (𝓝 (0 ^ 2 / (mqBasis 0 x₀ t) ^ 3)) := by
    have hbase : Tendsto (fun c : ℝ ↦ mqBasis c x₀ t) (𝓝 0) (𝓝 (mqBasis 0 x₀ t)) :=
      (tendsto_mqBasis_nhds_zero x₀ t).trans (by simp [mqBasis_def, Real.sqrt_sq_eq_abs])
    have hmq_ne : mqBasis 0 x₀ t ≠ 0 := by
      simp [mqBasis_def, Real.sqrt_sq_eq_abs, sub_ne_zero.mpr ht]
    exact ((continuous_pow 2).tendsto 0).div (((continuous_pow 3).tendsto _).comp hbase)
      (pow_ne_zero 3 hmq_ne)
  rw [zero_pow two_ne_zero, zero_div] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : c ≠ 0)
  exact (deriv_deriv_mqBasis hc x₀ t).symm

private lemma one_sub_tanh_sq_le_four_exp (u : ℝ) :
    1 - (Real.tanh u) ^ 2 ≤ 4 * Real.exp (-|u|) := by
  have hcosh : Real.exp |u| / 2 ≤ Real.cosh |u| := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-|u|)]
  have hc_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hcosh_eq : Real.cosh u = Real.cosh |u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.cosh_neg]
  have hsq_ge : Real.exp (2 * |u|) / 4 ≤ (Real.cosh u) ^ 2 := by
    rw [hcosh_eq]
    have h1 : (Real.exp |u| / 2) ^ 2 ≤ (Real.cosh |u|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcosh 2
    have h2 : (Real.exp |u| / 2) ^ 2 = Real.exp (2 * |u|) / 4 := by
      rw [div_pow, ← Real.exp_nat_mul]; norm_num
    linarith
  have hinv : 1 / (Real.cosh u) ^ 2 ≤ 4 * Real.exp (-2 * |u|) := by
    calc 1 / (Real.cosh u) ^ 2 ≤ 1 / (Real.exp (2 * |u|) / 4) :=
        one_div_le_one_div_of_le (by positivity) hsq_ge
      _ = 4 * Real.exp (-2 * |u|) := by
        rw [show (-2 * |u|) = -(2 * |u|) by ring, Real.exp_neg]; ring
  have hexp_le : Real.exp (-2 * |u|) ≤ Real.exp (-|u|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg u])
  have h1eq : 1 - (Real.tanh u) ^ 2 = 1 / (Real.cosh u) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hcn : (Real.cosh u) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
    field_simp [hcn]; exact Real.cosh_sq_sub_sinh_sq u
  linarith

private lemma tendsto_deriv_deriv_rthBasis_nhdsGT_zero {x₀ t : ℝ} (ht : t ≠ x₀) :
    Tendsto (fun c : ℝ ↦ deriv (deriv (rthBasis c x₀)) t) (𝓝[>] 0) (𝓝 0) := by
  have hsub : t - x₀ ≠ 0 := sub_ne_zero.mpr ht
  have habs_pos : 0 < |t - x₀| := abs_pos.mpr hsub
  have hdiv : Tendsto (fun c : ℝ ↦ |t - x₀| / c) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop habs_pos tendsto_inv_nhdsGT_zero).congr fun c ↦
      (div_eq_mul_inv _ c).symm
  have hpow1 : Tendsto (fun c : ℝ ↦ (|t - x₀| / c) * Real.exp (-|t - x₀| / c))
      (𝓝[>] 0) (𝓝 0) :=
    ((by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
      Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0)).comp hdiv).congr fun c ↦ by
      dsimp [Function.comp_apply]; rw [neg_div]
  have hpow2 : Tendsto (fun c : ℝ ↦ (|t - x₀| / c) ^ 2 * Real.exp (-|t - x₀| / c))
      (𝓝[>] 0) (𝓝 0) :=
    ((by simpa [Real.exp_neg, div_eq_mul_inv] using
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2 :
        Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-u)) atTop (𝓝 0)).comp hdiv).congr fun c ↦ by
      dsimp [Function.comp_apply]; rw [neg_div]
  have hsq : Tendsto (fun c : ℝ ↦
      (8 / |t - x₀|) * ((|t - x₀| / c) * Real.exp (-|t - x₀| / c)) +
      (8 / |t - x₀|) * ((|t - x₀| / c) ^ 2 * Real.exp (-|t - x₀| / c))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 8 / |t - x₀|).mul hpow1).add
      (tendsto_const_nhds (x := 8 / |t - x₀|).mul hpow2)
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  rw [Real.norm_eq_abs, deriv_deriv_rthBasis hc.ne' x₀ t]
  set u : ℝ := (t - x₀) / c
  have habs_u : |u| = |t - x₀| / c := by rw [abs_div, abs_of_pos hc]
  have hsech : 1 - (Real.tanh u) ^ 2 ≤ 4 * Real.exp (-|u|) := one_sub_tanh_sq_le_four_exp u
  have h1s_nn : 0 ≤ 1 - (Real.tanh u) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc_pos : 0 < (Real.cosh u) ^ 2 := pow_pos (Real.cosh_pos u) 2
    rw [one_sub_div hc_pos.ne', Real.cosh_sq_sub_sinh_sq]; positivity
  have hfac_abs :
      |2 * (1 / c) * (1 - (Real.tanh u) ^ 2) -
          2 * ((t - x₀) / c ^ 2) * Real.tanh u * (1 - (Real.tanh u) ^ 2)| ≤
        (2 / c + 2 * (|t - x₀| / c ^ 2)) * (4 * Real.exp (-|u|)) := by
    have hmul : 2 * (1 / c) * (1 - (Real.tanh u) ^ 2) -
          2 * ((t - x₀) / c ^ 2) * Real.tanh u * (1 - (Real.tanh u) ^ 2) =
        (2 / c - 2 * ((t - x₀) / c ^ 2) * Real.tanh u) * (1 - (Real.tanh u) ^ 2) := by ring
    rw [hmul, abs_mul, abs_of_nonneg h1s_nn]
    have ht1 : |Real.tanh u| < 1 := by
      rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
      have hc_pos : 0 < Real.cosh u := Real.cosh_pos u
      rw [lt_div_iff₀ hc_pos, div_lt_iff₀' hc_pos, neg_one_mul, Real.cosh_eq, Real.sinh_eq]
      constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u)]
    have hfront : |2 / c - 2 * ((t - x₀) / c ^ 2) * Real.tanh u| ≤
        2 / c + 2 * (|t - x₀| / c ^ 2) := by
      calc |2 / c - 2 * ((t - x₀) / c ^ 2) * Real.tanh u|
          ≤ |2 / c| + |2 * ((t - x₀) / c ^ 2) * Real.tanh u| := abs_sub _ _
        _ = 2 / c + 2 * (|t - x₀| / c ^ 2) * |Real.tanh u| := by
            rw [abs_of_pos (div_pos two_pos hc), abs_mul, abs_mul, abs_of_pos two_pos,
              abs_div, abs_of_pos (sq_pos_of_pos hc)]
        _ ≤ 2 / c + 2 * (|t - x₀| / c ^ 2) * 1 := by
            gcongr
        _ = 2 / c + 2 * (|t - x₀| / c ^ 2) := by ring
    exact mul_le_mul hfront hsech h1s_nn (by positivity)
  refine hfac_abs.trans_eq ?_
  rw [habs_u]
  have hc_ne : c ≠ 0 := hc.ne'
  have ha_ne : |t - x₀| ≠ 0 := habs_pos.ne'
  field_simp [hc_ne, ha_ne]
  ring

/-- Pointwise convergence of the second derivative $((\mathcal{L}_{MQ} f)'')(t) \to 0$ as
$c \to 0^+$ at every point $t \notin \{x_1, \dots, x_{n-1}\}$. -/
theorem tendsto_deriv_deriv_mqQuasiInterp_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : ∀ i : Fin (n - 1), t ≠ x ⟨(i : ℕ) + 1, by omega⟩) :
    Tendsto (fun c : ℝ ↦ deriv (deriv (mqQuasiInterp c x f)) t) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto (fun c : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
      divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (1 / 2 : ℝ) * ∑ _i : Fin (n - 1), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
    have hmul : Tendsto (fun c : ℝ ↦
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t)
        (𝓝[>] 0) (𝓝 (_ * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_deriv_deriv_mqBasis_nhdsNE_zero (ht i)).mono_left
          (nhdsWithin_mono 0 fun _ hc ↦ ne_of_gt hc))
    simpa using hmul
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact (deriv_deriv_mqQuasiInterp hc.ne' hn x f t).symm

/-- Pointwise convergence of the second derivative $((\mathcal{L}_{RTH} f)'')(t) \to 0$ as
$c \to 0^+$ at every point $t \notin \{x_1, \dots, x_{n-1}\}$. -/
theorem tendsto_deriv_deriv_rthQuasiInterp_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : ∀ i : Fin (n - 1), t ≠ x ⟨(i : ℕ) + 1, by omega⟩) :
    Tendsto (fun c : ℝ ↦ deriv (deriv (rthQuasiInterp c x f)) t) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto (fun c : ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
      divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (1 / 2 : ℝ) * ∑ _i : Fin (n - 1), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
    have hmul : Tendsto (fun c : ℝ ↦
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t)
        (𝓝[>] 0) (𝓝 (_ * 0)) :=
      tendsto_const_nhds.mul (tendsto_deriv_deriv_rthBasis_nhdsGT_zero (ht i))
    simpa using hmul
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact (deriv_deriv_rthQuasiInterp hc.ne' hn x f t).symm

private lemma tendsto_graphCurvature_zero_of_tendsto_second_deriv {F : ℝ → ℝ → ℝ} {t : ℝ}
    (hF : Tendsto (fun c : ℝ ↦ deriv (deriv (F c)) t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun c : ℝ ↦ graphCurvature (F c) t) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ c : ℝ, 0 ≤ graphCurvature (F c) t ∧
      graphCurvature (F c) t ≤ |deriv (deriv (F c)) t| := fun c ↦ by
    rw [graphCurvature_def]
    have hden : 1 ≤ (1 + (deriv (F c) t) ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg (deriv (F c) t)]) (by norm_num)
    exact ⟨div_nonneg (abs_nonneg _) (by positivity),
      div_le_self (abs_nonneg _) hden⟩
  exact squeeze_zero (fun c ↦ (hbound c).1) (fun c ↦ (hbound c).2)
    (by simpa using hF.abs)

/-- Pointwise convergence of the unsigned graph curvature $\kappa_{\mathcal{L}_{MQ} f}(t) \to 0$
as $c \to 0^+$ at every point $t \notin \{x_1, \dots, x_{n-1}\}$. -/
theorem tendsto_graphCurvature_mqQuasiInterp_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : ∀ i : Fin (n - 1), t ≠ x ⟨(i : ℕ) + 1, by omega⟩) :
    Tendsto (fun c : ℝ ↦ graphCurvature (mqQuasiInterp c x f) t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_graphCurvature_zero_of_tendsto_second_deriv
    (tendsto_deriv_deriv_mqQuasiInterp_nhdsGT_zero hn x f ht)

/-- Pointwise convergence of the unsigned graph curvature $\kappa_{\mathcal{L}_{RTH} f}(t) \to 0$
as $c \to 0^+$ at every point $t \notin \{x_1, \dots, x_{n-1}\}$. -/
theorem tendsto_graphCurvature_rthQuasiInterp_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : ∀ i : Fin (n - 1), t ≠ x ⟨(i : ℕ) + 1, by omega⟩) :
    Tendsto (fun c : ℝ ↦ graphCurvature (rthQuasiInterp c x f) t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_graphCurvature_zero_of_tendsto_second_deriv
    (tendsto_deriv_deriv_rthQuasiInterp_nhdsGT_zero hn x f ht)

/-- Asymptotic vanishing of the graph curvature difference
$|\kappa_{\mathcal{L}_{MQ} f}(t) - \kappa_{\mathcal{L}_{RTH} f}(t)| \to 0$ as $c \to 0^+$ at
every point $t \notin \{x_1, \dots, x_{n-1}\}$. -/
theorem tendsto_abs_graphCurvature_mq_sub_rth_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : ∀ i : Fin (n - 1), t ≠ x ⟨(i : ℕ) + 1, by omega⟩) :
    Tendsto (fun c : ℝ ↦ |graphCurvature (mqQuasiInterp c x f) t -
      graphCurvature (rthQuasiInterp c x f) t|) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((tendsto_graphCurvature_mqQuasiInterp_nhdsGT_zero hn x f ht).sub
    (tendsto_graphCurvature_rthQuasiInterp_nhdsGT_zero hn x f ht)).abs

/-! ### 4. Counterexamples to Unconditional Small-$c$ Shape Preservation of $\mathcal{L}_{RTH}$ -/

/-- Counterexample showing that for any $c \in (0, 4 / 5]$, `rthQuasiInterp c ![0, 1, 2, 3]` is
not convexity-preserving on $[0, 3]$: for $f(y) = y^2$ (whose second divided differences equal
$1 \ge 0$ everywhere), the second derivative $(\mathcal{L}_{RTH} f)''(0)$ is strictly negative. -/
theorem counterexample_rthQuasiInterp_not_convexityPreserving_small_c :
    ∀ {c : ℝ}, 0 < c → c ≤ 4 / 5 →
      ¬ IsConvexityPreservingOn (fun f t ↦ rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) f t)
        (![0, 1, 2, 3] : Fin 4 → ℝ) (Icc 0 3) := by
  intro c hc_pos hc_le hcp
  have hcp_f := (isConvexityPreservingOn_iff.mp hcp (fun y ↦ y ^ 2)).1
  have hdiv2_nn : ∀ (j : ℕ) (hj : j + 2 ≤ 3),
      0 ≤ divDiff2 (fun y : ℝ ↦ y ^ 2) ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j, by omega⟩)
        ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 1, by omega⟩)
        ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 2, by omega⟩) := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [divDiff2_def, divDiff1_def]
  have h0_nn : 0 ≤ deriv (deriv (rthQuasiInterp c ![0, 1, 2, 3] (fun y ↦ y ^ 2))) 0 :=
    hcp_f hdiv2_nn 0 (by norm_num)
  have hformula : deriv (deriv (rthQuasiInterp c ![0, 1, 2, 3] (fun y ↦ y ^ 2))) 0 =
      deriv (deriv (rthBasis c 1)) 0 + deriv (deriv (rthBasis c 2)) 0 := by
    rw [deriv_deriv_rthQuasiInterp hc_pos.ne' (by norm_num) ![0, 1, 2, 3] (fun y ↦ y ^ 2) 0,
      Fin.sum_univ_two]
    norm_num [divDiff2_def, divDiff1_def]
    ring
  have h1_lt : c * rthInflectionRoot < |0 - (1 : ℝ)| := by
    rw [abs_sub_comm, sub_zero, abs_of_pos one_pos]
    nlinarith [rthInflectionRoot_bounds.2]
  have h2_lt : c * rthInflectionRoot < |0 - (2 : ℝ)| := by
    rw [abs_sub_comm, sub_zero, abs_of_pos two_pos]
    nlinarith [rthInflectionRoot_bounds.2]
  have hd1 := deriv_deriv_rthBasis_neg_of_lt hc_pos h1_lt
  have hd2 := deriv_deriv_rthBasis_neg_of_lt hc_pos h2_lt
  linarith

/-- Counterexample showing that for any $c \in (0, 2]$, `rthQuasiInterp c ![0, 1, 2, 3]` is not
monotonicity-preserving on $[0, 3]$: for $f(y) = \min(y, 1)$ (all first divided differences
nonnegative), the derivative $(\mathcal{L}_{RTH} f)'(1 + c)$ at $1 + c \in [0, 3]$ is strictly
negative. -/
theorem counterexample_rthQuasiInterp_not_monotonicityPreserving_small_c :
    ∀ {c : ℝ}, 0 < c → c ≤ 2 →
      ¬ IsMonotonicityPreservingOn (fun f t ↦ rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) f t)
        (![0, 1, 2, 3] : Fin 4 → ℝ) (Icc 0 3) := by
  intro c hc_pos hc_le hmp
  let f : ℝ → ℝ := fun y ↦ min y 1
  have hmp_f := (isMonotonicityPreservingOn_iff.mp hmp f).1
  have hdiv1_nn : ∀ j : Fin 3,
      0 ≤ divDiff1 f ((![0, 1, 2, 3] : Fin 4 → ℝ) j.castSucc)
        ((![0, 1, 2, 3] : Fin 4 → ℝ) j.succ) := fun j ↦ by
    fin_cases j <;> norm_num [f, divDiff1_def]
  have ht_mem : 1 + c ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hderiv_nn : 0 ≤ deriv (rthQuasiInterp c ![0, 1, 2, 3] f) (1 + c) :=
    hmp_f hdiv1_nn (1 + c) ht_mem
  have hformula : deriv (rthQuasiInterp c ![0, 1, 2, 3] f) (1 + c) =
      (1 / 2) * (1 - deriv (rthBasis c 1) (1 + c)) := by
    rw [deriv_rthQuasiInterp hc_pos.ne' (by norm_num) ![0, 1, 2, 3] f (1 + c), Fin.sum_univ_two]
    norm_num [f, Fin.last, divDiff2_def, divDiff1_def]
    ring
  have hgt1 : 1 < deriv (rthBasis c 1) (1 + c) := deriv_rthBasis_at_add_gt_one hc_pos 1
  linarith

/-- Strengthened interior smooth counterexample showing that for any $c \in (0, 1 / 2]$, on
strictly increasing uniform nodes $x = ![0, 1, 2, 3]$ and for the smooth function $f(y) = y^2$
($C^\infty$ on $\mathbb{R}$, with all consecutive second divided differences equal to $1 > 0$), at
the interior non-node point $t = 1 / 5 \in (0, 3) \setminus \{0, 1, 2, 3\}$ we have
$(\mathcal{L}_{RTH} f)''(1 / 5) < 0$; consequently `rthQuasiInterp c ![0, 1, 2, 3]` is not
convexity-preserving even on the open interval $(0, 3)$. -/
theorem counterexample_rthQuasiInterp_not_convexityPreservingOn_Ioo_small_c
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) :
    StrictMono (![0, 1, 2, 3] : Fin 4 → ℝ) ∧
      ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2) ∧
      (∀ (j : ℕ) (hj : j + 2 ≤ 3),
        divDiff2 (fun y : ℝ ↦ y ^ 2) ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j, by omega⟩)
          ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 1, by omega⟩)
          ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 2, by omega⟩) = 1) ∧
      (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) 3 ∧
      (∀ j : Fin 4, (1 / 5 : ℝ) ≠ (![0, 1, 2, 3] : Fin 4 → ℝ) j) ∧
      deriv (deriv (rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) (fun y ↦ y ^ 2))) (1 / 5) < 0 ∧
      ¬ IsConvexityPreservingOn (fun f t ↦ rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) f t)
        (![0, 1, 2, 3] : Fin 4 → ℝ) (Ioo 0 3) := by
  have hx : StrictMono (![0, 1, 2, 3] : Fin 4 → ℝ) :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdiv2 : ∀ (j : ℕ) (hj : j + 2 ≤ 3),
      divDiff2 (fun y : ℝ ↦ y ^ 2) ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j, by omega⟩)
        ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 1, by omega⟩)
        ((![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j + 2, by omega⟩) = 1 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [divDiff2_def, divDiff1_def]
  have ht_mem : (1 / 5 : ℝ) ∈ Ioo (0 : ℝ) 3 := by norm_num
  have ht_ne : ∀ j : Fin 4, (1 / 5 : ℝ) ≠ (![0, 1, 2, 3] : Fin 4 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hderiv2_neg :
      deriv (deriv (rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) (fun y ↦ y ^ 2))) (1 / 5) < 0 := by
    have hformula : deriv (deriv (rthQuasiInterp c ![0, 1, 2, 3] (fun y ↦ y ^ 2))) (1 / 5) =
        deriv (deriv (rthBasis c 1)) (1 / 5) + deriv (deriv (rthBasis c 2)) (1 / 5) := by
      rw [deriv_deriv_rthQuasiInterp hc_pos.ne' (by norm_num) ![0, 1, 2, 3] (fun y ↦ y ^ 2)
        (1 / 5), Fin.sum_univ_two]
      norm_num [divDiff2_def, divDiff1_def]; ring
    have h1_lt : c * rthInflectionRoot < |(1 / 5 : ℝ) - 1| := by
      rw [show |(1 / 5 : ℝ) - 1| = 4 / 5 by norm_num]; nlinarith [rthInflectionRoot_bounds.2]
    have h2_lt : c * rthInflectionRoot < |(1 / 5 : ℝ) - 2| := by
      rw [show |(1 / 5 : ℝ) - 2| = 9 / 5 by norm_num]; nlinarith [rthInflectionRoot_bounds.2]
    linarith [deriv_deriv_rthBasis_neg_of_lt hc_pos h1_lt,
      deriv_deriv_rthBasis_neg_of_lt hc_pos h2_lt]
  refine ⟨hx, contDiff_id.pow 2, hdiv2, ht_mem, ht_ne, hderiv2_neg, fun hcp ↦ ?_⟩
  linarith [(isConvexityPreservingOn_iff.mp hcp (fun y ↦ y ^ 2)).1
    (fun j hj ↦ by linarith [hdiv2 j hj]) (1 / 5) ht_mem]

private lemma tanh_eq_exp_div_exp_priv (u : ℝ) :
    Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity)]
  have hmul : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hmul]; linear_combination -2 * Real.exp u * hinv

private lemma hasDerivAt_tanh_priv (u : ℝ) : HasDerivAt Real.tanh (1 - (Real.tanh u) ^ 2) u := by
  have h := (Real.hasDerivAt_sinh u).fun_div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [show (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh from
    funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm] at h
  refine h.congr_deriv ?_
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]

private lemma one_sub_tanh_sq_pos_priv (u : ℝ) : 0 < 1 - (Real.tanh u) ^ 2 := by
  have hc : (Real.cosh u) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, show 1 - (Real.sinh u) ^ 2 / (Real.cosh u) ^ 2 =
    1 / (Real.cosh u) ^ 2 by field_simp [hc]; exact Real.cosh_sq_sub_sinh_sq u]
  positivity

private lemma strictMono_tanh_priv : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_tanh_priv u).deriv]; exact one_sub_tanh_sq_pos_priv u

private lemma exp_two_and_tanh_one_bounds_priv :
    (7 : ℝ) < Real.exp 2 ∧ 3 / 4 < Real.tanh 1 ∧ Real.tanh 1 < 7 / 9 := by
  have hgt : (7 : ℝ) < Real.exp 2 := lt_of_lt_of_le
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  have hhalf : Real.exp (1 / 2 : ℝ) < 33 / 20 :=
    (Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 5) (by decide)).trans_lt
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hpow : Real.exp 2 = Real.exp (1 / 2 : ℝ) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (33 / 20 : ℝ) ^ 2 := by
    nlinarith [(Real.exp_pos (1 / 2 : ℝ)).le]
  have hlt : Real.exp 2 < 8 := by rw [hpow]; nlinarith [sq_nonneg (Real.exp (1 / 2 : ℝ))]
  have hd : 0 < Real.exp 2 + 1 := by positivity
  rw [tanh_eq_exp_div_exp_priv, mul_one]
  exact ⟨hgt, (lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

private lemma abs_rthSlopeProfile_le_five (u : ℝ) :
    |Real.tanh u + u * (1 - (Real.tanh u) ^ 2)| ≤ 5 := by
  have hd : 0 < Real.exp (2 * u) + 1 := by positivity
  have ht_abs : |Real.tanh u| ≤ 1 := by
    rw [tanh_eq_exp_div_exp_priv, abs_le]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith [Real.exp_pos (2 * u)]),
      (div_le_iff₀ hd).mpr (by linarith [Real.exp_pos (2 * u)])⟩
  have hprod : |u| * Real.exp (-|u|) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |u|] : |u| ≤ Real.exp |u|)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have htail : |u * (1 - (Real.tanh u) ^ 2)| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_pos_priv u).le]
    linarith [mul_le_mul_of_nonneg_left (one_sub_tanh_sq_le_four_exp u) (abs_nonneg u)]
  exact (abs_add_le _ _).trans (by linarith)

/-- Strengthened interior smooth counterexample showing that for any $c \in (0, 1 / 2]$, on
strictly increasing uniform nodes $x = ![0, 1, 2, 3]$ and for the bounded, globally smooth,
strictly increasing function $f(y) = \tanh(4 y)$ ($C^\infty$ on $\mathbb{R}$, `StrictMono f`,
$f'(y) > 0$ everywhere, and all adjacent first divided differences strictly positive), at the
interior non-node point $1 + c \in (0, 3) \setminus \{0, 1, 2, 3\}$ we have
$(\mathcal{L}_{RTH} f)'(1 + c) < 0$; consequently `rthQuasiInterp c ![0, 1, 2, 3]` is not
monotonicity-preserving even on the open interval $(0, 3)$. -/
theorem counterexample_rthQuasiInterp_smooth_strictMono_deriv_neg_small_c
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) :
    StrictMono (![0, 1, 2, 3] : Fin 4 → ℝ) ∧
      ContDiff ℝ ⊤ (fun y : ℝ ↦ Real.tanh (4 * y)) ∧
      StrictMono (fun y : ℝ ↦ Real.tanh (4 * y)) ∧
      (∀ y : ℝ, 0 < deriv (fun s : ℝ ↦ Real.tanh (4 * s)) y) ∧
      (∀ j : Fin 3,
        0 < divDiff1 (fun y : ℝ ↦ Real.tanh (4 * y))
          ((![0, 1, 2, 3] : Fin 4 → ℝ) j.castSucc)
          ((![0, 1, 2, 3] : Fin 4 → ℝ) j.succ)) ∧
      1 + c ∈ Ioo (0 : ℝ) 3 ∧
      (∀ j : Fin 4, 1 + c ≠ (![0, 1, 2, 3] : Fin 4 → ℝ) j) ∧
      deriv (rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) (fun y ↦ Real.tanh (4 * y)))
        (1 + c) < 0 ∧
      ¬ IsMonotonicityPreservingOn (fun g t ↦ rthQuasiInterp c (![0, 1, 2, 3] : Fin 4 → ℝ) g t)
        (![0, 1, 2, 3] : Fin 4 → ℝ) (Ioo 0 3) := by
  let x : Fin 4 → ℝ := ![0, 1, 2, 3]
  let f : ℝ → ℝ := fun y ↦ Real.tanh (4 * y)
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x]
  have htanh_cd : ContDiff ℝ ⊤ Real.tanh := by
    rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun s ↦ (Real.cosh_pos s).ne'
  have hf_cd : ContDiff ℝ ⊤ f := htanh_cd.comp (contDiff_const.mul contDiff_id)
  have hf_hasDeriv : ∀ y : ℝ, HasDerivAt f (4 * (1 - (Real.tanh (4 * y)) ^ 2)) y := fun y ↦
    ((hasDerivAt_tanh_priv (4 * y)).comp y
      (((hasDerivAt_id' y).const_mul 4).congr_deriv (mul_one 4))).congr_deriv (mul_comm _ 4)
  have hf_deriv_pos : ∀ y : ℝ, 0 < deriv f y := fun y ↦ by
    rw [(hf_hasDeriv y).deriv]; exact mul_pos (by norm_num) (one_sub_tanh_sq_pos_priv (4 * y))
  have hf_mono : StrictMono f := strictMono_of_deriv_pos hf_deriv_pos
  have hdiv1_pos : ∀ j : Fin 3, 0 < divDiff1 f (x j.castSucc) (x j.succ) := fun j ↦ by
    rw [divDiff1_def]
    exact div_pos (sub_pos.mpr (hf_mono (hx j.castSucc_lt_succ)))
      (sub_pos.mpr (hx j.castSucc_lt_succ))
  have ht_mem : 1 + c ∈ Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have ht_ne : ∀ j : Fin 4, 1 + c ≠ x j := fun j ↦ by fin_cases j <;> dsimp [x] <;> linarith
  have hderiv_neg : deriv (rthQuasiInterp c x f) (1 + c) < 0 := by
    let ψ : ℝ → ℝ := fun u ↦ Real.tanh u + u * (1 - (Real.tanh u) ^ 2)
    have hws := deriv_wuSchabackQuasiInterp_eq_divDiff1_sum (hasDerivAt_rthApprox hc_pos.ne')
      (by norm_num : 2 ≤ 3) hx f (1 + c)
    rw [show wuSchabackQuasiInterp (rthApprox c) x f = rthQuasiInterp c x f from
      funext fun s ↦ (rthQuasiInterp_def c x f s).symm] at hws
    set u₂ : ℝ := (c - 1) / c
    have hexp_sum : deriv (rthQuasiInterp c x f) (1 + c) =
        (1 / 2) * (1 - ψ 1) * divDiff1 f 0 1 + (1 / 2) * (1 + ψ u₂) * divDiff1 f 2 3 +
          (1 / 2) * ((ψ 1 - ψ u₂) * divDiff1 f 1 2) := by
      rw [hws, Fin.sum_univ_one]
      have hx_vals : x 0 = 0 ∧ x ⟨1, by omega⟩ = 1 ∧ x ⟨3 - 1, by omega⟩ = 2 ∧
          x (Fin.last 3) = 3 ∧ x ⟨(0 : Fin (3 - 2)) + 1, by omega⟩ = 1 ∧
          x ⟨(0 : Fin (3 - 2)) + 2, by omega⟩ = 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hx_vals.1, hx_vals.2.1, hx_vals.2.2.1, hx_vals.2.2.2.1, hx_vals.2.2.2.2.1,
        hx_vals.2.2.2.2.2]
      have hc1 : (1 + c - 1) / c = 1 := by rw [add_sub_cancel_left, div_self hc_pos.ne']
      have hc2 : (1 + c - 2) / c = u₂ := by dsimp [u₂]; ring
      dsimp [ψ]; rw [hc1, hc2]
    obtain ⟨he2, ht1_gt, ht1_lt⟩ := exp_two_and_tanh_one_bounds_priv
    have h1_sub_ψ1 : 1 - ψ 1 < -1 / 6 := by
      rw [show 1 - ψ 1 = -(Real.tanh 1 * (1 - Real.tanh 1)) by dsimp [ψ]; ring]; nlinarith
    have hd01_gt : 3 / 4 < divDiff1 f 0 1 := by
      rw [show divDiff1 f 0 1 = Real.tanh 4 by rw [divDiff1_def]; dsimp [f]; simp [Real.tanh_zero]]
      exact ht1_gt.trans (strictMono_tanh_priv (by norm_num : (1 : ℝ) < 4))
    have hexp8 : (2401 : ℝ) < Real.exp 8 := by
      have hsq : (49 : ℝ) < Real.exp 2 ^ 2 := by nlinarith
      rw [show Real.exp 8 = Real.exp 2 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
    have h1_sub_t4 : 1 - Real.tanh 4 < 1 / 1000 := by
      rw [tanh_eq_exp_div_exp_priv, show (2 : ℝ) * 4 = 8 by norm_num]
      have hd : 0 < Real.exp 8 + 1 := by positivity
      rw [show 1 - (Real.exp 8 - 1) / (Real.exp 8 + 1) = 2 / (Real.exp 8 + 1) by
        field_simp [hd.ne']; ring, div_lt_iff₀ hd]
      linarith
    have ht_lt_one : ∀ v : ℝ, Real.tanh v < 1 := fun v ↦ by
      rw [tanh_eq_exp_div_exp_priv, div_lt_one (by positivity)]; linarith [Real.exp_pos (2 * v)]
    have hd12_pos : 0 < divDiff1 f 1 2 := hdiv1_pos 1
    have hd12_lt : divDiff1 f 1 2 < 1 / 1000 := by
      have hd12 : divDiff1 f 1 2 = Real.tanh 8 - Real.tanh 4 := by
        rw [divDiff1_def]; dsimp [f]; norm_num
      linarith [ht_lt_one 8]
    have hd23_pos : 0 < divDiff1 f 2 3 := hdiv1_pos 2
    have hd23_lt : divDiff1 f 2 3 < 1 / 1000 := by
      have hd23 : divDiff1 f 2 3 = Real.tanh 12 - Real.tanh 8 := by
        rw [divDiff1_def]; dsimp [f]; norm_num
      linarith [ht_lt_one 12, strictMono_tanh_priv (by norm_num : (4 : ℝ) < 8)]
    have hb1 : -5 ≤ ψ 1 ∧ ψ 1 ≤ 5 := abs_le.mp (abs_rthSlopeProfile_le_five 1)
    have hbu : -5 ≤ ψ u₂ ∧ ψ u₂ ≤ 5 := abs_le.mp (abs_rthSlopeProfile_le_five u₂)
    have hterm1 : (1 / 2) * (1 - ψ 1) * divDiff1 f 0 1 < -1 / 16 := by nlinarith
    have hterm2 : (1 / 2) * (1 + ψ u₂) * divDiff1 f 2 3 ≤ 3 / 1000 := by nlinarith
    have hterm3 : (1 / 2) * ((ψ 1 - ψ u₂) * divDiff1 f 1 2) ≤ 5 / 1000 := by nlinarith
    rw [hexp_sum]; linarith
  refine ⟨hx, hf_cd, hf_mono, hf_deriv_pos, hdiv1_pos, ht_mem, ht_ne, hderiv_neg, fun hmp ↦ ?_⟩
  linarith [(isMonotonicityPreservingOn_iff.mp hmp f).1 (fun j ↦ (hdiv1_pos j).le) (1 + c) ht_mem]

/-! ### 5. Exact Repaired Shape-Preservation Theorems for $\mathcal{L}_{RTH}$ -/

/-- Exact affine/linearity preservation of `rthQuasiInterp`: whenever all second-order divided
differences $f[x_j, x_{j+1}, x_{j+2}]$ vanish, $((\mathcal{L}_{RTH} f)'')(t) = 0$ on all of
$\mathbb{R}$ for every $c \ne 0$. -/
theorem deriv_deriv_rthQuasiInterp_eq_zero_of_divDiff2_eq_zero {c : ℝ} (hc : c ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ (j : ℕ) (hj : j + 2 ≤ n),
      divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) = 0)
    (t : ℝ) :
    deriv (deriv (rthQuasiInterp c x f)) t = 0 := by
  rw [deriv_deriv_rthQuasiInterp hc hn x f t]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [hf i (by omega)]; ring

/-- Repaired convexity preservation for `rthQuasiInterp c x` on $[x_0, x_n]$: whenever $c > 0$,
$n \ge 1$, `StrictMono x`, and the node span satisfies $x_n - x_0 \le c \xi$, every term
$\phi''_{j+1}(t)$ is nonnegative on $[x_0, x_n]$, so `IsConvexityPreservingOn` holds on
$[x_0, x_n]$. -/
theorem isConvexityPreservingOn_rthQuasiInterp_of_span_le {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hspan : x (Fin.last n) - x 0 ≤ c * rthInflectionRoot) :
    IsConvexityPreservingOn (fun f t ↦ rthQuasiInterp c x f t) x (Icc (x 0) (x (Fin.last n))) := by
  rw [isConvexityPreservingOn_iff]
  intro f
  have h2_nn : ∀ t ∈ Icc (x 0) (x (Fin.last n)), ∀ i : Fin (n - 1),
      0 ≤ deriv (deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩))) t := fun t ht i ↦ by
    rw [deriv_deriv_rthBasis_nonneg_iff hc, mem_Icc]
    have h0 : x 0 ≤ x ⟨(i : ℕ) + 1, by omega⟩ := hx.monotone (Fin.zero_le _)
    have hn_le : x ⟨(i : ℕ) + 1, by omega⟩ ≤ x (Fin.last n) := hx.monotone (Fin.le_last _)
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨fun hf t ht ↦ ?_, fun hf t ht ↦ ?_, fun hf t _ ↦
      deriv_deriv_rthQuasiInterp_eq_zero_of_divDiff2_eq_zero hc.ne' hn x f hf t⟩
  · rw [deriv_deriv_rthQuasiInterp hc.ne' hn x f t]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hsi : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    exact mul_nonneg (mul_nonneg (hf i (by omega)) hsi.le) (h2_nn t ht i)
  · rw [deriv_deriv_rthQuasiInterp hc.ne' hn x f t]
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun i _ ↦ ?_)
    have hsi : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hf i (by omega)) hsi.le) (h2_nn t ht i)

/-- Summation-by-parts identity for `deriv (rthQuasiInterp c x f) t` for $n \ge 2$ and
$c \ne 0$. -/
theorem deriv_rthQuasiInterp_eq_divDiff1_sum {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    deriv (rthQuasiInterp c x f) t =
      (1 / 2) * (1 - deriv (rthBasis c (x ⟨1, by omega⟩)) t) *
          divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * (1 + deriv (rthBasis c (x ⟨n - 1, by omega⟩)) t) *
          divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) +
        (1 / 2) * ∑ j : Fin (n - 2),
          (deriv (rthBasis c (x ⟨(j : ℕ) + 1, by omega⟩)) t -
              deriv (rthBasis c (x ⟨(j : ℕ) + 2, by omega⟩)) t) *
            divDiff1 f (x ⟨(j : ℕ) + 1, by omega⟩) (x ⟨(j : ℕ) + 2, by omega⟩) := by
  have h := deriv_wuSchabackQuasiInterp_eq_divDiff1_sum (hasDerivAt_rthApprox hc) hn hx f t
  have hfn : wuSchabackQuasiInterp (rthApprox c) x f = rthQuasiInterp c x f := by
    ext s; exact (rthQuasiInterp_def c x f s).symm
  rw [hfn] at h
  have hdb : ∀ y : ℝ, Real.tanh ((t - y) / c) + ((t - y) / c) *
      (1 - (Real.tanh ((t - y) / c)) ^ 2) = deriv (rthBasis c y) t := fun y ↦
    (deriv_rthBasis hc y t).symm
  simpa only [hdb] using h

private lemma deriv_rthBasis_antitone_center {c : ℝ} (hc : 0 < c) {t y₁ y₂ : ℝ}
    (hy₁ : t - y₁ ∈ Icc (-c * rthInflectionRoot) (c * rthInflectionRoot))
    (hy₂ : t - y₂ ∈ Icc (-c * rthInflectionRoot) (c * rthInflectionRoot)) (hle : y₁ ≤ y₂) :
    deriv (rthBasis c y₂) t ≤ deriv (rthBasis c y₁) t := by
  have hr : ∀ y : ℝ, deriv (rthBasis c y) t = deriv (rthBasis c 0) (t - y) := fun y ↦ by
    rw [deriv_rthBasis hc.ne' y t, deriv_rthBasis hc.ne' 0 (t - y), sub_zero]
  rw [hr y₁, hr y₂]
  have hmono := (strictMonoOn_deriv_rthBasis hc 0).monotoneOn
  simp only [zero_sub, zero_add] at hmono
  have hy₁' : t - y₁ ∈ Icc (-(c * rthInflectionRoot)) (c * rthInflectionRoot) := by
    simpa [neg_mul] using hy₁
  have hy₂' : t - y₂ ∈ Icc (-(c * rthInflectionRoot)) (c * rthInflectionRoot) := by
    simpa [neg_mul] using hy₂
  exact hmono hy₂' hy₁' (sub_le_sub_left hle t)

/-- Repaired monotonicity preservation for `rthQuasiInterp c x` on $[x_0, x_n]$: whenever $c > 0$,
$n \ge 1$, `StrictMono x`, and $x_n - x_0 \le c t^*$, both the boundary unit-slope condition
$|\phi'_j(t)| \le 1$ and interior inflection monotonicity hold throughout $[x_0, x_n]$, so
`IsMonotonicityPreservingOn` holds on $[x_0, x_n]$. -/
theorem isMonotonicityPreservingOn_rthQuasiInterp_of_span_le {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    (hspan : x (Fin.last n) - x 0 ≤ c * rthSlopeCritRoot) :
    IsMonotonicityPreservingOn (fun f t ↦ rthQuasiInterp c x f t) x
      (Icc (x 0) (x (Fin.last n))) := by
  rw [isMonotonicityPreservingOn_iff]
  intro f
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hderiv : ∀ t : ℝ, deriv (rthQuasiInterp c x f) t = divDiff1 f (x 0) (x 1) := fun t ↦ by
      rw [deriv_rthQuasiInterp hc.ne' le_rfl x f t]
      simp [Fin.last]; ring
    refine ⟨fun hf t _ ↦ ?_, fun hf t _ ↦ ?_⟩
    · rw [hderiv t]; simpa [Fin.castSucc_zero] using hf 0
    · rw [hderiv t]; simpa [Fin.castSucc_zero] using hf 0
  · have hspan_xi : x (Fin.last n) - x 0 ≤ c * rthInflectionRoot :=
      hspan.trans (mul_le_mul_of_nonneg_left rthSlopeCritRoot_lt_rthInflectionRoot.le hc.le)
    have hw_crit : ∀ t ∈ Icc (x 0) (x (Fin.last n)), ∀ k : Fin (n + 1),
        |deriv (rthBasis c (x k)) t| ≤ 1 := fun t ht k ↦ by
      rw [abs_deriv_rthBasis_le_one_iff hc, mem_Icc]
      have hk0 : x 0 ≤ x k := hx.monotone (Fin.zero_le k)
      have hkn : x k ≤ x (Fin.last n) := hx.monotone (Fin.le_last k)
      constructor <;> linarith [ht.1, ht.2]
    have hw_mid : ∀ t ∈ Icc (x 0) (x (Fin.last n)), ∀ j : Fin (n - 2),
        0 ≤ deriv (rthBasis c (x ⟨(j : ℕ) + 1, by omega⟩)) t -
          deriv (rthBasis c (x ⟨(j : ℕ) + 2, by omega⟩)) t := fun t ht j ↦ by
      have hmem : ∀ k : Fin (n + 1),
          t - x k ∈ Icc (-c * rthInflectionRoot) (c * rthInflectionRoot) := fun k ↦ by
        have hk0 : x 0 ≤ x k := hx.monotone (Fin.zero_le k)
        have hkn : x k ≤ x (Fin.last n) := hx.monotone (Fin.le_last k)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact sub_nonneg.mpr (deriv_rthBasis_antitone_center hc (hmem _) (hmem _)
        (hx (Fin.lt_def.mpr (by dsimp; omega))).le)
    refine ⟨fun hf t ht ↦ ?_, fun hf t ht ↦ ?_⟩
    · rw [deriv_rthQuasiInterp_eq_divDiff1_sum hc.ne' hn2 hx f t]
      have hb0 := abs_le.mp (hw_crit t ht ⟨1, by omega⟩)
      have hbn := abs_le.mp (hw_crit t ht ⟨n - 1, by omega⟩)
      have h0 : 0 ≤ divDiff1 f (x 0) (x ⟨1, by omega⟩) := hf ⟨0, by omega⟩
      have hlast : 0 ≤ divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) := by
        have hlast_eq : x (Fin.last n) = x (⟨n - 1, by omega⟩ : Fin n).succ := by
          congr 1; ext; simp [Fin.last]; omega
        rw [hlast_eq]
        exact hf ⟨n - 1, by omega⟩
      exact add_nonneg (add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (by linarith) hlast))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hw_mid t ht j) (hf ⟨(j : ℕ) + 1, by omega⟩)))
    · rw [deriv_rthQuasiInterp_eq_divDiff1_sum hc.ne' hn2 hx f t]
      have hb0 := abs_le.mp (hw_crit t ht ⟨1, by omega⟩)
      have hbn := abs_le.mp (hw_crit t ht ⟨n - 1, by omega⟩)
      have h0 : divDiff1 f (x 0) (x ⟨1, by omega⟩) ≤ 0 := hf ⟨0, by omega⟩
      have hlast : divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) ≤ 0 := by
        have hlast_eq : x (Fin.last n) = x (⟨n - 1, by omega⟩ : Fin n).succ := by
          congr 1; ext; simp [Fin.last]; omega
        rw [hlast_eq]
        exact hf ⟨n - 1, by omega⟩
      exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlast))
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hw_mid t ht j) (hf ⟨(j : ℕ) + 1, by omega⟩)))

/-! ### 6. Pointwise Derivative Convergence and Asymptotic Monotonicity as $c \to 0^+$ -/

private lemma tendsto_deriv_rthBasis_nhdsGT_zero_of_lt {x₀ t : ℝ} (ht : t < x₀) :
    Tendsto (fun c : ℝ ↦ deriv (rthBasis c x₀) t) (𝓝[>] 0) (𝓝 (-1)) := by
  have hneg : t - x₀ < 0 := sub_neg.mpr ht
  have h1 : Tendsto (fun c : ℝ ↦ Real.tanh ((t - x₀) / c)) (𝓝[>] 0) (𝓝 (-1)) :=
    tendsto_tanh_div_nhdsGT_zero_of_neg hneg
  have h2 : Tendsto (fun c : ℝ ↦ ((t - x₀) / c) * (1 - (Real.tanh ((t - x₀) / c)) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hpos : 0 < x₀ - t := sub_pos.mpr ht
    have hdiv : Tendsto (fun c : ℝ ↦ (x₀ - t) / c) (𝓝[>] 0) atTop :=
      (Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero).congr fun c ↦
        (div_eq_mul_inv _ c).symm
    have hlim : Tendsto (fun c : ℝ ↦ ((x₀ - t) / c) * (1 - (Real.tanh ((x₀ - t) / c)) ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      have hu : Tendsto (fun u : ℝ ↦ u * (1 - (Real.tanh u) ^ 2)) atTop (𝓝 0) := by
        have hp1 : Tendsto (fun u : ℝ ↦ 4 * (u * Real.exp (-u))) atTop (𝓝 (4 * 0)) :=
          tendsto_const_nhds.mul (by simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
        rw [mul_zero] at hp1
        refine squeeze_zero' ?_ ?_ hp1
        · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
          refine mul_nonneg hu ?_
          rw [Real.tanh_eq_sinh_div_cosh, div_pow]
          have hc_pos : 0 < (Real.cosh u) ^ 2 := pow_pos (Real.cosh_pos u) 2
          rw [one_sub_div hc_pos.ne', Real.cosh_sq_sub_sinh_sq]; positivity
        · filter_upwards [Ici_mem_atTop (0 : ℝ)] with u hu
          have hsech : 1 - (Real.tanh u) ^ 2 ≤ 4 * Real.exp (-u) := by
            simpa [abs_of_nonneg hu] using one_sub_tanh_sq_le_four_exp u
          have hm : u * (1 - (Real.tanh u) ^ 2) ≤ u * (4 * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left hsech hu
          linarith
      exact hu.comp hdiv
    have hlim_neg := (by simpa using hlim.neg :
      Tendsto (fun c : ℝ ↦ -(((x₀ - t) / c) * (1 - (Real.tanh ((x₀ - t) / c)) ^ 2)))
        (𝓝[>] 0) (𝓝 0))
    refine hlim_neg.congr fun c ↦ ?_
    rw [show (x₀ - t) / c = -((t - x₀) / c) by ring,
      Real.tanh_eq_sinh_div_cosh (-((t - x₀) / c)), Real.sinh_neg, Real.cosh_neg, neg_div,
      ← Real.tanh_eq_sinh_div_cosh]
    ring
  have h12 : Tendsto (fun c : ℝ ↦ Real.tanh ((t - x₀) / c) +
      ((t - x₀) / c) * (1 - (Real.tanh ((t - x₀) / c)) ^ 2)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using h1.add h2
  refine h12.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact (deriv_rthBasis hc.ne' x₀ t).symm

private lemma tendsto_deriv_rthBasis_nhdsGT_zero_of_gt {x₀ t : ℝ} (ht : x₀ < t) :
    Tendsto (fun c : ℝ ↦ deriv (rthBasis c x₀) t) (𝓝[>] 0) (𝓝 1) := by
  have hodd : ∀ c : ℝ, c ≠ 0 → deriv (rthBasis c x₀) t = -deriv (rthBasis c (-x₀)) (-t) := by
    intro c hc
    rw [deriv_rthBasis hc, deriv_rthBasis hc,
      show (-t - -x₀) / c = -((t - x₀) / c) by ring,
      Real.tanh_eq_sinh_div_cosh (-((t - x₀) / c)), Real.sinh_neg, Real.cosh_neg, neg_div,
      ← Real.tanh_eq_sinh_div_cosh, neg_sq]
    ring
  have hlim := (tendsto_deriv_rthBasis_nhdsGT_zero_of_lt (neg_lt_neg ht)).neg
  rw [neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact (hodd c hc.ne').symm

private lemma sum_sign_diff_fin {M : ℕ} (a : Fin (M + 2) → ℝ) (k : Fin (M + 2)) :
    (∑ i : Fin (M + 1),
        (if (i : ℕ) + 1 ≤ (k : ℕ) then a i.succ - a i.castSucc else -(a i.succ - a i.castSucc))) =
      2 * a k - a 0 - a (Fin.last (M + 1)) := by
  induction M with
  | zero =>
    fin_cases k <;> simp [Fin.last] <;> ring
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    rcases eq_or_lt_of_le (Fin.is_le k) with hk_last | hk_lt
    · have hk_eq : k = Fin.last (M + 2) := Fin.ext hk_last
      subst hk_eq
      have h_ih := ih (a ∘ Fin.castSucc) (Fin.last (M + 1))
      have hcast : (∑ i : Fin (M + 1),
          (if (i.castSucc : ℕ) + 1 ≤ (Fin.last (M + 2) : ℕ) then
            a i.castSucc.succ - a i.castSucc.castSucc
           else -(a i.castSucc.succ - a i.castSucc.castSucc))) =
          ∑ i : Fin (M + 1),
            (if (i : ℕ) + 1 ≤ (Fin.last (M + 1) : ℕ) then
              (a ∘ Fin.castSucc) i.succ - (a ∘ Fin.castSucc) i.castSucc
             else -((a ∘ Fin.castSucc) i.succ - (a ∘ Fin.castSucc) i.castSucc)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i : ℕ) + 1 ≤ M + 1 := i.isLt
        simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_castSucc, Function.comp_apply]
        rw [ite_eq_left (by omega), ite_eq_left hi]
      have htop : ((Fin.last (M + 1) : Fin (M + 2)) : ℕ) + 1 ≤ (Fin.last (M + 2) : ℕ) := by
        simp only [Fin.val_last]; omega
      rw [hcast, h_ih, ite_eq_left htop]
      have h0 : (a ∘ Fin.castSucc) 0 = a 0 := rfl
      have h1 : (a ∘ Fin.castSucc) (Fin.last (M + 1)) = a (Fin.last (M + 1)).castSucc := rfl
      have h2 : (Fin.last (M + 1) : Fin (M + 2)).succ = Fin.last (M + 2) :=
        Fin.succ_last (M + 1)
      rw [h0, h1, h2]
      change _ = 2 * a (Fin.last (M + 2)) - a 0 - a (Fin.last (M + 2))
      ring
    · let k' : Fin (M + 2) := ⟨k, hk_lt⟩
      have hk'_eq : (k' : ℕ) = (k : ℕ) := rfl
      have h_ih := ih (a ∘ Fin.castSucc) k'
      have hcast : (∑ i : Fin (M + 1),
          (if (i.castSucc : ℕ) + 1 ≤ (k : ℕ) then a i.castSucc.succ - a i.castSucc.castSucc
           else -(a i.castSucc.succ - a i.castSucc.castSucc))) =
          ∑ i : Fin (M + 1),
            (if (i : ℕ) + 1 ≤ (k' : ℕ) then
              (a ∘ Fin.castSucc) i.succ - (a ∘ Fin.castSucc) i.castSucc
             else -((a ∘ Fin.castSucc) i.succ - (a ∘ Fin.castSucc) i.castSucc)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_castSucc, hk'_eq, Fin.succ_castSucc, Function.comp_apply]
      have hnot : ¬ (((Fin.last (M + 1) : Fin (M + 2)) : ℕ) + 1 ≤ (k : ℕ)) := by
        simp only [Fin.val_last]; omega
      rw [hcast, h_ih, ite_eq_right hnot]
      have hak : (a ∘ Fin.castSucc) k' = a k := by congr 1
      have ha0 : (a ∘ Fin.castSucc) 0 = a 0 := rfl
      have hal : (a ∘ Fin.castSucc) (Fin.last (M + 1)) = a (Fin.last (M + 1)).castSucc := rfl
      have hs1 : (Fin.last (M + 1)).succ = Fin.last (M + 2) := Fin.succ_last (M + 1)
      rw [hak, ha0, hal, hs1]
      change _ = 2 * a k - a 0 - a (Fin.last (M + 2))
      ring

/-- Pointwise convergence of the first derivative of `rthQuasiInterp c x f` to the piecewise-linear
slope $f[x_k, x_{k+1}]$ on every open node interval $(x_k, x_{k+1})$ as $c \to 0^+$. -/
theorem tendsto_deriv_rthQuasiInterp_nhdsGT_zero_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) {k : Fin n} {t : ℝ}
    (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) :
    Tendsto (fun c : ℝ ↦ deriv (rthQuasiInterp c x f) t) (𝓝[>] 0)
      (𝓝 (divDiff1 f (x k.castSucc) (x k.succ))) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have hconst : ∀ᶠ c in 𝓝[>] 0,
        deriv (rthQuasiInterp c x f) t = divDiff1 f (x 0) (x 1) := by
      filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      rw [deriv_rthQuasiInterp hc.ne' le_rfl x f t]
      simp [Fin.last]; ring
    exact tendsto_const_nhds.congr' (hconst.mono fun c hc ↦ hc.symm)
  · have hlim_i : ∀ i : Fin (n - 1),
        Tendsto (fun c : ℝ ↦ deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) (𝓝[>] 0)
          (𝓝 (if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else -1)) := fun i ↦ by
      split_ifs with hle
      · refine tendsto_deriv_rthBasis_nhdsGT_zero_of_gt ?_
        exact lt_of_le_of_lt (hx.monotone (Fin.le_def.mpr (by simpa using hle))) ht.1
      · refine tendsto_deriv_rthBasis_nhdsGT_zero_of_lt ?_
        have hlt_k : (k : ℕ) + 1 ≤ (i : ℕ) + 1 := by omega
        exact lt_of_lt_of_le ht.2 (hx.monotone (Fin.le_def.mpr (by simpa using hlt_k)))
    have hsum_lim : Tendsto (fun c : ℝ ↦ (1 / 2 : ℝ) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            deriv (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩)) t) +
          (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
          (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n))) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * (∑ i : Fin (n - 1),
          divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
              (if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else -1)) +
          (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
          (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)))) :=
      ((tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hlim_i i))).add tendsto_const_nhds).add tendsto_const_nhds
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 2 := ⟨n - 2, (Nat.sub_add_cancel hn2).symm⟩
    have hval : (1 / 2 : ℝ) * (∑ i : Fin (N + 2 - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else -1)) +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) +
        (1 / 2) * divDiff1 f (x ⟨N + 2 - 1, by omega⟩) (x (Fin.last (N + 2))) =
        divDiff1 f (x k.castSucc) (x k.succ) := by
      let a : Fin (N + 2) → ℝ := fun r ↦ divDiff1 f (x r.castSucc) (x r.succ)
      have hterm : ∀ i : Fin (N + 1),
          divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
              (if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else -1) =
            (if (i : ℕ) + 1 ≤ (k : ℕ) then a i.succ - a i.castSucc
             else -(a i.succ - a i.castSucc)) := fun i ↦ by
        have hlt : x ⟨i, by omega⟩ < x ⟨(i : ℕ) + 2, by omega⟩ :=
          hx (Fin.lt_def.mpr (by dsimp; omega))
        rw [divDiff2_mul_sub f (x ⟨(i : ℕ) + 1, by omega⟩) hlt.ne]
        have ha1 : divDiff1 f (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) =
            a i.succ := rfl
        have ha0 : divDiff1 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) =
            a i.castSucc := rfl
        rw [ha1, ha0]
        split_ifs <;> ring
      have hsum_eq : (∑ i : Fin (N + 2 - 1),
          divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
              (if (i : ℕ) + 1 ≤ (k : ℕ) then 1 else -1)) =
          ∑ i : Fin (N + 1),
            (if (i : ℕ) + 1 ≤ (k : ℕ) then a i.succ - a i.castSucc
             else -(a i.succ - a i.castSucc)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      rw [hsum_eq, sum_sign_diff_fin a k]
      have ha0 : divDiff1 f (x 0) (x ⟨1, by omega⟩) = a 0 := rfl
      have halast : divDiff1 f (x ⟨N + 2 - 1, by omega⟩) (x (Fin.last (N + 2))) =
          a (Fin.last (N + 1)) := by congr 1
      have hak : divDiff1 f (x k.castSucc) (x k.succ) = a k := rfl
      rw [ha0, halast, hak]; ring
    rw [hval] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    exact (deriv_rthQuasiInterp hc.ne' hn x f t).symm

/-- Asymptotic positive monotonicity at interior points: if $f[x_k, x_{k+1}] > 0$ and
$t \in (x_k, x_{k+1})$, then $((\mathcal{L}_{RTH} f)')(t) > 0$ for all sufficiently small
$c > 0$. -/
theorem eventually_deriv_rthQuasiInterp_pos_of_divDiff1_pos {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) {k : Fin n} {t : ℝ}
    (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) (hpos : 0 < divDiff1 f (x k.castSucc) (x k.succ)) :
    ∀ᶠ c in 𝓝[>] 0, 0 < deriv (rthQuasiInterp c x f) t :=
  (tendsto_deriv_rthQuasiInterp_nhdsGT_zero_of_mem_Ioo hn hx f ht).eventually (lt_mem_nhds hpos)

/-- Asymptotic negative monotonicity at interior points: if $f[x_k, x_{k+1}] < 0$ and
$t \in (x_k, x_{k+1})$, then $((\mathcal{L}_{RTH} f)')(t) < 0$ for all sufficiently small
$c > 0$. -/
theorem eventually_deriv_rthQuasiInterp_neg_of_divDiff1_neg {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) {k : Fin n} {t : ℝ}
    (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) (hneg : divDiff1 f (x k.castSucc) (x k.succ) < 0) :
    ∀ᶠ c in 𝓝[>] 0, deriv (rthQuasiInterp c x f) t < 0 :=
  (tendsto_deriv_rthQuasiInterp_nhdsGT_zero_of_mem_Ioo hn hx f ht).eventually (gt_mem_nhds hneg)

end Papers.arxiv_2106_05714
