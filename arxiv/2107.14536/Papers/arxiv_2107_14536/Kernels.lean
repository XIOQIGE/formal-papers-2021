module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.FreemanKernel

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fejér–Sinc Kernels, Counting Sandwiches, and Watt's Fractional-Difference Lemma

Analytic kernel identities and fractional-difference mean-value bounds for Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`
(re-exporting `Papers.«arxiv-2107.14536».FreemanKernel`):

1. **Fejér–sinc and tent Fourier pair**: integrability of `fejerSincKernel`, `scaledFejerKernel`,
   and `tentKernel`, Jordan's lower bound $4 / \pi^2 \le K(\alpha)$ on $|\alpha| \le 1/2$ (strict
   on $|\alpha| < 1/2$), and the reciprocal Fourier identities between `fejerSincKernel` /
   `scaledFejerKernel` and `tentKernel`.
2. **Diophantine box-count sandwiches and arc dissection**: exact Fourier box-sum expansion
   `integral_prod_fracExpSum_mul_kernel`, homogeneous and inhomogeneous counting sandwiches
   `diophantineBoxCount_sandwiched` and `inhomogBoxCount_sandwiched`, and full-line arc dissection
   `integral_eq_add_majorArc_minorArcs_trivialArcs`.
3. **Watt's fractional-difference mean-value lemma**: upper bound `pairFracDiffCount_le_integral`
   for paired lattice sets and two-sided comparison `fracDiffCount_le_integral` and
   `integral_le_fracDiffCount` between $V_t(I_1, I_2; \delta)$ and short-interval exponential-sum
   moments.

## Main declarations

- `Papers.«arxiv-2107.14536».integrable_fejerSincKernel`,
  `Papers.«arxiv-2107.14536».integrable_scaledFejerKernel`,
  `Papers.«arxiv-2107.14536».four_div_pi_sq_le_fejerSincKernel`,
  `Papers.«arxiv-2107.14536».four_div_pi_sq_lt_fejerSincKernel`,
  `Papers.«arxiv-2107.14536».fejerSincKernel_fourier`,
  `Papers.«arxiv-2107.14536».tentKernel_fourier`,
  `Papers.«arxiv-2107.14536».scaledFejerKernel_fourier`: Fejér–sinc integrability, Jordan bounds,
  and tent Fourier reciprocity.
- `Papers.«arxiv-2107.14536».integral_prod_fracExpSum_mul_kernel`,
  `Papers.«arxiv-2107.14536».inhomogBoxCount_sandwiched`,
  `Papers.«arxiv-2107.14536».diophantineBoxCount_sandwiched`,
  `Papers.«arxiv-2107.14536».integral_eq_add_majorArc_minorArcs_trivialArcs`: exponential-sum
  integral expansion, Freeman counting sandwiches, and arc-dissection additivity.
- `Papers.«arxiv-2107.14536».pairFracDiffCount_le_integral`,
  `Papers.«arxiv-2107.14536».fracDiffCount_le_integral`,
  `Papers.«arxiv-2107.14536».integral_le_fracDiffCount`: Watt's fractional-difference inequalities.

## Source correspondence

- `main.tex` (`\label{eq2.2.8}`–`\label{eq2.2.11}`,
  `\label{lemma2.3.2}`, `\label{eq2.3.2}`–`\label{eq2.3.3}`, `\label{eq2.8.2}`–`\label{eq2.8.3}`,
  `\label{eq2.9.1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators FourierTransform

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

/-! ### Part 1: Fejér–sinc kernel, tent kernel, and Jordan's inequality -/

/-- Upper bound $\Lambda(x) \le 1$ on `tentKernel`. -/
theorem tentKernel_le_one (x : ℝ) : tentKernel x ≤ 1 := by
  rw [tentKernel_def]; exact max_le zero_le_one (sub_le_self 1 (abs_nonneg x))

/-- Vanishing $\Lambda(x) = 0$ of `tentKernel` for $|x| \ge 1$. -/
theorem tentKernel_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : tentKernel x = 0 := by
  rw [tentKernel_def, max_eq_left (by linarith)]

/-- Evaluation $\Lambda(x) = 1 - |x|$ of `tentKernel` for $|x| \le 1$. -/
theorem tentKernel_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : tentKernel x = 1 - |x| := by
  rw [tentKernel_def, max_eq_right (by linarith)]

/-- Continuity of `tentKernel`. -/
@[fun_prop]
theorem continuous_tentKernel : Continuous tentKernel := by
  rw [funext tentKernel_def]; fun_prop

/-- Integrability of `tentKernel` on $\mathbb{R}$. -/
theorem integrable_tentKernel : Integrable tentKernel := by
  refine continuous_tentKernel.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc fun x hx ↦ ?_)
  exact tentKernel_eq_zero_of_one_le_abs (not_le.mp fun hle ↦ hx (abs_le.mp hle)).le

/-- Continuity of `fejerSincKernel`. -/
@[fun_prop]
theorem continuous_fejerSincKernel : Continuous fejerSincKernel := by
  rw [funext fejerSincKernel_def]; fun_prop

/-- Quadratic tail bound $K(\alpha) \le (\pi^2 \alpha^2)^{-1}$ on `fejerSincKernel` for
$\alpha \ne 0$. -/
theorem fejerSincKernel_le_inv_pi_sq_mul_sq {α : ℝ} (hα : α ≠ 0) :
    fejerSincKernel α ≤ (Real.pi ^ 2 * α ^ 2)⁻¹ := by
  have hpa : Real.pi * α ≠ 0 := mul_ne_zero Real.pi_ne_zero hα
  rw [fejerSincKernel_def, Real.sinc_of_ne_zero hpa, div_pow, ← mul_pow, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
    ((sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _))

/-- Integrability of `fejerSincKernel` on $\mathbb{R}$. -/
theorem integrable_fejerSincKernel : Integrable fejerSincKernel := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    continuous_fejerSincKernel.aestronglyMeasurable (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejerSincKernel_nonneg α)]
  rcases le_or_gt |α| 1 with hα | hα
  · have hsq : α ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
    calc fejerSincKernel α ≤ 1 := fejerSincKernel_le_one α
      _ ≤ 2 * (1 + α ^ 2)⁻¹ := by rw [le_mul_inv_iff₀ (by positivity)]; linarith
  · have hne : α ≠ 0 := fun h0 ↦ by norm_num [h0] at hα
    have hsq : 1 < α ^ 2 := by rwa [one_lt_sq_iff_one_lt_abs]
    have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    calc fejerSincKernel α ≤ (Real.pi ^ 2 * α ^ 2)⁻¹ := fejerSincKernel_le_inv_pi_sq_mul_sq hne
      _ ≤ (α ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_ne_zero hne) (le_mul_of_one_le_left (sq_nonneg _) hpi)
      _ = 2 * (2 * α ^ 2)⁻¹ := by field_simp [hne]
      _ ≤ 2 * (1 + α ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) zero_le_two

/-- Jordan lower bound $4 / \pi^2 \le K(\alpha)$ on `fejerSincKernel` for $|\alpha| \le 1 / 2$. -/
theorem four_div_pi_sq_le_fejerSincKernel {α : ℝ} (hα : |α| ≤ 1 / 2) :
    4 / Real.pi ^ 2 ≤ fejerSincKernel α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs1 : |Real.pi * α| ≤ |Real.pi / 2| := by
    rw [abs_mul, abs_of_pos hpi, abs_of_pos (half_pos hpi)]
    linarith [mul_le_mul_of_nonneg_left hα hpi.le]
  have hsinc : 2 / Real.pi ≤ Real.sinc (Real.pi * α) := by
    rw [← Real.sinc_pi_div_two]
    exact Real.sinc_le_sinc_of_abs_le habs1 (by rw [abs_of_pos (half_pos hpi)]; linarith)
  rw [fejerSincKernel_def, show (4 : ℝ) / Real.pi ^ 2 = (2 / Real.pi) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) hsinc 2

/-- Strict Jordan lower bound $4 / \pi^2 < K(\alpha)$ on `fejerSincKernel` for
$|\alpha| < 1 / 2$. -/
theorem four_div_pi_sq_lt_fejerSincKernel {α : ℝ} (hα : |α| < 1 / 2) :
    4 / Real.pi ^ 2 < fejerSincKernel α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs1 : |Real.pi * α| < |Real.pi / 2| := by
    rw [abs_mul, abs_of_pos hpi, abs_of_pos (half_pos hpi)]
    linarith [mul_lt_mul_of_pos_left hα hpi]
  have hsinc : 2 / Real.pi < Real.sinc (Real.pi * α) := by
    rw [← Real.sinc_pi_div_two]
    exact Real.sinc_lt_sinc_of_abs_lt habs1 (by rw [abs_of_pos (half_pos hpi)]; linarith)
  rw [fejerSincKernel_def, show (4 : ℝ) / Real.pi ^ 2 = (2 / Real.pi) ^ 2 by ring]
  exact pow_lt_pow_left₀ hsinc (by positivity) two_ne_zero

/-- Real Fourier transform of `tentKernel` equals `fejerSincKernel`. -/
theorem realFourier_tentKernel : Real.realFourier tentKernel = fejerSincKernel := by
  ext α
  rw [Real.realFourier_eq_integral_cos integrable_tentKernel α]
  have heven : Function.Even (fun x : ℝ ↦ tentKernel x * Real.cos (2 * Real.pi * x * α)) :=
    fun x ↦ by
      dsimp only
      rw [tentKernel_neg, show 2 * Real.pi * -x * α = -(2 * Real.pi * x * α) by ring, Real.cos_neg]
  have hhalf := Real.integral_Ioi_eq_half_integral_of_even heven
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), tentKernel x * Real.cos (2 * Real.pi * x * α)) =
      ∫ x in (0 : ℝ)..1, (1 - x) * Real.cos (2 * Real.pi * α * x) := by
    have hind : Set.EqOn (fun x : ℝ ↦ tentKernel x * Real.cos (2 * Real.pi * x * α))
        ((Set.Ioc (0 : ℝ) 1).indicator fun x : ℝ ↦ (1 - x) * Real.cos (2 * Real.pi * α * x))
        (Set.Ioi 0) := fun x hx ↦ by
      rcases le_or_gt x 1 with hle | hgt
      · have hmem : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, hle⟩
        have habs : |x| ≤ 1 := by rw [abs_of_pos hx]; exact hle
        simp [hmem, tentKernel_of_abs_le_one habs, abs_of_pos hx, mul_comm, mul_left_comm]
      · have hnot : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt hgt h.2
        have habs : 1 ≤ |x| := by rw [abs_of_pos hx]; exact hgt.le
        simp [hnot, tentKernel_eq_zero_of_one_le_abs habs]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 :=
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
    rw [setIntegral_congr_fun measurableSet_Ioi hind,
      setIntegral_indicator measurableSet_Ioc, hset, ← intervalIntegral.integral_of_le zero_le_one]
  have hfull : (∫ x : ℝ, tentKernel x * Real.cos (2 * Real.pi * x * α)) =
      2 * ∫ x in (0 : ℝ)..1, (1 - x) * Real.cos (2 * Real.pi * α * x) := by linarith
  rw [hfull]
  by_cases hα : α = 0
  · subst hα
    have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) ((1 - x) * Real.cos (2 * Real.pi * 0 * x)) x :=
      fun x _ ↦ by
        convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
        simp
    have hcont0 : IntervalIntegrable
        (fun x : ℝ ↦ (1 - x) * Real.cos (2 * Real.pi * 0 * x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont0, fejerSincKernel_zero]
    norm_num
  · set c : ℝ := 2 * Real.pi * α
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hα
    let F : ℝ → ℝ := fun t ↦ (1 - t) * Real.sin (c * t) / c - Real.cos (c * t) / c ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - x) * Real.cos (c * x)) x := fun x _ ↦ by
      convert ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).mul
        (((hasDerivAt_id' x).const_mul c).sin)).div_const c).sub
        ((((hasDerivAt_id' x).const_mul c).cos).div_const (c ^ 2)) using 1
      simp only [Pi.sub_apply]; field_simp [hc]; ring
    have hcont : IntervalIntegrable (fun x : ℝ ↦ (1 - x) * Real.cos (c * x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [show (fun x : ℝ ↦ (1 - x) * Real.cos (2 * Real.pi * α * x)) =
        fun x : ℝ ↦ (1 - x) * Real.cos (c * x) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hpa : Real.pi * α ≠ 0 := mul_ne_zero Real.pi_ne_zero hα
    rw [fejerSincKernel_def, Real.sinc_of_ne_zero hpa]
    have hcos : Real.cos c = 1 - 2 * Real.sin (Real.pi * α) ^ 2 := by
      rw [show c = 2 * (Real.pi * α) by dsimp [c]; ring, Real.cos_two_mul, Real.cos_sq']; ring
    dsimp [F]
    rw [sub_self, zero_mul, zero_div, zero_sub, mul_zero, Real.sin_zero, mul_zero, zero_div,
      zero_sub, Real.cos_zero, mul_one, hcos]
    dsimp [c]; field_simp [Real.pi_ne_zero, hα]; ring

/-- Real Fourier transform of `fejerSincKernel` equals `tentKernel` by Fourier inversion. -/
theorem realFourier_fejerSincKernel : Real.realFourier fejerSincKernel = tentKernel := by
  rw [← realFourier_tentKernel]
  exact Real.realFourier_realFourier_eq_of_even continuous_tentKernel tentKernel_neg
    integrable_tentKernel (realFourier_tentKernel ▸ integrable_fejerSincKernel)

/-- Complex Fourier transform identity $\int_{\mathbb{R}} e(-x \xi) \Lambda(x)\,dx = K(\xi)$. -/
theorem tentKernel_fourier (ξ : ℝ) :
    ∫ x : ℝ, CircleMethod.stdExp (-x * ξ) * (tentKernel x : ℂ) = (fejerSincKernel ξ : ℂ) := by
  have h := integral_stdExp_mul_of_even tentKernel_neg (-ξ)
  rw [Real.even_realFourier tentKernel_neg ξ, realFourier_tentKernel] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show -x * ξ = -ξ * x by ring]

/-- Complex Fourier transform identity $\int_{\mathbb{R}} K(\alpha) e(\xi \alpha)\,d\alpha =
\Lambda(\xi)$. -/
theorem fejerSincKernel_fourier (ξ : ℝ) :
    ∫ α : ℝ, (fejerSincKernel α : ℂ) * CircleMethod.stdExp (ξ * α) = (tentKernel ξ : ℂ) := by
  simpa only [mul_comm, realFourier_fejerSincKernel] using
    integral_stdExp_mul_of_even fejerSincKernel_neg ξ

/-- Evenness $w_\eta(-x) = w_\eta(x)$ of `scaledFejerKernel`. -/
@[simp, grind =]
theorem scaledFejerKernel_neg (η x : ℝ) : scaledFejerKernel η (-x) = scaledFejerKernel η x := by
  simp [scaledFejerKernel_def, mul_neg]

/-- Nonnegativity $0 \le w_\eta(x)$ of `scaledFejerKernel` for $\eta \ge 0$. -/
theorem scaledFejerKernel_nonneg {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    0 ≤ scaledFejerKernel η x := by
  rw [scaledFejerKernel_def]; exact mul_nonneg hη (fejerSincKernel_nonneg _)

/-- Uniform upper bound $w_\eta(x) \le \eta$ on `scaledFejerKernel` for $\eta \ge 0$. -/
theorem scaledFejerKernel_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    scaledFejerKernel η x ≤ η := by
  rw [scaledFejerKernel_def]; exact mul_le_of_le_one_right hη (fejerSincKernel_le_one _)

/-- Quadratic decay bound $w_\eta(x) \le (\pi^2 \eta x^2)^{-1}$ on `scaledFejerKernel` for
$\eta > 0$ and $x \ne 0$. -/
theorem scaledFejerKernel_le_inv_sq {η x : ℝ} (hη : 0 < η) (hx : x ≠ 0) :
    scaledFejerKernel η x ≤ (Real.pi ^ 2 * η * x ^ 2)⁻¹ := by
  rw [scaledFejerKernel_def]
  calc η * fejerSincKernel (η * x)
      ≤ η * (Real.pi ^ 2 * (η * x) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (fejerSincKernel_le_inv_pi_sq_mul_sq (mul_ne_zero hη.ne' hx))
          hη.le
    _ = (Real.pi ^ 2 * η * x ^ 2)⁻¹ := by field_simp [hη.ne', hx, Real.pi_ne_zero]

/-- Continuity of `scaledFejerKernel η`. -/
@[fun_prop]
theorem continuous_scaledFejerKernel (η : ℝ) : Continuous (scaledFejerKernel η) := by
  rw [funext (scaledFejerKernel_def η)]; fun_prop

/-- Integrability of `scaledFejerKernel η` on $\mathbb{R}$ for every $\eta \in \mathbb{R}$. -/
theorem integrable_scaledFejerKernel (η : ℝ) : Integrable (scaledFejerKernel η) := by
  rw [funext (scaledFejerKernel_def η)]
  by_cases hη : η = 0
  · simp [hη]
  · exact (integrable_fejerSincKernel.comp_mul_left' hη).const_mul η

/-- Real Fourier transform of `scaledFejerKernel η` for $\eta > 0$ equals $x \mapsto
\Lambda(x / \eta)$. -/
theorem realFourier_scaledFejerKernel {η : ℝ} (hη : 0 < η) (x : ℝ) :
    Real.realFourier (scaledFejerKernel η) x = tentKernel (x / η) := by
  rw [Real.realFourier_eq_integral_cos (integrable_scaledFejerKernel η) x]
  have heq : (fun u : ℝ ↦ scaledFejerKernel η u * Real.cos (2 * Real.pi * u * x)) =
      fun u : ℝ ↦ η * (fejerSincKernel (η * u) * Real.cos (2 * Real.pi * (η * u) * (x / η))) := by
    ext u; rw [scaledFejerKernel_def, mul_assoc]; congr 2; congr 1; field_simp [hη.ne']
  rw [heq, integral_const_mul,
    Measure.integral_comp_mul_left (fun v : ℝ ↦ fejerSincKernel v *
      Real.cos (2 * Real.pi * v * (x / η))) η,
    abs_of_pos (inv_pos.mpr hη), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul,
    ← Real.realFourier_eq_integral_cos integrable_fejerSincKernel (x / η),
    realFourier_fejerSincKernel]

/-- Complex Fourier transform identity $\int_{\mathbb{R}} w_\eta(u) e(-x u)\,du =
\Lambda(x / \eta)$ for $\eta > 0$. -/
theorem scaledFejerKernel_fourier {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∫ u : ℝ, (scaledFejerKernel η u : ℂ) * CircleMethod.stdExp (-x * u) =
      (tentKernel (x / η) : ℂ) := by
  have h := integral_stdExp_mul_of_even (scaledFejerKernel_neg η) (-x)
  rw [realFourier_scaledFejerKernel hη (-x), neg_div, tentKernel_neg] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [mul_comm, neg_mul]

/-! ### Part 2: Diophantine box-count sandwiches and arc dissection -/

/-- Fourier identity expanding $\int_{\mathbb{R}} (\prod_{i=1}^s f(\lambda_i \alpha; P))
e(-\alpha L) K(\alpha)\,d\alpha$ for any even integrable real kernel $K$ into the finite box sum of
$\widehat{K}(\mathcal{F}(\mathbf{x}) - L)$. -/
theorem integral_prod_fracExpSum_mul_kernel {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (L P : ℝ)
    {K : ℝ → ℝ} (hK_even : Function.Even K) (hK_int : Integrable K) :
    ∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (K α : ℂ) =
      ((∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊),
        Real.realFourier K (fracPoly θ lam x - L) : ℝ) : ℂ) := by
  set B := Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)
  have hexp : ∀ α : ℝ,
      (∏ i : Fin s, fracExpSum θ P (lam i * α)) * CircleMethod.stdExp (-α * L) * (K α : ℂ) =
        ∑ x ∈ B, CircleMethod.stdExp ((fracPoly θ lam x - L) * α) * (K α : ℂ) := fun α ↦ by
    simp only [fracExpSum_def]
    rw [← Finset.sum_prod_piFinset, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← stdExp_sum, ← CircleMethod.stdExp_add, fracPoly_def]
    congr 2
    rw [sub_mul, Finset.sum_mul,
      Finset.sum_congr rfl (fun i _ ↦ (by ring : lam i * α * (x i : ℝ) ^ θ =
        lam i * (x i : ℝ) ^ θ * α))]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum B fun x _ ↦ ?_,
    Complex.ofReal_sum]
  · exact Finset.sum_congr rfl fun x _ ↦ integral_stdExp_mul_of_even hK_even _
  · exact hK_int.ofReal.bdd_mul (c := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun α ↦ by rw [CircleMethod.norm_stdExp])

/-- Inhomogeneous Diophantine box-count sandwich $R_-(P; L) \le \mathcal{N}_{s, \theta}^\tau(P;
\boldsymbol{\lambda}, L) \le R_+(P; L)$ via `freemanLowerKernel` and `freemanUpperKernel`. -/
theorem inhomogBoxCount_sandwiched {s h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (lam : Fin s → ℝ)
    (L : ℝ) {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (freemanLowerKernel h τ P α : ℂ)).re ≤
      (inhomogBoxCount θ lam L τ P : ℝ) ∧
    (inhomogBoxCount θ lam L τ P : ℝ) ≤
      (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * L) * (freemanUpperKernel h τ P α : ℂ)).re := by
  set B := Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)
  have hcard : (inhomogBoxCount θ lam L τ P : ℝ) =
      ∑ x ∈ B, boxIndicator τ (fracPoly θ lam x - L) := by
    rw [inhomogBoxCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boxIndicator_def]; split_ifs <;> simp
  rw [integral_prod_fracExpSum_mul_kernel θ lam L P (freemanLowerKernel_neg h τ P)
      (integrable_freemanLowerKernel hh hτ hP),
    integral_prod_fracExpSum_mul_kernel θ lam L P (freemanUpperKernel_neg h τ P)
      (integrable_freemanUpperKernel hh hτ hP),
    Complex.ofReal_re, Complex.ofReal_re, hcard]
  refine ⟨Finset.sum_le_sum fun x _ ↦ ?_, Finset.sum_le_sum fun x _ ↦ ?_⟩
  · rw [funext (freemanLowerKernel_def h τ P), ← freemanFourier_def]
    exact (freemanLowerUpperFourier_sandwich hh hτ hP _).1
  · rw [funext (freemanUpperKernel_def h τ P), ← freemanFourier_def]
    exact (freemanLowerUpperFourier_sandwich hh hτ hP _).2.1

/-- Homogeneous Diophantine box-count sandwich $R_-(P) \le \mathcal{N}_{s, \theta}^\tau(P;
\boldsymbol{\lambda}) \le R_+(P)$ via `freemanLowerKernel` and `freemanUpperKernel`. -/
theorem diophantineBoxCount_sandwiched {s h : ℕ} (hh : 1 ≤ h) (θ : ℝ) (lam : Fin s → ℝ)
    {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        (freemanLowerKernel h τ P α : ℂ)).re ≤
      (diophantineBoxCount θ lam τ P : ℝ) ∧
    (diophantineBoxCount θ lam τ P : ℝ) ≤
      (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        (freemanUpperKernel h τ P α : ℂ)).re := by
  simpa only [mul_zero, CircleMethod.stdExp_zero, mul_one, inhomogBoxCount_zero] using
    inhomogBoxCount_sandwiched hh θ lam 0 hτ hP

/-- Dissection of a full-line Bochner integral into `majorArc`, `minorArcs`, and `trivialArcs`
for $\theta \ge 1$ and $P \ge 1$. -/
theorem integral_eq_add_majorArc_minorArcs_trivialArcs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {θ P : ℝ} (hθ : 1 ≤ θ) (hP : 1 ≤ P) {F : ℝ → E} (hF : Integrable F) :
    ∫ α : ℝ, F α =
      (∫ α in majorArc θ P, F α) + (∫ α in minorArcs θ P, F α) +
        (∫ α in trivialArcs θ P, F α) := by
  have hd_le : arcDelta0 θ ≤ 1 / 4 := by
    rw [arcDelta0_def, show (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hθ)
  have hexp_lt : -θ + arcDelta0 θ < arcOmega θ := by linarith [arcOmega_pos θ]
  have hpow_le : P ^ (-θ + arcDelta0 θ) ≤ P ^ (arcOmega θ) :=
    Real.rpow_le_rpow_of_exponent_le hP hexp_lt.le
  have hm_min : MeasurableSet (minorArcs θ P) := by
    rw [minorArcs_def]
    exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have hm_triv : MeasurableSet (trivialArcs θ P) := by
    rw [trivialArcs_def]; exact (isClosed_le continuous_const continuous_abs).measurableSet
  have hdisj1 : Disjoint (majorArc θ P) (minorArcs θ P) :=
    Set.disjoint_left.mpr fun α h1 h2 ↦ by
      rw [majorArc_def, mem_ofPred_eq] at h1; rw [minorArcs_def, mem_ofPred_eq] at h2
      exact not_lt_of_ge h2.1 h1
  have hdisj2 : Disjoint (majorArc θ P ∪ minorArcs θ P) (trivialArcs θ P) :=
    Set.disjoint_left.mpr fun α h12 h3 ↦ by
      rw [trivialArcs_def, mem_ofPred_eq] at h3
      rcases h12 with h1 | h2
      · rw [majorArc_def, mem_ofPred_eq] at h1; exact not_lt_of_ge (hpow_le.trans h3) h1
      · rw [minorArcs_def, mem_ofPred_eq] at h2; exact not_lt_of_ge h3 h2.2
  rw [← setIntegral_univ, ← majorArc_union_minorArcs_union_trivialArcs θ P,
    setIntegral_union hdisj2 hm_triv hF.integrableOn hF.integrableOn,
    setIntegral_union hdisj1 hm_min hF.integrableOn hF.integrableOn]

/-! ### Part 3: Watt's fractional-difference mean-value lemma -/

private noncomputable def wattPhase {t : ℕ} (θ : ℝ)
    (q : (ℤ × ℤ) × ((Fin (t - 1) → ℤ) × (Fin (t - 1) → ℤ))) : ℝ :=
  (q.1.1 : ℝ) ^ θ - (q.1.2 : ℝ) ^ θ +
    ∑ i : Fin (t - 1), ((q.2.1 i : ℝ) ^ θ - (q.2.2 i : ℝ) ^ θ)

private lemma sum_stdExp_wattPhase {t : ℕ} (θ : ℝ) (S : Finset (ℤ × ℤ)) (I₂ : Finset ℤ)
    (α : ℝ) :
    (∑ q ∈ S ×ˢ ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
        (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂)),
      CircleMethod.stdExp (α * wattPhase θ q)) =
      pairFracExpSum θ S α * (setFracExpSum θ I₂ α) ^ (t - 1) *
        (star (setFracExpSum θ I₂ α)) ^ (t - 1) := by
  set P₂ := Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂
  have hpos : ∑ x ∈ P₂, CircleMethod.stdExp (α * ∑ i : Fin (t - 1), (x i : ℝ) ^ θ) =
      (setFracExpSum θ I₂ α) ^ (t - 1) := by
    rw [setFracExpSum_def, Finset.sum_pow']
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum, stdExp_sum]
  have hneg : ∑ y ∈ P₂, CircleMethod.stdExp (-(α * ∑ i : Fin (t - 1), (y i : ℝ) ^ θ)) =
      (star (setFracExpSum θ I₂ α)) ^ (t - 1) := by
    rw [setFracExpSum_def, star_sum, Finset.sum_pow']
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [CircleMethod.star_stdExp, ← stdExp_sum]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_product, pairFracExpSum_def, mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_product, ← hpos, ← hneg, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
  congr 1; simp only [wattPhase, Finset.sum_sub_distrib]; ring

private lemma pairFracExpSum_product (θ : ℝ) (I₁ : Finset ℤ) (α : ℝ) :
    pairFracExpSum θ (I₁ ×ˢ I₁) α = setFracExpSum θ I₁ α * star (setFracExpSum θ I₁ α) := by
  rw [pairFracExpSum_def, setFracExpSum_def, star_sum, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring

/-- Watt's fractional-difference upper bound for a paired lattice set $\mathcal{S} \subset
\mathbb{Z}^2$: for $\delta > 0$,
$V_t(\mathcal{S}, I_2; \delta) \le \frac{\pi^2}{2} \delta
\int_{-1/(2\delta)}^{1/(2\delta)} |H_{\mathcal{S}}(\alpha) H_2(\alpha)^{2(t-1)}|\,d\alpha$. -/
theorem pairFracDiffCount_le_integral {t : ℕ} (θ : ℝ) (S : Finset (ℤ × ℤ)) (I₂ : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    (pairFracDiffCount t θ S I₂ δ : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-(1 / (2 * δ))) (1 / (2 * δ)),
          ‖pairFracExpSum θ S α * (setFracExpSum θ I₂ α) ^ (2 * (t - 1))‖ := by
  set Q := S ×ˢ ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
    (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))
  set Δ : ℝ := 1 / (2 * δ)
  have h2δ : 0 < 2 * δ := by positivity
  have hstep1 : (pairFracDiffCount t θ S I₂ δ : ℝ) ≤
      ∑ q ∈ Q, (Real.pi ^ 2 / 4) * fejerSincKernel (wattPhase θ q / (2 * δ)) := by
    rw [pairFracDiffCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    split_ifs with hlt
    · push_cast
      have habs : |wattPhase θ q / (2 * δ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos h2δ, div_le_iff₀ h2δ]; dsimp [wattPhase]; linarith
      have hj := four_div_pi_sq_le_fejerSincKernel habs
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      calc (1 : ℝ) = (Real.pi ^ 2 / 4) * (4 / Real.pi ^ 2) := by field_simp [hpi2.ne']
        _ ≤ (Real.pi ^ 2 / 4) * fejerSincKernel (wattPhase θ q / (2 * δ)) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
    · push_cast; exact mul_nonneg (by positivity) (fejerSincKernel_nonneg _)
  have hfour : ∀ q ∈ Q, fejerSincKernel (wattPhase θ q / (2 * δ)) =
      2 * δ * (∫ α : ℝ, CircleMethod.stdExp (α * wattPhase θ q) *
        (tentKernel (2 * δ * α) : ℂ)).re := fun q _ ↦ by
    have hf := congrArg Complex.re (tentKernel_fourier (wattPhase θ q / (2 * δ)))
    simp only [Complex.ofReal_re] at hf; rw [← hf]
    have hsub := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ CircleMethod.stdExp (-u * (wattPhase θ q / (2 * δ))) * (tentKernel u : ℂ))
      (2 * δ)
    rw [abs_of_pos (inv_pos.mpr h2δ), Complex.real_smul] at hsub
    have hint_eq : (∫ x : ℝ, CircleMethod.stdExp (-(2 * δ * x) * (wattPhase θ q / (2 * δ))) *
          (tentKernel (2 * δ * x) : ℂ)) =
        ∫ α : ℝ, CircleMethod.stdExp (α * wattPhase θ q) * (tentKernel (2 * δ * α) : ℂ) := by
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
      dsimp only
      have h1 : -(2 * δ * -α) * (wattPhase θ q / (2 * δ)) = α * wattPhase θ q := by
        field_simp [h2δ.ne']
      rw [h1, mul_neg, tentKernel_neg]
    rw [hint_eq] at hsub
    have hre := congrArg Complex.re hsub
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [hre, mul_inv_cancel_left₀ h2δ.ne']
  have htent_int : Integrable (fun α : ℝ ↦ tentKernel (2 * δ * α)) :=
    integrable_tentKernel.comp_mul_left' h2δ.ne'
  have hsum_int : (∑ q ∈ Q, (Real.pi ^ 2 / 4) * fejerSincKernel (wattPhase θ q / (2 * δ))) =
      (Real.pi ^ 2 / 2) * δ *
        (∫ α : ℝ, (∑ q ∈ Q, CircleMethod.stdExp (α * wattPhase θ q)) *
          (tentKernel (2 * δ * α) : ℂ)).re := by
    rw [Finset.sum_congr rfl fun q hq ↦ by rw [hfour q hq]]
    have hpull : (∑ q ∈ Q, (Real.pi ^ 2 / 4) * (2 * δ * (∫ α : ℝ,
          CircleMethod.stdExp (α * wattPhase θ q) * (tentKernel (2 * δ * α) : ℂ)).re)) =
        (Real.pi ^ 2 / 2) * δ * ∑ q ∈ Q, (∫ α : ℝ,
          CircleMethod.stdExp (α * wattPhase θ q) * (tentKernel (2 * δ * α) : ℂ)).re := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; congr 1
    rw [← Complex.re_sum, ← integral_finsetSum Q fun q _ ↦ ?_]
    · congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦ (Finset.sum_mul _ _ _).symm)
    · exact htent_int.ofReal.bdd_mul (c := 1) (by fun_prop)
        (Filter.Eventually.of_forall fun α ↦ by rw [CircleMethod.norm_stdExp])
  set G : ℝ → ℝ := fun α ↦ ‖pairFracExpSum θ S α * (setFracExpSum θ I₂ α) ^ (2 * (t - 1))‖
  have hG_cont : Continuous G := by simp only [G, pairFracExpSum_def, setFracExpSum_def]; fun_prop
  have hnorm_sum : ∀ α : ℝ, ‖∑ q ∈ Q, CircleMethod.stdExp (α * wattPhase θ q)‖ = G α := fun α ↦ by
    rw [sum_stdExp_wattPhase, norm_mul, norm_mul, norm_pow, norm_pow, norm_star, mul_assoc,
      ← pow_add, ← two_mul]
    simp [G, norm_pow]
  have hre_le : (∫ α : ℝ, (∑ q ∈ Q, CircleMethod.stdExp (α * wattPhase θ q)) *
        (tentKernel (2 * δ * α) : ℂ)).re ≤
      ∫ α in Set.Icc (-Δ) Δ, G α := by
    have h1 : (∫ α : ℝ, (∑ q ∈ Q, CircleMethod.stdExp (α * wattPhase θ q)) *
          (tentKernel (2 * δ * α) : ℂ)).re ≤
        ∫ α : ℝ, G α * tentKernel (2 * δ * α) := by
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_))
      dsimp only
      rw [norm_mul, hnorm_sum α, Complex.norm_of_nonneg (tentKernel_nonneg _)]
    have h2 : ∫ α : ℝ, G α * tentKernel (2 * δ * α) =
        ∫ α in Set.Icc (-Δ) Δ, G α * tentKernel (2 * δ * α) := by
      have hind : (fun α : ℝ ↦ G α * tentKernel (2 * δ * α)) =
          (Set.Icc (-Δ) Δ).indicator (fun α : ℝ ↦ G α * tentKernel (2 * δ * α)) := by
        ext α
        by_cases hα : α ∈ Set.Icc (-Δ) Δ
        · simp [hα]
        · rw [indicator_of_notMem hα]
          have habs : 1 ≤ |2 * δ * α| := by
            have hnot : Δ < |α| := not_le.mp fun hle ↦ hα (abs_le.mp hle)
            rw [abs_mul, abs_of_pos h2δ]
            have : 2 * δ * Δ = 1 := by dsimp [Δ]; field_simp [h2δ.ne']
            nlinarith
          rw [tentKernel_eq_zero_of_one_le_abs habs, mul_zero]
      conv_lhs => rw [hind]
      exact integral_indicator measurableSet_Icc
    have h3 : ∫ α in Set.Icc (-Δ) Δ, G α * tentKernel (2 * δ * α) ≤
        ∫ α in Set.Icc (-Δ) Δ, G α := by
      refine setIntegral_mono_on
        ((hG_cont.mul (continuous_tentKernel.comp (by fun_prop))).integrableOn_Icc)
        hG_cont.integrableOn_Icc measurableSet_Icc fun α _ ↦ ?_
      exact mul_le_of_le_one_right (norm_nonneg _) (tentKernel_le_one _)
    exact h1.trans (h2.le.trans h3)
  rw [hsum_int] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left hre_le (by positivity))

/-- Watt's fractional-difference upper bound for intervals $I_1, I_2 \subset \mathbb{Z}$: for
$\delta > 0$,
$V_t(I_1, I_2; \delta) \le \frac{\pi^2}{2} \delta
\int_{-1/(2\delta)}^{1/(2\delta)} |H_1(\alpha)^2 H_2(\alpha)^{2(t-1)}|\,d\alpha$. -/
theorem fracDiffCount_le_integral {t : ℕ} (θ : ℝ) (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    (fracDiffCount t θ I₁ I₂ δ : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-(1 / (2 * δ))) (1 / (2 * δ)),
          ‖(setFracExpSum θ I₁ α) ^ 2 * (setFracExpSum θ I₂ α) ^ (2 * (t - 1))‖ := by
  rw [← pairFracDiffCount_product]
  refine (pairFracDiffCount_le_integral θ (I₁ ×ˢ I₁) I₂ hδ).trans (le_of_eq ?_)
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
  rw [pairFracExpSum_product, norm_mul, norm_mul, norm_pow, norm_star, ← sq, ← norm_pow,
    ← norm_pow, ← norm_mul]

/-- Watt's fractional-difference lower bound for intervals $I_1, I_2 \subset \mathbb{Z}$: for
$\delta > 0$,
$\frac{4}{\pi^2} \delta \int_{-1/(2\delta)}^{1/(2\delta)} |H_1(\alpha)^2 H_2(\alpha)^{2(t-1)}|\,
d\alpha \le V_t(I_1, I_2; \delta)$. -/
theorem integral_le_fracDiffCount {t : ℕ} (θ : ℝ) (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    (4 / Real.pi ^ 2) * δ *
        (∫ α in Set.Icc (-(1 / (2 * δ))) (1 / (2 * δ)),
          ‖(setFracExpSum θ I₁ α) ^ 2 * (setFracExpSum θ I₂ α) ^ (2 * (t - 1))‖) ≤
      (fracDiffCount t θ I₁ I₂ δ : ℝ) := by
  set Q := (I₁ ×ˢ I₁) ×ˢ ((Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂) ×ˢ
    (Fintype.piFinset fun _ : Fin (t - 1) ↦ I₂))
  set Δ : ℝ := 1 / (2 * δ)
  set G : ℝ → ℝ := fun α ↦ ‖(setFracExpSum θ I₁ α) ^ 2 * (setFracExpSum θ I₂ α) ^ (2 * (t - 1))‖
  have hG_cont : Continuous G := by simp only [G, setFracExpSum_def]; fun_prop
  have hstep1 : ∑ q ∈ Q, tentKernel (wattPhase θ q / δ) ≤
      (fracDiffCount t θ I₁ I₂ δ : ℝ) := by
    rw [fracDiffCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    split_ifs with hlt
    · push_cast; exact tentKernel_le_one _
    · push_cast
      have habs : 1 ≤ |wattPhase θ q / δ| := by
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]; exact not_lt.mp hlt
      rw [tentKernel_eq_zero_of_one_le_abs habs]
  have hfour : ∀ q ∈ Q, tentKernel (wattPhase θ q / δ) =
      δ * (∫ α : ℝ, (fejerSincKernel (δ * α) : ℂ) *
        CircleMethod.stdExp (α * wattPhase θ q)).re := fun q _ ↦ by
    have hf := congrArg Complex.re (fejerSincKernel_fourier (wattPhase θ q / δ))
    simp only [Complex.ofReal_re] at hf; rw [← hf]
    have hsub := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (fejerSincKernel u : ℂ) * CircleMethod.stdExp ((wattPhase θ q / δ) * u)) δ
    rw [abs_of_pos (inv_pos.mpr hδ), Complex.real_smul] at hsub
    have hint_eq : (∫ x : ℝ, (fejerSincKernel (δ * x) : ℂ) *
          CircleMethod.stdExp ((wattPhase θ q / δ) * (δ * x))) =
        ∫ α : ℝ, (fejerSincKernel (δ * α) : ℂ) * CircleMethod.stdExp (α * wattPhase θ q) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
      dsimp only; congr 2; field_simp [hδ.ne']
    rw [hint_eq] at hsub
    have hre := congrArg Complex.re hsub
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    rw [hre, mul_inv_cancel_left₀ hδ.ne']
  have hK_int : Integrable (fun α : ℝ ↦ fejerSincKernel (δ * α)) :=
    integrable_fejerSincKernel.comp_mul_left' hδ.ne'
  have hstar_sq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum_eq_G : ∀ α : ℝ,
      (∑ q ∈ Q, CircleMethod.stdExp (α * wattPhase θ q)) = (G α : ℂ) := fun α ↦ by
    rw [sum_stdExp_wattPhase, pairFracExpSum_product, hstar_sq, mul_assoc, ← mul_pow,
      hstar_sq, ← Complex.ofReal_pow, ← pow_mul, ← Complex.ofReal_mul]
    congr 1; simp [G, norm_pow]
  have hsum_int : (∑ q ∈ Q, tentKernel (wattPhase θ q / δ)) =
      δ * ∫ α : ℝ, G α * fejerSincKernel (δ * α) := by
    rw [Finset.sum_congr rfl fun q hq ↦ hfour q hq, ← Finset.mul_sum]
    congr 1
    rw [← Complex.re_sum, ← integral_finsetSum Q fun q _ ↦ ?_]
    · have hcongr : (∫ α : ℝ, ∑ q ∈ Q, (fejerSincKernel (δ * α) : ℂ) *
            CircleMethod.stdExp (α * wattPhase θ q)) =
          ∫ α : ℝ, Complex.ofRealCLM (G α * fejerSincKernel (δ * α)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
        dsimp only [Complex.ofRealCLM_apply]
        rw [← Finset.mul_sum, hsum_eq_G α, Complex.ofReal_mul, mul_comm]
      rw [hcongr, ← Complex.reCLM_apply]
      have hre_comm : ∫ α : ℝ, Complex.ofRealCLM (G α * fejerSincKernel (δ * α)) =
          ((∫ α : ℝ, G α * fejerSincKernel (δ * α) : ℝ) : ℂ) :=
        integral_ofReal
      rw [Complex.reCLM_apply, hre_comm, Complex.ofReal_re]
    · exact (hK_int.ofReal.bdd_mul (c := 1) (by fun_prop)
        (Filter.Eventually.of_forall fun α ↦ by rw [CircleMethod.norm_stdExp])).congr
        (Filter.Eventually.of_forall fun α ↦ mul_comm _ _)
  set M : ℝ := ((I₁.card : ℝ) ^ 2) * ((I₂.card : ℝ) ^ (2 * (t - 1)))
  have hG_bdd : ∀ α : ℝ, G α ≤ M := fun α ↦ by
    have h1 : ‖setFracExpSum θ I₁ α‖ ≤ I₁.card := by
      rw [setFracExpSum_def]; exact (norm_sum_le _ _).trans (by simp)
    have h2 : ‖setFracExpSum θ I₂ α‖ ≤ I₂.card := by
      rw [setFracExpSum_def]; exact (norm_sum_le _ _).trans (by simp)
    simp only [G, norm_mul, norm_pow, M]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
  have hGK_int : Integrable (fun α : ℝ ↦ G α * fejerSincKernel (δ * α)) :=
    (hK_int.const_mul M).mono'
      (hG_cont.mul (continuous_fejerSincKernel.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (fejerSincKernel_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hG_bdd α) (fejerSincKernel_nonneg _))
  have hlow1 : ∫ α in Set.Icc (-Δ) Δ, G α * (4 / Real.pi ^ 2) ≤
      ∫ α in Set.Icc (-Δ) Δ, G α * fejerSincKernel (δ * α) := by
    refine setIntegral_mono_on (hG_cont.mul continuous_const).integrableOn_Icc
      hGK_int.integrableOn measurableSet_Icc fun α hα ↦ ?_
    have habs : |δ * α| ≤ 1 / 2 := by
      have hα_abs : |α| ≤ Δ := abs_le.mpr hα
      rw [abs_mul, abs_of_pos hδ]
      calc δ * |α| ≤ δ * Δ := mul_le_mul_of_nonneg_left hα_abs hδ.le
        _ = 1 / 2 := by dsimp [Δ]; field_simp [hδ.ne']
    exact mul_le_mul_of_nonneg_left (four_div_pi_sq_le_fejerSincKernel habs) (norm_nonneg _)
  have hlow2 : ∫ α in Set.Icc (-Δ) Δ, G α * fejerSincKernel (δ * α) ≤
      ∫ α : ℝ, G α * fejerSincKernel (δ * α) :=
    setIntegral_le_integral hGK_int (Filter.Eventually.of_forall fun α ↦
      mul_nonneg (norm_nonneg _) (fejerSincKernel_nonneg _))
  rw [hsum_int] at hstep1
  calc (4 / Real.pi ^ 2) * δ * (∫ α in Set.Icc (-Δ) Δ, G α)
      = δ * ∫ α in Set.Icc (-Δ) Δ, G α * (4 / Real.pi ^ 2) := by
        rw [integral_mul_const]; ring
    _ ≤ δ * ∫ α : ℝ, G α * fejerSincKernel (δ * α) :=
        mul_le_mul_of_nonneg_left (hlow1.trans hlow2) hδ.le
    _ ≤ (fracDiffCount t θ I₁ I₂ δ : ℝ) := hstep1

end Papers.arxiv_2107_14536
