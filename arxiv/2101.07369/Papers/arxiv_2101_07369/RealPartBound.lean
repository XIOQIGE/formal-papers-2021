module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossi Lonke, "The real part of the
   complementary error function", arXiv:2101.07369, https://arxiv.org/abs/2101.07369.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfc
public import Papers.arxiv_2101_07369.Sector

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real Part of the Complementary Error Function on the Sector $|\mathrm{Arg}\, z| \ge 3\pi/4$

This module formalizes Yossi Lonke's proof that the complementary error function satisfies
$\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$ on the closed sector
$S = \{0\} \cup \{z \in \mathbb{C} : |\mathrm{Arg}\, z| \ge 3\pi/4\}$, with equality if and only
if $z = 0$. In particular, $\mathrm{erfc}$ has no zeros in $S$, strengthening the 2008 theorem of
Elbert and Laforgia.

Following Lonke's proof, reflection symmetry $\mathrm{erf}(-z) = -\mathrm{erf}(z)$ reduces the
inequality to $\mathrm{Re}(\mathrm{erf}(z)) \ge 0$ on $T = -S = \{z \in \mathbb{C} :
|\mathrm{Arg}\, z| \le \pi/4\}$. For $\mathrm{Re}\, z > \sqrt{2/\pi}$, Strand's 1965 estimate
gives $|1 - \mathrm{erf}(z)| < 1$ (`Complex.re_erf_pos_of_re_gt_sqrt_two_div_pi`). For
$0 \le \mathrm{Im}\, z \le \mathrm{Re}\, z \le \sqrt{2/\pi}$ with $a = \sqrt{x^2 - y^2}$,
deforming the contour of $\mathrm{erf}(z)$ to the segment $[0, a]$ followed by the hyperbola branch
$t \mapsto t + i\sqrt{t^2 - a^2}$ on $[a, x]$ decomposes $\mathrm{Re}(\mathrm{erf}(z))$ into
$\mathrm{erf}(a) + \frac{2e^{-a^2}}{\sqrt{\pi}} \int_a^x (\cos(2t\sqrt{t^2-a^2}) +
\sin(2t\sqrt{t^2-a^2}) \frac{t}{\sqrt{t^2-a^2}})\,dt$, whose phase lies in $[0, 4/\pi] \subset
[0, \pi/2)$.

## Main declarations

* `Papers.arxiv_2101_07369.erfHyperbolaParam`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_def`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_of_le`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_of_ge`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_zero`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_end`,
  `Papers.arxiv_2101_07369.continuousOn_erfHyperbolaParam`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.erfHyperbolaParam_zero_eq`:
  hyperbolic contour parametrization and diagonal `x = y` specialization.
* `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand`,
  `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand_def`,
  `Papers.arxiv_2101_07369.intervalIntegrable_erfHyperbolaRealIntegrand`,
  `Papers.arxiv_2101_07369.intervalIntegrable_erfHyperbolaComplexIntegrand`,
  `Papers.arxiv_2101_07369.integral_easyPart`,
  `Papers.arxiv_2101_07369.erf_sub_erf_hyperbola`,
  `Papers.arxiv_2101_07369.re_erf_sub_erf_eq_realPart`,
  `Papers.arxiv_2101_07369.re_erf_eq_easyPart_add_realPart`,
  `Papers.arxiv_2101_07369.re_erf_diag_eq`:
  contour integral decomposition and real-part formulas.
* `Papers.arxiv_2101_07369.two_mul_mul_sqrt_sub_sq_le_four_div_pi`,
  `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand_nonneg`,
  `Papers.arxiv_2101_07369.cos_four_div_pi_le_erfHyperbolaRealIntegrand`,
  `Papers.arxiv_2101_07369.integral_erfHyperbolaRealIntegrand_nonneg`,
  `Papers.arxiv_2101_07369.integral_erfHyperbolaRealIntegrand_pos`:
  phase bound, integrand positivity, and positivity of the hyperbolic-branch integral.
* `Papers.arxiv_2101_07369.re_erf_nonneg_of_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.re_erf_eq_zero_iff_of_mem_erfNonnegReSector`,
  `Papers.arxiv_2101_07369.re_erf_pos_of_mem_erfNonnegReSector_ne_zero`,
  `Papers.arxiv_2101_07369.one_le_re_erfc_of_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.re_erfc_eq_one_iff_of_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero`,
  `Papers.arxiv_2101_07369.one_lt_re_erfc_of_three_pi_div_four_le_abs_arg`,
  `Papers.arxiv_2101_07369.erfc_ne_zero_of_mem_erfcNonnegReSector`:
  main sector real-part lower bounds, equality characterizations, and the Elbert–Laforgia
  zero-free corollary.
* `Papers.arxiv_2101_07369.re_erf_nonpos_of_mem_erfcNonnegReSector`,
  `Papers.arxiv_2101_07369.re_erf_neg_one_lt_zero`:
  sign-slip repair on $S$ and concrete counterexample at $z = -1$.
* `Papers.arxiv_2101_07369.erfcNonnegReSector_zero_witness`,
  `Papers.arxiv_2101_07369.erfcNonnegReSector_strict_witness`,
  `Papers.arxiv_2101_07369.erfcNonnegReSector_sharpness_witness`:
  concrete non-vacuity and sharpness witnesses.

## Source correspondence

* `main.tex` (`arXiv:2101.07369`):
  - `\eqref{eq:erfc}` (lines 55–57): `Complex.erfc_eq_integral_Ioi` (imported).
  - Theorem 1 of Elbert–Laforgia 2008 (lines 54–60):
    `Papers.arxiv_2101_07369.erfc_ne_zero_of_mem_erfcNonnegReSector`.
  - Proposition (``, lines 63–68):
    `Papers.arxiv_2101_07369.one_le_re_erfc_of_mem_erfcNonnegReSector`,
    `Papers.arxiv_2101_07369.re_erfc_eq_one_iff_of_mem_erfcNonnegReSector`,
    `Papers.arxiv_2101_07369.one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero`,
    `Papers.arxiv_2101_07369.one_lt_re_erfc_of_three_pi_div_four_le_abs_arg`.
  - `\eqref{eq:erf}` and reflection to $T = -S$ (lines 70–76): `Complex.erf_eq_integral_segment`
    (imported), `Papers.arxiv_2101_07369.re_erf_nonpos_of_mem_erfcNonnegReSector`,
    `Papers.arxiv_2101_07369.re_erf_neg_one_lt_zero`,
    `Papers.arxiv_2101_07369.re_erf_nonneg_of_mem_erfNonnegReSector`,
    `Papers.arxiv_2101_07369.re_erf_eq_zero_iff_of_mem_erfNonnegReSector`,
    `Papers.arxiv_2101_07369.re_erf_pos_of_mem_erfNonnegReSector_ne_zero`.
  - `\eqref{strand}` and $\mathrm{Re}\, z > \sqrt{2/\pi}$ (lines 77–82):
    `Complex.norm_erfc_lt_strand`, `Complex.re_erf_pos_of_re_gt_sqrt_two_div_pi` (imported).
  - `\eqref{eq:gammaPath}` (lines 84–95): `Papers.arxiv_2101_07369.erfHyperbolaParam`,
    `Papers.arxiv_2101_07369.continuousOn_erfHyperbolaParam`,
    `Papers.arxiv_2101_07369.erfHyperbolaParam_mem_erfNonnegReSector`,
    `Papers.arxiv_2101_07369.erfHyperbolaParam_end`.
  - `\eqref{easyPart}` (lines 96–99): `Papers.arxiv_2101_07369.integral_easyPart`.
  - `\eqref{realPart}` (lines 100–107): `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand`,
    `Papers.arxiv_2101_07369.erf_sub_erf_hyperbola`,
    `Papers.arxiv_2101_07369.re_erf_sub_erf_eq_realPart`,
    `Papers.arxiv_2101_07369.re_erf_eq_easyPart_add_realPart`.
  - Phase bound and equality analysis (lines 108–116):
    `Papers.arxiv_2101_07369.two_mul_mul_sqrt_sub_sq_le_four_div_pi`,
    `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand_nonneg`,
    `Papers.arxiv_2101_07369.cos_four_div_pi_le_erfHyperbolaRealIntegrand`,
    `Papers.arxiv_2101_07369.integral_erfHyperbolaRealIntegrand_nonneg`,
    `Papers.arxiv_2101_07369.integral_erfHyperbolaRealIntegrand_pos`.
  - Remark on $x = y$ (lines 117–118): `Papers.arxiv_2101_07369.erfHyperbolaParam_zero_eq`,
    `Papers.arxiv_2101_07369.re_erf_diag_eq`.

## Formalization Notes

* `main.tex` (line 70, `arXiv:2101.07369`): states that
  $\mathrm{erf}(z) = 1 - \mathrm{erfc}(z)$ has a non-negative real part on $S$, whereas
  $\mathrm{Re}(\mathrm{erfc}(z)) \ge 1$ is equivalent to $\mathrm{Re}(\mathrm{erf}(z)) \le 0$
  on $S$ (`Papers.arxiv_2101_07369.re_erf_nonpos_of_mem_erfcNonnegReSector`), and at
  $z = -1 \in S$ one has $\mathrm{Re}(\mathrm{erf}(-1)) < 0$
  (`Papers.arxiv_2101_07369.re_erf_neg_one_lt_zero`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07369

open Complex MeasureTheory Set

/-! ### Hyperbolic contour parametrization and diagonal specialization -/

/-- Piecewise contour $\gamma(t)$ from $0$ to $x + i\sqrt{x^2 - a^2}$ consisting of the real
segment $[0, a]$ followed by the hyperbola branch $t \mapsto t + i\sqrt{t^2 - a^2}$ for
$t \ge a$. -/
def erfHyperbolaParam (a t : ℝ) : ℂ :=
  if t ≤ a then (t : ℂ) else (t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I

/-- Defining formula for `Papers.arxiv_2101_07369.erfHyperbolaParam`. -/
theorem erfHyperbolaParam_def (a t : ℝ) :
    erfHyperbolaParam a t =
      if t ≤ a then (t : ℂ) else (t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I := by
  rfl

/-- Evaluation of `Papers.arxiv_2101_07369.erfHyperbolaParam` on the initial real segment
`t ≤ a`. -/
@[simp]
theorem erfHyperbolaParam_of_le {a t : ℝ} (ht : t ≤ a) :
    erfHyperbolaParam a t = (t : ℂ) := by
  simp [erfHyperbolaParam_def, ht]

/-- Evaluation of `Papers.arxiv_2101_07369.erfHyperbolaParam` on the hyperbolic branch
`a ≤ t`. -/
theorem erfHyperbolaParam_of_ge {a t : ℝ} (ht : a ≤ t) :
    erfHyperbolaParam a t = (t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · simp [erfHyperbolaParam_def, not_le.mpr hlt]

/-- Starting point of `Papers.arxiv_2101_07369.erfHyperbolaParam` at `t = 0` when `0 ≤ a`. -/
theorem erfHyperbolaParam_zero {a : ℝ} (ha : 0 ≤ a) :
    erfHyperbolaParam a 0 = 0 := by
  simp [erfHyperbolaParam_of_le ha]

/-- Endpoint of `Papers.arxiv_2101_07369.erfHyperbolaParam` at `t = z.re` for
`0 ≤ z.im ≤ z.re` with parameter `a = √(z.re ^ 2 - z.im ^ 2)`. -/
theorem erfHyperbolaParam_end {z : ℂ} (him : 0 ≤ z.im) (hle : z.im ≤ z.re) :
    erfHyperbolaParam (Real.sqrt (z.re ^ 2 - z.im ^ 2)) z.re = z := by
  have hre : 0 ≤ z.re := him.trans hle
  have hsub : 0 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have ha_le : Real.sqrt (z.re ^ 2 - z.im ^ 2) ≤ z.re := by
    rw [Real.sqrt_le_iff]
    exact ⟨hre, by nlinarith [sq_nonneg z.im]⟩
  rw [erfHyperbolaParam_of_ge ha_le, Real.sq_sqrt hsub]
  have hsq : z.re ^ 2 - (z.re ^ 2 - z.im ^ 2) = z.im ^ 2 := by ring
  rw [hsq, Real.sqrt_sq him, Complex.re_add_im]

/-- Continuity of `Papers.arxiv_2101_07369.erfHyperbolaParam a` on `[0, x]` when
`0 ≤ a ≤ x`. -/
theorem continuousOn_erfHyperbolaParam {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    ContinuousOn (erfHyperbolaParam a) (Set.Icc 0 x) := by
  have h1 : ContinuousOn (erfHyperbolaParam a) (Set.Icc 0 a) := by
    refine (Complex.continuous_ofReal.continuousOn).congr fun t ht ↦ ?_
    exact erfHyperbolaParam_of_le ht.2
  have h2 : ContinuousOn (erfHyperbolaParam a) (Set.Icc a x) := by
    have hcont : Continuous fun t : ℝ ↦ (t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I := by fun_prop
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    exact erfHyperbolaParam_of_ge ht.1
  have hunion : Set.Icc 0 a ∪ Set.Icc a x = Set.Icc 0 x := Set.Icc_union_Icc_eq_Icc ha hax
  rw [← hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- Every point on the hyperbolic path `erfHyperbolaParam a t` (`0 ≤ a`, `0 ≤ t`) lies in the
sector `Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem erfHyperbolaParam_mem_erfNonnegReSector {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    erfHyperbolaParam a t ∈ erfNonnegReSector := by
  rw [mem_erfNonnegReSector_iff]
  rcases le_or_gt t a with hle | hlt
  · rw [erfHyperbolaParam_of_le hle]
    simpa using ht
  · rw [erfHyperbolaParam_of_ge hlt.le]
    have hsqrt_le : Real.sqrt (t ^ 2 - a ^ 2) ≤ t := by
      rw [Real.sqrt_le_iff]
      exact ⟨ha.trans hlt.le, by nlinarith [sq_nonneg a]⟩
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt_le

/-- Diagonal `x = y` (`a = 0`) specialization of `Papers.arxiv_2101_07369.erfHyperbolaParam`:
for `0 ≤ t`, `erfHyperbolaParam 0 t = (1 + I) * t`. -/
theorem erfHyperbolaParam_zero_eq {t : ℝ} (ht : 0 ≤ t) :
    erfHyperbolaParam 0 t = (1 + I) * (t : ℂ) := by
  rw [erfHyperbolaParam_of_ge ht, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq ht]
  ring

/-! ### Real integrand, contour integral decomposition, and diagonal remark -/

/-- Real integrand on the hyperbolic branch `[a, x]`:
`cos (2 * t * √(t ^ 2 - a ^ 2)) + sin (2 * t * √(t ^ 2 - a ^ 2)) * (t / √(t ^ 2 - a ^ 2))`. -/
def erfHyperbolaRealIntegrand (a t : ℝ) : ℝ :=
  Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) +
    Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) * (t / Real.sqrt (t ^ 2 - a ^ 2))

/-- Defining formula for `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand`. -/
theorem erfHyperbolaRealIntegrand_def (a t : ℝ) :
    erfHyperbolaRealIntegrand a t =
      Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) +
        Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) * (t / Real.sqrt (t ^ 2 - a ^ 2)) := by
  rfl

private lemma hasDerivAt_sqrt_sub_sq {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 - a ^ 2)) (t / Real.sqrt (t ^ 2 - a ^ 2)) t := by
  have hpos : 0 < t ^ 2 - a ^ 2 := by nlinarith
  have hinner : HasDerivAt (fun u : ℝ ↦ u ^ 2 - a ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (a ^ 2)
  refine (hinner.sqrt hpos.ne').congr_deriv ?_
  have hs : Real.sqrt (t ^ 2 - a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

private lemma intervalIntegrable_div_sqrt_sub_sq {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 - a ^ 2)) volume a x := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (g := fun t : ℝ ↦ Real.sqrt (t ^ 2 - a ^ 2)) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (t ^ 2 - a ^ 2)).continuousOn
  · intro t ht
    rw [min_eq_left hax, max_eq_right hax] at ht
    exact hasDerivAt_sqrt_sub_sq ha ht.1
  · intro t ht
    rw [min_eq_left hax, max_eq_right hax] at ht
    exact div_nonneg (ha.trans ht.1.le) (Real.sqrt_nonneg _)

/-- Interval integrability of `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand a` on `a..x`
for `0 ≤ a ≤ x`. -/
theorem intervalIntegrable_erfHyperbolaRealIntegrand {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    IntervalIntegrable (erfHyperbolaRealIntegrand a) volume a x := by
  have hcos : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2)))
      volume a x :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2))).intervalIntegrable a x
  have hsin : ContinuousOn (fun t : ℝ ↦ Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)))
      (Set.uIcc a x) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2))).continuousOn
  have hmul : IntervalIntegrable
      (fun t : ℝ ↦ Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) *
        (t / Real.sqrt (t ^ 2 - a ^ 2))) volume a x :=
    (intervalIntegrable_div_sqrt_sub_sq ha hax).continuousOn_mul hsin
  simpa [funext (erfHyperbolaRealIntegrand_def a)] using hcos.add hmul

/-- Interval integrability of the complex hyperbolic-branch path integrand on `a..x` for
`0 ≤ a ≤ x`. -/
theorem intervalIntegrable_erfHyperbolaComplexIntegrand {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦
      (1 + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) *
        Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2)) volume a x := by
  have hratio : IntervalIntegrable (fun t : ℝ ↦ ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ))
      volume a x :=
    intervalIntegrable_iff.2 <|
      Complex.ofRealCLM.integrable_comp (intervalIntegrable_div_sqrt_sub_sq ha hax).def'
  have hderiv : IntervalIntegrable
      (fun t : ℝ ↦ (1 : ℂ) + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) volume a x :=
    intervalIntegrable_const.add (hratio.mul_const I)
  have hexp : ContinuousOn (fun t : ℝ ↦
      Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2)) (Set.uIcc a x) := by
    have hcont : Continuous fun t : ℝ ↦
        Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2) := by
      fun_prop
    exact hcont.continuousOn
  exact hderiv.mul_continuousOn hexp

/-- Evaluation of the initial real-segment integral:
`(2 / √π) * ∫ t in 0..a, exp (-(t : ℂ) ^ 2) = (TauCeti.Real.erf a : ℂ)`. -/
theorem integral_easyPart (a : ℝ) :
    (2 / Real.sqrt Real.pi : ℂ) * ∫ t in (0 : ℝ)..a, Complex.exp (-(t : ℂ) ^ 2) =
      (TauCeti.Real.erf a : ℂ) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 a :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 a
  have hcomp := Complex.ofRealCLM.intervalIntegral_comp_comm hint
  have heq : (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2)) =
      fun t : ℝ ↦ Complex.ofRealCLM (Real.exp (-t ^ 2)) := by
    funext t
    simp [Complex.ofReal_exp]
  rw [heq, hcomp, Complex.ofRealCLM_apply, TauCeti.Real.erf_def]
  push_cast
  rfl

/-- Contour integral representation along the hyperbolic branch `[a, x]` for `0 ≤ a ≤ x`. -/
theorem erf_sub_erf_hyperbola (a x : ℝ) (ha : 0 ≤ a) (hax : a ≤ x) :
    erf ((x : ℂ) + Real.sqrt (x ^ 2 - a ^ 2) * I) - erf (a : ℂ) =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in a..x,
        (1 + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) *
          Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2) := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I
  let γ' : ℝ → ℂ := fun t ↦ 1 + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I
  have hcont : ContinuousOn γ (Set.Icc a x) := by
    dsimp only [γ]
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo a x, HasDerivAt γ (γ' t) t := by
    intro t ht
    have ht1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have ht2 : HasDerivAt (fun u : ℝ ↦ ((Real.sqrt (u ^ 2 - a ^ 2) : ℝ) : ℂ) * I)
        (((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) t :=
      ((hasDerivAt_sqrt_sub_sq ha ht.1).ofReal_comp).mul_const I
    exact ht1.add ht2
  have hpath := erf_sub_erf_eq_integral_of_hasDerivAt hax hcont hderiv
    (intervalIntegrable_erfHyperbolaComplexIntegrand ha hax)
  simpa [γ, γ'] using hpath

private lemma re_hyperbola_complex_integrand {a t : ℝ} (hat : a ≤ t) (ha : 0 ≤ a) :
    (((1 + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) *
        Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2))).re =
      Real.exp (-a ^ 2) * erfHyperbolaRealIntegrand a t := by
  set s : ℝ := Real.sqrt (t ^ 2 - a ^ 2)
  have hsub : 0 ≤ t ^ 2 - a ^ 2 := by
    rw [sq_sub_sq]
    exact mul_nonneg (add_nonneg (ha.trans hat) ha) (sub_nonneg.mpr hat)
  have hs2 : s ^ 2 = t ^ 2 - a ^ 2 := Real.sq_sqrt hsub
  set w : ℂ := -((t : ℂ) + (s : ℂ) * I) ^ 2
  have hw_re : w.re = -a ^ 2 := by
    dsimp only [w]
    rw [Complex.neg_re, sq, Complex.mul_re]
    simp
    linarith [show s * s = t * t - a * a by simpa [sq] using hs2]
  have hw_im : w.im = -(2 * t * s) := by
    dsimp only [w]
    rw [Complex.neg_im, sq, Complex.mul_im]
    simp
    ring
  change ((1 + ((t / s : ℝ) : ℂ) * I) * Complex.exp w).re =
    Real.exp (-a ^ 2) * erfHyperbolaRealIntegrand a t
  rw [Complex.mul_re, Complex.exp_re, Complex.exp_im, hw_re, hw_im, Real.cos_neg, Real.sin_neg]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero, Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
    erfHyperbolaRealIntegrand_def, s]
  ring

/-- Real part of the hyperbolic-branch integral: for `0 ≤ a ≤ x`,
`(erf (x + √(x ^ 2 - a ^ 2) * I) - erf a).re =`
`2 * exp (-a ^ 2) / √π * ∫ t in a..x, erfHyperbolaRealIntegrand a t`. -/
theorem re_erf_sub_erf_eq_realPart {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    (erf ((x : ℂ) + Real.sqrt (x ^ 2 - a ^ 2) * I) - erf (a : ℂ)).re =
      2 * Real.exp (-a ^ 2) / Real.sqrt Real.pi * ∫ t in a..x, erfHyperbolaRealIntegrand a t := by
  rw [erf_sub_erf_hyperbola a x ha hax]
  have hpref : (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpref, Complex.re_ofReal_mul]
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_erfHyperbolaComplexIntegrand ha hax)
  simp_rw [Complex.reCLM_apply] at hre_int
  rw [← hre_int]
  have hcongr : ∫ t in a..x,
      (((1 + ((t / Real.sqrt (t ^ 2 - a ^ 2) : ℝ) : ℂ) * I) *
        Complex.exp (-((t : ℂ) + Real.sqrt (t ^ 2 - a ^ 2) * I) ^ 2))).re =
      ∫ t in a..x, Real.exp (-a ^ 2) * erfHyperbolaRealIntegrand a t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hax] at ht
    exact re_hyperbola_complex_integrand ht.1 ha
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- Complete decomposition of `(erf z).re` into the real-segment error-function term and the
hyperbolic-branch real integral for `0 ≤ z.im ≤ z.re`. -/
theorem re_erf_eq_easyPart_add_realPart {z : ℂ} (him : 0 ≤ z.im) (hle : z.im ≤ z.re) :
    let a := Real.sqrt (z.re ^ 2 - z.im ^ 2)
    (erf z).re =
      TauCeti.Real.erf a +
        2 * Real.exp (-a ^ 2) / Real.sqrt Real.pi *
          ∫ t in a..z.re, erfHyperbolaRealIntegrand a t := by
  intro a
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hre : 0 ≤ z.re := him.trans hle
  have hsub : 0 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have hax : a ≤ z.re := by
    dsimp only [a]
    rw [Real.sqrt_le_iff]
    exact ⟨hre, by nlinarith [sq_nonneg z.im]⟩
  have hz_eq : (z.re : ℂ) + Real.sqrt (z.re ^ 2 - a ^ 2) * I = z := by
    have ha2 : a ^ 2 = z.re ^ 2 - z.im ^ 2 := Real.sq_sqrt hsub
    have hsq : z.re ^ 2 - a ^ 2 = z.im ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq him, Complex.re_add_im]
  have hsplit : erf z = (erf z - erf (a : ℂ)) + erf (a : ℂ) := by ring
  conv_lhs => rw [hsplit, Complex.add_re, ← hz_eq]
  rw [re_erf_sub_erf_eq_realPart ha hax, erf_ofReal, Complex.ofReal_re, add_comm]

/-- Diagonal `x = y` identity: for `0 ≤ x`,
`(erf (x + x * I)).re = 2 / √π * ∫ t in 0..x, (cos (2 * t ^ 2) + sin (2 * t ^ 2))`. -/
theorem re_erf_diag_eq {x : ℝ} (hx : 0 ≤ x) :
    (erf ((x : ℂ) + x * I)).re =
      2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, (Real.cos (2 * t ^ 2) + Real.sin (2 * t ^ 2)) := by
  let z : ℂ := (x : ℂ) + (x : ℂ) * I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = x := by simp [z]
  have hdecomp := re_erf_eq_easyPart_add_realPart (z := z) (by simpa [hz_im] using hx)
    (by simp [hz_re, hz_im])
  dsimp only at hdecomp
  have ha0 : Real.sqrt (z.re ^ 2 - z.im ^ 2) = 0 := by simp [hz_re, hz_im]
  rw [ha0, TauCeti.Real.erf_zero, zero_add, hz_re] at hdecomp
  norm_num at hdecomp
  have hcongr : ∫ t in (0 : ℝ)..x, erfHyperbolaRealIntegrand 0 t =
      ∫ t in (0 : ℝ)..x, (Real.cos (2 * t ^ 2) + Real.sin (2 * t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [erfHyperbolaRealIntegrand_def]
    · simp [erfHyperbolaRealIntegrand_def, Real.sqrt_sq ht_pos.le, div_self ht_pos.ne',
        mul_assoc, ← sq]
  rw [hdecomp, hcongr]

/-! ### Phase bound and positivity of the hyperbolic-branch integral -/

/-- Phase bound on `[a, x]` when `0 ≤ a` and `x ≤ √(2 / π)`:
`0 ≤ 2 * t * √(t ^ 2 - a ^ 2) ≤ 4 / π < π / 2`. -/
theorem two_mul_mul_sqrt_sub_sq_le_four_div_pi {a x t : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) (ht : t ∈ Set.Icc a x) :
    0 ≤ 2 * t * Real.sqrt (t ^ 2 - a ^ 2) ∧
      2 * t * Real.sqrt (t ^ 2 - a ^ 2) ≤ 4 / Real.pi ∧
      4 / Real.pi < Real.pi / 2 := by
  have ht0 : 0 ≤ t := ha.trans ht.1
  have hsqrt_le : Real.sqrt (t ^ 2 - a ^ 2) ≤ t := by
    rw [Real.sqrt_le_iff]
    exact ⟨ht0, by nlinarith [sq_nonneg a]⟩
  have htx : t ^ 2 ≤ 2 / Real.pi := by
    have hsq_x : x ^ 2 ≤ 2 / Real.pi := by
      calc
        x ^ 2 ≤ Real.sqrt (2 / Real.pi) ^ 2 := by nlinarith [ht0.trans ht.2]
        _ = 2 / Real.pi := Real.sq_sqrt (by positivity)
    nlinarith [ht0, ht.2]
  have hpi : 4 / Real.pi < Real.pi / 2 := by
    rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]
    nlinarith [Real.pi_gt_three]
  refine ⟨by positivity, ?_, hpi⟩
  calc
    2 * t * Real.sqrt (t ^ 2 - a ^ 2) ≤ 2 * t * t := by
      exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 2 * t ^ 2 := by ring
    _ ≤ 2 * (2 / Real.pi) := by linarith
    _ = 4 / Real.pi := by ring

/-- Pointwise nonnegativity of `Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand a` on `[a, x]`
for `0 ≤ a` and `x ≤ √(2 / π)`. -/
theorem erfHyperbolaRealIntegrand_nonneg {a x t : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) (ht : t ∈ Set.Icc a x) :
    0 ≤ erfHyperbolaRealIntegrand a t := by
  obtain ⟨h0, h4, hpi⟩ := two_mul_mul_sqrt_sub_sq_le_four_div_pi ha hx ht
  have hcos : 0 ≤ Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin : 0 ≤ Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hratio : 0 ≤ t / Real.sqrt (t ^ 2 - a ^ 2) :=
    div_nonneg (ha.trans ht.1) (Real.sqrt_nonneg _)
  rw [erfHyperbolaRealIntegrand_def]
  positivity

private lemma cos_four_div_pi_pos : 0 < Real.cos (4 / Real.pi) := by
  have hpi : 4 / Real.pi < Real.pi / 2 := by
    rw [div_lt_div_iff₀ Real.pi_pos zero_lt_two]
    nlinarith [Real.pi_gt_three]
  have hpos : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩

private lemma cos_four_div_pi_le_erfHyperbolaRealIntegrand_Icc {a x t : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) (ht : t ∈ Set.Icc a x) :
    Real.cos (4 / Real.pi) ≤ erfHyperbolaRealIntegrand a t := by
  obtain ⟨h0, h4, hpi⟩ := two_mul_mul_sqrt_sub_sq_le_four_div_pi ha hx ht
  have hcos : Real.cos (4 / Real.pi) ≤ Real.cos (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) :=
    Real.antitoneOn_cos ⟨h0, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ h4
  have hsin : 0 ≤ Real.sin (2 * t * Real.sqrt (t ^ 2 - a ^ 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hratio : 0 ≤ t / Real.sqrt (t ^ 2 - a ^ 2) :=
    div_nonneg (ha.trans ht.1) (Real.sqrt_nonneg _)
  rw [erfHyperbolaRealIntegrand_def]
  linarith [mul_nonneg hsin hratio]

/-- Uniform strictly positive lower bound `Real.cos (4 / Real.pi)` for
`Papers.arxiv_2101_07369.erfHyperbolaRealIntegrand a` on `(a, x)` when `0 ≤ a` and
`x ≤ √(2 / π)`. -/
theorem cos_four_div_pi_le_erfHyperbolaRealIntegrand {a x t : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) (ht : t ∈ Set.Ioo a x) :
    Real.cos (4 / Real.pi) ≤ erfHyperbolaRealIntegrand a t :=
  cos_four_div_pi_le_erfHyperbolaRealIntegrand_Icc ha hx ⟨ht.1.le, ht.2.le⟩

/-- Nonnegativity of the hyperbolic-branch integral `∫ t in a..x, erfHyperbolaRealIntegrand a t`
when `0 ≤ a ≤ x ≤ √(2 / π)`. -/
theorem integral_erfHyperbolaRealIntegrand_nonneg {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) :
    0 ≤ ∫ t in a..x, erfHyperbolaRealIntegrand a t :=
  intervalIntegral.integral_nonneg hax fun _ ht ↦ erfHyperbolaRealIntegrand_nonneg ha hx ht

/-- Strict positivity of the hyperbolic-branch integral `∫ t in a..x, erfHyperbolaRealIntegrand a t`
when `0 ≤ a < x ≤ √(2 / π)`. -/
theorem integral_erfHyperbolaRealIntegrand_pos {a x : ℝ} (ha : 0 ≤ a) (hax : a < x)
    (hx : x ≤ Real.sqrt (2 / Real.pi)) :
    0 < ∫ t in a..x, erfHyperbolaRealIntegrand a t := by
  have hle : ∫ t in a..x, Real.cos (4 / Real.pi) ≤ ∫ t in a..x, erfHyperbolaRealIntegrand a t :=
    intervalIntegral.integral_mono_on hax.le intervalIntegrable_const
      (intervalIntegrable_erfHyperbolaRealIntegrand ha hax.le)
      fun _ ht ↦ cos_four_div_pi_le_erfHyperbolaRealIntegrand_Icc ha hx ht
  have hconst : ∫ _ in a..x, Real.cos (4 / Real.pi) = (x - a) * Real.cos (4 / Real.pi) := by
    simp [smul_eq_mul]
  rw [hconst] at hle
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hax) cos_four_div_pi_pos) hle

/-! ### Main Proposition, equality characterization, and zero-free corollary -/

private lemma re_erf_pos_of_nonneg_im {z : ℂ} (him : 0 ≤ z.im) (hle : z.im ≤ z.re)
    (hne : z ≠ 0) : 0 < (erf z).re := by
  have hre_pos : 0 < z.re := by
    have hre_nn : 0 ≤ z.re := him.trans hle
    rcases eq_or_lt_of_le hre_nn with hre0 | hre_lt
    · exfalso
      apply hne
      apply Complex.ext
      · exact hre0.symm
      · simp; linarith
    · exact hre_lt
  by_cases hgt : Real.sqrt (2 / Real.pi) < z.re
  · exact re_erf_pos_of_re_gt_sqrt_two_div_pi hgt (by rwa [abs_of_nonneg him])
  · have hx : z.re ≤ Real.sqrt (2 / Real.pi) := not_lt.mp hgt
    let a : ℝ := Real.sqrt (z.re ^ 2 - z.im ^ 2)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hax : a ≤ z.re := by
      dsimp only [a]
      rw [Real.sqrt_le_iff]
      exact ⟨hre_pos.le, by nlinarith [sq_nonneg z.im]⟩
    have hdecomp := re_erf_eq_easyPart_add_realPart him hle
    dsimp only at hdecomp
    change (erf z).re =
      TauCeti.Real.erf a +
        2 * Real.exp (-a ^ 2) / Real.sqrt Real.pi *
          ∫ t in a..z.re, erfHyperbolaRealIntegrand a t at hdecomp
    rw [hdecomp]
    have hpref_pos : 0 < 2 * Real.exp (-a ^ 2) / Real.sqrt Real.pi := by positivity
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hax_lt : a < z.re := lt_of_eq_of_lt ha0.symm hre_pos
      have hint_pos := integral_erfHyperbolaRealIntegrand_pos ha hax_lt hx
      have herf_nn : 0 ≤ TauCeti.Real.erf a := TauCeti.Real.erf_nonneg ha
      linarith [mul_pos hpref_pos hint_pos]
    · have herf_pos : 0 < TauCeti.Real.erf a := TauCeti.Real.erf_pos ha_pos
      have hint_nn := integral_erfHyperbolaRealIntegrand_nonneg ha hax hx
      linarith [mul_nonneg hpref_pos.le hint_nn]

/-- Strict positivity of `(Complex.erf z).re` on
`Papers.arxiv_2101_07369.erfNonnegReSector \ {0}`. -/
theorem re_erf_pos_of_mem_erfNonnegReSector_ne_zero {z : ℂ} (hz : z ∈ erfNonnegReSector)
    (hne : z ≠ 0) : 0 < (erf z).re := by
  have hle : |z.im| ≤ z.re := mem_erfNonnegReSector_iff.mp hz
  rcases le_total 0 z.im with him | him
  · exact re_erf_pos_of_nonneg_im him ((le_abs_self z.im).trans hle) hne
  · rw [← erf_conj_re]
    refine re_erf_pos_of_nonneg_im (by simp [him]) ?_ ?_
    · simp only [Complex.conj_im, Complex.conj_re]
      exact (neg_le_abs z.im).trans hle
    · simpa using hne

/-- Nonnegativity of `(Complex.erf z).re` on `Papers.arxiv_2101_07369.erfNonnegReSector`. -/
theorem re_erf_nonneg_of_mem_erfNonnegReSector {z : ℂ} (hz : z ∈ erfNonnegReSector) :
    0 ≤ (erf z).re := by
  rcases eq_or_ne z 0 with rfl | hne
  · simp
  · exact (re_erf_pos_of_mem_erfNonnegReSector_ne_zero hz hne).le

/-- Characterization of equality `(Complex.erf z).re = 0` on
`Papers.arxiv_2101_07369.erfNonnegReSector`: `(erf z).re = 0 ↔ z = 0`. -/
theorem re_erf_eq_zero_iff_of_mem_erfNonnegReSector {z : ℂ} (hz : z ∈ erfNonnegReSector) :
    (erf z).re = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (re_erf_pos_of_mem_erfNonnegReSector_ne_zero hz hne).ne' h
  · rintro rfl
    simp

/-- Sector lower bound for the complementary error function: for every
`z ∈ Papers.arxiv_2101_07369.erfcNonnegReSector`, `1 ≤ (Complex.erfc z).re`. -/
theorem one_le_re_erfc_of_mem_erfcNonnegReSector {z : ℂ} (hz : z ∈ erfcNonnegReSector) :
    1 ≤ (erfc z).re := by
  have hneg : -z ∈ erfNonnegReSector := neg_mem_erfNonnegReSector_iff.mpr hz
  have hre : 0 ≤ (erf (-z)).re := re_erf_nonneg_of_mem_erfNonnegReSector hneg
  rw [erfc_def, erf_neg] at *
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re] at *
  linarith

/-- Nonpositivity of `(Complex.erf z).re` on `Papers.arxiv_2101_07369.erfcNonnegReSector`,
equivalent to `1 ≤ (Complex.erfc z).re` via `Complex.erfc z = 1 - Complex.erf z`. -/
theorem re_erf_nonpos_of_mem_erfcNonnegReSector {z : ℂ} (hz : z ∈ erfcNonnegReSector) :
    (Complex.erf z).re ≤ 0 := by
  have h := one_le_re_erfc_of_mem_erfcNonnegReSector hz
  rw [Complex.erfc_def, Complex.sub_re, Complex.one_re] at h
  linarith

/-- Counterexample showing `(Complex.erf z).re ≥ 0` fails on
`Papers.arxiv_2101_07369.erfcNonnegReSector`: at `z = -1`, `-1` lies in the sector and
`(Complex.erf (-1)).re < 0`. -/
theorem re_erf_neg_one_lt_zero :
    (-1 : ℂ) ∈ erfcNonnegReSector ∧ (Complex.erf (-1)).re < 0 := by
  refine ⟨neg_one_mem_erfcNonnegReSector, ?_⟩
  rw [Complex.erf_neg, Complex.neg_re, ← Complex.ofReal_one, Complex.erf_ofReal,
    Complex.ofReal_re]
  linarith [TauCeti.Real.erf_pos one_pos]

/-- Strict inequality on `Papers.arxiv_2101_07369.erfcNonnegReSector \ {0}`: if
`z ∈ Papers.arxiv_2101_07369.erfcNonnegReSector` and `z ≠ 0`, then
`1 < (Complex.erfc z).re`. -/
theorem one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero {z : ℂ} (hz : z ∈ erfcNonnegReSector)
    (hne : z ≠ 0) : 1 < (erfc z).re := by
  have hneg : -z ∈ erfNonnegReSector := neg_mem_erfNonnegReSector_iff.mpr hz
  have hre : 0 < (erf (-z)).re :=
    re_erf_pos_of_mem_erfNonnegReSector_ne_zero hneg (neg_ne_zero.mpr hne)
  rw [erfc_def, erf_neg] at *
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re] at *
  linarith

/-- Equality characterization in the Main Proposition: for
`z ∈ Papers.arxiv_2101_07369.erfcNonnegReSector`, `(Complex.erfc z).re = 1 ↔ z = 0`. -/
theorem re_erfc_eq_one_iff_of_mem_erfcNonnegReSector {z : ℂ} (hz : z ∈ erfcNonnegReSector) :
    (erfc z).re = 1 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero hz hne).ne' h
  · rintro rfl
    simp

/-- Angular strict real-part bound: if `3 * π / 4 ≤ |z.arg|`, then `1 < (Complex.erfc z).re`.
(Note that `|0.arg| = 0 < 3 * π / 4`, so the hypothesis automatically excludes `z = 0`.) -/
theorem one_lt_re_erfc_of_three_pi_div_four_le_abs_arg {z : ℂ}
    (hz : 3 * Real.pi / 4 ≤ |z.arg|) : 1 < (erfc z).re := by
  have hne : z ≠ 0 := by
    rintro rfl
    simp only [Complex.arg_zero, abs_zero] at hz
    linarith [Real.pi_pos]
  exact one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero
    ((mem_erfcNonnegReSector_iff_ne_zero hne).mpr hz) hne

/-- Zero-free corollary (strengthening Elbert–Laforgia 2008): `Complex.erfc` does not vanish on
`Papers.arxiv_2101_07369.erfcNonnegReSector`. -/
theorem erfc_ne_zero_of_mem_erfcNonnegReSector {z : ℂ} (hz : z ∈ erfcNonnegReSector) :
    erfc z ≠ 0 := by
  intro hzero
  have h1 := one_le_re_erfc_of_mem_erfcNonnegReSector hz
  rw [hzero, Complex.zero_re] at h1
  linarith

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Equality witness at the origin in `Papers.arxiv_2101_07369.erfcNonnegReSector`:
`0` lies in the sector and `(Complex.erfc 0).re = 1`. -/
theorem erfcNonnegReSector_zero_witness :
    (0 : ℂ) ∈ erfcNonnegReSector ∧ (Complex.erfc 0).re = 1 :=
  ⟨zero_mem_erfcNonnegReSector, by simp⟩

/-- Strict boundary witness on `Papers.arxiv_2101_07369.erfcNonnegReSector`:
`-1 + Complex.I` lies in the sector, is nonzero, and satisfies `1 < (Complex.erfc (-1 + I)).re`. -/
theorem erfcNonnegReSector_strict_witness :
    (-1 + I : ℂ) ∈ erfcNonnegReSector ∧ (-1 + I : ℂ) ≠ 0 ∧ 1 < (Complex.erfc (-1 + I)).re := by
  have hne : (-1 + I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  exact ⟨neg_one_add_I_mem_erfcNonnegReSector, hne,
    one_lt_re_erfc_of_mem_erfcNonnegReSector_ne_zero neg_one_add_I_mem_erfcNonnegReSector hne⟩

/-- Sharpness witness outside `Papers.arxiv_2101_07369.erfcNonnegReSector`:
`1` lies outside the sector and satisfies `(Complex.erfc 1).re < 1`. -/
theorem erfcNonnegReSector_sharpness_witness :
    (1 : ℂ) ∉ erfcNonnegReSector ∧ (Complex.erfc 1).re < 1 := by
  refine ⟨not_one_mem_erfcNonnegReSector, ?_⟩
  rw [← Complex.ofReal_one, Complex.erfc_ofReal, Complex.ofReal_re, TauCeti.Real.erfc_def]
  linarith [TauCeti.Real.erf_pos one_pos]

end Papers.arxiv_2101_07369

end
