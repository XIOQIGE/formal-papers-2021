module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cira E. G. Otiniano, Roberto Vila, Pedro C.
   Brom, Marcelo Bourguignon, "On the bimodal Gumbel model with application to environmental
   data", arXiv:2106.10398 (v1), https://arxiv.org/abs/2106.10398. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10398.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Cdf.Density

/-!
# The Bimodal Gumbel (BG) Distribution: Modes, Bimodality, and Hazard Rate

This module formalizes Subsections 3.4 and 3.5 of `arXiv:2106.10398v1` ("On the bimodal Gumbel
model with application to environmental data" by Cira E. G. Otiniano, Roberto Vila, Pedro C.
Brom, and Marcelo Bourguignon): the log-derivative `g(x)`, the parameter regime `C`, the set `D`
and its corrected counterpart, existence and uniqueness of the three critical points, bimodality
of the BG density, and monotonicity properties of the survival and hazard rate functions.

## Main declarations

* `Papers.arxiv_2106_10398.bgLogDeriv`: log-derivative $g(x) = f'_{\mathrm{BG}} /
  f_{\mathrm{BG}}$.
* `Papers.arxiv_2106_10398.hasDerivAt_bgPDFReal`, `deriv_bgPDFReal_eq`: derivative identity
  $f'_{\mathrm{BG}}(x) = f_{\mathrm{BG}}(x)\, g(x)$.
* `Papers.arxiv_2106_10398.bgLogDerivDerivTrue`, `hasDerivAt_bgLogDeriv`: exact derivative
  $g'(x)$.
* `Papers.arxiv_2106_10398.isLocalMax_bgPDFReal_implies_bgLogDeriv_eq_zero`,
  `Papers.arxiv_2106_10398.exists_root_one_one_two_isLocalMin_not_isLocalMax`: necessary condition
  for modes and explicit refutation of the converse sufficiency claim at $(\mu,\sigma,\delta) =
  (1, 1, 2)$.
* `Papers.arxiv_2106_10398.CSet`, `mem_CSet_one_one`, `two_mem_CSet_one_one`: parameter set
  $\mathcal{C}$ and explicit witnesses.
* `Papers.arxiv_2106_10398.DSet`, `DSetTrue`, `DSetTrue_subset_DSet`,
  `nine_tenths_mem_DSet_one_one_two`, `nine_tenths_notMem_DSetTrue_one_one_two`: printed set
  $\mathcal{D}$, corrected positivity set for $g'$, strict inclusion, and boundary witnesses.
* `Papers.arxiv_2106_10398.exists_three_roots_of_mem_CSet`,
  `Papers.arxiv_2106_10398.unique_roots_of_mem_CSet`,
  `Papers.arxiv_2106_10398.bgPDFReal_bimodal`: existence and global uniqueness of the three
  roots $r_1 < r_2 < r_3$ under $(\mu, \sigma, \delta) \in \mathcal{C}$ alone, strict
  monotonicity intervals, exact characterization of local maxima and minimum, and non-vacuity at
  $(1, 1, 2)$.
* `Papers.arxiv_2106_10398.bgSurvival`, `bgHazard`, `strictMonoOn_bgHazard_Iic_r1`,
  `strictMonoOn_bgHazard_Icc_r2_r3`, `not_antitoneOn_bgHazard_DSet`: survival and hazard rate
  functions, increasing hazard intervals, and refutation of decreasing hazard on $\mathcal{D}$.

## Source correspondence

* Subsection 3.4 (Proposition 2, `\eqref{g-def-0}`, `\eqref{f-der-relation}`): `bgLogDeriv`,
  `hasDerivAt_bgPDFReal`, `deriv_bgPDFReal_eq`, `isLocalMax_bgPDFReal_implies_bgLogDeriv_eq_zero`,
  `exists_root_one_one_two_isLocalMin_not_isLocalMax`.
* Subsection 3.4 (`\eqref{cond1}`–`\eqref{cond4}`, `Remark \ref{rem-C}`): `CSet`,
  `mem_CSet_one_one`, `two_mem_CSet_one_one`.
* Subsection 3.4 (`Lemma \ref{lemma-existence}`): `exists_three_roots_of_mem_CSet`.
* Subsection 3.4 (`Remark \ref{remark-D}`): `DSet`, `DSetTrue`, `DSetTrue_subset_DSet`,
  `Icc_half_three_quarters_subset_DSetTrue`, `Icc_point_two_point_85_subset_DSet`.
* Subsection 3.4 (`Lemma \ref{lemma-existence-1}`, `Theorem \ref{Bimodality}`):
  `unique_roots_of_mem_CSet`, `unique_roots_of_roots_of_mem_CSet`, `bgPDFReal_bimodal`,
  `bgPDFReal_bimodal_of_mem_DSet`, `bgPDFReal_one_one_two_bimodal`.
* Subsection 3.5 (`Proposition`, survival and hazard rate): `bgSurvival`, `bgHazard`,
  `bgSurvival_pos`, `strictAnti_bgSurvival`, `strictMonoOn_bgHazard_Iic_r1`,
  `strictMonoOn_bgHazard_Icc_r2_r3`, `not_antitoneOn_bgHazard_DSet`,
  `not_antitoneOn_bgHazard_DSetTrue`.

## Formalization Notes

* **Subsection 3.4, Proposition 2 (line 609)**: The source states that $x \in \mathbb{R}$ is a
  mode *if* $g(x) = 0$. Being a root of $g$ is necessary for a local maximum of $f_{\mathrm{BG}}$,
  not sufficient: at $(\mu,\sigma,\delta) = (1, 1, 2) \in \mathcal{C}$, the root
  $r_2 \in (1/4, 1/2)$ satisfies $g'(r_2) > 0$ and is a strict local minimum of $f_{\mathrm{BG}}$,
  proved in `exists_root_one_one_two_isLocalMin_not_isLocalMax`.
* **Subsection 3.4, definition of $\mathcal{D}$ and $g'$ (lines 716–722 and 737–744)**: The printed
  formula for $g'(x)$ omits the square on the denominator $((1 - \delta x)^2 + 1)^2$, so the
  resulting set $\mathcal{D}$ strictly contains the true positivity set `{x | 0 < g'(x)}`: at
  $(\mu,\sigma,\delta,x) = (1, 1, 2, 9/10)$, `9/10 ∈ DSet 1 1 2` while
  `bgLogDerivDerivTrue 1 1 2 (9/10) < 0` (`nine_tenths_mem_DSet_one_one_two` and
  `nine_tenths_notMem_DSetTrue_one_one_two`). Moreover, uniqueness of $r_2$ and bimodality hold
  for every $(\mu,\sigma,\delta) \in \mathcal{C}$ without requiring $r_2 \in \mathcal{D}$.
* **Subsection 3.5, Hazard Proposition item 2 (line 816)**: Item 2 claims that the hazard rate
  $H_{\mathrm{BG}}$ is decreasing on $\mathcal{D}$ by applying Glaser (1980) with the wrong sign
  on $\eta = -f'/f = -g$ and treating local sign of $\eta'$ as implying monotonicity of $H$. At
  $(\mu,\sigma,\delta) = (1, 1, 2)$, both $1/2$ and $3/4$ lie in
  $\mathcal{D}_{\mathrm{true}} \cap [r_2, r_3] \subseteq \mathcal{D}$, so Item 1 gives
  $H_{\mathrm{BG}}(1/2) < H_{\mathrm{BG}}(3/4)$, refuting decreasing monotonicity on both
  `DSet 1 1 2` and `DSetTrue 1 1 2` (`not_antitoneOn_bgHazard_DSet` and
  `not_antitoneOn_bgHazard_DSetTrue`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2106_10398

/-! ### Log-derivative `g(x)`, derivatives, and critical-point condition -/

/-- Log-derivative $g(x) = (\exp(-((x - \mu) / \sigma)) - 1) / \sigma -
2\delta(1 - \delta x) / ((1 - \delta x)^2 + 1)$ of the bimodal Gumbel density. -/
@[expose] def bgLogDeriv (μ σ δ x : ℝ) : ℝ :=
  (Real.exp (-((x - μ) / σ)) - 1) / σ - 2 * δ * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1)

/-- Unfolding lemma for `bgLogDeriv`. -/
theorem bgLogDeriv_def (μ σ δ x : ℝ) :
    bgLogDeriv μ σ δ x =
      (Real.exp (-((x - μ) / σ)) - 1) / σ -
        2 * δ * (1 - δ * x) / ((1 - δ * x) ^ 2 + 1) := rfl

/-- At `δ = 0`, `bgLogDeriv` reduces to the log-derivative of the standard Gumbel density. -/
@[simp, grind =]
theorem bgLogDeriv_delta_zero (μ σ x : ℝ) :
    bgLogDeriv μ σ 0 x = (Real.exp (-((x - μ) / σ)) - 1) / σ := by
  rw [bgLogDeriv_def]
  ring

/-- The log-derivative `bgLogDeriv μ σ δ` is continuous on `ℝ`. -/
theorem continuous_bgLogDeriv (μ σ δ : ℝ) : Continuous (bgLogDeriv μ σ δ) := by
  unfold bgLogDeriv
  refine Continuous.sub (by fun_prop) ?_
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity

private lemma hasDerivAt_neg_shift_div (μ σ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -((y - μ) / σ)) (-(1 / σ)) x :=
  (((hasDerivAt_id x).sub_const μ).div_const σ).fun_neg

/-- Exact derivative `HasDerivAt` of `bgPDFReal μ σ δ` when `0 < σ`. -/
theorem hasDerivAt_bgPDFReal {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    HasDerivAt (bgPDFReal μ σ δ) (bgPDFReal μ σ δ x * bgLogDeriv μ σ δ x) x := by
  have heq : bgPDFReal μ σ δ = fun y ↦
      ((1 - δ * y) ^ 2 + 1) *
        (Real.exp (-((y - μ) / σ)) * Real.exp (-Real.exp (-((y - μ) / σ))) / σ) /
        partitionZ μ σ δ := by
    ext y
    rw [bgPDFReal_of_pos hσ, TauCeti.Probability.gumbelPDFReal_of_pos hσ]
  rw [heq]
  have hexp1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((y - μ) / σ)))
      (Real.exp (-((x - μ) / σ)) * -(1 / σ)) x := (hasDerivAt_neg_shift_div μ σ x).exp
  have hexp2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-Real.exp (-((y - μ) / σ))))
      (Real.exp (-Real.exp (-((x - μ) / σ))) *
        -(Real.exp (-((x - μ) / σ)) * -(1 / σ))) x := hexp1.fun_neg.exp
  have hgumbel : HasDerivAt
      (fun y : ℝ ↦ Real.exp (-((y - μ) / σ)) * Real.exp (-Real.exp (-((y - μ) / σ))) / σ)
      ((Real.exp (-((x - μ) / σ)) * -(1 / σ) * Real.exp (-Real.exp (-((x - μ) / σ))) +
        Real.exp (-((x - μ) / σ)) *
          (Real.exp (-Real.exp (-((x - μ) / σ))) *
            -(Real.exp (-((x - μ) / σ)) * -(1 / σ)))) / σ) x :=
    (hexp1.fun_mul hexp2).div_const σ
  have hquad : HasDerivAt (fun y : ℝ ↦ (1 - δ * y) ^ 2 + 1) (-2 * δ * (1 - δ * x)) x := by
    have hw : HasDerivAt (fun y : ℝ ↦ 1 - δ * y) (-δ) x := by
      simpa using ((hasDerivAt_id x).const_mul δ).const_sub 1
    exact ((hw.fun_pow 2).add_const 1).congr_deriv (by ring)
  refine ((hquad.fun_mul hgumbel).div_const (partitionZ μ σ δ)).congr_deriv ?_
  dsimp only
  rw [bgLogDeriv_def]
  have hden : (1 - δ * x) ^ 2 + 1 ≠ 0 := by positivity
  have hZ : partitionZ μ σ δ ≠ 0 := (partitionZ_pos μ σ δ).ne'
  field_simp [hσ.ne', hden, hZ]
  ring

/-- Derivative identity `deriv (bgPDFReal μ σ δ) x = bgPDFReal μ σ δ x * bgLogDeriv μ σ δ x`
for positive scale `0 < σ`. -/
theorem deriv_bgPDFReal_eq {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    deriv (bgPDFReal μ σ δ) x = bgPDFReal μ σ δ x * bgLogDeriv μ σ δ x :=
  (hasDerivAt_bgPDFReal hσ μ δ x).deriv

/-- `bgPDFReal μ σ δ` is differentiable on `ℝ` for every `(μ, σ, δ)`. -/
theorem differentiable_bgPDFReal (μ σ δ : ℝ) : Differentiable ℝ (bgPDFReal μ σ δ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · have hzero : bgPDFReal μ σ δ = fun _ ↦ 0 := funext (bgPDFReal_of_nonpos hσ μ δ)
    rw [hzero]
    exact differentiable_const 0
  · exact fun x ↦ (hasDerivAt_bgPDFReal hσ μ δ x).differentiableAt

/-- `bgPDFReal μ σ δ` is continuous on `ℝ` for every `(μ, σ, δ)`. -/
theorem continuous_bgPDFReal (μ σ δ : ℝ) : Continuous (bgPDFReal μ σ δ) :=
  (differentiable_bgPDFReal μ σ δ).continuous

/-- True derivative $g'(x)$ of `bgLogDeriv μ σ δ`, with the squared denominator
`((1 - δ * x) ^ 2 + 1) ^ 2`. -/
@[expose] def bgLogDerivDerivTrue (μ σ δ x : ℝ) : ℝ :=
  -Real.exp (-((x - μ) / σ)) / σ ^ 2 +
    2 * δ ^ 2 * (1 - (1 - δ * x) ^ 2) / ((1 - δ * x) ^ 2 + 1) ^ 2

/-- Unfolding lemma for `bgLogDerivDerivTrue`. -/
theorem bgLogDerivDerivTrue_def (μ σ δ x : ℝ) :
    bgLogDerivDerivTrue μ σ δ x =
      -Real.exp (-((x - μ) / σ)) / σ ^ 2 +
        2 * δ ^ 2 * (1 - (1 - δ * x) ^ 2) / ((1 - δ * x) ^ 2 + 1) ^ 2 := rfl

/-- Exact derivative `HasDerivAt` of `bgLogDeriv μ σ δ` for `0 < σ`. -/
theorem hasDerivAt_bgLogDeriv {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    HasDerivAt (bgLogDeriv μ σ δ) (bgLogDerivDerivTrue μ σ δ x) x := by
  have ht1 : HasDerivAt (fun y : ℝ ↦ (Real.exp (-((y - μ) / σ)) - 1) / σ)
      (Real.exp (-((x - μ) / σ)) * -(1 / σ) / σ) x :=
    (((hasDerivAt_neg_shift_div μ σ x).exp).sub_const 1).div_const σ
  have hw : HasDerivAt (fun y : ℝ ↦ 1 - δ * y) (-δ) x := by
    simpa using ((hasDerivAt_id x).const_mul δ).const_sub 1
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * δ * (1 - δ * y)) (2 * δ * -δ) x :=
    hw.const_mul (2 * δ)
  have hden : HasDerivAt (fun y : ℝ ↦ (1 - δ * y) ^ 2 + 1)
      (2 * (1 - δ * x) ^ 1 * -δ) x :=
    ((hw.fun_pow 2).add_const 1).congr_deriv (by ring)
  have hden_ne : (1 - δ * x) ^ 2 + 1 ≠ 0 := by positivity
  refine (ht1.fun_sub (hnum.fun_div hden hden_ne)).congr_deriv ?_
  rw [bgLogDerivDerivTrue_def]
  field_simp [hσ.ne', hden_ne]
  ring

/-- Exact derivative value `deriv (bgLogDeriv μ σ δ) x = bgLogDerivDerivTrue μ σ δ x`
for `0 < σ`. -/
theorem deriv_bgLogDeriv_eq {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    deriv (bgLogDeriv μ σ δ) x = bgLogDerivDerivTrue μ σ δ x :=
  (hasDerivAt_bgLogDeriv hσ μ δ x).deriv

/-- `bgLogDeriv μ σ δ` is differentiable on `ℝ` for `0 < σ`. -/
theorem differentiable_bgLogDeriv {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    Differentiable ℝ (bgLogDeriv μ σ δ) :=
  fun x ↦ (hasDerivAt_bgLogDeriv hσ μ δ x).differentiableAt

/-- Necessary condition for a mode: for `0 < σ`, every local maximum of `bgPDFReal μ σ δ`
is a root of `bgLogDeriv μ σ δ`. -/
theorem isLocalMax_bgPDFReal_implies_bgLogDeriv_eq_zero {σ : ℝ} (hσ : 0 < σ) {μ δ x : ℝ}
    (hmax : IsLocalMax (bgPDFReal μ σ δ) x) : bgLogDeriv μ σ δ x = 0 := by
  have hzero := hmax.hasDerivAt_eq_zero (hasDerivAt_bgPDFReal hσ μ δ x)
  exact (mul_eq_zero.mp hzero).resolve_left (bgPDFReal_pos hσ μ δ x).ne'

/-- Necessary condition for any local extremum: for `0 < σ`, every local extremum of
`bgPDFReal μ σ δ` is a root of `bgLogDeriv μ σ δ`. -/
theorem isLocalExtr_bgPDFReal_implies_bgLogDeriv_eq_zero {σ : ℝ} (hσ : 0 < σ) {μ δ x : ℝ}
    (hextr : IsLocalExtr (bgPDFReal μ σ δ) x) : bgLogDeriv μ σ δ x = 0 := by
  have hzero := hextr.hasDerivAt_eq_zero (hasDerivAt_bgPDFReal hσ μ δ x)
  exact (mul_eq_zero.mp hzero).resolve_left (bgPDFReal_pos hσ μ δ x).ne'

private lemma not_isLocalMax_of_right_gt {f : ℝ → ℝ} {r b : ℝ} (hrb : r < b)
    (hgt : ∀ x ∈ Set.Ioo r b, f r < f x) : ¬ IsLocalMax f r := by
  intro hmax
  obtain ⟨a, b', ⟨ha, hb'⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmax
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hb' hrb)
  exact not_lt_of_ge (hab ⟨ha.trans hc1, hc2.trans_le (min_le_left _ _)⟩)
    (hgt c ⟨hc1, hc2.trans_le (min_le_right _ _)⟩)

private lemma not_isLocalMin_of_right_lt {f : ℝ → ℝ} {r b : ℝ} (hrb : r < b)
    (hlt : ∀ x ∈ Set.Ioo r b, f x < f r) : ¬ IsLocalMin f r := by
  intro hmin
  obtain ⟨a, b', ⟨ha, hb'⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmin
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hb' hrb)
  exact not_lt_of_ge (hab ⟨ha.trans hc1, hc2.trans_le (min_le_left _ _)⟩)
    (hlt c ⟨hc1, hc2.trans_le (min_le_right _ _)⟩)

private lemma exp_three_quarters_lt_five_halves : Real.exp (3 / 4 : ℝ) < 5 / 2 := by
  have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (3 / 4 : ℝ) ^ 4 < (5 / 2 : ℝ) ^ 4 := by
    calc
      Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp ((4 : ℕ) * (3 / 4 : ℝ)) := by rw [Real.exp_nat_mul]
      _ = Real.exp (1 + 1 + 1 : ℝ) := by norm_num
      _ = Real.exp 1 ^ 3 := by rw [Real.exp_add, Real.exp_add]; ring
      _ < (272 / 100 : ℝ) ^ 3 := by gcongr
      _ < (5 / 2 : ℝ) ^ 4 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow

private lemma exp_half_lt_seventeen_tenths : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
  have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (1 / 2 : ℝ) ^ 2 < (17 / 10 : ℝ) ^ 2 := by
    calc
      Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) := by rw [Real.exp_nat_mul]
      _ = Real.exp 1 := by norm_num
      _ < (272 / 100 : ℝ) := h1
      _ < (17 / 10 : ℝ) ^ 2 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow

private lemma bg_deriv_second_term_ge_of_sq_le {x : ℝ} (hw : (1 - 2 * x) ^ 2 ≤ 1 / 4) :
    (96 / 25 : ℝ) ≤ 2 * 2 ^ 2 * (1 - (1 - 2 * x) ^ 2) / ((1 - 2 * x) ^ 2 + 1) ^ 2 := by
  have hnum : (3 / 4 : ℝ) ≤ 1 - (1 - 2 * x) ^ 2 := by linarith
  have hden : ((1 - 2 * x) ^ 2 + 1) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    have h1 : (1 - 2 * x) ^ 2 + 1 ≤ 5 / 4 := by linarith
    nlinarith [sq_nonneg (1 - 2 * x)]
  rw [le_div_iff₀ (by positivity)]
  have h1 : 96 / 25 * ((1 - 2 * x) ^ 2 + 1) ^ 2 ≤ 96 / 25 * (5 / 4 : ℝ) ^ 2 := by gcongr
  have h2 : (96 / 25 : ℝ) * (5 / 4 : ℝ) ^ 2 = 6 := by norm_num
  linarith

/-- On `[1/4, 1/2]` with `(μ, σ, δ) = (1, 1, 2)`, the true derivative `bgLogDerivDerivTrue` is
strictly positive. -/
theorem bgLogDerivDerivTrue_one_one_two_pos_on_Icc :
    ∀ x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), 0 < bgLogDerivDerivTrue 1 1 2 x := by
  intro x hx
  rw [bgLogDerivDerivTrue_def]
  have hw0 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
  have hw1 : 1 - 2 * x ≤ 1 / 2 := by linarith [hx.1]
  have hterm2 := bg_deriv_second_term_ge_of_sq_le (by nlinarith : (1 - 2 * x) ^ 2 ≤ 1 / 4)
  have hexp : Real.exp (-((x - 1) / 1)) < 5 / 2 :=
    (Real.exp_le_exp.mpr (by linarith [hx.1] : -((x - 1) / 1) ≤ 3 / 4)).trans_lt
      exp_three_quarters_lt_five_halves
  rw [show -((x - 1) / 1) = 1 - x by ring] at hexp
  norm_num at hterm2 ⊢
  linarith

/-- At `(μ, σ, δ) = (1, 1, 2)`, `bgLogDeriv` is strictly negative at `1 / 4`. -/
theorem bgLogDeriv_one_one_two_quarter_neg : bgLogDeriv 1 1 2 (1 / 4) < 0 := by
  rw [bgLogDeriv_def]
  have hexp : Real.exp (3 / 4 : ℝ) < 5 / 2 := exp_three_quarters_lt_five_halves
  norm_num
  linarith

/-- At `(μ, σ, δ) = (1, 1, 2)`, `bgLogDeriv` is strictly positive at `1 / 2`. -/
theorem bgLogDeriv_one_one_two_half_pos : 0 < bgLogDeriv 1 1 2 (1 / 2) := by
  rw [bgLogDeriv_def]
  norm_num

/-- Counterexample refuting sufficiency of `bgLogDeriv μ σ δ x = 0` for being a mode: at
`(μ, σ, δ) = (1, 1, 2)`, there exists a root `r₂ ∈ (1/4, 1/2)` of `bgLogDeriv` where
`0 < bgLogDerivDerivTrue 1 1 2 r₂`, so `r₂` is a strict local minimum of `bgPDFReal 1 1 2` and is
neither a local maximum nor a global mode. -/
theorem exists_root_one_one_two_isLocalMin_not_isLocalMax :
    ∃ r₂ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      bgLogDeriv 1 1 2 r₂ = 0 ∧
      0 < bgLogDerivDerivTrue 1 1 2 r₂ ∧
      IsLocalMin (bgPDFReal 1 1 2) r₂ ∧
      (∀ x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), x ≠ r₂ → bgPDFReal 1 1 2 r₂ < bgPDFReal 1 1 2 x) ∧
      ¬ IsLocalMax (bgPDFReal 1 1 2) r₂ ∧
      ¬ IsMaxOn (bgPDFReal 1 1 2) Set.univ r₂ := by
  have hcont : ContinuousOn (bgLogDeriv 1 1 2) (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    (continuous_bgLogDeriv 1 1 2).continuousOn
  obtain ⟨r₂, hr₂_mem, hr₂_root⟩ := intermediate_value_Ioo (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hcont ⟨bgLogDeriv_one_one_two_quarter_neg, bgLogDeriv_one_one_two_half_pos⟩
  have hg_mono : StrictMonoOn (bgLogDeriv 1 1 2) (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
    rw [deriv_bgLogDeriv_eq zero_lt_one]
    exact bgLogDerivDerivTrue_one_one_two_pos_on_Icc x (interior_subset hx)
  have hf_anti : StrictAntiOn (bgPDFReal 1 1 2) (Set.Icc (1 / 4 : ℝ) r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_bgPDFReal 1 1 2).continuousOn
      fun x hx ↦ ?_
    rw [deriv_bgPDFReal_eq zero_lt_one]
    rw [interior_Icc] at hx
    have hgx : bgLogDeriv 1 1 2 x < 0 := by
      rw [← hr₂_root]
      exact hg_mono ⟨hx.1.le, hx.2.le.trans hr₂_mem.2.le⟩ ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩ hx.2
    exact mul_neg_of_pos_of_neg (bgPDFReal_pos zero_lt_one 1 2 x) hgx
  have hf_mono : StrictMonoOn (bgPDFReal 1 1 2) (Set.Icc r₂ (1 / 2 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_bgPDFReal 1 1 2).continuousOn
      fun x hx ↦ ?_
    rw [deriv_bgPDFReal_eq zero_lt_one]
    rw [interior_Icc] at hx
    have hgx : 0 < bgLogDeriv 1 1 2 x := by
      rw [← hr₂_root]
      exact hg_mono ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩ ⟨hr₂_mem.1.le.trans hx.1.le, hx.2.le⟩ hx.1
    exact mul_pos (bgPDFReal_pos zero_lt_one 1 2 x) hgx
  have hstrict :
      ∀ x ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), x ≠ r₂ → bgPDFReal 1 1 2 r₂ < bgPDFReal 1 1 2 x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hf_anti ⟨hx.1.le, hlt.le⟩ ⟨hr₂_mem.1.le, le_rfl⟩ hlt
    · exact hf_mono ⟨le_rfl, hr₂_mem.2.le⟩ ⟨hgt.le, hx.2.le⟩ hgt
  have hmin : IsLocalMin (bgPDFReal 1 1 2) r₂ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hr₂_mem.1 hr₂_mem.2) fun x hx ↦ ?_
    rcases eq_or_ne x r₂ with rfl | hne
    · exact le_rfl
    · exact (hstrict x hx hne).le
  have hnot_max : ¬ IsLocalMax (bgPDFReal 1 1 2) r₂ :=
    not_isLocalMax_of_right_gt hr₂_mem.2 fun x hx ↦
      hstrict x ⟨hr₂_mem.1.trans hx.1, hx.2⟩ hx.1.ne'
  have hnot_global : ¬ IsMaxOn (bgPDFReal 1 1 2) Set.univ r₂ := fun hglob ↦
    hnot_max (hglob.isLocalMax Filter.univ_mem)
  exact ⟨r₂, hr₂_mem, hr₂_root,
    bgLogDerivDerivTrue_one_one_two_pos_on_Icc r₂ ⟨hr₂_mem.1.le, hr₂_mem.2.le⟩,
    hmin, hstrict, hnot_max, hnot_global⟩

/-! ### Parameter sets `CSet` and `DSet` -/

/-- Parameter regime $\mathcal{C} \subset \mathbb{R} \times (0, +\infty) \times \mathbb{R}$
defined by the four inequalities guaranteeing bimodality of the BG distribution. -/
@[expose] def CSet : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ |
    0 < p.2.1 ∧
    max 1 ((Real.exp (p.1 / p.2.1) - 1) / p.2.1) < p.2.2 ∧
    2 * p.2.2 * (1 + p.2.2) / ((1 + p.2.2) ^ 2 + 1) <
      (Real.exp ((1 + p.1) / p.2.1) - 1) / p.2.1 ∧
    2 * p.2.2 * (1 - 2 * p.2.2) / ((1 - 2 * p.2.2) ^ 2 + 1) <
      (Real.exp (-((2 - p.1) / p.2.1)) - 1) / p.2.1 ∧
    (Real.exp (-((3 - p.1) / p.2.1)) - 1) / p.2.1 <
      2 * p.2.2 * (1 - 3 * p.2.2) / ((1 - 3 * p.2.2) ^ 2 + 1)}

/-- Unfolding lemma for `CSet`. -/
theorem CSet_def :
    CSet = {p : ℝ × ℝ × ℝ |
      0 < p.2.1 ∧
      max 1 ((Real.exp (p.1 / p.2.1) - 1) / p.2.1) < p.2.2 ∧
      2 * p.2.2 * (1 + p.2.2) / ((1 + p.2.2) ^ 2 + 1) <
        (Real.exp ((1 + p.1) / p.2.1) - 1) / p.2.1 ∧
      2 * p.2.2 * (1 - 2 * p.2.2) / ((1 - 2 * p.2.2) ^ 2 + 1) <
        (Real.exp (-((2 - p.1) / p.2.1)) - 1) / p.2.1 ∧
      (Real.exp (-((3 - p.1) / p.2.1)) - 1) / p.2.1 <
        2 * p.2.2 * (1 - 3 * p.2.2) / ((1 - 3 * p.2.2) ^ 2 + 1)} := rfl

/-- Membership characterization for `CSet`. -/
@[simp, grind =]
theorem mem_CSet_iff (μ σ δ : ℝ) :
    (μ, σ, δ) ∈ CSet ↔
      0 < σ ∧
      max 1 ((Real.exp (μ / σ) - 1) / σ) < δ ∧
      2 * δ * (1 + δ) / ((1 + δ) ^ 2 + 1) < (Real.exp ((1 + μ) / σ) - 1) / σ ∧
      2 * δ * (1 - 2 * δ) / ((1 - 2 * δ) ^ 2 + 1) < (Real.exp (-((2 - μ) / σ)) - 1) / σ ∧
      (Real.exp (-((3 - μ) / σ)) - 1) / σ < 2 * δ * (1 - 3 * δ) / ((1 - 3 * δ) ^ 2 + 1) :=
  Iff.rfl

/-- Every parameter triple in `CSet` has positive scale `0 < σ`. -/
theorem sigma_pos_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) : 0 < σ :=
  ((mem_CSet_iff μ σ δ).mp hC).1

/-- Every parameter triple in `CSet` satisfies `1 < δ`. -/
theorem one_lt_delta_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) : 1 < δ :=
  lt_of_le_of_lt (le_max_left _ _) ((mem_CSet_iff μ σ δ).mp hC).2.1

/-- Every parameter triple in `CSet` has positive `0 < δ`. -/
theorem delta_pos_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) : 0 < δ :=
  zero_lt_one.trans (one_lt_delta_of_mem_CSet hC)

/-- Every parameter triple in `CSet` satisfies `2 / δ < 2`. -/
theorem two_div_delta_lt_two_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) : 2 / δ < 2 := by
  rw [div_lt_iff₀ (delta_pos_of_mem_CSet hC)]
  linarith [one_lt_delta_of_mem_CSet hC]

/-- For `(μ, σ) = (1, 1)` and any `δ > e - 1`, the triple `(1, 1, δ)` lies in `CSet`. -/
theorem mem_CSet_one_one {δ : ℝ} (hδ : Real.exp 1 - 1 < δ) : (1, 1, δ) ∈ CSet := by
  have he_gt : 27 / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hδ_gt : 17 / 10 < δ := by linarith
  have h1_lt : 1 < δ := by linarith
  rw [mem_CSet_iff]
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · simp only [div_one, max_lt_iff]
    exact ⟨h1_lt, hδ⟩
  · simp only [one_add_one_eq_two, div_one]
    have hlhs : 2 * δ * (1 + δ) / ((1 + δ) ^ 2 + 1) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hrhs : 2 < Real.exp 2 - 1 := by
      have hexp2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
        calc
          (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by gcongr
          _ = Real.exp (1 + 1 : ℝ) := by rw [Real.exp_add, sq]
          _ = Real.exp 2 := by norm_num
      linarith
    exact hlhs.trans hrhs
  · simp only [div_one]
    rw [show -((2 - 1 : ℝ)) = -1 by norm_num]
    have hlhs : 2 * δ * (1 - 2 * δ) / ((1 - 2 * δ) ^ 2 + 1) < -1 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact hlhs.trans (by linarith [Real.exp_pos (-1)])
  · simp only [div_one]
    rw [show -((3 - 1 : ℝ)) = -2 by norm_num]
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 5 := by
      have hneg1 : Real.exp (-1 : ℝ) < 37 / 100 :=
        lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
      calc
        Real.exp (-2 : ℝ) = Real.exp (-1 + -1 : ℝ) := by norm_num
        _ = Real.exp (-1 : ℝ) ^ 2 := by rw [Real.exp_add, sq]
        _ < (37 / 100 : ℝ) ^ 2 := by gcongr
        _ < 1 / 5 := by norm_num
    have hlhs : Real.exp (-2 : ℝ) - 1 < -4 / 5 := by linarith
    have hrhs : -4 / 5 < 2 * δ * (1 - 3 * δ) / ((1 - 3 * δ) ^ 2 + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have hquad : 0 < 2 * (3 * δ - 4) * (δ - 1) := by nlinarith
      linarith
    exact hlhs.trans hrhs

/-- Concrete parameter witness `(1, 1, 2) ∈ CSet`. -/
theorem two_mem_CSet_one_one : (1, 1, 2) ∈ CSet :=
  mem_CSet_one_one (by linarith [Real.exp_one_lt_d9])

/-- The printed set $\mathcal{D}$ using the expression without the square on the denominator
`((1 - δ * x) ^ 2 + 1)`. -/
@[expose] def DSet (μ σ δ : ℝ) : Set ℝ :=
  {x : ℝ | (μ, σ, δ) ∈ CSet ∧
    2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) <
      -Real.exp (-((x - μ) / σ)) / σ ^ 2}

/-- Unfolding lemma for `DSet`. -/
theorem DSet_def (μ σ δ : ℝ) :
    DSet μ σ δ =
      {x : ℝ | (μ, σ, δ) ∈ CSet ∧
        2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) <
          -Real.exp (-((x - μ) / σ)) / σ ^ 2} := rfl

/-- Membership characterization for `DSet`. -/
@[simp, grind =]
theorem mem_DSet_iff (μ σ δ x : ℝ) :
    x ∈ DSet μ σ δ ↔
      (μ, σ, δ) ∈ CSet ∧
      2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) <
        -Real.exp (-((x - μ) / σ)) / σ ^ 2 :=
  Iff.rfl

/-- The true positivity set $\mathcal{D}_{\mathrm{true}} = \{x \mid (\mu,\sigma,\delta) \in
\mathcal{C} \land 0 < g'(x)\}$ where `bgLogDerivDerivTrue` is strictly positive. -/
@[expose] def DSetTrue (μ σ δ : ℝ) : Set ℝ :=
  {x : ℝ | (μ, σ, δ) ∈ CSet ∧ 0 < bgLogDerivDerivTrue μ σ δ x}

/-- Unfolding lemma for `DSetTrue`. -/
theorem DSetTrue_def (μ σ δ : ℝ) :
    DSetTrue μ σ δ = {x : ℝ | (μ, σ, δ) ∈ CSet ∧ 0 < bgLogDerivDerivTrue μ σ δ x} := rfl

/-- Membership characterization for `DSetTrue`. -/
@[simp, grind =]
theorem mem_DSetTrue_iff (μ σ δ x : ℝ) :
    x ∈ DSetTrue μ σ δ ↔ (μ, σ, δ) ∈ CSet ∧ 0 < bgLogDerivDerivTrue μ σ δ x :=
  Iff.rfl

/-- Every point where the true derivative `bgLogDerivDerivTrue` is positive belongs to `DSet`. -/
theorem DSetTrue_subset_DSet (μ σ δ : ℝ) : DSetTrue μ σ δ ⊆ DSet μ σ δ := by
  intro x ⟨hC, hpos⟩
  refine ⟨hC, ?_⟩
  have hσ : 0 < σ := sigma_pos_of_mem_CSet hC
  rw [bgLogDerivDerivTrue_def, neg_div] at hpos
  have hexp_pos : 0 < Real.exp (-((x - μ) / σ)) / σ ^ 2 := by positivity
  have hden1 : 0 < (1 - δ * x) ^ 2 + 1 := by positivity
  have hden2 : 0 < ((1 - δ * x) ^ 2 + 1) ^ 2 := by positivity
  have hterm_pos : 0 < 2 * δ ^ 2 * (1 - (1 - δ * x) ^ 2) / ((1 - δ * x) ^ 2 + 1) ^ 2 := by
    linarith
  have hnum_neg : 2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) ≤ 0 := by
    linarith [(div_pos_iff_of_pos_right hden2).mp hterm_pos]
  have hle : 2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ≤
      2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 := by
    rw [div_le_div_iff₀ hden1 hden2]
    have h1le : 1 ≤ (1 - δ * x) ^ 2 + 1 := by linarith [sq_nonneg (1 - δ * x)]
    have hnn := mul_nonneg (neg_nonneg.mpr hnum_neg) (mul_nonneg hden1.le (sub_nonneg.mpr h1le))
    linarith
  have hlt : 2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 <
      -Real.exp (-((x - μ) / σ)) / σ ^ 2 := by
    rw [show 2 * δ ^ 2 * ((1 - δ * x) ^ 2 - 1) / ((1 - δ * x) ^ 2 + 1) ^ 2 =
      -(2 * δ ^ 2 * (1 - (1 - δ * x) ^ 2) / ((1 - δ * x) ^ 2 + 1) ^ 2) by ring, neg_div]
    linarith
  exact hle.trans_lt hlt

/-- For `(μ, σ, δ) = (1, 1, 2)`, the entire interval `[1/2, 3/4]` lies in `DSetTrue 1 1 2`. -/
theorem Icc_half_three_quarters_subset_DSetTrue :
    Set.Icc (1 / 2 : ℝ) (3 / 4) ⊆ DSetTrue 1 1 2 := by
  intro x hx
  refine ⟨two_mem_CSet_one_one, ?_⟩
  rw [bgLogDerivDerivTrue_def]
  have hw0 : -1 / 2 ≤ 1 - 2 * x := by linarith [hx.2]
  have hw1 : 1 - 2 * x ≤ 0 := by linarith [hx.1]
  have hterm2 := bg_deriv_second_term_ge_of_sq_le (by nlinarith : (1 - 2 * x) ^ 2 ≤ 1 / 4)
  have hexp : Real.exp (-((x - 1) / 1)) < 17 / 10 :=
    (Real.exp_le_exp.mpr (by linarith [hx.1] : -((x - 1) / 1) ≤ 1 / 2)).trans_lt
      exp_half_lt_seventeen_tenths
  rw [show -((x - 1) / 1) = 1 - x by ring] at hexp
  norm_num at hterm2 ⊢
  linarith

/-- For `(μ, σ, δ) = (1, 1, 2)`, the interval `[0.2, 0.85]` lies inside `DSet 1 1 2`. -/
theorem Icc_point_two_point_85_subset_DSet :
    Set.Icc (2 / 10 : ℝ) (85 / 100) ⊆ DSet 1 1 2 := by
  intro x hx
  refine ⟨two_mem_CSet_one_one, ?_⟩
  have hw_lo : -7 / 10 ≤ 1 - 2 * x := by linarith [hx.2]
  have hw_hi : 1 - 2 * x ≤ 6 / 10 := by linarith [hx.1]
  have hwsq : (1 - 2 * x) ^ 2 ≤ 49 / 100 := by
    have h_abs : |1 - 2 * x| ≤ 7 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_le.mp h_abs]
  have hterm :
      2 * 2 ^ 2 * ((1 - 2 * x) ^ 2 - 1) / ((1 - 2 * x) ^ 2 + 1) ≤ -408 / 149 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hexp : Real.exp (-((x - 1) / 1)) < 272 / 100 :=
    (Real.exp_lt_exp.mpr (by linarith [hx.1] : -((x - 1) / 1) < 1)).trans
      (lt_trans Real.exp_one_lt_d9 (by norm_num))
  rw [show -((x - 1) / 1) = 1 - x by ring] at hexp
  norm_num at hterm ⊢
  linarith

/-- `1 / 2 ∈ DSet 1 1 2`. -/
theorem half_mem_DSet_one_one_two : (1 / 2 : ℝ) ∈ DSet 1 1 2 :=
  DSetTrue_subset_DSet 1 1 2 (Icc_half_three_quarters_subset_DSetTrue ⟨le_rfl, by norm_num⟩)

/-- `3 / 4 ∈ DSet 1 1 2`. -/
theorem three_quarters_mem_DSet_one_one_two : (3 / 4 : ℝ) ∈ DSet 1 1 2 :=
  DSetTrue_subset_DSet 1 1 2 (Icc_half_three_quarters_subset_DSetTrue ⟨by norm_num, le_rfl⟩)

/-- `1 / 10 ∉ DSet 1 1 2`. -/
theorem one_tenth_notMem_DSet_one_one_two : (1 / 10 : ℝ) ∉ DSet 1 1 2 := by
  intro h
  have hineq := ((mem_DSet_iff 1 1 2 (1 / 10)).mp h).2
  have hexp_gt : (72 / 41 : ℝ) < Real.exp (-(((1 / 10 : ℝ) - 1) / 1)) := by
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (72 / 41 : ℝ) ^ 10 < Real.exp (-(((1 / 10 : ℝ) - 1) / 1)) ^ 10 := by
      calc
        (72 / 41 : ℝ) ^ 10 < (27 / 10 : ℝ) ^ 9 := by norm_num
        _ < Real.exp 1 ^ 9 := by gcongr
        _ = Real.exp ((9 : ℕ) * (1 : ℝ)) := by rw [Real.exp_nat_mul]
        _ = Real.exp ((10 : ℕ) * (-(((1 / 10 : ℝ) - 1) / 1))) := by norm_num
        _ = Real.exp (-(((1 / 10 : ℝ) - 1) / 1)) ^ 10 := by rw [Real.exp_nat_mul]
    exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow
  norm_num at hineq hexp_gt
  linarith

/-- `1 ∉ DSet 1 1 2`. -/
theorem one_notMem_DSet_one_one_two : (1 : ℝ) ∉ DSet 1 1 2 := by
  intro h
  have hineq := ((mem_DSet_iff 1 1 2 1).mp h).2
  norm_num at hineq

/-- Separation witness between `DSet` and `DSetTrue`: `9 / 10 ∈ DSet 1 1 2`. -/
theorem nine_tenths_mem_DSet_one_one_two : (9 / 10 : ℝ) ∈ DSet 1 1 2 := by
  refine ⟨two_mem_CSet_one_one, ?_⟩
  have hexp_lt : Real.exp (1 / 10 : ℝ) < 17 / 10 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)).trans_lt
      exp_half_lt_seventeen_tenths
  norm_num
  linarith

/-- At `(1, 1, 2, 9 / 10)`, `bgLogDerivDerivTrue` is strictly negative. -/
theorem bgLogDerivDerivTrue_one_one_two_nine_tenths_neg :
    bgLogDerivDerivTrue 1 1 2 (9 / 10) < 0 := by
  rw [bgLogDerivDerivTrue_def]
  have hexp_gt : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
    have h := Real.add_one_lt_exp (show (1 / 10 : ℝ) ≠ 0 by norm_num)
    linarith
  norm_num
  linarith

/-- `9 / 10 ∉ DSetTrue 1 1 2`, proving the strict inclusion `DSetTrue 1 1 2 ⊂ DSet 1 1 2`. -/
theorem nine_tenths_notMem_DSetTrue_one_one_two : (9 / 10 : ℝ) ∉ DSetTrue 1 1 2 := by
  intro h
  exact absurd ((mem_DSetTrue_iff 1 1 2 (9 / 10)).mp h).2
    (not_lt_of_ge bgLogDerivDerivTrue_one_one_two_nine_tenths_neg.le)

/-- The actual derivative `deriv (bgLogDeriv 1 1 2) (9 / 10)` is negative. -/
theorem deriv_bgLogDeriv_one_one_two_nine_tenths_neg :
    deriv (bgLogDeriv 1 1 2) (9 / 10) < 0 := by
  rw [deriv_bgLogDeriv_eq zero_lt_one]
  exact bgLogDerivDerivTrue_one_one_two_nine_tenths_neg

/-! ### Existence and global uniqueness of roots, and bimodality -/

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ (-1) > 0`. -/
theorem bgLogDeriv_neg_one_pos {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    0 < bgLogDeriv μ σ δ (-1) := by
  have h2 := ((mem_CSet_iff μ σ δ).mp hC).2.2.1
  rw [bgLogDeriv_def, show -((-1 - μ) / σ) = (1 + μ) / σ by ring,
    show 1 - δ * (-1 : ℝ) = 1 + δ by ring]
  linarith

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ 0 < 0`. -/
theorem bgLogDeriv_zero_neg {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    bgLogDeriv μ σ δ 0 < 0 := by
  have h1 := lt_of_le_of_lt (le_max_right _ _) ((mem_CSet_iff μ σ δ).mp hC).2.1
  rw [bgLogDeriv_def, show -((0 - μ) / σ) = μ / σ by ring]
  norm_num
  linarith

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ 2 > 0`. -/
theorem bgLogDeriv_two_pos {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    0 < bgLogDeriv μ σ δ 2 := by
  have h3 := ((mem_CSet_iff μ σ δ).mp hC).2.2.2.1
  rw [bgLogDeriv_def, show 2 * δ * (1 - δ * 2) / ((1 - δ * 2) ^ 2 + 1) =
      2 * δ * (1 - 2 * δ) / ((1 - 2 * δ) ^ 2 + 1) by ring]
  linarith

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ 3 < 0`. -/
theorem bgLogDeriv_three_neg {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    bgLogDeriv μ σ δ 3 < 0 := by
  have h4 := ((mem_CSet_iff μ σ δ).mp hC).2.2.2.2
  rw [bgLogDeriv_def, show 2 * δ * (1 - δ * 3) / ((1 - δ * 3) ^ 2 + 1) =
      2 * δ * (1 - 3 * δ) / ((1 - 3 * δ) ^ 2 + 1) by ring]
  linarith

/-- Existence of three distinct roots of `bgLogDeriv μ σ δ` in `(-1, 0)`, `(0, 2)`, and `(2, 3)`
whenever `(μ, σ, δ) ∈ CSet`. -/
theorem exists_three_roots_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂ ∈ Set.Ioo (0 : ℝ) 2, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      bgLogDeriv μ σ δ r₁ = 0 ∧ bgLogDeriv μ σ δ r₂ = 0 ∧ bgLogDeriv μ σ δ r₃ = 0 := by
  have hcont : Continuous (bgLogDeriv μ σ δ) := continuous_bgLogDeriv μ σ δ
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    hcont.continuousOn ⟨bgLogDeriv_zero_neg hC, bgLogDeriv_neg_one_pos hC⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2)
    hcont.continuousOn ⟨bgLogDeriv_zero_neg hC, bgLogDeriv_two_pos hC⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3)
    hcont.continuousOn ⟨bgLogDeriv_three_neg hC, bgLogDeriv_two_pos hC⟩
  exact ⟨r₁, hr₁_mem, r₂, hr₂_mem, r₃, hr₃_mem, hr₁_eq, hr₂_eq, hr₃_eq⟩

private lemma bgLogDerivDerivTrue_neg_of_one_le_sq {μ σ δ x : ℝ} (hσ : 0 < σ)
    (hw : 1 ≤ (1 - δ * x) ^ 2) : bgLogDerivDerivTrue μ σ δ x < 0 := by
  rw [bgLogDerivDerivTrue_def]
  have hterm2 : 2 * δ ^ 2 * (1 - (1 - δ * x) ^ 2) / ((1 - δ * x) ^ 2 + 1) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw)) (by positivity)
  have hterm1 : -Real.exp (-((x - μ) / σ)) / σ ^ 2 < 0 := by rw [neg_div, neg_lt_zero]; positivity
  linarith

/-- For `(μ, σ, δ) ∈ CSet` and `x ≤ 0`, `bgLogDerivDerivTrue μ σ δ x < 0`. -/
theorem bgLogDerivDerivTrue_neg_of_le_zero {μ σ δ x : ℝ} (hC : (μ, σ, δ) ∈ CSet) (hx : x ≤ 0) :
    bgLogDerivDerivTrue μ σ δ x < 0 := by
  have hw : 1 ≤ 1 - δ * x := by nlinarith [delta_pos_of_mem_CSet hC]
  exact bgLogDerivDerivTrue_neg_of_one_le_sq (sigma_pos_of_mem_CSet hC) (by nlinarith)

/-- For `(μ, σ, δ) ∈ CSet` and `2 / δ ≤ x`, `bgLogDerivDerivTrue μ σ δ x < 0`. -/
theorem bgLogDerivDerivTrue_neg_of_two_div_delta_le {μ σ δ x : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hx : 2 / δ ≤ x) : bgLogDerivDerivTrue μ σ δ x < 0 := by
  have h2le : 2 ≤ δ * x := (div_le_iff₀' (delta_pos_of_mem_CSet hC)).mp hx
  have hw : 1 - δ * x ≤ -1 := by linarith
  exact bgLogDerivDerivTrue_neg_of_one_le_sq (sigma_pos_of_mem_CSet hC) (by nlinarith)

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ` is strictly decreasing on `(-∞, 0]`. -/
theorem strictAntiOn_bgLogDeriv_Iic_zero {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    StrictAntiOn (bgLogDeriv μ σ δ) (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) (continuous_bgLogDeriv μ σ δ).continuousOn ?_
  intro x hx
  rw [deriv_bgLogDeriv_eq (sigma_pos_of_mem_CSet hC)]
  exact bgLogDerivDerivTrue_neg_of_le_zero hC (interior_subset hx)

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ` is strictly decreasing on `[2 / δ, +∞)`. -/
theorem strictAntiOn_bgLogDeriv_Ici_two_div_delta {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    StrictAntiOn (bgLogDeriv μ σ δ) (Set.Ici (2 / δ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (2 / δ))
    (continuous_bgLogDeriv μ σ δ).continuousOn ?_
  intro x hx
  rw [deriv_bgLogDeriv_eq (sigma_pos_of_mem_CSet hC)]
  exact bgLogDerivDerivTrue_neg_of_two_div_delta_le hC (interior_subset hx)

private lemma strictConvexOn_neg_of_endpoints_nonpos {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : f a ≤ 0) (hc : f c ≤ 0) : f b < 0 := by
  set t : ℝ := (b - a) / (c - a)
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hab) hca
  have h1t0 : 0 < 1 - t := by rw [sub_pos, div_lt_one hca]; linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : (1 - t) • a + t • c = b := by
    simp only [smul_eq_mul, t]
    field_simp [hca.ne']
    ring
  have hlt := hf.2 (Set.mem_univ a) (Set.mem_univ c) (hab.trans hbc).ne h1t0 ht0 hsum
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hlt
  have hle : (1 - t) * f a + t * f c ≤ 0 := by nlinarith
  exact hlt.trans_le hle

private lemma bg_poly_strictConvexOn (A : ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun u : ℝ ↦ A ^ 2 * (u ^ 2 + 1) ^ 2 - 2 * A * u * (u ^ 2 + 1) + 2 * u ^ 2 - 2) := by
  set P : ℝ → ℝ := fun u ↦ A ^ 2 * (u ^ 2 + 1) ^ 2 - 2 * A * u * (u ^ 2 + 1) + 2 * u ^ 2 - 2
  set P' : ℝ → ℝ := fun u ↦ 4 * A ^ 2 * u * (u ^ 2 + 1) - 2 * A * (3 * u ^ 2 + 1) + 4 * u
  set P'' : ℝ → ℝ := fun u ↦ 3 * (2 * A * u - 1) ^ 2 + 4 * A ^ 2 + 1
  have hP1 : ∀ u, HasDerivAt P (P' u) u := fun u ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u :=
      ((hid.fun_pow 2).add_const 1).congr_deriv (by ring)
    have h1 := (hsq.fun_pow 2).const_mul (A ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * A * t * (t ^ 2 + 1))
        (2 * A * (1 * (u ^ 2 + 1) + u * (2 * u))) u :=
      ((hid.fun_mul hsq).const_mul (2 * A)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
    have h3 := (hid.fun_pow 2).const_mul 2
    exact (((h1.fun_sub h2).fun_add h3).sub_const 2).congr_deriv (by dsimp [P']; ring)
  have hP2 : ∀ u, HasDerivAt P' (P'' u) u := fun u ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u :=
      ((hid.fun_pow 2).add_const 1).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * A ^ 2 * t * (t ^ 2 + 1))
        (4 * A ^ 2 * (1 * (u ^ 2 + 1) + u * (2 * u))) u :=
      ((hid.fun_mul hsq).const_mul (4 * A ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
    have h2 := (((hid.fun_pow 2).const_mul 3).add_const 1).const_mul (2 * A)
    exact ((h1.fun_sub h2).fun_add (hid.const_mul 4)).congr_deriv (by dsimp [P'']; ring)
  have hderiv1 : deriv P = P' := funext fun u ↦ (hP1 u).deriv
  refine strictConvexOn_univ_of_deriv2_pos (by fun_prop) fun u ↦ ?_
  change 0 < deriv (deriv P) u
  rw [hderiv1, (hP2 u).deriv]
  dsimp [P'']
  positivity

private lemma bg_A_sq_lt_two {A : ℝ} (hA : 0 < A)
    (hM : (1 - 1 / A) * Real.exp A < (1 + 1 / A) * Real.exp (-A)) : A ^ 2 < 2 := by
  by_contra hle
  push Not at hle
  have hA1 : 1 < A := by
    by_contra hA_le
    push Not at hA_le
    nlinarith
  have hmul : (A - 1) * Real.exp (2 * A) < A + 1 := by
    have h1 := mul_lt_mul_of_pos_left hM (mul_pos hA (Real.exp_pos A))
    have hl : A * Real.exp A * ((1 - 1 / A) * Real.exp A) = (A - 1) * Real.exp (2 * A) := by
      rw [show (2 : ℝ) * A = A + A by ring, Real.exp_add]
      field_simp [hA.ne']
    have hr : A * Real.exp A * ((1 + 1 / A) * Real.exp (-A)) = A + 1 := by
      have hexp : Real.exp A * Real.exp (-A) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        A * Real.exp A * ((1 + 1 / A) * Real.exp (-A))
          = (A * (1 + 1 / A)) * (Real.exp A * Real.exp (-A)) := by ring
        _ = (A + 1) * 1 := by rw [hexp]; field_simp [hA.ne']
        _ = A + 1 := mul_one _
    linarith
  have hexp_bound : 1 + 2 * A + 2 * A ^ 2 ≤ Real.exp (2 * A) := by
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * A by positivity) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hs
    linarith
  have hquad : (A - 1) * (1 + 2 * A + 2 * A ^ 2) ≤ (A - 1) * Real.exp (2 * A) :=
    mul_le_mul_of_nonneg_left hexp_bound (by linarith)
  have hdiff : (A - 1) * (1 + 2 * A + 2 * A ^ 2) - (A + 1) = 2 * (A * (A ^ 2 - 1) - 1) := by
    ring
  have hpos : 0 < A * (A ^ 2 - 1) - 1 := by
    have : 1 * 1 < A * (A ^ 2 - 1) := by nlinarith
    linarith
  linarith

private lemma bgLogDeriv_inner_unique {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    ∃ r₂ ∈ Set.Ioo (0 : ℝ) (2 / δ),
      bgLogDeriv μ σ δ r₂ = 0 ∧
      0 < bgLogDerivDerivTrue μ σ δ r₂ ∧
      (∀ x ∈ Set.Ico (0 : ℝ) r₂, bgLogDeriv μ σ δ x < 0) ∧
      (∀ x ∈ Set.Ioc r₂ (2 / δ), 0 < bgLogDeriv μ σ δ x) := by
  have hσ := sigma_pos_of_mem_CSet hC
  have hδ := delta_pos_of_mem_CSet hC
  have h2δ_lt2 := two_div_delta_lt_two_of_mem_CSet hC
  set A : ℝ := 1 / (δ * σ)
  set C : ℝ := Real.exp ((μ - 1 / δ) / σ)
  set M : ℝ → ℝ := fun u ↦ (1 - 2 * u / (A * (u ^ 2 + 1))) * Real.exp (A * u)
  set P : ℝ → ℝ := fun u ↦ A ^ 2 * (u ^ 2 + 1) ^ 2 - 2 * A * u * (u ^ 2 + 1) + 2 * u ^ 2 - 2
  have hA : 0 < A := by positivity
  have hg_eq : ∀ x : ℝ,
      bgLogDeriv μ σ δ x = (1 / σ) * Real.exp (-A * (δ * x - 1)) * (C - M (δ * x - 1)) := by
    intro x
    set u : ℝ := δ * x - 1
    have hexp_C : C * Real.exp (-A * u) = Real.exp (-((x - μ) / σ)) := by
      dsimp [C, A, u]; rw [← Real.exp_add]; congr 1; field_simp [hσ.ne', hδ.ne']; ring
    have hexp_M : Real.exp (-A * u) * Real.exp (A * u) = 1 := by
      rw [← Real.exp_add, show -A * u + A * u = 0 by ring, Real.exp_zero]
    have hden : u ^ 2 + 1 ≠ 0 := by positivity
    dsimp [M]
    rw [bgLogDeriv_def, show 1 - δ * x = -u by dsimp [u]; ring]
    calc
      (Real.exp (-((x - μ) / σ)) - 1) / σ - 2 * δ * -u / ((-u) ^ 2 + 1)
        = (C * Real.exp (-A * u) - 1) / σ + 2 * δ * u / (u ^ 2 + 1) := by rw [hexp_C]; ring
      _ = (1 / σ) * Real.exp (-A * u) * C -
            (1 / σ) * (1 - 2 * u / (A * (u ^ 2 + 1))) * (Real.exp (-A * u) * Real.exp (A * u)) := by
          rw [hexp_M]; dsimp [A]; field_simp [hσ.ne', hδ.ne', hden]; ring
      _ = (1 / σ) * Real.exp (-A * u) *
            (C - (1 - 2 * u / (A * (u ^ 2 + 1))) * Real.exp (A * u)) := by ring
  have hM_deriv : ∀ u, HasDerivAt M (Real.exp (A * u) / (A * (u ^ 2 + 1) ^ 2) * P u) u := fun u ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have hden_pos : 0 < A * (u ^ 2 + 1) := by positivity
    have hden : HasDerivAt (fun t : ℝ ↦ A * (t ^ 2 + 1)) (A * (2 * u)) u :=
      (((hid.fun_pow 2).add_const 1).const_mul A).congr_deriv (by ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := (hid.const_mul 2).congr_deriv (by ring)
    have hq := (hnum.fun_div hden hden_pos.ne').const_sub 1
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (A * t)) (Real.exp (A * u) * A) u := by
      simpa using (hid.const_mul A).exp
    refine (hq.fun_mul hexp).congr_deriv ?_
    dsimp [P]
    have hden2 : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hA.ne', hden2]
    ring
  have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun u ↦ (hM_deriv u).continuousAt
  have hM_neg1 : M (-1) = (1 + 1 / A) * Real.exp (-A) := by
    dsimp [M]
    rw [show 1 - 2 * (-1 : ℝ) / (A * ((-1 : ℝ) ^ 2 + 1)) = 1 + 1 / A by
      field_simp [hA.ne']; ring, mul_neg_one]
  have hM_1 : M 1 = (1 - 1 / A) * Real.exp A := by
    dsimp [M]
    rw [show 1 - 2 * (1 : ℝ) / (A * ((1 : ℝ) ^ 2 + 1)) = 1 - 1 / A by
      field_simp [hA.ne']; ring, mul_one]
  have hC_lt_Mneg1 : C < M (-1) := by
    have hg0 := bgLogDeriv_zero_neg hC
    rw [hg_eq 0] at hg0
    simp only [mul_zero, zero_sub] at hg0
    have hpre : 0 < (1 / σ) * Real.exp (-A * -1) := by positivity
    nlinarith
  have hM1_lt_C : M 1 < C := by
    have hg2δ : 0 < bgLogDeriv μ σ δ (2 / δ) := by
      have hg2 := bgLogDeriv_two_pos hC
      have hlt := strictAntiOn_bgLogDeriv_Ici_two_div_delta hC
        Set.self_mem_Ici (Set.mem_Ici.mpr h2δ_lt2.le) h2δ_lt2
      linarith
    rw [hg_eq (2 / δ), show δ * (2 / δ) - 1 = 1 by field_simp [hδ.ne']; ring] at hg2δ
    have hpre : 0 < (1 / σ) * Real.exp (-A * 1) := by positivity
    nlinarith
  have hA2 : A ^ 2 < 2 :=
    bg_A_sq_lt_two hA (by rw [← hM_1, ← hM_neg1]; exact hM1_lt_C.trans hC_lt_Mneg1)
  have hP_conv : StrictConvexOn ℝ Set.univ P := bg_poly_strictConvexOn A
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hP_neg1 : 0 < P (-1) := by
    have : P (-1) = 4 * A ^ 2 + 4 * A := by dsimp [P]; ring
    linarith [sq_nonneg A]
  have hP_0 : P 0 < 0 := by
    have : P 0 = A ^ 2 - 2 := by dsimp [P]; ring
    linarith
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    hP_cont.continuousOn ⟨hP_0, hP_neg1⟩
  have hP_pos_left : ∀ u ∈ Set.Ico (-1 : ℝ) u₁, 0 < P u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | _
    · exact hP_neg1
    · by_contra hle; push Not at hle
      exact absurd (strictConvexOn_neg_of_endpoints_nonpos hP_conv hu.2 hu₁_mem.2 hle hP_0.le)
        (not_lt_of_ge hu₁_eq.ge)
  have hM_mono_left : StrictMonoOn M (Set.Icc (-1 : ℝ) u₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hM_cont.continuousOn fun u hu ↦ ?_
    rw [(hM_deriv u).deriv, interior_Icc] at *
    exact mul_pos (div_pos (Real.exp_pos _) (mul_pos hA (by positivity)))
      (hP_pos_left u ⟨hu.1.le, hu.2⟩)
  have hC_lt_Mu₁ : C < M u₁ :=
    hC_lt_Mneg1.trans_le (hM_mono_left.monotoneOn
      ⟨le_rfl, hu₁_mem.1.le⟩ ⟨hu₁_mem.1.le, le_rfl⟩ hu₁_mem.1.le)
  have hmain_u :
      ∃ u_star ∈ Set.Ioo (-1 : ℝ) 1, M u_star = C ∧ P u_star < 0 ∧
        (∀ u ∈ Set.Ico (-1 : ℝ) u_star, C < M u) ∧ (∀ u ∈ Set.Ioc u_star 1, M u < C) := by
    rcases le_or_gt (P 1) 0 with hP1 | hP1
    · have hP_neg_right : ∀ u ∈ Set.Ioo u₁ 1, P u < 0 := fun u hu ↦
        strictConvexOn_neg_of_endpoints_nonpos hP_conv hu.1 hu.2 hu₁_eq.le hP1
      have hM_anti : StrictAntiOn M (Set.Icc u₁ 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hM_cont.continuousOn fun u hu ↦ ?_
        rw [(hM_deriv u).deriv]; rw [interior_Icc] at hu
        exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (mul_pos hA (by positivity)))
          (hP_neg_right u hu)
      obtain ⟨u_star, hu_mem, hu_eq⟩ := intermediate_value_Ioo'
        (hu₁_mem.2.le.trans zero_le_one) hM_cont.continuousOn ⟨hM1_lt_C, hC_lt_Mu₁⟩
      refine ⟨u_star, ⟨hu₁_mem.1.trans hu_mem.1, hu_mem.2⟩, hu_eq,
        hP_neg_right u_star hu_mem, ?_, ?_⟩
      · intro u hu
        rcases le_or_gt u u₁ with hu_le | hu_gt
        · exact hC_lt_Mneg1.trans_le
            (hM_mono_left.monotoneOn ⟨le_rfl, hu₁_mem.1.le⟩ ⟨hu.1, hu_le⟩ hu.1)
        · rw [← hu_eq]
          exact hM_anti ⟨hu_gt.le, hu.2.le.trans hu_mem.2.le⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩ hu.2
      · intro u hu
        rw [← hu_eq]
        exact hM_anti ⟨hu_mem.1.le, hu_mem.2.le⟩ ⟨hu_mem.1.le.trans hu.1.le, hu.2⟩ hu.1
    · obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
        hP_cont.continuousOn ⟨hP_0, hP1⟩
      have hP_neg_mid : ∀ u ∈ Set.Ioo u₁ u₂, P u < 0 := fun u hu ↦
        strictConvexOn_neg_of_endpoints_nonpos hP_conv hu.1 hu.2 hu₁_eq.le hu₂_eq.le
      have hP_pos_right : ∀ u ∈ Set.Ioc u₂ 1, 0 < P u := fun u hu ↦ by
        rcases eq_or_lt_of_le hu.2 with rfl | _
        · exact hP1
        · by_contra hle; push Not at hle
          exact absurd (strictConvexOn_neg_of_endpoints_nonpos hP_conv hu₂_mem.1 hu.1 hP_0.le hle)
            (not_lt_of_ge hu₂_eq.ge)
      have hM_anti_mid : StrictAntiOn M (Set.Icc u₁ u₂) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hM_cont.continuousOn fun u hu ↦ ?_
        rw [(hM_deriv u).deriv]; rw [interior_Icc] at hu
        exact mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) (mul_pos hA (by positivity)))
          (hP_neg_mid u hu)
      have hM_mono_right : StrictMonoOn M (Set.Icc u₂ 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hM_cont.continuousOn fun u hu ↦ ?_
        rw [(hM_deriv u).deriv]; rw [interior_Icc] at hu
        exact mul_pos (div_pos (Real.exp_pos _) (mul_pos hA (by positivity)))
          (hP_pos_right u ⟨hu.1, hu.2.le⟩)
      have hMu₂_lt_C : M u₂ < C :=
        (hM_mono_right.monotoneOn ⟨le_rfl, hu₂_mem.2.le⟩
          ⟨hu₂_mem.2.le, le_rfl⟩ hu₂_mem.2.le).trans_lt hM1_lt_C
      obtain ⟨u_star, hu_mem, hu_eq⟩ := intermediate_value_Ioo'
        (hu₁_mem.2.le.trans hu₂_mem.1.le) hM_cont.continuousOn ⟨hMu₂_lt_C, hC_lt_Mu₁⟩
      refine ⟨u_star, ⟨hu₁_mem.1.trans hu_mem.1, hu_mem.2.trans hu₂_mem.2⟩, hu_eq,
        hP_neg_mid u_star hu_mem, ?_, ?_⟩
      · intro u hu
        rcases le_or_gt u u₁ with hu_le | hu_gt
        · exact hC_lt_Mneg1.trans_le
            (hM_mono_left.monotoneOn ⟨le_rfl, hu₁_mem.1.le⟩ ⟨hu.1, hu_le⟩ hu.1)
        · rw [← hu_eq]
          exact hM_anti_mid ⟨hu_gt.le, hu.2.le.trans hu_mem.2.le⟩ ⟨hu_mem.1.le, hu_mem.2.le⟩ hu.2
      · intro u hu
        rcases le_or_gt u u₂ with hu_le | hu_gt
        · rw [← hu_eq]
          exact hM_anti_mid ⟨hu_mem.1.le, hu_mem.2.le⟩ ⟨hu_mem.1.le.trans hu.1.le, hu_le⟩ hu.1
        · exact (hM_mono_right.monotoneOn ⟨hu_gt.le, hu.2⟩
            ⟨hu₂_mem.2.le, le_rfl⟩ hu.2).trans_lt hM1_lt_C
  obtain ⟨u_star, hu_mem, hu_eq, hP_neg, hM_left, hM_right⟩ := hmain_u
  set r₂ : ℝ := (u_star + 1) / δ
  have hr₂_mem : r₂ ∈ Set.Ioo (0 : ℝ) (2 / δ) :=
    ⟨div_pos (by linarith [hu_mem.1]) hδ, div_lt_div_of_pos_right (by linarith [hu_mem.2]) hδ⟩
  have hur₂ : δ * r₂ - 1 = u_star := by dsimp [r₂]; field_simp [hδ.ne']; ring
  have hr₂_root : bgLogDeriv μ σ δ r₂ = 0 := by rw [hg_eq r₂, hur₂, hu_eq, sub_self, mul_zero]
  have hcomp_deriv1 :
      HasDerivAt (fun u : ℝ ↦ bgLogDeriv μ σ δ ((u + 1) / δ))
        (bgLogDerivDerivTrue μ σ δ r₂ * (1 / δ)) u_star := by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 u_star := hasDerivAt_id u_star
    have hlin : HasDerivAt (fun u : ℝ ↦ (u + 1) / δ) (1 / δ) u_star :=
      ((hid.add_const 1).div_const δ).congr_deriv (by ring)
    exact (hasDerivAt_bgLogDeriv hσ μ δ r₂).comp u_star hlin
  have hcomp_deriv2 :
      HasDerivAt (fun u : ℝ ↦ bgLogDeriv μ σ δ ((u + 1) / δ))
        (-(1 / σ) * Real.exp (-A * u_star) *
          (Real.exp (A * u_star) / (A * (u_star ^ 2 + 1) ^ 2) * P u_star)) u_star := by
    have heq_fn : (fun u : ℝ ↦ bgLogDeriv μ σ δ ((u + 1) / δ)) =
        fun u : ℝ ↦ (1 / σ) * Real.exp (-A * u) * (C - M u) := by
      ext u
      rw [hg_eq, show δ * ((u + 1) / δ) - 1 = u by field_simp [hδ.ne']; ring]
    rw [heq_fn]
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 u_star := hasDerivAt_id u_star
    have hpre : HasDerivAt (fun u : ℝ ↦ (1 / σ) * Real.exp (-A * u))
        ((1 / σ) * (Real.exp (-A * u_star) * -A)) u_star :=
      (((hid.const_mul (-A)).exp).const_mul (1 / σ)).congr_deriv (by ring)
    have hdiff := (hM_deriv u_star).const_sub C
    refine (hpre.fun_mul hdiff).congr_deriv ?_
    rw [hu_eq, sub_self, mul_zero, zero_add]
    ring
  have hderiv_pos : 0 < bgLogDerivDerivTrue μ σ δ r₂ := by
    have heq := hcomp_deriv1.unique hcomp_deriv2
    have hexp1 : Real.exp (-A * u_star) * Real.exp (A * u_star) = 1 := by
      rw [← Real.exp_add, show -A * u_star + A * u_star = 0 by ring, Real.exp_zero]
    have hden : u_star ^ 2 + 1 ≠ 0 := by positivity
    have hmul : bgLogDerivDerivTrue μ σ δ r₂ = -(δ ^ 2 / (u_star ^ 2 + 1) ^ 2) * P u_star := by
      calc
        bgLogDerivDerivTrue μ σ δ r₂ = (bgLogDerivDerivTrue μ σ δ r₂ * (1 / δ)) * δ := by
          field_simp [hδ.ne']
        _ = (-(1 / σ) * Real.exp (-A * u_star) *
              (Real.exp (A * u_star) / (A * (u_star ^ 2 + 1) ^ 2) * P u_star)) * δ := by rw [heq]
        _ = -(1 / σ) * (Real.exp (-A * u_star) * Real.exp (A * u_star)) *
              (δ / (A * (u_star ^ 2 + 1) ^ 2)) * P u_star := by ring
        _ = -(δ ^ 2 / (u_star ^ 2 + 1) ^ 2) * P u_star := by
          rw [hexp1]; dsimp [A]; field_simp [hσ.ne', hδ.ne', hden]
    rw [hmul]
    have hcoeff : 0 < δ ^ 2 / (u_star ^ 2 + 1) ^ 2 := by positivity
    nlinarith
  refine ⟨r₂, hr₂_mem, hr₂_root, hderiv_pos, ?_, ?_⟩
  · intro x hx
    rw [hg_eq x]
    have hpre : 0 < (1 / σ) * Real.exp (-A * (δ * x - 1)) := by positivity
    have hu_mem' : δ * x - 1 ∈ Set.Ico (-1 : ℝ) u_star :=
      ⟨by nlinarith [hx.1], by rw [← hur₂]; nlinarith [hx.2]⟩
    exact mul_neg_of_pos_of_neg hpre (sub_neg.mpr (hM_left _ hu_mem'))
  · intro x hx
    rw [hg_eq x]
    have hpre : 0 < (1 / σ) * Real.exp (-A * (δ * x - 1)) := by positivity
    have h2 : δ * (2 / δ) = 2 := by field_simp [hδ.ne']
    have hu_mem' : δ * x - 1 ∈ Set.Ioc u_star 1 :=
      ⟨by rw [← hur₂]; nlinarith [hx.1], by linarith [mul_le_mul_of_nonneg_left hx.2 hδ.le]⟩
    exact mul_pos hpre (sub_pos.mpr (hM_right _ hu_mem'))

/-- Global existence, uniqueness, and complete sign table of roots of `bgLogDeriv μ σ δ` assuming
only `(μ, σ, δ) ∈ CSet`. -/
theorem unique_roots_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂ ∈ Set.Ioo (0 : ℝ) 2, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      (∀ x ≤ 0, bgLogDeriv μ σ δ x = 0 ↔ x = r₁) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 2, bgLogDeriv μ σ δ x = 0 ↔ x = r₂) ∧
      (∀ x ≥ 2 / δ, bgLogDeriv μ σ δ x = 0 ↔ x = r₃) ∧
      (∀ x, bgLogDeriv μ σ δ x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃) ∧
      (∀ x ∉ Set.Ioo (-1 : ℝ) 3, bgLogDeriv μ σ δ x ≠ 0) ∧
      0 < bgLogDerivDerivTrue μ σ δ r₂ ∧
      (∀ x < r₁, 0 < bgLogDeriv μ σ δ x) ∧
      (∀ x ∈ Set.Ioo r₁ r₂, bgLogDeriv μ σ δ x < 0) ∧
      (∀ x ∈ Set.Ioo r₂ r₃, 0 < bgLogDeriv μ σ δ x) ∧
      (∀ x > r₃, bgLogDeriv μ σ δ x < 0) := by
  have h2δ_lt2 := two_div_delta_lt_two_of_mem_CSet hC
  have hcont : Continuous (bgLogDeriv μ σ δ) := continuous_bgLogDeriv μ σ δ
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
    hcont.continuousOn ⟨bgLogDeriv_zero_neg hC, bgLogDeriv_neg_one_pos hC⟩
  obtain ⟨r₂, hr₂_memδ, hr₂_eq, hr₂_dpos, hr₂_neg, hr₂_pos⟩ := bgLogDeriv_inner_unique hC
  have hr₂_mem : r₂ ∈ Set.Ioo (0 : ℝ) 2 := ⟨hr₂_memδ.1, hr₂_memδ.2.trans h2δ_lt2⟩
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3)
    hcont.continuousOn ⟨bgLogDeriv_three_neg hC, bgLogDeriv_two_pos hC⟩
  have hanti_left := strictAntiOn_bgLogDeriv_Iic_zero hC
  have hanti_right := strictAntiOn_bgLogDeriv_Ici_two_div_delta hC
  have hlt_r1 : ∀ x < r₁, 0 < bgLogDeriv μ σ δ x := fun x hx ↦ by
    rw [← hr₁_eq]
    exact hanti_left (Set.mem_Iic.mpr (hx.le.trans hr₁_mem.2.le))
      (Set.mem_Iic.mpr hr₁_mem.2.le) hx
  have hgt_r1 : ∀ x ∈ Set.Ioc r₁ 0, bgLogDeriv μ σ δ x < 0 := fun x hx ↦ by
    rw [← hr₁_eq]
    exact hanti_left (Set.mem_Iic.mpr hr₁_mem.2.le) (Set.mem_Iic.mpr hx.2) hx.1
  have hmid_neg : ∀ x ∈ Set.Ioo r₁ r₂, bgLogDeriv μ σ δ x < 0 := fun x hx ↦ by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact hgt_r1 x ⟨hx.1, hx0⟩
    · exact hr₂_neg x ⟨hx0.le, hx.2⟩
  have hmid_pos : ∀ x ∈ Set.Ioo r₂ r₃, 0 < bgLogDeriv μ σ δ x := fun x hx ↦ by
    rcases le_or_gt x (2 / δ) with hxδ | hxδ
    · exact hr₂_pos x ⟨hx.1, hxδ⟩
    · rw [← hr₃_eq]
      exact hanti_right (Set.mem_Ici.mpr hxδ.le)
        (Set.mem_Ici.mpr (h2δ_lt2.le.trans hr₃_mem.1.le)) hx.2
  have hgt_r3 : ∀ x > r₃, bgLogDeriv μ σ δ x < 0 := fun x hx ↦ by
    rw [← hr₃_eq]
    exact hanti_right (Set.mem_Ici.mpr (h2δ_lt2.le.trans hr₃_mem.1.le))
      (Set.mem_Ici.mpr (h2δ_lt2.le.trans (hr₃_mem.1.le.trans hx.le))) hx
  have hall_iff : ∀ x, bgLogDeriv μ σ δ x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ := by
    intro x
    constructor
    · intro hx
      by_contra hne
      push Not at hne
      rcases lt_trichotomy x r₁ with h1 | rfl | h1
      · exact (hlt_r1 x h1).ne' hx
      · exact hne.1 rfl
      · rcases lt_trichotomy x r₂ with h2 | rfl | h2
        · exact (hmid_neg x ⟨h1, h2⟩).ne hx
        · exact hne.2.1 rfl
        · rcases lt_trichotomy x r₃ with h3 | rfl | h3
          · exact (hmid_pos x ⟨h2, h3⟩).ne' hx
          · exact hne.2.2 rfl
          · exact (hgt_r3 x h3).ne hx
    · rintro (rfl | rfl | rfl) <;> assumption
  have hno_out : ∀ x ∉ Set.Ioo (-1 : ℝ) 3, bgLogDeriv μ σ δ x ≠ 0 := by
    intro x hx hroot
    rcases (hall_iff x).mp hroot with rfl | rfl | rfl
    · exact hx ⟨hr₁_mem.1, hr₁_mem.2.trans (by norm_num)⟩
    · exact hx ⟨(by norm_num : (-1 : ℝ) < 0).trans hr₂_mem.1, hr₂_mem.2.trans (by norm_num)⟩
    · exact hx ⟨(by norm_num : (-1 : ℝ) < 2).trans hr₃_mem.1, hr₃_mem.2⟩
  refine ⟨r₁, hr₁_mem, r₂, hr₂_mem, r₃, hr₃_mem, ?_, ?_, ?_, hall_iff, hno_out, hr₂_dpos,
    hlt_r1, hmid_neg, hmid_pos, hgt_r3⟩
  · refine fun x hx0 ↦ ⟨fun hx ↦ ?_, by rintro rfl; exact hr₁_eq⟩
    rcases (hall_iff x).mp hx with rfl | rfl | rfl
    · rfl
    · exact absurd hx0 (not_le_of_gt hr₂_mem.1)
    · exact absurd hx0 (not_le_of_gt ((by norm_num : (0 : ℝ) < 2).trans hr₃_mem.1))
  · refine fun x hx ↦ ⟨fun hx0 ↦ ?_, by rintro rfl; exact hr₂_eq⟩
    rcases (hall_iff x).mp hx0 with rfl | rfl | rfl
    · exact absurd hx.1 (not_lt_of_ge hr₁_mem.2.le)
    · rfl
    · exact absurd hx.2 (not_lt_of_ge hr₃_mem.1.le)
  · refine fun x hx ↦ ⟨fun hx0 ↦ ?_, by rintro rfl; exact hr₃_eq⟩
    rcases (hall_iff x).mp hx0 with rfl | rfl | rfl
    · exact absurd hx
        (not_le_of_gt (hr₁_mem.2.trans (div_pos zero_lt_two (delta_pos_of_mem_CSet hC))))
    · exact absurd hx (not_le_of_gt hr₂_memδ.2)
    · rfl

/-- Under `(μ, σ, δ) ∈ CSet`, `bgLogDeriv μ σ δ` has no roots outside `(-1, 3)`. -/
theorem bgLogDeriv_no_root_outside_Ioo {μ σ δ x : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hx : x ∉ Set.Ioo (-1 : ℝ) 3) : bgLogDeriv μ σ δ x ≠ 0 :=
  (unique_roots_of_mem_CSet hC).choose_spec.2.choose_spec.2.choose_spec.2.2.2.2.2.1 x hx

/-- Uniqueness of the three roots `r₁ ∈ (-1, 0)`, `r₂ ∈ (0, 2)`, and `r₃ ∈ (2, 3)` when
`(μ, σ, δ) ∈ CSet`. -/
theorem unique_roots_of_roots_of_mem_CSet {μ σ δ r₁ r₂ r₃ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₁ : r₁ ∈ Set.Ioo (-1 : ℝ) 0) (hg₁ : bgLogDeriv μ σ δ r₁ = 0)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 2) (hg₂ : bgLogDeriv μ σ δ r₂ = 0)
    (hr₃ : r₃ ∈ Set.Ioo (2 : ℝ) 3) (hg₃ : bgLogDeriv μ σ δ r₃ = 0) :
    (∀ x ∈ Set.Ioo (-1 : ℝ) 0, bgLogDeriv μ σ δ x = 0 → x = r₁) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2, bgLogDeriv μ σ δ x = 0 → x = r₂) ∧
    (∀ x ∈ Set.Ioo (2 : ℝ) 3, bgLogDeriv μ σ δ x = 0 → x = r₃) ∧
    (∀ x, bgLogDeriv μ σ δ x = 0 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃) := by
  obtain ⟨s₁, _, s₂, _, s₃, _, hu₁, hu₂, hu₃, hall, _⟩ := unique_roots_of_mem_CSet hC
  have h2δ_lt2 := two_div_delta_lt_two_of_mem_CSet hC
  have hs₁ : r₁ = s₁ := (hu₁ r₁ hr₁.2.le).mp hg₁
  have hs₂ : r₂ = s₂ := (hu₂ r₂ hr₂).mp hg₂
  have hs₃ : r₃ = s₃ := (hu₃ r₃ (h2δ_lt2.le.trans hr₃.1.le)).mp hg₃
  subst hs₁ hs₂ hs₃
  exact ⟨fun x hx hx0 ↦ (hu₁ x hx.2.le).mp hx0, fun x hx hx0 ↦ (hu₂ x hx).mp hx0,
    fun x hx hx0 ↦ (hu₃ x (h2δ_lt2.le.trans hx.1.le)).mp hx0, hall⟩

private lemma bgLogDeriv_signs_of_roots {μ σ δ r₁ r₂ r₃ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₁ : r₁ ∈ Set.Ioo (-1 : ℝ) 0) (hg₁ : bgLogDeriv μ σ δ r₁ = 0)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 2) (hg₂ : bgLogDeriv μ σ δ r₂ = 0)
    (hr₃ : r₃ ∈ Set.Ioo (2 : ℝ) 3) (hg₃ : bgLogDeriv μ σ δ r₃ = 0) :
    (∀ x < r₁, 0 < bgLogDeriv μ σ δ x) ∧
    (∀ x ∈ Set.Ioo r₁ r₂, bgLogDeriv μ σ δ x < 0) ∧
    (∀ x ∈ Set.Ioo r₂ r₃, 0 < bgLogDeriv μ σ δ x) ∧
    (∀ x > r₃, bgLogDeriv μ σ δ x < 0) := by
  obtain ⟨s₁, _, s₂, _, s₃, _, hu₁, hu₂, hu₃, _, _, _, h1, h2, h3, h4⟩ :=
    unique_roots_of_mem_CSet hC
  have h2δ_lt2 := two_div_delta_lt_two_of_mem_CSet hC
  have hs₁ : r₁ = s₁ := (hu₁ r₁ hr₁.2.le).mp hg₁
  have hs₂ : r₂ = s₂ := (hu₂ r₂ hr₂).mp hg₂
  have hs₃ : r₃ = s₃ := (hu₃ r₃ (h2δ_lt2.le.trans hr₃.1.le)).mp hg₃
  subst hs₁ hs₂ hs₃
  exact ⟨h1, h2, h3, h4⟩

/-- On `(-∞, r₁]`, the BG density is strictly increasing whenever `(μ, σ, δ) ∈ CSet`. -/
theorem strictMonoOn_bgPDFReal_Iic {μ σ δ r₁ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₁ : r₁ ∈ Set.Ioo (-1 : ℝ) 0) (hg₁ : bgLogDeriv μ σ δ r₁ = 0) :
    StrictMonoOn (bgPDFReal μ σ δ) (Set.Iic r₁) := by
  obtain ⟨_, _, s₂, hs₂, s₃, hs₃, _, hg₂, hg₃⟩ := exists_three_roots_of_mem_CSet hC
  have hσ := sigma_pos_of_mem_CSet hC
  obtain ⟨hpos1, _⟩ := bgLogDeriv_signs_of_roots hC hr₁ hg₁ hs₂ hg₂ hs₃ hg₃
  refine strictMonoOn_of_deriv_pos (convex_Iic r₁) (continuous_bgPDFReal μ σ δ).continuousOn
    fun x hx ↦ ?_
  rw [deriv_bgPDFReal_eq hσ, interior_Iic] at *
  exact mul_pos (bgPDFReal_pos hσ μ δ x) (hpos1 x hx)

/-- On `[r₁, r₂]`, the BG density is strictly decreasing whenever `(μ, σ, δ) ∈ CSet`. -/
theorem strictAntiOn_bgPDFReal_Icc_12 {μ σ δ r₁ r₂ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₁ : r₁ ∈ Set.Ioo (-1 : ℝ) 0) (hg₁ : bgLogDeriv μ σ δ r₁ = 0)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 2) (hg₂ : bgLogDeriv μ σ δ r₂ = 0) :
    StrictAntiOn (bgPDFReal μ σ δ) (Set.Icc r₁ r₂) := by
  obtain ⟨_, _, _, _, s₃, hs₃, _, _, hg₃⟩ := exists_three_roots_of_mem_CSet hC
  have hσ := sigma_pos_of_mem_CSet hC
  obtain ⟨_, hneg12, _⟩ := bgLogDeriv_signs_of_roots hC hr₁ hg₁ hr₂ hg₂ hs₃ hg₃
  refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) (continuous_bgPDFReal μ σ δ).continuousOn
    fun x hx ↦ ?_
  rw [deriv_bgPDFReal_eq hσ, interior_Icc] at *
  exact mul_neg_of_pos_of_neg (bgPDFReal_pos hσ μ δ x) (hneg12 x hx)

/-- On `[r₂, r₃]`, the BG density is strictly increasing whenever `(μ, σ, δ) ∈ CSet`. -/
theorem strictMonoOn_bgPDFReal_Icc_23 {μ σ δ r₂ r₃ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 2) (hg₂ : bgLogDeriv μ σ δ r₂ = 0)
    (hr₃ : r₃ ∈ Set.Ioo (2 : ℝ) 3) (hg₃ : bgLogDeriv μ σ δ r₃ = 0) :
    StrictMonoOn (bgPDFReal μ σ δ) (Set.Icc r₂ r₃) := by
  obtain ⟨s₁, hs₁, _, _, _, _, hg₁, _⟩ := exists_three_roots_of_mem_CSet hC
  have hσ := sigma_pos_of_mem_CSet hC
  obtain ⟨_, _, hpos23, _⟩ := bgLogDeriv_signs_of_roots hC hs₁ hg₁ hr₂ hg₂ hr₃ hg₃
  refine strictMonoOn_of_deriv_pos (convex_Icc r₂ r₃) (continuous_bgPDFReal μ σ δ).continuousOn
    fun x hx ↦ ?_
  rw [deriv_bgPDFReal_eq hσ, interior_Icc] at *
  exact mul_pos (bgPDFReal_pos hσ μ δ x) (hpos23 x hx)

/-- On `[r₃, +∞)`, the BG density is strictly decreasing whenever `(μ, σ, δ) ∈ CSet`. -/
theorem strictAntiOn_bgPDFReal_Ici {μ σ δ r₃ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₃ : r₃ ∈ Set.Ioo (2 : ℝ) 3) (hg₃ : bgLogDeriv μ σ δ r₃ = 0) :
    StrictAntiOn (bgPDFReal μ σ δ) (Set.Ici r₃) := by
  obtain ⟨s₁, hs₁, s₂, hs₂, _, _, hg₁, hg₂, _⟩ := exists_three_roots_of_mem_CSet hC
  have hσ := sigma_pos_of_mem_CSet hC
  obtain ⟨_, _, _, hneg3⟩ := bgLogDeriv_signs_of_roots hC hs₁ hg₁ hs₂ hg₂ hr₃ hg₃
  refine strictAntiOn_of_deriv_neg (convex_Ici r₃) (continuous_bgPDFReal μ σ δ).continuousOn
    fun x hx ↦ ?_
  rw [deriv_bgPDFReal_eq hσ, interior_Ici] at *
  exact mul_neg_of_pos_of_neg (bgPDFReal_pos hσ μ δ x) (hneg3 x hx)

/-- Bimodality theorem: for every `(μ, σ, δ) ∈ CSet`, `bgPDFReal μ σ δ` has unique critical
points `r₁ ∈ (-1, 0)`, `r₂ ∈ (0, 2)`, `r₃ ∈ (2, 3)`, is strictly increasing on `(-∞, r₁]` and
`[r₂, r₃]`, strictly decreasing on `[r₁, r₂]` and `[r₃, +∞)`, has exactly two local maxima `r₁`
and `r₃` and a unique local minimum `r₂`, attains its global maximum in `{r₁, r₃}`, and is
neither unimodal nor strictly unimodal. -/
theorem bgPDFReal_bimodal {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂ ∈ Set.Ioo (0 : ℝ) 2, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      bgLogDeriv μ σ δ r₁ = 0 ∧ bgLogDeriv μ σ δ r₂ = 0 ∧ bgLogDeriv μ σ δ r₃ = 0 ∧
      StrictMonoOn (bgPDFReal μ σ δ) (Set.Iic r₁) ∧
      StrictAntiOn (bgPDFReal μ σ δ) (Set.Icc r₁ r₂) ∧
      StrictMonoOn (bgPDFReal μ σ δ) (Set.Icc r₂ r₃) ∧
      StrictAntiOn (bgPDFReal μ σ δ) (Set.Ici r₃) ∧
      (∀ x ∈ Set.Iic r₂, x ≠ r₁ → bgPDFReal μ σ δ x < bgPDFReal μ σ δ r₁) ∧
      (∀ x ∈ Set.Icc r₁ r₃, x ≠ r₂ → bgPDFReal μ σ δ r₂ < bgPDFReal μ σ δ x) ∧
      (∀ x ∈ Set.Ici r₂, x ≠ r₃ → bgPDFReal μ σ δ x < bgPDFReal μ σ δ r₃) ∧
      (∀ x, IsLocalMax (bgPDFReal μ σ δ) x ↔ x = r₁ ∨ x = r₃) ∧
      (∀ x, IsLocalMin (bgPDFReal μ σ δ) x ↔ x = r₂) ∧
      (∀ x, bgPDFReal μ σ δ x ≤ max (bgPDFReal μ σ δ r₁) (bgPDFReal μ σ δ r₃)) ∧
      (¬ ∃ m : ℝ, MonotoneOn (bgPDFReal μ σ δ) (Set.Iic m) ∧
        AntitoneOn (bgPDFReal μ σ δ) (Set.Ici m)) ∧
      (¬ ∃! m : ℝ, IsLocalMax (bgPDFReal μ σ δ) m) := by
  have hσ := sigma_pos_of_mem_CSet hC
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hu₁, hu₂, hu₃, hall, _⟩ := unique_roots_of_mem_CSet hC
  have hg₁ : bgLogDeriv μ σ δ r₁ = 0 := (hu₁ r₁ hr₁.2.le).mpr rfl
  have hg₂ : bgLogDeriv μ σ δ r₂ = 0 := (hu₂ r₂ hr₂).mpr rfl
  have hg₃ : bgLogDeriv μ σ δ r₃ = 0 :=
    (hu₃ r₃ ((two_div_delta_lt_two_of_mem_CSet hC).le.trans hr₃.1.le)).mpr rfl
  have hr₁₂ : r₁ < r₂ := hr₁.2.trans hr₂.1
  have hr₂₃ : r₂ < r₃ := hr₂.2.trans hr₃.1
  have hmono1 := strictMonoOn_bgPDFReal_Iic hC hr₁ hg₁
  have hanti12 := strictAntiOn_bgPDFReal_Icc_12 hC hr₁ hg₁ hr₂ hg₂
  have hmono23 := strictMonoOn_bgPDFReal_Icc_23 hC hr₂ hg₂ hr₃ hg₃
  have hanti3 := strictAntiOn_bgPDFReal_Ici hC hr₃ hg₃
  have hmax1_strict : ∀ x ∈ Set.Iic r₂, x ≠ r₁ → bgPDFReal μ σ δ x < bgPDFReal μ σ δ r₁ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono1 hlt.le le_rfl hlt
    · exact hanti12 ⟨le_rfl, hr₁₂.le⟩ ⟨hgt.le, hx⟩ hgt
  have hmin2_strict : ∀ x ∈ Set.Icc r₁ r₃, x ≠ r₂ → bgPDFReal μ σ δ r₂ < bgPDFReal μ σ δ x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti12 ⟨hx.1, hlt.le⟩ ⟨hr₁₂.le, le_rfl⟩ hlt
    · exact hmono23 ⟨le_rfl, hr₂₃.le⟩ ⟨hgt.le, hx.2⟩ hgt
  have hmax3_strict : ∀ x ∈ Set.Ici r₂, x ≠ r₃ → bgPDFReal μ σ δ x < bgPDFReal μ σ δ r₃ := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono23 ⟨hx, hlt.le⟩ ⟨hr₂₃.le, le_rfl⟩ hlt
    · exact hanti3 le_rfl hgt.le hgt
  have hmax1 : IsLocalMax (bgPDFReal μ σ δ) r₁ :=
    Filter.eventually_of_mem (Iio_mem_nhds hr₁₂) fun x hx ↦
      if h : x = r₁ then h ▸ le_rfl else (hmax1_strict x hx.le h).le
  have hmin2 : IsLocalMin (bgPDFReal μ σ δ) r₂ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr₁₂ hr₂₃) fun x hx ↦
      if h : x = r₂ then h ▸ le_rfl else (hmin2_strict x ⟨hx.1.le, hx.2.le⟩ h).le
  have hmax3 : IsLocalMax (bgPDFReal μ σ δ) r₃ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr₂₃) fun x hx ↦
      if h : x = r₃ then h ▸ le_rfl else (hmax3_strict x hx.le h).le
  have hnot_max2 : ¬ IsLocalMax (bgPDFReal μ σ δ) r₂ :=
    not_isLocalMax_of_right_gt hr₂₃ fun x hx ↦
      hmin2_strict x ⟨(hr₁₂.trans hx.1).le, hx.2.le⟩ hx.1.ne'
  have hnot_min1 : ¬ IsLocalMin (bgPDFReal μ σ δ) r₁ :=
    not_isLocalMin_of_right_lt hr₁₂ fun x hx ↦ hmax1_strict x hx.2.le hx.1.ne'
  have hnot_min3 : ¬ IsLocalMin (bgPDFReal μ σ δ) r₃ :=
    not_isLocalMin_of_right_lt (lt_add_one r₃) fun x hx ↦
      hmax3_strict x (hr₂₃.trans hx.1).le hx.1.ne'
  have hmax_iff : ∀ x, IsLocalMax (bgPDFReal μ σ δ) x ↔ x = r₁ ∨ x = r₃ := fun x ↦ by
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases (hall x).mp (isLocalMax_bgPDFReal_implies_bgLogDeriv_eq_zero hσ hx) with
      rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx hnot_max2
    · exact Or.inr rfl
  have hmin_iff : ∀ x, IsLocalMin (bgPDFReal μ σ δ) x ↔ x = r₂ := fun x ↦ by
    refine ⟨fun hx ↦ ?_, by rintro rfl; exact hmin2⟩
    have hzero := hx.hasDerivAt_eq_zero (hasDerivAt_bgPDFReal hσ μ δ x)
    have hroot := (mul_eq_zero.mp hzero).resolve_left (bgPDFReal_pos hσ μ δ x).ne'
    rcases (hall x).mp hroot with rfl | rfl | rfl
    · exact absurd hx hnot_min1
    · rfl
    · exact absurd hx hnot_min3
  have hglob : ∀ x, bgPDFReal μ σ δ x ≤ max (bgPDFReal μ σ δ r₁) (bgPDFReal μ σ δ r₃) := fun x ↦ by
    rcases le_or_gt x r₂ with hx2 | hx2
    · exact if h : x = r₁ then h ▸ le_max_left _ _ else
        (hmax1_strict x hx2 h).le.trans (le_max_left _ _)
    · exact if h : x = r₃ then h ▸ le_max_right _ _ else
        (hmax3_strict x hx2.le h).le.trans (le_max_right _ _)
  have hnot_uni :
      ¬ ∃ m : ℝ, MonotoneOn (bgPDFReal μ σ δ) (Set.Iic m) ∧
        AntitoneOn (bgPDFReal μ σ δ) (Set.Ici m) := by
    rintro ⟨m, hm_mono, hm_anti⟩
    rcases le_or_gt m r₂ with hm | hm
    · exact not_le_of_gt (hmax3_strict r₂ le_rfl hr₂₃.ne)
        (hm_anti hm (hm.trans hr₂₃.le) hr₂₃.le)
    · exact not_le_of_gt (hmax1_strict r₂ le_rfl hr₁₂.ne')
        (hm_mono (hr₁₂.le.trans hm.le) hm.le hr₁₂.le)
  have hnot_suni : ¬ ∃! m : ℝ, IsLocalMax (bgPDFReal μ σ δ) m := by
    rintro ⟨m, _, hm2⟩
    linarith [hm2 r₁ hmax1, hm2 r₃ hmax3, hr₁₂, hr₂₃]
  exact ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hg₁, hg₂, hg₃, hmono1, hanti12, hmono23, hanti3,
    hmax1_strict, hmin2_strict, hmax3_strict, hmax_iff, hmin_iff, hglob, hnot_uni, hnot_suni⟩

/-- Bimodality corollary assuming `r₂ ∈ DSet μ σ δ`. -/
theorem bgPDFReal_bimodal_of_mem_DSet {μ σ δ r₂ : ℝ} (hD : r₂ ∈ DSet μ σ δ) :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂' ∈ Set.Ioo (0 : ℝ) 2, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      StrictMonoOn (bgPDFReal μ σ δ) (Set.Iic r₁) ∧
      StrictAntiOn (bgPDFReal μ σ δ) (Set.Icc r₁ r₂') ∧
      StrictMonoOn (bgPDFReal μ σ δ) (Set.Icc r₂' r₃) ∧
      StrictAntiOn (bgPDFReal μ σ δ) (Set.Ici r₃) ∧
      (∀ x, IsLocalMax (bgPDFReal μ σ δ) x ↔ x = r₁ ∨ x = r₃) ∧
      (∀ x, IsLocalMin (bgPDFReal μ σ δ) x ↔ x = r₂') := by
  obtain ⟨r₁, hr₁, r₂', hr₂', r₃, hr₃, _, _, _, h1, h2, h3, h4, _, _, _, hm, hn, _⟩ :=
    bgPDFReal_bimodal hD.1
  exact ⟨r₁, hr₁, r₂', hr₂', r₃, hr₃, h1, h2, h3, h4, hm, hn⟩

/-- Non-vacuity witness for bimodality at `(μ, σ, δ) = (1, 1, 2)`: the unique critical points
satisfy `r₁ ∈ (-1, 0)`, `r₂ ∈ (1/4, 1/2)`, `r₃ ∈ (2, 3)`, and `bgPDFReal 1 1 2` is genuinely
bimodal. -/
theorem bgPDFReal_one_one_two_bimodal :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      bgLogDeriv 1 1 2 r₁ = 0 ∧ bgLogDeriv 1 1 2 r₂ = 0 ∧ bgLogDeriv 1 1 2 r₃ = 0 ∧
      r₂ ∈ DSetTrue 1 1 2 ∧ r₂ ∈ DSet 1 1 2 ∧
      StrictMonoOn (bgPDFReal 1 1 2) (Set.Iic r₁) ∧
      StrictAntiOn (bgPDFReal 1 1 2) (Set.Icc r₁ r₂) ∧
      StrictMonoOn (bgPDFReal 1 1 2) (Set.Icc r₂ r₃) ∧
      StrictAntiOn (bgPDFReal 1 1 2) (Set.Ici r₃) ∧
      (∀ x, IsLocalMax (bgPDFReal 1 1 2) x ↔ x = r₁ ∨ x = r₃) ∧
      (∀ x, IsLocalMin (bgPDFReal 1 1 2) x ↔ x = r₂) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hg₁, hg₂, hg₃, h1, h2, h3, h4, _, _, _, hm, hn, _⟩ :=
    bgPDFReal_bimodal two_mem_CSet_one_one
  obtain ⟨r₂_ex, hr₂_ex, hgr₂_ex, hd_ex, _⟩ := exists_root_one_one_two_isLocalMin_not_isLocalMax
  obtain ⟨_, _, _, _, _, _, _, hu₂, _⟩ := unique_roots_of_mem_CSet two_mem_CSet_one_one
  have hr₂_Ioo : r₂_ex ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hr₂_ex.1], by linarith [hr₂_ex.2]⟩
  have heq : r₂ = r₂_ex := ((hu₂ r₂ hr₂).mp hg₂).trans ((hu₂ r₂_ex hr₂_Ioo).mp hgr₂_ex).symm
  subst heq
  have hr₂_DT : r₂ ∈ DSetTrue 1 1 2 := ⟨two_mem_CSet_one_one, hd_ex⟩
  exact ⟨r₁, hr₁, r₂, hr₂_ex, r₃, hr₃, hg₁, hgr₂_ex, hg₃, hr₂_DT,
    DSetTrue_subset_DSet 1 1 2 hr₂_DT, h1, h2, h3, h4, hm, hn⟩

/-! ### Survival and hazard rate functions -/

/-- Survival function $S_{\mathrm{BG}}(x; \mu, \sigma, \delta) = 1 - F_{\mathrm{BG}}(x)$ of the
bimodal Gumbel distribution. -/
@[expose] def bgSurvival (μ σ δ x : ℝ) : ℝ :=
  1 - cdf (bgMeasure μ σ δ) x

/-- Unfolding lemma for `bgSurvival`. -/
theorem bgSurvival_def (μ σ δ x : ℝ) :
    bgSurvival μ σ δ x = 1 - cdf (bgMeasure μ σ δ) x := rfl

/-- Hazard rate function $H_{\mathrm{BG}}(x; \mu, \sigma, \delta) =
f_{\mathrm{BG}}(x) / S_{\mathrm{BG}}(x)$ of the bimodal Gumbel distribution. -/
@[expose] def bgHazard (μ σ δ x : ℝ) : ℝ :=
  bgPDFReal μ σ δ x / bgSurvival μ σ δ x

/-- Unfolding lemma for `bgHazard`. -/
theorem bgHazard_def (μ σ δ x : ℝ) :
    bgHazard μ σ δ x = bgPDFReal μ σ δ x / bgSurvival μ σ δ x := rfl

/-- For `0 < σ`, the BG cumulative distribution function `cdf (bgMeasure μ σ δ)` is strictly
increasing on `ℝ`. -/
theorem strictMono_cdf_bgMeasure {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    StrictMono (cdf (bgMeasure μ σ δ)) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  exact TauCeti.Probability.strictMono_cdf_of_eq_withDensity
    (bgMeasure_def μ σ δ) (measurable_bgPDFReal μ σ δ).aemeasurable (bgPDFReal_pos hσ μ δ)

/-- For `0 < σ`, the BG survival function `bgSurvival μ σ δ` is strictly decreasing on `ℝ`. -/
theorem strictAnti_bgSurvival {σ : ℝ} (hσ : 0 < σ) (μ δ : ℝ) :
    StrictAnti (bgSurvival μ σ δ) := fun _ _ hxy ↦
  sub_lt_sub_left (strictMono_cdf_bgMeasure hσ μ δ hxy) 1

/-- For `0 < σ`, the BG survival function `bgSurvival μ σ δ` is strictly positive everywhere. -/
theorem bgSurvival_pos {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) : 0 < bgSurvival μ σ δ x := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  have hlt := strictMono_cdf_bgMeasure hσ μ δ (lt_add_one x)
  have hle := cdf_le_one (bgMeasure μ σ δ) (x + 1)
  rw [bgSurvival_def]
  linarith

/-- The BG survival function satisfies `bgSurvival μ σ δ x ≤ 1`. -/
theorem bgSurvival_le_one (μ σ δ x : ℝ) : bgSurvival μ σ δ x ≤ 1 := by
  rw [bgSurvival_def]
  linarith [cdf_nonneg (bgMeasure μ σ δ) x]

/-- For `0 < σ`, the BG survival function equals the upper-tail probability
`(bgMeasure μ σ δ).real (Ioi x)`. -/
theorem bgSurvival_eq_measureReal_Ioi {σ : ℝ} (hσ : 0 < σ) (μ δ x : ℝ) :
    bgSurvival μ σ δ x = (bgMeasure μ σ δ).real (Set.Ioi x) := by
  let _ : IsProbabilityMeasure (bgMeasure μ σ δ) := isProbabilityMeasure_bgMeasure hσ μ δ
  rw [bgSurvival_def, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- Whenever `0 < σ` and `bgPDFReal μ σ δ` is strictly increasing on a set `s`, `bgHazard μ σ δ`
is also strictly increasing on `s`. -/
theorem strictMonoOn_bgHazard_of_strictMonoOn_bgPDFReal {σ : ℝ} (hσ : 0 < σ) {μ δ : ℝ}
    {s : Set ℝ} (hf : StrictMonoOn (bgPDFReal μ σ δ) s) :
    StrictMonoOn (bgHazard μ σ δ) s := by
  intro x hx y hy hxy
  rw [bgHazard_def, bgHazard_def]
  exact (div_lt_div_of_pos_right (hf hx hy hxy) (bgSurvival_pos hσ μ δ x)).trans
    (div_lt_div_of_pos_left (bgPDFReal_pos hσ μ δ y) (bgSurvival_pos hσ μ δ y)
      (strictAnti_bgSurvival hσ μ δ hxy))

/-- Under `(μ, σ, δ) ∈ CSet`, `bgHazard μ σ δ` is strictly increasing on `(-∞, r₁]`. -/
theorem strictMonoOn_bgHazard_Iic_r1 {μ σ δ r₁ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₁ : r₁ ∈ Set.Ioo (-1 : ℝ) 0) (hg₁ : bgLogDeriv μ σ δ r₁ = 0) :
    StrictMonoOn (bgHazard μ σ δ) (Set.Iic r₁) :=
  strictMonoOn_bgHazard_of_strictMonoOn_bgPDFReal (sigma_pos_of_mem_CSet hC)
    (strictMonoOn_bgPDFReal_Iic hC hr₁ hg₁)

/-- Under `(μ, σ, δ) ∈ CSet`, `bgHazard μ σ δ` is strictly increasing on `[r₂, r₃]`. -/
theorem strictMonoOn_bgHazard_Icc_r2_r3 {μ σ δ r₂ r₃ : ℝ} (hC : (μ, σ, δ) ∈ CSet)
    (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 2) (hg₂ : bgLogDeriv μ σ δ r₂ = 0)
    (hr₃ : r₃ ∈ Set.Ioo (2 : ℝ) 3) (hg₃ : bgLogDeriv μ σ δ r₃ = 0) :
    StrictMonoOn (bgHazard μ σ δ) (Set.Icc r₂ r₃) :=
  strictMonoOn_bgHazard_of_strictMonoOn_bgPDFReal (sigma_pos_of_mem_CSet hC)
    (strictMonoOn_bgPDFReal_Icc_23 hC hr₂ hg₂ hr₃ hg₃)

/-- Combined increasing hazard-rate intervals under `(μ, σ, δ) ∈ CSet`. -/
theorem bgHazard_strictMonoOn_of_mem_CSet {μ σ δ : ℝ} (hC : (μ, σ, δ) ∈ CSet) :
    ∃ r₁ ∈ Set.Ioo (-1 : ℝ) 0, ∃ r₂ ∈ Set.Ioo (0 : ℝ) 2, ∃ r₃ ∈ Set.Ioo (2 : ℝ) 3,
      bgLogDeriv μ σ δ r₁ = 0 ∧ bgLogDeriv μ σ δ r₂ = 0 ∧ bgLogDeriv μ σ δ r₃ = 0 ∧
      StrictMonoOn (bgHazard μ σ δ) (Set.Iic r₁) ∧
      StrictMonoOn (bgHazard μ σ δ) (Set.Icc r₂ r₃) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hg₁, hg₂, hg₃, _⟩ := bgPDFReal_bimodal hC
  exact ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hg₁, hg₂, hg₃,
    strictMonoOn_bgHazard_Iic_r1 hC hr₁ hg₁,
    strictMonoOn_bgHazard_Icc_r2_r3 hC hr₂ hg₂ hr₃ hg₃⟩

/-- At `(μ, σ, δ) = (1, 1, 2)`, `bgHazard 1 1 2 (1 / 2) < bgHazard 1 1 2 (3 / 4)`. -/
theorem bgHazard_one_one_two_half_lt_three_quarters :
    bgHazard 1 1 2 (1 / 2) < bgHazard 1 1 2 (3 / 4) := by
  obtain ⟨_, _, r₂, hr₂, r₃, hr₃, _, hgr₂, hgr₃, _⟩ := bgPDFReal_one_one_two_bimodal
  have hmono := strictMonoOn_bgHazard_Icc_r2_r3 two_mem_CSet_one_one
    ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩ hgr₂ hr₃ hgr₃
  exact hmono ⟨hr₂.2.le, (by norm_num : (1 / 2 : ℝ) ≤ 2).trans hr₃.1.le⟩
    ⟨hr₂.2.le.trans (by norm_num), (by norm_num : (3 / 4 : ℝ) ≤ 2).trans hr₃.1.le⟩ (by norm_num)

/-- At `(μ, σ, δ) = (1, 1, 2)`, the hazard rate function is not decreasing on `DSet 1 1 2`,
since both `1 / 2 < 3 / 4` belong to `DSet 1 1 2` and
`bgHazard 1 1 2 (1 / 2) < bgHazard 1 1 2 (3 / 4)`. -/
theorem not_antitoneOn_bgHazard_DSet :
    ¬ AntitoneOn (bgHazard 1 1 2) (DSet 1 1 2) := by
  intro hanti
  have hle := hanti half_mem_DSet_one_one_two three_quarters_mem_DSet_one_one_two (by norm_num)
  exact not_lt_of_ge hle bgHazard_one_one_two_half_lt_three_quarters

/-- At `(μ, σ, δ) = (1, 1, 2)`, the hazard rate function is not decreasing on `DSetTrue 1 1 2`. -/
theorem not_antitoneOn_bgHazard_DSetTrue :
    ¬ AntitoneOn (bgHazard 1 1 2) (DSetTrue 1 1 2) := by
  intro hanti
  have h1 := Icc_half_three_quarters_subset_DSetTrue ⟨le_rfl, by norm_num⟩
  have h2 := Icc_half_three_quarters_subset_DSetTrue ⟨by norm_num, le_rfl⟩
  exact not_lt_of_ge (hanti h1 h2 (by norm_num)) bgHazard_one_one_two_half_lt_three_quarters

end Papers.arxiv_2106_10398
end
