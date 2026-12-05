module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result", arXiv:2106.02002, https://arxiv.org/abs/2106.02002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2106_02002.AsymptoticCoefficients
public import Papers.arxiv_2106_02002.GammaRoot
public import Papers.arxiv_2106_02002.RobbinsFunctions
public import Papers.arxiv_2106_02002.SelfRootDiffCoeff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Self-Root Differences and Refined Factorial-Root Estimates

This module formalizes the forward-difference sequence
$s_n = T(n + 1) - T(n) = (n + 1)(n + 1)^{1/(n + 1)} - n \cdot n^{1/n}$ and its applications to the
scaled factorial-root differences $S_n = e((n + 1)!)^{1/(n + 1)} - e(n!)^{1/n}$, under standard
Lean axioms.

We prove the asymptotic limits $\lim_{x \to \infty} \textsl{a}_s'(x) = 0$ and
$\lim_{x \to \infty} \textsl{a}_s(x) = 1$ (via L'Hôpital's rule), apply the Mean Value Theorem to
derive strict monotonicity and two-sided $\textsl{a}_s$-bounds for $s_n$, characterize when
$\textsl{a}_s(n) < 1$ holds (establishing the source erratum at $n = 1, \dots, 6$ while proving
the discrete bound $s_n < 1 + 1 / n$ for all $n \ge 1$), and derive the Robbins-based upper
estimates for $S_n$ culminating in $S_n < 1 + 1.1 / n$ for all $n \ge 1$.

## Main declarations

* `Papers.arxiv_2106_02002.selfRootDiff`:
  the forward difference $s_n = T(n + 1) - T(n)$, with `selfRootDiff_def`, `selfRootDiff_eq`, and
  `selfRootDiff_one`.
* `Papers.arxiv_2106_02002.deriv_selfRootDiffCoeff_eq_mul_sq`,
  `Papers.arxiv_2106_02002.tendsto_deriv_selfRootDiffCoeff_atTop`,
  `Papers.arxiv_2106_02002.tendsto_selfRootDiffCoeff_atTop`:
  derivative identity and limits $\textsl{a}_s'(x) \to 0$ and $\textsl{a}_s(x) \to 1$.
* `Papers.arxiv_2106_02002.exists_selfRootDiff_eq_deriv_scaledSelfRoot`,
  `Papers.arxiv_2106_02002.selfRootDiff_deriv_bounds`,
  `Papers.arxiv_2106_02002.selfRootDiff_explicit_bounds`:
  Mean Value Theorem representation and explicit bounds for $s_n$.
* `Papers.arxiv_2106_02002.tendsto_selfRootDiff_atTop`,
  `Papers.arxiv_2106_02002.selfRootDiff_one_lt_two`,
  `Papers.arxiv_2106_02002.strictAntiOn_selfRootDiff`,
  `Papers.arxiv_2106_02002.one_lt_selfRootDiff`,
  `Papers.arxiv_2106_02002.selfRootDiff_bounds`,
  `Papers.arxiv_2106_02002.tendsto_selfRootDiffCoeff_natCast_atTop`,
  `Papers.arxiv_2106_02002.selfRootDiff_main_properties`:
  main properties of $s_n$ and $\textsl{a}_s(n)$.
* `Papers.arxiv_2106_02002.selfRootDiffCoeff_lt_one_of_le`,
  `Papers.arxiv_2106_02002.selfRootDiffCoeff_lt_one_of_seven_le`,
  `Papers.arxiv_2106_02002.selfRootDiffCoeff_natCast_lt_one_iff`,
  `Papers.arxiv_2106_02002.selfRootDiff_lt_one_add_inv`:
  characterization of $\textsl{a}_s(n) < 1$ and the discrete bound $s_n < 1 + 1 / n$.
* `Papers.arxiv_2106_02002.factorialRootDiff_lt_half_robbins_sub`,
  `Papers.arxiv_2106_02002.two_lt_selfRootDiff_add_and_lt`,
  `Papers.arxiv_2106_02002.two_lt_scaledSelfRoot_two_succ_sub_and_lt`,
  `Papers.arxiv_2106_02002.factorialRootDiff_lt_robbinsUpperFactor_mul`,
  `Papers.arxiv_2106_02002.factorialRootDiff_lt_one_add_half_add_asympCoeff`,
  `Papers.arxiv_2106_02002.factorialRootDiff_lt_one_add_div`:
  Robbins upper bounds on $S_n$ and the global estimate $S_n < 1 + 1.1 / n$ for $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2106.02002`):
  - Section 3 (``, lines 309–354):
    - Definition of $s_n$ (line 310): `selfRootDiff`, `selfRootDiff_def`, `selfRootDiff_eq`,
      `selfRootDiff_one`.
    - Lines 312–324 (``): `deriv_selfRootDiffCoeff_eq_mul_sq`,
      `tendsto_deriv_selfRootDiffCoeff_atTop`, `tendsto_selfRootDiffCoeff_atTop`.
    - Lines 326–329 (``): `exists_selfRootDiff_eq_deriv_scaledSelfRoot`,
      `selfRootDiff_deriv_bounds`, `selfRootDiff_explicit_bounds`.
    - `` (lines 330–342): `tendsto_selfRootDiff_atTop`,
      `selfRootDiff_one_lt_two`, `strictAntiOn_selfRootDiff`, `one_lt_selfRootDiff`,
      `selfRootDiff_bounds`, `tendsto_selfRootDiffCoeff_natCast_atTop`,
      `selfRootDiff_main_properties`.
    - `` & `` (lines 345–353):
      `selfRootDiffCoeff_lt_one_of_le`, `selfRootDiffCoeff_lt_one_of_seven_le`,
      `selfRootDiffCoeff_one`, `one_lt_selfRootDiffCoeff_two`–`six`,
      `one_lt_selfRootDiffCoeff_of_two_le_le_six`, `selfRootDiffCoeff_natCast_lt_one_iff`,
      `selfRootDiff_lt_one_add_inv`.
  - Section 4 (``, lines 373–386):
    - `` (line 375): `factorialRootDiff_lt_half_robbins_sub`.
    - Line 377: `two_lt_selfRootDiff_add_and_lt`, `two_lt_scaledSelfRoot_two_succ_sub_and_lt`.
    - `` (line 379): `factorialRootDiff_lt_robbinsUpperFactor_mul`.
    - `` (lines 382–385): `factorialRootDiff_lt_one_add_half_add_asympCoeff`,
      `factorialRootDiff_lt_one_add_div`.

## Formalization Notes

* Display `` (`main.tex`, lines 350–353)
  asserts $\textsl{a}_s(n) < 1$ for all $n \ge 1$ by direct computation for $n = 1, \dots, 6$.
  In fact $\textsl{a}_s(1) = 1$ (`selfRootDiffCoeff_one`) and $1 < \textsl{a}_s(n)$ for every
  $n \in \{2, 3, 4, 5, 6\}$ (`one_lt_selfRootDiffCoeff_of_two_le_le_six`), so
  $\textsl{a}_s(n) < 1 \iff n \ge 7$ (`selfRootDiffCoeff_natCast_lt_one_iff`). Nevertheless, the
  discrete bound $s_n < 1 + 1 / n$ intended from combining `` with
  Theorem 1(c) remains true for all $n \ge 1$ (`selfRootDiff_lt_one_add_inv`), verified directly
  for $1 \le n \le 6$ via rational power estimates.
* Line 345 omits `- x` in the inline formula for $\textsl{a}_s(x)$ (matching line 282, formalized
  as `selfRootDiffCoeff_eq`), while the proof of `` uses the true formula.
* Line 385 notes that $0.5 + a_R(n + 1) < 1.1$ holds for $n \ge 10$ and suggests computing
  $\textsl{a}_S(1), \dots, \textsl{a}_S(9)$; in fact $n + 1 \ge 10$ already gives $n \ge 9$, and
  for $1 \le n \le 7$ monotonicity $S_n \le S_1 < 1.15$ suffices while $n = 8$ follows from
  $S_8 < R(9)(1 + 1/16) < 1 + 1.1/8$ (`factorialRootDiff_lt_one_add_div`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02002

/-! ### Forward difference `selfRootDiff` -/

/-- The forward difference $s_n = T(n + 1) - T(n) = (n + 1)^{1 + 1/(n + 1)} - n^{1 + 1/n}$. -/
noncomputable def selfRootDiff (n : ℕ) : ℝ :=
  scaledSelfRoot ((n : ℝ) + 1) - scaledSelfRoot (n : ℝ)

/-- Definitional unfolding of `selfRootDiff`. -/
theorem selfRootDiff_def (n : ℕ) :
    selfRootDiff n = scaledSelfRoot ((n : ℝ) + 1) - scaledSelfRoot (n : ℝ) := by
  rfl

/-- Explicit radical formula $s_n = (n + 1)(n + 1)^{1/(n + 1)} - n \cdot n^{1/n}$. -/
theorem selfRootDiff_eq (n : ℕ) :
    selfRootDiff n =
      ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1)) -
        (n : ℝ) * (n : ℝ) ^ (1 / (n : ℝ)) := by
  rw [selfRootDiff_def, scaledSelfRoot_def, scaledSelfRoot_def, selfRoot_def, selfRoot_def]

/-- Exact value $s_1 = 2\sqrt{2} - 1$ at $n = 1$. -/
theorem selfRootDiff_one :
    selfRootDiff 1 = 2 * Real.sqrt 2 - 1 := by
  rw [selfRootDiff_def, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, scaledSelfRoot_one,
    scaledSelfRoot_def, selfRoot_def, Real.sqrt_eq_rpow]

/-! ### Derivative and limits of `selfRootDiffCoeff` -/

/-- Derivative of $\textsl{a}_s(x)$ for $x > 0$ in squared-quotient form:
$\textsl{a}_s'(x) = P(x) (((\ln x - 1) / x)^2 - (\ln x) / x + 1) - 1$. -/
theorem deriv_selfRootDiffCoeff_eq_mul_sq {x : ℝ} (hx : 0 < x) :
    deriv selfRootDiffCoeff x =
      selfRoot x * (((Real.log x - 1) / x) ^ 2 - Real.log x / x + 1) - 1 := by
  rw [deriv_selfRootDiffCoeff hx]
  field_simp [hx.ne']
  ring

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine (tendsto_log_div_rpow_atTop zero_lt_one).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.rpow_one]

/-- Asymptotic limit $\lim_{x \to \infty} \textsl{a}_s'(x) = 0$. -/
theorem tendsto_deriv_selfRootDiffCoeff_atTop :
    Tendsto (deriv selfRootDiffCoeff) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun x : ℝ ↦ (Real.log x - 1) / x) atTop (𝓝 0) := by
    have hs : Tendsto (fun x : ℝ ↦ Real.log x / x - 1 / x) atTop (𝓝 0) := by
      simpa using tendsto_log_div_self_atTop.sub hinv
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hlim : Tendsto
      (fun x : ℝ ↦ selfRoot x * (((Real.log x - 1) / x) ^ 2 - Real.log x / x + 1) - 1)
      atTop (𝓝 0) := by
    simpa using (tendsto_selfRoot_atTop.mul
      (((hsub.pow 2).sub tendsto_log_div_self_atTop).add
        (tendsto_const_nhds (x := (1 : ℝ))))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (deriv_selfRootDiffCoeff_eq_mul_sq hx).symm

/-- Asymptotic limit $\lim_{x \to \infty} \textsl{a}_s(x) = 1$, proved via L'Hôpital's rule on
$\textsl{a}_s(x) = (T'(x) - 1) / (1 / x)$. -/
theorem tendsto_selfRootDiffCoeff_atTop :
    Tendsto selfRootDiffCoeff atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun x ↦ deriv scaledSelfRoot x - 1
  let g : ℝ → ℝ := fun x ↦ 1 / x
  have hderiv_s : ∀ {x : ℝ}, 0 < x → DifferentiableAt ℝ (deriv scaledSelfRoot) x := by
    intro x hx
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + selfRootDiffCoeff t / t)
        (0 + ((deriv selfRootDiffCoeff x * x - selfRootDiffCoeff x * 1) / x ^ 2)) x := by
      have hd := (hasDerivAt_selfRootDiffCoeff hx).div (hasDerivAt_id x) hx.ne'
      rw [← deriv_selfRootDiffCoeff hx] at hd
      exact (hasDerivAt_const x 1).add hd
    have hev : (fun t : ℝ ↦ 1 + selfRootDiffCoeff t / t) =ᶠ[𝓝 x] deriv scaledSelfRoot := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (deriv_scaledSelfRoot_eq_one_add_div ht.ne').symm
    exact hq.differentiableAt.congr_of_eventuallyEq hev.symm
  have hdf : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ f x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hderiv_s hx).sub (differentiableAt_const 1)
  have hg_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt g (-1 / x ^ 2) x := by
    intro x hx
    refine ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    simp only [id]
    ring
  have hg' : ∀ᶠ x : ℝ in atTop, deriv g x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [(hg_deriv hx).deriv]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hx.ne')
  have hf_top : Tendsto f atTop (𝓝 0) := by
    simpa [f] using tendsto_deriv_scaledSelfRoot_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hg_top : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv : Tendsto (fun x : ℝ ↦ deriv f x / deriv g x) atTop (𝓝 1) := by
    have hlog_half : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_div_rpow_atTop (by norm_num)
    have hinv_half : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have hlim : Tendsto
        (fun x : ℝ ↦
          -selfRoot x * ((Real.log x / x ^ (1 / 2 : ℝ) - 1 / x ^ (1 / 2 : ℝ)) ^ 2 - 1))
        atTop (𝓝 1) := by
      simpa using tendsto_selfRoot_atTop.neg.mul
        (((hlog_half.sub hinv_half).pow 2).sub (tendsto_const_nhds (x := (1 : ℝ))))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hdf_eq : deriv f x = deriv (deriv scaledSelfRoot) x := by simp [f]
    rw [hdf_eq, (hg_deriv hx).deriv, deriv_deriv_scaledSelfRoot hx, scaledSelfRoot_def]
    have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have hfrac : (Real.log x / x ^ (1 / 2 : ℝ) - 1 / x ^ (1 / 2 : ℝ)) ^ 2 =
        (Real.log x - 1) ^ 2 / x := by
      rw [← sub_div, div_pow, hsq]
    rw [hfrac]
    field_simp [hx.ne']
  have hlhop := deriv.lhopital_zero_atTop hdf hg' hf_top hg_top hdiv
  refine hlhop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [f, g, selfRootDiffCoeff_def, asympCoeff_def]
  field_simp [hx.ne']

/-! ### Mean Value Theorem, explicit bounds, and main properties of `selfRootDiff` -/

/-- Mean Value Theorem representation: for every $n \ge 1$, there exists $x \in (n, n + 1)$ such
that $s_n = T'(x)$. -/
theorem exists_selfRootDiff_eq_deriv_scaledSelfRoot {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Ioo (n : ℝ) ((n : ℝ) + 1), selfRootDiff n = deriv scaledSelfRoot x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : ContinuousOn scaledSelfRoot (Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx ↦
    (hasDerivAt_scaledSelfRoot (lt_of_lt_of_le hn_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt scaledSelfRoot (deriv scaledSelfRoot x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hn_pos.trans hx.1
    rw [deriv_scaledSelfRoot_eq_selfRoot_mul hx_pos]
    exact hasDerivAt_scaledSelfRoot hx_pos
  obtain ⟨x, hx_mem, hslope⟩ :=
    exists_hasDerivAt_eq_slope scaledSelfRoot (deriv scaledSelfRoot)
      (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
  refine ⟨x, hx_mem, ?_⟩
  rw [selfRootDiff_def]
  linarith [show (scaledSelfRoot ((n : ℝ) + 1) - scaledSelfRoot (n : ℝ)) /
      (((n : ℝ) + 1) - (n : ℝ)) = scaledSelfRoot ((n : ℝ) + 1) - scaledSelfRoot (n : ℝ) by ring]

/-- Derivative sandwich $1 < T'(n + 1) < s_n < T'(n)$ for every $n \ge 1$. -/
theorem selfRootDiff_deriv_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 < deriv scaledSelfRoot ((n : ℝ) + 1) ∧
      deriv scaledSelfRoot ((n : ℝ) + 1) < selfRootDiff n ∧
      selfRootDiff n < deriv scaledSelfRoot (n : ℝ) := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, hx_mem, hx_eq⟩ := exists_selfRootDiff_eq_deriv_scaledSelfRoot hn
  have h1 : 1 < deriv scaledSelfRoot ((n : ℝ) + 1) :=
    one_lt_deriv_scaledSelfRoot (by linarith)
  have h2 : deriv scaledSelfRoot ((n : ℝ) + 1) < deriv scaledSelfRoot x :=
    strictAntiOn_deriv_scaledSelfRoot_Ici (mem_Ici.mpr (by linarith [hx_mem.1]))
      (mem_Ici.mpr (by linarith)) hx_mem.2
  have h3 : deriv scaledSelfRoot x < deriv scaledSelfRoot (n : ℝ) :=
    strictAntiOn_deriv_scaledSelfRoot_Ici (mem_Ici.mpr hn_ge)
      (mem_Ici.mpr (by linarith [hx_mem.1])) hx_mem.1
  rw [← hx_eq] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Explicit derivative-formula bounds
$1 < (n + 1)^{1/(n + 1)} \frac{n + 2 - \ln(n + 1)}{n + 1} < s_n <
n^{1/n} \frac{n + 1 - \ln n}{n}$ for all $n \ge 1$. -/
theorem selfRootDiff_explicit_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 < ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1)) *
        (((n : ℝ) + 2 - Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)) ∧
      ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1)) *
          (((n : ℝ) + 2 - Real.log ((n : ℝ) + 1)) / ((n : ℝ) + 1)) < selfRootDiff n ∧
        selfRootDiff n <
          (n : ℝ) ^ (1 / (n : ℝ)) * (((n : ℝ) + 1 - Real.log (n : ℝ)) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2, h3⟩ := selfRootDiff_deriv_bounds hn
  rw [deriv_scaledSelfRoot_eq_selfRoot_mul (by linarith : (0 : ℝ) < (n : ℝ) + 1), selfRoot_def,
    show (n : ℝ) + 1 + 1 - Real.log ((n : ℝ) + 1) = (n : ℝ) + 2 - Real.log ((n : ℝ) + 1) by ring]
    at h1 h2
  rw [deriv_scaledSelfRoot_eq_selfRoot_mul hn_pos, selfRoot_def] at h3
  exact ⟨h1, h2, h3⟩

/-- Asymptotic limit $\lim_{n \to \infty} s_n = 1$. -/
theorem tendsto_selfRootDiff_atTop :
    Tendsto selfRootDiff atTop (𝓝 1) := by
  have hhi : Tendsto (fun n : ℕ ↦ deriv scaledSelfRoot (n : ℝ)) atTop (𝓝 1) :=
    tendsto_deriv_scaledSelfRoot_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ deriv scaledSelfRoot ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_deriv_scaledSelfRoot_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (selfRootDiff_deriv_bounds hn).2.1.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (selfRootDiff_deriv_bounds hn).2.2.le

/-- Initial upper bound $s_1 < 2$. -/
theorem selfRootDiff_one_lt_two :
    selfRootDiff 1 < 2 := by
  rw [selfRootDiff_one]
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- The sequence $s_n$ is strictly decreasing on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem strictAntiOn_selfRootDiff :
    StrictAntiOn selfRootDiff (Ici 1) := by
  have hstep {k : ℕ} (hk : 1 ≤ k) : selfRootDiff (k + 1) < selfRootDiff k := by
    have h1 := (selfRootDiff_deriv_bounds (by omega : 1 ≤ k + 1)).2.2
    have h2 := (selfRootDiff_deriv_bounds hk).2.1
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans h2
  intro m hm n hn hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn hn
  induction d with
  | zero => simpa using hstep hm
  | succ d ih =>
    have hnext : selfRootDiff (m + (d + 1) + 1) < selfRootDiff (m + d + 1) := by
      simpa [add_assoc] using hstep (by omega : 1 ≤ m + d + 1)
    exact hnext.trans ih

/-- Every term $s_n$ ($n \ge 1$) strictly exceeds $1$. -/
theorem one_lt_selfRootDiff {n : ℕ} (hn : 1 ≤ n) :
    1 < selfRootDiff n :=
  (selfRootDiff_deriv_bounds hn).1.trans (selfRootDiff_deriv_bounds hn).2.1

/-- Two-sided asymptotic-coefficient bounds
$1 + \textsl{a}_s(n + 1) / (n + 1) < s_n < 1 + \textsl{a}_s(n) / n$ for all $n \ge 1$. -/
theorem selfRootDiff_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 + selfRootDiffCoeff ((n : ℝ) + 1) / ((n : ℝ) + 1) < selfRootDiff n ∧
      selfRootDiff n < 1 + selfRootDiffCoeff (n : ℝ) / (n : ℝ) := by
  obtain ⟨_, hlo, hhi⟩ := selfRootDiff_deriv_bounds hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [deriv_scaledSelfRoot_eq_one_add_div hn1_ne] at hlo
  rw [deriv_scaledSelfRoot_eq_one_add_div hn_ne] at hhi
  exact ⟨hlo, hhi⟩

/-- Along the natural numbers, $\textsl{a}_s(n) \to 1$ as $n \to \infty$. -/
theorem tendsto_selfRootDiffCoeff_natCast_atTop :
    Tendsto (fun n : ℕ ↦ selfRootDiffCoeff (n : ℝ)) atTop (𝓝 1) :=
  tendsto_selfRootDiffCoeff_atTop.comp tendsto_natCast_atTop_atTop

/-- Bundled main properties of $s_n = (n + 1)^{1 + 1/(n + 1)} - n^{1 + 1/n}$:
(a) $\lim_{n \to \infty} s_n = 1$;
(b) $2 > s_1 > s_2 > \cdots > 1$;
(c) $1 + \textsl{a}_s(n + 1) / (n + 1) < s_n < 1 + \textsl{a}_s(n) / n$ for all $n \ge 1$;
(d) $\lim_{n \to \infty} \textsl{a}_s(n) = 1$. -/
theorem selfRootDiff_main_properties :
    Tendsto selfRootDiff atTop (𝓝 1) ∧
      (selfRootDiff 1 < 2 ∧
        StrictAntiOn selfRootDiff (Ici 1) ∧
        ∀ n : ℕ, 1 ≤ n → 1 < selfRootDiff n) ∧
      (∀ n : ℕ, 1 ≤ n →
        1 + selfRootDiffCoeff ((n : ℝ) + 1) / ((n : ℝ) + 1) < selfRootDiff n ∧
          selfRootDiff n < 1 + selfRootDiffCoeff (n : ℝ) / (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ selfRootDiffCoeff (n : ℝ)) atTop (𝓝 1) :=
  ⟨tendsto_selfRootDiff_atTop,
    ⟨selfRootDiff_one_lt_two, strictAntiOn_selfRootDiff, fun _ hn ↦ one_lt_selfRootDiff hn⟩,
    fun _ hn ↦ selfRootDiff_bounds hn,
    tendsto_selfRootDiffCoeff_natCast_atTop⟩

/-! ### Threshold for $\textsl{a}_s(n) < 1$ and unconditional bound $s_n < 1 + 1/n$ -/

/-- For every real $x \ge 6.7537$, $\textsl{a}_s(x) < 1$. -/
theorem selfRootDiffCoeff_lt_one_of_le {x : ℝ} (hx : 6.7537 ≤ x) :
    selfRootDiffCoeff x < 1 := by
  have hx_pos : 0 < x := by linarith
  have hden_pos : 0 < x + 1 - Real.log x := by
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hlt := selfRoot_lt_add_one_div_add_one_sub_log hx
  rw [lt_div_iff₀ hden_pos] at hlt
  rw [selfRootDiffCoeff_eq hx_pos]
  linarith

/-- For every integer $n \ge 7$, $\textsl{a}_s(n) < 1$. -/
theorem selfRootDiffCoeff_lt_one_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    selfRootDiffCoeff (n : ℝ) < 1 := by
  have h7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  exact selfRootDiffCoeff_lt_one_of_le (by linarith)

private theorem lt_rpow_inv_nat {a b : ℝ} {k : ℕ} (hb : 0 < b) (hk : k ≠ 0) (h : a ^ k < b) :
    a < b ^ (1 / (k : ℝ)) := by
  have hpos : 0 < b ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hb _
  have hpow : (b ^ (1 / (k : ℝ))) ^ k = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hk),
      Real.rpow_one]
  rw [← hpow] at h
  exact lt_of_pow_lt_pow_left₀ k hpos.le h

private theorem rpow_inv_nat_lt {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (hk : k ≠ 0)
    (h : b < a ^ k) : b ^ (1 / (k : ℝ)) < a := by
  have hpow : (b ^ (1 / (k : ℝ))) ^ k = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hk),
      Real.rpow_one]
  rw [← hpow] at h
  exact lt_of_pow_lt_pow_left₀ k ha h

/-- Exact value $\textsl{a}_s(1) = 1$ (counterexample at $n = 1$ to $\textsl{a}_s(n) < 1$). -/
theorem selfRootDiffCoeff_one :
    selfRootDiffCoeff 1 = 1 := by
  rw [selfRootDiffCoeff_eq zero_lt_one, selfRoot_one, Real.log_one]
  norm_num

/-- Counterexample at $n = 2$: $1 < \textsl{a}_s(2)$. -/
theorem one_lt_selfRootDiffCoeff_two :
    1 < selfRootDiffCoeff 2 := by
  rw [selfRootDiffCoeff_eq zero_lt_two, selfRoot_def]
  have hr : (1414 / 1000 : ℝ) < (2 : ℝ) ^ (1 / (2 : ℝ)) :=
    lt_rpow_inv_nat zero_lt_two (by decide) (by norm_num)
  have hl : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- Counterexample at $n = 3$: $1 < \textsl{a}_s(3)$. -/
theorem one_lt_selfRootDiffCoeff_three :
    1 < selfRootDiffCoeff 3 := by
  rw [selfRootDiffCoeff_eq (by norm_num : (0 : ℝ) < 3), selfRoot_def]
  have hr : (144 / 100 : ℝ) < (3 : ℝ) ^ (1 / (3 : ℝ)) :=
    lt_rpow_inv_nat (by norm_num) (by decide) (by norm_num)
  have hl : Real.log 3 < 1.1 := by linarith [Real.log_three_lt_d9]
  nlinarith

/-- Counterexample at $n = 4$: $1 < \textsl{a}_s(4)$. -/
theorem one_lt_selfRootDiffCoeff_four :
    1 < selfRootDiffCoeff 4 := by
  rw [selfRootDiffCoeff_eq (by norm_num : (0 : ℝ) < 4), selfRoot_def]
  have hr : (141 / 100 : ℝ) < (4 : ℝ) ^ (1 / (4 : ℝ)) :=
    lt_rpow_inv_nat (by norm_num) (by decide) (by norm_num)
  have hl : Real.log 4 < 1.388 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  nlinarith

/-- Counterexample at $n = 5$: $1 < \textsl{a}_s(5)$. -/
theorem one_lt_selfRootDiffCoeff_five :
    1 < selfRootDiffCoeff 5 := by
  rw [selfRootDiffCoeff_eq (by norm_num : (0 : ℝ) < 5), selfRoot_def]
  have hr : (137 / 100 : ℝ) < (5 : ℝ) ^ (1 / (5 : ℝ)) :=
    lt_rpow_inv_nat (by norm_num) (by decide) (by norm_num)
  have hl : Real.log 5 < 1.61 := by linarith [Real.log_five_lt_d9]
  nlinarith

/-- Counterexample at $n = 6$: $1 < \textsl{a}_s(6)$. -/
theorem one_lt_selfRootDiffCoeff_six :
    1 < selfRootDiffCoeff 6 := by
  rw [selfRootDiffCoeff_eq (by norm_num : (0 : ℝ) < 6), selfRoot_def]
  have hr : (1345 / 1000 : ℝ) < (6 : ℝ) ^ (1 / (6 : ℝ)) :=
    lt_rpow_inv_nat (by norm_num) (by decide) (by norm_num)
  have hl : Real.log 6 < 1.792 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  nlinarith

/-- Combined counterexample: for $2 \le n \le 6$, $1 < \textsl{a}_s(n)$. -/
theorem one_lt_selfRootDiffCoeff_of_two_le_le_six {n : ℕ} (h2 : 2 ≤ n) (h6 : n ≤ 6) :
    1 < selfRootDiffCoeff (n : ℝ) := by
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact one_lt_selfRootDiffCoeff_two
  · exact one_lt_selfRootDiffCoeff_three
  · exact one_lt_selfRootDiffCoeff_four
  · exact one_lt_selfRootDiffCoeff_five
  · exact one_lt_selfRootDiffCoeff_six

/-- Exact characterization of $\textsl{a}_s(n) < 1$ on positive integers $n \ge 1$:
$\textsl{a}_s(n) < 1 \iff 7 \le n$. -/
theorem selfRootDiffCoeff_natCast_lt_one_iff {n : ℕ} (hn : 1 ≤ n) :
    selfRootDiffCoeff (n : ℝ) < 1 ↔ 7 ≤ n := by
  constructor
  · intro hlt
    by_contra hnot
    have hn6 : n ≤ 6 := by omega
    rcases eq_or_lt_of_le hn with rfl | h2
    · rw [Nat.cast_one, selfRootDiffCoeff_one] at hlt
      exact lt_irrefl 1 hlt
    · exact absurd hlt (not_lt.mpr (one_lt_selfRootDiffCoeff_of_two_le_le_six h2 hn6).le)
  · exact selfRootDiffCoeff_lt_one_of_seven_le

private theorem selfRootDiff_lt_of_rpow_bounds {n : ℕ} {u l : ℝ} (hn : 1 ≤ n)
    (hu0 : 0 ≤ u) (hu : (n : ℝ) + 1 < u ^ (n + 1)) (hl : l ^ n < (n : ℝ))
    (h : ((n : ℝ) + 1) * u - (n : ℝ) * l < 1 + 1 / (n : ℝ)) :
    selfRootDiff n < 1 + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu' : ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1)) < u := by
    have h1 := rpow_inv_nat_lt (k := n + 1) hu0 hn1_pos (by omega) hu
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have hl' : l < (n : ℝ) ^ (1 / (n : ℝ)) := lt_rpow_inv_nat (k := n) hn_pos (by omega) hl
  rw [selfRootDiff_eq]
  nlinarith

/-- Unconditional discrete upper bound $s_n < 1 + 1 / n$ for all integers $n \ge 1$. -/
theorem selfRootDiff_lt_one_add_inv {n : ℕ} (hn : 1 ≤ n) :
    selfRootDiff n < 1 + 1 / (n : ℝ) := by
  by_cases hn7 : 7 ≤ n
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hbd := (selfRootDiff_bounds hn).2
    have hlt := selfRootDiffCoeff_lt_one_of_seven_le hn7
    exact hbd.trans (by linarith [div_lt_div_of_pos_right hlt hn_pos])
  · rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
      exact selfRootDiff_one_lt_two
    · exact selfRootDiff_lt_of_rpow_bounds (u := 577 / 400) (l := 707 / 500)
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact selfRootDiff_lt_of_rpow_bounds (u := 14143 / 10000) (l := 14422 / 10000)
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact selfRootDiff_lt_of_rpow_bounds (u := 69 / 50) (l := 14142 / 10000)
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact selfRootDiff_lt_of_rpow_bounds (u := 1349 / 1000) (l := 1379 / 1000)
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact selfRootDiff_lt_of_rpow_bounds (u := 1321 / 1000) (l := 1348 / 1000)
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Robbins estimates for `factorialRootDiff` -/

/-- Robbins-based difference upper bound
$S_n < \frac{1}{2} (R(n + 1) T(2(n + 1)) - L(n) T(2n))$ for $n \ge 1$. -/
theorem factorialRootDiff_lt_half_robbins_sub {n : ℕ} (hn : 1 ≤ n) :
    factorialRootDiff n <
      (1 / 2) * (robbinsUpperFactor ((n : ℝ) + 1) * scaledSelfRoot (2 * ((n : ℝ) + 1)) -
        robbinsLowerFactor (n : ℝ) * scaledSelfRoot (2 * (n : ℝ))) := by
  have hlo := half_robbinsLowerFactor_mul_lt_exp_mul_factorial_rpow hn
  have hhi := exp_mul_factorial_rpow_lt_half_robbinsUpperFactor_mul (by omega : 1 ≤ n + 1)
  rw [factorialRootDiff_def, scaledFactorialRoot_def, scaledFactorialRoot_def,
    factorialRoot_def, factorialRoot_def]
  push_cast at hhi ⊢
  linarith

/-- Double-step self-root difference bounds
$2 < s_{2n + 1} + s_{2n} < 2 \left(1 + \frac{1}{2n}\right)$ for $n \ge 1$. -/
theorem two_lt_selfRootDiff_add_and_lt {n : ℕ} (hn : 1 ≤ n) :
    2 < selfRootDiff (2 * n + 1) + selfRootDiff (2 * n) ∧
      selfRootDiff (2 * n + 1) + selfRootDiff (2 * n) < 2 * (1 + 1 / (2 * (n : ℝ))) := by
  have h1 := one_lt_selfRootDiff (by omega : 1 ≤ 2 * n + 1)
  have h2 := one_lt_selfRootDiff (by omega : 1 ≤ 2 * n)
  have hanti := strictAntiOn_selfRootDiff (by omega : 1 ≤ 2 * n)
    (by omega : 1 ≤ 2 * n + 1) (by omega : 2 * n < 2 * n + 1)
  have hub := selfRootDiff_lt_one_add_inv (by omega : 1 ≤ 2 * n)
  push_cast at hub
  exact ⟨by linarith, by linarith⟩

/-- Telescoped double-step bounds
$2 < T(2(n + 1)) - T(2n) < 2 \left(1 + \frac{1}{2n}\right)$ for $n \ge 1$. -/
theorem two_lt_scaledSelfRoot_two_succ_sub_and_lt {n : ℕ} (hn : 1 ≤ n) :
    2 < scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ)) ∧
      scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ)) <
        2 * (1 + 1 / (2 * (n : ℝ))) := by
  have htel : selfRootDiff (2 * n + 1) + selfRootDiff (2 * n) =
      scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ)) := by
    rw [selfRootDiff_def, selfRootDiff_def]
    push_cast
    ring_nf
  rw [← htel]
  exact two_lt_selfRootDiff_add_and_lt hn

/-- Robbins upper-factor estimate
$S_n < \frac{1}{2} R(n + 1) (T(2(n + 1)) - T(2n)) < R(n + 1) \left(1 + \frac{1}{2n}\right)$
for $n \ge 1$. -/
theorem factorialRootDiff_lt_robbinsUpperFactor_mul {n : ℕ} (hn : 1 ≤ n) :
    factorialRootDiff n <
        (1 / 2) * robbinsUpperFactor ((n : ℝ) + 1) *
          (scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ))) ∧
      (1 / 2) * robbinsUpperFactor ((n : ℝ) + 1) *
          (scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ))) <
        robbinsUpperFactor ((n : ℝ) + 1) * (1 + 1 / (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hRL : robbinsUpperFactor ((n : ℝ) + 1) < robbinsLowerFactor (n : ℝ) :=
    robbinsUpperFactor_lt_robbinsLowerFactor hn_pos (by linarith)
  have hT_pos : 0 < scaledSelfRoot (2 * (n : ℝ)) := scaledSelfRoot_pos (by positivity)
  have hprod : robbinsUpperFactor ((n : ℝ) + 1) * scaledSelfRoot (2 * (n : ℝ)) <
      robbinsLowerFactor (n : ℝ) * scaledSelfRoot (2 * (n : ℝ)) :=
    mul_lt_mul_of_pos_right hRL hT_pos
  have h1 : factorialRootDiff n <
      (1 / 2) * robbinsUpperFactor ((n : ℝ) + 1) *
        (scaledSelfRoot (2 * ((n : ℝ) + 1)) - scaledSelfRoot (2 * (n : ℝ))) := by
    linarith [factorialRootDiff_lt_half_robbins_sub hn]
  have hR_pos : 0 < robbinsUpperFactor ((n : ℝ) + 1) := robbinsUpperFactor_pos _
  have h2_raw := mul_lt_mul_of_pos_left (two_lt_scaledSelfRoot_two_succ_sub_and_lt hn).2
    (by positivity : 0 < (1 / 2 : ℝ) * robbinsUpperFactor ((n : ℝ) + 1))
  have halg : (1 / 2 : ℝ) * robbinsUpperFactor ((n : ℝ) + 1) * (2 * (1 + 1 / (2 * (n : ℝ)))) =
      robbinsUpperFactor ((n : ℝ) + 1) * (1 + 1 / (2 * (n : ℝ))) := by ring
  rw [halg] at h2_raw
  exact ⟨h1, by linarith⟩

/-- Intermediate asymptotic-coefficient estimate
$S_n < 1 + \frac{0.5 + a_R(n + 1)}{n}$ for all $n \ge 1$. -/
theorem factorialRootDiff_lt_one_add_half_add_asympCoeff {n : ℕ} (hn : 1 ≤ n) :
    factorialRootDiff n < 1 + (0.5 + asympCoeff robbinsUpperFactor ((n : ℝ) + 1)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha_pos : 0 < asympCoeff robbinsUpperFactor ((n : ℝ) + 1) :=
    asympCoeff_robbinsUpperFactor_pos hn1_pos
  have hlt := (factorialRootDiff_lt_robbinsUpperFactor_mul hn).1.trans
    (factorialRootDiff_lt_robbinsUpperFactor_mul hn).2
  rw [eq_one_add_asympCoeff_div (F := robbinsUpperFactor) hn1_pos.ne'] at hlt
  set a := asympCoeff robbinsUpperFactor ((n : ℝ) + 1)
  have hgap : (1 + (0.5 + a) / (n : ℝ)) -
      (1 + a / ((n : ℝ) + 1)) * (1 + 1 / (2 * (n : ℝ))) =
      a / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have hgap_pos : 0 < a / (2 * (n : ℝ) * ((n : ℝ) + 1)) := by positivity
  linarith

/-- Global upper estimate $S_n < 1 + 1.1 / n$ for all $n \ge 1$. -/
theorem factorialRootDiff_lt_one_add_div {n : ℕ} (hn : 1 ≤ n) :
    factorialRootDiff n < 1 + 1.1 / (n : ℝ) := by
  by_cases hn9 : 9 ≤ n
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog_lt : Real.log Real.pi / 2 < 10 := by linarith [log_pi_div_two_bounds.2]
    have hten_lt : asympCoeff robbinsUpperFactor 10 < 0.5979 := by
      rw [asympCoeff_def]
      linarith [robbinsUpperFactor_ten_bounds.2]
    have ha_le : asympCoeff robbinsUpperFactor ((n : ℝ) + 1) ≤
        asympCoeff robbinsUpperFactor 10 := by
      have hn1_ge : (10 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 10 ≤ n + 1)
      rcases eq_or_lt_of_le hn1_ge with heq | hlt
      · rw [← heq]
      · exact (strictAntiOn_asympCoeff_robbinsUpperFactor hlog_lt (hlog_lt.trans hlt) hlt).le
    have hnum_lt : 0.5 + asympCoeff robbinsUpperFactor ((n : ℝ) + 1) < 1.1 := by linarith
    exact (factorialRootDiff_lt_one_add_half_add_asympCoeff hn).trans
      (by linarith [div_lt_div_of_pos_right hnum_lt hn_pos])
  · by_cases hn8 : n = 8
    · subst hn8
      have h8 := (factorialRootDiff_lt_robbinsUpperFactor_mul (n := 8) (by decide)).1.trans
        (factorialRootDiff_lt_robbinsUpperFactor_mul (n := 8) (by decide)).2
      have hR9_exp : robbinsUpperFactor ((8 : ℕ) + 1) =
          Real.exp (Real.log Real.pi / 18 + 1 / 972) := by
        rw [robbinsUpperFactor_def, Real.rpow_def_of_pos Real.pi_pos, ← Real.exp_add]
        norm_num
        ring_nf
      have hexp_arg : Real.log Real.pi / 18 + 1 / 972 < 13 / 200 := by
        linarith [log_pi_div_two_bounds.2]
      have hrec : (187 / 200 : ℝ) < Real.exp (-(13 / 200 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : -(13 / 200 : ℝ) ≠ 0)]
      have hexp_ub : Real.exp (13 / 200 : ℝ) < 200 / 187 := by
        rw [Real.exp_neg] at hrec
        have hinv := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos _))
          (by norm_num : (0 : ℝ) < 187 / 200)).mpr hrec
        simpa using hinv
      have hR9_lt : robbinsUpperFactor ((8 : ℕ) + 1) < 200 / 187 := by
        rw [hR9_exp]
        exact (Real.exp_lt_exp.mpr hexp_arg).trans hexp_ub
      have hprod_lt : robbinsUpperFactor ((8 : ℕ) + 1) * (1 + 1 / (2 * ((8 : ℕ) : ℝ))) <
          (200 / 187) * (17 / 16) := by
        norm_num
        linarith
      norm_num at hprod_lt ⊢
      linarith
    · have hn7 : n ≤ 7 := by omega
      have hle : factorialRootDiff n ≤ factorialRootDiff 1 := by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact le_rfl
        · exact (strictAntiOn_factorialRootDiff (mem_Ici.mpr le_rfl) (mem_Ici.mpr hn) hgt).le
      have h1 : factorialRootDiff 1 < 1.15 := factorialRootDiff_one_lt
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn_le : (n : ℝ) ≤ 7 := by exact_mod_cast hn7
      have hdiv : (1.1 : ℝ) / 7 ≤ 1.1 / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn_pos hn_le
      linarith

end Papers.arxiv_2106_02002
