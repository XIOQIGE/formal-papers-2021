module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.AdvectionForward
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Small-Time Split-Step Approximations for Forward Semidiscretized Advection

Formalization of `main.tex` §8 (and the §9 algorithmic summary) of
Cisneros–Deconinck (`arXiv:2112.01631v1`) in `Papers.arxiv_2112_01631` under standard Lean
axioms:
1. Shifted-time forward-discretized advection IBVP `IsAdvec1SplitStepSol` on
   `[0, N] × [t₀, t₀ + τ]`, time-shift equivalence with `IsAdvec1ForwardSol`, shifted right
   transform `splitStepRightTransform`, SD-UTM integral formula `soln_advec_forward_splitstep`,
   global solution `advec1SplitStepSol`, ODE uniqueness, and exact series identity on `[0, N]`.
2. Exact spectral moment integrals `advec1MomentI` over `[-π / h, π / h]`, closed-form factorial
   evaluation `advec1MomentI_eq`, and support characterization `m + n ≥ N`.
3. Small-time boundary Taylor coefficients `advec1SmallTimeK1`, `advec1SmallTimeK2`,
   `advec1SmallTimeK3`, general integral coefficient `advec1SmallTimeKIntegral`, repaired
   closed-form algebraic sum `advec1SmallTimeK`, 1D damped-convolution Taylor expansion
   `iteratedDeriv_splitStepConv_zero`, general `O(τ^{M+1})` asymptotic approximation
   `soln_splitstep_approx_isBigO`, and third-order `O(τ^4)` specialization `soln_splitstep1_isBigO`.
4. Genuine-parameter counterexamples `erratum_smallTime_line1866_missing_sign` and
   `erratum_smallTime_line1870_even_ell_sign` for the two sign discrepancies in the printed moment
   and series formulas for `K_ℓ(n)`.

## Main declarations

* `IsAdvec1SplitStepSol`, `isAdvec1SplitStepSol_iff_shift`, `splitStepRightTransform`,
  `exp_neg_mul_splitStepRightTransform_zero`, `soln_advec_forward_splitstep`, `advec1SplitStepSol`,
  `isAdvec1SplitStepSol_advec1SplitStepSol`, `eq_of_isAdvec1SplitStepSol`,
  `eq_advec1ForwardSeries_of_isAdvec1SplitStepSol`: shifted-time forward advection IBVP, SD-UTM
  integral representation, existence, uniqueness, and exact series representation.
* `advec1MomentI`, `advec1MomentI_eq`, `advec1MomentI_ne_zero_iff`: spectral moment integral
  `I_m(n)` and its exact closed-form factorial evaluation on `n ≤ N`.
* `advec1SmallTimeK1`, `advec1SmallTimeK2`, `advec1SmallTimeK3`, `advec1SmallTimeKIntegral`,
  `advec1SmallTimeK`, `advec1SmallTimeKIntegral_eq_advec1SmallTimeK`: small-time boundary Taylor
  coefficients and equivalence between the spectral integral and repaired algebraic formulas.
* `splitStepConv`, `hasDerivAt_splitStepConv`, `iteratedDeriv_splitStepConv_zero`,
  `soln_splitstep_approx_isBigO`, `soln_splitstep1_isBigO`, `soln_splitstep_ode_isBigO`: scalar
  ODE Taylor jet of the boundary convolution and `O(τ^{M+1})` / `O(τ^4)` small-time expansions.
* `advec1SmallTimeKPrintedMomentSum`, `advec1SmallTimeKPrintedSeries`,
  `advec1SmallTimeKPrintedSeries_eq_pow_mul`, `erratum_smallTime_line1866_missing_sign`,
  `erratum_smallTime_line1870_even_ell_sign`: source discrepancy counterexamples and parity
  relation.

## Source correspondence

* `main.tex` (§8, lines 1832–1875):
  - `\eqref{advec1_prob_splitstep}` (lines 1838–1844): `IsAdvec1SplitStepSol`,
    `isAdvec1SplitStepSol_iff_Icc`, `isAdvec1SplitStepSol_iff_shift`, `advec1SplitStepSol`,
    `isAdvec1SplitStepSol_advec1SplitStepSol`, `eq_of_isAdvec1SplitStepSol`.
  - `\eqref{soln_advec_forward_splitstep}` and `g_j(W, τ)` (lines 1846–1852):
    `splitStepRightTransform`, `exp_neg_mul_splitStepRightTransform_zero`,
    `soln_advec_forward_splitstep`, `eq_advec1ForwardSeries_of_isAdvec1SplitStepSol`.
  - `\eqref{soln_splitstep1}` and displayed `K_1(n), K_2(n), K_3(n)` (lines 1853–1862):
    `advec1SmallTimeK1`, `advec1SmallTimeK1_eq_kronecker`, `advec1SmallTimeK2`,
    `advec1SmallTimeK3`, `advec1SmallTimeKIntegral`, `advec1SmallTimeKIntegral_one_eq_K1`,
    `advec1SmallTimeKIntegral_two_eq_K2`, `advec1SmallTimeKIntegral_three_eq_K3`,
    `soln_splitstep_approx_isBigO`, `soln_splitstep1_isBigO`, `soln_splitstep_ode_isBigO`.
  - `I_m(n)` definition, unit-circle residue evaluation, and `m + n ≥ N` support condition
    (lines 1864, 1867–1869): `advec1MomentI`, `advec1MomentI_eq`, `advec1MomentI_ne_zero_iff`.
  - Repaired `K_ℓ(n)` moment sum and integral-free series (lines 1865–1866, 1870):
    `advec1SmallTimeKIntegral_eq_sum_momentI`, `advec1SmallTimeK`,
    `advec1SmallTimeKIntegral_eq_advec1SmallTimeK`.
  - Remark `\ref{ss_remark}` (lines 1873–1875, 1900; lines 1876–1899 are `%`-commented):
    `soln_splitstep_approx_isBigO` expands the spectral integrand prior to `k`-integration.
* `main.tex` (§9, lines 1906–1925):
  - Concluding 10-step algorithmic summary of the SD-UTM workflow instantiated across
    `SemidiscreteUTM`, `AdvectionForward`, and §§4–8 (no additional definitions or theorems).

## Formalization notes

* `main.tex` §8 (line 1866, `arXiv:2112.01631v1`): the displayed formula
  `K_ℓ(n) = (c / (2π ℓ!)) ∑_{j=0}^{ℓ-1} I_{ℓ-1-j}(n) v^{(0)(j)}(t₀)` omits the alternating factor
  `(-1)^{ℓ-1-j}` coming from `(-W)^{ℓ-1-j} = (-1)^{ℓ-1-j} W^{ℓ-1-j}` in the Taylor expansion of
  `e^{-W(τ-s)}` (consistent with the explicit `-W v^{(0)}(t₀)` term in `K_2(n)` on line 1860). At
  `c = 1, h = 1, N = 1, n = 1, t₀ = 0, ℓ = 2` with constant unit boundary data `v₀(t) = 1`, line
  1860 gives `K_2(1) = -1/2`, whereas line 1866 gives `+1/2` and destroys `O(τ^3)` accuracy
  (`erratum_smallTime_line1866_missing_sign`).
* `main.tex` §8 (line 1870, `arXiv:2112.01631v1`): substituting `I_{ℓ-1-j}(n)` into `K_ℓ(n)`
  prints `(-1)^j` instead of `(-1)^{ℓ-1-j}` (and leaves the upper index `j ≤ ℓ - 1 - (N - n)`
  implicit via factorial conventions). Since `(-1)^j = (-1)^{ℓ-1} (-1)^{ℓ-1-j}`, line 1870 agrees
  with `K_ℓ(n)` for odd `ℓ` (`ℓ = 1, 3`) but equals `-K_ℓ(n)` for every positive even `ℓ`
  (`advec1SmallTimeKPrintedSeries_eq_pow_mul`, `erratum_smallTime_line1870_even_ell_sign`).
-/

public section
namespace Papers.arxiv_2112_01631
noncomputable section
open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Interval Nat Real

/-! ### 1. Shifted-Time Forward Advection IBVP and SD-UTM Integral Representation -/
/-- Solution predicate for forward-semidiscretized advection `q_t = c q_x` on `[0, N]` and shifted
time interval `uIcc t₀ (t₀ + τ)` with initial data `phi` at `t₀` and right boundary `v₀`. -/
def IsAdvec1SplitStepSol (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (τ : ℝ)
    (q : ℤ → ℝ → ℂ) : Prop :=
  (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ uIcc t₀ (t₀ + τ),
    HasDerivAt (q n) ((c : ℂ) * (q (n + 1) t - q n t) / (h : ℂ)) t) ∧
  (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n t₀ = phi n) ∧
  (∀ t ∈ uIcc t₀ (t₀ + τ), q ((N : ℤ) + 1) t = v₀ t)
/-- Definitional formula for `IsAdvec1SplitStepSol`. -/
theorem isAdvec1SplitStepSol_def (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (τ : ℝ) :
    IsAdvec1SplitStepSol c h N t₀ phi v₀ τ = fun q ↦
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ uIcc t₀ (t₀ + τ),
        HasDerivAt (q n) ((c : ℂ) * (q (n + 1) t - q n t) / (h : ℂ)) t) ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n t₀ = phi n) ∧
      (∀ t ∈ uIcc t₀ (t₀ + τ), q ((N : ℤ) + 1) t = v₀ t) := by rfl
/-- Definitional equivalence for `IsAdvec1SplitStepSol`. -/
@[simp, grind =] theorem isAdvec1SplitStepSol_iff (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ)
    (v₀ : ℝ → ℂ) (τ : ℝ) (q : ℤ → ℝ → ℂ) :
    IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q ↔
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ uIcc t₀ (t₀ + τ),
        HasDerivAt (q n) ((c : ℂ) * (q (n + 1) t - q n t) / (h : ℂ)) t) ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n t₀ = phi n) ∧
      (∀ t ∈ uIcc t₀ (t₀ + τ), q ((N : ℤ) + 1) t = v₀ t) := by rfl
/-- Oriented-interval characterization of `IsAdvec1SplitStepSol` on `Icc t₀ (t₀ + τ)` for
`0 ≤ τ`. -/
theorem isAdvec1SplitStepSol_iff_Icc {c h : ℝ} {N : ℕ} {t₀ : ℝ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {τ : ℝ}
    (hτ : 0 ≤ τ) (q : ℤ → ℝ → ℂ) :
    IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q ↔
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc t₀ (t₀ + τ),
        HasDerivAt (q n) ((c : ℂ) * (q (n + 1) t - q n t) / (h : ℂ)) t) ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), q n t₀ = phi n) ∧
      (∀ t ∈ Icc t₀ (t₀ + τ), q ((N : ℤ) + 1) t = v₀ t) := by
  rw [isAdvec1SplitStepSol_iff, uIcc_of_le (by linarith : t₀ ≤ t₀ + τ)]
/-- Any node `q n` (`n ∈ [0, N]`) of an `IsAdvec1SplitStepSol` is continuous on
`uIcc t₀ (t₀ + τ)`. -/
theorem IsAdvec1SplitStepSol.continuousOn_node {c h : ℝ} {N : ℕ} {t₀ : ℝ} {phi : ℤ → ℂ}
    {v₀ : ℝ → ℂ} {τ : ℝ} {q : ℤ → ℝ → ℂ} (hq : IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q) {n : ℤ}
    (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) : ContinuousOn (q n) (uIcc t₀ (t₀ + τ)) :=
  fun t ht ↦ (hq.1 n hn t ht).continuousAt.continuousWithinAt
private lemma mem_uIcc_add_iff (t₀ τ s : ℝ) :
    s + t₀ ∈ uIcc t₀ (t₀ + τ) ↔ s ∈ uIcc (0 : ℝ) τ := by
  simp only [mem_uIcc]; constructor <;> intro h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    [left; right; left; right] <;> exact ⟨by linarith, by linarith⟩
/-- Time-translation equivalence between `IsAdvec1SplitStepSol` and `IsAdvec1ForwardSol`. -/
theorem isAdvec1SplitStepSol_iff_shift (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ)
    (τ : ℝ) (q : ℤ → ℝ → ℂ) :
    IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q ↔
      IsAdvec1ForwardSol c h N phi (fun s ↦ v₀ (s + t₀)) τ (fun n s ↦ q n (s + t₀)) := by
  rw [isAdvec1SplitStepSol_iff, isAdvec1ForwardSol_def]
  refine and_congr ?_ (and_congr (by simp only [zero_add]) ?_)
  · refine ⟨fun hode n hn s hs ↦ ?_, fun hode n hn t ht ↦ ?_⟩
    · have hd := (hode n hn (s + t₀) ((mem_uIcc_add_iff t₀ τ s).mpr hs)).scomp s
        (by simpa only [id_eq] using (hasDerivAt_id s).add_const t₀)
      simp only [Function.comp_def, one_smul] at hd; exact hd
    · have hs : t - t₀ ∈ uIcc (0 : ℝ) τ := by rwa [← mem_uIcc_add_iff t₀ τ (t - t₀), sub_add_cancel]
      have hd := (hode n hn (t - t₀) hs).scomp t
        (by simpa only [id_eq] using (hasDerivAt_id t).sub_const t₀)
      simp only [Function.comp_def, sub_add_cancel, one_smul] at hd; exact hd
  · refine ⟨fun hbc s hs ↦ hbc (s + t₀) ((mem_uIcc_add_iff t₀ τ s).mpr hs), fun hbc t ht ↦ ?_⟩
    have hs : t - t₀ ∈ uIcc (0 : ℝ) τ := by rwa [← mem_uIcc_add_iff t₀ τ (t - t₀), sub_add_cancel]
    simpa only [sub_add_cancel] using hbc (t - t₀) hs
/-- Shifted right-boundary nodal time transform
`g_j(W, τ) = ∫ s in 0..τ, exp (W * (s + t₀)) * q_{N + 1 + j}(s + t₀)`. -/
def splitStepRightTransform (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ) (W : ℂ) (τ : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..τ, exp (W * ((s + t₀ : ℝ) : ℂ)) * q ((N : ℤ) + 1 + j) (s + t₀)
/-- Definitional formula for `splitStepRightTransform`. -/
theorem splitStepRightTransform_def (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ) :
    splitStepRightTransform N j q t₀ = fun W τ ↦
      ∫ s in (0 : ℝ)..τ, exp (W * ((s + t₀ : ℝ) : ℂ)) * q ((N : ℤ) + 1 + j) (s + t₀) := by rfl
/-- Evaluation of `splitStepRightTransform`. -/
@[simp, grind =] theorem splitStepRightTransform_apply (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ)
    (W : ℂ) (τ : ℝ) : splitStepRightTransform N j q t₀ W τ =
      ∫ s in (0 : ℝ)..τ, exp (W * ((s + t₀ : ℝ) : ℂ)) * q ((N : ℤ) + 1 + j) (s + t₀) := by rfl
/-- Identification of `splitStepRightTransform` with `timeTransform` over `[t₀, t₀ + τ]`. -/
theorem splitStepRightTransform_eq_timeTransform (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ) (W : ℂ)
    (τ : ℝ) : splitStepRightTransform N j q t₀ W τ =
      timeTransform (q ((N : ℤ) + 1 + j)) W t₀ (t₀ + τ) := by
  rw [splitStepRightTransform_apply, timeTransform_apply]
  simpa only [zero_add, add_comm τ t₀] using intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ exp (W * (t : ℂ)) * q ((N : ℤ) + 1 + j) t) t₀ (a := 0) (b := τ)
/-- Exponential factorization of `splitStepRightTransform` into `exp (W * t₀)` times
`timeTransform`. -/
theorem splitStepRightTransform_eq_exp_mul_timeTransform (N : ℕ) (j : ℤ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ)
    (W : ℂ) (τ : ℝ) : splitStepRightTransform N j q t₀ W τ =
      exp (W * (t₀ : ℂ)) * timeTransform (fun s ↦ q ((N : ℤ) + 1 + j) (s + t₀)) W 0 τ := by
  rw [splitStepRightTransform_apply, timeTransform_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring
/-- Cancellation of `exp (W * t₀)` between `exp (-W * (t₀ + τ))` and `splitStepRightTransform`. -/
theorem exp_neg_mul_splitStepRightTransform_zero (N : ℕ) (q : ℤ → ℝ → ℂ) (t₀ : ℝ) (W : ℂ) (τ : ℝ) :
    exp (-W * ((t₀ + τ : ℝ) : ℂ)) * splitStepRightTransform N 0 q t₀ W τ =
      timeTransform (fun s ↦ q ((N : ℤ) + 1) (s + t₀)) W 0 τ * exp (-W * (τ : ℂ)) := by
  rw [splitStepRightTransform_eq_exp_mul_timeTransform, add_zero, ← mul_assoc, ← exp_add,
    show -W * ((t₀ + τ : ℝ) : ℂ) + W * (t₀ : ℂ) = -W * (τ : ℂ) by push_cast; ring, mul_comm]
/-- SD-UTM integral representation for the shifted-time forward-advection split-step IBVP on
`[0, L]` with `h = meshStep L N` and `T = t₀ + τ`. -/
theorem soln_advec_forward_splitstep {c L : ℝ} (hc : 0 ≤ c) (hL : 0 < L) {N : ℕ} {t₀ : ℝ}
    {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) {q : ℤ → ℝ → ℂ}
    (hq : IsAdvec1SplitStepSol c (meshStep L N) N t₀ phi v₀ τ q)
    (hv₀ : IntervalIntegrable v₀ volume t₀ (t₀ + τ)) {n : ℤ}
    (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    let h : ℝ := meshStep L N
    q n (t₀ + τ) =
      (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
        exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (τ : ℂ)) *
          sdFourier h 0 (N : ℤ) (fun m ↦ q m t₀) (k : ℂ)) +
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
        exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) *
          exp (-advec1Dispersion c h (k : ℂ) * ((t₀ + τ : ℝ) : ℂ)) *
          splitStepRightTransform N 0 q t₀ (advec1Dispersion c h (k : ℂ)) τ) := by
  intro h; have hshift := (isAdvec1SplitStepSol_iff_shift c h N t₀ phi v₀ τ q).mp hq
  have hv_shift : IntervalIntegrable (fun s ↦ v₀ (s + t₀)) volume 0 τ := by
    simpa only [sub_self, add_sub_cancel_left] using hv₀.comp_add_right t₀
  have hsol : q n (t₀ + τ) = advec1ForwardSDUTM c L N phi (fun s ↦ v₀ (s + t₀)) n τ :=
    add_comm t₀ τ ▸ eq_advec1ForwardSDUTM hc hL hτ hshift hv_shift hn
  refine hsol.trans ?_; rw [advec1ForwardSDUTM_apply]
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      exp (I * (k : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-advec1Dispersion c h (k : ℂ) * (τ : ℂ)) *
        sdFourier h 0 (N : ℤ) phi (k : ℂ)) +
    ((c : ℂ) / (2 * (Real.pi : ℂ))) * (∫ k : ℝ in (-(Real.pi / h))..(Real.pi / h),
      exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))) *
        exp (-advec1Dispersion c h (k : ℂ) * (τ : ℂ)) *
        timeTransform (fun s ↦ v₀ (s + t₀)) (advec1Dispersion c h (k : ℂ)) 0 τ) = _
  congr 1
  · congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [sdFourier_congr (fun m hm ↦ (hq.2.1 m hm).symm) (k : ℂ)]
  · congr 1; refine intervalIntegral.integral_congr fun k _ ↦ ?_
    have hbc_eq : timeTransform (fun s ↦ q ((N : ℤ) + 1) (s + t₀))
        (advec1Dispersion c h (k : ℂ)) 0 τ =
        timeTransform (fun s ↦ v₀ (s + t₀)) (advec1Dispersion c h (k : ℂ)) 0 τ := by
      rw [timeTransform_apply, timeTransform_apply]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hq_bc : q ((N : ℤ) + 1) (s + t₀) = v₀ (s + t₀) := hshift.2.2 s hs; rw [hq_bc]
    rw [← hbc_eq, mul_assoc (exp (I * (k : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ))))
      (exp (-advec1Dispersion c h (k : ℂ) * ((t₀ + τ : ℝ) : ℂ))),
      exp_neg_mul_splitStepRightTransform_zero]; ring
/-- Global piecewise solution of the shifted-time split-step IBVP via `advec1ForwardSol`. -/
def advec1SplitStepSol (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  advec1ForwardSol c h N phi (fun s ↦ v₀ (s + t₀)) n (t - t₀)
/-- Definitional formula for `advec1SplitStepSol`. -/
theorem advec1SplitStepSol_def (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ) (v₀ : ℝ → ℂ) :
    advec1SplitStepSol c h N t₀ phi v₀ =
      fun n t ↦ advec1ForwardSol c h N phi (fun s ↦ v₀ (s + t₀)) n (t - t₀) := by rfl
/-- Evaluation of `advec1SplitStepSol`. -/
@[simp, grind =] theorem advec1SplitStepSol_apply (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ)
    (v₀ : ℝ → ℂ) (n : ℤ) (t : ℝ) : advec1SplitStepSol c h N t₀ phi v₀ n t =
      advec1ForwardSol c h N phi (fun s ↦ v₀ (s + t₀)) n (t - t₀) := by rfl
/-- `advec1SplitStepSol` satisfies `IsAdvec1SplitStepSol` for every `τ : ℝ` if `Continuous v₀`. -/
theorem isAdvec1SplitStepSol_advec1SplitStepSol (c h : ℝ) (N : ℕ) (t₀ : ℝ) (phi : ℤ → ℂ)
    {v₀ : ℝ → ℂ} (hv₀ : Continuous v₀) (τ : ℝ) :
    IsAdvec1SplitStepSol c h N t₀ phi v₀ τ (advec1SplitStepSol c h N t₀ phi v₀) := by
  rw [isAdvec1SplitStepSol_iff_shift]
  have hfun : (fun n s ↦ advec1SplitStepSol c h N t₀ phi v₀ n (s + t₀)) =
      advec1ForwardSol c h N phi (fun s ↦ v₀ (s + t₀)) := by ext n s; simp
  rw [hfun]
  exact isAdvec1ForwardSol_advec1ForwardSol c h N phi
    (hv₀.comp (continuous_id.add continuous_const)) τ
/-- Uniqueness of solutions to `IsAdvec1SplitStepSol` on `[0, N] × [t₀, t₀ + τ]` for `0 ≤ τ`. -/
theorem eq_of_isAdvec1SplitStepSol {c h : ℝ} {N : ℕ} {t₀ : ℝ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} {τ : ℝ}
    (hτ : 0 ≤ τ) {q₁ q₂ : ℤ → ℝ → ℂ} (hq₁ : IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q₁)
    (hq₂ : IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q₂) :
    ∀ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∀ t ∈ Icc t₀ (t₀ + τ), q₁ n t = q₂ n t := by
  have hs₁ := (isAdvec1SplitStepSol_iff_shift c h N t₀ phi v₀ τ q₁).mp hq₁
  have hs₂ := (isAdvec1SplitStepSol_iff_shift c h N t₀ phi v₀ τ q₂).mp hq₂
  intro n hn t ht
  simpa only [sub_add_cancel] using eq_of_isAdvec1ForwardSol hτ hs₁ hs₂ n hn (t - t₀)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
/-- Every `IsAdvec1SplitStepSol` coincides with shifted `advec1ForwardSeries` on `[0, N]`. -/
theorem eq_advec1ForwardSeries_of_isAdvec1SplitStepSol {c h : ℝ} {N : ℕ} {t₀ : ℝ} {phi : ℤ → ℂ}
    {v₀ : ℝ → ℂ} (hv₀ : Continuous v₀) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℤ → ℝ → ℂ}
    (hq : IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ))
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + τ)) :
    q n t = advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n (t - t₀) := by
  have heq := eq_of_isAdvec1SplitStepSol hτ hq
    (isAdvec1SplitStepSol_advec1SplitStepSol c h N t₀ phi hv₀ τ) n hn t ht
  simpa only [advec1SplitStepSol_apply, advec1ForwardSol_apply, (Finset.mem_Icc.mp hn).2,
    ↓reduceIte] using heq
/-- Endpoint identity `q n (t₀ + τ) = advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n τ`. -/
theorem eq_advec1ForwardSeries_at_add {c h : ℝ} {N : ℕ} {t₀ : ℝ} {phi : ℤ → ℂ} {v₀ : ℝ → ℂ}
    (hv₀ : Continuous v₀) {τ : ℝ} (hτ : 0 ≤ τ) {q : ℤ → ℝ → ℂ}
    (hq : IsAdvec1SplitStepSol c h N t₀ phi v₀ τ q) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    q n (t₀ + τ) = advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n τ := by
  simpa only [add_sub_cancel_left] using
    eq_advec1ForwardSeries_of_isAdvec1SplitStepSol hv₀ hτ hq hn (right_mem_Icc.mpr (by linarith))

/-! ### 2. Exact Spectral Moment Integrals `I_m(n)` -/
/-- Spectral moment integral
`I_m(n) = ∫ x in -(π / h)..(π / h), exp (I * x * (n - N) * h) * W^m`. -/
def advec1MomentI (c h : ℝ) (N m : ℕ) (n : ℤ) : ℂ :=
  ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
    exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * advec1Dispersion c h (x : ℂ) ^ m
/-- Definitional formula for `advec1MomentI`. -/
theorem advec1MomentI_def (c h : ℝ) (N m : ℕ) : advec1MomentI c h N m = fun n ↦
    ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
      exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        advec1Dispersion c h (x : ℂ) ^ m := by rfl
/-- Evaluation of `advec1MomentI`. -/
@[simp, grind =] theorem advec1MomentI_apply (c h : ℝ) (N m : ℕ) (n : ℤ) :
    advec1MomentI c h N m n = ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
      exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        advec1Dispersion c h (x : ℂ) ^ m := by rfl
/-- Zeroth spectral moment `I_0(n) = (2π / h) δ_{n, N}` for `0 < h`. -/
theorem advec1MomentI_zero (c : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) (n : ℤ) :
    advec1MomentI c h N 0 n = if n = (N : ℤ) then 2 * (Real.pi : ℂ) / (h : ℂ) else 0 := by
  simpa only [advec1MomentI_apply, pow_zero, mul_one] using integral_exp_sub_mul_eq hh (N : ℤ) n
private lemma advec1MomentI_binomial_sum {c h : ℝ} (hh : 0 < h) (N m : ℕ) (n : ℤ) :
    advec1MomentI c h N m n = ((c : ℂ) / (h : ℂ)) ^ m * ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℂ) * (-1 : ℂ) ^ r *
        if n - (N : ℤ) + (r : ℤ) = 0 then 2 * (Real.pi : ℂ) / (h : ℂ) else 0 := by
  let term (r : ℕ) (x : ℝ) : ℂ := (m.choose r : ℂ) * (-1 : ℂ) ^ r *
    exp (I * (x : ℂ) * ((n - (N : ℤ) + (r : ℤ) : ℤ) : ℂ) * (h : ℂ))
  have hexp (x : ℝ) : exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      advec1Dispersion c h (x : ℂ) ^ m =
      ((c : ℂ) / (h : ℂ)) ^ m * ∑ r ∈ Finset.range (m + 1), term r x := by
    rw [advec1Dispersion_apply, mul_div_right_comm, mul_pow,
      show (1 : ℂ) - exp (I * (x : ℂ) * (h : ℂ)) = (-exp (I * (x : ℂ) * (h : ℂ))) + 1 by ring,
      add_pow, mul_left_comm _ (((c : ℂ) / (h : ℂ)) ^ m), Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [term]; rw [one_pow, mul_one, neg_pow, ← exp_nat_mul,
      show exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        ((-1 : ℂ) ^ r * exp ((r : ℂ) * (I * (x : ℂ) * (h : ℂ))) * (m.choose r : ℂ)) =
        (m.choose r : ℂ) * (-1 : ℂ) ^ r * (exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          exp ((r : ℂ) * (I * (x : ℂ) * (h : ℂ)))) by ring, ← exp_add]
    congr 2; push_cast; ring
  rw [advec1MomentI_apply, intervalIntegral.integral_congr fun x _ ↦ hexp x,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun r _ ↦
      Continuous.intervalIntegrable (by dsimp [term]; fun_prop) _ _)]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [term]; rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_eq hh]
/-- Exact closed-form evaluation of `advec1MomentI c h N m n` for `0 < h` and `n ≤ N`. -/
theorem advec1MomentI_eq {c h : ℝ} (hh : 0 < h) {N : ℕ} (m : ℕ) {n : ℤ} (hn : n ≤ (N : ℤ)) :
    let d : ℕ := ((N : ℤ) - n).toNat
    advec1MomentI c h N m n =
      if d ≤ m then
        (2 * (Real.pi : ℂ) * (-1 : ℂ) ^ d / ((h : ℂ) * (d ! : ℂ))) *
          ((c : ℂ) / (h : ℂ)) ^ m * ((m ! : ℂ) / ((m - d)! : ℂ))
      else 0 := by
  intro d; have hd_cast : (d : ℤ) = (N : ℤ) - n := Int.toNat_of_nonneg (by omega)
  rw [advec1MomentI_binomial_sum hh N m n]
  by_cases hdm : d ≤ m
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdm h']
    have hkill (r : ℕ) (_ : r ∈ Finset.range (m + 1)) (hrd : r ≠ d) :
        (m.choose r : ℂ) * (-1 : ℂ) ^ r *
          (if n - (N : ℤ) + (r : ℤ) = 0 then 2 * (Real.pi : ℂ) / (h : ℂ) else 0) = 0 := by
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (by omega : r = d) hrd, mul_zero]
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega)) hkill,
      ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : n - (N : ℤ) + (d : ℤ) = 0) h']
    have hch : (m.choose d : ℂ) * (d ! : ℂ) * ((m - d)! : ℂ) = (m ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdm
    have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have hdf : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hmdf : ((m - d)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - d))
    have hch' : (m.choose d : ℂ) = (m ! : ℂ) / ((d ! : ℂ) * ((m - d)! : ℂ)) :=
      eq_div_of_mul_eq (mul_ne_zero hdf hmdf) (by rw [← mul_assoc]; exact hch)
    rw [hch']; field_simp [hh', hdf, hmdf]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hdm]
    have hzero : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) * (-1 : ℂ) ^ r *
        (if n - (N : ℤ) + (r : ℤ) = 0 then 2 * (Real.pi : ℂ) / (h : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Finset.mem_range] at hr; rw [ite_eq_right_iff.mpr fun h0 ↦ by omega, mul_zero]
    rw [hzero, mul_zero]
/-- Vanishing of `advec1MomentI c h N m n` for `n > N` (`0 < h`). -/
theorem advec1MomentI_eq_zero_of_gt {c h : ℝ} (hh : 0 < h) {N : ℕ} (m : ℕ) {n : ℤ}
    (hn : (N : ℤ) < n) : advec1MomentI c h N m n = 0 := by
  rw [advec1MomentI_binomial_sum hh N m n]
  have hzero : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) * (-1 : ℂ) ^ r *
      (if n - (N : ℤ) + (r : ℤ) = 0 then 2 * (Real.pi : ℂ) / (h : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right_iff.mpr fun h0 ↦ by omega, mul_zero]
  rw [hzero, mul_zero]
/-- Support characterization: for `c ≠ 0`, `0 < h`, `n ≤ N`, `I_m(n) ≠ 0 ↔ N ≤ m + n`. -/
theorem advec1MomentI_ne_zero_iff {c h : ℝ} (hc : c ≠ 0) (hh : 0 < h) {N m : ℕ} {n : ℤ}
    (hn : n ≤ (N : ℤ)) : advec1MomentI c h N m n ≠ 0 ↔ (N : ℤ) ≤ (m : ℤ) + n := by
  rw [advec1MomentI_eq hh m hn]
  have hcond : ((N : ℤ) - n).toNat ≤ m ↔ (N : ℤ) ≤ (m : ℤ) + n := by omega
  by_cases hdm : ((N : ℤ) - n).toNat ≤ m
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdm h', iff_true_right (hcond.mp hdm)]
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
    have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero m (div_ne_zero hc' hh'))) ?_
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (pow_ne_zero _ (by norm_num)))
        (mul_ne_zero hh' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    · exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hdm]
    exact ⟨fun h0 ↦ absurd rfl h0, fun hle ↦ absurd (hcond.mpr hle) hdm⟩

/-! ### 3. Small-Time Coefficients `K_1, K_2, K_3`, General `K_ℓ(n)`, and `O(τ^{M+1})` Expansion -/
/-- First-order small-time boundary coefficient `K_1(n)`. -/
def advec1SmallTimeK1 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) : ℂ :=
  ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
    exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * v₀ t₀
/-- Definitional formula for `advec1SmallTimeK1`. -/
theorem advec1SmallTimeK1_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) :
    advec1SmallTimeK1 c h N v₀ t₀ = fun n ↦ ((c : ℂ) / (2 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * v₀ t₀ := by rfl
/-- Evaluation of `advec1SmallTimeK1`. -/
@[simp, grind =] theorem advec1SmallTimeK1_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeK1 c h N v₀ t₀ n = ((c : ℂ) / (2 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * v₀ t₀ := by rfl
/-- Kronecker-delta evaluation `K_1(n) = (c * v₀(t₀) / h) * δ_{N, n}` for `0 < h`. -/
theorem advec1SmallTimeK1_eq_kronecker (c : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    (n : ℤ) : advec1SmallTimeK1 c h N v₀ t₀ n =
      ((c : ℂ) * v₀ t₀ / (h : ℂ)) * (if n = (N : ℤ) then 1 else 0) := by
  rw [advec1SmallTimeK1_apply, intervalIntegral.integral_mul_const, integral_exp_sub_mul_eq hh]
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> [field_simp [hh', hpi]; simp]
/-- Second-order small-time boundary coefficient `K_2(n)`. -/
def advec1SmallTimeK2 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) : ℂ :=
  ((c : ℂ) / (4 * (Real.pi : ℂ))) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
    exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      (deriv v₀ t₀ - advec1Dispersion c h (x : ℂ) * v₀ t₀)
/-- Definitional formula for `advec1SmallTimeK2`. -/
theorem advec1SmallTimeK2_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) :
    advec1SmallTimeK2 c h N v₀ t₀ = fun n ↦ ((c : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          (deriv v₀ t₀ - advec1Dispersion c h (x : ℂ) * v₀ t₀) := by rfl
/-- Evaluation of `advec1SmallTimeK2`. -/
@[simp, grind =] theorem advec1SmallTimeK2_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeK2 c h N v₀ t₀ n = ((c : ℂ) / (4 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          (deriv v₀ t₀ - advec1Dispersion c h (x : ℂ) * v₀ t₀) := by rfl
/-- Third-order small-time boundary coefficient `K_3(n)`. -/
def advec1SmallTimeK3 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) : ℂ :=
  ((c : ℂ) / (12 * (Real.pi : ℂ))) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
    exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      (iteratedDeriv 2 v₀ t₀ - advec1Dispersion c h (x : ℂ) * deriv v₀ t₀ +
        advec1Dispersion c h (x : ℂ) ^ 2 * v₀ t₀)
/-- Definitional formula for `advec1SmallTimeK3`. -/
theorem advec1SmallTimeK3_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) :
    advec1SmallTimeK3 c h N v₀ t₀ = fun n ↦ ((c : ℂ) / (12 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          (iteratedDeriv 2 v₀ t₀ - advec1Dispersion c h (x : ℂ) * deriv v₀ t₀ +
            advec1Dispersion c h (x : ℂ) ^ 2 * v₀ t₀) := by rfl
/-- Evaluation of `advec1SmallTimeK3`. -/
@[simp, grind =] theorem advec1SmallTimeK3_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeK3 c h N v₀ t₀ n = ((c : ℂ) / (12 * (Real.pi : ℂ))) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          (iteratedDeriv 2 v₀ t₀ - advec1Dispersion c h (x : ℂ) * deriv v₀ t₀ +
            advec1Dispersion c h (x : ℂ) ^ 2 * v₀ t₀) := by rfl
/-- General `ℓ`-th small-time spectral integral coefficient `K_ℓ(n)`. -/
def advec1SmallTimeKIntegral (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) (n : ℤ) : ℂ :=
  (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
    exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      ∑ j ∈ Finset.range ℓ, (-advec1Dispersion c h (x : ℂ)) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀
/-- Definitional formula for `advec1SmallTimeKIntegral`. -/
theorem advec1SmallTimeKIntegral_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) :
    advec1SmallTimeKIntegral c h N v₀ t₀ ℓ = fun n ↦ (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) *
      ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * ∑ j ∈ Finset.range ℓ,
          (-advec1Dispersion c h (x : ℂ)) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀ := by rfl
/-- Evaluation of `advec1SmallTimeKIntegral`. -/
@[simp, grind =] theorem advec1SmallTimeKIntegral_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    (ℓ : ℕ) (n : ℤ) : advec1SmallTimeKIntegral c h N v₀ t₀ ℓ n =
      (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * ∑ j ∈ Finset.range ℓ,
          (-advec1Dispersion c h (x : ℂ)) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀ := by rfl
/-- Coincidence of `advec1SmallTimeKIntegral` at `ℓ = 1` with `advec1SmallTimeK1`. -/
theorem advec1SmallTimeKIntegral_one_eq_K1 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeKIntegral c h N v₀ t₀ 1 n = advec1SmallTimeK1 c h N v₀ t₀ n := by
  simp [advec1SmallTimeKIntegral_apply, advec1SmallTimeK1_apply]
/-- Kronecker-delta evaluation of `advec1SmallTimeKIntegral` at `ℓ = 1` for `0 < h`. -/
theorem advec1SmallTimeKIntegral_one (c : ℝ) {h : ℝ} (hh : 0 < h) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    (n : ℤ) : advec1SmallTimeKIntegral c h N v₀ t₀ 1 n =
      ((c : ℂ) * v₀ t₀ / (h : ℂ)) * (if n = (N : ℤ) then 1 else 0) :=
  (advec1SmallTimeKIntegral_one_eq_K1 c h N v₀ t₀ n).trans
    (advec1SmallTimeK1_eq_kronecker c hh N v₀ t₀ n)
/-- Coincidence of `advec1SmallTimeKIntegral` at `ℓ = 2` with `advec1SmallTimeK2`. -/
theorem advec1SmallTimeKIntegral_two_eq_K2 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeKIntegral c h N v₀ t₀ 2 n = advec1SmallTimeK2 c h N v₀ t₀ n := by
  rw [advec1SmallTimeKIntegral_apply, advec1SmallTimeK2_apply]; congr 1
  · norm_num [Nat.factorial]; ring
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one]; ring
/-- Coincidence of `advec1SmallTimeKIntegral` at `ℓ = 3` with `advec1SmallTimeK3`. -/
theorem advec1SmallTimeKIntegral_three_eq_K3 (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (n : ℤ) :
    advec1SmallTimeKIntegral c h N v₀ t₀ 3 n = advec1SmallTimeK3 c h N v₀ t₀ n := by
  rw [advec1SmallTimeKIntegral_apply, advec1SmallTimeK3_apply]; congr 1
  · norm_num [Nat.factorial]; ring
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one]; ring
/-- Signed spectral-moment decomposition of `advec1SmallTimeKIntegral` via `advec1MomentI`. -/
theorem advec1SmallTimeKIntegral_eq_sum_momentI (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ)
    (n : ℤ) : advec1SmallTimeKIntegral c h N v₀ t₀ ℓ n =
      (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) * ∑ j ∈ Finset.range ℓ,
        (-1 : ℂ) ^ (ℓ - 1 - j) * advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀ := by
  rw [advec1SmallTimeKIntegral_apply]; congr 1
  let f (j : ℕ) (x : ℝ) : ℂ := (-1 : ℂ) ^ (ℓ - 1 - j) *
    (exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      advec1Dispersion c h (x : ℂ) ^ (ℓ - 1 - j)) * iteratedDeriv j v₀ t₀
  have hrew (x : ℝ) : exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      ∑ j ∈ Finset.range ℓ, (-advec1Dispersion c h (x : ℂ)) ^ (ℓ - 1 - j) *
        iteratedDeriv j v₀ t₀ = ∑ j ∈ Finset.range ℓ, f j x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]; rw [neg_pow]; ring
  rw [intervalIntegral.integral_congr fun x _ ↦ hrew x,
    intervalIntegral.integral_finsetSum (fun j _ ↦ Continuous.intervalIntegrable
      (by dsimp [f]; fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [f]; rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    advec1MomentI_apply]
/-- Repaired closed-form algebraic formula for `K_ℓ(n)` on `n ≤ N`. -/
def advec1SmallTimeK (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) (n : ℤ) : ℂ :=
  let d : ℕ := ((N : ℤ) - n).toNat
  if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
    ((-1 : ℂ) ^ (ℓ - 1 - j) * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
      ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
  else 0
/-- Definitional formula for `advec1SmallTimeK`. -/
theorem advec1SmallTimeK_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) :
    advec1SmallTimeK c h N v₀ t₀ ℓ = fun n ↦
      let d : ℕ := ((N : ℤ) - n).toNat
      if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
        ((-1 : ℂ) ^ (ℓ - 1 - j) * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
          ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
      else 0 := by rfl
/-- Evaluation of `advec1SmallTimeK`. -/
@[simp, grind =] theorem advec1SmallTimeK_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ)
    (n : ℤ) : advec1SmallTimeK c h N v₀ t₀ ℓ n =
      let d : ℕ := ((N : ℤ) - n).toNat
      if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
        ((-1 : ℂ) ^ (ℓ - 1 - j) * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
          ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
      else 0 := by rfl
/-- Equality between `advec1SmallTimeKIntegral` and `advec1SmallTimeK` for `0 < h` and `n ≤ N`. -/
theorem advec1SmallTimeKIntegral_eq_advec1SmallTimeK {c h : ℝ} (hh : 0 < h) (N : ℕ) (v₀ : ℝ → ℂ)
    (t₀ : ℝ) (ℓ : ℕ) {n : ℤ} (hn : n ≤ (N : ℤ)) :
    advec1SmallTimeKIntegral c h N v₀ t₀ ℓ n = advec1SmallTimeK c h N v₀ t₀ ℓ n := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [advec1SmallTimeKIntegral_apply, advec1SmallTimeK_apply]
  rw [advec1SmallTimeKIntegral_eq_sum_momentI, advec1SmallTimeK_apply]; dsimp only
  let d : ℕ := ((N : ℤ) - n).toNat
  by_cases hd : ((N : ℤ) - n).toNat ≤ ℓ - 1
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hd h']
    have hsum_drop : ∑ j ∈ Finset.range ℓ,
        (-1 : ℂ) ^ (ℓ - 1 - j) * advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀ =
        ∑ j ∈ Finset.range (ℓ - d),
          (-1 : ℂ) ^ (ℓ - 1 - j) * advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀ := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj₁ hj₂ ↦ ?_
      rw [Finset.mem_range] at hj₁ hj₂
      rw [advec1MomentI_eq hh (ℓ - 1 - j) hn,
        ite_eq_right_iff.mpr fun hp ↦ by omega, mul_zero, zero_mul]
    rw [hsum_drop, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [advec1MomentI_eq hh (ℓ - 1 - j) hn,
      ite_eq_left_iff.mpr fun h' ↦ absurd (show d ≤ ℓ - 1 - j by omega) h']
    have hexp : ℓ - 1 - j + 1 = ℓ - j := by omega
    have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdf : (d ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hlf : (ℓ ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    have hsubf : ((ℓ - 1 - j - d)! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ - 1 - j - d))
    rw [← hexp, pow_succ]; dsimp only [d] at hdf hsubf ⊢; field_simp [hh', hpi, hdf, hlf, hsubf]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hd, Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
    rw [advec1MomentI_eq hh (ℓ - 1 - j) hn,
      ite_eq_right_iff.mpr fun hp ↦ by omega, mul_zero, zero_mul]
/-- Damped shifted boundary convolution `F(τ) = ∫ s in 0..τ, exp (-W * (τ - s)) * v (s + t₀)`. -/
def splitStepConv (W : ℂ) (v : ℝ → ℂ) (t₀ τ : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..τ, exp (-W * ((τ - s : ℝ) : ℂ)) * v (s + t₀)
/-- Definitional formula for `splitStepConv`. -/
theorem splitStepConv_def (W : ℂ) (v : ℝ → ℂ) (t₀ : ℝ) :
    splitStepConv W v t₀ = fun τ ↦ ∫ s in (0 : ℝ)..τ, exp (-W * ((τ - s : ℝ) : ℂ)) * v (s + t₀) :=
  by rfl
/-- Evaluation of `splitStepConv`. -/
@[simp, grind =] theorem splitStepConv_apply (W : ℂ) (v : ℝ → ℂ) (t₀ τ : ℝ) :
    splitStepConv W v t₀ τ = ∫ s in (0 : ℝ)..τ, exp (-W * ((τ - s : ℝ) : ℂ)) * v (s + t₀) := by rfl
/-- Initial value `splitStepConv W v t₀ 0 = 0`. -/
theorem splitStepConv_zero (W : ℂ) (v : ℝ → ℂ) (t₀ : ℝ) : splitStepConv W v t₀ 0 = 0 := by
  simp [splitStepConv_apply]
/-- Factorization of `splitStepConv` as `exp (-W * τ)` times `timeTransform`. -/
theorem splitStepConv_eq_exp_mul_timeTransform (W : ℂ) (v : ℝ → ℂ) (t₀ τ : ℝ) :
    splitStepConv W v t₀ τ = exp (-W * (τ : ℂ)) * timeTransform (fun s ↦ v (s + t₀)) W 0 τ := by
  rw [splitStepConv_apply, timeTransform_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← exp_add]; congr 2; push_cast; ring
/-- Scalar linear ODE `F'(τ) = -W * F(τ) + v(τ + t₀)` satisfied by `splitStepConv`. -/
theorem hasDerivAt_splitStepConv (W : ℂ) {v : ℝ → ℂ} (hv : Continuous v) (t₀ τ : ℝ) :
    HasDerivAt (splitStepConv W v t₀) (-W * splitStepConv W v t₀ τ + v (τ + t₀)) τ := by
  have hfun : splitStepConv W v t₀ =
      fun u : ℝ ↦ exp (-W * (u : ℂ)) * timeTransform (fun s ↦ v (s + t₀)) W 0 u :=
    funext (splitStepConv_eq_exp_mul_timeTransform W v t₀)
  rw [hfun]; exact hasDerivAt_exp_neg_mul_timeTransform (hv.comp (continuous_id.add
    continuous_const))
/-- `C^{M+1}` smoothness of `splitStepConv W v t₀` whenever `ContDiff ℝ M v`. -/
theorem contDiff_splitStepConv {M : ℕ} (W : ℂ) {v : ℝ → ℂ} (hv : ContDiff ℝ M v) (t₀ : ℝ) :
    ContDiff ℝ (M + 1 : ℕ) (splitStepConv W v t₀) := by
  let u : ℝ → ℂ := fun s ↦ exp (W * (s : ℂ)) * v (s + t₀)
  let G : ℝ → ℂ := fun τ ↦ timeTransform (fun s ↦ v (s + t₀)) W 0 τ
  have hexp_pos : ContDiff ℝ (M : ℕ) (fun s : ℝ ↦ exp (W * (s : ℂ))) :=
    (((contDiff_const (c := W)).mul ofRealCLM.contDiff).cexp).of_le (by exact_mod_cast le_top)
  have hexp_neg : ContDiff ℝ (M + 1 : ℕ) (fun τ : ℝ ↦ exp (-W * (τ : ℂ))) :=
    (((contDiff_const (c := -W)).mul ofRealCLM.contDiff).cexp).of_le (by exact_mod_cast le_top)
  have hu : ContDiff ℝ (M : ℕ) u := hexp_pos.mul (hv.comp (contDiff_id.add contDiff_const))
  have hG_deriv (τ : ℝ) : HasDerivAt G (u τ) τ :=
    hasDerivAt_timeTransform (hv.continuous.comp (continuous_id.add continuous_const))
  have hG : ContDiff ℝ (M + 1 : ℕ) G := by
    rw [show ((M + 1 : ℕ) : WithTop ℕ∞) = (M : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun τ ↦ (hG_deriv τ).differentiableAt, by simp, ?_⟩
    rwa [show deriv G = u from funext fun τ ↦ (hG_deriv τ).deriv]
  have hfun : splitStepConv W v t₀ = fun τ : ℝ ↦ exp (-W * (τ : ℂ)) * G τ :=
    funext (splitStepConv_eq_exp_mul_timeTransform W v t₀)
  rw [hfun]; exact hexp_neg.mul hG
/-- Exact higher-derivative formula for `splitStepConv W v t₀` of order `1 ≤ ℓ ≤ M + 1`. -/
theorem iteratedDeriv_splitStepConv {M : ℕ} (W : ℂ) {v : ℝ → ℂ} (hv : ContDiff ℝ M v) (t₀ : ℝ)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓM : ℓ ≤ M + 1) (τ : ℝ) :
    iteratedDeriv ℓ (splitStepConv W v t₀) τ = (-W) ^ ℓ * splitStepConv W v t₀ τ +
      ∑ j ∈ Finset.range ℓ, (-W) ^ (ℓ - 1 - j) * iteratedDeriv j v (τ + t₀) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hkM : k ≤ M := by omega
  clear hℓ1 hℓM
  induction k generalizing τ with
  | zero =>
    simp only [iteratedDeriv_one, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
      pow_zero, one_mul, iteratedDeriv_zero]
    exact (hasDerivAt_splitStepConv W hv.continuous t₀ τ).deriv
  | succ k ih =>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    have hk' : k ≤ M := by omega
    have hF_cd : ContDiff ℝ (k + 1 : ℕ) (splitStepConv W v t₀) :=
      (contDiff_splitStepConv W hv t₀).of_le (by exact_mod_cast (by omega : k + 1 ≤ M + 1))
    have hv_shift : ContDiff ℝ (k + 1 : ℕ) (fun s : ℝ ↦ v (s + t₀)) :=
      (hv.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hkM)
    have hder : deriv (splitStepConv W v t₀) =
        (fun s ↦ -W * splitStepConv W v t₀ s) + (fun s ↦ v (s + t₀)) :=
      funext fun s ↦ (hasDerivAt_splitStepConv W hv.continuous t₀ s).deriv
    rw [iteratedDeriv_succ', hder,
      iteratedDeriv_add ((contDiff_const (c := -W)).mul hF_cd).contDiffAt hv_shift.contDiffAt,
      iteratedDeriv_const_mul_field (-W) (splitStepConv W v t₀),
      iteratedDeriv_comp_add_const, ih τ hk', Finset.sum_range_succ _ (k + 1)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range (k + 1), -W * ((-W) ^ (k - j) * iteratedDeriv j v (τ + t₀)) =
        ∑ j ∈ Finset.range (k + 1), (-W) ^ (k + 1 - j) * iteratedDeriv j v (τ + t₀) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [← mul_assoc, ← pow_succ', show k - j + 1 = k + 1 - j by omega]
    rw [hsum]; ring
/-- Exact Taylor derivatives of `splitStepConv W v t₀` at `τ = 0` for all `ℓ ≤ M + 1`. -/
theorem iteratedDeriv_splitStepConv_zero {M : ℕ} (W : ℂ) {v : ℝ → ℂ} (hv : ContDiff ℝ M v)
    (t₀ : ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ M + 1) : iteratedDeriv ℓ (splitStepConv W v t₀) 0 =
      if ℓ = 0 then 0 else ∑ j ∈ Finset.range ℓ, (-W) ^ (ℓ - 1 - j) * iteratedDeriv j v t₀ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hℓ0,
      iteratedDeriv_splitStepConv W hv t₀ (Nat.pos_of_ne_zero hℓ0) hℓ 0]; simp
private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))
private lemma norm_sub_taylor_pos_le {M : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (M + 1 : ℕ) f) {τ C : ℝ}
    (hτ : 0 < τ) (hC : ∀ y ∈ Icc 0 τ, ‖iteratedDeriv (M + 1) f y‖ ≤ C) :
    ‖f τ - ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ‖ ≤
      C * τ ^ (M + 1) / (M ! : ℝ) := by
  have hu := uniqueDiffOn_Icc hτ
  have hrem := taylor_mean_remainder_bound (n := M) (a := 0) (b := τ) (x := τ)
    hf.contDiffOn (right_mem_Icc.mpr hτ.le) fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le le_rfl) hy]; exact hC y hy
  have htay : taylorWithinEval f M (Icc 0 τ) 0 τ =
      ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    have h0 := iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt.of_le (by exact_mod_cast (by omega : ℓ ≤ M + 1))) (left_mem_Icc.mpr hτ.le)
    rw [h0, sub_zero, real_smul]; push_cast; ring
  simpa only [htay, sub_zero] using hrem
private lemma norm_sub_taylor_Icc_le {M : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (M + 1 : ℕ) f) {C : ℝ}
    (hC : ∀ y ∈ Icc (-1 : ℝ) 1, ‖iteratedDeriv (M + 1) f y‖ ≤ C) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ‖f τ - ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ‖ ≤
      C * |τ| ^ (M + 1) / (M ! : ℝ) := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · let g : ℝ → ℂ := fun s ↦ f (-s)
    have hg : ContDiff ℝ (M + 1 : ℕ) g := hf.comp contDiff_neg
    have hpos' : 0 < -τ := neg_pos.mpr hneg
    have hCg : ∀ y ∈ Icc 0 (-τ), ‖iteratedDeriv (M + 1) g y‖ ≤ C := fun y hy ↦ by
      rw [show g = fun s ↦ f (-s) from rfl, iteratedDeriv_comp_neg, norm_smul, norm_pow,
        Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul]
      exact hC (-y) ⟨by linarith [hy.2, hτ.1], by linarith [hy.1]⟩
    have hbound := norm_sub_taylor_pos_le hg hpos' hCg
    have hsum : ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ g 0 / (ℓ ! : ℂ)) * ((-τ : ℝ) : ℂ) ^ ℓ
        = ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [show g = fun s ↦ f (-s) from rfl, iteratedDeriv_comp_neg, neg_zero, real_smul]; push_cast
      have hneg_pow : (-(τ : ℂ)) ^ ℓ = (-1 : ℂ) ^ ℓ * (τ : ℂ) ^ ℓ := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have h1 : (-1 : ℂ) ^ ℓ * (-1 : ℂ) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
      rw [hneg_pow]; linear_combination ((iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ) * h1
    have hft : g (-τ) = f τ := by simp [g]
    rwa [hft, hsum, ← abs_of_neg hneg] at hbound
  · have hsum0 : ∑ ℓ ∈ Finset.range (M + 1), (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (0 : ℂ) ^ ℓ =
        f 0 := by
      have hkill (ℓ : ℕ) (_ : ℓ ∈ Finset.range (M + 1)) (hℓ0 : ℓ ≠ 0) :
          (iteratedDeriv ℓ f 0 / (ℓ ! : ℂ)) * (0 : ℂ) ^ ℓ = 0 := by simp [zero_pow hℓ0]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos M)) hkill]; simp
    rw [ofReal_zero, hsum0, sub_self, norm_zero, abs_zero, zero_pow (Nat.succ_ne_zero M),
      mul_zero, zero_div]
  · rw [abs_of_pos hpos]
    exact norm_sub_taylor_pos_le hf hpos fun y hy ↦ hC y ⟨by linarith [hy.1],
      by linarith [hy.2, hτ.2]⟩
private lemma advec1ForwardSeries_bc_eq_integral_splitStepConv {c h : ℝ} (hh : 0 < h) (N : ℕ)
    {v₀ : ℝ → ℂ} (hv₀ : Continuous v₀) (t₀ : ℝ) {n : ℤ} (hnN : n ≤ (N : ℤ)) (τ : ℝ) :
    ((c : ℂ) / (h : ℂ)) * (∫ s in (0 : ℝ)..τ, exp (-(c : ℂ) * ((τ - s : ℝ) : ℂ) / (h : ℂ)) *
      (((c : ℂ) * ((τ - s : ℝ) : ℂ) / (h : ℂ)) ^ ((N : ℤ) - n).toNat /
        (((N : ℤ) - n).toNat ! : ℂ)) * v₀ (s + t₀)) =
    ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in -(Real.pi / h)..(Real.pi / h),
      exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        splitStepConv (advec1Dispersion c h (x : ℂ)) v₀ t₀ τ := by
  let L : ℝ := ((N : ℝ) + 1) * h; have hL : 0 < L := mul_pos (by positivity) hh
  have hm : meshStep L N = h := by rw [meshStep_apply, mul_div_cancel_left₀ _ (by positivity)]
  have hv_int : IntervalIntegrable (fun s ↦ v₀ (s + t₀)) volume 0 τ :=
    (hv₀.comp (continuous_id.add continuous_const)).intervalIntegrable 0 τ
  have hbc := (advec1ForwardSDUTM_bc_eq_integral (c := c) hL (N := N) hv_int hnN).symm
  rw [hm] at hbc; refine hbc.trans (congrArg (((c : ℂ) / (2 * (Real.pi : ℂ))) * ·) ?_)
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hph : I * (x : ℂ) * ((n : ℂ) * (h : ℂ) - (L : ℂ) + (h : ℂ)) =
      I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ) := by dsimp only [L]; push_cast; ring
  rw [hph, mul_assoc, ← splitStepConv_eq_exp_mul_timeTransform]
/-- General `O(τ^{M+1})` small-time Taylor approximation of `advec1ForwardSeries` on `[0, N]` for
`ContDiff ℝ M v₀` and `0 < h`. -/
theorem soln_splitstep_approx_isBigO {c h : ℝ} (hh : 0 < h) {N M : ℕ} (phi : ℤ → ℂ) (t₀ : ℝ)
    {v₀ : ℝ → ℂ} (hv₀ : ContDiff ℝ M v₀) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    (fun τ : ℝ ↦ advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n τ -
      (exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
          ((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m * phi (n + (m : ℤ)) / (m ! : ℂ) +
        ∑ ℓ ∈ Finset.Icc 1 M, advec1SmallTimeK c h N v₀ t₀ ℓ n * (τ : ℂ) ^ ℓ))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ (M + 1)) := by
  have hn' := Finset.mem_Icc.mp hn; let a : ℝ := -(Real.pi / h); let b : ℝ := Real.pi / h
  have hab : a ≤ b := by dsimp [a, b]; linarith [div_pos Real.pi_pos hh]
  let W : ℝ → ℂ := fun x ↦ advec1Dispersion c h (x : ℂ)
  have hW_cont : Continuous W := (continuous_advec1Dispersion c h).comp continuous_ofReal
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b).prod
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).bddAbove_image
    (Continuous.continuousOn (f := fun p : ℝ × ℝ × ℝ ↦
      ‖exp (-W p.1 * ((p.2.1 - p.2.2 : ℝ) : ℂ)) * v₀ (p.2.2 + t₀)‖)
      (by have := hv₀.continuous; dsimp only [W]; fun_prop))
  have hB₁_nn : 0 ≤ B₁ := (norm_nonneg _).trans
    (hB₁ ⟨(a, 0, 0), ⟨⟨le_rfl, hab⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩)
  have hconv_bd {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖splitStepConv (W x) v₀ t₀ y‖ ≤ B₁ := by
    have hle : ∀ s ∈ Ι (0 : ℝ) y, ‖exp (-W x * ((y - s : ℝ) : ℂ)) * v₀ (s + t₀)‖ ≤ B₁ := fun s hs ↦
      hB₁ ⟨(x, y, s), ⟨hx, hy, by
        rcases mem_uIcc.mp (uIoc_subset_uIcc hs) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩, rfl⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle; rw [sub_zero] at hint
    exact hint.trans (mul_le_of_le_one_right hB₁_nn (abs_le.mpr hy))
  have hsum_cont : Continuous (fun p : ℝ × ℝ ↦
      ‖∑ j ∈ Finset.range (M + 1), (-W p.1) ^ (M - j) * iteratedDeriv j v₀ (p.2 + t₀)‖) := by
    refine Continuous.norm (continuous_sum_finset _ fun j hj ↦ ?_); rw [Finset.mem_range] at hj
    exact ((hW_cont.comp continuous_fst).neg.pow _).mul
      ((hv₀.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ M))).comp
        (continuous_snd.add continuous_const))
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
    ((hW_cont.norm.pow (M + 1)).continuousOn)
  obtain ⟨B₃, hB₃⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).bddAbove_image hsum_cont.continuousOn
  have hB₂_nn : 0 ≤ B₂ := (pow_nonneg (norm_nonneg _) _).trans (hB₂ ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
  let C : ℝ := B₂ * B₁ + B₃
  have hC_bd {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc (-1 : ℝ) 1) :
      ‖iteratedDeriv (M + 1) (splitStepConv (W x) v₀ t₀) y‖ ≤ C := by
    rw [iteratedDeriv_splitStepConv (W x) hv₀ t₀ (Nat.succ_pos M) le_rfl y]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB₃ ⟨(x, y), ⟨hx, hy⟩, rfl⟩))
    rw [norm_mul, norm_pow, norm_neg]
    exact mul_le_mul (hB₂ ⟨x, hx, rfl⟩) (hconv_bd hx hy) (norm_nonneg _) hB₂_nn
  let Kconst : ℝ := (|c| / (2 * Real.pi)) * (C / (M ! : ℝ)) * (b - a)
  refine isBigO_iff.mpr ⟨Kconst, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with τ hτ
  have hic : exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
        (((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m / (m ! : ℂ)) * phi (n + (m : ℤ)) =
      exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
        ((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m * phi (n + (m : ℤ)) / (m ! : ℂ) := by
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum_k : ∑ ℓ ∈ Finset.Icc 1 M, advec1SmallTimeK c h N v₀ t₀ ℓ n * (τ : ℂ) ^ ℓ =
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in a..b,
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * ∑ ℓ ∈ Finset.range (M + 1),
          (iteratedDeriv ℓ (splitStepConv (W x) v₀ t₀) 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ := by
    have hsplit (x : ℝ) : ∑ ℓ ∈ Finset.range (M + 1),
        (iteratedDeriv ℓ (splitStepConv (W x) v₀ t₀) 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ =
        ∑ ℓ ∈ Finset.Icc 1 M,
          ((∑ j ∈ Finset.range ℓ, (-W x) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀) / (ℓ ! : ℂ)) *
            (τ : ℂ) ^ ℓ := by
      have hins : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert (by simp)]
      simp only [iteratedDeriv_zero, splitStepConv_zero, zero_div, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; rw [Finset.mem_Icc] at hℓ
      rw [iteratedDeriv_splitStepConv_zero (W x) hv₀ t₀ (by omega),
        ite_eq_right_iff.mpr fun hp ↦ by omega]
    simp_rw [hsplit, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun ℓ _ ↦ Continuous.intervalIntegrable
      (by dsimp [W]; fun_prop) a b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← advec1SmallTimeKIntegral_eq_advec1SmallTimeK hh N v₀ t₀ ℓ hn'.2,
      advec1SmallTimeKIntegral_apply]
    have hpull (x : ℝ) : exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        (((∑ j ∈ Finset.range ℓ, (-W x) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀) / (ℓ ! : ℂ)) *
          (τ : ℂ) ^ ℓ) = ((τ : ℂ) ^ ℓ / (ℓ ! : ℂ)) *
        (exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          ∑ j ∈ Finset.range ℓ, (-W x) ^ (ℓ - 1 - j) * iteratedDeriv j v₀ t₀) := by ring
    simp_rw [hpull]; rw [intervalIntegral.integral_const_mul]; dsimp only [a, b, W]; ring
  have hdiff : advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n τ -
      (exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
          ((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m * phi (n + (m : ℤ)) / (m ! : ℂ) +
        ∑ ℓ ∈ Finset.Icc 1 M, advec1SmallTimeK c h N v₀ t₀ ℓ n * (τ : ℂ) ^ ℓ) =
      ((c : ℂ) / (2 * (Real.pi : ℂ))) * ∫ x : ℝ in a..b,
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          (splitStepConv (W x) v₀ t₀ τ - ∑ ℓ ∈ Finset.range (M + 1),
            (iteratedDeriv ℓ (splitStepConv (W x) v₀ t₀) 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ) := by
    rw [advec1ForwardSeries_apply, hic,
      advec1ForwardSeries_bc_eq_integral_splitStepConv hh N hv₀.continuous t₀ hn'.2 τ, hsum_k,
      add_sub_add_left_eq_sub]; dsimp only [a, b, W]
    have hf1 : IntervalIntegrable (fun x : ℝ ↦
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
          splitStepConv (advec1Dispersion c h (x : ℂ)) v₀ t₀ τ) volume a b := by
      simp only [splitStepConv_eq_exp_mul_timeTransform]
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ))).mul
          ((Continuous.cexp (by fun_prop)).mul ((differentiable_timeTransform_comp
            (differentiable_advec1Dispersion c h)).continuous.comp
              continuous_ofReal))).intervalIntegrable a b
    have hf2 : IntervalIntegrable (fun x : ℝ ↦
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) * ∑ ℓ ∈ Finset.range (M + 1),
          (iteratedDeriv ℓ (splitStepConv (advec1Dispersion c h (x : ℂ)) v₀ t₀) 0 / (ℓ ! : ℂ)) *
            (τ : ℂ) ^ ℓ) volume a b := by
      refine ((by fun_prop : Continuous fun x : ℝ ↦
        exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ))).mul
        (continuous_sum_finset _ fun ℓ hℓ ↦ ?_)).intervalIntegrable a b
      rw [Finset.mem_range] at hℓ; simp_rw [iteratedDeriv_splitStepConv_zero _ hv₀ t₀ hℓ.le]
      split_ifs <;> [exact continuous_const; fun_prop]
    rw [← mul_sub, ← intervalIntegral.integral_sub hf1 hf2]
    exact congrArg (((c : ℂ) / (2 * (Real.pi : ℂ))) * ·)
      (intervalIntegral.integral_congr fun x _ ↦ (mul_sub _ _ _).symm)
  rw [hdiff]; simp only [norm_mul, norm_div, norm_real, RCLike.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hint_bd : ‖∫ x : ℝ in a..b, exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
      (splitStepConv (W x) v₀ t₀ τ - ∑ ℓ ∈ Finset.range (M + 1),
        (iteratedDeriv ℓ (splitStepConv (W x) v₀ t₀) 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ)‖ ≤
      (C * |τ| ^ (M + 1) / (M ! : ℝ)) * (b - a) := by
    have hpt : ∀ x ∈ Ι a b, ‖exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ)) *
        (splitStepConv (W x) v₀ t₀ τ - ∑ ℓ ∈ Finset.range (M + 1),
          (iteratedDeriv ℓ (splitStepConv (W x) v₀ t₀) 0 / (ℓ ! : ℂ)) * (τ : ℂ) ^ ℓ)‖ ≤
        C * |τ| ^ (M + 1) / (M ! : ℝ) := fun x hx ↦ by
      rw [uIoc_of_le hab] at hx
      have hnorm_e : ‖exp (I * (x : ℂ) * ((n - (N : ℤ) : ℤ) : ℂ) * (h : ℂ))‖ = 1 := by
        have he := norm_exp_I_mul_add_mul_I x 0 h (n - (N : ℤ))
        simpa only [ofReal_zero, zero_mul, add_zero, neg_zero, mul_zero, Real.exp_zero] using he
      rw [norm_mul, hnorm_e, one_mul]
      exact norm_sub_taylor_Icc_le (contDiff_splitStepConv (W x) hv₀ t₀)
        (fun y hy ↦ hC_bd ⟨hx.1.le, hx.2⟩ hy) hτ
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  refine (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq ?_
  rw [abs_pow]; dsimp only [Kconst]; ring
/-- Third-order `O(τ^4)` small-time expansion of `advec1ForwardSeries` on `[0, N]` for `C^3`
boundary data `v₀`. -/
theorem soln_splitstep1_isBigO {c h : ℝ} (hh : 0 < h) {N : ℕ} (phi : ℤ → ℂ) (t₀ : ℝ)
    {v₀ : ℝ → ℂ} (hv₀ : ContDiff ℝ 3 v₀) {n : ℤ} (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    (fun τ : ℝ ↦ advec1ForwardSeries c h N phi (fun s ↦ v₀ (s + t₀)) n τ -
      (exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
          ((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m * phi (n + (m : ℤ)) / (m ! : ℂ) +
        advec1SmallTimeK c h N v₀ t₀ 1 n * (τ : ℂ) +
        advec1SmallTimeK c h N v₀ t₀ 2 n * (τ : ℂ) ^ 2 +
        advec1SmallTimeK c h N v₀ t₀ 3 n * (τ : ℂ) ^ 3))
      =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
  refine (soln_splitstep_approx_isBigO (c := c) hh (M := 3) phi t₀ hv₀ hn).congr_left fun τ ↦ ?_
  have h13 : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [h13]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, pow_one]; ring
/-- `O(τ^{M+1})` small-time expansion for any split-step ODE solution `q` on `[t₀, t₀ + T]`. -/
theorem soln_splitstep_ode_isBigO {c h : ℝ} (hh : 0 < h) {N M : ℕ} {t₀ T : ℝ} (hT : 0 < T)
    {phi : ℤ → ℂ} {v₀ : ℝ → ℂ} (hv₀ : ContDiff ℝ M v₀) {q : ℤ → ℝ → ℂ}
    (hq : IsAdvec1SplitStepSol c h N t₀ phi v₀ T q) {n : ℤ}
    (hn : n ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    (fun τ : ℝ ↦ q n (t₀ + τ) -
      (exp (-(c : ℂ) * (τ : ℂ) / (h : ℂ)) * ∑ m ∈ Finset.range (((N : ℤ) - n).toNat + 1),
          ((c : ℂ) * (τ : ℂ) / (h : ℂ)) ^ m * phi (n + (m : ℤ)) / (m ! : ℂ) +
        ∑ ℓ ∈ Finset.Icc 1 M, advec1SmallTimeK c h N v₀ t₀ ℓ n * (τ : ℂ) ^ ℓ))
      =O[𝓝[≥] 0] (fun τ : ℝ ↦ τ ^ (M + 1)) := by
  have hbase := (soln_splitstep_approx_isBigO (c := c) hh phi t₀ hv₀ hn).mono
    (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  refine hbase.congr' ?_ EventuallyEq.rfl
  filter_upwards [Icc_mem_nhdsGE hT] with τ hτ
  rw [eq_advec1ForwardSeries_of_isAdvec1SplitStepSol hv₀.continuous hT.le hq hn
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, add_sub_cancel_left]

/-! ### 4. Source Discrepancy Counterexamples -/
/-- Printed unsigned spectral-moment sum omitting the alternating factor `(-1)^{ℓ - 1 - j}`. -/
def advec1SmallTimeKPrintedMomentSum (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) (n : ℤ) : ℂ :=
  (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) *
    ∑ j ∈ Finset.range ℓ, advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀
/-- Definitional formula for `advec1SmallTimeKPrintedMomentSum`. -/
theorem advec1SmallTimeKPrintedMomentSum_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) :
    advec1SmallTimeKPrintedMomentSum c h N v₀ t₀ ℓ = fun n ↦
      (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) *
        ∑ j ∈ Finset.range ℓ, advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀ := by rfl
/-- Evaluation of `advec1SmallTimeKPrintedMomentSum`. -/
@[simp, grind =] theorem advec1SmallTimeKPrintedMomentSum_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ)
    (t₀ : ℝ) (ℓ : ℕ) (n : ℤ) : advec1SmallTimeKPrintedMomentSum c h N v₀ t₀ ℓ n =
      (c : ℂ) / (2 * (Real.pi : ℂ) * (ℓ ! : ℂ)) *
        ∑ j ∈ Finset.range ℓ, advec1MomentI c h N (ℓ - 1 - j) n * iteratedDeriv j v₀ t₀ := by rfl
/-- Printed algebraic series for `K_ℓ(n)` using `(-1)^j` in place of `(-1)^{ℓ - 1 - j}`. -/
def advec1SmallTimeKPrintedSeries (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) (n : ℤ) : ℂ :=
  let d : ℕ := ((N : ℤ) - n).toNat
  if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
    ((-1 : ℂ) ^ j * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
      ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
  else 0
/-- Definitional formula for `advec1SmallTimeKPrintedSeries`. -/
theorem advec1SmallTimeKPrintedSeries_def (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ) (ℓ : ℕ) :
    advec1SmallTimeKPrintedSeries c h N v₀ t₀ ℓ = fun n ↦
      let d : ℕ := ((N : ℤ) - n).toNat
      if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
        ((-1 : ℂ) ^ j * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
          ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
      else 0 := by rfl
/-- Evaluation of `advec1SmallTimeKPrintedSeries`. -/
@[simp, grind =] theorem advec1SmallTimeKPrintedSeries_apply (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    (ℓ : ℕ) (n : ℤ) : advec1SmallTimeKPrintedSeries c h N v₀ t₀ ℓ n =
      let d : ℕ := ((N : ℤ) - n).toNat
      if d ≤ ℓ - 1 then ((-1 : ℂ) ^ d / ((d ! : ℂ) * (ℓ ! : ℂ))) * ∑ j ∈ Finset.range (ℓ - d),
        ((-1 : ℂ) ^ j * ((ℓ - 1 - j)! : ℂ) / (((ℓ - 1 - j - d)! : ℂ))) *
          ((c : ℂ) / (h : ℂ)) ^ (ℓ - j) * iteratedDeriv j v₀ t₀
      else 0 := by rfl
/-- Parity relation: for `1 ≤ ℓ`, `advec1SmallTimeKPrintedSeries` equals `(-1)^{ℓ - 1}` times
`advec1SmallTimeK`. -/
theorem advec1SmallTimeKPrintedSeries_eq_pow_mul (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℤ) :
    advec1SmallTimeKPrintedSeries c h N v₀ t₀ ℓ n =
      (-1 : ℂ) ^ (ℓ - 1) * advec1SmallTimeK c h N v₀ t₀ ℓ n := by
  rw [advec1SmallTimeKPrintedSeries_apply, advec1SmallTimeK_apply]; dsimp only
  split_ifs with hd
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
    have hsign : (-1 : ℂ) ^ j = (-1 : ℂ) ^ (ℓ - 1) * (-1 : ℂ) ^ (ℓ - 1 - j) := by
      rw [← pow_add, show (ℓ - 1) + (ℓ - 1 - j) = 2 * (ℓ - 1 - j) + j by omega, pow_add, pow_mul,
        hsq, one_pow, one_mul]
    rw [hsign]; ring
  · simp
/-- For every positive even order `ℓ`, `advec1SmallTimeKPrintedSeries` negates
`advec1SmallTimeK`. -/
theorem advec1SmallTimeKPrintedSeries_eq_neg_of_even (c h : ℝ) (N : ℕ) (v₀ : ℝ → ℂ) (t₀ : ℝ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (heven : Even ℓ) (n : ℤ) :
    advec1SmallTimeKPrintedSeries c h N v₀ t₀ ℓ n = -advec1SmallTimeK c h N v₀ t₀ ℓ n := by
  obtain ⟨k, rfl⟩ := heven; have hodd : Odd (k + k - 1) := ⟨k - 1, by omega⟩
  rw [advec1SmallTimeKPrintedSeries_eq_pow_mul c h N v₀ t₀ hℓ n, hodd.neg_one_pow, neg_one_mul]
private lemma not_sq_isBigO_pow_succ (k : ℕ) (hk : 2 < k) :
    ¬ ((fun τ : ℝ ↦ (τ : ℂ) ^ 2) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ k)) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  have hmem : ∀ᶠ τ : ℝ in 𝓝 0, ‖(τ : ℂ) ^ 2‖ ≤ C * ‖τ ^ k‖ := hC
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmem
  let δ : ℝ := min (ε / 2) (1 / (max C 1 + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos one_pos (by positivity))
  have hδ_ball : dist δ 0 < ε := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hle := hball hδ_ball
  simp only [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos] at hle
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  have hpow : δ ^ (m + 3) = δ ^ 2 * (δ * δ ^ m) := by ring
  have hδm_le_one : δ ^ m ≤ 1 := pow_le_one₀ hδ_pos.le
    ((min_le_right _ _).trans (div_le_one_of_le₀ (by linarith [le_max_right C 1]) (by positivity)))
  have hCδ : C * (δ * δ ^ m) < 1 := by
    by_cases hC0 : C ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)).trans_lt one_pos
    · push Not at hC0
      have h1 : C * (δ * δ ^ m) ≤ C * δ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ_pos.le hδm_le_one) hC0.le
      have h2 : C * δ ≤ (max C 1) * (1 / (max C 1 + 1)) :=
        mul_le_mul (le_max_left C 1) (min_le_right _ _) hδ_pos.le (by positivity)
      have h3 : (max C 1) * (1 / (max C 1 + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      exact (h1.trans h2).trans_lt h3
  have hlt : C * δ ^ (m + 3) < δ ^ 2 := by
    rw [hpow, ← mul_assoc, mul_comm C (δ ^ 2), mul_assoc]
    exact mul_lt_of_lt_one_right (pow_pos hδ_pos 2) hCδ
  linarith
/-- Intended-domain counterexample for the unsigned spectral-moment sum: at `c = 1, L = 2, N = 1`
(`h = meshStep 2 1 = 1 > 0`), `n = 1 ∈ [0, 1]`, `t₀ = 0`, `ℓ = 2`, and constant unit right
boundary data `v₀(t) = 1`, the displayed integral `advec1SmallTimeK2` and repaired sum
`advec1SmallTimeK` equal `-1 / 2`, whereas `advec1SmallTimeKPrintedMomentSum` equals `+1 / 2` and
breaks the `O(τ^3)` small-time error bound. -/
theorem erratum_smallTime_line1866_missing_sign :
    meshStep 2 1 = 1 ∧ advec1SmallTimeK2 1 1 1 (fun _ ↦ 1) 0 1 = -(1 / 2 : ℂ) ∧
    advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 = -(1 / 2 : ℂ) ∧
    advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 2 1 = (1 / 2 : ℂ) ∧
    advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 2 1 ≠
      advec1SmallTimeK2 1 1 1 (fun _ ↦ 1) 0 1 ∧
    ¬ ((fun τ : ℝ ↦ advec1ForwardSeries 1 1 1 0 (fun _ ↦ 1) 1 τ -
        (advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 1 1 * (τ : ℂ) +
          advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 2 1 * (τ : ℂ) ^ 2))
        =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3)) := by
  have hn1 : (1 : ℤ) ≤ ((1 : ℕ) : ℤ) := by omega
  have hm : meshStep 2 1 = 1 := by norm_num [meshStep_apply]
  have hK : advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 = -(1 / 2 : ℂ) := by
    rw [advec1SmallTimeK_apply]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, deriv_const]
  have hK2 : advec1SmallTimeK2 1 1 1 (fun _ ↦ 1) 0 1 = -(1 / 2 : ℂ) := by
    rw [← advec1SmallTimeKIntegral_two_eq_K2,
      advec1SmallTimeKIntegral_eq_advec1SmallTimeK (c := 1) zero_lt_one 1 (fun _ ↦ 1) 0 2 hn1, hK]
  have hP1 : advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 1 1 = 1 := by
    rw [advec1SmallTimeKPrintedMomentSum_apply]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, iteratedDeriv_zero, mul_one,
      advec1MomentI_zero 1 zero_lt_one 1 1, ↓reduceIte, Nat.factorial_one, Nat.cast_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp [hpi]
  have hP2 : advec1SmallTimeKPrintedMomentSum 1 1 1 (fun _ ↦ 1) 0 2 1 = (1 / 2 : ℂ) := by
    rw [advec1SmallTimeKPrintedMomentSum_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, deriv_const, mul_zero, add_zero, mul_one]
    rw [show 2 - 1 - 0 = 1 from rfl, advec1MomentI_eq (c := 1) zero_lt_one 1 hn1]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    norm_num [Nat.factorial]; field_simp [hpi]
  refine ⟨hm, hK2, hK, hP2, by rw [hP2, hK2]; norm_num, ?_⟩; intro hbad
  have hgood := soln_splitstep_approx_isBigO (c := 1) zero_lt_one (N := 1) (M := 2) 0 0
    (v₀ := fun _ ↦ 1) contDiff_const (n := 1) (Finset.mem_Icc.mpr ⟨by omega, hn1⟩)
  have hK1 : advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 1 1 = 1 := by
    rw [← advec1SmallTimeKIntegral_eq_advec1SmallTimeK (c := 1) zero_lt_one 1 (fun _ ↦ 1) 0 1 hn1,
      advec1SmallTimeKIntegral_one 1 zero_lt_one 1 (fun _ ↦ 1) 0 1]; simp
  have h12 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hdiff_O : (fun τ : ℝ ↦ (τ : ℂ) ^ 2) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 3) := by
    refine (hgood.sub hbad).congr_left fun τ ↦ ?_
    rw [h12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hK1, hK, hP1, hP2]
    simp only [Pi.zero_apply, mul_zero, zero_div, Finset.sum_const_zero, zero_add, pow_one]; ring
  exact not_sq_isBigO_pow_succ 3 (by omega) hdiff_O
/-- Intended-domain counterexample for the `(-1)^j` series sign: at `c = 1, h = 1, N = 1, n = 1,
t₀ = 0, ℓ = 2` with constant unit right boundary data `v₀(t) = 1`, `advec1SmallTimeK` equals
`-1 / 2`, whereas `advec1SmallTimeKPrintedSeries` equals `+1 / 2 = -advec1SmallTimeK` and breaks
the `O(τ^4)` small-time error bound. -/
theorem erratum_smallTime_line1870_even_ell_sign :
    advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 = -(1 / 2 : ℂ) ∧
    advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 2 1 = (1 / 2 : ℂ) ∧
    advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 2 1 =
      -advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 ∧
    advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 2 1 ≠
      advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 ∧
    ¬ ((fun τ : ℝ ↦ advec1ForwardSeries 1 1 1 0 (fun _ ↦ 1) 1 τ -
        (advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 1 1 * (τ : ℂ) +
          advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 2 1 * (τ : ℂ) ^ 2 +
          advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 3 1 * (τ : ℂ) ^ 3))
        =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4)) := by
  have hK : advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 2 1 = -(1 / 2 : ℂ) := by
    rw [advec1SmallTimeK_apply]
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one, deriv_const]
  have hneg := advec1SmallTimeKPrintedSeries_eq_neg_of_even 1 1 1 (fun _ ↦ 1) 0 (by omega : 1 ≤ 2)
    even_two 1
  have hP2 : advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 2 1 = (1 / 2 : ℂ) := by
    rw [hneg, hK]; ring
  refine ⟨hK, hP2, hneg, by rw [hP2, hK]; norm_num, ?_⟩; intro hbad
  have hgood := soln_splitstep1_isBigO (c := 1) zero_lt_one (N := 1) 0 0 (v₀ := fun _ ↦ 1)
    contDiff_const (n := 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hP1 : advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 1 1 =
      advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 1 1 := by
    rw [advec1SmallTimeKPrintedSeries_eq_pow_mul 1 1 1 (fun _ ↦ 1) 0 (le_rfl : 1 ≤ 1) 1]; norm_num
  have hP3 : advec1SmallTimeKPrintedSeries 1 1 1 (fun _ ↦ 1) 0 3 1 =
      advec1SmallTimeK 1 1 1 (fun _ ↦ 1) 0 3 1 := by
    rw [advec1SmallTimeKPrintedSeries_eq_pow_mul 1 1 1 (fun _ ↦ 1) 0 (by omega : 1 ≤ 3) 1]; norm_num
  have hdiff_O : (fun τ : ℝ ↦ (τ : ℂ) ^ 2) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ 4) := by
    refine (hgood.sub hbad).congr_left fun τ ↦ ?_
    rw [hP1, hP3, hK, hP2]
    simp only [Pi.zero_apply, mul_zero, zero_div, Finset.sum_const_zero, zero_add]; ring
  exact not_sq_isBigO_pow_succ 4 (by omega) hdiff_O

end
end Papers.arxiv_2112_01631
end
