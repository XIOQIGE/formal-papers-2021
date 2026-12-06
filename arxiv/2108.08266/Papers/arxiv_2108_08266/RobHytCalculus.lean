module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Slavkovic, Roberto Molinari,
   "Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential
   Privacy", arXiv:2108.08266 (v1), https://arxiv.org/abs/2108.08266. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08266.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Analytic, Convexity, and Asymptotic Properties of the RobHyt Loss

Establishes the derivatives, boundedness of the influence curve `ψ_k`, strict convexity,
third-order Taylor approximation `0 ≤ z^2 - ρ_k(z) ≤ |z|^3 / k`, linear sandwich bounds for small
`k`, and the asymptotic convergence `lim_{k → ∞} ρ_k(z) = z^2` (Remark 1) for the Robust
Hyperbolic Tangent (`RobHyt`) loss from Section 3.1 and Appendix A.1 of Slavkovic and Molinari
(`arXiv:2108.08266v1`).

## Main declarations

* `Papers.arxiv_2108_08266.robhytLoss_zero`,
  `Papers.arxiv_2108_08266.robhytLoss_neg`,
  `Papers.arxiv_2108_08266.robhytLoss_nonneg`: symmetry and nonnegativity of `ρ_k`.
* `Papers.arxiv_2108_08266.hasDerivAt_robhytLoss`,
  `Papers.arxiv_2108_08266.hasDerivAt_robhytPsi`,
  `Papers.arxiv_2108_08266.hasDerivAt_robhytSecondDeriv`,
  `Papers.arxiv_2108_08266.contDiff_robhytLoss`: smoothness and first three derivatives.
* `Papers.arxiv_2108_08266.abs_robhytPsi_lt`,
  `Papers.arxiv_2108_08266.robhytSecondDeriv_pos`,
  `Papers.arxiv_2108_08266.robhytSecondDeriv_le_two`,
  `Papers.arxiv_2108_08266.abs_robhytThirdDeriv_le_six`: derivative and sensitivity bounds.
* `Papers.arxiv_2108_08266.convexOn_robhytLoss`,
  `Papers.arxiv_2108_08266.strictConvexOn_robhytLoss`: convexity of `ρ_k`.
* `Papers.arxiv_2108_08266.sq_sub_robhytLoss_nonneg`,
  `Papers.arxiv_2108_08266.sq_sub_robhytLoss_le_cube`,
  `Papers.arxiv_2108_08266.robhytLoss_le_linear`,
  `Papers.arxiv_2108_08266.linear_sub_log_le_robhytLoss`: quadratic and linear error bounds.
* `Papers.arxiv_2108_08266.tendsto_robhytLoss_atTop`,
  `Papers.arxiv_2108_08266.tendsto_robhytEmpiricalRisk_atTop`,
  `Papers.arxiv_2108_08266.tendsto_robhytLoss_div_nhdsGT_zero`: large-`k` and small-`k` limits.

## Source correspondence

From `main.tex` (`arXiv:2108.08266v1`):

- Definition 1 (lines 262–275): `robhytLoss_zero`, `robhytLoss_neg`, `robhytLoss_nonneg`,
  `hasDerivAt_robhytLoss`, `abs_robhytPsi_lt`, `convexOn_robhytLoss`,
  `strictConvexOn_robhytLoss`.
- Remark 1 (lines 277–281): `tendsto_robhytLoss_atTop`, `tendsto_robhytEmpiricalRisk_atTop`.
- Appendix A.1 (lines 675–691): `hasDerivAt_robhytPsi`, `hasDerivAt_robhytSecondDeriv`,
  `abs_robhytThirdDeriv_le_six`, `sq_sub_robhytLoss_nonneg`, `sq_sub_robhytLoss_le_cube`.

## Formalization notes

In Appendix A.1 (line 687), the third derivative of `ρ_k` is written with prefactor `6 / k`
instead of the exact `-(8 / k) tanh(2z/k) sech^2(2z/k)`, and the `1 / 2!` factorial in the
second-order Taylor term is omitted in lines 675–679. Both the bound
`|ρ_k'''(z)| ≤ 6 / k` (`abs_robhytThirdDeriv_le_six`, via `|t|(1 - t^2) ≤ 3/4`) and the Taylor
remainder bound `|ρ_k(z) - z^2| ≤ |z|^3 / k` (`sq_sub_robhytLoss_le_cube`) hold verbatim.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2108_08266

/-! ### 1. Values at Zero, Symmetry, and Nonnegativity -/

/-- The RobHyt loss vanishes at `z = 0`. -/
theorem robhytLoss_zero (k : ℝ) : robhytLoss k 0 = 0 := by
  simp

/-- The RobHyt score derivative `ψ_k` vanishes at `z = 0`. -/
theorem robhytPsi_zero (k : ℝ) : robhytPsi k 0 = 0 := by
  simp

/-- The second derivative `ρ_k''` equals `2` at `z = 0`. -/
theorem robhytSecondDeriv_zero (k : ℝ) : robhytSecondDeriv k 0 = 2 := by
  simp

/-- The third derivative `ρ_k'''` vanishes at `z = 0`. -/
theorem robhytThirdDeriv_zero (k : ℝ) : robhytThirdDeriv k 0 = 0 := by
  simp

/-- Symmetry (evenness) of the RobHyt loss: `ρ_k(-z) = ρ_k(z)`. -/
theorem robhytLoss_neg (k z : ℝ) : robhytLoss k (-z) = robhytLoss k z := by
  simp

/-- Antisymmetry (oddness) of `ψ_k`: `ψ_k(-z) = -ψ_k(z)`. -/
theorem robhytPsi_neg (k z : ℝ) : robhytPsi k (-z) = -robhytPsi k z := by
  simp

/-- Nonnegativity of the RobHyt loss `ρ_k(z) ≥ 0` for all `k, z ∈ ℝ`. -/
theorem robhytLoss_nonneg (k z : ℝ) : 0 ≤ robhytLoss k z := by
  rw [robhytLoss_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))

/-! ### 2. Derivatives and Smoothness of `ρ_k` -/

/-- First derivative: `(d/dz) ρ_k(z) = ψ_k(z) = k tanh((2 / k) z)` for `k ≠ 0`. -/
theorem hasDerivAt_robhytLoss {k : ℝ} (hk : k ≠ 0) (z : ℝ) :
    HasDerivAt (robhytLoss k) (robhytPsi k z) z := by
  have hfun : robhytLoss k = fun x ↦ (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * x)) :=
    funext (robhytLoss_def k)
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / k) * x) (2 / k) z := by
    simpa using (hasDerivAt_id z).const_mul (2 / k)
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh ((2 / k) * x)))
      (Real.tanh ((2 / k) * z) * (2 / k)) z :=
    (Real.hasDerivAt_log_cosh ((2 / k) * z)).comp z hlin
  have hmul := hcomp.const_mul (k ^ 2 / 2)
  have hval : (k ^ 2 / 2) * (Real.tanh ((2 / k) * z) * (2 / k)) = robhytPsi k z := by
    rw [robhytPsi_def]
    field_simp [hk]
  rwa [hval] at hmul

/-- Differentiability of `ρ_k` for `k ≠ 0`. -/
theorem differentiable_robhytLoss {k : ℝ} (hk : k ≠ 0) : Differentiable ℝ (robhytLoss k) :=
  fun z ↦ (hasDerivAt_robhytLoss hk z).differentiableAt

/-- `deriv (robhytLoss k) z = robhytPsi k z` for `k ≠ 0`. -/
theorem deriv_robhytLoss {k : ℝ} (hk : k ≠ 0) (z : ℝ) :
    deriv (robhytLoss k) z = robhytPsi k z :=
  (hasDerivAt_robhytLoss hk z).deriv

/-- Second derivative: `(d/dz) ψ_k(z) = 2 sech^2((2 / k) z)` for `k ≠ 0`. -/
theorem hasDerivAt_robhytPsi {k : ℝ} (hk : k ≠ 0) (z : ℝ) :
    HasDerivAt (robhytPsi k) (robhytSecondDeriv k z) z := by
  have hfun : robhytPsi k = fun x ↦ k * Real.tanh ((2 / k) * x) := funext (robhytPsi_def k)
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / k) * x) (2 / k) z := by
    simpa using (hasDerivAt_id z).const_mul (2 / k)
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.tanh ((2 / k) * x))
      ((1 / Real.cosh ((2 / k) * z) ^ 2) * (2 / k)) z :=
    (Real.hasDerivAt_tanh ((2 / k) * z)).comp z hlin
  have hmul := hcomp.const_mul k
  have hval : k * ((1 / Real.cosh ((2 / k) * z) ^ 2) * (2 / k)) = robhytSecondDeriv k z := by
    rw [robhytSecondDeriv_def]
    field_simp [hk]
  rwa [hval] at hmul

/-- Differentiability of `ψ_k` for `k ≠ 0`. -/
theorem differentiable_robhytPsi {k : ℝ} (hk : k ≠ 0) : Differentiable ℝ (robhytPsi k) :=
  fun z ↦ (hasDerivAt_robhytPsi hk z).differentiableAt

/-- `deriv (robhytPsi k) z = robhytSecondDeriv k z` for `k ≠ 0`. -/
theorem deriv_robhytPsi {k : ℝ} (hk : k ≠ 0) (z : ℝ) :
    deriv (robhytPsi k) z = robhytSecondDeriv k z :=
  (hasDerivAt_robhytPsi hk z).deriv

/-- Third derivative: `(d/dz) ρ_k''(z) = -(8 / k) tanh((2 / k) z) sech^2((2 / k) z)`. -/
theorem hasDerivAt_robhytSecondDeriv (k z : ℝ) :
    HasDerivAt (robhytSecondDeriv k) (robhytThirdDeriv k z) z := by
  have hfun : robhytSecondDeriv k = fun x ↦ 2 * (Real.cosh ((2 / k) * x))⁻¹ ^ 2 :=
    funext (robhytSecondDeriv_def k)
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ (2 / k) * x) (2 / k) z := by
    simpa using (hasDerivAt_id z).const_mul (2 / k)
  have hinv : HasDerivAt (fun x : ℝ ↦ (Real.cosh ((2 / k) * x))⁻¹)
      ((-Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹) * (2 / k)) z :=
    (Real.hasDerivAt_inv_cosh ((2 / k) * z)).comp z hlin
  have hsq : HasDerivAt (fun x : ℝ ↦ (Real.cosh ((2 / k) * x))⁻¹ ^ 2)
      ((2 : ℝ) * (Real.cosh ((2 / k) * z))⁻¹ ^ (2 - 1) *
        ((-Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹) * (2 / k))) z :=
    hinv.pow 2
  have hmul := hsq.const_mul 2
  have hval : 2 * ((2 : ℝ) * (Real.cosh ((2 / k) * z))⁻¹ ^ (2 - 1) *
      ((-Real.tanh ((2 / k) * z) * (Real.cosh ((2 / k) * z))⁻¹) * (2 / k))) =
      robhytThirdDeriv k z := by
    rw [robhytThirdDeriv_def]
    ring
  rwa [hval] at hmul

/-- Differentiability of `ρ_k''`. -/
theorem differentiable_robhytSecondDeriv (k : ℝ) : Differentiable ℝ (robhytSecondDeriv k) :=
  fun z ↦ (hasDerivAt_robhytSecondDeriv k z).differentiableAt

/-- `deriv (robhytSecondDeriv k) z = robhytThirdDeriv k z`. -/
theorem deriv_robhytSecondDeriv (k z : ℝ) :
    deriv (robhytSecondDeriv k) z = robhytThirdDeriv k z :=
  (hasDerivAt_robhytSecondDeriv k z).deriv

/-- `ρ_k` is `C^∞` smooth on `ℝ` for every `k : ℝ`. -/
theorem contDiff_robhytLoss (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (robhytLoss k) := by
  have hfun : robhytLoss k = fun x ↦ (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * x)) :=
    funext (robhytLoss_def k)
  rw [hfun]
  have hcosh : ContDiff ℝ n (fun x : ℝ ↦ Real.cosh ((2 / k) * x)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (hcosh.log fun x ↦ (Real.cosh_pos _).ne')

/-! ### 3. Derivative Bounds and Convexity -/

private theorem abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  have hmem : Real.tanh u ∈ Ioo (-1 : ℝ) 1 := Real.tanh_bijOn.mapsTo (Set.mem_univ u)
  exact abs_lt.mpr hmem

private theorem abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 :=
  (abs_tanh_lt_one u).le

private theorem inv_cosh_sq_pos (u : ℝ) : 0 < (Real.cosh u)⁻¹ ^ 2 :=
  sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos u))

private theorem inv_cosh_sq_le_one (u : ℝ) : (Real.cosh u)⁻¹ ^ 2 ≤ 1 := by
  have h1 : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
  have h0 : 0 ≤ (Real.cosh u)⁻¹ := inv_nonneg.mpr (Real.cosh_pos u).le
  nlinarith

/-- Strict bound `|ψ_k(z)| < k` for `k > 0` (bounding the influence function of RobHyt
M-estimators). -/
theorem abs_robhytPsi_lt {k : ℝ} (hk : 0 < k) (z : ℝ) : |robhytPsi k z| < k := by
  rw [robhytPsi_def, abs_mul, abs_of_pos hk]
  calc
    k * |Real.tanh ((2 / k) * z)| < k * 1 :=
      mul_lt_mul_of_pos_left (abs_tanh_lt_one _) hk
    _ = k := mul_one k

/-- Non-strict bound `|ψ_k(z)| ≤ k` for `k ≥ 0`. -/
theorem abs_robhytPsi_le {k : ℝ} (hk : 0 ≤ k) (z : ℝ) : |robhytPsi k z| ≤ k := by
  rw [robhytPsi_def, abs_mul, abs_of_nonneg hk]
  calc
    k * |Real.tanh ((2 / k) * z)| ≤ k * 1 :=
      mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hk
    _ = k := mul_one k

/-- Strict positivity of `ρ_k''(z)` for all `k, z ∈ ℝ`. -/
theorem robhytSecondDeriv_pos (k z : ℝ) : 0 < robhytSecondDeriv k z := by
  rw [robhytSecondDeriv_def]
  exact mul_pos zero_lt_two (inv_cosh_sq_pos _)

/-- Uniform upper bound `ρ_k''(z) ≤ 2` for all `k, z ∈ ℝ`. -/
theorem robhytSecondDeriv_le_two (k z : ℝ) : robhytSecondDeriv k z ≤ 2 := by
  rw [robhytSecondDeriv_def]
  nlinarith [inv_cosh_sq_le_one ((2 / k) * z)]

/-- Bound `|ρ_k'''(z)| ≤ 6 / k` for `k > 0` (using `|t|(1 - t^2) ≤ 3/4` for `|t| ≤ 1`). -/
theorem abs_robhytThirdDeriv_le_six {k : ℝ} (hk : 0 < k) (z : ℝ) :
    |robhytThirdDeriv k z| ≤ 6 / k := by
  set u := (2 / k) * z
  set t := Real.tanh u
  have ht1 : |t| ≤ 1 := abs_tanh_le_one u
  have hsech : (Real.cosh u)⁻¹ ^ 2 = 1 - t ^ 2 := by
    have h := Real.one_sub_tanh_sq u
    rw [one_div, ← inv_pow] at h
    exact h.symm
  have hpoly : |t| * (1 - t ^ 2) ≤ 3 / 4 := by
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    have hsq : 0 ≤ (|t| - 1 / 2) ^ 2 * (|t| + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith [abs_nonneg t])
    nlinarith
  rw [robhytThirdDeriv_def, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 / k),
    abs_of_nonneg (sq_nonneg (Real.cosh u)⁻¹), hsech]
  calc
    (8 / k) * |t| * (1 - t ^ 2) = (8 / k) * (|t| * (1 - t ^ 2)) := by ring
    _ ≤ (8 / k) * (3 / 4) := mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 6 / k := by ring

/-- Bound `|ρ_k'''(z)| ≤ 8 / k` for `k > 0`. -/
theorem abs_robhytThirdDeriv_le_eight {k : ℝ} (hk : 0 < k) (z : ℝ) :
    |robhytThirdDeriv k z| ≤ 8 / k :=
  (abs_robhytThirdDeriv_le_six hk z).trans
    (div_le_div_of_nonneg_right (by norm_num) hk.le)

/-- `ψ_k` is strictly increasing on `ℝ` for every `k > 0`. -/
theorem strictMono_robhytPsi {k : ℝ} (hk : 0 < k) : StrictMono (robhytPsi k) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [deriv_robhytPsi hk.ne']
  exact robhytSecondDeriv_pos k z

/-- `ψ_k` is monotone on `ℝ` for every `k > 0`. -/
theorem monotone_robhytPsi {k : ℝ} (hk : 0 < k) : Monotone (robhytPsi k) :=
  (strictMono_robhytPsi hk).monotone

/-- Convexity of the RobHyt loss `ρ_k` on `ℝ` for every `k > 0`. -/
theorem convexOn_robhytLoss {k : ℝ} (hk : 0 < k) : ConvexOn ℝ Set.univ (robhytLoss k) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (differentiable_robhytLoss hk.ne').continuous.continuousOn
    (differentiable_robhytLoss hk.ne').differentiableOn ?_
  have hderiv : deriv (robhytLoss k) = robhytPsi k := funext (deriv_robhytLoss hk.ne')
  rw [hderiv]
  exact (monotone_robhytPsi hk).monotoneOn _

/-- Strict convexity of the RobHyt loss `ρ_k` on `ℝ` for every `k > 0`. -/
theorem strictConvexOn_robhytLoss {k : ℝ} (hk : 0 < k) :
    StrictConvexOn ℝ Set.univ (robhytLoss k) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (differentiable_robhytLoss hk.ne').continuous.continuousOn ?_
  have hderiv : deriv (robhytLoss k) = robhytPsi k := funext (deriv_robhytLoss hk.ne')
  rw [hderiv]
  exact (strictMono_robhytPsi hk).strictMonoOn _

/-! ### 4. Quadratic Taylor Remainder and Linear Sandwich Inequalities -/

private theorem hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun y ↦ c * y) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  have h := (hasDerivAt_id x).pow 2
  have hval : (2 : ℝ) * id x ^ (2 - 1) * 1 = 2 * x := by norm_num
  exact hval ▸ h

private theorem hasDerivAt_cube (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
  have h := (hasDerivAt_id x).pow 3
  have hval : (3 : ℝ) * id x ^ (3 - 1) * 1 = 3 * x ^ 2 := by norm_num
  exact hval ▸ h

private theorem sq_sub_robhytLoss_nonneg_of_nonneg {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z ^ 2 - robhytLoss k z := by
  let g1 : ℝ → ℝ := fun x ↦ 2 * x - robhytPsi k x
  have hg1_diff : Differentiable ℝ g1 :=
    (differentiable_const 2 |>.mul differentiable_id).sub (differentiable_robhytPsi hk.ne')
  have hg1_mono : Monotone g1 := by
    apply monotone_of_deriv_nonneg hg1_diff
    intro x
    have hd : HasDerivAt g1 (2 - robhytSecondDeriv k x) x :=
      (hasDerivAt_const_mul_id 2 x).sub (hasDerivAt_robhytPsi hk.ne' x)
    rw [hd.deriv]
    linarith [robhytSecondDeriv_le_two k x]
  let g0 : ℝ → ℝ := fun x ↦ x ^ 2 - robhytLoss k x
  have hg0_diff : Differentiable ℝ g0 :=
    (differentiable_id.pow 2).sub (differentiable_robhytLoss hk.ne')
  have hg0_mono : MonotoneOn g0 (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hg0_diff.continuous.continuousOn hg0_diff.differentiableOn
    intro x hx
    have hd : HasDerivAt g0 (g1 x) x :=
      (hasDerivAt_sq x).sub (hasDerivAt_robhytLoss hk.ne' x)
    rw [hd.deriv]
    have hx' : 0 ≤ x := interior_subset hx
    have h0 := hg1_mono hx'
    simpa [g1] using h0
  have h := hg0_mono (by simp : (0 : ℝ) ∈ Ici 0) hz hz
  simpa [g0] using h

/-- Nonnegativity of `z^2 - ρ_k(z)` for all `k > 0` and `z ∈ ℝ`. -/
theorem sq_sub_robhytLoss_nonneg {k : ℝ} (hk : 0 < k) (z : ℝ) : 0 ≤ z ^ 2 - robhytLoss k z := by
  rcases le_total 0 z with hz | hz
  · exact sq_sub_robhytLoss_nonneg_of_nonneg hk hz
  · have h := sq_sub_robhytLoss_nonneg_of_nonneg hk (neg_nonneg.mpr hz)
    simpa [neg_sq, robhytLoss_neg] using h

/-- Quadratic upper bound `ρ_k(z) ≤ z^2` for all `k > 0` and `z ∈ ℝ`. -/
theorem robhytLoss_le_sq {k : ℝ} (hk : 0 < k) (z : ℝ) : robhytLoss k z ≤ z ^ 2 := by
  linarith [sq_sub_robhytLoss_nonneg hk z]

private theorem sq_sub_robhytLoss_le_cube_of_nonneg {k : ℝ} (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 - robhytLoss k z ≤ z ^ 3 / k := by
  let h2 : ℝ → ℝ := fun x ↦ (6 / k) * x - (2 - robhytSecondDeriv k x)
  have hh2_diff : Differentiable ℝ h2 :=
    (differentiable_const (6 / k) |>.mul differentiable_id).sub
      ((differentiable_const 2).sub (differentiable_robhytSecondDeriv k))
  have hh2_mono : MonotoneOn h2 (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hh2_diff.continuous.continuousOn hh2_diff.differentiableOn
    intro x _
    have hd : HasDerivAt h2 ((6 / k) - (0 - robhytThirdDeriv k x)) x :=
      (hasDerivAt_const_mul_id (6 / k) x).sub
        ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_robhytSecondDeriv k x))
    rw [hd.deriv]
    linarith [(abs_le.mp (abs_robhytThirdDeriv_le_six hk x)).1]
  let h1 : ℝ → ℝ := fun x ↦ (3 / k) * x ^ 2 - (2 * x - robhytPsi k x)
  have hh1_diff : Differentiable ℝ h1 :=
    (differentiable_const (3 / k) |>.mul (differentiable_id.pow 2)).sub
      ((differentiable_const 2 |>.mul differentiable_id).sub (differentiable_robhytPsi hk.ne'))
  have hh1_mono : MonotoneOn h1 (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hh1_diff.continuous.continuousOn hh1_diff.differentiableOn
    intro x hx
    have hd0 : HasDerivAt h1 ((3 / k) * (2 * x) - (2 - robhytSecondDeriv k x)) x :=
      ((hasDerivAt_sq x).const_mul (3 / k)).sub
        ((hasDerivAt_const_mul_id 2 x).sub (hasDerivAt_robhytPsi hk.ne' x))
    rw [hd0.deriv]
    have hx' : 0 ≤ x := interior_subset hx
    have h0 := hh2_mono (by simp : (0 : ℝ) ∈ Ici 0) hx' hx'
    simp only [h2, mul_zero, robhytSecondDeriv_zero, sub_self] at h0
    linarith [show (3 / k) * (2 * x) = (6 / k) * x by ring]
  let h0 : ℝ → ℝ := fun x ↦ (1 / k) * x ^ 3 - (x ^ 2 - robhytLoss k x)
  have hh0_diff : Differentiable ℝ h0 :=
    (differentiable_const (1 / k) |>.mul (differentiable_id.pow 3)).sub
      ((differentiable_id.pow 2).sub (differentiable_robhytLoss hk.ne'))
  have hh0_mono : MonotoneOn h0 (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hh0_diff.continuous.continuousOn hh0_diff.differentiableOn
    intro x hx
    have hd0 : HasDerivAt h0 ((1 / k) * (3 * x ^ 2) - (2 * x - robhytPsi k x)) x :=
      ((hasDerivAt_cube x).const_mul (1 / k)).sub
        ((hasDerivAt_sq x).sub (hasDerivAt_robhytLoss hk.ne' x))
    rw [hd0.deriv]
    have hx' : 0 ≤ x := interior_subset hx
    have h1x := hh1_mono (by simp : (0 : ℝ) ∈ Ici 0) hx' hx'
    simp only [h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      robhytPsi_zero, sub_self] at h1x
    linarith [show (1 / k) * (3 * x ^ 2) = (3 / k) * x ^ 2 by ring]
  have hz0 := hh0_mono (by simp : (0 : ℝ) ∈ Ici 0) hz hz
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    robhytLoss_zero, sub_self] at hz0
  linarith [show (1 / k) * z ^ 3 = z ^ 3 / k by ring]

/-- Third-order Taylor approximation bound `z^2 - ρ_k(z) ≤ |z|^3 / k` for all `k > 0`
and `z ∈ ℝ` (Appendix A.1). -/
theorem sq_sub_robhytLoss_le_cube {k : ℝ} (hk : 0 < k) (z : ℝ) :
    z ^ 2 - robhytLoss k z ≤ |z| ^ 3 / k := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact sq_sub_robhytLoss_le_cube_of_nonneg hk hz
  · rw [abs_of_nonpos hz]
    have h := sq_sub_robhytLoss_le_cube_of_nonneg hk (neg_nonneg.mpr hz)
    simpa [neg_sq, robhytLoss_neg] using h

private theorem cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

/-- Linear upper bound `ρ_k(z) ≤ k * |z|` for all `k > 0` and `z ∈ ℝ`. -/
theorem robhytLoss_le_linear {k : ℝ} (hk : 0 < k) (z : ℝ) : robhytLoss k z ≤ k * |z| := by
  have hlog : Real.log (Real.cosh ((2 / k) * z)) ≤ |(2 / k) * z| := by
    calc
      Real.log (Real.cosh ((2 / k) * z)) ≤ Real.log (Real.exp |(2 / k) * z|) :=
        Real.log_le_log (Real.cosh_pos _) (cosh_le_exp_abs _)
      _ = |(2 / k) * z| := Real.log_exp _
  rw [robhytLoss_def, abs_mul, abs_of_pos (by positivity : 0 < 2 / k)] at *
  calc
    (k ^ 2 / 2) * Real.log (Real.cosh ((2 / k) * z))
        ≤ (k ^ 2 / 2) * ((2 / k) * |z|) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = k * |z| := by field_simp [hk.ne']

/-- Linear lower bound `k * |z| - (k^2 / 2) * log 2 ≤ ρ_k(z)` for all `k > 0` and `z ∈ ℝ`. -/
theorem linear_sub_log_le_robhytLoss {k : ℝ} (hk : 0 < k) (z : ℝ) :
    k * |z| - (k ^ 2 / 2) * Real.log 2 ≤ robhytLoss k z := by
  have hlow := Real.abs_sub_log_two_le_log_cosh ((2 / k) * z)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / k)] at hlow
  rw [robhytLoss_def]
  have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ k ^ 2 / 2)
  have heq : (k ^ 2 / 2) * ((2 / k) * |z| - Real.log 2) = k * |z| - (k ^ 2 / 2) * Real.log 2 := by
    field_simp [hk.ne']
  linarith

/-! ### 5. Asymptotic Limits (`k → ∞` and `k → 0⁺`) -/

/-- Remark 1: `lim_{k → ∞} ρ_k(z) = z^2` for every `z ∈ ℝ`. -/
theorem tendsto_robhytLoss_atTop (z : ℝ) :
    Tendsto (fun k : ℝ ↦ robhytLoss k z) atTop (𝓝 (z ^ 2)) := by
  have hzero : Tendsto (fun k : ℝ ↦ |z| ^ 3 / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun k : ℝ ↦ z ^ 2 - robhytLoss k z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact sq_sub_robhytLoss_nonneg hk z
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact sq_sub_robhytLoss_le_cube hk z
  have hlim : Tendsto (fun k : ℝ ↦ z ^ 2 - (z ^ 2 - robhytLoss k z)) atTop (𝓝 (z ^ 2 - 0)) :=
    tendsto_const_nhds.sub hsub
  simpa only [sub_sub_cancel, sub_zero] using hlim

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k : ℝ ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-sample convergence of the RobHyt empirical risk to the `L_2` empirical risk as
`k → ∞`. -/
theorem tendsto_robhytEmpiricalRisk_atTop {n : ℕ} {Θ 𝒟 : Type*}
    (s : Θ → 𝒟 → ℝ) (d : Fin n → 𝒟) (θ : Θ) :
    Tendsto (fun k : ℝ ↦ robhytEmpiricalRisk k s d θ) atTop (𝓝 (l2EmpiricalRisk s d θ)) := by
  simp only [robhytEmpiricalRisk_apply, l2EmpiricalRisk_apply]
  refine tendsto_const_nhds.mul ?_
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦ tendsto_robhytLoss_atTop (s θ (d i))

/-- Small-`k` rescaled limit: `lim_{k → 0⁺} ρ_k(z) / k = |z|` for every `z ∈ ℝ`. -/
theorem tendsto_robhytLoss_div_nhdsGT_zero (z : ℝ) :
    Tendsto (fun k : ℝ ↦ robhytLoss k z / k) (𝓝[>] 0) (𝓝 |z|) := by
  have hlow : Tendsto (fun k : ℝ ↦ |z| - (k / 2) * Real.log 2) (𝓝[>] 0) (𝓝 |z|) := by
    have hcont : Continuous (fun k : ℝ ↦ |z| - (k / 2) * Real.log 2) := by fun_prop
    have h0 := hcont.tendsto (0 : ℝ)
    simp only [zero_div, zero_mul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have h := linear_sub_log_le_robhytLoss hk z
    have hdiv := div_le_div_of_nonneg_right h hk.le
    have heq : (k * |z| - (k ^ 2 / 2) * Real.log 2) / k = |z| - (k / 2) * Real.log 2 := by
      field_simp [hk.ne']
    linarith
  · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have h := robhytLoss_le_linear hk z
    have hdiv := div_le_div_of_nonneg_right h hk.le
    have heq : (k * |z|) / k = |z| := by field_simp [hk.ne']
    linarith

end Papers.arxiv_2108_08266
