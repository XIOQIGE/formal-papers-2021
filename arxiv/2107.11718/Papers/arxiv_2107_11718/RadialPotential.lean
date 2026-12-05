module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2107_11718.RadialPotentialHolder
public import Papers.arxiv_2107_11718.ShellDisintegration
public import Papers.arxiv_2107_11718.SphericalIntegralsPositivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Third-Derivative Positivity and Inflection-Point Geometry of Radial Potentials

Formalizes the main regularity, third-derivative positivity, and single-inflection-point results
of Cameron Davies, Tongseok Lim, and Robert J. McCann (`main.tex`,
Theorem `\ref{T:main}`, `\eqref{range}`, `\eqref{f3}`, and the spherical-shell scaling identity
from the proof of Corollary `\ref{C:abc}`).

## Main declarations

* Spherical-shell scaling and unit-shell third derivative:
  `Papers.«arxiv-2107.11718».radialProfile_sphericalShell_eq`,
  `Papers.«arxiv-2107.11718».unitShellThirdDeriv`,
  `Papers.«arxiv-2107.11718».radialProfile_sphericalShell_one_contDiff_three`,
  `Papers.«arxiv-2107.11718».iteratedDeriv_three_radialProfile_sphericalShell_one`,
  `Papers.«arxiv-2107.11718».radialProfile_sphericalShell_contDiff_three_of_pos`,
  `Papers.«arxiv-2107.11718».iteratedDeriv_three_radialProfile_sphericalShell_of_pos`.
* General `C^3` regularity away from `0` and strict third-derivative positivity on `(0, ∞)`:
  `Papers.«arxiv-2107.11718».contDiffOn_three_radialProfile_ne_zero`,
  `Papers.«arxiv-2107.11718».contDiffOn_three_radialProfile_Ioi`,
  `Papers.«arxiv-2107.11718».iteratedDeriv_three_radialProfile_pos`.
* Single inflection point, convexity, and unique positive critical radius:
  `Papers.«arxiv-2107.11718».iteratedDeriv_two_radialProfile_strictMonoOn_Ici_zero`,
  `Papers.«arxiv-2107.11718».tendsto_iteratedDeriv_two_radialProfile_atTop`,
  `Papers.«arxiv-2107.11718».deriv_radialProfile_zero_at_zero`,
  `Papers.«arxiv-2107.11718».tendsto_deriv_radialProfile_atTop`,
  `Papers.«arxiv-2107.11718».exists_inflectionRadius_radialProfile`,
  `Papers.«arxiv-2107.11718».strictConvexOn_univ_radialProfile_of_deriv2_nonneg`,
  `Papers.«arxiv-2107.11718».exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg`.
* Non-vacuity witnesses on `Fin 2`:
  `Papers.«arxiv-2107.11718».radialProfile_sphericalShell_one_fin_two_witness`,
  `Papers.«arxiv-2107.11718».radialProfile_dirac_zero_fin_two_witness`.

## Source correspondence

* `main.tex`: Theorem `\ref{T:main}`, `\eqref{range}`,
  `\eqref{f3}`, lines 598–616, 836–900, 916–925.

## Formalization notes

* In `main.tex:918`, the spherical-shell scaling formula omits the
  factor `1 / 2` in front of `(R^\alpha - R^2)((r / R)^2 + 1)` (stemming from `W_2(x) = |x|^2 / 2`);
  `radialProfile_sphericalShell_eq` proves the exact identity with `(1 / 2)`.
* At odd integers `\alpha \in {3, 5, ...}`, `f_\mu` fails to be `C^{\lfloor \alpha \rfloor}` at `0`
  for `\mu = \delta_0` (proved in `RadialPotentialHolder.lean`), while
  `f_\mu \in C^3(\mathbb{R} \setminus \{0\})` holds unconditionally for all `(n, \alpha, \beta)`
  in `InMainRange`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Spherical shell radial profile scaling -/

section ShellScaling

private lemma norm_sub_smul_eq_mul_of_pos {n : ℕ} {R : ℝ} (hR : 0 < R)
    (e u : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ‖r • e - R • u‖ = R * ‖(r / R) • e - u‖ := by
  have hvec : r • e - R • u = R • ((r / R) • e - u) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ r hR.ne']
  rw [hvec, norm_smul, Real.norm_of_nonneg hR.le]

/-- Exact scaling relation expressing the radial profile of `sphericalShell n R` (`R > 0`) in
terms of the unit spherical shell `sphericalShell n 1`. -/
theorem radialProfile_sphericalShell_eq {n : ℕ} [NeZero n] {α R : ℝ} (hα : 2 < α) (hR : 0 < R)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    radialProfile α 2 (sphericalShell n R) e r =
      R ^ α * radialProfile α 2 (sphericalShell n 1) e (r / R) +
        (1 / 2) * (R ^ α - R ^ 2) * ((r / R) ^ 2 + 1) := by
  have hα0 : 0 ≤ α := by linarith
  have hcR := hasCompactSupportMeasure_sphericalShell n R
  have hc1 := hasCompactSupportMeasure_sphericalShell n 1
  have hcentR : ∫ y, y ∂sphericalShell n R = 0 := (isCentered_sphericalShell n R).integral_eq_zero
  have hcent1 : ∫ y, y ∂sphericalShell n 1 = 0 := (isCentered_sphericalShell n 1).integral_eq_zero
  have hnsqR : ∫ y, ‖y‖ ^ 2 ∂sphericalShell n R = R ^ 2 := by
    rw [integral_sphericalShell_of_continuous R (by fun_prop)]
    simp [norm_smul, Real.norm_of_nonneg hR.le, probReal_univ]
  have hnsq1 : ∫ y, ‖y‖ ^ 2 ∂sphericalShell n 1 = 1 := by
    rw [integral_sphericalShell_of_continuous 1 (by fun_prop)]
    simp [probReal_univ]
  have hintR : ∫ y, ‖r • e - y‖ ^ α ∂sphericalShell n R =
      R ^ α * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(r / R) • e - (u : EuclideanSpace ℝ (Fin n))‖ ^ α
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [integral_sphericalShell_of_continuous R (by fun_prop)]
    have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • e - R • (u : EuclideanSpace ℝ (Fin n))‖ ^ α =
          R ^ α * ‖(r / R) • e - (u : EuclideanSpace ℝ (Fin n))‖ ^ α := fun u ↦ by
      rw [norm_sub_smul_eq_mul_of_pos hR, Real.mul_rpow hR.le (norm_nonneg _)]
    simp_rw [hpt, integral_const_mul]
  have hint1 : ∫ y, ‖(r / R) • e - y‖ ^ α ∂sphericalShell n 1 =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(r / R) • e - (u : EuclideanSpace ℝ (Fin n))‖ ^ α
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [integral_sphericalShell_of_continuous 1 (by fun_prop)]
    simp
  rw [radialProfile_two_eq hα0 hcR e he r, radialProfile_two_eq hα0 hc1 e he (r / R),
    hcentR, hcent1, hnsqR, hnsq1, hintR, hint1]
  simp only [inner_zero_left, mul_zero, add_zero]
  field_simp [hR.ne']
  ring

private lemma contDiff_comp_div_const {m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) (R : ℝ) :
    ContDiff ℝ m (fun r ↦ f (r / R)) := by
  have hlin : ContDiff ℝ m (fun r : ℝ ↦ r * R⁻¹) := contDiff_id.mul contDiff_const
  simpa [Function.comp_def, div_eq_mul_inv] using hf.comp hlin

private lemma iteratedDeriv_three_comp_div_const {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (R : ℝ)
    (r : ℝ) : iteratedDeriv 3 (fun x ↦ f (x / R)) r = R⁻¹ ^ 3 * iteratedDeriv 3 f (r / R) := by
  have heq : (fun x : ℝ ↦ f (x / R)) = fun x ↦ f (R⁻¹ * x) := by
    ext x; rw [div_eq_mul_inv, mul_comm]
  have h := congr_fun (iteratedDeriv_comp_const_mul (n := 3) (by exact_mod_cast hf) R⁻¹) r
  rw [heq]; simpa [div_eq_mul_inv, mul_comm R⁻¹ r] using h

private lemma iteratedDeriv_three_quad_div_const (c R r : ℝ) :
    iteratedDeriv 3 (fun x : ℝ ↦ c * ((x / R) ^ 2 + 1)) r = 0 := by
  have heq : (fun x : ℝ ↦ c * ((x / R) ^ 2 + 1)) = fun x ↦ (c * R⁻¹ ^ 2) * x ^ 2 + c := by
    ext x; ring
  rw [heq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_pow 2 3, iteratedDeriv_const, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
  simp

end ShellScaling

/-! ### Section 2: Unit spherical shell `C^3` regularity and third derivative formula -/

section UnitShell

/-- Linear combination of `sphIntG` and `sphIntCapG` representing the third radial derivative of
the unit spherical shell potential for `n ≥ 2`. -/
def unitShellThirdDeriv (n : ℕ) [NeZero n] (α r : ℝ) : ℝ :=
  (α - 2) * ((α - 1) * sphIntG n α r + (4 - α) * sphIntCapG n α r)

/-- Definitional unfolding of `unitShellThirdDeriv`. -/
theorem unitShellThirdDeriv_def (n : ℕ) [NeZero n] (α r : ℝ) :
    unitShellThirdDeriv n α r =
      (α - 2) * ((α - 1) * sphIntG n α r + (4 - α) * sphIntCapG n α r) := by
  rw [unitShellThirdDeriv]

/-- Continuity of `unitShellThirdDeriv n α` on `ℝ` for `n ≥ 2` and `α > 2`. -/
theorem continuous_unitShellThirdDeriv {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : 2 < α) :
    Continuous (unitShellThirdDeriv n α) :=
  continuous_const.mul ((continuous_const.mul (continuous_sphIntG hn hα)).add
    (continuous_const.mul (continuous_sphIntCapG hn hα)))

/-- Strict positivity of `unitShellThirdDeriv n α r` for `n ≥ 2`, `2 < α < 4`, and `r > 0`. -/
theorem unitShellThirdDeriv_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r : ℝ} (hα2 : 2 < α)
    (hα4 : α < 4) (hr : 0 < r) : 0 < unitShellThirdDeriv n α r := by
  rw [unitShellThirdDeriv_def]
  exact mul_pos (by linarith) (add_pos
    (mul_pos (by linarith) (sphIntG_pos hn hα2 hr))
    (mul_pos (by linarith) (sphIntCapG_pos hn hα2 hr)))

private def unitShellIntegrand2 {n : ℕ} [NeZero n] (α r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (α - 2) * (r - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 *
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4) +
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 2)

private def unitShellIntegrand3 {n : ℕ} [NeZero n] (α r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (α - 2) * ((α - 1) * ((r - (y : EuclideanSpace ℝ (Fin n)) 0) *
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)) +
    (4 - α) * (‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
      (α - 6) * (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
      (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)))

private lemma norm_single_zero_unit {n : ℕ} [NeZero n] :
    ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma norm_sub_single_sq_unit {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 +
        (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) := by
  have hin : ⟪(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
      (y : EuclideanSpace ℝ (Fin n))⟫ = (y : EuclideanSpace ℝ (Fin n)) 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_single_zero_unit,
    one_pow, mul_one, inner_smul_left, hin, norm_eq_of_mem_sphere y, one_pow]
  simp only [starRingEnd_apply, star_trivial]; ring

private lemma norm_sub_single_pos_of_coord_lt_one {n : ℕ} [NeZero n] (r : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  have hsq :
      0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
    rw [norm_sub_single_sq_unit]
    nlinarith [abs_lt.mp hy, sq_nonneg (r - (y : EuclideanSpace ℝ (Fin n)) 0)]
  exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at hsq)

private lemma hasDerivAt_norm_sub_single_rpow {n : ℕ} [NeZero n] (p r : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    HasDerivAt
      (fun x : ℝ ↦
        ‖x • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ p)
      (p * (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (p - 2))
      r := by
  let y₀ : ℝ := (y : EuclideanSpace ℝ (Fin n)) 0
  let c : ℝ := 1 - y₀ ^ 2
  have hc_pos : 0 < c := by dsimp [c, y₀]; nlinarith [abs_lt.mp hy]
  have heq : (fun x : ℝ ↦
      ‖x • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ p) =
      fun x : ℝ ↦ ((x - y₀) ^ 2 + c) ^ (p / 2) := by
    ext x; conv_lhs => rw [show p = (2 : ℝ) * (p / 2) by ring]
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, norm_sub_single_sq_unit]
  have hbase : HasDerivAt (fun x : ℝ ↦ (x - y₀) ^ 2 + c) (2 * (r - y₀)) r := by
    simpa using (((hasDerivAt_id r).sub_const y₀).pow 2).add_const c
  have hpos_r : 0 < (r - y₀) ^ 2 + c := by positivity
  rw [heq]; refine (hbase.rpow_const (p := p / 2) (Or.inl hpos_r.ne')).congr_deriv ?_
  have hd_eq :
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (p - 2) =
        ((r - y₀) ^ 2 + c) ^ (p / 2 - 1) := by
    conv_lhs => rw [show p - 2 = (2 : ℝ) * (p / 2 - 1) by ring]
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, norm_sub_single_sq_unit]
  rw [hd_eq]; ring

private lemma hasDerivAt_unitShellIntegrand2 {n : ℕ} [NeZero n] (α r : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    HasDerivAt (fun x ↦ unitShellIntegrand2 α x y) (unitShellIntegrand3 α r y) r := by
  let y₀ : ℝ := (y : EuclideanSpace ℝ (Fin n)) 0
  let d : ℝ := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
  have hd_pos : 0 < d := norm_sub_single_pos_of_coord_lt_one r hy
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - y₀) ^ 2) (2 * (r - y₀)) r := by
    simpa using (((hasDerivAt_id r).sub_const y₀).pow 2).add_const 0
  have hd4 := hasDerivAt_norm_sub_single_rpow (α - 4) r hy
  have hd2 := hasDerivAt_norm_sub_single_rpow (α - 2) r hy
  refine (((hsq.const_mul (α - 2)).mul hd4).add hd2).congr_deriv ?_
  have hd4_eq : d ^ (α - 4) = d ^ 2 * d ^ (α - 6) := by
    conv_lhs => rw [show α - 4 = (2 : ℝ) + (α - 6) by ring]
    rw [Real.rpow_add hd_pos, Real.rpow_two]
  have ht2 : (r - y₀) ^ 2 = d ^ 2 - (1 - y₀ ^ 2) := by
    have h := norm_sub_single_sq_unit r y; dsimp [d, y₀]; linarith
  dsimp only [unitShellIntegrand3, y₀, d]
  calc (α - 2) * (2 * (r - y₀)) * d ^ (α - 4) +
        (α - 2) * (r - y₀) ^ 2 * ((α - 4) * (r - y₀) * d ^ (α - 4 - 2)) +
        (α - 2) * (r - y₀) * d ^ (α - 2 - 2)
      = (α - 2) * (3 * (r - y₀) * d ^ (α - 4) +
          (α - 4) * (r - y₀) ^ 2 * (r - y₀) * d ^ (α - 6)) := by
          rw [show α - 4 - 2 = α - 6 by ring, show α - 2 - 2 = α - 4 by ring]; ring
    _ = (α - 2) * (3 * (r - y₀) * (d ^ 2 * d ^ (α - 6)) +
          (α - 4) * (d ^ 2 - (1 - y₀ ^ 2)) * (r - y₀) * d ^ (α - 6)) := by rw [hd4_eq, ht2]
    _ = (α - 2) * ((α - 1) * ((r - y₀) * (d ^ 2 * d ^ (α - 6))) +
          (4 - α) * (d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2))) := by ring
    _ = (α - 2) * ((α - 1) * ((r - y₀) * d ^ (α - 4)) +
          (4 - α) * (d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2))) := by rw [← hd4_eq]

private lemma abs_unitShellIntegrand3_le {n : ℕ} [NeZero n] {α r₀ r : ℝ} (hr : r ∈ ball r₀ 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    ‖unitShellIntegrand3 α r y‖ ≤ |α - 2| * (|α - 1| + |4 - α|) *
      (if α ≤ 3 then (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2)
       else (|r₀| + 2) ^ (α - 3)) := by
  let y₀ : ℝ := (y : EuclideanSpace ℝ (Fin n)) 0
  let d : ℝ := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
  have hd_pos : 0 < d := norm_sub_single_pos_of_coord_lt_one r hy
  have hy0_le : |y₀| ≤ 1 := by
    simpa [y₀, Real.norm_eq_abs, norm_eq_of_mem_sphere y] using
      PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) (0 : Fin n)
  have h1y_nn : 0 ≤ 1 - y₀ ^ 2 := by nlinarith [abs_le.mp hy0_le]
  have habs_sub : |r - y₀| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hd_pos.le]
    exact Real.sqrt_le_sqrt (by rw [norm_sub_single_sq_unit]; linarith)
  have h1y_le : 1 - y₀ ^ 2 ≤ d ^ 2 := by
    rw [norm_sub_single_sq_unit]; linarith [sq_nonneg (r - y₀)]
  have hb1 : |(r - y₀) * d ^ (α - 4)| ≤ d ^ (α - 3) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
    calc |r - y₀| * d ^ (α - 4) ≤ d * d ^ (α - 4) :=
          mul_le_mul_of_nonneg_right habs_sub (Real.rpow_nonneg hd_pos.le _)
      _ = d ^ (1 : ℝ) * d ^ (α - 4) := by rw [Real.rpow_one]
      _ = d ^ (α - 3) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hb2 : |d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2)| ≤ d ^ (α - 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _), abs_of_nonneg h1y_nn]
    calc d ^ (α - 6) * |r - y₀| * (1 - y₀ ^ 2) ≤ d ^ (α - 6) * d * d ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs_sub (Real.rpow_nonneg hd_pos.le _))
            h1y_le h1y_nn (by positivity)
      _ = d ^ (α - 6) * d ^ (1 : ℝ) * d ^ (2 : ℝ) := by rw [Real.rpow_one, Real.rpow_two]
      _ = d ^ (α - 3) := by
          rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos, show α - 6 + 1 + 2 = α - 3 by ring]
  have hd3_le : d ^ (α - 3) ≤
      if α ≤ 3 then (1 - y₀ ^ 2) ^ ((α - 3) / 2) else (|r₀| + 2) ^ (α - 3) := by
    have hpos_sq : 0 < 1 - y₀ ^ 2 := by dsimp [y₀]; nlinarith [abs_lt.mp hy]
    split_ifs with hα3
    · have hsq_le : √(1 - y₀ ^ 2) ≤ d := by
        rw [← Real.sqrt_sq hd_pos.le]; exact Real.sqrt_le_sqrt h1y_le
      have hle :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hpos_sq) hsq_le (sub_nonpos.mpr hα3)
      rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos_sq.le,
        show (1 / 2 : ℝ) * (α - 3) = (α - 3) / 2 by ring] at hle
    · have hdist : |r - r₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hr
      have hr_abs : |r| + 1 ≤ |r₀| + 2 := by
        have htri := abs_add_le (r - r₀) r₀; rw [sub_add_cancel] at htri; linarith
      have hd_le : d ≤ |r| + 1 := (norm_sub_le _ _).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, norm_single_zero_unit, mul_one, norm_eq_of_mem_sphere y])
      exact Real.rpow_le_rpow hd_pos.le (hd_le.trans hr_abs) (by linarith)
  rw [Real.norm_eq_abs]; dsimp only [unitShellIntegrand3]; rw [abs_mul]
  have htri : |(α - 1) * ((r - y₀) * d ^ (α - 4)) +
      (4 - α) * (d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2))| ≤
      (|α - 1| + |4 - α|) * d ^ (α - 3) := by
    calc |(α - 1) * ((r - y₀) * d ^ (α - 4)) +
          (4 - α) * (d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2))|
        ≤ |α - 1| * |(r - y₀) * d ^ (α - 4)| +
          |4 - α| * |d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |α - 1| * d ^ (α - 3) + |4 - α| * d ^ (α - 3) := by gcongr
      _ = (|α - 1| + |4 - α|) * d ^ (α - 3) := by ring
  calc |α - 2| * |(α - 1) * ((r - y₀) * d ^ (α - 4)) +
        (4 - α) * (d ^ (α - 6) * (r - y₀) * (1 - y₀ ^ 2))|
      ≤ |α - 2| * ((|α - 1| + |4 - α|) * d ^ (α - 3)) := by gcongr
    _ = |α - 2| * (|α - 1| + |4 - α|) * d ^ (α - 3) := by ring
    _ ≤ |α - 2| * (|α - 1| + |4 - α|) *
        (if α ≤ 3 then (1 - y₀ ^ 2) ^ ((α - 3) / 2) else (|r₀| + 2) ^ (α - 3)) := by gcongr

private lemma measurable_unitShellIntegrand2 {n : ℕ} [NeZero n] (α r : ℝ) :
    Measurable (unitShellIntegrand2 (n := n) α r) := by
  unfold unitShellIntegrand2; fun_prop

private lemma measurable_unitShellIntegrand3 {n : ℕ} [NeZero n] (α r : ℝ) :
    Measurable (unitShellIntegrand3 (n := n) α r) := by
  unfold unitShellIntegrand3; fun_prop

private lemma integrable_one_sub_coord_zero_sq_rpow {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have har : 0 < a + (α - 3) / 2 := by dsimp [a]; linarith
  have hint := (TauCeti.Probability.integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff
    (r := (α - 3) / 2) ha 0).mpr har
  simp only [pow_zero, one_mul] at hint
  have hmap := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin n) 0
  simp only [Fintype.card_fin] at hmap; rw [← hmap] at hint
  exact (integrable_map_measure (by measurability : Measurable _).aestronglyMeasurable
    (by fun_prop)).mp hint

private lemma hasDerivAt_iteratedDeriv_two_unitShell_single {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα : 2 < α) (r₀ : ℝ) :
    HasDerivAt (iteratedDeriv 2
      (radialProfile α 2 (sphericalShell n 1) (EuclideanSpace.single (0 : Fin n) 1)))
      (unitShellThirdDeriv n α r₀) r₀ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_unit
  have hc1 := hasCompactSupportMeasure_sphericalShell n 1
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have heq : iteratedDeriv 2 (radialProfile α 2 (sphericalShell n 1) e₀) =
      fun r ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, unitShellIntegrand2 α r y ∂σ - 1 := by
    ext r
    rw [iteratedDeriv_two_radialProfile_eq hα hc1 he₀ r,
      integral_sphericalShell 1 (by fun_prop : Measurable _).aestronglyMeasurable]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hin : ⟪(y : EuclideanSpace ℝ (Fin n)), e₀⟫ = (y : EuclideanSpace ℝ (Fin n)) 0 := by
      rw [real_inner_comm]; simp [e₀, EuclideanSpace.inner_single_left]
    simp only [one_smul, hin, unitShellIntegrand2, e₀]
  let bound : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦
    |α - 2| * (|α - 1| + |4 - α|) *
      (if α ≤ 3 then (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2)
       else (|r₀| + 2) ^ (α - 3))
  have hbound_int : Integrable bound σ := by
    by_cases hα3 : α ≤ 3
    · simp only [bound, hα3, ↓reduceIte]
      exact (integrable_one_sub_coord_zero_sq_rpow hn hα).const_mul _
    · simp only [bound, hα3, ↓reduceIte]; exact integrable_const _
  let M₀ : ℝ := if |r₀| = 1 then ((α - 2) / 4) * (2 : ℝ) ^ α + (2 : ℝ) ^ (α - 2)
    else |α - 2| * (|r₀| + 1) ^ 2 * max ((|(|r₀| - 1)|) ^ (α - 4)) ((|r₀| + 1) ^ (α - 4)) +
      max ((|(|r₀| - 1)|) ^ (α - 2)) ((|r₀| + 1) ^ (α - 2))
  have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := unitShellIntegrand2 α)
    (F' := unitShellIntegrand3 α) (ball_mem_nhds r₀ zero_lt_one)
    (Eventually.of_forall fun r ↦ (measurable_unitShellIntegrand2 α r).aestronglyMeasurable)
    (Integrable.of_bound (measurable_unitShellIntegrand2 α r₀).aestronglyMeasurable M₀
      (ae_of_all _ fun y ↦ ?_))
    (measurable_unitShellIntegrand3 α r₀).aestronglyMeasurable
    ?_ hbound_int ?_
  · rw [heq]
    refine (hdiff_int.2.sub_const 1).congr_deriv ?_
    rw [unitShellThirdDeriv_def, sphIntG_def, sphIntCapG_def]
    dsimp only [unitShellIntegrand3]
    rw [integral_const_mul,
      integral_add ((integrable_sphIntG_integrand hα.le r₀).const_mul _)
        ((integrable_sphIntCapG_integrand hα.le r₀).const_mul _),
      integral_const_mul, integral_const_mul]
  · let d := ‖r₀ • e₀ - (y : EuclideanSpace ℝ (Fin n))‖
    have hd_ge : |(|r₀| - 1)| ≤ d := by
      simpa [d, e₀, norm_smul, Real.norm_eq_abs, norm_single_zero_unit, norm_eq_of_mem_sphere y]
        using abs_norm_sub_norm_le (r₀ • e₀) (y : EuclideanSpace ℝ (Fin n))
    have hd_le : d ≤ |r₀| + 1 := (norm_sub_le _ _).trans_eq (by
      rw [norm_smul, Real.norm_eq_abs, norm_single_zero_unit, mul_one, norm_eq_of_mem_sphere y])
    have hy0_le : |(y : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] using
        PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) (0 : Fin n)
    have hsub_le : |r₀ - (y : EuclideanSpace ℝ (Fin n)) 0| ≤ |r₀| + 1 :=
      (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs]
    dsimp only [unitShellIntegrand2, M₀]
    split_ifs with hr1
    · have hd2 : d ≤ 2 := hd_le.trans (by rw [hr1]; norm_num)
      have hr0_sq : r₀ ^ 2 = 1 := by rw [← sq_abs r₀, hr1, one_pow]
      have hd_sq : d ^ 2 = 2 * (1 - r₀ * (y : EuclideanSpace ℝ (Fin n)) 0) := by
        have h := norm_sub_single_sq_unit r₀ y
        dsimp [d, e₀]; rw [h]; nlinarith [hr0_sq]
      have hsub_sq : (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 = d ^ 4 / 4 := by
        have hid : (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 =
            (1 - r₀ * (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by
          calc (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2
              = r₀ ^ 2 * (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by rw [hr0_sq, one_mul]
            _ = (r₀ ^ 2 - r₀ * (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by ring
            _ = (1 - r₀ * (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by rw [hr0_sq]
        rw [hid, show d ^ 4 / 4 = (d ^ 2) ^ 2 / 4 by ring, hd_sq]; ring
      have hterm1 : |(α - 2) * (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 * d ^ (α - 4)| ≤
          ((α - 2) / 4) * (2 : ℝ) ^ α := by
        rcases eq_or_lt_of_le (norm_nonneg (r₀ • e₀ - (y : EuclideanSpace ℝ (Fin n)))) with
          hd0 | hd_pos
        · have hd0' : d = 0 := hd0.symm
          rw [hsub_sq, hd0', zero_pow (by decide), zero_div, mul_zero, zero_mul, abs_zero]
          positivity
        · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < α - 2), abs_sq,
            abs_of_nonneg (Real.rpow_nonneg hd_pos.le _), hsub_sq]
          have hcomb : (α - 2) * (d ^ 4 / 4) * d ^ (α - 4) =
              ((α - 2) / 4) * (d ^ (4 : ℝ) * d ^ (α - 4)) := by rw [Real.rpow_ofNat]; ring
          rw [hcomb, ← Real.rpow_add hd_pos, show (4 : ℝ) + (α - 4) = α by ring]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hd2 (by linarith))
            (by linarith)
      have hterm2 : |d ^ (α - 2)| ≤ (2 : ℝ) ^ (α - 2) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hd2 (by linarith)
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · have hrpow_le : ∀ p : ℝ, d ^ p ≤ max ((|(|r₀| - 1)|) ^ p) ((|r₀| + 1) ^ p) := fun p ↦ by
        by_cases hp : 0 ≤ p
        · exact (Real.rpow_le_rpow (norm_nonneg _) hd_le hp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hr1)) hd_ge
            (le_of_not_ge hp)).trans (le_max_left _ _)
      calc |(α - 2) * (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 * d ^ (α - 4) + d ^ (α - 2)|
          ≤ |(α - 2) * (r₀ - (y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 * d ^ (α - 4)| + |d ^ (α - 2)| :=
            abs_add_le _ _
        _ = |α - 2| * |r₀ - (y : EuclideanSpace ℝ (Fin n)) 0| ^ 2 * d ^ (α - 4) + d ^ (α - 2) := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        _ ≤ |α - 2| * (|r₀| + 1) ^ 2 * max ((|(|r₀| - 1)|) ^ (α - 4)) ((|r₀| + 1) ^ (α - 4)) +
              max ((|(|r₀| - 1)|) ^ (α - 2)) ((|r₀| + 1) ^ (α - 2)) := by
            gcongr
            · exact hrpow_le (α - 4)
            · exact hrpow_le (α - 2)
  · filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy r hr
    exact abs_unitShellIntegrand3_le hr hy
  · filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy r _
    exact hasDerivAt_unitShellIntegrand2 α r hy

/-- Global `C^3` regularity of `radialProfile α 2 (sphericalShell n 1) e` for `n ≥ 2` and
`α > 2`. -/
theorem radialProfile_sphericalShell_one_contDiff_three {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ 3 (radialProfile α 2 (sphericalShell n 1) e) := by
  have heq : radialProfile α 2 (sphericalShell n 1) e =
      radialProfile α 2 (sphericalShell n 1) (EuclideanSpace.single (0 : Fin n) 1) :=
    funext fun r ↦ radialProfile_eq_of_unit α 2 (isSphericallySymmetric_sphericalShell n 1)
      he norm_single_zero_unit r
  rw [heq]
  have hcd2 := contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl hα
    (hasCompactSupportMeasure_sphericalShell n 1) norm_single_zero_unit
  refine (contDiff_nat_iff_iteratedDeriv (n := 3)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · by_cases hm2 : m ≤ 2
    · exact hcd2.continuous_iteratedDeriv m (by exact_mod_cast hm2)
    · obtain rfl : m = 3 := by omega
      have hd3 : iteratedDeriv 3
          (radialProfile α 2 (sphericalShell n 1) (EuclideanSpace.single (0 : Fin n) 1)) =
          unitShellThirdDeriv n α := by
        ext r; rw [iteratedDeriv_succ]
        exact (hasDerivAt_iteratedDeriv_two_unitShell_single hn hα r).deriv
      rw [hd3]; exact continuous_unitShellThirdDeriv hn hα
  · by_cases hm1 : m < 2
    · exact hcd2.differentiable_iteratedDeriv m (by exact_mod_cast hm1)
    · obtain rfl : m = 2 := by omega
      exact fun r ↦ (hasDerivAt_iteratedDeriv_two_unitShell_single hn hα r).differentiableAt

/-- Third radial derivative formula `iteratedDeriv 3 (radialProfile α 2 (sphericalShell n 1) e) r =
unitShellThirdDeriv n α r` for `n ≥ 2` and `α > 2`. -/
theorem iteratedDeriv_three_radialProfile_sphericalShell_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    iteratedDeriv 3 (radialProfile α 2 (sphericalShell n 1) e) r = unitShellThirdDeriv n α r := by
  have heq : radialProfile α 2 (sphericalShell n 1) e =
      radialProfile α 2 (sphericalShell n 1) (EuclideanSpace.single (0 : Fin n) 1) :=
    funext fun x ↦ radialProfile_eq_of_unit α 2 (isSphericallySymmetric_sphericalShell n 1)
      he norm_single_zero_unit x
  rw [heq, iteratedDeriv_succ]
  exact (hasDerivAt_iteratedDeriv_two_unitShell_single hn hα r).deriv

/-- Global `C^3` regularity of `radialProfile α 2 (sphericalShell n R) e` for `n ≥ 2`, `α > 2`,
and `R > 0`. -/
theorem radialProfile_sphericalShell_contDiff_three_of_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α R : ℝ} (hα : 2 < α) (hR : 0 < R) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ 3 (radialProfile α 2 (sphericalShell n R) e) := by
  have heq : radialProfile α 2 (sphericalShell n R) e = fun r ↦
      R ^ α * radialProfile α 2 (sphericalShell n 1) e (r / R) +
        (1 / 2) * (R ^ α - R ^ 2) * ((r / R) ^ 2 + 1) :=
    funext fun r ↦ radialProfile_sphericalShell_eq hα hR he r
  rw [heq]
  have h1 := contDiff_comp_div_const (radialProfile_sphericalShell_one_contDiff_three hn hα he) R
  exact (contDiff_const.mul h1).add (by fun_prop)

/-- Scaling formula for the third radial derivative of `sphericalShell n R` (`R > 0`). -/
theorem iteratedDeriv_three_radialProfile_sphericalShell_of_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α R : ℝ} (hα : 2 < α) (hR : 0 < R) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    iteratedDeriv 3 (radialProfile α 2 (sphericalShell n R) e) r =
      R ^ (α - 3) * unitShellThirdDeriv n α (r / R) := by
  have heq : radialProfile α 2 (sphericalShell n R) e = fun x ↦
      R ^ α * radialProfile α 2 (sphericalShell n 1) e (x / R) +
        (1 / 2) * (R ^ α - R ^ 2) * ((x / R) ^ 2 + 1) :=
    funext fun x ↦ radialProfile_sphericalShell_eq hα hR he x
  have hone := radialProfile_sphericalShell_one_contDiff_three hn hα he
  have h1 := contDiff_comp_div_const hone R
  rw [heq, iteratedDeriv_fun_add ((contDiff_const.mul h1).contDiffAt) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_three_comp_div_const hone R r,
    iteratedDeriv_three_radialProfile_sphericalShell_one hn hα he (r / R),
    iteratedDeriv_three_quad_div_const, add_zero]
  have hpow : R ^ α * R⁻¹ ^ 3 = R ^ (α - 3) := by
    rw [← Real.rpow_natCast R⁻¹ 3, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      ← Real.rpow_add hR, Nat.cast_ofNat, ← sub_eq_add_neg]
  rw [← mul_assoc, hpow]

end UnitShell

/-! ### Section 3: General `C^3` regularity off `0` and third-derivative positivity on `(0, ∞)` -/

section GeneralThirdDeriv

private def shellThirdDerivKernel (n : ℕ) [NeZero n] (α r R : ℝ) : ℝ :=
  if R = 0 then (α - 1) * (α - 2) * r * |r| ^ (α - 4)
  else R ^ (α - 3) * unitShellThirdDeriv n α (r / R)

private lemma shellThirdDerivKernel_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α r R : ℝ}
    (hα2 : 2 < α) (hα4 : α < 4) (hr : 0 < r) (hR : 0 ≤ R) :
    0 < shellThirdDerivKernel n α r R := by
  dsimp only [shellThirdDerivKernel]; split_ifs with hR0
  · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hr)
      (Real.rpow_pos_of_pos (abs_pos.mpr hr.ne') _)
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    exact mul_pos (Real.rpow_pos_of_pos hRpos _)
      (unitShellThirdDeriv_pos hn hα2 hα4 (div_pos hr hRpos))

private def shellJointIntegrand {n : ℕ} [NeZero n] (α r R : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (α - 1) * (r - R * (y : EuclideanSpace ℝ (Fin n)) 0) *
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - R • (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4) +
  (4 - α) * R ^ 2 *
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - R • (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
    (r - R * (y : EuclideanSpace ℝ (Fin n)) 0) * (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)

private lemma shellThirdDerivKernel_eq_integral_of_nonneg {n : ℕ} [NeZero n]
    {α : ℝ} (hα : 2 < α) {r R : ℝ} (hR0 : 0 ≤ R) :
    shellThirdDerivKernel n α r R = (α - 2) *
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, shellJointIntegrand α r R y
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  by_cases hR : R = 0
  · subst hR
    have hconst : shellJointIntegrand (n := n) α r 0 = fun _ ↦ (α - 1) * r * |r| ^ (α - 4) := by
      ext y; simp [shellJointIntegrand, norm_smul, Real.norm_eq_abs]
    simp only [shellThirdDerivKernel, ↓reduceIte]
    change _ = (α - 2) * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, _ ∂σ
    rw [hconst, integral_const, probReal_univ, one_smul]; ring
  · have hRpos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR)
    simp only [shellThirdDerivKernel, hR, ↓reduceIte, unitShellThirdDeriv_def, sphIntG_def,
      sphIntCapG_def]
    change R ^ (α - 3) * ((α - 2) * ((α - 1) * ∫ y, _ ∂σ + (4 - α) * ∫ y, _ ∂σ)) =
      (α - 2) * ∫ y, shellJointIntegrand α r R y ∂σ
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_sphIntG_integrand hα.le (r / R)).const_mul _)
        ((integrable_sphIntCapG_integrand hα.le (r / R)).const_mul _),
      ← mul_assoc, mul_comm (R ^ (α - 3)) (α - 2), mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    let y₀ : ℝ := (y : EuclideanSpace ℝ (Fin n)) 0
    let d₁ : ℝ := ‖(r / R) • e₀ - (y : EuclideanSpace ℝ (Fin n))‖
    have hd_eq : ‖r • e₀ - R • (y : EuclideanSpace ℝ (Fin n))‖ = R * d₁ :=
      norm_sub_smul_eq_mul_of_pos hRpos e₀ y r
    have hr_sub : r - R * y₀ = R * (r / R - y₀) := by field_simp [hR]
    have h1 : R ^ (α - 3) * ((α - 1) * ((r / R - y₀) * d₁ ^ (α - 4))) =
        (α - 1) * (r - R * y₀) * (R * d₁) ^ (α - 4) := by
      rw [hr_sub, Real.mul_rpow hRpos.le (norm_nonneg _),
        show R ^ (α - 3) = R ^ (1 : ℝ) * R ^ (α - 4) by rw [← Real.rpow_add hRpos]; congr 1; ring,
        Real.rpow_one]; ring
    have h2 : R ^ (α - 3) * ((4 - α) * (d₁ ^ (α - 6) * (r / R - y₀) * (1 - y₀ ^ 2))) =
        (4 - α) * R ^ 2 * (R * d₁) ^ (α - 6) * (r - R * y₀) * (1 - y₀ ^ 2) := by
      rw [hr_sub, Real.mul_rpow hRpos.le (norm_nonneg _),
        show R ^ (α - 3) = R ^ (2 : ℝ) * R ^ (1 : ℝ) * R ^ (α - 6) by
          rw [← Real.rpow_add hRpos, ← Real.rpow_add hRpos]; congr 1; ring,
        Real.rpow_two, Real.rpow_one]; ring
    dsimp only [shellJointIntegrand, e₀, y₀, d₁]; rw [hd_eq, mul_add, h1, h2]

private lemma measurable_shellJointIntegrand {n : ℕ} [NeZero n] (α r R : ℝ) :
    Measurable (shellJointIntegrand (n := n) α r R) := by
  unfold shellJointIntegrand; fun_prop

private lemma continuousWithinAt_shellThirdDerivKernel {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) {r₀ R₀ : ℝ} (hr₀ : r₀ ≠ 0) (hR₀ : 0 ≤ R₀) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ shellThirdDerivKernel n α p.1 p.2)
      (univ ×ˢ Ici 0) (r₀, R₀) := by
  by_cases hRpos : 0 < R₀
  · have hev : (fun p : ℝ × ℝ ↦ shellThirdDerivKernel n α p.1 p.2) =ᶠ[𝓝 (r₀, R₀)]
        fun p : ℝ × ℝ ↦ p.2 ^ (α - 3) * unitShellThirdDeriv n α (p.1 / p.2) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hRpos] with p hp
      simp [shellThirdDerivKernel, hp.ne']
    refine ((continuousAt_snd.rpow_const (Or.inl hRpos.ne')).mul
      ?_).continuousWithinAt.congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) (by simp [shellThirdDerivKernel, hRpos.ne'])
    exact (continuous_unitShellThirdDeriv hn hα).continuousAt.comp
      (continuousAt_fst.div continuousAt_snd hRpos.ne')
  · obtain rfl : R₀ = 0 := le_antisymm (le_of_not_gt hRpos) hR₀
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    let δ : ℝ := |r₀| / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let U : Set (ℝ × ℝ) := ball r₀ δ ×ˢ ball 0 δ
    have hU_nhds : U ∈ 𝓝 (r₀, (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds r₀ hδ) (ball_mem_nhds 0 hδ)
    have hnorm_lb : ∀ p ∈ U, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |r₀| / 2 ≤ ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖ := by
      intro p hp y
      have hp1 : |p.1 - r₀| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.1
      have hp2 : |p.2| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.2
      have htri1 := abs_add_le (r₀ - p.1) p.1; rw [sub_add_cancel, abs_sub_comm] at htri1
      have hrev := abs_norm_sub_norm_le (p.1 • e₀) (p.2 • (y : EuclideanSpace ℝ (Fin n)))
      have hrev' : |p.1| - |p.2| ≤ ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖ :=
        (le_abs_self (|p.1| - |p.2|)).trans (by
          simpa [e₀, norm_smul, Real.norm_eq_abs, norm_single_zero_unit, norm_eq_of_mem_sphere y]
            using hrev)
      dsimp [δ] at hp1 hp2; linarith
    have hnorm_ub : ∀ p ∈ U, ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖ ≤ |r₀| + |r₀| / 2 := by
      intro p hp y
      have hp1 : |p.1 - r₀| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.1
      have hp2 : |p.2| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.2
      have htri1 := abs_add_le (p.1 - r₀) r₀; rw [sub_add_cancel] at htri1
      have htri2 : ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖ ≤ |p.1| + |p.2| :=
        (norm_sub_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_single_zero_unit,
            norm_eq_of_mem_sphere y, mul_one, mul_one])
      dsimp [δ] at hp1 hp2; linarith
    let B₀ : ℝ := |r₀| + |r₀| / 2
    let M : ℝ := |α - 1| * B₀ * max ((|r₀| / 2) ^ (α - 4)) (B₀ ^ (α - 4)) +
      |4 - α| * δ ^ 2 * max ((|r₀| / 2) ^ (α - 6)) (B₀ ^ (α - 6)) * B₀
    have hcont_int : ContinuousAt
        (fun p : ℝ × ℝ ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          shellJointIntegrand α p.1 p.2 y ∂σ) (r₀, 0) := by
      refine continuousAt_of_dominated
        (Eventually.of_forall fun p ↦
          (measurable_shellJointIntegrand α p.1 p.2).aestronglyMeasurable)
        ?_ (integrable_const M) ?_
      · filter_upwards [hU_nhds] with p hp
        refine ae_of_all _ fun y ↦ ?_
        let d := ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖
        have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) (hnorm_lb p hp y)
        have hy0_le : |(y : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
          simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] using
            PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) (0 : Fin n)
        have hp1 : |p.1 - r₀| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.1
        have hp2 : |p.2| < δ := by simpa [Real.dist_eq] using mem_ball.mp hp.2
        have htri1 := abs_add_le (p.1 - r₀) r₀; rw [sub_add_cancel] at htri1
        have hsub_le : |p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0| ≤ B₀ := by
          calc |p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0|
              ≤ |p.1| + |p.2| * |(y : EuclideanSpace ℝ (Fin n)) 0| := by
                simpa only [abs_mul] using abs_sub p.1 (p.2 * (y : EuclideanSpace ℝ (Fin n)) 0)
            _ ≤ |p.1| + |p.2| * 1 := by gcongr
            _ ≤ B₀ := by dsimp [δ, B₀] at hp1 hp2 ⊢; linarith
        have h1y_le : |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2| ≤ 1 := by
          have hnn : 0 ≤ 1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by
            nlinarith [abs_le.mp hy0_le]
          rw [abs_of_nonneg hnn]; linarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin n)) 0)]
        have hrpow_bd : ∀ q : ℝ, d ^ q ≤ max ((|r₀| / 2) ^ q) (B₀ ^ q) := fun q ↦ by
          by_cases hq : 0 ≤ q
          · exact (Real.rpow_le_rpow hd_pos.le (hnorm_ub p hp y) hq).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (by positivity) (hnorm_lb p hp y)
              (le_of_not_ge hq)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs]; dsimp only [shellJointIntegrand]
        calc |(α - 1) * (p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0) * d ^ (α - 4) +
              (4 - α) * p.2 ^ 2 * d ^ (α - 6) *
                (p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0) *
                (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)|
            ≤ |α - 1| * |p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0| * d ^ (α - 4) +
              |4 - α| * |p.2| ^ 2 * d ^ (α - 6) *
                |p.1 - p.2 * (y : EuclideanSpace ℝ (Fin n)) 0| *
                |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
              · simp only [abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]; rfl
          _ ≤ |α - 1| * B₀ * max ((|r₀| / 2) ^ (α - 4)) (B₀ ^ (α - 4)) +
              |4 - α| * δ ^ 2 * max ((|r₀| / 2) ^ (α - 6)) (B₀ ^ (α - 6)) * B₀ * 1 := by
              gcongr
              · exact hrpow_bd (α - 4)
              · exact hrpow_bd (α - 6)
          _ = M := by dsimp [M]; ring
      · refine ae_of_all _ fun y ↦ ?_
        have hd0 : ‖r₀ • e₀ - (0 : ℝ) • (y : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := by
          simp [e₀, norm_smul, hr₀]
        dsimp only [shellJointIntegrand]
        have hcont_d : ContinuousAt (fun p : ℝ × ℝ ↦
            ‖p.1 • e₀ - p.2 • (y : EuclideanSpace ℝ (Fin n))‖) (r₀, 0) :=
          (((continuousAt_fst.smul continuousAt_const).sub
            (continuousAt_snd.smul continuousAt_const)).norm)
        exact ((continuousAt_const.mul (continuousAt_fst.sub
          (continuousAt_snd.mul continuousAt_const))).mul
          (hcont_d.rpow_const (Or.inl hd0))).add
          (((((continuousAt_const.mul (continuousAt_snd.pow 2)).mul
            (hcont_d.rpow_const (Or.inl hd0))).mul
            (continuousAt_fst.sub (continuousAt_snd.mul continuousAt_const))).mul
            continuousAt_const))
    have hmul : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ (α - 2) * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          shellJointIntegrand α p.1 p.2 y ∂σ) (univ ×ˢ Ici (0 : ℝ)) (r₀, 0) :=
      (continuousAt_const.mul hcont_int).continuousWithinAt
    refine hmul.congr_of_eventuallyEq ?_
      (shellThirdDerivKernel_eq_integral_of_nonneg hα le_rfl)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact shellThirdDerivKernel_eq_integral_of_nonneg hα hp.2

private lemma continuousOn_shellThirdDerivKernel_rect {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) {r₀ R₁ : ℝ} (hr₀ : r₀ ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ shellThirdDerivKernel n α p.1 p.2)
      (closedBall r₀ (|r₀| / 2) ×ˢ Icc 0 R₁) := by
  intro p hp
  have hp1_ne : p.1 ≠ 0 := fun h0 ↦ by
    have hdist : |p.1 - r₀| ≤ |r₀| / 2 := by simpa [Real.dist_eq] using mem_closedBall.mp hp.1
    rw [h0, zero_sub, abs_neg] at hdist; linarith [abs_pos.mpr hr₀]
  exact (continuousWithinAt_shellThirdDerivKernel hn hα hp1_ne hp.2.1).mono
    fun q hq ↦ ⟨mem_univ _, hq.2.1⟩

private lemma measurable_shellThirdDerivKernel_right {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) (r : ℝ) : Measurable (fun R : ℝ ↦ shellThirdDerivKernel n α r R) := by
  dsimp only [shellThirdDerivKernel]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_id.pow_const _).mul
    ((continuous_unitShellThirdDeriv hn hα).measurable.comp (measurable_const.div measurable_id))

private def shellSecondDerivIntegrand {n : ℕ} {α : ℝ} (e : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) + ‖r • e - y‖ ^ (α - 2)

private lemma continuous_shellSecondDerivIntegrand {n : ℕ} {α : ℝ} (hα : 2 < α)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (r : ℝ) :
    Continuous (shellSecondDerivIntegrand (n := n) (α := α) e r) := by
  have hf2 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖r • e - y‖ ^ (α - 2)) :=
    (continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr (by linarith)
  refine Continuous.add ?_ hf2
  rw [continuous_iff_continuousAt]; intro y₀
  by_cases hne : r • e - y₀ = 0
  · obtain rfl : y₀ = r • e := (sub_eq_zero.mp hne).symm
    have hre : r - ⟪r • e, e⟫ = 0 := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
    rw [ContinuousAt, hre, zero_pow two_ne_zero, mul_zero, zero_mul,
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ (α - 2) * ‖r • e - y‖ ^ (α - 2))
        (𝓝 (r • e)) (𝓝 0) := by
      have hbd_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          (α - 2) * ‖r • e - y‖ ^ (α - 2)) := continuous_const.mul hf2
      simpa [Real.zero_rpow (by linarith : α - 2 ≠ 0)] using hbd_cont.tendsto (r • e)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
    have hcs : |r - ⟪y, e⟫| ≤ ‖r • e - y‖ := by
      have hid : r - ⟪y, e⟫ = ⟪r • e - y, e⟫ := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
      rw [hid]; exact (abs_real_inner_le_norm _ e).trans_eq (by rw [he, mul_one])
    rcases eq_or_lt_of_le (norm_nonneg (r • e - y)) with hd0 | hd_pos
    · have ht0 : r - ⟪y, e⟫ = 0 := abs_nonpos_iff.mp (hcs.trans_eq hd0.symm)
      simp [ht0, ← hd0, Real.zero_rpow (by linarith : α - 2 ≠ 0)]
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < α - 2), abs_sq,
        abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
      have hsq : (r - ⟪y, e⟫) ^ 2 ≤ ‖r • e - y‖ ^ (2 : ℝ) := by
        rw [Real.rpow_two, ← sq_abs (r - ⟪y, e⟫)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      calc (α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4)
          ≤ (α - 2) * ‖r • e - y‖ ^ (2 : ℝ) * ‖r • e - y‖ ^ (α - 4) := by gcongr
        _ = (α - 2) * ‖r • e - y‖ ^ (α - 2) := by
            rw [mul_assoc, ← Real.rpow_add hd_pos, show (2 : ℝ) + (α - 4) = α - 2 by ring]
  · exact ((continuousAt_const.mul
      ((continuousAt_const.sub (continuousAt_id.inner continuousAt_const)).pow 2)).mul
      ((continuousAt_const.sub continuousAt_id).norm.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hne))))

private lemma eqOn_iteratedDeriv_two_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s)
    {f g g' g'' : ℝ → ℝ} (hfg : EqOn f g s)
    (hg' : ∀ x ∈ s, HasDerivAt g (g' x) x) (hg'' : ∀ x ∈ s, HasDerivAt g' (g'' x) x) :
    EqOn (iteratedDeriv 2 f) g'' s := by
  intro x hx
  rw [hfg.iteratedDeriv_of_isOpen hs 2 hx, iteratedDeriv_succ, iteratedDeriv_one]
  refine ((hg'' x hx).congr_of_eventuallyEq ?_).deriv
  exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hx, fun t ht ↦ (hg' t ht).deriv⟩

private lemma hasDerivAt_integral_shellSecondDeriv_sphericalShell {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα : 2 < α) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {r R : ℝ}
    (hr : r ≠ 0) (hR : 0 ≤ R) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ y, shellSecondDerivIntegrand (n := n) (α := α) e x y ∂sphericalShell n R)
      (shellThirdDerivKernel n α r R) r := by
  have heq : (fun x : ℝ ↦ ∫ y, shellSecondDerivIntegrand (n := n) (α := α) e x y
      ∂sphericalShell n R) =
      fun x ↦ iteratedDeriv 2 (radialProfile α 2 (sphericalShell n R) e) x + 1 := by
    ext x
    rw [iteratedDeriv_two_radialProfile_eq hα (hasCompactSupportMeasure_sphericalShell n R) he x]
    dsimp [shellSecondDerivIntegrand]; ring
  rw [heq]
  rcases hR.eq_or_lt with rfl | hRpos
  · simp only [sphericalShell_zero, shellThirdDerivKernel, ↓reduceIte]
    have hpos_case : ∀ x : ℝ, 0 < x →
        HasDerivAt (iteratedDeriv 2
          (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e))
          ((α - 1) * (α - 2) * x * |x| ^ (α - 4)) x := by
      intro x hx_gt
      have hOn : EqOn (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e)
          (fun t : ℝ ↦ t ^ α / α - t ^ 2 / 2) (Ioi 0) := fun t ht ↦ by
        rw [radialProfile_dirac_zero α he t, abs_of_pos ht]
      have hd1 : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ α / α - s ^ 2 / 2)
          (t ^ (α - 1) - t) t := fun t (ht : 0 < t) ↦ by
        have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        exact (h1.sub h2).congr_deriv (by field_simp [(by linarith : α ≠ 0)])
      have hd2' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ (α - 1) - s)
          ((α - 1) * t ^ (α - 2) - 1) t := fun t (ht : 0 < t) ↦
        ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')).sub
          (hasDerivAt_id t)).congr_deriv (by ring)
      have hd2 := eqOn_iteratedDeriv_two_of_hasDerivAt isOpen_Ioi hOn hd1 hd2'
      have hder : HasDerivAt (fun t : ℝ ↦ (α - 1) * t ^ (α - 2) - 1)
          ((α - 1) * (α - 2) * x * |x| ^ (α - 4)) x := by
        have h1 := ((Real.hasDerivAt_rpow_const (p := α - 2)
          (Or.inl hx_gt.ne')).const_mul (α - 1)).sub_const 1
        refine h1.congr_deriv ?_
        rw [abs_of_pos hx_gt, show α - 2 - 1 = α - 4 + 1 by ring,
          Real.rpow_add hx_gt, Real.rpow_one]; ring
      exact hder.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hx_gt,
          fun t ht ↦ by simp [hd2 ht]⟩)
    rcases lt_trichotomy r 0 with hr_lt | rfl | hr_gt
    · have h1 : HasDerivAt (fun x ↦ iteratedDeriv 2
          (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) (-x))
          (((α - 1) * (α - 2) * (-r) * |-r| ^ (α - 4)) * (-1)) r :=
        (hpos_case (-r) (neg_pos.mpr hr_lt)).comp r (hasDerivAt_neg r)
      have heven : (fun x ↦ iteratedDeriv 2
          (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) (-x)) =
          iteratedDeriv 2 (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) := by
        ext x
        have hcomp := iteratedDeriv_comp_neg 2
          (radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e) x
        have hneg_fn : (fun t ↦ radialProfile α 2
            (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e (-t)) =
            radialProfile α 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))) e :=
          funext fun t ↦ radialProfile_neg α 2 (isSphericallySymmetric_dirac_zero n) e t
        rw [hneg_fn] at hcomp; simpa using hcomp.symm
      rw [heven] at h1
      exact (h1.add_const 1).congr_deriv (by rw [abs_neg]; ring)
    · exact absurd rfl hr
    · exact (hpos_case r hr_gt).add_const 1
  · simp only [shellThirdDerivKernel, hRpos.ne', ↓reduceIte]
    have hcd3 := radialProfile_sphericalShell_contDiff_three_of_pos hn hα hRpos he
    have hd := (hcd3.differentiable_iteratedDeriv 2 (by decide) r).hasDerivAt
    rw [← iteratedDeriv_succ,
      iteratedDeriv_three_radialProfile_sphericalShell_of_pos hn hα hRpos he r] at hd
    exact hd.add_const 1

private lemma exists_norm_ae_mem_Icc_of_hasCompactSupportMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hc : HasCompactSupportMeasure μ) :
    ∃ R₁ : ℝ, 0 ≤ R₁ ∧ ∀ᵐ R ∂(μ.map norm), R ∈ Icc 0 R₁ := by
  obtain ⟨R₁, hR₁_nn, hsupp⟩ := hc.exists_support_subset_closedBall
  refine ⟨R₁, hR₁_nn,
    (ae_map_iff continuous_norm.measurable.aemeasurable measurableSet_Icc).mpr ?_⟩
  filter_upwards [hc.ae_mem_support] with y hy
  exact ⟨norm_nonneg y, mem_closedBall_zero_iff.mp (hsupp hy)⟩

private lemma hasDerivAt_iteratedDeriv_two_general {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasDerivAt (iteratedDeriv 2 (radialProfile α 2 μ e))
      (∫ R, shellThirdDerivKernel n α r₀ R ∂(μ.map norm)) r₀ := by
  have := hc.isProbabilityMeasure
  obtain ⟨R₁, hR₁_nn, hmap_supp⟩ := exists_norm_ae_mem_Icc_of_hasCompactSupportMeasure hc
  let g₂ : ℝ → ℝ → ℝ := fun r R ↦
    ∫ y, shellSecondDerivIntegrand (n := n) (α := α) e r y ∂sphericalShell n R
  have heq : iteratedDeriv 2 (radialProfile α 2 μ e) =
      fun r ↦ ∫ R, g₂ r R ∂(μ.map norm) - 1 := by
    ext r; rw [iteratedDeriv_two_radialProfile_eq hα hc he r]
    congr 1; exact integral_eq_integral_sphericalShell_of_isSphericallySymmetric hss
      (hc.integrable_continuous (continuous_shellSecondDerivIntegrand hα he r))
  have hg₂_meas : ∀ r : ℝ, Measurable (g₂ r) := fun r ↦ by
    have hsm : StronglyMeasurable fun R : ℝ ↦
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          shellSecondDerivIntegrand (n := n) (α := α) e r (R • (u : EuclideanSpace ℝ (Fin n)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      ((continuous_shellSecondDerivIntegrand hα he r).comp
        (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))).stronglyMeasurable.integral_prod_right'
    have heq' : g₂ r = fun R : ℝ ↦
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          shellSecondDerivIntegrand (n := n) (α := α) e r (R • (u : EuclideanSpace ℝ (Fin n)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      funext fun R ↦ integral_sphericalShell_of_continuous R
        (continuous_shellSecondDerivIntegrand hα he r)
    rw [heq']; exact hsm.measurable
  let δ : ℝ := |r₀| / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r₀ δ).prod
    (isCompact_Icc (a := 0) (b := R₁))).exists_bound_of_continuousOn
    (continuousOn_shellThirdDerivKernel_rect hn hα hr₀)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc (a := 0) (b := R₁)).prod
    (isCompact_univ (X := sphere (0 : EuclideanSpace ℝ (Fin n)) 1))).exists_bound_of_continuousOn
    ((continuous_shellSecondDerivIntegrand hα he r₀).comp
      (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))).continuousOn
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.map norm) (F := g₂)
    (F' := shellThirdDerivKernel n α) (ball_mem_nhds r₀ hδ)
    (Eventually.of_forall fun r ↦ (hg₂_meas r).aestronglyMeasurable)
    (Integrable.of_bound (hg₂_meas r₀).aestronglyMeasurable M₀ ?_)
    (measurable_shellThirdDerivKernel_right hn hα r₀).aestronglyMeasurable
    ?_ (integrable_const M) ?_
  · rw [heq]; exact hdiff.2.sub_const 1
  · filter_upwards [hmap_supp] with R hR
    dsimp only [g₂]
    rw [integral_sphericalShell_of_continuous R (continuous_shellSecondDerivIntegrand hα he r₀)]
    calc ‖∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            shellSecondDerivIntegrand (n := n) (α := α) e r₀ (R • (u : EuclideanSpace ℝ (Fin n)))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))‖
        ≤ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ‖shellSecondDerivIntegrand (n := n) (α := α) e r₀ (R • (u : EuclideanSpace ℝ (Fin n)))‖
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, M₀
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M₀)
            (ae_of_all _ fun u ↦ hM₀ (R, u) ⟨hR, mem_univ _⟩)
      _ = M₀ := by simp [probReal_univ]
  · filter_upwards [hmap_supp] with R hR r hr
    exact hM (r, R) ⟨ball_subset_closedBall hr, hR⟩
  · filter_upwards [hmap_supp] with R hR r hr
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      have hdist : |r - r₀| < δ := by simpa [Real.dist_eq] using mem_ball.mp hr
      rw [h0, zero_sub, abs_neg] at hdist; dsimp [δ] at hdist; linarith [abs_pos.mpr hr₀]
    exact hasDerivAt_integral_shellSecondDeriv_sphericalShell hn hα he hr_ne hR.1

private lemma continuousOn_iteratedDeriv_three_general {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContinuousOn (iteratedDeriv 3 (radialProfile α 2 μ e)) {r : ℝ | r ≠ 0} := by
  have := hc.isProbabilityMeasure
  obtain ⟨R₁, hR₁_nn, hmap_supp⟩ := exists_norm_ae_mem_Icc_of_hasCompactSupportMeasure hc
  intro r₀ (hr₀ : r₀ ≠ 0)
  let δ : ℝ := |r₀| / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r₀ δ).prod
    (isCompact_Icc (a := 0) (b := R₁))).exists_bound_of_continuousOn
    (continuousOn_shellThirdDerivKernel_rect hn hα hr₀)
  have hcont_int : ContinuousAt (fun r ↦ ∫ R, shellThirdDerivKernel n α r R ∂(μ.map norm)) r₀ := by
    refine continuousAt_of_dominated
      (Eventually.of_forall fun r ↦
        (measurable_shellThirdDerivKernel_right hn hα r).aestronglyMeasurable)
      ?_ (integrable_const M) ?_
    · filter_upwards [ball_mem_nhds r₀ hδ] with r hr
      filter_upwards [hmap_supp] with R hR
      exact hM (r, R) ⟨ball_subset_closedBall hr, hR⟩
    · filter_upwards [hmap_supp] with R hR
      exact ((continuousWithinAt_shellThirdDerivKernel hn hα hr₀ hR.1).comp_of_eq
        (continuous_id.prodMk continuous_const).continuousWithinAt
        (fun _ _ ↦ ⟨mem_univ _, hR.1⟩) rfl).continuousAt Filter.univ_mem
  have hev : iteratedDeriv 3 (radialProfile α 2 μ e) =ᶠ[𝓝 r₀]
      fun r ↦ ∫ R, shellThirdDerivKernel n α r R ∂(μ.map norm) := by
    filter_upwards [isOpen_ne.mem_nhds hr₀] with r hr
    rw [iteratedDeriv_succ]
    exact (hasDerivAt_iteratedDeriv_two_general hn hα hss hc he hr).deriv
  exact (hcont_int.congr_of_eventuallyEq hev).continuousWithinAt

/-- For all `(n, α, β)` in `InMainRange`, any `μ ∈ \cP_c^{ss}(\mathbb{R}^n)`, and any unit
vector `e`, the radial profile `radialProfile α β μ e` is `C^3` on `ℝ \ {0}`. -/
theorem contDiffOn_three_radialProfile_ne_zero {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiffOn ℝ 3 (radialProfile α β μ e) {r : ℝ | r ≠ 0} := by
  rcases (inMainRange_iff.mp h).2 with ⟨hn, hα2, _⟩ | ⟨rfl, _⟩
  · have := h.ne_zero_dim
    rw [h.beta_eq]
    have hcd2 := contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl hα2 hc he
    rw [show (3 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_ne.uniqueDiffOn]
    refine ⟨fun m hm ↦ (continuousOn_congr (iteratedDerivWithin_of_isOpen isOpen_ne)).mpr ?_,
      fun m hm ↦ (differentiableOn_congr (iteratedDerivWithin_of_isOpen isOpen_ne)).mpr ?_⟩
    · by_cases hm2 : m ≤ 2
      · exact (hcd2.continuous_iteratedDeriv m (by exact_mod_cast hm2)).continuousOn
      · obtain rfl : m = 3 := by omega
        exact continuousOn_iteratedDeriv_three_general hn hα2 hss hc he
    · by_cases hm1 : m < 2
      · exact (hcd2.differentiable_iteratedDeriv m (by exact_mod_cast hm1)).differentiableOn
      · obtain rfl : m = 2 := by omega
        exact fun r hr ↦ (hasDerivAt_iteratedDeriv_two_general hn hα2 hss hc he
          hr).differentiableAt.differentiableWithinAt
  · exact (contDiff_three_radialProfile_one_dim h hc he).contDiffOn

/-- For all `(n, α, β)` in `InMainRange`, any `μ ∈ \cP_c^{ss}(\mathbb{R}^n)`, and any unit
vector `e`, the radial profile `radialProfile α β μ e` is `C^3` on `(0, ∞)`. -/
theorem contDiffOn_three_radialProfile_Ioi {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiffOn ℝ 3 (radialProfile α β μ e) (Ioi 0) :=
  (contDiffOn_three_radialProfile_ne_zero h hss hc he).mono fun _ hr ↦ hr.ne'

/-- Strict positivity of the third radial derivative `0 < iteratedDeriv 3 (radialProfile α β μ e) r`
for all `r > 0`, `(n, α, β)` in `InMainRange`, `μ ∈ \cP_c^{ss}(\mathbb{R}^n)`, and unit `e`. -/
theorem iteratedDeriv_three_radialProfile_pos {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) : 0 < iteratedDeriv 3 (radialProfile α β μ e) r := by
  rcases (inMainRange_iff.mp h).2 with ⟨hn, hα2, hα4⟩ | ⟨rfl, _⟩
  · have := h.ne_zero_dim
    have := hc.isProbabilityMeasure
    obtain ⟨R₁, hR₁_nn, hmap_supp⟩ := exists_norm_ae_mem_Icc_of_hasCompactSupportMeasure hc
    rw [h.beta_eq, iteratedDeriv_succ,
      (hasDerivAt_iteratedDeriv_two_general hn hα2 hss hc he hr.ne').deriv]
    have hae_nn : ∀ᵐ R ∂(μ.map norm), 0 ≤ shellThirdDerivKernel n α r R :=
      (ae_map_iff continuous_norm.measurable.aemeasurable
        ((measurable_shellThirdDerivKernel_right hn hα2 r) measurableSet_Ici)).mpr
        (ae_of_all _ fun y ↦ (shellThirdDerivKernel_pos hn hα2 hα4 hr (norm_nonneg y)).le)
    have hint : Integrable (fun R ↦ shellThirdDerivKernel n α r R) (μ.map norm) := by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall r (|r| / 2)).prod
        (isCompact_Icc (a := 0) (b := R₁))).exists_bound_of_continuousOn
        (continuousOn_shellThirdDerivKernel_rect hn hα2 hr.ne')
      refine Integrable.of_bound
        (measurable_shellThirdDerivKernel_right hn hα2 r).aestronglyMeasurable M ?_
      filter_upwards [hmap_supp] with R hR
      exact hM (r, R) ⟨mem_closedBall_self (by positivity), hR⟩
    rw [integral_pos_iff_support_of_nonneg_ae hae_nn hint]
    have hcompl : (μ.map norm) (Function.support (fun R ↦ shellThirdDerivKernel n α r R))ᶜ = 0 :=
      ae_iff.mp (hmap_supp.mono fun R hR ↦ (shellThirdDerivKernel_pos hn hα2 hα4 hr hR.1).ne')
    have huniv : (μ.map norm) univ = 1 := by
      rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ, preimage_univ,
        measure_univ]
    have hms : MeasurableSet (Function.support (fun R ↦ shellThirdDerivKernel n α r R)) :=
      (measurable_shellThirdDerivKernel_right hn hα2 r) (measurableSet_singleton 0).compl
    have hle : (1 : ℝ≥0∞) ≤
        (μ.map norm) (Function.support (fun R ↦ shellThirdDerivKernel n α r R)) := by
      rw [← huniv, ← measure_add_measure_compl hms, hcompl, add_zero]
    exact lt_of_lt_of_le zero_lt_one hle
  · exact iteratedDeriv_three_radialProfile_one_dim_pos h hss hc he hr

end GeneralThirdDeriv

/-! ### Section 4: Inflection-point geometry, convexity, and critical-point characterization -/

section InflectionGeometry

private lemma iterate_deriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    (deriv^[2] f) x = iteratedDeriv 2 f x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl

private lemma sub_le_norm_smul_sub {n : ℕ} {e y : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {r R₁ : ℝ} (hr : 0 < r) (hy : ‖y‖ ≤ R₁) : r - R₁ ≤ ‖r • e - y‖ := by
  have h1 : |r| - ‖y‖ ≤ ‖r • e - y‖ :=
    (le_abs_self (|r| - ‖y‖)).trans (by
      simpa [norm_smul, Real.norm_eq_abs, he] using abs_norm_sub_norm_le (r • e) y)
  rw [abs_of_pos hr] at h1; linarith

/-- Evenness of `iteratedDeriv 2 (radialProfile α β μ e)` on `ℝ`. -/
theorem iteratedDeriv_two_radialProfile_neg {n : ℕ} (α β : ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (e : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    iteratedDeriv 2 (radialProfile α β μ e) (-r) = iteratedDeriv 2 (radialProfile α β μ e) r := by
  have hcomp := iteratedDeriv_comp_neg 2 (radialProfile α β μ e) r
  have heven : (fun x : ℝ ↦ radialProfile α β μ e (-x)) = radialProfile α β μ e :=
    funext fun x ↦ radialProfile_neg α β hss e x
  rw [heven] at hcomp; simpa using hcomp.symm

/-- Strict monotonicity of the second radial derivative on `[0, ∞)` for `(n, α, β)` in
`InMainRange` and `μ ∈ \cP_c^{ss}(\mathbb{R}^n)`. -/
theorem iteratedDeriv_two_radialProfile_strictMonoOn_Ici_zero {n : ℕ} {α β : ℝ}
    (h : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    StrictMonoOn (iteratedDeriv 2 (radialProfile α β μ e)) (Ici 0) := by
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
    rw [h.beta_eq]
    exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (hcd2.continuous_iteratedDeriv 2 le_rfl).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [← iteratedDeriv_succ]
  exact iteratedDeriv_three_radialProfile_pos h hss hc he hx

/-- As `r → +∞`, the second radial derivative diverges to `+∞`. -/
theorem tendsto_iteratedDeriv_two_radialProfile_atTop {n : ℕ} {α β : ℝ}
    (h : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Tendsto (iteratedDeriv 2 (radialProfile α β μ e)) atTop atTop := by
  have := hc.isProbabilityMeasure
  have hα := h.two_lt_alpha
  obtain ⟨R₁, hR₁_nn, hsupp⟩ := hc.exists_support_subset_closedBall
  rw [h.beta_eq]
  have hlim : Tendsto (fun r : ℝ ↦ (r - R₁) ^ (α - 2) - 1) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < α - 2)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -R₁)))).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (R₁ + 1)] with r hr
  rw [iteratedDeriv_two_radialProfile_eq hα hc he r]
  have hint_nn := hc.integrable_continuous (continuous_shellSecondDerivIntegrand hα he r)
  have hpt : ∀ᵐ y ∂μ, (r - R₁) ^ (α - 2) ≤
      (α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) + ‖r • e - y‖ ^ (α - 2) := by
    filter_upwards [hc.ae_mem_support] with y hy
    have hnorm_ge := sub_le_norm_smul_sub he (by linarith : 0 < r)
      (mem_closedBall_zero_iff.mp (hsupp hy))
    have h1 := Real.rpow_le_rpow (by linarith) hnorm_ge (by linarith : 0 ≤ α - 2)
    have h2 : 0 ≤ (α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) := by positivity
    linarith
  have hint_le : (r - R₁) ^ (α - 2) ≤
      ∫ y, ((α - 2) * (r - ⟪y, e⟫) ^ 2 * ‖r • e - y‖ ^ (α - 4) + ‖r • e - y‖ ^ (α - 2)) ∂μ := by
    calc (r - R₁) ^ (α - 2) = ∫ _y : EuclideanSpace ℝ (Fin n), (r - R₁) ^ (α - 2) ∂μ := by
          simp [probReal_univ]
      _ ≤ _ := integral_mono_ae (integrable_const _) hint_nn hpt
  linarith

/-- Vanishing of the first radial derivative at `0`: `deriv (radialProfile α β μ e) 0 = 0`. -/
theorem deriv_radialProfile_zero_at_zero {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    deriv (radialProfile α β μ e) 0 = 0 := by
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
    rw [h.beta_eq]
    exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
  have hd : HasDerivAt (radialProfile α β μ e) (deriv (radialProfile α β μ e) 0) 0 :=
    (hcd2.differentiable (by decide)).differentiableAt.hasDerivAt
  have hd' : HasDerivAt (radialProfile α β μ e) (deriv (radialProfile α β μ e) 0) (-0) := by
    rwa [neg_zero]
  have hd_neg : HasDerivAt (fun x ↦ radialProfile α β μ e (-x))
      (-deriv (radialProfile α β μ e) 0) 0 :=
    (hd'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  have heven : (fun x : ℝ ↦ radialProfile α β μ e (-x)) = radialProfile α β μ e :=
    funext fun x ↦ radialProfile_neg α β hss e x
  rw [heven] at hd_neg
  linarith [hd.unique hd_neg]

/-- As `r → +∞`, the first radial derivative diverges to `+∞`. -/
theorem tendsto_deriv_radialProfile_atTop {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    Tendsto (deriv (radialProfile α β μ e)) atTop atTop := by
  have := hc.isProbabilityMeasure
  have hcent := hss.isCentered_of_hasCompactSupportMeasure hc
  have hα := h.two_lt_alpha
  obtain ⟨R₁, hR₁_nn, hsupp⟩ := hc.exists_support_subset_closedBall
  rw [h.beta_eq]
  have hlim_pow : Tendsto (fun r : ℝ ↦ (r - R₁) ^ (α - 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 2)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -R₁)))
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -(2 * R₁))))
  filter_upwards [eventually_ge_atTop (R₁ + 1),
    hlim_pow.eventually (eventually_ge_atTop (2 : ℝ))] with r hr hr_pow
  rw [deriv_radialProfile_eq hα hcent hc he r]
  have hint_f : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2)) μ :=
    hc.integrable_continuous (((continuous_const.sub (continuous_id.inner continuous_const)).mul
      ((continuous_const.sub continuous_id).norm.rpow_const fun _ ↦ Or.inr (by linarith))))
  have hpt : ∀ᵐ y ∂μ, (r - R₁) ^ (α - 1) ≤ (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2) := by
    filter_upwards [hc.ae_mem_support] with y hy
    have hy_le : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.mp (hsupp hy)
    have hin_le : ⟪y, e⟫ ≤ R₁ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm y e).trans (by simpa [he] using hy_le))
    have hnorm_ge := sub_le_norm_smul_sub he (by linarith : 0 < r) hy_le
    have hr1_pos : 0 < r - R₁ := by linarith
    calc (r - R₁) ^ (α - 1) = (r - R₁) * (r - R₁) ^ (α - 2) := by
          rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hr1_pos, Real.rpow_one]
      _ ≤ (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2) :=
          mul_le_mul (by linarith) (Real.rpow_le_rpow hr1_pos.le hnorm_ge (by linarith))
            (Real.rpow_nonneg hr1_pos.le _) (by linarith)
  have hint_le : (r - R₁) ^ (α - 1) ≤ ∫ y, (r - ⟪y, e⟫) * ‖r • e - y‖ ^ (α - 2) ∂μ := by
    calc (r - R₁) ^ (α - 1) = ∫ _y : EuclideanSpace ℝ (Fin n), (r - R₁) ^ (α - 1) ∂μ := by
          simp [probReal_univ]
      _ ≤ _ := integral_mono_ae (integrable_const _) hint_f hpt
  have hr1_pos : 0 < r - R₁ := by linarith
  have hpow2 : 2 * (r - R₁) ≤ (r - R₁) ^ (α - 1) := by
    calc 2 * (r - R₁) ≤ (r - R₁) ^ (α - 2) * (r - R₁) :=
          mul_le_mul_of_nonneg_right hr_pow hr1_pos.le
      _ = (r - R₁) ^ (α - 1) := by
          rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hr1_pos, Real.rpow_one]
  dsimp only [id]; linarith

/-- Global strict convexity of `radialProfile α β μ e` on `ℝ` when `0 ≤ iteratedDeriv 2 f 0`. -/
theorem strictConvexOn_univ_radialProfile_of_deriv2_nonneg {n : ℕ} {α β : ℝ}
    (h : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (h0 : 0 ≤ iteratedDeriv 2 (radialProfile α β μ e) 0) :
    StrictConvexOn ℝ univ (radialProfile α β μ e) := by
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
    rw [h.beta_eq]
    exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
  have hmono := iteratedDeriv_two_radialProfile_strictMonoOn_Ici_zero h hss hc he
  have hpos_Ioi : ∀ x ∈ interior (Ici (0 : ℝ)), 0 < (deriv^[2] (radialProfile α β μ e)) x := by
    intro x hx; rw [interior_Ici] at hx
    rw [iterate_deriv_two_eq]; exact lt_of_le_of_lt h0 (hmono (mem_Ici.mpr le_rfl) hx.le hx)
  have hpos_Iio : ∀ x ∈ interior (Iic (0 : ℝ)), 0 < (deriv^[2] (radialProfile α β μ e)) x := by
    intro x hx; rw [interior_Iic] at hx
    rw [iterate_deriv_two_eq, ← iteratedDeriv_two_radialProfile_neg α β hss e x]
    exact lt_of_le_of_lt h0 (hmono (mem_Ici.mpr le_rfl) (by simp [hx.le]) (neg_pos.mpr hx))
  have hsc_Ici := strictConvexOn_of_deriv2_pos (convex_Ici 0) hcd2.continuous.continuousOn hpos_Ioi
  have hsc_Iic := strictConvexOn_of_deriv2_pos (convex_Iic 0) hcd2.continuous.continuousOn hpos_Iio
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (radialProfile α β μ e) x := fun x ↦
    (hcd2.differentiable (by decide)).differentiableAt
  have hm_Ici := hsc_Ici.strictMonoOn_deriv fun x _ ↦ hdiff x
  have hm_Iic := hsc_Iic.strictMonoOn_deriv fun x _ ↦ hdiff x
  have hderiv_mono : StrictMono (deriv (radialProfile α β μ e)) := by
    intro x y hxy
    rcases le_total 0 x with hx | hx
    · exact hm_Ici hx (hx.trans hxy.le) hxy
    · rcases le_total y 0 with hy | hy
      · exact hm_Iic hx hy hxy
      · rcases hx.eq_or_lt with rfl | hx_lt
        · exact hm_Ici (mem_Ici.mpr le_rfl) hy hxy
        · exact (hm_Iic hx_lt.le (mem_Iic.mpr le_rfl) hx_lt).trans_le
            (hm_Ici.monotoneOn (mem_Ici.mpr le_rfl) hy hy)
  exact hderiv_mono.strictConvexOn_univ_of_deriv hcd2.continuous

private lemma exists_pos_inflectionRadius_of_deriv2_neg {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (h0 : iteratedDeriv 2 (radialProfile α β μ e) 0 < 0) :
    ∃ R : ℝ, 0 < R ∧
      StrictConcaveOn ℝ (Icc (-R) R) (radialProfile α β μ e) ∧
      StrictConvexOn ℝ (Ici R) (radialProfile α β μ e) ∧
      StrictConvexOn ℝ (Iic (-R)) (radialProfile α β μ e) := by
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
    rw [h.beta_eq]
    exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
  let g₂ : ℝ → ℝ := iteratedDeriv 2 (radialProfile α β μ e)
  have hg₂_cont : Continuous g₂ := hcd2.continuous_iteratedDeriv 2 le_rfl
  have hmono := iteratedDeriv_two_radialProfile_strictMonoOn_Ici_zero h hss hc he
  have hlim := tendsto_iteratedDeriv_two_radialProfile_atTop h hc he
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim 1)
  let M := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hgM : 0 ≤ g₂ M := by linarith [hB M (le_max_left _ _)]
  obtain ⟨R, hR_mem, hR_zero⟩ := intermediate_value_Icc hM0 hg₂_cont.continuousOn ⟨h0.le, hgM⟩
  have hR_pos : 0 < R := lt_of_le_of_ne hR_mem.1 fun hR0 ↦ by rw [← hR0] at hR_zero; linarith
  refine ⟨R, hR_pos, ?_, ?_, ?_⟩
  · refine strictConcaveOn_of_deriv2_neg (convex_Icc (-R) R) hcd2.continuous.continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [iterate_deriv_two_eq]
    rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
    · have hneg : -x ∈ Ioo 0 R := ⟨neg_pos.mpr hx_lt, by linarith [hx.1]⟩
      rw [← iteratedDeriv_two_radialProfile_neg α β hss e x]
      exact (hmono hneg.1.le hR_mem.1 hneg.2).trans_eq hR_zero
    · exact h0
    · exact (hmono hx_gt.le hR_mem.1 hx.2).trans_eq hR_zero
  · refine strictConvexOn_of_deriv2_pos (convex_Ici R) hcd2.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [iterate_deriv_two_eq, ← hR_zero]
    exact hmono hR_mem.1 (hR_pos.le.trans hx.le) hx
  · refine strictConvexOn_of_deriv2_pos (convex_Iic (-R)) hcd2.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Iic, mem_Iio] at hx
    rw [iterate_deriv_two_eq, ← iteratedDeriv_two_radialProfile_neg α β hss e x, ← hR_zero]
    exact hmono hR_mem.1 (mem_Ici.mpr (by linarith)) (by linarith)

/-- Existence of a unique inflection radius `R ≥ 0` such that `radialProfile α β μ e` is strictly
concave on `[-R, R]` and strictly convex on `[R, ∞)` and `(-∞, -R]`. -/
theorem exists_inflectionRadius_radialProfile {n : ℕ} {α β : ℝ} (h : InMainRange n α β)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hss : IsSphericallySymmetric μ)
    (hc : HasCompactSupportMeasure μ) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ R : ℝ, 0 ≤ R ∧
      StrictConcaveOn ℝ (Icc (-R) R) (radialProfile α β μ e) ∧
      StrictConvexOn ℝ (Ici R) (radialProfile α β μ e) ∧
      StrictConvexOn ℝ (Iic (-R)) (radialProfile α β μ e) := by
  by_cases h0 : 0 ≤ iteratedDeriv 2 (radialProfile α β μ e) 0
  · have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
      rw [h.beta_eq]
      exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · exact strictConcaveOn_of_deriv2_neg (convex_Icc (-0) 0) hcd2.continuous.continuousOn (by simp)
    · exact (strictConvexOn_univ_radialProfile_of_deriv2_nonneg h hss hc he h0).subset
        (subset_univ _) (convex_Ici 0)
    · rw [neg_zero]
      exact (strictConvexOn_univ_radialProfile_of_deriv2_nonneg h hss hc he h0).subset
        (subset_univ _) (convex_Iic 0)
  · obtain ⟨R, hR_pos, h1, h2, h3⟩ :=
      exists_pos_inflectionRadius_of_deriv2_neg h hss hc he (lt_of_not_ge h0)
    exact ⟨R, hR_pos.le, h1, h2, h3⟩

/-- When `iteratedDeriv 2 (radialProfile α β μ e) 0 < 0`, there is a unique positive critical
radius `r_star > 0` where `deriv (radialProfile α β μ e) r_star = 0`, and `r_star` is the strict
global minimizer of `radialProfile α β μ e` on `[0, ∞)`. -/
theorem exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg {n : ℕ} {α β : ℝ}
    (h : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (h0 : iteratedDeriv 2 (radialProfile α β μ e) 0 < 0) :
    ∃! r_star : ℝ, 0 < r_star ∧ deriv (radialProfile α β μ e) r_star = 0 := by
  have hcd2 : ContDiff ℝ 2 (radialProfile α β μ e) := by
    rw [h.beta_eq]
    exact contDiff_two_radialProfile_of_hasCompactSupportMeasure rfl h.two_lt_alpha hc he
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (radialProfile α β μ e) x := fun x ↦
    (hcd2.differentiable (by decide)).differentiableAt
  obtain ⟨R, hR_pos, hscave_full, hsconv, _⟩ :=
    exists_pos_inflectionRadius_of_deriv2_neg h hss hc he h0
  have hscave : StrictConcaveOn ℝ (Icc 0 R) (radialProfile α β μ e) :=
    hscave_full.subset (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) (convex_Icc 0 R)
  have hanti_Icc := hscave.strictAntiOn_deriv fun x _ ↦ hdiff x
  have hmono_Ici := hsconv.strictMonoOn_deriv fun x _ ↦ hdiff x
  have hd0 := deriv_radialProfile_zero_at_zero h hss hc he
  have hdR_neg : deriv (radialProfile α β μ e) R < 0 := by
    rw [← hd0]; exact hanti_Icc (left_mem_Icc.mpr hR_pos.le) (right_mem_Icc.mpr hR_pos.le) hR_pos
  have hd_cont : Continuous (deriv (radialProfile α β μ e)) :=
    (hcd2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).continuous_deriv le_rfl
  obtain ⟨r_star, hr_mem, hr_zero⟩ := intermediate_value_Ici hd_cont.continuousOn
    (tendsto_deriv_radialProfile_atTop h hss hc he) hdR_neg.le
  have hr_gt_R : R < r_star := lt_of_le_of_ne hr_mem fun hEq ↦ by rw [← hEq] at hr_zero; linarith
  refine ⟨r_star, ⟨hR_pos.trans hr_gt_R, hr_zero⟩, ?_⟩
  rintro r ⟨hr_pos, hr_eq⟩
  by_contra hne
  rcases lt_trichotomy r r_star with hlt | rfl | hgt
  · rcases le_or_gt r R with hrR | hrR
    · have : deriv (radialProfile α β μ e) r < 0 := by
        rw [← hd0]; exact hanti_Icc (left_mem_Icc.mpr hR_pos.le) ⟨hr_pos.le, hrR⟩ hr_pos
      linarith
    · have : deriv (radialProfile α β μ e) r < deriv (radialProfile α β μ e) r_star :=
        hmono_Ici hrR.le hr_mem hlt
      linarith
  · exact hne rfl
  · have : deriv (radialProfile α β μ e) r_star < deriv (radialProfile α β μ e) r :=
      hmono_Ici hr_mem (hr_mem.trans hgt.le) hgt
    linarith

end InflectionGeometry

/-! ### Section 5: Non-vacuity witnesses on `Fin 2` -/

section Witnesses

private lemma integrable_sphere_coord_sq (i : Fin 2) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ((u : EuclideanSpace ℝ (Fin 2)) i) ^ 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ ?_)
  have := PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 2)) i
  rw [norm_eq_of_mem_sphere u, Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs, abs_pow]
  nlinarith [abs_nonneg ((u : EuclideanSpace ℝ (Fin 2)) i)]

/-- Non-vacuity witness on `Fin 2` at `(n, α, β) = (2, 3, 2)` for `μ = sphericalShell 2 1`:
`f''(0) = 1 / 2 > 0`, so `radialProfile 3 2 (sphericalShell 2 1) e₀` is globally strictly convex
(inflection radius `R = 0`). -/
theorem radialProfile_sphericalShell_one_fin_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := sphericalShell 2 1
    InMainRange 2 3 2 ∧ IsSphericallySymmetric μ ∧ HasCompactSupportMeasure μ ∧
      iteratedDeriv 2 (radialProfile 3 2 μ e₀) 0 = 1 / 2 ∧
      StrictConvexOn ℝ univ (radialProfile 3 2 μ e₀) := by
  intro e₀ μ
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_unit
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let swap2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearIsometryEquiv.ofBounds
      { toFun := fun (x : EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 ![x 1, x 0]
        invFun := fun (x : EuclideanSpace ℝ (Fin 2)) ↦ WithLp.toLp 2 ![x 1, x 0]
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun x ↦ by ext i; fin_cases i <;> simp
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp; linarith)
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp; linarith)).symm
  have hint_swap : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ∂σ =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ∂σ := by
    let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Subtype.map swap2 fun x hx ↦ by simpa using hx
    have hmap := integral_map (μ := σ) (φ := g)
      (swap2.continuous.measurable.subtype_map _).aemeasurable
      (by fun_prop : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2).aestronglyMeasurable
    rw [swap2.map_uniformSphereMeasure] at hmap
    rw [hmap]; refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have h0 : (g u : EuclideanSpace ℝ (Fin 2)) 0 = (u : EuclideanSpace ℝ (Fin 2)) 1 := rfl
    simp_rw [h0]
  have hint_sum : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2) ∂σ = 1 := by
    have hpt : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((u : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 :=
      fun u ↦ by
        have hsq : ‖(u : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [norm_eq_of_mem_sphere u, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp_rw [hpt]; simp [probReal_univ]
  have hint0 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ∂σ = 1 / 2 := by
    rw [integral_add (integrable_sphere_coord_sq 0) (integrable_sphere_coord_sq 1),
      ← hint_swap] at hint_sum; linarith
  have hd2_zero : iteratedDeriv 2 (radialProfile 3 2 μ e₀) 0 = 1 / 2 := by
    rw [iteratedDeriv_two_radialProfile_eq (by norm_num)
      (hasCompactSupportMeasure_sphericalShell 2 1) he₀ 0,
      integral_sphericalShell 1 (by fun_prop : Measurable _).aestronglyMeasurable]
    have hcongr : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((3 - 2) * (0 - ⟪(1 : ℝ) • (u : EuclideanSpace ℝ (Fin 2)), e₀⟫) ^ 2 *
          ‖(0 : ℝ) • e₀ - (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 2))‖ ^ ((3 : ℝ) - 4) +
        ‖(0 : ℝ) • e₀ - (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 2))‖ ^ ((3 : ℝ) - 2)) ∂σ =
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (((u : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + 1) ∂σ := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hin : ⟪(u : EuclideanSpace ℝ (Fin 2)), e₀⟫ = (u : EuclideanSpace ℝ (Fin 2)) 0 := by
        rw [real_inner_comm]; simp [e₀, EuclideanSpace.inner_single_left]
      simp [e₀, norm_eq_of_mem_sphere u, hin]; ring
    rw [hcongr, integral_add (integrable_sphere_coord_sq 0) (integrable_const 1),
      integral_const, probReal_univ, one_smul, hint0]; ring
  have hr : InMainRange 2 3 2 := by norm_num [inMainRange_iff]
  exact ⟨hr, isSphericallySymmetric_sphericalShell 2 1, hasCompactSupportMeasure_sphericalShell 2 1,
    hd2_zero, strictConvexOn_univ_radialProfile_of_deriv2_nonneg hr
      (isSphericallySymmetric_sphericalShell 2 1) (hasCompactSupportMeasure_sphericalShell 2 1)
      he₀ (by linarith)⟩

/-- Non-vacuity witness on `Fin 2` at `(n, α, β) = (2, 3, 2)` for `μ = Measure.dirac 0`:
`f''(0) = -1 < 0`, yielding a strictly positive inflection radius `R > 0` and unique positive
critical radius `r_star = 1`. -/
theorem radialProfile_dirac_zero_fin_two_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    InMainRange 2 3 2 ∧ IsSphericallySymmetric μ ∧ HasCompactSupportMeasure μ ∧
      iteratedDeriv 2 (radialProfile 3 2 μ e₀) 0 = -1 ∧
      ∃! r_star : ℝ, 0 < r_star ∧ deriv (radialProfile 3 2 μ e₀) r_star = 0 := by
  intro e₀ μ
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_unit
  have hd2_zero : iteratedDeriv 2 (radialProfile 3 2 μ e₀) 0 = -1 := by
    rw [iteratedDeriv_two_radialProfile_eq (by norm_num) (hasCompactSupportMeasure_dirac 0) he₀ 0]
    simp; norm_num
  have hr : InMainRange 2 3 2 := by norm_num [inMainRange_iff]
  exact ⟨hr, isSphericallySymmetric_dirac_zero 2, hasCompactSupportMeasure_dirac 0, hd2_zero,
    exists_unique_pos_deriv_radialProfile_eq_zero_of_deriv2_neg hr
      (isSphericallySymmetric_dirac_zero 2) (hasCompactSupportMeasure_dirac 0) he₀
      (by linarith)⟩

end Witnesses

end Papers.arxiv_2107_11718

