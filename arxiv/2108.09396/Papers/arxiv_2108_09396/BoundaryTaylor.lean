module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered-Grid Ghost-Cell Extrapolation and Boundary Taylor Analysis (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the 1D staggered-grid Dirichlet ghost-cell linear
extrapolation, boundary 3-point second-difference stencil, fourth-order Lagrange Taylor expansion,
zero-order boundary inconsistency (`3 / 4` factor), first-order consistency after `4 / 3` scaling,
and cubic discrepancy witness from Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L.
Fogelson, *Immersed boundary simulations of cell-cell interactions in whole blood*
(`arXiv:2108.09396`, Appendix A).

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

* `ghostValue`, `ghostValue_def`, `ghostValue_apply`, `boundarySecondDiff`,
  `boundarySecondDiff_def`, `boundarySecondDiff_apply`.
* `ghost_secondDiff_eq_boundarySecondDiff`, `quadraticGhost_secondDiff_eq`.
* `isBigO_boundarySecondDiff_numerator`, `isBigO_boundarySecondDiff_taylor`,
  `tendsto_boundarySecondDiff`, `isBigO_scaled_boundarySecondDiff`,
  `boundarySecondDiff_cubic_ne_printed`.

## Source correspondence

* `correction.tex` (Appendix A):
  * `\eqref{eq:ghost}`: `ghostValue`.
  * `\eqref{eq:disc-lap}`: `boundarySecondDiff`, `ghost_secondDiff_eq_boundarySecondDiff`,
    `quadraticGhost_secondDiff_eq`.
  * `\eqref{eq:expansion}`: `isBigO_boundarySecondDiff_numerator`,
    `isBigO_boundarySecondDiff_taylor`, `tendsto_boundarySecondDiff`,
    `isBigO_scaled_boundarySecondDiff`, `boundarySecondDiff_cubic_ne_printed`.

## Formalization Notes

* `correction.tex`, Eq. `\eqref{eq:expansion}`: in the third-order
  term of the Taylor expansion of `u(y₀ + h)` about `y₀ = h / 2`, the source prints
  `-\frac{h^3}{6} u_{yyy}` rather than `+\frac{h^3}{6} u_{yyy}`, yielding
  `-\frac{5h}{24} u_{yyy}` in place of `+\frac{h}{8} u_{yyy}`
  (`boundarySecondDiff_cubic_ne_printed`). The leading `\frac{3}{4} u_{yy}` coefficient and
  `O(h)` consistency after `4 / 3` scaling are unaffected.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2108_09396

/-! ### 1. 1D Ghost-Cell Extrapolation and Boundary Taylor Asymptotics -/

section BoundaryTaylorError

/-- Linear ghost-cell extrapolation `u_{-1} = 2 γ - u₀` from boundary datum `γ` and nearest
interior cell-center value `u₀`. -/
def ghostValue (γ u₀ : ℝ) : ℝ := 2 * γ - u₀

/-- Definitional expansion of `ghostValue`. -/
theorem ghostValue_def : ghostValue = fun γ u₀ ↦ 2 * γ - u₀ := by rfl

@[simp, grind =] theorem ghostValue_apply (γ u₀ : ℝ) :
    ghostValue γ u₀ = 2 * γ - u₀ := by rfl

/-- Boundary 3-point second-difference stencil `(2 γ - 3 u₀ + u₁) / h²` induced by linear
ghost-cell extrapolation. -/
noncomputable def boundarySecondDiff (h γ u₀ u₁ : ℝ) : ℝ := (2 * γ - 3 * u₀ + u₁) / h ^ 2

/-- Definitional expansion of `boundarySecondDiff`. -/
theorem boundarySecondDiff_def :
    boundarySecondDiff = fun h γ u₀ u₁ ↦ (2 * γ - 3 * u₀ + u₁) / h ^ 2 := by rfl

@[simp, grind =] theorem boundarySecondDiff_apply (h γ u₀ u₁ : ℝ) :
    boundarySecondDiff h γ u₀ u₁ = (2 * γ - 3 * u₀ + u₁) / h ^ 2 := by rfl

/-- Substituting `ghostValue γ u₀` into the standard 3-point second difference yields
`boundarySecondDiff h γ u₀ u₁`. -/
theorem ghost_secondDiff_eq_boundarySecondDiff (h γ u₀ u₁ : ℝ) :
    (ghostValue γ u₀ - 2 * u₀ + u₁) / h ^ 2 = boundarySecondDiff h γ u₀ u₁ := by
  rw [ghostValue_apply, boundarySecondDiff_apply]
  ring

/-- Quadratic ghost-cell extrapolation `(8 / 3) γ - 2 u₀ + (1 / 3) u₁` scales the boundary second
difference by `4 / 3`, modifying the off-diagonal weight of `u₁`. -/
theorem quadraticGhost_secondDiff_eq (h γ u₀ u₁ : ℝ) :
    (((8 / 3 : ℝ) * γ - 2 * u₀ + (1 / 3 : ℝ) * u₁) - 2 * u₀ + u₁) / h ^ 2 =
      (4 / 3 : ℝ) * boundarySecondDiff h γ u₀ u₁ := by
  rw [boundarySecondDiff_apply]
  ring

private lemma taylor3_lagrange_at {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) {x₀ x : ℝ} (hne : x₀ ≠ x) :
    ∃ ξ ∈ Set.uIoo x₀ x,
      u x - (u x₀ + (x - x₀) * iteratedDeriv 1 u x₀ +
          (x - x₀) ^ 2 / 2 * iteratedDeriv 2 u x₀ +
          (x - x₀) ^ 3 / 6 * iteratedDeriv 3 u x₀) =
        iteratedDeriv 4 u ξ * (x - x₀) ^ 4 / 24 := by
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := u) (n := 3)
    hne hu.contDiffOn
  have hs : UniqueDiffOn ℝ (Set.uIcc x₀ x) := uniqueDiffOn_uIcc hne
  have hid : ∀ k ≤ 3, iteratedDerivWithin k u (Set.uIcc x₀ x) x₀ = iteratedDeriv k u x₀ :=
    fun k hk ↦ by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
      exact congrArg (fun T ↦ T fun _ ↦ (1 : ℝ))
        (iteratedFDerivWithin_eq_iteratedFDeriv hs
          ((hu.of_le (by exact_mod_cast (by omega : k ≤ 4))).contDiffAt) Set.left_mem_uIcc)
  have htay : taylorWithinEval u 3 (Set.uIcc x₀ x) x₀ x =
      u x₀ + (x - x₀) * iteratedDeriv 1 u x₀ +
        (x - x₀) ^ 2 / 2 * iteratedDeriv 2 u x₀ +
        (x - x₀) ^ 3 / 6 * iteratedDeriv 3 u x₀ := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, iteratedDerivWithin_zero, hid 1 (by omega), hid 2 (by omega),
      hid 3 (by omega), smul_eq_mul]
    norm_num; ring
  rw [htay] at hlag
  have hfac4 : ((Nat.factorial (3 + 1) : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac4] at hlag
  exact ⟨ξ, hξ, hlag⟩

/-- Undivided fourth-order Taylor expansion of the boundary stencil numerator `2 u(0) - 3 u(h/2) +
u(3h/2)` about `h / 2` on `𝓝 0` for `ContDiff ℝ 4 u`. -/
theorem isBigO_boundarySecondDiff_numerator {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    (fun h : ℝ ↦ (2 * u 0 - 3 * u (h / 2) + u (3 * h / 2)) -
      ((3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) * h ^ 2 +
        (1 / 8 : ℝ) * iteratedDeriv 3 u (h / 2) * h ^ 3)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
  have hc4 : Continuous (iteratedDeriv 4 u) := hu.continuous_iteratedDeriv 4 (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc4.norm.continuousOn
  let C : ℝ := (max M 0 / 8 + max M 0) / 24
  refine Asymptotics.isBigO_iff.mpr ⟨C, Metric.eventually_nhds_iff.mpr
    ⟨(1 / 2 : ℝ), by norm_num, fun h hh ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hh
  rcases eq_or_ne h 0 with rfl | hh0
  · simp [Real.norm_eq_abs]; ring
  · have habs := abs_le.mp hh.le
    obtain ⟨ξ₁, hξ₁, hr₁⟩ := taylor3_lagrange_at (x₀ := h / 2) (x := 0) hu
      (div_ne_zero hh0 two_ne_zero)
    obtain ⟨ξ₂, hξ₂, hr₂⟩ := taylor3_lagrange_at (x₀ := h / 2) (x := 3 * h / 2) hu
      (fun heq ↦ hh0 (by linarith))
    have hξ₁_icc : ξ₁ ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (Set.Ioo_subset_Icc_self hξ₁)
    have hξ₂_icc : ξ₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (Set.Ioo_subset_Icc_self hξ₂)
    have hm₁ : |iteratedDeriv 4 u ξ₁| ≤ max M 0 :=
      (hM ⟨ξ₁, hξ₁_icc, rfl⟩).trans (le_max_left _ _)
    have hm₂ : |iteratedDeriv 4 u ξ₂| ≤ max M 0 :=
      (hM ⟨ξ₂, hξ₂_icc, rfl⟩).trans (le_max_left _ _)
    have hid : (2 * u 0 - 3 * u (h / 2) + u (3 * h / 2)) -
        ((3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) * h ^ 2 +
          (1 / 8 : ℝ) * iteratedDeriv 3 u (h / 2) * h ^ 3) =
        ((iteratedDeriv 4 u ξ₁ / 8 + iteratedDeriv 4 u ξ₂) / 24) * h ^ 4 := by
      linear_combination 2 * hr₁ + hr₂
    have h4nn : 0 ≤ h ^ 4 := by positivity
    rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h4nn]
    have hcoeff : |(iteratedDeriv 4 u ξ₁ / 8 + iteratedDeriv 4 u ξ₂) / 24| ≤ C := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      calc |iteratedDeriv 4 u ξ₁ / 8 + iteratedDeriv 4 u ξ₂|
          ≤ |iteratedDeriv 4 u ξ₁ / 8| + |iteratedDeriv 4 u ξ₂| := abs_add_le _ _
        _ = |iteratedDeriv 4 u ξ₁| / 8 + |iteratedDeriv 4 u ξ₂| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        _ ≤ max M 0 / 8 + max M 0 := add_le_add (div_le_div_of_nonneg_right hm₁ (by norm_num)) hm₂
    exact mul_le_mul_of_nonneg_right hcoeff h4nn

/-- Exact `O(h²)` Taylor expansion of `boundarySecondDiff` about `y₀ = h / 2` along
`𝓝[≠] 0` for `ContDiff ℝ 4 u`. -/
theorem isBigO_boundarySecondDiff_taylor {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    (fun h : ℝ ↦ boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) -
      ((3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) + (h / 8) * iteratedDeriv 3 u (h / 2)))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have hnum := (isBigO_boundarySecondDiff_numerator hu).mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-2 : ℤ)) (𝓝[≠] 0)).mul hnum).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [boundarySecondDiff_apply, zpow_neg, zpow_ofNat]; field_simp
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [zpow_neg, zpow_ofNat]; field_simp

/-- Zero-order convergence of the boundary second difference with linear ghost extrapolation:
`boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) → (3 / 4) u''(0)` as `h → 0`, `h ≠ 0`. -/
theorem tendsto_boundarySecondDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    Tendsto (fun h : ℝ ↦ boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)))
      (𝓝[≠] 0) (𝓝 ((3 / 4 : ℝ) * iteratedDeriv 2 u 0)) := by
  have hrem : Tendsto (fun h : ℝ ↦
      boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) -
        ((3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) + (h / 8) * iteratedDeriv 3 u (h / 2)))
      (𝓝[≠] 0) (𝓝 0) :=
    (isBigO_boundarySecondDiff_taylor hu).trans_tendsto
      (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp))
  have hc2 : Continuous (fun h : ℝ ↦ (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2)) :=
    continuous_const.mul
      ((hu.continuous_iteratedDeriv 2 (by norm_num)).comp (continuous_id.div_const 2))
  have hc3 : Continuous (fun h : ℝ ↦ (h / 8) * iteratedDeriv 3 u (h / 2)) :=
    (continuous_id.div_const 8).mul
      ((hu.continuous_iteratedDeriv 3 (by norm_num)).comp (continuous_id.div_const 2))
  have hmain : Tendsto (fun h : ℝ ↦
      (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) + (h / 8) * iteratedDeriv 3 u (h / 2))
      (𝓝[≠] 0) (𝓝 ((3 / 4 : ℝ) * iteratedDeriv 2 u 0)) := by
    have ht : Tendsto (fun h : ℝ ↦
        (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) + (h / 8) * iteratedDeriv 3 u (h / 2))
        (𝓝 0) (𝓝 ((3 / 4 : ℝ) * iteratedDeriv 2 u (0 / 2) +
          (0 / 8 : ℝ) * iteratedDeriv 3 u (0 / 2))) :=
      (hc2.add hc3).tendsto 0
    have hval : (3 / 4 : ℝ) * iteratedDeriv 2 u (0 / 2) +
        (0 / 8 : ℝ) * iteratedDeriv 3 u (0 / 2) = (3 / 4 : ℝ) * iteratedDeriv 2 u 0 := by simp
    rw [hval] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  simpa using hrem.add hmain

/-- First-order consistency after scaling the boundary second difference by `4 / 3`:
`(4 / 3) * boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) - u''(h / 2) = O(h)` on `𝓝[≠] 0`.
-/
theorem isBigO_scaled_boundarySecondDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    (fun h : ℝ ↦ (4 / 3 : ℝ) * boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) -
      iteratedDeriv 2 u (h / 2)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
  have hsq : (fun h : ℝ ↦ h ^ 2) =O[𝓝[≠] 0] (fun h : ℝ ↦ h) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)]
      with h (hh : dist h 0 < 1)
    rw [Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul, sq]
    exact mul_le_of_le_one_left (abs_nonneg h) hh.le
  have h1 := ((isBigO_boundarySecondDiff_taylor hu).const_mul_left (4 / 3 : ℝ)).trans hsq
  have hc3 : Continuous (fun h : ℝ ↦ (1 / 6 : ℝ) * iteratedDeriv 3 u (h / 2)) :=
    continuous_const.mul
      ((hu.continuous_iteratedDeriv 3 (by norm_num)).comp (continuous_id.div_const 2))
  have hbnd : (fun h : ℝ ↦ (1 / 6 : ℝ) * iteratedDeriv 3 u (h / 2)) =O[𝓝[≠] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr
      ⟨‖(1 / 6 : ℝ) * iteratedDeriv 3 u (0 / 2)‖ + 1, ?_⟩
    have hev : ∀ᶠ h : ℝ in 𝓝 0,
        ‖(1 / 6 : ℝ) * iteratedDeriv 3 u (h / 2)‖ < ‖(1 / 6 : ℝ) * iteratedDeriv 3 u (0 / 2)‖ + 1 :=
      (hc3.continuousAt.norm).eventually_lt continuousAt_const
        (lt_add_one ‖(1 / 6 : ℝ) * iteratedDeriv 3 u (0 / 2)‖)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with h hh
    simpa using hh.le
  have h2 : (fun h : ℝ ↦ h * ((1 / 6 : ℝ) * iteratedDeriv 3 u (h / 2))) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h) := by
    simpa using (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝[≠] 0)).mul hbnd
  refine (h1.add h2).congr_left fun h ↦ by ring

/-- Cubic discrepancy witness: on `u(y) = y ^ 3` at any `h ≠ 0`, `boundarySecondDiff` equals
`(3 / 4) u''(h / 2) + (h / 8) u'''(h / 2) = 3 h`, whereas the third-order formula with `-5h / 24`
evaluates to `h ≠ 3 h`. -/
theorem boundarySecondDiff_cubic_ne_printed {h : ℝ} (hh : h ≠ 0) :
    let u : ℝ → ℝ := fun y ↦ y ^ 3
    iteratedDeriv 2 u (h / 2) = 3 * h ∧
      iteratedDeriv 3 u (h / 2) = 6 ∧
      boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) =
        (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) + (h / 8) * iteratedDeriv 3 u (h / 2) ∧
      boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) = 3 * h ∧
      (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) - (5 * h / 24) * iteratedDeriv 3 u (h / 2) = h ∧
      boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) ≠
        (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) - (5 * h / 24) * iteratedDeriv 3 u (h / 2) := by
  intro u
  have hval2 : iteratedDeriv 2 u (h / 2) = 3 * h := by
    change iteratedDeriv 2 (· ^ 3) (h / 2) = 3 * h
    rw [iteratedDeriv_pow 3 2]; norm_num [Nat.descFactorial]; ring
  have hval3 : iteratedDeriv 3 u (h / 2) = 6 := by
    change iteratedDeriv 3 (· ^ 3) (h / 2) = 6
    rw [iteratedDeriv_pow 3 3]; norm_num [Nat.descFactorial]
  have hdiff : boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) = 3 * h := by
    simp only [u, boundarySecondDiff_apply]; field_simp; ring
  have hprinted : (3 / 4 : ℝ) * iteratedDeriv 2 u (h / 2) -
      (5 * h / 24) * iteratedDeriv 3 u (h / 2) = h := by rw [hval2, hval3]; ring
  refine ⟨hval2, hval3, ?_, hdiff, hprinted, ?_⟩
  · rw [hdiff, hval2, hval3]; ring
  · rw [hdiff, hprinted]; exact fun heq ↦ hh (by linarith)

end BoundaryTaylorError

end Papers.arxiv_2108_09396
