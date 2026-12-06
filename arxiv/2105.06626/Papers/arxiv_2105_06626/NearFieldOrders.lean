module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.SingleIonSolution
public import Papers.arxiv_2105_06626.AsymptoticTheta

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Boundary and `α ≥ 1` Near-Field Asymptotic Expansions

This module establishes the foundational near-field angle and trigonometric remainder machinery
together with the `λ → ∞` expansions of any family `u_λ` eventually solving `(1.05)–(1.06)` at the
boundary `r = 1` (`(2.05)`) and at `r_{p, α}^λ = 1 - p / λ ^ α` for `α > 2` (`(3.16)–(3.17)`),
`1 < α ≤ 2` (`(2.06)–(2.07)`), and `α = 1` (`(2.08)–(2.09)`), including the sharp `λ²` remainder
and disproof of the multiplicative `(2.06)` form at `(p, α) = (4, 2)`.

## Main declarations

* `Papers.arxiv_2105_06626.theorem_2_2_boundary_remainder`,
  `Papers.arxiv_2105_06626.theorem_2_2_boundary`: boundary expansion `(2.05)` and sharp `λ⁻¹`
  limit.
* `Papers.arxiv_2105_06626.theorem_2_2_a_val`, `Papers.arxiv_2105_06626.theorem_2_2_a_deriv`,
  `Papers.arxiv_2105_06626.theorem_2_2_a_deriv_diff`,
  `Papers.arxiv_2105_06626.theorem_2_2_a_deriv_blowup`: `α > 2` value/derivative expansions
  `(3.16)–(3.17)` and boundary slope matching.
* `Papers.arxiv_2105_06626.theorem_2_2_b1_lt_two`,
  `Papers.arxiv_2105_06626.theorem_2_2_b1_two_additive`,
  `Papers.arxiv_2105_06626.theorem_2_2_b1_two`,
  `Papers.arxiv_2105_06626.theorem_2_2_b1_two_eq_four`,
  `Papers.arxiv_2105_06626.eq_2_06_counterexample_at_four`,
  `Papers.arxiv_2105_06626.theorem_2_2_b2`: `1 < α ≤ 2` value/derivative expansions
  `(2.06)–(2.07)` and `(p, α) = (4, 2)` repair.
* `Papers.arxiv_2105_06626.theorem_2_2_c1`,
  `Papers.arxiv_2105_06626.theorem_2_2_c2`: `α = 1` value and derivative expansions
  `(2.08)–(2.09)` with cancellation of `λ⁰` terms.

## Source correspondence

* Equations `(2.05)`, `(2.06)`, `(2.07)`, `(2.08)`, `(2.09)`, `(3.12)–(3.19)`, and
  ``(a)–(c) in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

* In `(2.06)` (``(b1)) for `α = 2`, the multiplicative form `((p - 4) / λ)(1 + o_λ)`
  fails at `p = 4` because `u_λ(1 - 4 / λ²) - (2 log (1 / λ) + 2 log π)` behaves as `-π² / λ²`
  rather than `0`. Formalized via the additive form for all `p > 0`, the multiplicative form for
  `p ≠ 4`, the `λ²` limit at `p = 4`, and `eq_2_06_counterexample_at_four`.
-/

@[expose] public section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2105_06626

/-! ### Elementary Taylor bounds and asymptotic helpers -/

lemma cos_le_one_sub_sq_add_pow_four {x : ℝ} :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h0 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
    have hderiv : ∀ s ∈ interior (Ici (0 : ℝ)),
        HasDerivWithinAt f (Real.sin s - (s - s ^ 3 / 6)) (interior (Ici 0)) s := by
      intro s _
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / 2 + z ^ 4 / 24) (-s + s ^ 3 / 6) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).congr_deriv (by norm_num; ring)
      exact ((h1.sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)).hasDerivWithinAt
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hderiv
        fun s hs ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hs))
    have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, Real.cos_zero] at hle
    linarith
  rcases le_or_gt 0 x with hx | hx
  · exact h0 x hx
  · have h := h0 (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at h
    linarith [show (-x) ^ 4 = x ^ 4 by ring]

lemma sin_sub_id_add_cube_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x - (x - x ^ 3 / 6) ≤ x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (interior (Ici 0)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
    exact (h1.sub (Real.hasDerivAt_sin t)).hasDerivWithinAt
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop) hderiv
      fun _ _ ↦ sub_nonneg.mpr cos_le_one_sub_sq_add_pow_four
  have hle := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.sin_zero] at hle
  linarith

private lemma sin_pos_of_mem_Ioo_half {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_gt_three]))

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg] at hlog
  have hlog' : |-x + Real.log (1 + x)| ≤ |x| ^ 2 / (1 - |x|) := by simpa [pow_two] using hlog
  rw [show |-x + Real.log (1 + x)| = |Real.log (1 + x) - x| by ring_nf] at hlog'
  calc |Real.log (1 + x) - x| ≤ |x| ^ 2 / (1 - |x|) := hlog'
    _ ≤ |x| ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg |x|) (by norm_num) (by linarith)
    _ = 2 * x ^ 2 := by rw [sq_abs]; ring

lemma log_div_rpow_eq {c a lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    2 * Real.log (c / lam ^ a) = 2 * a * Real.log (1 / lam) + 2 * Real.log c := by
  rw [Real.log_div hc.ne' (Real.rpow_pos_of_pos hlam a).ne', Real.log_rpow hlam,
    one_div, Real.log_inv]; ring

lemma tendsto_rpow_neg_sub_atTop {a b : ℝ} (hab : a < b) :
    Tendsto (fun lam : ℝ ↦ lam ^ (a - b)) atTop (𝓝 0) := by
  rw [show (fun lam : ℝ ↦ lam ^ (a - b)) = fun lam ↦ lam ^ (-(b - a)) by ext; ring_nf]
  exact tendsto_rpow_neg_atTop (sub_pos.mpr hab)

lemma tendsto_two_mul_log_sin_sub_at_rpow {ψ : ℝ → ℝ} {c a L : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hψ : ∀ᶠ lam in atTop, ψ lam ∈ Ioo (0 : ℝ) (1 / 2))
    (hlim : Tendsto (fun lam ↦
      lam ^ a * ((Real.sin (ψ lam) - c / lam) / (c / lam))) atTop (𝓝 L)) :
    Tendsto (fun lam ↦ lam ^ a * (2 * Real.log (Real.sin (ψ lam)) -
      (2 * Real.log (1 / lam) + 2 * Real.log c))) atTop (𝓝 (2 * L)) := by
  let g : ℝ → ℝ := fun lam ↦ (Real.sin (ψ lam) - c / lam) / (c / lam)
  have hrel : Tendsto g atTop (𝓝 0) := by
    have heq : g =ᶠ[atTop] fun lam ↦ (lam ^ a * g lam) / lam ^ a := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [(Real.rpow_pos_of_pos hlam a).ne']
    exact (hlim.div_atTop (tendsto_rpow_atTop ha)).congr' heq.symm
  have hsq : Tendsto (fun lam ↦ lam ^ a * g lam ^ 2) atTop (𝓝 0) := by
    simpa [pow_two, mul_assoc] using hlim.mul hrel
  have hrel_half : ∀ᶠ lam in atTop, |g lam| ≤ 1 / 2 :=
    (hrel.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ by simpa [Real.dist_eq] using h.le
  have heq : (fun lam ↦ lam ^ a * (2 * Real.log (Real.sin (ψ lam)) -
      (2 * Real.log (1 / lam) + 2 * Real.log c))) =ᶠ[atTop] fun lam ↦
        2 * (lam ^ a * g lam) + 2 * (lam ^ a * (Real.log (1 + g lam) - g lam)) := by
    filter_upwards [hψ, eventually_gt_atTop (0 : ℝ)] with lam hψm hlam
    have hs_pos : 0 < Real.sin (ψ lam) := sin_pos_of_mem_Ioo_half hψm
    have hlog_y : 2 * Real.log (c / lam) = 2 * Real.log (1 / lam) + 2 * Real.log c := by
      simpa using log_div_rpow_eq hc hlam (a := 1)
    have harg : Real.sin (ψ lam) / (c / lam) = 1 + g lam := by
      dsimp only [g]; field_simp [hlam.ne', hc.ne']; ring
    rw [← hlog_y, show 2 * Real.log (Real.sin (ψ lam)) - 2 * Real.log (c / lam) =
        2 * Real.log (Real.sin (ψ lam) / (c / lam)) by
      rw [Real.log_div hs_pos.ne' (div_pos hc hlam).ne']; ring, harg]; ring
  have hrem0 : Tendsto (fun lam ↦ lam ^ a * (Real.log (1 + g lam) - g lam)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hsq.const_mul 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hrel_half] with lam hlam hrh
    have hpow : 0 < lam ^ a := Real.rpow_pos_of_pos hlam a
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpow]
    calc lam ^ a * |Real.log (1 + g lam) - g lam| ≤ lam ^ a * (2 * g lam ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hrh) hpow.le
      _ = 2 * (lam ^ a * g lam ^ 2) := by ring
  simpa using ((hlim.const_mul 2).add (hrem0.const_mul 2)).congr' heq.symm

lemma exists_tendsto_zero_mul_one_add {f A B : ℝ → ℝ}
    (hB : ∀ᶠ lam in atTop, B lam ≠ 0)
    (ht : Tendsto (fun lam ↦ (f lam - A lam) / B lam) atTop (𝓝 1)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, f lam = A lam + B lam * (1 + o lam) := by
  refine ⟨fun lam ↦ (f lam - A lam) / B lam - 1, by simpa using ht.sub_const 1, ?_⟩
  filter_upwards [hB] with lam hBl
  have h1 : 1 + ((f lam - A lam) / B lam - 1) = (f lam - A lam) / B lam := by ring
  rw [h1, mul_div_cancel₀ _ hBl]; ring

private lemma exists_val_sub_four_div_lam {f : ℝ → ℝ} {c : ℝ}
    (ht : Tendsto (fun lam ↦ lam * (f lam - (2 * Real.log (1 / lam) + 2 * Real.log c)))
      atTop (𝓝 (-4))) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, f lam = 2 * Real.log (1 / lam) + 2 * Real.log c - 4 / lam * (1 + o lam) := by
  have hdiv : Tendsto (fun lam ↦
      (f lam - (2 * Real.log (1 / lam) + 2 * Real.log c)) / (-(4 / lam))) atTop (𝓝 1) := by
    have h := ht.div_const (-4 : ℝ)
    rw [show (-4 : ℝ) / (-4 : ℝ) = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; field_simp [hlam.ne']
  obtain ⟨o, ho, hev⟩ := exists_tendsto_zero_mul_one_add
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ neg_ne_zero.mpr (by positivity)) hdiv
  exact ⟨o, ho, hev.mono fun lam h ↦ by linarith⟩

private lemma tendsto_lam_pow_mul_isBigO_inv {f : ℝ → ℝ} {k : ℕ} {L : ℝ}
    (hf : (fun lam ↦ f lam - L / lam ^ k) =O[atTop] fun lam ↦ 1 / lam ^ (k + 1)) :
    Tendsto (fun lam ↦ lam ^ k * f lam) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  have hrem : Tendsto (fun lam ↦ lam ^ k * (f lam - L / lam ^ k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := max C 0).div_atTop tendsto_id)
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam k)]
    have hle' := hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    calc lam ^ k * |f lam - L / lam ^ k| ≤ lam ^ k * (max C 0 * (1 / lam ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = max C 0 / lam := by rw [pow_succ]; field_simp [hlam.ne']
  have htot := (tendsto_const_nhds (x := L)).add hrem
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam; field_simp [hlam.ne']; ring

lemma tendsto_lam_mul_singleIonDelta :
    Tendsto (fun lam ↦ lam * singleIonDelta lam) atTop (𝓝 Real.pi) := by
  have h := tendsto_lam_pow_mul_isBigO_inv (k := 1) (L := Real.pi)
    (by simpa [pow_one] using singleIonDelta_sub_one_isBigO)
  simpa [pow_one] using h

private lemma tendsto_lam_sq_mul_singleIonDelta_sub :
    Tendsto (fun lam ↦ lam ^ 2 * (singleIonDelta lam - Real.pi / lam))
      atTop (𝓝 (-2 * Real.pi)) := by
  refine tendsto_lam_pow_mul_isBigO_inv (k := 2) (L := -2 * Real.pi) ?_
  have heq : (fun lam ↦ singleIonDelta lam - Real.pi / lam - -2 * Real.pi / lam ^ 2) =
      fun lam ↦ singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2) := by ext; ring
  have heq2 : (fun lam : ℝ ↦ 1 / lam ^ (2 + 1)) = fun lam ↦ 1 / lam ^ 3 := rfl
  rw [heq, heq2]; exact singleIonDelta_sub_two_isBigO

private lemma tendsto_lam_cube_mul_singleIonDelta_sub_two :
    Tendsto (fun lam ↦ lam ^ 3 * (singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2)))
      atTop (𝓝 (4 * Real.pi - Real.pi ^ 3 / 3)) := by
  refine tendsto_lam_pow_mul_isBigO_inv (k := 3) (L := 4 * Real.pi - Real.pi ^ 3 / 3) ?_
  have heq : (fun lam ↦ singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2) -
      (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3) = fun lam ↦ singleIonDelta lam -
        (Real.pi / lam - 2 * Real.pi / lam ^ 2 + (4 * Real.pi - Real.pi ^ 3 / 3) / lam ^ 3) := by
    ext; ring
  have heq2 : (fun lam : ℝ ↦ 1 / lam ^ (3 + 1)) = fun lam ↦ 1 / lam ^ 4 := rfl
  rw [heq, heq2]; exact singleIonDelta_sub_three_isBigO

/-! ### Near-field angle, trigonometric remainder, and solution evaluation bridges -/

/-- Complementary near-field angle `π / 2 - θ_λ * r_{p, α}^λ = δ_λ + (p / λ ^ α) * θ_λ`. -/
noncomputable def nearFieldAngle (p alpha lam : ℝ) : ℝ :=
  singleIonDelta lam + p / lam ^ alpha * singleIonTheta lam

theorem nearFieldAngle_def (p alpha lam : ℝ) :
    nearFieldAngle p alpha lam = singleIonDelta lam + p / lam ^ alpha * singleIonTheta lam :=
  rfl

private lemma nearFieldAngle_eq_pi_div_two_sub {p alpha lam : ℝ} :
    nearFieldAngle p alpha lam =
      Real.pi / 2 - singleIonTheta lam * nearFieldPt p alpha lam := by
  simp only [nearFieldAngle, singleIonDelta_def, nearFieldPt_def]; ring

private lemma tendsto_nearFieldAngle_zero {p alpha : ℝ} (ha : 0 < alpha) :
    Tendsto (nearFieldAngle p alpha) atTop (𝓝 0) := by
  have hp_div : Tendsto (fun lam : ℝ ↦ p / lam ^ alpha) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha)
  have htot := tendsto_singleIonDelta_atTop.add (hp_div.mul tendsto_singleIonTheta_atTop)
  rw [zero_mul, add_zero] at htot
  exact htot

lemma eventually_nearFieldAngle_mem_Ioo {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha) :
    ∀ᶠ lam in atTop, nearFieldAngle p alpha lam ∈ Ioo (0 : ℝ) (1 / 2) := by
  filter_upwards [(tendsto_nearFieldAngle_zero ha).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℝ)]
    with lam hlt hlam
  have hpos : 0 < nearFieldAngle p alpha lam := by
    dsimp only [nearFieldAngle]
    have hδ := singleIonDelta_pos lam; have hθ := singleIonTheta_pos hlam
    have hpow : 0 < lam ^ alpha := Real.rpow_pos_of_pos hlam alpha
    positivity
  exact ⟨hpos, hlt⟩

lemma eventuallyEq_nearField_singleIonSol {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ u lam (nearFieldPt p alpha lam)) =ᶠ[atTop]
      fun lam ↦ 2 * Real.log (Real.sin (nearFieldAngle p alpha lam)) := by
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ), nearFieldPt_mem_Ioo hp ha]
    with lam hsol hlam hr
  rw [hsol.eq_formula hlam (Ioo_subset_Icc_self hr),
    ← Real.sin_pi_div_two_sub, nearFieldAngle_eq_pi_div_two_sub]

lemma eventuallyEq_deriv_nearField_singleIonSol {p alpha : ℝ} (hp : 0 < p)
    (ha : 0 < alpha) {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam)) =ᶠ[atTop]
      fun lam ↦ -2 * singleIonTheta lam / Real.tan (nearFieldAngle p alpha lam) := by
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ), nearFieldPt_mem_Ioo hp ha]
    with lam hsol hlam hr
  rw [hsol.deriv_eq_formula hlam hr,
    show singleIonTheta lam * nearFieldPt p alpha lam =
      Real.pi / 2 - nearFieldAngle p alpha lam by rw [nearFieldAngle_eq_pi_div_two_sub]; ring,
    Real.tan_pi_div_two_sub, inv_eq_one_div]; ring

lemma deriv_nearField_decomp {lam ψ : ℝ} (hψ : ψ ∈ Ioo (0 : ℝ) (1 / 2)) :
    -2 * singleIonTheta lam / Real.tan ψ =
      -(Real.pi - 2 * singleIonDelta lam) / ψ +
        (Real.pi - 2 * singleIonDelta lam) * (Real.tan ψ - ψ) / (ψ * Real.tan ψ) := by
  have hθ : 2 * singleIonTheta lam = Real.pi - 2 * singleIonDelta lam := by
    rw [singleIonDelta_def]; ring
  have htan : 0 < Real.tan ψ := lt_of_lt_of_le hψ.1 (le_tan_of_mem_Icc ⟨hψ.1.le, hψ.2.le⟩)
  rw [show -2 * singleIonTheta lam = -(2 * singleIonTheta lam) by ring, hθ]
  field_simp [hψ.1.ne', htan.ne']; ring

private lemma tan_error_term_bound {lam ψ : ℝ} (hlam : 0 < lam)
    (hψ : ψ ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 ≤ (Real.pi - 2 * singleIonDelta lam) * (Real.tan ψ - ψ) / (ψ * Real.tan ψ) ∧
      (Real.pi - 2 * singleIonDelta lam) * (Real.tan ψ - ψ) / (ψ * Real.tan ψ) ≤
        4 * Real.pi / 3 * ψ := by
  have hψ_Icc : ψ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hψ.1.le, hψ.2.le⟩
  have hnum_pos : 0 < Real.pi - 2 * singleIonDelta lam := by
    linarith [singleIonDelta_lt_pi_div_two hlam]
  have hnum_le : Real.pi - 2 * singleIonDelta lam ≤ Real.pi := by
    linarith [singleIonDelta_pos lam]
  have hle_tan : ψ ≤ Real.tan ψ := le_tan_of_mem_Icc hψ_Icc
  have htan_sub : Real.tan ψ - ψ ≤ 4 / 3 * ψ ^ 3 :=
    tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc hψ_Icc
  have htan_pos : 0 < Real.tan ψ := lt_of_lt_of_le hψ.1 hle_tan
  refine ⟨div_nonneg (mul_nonneg hnum_pos.le (sub_nonneg.mpr hle_tan))
    (mul_pos hψ.1 htan_pos).le, ?_⟩
  have hprod_nn : 0 ≤ Real.pi * (4 / 3 * ψ ^ 3) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (by norm_num) (pow_nonneg hψ.1.le 3))
  calc (Real.pi - 2 * singleIonDelta lam) * (Real.tan ψ - ψ) / (ψ * Real.tan ψ)
        ≤ (Real.pi * (4 / 3 * ψ ^ 3)) / (ψ * Real.tan ψ) :=
        div_le_div_of_nonneg_right (mul_le_mul hnum_le htan_sub (sub_nonneg.mpr hle_tan)
          Real.pi_pos.le) (mul_pos hψ.1 htan_pos).le
    _ ≤ (Real.pi * (4 / 3 * ψ ^ 3)) / ψ ^ 2 :=
        div_le_div_of_nonneg_left hprod_nn (sq_pos_of_pos hψ.1) (by nlinarith [hψ.1])
    _ = 4 * Real.pi / 3 * ψ := by field_simp [hψ.1.ne']

private lemma tendsto_lam_sq_mul_tan_singleIonDelta_sub :
    Tendsto (fun lam ↦ lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam))
      atTop (𝓝 0) := by
  have hδ_half : ∀ᶠ lam in atTop, singleIonDelta lam ∈ Icc (0 : ℝ) (1 / 2) :=
    (tendsto_singleIonDelta_atTop.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun lam hlt ↦ ⟨(singleIonDelta_pos lam).le, hlt.le⟩
  obtain ⟨C, hC⟩ := isBigO_iff.mp isBigO_singleIonDelta_inv
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := 4 / 3 * (max C 0) ^ 3).div_atTop
    tendsto_id)
  filter_upwards [hδ_half, hC, eventually_gt_atTop (0 : ℝ)] with lam hδm hle hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam 2),
    abs_of_nonneg (sub_nonneg.mpr (le_tan_of_mem_Icc hδm))]
  have hδ_le : singleIonDelta lam ≤ max C 0 / lam := by
    rw [← mul_one_div]
    exact (le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (by positivity)))
  calc lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)
        ≤ lam ^ 2 * (4 / 3 * singleIonDelta lam ^ 3) :=
        mul_le_mul_of_nonneg_left (tan_sub_id_le_four_div_three_mul_cube_of_mem_Icc hδm)
          (by positivity)
    _ ≤ lam ^ 2 * (4 / 3 * (max C 0 / lam) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hδm.1 hδ_le 3) (by positivity)) (by positivity)
    _ = 4 / 3 * (max C 0) ^ 3 / lam := by field_simp [hlam.ne']

lemma tendsto_nearField_tan_error_zero {p alpha : ℝ} (hp : 0 < p) (ha : 0 < alpha) :
    Tendsto (fun lam ↦ (Real.pi - 2 * singleIonDelta lam) *
        (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
        (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)))
      atTop (𝓝 0) :=
  squeeze_zero'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nearFieldAngle_mem_Ioo hp ha]
      with lam hlam hψ; exact (tan_error_term_bound hlam hψ).1)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nearFieldAngle_mem_Ioo hp ha]
      with lam hlam hψ; exact (tan_error_term_bound hlam hψ).2)
    (by simpa using (tendsto_nearFieldAngle_zero (p := p) ha).const_mul (4 * Real.pi / 3))

private lemma tendsto_lam_mul_nearFieldAngle {p alpha : ℝ} (ha : 1 < alpha) :
    Tendsto (fun lam ↦ lam * nearFieldAngle p alpha lam) atTop (𝓝 Real.pi) := by
  have hexp : (fun lam ↦ lam * nearFieldAngle p alpha lam) =ᶠ[atTop]
      fun lam ↦ lam * singleIonDelta lam + p * lam ^ (1 - alpha) * singleIonTheta lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [nearFieldAngle]; rw [Real.rpow_sub hlam, Real.rpow_one]; ring
  have htail : Tendsto (fun lam ↦ p * lam ^ (1 - alpha) * singleIonTheta lam) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_sub_atTop ha).const_mul p).mul tendsto_singleIonTheta_atTop)
  simpa using (tendsto_lam_mul_singleIonDelta.add htail).congr' hexp.symm

private lemma tendsto_lam_sq_mul_sin_sub_id {ψ : ℝ → ℝ}
    (hψ : ∀ᶠ lam in atTop, ψ lam ∈ Ioo (0 : ℝ) (1 / 2))
    (hlim : ∃ L, Tendsto (fun lam ↦ lam * ψ lam) atTop (𝓝 L)) :
    Tendsto (fun lam ↦ lam ^ 2 * (Real.sin (ψ lam) - ψ lam)) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hlim
  have h0 : Tendsto (fun lam : ℝ ↦ (lam * ψ lam) ^ 3 / (6 * lam)) atTop (𝓝 0) :=
    (hL.pow 3).div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hψ, eventually_gt_atTop (0 : ℝ)] with lam hψm hlam
  have hnn : 0 ≤ ψ lam - Real.sin (ψ lam) := sub_nonneg.mpr (Real.sin_le hψm.1.le)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam 2),
    show |Real.sin (ψ lam) - ψ lam| = ψ lam - Real.sin (ψ lam) by
      rw [abs_sub_comm, abs_of_nonneg hnn]]
  calc lam ^ 2 * (ψ lam - Real.sin (ψ lam)) ≤ lam ^ 2 * (ψ lam ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.sin_ge_sub_cube hψm.1.le]) (by positivity)
    _ = (lam * ψ lam) ^ 3 / (6 * lam) := by field_simp [hlam.ne']

lemma tendsto_rpow_cub_mul_sin_sub_id {ψ : ℝ → ℝ} {a L : ℝ} (ha : 0 < a)
    (hψ : ∀ᶠ lam in atTop, ψ lam ∈ Ioo (0 : ℝ) (1 / 2))
    (hlim : Tendsto (fun lam ↦ lam ^ a * ψ lam) atTop (𝓝 L)) :
    Tendsto (fun lam ↦ lam ^ (3 * a) * (Real.sin (ψ lam) - ψ lam))
      atTop (𝓝 (-L ^ 3 / 6)) := by
  have hlower : ∀ᶠ lam in atTop,
      -((lam ^ a * ψ lam) ^ 3 / 6) ≤ lam ^ (3 * a) * (Real.sin (ψ lam) - ψ lam) := by
    filter_upwards [hψ, eventually_gt_atTop (0 : ℝ)] with lam hψm hlam
    have hp3 : lam ^ (3 * a) = (lam ^ a) ^ 3 := by
      rw [← Real.rpow_natCast (lam ^ a) 3, ← Real.rpow_mul hlam.le]; ring_nf
    rw [hp3]
    have hge : (lam ^ a) ^ 3 * (-(ψ lam ^ 3 / 6)) ≤ (lam ^ a) ^ 3 * (Real.sin (ψ lam) - ψ lam) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sin_ge_sub_cube hψm.1.le]) (by positivity)
    linarith [show -((lam ^ a * ψ lam) ^ 3 / 6) = (lam ^ a) ^ 3 * (-(ψ lam ^ 3 / 6)) by ring]
  have hupper : ∀ᶠ lam in atTop,
      lam ^ (3 * a) * (Real.sin (ψ lam) - ψ lam) ≤
        -((lam ^ a * ψ lam) ^ 3 / 6) + (lam ^ a * ψ lam) ^ 5 / (120 * lam ^ (2 * a)) := by
    filter_upwards [hψ, eventually_gt_atTop (0 : ℝ)] with lam hψm hlam
    have hp3 : lam ^ (3 * a) = (lam ^ a) ^ 3 := by
      rw [← Real.rpow_natCast (lam ^ a) 3, ← Real.rpow_mul hlam.le]; ring_nf
    have hp2 : lam ^ (2 * a) = (lam ^ a) ^ 2 := by
      rw [← Real.rpow_natCast (lam ^ a) 2, ← Real.rpow_mul hlam.le]; ring_nf
    have hmul := mul_le_mul_of_nonneg_left (sin_sub_id_add_cube_le hψm.1.le)
      (by positivity : 0 ≤ (lam ^ a) ^ 3)
    rw [hp3, hp2]
    nlinarith [show (lam ^ a) ^ 3 * (ψ lam ^ 5 / 120) =
      (lam ^ a * ψ lam) ^ 5 / (120 * (lam ^ a) ^ 2) by
      field_simp [(Real.rpow_pos_of_pos hlam a).ne']]
  have hlim_lo : Tendsto (fun lam ↦ -((lam ^ a * ψ lam) ^ 3 / 6)) atTop (𝓝 (-L ^ 3 / 6)) := by
    simpa [neg_div] using ((hlim.pow 3).div_const 6).neg
  have hlim_rem : Tendsto (fun lam ↦ (lam ^ a * ψ lam) ^ 5 / (120 * lam ^ (2 * a)))
      atTop (𝓝 0) :=
    (hlim.pow 5).div_atTop ((tendsto_rpow_atTop (by linarith : 0 < 2 * a)).const_mul_atTop
      (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo (by simpa using hlim_lo.add hlim_rem)
    hlower hupper

/-! ### Boundary expansion `(2.05)` at `r = 1` -/

/-- Sharp remainder limit for the boundary value `(2.05)`:
`lam * (u lam 1 - (2 * log (1 / lam) + 2 * log π)) → -4` as `λ → ∞`. -/
theorem theorem_2_2_boundary_remainder {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam * (u lam 1 - (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)))
      atTop (𝓝 (-4)) := by
  have heq : (fun lam ↦ lam * (u lam 1 - (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)))
      =ᶠ[atTop] fun lam ↦
        lam ^ (1 : ℝ) * (2 * Real.log (Real.sin (singleIonDelta lam)) -
          (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) := by
    filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with lam hsol hlam
    rw [(hsol.eqOn_singleIonSol hlam) (right_mem_Icc.mpr zero_le_one), singleIonSol_def, mul_one,
      ← Real.sin_pi_div_two_sub, ← singleIonDelta_def, Real.rpow_one]
  have hδ_half : ∀ᶠ lam in atTop, singleIonDelta lam ∈ Ioo (0 : ℝ) (1 / 2) :=
    (tendsto_singleIonDelta_atTop.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun lam hlt ↦ ⟨singleIonDelta_pos lam, hlt⟩
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (1 : ℝ) *
      ((Real.sin (singleIonDelta lam) - Real.pi / lam) / (Real.pi / lam))) atTop (𝓝 (-2)) := by
    have hsplit : (fun lam ↦ lam ^ (1 : ℝ) *
        ((Real.sin (singleIonDelta lam) - Real.pi / lam) / (Real.pi / lam))) =ᶠ[atTop] fun lam ↦
          (lam ^ 2 * (Real.sin (singleIonDelta lam) - singleIonDelta lam) +
            lam ^ 2 * (singleIonDelta lam - Real.pi / lam)) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [Real.rpow_one]; field_simp [hlam.ne', Real.pi_pos.ne']; ring
    have hlim := ((tendsto_lam_sq_mul_sin_sub_id hδ_half
      ⟨Real.pi, tendsto_lam_mul_singleIonDelta⟩).add
      tendsto_lam_sq_mul_singleIonDelta_sub).div_const Real.pi
    rw [zero_add, show (-2 * Real.pi) / Real.pi = -2 by field_simp [Real.pi_pos.ne']] at hlim
    exact hlim.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow Real.pi_pos one_pos hδ_half hsin_sub
  rw [show (2 : ℝ) * (-2) = -4 by norm_num] at hfin
  exact hfin.congr' heq.symm

/-- Boundary value expansion `(2.05)`:
`u lam 1 = 2 * log (1 / lam) + 2 * log π - 4 / lam * (1 + o lam)` with `o lam → 0`. -/
theorem theorem_2_2_boundary {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam 1 = 2 * Real.log (1 / lam) + 2 * Real.log Real.pi - 4 / lam * (1 + o lam) :=
  exists_val_sub_four_div_lam (theorem_2_2_boundary_remainder hu)

/-! ### Near-field expansions for `α > 1` -/

private lemma theorem_2_2_a_val_remainder {p alpha : ℝ} (hp : 0 < p) (ha : 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam * (u lam (nearFieldPt p alpha lam) -
        (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)))
      atTop (𝓝 (-4)) := by
  have ha0 : 0 < alpha := by linarith
  have heq : (fun lam ↦ lam * (u lam (nearFieldPt p alpha lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) =ᶠ[atTop] fun lam ↦
      lam ^ (1 : ℝ) * (2 * Real.log (Real.sin (nearFieldAngle p alpha lam)) -
        (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu] with lam hu_eq
    rw [hu_eq, Real.rpow_one]
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have hψ_sub : Tendsto (fun lam ↦ lam ^ 2 * (nearFieldAngle p alpha lam - Real.pi / lam))
      atTop (𝓝 (-2 * Real.pi)) := by
    have hsplit : (fun lam ↦ lam ^ 2 * (nearFieldAngle p alpha lam - Real.pi / lam)) =ᶠ[atTop]
        fun lam ↦ lam ^ 2 * (singleIonDelta lam - Real.pi / lam) +
          p * lam ^ (2 - alpha) * singleIonTheta lam := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [nearFieldAngle]
      have he : lam ^ 2 * (p / lam ^ alpha) = p * lam ^ (2 - alpha) := by
        rw [Real.rpow_sub hlam, show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by norm_cast]; ring
      calc lam ^ 2 * (singleIonDelta lam + p / lam ^ alpha * singleIonTheta lam - Real.pi / lam)
            = lam ^ 2 * (singleIonDelta lam - Real.pi / lam) +
                (lam ^ 2 * (p / lam ^ alpha)) * singleIonTheta lam := by ring
        _ = _ := by rw [he]
    have htail : Tendsto (fun lam ↦ p * lam ^ (2 - alpha) * singleIonTheta lam) atTop (𝓝 0) := by
      simpa using (((tendsto_rpow_neg_sub_atTop ha).const_mul p).mul tendsto_singleIonTheta_atTop)
    simpa using (tendsto_lam_sq_mul_singleIonDelta_sub.add htail).congr' hsplit.symm
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (1 : ℝ) *
      ((Real.sin (nearFieldAngle p alpha lam) - Real.pi / lam) / (Real.pi / lam)))
      atTop (𝓝 (-2)) := by
    have hsplit : (fun lam ↦ lam ^ (1 : ℝ) *
        ((Real.sin (nearFieldAngle p alpha lam) - Real.pi / lam) / (Real.pi / lam))) =ᶠ[atTop]
        fun lam ↦ (lam ^ 2 * (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) +
          lam ^ 2 * (nearFieldAngle p alpha lam - Real.pi / lam)) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [Real.rpow_one]; field_simp [hlam.ne', Real.pi_pos.ne']; ring
    have hlim := ((tendsto_lam_sq_mul_sin_sub_id hψ_half
      ⟨Real.pi, tendsto_lam_mul_nearFieldAngle (by linarith)⟩).add hψ_sub).div_const Real.pi
    rw [zero_add, show (-2 * Real.pi) / Real.pi = -2 by field_simp [Real.pi_pos.ne']] at hlim
    exact hlim.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow Real.pi_pos one_pos hψ_half hsin_sub
  rw [show (2 : ℝ) * (-2) = -4 by norm_num] at hfin
  exact hfin.congr' heq.symm

/-- Near-field value expansion for `α > 2` and `p > 0`:
`u lam (nearFieldPt p alpha lam) = 2 * log (1 / lam) + 2 * log π - 4 / lam * (1 + o lam)` with
`o lam → 0`. -/
theorem theorem_2_2_a_val {p alpha : ℝ} (hp : 0 < p) (ha : 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * Real.log (1 / lam) + 2 * Real.log Real.pi - 4 / lam * (1 + o lam) :=
  exists_val_sub_four_div_lam (theorem_2_2_a_val_remainder hp ha hu)

private lemma deriv_nearField_add_lam_eq {p alpha : ℝ} (hp : 0 < p) (ha0 : 0 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + lam) =ᶠ[atTop] fun lam ↦
      (-(lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
        p * lam ^ (2 - alpha) * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam) +
        (Real.pi - 2 * singleIonDelta lam) *
          (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
          (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)) := by
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  filter_upwards [eventuallyEq_deriv_nearField_singleIonSol hp ha0 hu, hψ_half,
    eventually_gt_atTop (0 : ℝ)] with lam hd hψm hlam
  rw [hd, deriv_nearField_decomp hψm]
  have htan_δ : Real.pi - 2 * singleIonDelta lam = lam * Real.tan (singleIonDelta lam) := by
    rw [tan_singleIonDelta_eq hlam]; field_simp [hlam.ne']
  have hpow : lam ^ (2 - alpha) = lam ^ 2 / lam ^ alpha := by
    rw [Real.rpow_sub hlam, show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by norm_cast]
  have hnum : lam * nearFieldAngle p alpha lam - (Real.pi - 2 * singleIonDelta lam) =
      -lam * (Real.tan (singleIonDelta lam) - singleIonDelta lam) +
        lam / lam ^ alpha * (p * singleIonTheta lam) := by
    dsimp only [nearFieldAngle]
    linarith [show lam * (singleIonDelta lam + p / lam ^ alpha * singleIonTheta lam) =
      lam * singleIonDelta lam + lam / lam ^ alpha * (p * singleIonTheta lam) by ring]
  have hmain : -(Real.pi - 2 * singleIonDelta lam) / nearFieldAngle p alpha lam + lam =
      (-(lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
        p * lam ^ (2 - alpha) * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam) := by
    rw [hpow]
    calc -(Real.pi - 2 * singleIonDelta lam) / nearFieldAngle p alpha lam + lam
          = (lam * nearFieldAngle p alpha lam - (Real.pi - 2 * singleIonDelta lam)) /
              nearFieldAngle p alpha lam := by field_simp [hψm.1.ne']; ring
      _ = (-lam * (Real.tan (singleIonDelta lam) - singleIonDelta lam) +
            lam / lam ^ alpha * (p * singleIonTheta lam)) /
            nearFieldAngle p alpha lam := by rw [hnum]
      _ = (-(lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
            p * (lam ^ 2 / lam ^ alpha) * singleIonTheta lam) /
            (lam * nearFieldAngle p alpha lam) := by
            field_simp [hψm.1.ne', (Real.rpow_pos_of_pos hlam alpha).ne', hlam.ne']
  linarith

/-- Near-field derivative expansion for `α > 2` and `p > 0`: there exists
`o lam → 0` such that `deriv (u lam) (nearFieldPt p alpha lam) = -lam + o lam`. -/
theorem theorem_2_2_a_deriv {p alpha : ℝ} (hp : 0 < p) (ha : 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop, deriv (u lam) (nearFieldPt p alpha lam) = -lam + o lam := by
  have ha0 : 0 < alpha := by linarith
  have htail : Tendsto (fun lam ↦ p * lam ^ (2 - alpha) * singleIonTheta lam) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_sub_atTop ha).const_mul p).mul tendsto_singleIonTheta_atTop)
  have hnum : Tendsto (fun lam ↦
      -(lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
        p * lam ^ (2 - alpha) * singleIonTheta lam) atTop (𝓝 0) := by
    simpa using tendsto_lam_sq_mul_tan_singleIonDelta_sub.neg.add htail
  have hfrac : Tendsto (fun lam ↦
      (-(lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
        p * lam ^ (2 - alpha) * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam))
      atTop (𝓝 0) := by
    have hdiv := hnum.div (tendsto_lam_mul_nearFieldAngle (p := p) (by linarith)) Real.pi_pos.ne'
    rw [zero_div] at hdiv
    exact hdiv
  have hdiff0 : Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + lam) atTop (𝓝 0) := by
    simpa using (hfrac.add (tendsto_nearField_tan_error_zero hp ha0)).congr'
      (deriv_nearField_add_lam_eq hp ha0 hu).symm
  exact ⟨fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam) + lam, hdiff0,
    Eventually.of_forall fun lam ↦ by ring⟩

/-- Near-field boundary derivative matching for `α > 2` and `p > 0`,
`|deriv (u lam) (nearFieldPt p alpha lam) - derivWithin (u lam) (Icc 0 1) 1| → 0` as `λ → ∞`. -/
theorem theorem_2_2_a_deriv_diff {p alpha : ℝ} (hp : 0 < p) (ha : 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ |deriv (u lam) (nearFieldPt p alpha lam) - derivWithin (u lam) (Icc 0 1) 1|)
      atTop (𝓝 0) := by
  obtain ⟨o, ho, hev⟩ := theorem_2_2_a_deriv hp ha hu
  have h0 : Tendsto (fun lam ↦ |o lam|) atTop (𝓝 0) := by simpa using ho.abs
  refine h0.congr' ?_
  filter_upwards [hu, hev] with lam hsol hd
  rw [hsol.derivWithin_one, hd]; ring_nf

/-- Near-field derivative blow-up for `α > 2` and `p > 0`,
`deriv (u lam) (nearFieldPt p alpha lam) → -∞` as `λ → ∞`. -/
theorem theorem_2_2_a_deriv_blowup {p alpha : ℝ} (hp : 0 < p) (ha : 2 < alpha)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p alpha lam)) atTop atBot := by
  obtain ⟨o, ho, hev⟩ := theorem_2_2_a_deriv hp ha hu
  have ht : Tendsto (fun lam : ℝ ↦ lam - o lam) atTop atTop := tendsto_id.atTop_add ho.neg
  exact ((tendsto_neg_atTop_atBot.comp ht).congr
    fun lam ↦ by dsimp [Function.comp_def]; ring).congr' (hev.mono fun lam h ↦ h.symm)

/-- Near-field value expansion for `1 < α < 2` and `p > 0`:
`u lam (nearFieldPt p alpha lam) = 2 * log (1 / lam) + 2 * log π + p / lam ^ (α - 1) * (1 + o lam)`
with `o lam → 0`. -/
theorem theorem_2_2_b1_lt_two {p alpha : ℝ} (hp : 0 < p) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p alpha lam) =
          2 * Real.log (1 / lam) + 2 * Real.log Real.pi + p / lam ^ (alpha - 1) * (1 + o lam) := by
  have ha0 : 0 < alpha := by linarith
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have heq : (fun lam ↦ lam ^ (alpha - 1) * (u lam (nearFieldPt p alpha lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) =ᶠ[atTop] fun lam ↦
      lam ^ (alpha - 1) * (2 * Real.log (Real.sin (nearFieldAngle p alpha lam)) -
        (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu] with lam hu_eq; rw [hu_eq]
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (alpha - 1) *
      ((Real.sin (nearFieldAngle p alpha lam) - Real.pi / lam) / (Real.pi / lam)))
      atTop (𝓝 (p / 2)) := by
    have hsplit : (fun lam ↦ lam ^ (alpha - 1) *
        ((Real.sin (nearFieldAngle p alpha lam) - Real.pi / lam) / (Real.pi / lam))) =ᶠ[atTop]
        fun lam ↦ (lam ^ (alpha - 2) *
          (lam ^ 2 * (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) +
            lam ^ 2 * (singleIonDelta lam - Real.pi / lam)) +
          p * singleIonTheta lam) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hpow1 : lam ^ (alpha - 1) = lam ^ alpha / lam := by
        rw [Real.rpow_sub hlam, Real.rpow_one]
      have hpow2 : lam ^ (alpha - 2) = lam ^ alpha / lam ^ 2 := by
        rw [Real.rpow_sub hlam, show lam ^ (2 : ℝ) = lam ^ (2 : ℕ) by norm_cast]
      dsimp only [nearFieldAngle]; rw [hpow1, hpow2]
      field_simp [hlam.ne', (Real.rpow_pos_of_pos hlam alpha).ne', Real.pi_pos.ne']; ring
    have hrem1 : Tendsto (fun lam ↦
        lam ^ 2 * (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) +
          lam ^ 2 * (singleIonDelta lam - Real.pi / lam)) atTop (𝓝 (-2 * Real.pi)) := by
      simpa using (tendsto_lam_sq_mul_sin_sub_id hψ_half
        ⟨Real.pi, tendsto_lam_mul_nearFieldAngle ha1⟩).add tendsto_lam_sq_mul_singleIonDelta_sub
    have hrem2 : Tendsto (fun lam ↦ lam ^ (alpha - 2) *
        (lam ^ 2 * (Real.sin (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) +
          lam ^ 2 * (singleIonDelta lam - Real.pi / lam))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_sub_atTop ha2).mul hrem1
    have hlim := (hrem2.add (tendsto_singleIonTheta_atTop.const_mul p)).div_const Real.pi
    rw [zero_add, show p * (Real.pi / 2) / Real.pi = p / 2 by
      field_simp [Real.pi_pos.ne']] at hlim
    exact hlim.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow Real.pi_pos (by linarith : 0 < alpha - 1)
    hψ_half hsin_sub
  rw [show 2 * (p / 2) = p by ring] at hfin
  refine exists_tendsto_zero_mul_one_add
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      (div_pos hp (Real.rpow_pos_of_pos h (alpha - 1))).ne') ?_
  have hdiv := (hfin.congr' heq.symm).div_const p
  rw [div_self hp.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  field_simp [hp.ne', (Real.rpow_pos_of_pos hlam (alpha - 1)).ne']

private lemma theorem_2_2_b1_two_remainder {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam * (u lam (nearFieldPt p 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) atTop (𝓝 (p - 4)) := by
  have ha0 : (0 : ℝ) < 2 := by norm_num
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp ha0
  have heq : (fun lam ↦ lam * (u lam (nearFieldPt p 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) =ᶠ[atTop] fun lam ↦
      lam ^ (1 : ℝ) * (2 * Real.log (Real.sin (nearFieldAngle p 2 lam)) -
        (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp ha0 hu] with lam hu_eq
    rw [hu_eq, Real.rpow_one]
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (1 : ℝ) *
      ((Real.sin (nearFieldAngle p 2 lam) - Real.pi / lam) / (Real.pi / lam)))
      atTop (𝓝 ((p - 4) / 2)) := by
    have hsplit : (fun lam ↦ lam ^ (1 : ℝ) *
        ((Real.sin (nearFieldAngle p 2 lam) - Real.pi / lam) / (Real.pi / lam))) =ᶠ[atTop]
        fun lam ↦ (lam ^ 2 * (Real.sin (nearFieldAngle p 2 lam) - nearFieldAngle p 2 lam) +
          lam ^ 2 * (singleIonDelta lam - Real.pi / lam) + p * singleIonTheta lam) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [nearFieldAngle]; rw [Real.rpow_one, Real.rpow_two]
      field_simp [hlam.ne', Real.pi_pos.ne']; ring
    have hsin0 := tendsto_lam_sq_mul_sin_sub_id hψ_half
      ⟨Real.pi, tendsto_lam_mul_nearFieldAngle (by norm_num)⟩
    have hlim := ((hsin0.add tendsto_lam_sq_mul_singleIonDelta_sub).add
      (tendsto_singleIonTheta_atTop.const_mul p)).div_const Real.pi
    rw [zero_add, show (-2 * Real.pi + p * (Real.pi / 2)) / Real.pi = (p - 4) / 2 by
      field_simp [Real.pi_pos.ne']; ring] at hlim
    exact hlim.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow Real.pi_pos one_pos hψ_half hsin_sub
  rw [show 2 * ((p - 4) / 2) = p - 4 by ring] at hfin
  exact hfin.congr' heq.symm

/-- Additive near-field value expansion for `α = 2` and all `p > 0`:
`u lam (nearFieldPt p 2 lam) = 2 * log (1 / lam) + 2 * log π + (p - 4) / lam + o lam` with
`lam * o lam → 0` as `λ → ∞`. -/
theorem theorem_2_2_b1_two_additive {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto (fun lam ↦ lam * o lam) atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p 2 lam) =
          2 * Real.log (1 / lam) + 2 * Real.log Real.pi + (p - 4) / lam + o lam := by
  refine ⟨fun lam ↦ u lam (nearFieldPt p 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi + (p - 4) / lam), ?_,
    Eventually.of_forall fun _ ↦ by ring⟩
  have hlim := (theorem_2_2_b1_two_remainder hp hu).sub_const (p - 4)
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  field_simp [hlam.ne']; ring

/-- Multiplicative near-field value expansion for `α = 2` and `p ≠ 4`:
`u lam (nearFieldPt p 2 lam) = 2 * log (1 / lam) + 2 * log π + (p - 4) / lam * (1 + o lam)`
with `o lam → 0`. -/
theorem theorem_2_2_b1_two {p : ℝ} (hp : 0 < p) (hp4 : p ≠ 4) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p 2 lam) =
          2 * Real.log (1 / lam) + 2 * Real.log Real.pi + (p - 4) / lam * (1 + o lam) := by
  have hp4_ne : p - 4 ≠ 0 := sub_ne_zero.mpr hp4
  refine exists_tendsto_zero_mul_one_add
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ div_ne_zero hp4_ne h.ne') ?_
  have hlim := (theorem_2_2_b1_two_remainder hp hu).div_const (p - 4)
  rw [div_self hp4_ne] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  field_simp [hlam.ne', hp4_ne]

/-- Sharp `λ²` remainder limit at `(p, α) = (4, 2)`:
`lam ^ 2 * (u lam (nearFieldPt 4 2 lam) - (2 * log (1 / lam) + 2 * log π)) → -π ^ 2`
as `λ → ∞`. -/
theorem theorem_2_2_b1_two_eq_four {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam ^ 2 * (u lam (nearFieldPt 4 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) atTop (𝓝 (-Real.pi ^ 2)) := by
  have hp4 : (0 : ℝ) < 4 := by norm_num
  have ha0 : (0 : ℝ) < 2 := by norm_num
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp4 ha0
  have heq : (fun lam ↦ lam ^ 2 * (u lam (nearFieldPt 4 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) =ᶠ[atTop] fun lam ↦
      lam ^ (2 : ℝ) * (2 * Real.log (Real.sin (nearFieldAngle 4 2 lam)) -
        (2 * Real.log (1 / lam) + 2 * Real.log Real.pi)) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp4 ha0 hu] with lam hu_eq
    rw [hu_eq, Real.rpow_two]
  have hψ1 : Tendsto (fun lam ↦ lam ^ (1 : ℝ) * nearFieldAngle 4 2 lam) atTop (𝓝 Real.pi) := by
    simpa [Real.rpow_one] using tendsto_lam_mul_nearFieldAngle (p := 4) (alpha := 2) (by norm_num)
  have hsin_cub : Tendsto (fun lam ↦
      lam ^ 3 * (Real.sin (nearFieldAngle 4 2 lam) - nearFieldAngle 4 2 lam))
      atTop (𝓝 (-Real.pi ^ 3 / 6)) := by
    simpa [show (3 : ℝ) * 1 = 3 by norm_num] using
      tendsto_rpow_cub_mul_sin_sub_id one_pos hψ_half hψ1
  have hθ_sub : Tendsto (fun lam ↦ lam * (singleIonTheta lam - Real.pi / 2))
      atTop (𝓝 (-Real.pi)) := by
    have heq' : (fun lam ↦ lam * (singleIonTheta lam - Real.pi / 2)) =
        fun lam ↦ -(lam * singleIonDelta lam) := by ext lam; rw [singleIonDelta_def]; ring
    rw [heq']; exact tendsto_lam_mul_singleIonDelta.neg
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (2 : ℝ) *
      ((Real.sin (nearFieldAngle 4 2 lam) - Real.pi / lam) / (Real.pi / lam)))
      atTop (𝓝 (-Real.pi ^ 2 / 2)) := by
    have hsplit : (fun lam ↦ lam ^ (2 : ℝ) *
        ((Real.sin (nearFieldAngle 4 2 lam) - Real.pi / lam) / (Real.pi / lam))) =ᶠ[atTop]
        fun lam ↦ (lam ^ 3 * (Real.sin (nearFieldAngle 4 2 lam) - nearFieldAngle 4 2 lam) +
          lam ^ 3 * (singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2)) +
          4 * (lam * (singleIonTheta lam - Real.pi / 2))) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [nearFieldAngle]; rw [Real.rpow_two]
      field_simp [hlam.ne', Real.pi_pos.ne']; ring
    have hdiv := ((hsin_cub.add tendsto_lam_cube_mul_singleIonDelta_sub_two).add
      (hθ_sub.const_mul 4)).div_const Real.pi
    rw [show (-Real.pi ^ 3 / 6 + (4 * Real.pi - Real.pi ^ 3 / 3) + 4 * -Real.pi) / Real.pi =
        -Real.pi ^ 2 / 2 by field_simp [Real.pi_pos.ne']; ring] at hdiv
    exact hdiv.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow Real.pi_pos (by norm_num : (0 : ℝ) < 2)
    hψ_half hsin_sub
  rw [show 2 * (-Real.pi ^ 2 / 2) = -Real.pi ^ 2 by ring] at hfin
  exact hfin.congr' heq.symm

/-- Compiling counterexample showing that the multiplicative `(p - 4) / λ * (1 + o_λ)` form fails
for `singleIonSol` at `(p, α) = (4, 2)`. -/
theorem eq_2_06_counterexample_at_four :
    ¬ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        singleIonSol lam (nearFieldPt 4 2 lam) =
          2 * Real.log (1 / lam) + 2 * Real.log Real.pi +
            (((4 : ℝ) - 4) / lam) * (1 + o lam) := by
  rintro ⟨_, _, hev⟩
  have hrem := theorem_2_2_b1_two_eq_four (u := singleIonSol)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
  have h0' : (fun lam ↦ lam ^ 2 * (singleIonSol lam (nearFieldPt 4 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) =ᶠ[atTop] fun _ ↦ 0 :=
    hev.mono fun lam h ↦ by dsimp only; rw [h]; ring
  have h0 : Tendsto (fun lam ↦ lam ^ 2 * (singleIonSol lam (nearFieldPt 4 2 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log Real.pi))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' h0'.symm
  have hpi2 : (-Real.pi ^ 2 : ℝ) = 0 := tendsto_nhds_unique hrem h0
  nlinarith [Real.pi_pos]

/-- Near-field derivative expansion for `1 < α ≤ 2` and `p > 0`: there exists `o lam → 0` such that
`deriv (u lam) (nearFieldPt p alpha lam) = -lam + (p / 2) * lam ^ (2 - α) * (1 + o lam)`. -/
theorem theorem_2_2_b2 {p alpha : ℝ} (hp : 0 < p) (ha1 : 1 < alpha) (ha2 : alpha ≤ 2)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        deriv (u lam) (nearFieldPt p alpha lam) =
          -lam + (p / 2) * lam ^ (2 - alpha) * (1 + o lam) := by
  have ha0 : 0 < alpha := by linarith
  have heq : (fun lam ↦ (deriv (u lam) (nearFieldPt p alpha lam) - (-lam)) /
      ((p / 2) * lam ^ (2 - alpha))) =ᶠ[atTop] fun lam ↦
        (2 / p) * ((-(lam ^ alpha * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
          p * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam) +
          lam ^ (alpha - 2) * ((Real.pi - 2 * singleIonDelta lam) *
            (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
            (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)))) := by
    filter_upwards [deriv_nearField_add_lam_eq hp ha0 hu, eventually_gt_atTop (0 : ℝ)]
      with lam hid hlam
    have hpow2 : lam ^ (2 - alpha) = lam ^ 2 / lam ^ alpha := by
      rw [Real.rpow_sub hlam, Real.rpow_two]
    have hpowm : lam ^ (alpha - 2) = lam ^ alpha / lam ^ 2 := by
      rw [Real.rpow_sub hlam, Real.rpow_two]
    rw [sub_neg_eq_add, hid, hpow2, hpowm]
    field_simp [hp.ne', (Real.rpow_pos_of_pos hlam alpha).ne', hlam.ne']
  have htan0 : Tendsto
      (fun lam ↦ lam ^ alpha * (Real.tan (singleIonDelta lam) - singleIonDelta lam))
      atTop (𝓝 0) := by
    rcases ha2.eq_or_lt with rfl | hlt2
    · simpa using tendsto_lam_sq_mul_tan_singleIonDelta_sub
    · have hev : (fun lam ↦ lam ^ alpha * (Real.tan (singleIonDelta lam) - singleIonDelta lam))
          =ᶠ[atTop] fun lam ↦ lam ^ (alpha - 2) *
            (lam ^ 2 * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        rw [← mul_assoc, ← Real.rpow_two lam, ← Real.rpow_add hlam, sub_add_cancel]
      simpa using ((tendsto_rpow_neg_sub_atTop hlt2).mul
        tendsto_lam_sq_mul_tan_singleIonDelta_sub).congr' hev.symm
  have h1 : Tendsto (fun lam ↦
      (-(lam ^ alpha * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
        p * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam)) atTop (𝓝 (p / 2)) := by
    have hfrac := (htan0.neg.add (tendsto_singleIonTheta_atTop.const_mul p)).div
      (tendsto_lam_mul_nearFieldAngle (p := p) ha1) Real.pi_pos.ne'
    rw [neg_zero, zero_add, show p * (Real.pi / 2) / Real.pi = p / 2 by
      field_simp [Real.pi_pos.ne']] at hfrac
    exact hfrac
  have h2 : Tendsto (fun lam ↦ lam ^ (alpha - 2) *
      ((Real.pi - 2 * singleIonDelta lam) *
        (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
        (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)))) atTop (𝓝 0) := by
    rcases ha2.eq_or_lt with rfl | hlt2
    · simpa using tendsto_nearField_tan_error_zero hp ha0
    · simpa using (tendsto_rpow_neg_sub_atTop hlt2).mul (tendsto_nearField_tan_error_zero hp ha0)
  have htot : Tendsto (fun lam ↦ 2 / p *
      ((-(lam ^ alpha * (Real.tan (singleIonDelta lam) - singleIonDelta lam)) +
          p * singleIonTheta lam) / (lam * nearFieldAngle p alpha lam) +
        lam ^ (alpha - 2) * ((Real.pi - 2 * singleIonDelta lam) *
          (Real.tan (nearFieldAngle p alpha lam) - nearFieldAngle p alpha lam) /
          (nearFieldAngle p alpha lam * Real.tan (nearFieldAngle p alpha lam)))))
      atTop (𝓝 1) := by
    simpa [show (2 / p) * (p / 2) = 1 by field_simp [hp.ne']] using (h1.add h2).const_mul (2 / p)
  refine exists_tendsto_zero_mul_one_add
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      (mul_pos (by positivity) (Real.rpow_pos_of_pos h (2 - alpha))).ne')
    (htot.congr' heq.symm)

/-! ### Near-field expansions for `α = 1` -/

private lemma tendsto_lam_mul_nearFieldAngle_one {p : ℝ} :
    Tendsto (fun lam ↦ lam * nearFieldAngle p 1 lam) atTop (𝓝 ((p + 2) * Real.pi / 2)) := by
  have heq : (fun lam ↦ lam * nearFieldAngle p 1 lam) =ᶠ[atTop]
      fun lam ↦ lam * singleIonDelta lam + p * singleIonTheta lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [nearFieldAngle]; rw [Real.rpow_one]; field_simp [hlam.ne']
  have htot := tendsto_lam_mul_singleIonDelta.add (tendsto_singleIonTheta_atTop.const_mul p)
  rw [show Real.pi + p * (Real.pi / 2) = (p + 2) * Real.pi / 2 by ring] at htot
  exact htot.congr' heq.symm

private lemma tendsto_lam_sq_mul_nearFieldAngle_one_sub {p : ℝ} :
    Tendsto (fun lam ↦ lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam)))
      atTop (𝓝 (-(p + 2) * Real.pi)) := by
  have heq : (fun lam ↦ lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam)))
      =ᶠ[atTop] fun lam ↦
        lam ^ 2 * (singleIonDelta lam - Real.pi / lam) - p * (lam * singleIonDelta lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [nearFieldAngle]; rw [Real.rpow_one, singleIonDelta_def]
    field_simp [hlam.ne']; ring
  have htot := tendsto_lam_sq_mul_singleIonDelta_sub.sub
    (tendsto_lam_mul_singleIonDelta.const_mul p)
  rw [show -2 * Real.pi - p * Real.pi = -(p + 2) * Real.pi by ring] at htot
  exact htot.congr' heq.symm

/-- Critical near-field value expansion for `α = 1` and `p > 0`: there exists `o lam → 0` such that
`u lam (nearFieldPt p 1 lam) =`
`2 * log (1 / lam) + 2 * log ((p + 2) * π / 2) - 4 / lam * (1 + o lam)`. -/
theorem theorem_2_2_c1 {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        u lam (nearFieldPt p 1 lam) =
          2 * Real.log (1 / lam) + 2 * Real.log ((p + 2) * Real.pi / 2) -
            4 / lam * (1 + o lam) := by
  have hc_pos : 0 < (p + 2) * Real.pi / 2 := by positivity
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp one_pos
  have heq : (fun lam ↦ lam * (u lam (nearFieldPt p 1 lam) -
      (2 * Real.log (1 / lam) + 2 * Real.log ((p + 2) * Real.pi / 2)))) =ᶠ[atTop] fun lam ↦
      lam ^ (1 : ℝ) * (2 * Real.log (Real.sin (nearFieldAngle p 1 lam)) -
        (2 * Real.log (1 / lam) + 2 * Real.log ((p + 2) * Real.pi / 2))) := by
    filter_upwards [eventuallyEq_nearField_singleIonSol hp one_pos hu] with lam hu_eq
    rw [hu_eq, Real.rpow_one]
  have hsin_sub : Tendsto (fun lam ↦ lam ^ (1 : ℝ) *
      ((Real.sin (nearFieldAngle p 1 lam) - ((p + 2) * Real.pi / 2) / lam) /
        (((p + 2) * Real.pi / 2) / lam))) atTop (𝓝 (-2)) := by
    have hsplit : (fun lam ↦ lam ^ (1 : ℝ) *
        ((Real.sin (nearFieldAngle p 1 lam) - ((p + 2) * Real.pi / 2) / lam) /
          (((p + 2) * Real.pi / 2) / lam))) =ᶠ[atTop] fun lam ↦
          (lam ^ 2 * (Real.sin (nearFieldAngle p 1 lam) - nearFieldAngle p 1 lam) +
            lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam))) /
            ((p + 2) * Real.pi / 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [Real.rpow_one]; field_simp [hlam.ne', hc_pos.ne']; ring
    have hlim := ((tendsto_lam_sq_mul_sin_sub_id hψ_half
      ⟨(p + 2) * Real.pi / 2, tendsto_lam_mul_nearFieldAngle_one⟩).add
      (tendsto_lam_sq_mul_nearFieldAngle_one_sub (p := p))).div_const ((p + 2) * Real.pi / 2)
    rw [zero_add, show (-(p + 2) * Real.pi) / ((p + 2) * Real.pi / 2) = -2 by
      field_simp [hc_pos.ne']] at hlim
    exact hlim.congr' hsplit.symm
  have hfin := tendsto_two_mul_log_sin_sub_at_rpow hc_pos one_pos hψ_half hsin_sub
  rw [show (2 : ℝ) * (-2) = -4 by norm_num] at hfin
  exact exists_val_sub_four_div_lam (hfin.congr' heq.symm)

/-- Critical near-field derivative expansion for `α = 1` and `p > 0`: there exists `o lam → 0` such
that `deriv (u lam) (nearFieldPt p 1 lam) = -(2 / (p + 2)) * lam + o lam`. -/
theorem theorem_2_2_c2 {p : ℝ} (hp : 0 < p) {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        deriv (u lam) (nearFieldPt p 1 lam) = -(2 / (p + 2)) * lam + o lam := by
  have hp2 : 0 < p + 2 := by linarith
  have hc_pos : 0 < (p + 2) * Real.pi / 2 := by positivity
  have hψ_half := eventually_nearFieldAngle_mem_Ioo hp one_pos
  have heq : (fun lam ↦ deriv (u lam) (nearFieldPt p 1 lam) + 2 / (p + 2) * lam) =ᶠ[atTop]
      fun lam ↦
        (2 * (lam * singleIonDelta lam) + 2 / (p + 2) *
          (lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam)))) /
          (lam * nearFieldAngle p 1 lam) +
          (Real.pi - 2 * singleIonDelta lam) *
            (Real.tan (nearFieldAngle p 1 lam) - nearFieldAngle p 1 lam) /
            (nearFieldAngle p 1 lam * Real.tan (nearFieldAngle p 1 lam)) := by
    filter_upwards [eventuallyEq_deriv_nearField_singleIonSol hp one_pos hu, hψ_half,
      eventually_gt_atTop (0 : ℝ)] with lam hd hψm hlam
    rw [hd, deriv_nearField_decomp hψm]
    have hmain : -(Real.pi - 2 * singleIonDelta lam) / nearFieldAngle p 1 lam +
        2 / (p + 2) * lam =
        (2 * (lam * singleIonDelta lam) + 2 / (p + 2) *
          (lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam)))) /
          (lam * nearFieldAngle p 1 lam) := by
      field_simp [hψm.1.ne', hlam.ne', hp2.ne']; ring
    linarith
  have hnum : Tendsto (fun lam ↦
      2 * (lam * singleIonDelta lam) + 2 / (p + 2) *
        (lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam))))
      atTop (𝓝 0) := by
    have htot := (tendsto_lam_mul_singleIonDelta.const_mul 2).add
      ((tendsto_lam_sq_mul_nearFieldAngle_one_sub (p := p)).const_mul (2 / (p + 2)))
    rw [show 2 * Real.pi + 2 / (p + 2) * (-(p + 2) * Real.pi) = 0 by
      field_simp [hp2.ne']; ring] at htot
    exact htot
  have hfrac : Tendsto (fun lam ↦
      (2 * (lam * singleIonDelta lam) + 2 / (p + 2) *
        (lam ^ 2 * (nearFieldAngle p 1 lam - (p + 2) * Real.pi / (2 * lam)))) /
        (lam * nearFieldAngle p 1 lam)) atTop (𝓝 0) := by
    have hdiv := hnum.div (tendsto_lam_mul_nearFieldAngle_one (p := p)) hc_pos.ne'
    rw [zero_div] at hdiv
    exact hdiv
  have hdiff0 : Tendsto (fun lam ↦ deriv (u lam) (nearFieldPt p 1 lam) + 2 / (p + 2) * lam)
      atTop (𝓝 0) := by
    simpa using (hfrac.add (tendsto_nearField_tan_error_zero hp one_pos)).congr' heq.symm
  exact ⟨fun lam ↦ deriv (u lam) (nearFieldPt p 1 lam) + 2 / (p + 2) * lam, hdiff0,
    Eventually.of_forall fun lam ↦ by ring⟩

end Papers.arxiv_2105_06626
