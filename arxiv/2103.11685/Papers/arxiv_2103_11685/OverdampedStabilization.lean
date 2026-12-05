module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.FirstRevolutionPrufer

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Large-$\nu$ Global Smoothness and Uniform Stabilization (Repaired Proposition 2.3)

This module formalizes the sharp repaired Proposition 2.3 (`\label{utv2.3}`, lines 492–509) for
Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of
cold collisional plasma* (`arXiv:2103.11685`), proving that whenever $P_0, E_0 \in C^2(\mathbb{R})$
with uniformly bounded $P_0, E_0, P_0', E_0'$ and uniformly positive initial electron density
$1 - E_0'(\rho) \ge \delta > 0$, there exists a collision-rate threshold $\nu_0 > 2$ above which
the Cauchy problem admits a global classical $C^2$ solution on $\mathbb{R} \times [0, \infty)$ that
stabilizes uniformly on $\mathbb{R}$ (with exponential decay of $(P, E, \partial_\rho P,
\partial_\rho E)$ to $(0, 0, 0, 0)$).

## Main declarations

* `Papers.arxiv_2103_11685.exists_nu_global_classicalPlasmaSolution_of_bounded_pos_density`:
  repaired Proposition 2.3 proving uniform characteristic Jacobian lower bound
  $J \ge \frac{1}{2}\min(\delta, 1)$, global $C^2$ classical existence on
  $\mathbb{R} \times [0, \infty)$, and uniform exponential stabilization of
  $(P, E, \partial_\rho P, \partial_\rho E) \to (0, 0, 0, 0)$ as $\theta \to \infty$ for all
  $\nu \ge \nu_0$.

## Source correspondence

* Section 3.1 (repaired Proposition 2.3, lines 492–509):
  - `Papers.arxiv_2103_11685.exists_nu_global_classicalPlasmaSolution_of_bounded_pos_density`

## Formalization Notes

See `Papers.arxiv_2103_11685.OverdampedCounterexamples` for counterexamples showing that literal
Proposition 2.3 requires both uniform positivity $1 - E_0' \ge \delta > 0$ and boundedness of
$(P_0', E_0')$, and `Papers.arxiv_2103_11685.HyperbolicRegime` for the hyperbolic comparison
formulas and errata in lines 479–488 and 504.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Sharp repaired Proposition 2.3: large-$\nu$ global smoothness & uniform stabilization -/

private lemma nu_mul_exp_neg_le_one {ν : ℝ} (_hν : 0 ≤ ν) : ν * Real.exp (-ν) ≤ 1 := by
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos ν), one_mul]
  exact (Real.add_one_le_exp ν).trans' (by linarith)

private lemma overdamped_Icc01_bounds {P₀ E₀ : ℝ → ℝ} {ρ₀ ν B δ₀ : ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hB_ge1 : 1 ≤ B) (hν_pos : 0 < ν)
    (hα_bd : |deriv E₀ ρ₀| ≤ B - 1) (hβ_bd : |deriv P₀ ρ₀| ≤ B - 1)
    (hν_step1 : 3 * B / ν ≤ δ₀ / 4) (hδ₀_le1 : δ₀ ≤ 1) :
    (∀ s ∈ Icc (0 : ℝ) 1, |charETilde ν P₀ E₀ ρ₀ s| ≤ B + 1 / 2) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, |charETilde ν P₀ E₀ ρ₀ s - deriv E₀ ρ₀| ≤ δ₀ / 4) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, δ₀ / 2 ≤ charJacobian ν P₀ E₀ ρ₀ s) ∧
    |charPTilde ν P₀ E₀ ρ₀ 1| ≤ 3 * B / ν := by
  let α := deriv E₀ ρ₀
  let β := deriv P₀ ρ₀
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let J := charJacobian ν P₀ E₀ ρ₀
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  have hPt_cont : Continuous Pt := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hEt_cont : Continuous Et := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2.continuousAt
  have h_on_Icc01 : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (∀ r ∈ Icc 0 s, |Et r| ≤ B + 1 / 2) →
      |Pt s| ≤ |β| * Real.exp (-ν * s) + (B + 1 / 2) / ν ∧ |Et s - α| ≤ 3 * B / ν := by
    intro s hs hEt_bd
    have hPt_sub : ∀ r ∈ Icc 0 s, |Pt r| ≤ |β| * Real.exp (-ν * r) + (B + 1 / 2) / ν := by
      intro r hr
      have hder : ∀ u, HasDerivAt (fun x ↦ Real.exp (ν * x) * Pt x)
          (-(Real.exp (ν * u) * Et u)) u := fun u ↦ by
        have hexp : HasDerivAt (fun x ↦ Real.exp (ν * x)) (ν * Real.exp (ν * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).const_mul ν).exp
        exact (hexp.mul (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ u).1).congr_deriv
          (by ring)
      have hcont_int : Continuous (fun u ↦ -(Real.exp (ν * u) * Et u)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hEt_cont).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder u)
        (hcont_int.intervalIntegrable 0 r)
      have h0_val : Real.exp (ν * 0) * Pt 0 = β := by simp [Pt, β]
      have heq_mul :
          Real.exp (ν * r) * Pt r = β - ∫ u in (0 : ℝ)..r, Real.exp (ν * u) * Et u := by
        rw [intervalIntegral.integral_neg] at hftc; linarith
      have hint_le : |∫ u in (0 : ℝ)..r, Real.exp (ν * u) * Et u| ≤
          ∫ u in (0 : ℝ)..r, (B + 1 / 2) * Real.exp (ν * u) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hr.1).trans
          (intervalIntegral.integral_mono_on hr.1
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              hEt_cont).abs.intervalIntegrable 0 r)
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
              (B + 1 / 2)).intervalIntegrable 0 r) fun u hu ↦ ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hEt_bd u ⟨hu.1, hu.2.trans hr.2⟩) (Real.exp_pos _).le
      have hint_eval : ∫ u in (0 : ℝ)..r, (B + 1 / 2) * Real.exp (ν * u) =
          (B + 1 / 2) / ν * (Real.exp (ν * r) - 1) := by
        have hder2 : ∀ u, HasDerivAt (fun x ↦ (B + 1 / 2) / ν * Real.exp (ν * x))
            ((B + 1 / 2) * Real.exp (ν * u)) u := fun u ↦ by
          have hexp : HasDerivAt (fun x ↦ Real.exp (ν * x)) (ν * Real.exp (ν * u)) u := by
            simpa [mul_comm] using ((hasDerivAt_id u).const_mul ν).exp
          refine (hexp.const_mul ((B + 1 / 2) / ν)).congr_deriv ?_
          field_simp [hν_pos.ne']
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder2 u)
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
            (B + 1 / 2)).intervalIntegrable 0 r)
        simpa [mul_sub] using hftc2
      have h_abs : Real.exp (ν * r) * |Pt r| ≤
          |β| + (B + 1 / 2) / ν * (Real.exp (ν * r) - 1) := by
        calc Real.exp (ν * r) * |Pt r| = |Real.exp (ν * r) * Pt r| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          _ = |β - ∫ u in (0 : ℝ)..r, Real.exp (ν * u) * Et u| := by rw [heq_mul]
          _ ≤ |β| + |∫ u in (0 : ℝ)..r, Real.exp (ν * u) * Et u| := abs_sub _ _
          _ ≤ |β| + (B + 1 / 2) / ν * (Real.exp (ν * r) - 1) := by linarith [hint_le, hint_eval]
      have h_exp_neg : Real.exp (-ν * r) = (Real.exp (ν * r))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      have hexp_ne : Real.exp (ν * r) ≠ 0 := (Real.exp_pos _).ne'
      calc |Pt r| = (Real.exp (ν * r) * |Pt r|) * Real.exp (-ν * r) := by
            rw [h_exp_neg, mul_assoc, mul_comm (|Pt r|), ← mul_assoc,
              mul_inv_cancel₀ hexp_ne, one_mul]
        _ ≤ (|β| + (B + 1 / 2) / ν * (Real.exp (ν * r) - 1)) * Real.exp (-ν * r) :=
            mul_le_mul_of_nonneg_right h_abs (Real.exp_pos _).le
        _ = |β| * Real.exp (-ν * r) + (B + 1 / 2) / ν * (1 - Real.exp (-ν * r)) := by
            rw [h_exp_neg]; field_simp [hexp_ne]
        _ ≤ |β| * Real.exp (-ν * r) + (B + 1 / 2) / ν := by
            have : 0 ≤ (B + 1 / 2) / ν * Real.exp (-ν * r) := by positivity
            linarith
    have hEt_sub : |Et s - α| ≤ 3 * B / ν := by
      have hcontK : Continuous (fun u ↦ relCurvature (charP ν P₀ E₀ ρ₀ u) * Pt u) :=
        (contDiff_relCurvature.continuous.comp (continuous_iff_continuousAt.2 fun u ↦
          (hasDerivAt_charP ν P₀ E₀ ρ₀ u).continuousAt)).mul hPt_cont
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ u).2)
        (hcontK.intervalIntegrable 0 s)
      change ∫ y in (0 : ℝ)..s, relCurvature (charP ν P₀ E₀ ρ₀ y) * Pt y = Et s - Et 0 at hftc
      have h0_val : Et 0 = α := by simp [Et, α]
      rw [h0_val] at hftc
      have hint_le : |Et s - α| ≤
          ∫ u in (0 : ℝ)..s, (|β| * Real.exp (-ν * u) + (B + 1 / 2) / ν) := by
        rw [← hftc]
        refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
          (intervalIntegral.integral_mono_on hs.1 (hcontK.abs.intervalIntegrable 0 s)
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
              (|β|)).add continuous_const |>.intervalIntegrable 0 s) fun u hu ↦ ?_)
        rw [abs_mul, abs_of_pos (relCurvature_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (relCurvature_le_one _)).trans (hPt_sub u hu)
      have hint_eval : ∫ u in (0 : ℝ)..s, (|β| * Real.exp (-ν * u) + (B + 1 / 2) / ν) =
          |β| / ν * (1 - Real.exp (-ν * s)) + (B + 1 / 2) / ν * s := by
        have hder2 : ∀ u, HasDerivAt
            (fun x ↦ -(|β| / ν) * Real.exp (-ν * x) + (B + 1 / 2) / ν * x)
            (|β| * Real.exp (-ν * u) + (B + 1 / 2) / ν) u := fun u ↦ by
          have hexp : HasDerivAt (fun x ↦ Real.exp (-ν * x)) (-ν * Real.exp (-ν * u)) u := by
            simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-ν)).exp
          refine ((hexp.const_mul (-(|β| / ν))).add ((hasDerivAt_id u).const_mul
            ((B + 1 / 2) / ν))).congr_deriv ?_
          field_simp [hν_pos.ne']
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hder2 u)
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
            (|β|)).add continuous_const |>.intervalIntegrable 0 s)
        simp only [mul_zero, add_zero, Real.exp_zero, mul_one, sub_neg_eq_add] at hftc2
        exact hftc2.trans (by ring)
      rw [hint_eval] at hint_le
      have h1 : |β| / ν * (1 - Real.exp (-ν * s)) ≤ |β| / ν := by
        have : 0 ≤ |β| / ν * Real.exp (-ν * s) := by positivity
        linarith
      have h2 : (B + 1 / 2) / ν * s ≤ (B + 1 / 2) / ν :=
        mul_le_of_le_one_right (by positivity) hs.2
      have h3 : |β| + (B + 1 / 2) ≤ 3 * B := by linarith [hB_ge1, hβ_bd]
      have h4 : (|β| + (B + 1 / 2)) / ν ≤ 3 * B / ν :=
        div_le_div_of_nonneg_right h3 hν_pos.le
      linarith [show |β| / ν + (B + 1 / 2) / ν = (|β| + (B + 1 / 2)) / ν by ring]
    exact ⟨hPt_sub s (right_mem_Icc.2 hs.1), hEt_sub⟩
  have hEt_01_bd : ∀ s ∈ Icc (0 : ℝ) 1, |Et s| ≤ B + 1 / 2 := by
    by_contra hnot; push Not at hnot
    obtain ⟨s_bad, hs_bad, hEt_bad⟩ := hnot
    let S := {s ∈ Icc (0 : ℝ) 1 | B + 1 / 2 ≤ |Et s|}
    have hS_ne : S.Nonempty := ⟨s_bad, hs_bad, hEt_bad.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    let s₀ := sInf S
    have hs₀_mem : s₀ ∈ S := IsClosed.csInf_mem (by
      have heq : S = Icc 0 1 ∩ (fun x ↦ |Et x|) ⁻¹' Ici (B + 1 / 2) := by ext y; simp [S]
      rw [heq]; exact (continuous_abs.comp hEt_cont).continuousOn.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici) hS_ne hS_bdd
    have h_before : ∀ r ∈ Icc 0 s₀, |Et r| ≤ B + 1 / 2 := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h ↦ by
          have h0 : |Et 0| ≤ B - 1 := by simp [Et, hα_bd]
          linarith [h ▸ hs₀_mem.2]
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1
          ((continuous_abs.comp hEt_cont).continuousAt.eventually (isOpen_Ioi.mem_nhds hgt))
        let x := max 0 (s₀ - δ / 2)
        have hx_lt : x < s₀ := max_lt hs₀_pos (by linarith)
        have hx_bd : B + 1 / 2 < |Et x| := hδp (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx_lt.le)]
          linarith [le_max_right 0 (s₀ - δ / 2)])
        exact (csInf_le hS_bdd ⟨⟨le_max_left _ _, hx_lt.le.trans hs₀_mem.1.2⟩,
          hx_bd.le⟩).not_gt hx_lt
      · by_contra hgt; push Not at hgt
        exact (csInf_le hS_bdd ⟨⟨hr.1, hr.2.trans hs₀_mem.1.2⟩, hgt.le⟩).not_gt hlt
    have hsub := (h_on_Icc01 hs₀_mem.1 h_before).2
    have htri : |Et s₀| ≤ |α| + |Et s₀ - α| := by
      calc |Et s₀| = |α + (Et s₀ - α)| := by ring_nf
        _ ≤ |α| + |Et s₀ - α| := abs_add_le _ _
    have h3B_lt : 3 * B / ν ≤ 1 / 4 := hν_step1.trans (by linarith)
    linarith [hs₀_mem.2, hα_bd, htri]
  have h01_res : ∀ s ∈ Icc (0 : ℝ) 1, |Et s - α| ≤ δ₀ / 4 := fun s hs ↦
    (h_on_Icc01 hs fun r hr ↦ hEt_01_bd r ⟨hr.1, hr.2.trans hs.2⟩).2.trans hν_step1
  have hJ_01 : ∀ s ∈ Icc (0 : ℝ) 1, δ₀ / 2 ≤ J s := fun s hs ↦ by
    have hJeq : J s = 1 - α + α + (Et s - α) := by
      dsimp only [J, Et, α]
      rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 ρ₀ s]; ring
    rw [hJeq]
    have h_lo := (abs_le.1 (h01_res s hs)).1
    linarith
  have hPt1_bd : |Pt 1| ≤ 3 * B / ν := by
    have h1 := (h_on_Icc01 (right_mem_Icc.2 zero_le_one) hEt_01_bd).1
    have hne : ν * Real.exp (-ν) ≤ 1 := nu_mul_exp_neg_le_one hν_pos.le
    have h_mul : |β| * Real.exp (-ν * 1) ≤ |β| / ν := by
      rw [mul_one, le_div_iff₀ hν_pos]; nlinarith [abs_nonneg β]
    have hsum : (|β| + (B + 1 / 2)) / ν ≤ 3 * B / ν :=
      div_le_div_of_nonneg_right (by linarith [hβ_bd, hB_ge1]) hν_pos.le
    linarith [show |β| / ν + (B + 1 / 2) / ν = (|β| + (B + 1 / 2)) / ν by ring]
  exact ⟨hEt_01_bd, h01_res, hJ_01, hPt1_bd⟩

private lemma overdamped_exp_decay_ge1 {P₀ E₀ : ℝ → ℝ} {ρ₀ ν B Km : ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hB_ge1 : 1 ≤ B) (hν_ge4 : 4 ≤ ν) (hKm_pos : 0 < Km) (hKm_le1 : Km ≤ 1)
    (hKm_curv : ∀ θ ≥ 0, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ))
    (hEt1 : |charETilde ν P₀ E₀ ρ₀ 1| ≤ B + 1 / 2)
    (hPt1 : |charPTilde ν P₀ E₀ ρ₀ 1| ≤ 3 * B / ν) :
    (∀ t ≥ 1, |ν * charPTilde ν P₀ E₀ ρ₀ t + charETilde ν P₀ E₀ ρ₀ t| ≤
      5 * B * Real.exp (-(ν / 4 * (t - 1))) +
        12 * B / ν ^ 2 * Real.exp (-(Km / ν * (t - 1)))) ∧
    (∀ t ≥ 1, charPTilde ν P₀ E₀ ρ₀ t ^ 2 + charETilde ν P₀ E₀ ρ₀ t ^ 2 ≤
      52 * B ^ 2 * Real.exp (-(2 * Km / ν * (t - 1)))) := by
  have hν_pos : 0 < ν := by linarith only [hν_ge4]
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let Y : ℝ → ℝ := fun t ↦ ν * Pt t + Et t
  let V : ℝ → ℝ := fun t ↦ Y t ^ 2 + Et t ^ 2
  have hY_at1 : |Y 1| ≤ 4 * B + 1 / 2 := by
    calc |Y 1| ≤ |ν * Pt 1| + |Et 1| := abs_add_le _ _
      _ = ν * |Pt 1| + |Et 1| := by rw [abs_mul, abs_of_pos hν_pos]
      _ ≤ ν * (3 * B / ν) + (B + 1 / 2) :=
          by linarith only [mul_le_mul_of_nonneg_left hPt1 hν_pos.le, hEt1]
      _ = 4 * B + 1 / 2 := by rw [mul_div_cancel₀ _ hν_pos.ne']; ring
  have hV_at1 : V 1 ≤ 27 * B ^ 2 := by
    have hEt1_sq : Et 1 ^ 2 ≤ (B + 1 / 2) ^ 2 := by
      rw [← sq_abs (Et 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hEt1 2
    have hY1_sq : Y 1 ^ 2 ≤ (4 * B + 1 / 2) ^ 2 := by
      rw [← sq_abs (Y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hY_at1 2
    have hB_sq : 1 ≤ B ^ 2 := by nlinarith only [hB_ge1]
    dsimp [V]; nlinarith only [hY1_sq, hEt1_sq, hB_ge1, hB_sq]
  have hY_der : ∀ t, HasDerivAt Y
      (-(ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Y t -
        (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t) t := fun t ↦ by
    obtain ⟨h1, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact ((h1.const_mul ν).add h2).congr_deriv (by dsimp [Y]; field_simp [hν_pos.ne']; ring)
  have hV_der : ∀ t ∈ Ici (1 : ℝ), HasDerivAt V
      (-2 * (ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Y t ^ 2 -
        2 * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t ^ 2) t := fun t _ ↦ by
    obtain ⟨-, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    have hE' : HasDerivAt Et (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν * Y t -
        relCurvature (charP ν P₀ E₀ ρ₀ t) / ν * Et t) t :=
      h2.congr_deriv (by dsimp [Y]; field_simp [hν_pos.ne']; ring)
    exact (((hY_der t).pow 2).add (hE'.pow 2)).congr_deriv (by ring)
  have hV_le : ∀ t ∈ Ici (1 : ℝ),
      (-2 * (ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Y t ^ 2 -
        2 * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t ^ 2) ≤ -(2 * Km / ν) * V t :=
    fun t ht ↦ by
      have hK_lo : Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ t) :=
        hKm_curv t (le_trans zero_le_one ht)
      have hK_hi : relCurvature (charP ν P₀ E₀ ρ₀ t) ≤ 1 := relCurvature_le_one _
      have hcoeff_Y : Km / ν ≤ ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν := by
        have h1 : relCurvature (charP ν P₀ E₀ ρ₀ t) / ν ≤ 1 / ν :=
          div_le_div_of_nonneg_right hK_hi hν_pos.le
        have h2 : Km / ν ≤ 1 / ν := div_le_div_of_nonneg_right hKm_le1 hν_pos.le
        have h3 : 2 / ν ≤ ν := by rw [div_le_iff₀ hν_pos]; nlinarith only [hν_ge4]
        have h2div : 2 / ν = 1 / ν + 1 / ν := by ring
        linarith only [h1, h2, h3, h2div]
      have hcoeff_E : Km / ν ≤ relCurvature (charP ν P₀ E₀ ρ₀ t) / ν :=
        div_le_div_of_nonneg_right hK_lo hν_pos.le
      have hY := mul_le_mul_of_nonneg_right hcoeff_Y (sq_nonneg (Y t))
      have hE := mul_le_mul_of_nonneg_right hcoeff_E (sq_nonneg (Et t))
      dsimp [V]
      nlinarith only [hY, hE, show 2 * Km / ν = 2 * (Km / ν) by ring]
  have hV_decay : ∀ t ≥ 1, V t ≤ 27 * B ^ 2 * Real.exp (-(2 * Km / ν * (t - 1))) :=
    fun t ht ↦ (TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hV_der hV_le ht).trans
      (mul_le_mul_of_nonneg_right hV_at1 (Real.exp_pos _).le)
  let μ := Km / ν
  have hμ_pos : 0 < μ := div_pos hKm_pos hν_pos
  have hEt_decay : ∀ t ≥ 1, |Et t| ≤ 6 * B * Real.exp (-(μ * (t - 1))) := fun t ht ↦ by
    have hsq : Et t ^ 2 ≤ (6 * B * Real.exp (-(μ * (t - 1)))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h1 : Et t ^ 2 ≤ V t := by dsimp [V]; linarith only [sq_nonneg (Y t)]
      have hexp : ((2 : ℕ) : ℝ) * (-(μ * (t - 1))) = -(2 * Km / ν * (t - 1)) := by
        dsimp [μ]; ring
      rw [hexp]
      exact h1.trans ((hV_decay t ht).trans
        (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg B]) (Real.exp_pos _).le))
    exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (by positivity)
  let Z : ℝ → ℝ := fun t ↦ Real.exp (μ * (t - 1)) * Y t
  let C₀ := 144 * B ^ 2 / ν ^ 4
  let W_Z : ℝ → ℝ := fun t ↦ Z t ^ 2 - C₀
  have hZ_der : ∀ t, HasDerivAt Z
      (-(ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν - μ) * Z t -
        Real.exp (μ * (t - 1)) * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t) t :=
    fun t ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (μ * (s - 1))) (μ * Real.exp (μ * (t - 1))) t := by
        simpa [mul_one, mul_comm] using (((hasDerivAt_id t).sub_const 1).const_mul μ).exp
      exact (hexp.mul (hY_der t)).congr_deriv (by dsimp [Z]; ring)
  have hWZ_der : ∀ t ∈ Ici (1 : ℝ), HasDerivAt W_Z
      (-2 * (ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν - μ) * Z t ^ 2 -
        2 * Z t * (Real.exp (μ * (t - 1)) * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t))
      t := fun t _ ↦ (((hZ_der t).pow 2).sub_const C₀).congr_deriv (by ring)
  have hWZ_le : ∀ t ∈ Ici (1 : ℝ),
      (-2 * (ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν - μ) * Z t ^ 2 -
        2 * Z t * (Real.exp (μ * (t - 1)) * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t)) ≤
        -(ν / 2) * W_Z t := fun t ht ↦ by
    have hK_hi : relCurvature (charP ν P₀ E₀ ρ₀ t) ≤ 1 := relCurvature_le_one _
    have hgap : ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν - μ ≥ ν / 2 := by
      have h1 : relCurvature (charP ν P₀ E₀ ρ₀ t) / ν ≤ 1 / ν :=
        div_le_div_of_nonneg_right hK_hi hν_pos.le
      have h2 : μ ≤ 1 / ν := div_le_div_of_nonneg_right hKm_le1 hν_pos.le
      have h3 : 2 / ν ≤ ν / 2 := by
        rw [div_le_div_iff₀ hν_pos zero_lt_two]; nlinarith only [hν_ge4]
      have h2div : 2 / ν = 1 / ν + 1 / ν := by ring
      dsimp [μ] at h2 ⊢; linarith only [h1, h2, h3, h2div]
    have h_pert_bd : |Real.exp (μ * (t - 1)) *
        (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t| ≤ 6 * B / ν := by
      have heq_e : Real.exp (μ * (t - 1)) * |Et t| ≤ 6 * B := by
        calc Real.exp (μ * (t - 1)) * |Et t|
            ≤ Real.exp (μ * (t - 1)) * (6 * B * Real.exp (-(μ * (t - 1)))) :=
                mul_le_mul_of_nonneg_left (hEt_decay t ht) (Real.exp_pos _).le
          _ = 6 * B * (Real.exp (μ * (t - 1)) * Real.exp (-(μ * (t - 1)))) := by ring
          _ = 6 * B := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hK_pos_le : |relCurvature (charP ν P₀ E₀ ρ₀ t) / ν| ≤ 1 / ν := by
        rw [abs_of_pos (div_pos (relCurvature_pos _) hν_pos)]
        exact div_le_div_of_nonneg_right hK_hi hν_pos.le
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (μ * (t - 1)) * |relCurvature (charP ν P₀ E₀ ρ₀ t) / ν| * |Et t|
          ≤ Real.exp (μ * (t - 1)) * (1 / ν) * |Et t| := by gcongr
        _ = (1 / ν) * (Real.exp (μ * (t - 1)) * |Et t|) := by ring
        _ ≤ (1 / ν) * (6 * B) := mul_le_mul_of_nonneg_left heq_e (by positivity)
        _ = 6 * B / ν := by ring
    have h_cross : |2 * Z t * (Real.exp (μ * (t - 1)) *
        (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t)| ≤
        (ν / 2) * Z t ^ 2 + 72 * B ^ 2 / ν ^ 3 := by
      have hsq := sq_nonneg (√(ν / 2) * |Z t| - √(72 * B ^ 2 / ν ^ 3))
      have hprod : 2 * (√(ν / 2) * √(72 * B ^ 2 / ν ^ 3)) * |Z t| ≤
          (ν / 2) * Z t ^ 2 + 72 * B ^ 2 / ν ^ 3 := by
        have h1 := Real.sq_sqrt (by positivity : 0 ≤ ν / 2)
        have h2 := Real.sq_sqrt (by positivity : 0 ≤ 72 * B ^ 2 / ν ^ 3)
        have h3 := sq_abs (Z t)
        nlinarith only [hsq, h1, h2, h3]
      have hc_eq : √(ν / 2) * √(72 * B ^ 2 / ν ^ 3) = 6 * B / ν := by
        rw [← Real.sqrt_mul (by positivity), show ν / 2 * (72 * B ^ 2 / ν ^ 3) =
          (6 * B / ν) ^ 2 by field_simp [hν_pos.ne']; ring]
        exact Real.sqrt_sq (by positivity)
      rw [hc_eq] at hprod
      have h1 : |2 * Z t * (Real.exp (μ * (t - 1)) *
          (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t)| ≤ 2 * (6 * B / ν) * |Z t| := by
        rw [abs_mul, abs_mul, abs_two]
        calc 2 * |Z t| *
              |Real.exp (μ * (t - 1)) * (relCurvature (charP ν P₀ E₀ ρ₀ t) / ν) * Et t|
            ≤ 2 * |Z t| * (6 * B / ν) := by gcongr
          _ = 2 * (6 * B / ν) * |Z t| := by ring
      exact h1.trans hprod
    have hZ_sq : -2 * (ν - relCurvature (charP ν P₀ E₀ ρ₀ t) / ν - μ) * Z t ^ 2 ≤
        -ν * Z t ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hgap (sq_nonneg (Z t))
      nlinarith only [hm]
    dsimp [W_Z, C₀]
    have hC : -(ν / 2) * (Z t ^ 2 - 144 * B ^ 2 / ν ^ 4) =
        -(ν / 2) * Z t ^ 2 + 72 * B ^ 2 / ν ^ 3 := by
      field_simp [hν_pos.ne']; ring
    linarith only [hZ_sq, hC, (abs_le.1 h_cross).1]
  have hY_decay : ∀ t ≥ 1, |Y t| ≤ 5 * B * Real.exp (-(ν / 4 * (t - 1))) +
      12 * B / ν ^ 2 * Real.exp (-(μ * (t - 1))) := fun t ht ↦ by
    have hWZ_dec := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hWZ_der hWZ_le ht
    have hW1 : W_Z 1 ≤ 25 * B ^ 2 := by
      have hZ1 : Z 1 ^ 2 ≤ 25 * B ^ 2 := by
        simp only [Z, sub_self, mul_zero, Real.exp_zero, one_mul]
        rw [← sq_abs (Y 1)]
        exact (pow_le_pow_left₀ (abs_nonneg _) hY_at1 2).trans (by nlinarith only [hB_ge1])
      dsimp [W_Z, C₀]; linarith only [hZ1, show 0 ≤ 144 * B ^ 2 / ν ^ 4 by positivity]
    have hZ_sq : Z t ^ 2 ≤
        (5 * B * Real.exp (-(ν / 4 * (t - 1)))) ^ 2 + (12 * B / ν ^ 2) ^ 2 := by
      have h1 : Z t ^ 2 ≤ 25 * B ^ 2 * Real.exp (-(ν / 2 * (t - 1))) + C₀ := by
        have := hWZ_dec.trans (mul_le_mul_of_nonneg_right hW1 (Real.exp_pos _).le)
        dsimp [W_Z] at this; linarith only [this]
      have hexp2 : Real.exp (-(ν / 2 * (t - 1))) = Real.exp (-(ν / 4 * (t - 1))) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hC₀_eq : C₀ = (12 * B / ν ^ 2) ^ 2 := by dsimp [C₀]; ring
      rw [hexp2, hC₀_eq] at h1
      linarith only [h1, show (5 * B * Real.exp (-(ν / 4 * (t - 1)))) ^ 2 =
        25 * B ^ 2 * Real.exp (-(ν / 4 * (t - 1))) ^ 2 by ring]
    have hZ_abs : |Z t| ≤ 5 * B * Real.exp (-(ν / 4 * (t - 1))) + 12 * B / ν ^ 2 := by
      have hsq : |Z t| ^ 2 ≤
          (5 * B * Real.exp (-(ν / 4 * (t - 1))) + 12 * B / ν ^ 2) ^ 2 := by
        rw [sq_abs]
        exact hZ_sq.trans (by
          nlinarith only [show 0 ≤ 5 * B * Real.exp (-(ν / 4 * (t - 1))) by positivity,
            show 0 ≤ 12 * B / ν ^ 2 by positivity])
      exact le_of_sq_le_sq hsq (by positivity)
    have heqY : Y t = Real.exp (-(μ * (t - 1))) * Z t := by
      dsimp [Z]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hexp_le1 : Real.exp (-(μ * (t - 1))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ_pos.le (sub_nonneg.2 ht)))
    have hm1 : Real.exp (-(μ * (t - 1))) * (5 * B * Real.exp (-(ν / 4 * (t - 1)))) ≤
        5 * B * Real.exp (-(ν / 4 * (t - 1))) := by
      rw [mul_comm (Real.exp _)]
      exact mul_le_of_le_one_right (by positivity) hexp_le1
    have hm2 : Real.exp (-(μ * (t - 1))) * |Z t| ≤ Real.exp (-(μ * (t - 1))) *
        (5 * B * Real.exp (-(ν / 4 * (t - 1))) + 12 * B / ν ^ 2) :=
      mul_le_mul_of_nonneg_left hZ_abs (Real.exp_pos _).le
    have heq_abs : |Y t| = Real.exp (-(μ * (t - 1))) * |Z t| := by
      rw [heqY, abs_mul, abs_of_pos (Real.exp_pos _)]
    have heq_rhs : Real.exp (-(μ * (t - 1))) *
        (5 * B * Real.exp (-(ν / 4 * (t - 1))) + 12 * B / ν ^ 2) =
        Real.exp (-(μ * (t - 1))) * (5 * B * Real.exp (-(ν / 4 * (t - 1)))) +
        12 * B / ν ^ 2 * Real.exp (-(μ * (t - 1))) := by ring
    linarith only [heq_abs, hm2, hm1, heq_rhs]
  have htilde_decay : ∀ θ ≥ 1, Pt θ ^ 2 + Et θ ^ 2 ≤
      52 * B ^ 2 * Real.exp (-(2 * Km / ν * (θ - 1))) := fun θ hθ ↦ by
    have hV := hV_decay θ hθ
    have hPt_eq : Pt θ = (Y θ - Et θ) / ν := by dsimp [Y]; field_simp [hν_pos.ne']; ring
    have hPt_sq : Pt θ ^ 2 ≤ 2 * (Y θ ^ 2 + Et θ ^ 2) / ν ^ 2 := by
      rw [hPt_eq, div_pow]
      exact div_le_div_of_nonneg_right
        (by nlinarith only [sq_nonneg (Y θ + Et θ)]) (by positivity)
    have h1_bd : 2 / ν ^ 2 + 1 ≤ 52 / 27 := by
      have h16 : (16 : ℝ) ≤ ν ^ 2 := by nlinarith only [hν_ge4]
      have : 2 / ν ^ 2 ≤ 2 / 16 := div_le_div_of_nonneg_left zero_le_two (by norm_num) h16
      linarith only [this]
    have hsum : Pt θ ^ 2 + Et θ ^ 2 ≤ (2 / ν ^ 2 + 1) * V θ := by
      dsimp [V] at hV ⊢
      have hmul_div : 2 * (Y θ ^ 2 + Et θ ^ 2) / ν ^ 2 = 2 / ν ^ 2 * (Y θ ^ 2 + Et θ ^ 2) := by
        ring
      have hpos_coef : 0 ≤ 2 / ν ^ 2 := by positivity
      nlinarith only [hPt_sq, hmul_div, sq_nonneg (Y θ), hpos_coef]
    calc Pt θ ^ 2 + Et θ ^ 2 ≤ (52 / 27 : ℝ) * V θ :=
          hsum.trans (mul_le_mul_of_nonneg_right h1_bd (by dsimp [V]; positivity))
      _ ≤ (52 / 27 : ℝ) * (27 * B ^ 2 * Real.exp (-(2 * Km / ν * (θ - 1)))) :=
          mul_le_mul_of_nonneg_left hV (by norm_num)
      _ = 52 * B ^ 2 * Real.exp (-(2 * Km / ν * (θ - 1))) := by ring
  exact ⟨hY_decay, htilde_decay⟩

private lemma overdamped_J_ge1 {P₀ E₀ : ℝ → ℝ} {ρ₀ ν B Km δ₀ : ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hB_nn : 0 ≤ B) (hν_pos : 0 < ν) (hKm_pos : 0 < Km)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le1 : δ₀ ≤ 1)
    (hdens : δ₀ ≤ 1 - deriv E₀ ρ₀)
    (hν_step2 : (20 * B + 12 * B / Km) / ν ^ 2 ≤ δ₀ / 4)
    (hEt1_diff : |charETilde ν P₀ E₀ ρ₀ 1 - deriv E₀ ρ₀| ≤ δ₀ / 4)
    (hKm_curv : ∀ θ ≥ 0, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ))
    (hY_decay : ∀ t ≥ 1, |ν * charPTilde ν P₀ E₀ ρ₀ t + charETilde ν P₀ E₀ ρ₀ t| ≤
      5 * B * Real.exp (-(ν / 4 * (t - 1))) +
        12 * B / ν ^ 2 * Real.exp (-(Km / ν * (t - 1)))) :
    ∀ t ≥ 1, δ₀ / 2 ≤ charJacobian ν P₀ E₀ ρ₀ t := fun t ht ↦ by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  let Pt := charPTilde ν P₀ E₀ ρ₀
  let Et := charETilde ν P₀ E₀ ρ₀
  let Y : ℝ → ℝ := fun s ↦ ν * Pt s + Et s
  let K_fn : ℝ → ℝ := fun s ↦ relCurvature (charP ν P₀ E₀ ρ₀ s)
  have hPt_cont : Continuous Pt := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s).1.continuousAt
  have hEt_cont : Continuous Et := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s).2.continuousAt
  have hK_cont : Continuous K_fn := contDiff_relCurvature.continuous.comp
    (continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_charP ν P₀ E₀ ρ₀ s).continuousAt)
  let I_exp : ℝ → ℝ := fun s ↦ Real.exp ((1 / ν) * ∫ r in (1 : ℝ)..s, K_fn r)
  let E_exp : ℝ → ℝ := fun s ↦ Real.exp (-(1 / ν) * ∫ r in (1 : ℝ)..s, K_fn r)
  let W : ℝ → ℝ := fun s ↦ Et s - Et 1 * E_exp s
  let μ := Km / ν
  have hμ_pos : 0 < μ := div_pos hKm_pos hν_pos
  have hI_der : ∀ s, HasDerivAt I_exp ((K_fn s / ν) * I_exp s) s := fun s ↦ by
    have hint : HasDerivAt (fun x ↦ (1 / ν) * ∫ r in (1 : ℝ)..x, K_fn r) (K_fn s / ν) s := by
      have hftc := intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 1 s)
        (hK_cont.stronglyMeasurableAtFilter volume (𝓝 s)) (hK_cont.continuousAt (x := s))
      exact (hftc.const_mul (1 / ν)).congr_deriv (by ring)
    exact hint.exp.congr_deriv (mul_comm _ _)
  have hE_der : ∀ s, HasDerivAt E_exp (-(K_fn s / ν) * E_exp s) s := fun s ↦ by
    have hint : HasDerivAt (fun x ↦ -(1 / ν) * ∫ r in (1 : ℝ)..x, K_fn r) (-(K_fn s / ν)) s := by
      have hftc := intervalIntegral.integral_hasDerivAt_right (hK_cont.intervalIntegrable 1 s)
        (hK_cont.stronglyMeasurableAtFilter volume (𝓝 s)) (hK_cont.continuousAt (x := s))
      exact (hftc.const_mul (-(1 / ν))).congr_deriv (by ring)
    exact hint.exp.congr_deriv (mul_comm _ _)
  have hIW_der : ∀ s, HasDerivAt (fun x ↦ I_exp x * W x) (I_exp s * (K_fn s / ν) * Y s) s :=
    fun s ↦ by
      obtain ⟨-, h2⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s
      have hEt_d : HasDerivAt Et (K_fn s / ν * (Y s - Et s)) s :=
        h2.congr_deriv (by dsimp [K_fn, Y]; field_simp [hν_pos.ne']; ring)
      have hW_d : HasDerivAt W
          (K_fn s / ν * (Y s - Et s) + (K_fn s / ν) * (Et 1 * E_exp s)) s :=
        (hEt_d.sub ((hE_der s).const_mul (Et 1))).congr_deriv (by ring)
      exact ((hI_der s).mul hW_d).congr_deriv (by dsimp [W]; ring)
  have hI_c : Continuous I_exp := Real.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hK_cont.intervalIntegrable a b) 1))
  have hY_c : Continuous Y := (continuous_const.mul hPt_cont).add hEt_cont
  have hIW_cont : Continuous (fun s ↦ I_exp s * (K_fn s / ν) * Y s) :=
    (hI_c.mul (hK_cont.div_const ν)).mul hY_c
  have hftc_W := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hIW_der s)
    (hIW_cont.intervalIntegrable 1 t)
  have hIW1 : I_exp 1 * W 1 = 0 := by simp [W, E_exp]
  rw [hIW1, sub_zero] at hftc_W
  have h_integrand_le : ∀ s ∈ Icc 1 t,
      |I_exp s / I_exp t * (K_fn s / ν) * Y s| ≤
        (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1)))) +
        (12 * B / ν ^ 3) * Real.exp (-(μ * (t - 1))) := fun s hs ↦ by
    have hI_ratio : I_exp s / I_exp t = Real.exp (-((1 / ν) * ∫ r in s..t, K_fn r)) := by
      dsimp [I_exp]; rw [← Real.exp_sub]; congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hK_cont.intervalIntegrable 1 s) (hK_cont.intervalIntegrable s t)
      rw [← hadd]; ring
    have hI_le_Km : I_exp s / I_exp t ≤ Real.exp (-(μ * (t - s))) := by
      rw [hI_ratio, Real.exp_le_exp, neg_le_neg_iff]
      have hint_ge : Km * (t - s) ≤ ∫ r in s..t, K_fn r := by
        have := intervalIntegral.integral_mono_on (μ := volume) hs.2
          (continuousOn_const.intervalIntegrable_of_Icc hs.2)
          (hK_cont.continuousOn.intervalIntegrable_of_Icc hs.2)
          fun r hr ↦ hKm_curv r (by linarith only [hs.1, hr.1])
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using this
      have hdiv := mul_le_mul_of_nonneg_left hint_ge (by positivity : 0 ≤ 1 / ν)
      have heq : 1 / ν * (Km * (t - s)) = μ * (t - s) := by dsimp [μ]; ring
      linarith only [hdiv, heq]
    have hI_le1 : I_exp s / I_exp t ≤ 1 := hI_le_Km.trans
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ_pos.le (sub_nonneg.2 hs.2))))
    have hK_bd : K_fn s / ν ≤ 1 / ν := div_le_div_of_nonneg_right (relCurvature_le_one _) hν_pos.le
    have hY_bd := hY_decay s hs.1
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (Real.exp_pos _)),
      abs_of_pos (div_pos (relCurvature_pos _) hν_pos)]
    have h_step1 : (I_exp s / I_exp t) * (K_fn s / ν) * |Y s| ≤
        (I_exp s / I_exp t) * (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1)))) +
        (I_exp s / I_exp t) * (1 / ν) * (12 * B / ν ^ 2 * Real.exp (-(μ * (s - 1)))) := by
      have hmul : (I_exp s / I_exp t) * (K_fn s / ν) * |Y s| ≤
          (I_exp s / I_exp t) * (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1))) +
            12 * B / ν ^ 2 * Real.exp (-(μ * (s - 1)))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hK_bd (by positivity)) hY_bd (abs_nonneg _)
          (by positivity)
      linarith only [hmul]
    have h_term1 : (I_exp s / I_exp t) * (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1)))) ≤
        (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1)))) := by
      have := mul_le_mul_of_nonneg_right hI_le1
        (by positivity : 0 ≤ (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1)))))
      linarith only [this]
    have hexp_comb : Real.exp (-(μ * (t - s))) * Real.exp (-(μ * (s - 1))) =
        Real.exp (-(μ * (t - 1))) := by rw [← Real.exp_add]; congr 1; ring
    have h_term2 : (I_exp s / I_exp t) * (1 / ν) *
          (12 * B / ν ^ 2 * Real.exp (-(μ * (s - 1)))) ≤
        (12 * B / ν ^ 3) * Real.exp (-(μ * (t - 1))) := by
      have h1 := mul_le_mul_of_nonneg_right hI_le_Km
        (by positivity : 0 ≤ (1 / ν) * (12 * B / ν ^ 2 * Real.exp (-(μ * (s - 1)))))
      have h2 : Real.exp (-(μ * (t - s))) *
            ((1 / ν) * (12 * B / ν ^ 2 * Real.exp (-(μ * (s - 1))))) =
          (12 * B / ν ^ 3) * Real.exp (-(μ * (t - 1))) := by
        calc _ = (12 * B / ν ^ 3) * (Real.exp (-(μ * (t - s))) * Real.exp (-(μ * (s - 1)))) := by
              ring
          _ = _ := by rw [hexp_comb]
      linarith only [h1, h2]
    linarith only [h_step1, h_term1, h_term2]
  have hW_eq : W t = ∫ s in (1 : ℝ)..t, (I_exp s / I_exp t) * (K_fn s / ν) * Y s := by
    have hcon : (I_exp t)⁻¹ * ∫ s in (1 : ℝ)..t, I_exp s * (K_fn s / ν) * Y s =
        ∫ s in (1 : ℝ)..t, (I_exp s / I_exp t) * (K_fn s / ν) * Y s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [← hcon, hftc_W, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
  have hW_abs : |W t| ≤ (20 * B + 12 * B / Km) / ν ^ 2 := by
    rw [hW_eq]
    have h_lhs_c : Continuous fun s ↦ |(I_exp s / I_exp t) * (K_fn s / ν) * Y s| :=
      (((hI_c.div_const (I_exp t)).mul (hK_cont.div_const ν)).mul hY_c).abs
    let f₁ : ℝ → ℝ := fun s ↦ (1 / ν) * (5 * B * Real.exp (-(ν / 4 * (s - 1))))
    have h_r1_c : Continuous f₁ :=
      continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).neg)))
    have hint_bd : |∫ s in (1 : ℝ)..t, (I_exp s / I_exp t) * (K_fn s / ν) * Y s| ≤
        ∫ s in (1 : ℝ)..t, (f₁ s + (12 * B / ν ^ 3) * Real.exp (-(μ * (t - 1)))) :=
      (intervalIntegral.abs_integral_le_integral_abs ht).trans
        (intervalIntegral.integral_mono_on ht (h_lhs_c.intervalIntegrable 1 t)
          ((h_r1_c.add continuous_const).intervalIntegrable 1 t) h_integrand_le)
    rw [intervalIntegral.integral_add (h_r1_c.intervalIntegrable 1 t)
      intervalIntegrable_const] at hint_bd
    have hint1 : ∫ s in (1 : ℝ)..t, f₁ s =
        20 * B / ν ^ 2 * (1 - Real.exp (-(ν / 4 * (t - 1)))) := by
      have hder1 : ∀ s, HasDerivAt
          (fun x ↦ -(20 * B / ν ^ 2) * Real.exp (-(ν / 4 * (x - 1)))) (f₁ s) s := fun s ↦ by
        have hexp : HasDerivAt (fun x ↦ Real.exp (-(ν / 4 * (x - 1))))
            (-(ν / 4) * Real.exp (-(ν / 4 * (s - 1)))) s := by
          have hlin : HasDerivAt (fun x ↦ -(ν / 4 * (x - 1))) (-(ν / 4)) s := by
            have h1 := ((hasDerivAt_id s).sub_const 1).const_mul (-(ν / 4))
            exact (h1.congr_of_eventuallyEq (.of_forall fun x ↦ by dsimp; ring)).congr_deriv
              (by ring)
          exact hlin.exp.congr_deriv (by ring)
        refine (hexp.const_mul (-(20 * B / ν ^ 2))).congr_deriv ?_
        dsimp [f₁]; field_simp [hν_pos.ne']; ring
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder1 s)
        (h_r1_c.intervalIntegrable 1 t)
      rw [h1, sub_self, mul_zero, neg_zero, Real.exp_zero]
      ring
    have hint2 : ∫ _ in (1 : ℝ)..t, (12 * B / ν ^ 3) * Real.exp (-(μ * (t - 1))) =
        (12 * B / (Km * ν ^ 2)) * (μ * (t - 1) * Real.exp (-(μ * (t - 1)))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [μ]; field_simp [hν_pos.ne', hKm_pos.ne']
    rw [hint1, hint2] at hint_bd
    have hterm1 : 20 * B / ν ^ 2 * (1 - Real.exp (-(ν / 4 * (t - 1)))) ≤ 20 * B / ν ^ 2 := by
      have : 0 ≤ 20 * B / ν ^ 2 * Real.exp (-(ν / 4 * (t - 1))) := by positivity
      linarith only [this]
    have hterm2 : (12 * B / (Km * ν ^ 2)) * (μ * (t - 1) * Real.exp (-(μ * (t - 1)))) ≤
        12 * B / (Km * ν ^ 2) :=
      mul_le_of_le_one_right (by positivity)
        (nu_mul_exp_neg_le_one (mul_nonneg hμ_pos.le (sub_nonneg.2 ht)))
    linarith only [hint_bd, hterm1, hterm2,
      show 20 * B / ν ^ 2 + 12 * B / (Km * ν ^ 2) = (20 * B + 12 * B / Km) / ν ^ 2 by
        field_simp [hν_pos.ne', hKm_pos.ne']]
  have hW_le : |W t| ≤ δ₀ / 4 := hW_abs.trans hν_step2
  have hE_exp_pos : 0 < E_exp t := Real.exp_pos _
  have hE_exp_le1 : E_exp t ≤ 1 := by
    dsimp [E_exp]; rw [Real.exp_le_one_iff]
    have hint_nn : 0 ≤ ∫ r in (1 : ℝ)..t, K_fn r :=
      intervalIntegral.integral_nonneg ht fun r _ ↦ (relCurvature_pos _).le
    nlinarith only [hint_nn, show (0 : ℝ) ≤ 1 / ν from by positivity]
  have hEt_main : δ₀ * 3 / 4 ≤ 1 - deriv E₀ ρ₀ + Et 1 * E_exp t := by
    rcases le_or_gt 0 (Et 1) with hE1p | hE1n
    · have h1 := mul_nonneg hE1p hE_exp_pos.le
      linarith only [h1, hdens, hδ₀_pos]
    · have h1 : Et 1 ≤ Et 1 * E_exp t := by
        have := mul_le_mul_of_nonpos_left hE_exp_le1 hE1n.le
        linarith only [this]
      have h2 : deriv E₀ ρ₀ - δ₀ / 4 ≤ Et 1 := by linarith only [(abs_le.1 hEt1_diff).1]
      linarith only [h1, h2, hdens, hδ₀_le1]
  have hEt_split : charETilde ν P₀ E₀ ρ₀ t = Et 1 * E_exp t + W t := by dsimp [Et, W]; ring
  rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 ρ₀ t, hEt_split]
  linarith only [hEt_main, (abs_le.1 hW_le).1]

/-- **Repaired Proposition 2.3:** for any $P_0, E_0 \in C^2(\mathbb{R})$ such
that $P_0, E_0, P_0', E_0'$ are uniformly bounded on $\mathbb{R}$ and the initial electron density
is uniformly positive ($1 - E_0'(\rho) \ge \delta > 0$ for all $\rho \in \mathbb{R}$), there exists
a threshold $\nu_0 > 2$ such that for every $\nu \ge \nu_0$:
1. the characteristic Jacobian satisfies $J(\rho_0, \theta) \ge \frac{1}{2} \min(\delta, 1) > 0$
   uniformly across all $(\rho_0, \theta) \in \mathbb{R} \times [0, \infty)$;
2. the Cauchy problem `\eqref{u1}`, `\eqref{cd1}` admits a global classical $C^2$ solution
   $(P, E)$ on $\mathbb{R} \times [0, \infty)$; and
3. $(P(\cdot, \theta), E(\cdot, \theta), \partial_\rho P(\cdot, \theta), \partial_\rho E(\cdot,
   \theta)) \to (0, 0, 0, 0)$ uniformly on $\mathbb{R}$ as $\theta \to \infty$. -/
theorem exists_nu_global_classicalPlasmaSolution_of_bounded_pos_density
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hbdP : ∃ M_P, ∀ ρ, |P₀ ρ| ≤ M_P) (hbdE : ∃ M_E, ∀ ρ, |E₀ ρ| ≤ M_E)
    (hbdP' : ∃ B_P, ∀ ρ, |deriv P₀ ρ| ≤ B_P) (hbdE' : ∃ B_E, ∀ ρ, |deriv E₀ ρ| ≤ B_E)
    (hpos_dens : ∃ δ > 0, ∀ ρ, δ ≤ 1 - deriv E₀ ρ) :
    let δ₀ := min hpos_dens.choose 1
    ∃ ν₀ > 2, ∀ ν ≥ ν₀,
      (∀ ρ₀, ∀ θ ≥ 0, δ₀ / 2 ≤ charJacobian ν P₀ E₀ ρ₀ θ) ∧
      ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E ∧
        TendstoUniformly
          (fun θ ρ ↦ (P (ρ, θ), E (ρ, θ), partialRho P ρ θ, partialRho E ρ θ))
          (fun _ ↦ (0, 0, 0, 0)) atTop := by
  intro δ₀
  obtain ⟨M_P, hM_P⟩ := hbdP
  obtain ⟨M_E, hM_E⟩ := hbdE
  obtain ⟨B_P, hB_P⟩ := hbdP'
  obtain ⟨B_E, hB_E⟩ := hbdE'
  have hδ : 0 < hpos_dens.choose := hpos_dens.choose_spec.1
  have hdens : ∀ ρ, hpos_dens.choose ≤ 1 - deriv E₀ ρ := hpos_dens.choose_spec.2
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_leδ : δ₀ ≤ hpos_dens.choose := min_le_left _ _
  let MP := max M_P 0
  let ME := max M_E 0
  let BP := max B_P 0
  let BE := max B_E 0
  let E_max := 2 * √(1 + MP ^ 2) + ME ^ 2
  have hE_max_ge : 2 ≤ E_max := by
    have : 1 ≤ √(1 + MP ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg MP])
    dsimp [E_max]; nlinarith only [this, sq_nonneg ME]
  let Km := 8 / E_max ^ 3
  have hKm_pos : 0 < Km := div_pos (by norm_num) (pow_pos (by linarith only [hE_max_ge]) 3)
  have hKm_le1 : Km ≤ 1 := by
    dsimp [Km]; rw [div_le_one (pow_pos (by linarith only [hE_max_ge]) 3)]
    have : (2 : ℝ) ^ 3 ≤ E_max ^ 3 := pow_le_pow_left₀ zero_le_two hE_max_ge 3
    linarith only [this]
  let Γ := E_max / 2
  have hΓ_ge1 : 1 ≤ Γ := by dsimp [Γ]; linarith only [hE_max_ge]
  let B := BP + BE + 1
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ BP := le_max_right _ _
    have : 0 ≤ BE := le_max_right _ _
    dsimp [B]; linarith only [‹0 ≤ BP›, ‹0 ≤ BE›]
  let C_W := 20 * B + 12 * B / Km
  let ν₀ := max 4 (max (12 * B / δ₀) (4 * C_W / δ₀))
  have hν₀_gt2 : 2 < ν₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨ν₀, hν₀_gt2, fun ν hν ↦ ?_⟩
  have hν_ge4 : 4 ≤ ν := (le_max_left _ _).trans hν
  have hν_pos : 0 < ν := by linarith only [hν_ge4]
  have hν_step1 : 3 * B / ν ≤ δ₀ / 4 := by
    have h1 : 12 * B / δ₀ ≤ ν := ((le_max_left _ _).trans (le_max_right _ _)).trans hν
    rw [div_le_iff₀ hδ₀_pos] at h1
    rw [div_le_div_iff₀ hν_pos (by norm_num)]
    linarith only [h1]
  have hν_step2 : C_W / ν ^ 2 ≤ δ₀ / 4 := by
    have h1 : 4 * C_W / δ₀ ≤ ν := ((le_max_right _ _).trans (le_max_right _ _)).trans hν
    rw [div_le_iff₀ hδ₀_pos] at h1
    have hν2 : ν ≤ ν ^ 2 := by nlinarith only [hν_ge4]
    rw [div_le_div_iff₀ (sq_pos_of_pos hν_pos) (by norm_num)]
    nlinarith only [h1, hν2, hδ₀_pos]
  have hE₀_bound : ∀ ρ₀, charEnergy (P₀ ρ₀) (E₀ ρ₀) ≤ E_max := fun ρ₀ ↦ by
    have hp : P₀ ρ₀ ^ 2 ≤ MP ^ 2 := by
      rw [← sq_abs (P₀ ρ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM_P ρ₀).trans (le_max_left _ _)) 2
    have he : E₀ ρ₀ ^ 2 ≤ ME ^ 2 := by
      rw [← sq_abs (E₀ ρ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM_E ρ₀).trans (le_max_left _ _)) 2
    rw [charEnergy_apply]
    have hrt := Real.sqrt_le_sqrt (by linarith only [hp] : 1 + P₀ ρ₀ ^ 2 ≤ 1 + MP ^ 2)
    dsimp [E_max]; linarith only [hrt, he]
  have hKm_curv : ∀ ρ₀, ∀ θ ≥ 0, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ) := fun ρ₀ θ hθ ↦ by
    have h1 := curvatureLower_le_relCurvature_char hν_pos.le P₀ E₀ ρ₀ hθ
    refine h1.trans' ?_
    rw [curvatureLower_apply]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (charEnergy_pos _ _) 3)
      (pow_le_pow_left₀ (charEnergy_pos _ _).le (hE₀_bound ρ₀) 3)
  have hchar_bounds : ∀ ρ₀,
      (∀ θ ≥ 0, δ₀ / 2 ≤ charJacobian ν P₀ E₀ ρ₀ θ) ∧
      (∀ θ ≥ 1,
        charPTilde ν P₀ E₀ ρ₀ θ ^ 2 + charETilde ν P₀ E₀ ρ₀ θ ^ 2 ≤
          52 * B ^ 2 * Real.exp (-(2 * Km / ν * (θ - 1)))) := fun ρ₀ ↦ by
    have hα_bd : |deriv E₀ ρ₀| ≤ B - 1 := by
      have h := (hB_E ρ₀).trans (le_max_left B_E 0)
      have hp : 0 ≤ BP := le_max_right _ _
      dsimp [B]; linarith only [h, hp]
    have hβ_bd : |deriv P₀ ρ₀| ≤ B - 1 := by
      have h := (hB_P ρ₀).trans (le_max_left B_P 0)
      have hp : 0 ≤ BE := le_max_right _ _
      dsimp [B]; linarith only [h, hp]
    obtain ⟨hEt01, hdiff01, hJ01, hPt1⟩ := overdamped_Icc01_bounds hP₀ hE₀ hB_ge1 hν_pos
      hα_bd hβ_bd hν_step1 hδ₀_le1
    obtain ⟨hY_dec, htilde_dec⟩ := overdamped_exp_decay_ge1 hP₀ hE₀ hB_ge1 hν_ge4 hKm_pos
      hKm_le1 (hKm_curv ρ₀) (hEt01 1 (right_mem_Icc.2 zero_le_one)) hPt1
    have hJge1 := overdamped_J_ge1 hP₀ hE₀ (by linarith only [hB_ge1]) hν_pos hKm_pos
      hδ₀_pos hδ₀_le1 (hδ₀_leδ.trans (hdens ρ₀))
      hν_step2 (hdiff01 1 (right_mem_Icc.2 zero_le_one)) (hKm_curv ρ₀) hY_dec
    refine ⟨fun θ hθ ↦ ?_, htilde_dec⟩
    rcases le_or_gt θ 1 with h1 | h1
    · exact hJ01 θ ⟨hθ, h1⟩
    · exact hJge1 θ h1.le
  have hJ_all : ∀ ρ₀, ∀ θ ≥ 0, δ₀ / 2 ≤ charJacobian ν P₀ E₀ ρ₀ θ :=
    fun ρ₀ ↦ (hchar_bounds ρ₀).1
  obtain ⟨P, E, hsol, hchar⟩ := exists_classicalPlasmaSolution_Ici_of_charJacobian_pos hP₀ hE₀
    (fun ρ₀ θ hθ ↦ lt_of_lt_of_le (by positivity) (hJ_all ρ₀ θ hθ))
  let c := min (ν / (4 * Γ)) (1 / (4 * ν * Γ))
  have hc_pos : 0 < c :=
    lt_min (div_pos hν_pos (by positivity)) (div_pos zero_lt_one (by positivity))
  let rate₁ := c / 2
  have hrate₁_pos : 0 < rate₁ := by positivity
  let rate₂ := 2 * Km / ν
  have hrate₂_pos : 0 < rate₂ := by positivity
  let rate := min rate₁ rate₂
  have hrate_pos : 0 < rate := lt_min hrate₁_pos hrate₂_pos
  have hPE_decay : ∀ ρ₀, ∀ θ ≥ 0, charP ν P₀ E₀ ρ₀ θ ^ 2 + charE ν P₀ E₀ ρ₀ θ ^ 2 ≤
      4 * Γ * (MP ^ 2 + ME ^ 2) * Real.exp (-(rate * θ)) := fun ρ₀ θ hθ ↦ by
    have hbd := charPE_exp_decay_of_pos hν_pos hΓ_ge1 P₀ E₀ ρ₀
      ((hE₀_bound ρ₀).trans (by dsimp [Γ]; linarith only)) θ hθ
    have hp : P₀ ρ₀ ^ 2 ≤ MP ^ 2 := by
      rw [← sq_abs (P₀ ρ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM_P ρ₀).trans (le_max_left _ _)) 2
    have he : E₀ ρ₀ ^ 2 ≤ ME ^ 2 := by
      rw [← sq_abs (E₀ ρ₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM_E ρ₀).trans (le_max_left _ _)) 2
    have hexp : Real.exp (-(rate₁ * θ)) ≤ Real.exp (-(rate * θ)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hθ))
    calc charP ν P₀ E₀ ρ₀ θ ^ 2 + charE ν P₀ E₀ ρ₀ θ ^ 2
        ≤ 4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(rate₁ * θ)) := hbd
      _ ≤ 4 * Γ * (MP ^ 2 + ME ^ 2) * Real.exp (-(rate * θ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hp he) (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
  refine ⟨hJ_all, P, E, hsol, Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩
  let C_tot := 4 * Γ * (MP ^ 2 + ME ^ 2) + 4 / δ₀ ^ 2 * (52 * B ^ 2 * Real.exp rate₂)
  have hlim : Tendsto (fun θ ↦ C_tot * Real.exp (-(rate * θ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun θ ↦ Real.exp (-(rate * θ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (by simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hrate_pos))
    simpa using hexp.const_mul C_tot
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with θ hθ hsmall ρ
  obtain ⟨ρ₀, rfl⟩ := charRho_surjective_of_continuous (θ := θ)
    ((contDiff_charRho le_rfl ν (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)).continuous.comp
      (continuous_id.prodMk continuous_const)) ρ
  obtain ⟨hP_val, hE_val, hQ_val, hD_val⟩ := hchar ρ₀ θ (by linarith only [hθ])
  have hPE_bd := hPE_decay ρ₀ θ (by linarith only [hθ])
  have htilde_bd := (hchar_bounds ρ₀).2 θ hθ
  have hexp_2 : Real.exp (-(rate₂ * (θ - 1))) ≤ Real.exp rate₂ * Real.exp (-(rate * θ)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : rate ≤ rate₂ := min_le_right _ _
    nlinarith only [this, show 0 ≤ θ by linarith only [hθ]]
  have hJ_sq : (δ₀ / 2) ^ 2 ≤ charJacobian ν P₀ E₀ ρ₀ θ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hJ_all ρ₀ θ (by linarith only [hθ])) 2
  have hQD_sq : charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2 ≤
      4 / δ₀ ^ 2 * (52 * B ^ 2 * Real.exp rate₂) * Real.exp (-(rate * θ)) := by
    rw [charQ_def, charD_def]; dsimp only
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hJ_sq)]
    have h1 := htilde_bd.trans (mul_le_mul_of_nonneg_left hexp_2 (by positivity))
    calc charPTilde ν P₀ E₀ ρ₀ θ ^ 2 + charETilde ν P₀ E₀ ρ₀ θ ^ 2
        ≤ 52 * B ^ 2 * (Real.exp rate₂ * Real.exp (-(rate * θ))) := h1
      _ = (4 / δ₀ ^ 2 * (52 * B ^ 2 * Real.exp rate₂) * Real.exp (-(rate * θ))) *
            (δ₀ / 2) ^ 2 := by
          field_simp [hδ₀_pos.ne']; ring
      _ ≤ (4 / δ₀ ^ 2 * (52 * B ^ 2 * Real.exp rate₂) * Real.exp (-(rate * θ))) *
            charJacobian ν P₀ E₀ ρ₀ θ ^ 2 := by
          gcongr
  have h_quad_sq : P (charRho ν P₀ E₀ ρ₀ θ, θ) ^ 2 + E (charRho ν P₀ E₀ ρ₀ θ, θ) ^ 2 +
      partialRho P (charRho ν P₀ E₀ ρ₀ θ) θ ^ 2 +
      partialRho E (charRho ν P₀ E₀ ρ₀ θ) θ ^ 2 < ε ^ 2 := by
    rw [hP_val, hE_val, hQ_val, hD_val]
    have hsum : charP ν P₀ E₀ ρ₀ θ ^ 2 + charE ν P₀ E₀ ρ₀ θ ^ 2 +
        charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2 ≤ C_tot * Real.exp (-(rate * θ)) := by
      dsimp [C_tot]; linarith only [hPE_bd, hQD_sq]
    exact hsum.trans_lt hsmall
  have hlt_comp : ∀ x : ℝ, x ^ 2 < ε ^ 2 → dist (0 : ℝ) x < ε := fun x hx ↦ by
    rw [Real.dist_eq, zero_sub, abs_neg]; exact abs_lt.2 (abs_lt_of_sq_lt_sq' hx hε.le)
  have hcmp : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 < ε ^ 2 →
      dist (0 : ℝ) a < ε ∧ dist (0 : ℝ) b < ε ∧ dist (0 : ℝ) c < ε ∧ dist (0 : ℝ) d < ε :=
    fun a b c d habcd ↦
      ⟨hlt_comp a (by nlinarith only [habcd, sq_nonneg b, sq_nonneg c, sq_nonneg d]),
       hlt_comp b (by nlinarith only [habcd, sq_nonneg a, sq_nonneg c, sq_nonneg d]),
       hlt_comp c (by nlinarith only [habcd, sq_nonneg a, sq_nonneg b, sq_nonneg d]),
       hlt_comp d (by nlinarith only [habcd, sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩
  simp only [Prod.dist_eq, max_lt_iff]
  exact hcmp _ _ _ _ h_quad_sq

end Papers.arxiv_2103_11685

end
