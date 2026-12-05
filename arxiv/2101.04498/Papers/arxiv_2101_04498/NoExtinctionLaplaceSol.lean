module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04498.NoExtinctionLaplace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Branching Without Extinction: Exact Laplace Solution (Appendix A)

This module completes the Appendix A derivation (`\label{app:a}`, `main.tex:622-657`) of the
exact Laplace-domain population distribution `\eqref{Pm:final}` (`main.tex:311`) for P. L.
Krapivsky and S. Redner, *Immortal Branching Processes* (`arXiv:2101.04498`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2101_04498.integral_exp_neg_div_one_add_eq` and
  `Papers.arxiv_2101_04498.integral_exp_neg_div_one_add_sq_eq`: incomplete Gamma
  identities $\int_0^\infty \frac{e^{-s\eta}}{1+\eta}\,d\eta = e^s \Gamma(0, s)$ and
  $\int_0^\infty \frac{e^{-s\eta}}{(1+\eta)^2}\,d\eta = 1 - s e^s \Gamma(0, s)$.
- `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_zeta_eq_integral` and
  `Papers.arxiv_2101_04498.noExtinctionLaplaceGenFun_eq_integral`: Appendix A solutions
  `\eqref{gen:sol}` (with $\Phi(s) = 0$) and `\eqref{gen:final}`.
- `Papers.arxiv_2101_04498.noExtinctionLaplace_one_eq`,
  `Papers.arxiv_2101_04498.noExtinctionLaplace_eq_mul_integral`, and
  `Papers.arxiv_2101_04498.noExtinctionLaplace_eq_noExtinctionLaplaceProb`: closed-form
  single-cell Laplace transform `\eqref{P1:sol}`, Laplace recurrence `\eqref{Pm:sol}`, and
  exact Laplace distribution `\eqref{Pm:final}`.
-/

public section

namespace Papers.arxiv_2101_04498

private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b)) (hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt g 0 u) :
    g b = g a := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hab hcont hderiv
  have hzero : (g b - g a) / (b - a) = 0 := hslope.symm
  rw [div_eq_zero_iff] at hzero
  exact sub_eq_zero.mp (hzero.resolve_right (sub_ne_zero.mpr hab.ne'))

private lemma hasDerivAt_integral_exp_neg_div_one_add {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ ∫ η in Set.Ioi (0 : ℝ), Real.exp (-u * η) / (1 + η))
      ((∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η)) - 1 / s) s := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u η ↦ Real.exp (-u * η) / (1 + η)
  let F' : ℝ → ℝ → ℝ := fun u η ↦ -(η * Real.exp (-u * η) / (1 + η))
  let bound : ℝ → ℝ := fun η ↦ Real.exp (-(s / 2) * η)
  have hF_meas : ∀ᶠ u in nhds s, MeasureTheory.AEStronglyMeasurable (F u) μ := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hs)] with u (hu : s / 2 < u)
    have hcont : ContinuousOn (F u) (Set.Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
        (continuousOn_const.add continuousOn_id) fun η hη ↦ by
          have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
          dsimp; positivity
    exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hF_int : MeasureTheory.Integrable (F s) μ := by
    have hfun : F s = fun η : ℝ ↦ Real.exp (-s * η) * (1 / (1 + η)) := by ext η; dsimp [F]; ring
    rw [hfun]
    refine @integrableOn_exp_neg_mul_of_bounded (fun η : ℝ ↦ 1 / (1 + η)) s 1 hs ?_ ?_
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun η hη ↦ by
        have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
        dsimp; positivity
    · intro η hη
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s) μ := by
    have hcont : ContinuousOn (F' s) (Set.Ici 0) :=
      ((continuousOn_id.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
        (continuousOn_const.add continuousOn_id) fun η hη ↦ by
          have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
          dsimp; positivity).neg
    exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : MeasureTheory.Integrable bound μ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hs)) 0
  have h_bound : ∀ᵐ η ∂μ, ∀ u ∈ Set.Ioi (s / 2), ‖F' u η‖ ≤ bound η := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η) u
      (hu : s / 2 < u)
    dsimp [F', bound]
    simp only [abs_neg,
      abs_of_pos (by positivity : 0 < η * Real.exp (-u * η) / (1 + η))]
    have hη_le : η / (1 + η) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hexp_le : Real.exp (-u * η) ≤ Real.exp (-(s / 2) * η) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc η * Real.exp (-u * η) / (1 + η)
      _ = (η / (1 + η)) * Real.exp (-u * η) := by ring
      _ ≤ 1 * Real.exp (-(s / 2) * η) :=
          mul_le_mul hη_le hexp_le (Real.exp_nonneg _) zero_le_one
      _ = Real.exp (-(s / 2) * η) := one_mul _
  have h_diff : ∀ᵐ η ∂μ, ∀ u ∈ Set.Ioi (s / 2), HasDerivAt (F · η) (F' u η) u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η) u
      (hu : s / 2 < u)
    have hne : 1 + η ≠ 0 := by linarith
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x * η)) (-η * Real.exp (-u * η)) u := by
      have hd : HasDerivAt (fun x : ℝ ↦ -x * η) (-η) u := by
        simpa using (hasDerivAt_id' u).neg.mul_const η
      exact (hd.exp).congr_deriv (by ring)
    exact (hexp.div_const (1 + η)).congr_deriv (by dsimp [F']; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self hs)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hsplit : (∫ η in Set.Ioi (0 : ℝ), F' s η) =
      (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η)) - 1 / s := by
    have hi1 : MeasureTheory.IntegrableOn (fun η : ℝ ↦ Real.exp (-s * η) / (1 + η))
        (Set.Ioi 0) := hF_int
    have hi2 : MeasureTheory.IntegrableOn (fun η : ℝ ↦ Real.exp (-s * η)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    have hcongr : (∫ η in Set.Ioi (0 : ℝ), F' s η) =
        ∫ η in Set.Ioi (0 : ℝ),
          ((fun x : ℝ ↦ Real.exp (-s * x) / (1 + x)) - fun x : ℝ ↦ Real.exp (-s * x)) η := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
      dsimp [F']
      have hne : 1 + η ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hcongr]
    dsimp only [Pi.sub_apply]
    rw [MeasureTheory.integral_sub hi1 hi2, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  simpa [F, μ, hsplit] using hres

private lemma upperIncompleteGamma_zero_le_exp_neg_div {u : ℝ} (hu : 0 < u) :
    Real.upperIncompleteGamma 0 u ≤ Real.exp (-u) / u := by
  rw [Real.upperIncompleteGamma_eq_integral hu.le]
  have hint0 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ ((0 : ℝ) - 1) * Real.exp (-t)) (Set.Ioi u) :=
    Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 0) hu
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ u⁻¹ * Real.exp (-t)) (Set.Ioi u) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) hu).const_mul u⁻¹)
      (fun t _ ↦ by simp) measurableSet_Ioi
  calc ∫ t in Set.Ioi u, t ^ ((0 : ℝ) - 1) * Real.exp (-t)
    _ ≤ ∫ t in Set.Ioi u, u⁻¹ * Real.exp (-t) := by
        refine MeasureTheory.setIntegral_mono_on hint0 hint1 measurableSet_Ioi fun t ht ↦ ?_
        rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        gcongr
        exact ht.le
    _ = u⁻¹ * ∫ t in Set.Ioi u, Real.exp (-t) := MeasureTheory.integral_const_mul _ _
    _ = u⁻¹ * Real.exp (-u) := by
        have h1 := Real.integral_Ioi_rpow_mul_exp_neg_mul 1 (c := 1) (a := u) zero_lt_one hu.le
        simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one, inv_one,
          Real.upperIncompleteGamma_one_left hu.le] at h1
        rw [h1]
    _ = Real.exp (-u) / u := by ring

/-- Integration by parts for $\int_0^\infty \frac{e^{-s\eta}}{1 + \eta}\,d\eta =
e^s \Gamma(0, s)$ (`main.tex:652`). -/
theorem integral_exp_neg_div_one_add_eq {s : ℝ} (hs : 0 < s) :
    (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η)) =
      Real.exp s * Real.upperIncompleteGamma 0 s := by
  let F : ℝ → ℝ := fun u ↦ ∫ η in Set.Ioi (0 : ℝ), Real.exp (-u * η) / (1 + η)
  let G : ℝ → ℝ := fun u ↦ Real.exp u * Real.upperIncompleteGamma 0 u
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * (F u - G u)
  have hG_deriv : ∀ u : ℝ, 0 < u → HasDerivAt G (G u - 1 / u) u := by
    intro u hu
    have hΓ : HasDerivAt (Real.upperIncompleteGamma 0) (-(Real.exp (-u) / u)) u := by
      have hd := Real.hasDerivAt_upperIncompleteGamma 0 hu
      rw [show (0 : ℝ) - 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one] at hd
      exact hd.congr_deriv (by ring)
    have hmul := (Real.hasDerivAt_exp u).fun_mul hΓ
    refine hmul.congr_deriv ?_
    dsimp [G]
    have hexp : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp u * Real.upperIncompleteGamma 0 u + Real.exp u * -(Real.exp (-u) / u)
      _ = Real.exp u * Real.upperIncompleteGamma 0 u - (Real.exp u * Real.exp (-u)) / u := by
          ring
      _ = Real.exp u * Real.upperIncompleteGamma 0 u - 1 / u := by rw [hexp]
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g 0 u := by
    intro u hu
    have hd_neg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id' u).neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
      (hd_neg.exp).congr_deriv (by ring)
    have hsub := (hasDerivAt_integral_exp_neg_div_one_add hu).sub (hG_deriv u hu)
    refine (hexp.fun_mul hsub).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    fun u (hu : 0 < u) ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
  set C : ℝ := g 1
  have hC_eq : ∀ u : ℝ, 0 < u → F u - G u = C * Real.exp u := by
    intro u hu
    have hgu : g u = C := by
      rcases lt_trichotomy u 1 with hlt | rfl | hgt
      · exact (eq_of_hasDerivAt_zero_Ioo hlt
          (hg_cont.mono fun x hx ↦ hx.1.trans_lt' hu)
          fun x hx ↦ hg_deriv x (hu.trans hx.1)).symm
      · rfl
      · exact eq_of_hasDerivAt_zero_Ioo hgt
          (hg_cont.mono fun x hx ↦ hx.1.trans_lt' zero_lt_one)
          fun x hx ↦ hg_deriv x (zero_lt_one.trans hx.1)
    have hexp_ne : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_inv : (Real.exp (-u))⁻¹ = Real.exp u := by rw [← Real.exp_neg, neg_neg]
    dsimp [g] at hgu
    calc F u - G u = (Real.exp (-u))⁻¹ * (Real.exp (-u) * (F u - G u)) := by
          field_simp [hexp_ne]
      _ = C * Real.exp u := by rw [hgu, hexp_inv]; ring
  have hC_zero : C = 0 := by
    by_contra hC
    have hC_pos : 0 < |C| := abs_pos.mpr hC
    let u : ℝ := max 2 (3 / |C|)
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hF_le : |F u| ≤ 1 / u := by
      dsimp [F]
      have hfun : (fun η : ℝ ↦ Real.exp (-u * η) / (1 + η)) =
          fun η : ℝ ↦ Real.exp (-u * η) * (1 / (1 + η)) := by ext η; ring
      rw [hfun]
      refine norm_integral_exp_neg_mul_le hu_pos ?_ ?_
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun η hη ↦ by
          have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
          dsimp; positivity
      · intro η hη
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hG_le : |G u| ≤ 1 / u := by
      change |Real.exp u * Real.upperIncompleteGamma 0 u| ≤ 1 / u
      rw [abs_mul, abs_of_pos (Real.exp_pos u),
        abs_of_pos (Real.upperIncompleteGamma_pos_of_pos_right hu_pos)]
      have htail := upperIncompleteGamma_zero_le_exp_neg_div hu_pos
      have hexp : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp u * Real.upperIncompleteGamma 0 u
        _ ≤ Real.exp u * (Real.exp (-u) / u) := by gcongr
        _ = (Real.exp u * Real.exp (-u)) / u := by ring
        _ = 1 / u := by rw [hexp]
    have hdiff_le : |C| * Real.exp u ≤ 2 / u := by
      have h1 := hC_eq u hu_pos
      have htri := norm_sub_le (F u) (G u)
      simp only [Real.norm_eq_abs] at htri
      rw [h1, abs_mul, abs_of_pos (Real.exp_pos u)] at htri
      have h2u : 1 / u + 1 / u = 2 / u := by ring
      linarith [htri, h2u]
    have hexp_ge : u ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    have h3 : 3 / |C| ≤ u := le_max_right _ _
    have h4 : 3 ≤ |C| * u := by rw [mul_comm]; exact (div_le_iff₀ hC_pos).mp h3
    have h5 : 2 / u ≤ 1 := by
      have hu2 : 2 ≤ u := le_max_left _ _
      rw [div_le_one hu_pos]
      linarith
    nlinarith
  have hs_eq := hC_eq s hs
  rw [hC_zero, zero_mul] at hs_eq
  exact sub_eq_zero.mp hs_eq

/-- Integration by parts for $\int_0^\infty \frac{e^{-s\eta}}{(1 + \eta)^2}\,d\eta =
1 - s e^s \Gamma(0, s)$ (`main.tex:652`). -/
theorem integral_exp_neg_div_one_add_sq_eq {s : ℝ} (hs : 0 < s) :
    (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η) ^ 2) =
      1 - s * Real.exp s * Real.upperIncompleteGamma 0 s := by
  have hf : ∀ η : ℝ, 0 ≤ η →
      HasDerivWithinAt (fun x : ℝ ↦ 1 / (1 + x)) (-(1 / (1 + η) ^ 2)) (Set.Ici 0) η := by
    intro η hη
    have hne : 1 + η ≠ 0 := by linarith
    have hd := (hasDerivAt_const η (1 : ℝ)).fun_div ((hasDerivAt_id' η).const_add 1) hne
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hibp := integral_exp_neg_mul_deriv_eq (M := 1) (M' := 1) hs hf
    (fun η hη ↦ by
      rw [abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by linarith))
    ((continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun η hη ↦ by
      have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
      dsimp; positivity).neg)
    (fun η hη ↦ by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith) (by positivity))
  simp only [add_zero, div_one] at hibp
  have hneg : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * -(1 / (1 + η) ^ 2)) =
      -(∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η) ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by ring
  have hpos : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (1 / (1 + η))) =
      ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by ring
  rw [hneg, hpos, integral_exp_neg_div_one_add_eq hs] at hibp
  linarith

private lemma hasDerivAt_integral_exp_neg_div_add {s ζ : ℝ} (hs : 0 < s) (hζ : 0 < ζ) :
    HasDerivAt (fun u : ℝ ↦ ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u))
      (-(∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) ^ 2)) ζ := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u η ↦ Real.exp (-s * η) / (η + u)
  let F' : ℝ → ℝ → ℝ := fun u η ↦ -(Real.exp (-s * η) / (η + u) ^ 2)
  let bound : ℝ → ℝ := fun η ↦ Real.exp (-s * η) * (1 / (ζ / 2) ^ 2)
  have hF_meas : ∀ᶠ u in nhds ζ, MeasureTheory.AEStronglyMeasurable (F u) μ := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hζ)] with u (hu : ζ / 2 < u)
    have hcont : ContinuousOn (F u) (Set.Ici 0) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
        (continuousOn_id.add continuousOn_const) fun η hη ↦ by
          have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
          exact (add_pos_of_nonneg_of_pos hη0 (by linarith : 0 < u)).ne'
    exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hF_int : MeasureTheory.Integrable (F ζ) μ := by
    have hfun : F ζ = fun η : ℝ ↦ Real.exp (-s * η) * (1 / (η + ζ)) := by ext η; dsimp [F]; ring
    rw [hfun]
    refine @integrableOn_exp_neg_mul_of_bounded (fun η : ℝ ↦ 1 / (η + ζ)) s (1 / ζ) hs ?_ ?_
    · exact continuousOn_const.div (continuousOn_id.add continuousOn_const) fun η hη ↦ by
        have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
        dsimp; positivity
    · intro η hη
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one hζ (by linarith)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' ζ) μ := by
    have hcont : ContinuousOn (F' ζ) (Set.Ici 0) :=
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).div
        ((continuousOn_id.add continuousOn_const).pow 2) fun η hη ↦ by
          have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
          dsimp; positivity).neg
    exact (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const (1 / (ζ / 2) ^ 2)
  have h_bound : ∀ᵐ η ∂μ, ∀ u ∈ Set.Ioi (ζ / 2), ‖F' u η‖ ≤ bound η := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η) u
      (hu : ζ / 2 < u)
    dsimp [F', bound]
    simp only [abs_neg]
    have hden : (ζ / 2) ^ 2 ≤ (η + u) ^ 2 := by nlinarith
    calc |Real.exp (-s * η) / (η + u) ^ 2|
      _ = Real.exp (-s * η) / (η + u) ^ 2 :=
          abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      _ ≤ Real.exp (-s * η) / (ζ / 2) ^ 2 := by gcongr
      _ = Real.exp (-s * η) * (1 / (ζ / 2) ^ 2) := by ring
  have h_diff : ∀ᵐ η ∂μ, ∀ u ∈ Set.Ioi (ζ / 2), HasDerivAt (F · η) (F' u η) u := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with η (hη : 0 < η) u
      (hu : ζ / 2 < u)
    have hne : η + u ≠ 0 := by linarith
    have hd := (hasDerivAt_const u (Real.exp (-s * η))).fun_div
      ((hasDerivAt_id' u).const_add η) hne
    exact hd.congr_deriv (by dsimp [F']; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self hζ)) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  simpa [F, F', μ, MeasureTheory.integral_neg] using hres

private lemma integral_exp_neg_div_add_sq_eq {s ζ : ℝ} (hs : 0 < s) (hζ : 0 < ζ) :
    (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) ^ 2) =
      1 / ζ - s * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) := by
  have hf : ∀ η : ℝ, 0 ≤ η →
      HasDerivWithinAt (fun x : ℝ ↦ 1 / (x + ζ)) (-(1 / (η + ζ) ^ 2)) (Set.Ici 0) η := by
    intro η hη
    have hne : η + ζ ≠ 0 := by linarith
    have hd := (hasDerivAt_const η (1 : ℝ)).fun_div ((hasDerivAt_id' η).add_const ζ) hne
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hibp := integral_exp_neg_mul_deriv_eq (M := 1 / ζ) (M' := 1 / ζ ^ 2) hs hf
    (fun η hη ↦ by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one hζ (by linarith))
    ((continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2) fun η hη ↦ by
      have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
      dsimp; positivity).neg)
    (fun η hη ↦ by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hζ) (by nlinarith))
  simp only [zero_add] at hibp
  have hneg : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * -(1 / (η + ζ) ^ 2)) =
      -(∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by ring
  have hpos : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (1 / (η + ζ))) =
      ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by ring
  rw [hneg, hpos] at hibp
  linarith

/-- Appendix A solution `\eqref{gen:sol}` (`main.tex:626-635`) with vanishing exponential mode
$\Phi(s) = 0$: for $s > 0$ and $\zeta > 1 / 2$,
$$\mathcal{P}(s, 1 - 1 / \zeta) = \frac{1}{s} - (\widetilde{P}_1(s) + 1)
  \int_0^\infty \frac{e^{-s\eta}}{\eta + \zeta}\,d\eta.$$ -/
theorem noExtinctionLaplaceGenFun_zeta_eq_integral {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s ζ : ℝ} (hs : 0 < s) (hζ : 1 / 2 < ζ) :
    noExtinctionLaplaceGenFun P s (1 - 1 / ζ) =
      1 / s - (noExtinctionLaplace P 1 s + 1) *
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + ζ) := by
  let Q0 : ℝ → ℝ := fun u ↦
    1 / s - (noExtinctionLaplace P 1 s + 1) *
      ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u)
  let diff : ℝ → ℝ := fun u ↦ noExtinctionLaplaceGenFun P s (1 - 1 / u) - Q0 u
  have hQ0_deriv : ∀ u : ℝ, 1 / 2 < u →
      HasDerivAt Q0 (s * Q0 u - 1 + (noExtinctionLaplace P 1 s + 1) / u) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hd := ((hasDerivAt_integral_exp_neg_div_add hs hu_pos).const_mul
      (noExtinctionLaplace P 1 s + 1)).const_sub (1 / s)
    refine hd.congr_deriv ?_
    dsimp [Q0]
    rw [integral_exp_neg_div_add_sq_eq hs hu_pos]
    field_simp [hs.ne', hu_pos.ne']
    ring
  have hdiff_deriv : ∀ u : ℝ, 1 / 2 < u → HasDerivAt diff (s * diff u) u := by
    intro u hu
    have hd1 := hasDerivAt_noExtinctionLaplaceGenFun_zeta hsol hinit hbdd hs hu
    have hd2 := hQ0_deriv u hu
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [diff]
    ring
  let g : ℝ → ℝ := fun u ↦ Real.exp (-s * u) * diff u
  have hg_deriv : ∀ u : ℝ, 1 / 2 < u → HasDerivAt g 0 u := by
    intro u hu
    have hd_lin : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa using (hasDerivAt_id' u).const_mul (-s)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * u)) u :=
      (hd_lin.exp).congr_deriv (by ring)
    dsimp [g]
    exact (hexp.fun_mul (hdiff_deriv u hu)).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Set.Ioi (1 / 2 : ℝ)) :=
    fun u (hu : 1 / 2 < u) ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
  set C : ℝ := g 1
  have hdiff_exp : ∀ u : ℝ, 1 / 2 < u → diff u = C * Real.exp (s * u) := by
    intro u hu
    have h1_mem : (1 / 2 : ℝ) < 1 := by norm_num
    have hgu : g u = C := by
      rcases lt_trichotomy u 1 with hlt | rfl | hgt
      · exact (eq_of_hasDerivAt_zero_Ioo hlt
          (hg_cont.mono fun x hx ↦ hx.1.trans_lt' hu)
          fun x hx ↦ hg_deriv x (hu.trans hx.1)).symm
      · rfl
      · exact eq_of_hasDerivAt_zero_Ioo hgt
          (hg_cont.mono fun x hx ↦ hx.1.trans_lt' h1_mem)
          fun x hx ↦ hg_deriv x (h1_mem.trans hx.1)
    have hexp_ne : Real.exp (-s * u) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_inv : (Real.exp (-s * u))⁻¹ = Real.exp (s * u) := by
      rw [← Real.exp_neg]; congr 1; ring
    dsimp [g] at hgu
    calc diff u = (Real.exp (-s * u))⁻¹ * (Real.exp (-s * u) * diff u) := by
          field_simp [hexp_ne]
      _ = C * Real.exp (s * u) := by rw [hgu, hexp_inv]; ring
  have hC_zero : C = 0 := by
    by_contra hC
    have hC_pos : 0 < |C| := abs_pos.mpr hC
    have hcont : ∀ m : ℕ, 1 ≤ m → ContinuousOn (P m) (Set.Ici 0) := by
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hm2
      · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
      · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 m hm2 t ht).continuousWithinAt
    let B : ℝ := (2 + |noExtinctionLaplace P 1 s + 1|) / s
    have hB_nonneg : 0 ≤ B := by positivity
    let u : ℝ := max 2 (2 * (B + 1) / (|C| * s ^ 2))
    have hu2 : 2 ≤ u := le_max_left _ _
    have hu_half : 1 / 2 < u := by linarith
    have hu_pos : 0 < u := by linarith
    have hQ_bdd : |noExtinctionLaplaceGenFun P s (1 - 1 / u)| ≤ u / s := by
      have hz_pos : 0 < 1 - 1 / u := by
        have : 1 / u < 1 := by rw [div_lt_one hu_pos]; linarith
        linarith
      have hz_lt1 : 1 - 1 / u < 1 := by
        have : 0 < 1 / u := div_pos zero_lt_one hu_pos
        linarith
      have hdom : Summable (fun n : ℕ ↦ (1 / s) * (1 - 1 / u) ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hz_pos.le hz_lt1).mul_left (1 - 1 / u)).mul_left (1 / s)
          |>.congr fun n ↦ by rw [pow_succ']
      have hsum : Summable
          (fun n : ℕ ↦ noExtinctionLaplace P (n + 1) s * (1 - 1 / u) ^ (n + 1)) := by
        refine Summable.of_norm_bounded hdom fun n ↦ ?_
        rw [noExtinctionLaplace_def, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
        exact mul_le_mul_of_nonneg_right
          (norm_integral_exp_neg_mul_le hs (hcont (n + 1) (by omega)) (hbdd (n + 1) (by omega)))
          (pow_nonneg hz_pos.le _)
      have hgeom_eq : (∑' n : ℕ, (1 / s) * (1 - 1 / u) ^ (n + 1)) = (u - 1) / s := by
        have h1 : (∑' n : ℕ, (1 - 1 / u) ^ n) = u := by
          rw [tsum_geometric_of_lt_one hz_pos.le hz_lt1]
          have : 1 - (1 - 1 / u) = 1 / u := by ring
          rw [this, one_div, inv_inv]
        have h2 : (∑' n : ℕ, (1 / s) * (1 - 1 / u) ^ (n + 1)) =
            (1 / s) * ((1 - 1 / u) * ∑' n : ℕ, (1 - 1 / u) ^ n) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun n ↦ by rw [pow_succ']
        rw [h2, h1]
        field_simp [hu_pos.ne', hs.ne']
      calc |noExtinctionLaplaceGenFun P s (1 - 1 / u)|
        _ ≤ ∑' n : ℕ, ‖noExtinctionLaplace P (n + 1) s * (1 - 1 / u) ^ (n + 1)‖ := by
            rw [noExtinctionLaplaceGenFun_def]
            exact norm_tsum_le_tsum_norm hsum.norm
        _ ≤ ∑' n : ℕ, (1 / s) * (1 - 1 / u) ^ (n + 1) := by
            refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) hdom
            rw [noExtinctionLaplace_def, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
            exact mul_le_mul_of_nonneg_right
              (norm_integral_exp_neg_mul_le hs (hcont (n + 1) (by omega)) (hbdd (n + 1) (by omega)))
              (pow_nonneg hz_pos.le _)
        _ = (u - 1) / s := hgeom_eq
        _ ≤ u / s := by gcongr; linarith
    have hQ0_bdd : |Q0 u| ≤ (1 + |noExtinctionLaplace P 1 s + 1|) / s := by
      have hint_le : |∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u)| ≤ 1 / s := by
        have hfun : (fun η : ℝ ↦ Real.exp (-s * η) / (η + u)) =
            fun η : ℝ ↦ Real.exp (-s * η) * (1 / (η + u)) := by ext η; ring
        rw [hfun]
        refine norm_integral_exp_neg_mul_le hs ?_ ?_
        · exact continuousOn_const.div (continuousOn_id.add continuousOn_const) fun η hη ↦ by
            have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
            dsimp; positivity
        · intro η hη
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
      dsimp [Q0]
      have htri := norm_sub_le (1 / s)
        ((noExtinctionLaplace P 1 s + 1) * ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u))
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hs)] at htri
      calc |1 / s - (noExtinctionLaplace P 1 s + 1) *
              ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u)|
        _ ≤ 1 / s + |noExtinctionLaplace P 1 s + 1| *
              |∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (η + u)| := htri
        _ ≤ 1 / s + |noExtinctionLaplace P 1 s + 1| * (1 / s) := by gcongr
        _ = (1 + |noExtinctionLaplace P 1 s + 1|) / s := by ring
    have hdiff_upper : |diff u| ≤ B * u := by
      dsimp [diff]
      have htri := norm_sub_le (noExtinctionLaplaceGenFun P s (1 - 1 / u)) (Q0 u)
      simp only [Real.norm_eq_abs] at htri
      have hA : 0 ≤ |noExtinctionLaplace P 1 s + 1| := abs_nonneg _
      have h1 : u / s + (1 + |noExtinctionLaplace P 1 s + 1|) / s ≤ B * u := by
        dsimp [B]
        rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hs]
        nlinarith
      linarith [htri]
    have hexp_lower : (s * u) ^ 2 / 2 ≤ Real.exp (s * u) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ s * u) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hsu_nonneg : 0 ≤ s * u := by positivity
      linarith
    have hdiff_abs : |diff u| = |C| * Real.exp (s * u) := by
      rw [hdiff_exp u hu_half, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff_lower : |C| * ((s * u) ^ 2 / 2) ≤ |diff u| := by
      rw [hdiff_abs]
      exact mul_le_mul_of_nonneg_left hexp_lower hC_pos.le
    have hu_bound : 2 * (B + 1) / (|C| * s ^ 2) ≤ u := le_max_right _ _
    have hquad : (B + 1) * u ≤ |C| * ((s * u) ^ 2 / 2) := by
      have hmul := (div_le_iff₀ (by positivity : 0 < |C| * s ^ 2)).mp hu_bound
      nlinarith
    nlinarith
  have hd0 := hdiff_exp ζ hζ
  rw [hC_zero, zero_mul] at hd0
  dsimp [diff, Q0] at hd0
  linarith

/-- Laplace generating function representation `\eqref{gen:final}` (`main.tex:640`): for $s > 0$
and $|z| < 1$,
$$\mathcal{P}(s, z) = \frac{1}{s} - (\widetilde{P}_1(s) + 1)
  \int_0^\infty e^{-s\eta}\,\frac{1 - z}{1 + \eta - \eta z}\,d\eta.$$ -/
theorem noExtinctionLaplaceGenFun_eq_integral {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    noExtinctionLaplaceGenFun P s z =
      1 / s - (noExtinctionLaplace P 1 s + 1) *
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 - z) / (1 + η - η * z)) := by
  have hz_bounds := abs_lt.mp hz
  have h1z_pos : 0 < 1 - z := by linarith
  have hζ : 1 / 2 < 1 / (1 - z) := by
    rw [div_lt_div_iff₀ (by norm_num) h1z_pos]
    linarith
  have hz_eq : 1 - 1 / (1 / (1 - z)) = z := by
    field_simp [h1z_pos.ne']
    ring
  have hzeta := noExtinctionLaplaceGenFun_zeta_eq_integral hsol hinit hbdd hs hζ
  rw [hz_eq] at hzeta
  rw [hzeta]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
  have hden : 1 + η - η * z ≠ 0 := by nlinarith
  have hden2 : η + 1 / (1 - z) ≠ 0 := by
    have : 0 < 1 / (1 - z) := one_div_pos.mpr h1z_pos
    linarith
  field_simp [h1z_pos.ne', hden, hden2]
  ring

/-- Closed-form Laplace transform `\eqref{P1:sol}` (`main.tex:652`) of the single-cell survival
probability: for $s > 0$,
$$\widetilde{P}_1(s) = \frac{1}{s e^s \Gamma(0, s)} - 1.$$ -/
theorem noExtinctionLaplace_one_eq {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    noExtinctionLaplace P 1 s = 1 / (s * Real.exp s * Real.upperIncompleteGamma 0 s) - 1 := by
  have hgen0 := noExtinctionLaplaceGenFun_eq_integral hsol hinit hbdd hs (z := 0) (by simp)
  have hP0 : noExtinctionLaplaceGenFun P s 0 = 0 := by
    rw [noExtinctionLaplaceGenFun_def]; simp
  have hint0 : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 - (0 : ℝ)) / (1 + η - η * 0))) =
      Real.exp s * Real.upperIncompleteGamma 0 s := by
    calc (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 - (0 : ℝ)) / (1 + η - η * 0)))
      _ = ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η _ ↦ by ring
      _ = Real.exp s * Real.upperIncompleteGamma 0 s := integral_exp_neg_div_one_add_eq hs
  rw [hP0, hint0] at hgen0
  have hΓ_ne : Real.upperIncompleteGamma 0 s ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hs).ne'
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hprod_ne : s * Real.exp s * Real.upperIncompleteGamma 0 s ≠ 0 := by positivity
  have hmul : (noExtinctionLaplace P 1 s + 1) *
      (s * Real.exp s * Real.upperIncompleteGamma 0 s) = 1 := by
    have hmul_s := congr_arg (fun x : ℝ ↦ s * x) hgen0
    field_simp [hs.ne'] at hmul_s
    linarith
  exact eq_sub_of_add_eq (eq_div_of_mul_eq hprod_ne hmul)

private lemma eq_of_tsum_mul_pow_succ_eq {a b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ha_bdd : ∀ n : ℕ, |a n| ≤ B) (hb_bdd : ∀ n : ℕ, |b n| ≤ B)
    (heq : ∀ z : ℝ, |z| < 1 →
      (∑' n : ℕ, a n * z ^ (n + 1)) = ∑' n : ℕ, b n * z ^ (n + 1)) :
    ∀ n : ℕ, a n = b n := by
  have hzero : ∀ c : ℕ → ℝ, (∀ n : ℕ, |c n| ≤ 2 * B) →
      (∀ z : ℝ, |z| < 1 → (∑' n : ℕ, c n * z ^ n) = 0) → ∀ n : ℕ, c n = 0 := by
    intro c hc_bdd hc_eq n
    induction n generalizing c with
    | zero =>
      have h0 := hc_eq 0 (by simp)
      have hsum0 : (∑' k : ℕ, c k * (0 : ℝ) ^ k) = c 0 := by
        have hdom : Summable (fun k : ℕ ↦ (2 * B) * (1 / 2 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * B)
        have hsum : Summable (fun k : ℕ ↦ c k * (0 : ℝ) ^ k) :=
          Summable.of_norm_bounded hdom fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
            exact mul_le_mul (hc_bdd k)
              (pow_le_pow_left₀ (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
              (pow_nonneg (le_refl 0) k) (by positivity)
        rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
        simp
      linarith
    | succ m ih =>
      have hc0 : c 0 = 0 := by
        have h0 := hc_eq 0 (by simp)
        have hdom : Summable (fun k : ℕ ↦ (2 * B) * (1 / 2 : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * B)
        have hsum : Summable (fun k : ℕ ↦ c k * (0 : ℝ) ^ k) :=
          Summable.of_norm_bounded hdom fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
            exact mul_le_mul (hc_bdd k)
              (pow_le_pow_left₀ (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
              (pow_nonneg (le_refl 0) k) (by positivity)
        rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one] at h0
        simpa using h0
      refine ih (fun k ↦ c (k + 1)) (fun k ↦ hc_bdd (k + 1)) fun z hz ↦ ?_
      have hsumm : ∀ w : ℝ, |w| < 1 → Summable (fun k : ℕ ↦ c (k + 1) * w ^ k) := by
        intro w hw
        have hdom : Summable (fun k : ℕ ↦ (2 * B) * |w| ^ k) :=
          (summable_geometric_of_abs_lt_one (by simpa using hw)).mul_left (2 * B)
        refine Summable.of_norm_bounded hdom fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right (hc_bdd (k + 1)) (pow_nonneg (abs_nonneg w) k)
      have hnonzero : ∀ w : ℝ, w ≠ 0 → |w| < 1 → (∑' k : ℕ, c (k + 1) * w ^ k) = 0 := by
        intro w hw0 hw1
        have hw_all : Summable (fun k : ℕ ↦ c k * w ^ k) :=
          (summable_nat_add_iff 1).mp ((hsumm w hw1).mul_left w |>.congr fun k ↦ by
            rw [pow_succ']; ring)
        have hsplit := hw_all.sum_add_tsum_nat_add 1
        rw [hc_eq w hw1, Finset.sum_range_one, pow_zero, mul_one, hc0, zero_add] at hsplit
        have hfactor : (∑' k : ℕ, c (k + 1) * w ^ (k + 1)) =
            w * ∑' k : ℕ, c (k + 1) * w ^ k := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k ↦ by rw [pow_succ']; ring
        rw [hfactor] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left hw0
      by_cases hz0 : z = 0
      · subst hz0
        have hc1_zero : c 1 = 0 := by
          by_contra hc1
          have hc1_pos : 0 < |c 1| := abs_pos.mpr hc1
          let w : ℝ := min (1 / 4) (|c 1| / (8 * B + 1))
          have hw_pos : 0 < w := lt_min (by norm_num) (by positivity)
          have hw_le_quarter : w ≤ 1 / 4 := min_le_left _ _
          have hw_le_bound : w ≤ |c 1| / (8 * B + 1) := min_le_right _ _
          have hw_abs : |w| < 1 := by rw [abs_of_pos hw_pos]; linarith
          have hsplit1 := (hsumm w hw_abs).sum_add_tsum_nat_add 1
          rw [hnonzero w hw_pos.ne' hw_abs, Finset.sum_range_one, pow_zero, mul_one] at hsplit1
          have htail_le : |∑' k : ℕ, c (k + 1 + 1) * w ^ (k + 1)| ≤ 4 * B * w := by
            have hdom : Summable (fun k : ℕ ↦ (2 * B * w) * (1 / 2 : ℝ) ^ k) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * B * w)
            have htail_s : Summable (fun k : ℕ ↦ c (k + 1 + 1) * w ^ (k + 1)) :=
              (summable_nat_add_iff 1).mpr (hsumm w hw_abs)
            calc |∑' k : ℕ, c (k + 1 + 1) * w ^ (k + 1)|
              _ ≤ ∑' k : ℕ, ‖c (k + 1 + 1) * w ^ (k + 1)‖ :=
                  norm_tsum_le_tsum_norm htail_s.norm
              _ ≤ ∑' k : ℕ, (2 * B * w) * (1 / 2 : ℝ) ^ k := by
                  refine htail_s.norm.tsum_le_tsum (fun k ↦ ?_) hdom
                  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw_pos, pow_succ']
                  have hw_pow : w ^ k ≤ (1 / 2 : ℝ) ^ k :=
                    pow_le_pow_left₀ hw_pos.le (by linarith) k
                  calc |c (k + 1 + 1)| * (w * w ^ k)
                    _ ≤ (2 * B) * (w * (1 / 2 : ℝ) ^ k) := by gcongr; exact hc_bdd _
                    _ = (2 * B * w) * (1 / 2 : ℝ) ^ k := by ring
              _ = (2 * B * w) * (1 - (1 / 2 : ℝ))⁻¹ := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              _ = 4 * B * w := by norm_num; ring
          have hc1_eq : c 1 = -(∑' k : ℕ, c (k + 1 + 1) * w ^ (k + 1)) := by linarith
          have hc1_le : |c 1| ≤ 4 * B * w := by rw [hc1_eq, abs_neg]; exact htail_le
          have hstrict : 4 * B * w < |c 1| := by
            have hmul := (le_div_iff₀ (by positivity : 0 < 8 * B + 1)).mp hw_le_bound
            nlinarith
          linarith
        have h0_sum : (∑' k : ℕ, c (k + 1) * (0 : ℝ) ^ k) = c 1 := by
          rw [← (hsumm 0 (by simp)).sum_add_tsum_nat_add 1, Finset.sum_range_one]
          simp
        rw [h0_sum, hc1_zero]
      · exact hnonzero z hz0 hz
  let d : ℕ → ℝ := fun k ↦ a k - b k
  have hd_bdd : ∀ k : ℕ, |d k| ≤ 2 * B := fun k ↦ by
    dsimp [d]
    have htri := norm_sub_le (a k) (b k)
    simp only [Real.norm_eq_abs] at htri
    linarith [ha_bdd k, hb_bdd k]
  have hd_summ : ∀ w : ℝ, |w| < 1 → Summable (fun k : ℕ ↦ d k * w ^ k) := by
    intro w hw
    have hdom : Summable (fun k : ℕ ↦ (2 * B) * |w| ^ k) :=
      (summable_geometric_of_abs_lt_one (by simpa using hw)).mul_left (2 * B)
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hd_bdd k) (pow_nonneg (abs_nonneg w) k)
  have hd_nonzero : ∀ w : ℝ, w ≠ 0 → |w| < 1 → (∑' k : ℕ, d k * w ^ k) = 0 := by
    intro w hw0 hw1
    have ha_s : Summable (fun k : ℕ ↦ a k * w ^ k) := by
      have hdom : Summable (fun k : ℕ ↦ B * |w| ^ k) :=
        (summable_geometric_of_abs_lt_one (by simpa using hw1)).mul_left B
      refine Summable.of_norm_bounded hdom fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (ha_bdd k) (pow_nonneg (abs_nonneg w) k)
    have hb_s : Summable (fun k : ℕ ↦ b k * w ^ k) := by
      have hdom : Summable (fun k : ℕ ↦ B * |w| ^ k) :=
        (summable_geometric_of_abs_lt_one (by simpa using hw1)).mul_left B
      refine Summable.of_norm_bounded hdom fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (hb_bdd k) (pow_nonneg (abs_nonneg w) k)
    have heq_w := heq w hw1
    have hfa : (∑' k : ℕ, a k * w ^ (k + 1)) = w * ∑' k : ℕ, a k * w ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [pow_succ']; ring
    have hfb : (∑' k : ℕ, b k * w ^ (k + 1)) = w * ∑' k : ℕ, b k * w ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [pow_succ']; ring
    rw [hfa, hfb] at heq_w
    have hcancel := mul_left_cancel₀ hw0 heq_w
    have hfun_sub : (fun k : ℕ ↦ d k * w ^ k) = fun k : ℕ ↦ a k * w ^ k - b k * w ^ k := by
      ext k; dsimp [d]; ring
    rw [hfun_sub, ha_s.tsum_sub hb_s, sub_eq_zero]
    exact hcancel
  have hd0_zero : d 0 = 0 := by
    by_contra hd0
    have hd0_pos : 0 < |d 0| := abs_pos.mpr hd0
    let w : ℝ := min (1 / 4) (|d 0| / (8 * B + 1))
    have hw_pos : 0 < w := lt_min (by norm_num) (by positivity)
    have hw_le_quarter : w ≤ 1 / 4 := min_le_left _ _
    have hw_le_bound : w ≤ |d 0| / (8 * B + 1) := min_le_right _ _
    have hw_abs : |w| < 1 := by rw [abs_of_pos hw_pos]; linarith
    have hsplit0 := (hd_summ w hw_abs).sum_add_tsum_nat_add 1
    rw [hd_nonzero w hw_pos.ne' hw_abs, Finset.sum_range_one, pow_zero, mul_one] at hsplit0
    have htail_le : |∑' k : ℕ, d (k + 1) * w ^ (k + 1)| ≤ 4 * B * w := by
      have hdom : Summable (fun k : ℕ ↦ (2 * B * w) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * B * w)
      have htail_s : Summable (fun k : ℕ ↦ d (k + 1) * w ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr (hd_summ w hw_abs)
      calc |∑' k : ℕ, d (k + 1) * w ^ (k + 1)|
        _ ≤ ∑' k : ℕ, ‖d (k + 1) * w ^ (k + 1)‖ := norm_tsum_le_tsum_norm htail_s.norm
        _ ≤ ∑' k : ℕ, (2 * B * w) * (1 / 2 : ℝ) ^ k := by
            refine htail_s.norm.tsum_le_tsum (fun k ↦ ?_) hdom
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hw_pos, pow_succ']
            have hw_pow : w ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hw_pos.le (by linarith) k
            calc |d (k + 1)| * (w * w ^ k)
              _ ≤ (2 * B) * (w * (1 / 2 : ℝ) ^ k) := by gcongr; exact hd_bdd _
              _ = (2 * B * w) * (1 / 2 : ℝ) ^ k := by ring
        _ = (2 * B * w) * (1 - (1 / 2 : ℝ))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 4 * B * w := by norm_num; ring
    have hd0_eq : d 0 = -(∑' k : ℕ, d (k + 1) * w ^ (k + 1)) := by linarith
    have hd0_le : |d 0| ≤ 4 * B * w := by rw [hd0_eq, abs_neg]; exact htail_le
    have hstrict : 4 * B * w < |d 0| := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 8 * B + 1)).mp hw_le_bound
      nlinarith
    linarith
  intro n
  have hdiff := hzero d hd_bdd
    (fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        rw [← (hd_summ 0 (by simp)).sum_add_tsum_nat_add 1, Finset.sum_range_one]
        simp [hd0_zero]
      · exact hd_nonzero z hz0 hz)
    n
  exact sub_eq_zero.mp hdiff

/-- Laplace-domain population recurrence formula `\eqref{Pm:sol}` (`main.tex:645`): for every
$m \ge 1$ and $s > 0$,
$$\widetilde{P}_m(s) = (\widetilde{P}_1(s) + 1)
  \int_0^\infty e^{-s\eta}\,\frac{\eta^{m - 1}}{(1 + \eta)^{m + 1}}\,d\eta.$$ -/
theorem noExtinctionLaplace_eq_mul_integral {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    noExtinctionLaplace P m s =
      (noExtinctionLaplace P 1 s + 1) *
        ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ (m - 1) / (1 + η) ^ (m + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hcont : ∀ k : ℕ, 1 ≤ k → ContinuousOn (P k) (Set.Ici 0) := by
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hm2
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.1 t ht).continuousWithinAt
    · exact fun t ht ↦ ((isNoExtinctionSol_def P).mp hsol |>.2 k hm2 t ht).continuousWithinAt
  let coeff : ℕ → ℝ := fun k ↦
    (noExtinctionLaplace P 1 s + 1) *
      ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))
  have hcoeff_bdd : ∀ k : ℕ, |coeff k| ≤ |noExtinctionLaplace P 1 s + 1| / s := by
    intro k
    dsimp [coeff]
    rw [abs_mul]
    have hint : |∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))| ≤
        1 / s := by
      refine norm_integral_exp_neg_mul_le hs ?_ ?_
      · exact ((continuousOn_id.pow k).div ((continuousOn_const.add continuousOn_id).pow (k + 2))
          fun η hη ↦ by
            have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
            dsimp; positivity)
      · intro η hη
        have hnum : η ^ k ≤ (1 + η) ^ k := pow_le_pow_left₀ hη (by linarith) k
        have hden : (1 + η) ^ k ≤ (1 + η) ^ (k + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hnonneg : 0 ≤ η ^ k / (1 + η) ^ (k + 2) :=
          div_nonneg (pow_nonneg hη k) (by positivity)
        rw [abs_of_nonneg hnonneg]
        exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
    calc |noExtinctionLaplace P 1 s + 1| *
          |∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))|
      _ ≤ |noExtinctionLaplace P 1 s + 1| * (1 / s) := by gcongr
      _ = |noExtinctionLaplace P 1 s + 1| / s := by ring
  have hseries_eq : ∀ z : ℝ, |z| < 1 →
      (∑' k : ℕ, noExtinctionLaplace P (k + 1) s * z ^ (k + 1)) =
        ∑' k : ℕ, coeff k * z ^ (k + 1) := by
    intro z hz
    have hz_bounds := abs_lt.mp hz
    have hgen := noExtinctionLaplaceGenFun_eq_integral hsol hinit hbdd hs hz
    rw [noExtinctionLaplaceGenFun_def] at hgen
    let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
    let f : ℕ → ℝ → ℝ := fun k η ↦
      Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2)) * z ^ (k + 1)
    have hf_meas : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (f k) μ := by
      intro k
      have hcont_k : ContinuousOn (f k) (Set.Ici 0) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          ((continuousOn_id.pow k).div
            (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).pow (k + 2))
            fun η hη ↦ by
              have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
              dsimp; positivity)).mul
          continuousOn_const
      exact (hcont_k.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hf_int : ∀ k : ℕ, MeasureTheory.Integrable (f k) μ := by
      intro k
      have hfun : f k = fun η : ℝ ↦ Real.exp (-s * η) *
          ((η ^ k / (1 + η) ^ (k + 2)) * z ^ (k + 1)) := by ext η; dsimp [f]; ring
      rw [hfun]
      refine @integrableOn_exp_neg_mul_of_bounded
        (fun η : ℝ ↦ (η ^ k / (1 + η) ^ (k + 2)) * z ^ (k + 1)) s 1 hs ?_ ?_
      · exact (((continuousOn_id.pow k).div
          (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).pow (k + 2))
          fun η hη ↦ by
            have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
            dsimp; positivity).mul
          continuousOn_const)
      · intro η hη
        have hnonneg : 0 ≤ η ^ k / (1 + η) ^ (k + 2) :=
          div_nonneg (pow_nonneg hη k) (by positivity)
        rw [abs_mul, abs_pow, abs_of_nonneg hnonneg]
        have hfrac : η ^ k / (1 + η) ^ (k + 2) ≤ 1 := by
          have hnum : η ^ k ≤ (1 + η) ^ k := pow_le_pow_left₀ hη (by linarith) k
          have hden : (1 + η) ^ k ≤ (1 + η) ^ (k + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
        calc (η ^ k / (1 + η) ^ (k + 2)) * |z| ^ (k + 1)
          _ ≤ 1 * 1 := mul_le_mul hfrac (pow_le_one₀ (abs_nonneg z) hz.le)
              (pow_nonneg (abs_nonneg z) _) zero_le_one
          _ = 1 := one_mul 1
    have hnorm_sum : Summable (fun k : ℕ ↦ ∫ η, ‖f k η‖ ∂μ) := by
      have hdom : Summable (fun k : ℕ ↦ (1 / s) * |z| ^ (k + 1)) :=
        (((summable_geometric_of_norm_lt_one
          (by simpa [Real.norm_eq_abs] using hz : ‖|z|‖ < 1)).mul_left (|z|)).mul_left
          (1 / s)).congr fun k ↦ by rw [pow_succ']
      refine Summable.of_norm_bounded hdom fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun η ↦ norm_nonneg _)]
      have hint_eq : (∫ η, ‖f k η‖ ∂μ) =
          ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) *
            ((η ^ k / (1 + η) ^ (k + 2)) * |z| ^ (k + 1)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
        have hnonneg : 0 ≤ η ^ k / (1 + η) ^ (k + 2) :=
          div_nonneg (pow_nonneg hη.le k) (by positivity)
        rw [Real.norm_eq_abs]
        dsimp [f]
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg hnonneg, mul_assoc]
      rw [hint_eq]
      have hle := norm_integral_exp_neg_mul_le (s := s) (M := |z| ^ (k + 1)) hs
        ((((continuousOn_id.pow k).div
          (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).pow (k + 2))
          fun η hη ↦ by
            have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
            dsimp; positivity).mul
          continuousOn_const))
        (fun η hη ↦ by
          have hnonneg : 0 ≤ η ^ k / (1 + η) ^ (k + 2) :=
            div_nonneg (pow_nonneg hη k) (by positivity)
          dsimp
          rw [abs_of_nonneg (mul_nonneg hnonneg (pow_nonneg (abs_nonneg z) (k + 1)))]
          have hfrac : η ^ k / (1 + η) ^ (k + 2) ≤ 1 := by
            have hnum : η ^ k ≤ (1 + η) ^ k := pow_le_pow_left₀ hη (by linarith) k
            have hden : (1 + η) ^ k ≤ (1 + η) ^ (k + 2) :=
              pow_le_pow_right₀ (by linarith) (by omega)
            exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) _) hfrac)
      exact (le_abs_self _).trans (hle.trans_eq (by ring))
    have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hnorm_sum
    have hpoint : ∀ η : ℝ, 0 < η →
        (∑' k : ℕ, f k η) =
          Real.exp (-s * η) / (1 + η) -
            Real.exp (-s * η) * ((1 - z) / (1 + η - η * z)) := by
      intro η hη
      let q : ℝ := η * z / (1 + η)
      have hq : |q| < 1 := by
        dsimp [q]
        have h1η_pos : 0 < 1 + η := by linarith
        rw [abs_div, abs_mul, abs_of_pos hη, abs_of_pos h1η_pos, div_lt_one h1η_pos]
        calc η * |z| ≤ η * 1 := mul_le_mul_of_nonneg_left hz.le hη.le
          _ < 1 + η := by linarith
      have hgeom : (∑' k : ℕ, q ^ k) = 1 / (1 - q) := by
        rw [one_div]; exact tsum_geometric_of_abs_lt_one hq
      have hterm : (fun k : ℕ ↦ f k η) =
          fun k : ℕ ↦ (Real.exp (-s * η) * z / (1 + η) ^ 2) * q ^ k := by
        ext k
        dsimp [f, q]
        rw [div_pow, mul_pow, pow_succ]
        have h1η : 1 + η ≠ 0 := by linarith
        field_simp [h1η]
        ring
      rw [hterm, tsum_mul_left, hgeom]
      have h1η : 1 + η ≠ 0 := by linarith
      have hden : 1 + η - η * z ≠ 0 := by nlinarith
      have h1q : 1 - q ≠ 0 := by
        dsimp [q]; field_simp [h1η]; simpa using hden
      dsimp [q]
      field_simp [h1η, hden, h1q]
      ring
    have hint_diff : (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 - z) / (1 + η - η * z))) =
        Real.exp s * Real.upperIncompleteGamma 0 s -
          ∑' k : ℕ, (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))) *
            z ^ (k + 1) := by
      have hint1 : MeasureTheory.IntegrableOn (fun η : ℝ ↦ Real.exp (-s * η) / (1 + η))
          (Set.Ioi 0) := by
        have hfun : (fun η : ℝ ↦ Real.exp (-s * η) / (1 + η)) =
            fun η : ℝ ↦ Real.exp (-s * η) * (1 / (1 + η)) := by ext η; ring
        rw [hfun]
        refine integrableOn_exp_neg_mul_of_bounded (M := 1) hs ?_ ?_
        · exact (continuousOn_const (c := (1 : ℝ))).div
            (continuousOn_const.add continuousOn_id) fun η hη ↦ by
              have hη0 : 0 ≤ η := Set.mem_Ici.mp hη
              dsimp; positivity
        · intro η hη
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith) (by linarith)
      have hint2 : MeasureTheory.IntegrableOn
          (fun η : ℝ ↦ Real.exp (-s * η) * ((1 - z) / (1 + η - η * z))) (Set.Ioi 0) := by
        refine integrableOn_exp_neg_mul_of_bounded (M := 2) hs ?_ ?_
        · exact ((continuousOn_const (c := 1 - z)).div
            (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).sub
              (continuousOn_id.mul (continuousOn_const (c := z))))
            fun η hη ↦ by dsimp; nlinarith [Set.mem_Ici.mp hη])
        · intro η hη
          have hnum : 0 < 1 - z := by linarith
          have hden : 1 ≤ 1 + η - η * z := by nlinarith
          have hden_pos : 0 < 1 + η - η * z := by linarith
          rw [abs_of_pos (div_pos hnum hden_pos), div_le_iff₀ hden_pos]
          linarith
      have hcongr_int : (∫ η in Set.Ioi (0 : ℝ), ∑' k : ℕ, f k η) =
          (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) / (1 + η)) -
            ∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * ((1 - z) / (1 + η - η * z)) := by
        rw [← MeasureTheory.integral_sub hint1 hint2]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint
      have hsum_pull : (∑' k : ℕ, ∫ η, f k η ∂μ) =
          ∑' k : ℕ, (∫ η in Set.Ioi (0 : ℝ), Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))) *
            z ^ (k + 1) := by
        refine tsum_congr fun k ↦ ?_
        dsimp [f, μ]
        exact MeasureTheory.integral_mul_const _ _
      rw [← hsum_pull, htsum_int, hcongr_int, integral_exp_neg_div_one_add_eq hs]
      ring
    rw [hgen, hint_diff]
    have h1_eq := noExtinctionLaplace_one_eq hsol hinit hbdd hs
    have hΓ_ne : Real.upperIncompleteGamma 0 s ≠ 0 :=
      (Real.upperIncompleteGamma_pos_of_pos_right hs).ne'
    have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    have hcancel :
        (noExtinctionLaplace P 1 s + 1) *
          (Real.exp s * Real.upperIncompleteGamma 0 s) = 1 / s := by
      rw [h1_eq]; field_simp [hs.ne', hexp_ne, hΓ_ne]; ring
    calc 1 / s - (noExtinctionLaplace P 1 s + 1) *
          (Real.exp s * Real.upperIncompleteGamma 0 s -
            ∑' k : ℕ, (∫ η in Set.Ioi (0 : ℝ),
              Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))) * z ^ (k + 1))
      _ = (noExtinctionLaplace P 1 s + 1) *
            ∑' k : ℕ, (∫ η in Set.Ioi (0 : ℝ),
              Real.exp (-s * η) * (η ^ k / (1 + η) ^ (k + 2))) * z ^ (k + 1) := by
          linear_combination -hcancel
      _ = ∑' k : ℕ, coeff k * z ^ (k + 1) := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k ↦ by dsimp [coeff]; ring
  let B : ℝ := max (1 / s) (|noExtinctionLaplace P 1 s + 1| / s)
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  exact eq_of_tsum_mul_pow_succ_eq (a := fun k ↦ noExtinctionLaplace P (k + 1) s) (b := coeff)
    hB_nonneg
    (fun k ↦ by
      rw [noExtinctionLaplace_def]
      exact (norm_integral_exp_neg_mul_le hs (hcont (k + 1) (by omega))
        (hbdd (k + 1) (by omega))).trans (le_max_left _ _))
    (fun k ↦ (hcoeff_bdd k).trans (le_max_right _ _))
    hseries_eq n

/-- Main Laplace-domain theorem `\eqref{Pm:final}` (`main.tex:311`): for every $m \ge 1$ and
$s > 0$,
$$\widetilde{P}_m(s) = \frac{1}{s e^s \Gamma(0, s)}
  \int_0^\infty e^{-s\eta}\,\frac{\eta^{m - 1}}{(1 + \eta)^{m + 1}}\,d\eta.$$ -/
theorem noExtinctionLaplace_eq_noExtinctionLaplaceProb {P : ℕ → ℝ → ℝ} (hsol : IsNoExtinctionSol P)
    (hinit : ∀ m : ℕ, 1 ≤ m → P m 0 = if m = 1 then 1 else 0)
    (hbdd : ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t → |P m t| ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    noExtinctionLaplace P m s = noExtinctionLaplaceProb m s := by
  have hm0 : m ≠ 0 := by omega
  rw [noExtinctionLaplace_eq_mul_integral hsol hinit hbdd hm hs,
    noExtinctionLaplace_one_eq hsol hinit hbdd hs, noExtinctionLaplaceProb_def, ite_eq_right hm0]
  ring

end Papers.arxiv_2101_04498

end
