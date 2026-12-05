module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import PaperLib.Analysis.MellinTransform.Multivariate
public import Papers.arxiv_2110_00281.PrincipalSolution

import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic

/-!
# Appendix Proposition 3, Remark 5, Divergence Counterexamples, and Lemma 4

Lean 4 formalization of Appendix Proposition 3 (``), Remark 5, their divergence
counterexamples, and Section 1 Lemma 4 (``, ``) of Wayne M. Lawton,
*An Explanation of Mellin's 1921 Paper*, `arXiv:2110.00281v1`.

## Main declarations

* `mellinProp3Integrand`: the integrand
  `(∏ i, (ξ i : ℂ) ^ (u i - 1)) / (1 + ∑ i, (ξ i : ℂ)) ^ ω`.
* `integrableOn_mellinProp3Integrand`, `integrableOn_mellinProp3Integrand_Ici`,
  `integral_mellinProp3Integrand`, `integral_mellinProp3Integrand_Ici`,
  `integral_mellinProp3Integrand_ofReal`: repaired Appendix Proposition 3 over
  both `MeasureTheory.posOrthant p` and `Set.Ici (0 : Fin p → ℝ)` under
  `∑ i, (u i).re < ω.re`.
* `integrableOn_mellinProp3Integrand_remark5`, `integral_mellinProp3Integrand_remark5`:
  repaired Remark 5 (`p = 2`, `ω = 1`, `u₁.re + u₂.re < 1`).
* `not_integrableOn_mellinProp3_counterexample`,
  `not_integrableOn_mellinProp3_counterexample_Ici`,
  `lintegral_mellinProp3_counterexample_eq_top`, `mellinProp3_rhs_counterexample`,
  `not_integrableOn_remark5_counterexample`: counterexamples refuting the
  insufficient hypotheses `ω > max_i Re u_i` in Proposition 3 and `Re u_i ∈ (0, 1)` in Remark 5.
* `mellinAuxU`, `mellinGammaKernel`, `mellinAuxU_add_sum_eq`,
  `hasMvMellin_mellinPrincipalSolution_rpow`, `mvMellin_mellinPrincipalSolution_rpow`,
  `setIntegral_Ici_mellinPrincipalSolution_rpow`: auxiliary parameter `u`,
  Gamma-quotient kernel, and Lemma 4 (``, ``).

## Source correspondence

* Section 1, Lemma 4 (``, ``), lines 326–367
* Section 2, auxiliary parameter identity, lines 386–389
* Appendix, Remark 5, lines 560–568
* Appendix, Proposition 3 (``), lines 573–580

## Formalization Notes

* In Appendix Proposition 3 (``, line 574 of `arXiv:2110.00281v1`), the hypothesis is
  stated as `ω > max {Re u_i}` rather than `ω > ∑ i, Re u_i` (or `Re ω > ∑ i, Re u_i`). For
  `p = 2`, `u = ![1, 1]`, `ω = 3 / 2`, we have `∀ i, Re u_i = 1 < 3 / 2`, yet the integral
  diverges to `+∞` and the right-hand Gamma quotient evaluates to `-4 < 0`.
* In Remark 5 (line 562), the condition `Re u_i ∈ (0, 1)` (`i = 1, 2`) is likewise insufficient
  without `Re u₁ + Re u₂ < 1`: at `u = ![3/4, 3/4]`, the integral over `(0, ∞)^2` diverges.
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Real

section Proposition3

/-- Multivariate simplex-type rational-power integrand
`(∏ i, (ξ i : ℂ) ^ (u i - 1)) / (1 + ∑ i, (ξ i : ℂ)) ^ ω`. -/
noncomputable def mellinProp3Integrand {p : ℕ} (u : Fin p → ℂ) (ω : ℂ)
    (ξ : Fin p → ℝ) : ℂ :=
  (∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) / (1 + ∑ i : Fin p, (ξ i : ℂ)) ^ ω

theorem mellinProp3Integrand_def {p : ℕ} (u : Fin p → ℂ) (ω : ℂ) (ξ : Fin p → ℝ) :
    mellinProp3Integrand u ω ξ =
      (∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) / (1 + ∑ i : Fin p, (ξ i : ℂ)) ^ ω := rfl

@[simp, grind =]
theorem mellinProp3Integrand_apply {p : ℕ} (u : Fin p → ℂ) (ω : ℂ) (ξ : Fin p → ℝ) :
    mellinProp3Integrand u ω ξ =
      (∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) / (1 + ∑ i : Fin p, (ξ i : ℂ)) ^ ω := rfl

private lemma mellinProp3Integrand_eq_simplexBetaIntegrand {p : ℕ} (u : Fin p → ℂ) (ω : ℂ) :
    mellinProp3Integrand u ω =
      Complex.simplexBetaIntegrand (Fin.snoc u (ω - ∑ i : Fin p, u i)) := by
  ext ξ
  simp only [mellinProp3Integrand_apply, Complex.simplexBetaIntegrand_def, Fin.snoc_castSucc,
    Fin.sum_univ_castSucc, Fin.snoc_last, add_sub_cancel]

private lemma re_pos_snoc_sub {p : ℕ} {u : Fin p → ℂ} {ω : ℂ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω.re) :
    ∀ j : Fin (p + 1), 0 < (Fin.snoc (α := fun _ ↦ ℂ) u (ω - ∑ i : Fin p, u i) j).re := by
  refine Fin.lastCases ?_ fun i ↦ ?_
  · simpa [Complex.sub_re, Complex.re_sum] using sub_pos.mpr hω
  · simpa using hu i

/-- Whenever `0 < (u i).re` for all `i` and `∑ i, (u i).re < ω.re`, `mellinProp3Integrand u ω` is
integrable on `posOrthant p`. -/
theorem integrableOn_mellinProp3Integrand {p : ℕ} {u : Fin p → ℂ} {ω : ℂ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω.re) :
    IntegrableOn (mellinProp3Integrand u ω) (posOrthant p) := by
  rw [mellinProp3Integrand_eq_simplexBetaIntegrand, posOrthant_def]
  exact Complex.integrableOn_simplexBetaIntegrand (re_pos_snoc_sub hu hω)

/-- Integrability of `mellinProp3Integrand u ω` on `[0, ∞)^p`. -/
theorem integrableOn_mellinProp3Integrand_Ici {p : ℕ} {u : Fin p → ℂ} {ω : ℂ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω.re) :
    IntegrableOn (mellinProp3Integrand u ω) (Set.Ici 0) :=
  (integrableOn_mellinProp3Integrand hu hω).congr_set_ae (ae_eq_posOrthant_Ici p).symm

/-- For `∀ i, 0 < (u i).re` and `∑ i, (u i).re < ω.re`,
`∫ ξ in posOrthant p, mellinProp3Integrand u ω ξ = (∏ i, Γ(u i)) * Γ(ω - ∑ i, u i) / Γ(ω)`. -/
theorem integral_mellinProp3Integrand {p : ℕ} {u : Fin p → ℂ} {ω : ℂ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω.re) :
    ∫ ξ in posOrthant p, mellinProp3Integrand u ω ξ =
      ((∏ i : Fin p, Complex.Gamma (u i)) * Complex.Gamma (ω - ∑ i : Fin p, u i)) /
        Complex.Gamma ω := by
  rw [mellinProp3Integrand_eq_simplexBetaIntegrand, posOrthant_def]
  change Complex.simplexBetaIntegral (Fin.snoc u (ω - ∑ i : Fin p, u i)) = _
  rw [Complex.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum (re_pos_snoc_sub hu hω),
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp

/-- Evaluation of `∫ ξ in Set.Ici 0, mellinProp3Integrand u ω ξ` when `∀ i, 0 < (u i).re` and
`∑ i, (u i).re < ω.re`. -/
theorem integral_mellinProp3Integrand_Ici {p : ℕ} {u : Fin p → ℂ} {ω : ℂ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω.re) :
    ∫ ξ in Set.Ici (0 : Fin p → ℝ), mellinProp3Integrand u ω ξ =
      ((∏ i : Fin p, Complex.Gamma (u i)) * Complex.Gamma (ω - ∑ i : Fin p, u i)) /
        Complex.Gamma ω := by
  rw [← setIntegral_congr_set (ae_eq_posOrthant_Ici p)]
  exact integral_mellinProp3Integrand hu hω

/-- Real-`ω` specialization of `integrableOn_mellinProp3Integrand_Ici` and
`integral_mellinProp3Integrand_Ici` under `∑ i, (u i).re < ω`. -/
theorem integral_mellinProp3Integrand_ofReal {p : ℕ} {u : Fin p → ℂ} {ω : ℝ}
    (hu : ∀ i, 0 < (u i).re) (hω : (∑ i : Fin p, (u i).re) < ω) :
    IntegrableOn (mellinProp3Integrand u (ω : ℂ)) (Set.Ici 0) ∧
      ∫ ξ in Set.Ici (0 : Fin p → ℝ), mellinProp3Integrand u (ω : ℂ) ξ =
        ((∏ i : Fin p, Complex.Gamma (u i)) * Complex.Gamma ((ω : ℂ) - ∑ i : Fin p, u i)) /
          Complex.Gamma (ω : ℂ) :=
  ⟨integrableOn_mellinProp3Integrand_Ici hu (by simpa using hω),
    integral_mellinProp3Integrand_Ici hu (by simpa using hω)⟩

/-- Integrability of `mellinProp3Integrand ![u₁, u₂] 1` on `posOrthant 2` when `0 < u₁.re`,
`0 < u₂.re`, and `u₁.re + u₂.re < 1`. -/
theorem integrableOn_mellinProp3Integrand_remark5 {u₁ u₂ : ℂ} (hu₁ : 0 < u₁.re) (hu₂ : 0 < u₂.re)
    (hsum : u₁.re + u₂.re < 1) :
    IntegrableOn (mellinProp3Integrand ![u₁, u₂] 1) (posOrthant 2) := by
  refine integrableOn_mellinProp3Integrand (fun i ↦ by fin_cases i <;> simpa using ‹_›) ?_
  simpa [Fin.sum_univ_two] using hsum

/-- Evaluation `∫ ξ in posOrthant 2, mellinProp3Integrand ![u₁, u₂] 1 ξ =
Γ(u₁) Γ(u₂) Γ(1 - u₁ - u₂) / Γ(1)` for `0 < u₁.re`, `0 < u₂.re`, and `u₁.re + u₂.re < 1`. -/
theorem integral_mellinProp3Integrand_remark5 {u₁ u₂ : ℂ} (hu₁ : 0 < u₁.re) (hu₂ : 0 < u₂.re)
    (hsum : u₁.re + u₂.re < 1) :
    ∫ ξ in posOrthant 2, mellinProp3Integrand ![u₁, u₂] 1 ξ =
      (Complex.Gamma u₁ * Complex.Gamma u₂ * Complex.Gamma (1 - u₁ - u₂)) / Complex.Gamma 1 := by
  have hu : ∀ i : Fin 2, 0 < ((![u₁, u₂] : Fin 2 → ℂ) i).re := by
    intro i; fin_cases i <;> simpa using ‹_›
  have hω : (∑ i : Fin 2, ((![u₁, u₂] : Fin 2 → ℂ) i).re) < (1 : ℂ).re := by
    simpa [Fin.sum_univ_two] using hsum
  rw [integral_mellinProp3Integrand hu hω, Fin.prod_univ_two, Fin.sum_univ_two]
  simp [sub_sub]

end Proposition3

section Errata

private lemma lintegral_Ioi_add_const_rpow_eq_top {c p : ℝ} (hc : 0 ≤ c) (hp : -1 ≤ p) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((c + x) ^ p) = ⊤ := by
  by_contra hne
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (c + x) ^ p) (volume.restrict (Ioi 0)) :=
    (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx ↦ by
      left; have : 0 < x := hx; change c + x ≠ 0; linarith).aestronglyMeasurable measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ (c + x) ^ p :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      Real.rpow_nonneg (by have : 0 < x := hx; linarith) _
  have hint : IntegrableOn (fun x : ℝ ↦ (c + x) ^ p) (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne
  have hint_shift : IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioi c) := by
    have hpre : (fun x : ℝ ↦ c + x) '' Ioi 0 = Ioi c := by
      ext y; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨x, _, h⟩ ↦ h ▸ by linarith, fun hy ↦ ⟨y - c, by linarith, by ring⟩⟩
    have him := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
      measurableSet_Ioi (f := fun x : ℝ ↦ c + x) (f' := fun _ ↦ 1)
      (fun x _ ↦ ((hasDerivAt_id x).const_add c).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ add_left_cancel h) (fun y : ℝ ↦ y ^ p)).mpr
    exact hpre ▸ him (by simpa using hint)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hp hint_shift

/-- At `p = 2`, `u = ![1, 1]`, `ω = 3 / 2` (`∀ i, 0 < (u i).re < 3 / 2`),
`mellinProp3Integrand ![1, 1] (3 / 2)` is not integrable on `posOrthant 2`. -/
theorem not_integrableOn_mellinProp3_counterexample :
    ¬ IntegrableOn (mellinProp3Integrand ![1, 1] (3 / 2 : ℂ)) (posOrthant 2) := by
  intro h
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' posOrthant 2 = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x₀, x₁⟩
    simp [e, Fin.forall_fin_two]
  have hint_prod : Integrable
      (fun q : ℝ × ℝ ↦ ((1 + q.1 + q.2 : ℝ) : ℂ) ^ (-(3 / 2 : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    change IntegrableOn _ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr h
    rw [hpre] at hcomp
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ⟨x₀, x₁⟩ _
    simp only [Function.comp_apply, e, MeasurableEquiv.finTwoArrow_symm_apply,
      mellinProp3Integrand_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, Complex.cpow_zero, mul_one, one_div, Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one]
    rw [← Complex.cpow_neg,
      show (1 + ((x₀ : ℂ) + (x₁ : ℂ))) = ((1 + x₀ + x₁ : ℝ) : ℂ) by push_cast; ring,
      show (-(3 / 2 : ℂ)) = (-((3 : ℂ) / 2)) by ring]
  have hslice_int : IntegrableOn
      (fun x₀ : ℝ ↦ ∫ x₁ : ℝ in Ioi (0 : ℝ),
        ‖((1 + x₀ + x₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖) (Ioi (0 : ℝ)) :=
    ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).2
  have hslice_ae : ∀ᵐ x₀ : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      Integrable (fun x₁ : ℝ ↦
        ‖((1 + x₀ + x₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖) (volume.restrict (Ioi (0 : ℝ))) :=
    ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one)
      (((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).1.mono
        fun _ hx ↦ hx.norm)
  have h1d : IntegrableOn (fun x₀ : ℝ ↦ (1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    refine (hslice_int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice_ae] with x₀ (hx₀ : 1 < x₀) hx₀_int
    have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)))]
    let f : ℝ → ℝ := fun x₁ ↦ (1 + x₀ + x₁) ^ (-(3 / 2 : ℝ))
    have hnorm_eq : ∀ x₁ ∈ Ioi (0 : ℝ),
        ‖((1 + x₀ + x₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖ = f x₁ := fun x₁ (hx₁ : 0 < x₁) ↦ by
      have hpos : 0 < 1 + x₀ + x₁ := by linarith
      rw [show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
    have hsub : Icc x₀ (2 * x₀) ⊆ Ioi (0 : ℝ) := fun x₁ hx₁ ↦ lt_of_lt_of_le hx₀_pos hx₁.1
    have hx₀_int_on : IntegrableOn (fun x₁ : ℝ ↦
        ‖((1 + x₀ + x₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖) (Ioi (0 : ℝ)) := hx₀_int
    have hint_f : IntegrableOn f (Icc x₀ (2 * x₀)) :=
      (hx₀_int_on.mono_set hsub).congr_fun
        (fun x₁ hx₁ ↦ hnorm_eq x₁ (hsub hx₁)) measurableSet_Icc
    have hlb : ∀ x₁ ∈ Icc x₀ (2 * x₀), (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)) ≤ f x₁ := by
      intro x₁ hx₁
      have hle4 : 1 + x₀ + x₁ ≤ 4 * x₀ := by linarith [hx₁.2]
      have hpos : 0 < 1 + x₀ + x₁ := by linarith [hx₁.1]
      calc (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ))
          = (4 : ℝ) ^ (-(3 / 2 : ℝ)) * x₀ ^ (-(3 / 2 : ℝ)) := by
            congr 1
            rw [Real.rpow_neg (by norm_num),
              show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num
        _ = (4 * x₀) ^ (-(3 / 2 : ℝ)) := (Real.mul_rpow (by norm_num) hx₀_pos.le).symm
        _ ≤ f x₁ := Real.rpow_le_rpow_of_nonpos hpos hle4 (by norm_num)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)))
        (Icc x₀ (2 * x₀)) := integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int hint_f measurableSet_Icc hlb
    have hvol : (volume.real (Icc x₀ (2 * x₀))) = x₀ := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
    have hconst_val : ∫ _ in Icc x₀ (2 * x₀), (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)) =
        (1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)) := by
      rw [setIntegral_const, hvol, smul_eq_mul]
      have hexp : x₀ * x₀ ^ (-(3 / 2 : ℝ)) = x₀ ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one x₀]
        rw [← Real.rpow_add hx₀_pos]; norm_num
      linarith
    have hsub_int : ∫ x₁ in Icc x₀ (2 * x₀), f x₁ ≤
        ∫ x₁ in Ioi (0 : ℝ), ‖((1 + x₀ + x₁ : ℝ) : ℂ) ^ (-(3 / 2 : ℂ))‖ := by
      have hset_le := setIntegral_mono_set hx₀_int_on
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hsub h)
      refine le_trans (le_of_eq ?_) hset_le
      exact setIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ ↦ (hnorm_eq x₁ (hsub hx₁)).symm
    linarith [hconst_val, hmono, hsub_int]
  have h1d_mul : IntegrableOn (fun x₀ : ℝ ↦ (8 : ℝ) * ((1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ))))
      (Ioi 1) := h1d.const_mul 8
  have hrpow : IntegrableOn (fun x₀ : ℝ ↦ x₀ ^ (-(1 / 2 : ℝ))) (Ioi 1) :=
    h1d_mul.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow
  norm_num at hrpow

/-- Non-integrability of `mellinProp3Integrand ![1, 1] (3 / 2)` on `Set.Ici (0 : Fin 2 → ℝ)`. -/
theorem not_integrableOn_mellinProp3_counterexample_Ici :
    ¬ IntegrableOn (mellinProp3Integrand ![1, 1] (3 / 2 : ℂ)) (Set.Ici 0) := fun h ↦
  not_integrableOn_mellinProp3_counterexample
    (h.congr_set_ae (ae_eq_posOrthant_Ici 2))

/-- The nonnegative Lebesgue integral of `(1 + ξ 0 + ξ 1) ^ (-3 / 2)` over `posOrthant 2` equals
`⊤`. -/
theorem lintegral_mellinProp3_counterexample_eq_top :
    ∫⁻ ξ in posOrthant 2, ENNReal.ofReal ((1 + ξ 0 + ξ 1) ^ (-(3 / 2 : ℝ))) = ⊤ := by
  by_contra hne
  have hmeas : AEStronglyMeasurable
      (fun ξ : Fin 2 → ℝ ↦ (1 + ξ 0 + ξ 1) ^ (-(3 / 2 : ℝ)))
      (volume.restrict (posOrthant 2)) := by
    refine (ContinuousOn.rpow_const ?_ ?_).aestronglyMeasurable (measurableSet_posOrthant 2)
    · exact ((continuous_const.add (continuous_apply 0)).add (continuous_apply 1)).continuousOn
    · intro ξ hξ
      left
      have h0 := mem_posOrthant_iff.mp hξ 0
      have h1 := mem_posOrthant_iff.mp hξ 1
      change 1 + ξ 0 + ξ 1 ≠ 0
      linarith
  have hnn : 0 ≤ᵐ[volume.restrict (posOrthant 2)]
      fun ξ : Fin 2 → ℝ ↦ (1 + ξ 0 + ξ 1) ^ (-(3 / 2 : ℝ)) :=
    ae_restrict_of_forall_mem (measurableSet_posOrthant 2) fun ξ hξ ↦
      Real.rpow_nonneg
        (by
          have h0 := mem_posOrthant_iff.mp hξ 0
          have h1 := mem_posOrthant_iff.mp hξ 1
          linarith) _
  have hint_real : IntegrableOn (fun ξ : Fin 2 → ℝ ↦ (1 + ξ 0 + ξ 1) ^ (-(3 / 2 : ℝ)))
      (posOrthant 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne
  have hint_c : IntegrableOn (mellinProp3Integrand ![1, 1] (3 / 2 : ℂ)) (posOrthant 2) := by
    refine ((Complex.ofRealCLM.integrable_comp hint_real)).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant 2)] with ξ hξ
    have h0 := mem_posOrthant_iff.mp hξ 0
    have h1 := mem_posOrthant_iff.mp hξ 1
    have hpos : 0 < 1 + ξ 0 + ξ 1 := by linarith
    simp only [Complex.ofRealCLM_apply, mellinProp3Integrand_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Complex.cpow_zero, mul_one, one_div,
      Fin.sum_univ_two]
    rw [← Complex.cpow_neg,
      show (1 + ((ξ 0 : ℂ) + (ξ 1 : ℂ))) = ((1 + ξ 0 + ξ 1 : ℝ) : ℂ) by push_cast; ring,
      show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hpos.le]
  exact not_integrableOn_mellinProp3_counterexample hint_c

/-- Evaluation `(Γ(1) * Γ(1) * Γ(3 / 2 - 1 - 1)) / Γ(3 / 2) = -4`. -/
theorem mellinProp3_rhs_counterexample :
    (Real.Gamma 1 * Real.Gamma 1 * Real.Gamma (3 / 2 - 1 - 1)) / Real.Gamma (3 / 2) = -4 := by
  have hneg : Real.Gamma (-(1 / 2 : ℝ)) = -2 * √Real.pi := by
    have h1 := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h1
    linarith
  have hpos : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    have h1 := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h1
    exact h1
  rw [Real.Gamma_one, show (3 / 2 - 1 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, hneg, hpos]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  norm_num

/-- At `p = 2`, `u = ![3 / 4, 3 / 4]` (`∀ i, (u i).re ∈ (0, 1)`), and `ω = 1`,
`mellinProp3Integrand ![3 / 4, 3 / 4] 1` is not integrable on `posOrthant 2`. -/
theorem not_integrableOn_remark5_counterexample :
    ¬ IntegrableOn (mellinProp3Integrand ![(3 / 4 : ℂ), (3 / 4 : ℂ)] 1) (posOrthant 2) := by
  intro h
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' posOrthant 2 = Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x₀, x₁⟩; simp [e, Fin.forall_fin_two]
  have hint_prod : Integrable
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (-(1 / 4 : ℂ)) * (q.2 : ℂ) ^ (-(1 / 4 : ℂ)) /
        (1 + (q.1 : ℂ) + (q.2 : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    change IntegrableOn _ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) volume
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr h
    rw [hpre] at hcomp
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ⟨x₀, x₁⟩ _
    simp only [Function.comp_apply, e, MeasurableEquiv.finTwoArrow_symm_apply,
      mellinProp3Integrand_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, Complex.cpow_one, Fin.cons_zero, Fin.cons_one]
    congr 1
    · norm_num
    · ring
  have hslice_int : IntegrableOn
      (fun x₀ : ℝ ↦ ∫ x₁ : ℝ in Ioi (0 : ℝ),
        ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
          (1 + (x₀ : ℂ) + (x₁ : ℂ))‖) (Ioi (0 : ℝ)) :=
    ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).2
  have hslice_ae : ∀ᵐ x₀ : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      Integrable (fun x₁ : ℝ ↦
        ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
          (1 + (x₀ : ℂ) + (x₁ : ℂ))‖) (volume.restrict (Ioi (0 : ℝ))) := by
    have hprod1 := ((integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod).1
    have hnorm : ∀ᵐ x₀ : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
        Integrable (fun x₁ : ℝ ↦
          ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
            (1 + (x₀ : ℂ) + (x₁ : ℂ))‖) (volume.restrict (Ioi (0 : ℝ))) :=
      hprod1.mono fun _ hx ↦ hx.norm
    exact ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi zero_le_one) hnorm
  have h1d : IntegrableOn (fun x₀ : ℝ ↦ ((1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)))) (Ioi 1) := by
    refine (hslice_int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice_ae] with x₀ (hx₀ : 1 < x₀) hx₀_int
    have hx₀_pos : 0 < x₀ := zero_lt_one.trans hx₀
    have hnn : 0 ≤ (1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    let f : ℝ → ℝ := fun x₁ ↦ x₀ ^ (-(1 / 4 : ℝ)) * x₁ ^ (-(1 / 4 : ℝ)) / (1 + x₀ + x₁)
    have hnorm_eq : ∀ x₁ ∈ Ioi (0 : ℝ),
        ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
          (1 + (x₀ : ℂ) + (x₁ : ℂ))‖ = f x₁ := fun x₁ (hx₁ : 0 < x₁) ↦ by
      have hden : 0 < 1 + x₀ + x₁ := by linarith
      rw [norm_div, norm_mul,
        show (-(1 / 4 : ℂ)) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hx₁,
        show (1 + (x₀ : ℂ) + (x₁ : ℂ)) = ((1 + x₀ + x₁ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hden.le, Complex.ofReal_re]
    have hsub : Icc x₀ (2 * x₀) ⊆ Ioi (0 : ℝ) := fun x₁ hx₁ ↦ lt_of_lt_of_le hx₀_pos hx₁.1
    have hx₀_int_on : IntegrableOn (fun x₁ : ℝ ↦
        ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
          (1 + (x₀ : ℂ) + (x₁ : ℂ))‖) (Ioi (0 : ℝ)) := hx₀_int
    have hint_f : IntegrableOn f (Icc x₀ (2 * x₀)) :=
      (hx₀_int_on.mono_set hsub).congr_fun
        (fun x₁ hx₁ ↦ hnorm_eq x₁ (hsub hx₁)) measurableSet_Icc
    have hlb : ∀ x₁ ∈ Icc x₀ (2 * x₀), (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)) ≤ f x₁ := by
      intro x₁ hx₁
      have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀_pos hx₁.1
      have h1 : (2 * x₀) ^ (-(1 / 4 : ℝ)) ≤ x₁ ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hx₁_pos hx₁.2 (by norm_num)
      have h2 : (1 / 2 : ℝ) * x₀ ^ (-(1 / 4 : ℝ)) ≤ (2 * x₀) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hx₀_pos.le]
        have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg zero_le_two, one_div]
          refine inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) ?_
          have := Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          simpa using this
        exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_pos_of_pos hx₀_pos _).le
      have hnum : (1 / 2 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)) ≤
          x₀ ^ (-(1 / 4 : ℝ)) * x₁ ^ (-(1 / 4 : ℝ)) := by
        have hadd : x₀ ^ (-(1 / 4 : ℝ)) * x₀ ^ (-(1 / 4 : ℝ)) = x₀ ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx₀_pos]; norm_num
        calc (1 / 2 : ℝ) * x₀ ^ (-(1 / 2 : ℝ))
            = x₀ ^ (-(1 / 4 : ℝ)) * ((1 / 2 : ℝ) * x₀ ^ (-(1 / 4 : ℝ))) := by
              rw [← mul_assoc, mul_comm (x₀ ^ _), mul_assoc, hadd]
          _ ≤ x₀ ^ (-(1 / 4 : ℝ)) * x₁ ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (h2.trans h1) (Real.rpow_pos_of_pos hx₀_pos _).le
      have hden_le : 1 + x₀ + x₁ ≤ 4 * x₀ := by linarith [hx₁.2]
      have hden_pos : 0 < 1 + x₀ + x₁ := by linarith
      calc (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ))
          = ((1 / 2 : ℝ) * x₀ ^ (-(1 / 2 : ℝ))) / (4 * x₀) := by
            have hsub_exp : x₀ ^ (-(3 / 2 : ℝ)) = x₀ ^ (-(1 / 2 : ℝ)) * x₀⁻¹ := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hx₀_pos]; norm_num
            rw [hsub_exp]; ring
        _ ≤ f x₁ := div_le_div₀ (by positivity) hnum hden_pos hden_le
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)))
        (Icc x₀ (2 * x₀)) := integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int hint_f measurableSet_Icc hlb
    have hvol : (volume.real (Icc x₀ (2 * x₀))) = x₀ := by
      rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
    have hconst_val : ∫ _ in Icc x₀ (2 * x₀), (1 / 8 : ℝ) * x₀ ^ (-(3 / 2 : ℝ)) =
        (1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ)) := by
      rw [setIntegral_const, hvol, smul_eq_mul]
      have hexp : x₀ * x₀ ^ (-(3 / 2 : ℝ)) = x₀ ^ (-(1 / 2 : ℝ)) := by
        nth_rw 1 [← Real.rpow_one x₀]
        rw [← Real.rpow_add hx₀_pos]; norm_num
      linarith
    have hsub_int : ∫ x₁ in Icc x₀ (2 * x₀), f x₁ ≤
        ∫ x₁ in Ioi (0 : ℝ), ‖(x₀ : ℂ) ^ (-(1 / 4 : ℂ)) * (x₁ : ℂ) ^ (-(1 / 4 : ℂ)) /
          (1 + (x₀ : ℂ) + (x₁ : ℂ))‖ := by
      have hset_le := setIntegral_mono_set hx₀_int_on
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hsub h)
      refine le_trans (le_of_eq ?_) hset_le
      exact setIntegral_congr_fun measurableSet_Icc fun x₁ hx₁ ↦ (hnorm_eq x₁ (hsub hx₁)).symm
    linarith [hconst_val, hmono, hsub_int]
  have h1d_mul : IntegrableOn (fun x₀ : ℝ ↦ (8 : ℝ) * ((1 / 8 : ℝ) * x₀ ^ (-(1 / 2 : ℝ))))
      (Ioi 1) := h1d.const_mul 8
  have hrpow : IntegrableOn (fun x₀ : ℝ ↦ x₀ ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    refine h1d_mul.congr_fun (fun x₀ _ ↦ ?_) measurableSet_Ioi
    ring
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow
  norm_num at hrpow

end Errata

section Lemma4

/-- Auxiliary linear parameter `u := α / n - ∑ i, (nSeq i / n) * u i`. -/
noncomputable def mellinAuxU {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ)
    (u : Fin p → ℂ) : ℂ :=
  (α : ℂ) / (n : ℂ) - ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * u i

/-- Gamma-quotient Mellin kernel
`(α / n) * (Γ(u) * ∏ i, Γ(u i)) / Γ(u + ∑ i, u i + 1)`. -/
noncomputable def mellinGammaKernel {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ)
    (u : Fin p → ℂ) : ℂ :=
  ((α : ℂ) / (n : ℂ)) *
    ((Complex.Gamma (mellinAuxU α n nSeq u) * ∏ i : Fin p, Complex.Gamma (u i)) /
      Complex.Gamma (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1))

theorem mellinAuxU_def {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (u : Fin p → ℂ) :
    mellinAuxU α n nSeq u =
      (α : ℂ) / (n : ℂ) - ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * u i := rfl

theorem mellinGammaKernel_def {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (u : Fin p → ℂ) :
    mellinGammaKernel α n nSeq u = ((α : ℂ) / (n : ℂ)) *
      ((Complex.Gamma (mellinAuxU α n nSeq u) * ∏ i : Fin p, Complex.Gamma (u i)) /
        Complex.Gamma (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1)) := rfl

@[simp, grind =]
theorem mellinAuxU_apply {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (u : Fin p → ℂ) :
    mellinAuxU α n nSeq u =
      (α : ℂ) / (n : ℂ) - ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * u i := rfl

@[simp, grind =]
theorem mellinGammaKernel_apply {p : ℕ} (α : ℝ) (n : ℕ) (nSeq : Fin p → ℕ) (u : Fin p → ℂ) :
    mellinGammaKernel α n nSeq u = ((α : ℂ) / (n : ℂ)) *
      ((Complex.Gamma (mellinAuxU α n nSeq u) * ∏ i : Fin p, Complex.Gamma (u i)) /
        Complex.Gamma (mellinAuxU α n nSeq u + (∑ i : Fin p, u i) + 1)) := rfl

/-- Whenever `n ≠ 0` and `∀ i, nSeq i ≤ n`,
`mellinAuxU α n nSeq u + ∑ i, u i = α / n + ∑ i, ((n - nSeq i) / n) * u i`. -/
theorem mellinAuxU_add_sum_eq {p : ℕ} (α : ℝ) {n : ℕ} (hn : n ≠ 0) {nSeq : Fin p → ℕ}
    (hle : ∀ i, nSeq i ≤ n) (u : Fin p → ℂ) :
    mellinAuxU α n nSeq u + ∑ i : Fin p, u i =
      (α : ℂ) / (n : ℂ) + ∑ i : Fin p, (((n - nSeq i : ℕ) : ℂ) / (n : ℂ)) * u i := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mellinAuxU_apply, sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [eq_comm]
  calc ∑ i : Fin p, (((n - nSeq i : ℕ) : ℂ) / (n : ℂ)) * u i
      = ∑ i : Fin p, (u i - ((nSeq i : ℂ) / (n : ℂ)) * u i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (hle i)]
        field_simp [hnC]
    _ = ∑ i : Fin p, u i - ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * u i :=
        Finset.sum_sub_distrib _ _

private lemma prod_cpow_of_ne_zero' {ι : Type*} {z : ℂ} (hz : z ≠ 0) (s : Finset ι)
    (f : ι → ℂ) : ∏ i ∈ s, z ^ (f i) = z ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Complex.cpow_add _ _ hz]

private lemma realMellinPsi_pos_integrand_eq {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (α : ℝ) (u : Fin p → ℂ) {ξ : Fin p → ℝ} (hξ : ξ ∈ posOrthant p) :
    |(fderiv ℝ (realMellinPsi n nSeq) ξ).det| •
        ((∏ i : Fin p, (realMellinPsi n nSeq ξ i : ℂ) ^ (u i - 1)) *
          (((realMellinW ξ ^ (-(1 / (n : ℝ)))) ^ α : ℝ) : ℂ)) =
      (mellinProp3Integrand u (mellinAuxU α n nSeq u + ∑ i : Fin p, u i + 1) ξ +
        ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) *
          mellinProp3Integrand (Function.update u i (u i + 1))
            (mellinAuxU α n nSeq u + ∑ j : Fin p, u j + 1) ξ) := by
  have hξ_Ici : ξ ∈ Set.Ici (0 : Fin p → ℝ) := posOrthant_subset_Ici p hξ
  have hξ_pos : ∀ i, 0 < ξ i := mem_posOrthant_iff.mp hξ
  have hw_pos : 0 < realMellinW ξ := realMellinW_pos_of_mem_Ici hξ_Ici
  have hw_c : (realMellinW ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have h1w : (1 + ∑ k : Fin p, (ξ k : ℂ)) = (realMellinW ξ : ℂ) := by
    rw [realMellinW_apply]; push_cast; rfl
  have hdet_pos : 0 < (fderiv ℝ (realMellinPsi n nSeq) ξ).det :=
    det_fderiv_realMellinPsi_pos n nSeq hξ_Ici
  have hdet_eq : ((|(fderiv ℝ (realMellinPsi n nSeq) ξ).det| : ℝ) : ℂ) =
      (realMellinW ξ : ℂ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
        (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * (ξ k : ℂ)) := by
    rw [abs_of_pos hdet_pos, show (fderiv ℝ (realMellinPsi n nSeq) ξ).det =
      LinearMap.det (fderiv ℝ (realMellinPsi n nSeq) ξ).toLinearMap from rfl,
      det_fderiv_realMellinPsi n nSeq hw_pos,
      Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [realMellinW_apply ξ])]
    congr 1
    · rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum, h1w]
      congr 1; push_cast; ring
    · push_cast; ring
  have hz_pow : (((realMellinW ξ ^ (-(1 / (n : ℝ)))) ^ α : ℝ) : ℂ) =
      (realMellinW ξ : ℂ) ^ (-(α : ℂ) / (n : ℂ)) := by
    rw [← Real.rpow_mul hw_pos.le, Complex.ofReal_cpow hw_pos.le]
    congr 1; push_cast; ring
  have hprod_eq : (∏ i : Fin p, (realMellinPsi n nSeq ξ i : ℂ) ^ (u i - 1)) =
      (∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) *
        (realMellinW ξ : ℂ) ^ (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1)) := by
    have hterm : ∀ i : Fin p, (realMellinPsi n nSeq ξ i : ℂ) ^ (u i - 1) =
        (ξ i : ℂ) ^ (u i - 1) *
          (realMellinW ξ : ℂ) ^ (((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1)) := by
      intro i
      rw [realMellinPsi_apply, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (hξ_pos i).le (Real.rpow_nonneg hw_pos.le _),
        Complex.ofReal_cpow hw_pos.le, Complex.cpow_mul]
      · push_cast; rfl
      · rw [← Complex.ofReal_log hw_pos.le]; simp [Real.pi_pos]
      · rw [← Complex.ofReal_log hw_pos.le]; simp [Real.pi_pos.le]
    simp_rw [hterm, Finset.prod_mul_distrib, prod_cpow_of_ne_zero' hw_c]
  rw [Complex.real_smul, hdet_eq, hprod_eq, hz_pow]
  have hexp_sum : ((((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) +
      (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1)) + (-(α : ℂ) / (n : ℂ))) =
      -(mellinAuxU α n nSeq u + ∑ i : Fin p, u i + 1) := by
    simp only [mellinAuxU_apply, Nat.cast_sum, Finset.sum_div]
    have hexp_i : ∀ i : Fin p,
        ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1) =
          (nSeq i : ℂ) / (n : ℂ) * u i - u i - (nSeq i : ℂ) / (n : ℂ) + 1 := fun i ↦ by ring
    simp_rw [hexp_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hw_comb : (realMellinW ξ : ℂ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
      ((realMellinW ξ : ℂ) ^ (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1)) *
        (realMellinW ξ : ℂ) ^ (-(α : ℂ) / (n : ℂ))) =
      ((realMellinW ξ : ℂ) ^ (mellinAuxU α n nSeq u + ∑ i : Fin p, u i + 1))⁻¹ := by
    rw [← Complex.cpow_add _ _ hw_c, ← Complex.cpow_add _ _ hw_c, ← add_assoc, hexp_sum,
      Complex.cpow_neg]
  have hLHS_eq :
      ((realMellinW ξ : ℂ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
          (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * (ξ k : ℂ))) *
        (((∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) *
          (realMellinW ξ : ℂ) ^ (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1))) *
          (realMellinW ξ : ℂ) ^ (-(α : ℂ) / (n : ℂ))) =
      ((∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) /
          (realMellinW ξ : ℂ) ^ (mellinAuxU α n nSeq u + ∑ i : Fin p, u i + 1)) *
        (1 + ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (ξ i : ℂ)) := by
    have hpow_reassoc :
        ((realMellinW ξ : ℂ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
            (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * (ξ k : ℂ))) *
          (((∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) *
            (realMellinW ξ : ℂ) ^ (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1))) *
            (realMellinW ξ : ℂ) ^ (-(α : ℂ) / (n : ℂ))) =
        (∏ i : Fin p, (ξ i : ℂ) ^ (u i - 1)) *
          ((realMellinW ξ : ℂ) ^ (((∑ k : Fin p, nSeq k : ℕ) : ℂ) / (n : ℂ) - (p : ℂ) - 1) *
            ((realMellinW ξ : ℂ) ^ (∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ) - 1) * (u i - 1)) *
              (realMellinW ξ : ℂ) ^ (-(α : ℂ) / (n : ℂ)))) *
          (1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * (ξ k : ℂ)) := by ring
    have hsum_eq : 1 + (1 / (n : ℂ)) * ∑ k : Fin p, (nSeq k : ℂ) * (ξ k : ℂ) =
        1 + ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * (ξ i : ℂ) := by
      rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpow_reassoc, hw_comb, div_eq_mul_inv]
    congr 1
  rw [hLHS_eq, mul_one_add, mellinProp3Integrand_apply, h1w]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mellinProp3Integrand_apply, h1w]
  have hprod_upd : ∏ j : Fin p, (ξ j : ℂ) ^ (Function.update u i (u i + 1) j - 1) =
      (ξ i : ℂ) * ∏ j : Fin p, (ξ j : ℂ) ^ (u j - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (ξ j : ℂ) ^ (u j - 1)) (Finset.mem_univ i),
      Function.update_self, add_sub_cancel_right]
    have htail : ∏ j ∈ Finset.univ.erase i, (ξ j : ℂ) ^ (Function.update u i (u i + 1) j - 1) =
        ∏ j ∈ Finset.univ.erase i, (ξ j : ℂ) ^ (u j - 1) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hpow_split : (ξ i : ℂ) ^ (u i) = (ξ i : ℂ) * (ξ i : ℂ) ^ (u i - 1) := by
      conv_lhs => rw [show u i = 1 + (u i - 1) by ring]
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hξ_pos i).ne'), Complex.cpow_one]
    rw [htail, hpow_split, mul_assoc]
  rw [hprod_upd]; ring

/-- For `1 ≤ p`, `0 < nSeq i < n`, `0 < (u i).re`, and `0 < (mellinAuxU α n nSeq u).re`,
the multivariate Mellin transform of `x ↦ (mellinPrincipalSolution n nSeq x ^ α : ℂ)` converges
to `mellinGammaKernel α n nSeq u`. -/
theorem hasMvMellin_mellinPrincipalSolution_rpow {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : 0 < (mellinAuxU α n nSeq u).re) :
    HasMvMellin (fun x ↦ ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)) u
      (mellinGammaKernel α n nSeq u) := by
  have i0 : Fin p := ⟨0, hp⟩
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt i0)
  have hbij := bijOn_realMellinPsi_posOrthant hPos hLt
  have himg : realMellinPsi n nSeq '' posOrthant p = posOrthant p := by
    rw [posOrthant_def]; exact hbij.image_eq
  have hdiff : ∀ ξ ∈ posOrthant p,
      HasFDerivWithinAt (realMellinPsi n nSeq) (fderiv ℝ (realMellinPsi n nSeq) ξ)
        (posOrthant p) ξ := fun ξ hξ ↦
    ((analyticOnNhd_realMellinPsi n nSeq) ξ
      (realMellinW_pos_of_mem_Ici
        (posOrthant_subset_Ici p hξ))).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  let ω : ℂ := mellinAuxU α n nSeq u + ∑ i : Fin p, u i + 1
  have hω0 : (∑ i : Fin p, (u i).re) < ω.re := by
    simp only [ω, Complex.add_re, Complex.one_re, Complex.re_sum]
    linarith
  have hω_upd : ∀ i : Fin p,
      (∑ j : Fin p, (Function.update u i (u i + 1) j).re) < ω.re := fun i ↦ by
    have hsum_upd : ∑ j : Fin p, (Function.update u i (u i + 1) j).re =
        (∑ j : Fin p, (u j).re) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (Function.update u i (u i + 1) j).re)
          (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (u j).re) (Finset.mem_univ i),
        Function.update_self, Complex.add_re, Complex.one_re]
      have htail : ∑ j ∈ Finset.univ.erase i, (Function.update u i (u i + 1) j).re =
          ∑ j ∈ Finset.univ.erase i, (u j).re :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [htail]; ring
    rw [hsum_upd]
    simp only [ω, Complex.add_re, Complex.one_re, Complex.re_sum]
    linarith
  have hu_upd : ∀ i j : Fin p, 0 < (Function.update u i (u i + 1) j).re := fun i j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using add_pos (hu j) one_pos
    · simpa [Function.update_of_ne hji] using hu j
  have hint0 : IntegrableOn (mellinProp3Integrand u ω) (posOrthant p) :=
    integrableOn_mellinProp3Integrand hu hω0
  have hint_upd : ∀ i : Fin p,
      IntegrableOn (mellinProp3Integrand (Function.update u i (u i + 1)) ω) (posOrthant p) :=
    fun i ↦ integrableOn_mellinProp3Integrand (hu_upd i) (hω_upd i)
  have hconv : MvMellinConvergent (fun x ↦ ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)) u := by
    rw [mvMellinConvergent_iff, ← himg,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_posOrthant p)
        hdiff (by rw [posOrthant_def]; exact hbij.injOn)]
    have hsum_int : IntegrableOn (fun ξ : Fin p → ℝ ↦
        mellinProp3Integrand u ω ξ + ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) *
          mellinProp3Integrand (Function.update u i (u i + 1)) ω ξ) (posOrthant p) :=
      hint0.add (integrable_finsetSum Finset.univ fun i _ ↦ (hint_upd i).const_mul _)
    refine hsum_int.congr_fun (fun ξ hξ ↦ ?_) (measurableSet_posOrthant p)
    have hZ : mellinPrincipalSolution n nSeq (realMellinPsi n nSeq ξ) =
        realMellinW ξ ^ (-(1 / (n : ℝ))) := by
      rw [mellinPrincipalSolution_apply,
        leftInvOn_realMellinPsiInv hPos hLt (posOrthant_subset_Ici p hξ)]
    rw [smul_eq_mul, hZ]
    exact (realMellinPsi_pos_integrand_eq n nSeq α u hξ).symm
  rw [hasMvMellin_iff]
  refine ⟨hconv, ?_⟩
  rw [mvMellin_apply, ← himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_posOrthant p)
      hdiff (by rw [posOrthant_def]; exact hbij.injOn)]
  have hcongr : ∫ ξ in posOrthant p,
      |(fderiv ℝ (realMellinPsi n nSeq) ξ).det| •
        ((∏ i : Fin p, (realMellinPsi n nSeq ξ i : ℂ) ^ (u i - 1)) •
          ((mellinPrincipalSolution n nSeq (realMellinPsi n nSeq ξ) ^ α : ℝ) : ℂ)) =
      ∫ ξ in posOrthant p,
        (mellinProp3Integrand u ω ξ + ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) *
          mellinProp3Integrand (Function.update u i (u i + 1)) ω ξ) := by
    refine setIntegral_congr_fun (measurableSet_posOrthant p) fun ξ hξ ↦ ?_
    have hZ : mellinPrincipalSolution n nSeq (realMellinPsi n nSeq ξ) =
        realMellinW ξ ^ (-(1 / (n : ℝ))) := by
      rw [mellinPrincipalSolution_apply,
        leftInvOn_realMellinPsiInv hPos hLt (posOrthant_subset_Ici p hξ)]
    simp only [smul_eq_mul] at *
    rw [hZ]
    simpa only [smul_eq_mul, ω] using realMellinPsi_pos_integrand_eq n nSeq α u hξ
  rw [hcongr, integral_add hint0 (integrable_finsetSum Finset.univ fun i _ ↦
    (hint_upd i).const_mul _),
    integral_finsetSum Finset.univ fun i _ ↦ (hint_upd i).const_mul _]
  have hI0 : ∫ ξ in posOrthant p, mellinProp3Integrand u ω ξ =
      ((∏ i : Fin p, Complex.Gamma (u i)) * Complex.Gamma (mellinAuxU α n nSeq u + 1)) /
        Complex.Gamma ω := by
    rw [integral_mellinProp3Integrand hu hω0]
    congr 2
    dsimp only [ω]
    rw [add_assoc, add_comm (∑ i : Fin p, u i) 1, ← add_assoc, add_sub_cancel_right]
  have hIi : ∀ i : Fin p,
      ∫ ξ in posOrthant p, ((nSeq i : ℂ) / (n : ℂ)) *
          mellinProp3Integrand (Function.update u i (u i + 1)) ω ξ =
        ((nSeq i : ℂ) * u i / ((n : ℂ) * mellinAuxU α n nSeq u)) *
          (((∏ j : Fin p, Complex.Gamma (u j)) * Complex.Gamma (mellinAuxU α n nSeq u + 1)) /
            Complex.Gamma ω) := by
    intro i
    rw [integral_const_mul, integral_mellinProp3Integrand (hu_upd i) (hω_upd i)]
    have hu_ne : u i ≠ 0 := fun h ↦ by
      have hi := hu i; rw [h, Complex.zero_re] at hi; exact lt_irrefl 0 hi
    have hu0_ne : mellinAuxU α n nSeq u ≠ 0 :=
      fun h ↦ by rw [h, Complex.zero_re] at hu0; exact lt_irrefl 0 hu0
    have hsum_upd : ∑ j : Fin p, Function.update u i (u i + 1) j = (∑ j : Fin p, u j) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ i), Function.update_self]
      have htail : ∑ j ∈ Finset.univ.erase i, Function.update u i (u i + 1) j =
          ∑ j ∈ Finset.univ.erase i, u j :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [htail]; ring
    have hprod_upd : ∏ j : Fin p, Complex.Gamma (Function.update u i (u i + 1) j) =
        u i * ∏ j : Fin p, Complex.Gamma (u j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ Complex.Gamma (u j)) (Finset.mem_univ i),
        Function.update_self, Complex.Gamma_add_one (u i) hu_ne]
      have htail : ∏ j ∈ Finset.univ.erase i, Complex.Gamma (Function.update u i (u i + 1) j) =
          ∏ j ∈ Finset.univ.erase i, Complex.Gamma (u j) :=
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [htail]; ring
    have hdiff_upd : ω - ∑ j : Fin p, Function.update u i (u i + 1) j = mellinAuxU α n nSeq u := by
      rw [hsum_upd]; simp only [ω]; ring
    rw [hprod_upd, hdiff_upd, Complex.Gamma_add_one _ hu0_ne]
    field_simp [hu0_ne, Nat.cast_ne_zero.mpr hn]
  rw [hI0]
  simp_rw [hIi, ← Finset.sum_mul, ← one_add_mul]
  have hu0_ne : mellinAuxU α n nSeq u ≠ 0 :=
    fun h ↦ by rw [h, Complex.zero_re] at hu0; exact lt_irrefl 0 hu0
  have hcoeff : (1 + ∑ i : Fin p, (nSeq i : ℂ) * u i / ((n : ℂ) * mellinAuxU α n nSeq u)) =
      ((α : ℂ) / ((n : ℂ) * mellinAuxU α n nSeq u)) := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← Finset.sum_div, one_add_div (mul_ne_zero hnC hu0_ne), mellinAuxU_apply]
    have hmul : (n : ℂ) * ((α : ℂ) / (n : ℂ) - ∑ i : Fin p, ((nSeq i : ℂ) / (n : ℂ)) * u i) +
        ∑ i : Fin p, (nSeq i : ℂ) * u i = (α : ℂ) := by
      rw [mul_sub, mul_div_cancel₀ _ hnC, Finset.mul_sum]
      have hterm : ∑ i : Fin p, (n : ℂ) * (((nSeq i : ℂ) / (n : ℂ)) * u i) =
          ∑ i : Fin p, (nSeq i : ℂ) * u i :=
        Finset.sum_congr rfl fun i _ ↦ by field_simp [hnC]
      rw [hterm, sub_add_cancel]
    rw [hmul]
  rw [hcoeff, Complex.Gamma_add_one _ hu0_ne, mellinGammaKernel_apply]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hnC, hu0_ne]
  ring

/-- Evaluation of `mvMellin` on `x ↦ (mellinPrincipalSolution n nSeq x ^ α : ℂ)`. -/
theorem mvMellin_mellinPrincipalSolution_rpow {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : 0 < (mellinAuxU α n nSeq u).re) :
    mvMellin (fun x ↦ ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)) u =
      mellinGammaKernel α n nSeq u :=
  ((hasMvMellin_iff).mp (hasMvMellin_mellinPrincipalSolution_rpow hp hPos hLt hu hu0)).2

/-- Set-integral evaluation over `[0, ∞)^p` of `(∏ i, x_i^(u_i - 1)) * Z(x)^α`. -/
theorem setIntegral_Ici_mellinPrincipalSolution_rpow {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {u : Fin p → ℂ}
    (hu : ∀ i, 0 < (u i).re) (hu0 : 0 < (mellinAuxU α n nSeq u).re) :
    ∫ x in Set.Ici (0 : Fin p → ℝ),
        (∏ i : Fin p, (x i : ℂ) ^ (u i - 1)) * ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ) =
      mellinGammaKernel α n nSeq u := by
  simpa only [smul_eq_mul] using
    (mvMellin_eq_setIntegral_Ici
      (fun x ↦ ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)) u).symm.trans
      (mvMellin_mellinPrincipalSolution_rpow hp hPos hLt hu hu0)

end Lemma4

end Papers.arxiv_2110_00281
