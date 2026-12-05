module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiktor Ejsmont, Bojana Milošević, Marko
   Obradović, "A test for normality and independence based on characteristic function",
   arXiv:2107.04845, https://arxiv.org/abs/2107.04845, DOI:
   https://doi.org/10.1007/s00362-022-01365-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2107_04845.Auxiliary

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2107_04845.UnivariateTest

/-!
# Formalization Notes Refutations for `arxiv-2107.04845`

This module constructs explicit compiling counterexamples on canonical carriers refuting the three
formula discrepancies in Ejsmont, Milošević, and Obradović, *"A test for normality and
independence based on characteristic function"*, arXiv:2107.04845, anchored to
`main.tex` (see `README.md#formalization-notes`).

## Main declarations

- `exists_counterexample_sphere_charFun_bound`: refutes the asserted spherical $L^2$ upper bound
  `(1 - exp(-1 / 2)) ^ 2 * |S_{m+n}|` (`main.tex` L259–261) under all standing hypotheses
  (including independence, nondegeneracy, and unit second moments `E[X^2] = E[Y^2] = 1`) via the
  two-point distribution `(81 / 100) * δ_{10 / 9} + (19 / 100) * δ_0` (`m = n = 1`).
- `refute_univariateTestStat_extra_two_pi_prefactor`: refutes the extraneous `2π` factor in the
  proof of Proposition 4.1 (`main.tex` L325) on the standardized two-point sample `(1, -1)`.
- `refute_bivariate_omitted_sample_size`: refutes the omitted sample-size factor `N` in the
  displayed cosine expansion of `M_2` (`main.tex` L465) on a standardized `2 × 2` sample matrix.

## Source correspondence

- Section 3 (`main.tex` L259–261): `exists_counterexample_sphere_charFun_bound`.
- Section 4, proof of Proposition 4.1 (`main.tex` L325):
  `refute_univariateTestStat_extra_two_pi_prefactor`.
- Section 5 (`main.tex` L465): `refute_bivariate_omitted_sample_size`.

## Formalization Notes

All three declarations in this module formalize counterexamples to statements printed in
`main.tex`; the corresponding repaired statements are proved in
`Papers/arxiv_2107_04845/Characterization.lean` (`sphere_charFun_integral_le`) and
`Papers/arxiv_2107_04845/UnivariateTest.lean` (`univariateTestStat_eq_besselJ`,
`bivariateTestStat_eq_cos_integral`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04845

section Errata

private def counterP0 : Measure ℝ :=
  ENNReal.ofReal (81 / 100) • Measure.dirac (10 / 9 : ℝ) +
    ENNReal.ofReal (19 / 100) • Measure.dirac (0 : ℝ)

private lemma isProbabilityMeasure_counterP0 : IsProbabilityMeasure counterP0 := by
  refine ⟨?_⟩
  rw [counterP0, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ,
    measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_counterP0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂counterP0 = (81 / 100 : ℝ) • f (10 / 9) + (19 / 100 : ℝ) • f 0 := by
  have h1 : Integrable f (ENNReal.ofReal (81 / 100) • Measure.dirac (10 / 9)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (19 / 100) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [counterP0, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]

private lemma integral_sq_counterP0 : ∫ x : ℝ, x ^ 2 ∂counterP0 = 1 := by
  rw [integral_counterP0]
  norm_num

private lemma counterP0_ne_dirac (c : ℝ) : counterP0 ≠ Measure.dirac c := by
  intro heq
  by_cases hc : c = 0
  · subst hc
    have h := congrArg (fun μ : Measure ℝ ↦ μ ({10 / 9} : Set ℝ)) heq
    simp [counterP0] at h
    norm_num at h
  · have h := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) heq
    simp [counterP0, hc] at h
    norm_num at h

private lemma charFun_counterP0 (t : ℝ) :
    charFun counterP0 t =
      (81 / 100 : ℂ) * Complex.exp (((10 / 9 * t : ℝ) : ℂ) * Complex.I) + (19 / 100 : ℂ) := by
  rw [charFun_apply_real, integral_counterP0]
  simp only [Complex.real_smul]
  push_cast
  simp [mul_assoc, mul_comm (t : ℂ)]

private lemma charFun_counterP0_re (t : ℝ) :
    (charFun counterP0 t).re = 81 / 100 * Real.cos (10 / 9 * t) + 19 / 100 := by
  rw [charFun_counterP0, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  norm_num

private lemma charFun_counterP0_im (t : ℝ) :
    (charFun counterP0 t).im = 81 / 100 * Real.sin (10 / 9 * t) := by
  rw [charFun_counterP0, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  norm_num

private lemma charFun_counterP0_prod_im (a b : ℝ) :
    (charFun counterP0 a * charFun counterP0 b).im =
      (81 / 100 : ℝ) *
        ((19 / 100 : ℝ) * (Real.sin (10 / 9 * a) + Real.sin (10 / 9 * b)) +
          (81 / 100 : ℝ) * Real.sin (10 / 9 * a + 10 / 9 * b)) := by
  rw [Complex.mul_im, charFun_counterP0_re, charFun_counterP0_im, charFun_counterP0_re,
    charFun_counterP0_im, Real.sin_add]
  ring

private lemma sin_ge_linear_on_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 10 / 9) :
    193 / 243 * t ≤ Real.sin t := by
  have h1 := Real.sin_ge_sub_cube ht0
  have hsq : t ^ 2 ≤ (10 / 9 : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma sin_ge_on_mid_Icc {u : ℝ} (hu0 : 11 / 10 ≤ u) (hu1 : u ≤ 16 / 10) :
    5269 / 6000 ≤ Real.sin u := by
  have h1 := Real.sin_ge_sub_cube (show 0 ≤ u by linarith)
  let s : ℝ := u - 11 / 10
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 / 2 := by dsimp only [s]; linarith
  have hs_sq : s ^ 2 ≤ 1 / 2 * s := by nlinarith
  have hs_cube : s ^ 3 ≤ 1 / 4 * s := by nlinarith
  have hu_eq : u = 11 / 10 + s := by dsimp only [s]; ring
  have hcube : (11 / 10 + s) ^ 3 =
      1331 / 1000 + 363 / 100 * s + 33 / 10 * s ^ 2 + s ^ 3 := by ring
  rw [hu_eq, hcube] at h1
  rw [hu_eq]
  linarith

private lemma counterP0_prod_im_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    16 / 25 ≤ (charFun counterP0 a * charFun counterP0 b).im := by
  rw [charFun_counterP0_prod_im]
  let x : ℝ := 10 / 9 * a
  let y : ℝ := 10 / 9 * b
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hsq : x ^ 2 + y ^ 2 = 100 / 81 := by
    dsimp only [x, y]
    linear_combination (100 / 81 : ℝ) * hab
  have hx1 : x ≤ 10 / 9 := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 10 / 9 := by nlinarith [sq_nonneg x]
  have hxy_lo : 11 / 10 ≤ x + y := by
    have hxy_sq : (11 / 10 : ℝ) ^ 2 ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx0 hy0]
    nlinarith
  have hxy_hi : x + y ≤ 16 / 10 := by
    have hxy_sq : (x + y) ^ 2 ≤ (16 / 10 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith
  have hsx := sin_ge_linear_on_Icc hx0 hx1
  have hsy := sin_ge_linear_on_Icc hy0 hy1
  have hsxy := sin_ge_on_mid_Icc hxy_lo hxy_hi
  change (16 / 25 : ℝ) ≤ (81 / 100 : ℝ) * ((19 / 100 : ℝ) * (Real.sin x + Real.sin y) +
    (81 / 100 : ℝ) * Real.sin (x + y))
  linarith

private lemma exp_neg_half_gt_three_fifths : 3 / 5 < Real.exp (-1 / 2) := by
  have hexp1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_inv : (9 / 25 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hsq : (3 / 5 : ℝ) ^ 2 < Real.exp (-1 / 2) ^ 2 := by
    rw [show Real.exp (-1 / 2) ^ 2 = Real.exp (-1) by rw [sq, ← Real.exp_add]; norm_num,
      Real.exp_neg]
    linarith
  nlinarith [Real.exp_pos (-1 / 2)]

/-- Refutes the asserted spherical $L^2$ upper bound `(1 - exp(-1 / 2)) ^ 2 * |S_{m+n}|` under
independence, nondegeneracy, and unit second moments `E[X_i^2] = E[Y_j^2] = 1`. The
counterexample sets `m = n = 1` with independent variables distributed as
`(81 / 100) δ_{10 / 9} + (19 / 100) δ_0`. -/
theorem exists_counterexample_sphere_charFun_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (m n : ℕ) (X : Fin m → Ω → ℝ) (Y : Fin n → Ω → ℝ),
      0 < m ∧ 0 < n ∧
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P ∧
      (∀ i (c : ℝ), ¬ (X i =ᵐ[P] fun _ ↦ c)) ∧
      (∀ j (c : ℝ), ¬ (Y j =ᵐ[P] fun _ ↦ c)) ∧
      (∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) ∧
      (∀ j, ∫ ω, Y j ω ^ 2 ∂P = 1) ∧
      (1 - Real.exp (-1 / 2)) ^ 2 *
          ((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere).real Set.univ <
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
          ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
              (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
            charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
              (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
            ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) := by
  have hP0_prob := isProbabilityMeasure_counterP0
  let P : Measure (ℝ × ℝ) := counterP0.prod counterP0
  let X : Fin 1 → ℝ × ℝ → ℝ := fun _ ω ↦ ω.1
  let Y : Fin 1 → ℝ × ℝ → ℝ := fun _ ω ↦ ω.2
  have hmX : ∀ i, Measurable (X i) := fun _ ↦ measurable_fst
  have hmY : ∀ j, Measurable (Y j) := fun _ ↦ measurable_snd
  have hindep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P :=
    (indepFun_prod measurable_id measurable_id).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hmapX : P.map (X 0) = counterP0 := by
    change P.map Prod.fst = counterP0
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmapY : P.map (Y 0) = counterP0 := by
    change P.map Prod.snd = counterP0
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX_nondeg : ∀ i (c : ℝ), ¬ (X i =ᵐ[P] fun _ ↦ c) := fun i c h ↦ by
    fin_cases i
    rw [ae_eq_const_iff_map_eq_dirac (hmX 0).aemeasurable c, hmapX] at h
    exact counterP0_ne_dirac c h
  have hY_nondeg : ∀ j (c : ℝ), ¬ (Y j =ᵐ[P] fun _ ↦ c) := fun j c h ↦ by
    fin_cases j
    rw [ae_eq_const_iff_map_eq_dirac (hmY 0).aemeasurable c, hmapY] at h
    exact counterP0_ne_dirac c h
  have hX2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i ↦ by
    fin_cases i
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hmX 0).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable,
      hmapX, integral_sq_counterP0]
  have hY2 : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = 1 := fun j ↦ by
    fin_cases j
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hmY 0).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable,
      hmapY, integral_sq_counterP0]
  have hcfX : ∀ a : EuclideanSpace ℝ (Fin 1),
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)) a = charFun counterP0 (a 0) := by
    intro a
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ ↦ x
    have he_m : Measurable e := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hmap_comp : P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω) = counterP0.map e := by
      change P.map (e ∘ X 0) = counterP0.map e
      rw [← Measure.map_map he_m (hmX 0), hmapX]
    rw [hmap_comp, charFun_apply, charFun_apply_real, integral_map he_m.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_one]
    push_cast
    ring_nf
  have hcfY : ∀ b : EuclideanSpace ℝ (Fin 1),
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω)) b = charFun counterP0 (b 0) := by
    intro b
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 fun _ ↦ y
    have he_m : Measurable e := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hmap_comp : P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω) = counterP0.map e := by
      change P.map (e ∘ Y 0) = counterP0.map e
      rw [← Measure.map_map he_m (hmY 0), hmapY]
    rw [hmap_comp, charFun_apply, charFun_apply_real, integral_map he_m.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_one]
    push_cast
    ring_nf
  let F : ℝ → ℝ := fun θ ↦
    ‖charFun counterP0 (Real.cos θ) * charFun counterP0 (Real.sin θ) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
  have hF_cont : Continuous F := by
    have hc : Continuous (fun θ ↦
        charFun counterP0 (Real.cos θ) * charFun counterP0 (Real.sin θ) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)) :=
      ((continuous_charFun.comp Real.continuous_cos).mul
        (continuous_charFun.comp Real.continuous_sin)).sub continuous_const
    exact hc.norm.pow 2
  have hF_sphere : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (1 + 1))) (Fin.castAdd 1 i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (1 + 1))) (Fin.natAdd 1 j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (1 + 1)))).toSphere) =
      ∫ θ in (-π)..π, F θ := by
    have hcont_u : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin 2)) (Fin.castAdd 1 i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin 2)) (Fin.natAdd 1 j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2) := by
      have hL : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          WithLp.toLp 2 fun i : Fin 1 ↦ (u : EuclideanSpace ℝ (Fin 2)) (Fin.castAdd 1 i)) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
      have hR : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          WithLp.toLp 2 fun j : Fin 1 ↦ (u : EuclideanSpace ℝ (Fin 2)) (Fin.natAdd 1 j)) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
      exact (((continuous_charFun.comp hL).mul (continuous_charFun.comp hR)).sub
        continuous_const).norm.pow 2
    change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, _
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = _
    rw [PaperLib.SphericalHarmonic.integral_toSphere_fin_two
      hcont_u.measurable.aestronglyMeasurable]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hcfX, hcfY]
    rfl
  have hF_q1 : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2), 256 / 625 ≤ F θ := by
    intro θ hθ
    have hca : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hsb : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have him := counterP0_prod_im_ge hca hsb (Real.cos_sq_add_sin_sq θ)
    let w : ℂ := charFun counterP0 (Real.cos θ) * charFun counterP0 (Real.sin θ) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)
    have hw_im : w.im = (charFun counterP0 (Real.cos θ) * charFun counterP0 (Real.sin θ)).im := by
      dsimp only [w]
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hnorm_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg w.re]
    change (256 / 625 : ℝ) ≤ ‖w‖ ^ 2
    nlinarith [hnorm_ge, him, hw_im]
  have hF_q3 : ∀ θ ∈ Set.Icc (-π) (-π / 2), 256 / 625 ≤ F θ := by
    intro θ hθ
    have hθ' : θ + π ∈ Set.Icc (0 : ℝ) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcos_neg : Real.cos θ = -Real.cos (θ + π) := by
      have h := Real.cos_add_pi θ
      linarith
    have hsin_neg : Real.sin θ = -Real.sin (θ + π) := by
      have h := Real.sin_add_pi θ
      linarith
    have hprod_conj : charFun counterP0 (Real.cos θ) * charFun counterP0 (Real.sin θ) =
        starRingEnd ℂ (charFun counterP0 (Real.cos (θ + π)) *
          charFun counterP0 (Real.sin (θ + π))) := by
      rw [hcos_neg, hsin_neg, charFun_neg, charFun_neg, map_mul]
    have hF_eq : F θ = F (θ + π) := by
      dsimp only [F]
      rw [hprod_conj]
      have hre : starRingEnd ℂ ((Real.exp (-1 / 2) : ℝ) : ℂ) = ((Real.exp (-1 / 2) : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      calc ‖starRingEnd ℂ (charFun counterP0 (Real.cos (θ + π)) *
              charFun counterP0 (Real.sin (θ + π))) - ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
          = ‖starRingEnd ℂ (charFun counterP0 (Real.cos (θ + π)) *
              charFun counterP0 (Real.sin (θ + π)) - ((Real.exp (-1 / 2) : ℝ) : ℂ))‖ ^ 2 := by
            rw [map_sub, hre]
        _ = ‖charFun counterP0 (Real.cos (θ + π)) *
              charFun counterP0 (Real.sin (θ + π)) - ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2 := by
            rw [Complex.norm_conj]
    rw [hF_eq]
    exact hF_q1 (θ + π) hθ'
  have hint_F : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    hF_cont.intervalIntegrable a b
  have hsplit1 : ∫ θ in (-π)..π, F θ =
      (∫ θ in (-π)..(-π / 2), F θ) + (∫ θ in (-π / 2)..0, F θ) +
        (∫ θ in (0 : ℝ)..(π / 2), F θ) + (∫ θ in (π / 2)..π, F θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_F (-π) (-π / 2))
      (hint_F (-π / 2) π)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_F (-π / 2) 0)
      (hint_F 0 π)
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hint_F 0 (π / 2))
      (hint_F (π / 2) π)
    linarith
  have hi_q1 : π / 2 * (256 / 625) ≤ ∫ θ in (0 : ℝ)..(π / 2), F θ := by
    have hc : ∫ _ in (0 : ℝ)..(π / 2), (256 / 625 : ℝ) = π / 2 * (256 / 625) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hc]
    refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (hint_F 0 (π / 2)) hF_q1
  have hi_q3 : π / 2 * (256 / 625) ≤ ∫ θ in (-π)..(-π / 2), F θ := by
    have hc : ∫ _ in (-π)..(-π / 2), (256 / 625 : ℝ) = π / 2 * (256 / 625) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
      (hint_F (-π) (-π / 2)) hF_q3
  have hi_q2 : 0 ≤ ∫ θ in (-π / 2)..0, F θ :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ ↦ sq_nonneg _
  have hi_q4 : 0 ≤ ∫ θ in (π / 2)..π, F θ :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ ↦ sq_nonneg _
  have hRHS_lb : π * (256 / 625) ≤ ∫ θ in (-π)..π, F θ := by
    linarith [show π / 2 * (256 / 625) + π / 2 * (256 / 625) = π * (256 / 625) by ring]
  have hexp_lt : (1 - Real.exp (-1 / 2)) ^ 2 < 4 / 25 := by
    have h1 := exp_neg_half_gt_three_fifths
    have h2 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have hLHS_ub : (1 - Real.exp (-1 / 2)) ^ 2 *
      ((volume : Measure (EuclideanSpace ℝ (Fin (1 + 1)))).toSphere).real Set.univ <
      π * (200 / 625) := by
    change (1 - Real.exp (-1 / 2)) ^ 2 *
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere).real Set.univ <
      π * (200 / 625)
    rw [PaperLib.SphericalHarmonic.toSphere_volume_fin_two_real_univ]
    nlinarith [pi_pos]
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, 1, 1, X, Y, one_pos, one_pos, hmX, hmY,
    hindep, hX_nondeg, hY_nondeg, hX2, hY2, ?_⟩
  rw [hF_sphere]
  linarith [pi_pos]

private lemma cos_one_ne_exp_neg_half : Real.cos 1 ≠ Real.exp (-1 / 2) := by
  have hsin_lb : 23 / 48 < Real.sin (1 / 2) := by
    have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 2 by norm_num)
    linarith
  have hcos_ub : Real.cos 1 < 3 / 5 := by
    have hc : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (1 / 2)
      have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1] at h2
      linarith [Real.cos_sq_add_sin_sq (1 / 2)]
    nlinarith [hsin_lb]
  linarith [exp_neg_half_gt_three_fifths]

/-- Refutes the extraneous factor `2π` on the unnormalized `S_2` surface integral for `M_1` using
the standardized two-point univariate sample `X_{0, 0} = 1`, `X_{1, 0} = -1`. -/
theorem refute_univariateTestStat_extra_two_pi_prefactor :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then (1 : ℝ) else -1
    standardizeColumns X = X ∧
      normalityTestStat X ≠
        2 * π * (2 : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1,
          ‖((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
              Complex.exp (Complex.I *
                (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 1))),
                    WithLp.toLp 2 (X j)⟫_ℝ +
                  ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 1))),
                    WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
            ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 1)))).toSphere) := by
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun k _ ↦ if k = 0 then (1 : ℝ) else -1
  have hcol_mean : sampleMean (fun i ↦ X i 0) = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_two]
    simp [X]
  have hcol_var : sampleVariance (fun i ↦ X i 0) = 1 := by
    rw [sampleVariance_eq_centeredL2Norm_sq_div, ← sum_sq_centerVec, Fin.sum_univ_two]
    simp [centerVec_apply, X]
  have hcol_std : sampleStdDev (fun i ↦ X i 0) = 1 := by
    rw [sampleStdDev_def, hcol_var, Real.sqrt_one]
  have hstd : standardizeColumns X = X := by
    ext k j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [standardizeColumns_apply, standardizeSampleVec_apply, centerVec_apply, hcol_mean,
      sub_zero, hcol_std, div_one]
  refine ⟨hstd, ?_⟩
  rw [normalityTestStat_def, hstd, normalityTestStatFromStd_def]
  let I : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1,
    ‖((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 1))),
              WithLp.toLp 2 (X j)⟫_ℝ +
            ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 1))),
              WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
    ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 1)))).toSphere)
  change ((2 : ℕ) : ℝ) * I ≠ 2 * π * (2 : ℝ) * I
  have hI_ne : I ≠ 0 := by
    intro h0
    let f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun u ↦
      ‖((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
          Complex.exp (Complex.I *
            (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 1))),
                WithLp.toLp 2 (X j)⟫_ℝ +
              ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 1))),
                WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
    have hf_cont : Continuous f := by
      have he : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
            Complex.exp (Complex.I *
              (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 1))),
                  WithLp.toLp 2 (X j)⟫_ℝ +
                ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 1))),
                  WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)) := by
        refine (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          continuous_finsetSum _ fun k _ ↦ Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))).sub continuous_const
        exact (((continuous_doubleSplitLeft (m := 1)).comp continuous_subtype_val).inner
            continuous_const).add
          (((continuous_doubleSplitRight (m := 1)).comp continuous_subtype_val).inner
            continuous_const)
      exact he.norm.pow 2
    change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f u
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = 0 at h0
    rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by dsimp only [f]; exact integrable_normalityTestIntegrand X)] at h0
    have _inst : Nonempty (Fin 2) := ⟨0⟩
    have hae : f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere] fun _ ↦ 0 := h0
    rw [Continuous.ae_eq_iff_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere)
      hf_cont continuous_const] at hae
    let u₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [PiLp.norm_single]⟩
    have hfu₀ : f u₀ = 0 := congrFun hae u₀
    dsimp only [f] at hfu₀
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hfu₀
    have hL0 : doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 1))) 0 = 1 := by
      rw [doubleSplitLeft_finOne]
      simp [u₀, EuclideanSpace.single]
    have hR0 : doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 1))) 0 = 0 := by
      rw [doubleSplitRight_finOne]
      simp [u₀, EuclideanSpace.single]
    have hsum_val : (((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 1))),
              WithLp.toLp 2 (X j)⟫_ℝ +
            ⟪doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 1))),
              WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ)))) = ((Real.cos 1 : ℝ) : ℂ) := by
      have hterm : ∀ j k : Fin 2,
          ⟪doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 1))), WithLp.toLp 2 (X j)⟫_ℝ +
            ⟪doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 1))), WithLp.toLp 2 (X k)⟫_ℝ =
            if j = 0 then (1 : ℝ) else -1 := fun j k ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          Fin.sum_univ_one, hL0, hR0]
        fin_cases j <;> simp [X]
      simp_rw [hterm, Fin.sum_univ_two]
      simp only [↓reduceIte, one_ne_zero, Complex.ofReal_one, Complex.ofReal_neg]
      have hcos_eq : Complex.exp Complex.I + Complex.exp (-Complex.I) =
          2 * ((Real.cos 1 : ℝ) : ℂ) := by
        have h1 : Complex.exp Complex.I = Complex.exp ((1 : ℂ) * Complex.I) := by ring_nf
        have h2 : Complex.exp (-Complex.I) = Complex.exp ((-1 : ℂ) * Complex.I) := by ring_nf
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        push_cast
        ring
      have h4 : (((2 : ℂ)⁻¹ ^ 2) *
          ((Complex.exp (Complex.I * (1 : ℂ)) + Complex.exp (Complex.I * (1 : ℂ))) +
            (Complex.exp (Complex.I * (-1 : ℂ)) + Complex.exp (Complex.I * (-1 : ℂ))))) =
          (1 / 2 : ℂ) * (Complex.exp Complex.I + Complex.exp (-Complex.I)) := by
        have hi1 : Complex.I * (1 : ℂ) = Complex.I := mul_one _
        have hi2 : Complex.I * (-1 : ℂ) = -Complex.I := mul_neg_one _
        rw [hi1, hi2]
        ring
      rw [h4, hcos_eq]
      ring
    rw [hsum_val] at hfu₀
    exact cos_one_ne_exp_neg_half (Complex.ofReal_injective hfu₀)
  intro heq
  norm_num at heq
  have hpi : (1 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
  rcases heq with h | h
  · linarith
  · exact hI_ne h

/-- Refutes the omission of the leading sample-size factor `N` in the displayed cosine expansion
of `M_2` using the standardized `2 × 2` sample matrix `X_{0, j} = 1`, `X_{1, j} = -1`. -/
theorem refute_bivariate_omitted_sample_size :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k _ ↦ if k = 0 then (1 : ℝ) else -1
    standardizeColumns X = X ∧
      normalityTestStat X ≠
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1,
          ((2 : ℝ)⁻¹ ^ 4 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
              Real.cos (
                doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (X i 0 - X k 0) +
                doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * (X i 1 - X k 1) +
                doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (X j 0 - X l 0) +
                doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * (X j 1 - X l 1)) -
            Real.exp (-1 / 2) * (2 * (2 : ℝ)⁻¹ ^ 2) * ∑ i : Fin 2, ∑ j : Fin 2,
              Real.cos (
                doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * X i 0 +
                doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * X i 1 +
                doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * X j 0 +
                doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * X j 1) +
            Real.exp (-1))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 2)))).toSphere) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k _ ↦ if k = 0 then (1 : ℝ) else -1
  have hcol_mean : ∀ j : Fin 2, sampleMean (fun i ↦ X i j) = 0 := fun j ↦ by
    rw [sampleMean_apply, Fin.sum_univ_two]
    simp [X]
  have hcol_var : ∀ j : Fin 2, sampleVariance (fun i ↦ X i j) = 1 := fun j ↦ by
    rw [sampleVariance_eq_centeredL2Norm_sq_div, ← sum_sq_centerVec, Fin.sum_univ_two]
    simp [centerVec_apply, X]
  have hcol_std : ∀ j : Fin 2, sampleStdDev (fun i ↦ X i j) = 1 := fun j ↦ by
    rw [sampleStdDev_def, hcol_var j, Real.sqrt_one]
  have hstd : standardizeColumns X = X := by
    ext k j
    rw [standardizeColumns_apply, standardizeSampleVec_apply, centerVec_apply, hcol_mean j,
      sub_zero, hcol_std j, div_one]
  refine ⟨hstd, ?_⟩
  rw [normalityTestStat_def, hstd, bivariateTestStat_eq_cos_integral X]
  let I : ℝ := ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1,
    ((2 : ℝ)⁻¹ ^ 4 * ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        Real.cos (
          doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (X i 0 - X k 0) +
          doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * (X i 1 - X k 1) +
          doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (X j 0 - X l 0) +
          doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * (X j 1 - X l 1)) -
      Real.exp (-1 / 2) * (2 * (2 : ℝ)⁻¹ ^ 2) * ∑ i : Fin 2, ∑ j : Fin 2,
        Real.cos (
          doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * X i 0 +
          doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * X i 1 +
          doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * X j 0 +
          doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * X j 1) +
      Real.exp (-1))
    ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 2)))).toSphere)
  change ((2 : ℕ) : ℝ) * I ≠ I
  have hI_eq_norm : I = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1,
      ‖((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
          Complex.exp (Complex.I *
            (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))),
                WithLp.toLp 2 (X j)⟫_ℝ +
              ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))),
                WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
      ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 2)))).toSphere) := by
    have h := bivariateTestStat_eq_cos_integral X
    rw [normalityTestStatFromStd_def] at h
    exact mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0) h.symm
  have hI_ne : I ≠ 0 := by
    intro h0
    rw [hI_eq_norm] at h0
    let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun u ↦
      ‖((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
          Complex.exp (Complex.I *
            (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))),
                WithLp.toLp 2 (X j)⟫_ℝ +
              ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))),
                WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
    have hf_cont : Continuous f := by
      have he : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          ((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
            Complex.exp (Complex.I *
              (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))),
                  WithLp.toLp 2 (X j)⟫_ℝ +
                ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))),
                  WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ))) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)) := by
        refine (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          continuous_finsetSum _ fun k _ ↦ Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))).sub continuous_const
        exact (((continuous_doubleSplitLeft (m := 2)).comp continuous_subtype_val).inner
            continuous_const).add
          (((continuous_doubleSplitRight (m := 2)).comp continuous_subtype_val).inner
            continuous_const)
      exact he.norm.pow 2
    change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f u
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = 0 at h0
    rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by dsimp only [f]; exact integrable_normalityTestIntegrand X)] at h0
    have _inst : Nonempty (Fin 4) := ⟨0⟩
    have hae : f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere] fun _ ↦ 0 := h0
    rw [Continuous.ae_eq_iff_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
      hf_cont continuous_const] at hae
    let u₀ : sphere (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [PiLp.norm_single]⟩
    have hfu₀ : f u₀ = 0 := congrFun hae u₀
    dsimp only [f] at hfu₀
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hfu₀
    have hL0 : doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 2))) 0 = 1 := by
      rw [doubleSplitLeft_finTwo]
      simp [u₀, EuclideanSpace.single]
    have hL1 : doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 2))) 1 = 0 := by
      rw [doubleSplitLeft_finTwo]
      simp [u₀, EuclideanSpace.single]
    have hR0 : doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 2))) 0 = 0 := by
      rw [doubleSplitRight_finTwo]
      simp [u₀, EuclideanSpace.single]
    have hR1 : doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 2))) 1 = 0 := by
      rw [doubleSplitRight_finTwo]
      simp [u₀, EuclideanSpace.single]
    have hsum_val : (((2 : ℂ)⁻¹ ^ 2) * ∑ j : Fin 2, ∑ k : Fin 2,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 2))),
              WithLp.toLp 2 (X j)⟫_ℝ +
            ⟪doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 2))),
              WithLp.toLp 2 (X k)⟫_ℝ : ℝ) : ℂ)))) = ((Real.cos 1 : ℝ) : ℂ) := by
      have hterm : ∀ j k : Fin 2,
          ⟪doubleSplitLeft (u₀ : EuclideanSpace ℝ (Fin (2 * 2))), WithLp.toLp 2 (X j)⟫_ℝ +
            ⟪doubleSplitRight (u₀ : EuclideanSpace ℝ (Fin (2 * 2))), WithLp.toLp 2 (X k)⟫_ℝ =
            if j = 0 then (1 : ℝ) else -1 := fun j k ↦ by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          Fin.sum_univ_two, hL0, hL1, hR0, hR1]
        fin_cases j <;> simp [X]
      simp_rw [hterm, Fin.sum_univ_two]
      simp only [↓reduceIte, one_ne_zero, Complex.ofReal_one, Complex.ofReal_neg]
      have hcos_eq : Complex.exp Complex.I + Complex.exp (-Complex.I) =
          2 * ((Real.cos 1 : ℝ) : ℂ) := by
        have h1 : Complex.exp Complex.I = Complex.exp ((1 : ℂ) * Complex.I) := by ring_nf
        have h2 : Complex.exp (-Complex.I) = Complex.exp ((-1 : ℂ) * Complex.I) := by ring_nf
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        push_cast
        ring
      have h4 : (((2 : ℂ)⁻¹ ^ 2) *
          ((Complex.exp (Complex.I * (1 : ℂ)) + Complex.exp (Complex.I * (1 : ℂ))) +
            (Complex.exp (Complex.I * (-1 : ℂ)) + Complex.exp (Complex.I * (-1 : ℂ))))) =
          (1 / 2 : ℂ) * (Complex.exp Complex.I + Complex.exp (-Complex.I)) := by
        have hi1 : Complex.I * (1 : ℂ) = Complex.I := mul_one _
        have hi2 : Complex.I * (-1 : ℂ) = -Complex.I := mul_neg_one _
        rw [hi1, hi2]
        ring
      rw [h4, hcos_eq]
      ring
    rw [hsum_val] at hfu₀
    exact cos_one_ne_exp_neg_half (Complex.ofReal_injective hfu₀)
  intro heq
  apply hI_ne
  norm_num at heq
  linarith

end Errata

end Papers.arxiv_2107_04845

end
