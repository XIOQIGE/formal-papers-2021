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

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2107_04845.Auxiliary

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Explicit Bessel Representation of `M_1` and Bivariate `M_2` Expansion

This module formalizes the explicit closed-form representation of the univariate normality test
statistic `M_1` in terms of the Bessel function of the first kind `J_0`, together with the
cosine expansion and column-reflection invariance of the bivariate test statistic `M_2`, for
Ejsmont, Milošević, and Obradović, *"A test for normality and independence based on
characteristic function"*, arXiv:2107.04845, anchored to `main.tex`
(Sections 4 and 5).

## Main declarations

- `integral_cos_linear_comb_eq_besselJ`: harmonic-addition integral identity
  `∫ θ in 0..2π, cos (x cos θ + y sin θ) = 2π * Real.besselJ 0 √(x^2 + y^2)`.
- `univariateTestStat_eq_besselJ`, `univariateNormalityTestStat_eq_besselJ`: Bessel `J_0`
  closed-form representation (``) for `M_1` on standardized and raw univariate samples.
- `bivariateTestStat_eq_cos_integral`: explicit cosine integral expansion of `M_2` over `S_4`
  (with the missing factor `N` restored relative to `main.tex` L465).
- `bivariateTestStat_neg_col2`: invariance of `M_2` under negation of the second coordinate
  (`main.tex` L529).
- `univariateTestStat_two_point`: concrete intended-domain evaluation of `M_1` on the two-point
  sample `![0, 2]`.

## Source correspondence

- Section 4, proof of Proposition 4.1 (`main.tex` L343–364):
  `integral_cos_linear_comb_eq_besselJ`.
- Section 4, Proposition 4.1 (`\eqref{M1}`, `main.tex` L314–321): `univariateTestStat_eq_besselJ`,
  `univariateNormalityTestStat_eq_besselJ`.
- Section 5 (`main.tex` L464–466, repaired): `bivariateTestStat_eq_cos_integral`.
- Section 5 (`main.tex` L529): `bivariateTestStat_neg_col2`.

## Formalization Notes

- Section 4, proof of Proposition 4.1 (`main.tex` L325): an extraneous factor `2π` appears in the
  unnormalized sphere integral; `univariateTestStat_eq_besselJ` proves the exact `\eqref{M1}`
  formula directly from `normalityTestStatFromStd` (`\eqref{Mm}`).
- Section 5 (`main.tex` L465): the displayed cosine expansion omits the leading factor `N`;
  `bivariateTestStat_eq_cos_integral` establishes the repaired identity with `N` intact, and
  `Papers/arxiv_2107_04845/Errata.lean` refutes both misprinted formulas.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04845

section UnivariateAndBivariate

private lemma norm_inv_sq_mul_sum_exp_sub_exp_sq {N : ℕ} (θ : Fin N → Fin N → ℝ) :
    ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Complex.exp (Complex.I * (θ j k : ℂ)) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 4 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          Real.cos (θ i j - θ k l) -
        Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
          Real.cos (θ i j) +
        Real.exp (-1) := by
  let c : ℝ := (N : ℝ)⁻¹ ^ 2
  let Sc : ℝ := ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ i j)
  let Ss : ℝ := ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ i j)
  let z : ℂ :=
    ((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Complex.exp (Complex.I * (θ j k : ℂ)) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)
  have hc : (((N : ℂ)⁻¹ ^ 2) : ℂ) = (c : ℂ) := by
    dsimp only [c]
    push_cast
    rfl
  have hre : z.re = c * Sc - Real.exp (-1 / 2) := by
    dsimp only [z]
    rw [hc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.ofReal_re]
    congr 1
    simp only [Complex.re_sum, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_re, Sc]
  have him : z.im = c * Ss := by
    dsimp only [z]
    rw [hc, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.ofReal_im, sub_zero]
    congr 1
    simp only [Complex.im_sum, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im, Ss]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsum_sq : Sc ^ 2 + Ss ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, Real.cos (θ i j - θ k l) := by
    dsimp only [Sc, Ss]
    rw [sq, sq, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ (Real.cos_sub _ _).symm
  have hexp_sq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hc_sq : c ^ 2 = (N : ℝ)⁻¹ ^ 4 := by
    dsimp only [c]
    ring
  change ‖z‖ ^ 2 = _
  rw [hnorm, hre, him]
  calc (c * Sc - Real.exp (-1 / 2)) ^ 2 + (c * Ss) ^ 2
      = c ^ 2 * (Sc ^ 2 + Ss ^ 2) - Real.exp (-1 / 2) * (2 * c) * Sc +
          Real.exp (-1 / 2) ^ 2 := by ring
    _ = (N : ℝ)⁻¹ ^ 4 *
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, Real.cos (θ i j - θ k l) -
          Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ i j) +
          Real.exp (-1) := by
        rw [hc_sq, hsum_sq, hexp_sq]

private lemma intervalIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hc_i : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc_s : Continuous (fun θ ↦ ∑ j ∈ s, f j θ) :=
      continuous_finsetSum _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hc_i.intervalIntegrable a b) (hc_s.intervalIntegrable a b),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- **Harmonic-addition Bessel integral**: for all `x, y : ℝ`,
`∫ θ in 0..2π, cos (x * cos θ + y * sin θ) = 2π * Real.besselJ 0 √(x ^ 2 + y ^ 2)`. -/
theorem integral_cos_linear_comb_eq_besselJ (x y : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos (x * Real.cos θ + y * Real.sin θ) =
      2 * π * Real.besselJ 0 √(x ^ 2 + y ^ 2) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let r : ℝ := √(x ^ 2 + y ^ 2)
  let ϕ : ℝ := Complex.arg z
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, r, sq]
  have hx_eq : r * Real.cos ϕ = x := by
    simpa [hnorm, z] using Complex.norm_mul_cos_arg z
  have hy_eq : r * Real.sin ϕ = y := by
    simpa [hnorm, z] using Complex.norm_mul_sin_arg z
  have hlin : ∀ θ : ℝ, x * Real.cos θ + y * Real.sin θ = r * Real.cos (θ - ϕ) := fun θ ↦ by
    rw [Real.cos_sub, mul_add, ← mul_assoc, mul_comm r (Real.cos θ), mul_assoc, hx_eq,
      ← mul_assoc, mul_comm r (Real.sin θ), mul_assoc, hy_eq]
    ring
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * Real.cos (θ - ϕ))) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
  have hB := congrArg Complex.reCLM (Real.integral_exp_I_mul_cos_sub r ϕ)
  rw [← Complex.reCLM.intervalIntegral_comp_comm hint] at hB
  change (∫ θ in (0 : ℝ)..(2 * π),
      (Complex.exp (Complex.I * (r : ℂ) * Real.cos (θ - ϕ))).re) =
      (2 * (π : ℂ) * (Real.besselJ 0 r : ℂ)).re at hB
  have hLHS : (∫ θ in (0 : ℝ)..(2 * π),
      (Complex.exp (Complex.I * (r : ℂ) * Real.cos (θ - ϕ))).re) =
      ∫ θ in (0 : ℝ)..(2 * π), Real.cos (x * Real.cos θ + y * Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have harg : Complex.I * (r : ℂ) * (Real.cos (θ - ϕ) : ℂ) =
        ((r * Real.cos (θ - ϕ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re, hlin θ]
  have hRHS : (2 * (π : ℂ) * (Real.besselJ 0 r : ℂ)).re = 2 * π * Real.besselJ 0 r := by
    have hc : (2 : ℂ) * (π : ℂ) * (Real.besselJ 0 r : ℂ) =
        ((2 * π * Real.besselJ 0 r : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_re]
  exact (hLHS.symm.trans hB).trans hRHS

/-- **Bessel `J_0` representation of `M_1`**: on any standardized univariate sample
`Xtilde : Fin N → ℝ`, `normalityTestStatFromStd` reduces via the circle integral on `S_2` to the
explicit double and quadruple Bessel-function formula. -/
theorem univariateTestStat_eq_besselJ {N : ℕ} (Xtilde : Fin N → ℝ) :
    normalityTestStatFromStd (Matrix.of fun k (_ : Fin 1) ↦ Xtilde k) =
      2 * π * (N : ℝ) *
        ((N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Real.besselJ 0 √((Xtilde n - Xtilde k) ^ 2 + (Xtilde j - Xtilde l) ^ 2) -
          Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
            Real.besselJ 0 √(Xtilde n ^ 2 + Xtilde j ^ 2) +
          Real.exp (-1)) := by
  let M : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun k (_ : Fin 1) ↦ Xtilde k
  rw [normalityTestStatFromStd_def]
  have haes : AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
            Complex.exp (Complex.I *
              (((⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 1))),
                  WithLp.toLp 2 (M j)⟫_ℝ +
                ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 1))),
                  WithLp.toLp 2 (M k)⟫_ℝ : ℝ) : ℂ))) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) :=
    (integrable_normalityTestIntegrand M).aestronglyMeasurable
  change (N : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, _
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = _
  rw [PaperLib.SphericalHarmonic.integral_toSphere_fin_two haes]
  let G : ℝ → ℝ := fun θ ↦
    (N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        Real.cos ((Xtilde n - Xtilde k) * Real.cos θ + (Xtilde j - Xtilde l) * Real.sin θ) -
      Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
        Real.cos (Xtilde n * Real.cos θ + Xtilde j * Real.sin θ) +
      Real.exp (-1)
  have hcongr : ∫ θ in (-π)..π,
      ‖((N : ℂ)⁻¹ ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
          Complex.exp (Complex.I *
            (((⟪doubleSplitLeft (PaperLib.SphericalHarmonic.circleParamSphere θ :
                  EuclideanSpace ℝ (Fin 2)),
                WithLp.toLp 2 (M j)⟫_ℝ +
              ⟪doubleSplitRight (PaperLib.SphericalHarmonic.circleParamSphere θ :
                  EuclideanSpace ℝ (Fin 2)),
                WithLp.toLp 2 (M k)⟫_ℝ : ℝ) : ℂ))) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2 =
      ∫ θ in (-π)..π, G θ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hinner : ∀ j k : Fin N,
        ⟪doubleSplitLeft (PaperLib.SphericalHarmonic.circleParamSphere θ :
              EuclideanSpace ℝ (Fin 2)),
            WithLp.toLp 2 (M j)⟫_ℝ +
          ⟪doubleSplitRight (PaperLib.SphericalHarmonic.circleParamSphere θ :
              EuclideanSpace ℝ (Fin 2)),
            WithLp.toLp 2 (M k)⟫_ℝ =
          Xtilde j * Real.cos θ + Xtilde k * Real.sin θ := fun j k ↦ by
      have h0 : (PaperLib.SphericalHarmonic.circleParamSphere θ :
          EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := rfl
      have h1 : (PaperLib.SphericalHarmonic.circleParamSphere θ :
          EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := rfl
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fin.sum_univ_one, doubleSplitLeft_finOne, doubleSplitRight_finOne,
        h0, h1, M, Matrix.of_apply]
    have hexp_eq : ∀ j k : Fin N,
        Complex.exp (Complex.I *
          (((⟪doubleSplitLeft (PaperLib.SphericalHarmonic.circleParamSphere θ :
                EuclideanSpace ℝ (Fin 2)),
              WithLp.toLp 2 (M j)⟫_ℝ +
            ⟪doubleSplitRight (PaperLib.SphericalHarmonic.circleParamSphere θ :
                EuclideanSpace ℝ (Fin 2)),
              WithLp.toLp 2 (M k)⟫_ℝ : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((Xtilde j * Real.cos θ + Xtilde k * Real.sin θ : ℝ) : ℂ)) :=
      fun j k ↦ by rw [hinner j k]
    simp_rw [hexp_eq]
    rw [norm_inv_sq_mul_sum_exp_sub_exp_sq
      (fun j k ↦ Xtilde j * Real.cos θ + Xtilde k * Real.sin θ)]
    dsimp only [G]
    congr 3
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    ring
  have hper : Function.Periodic G (2 * π) := fun θ ↦ by
    dsimp only [G]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift : ∫ θ in (-π)..π, G θ = ∫ θ in (0 : ℝ)..(2 * π), G θ := by
    have h := hper.intervalIntegral_add_eq (-π) 0
    rwa [show -π + 2 * π = π by ring, zero_add] at h
  have hc1 : Continuous (fun θ ↦
      (N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        Real.cos ((Xtilde n - Xtilde k) * Real.cos θ + (Xtilde j - Xtilde l) * Real.sin θ)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦
      continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
        continuous_finsetSum _ fun l _ ↦ by fun_prop)
  have hc2 : Continuous (fun θ ↦
      Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
        Real.cos (Xtilde n * Real.cos θ + Xtilde j * Real.sin θ)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦
      continuous_finsetSum _ fun j _ ↦ by fun_prop)
  have hG_int : ∫ θ in (0 : ℝ)..(2 * π), G θ =
      2 * π *
        ((N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Real.besselJ 0 √((Xtilde n - Xtilde k) ^ 2 + (Xtilde j - Xtilde l) ^ 2) -
          Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
            Real.besselJ 0 √(Xtilde n ^ 2 + Xtilde j ^ 2) +
          Real.exp (-1)) := by
    dsimp only [G]
    let f1 : ℝ → ℝ := fun θ ↦
      (N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        Real.cos ((Xtilde n - Xtilde k) * Real.cos θ + (Xtilde j - Xtilde l) * Real.sin θ)
    let f2 : ℝ → ℝ := fun θ ↦
      Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
        Real.cos (Xtilde n * Real.cos θ + Xtilde j * Real.sin θ)
    change ∫ θ in (0 : ℝ)..(2 * π), (f1 θ - f2 θ) + Real.exp (-1) = _
    rw [intervalIntegral.integral_add (f := fun θ ↦ f1 θ - f2 θ) (g := fun _ ↦ Real.exp (-1))
        ((hc1.sub hc2).intervalIntegrable 0 (2 * π)) intervalIntegrable_const,
      intervalIntegral.integral_sub (f := f1) (g := f2)
        (hc1.intervalIntegrable 0 (2 * π)) (hc2.intervalIntegrable 0 (2 * π)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [f1, f2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦
        continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ by fun_prop)]
    have h4 : (∑ n : Fin N, ∫ θ in (0 : ℝ)..(2 * π),
          ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Real.cos ((Xtilde n - Xtilde k) * Real.cos θ +
              (Xtilde j - Xtilde l) * Real.sin θ)) =
        ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          2 * π * Real.besselJ 0 √((Xtilde n - Xtilde k) ^ 2 + (Xtilde j - Xtilde l) ^ 2) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun l _ ↦ integral_cos_linear_comb_eq_besselJ _ _
    have h2 : (∫ θ in (0 : ℝ)..(2 * π), ∑ n : Fin N, ∑ j : Fin N,
          Real.cos (Xtilde n * Real.cos θ + Xtilde j * Real.sin θ)) =
        ∑ n : Fin N, ∑ j : Fin N,
          2 * π * Real.besselJ 0 √(Xtilde n ^ 2 + Xtilde j ^ 2) := by
      rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦
          continuous_finsetSum _ fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral_finset_sum_continuous _ _ (fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_cos_linear_comb_eq_besselJ _ _
    rw [h4, h2]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hcongr, hshift, hG_int]
  ring

/-- **Bessel `J_0` representation of `M_1` on raw univariate data**: applies
`univariateTestStat_eq_besselJ` to the z-score standardized vector `standardizeSampleVec X`. -/
theorem univariateNormalityTestStat_eq_besselJ {N : ℕ} (X : Fin N → ℝ) :
    normalityTestStat (Matrix.of fun k (_ : Fin 1) ↦ X k) =
      2 * π * (N : ℝ) *
        ((N : ℝ)⁻¹ ^ 4 * ∑ n : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Real.besselJ 0
              √((standardizeSampleVec X n - standardizeSampleVec X k) ^ 2 +
                (standardizeSampleVec X j - standardizeSampleVec X l) ^ 2) -
          Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ n : Fin N, ∑ j : Fin N,
            Real.besselJ 0
              √(standardizeSampleVec X n ^ 2 + standardizeSampleVec X j ^ 2) +
          Real.exp (-1)) := by
  rw [normalityTestStat_def]
  have hcol : standardizeColumns (Matrix.of fun k (_ : Fin 1) ↦ X k) =
      Matrix.of fun k (_ : Fin 1) ↦ standardizeSampleVec X k := by
    ext k j
    fin_cases j
    simp [standardizeColumns_apply]
  rw [hcol]
  exact univariateTestStat_eq_besselJ (standardizeSampleVec X)

/-- **Cosine expansion of the bivariate test statistic `M_2`**: expresses `M_2` as `N` times the
`S_4` surface integral of cosine pairwise-difference terms. -/
theorem bivariateTestStat_eq_cos_integral {N : ℕ} (Xtilde : Matrix (Fin N) (Fin 2) ℝ) :
    normalityTestStatFromStd Xtilde =
      (N : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1,
        ((N : ℝ)⁻¹ ^ 4 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Real.cos (
              doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (Xtilde i 0 - Xtilde k 0) +
              doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * (Xtilde i 1 - Xtilde k 1) +
              doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * (Xtilde j 0 - Xtilde l 0) +
              doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 *
                (Xtilde j 1 - Xtilde l 1)) -
          Real.exp (-1 / 2) * (2 * (N : ℝ)⁻¹ ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
            Real.cos (
              doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * Xtilde i 0 +
              doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * Xtilde i 1 +
              doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * Xtilde j 0 +
              doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * Xtilde j 1) +
          Real.exp (-1))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (2 * 2)))).toSphere) := by
  rw [normalityTestStatFromStd_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  let θ : Fin N → Fin N → ℝ := fun i j ↦
    ⟪doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))), WithLp.toLp 2 (Xtilde i)⟫_ℝ +
      ⟪doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))), WithLp.toLp 2 (Xtilde j)⟫_ℝ
  have hθ : ∀ i j : Fin N,
      θ i j =
        doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * Xtilde i 0 +
        doubleSplitLeft (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * Xtilde i 1 +
        doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 0 * Xtilde j 0 +
        doubleSplitRight (u : EuclideanSpace ℝ (Fin (2 * 2))) 1 * Xtilde j 1 := fun i j ↦ by
    simp only [θ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fin.sum_univ_two]
    ring
  dsimp only
  refine (norm_inv_sq_mul_sum_exp_sub_exp_sq θ).trans ?_
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hθ i j, hθ k l]
    congr 1
    ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hθ i j]

/-- **Correlation-sign reflection invariance of `M_2`**: negating the second column of a bivariate
sample leaves `M_2` unchanged. -/
theorem bivariateTestStat_neg_col2 {N : ℕ} (X : Matrix (Fin N) (Fin 2) ℝ) :
    normalityTestStat (Matrix.of fun (k : Fin N) (j : Fin 2) ↦ if j = 1 then -X k j else X k j) =
      normalityTestStat X := by
  have heq : (Matrix.of fun (k : Fin N) (j : Fin 2) ↦ if j = 1 then -X k j else X k j) =
      Matrix.of fun (k : Fin N) (j : Fin 2) ↦ (![1, -1] : Fin 2 → ℝ) j * X k j + 0 := by
    ext k j
    fin_cases j <;> simp
  rw [heq]
  refine normalityTestStat_columnwise_affine_invariant ![1, -1] 0 (fun j ↦ ?_) X
  fin_cases j <;> norm_num

/-- **Intended-domain evaluation of `M_1`** on the nonconstant two-point sample `![0, 2]`: its
z-score standardization is `![-1, 1]` and `M_1` evaluates cleanly via
`univariateTestStat_eq_besselJ`. -/
theorem univariateTestStat_two_point :
    standardizeSampleVec (![0, 2] : Fin 2 → ℝ) = ![-1, 1] ∧
      normalityTestStat (Matrix.of fun k (_ : Fin 1) ↦ (![0, 2] : Fin 2 → ℝ) k) =
        2 * π * 2 *
          ((2 : ℝ)⁻¹ ^ 4 *
              ∑ n : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
                Real.besselJ 0
                  √(((![-1, 1] : Fin 2 → ℝ) n - (![-1, 1] : Fin 2 → ℝ) k) ^ 2 +
                    ((![-1, 1] : Fin 2 → ℝ) j - (![-1, 1] : Fin 2 → ℝ) l) ^ 2) -
            Real.exp (-1 / 2) * (2 * (2 : ℝ)⁻¹ ^ 2) *
              ∑ n : Fin 2, ∑ j : Fin 2,
                Real.besselJ 0
                  √((![-1, 1] : Fin 2 → ℝ) n ^ 2 + (![-1, 1] : Fin 2 → ℝ) j ^ 2) +
            Real.exp (-1)) := by
  have hm : sampleMean (![0, 2] : Fin 2 → ℝ) = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_two]
    norm_num
  have hv : sampleVariance (![0, 2] : Fin 2 → ℝ) = 1 := by
    rw [sampleVariance_eq_centeredL2Norm_sq_div, ← sum_sq_centerVec, Fin.sum_univ_two]
    simp [centerVec_apply, sampleMean_apply]
    norm_num
  have hsd : sampleStdDev (![0, 2] : Fin 2 → ℝ) = 1 := by
    rw [sampleStdDev_def, hv, Real.sqrt_one]
  have hstd : standardizeSampleVec (![0, 2] : Fin 2 → ℝ) = ![-1, 1] := by
    ext i
    fin_cases i <;> simp [standardizeSampleVec_apply, centerVec_apply, sampleMean_apply, hsd];
      norm_num
  refine ⟨hstd, ?_⟩
  have h := univariateNormalityTestStat_eq_besselJ (![0, 2] : Fin 2 → ℝ)
  rw [hstd] at h
  exact h

end UnivariateAndBivariate

end Papers.arxiv_2107_04845

end
