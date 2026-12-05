module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.KacTelegraph
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Characteristic Function and Laplace Transform of the Goldstein–Kac Telegraph Law

Analytic properties of the spatial Fourier characteristic function of the classical
$1$-dimensional Goldstein–Kac telegraph law `kacTelegraphLaw` for `arXiv:2101.07323v1`, proved under
standard Lean axioms:

- Identification with Mathlib's `charFun`, unit bound, vanishing imaginary part, and continuity
  with respect to operational time $\tau \in \mathbb{R}_{\ge 0}$.
- Exact Laplace transform $\int_0^\infty \mathrm{e}^{-u\tau} \varphi(\tau, \xi)\,\mathrm{d}\tau =
  \frac{u + \eta}{u^2 + \eta u + \nu \xi^2}$ for $u > 0$ with $\nu \xi^2 < u^2$.

## Main declarations

- `Papers.arxiv_2101_07323.charFun_kacTelegraphLaw_eq`
- `Papers.arxiv_2101_07323.norm_kacCharFun_le_one`
- `Papers.arxiv_2101_07323.im_kacCharFun_eq_zero`
- `Papers.arxiv_2101_07323.continuous_kacCharFun`
- `Papers.arxiv_2101_07323.integral_exp_neg_mul_re_kacCharFun`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (``, ``) and Section 3
  (``): Fourier characteristic function of the classical Goldstein–Kac telegraph
  kernel subordinated in the non-local telegraph PDE solution.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Interior Kernel Series Helpers -/

private def kacCoeff (a : ℝ) (m : ℕ) : ℝ :=
  (a ^ 2 / 4) ^ m *
    (1 / ((m.factorial : ℝ) ^ 2) +
      a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))

private def kacTerm (a x : ℝ) (m : ℕ) : ℝ :=
  kacCoeff a m * (1 - x ^ 2) ^ m

private lemma kacUnitKernel_eq_tsum_kacTerm (a x : ℝ) :
    kacUnitKernel a x = (a * Real.exp (-a) / 2) * ∑' m : ℕ, kacTerm a x m := by
  rw [kacUnitKernel_apply]; rfl

private lemma hasSum_exp_real (a : ℝ) :
    HasSum (fun k : ℕ ↦ a ^ k / (k.factorial : ℝ)) (Real.exp a) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a

private lemma norm_kacTerm_le {a x R S : ℝ} (ha : |a| ≤ R) (hx : |x| ≤ S) (m : ℕ) :
    ‖kacTerm a x m‖ ≤
      (1 + R / 2) * ((R ^ 2 / 4 * (1 + S ^ 2)) ^ m / (m.factorial : ℝ)) := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm1_ge : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have ha2 : a ^ 2 ≤ R ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hx2_le : x ^ 2 ≤ S ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hx2 : |1 - x ^ 2| ≤ 1 + S ^ 2 :=
    (abs_sub 1 (x ^ 2)).trans (by rw [abs_one, abs_of_nonneg (sq_nonneg x)]; linarith)
  have hcoeff :
      |1 / ((m.factorial : ℝ) ^ 2) +
          a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| ≤
        (1 + R / 2) / (m.factorial : ℝ) := by
    calc |1 / ((m.factorial : ℝ) ^ 2) +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))|
      _ ≤ |1 / ((m.factorial : ℝ) ^ 2)| +
            |a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| := abs_add_le _ _
      _ = 1 / ((m.factorial : ℝ) ^ 2) +
            |a| / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 1 / ((m.factorial : ℝ) ^ 2)), abs_div,
            abs_of_nonneg (by positivity : 0 ≤ 2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))]
      _ ≤ 1 / (m.factorial : ℝ) + R / (2 * (m.factorial : ℝ)) := by
          refine add_le_add ?_ ?_
          · rw [sq, one_div, one_div]
            exact inv_anti₀ hm_pos (le_mul_of_one_le_right hm_pos.le hm_ge1)
          · have hden : 2 * (m.factorial : ℝ) ≤
                2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) :=
              le_mul_of_one_le_right (by positivity) (hm_ge1.trans hm1_ge)
            gcongr
      _ = (1 + R / 2) / (m.factorial : ℝ) := by ring
  rw [Real.norm_eq_abs, kacTerm, kacCoeff, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (div_nonneg (sq_nonneg a) (by norm_num))]
  calc (a ^ 2 / 4) ^ m *
        |1 / ((m.factorial : ℝ) ^ 2) +
          a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| *
        |1 - x ^ 2| ^ m
    _ ≤ (R ^ 2 / 4) ^ m * ((1 + R / 2) / (m.factorial : ℝ)) * (1 + S ^ 2) ^ m :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right ha2 (by norm_num)) m) hcoeff
          (abs_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hx2 m) (by positivity) (by positivity)
    _ = (1 + R / 2) * ((R ^ 2 / 4 * (1 + S ^ 2)) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma summable_exp_bound (C B : ℝ) :
    Summable (fun m : ℕ ↦ C * (B ^ m / (m.factorial : ℝ))) :=
  (hasSum_exp_real B).summable.mul_left C

private lemma summable_kacTerm (a x : ℝ) : Summable (kacTerm a x) :=
  .of_norm_bounded (summable_exp_bound (1 + |a| / 2) (|a| ^ 2 / 4 * (1 + |x| ^ 2)))
    fun m ↦ norm_kacTerm_le le_rfl le_rfl m

private lemma abs_kacUnitKernel_le {a x R : ℝ} (ha : |a| ≤ R) (hx : |x| ≤ 1) :
    |kacUnitKernel a x| ≤
      (R / 2 * Real.exp R) * ((1 + R / 2) * Real.exp (R ^ 2 / 4 * 2)) := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hsum_bd := summable_exp_bound (1 + R / 2) (R ^ 2 / 4 * 2)
  have hsum_val :
      ∑' m : ℕ, (1 + R / 2) * ((R ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) =
        (1 + R / 2) * Real.exp (R ^ 2 / 4 * 2) := by
    rw [tsum_mul_left, (hasSum_exp_real (R ^ 2 / 4 * 2)).tsum_eq]
  have hpre : |a * Real.exp (-a) / 2| ≤ R / 2 * Real.exp R := by
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : Real.exp (-a) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [neg_le_abs a])
    calc |a| * Real.exp (-a) / 2
      _ ≤ R * Real.exp R / 2 := div_le_div_of_nonneg_right
          (mul_le_mul ha hexp (Real.exp_pos _).le hR) (by norm_num)
      _ = R / 2 * Real.exp R := by ring
  have htsum_le : |∑' m : ℕ, kacTerm a x m| ≤ (1 + R / 2) * Real.exp (R ^ 2 / 4 * 2) := by
    rw [← hsum_val]
    calc |∑' m : ℕ, kacTerm a x m|
      _ = ‖∑' m : ℕ, kacTerm a x m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖kacTerm a x m‖ := norm_tsum_le_tsum_norm (summable_kacTerm a x).norm
      _ ≤ ∑' m : ℕ, (1 + R / 2) * ((R ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) := by
          refine (summable_kacTerm a x).norm.tsum_le_tsum (fun m ↦ ?_) hsum_bd
          convert norm_kacTerm_le ha hx m using 1; norm_num
  rw [kacUnitKernel_eq_tsum_kacTerm, abs_mul]
  exact mul_le_mul hpre htsum_le (abs_nonneg _) (by positivity)

private lemma hasSum_kacUnitKernel_terms (a : ℝ) :
    HasSum
      (fun m : ℕ ↦ (a * Real.exp (-a) / 2) *
        (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m))
      (1 - Real.exp (-a)) := by
  have htsum : ∑' m : ℕ, (a * Real.exp (-a) / 2) *
      (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m) = 1 - Real.exp (-a) := by
    have hhas : HasSum
        (fun m : ℕ ↦ ∫ x in (-1 : ℝ)..1, kacTerm a x m)
        (∫ x in (-1 : ℝ)..1, ∑' m : ℕ, kacTerm a x m) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun m _ ↦ (1 + |a| / 2) * ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)))
        (fun m ↦ (by dsimp only [kacTerm, kacCoeff]; fun_prop :
          Continuous fun x ↦ kacTerm a x m).aestronglyMeasurable)
        (fun m ↦ Eventually.of_forall fun x hx ↦ by
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
          have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
          convert norm_kacTerm_le le_rfl hx1 m using 1; norm_num)
        (Eventually.of_forall fun _ _ ↦ summable_exp_bound (1 + |a| / 2) (|a| ^ 2 / 4 * 2))
        intervalIntegrable_const
        (Eventually.of_forall fun x _ ↦ (summable_kacTerm a x).hasSum)
    have hkern : (fun x ↦ kacUnitKernel a x) =
        fun x ↦ (a * Real.exp (-a) / 2) * ∑' m : ℕ, kacTerm a x m :=
      funext (kacUnitKernel_eq_tsum_kacTerm a)
    have hint := integral_kacUnitKernel a
    rw [hkern, intervalIntegral.integral_const_mul,
      ← (hhas.mul_left (a * Real.exp (-a) / 2)).tsum_eq] at hint
    have heq : (fun m : ℕ ↦ (a * Real.exp (-a) / 2) * ∫ x in (-1 : ℝ)..1, kacTerm a x m) =
        fun m : ℕ ↦ (a * Real.exp (-a) / 2) *
          (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m) := by
      ext m; congr 1; exact intervalIntegral.integral_const_mul (kacCoeff a m) _
    rwa [← heq]
  have hsum : Summable (fun m : ℕ ↦ (a * Real.exp (-a) / 2) *
      (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m)) := by
    refine .of_norm_bounded
      (summable_exp_bound (|a * Real.exp (-a) / 2| * (2 * (1 + |a| / 2))) (|a| ^ 2 / 4 * 2))
      fun m ↦ ?_
    rw [norm_mul, ← intervalIntegral.integral_const_mul]
    have hbd : ‖∫ x in (-1 : ℝ)..1, kacCoeff a m * (1 - x ^ 2) ^ m‖ ≤
        2 * ((1 + |a| / 2) * ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ))) := by
      have h1 : ∀ x ∈ uIoc (-1 : ℝ) 1,
          ‖kacTerm a x m‖ ≤ (1 + |a| / 2) * ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) :=
        fun x hx ↦ by
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
          convert norm_kacTerm_le le_rfl (abs_le.mpr ⟨hx.1.le, hx.2⟩) m using 1; norm_num
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const h1
      simp only [kacTerm, sub_neg_eq_add, one_add_one_eq_two,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
      linarith
    calc ‖a * Real.exp (-a) / 2‖ * ‖∫ x in (-1 : ℝ)..1, kacCoeff a m * (1 - x ^ 2) ^ m‖
      _ ≤ |a * Real.exp (-a) / 2| *
            (2 * ((1 + |a| / 2) * ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ = |a * Real.exp (-a) / 2| * (2 * (1 + |a| / 2)) *
            ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) := by ring
  exact htsum ▸ hsum.hasSum

/-! ### 2. Characteristic Function Continuity, Bounds, and Symmetry -/

/-- Bridge identifying the Fourier integral of `kacTelegraphLaw η ν τ` with Mathlib's `charFun`.
-/
theorem charFun_kacTelegraphLaw_eq (η ν ξ : ℝ) (τ : ℝ≥0) :
    charFun (kacTelegraphLaw η ν τ) ξ =
      ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ) := by
  rw [charFun_apply_real]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  ring_nf

/-- Unit upper bound $\bigl\lVert \int \mathrm{e}^{i\xi z}\,\mathrm{d}P_\tau(z) \bigr\rVert \le 1$.
-/
theorem norm_kacCharFun_le_one {η : ℝ} (hη : 0 ≤ η) (ν ξ : ℝ) (τ : ℝ≥0) :
    ‖∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ)‖ ≤ 1 := by
  have hprob : IsProbabilityMeasure (kacTelegraphLaw η ν τ) :=
    isProbabilityMeasure_kacTelegraphLaw hη ν τ
  rw [← charFun_kacTelegraphLaw_eq]
  exact norm_charFun_le_one ξ

/-- Vanishing of the imaginary part of the characteristic function of `kacTelegraphLaw`. -/
theorem im_kacCharFun_eq_zero (η ν ξ : ℝ) (τ : ℝ≥0) :
    (∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ)).im = 0 := by
  have hconj :
      starRingEnd ℂ (∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))
          ∂(kacTelegraphLaw η ν τ)) =
        ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ) := by
    rw [← integral_conj]
    have hpt : (fun z : ℝ ↦
        starRingEnd ℂ (Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))) =
        fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * ((-z : ℝ) : ℂ)) := by
      ext z
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    have haesm : AEStronglyMeasurable
        (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))
        ((kacTelegraphLaw η ν τ).map Neg.neg) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [hpt]
    calc ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * ((-z : ℝ) : ℂ)) ∂(kacTelegraphLaw η ν τ)
      _ = ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))
            ∂((kacTelegraphLaw η ν τ).map Neg.neg) :=
          (integral_map measurable_neg.aemeasurable haesm).symm
      _ = ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ) := by
          rw [kacTelegraphLaw_map_neg]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Continuity of $\tau \mapsto \int \mathrm{e}^{i\xi z}\,\mathrm{d}(\mathrm{kacTelegraphLaw}\;
\eta\;\nu\;\tau)(z)$ on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_kacCharFun {η : ℝ} (hη : 0 ≤ η) (ν ξ : ℝ) :
    Continuous (fun τ : ℝ≥0 ↦
      ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ)) := by
  have heq : (fun τ : ℝ≥0 ↦
      ∫ z : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) ∂(kacTelegraphLaw η ν τ)) =
      fun τ : ℝ≥0 ↦
        ((Real.exp (-(η * (τ : ℝ) / 2)) / 2 : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * (-1) : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * 1 : ℝ) : ℂ))) +
        ∫ x in (-1 : ℝ)..1,
          (kacUnitKernel (η * (τ : ℝ) / 2) x : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ)) := by
    ext τ
    rw [kacTelegraphLaw_def, integral_map (by fun_prop) (by fun_prop),
      integral_kacUnitLaw (by positivity)
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ)))]
    simp only [Complex.real_smul]
  rw [heq]
  refine Continuous.add (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro τ₀
  let R : ℝ := η * ((τ₀ : ℝ) + 1) / 2 + 1
  let C : ℝ := (R / 2 * Real.exp R) * ((1 + R / 2) * Real.exp (R ^ 2 / 4 * 2))
  have hF_meas : ∀ τ : ℝ≥0, AEStronglyMeasurable
      (fun x : ℝ ↦ (kacUnitKernel (η * (τ : ℝ) / 2) x : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ)))
      (volume.restrict (uIoc (-1) 1)) := fun τ ↦
    (Continuous.aestronglyMeasurable
      ((Complex.continuous_ofReal.comp (continuous_kacUnitKernel _)).mul (by fun_prop))).restrict
  have hbound : ∀ᶠ (τ : ℝ≥0) in 𝓝 τ₀, ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ‖(kacUnitKernel (η * (τ : ℝ) / 2) x : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ))‖ ≤ C := by
    have hnhd : Iio (τ₀ + 1) ∈ 𝓝 τ₀ := Iio_mem_nhds (lt_add_one τ₀)
    filter_upwards [hnhd] with (τ : ℝ≥0) (hτ : τ < τ₀ + 1)
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have ha_nn : 0 ≤ η * (τ : ℝ) / 2 := mul_nonneg (mul_nonneg hη τ.coe_nonneg) (by norm_num)
    have ha_le : |η * (τ : ℝ) / 2| ≤ R := by
      have hτR : (τ : ℝ) ≤ (τ₀ : ℝ) + 1 := by exact_mod_cast hτ.le
      rw [abs_of_nonneg ha_nn]
      dsimp only [R]; nlinarith
    have hexp_norm :
        ‖Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ))‖ = 1 := by
      have heq' : Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ) =
          (((ξ * (Real.sqrt ν * (τ : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [heq', Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_kacUnitKernel_le ha_le hx1
  have hlim : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      Tendsto (fun τ : ℝ≥0 ↦
        (kacUnitKernel (η * (τ : ℝ) / 2) x : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ : ℝ) * x : ℝ) : ℂ)))
        (𝓝 τ₀)
        (𝓝 ((kacUnitKernel (η * (τ₀ : ℝ) / 2) x : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((Real.sqrt ν * (τ₀ : ℝ) * x : ℝ) : ℂ)))) := by
    refine Eventually.of_forall fun x _ ↦ ?_
    have hkcont : Continuous (fun τ : ℝ≥0 ↦ (kacUnitKernel (η * (τ : ℝ) / 2) x : ℂ)) :=
      Complex.continuous_ofReal.comp <|
        continuous_kacUnitKernel_prod.comp
          (((continuous_const.mul continuous_subtype_val).div_const 2).prodMk continuous_const)
    exact (hkcont.mul (by fun_prop)).continuousAt.tendsto
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall hF_meas) hbound intervalIntegrable_const hlim

/-! ### 3. Laplace Transform of the Goldstein–Kac Characteristic Function -/

private lemma hasSum_choose_mul_pow_mul_pow {x y : ℝ} (hxy : |x| + |y| < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (Nat.choose (p.1 + p.2) p.1 : ℝ) * x ^ p.1 * y ^ p.2)
      (1 - (x + y))⁻¹ := by
  let eqv := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  let g : ℕ × ℕ → ℝ := fun p ↦ (Nat.choose (p.1 + p.2) p.1 : ℝ) * x ^ p.1 * y ^ p.2
  have hnonneg_sum :
      Summable (fun s : Σ n : ℕ, Finset.antidiagonal n ↦
        (Nat.choose (s.2.1.1 + s.2.1.2) s.2.1.1 : ℝ) * |x| ^ s.2.1.1 * |y| ^ s.2.1.2) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    have hfib : ∀ n : ℕ,
        (∑' kl : Finset.antidiagonal n,
          (Nat.choose (kl.1.1 + kl.1.2) kl.1.1 : ℝ) * |x| ^ kl.1.1 * |y| ^ kl.1.2) =
          (|x| + |y|) ^ n := by
      intro n
      rw [tsum_fintype]
      have hbin := add_pow |x| |y| n
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ |x| ^ a * |y| ^ b *
        (Nat.choose n a : ℝ)), ← Finset.sum_coe_sort (Finset.antidiagonal n)] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      have hkl := Finset.mem_antidiagonal.mp kl.2
      rw [hkl]; ring
    simp_rw [hfib]
    exact summable_geometric_of_lt_one (by positivity) hxy
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) := by
    rw [← eqv.summable_iff]
    refine hnonneg_sum.congr fun ⟨n, kl⟩ ↦ ?_
    simp only [g, Function.comp_def, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    rfl
  have hsum : Summable g := hnorm_sum.of_norm
  have hval : ∑' p : ℕ × ℕ, g p = (1 - (x + y))⁻¹ := by
    have hsig := (eqv.summable_iff.mpr hsum).tsum_sigma' (fun n ↦ (hasSum_fintype _).summable)
    have hfib : ∀ n : ℕ,
        (∑' kl : Finset.antidiagonal n, g (eqv ⟨n, kl⟩)) = (x + y) ^ n := by
      intro n
      rw [tsum_fintype]
      have hbin := add_pow x y n
      rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ x ^ a * y ^ b *
        (Nat.choose n a : ℝ)), ← Finset.sum_coe_sort (Finset.antidiagonal n)] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun kl _ ↦ ?_
      have hkl := Finset.mem_antidiagonal.mp kl.2
      change (Nat.choose (kl.1.1 + kl.1.2) kl.1.1 : ℝ) * x ^ kl.1.1 * y ^ kl.1.2 = _
      rw [hkl]; ring
    rw [← eqv.tsum_eq g]
    change ∑' (p : Σ n : ℕ, Finset.antidiagonal n), (g ∘ eqv) p = _
    rw [hsig]
    simp_rw [Function.comp_apply, hfib]
    exact tsum_geometric_of_abs_lt_one ((abs_add_le x y).trans_lt hxy)
  exact hval ▸ hsum.hasSum

private lemma integral_exp_neg_mul_pow_Ioi {w : ℝ} (hw : 0 < w) (N : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-w * τ) * τ ^ N) (Ioi 0) volume ∧
      ∫ τ in Ioi (0 : ℝ), Real.exp (-w * τ) * τ ^ N = (N.factorial : ℝ) / w ^ (N + 1) := by
  have hq : (-1 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hint : IntegrableOn (fun τ : ℝ ↦ τ ^ (N : ℝ) * Real.exp (-w * τ ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hq zero_lt_one hw
  have heq : EqOn (fun τ : ℝ ↦ τ ^ (N : ℝ) * Real.exp (-w * τ ^ (1 : ℝ)))
      (fun τ : ℝ ↦ Real.exp (-w * τ) * τ ^ N) (Ioi 0) := by
    intro τ _; dsimp only; rw [Real.rpow_natCast, Real.rpow_one, mul_comm]
  refine ⟨hint.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hq hw]
  simp only [div_one, mul_one]
  rw [show -((N : ℝ) + 1) = -((N + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hw.le, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, inv_mul_eq_div]

private lemma real_cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.mpr (le_abs_self y)
  have h2 : Real.exp (-y) ≤ Real.exp |y| := Real.exp_le_exp.mpr (neg_le_abs y)
  linarith

private lemma integral_exp_neg_mul_cos_Ioi {w c : ℝ} (hwc : |c| < w) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-w * τ) * Real.cos (c * τ) =
      ∑' j : ℕ, (1 / w) * (-(c ^ 2 / w ^ 2)) ^ j := by
  have hw : 0 < w := (abs_nonneg c).trans_lt hwc
  have hdom : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(w - |c|) * τ)) (Ioi 0) volume := by
    simpa [pow_zero, mul_one] using (integral_exp_neg_mul_pow_Ioi (sub_pos.mpr hwc) 0).1
  have hbound_int : IntegrableOn
      (fun τ : ℝ ↦ ∑' j : ℕ, Real.exp (-w * τ) * ((|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)))
      (Ioi 0) volume := by
    refine hdom.mono' ?_ ?_
    · have heq : (fun τ : ℝ ↦ ∑' j : ℕ, Real.exp (-w * τ) *
          ((|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ))) =
          fun τ ↦ Real.exp (-w * τ) * Real.cosh (|c| * τ) := by
        ext τ; rw [tsum_mul_left, Real.cosh_eq_tsum]
      rw [heq]
      exact (by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-w * τ) * Real.cosh (|c| * τ)).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hcosh : ∑' j : ℕ, Real.exp (-w * τ) * ((|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
          Real.exp (-w * τ) * Real.cosh (|c| * τ) := by
        rw [tsum_mul_left, Real.cosh_eq_tsum]
      rw [hcosh, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
      calc Real.exp (-w * τ) * Real.cosh (|c| * τ)
        _ ≤ Real.exp (-w * τ) * Real.exp |(|c| * τ)| :=
            mul_le_mul_of_nonneg_left (real_cosh_le_exp_abs _) (Real.exp_pos _).le
        _ = Real.exp (-(w - |c|) * τ) := by
            rw [abs_of_nonneg (mul_nonneg (abs_nonneg c) hτ.le), ← Real.exp_add]
            congr 1; ring
  have hhas : HasSum
      (fun j : ℕ ↦ ∫ τ in Ioi (0 : ℝ),
        Real.exp (-w * τ) * ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)))
      (∫ τ in Ioi (0 : ℝ), Real.exp (-w * τ) * Real.cos (c * τ)) := by
    refine hasSum_integral_of_dominated_convergence
      (bound := fun j τ ↦ Real.exp (-w * τ) * ((|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)))
      (fun j ↦ (by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-w * τ) * ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)))
        |>.aestronglyMeasurable.restrict)
      (fun j ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul,
          abs_of_pos hτ, abs_of_nonneg (Nat.cast_nonneg ((2 * j).factorial) : (0 : ℝ) ≤ _)])
      (Eventually.of_forall fun τ ↦ (Real.hasSum_cosh (|c| * τ)).summable.mul_left _)
      hbound_int
      (Eventually.of_forall fun τ ↦ by
        simpa [Real.cos_eq_tsum] using (Real.hasSum_cos (c * τ)).mul_left (Real.exp (-w * τ)))
  rw [← hhas.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hterm_eq : (fun τ : ℝ ↦
      Real.exp (-w * τ) * ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ))) =
      fun τ : ℝ ↦ ((-1 : ℝ) ^ j * c ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        (Real.exp (-w * τ) * τ ^ (2 * j)) := by
    ext τ; rw [mul_pow]; ring
  rw [hterm_eq, integral_const_mul, (integral_exp_neg_mul_pow_Ioi hw (2 * j)).2]
  have hf : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw_ne : w ≠ 0 := hw.ne'
  rw [neg_eq_neg_one_mul (c ^ 2 / w ^ 2), mul_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ']
  field_simp

private lemma continuous_integral_kacUnitKernel_mul_cos (b c : ℝ) :
    Continuous (fun τ : ℝ ↦
      ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  let R : ℝ := |b| * (|τ₀| + 1) + 1
  let C : ℝ := (R / 2 * Real.exp R) * ((1 + R / 2) * Real.exp (R ^ 2 / 4 * 2))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun τ ↦
      (Continuous.aestronglyMeasurable ((continuous_kacUnitKernel _).mul (by fun_prop))).restrict)
    ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1)]
      with τ hτ
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hτR : |b * τ| ≤ R := by
      have hτ_abs : |τ| ≤ |τ₀| + 1 := abs_le.mpr
        ⟨by linarith [hτ.1, neg_le_abs τ₀], by linarith [hτ.2, le_abs_self τ₀]⟩
      rw [abs_mul]; dsimp only [R]; nlinarith [abs_nonneg b]
    rw [Real.norm_eq_abs, abs_mul]
    calc |kacUnitKernel (b * τ) x| * |Real.cos (c * τ * x)|
      _ ≤ C * 1 := mul_le_mul (abs_kacUnitKernel_le hτR hx1) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by positivity)
      _ = C := mul_one C
  · refine Eventually.of_forall fun x _ ↦ ?_
    have hkcont : Continuous (fun τ : ℝ ↦ kacUnitKernel (b * τ) x) :=
      continuous_kacUnitKernel_prod.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const)
    exact (hkcont.mul (by fun_prop)).continuousAt.tendsto

private lemma integral_exp_neg_mul_kacUnitKernel_cos {u b c : ℝ}
    (hb : 0 < b) (hcu : |c| < u) :
    let w : ℝ := u + b
    let F : ℕ × ℕ → ℝ → ℝ := fun p τ ↦
      Real.exp (-w * τ) * (b * τ / 2) *
        ((-1) ^ p.2 * (c * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)) *
        kacCoeff (b * τ) p.1 * ∫ x in (-1 : ℝ)..1, x ^ (2 * p.2) * (1 - x ^ 2) ^ p.1
    ∫ τ in Ioi (0 : ℝ), Real.exp (-u * τ) *
        ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x) =
      ∑' p : ℕ × ℕ, ∫ τ in Ioi (0 : ℝ), F p τ := by
  intro w F
  let I : ℕ → ℝ := fun m ↦ ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m
  have hI_nn : ∀ m : ℕ, 0 ≤ I m := fun m ↦
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      pow_nonneg
        (sub_nonneg.mpr (by rw [← sq_abs x]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))) m
  have hK_le : ∀ j m : ℕ,
      0 ≤ ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m ∧
        ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m ≤ I m := by
    intro j m
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * j) * (1 - x ^ 2) ^ m) volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * j) * (1 - x ^ 2) ^ m).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ m) volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ m).intervalIntegrable _ _
    refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_,
      intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun x hx ↦ ?_⟩
    · have hxsq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
      rw [pow_mul]
      exact mul_nonneg (pow_nonneg (sq_nonneg x) j) (pow_nonneg (sub_nonneg.mpr hxsq) m)
    · have hxsq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
      calc x ^ (2 * j) * (1 - x ^ 2) ^ m
        _ = (x ^ 2) ^ j * (1 - x ^ 2) ^ m := by rw [pow_mul]
        _ ≤ 1 * (1 - x ^ 2) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg x) hxsq)
              (pow_nonneg (sub_nonneg.mpr hxsq) m)
        _ = (1 - x ^ 2) ^ m := one_mul _
  let bound : ℕ × ℕ → ℝ → ℝ := fun p τ ↦
    (Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) * (kacCoeff (b * τ) p.1 * I p.1)) *
      ((|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ))
  have hbound_sum_eq : ∀ τ : ℝ, 0 < τ →
      Summable (fun p : ℕ × ℕ ↦ bound p τ) ∧
        ∑' p : ℕ × ℕ, bound p τ =
          Real.exp (-u * τ) * (1 - Real.exp (-(b * τ))) * Real.cosh (|c| * τ) := by
    intro τ hτ
    have hg₁ : HasSum
        (fun m : ℕ ↦ Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) *
          (kacCoeff (b * τ) m * I m))
        (Real.exp (-u * τ) * (1 - Real.exp (-(b * τ)))) := by
      simpa only [mul_assoc] using (hasSum_kacUnitKernel_terms (b * τ)).mul_left (Real.exp (-u * τ))
    have hg₁_nn : ∀ m : ℕ, 0 ≤ Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) *
        (kacCoeff (b * τ) m * I m) := fun m ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
        (mul_nonneg (by dsimp only [kacCoeff]; positivity) (hI_nn m))
    have hg₂ : HasSum (fun j : ℕ ↦ (|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ))
        (Real.cosh (|c| * τ)) := Real.hasSum_cosh (|c| * τ)
    have hn₁ : Summable (fun m : ℕ ↦ ‖Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) *
        (kacCoeff (b * τ) m * I m)‖) :=
      hg₁.summable.congr fun m ↦ (Real.norm_of_nonneg (hg₁_nn m)).symm
    have hn₂ : Summable (fun j : ℕ ↦ ‖(|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)‖) :=
      hg₂.summable.congr fun j ↦ (Real.norm_of_nonneg (by positivity)).symm
    refine ⟨summable_mul_of_summable_norm hn₁ hn₂, ?_⟩
    rw [← tsum_mul_tsum_of_summable_norm hn₁ hn₂, hg₁.tsum_eq, hg₂.tsum_eq]
  have hbound_int : IntegrableOn (fun τ : ℝ ↦ ∑' p : ℕ × ℕ, bound p τ) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(u - |c|) * τ)) (Ioi 0) volume := by
      simpa [pow_zero, mul_one] using (integral_exp_neg_mul_pow_Ioi (sub_pos.mpr hcu) 0).1
    refine hdom.mono' ?_ ?_
    · refine ((by fun_prop : Continuous fun τ : ℝ ↦
          Real.exp (-u * τ) * (1 - Real.exp (-(b * τ))) *
            Real.cosh (|c| * τ)).aestronglyMeasurable.restrict).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      exact (hbound_sum_eq τ hτ).2.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [(hbound_sum_eq τ hτ).2]
      have h1 : 0 ≤ 1 - Real.exp (-(b * τ)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have h2 : 1 - Real.exp (-(b * τ)) ≤ 1 := by linarith [Real.exp_pos (-(b * τ))]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le h1) (Real.cosh_pos _).le)]
      calc Real.exp (-u * τ) * (1 - Real.exp (-(b * τ))) * Real.cosh (|c| * τ)
        _ ≤ Real.exp (-u * τ) * 1 * Real.exp |(|c| * τ)| :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
              (real_cosh_le_exp_abs _) (Real.cosh_pos _).le
              (mul_nonneg (Real.exp_pos _).le zero_le_one)
        _ = Real.exp (-(u - |c|) * τ) := by
            rw [mul_one, abs_of_nonneg (mul_nonneg (abs_nonneg c) hτ.le), ← Real.exp_add]
            congr 1; ring
  have hlim_τ : ∀ τ : ℝ, 0 < τ →
      HasSum (fun p : ℕ × ℕ ↦ F p τ)
        (Real.exp (-u * τ) *
          ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) := by
    intro τ hτ
    have ha_nn : 0 ≤ b * τ := by positivity
    let g₁ : ℕ → ℝ → ℝ := fun m x ↦ kacTerm (b * τ) x m
    let g₂ : ℕ → ℝ → ℝ := fun j x ↦
      (-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ) * x ^ (2 * j)
    let M₁ : ℕ → ℝ := fun m ↦ (1 + (b * τ) / 2) * (((b * τ) ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ))
    let M₂ : ℕ → ℝ := fun j ↦ (|c| * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)
    have hM₁ : Summable (fun m ↦ ‖M₁ m‖) :=
      (summable_exp_bound (1 + b * τ / 2) ((b * τ) ^ 2 / 4 * 2)).congr fun m ↦
        (Real.norm_of_nonneg (by positivity)).symm
    have hM₂ : Summable (fun j ↦ ‖M₂ j‖) :=
      (Real.hasSum_cosh (|c| * τ)).summable.congr fun j ↦ (Real.norm_of_nonneg (by positivity)).symm
    have hhas_x : HasSum
        (fun p : ℕ × ℕ ↦ ∫ x in (-1 : ℝ)..1, g₁ p.1 x * g₂ p.2 x)
        (∫ x in (-1 : ℝ)..1, (∑' m : ℕ, kacTerm (b * τ) x m) * Real.cos (c * τ * x)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (bound := fun p _ ↦ M₁ p.1 * M₂ p.2)
        (fun p ↦ (by dsimp only [g₁, g₂, kacTerm, kacCoeff]; fun_prop :
          Continuous fun x ↦ g₁ p.1 x * g₂ p.2 x).aestronglyMeasurable)
        (fun p ↦ Eventually.of_forall fun x hx ↦ ?_)
        (Eventually.of_forall fun _ _ ↦ summable_mul_of_summable_norm hM₁ hM₂)
        intervalIntegrable_const
        (Eventually.of_forall fun x _ ↦ ?_)
      · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
        have hg₁_bd : ‖g₁ p.1 x‖ ≤ M₁ p.1 := by
          dsimp only [g₁, M₁]
          convert norm_kacTerm_le (by rw [abs_of_nonneg ha_nn]) hx1 p.1 using 1; norm_num
        have hg₂_bd : ‖g₂ p.2 x‖ ≤ M₂ p.2 := by
          dsimp only [g₂, M₂]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, abs_pow, abs_mul, abs_of_pos hτ,
            abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((2 * p.2).factorial : ℝ)), abs_pow]
          calc (|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ) * |x| ^ (2 * p.2)
            _ ≤ (|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx1) (by positivity)
            _ = (|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ) := mul_one _
        rw [norm_mul]
        exact mul_le_mul hg₁_bd hg₂_bd (norm_nonneg _) (by positivity)
      · have hs1 : HasSum (fun m ↦ g₁ m x) (∑' m : ℕ, kacTerm (b * τ) x m) :=
          (summable_kacTerm (b * τ) x).hasSum
        have hs2 : HasSum (fun j ↦ g₂ j x) (Real.cos (c * τ * x)) := by
          convert Real.hasSum_cos (c * τ * x) using 1
          ext j; dsimp only [g₂]; rw [mul_pow, mul_pow]; ring
        have hsn1 : Summable (fun m ↦ ‖g₁ m x‖) := (summable_kacTerm (b * τ) x).norm
        have hsn2 : Summable (fun j ↦ ‖g₂ j x‖) := by
          refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
            (Real.hasSum_cosh (|c| * τ * |x|)).summable
          dsimp only [g₂]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_pow, abs_mul, abs_of_pos hτ,
            abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((2 * j).factorial : ℝ)), abs_pow]
          rw [mul_pow, mul_pow, mul_pow]; ring_nf; rfl
        exact hs1.mul hs2 (summable_mul_of_summable_norm hsn1 hsn2)
    have hpre_eq : Real.exp (-u * τ) *
        ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x) =
        (Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2)) *
          ∫ x in (-1 : ℝ)..1, (∑' m : ℕ, kacTerm (b * τ) x m) * Real.cos (c * τ * x) := by
      have hfn : (fun x ↦ kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) =
          fun x ↦ (b * τ * Real.exp (-(b * τ)) / 2) *
            ((∑' m : ℕ, kacTerm (b * τ) x m) * Real.cos (c * τ * x)) := by
        ext x; rw [kacUnitKernel_eq_tsum_kacTerm]; ring
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    rw [hpre_eq]
    convert hhas_x.mul_left (Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2)) using 1
    ext p
    have hfn_p : (fun x ↦ g₁ p.1 x * g₂ p.2 x) =
        fun x ↦ (kacCoeff (b * τ) p.1 * ((-1) ^ p.2 * (c * τ) ^ (2 * p.2) /
          ((2 * p.2).factorial : ℝ))) * (x ^ (2 * p.2) * (1 - x ^ 2) ^ p.1) := by
      ext x; dsimp only [g₁, g₂, kacTerm]; ring
    rw [hfn_p, intervalIntegral.integral_const_mul]
    dsimp only [F]
    rw [show Real.exp (-w * τ) = Real.exp (-u * τ) * Real.exp (-(b * τ)) by
      rw [← Real.exp_add]; congr 1; dsimp only [w]; ring]
    ring
  have hhas_τ : HasSum (fun p : ℕ × ℕ ↦ ∫ τ in Ioi (0 : ℝ), F p τ)
      (∫ τ in Ioi (0 : ℝ), Real.exp (-u * τ) *
        ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun p ↦ (by dsimp only [F, kacCoeff]; fun_prop :
        Continuous fun τ ↦ F p τ).aestronglyMeasurable.restrict)
      (fun p ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        have hkc_nn : 0 ≤ kacCoeff (b * τ) p.1 := by dsimp only [kacCoeff]; positivity
        dsimp only [F, bound]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < b * τ / 2),
          abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul,
          abs_of_pos hτ,
          abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((2 * p.2).factorial : ℝ)),
          abs_of_nonneg hkc_nn, abs_of_nonneg (hK_le p.2 p.1).1,
          show Real.exp (-w * τ) = Real.exp (-u * τ) * Real.exp (-(b * τ)) by
            rw [← Real.exp_add]; congr 1; dsimp only [w]; ring]
        calc Real.exp (-u * τ) * Real.exp (-(b * τ)) * (b * τ / 2) *
              ((|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)) *
              kacCoeff (b * τ) p.1 * ∫ x in (-1 : ℝ)..1, x ^ (2 * p.2) * (1 - x ^ 2) ^ p.1
          _ = (Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) *
                (kacCoeff (b * τ) p.1 *
                  ∫ x in (-1 : ℝ)..1, x ^ (2 * p.2) * (1 - x ^ 2) ^ p.1)) *
                ((|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)) := by ring
          _ ≤ (Real.exp (-u * τ) * (b * τ * Real.exp (-(b * τ)) / 2) *
                (kacCoeff (b * τ) p.1 * I p.1)) *
                ((|c| * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_le p.2 p.1).2 hkc_nn)
                  (by positivity)) (by positivity))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact (hbound_sum_eq τ hτ).1)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact hlim_τ τ hτ)
  exact hhas_τ.tsum_eq.symm

private lemma laplace_kacTerm_eval {w b c : ℝ} (hw : 0 < w) (m j : ℕ) :
    ∫ τ in Ioi (0 : ℝ),
      Real.exp (-w * τ) * (b * τ / 2) *
        ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        kacCoeff (b * τ) m * ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m =
      (b / w ^ 2) * ((Nat.choose (m + j) m : ℝ) * (b ^ 2 / w ^ 2) ^ m * (-(c ^ 2 / w ^ 2)) ^ j) +
        (1 / w) * ((Nat.choose (m + 1 + j) (m + 1) : ℝ) * (b ^ 2 / w ^ 2) ^ (m + 1) *
          (-(c ^ 2 / w ^ 2)) ^ j) := by
  let K : ℝ := ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m
  let C₁ : ℝ := (b / 2) * ((-1) ^ j * c ^ (2 * j) / ((2 * j).factorial : ℝ)) *
    ((b ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2)) * K
  let C₂ : ℝ := (b ^ 2 / 4) * ((-1) ^ j * c ^ (2 * j) / ((2 * j).factorial : ℝ)) *
    ((b ^ 2 / 4) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))) * K
  have hsplit : (fun τ : ℝ ↦
      Real.exp (-w * τ) * (b * τ / 2) *
        ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        kacCoeff (b * τ) m * K) =
      fun τ : ℝ ↦ C₁ * (Real.exp (-w * τ) * τ ^ (2 * m + 2 * j + 1)) +
        C₂ * (Real.exp (-w * τ) * τ ^ (2 * m + 2 * j + 2)) := by
    ext τ
    dsimp only [C₁, C₂, K, kacCoeff]
    rw [mul_pow c τ (2 * j), show (b * τ) ^ 2 / 4 = (b ^ 2 / 4) * τ ^ 2 by ring,
      mul_pow, ← pow_mul τ 2 m]
    have hpow1 : τ * τ ^ (2 * j) * τ ^ (2 * m) = τ ^ (2 * m + 2 * j + 1) := by
      rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
    have hpow2 : τ * τ ^ (2 * j) * τ ^ (2 * m) * τ = τ ^ (2 * m + 2 * j + 2) := by
      rw [hpow1, ← pow_succ]
    rw [← hpow1, ← hpow2]
    ring
  rw [show (∫ τ in Ioi (0 : ℝ), Real.exp (-w * τ) * (b * τ / 2) *
      ((-1) ^ j * (c * τ) ^ (2 * j) / ((2 * j).factorial : ℝ)) *
      kacCoeff (b * τ) m * ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m) =
      ∫ τ in Ioi (0 : ℝ), C₁ * (Real.exp (-w * τ) * τ ^ (2 * m + 2 * j + 1)) +
        C₂ * (Real.exp (-w * τ) * τ ^ (2 * m + 2 * j + 2)) from
        setIntegral_congr_fun measurableSet_Ioi (fun τ _ ↦ congrFun hsplit τ),
    integral_add ((integral_exp_neg_mul_pow_Ioi hw (2 * m + 2 * j + 1)).1.const_mul _)
      ((integral_exp_neg_mul_pow_Ioi hw (2 * m + 2 * j + 2)).1.const_mul _),
    integral_const_mul, integral_const_mul,
    (integral_exp_neg_mul_pow_Ioi hw (2 * m + 2 * j + 1)).2,
    (integral_exp_neg_mul_pow_Ioi hw (2 * m + 2 * j + 2)).2]
  have hK_eq : K =
      2 * 4 ^ m * (m.factorial : ℝ) * ((2 * j).factorial : ℝ) * ((m + j).factorial : ℝ) /
        ((j.factorial : ℝ) * ((2 * m + 2 * j + 1).factorial : ℝ)) :=
    integral_pow_mul_one_sub_sq_pow j m
  have hchoose1 : ((m + j).choose m : ℝ) * (m.factorial : ℝ) * (j.factorial : ℝ) =
      ((m + j).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m j)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hchoose2 : ((m + 1 + j).choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ) * (j.factorial : ℝ) =
      ((m + 1 + j).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m + 1) j)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hfac_mj1 : ((m + 1 + j).factorial : ℝ) =
      ((m : ℝ) + (j : ℝ) + 1) * ((m + j).factorial : ℝ) := by
    rw [show m + 1 + j = (m + j) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hfac_2mj2 : ((2 * m + 2 * j + 2).factorial : ℝ) =
      2 * ((m : ℝ) + (j : ℝ) + 1) * ((2 * m + 2 * j + 1).factorial : ℝ) := by
    rw [show 2 * m + 2 * j + 2 = (2 * m + 2 * j + 1) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hw_ne : w ≠ 0 := hw.ne'
  have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfm1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf2j : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j))
  have hfden : ((2 * m + 2 * j + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw2 : w ^ (2 * m + 2 * j + 2) = w ^ 2 * (w ^ 2) ^ m * (w ^ 2) ^ j := by
    rw [← pow_mul w 2 m, ← pow_mul w 2 j, mul_assoc (w ^ 2), ← pow_add, ← pow_add]
    congr 1; omega
  have hw3 : w ^ (2 * m + 2 * j + 3) = w * (w ^ 2) ^ (m + 1) * (w ^ 2) ^ j := by
    rw [← pow_mul w 2 (m + 1), ← pow_mul w 2 j, mul_assoc w, ← pow_add, ← pow_succ']
    congr 1; omega
  have hp1 : C₁ * (((2 * m + 2 * j + 1).factorial : ℝ) / w ^ (2 * m + 2 * j + 2)) =
      (b / w ^ 2) * ((Nat.choose (m + j) m : ℝ) * (b ^ 2 / w ^ 2) ^ m *
        (-(c ^ 2 / w ^ 2)) ^ j) := by
    dsimp only [C₁]
    rw [hK_eq, ← hchoose1, hw2, div_pow (b ^ 2) 4 m, div_pow (b ^ 2) (w ^ 2) m,
      neg_eq_neg_one_mul (c ^ 2 / w ^ 2), mul_pow, div_pow (c ^ 2) (w ^ 2) j,
      ← pow_mul c 2 j]
    field_simp
  have hp2 : C₂ * (((2 * m + 2 * j + 2).factorial : ℝ) / w ^ (2 * m + 2 * j + 3)) =
      (1 / w) * ((Nat.choose (m + 1 + j) (m + 1) : ℝ) * (b ^ 2 / w ^ 2) ^ (m + 1) *
        (-(c ^ 2 / w ^ 2)) ^ j) := by
    have hnum_fac : ((m + j).factorial : ℝ) * ((m : ℝ) + (j : ℝ) + 1) =
        ((m + 1 + j).choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ) * (j.factorial : ℝ) := by
      rw [mul_comm, ← hfac_mj1, ← hchoose2]
    dsimp only [C₂]
    rw [hK_eq, hfac_2mj2, hw3, div_pow (b ^ 2) 4 m, div_pow (b ^ 2) (w ^ 2) (m + 1),
      neg_eq_neg_one_mul (c ^ 2 / w ^ 2), mul_pow, div_pow (c ^ 2) (w ^ 2) j,
      ← pow_mul c 2 j]
    have hrearr :
        (b ^ 2 / 4 * ((-1) ^ j * c ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          ((b ^ 2) ^ m / 4 ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (2 * 4 ^ m * (m.factorial : ℝ) * ((2 * j).factorial : ℝ) * ((m + j).factorial : ℝ) /
            ((j.factorial : ℝ) * ((2 * m + 2 * j + 1).factorial : ℝ)))) *
          (2 * ((m : ℝ) + (j : ℝ) + 1) * ((2 * m + 2 * j + 1).factorial : ℝ) /
            (w * (w ^ 2) ^ (m + 1) * (w ^ 2) ^ j)) =
          (((m + j).factorial : ℝ) * ((m : ℝ) + (j : ℝ) + 1)) *
            (b ^ 2 * (b ^ 2) ^ m * (-1) ^ j * c ^ (2 * j) * 4 * 4 ^ m * (m.factorial : ℝ) *
              ((2 * j).factorial : ℝ) * ((2 * m + 2 * j + 1).factorial : ℝ) /
              (4 * 4 ^ m * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
                ((2 * j).factorial : ℝ) * (j.factorial : ℝ) *
                ((2 * m + 2 * j + 1).factorial : ℝ) * w * (w ^ 2) ^ (m + 1) *
                (w ^ 2) ^ j)) := by
      ring
    rw [hrearr, hnum_fac, pow_succ' (b ^ 2) m]
    field_simp
  rw [hp1, hp2]

private lemma sum_kacLaplace_pieces {w b c : ℝ} (hw : 0 < w)
    (hbcw : |b ^ 2 / w ^ 2| + |-(c ^ 2 / w ^ 2)| < 1) (hden_pos : 0 < w ^ 2 - b ^ 2 + c ^ 2) :
    (∑' j : ℕ, (1 / w) * (-(c ^ 2 / w ^ 2)) ^ j) +
        ∑' p : ℕ × ℕ,
          ((b / w ^ 2) * ((Nat.choose (p.1 + p.2) p.1 : ℝ) * (b ^ 2 / w ^ 2) ^ p.1 *
              (-(c ^ 2 / w ^ 2)) ^ p.2) +
            (1 / w) * ((Nat.choose (p.1 + 1 + p.2) (p.1 + 1) : ℝ) *
              (b ^ 2 / w ^ 2) ^ (p.1 + 1) * (-(c ^ 2 / w ^ 2)) ^ p.2)) =
      (w + b) / (w ^ 2 - b ^ 2 + c ^ 2) := by
  let piece1 : ℕ × ℕ → ℝ := fun p ↦
    (b / w ^ 2) * ((Nat.choose (p.1 + p.2) p.1 : ℝ) * (b ^ 2 / w ^ 2) ^ p.1 *
      (-(c ^ 2 / w ^ 2)) ^ p.2)
  let piece2 : ℕ × ℕ → ℝ := fun p ↦
    (1 / w) * ((Nat.choose (p.1 + 1 + p.2) (p.1 + 1) : ℝ) * (b ^ 2 / w ^ 2) ^ (p.1 + 1) *
      (-(c ^ 2 / w ^ 2)) ^ p.2)
  let full : ℕ × ℕ → ℝ := fun p ↦
    (1 / w) * ((Nat.choose (p.1 + p.2) p.1 : ℝ) * (b ^ 2 / w ^ 2) ^ p.1 *
      (-(c ^ 2 / w ^ 2)) ^ p.2)
  have hsum_base := hasSum_choose_mul_pow_mul_pow hbcw
  have hw_ne : w ≠ 0 := hw.ne'
  have hden_ne : w ^ 2 - b ^ 2 + c ^ 2 ≠ 0 := hden_pos.ne'
  have hden_inv :
      (1 - (b ^ 2 / w ^ 2 + -(c ^ 2 / w ^ 2)))⁻¹ = w ^ 2 / (w ^ 2 - b ^ 2 + c ^ 2) := by
    rw [show (1 - (b ^ 2 / w ^ 2 + -(c ^ 2 / w ^ 2))) = (w ^ 2 - b ^ 2 + c ^ 2) / w ^ 2 by
      field_simp; ring, inv_div]
  have hsum_p1 : HasSum piece1 (b / (w ^ 2 - b ^ 2 + c ^ 2)) := by
    have h := hsum_base.mul_left (b / w ^ 2)
    rwa [hden_inv, show (b / w ^ 2) * (w ^ 2 / (w ^ 2 - b ^ 2 + c ^ 2)) =
      b / (w ^ 2 - b ^ 2 + c ^ 2) by field_simp] at h
  have hsum_full : HasSum full (w / (w ^ 2 - b ^ 2 + c ^ 2)) := by
    have h := hsum_base.mul_left (1 / w)
    rwa [hden_inv, show (1 / w) * (w ^ 2 / (w ^ 2 - b ^ 2 + c ^ 2)) =
      w / (w ^ 2 - b ^ 2 + c ^ 2) by field_simp] at h
  have hsum_p2 : Summable piece2 :=
    (hsum_full.summable.comp_injective (i := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2))
      (fun p q h ↦ by
        dsimp only at h
        exact Prod.ext (Nat.succ.inj (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)).congr
      fun _ ↦ rfl
  have hf_fib : ∀ k : ℕ, Summable (fun j : ℕ ↦ full (k, j)) := fun k ↦
    hsum_full.summable.comp_injective (i := fun j : ℕ ↦ (k, j)) fun _ _ h ↦
      (Prod.ext_iff.mp h).2
  have houter : Summable (fun k : ℕ ↦ ∑' j : ℕ, full (k, j)) :=
    (hsum_full.prod_fiberwise (g := fun k : ℕ ↦ ∑' j : ℕ, full (k, j))
      fun k ↦ (hf_fib k).hasSum).summable
  have hp2_fib : ∀ m : ℕ, Summable (fun j : ℕ ↦ piece2 (m, j)) := fun m ↦
    hsum_p2.comp_injective (i := fun j : ℕ ↦ (m, j)) fun _ _ h ↦
      (Prod.ext_iff.mp h).2
  have hfull0 : (∑' j : ℕ, full (0, j)) = ∑' j : ℕ, (1 / w) * (-(c ^ 2 / w ^ 2)) ^ j := by
    refine tsum_congr fun j ↦ ?_; simp [full]
  have hfullS : (∑' m : ℕ, ∑' j : ℕ, full (m + 1, j)) = ∑' p : ℕ × ℕ, piece2 p := by
    rw [hsum_p2.tsum_prod' hp2_fib]
  have hsplit_full :
      (∑' j : ℕ, (1 / w) * (-(c ^ 2 / w ^ 2)) ^ j) + ∑' p : ℕ × ℕ, piece2 p =
        w / (w ^ 2 - b ^ 2 + c ^ 2) := by
    rw [← hfull0, ← hfullS, ← houter.tsum_eq_zero_add, ← hsum_full.summable.tsum_prod' hf_fib,
      hsum_full.tsum_eq]
  change (∑' j : ℕ, (1 / w) * (-(c ^ 2 / w ^ 2)) ^ j) + ∑' p : ℕ × ℕ, (piece1 p + piece2 p) = _
  rw [hsum_p1.summable.tsum_add hsum_p2, add_left_comm, hsplit_full, hsum_p1.tsum_eq,
    add_comm, ← add_div]

/-- Laplace transform of the characteristic function of `kacTelegraphLaw`:
for $\eta > 0$, $\nu \ge 0$, $u > 0$ with $\nu \xi^2 < u^2$,
$\int_0^\infty \mathrm{e}^{-u\tau} \varphi(\tau, \xi)\,\mathrm{d}\tau
= \frac{u + \eta}{u^2 + \eta u + \nu \xi^2}$. -/
theorem integral_exp_neg_mul_re_kacCharFun {η ν ξ u : ℝ}
    (hη : 0 < η) (hν : 0 ≤ ν) (hu : 0 < u) (hbound : ν * ξ ^ 2 < u ^ 2) :
    ∫ τ in Ioi (0 : ℝ),
        Real.exp (-u * τ) * (∫ z : ℝ, Real.cos (ξ * z) ∂(kacTelegraphLaw η ν τ.toNNReal)) =
      (u + η) / (u ^ 2 + η * u + ν * ξ ^ 2) := by
  let b : ℝ := η / 2
  let c : ℝ := Real.sqrt ν * ξ
  let w : ℝ := u + b
  have hb : 0 < b := by positivity
  have hw : 0 < w := by positivity
  have hc2 : c ^ 2 = ν * ξ ^ 2 := by dsimp only [c]; rw [mul_pow, Real.sq_sqrt hν]
  have hcu : |c| < u := by rw [← abs_of_pos hu, ← sq_lt_sq, hc2]; exact hbound
  have hcw : |c| < w := hcu.trans (lt_add_of_pos_right u hb)
  have hbcw : |b ^ 2 / w ^ 2| + |-(c ^ 2 / w ^ 2)| < 1 := by
    rw [abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity),
      ← add_div, div_lt_one (by positivity), hc2]
    dsimp only [w]; nlinarith [mul_pos hb hu]
  have hlaw_eq : EqOn
      (fun τ : ℝ ↦ Real.exp (-u * τ) *
        (∫ z : ℝ, Real.cos (ξ * z) ∂(kacTelegraphLaw η ν τ.toNNReal)))
      (fun τ : ℝ ↦ Real.exp (-w * τ) * Real.cos (c * τ) +
        Real.exp (-u * τ) *
          ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x))
      (Ioi 0) := by
    intro τ (hτ : 0 < τ)
    dsimp only
    have hcoe : ((τ.toNNReal : ℝ≥0) : ℝ) = τ := Real.coe_toNNReal τ hτ.le
    have ha_nn : 0 ≤ b * τ := by positivity
    rw [kacTelegraphLaw_def, integral_map (by fun_prop) (by fun_prop), hcoe,
      show η * τ / 2 = b * τ by dsimp only [b]; ring]
    rw [integral_kacUnitLaw ha_nn
      (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ξ * (Real.sqrt ν * τ * x)))]
    simp only [smul_eq_mul]
    have hcos_pts : Real.cos (ξ * (Real.sqrt ν * τ * -1)) +
        Real.cos (ξ * (Real.sqrt ν * τ * 1)) = 2 * Real.cos (c * τ) := by
      have h1 : ξ * (Real.sqrt ν * τ * -1) = -(c * τ) := by dsimp only [c]; ring
      have h2 : ξ * (Real.sqrt ν * τ * 1) = c * τ := by dsimp only [c]; ring
      rw [h1, h2, Real.cos_neg]; ring
    have hcos_int : (fun x : ℝ ↦ kacUnitKernel (b * τ) x *
        Real.cos (ξ * (Real.sqrt ν * τ * x))) =
        fun x : ℝ ↦ kacUnitKernel (b * τ) x * Real.cos (c * τ * x) := by
      ext x; congr 2; dsimp only [c]; ring
    rw [hcos_pts, hcos_int, mul_add]
    congr 1
    rw [show Real.exp (-u * τ) * (Real.exp (-(b * τ)) / 2 * (2 * Real.cos (c * τ))) =
      (Real.exp (-u * τ) * Real.exp (-(b * τ))) * Real.cos (c * τ) by ring, ← Real.exp_add]
    congr 2; dsimp only [w]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hlaw_eq]
  have hint_A : IntegrableOn (fun τ : ℝ ↦ Real.exp (-w * τ) * Real.cos (c * τ)) (Ioi 0) := by
    refine (integral_exp_neg_mul_pow_Ioi hw 0).1.mono'
      (by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-w * τ) * Real.cos (c * τ)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [pow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_B : IntegrableOn (fun τ : ℝ ↦ Real.exp (-u * τ) *
      ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) (Ioi 0) := by
    refine (integral_exp_neg_mul_pow_Ioi hu 0).1.mono'
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-u * τ)).mul
        (continuous_integral_kacUnitKernel_mul_cos b c)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hbt_nn : 0 ≤ b * τ := by positivity
    have hker_int : |∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)| ≤ 1 := by
      have hint_ker : IntervalIntegrable
          (fun x : ℝ ↦ kacUnitKernel (b * τ) x * Real.cos (c * τ * x)) volume (-1) 1 :=
        ((continuous_kacUnitKernel _).mul (by fun_prop)).intervalIntegrable _ _
      have hint_abs : IntervalIntegrable (kacUnitKernel (b * τ)) volume (-1) 1 :=
        (continuous_kacUnitKernel _).intervalIntegrable _ _
      calc |∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x * Real.cos (c * τ * x)|
        _ ≤ ∫ x in (-1 : ℝ)..1, ‖kacUnitKernel (b * τ) x * Real.cos (c * τ * x)‖ :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ x in (-1 : ℝ)..1, kacUnitKernel (b * τ) x := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_ker.norm hint_abs ?_
            intro x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kacUnitKernel_nonneg hbt_nn x hx)]
            exact mul_le_of_le_one_right (kacUnitKernel_nonneg hbt_nn x hx) (Real.abs_cos_le_one _)
        _ = 1 - Real.exp (-(b * τ)) := integral_kacUnitKernel (b * τ)
        _ ≤ 1 := by linarith [Real.exp_pos (-(b * τ))]
    rw [pow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hker_int
  rw [integral_add hint_A hint_B, integral_exp_neg_mul_cos_Ioi hcw,
    integral_exp_neg_mul_kacUnitKernel_cos hb hcu]
  have htsum_eq :
      (∑' p : ℕ × ℕ, ∫ τ in Ioi (0 : ℝ),
        Real.exp (-w * τ) * (b * τ / 2) *
          ((-1) ^ p.2 * (c * τ) ^ (2 * p.2) / ((2 * p.2).factorial : ℝ)) *
          kacCoeff (b * τ) p.1 * ∫ x in (-1 : ℝ)..1, x ^ (2 * p.2) * (1 - x ^ 2) ^ p.1) =
        ∑' p : ℕ × ℕ,
          ((b / w ^ 2) * ((Nat.choose (p.1 + p.2) p.1 : ℝ) * (b ^ 2 / w ^ 2) ^ p.1 *
              (-(c ^ 2 / w ^ 2)) ^ p.2) +
            (1 / w) * ((Nat.choose (p.1 + 1 + p.2) (p.1 + 1) : ℝ) *
              (b ^ 2 / w ^ 2) ^ (p.1 + 1) * (-(c ^ 2 / w ^ 2)) ^ p.2)) :=
    tsum_congr fun p ↦ laplace_kacTerm_eval hw p.1 p.2
  dsimp only
  rw [htsum_eq]
  have hden_pos : 0 < w ^ 2 - b ^ 2 + c ^ 2 := by
    dsimp only [w]; rw [hc2]; nlinarith [mul_pos hb hu]
  rw [sum_kacLaplace_pieces hw hbcw hden_pos]
  have hden_eq : w ^ 2 - b ^ 2 + c ^ 2 = u ^ 2 + η * u + ν * ξ ^ 2 := by
    dsimp only [w, b]; rw [hc2]; ring
  have hnum_eq : w + b = u + η := by
    dsimp only [w, b]; ring
  rw [hden_eq, hnum_eq]

end Papers.arxiv_2101_07323
