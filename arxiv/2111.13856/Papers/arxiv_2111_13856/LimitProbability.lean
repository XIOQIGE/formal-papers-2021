module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13856.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2111_13856.LargeRExpansion
import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit Success Probability `P_∞^(𝔮)` and Analytic Continuation

This file formalizes the integral representation (`eq:intrep`), strict monotonicity and `1/2`
threshold (`main.tex:89-100`), `C^∞` regularity of `normSinc²`, and the unique entire analytic
continuation of `P_∞^(𝔮)` (`main.tex:519-532`) from E. D. Davis,
*Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`).

## Main definitions

* `Papers.arxiv_2111_13856.limitSuccessProbEntire`: the entire function on `ℂ` continuing
  `z ↦ ∫_{-z/2}^{z/2} sinc²(x) dx`, satisfying `limitSuccessProbEntire (2^𝔮) = P_∞^(𝔮)`.

## Main results

* `hasDerivAt_normSinc_sq`: derivative of `x ↦ normSinc x ^ 2` everywhere on `ℝ`.
* `two_mul_integral_zero_normSinc_sq_eq`, `integral_normSinc_sq_eq`,
  `limitSuccessProbReal_eq_integral`, `limitSuccessProb_eq_integral`:
  exact evaluation of `∫_{-A}^{A} sinc²(x) dx` (`eq:intrep`, `eq:Pq`).
* `strictMono_limitSuccessProbReal`, `strictMono_limitSuccessProb`,
  `limitSuccessProb_neg_one_lt_half`, `half_lt_limitSuccessProb_zero`,
  `half_lt_limitSuccessProb_iff`: strict monotonicity and the critical threshold
  `P_∞^(-1) < 1/2 < P_∞^(0)` (`main.tex:90, 99-100`).
* `contDiff_normSinc_sq`: `C^∞` regularity of `x ↦ normSinc x ^ 2`.
* `differentiable_limitSuccessProbEntire`, `limitSuccessProbEntire_ofReal`,
  `limitSuccessProbEntire_two_zpow`, `eq_limitSuccessProbEntire_of_eq_two_zpow`: entirety and
  uniqueness via the identity theorem (`main.tex:525-532`).
-/

public section

namespace Papers.arxiv_2111_13856

open MeasureTheory Filter Topology

/-! ### 1. Exact integral identity, monotonicity, and the `1/2` threshold -/

/-- Derivative of `x ↦ normSinc x ^ 2` everywhere on `ℝ`. -/
theorem hasDerivAt_normSinc_sq (A : ℝ) :
    HasDerivAt (fun x : ℝ ↦ normSinc x ^ 2)
      (if A = 0 then 0 else 2 * (Real.sinc (2 * Real.pi * A) - normSinc A ^ 2) / A) A := by
  have hsq : HasDerivAt (fun x : ℝ ↦ normSinc x ^ 2)
      (2 * normSinc A *
        (if A = 0 then 0 else (Real.cos (Real.pi * A) - normSinc A) / A)) A := by
    have h0 := (hasDerivAt_normSinc A).pow 2
    convert h0 using 1
    simp [pow_one]
  by_cases hA : A = 0
  · subst hA
    simpa using hsq
  · simp only [hA, ↓reduceIte] at hsq ⊢
    convert hsq using 1
    have h2piA : 2 * Real.pi * A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hA
    rw [Real.sinc_of_ne_zero h2piA, normSinc_of_ne_zero hA]
    have hsin2 : Real.sin (2 * Real.pi * A) =
        2 * Real.sin (Real.pi * A) * Real.cos (Real.pi * A) := by
      rw [show 2 * Real.pi * A = 2 * (Real.pi * A) by ring, Real.sin_two_mul]
    rw [hsin2]
    field_simp [Real.pi_ne_zero, hA]

/-- Derivative of `A ↦ 2 * A * normSinc A ^ 2` everywhere on `ℝ`. -/
private theorem hasDerivAt_two_mul_normSinc_sq (A : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * x * normSinc x ^ 2)
      (4 * Real.sinc (2 * Real.pi * A) - 2 * normSinc A ^ 2) A := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 A := by
    simpa using (hasDerivAt_id A).const_mul 2
  have h2 := hasDerivAt_normSinc_sq A
  have hmul := h1.mul h2
  by_cases hA : A = 0
  · subst hA
    simp only [mul_zero, add_zero, ↓reduceIte, normSinc_zero, one_pow, mul_one,
      Real.sinc_zero] at hmul ⊢
    convert hmul using 1
    norm_num
  · simp only [hA, ↓reduceIte] at hmul
    convert hmul using 1
    field_simp [hA]
    ring

/-- Derivative of `A ↦ (2 / π) * Si(2πA) - 2A * sinc²(A)` equals `2 * sinc²(A)` on `ℝ`. -/
private theorem hasDerivAt_integral_normSinc_sq_rhs (A : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (2 / Real.pi) * sineIntegral (2 * Real.pi * x) - 2 * x * normSinc x ^ 2)
      (2 * normSinc A ^ 2) A := by
  have hSi : HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * sineIntegral (2 * Real.pi * x))
      ((2 / Real.pi) * (Real.sinc (2 * Real.pi * A) * (2 * Real.pi))) A := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) A := by
      simpa using (hasDerivAt_id A).const_mul (2 * Real.pi)
    exact ((hasDerivAt_sineIntegral (2 * Real.pi * A)).comp A hlin).const_mul (2 / Real.pi)
  have hsub := hSi.sub (hasDerivAt_two_mul_normSinc_sq A)
  convert hsub using 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Half-interval integral of `normSinc x ^ 2` from `0` to `A` (`eq:a0i1`, `eq:intrep`). -/
theorem two_mul_integral_zero_normSinc_sq_eq (A : ℝ) :
    2 * ∫ x in (0 : ℝ)..A, normSinc x ^ 2 =
      (2 / Real.pi) * sineIntegral (2 * Real.pi * A) - 2 * A * normSinc A ^ 2 := by
  have hcont : Continuous (fun x : ℝ ↦ 2 * normSinc x ^ 2) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ (2 / Real.pi) * sineIntegral (2 * Real.pi * x) - 2 * x * normSinc x ^ 2)
    (f' := fun x : ℝ ↦ 2 * normSinc x ^ 2)
    (a := 0) (b := A)
    (fun x _ ↦ hasDerivAt_integral_normSinc_sq_rhs x)
    (hcont.intervalIntegrable 0 A)
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [sineIntegral_zero] using hftc

/-- Exact symmetric integral of `sinc²` (`eq:intrep` = `eq:Pq`, `main.tex:89, 522-532`):
`∫_{-A}^{A} sinc²(x) dx = (2 / π) Si(2πA) - 2A sinc²(A)`. -/
theorem integral_normSinc_sq_eq (A : ℝ) :
    ∫ x in (-A)..A, normSinc x ^ 2 =
      (2 / Real.pi) * sineIntegral (2 * Real.pi * A) - 2 * A * normSinc A ^ 2 := by
  have hcont : Continuous (fun x : ℝ ↦ normSinc x ^ 2) := by fun_prop
  have hsplit : ∫ x in (-A)..A, normSinc x ^ 2 =
      (∫ x in (-A)..(0 : ℝ), normSinc x ^ 2) + ∫ x in (0 : ℝ)..A, normSinc x ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have heven : ∫ x in (-A)..(0 : ℝ), normSinc x ^ 2 = ∫ x in (0 : ℝ)..A, normSinc x ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := A)
      (f := fun x : ℝ ↦ normSinc x ^ 2)
    simp only [neg_zero, normSinc_neg] at hcomp
    exact hcomp.symm
  rw [hsplit, heven, ← two_mul, two_mul_integral_zero_normSinc_sq_eq]

/-- Integral representation of `limitSuccessProbReal` (`eq:intrep`, `main.tex:522-532`). -/
theorem limitSuccessProbReal_eq_integral (q : ℝ) :
    limitSuccessProbReal q =
      ∫ x in (-((2 : ℝ) ^ (q - 1)))..((2 : ℝ) ^ (q - 1)), normSinc x ^ 2 := by
  rw [integral_normSinc_sq_eq, limitSuccessProbReal_eq_sub_normSinc_sq]
  have h2 : 2 * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q - 1) := by simp
    rw [h1, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  have h1 : 2 * Real.pi * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q * Real.pi := by
    calc
      2 * Real.pi * (2 : ℝ) ^ (q - 1) = (2 * (2 : ℝ) ^ (q - 1)) * Real.pi := by ring
      _ = (2 : ℝ) ^ q * Real.pi := by rw [h2]
  rw [h1, h2]

/-- Integral representation of `P_∞^(𝔮)` (`eq:intrep`, `main.tex:522-524`). -/
theorem limitSuccessProb_eq_integral (q : ℤ) :
    limitSuccessProb q =
      ∫ x in (-((2 : ℝ) ^ (q - 1)))..((2 : ℝ) ^ (q - 1)), normSinc x ^ 2 := by
  rw [limitSuccessProb_eq_real, limitSuccessProbReal_eq_integral]
  have h : (2 : ℝ) ^ ((q : ℝ) - 1) = (2 : ℝ) ^ (q - 1) := by
    rw [← Int.cast_one, ← Int.cast_sub, Real.rpow_intCast]
  rw [h]

/-- Closed form of `P_∞^(𝔮)` for `𝔮 ≥ 1` (`eq:asympq` leading term, `main.tex:462`). -/
theorem limitSuccessProb_of_pos {q : ℤ} (hq : 1 ≤ q) :
    limitSuccessProb q = (2 / Real.pi) * sineIntegral ((2 : ℝ) ^ q * Real.pi) := by
  rw [limitSuccessProb_eq_sub_normSinc_sq]
  have hpow : (2 : ℝ) ^ (q - 1) = (((2 : ℕ) ^ (q - 1).toNat : ℕ) : ℤ) := by
    have hnn : 0 ≤ q - 1 := by omega
    rw [← Int.toNat_of_nonneg hnn]
    norm_cast
  have hne : ((((2 : ℕ) ^ (q - 1).toNat : ℕ) : ℤ)) ≠ 0 := by positivity
  rw [hpow, normSinc_int_of_ne_zero hne]
  ring

/-- Closed form of `P_∞^(0)` (`eq:asymp0` leading term, `main.tex:469`). -/
theorem limitSuccessProb_zero :
    limitSuccessProb 0 = (2 / Real.pi) * (sineIntegral Real.pi - 2 / Real.pi) := by
  rw [limitSuccessProb_eq_sub_normSinc_sq]
  have h1 : (2 : ℝ) ^ ((0 : ℤ) - 1) = 1 / 2 := by norm_num
  have h0 : (2 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
  have hsinc : normSinc (1 / 2) = 2 / Real.pi := by
    rw [normSinc_of_ne_zero (by norm_num)]
    have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
  rw [h0, h1, one_mul, hsinc]
  ring

/-- Helper: `z ↦ ∫_{-z/2}^{z/2} sinc²(x) dx` has derivative `sinc²(z/2)` on `ℝ`. -/
private theorem hasDerivAt_integral_half_normSinc_sq (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (-(x / 2))..(x / 2), normSinc t ^ 2)
      (normSinc (z / 2) ^ 2) z := by
  have heq : (fun x : ℝ ↦ ∫ t in (-(x / 2))..(x / 2), normSinc t ^ 2) =
      (fun u : ℝ ↦ (2 / Real.pi) * sineIntegral (2 * Real.pi * u) - 2 * u * normSinc u ^ 2) ∘
        fun x : ℝ ↦ x / 2 := by
    ext x; exact integral_normSinc_sq_eq (x / 2)
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (2 : ℝ)⁻¹
  have hcomp := (hasDerivAt_integral_normSinc_sq_rhs (z / 2)).comp z hlin
  convert hcomp using 1
  ring

/-- Helper: `z ↦ ∫_{-z/2}^{z/2} sinc²(x) dx` is strictly increasing on `ℝ`. -/
private theorem strictMono_integral_half_normSinc_sq :
    StrictMono (fun z : ℝ ↦ ∫ t in (-(z / 2))..(z / 2), normSinc t ^ 2) := by
  intro a b hab
  have hcont : Continuous (fun x : ℝ ↦ normSinc (x / 2) ^ 2) := by fun_prop
  have hdiff :
      (∫ t in (-(b / 2))..(b / 2), normSinc t ^ 2) -
        (∫ t in (-(a / 2))..(a / 2), normSinc t ^ 2) =
      ∫ x in a..b, normSinc (x / 2) ^ 2 :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_integral_half_normSinc_sq x)
      (hcont.intervalIntegrable a b)).symm
  suffices hpos : 0 < ∫ x in a..b, normSinc (x / 2) ^ 2 by linarith
  -- Pick `c ∈ [a, b]` where `c / 2` is not a nonzero integer, so `normSinc (c / 2) ^ 2 > 0`.
  have hex : ∃ c ∈ Set.Icc a b, (0 : ℝ) < normSinc (c / 2) ^ 2 := by
    by_cases h1 : normSinc (((a + b) / 2) / 2) ≠ 0
    · exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, sq_pos_of_ne_zero h1⟩
    · set δ : ℝ := min ((b - a) / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_le_ba : δ ≤ (b - a) / 2 := min_le_left _ _
      set c : ℝ := (a + b) / 2 + δ
      have hc_mem : c ∈ Set.Icc a b := by simp only [c]; constructor <;> linarith
      have hsin0 : Real.sin (Real.pi * (((a + b) / 2) / 2)) = 0 := by
        by_contra hne
        apply h1
        by_cases hz : ((a + b) / 2) / 2 = 0
        · rw [hz, normSinc_zero]; norm_num
        · rw [normSinc_of_ne_zero hz]
          exact div_ne_zero hne (mul_ne_zero Real.pi_ne_zero hz)
      have hcos0 : |Real.cos (Real.pi * (((a + b) / 2) / 2))| = 1 := by
        have hsq := Real.sin_sq_add_cos_sq (Real.pi * (((a + b) / 2) / 2))
        rw [hsin0, zero_pow two_ne_zero, zero_add] at hsq
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]
      have hsin_c : |Real.sin (Real.pi * (c / 2))| = Real.sin (Real.pi * (δ / 2)) := by
        have harg : Real.pi * (c / 2) =
            Real.pi * (((a + b) / 2) / 2) + Real.pi * (δ / 2) := by simp only [c]; ring
        rw [harg, Real.sin_add, hsin0, zero_mul, zero_add, abs_mul, hcos0, one_mul, abs_of_pos]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by nlinarith [Real.pi_pos, hδ_le_half])
      have hsinc_ne : normSinc (c / 2) ≠ 0 := by
        by_cases hcz : c / 2 = 0
        · rw [hcz, normSinc_zero]; norm_num
        · rw [normSinc_of_ne_zero hcz]
          refine div_ne_zero ?_ (mul_ne_zero Real.pi_ne_zero hcz)
          intro hzero
          have hpos_sin : 0 < Real.sin (Real.pi * (δ / 2)) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity)
              (by nlinarith [Real.pi_pos, hδ_le_half])
          rw [hzero, abs_zero] at hsin_c
          linarith
      exact ⟨c, hc_mem, sq_pos_of_ne_zero hsinc_ne⟩
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab continuousOn_const hcont.continuousOn (fun x _ ↦ sq_nonneg _) hex
  simpa using hlt

/-- `limitSuccessProbReal` is strictly increasing on `ℝ` (`main.tex:90`). -/
theorem strictMono_limitSuccessProbReal : StrictMono limitSuccessProbReal := by
  intro q₁ q₂ hq
  rw [limitSuccessProbReal_eq_integral, limitSuccessProbReal_eq_integral]
  have hpow : ∀ q : ℝ, (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q / 2 := fun q ↦ by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  simp_rw [hpow]
  exact strictMono_integral_half_normSinc_sq
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq)

/-- `P_∞^(𝔮)` is strictly increasing in `𝔮 : ℤ` (`main.tex:90`). -/
theorem strictMono_limitSuccessProb : StrictMono limitSuccessProb := by
  intro q₁ q₂ hq
  rw [limitSuccessProb_eq_real, limitSuccessProb_eq_real]
  exact strictMono_limitSuccessProbReal (by exact_mod_cast hq)

/-- At `𝔮 = -1`, `P_∞^(-1) < 1 / 2` (`main.tex:100`). -/
theorem limitSuccessProb_neg_one_lt_half : limitSuccessProb (-1) < 1 / 2 := by
  rw [limitSuccessProb_eq_integral]
  have hpow : (2 : ℝ) ^ ((-1 : ℤ) - 1) = 1 / 4 := by norm_num
  rw [hpow, integral_normSinc_sq_eq, ← two_mul_integral_zero_normSinc_sq_eq]
  have hcont : ContinuousOn (fun x : ℝ ↦ normSinc x ^ 2) (Set.Icc (0 : ℝ) (1 / 4)) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ normSinc x ^ 2)).continuousOn
  have hex : ∃ c ∈ Set.Icc (0 : ℝ) (1 / 4), normSinc c ^ 2 < 1 := by
    refine ⟨1 / 4, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [normSinc_of_ne_zero (by norm_num)]
    have hsin : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
      have : Real.pi * (1 / 4) = Real.pi / 4 := by ring
      rw [this, Real.sin_pi_div_four]
    rw [hsin, div_pow, div_lt_one (by positivity)]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1 / 4) hcont continuousOn_const
    (fun x _ ↦ normSinc_sq_le_one x) hex
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlt
  linarith

/-- At `𝔮 = 0`, `1 / 2 < P_∞^(0)` (`main.tex:99-100`). -/
theorem half_lt_limitSuccessProb_zero : (1 / 2 : ℝ) < limitSuccessProb 0 := by
  rw [limitSuccessProb_eq_integral]
  have hpow : (2 : ℝ) ^ ((0 : ℤ) - 1) = 1 / 2 := by norm_num
  rw [hpow, integral_normSinc_sq_eq, ← two_mul_integral_zero_normSinc_sq_eq]
  have hcos_int : 2 * ∫ x in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * x) ^ 2 = 1 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ t + Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (2 * Real.cos (Real.pi * x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * x)) x := by
        have h := ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1).div_const (2 * Real.pi)
        have hval : Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (2 * Real.pi) =
            Real.cos (2 * Real.pi * x) := by field_simp [Real.pi_ne_zero]
        rw [hval] at h
        exact h
      have h3 : HasDerivAt (fun t : ℝ ↦ t + Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (1 + Real.cos (2 * Real.pi * x)) x := (hasDerivAt_id x).add h2
      have hcos2 : 1 + Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 := by
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul]
        ring
      rwa [hcos2] at h3
    have hcont : Continuous (fun t : ℝ ↦ 2 * Real.cos (Real.pi * t) ^ 2) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (1 / 2))
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [hftc]
    have hsin1 : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    rw [hsin1]
    simp
  have hle : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), Real.cos (Real.pi * x) ^ 2 ≤ normSinc x ^ 2 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
        zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hcos_nn : 0 ≤ Real.cos (Real.pi * x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hx.1],
          by nlinarith [Real.pi_pos, hx.2]⟩
      have habs : |x| < 1 / 2 := by rw [abs_of_pos hx.1]; exact hlt
      have hbound := cos_pi_mul_le_normSinc habs
      nlinarith
  have hex : ∃ c ∈ Set.Icc (0 : ℝ) (1 / 2), Real.cos (Real.pi * c) ^ 2 < normSinc c ^ 2 := by
    refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [normSinc_of_ne_zero (by norm_num)]
    have harg : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
    have hpos : 0 < Real.sqrt 2 / 2 := by positivity
    have hdiv_gt : Real.sqrt 2 / 2 < (Real.sqrt 2 / 2) / (Real.pi / 4) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hcont1 : ContinuousOn (fun x : ℝ ↦ Real.cos (Real.pi * x) ^ 2) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ Real.cos (Real.pi * x) ^ 2)).continuousOn
  have hcont2 : ContinuousOn (fun x : ℝ ↦ normSinc x ^ 2) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (by fun_prop : Continuous (fun x : ℝ ↦ normSinc x ^ 2)).continuousOn
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1 / 2) hcont1 hcont2 hle hex
  linarith

/-- Threshold characterization (`main.tex:99-100`): `P_∞^(𝔮) > 1 / 2 ↔ 𝔮 ≥ 0`. -/
theorem half_lt_limitSuccessProb_iff (q : ℤ) :
    (1 / 2 : ℝ) < limitSuccessProb q ↔ 0 ≤ q := by
  constructor
  · intro h
    by_contra hneg
    have hle : q ≤ -1 := by omega
    have hmono : limitSuccessProb q ≤ limitSuccessProb (-1) :=
      strictMono_limitSuccessProb.monotone hle
    linarith [limitSuccessProb_neg_one_lt_half]
  · intro hq
    exact lt_of_lt_of_le half_lt_limitSuccessProb_zero
      (strictMono_limitSuccessProb.monotone hq)

/-! ### 2. Power series, `C^∞` regularity of `normSinc²`, and entire analytic continuation -/

/-- Taylor coefficients of `w ↦ normSinc(√w)²`:
`c n = (-1)^n * 2^(2n+1) * π^(2n) / (2n+2)!`. -/
private noncomputable def normSincSqCoeff (n : ℕ) : ℝ :=
  (-1) ^ n * (2 : ℝ) ^ (2 * n + 1) * Real.pi ^ (2 * n) / ((2 * n + 2).factorial : ℝ)

private theorem normSincSqCoeff_ne_zero (n : ℕ) : normSincSqCoeff n ≠ 0 := by
  unfold normSincSqCoeff
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ Real.pi_ne_zero)) ?_
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private theorem norm_normSincSqCoeff_ratio_tendsto :
    Tendsto (fun n : ℕ ↦ ‖normSincSqCoeff (n + 1)‖ / ‖normSincSqCoeff n‖) atTop (𝓝 0) := by
  have hformula : ∀ n : ℕ, ‖normSincSqCoeff (n + 1)‖ / ‖normSincSqCoeff n‖ =
      (4 * Real.pi ^ 2) / (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ)) := by
    intro n
    have hf1 : (0 : ℝ) < ((2 * (n + 1) + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf0 : (0 : ℝ) < ((2 * n + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp only [normSincSqCoeff, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hf1, abs_of_pos hf0]
    have hfac : ((2 * (n + 1) + 2).factorial : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ) := by
      have : 2 * (n + 1) + 2 = (2 * n + 3) + 1 := by omega
      rw [this, Nat.factorial_succ, show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have h2 : (2 : ℝ) ^ (2 * (n + 1) + 1) = 4 * (2 : ℝ) ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
    have hpi : Real.pi ^ (2 * (n + 1)) = Real.pi ^ 2 * Real.pi ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    rw [hfac, h2, hpi]
    have hpow2 : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
    have hpowpi : Real.pi ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : ((2 * n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hf0.ne', hpow2, hpowpi, h3, h4]
  simp_rw [hformula]
  have hden : Tendsto (fun n : ℕ ↦ ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ))
      atTop atTop := by
    refine Filter.Tendsto.atTop_mul_atTop₀ ?_ ?_
    · exact tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by dsimp; omega : id n ≤ 2 * n + 3)) tendsto_id)
    · exact tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by dsimp; omega : id n ≤ 2 * n + 4)) tendsto_id)
  exact tendsto_const_nhds.div_atTop hden

/-- Exact power series for `normSinc x ^ 2` everywhere on `ℝ`. -/
private theorem hasSum_normSinc_sq (x : ℝ) :
    HasSum (fun n : ℕ ↦ normSincSqCoeff n * (x ^ 2) ^ n) (normSinc x ^ 2) := by
  by_cases hx : x = 0
  · subst hx
    rw [normSinc_zero, one_pow]
    have h0 : normSincSqCoeff 0 = 1 := by
      simp [normSincSqCoeff, Nat.factorial]
    have hterm : normSincSqCoeff 0 * ((0 : ℝ) ^ 2) ^ 0 = 1 := by simp [h0]
    rw [← hterm]
    exact hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]
  · have hcos := Real.hasSum_cos (2 * Real.pi * x)
    have hshift : HasSum
        (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * (2 * Real.pi * x) ^ (2 * (n + 1)) /
          ((2 * (n + 1)).factorial : ℝ))
        (Real.cos (2 * Real.pi * x) - 1) := by
      have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
        (-1 : ℝ) ^ n * (2 * Real.pi * x) ^ (2 * n) / ((2 * n).factorial : ℝ)) 1).mpr hcos
      simpa [Finset.sum_range_one] using h
    have hneg := hshift.neg
    have hdiv := hneg.div_const (2 * (Real.pi * x) ^ 2)
    have hrhs : -(Real.cos (2 * Real.pi * x) - 1) / (2 * (Real.pi * x) ^ 2) =
        normSinc x ^ 2 := by
      rw [normSinc_of_ne_zero hx]
      have hsin : 1 - Real.cos (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) ^ 2 := by
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
      have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
      rw [show -(Real.cos (2 * Real.pi * x) - 1) = 1 - Real.cos (2 * Real.pi * x) by ring, hsin]
      field_simp [hne]
    rw [hrhs] at hdiv
    refine hdiv.congr_fun fun n ↦ ?_
    unfold normSincSqCoeff
    have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2n, pow_succ, mul_pow, mul_pow, pow_add, pow_add, pow_add, ← pow_mul]
    field_simp [hne]
    ring

/-- Smoothness (`C^∞`) of `x ↦ normSinc x ^ 2` on `ℝ`, derived from its everywhere-convergent
power series. -/
theorem contDiff_normSinc_sq : ContDiff ℝ ⊤ (fun x : ℝ ↦ normSinc x ^ 2) := by
  let p := FormalMultilinearSeries.ofScalars ℝ normSincSqCoeff
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (E := ℝ) (c := normSincSqCoeff)
      (Eventually.of_forall normSincSqCoeff_ne_zero) norm_normSincSqCoeff_ratio_tendsto
  have hfp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    simpa [Metric.eball_top] using hfp.analyticOnNhd
  have hsmooth : ContDiff ℝ ⊤ p.sum := han.contDiff
  have heq : (fun x : ℝ ↦ normSinc x ^ 2) = fun x : ℝ ↦ p.sum (x ^ 2) := by
    ext x
    have hs : p.sum (x ^ 2) = ∑' n : ℕ, normSincSqCoeff n * (x ^ 2) ^ n := by
      simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul]
    rw [hs, (hasSum_normSinc_sq x).tsum_eq]
  rw [heq]
  exact hsmooth.comp (contDiff_id.pow 2)

/-- Complex power series coefficients for `limitSuccessProbEntire`:
`c n = 2 * (-1)^n * π^(2n) / ((2n+1) * (2n+2)!)`. -/
private noncomputable def limitProbCoeff (n : ℕ) : ℂ :=
  2 * (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) /
    ((((2 * n + 1 : ℕ) : ℂ)) * ((2 * n + 2).factorial : ℂ))

private noncomputable def limitProbCoeffReal (n : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ n * Real.pi ^ (2 * n) /
    (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ))

private theorem limitProbCoeff_eq_ofReal (n : ℕ) :
    limitProbCoeff n = (limitProbCoeffReal n : ℂ) := by
  simp [limitProbCoeff, limitProbCoeffReal]

private theorem limitProbCoeffReal_ne_zero (n : ℕ) : limitProbCoeffReal n ≠ 0 := by
  unfold limitProbCoeffReal
  refine div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ Real.pi_ne_zero))
    (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

private theorem limitProbCoeff_ne_zero (n : ℕ) : limitProbCoeff n ≠ 0 := by
  rw [limitProbCoeff_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (limitProbCoeffReal_ne_zero n)

private theorem norm_limitProbCoeffReal_ratio_tendsto :
    Tendsto (fun n : ℕ ↦ ‖limitProbCoeffReal (n + 1)‖ / ‖limitProbCoeffReal n‖) atTop (𝓝 0) := by
  have hformula : ∀ n : ℕ, ‖limitProbCoeffReal (n + 1)‖ / ‖limitProbCoeffReal n‖ =
      Real.pi ^ 2 * ((2 * n + 1 : ℕ) : ℝ) /
        (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ)) := by
    intro n
    have hf1 : (0 : ℝ) < ((2 * (n + 1) + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hf0 : (0 : ℝ) < ((2 * n + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp only [limitProbCoeffReal, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (n + 1) + 1 : ℕ) : ℝ)),
      abs_of_pos hf1, abs_of_pos hf0]
    have hfac : ((2 * (n + 1) + 2).factorial : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2).factorial : ℝ) := by
      have : 2 * (n + 1) + 2 = (2 * n + 3) + 1 := by omega
      rw [this, Nat.factorial_succ, show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hpi : Real.pi ^ (2 * (n + 1)) = Real.pi ^ 2 * Real.pi ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    have h2n3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := rfl
    rw [hfac, hpi, h2n3]
    have hpowpi : Real.pi ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have h1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : ((2 * n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hf0.ne', hpowpi, h1, h3, h4]
  simp_rw [hformula]
  have hle : ∀ n : ℕ, 0 ≤ Real.pi ^ 2 * ((2 * n + 1 : ℕ) : ℝ) /
      (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ)) :=
    fun n ↦ by positivity
  have hup : ∀ n : ℕ, Real.pi ^ 2 * ((2 * n + 1 : ℕ) : ℝ) /
      (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ)) ≤
      Real.pi ^ 2 / ((2 * n + 4 : ℕ) : ℝ) := by
    intro n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h13 : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : _)
    have h3ge1 : (1 : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : _)
    have hsq3 : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) := by
      nlinarith
    have h4nn : (0 : ℝ) ≤ Real.pi ^ 2 * ((2 * n + 4 : ℕ) : ℝ) := by positivity
    calc
      Real.pi ^ 2 * ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 4 : ℕ) : ℝ)
        = (Real.pi ^ 2 * ((2 * n + 4 : ℕ) : ℝ)) * ((2 * n + 1 : ℕ) : ℝ) := by ring
      _ ≤ (Real.pi ^ 2 * ((2 * n + 4 : ℕ) : ℝ)) *
            (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq3 h4nn
      _ = Real.pi ^ 2 * (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) *
            ((2 * n + 4 : ℕ) : ℝ)) := by ring
  have hzero : Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / ((2 * n + 4 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun n : ℕ ↦ (by omega : n ≤ 2 * n + 4)) tendsto_id))
  exact squeeze_zero hle hup hzero

private theorem norm_limitProbCoeff_ratio_tendsto :
    Tendsto (fun n : ℕ ↦ ‖limitProbCoeff (n + 1)‖ / ‖limitProbCoeff n‖) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ ‖limitProbCoeff (n + 1)‖ / ‖limitProbCoeff n‖) =
      fun n : ℕ ↦ ‖limitProbCoeffReal (n + 1)‖ / ‖limitProbCoeffReal n‖ := by
    ext n
    simp [limitProbCoeff_eq_ofReal]
  rw [h]
  exact norm_limitProbCoeffReal_ratio_tendsto

/-- Entire analytic continuation of `z ↦ ∫_{-z/2}^{z/2} sinc²(x) dx` to `ℂ` (`eq:intrep`,
`main.tex:525-532`), represented by its globally convergent Taylor series
`z * ∑_{n=0}^∞ (2 (-1)^n π^(2n) / ((2n+1)(2n+2)!)) z^(2n)`. -/
noncomputable def limitSuccessProbEntire (z : ℂ) : ℂ :=
  z * ∑' n : ℕ,
    (2 * (-1 : ℂ) ^ n * (Real.pi : ℂ) ^ (2 * n) /
      ((((2 * n + 1 : ℕ) : ℂ)) * ((2 * n + 2).factorial : ℂ))) * (z ^ 2) ^ n

/-- `limitSuccessProbEntire` is analytic on all of `ℂ` (`main.tex:525`). -/
theorem analyticOnNhd_limitSuccessProbEntire :
    AnalyticOnNhd ℂ limitSuccessProbEntire Set.univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ limitProbCoeff
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (E := ℂ) (c := limitProbCoeff)
      (Eventually.of_forall limitProbCoeff_ne_zero) norm_limitProbCoeff_ratio_tendsto
  have hfp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hgan : AnalyticOnNhd ℂ p.sum Set.univ := by
    simpa [Metric.eball_top] using hfp.analyticOnNhd
  have heq : limitSuccessProbEntire = fun z : ℂ ↦ z * p.sum (z ^ 2) := by
    ext z
    simp only [limitSuccessProbEntire, p, FormalMultilinearSeries.sum,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, limitProbCoeff]
  rw [heq]
  exact analyticOnNhd_id.mul (hgan.comp (analyticOnNhd_id.pow 2) (fun _ _ ↦ Set.mem_univ _))

/-- `limitSuccessProbEntire` is entire (`Differentiable ℂ`) (`main.tex:525`). -/
theorem differentiable_limitSuccessProbEntire : Differentiable ℂ limitSuccessProbEntire :=
  fun z ↦ (analyticOnNhd_limitSuccessProbEntire z (Set.mem_univ z)).differentiableAt

/-- On the real axis, `limitSuccessProbEntire x` equals `∫_{-x/2}^{x/2} sinc²(t) dt`
(`eq:intrep`, `main.tex:522-532`). -/
theorem limitSuccessProbEntire_ofReal (x : ℝ) :
    limitSuccessProbEntire (x : ℂ) =
      ((∫ t in (-(x / 2))..(x / 2), normSinc t ^ 2 : ℝ) : ℂ) := by
  let pR := FormalMultilinearSeries.ofScalars ℝ limitProbCoeffReal
  have hrad : pR.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto (E := ℝ) (c := limitProbCoeffReal)
      (Eventually.of_forall limitProbCoeffReal_ne_zero) norm_limitProbCoeffReal_ratio_tendsto
  have hfp : HasFPowerSeriesOnBall pR.sum pR 0 ⊤ := by
    rw [← hrad]
    exact pR.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hg_diff : Differentiable ℝ pR.sum :=
    fun w ↦ (hfp.analyticOnNhd w (by simp)).differentiableAt
  let FR : ℝ → ℝ := fun t ↦ t * pR.sum (t ^ 2)
  have hFR_deriv : ∀ t : ℝ, HasDerivAt FR (normSinc (t / 2) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa [pow_one] using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ pR.sum (s ^ 2)) (deriv pR.sum (t ^ 2) * (2 * t)) t := by
      simpa [Function.comp_def] using (hg_diff (t ^ 2)).hasDerivAt.comp t h1
    have hmul : HasDerivAt FR (1 * pR.sum (t ^ 2) + t * (deriv pR.sum (t ^ 2) * (2 * t))) t :=
      (hasDerivAt_id t).mul h2
    have hd_eq : deriv pR.sum (t ^ 2) =
        ∑' k : ℕ, ((k : ℝ) * limitProbCoeffReal k * (t ^ 2) ^ (k - 1)) := by
      have h := hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow
        (y := t ^ 2) (by exact ENNReal.coe_lt_top) 1
      simpa [iteratedDeriv_one, Nat.descFactorial_one] using h
    have hsum_g : HasSum (fun n : ℕ ↦ limitProbCoeffReal n * (t ^ 2) ^ n) (pR.sum (t ^ 2)) := by
      have h := hfp.hasSum (y := t ^ 2) (by simp)
      rw [zero_add] at h
      refine h.congr_fun fun n ↦ ?_
      simp [pR, smul_eq_mul, mul_comm]
    have hsum_dg : Summable (fun n : ℕ ↦ (n : ℝ) * limitProbCoeffReal n * (t ^ 2) ^ (n - 1)) := by
      have hsum_big : Summable (fun n : ℕ ↦ ‖limitProbCoeffReal n‖ * (t ^ 2 + 1) ^ n) := by
        have h := pR.summable_norm_mul_pow (r := ⟨t ^ 2 + 1, by positivity⟩)
          (by rw [hrad]; exact ENNReal.coe_lt_top)
        exact h.congr fun n ↦ by
          change ‖pR n‖ * (t ^ 2 + 1) ^ n = ‖limitProbCoeffReal n‖ * (t ^ 2 + 1) ^ n
          simp [pR]
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ ‖limitProbCoeffReal n‖ * (t ^ 2 + 1) ^ n)
        hsum_big fun n ↦ ?_
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, norm_mul, norm_pow, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1)), sq_abs]
        have hbinom : ((m + 1 : ℕ) : ℝ) * (t ^ 2) ^ m ≤ (t ^ 2 + 1) ^ (m + 1) := by
          have h1 : (t ^ 2 + 1) ^ (m + 1) = ∑ k ∈ Finset.range (m + 2),
              (t ^ 2) ^ k * 1 ^ (m + 1 - k) * ((m + 1).choose k : ℝ) := by
            rw [add_pow]
          rw [h1]
          have hmem : m ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
          have hterm := Finset.single_le_sum (f := fun k ↦
            (t ^ 2) ^ k * 1 ^ (m + 1 - k) * ((m + 1).choose k : ℝ))
            (fun k _ ↦ by positivity) hmem
          simpa [Nat.choose_succ_self_right, mul_comm] using hterm
        calc
          ((m + 1 : ℕ) : ℝ) * |limitProbCoeffReal (m + 1)| * (t ^ 2) ^ m
            = |limitProbCoeffReal (m + 1)| * (((m + 1 : ℕ) : ℝ) * (t ^ 2) ^ m) := by ring
          _ ≤ |limitProbCoeffReal (m + 1)| * (t ^ 2 + 1) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hbinom (abs_nonneg _)
    have hmul_dg : 2 * t ^ 2 * deriv pR.sum (t ^ 2) =
        ∑' n : ℕ, (2 * (n : ℝ)) * limitProbCoeffReal n * (t ^ 2) ^ n := by
      rw [hd_eq, ← tsum_mul_left]
      congr 1; ext n
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hsum_2n : HasSum (fun n : ℕ ↦ (2 * (n : ℝ)) * limitProbCoeffReal n * (t ^ 2) ^ n)
        (2 * t ^ 2 * deriv pR.sum (t ^ 2)) := by
      rw [hmul_dg]
      have hsumm : Summable (fun n : ℕ ↦ (2 * (n : ℝ)) * limitProbCoeffReal n * (t ^ 2) ^ n) := by
        have h := hsum_dg.mul_left (2 * t ^ 2)
        refine h.congr fun n ↦ ?_
        rcases n with _ | m
        · simp
        · simp only [Nat.add_sub_cancel, pow_succ]; ring
      exact hsumm.hasSum
    have hcomb := hsum_g.add hsum_2n
    have hterm_eq : ∀ n : ℕ,
        limitProbCoeffReal n * (t ^ 2) ^ n +
          2 * (n : ℝ) * limitProbCoeffReal n * (t ^ 2) ^ n =
        normSincSqCoeff n * ((t / 2) ^ 2) ^ n := by
      intro n
      unfold limitProbCoeffReal normSincSqCoeff
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : ((2 * n + 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ 2) ^ n := by
        rw [pow_succ, ← pow_mul]; ring
      rw [div_pow, div_pow, hpow2]
      push_cast
      field_simp [h2n1, hfac]
      ring
    have hval : pR.sum (t ^ 2) + 2 * t ^ 2 * deriv pR.sum (t ^ 2) = normSinc (t / 2) ^ 2 :=
      (hcomb.congr_fun fun n ↦ (hterm_eq n).symm).unique (hasSum_normSinc_sq (t / 2))
    convert hmul using 1
    linarith
  have hFR_eq : FR x = ∫ t in (-(x / 2))..(x / 2), normSinc t ^ 2 := by
    have h0 : FR 0 = ∫ t in (-((0 : ℝ) / 2))..((0 : ℝ) / 2), normSinc t ^ 2 := by
      simp [FR]
    have hcont : Continuous (fun t : ℝ ↦ normSinc (t / 2) ^ 2) := by fun_prop
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hFR_deriv t) (hcont.intervalIntegrable 0 x)
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_integral_half_normSinc_sq t) (hcont.intervalIntegrable 0 x)
    linarith
  rw [← hFR_eq]
  simp only [limitSuccessProbEntire, FR, pR, FormalMultilinearSeries.sum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_tsum]
  congr 1
  congr 1
  ext n
  rw [← limitProbCoeff_eq_ofReal]
  simp [limitProbCoeff]

/-- On positive real arguments `z = 2^q`, `limitSuccessProbEntire (2^q)` equals
`limitSuccessProbReal q` (`main.tex:525-532`). -/
theorem limitSuccessProbEntire_two_rpow (q : ℝ) :
    limitSuccessProbEntire (((2 : ℝ) ^ q : ℝ) : ℂ) = (limitSuccessProbReal q : ℂ) := by
  rw [limitSuccessProbEntire_ofReal, limitSuccessProbReal_eq_integral]
  have h : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  rw [h]

/-- At `z = 2^𝔮` (`𝔮 : ℤ`), `limitSuccessProbEntire` agrees with `P_∞^(𝔮)` (`main.tex:525-532`). -/
theorem limitSuccessProbEntire_two_zpow (q : ℤ) :
    limitSuccessProbEntire ((2 : ℂ) ^ q) = (limitSuccessProb q : ℂ) := by
  have hcast : ((2 : ℂ) ^ q) = (((2 : ℝ) ^ q : ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow]; norm_num
  rw [hcast, limitSuccessProbEntire_ofReal, limitSuccessProb_eq_integral]
  have h : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
    rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
  rw [h]

/-- Uniqueness of the analytic continuation of `P_∞^(𝔮)` via the identity theorem
(`main.tex:526-532`): any entire function `g : ℂ → ℂ` matching `P_∞^(𝔮)` at all `z = 2^𝔮`
(`𝔮 : ℤ`) equals `limitSuccessProbEntire`. -/
theorem eq_limitSuccessProbEntire_of_eq_two_zpow {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h_eq : ∀ q : ℤ, g ((2 : ℂ) ^ q) = (limitSuccessProb q : ℂ)) :
    g = limitSuccessProbEntire := by
  have hgan : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ hg.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = limitSuccessProbEntire z := by
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℂ) ^ (-(n : ℤ)))) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ zpow_ne_zero _ (by norm_num)⟩
      have hnorm : Tendsto (fun n : ℕ ↦ ‖(2 : ℂ) ^ (-(n : ℤ))‖) atTop (𝓝 0) := by
        have h1 : (fun n : ℕ ↦ ‖(2 : ℂ) ^ (-(n : ℤ))‖) = fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) := by
          ext n
          rw [norm_zpow, zpow_neg, zpow_natCast, Complex.norm_ofNat, ← inv_pow, one_div]
        rw [h1]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hev : ∀ᶠ n : ℕ in atTop,
        g ((2 : ℂ) ^ (-(n : ℤ))) = limitSuccessProbEntire ((2 : ℂ) ^ (-(n : ℤ))) :=
      Eventually.of_forall fun n ↦ by
        rw [h_eq (-(n : ℤ)), limitSuccessProbEntire_two_zpow]
    exact htend.frequently hev.frequently
  have heqOn := hgan.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_limitSuccessProbEntire isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq
  ext z
  exact heqOn (Set.mem_univ z)

end Papers.arxiv_2111_13856
