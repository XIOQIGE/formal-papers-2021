module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_08529.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral Functions and Series Expansions of the `GvM_2` Time Series

Formalization of Section 3.1 of Riccardo Gatto, *Information theoretic results for stationary time
series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529`,
`arxiv.tex:1125-1174`), using standard Lean axioms:

- Parity, elementary upper bound, summability, and Jacobi-Anger Fourier expansion for modified
  Bessel functions `I_n`.
- The even-positive indicator `ep_r`, repaired Bessel series expansions for `G_r^{(2)}` and
  `H_r^{(2)}`, agreement with the paper's equations `(e160)` and `(e166)` for `r = 0` or odd `r`,
  and counterexamples to the double-counted `ep_r` terms for positive even `r`.
- Large-order and Stirling asymptotics of `I_r(z)` as `r → ∞` and rapid decay of `I_r`,
  `G_r^{(2)}`, and `H_r^{(2)}` to `0`.
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology
open scoped BigOperators

/-- Parity of modified Bessel functions of nonnegative integer order:
`I_n(-z) = (-1)^n I_n(z)`. -/
theorem besselI_nat_neg_right (n : ℕ) (z : ℝ) :
    Real.besselI n (-z) = (-1 : ℝ) ^ n * Real.besselI n z := by
  have h1 := Real.hasSum_besselI_natCast n (-z)
  have h2 := (Real.hasSum_besselI_natCast n z).mul_left ((-1 : ℝ) ^ n)
  have heq : (fun j : ℕ => (-z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial : ℝ)) =
      fun j : ℕ => (-1 : ℝ) ^ n * ((z / 2) ^ (2 * j + n) /
        (j.factorial * (j + n).factorial : ℝ)) := by
    funext j
    have hpow : (-z / 2) ^ (2 * j + n) = (-1 : ℝ) ^ n * (z / 2) ^ (2 * j + n) := by
      rw [neg_div, neg_eq_neg_one_mul, mul_pow, pow_add, pow_mul]
      norm_num
    rw [hpow, mul_div_assoc]
  rw [heq] at h1
  exact h1.unique h2

/-- Elementary upper bound on `|I_n(κ)|` for all `n : ℕ` and `κ : ℝ`. -/
theorem abs_besselI_nat_le (n : ℕ) (κ : ℝ) :
    |Real.besselI n κ| ≤ (|κ| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((κ / 2) ^ 2) := by
  have hsum := Real.hasSum_besselI_natCast n κ
  have hdom : HasSum
      (fun j : ℕ => (|κ| / 2) ^ n / (n.factorial : ℝ) * (((κ / 2) ^ 2) ^ j / (j.factorial : ℝ)))
      ((|κ| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((κ / 2) ^ 2)) := by
    have hexp : HasSum (fun j : ℕ => ((κ / 2) ^ 2) ^ j / (j.factorial : ℝ))
        (Real.exp ((κ / 2) ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((κ / 2) ^ 2)
    exact hexp.mul_left _
  have hle : ∀ j : ℕ,
      ‖(κ / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial : ℝ)‖ ≤
        (|κ| / 2) ^ n / (n.factorial : ℝ) * (((κ / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hden_pos : (0 : ℝ) < (j.factorial * (j + n).factorial : ℝ) := by positivity
    rw [abs_of_pos hden_pos]
    have hpow : (|κ| / 2) ^ (2 * j + n) = (|κ| / 2) ^ n * ((κ / 2) ^ 2) ^ j := by
      rw [pow_add, pow_mul, mul_comm]
      congr 2
      rw [div_pow, div_pow, sq_abs]
    rw [hpow]
    have hfac : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left n j)
    have hmul : (j.factorial : ℝ) * (n.factorial : ℝ) ≤
        (j.factorial : ℝ) * ((j + n).factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    have hnum_nonneg : 0 ≤ (|κ| / 2) ^ n * ((κ / 2) ^ 2) ^ j := by positivity
    calc
      (|κ| / 2) ^ n * ((κ / 2) ^ 2) ^ j / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))
          ≤ (|κ| / 2) ^ n * ((κ / 2) ^ 2) ^ j / ((j.factorial : ℝ) * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nonneg (by positivity) hmul
      _ = (|κ| / 2) ^ n / (n.factorial : ℝ) * (((κ / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
        ring
  have hnorm_sum : Summable (fun j : ℕ =>
      ‖(κ / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial : ℝ)‖) :=
    hdom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    |Real.besselI n κ| = ‖Real.besselI n κ‖ := (Real.norm_eq_abs _).symm
    _ = ‖∑' j : ℕ, (κ / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial : ℝ)‖ := by
      rw [hsum.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖(κ / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial : ℝ)‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, (|κ| / 2) ^ n / (n.factorial : ℝ) * (((κ / 2) ^ 2) ^ j / (j.factorial : ℝ)) :=
      hnorm_sum.tsum_le_tsum hle hdom.summable
    _ = (|κ| / 2) ^ n / (n.factorial : ℝ) * Real.exp ((κ / 2) ^ 2) := hdom.tsum_eq

/-- The modified Bessel sequence `j ↦ ‖I_j(κ)‖` is summable for every `κ : ℝ`. -/
theorem summable_norm_besselI (κ : ℝ) : Summable (fun j : ℕ => ‖Real.besselI j κ‖) := by
  have hdom : Summable (fun j : ℕ =>
      (|κ| / 2) ^ j / (j.factorial : ℝ) * Real.exp ((κ / 2) ^ 2)) :=
    (Real.summable_pow_div_factorial (|κ| / 2)).mul_right _
  exact hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    simpa [Real.norm_eq_abs] using abs_besselI_nat_le j κ

private theorem hasSum_int_to_nat_even {f : ℤ → ℝ} {s : ℝ}
    (hf : HasSum f s) (heven : ∀ n : ℤ, f (-n) = f n) :
    HasSum (fun j : ℕ => if j = 0 then f 0 else 2 * f j) s := by
  have h1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.summable.comp_injective fun a b h => by omega
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.summable.comp_injective fun a b h => by omega
  have htsum := tsum_of_add_one_of_neg_add_one h1 h2
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n : ℤ) + 1) := by
    congr 1 with n
    exact heven ((n : ℤ) + 1)
  have hs : s = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
    rw [← hf.tsum_eq, htsum, hneg]
    ring
  rw [hs, ← hasSum_nat_add_iff' 1]
  simpa using h1.hasSum.mul_left 2

/-- Jacobi-Anger expansion (`arxiv.tex:1134-1148`): for all `κ, θ ∈ ℝ`,
`exp(κ cos θ) = I_0(κ) + 2 ∑_{j=1}^∞ I_j(κ) cos(j θ)`. -/
theorem hasSum_exp_mul_cos (κ θ : ℝ) :
    HasSum
      (fun j : ℕ => if j = 0 then Real.besselI 0 κ else 2 * Real.besselI j κ * Real.cos (j * θ))
      (Real.exp (κ * Real.cos θ)) := by
  have hT : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun x : ℝ => (Real.exp (κ * Real.cos x) : ℂ)) (2 * π) :=
    fun x => by simp [Real.cos_add_two_pi]
  have hcont_lift : Continuous (hper.lift : AddCircle (2 * π) → ℂ) := by
    rw [continuous_coinduced_dom]
    change Continuous (fun x : ℝ => hper.lift (x : AddCircle (2 * π)))
    have : (fun x : ℝ => hper.lift (x : AddCircle (2 * π))) =
        fun x : ℝ => (Real.exp (κ * Real.cos x) : ℂ) := funext fun x => hper.lift_coe x
    rw [this]
    fun_prop
  let F : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, hcont_lift⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff F n = (Real.besselI n.natAbs κ : ℂ) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n (-π)]
    have hπ : -π + 2 * π = π := by ring
    rw [hπ]
    have hcongr : (∫ x in -π..π, fourier (-n) (x : AddCircle (2 * π)) • F x) =
        ∫ x in -π..π, (Real.exp (κ * Real.cos x) : ℂ) *
          Complex.exp (((-n : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      change fourier (-n) (x : AddCircle (2 * π)) * hper.lift (x : AddCircle (2 * π)) = _
      rw [hper.lift_coe, fourier_coe_apply, mul_comm]
      congr 2
      have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      push_cast
      field_simp [h2pi]
    rw [hcongr, Real.integral_exp_mul_cos_mul_cexp κ (-n), Int.natAbs_neg, Complex.real_smul]
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    push_cast
    field_simp [h2pi]
  have hsum_coeff : Summable (fourierCoeff F) := by
    change Summable (fun n : ℤ => fourierCoeff F n)
    simp_rw [hcoeff]
    have hnorm : Summable (fun n : ℤ => ‖(Real.besselI n.natAbs κ : ℂ)‖) := by
      have hnat : Summable (fun j : ℕ => ‖(Real.besselI j κ : ℂ)‖) := by
        simpa [Complex.norm_real] using summable_norm_besselI κ
      refine Summable.of_nat_of_neg hnat ?_
      simpa [Int.natAbs_neg] using hnat
    exact hnorm.of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (θ : AddCircle (2 * π))
  have hre := Complex.reCLM.hasSum hpt
  have hval : Complex.reCLM (F (θ : AddCircle (2 * π))) = Real.exp (κ * Real.cos θ) := by
    change (hper.lift (θ : AddCircle (2 * π))).re = _
    rw [hper.lift_coe, Complex.ofReal_re]
  rw [hval] at hre
  have hterm : (fun n : ℤ => Complex.reCLM (fourierCoeff F n • fourier n (θ : AddCircle (2 * π)))) =
      fun n : ℤ => Real.besselI n.natAbs κ * Real.cos ((n : ℝ) * θ) := by
    funext n
    rw [hcoeff n, fourier_coe_apply]
    have harg : 2 * ↑π * Complex.I * ↑n * ↑θ / ↑(2 * π) =
        (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      push_cast
      field_simp [h2pi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change ((Real.besselI n.natAbs κ : ℂ) *
      ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I)).re = _
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hterm] at hre
  have heven : ∀ n : ℤ,
      Real.besselI (-n).natAbs κ * Real.cos (((-n : ℤ) : ℝ) * θ) =
        Real.besselI n.natAbs κ * Real.cos ((n : ℝ) * θ) := fun n => by
    simp [Int.natAbs_neg, Real.cos_neg]
  have hfinal := hasSum_int_to_nat_even hre heven
  refine hfinal.congr_fun fun j => ?_
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj, mul_assoc]

/-- Even-positive indicator `ep_r`: `1` if `r` is even and positive, `0` otherwise
(`arxiv.tex:1138-1143`). -/
def epIndicator (r : ℕ) : ℝ :=
  if Even r ∧ 0 < r then 1 else 0

/-- Unfolding lemma for `epIndicator`. -/
theorem epIndicator_def (r : ℕ) :
    epIndicator r = if Even r ∧ 0 < r then 1 else 0 := by
  rfl

@[simp]
theorem epIndicator_zero : epIndicator 0 = 0 := by
  simp [epIndicator_def]

theorem epIndicator_of_odd {r : ℕ} (hr : Odd r) : epIndicator r = 0 := by
  have hne : ¬ Even r := Nat.not_even_iff_odd.2 hr
  simp [epIndicator_def, hne]

theorem epIndicator_of_even_pos {r : ℕ} (he : Even r) (hp : 0 < r) : epIndicator r = 1 := by
  simp [epIndicator_def, he, hp]

private theorem intervalIntegral_zero_two_pi_eq_neg_pi_pi {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, f θ = ∫ θ in -π..π, f θ := by
  have h := hf.intervalIntegral_add_eq (0 : ℝ) (-π)
  have h1 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have h2 : -π + 2 * π = π := by ring
  rw [h1, h2] at h
  exact h

private theorem integral_odd_periodic_eq_zero {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * π)) (hodd : ∀ θ, f (-θ) = -f θ) :
    ∫ θ in (0 : ℝ)..2 * π, f θ = 0 := by
  rw [intervalIntegral_zero_two_pi_eq_neg_pi_pi hper]
  have hneg := intervalIntegral.integral_comp_neg (f := f) (a := -π) (b := π)
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hneg
  linarith

private theorem integral_cos_mul_exp_cos (z : ℝ) (m : ℤ) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.cos ((m : ℝ) * θ) * Real.exp (z * Real.cos θ) =
      Real.besselI m.natAbs z := by
  have hper : Function.Periodic
      (fun θ => Real.cos ((m : ℝ) * θ) * Real.exp (z * Real.cos θ)) (2 * π) := fun θ => by
    dsimp only
    have h1 : (m : ℝ) * (θ + 2 * π) = (m : ℝ) * θ + (m : ℝ) * (2 * π) := by ring
    rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_add_two_pi]
  rw [intervalIntegral_zero_two_pi_eq_neg_pi_pi hper]
  have hcos : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := fun θ => by
    rcases Int.natAbs_eq m with hm | hm
    · conv_lhs => rw [hm]
      simp
    · conv_lhs => rw [hm]
      simp [Real.cos_neg]
  have hcongr : (∫ θ in -π..π, Real.cos ((m : ℝ) * θ) * Real.exp (z * Real.cos θ)) =
      ∫ θ in -π..π, Real.exp (z * Real.cos θ) * Real.cos ((m.natAbs : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ _ => by rw [hcos θ, mul_comm]
  rw [hcongr, Real.integral_exp_mul_cos_mul_cos z m.natAbs]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

private theorem gvmExponent_two_eq (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) (θ : ℝ) :
    gvmExponent δ κ θ = κ 0 * Real.cos θ + κ 1 * Real.cos (2 * (θ + δ 0)) := by
  rw [gvmExponent_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
    add_zero, ↓reduceDIte, one_ne_zero, Nat.sub_self, Fin.mk_zero]
  norm_num

/-- Repaired Bessel series expansion for `G_r^{(2)}(δ, κ)` (`arxiv.tex:1149-1155`, eq. `e160`):
removing the double-counted `ep_r` term yields the exact convergent series for every `r : ℕ`. -/
theorem hasSum_gvmGUnif_two (r : ℕ) (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    HasSum
      (fun j : ℕ =>
        Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) +
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)))
      (gvmGUnif r δ κ - Real.besselI 0 (κ 1) * Real.besselI r (κ 0)) := by
  let term : ℕ → ℝ → ℝ := fun j θ =>
    (2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) *
      (if j = 0 then Real.besselI 0 (κ 1)
       else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))))
  let bound : ℕ → ℝ → ℝ := fun j _ =>
    (2 * π)⁻¹ * Real.exp |κ 0| * (2 * |Real.besselI j (κ 1)|)
  have hF_meas : ∀ j, AEStronglyMeasurable (term j) (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    intro j
    have hcont : Continuous (term j) := by
      dsimp only [term]
      split_ifs <;> fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_sum : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)),
      Summable (fun j => bound j θ) := by
    refine Filter.Eventually.of_forall fun _ => ?_
    have heq : (fun j : ℕ => bound j 0) =
        fun j : ℕ => ((2 * π)⁻¹ * Real.exp |κ 0| * 2) * ‖Real.besselI j (κ 1)‖ := by
      funext j
      simp only [bound, Real.norm_eq_abs]
      ring
    change Summable (fun j : ℕ => bound j 0)
    rw [heq]
    exact (summable_norm_besselI (κ 1)).mul_left _
  have hbound_int : Integrable (fun θ => ∑' j, bound j θ)
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    dsimp only [bound]
    exact integrable_const _
  have hle : ∀ j, ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)), ‖term j θ‖ ≤ bound j θ := by
    intro j
    refine Filter.Eventually.of_forall fun θ => ?_
    dsimp only [term, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos1 : |Real.cos ((r : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hexp : Real.exp (κ 0 * Real.cos θ) ≤ Real.exp |κ 0| :=
      Real.exp_le_exp.2 (le_trans (le_abs_self _) (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
    have hj_le : |if j = 0 then Real.besselI 0 (κ 1)
        else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤
        2 * |Real.besselI j (κ 1)| := by
      split_ifs with hj
      · subst hj; simp only [Nat.cast_zero]; linarith [abs_nonneg (Real.besselI 0 (κ 1))]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcos2 : |Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤ 1 := Real.abs_cos_le_one _
        nlinarith [abs_nonneg (Real.besselI j (κ 1))]
    have hprod : |Real.cos ((r : ℝ) * θ)| * Real.exp (κ 0 * Real.cos θ) ≤ Real.exp |κ 0| := by
      have := mul_le_mul hcos1 hexp (le_of_lt (Real.exp_pos _)) zero_le_one
      simpa using this
    have hprod2 : |Real.cos ((r : ℝ) * θ)| * Real.exp (κ 0 * Real.cos θ) *
        |if j = 0 then Real.besselI 0 (κ 1)
         else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤
        Real.exp |κ 0| * (2 * |Real.besselI j (κ 1)|) :=
      mul_le_mul hprod hj_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hinv : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
    nlinarith
  have hsum_pt : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)),
      HasSum (fun j => term j θ)
        ((2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ))) := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have hja := hasSum_exp_mul_cos (κ 1) (2 * (θ + δ 0))
    have hmul := (hja.mul_left (Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ))).mul_left
      (2 * π)⁻¹
    have hval : (2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) *
        Real.exp (κ 1 * Real.cos (2 * (θ + δ 0)))) =
        (2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ)) := by
      rw [gvmExponent_two_eq, Real.exp_add]
      ring
    rw [← hval]
    exact hmul
  have hint_sum := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hle
    hbound_sum hbound_int hsum_pt
  have htarget :
      (∫ θ in Ioc (0 : ℝ) (2 * π),
        (2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ))) =
      gvmGUnif r δ κ := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      gvmGUnif_def, gvmG_def]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [uniformSpectralDensity_apply, one_pow, one_div]
    ring
  rw [htarget] at hint_sum
  have hterm0 : (∫ θ in Ioc (0 : ℝ) (2 * π), term 0 θ) =
      Real.besselI 0 (κ 1) * Real.besselI r (κ 0) := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    simp only [term, ↓reduceIte]
    have heq : (∫ θ in (0 : ℝ)..2 * π,
        (2 * π)⁻¹ * (Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) *
          Real.besselI 0 (κ 1))) =
        Real.besselI 0 (κ 1) * ((2 * π)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * π, Real.cos ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [heq]
    have hI := integral_cos_mul_exp_cos (κ 0) (r : ℤ)
    simpa using congrArg (Real.besselI 0 (κ 1) * ·) hI
  have hterm_succ : ∀ j : ℕ,
      (∫ θ in Ioc (0 : ℝ) (2 * π), term (j + 1) θ) =
        Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) +
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) := by
    intro j
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    set m : ℕ := j + 1
    have hsplit : ∀ θ : ℝ, term m θ =
        Real.cos (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) *
          ((2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) +
           (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
             Real.exp (κ 0 * Real.cos θ))) -
        Real.sin (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
          (2 * Real.cos ((r : ℝ) * θ) * Real.sin ((2 * m : ℝ) * θ) *
            Real.exp (κ 0 * Real.cos θ)) := by
      intro θ
      have hm0 : m ≠ 0 := Nat.succ_ne_zero j
      dsimp only [term]
      simp only [hm0, ↓reduceIte]
      have harg : (m : ℝ) * (2 * (θ + δ 0)) = (2 * (m : ℝ)) * θ + 2 * (m : ℝ) * δ 0 := by ring
      rw [harg, Real.cos_add]
      have hprod : 2 * Real.cos ((r : ℝ) * θ) * Real.cos (2 * (m : ℝ) * θ) =
          Real.cos (((2 * m + r : ℕ) : ℝ) * θ) +
            Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) := by
        have h1 : (((2 * m + r : ℕ) : ℝ) * θ) = 2 * (m : ℝ) * θ + (r : ℝ) * θ := by
          push_cast; ring
        have h2 : ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) = 2 * (m : ℝ) * θ - (r : ℝ) * θ := by
          push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      have hmul_cos : Real.cos ((r : ℝ) * θ) * (2 * Real.cos (2 * (m : ℝ) * θ)) =
          Real.cos (((2 * m + r : ℕ) : ℝ) * θ) +
            Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) := by
        linarith [hprod]
      linear_combination
        (2 * π)⁻¹ * Real.exp (κ 0 * Real.cos θ) * Real.besselI m (κ 1) *
          Real.cos (2 * (m : ℝ) * δ 0) * hmul_cos
    simp_rw [hsplit]
    have hcont1 : Continuous (fun θ : ℝ =>
        Real.cos (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) *
          ((2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) +
           (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
             Real.exp (κ 0 * Real.cos θ)))) := by fun_prop
    have hcont2 : Continuous (fun θ : ℝ =>
        Real.sin (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
          (2 * Real.cos ((r : ℝ) * θ) * Real.sin ((2 * m : ℝ) * θ) *
            Real.exp (κ 0 * Real.cos θ))) := by fun_prop
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    have hodd_zero :
        (∫ θ in (0 : ℝ)..2 * π,
          Real.sin (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
            (2 * Real.cos ((r : ℝ) * θ) * Real.sin ((2 * m : ℝ) * θ) *
              Real.exp (κ 0 * Real.cos θ))) = 0 := by
      refine integral_odd_periodic_eq_zero ?_ ?_
      · intro θ
        dsimp only
        have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
        have h2 : (2 * (m : ℝ)) * (θ + 2 * π) =
            (2 * (m : ℝ)) * θ + ((2 * m : ℕ) : ℝ) * (2 * π) := by push_cast; ring
        rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_two_pi]
      · intro θ
        simp [Real.cos_neg, Real.sin_neg]
    rw [hodd_zero, sub_zero, intervalIntegral.integral_const_mul]
    have hc1 : Continuous (fun θ : ℝ =>
        (2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ))) := by
      fun_prop
    have hc2 : Continuous (fun θ : ℝ =>
        (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
          Real.exp (κ 0 * Real.cos θ))) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI1 := integral_cos_mul_exp_cos (κ 0) ((2 * m + r : ℕ) : ℤ)
    have hI2 := integral_cos_mul_exp_cos (κ 0) ((2 * m : ℤ) - r)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hI1
    rw [hI1, hI2]
    push_cast [m]
    rfl
  have hshift := (hasSum_nat_add_iff' 1).2 hint_sum
  simp only [Finset.sum_range_one, hterm0] at hshift
  refine hshift.congr_fun fun j => (hterm_succ j).symm

/-- Series identity for `G_r^{(2)}(δ, κ)`. -/
theorem gvmGUnif_two_eq_tsum (r : ℕ) (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    gvmGUnif r δ κ =
      Real.besselI 0 (κ 1) * Real.besselI r (κ 0) +
        ∑' j : ℕ,
          Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
            (Real.besselI (2 * (j + 1) + r) (κ 0) +
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) := by
  have h := (hasSum_gvmGUnif_two r δ κ).tsum_eq
  linarith

/-- Repaired Bessel series expansion for `H_r^{(2)}(δ, κ)` (`arxiv.tex:1157-1163`, eq. `e166`):
removing the double-counted `ep_r` term yields the exact convergent series for every `r : ℕ`. -/
theorem hasSum_gvmHUnif_two (r : ℕ) (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    HasSum
      (fun j : ℕ =>
        Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) -
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)))
      (gvmHUnif r δ κ) := by
  let term : ℕ → ℝ → ℝ := fun j θ =>
    (2 * π)⁻¹ * (Real.sin ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) *
      (if j = 0 then Real.besselI 0 (κ 1)
       else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))))
  let bound : ℕ → ℝ → ℝ := fun j _ =>
    (2 * π)⁻¹ * Real.exp |κ 0| * (2 * |Real.besselI j (κ 1)|)
  have hF_meas : ∀ j, AEStronglyMeasurable (term j) (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    intro j
    have hcont : Continuous (term j) := by
      dsimp only [term]
      split_ifs <;> fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_sum : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)),
      Summable (fun j => bound j θ) := by
    refine Filter.Eventually.of_forall fun _ => ?_
    have heq : (fun j : ℕ => bound j 0) =
        fun j : ℕ => ((2 * π)⁻¹ * Real.exp |κ 0| * 2) * ‖Real.besselI j (κ 1)‖ := by
      funext j
      simp only [bound, Real.norm_eq_abs]
      ring
    change Summable (fun j : ℕ => bound j 0)
    rw [heq]
    exact (summable_norm_besselI (κ 1)).mul_left _
  have hbound_int : Integrable (fun θ => ∑' j, bound j θ)
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    dsimp only [bound]
    exact integrable_const _
  have hle : ∀ j, ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)), ‖term j θ‖ ≤ bound j θ := by
    intro j
    refine Filter.Eventually.of_forall fun θ => ?_
    dsimp only [term, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin1 : |Real.sin ((r : ℝ) * θ)| ≤ 1 := Real.abs_sin_le_one _
    have hexp : Real.exp (κ 0 * Real.cos θ) ≤ Real.exp |κ 0| :=
      Real.exp_le_exp.2 (le_trans (le_abs_self _) (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
    have hj_le : |if j = 0 then Real.besselI 0 (κ 1)
        else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤
        2 * |Real.besselI j (κ 1)| := by
      split_ifs with hj
      · subst hj; simp only [Nat.cast_zero]; linarith [abs_nonneg (Real.besselI 0 (κ 1))]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcos2 : |Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤ 1 := Real.abs_cos_le_one _
        nlinarith [abs_nonneg (Real.besselI j (κ 1))]
    have hprod : |Real.sin ((r : ℝ) * θ)| * Real.exp (κ 0 * Real.cos θ) ≤ Real.exp |κ 0| := by
      have := mul_le_mul hsin1 hexp (le_of_lt (Real.exp_pos _)) zero_le_one
      simpa using this
    have hprod2 : |Real.sin ((r : ℝ) * θ)| * Real.exp (κ 0 * Real.cos θ) *
        |if j = 0 then Real.besselI 0 (κ 1)
         else 2 * Real.besselI j (κ 1) * Real.cos ((j : ℝ) * (2 * (θ + δ 0)))| ≤
        Real.exp |κ 0| * (2 * |Real.besselI j (κ 1)|) :=
      mul_le_mul hprod hj_le (abs_nonneg _) (le_of_lt (Real.exp_pos _))
    have hinv : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
    nlinarith
  have hsum_pt : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * π)),
      HasSum (fun j => term j θ)
        ((2 * π)⁻¹ * (Real.sin ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ))) := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have hja := hasSum_exp_mul_cos (κ 1) (2 * (θ + δ 0))
    have hmul := (hja.mul_left (Real.sin ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ))).mul_left
      (2 * π)⁻¹
    have hval : (2 * π)⁻¹ * (Real.sin ((r : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ) *
        Real.exp (κ 1 * Real.cos (2 * (θ + δ 0)))) =
        (2 * π)⁻¹ * (Real.sin ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ)) := by
      rw [gvmExponent_two_eq, Real.exp_add]
      ring
    rw [← hval]
    exact hmul
  have hint_sum := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas hle
    hbound_sum hbound_int hsum_pt
  have htarget :
      (∫ θ in Ioc (0 : ℝ) (2 * π),
        (2 * π)⁻¹ * (Real.sin ((r : ℝ) * θ) * Real.exp (gvmExponent δ κ θ))) =
      gvmHUnif r δ κ := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      gvmHUnif_def, gvmH_def]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [uniformSpectralDensity_apply, one_pow, one_div]
    ring
  rw [htarget] at hint_sum
  have hterm0 : (∫ θ in Ioc (0 : ℝ) (2 * π), term 0 θ) = 0 := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    simp only [term, ↓reduceIte]
    refine integral_odd_periodic_eq_zero ?_ ?_
    · intro θ
      dsimp only
      have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
      rw [h1, Real.sin_add_nat_mul_two_pi, Real.cos_add_two_pi]
    · intro θ
      simp [Real.sin_neg, Real.cos_neg]
  have hterm_succ : ∀ j : ℕ,
      (∫ θ in Ioc (0 : ℝ) (2 * π), term (j + 1) θ) =
        Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) -
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) := by
    intro j
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    set m : ℕ := j + 1
    have hsplit : ∀ θ : ℝ, term m θ =
        Real.sin (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) *
          ((2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) -
           (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
             Real.exp (κ 0 * Real.cos θ))) +
        Real.cos (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
          (2 * Real.sin ((r : ℝ) * θ) * Real.cos ((2 * m : ℝ) * θ) *
            Real.exp (κ 0 * Real.cos θ)) := by
      intro θ
      have hm0 : m ≠ 0 := Nat.succ_ne_zero j
      dsimp only [term]
      simp only [hm0, ↓reduceIte]
      have harg : (m : ℝ) * (2 * (θ + δ 0)) = (2 * (m : ℝ)) * θ + 2 * (m : ℝ) * δ 0 := by ring
      rw [harg, Real.cos_add]
      have hprod : -2 * Real.sin ((r : ℝ) * θ) * Real.sin (2 * (m : ℝ) * θ) =
          Real.cos (((2 * m + r : ℕ) : ℝ) * θ) -
            Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) := by
        have h1 : (((2 * m + r : ℕ) : ℝ) * θ) = 2 * (m : ℝ) * θ + (r : ℝ) * θ := by
          push_cast; ring
        have h2 : ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) = 2 * (m : ℝ) * θ - (r : ℝ) * θ := by
          push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      linear_combination
        (2 * π)⁻¹ * Real.exp (κ 0 * Real.cos θ) * Real.besselI m (κ 1) *
          Real.sin (2 * (m : ℝ) * δ 0) * hprod
    simp_rw [hsplit]
    have hcont1 : Continuous (fun θ : ℝ =>
        Real.sin (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) *
          ((2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ)) -
           (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
             Real.exp (κ 0 * Real.cos θ)))) := by fun_prop
    have hcont2 : Continuous (fun θ : ℝ =>
        Real.cos (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
          (2 * Real.sin ((r : ℝ) * θ) * Real.cos ((2 * m : ℝ) * θ) *
            Real.exp (κ 0 * Real.cos θ))) := by fun_prop
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)]
    have hodd_zero :
        (∫ θ in (0 : ℝ)..2 * π,
          Real.cos (2 * (m : ℝ) * δ 0) * Real.besselI m (κ 1) * (2 * π)⁻¹ *
            (2 * Real.sin ((r : ℝ) * θ) * Real.cos ((2 * m : ℝ) * θ) *
              Real.exp (κ 0 * Real.cos θ))) = 0 := by
      refine integral_odd_periodic_eq_zero ?_ ?_
      · intro θ
        dsimp only
        have h1 : (r : ℝ) * (θ + 2 * π) = (r : ℝ) * θ + (r : ℕ) * (2 * π) := by ring
        have h2 : (2 * (m : ℝ)) * (θ + 2 * π) =
            (2 * (m : ℝ)) * θ + ((2 * m : ℕ) : ℝ) * (2 * π) := by push_cast; ring
        rw [h1, h2, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.cos_add_two_pi]
      · intro θ
        simp [Real.cos_neg, Real.sin_neg]
    rw [hodd_zero, add_zero, intervalIntegral.integral_const_mul]
    have hc1 : Continuous (fun θ : ℝ =>
        (2 * π)⁻¹ * (Real.cos (((2 * m + r : ℕ) : ℝ) * θ) * Real.exp (κ 0 * Real.cos θ))) := by
      fun_prop
    have hc2 : Continuous (fun θ : ℝ =>
        (2 * π)⁻¹ * (Real.cos ((((2 * m : ℤ) - r : ℤ) : ℝ) * θ) *
          Real.exp (κ 0 * Real.cos θ))) := by fun_prop
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI1 := integral_cos_mul_exp_cos (κ 0) ((2 * m + r : ℕ) : ℤ)
    have hI2 := integral_cos_mul_exp_cos (κ 0) ((2 * m : ℤ) - r)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hI1
    rw [hI1, hI2]
    push_cast [m]
    rfl
  have hshift := (hasSum_nat_add_iff' 1).2 hint_sum
  simp only [Finset.sum_range_one, hterm0, sub_zero] at hshift
  refine hshift.congr_fun fun j => (hterm_succ j).symm

/-- Series identity for `H_r^{(2)}(δ, κ)`. -/
theorem gvmHUnif_two_eq_tsum (r : ℕ) (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    gvmHUnif r δ κ =
      ∑' j : ℕ,
        Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
          (Real.besselI (2 * (j + 1) + r) (κ 0) -
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) :=
  (hasSum_gvmHUnif_two r δ κ).tsum_eq.symm

/-- When `r = 0` or `r` is odd, `ep_r = 0` so the paper's printed formula `(e160)` agrees
verbatim. -/
theorem gvmGUnif_two_paper_formula_of_zero_or_odd {r : ℕ} (hr : r = 0 ∨ Odd r)
    (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    gvmGUnif r δ κ =
      Real.besselI 0 (κ 0) * Real.besselI ((r : ℝ) / 2) (κ 1) * Real.cos ((r : ℝ) * δ 0) *
          epIndicator r +
        Real.besselI 0 (κ 1) * Real.besselI r (κ 0) +
        ∑' j : ℕ,
          Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
            (Real.besselI (2 * (j + 1) + r) (κ 0) +
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) := by
  have hep : epIndicator r = 0 := by
    rcases hr with rfl | hodd
    · exact epIndicator_zero
    · exact epIndicator_of_odd hodd
  rw [hep, mul_zero, zero_add]
  exact gvmGUnif_two_eq_tsum r δ κ

/-- When `r = 0` or `r` is odd, `ep_r = 0` so the paper's printed formula `(e166)` agrees
verbatim. -/
theorem gvmHUnif_two_paper_formula_of_zero_or_odd {r : ℕ} (hr : r = 0 ∨ Odd r)
    (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    gvmHUnif r δ κ =
      -Real.besselI 0 (κ 0) * Real.besselI ((r : ℝ) / 2) (κ 1) * Real.sin ((r : ℝ) * δ 0) *
          epIndicator r +
        ∑' j : ℕ,
          Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
            (Real.besselI (2 * (j + 1) + r) (κ 0) -
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)) := by
  have hep : epIndicator r = 0 := by
    rcases hr with rfl | hodd
    · exact epIndicator_zero
    · exact epIndicator_of_odd hodd
  rw [hep, mul_zero, zero_add]
  exact gvmHUnif_two_eq_tsum r δ κ

/-- Counterexample to the paper's printed formula `(e160)` (`arxiv.tex:1149-1155`): at `r = 2`,
`δ = ![0]`, `κ = ![0, 1]`, the LHS equals `I_1(1)` whereas the paper's RHS equals `2 * I_1(1)`. -/
theorem gvmG2_paper_series_counterexample :
    let δ : Fin 1 → ℝ := ![0]
    let κ : Fin 2 → ℝ := ![0, 1]
    gvmGUnif 2 δ κ ≠
      Real.besselI 0 (κ 0) * Real.besselI 1 (κ 1) * Real.cos (2 * δ 0) * epIndicator 2 +
        Real.besselI 0 (κ 1) * Real.besselI 2 (κ 0) +
        ∑' j : ℕ,
          Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
            (Real.besselI (2 * (j + 1) + 2) (κ 0) +
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - 2)) (κ 0)) := by
  intro δ κ heq
  have hrep := gvmGUnif_two_eq_tsum 2 δ κ
  rw [hrep] at heq
  have hpos : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) zero_lt_one
  have hep : epIndicator 2 = 1 := epIndicator_of_even_pos ⟨1, rfl⟩ (by norm_num)
  have hI0 : Real.besselI 0 0 = 1 := by simp [Real.besselI_zero]
  simp only [δ, κ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cos_zero,
    hep, hI0, one_mul, mul_one, Nat.cast_ofNat] at heq
  linarith

/-- Counterexample to the paper's printed formula `(e166)` (`arxiv.tex:1157-1163`): at `r = 2`,
`δ = ![π / 4]`, `κ = ![0, 1]`, the LHS equals `-I_1(1)` whereas the paper's RHS equals
`-2 * I_1(1)`. -/
theorem gvmH2_paper_series_counterexample :
    let δ : Fin 1 → ℝ := ![π / 4]
    let κ : Fin 2 → ℝ := ![0, 1]
    gvmHUnif 2 δ κ ≠
      -Real.besselI 0 (κ 0) * Real.besselI 1 (κ 1) * Real.sin (2 * δ 0) * epIndicator 2 +
        ∑' j : ℕ,
          Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI (j + 1) (κ 1) *
            (Real.besselI (2 * (j + 1) + 2) (κ 0) -
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - 2)) (κ 0)) := by
  intro δ κ heq
  have hrep := gvmHUnif_two_eq_tsum 2 δ κ
  rw [hrep] at heq
  have hpos : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) zero_lt_one
  have hep : epIndicator 2 = 1 := epIndicator_of_even_pos ⟨1, rfl⟩ (by norm_num)
  have hI0 : Real.besselI 0 0 = 1 := by simp [Real.besselI_zero]
  have hsin : Real.sin (2 * (π / 4)) = 1 := by
    rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]
  simp only [δ, κ, Matrix.cons_val_zero, Matrix.cons_val_one, hsin, hep, hI0,
    neg_mul, one_mul, mul_one, Nat.cast_ofNat] at heq
  linarith

private theorem factorial_mul_pow_le_factorial_add (r j : ℕ) :
    r.factorial * (r + 1) ^ j ≤ (j + r).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, Nat.succ_add, Nat.factorial_succ]
    have hle : r + 1 ≤ j + r + 1 := by omega
    calc
      r.factorial * (r + 1) ^ j * (r + 1) ≤ (j + r).factorial * (r + 1) :=
        Nat.mul_le_mul_right _ ih
      _ ≤ (j + r).factorial * (j + r + 1) := Nat.mul_le_mul_left _ hle
      _ = (j + r + 1) * (j + r).factorial := Nat.mul_comm _ _

private theorem one_le_besselI_div_pow_div_factorial {z : ℝ} (hz : 0 < z) (r : ℕ) :
    1 ≤ Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)) := by
  have ha0_pos : 0 < (z / 2) ^ r / (r.factorial : ℝ) := by positivity
  rw [le_div_iff₀ ha0_pos, one_mul]
  have hsum := Real.hasSum_besselI_natCast r z
  have hle := hsum.summable.le_tsum 0 fun j _ => by positivity
  rw [hsum.tsum_eq] at hle
  simpa using hle

private theorem besselI_div_pow_div_factorial_le_exp {z : ℝ} (hz : 0 < z) (r : ℕ) :
    Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)) ≤
      Real.exp ((z / 2) ^ 2 / (r + 1 : ℝ)) := by
  have ha0_pos : 0 < (z / 2) ^ r / (r.factorial : ℝ) := by positivity
  rw [div_le_iff₀ ha0_pos]
  have hsum := Real.hasSum_besselI_natCast r z
  have hdom : HasSum
      (fun j : ℕ => (((z / 2) ^ 2 / (r + 1 : ℝ)) ^ j / (j.factorial : ℝ)) *
        ((z / 2) ^ r / (r.factorial : ℝ)))
      (Real.exp ((z / 2) ^ 2 / (r + 1 : ℝ)) * ((z / 2) ^ r / (r.factorial : ℝ))) := by
    have hexp : HasSum (fun j : ℕ => ((z / 2) ^ 2 / (r + 1 : ℝ)) ^ j / (j.factorial : ℝ))
        (Real.exp ((z / 2) ^ 2 / (r + 1 : ℝ))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((z / 2) ^ 2 / (r + 1 : ℝ))
    exact hexp.mul_right _
  rw [← hsum.tsum_eq, ← hdom.tsum_eq]
  refine hsum.summable.tsum_le_tsum (fun j => ?_) hdom.summable
  have hfac : (r.factorial : ℝ) * ((r + 1 : ℝ) ^ j) ≤ ((j + r).factorial : ℝ) := by
    exact_mod_cast factorial_mul_pow_le_factorial_add r j
  have hden_le : (j.factorial : ℝ) * ((r.factorial : ℝ) * ((r + 1 : ℝ) ^ j)) ≤
      (j.factorial : ℝ) * ((j + r).factorial : ℝ) :=
    mul_le_mul_of_nonneg_left hfac (by positivity)
  have hpow : (z / 2) ^ (2 * j + r) = ((z / 2) ^ 2) ^ j * (z / 2) ^ r := by
    rw [pow_add, pow_mul]
  have hdiv : ((z / 2) ^ 2 / (r + 1 : ℝ)) ^ j = ((z / 2) ^ 2) ^ j / (r + 1 : ℝ) ^ j :=
    div_pow _ _ _
  calc
    (z / 2) ^ (2 * j + r) / ((j.factorial : ℝ) * ((j + r).factorial : ℝ))
        ≤ (z / 2) ^ (2 * j + r) /
            ((j.factorial : ℝ) * ((r.factorial : ℝ) * ((r + 1 : ℝ) ^ j))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    _ = (((z / 2) ^ 2 / (r + 1 : ℝ)) ^ j / (j.factorial : ℝ)) *
          ((z / 2) ^ r / (r.factorial : ℝ)) := by
      rw [hpow, hdiv]
      ring

/-- Large-order asymptotic of `I_r(z)` (`arxiv.tex:1166-1169`): for `0 < z`,
`I_r(z) / ((z / 2)^r / r!) → 1` as `r → ∞`. -/
theorem besselI_large_order_asymp {z : ℝ} (hz : 0 < z) :
    Tendsto (fun r : ℕ => Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)))
      atTop (𝓝 1) := by
  have hlim_upper : Tendsto (fun r : ℕ => Real.exp ((z / 2) ^ 2 / (r + 1 : ℝ)))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℕ => (z / 2) ^ 2 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper
    (one_le_besselI_div_pow_div_factorial hz) (besselI_div_pow_div_factorial_le_exp hz)

private theorem exp_sub_one_le_mul_exp (x : ℝ) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hmul : (-x + 1) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h (le_of_lt hexp)
    rwa [inv_mul_cancel₀ (ne_of_gt hexp)] at this
  linarith

/-- Exact `1 + O(r⁻¹)` large-order asymptotic of `I_r(z)` (`arxiv.tex:1166-1169`,
Abramowitz & Stegun 9.6.10): for `0 < z`,
`I_r(z) / ((z / 2)^r / r!) - 1 = O(r⁻¹)` as `r → ∞` (note `r * Γ(r) = r!` for `r ≥ 1`). -/
theorem besselI_large_order_isBigO {z : ℝ} (hz : 0 < z) :
    (fun r : ℕ => Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)) - 1) =O[atTop]
      (fun r : ℕ => (r : ℝ)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp ((z / 2) ^ 2) * (z / 2) ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  set x : ℝ := (z / 2) ^ 2 / (r + 1 : ℝ)
  have hx_le : x ≤ (z / 2) ^ 2 :=
    div_le_self (by positivity) (by linarith : (1 : ℝ) ≤ (r : ℝ) + 1)
  have h1 : 1 ≤ Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)) :=
    one_le_besselI_div_pow_div_factorial hz r
  have h2 : Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ)) ≤ Real.exp x :=
    besselI_div_pow_div_factorial_le_exp hz r
  have hx_bound : x ≤ (z / 2) ^ 2 * (r : ℝ)⁻¹ := by
    dsimp only [x]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr_pos (by linarith)) (by positivity)
  have hexp_sub : Real.exp x - 1 ≤ Real.exp ((z / 2) ^ 2) * (z / 2) ^ 2 * (r : ℝ)⁻¹ := by
    have hmul1 : Real.exp x - 1 ≤ x * Real.exp x := exp_sub_one_le_mul_exp x
    have hmul2 : x * Real.exp x ≤ ((z / 2) ^ 2 * (r : ℝ)⁻¹) * Real.exp ((z / 2) ^ 2) :=
      mul_le_mul hx_bound (Real.exp_le_exp.2 hx_le) (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show ((z / 2) ^ 2 * (r : ℝ)⁻¹) * Real.exp ((z / 2) ^ 2) =
      Real.exp ((z / 2) ^ 2) * (z / 2) ^ 2 * (r : ℝ)⁻¹ by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1),
    abs_of_pos (inv_pos.2 hr_pos)]
  linarith

private theorem log_stirlingSeq_div_sqrt_pi_le_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Stirling.stirlingSeq m / √π) ≤ 1 / (12 * (m : ℝ)) := by
  have hst_pos : 0 < Stirling.stirlingSeq m := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
    rw [hr]
    exact Stirling.stirlingSeq'_pos r
  have hstep : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤
        Real.log (Stirling.stirlingSeq (m + N)) := by
    intro N
    let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (m + k))
    let g : ℕ → ℝ := fun k => (1 : ℝ) / (12 * ((m + k : ℕ) : ℝ))
    have hsum : ∑ k ∈ Finset.range N, (f k - f (k + 1)) ≤
        ∑ k ∈ Finset.range N, (g k - g (k + 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp only [f, g]
      have hdiff := Stirling.log_stirlingSeq_sdiff_le (m + k)
      have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      have hmk1_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) + 1 := by positivity
      have hid : (1 : ℝ) / (12 * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + k : ℕ) : ℝ)) - 1 / (12 * (((m + (k + 1) : ℕ) : ℝ))) := by
        push_cast
        field_simp [hmk_pos.ne', hmk1_pos.ne']
        ring
      simp only [add_assoc] at hdiff
      exact hdiff.trans_eq hid
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [add_zero] at hsum
    have hgN_nn : 0 ≤ (1 : ℝ) / (12 * ((m + N : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (m + N)))
      atTop (𝓝 (Real.log √π)) := by
    have hcomp : Tendsto (fun N : ℕ => Stirling.stirlingSeq (m + N)) atTop (𝓝 √π) :=
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat m)).congr
        fun N => congrArg Stirling.stirlingSeq (add_comm N m)
    exact (Real.continuousAt_log (Real.sqrt_pos.2 pi_pos).ne').tendsto.comp hcomp
  have hlim : Real.log (Stirling.stirlingSeq m) - 1 / (12 * (m : ℝ)) ≤ Real.log √π :=
    ge_of_tendsto htend (Eventually.of_forall hstep)
  rw [Real.log_div hst_pos.ne' (Real.sqrt_pos.2 pi_pos).ne']
  linarith

private theorem stirling_ratio_isBigO :
    (fun r : ℕ =>
      (Real.sqrt (2 * (r : ℝ) * π) * ((r : ℝ) / Real.exp 1) ^ r) / (r.factorial : ℝ) - 1)
      =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 12, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_ne : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr_ne)
  have hsqrt_pi_pos : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hle_seq : √π ≤ Stirling.stirlingSeq r := Stirling.sqrt_pi_le_stirlingSeq hr_ne
  have hseq_pos : 0 < Stirling.stirlingSeq r := lt_of_lt_of_le hsqrt_pi_pos hle_seq
  have hlog : Real.log (Stirling.stirlingSeq r / √π) ≤ 1 / (12 * (r : ℝ)) :=
    log_stirlingSeq_div_sqrt_pi_le_inv hr
  have hexp_le : Stirling.stirlingSeq r / √π ≤ Real.exp (1 / (12 * (r : ℝ))) := by
    rw [← Real.exp_log (div_pos hseq_pos hsqrt_pi_pos)]
    exact Real.exp_le_exp.2 hlog
  have hinv_le : Real.exp (-(1 / (12 * (r : ℝ)))) ≤ √π / Stirling.stirlingSeq r := by
    rw [Real.exp_neg, ← inv_div (Stirling.stirlingSeq r) √π]
    exact inv_anti₀ (div_pos hseq_pos hsqrt_pi_pos) hexp_le
  have hone_sub : 1 - 1 / (12 * (r : ℝ)) ≤ √π / Stirling.stirlingSeq r :=
    (Real.one_sub_le_exp_neg (1 / (12 * (r : ℝ)))).trans hinv_le
  have hratio_le_one : √π / Stirling.stirlingSeq r ≤ 1 :=
    (div_le_one hseq_pos).2 hle_seq
  have hval : (Real.sqrt (2 * (r : ℝ) * π) * ((r : ℝ) / Real.exp 1) ^ r) / (r.factorial : ℝ) =
      √π / Stirling.stirlingSeq r := by
    rw [Stirling.stirlingSeq]
    have hsqrt_mul : Real.sqrt (2 * (r : ℝ) * π) = Real.sqrt (2 * (r : ℝ)) * √π := by
      rw [← Real.sqrt_mul (by positivity)]
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := by positivity
    have hsqrt2r_ne : Real.sqrt (2 * (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    have hre_ne : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
    rw [hsqrt_mul]
    field_simp [hfac_ne, hsqrt2r_ne, hre_ne]
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.2 hratio_le_one), neg_sub, abs_of_pos (inv_pos.2 hr_pos)]
  linarith [show (1 : ℝ) / 12 * (r : ℝ)⁻¹ = 1 / (12 * (r : ℝ)) by ring]

/-- Stirling large-order asymptotic of `I_r(z)` (`arxiv.tex:1169-1171`): for `0 < z`,
`I_r(z) / ((2π r)^{-1/2} (e z / (2 r))^r) → 1` as `r → ∞`. -/
theorem besselI_stirling_asymp {z : ℝ} (hz : 0 < z) :
    Tendsto
      (fun r : ℕ =>
        Real.besselI r z /
          ((2 * π * (r : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 * z / (2 * (r : ℝ))) ^ r))
      atTop (𝓝 1) := by
  have h1 := besselI_large_order_asymp hz
  have hstir : Tendsto
      (fun r : ℕ => (Real.sqrt (2 * (r : ℝ) * π) * ((r : ℝ) / Real.exp 1) ^ r) / (r.factorial : ℝ))
      atTop (𝓝 1) := by
    have h := Stirling.factorial_isEquivalent_stirling.symm
    exact (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun r => by positivity)).1 h
  have hmul : Tendsto
      (fun r : ℕ =>
        (Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ))) *
          ((Real.sqrt (2 * (r : ℝ) * π) * ((r : ℝ) / Real.exp 1) ^ r) / (r.factorial : ℝ)))
      atTop (𝓝 (1 * 1)) := h1.mul hstir
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hpi_pos : (0 : ℝ) < 2 * π * r := by positivity
  have hrpow : (2 * π * (r : ℝ)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * (r : ℝ) * π))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hpi_pos), ← Real.sqrt_eq_rpow]
    congr 2
    ring
  rw [hrpow]
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (2 * (r : ℝ) * π) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hz2_ne : (z / 2) ^ r ≠ 0 := by positivity
  have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hpow_eq : (Real.exp 1 * z / (2 * (r : ℝ))) ^ r =
      (z / 2) ^ r / ((r : ℝ) / Real.exp 1) ^ r := by
    rw [← div_pow]
    congr 1
    field_simp [hexp_ne, hr_ne]
  rw [hpow_eq]
  have hre_ne : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
  field_simp [hfac_ne, hsqrt_ne, hz2_ne, hre_ne]

/-- Exact `1 + O(r⁻¹)` Stirling large-order asymptotic of `I_r(z)` (`arxiv.tex:1169-1171`):
for `0 < z`,
`I_r(z) / ((2π r)^{-1/2} (e z / (2r))^r) - 1 = O(r⁻¹)` as `r → ∞`. -/
theorem besselI_stirling_isBigO {z : ℝ} (hz : 0 < z) :
    (fun r : ℕ =>
      Real.besselI r z /
        ((2 * π * (r : ℝ)) ^ (-(1 / 2 : ℝ)) * (Real.exp 1 * z / (2 * (r : ℝ))) ^ r) - 1)
      =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) := by
  let a : ℕ → ℝ := fun r => Real.besselI r z / ((z / 2) ^ r / (r.factorial : ℝ))
  let b : ℕ → ℝ := fun r =>
    (Real.sqrt (2 * (r : ℝ) * π) * ((r : ℝ) / Real.exp 1) ^ r) / (r.factorial : ℝ)
  have ha_sub : (fun r : ℕ => a r - 1) =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) :=
    besselI_large_order_isBigO hz
  have hb_sub : (fun r : ℕ => b r - 1) =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) :=
    stirling_ratio_isBigO
  have hb_bdd : b =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun r => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg (by positivity : 0 ≤ b r)]
    by_cases hr : r = 0
    · subst hr; simp [b]
    · have hle : √π ≤ Stirling.stirlingSeq r := Stirling.sqrt_pi_le_stirlingSeq hr
      have hseq_pos : 0 < Stirling.stirlingSeq r :=
        lt_of_lt_of_le (Real.sqrt_pos.2 pi_pos) hle
      have hval : b r = √π / Stirling.stirlingSeq r := by
        dsimp only [b]
        rw [Stirling.stirlingSeq]
        have hsqrt_mul : Real.sqrt (2 * (r : ℝ) * π) = Real.sqrt (2 * (r : ℝ)) * √π := by
          rw [← Real.sqrt_mul (by positivity)]
        have hfac_ne : (r.factorial : ℝ) ≠ 0 := by positivity
        have hsqrt2r_ne : Real.sqrt (2 * (r : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
        have hre_ne : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
        rw [hsqrt_mul]
        field_simp [hfac_ne, hsqrt2r_ne, hre_ne]
      rw [hval]
      exact (div_le_one hseq_pos).2 hle
  have hprod : (fun r : ℕ => a r * b r - 1) =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) := by
    have hmul : (fun r : ℕ => (a r - 1) * b r) =O[atTop] (fun r : ℕ => (r : ℝ)⁻¹) := by
      simpa using ha_sub.mul hb_bdd
    have hadd := hmul.add hb_sub
    refine hadd.congr' (Eventually.of_forall fun r => by ring) EventuallyEq.rfl
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hpi_pos : (0 : ℝ) < 2 * π * r := by positivity
  have hrpow : (2 * π * (r : ℝ)) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * (r : ℝ) * π))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hpi_pos), ← Real.sqrt_eq_rpow]
    congr 2
    ring
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (2 * (r : ℝ) * π) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hz2_ne : (z / 2) ^ r ≠ 0 := by positivity
  have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hpow_eq : (Real.exp 1 * z / (2 * (r : ℝ))) ^ r =
      (z / 2) ^ r / ((r : ℝ) / Real.exp 1) ^ r := by
    rw [← div_pow]
    congr 1
    field_simp [hexp_ne, hr_ne]
  have hre_ne : ((r : ℝ) / Real.exp 1) ^ r ≠ 0 := by positivity
  dsimp only [a, b]
  rw [hrpow, hpow_eq]
  field_simp [hfac_ne, hsqrt_ne, hz2_ne, hre_ne]

/-- Rapid decay of `I_r(z)` to `0` as `r → ∞` (`arxiv.tex:1172`). -/
theorem tendsto_besselI_nat_atTop_zero (z : ℝ) :
    Tendsto (fun r : ℕ => Real.besselI r z) atTop (𝓝 0) :=
  (summable_norm_besselI z).of_norm.tendsto_atTop_zero

private theorem abs_besselI_nat_le_exp_abs (n : ℕ) (z : ℝ) :
    |Real.besselI n z| ≤ Real.exp |z| := by
  have h := integral_cos_mul_exp_cos z (n : ℤ)
  simp only [Int.cast_natCast, Int.natAbs_natCast] at h
  rw [← h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc
    (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..2 * π, Real.cos ((n : ℝ) * θ) * Real.exp (z * Real.cos θ)|
        ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
            ‖Real.cos ((n : ℝ) * θ) * Real.exp (z * Real.cos θ)‖ := by
      gcongr
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm (by positivity : (0 : ℝ) ≤ 2 * π)
    _ ≤ (2 * π)⁻¹ * ∫ _θ in (0 : ℝ)..2 * π, Real.exp |z| := by
      gcongr
      refine intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous fun θ : ℝ =>
            ‖Real.cos ((n : ℝ) * θ) * Real.exp (z * Real.cos θ)‖).intervalIntegrable 0 (2 * π))
        intervalIntegrable_const fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |Real.cos ((n : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : Real.exp (z * Real.cos θ) ≤ Real.exp |z| :=
        Real.exp_le_exp.2 (le_trans (le_abs_self _) (by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
      have := mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) zero_le_one
      simpa using this
    _ = Real.exp |z| := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]

/-- Decay of `G_r^{(2)}(δ, κ)` to `0` as `r → ∞` (`arxiv.tex:1173`). -/
theorem tendsto_gvmGUnif_two_atTop_zero (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    Tendsto (fun r : ℕ => gvmGUnif r δ κ) atTop (𝓝 0) := by
  simp_rw [gvmGUnif_two_eq_tsum]
  have h1 : Tendsto (fun r : ℕ => Real.besselI 0 (κ 1) * Real.besselI r (κ 0)) atTop (𝓝 0) := by
    simpa using (tendsto_besselI_nat_atTop_zero (κ 0)).const_mul (Real.besselI 0 (κ 1))
  have hbound : Summable (fun j : ℕ =>
      (2 * Real.exp |κ 0|) * ‖Real.besselI ((j : ℝ) + 1) (κ 1)‖) := by
    have h := ((summable_nat_add_iff 1).2 (summable_norm_besselI (κ 1))).mul_left
      (2 * Real.exp |κ 0|)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have h2 : Tendsto (fun r : ℕ => ∑' j : ℕ,
        Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI ((j : ℝ) + 1) (κ 1) *
          (Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) +
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)))
      atTop (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
    · have ha : Tendsto (fun r : ℕ => Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0)) atTop (𝓝 0) := by
        have h := (tendsto_besselI_nat_atTop_zero (κ 0)).comp (tendsto_add_atTop_nat (2 * (j + 1)))
        refine h.congr fun r => ?_
        dsimp only [Function.comp_def]
        congr 1
        push_cast
        ring
      have hb : Tendsto (fun r : ℕ => Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0))
          atTop (𝓝 0) := by
        refine (tendsto_besselI_nat_atTop_zero (κ 0)).comp ?_
        rw [tendsto_atTop_atTop]
        intro N
        refine ⟨N + 2 * (j + 1), fun r hr => ?_⟩
        omega
      simpa using (ha.add hb).const_mul
        (Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI ((j : ℝ) + 1) (κ 1))
    · refine Eventually.of_forall fun r j => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      have hc : |Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| ≤ 1 := Real.abs_cos_le_one _
      have ha_le : |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0)| ≤ Real.exp |κ 0| := by
        have h := abs_besselI_nat_le_exp_abs (2 * (j + 1) + r) (κ 0)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
      have hs : |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) +
          Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)| ≤ 2 * Real.exp |κ 0| :=
        le_trans (abs_add_le _ _) (by
          linarith [ha_le,
            abs_besselI_nat_le_exp_abs (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)])
      have hprod : |Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| *
          |Real.besselI ((j : ℝ) + 1) (κ 1)| ≤ |Real.besselI ((j : ℝ) + 1) (κ 1)| :=
        mul_le_of_le_one_left (abs_nonneg _) hc
      calc
        |Real.cos (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| * |Real.besselI ((j : ℝ) + 1) (κ 1)| *
            |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) +
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)|
            ≤ |Real.besselI ((j : ℝ) + 1) (κ 1)| * (2 * Real.exp |κ 0|) :=
          mul_le_mul hprod hs (abs_nonneg _) (abs_nonneg _)
        _ = 2 * Real.exp |κ 0| * |Real.besselI ((j : ℝ) + 1) (κ 1)| := mul_comm _ _
  simp only [tsum_zero] at h2
  simpa using h1.add h2

/-- Decay of `H_r^{(2)}(δ, κ)` to `0` as `r → ∞` (`arxiv.tex:1173`). -/
theorem tendsto_gvmHUnif_two_atTop_zero (δ : Fin 1 → ℝ) (κ : Fin 2 → ℝ) :
    Tendsto (fun r : ℕ => gvmHUnif r δ κ) atTop (𝓝 0) := by
  simp_rw [gvmHUnif_two_eq_tsum]
  have hbound : Summable (fun j : ℕ =>
      (2 * Real.exp |κ 0|) * ‖Real.besselI ((j : ℝ) + 1) (κ 1)‖) := by
    have h := ((summable_nat_add_iff 1).2 (summable_norm_besselI (κ 1))).mul_left
      (2 * Real.exp |κ 0|)
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have h2 : Tendsto (fun r : ℕ => ∑' j : ℕ,
        Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI ((j : ℝ) + 1) (κ 1) *
          (Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) -
            Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)))
      atTop (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
    · have ha : Tendsto (fun r : ℕ => Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0)) atTop (𝓝 0) := by
        have h := (tendsto_besselI_nat_atTop_zero (κ 0)).comp (tendsto_add_atTop_nat (2 * (j + 1)))
        refine h.congr fun r => ?_
        dsimp only [Function.comp_def]
        congr 1
        push_cast
        ring
      have hb : Tendsto (fun r : ℕ => Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0))
          atTop (𝓝 0) := by
        refine (tendsto_besselI_nat_atTop_zero (κ 0)).comp ?_
        rw [tendsto_atTop_atTop]
        intro N
        refine ⟨N + 2 * (j + 1), fun r hr => ?_⟩
        omega
      simpa using (ha.sub hb).const_mul
        (Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0) * Real.besselI ((j : ℝ) + 1) (κ 1))
    · refine Eventually.of_forall fun r j => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      have hc : |Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| ≤ 1 := Real.abs_sin_le_one _
      have ha_le : |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0)| ≤ Real.exp |κ 0| := by
        have h := abs_besselI_nat_le_exp_abs (2 * (j + 1) + r) (κ 0)
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
      have hs : |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) -
          Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)| ≤ 2 * Real.exp |κ 0| :=
        le_trans (abs_sub _ _) (by
          linarith [ha_le,
            abs_besselI_nat_le_exp_abs (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)])
      have hprod : |Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| *
          |Real.besselI ((j : ℝ) + 1) (κ 1)| ≤ |Real.besselI ((j : ℝ) + 1) (κ 1)| :=
        mul_le_of_le_one_left (abs_nonneg _) hc
      calc
        |Real.sin (2 * ((j + 1 : ℕ) : ℝ) * δ 0)| * |Real.besselI ((j : ℝ) + 1) (κ 1)| *
            |Real.besselI (2 * ((j : ℝ) + 1) + r) (κ 0) -
              Real.besselI (Int.natAbs ((2 * (j + 1) : ℤ) - r)) (κ 0)|
            ≤ |Real.besselI ((j : ℝ) + 1) (κ 1)| * (2 * Real.exp |κ 0|) :=
          mul_le_mul hprod hs (abs_nonneg _) (abs_nonneg _)
        _ = 2 * Real.exp |κ 0| * |Real.besselI ((j : ℝ) + 1) (κ 1)| := mul_comm _ _
  simpa using h2

end Papers.arxiv_2101_08529
