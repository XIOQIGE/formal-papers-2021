module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2107_06457.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bernoulli Dirichlet Series and Oberhettinger Fourier Expansions

Dirichlet-series evaluations of Bernoulli polynomials, Oberhettinger's cosine and sine
Fourier expansions (1.51) and (1.53), and the complex Bernoulli zeta generating function
`psi_bernoulli_genfun` for `arXiv:2107.06457`. All results hold under standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

private lemma sum_erase_zero_Icc_eq_add {G : Type*} [AddCommMonoid G] (M : ℕ) (f : ℤ → G) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m =
      (∑ m ∈ Finset.Icc 1 M, f m) + ∑ m ∈ Finset.Icc 1 M, f (-m) := by
  induction M with | zero => simp | succ M ih =>
    have hs : (Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)).erase 0 = insert
        ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) ((Finset.Icc (-(M : ℤ)) M).erase 0)) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]; push_cast; abel

private lemma norm_two_pi_I_int (m : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * |(m : ℝ)| := by simp

private lemma bernoulliFun_eq_fract_Icc {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : bernoulliFun k (Int.fract y) = bernoulliFun k y := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [Int.fract_one, bernoulliFun_endpoints_eq_of_ne_one (by omega)]
  · rw [Int.fract_eq_self.mpr ⟨hy.1, hy1⟩]

/-- Exact evaluation of the `k`-th Bernoulli Dirichlet series (`k ≥ 2`) on `[0, 1]`. -/
theorem hasSum_bernoulli_dirichlet {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {ω : ℂ} (hω : ω ≠ 0) :
    HasSum
      (fun m : {m : ℤ // m ≠ 0} ↦
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (y : ℂ)) /
          (2 * Real.pi * Complex.I * (m.1 : ℂ) / ω) ^ k)
      (-ω ^ k * (bernoulliFun k y : ℂ) / (k.factorial : ℂ)) := by
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := pow_ne_zero k Complex.two_pi_I_ne_zero
  have h := (Bernoulli.hasSum_exp_div_intCast_pow hk y).mul_left
    (ω ^ k / (2 * (Real.pi : ℂ) * Complex.I) ^ k)
  rw [bernoulliFun_eq_fract_Icc hk hy, show ω ^ k / (2 * (Real.pi : ℂ) * Complex.I) ^ k *
      (-(2 * (Real.pi : ℂ) * Complex.I) ^ k / (k.factorial : ℂ) * (bernoulliFun k y : ℂ)) =
      -ω ^ k * (bernoulliFun k y : ℂ) / (k.factorial : ℂ) by field_simp [hpi]] at h
  exact h.congr_fun fun m ↦ by
    rw [div_pow, mul_pow]; field_simp [hω, hpi, Int.cast_ne_zero.mpr m.2]

/-- `dirichletSeries` evaluation for Bernoulli polynomials (`k ≥ 2`) on `[0, 1]`. -/
theorem bernoulli_dirichletSeries_eval {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {ω : ℂ} (hω : ω ≠ 0) :
    dirichletSeries (fun m : {m : ℤ // m ≠ 0} ↦ 2 * Real.pi * Complex.I * m / ω)
        (fun m ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) k =
      -ω ^ k * (bernoulliFun k y : ℂ) / (k.factorial : ℂ) := by
  rw [dirichletSeries_apply]; exact (hasSum_bernoulli_dirichlet hk hy hω).tsum_eq

private lemma tendsto_erase_zero_symmSum_of_hasSum {f : ℤ → ℂ} {L : ℂ} (hf : HasSum f L) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m)
      Filter.atTop (nhds (L - f 0)) :=
  ((hf.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun M hM m hm ↦
      Finset.mem_Icc.mpr <| by have := (Finset.le_sup hm).trans hM; omega⟩)).sub_const
    (f 0)).congr fun M ↦ (Finset.sum_erase_eq_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).symm

private lemma tendsto_symmSum_of_hasSum_nz {f : {m : ℤ // m ≠ 0} → ℂ} {L : ℂ} (hf : HasSum f L) :
    Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
      if h : m = 0 then (0 : ℂ) else f ⟨m, h⟩) Filter.atTop (nhds L) := by
  let g : ℤ → ℂ := fun m ↦ if h : m = 0 then 0 else f ⟨m, h⟩
  have hg : HasSum g L := (hasSum_subtype_iff_of_support_subset (f := g) (s := {m : ℤ | m ≠ 0})
    fun m hm h0 ↦ hm (by simp [g, h0])).mp (hf.congr_fun fun m ↦ by simp [g, m.2])
  simpa [g] using tendsto_erase_zero_symmSum_of_hasSum hg

/-- Symmetric partial sum convergence of the Bernoulli Dirichlet series at `k ≥ 2` on `[0, 1]`. -/
theorem tendsto_bernoulli_dirichletFiniteSum_ge_two {k : ℕ} (hk : 2 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {ω : ℂ} (hω : ω ≠ 0) :
    Filter.Tendsto
      (fun M : ℕ ↦
        dirichletFiniteSum ((Finset.Icc (-(M : ℤ)) M).erase 0)
          (fun m : ℤ ↦ 2 * Real.pi * Complex.I * m / ω)
          (fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) k)
      Filter.atTop (nhds (-ω ^ k * (bernoulliFun k y : ℂ) / (k.factorial : ℂ))) :=
  (tendsto_symmSum_of_hasSum_nz (hasSum_bernoulli_dirichlet hk hy hω)).congr fun M ↦ by
    rw [dirichletFiniteSum_apply]; exact Finset.sum_congr rfl fun m hm ↦ by
      simp [(Finset.mem_erase.mp hm).1]

/-- Symmetric partial sum convergence of the Bernoulli Dirichlet series at `k = 1` on `(0, 1)`. -/
theorem tendsto_bernoulli_dirichletFiniteSum_one {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    {ω : ℂ} (hω : ω ≠ 0) :
    Filter.Tendsto
      (fun M : ℕ ↦
        dirichletFiniteSum ((Finset.Icc (-(M : ℤ)) M).erase 0)
          (fun m : ℤ ↦ 2 * Real.pi * Complex.I * m / ω)
          (fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) 1)
      Filter.atTop (nhds (-ω * (bernoulliFun 1 y : ℂ))) := by
  have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
  have ht := (Bernoulli.tendsto_lerchFourierSymmSum_of_fract_ne_zero
    (hfr.symm ▸ hy.1.ne')).const_mul (-ω)
  rw [hfr] at ht; refine ht.congr fun M ↦ ?_
  rw [Bernoulli.lerchFourierSymmSum_def, dirichletFiniteSum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; simp only [pow_one]; push_cast
  field_simp [hω, Int.cast_ne_zero.mpr (Finset.mem_erase.mp hm).1, Complex.two_pi_I_ne_zero]

private lemma exp_mul_ne_one_of_ne {ω z : ℂ} (hω : ω ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z) : Complex.exp (ω * z) ≠ 1 := by
  intro hexp; rcases Complex.exp_eq_one_iff.mp hexp with ⟨m, hm⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hω, hz0] at hm
  · exact hz m hm0 (by rw [div_eq_iff hω]; linear_combination -hm)

private lemma sub_two_pi_I_ne_zero {α : ℂ} (hα : Complex.exp α ≠ 1) (m : ℤ) :
    α - 2 * Real.pi * Complex.I * (m : ℂ) ≠ 0 := fun h ↦ hα <| by
  rw [sub_eq_zero.mp h, show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
    (m : ℂ) * (2 * Real.pi * Complex.I) by ring]; exact Complex.exp_int_mul_two_pi_mul_I m

private noncomputable def expMinusLinear (α : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (α * t) - (Complex.exp α - 1) * (t - 1 / 2)

private lemma expMinusLinear_zero_eq_one (α : ℂ) :
    expMinusLinear α 0 = expMinusLinear α 1 := by simp [expMinusLinear]; ring

private noncomputable def expMinusLinearCircle (α : ℂ) : C(UnitAddCircle, ℂ) :=
  ⟨AddCircle.liftIco 1 0 (expMinusLinear α), AddCircle.liftIco_zero_continuous
    (expMinusLinear_zero_eq_one α) (Continuous.continuousOn (by
      change Continuous (fun t : ℝ ↦ Complex.exp (α * t) - (Complex.exp α - 1) * (t - 1 / 2))
      fun_prop))⟩

private lemma fourierCoeff_expMinusLinearCircle {α : ℂ} (hα : Complex.exp α ≠ 1) (m : ℤ) :
    fourierCoeff (expMinusLinearCircle α) m = if m = 0 then (Complex.exp α - 1) / α else
      (Complex.exp α - 1) * α /
        (2 * Real.pi * Complex.I * (m : ℂ) * (α - 2 * Real.pi * Complex.I * (m : ℂ))) := by
  have hα_ne := sub_two_pi_I_ne_zero hα m
  have hfc : fourierCoeff (expMinusLinearCircle α) m =
      fourierCoeffOn zero_lt_one (expMinusLinear α) m := by
    change fourierCoeff (AddCircle.liftIco 1 0 (expMinusLinear α)) m = _
    rw [fourierCoeff_liftIco_eq]; simp
  rw [hfc, fourierCoeffOn_eq_integral]; simp only [sub_zero, one_div, inv_one, one_smul]
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ Complex.exp ((α - 2 * Real.pi *
      Complex.I * (m : ℂ)) * (x : ℂ)) - (Complex.exp α - 1) * (Polynomial.aeval (x : ℂ)
      (Polynomial.bernoulli 1) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))))
      fun x _ ↦ by
      dsimp only; rw [smul_eq_mul, fourier_coe_apply, expMinusLinear, show Polynomial.aeval
        (x : ℂ) (Polynomial.bernoulli 1) = (x : ℂ) - 1 / 2 by simp [Polynomial.bernoulli_one]]
      simp only [Complex.ofReal_one, sub_zero, div_one, Int.cast_neg]
      rw [mul_sub, ← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) *
        (x : ℂ) + α * (x : ℂ) = (α - 2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ) by ring,
        show 2 * (Real.pi : ℂ) * Complex.I * -(m : ℂ) * (x : ℂ) =
          -2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) by ring]; ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (by simpa [Polynomial.bernoulli_one] using
        (Continuous.intervalIntegrable (by fun_prop) 0 1 :
        IntervalIntegrable (fun t : ℝ ↦ (Complex.exp α - 1) * (((t : ℂ) - 1 / 2) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))))
          MeasureTheory.volume 0 1)),
    intervalIntegral.integral_const_mul, integral_exp_mul_complex hα_ne,
    Bernoulli.integral_aeval_bernoulli_mul_exp one_ne_zero m,
    show Complex.exp ((α - 2 * Real.pi * Complex.I * (m : ℂ)) * (1 : ℝ)) = Complex.exp α by
      rw [Complex.ofReal_one, mul_one, sub_eq_add_neg, Complex.exp_add,
        show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one],
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  split_ifs with hm; · subst hm; simp
  · simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    field_simp [Int.cast_ne_zero.mpr hm, Complex.two_pi_I_ne_zero, hα_ne]; ring

private lemma summable_fourierCoeff_expMinusLinearCircle {α : ℂ} (hα : Complex.exp α ≠ 1) :
    Summable (fourierCoeff (expMinusLinearCircle α)) := by
  refine Summable.of_norm ?_; obtain ⟨M₀, hM₀⟩ := exists_nat_gt (‖α‖ / Real.pi + 1)
  have hM₀_pos : 0 < M₀ := by rify; linarith [(by positivity : 0 ≤ ‖α‖ / Real.pi)]
  have htail (s : ℤ) (hs : |s| = 1) :
      Summable (fun k : ℕ ↦ ‖fourierCoeff (expMinusLinearCircle α) (s * (k + M₀ : ℕ))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ((summable_nat_add_iff
      M₀).mpr (((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two).mul_left
      (‖(Complex.exp α - 1) * α‖ / (2 * Real.pi ^ 2))))
    set m : ℤ := s * ((k + M₀ : ℕ) : ℤ)
    have hm_abs : |(m : ℝ)| = (k + M₀ : ℝ) := by
      dsimp [m]; push_cast
      rw [abs_mul, (by exact_mod_cast hs : |(s : ℝ)| = 1), one_mul, abs_of_nonneg (by positivity)]
    have hm0 : m ≠ 0 :=
      mul_ne_zero (by rintro rfl; simp at hs) (by exact_mod_cast (by omega : k + M₀ ≠ 0))
    have hnorm_sub : Real.pi * |(m : ℝ)| ≤ ‖α - 2 * Real.pi * Complex.I * (m : ℂ)‖ := by
      have hα_le : ‖α‖ ≤ Real.pi * |(m : ℝ)| := by
        rw [hm_abs, ← div_le_iff₀' Real.pi_pos]; linarith [(by positivity : (0 : ℝ) ≤ k)]
      have hrev := norm_sub_norm_le (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) α
      rw [norm_sub_rev, norm_two_pi_I_int] at hrev; linarith
    rw [fourierCoeff_expMinusLinearCircle hα m, ite_eq_right hm0,
      norm_div, norm_mul (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)), norm_two_pi_I_int]
    exact (div_le_div_of_nonneg_left (norm_nonneg _)
      (show (0 : ℝ) < 2 * Real.pi ^ 2 * |(m : ℝ)| ^ 2 by positivity)
      (show 2 * Real.pi ^ 2 * |(m : ℝ)| ^ 2 ≤
          2 * Real.pi * |(m : ℝ)| * ‖α - 2 * Real.pi * Complex.I * (m : ℂ)‖ from
        le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hnorm_sub (by positivity)))).trans_eq
      (by rw [hm_abs]; push_cast; field_simp)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨(summable_nat_add_iff M₀).mp (by simpa [one_mul] using htail 1 rfl),
    (summable_nat_add_iff M₀).mp
      (by simpa [neg_one_mul, Int.cast_add, Int.cast_natCast] using htail (-1) rfl)⟩

private lemma hasSum_fourier_expMinusLinear {α : ℂ} (hα : Complex.exp α ≠ 1) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun m : ℤ ↦ fourierCoeff (expMinusLinearCircle α) m * fourier m (y : UnitAddCircle))
      (expMinusLinear α y) := by
  have hs := has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_expMinusLinearCircle hα) (y : UnitAddCircle)
  simp only [smul_eq_mul] at hs
  have hval : (expMinusLinearCircle α) (y : UnitAddCircle) = expMinusLinear α y := by
    change AddCircle.liftIco 1 0 (expMinusLinear α) (y : UnitAddCircle) = _
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [show ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from AddCircle.coe_period 1,
        AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Set.Ico 0 (0 + 1)),
        expMinusLinear_zero_eq_one]
    · exact AddCircle.liftIco_coe_apply (by simp [hy.1, hy1] : y ∈ Set.Ico 0 (0 + 1))
  rwa [hval] at hs

private lemma oberhettinger_cos_term {α : ℂ} (hα : Complex.exp α ≠ 1) (y : ℝ) (m : ℕ) :
    (fourierCoeff (expMinusLinearCircle α) m * fourier m (y : UnitAddCircle) +
        fourierCoeff (expMinusLinearCircle α) m * fourier m ((1 - y : ℝ) : UnitAddCircle)) / 2 +
      (fourierCoeff (expMinusLinearCircle α) (-m) * fourier (-m) (y : UnitAddCircle) +
        fourierCoeff (expMinusLinearCircle α) (-m) *
          fourier (-m) ((1 - y : ℝ) : UnitAddCircle)) / 2 =
    if m = 0 then 2 * ((Complex.exp α - 1) / α)
    else (Complex.exp α - 1) * (2 * α / (α ^ 2 + 4 * Real.pi ^ 2 * (m : ℂ) ^ 2)) *
      (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) := by
  have hfs (k : ℤ) :
      fourier k ((1 - y : ℝ) : UnitAddCircle) = fourier (-k) (y : UnitAddCircle) := by
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, Complex.ofReal_sub]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (1 - (y : ℂ)) = (k : ℂ) *
      (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (-(k : ℂ)) * y by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hfs m, hfs (-m), neg_neg]
  rcases eq_or_ne m 0 with rfl | hm0; · simp [fourierCoeff_expMinusLinearCircle hα 0]; ring
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm0
  have hcos : fourier (m : ℤ) (y : UnitAddCircle) + fourier (-m : ℤ) (y : UnitAddCircle) =
      2 * (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) := by
    rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos, Complex.cos,
      mul_div_cancel₀ _ two_ne_zero]; push_cast; congr 1 <;> congr 1 <;> ring
  set β : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
  have hcoeff : fourierCoeff (expMinusLinearCircle α) m + fourierCoeff (expMinusLinearCircle α)
      (-m) = (Complex.exp α - 1) * (2 * α / (α ^ 2 + 4 * Real.pi ^ 2 * (m : ℂ) ^ 2)) := by
    rw [fourierCoeff_expMinusLinearCircle hα m, fourierCoeff_expMinusLinearCircle hα (-m),
      ite_eq_right hmZ, ite_eq_right (neg_ne_zero.mpr hmZ), show α ^ 2 + 4 * Real.pi ^ 2 *
        (m : ℂ) ^ 2 = (α - β) * (α + β) by dsimp [β]; ring_nf; simp [Complex.I_sq]]
    simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, mul_neg]
    have hβ : β ≠ 0 := mul_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.mpr hm0)
    have hd1 : α - β ≠ 0 := sub_two_pi_I_ne_zero hα m
    have hd2 : α + β ≠ 0 := by simpa [β, sub_neg_eq_add] using sub_two_pi_I_ne_zero hα (-m)
    change (Complex.exp α - 1) * α / (β * (α - β)) + (Complex.exp α - 1) * α / (-β * (α + β)) = _
    field_simp [hβ, hd1, hd2]; ring
  rw [ite_eq_right hm0, show _ / 2 + _ / 2 = (fourierCoeff (expMinusLinearCircle α) m +
      fourierCoeff (expMinusLinearCircle α) (-m)) * (fourier (m : ℤ) (y : UnitAddCircle) +
      fourier (-m : ℤ) (y : UnitAddCircle)) / 2 by ring, hcoeff, hcos]; ring

private lemma cosh_sinh_div_sinh (a : ℂ) (y : ℝ) :
    (Complex.cosh (a * (1 / 2 - y)) / Complex.sinh (a / 2) =
      (Complex.exp (a * y) + Complex.exp (a * (1 - y))) / (Complex.exp a - 1)) ∧
    (Complex.exp (a * y) / (Complex.exp a - 1) = (Complex.cosh (a * (1 / 2 - y)) -
      Complex.sinh (a * (1 / 2 - y))) / (2 * Complex.sinh (a / 2))) := by
  have he := Complex.exp_ne_zero (a / 2); have hb := Complex.exp_ne_zero (a * (1 / 2 - y))
  have e1 : Complex.exp a = Complex.exp (a / 2) * Complex.exp (a / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (a * (1 - y)) = Complex.exp (a / 2) * Complex.exp (a * (1 / 2 - y)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e3 : Complex.exp (a * y) = Complex.exp (a / 2) * (Complex.exp (a * (1 / 2 - y)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have e4 : Complex.exp (-(a / 2)) = (Complex.exp (a / 2))⁻¹ := Complex.exp_neg _
  have e5 : Complex.exp (-(a * (1 / 2 - y))) = (Complex.exp (a * (1 / 2 - y)))⁻¹ :=
    Complex.exp_neg _
  rw [Complex.cosh, Complex.sinh, Complex.sinh, e1, e2, e3, e4, e5]
  exact ⟨by field_simp [he, hb]; ring, by field_simp [he, hb]; ring⟩

/-- Oberhettinger's cosine Fourier expansion (equation (1.51)) on `[0, 1]`. -/
theorem oberhettinger_cos_hasSum {ω z : ℂ} (hω : ω ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    HasSum
      (fun m : ℕ+ ↦
        2 * (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) /
          (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2))
      (ω / (2 * z) *
        Complex.cosh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) - 1 / z ^ 2) := by
  have hα := exp_mul_ne_one_of_ne hω hz0 hz
  have hcexp1 : Complex.exp (ω * z) - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hsum_add := ((hasSum_fourier_expMinusLinear hα hy).add (hasSum_fourier_expMinusLinear hα
    (y := 1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)).div_const 2
  rw [show (expMinusLinear (ω * z) y + expMinusLinear (ω * z) (1 - y)) / 2 =
      (Complex.exp (ω * z * y) + Complex.exp (ω * z * (1 - y))) / 2 by
    simp only [expMinusLinear]; push_cast; ring] at hsum_add
  have hsucc := (hasSum_nat_add_iff' 1).mpr
    (hsum_add.nat_add_neg.congr_fun fun m ↦ (oberhettinger_cos_term hα y m).symm)
  simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.cast_add, Nat.cast_one] at hsucc
  rw [show (fourierCoeff (expMinusLinearCircle (ω * z)) 0 * fourier 0 (y : UnitAddCircle) +
        fourierCoeff (expMinusLinearCircle (ω * z)) 0 * fourier 0
          ((1 - y : ℝ) : UnitAddCircle)) / 2 = (Complex.exp (ω * z) - 1) / (ω * z) by
      rw [fourierCoeff_expMinusLinearCircle hα 0, fourier_zero]; simp,
    show _ + (Complex.exp (ω * z) - 1) / (ω * z) - 2 * ((Complex.exp (ω * z) - 1) / (ω * z)) =
      (Complex.exp (ω * z * y) + Complex.exp (ω * z * (1 - y))) / 2 -
        (Complex.exp (ω * z) - 1) / (ω * z) by ring] at hsucc
  let term : ℕ+ → ℂ := fun m ↦ (Complex.exp (ω * z) - 1) * (2 * (ω * z) / ((ω * z) ^ 2 + 4 *
    Real.pi ^ 2 * (m : ℂ) ^ 2)) * (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ)
  have hscaled := ((Equiv.pnatEquivNat.symm.hasSum_iff (f := term)).mp
    (hsucc.congr_fun fun m ↦ by simp [term])).mul_left
    (ω ^ 2 / (ω * z * (Complex.exp (ω * z) - 1)))
  rw [show ω ^ 2 / (ω * z * (Complex.exp (ω * z) - 1)) * ((Complex.exp (ω * z * y) +
      Complex.exp (ω * z * (1 - y))) / 2 - (Complex.exp (ω * z) - 1) / (ω * z)) = ω / (2 * z) *
      Complex.cosh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) - 1 / z ^ 2 by
    rw [mul_div_assoc (ω / (2 * z)), (cosh_sinh_div_sinh (ω * z) y).1]
    field_simp [hω, hz0, hcexp1]] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  have hm_den : z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2 ≠ 0 := by
    rw [show z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2 = (z - 2 * Real.pi * Complex.I * m / ω)
      * (z + 2 * Real.pi * Complex.I * m / ω) by field_simp [hω]; ring_nf; simp [Complex.I_sq]]
    exact mul_ne_zero (sub_ne_zero.mpr (hz m (Int.natCast_ne_zero.mpr m.ne_zero)).symm) fun h ↦
      hz (-m) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr m.ne_zero))
        (by rw [Int.cast_neg]; linear_combination -h)
  have hden_α : (ω * z) ^ 2 + 4 * Real.pi ^ 2 * ((m : ℕ) : ℂ) ^ 2 ≠ 0 := by
    rw [show (ω * z) ^ 2 + 4 * Real.pi ^ 2 * ((m : ℕ) : ℂ) ^ 2 =
      ω ^ 2 * (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * ((m : ℕ) : ℂ) ^ 2) by field_simp [hω]]
    exact mul_ne_zero (pow_ne_zero 2 hω) hm_den
  dsimp [term]
  field_simp [hω, hz0, hcexp1, (by rwa [mul_comm] : Complex.exp (z * ω) - 1 ≠ 0), hden_α, hm_den]

/-- Oberhettinger's cosine Fourier expansion (equation (1.51)) in `tsum` form on `[0, 1]`. -/
theorem oberhettinger_cos_eq {ω z : ℂ} (hω : ω ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 / z ^ 2 + 2 * ∑' m : ℕ+,
        (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) /
          (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2) =
      ω / (2 * z) *
        Complex.cosh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) := by
  have ht := (oberhettinger_cos_hasSum hω hz0 hz hy).tsum_eq
  rw [show (fun m : ℕ+ ↦ 2 * (Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) /
      (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) =
    fun m : ℕ+ ↦ 2 * ((Real.cos (2 * Real.pi * (m : ℝ) * y) : ℂ) /
      (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) by ext m; ring, tsum_mul_left] at ht
  linear_combination ht

/-- Zeta generating function identity (`ψ_x(z) = 1 - ω z e^{ω z y} / (e^{ω z} - 1)`)
on `(0, 1)`. -/
theorem psi_bernoulli_genfun {ω z : ℂ} (hω : ω ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        zetaGenFunFinite ((Finset.Icc (-(M : ℤ)) M).erase 0)
          (fun m : ℤ ↦ 2 * Real.pi * Complex.I * m / ω)
          (fun m : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * m * y)) z)
      Filter.atTop
      (nhds (1 - ω * z * Complex.exp (ω * z * y) / (Complex.exp (ω * z) - 1))) := by
  have hα := exp_mul_ne_one_of_ne hω hz0 hz
  have hcexp1 : Complex.exp (ω * z) - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hfour := tendsto_erase_zero_symmSum_of_hasSum
    (hasSum_fourier_expMinusLinear hα (Set.Ioo_subset_Icc_self hy))
  simp only [fourierCoeff_expMinusLinearCircle hα 0, ↓reduceIte, fourier_zero, mul_one] at hfour
  have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
  have hlerch := (Bernoulli.tendsto_lerchFourierSymmSum_of_fract_ne_zero
    (hfr.symm ▸ hy.1.ne')).const_mul (Complex.exp (ω * z) - 1)
  rw [hfr, bernoulliFun_one] at hlerch
  have hcomb := (hfour.add hlerch).const_mul (-(ω * z) / (Complex.exp (ω * z) - 1))
  rw [show -(ω * z) / (Complex.exp (ω * z) - 1) * ((expMinusLinear (ω * z) y - (Complex.exp
      (ω * z) - 1) / (ω * z)) + (Complex.exp (ω * z) - 1) * ((y - 1 / 2 : ℝ) : ℂ)) =
      1 - ω * z * Complex.exp (ω * z * y) / (Complex.exp (ω * z) - 1) by
    rw [expMinusLinear]; push_cast; field_simp [hω, hz0, hcexp1]; ring] at hcomb
  refine hcomb.congr fun M ↦ ?_
  rw [Bernoulli.lerchFourierSymmSum_def, zetaGenFunFinite_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmZ : m ≠ 0 := (Finset.mem_erase.mp hm).1; have hα_m := sub_two_pi_I_ne_zero hα m
  rw [fourierCoeff_expMinusLinearCircle hα m, ite_eq_right hmZ, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (y : ℂ)) =
      2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ) by ring,
    show z / (2 * Real.pi * Complex.I * (m : ℂ) / ω - z) =
      -ω * z / (ω * z - 2 * Real.pi * Complex.I * (m : ℂ)) by
      rw [div_eq_div_iff (sub_ne_zero.mpr (hz m hmZ)) hα_m]; field_simp [hω]; ring]
  field_simp [Int.cast_ne_zero.mpr hmZ, Complex.two_pi_I_ne_zero, hα_m, hcexp1]; ring

/-- Oberhettinger's sine Fourier expansion (equation (1.53)) on `(0, 1)`. -/
theorem tendsto_oberhettinger_sin {ω z : ℂ} (hω : ω ≠ 0) (hz0 : z ≠ 0)
    (hz : ∀ m : ℤ, m ≠ 0 → 2 * Real.pi * Complex.I * m / ω ≠ z)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ m ∈ Finset.Icc 1 M,
          (m : ℂ) * (Real.sin (2 * Real.pi * (m : ℝ) * y) : ℂ) /
            (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2))
      Filter.atTop
      (nhds (ω ^ 2 / (8 * Real.pi) *
        Complex.sinh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2))) := by
  have hcos_nat : Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, 2 * (Real.cos (2 * Real.pi *
      (m : ℝ) * y) : ℂ) / (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2)) Filter.atTop
      (nhds (ω / (2 * z) * Complex.cosh (ω * z * (1 / 2 - y)) / Complex.sinh (ω * z / 2) -
        1 / z ^ 2)) :=
    ((Equiv.pnatEquivNat.symm.hasSum_iff.mpr (oberhettinger_cos_hasSum hω hz0 hz
      (Set.Ioo_subset_Icc_self hy))).tendsto_sum_nat).congr fun M ↦ by
    rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp [Equiv.pnatEquivNat_symm_apply, add_comm]
  have hdiff := ((psi_bernoulli_genfun hω hz0 hz hy).sub
    (hcos_nat.const_mul (-z ^ 2))).const_mul (ω / (4 * Real.pi * z))
  have hsinh_ne : Complex.sinh (ω * z / 2) ≠ 0 := fun hs ↦ exp_mul_ne_one_of_ne hω hz0 hz <| by
    have heq : Complex.exp (ω * z / 2) = Complex.exp (-(ω * z / 2)) := sub_eq_zero.mp
      ((div_eq_zero_iff.mp (by simpa [Complex.sinh] using hs)).resolve_right two_ne_zero)
    rw [show ω * z = ω * z / 2 + ω * z / 2 by ring, Complex.exp_add]; nth_rw 2 [heq]
    simp [← Complex.exp_add]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ω / (4 * Real.pi * z) * ((1 - ω * z * Complex.exp (ω * z * y) / (Complex.exp (ω * z) -
      1)) - (-z ^ 2 * (ω / (2 * z) * Complex.cosh (ω * z * (1 / 2 - y)) / Complex.sinh
      (ω * z / 2) - 1 / z ^ 2))) = ω ^ 2 / (8 * Real.pi) * Complex.sinh (ω * z * (1 / 2 - y)) /
      Complex.sinh (ω * z / 2) by
    rw [mul_div_assoc (ω * z), (cosh_sinh_div_sinh (ω * z) y).2]
    field_simp [hω, hz0, hsinh_ne, hpi]; ring] at hdiff
  refine hdiff.congr fun M ↦ ?_
  rw [zetaGenFunFinite_apply, sum_erase_zero_Icc_eq_add M, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / ω
  have hc1 : c - z ≠ 0 := by simpa [c] using sub_ne_zero.mpr (hz m hmZ)
  have hc2 : -c - z ≠ 0 := by
    convert sub_ne_zero.mpr (hz (-m) (neg_ne_zero.mpr hmZ)) using 2; dsimp [c]; push_cast; ring
  have hden_fac : (c - z) * (-c - z) = z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2 := by
    dsimp [c]; field_simp [hω]; ring_nf; simp only [Complex.I_sq]; ring
  set θ : ℝ := 2 * Real.pi * (m : ℝ) * y
  have hexp_pm (s : ℝ) : Complex.exp (2 * Real.pi * Complex.I * ((s * m : ℝ) : ℂ) * (y : ℂ)) =
      (Real.cos (s * θ) : ℂ) + (Real.sin (s * θ) : ℂ) * Complex.I := by
    rw [show 2 * Real.pi * Complex.I * ((s * m : ℝ) : ℂ) * (y : ℂ) = ((s * θ : ℝ) : ℂ) *
      Complex.I by dsimp [θ]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  rw [show Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (y : ℂ)) = (Real.cos θ : ℂ) +
      (Real.sin θ : ℂ) * Complex.I by simpa using hexp_pm 1,
    show Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (y : ℂ)) = (Real.cos θ : ℂ) -
      (Real.sin θ : ℂ) * Complex.I by
      simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using hexp_pm (-1)]
  simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_div]
  change ω / (4 * Real.pi * z) * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
      (z / (c - z)) + ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) * (z / (-c - z)) -
      -z ^ 2 * (2 * (Real.cos θ : ℂ) / (z ^ 2 + 4 * Real.pi ^ 2 / ω ^ 2 * (m : ℂ) ^ 2))) = _
  rw [← hden_fac]; field_simp [hω, hz0, hpi, hc1, hc2]
  dsimp [c]; field_simp [hω]; ring_nf; simp only [Complex.I_sq]; ring

end Papers.arxiv_2107_06457
