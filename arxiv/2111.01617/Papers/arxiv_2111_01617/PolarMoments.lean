module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v3), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.PlanarIntegrability

import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Radial Gaussian Moments and Exact Polar Moments

This module computes the exact radial and angular iterated polar integrals of all polynomial-
monomial ground-state products `z^q \bar z^p \Psi_0(z)^2` for arbitrary complex parameters `a`
with `0 < a.re` and arbitrary polynomials `F : Polynomial ℂ` (Section 3.1 of `arXiv:2111.01617v3`).

## Main declarations

- `Papers.arxiv_2111_01617.integral_Ioi_rpow_mul_cexp_neg_mul_sq`: exact complex radial Gaussian
  moment formula `\int_0^\infty r^{2q+1} \exp(-b r^2)\,dr = q! / (2 b^{q+1})`.
- `Papers.arxiv_2111_01617.expTailPoly`, `Papers.arxiv_2111_01617.polarMoment`: degree-truncated
  Taylor polynomial of `\exp(-2(F - F(0)))` and exact polar moment formula.
- `Papers.arxiv_2111_01617.polarIntegral_monomial_psiZero_sq`: exact closed-form evaluation of
  `polarIntegral (z^q \bar z^p \Psi_0(z)^2)` for all `a` with `0 < a.re` and all `F`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:sp}`).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology Real

/-! ### Complex radial Gaussian moments -/

lemma integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ m * Complex.exp (-b * (r : ℂ) ^ 2)) (Set.Ioi 0) := by
  have hreal := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine hreal.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Set.mem_Ioi] at hr
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_cexp_neg_mul_sq, Real.rpow_natCast]

private lemma tendsto_rpow_mul_cexp_neg_mul_sq_atTop {b : ℂ} (hb : 0 < b.re) (m : ℕ) :
    Filter.Tendsto (fun r : ℝ ↦ (r : ℂ) ^ m * Complex.exp (-b * (r : ℂ) ^ 2))
      Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m : ℝ)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hmain : Filter.Tendsto (fun x : ℝ ↦ x ^ (m : ℝ) * Real.exp (-b.re * x ^ 2))
      Filter.atTop (𝓝 0) := ho.tendsto_zero_of_tendsto hlim
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    norm_cexp_neg_mul_sq, Real.rpow_natCast]

/-- Exact complex radial Gaussian moment
`\int_0^\infty r^{2q+1} \exp(-b r^2)\,dr = q! / (2 b^{q+1})` when `0 < b.re`. -/
theorem integral_Ioi_rpow_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) (q : ℕ) :
    ∫ r : ℝ in Set.Ioi 0, (r : ℂ) ^ (2 * q + 1) * Complex.exp (-b * (r : ℂ) ^ 2) =
      (Nat.factorial q : ℂ) / (2 * b ^ (q + 1)) := by
  induction q with
  | zero =>
    have h := integral_mul_cexp_neg_mul_sq hb
    simpa [Nat.factorial_zero, one_div] using h
  | succ q ih =>
    have hb_ne : b ≠ 0 := by
      intro h
      simp [h] at hb
    let g : ℝ → ℂ := fun r ↦ (r : ℂ) ^ (2 * q + 2) * Complex.exp (-b * (r : ℂ) ^ 2)
    let g' : ℝ → ℂ := fun r ↦
      ((2 * (q : ℂ) + 2) * ((r : ℂ) ^ (2 * q + 1) * Complex.exp (-b * (r : ℂ) ^ 2))) -
        (2 * b) * ((r : ℂ) ^ (2 * (q + 1) + 1) * Complex.exp (-b * (r : ℂ) ^ 2))
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' r) r := by
      intro r _
      have hr : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 r :=
        Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (2 * q + 2))
          (((2 * q + 2 : ℕ) : ℂ) * (r : ℂ) ^ (2 * q + 1) * 1) r :=
        hr.pow (2 * q + 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-b * (t : ℂ) ^ 2))
          (Complex.exp (-b * (r : ℂ) ^ 2) * (-b * (((2 : ℕ) : ℂ) * (r : ℂ) ^ 1 * 1))) r :=
        ((hr.pow 2).const_mul (-b)).cexp
      convert h1.mul h2 using 1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_one, mul_one, g']
      ring
    have hg'_int : IntegrableOn g' (Set.Ioi 0) := by
      have hi1 := (integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq hb (2 * q + 1)).const_mul
        (2 * (q : ℂ) + 2)
      have hi2 := (integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq hb (2 * (q + 1) + 1)).const_mul
        (2 * b)
      exact hi1.sub hi2
    have htend : Filter.Tendsto g Filter.atTop (𝓝 0) :=
      tendsto_rpow_mul_cexp_neg_mul_sq_atTop hb (2 * q + 2)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    have hi1 := (integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq hb (2 * q + 1)).const_mul
      (2 * (q : ℂ) + 2)
    have hi2 := (integrableOn_Ioi_rpow_mul_cexp_neg_mul_sq hb (2 * (q + 1) + 1)).const_mul
      (2 * b)
    have hsplit : ∫ r : ℝ in Set.Ioi 0, g' r =
        (2 * (q : ℂ) + 2) *
          (∫ r : ℝ in Set.Ioi 0, (r : ℂ) ^ (2 * q + 1) * Complex.exp (-b * (r : ℂ) ^ 2)) -
        (2 * b) *
          (∫ r : ℝ in Set.Ioi 0,
            (r : ℂ) ^ (2 * (q + 1) + 1) * Complex.exp (-b * (r : ℂ) ^ 2)) := by
      rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    rw [hsplit, ih] at hftc
    have hsolve : (2 * b) *
        (∫ r : ℝ in Set.Ioi 0,
          (r : ℂ) ^ (2 * (q + 1) + 1) * Complex.exp (-b * (r : ℂ) ^ 2)) =
        (2 * (q : ℂ) + 2) * ((Nat.factorial q : ℂ) / (2 * b ^ (q + 1))) :=
      (sub_eq_zero.mp hftc).symm
    have h2b : (2 : ℂ) * b ≠ 0 := mul_ne_zero (by norm_num) hb_ne
    calc ∫ r : ℝ in Set.Ioi 0,
          (r : ℂ) ^ (2 * (q + 1) + 1) * Complex.exp (-b * (r : ℂ) ^ 2)
        = ((2 * (q : ℂ) + 2) * ((Nat.factorial q : ℂ) / (2 * b ^ (q + 1)))) / (2 * b) :=
          (eq_div_iff h2b).mpr (by simpa [mul_comm] using hsolve)
      _ = (Nat.factorial (q + 1) : ℂ) / (2 * b ^ (q + 1 + 1)) := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp [hb_ne]
          ring

/-! ### Taylor truncation of `exp(-2(F - F(0)))` and exact polar moments -/

/-- Degree-truncated Taylor polynomial of `exp(-2 (F - F(0)))`. -/
noncomputable def expTailPoly (F : Polynomial ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    (1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k

lemma expTailPoly_def (F : Polynomial ℂ) (N : ℕ) :
    expTailPoly F N = ∑ k ∈ Finset.range (N + 1),
      (1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k := by rfl

private lemma X_pow_dvd_sub_eval_zero_pow (F : Polynomial ℂ) (k : ℕ) :
    Polynomial.X ^ k ∣ ((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k := by
  have hdvd : Polynomial.X ∣ F - Polynomial.C (F.eval 0) := by
    rw [Polynomial.X_dvd_iff]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hdvd2 : Polynomial.X ∣ (-2 : ℂ) • (F - Polynomial.C (F.eval 0)) := by
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hdvd _
  exact pow_dvd_pow_of_dvd hdvd2 k

private lemma coeff_sub_eval_zero_pow_eq_zero (F : Polynomial ℂ) {k s : ℕ} (hs : s < k) :
    (((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k).coeff s = 0 :=
  (Polynomial.X_pow_dvd_iff.mp (X_pow_dvd_sub_eval_zero_pow F k)) s hs

private lemma expTailPoly_coeff_eq_prefix (F : Polynomial ℂ) {N s : ℕ} (hs : s ≤ N) :
    (expTailPoly F N).coeff s =
      ∑ k ∈ Finset.range (s + 1),
        (1 / (Nat.factorial k : ℂ)) *
          (((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k).coeff s := by
  have hsum : (expTailPoly F N).coeff s =
      ∑ k ∈ Finset.range (N + 1),
        (1 / (Nat.factorial k : ℂ)) *
          (((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k).coeff s := by
    simpa only [expTailPoly, Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul] using
      map_sum (Polynomial.lcoeff ℂ s)
        (fun k ↦ (1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • (F - Polynomial.C (F.eval 0))) ^ k)
        (Finset.range (N + 1))
  rw [hsum]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hs)) fun k hk hnot ↦ ?_).symm
  rw [Finset.mem_range] at hk hnot
  have hlt : s < k := by omega
  rw [coeff_sub_eval_zero_pow_eq_zero F hlt, mul_zero]

/-- Coefficient stability of `expTailPoly F N` in `N`: for `s ≤ N` and `s ≤ M`,
`(expTailPoly F N).coeff s = (expTailPoly F M).coeff s`. -/
lemma expTailPoly_coeff_stable (F : Polynomial ℂ) {N M s : ℕ} (hsN : s ≤ N) (hsM : s ≤ M) :
    (expTailPoly F N).coeff s = (expTailPoly F M).coeff s := by
  rw [expTailPoly_coeff_eq_prefix F hsN, expTailPoly_coeff_eq_prefix F hsM]

@[simp]
lemma expTailPoly_zero_coeff_zero (F : Polynomial ℂ) : (expTailPoly F 0).coeff 0 = 1 := by
  simp [expTailPoly]

/-- Exact derivative identity `(expTailPoly F (N + 1))' = -2 F' * expTailPoly F N`. -/
lemma derivative_expTailPoly (F : Polynomial ℂ) (N : ℕ) :
    Polynomial.derivative (expTailPoly F (N + 1)) =
      (-2 : ℂ) • (Polynomial.derivative F * expTailPoly F N) := by
  let G : Polynomial ℂ := F - Polynomial.C (F.eval 0)
  have hG' : Polynomial.derivative G = Polynomial.derivative F := by
    simp [G]
  have hder : ∀ k : ℕ,
      Polynomial.derivative ((1 / (Nat.factorial (k + 1) : ℂ)) • ((-2 : ℂ) • G) ^ (k + 1)) =
        (-2 : ℂ) • (Polynomial.derivative F *
          ((1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • G) ^ k)) := by
    intro k
    have hfact : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hc : (1 / (Nat.factorial (k + 1) : ℂ)) * ((k + 1 : ℕ) : ℂ) * (-2 : ℂ) =
        (-2 : ℂ) * (1 / (Nat.factorial k : ℂ)) := by
      rw [hfact]; field_simp [hk1_ne, hkf_ne]
    rw [Polynomial.derivative_smul, Polynomial.derivative_pow, Polynomial.derivative_smul, hG',
      Nat.add_sub_cancel]
    simp only [Polynomial.smul_eq_C_mul]
    calc Polynomial.C (1 / (Nat.factorial (k + 1) : ℂ)) *
          (Polynomial.C ((k + 1 : ℕ) : ℂ) * (Polynomial.C (-2) * G) ^ k *
            (Polynomial.C (-2) * Polynomial.derivative F))
        = Polynomial.C ((1 / (Nat.factorial (k + 1) : ℂ)) * ((k + 1 : ℕ) : ℂ) * (-2 : ℂ)) *
            ((Polynomial.C (-2) * G) ^ k * Polynomial.derivative F) := by
          simp only [Polynomial.C_mul]; ring
      _ = Polynomial.C ((-2 : ℂ) * (1 / (Nat.factorial k : ℂ))) *
            ((Polynomial.C (-2) * G) ^ k * Polynomial.derivative F) := by rw [hc]
      _ = Polynomial.C (-2) * (Polynomial.derivative F *
            (Polynomial.C (1 / (Nat.factorial k : ℂ)) * (Polynomial.C (-2) * G) ^ k)) := by
          simp only [Polynomial.C_mul]; ring
  change Polynomial.derivative (∑ k ∈ Finset.range (N + 1 + 1),
    (1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • G) ^ k) =
    (-2 : ℂ) • (Polynomial.derivative F * ∑ k ∈ Finset.range (N + 1),
      (1 / (Nat.factorial k : ℂ)) • ((-2 : ℂ) • G) ^ k)
  rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, Nat.factorial_zero,
    Polynomial.derivative_smul, Polynomial.derivative_one, smul_zero, add_zero]
  simp_rw [hder]
  rw [← Finset.smul_sum, ← Finset.mul_sum]

/-- Closed-form value of `polarIntegral (z^q \bar z^p \Psi_0(z)^2)`. -/
noncomputable def polarMoment (a : ℂ) (F : Polynomial ℂ) (q p : ℕ) : ℂ :=
  if p ≤ q then
    (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) * ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1)) *
      (expTailPoly F (q - p)).coeff (q - p)
  else 0

lemma polarMoment_def (a : ℂ) (F : Polynomial ℂ) (q p : ℕ) :
    polarMoment a F q p =
      if p ≤ q then
        (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) * ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1)) *
          (expTailPoly F (q - p)).coeff (q - p)
      else 0 := by rfl

@[simp]
lemma polarMoment_of_lt (a : ℂ) (F : Polynomial ℂ) {q p : ℕ} (hqp : q < p) :
    polarMoment a F q p = 0 := by
  simp [polarMoment, not_le.mpr hqp]

@[simp]
lemma polarMoment_diag (a : ℂ) (F : Polynomial ℂ) (q : ℕ) :
    polarMoment a F q q =
      (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
        ((Nat.factorial q : ℂ) / (2 * a) ^ (q + 1)) := by
  simp [polarMoment]

lemma polarMoment_zero_zero (a : ℂ) (F : Polynomial ℂ) :
    polarMoment a F 0 0 = (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) / (2 * a) := by
  simp [polarMoment, mul_div_assoc]
  ring

/-! ### Exact angular and iterated polar evaluation of monomials -/

private lemma continuous_poly_eval (Q : Polynomial ℂ) : Continuous (fun w : ℂ ↦ Q.eval w) := by
  have h : (fun w : ℂ ↦ Q.eval w) =
      fun w ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * w ^ k := by
    ext w
    exact Q.eval_eq_sum_range w
  rw [h]
  classical
  induction Finset.range (Q.natDegree + 1) using Finset.induction with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact Continuous.add (continuous_const.mul (continuous_pow k)) ih

private lemma angular_poly_cexp_integral (P : Polynomial ℂ) (r : ℝ) (q p : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
        (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
        P.eval (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      if p ≤ q then
        2 * (Real.pi : ℂ) * (r : ℂ) ^ (2 * q) * P.coeff (q - p)
      else 0 := by
  have hconj (θ : ℝ) :
      conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
  let d : ℕ := max P.natDegree (q - p)
  have hd_ge : P.natDegree ≤ d := le_max_left _ _
  have hqp_le : q - p ≤ d := le_max_right _ _
  have hP_eval (w : ℂ) : P.eval w = ∑ j ∈ Finset.range (d + 1), P.coeff j * w ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd_ge)) fun j hj hnot ↦ ?_
    rw [Finset.mem_range] at hj hnot
    have hlt : P.natDegree < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  have hterm (j : ℕ) (θ : ℝ) :
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
          (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
          (P.coeff j * (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ j) =
        (P.coeff j * (r : ℂ) ^ (q + p + j)) *
          Complex.exp (((q : ℤ) - (p : ℤ) - (j : ℤ)) * (θ : ℂ) * Complex.I) := by
    rw [hconj, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    have hexp :
        Complex.exp ((q : ℂ) * (Complex.I * (θ : ℂ))) *
          (Complex.exp ((p : ℂ) * (-Complex.I * (θ : ℂ))) *
            Complex.exp ((j : ℂ) * (-Complex.I * (θ : ℂ)))) =
          Complex.exp (((q : ℤ) - (p : ℤ) - (j : ℤ)) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((r : ℂ) ^ q * Complex.exp ((q : ℂ) * (Complex.I * (θ : ℂ)))) *
          ((r : ℂ) ^ p * Complex.exp ((p : ℂ) * (-Complex.I * (θ : ℂ)))) *
          (P.coeff j * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * (-Complex.I * (θ : ℂ)))))
        = (P.coeff j * ((r : ℂ) ^ q * (r : ℂ) ^ p * (r : ℂ) ^ j)) *
            (Complex.exp ((q : ℂ) * (Complex.I * (θ : ℂ))) *
              (Complex.exp ((p : ℂ) * (-Complex.I * (θ : ℂ))) *
                Complex.exp ((j : ℂ) * (-Complex.I * (θ : ℂ))))) := by ring
      _ = (P.coeff j * (r : ℂ) ^ (q + p + j)) *
            Complex.exp (((q : ℤ) - (p : ℤ) - (j : ℤ)) * (θ : ℂ) * Complex.I) := by
          rw [hexp, ← pow_add, ← pow_add]
  let f : ℕ → ℝ → ℂ := fun j θ ↦
    (P.coeff j * (r : ℂ) ^ (q + p + j)) *
      Complex.exp ((((q : ℤ) - (p : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hf_cont (j : ℕ) : Continuous (f j) := by
    dsimp only [f]
    fun_prop
  have hs_cont : ∀ s : Finset ℕ, Continuous (fun θ ↦ ∑ j ∈ s, f j θ) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact Continuous.add (hf_cont j) ih
  have hfun :
      (fun θ : ℝ ↦
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
          (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
          P.eval (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
      fun θ : ℝ ↦ ∑ j ∈ Finset.range (d + 1), f j θ := by
    ext θ
    rw [hP_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [f] using hterm j θ
  have hint_sum : ∀ s : Finset ℕ,
      ∫ θ in (-Real.pi)..Real.pi, ∑ j ∈ s, f j θ =
        ∑ j ∈ s, ∫ θ in (-Real.pi)..Real.pi, f j θ := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      rw [intervalIntegral.integral_add ((hf_cont j).intervalIntegrable _ _)
        ((hs_cont s).intervalIntegrable _ _), ih]
  rw [hfun, hint_sum]
  simp_rw [f, intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
  by_cases hpq : p ≤ q
  · simp only [hpq, ↓reduceIte]
    have hmem : q - p ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hqp_le)
    rw [Finset.sum_eq_single (q - p)]
    · have h0 : ((q : ℤ) - (p : ℤ) - ((q - p : ℕ) : ℤ)) = 0 := by omega
      have hpow : q + p + (q - p) = 2 * q := by omega
      simp only [h0, ↓reduceIte, hpow]
      ring
    · intro j _ hjne
      have hnz : ((q : ℤ) - (p : ℤ) - (j : ℤ)) ≠ 0 := by omega
      simp [hnz]
    · intro hnot
      exact absurd hmem hnot
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnz : ((q : ℤ) - (p : ℤ) - (j : ℤ)) ≠ 0 := by omega
    simp [hnz]

lemma angular_psiZero_sq_integral {a : ℂ} (F : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (q p : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi,
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
        (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
        (psiZero a F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ 2 =
      if p ≤ q then
        2 * (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) * (r : ℂ) ^ (2 * q) *
          Complex.exp (-2 * a * (r : ℂ) ^ 2) * (expTailPoly F (q - p)).coeff (q - p)
      else 0 := by
  let G : Polynomial ℂ := (-2 : ℂ) • (F - Polynomial.C (F.eval 0))
  let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hzz (θ : ℝ) : z θ * conj (z θ) = (r : ℂ) ^ 2 := by
    have hconj : conj (z θ) = (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      simp only [z, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    rw [hconj]
    calc (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
        = (r : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-Complex.I * (θ : ℂ))) := by ring
      _ = (r : ℂ) ^ 2 * Complex.exp (Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ)) := by
          rw [Complex.exp_add]
      _ = (r : ℂ) ^ 2 := by simp
  have hpsi (θ : ℝ) :
      (psiZero a F (z θ)) ^ 2 =
        (Complex.exp (-2 * F.eval 0) * Complex.exp (-2 * a * (r : ℂ) ^ 2)) *
          Complex.exp (G.eval (conj (z θ))) := by
    rw [psiZero_apply, ← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have hexp :
        2 * (-(a * (z θ * conj (z θ))) - F.eval (conj (z θ))) =
          (-2 * F.eval 0 + -2 * a * (r : ℂ) ^ 2) + G.eval (conj (z θ)) := by
      rw [hzz θ]
      simp only [G, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_add]
  have hpre :
      (fun θ : ℝ ↦ z θ ^ q * conj (z θ) ^ p * (psiZero a F (z θ)) ^ 2) =
      fun θ : ℝ ↦
        (Complex.exp (-2 * F.eval 0) * Complex.exp (-2 * a * (r : ℂ) ^ 2)) *
          (z θ ^ q * conj (z θ) ^ p * Complex.exp (G.eval (conj (z θ)))) := by
    ext θ
    rw [hpsi θ]
    ring
  rw [hpre, intervalIntegral.integral_const_mul]
  let T : ℕ → ℝ → ℂ := fun k θ ↦
    z θ ^ q * conj (z θ) ^ p * ((G ^ k).eval (conj (z θ)) / (Nat.factorial k : ℂ))
  have htsum_eq (θ : ℝ) :
      z θ ^ q * conj (z θ) ^ p * Complex.exp (G.eval (conj (z θ))) = ∑' k : ℕ, T k θ := by
    have hseries := (NormedSpace.expSeries_div_hasSum_exp (G.eval (conj (z θ)))).mul_left
      (z θ ^ q * conj (z θ) ^ p)
    rw [← Complex.exp_eq_exp_ℂ] at hseries
    simpa [T, Polynomial.eval_pow] using hseries.tsum_eq.symm
  simp_rw [htsum_eq]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  let B : ℝ := ∑ m ∈ Finset.range (G.natDegree + 1), ‖G.coeff m‖ * r ^ m
  have hB_bound (θ : ℝ) : ‖G.eval (conj (z θ))‖ ≤ B := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hnorm : ‖conj (z θ)‖ = r := by
      rw [Complex.norm_conj]
      simp [z, abs_of_pos hr]
    rw [norm_mul, norm_pow, hnorm]
  have hT_cont (k : ℕ) : Continuous (T k) := by
    have hz : Continuous z :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact ((hz.pow q).mul ((conjCLE.continuous.comp hz).pow p)).mul
      (((continuous_poly_eval (G ^ k)).comp (conjCLE.continuous.comp hz)).div_const _)
  have hT_int (k : ℕ) :
      Integrable (T k) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (hT_cont k).integrableOn_Ioc
  have hT_norm_le (k : ℕ) (θ : ℝ) :
      ‖T k θ‖ ≤ r ^ (q + p) * (B ^ k / (Nat.factorial k : ℝ)) := by
    have hnorm : ‖z θ‖ = r := by simp [z, abs_of_pos hr]
    have hnormc : ‖conj (z θ)‖ = r := by rw [Complex.norm_conj, hnorm]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, hnorm, hnormc, ← pow_add,
      Complex.norm_natCast, Polynomial.eval_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hB_bound θ) k) (by positivity)
  have hT_sum :
      Summable fun k : ℕ ↦
        ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖T k θ‖ := by
    have hexp_sum :
        Summable fun k : ℕ ↦ (2 * Real.pi * r ^ (q + p)) * (B ^ k / (Nat.factorial k : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp B).summable.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      norm_nonneg _) (fun k ↦ ?_) hexp_sum
    have hconst := setIntegral_mono_on (hT_int k).norm
      (integrableOn_const (C := r ^ (q + p) * (B ^ k / (Nat.factorial k : ℝ)))
        (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun θ _ ↦ hT_norm_le k θ
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hpi, smul_eq_mul] at hconst
    linarith [hconst]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hT_int hT_sum]
  have hterm_int (k : ℕ) :
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, T k θ =
        (1 / (Nat.factorial k : ℂ)) *
          if p ≤ q then 2 * (Real.pi : ℂ) * (r : ℂ) ^ (2 * q) * (G ^ k).coeff (q - p) else 0 := by
    rw [← intervalIntegral.integral_of_le hpi]
    have hT_rew : T k = fun θ ↦ (1 / (Nat.factorial k : ℂ)) * (z θ ^ q * conj (z θ) ^ p *
        (G ^ k).eval (conj (z θ))) := by
      ext θ
      simp only [T]
      ring
    rw [hT_rew, intervalIntegral.integral_const_mul, angular_poly_cexp_integral (G ^ k) r q p]
  simp_rw [hterm_int]
  by_cases hpq : p ≤ q
  · simp only [hpq, ↓reduceIte]
    have hvanish : ∀ k : ℕ, k ∉ Finset.range (q - p + 1) →
        (1 / (Nat.factorial k : ℂ)) *
          (2 * (Real.pi : ℂ) * (r : ℂ) ^ (2 * q) * (G ^ k).coeff (q - p)) = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [coeff_sub_eval_zero_pow_eq_zero F hk, mul_zero, mul_zero]
    rw [tsum_eq_sum hvanish]
    have hcoeff : (expTailPoly F (q - p)).coeff (q - p) =
        ∑ k ∈ Finset.range (q - p + 1), (1 / (Nat.factorial k : ℂ)) * (G ^ k).coeff (q - p) := by
      simpa only [expTailPoly, G, Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul] using
        map_sum (Polynomial.lcoeff ℂ (q - p))
          (fun k ↦ (1 / (Nat.factorial k : ℂ)) • G ^ k) (Finset.range (q - p + 1))
    simp_rw [mul_left_comm (1 / (Nat.factorial _ : ℂ)) (2 * (Real.pi : ℂ) * (r : ℂ) ^ (2 * q)) _,
      ← Finset.mul_sum]
    rw [← hcoeff]
    ring
  · simp [hpq]

/-- Exact closed-form evaluation of `polarIntegral (z^q \bar z^p \Psi_0(z)^2)` for every
`a` with `0 < a.re` and every polynomial `F : Polynomial ℂ`. -/
theorem polarIntegral_monomial_psiZero_sq {a : ℂ} (ha : 0 < a.re) (F : Polynomial ℂ)
    (q p : ℕ) :
    polarIntegral (fun z ↦ z ^ q * conj z ^ p * (psiZero a F z) ^ 2) = polarMoment a F q p := by
  rw [polarIntegral_def]
  have hcongr :
      Set.EqOn
        (fun r : ℝ ↦ (r : ℂ) *
          ∫ θ in (-Real.pi)..Real.pi,
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ q *
              (conj ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ p *
              (psiZero a F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ 2)
        (fun r : ℝ ↦ if p ≤ q then
            (2 * (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
              (expTailPoly F (q - p)).coeff (q - p)) *
              ((r : ℂ) ^ (2 * q + 1) * Complex.exp (-(2 * a) * (r : ℂ) ^ 2))
          else 0)
        (Set.Ioi 0) := by
    intro r hr
    rw [Set.mem_Ioi] at hr
    dsimp only
    rw [angular_psiZero_sq_integral (a := a) F hr q p]
    split_ifs with hpq
    · have hpow : (r : ℂ) * (r : ℂ) ^ (2 * q) = (r : ℂ) ^ (2 * q + 1) := by ring
      have hexp : (-2 : ℂ) * a * (r : ℂ) ^ 2 = -(2 * a) * (r : ℂ) ^ 2 := by ring
      calc (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) * (r : ℂ) ^ (2 * q) *
            Complex.exp (-2 * a * (r : ℂ) ^ 2) * (expTailPoly F (q - p)).coeff (q - p))
          = (2 * (Real.pi : ℂ) * Complex.exp (-2 * F.eval 0) *
              (expTailPoly F (q - p)).coeff (q - p)) *
              (((r : ℂ) * (r : ℂ) ^ (2 * q)) * Complex.exp (-2 * a * (r : ℂ) ^ 2)) := by ring
        _ = _ := by rw [hpow, hexp]
    · simp
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  by_cases hpq : p ≤ q
  · simp only [hpq, ↓reduceIte, polarMoment]
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_mul_cexp_neg_mul_sq (b := 2 * a) (by simp; linarith) q]
    ring
  · simp only [hpq, ↓reduceIte, polarMoment, MeasureTheory.integral_zero]

end Papers.arxiv_2111_01617
