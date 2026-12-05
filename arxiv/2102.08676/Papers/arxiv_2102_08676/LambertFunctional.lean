module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.BinomialCoeffs
public import Papers.arxiv_2102_08676.LambertSeries
public import Papers.arxiv_2102_08676.HyperbolicSeries
public import PaperLib.Analysis.SectorialCalculus.Sector
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.Analysis.Asymptotics.SectorCauchy
import PaperLib.Analysis.Asymptotics.SectorEulerMaclaurin
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.NumberTheory.ZetaValues

/-!
# Odd Lambert Series Functional Equation and Sectorial Asymptotics of $S_{2m+2}^{(\sinh,1)}$

This module formalizes the divisor-sum $q$-expansion of `lambertSeries`, the modular $S$-transform
functional equation for odd-positive-argument Lambert series $\mathcal{L}_{e^{-\phi}}(2m+1)$, and
the all-orders sectorial Poincaré asymptotic expansion of the odd hyperbolic cosecant series
$S_{2m+2}^{(\sinh,1)}(\phi)$ at $\phi = 0$ (together with factorial divergence of its formal
infinite tail for every $\phi \neq 0$) from M. Buzzegoli, *Functional relations for hyperbolic
cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08676».lambertSeries_natCast_eq_tsum_sigma`: divisor-sum $q$-expansion
  $\mathcal{L}_q(m) = \sum_{n \ge 1} \sigma_m(n) q^n$ for $\|q\| < 1$.
* `Papers.«arxiv-2102.08676».lambertSeries_exp_neg_odd_functional_eq`,
  `lambertSeries_exp_neg_reSign_mul_odd_functional_eq`: functional equation of
  $\mathcal{L}_{e^{-\phi}}(2m+1)$ on $\mathrm{Re}(\phi) > 0$ and its $\mathrm{Re}(\phi) \neq 0$
  extension via $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$.
* `Papers.«arxiv-2102.08676».asympSinhPartialSum`: $K$-term Poincaré partial sum of the asymptotic
  series for $S_{2m+2}^{(\sinh,1)}(\phi)$.
* `Papers.«arxiv-2102.08676».pow_mul_lambertSeries_exp_neg_even_isBigO`: sectorial all-orders
  Poincaré asymptotic expansion of $\phi^{2i+1} \mathcal{L}_{e^{-\phi}}(2i)$ ($i \ge 1$).
* `Papers.«arxiv-2102.08676».hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_openSector`,
  `hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_doubleSector`,
  `hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO`: all-orders sectorial Poincaré
  asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ on single and double open sectors.
* `Papers.«arxiv-2102.08676».not_summable_asympSinh_series_of_ne_zero`,
  `not_tendsto_asympSinhPartialSum_one_of_ne_zero`: factorial divergence of the formal $k$-series
  for $A_4^{(\sinh,1)}(\phi)$ at every $\phi \neq 0$.

## Source correspondence

* `thm:funcrelLambert` / `eq:LambertRelPosOdd`, `eq:funcrelL`:
  `lambertSeries_natCast_eq_tsum_sigma`, `lambertSeries_exp_neg_odd_functional_eq`,
  `lambertSeries_exp_neg_reSign_mul_odd_functional_eq`.
* `prop:AsymS` (second part) / `eq:AsymSSinh`, `exppolygammaesp`: `asympSinhPartialSum`,
  `asympSinhPartialSum_eq_sum_range`, `pow_mul_lambertSeries_exp_neg_even_isBigO`,
  `hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO`.

## Formalization notes

* In `prop:AsymS` (`eq:AsymSSinh`), $A_{2m+2}^{(\sinh,1)}(\phi)$ is referred to as a polynomial,
  whereas its $k$-series has non-terminating even-Bernoulli coefficients whose $k$-th summand grows
  factorially for every $\phi \neq 0$; `not_summable_asympSinh_series_of_ne_zero` and
  `not_tendsto_asympSinhPartialSum_one_of_ne_zero` prove divergence at $m = 1$ for all
  $\phi \neq 0$, while `hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO` establishes the
  sharp all-orders sectorial Poincaré asymptotic expansion.
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators MatrixGroups Nat Topology
open Filter Set Asymptotics

/-! ### Divisor-sum $q$-expansion of the Lambert series -/

/-- For every natural exponent $m \in \mathbb{N}$ and $q \in \mathbb{C}$ with $\|q\| < 1$, the
Lambert series $\mathcal{L}_q(m)$ equals the divisor-power generating series
$\sum_{n=1}^\infty \sigma_m(n) q^n$. -/
theorem lambertSeries_natCast_eq_tsum_sigma (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    lambertSeries q (m : ℂ) = ∑' n : ℕ+, (ArithmeticFunction.sigma m n : ℂ) * q ^ (n : ℕ) := by
  rw [lambertSeries_natCast, ← tsum_pow_div_one_sub_eq_tsum_sigma hq m,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (n : ℂ) ^ m * q ^ n / (1 - q ^ n))]

/-! ### Modular functional equation for odd-argument Lambert series -/

private noncomputable def upperHalfPlaneOfRePos {ϕ : ℂ} (hϕ : 0 < ϕ.re) : UpperHalfPlane :=
  ⟨Complex.I * ϕ / (2 * (Real.pi : ℂ)), by
    have hdiv : Complex.I * ϕ / (2 * (Real.pi : ℂ)) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (Complex.I * ϕ) := by
      rw [div_eq_mul_inv, mul_comm]; push_cast; rfl
    rw [hdiv]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, add_zero]
    exact mul_pos (inv_pos.mpr Real.two_pi_pos) hϕ⟩

private lemma coe_upperHalfPlaneOfRePos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    ((upperHalfPlaneOfRePos hϕ : UpperHalfPlane) : ℂ) = Complex.I * ϕ / (2 * (Real.pi : ℂ)) := rfl

private lemma two_pi_I_mul_upperHalfPlaneOfRePos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    2 * (Real.pi : ℂ) * Complex.I * (upperHalfPlaneOfRePos hϕ : ℂ) = -ϕ := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [coe_upperHalfPlaneOfRePos]
  calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ϕ / (2 * (Real.pi : ℂ)))
      = Complex.I ^ 2 * ϕ * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) := by ring
    _ = -ϕ := by rw [div_self hpi, mul_one, Complex.I_sq, neg_one_mul]

private lemma two_pi_I_mul_S_smul_upperHalfPlaneOfRePos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    2 * (Real.pi : ℂ) * Complex.I *
        ((ModularGroup.S • upperHalfPlaneOfRePos hϕ : UpperHalfPlane) : ℂ) =
      -4 * (Real.pi : ℂ) ^ 2 / ϕ := by
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ by simp [h] at hϕ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_upperHalfPlaneOfRePos]
  field_simp [hϕ_ne, hpi, Complex.I_ne_zero]; norm_num

private lemma norm_exp_neg_lt_one_of_re_pos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    ‖Complex.exp (-ϕ)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff, neg_lt_zero]; exact hϕ

private lemma norm_exp_neg_four_pi_sq_div_lt_one {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    ‖Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ)‖ < 1 := by
  have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one (ModularGroup.S • upperHalfPlaneOfRePos hϕ)
  rwa [two_pi_I_mul_S_smul_upperHalfPlaneOfRePos hϕ] at h

private lemma bernoulli_two_mul_add_two_ne_zero (m : ℕ) :
    (bernoulli (2 * m + 2) : ℂ) ≠ 0 := by
  intro hb
  have hzeta := riemannZeta_two_mul_nat (Nat.succ_ne_zero m)
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, hb, mul_zero, zero_div] at hzeta
  refine riemannZeta_ne_zero_of_one_lt_re ?_ hzeta
  have hre : ((2 : ℂ) * ((m + 1 : ℕ) : ℂ)).re = (2 * (m + 1) : ℝ) := by simp
  rw [hre]; exact_mod_cast (show 1 < 2 * (m + 1) by omega)

private lemma pow_upperHalfPlaneOfRePos_even {ϕ : ℂ} (hϕ : 0 < ϕ.re) (m : ℕ) :
    ((upperHalfPlaneOfRePos hϕ : ℂ)) ^ (2 * m + 2) =
      -(-1 : ℂ) ^ m * (ϕ / (2 * (Real.pi : ℂ))) ^ (2 * m + 2) := by
  rw [coe_upperHalfPlaneOfRePos, show Complex.I * ϕ / (2 * (Real.pi : ℂ)) =
      Complex.I * (ϕ / (2 * (Real.pi : ℂ))) by ring, mul_pow,
    show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul Complex.I 2 (m + 1), Complex.I_sq, pow_succ]
  ring

/-- Modular functional equation of the odd-positive-argument Lambert series: for every $m \ge 0$
and $\phi \in \mathbb{C}$ with $\mathrm{Re}(\phi) > 0$,
$\mathcal{L}_{e^{-\phi}}(2m+1) = -(-1)^m (2\pi/\phi)^{2m+2} \mathcal{L}_{e^{-4\pi^2/\phi}}(2m+1)
- \delta_{m,0}/(2\phi) + \frac{B_{2m+2}}{2(2m+2)}\bigl(1 + (-1)^m (2\pi)^{2m+2}/\phi^{2m+2}\bigr)$.
-/
theorem lambertSeries_exp_neg_odd_functional_eq (m : ℕ) {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    lambertSeries (Complex.exp (-ϕ)) (2 * m + 1 : ℂ) =
      -(-1 : ℂ) ^ m * (2 * (Real.pi : ℂ) / ϕ) ^ (2 * m + 2) *
          lambertSeries (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ)) (2 * m + 1 : ℂ) -
        (if m = 0 then 1 / (2 * ϕ) else 0) +
        (1 / 2 : ℂ) * ((bernoulli (2 * m + 2) : ℂ) / ((2 * m + 2 : ℕ) : ℂ)) *
          (1 + (-1 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (2 * m + 2) / ϕ ^ (2 * m + 2)) := by
  set z := upperHalfPlaneOfRePos hϕ
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ by simp [h] at hϕ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) = Complex.exp (-ϕ) := by
    rw [two_pi_I_mul_upperHalfPlaneOfRePos hϕ]
  have hSz_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((ModularGroup.S • z : UpperHalfPlane) : ℂ)) =
        Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ) := by
    rw [two_pi_I_mul_S_smul_upperHalfPlaneOfRePos hϕ]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hG2_z := EisensteinSeries.G2_eq_tsum_cexp z
    have hG2_Sz := EisensteinSeries.G2_eq_tsum_cexp (ModularGroup.S • z)
    rw [hz_exp, ← lambertSeries_natCast_eq_tsum_sigma 1 (norm_exp_neg_lt_one_of_re_pos hϕ),
      riemannZeta_two, Nat.cast_one] at hG2_z
    rw [hSz_exp, ← lambertSeries_natCast_eq_tsum_sigma 1
      (norm_exp_neg_four_pi_sq_div_lt_one hϕ), riemannZeta_two, Nat.cast_one] at hG2_Sz
    set L₁ := lambertSeries (Complex.exp (-ϕ)) 1
    set L₂ := lambertSeries (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ)) 1
    have hz_sq_inv : ((z : ℂ) ^ 2)⁻¹ = -4 * (Real.pi : ℂ) ^ 2 / ϕ ^ 2 := by
      have h0 := pow_upperHalfPlaneOfRePos_even hϕ 0
      simp only [Nat.mul_zero, zero_add, pow_zero] at h0
      rw [h0]; field_simp [hϕ_ne, hpi]; ring
    have hz_pole : -2 * (Real.pi : ℂ) * Complex.I / (z : ℂ) = -4 * (Real.pi : ℂ) ^ 2 / ϕ := by
      rw [coe_upperHalfPlaneOfRePos hϕ]; field_simp [hϕ_ne, hpi, Complex.I_ne_zero]; norm_num
    have hS := EisensteinSeries.G2_S_transform z
    rw [hG2_z, hG2_Sz, hz_sq_inv, hz_pole] at hS
    simp only [↓reduceIte, zero_add, pow_zero, Nat.cast_zero, mul_zero, bernoulli_two,
      Rat.cast_inv, Rat.cast_ofNat, Nat.cast_ofNat]
    change L₁ = -1 * (2 * (Real.pi : ℂ) / ϕ) ^ 2 * L₂ - 1 / (2 * ϕ) +
      1 / 2 * (6⁻¹ / 2) * (1 + 1 * (2 * (Real.pi : ℂ)) ^ 2 / ϕ ^ 2)
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-8 : ℂ) ≠ 0)
      (mul_ne_zero (pow_ne_zero 2 hpi) (pow_ne_zero 2 hϕ_ne)))
    field_simp [hϕ_ne, hpi] at hS ⊢
    linear_combination (1 / 2 : ℂ) * hS
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    set k : ℕ := 2 * m + 2
    have hk : 3 ≤ k := by omega
    have hk2 : Even k := ⟨m + 1, by omega⟩
    have hEz := EisensteinSeries.q_expansion_bernoulli hk hk2 z
    have hESz := EisensteinSeries.q_expansion_bernoulli hk hk2 (ModularGroup.S • z)
    simp_rw [zpow_natCast] at hEz hESz
    rw [hz_exp, show k - 1 = 2 * m + 1 by omega,
      ← lambertSeries_natCast_eq_tsum_sigma (2 * m + 1) (norm_exp_neg_lt_one_of_re_pos hϕ),
      Nat.cast_add (2 * m) 1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hEz
    rw [hSz_exp, show k - 1 = 2 * m + 1 by omega, ← lambertSeries_natCast_eq_tsum_sigma (2 * m + 1)
      (norm_exp_neg_four_pi_sq_div_lt_one hϕ), Nat.cast_add (2 * m) 1, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hESz
    have : SlashInvariantFormClass (ModularForm 𝒮ℒ k) (CongruenceSubgroup.Gamma 1) k :=
      CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
    have hmod := SlashInvariantForm.slash_action_eqn_SL'' (ModularForm.E hk)
      (CongruenceSubgroup.mem_Gamma_one ModularGroup.S) z
    rw [ModularGroup.denom_S, zpow_natCast, hEz, hESz, pow_upperHalfPlaneOfRePos_even hϕ m] at hmod
    set L₁ := lambertSeries (Complex.exp (-ϕ)) (2 * (m : ℂ) + 1)
    set L₂ := lambertSeries (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ)) (2 * (m : ℂ) + 1)
    set P := (2 * (Real.pi : ℂ)) ^ k
    set Q := ϕ ^ k
    set s := (-1 : ℂ) ^ m
    have hP : P ≠ 0 := pow_ne_zero k (mul_ne_zero two_ne_zero hpi)
    have hQ : Q ≠ 0 := pow_ne_zero k hϕ_ne
    have hBk : (bernoulli k : ℂ) ≠ 0 := bernoulli_two_mul_add_two_ne_zero m
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs_sq : s * s = 1 := by dsimp [s]; rw [← mul_pow]; norm_num
    change 1 - 2 * (k : ℂ) / (bernoulli k : ℂ) * L₂ =
      -s * (ϕ / (2 * (Real.pi : ℂ))) ^ k * (1 - 2 * (k : ℂ) / (bernoulli k : ℂ) * L₁) at hmod
    rw [div_pow] at hmod
    change 1 - 2 * (k : ℂ) / (bernoulli k : ℂ) * L₂ =
      -s * (Q / P) * (1 - 2 * (k : ℂ) / (bernoulli k : ℂ) * L₁) at hmod
    simp only [hm0, ↓reduceIte, sub_zero]
    change L₁ = -s * (2 * (Real.pi : ℂ) / ϕ) ^ k * L₂ +
      (1 / 2 : ℂ) * ((bernoulli k : ℂ) / (k : ℂ)) * (1 + s * P / Q)
    rw [div_pow]
    change L₁ = -s * (P / Q) * L₂ + (1 / 2 : ℂ) * ((bernoulli k : ℂ) / (k : ℂ)) * (1 + s * P / Q)
    field_simp [hP, hQ, hBk, hk_ne] at hmod ⊢
    linear_combination -s * hmod - Q * (2 * (k : ℂ) * L₁ - (bernoulli k : ℂ)) * hs_sq

/-- Scaling by a positive real numerator preserves `reSign` under complex division:
$\mathrm{sgn}(\mathrm{Re}(c / \phi)) = \mathrm{sgn}(\mathrm{Re}(\phi))$ for $c > 0$. -/
lemma reSign_ofReal_pos_div {c : ℝ} (hc : 0 < c) (ϕ : ℂ) :
    reSign ((c : ℂ) / ϕ) = reSign ϕ := by
  rw [div_eq_mul_inv, reSign_def]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← reSign_inv ϕ, reSign_def]
  rcases lt_trichotomy ϕ⁻¹.re 0 with h | h | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc h), Real.sign_of_neg h]
  · simp [h]
  · rw [Real.sign_of_pos (mul_pos hc h), Real.sign_of_pos h]

/-- Sign invariance $\mathrm{sgn}(\mathrm{Re}(4\pi^2 / \phi)) = \mathrm{sgn}(\mathrm{Re}(\phi))$. -/
@[simp, grind =]
lemma reSign_four_mul_pi_sq_div (ϕ : ℂ) :
    reSign (4 * (Real.pi : ℂ) ^ 2 / ϕ) = reSign ϕ := by
  have hcast : (4 * (Real.pi : ℂ) ^ 2) = (((4 * Real.pi ^ 2 : ℝ)) : ℂ) := by push_cast; rfl
  rw [hcast]; exact reSign_ofReal_pos_div (by positivity) ϕ

/-- Two-sided $\mathrm{Re}(\phi) \neq 0$ functional equation for
$\mathcal{L}_{e^{-\sigma\phi}}(2m+1)$, where $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$. -/
theorem lambertSeries_exp_neg_reSign_mul_odd_functional_eq (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * m + 1 : ℂ) =
      -(-1 : ℂ) ^ m * (2 * (Real.pi : ℂ) / ϕ) ^ (2 * m + 2) *
          lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
            (2 * m + 1 : ℂ) -
        (if m = 0 then (reSign ϕ : ℂ) / (2 * ϕ) else 0) +
        (1 / 2 : ℂ) * ((bernoulli (2 * m + 2) : ℂ) / ((2 * m + 2 : ℕ) : ℂ)) *
          (1 + (-1 : ℂ) ^ m * (2 * (Real.pi : ℂ)) ^ (2 * m + 2) / ϕ ^ (2 * m + 2)) := by
  set σc : ℂ := (reSign ϕ : ℂ)
  have hσ_re : 0 < (σc * ϕ).re := by rw [re_reSign_mul]; exact abs_pos.mpr hϕ
  have hσ_sq : σc ^ 2 = 1 := by
    dsimp [σc]; rw [← Complex.ofReal_pow, reSign_sq_of_re_ne_zero hϕ, Complex.ofReal_one]
  have hσ_ne : σc ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ_sq; exact zero_ne_one hσ_sq
  have hσ_even : σc ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, hσ_sq, one_pow]
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  have hfunc := lambertSeries_exp_neg_odd_functional_eq m hσ_re
  have hexp1 : -(σc * ϕ) = -σc * ϕ := (neg_mul σc ϕ).symm
  have hexp2 : -4 * (Real.pi : ℂ) ^ 2 / (σc * ϕ) = -σc * (4 * (Real.pi : ℂ) ^ 2 / ϕ) := by
    field_simp [hσ_ne, hϕ_ne]; rw [hσ_sq]
  have hpow1 : (2 * (Real.pi : ℂ) / (σc * ϕ)) ^ (2 * m + 2) =
      (2 * (Real.pi : ℂ) / ϕ) ^ (2 * m + 2) := by
    rw [div_mul_eq_div_div, div_pow, div_pow, hσ_even, div_one, ← div_pow]
  have hpow2 : (σc * ϕ) ^ (2 * m + 2) = ϕ ^ (2 * m + 2) := by rw [mul_pow, hσ_even, one_mul]
  have hpole : (if m = 0 then 1 / (2 * (σc * ϕ)) else (0 : ℂ)) =
      if m = 0 then σc / (2 * ϕ) else 0 := by
    split_ifs with hm
    · field_simp [hσ_ne, hϕ_ne]; rw [hσ_sq]
    · rfl
  rw [hexp1, hexp2, hpow1, hpow2, hpole] at hfunc
  exact hfunc

/-! ### Sectorial all-orders Poincaré expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ -/

/-- The $K$-term Poincaré partial sum of the asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$
at $\phi = 0$. -/
noncomputable def asympSinhPartialSum (m K : ℕ) (ϕ : ℂ) : ℂ :=
  -((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
      (∑ i ∈ Finset.Icc 1 m,
        (binomLinCoeffD m (2 * i) : ℂ) * (Real.polygamma (2 * i) 1 : ℂ) *
          ϕ ^ (2 * m + 1 - 2 * i)) -
    ((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
      ∑ i ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range K,
        (binomLinCoeffD m (2 * i) : ℂ) *
          ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
            (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
          ϕ ^ (2 * m + 2 * k + 1)

/-- Definitional unfolding of `asympSinhPartialSum`. -/
lemma asympSinhPartialSum_def (m K : ℕ) (ϕ : ℂ) :
    asympSinhPartialSum m K ϕ =
      -((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
          (∑ i ∈ Finset.Icc 1 m,
            (binomLinCoeffD m (2 * i) : ℂ) * (Real.polygamma (2 * i) 1 : ℂ) *
              ϕ ^ (2 * m + 1 - 2 * i)) -
        ((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
          ∑ i ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range K,
            (binomLinCoeffD m (2 * i) : ℂ) *
              ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
              ϕ ^ (2 * m + 2 * k + 1) := rfl

/-- At $m = 0$, the index range $\{1, \dots, 0\}$ is empty so `asympSinhPartialSum 0 K ϕ = 0`. -/
@[simp, grind =]
lemma asympSinhPartialSum_zero_left (K : ℕ) (ϕ : ℂ) : asympSinhPartialSum 0 K ϕ = 0 := by
  simp [asympSinhPartialSum]

/-- At $\phi = 0$, `asympSinhPartialSum m K 0 = 0`. -/
@[simp, grind =]
lemma asympSinhPartialSum_apply_zero (m K : ℕ) : asympSinhPartialSum m K 0 = 0 := by
  rw [asympSinhPartialSum, Finset.sum_eq_zero fun i hi ↦ by
      have := (Finset.mem_Icc.mp hi).2; rw [zero_pow (by omega), mul_zero],
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [zero_pow (by omega), mul_zero], mul_zero, mul_zero, sub_zero]

/-- `asympSinhPartialSum m K` is an odd function of $\phi$. -/
@[simp, grind =]
lemma asympSinhPartialSum_neg (m K : ℕ) (ϕ : ℂ) :
    asympSinhPartialSum m K (-ϕ) = -asympSinhPartialSum m K ϕ := by
  rw [asympSinhPartialSum, asympSinhPartialSum]
  have h (a b c d e : ℂ) (h1 : b = -d) (h2 : c = -e) : -a * b - a * c = -(-a * d - a * e) := by
    rw [h1, h2]; ring
  refine h _ _ _ _ _ ?_ ?_
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (Finset.mem_Icc.mp hi).2
    rw [Odd.neg_pow ⟨m - i, by omega⟩]; ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Odd.neg_pow ⟨m + k, by ring⟩]; ring

/-- For $m \ge 1$, summing over $i \in \{1, \dots, m\}$ in `asympSinhPartialSum` agrees with
summing over $i \in \{0, \dots, m\}$ because $d_0^{(m)} = 0$. -/
theorem asympSinhPartialSum_eq_sum_range {m : ℕ} (hm : 1 ≤ m) (K : ℕ) (ϕ : ℂ) :
    asympSinhPartialSum m K ϕ =
      -((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
          (∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffD m (2 * i) : ℂ) * (Real.polygamma (2 * i) 1 : ℂ) *
              ϕ ^ (2 * m + 1 - 2 * i)) -
        ((2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)) *
          ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range K,
            (binomLinCoeffD m (2 * i) : ℂ) *
              ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
              ϕ ^ (2 * m + 2 * k + 1) := by
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hd0 : (binomLinCoeffD m (2 * 0) : ℂ) = 0 := by
    simp [binomLinCoeffD_zero_right_of_pos hm]
  have hk0 : (∑ k ∈ Finset.range K,
      (binomLinCoeffD m (2 * 0) : ℂ) *
        ((bernoulli (2 * 0 + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
          (((2 * 0 + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
        ϕ ^ (2 * m + 2 * k + 1)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [hd0, zero_mul, zero_mul]
  rw [asympSinhPartialSum, hrange, Finset.sum_insert h0_not_mem, Finset.sum_insert h0_not_mem,
    hk0, hd0, zero_mul, zero_mul, zero_add, zero_add]

private noncomputable def lambertEvenKernel (i : ℕ) (w : ℂ) : ℂ :=
  w ^ (2 * i - 1) * Bernoulli.bernoulliGenKernel 0 w

private lemma lambertEvenKernel_zero {i : ℕ} (hi : 1 ≤ i) : lambertEvenKernel i 0 = 0 := by
  simp [lambertEvenKernel, zero_pow (by omega : 2 * i - 1 ≠ 0)]

private lemma lambertEvenKernel_of_ne_zero {i : ℕ} (hi : 1 ≤ i) {w : ℂ} (hw : w ≠ 0) :
    lambertEvenKernel i w = w ^ (2 * i) / (Complex.exp w - 1) := by
  rw [lambertEvenKernel, Bernoulli.bernoulliGenKernel_of_ne_zero 0 hw, zero_mul, Complex.exp_zero,
    mul_one, ← mul_div_assoc, ← pow_succ, show 2 * i - 1 + 1 = 2 * i by omega]

private lemma cexp_sub_one_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : Complex.exp w - 1 ≠ 0 :=
  fun h ↦ hw.ne' <| Real.exp_injective <| by
    have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h)
    rwa [Complex.norm_exp, norm_one, ← Real.exp_zero] at hnorm

private lemma lambertEvenKernel_of_re_pos {i : ℕ} (hi : 1 ≤ i) {w : ℂ} (hw : 0 < w.re) :
    lambertEvenKernel i w = w ^ (2 * i) * Complex.exp (-w) / (1 - Complex.exp (-w)) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsub1 : Complex.exp w - 1 ≠ 0 := cexp_sub_one_ne_zero_of_re_pos hw
  have hsub2 : 1 - Complex.exp (-w) ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have hnorm := congrArg (‖·‖) h.symm
    rw [Complex.norm_exp, Complex.neg_re, norm_one, ← Real.exp_zero] at hnorm
    linarith [Real.exp_injective hnorm]
  rw [lambertEvenKernel_of_ne_zero hi hw0, div_eq_div_iff hsub1 hsub2]
  calc w ^ (2 * i) * (1 - Complex.exp (-w))
      = w ^ (2 * i) * (Complex.exp (-w) * (Complex.exp w - 1)) := by
        congr 1; rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    _ = w ^ (2 * i) * Complex.exp (-w) * (Complex.exp w - 1) := by ring

private lemma differentiableOn_lambertEvenKernel {i : ℕ} (hi : 1 ≤ i) :
    DifferentiableOn ℂ (lambertEvenKernel i)
      (Metric.ball (0 : ℂ) Real.pi ∪ {w : ℂ | 0 < w.re}) := by
  have hopen_re : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  intro z hz
  rcases hz with hzb | hzr
  · have hz2pi : ‖z‖ < 2 * Real.pi := by
      rw [Metric.mem_ball, dist_zero_right] at hzb; linarith [Real.pi_pos]
    exact ((differentiableAt_id.pow (2 * i - 1)).mul
      (Bernoulli.differentiableAt_bernoulliGenKernel 0 hz2pi)).differentiableWithinAt
  · have hev : lambertEvenKernel i =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ (2 * i) / (Complex.exp w - 1) := by
      filter_upwards [hopen_re.mem_nhds hzr] with w hw
      exact lambertEvenKernel_of_ne_zero hi (fun h ↦ by simp [h] at hw)
    exact (DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_id.pow (2 * i)).div
        (Complex.differentiableAt_exp.sub (differentiableAt_const 1))
        (cexp_sub_one_ne_zero_of_re_pos hzr)) hev).differentiableWithinAt

private lemma isSectorRapidDecay_lambertEvenKernel {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) :
    Asymptotics.IsSectorRapidDecay δ (lambertEvenKernel i) := by
  let δ' : ℝ := δ / 2
  have hδ'0 : 0 < δ' := half_pos hδ0
  have hδ'δ : δ' < δ := half_lt_self hδ0
  have hδ' : δ' < Real.pi / 2 := hδ'δ.trans hδ
  let V : Set ℂ := Metric.ball (0 : ℂ) Real.pi ∪ {w : ℂ | 0 < w.re}
  have hsub : Metric.ball (0 : ℂ) Real.pi ∪ Complex.openSector (Real.pi / 2 - δ') ⊆ V :=
    union_subset_union_right _ fun w hw ↦
      ((Complex.mem_openSector_pi_div_two_sub_iff hδ'0 hδ').mp hw).1
  have hcb : Metric.closedBall (0 : ℂ) (Real.pi / 2) ⊆ V := fun w hw ↦ Or.inl <| by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]; linarith [Real.pi_pos]
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0 : ℂ) (Real.pi / 2)).image_of_continuousOn
    ((differentiableOn_lambertEvenKernel hi).continuousOn.mono hcb).norm).bddAbove
  set B₁ : ℝ := max B₀ 0
  set α : ℝ := Real.sin δ'
  have hα : 0 < α := Real.sin_pos_of_pos_of_lt_pi hδ'0 (by linarith [Real.pi_pos])
  set β : ℝ := α * (Real.pi / 2)
  have hβ : 0 < β := mul_pos hα (half_pos Real.pi_pos)
  have h1_sub : 0 < 1 - Real.exp (-β) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
  let M₁ : ℝ := B₁ * Real.exp (Real.pi / 4)
  let M₂ : ℝ := (2 / α) ^ (2 * i) * ((2 * i).factorial : ℝ) / (1 - Real.exp (-β))
  refine Asymptotics.isSectorRapidDecay_of_openSector_exp_re_bound hδ'0 hδ'δ hδ Real.pi_pos hsub
    (differentiableOn_lambertEvenKernel hi) ⟨max M₁ M₂, 1 / 2, by norm_num, fun w hw ↦ ?_⟩
  have hw_re : 0 < w.re := ((Complex.mem_openSector_pi_div_two_sub_iff hδ'0 hδ').mp hw).1
  by_cases hnorm : ‖w‖ ≤ Real.pi / 2
  · have hfw : ‖lambertEvenKernel i w‖ ≤ B₁ :=
      (hB₀ ⟨w, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, rfl⟩).trans
        (le_max_left _ _)
    have hre_le : w.re ≤ Real.pi / 2 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm w).trans hnorm)
    calc ‖lambertEvenKernel i w‖ ≤ B₁ := hfw
      _ = M₁ * Real.exp (-(Real.pi / 4)) := by
        dsimp [M₁]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ M₁ * Real.exp (-(1 / 2) * w.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by dsimp [M₁]; positivity)
      _ ≤ max M₁ M₂ * Real.exp (-(1 / 2) * w.re) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hnorm
    have hre_lb : α * ‖w‖ ≤ w.re := Complex.sin_mul_norm_le_re_of_mem_openSector hδ'0.le hδ' hw
    have hβ_lt_re : β < w.re := (mul_lt_mul_of_pos_left hnorm hα).trans_le hre_lb
    have hw_ub : ‖w‖ ≤ α⁻¹ * w.re := Complex.norm_le_inv_sin_mul_re_of_mem_openSector hδ'0 hδ' hw
    rw [lambertEvenKernel_of_re_pos hi hw_re, norm_div, norm_mul, norm_pow, Complex.norm_exp,
      Complex.neg_re]
    have hden_lb : 1 - Real.exp (-β) ≤ ‖(1 : ℂ) - Complex.exp (-w)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-w))
      rw [norm_one, Complex.norm_exp, Complex.neg_re] at htri
      linarith [Real.exp_le_exp.mpr (by linarith : -w.re ≤ -β)]
    have hnum_ub : ‖w‖ ^ (2 * i) ≤
        (2 / α) ^ (2 * i) * ((2 * i).factorial : ℝ) * Real.exp (w.re / 2) := by
      have hpow1 : ‖w‖ ^ (2 * i) ≤ (α⁻¹ * w.re) ^ (2 * i) :=
        pow_le_pow_left₀ (norm_nonneg w) hw_ub (2 * i)
      have hsplit : (α⁻¹ * w.re) ^ (2 * i) = (2 / α) ^ (2 * i) * (w.re / 2) ^ (2 * i) := by
        rw [← mul_pow]; congr 1; ring
      have hfac := Real.pow_div_factorial_le_exp (w.re / 2) (by positivity) (2 * i)
      rw [div_le_iff₀ (by positivity)] at hfac
      calc ‖w‖ ^ (2 * i) ≤ (2 / α) ^ (2 * i) * (w.re / 2) ^ (2 * i) := hpow1.trans_eq hsplit
        _ ≤ (2 / α) ^ (2 * i) * (Real.exp (w.re / 2) * ((2 * i).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (2 / α) ^ (2 * i) * ((2 * i).factorial : ℝ) * Real.exp (w.re / 2) := by ring
    calc ‖w‖ ^ (2 * i) * Real.exp (-w.re) / ‖(1 : ℂ) - Complex.exp (-w)‖
        ≤ ((2 / α) ^ (2 * i) * ((2 * i).factorial : ℝ) * Real.exp (w.re / 2) *
            Real.exp (-w.re)) / (1 - Real.exp (-β)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hnum_ub (Real.exp_pos _).le) h1_sub hden_lb
      _ = M₂ * Real.exp (-(1 / 2) * w.re) := by
        dsimp [M₂]; rw [mul_assoc _ (Real.exp (w.re / 2)), ← Real.exp_add,
          show w.re / 2 + -w.re = -(1 / 2) * w.re by ring]; ring
      _ ≤ max M₁ M₂ * Real.exp (-(1 / 2) * w.re) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma tsum_lambertEvenKernel_eq {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) {ϕ : ℂ} (hϕ : ϕ ∈ Complex.openSector (Real.pi / 2 - δ)) :
    (∑' n : ℕ, lambertEvenKernel i (ϕ * ((n : ℂ) + ((0 : ℝ) : ℂ)))) =
      ϕ ^ (2 * i) * lambertSeries (Complex.exp (-ϕ)) (2 * i) := by
  have hϕ_re : 0 < ϕ.re := ((Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ).mp hϕ).1
  have hrapid := isSectorRapidDecay_lambertEvenKernel hi hδ0 hδ
  have hsum := Asymptotics.summable_shifted_of_openSector_bound (hrapid.deriv_bound 0) hϕ 0
  simp only [iteratedDeriv_zero] at hsum
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Complex.ofReal_zero, add_zero, mul_zero, lambertEvenKernel_zero hi,
    zero_add]
  rw [show (2 * (i : ℂ)) = ((2 * i : ℕ) : ℂ) by push_cast; rfl, lambertSeries_natCast,
    ← tsum_mul_left]
  congr 1 with k
  have hk_re : 0 < (ϕ * ((k + 1 : ℕ) : ℂ)).re := by
    rw [mul_comm, Complex.mul_re]
    have h1 : (((k + 1 : ℕ) : ℂ)).re = ((k + 1 : ℕ) : ℝ) ∧ (((k + 1 : ℕ) : ℂ)).im = 0 := by simp
    rw [h1.1, h1.2, zero_mul, sub_zero]; positivity
  rw [lambertEvenKernel_of_re_pos hi hk_re, mul_pow, ← Complex.exp_nat_mul,
    show ((k + 1 : ℕ) : ℂ) * -ϕ = -(ϕ * ((k + 1 : ℕ) : ℂ)) by ring]; ring

private lemma integral_lambertEvenKernel_Ioi {i : ℕ} (hi : 1 ≤ i) :
    ∫ x in Set.Ioi (0 : ℝ), lambertEvenKernel i (x : ℂ) = -(Real.polygamma (2 * i) 1 : ℂ) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ lambertEvenKernel i (x : ℂ))
      (fun x : ℝ ↦ ((x ^ (2 * i) * Real.exp (-1 * x) / (1 - Real.exp (-x)) : ℝ) : ℂ))
      (Set.Ioi 0) := fun x hx ↦ by
    have hx_re : 0 < ((x : ℂ)).re := by simpa using hx
    dsimp only; rw [lambertEvenKernel_of_re_pos hi hx_re]
    simp [← Complex.ofReal_exp, ← Complex.ofReal_neg]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, integral_complex_ofReal]
  have hpoly := Real.neg_one_pow_mul_polygamma_eq_integral (m := 2 * i) (by omega) zero_lt_one
  rw [Odd.neg_one_pow ⟨i, rfl⟩, neg_one_mul] at hpoly
  rw [← hpoly, Complex.ofReal_neg]

private lemma iteratedDeriv_pow_zero (p j : ℕ) :
    iteratedDeriv j (fun w : ℂ ↦ w ^ p) 0 = if j = p then (p.factorial : ℂ) else 0 := by
  induction j generalizing p with
  | zero => rcases p with _ | p <;> simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    rcases p with _ | p
    · simp
    · have hderiv : deriv (fun w : ℂ ↦ w ^ (p + 1)) = fun w ↦ ((p + 1 : ℕ) : ℂ) * w ^ p := by
        ext w; simp
      rw [hderiv, iteratedDeriv_const_mul_field, ih p]
      split_ifs with h1 h2
      · subst h1; rw [Nat.factorial_succ, Nat.cast_mul]
      · omega
      · omega
      · simp

private lemma iteratedDeriv_lambertEvenKernel_zero (i n : ℕ) :
    iteratedDeriv n (lambertEvenKernel i) 0 =
      if 2 * i - 1 ≤ n then
        ((n.factorial : ℂ) / ((n - (2 * i - 1)).factorial : ℂ)) *
          (bernoulli (n - (2 * i - 1)) : ℂ)
      else 0 := by
  set p := 2 * i - 1
  have hcd1 : ContDiffAt ℂ (n : WithTop ℕ∞) (fun w : ℂ ↦ w ^ p) 0 :=
    (contDiff_id.pow p).contDiffAt
  have hcd2 : ContDiffAt ℂ (n : WithTop ℕ∞) (Bernoulli.bernoulliGenKernel 0) 0 :=
    (Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])).contDiffAt.of_le le_top
  change iteratedDeriv n ((fun w : ℂ ↦ w ^ p) * Bernoulli.bernoulliGenKernel 0) 0 = _
  rw [iteratedDeriv_mul hcd1 hcd2]
  simp_rw [iteratedDeriv_pow_zero, Bernoulli.iteratedDeriv_bernoulliGenKernel_zero]
  split_ifs with hpn
  · rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte]
      have haeval : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (n - p)) =
          (bernoulli (n - p) : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.bernoulli_eval_zero, eq_ratCast]
      have hchoose : (n.choose p : ℂ) * (p.factorial : ℂ) =
          (n.factorial : ℂ) / ((n - p).factorial : ℂ) := by
        have hfac_ne : ((n - p).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [eq_div_iff hfac_ne]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpn
      rw [haeval, hchoose]
    · intro j _ hjp; simp [hjp]
    · intro hp_mem; exact (hp_mem (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjp : j ≠ p := by have := Finset.mem_range.mp hj; omega
    simp [hjp]

private lemma eulerMaclaurin_bernoulli_sum_lambertEvenKernel {i : ℕ} (hi : 1 ≤ i) (K : ℕ)
    (ϕ : ℂ) :
    (∑ n ∈ Finset.range (2 * i + 2 * K - 1),
        ((bernoulliFun (n + 1) 0 : ℂ) * iteratedDeriv n (lambertEvenKernel i) 0 /
          (((n + 1).factorial : ℕ) : ℂ)) * ϕ ^ (n + 1)) =
      ∑ k ∈ Finset.range K,
        ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
          (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) * ϕ ^ (2 * i + 2 * k) := by
  rw [show 2 * i + 2 * K - 1 = (2 * i - 1) + 2 * K by omega, Finset.sum_range_add]
  have hinit : (∑ n ∈ Finset.range (2 * i - 1),
      ((bernoulliFun (n + 1) 0 : ℂ) * iteratedDeriv n (lambertEvenKernel i) 0 /
        (((n + 1).factorial : ℕ) : ℂ)) * ϕ ^ (n + 1)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      have hlt : ¬(2 * i - 1 ≤ n) := not_le.mpr (Finset.mem_range.mp hn)
      simp [iteratedDeriv_lambertEvenKernel_zero i, hlt]
  rw [hinit, zero_add]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    have hodd_zero :
        ((bernoulliFun ((2 * i - 1 + (2 * K + 1)) + 1) 0 : ℂ) *
          iteratedDeriv (2 * i - 1 + (2 * K + 1)) (lambertEvenKernel i) 0 /
            ((((2 * i - 1 + (2 * K + 1)) + 1).factorial : ℕ) : ℂ)) *
          ϕ ^ ((2 * i - 1 + (2 * K + 1)) + 1) = 0 := by
      have hn1 : (2 * i - 1 + (2 * K + 1)) + 1 = 2 * (i + K) + 1 := by omega
      rw [hn1, bernoulliFun_eval_zero,
        bernoulli_eq_zero_of_odd ⟨i + K, rfl⟩ (by omega : 1 < 2 * (i + K) + 1)]; simp
    rw [hodd_zero, add_zero]
    congr 1
    set n := 2 * i - 1 + 2 * K
    have hn_le : 2 * i - 1 ≤ n := by omega
    have hn_sub : n - (2 * i - 1) = 2 * K := by omega
    have hn1 : n + 1 = 2 * i + 2 * K := by omega
    rw [iteratedDeriv_lambertEvenKernel_zero i n, ite_eq_left_iff.mpr fun h ↦ (h hn_le).elim,
      hn_sub, bernoulliFun_eval_zero, Nat.factorial_succ n, Nat.cast_mul, hn1]
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2Kf : ((2 * K).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2iK : ((2 * i + 2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hnf, h2Kf, h2iK]

/-- All-orders sectorial Poincaré asymptotic expansion of the even-argument Lambert series
$\phi^{2i+1} \mathcal{L}_{e^{-\phi}}(2i)$ ($i \ge 1$) as $\phi \to 0$ in
$\Sigma_{\pi / 2 - \delta}$ ($0 < \delta < \pi / 2$). -/
theorem pow_mul_lambertSeries_exp_neg_even_isBigO {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi / 2) (K : ℕ) :
    (fun ϕ : ℂ ↦
        ϕ ^ (2 * i + 1) * lambertSeries (Complex.exp (-ϕ)) (2 * i) -
          (-(Real.polygamma (2 * i) 1 : ℂ) -
            ∑ k ∈ Finset.range K,
              ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
                ϕ ^ (2 * i + 2 * k)))
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0] (fun ϕ : ℂ ↦ ϕ ^ (2 * i + 2 * K)) := by
  have hrapid := isSectorRapidDecay_lambertEvenKernel hi hδ0 hδ
  have hem := hrapid.euler_maclaurin_isBigO hδ 0 (2 * i + 2 * K - 1)
  have hmul := (isBigO_refl (fun ϕ : ℂ ↦ ϕ) (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0)).mul hem
  refine hmul.congr' ?_ (Filter.Eventually.of_forall fun ϕ ↦ by
    dsimp only; rw [← pow_succ', show 2 * i + 2 * K - 1 + 1 = 2 * i + 2 * K by omega])
  filter_upwards [self_mem_nhdsWithin] with ϕ hϕ
  have hϕ_ne : ϕ ≠ 0 := (Complex.mem_openSector_iff.mp hϕ).1
  rw [tsum_lambertEvenKernel_eq hi hδ0 hδ hϕ, integral_lambertEvenKernel_Ioi hi, mul_sub, mul_sub,
    mul_div_cancel₀ _ hϕ_ne, Finset.mul_sum]
  have hsum_eq :
      (∑ x ∈ Finset.range (2 * i + 2 * K - 1),
          ϕ * (((bernoulliFun (x + 1) 0 : ℂ) * iteratedDeriv x (lambertEvenKernel i) 0 /
            (((x + 1).factorial : ℕ) : ℂ)) * ϕ ^ x)) =
        ∑ k ∈ Finset.range K,
          ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
            (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) * ϕ ^ (2 * i + 2 * k) := by
    rw [← eulerMaclaurin_bernoulli_sum_lambertEvenKernel hi K ϕ]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']; ring
  rw [hsum_eq, show ϕ * (ϕ ^ (2 * i) * lambertSeries (Complex.exp (-ϕ)) (2 * i)) =
    ϕ ^ (2 * i + 1) * lambertSeries (Complex.exp (-ϕ)) (2 * i) by rw [pow_succ']; ring]

/-- All-orders sectorial Poincaré asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ ($m \ge 1$)
on the right open sector $\Sigma_{\pi / 2 - \delta}$ ($0 < \delta < \pi / 2$). -/
theorem hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_openSector {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (K : ℕ) :
    (fun ϕ : ℂ ↦ hyperbolicSinhSeries m 1 ϕ - asympSinhPartialSum m K ϕ)
      =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
        (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 2 * K + 1)) := by
  set c_m : ℂ := (2 : ℂ) ^ (2 * m + 1) / ((2 * m).factorial : ℂ)
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      (fun ϕ : ℂ ↦
          c_m * (binomLinCoeffD m (2 * i) : ℂ) * ϕ ^ (2 * m + 1 - 2 * i) *
            (ϕ ^ (2 * i + 1) * lambertSeries (Complex.exp (-ϕ)) (2 * i) -
              (-(Real.polygamma (2 * i) 1 : ℂ) -
                ∑ k ∈ Finset.range K,
                  ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                    (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
                    ϕ ^ (2 * i + 2 * k))))
        =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
          (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 2 * K + 1)) := fun i hi ↦ by
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    have hrem := pow_mul_lambertSeries_exp_neg_even_isBigO hi1 hδ0 hδ K
    have hleft :
        (fun ϕ : ℂ ↦ c_m * (binomLinCoeffD m (2 * i) : ℂ) * ϕ ^ (2 * m + 1 - 2 * i))
          =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
            (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 1 - 2 * i)) := by
      simpa only [mul_assoc] using
        (isBigO_refl (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 1 - 2 * i))
          (𝓝[Complex.openSector (Real.pi / 2 - δ)] 0)).const_mul_left
            (c_m * (binomLinCoeffD m (2 * i) : ℂ))
    exact (hleft.mul hrem).congr_right fun ϕ ↦ by
      rw [← pow_add, show 2 * m + 1 - 2 * i + (2 * i + 2 * K) = 2 * m + 2 * K + 1 by omega]
  refine (IsBigO.sum hterm).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ϕ hϕ
  have hϕ_re : 0 < ϕ.re := ((Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ).mp hϕ).1
  have hsinh := hyperbolicSinhSeries_one_eq_sum_lambertSeries hm hϕ_re.ne'
  rw [reSign_of_re_pos hϕ_re, Complex.ofReal_one, mul_one, neg_one_mul] at hsinh
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.mul_zero, binomLinCoeffD_zero_right_of_pos hm,
    Rat.cast_zero, zero_mul, zero_add] at hsinh
  have hsinh' : hyperbolicSinhSeries m 1 ϕ =
      ∑ i ∈ Finset.Icc 1 m,
        c_m * (binomLinCoeffD m (2 * i) : ℂ) * ϕ ^ (2 * m + 1 - 2 * i) *
          (ϕ ^ (2 * i + 1) * lambertSeries (Complex.exp (-ϕ)) (2 * i)) := by
    have hfac_eq :
        (2 * ϕ) ^ (2 * m + 1) * ϕ / ((2 * m).factorial : ℂ) = c_m * ϕ ^ (2 * m + 2) := by
      dsimp [c_m]; rw [mul_pow, mul_assoc ((2 : ℂ) ^ (2 * m + 1)), ← pow_succ]; ring
    rw [hsinh, hfac_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him := (Finset.mem_Icc.mp hi).2
    rw [show ϕ ^ (2 * m + 2) = ϕ ^ (2 * m + 1 - 2 * i) * ϕ ^ (2 * i + 1) by
      rw [← pow_add, show 2 * m + 1 - 2 * i + (2 * i + 1) = 2 * m + 2 by omega]]; ring
  have hasymp' : asympSinhPartialSum m K ϕ =
      ∑ i ∈ Finset.Icc 1 m,
        c_m * (binomLinCoeffD m (2 * i) : ℂ) * ϕ ^ (2 * m + 1 - 2 * i) *
          (-(Real.polygamma (2 * i) 1 : ℂ) -
            ∑ k ∈ Finset.range K,
              ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
                ϕ ^ (2 * i + 2 * k)) := by
    rw [asympSinhPartialSum]; change -c_m * _ - c_m * _ = _
    rw [neg_mul, ← neg_add', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him := (Finset.mem_Icc.mp hi).2
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    have hinner :
        (∑ k ∈ Finset.range K,
            c_m * ((binomLinCoeffD m (2 * i) : ℂ) *
              ((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
              ϕ ^ (2 * m + 2 * k + 1))) =
          ∑ k ∈ Finset.range K,
            c_m * (binomLinCoeffD m (2 * i) : ℂ) * ϕ ^ (2 * m + 1 - 2 * i) *
              (((bernoulli (2 * i + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
                (((2 * i + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
                ϕ ^ (2 * i + 2 * k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show ϕ ^ (2 * m + 2 * k + 1) = ϕ ^ (2 * m + 1 - 2 * i) * ϕ ^ (2 * i + 2 * k) by
          rw [← pow_add, show 2 * m + 1 - 2 * i + (2 * i + 2 * k) = 2 * m + 2 * k + 1 by omega]]
        ring
    rw [hinner]; ring
  rw [Finset.sum_apply, hsinh', hasymp', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two-sided sectorial Poincaré asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ ($m \ge 1$)
on the double open sector $\{\phi \in \mathbb{C} : \mathrm{Re}(\phi) \neq 0 \wedge
|\mathrm{Im}(\phi)| < \cot(\delta)\,|\mathrm{Re}(\phi)|\}$ ($0 < \delta < \pi / 2$). -/
theorem hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_doubleSector {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (K : ℕ) :
    (fun ϕ : ℂ ↦ hyperbolicSinhSeries m 1 ϕ - asympSinhPartialSum m K ϕ)
      =O[𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}] 0]
        (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 2 * K + 1)) := by
  have hright := hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_openSector hm hδ0 hδ K
  rw [Asymptotics.isBigO_iff] at hright ⊢
  obtain ⟨c, hU⟩ := hright
  rw [eventually_nhdsWithin_iff] at hU
  have hneg_ev : ∀ᶠ z : ℂ in 𝓝 0,
      -z ∈ Complex.openSector (Real.pi / 2 - δ) →
        ‖hyperbolicSinhSeries m 1 (-z) - asympSinhPartialSum m K (-z)‖ ≤
          c * ‖(-z) ^ (2 * m + 2 * K + 1)‖ := by
    have hcont : Tendsto (fun z : ℂ ↦ -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
    exact hcont.eventually hU
  refine ⟨c, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [hU, hneg_ev] with ϕ hpos hneg hD
  rcases hD.1.lt_or_gt with hlt | hgt
  · have hmem_neg : -ϕ ∈ Complex.openSector (Real.pi / 2 - δ) := by
      rw [Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ]
      simp only [Complex.neg_re, Complex.neg_im, abs_neg]
      exact ⟨by linarith, by simpa [abs_of_neg hlt] using hD.2⟩
    have hb := hneg hmem_neg
    have hs_neg : hyperbolicSinhSeries m 1 (-ϕ) = -hyperbolicSinhSeries m 1 ϕ := by
      simpa using hyperbolicSinhSeries_neg m 1 ϕ
    have hdiff_neg : -hyperbolicSinhSeries m 1 ϕ - -asympSinhPartialSum m K ϕ =
        -(hyperbolicSinhSeries m 1 ϕ - asympSinhPartialSum m K ϕ) := by ring
    rwa [hs_neg, asympSinhPartialSum_neg, hdiff_neg, norm_neg, norm_pow, norm_neg,
      ← norm_pow] at hb
  · exact hpos ((Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ).mpr
      ⟨hgt, by simpa [abs_of_pos hgt] using hD.2⟩)

/-- All-orders sectorial Poincaré asymptotic expansion of $S_{2m+2}^{(\sinh,1)}(\phi)$ ($m \ge 1$)
on both the right open sector $\Sigma_{\pi / 2 - \delta}$ and the two-sided double open sector
$\{\phi \in \mathbb{C} : \mathrm{Re}(\phi) \neq 0 \wedge
|\mathrm{Im}(\phi)| < \cot(\delta)\,|\mathrm{Re}(\phi)|\}$ ($0 < \delta < \pi / 2$). -/
theorem hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) (K : ℕ) :
    ((fun ϕ : ℂ ↦ hyperbolicSinhSeries m 1 ϕ - asympSinhPartialSum m K ϕ)
        =O[𝓝[Complex.openSector (Real.pi / 2 - δ)] 0]
          (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 2 * K + 1))) ∧
      ((fun ϕ : ℂ ↦ hyperbolicSinhSeries m 1 ϕ - asympSinhPartialSum m K ϕ)
        =O[𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}] 0]
          (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 2 * K + 1))) :=
  ⟨hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_openSector hm hδ0 hδ K,
    hyperbolicSinhSeries_one_sub_asympSinhPartialSum_isBigO_doubleSector hm hδ0 hδ K⟩

/-! ### Factorial divergence of the formal asymptotic $k$-series -/

private lemma abs_bernoulli_two_mul_ge {r : ℕ} (hr : r ≠ 0) :
    2 * ((2 * r).factorial : ℝ) / (2 * Real.pi) ^ (2 * r) ≤ |(bernoulli (2 * r) : ℝ)| := by
  have hz := hasSum_zeta_nat hr
  have h1_le : (1 : ℝ) ≤ (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
      (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) := by
    have hle := hz.summable.le_tsum 1 fun n _ ↦ by positivity
    rw [hz.tsum_eq] at hle; simpa using hle
  have habs := h1_le.trans (le_abs_self _)
  have hfac_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [abs_div, abs_of_pos hfac_pos, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * r - 1)),
    abs_of_pos (pow_pos Real.pi_pos (2 * r))] at habs
  have h2pow : (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) = (2 * Real.pi) ^ (2 * r) / 2 := by
    rw [mul_pow, show (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) by
      conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ']]; ring
  rw [h2pow, le_div_iff₀ hfac_pos] at habs
  rw [div_le_iff₀ (pow_pos Real.two_pi_pos (2 * r))]; linarith

private lemma not_tendsto_asympSinh_term_zero_of_ne_zero {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    ¬ Filter.Tendsto
        (fun k : ℕ ↦
          -((2 : ℂ) ^ 3 / (2 : ℂ)) * (binomLinCoeffD 1 2 : ℂ) *
            ((bernoulli (2 + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
              (((2 + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
            ϕ ^ (2 + 2 * k + 1))
        Filter.atTop (𝓝 0) := by
  intro htend_u
  have hϕ_pos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ
  let R : ℝ := (2 * Real.pi) ^ 2 / ‖ϕ‖
  have htend_fac := (Real.summable_pow_div_factorial R).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend_fac htend_u
  obtain ⟨N₁, hN₁⟩ := htend_fac 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := htend_u (32 * ‖ϕ‖ ^ 2) (by positivity)
  let k : ℕ := max N₁ (max N₂ 1)
  have hk_N1 : N₁ ≤ 2 * k + 1 := by have : N₁ ≤ k := le_max_left _ _; omega
  have hk_N2 : N₂ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_1 : 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hfac_lt : R ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) < 1 := by
    have h := hN₁ (2 * k + 1) hk_N1
    rwa [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h
  have hfac_gt : (2 * Real.pi) ^ (4 * k + 2) / ‖ϕ‖ ^ (2 * k + 1) <
      ((2 * k + 1).factorial : ℝ) := by
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos _))] at hfac_lt
    rwa [show R ^ (2 * k + 1) = (2 * Real.pi) ^ (4 * k + 2) / ‖ϕ‖ ^ (2 * k + 1) by
      dsimp [R]; rw [div_pow, ← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]] at hfac_lt
  have hu_lt := hN₂ k hk_N2
  rw [dist_zero_right] at hu_lt
  have hd12 : binomLinCoeffD 1 2 = 2 := binomLinCoeffD_top_of_pos le_rfl
  have hb1 := abs_bernoulli_two_mul_ge (r := k + 1) (Nat.succ_ne_zero k)
  have hb2 := abs_bernoulli_two_mul_ge (r := k) (by omega)
  have hnorm_term : 32 * ‖ϕ‖ ^ 2 <
      ‖-((2 : ℂ) ^ 3 / (2 : ℂ)) * (binomLinCoeffD 1 2 : ℂ) *
        ((bernoulli (2 + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
          (((2 + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) * ϕ ^ (2 + 2 * k + 1)‖ := by
    rw [hd12, Rat.cast_ofNat]
    have hc8 : ‖-((2 : ℂ) ^ 3 / (2 : ℂ)) * (2 : ℂ)‖ = 8 := by norm_num
    have hcast_b : ∀ n : ℕ, ‖(bernoulli n : ℂ)‖ = |(bernoulli n : ℝ)| := fun n ↦ by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, hc8, norm_div, norm_mul, hcast_b, hcast_b, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, norm_pow,
      show 2 + 2 * k = 2 * (k + 1) by omega]
    have hprod_b : 4 * ((2 * (k + 1)).factorial : ℝ) * ((2 * k).factorial : ℝ) /
        (2 * Real.pi) ^ (4 * k + 2) ≤
          |(bernoulli (2 * (k + 1)) : ℝ)| * |(bernoulli (2 * k) : ℝ)| := by
      calc 4 * ((2 * (k + 1)).factorial : ℝ) * ((2 * k).factorial : ℝ) /
              (2 * Real.pi) ^ (4 * k + 2)
          = (2 * ((2 * (k + 1)).factorial : ℝ) / (2 * Real.pi) ^ (2 * (k + 1))) *
              (2 * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)) := by
            rw [div_mul_div_comm, ← pow_add, show 2 * (k + 1) + 2 * k = 4 * k + 2 by omega]; ring
        _ ≤ |(bernoulli (2 * (k + 1)) : ℝ)| * |(bernoulli (2 * k) : ℝ)| :=
          mul_le_mul hb1 hb2 (by positivity) (abs_nonneg _)
    have hquo : 4 * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (4 * k + 2) ≤
        |(bernoulli (2 * (k + 1)) : ℝ)| * |(bernoulli (2 * k) : ℝ)| /
          (((2 * (k + 1) : ℕ) : ℝ) * ((2 * k).factorial : ℝ)) := by
      refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hprod_b (by positivity))
      have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hfac_succ : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * (k + 1) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
        conv_lhs => rw [h2k2, Nat.factorial_succ]
        rw [Nat.cast_mul, ← h2k2]
      have h1_ne : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpi_ne : (2 * Real.pi) ^ (4 * k + 2) ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
      rw [hfac_succ]; field_simp [h1_ne, h2_ne, hpi_ne]
    have hstep1 : 32 * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (4 * k + 2) *
        ‖ϕ‖ ^ (2 * (k + 1) + 1) ≤
          8 * (|(bernoulli (2 * (k + 1)) : ℝ)| * |(bernoulli (2 * k) : ℝ)| /
            (((2 * (k + 1) : ℕ) : ℝ) * ((2 * k).factorial : ℝ))) *
            ‖ϕ‖ ^ (2 * (k + 1) + 1) :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquo (by norm_num : (0 : ℝ) ≤ 8))
        (pow_nonneg hϕ_pos.le _))
    have hstep2 : 32 * ‖ϕ‖ ^ 2 <
        32 * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (4 * k + 2) *
          ‖ϕ‖ ^ (2 * (k + 1) + 1) := by
      have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ (4 * k + 2) :=
        pow_pos Real.two_pi_pos (4 * k + 2)
      rw [div_lt_iff₀ (pow_pos hϕ_pos (2 * k + 1))] at hfac_gt
      calc 32 * ‖ϕ‖ ^ 2
          = 32 * ‖ϕ‖ ^ 2 * ((2 * Real.pi) ^ (4 * k + 2) / (2 * Real.pi) ^ (4 * k + 2)) := by
            rw [div_self h2pi_pos.ne', mul_one]
        _ < 32 * ‖ϕ‖ ^ 2 * (((2 * k + 1).factorial : ℝ) * ‖ϕ‖ ^ (2 * k + 1) /
              (2 * Real.pi) ^ (4 * k + 2)) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hfac_gt h2pi_pos) (by positivity)
        _ = 32 * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (4 * k + 2) *
              ‖ϕ‖ ^ (2 * (k + 1) + 1) := by
            rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]; ring
    exact hstep2.trans_le hstep1
  linarith

/-- Factorial divergence witness at $m = 1$: for every nonzero $\phi \in \mathbb{C}$, the formal
$k$-series in the asymptotic expansion of $S_4^{(\sinh,1)}(\phi)$ diverges. -/
theorem not_summable_asympSinh_series_of_ne_zero {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    ¬ Summable fun k : ℕ ↦
      -((2 : ℂ) ^ 3 / (2 : ℂ)) * (binomLinCoeffD 1 2 : ℂ) *
        ((bernoulli (2 + 2 * k) : ℂ) * (bernoulli (2 * k) : ℂ) /
          (((2 + 2 * k : ℕ) : ℂ) * ((2 * k).factorial : ℂ))) *
        ϕ ^ (2 + 2 * k + 1) :=
  fun hsum ↦ not_tendsto_asympSinh_term_zero_of_ne_zero hϕ hsum.tendsto_atTop_zero

/-- For every nonzero $\phi \in \mathbb{C}$, the partial-sum sequence
$K \mapsto \mathrm{asympSinhPartialSum}\;1\;K\;\phi$ diverges as $K \to \infty$. -/
theorem not_tendsto_asympSinhPartialSum_one_of_ne_zero {ϕ : ℂ} (hϕ : ϕ ≠ 0) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun K : ℕ ↦ asympSinhPartialSum 1 K ϕ) Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  apply not_tendsto_asympSinh_term_zero_of_ne_zero hϕ
  have hdiff : Filter.Tendsto
      (fun K : ℕ ↦ asympSinhPartialSum 1 (K + 1) ϕ - asympSinhPartialSum 1 K ϕ)
      Filter.atTop (𝓝 (L - L)) :=
    (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hdiff
  refine hdiff.congr fun K ↦ ?_
  have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := rfl
  simp only [asympSinhPartialSum, hIcc, Finset.sum_singleton, Finset.sum_range_succ,
    Nat.mul_one, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat]
  ring

end Papers.arxiv_2102_08676
