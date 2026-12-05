module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Belluccini, Martín López-García,
   Grant Lythe, Carmen Molina-París, "A multi-stage model of cell proliferation and death:
   tracking cell divisions with Erlang distributions", arXiv:2112.00371 (v1),
   https://arxiv.org/abs/2112.00371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00371.SingleCycle

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Limiting Behaviour and Stage Proportions in the Multi-Stage Cell Cycle Model

Formalizes Section 2.2 and Section 2.3 of
Belluccini, López-García, Lythe, and Molina-París (`arXiv:2112.00371v1`), analysing the
asymptotic behaviour of expected stage populations $M_j(t)$ and total population $M(t)$ as
$t \to +\infty$, as well as the differential equation and steady state for the mean stage
proportions $P_j(t) = M_j(t) / M(t)$.

## Main declarations

- `modeExponent`, `re_modeExponent`, `re_modeExponent_lt_zero_mode`: complex exponential rates
  $\left(2^{1/N} z^k - 1\right)\lambda - \mu$ and dominance of the $k = 0$ mode.
- `tendsto_stageMean_critical`, `tendsto_totalMean_critical`: convergence to finite equilibria in
  the critical regime $\mu = (2^{1/N} - 1)\lambda$.
- `tendsto_stageMean_subcritical`, `tendsto_totalMean_subcritical`: extinction as $t \to +\infty$
  in the subcritical regime $\mu > (2^{1/N} - 1)\lambda$.
- `tendsto_stageMean_supercritical`, `tendsto_stageMean_ratio_supercritical`,
  `tendsto_totalMean_supercritical`: exponential asymptotic growth in the supercritical regime
  $\mu < (2^{1/N} - 1)\lambda$.
- `multiStage_growthRate_lt_singleStage`, `multiStage_asymptoticPrefactor_lt_one`,
  `multiStage_asymptotic_lt_singleStage`: strict reduction of the multi-stage growth rate
  $(2^{1/N} - 1)\lambda - \mu$, asymptotic prefactor $\frac{2^{1/N}}{2N(2^{1/N}-1)} < 1$, and
  asymptotic total population relative to the single-stage model ($N = 1$)
  for $N \ge 2$.
- `stageProportion`, `hasDerivAt_stageProportion`: mean fraction $P_j(t) = M_j(t) / M(t)$ and
  its autonomous nonlinear ODE.
- `steadyStateProportion`, `steadyStateProportion_recurrence`, `steadyStateProportion_strictAnti`,
  `sum_steadyStateProportion`, `tendsto_stageProportion_supercritical`: closed-form steady-state
  stage distribution $P_j^* = 2^{(N-j)/N}(2^{1/N} - 1)$, strict monotonicity across
  stages, normalization to $1$, and convergence $P_j(t) \to P_j^*$.

## Source correspondence

- Eq.: `modeExponent`, `re_modeExponent`, `re_modeExponent_lt_zero_mode`.
- Section 2.2, Case 1 ($\mu = (2^{1/N}-1)\lambda$): `tendsto_stageMean_critical`,
  `tendsto_totalMean_critical`, `totalMean_critical_counterexample`.
- Section 2.2, Case 2 ($\mu > (2^{1/N}-1)\lambda$): `tendsto_stageMean_subcritical`,
  `tendsto_totalMean_subcritical`.
- Section 2.2, Case 3, Eqs.,,:
  `tendsto_stageMean_supercritical`, `tendsto_stageMean_ratio_supercritical`,
  `tendsto_totalMean_supercritical`, `multiStage_growthRate_lt_singleStage`,
  `multiStage_asymptoticPrefactor_lt_one`, `multiStage_asymptotic_lt_singleStage`.
- Eqs.,: `stageProportion`,
  `hasDerivAt_stageProportion`.
- Eq. and Eq. (2.16): `steadyStateProportion`,
  `steadyStateProportion_recurrence`, `steadyStateProportion_strictAnti`,
  `sum_steadyStateProportion`, `tendsto_stageProportion_supercritical`.
-/

public section

namespace Papers.arxiv_2112_00371

open Complex Filter Finset Topology

/-! ### Real part of mode exponents and dominance of the $k = 0$ mode -/

/-- Complex exponential rate $\left(2^{1/N} z^k - 1\right)\lambda - \mu$ of the $k$-th
root-of-unity mode. -/
noncomputable def modeExponent (N : ℕ) (lam mu : ℝ) (k : ℕ) : ℂ :=
  ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
    (lam : ℂ) - (mu : ℂ)

lemma modeExponent_def (N : ℕ) (lam mu : ℝ) (k : ℕ) :
    modeExponent N lam mu k =
      ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1) *
        (lam : ℂ) - (mu : ℂ) := by
  unfold modeExponent; rfl

private lemma modeExponent_zero (N : ℕ) (lam mu : ℝ) :
    modeExponent N lam mu 0 =
      ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu : ℝ) : ℂ) := by
  rw [modeExponent_def]; simp

private lemma re_nthRootOfUnity_pow (N k : ℕ) :
    (nthRootOfUnity N ^ k).re = Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [nthRootOfUnity_def, ← Complex.exp_nat_mul]
  have harg : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Real part of the $k$-th mode exponent:
$\mathrm{Re}(((2^{1/N} z^k - 1)\lambda - \mu)) =
(2^{1/N}\cos(2\pi k / N) - 1)\lambda - \mu$. -/
theorem re_modeExponent (N : ℕ) (lam mu : ℝ) (k : ℕ) :
    (modeExponent N lam mu k).re =
      ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) - 1) *
        lam - mu := by
  rw [modeExponent_def]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    zero_mul, mul_zero, sub_zero, re_nthRootOfUnity_pow]

/-- Strict dominance of the $k = 0$ mode exponent: for $N > 0$, $\lambda > 0$, and
$0 < k < N$, the real part of the $k$-th mode exponent is strictly smaller than
$(2^{1/N} - 1)\lambda - \mu$. -/
theorem re_modeExponent_lt_zero_mode {N k : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (mu : ℝ) (hk0 : 0 < k) (hkN : k < N) :
    (modeExponent N lam mu k).re < ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu := by
  rw [re_modeExponent]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hklt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  have h2pi : 0 < 2 * Real.pi := by positivity
  have harg_pos : 0 < 2 * Real.pi * (k : ℝ) / (N : ℝ) := by positivity
  have harg_lt : 2 * Real.pi * (k : ℝ) / (N : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hNpos]; nlinarith
  have hcos_lt : Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one (2 * Real.pi * (k : ℝ) / (N : ℝ))) fun hcos1 ↦ ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
      have h1z : (1 : ℤ) ≤ n := by have : (0 : ℤ) < n := Int.cast_pos.mp hn_pos; omega
      exact_mod_cast h1z
    nlinarith
  have hrpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hmul_lt :
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) <
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := mul_lt_of_lt_one_right hrpos hcos_lt
  nlinarith

/-! ### Closed-form root-of-unity representation of `stageMean` via global uniqueness -/

private noncomputable def stageMeanRootSum (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) : ℝ :=
  ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range N,
      nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
        Complex.exp (modeExponent N lam mu k * (t : ℂ))).re

private lemma stageMeanRootSum_zero {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) (j : Fin N) :
    stageMeanRootSum N C0 lam mu 0 j = if j.1 = 0 then C0 else 0 := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  unfold stageMeanRootSum
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  by_cases hj : j.1 = 0
  · simp only [hj, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, zero_mul,
      zpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ↓reduceIte]
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    calc (((C0 / (N : ℝ) : ℝ) : ℂ) * (N : ℂ)).re = (C0 / (N : ℝ)) * (N : ℝ) := by simp
      _ = C0 := div_mul_cancel₀ C0 hNreal
  · simp only [hj, ↓reduceIte]
    let q : ℂ := nthRootOfUnity N ^ (-(j.1 : ℤ))
    have hrew : ∀ k : ℕ, nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) = q ^ k := fun k ↦ by
      dsimp [q]; rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
    simp_rw [hrew]
    have hroot : IsPrimitiveRoot (nthRootOfUnity N) N := isPrimitiveRoot_nthRootOfUnity hN0
    have hne1 : q ≠ 1 := by
      intro heq
      dsimp [q] at heq
      have h1 : (-(j.1 : ℤ)) = -((j.1 : ℕ) : ℤ) := by ring
      rw [h1, _root_.zpow_neg, zpow_natCast, inv_eq_one] at heq
      exact hj (Nat.eq_zero_of_dvd_of_lt (hroot.dvd_of_pow_eq_one j.1 heq) j.2)
    have hpowN : q ^ N = 1 := by
      dsimp [q]
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hroot.pow_eq_one, one_zpow]
    have hgeom := geom_sum_mul q N
    rw [hpowN, sub_self, mul_eq_zero] at hgeom
    rw [hgeom.resolve_right (sub_ne_zero.mpr hne1), mul_zero, Complex.zero_re]

private lemma stageMeanRootSum_isIdenticalRateODESol {N : ℕ} (hN : 0 < N) (C0 lam mu : ℝ) :
    IsIdenticalRateODESol lam mu (stageMeanRootSum N C0 lam mu) := by
  rw [isIdenticalRateODESol_iff]
  intro t j
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hderivC :
      HasDerivAt
        (fun s : ℝ ↦
          (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
            ∑ k ∈ Finset.range N,
              nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
                Complex.exp (modeExponent N lam mu k * (s : ℂ)))
        ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
              (Complex.exp (modeExponent N lam mu k * (t : ℂ)) *
                modeExponent N lam mu k)) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul _ ?_)
    have hlin : HasDerivAt (fun s : ℝ ↦ modeExponent N lam mu k * (s : ℂ))
        (modeExponent N lam mu k * 1) t := (Complex.ofRealCLM.hasDerivAt).const_mul _
    simpa using hlin.cexp
  have hderivR :
      HasDerivAt (fun s ↦ stageMeanRootSum N C0 lam mu s j)
        ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range N,
            nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
              (Complex.exp (modeExponent N lam mu k * (t : ℂ)) *
                modeExponent N lam mu k)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hderivC
  convert hderivR using 1
  symm
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceDIte, stageMeanRootSum]
    rw [← Complex.re_ofReal_mul (2 * lam), ← Complex.re_ofReal_mul (lam + mu), ← Complex.sub_re]
    congr 1
    have hcoeff : 2 * ((2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) =
        ((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
      have hexp : -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) = -(1 : ℝ) + (1 : ℝ) / (N : ℝ) := by
        rw [hcast]; field_simp [hNreal]; ring
      rw [hexp, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, Real.rpow_one, Real.rpow_zero]
      ring
    have hcoeffC : (2 : ℂ) *
        (((2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ) : ℝ) : ℂ) *
          (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by exact_mod_cast hcoeff
    rw [Finset.mul_sum]
    conv_rhs =>
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, ← mul_assoc, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext k
    have hz : nthRootOfUnity N ^ (-((N - 1 : ℕ) : ℤ) * (k : ℤ)) = nthRootOfUnity N ^ k := by
      have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub hN
      have hexp : -((N - 1 : ℕ) : ℤ) * (k : ℤ) = (k : ℤ) - (N : ℤ) * (k : ℤ) := by
        rw [hcast]; ring
      rw [hexp, zpow_sub₀ ((isPrimitiveRoot_nthRootOfUnity hN0).ne_zero hN0), _root_.zpow_mul,
        zpow_natCast, zpow_natCast, zpow_natCast, nthRootOfUnity_pow_nat hN0, one_pow, div_one]
    rw [hz]
    simp only [Nat.cast_zero, neg_zero, zero_div, zero_mul, zpow_zero, one_mul, Complex.ofReal_add]
    rw [modeExponent_def]
    calc (((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ) : ℝ) : ℂ) * (Complex.exp _ * _)
        = ((((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ) : ℝ) : ℂ) *
            (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
            (nthRootOfUnity N ^ k * (lam : ℂ) * Complex.exp _) -
          (((2 : ℝ) ^ (0 : ℝ) * C0 / (N : ℝ) : ℝ) : ℂ) * ((lam : ℂ) + (mu : ℂ)) *
            Complex.exp _ := by ring
      _ = _ := by rw [← hcoeffC]; ring
  · simp only [hj, ↓reduceDIte, stageMeanRootSum]
    rw [← Complex.re_ofReal_mul lam, ← Complex.re_ofReal_mul (lam + mu), ← Complex.sub_re]
    congr 1
    have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
    have hcoeff : ((2 : ℝ) ^ (-(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) =
        ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ)) *
          (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
      have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by simp [Nat.cast_sub hj1]
      have hexp : -(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ)) =
          -((j.1 : ℝ) / (N : ℝ)) + (1 : ℝ) / (N : ℝ) := by
        rw [hcast]; field_simp [hNreal]; ring
      rw [hexp, Real.rpow_add two_pos]; ring
    have hcoeffC :
        (((2 : ℝ) ^ (-(((j.1 - 1 : ℕ) : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by exact_mod_cast hcoeff
    rw [Finset.mul_sum]
    conv_rhs =>
      rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; ext k
    have hz : nthRootOfUnity N ^ (-((j.1 - 1 : ℕ) : ℤ) * (k : ℤ)) =
        nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * nthRootOfUnity N ^ k := by
      have hcast : ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 := Int.ofNat_sub hj1
      have hexp : -((j.1 - 1 : ℕ) : ℤ) * (k : ℤ) = -(j.1 : ℤ) * (k : ℤ) + (k : ℤ) := by
        rw [hcast]; ring
      rw [hexp, zpow_add₀ ((isPrimitiveRoot_nthRootOfUnity hN0).ne_zero hN0), zpow_natCast]
    rw [hz]
    simp only [Complex.ofReal_add]
    rw [modeExponent_def]
    calc (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * (Complex.exp _ * _))
        = ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
            (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ)) *
            (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * nthRootOfUnity N ^ k * (lam : ℂ) *
              Complex.exp _) -
          (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
            ((lam : ℂ) + (mu : ℂ)) *
            (nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) * Complex.exp _) := by ring
      _ = _ := by rw [← hcoeffC]; ring

private lemma stageMean_eq_rootSum {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) (j : Fin N) :
    stageMean N C0 lam mu t j = stageMeanRootSum N C0 lam mu t j :=
  congr_fun (congr_fun
    (eq_stageMean_of_isIdenticalRateODESol hN C0 lam mu
      (stageMeanRootSum_isIdenticalRateODESol hN C0 lam mu)
      (stageMeanRootSum_zero hN C0 lam mu)).symm t) j

/-! ### Limiting behaviour as $t \to +\infty$ -/

private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (f : ι → ℝ → M)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [add_zero] using ha0.add hs0

private lemma tendsto_cexp_mode_sub_zero_mode {N k : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (mu : ℝ) (hk0 : 0 < k) (hkN : k < N) :
    Tendsto
      (fun t : ℝ ↦
        Complex.exp
          ((modeExponent N lam mu k -
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu : ℝ) : ℂ)) * (t : ℂ)))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre_neg :
      (modeExponent N lam mu k -
          ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.sub_re, Complex.ofReal_re, sub_lt_zero]
    exact re_modeExponent_lt_zero_mode hN hlam mu hk0 hkN
  have hnorm :
      (fun t : ℝ ↦
        ‖Complex.exp
          ((modeExponent N lam mu k -
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu : ℝ) : ℂ)) * (t : ℂ))‖) =
      fun t : ℝ ↦
        Real.exp
          ((modeExponent N lam mu k -
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu : ℝ) : ℂ)).re * t) := by
    ext t; rw [Complex.norm_exp]; simp
  rw [hnorm]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hre_neg tendsto_id)

private lemma exp_neg_mul_cexp_sub (α : ℝ) (z : ℂ) (t : ℝ) :
    (Real.exp (-(α * t)) : ℂ) * Complex.exp (z * (t : ℂ)) =
      Complex.exp ((z - (α : ℂ)) * (t : ℂ)) := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, ← Complex.exp_add]
  congr 1; ring

private lemma tendsto_exp_neg_mul_stageMean {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (mu : ℝ) (j : Fin N) :
    Tendsto
      (fun t ↦
        Real.exp (-((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t)) *
          stageMean N C0 lam mu t j)
      atTop (nhds ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ))) := by
  set α : ℝ := ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu
  have hrew :
      (fun t : ℝ ↦ Real.exp (-(α * t)) * stageMean N C0 lam mu t j) =
      fun t : ℝ ↦
        ((((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ) *
          (1 + ∑ k ∈ Finset.Ico 1 N,
            nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
              Complex.exp ((modeExponent N lam mu k - (α : ℂ)) * (t : ℂ)))).re := by
    ext t
    rw [stageMean_eq_rootSum hN, stageMeanRootSum, ← Complex.re_ofReal_mul]
    congr 1
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_left_comm, mul_add]
    congr 1
    rw [Finset.mul_sum]
    have h0 :
        (Real.exp (-(α * t)) : ℂ) *
          (nthRootOfUnity N ^ (-(j.1 : ℤ) * ((0 : ℕ) : ℤ)) *
            Complex.exp (modeExponent N lam mu 0 * (t : ℂ))) = 1 := by
      rw [modeExponent_zero]; simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul]
      rw [exp_neg_mul_cexp_sub, sub_self, zero_mul, Complex.exp_zero]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, exp_neg_mul_cexp_sub]
  rw [hrew]
  have hsum_lim :
      Tendsto
        (fun t : ℝ ↦
          ∑ k ∈ Finset.Ico 1 N,
            nthRootOfUnity N ^ (-(j.1 : ℤ) * (k : ℤ)) *
              Complex.exp ((modeExponent N lam mu k - (α : ℂ)) * (t : ℂ)))
        atTop (nhds 0) := by
    refine tendsto_finset_sum_zero (Finset.Ico 1 N) _ fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    simpa only [mul_zero] using
      (tendsto_cexp_mode_sub_zero_mode hN hlam mu (Nat.succ_le_iff.mp hk.1) hk.2).const_mul _
  have hlimC := ((tendsto_const_nhds (x := (1 : ℂ))).add hsum_lim).const_mul
    (((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ) : ℝ) : ℂ)
  simpa only [Function.comp_def, add_zero, mul_one, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp hlimC

private lemma tendsto_exp_neg_mul_totalMean {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (mu : ℝ) :
    Tendsto
      (fun t ↦
        Real.exp (-((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t)) *
          totalMean N C0 lam mu t)
      atTop
      (nhds
        ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
          (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)))) := by
  set α : ℝ := ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu
  have hrew :
      (fun t : ℝ ↦ Real.exp (-(α * t)) * totalMean N C0 lam mu t) =
      fun t : ℝ ↦
        ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ) *
          ((1 / ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) - 1)) +
            ∑ k ∈ Finset.Ico 1 N,
              (nthRootOfUnity N ^ k /
                ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1)) *
                Complex.exp ((modeExponent N lam mu k - (α : ℂ)) * (t : ℂ)))).re := by
    ext t
    rw [totalMean_eq_rootSum hN, ← Complex.re_ofReal_mul]
    congr 1
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hfold :
        (∑ x ∈ Finset.Ico 1 N,
          (nthRootOfUnity N ^ x /
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ x - 1)) *
            Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ x - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) =
        ∑ k ∈ Finset.Ico 1 N,
          (nthRootOfUnity N ^ k /
            ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1)) *
            Complex.exp (modeExponent N lam mu k * (t : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← modeExponent_def]
    rw [hsplit, Finset.sum_insert (by simp), hfold, mul_left_comm, mul_add]
    congr 1
    rw [Finset.mul_sum]
    have h0 :
        (Real.exp (-(α * t)) : ℂ) *
          ((nthRootOfUnity N ^ 0 /
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ 0 - 1)) *
            Complex.exp
              ((((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ 0 - 1) *
                  (lam : ℂ) - (mu : ℂ)) * (t : ℂ))) =
        1 / ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) - 1) := by
      rw [← modeExponent_def, modeExponent_zero]
      simp only [pow_zero, mul_one]
      rw [mul_left_comm, exp_neg_mul_cexp_sub, sub_self, zero_mul, Complex.exp_zero, mul_one]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, exp_neg_mul_cexp_sub]
  rw [hrew]
  have hsum_lim :
      Tendsto
        (fun t : ℝ ↦
          ∑ k ∈ Finset.Ico 1 N,
            (nthRootOfUnity N ^ k /
              ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) * nthRootOfUnity N ^ k - 1)) *
              Complex.exp ((modeExponent N lam mu k - (α : ℂ)) * (t : ℂ)))
        atTop (nhds 0) := by
    refine tendsto_finset_sum_zero (Finset.Ico 1 N) _ fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    simpa only [mul_zero] using
      (tendsto_cexp_mode_sub_zero_mode hN hlam mu (Nat.succ_le_iff.mp hk.1) hk.2).const_mul _
  have hlimC := ((tendsto_const_nhds
      (x := 1 / ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) - 1))).add hsum_lim).const_mul
    (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub_ne : (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.one_lt_rpow one_lt_two (one_div_pos.mpr hNpos)
    linarith
  have hcast :
      (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ) *
        (1 / ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) - 1) + 0) =
      (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
          (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) : ℝ) : ℂ) := by
    have hr :
        ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ))) *
          (1 / ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) + 0) =
        (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
          (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) := by
      field_simp [hNpos.ne', hsub_ne]; ring
    exact_mod_cast hr
  have hlim_eq :
      ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ)) : ℝ) : ℂ) *
        (1 / ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) : ℝ) : ℂ) - 1) + 0)).re =
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
        (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) := by
    rw [hcast, Complex.ofReal_re]
  simpa only [Function.comp_def, hlim_eq] using
    Complex.continuous_re.continuousAt.tendsto.comp hlimC

/-- Critical regime (Section 2.2, Case 1): when $\mu = (2^{1/N} - 1)\lambda$, the expected
population in stage $j$ converges to $2^{(1-j)/N} C_0 / N$ as $t \to +\infty$. -/
theorem tendsto_stageMean_critical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (j : Fin N) :
    Tendsto (fun t ↦ stageMean N C0 lam (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam) t j)
      atTop (nhds ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ))) := by
  have h := tendsto_exp_neg_mul_stageMean hN C0 hlam (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam) j
  simpa only [sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul] using h

/-- Critical regime (Section 2.2, Case 1): when $\mu = (2^{1/N} - 1)\lambda$, the expected total
population converges to $2^{1/N} C_0 / (2 N (2^{1/N} - 1))$ as $t \to +\infty$ (correcting the
missing denominator factor $2(2^{1/N} - 1)$ in `main.tex:348`). -/
theorem tendsto_totalMean_critical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ totalMean N C0 lam (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam) t)
      atTop
      (nhds
        ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
          (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)))) := by
  have h := tendsto_exp_neg_mul_totalMean hN C0 hlam (((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam)
  simpa only [sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul] using h

/-- Counterexample to the printed critical total-population limit $2^{1/N} C_0 / N$ in
`main.tex:348`: for $N = 1$, $C_0 = 1$, $\lambda = 1$, and critical death rate
$\mu = (2^{1/1} - 1)\cdot 1 = 1$, the true limit is $1$, whereas the printed formula evaluates
to $2 \ne 1$. -/
theorem totalMean_critical_counterexample :
    Tendsto (fun t ↦ totalMean 1 1 1 (((2 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) - 1) * 1) t)
      atTop (nhds 1) ∧
    ((2 : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) * (1 : ℝ) / (1 : ℝ)) ≠ 1 := by
  refine ⟨?_, by simp⟩
  convert tendsto_totalMean_critical (N := 1) Nat.one_pos (1 : ℝ) zero_lt_one using 2 <;> simp
  norm_num

/-- Subcritical / extinction regime (Section 2.2, Case 2): when $\mu > (2^{1/N} - 1)\lambda$,
the expected population in each stage $j$ vanishes as $t \to +\infty$. -/
theorem tendsto_stageMean_subcritical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam < mu) (j : Fin N) :
    Tendsto (fun t ↦ stageMean N C0 lam mu t j) atTop (nhds 0) := by
  set α : ℝ := ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu
  have hα : α < 0 := sub_neg.mpr hmu
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (α * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hα tendsto_id)
  have hprod := hexp0.mul (tendsto_exp_neg_mul_stageMean hN C0 hlam mu j)
  simp only [zero_mul] at hprod
  have heq :
      (fun t : ℝ ↦ Real.exp (α * t) * (Real.exp (-(α * t)) * stageMean N C0 lam mu t j)) =
      fun t : ℝ ↦ stageMean N C0 lam mu t j := by
    ext t; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rwa [heq] at hprod

/-- Subcritical / extinction regime (Section 2.2, Case 2): when $\mu > (2^{1/N} - 1)\lambda$,
the expected total population vanishes as $t \to +\infty$. -/
theorem tendsto_totalMean_subcritical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam < mu) :
    Tendsto (fun t ↦ totalMean N C0 lam mu t) atTop (nhds 0) := by
  have hfun : totalMean N C0 lam mu = fun t ↦ ∑ j : Fin N, stageMean N C0 lam mu t j := by
    ext t; exact totalMean_def N C0 lam mu t
  rw [hfun]
  exact tendsto_finset_sum_zero Finset.univ _ fun j _ ↦
    tendsto_stageMean_subcritical hN C0 hlam hmu j

/-- Supercritical regime (Section 2.2, Case 3): when $\lambda > 0$,
$e^{-((2^{1/N}-1)\lambda - \mu)t} M_j(t) \to 2^{(1-j)/N} C_0 / N$ as $t \to +\infty$
(applied when $\mu < (2^{1/N} - 1)\lambda$ and $C_0 > 0$). -/
theorem tendsto_stageMean_supercritical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (mu : ℝ) (j : Fin N) :
    Tendsto
      (fun t ↦
        Real.exp (-((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t)) *
          stageMean N C0 lam mu t j)
      atTop (nhds ((2 : ℝ) ^ (-((j.1 : ℝ) / (N : ℝ))) * C0 / (N : ℝ))) :=
  tendsto_exp_neg_mul_stageMean hN C0 hlam mu j

/-- Asymptotic stage-ratio limit: when $N > 0$, $\lambda > 0$, and $C_0 > 0$
(applied in the supercritical regime $\mu < (2^{1/N} - 1)\lambda$),
$\lim_{t \to +\infty} M_1(t) / M_N(t) = 2^{(N-1)/N}$. -/
theorem tendsto_stageMean_ratio_supercritical {N : ℕ} (hN : 0 < N) {C0 lam : ℝ}
    (hC0 : 0 < C0) (hlam : 0 < lam) (mu : ℝ) :
    Tendsto
      (fun t ↦
        stageMean N C0 lam mu t ⟨0, hN⟩ /
          stageMean N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
      atTop (nhds ((2 : ℝ) ^ (((N : ℝ) - 1) / (N : ℝ)))) := by
  have h0 := tendsto_stageMean_supercritical hN C0 hlam mu ⟨0, hN⟩
  have hlast :=
    tendsto_stageMean_supercritical hN C0 hlam mu ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdenom_ne :
      (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℝ)) / (N : ℝ))) * C0 / (N : ℝ) ≠ 0 := by
    have hrpos : 0 < (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℝ)) / (N : ℝ))) :=
      Real.rpow_pos_of_pos two_pos _
    positivity
  convert h0.div hlast hdenom_ne using 1
  · ext t
    exact (mul_div_mul_left _ _ (Real.exp_ne_zero _)).symm
  · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
    have hr_ne : (2 : ℝ) ^ (-(((N : ℝ) - 1) / (N : ℝ))) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos two_pos _)
    have hsub : ((N : ℝ) - 1) / (N : ℝ) = (0 : ℝ) - (-(((N : ℝ) - 1) / (N : ℝ))) := by ring
    simp only [Nat.cast_zero, zero_div, neg_zero]
    rw [hcast, hsub, Real.rpow_sub two_pos]
    field_simp [hC0.ne', hNpos.ne', hr_ne]
    congr 2; ring_nf

/-- Supercritical total-population asymptotics: when $\lambda > 0$,
$e^{-((2^{1/N}-1)\lambda - \mu)t} M(t) \to 2^{1/N} C_0 / (2 N (2^{1/N} - 1))$ as
$t \to +\infty$ (applied when $\mu < (2^{1/N} - 1)\lambda$ and $C_0 > 0$). -/
theorem tendsto_totalMean_supercritical {N : ℕ} (hN : 0 < N) (C0 : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (mu : ℝ) :
    Tendsto
      (fun t ↦
        Real.exp (-((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t)) *
          totalMean N C0 lam mu t)
      atTop
      (nhds
        ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
          (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)))) :=
  tendsto_exp_neg_mul_totalMean hN C0 hlam mu

/-- Comparison with the single-stage model ($N = 1$, Section 2.2): for $N \ge 2$ and $\lambda > 0$,
the multi-stage exponential growth rate $(2^{1/N} - 1)\lambda - \mu$ is strictly smaller than the
single-stage growth rate $\lambda - \mu$. -/
theorem multiStage_growthRate_lt_singleStage {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (mu : ℝ) :
    ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu < lam - mu := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hexp_lt : (1 : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hNgt1
  have hrpow_lt : (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  nlinarith

/-- For $N \ge 2$, the asymptotic prefactor $\frac{2^{1/N}}{2 N (2^{1/N} - 1)}$ in
`\label{Mlimit}` is strictly less than the single-stage ($N = 1$) prefactor $1$. -/
theorem multiStage_asymptoticPrefactor_lt_one {N : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) /
      (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) < 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hNpos)
  have hrN : r ^ N = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel hNpos.ne',
      Real.rpow_one]
  have hsum : (∑ k ∈ Finset.range N, r ^ k) * (r - 1) = 1 := by
    rw [geom_sum_mul, hrN]
    norm_num
  have hsum_lt : ∑ k ∈ Finset.range N, r ^ k < (N : ℝ) * r ^ (N - 1) := by
    have hcard : (N : ℝ) * r ^ (N - 1) = ∑ _k ∈ Finset.range N, r ^ (N - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcard]
    refine Finset.sum_lt_sum (fun k hk ↦ ?_) ?_
    · exact pow_le_pow_right₀ hr1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [pow_zero]
      exact one_lt_pow₀ hr1 (by omega)
  have hr_pow_eq : r * r ^ (N - 1) = 2 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N), hrN]
  have hpos_r1 : 0 < r - 1 := sub_pos.mpr hr1
  have hden_pos : 0 < 2 * (N : ℝ) * (r - 1) := by positivity
  rw [div_lt_one hden_pos]
  have hmul := mul_lt_mul_of_pos_right hsum_lt hpos_r1
  rw [hsum] at hmul
  have hrpos : 0 < r := by positivity
  have hmul_r := mul_lt_mul_of_pos_left hmul hrpos
  calc r = r * 1 := (mul_one r).symm
    _ < r * ((N : ℝ) * r ^ (N - 1) * (r - 1)) := hmul_r
    _ = (N : ℝ) * (r * r ^ (N - 1)) * (r - 1) := by ring
    _ = 2 * (N : ℝ) * (r - 1) := by rw [hr_pow_eq]; ring

/-- Full asymptotic comparison with the single-stage model ($N = 1$): for
$N \ge 2$, $C_0 > 0$, $\lambda > 0$, and $t \ge 0$, the asymptotic total population formula from
`\label{Mlimit}` for $N$ stages is strictly smaller than the single-stage ($N = 1$) formula
$C_0 e^{(\lambda - \mu) t}$. -/
theorem multiStage_asymptotic_lt_singleStage {N : ℕ} (hN : 2 ≤ N) {C0 lam : ℝ} (hC0 : 0 < C0)
    (hlam : 0 < lam) (mu : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) *
        Real.exp ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t) <
      C0 * Real.exp ((lam - mu) * t) := by
  have hpref := multiStage_asymptoticPrefactor_lt_one hN
  have hrate := multiStage_growthRate_lt_singleStage hN hlam mu
  have hexp_le :
      Real.exp ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t) ≤
        Real.exp ((lam - mu) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate.le ht)
  have hexp_pos : 0 < Real.exp ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t) :=
    Real.exp_pos _
  have hprefC0 :
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) <
        C0 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
            (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1))
        = (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) /
            (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) * C0 := by ring
      _ < 1 * C0 := mul_lt_mul_of_pos_right hpref hC0
      _ = C0 := one_mul C0
  calc (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 / (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) *
          Real.exp ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t)
      < C0 * Real.exp ((((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) * lam - mu) * t) :=
        mul_lt_mul_of_pos_right hprefC0 hexp_pos
    _ ≤ C0 * Real.exp ((lam - mu) * t) := mul_le_mul_of_nonneg_left hexp_le hC0.le

/-! ### Mean fraction of cells at each stage -/

/-- Mean fraction of cells in stage $j \in \{1, \dots, N\}$ at time $t$, defined by
$P_j(t) = M_j(t) / M(t)$. -/
noncomputable def stageProportion (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) : ℝ :=
  stageMean N C0 lam mu t j / totalMean N C0 lam mu t

lemma stageProportion_def (N : ℕ) (C0 lam mu t : ℝ) (j : Fin N) :
    stageProportion N C0 lam mu t j =
      stageMean N C0 lam mu t j / totalMean N C0 lam mu t := by
  unfold stageProportion; rfl

/-- Autonomous nonlinear ODE system satisfied by the mean stage proportions $P_j(t)$:
$\frac{dP_1}{dt} = \lambda(2 P_N - P_1 - P_1 P_N)$ and
$\frac{dP_j}{dt} = \lambda(P_{j-1} - P_j - P_j P_N)$ for $j \ge 2$. -/
theorem hasDerivAt_stageProportion {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ)
    (hM : totalMean N C0 lam mu t ≠ 0) (j : Fin N) :
    HasDerivAt (fun s ↦ stageProportion N C0 lam mu s j)
      (if hj : j.1 = 0 then
        lam * (2 * stageProportion N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ -
          stageProportion N C0 lam mu t j -
          stageProportion N C0 lam mu t j *
            stageProportion N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)
      else
        lam * (stageProportion N C0 lam mu t ⟨j.1 - 1, by omega⟩ -
          stageProportion N C0 lam mu t j -
          stageProportion N C0 lam mu t j *
            stageProportion N C0 lam mu t ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) t := by
  have hfun :
      (fun s ↦ stageProportion N C0 lam mu s j) =
      fun s ↦ stageMean N C0 lam mu s j / totalMean N C0 lam mu s := by
    ext s; exact stageProportion_def N C0 lam mu s j
  rw [hfun]
  have hnum := (isIdenticalRateODESol_iff lam mu (stageMean N C0 lam mu)).mp
    (stageMean_isIdenticalRateODESol hN C0 lam mu) t j
  have hden := hasDerivAt_totalMean hN C0 lam mu t
  convert hnum.div hden hM using 1
  simp only [stageProportion_def]
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceDIte]; field_simp [hM]; ring
  · simp only [hj, ↓reduceDIte]; field_simp [hM]; ring

/-- Steady-state fraction of cells in stage $j \in \{1, \dots, N\}$ (`\label{ss}`, Eq. (2.16)):
$P_j^* = 2^{(N-j)/N} (2^{1/N} - 1)$ in 1-based indexing (here $j \in \{0, \dots, N-1\}$). -/
noncomputable def steadyStateProportion (N : ℕ) (j : Fin N) : ℝ :=
  (2 : ℝ) ^ (((N : ℝ) - 1 - (j.1 : ℝ)) / (N : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)

lemma steadyStateProportion_def (N : ℕ) (j : Fin N) :
    steadyStateProportion N j =
      (2 : ℝ) ^ (((N : ℝ) - 1 - (j.1 : ℝ)) / (N : ℝ)) *
        ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) := by
  unfold steadyStateProportion; rfl

private lemma steadyStateProportion_last {N : ℕ} (hN : 0 < N) :
    steadyStateProportion N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1 := by
  rw [steadyStateProportion_def]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  simp [hcast]

/-- Steady-state recurrence relations:
$P_1^* = \frac{2 P_N^*}{1 + P_N^*}$ and $P_j^* = \frac{P_{j-1}^*}{1 + P_N^*}$ for
$j = 2, \dots, N$. -/
theorem steadyStateProportion_recurrence {N : ℕ} (hN : 0 < N) :
    steadyStateProportion N ⟨0, hN⟩ =
      2 * steadyStateProportion N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ /
        (1 + steadyStateProportion N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) ∧
    ∀ (j : Fin N), j.1 ≠ 0 →
      steadyStateProportion N j =
        steadyStateProportion N ⟨j.1 - 1, by omega⟩ /
          (1 + steadyStateProportion N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos two_pos _
  rw [steadyStateProportion_last hN]
  have hden : 1 + ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1) = (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by ring
  rw [hden]
  refine ⟨?_, ?_⟩
  · rw [steadyStateProportion_def]
    simp only [Nat.cast_zero, sub_zero]
    have hexp : ((N : ℝ) - 1) / (N : ℝ) = (1 : ℝ) - (1 : ℝ) / (N : ℝ) := by
      field_simp [hNpos.ne']
    rw [hexp, Real.rpow_sub two_pos, Real.rpow_one]
    field_simp [hrpos.ne']
  · intro j hj
    rw [steadyStateProportion_def, steadyStateProportion_def]
    have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
    have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by simp [Nat.cast_sub hj1]
    have hexp :
        ((N : ℝ) - 1 - (j.1 : ℝ)) / (N : ℝ) =
        ((N : ℝ) - 1 - ((j.1 - 1 : ℕ) : ℝ)) / (N : ℝ) - (1 : ℝ) / (N : ℝ) := by
      rw [hcast]; field_simp [hNpos.ne']; ring
    rw [hexp, Real.rpow_sub two_pos]
    field_simp [hrpos.ne']

/-- Stage-by-stage strict decrease of steady-state proportions (Section 2.3): for $N \ge 2$ and
$j \ge 2$, $P_j^* < P_{j-1}^*$. -/
theorem steadyStateProportion_strictAnti {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (hj : j.1 ≠ 0) :
    steadyStateProportion N j < steadyStateProportion N ⟨j.1 - 1, by omega⟩ := by
  rw [steadyStateProportion_def, steadyStateProportion_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj
  have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by simp [Nat.cast_sub hj1]
  have hexp_lt :
      ((N : ℝ) - 1 - (j.1 : ℝ)) / (N : ℝ) <
      ((N : ℝ) - 1 - ((j.1 - 1 : ℕ) : ℝ)) / (N : ℝ) := by
    rw [hcast, div_lt_div_iff_of_pos_right hNpos]; linarith
  have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
  have hfactor_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.one_lt_rpow one_lt_two (one_div_pos.mpr hNpos)
    linarith
  exact mul_lt_mul_of_pos_right hrpow_lt hfactor_pos

/-- Normalization of the steady-state stage proportions: $\sum_{j=1}^N P_j^* = 1$ for all
$N > 0$. -/
theorem sum_steadyStateProportion {N : ℕ} (hN : 0 < N) :
    ∑ j : Fin N, steadyStateProportion N j = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hterm : ∀ j : Fin N, steadyStateProportion N j = r ^ (N - 1 - j.1) * (r - 1) := by
    intro j
    rw [steadyStateProportion_def]
    congr 1
    have hjle : j.1 ≤ N - 1 := Nat.le_sub_one_of_lt j.2
    have hcast : ((N - 1 - j.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (j.1 : ℝ) := by
      rw [Nat.cast_sub hjle, Nat.cast_sub hN, Nat.cast_one]
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, hcast]
    congr 1
    field_simp [hNpos.ne']
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_fin_eq_sum_range (n := N)]
  have hrange :
      (∑ x ∈ Finset.range N, if h : x < N then r ^ (N - 1 - x) else 0) =
      ∑ x ∈ Finset.range N, r ^ (N - 1 - x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [Finset.mem_range.mp hx]
  rw [hrange, Finset.sum_range_reflect (fun x ↦ r ^ x) N, geom_sum_mul]
  have hrN : r ^ N = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel hNpos.ne',
      Real.rpow_one]
  rw [hrN]
  norm_num

/-- Convergence to the steady-state stage distribution (Section 2.3): when $N > 0$, $\lambda > 0$,
and $C_0 > 0$, $\lim_{t \to +\infty} P_j(t) = P_j^*$ for every stage $j$
(applied in the supercritical regime $\mu < (2^{1/N} - 1)\lambda$). -/
theorem tendsto_stageProportion_supercritical {N : ℕ} (hN : 0 < N) {C0 lam : ℝ}
    (hC0 : 0 < C0) (hlam : 0 < lam) (mu : ℝ) (j : Fin N) :
    Tendsto (fun t ↦ stageProportion N C0 lam mu t j)
      atTop (nhds (steadyStateProportion N j)) := by
  have hnum := tendsto_stageMean_supercritical hN C0 hlam mu j
  have hden := tendsto_totalMean_supercritical hN C0 hlam mu
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfactor_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.one_lt_rpow one_lt_two (one_div_pos.mpr hNpos)
    linarith
  have hrpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hden_ne :
      (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * C0 /
        (2 * (N : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) - 1)) ≠ 0 := by
    positivity
  convert hnum.div hden hden_ne using 1
  · ext t
    rw [Pi.div_apply, mul_div_mul_left _ _ (Real.exp_ne_zero _), stageProportion_def]
  · rw [steadyStateProportion_def]
    have hexp :
        ((N : ℝ) - 1 - (j.1 : ℝ)) / (N : ℝ) =
        (1 : ℝ) + (-((j.1 : ℝ) / (N : ℝ)) - (1 : ℝ) / (N : ℝ)) := by
      field_simp [hNpos.ne']; ring
    rw [hexp, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_sub two_pos]
    field_simp [hC0.ne', hNpos.ne', hrpos.ne', hfactor_pos.ne']

end Papers.arxiv_2112_00371
