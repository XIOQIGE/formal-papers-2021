module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "On the partial sums of Riordan
   arrays", arXiv:2108.13537, https://arxiv.org/abs/2108.13537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13537.Defs
public import Papers.arxiv_2108_13537.RowPartialSum
public import PaperLib.Combinatorics.Riordan.Exponential
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generalized Stirling Numbers and Characteristic Polynomials (§7)

Formalizes Section 7 ("Generalized Stirling numbers") of `arXiv:2108.13537v1`
(`main.tex:774-814`): the scaled binomial Riordan array
`((1 - rx)⁻¹, x/(1 - rx))`, the inverse of its row partial sum as the production matrix of
the generalized Stirling exponential Riordan array `[exp(-(r+1) F_r), F_r]`
(`(1 - rx)^{-(r+1)/r}, (1/r) ln(1 - rx)`), the `r = 1` specialization (`A049444`, inverse
`A143494` `[e^{2x}, 1 - e^x]`), and the characteristic polynomial of the leading principal minors
of `H₁ = rowPartialSumH (pascal R)`. All results hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex:774-814`, `arXiv:2108.13537v1`)

- `main.tex:775-798`: `genStirlingLogSeries_one`, `genStirlingFirstArray_one_g`,
  `genStirlingFirstArray_one_six_by_six_witness`.
- `main.tex:800-802` (Proposition): `rBinomialArray`, `rBinomialArray_one`, `rBinomialArray_entry`,
  `rBinomialArray_mul`, `inv_rBinomialArray`, `rowPartialSumH_rBinomialArray_apply`,
  `genStirlingLogSeries`, `genStirlingFirstArray`, `genStirlingFirstArray_g_of_unit`,
  `genStirlingFirstArray_ltMul_rowPartialSumH`, `inv_genStirlingFirstArray_ltMul_shiftRow`,
  `leadPrincipal_genStirlingFirstArray_mul_rowPartialSumH`.
- `main.tex:803-814`: `genStirlingSecondOne`, `genStirlingFirstArray_one_mul_genStirlingSecondOne`,
  `inv_genStirlingFirstArray_one`, `inv_genStirlingSecondOne`,
  `genStirlingSecondOne_six_by_six_witness`, `det_rowPartialSumH_pascal_sub_X_smul_one`,
  `charpoly_rowPartialSumH_pascal`.

## Formalization Notes

At `main.tex:776-785`, the displayed `6 × 6` matrix is the finite `6 × 6` inverse
`rowPartialSumFinInv (pascal ℤ) 5` (with last row `(-1, 5, -10, 10, -5, 1)`), whereas generating
all rows of `A049444` and computing the principal-minor characteristic polynomials (`main.tex:813`)
uses the infinite Hessenberg matrix `H₁ = rowPartialSumH (pascal R)` (which agrees with
`rowPartialSumFinInv (pascal R) 5` on rows `0..4`).
-/

public section

namespace Papers.arxiv_2108_13537

open Combinatorics PowerSeries
open scoped PowerSeries

section GeneralizedStirling

private lemma invOneSubX_rescale_mul {R : Type*} [CommRing R] (r : R) :
    (1 - r • PowerSeries.X) * (invOneSubX R).rescale r = 1 := by
  have h := congrArg (rescale r) (one_sub_X_mul_invOneSubX R)
  rwa [map_mul, map_sub, map_one, rescale_X, ← smul_eq_C_mul] at h

private lemma invOneSubX_rescale_coeff {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    PowerSeries.coeff n ((invOneSubX R).rescale r) = r ^ n := by
  rw [coeff_rescale, coeff_invOneSubX, mul_one]

private lemma derivative_rescale {R : Type*} [CommRing R] (r : R) (f : R⟦X⟧) :
    d⁄dX (f.rescale r) = r • (d⁄dX f).rescale r := by
  rw [rescale_eq_subst, derivative_subst (HasSubst.smul_X' r), Derivation.map_smul, derivative_X,
    ← rescale_eq_subst, mul_smul_comm, mul_one]

/-- The scaled Pascal Riordan array `(1 / (1 - r x), x / (1 - r x))`. -/
noncomputable def rBinomialArray {R : Type*} [CommRing R] (r : R) : RiordanArray R where
  g := (invOneSubX R).rescale r
  f := X * (invOneSubX R).rescale r
  isUnit_constantCoeff_g := by
    rw [← coeff_zero_eq_constantCoeff_apply, invOneSubX_rescale_coeff, pow_zero]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [coeff_succ_X_mul 0, invOneSubX_rescale_coeff, pow_zero]; exact isUnit_one

/-- Unfolding formula for `rBinomialArray`. -/
theorem rBinomialArray_def {R : Type*} [CommRing R] (r : R) :
    (rBinomialArray r).g = (invOneSubX R).rescale r ∧
      (rBinomialArray r).f = PowerSeries.X * (invOneSubX R).rescale r := by exact ⟨rfl, rfl⟩

/-- First generating series of `rBinomialArray r`. -/
@[simp] theorem rBinomialArray_g {R : Type*} [CommRing R] (r : R) :
    (rBinomialArray r).g = (invOneSubX R).rescale r := by rfl

/-- Second generating series of `rBinomialArray r`. -/
@[simp] theorem rBinomialArray_f {R : Type*} [CommRing R] (r : R) :
    (rBinomialArray r).f = PowerSeries.X * (invOneSubX R).rescale r := by rfl

/-- Specialization `rBinomialArray (1 : R) = RiordanArray.pascal R`. -/
theorem rBinomialArray_one (R : Type*) [CommRing R] :
    rBinomialArray (1 : R) = RiordanArray.pascal R := by ext : 1 <;> simp

/-- Closed entry formula `(rBinomialArray r).entry n k = choose n k * r ^ (n - k)`. -/
theorem rBinomialArray_entry {R : Type*} [CommRing R] (r : R) (n k : ℕ) :
    (rBinomialArray r).entry n k = (n.choose k : R) * r ^ (n - k) := by
  rw [RiordanArray.entry_def, rBinomialArray_g, rBinomialArray_f, mul_pow, ← mul_assoc,
    mul_comm ((invOneSubX R).rescale r) (X ^ k), mul_assoc, ← pow_succ', ← map_pow (rescale r),
    invOneSubX_pow_succ, coeff_X_pow_mul']
  by_cases hk : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), coeff_rescale, coeff_mk,
      Nat.sub_add_cancel hk, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul]

/-- Multiplicative homomorphism `rBinomialArray r₁ * rBinomialArray r₂ =
rBinomialArray (r₁ + r₂)`. -/
theorem rBinomialArray_mul {R : Type*} [CommRing R] (r₁ r₂ : R) :
    rBinomialArray r₁ * rBinomialArray r₂ = rBinomialArray (r₁ + r₂) := by
  have hu : IsUnit (1 - (r₁ + r₂) • X : R⟦X⟧) := by rw [isUnit_iff_constantCoeff]; simp
  have hsub : (1 - r₂ • (rBinomialArray r₁).f) *
      ((invOneSubX R).rescale r₂).subst (rBinomialArray r₁).f = 1 := by
    have hs := subst_mul (rBinomialArray r₁).hasSubst_f (1 - r₂ • X) ((invOneSubX R).rescale r₂)
    rwa [invOneSubX_rescale_mul, subst_one, subst_sub (rBinomialArray r₁).hasSubst_f, subst_one,
      subst_smul (rBinomialArray r₁).hasSubst_f, subst_X (rBinomialArray r₁).hasSubst_f,
      eq_comm] at hs
  have hmul : (1 - r₁ • X) * (1 - r₂ • (rBinomialArray r₁).f) = 1 - (r₁ + r₂) • X := by
    rw [rBinomialArray_f, mul_sub, mul_one, mul_smul_comm, mul_left_comm, invOneSubX_rescale_mul,
      mul_one, add_smul]; ring
  have hg : (rBinomialArray r₁ * rBinomialArray r₂).g = (rBinomialArray (r₁ + r₂)).g := by
    apply hu.mul_left_cancel
    rw [RiordanArray.mul_g, rBinomialArray_g, rBinomialArray_g, rBinomialArray_g,
      invOneSubX_rescale_mul, ← hmul, mul_mul_mul_comm, invOneSubX_rescale_mul, hsub, mul_one]
  refine RiordanArray.ext hg ?_
  rw [RiordanArray.mul_f, rBinomialArray_f r₂, subst_mul (rBinomialArray r₁).hasSubst_f,
    subst_X (rBinomialArray r₁).hasSubst_f]
  conv_lhs => lhs; rw [rBinomialArray_f]
  rw [mul_assoc, ← rBinomialArray_g r₁, ← rBinomialArray_g r₂, ← RiordanArray.mul_g, hg,
    rBinomialArray_g, rBinomialArray_f]

/-- Inverse of `rBinomialArray r` is `rBinomialArray (-r)`. -/
@[simp] theorem inv_rBinomialArray {R : Type*} [CommRing R] (r : R) :
    (rBinomialArray r)⁻¹ = rBinomialArray (-r) := by
  rw [_root_.inv_eq_iff_mul_eq_one, rBinomialArray_mul, add_neg_cancel]
  ext : 1 <;> simp [rescale_zero]

/-- Explicit entry formula for `rowPartialSumH (rBinomialArray r)`. -/
theorem rowPartialSumH_rBinomialArray_apply {R : Type*} [CommRing R] (r : R) (i k : ℕ) :
    rowPartialSumH (rBinomialArray r) i k =
      (i.choose k : R) * (-r) ^ (i - k) - ((i + 1).choose k : R) * (-r) ^ (i + 1 - k) := by
  rw [rowPartialSumH_eq_sub, inv_rBinomialArray, rBinomialArray_entry, rBinomialArray_entry]

section GenStirlingGeneral

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal logarithmic multiplier series `(1 / r) ln(1 - r X) = - ∑_{n ≥ 1} r^{n-1} X^n / n`. -/
noncomputable def genStirlingLogSeries (r : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else -(r ^ (n - 1) * algebraMap ℚ R (1 / (n : ℚ)))

/-- Unfolding formula for `genStirlingLogSeries`. -/
theorem genStirlingLogSeries_def (r : R) : genStirlingLogSeries r = PowerSeries.mk fun n ↦
    if n = 0 then 0 else -(r ^ (n - 1) * algebraMap ℚ R (1 / (n : ℚ))) := by rfl

/-- Coefficient evaluation for `genStirlingLogSeries`. -/
@[simp, grind =] theorem coeff_genStirlingLogSeries (r : R) (n : ℕ) :
    PowerSeries.coeff n (genStirlingLogSeries r) =
      if n = 0 then 0 else -(r ^ (n - 1) * algebraMap ℚ R (1 / (n : ℚ))) := by
  rw [genStirlingLogSeries_def, coeff_mk]

/-- Constant coefficient of `genStirlingLogSeries r` is `0`. -/
@[simp] theorem constantCoeff_genStirlingLogSeries (r : R) :
    PowerSeries.constantCoeff (genStirlingLogSeries r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_genStirlingLogSeries]; rfl

/-- Linear coefficient of `genStirlingLogSeries r` is `-1`. -/
theorem coeff_one_genStirlingLogSeries (r : R) :
    PowerSeries.coeff 1 (genStirlingLogSeries r) = -1 := by simp

/-- Formal derivative `d⁄dX (genStirlingLogSeries r) = - (1 - r X)⁻¹`. -/
theorem derivative_genStirlingLogSeries (r : R) :
    d⁄dX (genStirlingLogSeries r) = -(invOneSubX R).rescale r := by
  ext n; rw [coeff_derivative, coeff_genStirlingLogSeries,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), map_neg,
    invOneSubX_rescale_coeff, Nat.add_sub_cancel, neg_mul, neg_inj,
    show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, mul_assoc, ← map_mul,
    show (1 / ((n + 1 : ℕ) : ℚ)) * ((n : ℚ) + 1) = 1 by
      push_cast; field_simp [show (n : ℚ) + 1 ≠ 0 by positivity], map_one, mul_one]

/-- Multiplication by `C r` identifies `genStirlingLogSeries r` with `ln(1 - r X)`. -/
theorem C_mul_genStirlingLogSeries (r : R) :
    PowerSeries.C r * genStirlingLogSeries r =
      (PowerSeries.log R).subst (-(r • PowerSeries.X)) := by
  rw [← neg_smul, ← rescale_eq_subst]; ext n
  rw [coeff_C_mul, coeff_rescale, coeff_genStirlingLogSeries, coeff_log]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, div_eq_mul_inv, one_mul,
      map_mul, map_pow, map_neg, map_one]
    have hpow : (-r) ^ (n + 1) * (-1 : R) ^ (n + 1 + 1) = -(r ^ (n + 1)) := by
      rw [neg_pow r (n + 1), mul_right_comm _ (r ^ (n + 1)), ← pow_add,
        show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [mul_neg, ← mul_assoc r (r ^ n), ← pow_succ', ← mul_assoc ((-r) ^ (n + 1)), hpow, neg_mul]

/-- When `r` is a unit `u`, `genStirlingLogSeries r = (u⁻¹) • ln(1 - r X)`. -/
theorem genStirlingLogSeries_of_unit (u : Rˣ) :
    genStirlingLogSeries (u : R) =
      ((u⁻¹ : Rˣ) : R) • (PowerSeries.log R).subst (-((u : R) • PowerSeries.X)) := by
  rw [← C_mul_genStirlingLogSeries, smul_eq_C_mul, ← mul_assoc, ← map_mul, Units.inv_mul,
    map_one, one_mul]

/-- The exponential Riordan array `[exp(-(r + 1) F_r), F_r]` of generalized Stirling numbers of
the first kind, where `F_r = genStirlingLogSeries r`. -/
noncomputable def genStirlingFirstArray (r : R) : ExpRiordanArray R where
  g := (PowerSeries.exp R).subst (-(r + 1) • genStirlingLogSeries r)
  f := genStirlingLogSeries r
  isUnit_constantCoeff_g := by
    have hc : MvPowerSeries.constantCoeff (-(r + 1) • genStirlingLogSeries r) = 0 := by
      rw [← constantCoeff_eq, constantCoeff_smul, constantCoeff_genStirlingLogSeries, smul_zero]
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hc, constantCoeff_exp,
      map_one]; exact isUnit_one
  constantCoeff_f := constantCoeff_genStirlingLogSeries r
  isUnit_coeff_one_f := by rw [coeff_one_genStirlingLogSeries]; exact isUnit_one.neg

/-- Unfolding formula for `genStirlingFirstArray`. -/
theorem genStirlingFirstArray_def (r : R) :
    (genStirlingFirstArray r).g = (PowerSeries.exp R).subst (-(r + 1) • genStirlingLogSeries r) ∧
      (genStirlingFirstArray r).f = genStirlingLogSeries r := by exact ⟨rfl, rfl⟩

/-- First generating series of `genStirlingFirstArray r`. -/
@[simp] theorem genStirlingFirstArray_g (r : R) :
    (genStirlingFirstArray r).g =
      (PowerSeries.exp R).subst (-(r + 1) • genStirlingLogSeries r) := by rfl

/-- Second generating series of `genStirlingFirstArray r`. -/
@[simp] theorem genStirlingFirstArray_f (r : R) :
    (genStirlingFirstArray r).f = genStirlingLogSeries r := by rfl

/-- Identification of `(genStirlingFirstArray u).g` with `(1 - u X)^(-(u+1)/u)`. -/
theorem genStirlingFirstArray_g_of_unit [BinomialRing R] (u : Rˣ) :
    (genStirlingFirstArray (u : R)).g =
      (PowerSeries.binomialSeries R (-((u : R) + 1) * ((u⁻¹ : Rˣ) : R))).subst
        (-((u : R) • PowerSeries.X)) := by
  have hsub_log : HasSubst (C (-((u : R) + 1) * ((u⁻¹ : Rˣ) : R)) * log R) :=
    HasSubst.log.mul_right
  have hsub_rX : HasSubst (-((u : R) • (PowerSeries.X : R⟦X⟧))) := by
    rw [← neg_smul]; exact HasSubst.smul_X' (-(u : R))
  have harg : -((u : R) + 1) • genStirlingLogSeries (u : R) =
      (C (-((u : R) + 1) * ((u⁻¹ : Rˣ) : R)) * log R).subst (-((u : R) • X)) := by
    rw [subst_mul hsub_rX, subst_C, genStirlingLogSeries_of_unit u, smul_eq_C_mul, smul_eq_C_mul,
      ← mul_assoc, ← map_mul]; congr 1
  rw [genStirlingFirstArray_g, harg, ← subst_comp_subst_apply hsub_log hsub_rX (exp R),
    subst_exp_C_mul_log]

private lemma exp_subst_smul_logSeries_deriv (a r : R) :
    d⁄dX ((exp R).subst (a • genStirlingLogSeries r)) =
      -(a • ((exp R).subst (a • genStirlingLogSeries r) * (invOneSubX R).rescale r)) := by
  have hsub : HasSubst (a • genStirlingLogSeries r) := .of_constantCoeff_zero' (by simp)
  rw [derivative_subst hsub, derivative_exp, Derivation.map_smul, derivative_genStirlingLogSeries,
    smul_neg, mul_neg, mul_smul_comm]

private lemma exp_subst_neg_r_smul_logSeries (r : R) :
    (exp R).subst (-r • genStirlingLogSeries r) = (invOneSubX R).rescale r := by
  have : HasUniqueDiv R := .of_module_rat R
  let E : R⟦X⟧ := (exp R).subst (-r • genStirlingLogSeries r)
  have hd : d⁄dX (E * (1 - r • X)) = 0 := by
    rw [Derivation.leibniz, exp_subst_smul_logSeries_deriv, neg_smul, neg_neg, map_sub,
      derivative_one, Derivation.map_smul, derivative_X, zero_sub, smul_eq_mul, smul_eq_mul]
    dsimp [E]; simp only [smul_eq_C_mul, map_neg, neg_mul]
    have hmul : (1 - C r * X) * (invOneSubX R).rescale r = 1 := by
      simpa [smul_eq_C_mul] using invOneSubX_rescale_mul r
    linear_combination (exp R).subst (-(C r * genStirlingLogSeries r)) * C r * hmul
  have hc0 : constantCoeff (E * (1 - r • X)) = 1 := by
    have h0 : MvPowerSeries.constantCoeff (-r • genStirlingLogSeries r) = 0 := by
      rw [← constantCoeff_eq, constantCoeff_smul, constantCoeff_genStirlingLogSeries, smul_zero]
    rw [map_mul, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0,
      constantCoeff_exp, map_one, one_mul]; simp
  have hmul : E * (1 - r • X) = 1 :=
    PowerSeries.derivative.ext (by rw [hd, derivative_one]) (by simpa using hc0)
  rw [← one_mul ((invOneSubX R).rescale r), ← hmul, mul_assoc, invOneSubX_rescale_mul, mul_one]

private lemma inv_factorial_mul_factorial (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma inv_factorial_succ_mul (k : ℕ) :
    algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k : R) + 1) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
  rw [show ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) by simp, ← map_mul]
  exact congrArg (algebraMap ℚ R) (by
    rw [Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)])

/-- `rowPartialSumH (rBinomialArray r)` is the production matrix of `genStirlingFirstArray r`. -/
theorem genStirlingFirstArray_ltMul_rowPartialSumH (r : R) :
    (genStirlingFirstArray r).toMatrix.ltMul (rowPartialSumH (rBinomialArray r)) =
      Combinatorics.shiftRowMatrix (genStirlingFirstArray r).toMatrix := by
  let E := genStirlingFirstArray r; let Q := (invOneSubX R).rescale r
  have hdEg : d⁄dX E.g = (r + 1) • (E.g * Q) := by
    dsimp [E, Q]; rw [genStirlingFirstArray_g, exp_subst_smul_logSeries_deriv, neg_smul, neg_neg]
  have hdEf : d⁄dX E.f = -Q := derivative_genStirlingLogSeries r
  let S : ℕ → R⟦X⟧ := fun k ↦
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (X ^ k * (exp R).rescale (-r))
  have hfac_succ (m : ℕ) : C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ))) * ((m : R⟦X⟧) + 1) =
      C (algebraMap ℚ R (1 / (m.factorial : ℚ))) := by
    rw [← map_natCast C, ← map_one C, ← map_add, ← map_mul, inv_factorial_succ_mul]
  have hS_coeff (k j : ℕ) :
      (j.factorial : R) * coeff j (S k) = (rBinomialArray (-r)).entry j k := by
    simp only [S, coeff_smul, smul_eq_mul, coeff_X_pow_mul', rBinomialArray_entry]
    by_cases hk : k ≤ j
    · have hfac : ((j.choose k : ℚ) * (k.factorial : ℚ) * ((j - k).factorial : ℚ)) =
          (j.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hq : (j.factorial : ℚ) * (1 / (k.factorial : ℚ) * (1 / ((j - k).factorial : ℚ))) =
          (j.choose k : ℚ) := by
        rw [← hfac]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - k))]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), coeff_rescale, coeff_exp,
        show (j.factorial : R) * (algebraMap ℚ R (1 / (k.factorial : ℚ)) * ((-r) ^ (j - k) *
            algebraMap ℚ R (1 / ((j - k).factorial : ℚ)))) = algebraMap ℚ R ((j.factorial : ℚ) *
              (1 / (k.factorial : ℚ) * (1 / ((j - k).factorial : ℚ)))) * (-r) ^ (j - k) by
          rw [map_mul, map_mul, map_natCast]; ring, hq, map_natCast]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero, mul_zero,
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul]
  have hS_deriv_zero : d⁄dX (S 0) = (-r) • S 0 := by
    dsimp [S]
    rw [pow_zero, one_mul, Derivation.map_smul, derivative_rescale, derivative_exp, smul_comm]
  have hS_deriv_succ (k : ℕ) : d⁄dX (S (k + 1)) = S k + (-r) • S (k + 1) := by
    dsimp [S]; rw [Derivation.map_smul, Derivation.leibniz, derivative_pow, derivative_X, mul_one,
      Nat.add_sub_cancel, derivative_rescale, derivative_exp, smul_eq_mul, smul_eq_mul,
      smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
    push_cast; linear_combination (X ^ k * (exp R).rescale (-r)) * hfac_succ k
  have hexp_sub : ((exp R).rescale (-r)).subst E.f = Q := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' (-r)) E.hasSubst_f,
      subst_smul E.hasSubst_f, subst_X E.hasSubst_f]; exact exp_subst_neg_r_smul_logSeries r
  have hS_subst (m : ℕ) :
      (S m).subst E.f = algebraMap ℚ R (1 / (m.factorial : ℚ)) • (E.f ^ m * Q) := by
    dsimp [S]; rw [subst_smul E.hasSubst_f, subst_mul E.hasSubst_f, subst_pow E.hasSubst_f,
      subst_X E.hasSubst_f, hexp_sub]
  ext n k; rw [Matrix.ltMul_apply, Combinatorics.shiftRowMatrix_apply]
  simp_rw [ExpRiordanArray.toMatrix_apply]
  have hrow : ∑ j ∈ Finset.range (n + 1), E.entry n j * rowPartialSumH (rBinomialArray r) j k =
      (n.factorial : R) * coeff n (E.g * (S k - d⁄dX (S k)).subst E.f) := by
    have hc : ∑ j ∈ Finset.range (n + 1), E.entry n j * rowPartialSumH (rBinomialArray r) j k =
        ∑ j ∈ Finset.range (n + 1),
          E.entry n j * ((j.factorial : R) * coeff j (S k - d⁄dX (S k))) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hsucc : (j.factorial : R) * (coeff (j + 1) (S k) * ((j : R) + 1)) =
            ((j + 1).factorial : R) * coeff (j + 1) (S k) := by
          rw [Nat.factorial_succ]; push_cast; ring
        congr 1; rw [rowPartialSumH_rBinomialArray_apply, map_sub, coeff_derivative, mul_sub,
          hS_coeff k j, hsucc, hS_coeff k (j + 1), rBinomialArray_entry, rBinomialArray_entry]
    have hmk : mk (fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        ((j.factorial : R) * coeff j (S k - d⁄dX (S k)))) = S k - d⁄dX (S k) := by
      ext m; rw [coeff_mk, ← mul_assoc, mul_comm (algebraMap ℚ R _), inv_factorial_mul_factorial,
        one_mul]
    rw [hc, E.ltMulVec_toMatrix_apply (fun j ↦ (j.factorial : R) * coeff j (S k - d⁄dX (S k))) n,
      hmk]
  change ∑ j ∈ Finset.range (n + 1), E.entry n j * rowPartialSumH (rBinomialArray r) j k =
    E.entry (n + 1) k
  rw [hrow, ExpRiordanArray.entry_def]; cases k with
  | zero =>
    have hsub0 : (S 0 - d⁄dX (S 0)).subst E.f = (r + 1) • Q := by
      rw [hS_deriv_zero, show S 0 - (-r) • S 0 = (r + 1) • S 0 by
          simp only [smul_eq_C_mul, map_neg, map_add, map_one]; ring,
        subst_smul E.hasSubst_f, hS_subst 0, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
        div_one, map_one, one_smul]
    rw [hsub0, mul_smul_comm, ← hdEg, coeff_derivative, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, map_one, mul_one, Nat.factorial_succ]; push_cast; ring
  | succ k =>
    have hsubk : E.g * (S (k + 1) - d⁄dX (S (k + 1))).subst E.f =
        algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) • d⁄dX (E.g * E.f ^ (k + 1)) := by
      rw [hS_deriv_succ k, show S (k + 1) - (S k + (-r) • S (k + 1)) =
          (r + 1) • S (k + 1) - S k by
          simp only [smul_eq_C_mul, map_neg, map_add, map_one]; ring,
        subst_sub E.hasSubst_f, subst_smul E.hasSubst_f, hS_subst (k + 1), hS_subst k,
        Derivation.leibniz, hdEg, derivative_pow, hdEf, smul_eq_mul, smul_eq_mul,
        Nat.add_sub_cancel]; simp only [smul_eq_C_mul, map_add, map_one]
      push_cast; linear_combination (E.g * E.f ^ k * Q) * hfac_succ k
    rw [hsubk, coeff_smul, smul_eq_mul, coeff_derivative, Nat.factorial_succ n]; push_cast; ring

/-- Left-inverted production identity for `genStirlingFirstArray r`. -/
theorem inv_genStirlingFirstArray_ltMul_shiftRow (r : R) :
    ((genStirlingFirstArray r)⁻¹).toMatrix.ltMul
        (Combinatorics.shiftRowMatrix (genStirlingFirstArray r).toMatrix) =
      rowPartialSumH (rBinomialArray r) := by
  rw [← genStirlingFirstArray_ltMul_rowPartialSumH r,
    ← ((genStirlingFirstArray r).isLowerTriangular_toMatrix).ltMul_assoc,
    ExpRiordanArray.toMatrix_inv_mul, Matrix.IsLowerTriangular.one_ltMul]

/-- Finite `(n + 1) × (n + 1)` truncation of the production relation for
`genStirlingFirstArray r`. -/
theorem leadPrincipal_genStirlingFirstArray_mul_rowPartialSumH (r : R) (n : ℕ) :
    (genStirlingFirstArray r).leadPrincipal n *
        (rowPartialSumH (rBinomialArray r)).leadPrincipal n =
      (Combinatorics.shiftRowMatrix (genStirlingFirstArray r).toMatrix).leadPrincipal n := by
  rw [ExpRiordanArray.leadPrincipal_def,
    ← (genStirlingFirstArray r).isLowerTriangular_toMatrix.leadPrincipal_ltMul n,
    genStirlingFirstArray_ltMul_rowPartialSumH]

end GenStirlingGeneral

section GenStirlingOne

/-- Specialization `r = 1`: `genStirlingLogSeries 1 = ln(1 - X)`. -/
theorem genStirlingLogSeries_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    genStirlingLogSeries (1 : R) = (PowerSeries.log R).subst (-PowerSeries.X) := by
  simpa using C_mul_genStirlingLogSeries (1 : R)

/-- Specialization `r = 1`: `(genStirlingFirstArray (1 : R)).g = (1 - X)⁻²`. -/
theorem genStirlingFirstArray_one_g (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingFirstArray (1 : R)).g = invOneSubX R ^ 2 := by
  have : HasUniqueDiv R := .of_module_rat R; let G := (genStirlingFirstArray (1 : R)).g
  have hdG : d⁄dX G = C (2 : R) * (G * invOneSubX R) := by
    dsimp [G]; rw [genStirlingFirstArray_g, exp_subst_smul_logSeries_deriv, rescale_one,
      RingHom.id_apply, neg_smul, neg_neg, smul_eq_C_mul, one_add_one_eq_two]
  have hd : d⁄dX (G * (1 - X : R⟦X⟧) ^ 2) = 0 := by
    have hsq : d⁄dX ((1 - X : R⟦X⟧) ^ 2) = -(C (2 : R) * (1 - X)) := by
      rw [derivative_pow, map_sub, derivative_one, derivative_X, zero_sub, pow_one,
        show (↑(2 : ℕ) : R⟦X⟧) = C 2 by rw [Nat.cast_ofNat, map_ofNat]]; ring
    rw [Derivation.leibniz, hdG, hsq, smul_eq_mul, smul_eq_mul,
      show G * -(C (2 : R) * (1 - X)) + (1 - X) ^ 2 * (C (2 : R) * (G * invOneSubX R)) =
        C (2 : R) * G * (1 - X) * ((1 - X) * invOneSubX R - 1) by ring,
      one_sub_X_mul_invOneSubX, sub_self, mul_zero]
  have hc0 : constantCoeff (G * (1 - X : R⟦X⟧) ^ 2) = 1 := by
    have h0 : MvPowerSeries.constantCoeff (-((1 : R) + 1) • genStirlingLogSeries (1 : R)) = 0 := by
      rw [← constantCoeff_eq, constantCoeff_smul, constantCoeff_genStirlingLogSeries, smul_zero]
    rw [map_mul]; dsimp [G]; rw [genStirlingFirstArray_g, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp, map_one, one_mul]; simp
  have hmul : G * (1 - X : R⟦X⟧) ^ 2 = 1 :=
    PowerSeries.derivative.ext (by rw [hd, derivative_one]) (by simpa using hc0)
  rw [← one_mul (invOneSubX R ^ 2), ← hmul, mul_assoc, ← mul_pow, one_sub_X_mul_invOneSubX,
    one_pow, mul_one]

/-- The exponential Riordan array `[e^{2x}, 1 - e^x]` of signed `2`-Stirling numbers of the second
kind (`A143494`). -/
noncomputable def genStirlingSecondOne (R : Type*) [CommRing R] [Algebra ℚ R] :
    ExpRiordanArray R where
  g := (PowerSeries.exp R).rescale 2
  f := 1 - PowerSeries.exp R
  isUnit_constantCoeff_g := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]; exact isUnit_one
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp

/-- Unfolding formula for `genStirlingSecondOne`. -/
theorem genStirlingSecondOne_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingSecondOne R).g = (PowerSeries.exp R).rescale 2 ∧
      (genStirlingSecondOne R).f = 1 - PowerSeries.exp R := by exact ⟨rfl, rfl⟩

/-- First generating series of `genStirlingSecondOne R`. -/
@[simp] theorem genStirlingSecondOne_g (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingSecondOne R).g = (PowerSeries.exp R).rescale 2 := by rfl

/-- Second generating series of `genStirlingSecondOne R`. -/
@[simp] theorem genStirlingSecondOne_f (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingSecondOne R).f = 1 - PowerSeries.exp R := by rfl

/-- Product identity `genStirlingFirstArray (1 : R) * genStirlingSecondOne R = 1`. -/
theorem genStirlingFirstArray_one_mul_genStirlingSecondOne
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    genStirlingFirstArray (1 : R) * genStirlingSecondOne R = 1 := by
  have : HasUniqueDiv R := .of_module_rat R; let E := genStirlingFirstArray (1 : R)
  have hdExp : d⁄dX ((exp R).subst E.f) = -((exp R).subst E.f * invOneSubX R) := by
    rw [derivative_subst E.hasSubst_f, derivative_exp, show d⁄dX E.f = -invOneSubX R by
      dsimp [E]; rw [genStirlingFirstArray_f, derivative_genStirlingLogSeries, rescale_one,
        RingHom.id_apply], mul_neg]
  have hExp : (exp R).subst E.f = 1 - X := by
    have hd : d⁄dX ((exp R).subst E.f * invOneSubX R) = 0 := by
      rw [Derivation.leibniz, hdExp, derivative_invOneSubX, smul_eq_mul, smul_eq_mul, sq]; ring
    have hc0 : constantCoeff ((exp R).subst E.f * invOneSubX R) = 1 := by
      have h0 : MvPowerSeries.constantCoeff E.f = 0 := by
        rw [← constantCoeff_eq]; exact E.constantCoeff_f
      rw [map_mul, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0,
        constantCoeff_exp, map_one, constantCoeff_invOneSubX, mul_one]
    have hmul : (exp R).subst E.f * invOneSubX R = 1 :=
      PowerSeries.derivative.ext (by rw [hd, derivative_one]) (by simpa using hc0)
    rw [← one_mul (1 - X : R⟦X⟧)]; conv_rhs => lhs; rw [← hmul]
    rw [mul_assoc, invOneSubX_mul_one_sub_X, mul_one]
  have hExp2 : ((exp R).rescale 2).subst E.f = (1 - X) ^ 2 := by
    have hres : (exp R).rescale 2 = exp R ^ 2 := by
      rw [← one_add_one_eq_two (R := R), ← exp_mul_exp_eq_exp_add (1 : R) 1, rescale_one,
        RingHom.id_apply, sq]
    rw [hres, ← coe_substAlgHom E.hasSubst_f, map_pow, coe_substAlgHom, hExp]
  ext : 1
  · rw [ExpRiordanArray.mul_g, genStirlingSecondOne_g, hExp2, genStirlingFirstArray_one_g,
      ← mul_pow, invOneSubX_mul_one_sub_X, one_pow, ExpRiordanArray.one_g]
  · rw [ExpRiordanArray.mul_f, genStirlingSecondOne_f, subst_sub E.hasSubst_f, subst_one, hExp,
      ExpRiordanArray.one_f]; ring

/-- Group inverse of `genStirlingFirstArray (1 : R)` is `genStirlingSecondOne R`. -/
@[simp] theorem inv_genStirlingFirstArray_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingFirstArray (1 : R))⁻¹ = genStirlingSecondOne R :=
  (eq_inv_of_mul_eq_one_right (genStirlingFirstArray_one_mul_genStirlingSecondOne R)).symm

/-- Group inverse of `genStirlingSecondOne R` is `genStirlingFirstArray (1 : R)`. -/
@[simp] theorem inv_genStirlingSecondOne (R : Type*) [CommRing R] [Algebra ℚ R] :
    (genStirlingSecondOne R)⁻¹ = genStirlingFirstArray (1 : R) := by
  rw [← inv_genStirlingFirstArray_one, inv_inv]

private lemma genStirlingSecondOne_entry_zero (n : ℕ) :
    (genStirlingSecondOne ℚ).entry n 0 = (2 : ℚ) ^ n := by
  rw [ExpRiordanArray.entry_zero_col, genStirlingSecondOne_g, coeff_rescale, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm, mul_one_div,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma genStirlingSecondOne_entry_succ (n k : ℕ) :
    (genStirlingSecondOne ℚ).entry (n + 1) (k + 1) =
      ((k : ℚ) + 3) * (genStirlingSecondOne ℚ).entry n (k + 1) -
        (genStirlingSecondOne ℚ).entry n k := by
  let g := (genStirlingSecondOne ℚ).g; let f := (genStirlingSecondOne ℚ).f
  have hg' : d⁄dX g = (2 : ℚ) • g := by
    dsimp [g]; rw [genStirlingSecondOne_g, derivative_rescale, derivative_exp]
  have hf' : d⁄dX f = f - 1 := by
    dsimp [f]; rw [genStirlingSecondOne_f, map_sub, derivative_one, derivative_exp, zero_sub]; ring
  have hd : d⁄dX (g * f ^ (k + 1)) =
      ((k : ℚ) + 3) • (g * f ^ (k + 1)) - ((k : ℚ) + 1) • (g * f ^ k) := by
    rw [Derivation.leibniz, hg', derivative_pow, hf', Nat.add_sub_cancel, smul_eq_mul,
      smul_eq_mul]; simp only [smul_eq_C_mul, map_add, map_natCast, map_one, map_ofNat]
    push_cast; ring
  have hcd := congrArg (coeff n) hd
  rw [coeff_derivative, map_sub, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul] at hcd
  dsimp only [g, f] at hcd
  rw [ExpRiordanArray.entry_def, ExpRiordanArray.entry_def, ExpRiordanArray.entry_def]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ]; push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  trans ((n.factorial : ℚ) * (1 / (((k : ℚ) + 1) * (k.factorial : ℚ)))) *
      (coeff (n + 1) ((genStirlingSecondOne ℚ).g * (genStirlingSecondOne ℚ).f ^ (k + 1)) *
        ((n : ℚ) + 1))
  · ring
  · rw [hcd]; field_simp [hn, hk, hk1]

private def stirl2RecInt : ℕ → ℕ → ℤ
  | n, 0 => (2 : ℤ) ^ n
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ((k : ℤ) + 3) * stirl2RecInt n (k + 1) - stirl2RecInt n k

private lemma genStirlingSecondOne_entry_eq_stirl2RecInt (n k : ℕ) :
    (genStirlingSecondOne ℚ).entry n k = (stirl2RecInt n k : ℚ) := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [genStirlingSecondOne_entry_zero]; norm_num [stirl2RecInt]
    | succ k => rw [ExpRiordanArray.entry_eq_zero_of_lt _ (Nat.succ_pos k)]; rfl
  | succ n ih => cases k with
    | zero => rw [genStirlingSecondOne_entry_zero]; push_cast [stirl2RecInt]; rfl
    | succ k =>
      rw [genStirlingSecondOne_entry_succ, ih (k + 1), ih k]; push_cast [stirl2RecInt]; rfl

/-- Concrete `6 × 6` witness for `genStirlingSecondOne ℚ` (`A143494` signed). -/
theorem genStirlingSecondOne_six_by_six_witness : (genStirlingSecondOne ℚ).leadPrincipal 5 =
    !![1, 0, 0, 0, 0, 0; 2, -1, 0, 0, 0, 0; 4, -5, 1, 0, 0, 0; 8, -19, 9, -1, 0, 0;
       16, -65, 55, -14, 1, 0; 32, -211, 285, -125, 20, -1] := by
  let B : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 2, -1, 0, 0, 0, 0; 4, -5, 1, 0, 0, 0;
    8, -19, 9, -1, 0, 0; 16, -65, 55, -14, 1, 0; 32, -211, 285, -125, 20, -1]
  have hB : Matrix.of (fun i j : Fin 6 ↦ stirl2RecInt i.1 j.1) = B := by decide
  ext i j; rw [ExpRiordanArray.leadPrincipal_apply, genStirlingSecondOne_entry_eq_stirl2RecInt,
    show stirl2RecInt i.1 j.1 = B i j from congr_fun (congr_fun hB i) j]
  fin_cases i <;> fin_cases j <;> simp [B]

/-- Concrete `6 × 6` witness for `genStirlingFirstArray (1 : ℚ)` (`A049444` signed). -/
theorem genStirlingFirstArray_one_six_by_six_witness :
    (genStirlingFirstArray (1 : ℚ)).leadPrincipal 5 = !![1, 0, 0, 0, 0, 0; 2, -1, 0, 0, 0, 0;
      6, -5, 1, 0, 0, 0; 24, -26, 9, -1, 0, 0; 120, -154, 71, -14, 1, 0;
      720, -1044, 580, -155, 20, -1] := by
  let A : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 2, -1, 0, 0, 0, 0; 6, -5, 1, 0, 0, 0;
    24, -26, 9, -1, 0, 0; 120, -154, 71, -14, 1, 0; 720, -1044, 580, -155, 20, -1]
  let B : Matrix (Fin 6) (Fin 6) ℤ := !![1, 0, 0, 0, 0, 0; 2, -1, 0, 0, 0, 0; 4, -5, 1, 0, 0, 0;
    8, -19, 9, -1, 0, 0; 16, -65, 55, -14, 1, 0; 32, -211, 285, -125, 20, -1]
  have hAB : A.map (Int.castRingHom ℚ) * (genStirlingSecondOne ℚ).leadPrincipal 5 = 1 := by
    have hB : (genStirlingSecondOne ℚ).leadPrincipal 5 = B.map (Int.castRingHom ℚ) := by
      rw [genStirlingSecondOne_six_by_six_witness]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hB, ← Matrix.map_mul, show A * B = 1 by decide, Matrix.map_one (Int.castRingHom ℚ) rfl rfl]
  have hres : (genStirlingFirstArray (1 : ℚ)).leadPrincipal 5 = A.map (Int.castRingHom ℚ) := by
    rw [← mul_one ((genStirlingFirstArray (1 : ℚ)).leadPrincipal 5), ← mul_eq_one_comm.mp hAB,
      ← mul_assoc, ← ExpRiordanArray.leadPrincipal_mul,
      genStirlingFirstArray_one_mul_genStirlingSecondOne,
      ExpRiordanArray.leadPrincipal_one, one_mul]
  rw [hres]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]

/-- Characteristic-polynomial determinant formula for the `n × n` leading principal submatrix of
`rowPartialSumH (RiordanArray.pascal R)`. -/
theorem det_rowPartialSumH_pascal_sub_X_smul_one (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    let H₁ : Matrix (Fin n) (Fin n) R :=
      (rowPartialSumH (RiordanArray.pascal R)).submatrix Fin.val Fin.val
    Matrix.det (H₁.map Polynomial.C -
        (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((genStirlingSecondOne R).entry n k) * Polynomial.X ^ k := by
  intro H₁
  let G₁ := (genStirlingFirstArray (1 : R)).toMatrix; let G₂ := (genStirlingSecondOne R).toMatrix
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
    Matrix.of fun i j ↦ if j.1 < n then Polynomial.C (G₁ i.1 j.1) else Polynomial.X ^ i.1
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial R) :=
    Matrix.of fun i j ↦ if i = j then 1 else if i.1 = j.1 + 1 then -Polynomial.X else 0
  have hdiag₁ (m : ℕ) : G₁ m m = (-1 : R) ^ m := by
    dsimp [G₁]; rw [ExpRiordanArray.toMatrix_apply, ExpRiordanArray.entry_diag,
      genStirlingFirstArray_one_g, map_pow, constantCoeff_invOneSubX, one_pow, one_mul,
      genStirlingFirstArray_f, coeff_one_genStirlingLogSeries]
  have hdiag₂ (m : ℕ) : G₂ m m = (-1 : R) ^ m := by
    dsimp [G₂]; rw [ExpRiordanArray.toMatrix_apply, ExpRiordanArray.entry_diag,
      genStirlingSecondOne_g, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, one_mul,
      genStirlingSecondOne_f, map_sub, coeff_one, coeff_exp]; simp
  let u : Polynomial R := (-1 : Polynomial R) ^ n * ∏ m : Fin n, Polynomial.C ((-1 : R) ^ m.1)
  have hu_sq : u * u = 1 := by
    dsimp [u]; rw [← sq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Finset.prod_pow]
    exact Finset.prod_eq_one fun m _ ↦ by
      rw [← map_pow, ← pow_mul, mul_comm m.1 2, pow_mul, neg_one_sq, one_pow, map_one]
  have hG₂_det : (((genStirlingSecondOne R).leadPrincipal n).map Polynomial.C).det = u := by
    have hlt : (((genStirlingSecondOne R).leadPrincipal n).map Polynomial.C).IsLowerTriangular :=
      fun i j hij ↦ by
        have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
        rw [Matrix.map_apply, ExpRiordanArray.leadPrincipal_apply, ← ExpRiordanArray.toMatrix_apply,
          (genStirlingSecondOne R).isLowerTriangular_toMatrix (OrderDual.toDual_lt_toDual.mpr hij'),
          map_zero]
    rw [Matrix.det_of_isLowerTriangular _ hlt, Fin.prod_univ_castSucc]
    simp only [Matrix.map_apply, ExpRiordanArray.leadPrincipal_apply, Fin.val_last,
      Fin.val_castSucc, ← ExpRiordanArray.toMatrix_apply]
    change (∏ i : Fin n, Polynomial.C (G₂ i.1 i.1)) * Polynomial.C (G₂ n n) = u
    simp_rw [hdiag₂]; rw [map_pow, map_neg, map_one, mul_comm]
  have hG₁_det : ((G₁.submatrix (Fin.val : Fin n → ℕ) Fin.val).map Polynomial.C).det =
      ∏ m : Fin n, Polynomial.C ((-1 : R) ^ m.1) := by
    have hlt : ((G₁.submatrix (Fin.val : Fin n → ℕ) Fin.val).map
        Polynomial.C).IsLowerTriangular := fun i j hij ↦ by
      have hij' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
      rw [Matrix.map_apply, Matrix.submatrix_apply]; dsimp [G₁]
      rw [(genStirlingFirstArray (1 : R)).isLowerTriangular_toMatrix
        (OrderDual.toDual_lt_toDual.mpr hij'), map_zero]
    rw [Matrix.det_of_isLowerTriangular _ hlt]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [Matrix.map_apply, Matrix.submatrix_apply, hdiag₁]
  have hprod_lt : ((genStirlingSecondOne R).leadPrincipal n *
      (genStirlingFirstArray (1 : R)).leadPrincipal n) = 1 := by
    rw [← ExpRiordanArray.leadPrincipal_mul, ← inv_genStirlingFirstArray_one, inv_mul_cancel,
      ExpRiordanArray.leadPrincipal_one]
  have hG₂M : (((genStirlingSecondOne R).leadPrincipal n).map Polynomial.C * M).det =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((genStirlingSecondOne R).entry n k) * Polynomial.X ^ k := by
    let Q := ((genStirlingSecondOne R).leadPrincipal n).map Polynomial.C * M
    have hQ_col (i : Fin (n + 1)) (j : Fin n) : Q i j.castSucc = if i = j.castSucc then 1 else 0 :=
      by
      have hcongr : Q i j.castSucc = Polynomial.C (((genStirlingSecondOne R).leadPrincipal n *
          (genStirlingFirstArray (1 : R)).leadPrincipal n) i j.castSucc) := by
        dsimp [Q, M]; rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.map_apply, Matrix.of_apply, Fin.val_castSucc,
          ite_eq_left_iff.mpr (fun h ↦ absurd j.isLt h), ExpRiordanArray.leadPrincipal_apply,
          ExpRiordanArray.leadPrincipal_apply]; dsimp [G₁]; rw [ExpRiordanArray.toMatrix_apply,
          map_mul]
      rw [hcongr, hprod_lt]; by_cases hij : i = j.castSucc <;> simp [hij, Matrix.one_apply]
    rw [Matrix.det_succ_row Q (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsub1 : Q.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = 1 := by
        ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, hQ_col, Matrix.one_apply,
          Fin.castSucc_inj]
      rw [hsub1, Matrix.det_one, mul_one, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_mul]; dsimp [Q]; rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [M, Finset.mem_range.mp hk, ExpRiordanArray.leadPrincipal_apply]
    · intro j _ hj; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      rw [hQ_col (Fin.last n) j', ite_eq_right_iff.mpr
        (fun h ↦ absurd h (Fin.castSucc_ne_last j').symm), mul_zero, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hL_det : L.det = 1 := by
    have hlt : L.IsLowerTriangular := fun i j hij ↦ by
      have hlt' : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
      dsimp [L]; simp [Fin.ne_of_lt hlt', show i.1 ≠ j.1 + 1 by omega]
    rw [Matrix.det_of_isLowerTriangular L hlt]
    exact Finset.prod_eq_one fun i _ ↦ by dsimp [L]; simp
  have hLM : (L * M).det = u * (H₁.map Polynomial.C -
      (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))).det := by
    have hLM_succ (r : Fin n) (j : Fin (n + 1)) :
        (L * M) r.succ j = M r.succ j - Polynomial.X * M r.castSucc j := by
      have hne : r.succ ≠ r.castSucc := by simp [Fin.ext_iff]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.sum_eq_zero (fun k hk ↦ by
          have hk1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hk3 : r.1 ≠ k.1 := fun h ↦
            (Finset.mem_erase.mp hk).1 (Fin.ext (by simp [Fin.val_castSucc, h]))
          dsimp [L]; simp [hk1.symm, hk3]), add_zero]; dsimp [L]; simp [hne]; ring
    have hcol_last (i : Fin (n + 1)) : (L * M) i (Fin.last n) = if i = 0 then 1 else 0 := by
      cases i using Fin.cases with
      | zero =>
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · dsimp [L, M]; simp
        · intro k _ hk0; dsimp [L]; simp [hk0.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      | succ r => rw [hLM_succ]; dsimp [M]; simp [pow_succ']
    have hsub_mat : (L * M).submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove =
        ((G₁.submatrix (Fin.val : Fin n → ℕ) Fin.val).map Polynomial.C) * (H₁.map Polynomial.C -
          (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))) := by
      apply Matrix.ext; intro r c
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, hLM_succ]
      have hsum1 : ∑ m : Fin n, Polynomial.C (G₁ r.1 m.1) *
          Polynomial.C (rowPartialSumH (RiordanArray.pascal R) m.1 c.1) =
          Polynomial.C (Combinatorics.shiftRowMatrix G₁ r.1 c.1) := by
        have hprod_eq := congrArg (fun A : Matrix ℕ ℕ R ↦ A r.1 c.1)
          (genStirlingFirstArray_ltMul_rowPartialSumH (1 : R))
        rw [rBinomialArray_one, Matrix.ltMul_apply] at hprod_eq
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ Polynomial.C (G₁ r.1 m) *
            Polynomial.C (rowPartialSumH (RiordanArray.pascal R) m c.1)), ← hprod_eq, map_sum]
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt r.isLt)) ?_).symm.trans
          (Finset.sum_congr rfl fun m _ ↦ (map_mul _ _ _).symm)
        intro m _ hm2; simp only [Finset.mem_range, not_lt] at hm2; dsimp [G₁]
        rw [(genStirlingFirstArray (1 : R)).isLowerTriangular_toMatrix
          (OrderDual.toDual_lt_toDual.mpr hm2), map_zero, zero_mul]
      have hsum2 : ∑ m : Fin n, Polynomial.C (G₁ r.1 m.1) *
          (if m = c then Polynomial.X else 0) = Polynomial.X * Polynomial.C (G₁ r.1 c.1) := by
        rw [Finset.sum_eq_single c (fun m _ hm ↦ by simp [hm])
          (fun hc ↦ absurd (Finset.mem_univ c) hc), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          mul_comm]
      rw [show M r.succ c.castSucc - Polynomial.X * M r.castSucc c.castSucc =
          Polynomial.C (Combinatorics.shiftRowMatrix G₁ r.1 c.1) -
            Polynomial.X * Polynomial.C (G₁ r.1 c.1) by
          dsimp [M]; simp [c.isLt, Combinatorics.shiftRowMatrix_apply],
        Matrix.mul_apply, ← hsum1, ← hsum2, ← Finset.sum_sub_distrib]
      symm; exact Finset.sum_congr rfl fun m _ ↦ by
        simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, H₁, mul_sub]
    rw [Matrix.det_succ_column (L * M) (Fin.last n), Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [hcol_last 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, hsub_mat,
        Matrix.det_mul, hG₁_det, Fin.val_zero, zero_add, Fin.val_last]; dsimp [u]; ring
    · intro i _ hi0; simp [hcol_last i, hi0]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [← one_mul (H₁.map Polynomial.C -
      (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))).det,
    ← hu_sq, mul_assoc, ← hLM, Matrix.det_mul, hL_det, one_mul, ← hG₂_det, ← Matrix.det_mul,
    hG₂M]

/-- Mathlib `Matrix.charpoly` form of the characteristic polynomial of the `n × n` leading
principal submatrix of `rowPartialSumH (RiordanArray.pascal R)`. -/
theorem charpoly_rowPartialSumH_pascal (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    let H₁ : Matrix (Fin n) (Fin n) R :=
      (rowPartialSumH (RiordanArray.pascal R)).submatrix Fin.val Fin.val
    H₁.charpoly = (-1 : Polynomial R) ^ n * ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((genStirlingSecondOne R).entry n k) * Polynomial.X ^ k := by
  intro H₁
  have hchar : H₁.charmatrix = -(H₁.map Polynomial.C -
      (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))) := by
    ext i j; rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.charpoly, hchar, Matrix.det_neg, Fintype.card_fin,
    det_rowPartialSumH_pascal_sub_X_smul_one]

end GenStirlingOne

end GeneralizedStirling

end Papers.arxiv_2108_13537
