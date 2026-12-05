module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.HypergeometricBernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Tactic.Ring

/-!
# Generating Series and Prerequisite Polynomial Families

Formal exponential generating convolution, divided polylogarithm kernels using
`PowerSeries.hypergeomExpTail` and `PowerSeries.invOfUnit`, and Section 1 prerequisite polynomial
and number families (`\eqref{e1.2}`–`\eqref{e1.11}`) from `arXiv:2104.02812v1`, with genuine
`Polynomial ℚ` carriers and canonical bridges to `daeheeNumber`, `Polynomial.bernoulli`, and
`Polynomial.polyBernoulliC`.
-/

public section

namespace Papers.arxiv_2104_02812

open Finset PowerSeries

/-! ### Exponential generating convolution and formal unit powers -/

section EGFConvolution

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Exponential generating function product rule for `PowerSeries R`. -/
theorem factorial_mul_coeff_mul (F G : PowerSeries R) (n : ℕ) :
    (n.factorial : R) * coeff n (F * G) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (((n - j).factorial : R) * coeff (n - j) F) *
          ((j.factorial : R) * coeff j G) := by
  rw [mul_comm F G, coeff_mul, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose :
      (n.factorial : R) = (n.choose j : R) * (j.factorial : R) * ((n - j).factorial : R) := by
    simpa using congrArg (algebraMap ℚ R)
      (mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm :
        (n.factorial : ℚ) = (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ))
  dsimp only; rw [hchoose]; ring

/-- Scaled exponential coefficient identity $j! [X^j] \exp(\eta X) = \eta^j$. -/
theorem factorial_mul_coeff_rescale_exp (η : R) (j : ℕ) :
    (j.factorial : R) * coeff j (PowerSeries.rescale η (PowerSeries.exp R)) = η ^ j := by
  rw [coeff_rescale, coeff_exp, one_div]
  have hfac : (j.factorial : ℚ) * (j.factorial : ℚ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  calc
    (j.factorial : R) * (η ^ j * (algebraMap ℚ R) (j.factorial : ℚ)⁻¹)
        = (algebraMap ℚ R) ((j.factorial : ℚ) * (j.factorial : ℚ)⁻¹) * η ^ j := by
          rw [map_mul, map_natCast]; ring
    _ = η ^ j := by rw [hfac, map_one, one_mul]

end EGFConvolution

/-! ### Polylogarithm quotient, poly-Daehee kernel, and Section 1 families -/

section PrerequisiteFamilies

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U : PowerSeries R) (hU : constantCoeff U = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit U 1) =
      PowerSeries.invOfUnit (PowerSeries.map f U) 1 := by
  have hUf : constantCoeff (PowerSeries.map f U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hU, map_one]
  calc
    PowerSeries.map f (PowerSeries.invOfUnit U 1)
        = (PowerSeries.invOfUnit (PowerSeries.map f U) 1 * PowerSeries.map f U) *
            PowerSeries.map f (PowerSeries.invOfUnit U 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 hUf, one_mul]
    _ = PowerSeries.invOfUnit (PowerSeries.map f U) 1 *
          PowerSeries.map f (U * PowerSeries.invOfUnit U 1) := by rw [map_mul, mul_assoc]
    _ = PowerSeries.invOfUnit (PowerSeries.map f U) 1 := by
          rw [PowerSeries.mul_invOfUnit _ 1 hU, map_one, mul_one]

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Product identity `PowerSeries.hypergeomExpTail R 1 * bernoulliPowerSeries R = 1`. -/
theorem hypergeomExpTail_one_mul_bernoulliPowerSeries :
    PowerSeries.hypergeomExpTail R 1 * bernoulliPowerSeries R = 1 := by
  have hb : bernoulliPowerSeries R = PowerSeries.hypergeomBernoulli R 1 := by
    ext n
    rw [PowerSeries.coeff_hypergeomBernoulli, Bernoulli.bernoulliHypergeom_one]
    simp [bernoulliPowerSeries, div_eq_mul_inv]
  rw [hb, PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli]

/-- Divided polylogarithm generating series $\mathrm{Li}_k(1 - e^{-X}) / X$. -/
noncomputable def polylogOneSubExpNegOverX (k : ℤ) : PowerSeries R :=
  PowerSeries.hypergeomExpTail R 1 *
    PowerSeries.map (algebraMap ℚ R) (PowerSeries.intPolyBernoulliCSeries k)

/-- Definitional unfolding of `polylogOneSubExpNegOverX`. -/
theorem polylogOneSubExpNegOverX_def (k : ℤ) :
    polylogOneSubExpNegOverX R k =
      PowerSeries.hypergeomExpTail R 1 *
        PowerSeries.map (algebraMap ℚ R) (PowerSeries.intPolyBernoulliCSeries k) := by rfl

@[simp]
theorem constantCoeff_polylogOneSubExpNegOverX (k : ℤ) :
    constantCoeff (polylogOneSubExpNegOverX R k) = 1 := by
  rw [polylogOneSubExpNegOverX_def, map_mul, PowerSeries.constantCoeff_hypergeomExpTail,
    one_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_intPolyBernoulliCSeries]
  simp

/-- Multiplication identity for `polylogOneSubExpNegOverX`. -/
theorem X_mul_polylogOneSubExpNegOverX (k : ℤ) :
    PowerSeries.X * polylogOneSubExpNegOverX R k =
      PowerSeries.map (algebraMap ℚ R)
        (PowerSeries.subst (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ))
          (PowerSeries.polylogSeries k)) := by
  have htail : PowerSeries.X * PowerSeries.hypergeomExpTail R 1 = PowerSeries.exp R - 1 := by
    simpa [Nat.factorial_one, one_smul, pow_one, map_one] using
      PowerSeries.X_pow_mul_hypergeomExpTail R 1
  rw [polylogOneSubExpNegOverX_def, ← mul_assoc, htail,
    subst_one_sub_exp_neg_polylogSeries_eq_exp_sub_one_mul, map_mul, map_sub, map_exp, map_one]

/-- At order $k = 1$, $\frac{\mathrm{Li}_1(1 - e^{-X})}{X} = 1$. -/
@[simp]
theorem polylogOneSubExpNegOverX_one : polylogOneSubExpNegOverX R 1 = 1 := by
  have hc1 :
      PowerSeries.map (algebraMap ℚ R) (PowerSeries.intPolyBernoulliCSeries 1) =
        bernoulliPowerSeries R := by
    ext n
    rw [coeff_map, coeff_intPolyBernoulliCSeries, Bernoulli.intPolyBernoulliC_one_left]
    simp [bernoulliPowerSeries, div_eq_mul_inv]
  rw [polylogOneSubExpNegOverX_def, hc1, hypergeomExpTail_one_mul_bernoulliPowerSeries]

/-- Formal poly-Daehee kernel $\log(1 + X) / \mathrm{Li}_k(1 - e^{-X})$. -/
noncomputable def polyDaeheeKernel (k : ℤ) : PowerSeries R :=
  PowerSeries.daehee R * PowerSeries.invOfUnit (polylogOneSubExpNegOverX R k) 1

/-- Definitional unfolding of `polyDaeheeKernel`. -/
theorem polyDaeheeKernel_def (k : ℤ) :
    polyDaeheeKernel R k =
      PowerSeries.daehee R * PowerSeries.invOfUnit (polylogOneSubExpNegOverX R k) 1 := by rfl

@[simp]
theorem constantCoeff_polyDaeheeKernel (k : ℤ) : constantCoeff (polyDaeheeKernel R k) = 1 := by
  rw [polyDaeheeKernel_def, map_mul, constantCoeff_daehee,
    PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, mul_one]

/-- Product identity $\frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})} \cdot
\frac{\mathrm{Li}_k(1 - e^{-X})}{X} = \frac{\log(1 + X)}{X}$. -/
theorem polyDaeheeKernel_mul_polylogOneSubExpNegOverX (k : ℤ) :
    polyDaeheeKernel R k * polylogOneSubExpNegOverX R k = PowerSeries.daehee R := by
  rw [polyDaeheeKernel_def, mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp [constantCoeff_polylogOneSubExpNegOverX]), mul_one]

/-- At $k = 1$, the poly-Daehee kernel specializes to the Daehee series $\frac{\log(1 + X)}{X}$. -/
@[simp]
theorem polyDaeheeKernel_one : polyDaeheeKernel R 1 = PowerSeries.daehee R := by
  have h1 := polyDaeheeKernel_mul_polylogOneSubExpNegOverX R 1
  rwa [polylogOneSubExpNegOverX_one, mul_one] at h1

variable {R}

@[simp]
theorem map_polylogOneSubExpNegOverX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (k : ℤ) :
    PowerSeries.map f (polylogOneSubExpNegOverX R k) = polylogOneSubExpNegOverX S k := by
  rw [polylogOneSubExpNegOverX_def, polylogOneSubExpNegOverX_def, map_mul,
    PowerSeries.map_hypergeomExpTail]
  congr 1; ext m; simp [RingHom.map_rat_algebraMap]

@[simp]
theorem map_polyDaeheeKernel {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℤ) :
    PowerSeries.map f (polyDaeheeKernel R k) = polyDaeheeKernel S k := by
  rw [polyDaeheeKernel_def, polyDaeheeKernel_def, map_mul, map_daehee,
    map_invOfUnit_one f (polylogOneSubExpNegOverX R k)
      (constantCoeff_polylogOneSubExpNegOverX R k),
    map_polylogOneSubExpNegOverX]

end PrerequisiteFamilies

private lemma aeval_descPochhammer_sum (F : PowerSeries ℚ) (G : PowerSeries ℂ)
    (hFG : PowerSeries.map (algebraMap ℚ ℂ) F = G) (γ : ℂ) (n : ℕ) :
    Polynomial.aeval γ
        (∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose j : ℚ) * ((n - j).factorial : ℚ) *
            PowerSeries.coeff (n - j) F) * descPochhammer ℚ j) =
      (n.factorial : ℂ) * coeff n (PowerSeries.binomialSeries ℂ γ * G) := by
  rw [mul_comm (PowerSeries.binomialSeries ℂ γ), factorial_mul_coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : Polynomial.aeval γ (descPochhammer ℚ j) = (descPochhammer ℂ j).eval γ := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, descPochhammer_map]
  rw [map_mul, Polynomial.aeval_C, hp, PowerSeries.factorial_mul_coeff_binomialSeries,
    ← hFG, coeff_map]
  simp only [map_mul, map_natCast]; ring

/-- The $n$-th Daehee polynomial in $\mathbb{Q}[X]$. -/
noncomputable def daeheePolynomial (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℚ) * _root_.daeheeNumber (n - j)) * descPochhammer ℚ j

/-- The $n$-th Daehee polynomial $\mathfrak{D}_n(\gamma)$ evaluated at $\gamma \in \mathbb{C}$. -/
noncomputable def daeheePoly (γ : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ)

/-- Definitional unfolding of `daeheePoly`. -/
theorem daeheePoly_def (γ : ℂ) (n : ℕ) :
    daeheePoly γ n =
      (n.factorial : ℂ) * coeff n (PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ) := by rfl

/-- `daeheePoly γ n` is the complex evaluation `Polynomial.aeval γ (daeheePolynomial n)`. -/
theorem aeval_daeheePolynomial (γ : ℂ) (n : ℕ) :
    Polynomial.aeval γ (daeheePolynomial n) = daeheePoly γ n := by
  rw [daeheePoly_def, mul_comm (PowerSeries.binomialSeries ℂ γ), factorial_mul_coeff_mul,
    daeheePolynomial, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : Polynomial.aeval γ (descPochhammer ℚ j) = (descPochhammer ℂ j).eval γ := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, descPochhammer_map]
  rw [map_mul, Polynomial.aeval_C, hp, PowerSeries.factorial_mul_coeff_binomialSeries,
    coeff_daehee, map_div₀, map_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))), map_mul, map_natCast]

/-- At $\gamma = 0$, $\mathfrak{D}_n(0)$ equals the canonical `daeheeNumber n`. -/
@[simp]
theorem daeheePoly_zero_left (n : ℕ) :
    daeheePoly 0 n = algebraMap ℚ ℂ (_root_.daeheeNumber n) := by
  rw [daeheePoly_def, binomialSeries_zero, one_mul, coeff_daehee, map_div₀, map_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $n$-th poly-Daehee polynomial in $\mathbb{Q}[X]$ of order $k \in \mathbb{Z}$. -/
noncomputable def polyDaeheePolynomial (k : ℤ) (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℚ) * ((n - j).factorial : ℚ) *
      PowerSeries.coeff (n - j) (polyDaeheeKernel ℚ k)) * descPochhammer ℚ j

/-- Definitional unfolding of `polyDaeheePolynomial`. -/
theorem polyDaeheePolynomial_def (k : ℤ) (n : ℕ) :
    polyDaeheePolynomial k n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℚ) * ((n - j).factorial : ℚ) *
          PowerSeries.coeff (n - j) (polyDaeheeKernel ℚ k)) * descPochhammer ℚ j := by rfl

/-- The $n$-th poly-Daehee polynomial $\mathfrak{D}_n^{(k)}(\gamma)$ of order $k \in \mathbb{Z}$. -/
noncomputable def polyDaeheePoly (k : ℤ) (γ : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k)

/-- Definitional unfolding of `polyDaeheePoly`. -/
theorem polyDaeheePoly_def (k : ℤ) (γ : ℂ) (n : ℕ) :
    polyDaeheePoly k γ n =
      (n.factorial : ℂ) * coeff n (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k) := by rfl

/-- `polyDaeheePoly k γ n` is `Polynomial.aeval γ (polyDaeheePolynomial k n)`. -/
theorem aeval_polyDaeheePolynomial (k : ℤ) (γ : ℂ) (n : ℕ) :
    Polynomial.aeval γ (polyDaeheePolynomial k n) = polyDaeheePoly k γ n :=
  aeval_descPochhammer_sum (polyDaeheeKernel ℚ k) (polyDaeheeKernel ℂ k)
    (map_polyDaeheeKernel (algebraMap ℚ ℂ) k) γ n

/-- The $n$-th poly-Daehee number $\mathfrak{D}_n^{(k)} = \mathfrak{D}_n^{(k)}(0)$. -/
noncomputable def polyDaeheeNumber (k : ℤ) (n : ℕ) : ℂ := polyDaeheePoly k 0 n

/-- Unfolding identity for `polyDaeheeNumber`. -/
theorem polyDaeheeNumber_def (k : ℤ) (n : ℕ) :
    polyDaeheeNumber k n = polyDaeheePoly k 0 n := by rfl

@[simp]
theorem polyDaeheePoly_one (γ : ℂ) (n : ℕ) : polyDaeheePoly 1 γ n = daeheePoly γ n := by
  simp [polyDaeheePoly_def, daeheePoly_def]

@[simp]
theorem polyDaeheeNumber_one (n : ℕ) :
    polyDaeheeNumber 1 n = algebraMap ℚ ℂ (_root_.daeheeNumber n) := by
  rw [polyDaeheeNumber_def, polyDaeheePoly_one, daeheePoly_zero_left]

/-- The $n$-th poly-Bernoulli polynomial of the second kind in $\mathbb{Q}[X]$. -/
noncomputable def polyBernoulliSecondKindPolynomial (k : ℤ) (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℚ) * ((n - j).factorial : ℚ) *
      PowerSeries.coeff (n - j)
        (polylogOneSubExpNegOverX ℚ k *
          PowerSeries.invOfUnit (PowerSeries.daehee ℚ) 1)) * descPochhammer ℚ j

/-- Definitional unfolding of `polyBernoulliSecondKindPolynomial`. -/
theorem polyBernoulliSecondKindPolynomial_def (k : ℤ) (n : ℕ) :
    polyBernoulliSecondKindPolynomial k n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : ℚ) * ((n - j).factorial : ℚ) *
          PowerSeries.coeff (n - j)
            (polylogOneSubExpNegOverX ℚ k *
              PowerSeries.invOfUnit (PowerSeries.daehee ℚ) 1)) *
          descPochhammer ℚ j := by rfl

/-- The $n$-th poly-Bernoulli polynomial $\mathfrak{b}_n^{(k)}(\gamma)$ of the second kind. -/
noncomputable def polyBernoulliSecondKind (k : ℤ) (γ : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) *
    coeff n (PowerSeries.binomialSeries ℂ γ * polylogOneSubExpNegOverX ℂ k *
      PowerSeries.invOfUnit (PowerSeries.daehee ℂ) 1)

/-- Definitional unfolding of `polyBernoulliSecondKind`. -/
theorem polyBernoulliSecondKind_def (k : ℤ) (γ : ℂ) (n : ℕ) :
    polyBernoulliSecondKind k γ n =
      (n.factorial : ℂ) *
        coeff n (PowerSeries.binomialSeries ℂ γ * polylogOneSubExpNegOverX ℂ k *
          PowerSeries.invOfUnit (PowerSeries.daehee ℂ) 1) := by rfl

/-- Evaluation bridge for `polyBernoulliSecondKindPolynomial`. -/
theorem aeval_polyBernoulliSecondKindPolynomial (k : ℤ) (γ : ℂ) (n : ℕ) :
    Polynomial.aeval γ (polyBernoulliSecondKindPolynomial k n) =
      polyBernoulliSecondKind k γ n := by
  rw [polyBernoulliSecondKind_def, mul_assoc (PowerSeries.binomialSeries ℂ γ)]
  refine aeval_descPochhammer_sum _ _ ?_ γ n
  rw [map_mul, map_polylogOneSubExpNegOverX,
    map_invOfUnit_one (algebraMap ℚ ℂ) (PowerSeries.daehee ℚ) constantCoeff_daehee,
    map_daehee]

/-- The $n$-th poly-Bernoulli number $\mathfrak{b}_n^{(k)}$ of the second kind. -/
noncomputable def polyBernoulliSecondKindNumber (k : ℤ) (n : ℕ) : ℂ :=
  polyBernoulliSecondKind k 0 n

/-- Definitional unfolding of `polyBernoulliSecondKindNumber`. -/
theorem polyBernoulliSecondKindNumber_def (k : ℤ) (n : ℕ) :
    polyBernoulliSecondKindNumber k n = polyBernoulliSecondKind k 0 n := by rfl

/-- The $n$-th poly-Bernoulli number $\mathfrak{B}_n^{(k)}$ on `Bernoulli.intPolyBernoulliC`. -/
noncomputable def polyBernoulliNumber (k : ℤ) (n : ℕ) : ℂ :=
  algebraMap ℚ ℂ (Bernoulli.intPolyBernoulliC k n)

/-- Definitional unfolding of `polyBernoulliNumber`. -/
theorem polyBernoulliNumber_def (k : ℤ) (n : ℕ) :
    polyBernoulliNumber k n = algebraMap ℚ ℂ (Bernoulli.intPolyBernoulliC k n) := by rfl

@[simp]
theorem polyBernoulliNumber_one (n : ℕ) :
    polyBernoulliNumber 1 n = (_root_.bernoulli n : ℂ) := by
  rw [polyBernoulliNumber_def, Bernoulli.intPolyBernoulliC_one_left]; rfl

/-- The $n$-th poly-Bernoulli polynomial $\mathfrak{B}_n^{(k)}(\gamma)$. -/
noncomputable def polyBernoulliPoly (k : ℤ) (γ : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) *
    coeff n (PowerSeries.rescale γ (PowerSeries.exp ℂ) *
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k))

/-- Definitional unfolding of `polyBernoulliPoly`. -/
theorem polyBernoulliPoly_def (k : ℤ) (γ : ℂ) (n : ℕ) :
    polyBernoulliPoly k γ n =
      (n.factorial : ℂ) *
        coeff n (PowerSeries.rescale γ (PowerSeries.exp ℂ) *
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k)) := by rfl

@[simp]
theorem polyBernoulliPoly_zero_right (k : ℤ) (n : ℕ) :
    polyBernoulliPoly k 0 n = polyBernoulliNumber k n := by
  rw [polyBernoulliPoly_def, rescale_zero, RingHom.coe_comp, Function.comp_apply,
    constantCoeff_exp, map_one, one_mul, coeff_map, coeff_intPolyBernoulliCSeries,
    polyBernoulliNumber_def, map_div₀, map_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Bridge from `polyBernoulliPoly` to `Polynomial.polyBernoulliC`. -/
theorem polyBernoulliPoly_natCast (k : ℕ) (γ : ℂ) (n : ℕ) :
    polyBernoulliPoly (k : ℤ) γ n = Polynomial.aeval γ (Polynomial.polyBernoulliC k n) := by
  rw [polyBernoulliPoly_def, factorial_mul_coeff_mul, Polynomial.aeval_polyBernoulliC]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorial_mul_coeff_rescale_exp, coeff_map, coeff_intPolyBernoulliCSeries,
    Bernoulli.intPolyBernoulliC_natCast, map_div₀, map_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  ring

@[simp]
theorem polyBernoulliPoly_one_left (γ : ℂ) (n : ℕ) :
    polyBernoulliPoly 1 γ n = Polynomial.aeval γ (Polynomial.bernoulli n) := by
  simpa using polyBernoulliPoly_natCast 1 γ n

/-- Higher-order poly-Bernoulli polynomial $\mathfrak{B}_n^{(k, r)}(\gamma)$. -/
noncomputable def higherOrderPolyBernoulliPoly (k : ℤ) (r : ℕ) (γ : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) *
    coeff n (PowerSeries.rescale γ (PowerSeries.exp ℂ) *
      PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) ^ r)

/-- Definitional unfolding of `higherOrderPolyBernoulliPoly`. -/
theorem higherOrderPolyBernoulliPoly_def (k : ℤ) (r : ℕ) (γ : ℂ) (n : ℕ) :
    higherOrderPolyBernoulliPoly k r γ n =
      (n.factorial : ℂ) *
        coeff n (PowerSeries.rescale γ (PowerSeries.exp ℂ) *
          PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) ^ r) := by rfl

@[simp]
theorem higherOrderPolyBernoulliPoly_one_right (k : ℤ) (γ : ℂ) (n : ℕ) :
    higherOrderPolyBernoulliPoly k 1 γ n = polyBernoulliPoly k γ n := by
  rw [higherOrderPolyBernoulliPoly_def, pow_one, polyBernoulliPoly_def]

@[simp]
theorem higherOrderPolyBernoulliPoly_zero_right (k : ℤ) (γ : ℂ) (n : ℕ) :
    higherOrderPolyBernoulliPoly k 0 γ n = γ ^ n := by
  rw [higherOrderPolyBernoulliPoly_def, pow_zero, mul_one, factorial_mul_coeff_rescale_exp]

end Papers.arxiv_2104_02812
