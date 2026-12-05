module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Taras Goy,
   "Chebyshev-Fibonacci polynomial relations using generating functions", arXiv:2103.08015v1,
   https://arxiv.org/abs/2103.08015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Papers.arxiv_2103_08015.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential Generating Functions and Functional Equations

This module develops both formal power-series exponential generating functions (in
`PowerSeries ℂ`) and complex analytic exponential generating functions (as `HasSum` / `tsum`
identities on `ℂ`) for the Chebyshev polynomials `T_n`, `U_n`, the Fibonacci polynomials `F_n`,
and their odd- and even-indexed companions, together with all formal functional equations used in
Section 4 of Robert Frontczak and Taras Goy, *Chebyshev-Fibonacci polynomial relations using
generating functions* (`arXiv:2103.08015v1`).

## Main declarations

* `ChebyshevFibonacci.coshSeries`, `ChebyshevFibonacci.sinhSeries`: formal hyperbolic power series
  in `PowerSeries ℂ` with coefficient, `egf`, rescaling, and Binet linear-combination APIs
  (`coeff_coshSeries`, `coeff_sinhSeries`, `coshSeries_eq_egf`, `sinhSeries_eq_egf`,
  `coshSeries_add_sinhSeries`, `coshSeries_sub_sinhSeries`, `egf_binet_add`, `egf_binet_sub`).
* `ChebyshevFibonacci.tauSeries`, `ChebyshevFibonacci.tau1Series`, `ChebyshevFibonacci.tau2Series`,
  `ChebyshevFibonacci.omegaSeries`, `ChebyshevFibonacci.omega1Series`,
  `ChebyshevFibonacci.omega2Series`, `ChebyshevFibonacci.phiSeries`,
  `ChebyshevFibonacci.phi1Series`, `ChebyshevFibonacci.phi2Series`: formal EGFs in `PowerSeries ℂ`
  with `_def`, `coeff_*`, and closed-form identities (`tauSeries_eq`, `tau1Series_eq`,
  `tau2Series_eq`, `sqrt_smul_omegaSeries_eq`, `omegaSeries_eq`, `sqrt_smul_omega1Series_eq`,
  `omega1Series_eq`, `sqrt_smul_omega2Series_eq`, `omega2Series_eq`, `sqrt_smul_phiSeries_eq`,
  `phiSeries_eq`, `sqrt_smul_phi1Series_eq`, `phi1Series_eq`, `sqrt_smul_phi2Series_eq`,
  `phi2Series_eq`).
* Formal Section 4 functional equations in `PowerSeries ℂ`: `tauSeries_functional_eq`,
  `omegaSeries_functional_eq`, `tau1Series_functional_eq`,
  `sqrt_smul_omega1Series_functional_eq`, `omega1Series_functional_eq`, `tau2Series_functional_eq`,
  `omega2Series_functional_eq`, and the 12 mixed-index equations
  `tau2Series_rescale_phiSeries_functional_eq` through
  `rescale_omega2Series_phi1Series_functional_eq`.
* `ChebyshevFibonacci.tauFun`, `ChebyshevFibonacci.tau1Fun`, `ChebyshevFibonacci.tau2Fun`,
  `ChebyshevFibonacci.omegaFun`, `ChebyshevFibonacci.omega1Fun`, `ChebyshevFibonacci.omega2Fun`,
  `ChebyshevFibonacci.phiFun`, `ChebyshevFibonacci.phi1Fun`, `ChebyshevFibonacci.phi2Fun`:
  analytic complex EGFs with `HasSum` and `tsum` expansions (`hasSum_tauFun`..`phi2Fun_eq_tsum`),
  the repaired analytic equation `omega2Fun_functional_eq`, and
  `erratum_thm7_proof_eq2_counterexample`.

## Source correspondence

* `main.tex` Section 2 (``..``):
  `tauSeries`..`phi2Series`, `tauFun`..`phi2Fun`, formal closed forms, and `HasSum`/`tsum`
  theorems.
* `main.tex` Section 4 (lines 304–376 and underlying Theorem 8
  functional equations, lines 384–409): `tauSeries_functional_eq` through
  `rescale_omega2Series_phi1Series_functional_eq`, `omega2Fun_functional_eq`.

## Formalization Notes

* Erratum 4: `main.tex` lines 374–375 (second functional equation in
  the proof of Theorem 7) places the factor `2` on the right-hand side rather than the left-hand
  side; `omega2Series_functional_eq` and `omega2Fun_functional_eq` give the repaired form, and
  `erratum_thm7_proof_eq2_counterexample` refutes the printed equation at `(z, x) = (1, 2)`.
-/

@[expose] public section
namespace Papers.arxiv_2103_08015
namespace ChebyshevFibonacci

/-! ### Formal hyperbolic power series and Binet-to-EGF bridges -/

/-- The formal hyperbolic cosine series `(exp(a X) + exp(-a X)) / 2` in `PowerSeries ℂ`. -/
noncomputable def coshSeries (a : ℂ) : PowerSeries ℂ :=
  (1 / 2 : ℂ) •
    (PowerSeries.rescale a (PowerSeries.exp ℂ) + PowerSeries.rescale (-a) (PowerSeries.exp ℂ))

/-- Definitional unfolding of `ChebyshevFibonacci.coshSeries`. -/
theorem coshSeries_def (a : ℂ) :
    coshSeries a =
      (1 / 2 : ℂ) •
        (PowerSeries.rescale a (PowerSeries.exp ℂ) +
          PowerSeries.rescale (-a) (PowerSeries.exp ℂ)) := rfl

/-- The formal hyperbolic sine series `(exp(a X) - exp(-a X)) / 2` in `PowerSeries ℂ`. -/
noncomputable def sinhSeries (a : ℂ) : PowerSeries ℂ :=
  (1 / 2 : ℂ) •
    (PowerSeries.rescale a (PowerSeries.exp ℂ) - PowerSeries.rescale (-a) (PowerSeries.exp ℂ))

/-- Definitional unfolding of `ChebyshevFibonacci.sinhSeries`. -/
theorem sinhSeries_def (a : ℂ) :
    sinhSeries a =
      (1 / 2 : ℂ) •
        (PowerSeries.rescale a (PowerSeries.exp ℂ) -
          PowerSeries.rescale (-a) (PowerSeries.exp ℂ)) := rfl

private lemma rescale_smul_powerSeries (r c : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.rescale r (c • f) = c • PowerSeries.rescale r f := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- Expressing `coshSeries a` as a formal exponential generating series. -/
theorem coshSeries_eq_egf (a : ℂ) :
    coshSeries a = PowerSeries.egf fun n ↦ (a ^ n + (-a) ^ n) / 2 := by
  ext n
  rw [coshSeries_def, PowerSeries.coeff_egf, PowerSeries.coeff_smul, map_add,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul]
  ring

/-- Expressing `sinhSeries a` as a formal exponential generating series. -/
theorem sinhSeries_eq_egf (a : ℂ) :
    sinhSeries a = PowerSeries.egf fun n ↦ (a ^ n - (-a) ^ n) / 2 := by
  ext n
  rw [sinhSeries_def, PowerSeries.coeff_egf, PowerSeries.coeff_smul, map_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul]
  ring

/-- The `n`-th coefficient of `coshSeries a`. -/
@[simp, grind =]
theorem coeff_coshSeries (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (coshSeries a) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * ((a ^ n + (-a) ^ n) / 2) := by
  rw [coshSeries_eq_egf, PowerSeries.coeff_egf]

/-- The `n`-th coefficient of `sinhSeries a`. -/
@[simp, grind =]
theorem coeff_sinhSeries (a : ℂ) (n : ℕ) :
    PowerSeries.coeff n (sinhSeries a) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * ((a ^ n - (-a) ^ n) / 2) := by
  rw [sinhSeries_eq_egf, PowerSeries.coeff_egf]

/-- The constant term of `coshSeries a` is `1`. -/
@[simp]
theorem constantCoeff_coshSeries (a : ℂ) : PowerSeries.constantCoeff (coshSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coshSeries]; simp

/-- The constant term of `sinhSeries a` is `0`. -/
@[simp]
theorem constantCoeff_sinhSeries (a : ℂ) : PowerSeries.constantCoeff (sinhSeries a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sinhSeries]; simp

/-- Sum of `coshSeries a` and `sinhSeries a` equals `exp(a X)`. -/
theorem coshSeries_add_sinhSeries (a : ℂ) :
    coshSeries a + sinhSeries a = PowerSeries.rescale a (PowerSeries.exp ℂ) := by
  ext n
  simp only [map_add, coeff_coshSeries, coeff_sinhSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  ring

/-- Difference of `coshSeries a` and `sinhSeries a` equals `exp(-a X)`. -/
theorem coshSeries_sub_sinhSeries (a : ℂ) :
    coshSeries a - sinhSeries a = PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  ext n
  simp only [map_sub, coeff_coshSeries, coeff_sinhSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  ring

/-- Doubling `coshSeries a` yields `exp(a X) + exp(-a X)`. -/
theorem two_smul_coshSeries (a : ℂ) :
    (2 : ℂ) • coshSeries a =
      PowerSeries.rescale a (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rw [coshSeries_def, smul_smul]; norm_num

/-- Doubling `sinhSeries a` yields `exp(a X) - exp(-a X)`. -/
theorem two_smul_sinhSeries (a : ℂ) :
    (2 : ℂ) • sinhSeries a =
      PowerSeries.rescale a (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rw [sinhSeries_def, smul_smul]; norm_num

/-- Rescaling the variable of `coshSeries a` by `r` gives `coshSeries (r * a)`. -/
@[simp]
theorem rescale_coshSeries (r a : ℂ) :
    PowerSeries.rescale r (coshSeries a) = coshSeries (r * a) := by
  rw [coshSeries_def, rescale_smul_powerSeries, map_add, PowerSeries.rescale_rescale,
    PowerSeries.rescale_rescale, coshSeries_def, mul_comm a r, mul_comm (-a) r, mul_neg]

/-- Rescaling the variable of `sinhSeries a` by `r` gives `sinhSeries (r * a)`. -/
@[simp]
theorem rescale_sinhSeries (r a : ℂ) :
    PowerSeries.rescale r (sinhSeries a) = sinhSeries (r * a) := by
  rw [sinhSeries_def, rescale_smul_powerSeries, map_sub, PowerSeries.rescale_rescale,
    PowerSeries.rescale_rescale, sinhSeries_def, mul_comm a r, mul_comm (-a) r, mul_neg]

/-- Formal EGF of a sum of two geometric sequences `c₁ * r₁^n + c₂ * r₂^n`. -/
theorem egf_binet_add (c₁ c₂ r₁ r₂ : ℂ) :
    PowerSeries.egf (fun n ↦ c₁ * r₁ ^ n + c₂ * r₂ ^ n) =
      c₁ • PowerSeries.rescale r₁ (PowerSeries.exp ℂ) +
        c₂ • PowerSeries.rescale r₂ (PowerSeries.exp ℂ) := by
  ext n
  rw [PowerSeries.coeff_egf, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Formal EGF of a difference of two geometric sequences `c₁ * r₁^n - c₂ * r₂^n`. -/
theorem egf_binet_sub (c₁ c₂ r₁ r₂ : ℂ) :
    PowerSeries.egf (fun n ↦ c₁ * r₁ ^ n - c₂ * r₂ ^ n) =
      c₁ • PowerSeries.rescale r₁ (PowerSeries.exp ℂ) -
        c₂ • PowerSeries.rescale r₂ (PowerSeries.exp ℂ) := by
  ext n
  rw [PowerSeries.coeff_egf, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma add_smul_rescale_exp (c₁ c₂ b a : ℂ) :
    c₁ • PowerSeries.rescale (b + a) (PowerSeries.exp ℂ) +
        c₂ • PowerSeries.rescale (b - a) (PowerSeries.exp ℂ) =
      PowerSeries.rescale b (PowerSeries.exp ℂ) *
        ((c₁ + c₂) • coshSeries a + (c₁ - c₂) • sinhSeries a) := by
  rw [← PowerSeries.exp_mul_exp_eq_exp_add b a, sub_eq_add_neg b a,
    ← PowerSeries.exp_mul_exp_eq_exp_add b (-a), ← coshSeries_add_sinhSeries a,
    ← coshSeries_sub_sinhSeries a]
  simp only [mul_add, mul_sub, mul_smul_comm]
  module

private lemma sub_smul_rescale_exp (c₁ c₂ b a : ℂ) :
    c₁ • PowerSeries.rescale (b + a) (PowerSeries.exp ℂ) -
        c₂ • PowerSeries.rescale (b - a) (PowerSeries.exp ℂ) =
      PowerSeries.rescale b (PowerSeries.exp ℂ) *
        ((c₁ + c₂) • sinhSeries a + (c₁ - c₂) • coshSeries a) := by
  rw [← PowerSeries.exp_mul_exp_eq_exp_add b a, sub_eq_add_neg b a,
    ← PowerSeries.exp_mul_exp_eq_exp_add b (-a), ← coshSeries_add_sinhSeries a,
    ← coshSeries_sub_sinhSeries a]
  simp only [mul_add, mul_sub, mul_smul_comm]
  module

/-- Hyperbolic-to-Binet identity `2 • (x • sinhSeries a + s • coshSeries a)` for `s = √(x^2-1)`. -/
theorem two_smul_x_sinh_add_sqrt_cosh (x a : ℂ) :
    (2 : ℂ) • (x • sinhSeries a + Complex.sqrt (x ^ 2 - 1) • coshSeries a) =
      alpha x • PowerSeries.rescale a (PowerSeries.exp ℂ) -
        beta x • PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rw [← coshSeries_add_sinhSeries a, ← coshSeries_sub_sinhSeries a, alpha_def, beta_def]
  module

/-- Hyperbolic-to-Binet identity `2 • (x • coshSeries a + s • sinhSeries a)` for `s = √(x^2-1)`. -/
theorem two_smul_x_cosh_add_sqrt_sinh (x a : ℂ) :
    (2 : ℂ) • (x • coshSeries a + Complex.sqrt (x ^ 2 - 1) • sinhSeries a) =
      alpha x • PowerSeries.rescale a (PowerSeries.exp ℂ) +
        beta x • PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rw [← coshSeries_add_sinhSeries a, ← coshSeries_sub_sinhSeries a, alpha_def, beta_def]
  module

/-- Hyperbolic-to-Binet identity for
`(2 * x ^ 2 - 1) • sinhSeries a + (2 * x * √(x^2-1)) • coshSeries a`. -/
theorem two_smul_sq_sinh_add_two_xs_cosh (x a : ℂ) :
    (2 : ℂ) •
        ((2 * x ^ 2 - 1) • sinhSeries a + (2 * x * Complex.sqrt (x ^ 2 - 1)) • coshSeries a) =
      alpha x ^ 2 • PowerSeries.rescale a (PowerSeries.exp ℂ) -
        beta x ^ 2 • PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  have ha : alpha x ^ 2 = (2 * x ^ 2 - 1) + 2 * x * Complex.sqrt (x ^ 2 - 1) := by
    rw [alpha_def]
    linear_combination complex_sqrt_sq (x ^ 2 - 1)
  have hb : beta x ^ 2 = (2 * x ^ 2 - 1) - 2 * x * Complex.sqrt (x ^ 2 - 1) := by
    rw [beta_def]
    linear_combination complex_sqrt_sq (x ^ 2 - 1)
  rw [← coshSeries_add_sinhSeries a, ← coshSeries_sub_sinhSeries a, ha, hb]
  module

/-- Hyperbolic-to-Binet identity `x • sinhSeries a + √(x^2 + 4) • coshSeries a`. -/
theorem x_sinh_add_sqrt_cosh (x a : ℂ) :
    x • sinhSeries a + Complex.sqrt (x ^ 2 + 4) • coshSeries a =
      rho x • PowerSeries.rescale a (PowerSeries.exp ℂ) -
        sigma x • PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
  rw [← coshSeries_add_sinhSeries a, ← coshSeries_sub_sinhSeries a, rho_def, sigma_def]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  module

/-! ### Formal EGFs of Chebyshev and Fibonacci polynomials -/

/-- Formal exponential generating series `∑_{n ≥ 0} T_n(x) X^n / n!`. -/
noncomputable def tauSeries (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.tauSeries`. -/
theorem tauSeries_def (x : ℂ) :
    tauSeries x = PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `tauSeries x`. -/
@[simp, grind =]
theorem coeff_tauSeries (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (tauSeries x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x := by
  rw [tauSeries_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} T_{2n+1}(x) X^n / n!`. -/
noncomputable def tau1Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.tau1Series`. -/
theorem tau1Series_def (x : ℂ) :
    tau1Series x =
      PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `tau1Series x`. -/
@[simp, grind =]
theorem coeff_tau1Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (tau1Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) *
        (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x := by
  rw [tau1Series_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} T_{2n}(x) X^n / n!`. -/
noncomputable def tau2Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.tau2Series`. -/
theorem tau2Series_def (x : ℂ) :
    tau2Series x =
      PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `tau2Series x`. -/
@[simp, grind =]
theorem coeff_tau2Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (tau2Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) *
        (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x := by
  rw [tau2Series_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} U_n(x) X^n / n!`. -/
noncomputable def omegaSeries (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.omegaSeries`. -/
theorem omegaSeries_def (x : ℂ) :
    omegaSeries x = PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `omegaSeries x`. -/
@[simp, grind =]
theorem coeff_omegaSeries (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (omegaSeries x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x := by
  rw [omegaSeries_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} U_{2n+1}(x) X^n / n!`. -/
noncomputable def omega1Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.omega1Series`. -/
theorem omega1Series_def (x : ℂ) :
    omega1Series x =
      PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `omega1Series x`. -/
@[simp, grind =]
theorem coeff_omega1Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (omega1Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) *
        (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x := by
  rw [omega1Series_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} U_{2n}(x) X^n / n!`. -/
noncomputable def omega2Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.omega2Series`. -/
theorem omega2Series_def (x : ℂ) :
    omega2Series x =
      PowerSeries.egf fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x := rfl

/-- The `n`-th coefficient of `omega2Series x`. -/
@[simp, grind =]
theorem coeff_omega2Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (omega2Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) *
        (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x := by
  rw [omega2Series_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} F_n(x) X^n / n!`. -/
noncomputable def phiSeries (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ n).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.phiSeries`. -/
theorem phiSeries_def (x : ℂ) :
    phiSeries x = PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ n).eval x := rfl

/-- The `n`-th coefficient of `phiSeries x`. -/
@[simp, grind =]
theorem coeff_phiSeries (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (phiSeries x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.fibonacciPoly ℂ n).eval x := by
  rw [phiSeries_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} F_{2n+1}(x) X^n / n!`. -/
noncomputable def phi1Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.phi1Series`. -/
theorem phi1Series_def (x : ℂ) :
    phi1Series x = PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x := rfl

/-- The `n`-th coefficient of `phi1Series x`. -/
@[simp, grind =]
theorem coeff_phi1Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (phi1Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) *
        (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x := by
  rw [phi1Series_def, PowerSeries.coeff_egf]

/-- Formal exponential generating series `∑_{n ≥ 0} F_{2n}(x) X^n / n!`. -/
noncomputable def phi2Series (x : ℂ) : PowerSeries ℂ :=
  PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n)).eval x

/-- Definitional unfolding of `ChebyshevFibonacci.phi2Series`. -/
theorem phi2Series_def (x : ℂ) :
    phi2Series x = PowerSeries.egf fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n)).eval x := rfl

/-- The `n`-th coefficient of `phi2Series x`. -/
@[simp, grind =]
theorem coeff_phi2Series (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (phi2Series x) =
      algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * (Polynomial.fibonacciPoly ℂ (2 * n)).eval x := by
  rw [phi2Series_def, PowerSeries.coeff_egf]

/-! ### Closed-form formal EGF identities -/

private lemma alpha_eq_add_sqrt (x : ℂ) : alpha x = x + Complex.sqrt (x ^ 2 - 1) :=
  alpha_def x

private lemma beta_eq_sub_sqrt (x : ℂ) : beta x = x - Complex.sqrt (x ^ 2 - 1) :=
  beta_def x

private lemma alpha_sq_eq_add (x : ℂ) :
    alpha x ^ 2 = (2 * x ^ 2 - 1) + 2 * x * Complex.sqrt (x ^ 2 - 1) := by
  rw [alpha_def]
  linear_combination complex_sqrt_sq (x ^ 2 - 1)

private lemma beta_sq_eq_sub (x : ℂ) :
    beta x ^ 2 = (2 * x ^ 2 - 1) - 2 * x * Complex.sqrt (x ^ 2 - 1) := by
  rw [beta_def]
  linear_combination complex_sqrt_sq (x ^ 2 - 1)

private lemma rho_eq_add_sqrt (x : ℂ) :
    rho x = x / 2 + Complex.sqrt (x ^ 2 + 4) / 2 := by
  rw [rho_def]
  ring

private lemma sigma_eq_sub_sqrt (x : ℂ) :
    sigma x = x / 2 - Complex.sqrt (x ^ 2 + 4) / 2 := by
  rw [sigma_def]
  ring

private lemma rho_sq_eq_add (x : ℂ) :
    rho x ^ 2 = (x ^ 2 + 2) / 2 + x * Complex.sqrt (x ^ 2 + 4) / 2 := by
  rw [rho_def]
  linear_combination (complex_sqrt_sq (x ^ 2 + 4)) / 4

private lemma sigma_sq_eq_sub (x : ℂ) :
    sigma x ^ 2 = (x ^ 2 + 2) / 2 - x * Complex.sqrt (x ^ 2 + 4) / 2 := by
  rw [sigma_def]
  linear_combination (complex_sqrt_sq (x ^ 2 + 4)) / 4

private lemma sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  rw [← complex_sqrt_sq z, h]
  norm_num

private lemma sqrt_smul_egf_of_binet {s b a c₁ c₂ u v : ℂ} {S : PowerSeries ℂ}
    (h2 : (2 * s) • S = PowerSeries.egf fun n ↦ c₁ * (b + a) ^ n - c₂ * (b - a) ^ n)
    (hadd : c₁ + c₂ = 2 * u) (hsub : c₁ - c₂ = 2 * v) :
    s • S =
      PowerSeries.rescale b (PowerSeries.exp ℂ) * (u • sinhSeries a + v • coshSeries a) := by
  rw [egf_binet_sub, sub_smul_rescale_exp, hadd, hsub] at h2
  apply smul_right_injective (PowerSeries ℂ) (two_ne_zero' ℂ)
  dsimp only
  rw [smul_smul, h2, ← mul_smul_comm]
  congr 1
  module

private lemma egf_add_cosh (b a : ℂ) (f : ℕ → ℂ)
    (hf : ∀ n, f n = ((b + a) ^ n + (b - a) ^ n) / 2) :
    PowerSeries.egf f = PowerSeries.rescale b (PowerSeries.exp ℂ) * coshSeries a := by
  have hegf : PowerSeries.egf f =
      PowerSeries.egf fun n ↦ (1 / 2 : ℂ) * (b + a) ^ n + (1 / 2 : ℂ) * (b - a) ^ n := by
    congr 1; ext n; rw [hf n]; ring
  rw [hegf, egf_binet_add, add_smul_rescale_exp]
  simp only [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, sub_self, one_smul, zero_smul, add_zero]

private lemma sqrt_smul_egf_sinh {s b a : ℂ} {S : PowerSeries ℂ}
    (h : s • S = PowerSeries.egf fun n ↦ (1 : ℂ) * (b + a) ^ n - (1 : ℂ) * (b - a) ^ n) :
    s • S = (2 : ℂ) • (PowerSeries.rescale b (PowerSeries.exp ℂ) * sinhSeries a) := by
  rw [h, egf_binet_sub, sub_smul_rescale_exp]
  simp only [show (1 : ℂ) + 1 = 2 by norm_num, sub_self, zero_smul, add_zero, mul_smul_comm]

private lemma eq_inv_smul_of_smul_eq {c : ℂ} (hc : c ≠ 0) {S R : PowerSeries ℂ}
    (h : c • S = R) : S = c⁻¹ • R := by
  rw [← h, inv_smul_smul₀ hc]

/-- Closed-form formal EGF identity for `T_n(x)`. -/
theorem tauSeries_eq (x : ℂ) :
    tauSeries x =
      PowerSeries.rescale x (PowerSeries.exp ℂ) * coshSeries (Complex.sqrt (x ^ 2 - 1)) :=
  egf_add_cosh x (Complex.sqrt (x ^ 2 - 1)) _ fun n ↦ by
    rw [eval_chebyshevT_eq_binet, alpha_eq_add_sqrt, beta_eq_sub_sqrt]

/-- Closed-form formal EGF identity for `T_{2n+1}(x)`. -/
theorem tau1Series_eq (x : ℂ) :
    tau1Series x =
      PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        (x • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
          Complex.sqrt (x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) := by
  have hegf : tau1Series x =
      PowerSeries.egf fun n ↦
        (alpha x / 2) * (alpha x ^ 2) ^ n + (beta x / 2) * (beta x ^ 2) ^ n := by
    rw [tau1Series_def]; congr 1; ext n
    rw [eval_chebyshevT_eq_binet]; simp only [pow_add, pow_mul, pow_one]; ring
  rw [hegf, egf_binet_add, alpha_sq_eq_add, beta_sq_eq_sub, add_smul_rescale_exp]
  rw [show alpha x / 2 + beta x / 2 = x by linear_combination (alpha_add_beta x) / 2,
    show alpha x / 2 - beta x / 2 = Complex.sqrt (x ^ 2 - 1) by
      linear_combination (alpha_sub_beta x) / 2]

/-- Closed-form formal EGF identity for `T_{2n}(x)`. -/
theorem tau2Series_eq (x : ℂ) :
    tau2Series x =
      PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) :=
  egf_add_cosh (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1)) _ fun n ↦ by
    rw [eval_chebyshevT_eq_binet, ← alpha_sq_eq_add, ← beta_sq_eq_sub, pow_mul, pow_mul]

/-- Cleared-denominator formal EGF identity for `U_n(x)`. -/
theorem sqrt_smul_omegaSeries_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 - 1) • omegaSeries x =
      PowerSeries.rescale x (PowerSeries.exp ℂ) *
        (x • sinhSeries (Complex.sqrt (x ^ 2 - 1)) +
          Complex.sqrt (x ^ 2 - 1) • coshSeries (Complex.sqrt (x ^ 2 - 1))) := by
  refine sqrt_smul_egf_of_binet ?_ (alpha_add_beta x) (alpha_sub_beta x)
  rw [omegaSeries_def, ← PowerSeries.egf_smul, ← alpha_eq_add_sqrt, ← beta_eq_sub_sqrt]
  congr 1; ext n
  change (2 * Complex.sqrt (x ^ 2 - 1)) * (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x = _
  rw [two_mul_sqrt_mul_eval_chebyshevU_eq, pow_succ', pow_succ']

/-- Closed-form formal EGF identity for `U_n(x)` away from `x ^ 2 - 1 = 0`. -/
theorem omegaSeries_eq {x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omegaSeries x =
      (Complex.sqrt (x ^ 2 - 1))⁻¹ •
        (PowerSeries.rescale x (PowerSeries.exp ℂ) *
          (x • sinhSeries (Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • coshSeries (Complex.sqrt (x ^ 2 - 1)))) :=
  eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_omegaSeries_eq x)

/-- Cleared-denominator formal EGF identity for `U_{2n+1}(x)`. -/
theorem sqrt_smul_omega1Series_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 - 1) • omega1Series x =
      PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        ((2 * x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
          (2 * x * Complex.sqrt (x ^ 2 - 1)) •
            coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) := by
  refine sqrt_smul_egf_of_binet (c₁ := alpha x ^ 2) (c₂ := beta x ^ 2) ?_
    (by rw [alpha_sq_add_beta_sq]; ring) (by rw [alpha_sq_sub_beta_sq]; ring)
  rw [omega1Series_def, ← PowerSeries.egf_smul, ← alpha_sq_eq_add, ← beta_sq_eq_sub]
  congr 1; ext n
  change (2 * Complex.sqrt (x ^ 2 - 1)) *
    (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x = _
  rw [two_mul_sqrt_mul_eval_chebyshevU_eq]; simp only [pow_add, pow_mul, pow_two]; ring

/-- Closed-form formal EGF identity for `U_{2n+1}(x)` away from `x ^ 2 - 1 = 0`. -/
theorem omega1Series_eq {x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omega1Series x =
      (Complex.sqrt (x ^ 2 - 1))⁻¹ •
        (PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
          ((2 * x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            (2 * x * Complex.sqrt (x ^ 2 - 1)) •
              coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)))) :=
  eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_omega1Series_eq x)

/-- Cleared-denominator formal EGF identity for `U_{2n}(x)`. -/
theorem sqrt_smul_omega2Series_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 - 1) • omega2Series x =
      PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
        (x • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
          Complex.sqrt (x ^ 2 - 1) • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) := by
  refine sqrt_smul_egf_of_binet ?_ (alpha_add_beta x) (alpha_sub_beta x)
  rw [omega2Series_def, ← PowerSeries.egf_smul, ← alpha_sq_eq_add, ← beta_sq_eq_sub]
  congr 1; ext n
  change (2 * Complex.sqrt (x ^ 2 - 1)) *
    (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x = _
  rw [two_mul_sqrt_mul_eval_chebyshevU_eq]; simp only [pow_add, pow_mul, pow_one]; ring

/-- Closed-form formal EGF identity for `U_{2n}(x)` away from `x ^ 2 - 1 = 0`. -/
theorem omega2Series_eq {x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omega2Series x =
      (Complex.sqrt (x ^ 2 - 1))⁻¹ •
        (PowerSeries.rescale (2 * x ^ 2 - 1) (PowerSeries.exp ℂ) *
          (x • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)))) :=
  eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_omega2Series_eq x)

/-- Cleared-denominator formal EGF identity for `F_n(x)`. -/
theorem sqrt_smul_phiSeries_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 + 4) • phiSeries x =
      (2 : ℂ) •
        (PowerSeries.rescale (x / 2) (PowerSeries.exp ℂ) *
          sinhSeries (Complex.sqrt (x ^ 2 + 4) / 2)) := by
  refine sqrt_smul_egf_sinh ?_
  rw [phiSeries_def, ← PowerSeries.egf_smul, ← rho_eq_add_sqrt, ← sigma_eq_sub_sqrt]
  congr 1; ext n
  change Complex.sqrt (x ^ 2 + 4) * (Polynomial.fibonacciPoly ℂ n).eval x = _
  rw [sqrt_mul_eval_fibonacciPoly_eq]; ring

/-- Closed-form formal EGF identity for `F_n(x)` away from `x ^ 2 + 4 = 0`. -/
theorem phiSeries_eq {x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phiSeries x =
      (2 / Complex.sqrt (x ^ 2 + 4)) •
        (PowerSeries.rescale (x / 2) (PowerSeries.exp ℂ) *
          sinhSeries (Complex.sqrt (x ^ 2 + 4) / 2)) := by
  rw [eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_phiSeries_eq x), smul_smul,
    mul_comm _ (2 : ℂ), ← div_eq_mul_inv]

/-- Cleared-denominator formal EGF identity for `F_{2n+1}(x)`. -/
theorem sqrt_smul_phi1Series_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 + 4) • phi1Series x =
      PowerSeries.rescale ((x ^ 2 + 2) / 2) (PowerSeries.exp ℂ) *
        (x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
          Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) := by
  have hegf : Complex.sqrt (x ^ 2 + 4) • phi1Series x =
      PowerSeries.egf fun n ↦
        rho x * (rho x ^ 2) ^ n - sigma x * (sigma x ^ 2) ^ n := by
    rw [phi1Series_def, ← PowerSeries.egf_smul]; congr 1; ext n
    change Complex.sqrt (x ^ 2 + 4) * (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x = _
    rw [sqrt_mul_eval_fibonacciPoly_eq]; simp only [pow_add, pow_mul, pow_one]; ring
  rw [hegf, egf_binet_sub, rho_sq_eq_add, sigma_sq_eq_sub, sub_smul_rescale_exp,
    rho_add_sigma, rho_sub_sigma]

/-- Closed-form formal EGF identity for `F_{2n+1}(x)` away from `x ^ 2 + 4 = 0`. -/
theorem phi1Series_eq {x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phi1Series x =
      (Complex.sqrt (x ^ 2 + 4))⁻¹ •
        (PowerSeries.rescale ((x ^ 2 + 2) / 2) (PowerSeries.exp ℂ) *
          (x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
            Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2))) :=
  eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_phi1Series_eq x)

/-- Cleared-denominator formal EGF identity for `F_{2n}(x)`. -/
theorem sqrt_smul_phi2Series_eq (x : ℂ) :
    Complex.sqrt (x ^ 2 + 4) • phi2Series x =
      (2 : ℂ) •
        (PowerSeries.rescale ((x ^ 2 + 2) / 2) (PowerSeries.exp ℂ) *
          sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) := by
  refine sqrt_smul_egf_sinh ?_
  rw [phi2Series_def, ← PowerSeries.egf_smul, ← rho_sq_eq_add, ← sigma_sq_eq_sub]
  congr 1; ext n
  change Complex.sqrt (x ^ 2 + 4) * (Polynomial.fibonacciPoly ℂ (2 * n)).eval x = _
  rw [sqrt_mul_eval_fibonacciPoly_eq, pow_mul, pow_mul]; ring

/-- Closed-form formal EGF identity for `F_{2n}(x)` away from `x ^ 2 + 4 = 0`. -/
theorem phi2Series_eq {x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phi2Series x =
      (2 / Complex.sqrt (x ^ 2 + 4)) •
        (PowerSeries.rescale ((x ^ 2 + 2) / 2) (PowerSeries.exp ℂ) *
          sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) := by
  rw [eq_inv_smul_of_smul_eq (sqrt_ne_zero hx) (sqrt_smul_phi2Series_eq x), smul_smul,
    mul_comm _ (2 : ℂ), ← div_eq_mul_inv]

/-! ### Formal Section 4 functional equations in `PowerSeries ℂ` -/

private lemma functional_eq_k1 (r₁ r₂ : ℂ) {c₁ c₂ e₁ e₂ : ℂ}
    {S₁ S₂ H₁ H₂ H₁' H₂' : PowerSeries ℂ}
    (h₁ : c₁ • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂)
    (he : r₁ * e₁ = r₂ * e₂)
    (hH₁ : PowerSeries.rescale r₁ H₁ = H₁')
    (hH₂ : PowerSeries.rescale r₂ H₂ = H₂') :
    c₁ • (H₂' * PowerSeries.rescale r₁ S₁) = c₂ • (H₁' * PowerSeries.rescale r₂ S₂) := by
  have hL : PowerSeries.rescale r₁ (c₁ • S₁) =
      PowerSeries.rescale (r₁ * e₁) (PowerSeries.exp ℂ) * H₁' := by
    rw [h₁, map_mul, PowerSeries.rescale_rescale, mul_comm e₁ r₁, hH₁]
  have hR : PowerSeries.rescale r₂ (c₂ • S₂) =
      PowerSeries.rescale (r₂ * e₂) (PowerSeries.exp ℂ) * H₂' := by
    rw [h₂, map_mul, PowerSeries.rescale_rescale, mul_comm e₂ r₂, hH₂]
  rw [← mul_smul_comm, ← rescale_smul_powerSeries, hL, he, ← mul_smul_comm,
    ← rescale_smul_powerSeries, hR]
  ring

private lemma functional_eq_k2 (r₁ r₂ : ℂ) {c₁ c₂ e₁ e₂ : ℂ}
    {S₁ S₂ H₁ H₂ H₁' H₂' : PowerSeries ℂ}
    (h₁ : c₁ • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = (2 : ℂ) • (PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂))
    (he : r₁ * e₁ = r₂ * e₂)
    (hH₁ : PowerSeries.rescale r₁ H₁ = H₁')
    (hH₂ : PowerSeries.rescale r₂ H₂ = H₂') :
    (2 * c₁) • (H₂' * PowerSeries.rescale r₁ S₁) =
      c₂ • (H₁' * PowerSeries.rescale r₂ S₂) := by
  rw [← mul_smul_comm] at h₂
  have h := functional_eq_k1 r₁ r₂ h₁ h₂ he hH₁ (by rw [rescale_smul_powerSeries, hH₂])
  rwa [smul_mul_assoc, smul_smul, mul_comm c₁ 2] at h

private lemma functional_eq_L_k1 {c₂ e₁ e₂ r₂ : ℂ} {S₁ S₂ H₁ H₂ H₂' : PowerSeries ℂ}
    (h₁ : S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂)
    (he : e₁ = r₂ * e₂) (hH₂ : PowerSeries.rescale r₂ H₂ = H₂') :
    H₂' * S₁ = c₂ • (H₁ * PowerSeries.rescale r₂ S₂) := by
  have h1' : (1 : ℂ) • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁ := by
    rw [one_smul]; exact h₁
  have h := functional_eq_k1 1 r₂ h1' h₂ (by rw [one_mul, he])
    (by rw [PowerSeries.rescale_one, RingHom.id_apply]) hH₂
  simpa only [one_smul, PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_R_k1_one {c₂ e₁ e₂ r₁ : ℂ} {S₁ S₂ H₁ H₂ H₁' : PowerSeries ℂ}
    (h₁ : S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂)
    (he : r₁ * e₁ = e₂) (hH₁ : PowerSeries.rescale r₁ H₁ = H₁') :
    H₂ * PowerSeries.rescale r₁ S₁ = c₂ • (H₁' * S₂) := by
  have h1' : (1 : ℂ) • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁ := by
    rw [one_smul]; exact h₁
  have h := functional_eq_k1 r₁ 1 h1' h₂ (by rw [one_mul, he]) hH₁
    (by rw [PowerSeries.rescale_one, RingHom.id_apply])
  simpa only [one_smul, PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_R_k1 {c₁ c₂ e₁ e₂ r₁ : ℂ} {S₁ S₂ H₁ H₂ H₁' : PowerSeries ℂ}
    (h₁ : c₁ • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂)
    (he : r₁ * e₁ = e₂) (hH₁ : PowerSeries.rescale r₁ H₁ = H₁') :
    c₁ • (H₂ * PowerSeries.rescale r₁ S₁) = c₂ • (H₁' * S₂) := by
  have h := functional_eq_k1 r₁ 1 h₁ h₂ (by rw [one_mul, he]) hH₁
    (by rw [PowerSeries.rescale_one, RingHom.id_apply])
  simpa only [PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_L_k2_one {c₂ e₁ e₂ r₂ : ℂ} {S₁ S₂ H₁ H₂ H₂' : PowerSeries ℂ}
    (h₁ : S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = (2 : ℂ) • (PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂))
    (he : e₁ = r₂ * e₂) (hH₂ : PowerSeries.rescale r₂ H₂ = H₂') :
    (2 : ℂ) • (H₂' * S₁) = c₂ • (H₁ * PowerSeries.rescale r₂ S₂) := by
  have h1' : (1 : ℂ) • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁ := by
    rw [one_smul]; exact h₁
  have h := functional_eq_k2 1 r₂ h1' h₂ (by rw [one_mul, he])
    (by rw [PowerSeries.rescale_one, RingHom.id_apply]) hH₂
  simpa only [mul_one, PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_L_k2 {c₁ c₂ e₁ e₂ r₂ : ℂ} {S₁ S₂ H₁ H₂ H₂' : PowerSeries ℂ}
    (h₁ : c₁ • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = (2 : ℂ) • (PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂))
    (he : e₁ = r₂ * e₂) (hH₂ : PowerSeries.rescale r₂ H₂ = H₂') :
    (2 * c₁) • (H₂' * S₁) = c₂ • (H₁ * PowerSeries.rescale r₂ S₂) := by
  have h := functional_eq_k2 1 r₂ h₁ h₂ (by rw [one_mul, he])
    (by rw [PowerSeries.rescale_one, RingHom.id_apply]) hH₂
  simpa only [PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_R_k2_one {c₂ e₁ e₂ r₁ : ℂ} {S₁ S₂ H₁ H₂ H₁' : PowerSeries ℂ}
    (h₁ : S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = (2 : ℂ) • (PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂))
    (he : r₁ * e₁ = e₂) (hH₁ : PowerSeries.rescale r₁ H₁ = H₁') :
    (2 : ℂ) • (H₂ * PowerSeries.rescale r₁ S₁) = c₂ • (H₁' * S₂) := by
  have h1' : (1 : ℂ) • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁ := by
    rw [one_smul]; exact h₁
  have h := functional_eq_k2 r₁ 1 h1' h₂ (by rw [one_mul, he]) hH₁
    (by rw [PowerSeries.rescale_one, RingHom.id_apply])
  simpa only [mul_one, PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma functional_eq_R_k2 {c₁ c₂ e₁ e₂ r₁ : ℂ} {S₁ S₂ H₁ H₂ H₁' : PowerSeries ℂ}
    (h₁ : c₁ • S₁ = PowerSeries.rescale e₁ (PowerSeries.exp ℂ) * H₁)
    (h₂ : c₂ • S₂ = (2 : ℂ) • (PowerSeries.rescale e₂ (PowerSeries.exp ℂ) * H₂))
    (he : r₁ * e₁ = e₂) (hH₁ : PowerSeries.rescale r₁ H₁ = H₁') :
    (2 * c₁) • (H₂ * PowerSeries.rescale r₁ S₁) = c₂ • (H₁' * S₂) := by
  have h := functional_eq_k2 r₁ 1 h₁ h₂ (by rw [one_mul, he]) hH₁
    (by rw [PowerSeries.rescale_one, RingHom.id_apply])
  simpa only [PowerSeries.rescale_one, RingHom.id_apply] using h

private lemma rescale_sinh_add_cosh (r u v a a' : ℂ) (ha : r * a = a') :
    PowerSeries.rescale r (u • sinhSeries a + v • coshSeries a) =
      u • sinhSeries a' + v • coshSeries a' := by
  simp only [map_add, rescale_smul_powerSeries, rescale_sinhSeries, rescale_coshSeries, ha]

private lemma rescale_cosh_add_sinh (r u v a a' : ℂ) (ha : r * a = a') :
    PowerSeries.rescale r (u • coshSeries a + v • sinhSeries a) =
      u • coshSeries a' + v • sinhSeries a' := by
  simp only [map_add, rescale_smul_powerSeries, rescale_coshSeries, rescale_sinhSeries, ha]

/-- Formal EGF functional equation relating `rescale (1 / 2) (tauSeries x)` and `phiSeries x`. -/
theorem tauSeries_functional_eq (x : ℂ) :
    (2 : ℂ) •
        (PowerSeries.rescale (1 / 2 : ℂ) (tauSeries x) *
          sinhSeries (Complex.sqrt (x ^ 2 + 4) / 2)) =
      Complex.sqrt (x ^ 2 + 4) •
        (phiSeries x * coshSeries (Complex.sqrt (x ^ 2 - 1) / 2)) := by
  rw [mul_comm (PowerSeries.rescale _ _), mul_comm (phiSeries x)]
  refine functional_eq_R_k2_one (tauSeries_eq x) (sqrt_smul_phiSeries_eq x) (by ring) ?_
  rw [rescale_coshSeries, one_div_mul_eq_div]

/-- Cleared-denominator formal EGF functional equation relating `rescale (1 / 2) (omegaSeries x)`
and `phiSeries x`. -/
theorem omegaSeries_functional_eq (x : ℂ) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries (Complex.sqrt (x ^ 2 + 4) / 2) *
          PowerSeries.rescale (1 / 2 : ℂ) (omegaSeries x)) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries (Complex.sqrt (x ^ 2 - 1) / 2) +
            Complex.sqrt (x ^ 2 - 1) • coshSeries (Complex.sqrt (x ^ 2 - 1) / 2)) *
          phiSeries x) :=
  functional_eq_R_k2 (sqrt_smul_omegaSeries_eq x) (sqrt_smul_phiSeries_eq x) (by ring)
    (rescale_sinh_add_cosh _ _ _ _ _ (one_div_mul_eq_div _ _))

/-- Formal EGF functional equation relating `tau1Series x` and rescaled `phi1Series x` away from
`x ^ 2 + 2 = 0`. -/
theorem tau1Series_functional_eq {x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) :
    (x • sinhSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2)) +
          Complex.sqrt (x ^ 2 + 4) •
            coshSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2))) *
        tau1Series x =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) (phi1Series x)) :=
  functional_eq_L_k1 (tau1Series_eq x) (sqrt_smul_phi1Series_eq x) (by field_simp [hx2]; ring)
    (rescale_sinh_add_cosh _ _ _ _ _ (by field_simp [hx2]; ring))

/-- Cleared-denominator formal EGF functional equation relating `omega1Series x` and rescaled
`phi1Series x` away from `x ^ 2 + 2 = 0`. -/
theorem sqrt_smul_omega1Series_functional_eq {x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        ((x • sinhSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2)) +
            Complex.sqrt (x ^ 2 + 4) •
              coshSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2))) *
          omega1Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        ((alpha x ^ 2 • PowerSeries.rescale (2 * x * Complex.sqrt (x ^ 2 - 1)) (PowerSeries.exp ℂ) -
            beta x ^ 2 •
              PowerSeries.rescale (-(2 * x * Complex.sqrt (x ^ 2 - 1))) (PowerSeries.exp ℂ)) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) (phi1Series x)) := by
  have hfe := functional_eq_k1 1 ((4 * x ^ 2 - 2) / (x ^ 2 + 2))
    (sqrt_smul_omega1Series_eq x) (sqrt_smul_phi1Series_eq x) (by field_simp [hx2]; ring)
    (by rw [PowerSeries.rescale_one, RingHom.id_apply])
    (rescale_sinh_add_cosh _ _ _ _ ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2))
      (by field_simp [hx2]; ring))
  simp only [PowerSeries.rescale_one, RingHom.id_apply] at hfe
  rw [← two_smul_sq_sinh_add_two_xs_cosh, smul_mul_assoc, smul_smul, mul_comm _ (2 : ℂ)]
  rw [← smul_smul (2 : ℂ) (Complex.sqrt (x ^ 2 + 4)), ← hfe, smul_smul]

/-- Divided formal EGF functional equation relating `omega1Series x` and rescaled `phi1Series x`
away from `x ^ 2 + 2 = 0` and `x ^ 2 - 1 = 0`. -/
theorem omega1Series_functional_eq {x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    (2 : ℂ) •
        ((x • sinhSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2)) +
            Complex.sqrt (x ^ 2 + 4) •
              coshSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2))) *
          omega1Series x) =
      (Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1)) •
        ((alpha x ^ 2 • PowerSeries.rescale (2 * x * Complex.sqrt (x ^ 2 - 1)) (PowerSeries.exp ℂ) -
            beta x ^ 2 •
              PowerSeries.rescale (-(2 * x * Complex.sqrt (x ^ 2 - 1))) (PowerSeries.exp ℂ)) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) (phi1Series x)) := by
  have h := congrArg ((Complex.sqrt (x ^ 2 - 1))⁻¹ • ·) (sqrt_smul_omega1Series_functional_eq hx2)
  have hs := sqrt_ne_zero hx1
  rw [smul_smul, smul_smul] at h
  rwa [show (Complex.sqrt (x ^ 2 - 1))⁻¹ * (2 * Complex.sqrt (x ^ 2 - 1)) = 2 by field_simp [hs],
    show (Complex.sqrt (x ^ 2 - 1))⁻¹ * Complex.sqrt (x ^ 2 + 4) =
      Complex.sqrt (x ^ 2 + 4) / Complex.sqrt (x ^ 2 - 1) by ring] at h

/-- Formal EGF functional equation relating `tau2Series x` and rescaled `phi2Series x` away from
`x ^ 2 + 2 = 0`. -/
theorem tau2Series_functional_eq {x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) :
    (2 : ℂ) •
        (sinhSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2)) * tau2Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        (coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) (phi2Series x)) :=
  functional_eq_L_k2_one (tau2Series_eq x) (sqrt_smul_phi2Series_eq x)
    (by field_simp [hx2]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx2]; ring)

/-- Repaired formal EGF functional equation relating `omega2Series x` and rescaled `phi2Series x`
away from `x ^ 2 + 2 = 0`, with the factor `2` on the left-hand side. -/
theorem omega2Series_functional_eq {x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2)) *
          omega2Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / (x ^ 2 + 2)) (phi2Series x)) :=
  functional_eq_L_k2 (sqrt_smul_omega2Series_eq x) (sqrt_smul_phi2Series_eq x)
    (by field_simp [hx2]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx2]; ring)

/-! #### Mixed-index formal functional equations (Regime A: rescaled `phiSeries`) -/

/-- Formal EGF functional equation pairing `tau2Series x` and rescaled `phiSeries x`. -/
theorem tau2Series_rescale_phiSeries_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 : ℂ) •
        (sinhSeries (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) * tau2Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        (coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / x) (phiSeries x)) :=
  functional_eq_L_k2_one (tau2Series_eq x) (sqrt_smul_phiSeries_eq x)
    (by field_simp [hx]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx]; ring)

/-- Formal EGF functional equation pairing `omega2Series x` and rescaled `phiSeries x`. -/
theorem omega2Series_rescale_phiSeries_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) * omega2Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / x) (phiSeries x)) :=
  functional_eq_L_k2 (sqrt_smul_omega2Series_eq x) (sqrt_smul_phiSeries_eq x)
    (by field_simp [hx]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx]; ring)

/-- Formal EGF functional equation pairing `tau1Series x` and rescaled `phiSeries x`. -/
theorem tau1Series_rescale_phiSeries_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 : ℂ) •
        (sinhSeries (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) * tau1Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / x) (phiSeries x)) :=
  functional_eq_L_k2_one (tau1Series_eq x) (sqrt_smul_phiSeries_eq x)
    (by field_simp [hx]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx]; ring)

/-- Formal EGF functional equation pairing `omega1Series x` and rescaled `phiSeries x`. -/
theorem omega1Series_rescale_phiSeries_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries (Complex.sqrt (x ^ 2 + 4) * (2 * x ^ 2 - 1) / x) * omega1Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        (((2 * x ^ 2 - 1) • sinhSeries (2 * x * Complex.sqrt (x ^ 2 - 1)) +
            (2 * x * Complex.sqrt (x ^ 2 - 1)) • coshSeries (2 * x * Complex.sqrt (x ^ 2 - 1))) *
          PowerSeries.rescale ((4 * x ^ 2 - 2) / x) (phiSeries x)) :=
  functional_eq_L_k2 (sqrt_smul_omega1Series_eq x) (sqrt_smul_phiSeries_eq x)
    (by field_simp [hx]; ring) (by rw [rescale_sinhSeries]; congr 1; field_simp [hx]; ring)

/-! #### Mixed-index formal functional equations (Regime B: rescaled `tauSeries` / `omegaSeries`) -/

/-- Formal EGF functional equation pairing rescaled `tauSeries x` and `phi1Series x`. -/
theorem rescale_tauSeries_phi1Series_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
          Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) *
        PowerSeries.rescale ((x ^ 2 + 2) / (2 * x)) (tauSeries x) =
      Complex.sqrt (x ^ 2 + 4) •
        (coshSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) * phi1Series x) :=
  functional_eq_R_k1_one (tauSeries_eq x) (sqrt_smul_phi1Series_eq x)
    (by field_simp [hx]) (by rw [rescale_coshSeries]; congr 1; ring)

/-- Formal EGF functional equation pairing rescaled `omegaSeries x` and `phi1Series x`. -/
theorem rescale_omegaSeries_phi1Series_functional_eq {x : ℂ} (hx : x ≠ 0) :
    Complex.sqrt (x ^ 2 - 1) •
        ((x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
            Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) *
          PowerSeries.rescale ((x ^ 2 + 2) / (2 * x)) (omegaSeries x)) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) +
            Complex.sqrt (x ^ 2 - 1) •
              coshSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x))) *
          phi1Series x) :=
  functional_eq_R_k1 (sqrt_smul_omegaSeries_eq x) (sqrt_smul_phi1Series_eq x)
    (by field_simp [hx]) (rescale_sinh_add_cosh _ _ _ _ _ (by ring))

/-- Formal EGF functional equation pairing rescaled `tauSeries x` and `phi2Series x`. -/
theorem rescale_tauSeries_phi2Series_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 : ℂ) •
        (sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) *
          PowerSeries.rescale ((x ^ 2 + 2) / (2 * x)) (tauSeries x)) =
      Complex.sqrt (x ^ 2 + 4) •
        (coshSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) * phi2Series x) :=
  functional_eq_R_k2_one (tauSeries_eq x) (sqrt_smul_phi2Series_eq x)
    (by field_simp [hx]) (by rw [rescale_coshSeries]; congr 1; ring)

/-- Formal EGF functional equation pairing rescaled `omegaSeries x` and `phi2Series x`. -/
theorem rescale_omegaSeries_phi2Series_functional_eq {x : ℂ} (hx : x ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) *
          PowerSeries.rescale ((x ^ 2 + 2) / (2 * x)) (omegaSeries x)) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x)) +
            Complex.sqrt (x ^ 2 - 1) •
              coshSeries ((x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x))) *
          phi2Series x) :=
  functional_eq_R_k2 (sqrt_smul_omegaSeries_eq x) (sqrt_smul_phi2Series_eq x)
    (by field_simp [hx]) (rescale_sinh_add_cosh _ _ _ _ _ (by ring))

/-! #### Mixed-index formal functional equations (Regime C: rescaled odd/even Chebyshev series) -/

private lemma regimeC_exp_eq {x : ℂ} (hx : 2 * x ^ 2 - 1 ≠ 0) :
    (x ^ 2 + 2) / (4 * x ^ 2 - 2) * (2 * x ^ 2 - 1) = (x ^ 2 + 2) / 2 := by
  have h1 : (x ^ 2 + 2) / (4 * x ^ 2 - 2) * (2 * x ^ 2 - 1) =
      (x ^ 2 + 2) / 2 * ((2 * x ^ 2 - 1) / (2 * x ^ 2 - 1)) := by
    rw [show 4 * x ^ 2 - 2 = 2 * (2 * x ^ 2 - 1) by ring, div_eq_mul_inv, mul_inv]
    ring
  rw [h1, div_self hx, mul_one]

private lemma regimeC_arg_eq (x : ℂ) :
    (x ^ 2 + 2) / (4 * x ^ 2 - 2) * (2 * x * Complex.sqrt (x ^ 2 - 1)) =
      x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1) := by
  rw [show 4 * x ^ 2 - 2 = 2 * (2 * x ^ 2 - 1) by ring, div_eq_mul_inv, mul_inv]
  ring

/-- Formal EGF functional equation pairing rescaled `tau1Series x` and `phi2Series x`. -/
theorem rescale_tau1Series_phi2Series_functional_eq {x : ℂ} (hx : 2 * x ^ 2 - 1 ≠ 0) :
    (2 : ℂ) •
        (sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) *
          PowerSeries.rescale ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) (tau1Series x)) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • coshSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) •
              sinhSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1))) *
          phi2Series x) :=
  functional_eq_R_k2_one (tau1Series_eq x) (sqrt_smul_phi2Series_eq x)
    (regimeC_exp_eq hx) (rescale_cosh_add_sinh _ _ _ _ _ (regimeC_arg_eq x))

/-- Formal EGF functional equation pairing rescaled `omega1Series x` and `phi2Series x`. -/
theorem rescale_omega1Series_phi2Series_functional_eq {x : ℂ} (hx : 2 * x ^ 2 - 1 ≠ 0) :
    (2 * Complex.sqrt (x ^ 2 - 1)) •
        (sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) *
          PowerSeries.rescale ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) (omega1Series x)) =
      Complex.sqrt (x ^ 2 + 4) •
        (((2 * x ^ 2 - 1) •
              sinhSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) +
            (2 * x * Complex.sqrt (x ^ 2 - 1)) •
              coshSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1))) *
          phi2Series x) :=
  functional_eq_R_k2 (sqrt_smul_omega1Series_eq x) (sqrt_smul_phi2Series_eq x)
    (regimeC_exp_eq hx) (rescale_sinh_add_cosh _ _ _ _ _ (regimeC_arg_eq x))

/-- Formal EGF functional equation pairing rescaled `tau2Series x` and `phi1Series x`. -/
theorem rescale_tau2Series_phi1Series_functional_eq {x : ℂ} (hx : 2 * x ^ 2 - 1 ≠ 0) :
    (x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
          Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) *
        PowerSeries.rescale ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) (tau2Series x) =
      Complex.sqrt (x ^ 2 + 4) •
        (coshSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) *
          phi1Series x) :=
  functional_eq_R_k1_one (tau2Series_eq x) (sqrt_smul_phi1Series_eq x)
    (regimeC_exp_eq hx) (by rw [rescale_coshSeries, regimeC_arg_eq x])

/-- Formal EGF functional equation pairing rescaled `omega2Series x` and `phi1Series x`. -/
theorem rescale_omega2Series_phi1Series_functional_eq {x : ℂ} (hx : 2 * x ^ 2 - 1 ≠ 0) :
    Complex.sqrt (x ^ 2 - 1) •
        ((x • sinhSeries (x * Complex.sqrt (x ^ 2 + 4) / 2) +
            Complex.sqrt (x ^ 2 + 4) • coshSeries (x * Complex.sqrt (x ^ 2 + 4) / 2)) *
          PowerSeries.rescale ((x ^ 2 + 2) / (4 * x ^ 2 - 2)) (omega2Series x)) =
      Complex.sqrt (x ^ 2 + 4) •
        ((x • sinhSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1)) +
            Complex.sqrt (x ^ 2 - 1) •
              coshSeries (x * (x ^ 2 + 2) * Complex.sqrt (x ^ 2 - 1) / (2 * x ^ 2 - 1))) *
          phi1Series x) :=
  functional_eq_R_k1 (sqrt_smul_omega2Series_eq x) (sqrt_smul_phi1Series_eq x)
    (regimeC_exp_eq hx) (rescale_sinh_add_cosh _ _ _ _ _ (regimeC_arg_eq x))

/-! ### Analytic complex EGFs and `HasSum` / `tsum` identities -/

/-- Complex analytic exponential generating function `τ(z, x)` for `T_n(x)`. -/
noncomputable def tauFun (z x : ℂ) : ℂ :=
  Complex.exp (x * z) * Complex.cosh (Complex.sqrt (x ^ 2 - 1) * z)

/-- Definitional unfolding of `ChebyshevFibonacci.tauFun`. -/
theorem tauFun_def (z x : ℂ) :
    tauFun z x = Complex.exp (x * z) * Complex.cosh (Complex.sqrt (x ^ 2 - 1) * z) := rfl

/-- Complex analytic exponential generating function `τ₁(z, x)` for `T_{2n+1}(x)`. -/
noncomputable def tau1Fun (z x : ℂ) : ℂ :=
  Complex.exp ((2 * x ^ 2 - 1) * z) *
    (x * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
      Complex.sqrt (x ^ 2 - 1) * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z))

/-- Definitional unfolding of `ChebyshevFibonacci.tau1Fun`. -/
theorem tau1Fun_def (z x : ℂ) :
    tau1Fun z x =
      Complex.exp ((2 * x ^ 2 - 1) * z) *
        (x * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
          Complex.sqrt (x ^ 2 - 1) * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)) := rfl

/-- Complex analytic exponential generating function `τ₂(z, x)` for `T_{2n}(x)`. -/
noncomputable def tau2Fun (z x : ℂ) : ℂ :=
  Complex.exp ((2 * x ^ 2 - 1) * z) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)

/-- Definitional unfolding of `ChebyshevFibonacci.tau2Fun`. -/
theorem tau2Fun_def (z x : ℂ) :
    tau2Fun z x =
      Complex.exp ((2 * x ^ 2 - 1) * z) *
        Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) := rfl

/-- Complex analytic exponential generating function `ω(z, x)` for `U_n(x)`. -/
noncomputable def omegaFun (z x : ℂ) : ℂ :=
  Complex.exp (x * z) / Complex.sqrt (x ^ 2 - 1) *
    (x * Complex.sinh (Complex.sqrt (x ^ 2 - 1) * z) +
      Complex.sqrt (x ^ 2 - 1) * Complex.cosh (Complex.sqrt (x ^ 2 - 1) * z))

/-- Definitional unfolding of `ChebyshevFibonacci.omegaFun`. -/
theorem omegaFun_def (z x : ℂ) :
    omegaFun z x =
      Complex.exp (x * z) / Complex.sqrt (x ^ 2 - 1) *
        (x * Complex.sinh (Complex.sqrt (x ^ 2 - 1) * z) +
          Complex.sqrt (x ^ 2 - 1) * Complex.cosh (Complex.sqrt (x ^ 2 - 1) * z)) := rfl

/-- Complex analytic exponential generating function `ω₁(z, x)` for `U_{2n+1}(x)`. -/
noncomputable def omega1Fun (z x : ℂ) : ℂ :=
  Complex.exp ((2 * x ^ 2 - 1) * z) / Complex.sqrt (x ^ 2 - 1) *
    ((2 * x ^ 2 - 1) * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
      2 * x * Complex.sqrt (x ^ 2 - 1) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z))

/-- Definitional unfolding of `ChebyshevFibonacci.omega1Fun`. -/
theorem omega1Fun_def (z x : ℂ) :
    omega1Fun z x =
      Complex.exp ((2 * x ^ 2 - 1) * z) / Complex.sqrt (x ^ 2 - 1) *
        ((2 * x ^ 2 - 1) * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
          2 * x * Complex.sqrt (x ^ 2 - 1) *
            Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)) := rfl

/-- Complex analytic exponential generating function `ω₂(z, x)` for `U_{2n}(x)`. -/
noncomputable def omega2Fun (z x : ℂ) : ℂ :=
  Complex.exp ((2 * x ^ 2 - 1) * z) / Complex.sqrt (x ^ 2 - 1) *
    (x * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
      Complex.sqrt (x ^ 2 - 1) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z))

/-- Definitional unfolding of `ChebyshevFibonacci.omega2Fun`. -/
theorem omega2Fun_def (z x : ℂ) :
    omega2Fun z x =
      Complex.exp ((2 * x ^ 2 - 1) * z) / Complex.sqrt (x ^ 2 - 1) *
        (x * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
          Complex.sqrt (x ^ 2 - 1) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)) := rfl

/-- Complex analytic exponential generating function `ϕ(z, x)` for `F_n(x)`. -/
noncomputable def phiFun (z x : ℂ) : ℂ :=
  2 * Complex.exp (x * z / 2) / Complex.sqrt (x ^ 2 + 4) *
    Complex.sinh (Complex.sqrt (x ^ 2 + 4) / 2 * z)

/-- Definitional unfolding of `ChebyshevFibonacci.phiFun`. -/
theorem phiFun_def (z x : ℂ) :
    phiFun z x =
      2 * Complex.exp (x * z / 2) / Complex.sqrt (x ^ 2 + 4) *
        Complex.sinh (Complex.sqrt (x ^ 2 + 4) / 2 * z) := rfl

/-- Complex analytic exponential generating function `ϕ₁(z, x)` for `F_{2n+1}(x)`. -/
noncomputable def phi1Fun (z x : ℂ) : ℂ :=
  Complex.exp ((x ^ 2 + 2) / 2 * z) / Complex.sqrt (x ^ 2 + 4) *
    (x * Complex.sinh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z) +
      Complex.sqrt (x ^ 2 + 4) * Complex.cosh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z))

/-- Definitional unfolding of `ChebyshevFibonacci.phi1Fun`. -/
theorem phi1Fun_def (z x : ℂ) :
    phi1Fun z x =
      Complex.exp ((x ^ 2 + 2) / 2 * z) / Complex.sqrt (x ^ 2 + 4) *
        (x * Complex.sinh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z) +
          Complex.sqrt (x ^ 2 + 4) * Complex.cosh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z)) := rfl

/-- Complex analytic exponential generating function `ϕ₂(z, x)` for `F_{2n}(x)`. -/
noncomputable def phi2Fun (z x : ℂ) : ℂ :=
  2 * Complex.exp ((x ^ 2 + 2) / 2 * z) / Complex.sqrt (x ^ 2 + 4) *
    Complex.sinh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z)

/-- Definitional unfolding of `ChebyshevFibonacci.phi2Fun`. -/
theorem phi2Fun_def (z x : ℂ) :
    phi2Fun z x =
      2 * Complex.exp ((x ^ 2 + 2) / 2 * z) / Complex.sqrt (x ^ 2 + 4) *
        Complex.sinh (x * Complex.sqrt (x ^ 2 + 4) / 2 * z) := rfl

private lemma hasSum_exp_mul (c r z : ℂ) :
    HasSum (fun n : ℕ ↦ c * r ^ n * z ^ n / (n.factorial : ℂ)) (c * Complex.exp (r * z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r * z)).mul_left c
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun n ↦ ?_
  rw [mul_pow]
  ring

private lemma hasSum_binet_add_hyp (z b a c₁ c₂ u v : ℂ) (f : ℕ → ℂ)
    (hf : ∀ n, f n = c₁ * (b + a) ^ n + c₂ * (b - a) ^ n) (hu : c₁ + c₂ = u) (hv : c₁ - c₂ = v) :
    HasSum (fun n : ℕ ↦ f n * z ^ n / (n.factorial : ℂ))
      (Complex.exp (b * z) * (u * Complex.cosh (a * z) + v * Complex.sinh (a * z))) := by
  have hs := (hasSum_exp_mul c₁ (b + a) z).add (hasSum_exp_mul c₂ (b - a) z)
  have hsum : (fun n : ℕ ↦ f n * z ^ n / (n.factorial : ℂ)) =
      fun n ↦ c₁ * (b + a) ^ n * z ^ n / (n.factorial : ℂ) +
        c₂ * (b - a) ^ n * z ^ n / (n.factorial : ℂ) := by
    ext n; rw [hf n]; ring
  rw [hsum]
  convert hs using 1
  rw [add_mul, sub_mul, Complex.exp_add, sub_eq_add_neg (b * z), Complex.exp_add,
    ← Complex.cosh_add_sinh (a * z), ← Complex.cosh_sub_sinh (a * z), ← hu, ← hv]
  ring

private lemma hasSum_binet_sub_hyp (z b a c₁ c₂ u v : ℂ) (f : ℕ → ℂ)
    (hf : ∀ n, f n = c₁ * (b + a) ^ n - c₂ * (b - a) ^ n) (hu : c₁ + c₂ = u) (hv : c₁ - c₂ = v) :
    HasSum (fun n : ℕ ↦ f n * z ^ n / (n.factorial : ℂ))
      (Complex.exp (b * z) * (u * Complex.sinh (a * z) + v * Complex.cosh (a * z))) := by
  have hs := (hasSum_exp_mul c₁ (b + a) z).sub (hasSum_exp_mul c₂ (b - a) z)
  have hsum : (fun n : ℕ ↦ f n * z ^ n / (n.factorial : ℂ)) =
      fun n ↦ c₁ * (b + a) ^ n * z ^ n / (n.factorial : ℂ) -
        c₂ * (b - a) ^ n * z ^ n / (n.factorial : ℂ) := by
    ext n; rw [hf n]; ring
  rw [hsum]
  convert hs using 1
  rw [add_mul, sub_mul, Complex.exp_add, sub_eq_add_neg (b * z), Complex.exp_add,
    ← Complex.cosh_add_sinh (a * z), ← Complex.cosh_sub_sinh (a * z), ← hu, ← hv]
  ring

/-- Analytic exponential generating series expansion of `τ(z, x)`. -/
theorem hasSum_tauFun (z x : ℂ) :
    HasSum (fun n : ℕ ↦ (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (tauFun z x) := by
  have h := hasSum_binet_add_hyp z x (Complex.sqrt (x ^ 2 - 1)) (1 / 2) (1 / 2) 1 0
    (fun n ↦ (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x)
    (fun n ↦ by rw [eval_chebyshevT_eq_binet, alpha_eq_add_sqrt, beta_eq_sub_sqrt]; ring)
    (by norm_num) (by norm_num)
  simpa only [one_mul, zero_mul, add_zero, ← tauFun_def] using h

/-- `tsum` form of the exponential generating series for `T_n(x)`. -/
theorem tauFun_eq_tsum (z x : ℂ) :
    tauFun z x =
      ∑' n : ℕ, (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_tauFun z x).tsum_eq.symm

/-- Analytic exponential generating series expansion of `τ₁(z, x)`. -/
theorem hasSum_tau1Fun (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (tau1Fun z x) := by
  have h := hasSum_binet_add_hyp z (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1))
    (alpha x / 2) (beta x / 2) x (Complex.sqrt (x ^ 2 - 1))
    (fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x)
    (fun n ↦ by
      rw [eval_chebyshevT_eq_binet, ← alpha_sq_eq_add, ← beta_sq_eq_sub]
      simp only [pow_add, pow_mul, pow_one]; ring)
    (by linear_combination (alpha_add_beta x) / 2)
    (by linear_combination (alpha_sub_beta x) / 2)
  simpa only [← tau1Fun_def] using h

/-- `tsum` form of the exponential generating series for `T_{2n+1}(x)`. -/
theorem tau1Fun_eq_tsum (z x : ℂ) :
    tau1Fun z x =
      ∑' n : ℕ,
        (Polynomial.Chebyshev.T ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_tau1Fun z x).tsum_eq.symm

/-- Analytic exponential generating series expansion of `τ₂(z, x)`. -/
theorem hasSum_tau2Fun (z x : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (tau2Fun z x) := by
  have h := hasSum_binet_add_hyp z (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1))
    (1 / 2) (1 / 2) 1 0
    (fun n ↦ (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x)
    (fun n ↦ by
      rw [eval_chebyshevT_eq_binet, ← alpha_sq_eq_add, ← beta_sq_eq_sub, pow_mul, pow_mul]; ring)
    (by norm_num) (by norm_num)
  simpa only [one_mul, zero_mul, add_zero, ← tau2Fun_def] using h

/-- `tsum` form of the exponential generating series for `T_{2n}(x)`. -/
theorem tau2Fun_eq_tsum (z x : ℂ) :
    tau2Fun z x =
      ∑' n : ℕ,
        (Polynomial.Chebyshev.T ℂ ((2 * n : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_tau2Fun z x).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ω(z, x)` away from `x ^ 2 - 1 = 0`. -/
theorem hasSum_omegaFun {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    HasSum (fun n : ℕ ↦ (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (omegaFun z x) := by
  have hs := sqrt_ne_zero hx
  have h := hasSum_binet_sub_hyp z x (Complex.sqrt (x ^ 2 - 1))
    (alpha x / (2 * Complex.sqrt (x ^ 2 - 1))) (beta x / (2 * Complex.sqrt (x ^ 2 - 1)))
    (x / Complex.sqrt (x ^ 2 - 1)) 1 (fun n ↦ (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x)
    (fun n ↦ by
      rw [eval_chebyshevU_eq_binet hx, alpha_eq_add_sqrt, beta_eq_sub_sqrt, pow_succ', pow_succ']
      ring)
    (by rw [← add_div, alpha_add_beta]; field_simp [hs])
    (by rw [← sub_div, alpha_sub_beta]; field_simp [hs])
  convert h using 1; rw [omegaFun_def]; field_simp [hs]

/-- `tsum` form of the exponential generating series for `U_n(x)` away from `x ^ 2 - 1 = 0`. -/
theorem omegaFun_eq_tsum {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omegaFun z x =
      ∑' n : ℕ, (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_omegaFun hx).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ω₁(z, x)` away from `x ^ 2 - 1 = 0`. -/
theorem hasSum_omega1Fun {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (omega1Fun z x) := by
  have hs := sqrt_ne_zero hx
  have h := hasSum_binet_sub_hyp z (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1))
    (alpha x ^ 2 / (2 * Complex.sqrt (x ^ 2 - 1))) (beta x ^ 2 / (2 * Complex.sqrt (x ^ 2 - 1)))
    ((2 * x ^ 2 - 1) / Complex.sqrt (x ^ 2 - 1)) (2 * x)
    (fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x)
    (fun n ↦ by
      rw [eval_chebyshevU_eq_binet hx, ← alpha_sq_eq_add, ← beta_sq_eq_sub]
      simp only [pow_add, pow_mul, pow_two]; ring)
    (by rw [← add_div, alpha_sq_add_beta_sq]; field_simp [hs]; ring)
    (by rw [← sub_div, alpha_sq_sub_beta_sq]; field_simp [hs]; ring)
  convert h using 1; rw [omega1Fun_def]; field_simp [hs]

/-- `tsum` form of the exponential generating series for `U_{2n+1}(x)` away from
`x ^ 2 - 1 = 0`. -/
theorem omega1Fun_eq_tsum {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omega1Fun z x =
      ∑' n : ℕ,
        (Polynomial.Chebyshev.U ℂ ((2 * n + 1 : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_omega1Fun hx).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ω₂(z, x)` away from `x ^ 2 - 1 = 0`. -/
theorem hasSum_omega2Fun {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ))
      (omega2Fun z x) := by
  have hs := sqrt_ne_zero hx
  have h := hasSum_binet_sub_hyp z (2 * x ^ 2 - 1) (2 * x * Complex.sqrt (x ^ 2 - 1))
    (alpha x / (2 * Complex.sqrt (x ^ 2 - 1))) (beta x / (2 * Complex.sqrt (x ^ 2 - 1)))
    (x / Complex.sqrt (x ^ 2 - 1)) 1
    (fun n ↦ (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x)
    (fun n ↦ by
      rw [eval_chebyshevU_eq_binet hx, ← alpha_sq_eq_add, ← beta_sq_eq_sub]
      simp only [pow_add, pow_mul, pow_one]; ring)
    (by rw [← add_div, alpha_add_beta]; field_simp [hs])
    (by rw [← sub_div, alpha_sub_beta]; field_simp [hs])
  convert h using 1; rw [omega2Fun_def]; field_simp [hs]

/-- `tsum` form of the exponential generating series for `U_{2n}(x)` away from `x ^ 2 - 1 = 0`. -/
theorem omega2Fun_eq_tsum {z x : ℂ} (hx : x ^ 2 - 1 ≠ 0) :
    omega2Fun z x =
      ∑' n : ℕ,
        (Polynomial.Chebyshev.U ℂ ((2 * n : ℕ) : ℤ)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_omega2Fun hx).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ϕ(z, x)` away from `x ^ 2 + 4 = 0`. -/
theorem hasSum_phiFun {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    HasSum (fun n : ℕ ↦ (Polynomial.fibonacciPoly ℂ n).eval x * z ^ n / (n.factorial : ℂ))
      (phiFun z x) := by
  have h := hasSum_binet_sub_hyp z (x / 2) (Complex.sqrt (x ^ 2 + 4) / 2)
    (1 / Complex.sqrt (x ^ 2 + 4)) (1 / Complex.sqrt (x ^ 2 + 4))
    (2 / Complex.sqrt (x ^ 2 + 4)) 0 (fun n ↦ (Polynomial.fibonacciPoly ℂ n).eval x)
    (fun n ↦ by rw [eval_fibonacciPoly_eq_binet hx, rho_eq_add_sqrt, sigma_eq_sub_sqrt]; ring)
    (by ring) (sub_self _)
  convert h using 1
  rw [phiFun_def, show x / 2 * z = x * z / 2 by ring]
  ring

/-- `tsum` form of the exponential generating series for `F_n(x)` away from `x ^ 2 + 4 = 0`. -/
theorem phiFun_eq_tsum {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phiFun z x =
      ∑' n : ℕ, (Polynomial.fibonacciPoly ℂ n).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_phiFun hx).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ϕ₁(z, x)` away from `x ^ 2 + 4 = 0`. -/
theorem hasSum_phi1Fun {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x * z ^ n / (n.factorial : ℂ))
      (phi1Fun z x) := by
  have hd := sqrt_ne_zero hx
  have h := hasSum_binet_sub_hyp z ((x ^ 2 + 2) / 2) (x * Complex.sqrt (x ^ 2 + 4) / 2)
    (rho x / Complex.sqrt (x ^ 2 + 4)) (sigma x / Complex.sqrt (x ^ 2 + 4))
    (x / Complex.sqrt (x ^ 2 + 4)) 1 (fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x)
    (fun n ↦ by
      rw [eval_fibonacciPoly_eq_binet hx, ← rho_sq_eq_add, ← sigma_sq_eq_sub]
      simp only [pow_add, pow_mul, pow_one]; ring)
    (by rw [← add_div, rho_add_sigma]) (by rw [← sub_div, rho_sub_sigma, div_self hd])
  convert h using 1; rw [phi1Fun_def]; field_simp [hd]

/-- `tsum` form of the exponential generating series for `F_{2n+1}(x)` away from
`x ^ 2 + 4 = 0`. -/
theorem phi1Fun_eq_tsum {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phi1Fun z x =
      ∑' n : ℕ, (Polynomial.fibonacciPoly ℂ (2 * n + 1)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_phi1Fun hx).tsum_eq.symm

/-- Analytic exponential generating series expansion of `ϕ₂(z, x)` away from `x ^ 2 + 4 = 0`. -/
theorem hasSum_phi2Fun {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (Polynomial.fibonacciPoly ℂ (2 * n)).eval x * z ^ n / (n.factorial : ℂ))
      (phi2Fun z x) := by
  have h := hasSum_binet_sub_hyp z ((x ^ 2 + 2) / 2) (x * Complex.sqrt (x ^ 2 + 4) / 2)
    (1 / Complex.sqrt (x ^ 2 + 4)) (1 / Complex.sqrt (x ^ 2 + 4))
    (2 / Complex.sqrt (x ^ 2 + 4)) 0 (fun n ↦ (Polynomial.fibonacciPoly ℂ (2 * n)).eval x)
    (fun n ↦ by
      rw [eval_fibonacciPoly_eq_binet hx, ← rho_sq_eq_add, ← sigma_sq_eq_sub, pow_mul, pow_mul]
      ring)
    (by ring) (sub_self _)
  convert h using 1; rw [phi2Fun_def]; ring

/-- `tsum` form of the exponential generating series for `F_{2n}(x)` away from `x ^ 2 + 4 = 0`. -/
theorem phi2Fun_eq_tsum {z x : ℂ} (hx : x ^ 2 + 4 ≠ 0) :
    phi2Fun z x =
      ∑' n : ℕ, (Polynomial.fibonacciPoly ℂ (2 * n)).eval x * z ^ n / (n.factorial : ℂ) :=
  (hasSum_phi2Fun hx).tsum_eq.symm

/-! ### Repaired analytic functional equation and counterexample -/

/-- Repaired analytic functional equation relating `omega2Fun z x` and `phi2Fun` with the factor
`2` on the left-hand side. -/
theorem omega2Fun_functional_eq {z x : ℂ} (hx2 : x ^ 2 + 2 ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0)
    (hx4 : x ^ 2 + 4 ≠ 0) :
    2 * Complex.sqrt (x ^ 2 - 1) *
        Complex.sinh ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) * z) *
        omega2Fun z x =
      Complex.sqrt (x ^ 2 + 4) *
        (x * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
          Complex.sqrt (x ^ 2 - 1) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)) *
        phi2Fun ((4 * x ^ 2 - 2) / (x ^ 2 + 2) * z) x := by
  rw [omega2Fun_def, phi2Fun_def]
  have hs := sqrt_ne_zero hx1
  have hd := sqrt_ne_zero hx4
  have he1 : (x ^ 2 + 2) / 2 * ((4 * x ^ 2 - 2) / (x ^ 2 + 2) * z) = (2 * x ^ 2 - 1) * z := by
    field_simp [hx2]; ring
  have he2 : x * Complex.sqrt (x ^ 2 + 4) / 2 * ((4 * x ^ 2 - 2) / (x ^ 2 + 2) * z) =
      (2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) * z := by
    field_simp [hx2]; ring
  rw [he1, he2]
  field_simp [hs, hd]

private lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_re,
    Complex.ofReal_im]
  norm_num

/-- Counterexample refuting the printed functional equation for `omega2Fun` and `phi2Fun` with the
factor `2` on the right-hand side instead of the left-hand side: at `(z, x) = (1, 2)`, the
right-hand side equals `4` times the nonzero left-hand side. -/
theorem erratum_thm7_proof_eq2_counterexample :
    ¬ ∀ (z x : ℂ), x ^ 2 + 2 ≠ 0 → x ^ 2 - 1 ≠ 0 → x ^ 2 + 4 ≠ 0 →
      Complex.sqrt (x ^ 2 - 1) *
          Complex.sinh ((2 * x ^ 3 - x) * Complex.sqrt (x ^ 2 + 4) / (x ^ 2 + 2) * z) *
          omega2Fun z x =
        2 * Complex.sqrt (x ^ 2 + 4) *
          (x * Complex.sinh (2 * x * Complex.sqrt (x ^ 2 - 1) * z) +
            Complex.sqrt (x ^ 2 - 1) * Complex.cosh (2 * x * Complex.sqrt (x ^ 2 - 1) * z)) *
          phi2Fun ((4 * x ^ 2 - 2) / (x ^ 2 + 2) * z) x := by
  intro h
  have hbad := h (1 : ℂ) (2 : ℂ) (by norm_num) (by norm_num) (by norm_num)
  have hgood := omega2Fun_functional_eq (z := (1 : ℂ)) (x := (2 : ℂ))
    (by norm_num) (by norm_num) (by norm_num)
  set L : ℂ :=
    Complex.sqrt ((2 : ℂ) ^ 2 - 1) *
      Complex.sinh
        ((2 * (2 : ℂ) ^ 3 - 2) * Complex.sqrt ((2 : ℂ) ^ 2 + 4) / ((2 : ℂ) ^ 2 + 2) * 1) *
      omega2Fun 1 2
  have hL0 : L = 0 := by
    have h4 : L = 4 * L := by
      calc
        L = 2 * (Complex.sqrt ((2 : ℂ) ^ 2 + 4) *
            (2 * Complex.sinh (2 * 2 * Complex.sqrt ((2 : ℂ) ^ 2 - 1) * 1) +
              Complex.sqrt ((2 : ℂ) ^ 2 - 1) *
                Complex.cosh (2 * 2 * Complex.sqrt ((2 : ℂ) ^ 2 - 1) * 1)) *
            phi2Fun ((4 * (2 : ℂ) ^ 2 - 2) / ((2 : ℂ) ^ 2 + 2) * 1) 2) := by
              simpa only [mul_assoc] using hbad
        _ = 2 * (2 * L) := by
              congr 1
              simpa only [L, mul_assoc] using hgood.symm
        _ = 4 * L := by ring
    linear_combination -h4 / 3
  have hs3 : Complex.sqrt ((2 : ℂ) ^ 2 - 1) = (Real.sqrt 3 : ℂ) := by
    rw [show (2 : ℂ) ^ 2 - 1 = ((3 : ℝ) : ℂ) by norm_num]
    exact complex_sqrt_ofReal_nonneg (by norm_num)
  have hs8 : Complex.sqrt ((2 : ℂ) ^ 2 + 4) = (Real.sqrt 8 : ℂ) := by
    rw [show (2 : ℂ) ^ 2 + 4 = ((8 : ℝ) : ℂ) by norm_num]
    exact complex_sqrt_ofReal_nonneg (by norm_num)
  have hL_real : L =
      ((Real.sinh (7 * Real.sqrt 8 / 3) * Real.exp 7 *
        (2 * Real.sinh (4 * Real.sqrt 3) +
          Real.sqrt 3 * Real.cosh (4 * Real.sqrt 3)) : ℝ) : ℂ) := by
    dsimp [L]
    rw [omega2Fun_def, hs3, hs8]
    have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have ha1 : (2 * (2 : ℂ) ^ 3 - 2) * (Real.sqrt 8 : ℂ) / ((2 : ℂ) ^ 2 + 2) * 1 =
        ((7 * Real.sqrt 8 / 3 : ℝ) : ℂ) := by push_cast; ring
    have ha2 : (2 * (2 : ℂ) ^ 2 - 1) * 1 = ((7 : ℝ) : ℂ) := by norm_num
    have ha3 : 2 * (2 : ℂ) * (Real.sqrt 3 : ℂ) * 1 = ((4 * Real.sqrt 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [ha1, ha2, ha3, ← Complex.ofReal_exp, ← Complex.ofReal_sinh, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
    push_cast
    field_simp [hsqrt3_ne]
  have hpos_sinh : ∀ {t : ℝ}, 0 < t → 0 < Real.sinh t := fun {t} ht ↦ by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    linarith
  have hpos :
      (0 : ℝ) < Real.sinh (7 * Real.sqrt 8 / 3) * Real.exp 7 *
        (2 * Real.sinh (4 * Real.sqrt 3) + Real.sqrt 3 * Real.cosh (4 * Real.sqrt 3)) := by
    have hsinhA : 0 < Real.sinh (7 * Real.sqrt 8 / 3) := hpos_sinh (by positivity)
    have hsinhB : 0 < Real.sinh (4 * Real.sqrt 3) := hpos_sinh (by positivity)
    have hcoshB : 0 < Real.cosh (4 * Real.sqrt 3) := Real.cosh_pos _
    have hexp : 0 < Real.exp 7 := Real.exp_pos 7
    positivity
  rw [hL_real, Complex.ofReal_eq_zero] at hL0
  exact hpos.ne' hL0
end ChebyshevFibonacci
end Papers.arxiv_2103_08015
