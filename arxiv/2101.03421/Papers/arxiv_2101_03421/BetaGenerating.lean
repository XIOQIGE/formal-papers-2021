module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Beta-Gamma Generating Function and Differentiation Under the Integral (`arXiv:2101.03421`)

Formalizes the analytic generating function foundation from Section 3 of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`, lines 211–295):
- Equation (1): $f(x, y) = (1 + x + y) B(1 + x, 1 + y) =
  \Gamma(1 + x)\Gamma(1 + y)/\Gamma(1 + x + y)$;
- Exponential zeta-series and infinite-product factorization of $f(x, y)$;
- Ray-wise power-series expansion of $w \mapsto B(1 + w u, 1 + w v)$ via dominated convergence;
- Lemma 1: $\frac{1}{a!\,b!} \left.\frac{\partial^{a+b}}{\partial x^a \partial
  y^b}\right|_{(0, 0)} f(x, y) = Lz(a, b)$ via differentiation under the Beta integral and the
  Leibniz rule.

## Main declarations

- `Papers.«arxiv-2101.03421».nielsenBetaProd`,
  `Papers.«arxiv-2101.03421».nielsenBetaProd_eq_gamma_div`,
  `Papers.«arxiv-2101.03421».nielsenBetaProd_eq_exp_nielsenExponent`
- `Papers.«arxiv-2101.03421».gammaExpansionCoeff`,
  `Papers.«arxiv-2101.03421».partGammaWeight`,
  `Papers.«arxiv-2101.03421».hasProd_nielsenBetaProd`
- `Papers.«arxiv-2101.03421».hasFPowerSeriesOnBall_betaIntegral_ray`
- `Papers.«arxiv-2101.03421».iteratedDeriv_betaIntegral_eq_lzIntegral`,
  `Papers.«arxiv-2101.03421».iteratedDeriv_nielsenBetaProd_eq_nielsenLz`

## Source correspondence

Corresponds to Section 3 (`Integral_Representation_zeta.tex`, `arXiv:2101.03421`, lines 211–295):
- Equation (1) (lines 215–221): `Papers.«arxiv-2101.03421».nielsenBetaProd`,
  `Papers.«arxiv-2101.03421».nielsenBetaProd_eq_gamma_div`.
- Equation (2), exponential and infinite-product steps (lines 224–235):
  `Papers.«arxiv-2101.03421».gammaExpansionCoeff`,
  `Papers.«arxiv-2101.03421».nielsenBetaProd_eq_exp_nielsenExponent`,
  `Papers.«arxiv-2101.03421».hasProd_nielsenBetaProd`.
- Lemma 1 (lines 258–295): `Papers.«arxiv-2101.03421».iteratedDeriv_betaIntegral_eq_lzIntegral`,
  `Papers.«arxiv-2101.03421».iteratedDeriv_nielsenBetaProd_eq_nielsenLz`.

## Formalization notes

Equations (1)–(2) (Section 3, `Integral_Representation_zeta.tex`, line 214) state only
$|x|, |y| < 1$. Applying Theorem 1 to $\Gamma(1 + x + y)$ requires the convergence guard
$\|x + y\| < 1$ (and Equation (1) requires $1 + x + y \neq 0$); see `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03421

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

section BetaGammaRelation

/-- The Beta-Gamma generating function $f(x, y) := (1 + x + y) B(1 + x, 1 + y)$. -/
noncomputable def nielsenBetaProd (x y : ℂ) : ℂ :=
  (1 + x + y) * Complex.betaIntegral (1 + x) (1 + y)

/-- Explicit definition of `nielsenBetaProd`. -/
theorem nielsenBetaProd_def (x y : ℂ) :
    nielsenBetaProd x y = (1 + x + y) * Complex.betaIntegral (1 + x) (1 + y) := rfl

@[simp, grind =]
theorem nielsenBetaProd_zero_zero : nielsenBetaProd 0 0 = 1 := by
  rw [nielsenBetaProd_def, add_zero, add_zero, Complex.betaIntegral_eval_one_right (by simp)]
  simp

/-- Beta-Gamma functional identity: for $\mathrm{Re}(1 + x) > 0$, $\mathrm{Re}(1 + y) > 0$, and
$1 + x + y \neq 0$,
$(1 + x + y) B(1 + x, 1 + y) = \Gamma(1 + x)\Gamma(1 + y)/\Gamma(1 + x + y)$. -/
theorem nielsenBetaProd_eq_gamma_div {x y : ℂ} (hx : 0 < (1 + x).re) (hy : 0 < (1 + y).re)
    (hxy : 1 + x + y ≠ 0) :
    nielsenBetaProd x y =
      Complex.Gamma (1 + x) * Complex.Gamma (1 + y) / Complex.Gamma (1 + x + y) := by
  have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy
  have hadd : (1 + x) + (1 + y) = (1 + x + y) + 1 := by ring
  rw [hadd, Complex.Gamma_add_one (1 + x + y) hxy] at hbg
  have hne : Complex.Gamma (1 + x + y) ≠ 0 := by
    intro h0
    have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral hx hy
    rw [hadd, Complex.Gamma_add_one (1 + x + y) hxy, h0, mul_zero, zero_mul] at h1
    exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hx)
      (Complex.Gamma_ne_zero_of_re_pos hy) h1
  rw [nielsenBetaProd_def]
  exact eq_div_of_mul_eq hne (by linear_combination -hbg)

/-- Coefficient $D_{n, k} := (-1)^{k(n + 1)} \frac{\zeta(n)^k}{k!\,n^k}$ in the exponential product
expansion of `nielsenBetaProd`. -/
noncomputable def gammaExpansionCoeff (n k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k * (n + 1)) * riemannZeta (n : ℂ) ^ k / ((k.factorial : ℂ) * (n : ℂ) ^ k)

/-- Explicit definition of `gammaExpansionCoeff`. -/
theorem gammaExpansionCoeff_def (n k : ℕ) :
    gammaExpansionCoeff n k =
      (-1 : ℂ) ^ (k * (n + 1)) * riemannZeta (n : ℂ) ^ k /
        ((k.factorial : ℂ) * (n : ℂ) ^ k) := rfl

@[simp, grind =]
theorem gammaExpansionCoeff_zero_right (n : ℕ) : gammaExpansionCoeff n 0 = 1 := by
  simp [gammaExpansionCoeff_def]

/-- Partition weight $\prod_{(\alpha, \beta) \in \mathrm{Supp}(X)} D_{\alpha, \beta}$. -/
noncomputable def partGammaWeight {N : ℕ} (X : Nat.Partition N) : ℂ :=
  ∏ ab ∈ partSupp X, gammaExpansionCoeff ab.1 ab.2

/-- Explicit definition of `partGammaWeight`. -/
theorem partGammaWeight_def {N : ℕ} (X : Nat.Partition N) :
    partGammaWeight X = ∏ ab ∈ partSupp X, gammaExpansionCoeff ab.1 ab.2 := rfl

/-- The exponent series
$\sum_{n=2}^\infty (-1)^{n + 1} \frac{\zeta(n)}{n} ((x + y)^n - x^n - y^n)$. -/
noncomputable def nielsenExponent (x y : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ (n + 3) * riemannZeta ((n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) *
    ((x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2))

/-- Explicit definition of `nielsenExponent`. -/
theorem nielsenExponent_def (x y : ℂ) :
    nielsenExponent x y =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 3) * riemannZeta ((n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) *
        ((x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2)) := rfl

private lemma one_add_re_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + z).re := by
  have hre : -1 < z.re := by linarith [abs_le.mp (Complex.abs_re_le_norm z)]
  simp only [Complex.add_re, Complex.one_re]; linarith

private lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 :=
  fun h ↦ by have := one_add_re_pos_of_norm_lt_one hz; rw [h, Complex.zero_re] at this; linarith

/-- Termwise summability of `nielsenExponent x y` when `‖x‖ < 1`, `‖y‖ < 1`, and `‖x + y‖ < 1`. -/
theorem summable_nielsenExponent_term {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hxy : ‖x + y‖ < 1) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 3) * riemannZeta ((n + 2 : ℕ) : ℂ) /
      ((n + 2 : ℕ) : ℂ) * ((x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2))) := by
  refine (((summable_zeta_taylor_term hx).add (summable_zeta_taylor_term hy)).sub
    (summable_zeta_taylor_term hxy)).congr fun n ↦ ?_
  have hpow : (-1 : ℂ) ^ (n + 3) = -((-1 : ℂ) ^ (n + 2)) := by rw [pow_succ]; ring
  rw [hpow]; ring

/-- Exponential representation of `nielsenBetaProd` when `‖x‖ < 1`, `‖y‖ < 1`, and
`‖x + y‖ < 1`. -/
theorem nielsenBetaProd_eq_exp_nielsenExponent {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hxy : ‖x + y‖ < 1) :
    nielsenBetaProd x y = Complex.exp (nielsenExponent x y) := by
  rw [nielsenBetaProd_eq_gamma_div (one_add_re_pos_of_norm_lt_one hx)
    (one_add_re_pos_of_norm_lt_one hy)
    (by rw [add_assoc]; exact one_add_ne_zero_of_norm_lt_one hxy),
    add_assoc (1 : ℂ) x y, gamma_one_add_eq_exp_zeta_tsum hx, gamma_one_add_eq_exp_zeta_tsum hy,
    gamma_one_add_eq_exp_zeta_tsum hxy, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  have h1 := summable_zeta_taylor_term hx
  have h2 := summable_zeta_taylor_term hy
  have h3 := summable_zeta_taylor_term hxy
  rw [nielsenExponent_def, add_add_add_comm, ← h1.tsum_add h2, add_sub_add_comm,
    (by ring : -(Real.eulerMascheroniConstant : ℂ) * x +
      -(Real.eulerMascheroniConstant : ℂ) * y -
      -(Real.eulerMascheroniConstant : ℂ) * (x + y) = 0), zero_add,
    ← (h1.add h2).tsum_sub h3]
  refine tsum_congr fun n ↦ ?_
  have hpow : (-1 : ℂ) ^ (n + 3) = -((-1 : ℂ) ^ (n + 2)) := by rw [pow_succ]; ring
  rw [hpow]; ring

/-- Infinite-product factorization of `nielsenBetaProd`: for `‖x‖ < 1`, `‖y‖ < 1`, and
`‖x + y‖ < 1`,
$f(x, y) = \prod_{n=2}^\infty \left(1 + \sum_{k=1}^\infty D_{n, k} P_n(x, y)^k\right)$. -/
theorem hasProd_nielsenBetaProd {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : ‖x + y‖ < 1) :
    HasProd (fun n : ℕ ↦ 1 + ∑' k : ℕ, gammaExpansionCoeff (n + 2) (k + 1) *
        ((x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2)) ^ (k + 1))
      (nielsenBetaProd x y) := by
  rw [nielsenBetaProd_eq_exp_nielsenExponent hx hy hxy]
  have hp := (summable_nielsenExponent_term hx hy hxy).hasSum.cexp
  refine hp.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def]
  set z : ℂ := (-1 : ℂ) ^ (n + 3) * riemannZeta ((n + 2 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ) *
    ((x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2))
  have hexp : Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
    rw [congr_fun Complex.exp_eq_exp_ℂ z, congr_fun NormedSpace.exp_eq_tsum_div z]
  rw [hexp, (NormedSpace.expSeries_div_summable z).tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  congr 1
  refine (tsum_congr fun k ↦ ?_).symm
  rw [gammaExpansionCoeff_def]
  have hsign : (-1 : ℂ) ^ ((k + 1) * (n + 2 + 1)) = ((-1 : ℂ) ^ (n + 3)) ^ (k + 1) := by
    rw [← pow_mul, mul_comm (k + 1) (n + 3), show n + 2 + 1 = n + 3 by omega]
  have hn0 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hk0 : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [z]
  rw [mul_pow, div_pow, mul_pow, hsign]
  push_cast
  field_simp [hn0, hk0]

end BetaGammaRelation

section BetaIntegralExpansion

private lemma image_exp_neg_Ioi_rel : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
    fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
      by rw [neg_neg, Real.exp_log h0]⟩⟩

private lemma hasDerivWithinAt_exp_neg_Ioi_rel : ∀ u ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt

private lemma image_one_sub_Ioo_rel : (fun t : ℝ ↦ 1 - t) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext y; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨x, ⟨h0, h1⟩, hy⟩ ↦ hy ▸ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma hasDerivWithinAt_one_sub_Ioo_rel : ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Ioo 0 1) x :=
  fun x _ ↦ (((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt

private lemma continuousOn_log_Ioo : ContinuousOn Real.log (Ioo 0 1) :=
  Real.continuousOn_log.mono fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne'

private lemma continuousOn_log_one_sub_Ioo :
    ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Ioo 0 1) :=
  Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
    fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.2]

private lemma continuousOn_rpow_mul_log_pow (p q : ℝ) (a b : ℕ) :
    ContinuousOn (fun t : ℝ ↦ t ^ p * (1 - t) ^ q * |Real.log t| ^ a * |Real.log (1 - t)| ^ b)
      (Ioo 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ t ^ p) (Ioo 0 1) :=
    ContinuousOn.rpow_const continuousOn_id fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne'
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ q) (Ioo 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (by linarith [ht.2])
  exact ((h1.mul h2).mul (continuousOn_log_Ioo.abs.pow a)).mul
    (continuousOn_log_one_sub_Ioo.abs.pow b)

private lemma continuousOn_cpow_mul_log_pow (x₀ y₀ : ℂ) (a b : ℕ) :
    ContinuousOn (fun t : ℝ ↦
      (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ a * (Real.log (1 - t) : ℂ) ^ b)
      (Ioo 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ x₀) (Ioo 0 1) :=
    ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
      fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ Complex.ofReal_mem_slitPlane.mpr ht.1
  have h2 : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ)) ^ y₀) (Ioo 0 1) := by
    refine ContinuousOn.cpow (continuousOn_const.sub Complex.continuous_ofReal.continuousOn)
      continuousOn_const fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.2])
  have h3 : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ) ^ a) (Ioo 0 1) :=
    (Complex.continuous_ofReal.continuousOn.comp continuousOn_log_Ioo (fun _ _ ↦ mem_univ _)).pow a
  have h4 : ContinuousOn (fun t : ℝ ↦ (Real.log (1 - t) : ℂ) ^ b) (Ioo 0 1) :=
    (Complex.continuous_ofReal.continuousOn.comp continuousOn_log_one_sub_Ioo
      (fun _ _ ↦ mem_univ _)).pow b
  exact ((h1.mul h2).mul h3).mul h4

private lemma integrableOn_rpow_neg_mul_abs_log_pow {r : ℝ} (hr : r < 1) (a : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-r) * |Real.log t| ^ a) (Ioo 0 1) := by
  rw [← image_exp_neg_Ioi_rel,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi_rel (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h))]
  have hGamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ a) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (a : ℝ) + 1) (by positivity)
  have h1r : 0 < 1 - r := by linarith
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ a) 0 h1r).mpr (by simpa only [mul_zero] using hGamma)
  refine IntegrableOn.congr_fun (hcomp.const_mul (((1 - r) ^ a)⁻¹)) (fun u hu ↦ ?_)
    measurableSet_Ioi
  have hu0 : 0 < u := mem_Ioi.mp hu
  simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-u)), Real.log_exp, abs_of_pos hu0]
  rw [Real.rpow_def_of_pos (Real.exp_pos (-u)), Real.log_exp, mul_pow,
    ← mul_assoc, mul_comm (((1 - r) ^ a)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero a h1r.ne'), ← mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integrableOn_rpow_neg_mul_rpow_neg_mul_log_pow {p q : ℝ} (hp : p < 1) (hq : q < 1)
    (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-p) * (1 - t) ^ (-q) * |Real.log t| ^ a *
      |Real.log (1 - t)| ^ b) (Ioo 0 1) := by
  have hleft : IntegrableOn (fun t : ℝ ↦ t ^ (-p) * |Real.log t| ^ a) (Ioo 0 1) :=
    integrableOn_rpow_neg_mul_abs_log_pow hp a
  have hright : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-q) * |Real.log (1 - t)| ^ b) (Ioo 0 1) := by
    have h0 := integrableOn_rpow_neg_mul_abs_log_pow hq b
    rw [← image_one_sub_Ioo_rel, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hasDerivWithinAt_one_sub_Ioo_rel (fun _ _ _ _ h ↦ by linarith)] at h0
    exact h0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioo
  let C₁ : ℝ := (2 : ℝ) ^ max q 0 * (Real.log 2) ^ b
  let C₂ : ℝ := (2 : ℝ) ^ max p 0 * (Real.log 2) ^ a
  have hbound : IntegrableOn (fun t : ℝ ↦
      C₁ * (t ^ (-p) * |Real.log t| ^ a) +
        C₂ * ((1 - t) ^ (-q) * |Real.log (1 - t)| ^ b)) (Ioo 0 1) :=
    (hleft.const_mul C₁).fun_add (hright.const_mul C₂)
  refine hbound.mono' ((continuousOn_rpow_mul_log_pow (-p) (-q) a b).aestronglyMeasurable
    measurableSet_Ioo) (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := by linarith [ht.2]
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2.le
  have hlog1t : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t0.le (by linarith [ht.1])
  rw [Real.norm_of_nonneg (by positivity)]
  rcases le_total t (1 / 2) with ht12 | ht12
  · have h1t_ge : 1 / 2 ≤ 1 - t := by linarith
    have h1t_pow : (1 - t) ^ (-q) ≤ (2 : ℝ) ^ max q 0 := by
      have h1 : (1 - t) ^ (-q) ≤ (1 - t) ^ (-max q 0) :=
        Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith [ht.1]) (by linarith [le_max_left q 0])
      have h2 : (1 - t) ^ (-max q 0) ≤ (1 / 2 : ℝ) ^ (-max q 0) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1t_ge (by linarith [le_max_right q 0])
      have hhalf : (1 / 2 : ℝ) ^ (-max q 0) = (2 : ℝ) ^ max q 0 := by
        rw [one_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
      exact h1.trans (h2.trans_eq hhalf)
    have hlog1t_le : |Real.log (1 - t)| ≤ Real.log 2 := by
      rw [abs_of_nonpos hlog1t]
      have h := Real.log_le_log (by norm_num) h1t_ge
      rw [one_div, Real.log_inv] at h; linarith
    have hmul : t ^ (-p) * (1 - t) ^ (-q) * |Real.log t| ^ a * |Real.log (1 - t)| ^ b ≤
        C₁ * (t ^ (-p) * |Real.log t| ^ a) := by
      calc t ^ (-p) * (1 - t) ^ (-q) * |Real.log t| ^ a * |Real.log (1 - t)| ^ b
          = ((1 - t) ^ (-q) * |Real.log (1 - t)| ^ b) * (t ^ (-p) * |Real.log t| ^ a) := by ring
        _ ≤ C₁ * (t ^ (-p) * |Real.log t| ^ a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1t_pow
              (pow_le_pow_left₀ (abs_nonneg _) hlog1t_le b) (pow_nonneg (abs_nonneg _) _)
              (by positivity)) (by positivity)
    exact hmul.trans (le_add_of_nonneg_right (by positivity))
  · have ht_pow : t ^ (-p) ≤ (2 : ℝ) ^ max p 0 := by
      have h1 : t ^ (-p) ≤ t ^ (-max p 0) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (by linarith [le_max_left p 0])
      have h2 : t ^ (-max p 0) ≤ (1 / 2 : ℝ) ^ (-max p 0) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) ht12 (by linarith [le_max_right p 0])
      have hhalf : (1 / 2 : ℝ) ^ (-max p 0) = (2 : ℝ) ^ max p 0 := by
        rw [one_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
      exact h1.trans (h2.trans_eq hhalf)
    have hlogt_le : |Real.log t| ≤ Real.log 2 := by
      rw [abs_of_nonpos hlogt]
      have h := Real.log_le_log (by norm_num) ht12
      rw [one_div, Real.log_inv] at h; linarith
    have hmul : t ^ (-p) * (1 - t) ^ (-q) * |Real.log t| ^ a * |Real.log (1 - t)| ^ b ≤
        C₂ * ((1 - t) ^ (-q) * |Real.log (1 - t)| ^ b) := by
      calc t ^ (-p) * (1 - t) ^ (-q) * |Real.log t| ^ a * |Real.log (1 - t)| ^ b
          = (t ^ (-p) * |Real.log t| ^ a) * ((1 - t) ^ (-q) * |Real.log (1 - t)| ^ b) := by ring
        _ ≤ C₂ * ((1 - t) ^ (-q) * |Real.log (1 - t)| ^ b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul ht_pow
              (pow_le_pow_left₀ (abs_nonneg _) hlogt_le a) (pow_nonneg (abs_nonneg _) _)
              (by positivity)) (by positivity)
    exact hmul.trans (le_add_of_nonneg_left (by positivity))

private lemma integrableOn_cpow_mul_log_pow {x₀ y₀ : ℂ} (hx : ‖x₀‖ < 1) (hy : ‖y₀‖ < 1)
    (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ a * (Real.log (1 - t) : ℂ) ^ b)
      (Ioo 0 1) := by
  refine (integrableOn_rpow_neg_mul_rpow_neg_mul_log_pow hx hy a b).mono'
    ((continuousOn_cpow_mul_log_pow x₀ y₀ a b).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have ht0 : 0 < t := ht.1
  have h1t0 : 0 < 1 - t := by linarith [ht.2]
  have hxre : -‖x₀‖ ≤ x₀.re := by linarith [abs_le.mp (Complex.abs_re_le_norm x₀)]
  have hyre : -‖y₀‖ ≤ y₀.re := by linarith [abs_le.mp (Complex.abs_re_le_norm y₀)]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos h1t0]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le hxre)
    (Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith [ht.1]) hyre)
    (Real.rpow_nonneg h1t0.le _) (Real.rpow_nonneg ht0.le _)) (by positivity)) (by positivity)

private lemma aestronglyMeasurable_F_cpow_log (x₀ y₀ u v w : ℂ) (b N : ℕ) :
    AEStronglyMeasurable (fun t : ℝ ↦
      (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
        ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
          w ^ N)) (volume.restrict (Ioo 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  have hbase : ContinuousOn (fun t : ℝ ↦
      (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b) (Ioo 0 1) :=
    (continuousOn_cpow_mul_log_pow x₀ y₀ 0 b).congr fun t _ ↦ by simp
  have hlogt : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ)) (Ioo 0 1) :=
    Complex.continuous_ofReal.continuousOn.comp continuousOn_log_Ioo (fun _ _ ↦ mem_univ _)
  have hlog1t : ContinuousOn (fun t : ℝ ↦ (Real.log (1 - t) : ℂ)) (Ioo 0 1) :=
    Complex.continuous_ofReal.continuousOn.comp continuousOn_log_one_sub_Ioo
      (fun _ _ ↦ mem_univ _)
  have hpoly : ContinuousOn (fun t : ℝ ↦
      (u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) * w ^ N)
      (Ioo 0 1) :=
    (((continuousOn_const.mul hlogt).add (continuousOn_const.mul hlog1t)).pow N).div_const _ |>.mul
      continuousOn_const
  exact hbase.mul hpoly

private lemma summable_integral_norm_cpow_log {x₀ y₀ u v : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hru : ‖x₀‖ + r * ‖u‖ < 1) (hrv : ‖y₀‖ + r * ‖v‖ < 1) (b : ℕ) :
    Summable fun N : ℕ ↦
      ∫ t in Ioo (0 : ℝ) 1,
        ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
          ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            (r : ℂ) ^ N)‖ := by
  let g : ℕ → ℝ → ℝ := fun N t ↦
    t ^ (-‖x₀‖) * (1 - t) ^ (-‖y₀‖) * |Real.log (1 - t)| ^ b *
      ((r * (‖u‖ * (-Real.log t) + ‖v‖ * (-Real.log (1 - t)))) ^ N / (N.factorial : ℝ))
  have hdom_int : IntegrableOn (fun t : ℝ ↦
      t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) * |Real.log t| ^ 0 *
        |Real.log (1 - t)| ^ b) (Ioo 0 1) :=
    integrableOn_rpow_neg_mul_rpow_neg_mul_log_pow hru hrv 0 b
  have hterm_le : ∀ N : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
        ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
          (r : ℂ) ^ N)‖ ≤ g N t := by
    intro N t ht
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := by linarith [ht.2]
    have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2.le
    have hlog1t : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t0.le (by linarith [ht.1])
    have hxre : -‖x₀‖ ≤ x₀.re := by linarith [abs_le.mp (Complex.abs_re_le_norm x₀)]
    have hyre : -‖y₀‖ ≤ y₀.re := by linarith [abs_le.mp (Complex.abs_re_le_norm y₀)]
    have hnorm_pref :
        ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b‖ ≤
          t ^ (-‖x₀‖) * (1 - t) ^ (-‖y₀‖) * |Real.log (1 - t)| ^ b := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h1t0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le hxre)
        (Real.rpow_le_rpow_of_exponent_ge h1t0 (by linarith [ht.1]) hyre)
        (Real.rpow_nonneg h1t0.le _) (Real.rpow_nonneg ht0.le _)) (by positivity)
    have hnorm_sum :
        ‖u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)‖ ≤
          ‖u‖ * (-Real.log t) + ‖v‖ * (-Real.log (1 - t)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlogt]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlog1t]
    have hnorm_pow :
        ‖(u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            (r : ℂ) ^ N‖ ≤
          (r * (‖u‖ * (-Real.log t) + ‖v‖ * (-Real.log (1 - t)))) ^ N / (N.factorial : ℝ) := by
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr0, div_mul_eq_mul_div, ← mul_pow, mul_comm _ r]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hnorm_sum hr0) N) (Nat.cast_nonneg _)
    rw [norm_mul]
    exact mul_le_mul hnorm_pref hnorm_pow (norm_nonneg _) (by positivity)
  have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) (volume.restrict (Ioo 0 1)) := fun N ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hbase : ContinuousOn (fun t : ℝ ↦
        t ^ (-‖x₀‖) * (1 - t) ^ (-‖y₀‖) * |Real.log (1 - t)| ^ b) (Ioo 0 1) :=
      (continuousOn_rpow_mul_log_pow (-‖x₀‖) (-‖y₀‖) 0 b).congr fun t _ ↦ by simp
    have hpoly : ContinuousOn (fun t : ℝ ↦
        (r * (‖u‖ * (-Real.log t) + ‖v‖ * (-Real.log (1 - t)))) ^ N / (N.factorial : ℝ))
        (Ioo 0 1) :=
      ((ContinuousOn.const_mul ((continuousOn_const.mul continuousOn_log_Ioo.neg).add
        (continuousOn_const.mul continuousOn_log_one_sub_Ioo.neg)) r).pow N).div_const _
    exact hbase.mul hpoly
  have hsum_g : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∑' N : ℕ, ‖g N t‖ₑ = ENNReal.ofReal
        (t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) * |Real.log t| ^ 0 *
          |Real.log (1 - t)| ^ b) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := by linarith [ht.2]
    have hlogt : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2.le)
    have hlog1t : 0 ≤ -Real.log (1 - t) :=
      neg_nonneg.mpr (Real.log_nonpos h1t0.le (by linarith [ht.1]))
    have hg_nn : ∀ N : ℕ, 0 ≤ g N t := fun N ↦ by dsimp only [g]; positivity
    let z : ℝ := r * (‖u‖ * (-Real.log t) + ‖v‖ * (-Real.log (1 - t)))
    have hexp_sum : Summable (fun N : ℕ ↦ z ^ N / (N.factorial : ℝ)) :=
      NormedSpace.expSeries_div_summable z
    have hsum_real : (∑' N : ℕ, g N t) =
        t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) * |Real.log t| ^ 0 *
          |Real.log (1 - t)| ^ b := by
      dsimp only [g]
      rw [tsum_mul_left, ← congr_fun NormedSpace.exp_eq_tsum_div z,
        ← congr_fun Real.exp_eq_exp_ℝ z]
      have harg : z = -(r * ‖u‖) * Real.log t + -(r * ‖v‖) * Real.log (1 - t) := by
        dsimp only [z]; ring
      rw [harg, Real.exp_add, mul_comm (-(r * ‖u‖)), mul_comm (-(r * ‖v‖)),
        ← Real.rpow_def_of_pos ht0, ← Real.rpow_def_of_pos h1t0, pow_zero, mul_one]
      have hx_add : t ^ (-‖x₀‖) * t ^ (-(r * ‖u‖)) = t ^ (-(‖x₀‖ + r * ‖u‖)) := by
        rw [← Real.rpow_add ht0]; ring_nf
      have hy_add : (1 - t) ^ (-‖y₀‖) * (1 - t) ^ (-(r * ‖v‖)) =
          (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) := by
        rw [← Real.rpow_add h1t0]; ring_nf
      calc t ^ (-‖x₀‖) * (1 - t) ^ (-‖y₀‖) * |Real.log (1 - t)| ^ b *
            (t ^ (-(r * ‖u‖)) * (1 - t) ^ (-(r * ‖v‖)))
          = (t ^ (-‖x₀‖) * t ^ (-(r * ‖u‖))) * ((1 - t) ^ (-‖y₀‖) * (1 - t) ^ (-(r * ‖v‖))) *
              |Real.log (1 - t)| ^ b := by ring
        _ = t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) *
              |Real.log (1 - t)| ^ b := by rw [hx_add, hy_add]
    rw [← hsum_real, ENNReal.ofReal_tsum_of_nonneg hg_nn (hexp_sum.mul_left _)]
    refine tsum_congr fun N ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn N)]
  have hlint : ∑' N : ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ‖g N t‖ₑ < ⊤ := by
    rw [← lintegral_tsum (fun N ↦ (hg_meas N).eNorm)]
    have hcongr : (fun t : ℝ ↦ ∑' N : ℕ, ‖g N t‖ₑ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) *
          |Real.log t| ^ 0 * |Real.log (1 - t)| ^ b) :=
      ae_restrict_of_forall_mem measurableSet_Ioo hsum_g
    rw [lintegral_congr_ae hcongr]
    have hdom' : ∫⁻ t in Ioo (0 : ℝ) 1, ‖t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) *
        |Real.log t| ^ 0 * |Real.log (1 - t)| ^ b‖ₑ < ⊤ := hdom_int.2
    refine lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun t ht ↦ ?_)) hdom'
    have hnn : 0 ≤ t ^ (-(‖x₀‖ + r * ‖u‖)) * (1 - t) ^ (-(‖y₀‖ + r * ‖v‖)) *
        |Real.log t| ^ 0 * |Real.log (1 - t)| ^ b := by
      have ht0 := ht.1; have h1t0 : 0 < 1 - t := by linarith [ht.2]
      positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  have hg_int : ∀ N : ℕ, IntegrableOn (g N) (Ioo 0 1) := fun N ↦
    ⟨hg_meas N, (le_tsum (fun M ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ‖g M t‖ₑ) N).trans_lt hlint⟩
  have hg_summable : Summable fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, g N t := by
    have hg_int_nn : ∀ N : ℕ, 0 ≤ ∫ t in Ioo (0 : ℝ) 1, g N t := fun N ↦
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have h1t0 : 0 < 1 - t := by linarith [ht.2]
        have hlt : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2.le)
        have hl1t : 0 ≤ -Real.log (1 - t) :=
          neg_nonneg.mpr (Real.log_nonpos h1t0.le (by linarith [ht.1]))
        dsimp only [g]; positivity
    let I_nn : ℕ → NNReal := fun N ↦ ⟨∫ t in Ioo (0 : ℝ) 1, g N t, hg_int_nn N⟩
    have hI_sum : Summable I_nn := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      have hconv : (∑' N : ℕ, (I_nn N : ℝ≥0∞)) =
          ∑' N : ℕ, ∫⁻ t in Ioo (0 : ℝ) 1, ‖g N t‖ₑ := by
        refine tsum_congr fun N ↦ ?_
        have hnorm_eq : (∫ t in Ioo (0 : ℝ) 1, ‖g N t‖) = ∫ t in Ioo (0 : ℝ) 1, g N t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            have ht0 : 0 < t := ht.1
            have h1t0 : 0 < 1 - t := by linarith [ht.2]
            have hlt : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2.le)
            have hl1t : 0 ≤ -Real.log (1 - t) :=
              neg_nonneg.mpr (Real.log_nonpos h1t0.le (by linarith [ht.1]))
            exact Real.norm_of_nonneg (by dsimp only [g]; positivity)
        rw [show (I_nn N : ℝ≥0∞) = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, g N t) from
          (ENNReal.ofReal_eq_coe_nnreal (hg_int_nn N)).symm, ← hnorm_eq,
          ofReal_integral_norm_eq_lintegral_eNorm (hg_int N)]
      rw [hconv]; exact hlint.ne
    exact NNReal.summable_coe.mpr hI_sum
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun N ↦ ?_) hg_summable
  have hmeas_N := (aestronglyMeasurable_F_cpow_log x₀ y₀ u v (r : ℂ) b N).norm
  exact integral_mono_ae ((hg_int N).mono' hmeas_N (ae_restrict_of_forall_mem measurableSet_Ioo
    fun t ht ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hterm_le N t ht))
    (hg_int N) (ae_restrict_of_forall_mem measurableSet_Ioo (hterm_le N))

private lemma integral_F_cpow_log_eq {x₀ y₀ u v : ℂ} (hx : ‖x₀‖ < 1) (hy : ‖y₀‖ < 1)
    (b N : ℕ) (w : ℂ) :
    (∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
          ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            w ^ N)) =
      (∑ k ∈ Finset.range (N + 1),
        (∫ t in Ioo (0 : ℝ) 1,
          (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
            (Real.log (1 - t) : ℂ) ^ (k + b)) /
          (((N - k).factorial : ℂ) * (k.factorial : ℂ)) * u ^ (N - k) * v ^ k) * w ^ N := by
  have hint : ∀ k ∈ Finset.range (N + 1),
      IntegrableOn (fun t : ℝ ↦
        ((N.choose k : ℂ) / (N.factorial : ℂ) * u ^ (N - k) * v ^ k * w ^ N) *
          ((t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
            (Real.log (1 - t) : ℂ) ^ (k + b))) (Ioo 0 1) :=
    fun k _ ↦ (integrableOn_cpow_mul_log_pow hx hy (N - k) (k + b)).const_mul _
  have hcongr : EqOn
      (fun t : ℝ ↦
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
          ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            w ^ N))
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        ((N.choose k : ℂ) / (N.factorial : ℂ) * u ^ (N - k) * v ^ k * w ^ N) *
          ((t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
            (Real.log (1 - t) : ℂ) ^ (k + b))) (Ioo 0 1) := by
    intro t _; dsimp only
    rw [add_comm (u * (Real.log t : ℂ)), add_pow, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, pow_add]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_finsetSum _ (fun k hk ↦ hint k hk), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul]
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : (N.choose k : ℂ) * (((N - k).factorial : ℂ) * (k.factorial : ℂ)) =
      (N.factorial : ℂ) := by
    calc (N.choose k : ℂ) * (((N - k).factorial : ℂ) * (k.factorial : ℂ))
        = ((N.choose k * k.factorial * (N - k).factorial : ℕ) : ℂ) := by push_cast; ring
      _ = (N.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
  have hN0 : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden0 : ((N - k).factorial : ℂ) * (k.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [show (N.choose k : ℂ) / (N.factorial : ℂ) =
      1 / (((N - k).factorial : ℂ) * (k.factorial : ℂ)) from
    (div_eq_div_iff hN0 hden0).mpr (by rw [one_mul, hcast])]
  ring

private lemma hasFPowerSeriesOnBall_integral_cpow_log {x₀ y₀ u v : ℂ} {r : ℝ} (hr0 : 0 < r)
    (hru : ‖x₀‖ + r * ‖u‖ < 1) (hrv : ‖y₀‖ + r * ‖v‖ < 1) (b : ℕ) :
    HasFPowerSeriesOnBall
      (fun w : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (x₀ + w * u) * (1 - (t : ℂ)) ^ (y₀ + w * v) * (Real.log (1 - t) : ℂ) ^ b)
      (FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
              (Real.log (1 - t) : ℂ) ^ (k + b)) /
            (((N - k).factorial : ℂ) * (k.factorial : ℂ)) * u ^ (N - k) * v ^ k)
      0 (ENNReal.ofReal r) := by
  let c : ℕ → ℂ := fun N ↦
    ∑ k ∈ Finset.range (N + 1),
      (∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
          (Real.log (1 - t) : ℂ) ^ (k + b)) /
        (((N - k).factorial : ℂ) * (k.factorial : ℂ)) * u ^ (N - k) * v ^ k
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hx0 : ‖x₀‖ < 1 := by
    have : 0 ≤ r * ‖u‖ := mul_nonneg hr0.le (norm_nonneg u)
    linarith
  have hy0 : ‖y₀‖ < 1 := by
    have : 0 ≤ r * ‖v‖ := mul_nonneg hr0.le (norm_nonneg v)
    linarith
  have hF_norm_sum : ∀ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ ≤ r),
      Summable fun N : ℕ ↦
        ∫ t in Ioo (0 : ℝ) 1,
          ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
            ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
              (ρ : ℂ) ^ N)‖ := fun hρ0 hρr ↦
    summable_integral_norm_cpow_log hρ0
      (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hρr (norm_nonneg u)) _) hru)
      (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right hρr (norm_nonneg v)) _) hrv) b
  have hF_int : ∀ (w : ℂ) (N : ℕ),
      IntegrableOn (fun t : ℝ ↦
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
          ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            w ^ N)) (Ioo 0 1) := by
    intro w N
    have hfin_sum : IntegrableOn (fun t : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        ((N.choose k : ℂ) / (N.factorial : ℂ) * u ^ (N - k) * v ^ k * w ^ N) *
          ((t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log t : ℂ) ^ (N - k) *
            (Real.log (1 - t) : ℂ) ^ (k + b))) (Ioo 0 1) :=
      integrable_finsetSum _ fun k _ ↦
        (integrableOn_cpow_mul_log_pow hx0 hy0 (N - k) (k + b)).const_mul _
    refine hfin_sum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [add_comm (u * (Real.log t : ℂ)), add_pow, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, pow_add]; ring
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρr : (ρ : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hρ)
    refine FormalMultilinearSeries.le_radius_of_summable_norm p ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_)
      (hF_norm_sum ρ.2 hρr.le)
    rw [FormalMultilinearSeries.ofScalars_norm]
    have heq : c N * ((ρ : ℝ) : ℂ) ^ N = ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
          ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
            ((ρ : ℝ) : ℂ) ^ N) :=
      (integral_F_cpow_log_eq hx0 hy0 b N ((ρ : ℝ) : ℂ)).symm
    calc ‖c N‖ * (ρ : ℝ) ^ N
        = ‖c N * ((ρ : ℝ) : ℂ) ^ N‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (NNReal.coe_nonneg ρ)]
      _ = ‖∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
              ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
                ((ρ : ℝ) : ℂ) ^ N)‖ := by rw [heq]
      _ ≤ ∫ t in Ioo (0 : ℝ) 1,
            ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
              ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
                ((ρ : ℝ) : ℂ) ^ N)‖ := norm_integral_le_integral_norm _
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr0, fun {y} hy ↦ ?_⟩
  have hyr : ‖y‖ < r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mp hy
  have hsum_F_norm : Summable fun N : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1,
      ‖(t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
        ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
          y ^ N)‖ := by
    refine (hF_norm_sum (norm_nonneg y) hyr.le).congr fun N ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, norm_norm]
  have hhas := hasSum_integral_of_summable_integral_norm (hF_int y) hsum_F_norm
  have hcongr_rhs : (fun t : ℝ ↦ ∑' N : ℕ,
      (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
        ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
          y ^ N)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t : ℝ ↦ (t : ℂ) ^ (x₀ + y * u) * (1 - (t : ℂ)) ^ (y₀ + y * v) *
        (Real.log (1 - t) : ℂ) ^ b := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    dsimp only
    have ht0 : 0 < t := ht.1
    have h1t0 : 0 < 1 - t := by linarith [ht.2]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1tC : 1 - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr h1t0.ne'
    have hlogt : (Real.log t : ℂ) = Complex.log (t : ℂ) := Complex.ofReal_log ht0.le
    have hlog1t : (Real.log (1 - t) : ℂ) = Complex.log (1 - (t : ℂ)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1t0.le]
    let z : ℂ := y * (u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ))
    have hexp : Complex.exp z = ∑' N : ℕ, z ^ N / (N.factorial : ℂ) := by
      rw [congr_fun Complex.exp_eq_exp_ℂ z, congr_fun NormedSpace.exp_eq_tsum_div z]
    have hrew : (∑' N : ℕ, (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b *
        ((u * (Real.log t : ℂ) + v * (Real.log (1 - t) : ℂ)) ^ N / (N.factorial : ℂ) *
          y ^ N)) =
        (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b * Complex.exp z := by
      rw [tsum_mul_left, hexp]
      congr 1
      refine tsum_congr fun N ↦ ?_
      dsimp only [z]; rw [mul_pow]; ring
    have hpow_u : (t : ℂ) ^ (y * u) = Complex.exp ((Real.log t : ℂ) * (y * u)) := by
      rw [Complex.cpow_def_of_ne_zero htC, ← hlogt]
    have hpow_v : (1 - (t : ℂ)) ^ (y * v) = Complex.exp ((Real.log (1 - t) : ℂ) * (y * v)) := by
      rw [Complex.cpow_def_of_ne_zero h1tC, ← hlog1t]
    rw [hrew, Complex.cpow_add x₀ (y * u) htC, Complex.cpow_add y₀ (y * v) h1tC, hpow_u, hpow_v]
    have hadd_exp : Complex.exp (Real.log t * (y * u)) *
        Complex.exp (Real.log (1 - t) * (y * v)) = Complex.exp z := by
      rw [← Complex.exp_add]; congr 1; dsimp only [z]; ring
    calc (t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀ * (Real.log (1 - t) : ℂ) ^ b * Complex.exp z
        = ((t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀) * Complex.exp z *
            (Real.log (1 - t) : ℂ) ^ b := by ring
      _ = ((t : ℂ) ^ x₀ * (1 - (t : ℂ)) ^ y₀) *
            (Complex.exp (Real.log t * (y * u)) * Complex.exp (Real.log (1 - t) * (y * v))) *
            (Real.log (1 - t) : ℂ) ^ b := by rw [hadd_exp]
      _ = (t : ℂ) ^ x₀ * Complex.exp (Real.log t * (y * u)) *
            ((1 - (t : ℂ)) ^ y₀ * Complex.exp (Real.log (1 - t) * (y * v))) *
            (Real.log (1 - t) : ℂ) ^ b := by ring
  rw [integral_congr_ae hcongr_rhs] at hhas
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    ← integral_F_cpow_log_eq hx0 hy0 b _ y] using hhas

private lemma betaIntegral_one_add_eq_setIntegral (x y : ℂ) :
    Complex.betaIntegral (1 + x) (1 + y) =
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (1 - (t : ℂ)) ^ y := by
  rw [Complex.betaIntegral, add_sub_cancel_left, add_sub_cancel_left,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Ray-wise power series expansion of $w \mapsto B(1 + w u, 1 + w v)$ around $w = 0$. -/
theorem hasFPowerSeriesOnBall_betaIntegral_ray (u v : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hru : r * ‖u‖ < 1) (hrv : r * ‖v‖ < 1) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ Complex.betaIntegral (1 + w * u) (1 + w * v))
      (FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (lzIntegral (N - k) k : ℂ) / (((N - k).factorial : ℂ) * (k.factorial : ℂ)) *
            u ^ (N - k) * v ^ k)
      0 (ENNReal.ofReal r) := by
  have hbase := hasFPowerSeriesOnBall_integral_cpow_log (x₀ := 0) (y₀ := 0) (u := u) (v := v)
    hr0 (by simpa using hru) (by simpa using hrv) 0
  have hp :
      (FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (0 : ℂ) * (1 - (t : ℂ)) ^ (0 : ℂ) * (Real.log t : ℂ) ^ (N - k) *
              (Real.log (1 - t) : ℂ) ^ (k + 0)) /
            (((N - k).factorial : ℂ) * (k.factorial : ℂ)) * u ^ (N - k) * v ^ k) =
        FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
          ∑ k ∈ Finset.range (N + 1),
            (lzIntegral (N - k) k : ℂ) / (((N - k).factorial : ℂ) * (k.factorial : ℂ)) *
              u ^ (N - k) * v ^ k := by
    congr 1; ext N
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 3
    rw [lzIntegral_def]
    trans (∫ t in Ioo (0 : ℝ) 1, ((Real.log t ^ (N - k) * Real.log (1 - t) ^ k : ℝ) : ℂ))
    · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      simp [Complex.cpow_zero]
    · exact integral_ofReal
  rw [← hp]
  refine hbase.congr fun w _ ↦ ?_
  simp only [zero_add, pow_zero, mul_one, betaIntegral_one_add_eq_setIntegral]

end BetaIntegralExpansion

section LemmaOne

private lemma hasFPowerSeriesOnBall_betaIntegral_snd {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    HasFPowerSeriesOnBall (fun y : ℂ ↦ Complex.betaIntegral (1 + x) (1 + y))
      (FormalMultilinearSeries.ofScalars ℂ fun b : ℕ ↦
        ((b.factorial : ℂ))⁻¹ *
          ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b)
      0 (ENNReal.ofReal (1 / 2)) := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hbase := hasFPowerSeriesOnBall_integral_cpow_log (x₀ := x) (y₀ := 0) (u := 0) (v := 1)
    hr0 (by simpa only [norm_zero, mul_zero, add_zero] using hx.trans (by norm_num)) (by norm_num) 0
  have hp :
      (FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ x * (1 - (t : ℂ)) ^ (0 : ℂ) * (Real.log t : ℂ) ^ (N - k) *
              (Real.log (1 - t) : ℂ) ^ (k + 0)) /
            (((N - k).factorial : ℂ) * (k.factorial : ℂ)) *
            (0 : ℂ) ^ (N - k) * (1 : ℂ) ^ k) =
        FormalMultilinearSeries.ofScalars ℂ fun b : ℕ ↦
          ((b.factorial : ℂ))⁻¹ *
            ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b := by
    congr 1; ext N
    simp only [one_pow, mul_one]
    rw [Finset.sum_eq_single N]
    · simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, add_zero,
        Complex.cpow_zero, mul_one, inv_mul_eq_div]
    · intro k hk hne
      have hkN : k < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
      rw [zero_pow (Nat.sub_ne_zero_of_lt hkN), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  rw [← hp]
  refine hbase.congr fun y _ ↦ ?_
  simp only [mul_zero, add_zero, zero_add, mul_one, pow_zero, betaIntegral_one_add_eq_setIntegral]

private lemma hasFPowerSeriesOnBall_integral_cpow_mul_log_pow (b : ℕ) :
    HasFPowerSeriesOnBall
      (fun x : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b)
      (FormalMultilinearSeries.ofScalars ℂ fun a : ℕ ↦
        ((a.factorial : ℂ))⁻¹ * (lzIntegral a b : ℂ))
      0 (ENNReal.ofReal (1 / 2)) := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hbase := hasFPowerSeriesOnBall_integral_cpow_log (x₀ := 0) (y₀ := 0) (u := 1) (v := 0)
    hr0 (by norm_num) (by norm_num) b
  have hp :
      (FormalMultilinearSeries.ofScalars ℂ fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1),
          (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ (0 : ℂ) * (1 - (t : ℂ)) ^ (0 : ℂ) * (Real.log t : ℂ) ^ (N - k) *
              (Real.log (1 - t) : ℂ) ^ (k + b)) /
            (((N - k).factorial : ℂ) * (k.factorial : ℂ)) *
            (1 : ℂ) ^ (N - k) * (0 : ℂ) ^ k) =
        FormalMultilinearSeries.ofScalars ℂ fun a : ℕ ↦
          ((a.factorial : ℂ))⁻¹ * (lzIntegral a b : ℂ) := by
    congr 1; ext N
    simp only [one_pow, mul_one]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_zero,
        Complex.cpow_zero, one_mul, inv_mul_eq_div]
      rw [lzIntegral_def]
      congr 1
      trans (∫ t in Ioo (0 : ℝ) 1, ((Real.log t ^ N * Real.log (1 - t) ^ b : ℝ) : ℂ))
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        push_cast; ring
      · exact integral_ofReal
    · intro k _ hk0; rw [zero_pow hk0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  rw [← hp]
  refine hbase.congr fun x _ ↦ ?_
  simp only [zero_add, mul_one, mul_zero, Complex.cpow_zero]

private lemma iteratedDeriv_ofScalars_zero {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  have h := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := 0) (by simpa using hf.r_pos) n
  rw [h, tsum_eq_single n]
  · simp [Nat.descFactorial_self]
  · intro k hk
    rcases hk.lt_or_gt with hklt | hkgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hklt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hkgt)]

private lemma iteratedDeriv_betaIntegral_snd {x : ℂ} (hx : ‖x‖ < 1 / 2) (b : ℕ) :
    iteratedDeriv b (fun y : ℂ ↦ Complex.betaIntegral (1 + x) (1 + y)) 0 =
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b := by
  rw [iteratedDeriv_ofScalars_zero (hasFPowerSeriesOnBall_betaIntegral_snd hx)]
  have hb0 : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  field_simp [hb0]

/-- Differentiation under the Beta integral at $(0, 0)$: for all $a, b \in \mathbb{N}$,
$$\left.\frac{\partial^{a+b}}{\partial x^a \partial y^b}\right|_{(0, 0)} B(1 + x, 1 + y)
  = lz(a, b).$$ -/
theorem iteratedDeriv_betaIntegral_eq_lzIntegral (a b : ℕ) :
    iteratedDeriv a (fun x : ℂ ↦
      iteratedDeriv b (fun y : ℂ ↦ Complex.betaIntegral (1 + x) (1 + y)) 0) 0 =
      (lzIntegral a b : ℂ) := by
  have heq : (fun x : ℂ ↦
      iteratedDeriv b (fun y : ℂ ↦ Complex.betaIntegral (1 + x) (1 + y)) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun x : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact iteratedDeriv_betaIntegral_snd hx b
  rw [heq.iteratedDeriv_eq,
    iteratedDeriv_ofScalars_zero (hasFPowerSeriesOnBall_integral_cpow_mul_log_pow b)]
  have ha0 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  field_simp [ha0]

private lemma iteratedDeriv_linear_mul_eq {h : ℂ → ℂ} (a₀ : ℂ) (n : ℕ)
    (hh : ContDiffAt ℂ n h 0) :
    iteratedDeriv n (fun z : ℂ ↦ (a₀ + z) * h z) 0 =
      a₀ * iteratedDeriv n h 0 + (n : ℂ) * iteratedDeriv (n - 1) h 0 := by
  have hf : ContDiffAt ℂ n (fun z : ℂ ↦ a₀ + z) 0 := contDiffAt_const.add contDiffAt_id
  rw [iteratedDeriv_fun_mul hf hh]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul,
      iteratedDeriv_zero, add_zero]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ ↦ ?_), zero_add]
    · have hd1 : deriv (fun z : ℂ ↦ a₀ + z) 0 = 1 := by
        rw [deriv_const_add, deriv_id'']
      rw [Nat.choose_one_right, iteratedDeriv_one, hd1, Nat.sub_zero, Nat.add_sub_cancel]
      push_cast; ring
    · rw [iteratedDeriv_const_add (by omega : 0 < k + 2) a₀, iteratedDeriv_fun_id_zero]
      simp [show k + 2 ≠ 1 by omega]

/-- Taylor coefficient evaluation of `nielsenBetaProd` at $(0, 0)$: for all $a, b \in \mathbb{N}$,
$$\frac{1}{a!\,b!} \left.\frac{\partial^{a+b}}{\partial x^a \partial y^b}\right|_{(0, 0)}
  f(x, y) = Lz(a, b).$$ -/
theorem iteratedDeriv_nielsenBetaProd_eq_nielsenLz (a b : ℕ) :
    iteratedDeriv a (fun x : ℂ ↦ iteratedDeriv b (fun y : ℂ ↦ nielsenBetaProd x y) 0) 0 /
        ((a.factorial : ℂ) * (b.factorial : ℂ)) =
      (nielsenLz a b : ℂ) := by
  have hinner : (fun x : ℂ ↦ iteratedDeriv b (fun y : ℂ ↦ nielsenBetaProd x y) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun x : ℂ ↦ (1 + x) * (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b) +
        (b : ℂ) * (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ (b - 1)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hcd : ContDiffAt ℂ b (fun y : ℂ ↦ Complex.betaIntegral (1 + x) (1 + y)) 0 :=
      (hasFPowerSeriesOnBall_betaIntegral_snd hx).analyticAt.contDiffAt
    have hrew : (fun y : ℂ ↦ nielsenBetaProd x y) =
        fun y : ℂ ↦ ((1 + x) + y) * Complex.betaIntegral (1 + x) (1 + y) := by
      ext y; rw [nielsenBetaProd_def]
    rw [hrew, iteratedDeriv_linear_mul_eq (1 + x) b hcd, iteratedDeriv_betaIntegral_snd hx b]
    cases b with
    | zero => simp
    | succ b' => rw [Nat.add_sub_cancel, iteratedDeriv_betaIntegral_snd hx b']
  rw [hinner.iteratedDeriv_eq]
  have hcd1 : ContDiffAt ℂ a
      (fun x : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b) 0 :=
    (hasFPowerSeriesOnBall_integral_cpow_mul_log_pow b).analyticAt.contDiffAt
  have hcd2 : ContDiffAt ℂ a
      (fun x : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ (b - 1)) 0 :=
    (hasFPowerSeriesOnBall_integral_cpow_mul_log_pow (b - 1)).analyticAt.contDiffAt
  have hcd_lhs : ContDiffAt ℂ a (fun x : ℂ ↦ (1 + x) *
      (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b)) 0 :=
    (contDiffAt_const.add contDiffAt_id).mul hcd1
  have hcd_rhs : ContDiffAt ℂ a (fun x : ℂ ↦ (b : ℂ) *
      (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ (b - 1))) 0 :=
    contDiffAt_const.mul hcd2
  change iteratedDeriv a ((fun x : ℂ ↦ (1 + x) *
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ b) +
      fun x : ℂ ↦ (b : ℂ) *
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ (b - 1)) 0 / _ = _
  rw [iteratedDeriv_add hcd_lhs hcd_rhs, iteratedDeriv_linear_mul_eq 1 a hcd1,
    iteratedDeriv_const_mul (b : ℂ) hcd2]
  have heval : ∀ (m k : ℕ), iteratedDeriv m (fun x : ℂ ↦
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ x * (Real.log (1 - t) : ℂ) ^ k) 0 =
      (lzIntegral m k : ℂ) := fun m k ↦ by
    rw [iteratedDeriv_ofScalars_zero (hasFPowerSeriesOnBall_integral_cpow_mul_log_pow k) m]
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]
  rw [heval a b, heval (a - 1) b, heval a (b - 1), nielsenLz_def]
  push_cast; ring

end LemmaOne

end Papers.arxiv_2101_03421
