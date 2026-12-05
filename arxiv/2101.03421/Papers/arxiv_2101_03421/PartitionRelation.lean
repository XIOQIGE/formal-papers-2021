module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.BetaGenerating
public import Papers.arxiv_2101_03421.BinomialExpansion

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Partition-Represented Relation for Nielsen Logarithmic Integrals (`arXiv:2101.03421`)

Formalizes the power-series coefficient matching and main partition-represented relation from
Section 3 of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`, lines 236–398), building on the Beta-Gamma
generating function and differentiation under the integral in
`Papers.«arxiv-2101.03421».BetaGenerating`:
- Equation (2), partition-indexed homogeneous power series form:
  $$f(x, y) = 1 + \sum_{N=2}^{\infty} \sum_{X \in \mathcal{P}_2(N)}
    \prod_{(\alpha, \beta) \in \mathrm{Supp}(X)} D_{\alpha, \beta} P_\alpha(x, y)^\beta;$$
- Equation (3): polynomial coefficient identity at degree $N \ge 2$ relating $Lz(N - j, j)$ to
  sums over $\mathcal{P}_2(N)$;
- Theorem 7 (generalized to all positive integers $a, b \ge 1$, without requiring $a \le b$):
  $$Lz(a, b) = \sum_{X \in \mathcal{P}_2(a + b),\, \|X\| \le b} c_b(X)
    \prod_{(n, k) \in \mathrm{Supp}(X)} \zeta(n)^k$$
  together with the sharp cutoff $\|X\| \le \min(a, b)$ and the unfiltered sum over
  $\mathcal{P}_2(a + b)$.

## Main declarations

- `Papers.«arxiv-2101.03421».hasSum_nielsenBetaProd_partGe`
- `Papers.«arxiv-2101.03421».sum_partGe_two_poly_eq_nielsenLz`
- `Papers.«arxiv-2101.03421».ofReal_nielsenLz_eq_sum_partitionCoeff`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff_le_right`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff_le_min`

## Source correspondence

Corresponds to Section 3 (`Integral_Representation_zeta.tex`, `arXiv:2101.03421`, lines 236–398):
- Equation (2), partition-indexed series (lines 246–252):
  `Papers.«arxiv-2101.03421».hasSum_nielsenBetaProd_partGe`.
- Equation (3) (lines 253–256): `Papers.«arxiv-2101.03421».sum_partGe_two_poly_eq_nielsenLz`.
- Theorem 7 (`\label{4}`, lines 347–398):
  `Papers.«arxiv-2101.03421».ofReal_nielsenLz_eq_sum_partitionCoeff`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff_le_right`,
  `Papers.«arxiv-2101.03421».nielsenLz_eq_sum_partitionCoeff_le_min`.

## Formalization notes

Equation (2) (`hasSum_nielsenBetaProd_partGe`) includes the analytic convergence guard
`‖x + y‖ < 1` alongside `‖x‖ < 1` and `‖y‖ < 1` (Section 3, `Integral_Representation_zeta.tex`,
line 214, states only `|x|, |y| < 1`); see `README.md` (`## Formalization Notes`). In addition,
Theorem 7 is generalized from `a ≤ b` to all positive integers `a, b ≥ 1`, while keeping the
`partNorm X ≤ b` form verbatim.
-/

public section

namespace Papers.arxiv_2101_03421

open Filter MeasureTheory Set
open scoped Topology ENNReal

section EquationTwoAndThree

private noncomputable def betaRayCoeff (x y : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    (lzIntegral (N - k) k : ℂ) / (((N - k).factorial : ℂ) * (k.factorial : ℂ)) *
      x ^ (N - k) * y ^ k

private noncomputable def nielsenBetaRayCoeff (x y : ℂ) : ℕ → ℂ
  | 0 => 1
  | N + 1 => ∑ j ∈ Finset.Icc 1 N, (nielsenLz (N + 1 - j) j : ℂ) * x ^ (N + 1 - j) * y ^ j

private lemma betaRayCoeff_add_lin (x y : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    betaRayCoeff x y N + (x + y) * betaRayCoeff x y (N - 1) =
      ∑ j ∈ Finset.Icc 1 (N - 1), (nielsenLz (N - j) j : ℂ) * x ^ (N - j) * y ^ j := by
  have h1 : x * betaRayCoeff x y (N - 1) =
      ∑ j ∈ Finset.range (N + 1),
        (if j = N then 0 else
          ((N - j : ℕ) : ℂ) * (lzIntegral (N - j - 1) j : ℂ) /
            (((N - j).factorial : ℂ) * (j.factorial : ℂ)) * x ^ (N - j) * y ^ j) := by
    dsimp only [betaRayCoeff]
    rw [Finset.mul_sum, Nat.sub_add_cancel hN, Finset.sum_range_succ, ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [ite_eq_right hjN.ne]
    have hNj1 : N - 1 - j = N - j - 1 := by omega
    have hpowx : x * x ^ (N - j - 1) = x ^ (N - j) := by
      rw [← pow_succ', show N - j - 1 + 1 = N - j by omega]
    have hfac : ((N - j).factorial : ℂ) = ((N - j : ℕ) : ℂ) * ((N - j - 1).factorial : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : N - j ≠ 0)).symm
    have hNj0 : ((N - j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf1 : ((N - j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hNj1, hfac]
    calc x * ((lzIntegral (N - j - 1) j : ℂ) /
          (((N - j - 1).factorial : ℂ) * (j.factorial : ℂ)) * x ^ (N - j - 1) * y ^ j)
        = ((lzIntegral (N - j - 1) j : ℂ) /
            (((N - j - 1).factorial : ℂ) * (j.factorial : ℂ))) *
            (x * x ^ (N - j - 1)) * y ^ j := by ring
      _ = ((N - j : ℕ) : ℂ) * (lzIntegral (N - j - 1) j : ℂ) /
            ((((N - j : ℕ) : ℂ) * ((N - j - 1).factorial : ℂ)) * (j.factorial : ℂ)) *
            x ^ (N - j) * y ^ j := by rw [hpowx]; field_simp [hNj0, hf1, hfj]
  have h2 : y * betaRayCoeff x y (N - 1) =
      ∑ j ∈ Finset.range (N + 1),
        (if j = 0 then 0 else
          (j : ℂ) * (lzIntegral (N - j) (j - 1) : ℂ) /
            (((N - j).factorial : ℂ) * (j.factorial : ℂ)) * x ^ (N - j) * y ^ j) := by
    dsimp only [betaRayCoeff]
    rw [Finset.mul_sum, Nat.sub_add_cancel hN, Finset.sum_range_succ', ite_eq_left rfl, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    have hkN : N - 1 - k = N - (k + 1) := by omega
    have hpowy : y * y ^ k = y ^ (k + 1) := by rw [← pow_succ']
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfn : ((N - (k + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hkN, Nat.add_sub_cancel, hfac]
    calc y * ((lzIntegral (N - (k + 1)) k : ℂ) /
          (((N - (k + 1)).factorial : ℂ) * (k.factorial : ℂ)) * x ^ (N - (k + 1)) * y ^ k)
        = ((lzIntegral (N - (k + 1)) k : ℂ) /
            (((N - (k + 1)).factorial : ℂ) * (k.factorial : ℂ))) *
            x ^ (N - (k + 1)) * (y * y ^ k) := by ring
      _ = ((k + 1 : ℕ) : ℂ) * (lzIntegral (N - (k + 1)) k : ℂ) /
            (((N - (k + 1)).factorial : ℂ) * (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ))) *
            x ^ (N - (k + 1)) * y ^ (k + 1) := by rw [hpowy]; field_simp [hk0, hfk, hfn]
  rw [add_mul, h1, h2]
  dsimp only [betaRayCoeff]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_range_succ]
  rw [show Finset.range N = Finset.range ((N - 1) + 1) by rw [Nat.sub_add_cancel hN],
    Finset.sum_range_succ']
  have htop : (lzIntegral (N - N) N : ℂ) / (((N - N).factorial : ℂ) * (N.factorial : ℂ)) *
        x ^ (N - N) * y ^ N +
      ((if N = N then 0 else ((N - N : ℕ) : ℂ) * (lzIntegral (N - N - 1) N : ℂ) /
        (((N - N).factorial : ℂ) * (N.factorial : ℂ)) * x ^ (N - N) * y ^ N) +
      (if N = 0 then 0 else (N : ℂ) * (lzIntegral (N - N) (N - 1) : ℂ) /
        (((N - N).factorial : ℂ) * (N.factorial : ℂ)) * x ^ (N - N) * y ^ N)) = 0 := by
    rw [ite_eq_left rfl, ite_eq_right (by omega : N ≠ 0), Nat.sub_self, zero_add]
    have hzero : (lzIntegral 0 N : ℂ) + (N : ℂ) * (lzIntegral 0 (N - 1) : ℂ) = 0 := by
      have hz := nielsenLz_zero_right_sum hN
      rw [lzIntegral_symm N 0, lzIntegral_symm (N - 1) 0] at hz
      exact_mod_cast hz
    calc (lzIntegral 0 N : ℂ) / ((0 : ℕ).factorial * (N.factorial : ℂ)) * x ^ 0 * y ^ N +
          (N : ℂ) * (lzIntegral 0 (N - 1) : ℂ) /
            ((0 : ℕ).factorial * (N.factorial : ℂ)) * x ^ 0 * y ^ N
        = ((lzIntegral 0 N : ℂ) + (N : ℂ) * (lzIntegral 0 (N - 1) : ℂ)) /
            ((0 : ℕ).factorial * (N.factorial : ℂ)) * x ^ 0 * y ^ N := by ring
      _ = 0 := by rw [hzero, zero_div, zero_mul, zero_mul]
  have hbot : (lzIntegral (N - 0) 0 : ℂ) / (((N - 0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) *
        x ^ (N - 0) * y ^ 0 +
      ((if (0 : ℕ) = N then 0 else ((N - 0 : ℕ) : ℂ) * (lzIntegral (N - 0 - 1) 0 : ℂ) /
        (((N - 0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) * x ^ (N - 0) * y ^ 0) +
      (if (0 : ℕ) = 0 then 0 else ((0 : ℕ) : ℂ) * (lzIntegral (N - 0) (0 - 1) : ℂ) /
        (((N - 0).factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) * x ^ (N - 0) * y ^ 0)) = 0 := by
    rw [ite_eq_right (by omega : (0 : ℕ) ≠ N), ite_eq_left rfl, add_zero, Nat.sub_zero]
    have hzero : (lzIntegral N 0 : ℂ) + (N : ℂ) * (lzIntegral (N - 1) 0 : ℂ) = 0 := by
      exact_mod_cast nielsenLz_zero_right_sum hN
    calc (lzIntegral N 0 : ℂ) / ((N.factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) * x ^ N * y ^ 0 +
          (N : ℂ) * (lzIntegral (N - 1) 0 : ℂ) /
            ((N.factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) * x ^ N * y ^ 0
        = ((lzIntegral N 0 : ℂ) + (N : ℂ) * (lzIntegral (N - 1) 0 : ℂ)) /
            ((N.factorial : ℂ) * ((0 : ℕ).factorial : ℂ)) * x ^ N * y ^ 0 := by ring
      _ = 0 := by rw [hzero, zero_div, zero_mul, zero_mul]
  have hrange : (Finset.range (N - 1)).image (· + 1) = Finset.Icc 1 (N - 1) := by
    ext j; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩⟩
  rw [htop, add_zero, hbot, add_zero, ← hrange,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k + 1 ≤ N - 1 := by have := Finset.mem_range.mp hk; omega
  rw [ite_eq_right (by omega : k + 1 ≠ N), ite_eq_right (Nat.succ_ne_zero k), nielsenLz_def]
  push_cast; ring

private lemma taylorSeries_finset_prod_congr {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries ℂ) (N : ℕ)
    (hfg : ∀ i ∈ s, ∀ m ≤ N, PowerSeries.coeff m (f i) = PowerSeries.coeff m (g i)) :
    ∀ m ≤ N, PowerSeries.coeff m (∏ i ∈ s, f i) = PowerSeries.coeff m (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [hfg a (Finset.mem_insert_self a s) p.1 (by omega),
      ih (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) p.2 (by omega)]

private lemma coeff_mul_one_add_X_pow_mul (S R : PowerSeries ℂ) {N m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (S * (1 + PowerSeries.X ^ (N + 1) * R)) = PowerSeries.coeff m S := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul]
  have hzero : (∑ p ∈ Finset.antidiagonal m,
      PowerSeries.coeff p.1 S * PowerSeries.coeff p.2 (PowerSeries.X ^ (N + 1) * R)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    have hcoeff0 : PowerSeries.coeff p.2 (PowerSeries.X ^ (N + 1) * R) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq_sum : q.1 + q.2 = p.2 := Finset.mem_antidiagonal.mp hq
      rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    rw [hcoeff0, mul_zero]
  rw [hzero, add_zero]

private lemma taylorSeries_exp_const_mul_pow (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (fun m : ℕ ↦
      PowerSeries.coeff m (TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (c * w ^ n)) 0)) =
      fun m : ℕ ↦ if n ∣ m then c ^ (m / n) / ((m / n).factorial : ℂ) else 0 := by
  let S := FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦ c ^ k / (k.factorial : ℂ)
  have hf_exp : HasFPowerSeriesOnBall (fun z : ℂ ↦ Complex.exp (c * z)) S 0 1 := by
    have hrad : (1 : ENNReal) ≤ S.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun ρ _ ↦
        FormalMultilinearSeries.le_radius_of_summable_norm S ?_
      refine (NormedSpace.expSeries_div_summable (‖c‖ * (ρ : ℝ))).congr fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, Complex.norm_natCast,
        mul_pow, mul_div_right_comm]
    refine ⟨hrad, zero_lt_one, fun {y} _ ↦ ?_⟩
    have hexp : Complex.exp (c * y) = ∑' k : ℕ, (c * y) ^ k / (k.factorial : ℂ) := by
      rw [congr_fun Complex.exp_eq_exp_ℂ (c * y),
        congr_fun NormedSpace.exp_eq_tsum_div (c * y)]
    rw [zero_add, hexp]
    refine (NormedSpace.expSeries_div_summable (c * y)).hasSum.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow, mul_div_right_comm]
  have hcomp := hf_exp.comp_pow_ofScalars le_rfl hn
  ext m
  rw [hcomp.hasFPowerSeriesAt.coeff_taylorSeries m]
  simp only [FormalMultilinearSeries.coeff, Pi.one_def,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one]

private lemma taylorSeries_nielsenBetaProd_ray_eq (x y : ℂ) :
    ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ Finset.Icc 1 (N - 1), (nielsenLz (N - j) j : ℂ) * x ^ (N - j) * y ^ j) =
        ∑ X ∈ partGe 2 N,
          partGammaWeight X * ∏ ab ∈ partSupp X, ((x + y) ^ ab.1 - x ^ ab.1 - y ^ ab.1) ^ ab.2 := by
  intro N hN
  let r : ℝ := (2 * (‖x‖ + ‖y‖ + 1))⁻¹
  have hr0 : 0 < r := by dsimp only [r]; positivity
  have hr_bd : r * (‖x‖ + ‖y‖ + 1) = 1 / 2 := by
    dsimp only [r]
    have hpos : (0 : ℝ) < ‖x‖ + ‖y‖ + 1 := by positivity
    field_simp [hpos.ne']
  have hrx : r * ‖x‖ < 1 := by
    have : r * ‖x‖ ≤ r * (‖x‖ + ‖y‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) hr0.le
    linarith
  have hry : r * ‖y‖ < 1 := by
    have : r * ‖y‖ ≤ r * (‖x‖ + ‖y‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) hr0.le
    linarith
  have hrxy : r * ‖x + y‖ < 1 := by
    have : r * ‖x + y‖ ≤ r * (‖x‖ + ‖y‖ + 1) :=
      mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (by linarith)) hr0.le
    linarith
  have hbeta := hasFPowerSeriesOnBall_betaIntegral_ray x y hr0 hrx hry
  have hbeta_coeff : ∀ k : ℕ,
      PowerSeries.coeff k (TauCeti.taylorSeries
          (fun w : ℂ ↦ Complex.betaIntegral (1 + w * x) (1 + w * y)) 0) =
        betaRayCoeff x y k := fun k ↦ by
    rw [hbeta.hasFPowerSeriesAt.coeff_taylorSeries k]
    simp only [FormalMultilinearSeries.coeff, Pi.one_def,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one, betaRayCoeff]
  have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w * (x + y)) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hlin_ts : TauCeti.taylorSeries (fun w : ℂ ↦ 1 + w * (x + y)) 0 =
      PowerSeries.C 1 + PowerSeries.C (x + y) * PowerSeries.X := by
    have hid : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = PowerSeries.X := by
      simpa only [sub_zero] using (TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ)))
    have hfun : (fun w : ℂ ↦ 1 + w * (x + y)) =
        (fun _ : ℂ ↦ (1 : ℂ)) + (fun w : ℂ ↦ w) * (fun _ : ℂ ↦ x + y) := rfl
    rw [hfun, TauCeti.taylorSeries_add analyticAt_const (analyticAt_id.mul analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_id analyticAt_const,
      hid, TauCeti.taylorSeries_const, mul_comm PowerSeries.X]
  have hf_rew : (fun w : ℂ ↦ nielsenBetaProd (w * x) (w * y)) =
      (fun w : ℂ ↦ 1 + w * (x + y)) *
        (fun w : ℂ ↦ Complex.betaIntegral (1 + w * x) (1 + w * y)) := by
    ext w; rw [nielsenBetaProd_def]; simp only [Pi.mul_apply]; ring
  have hlhs_coeff : PowerSeries.coeff N (TauCeti.taylorSeries
      (fun w : ℂ ↦ nielsenBetaProd (w * x) (w * y)) 0) =
      ∑ j ∈ Finset.Icc 1 (N - 1), (nielsenLz (N - j) j : ℂ) * x ^ (N - j) * y ^ j := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hf_rew, TauCeti.taylorSeries_mul hlin_an hbeta.analyticAt, hlin_ts, map_one, add_mul,
      one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      hbeta_coeff (m + 1), hbeta_coeff m]
    have h := betaRayCoeff_add_lin x y (N := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  let a : ℕ → ℂ := fun n ↦
    if n < 2 then 0 else
      (-1 : ℂ) ^ (n + 1) * riemannZeta (n : ℂ) / (n : ℂ) * ((x + y) ^ n - x ^ n - y ^ n)
  have ha_eq : ∀ k : ℕ, a (k + 2) =
      (-1 : ℂ) ^ (k + 3) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ) *
        ((x + y) ^ (k + 2) - x ^ (k + 2) - y ^ (k + 2)) := fun k ↦ by
    dsimp only [a]; rw [ite_eq_right (by omega)]
  let Q : ℂ → ℂ := fun w ↦ ∑' m : ℕ, a (m + N + 1) * w ^ m
  have hQ_fps : HasFPowerSeriesOnBall Q
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ a (m + N + 1)) 0 (ENNReal.ofReal r) := by
    let pQ := FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ a (m + N + 1)
    have hrad : ENNReal.ofReal r ≤ pQ.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
      have hρr : (ρ : ℝ) < r := ENNReal.coe_lt_ofReal.mp hρ
      rcases eq_or_lt_of_le ρ.2 with hρ0 | hρpos
      · refine FormalMultilinearSeries.le_radius_of_summable_norm pQ ?_
        have h0 : ρ = 0 := Subtype.ext hρ0.symm
        subst h0
        refine (summable_nat_add_iff 1).mp ?_
        simp [zero_pow]
      · refine FormalMultilinearSeries.le_radius_of_summable_norm pQ ?_
        have hsum_all := summable_nielsenExponent_term
          (x := ((ρ : ℝ) : ℂ) * x) (y := ((ρ : ℝ) : ℂ) * y)
          (by rw [norm_mul, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]
              exact (mul_le_mul_of_nonneg_right hρr.le (norm_nonneg x)).trans_lt hrx)
          (by rw [norm_mul, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]
              exact (mul_le_mul_of_nonneg_right hρr.le (norm_nonneg y)).trans_lt hry)
          (by rw [← mul_add, norm_mul, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]
              exact (mul_le_mul_of_nonneg_right hρr.le (norm_nonneg (x + y))).trans_lt hrxy)
        have hshift := ((summable_nat_add_iff (N - 1)).mpr hsum_all.norm).mul_left
          (((ρ : ℝ) ^ (N + 1))⁻¹)
        refine hshift.congr fun m ↦ ?_
        have hidx : m + (N - 1) + 2 = m + N + 1 := by omega
        have hpow_hom : (((ρ : ℝ) : ℂ) * x + ((ρ : ℝ) : ℂ) * y) ^ (m + N + 1) -
            (((ρ : ℝ) : ℂ) * x) ^ (m + N + 1) - (((ρ : ℝ) : ℂ) * y) ^ (m + N + 1) =
            ((x + y) ^ (m + N + 1) - x ^ (m + N + 1) - y ^ (m + N + 1)) *
              ((ρ : ℝ) : ℂ) ^ (m + N + 1) := by
          rw [← mul_add, mul_pow, mul_pow, mul_pow]; ring
        have hpow_r : (ρ : ℝ) ^ (m + N + 1) = (ρ : ℝ) ^ m * (ρ : ℝ) ^ (N + 1) := by
          rw [Nat.add_assoc, pow_add]
        dsimp only [Function.comp_def, pQ]
        rw [FormalMultilinearSeries.ofScalars_norm, hidx, hpow_hom, norm_mul, norm_mul, norm_pow,
          Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), hpow_r]
        have hρN : (ρ : ℝ) ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hρpos.ne'
        rw [show (((ρ : ℝ) ^ (N + 1))⁻¹) *
            (‖(-1 : ℂ) ^ (m + (N - 1) + 3) * riemannZeta ((m + N + 1 : ℕ) : ℂ) /
                ((m + N + 1 : ℕ) : ℂ)‖ *
              (‖(x + y) ^ (m + N + 1) - x ^ (m + N + 1) - y ^ (m + N + 1)‖ *
                ((ρ : ℝ) ^ m * (ρ : ℝ) ^ (N + 1)))) =
            (‖(-1 : ℂ) ^ (m + (N - 1) + 3) * riemannZeta ((m + N + 1 : ℕ) : ℂ) /
                ((m + N + 1 : ℕ) : ℂ)‖ *
              ‖(x + y) ^ (m + N + 1) - x ^ (m + N + 1) - y ^ (m + N + 1)‖) * (ρ : ℝ) ^ m by
          field_simp [hρN]]
        rw [← norm_mul]
        congr 1
        dsimp only [a]
        rw [ite_eq_right (by omega), show m + N + 1 + 1 = m + (N - 1) + 3 by omega]
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hr0, fun {w} hw ↦ ?_⟩
    have hwr : ‖w‖ < r := by
      rw [Metric.mem_eball, edist_zero_right, ENNReal.ofReal_eq_coe_nnreal hr0.le,
        eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hw
      exact hw
    have hsum_all := summable_nielsenExponent_term (x := w * x) (y := w * y)
      (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hwr.le (norm_nonneg x)).trans_lt hrx)
      (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hwr.le (norm_nonneg y)).trans_lt hry)
      (by rw [← mul_add, norm_mul]
          exact (mul_le_mul_of_nonneg_right hwr.le (norm_nonneg _)).trans_lt hrxy)
    have hsum_Q : Summable fun m : ℕ ↦ a (m + N + 1) * w ^ m := by
      by_cases hw0 : w = 0
      · subst hw0
        refine (summable_nat_add_iff 1).mp ?_
        simp [zero_pow]
      · have hshift := (summable_nat_add_iff (N - 1)).mpr hsum_all
        refine (hshift.mul_left ((w ^ (N + 1))⁻¹)).congr fun m ↦ ?_
        have hidx : m + (N - 1) + 2 = m + N + 1 := by omega
        have hpow_hom : (w * x + w * y) ^ (m + N + 1) - (w * x) ^ (m + N + 1) -
            (w * y) ^ (m + N + 1) =
            ((x + y) ^ (m + N + 1) - x ^ (m + N + 1) - y ^ (m + N + 1)) * w ^ (m + N + 1) := by
          rw [← mul_add, mul_pow, mul_pow, mul_pow]; ring
        have hpow_w : w ^ (m + N + 1) = w ^ m * w ^ (N + 1) := by
          rw [Nat.add_assoc, pow_add]
        rw [hidx, hpow_hom, hpow_w]
        dsimp only [a]
        rw [ite_eq_right (by omega), show m + N + 1 + 1 = m + (N - 1) + 3 by omega]
        have hwN : w ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hw0
        field_simp [hwN]
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hsum_Q.hasSum
  let E : ℂ → ℂ := fun z ↦ ∑' m : ℕ, z ^ m / ((m + 1).factorial : ℂ)
  have hE_an : AnalyticAt ℂ E 0 := by
    let pE := FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ (((m + 1).factorial : ℂ))⁻¹
    have hradE : (1 : ENNReal) ≤ pE.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun ρ _ ↦
        FormalMultilinearSeries.le_radius_of_summable_norm pE ?_
      have hs := ((summable_nat_add_iff 1).mpr
        (NormedSpace.expSeries_div_summable (ρ : ℝ))).mul_left ((ρ : ℝ)⁻¹)
      rcases eq_or_lt_of_le ρ.2 with hρ0 | hρpos
      · have h0 : ρ = 0 := Subtype.ext hρ0.symm
        subst h0
        refine (summable_nat_add_iff 1).mp ?_
        simp [pE, zero_pow]
      · refine hs.congr fun m ↦ ?_
        dsimp only [pE]
        have hρ_ne : (ρ : ℝ) ≠ 0 := hρpos.ne'
        rw [FormalMultilinearSeries.ofScalars_norm, norm_inv, Complex.norm_natCast,
          pow_succ', div_eq_mul_inv, mul_assoc (ρ : ℝ), ← mul_assoc (ρ : ℝ)⁻¹,
          inv_mul_cancel₀ hρ_ne, one_mul, mul_comm]
    exact ⟨pE, ⟨1, hradE, zero_lt_one, fun {z} _ ↦ by
      simp only [zero_add, E]
      have hs : Summable fun m : ℕ ↦ z ^ m / ((m + 1).factorial : ℂ) := by
        by_cases hz0 : z = 0
        · subst hz0; exact (summable_nat_add_iff 1).mp (by simp [zero_pow])
        · have hs1 := ((summable_nat_add_iff 1).mpr
            (NormedSpace.expSeries_div_summable z)).mul_left (z⁻¹)
          refine hs1.congr fun m ↦ ?_
          have hfac : ((m + 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hz0, hfac]; ring
      refine hs.hasSum.congr_fun fun m ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        ring⟩⟩
  have hE_eq : ∀ z : ℂ, Complex.exp z = 1 + z * E z := fun z ↦ by
    rw [congr_fun Complex.exp_eq_exp_ℂ z, congr_fun NormedSpace.exp_eq_tsum_div z,
      (NormedSpace.expSeries_div_summable z).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    congr 1
    dsimp only [E]
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [pow_succ', mul_div_assoc']
  let psi : ℂ → ℂ := fun w ↦ Q w * E (w ^ (N + 1) * Q w)
  have hpsi_an : AnalyticAt ℂ psi 0 := by
    refine hQ_fps.analyticAt.mul ?_
    have harg : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (N + 1) * Q w) 0 :=
      (analyticAt_id.pow (N + 1)).mul hQ_fps.analyticAt
    have h0 : (0 : ℂ) ^ (N + 1) * Q 0 = 0 := by simp
    exact AnalyticAt.comp_of_eq (f := fun w : ℂ ↦ w ^ (N + 1) * Q w) hE_an harg h0
  have hgerm : (fun w : ℂ ↦ nielsenBetaProd (w * x) (w * y)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w : ℂ ↦ (∏ n ∈ Finset.Icc 2 N, Complex.exp (a n * w ^ n)) *
        (1 + w ^ (N + 1) * psi w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwx : ‖w * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg x)).trans_lt hrx
    have hwy : ‖w * y‖ < 1 := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg y)).trans_lt hry
    have hwxy : ‖w * x + w * y‖ < 1 := by
      rw [← mul_add, norm_mul]
      exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)).trans_lt hrxy
    rw [nielsenBetaProd_eq_exp_nielsenExponent hwx hwy hwxy, nielsenExponent_def]
    have hsum_all := summable_nielsenExponent_term hwx hwy hwxy
    have hsplit := hsum_all.sum_add_tsum_nat_add (N - 1)
    have hrew_sum : (∑ k ∈ Finset.range (N - 1),
        (-1 : ℂ) ^ (k + 3) * riemannZeta ((k + 2 : ℕ) : ℂ) / ((k + 2 : ℕ) : ℂ) *
          ((w * x + w * y) ^ (k + 2) - (w * x) ^ (k + 2) - (w * y) ^ (k + 2))) =
        ∑ n ∈ Finset.Icc 2 N, a n * w ^ n := by
      have him : (Finset.range (N - 1)).image (· + 2) = Finset.Icc 2 N := by
        ext n; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
        exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨n - 2, by omega, by omega⟩⟩
      rw [← him, Finset.sum_image (by intro u _ v _ h; dsimp only at h; omega)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow_hom : (w * x + w * y) ^ (k + 2) - (w * x) ^ (k + 2) - (w * y) ^ (k + 2) =
          ((x + y) ^ (k + 2) - x ^ (k + 2) - y ^ (k + 2)) * w ^ (k + 2) := by
        rw [← mul_add, mul_pow, mul_pow, mul_pow]; ring
      rw [ha_eq k, hpow_hom, mul_assoc]
    have hrew_tail : (∑' m : ℕ,
        (-1 : ℂ) ^ (m + (N - 1) + 3) * riemannZeta ((m + (N - 1) + 2 : ℕ) : ℂ) /
          ((m + (N - 1) + 2 : ℕ) : ℂ) *
          ((w * x + w * y) ^ (m + (N - 1) + 2) - (w * x) ^ (m + (N - 1) + 2) -
            (w * y) ^ (m + (N - 1) + 2))) =
        w ^ (N + 1) * Q w := by
      dsimp only [Q]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hidx : m + (N - 1) + 2 = m + N + 1 := by omega
      have hpow_hom : (w * x + w * y) ^ (m + N + 1) - (w * x) ^ (m + N + 1) -
          (w * y) ^ (m + N + 1) =
          ((x + y) ^ (m + N + 1) - x ^ (m + N + 1) - y ^ (m + N + 1)) * w ^ (m + N + 1) := by
        rw [← mul_add, mul_pow, mul_pow, mul_pow]; ring
      have hpow_w : w ^ (m + N + 1) = w ^ m * w ^ (N + 1) := by
        rw [Nat.add_assoc, pow_add]
      rw [hidx, hpow_hom, show m + (N - 1) + 3 = m + N + 1 + 1 by omega, hpow_w]
      dsimp only [a]; rw [ite_eq_right (by omega)]; ring
    rw [← hsplit, hrew_sum, hrew_tail, Complex.exp_add, Complex.exp_sum, hE_eq]
    simp only [psi]
    ring
  have hrhs_ts : TauCeti.taylorSeries (fun w : ℂ ↦
        (∏ n ∈ Finset.Icc 2 N, Complex.exp (a n * w ^ n)) * (1 + w ^ (N + 1) * psi w)) 0 =
      (∏ n ∈ Finset.Icc 2 N, TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (a n * w ^ n)) 0) *
        (1 + PowerSeries.X ^ (N + 1) * TauCeti.taylorSeries psi 0) := by
    have hprod_an : ∀ n : ℕ, AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (a n * w ^ n)) 0 := fun n ↦
      analyticAt_const.mul (analyticAt_id.pow n) |>.cexp
    have hprod_finset_an : ∀ t : Finset ℕ,
        AnalyticAt ℂ (fun w : ℂ ↦ ∏ i ∈ t, Complex.exp (a i * w ^ i)) 0 := fun t ↦ by
      classical
      clear hgerm hpsi_an
      induction t using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | @insert m t hm iht =>
        simp_rw [Finset.prod_insert hm]
        exact (hprod_an m).mul iht
    have hprod_ts : TauCeti.taylorSeries
        (fun w : ℂ ↦ ∏ n ∈ Finset.Icc 2 N, Complex.exp (a n * w ^ n)) 0 =
        ∏ n ∈ Finset.Icc 2 N, TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (a n * w ^ n)) 0 := by
      clear hgerm hpsi_an
      induction (Finset.Icc 2 N) using Finset.induction_on with
      | empty => simp [TauCeti.taylorSeries_const]
      | @insert n s hn ih =>
        simp_rw [Finset.prod_insert hn]
        have hfn : (fun w : ℂ ↦ Complex.exp (a n * w ^ n) * ∏ i ∈ s, Complex.exp (a i * w ^ i)) =
            (fun w : ℂ ↦ Complex.exp (a n * w ^ n)) *
              (fun w : ℂ ↦ ∏ i ∈ s, Complex.exp (a i * w ^ i)) := rfl
        rw [hfn, TauCeti.taylorSeries_mul (hprod_an n) (hprod_finset_an s), ih]
    have htail_an : AnalyticAt ℂ (fun w : ℂ ↦ 1 + w ^ (N + 1) * psi w) 0 :=
      analyticAt_const.add ((analyticAt_id.pow (N + 1)).mul hpsi_an)
    have htail_ts : TauCeti.taylorSeries (fun w : ℂ ↦ 1 + w ^ (N + 1) * psi w) 0 =
        1 + PowerSeries.X ^ (N + 1) * TauCeti.taylorSeries psi 0 := by
      have hid : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = PowerSeries.X := by
        simpa only [sub_zero] using (TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ)))
      have h1 : TauCeti.taylorSeries (fun _ : ℂ ↦ (1 : ℂ)) 0 = 1 := by simp
      have hid_an : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
      have h1_an : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
      have hfun : (fun w : ℂ ↦ 1 + w ^ (N + 1) * psi w) =
          (fun _ : ℂ ↦ (1 : ℂ)) + ((fun w : ℂ ↦ w) ^ (N + 1)) * psi := rfl
      rw [hfun, TauCeti.taylorSeries_add h1_an ((hid_an.pow (N + 1)).mul hpsi_an), h1,
        TauCeti.taylorSeries_mul (hid_an.pow (N + 1)) hpsi_an,
        TauCeti.taylorSeries_pow hid_an (N + 1), hid]
    have htop_fun : (fun w : ℂ ↦
        (∏ n ∈ Finset.Icc 2 N, Complex.exp (a n * w ^ n)) * (1 + w ^ (N + 1) * psi w)) =
        (fun w : ℂ ↦ ∏ n ∈ Finset.Icc 2 N, Complex.exp (a n * w ^ n)) *
          (fun w : ℂ ↦ 1 + w ^ (N + 1) * psi w) := rfl
    rw [htop_fun, TauCeti.taylorSeries_mul (hprod_finset_an (Finset.Icc 2 N)) htail_an,
      hprod_ts, htail_ts]
  have htrunc_eq : PowerSeries.coeff N
      (∏ n ∈ Finset.Icc 2 N, TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (a n * w ^ n)) 0) =
      PowerSeries.coeff N
        (∏ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (a n ^ k / (k.factorial : ℂ)) * PowerSeries.X ^ (n * k)) := by
    refine taylorSeries_finset_prod_congr (Finset.Icc 2 N) _ _ N (fun n hn m hm ↦ ?_) N le_rfl
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hfn := taylorSeries_exp_const_mul_pow (a n) (by omega : 1 ≤ n)
    have hcoeff_m := congr_fun hfn m
    rw [hcoeff_m, map_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        PowerSeries.coeff m (PowerSeries.C (a n ^ k / (k.factorial : ℂ)) *
            PowerSeries.X ^ (n * k)) =
          if n * k = m then a n ^ k / (k.factorial : ℂ) else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_C_mul_X_pow]
      simp only [eq_comm]
    rw [Finset.sum_congr rfl hterm]
    by_cases hd : n ∣ m
    · rw [ite_eq_left hd]
      have hdiv_lt : m / n ∈ Finset.range (N + 1) := by
        rw [Finset.mem_range]
        exact (Nat.div_le_self m n).trans_lt (Nat.lt_succ_of_le hm)
      rw [Finset.sum_eq_single (m / n)]
      · rw [ite_eq_left (Nat.mul_div_cancel' hd)]
      · intro k _ hne; rw [ite_eq_right]; intro hmul
        exact hne (by rw [← hmul, Nat.mul_div_cancel_left k (by omega)])
      · intro h; exact absurd hdiv_lt h
    · rw [ite_eq_right hd, Finset.sum_eq_zero]
      intro k _; rw [ite_eq_right]; intro hmul; exact hd ⟨k, hmul.symm⟩
  have hpoly_coeff :
      PowerSeries.coeff N (∏ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (a n ^ k / (k.factorial : ℂ)) * PowerSeries.X ^ (n * k)) =
        ∑ X ∈ partGe 2 N,
          partGammaWeight X * ∏ ab ∈ partSupp X, ((x + y) ^ ab.1 - x ^ ab.1 - y ^ ab.1) ^ ab.2 := by
    rw [Finset.prod_sum, map_sum]
    have hterm_eq : ∀ f : (n : ℕ) → n ∈ Finset.Icc 2 N → ℕ,
        PowerSeries.coeff N (∏ n ∈ (Finset.Icc 2 N).attach,
          PowerSeries.C (a n.1 ^ f n.1 n.2 / ((f n.1 n.2).factorial : ℂ)) *
            PowerSeries.X ^ (n.1 * f n.1 n.2)) =
        if ∑ n ∈ (Finset.Icc 2 N).attach, n.1 * f n.1 n.2 = N then
          ∏ n ∈ (Finset.Icc 2 N).attach, a n.1 ^ f n.1 n.2 / ((f n.1 n.2).factorial : ℂ)
        else 0 := fun f ↦ by
      rw [Finset.prod_mul_distrib, ← map_prod PowerSeries.C, Finset.prod_pow_eq_pow_sum,
        PowerSeries.coeff_C_mul_X_pow]
      simp only [eq_comm]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm_eq f, ← Finset.sum_filter]
    let toVec (f : (n : ℕ) → n ∈ Finset.Icc 2 N → ℕ)
        (hf_sum : ∑ n ∈ (Finset.Icc 2 N).attach, n.1 * f n.1 n.2 = N) :
        {v : Fin N → ℕ // ∑ i : Fin N, (i.val + 1) * v i = N} :=
      ⟨fun i ↦ if hi : i.val + 1 ∈ Finset.Icc 2 N then f (i.val + 1) hi else 0, by
        have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc (by omega) le_rfl
        have hicc : ∑ i : Fin N, (i.val + 1) *
            (if hi : i.val + 1 ∈ Finset.Icc 2 N then f (i.val + 1) hi else 0) =
            ∑ n ∈ Finset.Icc 1 N, n *
              (if hn : n ∈ Finset.Icc 2 N then f n hn else 0) := by
          rw [← Finset.sum_coe_sort (Finset.Icc 1 N)]
          exact Fintype.sum_equiv
            (⟨fun i ↦ ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
              fun m ↦ ⟨m.1 - 1, by have := Finset.mem_Icc.mp m.2; omega⟩,
              fun i ↦ by ext; simp,
              fun m ↦ by ext; have := Finset.mem_Icc.mp m.2; dsimp; omega⟩ :
                Fin N ≃ {n : ℕ // n ∈ Finset.Icc 1 N}) _ _ fun i ↦ rfl
        refine (hicc.trans ?_).trans hf_sum
        rw [← Finset.sum_subset hsub (fun n _ hn' ↦ by rw [dite_eq_right hn', mul_zero]),
          ← Finset.sum_attach (Finset.Icc 2 N)]
        refine Finset.sum_congr rfl fun n _ ↦ by rw [dite_eq_left n.2]⟩
    let hX_sum : ∀ X ∈ partGe 2 N,
        ∑ x ∈ (Finset.Icc 2 N).attach, x.1 * partMult X x.1 = N := fun X hX ↦ by
      rw [mem_partGe_iff] at hX
      have hsum_eq : ∑ x ∈ (Finset.Icc 2 N).attach, x.1 * partMult X x.1 =
          ∑ n ∈ X.parts.toFinset, n * partMult X n := by
        rw [Finset.sum_attach (Finset.Icc 2 N) (fun n ↦ n * partMult X n)]
        symm
        refine Finset.sum_subset (fun n hn ↦ Finset.mem_Icc.mpr
          ⟨hX n (Multiset.mem_toFinset.mp hn),
            Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn)⟩)
          fun n _ hn' ↦ ?_
        rw [Multiset.mem_toFinset] at hn'
        rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', mul_zero]
      rw [hsum_eq, ← sum_partSupp_eq X (· * ·), sum_partSupp_mul_eq X]
    refine Finset.sum_bij'
      (fun f hf ↦ (partitionEquivMultiplicity N).symm (toVec f (Finset.mem_filter.mp hf).2))
      (fun X _ n _ ↦ partMult X n) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      have hf_sum : ∑ n ∈ (Finset.Icc 2 N).attach, n.1 * f n.1 n.2 = N :=
        (Finset.mem_filter.mp hf).2
      rw [mem_partGe_iff]
      intro m hm
      have hm_pos := Nat.Partition.le_of_mem_parts hm
      have hm_lt : 0 < m := Nat.Partition.parts_pos _ hm
      have hcnt : partMult ((partitionEquivMultiplicity N).symm (toVec f hf_sum)) m ≠ 0 :=
        (partMult_pos_iff.mpr hm).ne'
      let i : Fin N := ⟨m - 1, by omega⟩
      have hi1 : i.val + 1 = m := Nat.sub_add_cancel hm_lt
      have heq := partMult_partitionEquivMultiplicity_symm N (toVec f hf_sum) i
      dsimp only [toVec] at heq
      rw [hi1] at heq
      by_contra hlt
      have hnot : m ∉ Finset.Icc 2 N := by rw [Finset.mem_Icc]; omega
      rw [dite_eq_right hnot] at heq
      exact hcnt heq
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range]
      exact ⟨fun n _ ↦ Nat.lt_succ_of_le (partMult_le X n), hX_sum X hX⟩
    · intro f hf
      have hf_sum : ∑ n ∈ (Finset.Icc 2 N).attach, n.1 * f n.1 n.2 = N :=
        (Finset.mem_filter.mp hf).2
      ext n hn
      have hn1 : 1 ≤ n := by have := Finset.mem_Icc.mp hn; omega
      have hnN : n ≤ N := by have := Finset.mem_Icc.mp hn; omega
      let i : Fin N := ⟨n - 1, by omega⟩
      have hi1 : i.val + 1 = n := Nat.sub_add_cancel hn1
      have heq := partMult_partitionEquivMultiplicity_symm N (toVec f hf_sum) i
      dsimp only [toVec] at heq
      rw [hi1, dite_eq_left hn] at heq
      exact heq
    · intro X hX
      let Y := (partitionEquivMultiplicity N).symm (toVec (fun n _ ↦ partMult X n) (hX_sum X hX))
      change Y = X
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        rw [Multiset.count_eq_zero.mpr (fun h ↦ (Y.parts_pos h).ne' rfl),
          Multiset.count_eq_zero.mpr (fun h ↦ (X.parts_pos h).ne' rfl)]
      · by_cases hmN : m ≤ N
        · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
          let i : Fin N := ⟨m - 1, by omega⟩
          have hi1 : i.val + 1 = m := Nat.sub_add_cancel hm1
          have h1 := partMult_partitionEquivMultiplicity_symm N
            (toVec (fun n _ ↦ partMult X n) (hX_sum X hX)) i
          change partMult Y (i.val + 1) = (toVec (fun n _ ↦ partMult X n) (hX_sum X hX)).1 i at h1
          dsimp only [toVec] at h1
          rw [hi1] at h1
          rw [← partMult_def, ← partMult_def]
          by_cases hm2 : m ∈ Finset.Icc 2 N
          · rw [dite_eq_left hm2] at h1; exact h1
          · rw [dite_eq_right hm2] at h1
            have hcnt : partMult X m = 0 := by
              rw [mem_partGe_iff] at hX
              rw [partMult_def, Multiset.count_eq_zero]
              intro hmem
              exact hm2 (Finset.mem_Icc.mpr ⟨hX m hmem, hmN⟩)
            rw [h1, hcnt]
        · have hmgt : N < m := lt_of_not_ge hmN
          rw [← partMult_def, ← partMult_def, partMult_eq_zero_of_lt hmgt,
            partMult_eq_zero_of_lt hmgt]
    · intro f hf
      have hf_sum : ∑ n ∈ (Finset.Icc 2 N).attach, n.1 * f n.1 n.2 = N :=
        (Finset.mem_filter.mp hf).2
      let X : Nat.Partition N := (partitionEquivMultiplicity N).symm (toVec f hf_sum)
      have hX_mem : X ∈ partGe 2 N := by
        rw [mem_partGe_iff]; intro m hm
        have hm_pos := Nat.Partition.le_of_mem_parts hm
        have hm_lt : 0 < m := Nat.Partition.parts_pos _ hm
        let i : Fin N := ⟨m - 1, by omega⟩
        have hi1 : i.val + 1 = m := Nat.sub_add_cancel hm_lt
        have heq := partMult_partitionEquivMultiplicity_symm N (toVec f hf_sum) i
        dsimp only [toVec] at heq
        rw [hi1] at heq
        by_contra hlt
        have hnot : m ∉ Finset.Icc 2 N := by rw [Finset.mem_Icc]; omega
        rw [dite_eq_right hnot] at heq
        exact (partMult_pos_iff.mpr hm).ne' heq
      have hmult : ∀ n (hn : n ∈ Finset.Icc 2 N), partMult X n = f n hn := fun n hn ↦ by
        have hn1 : 1 ≤ n := by have := Finset.mem_Icc.mp hn; omega
        have hnN : n ≤ N := by have := Finset.mem_Icc.mp hn; omega
        let i : Fin N := ⟨n - 1, by omega⟩
        have heq := partMult_partitionEquivMultiplicity_symm N (toVec f hf_sum) i
        dsimp only [toVec] at heq
        rw [Nat.sub_add_cancel hn1, dite_eq_left hn] at heq
        exact heq
      rw [partGammaWeight_def, ← Finset.prod_mul_distrib]
      have hsupp_sub : X.parts.toFinset ⊆ Finset.Icc 2 N := fun n hn ↦
        Finset.mem_Icc.mpr ⟨(mem_partGe_iff.mp hX_mem) n (Multiset.mem_toFinset.mp hn),
          Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn)⟩
      let F : ℕ → ℂ := fun n ↦
        if hn : n ∈ Finset.Icc 2 N then a n ^ f n hn / ((f n hn).factorial : ℂ) else 1
      have hlhs_att :
          (∏ n ∈ (Finset.Icc 2 N).attach, a n.1 ^ f n.1 n.2 / ((f n.1 n.2).factorial : ℂ)) =
            ∏ n ∈ Finset.Icc 2 N, F n := by
        rw [← Finset.prod_attach (Finset.Icc 2 N) F]
        refine Finset.prod_congr rfl fun n _ ↦ by dsimp only [F]; rw [dite_eq_left n.2]
      rw [prod_partSupp_eq X (fun n k ↦
          gammaExpansionCoeff n k * ((x + y) ^ n - x ^ n - y ^ n) ^ k), hlhs_att]
      symm
      rw [Finset.prod_subset hsupp_sub (fun n _ hn' ↦ by
        rw [Multiset.mem_toFinset] at hn'
        rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', gammaExpansionCoeff_zero_right,
          pow_zero, mul_one])]
      refine Finset.prod_congr rfl fun n hne ↦ ?_
      dsimp only [F]
      rw [dite_eq_left hne, ← hmult n hne]
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hne).1
      dsimp only [a]; rw [ite_eq_right (by omega), gammaExpansionCoeff_def]
      have hsign : (-1 : ℂ) ^ (partMult X n * (n + 1)) = ((-1 : ℂ) ^ (n + 1)) ^ partMult X n := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow, div_pow, mul_pow, hsign]
      ring
  have hts_eq := congrArg (PowerSeries.coeff N)
    ((TauCeti.taylorSeries_congr hgerm).trans hrhs_ts)
  rw [hlhs_coeff, coeff_mul_one_add_X_pow_mul _ _ le_rfl, htrunc_eq, hpoly_coeff] at hts_eq
  exact hts_eq

/-- Partition-indexed homogeneous power series expansion of `nielsenBetaProd`:
for $x, y \in \mathbb{C}$ with $\|x\| < 1$, $\|y\| < 1$, and $\|x + y\| < 1$,
$$1 + \sum_{N = 2}^{\infty} \sum_{X \in \mathcal{P}_2(N)}
  \left(\prod_{(\alpha, \beta) \in \mathrm{Supp}(X)} D_{\alpha, \beta} P_\alpha(x, y)^\beta\right)
  = f(x, y).$$ -/
theorem hasSum_nielsenBetaProd_partGe {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hxy : ‖x + y‖ < 1) :
    HasSum (fun N : ℕ ↦
      ∑ X ∈ partGe 2 (N + 2),
        partGammaWeight X * ∏ ab ∈ partSupp X, ((x + y) ^ ab.1 - x ^ ab.1 - y ^ ab.1) ^ ab.2)
      (nielsenBetaProd x y - 1) := by
  let m : ℝ := max (‖x‖) (max (‖y‖) (‖x + y‖))
  have hm0 : 0 ≤ m := le_max_of_le_left (norm_nonneg x)
  have hm1 : m < 1 := max_lt hx (max_lt hy hxy)
  have h1r : ∃ r : ℝ, 1 < r ∧ r * ‖x‖ < 1 ∧ r * ‖y‖ < 1 ∧ r * ‖x + y‖ < 1 := by
    by_cases hm_eq : m = 0
    · refine ⟨2, by norm_num, ?_, ?_, ?_⟩
      · have : ‖x‖ = 0 := le_antisymm (hm_eq ▸ le_max_left _ _) (norm_nonneg x)
        simp [this]
      · have : ‖y‖ = 0 := le_antisymm
          (hm_eq ▸ le_max_of_le_right (le_max_left _ _)) (norm_nonneg y)
        simp [this]
      · have : ‖x + y‖ = 0 := le_antisymm
          (hm_eq ▸ le_max_of_le_right (le_max_right _ _)) (norm_nonneg _)
        simp [this]
    · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm_eq)
      refine ⟨(1 + m⁻¹) / 2, ?_, ?_, ?_, ?_⟩
      · have : 1 < m⁻¹ := by rw [← one_div]; exact one_lt_one_div hm_pos hm1
        linarith
      · have hx_le : ‖x‖ ≤ m := le_max_left _ _
        calc ((1 + m⁻¹) / 2) * ‖x‖ ≤ ((1 + m⁻¹) / 2) * m :=
              mul_le_mul_of_nonneg_left hx_le (by positivity)
          _ = (m + 1) / 2 := by field_simp [hm_pos.ne']
          _ < 1 := by linarith
      · have hy_le : ‖y‖ ≤ m := le_max_of_le_right (le_max_left _ _)
        calc ((1 + m⁻¹) / 2) * ‖y‖ ≤ ((1 + m⁻¹) / 2) * m :=
              mul_le_mul_of_nonneg_left hy_le (by positivity)
          _ = (m + 1) / 2 := by field_simp [hm_pos.ne']
          _ < 1 := by linarith
      · have hxy_le : ‖x + y‖ ≤ m := le_max_of_le_right (le_max_right _ _)
        calc ((1 + m⁻¹) / 2) * ‖x + y‖ ≤ ((1 + m⁻¹) / 2) * m :=
              mul_le_mul_of_nonneg_left hxy_le (by positivity)
          _ = (m + 1) / 2 := by field_simp [hm_pos.ne']
          _ < 1 := by linarith
  obtain ⟨r, hr1, hrx, hry, hrxy⟩ := h1r
  have hr0 : 0 < r := by linarith
  have hbeta := hasFPowerSeriesOnBall_betaIntegral_ray x y hr0 hrx hry
  have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff hr0 |>.mpr hr1
  have hsum_beta : HasSum (betaRayCoeff x y) (Complex.betaIntegral (1 + x) (1 + y)) := by
    have hs := hbeta.hasSum h1_mem
    change HasSum (fun N ↦ betaRayCoeff x y N) (Complex.betaIntegral (1 + x) (1 + y))
    dsimp only [betaRayCoeff]
    simpa only [zero_add, sub_zero, one_mul, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, one_pow, mul_one] using hs
  have hsum_shift : HasSum (fun N : ℕ ↦ if N = 0 then 0 else (x + y) * betaRayCoeff x y (N - 1))
      ((x + y) * Complex.betaIntegral (1 + x) (1 + y)) := by
    refine (Nat.succ_injective.hasSum_iff
      (f := fun N : ℕ ↦ if N = 0 then 0 else (x + y) * betaRayCoeff x y (N - 1))
      fun N hN ↦ ?_).mp ?_
    · rcases N with _ | N
      · exact ite_eq_left rfl
      · exact absurd ⟨N, rfl⟩ hN
    · exact (hsum_beta.mul_left (x + y)).congr_fun fun i ↦ by simp [Function.comp_apply]
  have hsum_full := hsum_beta.add hsum_shift
  rw [show Complex.betaIntegral (1 + x) (1 + y) + (x + y) * Complex.betaIntegral (1 + x) (1 + y) =
      nielsenBetaProd x y by rw [nielsenBetaProd_def]; ring] at hsum_full
  have hsum_tail := (hasSum_nat_add_iff' 2).mpr hsum_full
  have h01 : (∑ i ∈ Finset.range 2, (betaRayCoeff x y i +
      if i = 0 then 0 else (x + y) * betaRayCoeff x y (i - 1))) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0_val : betaRayCoeff x y 0 = 1 := by
      simp only [betaRayCoeff, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero,
        lzIntegral_zero_zero, Complex.ofReal_one]
    have h1_val : betaRayCoeff x y 1 + (x + y) * 1 = 0 := by
      have h := betaRayCoeff_add_lin x y (N := 1) le_rfl
      simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty] at h
      simpa only [h0_val] using h
    simp only [↓reduceIte, add_zero, Nat.one_ne_zero, Nat.sub_self, h0_val]
    rw [h1_val, add_zero]
  rw [h01] at hsum_tail
  refine hsum_tail.congr_fun fun N ↦ ?_
  rw [ite_eq_right (by omega : N + 2 ≠ 0),
    betaRayCoeff_add_lin x y (by omega : 1 ≤ N + 2),
    taylorSeries_nielsenBetaProd_ray_eq x y (N + 2) (by omega)]

/-- Polynomial degree-$N$ partition identity in `MvPolynomial (Fin 2) ℂ`: for every $N \ge 2$,
$$\sum_{X \in \mathcal{P}_2(N)} \left(\prod_{(\alpha, \beta) \in \mathrm{Supp}(X)}
    D_{\alpha, \beta}\right) P_\alpha(x, y)^\beta
  = \sum_{j=1}^{N-1} Lz(N - j, j) x^{N - j} y^j.$$ -/
theorem sum_partGe_two_poly_eq_nielsenLz {N : ℕ} (hN : 2 ≤ N) :
    (∑ X ∈ partGe 2 N,
      MvPolynomial.C (partGammaWeight X) *
        ∏ ab ∈ partSupp X,
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly ab.1)) ^ ab.2) =
      ∑ j ∈ Finset.Icc 1 (N - 1),
        MvPolynomial.C (nielsenLz (N - j) j : ℂ) *
          MvPolynomial.X 0 ^ (N - j) * MvPolynomial.X 1 ^ j := by
  refine MvPolynomial.funext fun v ↦ ?_
  simp only [map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    MvPolynomial.eval_map, symmetricDiffPoly_def, map_sub, map_add, MvPolynomial.eval₂_X]
  have h1 : (∑ X ∈ partGe 2 N,
      partGammaWeight X * ∏ ab ∈ partSupp X,
        ((v 0 + v 1) ^ ab.1 - v 0 ^ ab.1 - v 1 ^ ab.1) ^ ab.2) =
      ∑ j ∈ Finset.Icc 1 (N - 1),
        (nielsenLz (N - j) j : ℂ) * v 0 ^ (N - j) * v 1 ^ j := by
    exact (taylorSeries_nielsenBetaProd_ray_eq (v 0) (v 1) N hN).symm
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Finset.sum_congr rfl fun X _ ↦ ?_
    congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring

end EquationTwoAndThree

section TheoremSeven

private lemma partGammaWeight_mul_partBinomCoeff_eq {b N : ℕ} {X : Nat.Partition N} :
    partGammaWeight X * (partBinomCoeff b X : ℂ) =
      (partitionCoeff b X : ℂ) * ∏ ab ∈ partSupp X, riemannZeta (ab.1 : ℂ) ^ ab.2 := by
  rw [partGammaWeight_def, partitionCoeff_def]
  have hsupp_split :
      (∏ ab ∈ partSupp X, gammaExpansionCoeff ab.1 ab.2) =
        (-1 : ℂ) ^ (N + X.parts.card) *
          (∏ n ∈ X.parts.toFinset,
            (((X.parts.count n).factorial * n ^ X.parts.count n : ℚ)⁻¹ : ℂ)) *
          ∏ ab ∈ partSupp X, riemannZeta (ab.1 : ℂ) ^ ab.2 := by
    have hrew : (∏ ab ∈ partSupp X, gammaExpansionCoeff ab.1 ab.2) =
        ∏ ab ∈ partSupp X,
          ((-1 : ℂ) ^ (ab.1 * ab.2 + ab.2) *
            (((ab.2.factorial : ℂ) * (ab.1 : ℂ) ^ ab.2)⁻¹) *
            riemannZeta (ab.1 : ℂ) ^ ab.2) := by
      refine Finset.prod_congr rfl fun ab _ ↦ ?_
      rw [gammaExpansionCoeff_def, div_eq_mul_inv, mul_add, mul_one, mul_comm ab.2 ab.1]
      ring
    rw [hrew, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib, sum_partSupp_mul_eq X, sum_partSupp_snd_eq X, partNorm_def,
      prod_partSupp_eq X (fun n k ↦ (((k.factorial : ℂ) * (n : ℂ) ^ k)⁻¹))]
    congr 2
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    push_cast; rfl
  rw [hsupp_split]
  push_cast
  ring

/-- Complex partition-represented relation for all positive integers $a, b \ge 1$:
$$(Lz(a, b) : \mathbb{C}) = \sum_{X \in \mathcal{P}_2(a + b)} c_b(X)
  \prod_{(n, k) \in \mathrm{Supp}(X)} \zeta(n)^k.$$ -/
theorem ofReal_nielsenLz_eq_sum_partitionCoeff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (nielsenLz a b : ℂ) =
      ∑ X ∈ partGe 2 (a + b),
        (partitionCoeff b X : ℂ) * ∏ ab ∈ partSupp X, riemannZeta (ab.1 : ℂ) ^ ab.2 := by
  have hpoly := congrArg
    (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b))
    (sum_partGe_two_poly_eq_nielsenLz (N := a + b) (by omega))
  have hrhs : (∑ j ∈ Finset.Icc 1 (a + b - 1),
      MvPolynomial.C (nielsenLz (a + b - j) j : ℂ) *
        MvPolynomial.X (0 : Fin 2) ^ (a + b - j) * MvPolynomial.X 1 ^ j).coeff
        (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) = (nielsenLz a b : ℂ) := by
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 (a + b - 1),
        (MvPolynomial.C (nielsenLz (a + b - j) j : ℂ) *
            MvPolynomial.X (0 : Fin 2) ^ (a + b - j) * MvPolynomial.X 1 ^ j).coeff
            (Finsupp.single 0 a + Finsupp.single 1 b) =
          if j = b then (nielsenLz (a + b - j) j : ℂ) else 0 := fun j hj ↦ by
      have hhj := Finset.mem_Icc.mp hj
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) (a + b - j) + Finsupp.single 1 j =
          Finsupp.single 0 a + Finsupp.single 1 b ↔ j = b := by
        constructor
        · intro heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
          simpa using h1
        · intro heq; subst heq; rw [Nat.add_sub_cancel]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    refine (Finset.sum_congr rfl hterm).trans ?_
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨hb, by omega⟩), Nat.add_sub_cancel]
  have hlhs : (∑ X ∈ partGe 2 (a + b), MvPolynomial.C (partGammaWeight X) *
        ∏ ab ∈ partSupp X,
          (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly ab.1)) ^ ab.2).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) =
      ∑ X ∈ partGe 2 (a + b),
        (partitionCoeff b X : ℂ) * ∏ ab ∈ partSupp X, riemannZeta (ab.1 : ℂ) ^ ab.2 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [MvPolynomial.coeff_C_mul, ← partGammaWeight_mul_partBinomCoeff_eq]
    congr 1
    rw [prod_partSupp_eq X (fun n k ↦
        (MvPolynomial.map (Int.castRingHom ℂ) (symmetricDiffPoly n)) ^ k)]
    simp_rw [← map_pow]
    rw [← map_prod (MvPolynomial.map (Int.castRingHom ℂ)), MvPolynomial.coeff_map,
      Int.coe_castRingHom]
    have hcoeff :
        (∏ x ∈ X.parts.toFinset, symmetricDiffPoly x ^ partMult X x).coeff
            (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) =
          (partBinomCoeff b X : ℤ) := by
      simp_rw [partMult_def]
      rw [show Finsupp.single (0 : Fin 2) a = Finsupp.single (0 : Fin 2) ((a + b) - b) by
        rw [Nat.add_sub_cancel]]
      exact (intCast_partBinomCoeff b X).symm
    rw [hcoeff]
    rfl
  exact (hlhs.symm.trans (hpoly.trans hrhs)).symm

/-- Real unfiltered partition-represented relation over $\mathcal{P}_2(a + b)$: for all
positive integers $a, b \ge 1$,
$$Lz(a, b) = \sum_{X \in \mathcal{P}_2(a + b)} c_b(X)
  \prod_{(n, k) \in \mathrm{Supp}(X)} (\mathrm{Re}\,\zeta(n))^k.$$ -/
theorem nielsenLz_eq_sum_partitionCoeff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      ∑ X ∈ partGe 2 (a + b),
        (partitionCoeff b X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2 := by
  apply Complex.ofReal_injective
  rw [ofReal_nielsenLz_eq_sum_partitionCoeff ha hb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [mem_partGe_iff] at hX
  rw [Complex.ofReal_mul, Complex.ofReal_ratCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun ab hab ↦ ?_
  rw [Complex.ofReal_pow]
  congr 1
  have hab2 : 2 ≤ ab.1 := hX ab.1 (partMult_pos_iff.mp (mem_partSupp_iff.mp hab).1)
  exact (Harmonic.coe_re_riemannZeta_nat hab2).symm

/-- Partition-represented relation with right norm cutoff $\|X\| \le b$, for all positive
integers $a, b \ge 1$:
$$Lz(a, b) = \sum_{X \in \mathcal{P}_2(a + b),\, \|X\| \le b} c_b(X)
  \prod_{(n, k) \in \mathrm{Supp}(X)} (\mathrm{Re}\,\zeta(n))^k.$$ -/
theorem nielsenLz_eq_sum_partitionCoeff_le_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      ∑ X ∈ (partGe 2 (a + b)).filter (fun X ↦ partNorm X ≤ b),
        (partitionCoeff b X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2 := by
  rw [nielsenLz_eq_sum_partitionCoeff ha hb]
  refine (Finset.sum_filter_of_ne fun X hX hne ↦ ?_).symm
  rw [mem_partGe_iff] at hX
  by_contra hnot
  have hgt : b < X.parts.card := by rw [partNorm_def] at hnot; omega
  have h0 : partBinomCoeff b X = 0 := partBinomCoeff_eq_zero_of_lt hX hgt
  have hc0 : partitionCoeff b X = 0 := by rw [partitionCoeff_def, h0]; simp
  exact hne (by simp [hc0])

/-- Sharp symmetric cutoff partition-represented relation for all positive integers $a, b \ge 1$:
$$Lz(a, b) = \sum_{X \in \mathcal{P}_2(a + b),\, \|X\| \le \min(a, b)} c_b(X)
  \prod_{(n, k) \in \mathrm{Supp}(X)} (\mathrm{Re}\,\zeta(n))^k.$$ -/
theorem nielsenLz_eq_sum_partitionCoeff_le_min {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    nielsenLz a b =
      ∑ X ∈ (partGe 2 (a + b)).filter (fun X ↦ partNorm X ≤ min a b),
        (partitionCoeff b X : ℝ) * ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2 := by
  rw [nielsenLz_eq_sum_partitionCoeff ha hb]
  refine (Finset.sum_filter_of_ne fun X hX hne ↦ ?_).symm
  rw [mem_partGe_iff] at hX
  rw [le_min_iff]
  by_contra hnot
  rcases not_and_or.mp hnot with h1 | h2
  · have hgt : a + b - X.parts.card < b := by rw [partNorm_def] at h1; omega
    have h0 : partBinomCoeff b X = 0 := partBinomCoeff_eq_zero_of_gt hX hgt
    have hc0 : partitionCoeff b X = 0 := by rw [partitionCoeff_def, h0]; simp
    exact hne (by simp [hc0])
  · have hgt : b < X.parts.card := by rw [partNorm_def] at h2; omega
    have h0 : partBinomCoeff b X = 0 := partBinomCoeff_eq_zero_of_lt hX hgt
    have hc0 : partitionCoeff b X = 0 := by rw [partitionCoeff_def, h0]; simp
    exact hne (by simp [hc0])

end TheoremSeven

end Papers.arxiv_2101_03421
