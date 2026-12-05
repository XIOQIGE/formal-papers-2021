module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2109_12163.Defs
public import Papers.arxiv_2109_12163.NonlinearSaddle

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Nonlinear Saddle Appendix B: Smooth Basis KEIGs and Bivariate Expansions

Formalization of Appendix B (`main.tex` lines 1208--1247) of Bollt and Ross (*Is the Finite-Time
Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms:
- Smooth global basis eigenfunctions `saddleSmoothBasisKEIG n r` on `saddleDomain`
  (`ContDiff ℝ ⊤`, exact `saddleFlow` equivariance, and `IsKoopmanPDE` with eigenvalue `n - r`),
  sign-aware bridges to `saddleKEIGReal` on `{0 < y < 1}` and `{-1 < y < 0}`, and Appendix B
  examples.
- Corrected `(1 - y^2)^{-1/2}` and `(1 - y^2)^{-3/2}` Taylor expansions and refutation of the
  erroneous Appendix B truncations.
- Infinite KEIG series for `y` and any monomial `x^n y^q`, `MvPolynomial (Fin 2) ℝ`, and
  absolutely majorized convergent bivariate power series on `|y| < 1 / √2`.
-/

public section

open Filter Set Topology
open scoped Asymptotics ContDiff

namespace Papers.arxiv_2109_12163

section AppendixBSeries

private lemma sq_lt_one_of_abs_lt_one {y : ℝ} (hy : |y| < 1) : y ^ 2 < 1 := by
  have h := abs_lt.mp hy
  nlinarith [sq_abs y]

private lemma abs_lt_one_of_sq_lt_one {y : ℝ} (hy : y ^ 2 < 1) : |y| < 1 := by
  rw [← sq_abs] at hy
  nlinarith [abs_nonneg y]

private lemma one_sub_sq_ge_three_fourths {y : ℝ} (hy : y ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    (3 / 4 : ℝ) ≤ 1 - y ^ 2 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  nlinarith [sq_abs y, (abs_lt.mp hy).1, (abs_lt.mp hy).2]

private lemma isBigO_const_mul_pow_le {a b : ℕ} (hab : b ≤ a) (c : ℝ) :
    (fun y : ℝ ↦ c * y ^ a) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ b) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    show |y| ^ a = |y| ^ b * |y| ^ (a - b) by rw [← pow_add, Nat.add_sub_cancel' hab]]
  have hle : |y| ^ (a - b) ≤ 1 := pow_le_one₀ (abs_nonneg y) hy.le
  calc |c| * (|y| ^ b * |y| ^ (a - b)) = |c| * |y| ^ b * |y| ^ (a - b) := by ring
    _ ≤ |c| * |y| ^ b * 1 :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg c) (pow_nonneg (abs_nonneg y) b))
    _ = |c| * |y| ^ b := mul_one _

private lemma isBigO_pow_le {a b : ℕ} (hab : b ≤ a) :
    (fun y : ℝ ↦ y ^ a) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ b) := by
  simpa only [one_mul] using isBigO_const_mul_pow_le hab 1

private lemma not_isBigO_const_mul_pow {m n : ℕ} (hmn : m < n) {c : ℝ} (hc : c ≠ 0) :
    ¬ ((fun y : ℝ ↦ c * y ^ m) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ n)) := by
  intro h
  rw [Asymptotics.isBigO_iff] at h
  rcases h with ⟨C, hC⟩
  have hdiff : n - m ≠ 0 := Nat.sub_ne_zero_of_lt hmn
  have h1 : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), |c| ≤ C * |y| ^ (n - m) := by
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow] at hy
    have hym : 0 < |y| ^ m := pow_pos (abs_pos.mpr hy0) m
    have hpow : |y| ^ n = |y| ^ (n - m) * |y| ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn.le]
    rw [hpow, ← mul_assoc] at hy
    exact le_of_mul_le_mul_right hy hym
  have htend : Tendsto (fun y : ℝ ↦ C * |y| ^ (n - m)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ C * |y| ^ (n - m)) :=
      continuous_const.mul (continuous_abs.pow (n - m))
    have h0 : C * |(0 : ℝ)| ^ (n - m) = 0 := by
      rw [abs_zero, zero_pow hdiff, mul_zero]
    simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hc (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend h1))

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiffOn_one_sub_sq_saddleDomain :
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - p 1 ^ 2) saddleDomain :=
  (contDiff_const.sub ((contDiff_coord 1).pow 2)).contDiffOn

private lemma sq_lt_half_of_abs_lt_inv_sqrt_two {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    y ^ 2 < 1 / 2 := by
  have h1 : |y| ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
    sq_lt_sq' ((neg_lt_zero.mpr (by positivity)).trans_le (abs_nonneg y)) hy
  rw [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
  exact h1

private lemma abs_lt_one_of_abs_lt_inv_sqrt_two {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    |y| < 1 :=
  abs_lt_one_of_sq_lt_one (lt_trans (sq_lt_half_of_abs_lt_inv_sqrt_two hy) (by norm_num))

/-- Smooth global Koopman eigenfunction basis on `saddleDomain` from Appendix B (`main.tex` line
1217), normalized without the `3^{r/2}` factor: `ψ_{n, r}(x, y) = x^n (y / √(1 - y^2))^r`. -/
noncomputable def saddleSmoothBasisKEIG (n r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 ^ n * (p 1 / Real.sqrt (1 - p 1 ^ 2)) ^ r

theorem saddleSmoothBasisKEIG_def (n r : ℕ) :
    saddleSmoothBasisKEIG n r = fun p : EuclideanSpace ℝ (Fin 2) ↦
      p 0 ^ n * (p 1 / Real.sqrt (1 - p 1 ^ 2)) ^ r := by rfl

@[simp]
theorem saddleSmoothBasisKEIG_apply (n r : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleSmoothBasisKEIG n r p = p 0 ^ n * (p 1 / Real.sqrt (1 - p 1 ^ 2)) ^ r := by rfl

/-- Each `saddleSmoothBasisKEIG n r` is real-analytic (`ContDiff ℝ ⊤`) on `saddleDomain`. -/
theorem contDiffOn_saddleSmoothBasisKEIG (n r : ℕ) :
    ContDiffOn ℝ ⊤ (saddleSmoothBasisKEIG n r) saddleDomain := by
  have hfun : saddleSmoothBasisKEIG n r = fun p : EuclideanSpace ℝ (Fin 2) ↦
      p 0 ^ n * (p 1 / Real.sqrt (1 - p 1 ^ 2)) ^ r := by ext p; rfl
  rw [hfun]
  have h0 : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ n) saddleDomain :=
    ((contDiff_coord 0).pow n).contDiffOn
  have hsqrt : ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - p 1 ^ 2)) saddleDomain :=
    contDiffOn_one_sub_sq_saddleDomain.sqrt
      (fun p hp ↦ (one_sub_sq_pos_of_mem_saddleDomain hp).ne')
  have hdiv : ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 / Real.sqrt (1 - p 1 ^ 2)) saddleDomain :=
    ((contDiff_coord 1).contDiffOn).div hsqrt
      (fun p hp ↦ (Real.sqrt_pos.mpr (one_sub_sq_pos_of_mem_saddleDomain hp)).ne')
  exact h0.mul (hdiv.pow r)

theorem differentiableAt_saddleSmoothBasisKEIG (n r : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) :
    DifferentiableAt ℝ (saddleSmoothBasisKEIG n r) p :=
  ((contDiffOn_saddleSmoothBasisKEIG n r).differentiableOn (by simp)).differentiableAt
    (isOpen_saddleDomain.mem_nhds hp)

private lemma coordOne_div_sqrt_saddleFlow {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (t : ℝ) :
    saddleFlow t p 1 / Real.sqrt (1 - saddleFlow t p 1 ^ 2) =
      Real.exp (-t) * (p 1 / Real.sqrt (1 - p 1 ^ 2)) := by
  set y : ℝ := p 1
  set D : ℝ := (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2
  have hD : 0 < D := saddleDenom_pos (mem_saddleDomain_iff.mp hp) t
  have h1y : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_mem_saddleDomain hp
  have h1sub : 1 - (y / Real.sqrt D) ^ 2 = (1 - y ^ 2) * Real.exp (2 * t) / D := by
    rw [div_pow, Real.sq_sqrt hD.le]; field_simp [hD.ne']; ring
  have hsqrt_exp : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
    rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos t).le]
  rw [saddleFlow_apply_one]
  change y / Real.sqrt D / Real.sqrt (1 - (y / Real.sqrt D) ^ 2) =
    Real.exp (-t) * (y / Real.sqrt (1 - y ^ 2))
  rw [h1sub, Real.sqrt_div (mul_nonneg h1y.le (Real.exp_pos (2 * t)).le), Real.sqrt_mul h1y.le,
    hsqrt_exp, Real.exp_neg]
  field_simp [h1y.ne', (Real.exp_pos t).ne', (Real.sqrt_pos.mpr hD).ne']

/-- Exact flow equivariance of `saddleSmoothBasisKEIG n r` along `saddleFlow` on
`saddleDomain`. -/
theorem saddleSmoothBasisKEIG_saddleFlow (n r : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (t : ℝ) :
    saddleSmoothBasisKEIG n r (saddleFlow t p) =
      Real.exp (((n : ℝ) - r) * t) * saddleSmoothBasisKEIG n r p := by
  rw [saddleSmoothBasisKEIG_apply, saddleSmoothBasisKEIG_apply, saddleFlow_apply_zero,
    coordOne_div_sqrt_saddleFlow hp t, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h1 : Real.exp ((n : ℝ) * t) * Real.exp ((r : ℝ) * (-t)) =
      Real.exp (((n : ℝ) - r) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (p 0 ^ n * (p 1 / Real.sqrt (1 - p 1 ^ 2)) ^ r) * h1

/-- `saddleSmoothBasisKEIG n r` solves the Koopman PDE on all of `saddleDomain` with eigenvalue
`n - r`. -/
theorem isKoopmanPDE_saddleSmoothBasisKEIG (n r : ℕ) :
    IsKoopmanPDE saddleField saddleDomain ((n : ℝ) - r) (saddleSmoothBasisKEIG n r) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  refine isKoopmanPDE_at_of_orbit_realExp (γ := fun t ↦ saddleFlow t p)
    (saddleFlow_zero p) ?_ (differentiableAt_saddleSmoothBasisKEIG n r hp)
    (Eventually.of_forall fun t ↦ saddleSmoothBasisKEIG_saddleFlow n r hp t)
  simpa only [saddleFlow_zero] using hasDerivAt_saddleFlow hp 0

private lemma saddleRatio_eq_three_mul_sq {y : ℝ} (hy : |y| < 1) :
    saddleRatio y = 3 * (y / Real.sqrt (1 - y ^ 2)) ^ 2 := by
  have hy2 : y ^ 2 < 1 := sq_lt_one_of_abs_lt_one hy
  have h1y : 0 < 1 - y ^ 2 := sub_pos.mpr hy2
  rw [saddleRatio_apply, div_pow, Real.sq_sqrt h1y.le]
  ring

private lemma pow_zpow_sub_eq {a : ℝ} (ha : a ≠ 0) (n r : ℕ) :
    a ^ n * a ^ ((r : ℤ) - n) = a ^ r := by
  rw [← zpow_natCast a n, ← zpow_add₀ ha]
  have : (n : ℤ) + ((r : ℤ) - n) = r := by ring
  rw [this, zpow_natCast]

/-- Bridge between Appendix B's `saddleKEIGReal (fun s ↦ s^n) (n - r)` and
`saddleSmoothBasisKEIG n r` on `{0 < y < 1}` (up to `√3 ^ r`). -/
theorem saddleKEIGReal_pow_eq_saddleSmoothBasisKEIG_of_pos (n r : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : 0 < p 1) (hp1 : p 1 < 1) :
    saddleKEIGReal (fun s ↦ s ^ n) ((n : ℝ) - r) p =
      Real.sqrt 3 ^ r * saddleSmoothBasisKEIG n r p := by
  have hdom : p ∈ saddleDomain := by rw [mem_saddleDomain_iff, abs_of_pos hp0]; exact hp1
  have h1y : 0 < 1 - p 1 ^ 2 := one_sub_sq_pos_of_mem_saddleDomain hdom
  set w : ℝ := p 1 / Real.sqrt (1 - p 1 ^ 2)
  have hw_pos : 0 < w := div_pos hp0 (Real.sqrt_pos.mpr h1y)
  have hR : saddleRatio (p 1) = 3 * w ^ 2 :=
    saddleRatio_eq_three_mul_sq (mem_saddleDomain_iff.mp hdom)
  have hsqrtR : Real.sqrt (saddleRatio (p 1)) = Real.sqrt 3 * w := by
    rw [hR, Real.sqrt_mul (by norm_num), Real.sqrt_sq hw_pos.le]
  have hinv : saddleInvariant p = p 0 * (Real.sqrt 3 * w) := by
    rw [saddleInvariant_apply, hsqrtR]
  have hrpow : (3 * w ^ 2) ^ (-((n : ℝ) - r) / 2) =
      Real.sqrt 3 ^ ((r : ℤ) - n) * w ^ ((r : ℤ) - n) := by
    have h3 : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hsq : 3 * w ^ 2 = (Real.sqrt 3 * w) ^ 2 := by rw [mul_pow, ← h3]
    rw [hsq, ← Real.rpow_natCast (Real.sqrt 3 * w) 2,
      ← Real.rpow_mul (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hw_pos).le,
      show ((2 : ℕ) : ℝ) * (-((n : ℝ) - r) / 2) = (((r : ℤ) - n : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, mul_zpow]
  rw [saddleKEIGReal_apply, hinv, hR, hrpow, mul_pow, mul_pow, saddleSmoothBasisKEIG_apply]
  have h3pow := pow_zpow_sub_eq (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' n r
  have hwpow := pow_zpow_sub_eq hw_pos.ne' n r
  calc (p 0 ^ n * (Real.sqrt 3 ^ n * w ^ n)) *
        (Real.sqrt 3 ^ ((r : ℤ) - n) * w ^ ((r : ℤ) - n))
      = (Real.sqrt 3 ^ n * Real.sqrt 3 ^ ((r : ℤ) - n)) *
          (p 0 ^ n * (w ^ n * w ^ ((r : ℤ) - n))) := by ring
    _ = Real.sqrt 3 ^ r * (p 0 ^ n * w ^ r) := by rw [h3pow, hwpow]

/-- Sign-flipped bridge on `{-1 < y < 0}`: `saddleKEIGReal` acquires `(-1)^r` relative to
`saddleSmoothBasisKEIG n r`. -/
theorem saddleKEIGReal_pow_eq_saddleSmoothBasisKEIG_of_neg (n r : ℕ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : -1 < p 1) (hp1 : p 1 < 0) :
    saddleKEIGReal (fun s ↦ s ^ n) ((n : ℝ) - r) p =
      (-1 : ℝ) ^ r * Real.sqrt 3 ^ r * saddleSmoothBasisKEIG n r p := by
  have hdom : p ∈ saddleDomain := by rw [mem_saddleDomain_iff, abs_of_neg hp1]; linarith
  have h1y : 0 < 1 - p 1 ^ 2 := one_sub_sq_pos_of_mem_saddleDomain hdom
  set w : ℝ := p 1 / Real.sqrt (1 - p 1 ^ 2)
  have hw_neg : w < 0 := div_neg_of_neg_of_pos hp1 (Real.sqrt_pos.mpr h1y)
  have hnw_pos : 0 < -w := neg_pos.mpr hw_neg
  have hR : saddleRatio (p 1) = 3 * (-w) ^ 2 := by
    rw [saddleRatio_eq_three_mul_sq (mem_saddleDomain_iff.mp hdom), neg_sq]
  have hsqrtR : Real.sqrt (saddleRatio (p 1)) = Real.sqrt 3 * (-w) := by
    rw [hR, Real.sqrt_mul (by norm_num), Real.sqrt_sq hnw_pos.le]
  have hinv : saddleInvariant p = p 0 * (Real.sqrt 3 * (-w)) := by
    rw [saddleInvariant_apply, hsqrtR]
  have hrpow : (3 * (-w) ^ 2) ^ (-((n : ℝ) - r) / 2) =
      Real.sqrt 3 ^ ((r : ℤ) - n) * (-w) ^ ((r : ℤ) - n) := by
    have h3 : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have hsq : 3 * (-w) ^ 2 = (Real.sqrt 3 * (-w)) ^ 2 := by rw [mul_pow, ← h3]
    rw [hsq, ← Real.rpow_natCast (Real.sqrt 3 * (-w)) 2,
      ← Real.rpow_mul (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hnw_pos).le,
      show ((2 : ℕ) : ℝ) * (-((n : ℝ) - r) / 2) = (((r : ℤ) - n : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, mul_zpow]
  rw [saddleKEIGReal_apply, hinv, hR, hrpow, mul_pow, mul_pow, saddleSmoothBasisKEIG_apply]
  have h3pow := pow_zpow_sub_eq (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' n r
  have hnwpow := pow_zpow_sub_eq hnw_pos.ne' n r
  have hnegw : (-w) ^ r = (-1 : ℝ) ^ r * w ^ r := by
    rw [show -w = (-1 : ℝ) * w by ring, mul_pow]
  calc (p 0 ^ n * (Real.sqrt 3 ^ n * (-w) ^ n)) *
        (Real.sqrt 3 ^ ((r : ℤ) - n) * (-w) ^ ((r : ℤ) - n))
      = (Real.sqrt 3 ^ n * Real.sqrt 3 ^ ((r : ℤ) - n)) *
          (p 0 ^ n * ((-w) ^ n * (-w) ^ ((r : ℤ) - n))) := by ring
    _ = Real.sqrt 3 ^ r * (p 0 ^ n * ((-1 : ℝ) ^ r * w ^ r)) := by rw [h3pow, hnwpow, hnegw]
    _ = (-1 : ℝ) ^ r * Real.sqrt 3 ^ r * (p 0 ^ n * w ^ r) := by ring

/-- Verification of Appendix B (`main.tex` lines 1223--1229 and 1232) for `saddleSmoothBasisKEIG`
on `saddleDomain`. -/
theorem saddleSmoothBasisKEIG_appendixB_examples {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) :
    saddleSmoothBasisKEIG 1 0 p = p 0 ∧
    saddleSmoothBasisKEIG 2 0 p = p 0 ^ 2 ∧
    (∀ n : ℕ, saddleSmoothBasisKEIG n 0 p = p 0 ^ n) ∧
    Real.sqrt 3 * saddleSmoothBasisKEIG 1 1 p = p 0 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    Real.sqrt 3 * saddleSmoothBasisKEIG 2 1 p = p 0 ^ 2 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    3 * saddleSmoothBasisKEIG 2 2 p = p 0 ^ 2 * p 1 ^ 2 * (3 / (1 - p 1 ^ 2)) ∧
    Real.sqrt 3 * saddleSmoothBasisKEIG 0 1 p = p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    Real.sqrt 3 ^ 3 * saddleSmoothBasisKEIG 0 3 p =
      p 1 ^ 3 * (3 / (1 - p 1 ^ 2)) ^ (3 / 2 : ℝ) := by
  have h1y : 0 < 1 - p 1 ^ 2 := one_sub_sq_pos_of_mem_saddleDomain hp
  have hsqrt3 : Real.sqrt 3 * (p 1 / Real.sqrt (1 - p 1 ^ 2)) =
      p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) := by
    rw [Real.sqrt_div (by norm_num)]; ring
  have h3_rpow : Real.sqrt 3 ^ 3 / Real.sqrt (1 - p 1 ^ 2) ^ 3 =
      (3 / (1 - p 1 ^ 2)) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by norm_num) h1y.le]
    have hnum : (3 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 3 ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
    have hden : (1 - p 1 ^ 2) ^ (3 / 2 : ℝ) = Real.sqrt (1 - p 1 ^ 2) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 - p 1 ^ 2) ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul h1y.le]; congr 1; norm_num
    rw [hnum, hden]
  refine ⟨by simp, by simp, fun n ↦ by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [saddleSmoothBasisKEIG_apply, pow_one, pow_one]
    calc Real.sqrt 3 * (p 0 * (p 1 / Real.sqrt (1 - p 1 ^ 2)))
        = p 0 * (Real.sqrt 3 * (p 1 / Real.sqrt (1 - p 1 ^ 2))) := by ring
      _ = p 0 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) := by rw [hsqrt3]; ring
  · rw [saddleSmoothBasisKEIG_apply, pow_one]
    calc Real.sqrt 3 * (p 0 ^ 2 * (p 1 / Real.sqrt (1 - p 1 ^ 2)))
        = p 0 ^ 2 * (Real.sqrt 3 * (p 1 / Real.sqrt (1 - p 1 ^ 2))) := by ring
      _ = p 0 ^ 2 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) := by rw [hsqrt3]; ring
  · rw [saddleSmoothBasisKEIG_apply, div_pow, Real.sq_sqrt h1y.le]; ring
  · rw [saddleSmoothBasisKEIG_apply, pow_zero, one_mul, pow_one]; exact hsqrt3
  · rw [saddleSmoothBasisKEIG_apply, pow_zero, one_mul, div_pow, ← h3_rpow]; ring

/-- Verification of Appendix B (`main.tex` lines 1223--1229 and 1232) for `saddleKEIGReal` on
`{0 < y < 1}`. -/
theorem saddleKEIGReal_appendixB_examples {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 1) (hp1 : p 1 < 1) :
    saddleKEIGReal (fun s ↦ s ^ 1) 1 p = p 0 ∧
    saddleKEIGReal (fun s ↦ s ^ 2) 2 p = p 0 ^ 2 ∧
    (∀ n : ℕ, saddleKEIGReal (fun s ↦ s ^ n) n p = p 0 ^ n) ∧
    saddleKEIGReal (fun s ↦ s ^ 1) 0 p = p 0 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    saddleKEIGReal (fun s ↦ s ^ 2) 1 p = p 0 ^ 2 * p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    saddleKEIGReal (fun s ↦ s ^ 2) 0 p = p 0 ^ 2 * p 1 ^ 2 * (3 / (1 - p 1 ^ 2)) ∧
    saddleKEIGReal (fun s ↦ s ^ 0) (-1) p = p 1 * Real.sqrt (3 / (1 - p 1 ^ 2)) ∧
    saddleKEIGReal (fun s ↦ s ^ 0) (-3) p =
      p 1 ^ 3 * (3 / (1 - p 1 ^ 2)) ^ (3 / 2 : ℝ) := by
  have hdom : p ∈ saddleDomain := by rw [mem_saddleDomain_iff, abs_of_pos hp0]; exact hp1
  have hex := saddleSmoothBasisKEIG_appendixB_examples hdom
  have hbr : ∀ n r : ℕ, saddleKEIGReal (fun s ↦ s ^ n) ((n : ℝ) - r) p =
      Real.sqrt 3 ^ r * saddleSmoothBasisKEIG n r p :=
    fun n r ↦ saddleKEIGReal_pow_eq_saddleSmoothBasisKEIG_of_pos n r hp0 hp1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hbr 1 0
    rw [show ((1 : ℕ) : ℝ) - (0 : ℕ) = 1 by norm_num, pow_zero, one_mul] at h
    exact h.trans hex.1
  · have h := hbr 2 0
    rw [show ((2 : ℕ) : ℝ) - (0 : ℕ) = 2 by norm_num, pow_zero, one_mul] at h
    exact h.trans hex.2.1
  · intro n
    have h := hbr n 0
    rw [show ((n : ℕ) : ℝ) - (0 : ℕ) = n by simp, pow_zero, one_mul] at h
    exact h.trans (hex.2.2.1 n)
  · have h := hbr 1 1
    rw [show ((1 : ℕ) : ℝ) - (1 : ℕ) = 0 by norm_num, pow_one] at h
    exact h.trans hex.2.2.2.1
  · have h := hbr 2 1
    rw [show ((2 : ℕ) : ℝ) - (1 : ℕ) = 1 by norm_num, pow_one] at h
    exact h.trans hex.2.2.2.2.1
  · have h := hbr 2 2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show ((2 : ℕ) : ℝ) - (2 : ℕ) = 0 by norm_num, h3] at h
    exact h.trans hex.2.2.2.2.2.1
  · have h := hbr 0 1
    rw [show ((0 : ℕ) : ℝ) - (1 : ℕ) = -1 by norm_num, pow_one] at h
    exact h.trans hex.2.2.2.2.2.2.1
  · have h := hbr 0 3
    rw [show ((0 : ℕ) : ℝ) - (3 : ℕ) = -3 by norm_num] at h
    exact h.trans hex.2.2.2.2.2.2.2

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-1 / 2 : ℝ) = (Real.sqrt a)⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq_inv_pow {a : ℝ} (ha : 0 < a) :
    a ^ (-3 / 2 : ℝ) = (Real.sqrt a ^ 3)⁻¹ := by
  rw [show (-3 / 2 : ℝ) = -(((1 / 2 : ℝ) * ((3 : ℕ) : ℝ))) by norm_num, Real.rpow_neg ha.le,
    Real.rpow_mul ha.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]

/-- Corrected Appendix B (`main.tex` line 1231):
`(1 - y^2)^{-1/2} = 1 + (1/2)y^2 + (3/8)y^4 + (5/16)y^6 + O(y^8)`. -/
theorem isBigO_one_sub_sq_rpow_neg_half :
    (fun y : ℝ ↦ (1 - y ^ 2) ^ (-1 / 2 : ℝ) -
        (1 + (1 / 2 : ℝ) * y ^ 2 + (3 / 8 : ℝ) * y ^ 4 + (5 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  let P : ℝ → ℝ := fun y ↦ 1 + (1 / 2 : ℝ) * y ^ 2 + (3 / 8 : ℝ) * y ^ 4 + (5 / 16 : ℝ) * y ^ 6
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  have h34 : (3 / 4 : ℝ) ≤ 1 - y ^ 2 := one_sub_sq_ge_three_fourths hy
  have hpos : 0 < 1 - y ^ 2 := by linarith
  have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - y ^ 2) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hP_pos : 1 ≤ P y := by
    dsimp only [P]
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have hy6 : 0 ≤ y ^ 6 := by positivity
    linarith
  have hden_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - y ^ 2) * (1 + Real.sqrt (1 - y ^ 2) * P y) := by
    have h1 : 1 ≤ 1 + Real.sqrt (1 - y ^ 2) * P y := by
      have : 0 ≤ Real.sqrt (1 - y ^ 2) * P y := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      linarith
    calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (1 - y ^ 2) * (1 + Real.sqrt (1 - y ^ 2) * P y) :=
        mul_le_mul hs_ge h1 (by norm_num) (Real.sqrt_nonneg _)
  have heq : (1 - y ^ 2) ^ (-1 / 2 : ℝ) - P y =
      (1 - (1 - y ^ 2) * P y ^ 2) /
        (Real.sqrt (1 - y ^ 2) * (1 + Real.sqrt (1 - y ^ 2) * P y)) := by
    rw [rpow_neg_half_eq_inv_sqrt hpos]
    have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hpos.le
    have hden_ne : Real.sqrt (1 - y ^ 2) * (1 + Real.sqrt (1 - y ^ 2) * P y) ≠ 0 := by linarith
    field_simp [(Real.sqrt_pos.mpr hpos).ne', hden_ne]
    linear_combination -P y ^ 2 * hsq
  have hnum_eq : 1 - (1 - y ^ 2) * P y ^ 2 =
      y ^ 8 * ((35 / 64 : ℝ) + (7 / 32 : ℝ) * y ^ 2 + (35 / 256 : ℝ) * y ^ 4 +
        (25 / 256 : ℝ) * y ^ 6) := by
    dsimp only [P]; ring
  have hy2 : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 1 := ⟨sq_nonneg y, by linarith⟩
  have hy4 : 0 ≤ y ^ 4 ∧ y ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hy6 : 0 ≤ y ^ 6 ∧ y ^ 6 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hq_le : |(35 / 64 : ℝ) + (7 / 32 : ℝ) * y ^ 2 + (35 / 256 : ℝ) * y ^ 4 +
      (25 / 256 : ℝ) * y ^ 6| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, hnum_eq, abs_div, abs_mul,
    abs_of_pos (lt_of_lt_of_le (by norm_num) hden_ge)]
  calc |y ^ 8| * _ / (Real.sqrt (1 - y ^ 2) * (1 + Real.sqrt (1 - y ^ 2) * P y))
      ≤ |y ^ 8| * 2 / (1 / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_le (abs_nonneg _))
          (by norm_num) hden_ge
    _ = 4 * |y ^ 8| := by ring

/-- Corrected Appendix B (`main.tex` line 1234):
`(1 - y^2)^{-3/2} = 1 + (3/2)y^2 + (15/8)y^4 + (35/16)y^6 + O(y^8)`. -/
theorem isBigO_one_sub_sq_rpow_neg_three_halves :
    (fun y : ℝ ↦ (1 - y ^ 2) ^ (-3 / 2 : ℝ) -
        (1 + (3 / 2 : ℝ) * y ^ 2 + (15 / 8 : ℝ) * y ^ 4 + (35 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ y ^ 8) := by
  let R : ℝ → ℝ := fun y ↦ 1 + (3 / 2 : ℝ) * y ^ 2 + (15 / 8 : ℝ) * y ^ 4 + (35 / 16 : ℝ) * y ^ 6
  rw [Asymptotics.isBigO_iff]
  refine ⟨160, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  have h34 : (3 / 4 : ℝ) ≤ 1 - y ^ 2 := one_sub_sq_ge_three_fourths hy
  have hpos : 0 < 1 - y ^ 2 := by linarith
  have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - y ^ 2) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hs3_ge : (1 / 8 : ℝ) ≤ Real.sqrt (1 - y ^ 2) ^ 3 := by
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.sqrt (1 - y ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge 3
  have hR_pos : 1 ≤ R y := by
    dsimp only [R]
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have hy6 : 0 ≤ y ^ 6 := by positivity
    linarith
  have hden_ge : (1 / 8 : ℝ) ≤
      Real.sqrt (1 - y ^ 2) ^ 3 * (1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y) := by
    have h1 : 1 ≤ 1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y := by
      have : 0 ≤ Real.sqrt (1 - y ^ 2) ^ 3 * R y :=
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3) (by linarith)
      linarith
    calc (1 / 8 : ℝ) = (1 / 8 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (1 - y ^ 2) ^ 3 * (1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y) :=
        mul_le_mul hs3_ge h1 (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) 3)
  have heq : (1 - y ^ 2) ^ (-3 / 2 : ℝ) - R y =
      (1 - (1 - y ^ 2) ^ 3 * R y ^ 2) /
        (Real.sqrt (1 - y ^ 2) ^ 3 * (1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y)) := by
    rw [rpow_neg_three_halves_eq_inv_pow hpos]
    have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hpos.le
    have hpow6 : Real.sqrt (1 - y ^ 2) ^ 6 = (1 - y ^ 2) ^ 3 := by
      calc Real.sqrt (1 - y ^ 2) ^ 6 = (Real.sqrt (1 - y ^ 2) ^ 2) ^ 3 := by ring
        _ = (1 - y ^ 2) ^ 3 := by rw [hsq]
    have hden_ne : Real.sqrt (1 - y ^ 2) ^ 3 * (1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y) ≠ 0 := by
      linarith
    field_simp [(pow_pos (Real.sqrt_pos.mpr hpos) 3).ne', hden_ne]
    linear_combination -R y ^ 2 * hpow6
  have hnum_eq : 1 - (1 - y ^ 2) ^ 3 * R y ^ 2 =
      y ^ 8 * ((315 / 64 : ℝ) - (63 / 32 : ℝ) * y ^ 2 - (105 / 256 : ℝ) * y ^ 4 -
        (45 / 256 : ℝ) * y ^ 6 - (1575 / 256 : ℝ) * y ^ 8 +
        (1225 / 256 : ℝ) * y ^ 10) := by
    dsimp only [R]; ring
  have hy2 : 0 ≤ y ^ 2 ∧ y ^ 2 ≤ 1 := ⟨sq_nonneg y, by linarith⟩
  have hy4 : 0 ≤ y ^ 4 ∧ y ^ 4 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hy6 : 0 ≤ y ^ 6 ∧ y ^ 6 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hy8 : 0 ≤ y ^ 8 ∧ y ^ 8 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hy10 : 0 ≤ y ^ 10 ∧ y ^ 10 ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hq_le : |(315 / 64 : ℝ) - (63 / 32 : ℝ) * y ^ 2 - (105 / 256 : ℝ) * y ^ 4 -
      (45 / 256 : ℝ) * y ^ 6 - (1575 / 256 : ℝ) * y ^ 8 +
      (1225 / 256 : ℝ) * y ^ 10| ≤ 20 := by
    rw [abs_le]; constructor <;> linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, hnum_eq, abs_div, abs_mul,
    abs_of_pos (lt_of_lt_of_le (by norm_num) hden_ge)]
  calc |y ^ 8| * _ / (Real.sqrt (1 - y ^ 2) ^ 3 * (1 + Real.sqrt (1 - y ^ 2) ^ 3 * R y))
      ≤ |y ^ 8| * 20 / (1 / 8) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_le (abs_nonneg _))
          (by norm_num) hden_ge
    _ = 160 * |y ^ 8| := by ring

/-- Exposure of Erratum #6 in Appendix B (`main.tex` lines 1231 and 1234): the paper's
`-1/8, +1/16` and `+3/8, -1/16` truncations fail even at order `O(y^6)` (and hence `O(y^8)`). -/
theorem appendixB_taylor_erratum :
    ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (-1 / 2 : ℝ) -
        (1 + (1 / 2 : ℝ) * y ^ 2 - (1 / 8 : ℝ) * y ^ 4 + (1 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
        (fun y : ℝ ↦ y ^ 6)) ∧
    ¬ ((fun y : ℝ ↦ (1 - y ^ 2) ^ (-3 / 2 : ℝ) -
        (1 + (3 / 2 : ℝ) * y ^ 2 + (3 / 8 : ℝ) * y ^ 4 - (1 / 16 : ℝ) * y ^ 6)) =O[𝓝 (0 : ℝ)]
        (fun y : ℝ ↦ y ^ 6)) := by
  have hy86 : (fun y : ℝ ↦ y ^ 8) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 6) :=
    isBigO_pow_le (by norm_num : 6 ≤ 8)
  constructor
  · intro hbad
    have hdiff := hbad.sub (isBigO_one_sub_sq_rpow_neg_half.trans hy86)
    have hy6 : (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 6) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 6) :=
      Asymptotics.isBigO_const_mul_self _ _ _
    have hlead : (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 4) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6) :=
      (hdiff.sub hy6).congr' (Eventually.of_forall fun y ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact not_isBigO_const_mul_pow (by norm_num : 4 < 6) (by norm_num : (1 / 2 : ℝ) ≠ 0) hlead
  · intro hbad
    have hdiff := hbad.sub (isBigO_one_sub_sq_rpow_neg_three_halves.trans hy86)
    have hy6 : (fun y : ℝ ↦ (9 / 4 : ℝ) * y ^ 6) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ 6) :=
      Asymptotics.isBigO_const_mul_self _ _ _
    have hlead : (fun y : ℝ ↦ (3 / 2 : ℝ) * y ^ 4) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 6) :=
      (hdiff.sub hy6).congr' (Eventually.of_forall fun y ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact not_isBigO_const_mul_pow (by norm_num : 4 < 6) (by norm_num : (3 / 2 : ℝ) ≠ 0) hlead

private lemma binomialSeries_apply_const_real (a u : ℝ) (m : ℕ) :
    binomialSeries ℝ a m (fun _ ↦ u) = Ring.choose a m * u ^ m := by
  rw [binomialSeries_apply, smul_eq_mul]
  congr 1
  simp [List.ofFn_const, List.prod_replicate]

private lemma hasSum_one_add_rpow_of_abs_lt_one (a : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun m : ℕ ↦ Ring.choose a m * u ^ m) ((1 + u) ^ a) := by
  have hue : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hu
  have hpow := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub hue
  refine hpow.congr_fun fun m ↦ ?_
  simp only [sub_zero, binomialSeries_apply_const_real]

private lemma hasSum_one_sub_sq_pow_basis (q : ℕ) {y : ℝ} (hy : |y| < 1 / Real.sqrt 2) :
    HasSum (fun m : ℕ ↦ Ring.choose (-(q : ℝ) / 2) m *
        (y / Real.sqrt (1 - y ^ 2)) ^ (q + 2 * m)) (y ^ q) := by
  have hy2 : y ^ 2 < 1 / 2 := sq_lt_half_of_abs_lt_inv_sqrt_two hy
  have h1y : 0 < 1 - y ^ 2 := by linarith
  set w : ℝ := y / Real.sqrt (1 - y ^ 2)
  set u : ℝ := y ^ 2 / (1 - y ^ 2)
  have hu_nonneg : 0 ≤ u := div_nonneg (sq_nonneg y) h1y.le
  have hu_lt : |u| < 1 := by
    rw [abs_of_nonneg hu_nonneg, div_lt_one h1y]; linarith
  have h1u : 1 + u = (1 - y ^ 2)⁻¹ := by dsimp only [u]; field_simp [h1y.ne']; ring
  have hw2 : w ^ 2 = u := by dsimp only [w, u]; rw [div_pow, Real.sq_sqrt h1y.le]
  have hbin := (hasSum_one_add_rpow_of_abs_lt_one (-(q : ℝ) / 2) hu_lt).mul_left (w ^ q)
  have hval : w ^ q * (1 + u) ^ (-(q : ℝ) / 2) = y ^ q := by
    rw [h1u, Real.inv_rpow h1y.le, show -(q : ℝ) / 2 = -((1 / 2 : ℝ) * (q : ℕ)) by ring,
      Real.rpow_neg h1y.le, inv_inv, Real.rpow_mul h1y.le, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast]
    dsimp only [w]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero q (Real.sqrt_pos.mpr h1y).ne')]
  rw [hval] at hbin
  refine hbin.congr_fun fun m ↦ ?_
  rw [pow_add, pow_mul, hw2]; ring

/-- Exact generalized binomial KEIG expansion of any monomial `x^n y^q` on `{|y| < 1 / √2}`. -/
theorem hasSum_monomial_saddleSmoothBasisKEIG (n q : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun m : ℕ ↦ Ring.choose (-(q : ℝ) / 2) m * saddleSmoothBasisKEIG n (q + 2 * m) p)
      (p 0 ^ n * p 1 ^ q) := by
  have h := (hasSum_one_sub_sq_pow_basis q hp).mul_left (p 0 ^ n)
  refine h.congr_fun fun m ↦ ?_
  rw [saddleSmoothBasisKEIG_apply]; ring

/-- Exact corrected infinite KEIG series for `y` on `{|y| < 1 / √2}` (Appendix B, `main.tex` line
1240). -/
theorem hasSum_coordOne_saddleSmoothBasisKEIG {p : EuclideanSpace ℝ (Fin 2)}
    (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun m : ℕ ↦ Ring.choose (-1 / 2 : ℝ) m * saddleSmoothBasisKEIG 0 (1 + 2 * m) p)
      (p 1) := by
  simpa using hasSum_monomial_saddleSmoothBasisKEIG 0 1 hp

/-- Bridge of the `y` series on `0 < y < 1 / √2` to `saddleKEIGReal` (Appendix B, `main.tex` line
1240). -/
theorem hasSum_coordOne_saddleKEIGReal {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 1) (hp1 : p 1 < 1 / Real.sqrt 2) :
    HasSum (fun m : ℕ ↦ Ring.choose (-1 / 2 : ℝ) m *
        (3 : ℝ) ^ (-((1 + 2 * (m : ℝ)) / 2)) *
        saddleKEIGReal (fun _ ↦ 1) (-(1 + 2 * (m : ℝ))) p)
      (p 1) := by
  have hpabs : |p 1| < 1 / Real.sqrt 2 := by rwa [abs_of_pos hp0]
  have hp_lt1 : p 1 < 1 :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_one_of_abs_lt_inv_sqrt_two hpabs)
  have hsum := hasSum_coordOne_saddleSmoothBasisKEIG hpabs
  refine hsum.congr_fun fun m ↦ ?_
  have hbr := saddleKEIGReal_pow_eq_saddleSmoothBasisKEIG_of_pos 0 (1 + 2 * m) hp0 hp_lt1
  simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, pow_zero] at hbr
  rw [hbr]
  have hpow3 : (3 : ℝ) ^ (-((1 + 2 * (m : ℝ)) / 2)) * Real.sqrt 3 ^ (1 + 2 * m) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) (1 + 2 * m),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      show -((1 + 2 * (m : ℝ)) / 2) + 1 / 2 * ((1 + 2 * m : ℕ) : ℝ) = 0 by push_cast; ring,
      Real.rpow_zero]
  symm
  calc Ring.choose (-1 / 2 : ℝ) m * saddleSmoothBasisKEIG 0 (1 + 2 * m) p
      = Ring.choose (-1 / 2 : ℝ) m *
          ((3 : ℝ) ^ (-((1 + 2 * (m : ℝ)) / 2)) * Real.sqrt 3 ^ (1 + 2 * m)) *
          saddleSmoothBasisKEIG 0 (1 + 2 * m) p := by rw [hpow3, mul_one]
    _ = Ring.choose (-1 / 2 : ℝ) m * (3 : ℝ) ^ (-((1 + 2 * (m : ℝ)) / 2)) *
          (Real.sqrt 3 ^ (1 + 2 * m) * saddleSmoothBasisKEIG 0 (1 + 2 * m) p) := by ring

/-- Exact first three coefficients `1, -1/2, +3/8` of the corrected `y`-expansion (Appendix B,
`main.tex` line 1240), exposing the paper's `-2` and `+25/8` errors and refuting `O(y^5)`
accuracy of the literal line 1240 truncation. -/
theorem eq1240_coefficients_erratum :
    Ring.choose (-1 / 2 : ℝ) 0 = 1 ∧
    Ring.choose (-1 / 2 : ℝ) 1 = -1 / 2 ∧
    Ring.choose (-1 / 2 : ℝ) 2 = 3 / 8 ∧
    (-1 / 2 : ℝ) ≠ -2 ∧
    (3 / 8 : ℝ) ≠ 25 / 8 ∧
    ¬ ((fun y : ℝ ↦ y - (y * (1 - y ^ 2) ^ (-1 / 2 : ℝ) -
        2 * y ^ 3 * (1 - y ^ 2) ^ (-3 / 2 : ℝ) +
        (25 / 8 : ℝ) * y ^ 5 * (1 - y ^ 2) ^ (-5 / 2 : ℝ))) =O[𝓝 (0 : ℝ)]
        (fun y ↦ y ^ 5)) := by
  have h2 : Ring.choose (-1 / 2 : ℝ) 2 = 3 / 8 := by
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
    simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.smeval_mul,
      Polynomial.smeval_one, Polynomial.smeval_add, Polynomial.smeval_X,
      Polynomial.smeval_natCast, smul_eq_mul]
    norm_num
  refine ⟨Ring.choose_zero_right _, Ring.choose_one_right _, h2, by norm_num, by norm_num, ?_⟩
  intro hbad
  have h1 : (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (-1 / 2 : ℝ) - (y + (1 / 2 : ℝ) * y ^ 3)) =O[𝓝 (0 : ℝ)]
      (fun y ↦ y ^ 5) := by
    have h4 : (fun y : ℝ ↦ (1 - y ^ 2) ^ (-1 / 2 : ℝ) - (1 + (1 / 2 : ℝ) * y ^ 2)) =O[𝓝 (0 : ℝ)]
        (fun y ↦ y ^ 4) := by
      have hsub := (isBigO_one_sub_sq_rpow_neg_half.trans
        (isBigO_pow_le (by norm_num : 4 ≤ 8))).add
          (Asymptotics.isBigO_const_mul_self (3 / 8 : ℝ) (fun y : ℝ ↦ y ^ 4) (𝓝 0))
      refine (hsub.add (isBigO_const_mul_pow_le (by norm_num : 4 ≤ 6) (5 / 16 : ℝ))).congr'
        (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      ring
    have hm := (Asymptotics.isBigO_refl (fun y : ℝ ↦ y) (𝓝 0)).mul h4
    exact hm.congr' (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun y ↦ by ring)
  have h2O : (fun y : ℝ ↦ -2 * y ^ 3 * (1 - y ^ 2) ^ (-3 / 2 : ℝ) + 2 * y ^ 3) =O[𝓝 (0 : ℝ)]
      (fun y ↦ y ^ 5) := by
    have h2' : (fun y : ℝ ↦ (1 - y ^ 2) ^ (-3 / 2 : ℝ) - 1) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 2) := by
      have hsub := ((isBigO_one_sub_sq_rpow_neg_three_halves.trans
        (isBigO_pow_le (by norm_num : 2 ≤ 8))).add
          (isBigO_const_mul_pow_le (by norm_num : 2 ≤ 2) (3 / 2 : ℝ))).add
          (isBigO_const_mul_pow_le (by norm_num : 2 ≤ 4) (15 / 8 : ℝ))
      refine (hsub.add (isBigO_const_mul_pow_le (by norm_num : 2 ≤ 6) (35 / 16 : ℝ))).congr'
        (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      ring
    have hm := ((Asymptotics.isBigO_refl (fun y : ℝ ↦ -2 * y ^ 3) (𝓝 0)).mul h2').trans
      (Asymptotics.isBigO_const_mul_self (-2 : ℝ) (fun y : ℝ ↦ y ^ 5) (𝓝 0) |>.congr'
        (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun _ ↦ rfl))
    exact hm.congr' (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have h3O : (fun y : ℝ ↦ (25 / 8 : ℝ) * y ^ 5 * (1 - y ^ 2) ^ (-5 / 2 : ℝ)) =O[𝓝 (0 : ℝ)]
      (fun y ↦ y ^ 5) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨100, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    have h34 : (3 / 4 : ℝ) ≤ 1 - y ^ 2 := one_sub_sq_ge_three_fourths hy
    have hpos : 0 < 1 - y ^ 2 := by linarith
    have hrpow : (1 - y ^ 2) ^ (-5 / 2 : ℝ) ≤ 3 := by
      rw [show (-5 / 2 : ℝ) = -((5 / 2 : ℝ)) by ring, Real.rpow_neg hpos.le,
        ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
      have hle1 : 1 - y ^ 2 ≤ 1 := by linarith [sq_nonneg y]
      have hpow : (1 - y ^ 2) ^ ((3 : ℕ) : ℝ) ≤ (1 - y ^ 2) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by norm_num)
      rw [Real.rpow_natCast] at hpow
      have h3 : (27 / 64 : ℝ) ≤ (1 - y ^ 2) ^ 3 := by
        calc (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3 := by norm_num
          _ ≤ (1 - y ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h34 3
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 25 / 8),
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc (25 / 8 : ℝ) * |y ^ 5| * (1 - y ^ 2) ^ (-5 / 2 : ℝ)
        ≤ (25 / 8 : ℝ) * |y ^ 5| * 3 := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ ≤ 100 * |y ^ 5| := by linarith [abs_nonneg (y ^ 5)]
  have hsum := ((hbad.add h1).add h2O).add h3O
  have hlead : (fun y : ℝ ↦ (3 / 2 : ℝ) * y ^ 3) =O[𝓝 (0 : ℝ)] (fun y ↦ y ^ 5) :=
    hsum.congr' (Eventually.of_forall fun y ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  exact not_isBigO_const_mul_pow (by norm_num : 3 < 5) (by norm_num : (3 / 2 : ℝ) ≠ 0) hlead

private lemma ascPochhammer_smeval_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ (ascPochhammer ℕ m).smeval a := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma multichoose_nonneg {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ Ring.multichoose a m := by
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  suffices h : 0 ≤ (m.factorial : ℝ) * Ring.multichoose a m from nonneg_of_mul_nonneg_right h hfac
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  exact ascPochhammer_smeval_nonneg ha m

private lemma negOnePow_zsmul_nat (m : ℕ) (r : ℝ) :
    Int.negOnePow m • r = (-1 : ℝ) ^ m * r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ]
    ring

private lemma abs_choose_neg_half_nat (q m : ℕ) :
    |Ring.choose (-(q : ℝ) / 2) m| = Ring.choose (-(q : ℝ) / 2) m * (-1 : ℝ) ^ m := by
  have hneg : Ring.choose (-(q : ℝ) / 2) m =
      (-1 : ℝ) ^ m * Ring.multichoose ((q : ℝ) / 2) m := by
    have h := Ring.choose_neg' ((q : ℝ) / 2) m
    rw [show -((q : ℝ) / 2) = -(q : ℝ) / 2 by ring] at h
    rw [h, negOnePow_zsmul_nat]
  have hm : 0 ≤ Ring.multichoose ((q : ℝ) / 2) m := multichoose_nonneg (by positivity) m
  have h1 : Ring.choose (-(q : ℝ) / 2) m * (-1 : ℝ) ^ m =
      Ring.multichoose ((q : ℝ) / 2) m := by
    rw [hneg]
    calc ((-1 : ℝ) ^ m * Ring.multichoose ((q : ℝ) / 2) m) * (-1 : ℝ) ^ m
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * Ring.multichoose ((q : ℝ) / 2) m := by ring
      _ = 1 * Ring.multichoose ((q : ℝ) / 2) m := by rw [← mul_pow]; norm_num
      _ = Ring.multichoose ((q : ℝ) / 2) m := one_mul _
  rw [h1, hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hm]

/-- Exact majorant sum of absolute values for each monomial KEIG series on `{|y| < 1 / √2}`. -/
theorem hasSum_abs_monomial_saddleSmoothBasisKEIG (n q : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun m : ℕ ↦
        |Ring.choose (-(q : ℝ) / 2) m * saddleSmoothBasisKEIG n (q + 2 * m) p|)
      (|p 0| ^ n * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ q) := by
  have hy2 : p 1 ^ 2 < 1 / 2 := sq_lt_half_of_abs_lt_inv_sqrt_two hp
  have h1y : 0 < 1 - p 1 ^ 2 := by linarith
  have h12y : 0 < 1 - 2 * p 1 ^ 2 := by linarith
  set w : ℝ := p 1 / Real.sqrt (1 - p 1 ^ 2)
  set u : ℝ := p 1 ^ 2 / (1 - p 1 ^ 2)
  have hu_nonneg : 0 ≤ u := div_nonneg (sq_nonneg _) h1y.le
  have hnu_lt : |-u| < 1 := by
    rw [abs_neg, abs_of_nonneg hu_nonneg, div_lt_one h1y]; linarith
  have h1nu : 1 + (-u) = (1 - 2 * p 1 ^ 2) / (1 - p 1 ^ 2) := by
    dsimp only [u]; field_simp [h1y.ne']; ring
  have hw2 : w ^ 2 = u := by dsimp only [w, u]; rw [div_pow, Real.sq_sqrt h1y.le]
  have hbin := (hasSum_one_add_rpow_of_abs_lt_one (-(q : ℝ) / 2) hnu_lt).mul_left
    (|p 0| ^ n * |w| ^ q)
  have hval : |p 0| ^ n * |w| ^ q * (1 + (-u)) ^ (-(q : ℝ) / 2) =
      |p 0| ^ n * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ q := by
    have hpos_frac : 0 < (1 - 2 * p 1 ^ 2) / (1 - p 1 ^ 2) := div_pos h12y h1y
    rw [h1nu, show -(q : ℝ) / 2 = -((1 / 2 : ℝ) * (q : ℕ)) by ring,
      Real.rpow_neg hpos_frac.le, Real.rpow_mul hpos_frac.le, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast, Real.sqrt_div h12y.le, div_pow, inv_div]
    have hw_abs : |w| = |p 1| / Real.sqrt (1 - p 1 ^ 2) := by
      dsimp only [w]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr h1y)]
    rw [hw_abs, div_pow, div_pow]
    field_simp [(pow_pos (Real.sqrt_pos.mpr h1y) q).ne',
      (pow_pos (Real.sqrt_pos.mpr h12y) q).ne']
  rw [hval] at hbin
  refine hbin.congr_fun fun m ↦ ?_
  rw [saddleSmoothBasisKEIG_apply, abs_mul, abs_mul, abs_pow, abs_pow, abs_choose_neg_half_nat,
    pow_add, pow_mul, sq_abs, hw2]
  symm
  calc |p 0| ^ n * |w| ^ q * (Ring.choose (-(q : ℝ) / 2) m * (-u) ^ m)
      = |p 0| ^ n * |w| ^ q * (Ring.choose (-(q : ℝ) / 2) m * ((-1 : ℝ) ^ m * u ^ m)) := by
        rw [show -u = (-1 : ℝ) * u by ring, mul_pow]
    _ = Ring.choose (-(q : ℝ) / 2) m * (-1 : ℝ) ^ m * (|p 0| ^ n * (|w| ^ q * u ^ m)) := by
        ring

/-- Every convergent bivariate power series `∑' (k : ℕ × ℕ), a k.1 k.2 x^{k.1} y^{k.2}`
satisfying majorant summability on `{|y| < 1 / √2}` is summable as an explicit double series of
smooth Koopman eigenfunctions `saddleSmoothBasisKEIG`. -/
theorem summable_powerSeries_saddleSmoothBasisKEIG (a : ℕ → ℕ → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2)
    (ha : Summable (fun k : ℕ × ℕ ↦
      |a k.1 k.2| * |p 0| ^ k.1 * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ k.2)) :
    Summable (fun z : (ℕ × ℕ) × ℕ ↦
      a z.1.1 z.1.2 * Ring.choose (-(z.1.2 : ℝ) / 2) z.2 *
        saddleSmoothBasisKEIG z.1.1 (z.1.2 + 2 * z.2) p) := by
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hinner := (hasSum_abs_monomial_saddleSmoothBasisKEIG k.1 k.2 hp).mul_left |a k.1 k.2|
    refine hinner.summable.congr fun m ↦ ?_
    dsimp only
    simp only [Real.norm_eq_abs, mul_assoc, abs_mul]
  · have htsum : ∀ k : ℕ × ℕ,
        (∑' m : ℕ, ‖a k.1 k.2 * Ring.choose (-(k.2 : ℝ) / 2) m *
          saddleSmoothBasisKEIG k.1 (k.2 + 2 * m) p‖) =
          |a k.1 k.2| * |p 0| ^ k.1 * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ k.2 := fun k ↦ by
      have hinner := (hasSum_abs_monomial_saddleSmoothBasisKEIG k.1 k.2 hp).mul_left |a k.1 k.2|
      have h1 : (∑' m : ℕ, ‖a k.1 k.2 * Ring.choose (-(k.2 : ℝ) / 2) m *
            saddleSmoothBasisKEIG k.1 (k.2 + 2 * m) p‖) =
          ∑' m : ℕ, |a k.1 k.2| *
            |Ring.choose (-(k.2 : ℝ) / 2) m * saddleSmoothBasisKEIG k.1 (k.2 + 2 * m) p| := by
        refine tsum_congr fun m ↦ ?_
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      rw [h1, hinner.tsum_eq, mul_assoc]
    simpa only [htsum] using ha

/-- Exact `HasSum` expansion of a convergent bivariate power series into the double series of
smooth KEIGs `saddleSmoothBasisKEIG n (q + 2 m)` on `{|y| < 1 / √2}`. -/
theorem hasSum_powerSeries_saddleSmoothBasisKEIG (a : ℕ → ℕ → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2)
    (ha : Summable (fun k : ℕ × ℕ ↦
      |a k.1 k.2| * |p 0| ^ k.1 * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ k.2)) :
    HasSum (fun z : (ℕ × ℕ) × ℕ ↦
        a z.1.1 z.1.2 * Ring.choose (-(z.1.2 : ℝ) / 2) z.2 *
          saddleSmoothBasisKEIG z.1.1 (z.1.2 + 2 * z.2) p)
      (∑' k : ℕ × ℕ, a k.1 k.2 * p 0 ^ k.1 * p 1 ^ k.2) := by
  have hsum := summable_powerSeries_saddleSmoothBasisKEIG a hp ha
  have hfib := hsum.hasSum.prod_fiberwise fun k : ℕ × ℕ ↦ by
    have hm := (hasSum_monomial_saddleSmoothBasisKEIG k.1 k.2 hp).mul_left (a k.1 k.2)
    refine hm.congr_fun fun m ↦ ?_
    ring
  have htsum : (∑' k : ℕ × ℕ, a k.1 k.2 * p 0 ^ k.1 * p 1 ^ k.2) =
      ∑' z : (ℕ × ℕ) × ℕ,
        a z.1.1 z.1.2 * Ring.choose (-(z.1.2 : ℝ) / 2) z.2 *
          saddleSmoothBasisKEIG z.1.1 (z.1.2 + 2 * z.2) p :=
    (hfib.congr_fun fun k ↦ mul_assoc _ _ _).tsum_eq
  rw [htsum]
  exact hsum.hasSum

private def keigFiberEquiv (kr : ℕ × ℕ) :
    {m : ℕ // m ∈ Finset.range (kr.2 / 2 + 1)} ≃
      ((fun z : (ℕ × ℕ) × ℕ ↦ (z.1.1, z.1.2 + 2 * z.2)) ⁻¹' {kr}) where
  toFun x := ⟨((kr.1, kr.2 - 2 * x.1), x.1), by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    ext
    · rfl
    · have hm : x.1 ≤ kr.2 / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2)
      dsimp only
      omega⟩
  invFun z := ⟨z.1.2, by
    have hz := z.2
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have h2 : z.1.1.2 + 2 * z.1.2 = kr.2 := congrArg Prod.snd hz
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨⟨⟨n, q⟩, m⟩, hz⟩ := z
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have h1 : n = kr.1 := congrArg Prod.fst hz
    have h2 : q + 2 * m = kr.2 := congrArg Prod.snd hz
    subst h1
    apply Subtype.ext
    ext
    · rfl
    · dsimp only; omega
    · rfl

/-- Grouped `HasSum` over `(n, r) : ℕ × ℕ` writing any convergent bivariate power series
directly as `∑' (n, r), c(n, r) * saddleSmoothBasisKEIG n r p` on `{|y| < 1 / √2}`
(lines 1245--1246). -/
theorem hasSum_powerSeries_saddleSmoothBasisKEIG_grouped (a : ℕ → ℕ → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2)
    (ha : Summable (fun k : ℕ × ℕ ↦
      |a k.1 k.2| * |p 0| ^ k.1 * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ k.2)) :
    HasSum (fun kr : ℕ × ℕ ↦
        (∑ m ∈ Finset.range (kr.2 / 2 + 1),
          a kr.1 (kr.2 - 2 * m) * Ring.choose (-((kr.2 - 2 * m : ℕ) : ℝ) / 2) m) *
          saddleSmoothBasisKEIG kr.1 kr.2 p)
      (∑' k : ℕ × ℕ, a k.1 k.2 * p 0 ^ k.1 * p 1 ^ k.2) := by
  let π : (ℕ × ℕ) × ℕ → ℕ × ℕ := fun z ↦ (z.1.1, z.1.2 + 2 * z.2)
  have hfib := (hasSum_powerSeries_saddleSmoothBasisKEIG a hp ha).tsum_fiberwise π
  refine hfib.congr_fun fun kr ↦ ?_
  rw [← (keigFiberEquiv kr).tsum_eq, tsum_fintype]
  have hcoe : (∑ b : {m : ℕ // m ∈ Finset.range (kr.2 / 2 + 1)},
      a ((keigFiberEquiv kr b).1.1.1) ((keigFiberEquiv kr b).1.1.2) *
        Ring.choose (-((keigFiberEquiv kr b).1.1.2 : ℝ) / 2) (keigFiberEquiv kr b).1.2 *
        saddleSmoothBasisKEIG ((keigFiberEquiv kr b).1.1.1)
          ((keigFiberEquiv kr b).1.1.2 + 2 * (keigFiberEquiv kr b).1.2) p) =
      ∑ m ∈ Finset.range (kr.2 / 2 + 1),
        a kr.1 (kr.2 - 2 * m) * Ring.choose (-((kr.2 - 2 * m : ℕ) : ℝ) / 2) m *
          saddleSmoothBasisKEIG kr.1 kr.2 p := by
    calc (∑ b : {m : ℕ // m ∈ Finset.range (kr.2 / 2 + 1)},
        a ((keigFiberEquiv kr b).1.1.1) ((keigFiberEquiv kr b).1.1.2) *
          Ring.choose (-((keigFiberEquiv kr b).1.1.2 : ℝ) / 2) (keigFiberEquiv kr b).1.2 *
          saddleSmoothBasisKEIG ((keigFiberEquiv kr b).1.1.1)
            ((keigFiberEquiv kr b).1.1.2 + 2 * (keigFiberEquiv kr b).1.2) p)
        = ∑ b : {m : ℕ // m ∈ Finset.range (kr.2 / 2 + 1)},
            a kr.1 (kr.2 - 2 * b.1) * Ring.choose (-((kr.2 - 2 * b.1 : ℕ) : ℝ) / 2) b.1 *
              saddleSmoothBasisKEIG kr.1 kr.2 p := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hb : b.1 ≤ kr.2 / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp b.2)
          have hadd : (kr.2 - 2 * b.1) + 2 * b.1 = kr.2 := by omega
          change a kr.1 (kr.2 - 2 * b.1) * Ring.choose (-((kr.2 - 2 * b.1 : ℕ) : ℝ) / 2) b.1 *
              saddleSmoothBasisKEIG kr.1 ((kr.2 - 2 * b.1) + 2 * b.1) p = _
          rw [hadd]
      _ = ∑ m ∈ Finset.range (kr.2 / 2 + 1),
          a kr.1 (kr.2 - 2 * m) * Ring.choose (-((kr.2 - 2 * m : ℕ) : ℝ) / 2) m *
            saddleSmoothBasisKEIG kr.1 kr.2 p := by
          rw [Finset.sum_coe_sort (Finset.range (kr.2 / 2 + 1))
            (fun m ↦ a kr.1 (kr.2 - 2 * m) * Ring.choose (-((kr.2 - 2 * m : ℕ) : ℝ) / 2) m *
              saddleSmoothBasisKEIG kr.1 kr.2 p)]
  rw [hcoe, Finset.sum_mul]

/-- Every polynomial `P : MvPolynomial (Fin 2) ℝ` admits an explicit grouped `HasSum` expansion in
the smooth KEIG basis `saddleSmoothBasisKEIG` on `{|y| < 1 / √2}` (lines 1244--1245). -/
theorem hasSum_mvPolynomial_saddleSmoothBasisKEIG (P : MvPolynomial (Fin 2) ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : |p 1| < 1 / Real.sqrt 2) :
    HasSum (fun kr : ℕ × ℕ ↦
        (∑ m ∈ Finset.range (kr.2 / 2 + 1),
          P.coeff (Finsupp.equivFunOnFinite.symm ![kr.1, kr.2 - 2 * m]) *
            Ring.choose (-((kr.2 - 2 * m : ℕ) : ℝ) / 2) m) *
          saddleSmoothBasisKEIG kr.1 kr.2 p)
      (MvPolynomial.eval p P) := by
  let a : ℕ → ℕ → ℝ := fun n q ↦ P.coeff (Finsupp.equivFunOnFinite.symm ![n, q])
  let g : (Fin 2 →₀ ℕ) → ℕ × ℕ := fun d ↦ (d 0, d 1)
  have hg_inj : Function.Injective g := fun d₁ d₂ h ↦ by
    ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  let S : Finset (ℕ × ℕ) := P.support.image g
  have hzero : ∀ k : ℕ × ℕ, k ∉ S → a k.1 k.2 = 0 := fun k hk ↦ by
    by_contra hne
    apply hk
    rw [Finset.mem_image]
    refine ⟨Finsupp.equivFunOnFinite.symm ![k.1, k.2], P.mem_support_iff.mpr hne, ?_⟩
    ext <;> simp [g]
  have ha_sum : Summable (fun k : ℕ × ℕ ↦
      |a k.1 k.2| * |p 0| ^ k.1 * (|p 1| / Real.sqrt (1 - 2 * p 1 ^ 2)) ^ k.2) := by
    refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
    simp [hzero k hk]
  have hgrp := hasSum_powerSeries_saddleSmoothBasisKEIG_grouped a hp ha_sum
  have heval : (∑' k : ℕ × ℕ, a k.1 k.2 * p 0 ^ k.1 * p 1 ^ k.2) = MvPolynomial.eval p P := by
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_image (fun d₁ _ d₂ _ h ↦ hg_inj h), MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hd_eq : Finsupp.equivFunOnFinite.symm ![d 0, d 1] = d := by
        ext i; fin_cases i <;> simp
      have hcoeff : a (d 0) (d 1) = P.coeff d := by simp [a, hd_eq]
      dsimp only [g]
      rw [hcoeff, Fin.prod_univ_two]
      ring
    · intro k hk; simp [hzero k hk]
  simpa only [heval] using hgrp

end AppendixBSeries

end Papers.arxiv_2109_12163
