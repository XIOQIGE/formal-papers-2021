module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2102_02663.HyperBesselPhase

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 4: Theorem 2 (`\mathcal{J}_n` All-Orders Asymptotic Expansion)

This module proves Theorem 2 (`\ref{e23}`, `main.tex:360–398`) of R. B. Paris, *Asymptotics of
some integrals involving modified Bessel and hyper-Bessel functions* (`arXiv:2102.02663`),
building on `Papers.«arxiv-2102.02663».HyperBesselPhase`:

- Canonical real-analytic inverse factor `hyperBesselInvFactor` and all-orders coefficients
  `hyperBesselCoeffA` agreeing with repaired `A_0, \dots, A_4` (`hyperBesselRepairedA`).
- All-orders derivative expansion (`\ref{e22}`, `deriv_invTauJ_asymptotic`), all-orders Poincaré
  expansion (`theorem2_mathcalJ_hasPoincareExpansion`), order-5 expansion
  (`theorem2_mathcalJ_hasPoincareExpansion_five`), and 5-term explicit expansion
  (`theorem2_mathcalJ_explicit`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### 3. Truncated Power-Series Arithmetic and Theorem 2 (`\ref{e23}`) -/

private def truncPoly (N : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N, Polynomial.C (a k) * Polynomial.X ^ k

private lemma eval_truncPoly (N : ℕ) (a : ℕ → ℝ) (x : ℝ) : (truncPoly N a).eval x =
    ∑ k ∈ Finset.range N, a k * x ^ k := by
  change (Polynomial.evalRingHom x) (truncPoly N a) = _; rw [truncPoly, map_sum]; simp

private lemma coeff_truncPoly (N : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (truncPoly N a).coeff k = if k < N then a k else 0 := by simp [truncPoly]

private def truncMul (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

private def truncPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | j + 1 => truncMul (truncPow a j) a

private lemma truncPow_one (a : ℕ → ℝ) (k : ℕ) : truncPow a 1 k = a k := by
  simp [truncPow, truncMul]

private lemma coeff_truncPoly_pow (N : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    ∀ k < N, ((truncPoly N a) ^ j).coeff k = truncPow a j k := by
  induction j with
  | zero => intro k _; simp [truncPow, Polynomial.coeff_one]
  | succ j ih =>
    intro k hk; rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, truncPow, truncMul]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ih i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hk), coeff_truncPoly,
        ite_eq_left_iff.mpr (by omega)]

private lemma polynomial_dvd_pow_isBigO {P : Polynomial ℝ} {N : ℕ}
    (hP : ∀ k < N, P.coeff k = 0) : (fun x : ℝ ↦ P.eval x) =O[𝓝 0] (fun x ↦ x ^ N) := by
  obtain ⟨S, hS⟩ := Polynomial.X_pow_dvd_iff.mpr hP
  rw [show (fun x : ℝ ↦ P.eval x) = fun x ↦ x ^ N * S.eval x by
    ext x; rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]]
  simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ N) (𝓝 0)).mul
    (Asymptotics.isBigO_const_of_tendsto ((by simp_rw [Polynomial.eval_eq_sum_range]; fun_prop :
      Continuous fun x : ℝ ↦ S.eval x).tendsto 0) (one_ne_zero : (1 : ℝ) ≠ 0))

private lemma truncPoly_mul_sub_isBigO (N : ℕ) (a b : ℕ → ℝ) : (fun x : ℝ ↦
    (truncPoly N a).eval x * (truncPoly N b).eval x - (truncPoly N (truncMul a b)).eval x)
      =O[𝓝 0] (fun x ↦ x ^ N) := by
  refine (polynomial_dvd_pow_isBigO (P := truncPoly N a * truncPoly N b -
      truncPoly N (truncMul a b)) fun k hk ↦ ?_).congr_left fun _ ↦ by simp
  rw [Polynomial.coeff_sub, coeff_truncPoly, ite_eq_left_iff.mpr (by omega), sub_eq_zero,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_truncPoly, coeff_truncPoly, ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]

private lemma isBigO_pow_of_le {N M : ℕ} (hNM : N ≤ M) :
    (fun x : ℝ ↦ x ^ M) =O[𝓝 0] (fun x ↦ x ^ N) :=
  Asymptotics.isBigO_iff.mpr ⟨1, eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
    fun x hx ↦ by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; simpa [one_mul,
      Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg x) hx.le hNM⟩

private lemma isBigO_comp_truncPoly {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) {h g : ℝ → ℝ}
    {c b : ℕ → ℝ} (hh : (fun y ↦ h y - (truncPoly M c).eval y) =O[𝓝 0] (fun y ↦ y ^ M))
    (hg : (fun x ↦ g x - (truncPoly N b).eval x) =O[𝓝 0] (fun x ↦ x ^ N)) (hb0 : b 0 = 0) :
    (fun x ↦ h (g x) - (truncPoly N fun k ↦ ∑ j ∈ Finset.range M, c j * truncPow b j k).eval x)
      =O[𝓝 0] (fun x ↦ x ^ N) := by
  have hg_lin : g =O[𝓝 0] (fun x : ℝ ↦ x) := by
    simpa [pow_one] using (hg.trans (isBigO_pow_of_le hN)).add
      (polynomial_dvd_pow_isBigO (P := truncPoly N b) (N := 1) fun k hk ↦ by
        rw [coeff_truncPoly, ite_eq_left_iff.mpr (by omega), Nat.lt_one_iff.mp hk, hb0])
  have hg_ten : Tendsto g (𝓝 0) (𝓝 0) := hg_lin.trans_tendsto tendsto_id
  have hg_pow (j : ℕ) :
      (fun x ↦ g x ^ j - (truncPoly N (truncPow b j)).eval x) =O[𝓝 0] (· ^ N) := by
    induction j with
    | zero =>
      have h0 (x : ℝ) : (truncPoly N (truncPow b 0)).eval x = 1 := by
        rw [eval_truncPoly, Finset.sum_eq_single 0 (fun _ _ hk0 ↦ by simp [truncPow, hk0])
          (fun h ↦ absurd (Finset.mem_range.mpr hN) h)]; simp [truncPow]
      simpa [h0] using Asymptotics.isBigO_zero (fun x : ℝ ↦ x ^ N) (𝓝 0)
    | succ j ih =>
      exact (((ih.mul (Asymptotics.isBigO_const_of_tendsto hg_ten
          (one_ne_zero : (1 : ℝ) ≠ 0))).congr_right fun _ ↦ mul_one _).add
        (((Asymptotics.isBigO_const_of_tendsto ((by simp_rw [eval_truncPoly]; fun_prop :
          Continuous fun x ↦ (truncPoly N (truncPow b j)).eval x).tendsto 0)
          (one_ne_zero : (1 : ℝ) ≠ 0)).mul hg).congr_right fun _ ↦ one_mul _)|>.add
        (truncPoly_mul_sub_isBigO N (truncPow b j) b)).congr_left
        fun x ↦ by dsimp only [truncPow]; rw [pow_succ]; ring
  have hsum : (fun x ↦ (∑ j ∈ Finset.range M, c j * g x ^ j) -
      (truncPoly N fun k ↦ ∑ j ∈ Finset.range M, c j * truncPow b j k).eval x) =O[𝓝 0] (· ^ N) :=
    (Asymptotics.IsBigO.fun_sum (s := Finset.range M) fun j _ ↦
      (hg_pow j).const_mul_left (c j)).congr_left fun x ↦ by
        simp only [eval_truncPoly, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  exact ((((hh.comp_tendsto hg_ten).trans (hg_lin.pow M)).trans (isBigO_pow_of_le hNM)).add
    hsum).congr_left fun x ↦ by simp only [Function.comp_apply, eval_truncPoly]; ring

private lemma neg_log_one_add_sub_truncPoly_isBigO (n : ℕ) : (fun y : ℝ ↦ -Real.log (1 + y) -
    (truncPoly (n + 1) fun j ↦ if j = 0 then 0 else (-1 : ℝ) ^ j / (j : ℝ)).eval y) =O[𝓝 0]
      (fun y ↦ y ^ (n + 1)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, eventually_of_mem
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  have hy_lt : |-y| < 1 := by rw [abs_neg]; linarith
  have hbd := Real.abs_log_sub_add_sum_range_le hy_lt n
  have hsum : (truncPoly (n + 1) fun j ↦ if j = 0 then 0 else (-1 : ℝ) ^ j / (j : ℝ)).eval y =
      ∑ i ∈ Finset.range n, (-y) ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [eval_truncPoly, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i)), Nat.cast_succ,
        div_mul_eq_mul_div, ← mul_pow, neg_one_mul]
  rw [show (1 : ℝ) - (-y) = 1 + y by ring, ← hsum, show (truncPoly (n + 1) _).eval y +
    Real.log (1 + y) = -(-Real.log (1 + y) - (truncPoly (n + 1) _).eval y) by ring,
    abs_neg] at hbd
  simpa [Real.norm_eq_abs, abs_pow] using hbd.trans (by
    rw [abs_neg, div_le_iff₀ (by rw [abs_neg] at hy_lt; linarith)]
    nlinarith [pow_nonneg (abs_nonneg y) (n + 1), abs_neg y] :
    |-y| ^ (n + 1) / (1 - |-y|) ≤ 2 * |y| ^ (n + 1))

private lemma log_one_add_sub_truncPoly_isBigO (n : ℕ) : (fun y : ℝ ↦ Real.log (1 + y) -
    (truncPoly (n + 1) fun j ↦ if j = 0 then 0 else (-1 : ℝ) ^ (j + 1) / (j : ℝ)).eval y)
      =O[𝓝 0] (fun y ↦ y ^ (n + 1)) := by
  refine (neg_log_one_add_sub_truncPoly_isBigO n).neg_left.congr_left fun y ↦ ?_
  simp only [eval_truncPoly, sub_eq_add_neg, neg_add, neg_neg, ← Finset.sum_neg_distrib]
  exact congrArg (Real.log (1 + y) + ·) (Finset.sum_congr rfl fun j _ ↦ by
    split_ifs <;> [simp; (rw [pow_succ]; ring)])

private lemma exp_sub_truncPoly_isBigO (N : ℕ) (hN : 0 < N) :
    (fun x : ℝ ↦ Real.exp x - (truncPoly N fun j ↦ (j ! : ℝ)⁻¹).eval x) =O[𝓝 0] (· ^ N) := by
  refine Asymptotics.isBigO_iff.mpr ⟨((N.succ : ℝ) / ((N ! : ℝ) * N)),
    eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; have hbd := Real.exp_bound hx.le hN
  rw [show ∑ m ∈ Finset.range N, x ^ m / (m ! : ℝ) = (truncPoly N fun j ↦ (j ! : ℝ)⁻¹).eval x
    by rw [eval_truncPoly]; exact Finset.sum_congr rfl fun m _ ↦ by ring] at hbd
  simpa [Real.norm_eq_abs, abs_pow, mul_comm] using hbd

private def bFCoeff (g2 g3 g4 g5 : ℝ) : ℕ → ℝ
  | 1 => -1 | 2 => g2 / 2
  | 3 => -g2 * g3 / 6 | 4 => g2 * g3 * g4 / 24 | 5 => -g2 * g3 * g4 * g5 / 120 | _ => 0

private def qGCoeff (g2 g3 g4 g5 : ℝ) : ℕ → ℝ
  | 1 => 1 | 2 => 1 / 2 - g2 / 2 | 3 => g2 * g3 / 6 - g2 / 2 + 1 / 3
  | 4 => g2 ^ 2 / 8 - g2 * g3 * g4 / 24 + g2 * g3 / 6 - g2 / 2 + 1 / 4
  | 5 => -g2 ^ 2 * g3 / 12 + g2 ^ 2 / 4 + g2 * g3 * g4 * g5 / 120 - g2 * g3 * g4 / 24 +
      g2 * g3 / 6 - g2 / 2 + 1 / 5 | _ => 0

private def pInvCoeff (g2 g3 g4 g5 : ℝ) : ℕ → ℝ
  | 1 => 1 | 2 => g2 / 2 - 1 / 2 | 3 => g2 ^ 2 / 2 - g2 * g3 / 6 - g2 / 2 + 1 / 6
  | 4 => 5 * g2 ^ 3 / 8 - 5 * g2 ^ 2 * g3 / 12 - 3 * g2 ^ 2 / 4 + g2 * g3 * g4 / 24 +
      g2 * g3 / 4 + 7 * g2 / 24 - 1 / 24
  | 5 => 7 * g2 ^ 4 / 8 - 7 * g2 ^ 3 * g3 / 8 - 5 * g2 ^ 3 / 4 + g2 ^ 2 * g3 ^ 2 / 12 +
      g2 ^ 2 * g3 * g4 / 8 + 5 * g2 ^ 2 * g3 / 6 + 5 * g2 ^ 2 / 8 - g2 * g3 * g4 * g5 / 120 -
      g2 * g3 * g4 / 12 - 5 * g2 * g3 / 24 - g2 / 8 + 1 / 120 | _ => 0

private def lDslopeCoeff (g2 g3 g4 g5 : ℝ) : ℕ → ℝ
  | 1 => (g2 - 1) / 2 | 2 => (9 * g2 ^ 2 - 4 * g2 * g3 - 6 * g2 + 1) / 24
  | 3 => g2 * (10 * g2 ^ 2 - 8 * g2 * g3 - 9 * g2 + g3 * g4 + 4 * g3 + 2) / 24
  | 4 => (1575 * g2 ^ 4 - 1800 * g2 ^ 3 * g3 - 1800 * g2 ^ 3 + 200 * g2 ^ 2 * g3 ^ 2 +
      300 * g2 ^ 2 * g3 * g4 + 1440 * g2 ^ 2 * g3 + 630 * g2 ^ 2 - 24 * g2 * g3 * g4 * g5 -
      180 * g2 * g3 * g4 - 280 * g2 * g3 - 60 * g2 - 1) / 2880 | _ => 0

private lemma sum_range6_truncPow {a : ℕ → ℝ} (ha0 : a 0 = 0) (c : ℕ → ℝ) {k : ℕ} (hk : k < 6) :
    ∑ j ∈ Finset.range 6, c j * truncPow a j k = match k with
      | 0 => c 0 | 1 => c 1 * a 1 | 2 => c 1 * a 2 + c 2 * a 1 ^ 2
      | 3 => c 1 * a 3 + c 2 * (2 * a 1 * a 2) + c 3 * a 1 ^ 3
      | 4 => c 1 * a 4 + c 2 * (2 * a 1 * a 3 + a 2 ^ 2) + c 3 * (3 * a 1 ^ 2 * a 2) +
          c 4 * a 1 ^ 4
      | _ => c 1 * a 5 + c 2 * (2 * a 1 * a 4 + 2 * a 2 * a 3) + c 3 * (3 * a 1 ^ 2 * a 3 +
          3 * a 1 * a 2 ^ 2) + c 4 * (4 * a 1 ^ 3 * a 2) + c 5 * a 1 ^ 5 := by
  have h2 {j} (hj : j < 6) : truncPow a 2 j = if j = 2 then a 1 ^ 2 else if j = 3 then
      2 * a 1 * a 2 else if j = 4 then 2 * a 1 * a 3 + a 2 ^ 2 else if j = 5 then
      2 * a 1 * a 4 + 2 * a 2 * a 3 else 0 := by
    interval_cases j <;>
      (rw [truncPow, truncMul]; simp [Finset.sum_range_succ, truncPow_one, ha0]) <;> ring
  have h3 {j} (hj : j < 6) : truncPow a 3 j = if j = 3 then a 1 ^ 3 else if j = 4 then
      3 * a 1 ^ 2 * a 2 else if j = 5 then 3 * a 1 ^ 2 * a 3 + 3 * a 1 * a 2 ^ 2 else 0 := by
    interval_cases j <;> (rw [truncPow, truncMul]; simp [Finset.sum_range_succ, ha0, h2]) <;> ring
  have h4 {j} (hj : j < 6) : truncPow a 4 j =
      if j = 4 then a 1 ^ 4 else if j = 5 then 4 * a 1 ^ 3 * a 2 else 0 := by
    interval_cases j <;> (rw [truncPow, truncMul]; simp [Finset.sum_range_succ, ha0, h3]) <;> ring
  have h5 : truncPow a 5 k = if k = 5 then a 1 ^ 5 else 0 := by
    interval_cases k <;>
      (rw [truncPow, truncMul]; simp [Finset.sum_range_succ, ha0, h4, ← pow_succ])
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    show truncPow a 0 k = if k = 0 then 1 else 0 from rfl, truncPow_one, h2 hk, h3 hk, h4 hk, h5]
  interval_cases k <;> simp [ha0]

private lemma sum_range5_truncPow (a c : ℕ → ℝ) (k : ℕ) : ∑ j ∈ Finset.range 5,
    c j * truncPow a j k = ∑ j ∈ Finset.range 6, (if j < 5 then c j else 0) * truncPow a j k := by
  nth_rw 2 [Finset.sum_range_succ]; simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]

private lemma qGCoeff_comp_bF (g2 g3 g4 g5 : ℝ) : ∀ k < 6, (∑ j ∈ Finset.range 6,
    (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ j / (j : ℝ)) * truncPow (bFCoeff g2 g3 g4 g5) j k) =
    qGCoeff g2 g3 g4 g5 k := fun k hk ↦ by
  rw [sum_range6_truncPow rfl _ hk]
  interval_cases k <;> dsimp only [bFCoeff, qGCoeff] <;> norm_num <;> ring

private lemma qGCoeff_comp_pInv (g2 g3 g4 g5 : ℝ) : ∀ k < 6,
    (∑ j ∈ Finset.range 6, qGCoeff g2 g3 g4 g5 j * truncPow (pInvCoeff g2 g3 g4 g5) j k) =
      (if k = 1 then (1 : ℝ) else 0) := fun k hk ↦ by
  rw [sum_range6_truncPow rfl _ hk]
  interval_cases k <;> dsimp only [pInvCoeff, qGCoeff] <;> norm_num <;> ring

private lemma log_comp_dslopeCoeff (g2 g3 g4 g5 : ℝ) : ∀ k < 5, (∑ j ∈ Finset.range 5,
    (if j = 0 then (0 : ℝ) else (-1 : ℝ) ^ (j + 1) / (j : ℝ)) *
      truncPow (fun k ↦ if k = 0 then 0 else pInvCoeff g2 g3 g4 g5 (k + 1)) j k) =
    lDslopeCoeff g2 g3 g4 g5 k := fun k hk ↦ by
  rw [sum_range5_truncPow, sum_range6_truncPow rfl _ (Nat.lt_succ_of_lt hk)]
  interval_cases k <;> dsimp only [pInvCoeff, lDslopeCoeff] <;> norm_num <;> ring

private lemma exp_comp_lDslopeCoeff {m : ℕ} (σ : Fin m → ℝ) : ∀ k < 5,
    (∑ j ∈ Finset.range 5, (j ! : ℝ)⁻¹ * truncPow (fun k ↦ (1 / ((m : ℝ) + 1)) *
      lDslopeCoeff (hyperBesselGammaParam σ 2) (hyperBesselGammaParam σ 3)
        (hyperBesselGammaParam σ 4) (hyperBesselGammaParam σ 5) k) j k) =
      (-1 : ℝ) ^ k * hyperBesselRepairedA σ k / ((m : ℝ) + 1) ^ k := fun k hk ↦ by
  have hp_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [sum_range5_truncPow, sum_range6_truncPow (by simp [lDslopeCoeff]) _ (Nat.lt_succ_of_lt hk),
    hyperBesselRepairedA_apply]
  generalize hyperBesselGammaParam σ 2 = g2; generalize hyperBesselGammaParam σ 3 = g3
  generalize hyperBesselGammaParam σ 4 = g4; generalize hyperBesselGammaParam σ 5 = g5
  interval_cases k <;> dsimp only [lDslopeCoeff] <;> norm_num [Nat.factorial] <;>
    field_simp [hp_ne] <;> ring

private lemma hyperBesselSeries_scaled_isBigO {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let μ₁ := Hypergeometric.hyperBesselMu σ 1
    (fun t : ℝ ↦ (Hypergeometric.hyperBesselSeries σ (t / μ₁) - 1) -
      (truncPoly 6 (bFCoeff (hyperBesselGammaParam σ 2) (hyperBesselGammaParam σ 3)
        (hyperBesselGammaParam σ 4) (hyperBesselGammaParam σ 5))).eval t) =O[𝓝 0] (· ^ 6) := by
  intro μ₁; have hmu1 : 0 < μ₁ := Hypergeometric.hyperBesselMu_pos hσ le_rfl
  let term : ℝ → ℕ → ℝ := fun t k ↦ (-1 : ℝ) ^ k *
    (∏ i ∈ Finset.Icc 1 k, Hypergeometric.hyperBesselMu σ i) * (t / μ₁) ^ k / (k ! : ℝ)
  have hprod (n : ℕ) : ∏ i ∈ Finset.Icc 1 n, Hypergeometric.hyperBesselMu σ i ≤ μ₁ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top n.succ_pos, pow_succ]
      exact mul_le_mul ih (Hypergeometric.hyperBesselMu_antitoneOn hσ (Set.mem_Ici.mpr le_rfl)
        n.succ_pos n.succ_pos) (Hypergeometric.hyperBesselMu_pos hσ n.succ_pos).le (by positivity)
  refine Asymptotics.isBigO_iff.mpr ⟨∑' k : ℕ, (1 : ℝ) ^ k / (k ! : ℝ),
    eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hhas := (hasSum_nat_add_iff' 6).mpr (Hypergeometric.hasSum_hyperBesselSeries σ (t / μ₁))
  have hpoly : (∑ k ∈ Finset.range 6, term t k) = 1 + (truncPoly 6 (bFCoeff
      (hyperBesselGammaParam σ 2) (hyperBesselGammaParam σ 3) (hyperBesselGammaParam σ 4)
      (hyperBesselGammaParam σ 5))).eval t := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      eval_truncPoly, bFCoeff, hyperBesselGammaParam_apply, term]
    repeat rw [Finset.prod_Icc_succ_top (by norm_num)]
    simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.prod_empty]
    dsimp only [μ₁] at hmu1 ⊢; field_simp [hmu1.ne']; ring
  have hbd (k : ℕ) : ‖term t (k + 6)‖ ≤ |t| ^ 6 * ((1 : ℝ) ^ k / (k ! : ℝ)) := by
    dsimp only [term]; simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Finset.prod_nonneg fun _ hi ↦
        (Hypergeometric.hyperBesselMu_pos hσ (Finset.mem_Icc.mp hi).1).le), abs_of_pos hmu1,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 6)! : ℝ)), div_pow]
    refine (div_le_div₀ (by positivity) (mul_le_mul (hprod _) (div_le_div_of_nonneg_right
      ((pow_add |t| k 6).symm ▸ mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (abs_nonneg t) ht.le)) (by positivity)) (by positivity) (by positivity))
      (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 6) :
        (k ! : ℝ) ≤ ((k + 6)! : ℝ))).trans_eq ?_
    rw [mul_div_cancel₀ _ (pow_pos hmu1 _).ne']; ring
  have hsum := (Real.summable_pow_div_factorial 1).mul_left (|t| ^ 6)
  have hns := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hle := (norm_tsum_le_tsum_norm hns).trans (Summable.tsum_le_tsum hbd hns hsum)
  rw [hhas.tsum_eq, tsum_mul_left, mul_comm (|t| ^ 6), hpoly] at hle
  simpa [Real.norm_eq_abs, abs_pow, sub_add_eq_sub_sub] using hle

private def scaledGPhi {m : ℕ} (σ : Fin m → ℝ) (t : ℝ) : ℝ :=
  gPhi σ (t / Hypergeometric.hyperBesselMu σ 1)

private lemma analyticAt_scaledGPhi {m : ℕ} (σ : Fin m → ℝ) : AnalyticAt ℝ (scaledGPhi σ) 0 :=
  (analyticAt_gPhi σ (u := 0) (by simp)).comp_of_eq
    ((analyticAt_id (𝕜 := ℝ)).div_const (c := Hypergeometric.hyperBesselMu σ 1)) (zero_div _)

private lemma hasDerivAt_scaledGPhi {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    HasDerivAt (scaledGPhi σ) 1 0 :=
  ((hasDerivAt_gPhi σ (u := 0) (by simp)).comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).div_const
    (Hypergeometric.hyperBesselMu σ 1)) (zero_div _).symm).congr_deriv (by
      simp only [Hypergeometric.hyperBesselSeries_zero, mul_one, div_one]
      exact mul_one_div_cancel (Hypergeometric.hyperBesselMu_pos hσ le_rfl).ne')

private def scaledGPhiLocInv {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) : ℝ → ℝ :=
  (analyticAt_scaledGPhi σ).hasStrictDerivAt.localInverse (scaledGPhi σ)
    (deriv (scaledGPhi σ) 0) 0 ((hasDerivAt_scaledGPhi hσ).deriv.symm ▸ one_ne_zero)

private lemma scaledGPhiLocInv_props {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    AnalyticAt ℝ (scaledGPhiLocInv hσ) 0 ∧ scaledGPhiLocInv hσ 0 = 0 ∧
      deriv (scaledGPhiLocInv hσ) 0 = 1 := by
  have hne : deriv (scaledGPhi σ) 0 ≠ 0 := (hasDerivAt_scaledGPhi hσ).deriv.symm ▸ one_ne_zero
  have h0 : scaledGPhi σ 0 = 0 := by simp [scaledGPhi, gPhi_zero]
  have han : AnalyticAt ℝ (scaledGPhiLocInv hσ) 0 := by
    have h := (analyticAt_scaledGPhi σ).analyticAt_localInverse hne
    rw [h0] at h
    exact h
  have hloc0 : scaledGPhiLocInv hσ 0 = 0 := by
    simpa [scaledGPhiLocInv, h0] using
      ((analyticAt_scaledGPhi σ).hasStrictDerivAt.eventually_left_inverse hne).self_of_nhds
  refine ⟨han, hloc0, one_mul (deriv (scaledGPhiLocInv hσ) 0) ▸
    ((hasDerivAt_scaledGPhi hσ).comp_of_eq 0 han.differentiableAt.hasDerivAt hloc0.symm).unique
      ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq
        (h0 ▸ (analyticAt_scaledGPhi σ).hasStrictDerivAt.eventually_right_inverse hne))⟩

/-- Canonical real-analytic inverse factor
`H(s) = (\mathrm{dslope}(t_{\mathrm{loc}}, 0)(s))^{1/p}` (`main.tex:363`) for `p = m + 1`,
returning `0` outside `∀ j, -1 < σ j`. -/
def hyperBesselInvFactor {m : ℕ} (σ : Fin m → ℝ) (s : ℝ) : ℝ :=
  if hσ : ∀ j : Fin m, -1 < σ j then
    Real.exp ((1 / ((m : ℝ) + 1)) * Real.log (dslope (scaledGPhiLocInv hσ) 0 s))
  else 0

/-- Positivity of `hyperBesselInvFactor σ s` whenever `∀ j, -1 < σ j`. -/
theorem hyperBesselInvFactor_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) (s : ℝ) :
    0 < hyperBesselInvFactor σ s := by
  rw [hyperBesselInvFactor, dite_eq_left hσ]; exact Real.exp_pos _

/-- Normalization `hyperBesselInvFactor σ 0 = 1` whenever `∀ j, -1 < σ j`. -/
theorem hyperBesselInvFactor_zero {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselInvFactor σ 0 = 1 := by
  rw [hyperBesselInvFactor, dite_eq_left hσ, dslope_same, (scaledGPhiLocInv_props hσ).2.2,
    Real.log_one, mul_zero, Real.exp_zero]

/-- Real-analyticity of `hyperBesselInvFactor σ` at `0` whenever `∀ j, -1 < σ j`. -/
theorem analyticAt_hyperBesselInvFactor {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    AnalyticAt ℝ (hyperBesselInvFactor σ) 0 := by
  have hd0 : 0 < dslope (scaledGPhiLocInv hσ) 0 0 := by
    rw [dslope_same, (scaledGPhiLocInv_props hσ).2.2]; exact zero_lt_one
  exact ((analyticAt_const (𝕜 := ℝ) (v := 1 / ((m : ℝ) + 1)) (x := (0 : ℝ))).mul
    (((scaledGPhiLocInv_props hσ).1.dslope 0).log hd0)).rexp'.congr
    (Eventually.of_forall fun s ↦ by rw [hyperBesselInvFactor, dite_eq_left hσ]; rfl)

/-- Canonical all-orders inversion coefficients `A_k = (-p)^k H^{(k)}(0) / k!` (`k : ℕ`,
`p = m + 1`) of Theorem 2 (`\ref{e22}`–`\ref{e23}`, `main.tex:366, 395`). -/
def hyperBesselCoeffA {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) : ℝ := let p : ℝ := (m : ℝ) + 1
  (-p) ^ k * (iteratedDeriv k (hyperBesselInvFactor σ) 0 / (k ! : ℝ))

/-- Normalization `hyperBesselCoeffA σ 0 = 1` whenever `∀ j, -1 < σ j`. -/
theorem hyperBesselCoeffA_zero {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    hyperBesselCoeffA σ 0 = 1 := by simp [hyperBesselCoeffA, hyperBesselInvFactor_zero hσ]

private lemma neg_mul_div_pow_cancel {p : ℝ} (hp : p ≠ 0) (k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * ((-p) ^ k * x) / p ^ k = x := by
  rw [show (-p) ^ k = (-1 : ℝ) ^ k * p ^ k by rw [← mul_pow, neg_one_mul],
    show (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * p ^ k * x) / p ^ k =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * x * (p ^ k / p ^ k) by ring,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, div_self (pow_ne_zero k hp), mul_one]

private lemma hyperBesselInvFactor_sub_truncPoly5 {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let p : ℝ := (m : ℝ) + 1
    let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * hyperBesselRepairedA σ k / p ^ k
    (fun s : ℝ ↦ hyperBesselInvFactor σ s - (truncPoly 5 a).eval s) =O[𝓝 0] (fun s ↦ s ^ 5) := by
  intro p a
  let g2 := hyperBesselGammaParam σ 2; let g3 := hyperBesselGammaParam σ 3
  let g4 := hyperBesselGammaParam σ 4; let g5 := hyperBesselGammaParam σ 5
  let Q := truncPoly 6 (qGCoeff g2 g3 g4 g5); let P := truncPoly 6 (pInvCoeff g2 g3 g4 g5)
  have hG_big : (fun t : ℝ ↦ scaledGPhi σ t - Q.eval t) =O[𝓝 0] (fun t ↦ t ^ 6) :=
    (isBigO_comp_truncPoly (N := 6) (M := 6) (by norm_num) le_rfl
      (neg_log_one_add_sub_truncPoly_isBigO 5) (hyperBesselSeries_scaled_isBigO hσ) rfl
      ).congr_left fun t ↦ by
        simp only [scaledGPhi, gPhi_apply, add_sub_cancel, Q, eval_truncPoly]
        exact congrArg (_ - ·) (Finset.sum_congr rfl fun k hk ↦
          congrArg (· * t ^ k) (qGCoeff_comp_bF g2 g3 g4 g5 k (Finset.mem_range.mp hk)))
  have htLoc_big : (fun s : ℝ ↦ scaledGPhiLocInv hσ s - P.eval s) =O[𝓝 0] (fun s ↦ s ^ 6) := by
    refine localInverse_sub_polynomial_isBigO (analyticAt_scaledGPhi σ)
      (by simp [scaledGPhi, gPhi_zero])
      ((hasDerivAt_scaledGPhi hσ).deriv.symm ▸ zero_lt_one)
      (by simp [P, eval_truncPoly, Finset.sum_range_succ', pInvCoeff]) hG_big fun k hk ↦ ?_
    rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_X, show (Q.comp P).coeff k =
      ∑ j ∈ Finset.range 6, qGCoeff g2 g3 g4 g5 j * truncPow (pInvCoeff g2 g3 g4 g5) j k by
        rw [show Q = truncPoly 6 _ from rfl, truncPoly, Polynomial.sum_comp,
          ← Polynomial.lcoeff_apply, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Polynomial.lcoeff_apply, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul]
          rw [coeff_truncPoly_pow 6 (pInvCoeff g2 g3 g4 g5) j k (by omega)],
      qGCoeff_comp_pInv g2 g3 g4 g5 k (by omega)]; split_ifs <;> first | rfl | omega
  let d : ℝ → ℝ := dslope (scaledGPhiLocInv hσ) 0
  let dCoeff : ℕ → ℝ := fun k ↦ if k = 0 then 0 else pInvCoeff g2 g3 g4 g5 (k + 1)
  have hd_big : (fun s : ℝ ↦ (d s - 1) - (truncPoly 5 dCoeff).eval s) =O[𝓝 0] (· ^ 5) := by
    refine ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s⁻¹) (𝓝 0)).mul htLoc_big).congr'
      (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ by
        rcases eq_or_ne s 0 with rfl | hs0 <;> [simp; (dsimp only; field_simp [hs0])])
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [d, dslope_same, (scaledGPhiLocInv_props hσ).2.2, P, eval_truncPoly,
        Finset.sum_range_succ', dCoeff, pInvCoeff]
    · have hsl := by
        simpa [(scaledGPhiLocInv_props hσ).2.1] using sub_smul_dslope (scaledGPhiLocInv hσ) 0 s
      dsimp only [d]; rw [show P.eval s = s * (1 + (truncPoly 5 dCoeff).eval s) by
        simp [P, eval_truncPoly, Finset.sum_range_succ, dCoeff, pInvCoeff]; ring, ← hsl]
      field_simp [hs0]; ring
  have hlog_sc : (fun s ↦ (1 / p) * Real.log (d s) - (truncPoly 5 fun k ↦
      (1 / p) * lDslopeCoeff g2 g3 g4 g5 k).eval s) =O[𝓝 0] (· ^ 5) := by
    refine ((isBigO_comp_truncPoly (N := 5) (M := 5) (by norm_num) le_rfl
      (log_one_add_sub_truncPoly_isBigO 4) hd_big rfl).const_mul_left (1 / p)).congr_left
      fun s ↦ ?_
    simp only [eval_truncPoly, add_sub_cancel, mul_sub, Finset.mul_sum, mul_assoc]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [log_comp_dslopeCoeff g2 g3 g4 g5 k (Finset.mem_range.mp hk)])
  refine (isBigO_comp_truncPoly (N := 5) (M := 5) (by norm_num) le_rfl (exp_sub_truncPoly_isBigO 5
    (by norm_num)) hlog_sc (by simp [lDslopeCoeff])).congr_left fun s ↦ ?_
  rw [hyperBesselInvFactor, dite_eq_left hσ]; simp only [eval_truncPoly, a]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun k hk ↦
    congrArg (· * s ^ k) (exp_comp_lDslopeCoeff σ k (Finset.mem_range.mp hk)))

/-- Agreement of `hyperBesselCoeffA σ k` with `hyperBesselRepairedA σ k` for `k < 5`
(`\ref{e22c}`, `main.tex:370–380`). -/
theorem hyperBesselCoeffA_eq_repairedA {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) {k : ℕ} (hk : k < 5) :
    hyperBesselCoeffA σ k = hyperBesselRepairedA σ k := by
  have hp : (m : ℝ) + 1 ≠ 0 := by positivity
  have hc := analyticAt_coeff_eq_of_sub_eval_isBigO (analyticAt_hyperBesselInvFactor hσ)
    (hyperBesselInvFactor_sub_truncPoly5 hσ) k hk
  rw [coeff_truncPoly, ite_eq_left_iff.mpr (by omega)] at hc
  dsimp only [hyperBesselCoeffA] at hc ⊢; rw [hc]
  refine Eq.trans ?_ (neg_mul_div_pow_cancel hp k (hyperBesselRepairedA σ k)); ring

/-- All-orders Taylor expansion at `0` of `H(s) + p s H'(s)` for `H = hyperBesselInvFactor σ`
in terms of `hyperBesselCoeffA σ k`. -/
theorem hyperBesselInvFactor_deriv_expansion {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (N : ℕ) : let p : ℝ := (m : ℝ) + 1
    (fun s : ℝ ↦ (hyperBesselInvFactor σ s + p * s * deriv (hyperBesselInvFactor σ) s) -
      ∑ k ∈ Finset.range N, ((k : ℝ) * p + 1) * ((-1 : ℝ) ^ k * hyperBesselCoeffA σ k / p ^ k) *
        s ^ k) =O[𝓝 0] (fun s ↦ s ^ N) := by
  intro p; let H := hyperBesselInvFactor σ
  have hH_an : AnalyticAt ℝ H 0 := analyticAt_hyperBesselInvFactor hσ
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
    exact Asymptotics.isBigO_const_of_tendsto (hH_an.continuousAt.add
      ((continuousAt_const.mul continuousAt_id).mul hH_an.deriv.continuousAt)).tendsto
      (one_ne_zero : (1 : ℝ) ≠ 0)
  | succ M =>
    let b : ℕ → ℝ := fun k ↦ iteratedDeriv k H 0 / (k ! : ℝ)
    obtain ⟨G, hG_an, hG⟩ := hH_an.exists_eventuallyEq_sum_add_pow_mul (M + 1)
    have hGb : (fun s : ℝ ↦ s ^ (M + 1) * G s) =O[𝓝 0] (fun s ↦ s ^ (M + 1)) := by
      simpa using (Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ (M + 1)) (𝓝 0)).mul
        (Asymptotics.isBigO_const_of_tendsto hG_an.continuousAt.tendsto
          (one_ne_zero : (1 : ℝ) ≠ 0))
    have hH_big : (fun s : ℝ ↦ H s - (truncPoly (M + 1) b).eval s) =O[𝓝 0] (· ^ (M + 1)) := by
      refine hGb.congr' (hG.mono fun s hs ↦ ?_) EventuallyEq.rfl
      have hsm : (truncPoly (M + 1) b).eval s =
          ∑ k ∈ Finset.range (M + 1), (s ^ k / (k ! : ℝ)) • iteratedDeriv k H 0 := by
        rw [eval_truncPoly]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul]; dsimp only [b]; ring
      dsimp only; rw [hs, hsm, smul_eq_mul, add_sub_cancel_left]
    have hderiv_poly (s : ℝ) : s * (Polynomial.derivative (truncPoly (M + 1) b)).eval s =
        ∑ k ∈ Finset.range (M + 1), (k : ℝ) * b k * s ^ k := by
      change s * (Polynomial.evalRingHom s) (Polynomial.derivative (truncPoly (M + 1) b)) = _
      rw [truncPoly, Polynomial.derivative_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.derivative_C_mul_X_pow, Polynomial.coe_evalRingHom]
        cases k with | zero => simp | succ k => simp [pow_succ]; ring
    refine (hH_big.add ((((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 0)).mul
        (analyticAt_deriv_sub_polynomial_isBigO hH_an hH_big)).const_mul_left p).congr_right
        fun _ ↦ by rw [← pow_succ'])).congr_left fun s ↦ ?_
    dsimp only [H, p]; rw [mul_sub, mul_sub,
      ← mul_assoc ((m : ℝ) + 1) s (deriv (hyperBesselInvFactor σ) s), hderiv_poly,
      sub_add_sub_comm, eval_truncPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hyperBesselCoeffA]
    rw [neg_mul_div_pow_cancel (by positivity : (m : ℝ) + 1 ≠ 0) k _]; ring

private lemma dslope_invGPhi_exp_expansion {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let p : ℝ := (m : ℝ) + 1
    ∀ᶠ s in 𝓝[>] (0 : ℝ), p⁻¹ * s ^ (p⁻¹ - 1) * deriv (invTauJ σ) (s ^ p⁻¹) =
      (Hypergeometric.hyperBesselMu σ 1) ^ (-(1 : ℝ) / p) * s ^ (1 / p - 1) *
        (hyperBesselInvFactor σ s + p * s * deriv (hyperBesselInvFactor σ) s) := by
  intro p; let μ₁ := Hypergeometric.hyperBesselMu σ 1
  have ⟨hp, hmu1⟩ : 0 < p ∧ 0 < μ₁ := ⟨by positivity, Hypergeometric.hyperBesselMu_pos hσ le_rfl⟩
  let tLoc := scaledGPhiLocInv hσ; let d : ℝ → ℝ := dslope tLoc 0
  have hd0 : d 0 = 1 := by simp only [d, dslope_same]; exact (scaledGPhiLocInv_props hσ).2.2
  have ht_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ), tLoc s = μ₁ * invGPhi σ s := by
    filter_upwards [self_mem_nhdsWithin, (mul_zero μ₁ ▸ (tendsto_invGPhi_nhdsGT_zero hm hσ
      ).const_mul μ₁).eventually ((analyticAt_scaledGPhi σ).hasStrictDerivAt.eventually_left_inverse
        ((hasDerivAt_scaledGPhi hσ).deriv.symm ▸ one_ne_zero))] with s (hs : 0 < s) hl
    rwa [show scaledGPhi σ (μ₁ * invGPhi σ s) = s by
      dsimp only [scaledGPhi]; rw [mul_div_cancel_left₀ _ hmu1.ne', gPhi_invGPhi hm hσ hs]] at hl
  obtain ⟨δ, hδ, hδ_prop⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht_eq.and
    (((((scaledGPhiLocInv_props hσ).1.dslope 0).continuousAt.eventually (Ioi_mem_nhds
      (hd0.symm ▸ zero_lt_one))).and (analyticAt_hyperBesselInvFactor hσ).eventually_analyticAt
      ).filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hcongr (y : ℝ) (hy : y ∈ Set.Ioo 0 δ) :
      invTauJ σ (y ^ p⁻¹) = (p * μ₁ ^ (-(1 : ℝ) / p)) * (y ^ p⁻¹ * hyperBesselInvFactor σ y) := by
    obtain ⟨hyt, hyd, _⟩ := hδ_prop ⟨hy.1, hy.2.le⟩
    rw [invTauJ_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Real.rpow_pos_of_pos hy.1 _) h,
      ← Real.rpow_mul hy.1.le, inv_mul_cancel₀ hp.ne', Real.rpow_one, (show invGPhi σ y =
        y * d y / μ₁ by rw [eq_div_iff hmu1.ne', mul_comm _ μ₁, ← hyt]; simpa [d, tLoc,
          (scaledGPhiLocInv_props hσ).2.1] using (sub_smul_dslope tLoc 0 y).symm),
      one_div, Real.div_rpow (mul_nonneg hy.1.le hyd.le) hmu1.le, Real.mul_rpow hy.1.le hyd.le,
      show (d y) ^ p⁻¹ = hyperBesselInvFactor σ y by
        rw [hyperBesselInvFactor, dite_eq_left hσ, Real.rpow_def_of_pos hyd, one_div, mul_comm],
      div_eq_mul_inv, ← Real.rpow_neg hmu1.le, neg_div, one_div]; ring
  have hr : HasDerivAt (fun y : ℝ ↦ y ^ p⁻¹) (p⁻¹ * s ^ (p⁻¹ - 1)) s :=
    ((hasDerivAt_id' s).rpow_const (Or.inl hs.1.ne')).congr_deriv (by ring)
  have heq := ((differentiableAt_invTauJ hm hσ (Real.rpow_pos_of_pos hs.1 p⁻¹)).hasDerivAt.comp s
    hr).unique (((hr.mul (hδ_prop ⟨hs.1, hs.2.le⟩).2.2.differentiableAt.hasDerivAt).const_mul
    (p * μ₁ ^ (-(1 : ℝ) / p))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hcongr))
  rw [mul_comm (p⁻¹ * s ^ (p⁻¹ - 1)), heq, show s ^ p⁻¹ = s * s ^ (p⁻¹ - 1) by
    nth_rw 1 [show p⁻¹ = 1 + (p⁻¹ - 1) by ring]; rw [Real.rpow_add hs.1, Real.rpow_one],
    one_div]; field_simp [hp.ne']; ring

/-- All-orders derivative expansion `(\ref{e22})` (`main.tex:366`) for `dx / d\tau` as
`\tau \to 0^+` in terms of `hyperBesselCoeffA σ k`. -/
theorem deriv_invTauJ_asymptotic {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) (N : ℕ) : let p : ℝ := (m : ℝ) + 1
    (fun τ : ℝ ↦ deriv (invTauJ σ) τ - (p / (Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
      ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k * hyperBesselCoeffA σ k / p ^ k) * ((k : ℝ) * p + 1) *
        τ ^ (k * (m + 1))) =O[𝓝[>] 0] (fun τ ↦ τ ^ (N * (m + 1))) := by
  intro p; let μ₁ := Hypergeometric.hyperBesselMu σ 1
  have ⟨hp, hmu1⟩ : 0 < p ∧ 0 < μ₁ := ⟨by positivity, Hypergeometric.hyperBesselMu_pos hσ le_rfl⟩
  have htend : Tendsto (fun τ : ℝ ↦ τ ^ (m + 1)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        simpa [Nat.succ_ne_zero m] using
          ((continuous_pow (m + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hτ : 0 < _) ↦ pow_pos hτ _)
  refine ((((hyperBesselInvFactor_deriv_expansion hσ N).mono nhdsWithin_le_nhds).comp_tendsto
    htend).const_mul_left (p / μ₁ ^ (1 / p))).congr' ?_ (Eventually.of_forall fun τ ↦ by
      dsimp only [Function.comp_apply]; rw [← pow_mul, mul_comm N])
  filter_upwards [self_mem_nhdsWithin,
    htend.eventually (dslope_invGPhi_exp_expansion hm hσ)] with τ hτ hfs
  rw [show (τ ^ (m + 1)) ^ p⁻¹ = τ by
    rw [← Real.rpow_natCast τ (m + 1), ← Real.rpow_mul (Set.mem_Ioi.mp hτ).le]
    dsimp only [p]; push_cast
    rw [mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_one], one_div] at hfs
  have hd_eq : deriv (invTauJ σ) τ = (p / μ₁ ^ (1 / p)) * (hyperBesselInvFactor σ (τ ^ (m + 1)) +
      p * τ ^ (m + 1) * deriv (hyperBesselInvFactor σ) (τ ^ (m + 1))) := by
    apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hp.ne')
      (Real.rpow_pos_of_pos (pow_pos (Set.mem_Ioi.mp hτ) (m + 1)) (p⁻¹ - 1)).ne')
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [p] at hfs ⊢; rw [hfs, neg_div, Real.rpow_neg hmu1.le, one_div]
    field_simp [hm1, hmu1.ne']
  dsimp only [Function.comp_apply]; rw [hd_eq, mul_sub]; exact congrArg (_ - ·)
    (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm (m + 1) k]; ring))

/-- Derivative expansion `(\ref{e22})` (`main.tex:366`) for `dx / d\tau` as `\tau \to 0^+`
using the repaired coefficients `A_0, \dots, A_4`. -/
theorem deriv_invTauJ_expansion {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let p : ℝ := (m : ℝ) + 1
    (fun τ : ℝ ↦ deriv (invTauJ σ) τ - (p / (Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
      ∑ k ∈ Finset.range 5, ((-1 : ℝ) ^ k * hyperBesselRepairedA σ k / p ^ k) *
        ((k : ℝ) * p + 1) * τ ^ (k * (m + 1))) =O[𝓝[>] 0] (fun τ ↦ τ ^ (5 * (m + 1))) :=
  (deriv_invTauJ_asymptotic hm hσ 5).congr_left fun τ ↦
    congrArg (deriv (invTauJ σ) τ - _ * ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [hyperBesselCoeffA_eq_repairedA hσ (Finset.mem_range.mp hk)])

private lemma mathcalJAsympTerm_eq_mul_rpow {m : ℕ} (σ : Fin m → ℝ)
    (hσ : ∀ j : Fin m, -1 < σ j) {n : ℝ} (hn : 0 < n) (k : ℕ) : let p : ℝ := (m : ℝ) + 1
    ((p / (Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
      ((-1 : ℝ) ^ k * hyperBesselRepairedA σ k / p ^ k) * Real.Gamma ((k : ℝ) + 1 / p + 1)) *
      n ^ (-((k : ℝ) + 1 / p)) = mathcalJAsympTerm σ n k := by
  have hmu1 : 0 < Hypergeometric.hyperBesselMu σ 1 := Hypergeometric.hyperBesselMu_pos hσ le_rfl
  dsimp only; rw [mathcalJAsympTerm_apply, show -((k : ℝ) + 1 / ((m : ℝ) + 1)) =
    -(1 / ((m : ℝ) + 1)) + -(k : ℝ) by ring, Real.rpow_add hn]
  simp_rw [Real.rpow_neg hn.le, Real.rpow_natCast]
  rw [Real.mul_rpow hn.le hmu1.le, mul_pow]; field_simp [hn.ne', hmu1.ne']

/-- **Theorem 2 (All-orders Poincaré expansion, `\ref{e23}`, `main.tex:393–398`)**:
for `0 < m` and `∀ j, -1 < σ j`, `\mathcal{J}_n` admits an all-orders asymptotic expansion as
`n → ∞` along `n ^ (-(k + 1 / p))` (`p = m + 1`) with coefficients `hyperBesselCoeffA σ k`. -/
theorem theorem2_mathcalJ_hasPoincareExpansion {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let p : ℝ := (m : ℝ) + 1
    Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (n : ℝ) ↦ n ^ (-((k : ℝ) + 1 / p)))
      (mathcalJ σ) (fun k ↦ (p / (Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
        ((-1 : ℝ) ^ k * hyperBesselCoeffA σ k / p ^ k) * Real.Gamma ((k : ℝ) + 1 / p + 1)) := by
  rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]; intro M
  let p : ℝ := (m : ℝ) + 1; let μ₁ := Hypergeometric.hyperBesselMu σ 1
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * hyperBesselCoeffA σ k / p ^ k
  have ⟨hp, hmu1⟩ : 0 < p ∧ 0 < μ₁ := ⟨by positivity, Hypergeometric.hyperBesselMu_pos hσ le_rfl⟩
  let p_exp : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 / p
  let c_f : ℕ → ℝ := fun k ↦ μ₁ ^ (-(1 : ℝ) / p) * ((k : ℝ) * p + 1) * a k
  have hf_exp : (fun s : ℝ ↦ (p⁻¹ * s ^ (p⁻¹ - 1) * deriv (invTauJ σ) (s ^ p⁻¹)) -
      ∑ k ∈ Finset.range M, c_f k * s ^ (p_exp k - 1)) =O[𝓝[>] 0] (· ^ (p_exp M - 1)) := by
    refine ((((Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ (1 / p - 1)) (𝓝[>] 0)).const_mul_left
      (μ₁ ^ (-(1 : ℝ) / p))).mul ((hyperBesselInvFactor_deriv_expansion hσ M).mono
        nhdsWithin_le_nhds))).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, dslope_invGPhi_exp_expansion hm hσ] with s (hs : 0 < s)
        hfs; rw [mul_sub, ← hfs, Finset.mul_sum]; refine congrArg (_ - ·) (Finset.sum_congr rfl
          fun k _ ↦ by rw [← Real.rpow_natCast s k, show μ₁ ^ (-(1 : ℝ) / p) * s ^ (1 / p - 1) *
            (((k : ℝ) * p + 1) * a k * s ^ (k : ℝ)) = c_f k * (s ^ (1 / p - 1) * s ^ (k : ℝ)) by
            dsimp only [c_f]; ring, ← Real.rpow_add hs, show (1 / p - 1) + (k : ℝ) = p_exp k - 1 by
            dsimp only [p_exp]; ring])
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [← Real.rpow_natCast s M, ← Real.rpow_add hs]; congr 1; dsimp only [p_exp]; ring
  have hint := (mathcalJ_eq_integral_s hm hσ 0).1.mp (mathcalJ_integrableOn hm hσ le_rfl)
  refine ((hasPoincareExpansion_rpow_laplace_Ioi (σ₀ := 0) (p := p_exp) (c := c_f) (M := M)
    (by dsimp only [p_exp]; positivity)
    (fun j k hjk ↦ by dsimp only [p_exp]; linarith [Nat.cast_lt (α := ℝ).mpr hjk])
    hint hf_exp).congr_left (Eventually.of_forall fun n ↦
      (mathcalJ_eq_integral_s hm hσ n).2.symm)).congr_coeff fun k _ ↦ ?_
  dsimp only [c_f, p_exp, a, p, μ₁]
  have hGamma : Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1) + 1) =
      ((k : ℝ) + 1 / ((m : ℝ) + 1)) * Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1)) :=
    Real.Gamma_add_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (one_div_pos.mpr hp)).ne'
  change (Hypergeometric.hyperBesselMu σ 1 ^ (-(1 : ℝ) / ((m : ℝ) + 1)) *
      ((k : ℝ) * ((m : ℝ) + 1) + 1) * ((-1 : ℝ) ^ k * hyperBesselCoeffA σ k /
        ((m : ℝ) + 1) ^ k)) * Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1)) =
    (((m : ℝ) + 1) / Hypergeometric.hyperBesselMu σ 1 ^ (1 / ((m : ℝ) + 1))) *
      ((-1 : ℝ) ^ k * hyperBesselCoeffA σ k / ((m : ℝ) + 1) ^ k) *
      Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1) + 1)
  rw [hGamma, ← mul_assoc _ ((k : ℝ) + 1 / ((m : ℝ) + 1)) (Real.Gamma _)]
  refine congrArg (· * Real.Gamma ((k : ℝ) + 1 / ((m : ℝ) + 1))) ?_
  rw [show -(1 : ℝ) / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) by ring, Real.rpow_neg hmu1.le]
  have hm1 : (m : ℝ) + 1 ≠ 0 := hp.ne'
  have hmu1_pow : Hypergeometric.hyperBesselMu σ 1 ^ (1 / ((m : ℝ) + 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos hmu1 _).ne'
  field_simp [hm1, hmu1_pow]; ring

/-- Order-`5` Poincaré asymptotic expansion of `\mathcal{J}_n` in terms of the repaired
coefficients `hyperBesselRepairedA σ k` (`\ref{e23}`, `main.tex:370–380, 393–398`). -/
theorem theorem2_mathcalJ_hasPoincareExpansion_five {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : let p : ℝ := (m : ℝ) + 1
    Asymptotics.HasPoincareExpansion atTop (fun k (n : ℝ) ↦ n ^ (-((k : ℝ) + 1 / p))) (mathcalJ σ)
      (fun k ↦ (p / (Hypergeometric.hyperBesselMu σ 1) ^ (1 / p)) *
        ((-1 : ℝ) ^ k * hyperBesselRepairedA σ k / p ^ k) * Real.Gamma ((k : ℝ) + 1 / p + 1)) 5 :=
  ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (theorem2_mathcalJ_hasPoincareExpansion
    hm hσ)) 5).congr_coeff fun _ hk ↦ by rw [hyperBesselCoeffA_eq_repairedA hσ hk]

/-- **Theorem 2** (`\ref{e23}`, `main.tex:393–398`): explicit 5-term asymptotic expansion of
`\mathcal{J}_n` as `n → ∞` with remainder `O(n^{-(5 + 1/(m+1))})` using the repaired
coefficients `A_0, \dots, A_4`. -/
theorem theorem2_mathcalJ_explicit {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    (fun n : ℝ ↦ mathcalJ σ n - ∑ k ∈ Finset.range 5, mathcalJAsympTerm σ n k) =O[atTop]
      (fun n ↦ n ^ (-(5 + 1 / ((m : ℝ) + 1)))) := by
  refine (Asymptotics.hasPoincareExpansion_iff.mp (theorem2_mathcalJ_hasPoincareExpansion_five
    hm hσ)).congr' ?_ (Eventually.of_forall fun _ ↦ by push_cast; rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n (hn : 0 < n)
  refine congrArg (mathcalJ σ n - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [smul_eq_mul, mul_comm (n ^ _), mathcalJAsympTerm_eq_mul_rpow σ hσ hn k]

end Papers.arxiv_2102_02663

end
