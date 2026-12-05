module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Central
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Power-Series Combinatorics and Faà di Bruno Power Series for $\rho^{\gamma - 1}$

This module develops the formal power-series coefficient combinatorics and the Faà di Bruno
power-series representation for $\rho^{\gamma - 1}$ underlying the sonic-point Taylor-series
convergence argument for the self-similar Euler-Poisson system.

## Main declarations

- `cauchyProd2`, `cauchyProd3`, `shiftCoeff`:
  quadratic and cubic Cauchy product sequences $(ab)_N$, $(abc)_N$, and guarded index shifts
  $b_{N - s}$, together with `HasFPowerSeriesAt` bridges `hasFPowerSeriesAt_deriv_ofScalars`,
  `hasFPowerSeriesAt_mul_ofScalars`, `hasFPowerSeriesAt_mul3_ofScalars`,
  `hasFPowerSeriesAt_id_ofScalars`, `hasFPowerSeriesAt_id_mul_ofScalars`,
  `hasFPowerSeriesAt_sq_mul_ofScalars`, and `hasFPowerSeriesAt_inv_ofScalars`.
- `partitionSet`, `faaDiBrunoP`, `faaDiBrunoPTail`:
  partition set $\pi(n, m)$, Faà di Bruno Taylor coefficients $P_N$ for $\rho^{\gamma - 1}$,
  tail sum $P_{N, 2}$, polynomial multinomial identity `coeff_pow_sum_Icc_eq_sum_partitionSet`,
  and real-analytic power-series theorem `hasFPowerSeriesAt_rpow_faaDiBrunoP`.

## Source correspondence

Corresponds to `arXiv:2107.12056v1`:
- Section 2.2: Cauchy products, guarded shifts, and
  power-series representation of $\rho^{\gamma - 1}$.
- Appendix B: partition sets and Faà di Bruno
  coefficients $P_N$ and $P_{N, 2}$.
-/

@[expose] public section

noncomputable section

open Real Polynomial

namespace Papers.arxiv_2107_12056

/-! ### 1. Cauchy Products, Guarded Shifts, and Scalar Power-Series Bridges -/

section CauchyAndShifts

/-- Quadratic Cauchy product $(a b)_N = \sum_{k + j = N} a_k b_j$ of two scalar sequences. -/
def cauchyProd2 (a b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ kj ∈ Finset.antidiagonal N, a kj.1 * b kj.2

theorem cauchyProd2_def (a b : ℕ → ℝ) (N : ℕ) :
    cauchyProd2 a b N = ∑ kj ∈ Finset.antidiagonal N, a kj.1 * b kj.2 := rfl

/-- Cubic Cauchy product $(a b c)_N = \sum_{k = 0}^N a_k (b c)_{N - k}$ of three scalar
sequences. -/
def cauchyProd3 (a b c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), a k * cauchyProd2 b c (N - k)

theorem cauchyProd3_def (a b c : ℕ → ℝ) (N : ℕ) :
    cauchyProd3 a b c N = ∑ k ∈ Finset.range (N + 1), a k * cauchyProd2 b c (N - k) := rfl

/-- Guarded index shift modeling $a_{N - s}$ with $a_k = 0$ for $k < 0$. -/
def shiftCoeff (a : ℕ → ℝ) (s N : ℕ) : ℝ :=
  if s ≤ N then a (N - s) else 0

theorem shiftCoeff_def (a : ℕ → ℝ) (s N : ℕ) :
    shiftCoeff a s N = if s ≤ N then a (N - s) else 0 := rfl

/-- Range-sum form of `cauchyProd2`. -/
theorem cauchyProd2_eq_sum_range (a b : ℕ → ℝ) (N : ℕ) :
    cauchyProd2 a b N = ∑ k ∈ Finset.range (N + 1), a k * b (N - k) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ a k * b j) N

@[simp, grind =]
theorem cauchyProd2_zero (a b : ℕ → ℝ) : cauchyProd2 a b 0 = a 0 * b 0 := by
  simp [cauchyProd2_def]

@[simp, grind =]
theorem cauchyProd2_one (a b : ℕ → ℝ) : cauchyProd2 a b 1 = a 0 * b 1 + a 1 * b 0 := by
  rw [cauchyProd2_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]

/-- Explicit expansion of `cauchyProd2` at index `2`. -/
theorem cauchyProd2_two (a b : ℕ → ℝ) :
    cauchyProd2 a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := by
  rw [cauchyProd2_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Commutativity of the quadratic Cauchy product. -/
theorem cauchyProd2_comm (a b : ℕ → ℝ) (N : ℕ) : cauchyProd2 a b N = cauchyProd2 b a N := by
  rw [cauchyProd2_def, cauchyProd2_def, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp, grind =]
theorem cauchyProd2_zero_left (b : ℕ → ℝ) (N : ℕ) : cauchyProd2 0 b N = 0 := by
  simp [cauchyProd2_def]

@[simp, grind =]
theorem cauchyProd2_zero_right (a : ℕ → ℝ) (N : ℕ) : cauchyProd2 a 0 N = 0 := by
  simp [cauchyProd2_def]

/-- Congruence of `cauchyProd2` under agreement up to index `N`. -/
theorem cauchyProd2_congr {a₁ a₂ b₁ b₂ : ℕ → ℝ} {N : ℕ}
    (ha : ∀ k ≤ N, a₁ k = a₂ k) (hb : ∀ k ≤ N, b₁ k = b₂ k) :
    cauchyProd2 a₁ b₁ N = cauchyProd2 a₂ b₂ N := by
  rw [cauchyProd2_def, cauchyProd2_def]
  refine Finset.sum_congr rfl fun kj hkj ↦ ?_
  have hsum : kj.1 + kj.2 = N := Finset.mem_antidiagonal.mp hkj
  rw [ha kj.1 (by omega), hb kj.2 (by omega)]

/-- Right-nested representation of `cauchyProd3` via `cauchyProd2`. -/
theorem cauchyProd3_eq_cauchyProd2_right (a b c : ℕ → ℝ) (N : ℕ) :
    cauchyProd3 a b c N = cauchyProd2 a (cauchyProd2 b c) N :=
  (cauchyProd2_eq_sum_range a (cauchyProd2 b c) N).symm

/-- Left-nested representation of `cauchyProd3` via associativity of Cauchy multiplication. -/
theorem cauchyProd3_eq_cauchyProd2_left (a b c : ℕ → ℝ) (N : ℕ) :
    cauchyProd3 a b c N = cauchyProd2 (cauchyProd2 a b) c N := by
  let trunc (f : ℕ → ℝ) : ℝ[X] := ∑ i ∈ Finset.range (N + 1), C (f i) * X ^ i
  have hcoeff (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) : (trunc f).coeff k = f k := by
    simp only [trunc, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    have hlt : k < N + 1 := by omega
    simp [hlt]
  have hmul2 (p q : ℝ[X]) (f g : ℕ → ℝ)
      (hp : ∀ k ≤ N, p.coeff k = f k) (hq : ∀ k ≤ N, q.coeff k = g k) {k : ℕ} (hk : k ≤ N) :
      (p * q).coeff k = cauchyProd2 f g k := by
    rw [coeff_mul, cauchyProd2_def]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    rw [hp ij.1 (by omega), hq ij.2 (by omega)]
  have hbc : ∀ k ≤ N, (trunc b * trunc c).coeff k = cauchyProd2 b c k :=
    fun _ hk ↦ hmul2 _ _ b c (fun _ ↦ hcoeff b) (fun _ ↦ hcoeff c) hk
  have hab : ∀ k ≤ N, (trunc a * trunc b).coeff k = cauchyProd2 a b k :=
    fun _ hk ↦ hmul2 _ _ a b (fun _ ↦ hcoeff a) (fun _ ↦ hcoeff b) hk
  rw [cauchyProd3_eq_cauchyProd2_right,
    ← hmul2 (trunc a) (trunc b * trunc c) a (cauchyProd2 b c) (fun _ ↦ hcoeff a) hbc le_rfl,
    ← mul_assoc, hmul2 (trunc a * trunc b) (trunc c) (cauchyProd2 a b) c hab (fun _ ↦ hcoeff c)
      le_rfl]

@[simp, grind =]
theorem cauchyProd3_zero (a b c : ℕ → ℝ) : cauchyProd3 a b c 0 = a 0 * b 0 * c 0 := by
  rw [cauchyProd3_eq_cauchyProd2_left, cauchyProd2_zero, cauchyProd2_zero]

@[simp, grind =]
theorem cauchyProd3_one (a b c : ℕ → ℝ) :
    cauchyProd3 a b c 1 = a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0 := by
  rw [cauchyProd3_eq_cauchyProd2_left, cauchyProd2_one, cauchyProd2_zero, cauchyProd2_one]
  ring

@[simp, grind =]
theorem shiftCoeff_zero (a : ℕ → ℝ) (N : ℕ) : shiftCoeff a 0 N = a N := by
  simp [shiftCoeff_def]

@[simp, grind =]
theorem shiftCoeff_of_lt (a : ℕ → ℝ) {s N : ℕ} (h : N < s) : shiftCoeff a s N = 0 := by
  have hle : ¬ s ≤ N := by omega
  simp [shiftCoeff_def, hle]

/-- Evaluation of `shiftCoeff` when `s ≤ N`. -/
theorem shiftCoeff_of_le (a : ℕ → ℝ) {s N : ℕ} (h : s ≤ N) : shiftCoeff a s N = a (N - s) := by
  simp [shiftCoeff_def, h]

@[simp, grind =]
theorem shiftCoeff_add_right (a : ℕ → ℝ) (s k : ℕ) : shiftCoeff a s (k + s) = a k := by
  simp [shiftCoeff_def]

@[simp, grind =]
theorem shiftCoeff_add_left (a : ℕ → ℝ) (s k : ℕ) : shiftCoeff a s (s + k) = a k := by
  rw [add_comm, shiftCoeff_add_right]

private lemma hasFPowerSeriesAt_ofScalars_unique {f : ℝ → ℝ} {a b : ℕ → ℝ} {y_star : ℝ}
    (ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star)
    (hb : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ b) y_star) :
    a = b :=
  FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ (ha.eq_formalMultilinearSeries hb)

private lemma hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) (N : ℕ) :
    a N = iteratedDeriv N f y_star / (N.factorial : ℝ) :=
  congrFun (hasFPowerSeriesAt_ofScalars_unique hf hf.analyticAt.hasFPowerSeriesAt) N

private lemma hasFPowerSeriesAt_eval_center {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    f y_star = a 0 := by
  simpa using (hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div hf 0).symm

/-- Termwise differentiation of a scalar power series around $y_*$. -/
theorem hasFPowerSeriesAt_deriv_ofScalars {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    HasFPowerSeriesAt (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ fun N ↦ ((N : ℝ) + 1) * a (N + 1)) y_star := by
  have hc : (fun N : ℕ ↦ ((N : ℝ) + 1) * a (N + 1)) =
      fun N : ℕ ↦ iteratedDeriv N (deriv f) y_star / (N.factorial : ℝ) := by
    ext N
    have hfact : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hfact1 : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div hf (N + 1), ← iteratedDeriv_succ', hfact1]
    field_simp [hfact]
  rw [hc]
  exact hf.analyticAt.deriv.hasFPowerSeriesAt

/-- Scalar power-series expansion of the product $f \cdot g$ via `cauchyProd2`. -/
theorem hasFPowerSeriesAt_mul_ofScalars {f g : ℝ → ℝ} {a b : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) y_star) :
    HasFPowerSeriesAt (fun y ↦ f y * g y)
      (FormalMultilinearSeries.ofScalars ℝ (cauchyProd2 a b)) y_star := by
  have hc : cauchyProd2 a b =
      fun N ↦ iteratedDeriv N (fun y ↦ f y * g y) y_star / (N.factorial : ℝ) := by
    ext N
    rw [cauchyProd2_eq_sum_range,
      iteratedDeriv_fun_mul hf.analyticAt.contDiffAt hg.analyticAt.contDiffAt, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ha_k : iteratedDeriv k f y_star = (k.factorial : ℝ) * a k := by
      rw [hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div hf k, mul_div_cancel₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hb_k : iteratedDeriv (N - k) g y_star = ((N - k).factorial : ℝ) * b (N - k) := by
      rw [hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div hg (N - k), mul_div_cancel₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k)))]
    have hchoose : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
        (N.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hfact : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [ha_k, hb_k]
    calc
      a k * b (N - k)
        = ((N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ)) *
            (a k * b (N - k)) / (N.factorial : ℝ) := by
          rw [hchoose, mul_div_cancel_left₀ _ hfact]
      _ = ↑(N.choose k) * (↑k.factorial * a k) * (↑(N - k).factorial * b (N - k)) /
            ↑N.factorial := by ring
  rw [hc]
  exact (hf.analyticAt.mul hg.analyticAt).hasFPowerSeriesAt

/-- Scalar power-series expansion of the triple product $f \cdot g \cdot h$ via `cauchyProd3`. -/
theorem hasFPowerSeriesAt_mul3_ofScalars {f g h : ℝ → ℝ} {a b c : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) y_star)
    (hh : HasFPowerSeriesAt h (FormalMultilinearSeries.ofScalars ℝ c) y_star) :
    HasFPowerSeriesAt (fun y ↦ f y * g y * h y)
      (FormalMultilinearSeries.ofScalars ℝ (cauchyProd3 a b c)) y_star := by
  rw [funext (cauchyProd3_eq_cauchyProd2_left a b c)]
  exact hasFPowerSeriesAt_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hf hg) hh

/-- Scalar power-series expansion of the identity function $y \mapsto y$ around $y_*$. -/
theorem hasFPowerSeriesAt_id_ofScalars (y_star : ℝ) :
    HasFPowerSeriesAt (fun y : ℝ ↦ y)
      (FormalMultilinearSeries.ofScalars ℝ
        fun N ↦ if N = 0 then y_star else if N = 1 then 1 else 0) y_star := by
  have hc : (fun N ↦ if N = 0 then y_star else if N = 1 then (1 : ℝ) else 0) =
      fun N ↦ iteratedDeriv N (fun y : ℝ ↦ y) y_star / (N.factorial : ℝ) := by
    ext N
    rcases N with _ | _ | N <;> simp [iteratedDeriv_fun_id]
  rw [hc]
  exact analyticAt_id.hasFPowerSeriesAt

/-- Scalar power-series expansion of $(y \mapsto y \cdot f(y))$ around $y_*$:
the $N$-th coefficient is $y_* a_N + a_{N - 1}$ with guarded shift `shiftCoeff a 1 N`. -/
theorem hasFPowerSeriesAt_id_mul_ofScalars {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    HasFPowerSeriesAt (fun y ↦ y * f y)
      (FormalMultilinearSeries.ofScalars ℝ fun N ↦ y_star * a N + shiftCoeff a 1 N) y_star := by
  have hc : (fun N ↦ y_star * a N + shiftCoeff a 1 N) =
      cauchyProd2 (fun N ↦ if N = 0 then y_star else if N = 1 then 1 else 0) a := by
    ext N
    rcases N with _ | N
    · simp
    · rw [cauchyProd2_eq_sum_range, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [shiftCoeff_def, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, one_mul, tsub_zero]
      have hrest : ∑ x ∈ Finset.range N,
          (if x + 1 + 1 = 1 then (1 : ℝ) else 0) * a (N + 1 - (x + 1 + 1)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hrest, zero_add, add_comm]
  rw [hc]
  exact hasFPowerSeriesAt_mul_ofScalars (hasFPowerSeriesAt_id_ofScalars y_star) hf

/-- Scalar power-series expansion of $(y \mapsto y^2 \cdot f(y))$ around $y_*$:
the $N$-th coefficient is $y_*^2 a_N + 2 y_* a_{N - 1} + a_{N - 2}$ with guarded shifts. -/
theorem hasFPowerSeriesAt_sq_mul_ofScalars {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    HasFPowerSeriesAt (fun y ↦ y ^ 2 * f y)
      (FormalMultilinearSeries.ofScalars ℝ
        fun N ↦ y_star ^ 2 * a N + 2 * y_star * shiftCoeff a 1 N + shiftCoeff a 2 N) y_star := by
  have hfun : (fun y ↦ y ^ 2 * f y) = fun y ↦ y * (y * f y) := by ext y; ring
  have hc : (fun N ↦ y_star ^ 2 * a N + 2 * y_star * shiftCoeff a 1 N + shiftCoeff a 2 N) =
      fun N ↦ y_star * (y_star * a N + shiftCoeff a 1 N) +
        shiftCoeff (fun k ↦ y_star * a k + shiftCoeff a 1 k) 1 N := by
    ext N
    rcases N with _ | _ | N <;> simp [shiftCoeff_def] <;> ring
  rw [hfun, hc]
  exact hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_id_mul_ofScalars hf)

/-- Scalar power-series expansion of $y \mapsto y^{-1}$ around $y_* \neq 0$. -/
theorem hasFPowerSeriesAt_inv_ofScalars {y_star : ℝ} (hy : y_star ≠ 0) :
    HasFPowerSeriesAt (fun y : ℝ ↦ y⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ fun N ↦ (-1 : ℝ) ^ N / y_star ^ (N + 1)) y_star := by
  have hshift :=
    ((Real.one_div_sub_hasFPowerSeriesOnBall_zero (neg_ne_zero.mpr hy)).hasFPowerSeriesAt).comp_sub
      y_star
  rw [zero_add] at hshift
  have hneg := hshift.const_smul (c := (-1 : ℝ))
  have hfun : ((-1 : ℝ) • fun z ↦ 1 / (-y_star - (z - y_star))) = fun y : ℝ ↦ y⁻¹ := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsub : -y_star - (y - y_star) = -y := by ring
    rw [hsub, one_div, inv_neg]
    ring
  have hser : (-1 : ℝ) • FormalMultilinearSeries.ofScalars ℝ (fun N ↦ ((-y_star) ^ (N + 1))⁻¹) =
      FormalMultilinearSeries.ofScalars ℝ (fun N ↦ (-1 : ℝ) ^ N / y_star ^ (N + 1)) := by
    rw [← FormalMultilinearSeries.ofScalars_smul]
    congr 1
    ext N
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [neg_eq_neg_one_mul y_star, mul_pow, mul_inv, pow_succ (-1 : ℝ), mul_neg, mul_one, inv_neg]
    have h1 : ((-1 : ℝ) ^ N)⁻¹ = (-1 : ℝ) ^ N := by rw [← inv_pow, inv_neg, inv_one]
    rw [h1, div_eq_mul_inv]
    ring
  rwa [hfun, hser] at hneg

end CauchyAndShifts

/-! ### 2. Partition Set $\pi(n, m)$ and Faà di Bruno Coefficients $P_N$ -/

section FaaDiBruno

/-- Partition set $\pi(n, m)$ of tuples $\lambda : \mathrm{Fin}\,n \to \mathbb{N}$ satisfying
$\sum_{j=1}^n \lambda_j = m$ and $\sum_{j=1}^n j \lambda_j = n$. -/
def partitionSet (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter fun lam ↦
    (∑ j : Fin n, lam j) = m ∧ (∑ j : Fin n, ((j : ℕ) + 1) * lam j) = n

theorem partitionSet_def (n m : ℕ) :
    partitionSet n m =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter fun lam ↦
        (∑ j : Fin n, lam j) = m ∧ (∑ j : Fin n, ((j : ℕ) + 1) * lam j) = n := rfl

@[simp, grind =]
theorem mem_partitionSet_iff {n m : ℕ} {lam : Fin n → ℕ} :
    lam ∈ partitionSet n m ↔
      (∑ j : Fin n, lam j) = m ∧ (∑ j : Fin n, ((j : ℕ) + 1) * lam j) = n := by
  rw [partitionSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hj : lam j ≤ ∑ i : Fin n, ((i : ℕ) + 1) * lam i :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Finset.single_le_sum (f := fun i : Fin n ↦ ((i : ℕ) + 1) * lam i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  omega

/-- Faà di Bruno power-series coefficient $P_N$ for $\rho^{\gamma - 1}$. -/
def faaDiBrunoP (γ : ℝ) (ρ : ℕ → ℝ) (N : ℕ) : ℝ :=
  if N = 0 then (ρ 0) ^ (γ - 1)
  else
    (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 1 N, (1 / (ρ 0) ^ m) *
      ∑ lam ∈ partitionSet N m,
        ((m.factorial : ℝ) * Ring.choose (γ - 1) m /
          ∏ j : Fin N, ((lam j).factorial : ℝ)) *
          ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j)

theorem faaDiBrunoP_def (γ : ℝ) (ρ : ℕ → ℝ) (N : ℕ) :
    faaDiBrunoP γ ρ N =
      if N = 0 then (ρ 0) ^ (γ - 1)
      else
        (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 1 N, (1 / (ρ 0) ^ m) *
          ∑ lam ∈ partitionSet N m,
            ((m.factorial : ℝ) * Ring.choose (γ - 1) m /
              ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) := rfl

/-- Tail part $P_{N, 2}$ of `faaDiBrunoP`, summing over $2 \le m \le N$. -/
def faaDiBrunoPTail (γ : ℝ) (ρ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 2 N, (1 / (ρ 0) ^ m) *
    ∑ lam ∈ partitionSet N m,
      ((m.factorial : ℝ) * Ring.choose (γ - 1) m /
        ∏ j : Fin N, ((lam j).factorial : ℝ)) *
        ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j)

theorem faaDiBrunoPTail_def (γ : ℝ) (ρ : ℕ → ℝ) (N : ℕ) :
    faaDiBrunoPTail γ ρ N =
      (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 2 N, (1 / (ρ 0) ^ m) *
        ∑ lam ∈ partitionSet N m,
          ((m.factorial : ℝ) * Ring.choose (γ - 1) m /
            ∏ j : Fin N, ((lam j).factorial : ℝ)) *
            ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) := rfl

@[simp, grind =]
theorem faaDiBrunoP_zero (γ : ℝ) (ρ : ℕ → ℝ) :
    faaDiBrunoP γ ρ 0 = (ρ 0) ^ (γ - 1) := by
  simp [faaDiBrunoP_def]

@[simp, grind =]
theorem faaDiBrunoPTail_zero (γ : ℝ) (ρ : ℕ → ℝ) : faaDiBrunoPTail γ ρ 0 = 0 := by
  simp [faaDiBrunoPTail_def]

@[simp, grind =]
theorem faaDiBrunoPTail_one (γ : ℝ) (ρ : ℕ → ℝ) : faaDiBrunoPTail γ ρ 1 = 0 := by
  simp [faaDiBrunoPTail_def]

/-- Falling-factorial identity $m! \binom{a}{m} = \prod_{k=0}^{m-1} (a - k)$. -/
theorem factorial_mul_ringChoose_eq_fallingProd (a : ℝ) (m : ℕ) :
    (m.factorial : ℝ) * Ring.choose a m = ∏ k ∈ Finset.range m, (a - (k : ℝ)) := by
  have hsmeval : ∀ k : ℕ, (descPochhammer ℤ k).smeval a =
      ∏ j ∈ Finset.range k, (a - (j : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      congr 1
      simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  rw [← hsmeval m, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- Falling-factorial representation of `faaDiBrunoP` for $N \ge 1$, matching `\eqref{eq:PN}`. -/
theorem faaDiBrunoP_eq_fallingFactorial (γ : ℝ) (ρ : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    faaDiBrunoP γ ρ N =
      (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 1 N, (1 / (ρ 0) ^ m) *
        ∑ lam ∈ partitionSet N m,
          ((∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))) /
            ∏ j : Fin N, ((lam j).factorial : ℝ)) *
            ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) := by
  have hne : N ≠ 0 := by omega
  simp only [faaDiBrunoP_def, hne, ↓reduceIte, factorial_mul_ringChoose_eq_fallingProd]

/-- Falling-factorial representation of `faaDiBrunoPTail`. -/
theorem faaDiBrunoPTail_eq_fallingFactorial (γ : ℝ) (ρ : ℕ → ℝ) (N : ℕ) :
    faaDiBrunoPTail γ ρ N =
      (ρ 0) ^ (γ - 1) * ∑ m ∈ Finset.Icc 2 N, (1 / (ρ 0) ^ m) *
        ∑ lam ∈ partitionSet N m,
          ((∏ k ∈ Finset.range m, (γ - 1 - (k : ℝ))) /
            ∏ j : Fin N, ((lam j).factorial : ℝ)) *
            ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (lam j) := by
  simp only [faaDiBrunoPTail_def, factorial_mul_ringChoose_eq_fallingProd]

/-- For $n \ge 1$, $\pi(n, 1)$ consists solely of the unit vector concentrated at index $n - 1$. -/
theorem partitionSet_one_eq_singleton {n : ℕ} (hn : 1 ≤ n) :
    partitionSet n 1 = {Pi.single ⟨n - 1, by omega⟩ 1} := by
  let jTop : Fin n := ⟨n - 1, by omega⟩
  change partitionSet n 1 = {Pi.single jTop 1}
  ext lam
  rw [mem_partitionSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hsum⟩
    have hex : ∃ j₀ : Fin n, lam j₀ ≠ 0 := by
      by_contra h; push Not at h; simp [h] at hm
    rcases hex with ⟨j₀, hj₀⟩
    have hj₀_eq : lam j₀ = 1 := by
      have hle := Finset.single_le_sum (f := lam) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      omega
    have hzero : ∀ j : Fin n, j ≠ j₀ → lam j = 0 := fun j hj ↦ by
      have h2 : lam j + lam j₀ ≤ ∑ i : Fin n, lam i := by
        rw [← Finset.sum_pair hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      omega
    have hj₀_sum : ∑ j : Fin n, ((j : ℕ) + 1) * lam j = ((j₀ : ℕ) + 1) * lam j₀ :=
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hzero j hj]) (by simp)
    rw [hj₀_sum, hj₀_eq, mul_one] at hsum
    have hj₀_fin : j₀ = jTop := by ext; simp [jTop]; omega
    ext j
    by_cases hj : j = jTop
    · rw [hj, ← hj₀_fin, hj₀_eq, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, hzero j (hj₀_fin ▸ hj)]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single jTop (fun j _ hj ↦ Pi.single_eq_of_ne hj 1)
        (fun h ↦ absurd (Finset.mem_univ jTop) h)]
      exact Pi.single_eq_same jTop 1
    · rw [Finset.sum_eq_single jTop
        (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj 1, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ jTop) h),
        Pi.single_eq_same, mul_one]
      simp [jTop, Nat.sub_add_cancel hn]

/-- For $N \ge 2$, $m \ge 2$, and $\lambda \in \pi(N, m)$, the top coordinate $\lambda_{N-1}$
vanishes. -/
theorem partitionSet_last_eq_zero {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) {lam : Fin N → ℕ}
    (hlam : lam ∈ partitionSet N m) :
    lam ⟨N - 1, by omega⟩ = 0 := by
  rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, hnsum⟩
  by_contra hne
  let jTop : Fin N := ⟨N - 1, by omega⟩
  have hj : (jTop : ℕ) + 1 = N := by simp [jTop]; omega
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin N ↦ ((j : ℕ) + 1) * lam j)
    (Finset.mem_univ jTop)
  rw [hnsum, hj] at hsplit
  have htop_ge : N ≤ N * lam jTop := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hne)
  have herase_zero : ∑ j ∈ Finset.univ.erase jTop, ((j : ℕ) + 1) * lam j = 0 := by omega
  have hall_zero : ∀ j ∈ Finset.univ.erase jTop, lam j = 0 := fun j hjmem ↦ by
    rcases Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp herase_zero) j hjmem) with h1 | h2
    · omega
    · exact h2
  have htop_one : lam jTop = 1 := by rw [herase_zero, add_zero] at hsplit; nlinarith
  have hm1 : ∑ j : Fin N, lam j = 1 := by
    rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ jTop), htop_one,
      Finset.sum_eq_zero hall_zero, add_zero]
  omega

/-- For $N \ge 2$, `faaDiBrunoPTail γ ρ N` depends only on $\rho_0, \ldots, \rho_{N - 1}$ and is
independent of $\rho_N, \rho_{N + 1}, \ldots$. -/
theorem faaDiBrunoPTail_congr (γ : ℝ) {ρ₁ ρ₂ : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hρ : ∀ k < N, ρ₁ k = ρ₂ k) :
    faaDiBrunoPTail γ ρ₁ N = faaDiBrunoPTail γ ρ₂ N := by
  rw [faaDiBrunoPTail_def, faaDiBrunoPTail_def, hρ 0 (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  congr 1
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) + 1 < N
  · rw [hρ ((j : ℕ) + 1) hj]
  · have hj_eq : j = ⟨N - 1, by omega⟩ := by ext; simp; omega
    rw [hj_eq, partitionSet_last_eq_zero hN hm2 hlam, pow_zero, pow_zero]

/-- Decomposition $P_N = (\gamma - 1) \rho_0^{\gamma - 2} \rho_N + P_{N, 2}$ for $N \ge 1$ and
$\rho_0 > 0$. -/
theorem faaDiBrunoP_eq_top_add_tail_of_one_le (γ : ℝ) {ρ : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hρ0 : 0 < ρ 0) :
    faaDiBrunoP γ ρ N = (γ - 1) * (ρ 0) ^ (γ - 2) * ρ N + faaDiBrunoPTail γ ρ N := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hne : N ≠ 0 := by omega
  let jTop : Fin N := ⟨N - 1, by omega⟩
  let u : Fin N → ℕ := Pi.single jTop 1
  rw [faaDiBrunoP_def]
  simp only [hne, ↓reduceIte]
  rw [hIcc, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 N), mul_add, ← faaDiBrunoPTail_def]
  congr 1
  rw [partitionSet_one_eq_singleton hN, Finset.sum_singleton]
  have hprod_fact : (∏ j : Fin N, ((u j).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j = jTop
    · subst hj; simp [u]
    · simp [u, Pi.single_eq_of_ne hj]
  have hprod_rho : (∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (u j)) = ρ N := by
    rw [Finset.prod_eq_single jTop (fun j _ hj ↦ by simp [u, Pi.single_eq_of_ne hj]) (by simp)]
    simp [u, jTop, Nat.sub_add_cancel hN]
  change (ρ 0) ^ (γ - 1) * ((1 / (ρ 0) ^ 1) *
    (((Nat.factorial 1 : ℝ) * Ring.choose (γ - 1) 1 / ∏ j : Fin N, ((u j).factorial : ℝ)) *
      ∏ j : Fin N, (ρ ((j : ℕ) + 1)) ^ (u j))) = (γ - 1) * (ρ 0) ^ (γ - 2) * ρ N
  rw [hprod_fact, hprod_rho, Nat.factorial_one, Nat.cast_one, one_mul, Ring.choose_one_right,
    div_one, pow_one]
  have hrpow : (ρ 0) ^ (γ - 1) * (1 / ρ 0) = (ρ 0) ^ (γ - 2) := by
    rw [one_div, ← div_eq_mul_inv, ← Real.rpow_sub_one hρ0.ne']
    congr 1; ring
  calc
    (ρ 0) ^ (γ - 1) * (1 / ρ 0 * ((γ - 1) * ρ N))
      = ((ρ 0) ^ (γ - 1) * (1 / ρ 0)) * (γ - 1) * ρ N := by ring
    _ = (γ - 1) * (ρ 0) ^ (γ - 2) * ρ N := by rw [hrpow]; ring

/-- Top-plus-tail decomposition $P_N = (\gamma - 1)\rho_0^{\gamma - 2}\rho_N + P_{N, 2}$ for
$N \ge 2$ and $\rho_0 > 0$. -/
theorem faaDiBrunoP_eq_top_add_tail (γ : ℝ) {ρ : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) (hρ0 : 0 < ρ 0) :
    faaDiBrunoP γ ρ N = (γ - 1) * (ρ 0) ^ (γ - 2) * ρ N + faaDiBrunoPTail γ ρ N :=
  faaDiBrunoP_eq_top_add_tail_of_one_le γ (by omega) hρ0

/-- First Faà di Bruno coefficient $P_1 = (\gamma - 1) \rho_0^{\gamma - 2} \rho_1$ for
$\rho_0 > 0$. -/
theorem faaDiBrunoP_one (γ : ℝ) {ρ : ℕ → ℝ} (hρ0 : 0 < ρ 0) :
    faaDiBrunoP γ ρ 1 = (γ - 1) * (ρ 0) ^ (γ - 2) * ρ 1 := by
  rw [faaDiBrunoP_eq_top_add_tail_of_one_le γ le_rfl hρ0, faaDiBrunoPTail_one, add_zero]

private lemma partitionSet_two_two :
    partitionSet 2 2 = {Pi.single (0 : Fin 2) 2} := by
  ext lam
  rw [mem_partitionSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hn⟩
    rw [Fin.sum_univ_two] at hm hn
    ext j
    fin_cases j <;> simp <;> omega
  · rintro rfl
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp

/-- Explicit evaluation of `faaDiBrunoPTail` at $N = 2$ for $\rho_0 > 0$. -/
theorem faaDiBrunoPTail_two (γ : ℝ) {ρ : ℕ → ℝ} (hρ0 : 0 < ρ 0) :
    faaDiBrunoPTail γ ρ 2 = (γ - 1) * (γ - 2) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 := by
  let u : Fin 2 → ℕ := Pi.single 0 2
  have hu0 : u 0 = 2 := Pi.single_eq_same 0 2
  have hu1 : u 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0) 2
  rw [faaDiBrunoPTail_eq_fallingFactorial, Finset.Icc_self, Finset.sum_singleton,
    partitionSet_two_two, Finset.sum_singleton, Finset.prod_range_succ, Finset.prod_range_one]
  change (ρ 0) ^ (γ - 1) * (1 / (ρ 0) ^ 2 *
    (((γ - 1 - ((0 : ℕ) : ℝ)) * (γ - 1 - ((1 : ℕ) : ℝ)) /
      ∏ j : Fin 2, ((u j).factorial : ℝ)) *
      ∏ j : Fin 2, (ρ ((j : ℕ) + 1)) ^ (u j))) = _
  rw [Fin.prod_univ_two, Fin.prod_univ_two, hu0, hu1]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.factorial_two, Nat.cast_ofNat,
    Nat.factorial_zero, mul_one, Fin.val_zero, zero_add, pow_zero]
  have hrpow : (ρ 0) ^ (γ - 1) * (1 / (ρ 0) ^ 2) = (ρ 0) ^ (γ - 3) := by
    rw [one_div, ← div_eq_mul_inv, ← Real.rpow_natCast (ρ 0) 2, ← Real.rpow_sub hρ0]
    congr 1; ring
  calc
    (ρ 0) ^ (γ - 1) * (1 / (ρ 0) ^ 2 * ((γ - 1) * (γ - 1 - 1) / 2 * (ρ 1) ^ 2))
      = ((ρ 0) ^ (γ - 1) * (1 / (ρ 0) ^ 2)) * ((γ - 1) * (γ - 2) / 2 * (ρ 1) ^ 2) := by ring
    _ = (γ - 1) * (γ - 2) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 := by rw [hrpow]; ring

/-- Second Faà di Bruno coefficient
$P_2 = (\gamma - 1) \rho_0^{\gamma - 2} \rho_2 + \frac{(\gamma - 1)(\gamma - 2)}{2}
\rho_0^{\gamma - 3} \rho_1^2$ for $\rho_0 > 0$. -/
theorem faaDiBrunoP_two (γ : ℝ) {ρ : ℕ → ℝ} (hρ0 : 0 < ρ 0) :
    faaDiBrunoP γ ρ 2 =
      (γ - 1) * (ρ 0) ^ (γ - 2) * ρ 2 +
        (γ - 1) * (γ - 2) / 2 * (ρ 0) ^ (γ - 3) * (ρ 1) ^ 2 := by
  rw [faaDiBrunoP_eq_top_add_tail γ le_rfl hρ0, faaDiBrunoPTail_two γ hρ0]

private def ambientPartitionSet (N k m : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (N + 1)).filter fun lam ↦
    (∑ j : Fin N, lam j) = m ∧ (∑ j : Fin N, ((j : ℕ) + 1) * lam j) = k

private lemma mem_ambientPartitionSet_iff {N k m : ℕ} (hk : k ≤ N) {lam : Fin N → ℕ} :
    lam ∈ ambientPartitionSet N k m ↔
      (∑ j : Fin N, lam j) = m ∧ (∑ j : Fin N, ((j : ℕ) + 1) * lam j) = k := by
  rw [ambientPartitionSet, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hj : lam j ≤ ∑ i : Fin N, ((i : ℕ) + 1) * lam i :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
      (Finset.single_le_sum (f := fun i : Fin N ↦ ((i : ℕ) + 1) * lam i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  omega

private lemma sum_update_nat {N : ℕ} (f : Fin N → ℕ → ℕ) (lam : Fin N → ℕ) (r : Fin N) (v : ℕ) :
    (∑ j : Fin N, f j (Function.update lam r v j)) + f r (lam r) =
      (∑ j : Fin N, f j (lam j)) + f r v := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ f j (Function.update lam r v j))
    (Finset.mem_univ r)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ f j (lam j)) (Finset.mem_univ r)
  have heq : ∑ j ∈ Finset.univ.erase r, f j (Function.update lam r v j) =
      ∑ j ∈ Finset.univ.erase r, f j (lam j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h1
  omega

private lemma prod_pow_update_pred {N : ℕ} (h : Fin N → ℝ) (lam : Fin N → ℕ) (r : Fin N)
    (hpos : 1 ≤ lam r) :
    (∏ j : Fin N, (h j) ^ (lam j)) =
      h r * ∏ j : Fin N, (h j) ^ (Function.update lam r (lam r - 1) j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (h j) ^ (lam j)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (h j) ^ (Function.update lam r (lam r - 1) j))
      (Finset.mem_univ r)]
  have heq : ∏ j ∈ Finset.univ.erase r, (h j) ^ (lam j) =
      ∏ j ∈ Finset.univ.erase r, (h j) ^ (Function.update lam r (lam r - 1) j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self, heq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : lam r ≠ 0) with ⟨t, ht⟩
  rw [ht, Nat.succ_sub_one, pow_succ']
  ring

private lemma prod_factorial_update_pred {N : ℕ} (lam : Fin N → ℕ) (r : Fin N)
    (hpos : 1 ≤ lam r) :
    (∏ j : Fin N, ((lam j).factorial : ℝ)) =
      (lam r : ℝ) * ∏ j : Fin N, (((Function.update lam r (lam r - 1) j).factorial : ℝ)) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((lam j).factorial : ℝ)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ ((Function.update lam r (lam r - 1) j).factorial : ℝ)) (Finset.mem_univ r)]
  have heq : ∏ j ∈ Finset.univ.erase r, ((lam j).factorial : ℝ) =
      ∏ j ∈ Finset.univ.erase r, ((Function.update lam r (lam r - 1) j).factorial : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self, heq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : lam r ≠ 0) with ⟨t, ht⟩
  rw [ht, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  ring

private lemma coeff_pow_sum_Icc_ambient {N : ℕ} (a : ℕ → ℝ) :
    ∀ (m k : ℕ), k ≤ N →
      (((∑ j ∈ Finset.Icc 1 N, C (a j) * X ^ j) ^ m).coeff k) =
        ∑ lam ∈ ambientPartitionSet N k m,
          ((m.factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
            ∏ j : Fin N, (a ((j : ℕ) + 1)) ^ (lam j) := by
  let P : ℝ[X] := ∑ j ∈ Finset.Icc 1 N, C (a j) * X ^ j
  have hP : P = ∑ r : Fin N, C (a ((r : ℕ) + 1)) * X ^ ((r : ℕ) + 1) := by
    symm
    refine Finset.sum_nbij (fun r : Fin N ↦ (r : ℕ) + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h; dsimp at h; ext; omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjN⟩
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [pow_zero, coeff_one]
    split_ifs with hk0
    · subst hk0
      have hset : ambientPartitionSet N 0 0 = {0} := by
        ext lam
        rw [mem_ambientPartitionSet_iff (Nat.zero_le N), Finset.mem_singleton]
        exact ⟨fun ⟨h0, _⟩ ↦ funext fun j ↦ (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j),
          fun h ↦ by subst h; simp⟩
      simp [hset]
    · have hempty : ambientPartitionSet N k 0 = ∅ := by
        ext lam
        simp only [mem_ambientPartitionSet_iff hk, Finset.notMem_empty, iff_false]
        rintro ⟨hm0, hk'⟩
        have hall : ∀ j : Fin N, lam j = 0 :=
          fun j ↦ (Finset.sum_eq_zero_iff.mp hm0) j (Finset.mem_univ j)
        simp [hall] at hk'
        exact hk0 hk'.symm
      simp [hempty]
  | succ m ih =>
    intro k hk
    change ((P ^ (m + 1)).coeff k) = _
    rw [pow_succ]
    nth_rw 2 [hP]
    rw [Finset.mul_sum, finsetSum_coeff]
    have hterm (r : Fin N) :
        (P ^ m * (C (a ((r : ℕ) + 1)) * X ^ ((r : ℕ) + 1))).coeff k =
          ∑ lam ∈ ambientPartitionSet N k (m + 1),
            ((lam r : ℝ) / ((m : ℝ) + 1)) *
              (((m + 1).factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              ∏ j : Fin N, (a ((j : ℕ) + 1)) ^ (lam j) := by
      have hshift : (P ^ m * (C (a ((r : ℕ) + 1)) * X ^ ((r : ℕ) + 1))).coeff k =
          if (r : ℕ) + 1 ≤ k then a ((r : ℕ) + 1) * (P ^ m).coeff (k - ((r : ℕ) + 1)) else 0 := by
        rw [← mul_assoc, mul_comm (P ^ m) (C _), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
        split_ifs <;> ring
      rw [hshift]
      split_ifs with hrk
      · rw [ih (k - ((r : ℕ) + 1)) (by omega), Finset.mul_sum]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not (ambientPartitionSet N k (m + 1))
          (fun lam ↦ 1 ≤ lam r)]
        have hzero_part : ∑ lam ∈ (ambientPartitionSet N k (m + 1)).filter (fun lam ↦ ¬ 1 ≤ lam r),
            ((lam r : ℝ) / ((m : ℝ) + 1)) *
              (((m + 1).factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              ∏ j : Fin N, (a ((j : ℕ) + 1)) ^ (lam j) = 0 :=
          Finset.sum_eq_zero fun lam hlam ↦ by
            have h0 : lam r = 0 := by have := (Finset.mem_filter.mp hlam).2; omega
            rw [h0, Nat.cast_zero, zero_div, zero_mul, zero_mul]
        rw [hzero_part, add_zero]
        refine Finset.sum_nbij (fun lam ↦ Function.update lam r (lam r - 1)) ?_ ?_ ?_ ?_
        · intro lam hlam
          rcases Finset.mem_filter.mp hlam with ⟨hmem, hpos⟩
          rcases (mem_ambientPartitionSet_iff hk).mp hmem with ⟨hmsum, hksum⟩
          rw [mem_ambientPartitionSet_iff (by omega)]
          have hs1 := sum_update_nat (fun _ x ↦ x) lam r (lam r - 1)
          have hs2 := sum_update_nat (fun j x ↦ ((j : ℕ) + 1) * x) lam r (lam r - 1)
          have hmul : ((r : ℕ) + 1) * (lam r - 1) + ((r : ℕ) + 1) = ((r : ℕ) + 1) * lam r := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : lam r ≠ 0) with ⟨t, ht⟩
            rw [ht]; simp [Nat.mul_succ]
          exact ⟨by omega, by omega⟩
        · intro lam₁ hlam₁ lam₂ hlam₂ heq
          have hp₁ : 1 ≤ lam₁ r := (Finset.mem_filter.mp hlam₁).2
          have hp₂ : 1 ≤ lam₂ r := (Finset.mem_filter.mp hlam₂).2
          ext j
          by_cases hj : j = r
          · subst hj; have := congrFun heq j; simp only [Function.update_self] at this; omega
          · simpa [Function.update_of_ne hj] using congrFun heq j
        · intro mu hmu
          rcases (mem_ambientPartitionSet_iff (by omega)).mp hmu with ⟨hmsum, hksum⟩
          have hs1 := sum_update_nat (fun _ x ↦ x) mu r (mu r + 1)
          have hs2 := sum_update_nat (fun j x ↦ ((j : ℕ) + 1) * x) mu r (mu r + 1)
          have hmul : ((r : ℕ) + 1) * (mu r + 1) = ((r : ℕ) + 1) * mu r + ((r : ℕ) + 1) :=
            Nat.mul_succ _ _
          refine ⟨Function.update mu r (mu r + 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨(mem_ambientPartitionSet_iff hk).mpr ⟨by omega, by omega⟩, by simp⟩), ?_⟩
          ext j
          dsimp only
          by_cases hj : j = r
          · subst hj; rw [Function.update_self, Function.update_self]; omega
          · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        · intro lam hlam
          have hpos : 1 ≤ lam r := (Finset.mem_filter.mp hlam).2
          let mu := Function.update lam r (lam r - 1)
          have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
          have hlamr_ne : (lam r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmu_fact_ne : (∏ j : Fin N, ((mu j).factorial : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hm_succ : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          change ((lam r : ℝ) / ((m : ℝ) + 1)) *
              (((m + 1).factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              (∏ j : Fin N, (a ((j : ℕ) + 1)) ^ (lam j)) =
            a ((r : ℕ) + 1) *
              (((m.factorial : ℝ) / ∏ j : Fin N, ((mu j).factorial : ℝ)) *
                ∏ j : Fin N, (a ((j : ℕ) + 1)) ^ (mu j))
          rw [prod_factorial_update_pred lam r hpos,
            prod_pow_update_pred (fun j ↦ a ((j : ℕ) + 1)) lam r hpos, hm_succ]
          dsimp [mu] at hmu_fact_ne ⊢
          field_simp [hm1_ne, hlamr_ne, hmu_fact_ne]
      · symm
        refine Finset.sum_eq_zero fun lam hlam ↦ ?_
        rcases (mem_ambientPartitionSet_iff hk).mp hlam with ⟨_, hksum⟩
        have hr0 : lam r = 0 := by
          by_contra hne
          have hge := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)).trans
            (Finset.single_le_sum (f := fun j : Fin N ↦ ((j : ℕ) + 1) * lam j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
          omega
        rw [hr0, Nat.cast_zero, zero_div, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rcases (mem_ambientPartitionSet_iff hk).mp hlam with ⟨hmsum, _⟩
    simp_rw [← Finset.sum_mul]
    have hsum_weights : (∑ r : Fin N, (lam r : ℝ) / ((m : ℝ) + 1)) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hmsum, Nat.cast_add, Nat.cast_one,
        div_self (by positivity)]
    rw [hsum_weights, one_mul]

/-- Polynomial multinomial formula over `partitionSet n m`: for any $n, m \in \mathbb{N}$, the
degree-$n$ coefficient of $(\sum_{j = 1}^n a_j X^j)^m$ equals the sum over $\lambda \in \pi(n, m)$
of $\frac{m!}{\lambda_1! \cdots \lambda_n!} \prod_{j=1}^n a_j^{\lambda_j}$. -/
theorem coeff_pow_sum_Icc_eq_sum_partitionSet (n m : ℕ) (a : ℕ → ℝ) :
    (((∑ j ∈ Finset.Icc 1 n, C (a j) * X ^ j) ^ m).coeff n) =
      ∑ lam ∈ partitionSet n m,
        ((m.factorial : ℝ) / ∏ j : Fin n, ((lam j).factorial : ℝ)) *
          ∏ j : Fin n, (a ((j : ℕ) + 1)) ^ (lam j) :=
  coeff_pow_sum_Icc_ambient a m n le_rfl

private lemma hasFPowerSeriesAt_eval_poly (P : ℝ[X]) :
    HasFPowerSeriesAt (fun x : ℝ ↦ Polynomial.eval x P)
      (FormalMultilinearSeries.ofScalars ℝ P.coeff) 0 := by
  let fp : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * x ^ k
  have hfun : (fun x : ℝ ↦ Polynomial.eval x P) = fp := by
    ext x; exact P.eval_eq_sum_range x
  have han : AnalyticAt ℝ fp 0 := by dsimp [fp]; fun_prop
  have hc : P.coeff = fun n ↦ iteratedDeriv n fp 0 / (n.factorial : ℝ) := by
    ext n
    dsimp [fp]
    rw [iteratedDeriv_fun_sum fun k _ ↦ by fun_prop]
    have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
        iteratedDeriv n (fun z : ℝ ↦ P.coeff k * z ^ k) 0 =
          if n = k then P.coeff k * (k.factorial : ℝ) else 0 := by
      intro k _
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    split_ifs with hn
    · rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    · rw [zero_div]
      exact P.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hser : FormalMultilinearSeries.ofScalars ℝ P.coeff =
      FormalMultilinearSeries.ofScalars ℝ (fun n ↦ iteratedDeriv n fp 0 / (n.factorial : ℝ)) :=
    congrArg _ hc
  rw [hfun, hser]
  exact han.hasFPowerSeriesAt

/-- Coefficient extraction from the truncated polynomial $\sum_{j = 1}^N f(j) X^j$. -/
theorem coeff_sum_Icc_monomial (f : ℕ → ℝ) {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∑ j ∈ Finset.Icc 1 N, C (f j) * X ^ j).coeff k = f k := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_Icc]
  simp [hk1, hkN]

private lemma composition_sum_eq_partitionSet_sum (c d : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p : Composition N, c p.length * ∏ i : Fin p.length, d (p.blocksFun i)) =
      ∑ m ∈ Finset.Icc 1 N, c m *
        ∑ lam ∈ partitionSet N m,
          ((m.factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
            ∏ j : Fin N, (d ((j : ℕ) + 1)) ^ (lam j) := by
  let Q : ℝ[X] := ∑ j ∈ Finset.Icc 1 N, C (d j) * X ^ j
  let R : ℝ[X] := ∑ m ∈ Finset.Icc 1 N, C (c m) * X ^ m
  have hQ0 : Polynomial.eval (0 : ℝ) Q = 0 := by
    rw [Q.eval_eq_sum_range 0]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with _ | k
    · simp [Q, coeff_X_pow]
    · simp
  have hcomp_eval : (fun x : ℝ ↦ Polynomial.eval x (R.comp Q)) =
      (fun u : ℝ ↦ Polynomial.eval u R) ∘ (fun x : ℝ ↦ Polynomial.eval x Q) := by
    ext x; simp [Polynomial.eval_comp]
  have hR_at : HasFPowerSeriesAt (fun u : ℝ ↦ Polynomial.eval u R)
      (FormalMultilinearSeries.ofScalars ℝ R.coeff) (Polynomial.eval (0 : ℝ) Q) := by
    rw [hQ0]; exact hasFPowerSeriesAt_eval_poly R
  have h1 : HasFPowerSeriesAt (fun x : ℝ ↦ Polynomial.eval x (R.comp Q))
      ((FormalMultilinearSeries.ofScalars ℝ R.coeff).comp
        (FormalMultilinearSeries.ofScalars ℝ Q.coeff)) 0 := by
    rw [hcomp_eval]
    exact HasFPowerSeriesAt.comp (g := fun u : ℝ ↦ Polynomial.eval u R)
      (f := fun x : ℝ ↦ Polynomial.eval x Q) hR_at (hasFPowerSeriesAt_eval_poly Q)
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at h1
  have hcoeff_eq := congrFun (hasFPowerSeriesAt_ofScalars_unique (hasFPowerSeriesAt_eval_poly _) h1)
    N
  have hRQ_coeff : (R.comp Q).coeff N = ∑ m ∈ Finset.Icc 1 N, c m * (Q ^ m).coeff N := by
    have hRQ : R.comp Q = ∑ m ∈ Finset.Icc 1 N, C (c m) * Q ^ m := by simp [R, Polynomial.sum_comp]
    rw [hRQ, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ ↦ coeff_C_mul (Q ^ m)
  calc
    (∑ p : Composition N, c p.length * ∏ i : Fin p.length, d (p.blocksFun i))
      = ∑ p : Composition N, R.coeff p.length * ∏ i : Fin p.length, Q.coeff (p.blocksFun i) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hplen_pos : 1 ≤ p.length := by
          by_contra h0
          have hb := p.blocks_sum
          rw [List.length_eq_zero_iff.mp (by omega : p.length = 0), List.sum_nil] at hb
          omega
        rw [coeff_sum_Icc_monomial c hplen_pos p.length_le]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦
          (coeff_sum_Icc_monomial d (p.one_le_blocksFun i) (p.blocksFun_le i)).symm
    _ = (R.comp Q).coeff N := hcoeff_eq.symm
    _ = ∑ m ∈ Finset.Icc 1 N, c m * (Q ^ m).coeff N := hRQ_coeff
    _ = ∑ m ∈ Finset.Icc 1 N, c m *
          ∑ lam ∈ partitionSet N m,
            ((m.factorial : ℝ) / ∏ j : Fin N, ((lam j).factorial : ℝ)) *
              ∏ j : Fin N, (d ((j : ℕ) + 1)) ^ (lam j) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [coeff_pow_sum_Icc_eq_sum_partitionSet N m d]

/-- Power-series expansion of $(f(y))^{\gamma - 1}$ around $y_*$ via `faaDiBrunoP`, matching
`\eqref{eq:seriesPN}`. -/
theorem hasFPowerSeriesAt_rpow_faaDiBrunoP {f : ℝ → ℝ} {ρ : ℕ → ℝ} {y_star : ℝ}
    (γ : ℝ) (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hρ0 : 0 < ρ 0) :
    HasFPowerSeriesAt (fun y ↦ (f y) ^ (γ - 1))
      (FormalMultilinearSeries.ofScalars ℝ (faaDiBrunoP γ ρ)) y_star := by
  have hf0 : f y_star = ρ 0 := hasFPowerSeriesAt_eval_center hf
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ρ k / ρ 0
  let g : ℝ → ℝ := fun y ↦ (ρ 0)⁻¹ * (f y - ρ 0)
  have hg_an : AnalyticAt ℝ g y_star :=
    analyticAt_const.mul (hf.analyticAt.sub analyticAt_const)
  have hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ d) y_star := by
    have hc : d = fun n ↦ iteratedDeriv n g y_star / (n.factorial : ℝ) := by
      ext n
      rcases n with _ | n
      · simp [d, g, hf0]
      · simp only [d, g, Nat.add_one_ne_zero, ↓reduceIte, iteratedDeriv_const_mul_field]
        rw [iteratedDeriv_fun_sub hf.analyticAt.contDiffAt contDiffAt_const, iteratedDeriv_const]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        have hfn : iteratedDeriv (n + 1) f y_star = ((n + 1).factorial : ℝ) * ρ (n + 1) := by
          rw [hasFPowerSeriesAt_coeff_eq_iteratedDeriv_div hf (n + 1), mul_div_cancel₀ _
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
        rw [hfn]
        have hfact : ((n + 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
        field_simp [hfact, hρ0.ne']
    rw [hc]
    exact hg_an.hasFPowerSeriesAt
  have hg0 : g y_star = 0 := by simp [g, hf0]
  have hbin : HasFPowerSeriesAt (fun u ↦ (1 + u) ^ (γ - 1))
      (FormalMultilinearSeries.ofScalars ℝ (Ring.choose (γ - 1) ·)) (g y_star) := by
    rw [hg0]; exact Real.one_add_rpow_hasFPowerSeriesAt_zero
  have hcomp := (hbin.comp hg).const_smul (c := (ρ 0) ^ (γ - 1))
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars, ← FormalMultilinearSeries.ofScalars_smul]
    at hcomp
  have hser : ((ρ 0) ^ (γ - 1)) •
      (fun N ↦ ∑ p : Composition N, Ring.choose (γ - 1) p.length *
        ∏ i : Fin p.length, d (p.blocksFun i)) = faaDiBrunoP γ ρ := by
    ext N
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases N with _ | N
    · have h0 := (hasFPowerSeriesAt_eval_center hcomp).symm
      simpa [Pi.smul_apply, smul_eq_mul, hg0, faaDiBrunoP_zero] using h0
    · rw [composition_sum_eq_partitionSet_sum _ _ (Nat.succ_pos N), faaDiBrunoP_def]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      rcases mem_partitionSet_iff.mp hlam with ⟨hmsum, _⟩
      have hd_prod : (∏ j : Fin (N + 1), (d ((j : ℕ) + 1)) ^ (lam j)) =
          (1 / (ρ 0) ^ m) * ∏ j : Fin (N + 1), (ρ ((j : ℕ) + 1)) ^ (lam j) := by
        have h1 : ∀ j : Fin (N + 1), (d ((j : ℕ) + 1)) ^ (lam j) =
            ((ρ 0)⁻¹) ^ (lam j) * (ρ ((j : ℕ) + 1)) ^ (lam j) := fun j ↦ by
          simp only [d, Nat.add_one_ne_zero, ↓reduceIte, div_eq_inv_mul, mul_pow]
        simp_rw [h1]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmsum, inv_pow, one_div]
      rw [hd_prod]
      ring
  rw [hser] at hcomp
  refine hcomp.congr ?_
  filter_upwards [hf.analyticAt.continuousAt.eventually (lt_mem_nhds (hf0 ▸ hρ0))] with y hfy
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, g]
  have h1g : 0 < 1 + (ρ 0)⁻¹ * (f y - ρ 0) := by
    have heq : 1 + (ρ 0)⁻¹ * (f y - ρ 0) = f y / ρ 0 := by field_simp [hρ0.ne']; ring
    rw [heq]; exact div_pos hfy hρ0
  rw [← Real.mul_rpow hρ0.le h1g.le]
  congr 1
  field_simp [hρ0.ne']; ring

end FaaDiBruno

end Papers.arxiv_2107_12056
