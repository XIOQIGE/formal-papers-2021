module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sum of Two Squares, Sawtooth Kernel, and Taylor Circle Terms

Defines the arithmetic counting function $r_2(m)$, the sawtooth function $\psi(t)$, and the
weighted circle terms $T(Y)$, $R(Y)$, $c_n$, $S_n(Y)$, and $R_n(Y)$ from Sections 1.2 and 2 of
`arXiv:2110.10796v1`.

## Main declarations

* `Papers.arxiv_2110_10796.sumTwoSquares`, `sumTwoSquares_eq_four_mul_sum_kronecker`:
  $r_2(m)$ realized via `TauCeti.BinaryQuadraticForm ℤ` `⟨1, 0, 1⟩` and Jacobi's formula.
* `Papers.arxiv_2110_10796.sawtoothPsi`, `sawtoothCircleSum`, `circleWeightedError`:
  $\psi(t)$, $T(Y)$, and $R(Y)$.
* `Papers.arxiv_2110_10796.taylorCircleCoeff`, `taylorCircleSum`, `taylorCircleError`,
  `taylorCircleError_zero`: $c_n$, $S_n(Y)$, $R_n(Y)$, and $R_0(Y) = \sqrt{2}\,Y\,R(Y)$.

## Source correspondence

Formalizes Section 1.2 notation and Section 2 definitions (``) from
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10796

/-- Number of integer representations $m = a^2 + b^2$ with $(a, b) \in \mathbb{Z}^2$, realized as
`reprCount` of the binary quadratic form `⟨1, 0, 1⟩`. -/
def sumTwoSquares (m : ℕ) : ℕ :=
  (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount m

/-- Definitional unfolding of `sumTwoSquares`. -/
theorem sumTwoSquares_def (m : ℕ) :
    sumTwoSquares m = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount m := by rfl

@[simp, grind =]
theorem sumTwoSquares_zero : sumTwoSquares 0 = 1 :=
  TauCeti.BinaryQuadraticForm.reprCount_zero_right _

/-- Explicit `Finset` box count formula for `sumTwoSquares m`. -/
theorem sumTwoSquares_eq_card_sq_add_sq (m : ℕ) :
    sumTwoSquares m =
      ((Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (m : ℤ))).card := by
  rw [sumTwoSquares_def, TauCeti.BinaryQuadraticForm.reprCount_def,
    TauCeti.BinaryQuadraticForm.reprShell_def, TauCeti.BinaryQuadraticForm.searchBox_def,
    TauCeti.BinaryQuadraticForm.reprBound_mk]
  simp [TauCeti.BinaryQuadraticForm.eval_def]

/-- Number of representations of $1$ as a sum of two integer squares: $r_2(1) = 4$. -/
theorem sumTwoSquares_one : sumTwoSquares 1 = 4 := by
  rw [sumTwoSquares_eq_card_sq_add_sq]
  decide

/-- Jacobi's two-square divisor-sum identity for $m \ge 1$:
$r_2(m) = 4 \sum_{d \mid m} \chi_{-4}(d)$. -/
theorem sumTwoSquares_eq_four_mul_sum_kronecker {m : ℕ} (hm : 1 ≤ m) :
    (sumTwoSquares m : ℤ) = 4 * ∑ d ∈ m.divisors, TauCeti.kroneckerSym (-4) d :=
  TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hm

/-- Membership characterization for the representation shell of `⟨1, 0, 1⟩`. -/
theorem mem_reprShell_sumTwoSquares_iff {m : ℕ} {p : ℤ × ℤ} :
    p ∈ (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell m ↔ p.1 ^ 2 + p.2 ^ 2 = (m : ℤ) := by
  have ha : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
    TauCeti.BinaryQuadraticForm.eval_def]
  simp

/-- The **sawtooth function** $\psi(t) = t - \lfloor t \rfloor - 1 / 2$. -/
noncomputable def sawtoothPsi (t : ℝ) : ℝ := t - (⌊t⌋ : ℝ) - 1 / 2

/-- Definitional unfolding of `sawtoothPsi`. -/
theorem sawtoothPsi_def (t : ℝ) : sawtoothPsi t = t - (⌊t⌋ : ℝ) - 1 / 2 := by rfl

/-- Identification of `sawtoothPsi` with the first periodic Bernoulli kernel
`Asymptotics.periodicBernoulli 1`. -/
theorem sawtoothPsi_eq_periodicBernoulli (t : ℝ) :
    sawtoothPsi t = Asymptotics.periodicBernoulli 1 t := by
  rw [sawtoothPsi_def, Asymptotics.periodicBernoulli_one_eq, Int.fract]

/-- Uniform bound $|\psi(t)| \le 1 / 2$ for all $t \in \mathbb{R}$. -/
theorem abs_sawtoothPsi_le_half (t : ℝ) : |sawtoothPsi t| ≤ 1 / 2 := by
  rw [sawtoothPsi_eq_periodicBernoulli]
  exact Asymptotics.abs_periodicBernoulli_one_le t

/-- Sawtooth counting identity $2u - 2\psi(u) = 2\lfloor u \rfloor + 1$. -/
theorem two_mul_sub_two_mul_sawtoothPsi (u : ℝ) :
    2 * u - 2 * sawtoothPsi u = 2 * (⌊u⌋ : ℝ) + 1 := by
  rw [sawtoothPsi_def]
  ring

/-- The sawtooth sum
$T(Y) = \sum_{0 \le m \le Y} r_2(m) \psi\bigl((Y^2 - m^2)^{1/2}\bigr)$. -/
noncomputable def sawtoothCircleSum (Y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * sawtoothPsi (Real.sqrt (Y ^ 2 - (m : ℝ) ^ 2))

/-- Definitional unfolding of `sawtoothCircleSum`. -/
theorem sawtoothCircleSum_def (Y : ℝ) :
    sawtoothCircleSum Y =
      ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        (sumTwoSquares m : ℝ) * sawtoothPsi (Real.sqrt (Y ^ 2 - (m : ℝ) ^ 2)) := by rfl

/-- The weighted circle lattice point error
$R(Y) = \sum_{0 \le m \le Y} r_2(m) (1 - m / Y)^{1/2} - \frac{2\pi}{3} Y$. -/
noncomputable def circleWeightedError (Y : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)) -
    2 * Real.pi / 3 * Y

/-- Definitional unfolding of `circleWeightedError`. -/
theorem circleWeightedError_def (Y : ℝ) :
    circleWeightedError Y =
      (∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)) -
        2 * Real.pi / 3 * Y := by rfl

/-- The $n$-th Taylor-circle main-term coefficient $c_n$ ($n \in \mathbb{N}$). -/
noncomputable def taylorCircleCoeff (n : ℕ) : ℝ :=
  if n = 0 then (2 : ℝ) ^ (3 / 2 : ℝ) * Real.pi / 3
  else if n = 1 then -(Real.pi / (5 * Real.sqrt 2))
  else -Real.pi * (∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ)))) /
    (Real.sqrt 2 * (2 : ℝ) ^ n * (n : ℝ) * ((n : ℝ) + 3 / 2))

/-- Definitional unfolding of `taylorCircleCoeff`. -/
theorem taylorCircleCoeff_def (n : ℕ) :
    taylorCircleCoeff n =
      if n = 0 then (2 : ℝ) ^ (3 / 2 : ℝ) * Real.pi / 3
      else if n = 1 then -(Real.pi / (5 * Real.sqrt 2))
      else -Real.pi * (∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ)))) /
        (Real.sqrt 2 * (2 : ℝ) ^ n * (n : ℝ) * ((n : ℝ) + 3 / 2)) := by rfl

/-- The $n$-th Taylor-circle weighted lattice sum
$S_n(Y) = \frac{(-1)^n}{n!} (\sqrt{\cdot})^{(n)}(2Y) \sum_{0 \le m \le Y} r_2(m)(Y - m)^{n + 1/2}$.
-/
noncomputable def taylorCircleSum (n : ℕ) (Y : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n Real.sqrt (2 * Y) *
    ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ ((n : ℝ) + 1 / 2)

/-- Definitional unfolding of `taylorCircleSum`. -/
theorem taylorCircleSum_def (n : ℕ) (Y : ℝ) :
    taylorCircleSum n Y =
      ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n Real.sqrt (2 * Y) *
        ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ ((n : ℝ) + 1 / 2) := by rfl

/-- The $n$-th Taylor-circle error term $R_n(Y) = S_n(Y) - c_n Y^2$. -/
noncomputable def taylorCircleError (n : ℕ) (Y : ℝ) : ℝ :=
  taylorCircleSum n Y - taylorCircleCoeff n * Y ^ 2

/-- Definitional unfolding of `taylorCircleError`. -/
theorem taylorCircleError_def (n : ℕ) (Y : ℝ) :
    taylorCircleError n Y = taylorCircleSum n Y - taylorCircleCoeff n * Y ^ 2 := by rfl

/-- Signed half-binomial coefficient identity
$(-1)^n \binom{1/2}{n} = -\frac{1}{2n} \prod_{k=1}^{n-1}(1 - 1/(2k))$ for $n \ge 1$. -/
theorem neg_one_pow_mul_ringChoose_half (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n =
      if n = 0 then 1
      else -(∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ)))) / (2 * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp; norm_num
    · have hsucc : Ring.choose (1 / 2 : ℝ) (n + 1) =
          Ring.choose (1 / 2 : ℝ) n * ((1 / 2 : ℝ) - n) / ((n + 1 : ℕ) : ℝ) := by
        rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
          Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_natCast,
          Polynomial.smeval_X, Nat.factorial_succ, Nat.cast_mul]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      simp only [Nat.succ_ne_zero, ↓reduceIte, hn] at ih ⊢
      rw [pow_succ', mul_assoc, hsucc]
      have hprod : ∏ k ∈ Finset.Icc 1 n, (1 - 1 / (2 * (k : ℝ))) =
          (∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ)))) * (1 - 1 / (2 * (n : ℝ))) := by
        have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
      have hlhs : (-1 : ℝ) * ((-1) ^ n * (Ring.choose (1 / 2 : ℝ) n * ((1 / 2 : ℝ) - n) /
          ((n + 1 : ℕ) : ℝ))) =
          ((-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n) * (((n : ℝ) - 1 / 2) / ((n + 1 : ℕ) : ℝ)) := by
        ring
      rw [hlhs, ih, Nat.add_sub_cancel, hprod]
      have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn1_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

/-- Binomial expression for $\frac{(-1)^n}{n!} (\sqrt{\cdot})^{(n)}(2Y)$ when $Y > 0$. -/
theorem neg_one_pow_div_factorial_mul_iteratedDeriv_sqrt (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n Real.sqrt (2 * Y) =
      (-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n * (2 * Y) ^ ((1 / 2 : ℝ) - n) := by
  have hev : Real.sqrt =ᶠ[nhds (2 * Y)] fun y : ℝ ↦ y ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_gt_nhds (by positivity : (0 : ℝ) < 2 * Y)] with y _
    exact Real.sqrt_eq_rpow y
  rw [hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  have hpoch : (descPochhammer ℝ n).eval (1 / 2 : ℝ) =
      (Nat.factorial n : ℝ) * Ring.choose (1 / 2 : ℝ) n := by
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Ring.choose_eq_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    clear hfac
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_natCast, Polynomial.smeval_X, nsmul_eq_mul, pow_one, pow_zero, mul_one,
        ih]
  rw [hpoch]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Closed-form evaluation of $\frac{(-1)^n}{n!} (\sqrt{\cdot})^{(n)}(2Y)$ for $Y > 0$. -/
theorem iteratedDeriv_sqrt_two_mul (n : ℕ) {Y : ℝ} (hY : 0 < Y) :
    ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n Real.sqrt (2 * Y) =
      if n = 0 then Real.sqrt (2 * Y)
      else -(∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ)))) /
        (2 * (n : ℝ)) * (2 * Y) ^ ((1 / 2 : ℝ) - n) := by
  rw [neg_one_pow_div_factorial_mul_iteratedDeriv_sqrt n hY, neg_one_pow_mul_ringChoose_half]
  by_cases hn : n = 0
  · subst hn
    simp [Real.sqrt_eq_rpow]
  · simp [hn]

/-- Identification of the zeroth Taylor-circle error with the weighted circle error for $Y > 0$:
$R_0(Y) = \sqrt{2}\, Y R(Y)$. -/
theorem taylorCircleError_zero {Y : ℝ} (hY : 0 < Y) :
    taylorCircleError 0 Y = Real.sqrt 2 * Y * circleWeightedError Y := by
  rw [taylorCircleError_def, taylorCircleSum_def, iteratedDeriv_sqrt_two_mul 0 hY,
    taylorCircleCoeff_def, circleWeightedError_def]
  simp only [↓reduceIte]
  have hsum :
      Real.sqrt (2 * Y) *
          ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ ((0 : ℝ) + 1 / 2) =
        Real.sqrt 2 * Y *
          ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : (m : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hm).2
    have h1m : 0 ≤ 1 - (m : ℝ) / Y := by
      rw [sub_nonneg, div_le_one hY]
      exact hm_le
    have hsplit : (Y - (m : ℝ)) ^ ((0 : ℝ) + 1 / 2) =
        Y ^ (1 / 2 : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ) := by
      rw [zero_add, show Y - (m : ℝ) = Y * (1 - (m : ℝ) / Y) by field_simp,
        Real.mul_rpow hY.le h1m]
    rw [hsplit, Real.sqrt_mul zero_le_two, ← Real.sqrt_eq_rpow Y]
    calc Real.sqrt 2 * Real.sqrt Y *
            ((sumTwoSquares m : ℝ) * (Real.sqrt Y * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)))
        = Real.sqrt 2 * (Real.sqrt Y * Real.sqrt Y) *
            ((sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)) := by ring
      _ = Real.sqrt 2 * Y * ((sumTwoSquares m : ℝ) * (1 - (m : ℝ) / Y) ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_self_sqrt hY.le]
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  simp only [Nat.cast_zero] at hsum ⊢
  rw [hsum, h2pow]
  ring

/-- Representation of `taylorCircleCoeff n` in terms of `Ring.choose (1 / 2 : ℝ) n`. -/
theorem taylorCircleCoeff_eq_choose (n : ℕ) :
    taylorCircleCoeff n =
      Real.pi * ((-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n) * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) /
        ((n : ℝ) + 3 / 2) := by
  rw [neg_one_pow_mul_ringChoose_half, taylorCircleCoeff_def]
  by_cases hn0 : n = 0
  · subst hn0
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
    simp [h2]
    ring
  · by_cases hn1 : n = 1
    · subst hn1
      have h2 : (2 : ℝ) ^ (2⁻¹ - 1 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [show (2⁻¹ - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          ← Real.sqrt_eq_rpow]
      simp only [one_ne_zero, ↓reduceIte, tsub_self, Order.lt_one_iff, Finset.Icc_eq_empty_of_lt,
        one_div, mul_inv_rev, Finset.prod_empty, Nat.cast_one, mul_one]
      rw [h2]
      ring
    · simp only [hn0, hn1, ↓reduceIte]
      have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) - n) = Real.sqrt 2 / (2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two,
          Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [h2]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h32_ne : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
      have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      rw [hsq]
      ring

/-- Uniform bound $|(-1)^n \binom{1/2}{n}| \le 1$. -/
theorem abs_neg_one_pow_mul_ringChoose_half_le (n : ℕ) :
    |(-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n| ≤ 1 := by
  rw [neg_one_pow_mul_ringChoose_half]
  split_ifs with hn
  · norm_num
  · have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ))) :=
      Finset.prod_nonneg fun k hk ↦ by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk2 : 1 / (2 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
    have hprod_le : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - 1 / (2 * (k : ℝ))) ≤ 1 :=
      Finset.prod_le_one₀
        (fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hk2 : 1 / (2 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith)
        (fun k _ ↦ by
          have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
          linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [abs_div, abs_neg, abs_of_nonneg hprod_nn, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

end Papers.arxiv_2110_10796
