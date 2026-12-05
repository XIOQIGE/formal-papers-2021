module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.Combinatorics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import PaperLib.Combinatorics.Enumerative.BellPolynomial

/-!
# Bell Polynomial Recurrence and Square-Root Taylor Coefficients

Formalizes the odd double factorial convention, the closed-form coefficients `\mathcal{B}_{nm}`,
the iterated derivatives of `g(\varepsilon) = r \sqrt{1 + \varepsilon}` at `\varepsilon = 0`, and
the partial exponential Bell polynomial recurrence used in the derivation of the Fast Kernel
Transform.

## Main declarations

* `Papers.arxiv_2106_04487.oddDoubleFactorial`: odd double factorial `(2k - 1)!!` with
  convention `(-1)!! = 1` at `k = 0`.
* `Papers.arxiv_2106_04487.bellSqrtCoeff`,
  `Papers.arxiv_2106_04487.bellSqrtCoeff_eq_factorial`,
  `Papers.arxiv_2106_04487.bellSqrtCoeff_step`: coefficients
  `\mathcal{B}_{nm} = (-1)^{n+m} ((2n-2m-1)!! / 2^n) \binom{2n-m-1}{m-1}`, their factorial form,
  and their differential step identity.
* `Papers.arxiv_2106_04487.sqrtDerivAtZero`,
  `Papers.arxiv_2106_04487.iteratedDeriv_mul_sqrt_one_add_zero`: iterated derivatives of
  `g(\varepsilon) = r \sqrt{1 + \varepsilon}` at `\varepsilon = 0`.
* `Papers.arxiv_2106_04487.sqrtBellPoly`,
  `Papers.arxiv_2106_04487.sqrtBellPoly_recurrence`: partial exponential Bell polynomials
  `B_{n,m}(g'(0), \dots, g^{(n-m+1)}(0))` and their binomial recurrence.

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - `\label{lm:bell}` setup & proof equations (lines 727–763): `oddDoubleFactorial`,
    `bellSqrtCoeff`, `bellSqrtCoeff_eq_factorial`, `sqrtDerivAtZero`,
    `iteratedDeriv_mul_sqrt_one_add_zero`, `sqrtBellPoly`, `sqrtBellPoly_recurrence`.
-/

noncomputable section

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2106_04487

section OddDoubleFactorial

/-- Odd double factorial `(2k - 1)!!` for `k ≥ 1`, with the convention `(-1)!! = 1` at `k = 0`. -/
def oddDoubleFactorial (k : ℕ) : ℕ :=
  if k = 0 then 1 else (2 * k - 1)‼

/-- Unfolding equation for `oddDoubleFactorial`. -/
theorem oddDoubleFactorial_def (k : ℕ) :
    oddDoubleFactorial k = if k = 0 then 1 else (2 * k - 1)‼ := by
  rfl

@[simp]
theorem oddDoubleFactorial_zero : oddDoubleFactorial 0 = 1 := by
  unfold oddDoubleFactorial; simp

@[simp]
theorem oddDoubleFactorial_one : oddDoubleFactorial 1 = 1 := by
  unfold oddDoubleFactorial; simp

/-- Step identity `oddDoubleFactorial (k + 1) = (2k + 1) * oddDoubleFactorial k`. -/
theorem oddDoubleFactorial_succ (k : ℕ) :
    oddDoubleFactorial (k + 1) = (2 * k + 1) * oddDoubleFactorial k := by
  rcases k with _ | k
  · simp
  · unfold oddDoubleFactorial
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h1 : 2 * (k + 2) - 1 = (2 * k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    ring

/-- Strict positivity `0 < oddDoubleFactorial k` for all `k : ℕ`. -/
theorem oddDoubleFactorial_pos (k : ℕ) : 0 < oddDoubleFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddDoubleFactorial_succ]
    exact Nat.mul_pos (by omega) ih

/-- Factorial identity `(2k - 1)!! \cdot 2^k k! = (2k)!`. -/
theorem oddDoubleFactorial_mul_two_pow_mul_factorial (k : ℕ) :
    oddDoubleFactorial k * (2 ^ k * k.factorial) = (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [oddDoubleFactorial_succ, pow_succ, Nat.factorial_succ]
    have h1 : (2 * k + 1) * oddDoubleFactorial k * (2 ^ k * 2 * ((k + 1) * k.factorial)) =
        (2 * k + 2) * ((2 * k + 1) * (oddDoubleFactorial k * (2 ^ k * k.factorial))) := by ring
    rw [h1, ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]

end OddDoubleFactorial

section BellSqrtCoefficients

/-- Closed-form radial derivative coefficients
`\mathcal{B}_{nm} = (-1)^{n+m} \frac{(2n-2m-1)!!}{2^n} \binom{2n-m-1}{m-1}` for `1 ≤ m ≤ n`, and
`0` otherwise. -/
def bellSqrtCoeff (n m : ℕ) : ℝ :=
  if 1 ≤ m ∧ m ≤ n then
    (-1 : ℝ) ^ (n + m) * (oddDoubleFactorial (n - m) : ℝ) / (2 : ℝ) ^ n *
      ((2 * n - m - 1).choose (m - 1) : ℝ)
  else 0

/-- Unfolding equation for `bellSqrtCoeff`. -/
theorem bellSqrtCoeff_def (n m : ℕ) :
    bellSqrtCoeff n m =
      if 1 ≤ m ∧ m ≤ n then
        (-1 : ℝ) ^ (n + m) * (oddDoubleFactorial (n - m) : ℝ) / (2 : ℝ) ^ n *
          ((2 * n - m - 1).choose (m - 1) : ℝ)
      else 0 := by
  rfl

/-- Vanishing of `bellSqrtCoeff n m` outside `1 ≤ m ≤ n`. -/
theorem bellSqrtCoeff_of_not {n m : ℕ} (h : ¬ (1 ≤ m ∧ m ≤ n)) : bellSqrtCoeff n m = 0 := by
  simp [bellSqrtCoeff, h]

/-- Base value `\mathcal{B}_{1,1} = 1/2`. -/
theorem bellSqrtCoeff_one_one : bellSqrtCoeff 1 1 = 1 / 2 := by
  unfold bellSqrtCoeff; simp

/-- Factorial representation
`\mathcal{B}_{nm} = (-1)^{n+m} \frac{(2n-m-1)!}{(m-1)!(n-m)! 2^{2n-m}}` for `1 ≤ m ≤ n`. -/
theorem bellSqrtCoeff_eq_factorial {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    bellSqrtCoeff n m =
      (-1 : ℝ) ^ (n + m) * ((2 * n - m - 1).factorial : ℝ) /
        (((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) * (2 : ℝ) ^ (2 * n - m)) := by
  unfold bellSqrtCoeff
  simp only [hm1, hmn, and_self, ↓reduceIte]
  have hsub : (2 * n - m - 1) - (m - 1) = 2 * (n - m) := by omega
  have hch : ((2 * n - m - 1).choose (m - 1) : ℝ) *
      (((m - 1).factorial : ℝ) * ((2 * (n - m)).factorial : ℝ)) =
      ((2 * n - m - 1).factorial : ℝ) := by
    exact_mod_cast (by
      rw [← hsub, ← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial (by omega))
  have hdf : (oddDoubleFactorial (n - m) : ℝ) *
      ((2 : ℝ) ^ (n - m) * ((n - m).factorial : ℝ)) = ((2 * (n - m)).factorial : ℝ) := by
    exact_mod_cast oddDoubleFactorial_mul_two_pow_mul_factorial (n - m)
  have hpow : (2 : ℝ) ^ (2 * n - m) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2nm : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hmf : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnmf : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : (oddDoubleFactorial (n - m) : ℝ) * ((2 * n - m - 1).choose (m - 1) : ℝ) /
      (2 : ℝ) ^ n =
      ((2 * n - m - 1).factorial : ℝ) /
        (((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) * (2 : ℝ) ^ (2 * n - m)) := by
    rw [hpow]
    field_simp [h2n, h2nm, hmf, hnmf]
    calc
      (oddDoubleFactorial (n - m) : ℝ) * ((2 * n - m - 1).choose (m - 1) : ℝ) *
          ((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) * (2 : ℝ) ^ (n - m)
        = ((2 * n - m - 1).choose (m - 1) : ℝ) *
            (((m - 1).factorial : ℝ) *
              ((oddDoubleFactorial (n - m) : ℝ) *
                ((2 : ℝ) ^ (n - m) * ((n - m).factorial : ℝ)))) := by ring
      _ = ((2 * n - m - 1).factorial : ℝ) := by rw [hdf, hch]
  calc
    (-1 : ℝ) ^ (n + m) * (oddDoubleFactorial (n - m) : ℝ) / (2 : ℝ) ^ n *
        ((2 * n - m - 1).choose (m - 1) : ℝ)
      = (-1 : ℝ) ^ (n + m) *
          ((oddDoubleFactorial (n - m) : ℝ) * ((2 * n - m - 1).choose (m - 1) : ℝ) /
            (2 : ℝ) ^ n) := by ring
    _ = (-1 : ℝ) ^ (n + m) * (((2 * n - m - 1).factorial : ℝ) /
          (((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) * (2 : ℝ) ^ (2 * n - m))) := by
        rw [h1]
    _ = (-1 : ℝ) ^ (n + m) * ((2 * n - m - 1).factorial : ℝ) /
          (((m - 1).factorial : ℝ) * ((n - m).factorial : ℝ) * (2 : ℝ) ^ (2 * n - m)) := by ring

/-- Two-term differential recurrence
`\mathcal{B}_{n+1,m} = \frac{1}{2} \mathcal{B}_{n,m-1} + (m/2 - n) \mathcal{B}_{n,m}` for
`1 ≤ n` and `1 ≤ m ≤ n + 1`. -/
theorem bellSqrtCoeff_step {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    bellSqrtCoeff (n + 1) m =
      (1 / 2 : ℝ) * bellSqrtCoeff n (m - 1) +
        ((m : ℝ) / 2 - (n : ℝ)) * bellSqrtCoeff n m := by
  rcases eq_or_lt_of_le hmn with rfl | hmn_lt
  · rw [Nat.add_sub_cancel,
      show bellSqrtCoeff n (n + 1) = 0 from bellSqrtCoeff_of_not (by omega),
      bellSqrtCoeff_eq_factorial (by omega) le_rfl, bellSqrtCoeff_eq_factorial hn le_rfl]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
      mul_zero, add_zero,
      show 2 * (n + 1) - (n + 1) = n + 1 by omega,
      show 2 * n - n = n by omega]
    have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      have h1 : ((n - 1 + 1).factorial : ℝ) =
          ((n - 1 + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hcast : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show n - 1 + 1 = n by omega)
      calc
        (n.factorial : ℝ) = ((n - 1 + 1).factorial : ℝ) :=
            congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
        _ = ((n - 1 + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := h1
        _ = (n : ℝ) * ((n - 1).factorial : ℝ) := by rw [hcast]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnm1f : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [pow_succ, hfac]
    field_simp [hn_ne, hnm1f, h2]
    ring
  · rcases eq_or_lt_of_le hm1 with rfl | hm2
    · simp only [Nat.sub_self]
      rw [show bellSqrtCoeff n 0 = 0 from bellSqrtCoeff_of_not (by omega),
        bellSqrtCoeff_eq_factorial le_rfl (by omega),
        bellSqrtCoeff_eq_factorial le_rfl hn]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero, zero_add,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        show 2 * n + 1 - 1 = 2 * n by omega,
        show 2 * n - 1 - 1 = 2 * n - 2 by omega,
        show n + 1 - 1 = n by omega]
      have hfac1 : ((2 * n).factorial : ℝ) =
          (2 * (n : ℝ)) * ((2 * (n : ℝ) - 1) * ((2 * n - 2).factorial : ℝ)) := by
        have h2 : ((2 * n).factorial : ℝ) =
            (((2 * n - 2) + 2 : ℕ) : ℝ) * ((((2 * n - 2) + 1 : ℕ) : ℝ) *
              ((2 * n - 2).factorial : ℝ)) := by
          rw [show 2 * n = ((2 * n - 2) + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hc1 : (((2 * n - 2) + 2 : ℕ) : ℝ) = 2 * (n : ℝ) := by
          exact_mod_cast (show (2 * n - 2) + 2 = 2 * n by omega)
        have hc2 : (((2 * n - 2) + 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          have : (((2 * n - 2) + 2 : ℕ) : ℝ) = (((2 * n - 2) + 1 : ℕ) : ℝ) + 1 := by
            push_cast; ring
          linarith
        rw [h2, hc1, hc2]
      have hfac2 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have h1 : ((n - 1 + 1).factorial : ℝ) =
            ((n - 1 + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (show n - 1 + 1 = n by omega)
        calc
          (n.factorial : ℝ) = ((n - 1 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((n - 1 + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := h1
          _ = (n : ℝ) * ((n - 1).factorial : ℝ) := by rw [hcast]
      have hp1 : (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n - 2) * 8 := by
        rw [show 2 * n + 1 = (2 * n - 2) + 3 by omega, pow_add]; norm_num
      have hp2 : (2 : ℝ) ^ (2 * n - 1) = (2 : ℝ) ^ (2 * n - 2) * 2 := by
        rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_add]; norm_num
      have hsign1 : (-1 : ℝ) ^ (n + 1 + 1) = -((-1 : ℝ) ^ (n + 1)) := by
        rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]; ring
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hnm1f : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (2 : ℝ) ^ (2 * n - 2) ≠ 0 := by positivity
      rw [hsign1, hp1, hp2, hfac1, hfac2]
      field_simp [hn_ne, hnm1f, h2]
      ring
    · rw [bellSqrtCoeff_eq_factorial (by omega) (by omega),
        bellSqrtCoeff_eq_factorial (by omega) (by omega),
        bellSqrtCoeff_eq_factorial (by omega) (by omega)]
      have hsub_top : 2 * n - (m - 1) - 1 = 2 * n - m := by omega
      have hsub_m : m - 1 - 1 = m - 2 := by omega
      have hsub_nm : n - (m - 1) = n - m + 1 := by omega
      rw [hsub_top, hsub_m, hsub_nm]
      have hfac_top : ((2 * (n + 1) - m - 1).factorial : ℝ) =
          (2 * (n : ℝ) - (m : ℝ) + 1) * ((2 * (n : ℝ) - (m : ℝ)) *
            ((2 * n - m - 1).factorial : ℝ)) := by
        have h1 : ((2 * n - m - 1 + 2).factorial : ℝ) =
            (2 * (n : ℝ) - (m : ℝ) + 1) * ((2 * (n : ℝ) - (m : ℝ)) *
              ((2 * n - m - 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          have hcast : ((2 * n - m - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast; ring
          push_cast; rw [hcast]; ring
        calc
          ((2 * (n + 1) - m - 1).factorial : ℝ) = ((2 * n - m - 1 + 2).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = (2 * (n : ℝ) - (m : ℝ) + 1) * ((2 * (n : ℝ) - (m : ℝ)) *
                ((2 * n - m - 1).factorial : ℝ)) := h1
      have hfac_mid : ((2 * n - m).factorial : ℝ) =
          (2 * (n : ℝ) - (m : ℝ)) * ((2 * n - m - 1).factorial : ℝ) := by
        have h1 : ((2 * n - m - 1 + 1).factorial : ℝ) =
            (2 * (n : ℝ) - (m : ℝ)) * ((2 * n - m - 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          have hcast : ((2 * n - m - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast; ring
          push_cast; rw [hcast]; ring
        calc
          ((2 * n - m).factorial : ℝ) = ((2 * n - m - 1 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = (2 * (n : ℝ) - (m : ℝ)) * ((2 * n - m - 1).factorial : ℝ) := h1
      have hfac_m : ((m - 1).factorial : ℝ) = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := by
        have h1 : ((m - 2 + 1).factorial : ℝ) = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast; rw [hcast]; ring
        calc
          ((m - 1).factorial : ℝ) = ((m - 2 + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := h1
      have hfac_nm :
          ((n - m + 1).factorial : ℝ) = ((n : ℝ) - (m : ℝ) + 1) * ((n - m).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hcast : ((n - m + 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast]
      have hfac_nm1 :
          ((n + 1 - m).factorial : ℝ) = ((n : ℝ) - (m : ℝ) + 1) * ((n - m).factorial : ℝ) := by
        calc
          ((n + 1 - m).factorial : ℝ) = ((n - m + 1).factorial : ℝ) :=
              congrArg (fun k : ℕ ↦ (k.factorial : ℝ)) (by omega)
          _ = ((n : ℝ) - (m : ℝ) + 1) * ((n - m).factorial : ℝ) := hfac_nm
      have hm2f : ((m - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnmf : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hnm1_ne : (n : ℝ) - (m : ℝ) + 1 ≠ 0 := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
        linarith
      have hpow1 : (2 : ℝ) ^ (2 * (n + 1) - m) = (2 : ℝ) ^ (2 * n - m) * 4 := by
        rw [show 2 * (n + 1) - m = (2 * n - m) + 2 by omega, pow_add]; norm_num
      have hpow2 : (2 : ℝ) ^ (2 * n - (m - 1)) = (2 : ℝ) ^ (2 * n - m) * 2 := by
        rw [show 2 * n - (m - 1) = (2 * n - m) + 1 by omega, pow_add]; norm_num
      have h2 : (2 : ℝ) ^ (2 * n - m) ≠ 0 := by positivity
      rw [hfac_top, hfac_mid, hfac_m, hfac_nm, hfac_nm1, hpow1, hpow2]
      have hsign1 : (-1 : ℝ) ^ (n + 1 + m) = -((-1 : ℝ) ^ (n + m)) := by
        rw [show n + 1 + m = (n + m) + 1 by omega, pow_succ]; ring
      have hsign2 : (-1 : ℝ) ^ (n + (m - 1)) = -((-1 : ℝ) ^ (n + m)) := by
        rw [show n + m = (n + (m - 1)) + 1 by omega, pow_succ]; ring
      rw [hsign1, hsign2]
      field_simp [hm2f, hnmf, hm1_ne, hnm1_ne, h2]
      ring

end BellSqrtCoefficients

section SqrtDerivativesAndBell

/-- `i`-th derivative of `g(\varepsilon) = r \sqrt{1 + \varepsilon}` evaluated at
`\varepsilon = 0`: `g^{(i)}(0) = (-1)^{i+1} ((2i - 3)!! / 2^i) r` for `i ≥ 1`, and `r` at
`i = 0`. -/
def sqrtDerivAtZero (r : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then r
  else (-1 : ℝ) ^ (i + 1) * (oddDoubleFactorial (i - 1) : ℝ) / (2 : ℝ) ^ i * r

/-- Unfolding equation for `sqrtDerivAtZero`. -/
theorem sqrtDerivAtZero_def (r : ℝ) (i : ℕ) :
    sqrtDerivAtZero r i =
      if i = 0 then r
      else (-1 : ℝ) ^ (i + 1) * (oddDoubleFactorial (i - 1) : ℝ) / (2 : ℝ) ^ i * r := by
  rfl

@[simp]
theorem sqrtDerivAtZero_zero (r : ℝ) : sqrtDerivAtZero r 0 = r := by
  unfold sqrtDerivAtZero; simp

@[simp]
theorem sqrtDerivAtZero_one (r : ℝ) : sqrtDerivAtZero r 1 = (1 / 2 : ℝ) * r := by
  unfold sqrtDerivAtZero; simp

/-- Derivative of `t ↦ c * (1 + t) ^ a` on `(-1, \infty)`. -/
lemma hasDerivAt_mul_rpow_one_add (c a : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ c * (1 + t) ^ a) (c * a * (1 + x) ^ (a - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hpos : 0 < 1 + x := by linarith
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ a) (1 * a * (1 + x) ^ (a - 1)) x :=
    HasDerivAt.rpow_const h1 (Or.inl hpos.ne')
  simpa [mul_assoc] using h2.const_mul c

private lemma iteratedDeriv_mul_sqrt_one_add_on_Ioi (r : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    Set.EqOn (iteratedDeriv i (fun ε : ℝ ↦ r * Real.sqrt (1 + ε)))
      (fun x : ℝ ↦ sqrtDerivAtZero r i * (1 + x) ^ ((1 / 2 : ℝ) - (i : ℝ)))
      (Set.Ioi (-1 : ℝ)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [iteratedDeriv_one]
    have hfun : (fun ε : ℝ ↦ r * Real.sqrt (1 + ε)) =
        (fun ε : ℝ ↦ r * (1 + ε) ^ (1 / 2 : ℝ)) := by
      ext ε; rw [Real.sqrt_eq_rpow]
    rw [hfun, (hasDerivAt_mul_rpow_one_add r (1 / 2 : ℝ) hx).deriv, sqrtDerivAtZero_one]
    push_cast
    ring
  | succ k hk ih =>
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [iteratedDeriv_succ]
    have heq : deriv (iteratedDeriv k (fun ε : ℝ ↦ r * Real.sqrt (1 + ε))) x =
        deriv (fun t : ℝ ↦ sqrtDerivAtZero r k * (1 + t) ^ ((1 / 2 : ℝ) - (k : ℝ))) x :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) ih)
    rw [heq, (hasDerivAt_mul_rpow_one_add _ _ hx).deriv]
    have hcoeff : sqrtDerivAtZero r k * ((1 / 2 : ℝ) - (k : ℝ)) = sqrtDerivAtZero r (k + 1) := by
      unfold sqrtDerivAtZero
      have hk0 : k ≠ 0 := by omega
      have hk1 : k + 1 ≠ 0 := by omega
      simp only [hk0, hk1, ↓reduceIte, Nat.add_sub_cancel]
      have hstep : (oddDoubleFactorial k : ℝ) =
          (2 * (k : ℝ) - 1) * (oddDoubleFactorial (k - 1) : ℝ) := by
        have h := oddDoubleFactorial_succ (k - 1)
        rw [show k - 1 + 1 = k by omega] at h
        have h' : (oddDoubleFactorial k : ℝ) =
            (((2 * (k - 1) + 1 : ℕ) : ℝ)) * (oddDoubleFactorial (k - 1) : ℝ) := by
          exact_mod_cast h
        have hcast : ((2 * (k - 1) + 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast; ring
        rw [h', hcast]
      rw [hstep, pow_succ, show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]
      ring
    rw [hcoeff]
    push_cast
    ring_nf

/-- Iterated derivatives of `g(\varepsilon) = r \sqrt{1 + \varepsilon}` at `\varepsilon = 0`:
for `i ≥ 1`, `g^{(i)}(0) = (-1)^{i+1} ((2i - 3)!! / 2^i) r`. -/
theorem iteratedDeriv_mul_sqrt_one_add_zero (r : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    iteratedDeriv i (fun ε : ℝ ↦ r * Real.sqrt (1 + ε)) 0 = sqrtDerivAtZero r i := by
  have h := iteratedDeriv_mul_sqrt_one_add_on_Ioi r hi (show (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) by norm_num)
  simpa using h

/-- Partial exponential Bell polynomial `B_{n,m}(g'(0), \dots, g^{(n-m+1)}(0))` for
`g(\varepsilon) = r \sqrt{1 + \varepsilon}`. -/
def sqrtBellPoly (r : ℝ) (n m : ℕ) : ℝ :=
  ((n.factorial : ℝ) / (m.factorial : ℝ)) *
    ordBellPoly n m (fun i ↦ sqrtDerivAtZero r i / (i.factorial : ℝ))

/-- Unfolding equation for `sqrtBellPoly`. -/
theorem sqrtBellPoly_def (r : ℝ) (n m : ℕ) :
    sqrtBellPoly r n m =
      ((n.factorial : ℝ) / (m.factorial : ℝ)) *
        ordBellPoly n m (fun i ↦ sqrtDerivAtZero r i / (i.factorial : ℝ)) := by
  rfl

@[simp]
theorem sqrtBellPoly_zero_zero (r : ℝ) : sqrtBellPoly r 0 0 = 1 := by
  simp [sqrtBellPoly]

@[simp]
theorem sqrtBellPoly_zero_right (r : ℝ) (n : ℕ) (hn : 1 ≤ n) : sqrtBellPoly r n 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [sqrtBellPoly]

private lemma ordBellPoly_succ_eq_sum (n m : ℕ) (x : ℕ → ℝ) :
    ordBellPoly n (m + 1) x = ∑ j ∈ Finset.Icc 1 n, x j * ordBellPoly (n - j) m x := by
  rcases n with _ | n'
  · simp [ordBellPoly_zero_succ]
  · exact ordBellPoly_succ_succ n' m x

private lemma ordBellPoly_deriv_recurrence (m : ℕ) (x : ℕ → ℝ) :
    ∀ n : ℕ, (n : ℝ) * ordBellPoly n (m + 1) x =
      ((m + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * x i * ordBellPoly (n - i) m x := by
  induction m with
  | zero =>
    intro n
    rcases n with _ | n'
    · simp
    · rw [ordBellPoly_one (by omega)]
      have hterm : ∀ i ∈ Finset.Icc 1 (n' + 1),
          (i : ℝ) * x i * ordBellPoly (n' + 1 - i) 0 x =
            if i = n' + 1 then ((n' + 1 : ℕ) : ℝ) * x (n' + 1) else 0 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        split_ifs with h
        · subst h
          simp
        · obtain ⟨k, hk⟩ : ∃ k, n' + 1 - i = k + 1 := ⟨n' - i, by omega⟩
          rw [hk, ordBellPoly_succ_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 (n' + 1)) (n' + 1)]
      have hmem : n' + 1 ∈ Finset.Icc 1 (n' + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      simp [hmem]
  | succ m ih =>
    intro n
    rw [ordBellPoly_succ_eq_sum n (m + 1) x]
    have hsplit_n :
        (n : ℝ) * (∑ j ∈ Finset.Icc 1 n, x j * ordBellPoly (n - j) (m + 1) x) =
        (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * x j * ordBellPoly (n - j) (m + 1) x) +
        ∑ j ∈ Finset.Icc 1 n, x j * (((n - j : ℕ) : ℝ) * ordBellPoly (n - j) (m + 1) x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hcast : (n : ℝ) = (j : ℝ) + ((n - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj.2]; ring
      rw [hcast]
      ring
    rw [hsplit_n]
    have hswap :
        ∑ j ∈ Finset.Icc 1 n, x j * (((n - j : ℕ) : ℝ) * ordBellPoly (n - j) (m + 1) x) =
        ((m + 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * x i * ordBellPoly (n - i) (m + 1) x := by
      have h1 :
          ∑ j ∈ Finset.Icc 1 n, x j * (((n - j : ℕ) : ℝ) * ordBellPoly (n - j) (m + 1) x) =
          ((m + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (n - j),
              x j * ((i : ℝ) * x i * ordBellPoly (n - j - i) m x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ih (n - j), mul_left_comm (x j), Finset.mul_sum]
      rw [h1]
      congr 1
      have h2 :
          (∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (n - j),
            x j * ((i : ℝ) * x i * ordBellPoly (n - j - i) m x)) =
          ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
            if i + j ≤ n then x j * ((i : ℝ) * x i * ordBellPoly (n - j - i) m x) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [← Finset.sum_filter]
        have hfil : (Finset.Icc 1 n).filter (fun i ↦ i + j ≤ n) = Finset.Icc 1 (n - j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfil]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [← Finset.sum_filter]
      have hfil : (Finset.Icc 1 n).filter (fun j ↦ i + j ≤ n) = Finset.Icc 1 (n - i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfil, ordBellPoly_succ_eq_sum (n - i) m x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - j - i = n - i - j by omega]
      ring
    rw [hswap]
    push_cast
    ring

/-- Binomial recurrence for the partial exponential Bell polynomials: for `1 ≤ m ≤ n`,
`B_{n,m} = \sum_{i=1}^{n-m+1} \binom{n-1}{i-1} g^{(i)}(0) B_{n-i, m-1}`. -/
theorem sqrtBellPoly_recurrence (r : ℝ) (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    sqrtBellPoly r n m =
      ∑ i ∈ Finset.Icc 1 (n - m + 1),
        ((n - 1).choose (i - 1) : ℝ) * sqrtDerivAtZero r i * sqrtBellPoly r (n - i) (m - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold sqrtBellPoly
  let x : ℕ → ℝ := fun i ↦ sqrtDerivAtZero r i / (i.factorial : ℝ)
  have hrec := ordBellPoly_deriv_recurrence m' x (n' + 1)
  have hn1_ne : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n'
  have hord : ordBellPoly (n' + 1) (m' + 1) x =
      (((m' + 1 : ℕ) : ℝ) / ((n' + 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.Icc 1 (n' + 1 - (m' + 1) + 1),
          (i : ℝ) * x i * ordBellPoly (n' + 1 - i) m' x := by
    have htrunc :
        ∑ i ∈ Finset.Icc 1 (n' + 1), (i : ℝ) * x i * ordBellPoly (n' + 1 - i) m' x =
        ∑ i ∈ Finset.Icc 1 (n' + 1 - (m' + 1) + 1),
          (i : ℝ) * x i * ordBellPoly (n' + 1 - i) m' x := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_).symm
      intro i hi hi_not
      rw [Finset.mem_Icc] at hi hi_not
      rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero]
    rw [htrunc] at hrec
    field_simp [hn1_ne]
    linear_combination hrec
  change (((n' + 1).factorial : ℝ) / ((m' + 1).factorial : ℝ)) *
      ordBellPoly (n' + 1) (m' + 1) x = _
  rw [hord, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hch : ((n'.choose (i - 1) : ℝ)) * ((i - 1).factorial : ℝ) *
      ((n' + 1 - i).factorial : ℝ) = (n'.factorial : ℝ) := by
    exact_mod_cast (by
      rw [show n' + 1 - i = n' - (i - 1) by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega))
  have hfac_n : ((n' + 1).factorial : ℝ) = ((n' + 1 : ℕ) : ℝ) * (n'.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_m : ((m' + 1).factorial : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_i : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
    rw [show i = (i - 1) + 1 by omega, Nat.factorial_succ]
    have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      exact_mod_cast (show i - 1 + 1 = i by omega)
    push_cast; rw [hcast]
  have hni_f : ((n' + 1 - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have him1_f : ((i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have hm_f : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m'
  dsimp only [x]
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hfac_n, hfac_m, hfac_i]
  field_simp [hni_f, him1_f, hi_ne, hm_f, hm1_ne, hn1_ne]
  rw [← hch]
  ring

/-- Splitting helper `\sum_{i=1}^{N+1} f(i) = f(1) + \sum_{j=0}^{N-1} f(j + 2)`. -/
lemma sum_Icc_one_succ (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (N + 1), f i = f 1 + ∑ j ∈ Finset.range N, f (j + 2) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    ring

end SqrtDerivativesAndBell

end Papers.arxiv_2106_04487
