module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dmitry V. Dolgy, Dae san Kim,
   Hye Kyung Kim, Seong Ho Park, "A note on degenerate generalized Laguerre polynomials and Lah
   numbers", arXiv:2107.02571, https://arxiv.org/abs/2107.02571. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2107_02571.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Rodrigues-Type and Higher-Order Derivative Formulas

This module formalizes Theorems 2, 3, 4, 5 and Corollary 6 of arXiv:2107.02571 (Section 2,
lines 168--283), proving the higher-order derivative formulas for $x^\alpha e_\lambda(-a / x)$,
Rodrigues' type formula for `degGenLaguerre ℝ lam α n`, the Lah-number expression for
`degGenLaguerre K lam (-1) n`, and the higher-order derivative formulas for
$e_\lambda(1 / x)$.

## Main declarations

* `degGenLaguerre_ladder`: purely polynomial ladder identity
  `X * (1 + C lam * X) * (degGenLaguerre K lam β n).derivative +`
  `(C (β + n + 1) - X) * degGenLaguerre K lam β n = C (n + 1) * degGenLaguerre K lam β (n + 1)`.
* `iteratedDeriv_rpow_mul_degenerateExp_neg_div`:
  `iteratedDeriv n (fun u ↦ u ^ α * Real.degenerateExp lam 1 (-a / u)) x =`
  `(-1) ^ n * x ^ (α - n) * n ! * Real.degenerateExp lam 1 (-a / x) *`
  `(degGenLaguerre ℝ lam (-α - 1) n).eval (a / (x - a * lam))`
  for `0 < x` and `0 < 1 + lam * (-a / x)`.
* `rodrigues_degGenLaguerre`, `rodrigues_degGenLaguerre_neg_one`: Rodrigues' type formula
  `x ^ (-α) / (n ! * Real.degenerateExp lam 1 (-x)) *`
  `iteratedDeriv n (fun u ↦ Real.degenerateExp lam 1 (-u) * u ^ (n + α)) x =`
  `(degGenLaguerre ℝ lam α n).eval (x / (1 - lam * x))`
  for `0 < x`, `0 < 1 - lam * x`, and its specialization at $\alpha = -1$.
* `degGenLaguerre_neg_one_eq_sum_lahNumber`, `degGenLaguerre_neg_one_eq_sum_choose`,
  `eval_degGenLaguerre_neg_one_eq_sum_lahNumber`: Lah-number and binomial expansions of
  `degGenLaguerre K lam (-1) n` over any characteristic-zero field `K` and over `ℝ`.
* `iteratedDeriv_degenerateExp_one_div`, `iteratedDeriv_degenerateExp_one_div_eq_choose`:
  `iteratedDeriv n (fun u ↦ Real.degenerateExp lam 1 (1 / u)) x` for `1 ≤ n`, `x ≠ 0`,
  `0 < 1 + lam / x`.
* `exists_rodrigues_witness`: non-vacuity witness checking the joint analytic domain conditions and
  concrete polynomial, Rodrigues, and derivative evaluations.

## Source correspondence

* `main.tex` (arXiv:2107.02571, Section 2, lines 168--283):
  - Equation (10) & Theorem 2: `iteratedDeriv_rpow_mul_degenerateExp_neg_div`.
  - Eqs. (11)--(12) & Theorem 3: `rodrigues_degGenLaguerre`,
    `rodrigues_degGenLaguerre_neg_one`.
  - Eqs. (13)--(15) & Theorem 4: `degGenLaguerre_neg_one_eq_sum_lahNumber`,
    `degGenLaguerre_neg_one_eq_sum_choose`, `eval_degGenLaguerre_neg_one_eq_sum_lahNumber`.
  - Eq. (19), Theorem 5 & Corollary 6: `iteratedDeriv_degenerateExp_one_div`,
    `iteratedDeriv_degenerateExp_one_div_eq_choose`.
-/

@[expose] public section

namespace Papers.arxiv_2107_02571

open Finset Polynomial
open scoped Nat

/-! ### Section 1: Polynomial Ladder Identity and Analytic Lemmas -/

section AnalyticLemmas

private lemma ring_choose_succ_mul_eq {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose r (m + 1) = (r - m) * Ring.choose r m := by
  have h := Ring.choose_smul_choose r (show m ≤ m + 1 from Nat.le_succ m)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma coeff_X_pow_mul_lt {S : Type*} [CommRing S] (p : S[X]) {k d : ℕ} (hk : k < d) :
    (X ^ d * p).coeff k = 0 := by
  rw [coeff_X_pow_mul']
  exact ite_eq_right (not_le.mpr hk)

/-- Polynomial ladder identity for the degenerate generalized Laguerre polynomials over any
characteristic-zero field `K`:
`X * (1 + C lam * X) * (degGenLaguerre K lam β n).derivative +`
`(C (β + n + 1) - X) * degGenLaguerre K lam β n = C (n + 1) * degGenLaguerre K lam β (n + 1)`. -/
theorem degGenLaguerre_ladder (K : Type*) [Field K] [CharZero K] (lam β : K) (n : ℕ) :
    X * (1 + C lam * X) * (degGenLaguerre K lam β n).derivative +
        (C (β + n + 1) - X) * degGenLaguerre K lam β n =
      C ((n : K) + 1) * degGenLaguerre K lam β (n + 1) := by
  ext m
  rw [show X * (1 + C lam * X) * (degGenLaguerre K lam β n).derivative =
      X * (degGenLaguerre K lam β n).derivative +
        C lam * (X ^ 2 * (degGenLaguerre K lam β n).derivative) by ring]
  rw [sub_mul, coeff_add, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  cases m with
  | zero =>
    rw [coeff_X_mul_zero, zero_add, coeff_X_pow_mul_lt _ (by norm_num : 0 < 2),
      mul_zero, zero_add, coeff_X_mul_zero, sub_zero]
    simp only [coeff_degGenLaguerre, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one,
      degenerateDescFactorial_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have h := ring_choose_succ_mul_eq (β + (n : K)) n
    rw [show β + (n : K) - n = β by ring] at h
    have hadd : Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1) =
        Ring.choose (β + (n : K)) n + Ring.choose (β + (n : K)) (n + 1) := by
      have harg : β + ((n + 1 : ℕ) : K) = β + (n : K) + 1 := by push_cast; ring
      rw [harg]
      exact Ring.choose_succ_succ (β + (n : K)) n
    rw [hadd, mul_add]
    have h1 : ((n : K) + 1) * Ring.choose (β + (n : K)) n +
          ((n : K) + 1) * Ring.choose (β + (n : K)) (n + 1) =
        (β + (n : K) + 1) * Ring.choose (β + (n : K)) n := by
      rw [h]
      ring
    exact h1.symm
  | succ k =>
    have hcoeff_X2 : (X ^ 2 * (degGenLaguerre K lam β n).derivative).coeff (k + 1) =
        (k : K) * (degGenLaguerre K lam β n).coeff k := by
      cases k with
      | zero =>
        rw [coeff_X_pow_mul_lt _ (by norm_num : 1 < 2)]
        simp
      | succ j =>
        rw [show (j + 1 + 1 : ℕ) = j + 2 by omega, coeff_X_pow_mul, coeff_derivative]
        push_cast
        ring
    rw [coeff_X_mul, coeff_derivative, coeff_X_mul, hcoeff_X2]
    rw [coeff_degGenLaguerre, coeff_degGenLaguerre, coeff_degGenLaguerre]
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      have hk1' : k + 1 ≤ n + 1 := by omega
      rw [ite_eq_left hk1, ite_eq_left hk, ite_eq_left hk1']
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hch_rel : ((n - k : ℕ) : K) * Ring.choose (β + (n : K)) (n - k) =
          (β + k + 1) * Ring.choose (β + (n : K)) (n - (k + 1)) := by
        have h := ring_choose_succ_mul_eq (β + (n : K)) (n - (k + 1))
        have hcast : ((n - (k + 1) : ℕ) : K) = (n : K) - k - 1 := by
          rw [Nat.cast_sub hk1]
          push_cast
          ring
        rw [← hsub2, hcast] at h
        rw [Nat.cast_sub hk]
        linear_combination h
      have hadd : Ring.choose (β + ((n + 1 : ℕ) : K)) (n - k) =
          Ring.choose (β + (n : K)) (n - k - 1) + Ring.choose (β + (n : K)) (n - k) := by
        have h1 : n - k = (n - k - 1) + 1 := by omega
        have harg : β + ((n + 1 : ℕ) : K) = β + (n : K) + 1 := by push_cast; ring
        rw [harg, h1]
        have h := Ring.choose_succ_succ (β + (n : K)) (n - k - 1)
        simpa [← h1] using h
      have hsub_eq : n - k - 1 = n - (k + 1) := by omega
      rw [hsub1, hadd, hsub_eq, pow_succ, Nat.factorial_succ, degenerateDescFactorial_succ]
      have hk_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      push_cast
      have hcast_n : ((n - k : ℕ) : K) = (n : K) - k := by rw [Nat.cast_sub hk]
      rw [hcast_n] at hch_rel
      set A : K := Ring.choose (β + (n : K)) (n - (k + 1))
      set B : K := Ring.choose (β + (n : K)) (n - k)
      set D : K := degenerateDescFactorial lam 1 k
      set S : K := (-1 : K) ^ k
      have hLHS :
          A * (S * (-1)) * (D * (1 - (k : K) * lam)) / (((k : K) + 1) * (k ! : K)) * ((k : K) + 1) +
              lam * ((k : K) * (B * S * D / (k ! : K))) +
            ((β + (n : K) + 1) *
                (A * (S * (-1)) * (D * (1 - (k : K) * lam)) / (((k : K) + 1) * (k ! : K))) -
              B * S * D / (k ! : K)) =
            (S * (-1) * (D * (1 - (k : K) * lam)) / (((k : K) + 1) * (k ! : K))) *
              ((β + (n : K) + (k : K) + 2) * A + ((k : K) + 1) * B) := by
        field_simp [hk_ne, hfac]
        ring
      have hRHS :
          ((n : K) + 1) *
              ((A + B) * (S * (-1)) * (D * (1 - (k : K) * lam)) / (((k : K) + 1) * (k ! : K))) =
            (S * (-1) * (D * (1 - (k : K) * lam)) / (((k : K) + 1) * (k ! : K))) *
              (((n : K) + 1) * A + ((n : K) + 1) * B) := by
        ring
      rw [hLHS, hRHS]
      congr 1
      linear_combination -hch_rel
    · by_cases hk : k ≤ n
      · have hkn : k = n := by omega
        subst hkn
        have hk1' : k + 1 ≤ k + 1 := le_rfl
        rw [ite_eq_right hk1, ite_eq_left hk, ite_eq_left hk1']
        simp only [Nat.sub_self, Ring.choose_zero_right, mul_zero, zero_mul, zero_add]
        rw [pow_succ, Nat.factorial_succ, degenerateDescFactorial_succ]
        have hk_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        push_cast
        field_simp [hk_ne, hfac]
        ring
      · have hk1' : ¬ k + 1 ≤ n + 1 := by omega
        rw [ite_eq_right hk1, ite_eq_right hk, ite_eq_right hk1']
        ring

private lemma hasDerivAt_degenerateExp_arg (lam y : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t) :
    HasDerivAt (fun u : ℝ ↦ Real.degenerateExp lam y u)
      (y * Real.degenerateExp lam (y - lam) t) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : (fun u : ℝ ↦ Real.degenerateExp 0 y u) = fun u ↦ Real.exp (y * u) := by
      ext u
      exact Real.degenerateExp_zero_left y u
    rw [heq, sub_zero, Real.degenerateExp_zero_left]
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (y * u)) (Real.exp (y * t) * y) t := by
      simpa using ((hasDerivAt_id t).const_mul y).exp
    simpa [mul_comm] using hd
  · have hev : (fun u : ℝ ↦ Real.degenerateExp lam y u) =ᶠ[nhds t]
        fun u ↦ (1 + lam * u) ^ (y / lam) := by
      filter_upwards with u
      exact Real.degenerateExp_of_ne_zero hlam y u
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + lam * u) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + lam * u) ^ (y / lam))
        ((y / lam) * (1 + lam * t) ^ (y / lam - 1) * lam) t := by
      have hr := Real.hasDerivAt_rpow_const (p := y / lam) (x := 1 + lam * t) (Or.inl hpos.ne')
      exact HasDerivAt.comp t hr hlin
    refine hrpow.congr_deriv ?_
    rw [Real.degenerateExp_of_ne_zero hlam, sub_div, div_self hlam]
    field_simp [hlam]

private lemma iteratedDeriv_degenerateExp_arg (lam y : ℝ) (k : ℕ) {t : ℝ}
    (hpos : 0 < 1 + lam * t) :
    iteratedDeriv k (fun u : ℝ ↦ Real.degenerateExp lam y u) t =
      degenerateDescFactorial lam y k * Real.degenerateExp lam (y - k * lam) t := by
  induction k generalizing y t with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun u : ℝ ↦ Real.degenerateExp lam y u) =ᶠ[nhds t]
        fun u ↦ degenerateDescFactorial lam y k * Real.degenerateExp lam (y - k * lam) u := by
      have hopen : IsOpen {u : ℝ | 0 < 1 + lam * u} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds hpos] with u hu
      exact ih y hu
    have hfirst := hasDerivAt_degenerateExp_arg lam (y - k * lam) hpos
    have hsc := hfirst.const_mul (degenerateDescFactorial lam y k)
    rw [iteratedDeriv_succ, (hsc.congr_of_eventuallyEq hev).deriv]
    rw [degenerateDescFactorial_succ]
    have hsub : y - ((k + 1 : ℕ) : ℝ) * lam = y - (k : ℝ) * lam - lam := by
      push_cast
      ring
    rw [hsub]
    ring

private lemma iteratedDeriv_degenerateExp_neg (lam y : ℝ) (k : ℕ) {t : ℝ}
    (hpos : 0 < 1 - lam * t) :
    iteratedDeriv k (fun u : ℝ ↦ Real.degenerateExp lam y (-u)) t =
      (-1 : ℝ) ^ k * degenerateDescFactorial lam y k *
        Real.degenerateExp lam (y - k * lam) (-t) := by
  have hcomp := iteratedDeriv_comp_neg k (fun u : ℝ ↦ Real.degenerateExp lam y u) t
  have hpos' : 0 < 1 + lam * (-t) := by linarith
  rw [hcomp, smul_eq_mul, iteratedDeriv_degenerateExp_arg lam y k hpos']
  ring

private lemma contDiffAt_degenerateExp_arg (lam y : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t)
    (m : ℕ∞) :
    ContDiffAt ℝ m (fun u : ℝ ↦ Real.degenerateExp lam y u) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : (fun u : ℝ ↦ Real.degenerateExp 0 y u) = fun u ↦ Real.exp (y * u) := by
      ext u
      exact Real.degenerateExp_zero_left y u
    rw [heq]
    fun_prop
  · have hev : (fun u : ℝ ↦ Real.degenerateExp lam y u) =ᶠ[nhds t]
        fun u ↦ (1 + lam * u) ^ (y / lam) := by
      filter_upwards with u
      exact Real.degenerateExp_of_ne_zero hlam y u
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hlin : ContDiffAt ℝ m (fun u : ℝ ↦ 1 + lam * u) t := by fun_prop
    exact hlin.rpow_const_of_ne hpos.ne'

private lemma iteratedDeriv_rpow_const_of_pos (p : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (fun u : ℝ ↦ u ^ p) t =
      (∏ i ∈ range j, (p - (i : ℝ))) * t ^ (p - (j : ℝ)) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (fun u : ℝ ↦ u ^ p) =ᶠ[nhds t]
        fun u ↦ (∏ i ∈ range j, (p - (i : ℝ))) * u ^ (p - (j : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (p - (j : ℝ)))
        ((p - (j : ℝ)) * t ^ (p - (j : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hsc := hrpow.const_mul (∏ i ∈ range j, (p - (i : ℝ)))
    rw [iteratedDeriv_succ, (hsc.congr_of_eventuallyEq hev).deriv, Finset.prod_range_succ]
    have hexp : p - ((j + 1 : ℕ) : ℝ) = p - (j : ℝ) - 1 := by
      push_cast
      ring
    rw [hexp]
    ring

private lemma prod_sub_eq_factorial_mul_choose (p : ℝ) (j : ℕ) :
    (∏ i ∈ range j, (p - (i : ℝ))) = (j ! : ℝ) * Ring.choose p j := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hsmeval : (descPochhammer ℤ j).smeval p = (descPochhammer ℝ j).eval p := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  rw [hsmeval]
  have heval : ∀ m : ℕ, (∏ i ∈ range m, (p - (i : ℝ))) = (descPochhammer ℝ m).eval p := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, ← ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]
  exact heval j

private lemma degenerateExp_one_sub_mul_eq (lam t : ℝ) (k : ℕ) (hpos : 0 < 1 + lam * t) :
    Real.degenerateExp lam (1 - (k : ℝ) * lam) t =
      Real.degenerateExp lam 1 t * (1 + lam * t) ^ (-(k : ℤ)) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.degenerateExp_zero_left]
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam]
    have hdiv : (1 - (k : ℝ) * lam) / lam = 1 / lam + ((-(k : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]
      field_simp [hlam]
      ring
    rw [hdiv, Real.rpow_add hpos, Real.rpow_intCast]

private lemma degenerateExp_neg_ne_zero (lam x : ℝ) (hpos : 0 < 1 - lam * x) :
    Real.degenerateExp lam 1 (-x) ≠ 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.degenerateExp_zero_left, Real.exp_ne_zero]
  · rw [Real.degenerateExp_of_ne_zero hlam]
    have hpos' : 0 < 1 + lam * (-x) := by linarith
    exact (Real.rpow_pos_of_pos hpos' _).ne'

end AnalyticLemmas

/-! ### Section 2: Rodrigues-Type Formulas (Theorems 2 and 3) -/

section Rodrigues

private lemma hasDerivAt_degGenLaguerre_neg_inv (lam α a x : ℝ) (n : ℕ) (hx : 0 < x)
    (hpos : 0 < 1 + lam * (-a / x)) :
    HasDerivAt
      (fun u : ℝ ↦ (-1 : ℝ) ^ n * u ^ (α - n) * (n ! : ℝ) * Real.degenerateExp lam 1 (-a / u) *
        (degGenLaguerre ℝ lam (-α - 1) n).eval (a / (u - a * lam)))
      ((-1 : ℝ) ^ (n + 1) * x ^ (α - (n + 1 : ℕ)) * ((n + 1)! : ℝ) *
        Real.degenerateExp lam 1 (-a / x) *
        (degGenLaguerre ℝ lam (-α - 1) (n + 1)).eval (a / (x - a * lam)))
      x := by
  have hxal : x - a * lam ≠ 0 := by
    have hmul : x * (1 + lam * (-a / x)) = x - a * lam := by
      field_simp [hx.ne']
      ring
    exact hmul ▸ mul_ne_zero hx.ne' hpos.ne'
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (α - n)) ((α - n) * x ^ (α - n - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_arg : HasDerivAt (fun u : ℝ ↦ -a / u) (a / x ^ 2) x := by
    have h := (hasDerivAt_id x).inv hx.ne'
    have h' := h.const_mul (-a)
    refine (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      change (-a) * u⁻¹ = -a / u; ring)).congr_deriv ?_
    change (-a) * (-(1 : ℝ) / x ^ 2) = a / x ^ 2
    ring
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.degenerateExp lam 1 (-a / u))
      (Real.degenerateExp lam (1 - lam) (-a / x) * (a / x ^ 2)) x := by
    have h1 := hasDerivAt_degenerateExp_arg lam 1 hpos
    exact ((h1.comp x hd_arg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ rfl)).congr_deriv (by ring)
  have hd_w : HasDerivAt (fun u : ℝ ↦ a / (u - a * lam)) (-a / (x - a * lam) ^ 2) x := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - a * lam) 1 x := (hasDerivAt_id x).sub_const (a * lam)
    have hinv := hsub.inv hxal
    have h' := hinv.const_mul a
    refine (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      change a * (u - a * lam)⁻¹ = a / (u - a * lam); ring)).congr_deriv ?_
    change a * (-(1 : ℝ) / (x - a * lam) ^ 2) = -a / (x - a * lam) ^ 2
    ring
  have hd_poly : HasDerivAt
      (fun u : ℝ ↦ (degGenLaguerre ℝ lam (-α - 1) n).eval (a / (u - a * lam)))
      ((degGenLaguerre ℝ lam (-α - 1) n).derivative.eval (a / (x - a * lam)) *
        (-a / (x - a * lam) ^ 2)) x := by
    have h1 := (degGenLaguerre ℝ lam (-α - 1) n).hasDerivAt (a / (x - a * lam))
    exact HasDerivAt.comp x h1 hd_w
  have hprod := (((hd_pow.mul hd_exp).mul hd_poly).const_mul ((-1 : ℝ) ^ n * (n ! : ℝ)))
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply]
    ring
  · set w : ℝ := a / (x - a * lam)
    have hexp_eq : Real.degenerateExp lam (1 - lam) (-a / x) =
        Real.degenerateExp lam 1 (-a / x) * (1 + lam * (-a / x)) ^ (-1 : ℤ) := by
      simpa using degenerateExp_one_sub_mul_eq lam (-a / x) 1 hpos
    have h1x_eq : 1 + lam * (-a / x) = (x - a * lam) / x := by
      field_simp [hx.ne']
      ring
    have hx_pow : x ^ (α - (n : ℝ)) = x * x ^ (α - (n : ℝ) - 1) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hx_pow' : x ^ (α - ((n + 1 : ℕ) : ℝ)) = x ^ (α - (n : ℝ) - 1) := by
      congr 1
      push_cast
      ring
    have hw_rel : x * (-a / (x - a * lam) ^ 2) = -w * (1 + lam * w) := by
      dsimp only [w]
      field_simp [hxal]
      ring
    have hlad := congrArg (Polynomial.eval w) (degGenLaguerre_ladder ℝ lam (-α - 1) n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at hlad
    have hexp_div : Real.degenerateExp lam 1 (-a / x) * (1 + lam * (-a / x)) ^ (-1 : ℤ) *
        (a / x ^ 2) = Real.degenerateExp lam 1 (-a / x) * (w / x) := by
      rw [h1x_eq, zpow_neg_one, inv_div]
      dsimp only [w]
      field_simp [hx.ne', hxal]
    dsimp only [Pi.mul_apply]
    rw [hexp_eq, hexp_div, hx_pow', hx_pow]
    set E : ℝ := Real.degenerateExp lam 1 (-a / x)
    set L : ℝ := (degGenLaguerre ℝ lam (-α - 1) n).eval w
    set Lp : ℝ := (degGenLaguerre ℝ lam (-α - 1) n).derivative.eval w
    set P : ℝ := x ^ (α - (n : ℝ) - 1)
    have hcomb :
        (-1 : ℝ) ^ n * (n ! : ℝ) *
            (((α - (n : ℝ)) * P * E + x * P * (E * (w / x))) * L +
              x * P * E * (Lp * (-a / (x - a * lam) ^ 2))) =
          (-1 : ℝ) ^ (n + 1) * (n ! : ℝ) * P * E *
            (w * (1 + lam * w) * Lp + (-α - 1 + (n : ℝ) + 1 - w) * L) := by
      have hwx : x * P * (E * (w / x)) = P * E * w := by
        field_simp [hx.ne']
      rw [hwx]
      calc
        (-1 : ℝ) ^ n * (n ! : ℝ) *
            (((α - (n : ℝ)) * P * E + P * E * w) * L +
              x * P * E * (Lp * (-a / (x - a * lam) ^ 2))) =
          (-1 : ℝ) ^ n * (n ! : ℝ) * P * E *
            ((α - (n : ℝ) + w) * L + (x * (-a / (x - a * lam) ^ 2)) * Lp) := by ring
        _ = (-1 : ℝ) ^ (n + 1) * (n ! : ℝ) * P * E *
              (w * (1 + lam * w) * Lp + (-α - 1 + (n : ℝ) + 1 - w) * L) := by
          rw [hw_rel, pow_succ]
          ring
    rw [hcomb, hlad, Nat.factorial_succ]
    push_cast
    ring

/-- Higher-order derivative formula for $x^\alpha e_\lambda(-a / x)$:
$\frac{d^n}{dx^n}\left[x^\alpha e_\lambda(-a/x)\right] =
(-1)^n x^{\alpha - n} n! e_\lambda(-a/x)
L_{n,\lambda}^{(-\alpha - 1)}\!\left(\frac{a}{x - a\lambda}\right)$
for $x > 0$ and $1 - \lambda a / x > 0$ (which implies $x - a\lambda \neq 0$). -/
theorem iteratedDeriv_rpow_mul_degenerateExp_neg_div (lam α a x : ℝ) (n : ℕ)
    (hx : 0 < x) (hpos : 0 < 1 + lam * (-a / x)) :
    iteratedDeriv n (fun u : ℝ ↦ u ^ α * Real.degenerateExp lam 1 (-a / u)) x =
      (-1 : ℝ) ^ n * x ^ (α - n) * (n ! : ℝ) * Real.degenerateExp lam 1 (-a / x) *
        (degGenLaguerre ℝ lam (-α - 1) n).eval (a / (x - a * lam)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 + lam * (-a / u)) {u : ℝ | 0 < u} := by
      intro u hu
      exact (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_const.div continuousAt_id (ne_of_gt hu)))).continuousWithinAt
    have hopen1 : IsOpen {u : ℝ | 0 < u} := isOpen_lt continuous_const continuous_id
    have hopen3 : IsOpen {u : ℝ | 0 < u ∧ 0 < 1 + lam * (-a / u)} :=
      hcont.isOpen_inter_preimage hopen1 isOpen_Ioi
    have hev : iteratedDeriv n (fun u : ℝ ↦ u ^ α * Real.degenerateExp lam 1 (-a / u)) =ᶠ[nhds x]
        fun u ↦ (-1 : ℝ) ^ n * u ^ (α - n) * (n ! : ℝ) * Real.degenerateExp lam 1 (-a / u) *
          (degGenLaguerre ℝ lam (-α - 1) n).eval (a / (u - a * lam)) := by
      have hnhds : {u : ℝ | 0 < u ∧ 0 < 1 + lam * (-a / u)} ∈ nhds x :=
        hopen3.mem_nhds ⟨hx, hpos⟩
      filter_upwards [hnhds] with u ⟨hu, hupos⟩
      exact ih u hu hupos
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_degGenLaguerre_neg_inv lam α a x n hx hpos).deriv

/-- Rodrigues-type formula for the degenerate generalized Laguerre polynomials:
$\frac{x^{-\alpha}}{n! e_\lambda(-x)} \frac{d^n}{dx^n}\left[e_\lambda(-x) x^{n + \alpha}\right] =
L_{n,\lambda}^{(\alpha)}\!\left(\frac{x}{1 - \lambda x}\right)$
for $x > 0$ and $1 - \lambda x > 0$. -/
theorem rodrigues_degGenLaguerre (lam α x : ℝ) (n : ℕ)
    (hx : 0 < x) (hpos : 0 < 1 - lam * x) :
    x ^ (-α) / ((n ! : ℝ) * Real.degenerateExp lam 1 (-x)) *
        iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (-u) * u ^ (n + α)) x =
      (degGenLaguerre ℝ lam α n).eval (x / (1 - lam * x)) := by
  have hleib :
      iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (-u) * u ^ (n + α)) x =
        ∑ m ∈ range (n + 1),
          (n.choose m : ℝ) *
            iteratedDeriv m (fun u : ℝ ↦ Real.degenerateExp lam 1 (-u)) x *
            iteratedDeriv (n - m) (fun u : ℝ ↦ u ^ ((n : ℝ) + α)) x := by
    have hf : ContDiffAt ℝ n (fun u : ℝ ↦ Real.degenerateExp lam 1 (-u)) x :=
      (contDiffAt_degenerateExp_arg lam 1 (by linarith : 0 < 1 + lam * (-x)) n).comp
        x (contDiffAt_id.neg)
    have hg : ContDiffAt ℝ n (fun u : ℝ ↦ u ^ ((n : ℝ) + α)) x :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    exact iteratedDeriv_mul hf hg
  have hexp_ne : Real.degenerateExp lam 1 (-x) ≠ 0 := degenerateExp_neg_ne_zero lam x hpos
  rw [hleib, Finset.mul_sum, degGenLaguerre_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [iteratedDeriv_degenerateExp_neg lam 1 m hpos,
    iteratedDeriv_rpow_const_of_pos ((n : ℝ) + α) (n - m) hx,
    prod_sub_eq_factorial_mul_choose ((n : ℝ) + α) (n - m),
    degenerateExp_one_sub_mul_eq lam (-x) m (by linarith)]
  have hpow_x : x ^ (-α) * x ^ ((n : ℝ) + α - ((n - m : ℕ) : ℝ)) = x ^ m := by
    rw [← Real.rpow_add hx]
    have hexp : -α + ((n : ℝ) + α - ((n - m : ℕ) : ℝ)) = (m : ℝ) := by
      rw [Nat.cast_sub hmn]
      ring
    rw [hexp, Real.rpow_natCast]
  have hbin : (n.choose m : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hch_ne : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
  have h1mx_pow : (1 + lam * (-x)) ^ (-(m : ℤ)) = ((1 - lam * x) ^ m)⁻¹ := by
    rw [show 1 + lam * (-x) = 1 - lam * x by ring, zpow_neg, zpow_natCast]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [h1mx_pow, div_pow, show α + (n : ℝ) = (n : ℝ) + α by ring]
  have hmul : x ^ (-α) / ((n ! : ℝ) * Real.degenerateExp lam 1 (-x)) *
      ((n.choose m : ℝ) *
        ((-1 : ℝ) ^ m * degenerateDescFactorial lam 1 m *
          (Real.degenerateExp lam 1 (-x) * ((1 - lam * x) ^ m)⁻¹)) *
        (((n - m)! : ℝ) * Ring.choose ((n : ℝ) + α) (n - m) *
          x ^ ((n : ℝ) + α - ((n - m : ℕ) : ℝ)))) =
      (x ^ (-α) * x ^ ((n : ℝ) + α - ((n - m : ℕ) : ℝ))) *
        ((n.choose m : ℝ) * ((n - m)! : ℝ) / (n ! : ℝ)) *
        (Real.degenerateExp lam 1 (-x) / Real.degenerateExp lam 1 (-x)) *
        Ring.choose ((n : ℝ) + α) (n - m) * (-1 : ℝ) ^ m * degenerateDescFactorial lam 1 m *
        ((1 - lam * x) ^ m)⁻¹ := by
    ring
  rw [hmul, hpow_x, div_self hexp_ne, mul_one]
  have hchoose_div : (n.choose m : ℝ) * ((n - m)! : ℝ) / (n ! : ℝ) = (m ! : ℝ)⁻¹ := by
    rw [← hbin]
    field_simp [hm_ne, hnm_ne, hch_ne]
  rw [hchoose_div]
  ring

/-- Rodrigues-type formula specialized at $\alpha = -1$:
$\frac{x}{n! e_\lambda(-x)} \frac{d^n}{dx^n}\left[e_\lambda(-x) x^{n - 1}\right] =
L_{n,\lambda}^{(-1)}\!\left(\frac{x}{1 - \lambda x}\right)$
for $x > 0$ and $1 - \lambda x > 0$. -/
theorem rodrigues_degGenLaguerre_neg_one (lam x : ℝ) (n : ℕ)
    (hx : 0 < x) (hpos : 0 < 1 - lam * x) :
    x / ((n ! : ℝ) * Real.degenerateExp lam 1 (-x)) *
        iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (-u) * u ^ ((n : ℝ) - 1)) x =
      (degGenLaguerre ℝ lam (-1) n).eval (x / (1 - lam * x)) := by
  have h := rodrigues_degGenLaguerre lam (-1) x n hx hpos
  have h1 : x ^ (-(-1 : ℝ)) = x := by simp
  have h2 : (n : ℝ) + (-1 : ℝ) = (n : ℝ) - 1 := by ring
  rwa [h1, h2] at h

end Rodrigues

/-! ### Section 3: Lah-Number Representation and $e_\lambda(1/x)$ Derivatives -/

section LahAndInvDeriv

/-- Polynomial Lah-number expansion of `degGenLaguerre K lam (-1) n` over any
characteristic-zero field `K`:
$L_{n,\lambda}^{(-1)}(X) = \frac{1}{n!} \sum_{k=0}^{n} L(n, k)\, (1)_{k,\lambda}\, (-X)^k$. -/
theorem degGenLaguerre_neg_one_eq_sum_lahNumber (K : Type*) [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    degGenLaguerre K lam (-1) n =
      C ((n ! : K)⁻¹) *
        ∑ k ∈ range (n + 1),
          C ((Nat.lahNumber n k : K) * degenerateDescFactorial lam 1 k) * (-X) ^ k := by
  cases n with
  | zero =>
    simp
  | succ n =>
    ext m
    rw [degGenLaguerre_def, finsetSum_coeff, coeff_C_mul, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    have hcoeff_neg : ∀ k : ℕ,
        ((-X : K[X]) ^ k).coeff m = if m = k then (-1 : K) ^ k else 0 := by
      intro k
      rw [neg_pow (X : K[X]) k, show ((-1 : K[X]) ^ k) = C ((-1 : K) ^ k) by simp,
        coeff_C_mul_X_pow, eq_comm]
    simp_rw [coeff_C_mul, hcoeff_neg, mul_ite, mul_zero]
    by_cases hm : m ≤ n + 1
    · rw [Finset.sum_eq_single m _ (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) h),
        Finset.sum_eq_single m _ (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) h)]
      · simp only [↓reduceIte]
        cases m with
        | zero =>
          simp only [Nat.sub_zero, pow_zero, mul_one, degenerateDescFactorial_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, Nat.lahNumber_succ_zero, Nat.cast_zero,
            mul_zero]
          have h0 : Ring.choose ((-1 : K) + ((n + 1 : ℕ) : K)) (n + 1) = 0 := by
            have hcast : (-1 : K) + ((n + 1 : ℕ) : K) = (n : K) := by push_cast; ring
            rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt n.lt_succ_self, Nat.cast_zero]
          rw [h0]
        | succ k =>
          have hfac : ((k + 1).factorial : K) * (Nat.lahNumber (n + 1) (k + 1) : K) =
              ((n + 1).factorial : K) * (n.choose k : K) := by
            exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ n k
          have hkn : k ≤ n := by omega
          have hch : Ring.choose ((-1 : K) + ((n + 1 : ℕ) : K)) (n + 1 - (k + 1)) =
              (n.choose k : K) := by
            have hcast : (-1 : K) + ((n + 1 : ℕ) : K) = (n : K) := by push_cast; ring
            rw [hcast, Nat.succ_sub_succ_eq_sub, Ring.choose_natCast, Nat.choose_symm hkn]
          have hn_ne : ((n + 1).factorial : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
          have hk_ne : ((k + 1).factorial : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
          rw [hch]
          field_simp [hn_ne, hk_ne]
          have hfac' : (n.choose k : K) * ((n + 1).factorial : K) =
              ((k + 1).factorial : K) * (Nat.lahNumber (n + 1) (k + 1) : K) := by
            rw [hfac]
            ring
          calc
            (n.choose k : K) * degenerateDescFactorial lam 1 (k + 1) *
                ((n + 1).factorial : K) =
              ((n.choose k : K) * ((n + 1).factorial : K)) *
                degenerateDescFactorial lam 1 (k + 1) := by ring
            _ = degenerateDescFactorial lam 1 (k + 1) * ((k + 1).factorial : K) *
                (Nat.lahNumber (n + 1) (k + 1) : K) := by
              rw [hfac']
              ring
      · intro j _ hjm
        rw [ite_eq_right hjm.symm]
      · intro j _ hjm
        rw [ite_eq_right hjm.symm]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero]
      · intro j hj
        have hmj : m ≠ j := by have := mem_range.mp hj; omega
        rw [ite_eq_right hmj]
      · intro j hj
        have hmj : m ≠ j := by have := mem_range.mp hj; omega
        rw [ite_eq_right hmj]

/-- Polynomial binomial-sum expansion of `degGenLaguerre K lam (-1) n` over any
characteristic-zero field `K` for `1 ≤ n`:
$L_{n,\lambda}^{(-1)}(X) = \sum_{k=1}^{n} \frac{(1)_{k,\lambda}}{k!} \binom{n - 1}{k - 1}
(-X)^k$. -/
theorem degGenLaguerre_neg_one_eq_sum_choose (K : Type*) [Field K] [CharZero K]
    (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    degGenLaguerre K lam (-1) n =
      ∑ k ∈ Icc 1 n,
        C (degenerateDescFactorial lam 1 k / (k ! : K) * ((n - 1).choose (k - 1) : K)) *
          (-X) ^ k := by
  rw [degGenLaguerre_neg_one_eq_sum_lahNumber K lam n]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', Nat.lahNumber_succ_zero, Nat.cast_zero, zero_mul, map_zero,
    zero_mul, add_zero, Finset.mul_sum]
  have hIcc : Icc 1 (n' + 1) = (range (n' + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hfac : ((k + 1)! : K) * (Nat.lahNumber (n' + 1) (k + 1) : K) =
      ((n' + 1)! : K) * (n'.choose k : K) := by
    exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ n' k
  have hn_ne : ((n' + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n' + 1).factorial_ne_zero
  have hk_ne : ((k + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hcoeff : ((n' + 1)! : K)⁻¹ *
      ((Nat.lahNumber (n' + 1) (k + 1) : K) * degenerateDescFactorial lam 1 (k + 1)) =
      degenerateDescFactorial lam 1 (k + 1) / ((k + 1)! : K) * (n'.choose k : K) := by
    field_simp [hn_ne, hk_ne]
    linear_combination degenerateDescFactorial lam 1 (k + 1) * hfac
  rw [← mul_assoc, ← C_mul, hcoeff]

/-- Real evaluation Lah-number and binomial expansions of `degGenLaguerre ℝ lam (-1) n` for
$n \ge 1$:
$L_{n,\lambda}^{(-1)}(x) = \frac{1}{n!} \sum_{k=0}^{n} (-x)^k (1)_{k,\lambda} L(n, k) =
\sum_{k=1}^{n} (1)_{k,\lambda} (-x)^k \frac{1}{k!} \binom{n - 1}{k - 1}$. -/
theorem eval_degGenLaguerre_neg_one_eq_sum_lahNumber (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (degGenLaguerre ℝ lam (-1) n).eval x =
        (1 / (n ! : ℝ)) *
          ∑ k ∈ range (n + 1),
            (-x) ^ k * degenerateDescFactorial lam 1 k * (Nat.lahNumber n k : ℝ) ∧
      (degGenLaguerre ℝ lam (-1) n).eval x =
        ∑ k ∈ Icc 1 n,
          degenerateDescFactorial lam 1 k * (-x) ^ k / (k ! : ℝ) *
            ((n - 1).choose (k - 1) : ℝ) := by
  refine ⟨?_, eval_degGenLaguerre_neg_one_eq_sum_Icc lam x hn⟩
  have hpoly := congrArg (Polynomial.eval x) (degGenLaguerre_neg_one_eq_sum_lahNumber ℝ lam n)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, ← one_div] at hpoly
  rw [hpoly]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_X]
  ring

private lemma prod_add_eq_sum_lahNumber_prod_sub (n : ℕ) (k : ℝ) :
    (∏ i ∈ range n, (k + (i : ℝ))) =
      ∑ l ∈ range (n + 1), (Nat.lahNumber n l : ℝ) * ∏ j ∈ range l, (k - (j : ℝ)) := by
  have hpoly := congrArg (Polynomial.eval k) (ascPochhammer_eq_sum_lahNumber_descPochhammer ℝ n)
  rw [Polynomial.eval_finsetSum] at hpoly
  have hasc : ∀ m : ℕ, (ascPochhammer ℝ m).eval k = ∏ i ∈ range m, (k + (i : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]
  have hdesc : ∀ l : ℕ, (descPochhammer ℝ l).eval k = ∏ j ∈ range l, (k - (j : ℝ)) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]
  rw [hasc n] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, hdesc l]

/-- Direct inductive helper for the higher-order derivative formula of $e_\lambda(1 / x)$ on any
`x ≠ 0` with `0 < 1 + lam / x`. -/
private lemma iteratedDeriv_degenerateExp_one_div_aux (lam : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ≠ 0) (hpos : 0 < 1 + lam / x) :
    iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) x =
      (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) *
        (n ! : ℝ) * (degGenLaguerre ℝ lam (-1) n).eval (-(1 / (x + lam))) := by
  induction n generalizing x with
  | zero =>
    simp
  | succ n ih =>
    have hx_lam : x + lam ≠ 0 := by
      have hmul : x * (1 + lam / x) = x + lam := by
        field_simp [hx]
      exact hmul ▸ mul_ne_zero hx hpos.ne'
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 + lam / u) {u : ℝ | u ≠ 0} := by
      intro u hu
      exact (continuousAt_const.add (continuousAt_const.div continuousAt_id hu)).continuousWithinAt
    have hopen1 : IsOpen {u : ℝ | u ≠ 0} := isOpen_ne
    have hopen3 : IsOpen {u : ℝ | u ≠ 0 ∧ 0 < 1 + lam / u} :=
      hcont.isOpen_inter_preimage hopen1 isOpen_Ioi
    have hev : iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) =ᶠ[nhds x]
        fun u ↦ (-1 : ℝ) ^ n * u ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / u) *
          (n ! : ℝ) * (degGenLaguerre ℝ lam (-1) n).eval (-(1 / (u + lam))) := by
      have hnhds : {u : ℝ | u ≠ 0 ∧ 0 < 1 + lam / u} ∈ nhds x :=
        hopen3.mem_nhds ⟨hx, hpos⟩
      filter_upwards [hnhds] with u ⟨hu, hupos⟩
      exact ih hu hupos
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-(n : ℤ)))
        ((-(n : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1)) x := by
      have h := hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)
      simpa using h
    have hd_arg : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / x ^ 2) x := by
      have h := (hasDerivAt_id x).inv hx
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        rw [one_div]; rfl)).congr_deriv ?_
      change -(1 : ℝ) / x ^ 2 = -1 / x ^ 2
      ring
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u))
        (Real.degenerateExp lam (1 - lam) (1 / x) * (-1 / x ^ 2)) x := by
      have hpos' : 0 < 1 + lam * (1 / x) := by rwa [← mul_one_div] at hpos
      have h1 := hasDerivAt_degenerateExp_arg lam 1 hpos'
      exact ((h1.comp x hd_arg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ rfl)).congr_deriv (by ring)
    have hd_w : HasDerivAt (fun u : ℝ ↦ -(1 / (u + lam))) (1 / (x + lam) ^ 2) x := by
      have hadd : HasDerivAt (fun u : ℝ ↦ u + lam) 1 x := (hasDerivAt_id x).add_const lam
      have hinv := hadd.inv hx_lam
      have hneg := hinv.neg
      refine (hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        rw [one_div]; rfl)).congr_deriv ?_
      change -(-(1 : ℝ) / (x + lam) ^ 2) = 1 / (x + lam) ^ 2
      ring
    have hd_poly : HasDerivAt
        (fun u : ℝ ↦ (degGenLaguerre ℝ lam (-1) n).eval (-(1 / (u + lam))))
        ((degGenLaguerre ℝ lam (-1) n).derivative.eval (-(1 / (x + lam))) *
          (1 / (x + lam) ^ 2)) x := by
      have h1 := (degGenLaguerre ℝ lam (-1) n).hasDerivAt (-(1 / (x + lam)))
      exact HasDerivAt.comp x h1 hd_w
    have hprod := (((hd_pow.mul hd_exp).mul hd_poly).const_mul ((-1 : ℝ) ^ n * (n ! : ℝ)))
    have hderiv_eq :
        deriv (fun u : ℝ ↦ (-1 : ℝ) ^ n * u ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / u) *
            (n ! : ℝ) * (degGenLaguerre ℝ lam (-1) n).eval (-(1 / (u + lam)))) x =
          (-1 : ℝ) ^ n * (n ! : ℝ) *
            (((-(n : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1) * Real.degenerateExp lam 1 (1 / x) +
                x ^ (-(n : ℤ)) * (Real.degenerateExp lam (1 - lam) (1 / x) * (-1 / x ^ 2))) *
              (degGenLaguerre ℝ lam (-1) n).eval (-(1 / (x + lam))) +
              x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) *
                ((degGenLaguerre ℝ lam (-1) n).derivative.eval (-(1 / (x + lam))) *
                  (1 / (x + lam) ^ 2))) :=
      (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [Pi.mul_apply]; ring)).deriv
    rw [hderiv_eq]
    set w : ℝ := -(1 / (x + lam))
    have hexp_eq : Real.degenerateExp lam (1 - lam) (1 / x) =
        Real.degenerateExp lam 1 (1 / x) * (1 + lam * (1 / x)) ^ (-1 : ℤ) := by
      have hpos' : 0 < 1 + lam * (1 / x) := by rwa [← mul_one_div] at hpos
      simpa using degenerateExp_one_sub_mul_eq lam (1 / x) 1 hpos'
    have h1x_eq : 1 + lam * (1 / x) = (x + lam) / x := by
      field_simp [hx]
    have hx_pow : x ^ (-(n : ℤ)) = x * x ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [show (-(n : ℤ) : ℤ) = 1 + (-((n + 1 : ℕ) : ℤ)) by push_cast; ring,
        zpow_add₀ hx, zpow_one]
    have hx_pow' : x ^ (-(n : ℤ) - 1) = x ^ (-((n + 1 : ℕ) : ℤ)) := by
      congr 1
      push_cast
      ring
    have hw_rel : x * (1 / (x + lam) ^ 2) = -w * (1 + lam * w) := by
      dsimp only [w]
      field_simp [hx_lam]
      ring
    have hlad := congrArg (Polynomial.eval w) (degGenLaguerre_ladder ℝ lam (-1) n)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at hlad
    have hexp_div : Real.degenerateExp lam 1 (1 / x) * (1 + lam * (1 / x)) ^ (-1 : ℤ) *
        (-1 / x ^ 2) = Real.degenerateExp lam 1 (1 / x) * (w / x) := by
      rw [h1x_eq, zpow_neg_one, inv_div]
      dsimp only [w]
      field_simp [hx, hx_lam]
    rw [hexp_eq, hexp_div, hx_pow']
    have hzn : (-(n : ℤ) : ℝ) = -(n : ℝ) := by push_cast; ring
    rw [hzn]
    set E : ℝ := Real.degenerateExp lam 1 (1 / x)
    set L : ℝ := (degGenLaguerre ℝ lam (-1) n).eval w
    set Lp : ℝ := (degGenLaguerre ℝ lam (-1) n).derivative.eval w
    set P : ℝ := x ^ (-((n + 1 : ℕ) : ℤ))
    have hcomb :
        (-1 : ℝ) ^ n * (n ! : ℝ) *
            (((-(n : ℝ) * P * E + x ^ (-(n : ℤ)) * (E * (w / x))) * L) +
              x ^ (-(n : ℤ)) * E * (Lp * (1 / (x + lam) ^ 2))) =
          (-1 : ℝ) ^ (n + 1) * P * E * (n ! : ℝ) *
            (w * (1 + lam * w) * Lp + ((-1 : ℝ) + (n : ℝ) + 1 - w) * L) := by
      rw [hx_pow]
      have hwx : x * P * (E * (w / x)) = P * E * w := by
        field_simp [hx]
      rw [hwx]
      calc
        (-1 : ℝ) ^ n * (n ! : ℝ) *
            (((-(n : ℝ) * P * E + P * E * w) * L) +
              x * P * E * (Lp * (1 / (x + lam) ^ 2))) =
          (-1 : ℝ) ^ n * (n ! : ℝ) * P * E *
            ((-(n : ℝ) + w) * L + (x * (1 / (x + lam) ^ 2)) * Lp) := by ring
        _ = (-1 : ℝ) ^ (n + 1) * P * E * (n ! : ℝ) *
              (w * (1 + lam * w) * Lp + ((-1 : ℝ) + (n : ℝ) + 1 - w) * L) := by
          rw [hw_rel, pow_succ]
          ring
    rw [hcomb, hlad, Nat.factorial_succ]
    push_cast
    ring

/-- Higher-order derivative formula for the degenerate exponential of reciprocal argument:
$\frac{d^n}{dx^n} e_\lambda\!\left(\frac{1}{x}\right) =
(-1)^n x^{-n} e_\lambda\!\left(\frac{1}{x}\right) \sum_{l=0}^{n} L(n, l)\, (1)_{l,\lambda}
\left(\frac{1}{x + \lambda}\right)^l$
for $n \ge 1$, $x \neq 0$, and $1 + \lambda / x > 0$ (which implies $x + \lambda \neq 0$). -/
theorem iteratedDeriv_degenerateExp_one_div (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hx : x ≠ 0) (hpos : 0 < 1 + lam / x) :
    iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) x =
      (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) *
        ∑ l ∈ range (n + 1),
          (Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l * (1 / (x + lam)) ^ l := by
  rw [iteratedDeriv_degenerateExp_one_div_aux lam n hx hpos]
  have hlah := (eval_degGenLaguerre_neg_one_eq_sum_lahNumber lam (-(1 / (x + lam))) hn).1
  rw [hlah]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_cancel : (n ! : ℝ) * (1 / (n ! : ℝ)) = 1 := by field_simp [hn_ne]
  have hsum :
      ∑ k ∈ range (n + 1),
          (-(-(1 / (x + lam)))) ^ k * degenerateDescFactorial lam 1 k *
            (Nat.lahNumber n k : ℝ) =
        ∑ l ∈ range (n + 1),
          (Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l * (1 / (x + lam)) ^ l := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_neg]
    ring
  calc
    (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) * (n ! : ℝ) *
        (1 / (n ! : ℝ) * ∑ k ∈ range (n + 1),
          (-(-(1 / (x + lam)))) ^ k * degenerateDescFactorial lam 1 k *
            (Nat.lahNumber n k : ℝ)) =
      (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) *
        ((n ! : ℝ) * (1 / (n ! : ℝ))) *
        ∑ k ∈ range (n + 1),
          (-(-(1 / (x + lam)))) ^ k * degenerateDescFactorial lam 1 k *
            (Nat.lahNumber n k : ℝ) := by ring
    _ = (-1 : ℝ) ^ n * x ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / x) *
          ∑ l ∈ range (n + 1),
            (Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l * (1 / (x + lam)) ^ l := by
      rw [hfac_cancel, mul_one, hsum]

/-- Binomial-sum form of the higher-order derivative of $e_\lambda(1 / x)$:
$\frac{d^n}{dx^n} e_\lambda\!\left(\frac{1}{x}\right) =
x^{-n} (-1)^n e_\lambda\!\left(\frac{1}{x}\right) \sum_{l=1}^{n} \binom{n - 1}{l - 1} \binom{n}{l}
(1)_{l,\lambda}\, (n - l)! \left(\frac{1}{x + \lambda}\right)^l$
for $n \ge 1$, $x \neq 0$, and $1 + \lambda / x > 0$. -/
theorem iteratedDeriv_degenerateExp_one_div_eq_choose (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hx : x ≠ 0) (hpos : 0 < 1 + lam / x) :
    iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) x =
      x ^ (-(n : ℤ)) * (-1 : ℝ) ^ n * Real.degenerateExp lam 1 (1 / x) *
        ∑ l ∈ Icc 1 n,
          ((n - 1).choose (l - 1) : ℝ) * (n.choose l : ℝ) *
            degenerateDescFactorial lam 1 l * ((n - l)! : ℝ) * (1 / (x + lam)) ^ l := by
  rw [iteratedDeriv_degenerateExp_one_div lam x hn hx hpos]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', Nat.lahNumber_succ_zero, Nat.cast_zero, zero_mul, zero_mul,
    add_zero]
  have hIcc : Icc 1 (n' + 1) = (range (n' + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  have hpref : (-1 : ℝ) ^ (n' + 1) * x ^ (-((n' + 1 : ℕ) : ℤ)) *
      Real.degenerateExp lam 1 (1 / x) =
      x ^ (-((n' + 1 : ℕ) : ℤ)) * (-1 : ℝ) ^ (n' + 1) * Real.degenerateExp lam 1 (1 / x) := by
    ring
  rw [hpref]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n' := Nat.lt_succ_iff.mp (mem_range.mp hl)
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub]
  have hfac : ((l + 1)! : ℝ) * (Nat.lahNumber (n' + 1) (l + 1) : ℝ) =
      ((n' + 1)! : ℝ) * (n'.choose l : ℝ) := by
    exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ n' l
  have hbin : ((n' + 1).choose (l + 1) : ℝ) * ((l + 1)! : ℝ) * ((n' - l)! : ℝ) =
      ((n' + 1)! : ℝ) := by
    have hnat : (n' + 1).choose (l + 1) * (l + 1)! * (n' - l)! = (n' + 1)! := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hln)
      simpa [Nat.succ_sub_succ_eq_sub] using h
    exact_mod_cast hnat
  have hl_ne : ((l + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (l + 1).factorial_ne_zero
  have hlah : (Nat.lahNumber (n' + 1) (l + 1) : ℝ) =
      (n'.choose l : ℝ) * ((n' + 1).choose (l + 1) : ℝ) * ((n' - l)! : ℝ) := by
    have hmul : ((l + 1)! : ℝ) * (Nat.lahNumber (n' + 1) (l + 1) : ℝ) =
        ((l + 1)! : ℝ) *
          ((n'.choose l : ℝ) * ((n' + 1).choose (l + 1) : ℝ) * ((n' - l)! : ℝ)) := by
      rw [hfac, ← hbin]
      ring
    exact mul_left_cancel₀ hl_ne hmul
  rw [hlah]
  simp only [Nat.succ_eq_add_one, Nat.sub_zero]
  ring

end LahAndInvDeriv

/-! ### Section 4: Non-Vacuity Witness -/

/-- Non-vacuity witness checking joint satisfiability of the Rodrigues and higher-order derivative
hypotheses on nontrivial parameters `lam = 1/2`, non-integer `α = -1/2`, `a = 1`, `x = 1, 2`,
and `n = 1, 2`, together with concrete polynomial, Rodrigues, and derivative evaluations. -/
theorem exists_rodrigues_witness :
    Nontrivial ℝ ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 + (1 / 2 : ℝ) * (-1 / 2) ∧
      (0 : ℝ) < 1 - (1 / 2 : ℝ) * (1 : ℝ) ∧
      (0 : ℝ) < 1 + (1 / 2 : ℝ) / 2 ∧
      (degGenLaguerre ℚ (1 / 2) (-1) 2).eval (1 : ℚ) = -3 / 4 ∧
      (1 : ℝ) ^ (-(-1 / 2 : ℝ)) / ((1 ! : ℝ) * Real.degenerateExp (1 / 2) 1 (-1)) *
          iteratedDeriv 1
            (fun u : ℝ ↦ Real.degenerateExp (1 / 2) 1 (-u) * u ^ ((1 : ℕ) + (-1 / 2 : ℝ))) 1 =
        -3 / 2 ∧
      iteratedDeriv 2 (fun u : ℝ ↦ Real.degenerateExp (1 / 2) 1 (1 / u)) 2 =
        1 / 4 * (Real.degenerateExp (1 / 2) 1 (1 / 2) * (22 / 25)) := by
  have hpoly : (degGenLaguerre ℚ (1 / 2) (-1) 2).eval (1 : ℚ) = -3 / 4 := by
    have hlah := degGenLaguerre_neg_one_eq_sum_lahNumber ℚ (1 / 2) 2
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) hlah
    rw [h1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, sum_range_succ,
      sum_range_succ, sum_range_one]
    have hl20 : Nat.lahNumber 2 0 = 0 := by decide
    have hl21 : Nat.lahNumber 2 1 = 2 := by decide
    have hl22 : Nat.lahNumber 2 2 = 1 := by decide
    simp only [hl20, hl21, hl22, degenerateDescFactorial_zero, degenerateDescFactorial_one,
      degenerateDescFactorial_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_X, Nat.factorial_two]
    norm_num
  have hrod := rodrigues_degGenLaguerre (1 / 2 : ℝ) (-1 / 2 : ℝ) 1 1
    (by norm_num) (by norm_num)
  have hrod' :
      (1 : ℝ) ^ (-(-1 / 2 : ℝ)) / ((1 ! : ℝ) * Real.degenerateExp (1 / 2) 1 (-1)) *
          iteratedDeriv 1
            (fun u : ℝ ↦ Real.degenerateExp (1 / 2) 1 (-u) * u ^ ((1 : ℕ) + (-1 / 2 : ℝ))) 1 =
        -3 / 2 := by
    rw [hrod, degGenLaguerre_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hderiv := iteratedDeriv_degenerateExp_one_div (1 / 2) 2 (n := 2) (by decide)
    (by norm_num) (by norm_num)
  rw [sum_range_succ, sum_range_succ, sum_range_one] at hderiv
  have hl20 : Nat.lahNumber 2 0 = 0 := by decide
  have hl21 : Nat.lahNumber 2 1 = 2 := by decide
  have hl22 : Nat.lahNumber 2 2 = 1 := by decide
  simp only [hl20, hl21, hl22, degenerateDescFactorial_zero, degenerateDescFactorial_one,
    degenerateDescFactorial_two] at hderiv
  refine ⟨inferInstance, by norm_num, by norm_num, by norm_num, by norm_num, hpoly, hrod', ?_⟩
  rw [hderiv]
  norm_num
  ring

end Papers.arxiv_2107_02571
