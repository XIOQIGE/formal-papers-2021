module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Odd and Even Binomial Polynomials and Linearity Coefficients

This module formalizes the binomial symmetries, odd and even binomial polynomials
$P_{\mathrm{odd}}^{(m)}(X)$ and $P_{\mathrm{even}}^{(m)}(X)$, and the rational linearity
coefficients $c_i^{(m)}$ and $d_i^{(m)}$ from M. Buzzegoli, *Functional relations for hyperbolic
cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08676».choose_add_eq_choose_sub`, `choose_pair_eq_choose_sub`:
  binomial symmetry identities for $k \ge m + 1$.
* `Papers.«arxiv-2102.08676».oddBinomPoly`, `evenBinomPoly`: the polynomials
  $P_{\mathrm{odd}}^{(m)}, P_{\mathrm{even}}^{(m)} \in \mathbb{Q}[X]$.
* `Papers.«arxiv-2102.08676».binomLinCoeffC`, `binomLinCoeffD`: the rational coefficients
  $c_i^{(m)}, d_i^{(m)} \in \mathbb{Q}$.
* `Papers.«arxiv-2102.08676».oddBinomPoly_eval_eq_sum`, `evenBinomPoly_eval_eq_sum`:
  parity-filtered power expansions of `oddBinomPoly` and `evenBinomPoly`.

## Source correspondence

* `lem:expseries`: `choose_add_eq_choose_sub`, `choose_pair_eq_choose_sub`.
* `lem:oddbinomial` & `def:coeffbinc` / `eq:Coeffbinc`, `eq:Coeffbind`: `oddBinomPoly`,
  `evenBinomPoly`, `binomLinCoeffC`, `binomLinCoeffD`, `oddBinomPoly_comp_neg_X`,
  `evenBinomPoly_comp_neg_X`, `eval_natCast_oddBinomPoly`, `eval_natCast_evenBinomPoly`,
  `oddBinomPoly_eval_eq_sum`, `evenBinomPoly_eval_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat Polynomial

/-- Symmetry $\binom{k+m}{2m+1} = \binom{k+m}{k-m-1}$ for $k \ge m + 1$. -/
lemma choose_add_eq_choose_sub {m k : ℕ} (hk : m + 1 ≤ k) :
    (k + m).choose (2 * m + 1) = (k + m).choose (k - m - 1) := by
  rw [← Nat.choose_symm (by omega : 2 * m + 1 ≤ k + m)]; congr 1; omega

/-- Symmetry $\binom{k+m-1}{2m} + \binom{k+m}{2m} = \binom{k+m-1}{k-m-1} + \binom{k+m}{k-m}$ for
$k \ge m + 1$. -/
lemma choose_pair_eq_choose_sub {m k : ℕ} (hk : m + 1 ≤ k) :
    (k + m - 1).choose (2 * m) + (k + m).choose (2 * m) =
      (k + m - 1).choose (k - m - 1) + (k + m).choose (k - m) := by
  rw [← Nat.choose_symm (by omega : 2 * m ≤ k + m - 1),
    ← Nat.choose_symm (by omega : 2 * m ≤ k + m)]
  congr 2 <;> omega

/-- The odd binomial polynomial
$P_{\mathrm{odd}}^{(m)}(X) = \frac{1}{(2m+1)!} \prod_{j=0}^{2m} (X + m - j) \in \mathbb{Q}[X]$. -/
noncomputable def oddBinomPoly (m : ℕ) : ℚ[X] :=
  ((2 * m + 1).factorial : ℚ)⁻¹ •
    ∏ j ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ)))

/-- The even binomial polynomial $P_{\mathrm{even}}^{(m)}(X) =
\frac{1}{(2m)!}\left[\prod_{j=0}^{2m-1}(X + m - 1 - j) + \prod_{j=0}^{2m-1}(X + m - j)\right]
\in \mathbb{Q}[X]$. -/
noncomputable def evenBinomPoly (m : ℕ) : ℚ[X] :=
  ((2 * m).factorial : ℚ)⁻¹ •
    (∏ j ∈ Finset.range (2 * m), (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ)) +
      ∏ j ∈ Finset.range (2 * m), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))))

/-- Rational linearity coefficients $c_i^{(m)} = (2m+1)! \, [X^i] P_{\mathrm{odd}}^{(m)}(X)$. -/
noncomputable def binomLinCoeffC (m i : ℕ) : ℚ :=
  ((2 * m + 1).factorial : ℚ) * (oddBinomPoly m).coeff i

/-- Rational linearity coefficients $d_i^{(m)} = (2m)! \, [X^i] P_{\mathrm{even}}^{(m)}(X)$. -/
noncomputable def binomLinCoeffD (m i : ℕ) : ℚ :=
  ((2 * m).factorial : ℚ) * (evenBinomPoly m).coeff i

lemma oddBinomPoly_def (m : ℕ) :
    oddBinomPoly m =
      ((2 * m + 1).factorial : ℚ)⁻¹ •
        ∏ j ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))) := rfl

lemma evenBinomPoly_def (m : ℕ) :
    evenBinomPoly m =
      ((2 * m).factorial : ℚ)⁻¹ •
        (∏ j ∈ Finset.range (2 * m),
            (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ)) +
          ∏ j ∈ Finset.range (2 * m), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ)))) := rfl

lemma binomLinCoeffC_def (m i : ℕ) :
    binomLinCoeffC m i = ((2 * m + 1).factorial : ℚ) * (oddBinomPoly m).coeff i := rfl

lemma binomLinCoeffD_def (m i : ℕ) :
    binomLinCoeffD m i = ((2 * m).factorial : ℚ) * (evenBinomPoly m).coeff i := rfl

private lemma prod_X_add_C_monic_and_deg (n : ℕ) (f : ℕ → ℚ) :
    (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (f j))).Monic ∧
      (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (f j))).natDegree = n := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (f j), ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (f j)]
  simp

private lemma prod_comp_range (n : ℕ) (f : ℕ → ℚ[X]) (q : ℚ[X]) :
    (∏ j ∈ Finset.range n, f j).comp q = ∏ j ∈ Finset.range n, (f j).comp q := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Polynomial.mul_comp, ih, Finset.prod_range_succ]

private lemma prod_range_sub_eq_factorial_mul_choose (N r : ℕ) :
    (∏ j ∈ Finset.range r, ((N : ℚ) - (j : ℚ))) = ((r.factorial : ℚ) * (N.choose r : ℚ)) := by
  by_cases hlt : N < r
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp)
  · have hle : r ≤ N := le_of_not_gt hlt
    have hcast : (∏ j ∈ Finset.range r, ((N : ℚ) - (j : ℚ))) =
        ((∏ j ∈ Finset.range r, (N - j) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact (Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hle)).symm
    rw [hcast, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]

/-- `oddBinomPoly m` has exact degree $2m + 1$. -/
@[simp]
lemma natDegree_oddBinomPoly (m : ℕ) : (oddBinomPoly m).natDegree = 2 * m + 1 := by
  rw [oddBinomPoly, Polynomial.natDegree_smul _
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
  exact (prod_X_add_C_monic_and_deg (2 * m + 1) _).2

/-- `oddBinomPoly m` satisfies $P_{\mathrm{odd}}^{(m)}(-X) = -P_{\mathrm{odd}}^{(m)}(X)$. -/
theorem oddBinomPoly_comp_neg_X (m : ℕ) :
    (oddBinomPoly m).comp (-Polynomial.X) = -oddBinomPoly m := by
  rw [oddBinomPoly, Polynomial.smul_comp, prod_comp_range]
  have hrefl := (Finset.prod_range_reflect
    (fun j ↦ (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))).comp (-Polynomial.X))
    (2 * m + 1)).symm
  rw [hrefl]
  have hfactor :
      (∏ j ∈ Finset.range (2 * m + 1),
          (Polynomial.X + Polynomial.C ((m : ℚ) - ((2 * m + 1 - 1 - j : ℕ) : ℚ))).comp
            (-Polynomial.X)) =
        ∏ j ∈ Finset.range (2 * m + 1),
          ((-1 : ℚ[X]) * (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ)))) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show 2 * m + 1 - 1 - j = 2 * m - j by omega, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, Nat.cast_sub hj_le]
    have hc : Polynomial.C ((m : ℚ) - (((2 * m : ℕ) : ℚ) - (j : ℚ))) =
        -Polynomial.C ((m : ℚ) - (j : ℚ)) := by
      rw [← Polynomial.C_neg]; congr 1; push_cast; ring
    rw [hc]; ring
  rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, smul_neg]

/-- For every $k \in \mathbb{N}$, `(oddBinomPoly m).eval k = (k + m).choose (2 * m + 1)`. -/
theorem eval_natCast_oddBinomPoly (m k : ℕ) :
    (oddBinomPoly m).eval (k : ℚ) = ((k + m).choose (2 * m + 1) : ℚ) := by
  rw [oddBinomPoly, Polynomial.eval_smul, Polynomial.eval_prod]
  have hprod :
      (∏ j ∈ Finset.range (2 * m + 1),
          ((Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))).eval (k : ℚ))) =
        ∏ j ∈ Finset.range (2 * m + 1), (((k + m : ℕ) : ℚ) - (j : ℚ)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]; ring
  rw [hprod, prod_range_sub_eq_factorial_mul_choose, smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- At $m = 0$, `evenBinomPoly 0 = 2`. -/
@[simp]
lemma evenBinomPoly_zero : evenBinomPoly 0 = 2 := by
  simp only [evenBinomPoly, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Finset.range_zero, Finset.prod_empty]
  norm_num

/-- Factored form of `evenBinomPoly m` for $m \ge 1$. -/
theorem evenBinomPoly_eq_factored {m : ℕ} (hm : 1 ≤ m) :
    evenBinomPoly m =
      ((2 * m).factorial : ℚ)⁻¹ •
        (2 * Polynomial.X *
          ∏ j ∈ Finset.range (2 * m - 1),
            (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))) := by
  rw [evenBinomPoly]; congr 1
  have hm2 : 2 * m = (2 * m - 1) + 1 := by omega
  conv_lhs => rw [hm2, Finset.prod_range_succ, Finset.prod_range_succ']
  set P := ∏ j ∈ Finset.range (2 * m - 1),
    (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))
  have hP2 :
      (∏ j ∈ Finset.range (2 * m - 1),
          (Polynomial.X + Polynomial.C ((m : ℚ) - ((j + 1 : ℕ) : ℚ)))) = P :=
    Finset.prod_congr rfl fun j _ ↦ by congr 2; push_cast; ring
  have hlast :
      Polynomial.C (((m : ℤ) - 1 - ((2 * m - 1 : ℕ) : ℤ) : ℤ) : ℚ) = -Polynomial.C (m : ℚ) := by
    rw [← Polynomial.C_neg]; congr 1
    rw [show ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 by omega]; push_cast; ring
  rw [hP2, hlast, show Polynomial.C ((m : ℚ) - ((0 : ℕ) : ℚ)) = Polynomial.C (m : ℚ) by simp]
  ring

/-- `evenBinomPoly m` has exact degree $2m$ for all $m \ge 0$. -/
@[simp]
lemma natDegree_evenBinomPoly (m : ℕ) : (evenBinomPoly m).natDegree = 2 * m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [evenBinomPoly_eq_factored hm, Polynomial.natDegree_smul _
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]
    have hP := prod_X_add_C_monic_and_deg (2 * m - 1)
      (fun j ↦ (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))
    rw [mul_assoc, show (2 : ℚ[X]) * _ = (2 : ℚ) • _ by rw [Algebra.smul_def]; rfl,
      Polynomial.natDegree_smul _ two_ne_zero,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hP.1.ne_zero, Polynomial.natDegree_X, hP.2]
    omega

/-- `evenBinomPoly m` satisfies $P_{\mathrm{even}}^{(m)}(-X) = P_{\mathrm{even}}^{(m)}(X)$. -/
theorem evenBinomPoly_comp_neg_X (m : ℕ) :
    (evenBinomPoly m).comp (-Polynomial.X) = evenBinomPoly m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [evenBinomPoly_eq_factored hm, Polynomial.smul_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, prod_comp_range, show (2 : ℚ[X]).comp (-Polynomial.X) = 2 from
        Polynomial.C_comp, Polynomial.X_comp]
    congr 1
    have hrefl := (Finset.prod_range_reflect
      (fun j ↦
        (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ)).comp (-Polynomial.X))
      (2 * m - 1)).symm
    rw [hrefl]
    have hfactor :
        (∏ j ∈ Finset.range (2 * m - 1),
            (Polynomial.X +
              Polynomial.C (((m : ℤ) - 1 - ((2 * m - 1 - 1 - j : ℕ) : ℤ) : ℤ) : ℚ)).comp
                (-Polynomial.X)) =
          ∏ j ∈ Finset.range (2 * m - 1),
            ((-1 : ℚ[X]) *
              (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 * m - 1 := Finset.mem_range.mp hj
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        show ((2 * m - 1 - 1 - j : ℕ) : ℤ) = 2 * (m : ℤ) - 2 - (j : ℤ) by omega]
      have hc : Polynomial.C (((m : ℤ) - 1 - (2 * (m : ℤ) - 2 - (j : ℤ)) : ℤ) : ℚ) =
          -Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℚ)) := by
        rw [← Polynomial.C_neg]; congr 1; push_cast; ring
      push_cast at hc ⊢; rw [hc]; ring
    rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Odd.neg_one_pow ⟨m - 1, by omega⟩]
    ring

/-- For $m \ge 1$ and $k \in \mathbb{N}$, `(evenBinomPoly m).eval k` gives
$\binom{k+m-1}{2m} + \binom{k+m}{2m}$. -/
theorem eval_natCast_evenBinomPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (evenBinomPoly m).eval (k : ℚ) =
      (((k + m - 1).choose (2 * m) + (k + m).choose (2 * m) : ℕ) : ℚ) := by
  rw [evenBinomPoly, Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_prod,
    Polynomial.eval_prod]
  have hp1 :
      (∏ j ∈ Finset.range (2 * m),
          ((Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ)).eval (k : ℚ))) =
        ∏ j ∈ Finset.range (2 * m), (((k + m - 1 : ℕ) : ℚ) - (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [Nat.cast_sub (by omega : 1 ≤ k + m), Nat.cast_add, Nat.cast_one]; push_cast; ring
  have hp2 :
      (∏ j ∈ Finset.range (2 * m),
          ((Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ))).eval (k : ℚ))) =
        ∏ j ∈ Finset.range (2 * m), (((k + m : ℕ) : ℚ) - (j : ℚ)) :=
    Finset.prod_congr rfl fun j _ ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]; ring
  rw [hp1, hp2, prod_range_sub_eq_factorial_mul_choose, prod_range_sub_eq_factorial_mul_choose,
    ← mul_add, smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    Nat.cast_add]

private lemma coeff_comp_neg_X (P : ℚ[X]) (i : ℕ) :
    (P.comp (-Polynomial.X)).coeff i = (-1 : ℚ) ^ i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1,
      ← Polynomial.C_neg, ← map_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    rcases eq_or_ne n i with rfl | hne
    · simp [mul_comm]
    · simp [hne.symm]

/-- Even-indexed coefficients $c_{2i}^{(m)}$ vanish identically. -/
@[simp]
lemma binomLinCoeffC_two_mul (m i : ℕ) : binomLinCoeffC m (2 * i) = 0 := by
  have hcomp := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * i)) (oddBinomPoly_comp_neg_X m)
  rw [coeff_comp_neg_X, Polynomial.coeff_neg, Even.neg_one_pow ⟨i, by ring⟩, one_mul] at hcomp
  simp [binomLinCoeffC, show (oddBinomPoly m).coeff (2 * i) = 0 by linarith]

/-- Odd-indexed coefficients $d_{2i+1}^{(m)}$ vanish identically. -/
@[simp]
lemma binomLinCoeffD_two_mul_add_one (m i : ℕ) : binomLinCoeffD m (2 * i + 1) = 0 := by
  have hcomp := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * i + 1)) (evenBinomPoly_comp_neg_X m)
  rw [coeff_comp_neg_X, Odd.neg_one_pow ⟨i, rfl⟩, neg_one_mul] at hcomp
  simp [binomLinCoeffD, show (evenBinomPoly m).coeff (2 * i + 1) = 0 by linarith]

/-- Coefficients $c_i^{(m)}$ vanish above degree $2m + 1$. -/
lemma binomLinCoeffC_eq_zero_of_gt {m i : ℕ} (hi : 2 * m + 1 < i) : binomLinCoeffC m i = 0 := by
  rw [binomLinCoeffC, (oddBinomPoly m).coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_oddBinomPoly]; exact hi), mul_zero]

/-- Coefficients $d_i^{(m)}$ vanish above degree $2m$. -/
lemma binomLinCoeffD_eq_zero_of_gt {m i : ℕ} (hi : 2 * m < i) : binomLinCoeffD m i = 0 := by
  rw [binomLinCoeffD, (evenBinomPoly m).coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_evenBinomPoly]; exact hi), mul_zero]

/-- The top coefficient of the odd binomial expansion is $c_{2m+1}^{(m)} = 1$. -/
@[simp]
lemma binomLinCoeffC_top (m : ℕ) : binomLinCoeffC m (2 * m + 1) = 1 := by
  rw [binomLinCoeffC, oddBinomPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  set P := ∏ j ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (j : ℚ)))
  have hP := prod_X_add_C_monic_and_deg (2 * m + 1) (fun j ↦ (m : ℚ) - (j : ℚ))
  change P.coeff (2 * m + 1) = 1
  rw [← hP.2, ← Polynomial.leadingCoeff, hP.1.leadingCoeff]

/-- At $m = 0$, $d_0^{(0)} = 2$. -/
@[simp]
lemma binomLinCoeffD_zero_zero : binomLinCoeffD 0 0 = 2 := by simp [binomLinCoeffD]

/-- For $m \ge 1$, the constant coefficient $d_0^{(m)}$ vanishes. -/
@[simp]
lemma binomLinCoeffD_zero_right_of_pos {m : ℕ} (hm : 1 ≤ m) : binomLinCoeffD m 0 = 0 := by
  rw [binomLinCoeffD, Polynomial.coeff_zero_eq_eval_zero, evenBinomPoly_eq_factored hm,
    Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
  simp

/-- For $m \ge 1$, the leading coefficient is $d_{2m}^{(m)} = 2$. -/
lemma binomLinCoeffD_top_of_pos {m : ℕ} (hm : 1 ≤ m) : binomLinCoeffD m (2 * m) = 2 := by
  rw [binomLinCoeffD, evenBinomPoly_eq_factored hm, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  set P := ∏ j ∈ Finset.range (2 * m - 1),
    (Polynomial.X + Polynomial.C (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))
  have hP := prod_X_add_C_monic_and_deg (2 * m - 1)
    (fun j ↦ (((m : ℤ) - 1 - (j : ℤ) : ℤ) : ℚ))
  have hXP_monic : (Polynomial.X * P).Monic := Polynomial.monic_X.mul hP.1
  have hXP_deg : (Polynomial.X * P).natDegree = 2 * m := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hP.1.ne_zero, Polynomial.natDegree_X, hP.2]
    omega
  rw [mul_assoc, show (2 : ℚ[X]) * (Polynomial.X * P) = Polynomial.C 2 * (Polynomial.X * P) by rfl,
    Polynomial.coeff_C_mul, ← hXP_deg, ← Polynomial.leadingCoeff, hXP_monic.leadingCoeff, mul_one]

/-- Expansion of `oddBinomPoly m` in odd powers using `binomLinCoeffC`. -/
theorem oddBinomPoly_eval_eq_sum (m : ℕ) (x : ℚ) :
    (oddBinomPoly m).eval x =
      ((2 * m + 1).factorial : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (m + 1), binomLinCoeffC m (2 * i + 1) * x ^ (2 * i + 1) := by
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Polynomial.eval_eq_sum_range' (n := 2 * m + 2) (by rw [natDegree_oddBinomPoly]; omega)]
  have hpair : ∀ n : ℕ,
      (∑ j ∈ Finset.range (2 * n), (oddBinomPoly m).coeff j * x ^ j) =
        ((2 * m + 1).factorial : ℚ)⁻¹ *
          ∑ i ∈ Finset.range n, binomLinCoeffC m (2 * i + 1) * x ^ (2 * i + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, mul_add]
      have hc_even : (oddBinomPoly m).coeff (2 * n) = 0 :=
        (mul_eq_zero.mp (binomLinCoeffC_two_mul m n)).resolve_left hfac
      rw [hc_even, zero_mul, add_zero, binomLinCoeffC, ← mul_assoc, inv_mul_cancel_left₀ hfac]
  simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using hpair (m + 1)

/-- Expansion of `evenBinomPoly m` in even powers using `binomLinCoeffD`. -/
theorem evenBinomPoly_eval_eq_sum (m : ℕ) (x : ℚ) :
    (evenBinomPoly m).eval x =
      ((2 * m).factorial : ℚ)⁻¹ *
        ∑ i ∈ Finset.range (m + 1), binomLinCoeffD m (2 * i) * x ^ (2 * i) := by
  have hfac : ((2 * m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Polynomial.eval_eq_sum_range' (n := 2 * m + 1) (by rw [natDegree_evenBinomPoly]; omega)]
  have hpair : ∀ n : ℕ,
      (∑ j ∈ Finset.range (2 * n + 1), (evenBinomPoly m).coeff j * x ^ j) =
        ((2 * m).factorial : ℚ)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), binomLinCoeffD m (2 * i) * x ^ (2 * i) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, pow_zero, mul_one, binomLinCoeffD]
      rw [inv_mul_cancel_left₀ hfac]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n + 1), mul_add]
      have hd_odd : (evenBinomPoly m).coeff (2 * n + 1) = 0 :=
        (mul_eq_zero.mp (binomLinCoeffD_two_mul_add_one m n)).resolve_left hfac
      rw [hd_odd, zero_mul, add_zero, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, binomLinCoeffD,
        ← mul_assoc, inv_mul_cancel_left₀ hfac]
  exact hpair m

end Papers.arxiv_2102_08676
