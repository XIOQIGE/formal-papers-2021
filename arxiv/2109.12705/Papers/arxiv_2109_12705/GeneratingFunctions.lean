module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Sprittulla, "The ordered Bell numbers
   as weighted sums of odd or even Stirling numbers of the second kind", arXiv:2109.12705,
   https://arxiv.org/abs/2109.12705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12705.Defs
public import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Formal and Real-Analytic Exponential Generating Functions

This module formalizes the formal (`R⟦X⟧`) and real-analytic (`|x| < Real.log 2`) exponential
generating functions used in the proof of Theorem 2 of `arXiv:2109.12705`, together with the
resulting closed-form evaluation of the harmonic Stirling sum `harmonicStirlingSum`. All results
are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12705.orderedBellSeries`, `two_sub_exp_mul_orderedBellSeries`,
  `orderedBellSeries_mul_two_sub_exp`: formal exponential generating series $\mathcal{B}(X)$ of
  `Nat.orderedBell` and its inverse relation $(2 - e^X) \mathcal{B}(X) = 1$.
- `Papers.arxiv_2109_12705.harmonicSeries`, `harmonicSeries_eq_neg_logOf`: formal exponential
  generating series $\mathcal{H}(X) = -\log(2 - e^X)$ of `harmonicStirlingSum`.
- `Papers.arxiv_2109_12705.shiftedHarmonicSeries`, `shiftedHarmonicSeries_eq`,
  `derivative_shiftedHarmonicSeries`: formal exponential generating series
  $\mathcal{G}(X) = X - \log(2 - e^X)$ of `shiftedHarmonicSum` and its derivative identity
  $\mathcal{G}'(X) = 2 \mathcal{B}(X)$.
- `Papers.arxiv_2109_12705.shiftedHarmonicSum_succ`, `harmonicStirlingSum_eq`,
  `harmonicStirlingSum_eq_two_mul_orderedBell`: coefficient extraction giving
  $H(n) = 2 B(n - 1)$ for $n \ge 2$.
- `Papers.arxiv_2109_12705.hasSum_orderedBell_div_factorial`, `tsum_orderedBell_div_factorial`,
  `hasSum_stirlingSecond_div_factorial`, `tsum_stirlingSecond_div_factorial`,
  `hasSum_harmonicStirlingSum_div_factorial`, `tsum_harmonicStirlingSum_div_factorial`,
  `hasSum_shiftedHarmonicSum_div_factorial`, `tsum_shiftedHarmonicSum_div_factorial`: convergent
  real-analytic generating series on $|x| < \log 2$ (and on $\mathbb{R}$ for Stirling numbers).
- `Papers.arxiv_2109_12705.hasDerivAt_shiftedHarmonicEGF`, `deriv_shiftedHarmonicEGF`,
  `deriv_shiftedHarmonicEGF_eq_two_mul_tsum`, `exists_generatingFunctions_witness`: derivative
  $\mathcal{G}'(x) = \frac{2}{2 - e^x} = 2 \mathcal{B}(x)$ and non-vacuity witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2109.12705`):

- `` (`main.tex:104-107`): `orderedBellSeries`, `two_sub_exp_mul_orderedBellSeries`,
  `orderedBellSeries_mul_two_sub_exp`, `hasSum_orderedBell_div_factorial`,
  `tsum_orderedBell_div_factorial`.
- `` (`main.tex:108-111`): `hasSum_stirlingSecond_div_factorial`,
  `tsum_stirlingSecond_div_factorial`.
- Proof of `` (`main.tex:160-182`): `harmonicSeries_eq_neg_logOf`,
  `shiftedHarmonicSeries_eq`, `derivative_shiftedHarmonicSeries`, `shiftedHarmonicSum_succ`,
  `hasSum_harmonicStirlingSum_div_factorial`, `hasSum_shiftedHarmonicSum_div_factorial`,
  `hasDerivAt_shiftedHarmonicEGF`, `deriv_shiftedHarmonicEGF`,
  `deriv_shiftedHarmonicEGF_eq_two_mul_tsum`.
- `` and `` (`main.tex:137-148`): `harmonicStirlingSum_eq`,
  `harmonicStirlingSum_eq_two_mul_orderedBell`.

## Formalization Notes

In `main.tex:180`, the proof of Theorem 2 prints $\mathcal{G}'(x) = \frac{2}{e^x - 1} =
2\mathcal{B}(x)$; the actual derivative is $\frac{2}{2 - e^x} = 2\mathcal{B}(x)$, formalized
directly here (`hasDerivAt_shiftedHarmonicEGF`) and refuted/repaired in
`Papers/arxiv_2109_12705/Errata.lean`.
-/

public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2109_12705

/-! ### Formal exponential generating series -/

section FormalPowerSeries

section OrderedBell

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series $\mathcal{B}(X) = \sum_{n=0}^\infty B(n)\frac{X^n}{n!}$
of the ordered Bell numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def orderedBellSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `orderedBellSeries`. -/
theorem orderedBellSeries_def :
    orderedBellSeries R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `orderedBellSeries R`. -/
@[simp, grind =]
theorem coeff_orderedBellSeries (n : ℕ) :
    PowerSeries.coeff n (orderedBellSeries R) =
      algebraMap ℚ R ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ)) := by
  rw [orderedBellSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `orderedBellSeries R`. -/
@[simp]
theorem constantCoeff_orderedBellSeries :
    PowerSeries.constantCoeff (orderedBellSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_orderedBellSeries]
  simp

end OrderedBell

/-- Formal generating-function identity $(2 - e^X) \mathcal{B}(X) = 1$ in
$R\llbracket X \rrbracket$. -/
theorem two_sub_exp_mul_orderedBellSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (2 - PowerSeries.exp R) * orderedBellSeries R = 1 := by
  have h := PowerSeries.one_sub_exp_mul_fubini (1 : R)
  have h1 : (1 - PowerSeries.C (1 : R) * (PowerSeries.exp R - 1)) = 2 - PowerSeries.exp R := by
    rw [map_one, one_mul]
    ring
  have h2 : (PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly (1 : R) n) = orderedBellSeries R := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_orderedBellSeries, fubiniPoly_one_right,
      ← map_natCast (algebraMap ℚ R), ← map_mul, one_div, div_eq_mul_inv, mul_comm]
  rwa [h1, h2] at h

/-- Commuted formal generating-function identity
$\mathcal{B}(X) (2 - e^X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem orderedBellSeries_mul_two_sub_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    orderedBellSeries R * (2 - PowerSeries.exp R) = 1 := by
  rw [mul_comm]
  exact two_sub_exp_mul_orderedBellSeries R

section Harmonic

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series $\mathcal{H}(X) = \sum_{n=0}^\infty H(n)\frac{X^n}{n!}$
of `harmonicStirlingSum` over a commutative $\mathbb{Q}$-algebra $R$. -/
def harmonicSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((harmonicStirlingSum n : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `harmonicSeries`. -/
theorem harmonicSeries_def :
    harmonicSeries R =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((harmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `harmonicSeries R`. -/
@[simp, grind =]
theorem coeff_harmonicSeries (n : ℕ) :
    PowerSeries.coeff n (harmonicSeries R) =
      algebraMap ℚ R ((harmonicStirlingSum n : ℚ) / (n.factorial : ℚ)) := by
  rw [harmonicSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `harmonicSeries R`. -/
@[simp]
theorem constantCoeff_harmonicSeries :
    PowerSeries.constantCoeff (harmonicSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_harmonicSeries]
  simp [harmonicStirlingSum_zero]

end Harmonic

/-- Formal generating-function identity $\mathcal{H}(X) = -\log(2 - e^X)$ in
$R\llbracket X \rrbracket$. -/
theorem harmonicSeries_eq_neg_logOf (R : Type*) [CommRing R] [Algebra ℚ R] :
    harmonicSeries R = -PowerSeries.logOf (2 - PowerSeries.exp R) := by
  let u : R⟦X⟧ := 1 - PowerSeries.exp R
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hlog : PowerSeries.logOf (2 - PowerSeries.exp R) = (PowerSeries.log R).subst u := by
    rw [PowerSeries.logOf_eq]
    congr 1
    ring
  rw [hlog]
  ext n
  have hu_pow (k : ℕ) :
      PowerSeries.coeff n (u ^ k) =
        (-1 : R) ^ k * ((k.factorial : R) *
          algebraMap ℚ R ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))) := by
    have hneg : u = -(PowerSeries.exp R - 1) := by
      dsimp [u]
      ring
    rw [hneg, neg_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      show (-1 : R⟦X⟧) ^ k = PowerSeries.C ((-1 : R) ^ k) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul]
  have hsupp :
      (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.log R) •
          PowerSeries.coeff n (u ^ k)).support ⊆ (Finset.Icc 1 n : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simp at hk
    · by_contra hnk
      have hlt : n < k := by omega
      simp [hu_pow k, Nat.stirlingSecond_eq_zero_of_lt hlt] at hk
  rw [coeff_harmonicSeries, map_neg, PowerSeries.coeff_subst' hu,
    finsum_eq_sum_of_support_subset _ hsupp, ← Finset.sum_neg_distrib, harmonicStirlingSum_def,
    Nat.cast_sum, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := by omega
  rw [smul_eq_mul, PowerSeries.coeff_log, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, hu_pow k,
    show (-1 : R) ^ k = algebraMap ℚ R ((-1 : ℚ) ^ k) by simp,
    show (k.factorial : R) = algebraMap ℚ R (k.factorial : ℚ) by simp,
    ← map_mul, ← map_mul, ← map_mul, ← map_neg]
  congr 1
  have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ k = -1 := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega, pow_add, pow_mul]
    norm_num
  have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred hk0).symm
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  rw [Nat.cast_mul]
  calc
    ((k - 1).factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)
        = -((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ k) * ((k.factorial : ℚ) / (k : ℚ)) *
            ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) := by
          rw [hsign, neg_neg, one_mul, hfac, mul_div_cancel_left₀ _ hk_ne]
          ring
    _ = -((-1 : ℚ) ^ (k + 1) / (k : ℚ) *
          ((-1 : ℚ) ^ k * ((k.factorial : ℚ) *
            ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ))))) := by ring

section ShiftedHarmonic

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series $\mathcal{G}(X) = \sum_{n=0}^\infty G(n)\frac{X^n}{n!}$
of `shiftedHarmonicSum` over a commutative $\mathbb{Q}$-algebra $R$. -/
def shiftedHarmonicSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((shiftedHarmonicSum n : ℚ) / (n.factorial : ℚ))

variable {R}

/-- Definitional unfolding of `shiftedHarmonicSeries`. -/
theorem shiftedHarmonicSeries_def :
    shiftedHarmonicSeries R =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((shiftedHarmonicSum n : ℚ) / (n.factorial : ℚ)) := by
  rfl

/-- Coefficient of $X^n$ in `shiftedHarmonicSeries R`. -/
@[simp, grind =]
theorem coeff_shiftedHarmonicSeries (n : ℕ) :
    PowerSeries.coeff n (shiftedHarmonicSeries R) =
      algebraMap ℚ R ((shiftedHarmonicSum n : ℚ) / (n.factorial : ℚ)) := by
  rw [shiftedHarmonicSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `shiftedHarmonicSeries R`. -/
@[simp]
theorem constantCoeff_shiftedHarmonicSeries :
    PowerSeries.constantCoeff (shiftedHarmonicSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftedHarmonicSeries]
  simp [shiftedHarmonicSum_zero]

end ShiftedHarmonic

/-- Formal generating-function identity $\mathcal{G}(X) = X - \log(2 - e^X)$ in
$R\llbracket X \rrbracket$. -/
theorem shiftedHarmonicSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    shiftedHarmonicSeries R = PowerSeries.X - PowerSeries.logOf (2 - PowerSeries.exp R) := by
  rw [sub_eq_add_neg, ← harmonicSeries_eq_neg_logOf R]
  ext n
  rw [coeff_shiftedHarmonicSeries, map_add, coeff_harmonicSeries, PowerSeries.coeff_X,
    shiftedHarmonicSum_cast_eq (R := ℚ) n, add_div, map_add]
  by_cases hn : n = 1
  · subst hn
    simp
  · simp [hn]

/-- Formal derivative identity $\mathcal{G}'(X) = 2 \mathcal{B}(X)$ in
$R\llbracket X \rrbracket$. -/
theorem derivative_shiftedHarmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.derivative (shiftedHarmonicSeries R) = (2 : R) • orderedBellSeries R := by
  let u : R⟦X⟧ := 1 - PowerSeries.exp R
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hshift : shiftedHarmonicSeries R = PowerSeries.X - (PowerSeries.log R).subst u := by
    rw [shiftedHarmonicSeries_eq R, PowerSeries.logOf_eq]
    congr 2
    dsimp [u]
    ring
  have hlog_deriv :
      (PowerSeries.derivative (PowerSeries.log R)).subst u * (1 + u) = 1 := by
    have hmul := congrArg (PowerSeries.subst u)
      (PowerSeries.derivative_log_mul_one_add_X (A := R))
    rw [PowerSeries.subst_mul hu, PowerSeries.subst_add hu,
      ← PowerSeries.coe_substAlgHom hu (R := R), map_one,
      PowerSeries.coe_substAlgHom hu, PowerSeries.subst_X hu] at hmul
    exact hmul
  have hu_deriv : PowerSeries.derivative u = -PowerSeries.exp R := by
    dsimp [u]
    rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_exp, zero_sub]
  have htwo_sub : (2 - PowerSeries.exp R : R⟦X⟧) = 1 + u := by
    dsimp [u]
    ring
  have hprod : (2 - PowerSeries.exp R) * PowerSeries.derivative (shiftedHarmonicSeries R) =
      (2 : R⟦X⟧) := by
    rw [hshift, map_sub, PowerSeries.derivative_X, PowerSeries.derivative_subst hu, hu_deriv,
      htwo_sub]
    calc
      (1 + u) * (1 - (PowerSeries.derivative (PowerSeries.log R)).subst u * (-PowerSeries.exp R))
          = (1 + u) +
              ((PowerSeries.derivative (PowerSeries.log R)).subst u * (1 + u)) *
                PowerSeries.exp R := by ring
      _ = (1 + u) + PowerSeries.exp R := by rw [hlog_deriv, one_mul]
      _ = 2 := by
            dsimp [u]
            ring
  have hbell : orderedBellSeries R * (2 - PowerSeries.exp R) = 1 := by
    rw [mul_comm]
    exact two_sub_exp_mul_orderedBellSeries R
  calc
    PowerSeries.derivative (shiftedHarmonicSeries R)
        = (orderedBellSeries R * (2 - PowerSeries.exp R)) *
            PowerSeries.derivative (shiftedHarmonicSeries R) := by rw [hbell, one_mul]
    _ = orderedBellSeries R *
          ((2 - PowerSeries.exp R) * PowerSeries.derivative (shiftedHarmonicSeries R)) := by
          rw [mul_assoc]
    _ = orderedBellSeries R * (2 : R⟦X⟧) := by rw [hprod]
    _ = (2 : R) • orderedBellSeries R := by
          rw [PowerSeries.smul_eq_C_mul, mul_comm, map_ofNat]

/-! ### Closed form of `H(n)` -/

/-- Shifted harmonic Stirling sum identity $G(n + 1) = 2 B(n)$ for all $n \in \mathbb{N}$. -/
theorem shiftedHarmonicSum_succ (n : ℕ) :
    shiftedHarmonicSum (n + 1) = 2 * Nat.orderedBell n := by
  have hcoeff := congrArg (PowerSeries.coeff n) (derivative_shiftedHarmonicSeries ℚ)
  rw [PowerSeries.coeff_derivative, coeff_shiftedHarmonicSeries, PowerSeries.coeff_smul,
    coeff_orderedBellSeries, smul_eq_mul] at hcoeff
  simp only [eq_ratCast, Rat.cast_eq_id, id_eq] at hcoeff
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : ((shiftedHarmonicSum (n + 1) : ℚ) / ((n + 1).factorial : ℚ)) * ((n : ℚ) + 1) =
      2 * ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcoeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at hq
  have hn1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hq' : (shiftedHarmonicSum (n + 1) : ℚ) = (2 * Nat.orderedBell n : ℚ) := by
    calc
      (shiftedHarmonicSum (n + 1) : ℚ)
          = ((shiftedHarmonicSum (n + 1) : ℚ) / (((n : ℚ) + 1) * (n.factorial : ℚ)) *
              ((n : ℚ) + 1)) * (n.factorial : ℚ) := by
                field_simp [hn_ne, hn1_ne]
      _ = (2 * ((Nat.orderedBell n : ℚ) / (n.factorial : ℚ))) * (n.factorial : ℚ) := by
            rw [hq]
      _ = (2 * Nat.orderedBell n : ℚ) := by
            field_simp [hn_ne]
  exact_mod_cast hq'

/-- Closed-form evaluation of `harmonicStirlingSum` for all $n \in \mathbb{N}$:
$H(0) = 0$, $H(1) = 1$, and $H(n) = 2 B(n - 1)$ for $n \ge 2$. -/
theorem harmonicStirlingSum_eq (n : ℕ) :
    harmonicStirlingSum n =
      if n = 0 then 0 else if n = 1 then 1 else 2 * Nat.orderedBell (n - 1) := by
  rcases n with _ | _ | m
  · simp [harmonicStirlingSum_zero]
  · simp [harmonicStirlingSum_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show m + 1 + 1 ≠ 1 by omega, Nat.add_sub_cancel]
    rw [← shiftedHarmonicSum_of_two_le (by omega), shiftedHarmonicSum_succ]

/-- Closed form $H(n) = 2 B(n - 1)$ for all $n \ge 2$. -/
theorem harmonicStirlingSum_eq_two_mul_orderedBell {n : ℕ} (hn : 2 ≤ n) :
    harmonicStirlingSum n = 2 * Nat.orderedBell (n - 1) := by
  rw [harmonicStirlingSum_eq]
  split_ifs <;> omega

end FormalPowerSeries

/-! ### Real-analytic exponential generating functions on `|x| < Real.log 2` -/

section RealAnalytic

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| - 1 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))]
  · have hpos : 0 < Real.exp x := Real.exp_pos x
    have hlt : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    rw [abs_of_neg hx, abs_of_neg (sub_neg.mpr hlt), Real.exp_neg]
    have hsq : 0 ≤ (1 - Real.exp x) ^ 2 / Real.exp x := div_nonneg (sq_nonneg _) hpos.le
    have hid : (Real.exp x)⁻¹ - 1 - (1 - Real.exp x) = (1 - Real.exp x) ^ 2 / Real.exp x := by
      field_simp [hpos.ne']
    linarith

private lemma exp_abs_sub_one_lt_one_of_abs_lt_log_two {x : ℝ} (hx : |x| < Real.log 2) :
    Real.exp |x| - 1 < 1 := by
  have hexp : Real.exp |x| < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
  rw [Real.exp_log two_pos] at hexp
  linarith

/-- Convergent real exponential generating function for ordered Bell numbers:
$\sum_{n=0}^\infty B(n) \frac{x^n}{n!} = \frac{1}{2 - e^x}$ for $|x| < \log 2$. -/
theorem hasSum_orderedBell_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ))
      ((2 - Real.exp x)⁻¹) := by
  have hlt : |(1 : ℝ)| * (Real.exp |x| - 1) < 1 := by
    rw [abs_one, one_mul]
    exact exp_abs_sub_one_lt_one_of_abs_lt_log_two hx
  refine ((Real.hasSum_fubiniPoly hlt).congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [fubiniPoly_one_right, mul_div_assoc]
  · simp
    ring_nf

/-- Convergent real exponential generating function for Stirling numbers of the second kind:
$\sum_{n=0}^\infty S(n, k) \frac{x^n}{n!} = \frac{(e^x - 1)^k}{k!}$ for all $k \in \mathbb{N}$
and $x \in \mathbb{R}$. -/
theorem hasSum_stirlingSecond_div_factorial (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecond n k : ℝ) * x ^ n / (n.factorial : ℝ))
      ((Real.exp x - 1) ^ k / (k.factorial : ℝ)) :=
  Real.hasSum_stirlingSecond_div_factorial k x

private lemma hasSum_factorial_mul_stirlingSecond_div_factorial (k : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (k.factorial : ℝ) * ((Nat.stirlingSecond n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ)))
      ((Real.exp x - 1) ^ (k + 1) / ((k : ℝ) + 1)) := by
  refine ((hasSum_stirlingSecond_div_factorial (k + 1) x).mul_left (k.factorial : ℝ)).trans_eq ?_
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp [hk_ne, hk1_ne]

/-- Convergent real exponential generating function for `harmonicStirlingSum`:
$\sum_{n=0}^\infty H(n) \frac{x^n}{n!} = -\log(2 - e^x)$ for $|x| < \log 2$. -/
theorem hasSum_harmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (harmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ))
      (-Real.log (2 - Real.exp x)) := by
  let r : ℝ := Real.exp |x| - 1
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg x))
  have hr_lt : r < 1 := exp_abs_sub_one_lt_one_of_abs_lt_log_two hx
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr_nonneg]
  have hz_abs : |Real.exp x - 1| < 1 := lt_of_le_of_lt (abs_exp_sub_one_le x) hr_lt
  have hlog_z :
      HasSum (fun k : ℕ ↦ (Real.exp x - 1) ^ (k + 1) / ((k : ℝ) + 1))
        (-Real.log (2 - Real.exp x)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hz_abs
    simpa [sub_sub, show (1 : ℝ) - (Real.exp x - 1) = 2 - Real.exp x by ring] using h
  have hlog_r :
      HasSum (fun k : ℕ ↦ r ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - r)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hr_abs
  let f : ℕ × ℕ → ℝ := fun p ↦
    (p.1.factorial : ℝ) * ((Nat.stirlingSecond p.2 (p.1 + 1) : ℝ) * x ^ p.2 / (p.2.factorial : ℝ))
  let g : ℕ × ℕ → ℝ := fun p ↦
    (p.1.factorial : ℝ) *
      ((Nat.stirlingSecond p.2 (p.1 + 1) : ℝ) * |x| ^ p.2 / (p.2.factorial : ℝ))
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦ by
    dsimp only [g]
    positivity
  have hf_col : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ f (k, n)) ((Real.exp x - 1) ^ (k + 1) / ((k : ℝ) + 1)) :=
    fun k ↦ hasSum_factorial_mul_stirlingSecond_div_factorial k x
  have hg_col : ∀ k : ℕ, HasSum (fun n : ℕ ↦ g (k, n)) (r ^ (k + 1) / ((k : ℝ) + 1)) := by
    intro k
    simpa [g, r] using hasSum_factorial_mul_stirlingSecond_div_factorial k |x|
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n : ℕ, g (k, n)) (-Real.log (1 - r)) :=
    hlog_r.congr_fun fun k ↦ (hg_col k).tsum_eq
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n : ℕ, f (k, n)) (-Real.log (2 - Real.exp x)) :=
    hlog_z.congr_fun fun k ↦ (hf_col k).tsum_eq
  have hrow (n : ℕ) :
      ∑' k : ℕ, f (k, n) = (harmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · dsimp only [f]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, ← mul_assoc, ← Finset.sum_mul]
      rw [harmonicStirlingSum_eq_sum_range, Nat.cast_sum]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [f]
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_of_le hk)]
      simp
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod
  rw [hcomm, hf_outer.tsum_eq] at hprod
  exact hprod.congr_fun fun n ↦ (hrow n).symm

/-- Convergent real exponential generating function for `shiftedHarmonicSum`:
$\sum_{n=0}^\infty G(n) \frac{x^n}{n!} = x - \log(2 - e^x)$ for $|x| < \log 2$. -/
theorem hasSum_shiftedHarmonicSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum (fun n : ℕ ↦ (shiftedHarmonicSum n : ℝ) * x ^ n / (n.factorial : ℝ))
      (x - Real.log (2 - Real.exp x)) := by
  have h1 : HasSum (fun n : ℕ ↦ if n = 1 then x else 0) x := hasSum_ite_eq 1 x
  have hsum := h1.add (hasSum_harmonicStirlingSum_div_factorial hx)
  refine (hsum.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by ring))
  rw [shiftedHarmonicSum_cast_eq (R := ℝ) n, add_mul, add_div]
  by_cases hn : n = 1
  · subst hn
    simp
  · simp [hn]

/-- `tsum` form of `hasSum_orderedBell_div_factorial` for $|x| < \log 2$. -/
theorem tsum_orderedBell_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) = (2 - Real.exp x)⁻¹ :=
  (hasSum_orderedBell_div_factorial hx).tsum_eq

/-- `tsum` form of `hasSum_stirlingSecond_div_factorial` for $k \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem tsum_stirlingSecond_div_factorial (k : ℕ) (x : ℝ) :
    ∑' n : ℕ, (Nat.stirlingSecond n k : ℝ) * x ^ n / (n.factorial : ℝ) =
      (Real.exp x - 1) ^ k / (k.factorial : ℝ) :=
  (hasSum_stirlingSecond_div_factorial k x).tsum_eq

/-- `tsum` form of `hasSum_harmonicStirlingSum_div_factorial` for $|x| < \log 2$. -/
theorem tsum_harmonicStirlingSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (harmonicStirlingSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      -Real.log (2 - Real.exp x) :=
  (hasSum_harmonicStirlingSum_div_factorial hx).tsum_eq

/-- `tsum` form of `hasSum_shiftedHarmonicSum_div_factorial` for $|x| < \log 2$. -/
theorem tsum_shiftedHarmonicSum_div_factorial {x : ℝ} (hx : |x| < Real.log 2) :
    ∑' n : ℕ, (shiftedHarmonicSum n : ℝ) * x ^ n / (n.factorial : ℝ) =
      x - Real.log (2 - Real.exp x) :=
  (hasSum_shiftedHarmonicSum_div_factorial hx).tsum_eq

/-- Derivative of the shifted harmonic exponential generating function on $(-\infty, \log 2)$:
$\frac{\mathrm{d}}{\mathrm{d}x} \bigl(x - \log(2 - e^x)\bigr) = \frac{2}{2 - e^x}$. -/
theorem hasDerivAt_shiftedHarmonicEGF {x : ℝ} (hx : x < Real.log 2) :
    HasDerivAt (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) (2 / (2 - Real.exp x)) x := by
  have hexp_lt : Real.exp x < 2 := by
    calc
      Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
      _ = 2 := Real.exp_log two_pos
  have hdenom_ne : 2 - Real.exp x ≠ 0 := sub_ne_zero.mpr hexp_lt.ne'
  have hsub : HasDerivAt (fun t : ℝ ↦ 2 - Real.exp t) (-Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_sub 2
  have hlog :
      HasDerivAt (fun t : ℝ ↦ Real.log (2 - Real.exp t)) (-Real.exp x / (2 - Real.exp x)) x :=
    hsub.log hdenom_ne
  refine ((hasDerivAt_id x).sub hlog).congr_deriv ?_
  field_simp [hdenom_ne]
  ring

/-- `deriv` form of `hasDerivAt_shiftedHarmonicEGF` expressed as $2 (2 - e^x)^{-1}$. -/
theorem deriv_shiftedHarmonicEGF {x : ℝ} (hx : x < Real.log 2) :
    deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x = 2 * (2 - Real.exp x)⁻¹ := by
  rw [(hasDerivAt_shiftedHarmonicEGF hx).deriv, div_eq_mul_inv]

/-- Analytic equality $\mathcal{G}'(x) = 2 \mathcal{B}(x)$ for $|x| < \log 2$. -/
theorem deriv_shiftedHarmonicEGF_eq_two_mul_tsum {x : ℝ} (hx : |x| < Real.log 2) :
    deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) x =
      2 * ∑' n : ℕ, (Nat.orderedBell n : ℝ) * x ^ n / (n.factorial : ℝ) := by
  have hx_lt : x < Real.log 2 := lt_of_le_of_lt (le_abs_self x) hx
  rw [deriv_shiftedHarmonicEGF hx_lt, tsum_orderedBell_div_factorial hx]

/-- Non-vacuity and concrete separation witness for the formal and analytic generating functions
and the `n = 4` harmonic Stirling identity `H(4) = 2 B(3)`. -/
theorem exists_generatingFunctions_witness :
    Nontrivial ℚ⟦X⟧ ∧
      Nontrivial ℝ ∧
      0 < Real.log 2 ∧
      orderedBellSeries ℚ ≠ 0 ∧
      shiftedHarmonicSeries ℚ ≠ harmonicSeries ℚ ∧
      harmonicStirlingSum 4 = 2 * Nat.orderedBell 3 ∧
      deriv (fun t : ℝ ↦ t - Real.log (2 - Real.exp t)) 0 = 2 := by
  refine ⟨inferInstance, inferInstance, Real.log_pos one_lt_two, ?_, ?_, ?_, ?_⟩
  · intro h
    have hc := congrArg PowerSeries.constantCoeff h
    simp at hc
  · intro h
    have hc := congrArg (PowerSeries.coeff 1) h
    simp [shiftedHarmonicSum_one, harmonicStirlingSum_one] at hc
  · rw [harmonicStirlingSum_eq_two_mul_orderedBell (by omega)]
  · rw [deriv_shiftedHarmonicEGF (Real.log_pos one_lt_two)]
    norm_num

end RealAnalytic

end Papers.arxiv_2109_12705
