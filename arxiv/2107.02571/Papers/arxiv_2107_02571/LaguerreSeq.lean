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

public import Papers.arxiv_2107_02571.Basic
public import Papers.arxiv_2107_02571.Derivatives
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Derivatives of Degenerate Laguerre-Type Polynomials

This module formalizes Section 4 of Kim, Dolgy, Kim, Kim, and Park, *A note on degenerate
generalized Laguerre polynomials and Lah numbers* (`arXiv:2107.02571`), together with the
specializations at $A(t) = (1 - t)^{-(\alpha + 1)}$ (`degGenLaguerre`) and non-vacuity and
source-errata counterexample witnesses.

## Main declarations

* `Papers.arxiv_2107_02571.degLaguerreSeq`,
  `Papers.arxiv_2107_02571.degLaguerreSeq_def`: polynomial sequence
  $y_{n,\lambda}(X) \in K[X]$ defined as the `n`-th coefficient of
  $A(t)\, e_\lambda(-X t / (1 - t))$.
* `Papers.arxiv_2107_02571.degLaguerreSeqGenSeries`,
  `Papers.arxiv_2107_02571.coeff_degLaguerreSeqGenSeries`: generating series
  $F_\lambda(X, t) = A(t)\, e_\lambda(-X t / (1 - t))$ in `(K[X])⟦X⟧` and coefficient identity.
* `Papers.arxiv_2107_02571.degLaguerreSeq_zero`,
  `Papers.arxiv_2107_02571.degLaguerreSeq_eq_degGenLaguerre`: constant-term characterization
  $y_{0,\lambda}(X) = A(0)$ and specialization $y_{n,\lambda}(X) = L_{n,\lambda}^{(\alpha)}(X)$
  when $A(t) = (1 - t)^{-(\alpha + 1)}$.
* `Papers.arxiv_2107_02571.deriv_degLaguerreSeq_recurrence`,
  `Papers.arxiv_2107_02571.deriv_degLaguerreSeq_eq_sum` (Theorem 7, generalized to any formal
  series `A : K⟦X⟧`): for $n \ge 1$,
  $(y_{n,\lambda})'(X) = (1 + \lambda X) (y_{n-1,\lambda})'(X) - y_{n-1,\lambda}(X)$ and
  $(y_{n,\lambda})'(X) = -\sum_{k=1}^n \sum_{l=1}^k \binom{k-1}{k-l} \lambda^{l-1} X^{l-1}
  y_{n-k,\lambda}(X)$.
* `Papers.arxiv_2107_02571.deriv_degGenLaguerre_recurrence`,
  `Papers.arxiv_2107_02571.deriv_degGenLaguerre_eq_sum` (Corollary 8): specializations to
  $L_{n,\lambda}^{(\alpha)}(X)$.
* `Papers.arxiv_2107_02571.exists_degLaguerreSeq_witness`: non-vacuity witness checking the
  invertibility hypothesis and Theorem 7 identities for $A(t) = (1 + t)(1 - t)^{-1}$.

## Source correspondence

* `main.tex` (arXiv:2107.02571, Section 4, lines 318--391):
  - Eq. (21) & lines 323--324: `degLaguerreSeq`, `degLaguerreSeq_def`,
    `degLaguerreSeqGenSeries`, `coeff_degLaguerreSeqGenSeries`, `degLaguerreSeq_zero`.
  - Eqs. (22)--(28) & Theorem 7: `deriv_degLaguerreSeqGenSeries`,
    `deriv_degLaguerreSeq_recurrence`, `deriv_degLaguerreSeq_eq_sum` (generalizing the theorem
    from invertible `A` to arbitrary `A : K⟦X⟧`).
  - Eq. (29) & Corollary 8: `degLaguerreSeq_eq_degGenLaguerre`,
    `deriv_degGenLaguerre_recurrence`, `deriv_degGenLaguerre_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2107_02571

open Finset Polynomial
open scoped Nat PowerSeries

/-! ### Section 1: Polynomial Derivative on `(K[X])⟦X⟧` -/

section PolynomialDerivativeSeries

/-- Coefficient-wise polynomial derivative on `(K[X])⟦X⟧`, representing $\partial_X$ on formal
power series in $t$ with polynomial coefficients in $X$. -/
noncomputable def polyDerivSeries {K : Type*} [CommRing K] (F : (K[X])⟦X⟧) : (K[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).derivative

@[simp]
theorem coeff_polyDerivSeries {K : Type*} [CommRing K] (F : (K[X])⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (polyDerivSeries F) = (PowerSeries.coeff n F).derivative :=
  PowerSeries.coeff_mk n _

private lemma polyDerivSeries_add {K : Type*} [CommRing K] (F G : (K[X])⟦X⟧) :
    polyDerivSeries (F + G) = polyDerivSeries F + polyDerivSeries G := by
  ext n
  simp [map_add]

private lemma polyDerivSeries_sub {K : Type*} [CommRing K] (F G : (K[X])⟦X⟧) :
    polyDerivSeries (F - G) = polyDerivSeries F - polyDerivSeries G := by
  ext n
  simp [map_sub]

private lemma polyDerivSeries_mul {K : Type*} [CommRing K] (F G : (K[X])⟦X⟧) :
    polyDerivSeries (F * G) = polyDerivSeries F * G + F * polyDerivSeries G := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_polyDerivSeries, PowerSeries.coeff_mul, map_sum, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [derivative_mul]

private lemma polyDerivSeries_map_C {K : Type*} [CommRing K] (A : K⟦X⟧) :
    polyDerivSeries (A.map (Polynomial.C : K →+* K[X])) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp

private lemma polyDerivSeries_C {K : Type*} [CommRing K] (p : K[X]) :
    polyDerivSeries (PowerSeries.C p) = PowerSeries.C p.derivative := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n <;> simp

private lemma polyDerivSeries_X {K : Type*} [CommRing K] :
    polyDerivSeries (PowerSeries.X : (K[X])⟦X⟧) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | (_ | n) <;> simp [PowerSeries.coeff_X]

private lemma polyDerivSeries_pow {K : Type*} [CommRing K] (u : (K[X])⟦X⟧) (m : ℕ) :
    polyDerivSeries (u ^ m) = (m : (K[X])⟦X⟧) * u ^ (m - 1) * polyDerivSeries u := by
  induction m with
  | zero =>
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | n <;> simp
  | succ m ih =>
    rw [pow_succ, polyDerivSeries_mul, ih]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      push_cast
      ring

private lemma coeff_pow_eq_zero_of_const_zero {S : Type*} [CommRing S] {u : S⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) :
    ∀ {m n : ℕ}, n < m → PowerSeries.coeff n (u ^ m) = 0
  | 0, _, h => by omega
  | m + 1, 0, _ => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hu, zero_pow (Nat.succ_ne_zero m)]
  | m + 1, n + 1, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_zero]
    · have hp1 : p.1 < m := by omega
      rw [coeff_pow_eq_zero_of_const_zero hu hp1, zero_mul]

private lemma degenerateDescFactorial_succ_first {A : Type*} [CommRing A] (lam x : A) (m : ℕ) :
    degenerateDescFactorial lam x (m + 1) =
      x * degenerateDescFactorial lam (x - lam) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ, ih, degenerateDescFactorial_succ]
    push_cast
    ring

private lemma polyDerivSeries_subst_degExp_negX {K : Type*} [Field K] [CharZero K] (lam : K) :
    let u : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X *
      (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)
    polyDerivSeries ((PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst u) =
      (PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)).subst u *
        polyDerivSeries u := by
  intro u
  set f : (K[X])⟦X⟧ := PowerSeries.degExp (Polynomial.C lam) (1 : K[X])
  set g : (K[X])⟦X⟧ := PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)
  have hu_const : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu_const
  have hf_const : ∀ n : ℕ, (PowerSeries.coeff n f).derivative = 0 := by
    intro n
    dsimp only [f]
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, ← (Polynomial.C : K →+* K[X]).map_one,
      ← RingHom.map_degenerateDescFactorial (Polynomial.C : K →+* K[X]),
      show (algebraMap ℚ (K[X])) (n ! : ℚ)⁻¹ = Polynomial.C (algebraMap ℚ K (n ! : ℚ)⁻¹) by rfl,
      ← map_mul, derivative_C]
  have hderiv_f : ∀ m : ℕ, ((m + 1 : ℕ) : K[X]) * PowerSeries.coeff (m + 1) f =
      PowerSeries.coeff m g := by
    intro m
    dsimp only [f, g]
    rw [PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, Nat.factorial_succ, Nat.cast_mul,
      mul_inv, Algebra.smul_def, Algebra.smul_def, map_mul]
    rw [degenerateDescFactorial_succ_first (Polynomial.C lam) (1 : K[X]) m, one_mul]
    have hinv : ((m + 1 : ℕ) : K[X]) * algebraMap ℚ K[X] ((m + 1 : ℕ) : ℚ)⁻¹ = 1 := by
      rw [← map_natCast (algebraMap ℚ K[X]) (m + 1), ← map_mul,
        mul_inv_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), map_one]
    calc
      ((m + 1 : ℕ) : K[X]) *
          (algebraMap ℚ K[X] ((m + 1 : ℕ) : ℚ)⁻¹ *
            algebraMap ℚ K[X] (m ! : ℚ)⁻¹ *
            degenerateDescFactorial (Polynomial.C lam) (1 - Polynomial.C lam) m) =
        (((m + 1 : ℕ) : K[X]) * algebraMap ℚ K[X] ((m + 1 : ℕ) : ℚ)⁻¹) *
          (algebraMap ℚ K[X] (m ! : ℚ)⁻¹ *
            degenerateDescFactorial (Polynomial.C lam) (1 - Polynomial.C lam) m) := by ring
      _ = algebraMap ℚ K[X] (m ! : ℚ)⁻¹ *
            degenerateDescFactorial (Polynomial.C lam) (1 - Polynomial.C lam) m := by
        rw [hinv, one_mul]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_polyDerivSeries, PowerSeries.coeff_mul]
  have hf_subst : PowerSeries.coeff n (f.subst u) =
      ∑ m ∈ range (n + 1), PowerSeries.coeff m f * PowerSeries.coeff n (u ^ m) := by
    rw [PowerSeries.coeff_subst' hu, ← finsum_eq_sum_of_support_subset]
    · refine finsum_congr fun m ↦ ?_
      simp [smul_eq_mul]
    · intro m hm
      rw [mem_coe, mem_range]
      by_contra hlt
      have hnm : n < m := by omega
      have hzero : PowerSeries.coeff n (u ^ m) = 0 := coeff_pow_eq_zero_of_const_zero hu_const hnm
      rw [Function.mem_support] at hm
      simp [hzero] at hm
  have hg_subst : ∀ k ≤ n, PowerSeries.coeff k (g.subst u) =
      ∑ m ∈ range (n + 1), PowerSeries.coeff m g * PowerSeries.coeff k (u ^ m) := by
    intro k hk
    rw [PowerSeries.coeff_subst' hu, ← finsum_eq_sum_of_support_subset]
    · refine finsum_congr fun m ↦ ?_
      simp [smul_eq_mul]
    · intro m hm
      rw [mem_coe, mem_range]
      by_contra hlt
      have hkm : k < m := by omega
      have hzero : PowerSeries.coeff k (u ^ m) = 0 := coeff_pow_eq_zero_of_const_zero hu_const hkm
      rw [Function.mem_support] at hm
      simp [hzero] at hm
  rw [hf_subst, map_sum]
  have hL :
      ∑ m ∈ range (n + 1),
          (PowerSeries.coeff m f * PowerSeries.coeff n (u ^ m)).derivative =
        ∑ m ∈ range (n + 1),
          PowerSeries.coeff m f * PowerSeries.coeff n (polyDerivSeries (u ^ m)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [derivative_mul, hf_const m, zero_mul, zero_add, coeff_polyDerivSeries]
  have hL' :
      ∑ m ∈ range (n + 1),
          PowerSeries.coeff m f * PowerSeries.coeff n (polyDerivSeries (u ^ m)) =
        ∑ m ∈ range n,
          PowerSeries.coeff (m + 1) f *
            ∑ p ∈ antidiagonal n,
              PowerSeries.coeff p.1 (((m + 1 : ℕ) : (K[X])⟦X⟧) * u ^ m) *
                PowerSeries.coeff p.2 (polyDerivSeries u) := by
    rw [Finset.sum_range_succ']
    have h0 : PowerSeries.coeff 0 f * PowerSeries.coeff n (polyDerivSeries (u ^ 0)) = 0 := by
      rw [pow_zero]
      have hz : polyDerivSeries (1 : (K[X])⟦X⟧) = 0 := by
        refine PowerSeries.ext fun k ↦ ?_
        rcases k with _ | k <;> simp
      simp [hz]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [polyDerivSeries_pow, PowerSeries.coeff_mul]
    simp
  have hR :
      ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (g.subst u) * PowerSeries.coeff p.2 (polyDerivSeries u) =
        ∑ p ∈ antidiagonal n,
          (∑ m ∈ range (n + 1), PowerSeries.coeff m g * PowerSeries.coeff p.1 (u ^ m)) *
            PowerSeries.coeff p.2 (polyDerivSeries u) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ n := (mem_antidiagonal.mp hp) ▸ Nat.le_add_right p.1 p.2
    rw [hg_subst p.1 hp1]
  have hR' :
      ∑ p ∈ antidiagonal n,
          (∑ m ∈ range (n + 1), PowerSeries.coeff m g * PowerSeries.coeff p.1 (u ^ m)) *
            PowerSeries.coeff p.2 (polyDerivSeries u) =
        ∑ p ∈ antidiagonal n,
          (∑ m ∈ range n, PowerSeries.coeff m g * PowerSeries.coeff p.1 (u ^ m)) *
            PowerSeries.coeff p.2 (polyDerivSeries u) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_range_succ, add_mul]
    have hlast :
        PowerSeries.coeff n g * PowerSeries.coeff p.1 (u ^ n) *
            PowerSeries.coeff p.2 (polyDerivSeries u) = 0 := by
      have hp_eq := mem_antidiagonal.mp hp
      rcases eq_or_ne p.2 0 with hp2 | hp2
      · rw [hp2, coeff_polyDerivSeries, PowerSeries.coeff_zero_eq_constantCoeff, hu_const,
          derivative_zero, mul_zero]
      · have hp1 : p.1 < n := by omega
        rw [coeff_pow_eq_zero_of_const_zero hu_const hp1, mul_zero, zero_mul]
    rw [hlast, add_zero]
  rw [hL, hL', hR, hR']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hc : PowerSeries.coeff p.1 (((m + 1 : ℕ) : (K[X])⟦X⟧) * u ^ m) =
      ((m + 1 : ℕ) : K[X]) * PowerSeries.coeff p.1 (u ^ m) := by
    rw [← map_natCast PowerSeries.C (m + 1), PowerSeries.coeff_C_mul]
  rw [hc, ← hderiv_f m]
  ring

end PolynomialDerivativeSeries

/-! ### Section 2: Degenerate Laguerre-Type Sequence and Theorem 7 -/

section DegLaguerreSeq

variable (K : Type*) [Field K] [CharZero K]

/-- Formal generating series
$F_\lambda(X, t) = A(t)\, e_\lambda\!\left(-X \frac{t}{1 - t}\right) \in
(K[X])\llbracket X \rrbracket$
for the degenerate Laguerre-type sequence $y_{n,\lambda}(X)$. -/
noncomputable def degLaguerreSeqGenSeries (A : K⟦X⟧) (lam : K) : (K[X])⟦X⟧ :=
  A.map (Polynomial.C : K →+* K[X]) *
    (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
      (-PowerSeries.C Polynomial.X * (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val))

/-- Definitional unfolding of `degLaguerreSeqGenSeries`. -/
theorem degLaguerreSeqGenSeries_def (A : K⟦X⟧) (lam : K) :
    degLaguerreSeqGenSeries K A lam =
      A.map (Polynomial.C : K →+* K[X]) *
        (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
          (-PowerSeries.C Polynomial.X *
            (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)) :=
  rfl

/-- The degenerate Laguerre-type polynomial sequence $y_{n,\lambda}(X) \in K[X]$ associated to
$A(t) \in K\llbracket X \rrbracket$, defined as the `n`-th coefficient of
$A(t)\, e_\lambda(-X t / (1 - t))$. -/
noncomputable def degLaguerreSeq (A : K⟦X⟧) (lam : K) (n : ℕ) : K[X] :=
  PowerSeries.coeff n (degLaguerreSeqGenSeries K A lam)

/-- Definitional unfolding of `degLaguerreSeq`. -/
theorem degLaguerreSeq_def (A : K⟦X⟧) (lam : K) (n : ℕ) :
    degLaguerreSeq K A lam n = PowerSeries.coeff n (degLaguerreSeqGenSeries K A lam) :=
  rfl

/-- Coefficient identity for `degLaguerreSeqGenSeries`:
`PowerSeries.coeff n (degLaguerreSeqGenSeries K A lam) = degLaguerreSeq K A lam n`. -/
@[simp, grind =]
theorem coeff_degLaguerreSeqGenSeries (A : K⟦X⟧) (lam : K) (n : ℕ) :
    PowerSeries.coeff n (degLaguerreSeqGenSeries K A lam) = degLaguerreSeq K A lam n :=
  rfl

/-- Constant-term characterization: $y_{0,\lambda}(X) = A(0)$. -/
@[simp]
theorem degLaguerreSeq_zero (A : K⟦X⟧) (lam : K) :
    degLaguerreSeq K A lam 0 = Polynomial.C (PowerSeries.constantCoeff A) := by
  rw [degLaguerreSeq, degLaguerreSeqGenSeries_def, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul]
  have hsub : PowerSeries.constantCoeff
      ((PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst
        (-PowerSeries.C Polynomial.X *
          (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))]
    have hzero : ∀ m : ℕ, m ≠ 0 →
        PowerSeries.coeff m (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])) •
          PowerSeries.coeff 0 ((-PowerSeries.C Polynomial.X *
            (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)) ^ m) = 0 := by
      intro m hm
      rw [coeff_pow_eq_zero_of_const_zero (by simp) (Nat.pos_of_ne_zero hm), smul_zero]
    rw [finsum_eq_single _ 0 hzero]
    simp
  rw [hsub, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Specialization at $A(t) = (1 - t)^{-(\alpha + 1)}$:
`degLaguerreSeq K (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))) lam n`
equals `degGenLaguerre K lam α n`. -/
theorem degLaguerreSeq_eq_degGenLaguerre (lam α : K) (n : ℕ) :
    degLaguerreSeq K (PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1))))
        lam n =
      degGenLaguerre K lam α n := by
  rw [degLaguerreSeq, degLaguerreSeqGenSeries_def, ← degGenLaguerreGenSeries_def,
    coeff_degGenLaguerreGenSeries]

private lemma one_sub_X_mul_invOneSubPow_one {S : Type*} [CommRing S] :
    (1 - PowerSeries.X) * (PowerSeries.invOneSubPow S 1).val = (1 : S⟦X⟧) := by
  have h := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val S 0 1
  simpa [PowerSeries.invOneSubPow_zero] using h

private lemma degExp_one_sub_lam_mul_factor (lam : K) :
    let u : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X *
      (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)
    (1 + PowerSeries.C (Polynomial.C lam) * u) *
        (PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)).subst u =
      (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst u := by
  intro u
  have hu_const : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu_const
  have hdeg_lam :
      PowerSeries.degExp (Polynomial.C lam) (Polynomial.C lam) =
        1 + PowerSeries.C (Polynomial.C lam) * PowerSeries.X := by
    refine PowerSeries.ext fun k ↦ ?_
    rcases k with _ | (_ | k)
    · simp
    · simp [Algebra.smul_def]
    · simp only [PowerSeries.coeff_degExp, Algebra.smul_def, map_add, PowerSeries.coeff_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, zero_add]
      have h0 : degenerateDescFactorial (Polynomial.C lam) (Polynomial.C lam) (k + 2) = 0 := by
        rw [degenerateDescFactorial_def]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k + 2)) ?_
        simp
      have hne : k + 1 + 1 ≠ 1 := by omega
      rw [h0, mul_zero, ite_eq_right hne, mul_zero]
  have hadd :
      PowerSeries.degExp (Polynomial.C lam) (Polynomial.C lam) *
          PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam) =
        PowerSeries.degExp (Polynomial.C lam) (1 : K[X]) := by
    rw [← PowerSeries.degExp_add, add_sub_cancel]
  have hsubst := congrArg (PowerSeries.substAlgHom hu) hadd
  simp only [PowerSeries.coe_substAlgHom, map_mul, hdeg_lam, map_add, map_one,
    PowerSeries.substAlgHom_X] at hsubst
  have hC : PowerSeries.subst u (PowerSeries.C (Polynomial.C lam)) =
      PowerSeries.C (Polynomial.C lam) := by
    simp [PowerSeries.subst_C]
    rfl
  rwa [hC] at hsubst

private lemma polyDerivSeries_degExp_negX_eq (lam : K) :
    let u : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X *
      (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)
    let E : (K[X])⟦X⟧ := (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst u
    (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
        polyDerivSeries E =
      -PowerSeries.X * E := by
  intro u E
  have hderiv : polyDerivSeries E =
      (PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)).subst u *
        polyDerivSeries u :=
    polyDerivSeries_subst_degExp_negX lam
  have hdu : polyDerivSeries u =
      -(PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val) := by
    dsimp only [u]
    rw [polyDerivSeries_mul, polyDerivSeries_mul, polyDerivSeries_X, zero_mul, zero_add,
      show polyDerivSeries (PowerSeries.invOneSubPow (K[X]) 1).val = 0 by
        refine PowerSeries.ext fun n ↦ ?_
        simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose],
      mul_zero]
    have hneg : (-PowerSeries.C Polynomial.X : (K[X])⟦X⟧) = PowerSeries.C (-Polynomial.X) := by
      simp
    rw [show polyDerivSeries (-PowerSeries.C Polynomial.X) = -1 by
      rw [hneg, polyDerivSeries_C, derivative_neg, derivative_X, map_neg, map_one]]
    ring
  have hfac_u : (1 - PowerSeries.X) * (1 + PowerSeries.C (Polynomial.C lam) * u) =
      1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X := by
    have hu1 : (1 - PowerSeries.X) * u = -PowerSeries.C Polynomial.X * PowerSeries.X := by
      dsimp only [u]
      calc
        (1 - PowerSeries.X) *
            (-PowerSeries.C Polynomial.X *
              (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)) =
          -PowerSeries.C Polynomial.X * PowerSeries.X *
            ((1 - PowerSeries.X) * (PowerSeries.invOneSubPow (K[X]) 1).val) := by ring
        _ = -PowerSeries.C Polynomial.X * PowerSeries.X * 1 := by
          rw [one_sub_X_mul_invOneSubPow_one]
        _ = -PowerSeries.C Polynomial.X * PowerSeries.X := mul_one _
    calc
      (1 - PowerSeries.X) * (1 + PowerSeries.C (Polynomial.C lam) * u) =
        (1 - PowerSeries.X) + PowerSeries.C (Polynomial.C lam) * ((1 - PowerSeries.X) * u) := by
          ring
      _ = (1 - PowerSeries.X) +
          PowerSeries.C (Polynomial.C lam) * (-PowerSeries.C Polynomial.X * PowerSeries.X) := by
          rw [hu1]
      _ = 1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X := by
          rw [map_add, map_one, map_mul]
          ring
  calc
    (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
        polyDerivSeries E =
      ((1 - PowerSeries.X) * (1 + PowerSeries.C (Polynomial.C lam) * u)) *
        ((PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)).subst u *
          (-(PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val))) := by
        rw [hfac_u, hderiv, hdu]
    _ = -PowerSeries.X *
          ((1 - PowerSeries.X) * (PowerSeries.invOneSubPow (K[X]) 1).val) *
          ((1 + PowerSeries.C (Polynomial.C lam) * u) *
            (PowerSeries.degExp (Polynomial.C lam) (1 - Polynomial.C lam)).subst u) := by
        ring
    _ = -PowerSeries.X * E := by
        rw [one_sub_X_mul_invOneSubPow_one, mul_one, degExp_one_sub_lam_mul_factor]

/-- Generating-series partial differential identity:
$(1 - (1 + \lambda X) t) \frac{\partial}{\partial X} F_\lambda(X, t) = -t\, F_\lambda(X, t)$. -/
theorem deriv_degLaguerreSeqGenSeries (A : K⟦X⟧) (lam : K) :
    (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
        polyDerivSeries (degLaguerreSeqGenSeries K A lam) =
      -PowerSeries.X * degLaguerreSeqGenSeries K A lam := by
  set u : (K[X])⟦X⟧ := -PowerSeries.C Polynomial.X *
    (PowerSeries.X * (PowerSeries.invOneSubPow (K[X]) 1).val)
  set E : (K[X])⟦X⟧ := (PowerSeries.degExp (Polynomial.C lam) (1 : K[X])).subst u
  have hF : polyDerivSeries (degLaguerreSeqGenSeries K A lam) =
      A.map (Polynomial.C : K →+* K[X]) * polyDerivSeries E := by
    rw [degLaguerreSeqGenSeries_def, polyDerivSeries_mul, polyDerivSeries_map_C, zero_mul,
      zero_add]
  calc
    (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
        polyDerivSeries (degLaguerreSeqGenSeries K A lam) =
      A.map (Polynomial.C : K →+* K[X]) *
        ((1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
          polyDerivSeries E) := by
        rw [hF]
        ring
    _ = A.map (Polynomial.C : K →+* K[X]) * (-PowerSeries.X * E) := by
        rw [polyDerivSeries_degExp_negX_eq]
    _ = -PowerSeries.X * degLaguerreSeqGenSeries K A lam := by
        rw [degLaguerreSeqGenSeries_def]
        ring

/-- Differential-difference recurrence for `degLaguerreSeq`: for any formal power series `A`
(in particular, any invertible series `IsUnit (PowerSeries.constantCoeff A)`) and any $n \ge 1$,
$\frac{d}{dX} y_{n,\lambda}(X) = (1 + \lambda X) \frac{d}{dX} y_{n-1,\lambda}(X) -
y_{n-1,\lambda}(X)$. -/
theorem deriv_degLaguerreSeq_recurrence (A : K⟦X⟧) (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (degLaguerreSeq K A lam n).derivative =
      (1 + Polynomial.C lam * Polynomial.X) * (degLaguerreSeq K A lam (n - 1)).derivative -
        degLaguerreSeq K A lam (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpde := congrArg (PowerSeries.coeff (m + 1)) (deriv_degLaguerreSeqGenSeries K A lam)
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    neg_mul, map_neg, PowerSeries.coeff_succ_X_mul, coeff_polyDerivSeries,
    coeff_polyDerivSeries, coeff_degLaguerreSeqGenSeries, coeff_degLaguerreSeqGenSeries] at hpde
  change (degLaguerreSeq K A lam (m + 1)).derivative =
    (1 + Polynomial.C lam * Polynomial.X) * (degLaguerreSeq K A lam m).derivative -
      degLaguerreSeq K A lam m
  exact sub_eq_iff_eq_add.mp hpde |>.trans (by ring)

omit [CharZero K] in
private lemma inv_one_sub_C_add_mul_X_eq_sum (lam : K) :
    let p : K[X] := 1 + Polynomial.C lam * Polynomial.X
    let S : (K[X])⟦X⟧ := PowerSeries.mk fun k ↦
      if k = 0 then 0 else ∑ l ∈ Icc 1 k,
        ((k - 1).choose (k - l) : K[X]) * (Polynomial.C lam) ^ (l - 1) *
          Polynomial.X ^ (l - 1)
    (1 - PowerSeries.C p * PowerSeries.X) * (-S) = -PowerSeries.X := by
  intro p S
  have hp_sub : (1 - PowerSeries.C p * PowerSeries.X) =
      (1 - PowerSeries.X) - PowerSeries.C (Polynomial.C lam * Polynomial.X) * PowerSeries.X := by
    dsimp only [p]
    rw [map_add, map_one]
    ring
  have hS_eq : S = PowerSeries.mk fun k ↦
      ∑ l ∈ Icc 1 k, ((k - 1).choose (k - l) : K[X]) *
        (Polynomial.C lam * Polynomial.X) ^ (l - 1) := by
    refine PowerSeries.ext fun k ↦ ?_
    rcases k with _ | k
    · simp only [S, PowerSeries.coeff_mk, ↓reduceIte, Nat.lt_one_iff,
        Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
    · simp only [S, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_pow]
      ring
  refine PowerSeries.ext fun k ↦ ?_
  rw [mul_neg, map_neg, map_neg, neg_inj, mul_comm (1 - PowerSeries.C p * PowerSeries.X) S,
    hS_eq, hp_sub, mul_sub, mul_sub, mul_one, ← mul_assoc]
  rcases k with _ | k
  · simp
  · rw [map_sub, map_sub, mul_comm _ PowerSeries.X, mul_comm _ PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases k with _ | k
    · simp
    · have h0 : (if k + 1 + 1 = 1 then (1 : K[X]) else 0) = 0 := by simp
      rw [h0]
      set q : K[X] := Polynomial.C lam * Polynomial.X
      have hIcc1 : Icc 1 (k + 2) = (range (k + 2)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext m
        simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      have hIcc2 : Icc 1 (k + 1) = (range (k + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext m
        simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc1, hIcc2, Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_succ_eq_sub]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero,
        Nat.sub_self, Nat.sub_zero, Finset.sum_mul]
      have h1 :
          ∑ j ∈ range (k + 1), (k.choose (k - j) : K[X]) * q ^ j * q =
            ∑ j ∈ range (k + 1), (k.choose (k - j) : K[X]) * q ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]
        ring
      rw [h1, Finset.sum_range_succ (f := fun j ↦ (k.choose (k - j) : K[X]) * q ^ (j + 1))]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [Finset.sum_range_succ' (f := fun j ↦ (k.choose (k - j) : K[X]) * q ^ j)]
      simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
      have hpasc : ∀ j ∈ range k,
          ((k + 1).choose (k - j) : K[X]) =
            (k.choose (k - (j + 1)) : K[X]) + (k.choose (k - j) : K[X]) := by
        intro j hj
        have hjk : j < k := mem_range.mp hj
        have hkj : k - j = (k - (j + 1)) + 1 := by omega
        rw [hkj, Nat.choose_succ_succ]
        push_cast
        ring
      have hsum_eq :
          ∑ j ∈ range k, ((k + 1).choose (k - j) : K[X]) * q ^ (j + 1) =
            ∑ j ∈ range k, (k.choose (k - (j + 1)) : K[X]) * q ^ (j + 1) +
              ∑ j ∈ range k, (k.choose (k - j) : K[X]) * q ^ (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hpasc j hj, add_mul]
      have hsub_eq : ∀ j ∈ range k, k + 1 - (j + 1) = k - j := fun _ _ ↦ by omega
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsub_eq j hj], hsum_eq]
      ring

/-- Explicit derivative sum expansion for `degLaguerreSeq`: for any formal power series `A`
(in particular, any invertible series `IsUnit (PowerSeries.constantCoeff A)`) and any $n \ge 1$,
$\frac{d}{dX} y_{n,\lambda}(X) = -\sum_{k=1}^n \sum_{l=1}^k \binom{k-1}{k-l} \lambda^{l-1} X^{l-1}
y_{n-k,\lambda}(X)$. -/
theorem deriv_degLaguerreSeq_eq_sum (A : K⟦X⟧) (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    (degLaguerreSeq K A lam n).derivative =
      -∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k,
        ((k - 1).choose (k - l) : K[X]) * Polynomial.C (lam ^ (l - 1)) *
          Polynomial.X ^ (l - 1) * degLaguerreSeq K A lam (n - k) := by
  let S : (K[X])⟦X⟧ := PowerSeries.mk fun k ↦
    if k = 0 then 0 else ∑ l ∈ Icc 1 k,
      ((k - 1).choose (k - l) : K[X]) * (Polynomial.C lam) ^ (l - 1) *
        Polynomial.X ^ (l - 1)
  have hS : (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) * (-S) =
      -PowerSeries.X := inv_one_sub_C_add_mul_X_eq_sum K lam
  have hunit :
      IsUnit (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hpde := deriv_degLaguerreSeqGenSeries K A lam
  have hmul :
      (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
          polyDerivSeries (degLaguerreSeqGenSeries K A lam) =
        (1 - PowerSeries.C (1 + Polynomial.C lam * Polynomial.X) * PowerSeries.X) *
          ((-S) * degLaguerreSeqGenSeries K A lam) := by
    rw [hpde, ← mul_assoc, hS]
  have hseries : polyDerivSeries (degLaguerreSeqGenSeries K A lam) =
      (-S) * degLaguerreSeqGenSeries K A lam :=
    hunit.mul_left_cancel hmul
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [coeff_polyDerivSeries, coeff_degLaguerreSeqGenSeries, neg_mul, map_neg,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Nat.sub_add_cancel hn, Finset.sum_range_succ'] at hcoeff
  have h0 :
      PowerSeries.coeff 0 S * PowerSeries.coeff (n - 1 + 1 - 0) (degLaguerreSeqGenSeries K A lam) =
        0 := by
    simp [S]
  rw [h0, add_zero] at hcoeff
  have hIcc : Icc 1 (n - 1 + 1) = (range (n - 1 + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [← Nat.sub_add_cancel hn, hcoeff, hIcc, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, S, PowerSeries.coeff_mk, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceIte, coeff_degLaguerreSeqGenSeries, Finset.sum_mul,
    Nat.sub_add_cancel hn]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Polynomial.C_pow]

/-- Differential-difference recurrence specialized to `degGenLaguerre`:
for any $n \ge 1$,
$\frac{d}{dX} L_{n,\lambda}^{(\alpha)}(X) =
(1 + \lambda X) \frac{d}{dX} L_{n-1,\lambda}^{(\alpha)}(X) - L_{n-1,\lambda}^{(\alpha)}(X)$. -/
theorem deriv_degGenLaguerre_recurrence (lam α : K) {n : ℕ} (hn : 1 ≤ n) :
    (degGenLaguerre K lam α n).derivative =
      (1 + Polynomial.C lam * Polynomial.X) * (degGenLaguerre K lam α (n - 1)).derivative -
        degGenLaguerre K lam α (n - 1) := by
  let A : K⟦X⟧ := PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))
  have h := deriv_degLaguerreSeq_recurrence K A lam hn
  dsimp only [A] at h
  rw [degLaguerreSeq_eq_degGenLaguerre, degLaguerreSeq_eq_degGenLaguerre] at h
  exact h

/-- Explicit derivative sum expansion specialized to `degGenLaguerre`:
for any $n \ge 1$,
$\frac{d}{dX} L_{n,\lambda}^{(\alpha)}(X) =
-\sum_{k=1}^n \sum_{l=1}^k \binom{k-1}{k-l} \lambda^{l-1} X^{l-1} L_{n-k,\lambda}^{(\alpha)}(X)$. -/
theorem deriv_degGenLaguerre_eq_sum (lam α : K) {n : ℕ} (hn : 1 ≤ n) :
    (degGenLaguerre K lam α n).derivative =
      -∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 k,
        ((k - 1).choose (k - l) : K[X]) * Polynomial.C (lam ^ (l - 1)) *
          Polynomial.X ^ (l - 1) * degGenLaguerre K lam α (n - k) := by
  let A : K⟦X⟧ := PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))
  have h := deriv_degLaguerreSeq_eq_sum K A lam hn
  dsimp only [A] at h
  simp only [degLaguerreSeq_eq_degGenLaguerre] at h
  exact h

end DegLaguerreSeq

/-! ### Section 3: Non-Vacuity Witness and Errata Counterexamples -/

section Witnesses

/-- Non-vacuity witness for `degLaguerreSeq` and its derivative formulas on the non-Laguerre
invertible series $A(t) = (1 + t)(1 - t)^{-1}$ over `ℚ` with $\lambda = 2$, $n = 2$. -/
theorem exists_degLaguerreSeq_witness :
    let A : ℚ⟦X⟧ := (1 + PowerSeries.X) * (PowerSeries.invOneSubPow ℚ 1).val
    Nontrivial ℚ ∧ IsUnit (PowerSeries.constantCoeff A) ∧
      degLaguerreSeq ℚ A 2 0 = 1 ∧
      (degLaguerreSeq ℚ A 2 2).derivative =
        (1 + Polynomial.C (2 : ℚ) * Polynomial.X) * (degLaguerreSeq ℚ A 2 1).derivative -
          degLaguerreSeq ℚ A 2 1 ∧
      (degLaguerreSeq ℚ A 2 2).derivative =
        -∑ k ∈ Icc 1 2, ∑ l ∈ Icc 1 k,
          ((k - 1).choose (k - l) : ℚ[X]) * Polynomial.C ((2 : ℚ) ^ (l - 1)) *
            Polynomial.X ^ (l - 1) * degLaguerreSeq ℚ A 2 (2 - k) := by
  let A : ℚ⟦X⟧ := (1 + PowerSeries.X) * (PowerSeries.invOneSubPow ℚ 1).val
  have hA : IsUnit (PowerSeries.constantCoeff A) := by
    have hc : PowerSeries.constantCoeff A = 1 := by
      simp [A, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    rw [hc]
    exact isUnit_one
  refine ⟨inferInstance, hA, ?_, deriv_degLaguerreSeq_recurrence ℚ A 2 (by decide),
    deriv_degLaguerreSeq_eq_sum ℚ A 2 (by decide)⟩
  rw [degLaguerreSeq_zero]
  have hc : PowerSeries.constantCoeff A = 1 := by
    simp [A, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  rw [hc, map_one]

/-- Counterexample showing that replacing $x / (1 - \lambda x)$ by $x / (1 - x)$ in the
$\alpha = -1$ Rodrigues identity fails at $\lambda = 2$, $x = 1/3$, $n = 1$ (where $x > 0$ and
$1 - \lambda x = 1/3 > 0$). -/
theorem erratum_eq12_counterexample :
    (0 : ℝ) < 1 / 3 ∧ (0 : ℝ) < 1 - (2 : ℝ) * (1 / 3) ∧
      (1 / 3 : ℝ) / ((1 ! : ℝ) * Real.degenerateExp 2 1 (-(1 / 3))) *
          iteratedDeriv 1 (fun u : ℝ ↦ Real.degenerateExp 2 1 (-u) * u ^ ((1 : ℝ) - 1))
            (1 / 3) ≠
        (degGenLaguerre ℝ 2 (-1) 1).eval ((1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) := by
  have hrod := rodrigues_degGenLaguerre_neg_one 2 (1 / 3) 1 (by norm_num) (by norm_num)
  have hfun : (fun u : ℝ ↦ Real.degenerateExp 2 1 (-u) * u ^ ((1 : ℝ) - 1)) =
      fun u : ℝ ↦ Real.degenerateExp 2 1 (-u) * u ^ (((1 : ℕ) : ℝ) - 1) := by
    ext u
    norm_num
  have h1 : (degGenLaguerre ℝ 2 (-1) 1).eval ((1 / 3 : ℝ) / (1 - 2 * (1 / 3))) = -1 := by
    rw [degGenLaguerre_one]
    norm_num
  have h2 : (degGenLaguerre ℝ 2 (-1) 1).eval ((1 / 3 : ℝ) / (1 - (1 / 3 : ℝ))) = -1 / 2 := by
    rw [degGenLaguerre_one]
    norm_num
  rw [hfun, show ((1 ! : ℝ)) = ((1 : ℕ)! : ℝ) from rfl]
  rw [hrod, h1, h2]
  norm_num

/-- Counterexample showing that at $n = 0$, $L_{0,\lambda}^{(-1)}(x) = 1$ and
$\frac{1}{0!}\sum_{k=0}^0 (-x)^k (1)_{k,\lambda} L(0, k) = 1$, whereas under the standard
integer-lower-index convention $\binom{r}{m} = 0$ for $m < 0$, $\binom{-1}{-1} = 0$ (and the
$1 \le k \le n$ sum is empty), giving $0 \neq 1$. -/
theorem erratum_thm4_n_zero_counterexample :
    let binom : ℤ → ℤ → ℚ := fun n k ↦ if 0 ≤ k then Ring.choose (n : ℚ) k.toNat else 0
    (degGenLaguerre ℝ 1 (-1) 0).eval 1 = 1 ∧
      (1 / (0 ! : ℝ)) * ∑ k ∈ range (0 + 1),
          (-1 : ℝ) ^ k * degenerateDescFactorial (1 : ℝ) 1 k * (Nat.lahNumber 0 k : ℝ) = 1 ∧
      binom ((0 : ℤ) - 1) ((0 : ℤ) - 1) * ((0 ! : ℚ) / (0 ! : ℚ)) ≠ (Nat.lahNumber 0 0 : ℚ) ∧
      ∑ k ∈ range (0 + 1),
          degenerateDescFactorial (1 : ℝ) 1 k * (-1 : ℝ) ^ k / (k ! : ℝ) *
            (binom ((0 : ℤ) - 1) ((k : ℤ) - 1) : ℝ) = 0 ∧
      ∑ k ∈ Icc 1 0,
          degenerateDescFactorial (1 : ℝ) 1 k * (-1 : ℝ) ^ k / (k ! : ℝ) *
            (binom ((0 : ℤ) - 1) ((k : ℤ) - 1) : ℝ) = 0 := by
  intro binom
  refine ⟨by simp, by simp, ?_, ?_, by simp⟩
  · simp [binom]
  · simp [binom]

/-- Counterexample showing that writing $\binom{n-1}{n-l}$ in place of $\binom{k-1}{k-l}$ fails
both in the power series expansion of $-t / (1 - (1 + \lambda x) t)$ (e.g. at $n = 3$, $k = 2$)
and in the resulting derivative formula for $y_{3,\lambda}'(X)$. -/
theorem erratum_eq25_counterexample :
    (Nat.choose (2 - 1) (2 - 2) : ℤ) ≠ Nat.choose (3 - 1) (3 - 2) ∧
      (∃ S : (ℚ[X])⟦X⟧,
        (1 - PowerSeries.C (1 + Polynomial.C (2 : ℚ) * Polynomial.X) * PowerSeries.X) * S =
            -PowerSeries.X ∧
          PowerSeries.coeff 2 S ≠
            -∑ l ∈ Icc 1 2,
              ((3 - 1).choose (3 - l) : ℚ[X]) * Polynomial.C ((2 : ℚ) ^ (l - 1)) *
                Polynomial.X ^ (l - 1)) ∧
      (degLaguerreSeq ℚ (1 : ℚ⟦X⟧) 2 3).derivative ≠
        -∑ k ∈ Icc 1 3, ∑ l ∈ Icc 1 k,
          ((3 - 1).choose (3 - l) : ℚ[X]) * Polynomial.C ((2 : ℚ) ^ (l - 1)) *
            Polynomial.X ^ (l - 1) * degLaguerreSeq ℚ (1 : ℚ⟦X⟧) 2 (3 - k) := by
  refine ⟨by decide, ?_, ?_⟩
  · let S0 : (ℚ[X])⟦X⟧ := PowerSeries.mk fun k ↦
      if k = 0 then 0 else ∑ l ∈ Icc 1 k,
        ((k - 1).choose (k - l) : ℚ[X]) * (Polynomial.C (2 : ℚ)) ^ (l - 1) *
          Polynomial.X ^ (l - 1)
    refine ⟨-S0, inv_one_sub_C_add_mul_X_eq_sum ℚ 2, ?_⟩
    intro heq
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) heq
    simp only [S0, map_neg, PowerSeries.coeff_mk, show (2 : ℕ) ≠ 0 from by decide, ↓reduceIte,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      neg_add, coeff_add] at hc
    norm_num [Nat.choose] at hc
  · have htrue := deriv_degLaguerreSeq_eq_sum ℚ (1 : ℚ⟦X⟧) 2 (by decide : 1 ≤ 3)
    rw [htrue]
    intro heq
    have h1 : degLaguerreSeq ℚ (1 : ℚ⟦X⟧) 2 1 = -Polynomial.X := by
      have hA : (1 : ℚ⟦X⟧) =
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-((-1 : ℚ) + 1))) := by
        ext k
        cases k with
        | zero => simp
        | succ k => simp
      rw [hA, degLaguerreSeq_eq_degGenLaguerre, degGenLaguerre_one]
      simp
    have hdiff := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heq
    simp only [Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at hdiff
    norm_num [Nat.choose] at hdiff
    rw [h1] at hdiff
    simp at hdiff

/-- Counterexample showing that replacing $-x t / (1 - t)$ by $-x t / (1 - x)$ gives an unequal
value at $x = 2$, $\lambda = 0$, $t = 1/3$, $\alpha = 0$ ($(1 - 1/3)^{-1} e^{2/3} \neq
(1 - 1/3)^{-1} e^{-1}$). -/
theorem erratum_eq28_counterexample :
    (1 - (1 / 3 : ℝ)) ^ (-((0 : ℝ) + 1)) * Real.degenerateExp 0 1 (-2 * (1 / 3) / (1 - 1 / 3)) ≠
      (1 - (1 / 3 : ℝ)) ^ (-((0 : ℝ) + 1)) * Real.degenerateExp 0 1 (-(2 / (1 - 2)) * (1 / 3)) := by
  norm_num [Real.degenerateExp_zero_left]

end Witnesses

end Papers.arxiv_2107_02571
