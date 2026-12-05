module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.Algebra.Polynomial.Div

/-!
# Odd Binomial Polynomials, Chebyshev Identities, and Analytic Order Bounds

This file formalizes Lemma 4.1 (`\label{expzeta=1}`) of Shaul Zemel, *Integral Bases and
Invariant Vectors for Weil Representations* (`arXiv:2106.03247`), together with polynomial and
formal power series tools needed for Lemma 4.3 (`\label{withflhr}`) and Proposition 4.4
(`\label{inintbasis}`).

## Main declarations

- `oddBinomPoly`, `oddBinomPoly_eval_nat`, `oddBinomPoly_odd`, `oddBinomPoly_natDegree`,
  `oddBinomPoly_eval_le`, `oddBinomPoly_basis_expansion`: odd binomial polynomial basis.
- `fPolyRec`, `fRec`, `fRec_eq_of_le`, `fRec_order_ge`: Lemma 4.1 (`\label{expzeta=1}`), using
  `P.natDegree ≤ 2 * n + 2 * h - 1` (covering `P_{1,1} = 0` at `n = 1, h = 1`).
- `chebyshevS_comp_add_two`, `unit_pow_sub_inv_pow_eq_sum_choose`: Chebyshev expansion for
  Lemma 4.3 (`\label{withflhr}`).
- `oneAddXUnit`, `phiSeries`, `fRec_phiSeries_order_ge`, `shiftHom`, `dvd_of_order_shiftHom_le`:
  Taylor expansions at `1 + T` in `PowerSeries ℚ` for Proposition 4.4 (`\label{inintbasis}`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

noncomputable section

open Finset Polynomial

/-! ### Odd Binomial Polynomials and Basis Expansion -/

/-- The `j`-th odd binomial polynomial $\binom{X + j}{2j + 1}$ over a field `K`. -/
def oddBinomPoly (K : Type*) [Field K] (j : ℕ) : Polynomial K :=
  Polynomial.C (((2 * j + 1).factorial : K)⁻¹) *
    (Polynomial.X * ∏ i ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2)))

/-- `oddBinomPoly K j` is an odd polynomial: composing with `-X` negates it. -/
theorem oddBinomPoly_odd {K : Type*} [Field K] (j : ℕ) :
    (oddBinomPoly K j).comp (-Polynomial.X) = -oddBinomPoly K j := by
  simp only [oddBinomPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.pow_comp, neg_sq]
  ring

private theorem monic_prod_sq_sub {K : Type*} [Field K] (j : ℕ) :
    (∏ i ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦
    Polynomial.monic_X_pow_sub_C ((i : K) ^ 2) (by decide : (2 : ℕ) ≠ 0)

private theorem natDegree_prod_sq_sub {K : Type*} [Field K] (j : ℕ) :
    (∏ i ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))).natDegree = 2 * j := by
  rw [Polynomial.natDegree_prod_of_monic (s := Finset.Icc 1 j)
    (f := fun i : ℕ ↦ Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))
    fun i _ ↦ Polynomial.monic_X_pow_sub_C ((i : K) ^ 2) (by decide : (2 : ℕ) ≠ 0)]
  simp_rw [Polynomial.natDegree_X_pow_sub_C]; simp [mul_comm]

/-- `oddBinomPoly K j` has degree `2 * j + 1`. -/
theorem oddBinomPoly_natDegree {K : Type*} [Field K] [CharZero K] (j : ℕ) :
    (oddBinomPoly K j).natDegree = 2 * j + 1 := by
  have hfac : (((2 * j + 1).factorial : K)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [oddBinomPoly, Polynomial.natDegree_C_mul hfac,
    Polynomial.natDegree_mul Polynomial.X_ne_zero (monic_prod_sq_sub (K := K) j).ne_zero,
    Polynomial.natDegree_X, natDegree_prod_sq_sub (K := K) j, add_comm]

/-- The top coefficient of `oddBinomPoly K j` is `((2 * j + 1)! : K)⁻¹`. -/
theorem oddBinomPoly_coeff_top {K : Type*} [Field K] (j : ℕ) :
    (oddBinomPoly K j).coeff (2 * j + 1) = ((2 * j + 1).factorial : K)⁻¹ := by
  have hmon : (Polynomial.X * ∏ i ∈ Finset.Icc 1 j,
      (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))).Monic :=
    Polynomial.monic_X.mul (monic_prod_sq_sub (K := K) j)
  have hdeg : (Polynomial.X * ∏ i ∈ Finset.Icc 1 j,
      (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))).natDegree = 2 * j + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (monic_prod_sq_sub (K := K) j).ne_zero,
      Polynomial.natDegree_X, natDegree_prod_sq_sub (K := K) j, add_comm]
  rw [oddBinomPoly, Polynomial.coeff_C_mul, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff,
    mul_one]

/-- `oddBinomPoly K j` vanishes at every natural number `m ≤ j`. -/
theorem oddBinomPoly_eval_le {K : Type*} [Field K] {j m : ℕ} (hm : m ≤ j) :
    (oddBinomPoly K j).eval (m : K) = 0 := by
  rw [oddBinomPoly, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_prod]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hmpos, hm⟩) (by simp), mul_zero, mul_zero]

private theorem descPochhammer_comp_add_eq {K : Type*} [Field K] (j : ℕ) :
    (descPochhammer K (2 * j + 1)).comp (Polynomial.X + Polynomial.C (j : K)) =
      Polynomial.X * ∏ i ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul : descPochhammer K (2 * (j + 1) + 1) = Polynomial.X *
        (descPochhammer K (2 * j + 1)).comp (Polynomial.X - 1) *
        (Polynomial.X - Polynomial.C ((2 * j + 2 : ℕ) : K)) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, descPochhammer_succ_right,
        show 2 * j + 2 = (2 * j + 1) + 1 by ring, descPochhammer_succ_left,
        ← Polynomial.C_eq_natCast]
    have hcomp1 : (Polynomial.X - 1 : Polynomial K).comp
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K)) = Polynomial.X + Polynomial.C (j : K) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_assoc,
        ← map_one Polynomial.C, ← map_sub]; simp [Nat.cast_add, Nat.cast_one]
    have hcomp2 : (Polynomial.X - Polynomial.C ((2 * j + 2 : ℕ) : K)).comp
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K)) =
        Polynomial.X - Polynomial.C ((j + 1 : ℕ) : K) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_assoc, ← map_sub]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [show ((j : K) + 1) - (2 * (j : K) + 2) = -((j : K) + 1) by ring, map_neg,
        ← sub_eq_add_neg]
    rw [hmul, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
      hcomp1, ih, hcomp2,
      show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by ext a; simp; omega,
      Finset.prod_insert (by simp)]
    have hsq : (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K)) *
        (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : K)) =
        Polynomial.X ^ 2 - Polynomial.C (((j + 1 : ℕ) : K) ^ 2) := by rw [map_pow]; ring
    linear_combination (∏ i ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((i : K) ^ 2))) *
      Polynomial.X * hsq

/-- Evaluating `oddBinomPoly K j` at `m : ℕ` yields `Nat.choose (m + j) (2 * j + 1)`. -/
theorem oddBinomPoly_eval_nat {K : Type*} [Field K] [CharZero K] (j m : ℕ) :
    (oddBinomPoly K j).eval (m : K) = (Nat.choose (m + j) (2 * j + 1) : K) := by
  have hcomp := congrArg (Polynomial.eval (m : K)) (descPochhammer_comp_add_eq (K := K) j)
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add] at hcomp
  rw [oddBinomPoly, Polynomial.eval_mul, Polynomial.eval_C, ← hcomp, mul_comm, ← div_eq_mul_inv,
    ← Nat.cast_choose_eq_descPochhammer_div]

/-- `oddBinomPoly K j` evaluates to `1` at `j + 1`. -/
theorem oddBinomPoly_eval_succ {K : Type*} [Field K] [CharZero K] (j : ℕ) :
    (oddBinomPoly K j).eval ((j + 1 : ℕ) : K) = 1 := by
  rw [oddBinomPoly_eval_nat, show j + 1 + j = 2 * j + 1 by omega, Nat.choose_self, Nat.cast_one]

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (P : Polynomial R) (n : ℕ) :
    (P.comp (-Polynomial.X)).coeff n = (-1 : R) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    have hneg : (-Polynomial.X : Polynomial R) ^ k = Polynomial.C ((-1 : R) ^ k) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, ← map_one (Polynomial.C (R := R)), ← map_neg, ← map_pow]
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, hneg, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases h : n = k <;> simp [h, mul_comm]

private theorem coeff_even_eq_zero_of_odd {K : Type*} [Field K] [CharZero K] {P : Polynomial K}
    (hodd : P.comp (-Polynomial.X) = -P) (k : ℕ) : P.coeff (2 * k) = 0 := by
  have h := congrArg (fun Q : Polynomial K ↦ Q.coeff (2 * k)) hodd
  rw [coeff_comp_neg_X, Polynomial.coeff_neg, show (-1 : K) ^ (2 * k) = 1 by simp, one_mul] at h
  have h2 : (2 : K) * P.coeff (2 * k) = 0 := by
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    exact h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Every odd polynomial over `K` of degree at most `2 * d + 1` is a `K`-linear combination of
`oddBinomPoly K 0, ..., oddBinomPoly K d`. -/
theorem oddBinomPoly_basis_expansion {K : Type*} [Field K] [CharZero K] {P : Polynomial K} {d : ℕ}
    (hodd : P.comp (-Polynomial.X) = -P) (hdeg : P.natDegree ≤ 2 * d + 1) :
    ∃ c : ℕ → K, P = ∑ j ∈ Finset.range (d + 1), c j • oddBinomPoly K j := by
  induction d generalizing P with
  | zero =>
    let a : K := P.coeff 1; let Q : Polynomial K := P - a • oddBinomPoly K 0
    have hQodd : Q.comp (-Polynomial.X) = -Q := by
      simp only [Q, Polynomial.sub_comp, Polynomial.smul_comp, oddBinomPoly_odd, hodd]; module
    have hQ : Q = 0 := by
      ext k; rcases k with _ | _ | k
      · exact coeff_even_eq_zero_of_odd hQodd 0
      · have htop := oddBinomPoly_coeff_top (K := K) 0; simp at htop; simp [Q, a, htop]
      · simp [Q, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 2),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [oddBinomPoly_natDegree]; omega : (oddBinomPoly K 0).natDegree < k + 2)]
    exact ⟨fun j ↦ if j = 0 then a else 0, by simpa using eq_of_sub_eq_zero hQ⟩
  | succ d ih =>
    let a : K := P.coeff (2 * (d + 1) + 1) * ((2 * (d + 1) + 1).factorial : K)
    let Q : Polynomial K := P - a • oddBinomPoly K (d + 1)
    have hQodd : Q.comp (-Polynomial.X) = -Q := by
      simp only [Q, Polynomial.sub_comp, Polynomial.smul_comp, oddBinomPoly_odd, hodd]; module
    have hQtop : Q.coeff (2 * (d + 1) + 1) = 0 := by
      have hfac : ((2 * (d + 1) + 1).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [Q, a, oddBinomPoly_coeff_top, mul_assoc, mul_inv_cancel₀ hfac]
    have hQdeg : Q.natDegree ≤ 2 * d + 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hkgt
      · simpa [show 2 * (d + 1) = 2 * d + 2 by ring] using coeff_even_eq_zero_of_odd hQodd (d + 1)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkgt) with rfl | hkgt2
        · exact hQtop
        · simp [Q, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [oddBinomPoly_natDegree]; omega : (oddBinomPoly K (d + 1)).natDegree < k)]
    obtain ⟨c₀, hQc⟩ := ih hQodd hQdeg
    refine ⟨fun j ↦ if j = d + 1 then a else c₀ j, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
    have hsum : ∑ j ∈ Finset.range (d + 1),
        (if j = d + 1 then a else c₀ j) • oddBinomPoly K j = Q := by
      rw [hQc]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))]
    rw [hsum]; simp [Q]

/-- If a `K`-linear combination of `oddBinomPoly K 0, ..., oddBinomPoly K d` vanishes at
`1, ..., h`, then the coefficients with `j < h` vanish. -/
theorem oddBinomPoly_coeff_eq_zero_of_eval_zero {K : Type*} [Field K] [CharZero K] {d h : ℕ}
    {c : ℕ → K}
    (heval : ∀ m : ℕ, 1 ≤ m → m ≤ h →
      (∑ j ∈ Finset.range (d + 1), c j • oddBinomPoly K j).eval (m : K) = 0) :
    ∀ j ∈ Finset.range (d + 1), j < h → c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjh
    have hm := heval (j + 1) (by omega) (by omega); rw [Polynomial.eval_finsetSum] at hm
    have hsingle : ∑ i ∈ Finset.range (d + 1), (c i • oddBinomPoly K i).eval ((j + 1 : ℕ) : K) =
        c j := by
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.eval_smul, oddBinomPoly_eval_succ, smul_eq_mul, mul_one]
      · intro i hi hij; rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [ih i hlt hi (lt_trans hlt hjh), zero_smul, Polynomial.eval_zero]
        · exact absurd rfl hij
        · rw [Polynomial.eval_smul, oddBinomPoly_eval_le (by omega), smul_zero]
      · exact fun hnot ↦ absurd hj hnot
    exact hsingle.symm.trans hm

/-- If an odd polynomial `P : Polynomial K` of degree `≤ 2 * d + 1` vanishes at `1, ..., h`,
then `P` lies in the `K`-span of `oddBinomPoly K j` for `h ≤ j ≤ d`. -/
theorem oddBinomPoly_basis_expansion_of_eval_zero {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} {d h : ℕ}
    (hodd : P.comp (-Polynomial.X) = -P) (hdeg : P.natDegree ≤ 2 * d + 1)
    (heval : ∀ m : ℕ, 1 ≤ m → m ≤ h → P.eval (m : K) = 0) :
    ∃ c : ℕ → K, P = ∑ j ∈ Finset.Icc h d, c j • oddBinomPoly K j := by
  obtain ⟨c, hP⟩ := oddBinomPoly_basis_expansion hodd hdeg
  have hzero := oddBinomPoly_coeff_eq_zero_of_eval_zero (d := d) (h := h) (c := c)
    fun m hm1 hmh ↦ by rw [← hP]; exact heval m hm1 hmh
  refine ⟨c, ?_⟩; rw [hP]; symm
  refine Finset.sum_subset (fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega) fun j hj hnot ↦ ?_
  rw [Finset.mem_range] at hj; rw [Finset.mem_Icc, not_and] at hnot
  rw [hzero j (Finset.mem_range.mpr hj) (by by_contra! hge; exact hnot hge (by omega)), zero_smul]

/-- An odd polynomial `P : Polynomial K` of degree `≤ 2 * h - 1` (`h ≥ 1`) taking value
`if m = h then 1 else 0` at `1 ≤ m ≤ h` equals `oddBinomPoly K (h - 1)`. -/
theorem oddBinomPoly_eq_of_eval_delta {K : Type*} [Field K] [CharZero K] {P : Polynomial K} {h : ℕ}
    (hh : 1 ≤ h) (hodd : P.comp (-Polynomial.X) = -P) (hdeg : P.natDegree ≤ 2 * h - 1)
    (heval : ∀ m : ℕ, 1 ≤ m → m ≤ h → P.eval (m : K) = if m = h then 1 else 0) :
    P = oddBinomPoly K (h - 1) := by
  obtain ⟨c, hP⟩ := oddBinomPoly_basis_expansion hodd (by omega : P.natDegree ≤ 2 * (h - 1) + 1)
  have hzero := oddBinomPoly_coeff_eq_zero_of_eval_zero (d := h - 1) (h := h - 1) (c := c)
    fun m hm1 hmh ↦ by rw [← hP, heval m hm1 (by omega), ite_eq_right (by omega)]
  have hP1 : P = c (h - 1) • oddBinomPoly K (h - 1) := by
    rw [hP, Finset.sum_eq_single (h - 1)]
    · intro j hj _; rw [hzero j hj (by rw [Finset.mem_range] at hj; omega), zero_smul]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  have hev : (oddBinomPoly K (h - 1)).eval (h : K) = 1 := by
    rw [show (h : K) = ((h - 1 + 1 : ℕ) : K) by congr 1; omega, oddBinomPoly_eval_succ]
  have hh_eval := heval h hh le_rfl
  rw [ite_eq_left rfl, hP1, Polynomial.eval_smul, hev, smul_eq_mul, mul_one] at hh_eval
  rw [hP1, hh_eval, one_smul]

/-! ### Lemma 4.1 (`\label{expzeta=1}`): Recursive Order Bound -/

/-- Generic commutative-ring recurrence `f_{m, h}^{(r)}` used in Lemmas 4.1 and 4.3. -/
def fPolyRec {R : Type*} [CommRing R] (φ : ℕ → ℕ → R) (r : ℕ) : ℕ → ℕ → R
  | m, 0 => (Nat.choose (m + r) (2 * r + 1) : R)
  | m, h + 1 => fPolyRec φ r m h - φ m (h + 1) * fPolyRec φ r (h + 1) h

@[simp]
theorem fPolyRec_zero {R : Type*} [CommRing R] (φ : ℕ → ℕ → R) (r m : ℕ) :
    fPolyRec φ r m 0 = (Nat.choose (m + r) (2 * r + 1) : R) := rfl

@[simp]
theorem fPolyRec_succ {R : Type*} [CommRing R] (φ : ℕ → ℕ → R) (r m h : ℕ) :
    fPolyRec φ r m (h + 1) = fPolyRec φ r m h - φ m (h + 1) * fPolyRec φ r (h + 1) h := rfl

/-- Ring homomorphisms commute with `fPolyRec`. -/
theorem ringHom_fPolyRec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : ℕ → ℕ → R) (r m h : ℕ) :
    f (fPolyRec φ r m h) = fPolyRec (fun a b ↦ f (φ a b)) r m h := by
  induction h generalizing m <;> simp [fPolyRec, *]

/-- For `h ≤ r`, `fPolyRec φ r m h` remains constant equal to `Nat.choose (m + r) (2 * r + 1)`. -/
theorem fPolyRec_eq_of_le {R : Type*} [CommRing R] (φ : ℕ → ℕ → R) {r m h : ℕ} (hrh : h ≤ r) :
    fPolyRec φ r m h = (Nat.choose (m + r) (2 * r + 1) : R) := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih => simp [fPolyRec, ih (by omega), Nat.choose_eq_zero_of_lt (by omega :
      h + 1 + r < 2 * r + 1)]

/-- Power-series recurrence `f_{m, h}^{(r)}` from Lemma 4.1 (`\label{expzeta=1}`) over any
char-zero field `K` (covering `ℂ`, `ℝ`, and `ℚ`). -/
def fRec {K : Type*} [Field K] [CharZero K] (φ : ℕ → ℕ → PowerSeries K) (r : ℕ) :
    ℕ → ℕ → PowerSeries K
  | m, 0 => PowerSeries.C ((oddBinomPoly K r).eval (m : K))
  | m, h + 1 => fRec φ r m h - φ m (h + 1) * fRec φ r (h + 1) h

/-- `fRec` agrees with `fPolyRec` over `PowerSeries K`. -/
theorem fRec_eq_fPolyRec {K : Type*} [Field K] [CharZero K] (φ : ℕ → ℕ → PowerSeries K)
    (r m h : ℕ) :
    fRec φ r m h = fPolyRec φ r m h := by
  induction h generalizing m <;> simp [fRec, fPolyRec, oddBinomPoly_eval_nat, *]

/-- First assertion of Lemma 4.1 (`\label{expzeta=1}`): for `h ≤ r`, `fRec φ r m h` is constant. -/
theorem fRec_eq_of_le {K : Type*} [Field K] [CharZero K] (φ : ℕ → ℕ → PowerSeries K) {r m h : ℕ}
    (hrh : h ≤ r) :
    fRec φ r m h = PowerSeries.C ((oddBinomPoly K r).eval (m : K)) := by
  rw [fRec_eq_fPolyRec, fPolyRec_eq_of_le φ hrh, oddBinomPoly_eval_nat]; simp

private theorem fRec_coeff_expansion {K : Type*} [Field K] [CharZero K]
    {φ : ℕ → ℕ → PowerSeries K}
    (h_le : ∀ h ≥ 1, ∀ m ≥ 1, m ≤ h → φ m h = PowerSeries.C (if m = h then 1 else 0))
    (h_coeff : ∀ h ≥ 1, ∀ n : ℕ, ∃ P : Polynomial K,
      P.comp (-Polynomial.X) = -P ∧ P.natDegree ≤ 2 * n + 2 * h - 1 ∧
      ∀ m ≥ 1, PowerSeries.coeff n (φ m h) = P.eval (m : K))
    (r k s : ℕ) :
    ∃ β : ℕ → K, ∀ m ≥ 1,
      PowerSeries.coeff s (fRec φ r m (r + k)) =
        ∑ j ∈ Finset.Icc (r + k) (s + r), β j * (oddBinomPoly K j).eval (m : K) := by
  induction k generalizing s with
  | zero =>
    by_cases hs : s = 0
    · subst hs; exact ⟨fun _ ↦ 1, fun m _ ↦ by
        rw [add_zero, zero_add, fRec_eq_of_le φ le_rfl]; simp⟩
    · exact ⟨fun _ ↦ 0, fun m _ ↦ by
        rw [add_zero, fRec_eq_of_le φ le_rfl, PowerSeries.coeff_C_of_ne_zero hs]; simp⟩
  | succ k ih =>
    choose β hβ using ih
    let h := r + k; have hh1 : 1 ≤ h + 1 := Nat.succ_pos h
    have hphi0 : ∀ m ≥ 1,
        PowerSeries.coeff 0 (φ m (h + 1)) = (oddBinomPoly K h).eval (m : K) := by
      obtain ⟨P, hPodd, hPdeg, hPeval⟩ := h_coeff (h + 1) hh1 0
      have hPeq : P = oddBinomPoly K h := by
        simpa [Nat.add_sub_cancel] using oddBinomPoly_eq_of_eval_delta hh1 hPodd (by omega)
          fun m hm1 hmh ↦ by
            rw [← hPeval m hm1, h_le (h + 1) hh1 m hm1 hmh, PowerSeries.coeff_zero_C]
      intro m hm; rw [hPeval m hm, hPeq]
    have hphi_succ : ∀ n : ℕ, 1 ≤ n → ∃ α : ℕ → K, ∀ m ≥ 1,
        PowerSeries.coeff n (φ m (h + 1)) =
          ∑ j ∈ Finset.Icc (h + 1) (n + h), α j * (oddBinomPoly K j).eval (m : K) := fun n hn ↦ by
      obtain ⟨P, hPodd, hPdeg, hPeval⟩ := h_coeff (h + 1) hh1 n
      obtain ⟨α, hPexp⟩ := oddBinomPoly_basis_expansion_of_eval_zero (d := n + h) (h := h + 1)
        hPodd (by omega) fun m hm1 hmh ↦ by
          rw [← hPeval m hm1, h_le (h + 1) hh1 m hm1 hmh,
            PowerSeries.coeff_C_of_ne_zero (Nat.ne_of_gt hn)]
      exact ⟨α, fun m hm ↦ by
        rw [hPeval m hm, hPexp, Polynomial.eval_finsetSum]; simp [Polynomial.eval_smul]⟩
    choose α hα using fun n : {n : ℕ // 1 ≤ n} ↦ hphi_succ n.1 n.2
    let α' : ℕ → ℕ → K := fun n j ↦ if hn : 1 ≤ n then α ⟨n, hn⟩ j else 0
    let evalH : ℕ → K := fun p2 ↦ if h ≤ p2 + r then β p2 h else 0
    have hcoeff_h : ∀ p2 : ℕ, PowerSeries.coeff p2 (fRec φ r (h + 1) h) = evalH p2 := fun p2 ↦ by
      rw [hβ p2 (h + 1) hh1, show r + k = h from rfl]
      by_cases hle : h ≤ p2 + r
      · simp only [evalH, ite_eq_left hle]
        rw [Finset.sum_eq_single h (fun j hj _ ↦ by
          rw [Finset.mem_Icc] at hj; rw [oddBinomPoly_eval_le (by omega), mul_zero])
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩) hnot),
          oddBinomPoly_eval_succ, mul_one]
      · simp [evalH, ite_eq_right hle, Finset.Icc_eq_empty hle]
    let γ : ℕ × ℕ → ℕ → K := fun p j ↦
      if 1 ≤ p.1 ∧ j ≤ p.1 + h then -(α' p.1 j * evalH p.2) else 0
    refine ⟨fun j ↦ β s j + ∑ p ∈ Finset.antidiagonal s, γ p j, fun m hm ↦ ?_⟩
    rw [show r + (k + 1) = h + 1 by omega, fRec, map_sub, PowerSeries.coeff_mul, hβ s m hm,
      show r + k = h from rfl]
    have hdiag0 : (0, s) ∈ Finset.antidiagonal s := Finset.mem_antidiagonal.mpr (zero_add s)
    rw [← Finset.add_sum_erase _ _ hdiag0]; simp_rw [hcoeff_h, hphi0 m hm]
    have hfirst : ∑ j ∈ Finset.Icc h (s + r), β s j * (oddBinomPoly K j).eval (m : K) -
        (oddBinomPoly K h).eval (m : K) * evalH s =
        ∑ j ∈ Finset.Icc (h + 1) (s + r), β s j * (oddBinomPoly K j).eval (m : K) := by
      by_cases hle : h ≤ s + r
      · have hIcc : (Finset.Icc h (s + r)).erase h = Finset.Icc (h + 1) (s + r) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩), hIcc]
        simp only [evalH, ite_eq_left hle]; ring
      · simp [evalH, ite_eq_right hle, Finset.Icc_eq_empty hle,
          Finset.Icc_eq_empty (by omega : ¬ h + 1 ≤ s + r)]
    rw [sub_add_eq_sub_sub, hfirst, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hterm : ∀ p ∈ (Finset.antidiagonal s).erase (0, s),
        -(PowerSeries.coeff p.1 (φ m (h + 1)) * evalH p.2) =
        ∑ j ∈ Finset.Icc (h + 1) (s + r), γ p j * (oddBinomPoly K j).eval (m : K) := fun p hp ↦ by
      have hpne : p ≠ (0, s) := (Finset.mem_erase.mp hp).1
      have hpad : p.1 + p.2 = s := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp1 : 1 ≤ p.1 := by by_contra! hp0; exact hpne (Prod.ext (by omega) (by omega))
      rw [hα ⟨p.1, hp1⟩ m hm]
      by_cases hle : h ≤ p.2 + r
      · have hsub : Finset.Icc (h + 1) (p.1 + h) ⊆ Finset.Icc (h + 1) (s + r) := fun j hj ↦ by
          rw [Finset.mem_Icc] at hj ⊢; omega
        rw [Finset.sum_mul, neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj; simp [γ, α', hp1, hj.2]; ring
        · intro j hj hnot; rw [Finset.mem_Icc] at hj hnot
          simp [γ, ite_eq_right (show ¬ (1 ≤ p.1 ∧ j ≤ p.1 + h) by omega)]
      · simp [evalH, ite_eq_right hle, γ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, ← Finset.add_sum_erase _ _ hdiag0,
        show γ (0, s) j = 0 from ite_eq_right (by simp), zero_add, add_mul]

/-- Second assertion of Lemma 4.1 (`\label{expzeta=1}`): for `r ≤ h` and `m ≥ 1`, `fRec φ r m h`
vanishes to order at least `h - r` at `T = 0` over any char-zero field `K` (including `ℂ`). -/
theorem fRec_order_ge {K : Type*} [Field K] [CharZero K] {φ : ℕ → ℕ → PowerSeries K}
    (h_le : ∀ h ≥ 1, ∀ m ≥ 1, m ≤ h → φ m h = PowerSeries.C (if m = h then 1 else 0))
    (h_coeff : ∀ h ≥ 1, ∀ n : ℕ, ∃ P : Polynomial K,
      P.comp (-Polynomial.X) = -P ∧ P.natDegree ≤ 2 * n + 2 * h - 1 ∧
      ∀ m ≥ 1, PowerSeries.coeff n (φ m h) = P.eval (m : K))
    {r m h : ℕ} (hrh : r ≤ h) (hm : 1 ≤ m) :
    ((h - r : ℕ) : ℕ∞) ≤ (fRec φ r m h).order := by
  have hk : r + (h - r) = h := Nat.add_sub_of_le hrh
  nth_rw 2 [← hk]
  refine PowerSeries.nat_le_order (fRec φ r m (r + (h - r))) (h - r) fun s hs ↦ ?_
  obtain ⟨β, hβ⟩ := fRec_coeff_expansion h_le h_coeff r (h - r) s
  rw [hβ m hm, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-! ### Chebyshev Polynomial Expansion (for Lemma 4.3) -/

private def chebOddSum (m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range m, Polynomial.C (Nat.choose (m + r) (2 * r + 1) : ℤ) * Polynomial.X ^ r

private theorem coeff_chebOddSum (m r : ℕ) :
    (chebOddSum m).coeff r = (Nat.choose (m + r) (2 * r + 1) : ℤ) := by
  rw [chebOddSum, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : r < m
  · rw [Finset.sum_eq_single r (fun a _ ha ↦ ite_eq_right ha.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr h) hnot), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun a ha ↦ ite_eq_right (by rw [Finset.mem_range] at ha; omega),
      eq_comm]; exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)

private theorem chebOddSum_succ_succ (m : ℕ) :
    chebOddSum (m + 2) = (Polynomial.X + 2) * chebOddSum (m + 1) - chebOddSum m := by
  ext r
  rw [Polynomial.coeff_sub, add_comm Polynomial.X 2, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_ofNat_mul, coeff_chebOddSum, coeff_chebOddSum, coeff_chebOddSum]
  rcases r with _ | r
  · simp [Nat.choose_one_right]; ring
  · rw [Polynomial.coeff_X_mul, coeff_chebOddSum]
    have hc1 := Nat.choose_succ_succ (m + r + 2) (2 * r + 2)
    have hc2 := Nat.choose_succ_succ (m + r + 1) (2 * r + 1)
    have hc3 := Nat.choose_succ_succ (m + r + 1) (2 * r + 2)
    simp only [Nat.succ_eq_add_one] at hc1 hc2 hc3
    rw [show m + r + 2 + 1 = m + 2 + (r + 1) by ring,
      show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by ring,
      show m + r + 2 = m + 1 + (r + 1) by ring, show 2 * r + 2 = 2 * (r + 1) by ring] at hc1
    rw [show m + r + 1 + 1 = m + 1 + (r + 1) by ring, show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
      show m + r + 1 = m + 1 + r by ring] at hc2
    rw [show m + r + 1 + 1 = m + 1 + (r + 1) by ring,
      show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by ring, show 2 * r + 2 = 2 * (r + 1) by ring] at hc3
    nth_rw 1 [show m + r + 1 = m + 1 + r by ring] at hc3
    rw [show m + r + 1 = m + (r + 1) by ring] at hc3; omega

/-- Composing the rescaled Chebyshev polynomial `S_{m-1}` with `X + 2` gives the binomial sum
$\sum_{r=0}^{m-1} \binom{m + r}{2r + 1} X^r$. -/
theorem chebyshevS_comp_add_two (m : ℕ) :
    (Polynomial.Chebyshev.S ℤ ((m : ℤ) - 1)).comp (Polynomial.X + 2) =
      ∑ r ∈ Finset.range m,
        Polynomial.C (Nat.choose (m + r) (2 * r + 1) : ℤ) * Polynomial.X ^ r := by
  change (Polynomial.Chebyshev.S ℤ ((m : ℤ) - 1)).comp (Polynomial.X + 2) = chebOddSum m
  induction m using Nat.twoStepInduction with
  | zero => simp [chebOddSum]
  | one => simp [chebOddSum]
  | more m ih1 ih2 =>
    have hrec : Polynomial.Chebyshev.S ℤ (((m + 2 : ℕ) : ℤ) - 1) =
        Polynomial.X * Polynomial.Chebyshev.S ℤ (((m + 1 : ℕ) : ℤ) - 1) -
          Polynomial.Chebyshev.S ℤ ((m : ℤ) - 1) := by
      rw [show ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      exact Polynomial.Chebyshev.S_add_one ℤ (m : ℤ)
    rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ih2, ih1,
      chebOddSum_succ_succ]

private theorem chebyshevS_eval_unit_sq_add_inv_sq {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    ((u : R) ^ 2 - ((u⁻¹ : Rˣ) : R) ^ 2) *
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval ((u : R) ^ 2 + ((u⁻¹ : Rˣ) : R) ^ 2) =
      (u : R) ^ (2 * m) - ((u⁻¹ : Rˣ) : R) ^ (2 * m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
    have hrec : Polynomial.Chebyshev.S R (((m + 2 : ℕ) : ℤ) - 1) =
        Polynomial.X * Polynomial.Chebyshev.S R (((m + 1 : ℕ) : ℤ) - 1) -
          Polynomial.Chebyshev.S R ((m : ℤ) - 1) := by
      rw [show ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      exact Polynomial.Chebyshev.S_add_one R (m : ℤ)
    rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, mul_sub,
      mul_left_comm, ih2, ih1]
    linear_combination ((u : R) ^ (2 * m) - ((u⁻¹ : Rˣ) : R) ^ (2 * m)) *
      ((u : R) * ((u⁻¹ : Rˣ) : R) + 1) * (u.mul_inv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1)

/-- Explicit Chebyshev/binomial identity over any commutative ring `R` for a unit `u : Rˣ`:
$(u^2 - u^{-2}) \sum_{r=0}^{m-1} \binom{m + r}{2r + 1} (u - u^{-1})^{2r} = u^{2m} - u^{-2m}$. -/
theorem unit_pow_sub_inv_pow_eq_sum_choose {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    ((u : R) ^ 2 - ((u⁻¹ : Rˣ) : R) ^ 2) *
      ∑ r ∈ Finset.range m,
        (Nat.choose (m + r) (2 * r + 1) : R) * ((u : R) - ((u⁻¹ : Rˣ) : R)) ^ (2 * r) =
      (u : R) ^ (2 * m) - ((u⁻¹ : Rˣ) : R) ^ (2 * m) := by
  have hS := congrArg (Polynomial.map (Int.castRingHom R)) (chebyshevS_comp_add_two m)
  rw [Polynomial.map_comp, Polynomial.Chebyshev.map_S, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_ofNat, Polynomial.map_sum] at hS
  have heval := congrArg (Polynomial.eval (((u : R) - ((u⁻¹ : Rˣ) : R)) ^ 2)) hS
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] at heval
  have hsq : ((u : R) - ((u⁻¹ : Rˣ) : R)) ^ 2 + 2 = (u : R) ^ 2 + ((u⁻¹ : Rˣ) : R) ^ 2 := by
    linear_combination -2 * (u.mul_inv : (u : R) * ((u⁻¹ : Rˣ) : R) = 1)
  rw [hsq, Polynomial.eval_finsetSum] at heval
  have hsum : (∑ r ∈ Finset.range m,
      (Polynomial.map (Int.castRingHom R)
        (Polynomial.C (Nat.choose (m + r) (2 * r + 1) : ℤ) * Polynomial.X ^ r)).eval
        (((u : R) - ((u⁻¹ : Rˣ) : R)) ^ 2)) =
      ∑ r ∈ Finset.range m,
        (Nat.choose (m + r) (2 * r + 1) : R) * ((u : R) - ((u⁻¹ : Rˣ) : R)) ^ (2 * r) :=
    Finset.sum_congr rfl fun r _ ↦ by simp [← pow_mul, mul_comm 2 r]
  rw [hsum] at heval; rw [← heval, chebyshevS_eval_unit_sq_add_inv_sq]

/-! ### Taylor Expansions at `1 + T` in `PowerSeries ℚ` -/

private theorem one_add_X_eq_binomialSeries_one :
    (1 + PowerSeries.X : PowerSeries ℚ) = PowerSeries.binomialSeries ℚ (1 : ℚ) := by
  simpa using (PowerSeries.binomialSeries_nat (A := ℚ) (R := ℚ) 1).symm

/-- The unit `1 + T` in `PowerSeries ℚ`. -/
def oneAddXUnit : (PowerSeries ℚ)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.binomialSeries ℚ (-1 : ℚ)
  val_inv := by
    rw [one_add_X_eq_binomialSeries_one, ← PowerSeries.binomialSeries_add, add_neg_cancel]; simp
  inv_val := by
    rw [one_add_X_eq_binomialSeries_one, ← PowerSeries.binomialSeries_add, neg_add_cancel]; simp

@[simp]
theorem oneAddXUnit_val : (oneAddXUnit : PowerSeries ℚ) = 1 + PowerSeries.X := rfl

private theorem oneAddXUnit_zpow_eq_binomialSeries (a : ℤ) :
    ((oneAddXUnit ^ a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.binomialSeries ℚ (a : ℚ) := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, oneAddXUnit_val, one_add_X_eq_binomialSeries_one,
      ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, Units.val_mul, ih, zpow_neg_one]; change _ * oneAddXUnit.inv = _
    rw [oneAddXUnit, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring

private theorem coeff_oneAddXUnit_zpow (a : ℤ) (n : ℕ) :
    PowerSeries.coeff n ((oneAddXUnit ^ a : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      (n.factorial : ℚ)⁻¹ * (descPochhammer ℚ n).eval (a : ℚ) := by
  rw [oneAddXUnit_zpow_eq_binomialSeries, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    Ring.choose_eq_smul, smul_eq_mul]; congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih]

/-- Polynomial giving the `t`-th Taylor coefficient of `((1+T)^{2m} - (1+T)^{-2m})/T`. -/
def normOddPoly (t : ℕ) : Polynomial ℚ :=
  Polynomial.C (((t + 1).factorial : ℚ)⁻¹) *
    ((descPochhammer ℚ (t + 1)).comp (2 * Polynomial.X) -
      (descPochhammer ℚ (t + 1)).comp (-2 * Polynomial.X))

/-- Polynomial giving the `t`-th Taylor coefficient of `((1+T)^{m^2} - (1+T)^{j^2})/T`. -/
def normDiffSqPoly (j t : ℕ) : Polynomial ℚ :=
  Polynomial.C (((t + 1).factorial : ℚ)⁻¹) *
    ((descPochhammer ℚ (t + 1)).comp (Polynomial.X ^ 2) -
      Polynomial.C ((descPochhammer ℚ (t + 1)).eval ((j : ℚ) ^ 2)))

private theorem normOddPoly_odd (t : ℕ) :
    (normOddPoly t).comp (-Polynomial.X) = -normOddPoly t := by
  simp only [normOddPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp]
  have h1 : (2 * Polynomial.X : Polynomial ℚ).comp (-Polynomial.X) = -2 * Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]; ring
  have h2 : (-2 * Polynomial.X : Polynomial ℚ).comp (-Polynomial.X) = 2 * Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
    ring
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc, h1, h2]; ring

private theorem normOddPoly_natDegree (t : ℕ) : (normOddPoly t).natDegree ≤ 2 * t + 1 := by
  have h1 : ((descPochhammer ℚ (t + 1)).comp (2 * Polynomial.X)).natDegree ≤ t + 1 :=
    le_trans Polynomial.natDegree_comp_le (by
      rw [show (2 * Polynomial.X : Polynomial ℚ) = Polynomial.C (2 : ℚ) * Polynomial.X by
        rw [map_ofNat], Polynomial.natDegree_C_mul_X _ two_ne_zero]; simp)
  have h2 : ((descPochhammer ℚ (t + 1)).comp (-2 * Polynomial.X)).natDegree ≤ t + 1 :=
    le_trans Polynomial.natDegree_comp_le (by
      rw [show (-2 * Polynomial.X : Polynomial ℚ) = Polynomial.C (-2 : ℚ) * Polynomial.X by
        rw [map_neg, map_ofNat], Polynomial.natDegree_C_mul_X _ (by norm_num)]; simp)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_sub_le _ _) (by omega))

private theorem normDiffSqPoly_even (j t : ℕ) :
    (normDiffSqPoly j t).comp (-Polynomial.X) = normDiffSqPoly j t := by
  simp only [normDiffSqPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp]
  rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, neg_sq]

private theorem normDiffSqPoly_natDegree (j t : ℕ) :
    (normDiffSqPoly j t).natDegree ≤ 2 * t + 2 := by
  have h1 : ((descPochhammer ℚ (t + 1)).comp (Polynomial.X ^ 2)).natDegree ≤ 2 * (t + 1) :=
    le_trans Polynomial.natDegree_comp_le (by simp [mul_comm])
  refine le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans (Polynomial.natDegree_sub_le _ _) ?_)
  simp only [Polynomial.natDegree_C, Nat.zero_le, sup_of_le_left]; omega

/-- Normalized Taylor series $((1 + T)^{2m} - (1 + T)^{-2m}) / T$ in `PowerSeries ℚ`. -/
def normOddSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun t ↦ (normOddPoly t).eval (m : ℚ)

/-- Normalized Taylor series $((1 + T)^{m^2} - (1 + T)^{j^2}) / T$ in `PowerSeries ℚ`. -/
def normDiffSqSeries (m j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun t ↦ (normDiffSqPoly j t).eval (m : ℚ)

/-- `PowerSeries.X * normOddSeries m` equals `(1 + T)^{2m} - (1 + T)^{-2m}`. -/
theorem X_mul_normOddSeries (m : ℕ) :
    PowerSeries.X * normOddSeries m =
      ((oneAddXUnit ^ (2 * (m : ℤ)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
        ((oneAddXUnit ^ (-(2 * (m : ℤ)) : ℤ) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  ext n; rw [map_sub, coeff_oneAddXUnit_zpow, coeff_oneAddXUnit_zpow]
  cases n with
  | zero => simp
  | succ t =>
    rw [PowerSeries.coeff_succ_X_mul, normOddSeries, PowerSeries.coeff_mk, normOddPoly]
    simp [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_sub]

/-- `PowerSeries.X * normDiffSqSeries m j` equals `(1 + T)^{m^2} - (1 + T)^{j^2}`. -/
theorem X_mul_normDiffSqSeries (m j : ℕ) :
    PowerSeries.X * normDiffSqSeries m j =
      ((oneAddXUnit ^ ((m : ℤ) ^ 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
        ((oneAddXUnit ^ ((j : ℤ) ^ 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  ext n; rw [map_sub, coeff_oneAddXUnit_zpow, coeff_oneAddXUnit_zpow]
  cases n with
  | zero => simp
  | succ t =>
    rw [PowerSeries.coeff_succ_X_mul, normDiffSqSeries, PowerSeries.coeff_mk, normDiffSqPoly]
    simp [Int.cast_pow, Int.cast_natCast, mul_sub]

/-- The constant coefficient of `normOddSeries h` is `4 * h`. -/
theorem constantCoeff_normOddSeries (h : ℕ) :
    PowerSeries.constantCoeff (normOddSeries h) = 4 * (h : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, normOddSeries, PowerSeries.coeff_mk,
    normOddPoly]; simp; ring

/-- The constant coefficient of `normDiffSqSeries h j` is `h^2 - j^2`. -/
theorem constantCoeff_normDiffSqSeries (h j : ℕ) :
    PowerSeries.constantCoeff (normDiffSqSeries h j) = (h : ℚ) ^ 2 - (j : ℚ) ^ 2 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, normDiffSqSeries, PowerSeries.coeff_mk,
    normDiffSqPoly]; simp

/-- `normDiffSqSeries m m = 0`. -/
theorem normDiffSqSeries_self (m : ℕ) : normDiffSqSeries m m = 0 := by
  ext t; simp [normDiffSqSeries, normDiffSqPoly]

/-- The Taylor series of $\varphi_{m, h}(1 + T)$ in `PowerSeries ℚ`. -/
def phiSeries (m h : ℕ) : PowerSeries ℚ :=
  normOddSeries m * (normOddSeries h)⁻¹ *
    ∏ j ∈ Finset.Ico 1 h, (normDiffSqSeries m j * (normDiffSqSeries h j)⁻¹)

/-- Explicit unfolding of `phiSeries`. -/
theorem phiSeries_def (m h : ℕ) :
    phiSeries m h = normOddSeries m * (normOddSeries h)⁻¹ *
      ∏ j ∈ Finset.Ico 1 h, (normDiffSqSeries m j * (normDiffSqSeries h j)⁻¹) := rfl

/-- For `1 ≤ m ≤ h`, `phiSeries m h = C (if m = h then 1 else 0)`. -/
theorem phiSeries_eq_C_of_le {m h : ℕ} (hm : 1 ≤ m) (hmh : m ≤ h) :
    phiSeries m h = PowerSeries.C (if m = h then 1 else 0) := by
  rcases eq_or_lt_of_le hmh with rfl | hlt
  · rw [ite_eq_left rfl, map_one, phiSeries, PowerSeries.mul_inv_cancel _
      (by rw [constantCoeff_normOddSeries]; positivity), one_mul]
    refine Finset.prod_eq_one fun j hj ↦ PowerSeries.mul_inv_cancel _ (by
      rw [Finset.mem_Ico] at hj; rw [constantCoeff_normDiffSqSeries]
      have : (j : ℚ) < m := Nat.cast_lt.mpr hj.2; nlinarith)
  · rw [ite_eq_right (Nat.ne_of_lt hlt), map_zero, phiSeries,
      Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hm, hlt⟩) (by rw [normDiffSqSeries_self, zero_mul]),
      mul_zero]

private theorem prod_normDiffSqSeries_coeff_even (s : Finset ℕ) (n : ℕ) :
    ∃ P : Polynomial ℚ,
      P.comp (-Polynomial.X) = P ∧ P.natDegree ≤ 2 * n + 2 * s.card ∧
      ∀ m : ℕ, PowerSeries.coeff n (∏ j ∈ s, normDiffSqSeries m j) = P.eval (m : ℚ) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨if n = 0 then 1 else 0, ?_, ?_, fun m ↦ ?_⟩ <;>
      [split_ifs <;> simp; split_ifs <;> simp;
        (simp only [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> simp)]
  | insert a s ha ih =>
    choose P hPeven hPdeg hPeval using ih
    refine ⟨∑ p ∈ Finset.antidiagonal n, normDiffSqPoly a p.1 * P p.2, ?_, ?_, fun m ↦ ?_⟩
    · simp only [Polynomial.sum_comp, Polynomial.mul_comp]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [normDiffSqPoly_even, hPeven]
    · rw [Finset.card_insert_of_notMem ha]
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun p hp ↦ ?_)
      rw [Finset.mem_antidiagonal] at hp; refine le_trans Polynomial.natDegree_mul_le ?_
      have := normDiffSqPoly_natDegree a p.1; have := hPdeg p.2; omega
    · rw [Finset.prod_insert ha, PowerSeries.coeff_mul, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Polynomial.eval_mul, normDiffSqSeries, PowerSeries.coeff_mk, hPeval]

/-- Every Taylor coefficient of `phiSeries m h` is given by an odd polynomial in `m` of degree
at most `2 * n + 2 * h - 1`. -/
theorem phiSeries_coeff_odd_poly {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    ∃ P : Polynomial ℚ,
      P.comp (-Polynomial.X) = -P ∧ P.natDegree ≤ 2 * n + 2 * h - 1 ∧
      ∀ m ≥ 1, PowerSeries.coeff n (phiSeries m h) = P.eval (m : ℚ) := by
  let D : PowerSeries ℚ := (normOddSeries h)⁻¹ * ∏ j ∈ Finset.Ico 1 h, (normDiffSqSeries h j)⁻¹
  have hphi_eq : ∀ m, phiSeries m h =
      (normOddSeries m * ∏ j ∈ Finset.Ico 1 h, normDiffSqSeries m j) * D := fun m ↦ by
    simp only [phiSeries, D, Finset.prod_mul_distrib]; ring
  have hcard : (Finset.Ico 1 h).card = h - 1 := by simp
  choose Q hQeven hQdeg hQeval using prod_normDiffSqSeries_coeff_even (Finset.Ico 1 h)
  let R : ℕ → Polynomial ℚ := fun t ↦ ∑ p ∈ Finset.antidiagonal t, normOddPoly p.1 * Q p.2
  have hR_odd : ∀ t, (R t).comp (-Polynomial.X) = -R t := fun t ↦ by
    simp only [R, Polynomial.sum_comp, Polynomial.mul_comp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [normOddPoly_odd, hQeven, neg_mul]
  have hR_deg : ∀ t, (R t).natDegree ≤ 2 * t + 2 * h - 1 := fun t ↦ by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun p hp ↦ ?_)
    rw [Finset.mem_antidiagonal] at hp; refine le_trans Polynomial.natDegree_mul_le ?_
    have := normOddPoly_natDegree p.1; have := hQdeg p.2; rw [hcard] at this; omega
  refine ⟨∑ p ∈ Finset.antidiagonal n, Polynomial.C (PowerSeries.coeff p.2 D) * R p.1,
    ?_, ?_, fun m _ ↦ ?_⟩
  · simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hR_odd, mul_neg]
  · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun p hp ↦ ?_)
    rw [Finset.mem_antidiagonal] at hp
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_; have := hR_deg p.1; omega
  · rw [hphi_eq, PowerSeries.coeff_mul]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PowerSeries.coeff_mul, mul_comm _ (PowerSeries.coeff p.2 D)]
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
      rw [normOddSeries, PowerSeries.coeff_mk, hQeval]

/-- Combining Lemma 4.1 (`fRec_order_ge`) with `phiSeries`: for `r ≤ h` and `m ≥ 1`,
`fRec phiSeries r m h` has order at least `h - r`. -/
theorem fRec_phiSeries_order_ge {r m h : ℕ} (hrh : r ≤ h) (hm : 1 ≤ m) :
    ((h - r : ℕ) : ℕ∞) ≤ (fRec phiSeries r m h).order :=
  fRec_order_ge (fun _ _ _ hm1 hmh ↦ phiSeries_eq_C_of_le hm1 hmh)
    (fun _ hh n ↦ phiSeries_coeff_odd_poly hh n) hrh hm

/-! ### Divisibility by `(X - 1)^d` via Order at `1 + T` -/

/-- Ring homomorphism `ℚ[X] →+* PowerSeries ℚ` sending `X` to `1 + T`. -/
def shiftHom : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom PowerSeries.C (1 + PowerSeries.X)

@[simp]
theorem shiftHom_X : shiftHom (Polynomial.X : Polynomial ℚ) = 1 + PowerSeries.X := by
  simp [shiftHom]

/-- `shiftHom q` equals the polynomial `q(X + 1)` coerced into `PowerSeries ℚ`. -/
theorem shiftHom_eq_coe_comp (q : Polynomial ℚ) :
    shiftHom q = ((q.comp (Polynomial.X + 1) : Polynomial ℚ) : PowerSeries ℚ) := by
  have h1 : shiftHom = (Polynomial.coeToPowerSeries.ringHom).comp
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)) := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [shiftHom]
    · simp [shiftHom, add_comm]
  rw [h1, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.eval₂RingHom]
  rfl

/-- `shiftHom` is injective. -/
theorem shiftHom_injective : Function.Injective shiftHom := fun p q hpq ↦ by
  rw [shiftHom_eq_coe_comp, shiftHom_eq_coe_comp, Polynomial.coe_inj] at hpq
  have h1 : (Polynomial.X + 1 : Polynomial ℚ).comp (Polynomial.X - 1) = Polynomial.X := by simp
  have h := congrArg (fun R : Polynomial ℚ ↦ R.comp (Polynomial.X - 1)) hpq
  rwa [Polynomial.comp_assoc, Polynomial.comp_assoc, h1, Polynomial.comp_X, Polynomial.comp_X] at h

/-- If `(1 + T)`-Taylor order of `P : Polynomial ℤ` is at least `d`, then `(X - 1)^d ∣ P`
in `Polynomial ℤ`. -/
theorem dvd_of_order_shiftHom_le {P : Polynomial ℤ} {d : ℕ}
    (hord : (d : ℕ∞) ≤ (shiftHom (P.map (Int.castRingHom ℚ))).order) :
    (Polynomial.X - 1 : Polynomial ℤ) ^ d ∣ P := by
  have h1 : (Polynomial.X + 1 : Polynomial ℚ).comp (Polynomial.X - 1) = Polynomial.X := by simp
  have hdvdQ : (Polynomial.X - 1 : Polynomial ℚ) ^ d ∣ P.map (Int.castRingHom ℚ) := by
    rw [shiftHom_eq_coe_comp] at hord
    obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr fun i hi ↦ by
      simpa using (PowerSeries.nat_le_order_iff.mp hord) i hi
    refine ⟨Q.comp (Polynomial.X - 1), ?_⟩
    have h := congrArg (fun R : Polynomial ℚ ↦ R.comp (Polynomial.X - 1)) hQ
    rw [Polynomial.comp_assoc, h1, Polynomial.comp_X, Polynomial.mul_comp,
      Polynomial.pow_comp] at h
    simpa only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] using h
  have hmon : ((Polynomial.X - 1 : Polynomial ℤ) ^ d).Monic :=
    (Polynomial.monic_X_sub_C (1 : ℤ)).pow d
  have hmonQ : ((Polynomial.X - 1 : Polynomial ℚ) ^ d).Monic := by
    simpa using (Polynomial.monic_X_sub_C (1 : ℚ)).pow d
  have hmap : (P %ₘ ((Polynomial.X - 1 : Polynomial ℤ) ^ d)).map (Int.castRingHom ℚ) =
      (P.map (Int.castRingHom ℚ)) %ₘ ((Polynomial.X - 1 : Polynomial ℚ) ^ d) := by
    simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
      using Polynomial.map_modByMonic (p := P) (Int.castRingHom ℚ) hmon
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmonQ).mpr hdvdQ] at hmap
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mp
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap))

end

end Papers.arxiv_2106_03247
