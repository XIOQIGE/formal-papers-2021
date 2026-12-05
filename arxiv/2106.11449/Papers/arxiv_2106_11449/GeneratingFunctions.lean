module
/- Source paper attribution (adapted work):
   Authors: Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Title: "On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction
   Approach", arXiv:2106.11449 (arXiv:2106.11449v1), https://arxiv.org/abs/2106.11449
   Copyright © 2021 Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5 disclaimer of warranties in CC BY 4.0).
   Adaptation notice: This file is part of an AI-generated Lean 4 formalization adapted and
   modified from the mathematical statements and proofs of the source preprint.
   Non-endorsement: Nothing in this formalization implies endorsement by the original authors. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2106_11449.Preliminaries

import Mathlib.Analysis.Analytic.Binomial

/-!
# Generating Functions and Closed-Form Denumerants

This module develops formal power series generating functions, convergent real power series on
`(-1, 1)`, real `iteratedDeriv` Taylor coefficient formulas, the `t = 0` order-reduction
derivative convolution identity, and partial-fraction closed forms for `(1, 2)` and `(1, 2, 3)`
associated with Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat, *On the Solutions of Three
Variable Frobenius Related Problems Using Order Reduction Approach* (`arXiv:2106.11449v1`).

## Main declarations

- **Formal power series generating functions**:
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries_def`,
  `Papers.«arxiv-2106.11449».coeff_twoVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries_eq_denumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_def`,
  `Papers.«arxiv-2106.11449».coeff_threeVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_eq_denumerantSeries`,
  `Papers.«arxiv-2106.11449».one_sub_X_pow_mul_one_sub_X_pow_mul_twoVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_mul_one_sub_X_pow`,
  `Papers.«arxiv-2106.11449».one_sub_X_pow_mul_threeVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries_eq_inv_mul_inv`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_eq_inv_mul_inv_mul_inv`.
- **Convergent real series and Taylor derivative formulas**:
  `Papers.«arxiv-2106.11449».hasSum_twoVarSolCount_mul_pow`,
  `Papers.«arxiv-2106.11449».hasSum_threeVarSolCount_mul_pow`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_iteratedDeriv_div_factorial`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_iteratedDeriv_div_factorial`.
- **Derivative convolution at zero and off-origin separation**:
  `Papers.«arxiv-2106.11449».iteratedDeriv_inv_one_sub_pow_three_zero`,
  `Papers.«arxiv-2106.11449».iteratedDeriv_inv_one_sub_pow_three_half_ne_sum`.
- **Closed form for `(p, q) = (1, 2)`**:
  `Papers.«arxiv-2106.11449».one_div_one_sub_mul_one_sub_sq`,
  `Papers.«arxiv-2106.11449».hasSum_twoVarSolCount_one_two_mul_pow`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_cast_real`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_eq_div_add_one`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_14`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_11`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_8`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_5`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_2`.
- **Closed form for `(p, q, l) = (1, 2, 3)`**:
  `Papers.«arxiv-2106.11449».cubeRootUnity`,
  `Papers.«arxiv-2106.11449».cubeRootUnity_def`,
  `Papers.«arxiv-2106.11449».cubeRootUnity_eq_cos_add_sin_mul_I`,
  `Papers.«arxiv-2106.11449».norm_cubeRootUnity`,
  `Papers.«arxiv-2106.11449».cubeRootUnity_pow_three`,
  `Papers.«arxiv-2106.11449».cubeRootUnity_ne_one`,
  `Papers.«arxiv-2106.11449».one_add_cubeRootUnity_add_sq`,
  `Papers.«arxiv-2106.11449».one_div_one_sub_mul_one_sub_sq_mul_one_sub_cube`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_cast_real`,
  `Papers.«arxiv-2106.11449».abs_threeVarSolCount_one_two_3_rem_le`,
  `Papers.«arxiv-2106.11449».abs_threeVarSolCount_one_two_3_sub_lt_half`,
  `Papers.«arxiv-2106.11449».round_threeVarSolCount_one_two_3`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_eq_div`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_14`,
  `Papers.«arxiv-2106.11449».round_seventeen_sq_div_twelve`.

## Source correspondence

- `arXiv:2106.11449v1`, Section 2, Remark 2.6 (`\label{rem:2.2}`, lines 522–555):
  Eq. `\label{0.3-2}` and Eq. `\label{0.4-2}` in
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_eq_denumerantSeries`,
  `Papers.«arxiv-2106.11449».one_sub_X_pow_mul_threeVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_eq_inv_mul_inv_mul_inv`,
  `Papers.«arxiv-2106.11449».hasSum_threeVarSolCount_mul_pow`, and
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_iteratedDeriv_div_factorial`;
  `(1, 2, 3)` cube root of unity, partial fraction decomposition, trigonometric closed form,
  error bound `≤ 32 / 72 < 1 / 2`, nearest-integer formula, and `N(1, 2, 3, 14) = 24` in
  `Papers.«arxiv-2106.11449».cubeRootUnity`,
  `Papers.«arxiv-2106.11449».one_div_one_sub_mul_one_sub_sq_mul_one_sub_cube`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_cast_real`,
  `Papers.«arxiv-2106.11449».abs_threeVarSolCount_one_two_3_rem_le`,
  `Papers.«arxiv-2106.11449».abs_threeVarSolCount_one_two_3_sub_lt_half`,
  `Papers.«arxiv-2106.11449».round_threeVarSolCount_one_two_3`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_eq_div`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_one_two_3_14`, and
  `Papers.«arxiv-2106.11449».round_seventeen_sq_div_twelve`.
- `arXiv:2106.11449v1`, Section 3, Remark 3.4 (`\label{rem:3.1}`, lines 718–767):
  Eq. `\label{0.3-3}` and Eq. `\label{0.4-3}` in
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries_eq_denumerantSeries`,
  `Papers.«arxiv-2106.11449».one_sub_X_pow_mul_one_sub_X_pow_mul_twoVarDenumerantSeries`,
  `Papers.«arxiv-2106.11449».twoVarDenumerantSeries_eq_inv_mul_inv`,
  `Papers.«arxiv-2106.11449».hasSum_twoVarSolCount_mul_pow`, and
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_iteratedDeriv_div_factorial`; order-reduction
  relation in `Papers.«arxiv-2106.11449».threeVarDenumerantSeries_mul_one_sub_X_pow` and
  `Papers.«arxiv-2106.11449».iteratedDeriv_inv_one_sub_pow_three_zero`; `(1, 2)` partial
  fractions, exact formula, and concrete values in
  `Papers.«arxiv-2106.11449».one_div_one_sub_mul_one_sub_sq`,
  `Papers.«arxiv-2106.11449».hasSum_twoVarSolCount_one_two_mul_pow`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_cast_real`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_eq_div_add_one`, and
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_two_{14,11,8,5,2}`.

## Formalization notes

- **Section 3, Remark 3.4 (`arXiv:2106.11449v1`, line 746)**: The display identity equating the
  `n`-th derivative of `((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))⁻¹` to
  `n! * ∑_{k=0}^{⌊n/l⌋} (1 / (n - l * k)!)` times the `(n - l * k)`-th derivative of
  `((1 - t ^ p) * (1 - t ^ q))⁻¹` omits the evaluation at `t = 0` (`|_{t=0}`). The identity holds
  at `t = 0` (`Papers.«arxiv-2106.11449».iteratedDeriv_inv_one_sub_pow_three_zero`), whereas away
  from `t = 0` it fails already at `p = q = l = 1`, `n = 0`, `t = 1 / 2`, where the left-hand side
  equals `8` and the right-hand side equals `4`
  (`Papers.«arxiv-2106.11449».iteratedDeriv_inv_one_sub_pow_three_half_ne_sum`).
-/

public section

namespace Papers.arxiv_2106_11449

open scoped Finset

private theorem twoVarSolCount_sub_eq_ite {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    twoVarSolCount p q n =
      (if q ≤ n then twoVarSolCount p q (n - q) else 0) + if p ∣ n then 1 else 0 := by
  rw [twoVarSolCount_eq_card_finset hp hq,
    ← Finset.card_filter_add_card_filter_not (fun s : ℕ × ℕ ↦ s.2 = 0)
      (s := twoVarSolFinset p q n),
    add_comm]
  congr 1
  · split_ifs with hqn
    · rw [twoVarSolCount_eq_card_finset hp hq]
      refine Finset.card_bij (fun s _ ↦ (s.1, s.2 - 1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hs
        simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq] at hs
        rw [mem_twoVarSolFinset_iff_of_pos hp hq]
        dsimp only at hs ⊢
        have hy_pos : 1 ≤ y := Nat.pos_of_ne_zero hs.2
        have hqy : q ≤ q * y := Nat.le_mul_of_pos_right q hy_pos
        have hmul : q * y = q * (y - 1) + q := by
          calc
            q * y = q * (y - 1 + 1) := by rw [Nat.sub_add_cancel hy_pos]
            _ = q * (y - 1) + q := by ring
        omega
      · intro ⟨x₁, y₁⟩ hs₁ ⟨x₂, y₂⟩ hs₂ heq
        simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq] at hs₁ hs₂
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1, by omega⟩
      · intro ⟨x, y⟩ hs
        rw [mem_twoVarSolFinset_iff_of_pos hp hq] at hs
        refine ⟨(x, y + 1), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, not_false_eq_true, and_true]
        dsimp only at hs ⊢
        have hq1 : q * (y + 1) = q * y + q := by ring
        omega
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hs
      simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq] at hs
      have hqy : q ≤ q * y := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hs.2)
      omega
  · by_cases hdvd : p ∣ n
    · simp only [hdvd, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hdvd
      have hset : (twoVarSolFinset p q (p * k)).filter (fun s ↦ s.2 = 0) = {(k, 0)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hsum, rfl⟩
          simp only [mul_zero, add_zero] at hsum
          exact ⟨Nat.eq_of_mul_eq_mul_left hp hsum, rfl⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by simp, rfl⟩
      rw [hset, Finset.card_singleton]
    · simp only [hdvd, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, y⟩ hs
      simp only [Finset.mem_filter, mem_twoVarSolFinset_iff_of_pos hp hq] at hs
      rcases hs with ⟨hsum, rfl⟩
      exact hdvd ⟨x, by simpa using hsum.symm⟩

private theorem threeVarSolCount_sub_eq {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) :
    threeVarSolCount p q l n =
      (if l ≤ n then threeVarSolCount p q l (n - l) else 0) + twoVarSolCount p q n := by
  rw [threeVarSolCount_eq_sum_twoVarSolCount hp hq hl]
  split_ifs with hln
  · rw [threeVarSolCount_eq_sum_twoVarSolCount hp hq hl (n - l),
      Nat.div_eq_sub_div hl hln, Finset.sum_range_succ']
    simp only [mul_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [mul_add, mul_one, Nat.sub_add_eq, Nat.sub_right_comm]
  · have hdiv : n / l = 0 := Nat.div_eq_of_lt (lt_of_not_ge hln)
    simp [hdiv]

/-! ### Formal power series generating functions -/

/-- Formal generating series `∑_{n ≥ 0} twoVarSolCount p q n · X ^ n` in `PowerSeries R`. -/
noncomputable def twoVarDenumerantSeries (R : Type*) [Semiring R] (p q : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (twoVarSolCount p q n : R)

theorem twoVarDenumerantSeries_def (R : Type*) [Semiring R] (p q : ℕ) :
    twoVarDenumerantSeries R p q = PowerSeries.mk fun n ↦ (twoVarSolCount p q n : R) := by rfl

@[simp, grind =]
theorem coeff_twoVarDenumerantSeries {R : Type*} [Semiring R] (p q n : ℕ) :
    PowerSeries.coeff n (twoVarDenumerantSeries R p q) = (twoVarSolCount p q n : R) :=
  PowerSeries.coeff_mk n _

/-- Bridge between `twoVarDenumerantSeries R p q` and `Nat.denumerantSeries R ![p, q]`. -/
theorem twoVarDenumerantSeries_eq_denumerantSeries (R : Type*) [Semiring R] (p q : ℕ) :
    twoVarDenumerantSeries R p q = Nat.denumerantSeries R ![p, q] := by
  ext n
  rw [coeff_twoVarDenumerantSeries, Nat.coeff_denumerantSeries, twoVarSolCount_eq_denumerant]

/-- Formal generating series `∑_{n ≥ 0} threeVarSolCount p q l n · X ^ n` in `PowerSeries R`. -/
noncomputable def threeVarDenumerantSeries (R : Type*) [Semiring R] (p q l : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (threeVarSolCount p q l n : R)

theorem threeVarDenumerantSeries_def (R : Type*) [Semiring R] (p q l : ℕ) :
    threeVarDenumerantSeries R p q l =
      PowerSeries.mk fun n ↦ (threeVarSolCount p q l n : R) := by rfl

@[simp, grind =]
theorem coeff_threeVarDenumerantSeries {R : Type*} [Semiring R] (p q l n : ℕ) :
    PowerSeries.coeff n (threeVarDenumerantSeries R p q l) = (threeVarSolCount p q l n : R) :=
  PowerSeries.coeff_mk n _

/-- Bridge between `threeVarDenumerantSeries R p q l` and
`Nat.denumerantSeries R ![p, q, l]`. -/
theorem threeVarDenumerantSeries_eq_denumerantSeries (R : Type*) [Semiring R] (p q l : ℕ) :
    threeVarDenumerantSeries R p q l = Nat.denumerantSeries R ![p, q, l] := by
  ext n
  rw [coeff_threeVarDenumerantSeries, Nat.coeff_denumerantSeries, threeVarSolCount_eq_denumerant]

/-- Formal generating-function identity for two-variable nonnegative Diophantine counts:
`((1 - X ^ p) * (1 - X ^ q)) * twoVarDenumerantSeries R p q = 1` over any commutative ring `R`
whenever `0 < p` and `0 < q`. -/
theorem one_sub_X_pow_mul_one_sub_X_pow_mul_twoVarDenumerantSeries
    {R : Type*} [CommRing R] {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ((1 : PowerSeries R) - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) *
      twoVarDenumerantSeries R p q = 1 := by
  let S : PowerSeries R := PowerSeries.mk fun n ↦ if p ∣ n then (1 : R) else 0
  have hS_q : (1 - PowerSeries.X ^ q) * twoVarDenumerantSeries R p q = S := by
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_twoVarDenumerantSeries,
      coeff_twoVarDenumerantSeries, PowerSeries.coeff_mk]
    have hnat := twoVarSolCount_sub_eq_ite hp hq n
    have hcast : (twoVarSolCount p q n : R) =
        (if q ≤ n then (twoVarSolCount p q (n - q) : R) else 0) +
          (if p ∣ n then (1 : R) else 0) := by
      have h1 := congrArg (Nat.cast (R := R)) hnat
      push_cast at h1
      simpa [apply_ite (Nat.cast (R := R))] using h1
    rw [hcast]
    split_ifs <;> ring
  have hS_p : ((1 : PowerSeries R) - PowerSeries.X ^ p) * S = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · have hp0 : ¬ p ≤ 0 := not_le.mpr hp
      simp [hp0]
    · simp only [hn, ↓reduceIte]
      by_cases hpn : p ≤ n
      · have hdvd : p ∣ n ↔ p ∣ n - p := by
          have hsub : n - p + p = n := Nat.sub_add_cancel hpn
          exact ⟨fun h ↦ (Nat.dvd_add_left (dvd_refl p)).mp (by rwa [hsub]),
            fun h ↦ by have h' : p ∣ n - p + p := dvd_add h (dvd_refl p); rwa [hsub] at h'⟩
        by_cases hd : p ∣ n
        · have hd' : p ∣ n - p := hdvd.mp hd
          simp [hpn, hd, hd']
        · have hd' : ¬ p ∣ n - p := mt hdvd.mpr hd
          simp [hpn, hd, hd']
      · have hnot : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (lt_of_not_ge hpn)
        simp [hpn, hnot]
  rw [mul_assoc, hS_q, hS_p]

/-- Formal order-reduction identity relating three-variable and two-variable denumerant series:
`threeVarDenumerantSeries R p q l * (1 - X ^ l) = twoVarDenumerantSeries R p q` whenever
`0 < p`, `0 < q`, and `0 < l`. -/
theorem threeVarDenumerantSeries_mul_one_sub_X_pow {R : Type*} [CommRing R]
    {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) :
    threeVarDenumerantSeries R p q l * (1 - PowerSeries.X ^ l) =
      twoVarDenumerantSeries R p q := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_threeVarDenumerantSeries,
    coeff_threeVarDenumerantSeries, coeff_twoVarDenumerantSeries]
  have hnat := threeVarSolCount_sub_eq hp hq hl n
  have hcast : (threeVarSolCount p q l n : R) =
      (if l ≤ n then (threeVarSolCount p q l (n - l) : R) else 0) +
        (twoVarSolCount p q n : R) := by
    have h1 := congrArg (Nat.cast (R := R)) hnat
    push_cast at h1
    simpa [apply_ite (Nat.cast (R := R))] using h1
  rw [hcast]
  split_ifs <;> ring

/-- Formal generating-function identity for three-variable nonnegative Diophantine counts:
`((1 - X ^ p) * (1 - X ^ q) * (1 - X ^ l)) * threeVarDenumerantSeries R p q l = 1` over any
commutative ring `R` whenever `0 < p`, `0 < q`, and `0 < l`. -/
theorem one_sub_X_pow_mul_threeVarDenumerantSeries {R : Type*} [CommRing R]
    {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) :
    ((1 : PowerSeries R) - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ l) *
      threeVarDenumerantSeries R p q l = 1 := by
  calc
    ((1 : PowerSeries R) - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ l) *
        threeVarDenumerantSeries R p q l
        = ((1 : PowerSeries R) - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) *
            (threeVarDenumerantSeries R p q l * (1 - PowerSeries.X ^ l)) := by ring
    _ = ((1 : PowerSeries R) - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) *
          twoVarDenumerantSeries R p q := by
            rw [threeVarDenumerantSeries_mul_one_sub_X_pow hp hq hl]
    _ = 1 := one_sub_X_pow_mul_one_sub_X_pow_mul_twoVarDenumerantSeries hp hq

private theorem constantCoeff_one_sub_X_pow_ne_zero {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    PowerSeries.constantCoeff ((1 : PowerSeries K) - PowerSeries.X ^ m) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  simp [hm.ne'.symm]

/-- Over a field `K`, `twoVarDenumerantSeries K p q = (1 - X ^ p)⁻¹ * (1 - X ^ q)⁻¹` whenever
`0 < p` and `0 < q`. -/
theorem twoVarDenumerantSeries_eq_inv_mul_inv {K : Type*} [Field K]
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    twoVarDenumerantSeries K p q = (1 - PowerSeries.X ^ p)⁻¹ * (1 - PowerSeries.X ^ q)⁻¹ := by
  have hp0 := constantCoeff_one_sub_X_pow_ne_zero (K := K) hp
  have hq0 := constantCoeff_one_sub_X_pow_ne_zero (K := K) hq
  have hmul : twoVarDenumerantSeries K p q *
      ((1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q)) = 1 := by
    rw [mul_comm]
    exact one_sub_X_pow_mul_one_sub_X_pow_mul_twoVarDenumerantSeries hp hq
  have h1 : twoVarDenumerantSeries K p q * (1 - PowerSeries.X ^ p) = (1 - PowerSeries.X ^ q)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hq0).mpr (by linear_combination hmul)
  rw [mul_comm (1 - PowerSeries.X ^ p)⁻¹]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hp0).mpr h1

/-- Over a field `K`,
`threeVarDenumerantSeries K p q l = (1 - X ^ p)⁻¹ * (1 - X ^ q)⁻¹ * (1 - X ^ l)⁻¹` whenever
`0 < p`, `0 < q`, and `0 < l`. -/
theorem threeVarDenumerantSeries_eq_inv_mul_inv_mul_inv {K : Type*} [Field K]
    {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) :
    threeVarDenumerantSeries K p q l =
      (1 - PowerSeries.X ^ p)⁻¹ * (1 - PowerSeries.X ^ q)⁻¹ * (1 - PowerSeries.X ^ l)⁻¹ := by
  have hl0 := constantCoeff_one_sub_X_pow_ne_zero (K := K) hl
  rw [← twoVarDenumerantSeries_eq_inv_mul_inv hp hq]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hl0).mpr
    (threeVarDenumerantSeries_mul_one_sub_X_pow hp hq hl)

/-! ### Convergent real generating series and Taylor derivative formulas -/

private def geomMulIndicator (m : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  if m ∣ n then t ^ n else 0

private theorem hasSum_geomMulIndicator {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| < 1) :
    HasSum (geomMulIndicator m t) (1 - t ^ m)⁻¹ := by
  have hpow : |t ^ m| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg t) ht hm.ne'
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hm h
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
  · by_cases hdvd : m ∣ n
    · exact absurd ⟨n / m, Nat.mul_div_cancel' hdvd⟩ hn
    · simp [geomMulIndicator, hdvd]
  · exact (hasSum_geometric_of_abs_lt_one hpow).congr_fun fun k ↦ by
      simp [geomMulIndicator, pow_mul]

private theorem summable_norm_geomMulIndicator {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : |t| < 1) :
    Summable fun n : ℕ ↦ ‖geomMulIndicator m t n‖ := by
  have hsum := (hasSum_geomMulIndicator hm (t := |t|) (by simpa [abs_abs] using ht)).summable
  refine hsum.congr fun n ↦ ?_
  dsimp only [geomMulIndicator]
  split_ifs <;> simp [Real.norm_eq_abs]

/-- For `0 < p`, `0 < q`, and `|t| < 1`, the generating series
`∑_{n ≥ 0} twoVarSolCount p q n · t ^ n` converges to `1 / ((1 - t ^ p) * (1 - t ^ q))`. -/
theorem hasSum_twoVarSolCount_mul_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (twoVarSolCount p q n : ℝ) * t ^ n) (1 / ((1 - t ^ p) * (1 - t ^ q))) := by
  have hp_sum := hasSum_geomMulIndicator hp ht
  have hq_sum := hasSum_geomMulIndicator hq ht
  have hp_norm := summable_norm_geomMulIndicator hp ht
  have hq_norm := summable_norm_geomMulIndicator hq ht
  have hprod :
      HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
          geomMulIndicator p t kl.1 * geomMulIndicator q t kl.2)
        ((1 - t ^ p)⁻¹ * (1 - t ^ q)⁻¹) := by
    have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hp_norm hq_norm).of_norm.hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp_norm hq_norm,
      hp_sum.tsum_eq, hq_sum.tsum_eq] at hs
  rw [← one_div, ← one_div, one_div_mul_one_div] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hsum_eq :
      ∑ kl ∈ Finset.antidiagonal n, geomMulIndicator p t kl.1 * geomMulIndicator q t kl.2 =
        ∑ kl ∈ (Finset.antidiagonal n).filter (fun kl ↦ p ∣ kl.1 ∧ q ∣ kl.2), t ^ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    dsimp only [geomMulIndicator]
    by_cases hp1 : p ∣ kl.1 <;> by_cases hq2 : q ∣ kl.2 <;> simp [hp1, hq2, ← pow_add, hadd]
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [twoVarSolCount_eq_card_finset hp hq]
  congr 1
  refine Finset.card_bij (fun (s : ℕ × ℕ) _ ↦ (p * s.1, q * s.2)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hs
    rw [mem_twoVarSolFinset_iff_of_pos hp hq] at hs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, dvd_mul_right, and_self, and_true]
    exact hs
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hp heq.1, Nat.eq_of_mul_eq_mul_left hq heq.2⟩
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab
    refine ⟨(a / p, b / q), ?_, ?_⟩
    · rw [mem_twoVarSolFinset_iff_of_pos hp hq]
      dsimp only
      rw [Nat.mul_div_cancel' hab.2.1, Nat.mul_div_cancel' hab.2.2]
      exact hab.1
    · simp [Nat.mul_div_cancel' hab.2.1, Nat.mul_div_cancel' hab.2.2]

/-- For `0 < p`, `0 < q`, `0 < l`, and `|t| < 1`, the generating series
`∑_{n ≥ 0} threeVarSolCount p q l n · t ^ n` converges to
`1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))`. -/
theorem hasSum_threeVarSolCount_mul_pow {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (threeVarSolCount p q l n : ℝ) * t ^ n)
      (1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))) := by
  let a : ℕ → ℝ := fun n ↦ (twoVarSolCount p q n : ℝ) * t ^ n
  have ha_sum : HasSum a (1 / ((1 - t ^ p) * (1 - t ^ q))) :=
    hasSum_twoVarSolCount_mul_pow hp hq ht
  have ha_norm : Summable fun n : ℕ ↦ ‖a n‖ := by
    have hs := (hasSum_twoVarSolCount_mul_pow hp hq (t := |t|)
      (by simpa [abs_abs] using ht)).summable
    refine hs.congr fun n ↦ ?_
    simp [a, Real.norm_eq_abs]
  have hl_sum := hasSum_geomMulIndicator hl ht
  have hl_norm := summable_norm_geomMulIndicator hl ht
  have hprod :
      HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * geomMulIndicator l t kl.2)
        ((1 / ((1 - t ^ p) * (1 - t ^ q))) * (1 - t ^ l)⁻¹) := by
    have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hl_norm).of_norm.hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hl_norm,
      ha_sum.tsum_eq, hl_sum.tsum_eq] at hs
  rw [← one_div, one_div_mul_one_div] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hsum_eq :
      ∑ kl ∈ Finset.antidiagonal n, a kl.1 * geomMulIndicator l t kl.2 =
        ∑ kl ∈ (Finset.antidiagonal n).filter (fun kl ↦ l ∣ kl.2),
          (twoVarSolCount p q kl.1 : ℝ) * t ^ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hadd : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    dsimp only [a, geomMulIndicator]
    split_ifs with hd
    · rw [mul_assoc, ← pow_add, hadd]
    · simp
  rw [hsum_eq]
  have hbij :
      ∑ kl ∈ (Finset.antidiagonal n).filter (fun kl ↦ l ∣ kl.2),
          (twoVarSolCount p q kl.1 : ℝ) * t ^ n =
        ∑ k ∈ Finset.range (n / l + 1), (twoVarSolCount p q (n - l * k) : ℝ) * t ^ n := by
    refine Finset.sum_bij (fun kl _ ↦ kl.2 / l) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at huv
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl]
      have hvn : v ≤ n := by omega
      have hv : v / l * l ≤ n := by
        rw [Nat.div_mul_cancel huv.2]
        exact hvn
      exact hv
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at h₁ h₂
      have hv : v₁ = v₂ := by
        calc
          v₁ = l * (v₁ / l) := (Nat.mul_div_cancel' h₁.2).symm
          _ = l * (v₂ / l) := by rw [heq]
          _ = v₂ := Nat.mul_div_cancel' h₂.2
      ext <;> omega
    · intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hl] at hk
      refine ⟨(n - l * k, l * k), ?_, Nat.mul_div_cancel_left k hl⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, dvd_mul_right, and_true]
      rw [mul_comm] at hk
      omega
    · intro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at huv
      have hu : u = n - l * (v / l) := by
        have hv : l * (v / l) = v := Nat.mul_div_cancel' huv.2
        omega
      rw [hu]
  rw [hbij, ← Finset.sum_mul, threeVarSolCount_eq_sum_twoVarSolCount hp hq hl n]
  push_cast
  rfl

private lemma coeff_eq_iteratedDeriv_div_factorial_of_hasSum_nhds
    (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ᶠ t in nhds (0 : ℝ), HasSum (fun n : ℕ ↦ c n * t ^ n) (f t)) (n : ℕ) :
    c n = iteratedDeriv n f 0 / (Nat.factorial n : ℝ) := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hp : HasFPowerSeriesAt f p 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine hf.mono fun t ht ↦ ?_
    simpa only [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add]
      using ht
  obtain ⟨r, hr⟩ := hp
  have hfac := hr.factorial_smul 1 n
  simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul] at hfac
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hne, mul_comm, hfac]

/-- Taylor-coefficient representation of `twoVarSolCount p q n` as the `n`-th iterated
derivative at `t = 0` of `1 / ((1 - t ^ p) * (1 - t ^ q))` divided by `n!`. -/
theorem twoVarSolCount_eq_iteratedDeriv_div_factorial
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (twoVarSolCount p q n : ℝ) =
      iteratedDeriv n (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q))) 0 / (Nat.factorial n : ℝ) := by
  refine coeff_eq_iteratedDeriv_div_factorial_of_hasSum_nhds
    (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q)))
    (fun k : ℕ ↦ (twoVarSolCount p q k : ℝ)) ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  exact hasSum_twoVarSolCount_mul_pow hp hq ht

/-- Taylor-coefficient representation of `threeVarSolCount p q l n` as the `n`-th iterated
derivative at `t = 0` of `1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))` divided by `n!`. -/
theorem threeVarSolCount_eq_iteratedDeriv_div_factorial
    {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    (threeVarSolCount p q l n : ℝ) =
      iteratedDeriv n (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))) 0 /
        (Nat.factorial n : ℝ) := by
  refine coeff_eq_iteratedDeriv_div_factorial_of_hasSum_nhds
    (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l)))
    (fun k : ℕ ↦ (threeVarSolCount p q l k : ℝ)) ?_ n
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  exact hasSum_threeVarSolCount_mul_pow hp hq hl ht

/-! ### Iterated-derivative convolution at zero and off-origin separation -/

/-- Order-reduction convolution formula at `t = 0`: for `0 < p`, `0 < q`, `0 < l`, and `n : ℕ`,
the `n`-th derivative of `t ↦ 1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))` at `0` equals
`n!` times `∑ k ∈ Finset.range (n / l + 1), (1 / (n - l * k)!) * iteratedDeriv (n - l * k) f 0`,
where `f t = 1 / ((1 - t ^ p) * (1 - t ^ q))`. -/
theorem iteratedDeriv_inv_one_sub_pow_three_zero
    {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q) * (1 - t ^ l))) 0 =
      (Nat.factorial n : ℝ) * ∑ k ∈ Finset.range (n / l + 1),
        (1 / (Nat.factorial (n - l * k) : ℝ)) *
          iteratedDeriv (n - l * k) (fun t : ℝ ↦ 1 / ((1 - t ^ p) * (1 - t ^ q))) 0 := by
  have h3 := threeVarSolCount_eq_iteratedDeriv_div_factorial hp hq hl n
  have hfac_n : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac_n] at h3
  rw [← h3, threeVarSolCount_eq_sum_twoVarSolCount hp hq hl n]
  push_cast
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := twoVarSolCount_eq_iteratedDeriv_div_factorial hp hq (n - l * k)
  rw [h2, div_eq_mul_inv, one_div, mul_comm]

/-- Counterexample showing that the `iteratedDeriv` order-reduction identity fails away from
`t = 0`: at `p = q = l = 1`, `n = 0`, and `t = 1 / 2`, the left-hand side is `8` while the
right-hand side is `4`. -/
theorem iteratedDeriv_inv_one_sub_pow_three_half_ne_sum :
    iteratedDeriv 0 (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 1) * (1 - t ^ 1))) (1 / 2) ≠
      (Nat.factorial 0 : ℝ) * ∑ k ∈ Finset.range (0 / 1 + 1),
        (1 / (Nat.factorial (0 - 1 * k) : ℝ)) *
          iteratedDeriv (0 - 1 * k) (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 1))) (1 / 2) := by
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_div,
    zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, div_self, ne_eq,
    one_ne_zero, not_false_eq_true]
  norm_num

/-! ### Partial fractions and closed forms for `(1, 2)` -/

/-- Partial fraction decomposition of `1 / ((1 - t) * (1 - t ^ 2))` for `t ≠ 1` and `t ≠ -1`. -/
theorem one_div_one_sub_mul_one_sub_sq {t : ℝ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    1 / ((1 - t) * (1 - t ^ 2)) =
      (1 / 4 : ℝ) * (1 / (1 + t) + 1 / (1 - t) + 2 / (1 - t) ^ 2) := by
  have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hadd : 1 + t ≠ 0 := fun h ↦ ht2 (by linarith)
  have hsq : 1 - t ^ 2 ≠ 0 := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
    exact mul_ne_zero hsub hadd
  field_simp
  ring

/-- Convergent real series expansion of `1 / ((1 - t) * (1 - t ^ 2))` on `|t| < 1`. -/
theorem hasSum_twoVarSolCount_one_two_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ ((2 * (n : ℝ) + 3 + (-1 : ℝ) ^ n) / 4) * t ^ n)
      (1 / ((1 - t) * (1 - t ^ 2))) := by
  have ht1 : t ≠ 1 := fun h ↦ by subst h; norm_num at ht
  have ht2 : t ≠ -1 := fun h ↦ by subst h; norm_num at ht
  rw [one_div_one_sub_mul_one_sub_sq ht1 ht2]
  have h_neg : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * t ^ n) (1 / (1 + t)) := by
    have hs := hasSum_geometric_of_abs_lt_one (r := -t) (by simpa [abs_neg] using ht)
    rw [sub_neg_eq_add, ← one_div] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [← mul_pow, neg_one_mul]
  have h_one : HasSum (fun n : ℕ ↦ (1 : ℝ) * t ^ n) (1 / (1 - t)) := by
    simpa [one_div] using hasSum_geometric_of_abs_lt_one ht
  have h_sq : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * t ^ n) (1 / (1 - t) ^ 2) := by
    have hnorm : Summable fun n : ℕ ↦ ‖t ^ n‖ :=
      (hasSum_geometric_of_abs_lt_one (r := |t|) (by simpa [abs_abs] using ht)).summable.congr
        fun n ↦ by simp [Real.norm_eq_abs]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
    rw [(hasSum_geometric_of_abs_lt_one ht).tsum_eq, ← one_div, one_div_mul_one_div, ← sq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    have hterm : ∀ k ∈ Finset.range (n + 1), t ^ k * t ^ (n - k) = t ^ n := fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  have hcomb := ((h_neg.add h_one).add (h_sq.mul_left 2)).mul_left (1 / 4 : ℝ)
  rw [← mul_div_assoc, mul_one] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  ring

/-- Real closed form for `twoVarSolCount 1 2 n`: `(2 * n + 3 + (-1) ^ n) / 4`. -/
theorem twoVarSolCount_one_two_cast_real (n : ℕ) :
    (twoVarSolCount 1 2 n : ℝ) = (2 * (n : ℝ) + 3 + (-1 : ℝ) ^ n) / 4 := by
  have h1 := twoVarSolCount_eq_iteratedDeriv_div_factorial
    (p := 1) (q := 2) zero_lt_one zero_lt_two n
  have h2 : (2 * (n : ℝ) + 3 + (-1 : ℝ) ^ n) / 4 =
      iteratedDeriv n (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 2))) 0 / (Nat.factorial n : ℝ) := by
    refine coeff_eq_iteratedDeriv_div_factorial_of_hasSum_nhds
      (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 2)))
      (fun k : ℕ ↦ (2 * (k : ℝ) + 3 + (-1 : ℝ) ^ k) / 4) ?_ n
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simpa [pow_one] using hasSum_twoVarSolCount_one_two_mul_pow ht
  exact h1.trans h2.symm

/-- Integer closed form for `twoVarSolCount 1 2 n`: `n / 2 + 1`. -/
theorem twoVarSolCount_one_two_eq_div_add_one (n : ℕ) :
    twoVarSolCount 1 2 n = n / 2 + 1 := by
  have hreal := twoVarSolCount_one_two_cast_real n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hcast : ((twoVarSolCount 1 2 (k + k) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [hreal]
      have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      push_cast
      linarith
    have hnat : twoVarSolCount 1 2 (k + k) = k + 1 := Nat.cast_injective hcast
    omega
  · have hcast : ((twoVarSolCount 1 2 (2 * k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      rw [hreal]
      have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      push_cast
      linarith
    have hnat : twoVarSolCount 1 2 (2 * k + 1) = k + 1 := Nat.cast_injective hcast
    omega

/-- Evaluation `twoVarSolCount 1 2 14 = 8`. -/
theorem twoVarSolCount_one_two_14 : twoVarSolCount 1 2 14 = 8 := by
  rw [twoVarSolCount_one_two_eq_div_add_one]

/-- Evaluation `twoVarSolCount 1 2 11 = 6`. -/
theorem twoVarSolCount_one_two_11 : twoVarSolCount 1 2 11 = 6 := by
  rw [twoVarSolCount_one_two_eq_div_add_one]

/-- Evaluation `twoVarSolCount 1 2 8 = 5`. -/
theorem twoVarSolCount_one_two_8 : twoVarSolCount 1 2 8 = 5 := by
  rw [twoVarSolCount_one_two_eq_div_add_one]

/-- Evaluation `twoVarSolCount 1 2 5 = 3`. -/
theorem twoVarSolCount_one_two_5 : twoVarSolCount 1 2 5 = 3 := by
  rw [twoVarSolCount_one_two_eq_div_add_one]

/-- Evaluation `twoVarSolCount 1 2 2 = 2`. -/
theorem twoVarSolCount_one_two_2 : twoVarSolCount 1 2 2 = 2 := by
  rw [twoVarSolCount_one_two_eq_div_add_one]

/-! ### Cube root of unity, partial fractions, and closed forms for `(1, 2, 3)` -/

/-- Primitive third root of unity `ω = exp (2 * π * I / 3)`. -/
noncomputable def cubeRootUnity : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem cubeRootUnity_def :
    cubeRootUnity = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl

/-- Trigonometric expansion `ω = cos (2 * π / 3) + sin (2 * π / 3) * I`. -/
theorem cubeRootUnity_eq_cos_add_sin_mul_I :
    cubeRootUnity = Complex.cos (2 * Real.pi / 3) + Complex.sin (2 * Real.pi / 3) * Complex.I := by
  rw [cubeRootUnity_def, show (2 * Real.pi * Complex.I / 3 : ℂ) = (2 * Real.pi / 3 : ℂ) * Complex.I
    by ring, Complex.exp_mul_I]

/-- Unit modulus `‖ω‖ = 1` of the primitive cube root of unity. -/
@[simp]
theorem norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  rw [cubeRootUnity_def, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `ω ^ 3 = 1`. -/
theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  rw [cubeRootUnity_def, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
      push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-- `ω ≠ 1`. -/
theorem cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  intro h
  have hre : cubeRootUnity.re = (1 : ℂ).re := congrArg Complex.re h
  rw [cubeRootUnity_def, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-- Cyclotomic relation `1 + ω + ω ^ 2 = 0`. -/
theorem one_add_cubeRootUnity_add_sq : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
  have hfac : (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2) = 0 := by
    linear_combination cubeRootUnity_pow_three
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr cubeRootUnity_ne_one)

/-- Complex partial-fraction decomposition of `1 / ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3))`
in terms of `ω = cubeRootUnity`. -/
theorem one_div_one_sub_mul_one_sub_sq_mul_one_sub_cube {t : ℂ}
    (h1 : 1 - t ≠ 0) (h2 : 1 + t ≠ 0) (h3 : 1 - cubeRootUnity * t ≠ 0)
    (h4 : 1 - cubeRootUnity ^ 2 * t ≠ 0) :
    1 / ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3)) =
      1 / (6 * (1 - t) ^ 3) + 1 / (4 * (1 - t) ^ 2) + 17 / (72 * (1 - t)) +
        1 / (8 * (1 + t)) + 1 / (9 * (1 - cubeRootUnity * t)) +
        1 / (9 * (1 - cubeRootUnity ^ 2 * t)) := by
  set ω := cubeRootUnity
  have hcube : ω ^ 3 = 1 := cubeRootUnity_pow_three
  have hcyc : 1 + ω + ω ^ 2 = 0 := one_add_cubeRootUnity_add_sq
  have hsum_ω : ω + ω ^ 2 = -1 := by linear_combination hcyc
  have hfact : (1 - ω * t) * (1 - ω ^ 2 * t) = 1 + t + t ^ 2 := by
    calc
      (1 - ω * t) * (1 - ω ^ 2 * t) = 1 - (ω + ω ^ 2) * t + ω ^ 3 * t ^ 2 := by ring
      _ = 1 + t + t ^ 2 := by rw [hsum_ω, hcube]; ring
  have hquad_ne : 1 + t + t ^ 2 ≠ 0 := by
    rw [← hfact]
    exact mul_ne_zero h3 h4
  have hpair : 1 / (9 * (1 - ω * t)) + 1 / (9 * (1 - ω ^ 2 * t)) =
      (2 + t) / (9 * (1 + t + t ^ 2)) := by
    rw [← hfact]
    field_simp
    linear_combination -t * hcyc
  have h123 : (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) =
      (1 - t) ^ 3 * (1 + t) * (1 + t + t ^ 2) := by ring
  rw [add_assoc _ (1 / (9 * (1 - ω * t))), hpair, h123]
  field_simp
  ring

private theorem hasSum_closedForm_one_two_three {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 +
          (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3)) * t ^ n)
      (1 / ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3))) := by
  let z : ℂ := (t : ℂ)
  have hz_norm : ‖z‖ < 1 := by simpa [z, Complex.norm_real, Real.norm_eq_abs] using ht
  have hz_eball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact_mod_cast hz_norm
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖z‖ = 1 := by rw [← h]; simp
    linarith
  have hz2 : 1 + z ≠ 0 := fun h ↦ by
    have hz_eq : z = -1 := by linear_combination h
    have : ‖z‖ = 1 := by rw [hz_eq]; simp
    linarith
  have hωz_norm : ‖cubeRootUnity * z‖ < 1 := by
    simpa [norm_mul, norm_cubeRootUnity] using hz_norm
  have hω2z_norm : ‖cubeRootUnity ^ 2 * z‖ < 1 := by
    simpa [norm_mul, norm_pow, norm_cubeRootUnity] using hz_norm
  have hz3 : 1 - cubeRootUnity * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖cubeRootUnity * z‖ = 1 := by rw [← h]; simp
    linarith
  have hz4 : 1 - cubeRootUnity ^ 2 * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖cubeRootUnity ^ 2 * z‖ = 1 := by rw [← h]; simp
    linarith
  have hs1 : HasSum (fun n : ℕ ↦ ((n + 2 : ℂ) * (n + 1) / 12) * z ^ n) (1 / (6 * (1 - z) ^ 3)) := by
    have hs := ((Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero 2).hasSum hz_eball).mul_left
      (1 / 6 : ℂ)
    rw [show (1 / 6 : ℂ) * (1 / (1 - (0 + z)) ^ (2 + 1)) = 1 / (6 * (1 - z) ^ 3) by
      simp only [zero_add]; field_simp] at hs
    refine hs.congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hch : (Nat.choose (2 + n) 2 : ℂ) = (n + 2 : ℂ) * (n + 1) / 2 := by
      have hdiv : 2 ∣ (n + 2) * (n + 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      have hnat : 2 * Nat.choose (2 + n) 2 = (n + 2) * (n + 1) := by
        rw [Nat.add_comm 2 n, Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
        exact Nat.mul_div_cancel' hdiv
      have hcast := congrArg (Nat.cast (R := ℂ)) hnat
      push_cast at hcast
      linear_combination hcast / 2
    rw [hch]
    ring
  have hs2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) / 4) * z ^ n) (1 / (4 * (1 - z) ^ 2)) := by
    have hs := (Complex.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero.hasSum hz_eball).mul_left
      (1 / 4 : ℂ)
    rw [show (1 / 4 : ℂ) * (1 / (1 - (0 + z)) ^ 2) = 1 / (4 * (1 - z) ^ 2) by
      simp only [zero_add]; field_simp] at hs
    refine hs.congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  have hs3 : HasSum (fun n : ℕ ↦ (17 / 72 : ℂ) * z ^ n) (17 / (72 * (1 - z))) := by
    have hs := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (17 / 72 : ℂ)
    rw [show (17 / 72 : ℂ) * (1 - z)⁻¹ = 17 / (72 * (1 - z)) by field_simp] at hs
    exact hs
  have hs4 : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n / 8) * z ^ n) (1 / (8 * (1 + z))) := by
    have hs := (hasSum_geometric_of_norm_lt_one (ξ := -z) (by simpa using hz_norm)).mul_left
      (1 / 8 : ℂ)
    rw [show (1 / 8 : ℂ) * (1 - -z)⁻¹ = 1 / (8 * (1 + z)) by
      rw [sub_neg_eq_add]; field_simp] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hs5 : HasSum (fun n : ℕ ↦ (cubeRootUnity ^ n / 9) * z ^ n)
      (1 / (9 * (1 - cubeRootUnity * z))) := by
    have hs := (hasSum_geometric_of_norm_lt_one hωz_norm).mul_left (1 / 9 : ℂ)
    rw [show (1 / 9 : ℂ) * (1 - cubeRootUnity * z)⁻¹ =
        1 / (9 * (1 - cubeRootUnity * z)) by field_simp] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  have hs6 : HasSum (fun n : ℕ ↦ ((cubeRootUnity ^ 2) ^ n / 9) * z ^ n)
      (1 / (9 * (1 - cubeRootUnity ^ 2 * z))) := by
    have hs := (hasSum_geometric_of_norm_lt_one hω2z_norm).mul_left (1 / 9 : ℂ)
    rw [show (1 / 9 : ℂ) * (1 - cubeRootUnity ^ 2 * z)⁻¹ =
        1 / (9 * (1 - cubeRootUnity ^ 2 * z)) by field_simp] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [mul_pow]
    ring
  have hsum_c := ((((hs1.add hs2).add hs3).add hs4).add hs5).add hs6
  rw [← one_div_one_sub_mul_one_sub_sq_mul_one_sub_cube hz1 hz2 hz3 hz4] at hsum_c
  have hre := Complex.reCLM.hasSum hsum_c
  have hrhs : Complex.reCLM (1 / ((1 - z) * (1 - z ^ 2) * (1 - z ^ 3))) =
      1 / ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3)) := by
    change (1 / ((1 - (t : ℂ)) * (1 - (t : ℂ) ^ 2) * (1 - (t : ℂ) ^ 3))).re = _
    norm_cast
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hω_pair : cubeRootUnity ^ n + (cubeRootUnity ^ 2) ^ n =
      (2 * Real.cos (2 * (n : ℝ) * Real.pi / 3) : ℝ) := by
    have hpow1 : cubeRootUnity ^ n =
        Complex.exp (((2 * (n : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [cubeRootUnity_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hω2_eq : cubeRootUnity ^ 2 =
        Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
      apply mul_right_cancel₀ (b := cubeRootUnity) (by
        intro h0
        have := norm_cubeRootUnity
        rw [h0, norm_zero] at this
        norm_num at this)
      rw [← pow_succ, cubeRootUnity_pow_three, cubeRootUnity_def,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hpow2 : (cubeRootUnity ^ 2) ^ n =
        Complex.exp (((-(2 * (n : ℝ) * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      rw [hω2_eq, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow1, hpow2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  have hcoeff :
      ((n + 2 : ℂ) * (n + 1) / 12 + (n + 1 : ℂ) / 4 + 17 / 72 + (-1 : ℂ) ^ n / 8 +
          cubeRootUnity ^ n / 9 + (cubeRootUnity ^ 2) ^ n / 9) =
        ((((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 +
          (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3) : ℝ) : ℂ) := by
    rw [show ((n + 2 : ℂ) * (n + 1) / 12 + (n + 1 : ℂ) / 4 + 17 / 72 + (-1 : ℂ) ^ n / 8 +
        cubeRootUnity ^ n / 9 + (cubeRootUnity ^ 2) ^ n / 9) =
        (((n : ℂ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℂ) ^ n / 8 +
        (cubeRootUnity ^ n + (cubeRootUnity ^ 2) ^ n) / 9) by ring, hω_pair]
    push_cast
    ring
  simp only [Complex.reCLM_apply]
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, hcoeff]
  dsimp only [z]
  norm_cast

/-- Exact trigonometric closed form for `threeVarSolCount 1 2 3 n`:
`((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 + (2 / 9 : ℝ) * Real.cos (2 * n * π / 3)`. -/
theorem threeVarSolCount_one_two_3_cast_real (n : ℕ) :
    (threeVarSolCount 1 2 3 n : ℝ) =
      ((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 +
        (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3) := by
  have h1 := threeVarSolCount_eq_iteratedDeriv_div_factorial (p := 1) (q := 2) (l := 3)
    zero_lt_one zero_lt_two (by decide) n
  have h2 :
      ((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 +
          (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3) =
        iteratedDeriv n (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 2) * (1 - t ^ 3))) 0 /
          (Nat.factorial n : ℝ) := by
    refine coeff_eq_iteratedDeriv_div_factorial_of_hasSum_nhds
      (fun t : ℝ ↦ 1 / ((1 - t ^ 1) * (1 - t ^ 2) * (1 - t ^ 3)))
      (fun k : ℕ ↦ ((k : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ k / 8 +
        (2 / 9 : ℝ) * Real.cos (2 * (k : ℝ) * Real.pi / 3)) ?_ n
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simpa [pow_one] using hasSum_closedForm_one_two_three ht
  exact h1.trans h2.symm

/-- Uniform bound on the oscillatory remainder in `threeVarSolCount 1 2 3 n`:
`|-(7 / 72) + (-1) ^ n / 8 + (2 / 9) * cos (2 * n * π / 3)| ≤ 32 / 72` and `32 / 72 < 1 / 2`. -/
theorem abs_threeVarSolCount_one_two_3_rem_le (n : ℕ) :
    |-(7 / 72 : ℝ) + (-1 : ℝ) ^ n / 8 + (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3)| ≤
        32 / 72 ∧
      (32 / 72 : ℝ) < 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  calc
    |-(7 / 72 : ℝ) + (-1 : ℝ) ^ n / 8 + (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3)|
        ≤ |-(7 / 72 : ℝ) + (-1 : ℝ) ^ n / 8| +
            |(2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3)| := abs_add_le _ _
    _ ≤ (|-(7 / 72 : ℝ)| + |(-1 : ℝ) ^ n / 8|) +
          |(2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3)| := by
          gcongr; exact abs_add_le _ _
    _ = 7 / 72 + 1 / 8 + (2 / 9 : ℝ) * |Real.cos (2 * (n : ℝ) * Real.pi / 3)| := by
          rw [abs_neg, abs_of_pos (by norm_num), abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 7 / 72 + 1 / 8 + (2 / 9 : ℝ) * 1 := by
          gcongr; exact Real.abs_cos_le_one _
    _ = 32 / 72 := by norm_num

/-- Approximation bound `|threeVarSolCount 1 2 3 n - (n + 3) ^ 2 / 12| < 1 / 2`. -/
theorem abs_threeVarSolCount_one_two_3_sub_lt_half (n : ℕ) :
    |(threeVarSolCount 1 2 3 n : ℝ) - ((n : ℝ) + 3) ^ 2 / 12| < 1 / 2 := by
  rw [threeVarSolCount_one_two_3_cast_real n,
    show ((n : ℝ) + 3) ^ 2 / 12 - 7 / 72 + (-1 : ℝ) ^ n / 8 +
        (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3) - ((n : ℝ) + 3) ^ 2 / 12 =
      -(7 / 72 : ℝ) + (-1 : ℝ) ^ n / 8 + (2 / 9 : ℝ) * Real.cos (2 * (n : ℝ) * Real.pi / 3) by
      ring]
  have ⟨hle, hlt⟩ := abs_threeVarSolCount_one_two_3_rem_le n
  exact hle.trans_lt hlt

/-- Nearest-integer formula `round (((n : ℝ) + 3) ^ 2 / 12) = threeVarSolCount 1 2 3 n`. -/
theorem round_threeVarSolCount_one_two_3 (n : ℕ) :
    round (((n : ℝ) + 3) ^ 2 / 12) = (threeVarSolCount 1 2 3 n : ℤ) := by
  rw [round_eq_iff]
  have hlt := abs_threeVarSolCount_one_two_3_sub_lt_half n
  rw [abs_sub_lt_iff] at hlt
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Integer floor characterization `threeVarSolCount 1 2 3 n = ((n + 3) ^ 2 + 6) / 12`. -/
theorem threeVarSolCount_one_two_3_eq_div (n : ℕ) :
    threeVarSolCount 1 2 3 n = ((n + 3) ^ 2 + 6) / 12 := by
  have hlt := abs_threeVarSolCount_one_two_3_sub_lt_half n
  rw [abs_sub_lt_iff] at hlt
  have hlow : ((n + 3) ^ 2 : ℝ) < 12 * (threeVarSolCount 1 2 3 n : ℝ) + 6 := by
    have : (12 : ℝ) * ((threeVarSolCount 1 2 3 n : ℝ) - ((n : ℝ) + 3) ^ 2 / 12) > -6 := by
      linarith
    linarith
  have hhigh : 12 * (threeVarSolCount 1 2 3 n : ℝ) < ((n + 3) ^ 2 : ℝ) + 6 := by
    have : (12 : ℝ) * ((threeVarSolCount 1 2 3 n : ℝ) - ((n : ℝ) + 3) ^ 2 / 12) < 6 := by
      linarith
    linarith
  have hlow_nat : (n + 3) ^ 2 < 12 * threeVarSolCount 1 2 3 n + 6 := by exact_mod_cast hlow
  have hhigh_nat : 12 * threeVarSolCount 1 2 3 n < (n + 3) ^ 2 + 6 := by exact_mod_cast hhigh
  symm
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Concrete evaluation `threeVarSolCount 1 2 3 14 = 24`. -/
theorem threeVarSolCount_one_two_3_14 : threeVarSolCount 1 2 3 14 = 24 := by
  rw [threeVarSolCount_one_two_3_eq_div]
  norm_num

/-- Concrete nearest-integer evaluation `round (((14 : ℝ) + 3) ^ 2 / 12) = 24`. -/
theorem round_seventeen_sq_div_twelve : round (((14 : ℝ) + 3) ^ 2 / 12) = 24 := by
  simpa [threeVarSolCount_one_two_3_14] using round_threeVarSolCount_one_two_3 14

end Papers.arxiv_2106_11449
