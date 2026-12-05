module

/- Source paper attribution (adapted work):
   Adapted from: Gábor Marcell Molnár and Zsolt Páles,
   "On convex and concave sequences and their applications",
   arXiv:2112.10197 (v1), https://arxiv.org/abs/2112.10197.
   Copyright (c) 2021 Gábor Marcell Molnár and Zsolt Páles, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Power Means and Reciprocal-Shift Power-Sum Estimates

This module formalizes the `k`-variable arithmetic, geometric, and extended-exponent Hölder (power)
means on `Set.Icc (1 : ℤ) k → ℝ`, the power-mean comparison inequalities, and the reciprocal-shift
power-sum functional `F_{r,k}` with its sharp piecewise, geometric-mean, and odd-arity lower bounds
from Section 4 of Molnár and Páles (`arXiv:2112.10197v1`).

## Main declarations

* `k`-variable means and power-mean comparison:
  * `arithMean`, `arithMean_def`, `arithMean_apply`,
    `arithMean_const`, `arithMean_nonneg`, `arithMean_pos`:
    the `k`-variable arithmetic mean `(∑_{i=1}^k u_i) / k`.
  * `geomMean`, `geomMean_def`, `geomMean_of_one_le`,
    `geomMean_const`, `geomMean_nonneg`, `geomMean_pos`:
    the `k`-variable geometric mean `(∏_{i=1}^k u_i)^{1/k}`.
  * `holderMean`, `holderMean_def`, `holderMean_bot`,
    `holderMean_top`, `holderMean_zero`, `holderMean_one`,
    `holderMean_coe_of_ne_zero`, `holderMean_const`,
    `holderMean_const_of_nonneg`, `holderMean_nonneg`, `holderMean_pos`,
    `holderMean_mono`, `holderMean_mono_of_nonneg`:
    the `k`-variable `r`-th power mean `H_{r,k}` for `r ∈ [-∞, ∞]` (`EReal`).
  * `holderMean_le_holderMean`, `holderMean_le_holderMean_of_nonneg`,
    `geomMean_le_arithMean`:
    monotonicity `H_{r,k} ≤ H_{s,k}` for `r ≤ s` and the `k`-variable AM–GM inequality `G_k ≤ A_k`.
* Reciprocal-shift power sum `F_{r,k}` and lower bounds:
  * `reciprocalShiftPowerSum`, `reciprocalShiftPowerSum_def`,
    `reciprocalShiftPowerSum_of_one_le`, `reciprocalShiftPowerSum_one`,
    `reciprocalShiftPowerSum_two`, `reciprocalShiftPowerSum_pos`:
    `F_{r,k}(u) = u_1^r + ∑_{i=1}^{k-1} (1 / u_i + u_{i+1})^r + 1 / u_k^r`.
  * `reciprocalShiftLowerBound`, `reciprocalShiftLowerBound_def`,
    `reciprocalShiftLowerBound_one`, `reciprocalShiftLowerBound_of_le_one`,
    `reciprocalShiftLowerBound_of_one_le`, `reciprocalShiftLowerBound_one_left`,
    `reciprocalShiftLowerBound_two`:
    the piecewise lower-bound expression for `F_{r,k}` across `k = 1`, `r ≤ 1`, and `1 ≤ r`.
  * `two_le_reciprocalShiftPowerSum_one`, `le_reciprocalShiftPowerSum_of_le_one`,
    `le_reciprocalShiftPowerSum_of_one_le`, `reciprocalShiftLowerBound_le`:
    branch-by-branch and unified lower bounds on `F_{r,k}(u)` for positive tuples `u`.
  * `reciprocalShiftWitnessTwo`, `reciprocalShiftWitnessTwo_def`,
    `reciprocalShiftWitnessTwo_apply`, `reciprocalShiftWitnessTwo_pos`,
    `reciprocalShiftPowerSum_witnessTwo`, `reciprocalShiftPowerSum_const_one`,
    `isLeast_reciprocalShiftPowerSum_of_sharp`:
    explicit attainment witnesses and `IsLeast` sharpness for `k ∈ {1, 2}` or `r = 1`.
  * `mul_two_rpow_le_reciprocalShiftLowerBound`,
    `mul_two_rpow_le_reciprocalShiftPowerSum`,
    `mul_two_rpow_eq_reciprocalShiftLowerBound_of_sharp`,
    `isLeast_reciprocalShiftPowerSum_mul_two_rpow_of_sharp`:
    the unified `k 2^{r + (1 - r)/k}` lower bound and its sharpness for `k ∈ {1, 2}` or `r = 1`.
  * `nat_add_one_le_reciprocalShiftPowerSum_of_odd`,
    `isLeast_reciprocalShiftPowerSum_one`,
    `exists_pos_forall_reciprocalShiftLowerBound_lt_of_odd`,
    `exists_pos_forall_reciprocalShiftLowerBound_le_of_odd`,
    `not_exists_pos_reciprocalShiftLowerBound_one_lt`:
    the odd-`k` lower bound `F_{r,k}(u) ≥ k + 1`, its sharpness at `k = 1`, strict small-`r`
    improvement for odd `k ≥ 3`, weak small-`r` comparison for all odd `k`, and exact coincidence
    at the `k = 1` boundary.

## Source correspondence

Formalizes lines 630–771 of Section 4 in Molnár and Páles (`arXiv:2112.10197v1`):
* Definitions of `A_k`, `G_k`, `H_{r,k}` and comparison inequalities `H_{r,k} ≤ H_{s,k}`,
  `G_k ≤ A_k` (lines 630–641):
  `arithMean`, `geomMean`, `holderMean`,
  `holderMean_zero`, `holderMean_one`, `holderMean_le_holderMean`,
  `holderMean_le_holderMean_of_nonneg`, `geomMean_le_arithMean`.
* Definition of `F_{r,k}` (lines 643–649):
  `reciprocalShiftPowerSum`, `reciprocalShiftPowerSum_of_one_le`,
  `reciprocalShiftPowerSum_one`, `reciprocalShiftPowerSum_two`,
  `reciprocalShiftPowerSum_pos`.
* Lemma 4.2 (`\label{LF}`, lines 651–771):
  `reciprocalShiftLowerBound`, `two_le_reciprocalShiftPowerSum_one`,
  `le_reciprocalShiftPowerSum_of_le_one`, `le_reciprocalShiftPowerSum_of_one_le`,
  `reciprocalShiftLowerBound_le`, `reciprocalShiftWitnessTwo`,
  `isLeast_reciprocalShiftPowerSum_of_sharp`,
  `mul_two_rpow_le_reciprocalShiftLowerBound`,
  `mul_two_rpow_le_reciprocalShiftPowerSum`,
  `isLeast_reciprocalShiftPowerSum_mul_two_rpow_of_sharp`,
  `nat_add_one_le_reciprocalShiftPowerSum_of_odd`,
  `isLeast_reciprocalShiftPowerSum_one`,
  `exists_pos_forall_reciprocalShiftLowerBound_lt_of_odd`,
  `exists_pos_forall_reciprocalShiftLowerBound_le_of_odd`,
  `not_exists_pos_reciprocalShiftLowerBound_one_lt`.

## Formalization Notes

* `arXiv:2112.10197v1`, Lemma 4.2 (lines 667–671 and 754–770):
  * For odd `k ∈ ℕ`, Lemma 4.2 states that `F_{r,k} ≥ k + 1` "is sharp if
    `k = 1` and ... is sharper than (14) and (15) if `r` is a sufficiently small positive number."
  * At `k = 1` (which is odd), all three lower bounds (14), (15), and (16) coincide identically
    with `2` for every `r > 0` (`not_exists_pos_reciprocalShiftLowerBound_one_lt`), so
    (16) equals rather than strictly exceeds (14) and (15) at `k = 1`. As noted in the proof
    (lines 754–770), strict small-`r` improvement `2√2 + k - 2 < k + 1` holds for odd `k ≥ 3`
    (`exists_pos_forall_reciprocalShiftLowerBound_lt_of_odd`), while the weak comparison
    holds for all odd `k` (`exists_pos_forall_reciprocalShiftLowerBound_le_of_odd`).
-/

@[expose] public section

namespace Papers.arxiv_2112_10197

/-! ### Finite Integer-Interval and Power Helpers -/

private lemma card_univ_Icc_one (k : ℕ) :
    (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).card = k := by
  rw [Finset.card_univ, Fintype.card_ofFinset (Finset.Icc (1 : ℤ) k) (fun _ ↦ Finset.mem_Icc),
    Int.card_Icc]
  omega

private lemma univ_Icc_one_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩⟩

private lemma sum_uniform_weight {k : ℕ} (hk : 1 ≤ k) :
    ∑ _i : Set.Icc (1 : ℤ) k, (1 / (k : ℝ)) = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, card_univ_Icc_one, nsmul_eq_mul, mul_one_div_cancel hk0]

private lemma two_mul_two_rpow (x : ℝ) : (2 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
  rw [Real.rpow_add two_pos, Real.rpow_one]

private lemma add_self_two_rpow (x : ℝ) : (2 : ℝ) ^ x + (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
  rw [← two_mul, two_mul_two_rpow]

/-! ### `k`-Variable Arithmetic, Geometric, and Hölder Power Means -/

/-- The `k`-variable arithmetic mean `(∑_{i=1}^k u_i) / k` of `u : Set.Icc (1 : ℤ) k → ℝ`
(equal to `0` when `k = 0`). -/
noncomputable def arithMean (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) : ℝ :=
  (∑ i : Set.Icc (1 : ℤ) k, u i) / (k : ℝ)

/-- Definitional unfolding of `arithMean`. -/
theorem arithMean_def (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    arithMean k u = (∑ i : Set.Icc (1 : ℤ) k, u i) / (k : ℝ) := rfl

@[simp, grind =]
theorem arithMean_apply (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    arithMean k u = (∑ i : Set.Icc (1 : ℤ) k, u i) / (k : ℝ) := rfl

/-- The arithmetic mean of a constant `k`-tuple `(c, …, c)` (`1 ≤ k`) equals `c`. -/
theorem arithMean_const {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    arithMean k (fun _ ↦ c) = c := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [arithMean_def, Finset.sum_const, card_univ_Icc_one, nsmul_eq_mul, mul_div_cancel_left₀ c hk0]

/-- Nonnegativity of `arithMean` for nonnegative tuples. -/
theorem arithMean_nonneg {k : ℕ} {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ arithMean k u :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) (Nat.cast_nonneg k)

/-- Strict positivity of `arithMean` for `1 ≤ k` and strictly positive tuples. -/
theorem arithMean_pos {k : ℕ} (hk : 1 ≤ k) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    0 < arithMean k u :=
  div_pos (Finset.sum_pos (fun i _ ↦ hu i) (univ_Icc_one_nonempty hk))
    (Nat.cast_pos.mpr (by omega))

/-- The `k`-variable geometric mean `(∏_{i=1}^k u_i)^{1/k}` of `u : Set.Icc (1 : ℤ) k → ℝ` for
`1 ≤ k` (equal to `0` when `k = 0`). -/
noncomputable def geomMean (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) : ℝ :=
  if 1 ≤ k then (∏ i : Set.Icc (1 : ℤ) k, u i) ^ (1 / (k : ℝ)) else 0

/-- Definitional unfolding of `geomMean`. -/
theorem geomMean_def (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    geomMean k u = if 1 ≤ k then (∏ i : Set.Icc (1 : ℤ) k, u i) ^ (1 / (k : ℝ)) else 0 := rfl

@[simp, grind =]
theorem geomMean_of_one_le {k : ℕ} (hk : 1 ≤ k) (u : Set.Icc (1 : ℤ) k → ℝ) :
    geomMean k u = (∏ i : Set.Icc (1 : ℤ) k, u i) ^ (1 / (k : ℝ)) := by
  simp only [geomMean_def, hk, ↓reduceIte]

/-- The geometric mean of a nonnegative constant `k`-tuple `(c, …, c)` (`1 ≤ k`, `0 ≤ c`)
equals `c`. -/
theorem geomMean_const {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    geomMean k (fun _ ↦ c) = c := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [geomMean_of_one_le hk, Finset.prod_const, card_univ_Icc_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hc, mul_one_div_cancel hk0, Real.rpow_one]

/-- Nonnegativity of `geomMean` for nonnegative tuples. -/
theorem geomMean_nonneg {k : ℕ} {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ geomMean k u := by
  rw [geomMean_def]
  split_ifs
  · exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hu i) _
  · exact le_rfl

/-- Strict positivity of `geomMean` for `1 ≤ k` and strictly positive tuples. -/
theorem geomMean_pos {k : ℕ} (hk : 1 ≤ k) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    0 < geomMean k u := by
  rw [geomMean_of_one_le hk]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hu i) _

/-- The `k`-variable `r`-th power mean (Hölder mean) of `u : Set.Icc (1 : ℤ) k → ℝ` for an
extended real exponent `r : EReal`, equal to `min_i u_i` at `r = ⊥`, `geomMean k u` at `r = 0`,
`((∑_i u_i^p) / k)^{1/p}` at `r = (p : ℝ)` with `p ≠ 0` and `1 ≤ k`, and `max_i u_i` at `r = ⊤`
(totalized to `0` when `k = 0`). -/
noncomputable def holderMean (r : EReal) (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) : ℝ :=
  r.rec
    (if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).Nonempty then Finset.univ.inf' h u else 0)
    (fun p ↦
      if p = 0 then geomMean k u
      else if 1 ≤ k then ((∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ)) ^ (1 / p)
      else 0)
    (if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).Nonempty then Finset.univ.sup' h u else 0)

/-- Definitional unfolding of `holderMean`. -/
theorem holderMean_def (r : EReal) (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean r k u =
      r.rec
        (if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).Nonempty then
          Finset.univ.inf' h u else 0)
        (fun p ↦
          if p = 0 then geomMean k u
          else if 1 ≤ k then ((∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ)) ^ (1 / p)
          else 0)
        (if h : (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).Nonempty then
          Finset.univ.sup' h u else 0) := rfl

@[simp, grind =]
theorem holderMean_bot {k : ℕ} (hk : 1 ≤ k) (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean ⊥ k u =
      (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).inf'
        (Finset.univ_nonempty_iff.mpr
          ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩⟩) u := by
  have hne := univ_Icc_one_nonempty hk
  simp only [holderMean_def, EReal.rec_bot, hne, ↓reduceDIte]

@[simp, grind =]
theorem holderMean_top {k : ℕ} (hk : 1 ≤ k) (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean ⊤ k u =
      (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).sup'
        (Finset.univ_nonempty_iff.mpr
          ⟨⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩⟩) u := by
  have hne := univ_Icc_one_nonempty hk
  simp only [holderMean_def, EReal.rec_top, hne, ↓reduceDIte]

@[simp, grind =]
theorem holderMean_zero (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean 0 k u = geomMean k u := by
  change holderMean ((0 : ℝ) : EReal) k u = geomMean k u
  simp only [holderMean_def, EReal.rec_coe, ↓reduceIte]

@[simp, grind =]
theorem holderMean_one (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean 1 k u = arithMean k u := by
  change holderMean ((1 : ℝ) : EReal) k u = arithMean k u
  simp only [holderMean_def, EReal.rec_coe, one_ne_zero, ↓reduceIte, div_one, Real.rpow_one]
  split_ifs with hk
  · rfl
  · obtain rfl : k = 0 := by omega
    simp

/-- Evaluation of `holderMean` at a finite nonzero exponent `p ≠ 0` for `1 ≤ k`. -/
theorem holderMean_coe_of_ne_zero {p : ℝ} (hp : p ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (u : Set.Icc (1 : ℤ) k → ℝ) :
    holderMean (p : EReal) k u = ((∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ)) ^ (1 / p) := by
  simp only [holderMean_def, EReal.rec_coe, hp, hk, ↓reduceIte]

/-- For `1 ≤ k`, `0 ≤ r`, and `0 ≤ c`, the `r`-th power mean of `(c, …, c)` equals `c`. -/
theorem holderMean_const_of_nonneg {k : ℕ} (hk : 1 ≤ k) {r : EReal} (hr : 0 ≤ r)
    {c : ℝ} (hc : 0 ≤ c) :
    holderMean r k (fun _ ↦ c) = c := by
  induction r with
  | bot => exact absurd hr (not_le.mpr EReal.bot_lt_zero)
  | coe p =>
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hr) with rfl | hp
    · rw [EReal.coe_zero, holderMean_zero, geomMean_const hk hc]
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [holderMean_coe_of_ne_zero hp.ne' hk, Finset.sum_const, card_univ_Icc_one, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hk0, ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]
  | top =>
    rw [holderMean_top hk]
    exact Finset.sup'_const (univ_Icc_one_nonempty hk) c

/-- For `1 ≤ k`, `0 < c`, and every `r : EReal`, the `r`-th power mean of `(c, …, c)` equals `c`. -/
theorem holderMean_const {k : ℕ} (hk : 1 ≤ k) (r : EReal) {c : ℝ} (hc : 0 < c) :
    holderMean r k (fun _ ↦ c) = c := by
  induction r with
  | bot =>
    rw [holderMean_bot hk]
    exact Finset.inf'_const (univ_Icc_one_nonempty hk) c
  | coe p =>
    by_cases hp : p = 0
    · subst hp; rw [EReal.coe_zero, holderMean_zero, geomMean_const hk hc.le]
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [holderMean_coe_of_ne_zero hp hk, Finset.sum_const, card_univ_Icc_one, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hk0, ← Real.rpow_mul hc.le, mul_one_div_cancel hp, Real.rpow_one]
  | top =>
    rw [holderMean_top hk]
    exact Finset.sup'_const (univ_Icc_one_nonempty hk) c

/-- Nonnegativity of `holderMean` for `0 ≤ r` and nonnegative tuples. -/
theorem holderMean_nonneg {k : ℕ} {r : EReal} (hr : 0 ≤ r) {u : Set.Icc (1 : ℤ) k → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    0 ≤ holderMean r k u := by
  induction r with
  | bot => exact absurd hr (not_le.mpr EReal.bot_lt_zero)
  | coe p =>
    rw [holderMean_def, EReal.rec_coe]
    split_ifs
    · exact geomMean_nonneg hu
    · exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p)
        (Nat.cast_nonneg k)) _
    · exact le_rfl
  | top =>
    rw [holderMean_def, EReal.rec_top]
    split_ifs with hne
    · obtain ⟨i, hi⟩ := hne; exact (hu i).trans (Finset.le_sup' u hi)
    · exact le_rfl

/-- Strict positivity of `holderMean` for `1 ≤ k`, every `r : EReal`, and strictly positive
tuples. -/
theorem holderMean_pos {k : ℕ} (hk : 1 ≤ k) (r : EReal) {u : Set.Icc (1 : ℤ) k → ℝ}
    (hu : ∀ i, 0 < u i) :
    0 < holderMean r k u := by
  induction r with
  | bot =>
    rw [holderMean_bot hk]
    exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu i
  | coe p =>
    by_cases hp : p = 0
    · subst hp; rw [EReal.coe_zero, holderMean_zero]; exact geomMean_pos hk hu
    · rw [holderMean_coe_of_ne_zero hp hk]
      exact Real.rpow_pos_of_pos
        (div_pos (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hu i) p)
          (univ_Icc_one_nonempty hk)) (Nat.cast_pos.mpr (by omega))) _
  | top =>
    rw [holderMean_top hk]
    obtain ⟨i, hi⟩ := univ_Icc_one_nonempty hk
    exact (hu i).trans_le (Finset.le_sup' u hi)

/-- Coordinatewise monotonicity of `holderMean` on nonnegative tuples when `0 ≤ r`. -/
theorem holderMean_mono_of_nonneg {k : ℕ} (hk : 1 ≤ k) {r : EReal} (hr : 0 ≤ r)
    {u v : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    holderMean r k u ≤ holderMean r k v := by
  induction r with
  | bot => exact absurd hr (not_le.mpr EReal.bot_lt_zero)
  | coe p =>
    rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hr) with rfl | hp
    · rw [EReal.coe_zero, holderMean_zero, holderMean_zero, geomMean_of_one_le hk,
        geomMean_of_one_le hk]
      refine Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hu i) ?_ (by positivity)
      gcongr with j
      · intro j _; exact hu j
      · exact huv j
    · rw [holderMean_coe_of_ne_zero hp.ne' hk, holderMean_coe_of_ne_zero hp.ne' hk]
      refine Real.rpow_le_rpow
        (div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p) (Nat.cast_nonneg k))
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)) (by positivity)
      exact Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hu i) (huv i) hp.le
  | top =>
    rw [holderMean_top hk, holderMean_top hk]
    exact Finset.sup'_le _ _ fun i hi ↦ (huv i).trans (Finset.le_sup' v hi)

/-- Coordinatewise monotonicity of `holderMean` on strictly positive tuples for any
`r : EReal`. -/
theorem holderMean_mono {k : ℕ} (hk : 1 ≤ k) (r : EReal)
    {u v : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) (huv : ∀ i, u i ≤ v i) :
    holderMean r k u ≤ holderMean r k v := by
  rcases le_or_gt 0 r with hr | hr
  · exact holderMean_mono_of_nonneg hk hr (fun i ↦ (hu i).le) huv
  · induction r with
    | bot =>
      rw [holderMean_bot hk, holderMean_bot hk]
      exact (Finset.le_inf'_iff _ _).mpr fun i hi ↦ (Finset.inf'_le u hi).trans (huv i)
    | coe p =>
      have hp : p < 0 := by exact_mod_cast hr
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hv : ∀ i, 0 < v i := fun i ↦ (hu i).trans_le (huv i)
      have hsum_v : 0 < (∑ i : Set.Icc (1 : ℤ) k, v i ^ p) / (k : ℝ) :=
        div_pos (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hv i) p)
          (univ_Icc_one_nonempty hk)) hk0
      have hsum_le :
          (∑ i : Set.Icc (1 : ℤ) k, v i ^ p) / (k : ℝ) ≤
            (∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_nonpos (hu i) (huv i) hp.le) hk0.le
      rw [holderMean_coe_of_ne_zero hp.ne hk, holderMean_coe_of_ne_zero hp.ne hk]
      exact Real.rpow_le_rpow_of_nonpos hsum_v hsum_le
        (div_nonpos_of_nonneg_of_nonpos zero_le_one hp.le)
    | top => exact absurd hr (not_lt.mpr le_top)

/-! ### Power-Mean Comparison Inequalities and AM–GM -/

private lemma geomMean_le_holderMean_of_pos {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 < q)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    geomMean k u ≤ holderMean (q : EReal) k u := by
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ 1 / (k : ℝ)) (fun i ↦ u i ^ q) (fun _ _ ↦ by positivity)
    (sum_uniform_weight hk) (fun i _ ↦ Real.rpow_nonneg (hu i) q)
  have hprod : (geomMean k u) ^ q = ∏ i : Set.Icc (1 : ℤ) k, (u i ^ q) ^ (1 / (k : ℝ)) := by
    rw [geomMean_of_one_le hk, ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hu i),
      mul_comm, Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ hu i),
      ← Real.finsetProd_rpow _ _ (fun i _ ↦ hu i),
      ← Real.finsetProd_rpow _ _ (fun i _ ↦ Real.rpow_nonneg (hu i) q)]
  have hsum : ∑ i : Set.Icc (1 : ℤ) k, (1 / (k : ℝ)) * u i ^ q =
      (∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  have hle : (geomMean k u) ^ q ≤ (∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ) := by
    simpa only [hprod, hsum] using hamgm
  have hg0 : 0 ≤ geomMean k u := geomMean_nonneg hu
  rw [holderMean_coe_of_ne_zero hq.ne' hk]
  calc
    geomMean k u = ((geomMean k u) ^ q) ^ (1 / q) := by
      rw [← Real.rpow_mul hg0, mul_one_div_cancel hq.ne', Real.rpow_one]
    _ ≤ ((∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ)) ^ (1 / q) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hg0 q) hle (by positivity)

private lemma holderMean_coe_le_coe_of_pos {k : ℕ} (hk : 1 ≤ k) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    holderMean (p : EReal) k u ≤ holderMean (q : EReal) k u := by
  have hq : 0 < q := hp.trans_le hpq
  have hjensen := Real.arith_mean_le_rpow_mean Finset.univ
    (fun _ ↦ 1 / (k : ℝ)) (fun i ↦ u i ^ p) (fun _ _ ↦ by positivity)
    (sum_uniform_weight hk) (fun i _ ↦ Real.rpow_nonneg (hu i) p) ((one_le_div hp).mpr hpq)
  have hzp : ∀ i : Set.Icc (1 : ℤ) k,
      (1 / (k : ℝ)) * (u i ^ p) ^ (q / p) = (1 / (k : ℝ)) * u i ^ q := fun i ↦ by
    rw [← Real.rpow_mul (hu i), mul_div_cancel₀ q hp.ne']
  have hlhs : ∑ i : Set.Icc (1 : ℤ) k, (1 / (k : ℝ)) * u i ^ p =
      (∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  have hrhs : (∑ i : Set.Icc (1 : ℤ) k, (1 / (k : ℝ)) * (u i ^ p) ^ (q / p)) ^ (1 / (q / p)) =
      ((∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ)) ^ (p / q) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hzp i, ← Finset.mul_sum, one_div_mul_eq_div, one_div_div]
  have hstep : (∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ) ≤
      ((∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ)) ^ (p / q) := by
    simpa only [hlhs, hrhs] using hjensen
  have hsum_q : 0 ≤ (∑ i : Set.Icc (1 : ℤ) k, u i ^ q) / (k : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) q) (Nat.cast_nonneg k)
  have hsum_p : 0 ≤ (∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p) (Nat.cast_nonneg k)
  rw [holderMean_coe_of_ne_zero hp.ne' hk, holderMean_coe_of_ne_zero hq.ne' hk]
  exact (Real.rpow_le_rpow hsum_p hstep (by positivity)).trans_eq
    (by rw [← Real.rpow_mul hsum_q, div_mul_div_cancel₀' hp.ne'])

private lemma holderMean_coe_eq_inv {k : ℕ} (hk : 1 ≤ k) (p : ℝ)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    holderMean (p : EReal) k u = (holderMean ((-p : ℝ) : EReal) k (fun i ↦ (u i)⁻¹))⁻¹ := by
  by_cases hp : p = 0
  · subst hp
    simp only [neg_zero, EReal.coe_zero, holderMean_zero, geomMean_of_one_le hk,
      Finset.prod_inv_distrib]
    rw [Real.inv_rpow (Finset.prod_nonneg fun i _ ↦ (hu i).le), inv_inv]
  · rw [holderMean_coe_of_ne_zero hp hk, holderMean_coe_of_ne_zero (neg_ne_zero.mpr hp) hk]
    have hterm : ∀ i : Set.Icc (1 : ℤ) k, ((u i)⁻¹) ^ (-p) = u i ^ p := fun i ↦ by
      rw [Real.rpow_neg (inv_nonneg.mpr (hu i).le), Real.inv_rpow (hu i).le, inv_inv]
    simp only [hterm]
    have hsum : 0 ≤ (∑ i : Set.Icc (1 : ℤ) k, u i ^ p) / (k : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i).le p) (Nat.cast_nonneg k)
    rw [div_neg, Real.rpow_neg hsum, inv_inv]

/-- Power-mean comparison inequality on nonnegative tuples for nonnegative exponents
`0 ≤ r ≤ s` (`1 ≤ k`). -/
theorem holderMean_le_holderMean_of_nonneg {k : ℕ} (hk : 1 ≤ k) {r s : EReal}
    (hr0 : 0 ≤ r) (hrs : r ≤ s) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    holderMean r k u ≤ holderMean s k u := by
  induction s with
  | bot => exact absurd (hr0.trans hrs) (not_le.mpr EReal.bot_lt_zero)
  | coe q =>
    induction r with
    | bot => exact absurd hr0 (not_le.mpr EReal.bot_lt_zero)
    | coe p =>
      have hpq : p ≤ q := EReal.coe_le_coe_iff.mp hrs
      rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hr0) with rfl | hp
      · rcases eq_or_lt_of_le hpq with rfl | hq
        · exact le_rfl
        · rw [EReal.coe_zero, holderMean_zero]; exact geomMean_le_holderMean_of_pos hk hq hu
      · exact holderMean_coe_le_coe_of_pos hk hp hpq hu
    | top => exact absurd hrs (not_le.mpr (EReal.coe_lt_top q))
  | top =>
    let M := (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).sup' (univ_Icc_one_nonempty hk) u
    have hM0 : 0 ≤ M := by
      obtain ⟨i, hi⟩ := univ_Icc_one_nonempty hk
      exact (hu i).trans (Finset.le_sup' u hi)
    calc
      holderMean r k u ≤ holderMean r k (fun _ ↦ M) :=
        holderMean_mono_of_nonneg hk hr0 hu fun i ↦ Finset.le_sup' u (Finset.mem_univ i)
      _ = M := holderMean_const_of_nonneg hk hr0 hM0
      _ = holderMean ⊤ k u := (holderMean_top hk u).symm

/-- Power-mean comparison inequality `H_{r,k}(u) ≤ H_{s,k}(u)` for all `1 ≤ k`, extended real
exponents `r ≤ s`, and strictly positive tuples `u`. -/
theorem holderMean_le_holderMean {k : ℕ} (hk : 1 ≤ k) {r s : EReal} (hrs : r ≤ s)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    holderMean r k u ≤ holderMean s k u := by
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ (hu i).le
  induction r with
  | bot =>
    let m := (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).inf' (univ_Icc_one_nonempty hk) u
    have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hu i
    calc
      holderMean ⊥ k u = m := holderMean_bot hk u
      _ = holderMean s k (fun _ ↦ m) := (holderMean_const hk s hm).symm
      _ ≤ holderMean s k u :=
        holderMean_mono hk s (fun _ ↦ hm) fun i ↦ Finset.inf'_le u (Finset.mem_univ i)
  | coe p =>
    induction s with
    | bot => exact absurd hrs (not_le.mpr (EReal.bot_lt_coe p))
    | coe q =>
      have hpq : p ≤ q := EReal.coe_le_coe_iff.mp hrs
      rcases le_or_gt 0 p with hp0 | hpneg
      · exact holderMean_le_holderMean_of_nonneg hk (EReal.coe_nonneg.mpr hp0) hrs hu0
      · have hvinv : ∀ i, 0 < (u i)⁻¹ := fun i ↦ inv_pos.mpr (hu i)
        have h_neg_zero : holderMean (p : EReal) k u ≤ geomMean k u := by
          have h1 := geomMean_le_holderMean_of_pos hk (neg_pos.mpr hpneg) (fun i ↦ (hvinv i).le)
          have h0_eq : geomMean k u = (geomMean k (fun i ↦ (u i)⁻¹))⁻¹ := by
            simpa only [neg_zero, EReal.coe_zero, holderMean_zero] using
              holderMean_coe_eq_inv hk 0 hu
          rw [holderMean_coe_eq_inv hk p hu, h0_eq]
          exact (inv_le_inv₀ (holderMean_pos hk _ hvinv) (geomMean_pos hk hvinv)).mpr h1
        rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
        · have h1 := holderMean_coe_le_coe_of_pos hk (neg_pos.mpr hqneg) (neg_le_neg hpq)
            (fun i ↦ (hvinv i).le)
          rw [holderMean_coe_eq_inv hk p hu, holderMean_coe_eq_inv hk q hu]
          exact (inv_le_inv₀ (holderMean_pos hk _ hvinv) (holderMean_pos hk _ hvinv)).mpr h1
        · simpa only [EReal.coe_zero, holderMean_zero] using h_neg_zero
        · exact h_neg_zero.trans (geomMean_le_holderMean_of_pos hk hqpos hu0)
    | top =>
      let M := (Finset.univ : Finset (Set.Icc (1 : ℤ) k)).sup' (univ_Icc_one_nonempty hk) u
      have hM : 0 < M := by
        obtain ⟨i, hi⟩ := univ_Icc_one_nonempty hk
        exact (hu i).trans_le (Finset.le_sup' u hi)
      calc
        holderMean (p : EReal) k u ≤ holderMean (p : EReal) k (fun _ ↦ M) :=
          holderMean_mono hk (p : EReal) hu fun i ↦ Finset.le_sup' u (Finset.mem_univ i)
        _ = M := holderMean_const hk (p : EReal) hM
        _ = holderMean ⊤ k u := (holderMean_top hk u).symm
  | top =>
    obtain rfl : s = ⊤ := top_unique hrs
    exact le_rfl

/-- Arithmetic–geometric mean inequality `G_k(u) ≤ A_k(u)` for `1 ≤ k` and nonnegative
tuples `u`. -/
theorem geomMean_le_arithMean {k : ℕ} (hk : 1 ≤ k) {u : Set.Icc (1 : ℤ) k → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    geomMean k u ≤ arithMean k u := by
  simpa only [holderMean_zero, holderMean_one] using
    holderMean_le_holderMean_of_nonneg hk (le_refl (0 : EReal)) zero_le_one hu

/-! ### Reciprocal-Shift Power Sum `F_{r,k}` and Piecewise Lower Bound -/

/-- For `r : ℝ`, `k : ℕ`, and `u : Set.Icc (1 : ℤ) k → ℝ`, the reciprocal-shift power sum
`u_1^r + ∑_{i=1}^{k-1} (1 / u_i + u_{i+1})^r + 1 / u_k^r` when `1 ≤ k` (equal to `0` when
`k = 0`). -/
noncomputable def reciprocalShiftPowerSum (r : ℝ) (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) : ℝ :=
  if hk : 1 ≤ k then
    u ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩ ^ r +
      (∑ i ∈ (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).attach,
        (1 / u ⟨i.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
            by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩ +
          u ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
            by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩) ^ r) +
      1 / (u ⟨k, Set.mem_Icc.mpr ⟨by exact_mod_cast hk, le_refl _⟩⟩ ^ r)
  else 0

/-- Definitional unfolding of `reciprocalShiftPowerSum`. -/
theorem reciprocalShiftPowerSum_def (r : ℝ) (k : ℕ) (u : Set.Icc (1 : ℤ) k → ℝ) :
    reciprocalShiftPowerSum r k u =
      if hk : 1 ≤ k then
        u ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩ ^ r +
          (∑ i ∈ (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).attach,
            (1 / u ⟨i.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
                by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩ +
              u ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
                by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩) ^ r) +
          1 / (u ⟨k, Set.mem_Icc.mpr ⟨by exact_mod_cast hk, le_refl _⟩⟩ ^ r)
      else 0 := rfl

@[simp, grind =]
theorem reciprocalShiftPowerSum_of_one_le (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u : Set.Icc (1 : ℤ) k → ℝ) :
    reciprocalShiftPowerSum r k u =
      u ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩ ^ r +
        (∑ i ∈ (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).attach,
          (1 / u ⟨i.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
              by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩ +
            u ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
              by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩) ^ r) +
        1 / (u ⟨k, Set.mem_Icc.mpr ⟨by exact_mod_cast hk, le_refl _⟩⟩ ^ r) := by
  simp only [reciprocalShiftPowerSum_def, hk, ↓reduceDIte]

private def extendOnes {k : ℕ} (u : Set.Icc (1 : ℤ) k → ℝ) (i : ℤ) : ℝ :=
  if h : i ∈ Set.Icc (1 : ℤ) k then u ⟨i, h⟩ else 1

private lemma extendOnes_pos {k : ℕ} {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) (i : ℤ) :
    0 < extendOnes u i := by
  dsimp only [extendOnes]
  split_ifs with h
  · exact hu ⟨i, h⟩
  · exact zero_lt_one

private lemma extendOnes_eq {k : ℕ} (u : Set.Icc (1 : ℤ) k → ℝ) (i : ℤ)
    (hi : i ∈ Set.Icc (1 : ℤ) k) : extendOnes u i = u ⟨i, hi⟩ := by
  simp only [extendOnes, hi, ↓reduceDIte]

private lemma reciprocalShiftPowerSum_eq_int_sum (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u : Set.Icc (1 : ℤ) k → ℝ) (uz : ℤ → ℝ)
    (huz : ∀ (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) k), uz i = u ⟨i, hi⟩) :
    reciprocalShiftPowerSum r k u =
      uz 1 ^ r + (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (1 / uz i + uz (i + 1)) ^ r) +
        1 / (uz k ^ r) := by
  rw [reciprocalShiftPowerSum_of_one_le r hk u,
    ← huz 1 (Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩),
    ← huz k (Set.mem_Icc.mpr ⟨by exact_mod_cast hk, le_refl _⟩)]
  congr 1; congr 1
  rw [← Finset.sum_attach (s := Finset.Icc (1 : ℤ) ((k : ℤ) - 1))
    (f := fun i ↦ (1 / uz i + uz (i + 1)) ^ r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [huz i.1 (Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
        by have := (Finset.mem_Icc.mp i.2).2; omega⟩),
    huz (i.1 + 1) (Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
        by have := (Finset.mem_Icc.mp i.2).2; omega⟩)]

/-- Evaluation of `reciprocalShiftPowerSum` at `k = 1`: `u_1^r + 1 / u_1^r`. -/
theorem reciprocalShiftPowerSum_one (r : ℝ) (u : Set.Icc (1 : ℤ) 1 → ℝ) :
    reciprocalShiftPowerSum r 1 u =
      u ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ ^ r +
        1 / (u ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ ^ r) := by
  rw [reciprocalShiftPowerSum_eq_int_sum r le_rfl u (extendOnes u) (extendOnes_eq u)]
  have hempty : Finset.Icc (1 : ℤ) (((1 : ℕ) : ℤ) - 1) = ∅ :=
    Finset.Icc_eq_empty_of_lt (by decide)
  rw [hempty, Finset.sum_empty, add_zero]
  have h1 : extendOnes u ((1 : ℕ) : ℤ) = u ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ :=
    extendOnes_eq u 1 ⟨le_rfl, le_rfl⟩
  rw [extendOnes_eq u 1 ⟨le_rfl, le_rfl⟩, h1]

/-- Evaluation of `reciprocalShiftPowerSum` at `k = 2`:
`u_1^r + (1 / u_1 + u_2)^r + 1 / u_2^r`. -/
theorem reciprocalShiftPowerSum_two (r : ℝ) (u : Set.Icc (1 : ℤ) 2 → ℝ) :
    reciprocalShiftPowerSum r 2 u =
      u ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩ ^ r +
        (1 / u ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩ +
          u ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩) ^ r +
        1 / (u ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ ^ r) := by
  rw [reciprocalShiftPowerSum_eq_int_sum r (by decide) u (extendOnes u) (extendOnes_eq u)]
  have hIcc : Finset.Icc (1 : ℤ) (((2 : ℕ) : ℤ) - 1) = {(1 : ℤ)} := by decide
  have h2 : extendOnes u ((2 : ℕ) : ℤ) = u ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ :=
    extendOnes_eq u 2 ⟨by decide, le_rfl⟩
  have h11 : (1 : ℤ) + 1 = 2 := rfl
  rw [hIcc, Finset.sum_singleton, h11, extendOnes_eq u 1 ⟨le_rfl, by decide⟩,
    extendOnes_eq u 2 ⟨by decide, le_rfl⟩, h2]

/-- Strict positivity of `reciprocalShiftPowerSum` for `1 ≤ k` and strictly positive
tuples. -/
theorem reciprocalShiftPowerSum_pos (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    0 < reciprocalShiftPowerSum r k u := by
  rw [reciprocalShiftPowerSum_of_one_le r hk u]
  have h1 : 0 < u ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk⟩⟩ ^ r :=
    Real.rpow_pos_of_pos (hu _) r
  have hmid : 0 ≤ ∑ i ∈ (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).attach,
      (1 / u ⟨i.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
          by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩ +
        u ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
          by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩) ^ r :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (add_nonneg (one_div_nonneg.mpr (hu _).le) (hu _).le) r
  have hkpos : 0 < 1 / (u ⟨k, Set.mem_Icc.mpr ⟨by exact_mod_cast hk, le_refl _⟩⟩ ^ r) :=
    one_div_pos.mpr (Real.rpow_pos_of_pos (hu _) r)
  linarith

/-- Piecewise sharp lower-bound expression for `reciprocalShiftPowerSum r k u` on positive
tuples when `0 < r` and `1 ≤ k`. -/
noncomputable def reciprocalShiftLowerBound (r : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then 2
  else if r ≤ 1 then 2 ^ ((r + 1) / 2) + ((k : ℝ) - 2) * 2 ^ r + 2 ^ ((r + 1) / 2)
  else 2 ^ r * (k : ℝ) ^ (1 - r) *
    (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ^ r

/-- Definitional unfolding of `reciprocalShiftLowerBound`. -/
theorem reciprocalShiftLowerBound_def (r : ℝ) (k : ℕ) :
    reciprocalShiftLowerBound r k =
      if k = 1 then 2
      else if r ≤ 1 then 2 ^ ((r + 1) / 2) + ((k : ℝ) - 2) * 2 ^ r + 2 ^ ((r + 1) / 2)
      else 2 ^ r * (k : ℝ) ^ (1 - r) *
        (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ^ r := rfl

@[simp, grind =]
theorem reciprocalShiftLowerBound_one (r : ℝ) :
    reciprocalShiftLowerBound r 1 = 2 := by
  simp [reciprocalShiftLowerBound_def]

/-- Evaluation of `reciprocalShiftLowerBound` for `r ≤ 1` and `2 ≤ k`. -/
theorem reciprocalShiftLowerBound_of_le_one {r : ℝ} (hr : r ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    reciprocalShiftLowerBound r k =
      2 ^ ((r + 1) / 2) + ((k : ℝ) - 2) * 2 ^ r + 2 ^ ((r + 1) / 2) := by
  have hk1 : k ≠ 1 := by omega
  simp only [reciprocalShiftLowerBound_def, hk1, hr, ↓reduceIte]

/-- Evaluation of `reciprocalShiftLowerBound` for `1 ≤ r` and `2 ≤ k` (agreeing with the
`r ≤ 1` branch at `r = 1`). -/
theorem reciprocalShiftLowerBound_of_one_le {r : ℝ} (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    reciprocalShiftLowerBound r k =
      2 ^ r * (k : ℝ) ^ (1 - r) *
        (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ^ r := by
  have hk1 : k ≠ 1 := by omega
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp only [reciprocalShiftLowerBound_def, hk1, le_refl, ↓reduceIte]; norm_num; ring
  · simp only [reciprocalShiftLowerBound_def, hk1, not_le.mpr hgt, ↓reduceIte]

/-- At `r = 1`, `reciprocalShiftLowerBound 1 k` equals `2 * k` for every `1 ≤ k`. -/
theorem reciprocalShiftLowerBound_one_left {k : ℕ} (hk : 1 ≤ k) :
    reciprocalShiftLowerBound 1 k = 2 * (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num [reciprocalShiftLowerBound_def]
  · rw [reciprocalShiftLowerBound_of_le_one le_rfl hk2]; norm_num; ring

/-- At `k = 2`, `reciprocalShiftLowerBound r 2` simplifies to `2 ^ ((3 + r) / 2)` for every
`0 < r`. -/
theorem reciprocalShiftLowerBound_two {r : ℝ} (hr : 0 < r) :
    reciprocalShiftLowerBound r 2 = 2 ^ ((3 + r) / 2) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [reciprocalShiftLowerBound_of_le_one hr1 le_rfl]
    have h0 : (((2 : ℕ) : ℝ) - 2) * (2 : ℝ) ^ r = 0 := by norm_num
    rw [h0, add_zero, add_self_two_rpow]
    congr 1; ring
  · rw [reciprocalShiftLowerBound_of_one_le hr1.le le_rfl]
    have h1 : (2 : ℝ) ^ r * ((2 : ℕ) : ℝ) ^ (1 - r) = 2 := by
      norm_cast; rw [← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_one]
    have h0 : (((2 : ℕ) : ℝ) - 2) = 0 := by norm_num
    rw [h1, h0, add_zero, add_self_two_rpow, ← Real.rpow_mul two_pos.le, two_mul_two_rpow]
    congr 1; field_simp [hr.ne']; ring

/-! ### Proof of the Piecewise, Geometric-Mean, and Odd-Arity Lower Bounds -/

private lemma two_le_add_inv_of_pos {x : ℝ} (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
  rw [one_div]
  have hmul : 2 * x ≤ (x + x⁻¹) * x := by rw [add_mul, inv_mul_cancel₀ hx.ne']; nlinarith
  exact le_of_mul_le_mul_right hmul hx

private lemma two_rpow_le_add_mul_inv {x c : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (1 + c / 2) ≤ x + 2 ^ c * (1 / x) := by
  let t : ℝ := 2 ^ (c / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos two_pos _
  have htsq : t * t = 2 ^ c := by
    dsimp only [t]; rw [← Real.rpow_add two_pos]; congr 1; ring
  have hy := mul_le_mul_of_nonneg_left (two_le_add_inv_of_pos (div_pos hx ht)) ht.le
  have h2t : t * 2 = (2 : ℝ) ^ (1 + c / 2) := by rw [mul_comm, two_mul_two_rpow]
  have hident : t * (x / t + 1 / (x / t)) = x + 2 ^ c * (1 / x) := by
    rw [← htsq]; field_simp [ht.ne', hx.ne']
  rwa [h2t, hident] at hy

private lemma two_rpow_le_mul_add_inv {x c : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (1 + c / 2) ≤ 2 ^ c * x + 1 / x := by
  simpa only [one_div_one_div, add_comm] using
    two_rpow_le_add_mul_inv (c := c) (one_div_pos.mpr hx)

private lemma sum_shift_split {k : ℕ} (hk : 2 ≤ k) (f g : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (f i + g (i + 1)) =
      f 1 + (∑ i ∈ Finset.Icc (2 : ℤ) ((k : ℤ) - 1), (f i + g i)) + g k := by
  rw [Finset.sum_add_distrib]
  have hinsL : insert (1 : ℤ) (Finset.Icc (2 : ℤ) ((k : ℤ) - 1)) =
      Finset.Icc (1 : ℤ) ((k : ℤ) - 1) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hinsR : insert (k : ℤ) (Finset.Icc (2 : ℤ) ((k : ℤ) - 1)) =
      Finset.Icc (2 : ℤ) (k : ℤ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hshift : ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), g (i + 1) =
      ∑ j ∈ Finset.Icc (2 : ℤ) (k : ℤ), g j :=
    Finset.sum_bij (fun i _ ↦ i + 1)
      (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, ← hinsL, Finset.sum_insert (by simp), ← hinsR, Finset.sum_insert (by simp),
    Finset.sum_add_distrib]
  ring

private lemma card_Icc_two_sub_one {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.Icc (2 : ℤ) ((k : ℤ) - 1)).card : ℝ) = (k : ℝ) - 2 := by
  rw [Int.card_Icc]
  have h : (((k : ℤ) - 1 + 1 - 2).toNat : ℕ) = k - 2 := by omega
  rw [h, Nat.cast_sub hk]; norm_num

/-- At `k = 1`, `2 ≤ reciprocalShiftPowerSum r 1 u` for every `0 < r` and positive `1`-tuple `u`. -/
theorem two_le_reciprocalShiftPowerSum_one {r : ℝ} (hr : 0 < r)
    {u : Set.Icc (1 : ℤ) 1 → ℝ} (hu : ∀ i, 0 < u i) :
    2 ≤ reciprocalShiftPowerSum r 1 u := by
  let i1 : Set.Icc (1 : ℤ) 1 := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  let j1 : Set.Icc (1 : ℤ) 2 := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩
  let j2 : Set.Icc (1 : ℤ) 2 := ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩
  let v : Set.Icc (1 : ℤ) 2 → ℝ := fun i ↦ if i.1 = 1 then u i1 else 1 / u i1
  have hv : ∀ i, 0 < v i := fun i ↦ by
    dsimp only [v]; split_ifs; exacts [hu i1, one_div_pos.mpr (hu i1)]
  have hle := holderMean_le_holderMean (k := 2) (by decide) (EReal.coe_nonneg.mpr hr.le) hv
  have hnotmem : j1 ∉ ({j2} : Finset (Set.Icc (1 : ℤ) 2)) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff, j1, j2]; decide
  have hset : (Finset.univ : Finset (Set.Icc (1 : ℤ) 2)) = Finset.cons j1 {j2} hnotmem := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_singleton, Subtype.ext_iff, true_iff,
      j1, j2]
    have := j.2.1; have := j.2.2; omega
  have hgeom : holderMean 0 2 v = 1 := by
    rw [holderMean_zero, geomMean_of_one_le (by decide), hset, Finset.prod_cons,
      Finset.prod_singleton]
    dsimp only [v, j1, j2]
    simp only [↓reduceIte, (by decide : (2 : ℤ) ≠ 1)]
    rw [mul_one_div_cancel (hu i1).ne', Real.one_rpow]
  have hhold : holderMean (r : EReal) 2 v =
      ((u i1 ^ r + 1 / (u i1 ^ r)) / 2) ^ (1 / r) := by
    rw [holderMean_coe_of_ne_zero hr.ne' (by decide), hset, Finset.sum_cons,
      Finset.sum_singleton]
    dsimp only [v, j1, j2]
    simp only [↓reduceIte, (by decide : (2 : ℤ) ≠ 1)]
    rw [Real.div_rpow zero_le_one (hu i1).le, Real.one_rpow]; norm_num
  rw [hgeom, hhold] at hle
  have hsum_pos : 0 < (u i1 ^ r + 1 / (u i1 ^ r)) / 2 := by
    have := Real.rpow_pos_of_pos (hu i1) r; positivity
  have hpow := Real.rpow_le_rpow zero_le_one hle hr.le
  rw [Real.one_rpow, ← Real.rpow_mul hsum_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one] at hpow
  rw [reciprocalShiftPowerSum_one]; linarith

private lemma two_rpow_sub_one_mul_add_le_add_rpow {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) ≤ (a + b) ^ r := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow (a ^ r) (b ^ r) ((one_le_div hr0).mpr hr1)
  have hcast : (((a ^ r + b ^ r : NNReal) ^ (1 / r) : NNReal) : ℝ) ≤
      (((2 : NNReal) ^ (1 / r - 1) * ((a ^ r) ^ (1 / r) + (b ^ r) ^ (1 / r)) : NNReal) : ℝ) :=
    mod_cast hnn
  push_cast at hcast
  rw [← Real.rpow_mul a.coe_nonneg, ← Real.rpow_mul b.coe_nonneg, mul_one_div_cancel hr0.ne',
    Real.rpow_one, Real.rpow_one] at hcast
  have hpow := Real.rpow_le_rpow (by positivity) hcast hr0.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le] at hpow
  have hexp : (1 / r - 1) * r = 1 - r := by field_simp [hr0.ne']
  rw [hexp] at hpow
  calc
    (2 : ℝ) ^ (r - 1) * ((a : ℝ) ^ r + (b : ℝ) ^ r)
      ≤ (2 : ℝ) ^ (r - 1) * ((2 : ℝ) ^ (1 - r) * ((a : ℝ) + (b : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (1 - r)) * ((a : ℝ) + (b : ℝ)) ^ r := by ring
    _ = ((a : ℝ) + (b : ℝ)) ^ r := by
        rw [← Real.rpow_add two_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]

private lemma weighted_shift_inv_sum_ge {k : ℕ} (hk : 2 ≤ k) (c : ℝ) {f : ℤ → ℝ}
    (hf : ∀ i, 0 < f i) :
    (2 : ℝ) ^ (1 + c / 2) + ((k : ℝ) - 2) * ((2 : ℝ) ^ c * 2) + (2 : ℝ) ^ (1 + c / 2) ≤
      f 1 + (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (2 : ℝ) ^ c * (1 / f i + f (i + 1))) +
        1 / f k := by
  have hrearr :
      f 1 + (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (2 : ℝ) ^ c * (1 / f i + f (i + 1))) +
          1 / f k =
        (f 1 + (2 : ℝ) ^ c * (1 / f 1)) +
          (∑ i ∈ Finset.Icc (2 : ℤ) ((k : ℤ) - 1), (2 : ℝ) ^ c * (1 / f i + f i)) +
          ((2 : ℝ) ^ c * f k + 1 / f k) := by
    rw [← Finset.mul_sum, sum_shift_split hk (fun i ↦ 1 / f i) f, ← Finset.mul_sum]; ring
  rw [hrearr]
  have hleft := two_rpow_le_add_mul_inv (c := c) (hf 1)
  have hright := two_rpow_le_mul_add_inv (c := c) (hf k)
  have hmid : ((k : ℝ) - 2) * ((2 : ℝ) ^ c * 2) ≤
      ∑ i ∈ Finset.Icc (2 : ℤ) ((k : ℤ) - 1), (2 : ℝ) ^ c * (1 / f i + f i) := by
    rw [← card_Icc_two_sub_one hk, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [add_comm (1 / f i)]
    exact mul_le_mul_of_nonneg_left (two_le_add_inv_of_pos (hf i)) (by positivity)
  linarith

/-- Lower bound on `reciprocalShiftPowerSum r k u` in the regime `0 < r ≤ 1` and `2 ≤ k`. -/
theorem le_reciprocalShiftPowerSum_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    2 ^ ((r + 1) / 2) + ((k : ℝ) - 2) * 2 ^ r + 2 ^ ((r + 1) / 2) ≤
      reciprocalShiftPowerSum r k u := by
  let uz := extendOnes u
  have huz_pos : ∀ i, 0 < uz i := extendOnes_pos hu
  rw [reciprocalShiftPowerSum_eq_int_sum r (by omega) u uz (extendOnes_eq u)]
  have hmid_step :
      (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
        (2 : ℝ) ^ (r - 1) * (1 / (uz i ^ r) + uz (i + 1) ^ r)) ≤
      ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (1 / uz i + uz (i + 1)) ^ r := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinv : (1 / uz i) ^ r = 1 / (uz i ^ r) := by
      rw [Real.div_rpow zero_le_one (huz_pos i).le, Real.one_rpow]
    rw [← hinv]
    exact two_rpow_sub_one_mul_add_le_add_rpow hr0 hr1 (one_div_nonneg.mpr (huz_pos i).le)
      (huz_pos (i + 1)).le
  have hbase := weighted_shift_inv_sum_ge hk (r - 1)
    (f := fun i ↦ uz i ^ r) (fun i ↦ Real.rpow_pos_of_pos (huz_pos i) r)
  have hexp : (1 : ℝ) + (r - 1) / 2 = (r + 1) / 2 := by ring
  have h2r : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
    rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]
  rw [hexp, h2r] at hbase
  linarith

private lemma sum_Icc_zero_nat_split {k : ℕ} (hk : 2 ≤ k) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) (k : ℤ), f i =
      f 0 + (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), f i) + f (k : ℤ) := by
  have hins0 : insert (0 : ℤ) (Finset.Icc (1 : ℤ) (k : ℤ)) = Finset.Icc (0 : ℤ) (k : ℤ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hinsk : insert (k : ℤ) (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)) = Finset.Icc (1 : ℤ) (k : ℤ) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins0, Finset.sum_insert (by simp), ← hinsk, Finset.sum_insert (by simp)]
  ring

/-- Lower bound on `reciprocalShiftPowerSum r k u` in the regime `1 ≤ r` and `2 ≤ k`. -/
theorem le_reciprocalShiftPowerSum_of_one_le {r : ℝ} (hr : 1 ≤ r)
    {k : ℕ} (hk : 2 ≤ k) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    2 ^ r * (k : ℝ) ^ (1 - r) *
        (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ^ r ≤
      reciprocalShiftPowerSum r k u := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let uz := extendOnes u
  have huz_pos : ∀ i, 0 < uz i := extendOnes_pos hu
  let s : Finset ℤ := Finset.Icc (0 : ℤ) (k : ℤ)
  let w : ℤ → ℝ := fun i ↦
    if i = 0 ∨ i = (k : ℤ) then 1 / (2 * (k : ℝ)) else 2 / (2 * (k : ℝ))
  let z : ℤ → ℝ := fun i ↦
    if i = 0 then uz 1
    else if i = (k : ℤ) then 1 / uz k
    else (2 : ℝ) ^ (-1 / r) * (1 / uz i + uz (i + 1))
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i _ ↦ by dsimp only [w]; split_ifs <;> positivity
  have hz_nonneg : ∀ i ∈ s, 0 ≤ z i := fun i _ ↦ by
    dsimp only [z]; split_ifs
    · exact (huz_pos 1).le
    · exact one_div_nonneg.mpr (huz_pos k).le
    · exact mul_nonneg (by positivity)
        (add_nonneg (one_div_nonneg.mpr (huz_pos i).le) (huz_pos (i + 1)).le)
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    dsimp only [s]; rw [sum_Icc_zero_nat_split hk]
    have hmid : ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), w i =
        ((k : ℝ) - 1) * (2 / (2 * (k : ℝ))) := by
      have hcongr : ∀ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), w i = 2 / (2 * (k : ℝ)) := by
        intro i hi; have := Finset.mem_Icc.mp hi
        have hne : ¬ (i = 0 ∨ i = (k : ℤ)) := by omega
        simp only [w, hne, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
      have hcard : (((k : ℤ) - 1 + 1 - 1).toNat : ℕ) = k - 1 := by omega
      rw [hcard, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hw0 : w 0 = 1 / (2 * (k : ℝ)) := by simp [w]
    have hwk : w (k : ℤ) = 1 / (2 * (k : ℝ)) := by simp [w]
    rw [hw0, hmid, hwk]; field_simp [hk0.ne']; ring
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow s w z hw_nonneg hw_sum hz_nonneg hr
  have hrhs : ∑ i ∈ s, w i * z i ^ r = (1 / (2 * (k : ℝ))) * reciprocalShiftPowerSum r k u := by
    dsimp only [s]
    rw [sum_Icc_zero_nat_split hk,
      reciprocalShiftPowerSum_eq_int_sum r (by omega) u uz (extendOnes_eq u)]
    have h0 : w 0 * z 0 ^ r = (1 / (2 * (k : ℝ))) * uz 1 ^ r := by simp [w, z]
    have hk_term : w (k : ℤ) * z (k : ℤ) ^ r = (1 / (2 * (k : ℝ))) * (1 / (uz k ^ r)) := by
      have hk_ne : (k : ℤ) ≠ 0 := by omega
      simp only [w, z, hk_ne, or_true, ↓reduceIte]
      rw [Real.div_rpow zero_le_one (huz_pos k).le, Real.one_rpow]
    have hmid : ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), w i * z i ^ r =
        (1 / (2 * (k : ℝ))) *
          ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (1 / uz i + uz (i + 1)) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have hi0 : i ≠ 0 := by omega
      have hik : i ≠ (k : ℤ) := by omega
      simp only [w, z, hi0, hik, or_self, ↓reduceIte]
      rw [Real.mul_rpow (by positivity)
          (add_nonneg (one_div_nonneg.mpr (huz_pos i).le) (huz_pos (i + 1)).le),
        ← Real.rpow_mul two_pos.le]
      have hexp : (-1 / r) * r = -1 := by field_simp [hr0.ne']
      rw [hexp, Real.rpow_neg_one]; ring
    rw [h0, hmid, hk_term]; ring
  have hlhs_inner :
      (2 ^ (1 - 1 / r) / (k : ℝ)) *
        (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ≤
      ∑ i ∈ s, w i * z i := by
    dsimp only [s]; rw [sum_Icc_zero_nat_split hk]
    have h0 : w 0 * z 0 = (1 / (2 * (k : ℝ))) * uz 1 := by simp [w, z]
    have hk_term : w (k : ℤ) * z (k : ℤ) = (1 / (2 * (k : ℝ))) * (1 / uz k) := by
      have hk_ne : (k : ℤ) ≠ 0 := by omega
      simp only [w, z, hk_ne, or_true, ↓reduceIte]
    have hmid : ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), w i * z i =
        (1 / (2 * (k : ℝ))) *
          ∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (2 : ℝ) ^ (1 - 1 / r) * (1 / uz i + uz (i + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have hi0 : i ≠ 0 := by omega
      have hik : i ≠ (k : ℤ) := by omega
      simp only [w, z, hi0, hik, or_self, ↓reduceIte]
      have h2exp : (2 : ℝ) * (2 : ℝ) ^ (-1 / r) = (2 : ℝ) ^ (1 - 1 / r) := by
        rw [two_mul_two_rpow]; congr 1; ring
      calc
        2 / (2 * (k : ℝ)) * ((2 : ℝ) ^ (-1 / r) * (1 / uz i + uz (i + 1)))
          = 1 / (2 * (k : ℝ)) * (((2 : ℝ) * (2 : ℝ) ^ (-1 / r)) * (1 / uz i + uz (i + 1))) := by
              ring
        _ = 1 / (2 * (k : ℝ)) * ((2 : ℝ) ^ (1 - 1 / r) * (1 / uz i + uz (i + 1))) := by rw [h2exp]
    rw [h0, hmid, hk_term]
    have hbase := weighted_shift_inv_sum_ge hk (1 - 1 / r) huz_pos
    have hexp_end : (2 : ℝ) ^ (1 + (1 - 1 / r) / 2) =
        ((2 : ℝ) ^ (1 - 1 / r) * 2) * (2 : ℝ) ^ ((1 - r) / (2 * r)) := by
      rw [mul_comm _ (2 : ℝ), two_mul_two_rpow, ← Real.rpow_add two_pos]
      congr 1; field_simp [hr0.ne']; ring
    rw [hexp_end] at hbase
    have hsum_in :
        ((2 : ℝ) ^ (1 - 1 / r) * 2) *
          (2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))) ≤
        uz 1 + (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
          (2 : ℝ) ^ (1 - 1 / r) * (1 / uz i + uz (i + 1))) + 1 / uz k := by linarith
    exact (by ring : ((2 : ℝ) ^ (1 - 1 / r) / (k : ℝ)) * _ =
      (1 / (2 * (k : ℝ))) * (((2 : ℝ) ^ (1 - 1 / r) * 2) * _)).trans_le
      (mul_le_mul_of_nonneg_left hsum_in (by positivity))
    |> fun h ↦ h.trans_eq (by ring)
  let B : ℝ := 2 ^ ((1 - r) / (2 * r)) + ((k : ℝ) - 2) + 2 ^ ((1 - r) / (2 * r))
  have hB_pos : 0 < B := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have := Real.rpow_pos_of_pos two_pos ((1 - r) / (2 * r))
    dsimp only [B]; linarith
  have hpow_le : (((2 : ℝ) ^ (1 - 1 / r) / (k : ℝ)) * B) ^ r ≤
      (1 / (2 * (k : ℝ))) * reciprocalShiftPowerSum r k u :=
    (Real.rpow_le_rpow (by positivity) hlhs_inner hr0.le).trans (hjensen.trans_eq hrhs)
  have hmul_le := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 2 * (k : ℝ))
  have hrhs_cancel :
      (2 * (k : ℝ)) * ((1 / (2 * (k : ℝ))) * reciprocalShiftPowerSum r k u) =
        reciprocalShiftPowerSum r k u := by field_simp [hk0.ne']
  have hlhs_simp :
      (2 * (k : ℝ)) * (((2 : ℝ) ^ (1 - 1 / r) / (k : ℝ)) * B) ^ r =
        2 ^ r * (k : ℝ) ^ (1 - r) * B ^ r := by
    rw [Real.mul_rpow (by positivity) hB_pos.le, Real.div_rpow (by positivity) hk0.le,
      ← Real.rpow_mul two_pos.le]
    have hexp2 : (1 - 1 / r) * r = r - 1 := by field_simp [hr0.ne']
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
      rw [two_mul_two_rpow]; congr 1; ring
    have hk_pow : (k : ℝ) / (k : ℝ) ^ r = (k : ℝ) ^ (1 - r) := by
      rw [Real.rpow_sub hk0, Real.rpow_one]
    rw [hexp2]
    calc
      (2 * (k : ℝ)) * ((2 : ℝ) ^ (r - 1) / (k : ℝ) ^ r * B ^ r)
        = ((2 : ℝ) * (2 : ℝ) ^ (r - 1)) * ((k : ℝ) / (k : ℝ) ^ r) * B ^ r := by ring
      _ = 2 ^ r * (k : ℝ) ^ (1 - r) * B ^ r := by rw [h2, hk_pow]
  rwa [hlhs_simp, hrhs_cancel] at hmul_le

/-- Unified piecewise lower bound `reciprocalShiftLowerBound r k ≤ reciprocalShiftPowerSum r k u`
for every `0 < r`, `1 ≤ k`, and strictly positive tuple `u`. -/
theorem reciprocalShiftLowerBound_le {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    reciprocalShiftLowerBound r k ≤ reciprocalShiftPowerSum r k u := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [reciprocalShiftLowerBound_one]; exact two_le_reciprocalShiftPowerSum_one hr hu
  · rcases le_or_gt r 1 with hr1 | hr1
    · rw [reciprocalShiftLowerBound_of_le_one hr1 hk2]
      exact le_reciprocalShiftPowerSum_of_le_one hr hr1 hk2 hu
    · rw [reciprocalShiftLowerBound_of_one_le hr1.le hk2]
      exact le_reciprocalShiftPowerSum_of_one_le hr1.le hk2 hu

/-! ### Explicit Sharpness Witnesses and Unified `k 2^{r + (1 - r)/k}` Estimate -/

/-- Evaluation of `reciprocalShiftPowerSum` at the constant tuple `(1, …, 1)` for `1 ≤ k`. -/
theorem reciprocalShiftPowerSum_const_one (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    reciprocalShiftPowerSum r k (fun _ ↦ 1) = 2 + ((k : ℝ) - 1) * (2 : ℝ) ^ r := by
  rw [reciprocalShiftPowerSum_eq_int_sum r hk (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ rfl)]
  have hcard : ((Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).card : ℝ) = (k : ℝ) - 1 := by
    rw [Int.card_Icc]
    have h : (((k : ℤ) - 1 + 1 - 1).toNat : ℕ) = k - 1 := by omega
    rw [h, Nat.cast_sub hk, Nat.cast_one]
  simp only [Real.one_rpow, div_one, one_add_one_eq_two, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- Explicit `2`-tuple `(2^{(r - 1)/(2r)}, 2^{(1 - r)/(2r)})` attaining the lower bound of
`reciprocalShiftPowerSum r 2` for `0 < r`. -/
noncomputable def reciprocalShiftWitnessTwo (r : ℝ) (i : Set.Icc (1 : ℤ) 2) : ℝ :=
  if i.1 = 1 then (2 : ℝ) ^ ((r - 1) / (2 * r)) else (2 : ℝ) ^ ((1 - r) / (2 * r))

/-- Definitional unfolding of `reciprocalShiftWitnessTwo`. -/
theorem reciprocalShiftWitnessTwo_def (r : ℝ) (i : Set.Icc (1 : ℤ) 2) :
    reciprocalShiftWitnessTwo r i =
      if i.1 = 1 then (2 : ℝ) ^ ((r - 1) / (2 * r)) else (2 : ℝ) ^ ((1 - r) / (2 * r)) := rfl

@[simp, grind =]
theorem reciprocalShiftWitnessTwo_apply (r : ℝ) (i : Set.Icc (1 : ℤ) 2) :
    reciprocalShiftWitnessTwo r i =
      if i.1 = 1 then (2 : ℝ) ^ ((r - 1) / (2 * r)) else (2 : ℝ) ^ ((1 - r) / (2 * r)) := rfl

/-- Strict positivity of every entry of `reciprocalShiftWitnessTwo r`. -/
theorem reciprocalShiftWitnessTwo_pos (r : ℝ) (i : Set.Icc (1 : ℤ) 2) :
    0 < reciprocalShiftWitnessTwo r i := by
  rw [reciprocalShiftWitnessTwo_def]; split_ifs <;> exact Real.rpow_pos_of_pos two_pos _

/-- For `0 < r`, `reciprocalShiftWitnessTwo r` attains `2 ^ ((3 + r) / 2)`. -/
theorem reciprocalShiftPowerSum_witnessTwo {r : ℝ} (hr : 0 < r) :
    reciprocalShiftPowerSum r 2 (reciprocalShiftWitnessTwo r) = 2 ^ ((3 + r) / 2) := by
  rw [reciprocalShiftPowerSum_two]
  simp only [reciprocalShiftWitnessTwo_def, ↓reduceIte, (by decide : (2 : ℤ) ≠ 1)]
  have h1 : ((2 : ℝ) ^ ((r - 1) / (2 * r))) ^ r = (2 : ℝ) ^ ((r - 1) / 2) := by
    rw [← Real.rpow_mul two_pos.le]; congr 1; field_simp [hr.ne']
  have h2 : 1 / (((2 : ℝ) ^ ((1 - r) / (2 * r))) ^ r) = (2 : ℝ) ^ ((r - 1) / 2) := by
    rw [← Real.rpow_mul two_pos.le, one_div, ← Real.rpow_neg two_pos.le]
    congr 1; field_simp [hr.ne']; ring
  have hinv1 : 1 / ((2 : ℝ) ^ ((r - 1) / (2 * r))) = (2 : ℝ) ^ ((1 - r) / (2 * r)) := by
    rw [one_div, ← Real.rpow_neg two_pos.le]; congr 1; ring
  have hmid : ((2 : ℝ) ^ ((1 - r) / (2 * r)) + (2 : ℝ) ^ ((1 - r) / (2 * r))) ^ r =
      (2 : ℝ) ^ ((r + 1) / 2) := by
    rw [add_self_two_rpow, ← Real.rpow_mul two_pos.le]; congr 1; field_simp [hr.ne']; ring
  rw [h1, hinv1, hmid, h2]
  have houter : (2 : ℝ) ^ ((r - 1) / 2) + (2 : ℝ) ^ ((r - 1) / 2) = (2 : ℝ) ^ ((r + 1) / 2) := by
    rw [add_self_two_rpow]; congr 1; ring
  have hfinal : (2 : ℝ) ^ ((r + 1) / 2) + (2 : ℝ) ^ ((r + 1) / 2) = (2 : ℝ) ^ ((3 + r) / 2) := by
    rw [add_self_two_rpow]; congr 1; ring
  linarith

/-- Sharpness of `reciprocalShiftLowerBound r k` when `k = 1`, `k = 2`, or `r = 1`:
it is the minimum of `reciprocalShiftPowerSum r k u` over strictly positive `k`-tuples. -/
theorem isLeast_reciprocalShiftPowerSum_of_sharp {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k)
    (hsharp : k = 1 ∨ k = 2 ∨ r = 1) :
    IsLeast {y : ℝ | ∃ u : Set.Icc (1 : ℤ) k → ℝ,
      (∀ i, 0 < u i) ∧ reciprocalShiftPowerSum r k u = y}
      (reciprocalShiftLowerBound r k) := by
  refine ⟨?_, fun _ ⟨u, hu, h⟩ ↦ h ▸ reciprocalShiftLowerBound_le hr hk hu⟩
  rcases hsharp with rfl | rfl | rfl
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
      rw [reciprocalShiftPowerSum_const_one r le_rfl, reciprocalShiftLowerBound_one]; norm_num⟩
  · exact ⟨reciprocalShiftWitnessTwo r, reciprocalShiftWitnessTwo_pos r, by
      rw [reciprocalShiftPowerSum_witnessTwo hr, reciprocalShiftLowerBound_two hr]⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by
      rw [reciprocalShiftPowerSum_const_one 1 hk, reciprocalShiftLowerBound_one_left hk,
        Real.rpow_one]; ring⟩

/-- For `0 < r` and `1 ≤ k`, the unified geometric-mean lower bound `k 2^{r + (1 - r)/k}` does not
exceed `reciprocalShiftLowerBound r k`. -/
theorem mul_two_rpow_le_reciprocalShiftLowerBound {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ)) ≤ reciprocalShiftLowerBound r k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [reciprocalShiftLowerBound_one]; norm_num
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hw1 : 0 ≤ 2 / (k : ℝ) := by positivity
    have hw2 : 0 ≤ ((k : ℝ) - 2) / (k : ℝ) := div_nonneg (by linarith) hk0.le
    have hw_sum : 2 / (k : ℝ) + ((k : ℝ) - 2) / (k : ℝ) = 1 := by field_simp [hk0.ne']; ring
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [reciprocalShiftLowerBound_of_le_one hr1 hk2]
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg two_pos.le ((r + 1) / 2)) (Real.rpow_nonneg two_pos.le r) hw_sum
      have hlhs :
          ((2 : ℝ) ^ ((r + 1) / 2)) ^ (2 / (k : ℝ)) *
            ((2 : ℝ) ^ r) ^ (((k : ℝ) - 2) / (k : ℝ)) =
          (2 : ℝ) ^ (r + (1 - r) / (k : ℝ)) := by
        rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; field_simp [hk0.ne']; ring
      rw [hlhs] at hamgm
      have hmul := mul_le_mul_of_nonneg_left hamgm hk0.le
      have hrhs_eq :
          (k : ℝ) * (2 / (k : ℝ) * (2 : ℝ) ^ ((r + 1) / 2) +
            ((k : ℝ) - 2) / (k : ℝ) * (2 : ℝ) ^ r) =
          (2 : ℝ) ^ ((r + 1) / 2) + ((k : ℝ) - 2) * (2 : ℝ) ^ r +
            (2 : ℝ) ^ ((r + 1) / 2) := by field_simp [hk0.ne']; ring
      rwa [hrhs_eq] at hmul
    · rw [reciprocalShiftLowerBound_of_one_le hr1.le hk2]
      let a : ℝ := (2 : ℝ) ^ ((1 - r) / (2 * r))
      have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha.le zero_le_one hw_sum
      have hlhs : a ^ (2 / (k : ℝ)) * (1 : ℝ) ^ (((k : ℝ) - 2) / (k : ℝ)) =
          (2 : ℝ) ^ ((1 - r) / ((k : ℝ) * r)) := by
        dsimp only [a]; rw [Real.one_rpow, mul_one, ← Real.rpow_mul two_pos.le]
        congr 1; field_simp [hk0.ne', hr.ne']
      have hrhs_mean : 2 / (k : ℝ) * a + ((k : ℝ) - 2) / (k : ℝ) * 1 =
          (a + ((k : ℝ) - 2) + a) / (k : ℝ) := by field_simp [hk0.ne']; ring
      rw [hlhs, hrhs_mean] at hamgm
      have hpow := Real.rpow_le_rpow (by positivity) hamgm hr.le
      have hpow_lhs : ((2 : ℝ) ^ ((1 - r) / ((k : ℝ) * r))) ^ r =
          (2 : ℝ) ^ ((1 - r) / (k : ℝ)) := by
        rw [← Real.rpow_mul two_pos.le]; congr 1; field_simp [hk0.ne', hr.ne']
      rw [hpow_lhs, Real.div_rpow (by linarith) hk0.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2 : ℝ) ^ r * (k : ℝ))
      have hleft_eq : ((2 : ℝ) ^ r * (k : ℝ)) * (2 : ℝ) ^ ((1 - r) / (k : ℝ)) =
          (k : ℝ) * (2 : ℝ) ^ (r + (1 - r) / (k : ℝ)) := by
        rw [mul_comm ((2 : ℝ) ^ r), mul_assoc, ← Real.rpow_add two_pos]
      have hright_eq :
          ((2 : ℝ) ^ r * (k : ℝ)) * ((a + ((k : ℝ) - 2) + a) ^ r / (k : ℝ) ^ r) =
            (2 : ℝ) ^ r * (k : ℝ) ^ (1 - r) * (a + ((k : ℝ) - 2) + a) ^ r := by
        have hk_pow : (k : ℝ) / (k : ℝ) ^ r = (k : ℝ) ^ (1 - r) := by
          rw [Real.rpow_sub hk0, Real.rpow_one]
        calc
          ((2 : ℝ) ^ r * (k : ℝ)) * ((a + ((k : ℝ) - 2) + a) ^ r / (k : ℝ) ^ r)
            = (2 : ℝ) ^ r * ((k : ℝ) / (k : ℝ) ^ r) * (a + ((k : ℝ) - 2) + a) ^ r := by ring
          _ = (2 : ℝ) ^ r * (k : ℝ) ^ (1 - r) * (a + ((k : ℝ) - 2) + a) ^ r := by rw [hk_pow]
      rwa [hleft_eq, hright_eq] at hmul

/-- Unified lower bound `k 2^{r + (1 - r)/k} ≤ reciprocalShiftPowerSum r k u` for every `0 < r`,
`1 ≤ k`, and strictly positive tuple `u`. -/
theorem mul_two_rpow_le_reciprocalShiftPowerSum {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k)
    {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    (k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ)) ≤ reciprocalShiftPowerSum r k u :=
  (mul_two_rpow_le_reciprocalShiftLowerBound hr hk).trans
    (reciprocalShiftLowerBound_le hr hk hu)

/-- Exact equality between `k 2^{r + (1 - r)/k}` and `reciprocalShiftLowerBound r k` when
`k = 1`, `k = 2`, or `r = 1` (`0 < r`, `1 ≤ k`). -/
theorem mul_two_rpow_eq_reciprocalShiftLowerBound_of_sharp {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) (hsharp : k = 1 ∨ k = 2 ∨ r = 1) :
    (k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ)) = reciprocalShiftLowerBound r k := by
  rcases hsharp with rfl | rfl | rfl
  · rw [reciprocalShiftLowerBound_one]; norm_num
  · rw [reciprocalShiftLowerBound_two hr]
    norm_cast
    rw [two_mul_two_rpow]; congr 1; ring
  · rw [reciprocalShiftLowerBound_one_left hk]
    have : (1 : ℝ) + (1 - 1) / (k : ℝ) = 1 := by ring
    rw [this, Real.rpow_one, mul_comm]

/-- Sharpness of `k 2^{r + (1 - r)/k}` when `k = 1`, `k = 2`, or `r = 1`: it is the minimum of
`reciprocalShiftPowerSum r k u` over strictly positive `k`-tuples. -/
theorem isLeast_reciprocalShiftPowerSum_mul_two_rpow_of_sharp {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) (hsharp : k = 1 ∨ k = 2 ∨ r = 1) :
    IsLeast {y : ℝ | ∃ u : Set.Icc (1 : ℤ) k → ℝ,
      (∀ i, 0 < u i) ∧ reciprocalShiftPowerSum r k u = y}
      ((k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ))) := by
  rw [mul_two_rpow_eq_reciprocalShiftLowerBound_of_sharp hr hk hsharp]
  exact isLeast_reciprocalShiftPowerSum_of_sharp hr hk hsharp

/-! ### Odd-Arity Bound `F_{r,k} ≥ k + 1` and Small-`r` Comparison -/

private lemma odd_step_reciprocalShiftPowerSum {r : ℝ} (hr : 0 < r) (m : ℕ)
    {u : Set.Icc (1 : ℤ) (2 * (m + 1) + 1 : ℕ) → ℝ} (hu : ∀ i, 0 < u i) :
    reciprocalShiftPowerSum r (2 * m + 1)
        (fun i ↦ u ⟨i.1, Set.mem_Icc.mpr ⟨i.2.1, by have := i.2.2; omega⟩⟩) + 2 ≤
      reciprocalShiftPowerSum r (2 * (m + 1) + 1) u := by
  let uz := extendOnes u
  have huz_pos : ∀ i, 0 < uz i := extendOnes_pos hu
  let u' : Set.Icc (1 : ℤ) (2 * m + 1 : ℕ) → ℝ :=
    fun i ↦ u ⟨i.1, Set.mem_Icc.mpr ⟨i.2.1, by have := i.2.2; omega⟩⟩
  have huz_sub : ∀ (i : ℤ) (hi : i ∈ Set.Icc (1 : ℤ) (2 * m + 1 : ℕ)), uz i = u' ⟨i, hi⟩ := by
    intro i hi
    exact extendOnes_eq u i (Set.mem_Icc.mpr ⟨hi.1, by have := hi.2; omega⟩)
  rw [reciprocalShiftPowerSum_eq_int_sum r (by omega) u' uz huz_sub,
    reciprocalShiftPowerSum_eq_int_sum r (by omega) u uz (extendOnes_eq u)]
  let a : ℤ := (2 * m + 1 : ℕ)
  have ha_ge1 : 1 ≤ a := by dsimp only [a]; omega
  have ha1 : ((2 * m + 1 : ℕ) : ℤ) - 1 = a - 1 := rfl
  have ha3 : ((2 * (m + 1) + 1 : ℕ) : ℤ) - 1 = a + 1 := by dsimp only [a]; push_cast; ring
  have ha2 : ((2 * (m + 1) + 1 : ℕ) : ℤ) = a + 2 := by dsimp only [a]; push_cast; ring
  rw [ha1, ha3, ha2]
  have hpeel1 : Finset.Icc (1 : ℤ) (a + 1) = insert (a + 1) (Finset.Icc (1 : ℤ) a) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hpeel2 : Finset.Icc (1 : ℤ) a = insert a (Finset.Icc (1 : ℤ) (a - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hpeel1, Finset.sum_insert (by simp), hpeel2, Finset.sum_insert (by simp)]
  have h1 : 1 / (uz a ^ r) ≤ (1 / uz a + uz (a + 1)) ^ r := by
    have hinv : (1 / uz a) ^ r = 1 / (uz a ^ r) := by
      rw [Real.div_rpow zero_le_one (huz_pos a).le, Real.one_rpow]
    rw [← hinv]
    exact Real.rpow_le_rpow (one_div_nonneg.mpr (huz_pos a).le)
      (le_add_of_nonneg_right (huz_pos (a + 1)).le) hr.le
  have h2 : uz (a + 2) ^ r ≤ (1 / uz (a + 1) + uz (a + 2)) ^ r :=
    Real.rpow_le_rpow (huz_pos (a + 2)).le
      (le_add_of_nonneg_left (one_div_nonneg.mpr (huz_pos (a + 1)).le)) hr.le
  have h3 := two_le_add_inv_of_pos (Real.rpow_pos_of_pos (huz_pos (a + 2)) r)
  have ha12 : a + 1 + 1 = a + 2 := by ring
  rw [ha12]; linarith

/-- For every `0 < r`, odd `k`, and strictly positive tuple `u`,
`k + 1 ≤ reciprocalShiftPowerSum r k u`. -/
theorem nat_add_one_le_reciprocalShiftPowerSum_of_odd {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : Odd k) {u : Set.Icc (1 : ℤ) k → ℝ} (hu : ∀ i, 0 < u i) :
    (k : ℝ) + 1 ≤ reciprocalShiftPowerSum r k u := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero =>
    have h : 2 ≤ reciprocalShiftPowerSum r (2 * 0 + 1) u :=
      two_le_reciprocalShiftPowerSum_one hr hu
    have h2 : ((2 * 0 + 1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    linarith
  | succ m ih =>
    have hstep := odd_step_reciprocalShiftPowerSum hr m hu
    have hih := ih (u := fun i ↦ u ⟨i.1, Set.mem_Icc.mpr ⟨i.2.1, by have := i.2.2; omega⟩⟩)
      (fun _ ↦ hu _)
    have hcast : ((2 * (m + 1) + 1 : ℕ) : ℝ) + 1 = (((2 * m + 1 : ℕ) : ℝ) + 1) + 2 := by
      push_cast; ring
    linarith

/-- At `k = 1` (for any `0 < r`), `(1 : ℝ) + 1` is the minimum of
`reciprocalShiftPowerSum r 1 u` over positive `1`-tuples. -/
theorem isLeast_reciprocalShiftPowerSum_one {r : ℝ} (hr : 0 < r) :
    IsLeast {y : ℝ | ∃ u : Set.Icc (1 : ℤ) 1 → ℝ,
      (∀ i, 0 < u i) ∧ reciprocalShiftPowerSum r 1 u = y}
      ((1 : ℝ) + 1) := by
  have h := isLeast_reciprocalShiftPowerSum_of_sharp hr le_rfl (Or.inl rfl)
  rwa [reciprocalShiftLowerBound_one, (by norm_num : (2 : ℝ) = (1 : ℝ) + 1)] at h

/-- For odd `k ≥ 3`, there exists `δ > 0` such that for all `0 < r < δ`, both
`reciprocalShiftLowerBound r k` and `k 2^{r + (1 - r)/k}` are strictly smaller than the
odd-arity lower bound `k + 1`. -/
theorem exists_pos_forall_reciprocalShiftLowerBound_lt_of_odd {k : ℕ} (hk : Odd k)
    (hk3 : 3 ≤ k) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      reciprocalShiftLowerBound r k < (k : ℝ) + 1 ∧
        (k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ)) < (k : ℝ) + 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hk2 : 2 ≤ 2 * m + 1 := by omega
  let g : ℝ → ℝ := fun r ↦
    (2 : ℝ) ^ ((r + 1) / 2) + (((2 * m + 1 : ℕ) : ℝ) - 2) * (2 : ℝ) ^ r +
      (2 : ℝ) ^ ((r + 1) / 2)
  have hcont : Continuous g := by dsimp only [g]; fun_prop
  have htwo_half_lt : (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) < 3 := by
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    have hsq : ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 < (3 : ℝ) ^ 2 := by
      calc ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2
        _ = 4 * (((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2) := by ring
        _ = 8 := by rw [h2]; norm_num
        _ < (3 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.rpow_pos_of_pos two_pos ((1 : ℝ) / 2)]
  have hg0 : g 0 < ((2 * m + 1 : ℕ) : ℝ) + 1 := by
    dsimp only [g]; rw [zero_add, Real.rpow_zero]; linarith
  obtain ⟨δ₀, hδ₀, hdist⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    ((((2 * m + 1 : ℕ) : ℝ) + 1) - g 0) (sub_pos.mpr hg0)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun r hr0 hrδ ↦ ?_⟩
  have hd : dist r 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrδ.trans_le (min_le_left _ _)
  have hgr_dist := hdist hd
  rw [Real.dist_eq] at hgr_dist
  have hgr_lt : g r < ((2 * m + 1 : ℕ) : ℝ) + 1 := by linarith [(abs_lt.mp hgr_dist).2]
  have hlt1 : reciprocalShiftLowerBound r (2 * m + 1) < ((2 * m + 1 : ℕ) : ℝ) + 1 := by
    rwa [reciprocalShiftLowerBound_of_le_one (hrδ.trans_le (min_le_right _ _)).le hk2]
  exact ⟨hlt1, (mul_two_rpow_le_reciprocalShiftLowerBound hr0 (by omega)).trans_lt hlt1⟩

/-- For every odd `k`, there exists `δ > 0` such that for all `0 < r < δ`, both
`reciprocalShiftLowerBound r k` and `k 2^{r + (1 - r)/k}` are at most `k + 1`. -/
theorem exists_pos_forall_reciprocalShiftLowerBound_le_of_odd {k : ℕ} (hk : Odd k) :
    ∃ δ > 0, ∀ r, 0 < r → r < δ →
      reciprocalShiftLowerBound r k ≤ (k : ℝ) + 1 ∧
        (k : ℝ) * 2 ^ (r + (1 - r) / (k : ℝ)) ≤ (k : ℝ) + 1 := by
  have hk_cases : k = 1 ∨ 3 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  rcases hk_cases with rfl | hk3
  · refine ⟨1, zero_lt_one, fun r _ _ ↦ ?_⟩
    rw [reciprocalShiftLowerBound_one]
    push_cast
    have hexp : r + (1 - r) / (1 : ℝ) = 1 := by ring
    rw [hexp, Real.rpow_one]; norm_num
  · obtain ⟨δ, hδ, h⟩ := exists_pos_forall_reciprocalShiftLowerBound_lt_of_odd hk hk3
    exact ⟨δ, hδ, fun r hr0 hrδ ↦ ⟨(h r hr0 hrδ).1.le, (h r hr0 hrδ).2.le⟩⟩

/-- Boundary coincidence at `k = 1`: `1` is odd, yet for every `r > 0` both
`reciprocalShiftLowerBound r 1` and `1 * 2^{r + (1 - r)/1}` equal `1 + 1 = 2`, so neither
is strictly smaller than `1 + 1`. -/
theorem not_exists_pos_reciprocalShiftLowerBound_one_lt :
    Odd (1 : ℕ) ∧
      ¬ ∃ r : ℝ, 0 < r ∧
        (reciprocalShiftLowerBound r 1 < (1 : ℝ) + 1 ∨
          (1 : ℝ) * 2 ^ (r + (1 - r) / (1 : ℝ)) < (1 : ℝ) + 1) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro ⟨r, _, hlt⟩
  rw [reciprocalShiftLowerBound_one] at hlt
  have hexp : r + (1 - r) / (1 : ℝ) = 1 := by ring
  rw [hexp, Real.rpow_one] at hlt
  rcases hlt with h1 | h2 <;> linarith

end Papers.arxiv_2112_10197
