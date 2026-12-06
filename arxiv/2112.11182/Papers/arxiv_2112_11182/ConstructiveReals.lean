module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2112_11182.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Real Arithmetic, Order, and Square Roots

This module formalizes Bickford's scaled regular rational Cauchy representation of constructive
real numbers (`main.tex`, Section 6, `def:consR`) together with purely constructive arithmetic
(`+`, `-`, `*`, `/`, `|·|`, `min`, `max`, `crSqrt`), strict order (`crGt`), non-strict order
(`crGe`), equivalence (`crEquiv`), and polynomial reflection (`CRPoly`), entirely over `ℚ` and `ℕ`
without classical real numbers `ℝ`, `Real.sqrt`, or `Classical.byContradiction`.

## Main definitions

* `ConstructiveReal`: scaled regular rational Cauchy sequences (`seq : ℕ → ℚ`).
* `crGt` (`def:consR`), `crGe`, `crEquiv`: strict order `x >_ℝ y := ∃ n : ℕ, x(n) >_ℚ y(n) + 4`,
  non-strict order `¬ (y >_ℝ x)`, and equivalence.
* `rat_gt_decidable`: decidability of strict rational order `>_ℚ` (`main.tex:616`).
* `crZero`, `crOne`, `crOfRat`, `crNeg`, `crAdd`, `crSub`, `crMul`, `crSq`, `crAbs`, `crMin`,
  `crMax`, `crSqrt`, `crInvAt`, `crDivAt`: constructive operations on `ConstructiveReal`.
-/

public section

namespace Papers.arxiv_2112_11182

/-! ### Core Definitions (`main.tex`, Section 6, `def:consR`) -/

/-- A scaled regular rational Cauchy sequence representing a constructive real number in the style
of Bickford's Nuprl reals (`main.tex:615`): `seq n` approximates `10^n * r` within error `1`. -/
@[ext]
structure ConstructiveReal where
  /-- The `n`-th scaled rational approximation `x(n)`. -/
  seq : ℕ → ℚ
  /-- Regularity bound: `|x(m)/10^m - x(n)/10^n| ≤ 1/10^m + 1/10^n`. -/
  regular : ∀ m n : ℕ,
    |seq m / (10 : ℚ) ^ m - seq n / (10 : ℚ) ^ n| ≤
      1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n

/-- Rational approximation at scale `10^(-n)` extracted from a `ConstructiveReal`. -/
@[expose] def crApprox (x : ConstructiveReal) (n : ℕ) : ℚ :=
  x.seq n / (10 : ℚ) ^ n

/-- Strict order on constructive reals (`main.tex:615`, `def:consR`):
`x >_ℝ y := ∃ n : ℕ, x(n) >_ℚ y(n) + 4`. -/
@[expose] def crGt (x y : ConstructiveReal) : Prop :=
  ∃ n : ℕ, x.seq n > y.seq n + 4

/-- Non-strict order on constructive reals: `x ≥_ℝ y := ¬ (y >_ℝ x)`. -/
@[expose] def crGe (x y : ConstructiveReal) : Prop :=
  ¬crGt y x

/-- Constructive equivalence on `ConstructiveReal`: neither is strictly greater. -/
@[expose] def crEquiv (x y : ConstructiveReal) : Prop :=
  ¬crGt x y ∧ ¬crGt y x

/-- Decidability of strict rational order `>_ℚ` (`main.tex:616`). -/
theorem rat_gt_decidable (q₁ q₂ : ℚ) : DecidableProp (q₁ > q₂) :=
  if h : q₁ > q₂ then Or.inl h else Or.inr h

/-- Constructive rational embedding into `ConstructiveReal`. -/
@[expose] def crOfRat (q : ℚ) : ConstructiveReal where
  seq n := (10 : ℚ) ^ n * q
  regular m n := by
    have hm : (10 : ℚ) ^ m ≠ 0 := by positivity
    have hn : (10 : ℚ) ^ n ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hm, mul_div_cancel_left₀ _ hn, sub_self, abs_zero]
    positivity

/-- Constructive zero `0 : ConstructiveReal`. -/
@[expose] def crZero : ConstructiveReal where
  seq _ := 0
  regular m n := by
    simp only [zero_div, sub_self, abs_zero]
    positivity

@[simp] theorem crZero_seq (n : ℕ) : crZero.seq n = 0 := rfl

/-- Constructive one `1 : ConstructiveReal`. -/
@[expose] def crOne : ConstructiveReal :=
  crOfRat 1

/-! ### Rational Power-of-10 and Separation Helpers -/

private theorem ten_pow_pos (n : ℕ) : (0 : ℚ) < (10 : ℚ) ^ n := by
  positivity

theorem ten_pow_ge_one (n : ℕ) : (1 : ℚ) ≤ (10 : ℚ) ^ n :=
  one_le_pow₀ (by norm_num)

theorem ten_pow_mono {m n : ℕ} (h : m ≤ n) : (10 : ℚ) ^ m ≤ (10 : ℚ) ^ n :=
  pow_le_pow_right₀ (by norm_num) h

theorem inv_ten_pow_anti {m n : ℕ} (h : m ≤ n) :
    1 / (10 : ℚ) ^ n ≤ 1 / (10 : ℚ) ^ m :=
  one_div_le_one_div_of_le (ten_pow_pos m) (ten_pow_mono h)

theorem nat_le_ten_pow_rat (n : ℕ) : (n : ℚ) ≤ (10 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : (1 : ℚ) ≤ (10 : ℚ) ^ k := ten_pow_ge_one k
    have h1 : (k : ℚ) + 1 ≤ (10 : ℚ) ^ k + (10 : ℚ) ^ k := add_le_add ih hk
    have h2 : (10 : ℚ) ^ k + (10 : ℚ) ^ k ≤ (10 : ℚ) ^ k * 10 := by
      have : (10 : ℚ) ^ k + (10 : ℚ) ^ k = (10 : ℚ) ^ k * 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    rw [pow_succ]
    exact h1.trans h2

theorem exists_ten_pow_gt_rat (q : ℚ) : ∃ n : ℕ, q < (10 : ℚ) ^ n := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt q.pos
  have hqnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := Int.cast_le.2 Int.le_natAbs
  have h1 : q ≤ (q.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    have h0 : 0 ≤ (q.num.natAbs : ℚ) := by positivity
    exact (div_le_iff₀ (by positivity)).2
      (hqnum.trans (le_mul_of_one_le_right h0 hden))
  have h2 : (q.num.natAbs : ℚ) < (q.num.natAbs + 1 : ℕ) := by
    push_cast
    exact lt_add_one _
  exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (nat_le_ten_pow_rat (q.num.natAbs + 1))

theorem exists_inv_ten_pow_lt {ε : ℚ} (hε : 0 < ε) : ∃ n : ℕ, 1 / (10 : ℚ) ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_ten_pow_gt_rat (1 / ε)
  refine ⟨n, ?_⟩
  have hpow : (0 : ℚ) < (10 : ℚ) ^ n := ten_pow_pos n
  rw [one_div, inv_lt_comm₀ hpow hε]
  rw [one_div] at hn
  exact hn

@[simp]
theorem crApprox_crOfRat (q : ℚ) (n : ℕ) : crApprox (crOfRat q) n = q := by
  simp only [crApprox, crOfRat]
  have h : (10 : ℚ) ^ n ≠ 0 := by positivity
  exact mul_div_cancel_left₀ q h

@[simp]
theorem crApprox_crZero (n : ℕ) : crApprox crZero n = 0 := by
  simp [crApprox, crZero]

@[simp]
theorem crApprox_crOne (n : ℕ) : crApprox crOne n = 1 :=
  crApprox_crOfRat 1 n

theorem crApprox_regular (x : ConstructiveReal) (m n : ℕ) :
    |crApprox x m - crApprox x n| ≤ 1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n :=
  x.regular m n

theorem crApprox_abs_le (x : ConstructiveReal) (n : ℕ) :
    |crApprox x n| ≤ |x.seq 0| + 2 := by
  have hreg := x.regular n 0
  simp only [pow_zero, div_one] at hreg
  have h1 : 1 / (10 : ℚ) ^ n + 1 ≤ 2 := by
    have : 1 / (10 : ℚ) ^ n ≤ 1 := by
      simpa using inv_ten_pow_anti (Nat.zero_le n)
    exact (add_le_add_left this 1).trans_eq (by norm_num : (1 : ℚ) + 1 = 2)
  have htri : |crApprox x n| - |x.seq 0| ≤ |crApprox x n - x.seq 0| :=
    abs_sub_abs_le_abs_sub _ _
  have hsub : |crApprox x n| - |x.seq 0| ≤ 2 := htri.trans (hreg.trans h1)
  exact sub_le_iff_le_add'.1 hsub

/-- Uniform rational upper bound on `|crApprox x n|` for all `n`. -/
@[expose] def crBound (x : ConstructiveReal) : ℚ :=
  |x.seq 0| + 2

theorem crBound_pos (x : ConstructiveReal) : 0 < crBound x := by
  have : 0 ≤ |x.seq 0| := abs_nonneg _
  dsimp [crBound]
  exact add_pos_of_nonneg_of_pos this (by norm_num)

theorem abs_crApprox_le_crBound (x : ConstructiveReal) (n : ℕ) :
    |crApprox x n| ≤ crBound x :=
  crApprox_abs_le x n

/-! ### Characterization of `crGt`, `crGe`, and `crEquiv` -/

theorem crGt_iff_approx (x y : ConstructiveReal) :
    crGt x y ↔ ∃ n : ℕ, crApprox x n > crApprox y n + 4 / (10 : ℚ) ^ n := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow : (0 : ℚ) < (10 : ℚ) ^ n := ten_pow_pos n
    dsimp [crApprox]
    rw [gt_iff_lt, ← add_div]
    exact div_lt_div_of_pos_right hn hpow
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpow : (0 : ℚ) < (10 : ℚ) ^ n := ten_pow_pos n
    dsimp [crApprox] at hn
    rw [gt_iff_lt, ← add_div] at hn
    exact (div_lt_div_iff_of_pos_right hpow).1 hn

theorem crGt_iff_sep (x y : ConstructiveReal) :
    crGt x y ↔ ∃ δ : ℚ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, crApprox x n - crApprox y n ≥ δ := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (crGt_iff_approx x y).1 h
    have hm' : 4 / (10 : ℚ) ^ m < crApprox x m - crApprox y m := lt_sub_iff_add_lt'.2 hm.lt
    set δ : ℚ := (crApprox x m - crApprox y m - 2 / (10 : ℚ) ^ m) / 2
    have hpowm : (0 : ℚ) < (10 : ℚ) ^ m := ten_pow_pos m
    have h2lt4 : 2 / (10 : ℚ) ^ m < 4 / (10 : ℚ) ^ m :=
      div_lt_div_of_pos_right (by norm_num) hpowm
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact div_pos (sub_pos.2 (h2lt4.trans hm')) (by norm_num)
    obtain ⟨K, hK⟩ := exists_inv_ten_pow_lt (div_pos hδ_pos (by norm_num : (0 : ℚ) < 2))
    refine ⟨δ, hδ_pos, max m K, fun n hn ↦ ?_⟩
    have hrx := (abs_le.1 (crApprox_regular x n m)).1
    have hry := (abs_le.1 (crApprox_regular y n m)).2
    have hleK : 1 / (10 : ℚ) ^ n ≤ 1 / (10 : ℚ) ^ K :=
      inv_ten_pow_anti (le_trans (le_max_right m K) hn)
    have h2n : 2 / (10 : ℚ) ^ n ≤ δ := by
      have hmul := mul_le_mul_of_nonneg_left (hleK.trans hK.le) (by norm_num : (0 : ℚ) ≤ 2)
      have hL : 2 * (1 / (10 : ℚ) ^ n) = 2 / (10 : ℚ) ^ n := by ring
      have hR : 2 * (δ / 2) = δ := by ring
      rw [hL, hR] at hmul
      exact hmul
    have h1 : crApprox x m - (1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) ≤ crApprox x n := by
      have hsub := add_le_add_right hrx (crApprox x m)
      have hL : crApprox x m + -(1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) =
          crApprox x m - (1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) := by ring
      have hR : crApprox x m + (crApprox x n - crApprox x m) = crApprox x n := by ring
      rwa [hL, hR] at hsub
    have h2 : crApprox y n ≤ crApprox y m + (1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) := by
      have hadd := add_le_add_right hry (crApprox y m)
      have hL : crApprox y m + (crApprox y n - crApprox y m) = crApprox y n := by ring
      rwa [hL] at hadd
    have hdiff : (crApprox x m - crApprox y m - 2 / (10 : ℚ) ^ m) - 2 / (10 : ℚ) ^ n ≤
        crApprox x n - crApprox y n := by
      have hsub := sub_le_sub h1 h2
      have hident : crApprox x m - (1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) -
          (crApprox y m + (1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m)) =
          (crApprox x m - crApprox y m - 2 / (10 : ℚ) ^ m) - 2 / (10 : ℚ) ^ n := by ring
      rwa [hident] at hsub
    have h2δ : crApprox x m - crApprox y m - 2 / (10 : ℚ) ^ m = 2 * δ := by
      dsimp [δ]; ring
    rw [h2δ] at hdiff
    have hδ_le : δ ≤ 2 * δ - 2 / (10 : ℚ) ^ n := by
      have := sub_le_sub_left h2n (2 * δ)
      have heq : 2 * δ - δ = δ := by ring
      rwa [heq] at this
    exact hδ_le.trans hdiff
  · rintro ⟨δ, hδ, N, hN⟩
    obtain ⟨K, hK⟩ := exists_inv_ten_pow_lt (div_pos hδ (by norm_num : (0 : ℚ) < 5))
    refine (crGt_iff_approx x y).2 ⟨max N K, ?_⟩
    have hdiff := hN (max N K) (le_max_left N K)
    have hleK : 1 / (10 : ℚ) ^ (max N K) ≤ 1 / (10 : ℚ) ^ K :=
      inv_ten_pow_anti (le_max_right N K)
    have h4lt : 4 / (10 : ℚ) ^ (max N K) < δ := by
      have h5 : 5 * (1 / (10 : ℚ) ^ (max N K)) < δ := by
        have := mul_lt_mul_of_pos_left (hleK.trans_lt hK) (by norm_num : (0 : ℚ) < 5)
        have hR : 5 * (δ / 5) = δ := by ring
        rwa [hR] at this
      have h4le5 : 4 / (10 : ℚ) ^ (max N K) ≤ 5 * (1 / (10 : ℚ) ^ (max N K)) := by
        have hpos : (0 : ℚ) ≤ 1 / (10 : ℚ) ^ (max N K) := by positivity
        have : 4 / (10 : ℚ) ^ (max N K) = 4 * (1 / (10 : ℚ) ^ (max N K)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by norm_num) hpos
      exact lt_of_le_of_lt h4le5 h5
    exact lt_sub_iff_add_lt'.1 (h4lt.trans_le hdiff)

theorem crGt_irrefl (x : ConstructiveReal) : ¬crGt x x := by
  rintro ⟨n, hn⟩
  have h1 : x.seq n < x.seq n + 4 := lt_add_of_pos_right _ (by norm_num)
  exact lt_irrefl _ (lt_trans h1 hn)

theorem crGt_asymm {x y : ConstructiveReal} (hxy : crGt x y) : ¬crGt y x := by
  intro hyx
  obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := (crGt_iff_sep x y).1 hxy
  obtain ⟨δ₂, hδ₂, N₂, hN₂⟩ := (crGt_iff_sep y x).1 hyx
  have h1 := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  have hsum : δ₁ + δ₂ ≤ 0 := by
    have := add_le_add h1 h2
    have hz : crApprox x (max N₁ N₂) - crApprox y (max N₁ N₂) +
        (crApprox y (max N₁ N₂) - crApprox x (max N₁ N₂)) = 0 := by ring
    rw [hz] at this
    exact this
  exact not_lt_of_ge hsum (add_pos hδ₁ hδ₂)

theorem crGt_cotrans {x y : ConstructiveReal} (hxy : crGt x y) (z : ConstructiveReal) :
    crGt x z ∨ crGt z y := by
  obtain ⟨δ, hδ, N, hN⟩ := (crGt_iff_sep x y).1 hxy
  obtain ⟨K0, hK0⟩ := exists_inv_ten_pow_lt (div_pos hδ (by norm_num : (0 : ℚ) < 16))
  set K : ℕ := max N K0
  have hgap : δ ≤ crApprox x K - crApprox y K := hN K (le_max_left N K0)
  have hK_lt : 1 / (10 : ℚ) ^ K < δ / 16 := (inv_ten_pow_anti (le_max_right N K0)).trans_lt hK0
  set mid : ℚ := (crApprox x K + crApprox y K) / 2
  if hz : crApprox z K ≤ mid then
    left
    refine (crGt_iff_sep x z).2 ⟨δ / 4, div_pos hδ (by norm_num), K, fun n hn ↦ ?_⟩
    have hxzK : δ / 2 ≤ crApprox x K - crApprox z K := by
      have h1 : (crApprox x K - crApprox y K) / 2 ≤ crApprox x K - mid := by
        dsimp [mid]; exact le_of_eq (by ring)
      have h2 : crApprox x K - mid ≤ crApprox x K - crApprox z K := sub_le_sub_left hz _
      exact (div_le_div_of_nonneg_right hgap (by norm_num)).trans (h1.trans h2)
    have hrx := (abs_le.1 (crApprox_regular x n K)).1
    have hrz := (abs_le.1 (crApprox_regular z n K)).2
    have hleK : 1 / (10 : ℚ) ^ n ≤ 1 / (10 : ℚ) ^ K := inv_ten_pow_anti hn
    have h4K : 4 / (10 : ℚ) ^ K ≤ δ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hK_lt.le (by norm_num : (0 : ℚ) ≤ 4)
      have hL : 4 * (1 / (10 : ℚ) ^ K) = 4 / (10 : ℚ) ^ K := by ring
      have hR : 4 * (δ / 16) = δ / 4 := by ring
      rwa [hL, hR] at hmul
    have hadd2 : 1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ K ≤ 2 / (10 : ℚ) ^ K := by
      have hsum := add_le_add_left hleK (1 / (10 : ℚ) ^ K)
      have heq : 1 / (10 : ℚ) ^ K + 1 / (10 : ℚ) ^ K = 2 / (10 : ℚ) ^ K := by ring
      exact hsum.trans_eq heq
    have h1 : crApprox x K - 2 / (10 : ℚ) ^ K ≤ crApprox x n := by
      have hsub : -(2 / (10 : ℚ) ^ K) ≤ crApprox x n - crApprox x K :=
        (neg_le_neg hadd2).trans hrx
      have hstep := add_le_add_right hsub (crApprox x K)
      have hL : crApprox x K + -(2 / (10 : ℚ) ^ K) = crApprox x K - 2 / (10 : ℚ) ^ K := by ring
      have hR : crApprox x K + (crApprox x n - crApprox x K) = crApprox x n := by ring
      rwa [hL, hR] at hstep
    have h2 : crApprox z n ≤ crApprox z K + 2 / (10 : ℚ) ^ K := by
      have hstep := add_le_add_right (hrz.trans hadd2) (crApprox z K)
      have hL : crApprox z K + (crApprox z n - crApprox z K) = crApprox z n := by ring
      rwa [hL] at hstep
    have hdiff : crApprox x K - crApprox z K - 4 / (10 : ℚ) ^ K ≤
        crApprox x n - crApprox z n := by
      have hsub := sub_le_sub h1 h2
      have heq : crApprox x K - 2 / (10 : ℚ) ^ K - (crApprox z K + 2 / (10 : ℚ) ^ K) =
          crApprox x K - crApprox z K - 4 / (10 : ℚ) ^ K := by ring
      rwa [heq] at hsub
    have hδ4 : δ / 4 ≤ δ / 2 - 4 / (10 : ℚ) ^ K := by
      have hsub := sub_le_sub_left h4K (δ / 2)
      have heq : δ / 2 - δ / 4 = δ / 4 := by ring
      rwa [heq] at hsub
    exact hδ4.trans ((sub_le_sub_right hxzK _).trans hdiff)
  else
    right
    have hz_gt : mid < crApprox z K := lt_of_not_ge hz
    refine (crGt_iff_sep z y).2 ⟨δ / 4, div_pos hδ (by norm_num), K, fun n hn ↦ ?_⟩
    have hzyK : δ / 2 ≤ crApprox z K - crApprox y K := by
      have h1 : (crApprox x K - crApprox y K) / 2 = mid - crApprox y K := by
        dsimp [mid]; ring
      have h2 : mid - crApprox y K ≤ crApprox z K - crApprox y K := sub_le_sub_right hz_gt.le _
      exact (div_le_div_of_nonneg_right hgap (by norm_num)).trans (h1.trans_le h2)
    have hrz := (abs_le.1 (crApprox_regular z n K)).1
    have hry := (abs_le.1 (crApprox_regular y n K)).2
    have hleK : 1 / (10 : ℚ) ^ n ≤ 1 / (10 : ℚ) ^ K := inv_ten_pow_anti hn
    have h4K : 4 / (10 : ℚ) ^ K ≤ δ / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hK_lt.le (by norm_num : (0 : ℚ) ≤ 4)
      have hL : 4 * (1 / (10 : ℚ) ^ K) = 4 / (10 : ℚ) ^ K := by ring
      have hR : 4 * (δ / 16) = δ / 4 := by ring
      rwa [hL, hR] at hmul
    have hadd2 : 1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ K ≤ 2 / (10 : ℚ) ^ K := by
      have hsum := add_le_add_left hleK (1 / (10 : ℚ) ^ K)
      have heq : 1 / (10 : ℚ) ^ K + 1 / (10 : ℚ) ^ K = 2 / (10 : ℚ) ^ K := by ring
      exact hsum.trans_eq heq
    have h1 : crApprox z K - 2 / (10 : ℚ) ^ K ≤ crApprox z n := by
      have hsub : -(2 / (10 : ℚ) ^ K) ≤ crApprox z n - crApprox z K :=
        (neg_le_neg hadd2).trans hrz
      have hstep := add_le_add_right hsub (crApprox z K)
      have hL : crApprox z K + -(2 / (10 : ℚ) ^ K) = crApprox z K - 2 / (10 : ℚ) ^ K := by ring
      have hR : crApprox z K + (crApprox z n - crApprox z K) = crApprox z n := by ring
      rwa [hL, hR] at hstep
    have h2 : crApprox y n ≤ crApprox y K + 2 / (10 : ℚ) ^ K := by
      have hstep := add_le_add_right (hry.trans hadd2) (crApprox y K)
      have hL : crApprox y K + (crApprox y n - crApprox y K) = crApprox y n := by ring
      rwa [hL] at hstep
    have hdiff : crApprox z K - crApprox y K - 4 / (10 : ℚ) ^ K ≤
        crApprox z n - crApprox y n := by
      have hsub := sub_le_sub h1 h2
      have heq : crApprox z K - 2 / (10 : ℚ) ^ K - (crApprox y K + 2 / (10 : ℚ) ^ K) =
          crApprox z K - crApprox y K - 4 / (10 : ℚ) ^ K := by ring
      rwa [heq] at hsub
    have hδ4 : δ / 4 ≤ δ / 2 - 4 / (10 : ℚ) ^ K := by
      have hsub := sub_le_sub_left h4K (δ / 2)
      have heq : δ / 2 - δ / 4 = δ / 4 := by ring
      rwa [heq] at hsub
    exact hδ4.trans ((sub_le_sub_right hzyK _).trans hdiff)

theorem crGt_trans {x y z : ConstructiveReal} (h1 : crGt x y) (h2 : crGt y z) : crGt x z :=
  (crGt_cotrans h1 z).elim id fun hzy ↦ False.elim (crGt_asymm h2 hzy)

theorem crGe_refl (x : ConstructiveReal) : crGe x x :=
  crGt_irrefl x

theorem crGe_of_crGt {x y : ConstructiveReal} (h : crGt x y) : crGe x y :=
  crGt_asymm h

theorem crGt_of_crGt_crGe {x y z : ConstructiveReal} (h1 : crGt x y) (h2 : crGe y z) :
    crGt x z :=
  (crGt_cotrans h1 z).elim id fun hzy ↦ False.elim (h2 hzy)

theorem crGt_of_crGe_crGt {x y z : ConstructiveReal} (h1 : crGe x y) (h2 : crGt y z) :
    crGt x z :=
  (crGt_cotrans h2 x).elim (fun hyx ↦ False.elim (h1 hyx)) id

theorem crGe_trans {x y z : ConstructiveReal} (h1 : crGe x y) (h2 : crGe y z) : crGe x z :=
  fun hzx ↦ h2 (crGt_of_crGt_crGe hzx h1)

theorem crGe_iff_approx_le (x y : ConstructiveReal) :
    crGe x y ↔ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, crApprox y n - crApprox x n ≤ ε := by
  constructor
  · intro hge ε hε
    obtain ⟨N, hN⟩ := exists_inv_ten_pow_lt (div_pos hε (by norm_num : (0 : ℚ) < 4))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h4n : 4 / (10 : ℚ) ^ n ≤ ε := by
      have hle := inv_ten_pow_anti hn
      have hmul := mul_le_mul_of_nonneg_left (hle.trans hN.le) (by norm_num : (0 : ℚ) ≤ 4)
      have hL : 4 * (1 / (10 : ℚ) ^ n) = 4 / (10 : ℚ) ^ n := by ring
      have hR : 4 * (ε / 4) = ε := by ring
      rwa [hL, hR] at hmul
    if hlt : ε < crApprox y n - crApprox x n then
      exfalso
      apply hge
      refine (crGt_iff_approx y x).2 ⟨n, ?_⟩
      exact lt_sub_iff_add_lt'.1 (h4n.trans_lt hlt)
    else
      exact le_of_not_gt hlt
  · intro h hgt
    obtain ⟨δ, hδ, N₁, hN₁⟩ := (crGt_iff_sep y x).1 hgt
    obtain ⟨N₂, hN₂⟩ := h (δ / 2) (div_pos hδ (by norm_num))
    have h1 := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
    have h2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
    have hbad : δ ≤ δ / 2 := h1.trans h2
    have : δ / 2 < δ := div_lt_self hδ (by norm_num)
    exact not_lt_of_ge hbad this

theorem crEquiv_iff_approx (x y : ConstructiveReal) :
    crEquiv x y ↔ ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |crApprox x n - crApprox y n| ≤ ε := by
  constructor
  · rintro ⟨hxy, hyx⟩ ε hε
    obtain ⟨N₁, hN₁⟩ := (crGe_iff_approx_le y x).1 hxy ε hε
    obtain ⟨N₂, hN₂⟩ := (crGe_iff_approx_le x y).1 hyx ε hε
    refine ⟨max N₁ N₂, fun n hn ↦ abs_le.2 ⟨?_, ?_⟩⟩
    · have h := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
      have h2 := neg_le_neg h
      have heq : -(crApprox y n - crApprox x n) = crApprox x n - crApprox y n := by ring
      rwa [heq] at h2
    · exact hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  · intro h
    refine ⟨(crGe_iff_approx_le y x).2 fun ε hε ↦ ?_, (crGe_iff_approx_le x y).2 fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn ↦ (abs_le.1 (hN n hn)).2⟩
    · obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := (abs_le.1 (hN n hn)).1
      have h2 := neg_le_neg h1
      rw [neg_neg] at h2
      have heq : -(crApprox x n - crApprox y n) = crApprox y n - crApprox x n := by ring
      rwa [heq] at h2

theorem crEquiv_refl (x : ConstructiveReal) : crEquiv x x :=
  ⟨crGt_irrefl x, crGt_irrefl x⟩

theorem crEquiv_symm {x y : ConstructiveReal} (h : crEquiv x y) : crEquiv y x :=
  ⟨h.2, h.1⟩

theorem crEquiv_trans {x y z : ConstructiveReal} (h1 : crEquiv x y) (h2 : crEquiv y z) :
    crEquiv x z :=
  ⟨fun hxz ↦ (crGt_cotrans hxz y).elim h1.1 h2.1,
   fun hzx ↦ (crGt_cotrans hzx y).elim h2.2 h1.2⟩

instance : Trans crEquiv crEquiv crEquiv where
  trans := crEquiv_trans

theorem crEquiv_stable (x y : ConstructiveReal) : Stable (crEquiv x y) :=
  (not_stable _).and (not_stable _)

theorem crGe_stable (x y : ConstructiveReal) : Stable (crGe x y) :=
  not_stable _

theorem crEquiv.crGt_left {x x' y : ConstructiveReal} (hx : crEquiv x x') (h : crGt x y) :
    crGt x' y :=
  crGt_of_crGe_crGt hx.1 h

theorem crEquiv.crGt_right {x y y' : ConstructiveReal} (hy : crEquiv y y') (h : crGt x y) :
    crGt x y' :=
  crGt_of_crGt_crGe h hy.2

theorem crEquiv.crGe_left {x x' y : ConstructiveReal} (hx : crEquiv x x') (h : crGe x y) :
    crGe x' y :=
  crGe_trans hx.1 h

theorem crEquiv.crGe_right {x y y' : ConstructiveReal} (hy : crEquiv y y') (h : crGe x y) :
    crGe x y' :=
  crGe_trans h hy.2

theorem cr_trichotomy_stable {Q : Prop} (hQ : Stable Q) (x y : ConstructiveReal)
    (hgt : crGt x y → Q) (hlt : crGt y x → Q) (heq : crEquiv x y → Q) : Q :=
  hQ.by_cases (crGt x y) hgt fun h1 ↦
    hQ.by_cases (crGt y x) hlt fun h2 ↦ heq ⟨h1, h2⟩

theorem crGt_of_approx_sep {x y : ConstructiveReal} {δ : ℚ} (hδ : 0 < δ) {N : ℕ}
    (h : ∀ n ≥ N, crApprox x n - crApprox y n ≥ δ) : crGt x y :=
  (crGt_iff_sep x y).2 ⟨δ, hδ, N, h⟩

theorem crEquiv_of_approx_close {x y : ConstructiveReal}
    (h : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |crApprox x n - crApprox y n| ≤ ε) :
    crEquiv x y :=
  (crEquiv_iff_approx x y).2 h

theorem crGe_of_approx_le {x y : ConstructiveReal}
    (h : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, crApprox y n - crApprox x n ≤ ε) :
    crGe x y :=
  (crGe_iff_approx_le x y).2 h

/-! ### Constructive Arithmetic Operations -/

/-- Negation `-x` on `ConstructiveReal`. -/
@[expose] def crNeg (x : ConstructiveReal) : ConstructiveReal where
  seq n := -x.seq n
  regular m n := by
    have h := x.regular m n
    have heq : -x.seq m / (10 : ℚ) ^ m - -x.seq n / (10 : ℚ) ^ n =
        -(x.seq m / (10 : ℚ) ^ m - x.seq n / (10 : ℚ) ^ n) := by ring
    rw [heq, abs_neg]
    exact h

@[simp]
theorem crApprox_crNeg (x : ConstructiveReal) (n : ℕ) :
    crApprox (crNeg x) n = -crApprox x n := by
  dsimp [crApprox, crNeg]
  exact neg_div ((10 : ℚ) ^ n) (x.seq n)

/-- Addition `x + y` on `ConstructiveReal`. -/
@[expose] def crAdd (x y : ConstructiveReal) : ConstructiveReal where
  seq n := (x.seq (n + 1) + y.seq (n + 1)) / 10
  regular m n := by
    have hxm : (x.seq (m + 1) + y.seq (m + 1)) / 10 / (10 : ℚ) ^ m =
        crApprox x (m + 1) + crApprox y (m + 1) := by
      dsimp [crApprox]; rw [pow_succ]; ring
    have hxn : (x.seq (n + 1) + y.seq (n + 1)) / 10 / (10 : ℚ) ^ n =
        crApprox x (n + 1) + crApprox y (n + 1) := by
      dsimp [crApprox]; rw [pow_succ]; ring
    rw [hxm, hxn]
    have hdiff : crApprox x (m + 1) + crApprox y (m + 1) -
        (crApprox x (n + 1) + crApprox y (n + 1)) =
        (crApprox x (m + 1) - crApprox x (n + 1)) +
        (crApprox y (m + 1) - crApprox y (n + 1)) := by ring
    rw [hdiff]
    have hx := crApprox_regular x (m + 1) (n + 1)
    have hy := crApprox_regular y (m + 1) (n + 1)
    have htri := (abs_add_le _ _).trans (add_le_add hx hy)
    have hsum : 1 / (10 : ℚ) ^ (m + 1) + 1 / (10 : ℚ) ^ (n + 1) +
        (1 / (10 : ℚ) ^ (m + 1) + 1 / (10 : ℚ) ^ (n + 1)) =
        (1 / 5) * (1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) := by
      rw [pow_succ, pow_succ]; ring
    have hle : (1 / 5 : ℚ) * (1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) ≤
        1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n :=
      mul_le_of_le_one_left (by positivity) (by norm_num)
    exact htri.trans (hsum.le.trans hle)

theorem crApprox_crAdd (x y : ConstructiveReal) (n : ℕ) :
    crApprox (crAdd x y) n = crApprox x (n + 1) + crApprox y (n + 1) := by
  dsimp [crApprox, crAdd]
  rw [pow_succ]
  ring

/-- Subtraction `x - y` on `ConstructiveReal`. -/
@[expose] def crSub (x y : ConstructiveReal) : ConstructiveReal :=
  crAdd x (crNeg y)

theorem crApprox_crSub (x y : ConstructiveReal) (n : ℕ) :
    crApprox (crSub x y) n = crApprox x (n + 1) - crApprox y (n + 1) := by
  dsimp [crSub]
  rw [crApprox_crAdd, crApprox_crNeg]
  ring

/-- Absolute value `|x|` on `ConstructiveReal`. -/
@[expose] def crAbs (x : ConstructiveReal) : ConstructiveReal where
  seq n := |x.seq n|
  regular m n := by
    have hpm : (0 : ℚ) ≤ (10 : ℚ) ^ m := by positivity
    have hpn : (0 : ℚ) ≤ (10 : ℚ) ^ n := by positivity
    have h1 : |x.seq m| / (10 : ℚ) ^ m = |crApprox x m| := by
      dsimp [crApprox]
      rw [abs_div, abs_of_nonneg hpm]
    have h2 : |x.seq n| / (10 : ℚ) ^ n = |crApprox x n| := by
      dsimp [crApprox]
      rw [abs_div, abs_of_nonneg hpn]
    rw [h1, h2]
    exact (abs_abs_sub_abs_le _ _).trans (crApprox_regular x m n)

@[simp]
theorem crApprox_crAbs (x : ConstructiveReal) (n : ℕ) :
    crApprox (crAbs x) n = |crApprox x n| := by
  change |x.seq n| / (10 : ℚ) ^ n = |x.seq n / (10 : ℚ) ^ n|
  rw [abs_div, abs_of_nonneg (ten_pow_pos n).le]

theorem rat_min_div_of_nonneg (a b c : ℚ) (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  if h : a ≤ b then
    have hd : a / c ≤ b / c := div_le_div_of_nonneg_right h hc
    rw [min_eq_left h, min_eq_left hd]
  else
    have h' : b ≤ a := le_of_not_ge h
    have hd : b / c ≤ a / c := div_le_div_of_nonneg_right h' hc
    rw [min_eq_right h', min_eq_right hd]

theorem rat_neg_min_neg (a b : ℚ) : -min (-a) (-b) = max a b := by
  if h : a ≤ b then
    rw [min_eq_right (neg_le_neg h), neg_neg, max_eq_right h]
  else
    have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_left (neg_le_neg h'), neg_neg, max_eq_left h']

theorem abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℚ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  if h1 : a₁ ≤ b₁ then
    rw [min_eq_left h1]
    if h2 : a₂ ≤ b₂ then
      rw [min_eq_left h2]
      exact le_max_left _ _
    else
      have h2' : b₂ ≤ a₂ := le_of_not_ge h2
      rw [min_eq_right h2']
      refine abs_le.2 ⟨?_, ?_⟩
      · have hle : -max |a₁ - a₂| |b₁ - b₂| ≤ a₁ - a₂ :=
          (abs_le.1 (le_max_left |a₁ - a₂| |b₁ - b₂|)).1
        exact hle.trans (sub_le_sub_left h2' a₁)
      · have hle : b₁ - b₂ ≤ max |a₁ - a₂| |b₁ - b₂| :=
          (abs_le.1 (le_max_right |a₁ - a₂| |b₁ - b₂|)).2
        exact (sub_le_sub_right h1 b₂).trans hle
  else
    have h1' : b₁ ≤ a₁ := le_of_not_ge h1
    rw [min_eq_right h1']
    if h2 : a₂ ≤ b₂ then
      rw [min_eq_left h2]
      refine abs_le.2 ⟨?_, ?_⟩
      · have hle : -max |a₁ - a₂| |b₁ - b₂| ≤ b₁ - b₂ :=
          (abs_le.1 (le_max_right |a₁ - a₂| |b₁ - b₂|)).1
        exact hle.trans (sub_le_sub_left h2 b₁)
      · have hle : a₁ - a₂ ≤ max |a₁ - a₂| |b₁ - b₂| :=
          (abs_le.1 (le_max_left |a₁ - a₂| |b₁ - b₂|)).2
        exact (sub_le_sub_right h1' a₂).trans hle
    else
      have h2' : b₂ ≤ a₂ := le_of_not_ge h2
      rw [min_eq_right h2']
      exact le_max_right _ _

/-- Minimum `min x y` on `ConstructiveReal`. -/
@[expose] def crMin (x y : ConstructiveReal) : ConstructiveReal where
  seq n := min (x.seq n) (y.seq n)
  regular m n := by
    have h1 : min (x.seq m) (y.seq m) / (10 : ℚ) ^ m = min (crApprox x m) (crApprox y m) := by
      dsimp [crApprox]
      exact rat_min_div_of_nonneg _ _ _ (ten_pow_pos m).le
    have h2 : min (x.seq n) (y.seq n) / (10 : ℚ) ^ n = min (crApprox x n) (crApprox y n) := by
      dsimp [crApprox]
      exact rat_min_div_of_nonneg _ _ _ (ten_pow_pos n).le
    rw [h1, h2]
    exact (abs_min_sub_min_le _ _ _ _).trans
      (max_le (crApprox_regular x m n) (crApprox_regular y m n))

/-- Maximum `max x y` on `ConstructiveReal`. -/
@[expose] def crMax (x y : ConstructiveReal) : ConstructiveReal :=
  crNeg (crMin (crNeg x) (crNeg y))

@[simp]
theorem crApprox_crMin (x y : ConstructiveReal) (n : ℕ) :
    crApprox (crMin x y) n = min (crApprox x n) (crApprox y n) := by
  dsimp [crApprox, crMin]
  exact rat_min_div_of_nonneg _ _ _ (ten_pow_pos n).le

@[simp]
theorem crApprox_crMax (x y : ConstructiveReal) (n : ℕ) :
    crApprox (crMax x y) n = max (crApprox x n) (crApprox y n) := by
  dsimp [crMax]
  rw [crApprox_crNeg, crApprox_crMin, crApprox_crNeg, crApprox_crNeg]
  exact rat_neg_min_neg _ _

/-- Explicit index shift for `crMul` so the product regularity bound holds constructively. -/
@[expose] def crMulShift (x y : ConstructiveReal) : ℕ :=
  (crBound x + crBound y).num.natAbs + 1

theorem crBound_add_le_ten_pow (x y : ConstructiveReal) :
    crBound x + crBound y ≤ (10 : ℚ) ^ crMulShift x y := by
  have hden : (1 : ℚ) ≤ ((crBound x + crBound y).den : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt (crBound x + crBound y).pos
  have hqnum : ((crBound x + crBound y).num : ℚ) ≤
      ((crBound x + crBound y).num.natAbs : ℚ) := Int.cast_le.2 Int.le_natAbs
  have h1 : crBound x + crBound y ≤ ((crBound x + crBound y).num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den (crBound x + crBound y)]
    have h0 : 0 ≤ ((crBound x + crBound y).num.natAbs : ℚ) := by positivity
    exact (div_le_iff₀ (by positivity)).2
      (hqnum.trans (le_mul_of_one_le_right h0 hden))
  have h2 : ((crBound x + crBound y).num.natAbs : ℚ) ≤ ((crMulShift x y : ℕ) : ℚ) := by
    dsimp [crMulShift]
    exact_mod_cast Nat.le_succ _
  exact h1.trans (h2.trans (nat_le_ten_pow_rat (crMulShift x y)))

/-- Multiplication `x * y` on `ConstructiveReal`. -/
@[expose] def crMul (x y : ConstructiveReal) : ConstructiveReal where
  seq n := (10 : ℚ) ^ n * (crApprox x (n + crMulShift x y) * crApprox y (n + crMulShift x y))
  regular m n := by
    set s := crMulShift x y
    have hm : (10 : ℚ) ^ m ≠ 0 := by positivity
    have hn : (10 : ℚ) ^ n ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hm, mul_div_cancel_left₀ _ hn]
    have hid : crApprox x (m + s) * crApprox y (m + s) -
        crApprox x (n + s) * crApprox y (n + s) =
        crApprox x (m + s) * (crApprox y (m + s) - crApprox y (n + s)) +
        (crApprox x (m + s) - crApprox x (n + s)) * crApprox y (n + s) := by ring
    rw [hid]
    have htri := abs_add_le
      (crApprox x (m + s) * (crApprox y (m + s) - crApprox y (n + s)))
      ((crApprox x (m + s) - crApprox x (n + s)) * crApprox y (n + s))
    rw [abs_mul, abs_mul] at htri
    have hxB := abs_crApprox_le_crBound x (m + s)
    have hyB := abs_crApprox_le_crBound y (n + s)
    have hrx := crApprox_regular x (m + s) (n + s)
    have hry := crApprox_regular y (m + s) (n + s)
    have hterm1 : |crApprox x (m + s)| * |crApprox y (m + s) - crApprox y (n + s)| ≤
        crBound x * (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) :=
      mul_le_mul hxB hry (abs_nonneg _) (crBound_pos x).le
    have hterm2 : |crApprox x (m + s) - crApprox x (n + s)| * |crApprox y (n + s)| ≤
        (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) * crBound y :=
      mul_le_mul hrx hyB (abs_nonneg _) (by positivity)
    have hcomb := htri.trans (add_le_add hterm1 hterm2)
    have hfac : crBound x * (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) +
        (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) * crBound y =
        (crBound x + crBound y) * (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) := by ring
    rw [hfac] at hcomb
    have hB := mul_le_mul_of_nonneg_right (crBound_add_le_ten_pow x y)
      (show (0 : ℚ) ≤ 1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s) by positivity)
    have hpow : (10 : ℚ) ^ s * (1 / (10 : ℚ) ^ (m + s) + 1 / (10 : ℚ) ^ (n + s)) =
        1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n := by
      rw [pow_add, pow_add]
      have hms : (10 : ℚ) ^ s ≠ 0 := by positivity
      field_simp [hms]
    exact hcomb.trans (hB.trans hpow.le)

theorem crApprox_crMul (x y : ConstructiveReal) (n : ℕ) :
    crApprox (crMul x y) n =
      crApprox x (n + crMulShift x y) * crApprox y (n + crMulShift x y) := by
  dsimp [crApprox, crMul]
  have h : (10 : ℚ) ^ n ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ h

/-- Squaring `x^2` on `ConstructiveReal`. -/
@[expose] def crSq (x : ConstructiveReal) : ConstructiveReal :=
  crMul x x

/-! ### Constructive Square Root via `Nat.sqrt` -/

/-- Nonnegative rational radicand approximation `max 0 (crApprox x (2 * n + 2))` for `crSqrt`. -/
@[expose] def crSqrtRad (x : ConstructiveReal) (n : ℕ) : ℚ :=
  max 0 (crApprox x (2 * n + 2))

theorem crSqrtRad_eq (x : ConstructiveReal) (n : ℕ) :
    crSqrtRad x n = max 0 (crApprox x (2 * n + 2)) := rfl

/-- Integer square root numerator used in `crSqrtApprox`. -/
@[expose] def crSqrtNat (x : ConstructiveReal) (n : ℕ) : ℕ :=
  Nat.sqrt (((crSqrtRad x n).num.toNat * 10 ^ (2 * n + 2)) / (crSqrtRad x n).den)

/-- `n`-th rational approximation to the constructive square root of `x`. -/
@[expose] def crSqrtApprox (x : ConstructiveReal) (n : ℕ) : ℚ :=
  (crSqrtNat x n : ℚ) / (10 : ℚ) ^ (n + 1)

theorem crSqrtRad_nonneg (x : ConstructiveReal) (n : ℕ) :
    0 ≤ crSqrtRad x n :=
  le_max_left 0 (crApprox x (2 * n + 2))

theorem crSqrtRad_num_toNat (x : ConstructiveReal) (n : ℕ) :
    ((crSqrtRad x n).num.toNat : ℚ) / ((crSqrtRad x n).den : ℚ) = crSqrtRad x n := by
  have hnn : 0 ≤ crSqrtRad x n := crSqrtRad_nonneg x n
  have hnum : 0 ≤ (crSqrtRad x n).num := Rat.num_nonneg.2 hnn
  have heq : ((crSqrtRad x n).num.toNat : ℤ) = (crSqrtRad x n).num := Int.toNat_of_nonneg hnum
  have heqQ : ((crSqrtRad x n).num.toNat : ℚ) = ((crSqrtRad x n).num : ℚ) := by exact_mod_cast heq
  rw [heqQ, Rat.num_div_den]

theorem crSqrtApprox_sq_le (x : ConstructiveReal) (n : ℕ) :
    crSqrtApprox x n ^ 2 ≤ crSqrtRad x n := by
  set r := crSqrtRad x n
  set N : ℕ := (r.num.toNat * 10 ^ (2 * n + 2)) / r.den
  have hden : 0 < r.den := r.pos
  have hsq : Nat.sqrt N ^ 2 ≤ N := by
    rw [Nat.pow_two]
    exact Nat.sqrt_le N
  have hdiv : N * r.den ≤ r.num.toNat * 10 ^ (2 * n + 2) := Nat.div_mul_le_self _ _
  have hNat : Nat.sqrt N ^ 2 * r.den ≤ r.num.toNat * 10 ^ (2 * n + 2) :=
    (Nat.mul_le_mul_right r.den hsq).trans hdiv
  have hQ : (Nat.sqrt N : ℚ) ^ 2 * (r.den : ℚ) ≤
      (r.num.toNat : ℚ) * (10 : ℚ) ^ (2 * n + 2) := by
    exact_mod_cast hNat
  have hr : (r.num.toNat : ℚ) / (r.den : ℚ) = r := crSqrtRad_num_toNat x n
  have hdenQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast hden
  have h10 : (0 : ℚ) < (10 : ℚ) ^ (2 * n + 2) := by positivity
  have hdivQ : (Nat.sqrt N : ℚ) ^ 2 / (10 : ℚ) ^ (2 * n + 2) ≤
      (r.num.toNat : ℚ) / (r.den : ℚ) := by
    rw [div_le_div_iff₀ h10 hdenQ]
    exact hQ
  rw [hr] at hdivQ
  have hpow : crSqrtApprox x n ^ 2 = (Nat.sqrt N : ℚ) ^ 2 / (10 : ℚ) ^ (2 * n + 2) := by
    dsimp [crSqrtApprox, crSqrtNat]
    rw [div_pow, ← pow_mul, add_mul, one_mul, mul_comm n 2]
  rw [hpow]
  exact hdivQ

theorem crSqrtRad_lt_succ_sq (x : ConstructiveReal) (n : ℕ) :
    crSqrtRad x n <
      (crSqrtApprox x n + 1 / (10 : ℚ) ^ (n + 1)) ^ 2 + 1 / (10 : ℚ) ^ (2 * n + 2) := by
  set r := crSqrtRad x n
  set N : ℕ := (r.num.toNat * 10 ^ (2 * n + 2)) / r.den
  have hden : 0 < r.den := r.pos
  have hlt_div : r.num.toNat * 10 ^ (2 * n + 2) < (N + 1) * r.den :=
    (Nat.lt_mul_div_succ _ hden).trans_eq (Nat.mul_comm _ _)
  have hlt_sqrt : N < (Nat.sqrt N + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt N
  have hlt_nat : r.num.toNat * 10 ^ (2 * n + 2) < ((Nat.sqrt N + 1) ^ 2 + 1) * r.den := by
    have h1 : (N + 1) * r.den ≤ ((Nat.sqrt N + 1) ^ 2 + 1) * r.den :=
      Nat.mul_le_mul_right r.den (Nat.succ_le_succ hlt_sqrt.le)
    exact lt_of_lt_of_le hlt_div h1
  have hQ : (r.num.toNat : ℚ) * (10 : ℚ) ^ (2 * n + 2) <
      (((Nat.sqrt N + 1 : ℕ) : ℚ) ^ 2 + 1) * (r.den : ℚ) := by
    exact_mod_cast hlt_nat
  have hdenQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast hden
  have h10 : (0 : ℚ) < (10 : ℚ) ^ (2 * n + 2) := by positivity
  have hdivQ : (r.num.toNat : ℚ) / (r.den : ℚ) <
      (((Nat.sqrt N + 1 : ℕ) : ℚ) ^ 2 + 1) / (10 : ℚ) ^ (2 * n + 2) := by
    rw [div_lt_div_iff₀ hdenQ h10]
    exact hQ
  rw [crSqrtRad_num_toNat x n] at hdivQ
  have hR : (((Nat.sqrt N + 1 : ℕ) : ℚ) ^ 2 + 1) / (10 : ℚ) ^ (2 * n + 2) =
      (crSqrtApprox x n + 1 / (10 : ℚ) ^ (n + 1)) ^ 2 + 1 / (10 : ℚ) ^ (2 * n + 2) := by
    dsimp [crSqrtApprox, crSqrtNat]
    have hsum : (Nat.sqrt N : ℚ) / (10 : ℚ) ^ (n + 1) + 1 / (10 : ℚ) ^ (n + 1) =
        ((Nat.sqrt N + 1 : ℕ) : ℚ) / (10 : ℚ) ^ (n + 1) := by
      push_cast; rw [add_div]
    rw [hsum, div_pow, ← pow_mul, add_mul, one_mul, mul_comm n 2, add_div]
  rw [← hR]
  exact hdivQ

theorem crSqrtApprox_le_one_side (x : ConstructiveReal) (m n : ℕ) :
    crSqrtApprox x m ≤ crSqrtApprox x n + (1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) := by
  if hbad : crSqrtApprox x n + (1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) < crSqrtApprox x m then
    exfalso
    set a := crSqrtApprox x n + 1 / (10 : ℚ) ^ (n + 1)
    set b := 1 / (10 : ℚ) ^ m + 9 / (10 : ℚ) ^ (n + 1)
    have ha_nn : 0 ≤ a := by dsimp [a, crSqrtApprox]; positivity
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hsplit : a + b = crSqrtApprox x n + (1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) := by
      dsimp [a, b]
      rw [pow_succ]
      ring
    have hab_lt : a + b < crSqrtApprox x m := hsplit.symm ▸ hbad
    have hsq_gt : (a + b) ^ 2 < crSqrtApprox x m ^ 2 := by
      have h0 : 0 ≤ a + b := add_nonneg ha_nn hb_pos.le
      exact pow_lt_pow_left₀ hab_lt h0 (by norm_num)
    have hbin : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
      have : (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * a * b := by ring
      have h2ab : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha_nn) hb_pos.le
      exact sub_nonneg.1 (this ▸ h2ab)
    have hb2_gt : 1 / (10 : ℚ) ^ (2 * m + 2) + 2 / (10 : ℚ) ^ (2 * n + 2) < b ^ 2 := by
      have hm1 : 1 / (10 : ℚ) ^ (2 * m + 2) < 1 / (10 : ℚ) ^ (2 * m) := by
        have hlt : (10 : ℚ) ^ (2 * m) < (10 : ℚ) ^ (2 * m + 2) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        exact one_div_lt_one_div_of_lt (by positivity) hlt
      have hn1 : 2 / (10 : ℚ) ^ (2 * n + 2) < 81 / (10 : ℚ) ^ (2 * n + 2) :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      have hsum : 1 / (10 : ℚ) ^ (2 * m) + 81 / (10 : ℚ) ^ (2 * n + 2) ≤ b ^ 2 := by
        have hbm : b ^ 2 = (1 / (10 : ℚ) ^ m) ^ 2 +
            2 * (1 / (10 : ℚ) ^ m) * (9 / (10 : ℚ) ^ (n + 1)) +
            (9 / (10 : ℚ) ^ (n + 1)) ^ 2 := by dsimp [b]; ring
        have hp1 : (1 / (10 : ℚ) ^ m) ^ 2 = 1 / (10 : ℚ) ^ (2 * m) := by
          rw [div_pow, one_pow, ← pow_mul, mul_comm m 2]
        have hp2 : (9 / (10 : ℚ) ^ (n + 1)) ^ 2 = 81 / (10 : ℚ) ^ (2 * n + 2) := by
          rw [div_pow, ← pow_mul, add_mul, one_mul, mul_comm n 2]; norm_num
        rw [hbm, hp1, hp2]
        have hcross : 0 ≤ 2 * (1 / (10 : ℚ) ^ m) * (9 / (10 : ℚ) ^ (n + 1)) := by positivity
        have ha := le_add_of_nonneg_right (a := 1 / (10 : ℚ) ^ (2 * m)) hcross
        exact add_le_add_left ha (81 / (10 : ℚ) ^ (2 * n + 2))
      exact (add_lt_add hm1 hn1).trans_le hsum
    have hrad_diff : crSqrtRad x m ≤
        crSqrtRad x n + 1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2) := by
      have hreg := crApprox_regular x (2 * m + 2) (2 * n + 2)
      have hmax : |crSqrtRad x m - crSqrtRad x n| ≤
          1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2) := by
        dsimp [crSqrtRad]
        have hmax' : |max 0 (crApprox x (2 * m + 2)) - max 0 (crApprox x (2 * n + 2))| ≤
            |crApprox x (2 * m + 2) - crApprox x (2 * n + 2)| := by
          have hmin := abs_min_sub_min_le (0 : ℚ) (-crApprox x (2 * m + 2))
            0 (-crApprox x (2 * n + 2))
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), neg_sub_neg] at hmin
          have heq : |max (0 : ℚ) (crApprox x (2 * m + 2)) - max 0 (crApprox x (2 * n + 2))| =
              |min (0 : ℚ) (-crApprox x (2 * m + 2)) -
                min 0 (-crApprox x (2 * n + 2))| := by
            have hL : max (0 : ℚ) (crApprox x (2 * m + 2)) =
                -min 0 (-crApprox x (2 * m + 2)) := by
              rw [← rat_neg_min_neg, neg_zero]
            have hR : max (0 : ℚ) (crApprox x (2 * n + 2)) =
                -min 0 (-crApprox x (2 * n + 2)) := by
              rw [← rat_neg_min_neg, neg_zero]
            rw [hL, hR, neg_sub_neg, abs_sub_comm]
          rw [heq]
          simpa [abs_sub_comm] using hmin
        exact hmax'.trans hreg
      have h2 := (abs_le.1 hmax).2
      have hstep := add_le_add_right h2 (crSqrtRad x n)
      have hL : crSqrtRad x n + (crSqrtRad x m - crSqrtRad x n) = crSqrtRad x m := by ring
      have hR : crSqrtRad x n + (1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2)) =
          crSqrtRad x n + 1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2) := by ring
      rwa [hL, hR] at hstep
    have hupper : crSqrtApprox x m ^ 2 <
        a ^ 2 + (1 / (10 : ℚ) ^ (2 * m + 2) + 2 / (10 : ℚ) ^ (2 * n + 2)) := by
      have h1 := crSqrtApprox_sq_le x m
      have h2 := crSqrtRad_lt_succ_sq x n
      have h3 : crSqrtRad x n + 1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2) <
          a ^ 2 + (1 / (10 : ℚ) ^ (2 * m + 2) + 2 / (10 : ℚ) ^ (2 * n + 2)) := by
        have hlt := add_lt_add_left h2
          (1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2))
        have hL : crSqrtRad x n + (1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2)) =
            crSqrtRad x n + 1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2) := by ring
        have hR : (crSqrtApprox x n + 1 / (10 : ℚ) ^ (n + 1)) ^ 2 + 1 / (10 : ℚ) ^ (2 * n + 2) +
            (1 / (10 : ℚ) ^ (2 * m + 2) + 1 / (10 : ℚ) ^ (2 * n + 2)) =
            a ^ 2 + (1 / (10 : ℚ) ^ (2 * m + 2) + 2 / (10 : ℚ) ^ (2 * n + 2)) := by
          dsimp [a]; ring
        rwa [hL, hR] at hlt
      exact (h1.trans hrad_diff).trans_lt h3
    have hlower : a ^ 2 + (1 / (10 : ℚ) ^ (2 * m + 2) + 2 / (10 : ℚ) ^ (2 * n + 2)) <
        crSqrtApprox x m ^ 2 :=
      (add_lt_add_right hb2_gt (a ^ 2)).trans (hbin.trans_lt hsq_gt)
    exact lt_irrefl _ (hlower.trans hupper)
  else
    exact le_of_not_gt hbad

/-- Constructive square root `√(max 0 x)` on `ConstructiveReal` via `Nat.sqrt`. -/
@[expose] def crSqrt (x : ConstructiveReal) : ConstructiveReal where
  seq n := (crSqrtNat x n : ℚ) / 10
  regular m n := by
    have hm : (crSqrtNat x m : ℚ) / 10 / (10 : ℚ) ^ m = crSqrtApprox x m := by
      dsimp [crSqrtApprox]; rw [pow_succ]; ring
    have hn : (crSqrtNat x n : ℚ) / 10 / (10 : ℚ) ^ n = crSqrtApprox x n := by
      dsimp [crSqrtApprox]; rw [pow_succ]; ring
    rw [hm, hn]
    refine abs_le.2 ⟨?_, ?_⟩
    · have h := crSqrtApprox_le_one_side x n m
      have hneg := neg_le_neg (sub_le_iff_le_add'.2 h)
      have heq : -(crSqrtApprox x n - crSqrtApprox x m) =
          crSqrtApprox x m - crSqrtApprox x n := by ring
      have heq2 : -(1 / (10 : ℚ) ^ n + 1 / (10 : ℚ) ^ m) =
          -(1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n) := by ring
      rwa [heq, heq2] at hneg
    · exact sub_le_iff_le_add'.2 (crSqrtApprox_le_one_side x m n)

theorem crApprox_crSqrt (x : ConstructiveReal) (n : ℕ) :
    crApprox (crSqrt x) n = crSqrtApprox x n := by
  change ((crSqrtNat x n : ℚ) / 10) / (10 : ℚ) ^ n = (crSqrtNat x n : ℚ) / (10 : ℚ) ^ (n + 1)
  rw [pow_succ]
  ring

theorem crSqrt_nonneg (x : ConstructiveReal) : crGe (crSqrt x) crZero := by
  refine crGe_of_approx_le fun ε hε ↦ ⟨0, fun n _ ↦ ?_⟩
  rw [crApprox_crZero, zero_sub, crApprox_crSqrt]
  have hnn : 0 ≤ crSqrtApprox x n := by dsimp [crSqrtApprox]; positivity
  exact (neg_nonpos.2 hnn).trans hε.le

/-! ### Constructive Multiplicative Inverse `1 / y` for `y.seq N > 4` -/

theorem crApprox_pos_of_witness {y : ConstructiveReal} {N : ℕ} (hN : y.seq N > 4)
    {k : ℕ} (hk : N ≤ k) : 2 / (10 : ℚ) ^ N ≤ crApprox y k := by
  have hyN : 4 / (10 : ℚ) ^ N < crApprox y N := by
    dsimp [crApprox]
    exact div_lt_div_of_pos_right hN (ten_pow_pos N)
  have hreg := (abs_le.1 (crApprox_regular y k N)).1
  have hleN : 1 / (10 : ℚ) ^ k ≤ 1 / (10 : ℚ) ^ N := inv_ten_pow_anti hk
  have hdiff : crApprox y N - 2 / (10 : ℚ) ^ N ≤ crApprox y k := by
    have hadd : 1 / (10 : ℚ) ^ k + 1 / (10 : ℚ) ^ N ≤ 2 / (10 : ℚ) ^ N := by
      have hsum := add_le_add_left hleN (1 / (10 : ℚ) ^ N)
      have heq : 1 / (10 : ℚ) ^ N + 1 / (10 : ℚ) ^ N = 2 / (10 : ℚ) ^ N := by ring
      exact hsum.trans_eq heq
    have hsub : -(2 / (10 : ℚ) ^ N) ≤ crApprox y k - crApprox y N :=
      (neg_le_neg hadd).trans hreg
    have hstep := add_le_add_right hsub (crApprox y N)
    have hL : crApprox y N + -(2 / (10 : ℚ) ^ N) = crApprox y N - 2 / (10 : ℚ) ^ N := by ring
    have hR : crApprox y N + (crApprox y k - crApprox y N) = crApprox y k := by ring
    rwa [hL, hR] at hstep
  have h2 : 2 / (10 : ℚ) ^ N < crApprox y N - 2 / (10 : ℚ) ^ N := by
    have hsub := sub_lt_sub_right hyN (2 / (10 : ℚ) ^ N)
    have heq : 4 / (10 : ℚ) ^ N - 2 / (10 : ℚ) ^ N = 2 / (10 : ℚ) ^ N := by ring
    rwa [heq] at hsub
  exact h2.le.trans hdiff

/-- Constructive multiplicative inverse `1 / y` given a witness `N` with `y.seq N > 4`
(i.e. `crApprox y N > 4 / 10^N`, matching `crGt y crZero`). -/
@[expose] def crInvAt (y : ConstructiveReal) (N : ℕ) (hN : y.seq N > 4) : ConstructiveReal where
  seq n := (10 : ℚ) ^ n / crApprox y (n + 3 * N)
  regular m n := by
    have hm_pos : 0 < crApprox y (m + 3 * N) :=
      lt_of_lt_of_le (by positivity) (crApprox_pos_of_witness hN (by omega))
    have hn_pos : 0 < crApprox y (n + 3 * N) :=
      lt_of_lt_of_le (by positivity) (crApprox_pos_of_witness hN (by omega))
    have hm1 : (10 : ℚ) ^ m / crApprox y (m + 3 * N) / (10 : ℚ) ^ m =
        1 / crApprox y (m + 3 * N) := by
      have hpow : (10 : ℚ) ^ m ≠ 0 := by positivity
      field_simp [hpow, hm_pos.ne']
    have hn1 : (10 : ℚ) ^ n / crApprox y (n + 3 * N) / (10 : ℚ) ^ n =
        1 / crApprox y (n + 3 * N) := by
      have hpow : (10 : ℚ) ^ n ≠ 0 := by positivity
      field_simp [hpow, hn_pos.ne']
    rw [hm1, hn1]
    have hdiff : 1 / crApprox y (m + 3 * N) - 1 / crApprox y (n + 3 * N) =
        (crApprox y (n + 3 * N) - crApprox y (m + 3 * N)) /
          (crApprox y (m + 3 * N) * crApprox y (n + 3 * N)) := by
      field_simp [hm_pos.ne', hn_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hn_pos), abs_sub_comm]
    have hreg := crApprox_regular y (m + 3 * N) (n + 3 * N)
    have hm_lb : 2 / (10 : ℚ) ^ N ≤ crApprox y (m + 3 * N) :=
      crApprox_pos_of_witness hN (by omega)
    have hn_lb : 2 / (10 : ℚ) ^ N ≤ crApprox y (n + 3 * N) :=
      crApprox_pos_of_witness hN (by omega)
    have hprod_lb :
        4 / (10 : ℚ) ^ (2 * N) ≤ crApprox y (m + 3 * N) * crApprox y (n + 3 * N) := by
      have hmul := mul_le_mul hm_lb hn_lb (by positivity) (by positivity)
      have heq : 2 / (10 : ℚ) ^ N * (2 / (10 : ℚ) ^ N) = 4 / (10 : ℚ) ^ (2 * N) := by
        rw [two_mul, pow_add]; ring
      rwa [heq] at hmul
    have hdiv := div_le_div₀ (by positivity) hreg (by positivity) hprod_lb
    have hsimp : (1 / (10 : ℚ) ^ (m + 3 * N) + 1 / (10 : ℚ) ^ (n + 3 * N)) /
        (4 / (10 : ℚ) ^ (2 * N)) =
        (1 / 4) * (1 / (10 : ℚ) ^ (m + N) + 1 / (10 : ℚ) ^ (n + N)) := by
      have h10 : (10 : ℚ) ^ N ≠ 0 := by positivity
      rw [show (10 : ℚ) ^ (2 * N) = (10 : ℚ) ^ N * (10 : ℚ) ^ N by rw [two_mul, pow_add],
        pow_add, pow_add, show (10 : ℚ) ^ (3 * N) = (10 : ℚ) ^ N * (10 : ℚ) ^ N * (10 : ℚ) ^ N by
          rw [show 3 * N = N + N + N by omega, pow_add, pow_add]]
      field_simp [h10]
      ring
    rw [hsimp] at hdiv
    have hle1 : (1 / 4 : ℚ) * (1 / (10 : ℚ) ^ (m + N) + 1 / (10 : ℚ) ^ (n + N)) ≤
        1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n := by
      have hm' : 1 / (10 : ℚ) ^ (m + N) ≤ 1 / (10 : ℚ) ^ m := inv_ten_pow_anti (by omega)
      have hn' : 1 / (10 : ℚ) ^ (n + N) ≤ 1 / (10 : ℚ) ^ n := inv_ten_pow_anti (by omega)
      exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (add_le_add hm' hn')
    exact hdiv.trans hle1

theorem crApprox_crInvAt (y : ConstructiveReal) (N : ℕ) (hN : y.seq N > 4) (n : ℕ) :
    crApprox (crInvAt y N hN) n = 1 / crApprox y (n + 3 * N) := by
  dsimp [crApprox, crInvAt]
  have hy_pos : 0 < crApprox y (n + 3 * N) :=
    lt_of_lt_of_le (by positivity) (crApprox_pos_of_witness hN (by omega))
  have h10 : (10 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [h10, hy_pos.ne']

/-- Constructive division `x / y` given a witness `N` with `y.seq N > 4`. -/
@[expose] def crDivAt (x y : ConstructiveReal) (N : ℕ) (hN : y.seq N > 4) : ConstructiveReal :=
  crMul x (crInvAt y N hN)

end Papers.arxiv_2112_11182

end
