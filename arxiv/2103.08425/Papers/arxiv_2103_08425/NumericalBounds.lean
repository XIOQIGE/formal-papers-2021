module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.EvenSpinDisorder

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical Interval Bounds for Disorder Examples and Exact Evaluations

This module provides fast, `sorry`-free, standard-axiom rational interval enclosures for `Real.exp`
and `Real.log` via Taylor truncation (`Real.exp_bound'`) and exact `Real.exp` scaling, used by
the explicit numerical examples in Sections 3--4 of `arXiv:2103.08425v1`.

## Main declarations

- `Papers.arxiv_2103_08425.expTaylorSum`, `Papers.arxiv_2103_08425.expTaylorRem`: order-$n$
  Taylor partial sum and remainder bound of `Real.exp x` on `|x| ≤ 1`.
- `Papers.arxiv_2103_08425.exp_mem_Icc_tight`,
  `Papers.arxiv_2103_08425.exp_mem_Icc_of_abs_le_one`,
  `Papers.arxiv_2103_08425.exp_mem_Icc_of_div`: general `Real.exp x ∈ [lo, hi]` enclosures.
- `Papers.arxiv_2103_08425.log_mem_Icc_of_exp_bounds`,
  `Papers.arxiv_2103_08425.sqrt_mem_Icc_of_sq_bounds`,
  `Papers.arxiv_2103_08425.log_two_exp_sum_mem_Icc_of_ivl`: `Real.log` and `Real.sqrt` enclosures.
- `Papers.arxiv_2103_08425.expIvlQ`, `Papers.arxiv_2103_08425.expIvlQ_sound`,
  `Papers.arxiv_2103_08425.checkPow2`,
  `Papers.arxiv_2103_08425.forall_fin_pow2_of_checkPow2`: computable fixed-point interval
  enclosure for `Real.exp (num / den)` at scale $10^{20}$ and $O(\log n)$-depth batch verifier.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset

/-- Order-$n$ Taylor partial sum of $\exp(x)$ over $\mathbb{R}$. -/
noncomputable def expTaylorSum (x : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ)

/-- Order-$n$ Taylor remainder bound on $|x| \le 1$ from `Real.exp_bound`. -/
noncomputable def expTaylorRem (n : ℕ) : ℝ :=
  (n + 1 : ℝ) / ((Nat.factorial n : ℝ) * n)

theorem exp_mem_Icc_tight {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    expTaylorSum x n - |x| ^ n * expTaylorRem n ≤ Real.exp x ∧
      Real.exp x ≤ expTaylorSum x n + |x| ^ n * expTaylorRem n := by
  have hb := Real.exp_bound hx hn
  have hab : |Real.exp x - expTaylorSum x n| ≤ |x| ^ n * expTaylorRem n := by
    rw [expTaylorSum, expTaylorRem]
    exact_mod_cast hb
  rw [abs_le] at hab
  constructor <;> linarith

theorem exp_mem_Icc_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    expTaylorSum x n - expTaylorRem n ≤ Real.exp x ∧
      Real.exp x ≤ expTaylorSum x n + expTaylorRem n := by
  have ht := exp_mem_Icc_tight hx hn
  have hpow : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have hrem_nn : 0 ≤ expTaylorRem n := by rw [expTaylorRem]; positivity
  have h1 : |x| ^ n * expTaylorRem n ≤ expTaylorRem n := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hpow hrem_nn
  constructor <;> linarith [ht.1, ht.2]

theorem exp_mem_Icc_of_div {x lo hi : ℝ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hy : |x / k| ≤ 1) (hlo_nn : 0 ≤ lo)
    (hlo : lo ≤ expTaylorSum (x / k) n - expTaylorRem n)
    (hhi : expTaylorSum (x / k) n + expTaylorRem n ≤ hi) :
    lo ^ k ≤ Real.exp x ∧ Real.exp x ≤ hi ^ k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hx_eq : x = (k : ℝ) * (x / k) := by field_simp [hk_ne]
  have hexp : Real.exp x = (Real.exp (x / k)) ^ k := by
    conv_lhs => rw [hx_eq]
    rw [Real.exp_nat_mul]
  have hunit := exp_mem_Icc_of_abs_le_one hy hn
  have hlo' : lo ≤ Real.exp (x / k) := hlo.trans hunit.1
  have hhi' : Real.exp (x / k) ≤ hi := hunit.2.trans hhi
  rw [hexp]
  exact ⟨pow_le_pow_left₀ hlo_nn hlo' k, pow_le_pow_left₀ (Real.exp_pos _).le hhi' k⟩

theorem log_mem_Icc_of_exp_bounds {y a b : ℝ} (hy_pos : 0 < y)
    (ha : Real.exp a ≤ y) (hb : y ≤ Real.exp b) :
    a ≤ Real.log y ∧ Real.log y ≤ b := by
  constructor
  · rw [← Real.log_exp a]
    exact Real.log_le_log (Real.exp_pos a) ha
  · rw [← Real.log_exp b]
    exact Real.log_le_log hy_pos hb

theorem sqrt_mem_Icc_of_sq_bounds {y a b : ℝ} (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b)
    (ha : a ^ 2 ≤ y) (hb : y ≤ b ^ 2) :
    a ≤ Real.sqrt y ∧ Real.sqrt y ≤ b := by
  constructor
  · rw [← Real.sqrt_sq ha_nn]
    exact Real.sqrt_le_sqrt ha
  · rw [← Real.sqrt_sq hb_nn]
    exact Real.sqrt_le_sqrt hb

/-- Fixed-point decimal scale $10^{20}$ used for fast kernel-decidable interval arithmetic. -/
@[expose] def expScaleD : ℕ := 100000000000000000000

lemma expScaleD_def : expScaleD = 100000000000000000000 := by rw [expScaleD]

lemma expScaleD_pos : (0 : ℝ) < expScaleD := by rw [expScaleD_def]; norm_num

/-- Sound fixed-point interval product over $[lo, hi] / 10^{20}$. -/
@[expose] def ivMul (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1) / expScaleD, (a.2 * b.2 + expScaleD - 1) / expScaleD)

/-- Sound fixed-point interval power $a^n$ over $[lo, hi] / 10^{20}$. -/
@[expose] def ivPowAux : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, acc => acc
  | k + 1, base, acc => ivPowAux k base (ivMul acc base)

/-- Structurally-recursive binary-tree verifier for `f i = true` on `[lo, lo + 2 ^ d)`,
keeping kernel recursion depth $d$ without well-founded recursion. -/
@[expose] def checkPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

lemma checkPow2_spec (f : ℕ → Bool) (d lo : ℕ) (h : checkPow2 f d lo = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ d → f i = true := by
  induction d generalizing lo with
  | zero =>
    intro i hlo hhi
    have hi : i = lo := by omega
    subst hi
    simpa [checkPow2] using h
  | succ d ih =>
    intro i hlo hhi
    rw [checkPow2, Bool.and_eq_true] at h
    rw [pow_succ'] at hhi
    by_cases hi : i < lo + 2 ^ d
    · exact ih lo h.1 i hlo hi
    · exact ih (lo + 2 ^ d) h.2 i (by omega) (by omega)

theorem forall_fin_pow2_of_checkPow2 (d : ℕ) (f : ℕ → Bool) (h : checkPow2 f d 0 = true)
    (i : Fin (2 ^ d)) : f i.1 = true :=
  checkPow2_spec f d 0 h i.1 (Nat.zero_le _) (by simp)

private lemma ivMul_sound {a b : ℕ × ℕ} {x y : ℝ}
    (hx : (a.1 : ℝ) / expScaleD ≤ x ∧ x ≤ (a.2 : ℝ) / expScaleD)
    (hy : (b.1 : ℝ) / expScaleD ≤ y ∧ y ≤ (b.2 : ℝ) / expScaleD) :
    ((ivMul a b).1 : ℝ) / expScaleD ≤ x * y ∧
      x * y ≤ ((ivMul a b).2 : ℝ) / expScaleD := by
  have hD : (0 : ℝ) < expScaleD := by norm_num [expScaleD]
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx.1
  have hy_nn : 0 ≤ y := le_trans (by positivity) hy.1
  have hb1_nn : (0 : ℝ) ≤ (b.1 : ℝ) / expScaleD := by positivity
  have hlo_mul : (a.1 : ℝ) / expScaleD * ((b.1 : ℝ) / expScaleD) ≤ x * y :=
    mul_le_mul hx.1 hy.1 hb1_nn hx_nn
  have hhi_mul : x * y ≤ (a.2 : ℝ) / expScaleD * ((b.2 : ℝ) / expScaleD) :=
    mul_le_mul hx.2 hy.2 hy_nn (le_trans hx_nn hx.2)
  have hdiv_hi : (a.2 * b.2 : ℕ) ≤
      ((a.2 * b.2 + expScaleD - 1) / expScaleD) * expScaleD := by
    have hD_pos : 0 < expScaleD := by norm_num [expScaleD]
    have hmod := Nat.div_add_mod (a.2 * b.2 + expScaleD - 1) expScaleD
    have hrem := Nat.mod_lt (a.2 * b.2 + expScaleD - 1) hD_pos
    rw [Nat.mul_comm] at hmod
    omega
  constructor
  · have h1 : ((ivMul a b).1 : ℝ) / expScaleD ≤
        (a.1 : ℝ) / expScaleD * ((b.1 : ℝ) / expScaleD) := by
      rw [ivMul, div_mul_div_comm, div_le_div_iff₀ hD (mul_pos hD hD)]
      have h2 : (((a.1 * b.1) / expScaleD : ℕ) : ℝ) * (expScaleD * expScaleD) =
          ((((a.1 * b.1) / expScaleD : ℕ) : ℝ) * expScaleD) * expScaleD := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ hD.le
      exact_mod_cast Nat.div_mul_le_self (a.1 * b.1) expScaleD
    exact h1.trans hlo_mul
  · have h1 : (a.2 : ℝ) / expScaleD * ((b.2 : ℝ) / expScaleD) ≤
        ((ivMul a b).2 : ℝ) / expScaleD := by
      rw [ivMul, div_mul_div_comm, div_le_div_iff₀ (mul_pos hD hD) hD]
      have h2 : (((a.2 * b.2 + expScaleD - 1) / expScaleD : ℕ) : ℝ) * (expScaleD * expScaleD) =
          ((((a.2 * b.2 + expScaleD - 1) / expScaleD : ℕ) : ℝ) * expScaleD) * expScaleD := by ring
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ hD.le
      exact_mod_cast hdiv_hi
    exact hhi_mul.trans h1

private lemma ivPowAux_sound (n : ℕ) (base acc : ℕ × ℕ) (x y : ℝ)
    (hx : (base.1 : ℝ) / expScaleD ≤ x ∧ x ≤ (base.2 : ℝ) / expScaleD)
    (hy : (acc.1 : ℝ) / expScaleD ≤ y ∧ y ≤ (acc.2 : ℝ) / expScaleD) :
    ((ivPowAux n base acc).1 : ℝ) / expScaleD ≤ y * x ^ n ∧
      y * x ^ n ≤ ((ivPowAux n base acc).2 : ℝ) / expScaleD := by
  induction n generalizing acc y with
  | zero => simpa [ivPowAux] using hy
  | succ k ih =>
      rw [ivPowAux, pow_succ']
      simpa [mul_assoc] using ih (ivMul acc base) (y * x) (ivMul_sound hy hx)

private lemma e16Pos_sound :
    (106449445891785942956 : ℝ) / expScaleD ≤ Real.exp (1 / 16) ∧
      Real.exp (1 / 16) ≤ (106449445891785942957 : ℝ) / expScaleD := by
  have hb := exp_mem_Icc_tight (x := (1 / 16 : ℝ)) (by norm_num) (n := 14) (by norm_num)
  have hlo : (106449445891785942956 : ℝ) / expScaleD ≤
      expTaylorSum (1 / 16 : ℝ) 14 - |(1 / 16 : ℝ)| ^ 14 * expTaylorRem 14 := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hhi : expTaylorSum (1 / 16 : ℝ) 14 + |(1 / 16 : ℝ)| ^ 14 * expTaylorRem 14 ≤
      (106449445891785942957 : ℝ) / expScaleD := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

private lemma e16Neg_sound :
    (93941306281347578611 : ℝ) / expScaleD ≤ Real.exp (-(1 / 16)) ∧
      Real.exp (-(1 / 16)) ≤ (93941306281347578612 : ℝ) / expScaleD := by
  have hb := exp_mem_Icc_tight (x := (-(1 / 16) : ℝ)) (by norm_num) (n := 14) (by norm_num)
  have hlo : (93941306281347578611 : ℝ) / expScaleD ≤
      expTaylorSum (-(1 / 16) : ℝ) 14 - |(-(1 / 16) : ℝ)| ^ 14 * expTaylorRem 14 := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hhi : expTaylorSum (-(1 / 16) : ℝ) 14 + |(-(1 / 16) : ℝ)| ^ 14 * expTaylorRem 14 ≤
      (93941306281347578612 : ℝ) / expScaleD := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

private lemma e1Pos_sound :
    (271828182845904523536 : ℝ) / expScaleD ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (271828182845904523537 : ℝ) / expScaleD := by
  have hb := exp_mem_Icc_of_abs_le_one (x := (1 : ℝ)) (by norm_num) (n := 23) (by norm_num)
  have hlo : (271828182845904523536 : ℝ) / expScaleD ≤
      expTaylorSum (1 : ℝ) 23 - expTaylorRem 23 := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hhi : expTaylorSum (1 : ℝ) 23 + expTaylorRem 23 ≤
      (271828182845904523537 : ℝ) / expScaleD := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

private lemma e1Neg_sound :
    (36787944117144232159 : ℝ) / expScaleD ≤ Real.exp (-1) ∧
      Real.exp (-1) ≤ (36787944117144232160 : ℝ) / expScaleD := by
  have hb := exp_mem_Icc_of_abs_le_one (x := (-1 : ℝ)) (by norm_num) (n := 22) (by norm_num)
  have hlo : (36787944117144232159 : ℝ) / expScaleD ≤
      expTaylorSum (-1 : ℝ) 22 - expTaylorRem 22 := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hhi : expTaylorSum (-1 : ℝ) 22 + expTaylorRem 22 ≤
      (36787944117144232160 : ℝ) / expScaleD := by
    rw [expScaleD, expTaylorSum, expTaylorRem]
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

/-- Degree-11 integer Taylor interval enclosure on $|p/q| \le 1/16$ scaled by $10^{20}$. -/
@[expose] def expTaylor12Small (p q : ℤ) : ℕ × ℕ :=
  let D : ℤ := q * q * q * q * q * q * q * q * q * q * q * 39916800
  let p2 := p * p; let p4 := p2 * p2; let p6 := p4 * p2; let p8 := p4 * p4
  let q2 := q * q; let q4 := q2 * q2; let q6 := q4 * q2; let q8 := q4 * q4
  let T : ℤ :=
    p8 * p2 * p + 11 * q * (p8 * p2) + 110 * q2 * (p8 * p) + 990 * q2 * q * p8 +
    7920 * q4 * (p6 * p) + 55440 * q4 * q * p6 + 332640 * q6 * (p4 * p) +
    1663200 * q6 * q * p4 + 6652800 * q8 * (p2 * p) + 19958400 * q8 * q * p2 +
    39916800 * q8 * q2 * p + 39916800 * q8 * q2 * q
  let lo := ((T * expScaleD) / D - 1).toNat
  let hi := ((T * expScaleD + D - 1) / D + 1).toNat
  (lo, hi)

/-- Fast computable fixed-point interval enclosure for $\exp(\mathrm{num}/\mathrm{den})$ at scale
$10^{20}$. -/
@[expose] def expIvlQ (num den : ℤ) : ℕ × ℕ :=
  let q16 : ℤ := (num * 16).tdiv den
  let remNum : ℤ := num * 16 - q16 * den
  let remDen : ℤ := 16 * den
  let base :=
    if 0 ≤ q16 then
      let q := q16.toNat
      ivMul (ivPowAux (q / 16) (271828182845904523536, 271828182845904523537)
              (expScaleD, expScaleD))
            (ivPowAux (q % 16) (106449445891785942956, 106449445891785942957)
              (expScaleD, expScaleD))
    else
      let q := (-q16).toNat
      ivMul (ivPowAux (q / 16) (36787944117144232159, 36787944117144232160)
              (expScaleD, expScaleD))
            (ivPowAux (q % 16) (93941306281347578611, 93941306281347578612)
              (expScaleD, expScaleD))
  ivMul base (expTaylor12Small remNum remDen)

private lemma expTaylor12Small_sound (p q : ℤ) (hq : 0 < q) (hpq : |p| * 16 ≤ q) :
    ((expTaylor12Small p q).1 : ℝ) / expScaleD ≤ Real.exp ((p : ℝ) / q) ∧
      Real.exp ((p : ℝ) / q) ≤ ((expTaylor12Small p q).2 : ℝ) / expScaleD := by
  have hqR : (0 : ℝ) < q := Int.cast_pos.mpr hq
  have hpqR : |(p : ℝ) / q| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
    have h1 : |(p : ℝ)| * 16 ≤ q := by exact_mod_cast hpq
    linarith
  have hunit : |(p : ℝ) / q| ≤ 1 := hpqR.trans (by norm_num)
  have hb := exp_mem_Icc_of_abs_le_one hunit (n := 12) (by norm_num)
  let D : ℤ := q * q * q * q * q * q * q * q * q * q * q * 39916800
  let p2 := p * p; let p4 := p2 * p2; let p6 := p4 * p2; let p8 := p4 * p4
  let q2 := q * q; let q4 := q2 * q2; let q6 := q4 * q2; let q8 := q4 * q4
  let T : ℤ :=
    p8 * p2 * p + 11 * q * (p8 * p2) + 110 * q2 * (p8 * p) + 990 * q2 * q * p8 +
    7920 * q4 * (p6 * p) + 55440 * q4 * q * p6 + 332640 * q6 * (p4 * p) +
    1663200 * q6 * q * p4 + 6652800 * q8 * (p2 * p) + 19958400 * q8 * q * p2 +
    39916800 * q8 * q2 * p + 39916800 * q8 * q2 * q
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_R : (0 : ℝ) < D := Int.cast_pos.mpr hD_pos
  have hT_eq : expTaylorSum ((p : ℝ) / q) 12 = (T : ℝ) / (D : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
    dsimp [T, D, p2, p4, p6, p8, q2, q4, q6, q8, expTaylorSum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    push_cast
    field_simp [hq_ne]
    ring
  have hrem_le : |((p : ℝ) / q)| ^ 12 * expTaylorRem 12 ≤ 1 / (expScaleD : ℝ) := by
    have hpow : |(p : ℝ) / q| ^ 12 ≤ (1 / 16 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (abs_nonneg _) hpqR 12
    have hrem : expTaylorRem 12 ≤ (13 : ℝ) / (479001600 * 12) := by
      rw [expTaylorRem]
      norm_num [Nat.factorial_succ]
    have hrem_nn : 0 ≤ expTaylorRem 12 := by rw [expTaylorRem]; positivity
    have hmul := mul_le_mul hpow hrem hrem_nn (by positivity)
    refine hmul.trans ?_
    rw [expScaleD]
    norm_num
  have hb_tight : |Real.exp ((p : ℝ) / q) - expTaylorSum ((p : ℝ) / q) 12| ≤
      |((p : ℝ) / q)| ^ 12 * expTaylorRem 12 := by
    have h := Real.exp_bound hunit (n := 12) (by norm_num)
    rw [expTaylorSum, expTaylorRem]
    exact_mod_cast h
  have hdiff : |Real.exp ((p : ℝ) / q) - (T : ℝ) / D| ≤ 1 / (expScaleD : ℝ) := by
    rw [← hT_eq]
    exact hb_tight.trans hrem_le
  rw [abs_le] at hdiff
  have hexp_ge : (T : ℝ) / D - 1 / expScaleD ≤ Real.exp ((p : ℝ) / q) := by linarith
  have hexp_le : Real.exp ((p : ℝ) / q) ≤ (T : ℝ) / D + 1 / expScaleD := by linarith
  have hTD_ge : (1 : ℝ) / 2 ≤ (T : ℝ) / D := by
    have hexp_ge2 : Real.exp (-1) ≤ Real.exp ((p : ℝ) / q) :=
      Real.exp_le_exp.mpr (by linarith [abs_le.mp hunit])
    have he1 := e1Neg_sound.1
    have he2 : (0.36 : ℝ) ≤ (36787944117144232159 : ℝ) / expScaleD := by
      dsimp [expScaleD]; norm_num
    have hrem2 : expTaylorRem 12 ≤ (1 : ℝ) / 100 := by
      dsimp [expTaylorRem]; norm_num [Nat.factorial]
    have h0 := hb.2
    rw [hT_eq] at h0
    -- Wait: Real.exp (-1/16) >= 0.9!
    have hexp_ge3 : Real.exp (-(1 / 16)) ≤ Real.exp ((p : ℝ) / q) :=
      Real.exp_le_exp.mpr (by linarith [abs_le.mp hpqR])
    have he16 := e16Neg_sound.1
    have he3 : (0.93 : ℝ) ≤ (93941306281347578611 : ℝ) / expScaleD := by
      dsimp [expScaleD]; norm_num
    linarith
  have hT_pos : 0 < T := by
    have hD2 : (D : ℝ) ≤ 2 * (T : ℝ) := by
      rw [le_div_iff₀ hD_R] at hTD_ge
      linarith
    have h1 : D ≤ 2 * T := by exact_mod_cast hD2
    omega
  have hlo_nonneg : 0 ≤ (T * (expScaleD : ℤ)) / D - 1 := by
    have hD2 : (D : ℝ) ≤ 2 * (T : ℝ) := by
      rw [le_div_iff₀ hD_R] at hTD_ge
      linarith
    have h1 : D ≤ 2 * T := by exact_mod_cast hD2
    have hE : (2 : ℤ) ≤ expScaleD := by norm_num [expScaleD]
    have hmul : D ≤ T * (expScaleD : ℤ) := by nlinarith
    have hdiv : 1 ≤ (T * (expScaleD : ℤ)) / D := (Int.le_ediv_iff_mul_le hD_pos).mpr (by linarith)
    omega
  constructor
  · have hcast_lo : ((expTaylor12Small p q).1 : ℝ) = ((T * expScaleD / D - 1 : ℤ) : ℝ) := by
      change ((((T * (expScaleD : ℤ)) / D - 1).toNat : ℤ) : ℝ) = _
      rw [Int.toNat_of_nonneg hlo_nonneg]
    rw [hcast_lo]
    have hdiv_le : (((T * (expScaleD : ℤ)) / D : ℤ) : ℝ) * D ≤ T * expScaleD := by
      exact_mod_cast Int.ediv_mul_le (T * (expScaleD : ℤ)) hD_pos.ne'
    have hlo_le : ((T * (expScaleD : ℤ) / D - 1 : ℤ) : ℝ) / expScaleD ≤
        (T : ℝ) / D - 1 / expScaleD := by
      have hE : (0 : ℝ) < expScaleD := by norm_num [expScaleD]
      push_cast
      rw [sub_div, sub_le_sub_iff_right, div_le_div_iff₀ hE hD_R]
      linarith
    exact hlo_le.trans hexp_ge
  · have hhi_nonneg : 0 ≤ (T * (expScaleD : ℤ) + D - 1) / D + 1 := by
      have h0 : 0 ≤ T * (expScaleD : ℤ) + D - 1 := by nlinarith [hD_pos, hT_pos]
      have hdiv := Int.ediv_nonneg h0 hD_pos.le
      omega
    have hcast_hi : ((expTaylor12Small p q).2 : ℝ) =
        (((T * expScaleD + D - 1) / D + 1 : ℤ) : ℝ) := by
      change ((((T * (expScaleD : ℤ) + D - 1) / D + 1).toNat : ℤ) : ℝ) = _
      rw [Int.toNat_of_nonneg hhi_nonneg]
    rw [hcast_hi]
    have hle_div : T * (expScaleD : ℤ) ≤ ((T * (expScaleD : ℤ) + D - 1) / D) * D := by
      have hrem := Int.emod_lt_of_pos (T * (expScaleD : ℤ) + D - 1) hD_pos
      have hed := Int.mul_ediv_add_emod (T * (expScaleD : ℤ) + D - 1) D
      nlinarith
    have hhi_ge : (T : ℝ) / D + 1 / expScaleD ≤
        ((((T * (expScaleD : ℤ) + D - 1) / D + 1 : ℤ) : ℝ) / expScaleD) := by
      have hE : (0 : ℝ) < expScaleD := by norm_num [expScaleD]
      push_cast
      rw [add_div, add_le_add_iff_right, div_le_div_iff₀ hD_R hE]
      exact_mod_cast hle_div
    exact hexp_le.trans hhi_ge

theorem expIvlQ_sound (num den : ℤ) (hden : 0 < den) :
    ((expIvlQ num den).1 : ℝ) / expScaleD ≤ Real.exp ((num : ℝ) / den) ∧
      Real.exp ((num : ℝ) / den) ≤ ((expIvlQ num den).2 : ℝ) / expScaleD := by
  let q16 : ℤ := (num * 16).tdiv den
  let remNum : ℤ := num * 16 - q16 * den
  let remDen : ℤ := 16 * den
  have hremDen : 0 < remDen := by omega
  have hrem_bnd : |remNum| * 16 ≤ remDen := by
    have hmod_eq : remNum = (num * 16).tmod den := by
      dsimp [remNum, q16]
      have h := Int.mul_tdiv_add_tmod (num * 16) den
      linarith
    have habs : |(num * 16).tmod den| < den := by
      have h1 := Int.tmod_lt_of_pos (num * 16) hden
      have h2 := Int.lt_tmod_of_pos (num * 16) hden
      exact abs_lt.mpr ⟨h2, h1⟩
    rw [hmod_eq]
    dsimp [remDen]
    omega
  have hsplit_x : (num : ℝ) / den = (q16 : ℝ) * (1 / 16) + (remNum : ℝ) / remDen := by
    have hden_ne : (den : ℝ) ≠ 0 := (Int.cast_pos.mpr hden).ne'
    dsimp [remNum, remDen]
    push_cast
    field_simp [hden_ne]
    ring
  have hbase_sound :
      let base :=
        if 0 ≤ q16 then
          let q := q16.toNat
          ivMul (ivPowAux (q / 16) (271828182845904523536, 271828182845904523537)
                  (expScaleD, expScaleD))
                (ivPowAux (q % 16) (106449445891785942956, 106449445891785942957)
                  (expScaleD, expScaleD))
        else
          let q := (-q16).toNat
          ivMul (ivPowAux (q / 16) (36787944117144232159, 36787944117144232160)
                  (expScaleD, expScaleD))
                (ivPowAux (q % 16) (93941306281347578611, 93941306281347578612)
                  (expScaleD, expScaleD))
      (base.1 : ℝ) / expScaleD ≤ Real.exp ((q16 : ℝ) * (1 / 16)) ∧
        Real.exp ((q16 : ℝ) * (1 / 16)) ≤ (base.2 : ℝ) / expScaleD := by
    have hacc : ((expScaleD : ℝ) / expScaleD ≤ 1 ∧ 1 ≤ (expScaleD : ℝ) / expScaleD) := by
      have hD : (expScaleD : ℝ) ≠ 0 := by norm_num [expScaleD]
      simp [hD]
    split_ifs with hq
    · have hq_eq : (q16.toNat : ℝ) = q16 := by exact_mod_cast Int.toNat_of_nonneg hq
      have hp1 := ivPowAux_sound (q16.toNat / 16)
        (271828182845904523536, 271828182845904523537) (expScaleD, expScaleD)
        (Real.exp 1) 1 e1Pos_sound hacc
      have hp2 := ivPowAux_sound (q16.toNat % 16)
        (106449445891785942956, 106449445891785942957) (expScaleD, expScaleD)
        (Real.exp (1 / 16)) 1 e16Pos_sound hacc
      have hm := ivMul_sound hp1 hp2
      have hexp_eq : (1 * Real.exp 1 ^ (q16.toNat / 16)) *
            (1 * Real.exp (1 / 16) ^ (q16.toNat % 16)) =
          Real.exp ((q16 : ℝ) * (1 / 16)) := by
        rw [one_mul, one_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hdm : q16.toNat = 16 * (q16.toNat / 16) + q16.toNat % 16 :=
          (Nat.div_add_mod q16.toNat 16).symm
        have hdmR : (q16 : ℝ) =
            16 * ((q16.toNat / 16 : ℕ) : ℝ) + ((q16.toNat % 16 : ℕ) : ℝ) := by
          rw [← hq_eq]; exact_mod_cast hdm
        rw [hdmR]; ring
      rwa [hexp_eq] at hm
    · have hnq : 0 ≤ -q16 := by omega
      have hq_eq : ((-q16).toNat : ℝ) = -q16 := by exact_mod_cast Int.toNat_of_nonneg hnq
      have hp1 := ivPowAux_sound ((-q16).toNat / 16)
        (36787944117144232159, 36787944117144232160) (expScaleD, expScaleD)
        (Real.exp (-1)) 1 e1Neg_sound hacc
      have hp2 := ivPowAux_sound ((-q16).toNat % 16)
        (93941306281347578611, 93941306281347578612) (expScaleD, expScaleD)
        (Real.exp (-(1 / 16))) 1 e16Neg_sound hacc
      have hm := ivMul_sound hp1 hp2
      have hexp_eq : (1 * Real.exp (-1) ^ ((-q16).toNat / 16)) *
            (1 * Real.exp (-(1 / 16)) ^ ((-q16).toNat % 16)) =
          Real.exp ((q16 : ℝ) * (1 / 16)) := by
        rw [one_mul, one_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hdm : (-q16).toNat = 16 * ((-q16).toNat / 16) + (-q16).toNat % 16 :=
          (Nat.div_add_mod (-q16).toNat 16).symm
        have hdmR : -(q16 : ℝ) =
            16 * (((-q16).toNat / 16 : ℕ) : ℝ) + (((-q16).toNat % 16 : ℕ) : ℝ) := by
          rw [← hq_eq]; exact_mod_cast hdm
        linarith
      rwa [hexp_eq] at hm
  have hrem_sound := expTaylor12Small_sound remNum remDen hremDen hrem_bnd
  have hmul := ivMul_sound hbase_sound hrem_sound
  change ((expIvlQ num den).1 : ℝ) / expScaleD ≤
      Real.exp ((q16 : ℝ) * (1 / 16)) * Real.exp ((remNum : ℝ) / remDen) ∧
      Real.exp ((q16 : ℝ) * (1 / 16)) * Real.exp ((remNum : ℝ) / remDen) ≤
      ((expIvlQ num den).2 : ℝ) / expScaleD at hmul
  rw [← Real.exp_add, ← hsplit_x] at hmul
  exact hmul

/-- Convenience `Real.log` enclosure for a two-term Boltzmann sum
`((u₁ : ℝ) / dW) * Real.exp (n₁ / den) + ((u₂ : ℝ) / dW) * Real.exp (n₂ / den)` verified by
a single kernel-decidable `ℕ` inequality on `expIvlQ` endpoints. -/
theorem log_two_exp_sum_mem_Icc_of_ivl
    {n₁ n₂ den : ℤ} {u₁ u₂ dW : ℕ} {aLo aHi denA : ℤ}
    (hden : 0 < den) (hdenA : 0 < denA) (hdW : 0 < dW)
    (hu_pos : 0 < u₁ ∨ 0 < u₂)
    (hlo : (expIvlQ aLo denA).2 * dW ≤
      u₁ * (expIvlQ n₁ den).1 + u₂ * (expIvlQ n₂ den).1)
    (hhi : u₁ * (expIvlQ n₁ den).2 + u₂ * (expIvlQ n₂ den).2 ≤
      (expIvlQ aHi denA).1 * dW) :
    (aLo : ℝ) / denA ≤
        Real.log (((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) +
          ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den)) ∧
      Real.log (((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) +
          ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den)) ≤
        (aHi : ℝ) / denA := by
  have hE : (0 : ℝ) < expScaleD := by norm_num [expScaleD]
  have hdWR : (0 : ℝ) < dW := Nat.cast_pos.mpr hdW
  have h1 := expIvlQ_sound n₁ den hden
  have h2 := expIvlQ_sound n₂ den hden
  have haLo := expIvlQ_sound aLo denA hdenA
  have haHi := expIvlQ_sound aHi denA hdenA
  set S : ℝ := ((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) +
    ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den)
  have hS_pos : 0 < S := by
    rcases hu_pos with h | h
    · have hu : (0 : ℝ) < (u₁ : ℝ) / dW := div_pos (Nat.cast_pos.mpr h) hdWR
      have ht1 : 0 < ((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) := mul_pos hu (Real.exp_pos _)
      have ht2 : 0 ≤ ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den) := by positivity
      linarith
    · have hu : (0 : ℝ) < (u₂ : ℝ) / dW := div_pos (Nat.cast_pos.mpr h) hdWR
      have ht1 : 0 ≤ ((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) := by positivity
      have ht2 : 0 < ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den) := mul_pos hu (Real.exp_pos _)
      linarith
  have hS_lo : ((u₁ * (expIvlQ n₁ den).1 + u₂ * (expIvlQ n₂ den).1 : ℕ) : ℝ) /
      (dW * expScaleD) ≤ S := by
    have hmul1 : ((u₁ : ℝ) / dW) * (((expIvlQ n₁ den).1 : ℝ) / expScaleD) ≤
        ((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) :=
      mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have hmul2 : ((u₂ : ℝ) / dW) * (((expIvlQ n₂ den).1 : ℝ) / expScaleD) ≤
        ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den) :=
      mul_le_mul_of_nonneg_left h2.1 (by positivity)
    push_cast
    rw [add_div, ← div_mul_div_comm, ← div_mul_div_comm]
    linarith
  have hS_hi : S ≤ ((u₁ * (expIvlQ n₁ den).2 + u₂ * (expIvlQ n₂ den).2 : ℕ) : ℝ) /
      (dW * expScaleD) := by
    have hmul1 : ((u₁ : ℝ) / dW) * Real.exp ((n₁ : ℝ) / den) ≤
        ((u₁ : ℝ) / dW) * (((expIvlQ n₁ den).2 : ℝ) / expScaleD) :=
      mul_le_mul_of_nonneg_left h1.2 (by positivity)
    have hmul2 : ((u₂ : ℝ) / dW) * Real.exp ((n₂ : ℝ) / den) ≤
        ((u₂ : ℝ) / dW) * (((expIvlQ n₂ den).2 : ℝ) / expScaleD) :=
      mul_le_mul_of_nonneg_left h2.2 (by positivity)
    push_cast
    rw [add_div, ← div_mul_div_comm, ← div_mul_div_comm]
    linarith
  have hloR : (((expIvlQ aLo denA).2 : ℝ) / expScaleD) ≤
      ((u₁ * (expIvlQ n₁ den).1 + u₂ * (expIvlQ n₂ den).1 : ℕ) : ℝ) / (dW * expScaleD) := by
    rw [div_le_div_iff₀ hE (mul_pos hdWR hE)]
    have hcast : ((expIvlQ aLo denA).2 : ℝ) * (dW : ℝ) ≤
        ((u₁ * (expIvlQ n₁ den).1 + u₂ * (expIvlQ n₂ den).1 : ℕ) : ℝ) := by
      exact_mod_cast hlo
    nlinarith [hE.le]
  have hhiR : ((u₁ * (expIvlQ n₁ den).2 + u₂ * (expIvlQ n₂ den).2 : ℕ) : ℝ) / (dW * expScaleD) ≤
      (((expIvlQ aHi denA).1 : ℝ) / expScaleD) := by
    rw [div_le_div_iff₀ (mul_pos hdWR hE) hE]
    have hcast : ((u₁ * (expIvlQ n₁ den).2 + u₂ * (expIvlQ n₂ den).2 : ℕ) : ℝ) ≤
        ((expIvlQ aHi denA).1 : ℝ) * (dW : ℝ) := by
      exact_mod_cast hhi
    nlinarith [hE.le]
  exact log_mem_Icc_of_exp_bounds hS_pos (haLo.2.trans (hloR.trans hS_lo))
    (hS_hi.trans (hhiR.trans haHi.1))

end Papers.arxiv_2103_08425

end
