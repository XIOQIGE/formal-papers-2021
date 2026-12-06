module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Phase Alignment for Superlacunar Cosine Frequencies

This file provides elementary phase-alignment and nested-interval constructions for the
superlacunar frequencies `2 ^ (2 ^ k)` used in Formica, Ostrovsky, and Sirota,
"Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
stationary random processes" (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.superlacunarNatFreq`,
  `Papers.arxiv_2110_01998.superlacunarFreqReal`: the superlacunar frequencies
  `2 ^ (2 ^ k)` as natural numbers and real numbers, with positivity, squaring recurrence,
  and growth bounds.
* `Papers.arxiv_2110_01998.exists_subinterval_cos_ge_half`: single-step sign-alignment lemma
  locating a subinterval of length `(2 * π / 3) / 2 ^ (2 ^ k)` on which
  `± cos (2 ^ (2 ^ k) * t) ≥ 1 / 2`.
* `Papers.arxiv_2110_01998.exists_nested_interval_forall_cos_ge_half`: nested-interval
  induction aligning arbitrarily many consecutive superlacunar cosine frequencies.
* `Papers.arxiv_2110_01998.exists_rat_mem_Ioo_forall_cos_ge_half_of_le`,
  `Papers.arxiv_2110_01998.exists_rat_mem_Ioo_forall_cos_ge_half`: extraction of a rational
  point in any nonempty open interval `(a, b)` achieving simultaneous sign alignment across any
  finite range `Finset.Icc k₀ N`.
-/

@[expose] public section

namespace Papers.arxiv_2110_01998

/-- The `k`-th superlacunar natural frequency `2 ^ (2 ^ k)`. -/
def superlacunarNatFreq (k : ℕ) : ℕ := 2 ^ (2 ^ k)

/-- Unfolding lemma for `superlacunarNatFreq`. -/
theorem superlacunarNatFreq_def (k : ℕ) :
    superlacunarNatFreq k = 2 ^ (2 ^ k) := rfl

/-- The `k`-th superlacunar real frequency `((2 ^ (2 ^ k) : ℕ) : ℝ)`. -/
def superlacunarFreqReal (k : ℕ) : ℝ := ((2 ^ (2 ^ k) : ℕ) : ℝ)

/-- Unfolding lemma for `superlacunarFreqReal`. -/
theorem superlacunarFreqReal_def (k : ℕ) :
    superlacunarFreqReal k = ((2 ^ (2 ^ k) : ℕ) : ℝ) := rfl

/-- Relation between `superlacunarFreqReal` and `superlacunarNatFreq`. -/
theorem superlacunarFreqReal_eq_natCast (k : ℕ) :
    superlacunarFreqReal k = (superlacunarNatFreq k : ℝ) := rfl

/-- Every superlacunar natural frequency is positive. -/
theorem superlacunarNatFreq_pos (k : ℕ) : 0 < superlacunarNatFreq k := by
  unfold superlacunarNatFreq
  positivity

/-- The squaring recurrence `superlacunarNatFreq (k + 1) = superlacunarNatFreq k ^ 2`. -/
theorem superlacunarNatFreq_succ (k : ℕ) :
    superlacunarNatFreq (k + 1) = superlacunarNatFreq k ^ 2 := by
  simp [superlacunarNatFreq, pow_succ, pow_mul]

/-- Every superlacunar real frequency is positive. -/
theorem superlacunarFreqReal_pos (k : ℕ) : 0 < superlacunarFreqReal k := by
  rw [superlacunarFreqReal_eq_natCast]
  exact Nat.cast_pos.mpr (superlacunarNatFreq_pos k)

/-- Every superlacunar real frequency is nonzero. -/
theorem superlacunarFreqReal_ne_zero (k : ℕ) : superlacunarFreqReal k ≠ 0 :=
  (superlacunarFreqReal_pos k).ne'

/-- The squaring recurrence `superlacunarFreqReal (k + 1) = superlacunarFreqReal k ^ 2`. -/
theorem superlacunarFreqReal_succ (k : ℕ) :
    superlacunarFreqReal (k + 1) = superlacunarFreqReal k ^ 2 := by
  rw [superlacunarFreqReal_eq_natCast, superlacunarNatFreq_succ, Nat.cast_pow,
    ← superlacunarFreqReal_eq_natCast]

/-- Monotonicity of `superlacunarNatFreq`. -/
theorem superlacunarNatFreq_mono {j k : ℕ} (hjk : j ≤ k) :
    superlacunarNatFreq j ≤ superlacunarNatFreq k := by
  unfold superlacunarNatFreq
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hjk)

/-- Monotonicity of `superlacunarFreqReal`. -/
theorem superlacunarFreqReal_mono {j k : ℕ} (hjk : j ≤ k) :
    superlacunarFreqReal j ≤ superlacunarFreqReal k := by
  simp only [superlacunarFreqReal_eq_natCast]
  exact Nat.cast_le.mpr (superlacunarNatFreq_mono hjk)

/-- For `k ≥ 2`, `superlacunarNatFreq k` is at least `16`. -/
theorem sixteen_le_superlacunarNatFreq {k : ℕ} (hk : 2 ≤ k) :
    16 ≤ superlacunarNatFreq k := by
  have h16 : superlacunarNatFreq 2 = 16 := by norm_num [superlacunarNatFreq]
  exact h16 ▸ superlacunarNatFreq_mono hk

/-- For `k ≥ 2`, `superlacunarFreqReal k` is at least `16`. -/
theorem sixteen_le_superlacunarFreqReal {k : ℕ} (hk : 2 ≤ k) :
    (16 : ℝ) ≤ superlacunarFreqReal k := by
  rw [superlacunarFreqReal_eq_natCast]
  exact_mod_cast sixteen_le_superlacunarNatFreq hk

/-- For `k ≥ 2`, `16 * superlacunarFreqReal k ≤ superlacunarFreqReal (k + 1)`. -/
theorem sixteen_mul_le_superlacunarFreqReal {k : ℕ} (hk : 2 ≤ k) :
    16 * superlacunarFreqReal k ≤ superlacunarFreqReal (k + 1) := by
  rw [superlacunarFreqReal_succ, sq]
  exact mul_le_mul_of_nonneg_right (sixteen_le_superlacunarFreqReal hk)
    (superlacunarFreqReal_pos k).le

/-- The superlacunar real frequencies are unbounded above (even restricted to `k ≥ 2`). -/
theorem exists_superlacunarFreqReal_ge (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧ M ≤ superlacunarFreqReal k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max M 2)
  have hk2 : 2 ≤ k := by exact_mod_cast (le_max_right M 2).trans hk
  have hkM : M ≤ (k : ℝ) := (le_max_left M 2).trans hk
  have hle : k ≤ superlacunarNatFreq k := by
    have h1 : k ≤ 2 ^ k := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
    have h2 : 2 ^ k ≤ 2 ^ (2 ^ k) := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
    exact h1.trans h2
  refine ⟨k, hk2, hkM.trans ?_⟩
  rw [superlacunarFreqReal_eq_natCast]
  exact_mod_cast hle

/-- Single-step cosine sign-alignment interval lemma: given any interval `[u, v]` of length at
least `(8 * π / 3) / superlacunarFreqReal k` and a desired sign `s : Bool`, there is a
subinterval `[u', v'] ⊆ [u, v]` of length `(2 * π / 3) / superlacunarFreqReal k` on which
`(if s then 1 else -1) * cos (superlacunarFreqReal k * t) ≥ 1 / 2`. -/
theorem exists_subinterval_cos_ge_half
    (k : ℕ) {u v : ℝ}
    (huv : (8 * Real.pi / 3) / superlacunarFreqReal k ≤ v - u)
    (s : Bool) :
    ∃ u' v' : ℝ,
      u ≤ u' ∧
      v' ≤ v ∧
      v' - u' = (2 * Real.pi / 3) / superlacunarFreqReal k ∧
      ∀ t ∈ Set.Icc u' v',
        (if s then (1 : ℝ) else -1) * Real.cos (superlacunarFreqReal k * t) ≥ 1 / 2 := by
  set lam : ℝ := superlacunarFreqReal k
  have hlam_pos : 0 < lam := superlacunarFreqReal_pos k
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let delta : ℝ := if s then 0 else Real.pi
  let m : ℤ := Int.ceil ((lam * u + Real.pi / 3 - delta) / (2 * Real.pi))
  let c : ℝ := (2 * Real.pi * (m : ℝ) + delta) / lam
  let u' : ℝ := c - (Real.pi / 3) / lam
  let v' : ℝ := c + (Real.pi / 3) / lam
  refine ⟨u', v', ?_, ?_, ?_, ?_⟩
  · have hm_le : (lam * u + Real.pi / 3 - delta) / (2 * Real.pi) ≤ (m : ℝ) :=
      Int.le_ceil _
    have hm_mul : lam * u + Real.pi / 3 - delta ≤ 2 * Real.pi * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hm_le h2pi_pos.le
      rw [div_mul_cancel₀ _ h2pi_pos.ne'] at h
      linarith only [h]
    have hu' : u ≤ (2 * Real.pi * (m : ℝ) + delta - Real.pi / 3) / lam := by
      rw [le_div_iff₀ hlam_pos]
      linarith only [hm_mul]
    have hc_eq : u' = (2 * Real.pi * (m : ℝ) + delta - Real.pi / 3) / lam := by
      dsimp [u', c]
      ring
    exact hc_eq ▸ hu'
  · have hm_lt : (m : ℝ) < (lam * u + Real.pi / 3 - delta) / (2 * Real.pi) + 1 :=
      Int.ceil_lt_add_one _
    have hm_mul : 2 * Real.pi * (m : ℝ) < lam * u + Real.pi / 3 - delta + 2 * Real.pi := by
      have h := mul_lt_mul_of_pos_right hm_lt h2pi_pos
      rw [add_mul, div_mul_cancel₀ _ h2pi_pos.ne', one_mul] at h
      linarith only [h]
    have huv_mul : 8 * Real.pi / 3 ≤ lam * (v - u) := by
      rw [div_le_iff₀ hlam_pos] at huv
      linarith only [huv]
    have hv' : (2 * Real.pi * (m : ℝ) + delta + Real.pi / 3) / lam ≤ v := by
      rw [div_le_iff₀ hlam_pos]
      linarith only [hm_mul, huv_mul]
    have hc_eq : v' = (2 * Real.pi * (m : ℝ) + delta + Real.pi / 3) / lam := by
      dsimp [v', c]
      ring
    exact hc_eq ▸ hv'
  · dsimp [u', v']
    ring
  · intro t ht
    rcases ht with ⟨ht_lo, ht_hi⟩
    have hlam_t_lo : lam * c - Real.pi / 3 ≤ lam * t := by
      have h := mul_le_mul_of_nonneg_left ht_lo hlam_pos.le
      calc lam * c - Real.pi / 3
          = lam * (c - (Real.pi / 3) / lam) := by
              rw [mul_sub, mul_div_cancel₀ (Real.pi / 3) hlam_pos.ne']
        _ ≤ lam * t := h
    have hlam_t_hi : lam * t ≤ lam * c + Real.pi / 3 := by
      have h := mul_le_mul_of_nonneg_left ht_hi hlam_pos.le
      calc lam * t
          ≤ lam * (c + (Real.pi / 3) / lam) := h
        _ = lam * c + Real.pi / 3 := by
              rw [mul_add, mul_div_cancel₀ (Real.pi / 3) hlam_pos.ne']
    have hlam_c : lam * c = 2 * Real.pi * (m : ℝ) + delta := by
      dsimp [c]
      exact mul_div_cancel₀ _ hlam_pos.ne'
    let theta : ℝ := lam * t - (2 * Real.pi * (m : ℝ) + delta)
    have htheta_lo : -(Real.pi / 3) ≤ theta := by
      dsimp [theta]
      linarith only [hlam_t_lo, hlam_c]
    have htheta_hi : theta ≤ Real.pi / 3 := by
      dsimp [theta]
      linarith only [hlam_t_hi, hlam_c]
    have hcos_theta : 1 / 2 ≤ Real.cos theta := by
      have hcos_abs : Real.cos (Real.pi / 3) ≤ Real.cos |theta| := by
        apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg theta)
        · linarith only [hpi_pos]
        · exact abs_le.mpr ⟨htheta_lo, htheta_hi⟩
      rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_abs
      exact hcos_abs
    cases s
    · have hdelta : delta = Real.pi := rfl
      have harg : lam * t = (theta + Real.pi) + (m : ℝ) * (2 * Real.pi) := by
        dsimp [theta]
        rw [hdelta]
        ring
      have hcos : Real.cos (lam * t) = -Real.cos theta := by
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      simp only [Bool.false_eq_true, ↓reduceIte, hcos]
      linarith
    · have hdelta : delta = 0 := rfl
      have harg : lam * t = theta + (m : ℝ) * (2 * Real.pi) := by
        dsimp [theta]
        rw [hdelta]
        ring
      have hcos : Real.cos (lam * t) = Real.cos theta := by
        rw [harg, Real.cos_add_int_mul_two_pi]
      simp only [↓reduceIte, one_mul, hcos]
      exact hcos_theta

/-- Inductive nested-interval lemma: starting from `[u, v]` of length at least
`(8 * π / 3) / superlacunarFreqReal k₀` with `2 ≤ k₀`, for any `n : ℕ` and sign sequence
`σ : ℕ → Bool`, there exists a subinterval `[u', v'] ⊆ [u, v]` of length
`(2 * π / 3) / superlacunarFreqReal (k₀ + n)` on which every frequency `k ∈ [k₀, k₀ + n]`
satisfies the cosine sign-alignment bound `(if σ k then 1 else -1) * cos (...) ≥ 1 / 2`. -/
theorem exists_nested_interval_forall_cos_ge_half
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀) (n : ℕ) {u v : ℝ}
    (huv : (8 * Real.pi / 3) / superlacunarFreqReal k₀ ≤ v - u)
    (σ : ℕ → Bool) :
    ∃ u' v' : ℝ,
      u ≤ u' ∧
      v' ≤ v ∧
      v' - u' = (2 * Real.pi / 3) / superlacunarFreqReal (k₀ + n) ∧
      ∀ k ∈ Finset.Icc k₀ (k₀ + n), ∀ t ∈ Set.Icc u' v',
        (if σ k then (1 : ℝ) else -1) * Real.cos (superlacunarFreqReal k * t) ≥ 1 / 2 := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨u', v', hu', hv', hlen, hcos⟩ :=
      exists_subinterval_cos_ge_half k₀ huv (σ k₀)
    refine ⟨u', v', hu', hv', by simpa using hlen, ?_⟩
    intro k hk t ht
    have hk_eq : k = k₀ := by
      rw [Nat.add_zero, Finset.mem_Icc] at hk
      omega
    subst hk_eq
    exact hcos t ht
  | succ n ih =>
    obtain ⟨u₁, v₁, hu₁, hv₁, hlen₁, hcos₁⟩ := ih huv
    have hk_ge : 2 ≤ k₀ + n := by omega
    have h16 : 16 * superlacunarFreqReal (k₀ + n) ≤ superlacunarFreqReal (k₀ + n + 1) :=
      sixteen_mul_le_superlacunarFreqReal hk_ge
    have h4 : 4 * superlacunarFreqReal (k₀ + n) ≤ superlacunarFreqReal (k₀ + n + 1) := by
      have hpos : 0 ≤ superlacunarFreqReal (k₀ + n) := (superlacunarFreqReal_pos _).le
      linarith
    have hstep_len :
        (8 * Real.pi / 3) / superlacunarFreqReal (k₀ + (n + 1)) ≤ v₁ - u₁ := by
      have hpos1 : 0 < superlacunarFreqReal (k₀ + n) := superlacunarFreqReal_pos _
      have hpos2 : 0 < superlacunarFreqReal (k₀ + n + 1) := superlacunarFreqReal_pos _
      rw [hlen₁, show k₀ + (n + 1) = k₀ + n + 1 by ring, div_le_div_iff₀ hpos2 hpos1]
      nlinarith [Real.pi_pos, h4]
    obtain ⟨u', v', hu', hv', hlen', hcos'⟩ :=
      exists_subinterval_cos_ge_half (k₀ + (n + 1)) hstep_len (σ (k₀ + (n + 1)))
    refine ⟨u', v', hu₁.trans hu', hv'.trans hv₁, hlen', ?_⟩
    intro k hk t ht
    rw [Finset.mem_Icc] at hk
    by_cases htop : k = k₀ + (n + 1)
    · subst htop
      exact hcos' t ht
    · have hk_prev : k ∈ Finset.Icc k₀ (k₀ + n) := by
        rw [Finset.mem_Icc]
        omega
      exact hcos₁ k hk_prev t ⟨hu'.trans ht.1, ht.2.trans hv'⟩

/-- Rational extraction with explicit starting index `k₀`: given `a < b`, `2 ≤ k₀` such that
`(8 * π / 3) / superlacunarFreqReal k₀ ≤ (b - a) / 2`, `N ≥ k₀`, and `σ : ℕ → Bool`, there
exists `q : ℚ` with `a < (q : ℝ) < b` such that `(if σ k then 1 else -1) * cos (...) ≥ 1 / 2`
for all `k ∈ Finset.Icc k₀ N`. -/
theorem exists_rat_mem_Ioo_forall_cos_ge_half_of_le
    {a b : ℝ} (hab : a < b) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hle : (8 * Real.pi / 3) / superlacunarFreqReal k₀ ≤ (b - a) / 2)
    {N : ℕ} (hN : k₀ ≤ N) (σ : ℕ → Bool) :
    ∃ q : ℚ,
      a < (q : ℝ) ∧ (q : ℝ) < b ∧
      ∀ k ∈ Finset.Icc k₀ N,
        (if σ k then (1 : ℝ) else -1) * Real.cos (superlacunarFreqReal k * (q : ℝ)) ≥ 1 / 2 := by
  let u : ℝ := a + (b - a) / 4
  let v : ℝ := b - (b - a) / 4
  have hau : a < u := by dsimp [u]; linarith
  have hvb : v < b := by dsimp [v]; linarith
  have huv_eq : v - u = (b - a) / 2 := by dsimp [u, v]; ring
  have huv : (8 * Real.pi / 3) / superlacunarFreqReal k₀ ≤ v - u := huv_eq.symm ▸ hle
  obtain ⟨u', v', hu', hv', hlen', hcos⟩ :=
    exists_nested_interval_forall_cos_ge_half hk₀ (N - k₀) huv σ
  have hlen_pos : 0 < v' - u' := by
    rw [hlen']
    exact div_pos (by positivity [Real.pi_pos]) (superlacunarFreqReal_pos _)
  have hu'v' : u' < v' := sub_pos.mp hlen_pos
  obtain ⟨q, hqu', hqv'⟩ := exists_rat_btwn hu'v'
  refine ⟨q, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro k hk
    have hk' : k ∈ Finset.Icc k₀ (k₀ + (N - k₀)) := by
      rwa [Nat.add_sub_of_le hN]
    exact hcos k hk' (q : ℝ) ⟨hqu'.le, hqv'.le⟩

/-- Rational extraction theorem: for any nonempty open interval `(a, b)`, there exists `k₀ ≥ 2`
such that for every `N ≥ k₀` and every sign choice `σ : ℕ → Bool`, there exists a rational
`q : ℚ` in `(a, b)` satisfying `(if σ k then 1 else -1) * cos (2 ^ (2 ^ k) * q) ≥ 1 / 2` for
all `k ∈ Finset.Icc k₀ N`. -/
theorem exists_rat_mem_Ioo_forall_cos_ge_half
    {a b : ℝ} (hab : a < b) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ (N : ℕ), k₀ ≤ N → ∀ (σ : ℕ → Bool),
        ∃ q : ℚ,
          a < (q : ℝ) ∧ (q : ℝ) < b ∧
          ∀ k ∈ Finset.Icc k₀ N,
            (if σ k then (1 : ℝ) else -1) *
              Real.cos (superlacunarFreqReal k * (q : ℝ)) ≥ 1 / 2 := by
  have hba_half : 0 < (b - a) / 2 := by linarith
  obtain ⟨k₀, hk₀, hM⟩ := exists_superlacunarFreqReal_ge ((8 * Real.pi / 3) / ((b - a) / 2))
  have hle : (8 * Real.pi / 3) / superlacunarFreqReal k₀ ≤ (b - a) / 2 := by
    rw [div_le_iff₀ (superlacunarFreqReal_pos k₀)]
    rw [div_le_iff₀ hba_half] at hM
    linarith
  exact ⟨k₀, hk₀, fun N hN σ => exists_rat_mem_Ioo_forall_cos_ge_half_of_le hab hk₀ hle hN σ⟩

end Papers.arxiv_2110_01998
