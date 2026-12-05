module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehoan Kim, Jaeyong Lee, "Identifiability
   of Covariance Kernels in the Gaussian Process Regression Model", arXiv:2108.04715,
   https://arxiv.org/abs/2108.04715, DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04715.Kernels
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Examples and Source Discrepancy Counterexamples

This module formalizes Section 4 (non-identifiability numerical examples) and the concrete
counterexamples documenting the two errata items in Kim and Lee (`arXiv:2108.04715`) under
standard Lean axioms:

* Section 4.1.1: `nonidentifiable_rbfPeriodic_arithmetic` and `example_sec4_1_1`.
* Section 4.1.2: `example_sec4_1_2_no_period_multiple` and `example_sec4_1_2`.
* Section 4.2 & Errata Item 2: `octahedronPoints`, `halfOctahedronPoints`,
  `counterexample_sec4_2_literal`, `example_sec4_2_repaired_halfScale`, and
  `example_sec4_2_repaired_doubledLengthscales`.
* Errata Item 1: `counterexample_lemma1_zero_in_nat`, `counterexample_lemma1_zero_not_in_nat`,
  `counterexample_thm1_three_distances`, `counterexample_lemma5_and_thm1_four_distances`, and
  `counterexample_thm1_four_points_four_distances`.
-/

@[expose] public section

namespace Papers.arxiv_2108_04715

/-! ### Private Helpers -/

private lemma exp_neg_sq_div_inv_sqrt_neg_log {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (d : ℕ) :
    Real.exp (-(d : ℝ) ^ 2 / (1 / √(-Real.log t)) ^ 2) = t ^ (d ^ 2) := by
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht0 ht1)
  rw [one_div, inv_pow, Real.sq_sqrt hlog.le, div_inv_eq_mul,
    show -(d : ℝ) ^ 2 * -Real.log t = ((d ^ 2 : ℕ) : ℝ) * Real.log t by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log ht0]

private lemma rbfKernel_div_sqrt_log {E : Type*} [SeminormedAddCommGroup E] {σ c b : ℝ}
    (hc : 0 < c) (hb : 1 < b) (x y : E) (m : ℕ) (hxy : ‖x - y‖ ^ 2 = c ^ 2 * (m : ℝ)) :
    rbfKernel σ (c / √(Real.log b)) x y = σ ^ 2 * (b ^ m)⁻¹ := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  rw [rbfKernel_apply, hxy, div_pow, Real.sq_sqrt hlog.le,
    show -(c ^ 2 * (m : ℝ)) / (c ^ 2 / Real.log b) = -((m : ℝ) * Real.log b) by
      field_simp [hc.ne', hlog.ne'],
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hb)]

private lemma periodicKernel_eq_mul_of_log {τ s p u v r : ℝ} (hr : 0 < r)
    (h : -2 * Real.sin (Real.pi * (u - v) / p) ^ 2 / s ^ 2 = Real.log r) :
    periodicKernel τ s p u v = τ ^ 2 * r := by
  rw [periodicKernel_apply, h, Real.exp_log hr]

private lemma sin_sq_pi_div_eq_of_abs {u v p : ℝ} {d : ℕ} (hd : |u - v| = d) :
    Real.sin (Real.pi * (u - v) / p) ^ 2 = Real.sin (Real.pi * d / p) ^ 2 := by
  rcases abs_eq (Nat.cast_nonneg d) |>.mp hd with h | h
  · rw [h]
  · rw [h, show Real.pi * -(d : ℝ) / p = -(Real.pi * d / p) by ring, Real.sin_neg, neg_sq]

private lemma distanceSet_zero_one :
    distanceSet (![0, 1] : Fin 2 → ℝ) = {0, 1} := by
  ext d; rw [distanceSet_real_iff]; constructor
  · rintro ⟨i, j, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩

private lemma div_sqrt_log_lt_div_sqrt_log {c a b : ℝ} (hc : 0 < c) (ha : 1 < a) (hab : a < b) :
    c / √(Real.log b) < c / √(Real.log a) :=
  div_lt_div_of_pos_left hc (Real.sqrt_pos.mpr (Real.log_pos ha))
    (Real.sqrt_lt_sqrt (Real.log_pos ha).le (Real.log_lt_log (zero_lt_one.trans ha) hab))

private lemma gramMatrix_eq_iota {n m : ℕ} (hn : n ≤ m) {σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ p : ℝ}
    (hdist : ∀ d : ℕ, d < m → ∀ u v : ℝ, |u - v| = d →
      rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ p u v =
        rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ p u v)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = (i : ℝ)) :
    rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ p x =
      rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ p x := by
  ext i j
  simp only [Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply]
  let d : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hd_lt : d < m := by omega
  have hd_eq : |x i - x j| = d := by
    rw [hx i, hx j, show ((i : ℝ) - (j : ℝ)) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) by push_cast; ring,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact hdist d hd_lt (x i) (x j) hd_eq

/-! ### Section 4.1.1: Arithmetic Progressions and Period Multiples -/

/-- If all design points lie on an arithmetic progression `x i = x₀ + i * p` with `p ≠ 0`,
then every pairwise difference is an integer multiple of `p`, so the periodic Gram matrix is
constant with entries `τ ^ 2` independent of the lengthscale `s`. -/
theorem nonidentifiable_rbfPeriodic_arithmetic {n : ℕ} (x₀ p : ℝ) (hp : p ≠ 0)
    (σ l τ s₁ s₂ : ℝ) :
    let x : Fin n → ℝ := fun i ↦ x₀ + (i : ℝ) * p
    rbfGramMatrix σ l x + periodicGramMatrix τ s₁ p x =
      rbfGramMatrix σ l x + periodicGramMatrix τ s₂ p x := by
  intro x
  ext i j
  simp only [Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply]
  have hsub : x i - x j = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * p := by
    simp only [x]; push_cast; ring
  rw [periodicKernel_eq_sq_of_sub_eq_int_mul hp hsub,
    periodicKernel_eq_sq_of_sub_eq_int_mul hp hsub]

/-- Section 4.1.1 numerical example: on `x = ![1, 8, 15, 22, 29, 36]` with period `p = 7`, every
distance in `distanceSet x` is a multiple of `7`, `(1, 1, 1, 1)` and `(1, 1, 1, 2)` yield the
same summed Gram matrix, diagonal entries equal `2`, and off-diagonal entries lie in
`(1, 1 + 1e-20)`. -/
theorem example_sec4_1_1 :
    let x : Fin 6 → ℝ := ![1, 8, 15, 22, 29, 36]
    let G := rbfGramMatrix 1 1 x + periodicGramMatrix 1 1 7 x
    (∀ d ∈ distanceSet x, ∃ k : ℕ, d = k * 7) ∧
      G = rbfGramMatrix 1 1 x + periodicGramMatrix 1 2 7 x ∧
      (∀ i : Fin 6, G i i = 2) ∧
      (∀ i j : Fin 6, i ≠ j → 1 < G i j ∧ G i j < 1 + (1e-20 : ℝ)) := by
  intro x G
  have hx : x = fun i : Fin 6 ↦ 1 + (i : ℝ) * 7 := by ext i; fin_cases i <;> norm_num [x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd; rw [distanceSet_real_iff] at hd; obtain ⟨i, j, rfl⟩ := hd
    refine ⟨Int.natAbs ((i : ℤ) - (j : ℤ)), ?_⟩
    rw [hx, show (1 + (i : ℝ) * 7) - (1 + (j : ℝ) * 7) =
        (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * 7 by push_cast; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7), ← Int.cast_abs, Int.abs_eq_natAbs]
    norm_cast
  · dsimp only [G]; rw [hx]
    exact nonidentifiable_rbfPeriodic_arithmetic 1 7 (by norm_num) 1 1 1 1 2
  · intro i
    simp only [G, Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply,
      rbfKernel_self, periodicKernel_self]
    norm_num
  · intro i j hij
    have hp : (7 : ℝ) ≠ 0 := by norm_num
    have hsub : x i - x j = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * 7 := by rw [hx]; push_cast; ring
    have hper : periodicKernel 1 1 7 (x i) (x j) = 1 := by
      rw [periodicKernel_eq_sq_of_sub_eq_int_mul hp hsub]; norm_num
    have hG : G i j = rbfKernel 1 1 (x i) (x j) + 1 := by
      simp only [G, Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply, hper]
    rw [hG]
    refine ⟨by linarith [rbfKernel_pos (l := 1) (one_ne_zero : (1 : ℝ) ≠ 0) (x i) (x j)], ?_⟩
    have hijZ : (i : ℤ) - (j : ℤ) ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
    have hijSq : (1 : ℝ) ≤ (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) ^ 2 := by
      have h0 : 0 < ((i : ℤ) - (j : ℤ)) ^ 2 := sq_pos_of_ne_zero hijZ
      exact_mod_cast (by omega : (1 : ℤ) ≤ ((i : ℤ) - (j : ℤ)) ^ 2)
    have hsq49 : (49 : ℝ) ≤ (x i - x j) ^ 2 := by rw [hsub, mul_pow]; nlinarith
    have h12 : (2.6 : ℝ) < Real.exp 1 := by
      have hadd : (13 / 12 : ℝ) ≤ Real.exp (1 / 12) := by
        linarith [Real.add_one_le_exp (1 / 12 : ℝ)]
      have hpow : (13 / 12 : ℝ) ^ 12 ≤ Real.exp 1 :=
        (pow_le_pow_left₀ (by norm_num) hadd 12).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
      linarith [show (2.6 : ℝ) < (13 / 12 : ℝ) ^ 12 by norm_num]
    have h49 : (10 ^ 20 : ℝ) < Real.exp 49 := by
      have hp1 : (2.6 : ℝ) ^ 49 < Real.exp 49 :=
        (pow_lt_pow_left₀ h12 (by norm_num) (by norm_num)).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
      linarith [show (10 ^ 20 : ℝ) < (2.6 : ℝ) ^ 49 by norm_num]
    have hexp49 : Real.exp (-49) < (1e-20 : ℝ) := by
      rw [Real.exp_neg]
      have hinv := (inv_lt_inv₀ (Real.exp_pos 49) (by norm_num)).mpr h49
      linarith [show (10 ^ 20 : ℝ)⁻¹ = (1e-20 : ℝ) by norm_num]
    have hrbf_lt : rbfKernel 1 1 (x i) (x j) < (1e-20 : ℝ) := by
      rw [rbfKernel_real_apply, one_pow, one_mul, div_one]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp49
    linarith

/-! ### Section 4.1.2: No Positive Period Multiple in `X = {0, 1, 2, 3}`, `p = 4` -/

/-- For `x = ![0, 1, 2, 3]` and period `p = 4`, `distanceSet x = {0, 1, 2, 3}`, so no positive
distance in `distanceSet x` is an integer multiple of `4`. -/
theorem example_sec4_1_2_no_period_multiple :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    distanceSet x = {0, 1, 2, 3} ∧ ∀ α ∈ distanceSet x, 0 < α → ∀ k : ℕ, α ≠ k * 4 := by
  intro x
  have hset : distanceSet x = {0, 1, 2, 3} := by
    ext d; rw [distanceSet_real_iff]; constructor
    · rintro ⟨i, j, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num [x]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, by norm_num [x]⟩
      · exact ⟨1, 0, by norm_num [x]⟩
      · exact ⟨2, 0, by norm_num [x]⟩
      · exact ⟨3, 0, by norm_num [x]⟩
  refine ⟨hset, ?_⟩
  rw [hset]
  intro α hα hpos k hk
  cases k with
  | zero => simp at hk; linarith
  | succ k =>
    push_cast at hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases hα with rfl | rfl | rfl | rfl <;> linarith

private lemma sec4_1_2_witness :
    ∃ σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ : ℝ,
      0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧ 0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
      l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
      ∀ d : ℕ, d < 4 → ∀ u v : ℝ, |u - v| = d →
        rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ 4 u v =
          rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ 4 u v := by
  let f : ℝ → ℝ := fun z ↦ 1 - 3 * z + 6 * z ^ 4 - 2 * z ^ 9
  have hf : Continuous f := by fun_prop
  obtain ⟨z₁, ⟨hz₁l, hz₁u⟩, hf₁⟩ := intermediate_value_Ioo' (by norm_num : (37 / 100 : ℝ) ≤ 3 / 8)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (3 / 8)) (f (37 / 100)) from
      ⟨by norm_num [f], by norm_num [f]⟩)
  obtain ⟨z₂, ⟨hz₂l, hz₂u⟩, hf₂⟩ := intermediate_value_Ioo (by norm_num : (31 / 50 : ℝ) ≤ 5 / 8)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (31 / 50)) (f (5 / 8)) from
      ⟨by norm_num [f], by norm_num [f]⟩)
  have hz₁_pos : 0 < z₁ := by linarith
  have hz₁_lt1 : z₁ < 1 := by linarith
  have hz₂_pos : 0 < z₂ := by linarith
  have hz₂_lt1 : z₂ < 1 := by linarith
  let u₁ : ℝ := 1 - 2 * z₁; let u₂ : ℝ := 1 - 2 * z₂
  let w₁ : ℝ := z₁ - 2 * z₁ ^ 4; let w₂ : ℝ := z₂ - 2 * z₂ ^ 4
  let D : ℝ := u₁ * w₂ - u₂ * w₁
  have hz₁4_l := pow_lt_pow_left₀ hz₁l (by norm_num) (by norm_num : 4 ≠ 0)
  have hz₁4_u := pow_lt_pow_left₀ hz₁u hz₁_pos.le (by norm_num : 4 ≠ 0)
  have hz₂4_l := pow_lt_pow_left₀ hz₂l (by norm_num) (by norm_num : 4 ≠ 0)
  have hz₂4_u := pow_lt_pow_left₀ hz₂u hz₂_pos.le (by norm_num : 4 ≠ 0)
  have hu₁_l : (1 / 4 : ℝ) < u₁ := by dsimp [u₁]; linarith
  have hu₁_u : u₁ < 13 / 50 := by dsimp [u₁]; linarith
  have hu₂_l : -(1 / 4 : ℝ) < u₂ := by dsimp [u₂]; linarith
  have hu₂_u : u₂ < -(6 / 25 : ℝ) := by dsimp [u₂]; linarith
  have hw₁_l : (33 / 100 : ℝ) < w₁ := by
    dsimp [w₁]; linarith [show (3 / 8 : ℝ) ^ 4 < 1 / 50 by norm_num]
  have hw₁_u : w₁ < 34 / 100 := by
    dsimp [w₁]; linarith [show (175 / 10000 : ℝ) < (37 / 100 : ℝ) ^ 4 by norm_num]
  have hw₂_l : (314 / 1000 : ℝ) < w₂ := by
    dsimp [w₂]; linarith [show (5 / 8 : ℝ) ^ 4 < 153 / 1000 by norm_num]
  have hw₂_u : w₂ < 331 / 1000 := by
    dsimp [w₂]; linarith [show (147 / 1000 : ℝ) < (31 / 50 : ℝ) ^ 4 by norm_num]
  have hD_pos : (15 / 100 : ℝ) < D := by dsimp [D]; nlinarith
  have hD_ne : D ≠ 0 := by linarith
  let A₁ : ℝ := (w₂ - u₂ / 3) / D; let A₂ : ℝ := (w₁ - u₁ / 3) / D
  let C₁ : ℝ := (3 + A₂ - A₁) / 2
  have hA₁_pos : 0 < A₁ := div_pos (by linarith) (by linarith)
  have hA₂_pos : 0 < A₂ := div_pos (by linarith) (by linarith)
  have hC₁_pos : 0 < C₁ := by
    have hEq : C₁ = (3 * D + (w₁ - u₁ / 3) - (w₂ - u₂ / 3)) / (2 * D) := by
      dsimp [C₁, A₁, A₂]; field_simp [hD_ne]
    rw [hEq]; exact div_pos (by linarith) (by linarith)
  let σ₁ : ℝ := √A₁; let l₁ : ℝ := 1 / √(-Real.log z₁)
  let τ₁ : ℝ := √(2 * C₁); let s₁ : ℝ := 1 / √(Real.log 2)
  let σ₂ : ℝ := √A₂; let l₂ : ℝ := 1 / √(-Real.log z₂)
  let τ₂ : ℝ := √3; let s₂ : ℝ := 1 / √(Real.log 3)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlne : l₁ ≠ l₂ := by
    intro hl
    have h1 := exp_neg_sq_div_inv_sqrt_neg_log hz₁_pos hz₁_lt1 1
    have h2 := exp_neg_sq_div_inv_sqrt_neg_log hz₂_pos hz₂_lt1 1
    change 1 / √(-Real.log z₁) = 1 / √(-Real.log z₂) at hl
    rw [hl, h2] at h1; simp only [one_pow, pow_one] at h1; linarith
  have hsne : s₁ ≠ s₂ := (div_sqrt_log_lt_div_sqrt_log one_pos one_lt_two (by norm_num)).ne'
  refine ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, Real.sqrt_pos.mpr hA₁_pos,
    div_pos one_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hz₁_pos hz₁_lt1))),
    Real.sqrt_pos.mpr (by linarith), div_pos one_pos (Real.sqrt_pos.mpr hlog2),
    Real.sqrt_pos.mpr hA₂_pos,
    div_pos one_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hz₂_pos hz₂_lt1))),
    Real.sqrt_pos.mpr (by norm_num), div_pos one_pos (Real.sqrt_pos.mpr hlog3), hlne, hsne, ?_⟩
  have hsys0 : A₁ + 2 * C₁ - A₂ = 3 := by dsimp [C₁]; ring
  have hE1 : u₁ * A₁ - u₂ * A₂ = 1 := by
    dsimp [A₁, A₂]; field_simp [hD_ne]; dsimp [D]; ring
  have hE2 : w₁ * A₁ - w₂ * A₂ = 1 / 3 := by
    dsimp [A₁, A₂]; field_simp [hD_ne]; dsimp [D]; ring
  have hsys1 : A₁ * z₁ + C₁ - A₂ * z₂ = 1 := by dsimp [u₁, u₂] at hE1; linarith
  have hsys2 : A₁ * z₁ ^ 4 + C₁ / 2 - A₂ * z₂ ^ 4 = 1 / 3 := by dsimp [w₁, w₂] at hE2; linarith
  have hsys3 : A₁ * z₁ ^ 9 + C₁ - A₂ * z₂ ^ 9 = 1 := by
    have hid : 2 * (A₁ * z₁ ^ 9 + C₁ - A₂ * z₂ ^ 9 - 1) =
        (A₁ + 2 * C₁ - A₂ - 3) - 3 * (A₁ * z₁ + C₁ - A₂ * z₂ - 1) +
          6 * (A₁ * z₁ ^ 4 + C₁ / 2 - A₂ * z₂ ^ 4 - 1 / 3) -
          A₁ * f z₁ + A₂ * f z₂ := by dsimp [f]; ring
    rw [hsys0, hsys1, hsys2, hf₁, hf₂] at hid; linarith
  have hs1sq : s₁ ^ 2 = (Real.log 2)⁻¹ := by
    dsimp [s₁]; rw [div_pow, one_pow, Real.sq_sqrt hlog2.le, one_div]
  have hs2sq : s₂ ^ 2 = (Real.log 3)⁻¹ := by
    dsimp [s₂]; rw [div_pow, one_pow, Real.sq_sqrt hlog3.le, one_div]
  have hσ1sq : σ₁ ^ 2 = A₁ := Real.sq_sqrt hA₁_pos.le
  have hσ2sq : σ₂ ^ 2 = A₂ := Real.sq_sqrt hA₂_pos.le
  have hτ1sq : τ₁ ^ 2 = 2 * C₁ := Real.sq_sqrt (by linarith)
  have hτ2sq : τ₂ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro d hd u v huv
  have hsq : (u - v) ^ 2 = (d : ℝ) ^ 2 := by rw [← sq_abs, huv]
  have hrbf1 : rbfKernel σ₁ l₁ u v = A₁ * z₁ ^ (d ^ 2) := by
    rw [rbfKernel_real_apply, hσ1sq, hsq]
    exact congrArg (A₁ * ·) (exp_neg_sq_div_inv_sqrt_neg_log hz₁_pos hz₁_lt1 d)
  have hrbf2 : rbfKernel σ₂ l₂ u v = A₂ * z₂ ^ (d ^ 2) := by
    rw [rbfKernel_real_apply, hσ2sq, hsq]
    exact congrArg (A₂ * ·) (exp_neg_sq_div_inv_sqrt_neg_log hz₂_pos hz₂_lt1 d)
  have hsin := sin_sq_pi_div_eq_of_abs (p := 4) huv
  have hodd : Real.sin (Real.pi * (u - v) / 4) ^ 2 = 1 / 2 →
      periodicKernel τ₁ s₁ 4 u v = C₁ ∧ periodicKernel τ₂ s₂ 4 u v = 1 := by
    intro hsin_half
    refine ⟨?_, ?_⟩
    · rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 1 / 2) ?_, hτ1sq]
      · ring
      · rw [hsin_half, hs1sq, one_div (2 : ℝ), Real.log_inv]; field_simp [hlog2.ne']
    · rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 1 / 3) ?_, hτ2sq]
      · norm_num
      · rw [hsin_half, hs2sq, one_div (3 : ℝ), Real.log_inv]; field_simp [hlog3.ne']
  interval_cases d
  · have hsin0 : Real.sin (Real.pi * (u - v) / 4) ^ 2 = 0 := by simpa using hsin
    rw [hrbf1, hrbf2, periodicKernel_apply, periodicKernel_apply, hsin0]
    simp [hτ1sq, hτ2sq]; linarith
  · have hsin1 : Real.sin (Real.pi * (u - v) / 4) ^ 2 = 1 / 2 := by
      rw [hsin]; simp [Real.sin_pi_div_four, div_pow]; norm_num
    obtain ⟨hp1, hp2⟩ := hodd hsin1
    rw [hrbf1, hrbf2, hp1, hp2]; norm_num; linarith
  · have hsin2 : Real.sin (Real.pi * (u - v) / 4) ^ 2 = 1 := by
      rw [hsin, show Real.pi * ((2 : ℕ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring,
        Real.sin_pi_div_two, one_pow]
    have hp1 : periodicKernel τ₁ s₁ 4 u v = C₁ / 2 := by
      rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 1 / 4) ?_, hτ1sq]
      · ring
      · rw [hsin2, hs1sq, show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        field_simp [hlog2.ne']; ring
    have hp2 : periodicKernel τ₂ s₂ 4 u v = 1 / 3 := by
      rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 1 / 9) ?_, hτ2sq]
      · norm_num
      · rw [hsin2, hs2sq, show (1 / 9 : ℝ) = (3 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        field_simp [hlog3.ne']; ring
    rw [hrbf1, hrbf2, hp1, hp2]; norm_num; linarith
  · have hsin3 : Real.sin (Real.pi * (u - v) / 4) ^ 2 = 1 / 2 := by
      rw [hsin, show Real.pi * ((3 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
        Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨hp1, hp2⟩ := hodd hsin3
    rw [hrbf1, hrbf2, hp1, hp2]; norm_num; linarith

/-- Section 4.1.2 numerical example: on `x = ![0, 1, 2, 3]` with `p = 4`, there exist positive
parameters with `l₁ ≠ l₂` and `s₁ ≠ s₂` yielding identical summed Gram matrices. -/
theorem example_sec4_1_2 :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    ∃ σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ : ℝ,
      0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧
      0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
      l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
      rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ 4 x =
        rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ 4 x := by
  intro x
  obtain ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂,
    hlne, hsne, hdist⟩ := sec4_1_2_witness
  exact ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂, hlne, hsne,
    gramMatrix_eq_iota le_rfl hdist (fun i ↦ by fin_cases i <;> norm_num [x])⟩

/-! ### Section 4.2 & Errata Item 2: The 2-RBF 6-Point Octahedron Example -/

/-- The six regular octahedron vertices `(±1, ±1, 0), (0, 0, ±√2)` in `ℝ³` from Section 4.2. -/
noncomputable def octahedronPoints : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 1, 0], !₂[1, -1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0], !₂[0, 0, √2], !₂[0, 0, -√2]]

/-- Definitional formula for `octahedronPoints`. -/
theorem octahedronPoints_def :
    octahedronPoints =
      ![!₂[1, 1, 0], !₂[1, -1, 0], !₂[-1, 1, 0], !₂[-1, -1, 0], !₂[0, 0, √2], !₂[0, 0, -√2]] :=
  rfl

/-- Half-scaled octahedron vertices `(±1/2, ±1/2, 0), (0, 0, ±1/√2)` in `ℝ³`, yielding squared
distances `{0, 1, 2}` and reproducing the exact Gram matrix in Section 4.2. -/
noncomputable def halfOctahedronPoints : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ (1 / 2 : ℝ) • octahedronPoints i

/-- Definitional formula for `halfOctahedronPoints`. -/
theorem halfOctahedronPoints_def :
    halfOctahedronPoints = fun i ↦ (1 / 2 : ℝ) • octahedronPoints i := rfl

/-- Pointwise evaluation of `halfOctahedronPoints`. -/
@[simp, grind =]
theorem halfOctahedronPoints_apply (i : Fin 6) :
    halfOctahedronPoints i = (1 / 2 : ℝ) • octahedronPoints i := rfl

private lemma octahedronPoints_norm_sq (i j : Fin 6) :
    ‖octahedronPoints i - octahedronPoints j‖ ^ 2 =
      if i = j then 0
      else if (i, j) ∈ ({(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)} :
          Finset (Fin 6 × Fin 6)) then 8
      else 4 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [octahedronPoints_def, PiLp.sub_apply] <;> ring_nf <;> simp [h2] <;> norm_num

private lemma halfOctahedronPoints_norm_sq (i j : Fin 6) :
    ‖halfOctahedronPoints i - halfOctahedronPoints j‖ ^ 2 =
      if i = j then 0
      else if (i, j) ∈ ({(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)} :
          Finset (Fin 6 × Fin 6)) then 2
      else 1 := by
  rw [halfOctahedronPoints_apply, halfOctahedronPoints_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, octahedronPoints_norm_sq]
  split_ifs <;> norm_num

private lemma distanceFinset_card_three_octahedron
    {x : Fin 6 → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ i j : Fin 6, ‖x i - x j‖ ^ 2 =
      if i = j then 0
      else if (i, j) ∈ ({(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)} :
          Finset (Fin 6 × Fin 6)) then c ^ 2 * 2
      else c ^ 2) :
    (distanceFinset x).card = 3 := by
  have hsqrt : √(c ^ 2 * 2) = c * √2 := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hset : distanceFinset x = {0, c, c * √2} := by
    ext d; rw [mem_distanceFinset]; constructor
    · rintro ⟨i, j, rfl⟩
      have hsq := hnorm i j
      split_ifs at hsq with hij hant
      · simp [hij]
      · have hv : ‖x i - x j‖ = c * √2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, hsqrt]
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr hv)
      · have hv : ‖x i - x j‖ = c := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hc.le]
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl hv)
    · rintro hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | hdc | rfl
      · exact ⟨0, 0, by simp⟩
      · have h01 : ‖x 0 - x 1‖ ^ 2 = c ^ 2 := by rw [hnorm]; simp
        exact ⟨0, 1, by rw [hdc, ← Real.sqrt_sq (norm_nonneg _), h01, Real.sqrt_sq hc.le]⟩
      · have h03 : ‖x 0 - x 3‖ ^ 2 = c ^ 2 * 2 := by rw [hnorm]; simp
        exact ⟨0, 3, by rw [← Real.sqrt_sq (norm_nonneg _), h03, hsqrt]⟩
  rw [hset]
  have h1s : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [Finset.card_insert_of_notMem (by simp; constructor <;> nlinarith),
    Finset.card_insert_of_notMem (by simp; nlinarith), Finset.card_singleton]

private lemma twoRBF_octahedron_matrix_eq (x : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) (hc : 0 < c)
    (hnorm : ∀ i j : Fin 6, ‖x i - x j‖ ^ 2 =
      if i = j then c ^ 2 * (0 : ℕ)
      else if (i, j) ∈ ({(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)} :
          Finset (Fin 6 × Fin 6)) then c ^ 2 * (2 : ℕ)
      else c ^ 2 * (1 : ℕ)) :
    let antipodal : Finset (Fin 6 × Fin 6) :=
      {(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)}
    let G : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun i j ↦ if i = j then 15936 else if (i, j) ∈ antipodal then 96 else 1104
    rbfGramMatrix (32 * √15) (c / √(Real.log 16)) x +
        rbfGramMatrix 24 (c / √(Real.log 4)) x = G ∧
      rbfGramMatrix (25 * √15) (c / √(Real.log 25)) x +
        rbfGramMatrix 81 (c / √(Real.log 9)) x = G := by
  intro antipodal G
  have h15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hσ₁ : (32 * √15) ^ 2 = 15360 := by rw [mul_pow, h15]; norm_num
  have hσ₂ : (25 * √15) ^ 2 = 9375 := by rw [mul_pow, h15]; norm_num
  have hentry : ∀ {k₁ k₂ σ₁ σ₂ : ℝ},
      (k₁ = 16 ∧ k₂ = 4 ∧ σ₁ = 32 * √15 ∧ σ₂ = 24) ∨
        (k₁ = 25 ∧ k₂ = 9 ∧ σ₁ = 25 * √15 ∧ σ₂ = 81) →
      rbfGramMatrix σ₁ (c / √(Real.log k₁)) x +
        rbfGramMatrix σ₂ (c / √(Real.log k₂)) x = G := by
    intro k₁ k₂ σ₁ σ₂ hparam
    ext i j
    simp only [Matrix.add_apply, rbfGramMatrix_apply, G, Matrix.of_apply]
    have hm : ∃ m : ℕ, ‖x i - x j‖ ^ 2 = c ^ 2 * (m : ℝ) ∧
        ((m = 0 ∧ i = j) ∨ (m = 2 ∧ i ≠ j ∧ (i, j) ∈ antipodal) ∨
          (m = 1 ∧ i ≠ j ∧ (i, j) ∉ antipodal)) := by
      have hnij := hnorm i j
      split_ifs at hnij with hij hant
      · exact ⟨0, hnij, Or.inl ⟨rfl, hij⟩⟩
      · exact ⟨2, hnij, Or.inr (Or.inl ⟨rfl, hij, hant⟩)⟩
      · exact ⟨1, hnij, Or.inr (Or.inr ⟨rfl, hij, hant⟩)⟩
    obtain ⟨m, hnij, hm_case⟩ := hm
    rcases hparam with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [rbfKernel_div_sqrt_log hc (by norm_num) (x i) (x j) m hnij,
        rbfKernel_div_sqrt_log hc (by norm_num) (x i) (x j) m hnij, hσ₁]
      rcases hm_case with ⟨rfl, hij⟩ | ⟨rfl, hij, hant⟩ | ⟨rfl, hij, hant⟩
      · simp [hij]; norm_num
      · simp [hij, hant]; norm_num
      · simp [hij, hant]; norm_num
    · rw [rbfKernel_div_sqrt_log hc (by norm_num) (x i) (x j) m hnij,
        rbfKernel_div_sqrt_log hc (by norm_num) (x i) (x j) m hnij, hσ₂]
      rcases hm_case with ⟨rfl, hij⟩ | ⟨rfl, hij, hant⟩ | ⟨rfl, hij, hant⟩
      · simp [hij]; norm_num
      · simp [hij, hant]; norm_num
      · simp [hij, hant]; norm_num
  exact ⟨hentry (Or.inl ⟨rfl, rfl, rfl, rfl⟩), hentry (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- Errata Item 2 (Section 4.2 literal counterexample): using the literal coordinates
`octahedronPoints` and literal lengthscales `1/√(log 4), 1/√(log 16)` and `1/√(log 9), 1/√(log 25)`,
the ordering conditions `l₁₁ < l₁₂` and `l₂₁ < l₂₂` fail and the `(0, 1)` entries of the two
summed Gram matrices are `159 / 64 ≠ 128 / 125`. -/
theorem counterexample_sec4_2_literal :
    let l₁₁ : ℝ := 1 / √(Real.log 4)
    let l₁₂ : ℝ := 1 / √(Real.log 16)
    let l₂₁ : ℝ := 1 / √(Real.log 9)
    let l₂₂ : ℝ := 1 / √(Real.log 25)
    l₁₂ < l₁₁ ∧ l₂₂ < l₂₁ ∧
      (rbfGramMatrix 24 l₁₁ octahedronPoints +
        rbfGramMatrix (32 * √15) l₁₂ octahedronPoints) 0 1 = 159 / 64 ∧
      (rbfGramMatrix 81 l₂₁ octahedronPoints +
        rbfGramMatrix (25 * √15) l₂₂ octahedronPoints) 0 1 = 128 / 125 ∧
      (rbfGramMatrix 24 l₁₁ octahedronPoints +
        rbfGramMatrix (32 * √15) l₁₂ octahedronPoints) 0 1 ≠
      (rbfGramMatrix 81 l₂₁ octahedronPoints +
        rbfGramMatrix (25 * √15) l₂₂ octahedronPoints) 0 1 := by
  intro l₁₁ l₁₂ l₂₁ l₂₂
  have h01 : ‖octahedronPoints 0 - octahedronPoints 1‖ ^ 2 = (1 : ℝ) ^ 2 * (4 : ℕ) := by
    rw [octahedronPoints_norm_sq]; norm_num
  have h15 : (√15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hG₁ : (rbfGramMatrix 24 l₁₁ octahedronPoints +
      rbfGramMatrix (32 * √15) l₁₂ octahedronPoints) 0 1 = 159 / 64 := by
    simp only [Matrix.add_apply, rbfGramMatrix_apply]
    rw [rbfKernel_div_sqrt_log one_pos (by norm_num) _ _ 4 h01,
      rbfKernel_div_sqrt_log one_pos (by norm_num) _ _ 4 h01, mul_pow, h15]
    norm_num
  have hG₂ : (rbfGramMatrix 81 l₂₁ octahedronPoints +
      rbfGramMatrix (25 * √15) l₂₂ octahedronPoints) 0 1 = 128 / 125 := by
    simp only [Matrix.add_apply, rbfGramMatrix_apply]
    rw [rbfKernel_div_sqrt_log one_pos (by norm_num) _ _ 4 h01,
      rbfKernel_div_sqrt_log one_pos (by norm_num) _ _ 4 h01, mul_pow, h15]
    norm_num
  refine ⟨div_sqrt_log_lt_div_sqrt_log one_pos (by norm_num) (by norm_num),
    div_sqrt_log_lt_div_sqrt_log one_pos (by norm_num) (by norm_num), hG₁, hG₂, ?_⟩
  rw [hG₁, hG₂]; norm_num

/-- Errata Item 2 / Section 4.2 repaired (half-scaled coordinates): with `halfOctahedronPoints`,
`|distanceFinset halfOctahedronPoints| = 3`, sorted lengthscales `l₁₁ < l₁₂` and `l₂₁ < l₂₂`,
both parameter pairs produce the exact `6 × 6` Gram matrix from Section 4.2. -/
theorem example_sec4_2_repaired_halfScale :
    let l₁₁ : ℝ := 1 / √(Real.log 16)
    let l₁₂ : ℝ := 1 / √(Real.log 4)
    let l₂₁ : ℝ := 1 / √(Real.log 25)
    let l₂₂ : ℝ := 1 / √(Real.log 9)
    let antipodal : Finset (Fin 6 × Fin 6) :=
      {(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)}
    let G : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun i j ↦ if i = j then 15936 else if (i, j) ∈ antipodal then 96 else 1104
    (distanceFinset halfOctahedronPoints).card = 3 ∧
      0 < l₁₁ ∧ l₁₁ < l₁₂ ∧ 0 < l₂₁ ∧ l₂₁ < l₂₂ ∧
      rbfGramMatrix (32 * √15) l₁₁ halfOctahedronPoints +
        rbfGramMatrix 24 l₁₂ halfOctahedronPoints = G ∧
      rbfGramMatrix (25 * √15) l₂₁ halfOctahedronPoints +
        rbfGramMatrix 81 l₂₂ halfOctahedronPoints = G := by
  intro l₁₁ l₁₂ l₂₁ l₂₂ antipodal G
  have hcard := distanceFinset_card_three_octahedron (x := halfOctahedronPoints) one_pos
    fun i j ↦ by rw [halfOctahedronPoints_norm_sq]; split_ifs <;> norm_num
  have hmat := twoRBF_octahedron_matrix_eq halfOctahedronPoints 1 one_pos fun i j ↦ by
    rw [halfOctahedronPoints_norm_sq]; split_ifs <;> norm_num
  exact ⟨hcard, div_pos one_pos (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))),
    div_sqrt_log_lt_div_sqrt_log one_pos (by norm_num) (by norm_num),
    div_pos one_pos (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))),
    div_sqrt_log_lt_div_sqrt_log one_pos (by norm_num) (by norm_num), hmat.1, hmat.2⟩

/-- Errata Item 2 / Section 4.2 repaired (doubled lengthscales): with `octahedronPoints` and
doubled sorted lengthscales `2 / √(log k)`, `|distanceFinset octahedronPoints| = 3` and both
parameter pairs produce the exact `6 × 6` Gram matrix from Section 4.2. -/
theorem example_sec4_2_repaired_doubledLengthscales :
    let l₁₁ : ℝ := 2 / √(Real.log 16)
    let l₁₂ : ℝ := 2 / √(Real.log 4)
    let l₂₁ : ℝ := 2 / √(Real.log 25)
    let l₂₂ : ℝ := 2 / √(Real.log 9)
    let antipodal : Finset (Fin 6 × Fin 6) :=
      {(0, 3), (3, 0), (1, 2), (2, 1), (4, 5), (5, 4)}
    let G : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun i j ↦ if i = j then 15936 else if (i, j) ∈ antipodal then 96 else 1104
    (distanceFinset octahedronPoints).card = 3 ∧
      0 < l₁₁ ∧ l₁₁ < l₁₂ ∧ 0 < l₂₁ ∧ l₂₁ < l₂₂ ∧
      rbfGramMatrix (32 * √15) l₁₁ octahedronPoints +
        rbfGramMatrix 24 l₁₂ octahedronPoints = G ∧
      rbfGramMatrix (25 * √15) l₂₁ octahedronPoints +
        rbfGramMatrix 81 l₂₂ octahedronPoints = G := by
  intro l₁₁ l₁₂ l₂₁ l₂₂ antipodal G
  have hcard := distanceFinset_card_three_octahedron (x := octahedronPoints)
    (by norm_num : (0 : ℝ) < 2) fun i j ↦ by rw [octahedronPoints_norm_sq]; split_ifs <;> norm_num
  have hmat := twoRBF_octahedron_matrix_eq octahedronPoints 2 (by norm_num) fun i j ↦ by
    rw [octahedronPoints_norm_sq]; split_ifs <;> norm_num
  exact ⟨hcard, div_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))),
    div_sqrt_log_lt_div_sqrt_log (by norm_num) (by norm_num) (by norm_num),
    div_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos (by norm_num))),
    div_sqrt_log_lt_div_sqrt_log (by norm_num) (by norm_num) (by norm_num), hmat.1, hmat.2⟩

/-! ### Errata Item 1: Counterexamples to Lemma 3.1, Lemma 3.5, and Theorem 1 -/

/-- Errata Item 1a: if `0 ∈ ℕ` is permitted for `α / p ∈ ℕ`, then `x = ![0, 1]` with `p = 4`
satisfies `0 ∈ distanceSet x` (`0 = 0 * 4`) and `1 ∈ distanceSet x` (`∀ k : ℕ, 1 ≠ k * 4`), yet
no `m > 0, q > 0` gives either 4-element subset of `distanceSet x`. -/
theorem counterexample_lemma1_zero_in_nat :
    let x : Fin 2 → ℝ := ![0, 1]
    (0 : ℝ) ∈ distanceSet x ∧ (∃ k : ℕ, (0 : ℝ) = k * 4) ∧
      (1 : ℝ) ∈ distanceSet x ∧ (∀ k : ℕ, (1 : ℝ) ≠ k * 4) ∧
      ¬ ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧
        ({0, (m : ℝ) * 4, q, (m : ℝ) * 4 + q} ⊆ distanceSet x ∨
          {0, q, (m : ℝ) * 4 - q, (m : ℝ) * 4} ⊆ distanceSet x) := by
  intro x
  refine ⟨⟨0, 0, by norm_num [x]⟩, ⟨0, by norm_num⟩, ⟨1, 0, by norm_num [x]⟩, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => norm_num at hk
    | succ k => push_cast at hk; linarith [show (0 : ℝ) ≤ k by positivity]
  · rintro ⟨m, q, hm, _, hsub⟩
    have hmp : (m : ℝ) * 4 ∈ distanceSet x := by rcases hsub with h | h <;> exact h (by simp)
    rw [show x = ![0, 1] from rfl, distanceSet_zero_one] at hmp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmp
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases hmp with h0 | h1 <;> linarith

/-- Errata Item 1b: if `0` is excluded from `ℕ` for `α / p` without requiring `β / p ∉ ℤ`, then
`x = ![0, 1]` with `p = 1` satisfies `1 = 1 * 1 ∈ distanceSet x` and `0 ≠ k * 1` for all `k > 0`,
yet no `q > 0` in `distanceSet x` satisfies `∀ k > 0, q ≠ k * 1`. -/
theorem counterexample_lemma1_zero_not_in_nat :
    let x : Fin 2 → ℝ := ![0, 1]
    (1 : ℝ) ∈ distanceSet x ∧ (∃ k : ℕ, 0 < k ∧ (1 : ℝ) = k * 1) ∧
      (0 : ℝ) ∈ distanceSet x ∧ (∀ k : ℕ, 0 < k → (0 : ℝ) ≠ k * 1) ∧
      ¬ ∃ (m : ℕ) (q : ℝ), 0 < m ∧ 0 < q ∧ (∀ k : ℕ, 0 < k → q ≠ k * 1) ∧
        ({0, (m : ℝ) * 1, q, (m : ℝ) * 1 + q} ⊆ distanceSet x ∨
          {0, q, (m : ℝ) * 1 - q, (m : ℝ) * 1} ⊆ distanceSet x) := by
  intro x
  refine ⟨⟨1, 0, by norm_num [x]⟩, ⟨1, one_pos, by norm_num⟩, ⟨0, 0, by norm_num [x]⟩, ?_, ?_⟩
  · intro k hk h0
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · rintro ⟨m, q, _, hq, hq_ne, hsub⟩
    have hmem : q ∈ distanceSet x := by rcases hsub with h | h <;> exact h (by simp)
    rw [show x = ![0, 1] from rfl, distanceSet_zero_one] at hmem
    rcases hmem with rfl | rfl
    · linarith
    · exact hq_ne 1 one_pos (by norm_num)

/-- Errata Item 1c: Theorem 1 fails when `|X| = 3`, even with `α = 2 > 0` (`2/2 ∈ ℤ_{>0}`) and
`β = 1` (`1/2 ∉ ℤ`). On `x = ![0, 1, 2]` with `p = 2`, distinct positive parameters produce
identical summed Gram matrices. -/
theorem counterexample_thm1_three_distances :
    let x : Fin 3 → ℝ := ![0, 1, 2]
    let σ₁ : ℝ := 1
    let l₁ : ℝ := 1 / √(Real.log 2)
    let τ₁ : ℝ := 1
    let s₁ : ℝ := √(2 / Real.log 2)
    let σ₂ : ℝ := 9 * √3 / 16
    let l₂ : ℝ := 1 / √(Real.log 3)
    let τ₂ : ℝ := √269 / 16
    let s₂ : ℝ := √(2 / Real.log (269 / 175))
    distanceSet x = {0, 1, 2} ∧
      (2 : ℝ) ∈ distanceSet x ∧ (0 < (2 : ℝ) ∧ ∃ k : ℕ, 0 < k ∧ (2 : ℝ) = k * 2) ∧
      (1 : ℝ) ∈ distanceSet x ∧ (∀ k : ℕ, (1 : ℝ) ≠ k * 2) ∧
      0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧
      0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
      l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
      rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ 2 x =
        rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ 2 x := by
  intro x σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂
  have hset : distanceSet x = {0, 1, 2} := by
    ext d; rw [distanceSet_real_iff]; constructor
    · rintro ⟨i, j, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num [x]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 0, by norm_num [x]⟩
      · exact ⟨1, 0, by norm_num [x]⟩
      · exact ⟨2, 0, by norm_num [x]⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogr : 0 < Real.log (269 / 175) := Real.log_pos (by norm_num)
  have hlne : l₁ ≠ l₂ := (div_sqrt_log_lt_div_sqrt_log one_pos one_lt_two (by norm_num)).ne'
  have hsne : s₁ ≠ s₂ := by
    intro hs
    have hsq : 2 / Real.log 2 = 2 / Real.log (269 / 175) := by
      have := congrArg (fun t ↦ t ^ 2) hs; dsimp [s₁, s₂] at this
      rwa [Real.sq_sqrt (div_pos (by norm_num) hlog2).le,
        Real.sq_sqrt (div_pos (by norm_num) hlogr).le] at this
    have hlogeq : Real.log 2 = Real.log (269 / 175) := by
      have := congrArg (fun t ↦ 2 / t) hsq; field_simp [hlog2.ne', hlogr.ne'] at this; exact this
    have := congrArg Real.exp hlogeq
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at this; norm_num at this
  have hs1sq : s₁ ^ 2 = 2 / Real.log 2 := Real.sq_sqrt (div_pos (by norm_num) hlog2).le
  have hs2sq : s₂ ^ 2 = 2 / Real.log (269 / 175) := Real.sq_sqrt (div_pos (by norm_num) hlogr).le
  have hσ2sq : σ₂ ^ 2 = 243 / 256 := by
    dsimp [σ₂]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hτ2sq : τ₂ ^ 2 = 269 / 256 := by
    dsimp [τ₂]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdist : ∀ d : ℕ, d < 3 → ∀ u v : ℝ, |u - v| = d →
      rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ 2 u v =
        rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ 2 u v := by
    intro d hd u v huv
    have hsq : ‖u - v‖ ^ 2 = (1 : ℝ) ^ 2 * (d ^ 2 : ℕ) := by
      rw [Real.norm_eq_abs, huv]; push_cast; ring
    have hrbf1 : rbfKernel σ₁ l₁ u v = (2 ^ (d ^ 2))⁻¹ := by
      rw [rbfKernel_div_sqrt_log one_pos one_lt_two u v (d ^ 2) hsq]; simp [σ₁]
    have hrbf2 : rbfKernel σ₂ l₂ u v = (243 / 256) * (3 ^ (d ^ 2))⁻¹ := by
      rw [rbfKernel_div_sqrt_log one_pos (by norm_num) u v (d ^ 2) hsq, hσ2sq]
    have hsin := sin_sq_pi_div_eq_of_abs (p := 2) huv
    have hodd : Real.sin (Real.pi * (u - v) / 2) ^ 2 = 1 →
        periodicKernel τ₁ s₁ 2 u v = 1 / 2 ∧ periodicKernel τ₂ s₂ 2 u v = 175 / 256 := by
      intro hsin_one
      refine ⟨?_, ?_⟩
      · rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 1 / 2) ?_]
        · simp [τ₁]
        · rw [hsin_one, hs1sq, one_div (2 : ℝ), Real.log_inv]; field_simp [hlog2.ne']
      · rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < 175 / 269) ?_, hτ2sq]
        · norm_num
        · rw [hsin_one, hs2sq, show (175 / 269 : ℝ) = (269 / 175)⁻¹ by norm_num, Real.log_inv]
          field_simp [hlogr.ne']
    interval_cases d
    · have hsin0 : Real.sin (Real.pi * (u - v) / 2) ^ 2 = 0 := by simpa using hsin
      rw [hrbf1, hrbf2, periodicKernel_apply, periodicKernel_apply, hsin0]
      simp [τ₁, hτ2sq]; norm_num
    · have hsin1 : Real.sin (Real.pi * (u - v) / 2) ^ 2 = 1 := by rw [hsin]; simp
      obtain ⟨hp1, hp2⟩ := hodd hsin1
      rw [hrbf1, hrbf2, hp1, hp2]; norm_num
    · have hsin2 : Real.sin (Real.pi * (u - v) / 2) ^ 2 = 0 := by
        rw [hsin, show Real.pi * ((2 : ℕ) : ℝ) / 2 = Real.pi by push_cast; ring, Real.sin_pi]
        norm_num
      rw [hrbf1, hrbf2, periodicKernel_apply, periodicKernel_apply, hsin2]
      simp [τ₁, hτ2sq]; norm_num
  refine ⟨hset, ⟨2, 0, by norm_num [x]⟩, ⟨by norm_num, ⟨1, one_pos, by norm_num⟩⟩,
    ⟨1, 0, by norm_num [x]⟩, ?_, one_pos, div_pos one_pos (Real.sqrt_pos.mpr hlog2), one_pos,
    Real.sqrt_pos.mpr (div_pos (by norm_num) hlog2), by positivity,
    div_pos one_pos (Real.sqrt_pos.mpr hlog3), by positivity,
    Real.sqrt_pos.mpr (div_pos (by norm_num) hlogr), hlne, hsne,
    gramMatrix_eq_iota le_rfl hdist (fun i ↦ by fin_cases i <;> norm_num [x])⟩
  intro k hk
  cases k with
  | zero => norm_num at hk
  | succ k => push_cast at hk; linarith [show (0 : ℝ) ≤ k by positivity]

private lemma sec4_four_dist_witness :
    ∃ σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ : ℝ,
      0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧ 0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
      l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
      ∀ d : ℕ, d < 4 → ∀ u v : ℝ, |u - v| = d →
        rbfKernel σ₁ l₁ u v + periodicKernel τ₁ s₁ 3 u v =
          rbfKernel σ₂ l₂ u v + periodicKernel τ₂ s₂ 3 u v := by
  let g : ℝ → ℝ := fun t ↦ t / (1 + t ^ 3 + t ^ 6)
  have hgcont : ContinuousOn g (Set.Icc (3 / 4) 1) := by
    refine ContinuousOn.div continuousOn_id (by fun_prop) fun t ht ↦ ?_
    have : 0 ≤ t := by linarith [ht.1]
    positivity
  obtain ⟨t₂, ⟨ht₂l, ht₂u⟩, hgt₂⟩ := intermediate_value_Ioo' (by norm_num : (3 / 4 : ℝ) ≤ 1)
    hgcont (show (32 / 73 : ℝ) ∈ Set.Ioo (g 1) (g (3 / 4)) from
      ⟨by norm_num [g], by norm_num [g]⟩)
  let t₁ : ℝ := 1 / 2
  have ht₁_pos : 0 < t₁ := by norm_num [t₁]
  have ht₁_lt1 : t₁ < 1 := by norm_num [t₁]
  have ht₂_pos : 0 < t₂ := by linarith
  have hden2 : 0 < 1 + t₂ ^ 3 + t₂ ^ 6 := by positivity
  have ht_id : (1 - t₂ ^ 9) * (t₁ ^ 4 - t₁) = (1 - t₁ ^ 9) * (t₂ ^ 4 - t₂) := by
    have hpoly : t₂ / (1 + t₂ ^ 3 + t₂ ^ 6) = t₁ / (1 + t₁ ^ 3 + t₁ ^ 6) := by
      dsimp [g] at hgt₂; rw [hgt₂]; norm_num [t₁]
    have hmul : (1 + t₁ ^ 3 + t₁ ^ 6) * t₂ = (1 + t₂ ^ 3 + t₂ ^ 6) * t₁ := by
      have hden1 : (1 + t₁ ^ 3 + t₁ ^ 6 : ℝ) ≠ 0 := by norm_num [t₁]
      field_simp [hden2.ne', hden1] at hpoly; linarith
    have hfac1 : 1 - t₁ ^ 9 = (1 - t₁ ^ 3) * (1 + t₁ ^ 3 + t₁ ^ 6) := by ring
    have hfac2 : 1 - t₂ ^ 9 = (1 - t₂ ^ 3) * (1 + t₂ ^ 3 + t₂ ^ 6) := by ring
    rw [hfac1, hfac2]
    calc
      (1 - t₂ ^ 3) * (1 + t₂ ^ 3 + t₂ ^ 6) * (t₁ ^ 4 - t₁)
          = -((1 - t₂ ^ 3) * (1 - t₁ ^ 3) * ((1 + t₂ ^ 3 + t₂ ^ 6) * t₁)) := by ring
      _ = -((1 - t₂ ^ 3) * (1 - t₁ ^ 3) * ((1 + t₁ ^ 3 + t₁ ^ 6) * t₂)) := by rw [hmul]
      _ = (1 - t₁ ^ 3) * (1 + t₁ ^ 3 + t₁ ^ 6) * (t₂ ^ 4 - t₂) := by ring
  have ht₂9_lt1 : t₂ ^ 9 < 1 := pow_lt_one₀ ht₂_pos.le ht₂u (by norm_num)
  have ht₂_gt : t₁ < t₂ := by dsimp [t₁]; linarith
  have ht₂9_gt : t₁ ^ 9 < t₂ ^ 9 := pow_lt_pow_left₀ ht₂_gt ht₁_pos.le (by norm_num)
  let B₁ : ℝ := 2 + t₂ ^ 9 - t₁ ^ 9
  let r₁ : ℝ := (1 + (1 - t₁ ^ 9) * t₂ - (1 - t₂ ^ 9) * t₁) / B₁
  let r₂ : ℝ := 1 / 2
  have hB₁_gt2 : 2 < B₁ := by dsimp [B₁]; linarith
  have hB₁_r₁ : B₁ * r₁ = 1 + (1 - t₁ ^ 9) * t₂ - (1 - t₂ ^ 9) * t₁ := by
    dsimp [r₁]; field_simp [hB₁_gt2.ne']
  have hnum_gt : (1 / 2 : ℝ) < B₁ * r₁ := by
    rw [hB₁_r₁]
    have h1 : (1 - t₂ ^ 9) * t₁ < 1 / 2 := by
      have : 0 < t₂ ^ 9 := pow_pos ht₂_pos 9; nlinarith
    have h2 : 0 < (1 - t₁ ^ 9) * t₂ := by norm_num [t₁]; linarith
    linarith
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by linarith)
  have hdiff_r : B₁ * r₁ < B₁ := by
    rw [hB₁_r₁]
    have ht19 : t₁ ^ 9 = 1 / 512 := by norm_num [t₁]
    have ht29_pos : 0 < t₂ ^ 9 := pow_pos ht₂_pos 9
    dsimp [B₁]; rw [ht19]; linarith [show t₁ = 1 / 2 from rfl]
  have hr₁_lt1 : r₁ < 1 := lt_of_mul_lt_mul_left (by linarith : B₁ * r₁ < B₁ * 1) (by linarith)
  have hr₁_gt_half : (1 / 2 : ℝ) < r₁ := by
    have hhalf : B₁ * (1 / 2) < B₁ * r₁ := by
      rw [hB₁_r₁]; have ht19 : t₁ ^ 9 = 1 / 512 := by norm_num [t₁]
      dsimp [B₁]; rw [ht19, show t₁ = 1 / 2 from rfl]; linarith
    exact lt_of_mul_lt_mul_left hhalf (by linarith)
  let σ₁ : ℝ := √(1 - t₂ ^ 9); let l₁ : ℝ := 1 / √(-Real.log t₁)
  let τ₁ : ℝ := √B₁; let s₁ : ℝ := √(3 / (2 * (-Real.log r₁)))
  let σ₂ : ℝ := √(1 - t₁ ^ 9); let l₂ : ℝ := 1 / √(-Real.log t₂)
  let τ₂ : ℝ := √2; let s₂ : ℝ := √(3 / (2 * (-Real.log r₂)))
  have hlogr1 : 0 < -Real.log r₁ := neg_pos.mpr (Real.log_neg hr₁_pos hr₁_lt1)
  have hlogr2 : 0 < -Real.log r₂ := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hlne : l₁ ≠ l₂ := by
    intro hl
    have h1 := exp_neg_sq_div_inv_sqrt_neg_log ht₁_pos ht₁_lt1 1
    have h2 := exp_neg_sq_div_inv_sqrt_neg_log ht₂_pos ht₂u 1
    change 1 / √(-Real.log t₁) = 1 / √(-Real.log t₂) at hl
    rw [hl, h2] at h1; simp only [one_pow, pow_one] at h1; linarith
  have hsne : s₁ ≠ s₂ := by
    intro hs
    have hsq : 3 / (2 * (-Real.log r₁)) = 3 / (2 * (-Real.log r₂)) := by
      have := congrArg (fun t ↦ t ^ 2) hs; dsimp [s₁, s₂] at this
      rwa [Real.sq_sqrt (div_pos (by norm_num) (by linarith)).le,
        Real.sq_sqrt (div_pos (by norm_num) (by linarith)).le] at this
    have hlogeq : Real.log r₁ = Real.log r₂ := by
      have := congrArg (fun t ↦ 3 / (2 * t)) hsq
      field_simp [hlogr1.ne', hlogr2.ne'] at this; linarith
    have := congrArg Real.exp hlogeq
    rw [Real.exp_log hr₁_pos, Real.exp_log (by norm_num)] at this
    dsimp [r₂] at this; linarith
  refine ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, Real.sqrt_pos.mpr (by linarith),
    div_pos one_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg ht₁_pos ht₁_lt1))),
    Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith)),
    Real.sqrt_pos.mpr (by norm_num [t₁]),
    div_pos one_pos (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg ht₂_pos ht₂u))),
    Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith)),
    hlne, hsne, ?_⟩
  have hσ1sq : σ₁ ^ 2 = 1 - t₂ ^ 9 := Real.sq_sqrt (by linarith)
  have hσ2sq : σ₂ ^ 2 = 1 - t₁ ^ 9 := Real.sq_sqrt (by norm_num [t₁])
  have hτ1sq : τ₁ ^ 2 = B₁ := Real.sq_sqrt (by linarith)
  have hτ2sq : τ₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1sq : s₁ ^ 2 = 3 / (2 * (-Real.log r₁)) :=
    Real.sq_sqrt (div_pos (by norm_num) (by linarith)).le
  have hs2sq : s₂ ^ 2 = 3 / (2 * (-Real.log r₂)) :=
    Real.sq_sqrt (div_pos (by norm_num) (by linarith)).le
  intro d hd u v huv
  have hsq : (u - v) ^ 2 = (d : ℝ) ^ 2 := by rw [← sq_abs, huv]
  have hrbf1 : rbfKernel σ₁ l₁ u v = (1 - t₂ ^ 9) * t₁ ^ (d ^ 2) := by
    rw [rbfKernel_real_apply, hσ1sq, hsq]
    exact congrArg ((1 - t₂ ^ 9) * ·) (exp_neg_sq_div_inv_sqrt_neg_log ht₁_pos ht₁_lt1 d)
  have hrbf2 : rbfKernel σ₂ l₂ u v = (1 - t₁ ^ 9) * t₂ ^ (d ^ 2) := by
    rw [rbfKernel_real_apply, hσ2sq, hsq]
    exact congrArg ((1 - t₁ ^ 9) * ·) (exp_neg_sq_div_inv_sqrt_neg_log ht₂_pos ht₂u d)
  have hsin := sin_sq_pi_div_eq_of_abs (p := 3) huv
  have hmid : Real.sin (Real.pi * (u - v) / 3) ^ 2 = 3 / 4 →
      periodicKernel τ₁ s₁ 3 u v = B₁ * r₁ ∧ periodicKernel τ₂ s₂ 3 u v = 2 * r₂ := by
    intro hsin_mid
    refine ⟨?_, ?_⟩
    · rw [periodicKernel_eq_mul_of_log hr₁_pos ?_, hτ1sq]
      rw [hsin_mid, hs1sq]; field_simp [hlogr1.ne']; ring
    · rw [periodicKernel_eq_mul_of_log (by norm_num : (0 : ℝ) < r₂) ?_, hτ2sq]
      rw [hsin_mid, hs2sq]; field_simp [hlogr2.ne']; ring
  interval_cases d
  · have hsin0 : Real.sin (Real.pi * (u - v) / 3) ^ 2 = 0 := by simpa using hsin
    rw [hrbf1, hrbf2, periodicKernel_apply, periodicKernel_apply, hsin0]
    simp [hτ1sq, hτ2sq, B₁]; ring
  · have hsin1 : Real.sin (Real.pi * (u - v) / 3) ^ 2 = 3 / 4 := by
      rw [hsin, show ((1 : ℕ) : ℝ) = 1 from Nat.cast_one, mul_one, Real.sin_pi_div_three,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    obtain ⟨hp1, hp2⟩ := hmid hsin1
    rw [hrbf1, hrbf2, hp1, hp2, hB₁_r₁]; simp only [one_pow, pow_one]; dsimp [r₂]; ring
  · have hsin2 : Real.sin (Real.pi * (u - v) / 3) ^ 2 = 3 / 4 := by
      rw [hsin, show Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.sin_pi_sub, Real.sin_pi_div_three, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    obtain ⟨hp1, hp2⟩ := hmid hsin2
    rw [hrbf1, hrbf2, hp1, hp2, hB₁_r₁, show (2 ^ 2 : ℕ) = 4 by norm_num]
    dsimp [r₂]
    calc
      (1 - t₂ ^ 9) * t₁ ^ 4 + (1 + (1 - t₁ ^ 9) * t₂ - (1 - t₂ ^ 9) * t₁)
          = (1 - t₂ ^ 9) * (t₁ ^ 4 - t₁) + (1 - t₁ ^ 9) * t₂ + 1 := by ring
      _ = (1 - t₁ ^ 9) * (t₂ ^ 4 - t₂) + (1 - t₁ ^ 9) * t₂ + 1 := by rw [ht_id]
      _ = (1 - t₁ ^ 9) * t₂ ^ 4 + 2 * (1 / 2) := by ring
  · have hsin3 : Real.sin (Real.pi * (u - v) / 3) ^ 2 = 0 := by
      rw [hsin, show Real.pi * ((3 : ℕ) : ℝ) / 3 = Real.pi by push_cast; ring, Real.sin_pi]
      norm_num
    rw [hrbf1, hrbf2, periodicKernel_apply, periodicKernel_apply, hsin3]
    simp [hτ1sq, hτ2sq, B₁]; ring

/-- Errata Item 1d: Counterexample to both Lemma 3.5 (the `{0, q, mp - q, mp}` branch) and
Theorem 1 even when `|X| = 4`. On `x = ![0, 1, 3]` with `p = 3`, `distanceSet x = {0, 1, 2, 3}`,
yet distinct positive parameters produce identical summed Gram matrices AND linearly dependent
feature vectors `v(0), v(1), v(2), v(3)`. -/
theorem counterexample_lemma5_and_thm1_four_distances :
    let x : Fin 3 → ℝ := ![0, 1, 3]
    distanceSet x = {0, 1, 2, 3} ∧ (distanceFinset x).card = 4 ∧
      (3 : ℝ) ∈ distanceSet x ∧ (0 < (3 : ℝ) ∧ ∃ k : ℕ, 0 < k ∧ (3 : ℝ) = k * 3) ∧
      (1 : ℝ) ∈ distanceSet x ∧ (∀ k : ℕ, (1 : ℝ) ≠ k * 3) ∧
      ∃ σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ : ℝ,
        0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧
        0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
        l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
        rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ 3 x =
          rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ 3 x ∧
        let v : ℝ → Fin 4 → ℝ := fun u ↦
          ![Real.exp (-u ^ 2 / l₁ ^ 2),
            Real.exp (-u ^ 2 / l₂ ^ 2),
            Real.exp (Real.cos (2 * Real.pi * u / 3) / s₁ ^ 2),
            Real.exp (Real.cos (2 * Real.pi * u / 3) / s₂ ^ 2)]
        ¬ LinearIndependent ℝ ![v 0, v 1, v 2, v 3] := by
  intro x
  have hset : distanceSet x = {0, 1, 2, 3} := by
    ext d; rw [distanceSet_real_iff]; constructor
    · rintro ⟨i, j, rfl⟩; fin_cases i <;> fin_cases j <;> norm_num [x]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, by norm_num [x]⟩
      · exact ⟨1, 0, by norm_num [x]⟩
      · exact ⟨2, 1, by norm_num [x]⟩
      · exact ⟨2, 0, by norm_num [x]⟩
  have hcard : (distanceFinset x).card = 4 := by
    have hfin : distanceFinset x = {0, 1, 2, 3} := by
      rw [← Finset.coe_inj, coe_distanceFinset, hset]; simp
    rw [hfin]; norm_num
  have hpair : ∀ i j : Fin 3, ∃ d : ℕ, d < 4 ∧ |x i - x j| = d := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, by norm_num, by norm_num [x]⟩
    · exact ⟨1, by norm_num, by norm_num [x]⟩
    · exact ⟨3, by norm_num, by norm_num [x]⟩
    · exact ⟨1, by norm_num, by norm_num [x]⟩
    · exact ⟨0, by norm_num, by norm_num [x]⟩
    · exact ⟨2, by norm_num, by norm_num [x]⟩
    · exact ⟨3, by norm_num, by norm_num [x]⟩
    · exact ⟨2, by norm_num, by norm_num [x]⟩
    · exact ⟨0, by norm_num, by norm_num [x]⟩
  obtain ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂,
    hlne, hsne, hdist⟩ := sec4_four_dist_witness
  refine ⟨hset, hcard, ⟨2, 0, by norm_num [x]⟩, ⟨by norm_num, ⟨1, one_pos, by norm_num⟩⟩,
    ⟨1, 0, by norm_num [x]⟩, ?_, σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂,
    hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂, hlne, hsne, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => norm_num at hk
    | succ k => push_cast at hk; linarith [show (0 : ℝ) ≤ k by positivity]
  · ext i j
    simp only [Matrix.add_apply, rbfGramMatrix_apply, periodicGramMatrix_apply]
    obtain ⟨d, hd_lt, hd_eq⟩ := hpair i j
    exact hdist d hd_lt (x i) (x j) hd_eq
  · intro v hli
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ ![v 0, v 1, v 2, v 3] i j
    let c : Fin 4 → ℝ :=
      ![σ₁ ^ 2, -(σ₂ ^ 2), τ₁ ^ 2 * Real.exp (-1 / s₁ ^ 2), -(τ₂ ^ 2 * Real.exp (-1 / s₂ ^ 2))]
    have hc : c ≠ 0 := by
      intro h; have h0 : c 0 = 0 := congr_fun h 0; dsimp [c] at h0
      linarith [sq_pos_of_pos hσ₁]
    have hrow : ∀ u : ℝ,
        (v u) 0 * c 0 + (v u) 1 * c 1 + (v u) 2 * c 2 + (v u) 3 * c 3 =
          (rbfKernel σ₁ l₁ 0 u + periodicKernel τ₁ s₁ 3 0 u) -
            (rbfKernel σ₂ l₂ 0 u + periodicKernel τ₂ s₂ 3 0 u) := by
      intro u
      have hp1 := periodicKernel_eq_exp_cos (τ := τ₁) (p := 3) (x := 0) (y := u) hs₁.ne'
      have hp2 := periodicKernel_eq_exp_cos (τ := τ₂) (p := 3) (x := 0) (y := u) hs₂.ne'
      have hcos : Real.cos (2 * Real.pi * (0 - u) / 3) = Real.cos (2 * Real.pi * u / 3) := by
        rw [show 2 * Real.pi * (0 - u) / 3 = -(2 * Real.pi * u / 3) by ring, Real.cos_neg]
      rw [hcos] at hp1 hp2
      rw [rbfKernel_real_apply, rbfKernel_real_apply, hp1, hp2]
      dsimp [c, v]; rw [show (0 - u) ^ 2 = u ^ 2 by ring]; ring
    have hMc : Matrix.mulVec M c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, M, Matrix.of_apply]
      fin_cases i
      · have h0 := hdist 0 (by norm_num) 0 0 (by norm_num)
        change (v 0) 0 * c 0 + (v 0) 1 * c 1 + (v 0) 2 * c 2 + (v 0) 3 * c 3 = 0
        linarith [hrow 0]
      · have h1 := hdist 1 (by norm_num) 0 1 (by norm_num)
        change (v 1) 0 * c 0 + (v 1) 1 * c 1 + (v 1) 2 * c 2 + (v 1) 3 * c 3 = 0
        linarith [hrow 1]
      · have h2 := hdist 2 (by norm_num) 0 2 (by norm_num)
        change (v 2) 0 * c 0 + (v 2) 1 * c 1 + (v 2) 2 * c 2 + (v 2) 3 * c 3 = 0
        linarith [hrow 2]
      · have h3 := hdist 3 (by norm_num) 0 3 (by norm_num)
        change (v 3) 0 * c 0 + (v 3) 1 * c 1 + (v 3) 2 * c 2 + (v 3) 3 * c 3 = 0
        linarith [hrow 3]
    have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, hMc⟩
    obtain ⟨d, hd0, hdM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hsum : ∑ i : Fin 4, d i • ![v 0, v 1, v 2, v 3] i = 0 := by
      ext j; simpa [Matrix.vecMul, dotProduct, smul_eq_mul, M] using congr_fun hdM j
    exact hd0 (funext ((Fintype.linearIndependent_iff.mp hli) d hsum))

/-- Counterexample companion to `counterexample_lemma5_and_thm1_four_distances` on the
4-point design `x = ![0, 1, 2, 3]` with `p = 3`, which also has `distanceSet x = {0, 1, 2, 3}`. -/
theorem counterexample_thm1_four_points_four_distances :
    let x : Fin 4 → ℝ := ![0, 1, 2, 3]
    ∃ σ₁ l₁ τ₁ s₁ σ₂ l₂ τ₂ s₂ : ℝ,
      0 < σ₁ ∧ 0 < l₁ ∧ 0 < τ₁ ∧ 0 < s₁ ∧
      0 < σ₂ ∧ 0 < l₂ ∧ 0 < τ₂ ∧ 0 < s₂ ∧
      l₁ ≠ l₂ ∧ s₁ ≠ s₂ ∧
      rbfGramMatrix σ₁ l₁ x + periodicGramMatrix τ₁ s₁ 3 x =
        rbfGramMatrix σ₂ l₂ x + periodicGramMatrix τ₂ s₂ 3 x := by
  intro x
  obtain ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂,
    hlne, hsne, hdist⟩ := sec4_four_dist_witness
  exact ⟨σ₁, l₁, τ₁, s₁, σ₂, l₂, τ₂, s₂, hσ₁, hl₁, hτ₁, hs₁, hσ₂, hl₂, hτ₂, hs₂, hlne, hsne,
    gramMatrix_eq_iota le_rfl hdist (fun i ↦ by fin_cases i <;> norm_num [x])⟩

end Papers.arxiv_2108_04715
