module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior
public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Chebyshev Smallest-Root Bump Polynomials, Quotients, and Growth Base Bounds

Shared univariate Chebyshev smallest-root bump infrastructure underlying the Min Knapsack and Set
Cover sum-of-squares upper bounds:

1. **Scaled smallest Chebyshev root (`scaledSmallestRoot`)**:
   `r_0 = n * (1 + chebyshevSmallestRoot d)`, its strict positivity `scaledSmallestRoot_pos`,
   upper bound `≤ n`, characterization `isLeast_roots_scaledChebyshev` as the least real root of
   `T_d(x / n - 1)`, and quadratic upper bound `scaledSmallestRoot_le` (`≤ π^2 n / (4 d^2)`).
2. **Chebyshev bump polynomial (`chebyshevBumpArg`, `chebyshevBumpPoly`)**:
   `α * T_d((x - 1 + r_0) / n - 1)^m`, evaluation, degree bound `≤ d * m`, univariate SOS
   membership `isUniBoundedSOS_chebyshevBumpPoly` of half-degree `d * (m / 2)` for `0 ≤ α` and
   `Even m`, and vanishing at `x = 1` for `1 ≤ m`.
3. **Exterior monotonicity, strict convexity, and quotient by `X - 1` (`chebyshevBumpQuotient`)**:
   strict antitonicity and strict convexity of `chebyshevBumpPoly` on `(-∞, 1]`, exact division
   `(X - 1) * chebyshevBumpQuotient = chebyshevBumpPoly`, vanishing at `1` for `2 ≤ m`, negativity,
   strict monotonicity, and strict derivative positivity `0 < q'(x)` on `(-∞, 1)`.
4. **Pointwise envelope and growth at `0`**: Markov-slope upper bounds
   `chebyshevBumpPoly_le_min_Icc_add_one` on `[1, n + 1]` and `chebyshevBumpPoly_le_min` on
   `[1, n]`, exterior lower bound `chebyshevBumpPoly_eval_zero_ge` at `0` when `π / 2 * √n < d`,
   and the `m = 0` counterexample `erratum_chebyshevBumpPoly_m_eq_zero`.
5. **Growth base bounds**: `eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le` (`3 √n ≤ d`) and the
   integer-floor refinement `eight_le_one_add_sqrt_pow_floor` (`d = ⌊3 √n⌋`).

## Main declarations

- `Papers.arxiv_2107_04100.scaledSmallestRoot`,
  `Papers.arxiv_2107_04100.scaledSmallestRoot_pos`,
  `Papers.arxiv_2107_04100.scaledSmallestRoot_le_nat`,
  `Papers.arxiv_2107_04100.isLeast_roots_scaledChebyshev`,
  `Papers.arxiv_2107_04100.scaledSmallestRoot_le`.
- `Papers.arxiv_2107_04100.chebyshevBumpArg`, `Papers.arxiv_2107_04100.chebyshevBumpPoly`,
  `Papers.arxiv_2107_04100.natDegree_chebyshevBumpPoly_le`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_chebyshevBumpPoly`,
  `Papers.arxiv_2107_04100.eval_one_chebyshevBumpPoly`.
- `Papers.arxiv_2107_04100.strictAntiOn_eval_chebyshevBumpPoly`,
  `Papers.arxiv_2107_04100.strictConvexOn_eval_chebyshevBumpPoly`,
  `Papers.arxiv_2107_04100.chebyshevBumpQuotient`,
  `Papers.arxiv_2107_04100.chebyshevBumpPoly_eq_X_sub_one_mul_quotient`,
  `Papers.arxiv_2107_04100.eval_chebyshevBumpQuotient_eq_div`,
  `Papers.arxiv_2107_04100.eval_one_chebyshevBumpQuotient`,
  `Papers.arxiv_2107_04100.eval_chebyshevBumpQuotient_neg`,
  `Papers.arxiv_2107_04100.strictMonoOn_eval_chebyshevBumpQuotient`,
  `Papers.arxiv_2107_04100.derivative_eval_chebyshevBumpQuotient_pos`.
- `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min_Icc_add_one`,
  `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min`,
  `Papers.arxiv_2107_04100.chebyshevBumpPoly_eval_zero_ge`,
  `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min_and_eval_zero_ge`,
  `Papers.arxiv_2107_04100.erratum_chebyshevBumpPoly_m_eq_zero`.
- `Papers.arxiv_2107_04100.eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le`,
  `Papers.arxiv_2107_04100.eight_le_one_add_sqrt_pow_floor`.

## Source correspondence

Corresponds to `arxiv.tex`, Section 4 (lines 750–807) and Section 5
(lines 926–947):
- Definition of `\tilde{s}_{\alpha, d, m}` and smallest root `r_0` (`arxiv.tex` lines 750–762):
  `scaledSmallestRoot`, `isLeast_roots_scaledChebyshev`, `scaledSmallestRoot_le`,
  `chebyshevBumpArg`, `chebyshevBumpPoly`.
- ``: `chebyshevBumpPoly_le_min_Icc_add_one`,
  `chebyshevBumpPoly_le_min`, `chebyshevBumpPoly_eval_zero_ge`,
  `chebyshevBumpPoly_le_min_and_eval_zero_ge`.
- `` growth base step (`arxiv.tex` lines 793–797, 936–943):
  `eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le`, `eight_le_one_add_sqrt_pow_floor`,
  `strictAntiOn_eval_chebyshevBumpPoly`, `chebyshevBumpQuotient`,
  `strictMonoOn_eval_chebyshevBumpQuotient`, `derivative_eval_chebyshevBumpQuotient_pos`.

## Formalization Notes

1. **Missing `1 ≤ m` (`m ≠ 0`) hypothesis in `` Part 1
   (`arxiv.tex`, lines 750–768)**:
   - *Issue*: The definition of `\tilde{s}_{\alpha, d, m}` requires `m` to be an even natural
     number without excluding `m = 0`. At `m = 0`, `\tilde{s}_{\alpha, d, 0}(x) = \alpha` is
     constant, so at `x = 1` it evaluates to `\alpha > 0` whereas
     `\min\{\alpha d^2 (x - 1) / n, \alpha\} = 0`.
   - *Counterexample*: `Papers.arxiv_2107_04100.erratum_chebyshevBumpPoly_m_eq_zero` proves that
     for `\alpha = 1`, `n = 4`, `d = 4 > (\pi / 2) \sqrt{4}`, and even `m = 0`,
     `(chebyshevBumpPoly 1 4 4 0).eval 1 = 1` violates the `[1, 4]` upper bound
     `\min\{1 \cdot 4^2 (x - 1) / 4, 1\}` at `x = 1`.
   - *Repair*: `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min` and
     `Papers.arxiv_2107_04100.chebyshevBumpPoly_le_min_and_eval_zero_ge` include the sharp
     positivity
     guard `1 ≤ m`.
-/

@[expose] public section

open Polynomial Polynomial.Chebyshev Optimization.SumOfSquares
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Scaled Smallest Chebyshev Root -/

section ScaledSmallestRoot

/-- The smallest real root `n * (1 + chebyshevSmallestRoot d)` of the affinely rescaled Chebyshev
polynomial `T_d(x / n - 1)` for `1 ≤ n` and `1 ≤ d`. -/
noncomputable def scaledSmallestRoot (n d : ℕ) : ℝ :=
  (n : ℝ) * (1 + chebyshevSmallestRoot d)

lemma scaledSmallestRoot_def (n d : ℕ) :
    scaledSmallestRoot n d = (n : ℝ) * (1 + chebyshevSmallestRoot d) :=
  rfl

@[simp, grind =]
lemma scaledSmallestRoot_zero_left (d : ℕ) : scaledSmallestRoot 0 d = 0 := by
  simp [scaledSmallestRoot_def]

@[simp, grind =]
lemma scaledSmallestRoot_zero_right (n : ℕ) : scaledSmallestRoot n 0 = n := by
  simp [scaledSmallestRoot_def]

@[simp, grind =]
lemma scaledSmallestRoot_one_right (n : ℕ) : scaledSmallestRoot n 1 = n := by
  simp [scaledSmallestRoot_def]

/-- For `1 ≤ n` and `1 ≤ d`, `0 < scaledSmallestRoot n d`. -/
theorem scaledSmallestRoot_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 < scaledSmallestRoot n d := by
  rw [scaledSmallestRoot_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : -1 < chebyshevSmallestRoot d := neg_one_lt_chebyshevSmallestRoot hd
  exact mul_pos hn_pos (by linarith)

/-- For `1 ≤ d`, `scaledSmallestRoot n d ≤ n`. -/
theorem scaledSmallestRoot_le_nat {n d : ℕ} (hd : 1 ≤ d) :
    scaledSmallestRoot n d ≤ n := by
  rw [scaledSmallestRoot_def]
  have hr : chebyshevSmallestRoot d ≤ 0 := chebyshevSmallestRoot_nonpos hd
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- For `1 ≤ n` and `1 ≤ d`, `scaledSmallestRoot n d` is a root of `T_d((1 / n) * X - 1)`. -/
theorem isRoot_scaledChebyshev {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ((T ℝ d).comp (C (1 / (n : ℝ)) * X - 1)).IsRoot (scaledSmallestRoot n d) := by
  rw [Polynomial.IsRoot, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    scaledSmallestRoot_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 1 / (n : ℝ) * ((n : ℝ) * (1 + chebyshevSmallestRoot d)) - 1 =
      chebyshevSmallestRoot d := by
    field_simp [hn0]; ring
  rw [harg]
  exact isRoot_chebyshevSmallestRoot hd

/-- For `1 ≤ n` and `1 ≤ d`, `scaledSmallestRoot n d` is the least real root of
`T_d((1 / n) * X - 1)`. -/
theorem isLeast_roots_scaledChebyshev {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsLeast {x : ℝ | ((T ℝ d).comp (C (1 / (n : ℝ)) * X - 1)).IsRoot x}
      (scaledSmallestRoot n d) := by
  refine ⟨isRoot_scaledChebyshev hn hd, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, eval_comp, eval_sub, eval_mul, eval_C, eval_X,
    eval_one] at hx
  have hle : chebyshevSmallestRoot d ≤ 1 / (n : ℝ) * x - 1 :=
    (isLeast_roots_T_real hd).2 hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [scaledSmallestRoot_def]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + chebyshevSmallestRoot d ≤ 1 / n * x)
    hn_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul

/-- For `1 ≤ d`, `scaledSmallestRoot n d ≤ π^2 * n / (4 * d^2)`. -/
theorem scaledSmallestRoot_le {n d : ℕ} (hd : 1 ≤ d) :
    scaledSmallestRoot n d ≤ Real.pi ^ 2 * (n : ℝ) / (4 * (d : ℝ) ^ 2) := by
  rw [scaledSmallestRoot_def]
  have hr : 1 + chebyshevSmallestRoot d ≤ Real.pi ^ 2 / (4 * (d : ℝ) ^ 2) := by
    linarith [chebyshevSmallestRoot_le hd]
  have hmul := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)
  calc
    (n : ℝ) * (1 + chebyshevSmallestRoot d)
        ≤ (n : ℝ) * (Real.pi ^ 2 / (4 * (d : ℝ) ^ 2)) := hmul
    _ = Real.pi ^ 2 * (n : ℝ) / (4 * (d : ℝ) ^ 2) := by ring

end ScaledSmallestRoot

/-! ### 2. Chebyshev Bump Argument and Polynomial -/

section BumpPoly

/-- The affine argument `(1 / n) * (X - 1 + scaledSmallestRoot n d) - 1` mapping `x = 1` to
`chebyshevSmallestRoot d`. -/
noncomputable def chebyshevBumpArg (n d : ℕ) : ℝ[X] :=
  C (1 / (n : ℝ)) * (X - 1 + C (scaledSmallestRoot n d)) - 1

lemma chebyshevBumpArg_def (n d : ℕ) :
    chebyshevBumpArg n d = C (1 / (n : ℝ)) * (X - 1 + C (scaledSmallestRoot n d)) - 1 :=
  rfl

@[simp, grind =]
lemma eval_chebyshevBumpArg (n d : ℕ) (x : ℝ) :
    (chebyshevBumpArg n d).eval x = 1 / (n : ℝ) * (x - 1 + scaledSmallestRoot n d) - 1 := by
  simp [chebyshevBumpArg_def]

/-- For `1 ≤ n`, evaluating `chebyshevBumpArg n d` at `x` simplifies to
`(x - 1) / n + chebyshevSmallestRoot d`. -/
theorem eval_chebyshevBumpArg_eq_add_smallestRoot {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (x : ℝ) :
    (chebyshevBumpArg n d).eval x = (x - 1) / (n : ℝ) + chebyshevSmallestRoot d := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eval_chebyshevBumpArg, scaledSmallestRoot_def]
  field_simp [hn0]; ring

/-- `chebyshevBumpArg n d` has degree at most `1`. -/
theorem natDegree_chebyshevBumpArg_le (n d : ℕ) :
    (chebyshevBumpArg n d).natDegree ≤ 1 := by
  rw [chebyshevBumpArg_def]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_sub_le _ _).trans (by simp)

/-- The Chebyshev smallest-root bump polynomial `α * T_d(chebyshevBumpArg n d)^m`. -/
noncomputable def chebyshevBumpPoly (α : ℝ) (n d m : ℕ) : ℝ[X] :=
  C α * ((T ℝ d).comp (chebyshevBumpArg n d)) ^ m

lemma chebyshevBumpPoly_def (α : ℝ) (n d m : ℕ) :
    chebyshevBumpPoly α n d m = C α * ((T ℝ d).comp (chebyshevBumpArg n d)) ^ m :=
  rfl

@[simp, grind =]
lemma eval_chebyshevBumpPoly (α : ℝ) (n d m : ℕ) (x : ℝ) :
    (chebyshevBumpPoly α n d m).eval x =
      α * (T ℝ d).eval (1 / (n : ℝ) * (x - 1 + scaledSmallestRoot n d) - 1) ^ m := by
  simp [chebyshevBumpPoly_def, eval_comp]

/-- For `1 ≤ n`, evaluating `chebyshevBumpPoly α n d m` at `x` equals
`α * T_d((x - 1) / n + chebyshevSmallestRoot d)^m`. -/
theorem eval_chebyshevBumpPoly_eq_add_smallestRoot (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (d m : ℕ)
    (x : ℝ) :
    (chebyshevBumpPoly α n d m).eval x =
      α * (T ℝ d).eval ((x - 1) / (n : ℝ) + chebyshevSmallestRoot d) ^ m := by
  rw [chebyshevBumpPoly_def, eval_mul, eval_C, eval_pow, eval_comp,
    eval_chebyshevBumpArg_eq_add_smallestRoot hn]

/-- `chebyshevBumpPoly α n d m` has degree at most `d * m`. -/
theorem natDegree_chebyshevBumpPoly_le (α : ℝ) (n d m : ℕ) :
    (chebyshevBumpPoly α n d m).natDegree ≤ d * m := by
  rw [chebyshevBumpPoly_def]
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have hcomp : ((T ℝ d).comp (chebyshevBumpArg n d)).natDegree ≤ d := by
    calc
      ((T ℝ d).comp (chebyshevBumpArg n d)).natDegree
          ≤ (T ℝ d).natDegree * (chebyshevBumpArg n d).natDegree := natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul (by simp [natDegree_T]) (natDegree_chebyshevBumpArg_le n d)
      _ = d := mul_one d
  exact (Nat.mul_le_mul_left m hcomp).trans_eq (mul_comm m d)

/-- When `0 ≤ α` and `Even m`, `chebyshevBumpPoly α n d m` is a univariate sum of squares of
half-degree at most `d * (m / 2)`. -/
theorem isUniBoundedSOS_chebyshevBumpPoly {α : ℝ} (hα : 0 ≤ α) (n d : ℕ) {m : ℕ}
    (hme : Even m) :
    IsUniBoundedSOS (d * (m / 2)) (chebyshevBumpPoly α n d m) := by
  rcases hme with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv, chebyshevBumpPoly_def, ← smul_eq_C_mul, ← two_mul, mul_comm 2 k, pow_mul]
  refine (IsUniBoundedSOS.sq ?_).smul_of_nonneg hα
  refine natDegree_pow_le.trans ?_
  have hcomp : ((T ℝ d).comp (chebyshevBumpArg n d)).natDegree ≤ d :=
    natDegree_comp_le.trans ((Nat.mul_le_mul (by simp [natDegree_T])
      (natDegree_chebyshevBumpArg_le n d)).trans_eq (mul_one d))
  exact (Nat.mul_le_mul_left k hcomp).trans_eq (mul_comm k d)

/-- For `1 ≤ n`, `1 ≤ d`, and `1 ≤ m`, `chebyshevBumpPoly α n d m` vanishes at `x = 1`. -/
theorem eval_one_chebyshevBumpPoly (α : ℝ) {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (chebyshevBumpPoly α n d m).eval 1 = 0 := by
  rw [eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m 1, sub_self, zero_div, zero_add,
    isRoot_chebyshevSmallestRoot hd, zero_pow (by omega), mul_zero]

end BumpPoly

/-! ### 3. Monotonicity, Strict Convexity, and Polynomial Quotient by `X - 1` -/

section MonotonicityConvexityAndQuotient

/-- For `0 < α`, `1 ≤ n`, `1 ≤ d`, `2 ≤ m`, and `Even m`, `chebyshevBumpPoly α n d m` is strictly
antitone on `(-∞, 1]`. -/
theorem strictAntiOn_eval_chebyshevBumpPoly {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m) :
    StrictAntiOn (fun x ↦ (chebyshevBumpPoly α n d m).eval x) (Set.Iic 1) := by
  intro x hx y hy hxy
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℝ → ℝ := fun z ↦ (z - 1) / (n : ℝ) + chebyshevSmallestRoot d
  have hux : u x ∈ Set.Iic (chebyshevSmallestRoot d) := by
    have hdx : (x - 1) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Set.mem_Iic.mp hx)) hn_pos.le
    exact Set.mem_Iic.mpr (by dsimp [u]; linarith)
  have huy : u y ∈ Set.Iic (chebyshevSmallestRoot d) := by
    have hdy : (y - 1) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Set.mem_Iic.mp hy)) hn_pos.le
    exact Set.mem_Iic.mpr (by dsimp [u]; linarith)
  have huxy : u x < u y := by
    dsimp [u]
    linarith [div_lt_div_of_pos_right (sub_lt_sub_right hxy 1) hn_pos]
  have hsq : (T ℝ d).eval (u y) ^ 2 < (T ℝ d).eval (u x) ^ 2 :=
    strictAntiOn_eval_T_sq_Iic_smallestRoot hd hux huy huxy
  rcases hme with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by omega
  have hpow : ((T ℝ d).eval (u y) ^ 2) ^ k < ((T ℝ d).eval (u x) ^ 2) ^ k :=
    pow_lt_pow_left₀ hsq (sq_nonneg _) hk0
  dsimp only
  rw [eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d (k + k) x,
    eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d (k + k) y, ← two_mul, pow_mul, pow_mul]
  exact mul_lt_mul_of_pos_left hpow hα

/-- For `0 < α`, `1 ≤ n`, `1 ≤ d`, `2 ≤ m`, and `Even m`, `chebyshevBumpPoly α n d m` is strictly
convex on `(-∞, 1]`. -/
theorem strictConvexOn_eval_chebyshevBumpPoly {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m) :
    StrictConvexOn ℝ (Set.Iic 1) (fun x ↦ (chebyshevBumpPoly α n d m).eval x) := by
  refine ⟨convex_Iic 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℝ → ℝ := fun z ↦ (z - 1) / (n : ℝ) + chebyshevSmallestRoot d
  have hux : u x ∈ Set.Iic (chebyshevSmallestRoot d) := by
    have hdx : (x - 1) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Set.mem_Iic.mp hx)) hn_pos.le
    exact Set.mem_Iic.mpr (by dsimp [u]; linarith)
  have huy : u y ∈ Set.Iic (chebyshevSmallestRoot d) := by
    have hdy : (y - 1) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Set.mem_Iic.mp hy)) hn_pos.le
    exact Set.mem_Iic.mpr (by dsimp [u]; linarith)
  have huxy : u x ≠ u y := fun heq ↦ hxy <| by
    dsimp [u] at heq
    have hdiv : (x - 1) / (n : ℝ) = (y - 1) / (n : ℝ) := by linarith
    have hsub : x - 1 = y - 1 := (div_left_inj₀ hn_pos.ne').mp hdiv
    linarith
  have haff : u (a * x + b * y) = a * u x + b * u y := by
    dsimp [u]
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have h1 : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linear_combination hab
    rw [h1, add_div]
    linear_combination -chebyshevSmallestRoot d * hab +
      a * (by ring : (x - 1) / (n : ℝ) = (x - 1) / n)
  have hsc := (strictConvexOn_eval_T_pow_Iic_smallestRoot hd hm hme).2 hux huy huxy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  rw [eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m (a * x + b * y),
    eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m x,
    eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m y]
  change α * (T ℝ d).eval (u (a * x + b * y)) ^ m <
    a * (α * (T ℝ d).eval (u x) ^ m) + b * (α * (T ℝ d).eval (u y) ^ m)
  rw [haff]
  have hmul := mul_lt_mul_of_pos_left hsc hα
  linarith

/-- Polynomial quotient of `chebyshevBumpPoly α n d m` by the monic linear factor `X - 1`. -/
noncomputable def chebyshevBumpQuotient (α : ℝ) (n d m : ℕ) : ℝ[X] :=
  chebyshevBumpPoly α n d m /ₘ (X - 1)

lemma chebyshevBumpQuotient_def (α : ℝ) (n d m : ℕ) :
    chebyshevBumpQuotient α n d m = chebyshevBumpPoly α n d m /ₘ (X - 1) :=
  rfl

@[simp, grind =]
lemma chebyshevBumpQuotient_zero_left (n d m : ℕ) :
    chebyshevBumpQuotient 0 n d m = 0 := by
  simp [chebyshevBumpQuotient_def, chebyshevBumpPoly_def]

/-- Exact polynomial factorization
`chebyshevBumpPoly α n d m = (X - 1) * chebyshevBumpQuotient α n d m` for `1 ≤ n`, `1 ≤ d`, and
`1 ≤ m`. -/
theorem chebyshevBumpPoly_eq_X_sub_one_mul_quotient (α : ℝ) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) :
    chebyshevBumpPoly α n d m = (X - 1) * chebyshevBumpQuotient α n d m := by
  have hmonic : (X - (1 : ℝ[X])).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hdvd : X - 1 ∣ chebyshevBumpPoly α n d m := by
    simpa using dvd_iff_isRoot.mpr (eval_one_chebyshevBumpPoly α hn hd hm)
  have hmod : chebyshevBumpPoly α n d m %ₘ (X - 1) = 0 :=
    (modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
  have hdiv := modByMonic_add_div (chebyshevBumpPoly α n d m) (X - 1)
  rw [hmod, zero_add, ← chebyshevBumpQuotient_def] at hdiv
  exact hdiv.symm

/-- For `1 ≤ n`, `1 ≤ d`, `1 ≤ m`, and `x ≠ 1`, evaluating `chebyshevBumpQuotient α n d m` at `x`
equals `(chebyshevBumpPoly α n d m).eval x / (x - 1)`. -/
theorem eval_chebyshevBumpQuotient_eq_div (α : ℝ) {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 1) :
    (chebyshevBumpQuotient α n d m).eval x = (chebyshevBumpPoly α n d m).eval x / (x - 1) := by
  have hfac := congrArg (eval x) (chebyshevBumpPoly_eq_X_sub_one_mul_quotient α hn hd hm)
  rw [eval_mul, eval_sub, eval_X, eval_one] at hfac
  exact (eq_div_iff (sub_ne_zero.mpr hx)).mpr (by linarith)

/-- For `1 ≤ n`, `1 ≤ d`, and `2 ≤ m`, `chebyshevBumpQuotient α n d m` vanishes at `x = 1`. -/
theorem eval_one_chebyshevBumpQuotient (α : ℝ) {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : 2 ≤ m) :
    (chebyshevBumpQuotient α n d m).eval 1 = 0 := by
  let g : ℝ[X] := (T ℝ d).comp (chebyshevBumpArg n d)
  have hg1 : g.IsRoot 1 := by
    rw [Polynomial.IsRoot, eval_comp, eval_chebyshevBumpArg_eq_add_smallestRoot hn d 1,
      sub_self, zero_div, zero_add]
    exact isRoot_chebyshevSmallestRoot hd
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hg1
  have hr' : g = (X - 1) * r := by simpa using hr
  have hpoly : (X - 1) * chebyshevBumpQuotient α n d m =
      (X - 1) * (C α * (X - 1) ^ (m - 1) * r ^ m) := by
    rw [← chebyshevBumpPoly_eq_X_sub_one_mul_quotient α hn hd (by omega),
      chebyshevBumpPoly_def, show (T ℝ d).comp (chebyshevBumpArg n d) = g from rfl, hr', mul_pow]
    have hpow : (X - (1 : ℝ[X])) ^ m = (X - 1) * (X - 1) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow]; ring
  have hne : (X - (1 : ℝ[X])) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have hq : chebyshevBumpQuotient α n d m = C α * (X - 1) ^ (m - 1) * r ^ m :=
    mul_left_cancel₀ hne hpoly
  rw [hq, eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
    zero_pow (by omega), mul_zero, zero_mul]

/-- For `0 < α`, `1 ≤ n`, `1 ≤ d`, `2 ≤ m`, `Even m`, and `x < 1`,
`(chebyshevBumpQuotient α n d m).eval x < 0`. -/
theorem eval_chebyshevBumpQuotient_neg {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m) {x : ℝ} (hx : x < 1) :
    (chebyshevBumpQuotient α n d m).eval x < 0 := by
  rw [eval_chebyshevBumpQuotient_eq_div α hn hd (by omega) hx.ne,
    eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m x]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg : (x - 1) / (n : ℝ) + chebyshevSmallestRoot d < chebyshevSmallestRoot d := by
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hx) hn_pos]
  have hsq_pos : 0 < (T ℝ d).eval ((x - 1) / (n : ℝ) + chebyshevSmallestRoot d) ^ 2 :=
    eval_T_sq_pos_of_lt_smallestRoot hd harg
  rcases hme with ⟨k, rfl⟩
  have hpow_pos : 0 < (T ℝ d).eval ((x - 1) / (n : ℝ) + chebyshevSmallestRoot d) ^ (k + k) := by
    rw [← two_mul, pow_mul]
    exact pow_pos hsq_pos k
  exact div_neg_of_pos_of_neg (mul_pos hα hpow_pos) (sub_neg.mpr hx)

/-- For `0 < α`, `1 ≤ n`, `1 ≤ d`, `2 ≤ m`, and `Even m`, `chebyshevBumpQuotient α n d m` is
strictly increasing on `(-∞, 1)`. -/
theorem strictMonoOn_eval_chebyshevBumpQuotient {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m) :
    StrictMonoOn (fun x ↦ (chebyshevBumpQuotient α n d m).eval x) (Set.Iio 1) := by
  intro x hx y hy hxy
  have hconv := strictConvexOn_eval_chebyshevBumpPoly hα hn hd hm hme
  have hsec := StrictConvexOn.secant_strict_mono hconv (Set.mem_Iic.mpr le_rfl)
    (Set.mem_Iic.mpr (Set.mem_Iio.mp hx).le) (Set.mem_Iic.mpr (Set.mem_Iio.mp hy).le)
    (Set.mem_Iio.mp hx).ne (Set.mem_Iio.mp hy).ne hxy
  rw [eval_one_chebyshevBumpPoly α hn hd (by omega), sub_zero, sub_zero,
    ← eval_chebyshevBumpQuotient_eq_div α hn hd (by omega) (Set.mem_Iio.mp hx).ne,
    ← eval_chebyshevBumpQuotient_eq_div α hn hd (by omega) (Set.mem_Iio.mp hy).ne] at hsec
  exact hsec

/-- For `0 < α`, `1 ≤ n`, `1 ≤ d`, `2 ≤ m`, `Even m`, and `x < 1`, the derivative of
`chebyshevBumpQuotient α n d m` is strictly positive at `x`. -/
theorem derivative_eval_chebyshevBumpQuotient_pos {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 2 ≤ m) (hme : Even m) {x : ℝ} (hx : x < 1) :
    0 < (chebyshevBumpQuotient α n d m).derivative.eval x := by
  let p : ℝ[X] := chebyshevBumpPoly α n d m
  let q : ℝ[X] := chebyshevBumpQuotient α n d m
  have hpq : p = (X - 1) * q := chebyshevBumpPoly_eq_X_sub_one_mul_quotient α hn hd (by omega)
  have hp'_eq : (x - 1) * q.derivative.eval x = p.derivative.eval x - q.eval x := by
    have hd_eq := congrArg (fun f : ℝ[X] ↦ f.derivative.eval x) hpq
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_one] at hd_eq
    linarith
  have hconv := strictConvexOn_eval_chebyshevBumpPoly hα hn hd hm hme
  let y : ℝ := (x + 1) / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  have hmid : p.eval y < (1 / 2 : ℝ) * p.eval x := by
    have hsc := hconv.2 (Set.mem_Iic.mpr hx.le) (Set.mem_Iic.mpr le_rfl) hx.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hsc
    rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * 1 = y by dsimp [y]; ring,
      eval_one_chebyshevBumpPoly α hn hd (by omega), mul_zero, add_zero] at hsc
    exact hsc
  have hsec_lt : (p.eval y - p.eval x) / (y - x) < q.eval x := by
    rw [show q.eval x = p.eval x / (x - 1) from
      eval_chebyshevBumpQuotient_eq_div α hn hd (by omega) hx.ne]
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hlt_div : (p.eval y - p.eval x) / (y - x) < (-(1 / 2 : ℝ) * p.eval x) / (y - x) :=
      div_lt_div_of_pos_right (by linarith) hyx
    have heq_rhs : (-(1 / 2 : ℝ) * p.eval x) / (y - x) = p.eval x / (x - 1) := by
      rw [show y - x = (1 - x) / 2 by dsimp [y]; ring]
      have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne
      have hx2 : 1 - x ≠ 0 := by linarith
      field_simp [hx1, hx2]; ring
    exact hlt_div.trans_eq heq_rhs
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show (p - C (p.eval x)).IsRoot x by simp)
  have hr_at_x : p.derivative.eval x = r.eval x := by
    have hd_r := congrArg (fun f : ℝ[X] ↦ f.derivative.eval x) hr
    simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd_r
    exact hd_r
  have hr_le : ∀ k : ℕ,
      r.eval (x + ((k : ℝ) + 2)⁻¹ * (y - x)) ≤ (p.eval y - p.eval x) / (y - x) := fun k ↦ by
    let θ : ℝ := ((k : ℝ) + 2)⁻¹
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt : θ < 1 := by
      dsimp [θ]
      exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    let t : ℝ := x + θ * (y - x)
    have htx : 0 < t - x := by
      rw [show t - x = θ * (y - x) by dsimp [t]; ring]
      exact mul_pos hθ_pos (sub_pos.mpr hxy)
    have hcv := hconv.convexOn.2 (Set.mem_Iic.mpr hx.le) (Set.mem_Iic.mpr hy1.le)
      (sub_pos.mpr hθ_lt).le hθ_pos.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul] at hcv
    rw [show (1 - θ) * x + θ * y = t by dsimp [t]; ring] at hcv
    have hpt : p.eval t - p.eval x = (t - x) * r.eval t := by
      have hev := congrArg (eval t) hr
      simpa [eval_sub, eval_mul] using hev
    have hineq : (t - x) * r.eval t ≤ θ * (p.eval y - p.eval x) := by linarith
    have hdiv_le : r.eval t ≤ (θ * (p.eval y - p.eval x)) / (t - x) :=
      (le_div_iff₀' htx).mpr hineq
    have hcancel : (θ * (p.eval y - p.eval x)) / (t - x) = (p.eval y - p.eval x) / (y - x) := by
      rw [show t - x = θ * (y - x) by dsimp [t]; ring]
      exact mul_div_mul_left _ _ hθ_pos.ne'
    exact hdiv_le.trans_eq hcancel
  have htend : Filter.Tendsto (fun k : ℕ ↦ x + ((k : ℝ) + 2)⁻¹ * (y - x))
      Filter.atTop (nhds x) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      convert h1.comp (Filter.tendsto_add_atTop_nat 1) using 1
      ext k; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]; ring
    simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
  have hp'_le : p.derivative.eval x ≤ (p.eval y - p.eval x) / (y - x) := by
    rw [hr_at_x]
    exact le_of_tendsto ((Polynomial.differentiable r).continuous.continuousAt.tendsto.comp htend)
      (Filter.Eventually.of_forall hr_le)
  have hprod_neg : (x - 1) * q.derivative.eval x < 0 := by linarith
  exact pos_of_mul_neg_right hprod_neg (sub_neg.mpr hx).le

end MonotonicityConvexityAndQuotient

/-! ### 4. Pointwise Envelope on `[1, n]`, Growth at `0`, and `m = 0` Erratum Witness -/

section EnvelopeAndZeroBound

/-- Markov-slope and unit-amplitude upper bound on `[1, n + 1]`: for `0 ≤ α`, `1 ≤ n`, `1 ≤ d`,
`1 ≤ m`, and `x ∈ [1, n + 1]`,
`(chebyshevBumpPoly α n d m).eval x ≤ min (α * d^2 / n * (x - 1)) α`. -/
theorem chebyshevBumpPoly_le_min_Icc_add_one {α : ℝ} (hα : 0 ≤ α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) ((n : ℝ) + 1)) :
    (chebyshevBumpPoly α n d m).eval x ≤
      min (α * (d : ℝ) ^ 2 / (n : ℝ) * (x - 1)) α := by
  rw [eval_chebyshevBumpPoly_eq_add_smallestRoot α hn d m x]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let u : ℝ := (x - 1) / (n : ℝ) + chebyshevSmallestRoot d
  have hu_Icc : u ∈ Set.Icc (chebyshevSmallestRoot d) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [u]; linarith [div_nonneg (sub_nonneg.mpr hx.1) hn_pos.le]
    · dsimp [u]
      have hdiv : (x - 1) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by linarith [hx.2])
      linarith [chebyshevSmallestRoot_nonpos hd]
  have hT_le1 : |(T ℝ d).eval u| ≤ 1 := by
    rw [← Real.cos_arccos ((neg_one_lt_chebyshevSmallestRoot hd).le.trans hu_Icc.1) hu_Icc.2,
      T_real_cos]
    exact Real.abs_cos_le_one _
  have hpow_le_abs : (T ℝ d).eval u ^ m ≤ |(T ℝ d).eval u| ^ m :=
    (le_abs_self _).trans (abs_pow _ m).le
  have hslope := eval_T_pow_le_sq_mul_sub_smallestRoot hd hm hu_Icc
  have hsub_u : u - chebyshevSmallestRoot d = (x - 1) / (n : ℝ) := by dsimp [u]; ring
  rw [hsub_u] at hslope
  have hle1 : |(T ℝ d).eval u| ^ m ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) hT_le1
  refine le_min ?_ ?_
  · calc
      α * (T ℝ d).eval u ^ m ≤ α * |(T ℝ d).eval u| ^ m :=
        mul_le_mul_of_nonneg_left hpow_le_abs hα
      _ ≤ α * ((d : ℝ) ^ 2 * ((x - 1) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hslope hα
      _ = α * (d : ℝ) ^ 2 / (n : ℝ) * (x - 1) := by ring
  · calc
      α * (T ℝ d).eval u ^ m ≤ α * |(T ℝ d).eval u| ^ m :=
        mul_le_mul_of_nonneg_left hpow_le_abs hα
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hle1 hα
      _ = α := mul_one α

/-- Markov-slope and unit-amplitude upper bound on `[1, n]`: for `0 ≤ α`, `1 ≤ n`, `1 ≤ d`,
`1 ≤ m`, and `x ∈ [1, n]`,
`(chebyshevBumpPoly α n d m).eval x ≤ min (α * d^2 / n * (x - 1)) α`. -/
theorem chebyshevBumpPoly_le_min {α : ℝ} (hα : 0 ≤ α) {n d m : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) n) :
    (chebyshevBumpPoly α n d m).eval x ≤ min (α * (d : ℝ) ^ 2 / n * (x - 1)) α := by
  exact chebyshevBumpPoly_le_min_Icc_add_one hα hn hd hm ⟨hx.1, by linarith [hx.2]⟩

/-- Exterior growth lower bound at `x = 0`: for `0 ≤ α`, `1 ≤ n`, `(π / 2) * √n < d`, and `Even m`,
`(chebyshevBumpPoly α n d m).eval 0` is at least
`α * ((1 / 4) * (1 + √(2 * (1 - scaledSmallestRoot n d) / n))^d)^m`. -/
theorem chebyshevBumpPoly_eval_zero_ge {α : ℝ} (hα : 0 ≤ α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : Real.pi / 2 * Real.sqrt n < (d : ℝ)) (hme : Even m) :
    α * ((1 / 4 : ℝ) * (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) ^ d) ^ m ≤
      (chebyshevBumpPoly α n d m).eval 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hd_gt_one : (1 : ℝ) < d := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hd1 : 1 ≤ d := by
    have : 0 < d := by exact_mod_cast (zero_lt_one.trans hd_gt_one)
    omega
  have hr_lt_one : scaledSmallestRoot n d < 1 := by
    have hsq_lt : (Real.pi / 2 * Real.sqrt n) ^ 2 < (d : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hd (by positivity) two_ne_zero
    have hpi_sq : Real.pi ^ 2 * (n : ℝ) < 4 * (d : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le] at hsq_lt
      linarith
    exact (scaledSmallestRoot_le (n := n) hd1).trans_lt
      ((div_lt_one (by positivity)).mpr hpi_sq)
  let c : ℝ := 1 - scaledSmallestRoot n d
  have hc_nn : 0 ≤ c := by dsimp [c]; linarith
  have harg0 : 1 / (n : ℝ) * (0 - 1 + scaledSmallestRoot n d) - 1 = -1 - c / (n : ℝ) := by
    dsimp [c]; ring
  rw [eval_chebyshevBumpPoly, harg0]
  have hT2 := eval_T_neg_one_sub_div_sq_ge (d := d) hc_nn hn_pos
  have hev_pow : (-1 - Real.sqrt (2 * c / n)) ^ (2 * d) =
      ((1 + Real.sqrt (2 * c / n)) ^ d) ^ 2 := by
    rw [show -1 - Real.sqrt (2 * c / n) = -(1 + Real.sqrt (2 * c / n)) by ring,
      (even_two_mul d).neg_pow, pow_mul']
  rw [hev_pow] at hT2
  let B : ℝ := (1 + Real.sqrt (2 * c / n)) ^ d
  have hB_nn : 0 ≤ B := pow_nonneg (by positivity) d
  have hsq_le : ((1 / 4 : ℝ) * B) ^ 2 ≤ (T ℝ d).eval (-1 - c / n) ^ 2 := by
    calc
      ((1 / 4 : ℝ) * B) ^ 2 = (1 / 16 : ℝ) * B ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * B ^ 2 := by nlinarith [sq_nonneg B]
      _ ≤ (T ℝ d).eval (-1 - c / n) ^ 2 := hT2
  rcases hme with ⟨k, rfl⟩
  have hpow_k : (((1 / 4 : ℝ) * B) ^ 2) ^ k ≤ ((T ℝ d).eval (-1 - c / n) ^ 2) ^ k :=
    pow_le_pow_left₀ (sq_nonneg _) hsq_le k
  rw [← two_mul, pow_mul, pow_mul]
  exact mul_le_mul_of_nonneg_left hpow_k hα

/-- Combined envelope and `x = 0` growth lower bound for `chebyshevBumpPoly α n d m` when
`0 < α`, `1 ≤ n`, `(π / 2) * √n < d`, `1 ≤ m`, and `Even m`. -/
theorem chebyshevBumpPoly_le_min_and_eval_zero_ge {α : ℝ} (hα : 0 < α) {n d m : ℕ} (hn : 1 ≤ n)
    (hd : Real.pi / 2 * Real.sqrt n < (d : ℝ)) (hm : 1 ≤ m) (hme : Even m) :
    (∀ x ∈ Set.Icc (1 : ℝ) n,
      (chebyshevBumpPoly α n d m).eval x ≤ min (α * (d : ℝ) ^ 2 / n * (x - 1)) α) ∧
    α * ((1 / 4 : ℝ) * (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) ^ d) ^ m ≤
      (chebyshevBumpPoly α n d m).eval 0 := by
  have hsqrt_ge : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hd1 : 1 ≤ d := by
    have hgt : (1 : ℝ) < d := by nlinarith [Real.pi_gt_three]
    have : 0 < d := by exact_mod_cast (zero_lt_one.trans hgt)
    omega
  exact ⟨fun x hx ↦ chebyshevBumpPoly_le_min hα.le hn hd1 hm hx,
    chebyshevBumpPoly_eval_zero_ge hα.le hn hd hme⟩

/-- Counterexample showing `1 ≤ m` is necessary in `chebyshevBumpPoly_le_min`: at `α = 1`, `n = 4`,
`d = 4` (satisfying `π / 2 * √4 < 4`), and even `m = 0`, `(chebyshevBumpPoly 1 4 4 0).eval 1 = 1`
violates the `[1, 4]` upper bound `min (1 * 4^2 / 4 * (x - 1)) 1` at `x = 1`. -/
theorem erratum_chebyshevBumpPoly_m_eq_zero :
    Real.pi / 2 * Real.sqrt (4 : ℝ) < (4 : ℝ) ∧
      (chebyshevBumpPoly 1 4 4 0).eval 1 = 1 ∧
      ¬ ∀ x ∈ Set.Icc (1 : ℝ) 4,
        (chebyshevBumpPoly 1 4 4 0).eval x ≤ min (1 * (4 : ℝ) ^ 2 / 4 * (x - 1)) 1 := by
  have hd : Real.pi / 2 * Real.sqrt (4 : ℝ) < (4 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.pi_lt_four]
  have hev : (chebyshevBumpPoly 1 4 4 0).eval 1 = 1 := by simp
  refine ⟨hd, hev, fun h ↦ ?_⟩
  have h1 := h 1 ⟨le_rfl, by norm_num⟩
  rw [hev] at h1
  norm_num at h1

end EnvelopeAndZeroBound

/-! ### 5. Growth Base Bounds (`d ≥ 3 √n` and `d = ⌊3 √n⌋`) -/

section GrowthBaseBounds

private lemma exp_div_mul_log_le_one_add {u b : ℝ} (hb1 : 1 < b) (hu0 : 0 ≤ u)
    (hub : u ≤ b - 1) :
    Real.exp ((u / (b - 1)) * Real.log b) ≤ 1 + u := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  have hθ0 : 0 ≤ u / (b - 1) := div_nonneg hu0 hbm1.le
  have hθ1 : 0 ≤ 1 - u / (b - 1) := sub_nonneg.mpr ((div_le_one hbm1).mpr hub)
  have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log b))
    hθ1 hθ0 (sub_add_cancel 1 (u / (b - 1)))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log hb0] at hcv
  have hrhs : 1 - u / (b - 1) + u / (b - 1) * b = 1 + u := by
    field_simp [hbm1.ne']; ring
  rwa [hrhs] at hcv

/-- When `1 ≤ n` and `3 * √n ≤ d`, the growth base `(1 + √(2 * (1 - scaledSmallestRoot n d) / n))^d`
is at least `8`. -/
theorem eight_le_one_add_sqrt_pow_of_three_mul_sqrt_le {n d : ℕ} (hn : 1 ≤ n)
    (hd : 3 * Real.sqrt n ≤ (d : ℝ)) :
    (8 : ℝ) ≤ (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) ^ d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ge : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hd1 : 1 ≤ d := by
    have : (3 : ℝ) ≤ d := by linarith
    have : 0 < d := by exact_mod_cast (by linarith : (0 : ℝ) < d)
    omega
  have hr_le_half : scaledSmallestRoot n d ≤ 1 / 2 := by
    have hd_sq : 9 * (n : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hd 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
    have hpi_sq : Real.pi ^ 2 < 16 := by
      have h4 := pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le two_ne_zero
      norm_num at h4; exact h4
    refine (scaledSmallestRoot_le (n := n) hd1).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let u : ℝ := 1 / Real.sqrt n
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_le1 : u ≤ 1 := by
    dsimp [u]; exact div_le_one_of_le₀ hsqrt_ge (by positivity)
  have hrad_ge : u ≤ Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n) := by
    have hdiv : 1 / (n : ℝ) ≤ 2 * (1 - scaledSmallestRoot n d) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    calc
      u = Real.sqrt (1 / (n : ℝ)) := by
        dsimp [u]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n) := Real.sqrt_le_sqrt hdiv
  have hexp_le : Real.exp (u * Real.log 2) ≤ 1 + u := by
    have h := exp_div_mul_log_le_one_add (u := u) (b := 2) (by norm_num) hu_pos.le (by linarith)
    have harg : u / ((2 : ℝ) - 1) = u := by ring
    rwa [harg] at h
  have hdu : 3 ≤ (d : ℝ) * u := by
    rw [show (d : ℝ) * u = (d : ℝ) / Real.sqrt n by dsimp [u]; ring]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)).mpr hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    _ = (Real.exp (Real.log 2)) ^ (3 : ℕ) := by rw [Real.exp_log (by norm_num)]
    _ = Real.exp (3 * Real.log 2) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (((d : ℝ) * u) * Real.log 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdu hlog2_pos.le)
    _ = (Real.exp (u * Real.log 2)) ^ d := by rw [← Real.exp_nat_mul, mul_assoc]
    _ ≤ (1 + u) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le d
    _ ≤ (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d

private lemma floor_three_mul_sqrt_eq {n d : ℕ} (h1 : d ^ 2 ≤ 9 * n)
    (h2 : 9 * n < (d + 1) ^ 2) :
    Nat.floor (3 * Real.sqrt n) = d := by
  refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
  · have hle : ((d : ℝ)) ^ 2 ≤ (3 * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact_mod_cast h1
    nlinarith [Real.sqrt_nonneg n, Nat.cast_nonneg (α := ℝ) d]
  · have hlt : (3 * Real.sqrt n) ^ 2 < ((d : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact_mod_cast h2
    nlinarith [Real.sqrt_nonneg n, Nat.cast_nonneg (α := ℝ) d]

private lemma eight_le_one_add_sqrt_pow_floor_small {n d : ℕ} {q : ℝ} (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hfl1 : d ^ 2 ≤ 9 * n) (hfl2 : 9 * n < (d + 1) ^ 2) (hq0 : 0 ≤ q)
    (hrat : 10 * (n : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (1 - (n : ℝ) * q ^ 2 / 2))
    (hpow : (8 : ℝ) ≤ (1 + q) ^ d) :
    (8 : ℝ) ≤ (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n (Nat.floor (3 * Real.sqrt n))) / n)) ^
      (Nat.floor (3 * Real.sqrt n)) := by
  rw [floor_three_mul_sqrt_eq hfl1 hfl2]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hlt := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
    linarith [show (3.15 : ℝ) ^ 2 < 10 by norm_num]
  have hr_le : scaledSmallestRoot n d ≤ 1 - (n : ℝ) * q ^ 2 / 2 := by
    refine (scaledSmallestRoot_le (n := n) hd1).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrad_ge : q ≤ Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hn_pos]
    linarith
  exact hpow.trans (pow_le_pow_left₀ (by linarith) (by linarith) d)

/-- Integer-floor growth base bound: for `1 ≤ n` and `d = ⌊3 * √n⌋`,
`8 ≤ (1 + √(2 * (1 - scaledSmallestRoot n d) / n))^d`. -/
theorem eight_le_one_add_sqrt_pow_floor {n d : ℕ} (hn : 1 ≤ n)
    (hd : d = Nat.floor (3 * Real.sqrt n)) :
    (8 : ℝ) ≤ (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n d) / n)) ^ d := by
  subst hd
  rcases lt_or_ge n 9 with hn9 | hn9
  · interval_cases n
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 3) (q := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 4) (q := 3 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 5) (q := 3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 6) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 6) (q := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 7) (q := 3 / 7)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 7) (q := 3 / 7)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact eight_le_one_add_sqrt_pow_floor_small (d := 8) (q := 3 / 8)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  · set m : ℕ := Nat.floor (3 * Real.sqrt n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_ge3 : (3 : ℝ) ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have hn9' : (9 : ℝ) ≤ n := by exact_mod_cast hn9
      linarith
    have hm_gt : (8 / 3 : ℝ) * Real.sqrt n < m := by
      have hfl := Nat.lt_floor_add_one (3 * Real.sqrt n)
      linarith
    have hm1 : 1 ≤ m := by
      have : (8 : ℝ) < m := by linarith
      have : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      omega
    have hr_le_half : scaledSmallestRoot n m ≤ 1 / 2 := by
      have hm_sq : (64 / 9 : ℝ) * (n : ℝ) < (m : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hm_gt (by positivity) two_ne_zero
        rwa [mul_pow, Real.sq_sqrt hn_pos.le, show (8 / 3 : ℝ) ^ 2 = 64 / 9 by norm_num] at hsq
      have hpi2 : Real.pi ^ 2 < 10 := by
        have hlt := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
        linarith [show (3.15 : ℝ) ^ 2 < 10 by norm_num]
      refine (scaledSmallestRoot_le (n := n) hm1).trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    let u : ℝ := 1 / Real.sqrt n
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have h3u_le1 : 3 * u ≤ 1 := by
      dsimp [u]
      rw [show 3 * (1 / Real.sqrt n) = 3 / Real.sqrt n by ring]
      exact (div_le_one (Real.sqrt_pos.mpr hn_pos)).mpr hsqrt_ge3
    have hrad_ge : u ≤ Real.sqrt (2 * (1 - scaledSmallestRoot n m) / n) := by
      have hdiv : 1 / (n : ℝ) ≤ 2 * (1 - scaledSmallestRoot n m) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      calc
        u = Real.sqrt (1 / (n : ℝ)) := by
          dsimp [u]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        _ ≤ Real.sqrt (2 * (1 - scaledSmallestRoot n m) / n) := Real.sqrt_le_sqrt hdiv
    have hexp_le : Real.exp ((3 * u) * Real.log (4 / 3)) ≤ 1 + u := by
      have h := exp_div_mul_log_le_one_add (u := u) (b := 4 / 3) (by norm_num) hu_pos.le
        (by linarith)
      have harg : u / ((4 / 3 : ℝ) - 1) = 3 * u := by ring
      rwa [harg] at h
    have h3mu : (8 : ℝ) ≤ (m : ℝ) * (3 * u) := by
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hdiv : (8 / 3 : ℝ) < (m : ℝ) / Real.sqrt n := (lt_div_iff₀ hsqrt_pos).mpr hm_gt
      have heq : (m : ℝ) * (3 * u) = 3 * ((m : ℝ) / Real.sqrt n) := by dsimp [u]; ring
      linarith
    have hlog_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    calc
      (8 : ℝ) ≤ (4 / 3 : ℝ) ^ (8 : ℕ) := by norm_num
      _ = (Real.exp (Real.log (4 / 3))) ^ (8 : ℕ) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (8 * Real.log (4 / 3)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (((m : ℝ) * (3 * u)) * Real.log (4 / 3)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3mu hlog_pos.le)
      _ = (Real.exp ((3 * u) * Real.log (4 / 3))) ^ m := by
        rw [← Real.exp_nat_mul, mul_assoc]
      _ ≤ (1 + u) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le m
      _ ≤ (1 + Real.sqrt (2 * (1 - scaledSmallestRoot n m) / n)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m

end GrowthBaseBounds

end Papers.arxiv_2107_04100
