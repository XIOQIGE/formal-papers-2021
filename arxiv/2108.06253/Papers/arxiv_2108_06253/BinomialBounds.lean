module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Binomial Coefficient Bounds and Large-Deviation Product Estimates

This module establishes the product representation, monotonicity, discrete product maximization,
multiplicative perturbation inequalities, subset-tail bounds, and the asymmetric large-deviation
product estimate for generalized real binomial coefficients `Ring.choose (x : ℝ) k` used in the
main structural and counting proofs of Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».ringChoose_eq_prod`,
  `Papers.«arxiv-2108.06253».ringChoose_pos`,
  `Papers.«arxiv-2108.06253».ringChoose_mono`,
  `Papers.«arxiv-2108.06253».ringChoose_le_natChoose_ceil`:
  product formula, positivity, monotonicity, and ceiling comparison for `Ring.choose (x : ℝ) k`.
* `Papers.«arxiv-2108.06253».natChoose_mul_le_ringChoose_add_one`,
  `Papers.«arxiv-2108.06253».natChoose_mul_le_ringChoose_of_ge`:
  discrete and monotone tail maximization of `Nat.choose a₁ s₁ * Nat.choose a₂ s₂` under a sum
  constraint `a₁ + a₂ ≤ M`.
* `Papers.«arxiv-2108.06253».ringChoose_le_pow_mul_ringChoose`,
  `Papers.«arxiv-2108.06253».ringChoose_one_sub_mul_le`,
  `Papers.«arxiv-2108.06253».ringChoose_one_add_mul_le_exp_log`,
  `Papers.«arxiv-2108.06253».natChoose_sub_mul_le`:
  multiplicative scaling and subset-tail bounds for binomial coefficients.
* `Papers.«arxiv-2108.06253».lem_binom_prod_bound`:
  repaired large-deviation upper bound on a perturbed product of two real binomial coefficients.
* `Papers.«arxiv-2108.06253».not_lem_binom_prod_bound_paper_lo`:
  counterexample showing that the unadjusted lower bound on `ε` in `\label{lem:binom_prod_bound}`
  does not suffice when `min(s, t)` is much smaller than `s + t`.

## Source correspondence

* `main.tex:779-785` (`\label{lem:binom_prod_bound}`) and `main.tex:1452-1510`
  (`\label{sec:largedeviationbound}`) — `lem_binom_prod_bound`, `log_one_add_le_cubic`,
  `mul_log_one_add_inv_le_one`, and `not_lem_binom_prod_bound_paper_lo`.
* `main.tex:806, 818, 868` — `natChoose_mul_le_ringChoose_add_one` and
  `natChoose_mul_le_ringChoose_of_ge`.
* `main.tex:810-811` — `ringChoose_one_sub_mul_le`.
* `main.tex:830-837, 870` — `natChoose_sub_mul_le`, `natChoose_sub_mul_le_of_le_mul`, and
  `ringChoose_le_pow_mul_ringChoose`.
* `main.tex:849` — `ringChoose_le_natChoose_ceil`.
* `main.tex:873-877` — `ringChoose_one_add_mul_le_exp_log`.

## Formalization notes

In `arXiv:2108.06253` (`main.tex:779-785`, `\label{lem:binom_prod_bound}`), the lower bound on `ε`
is written as `2^10 * min(s^2, t^2) / ((s + t)^2 * m^2) ≤ ε`. In the proof (`main.tex:1468, 1474`),
the Riemann-sum lower bound includes an extra interval-length factor `b - a = t / m`, understating
the Euler-Maclaurin boundary discrepancy when `t` is much smaller than `s`; for example, at
`m = 2050`, `s = 1024`, `t = 1`, `α = 1`, and `ε = 2^10 / (1025^2 * 2050^2)`, every hypothesis of
`\label{lem:binom_prod_bound}` holds while the left-hand side strictly exceeds the unattenuated
product of binomial coefficients on the right-hand side (`not_lem_binom_prod_bound_paper_lo`).
Replacing that lower bound by `2^10 / m^2 ≤ ε` (`lem_binom_prod_bound`) restores the inequality in
full generality and is satisfied with large margin at the sole point of application (`main.tex:819`,
where `ε = 2^8 * m^(1/6) * (s₁ + s₂)^(-1/3) * sqrt(log n)`).
-/

public section

namespace Papers.arxiv_2108_06253

open Finset Polynomial Real

/-! ### Product formula, positivity, and monotonicity of `Ring.choose` -/

private lemma prod_range_add_one_eq_factorial (k : ℕ) :
    ∏ i ∈ range k, ((i : ℝ) + 1) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm]

/-- On `ℝ`, the generalized binomial coefficient `Ring.choose x k` equals the falling product
`(∏ i ∈ range k, (x - i)) / k!`. -/
theorem ringChoose_eq_prod_div_factorial (x : ℝ) (k : ℕ) :
    Ring.choose x k = (∏ i ∈ range k, (x - i)) / (k.factorial : ℝ) := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [eq_div_iff hfac, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
    ← descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_prod_range]

/-- Multiplicative factor representation `Ring.choose x k = ∏ i ∈ range k, ((x - i) / (i + 1))`
for real generalized binomial coefficients. -/
theorem ringChoose_eq_prod (x : ℝ) (k : ℕ) :
    Ring.choose x k = ∏ i ∈ range k, ((x - i) / ((i : ℝ) + 1)) := by
  rw [ringChoose_eq_prod_div_factorial, prod_div_distrib, prod_range_add_one_eq_factorial]

/-- For `x > k - 1`, the real binomial coefficient `Ring.choose x k` is strictly positive. -/
theorem ringChoose_pos {x : ℝ} {k : ℕ} (hx : (k : ℝ) - 1 < x) :
    0 < Ring.choose x k := by
  rw [ringChoose_eq_prod]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
  exact div_pos (by linarith) (by positivity)

/-- For `x ≥ k - 1`, the real binomial coefficient `Ring.choose x k` is nonnegative. -/
theorem ringChoose_nonneg {x : ℝ} {k : ℕ} (hx : (k : ℝ) - 1 ≤ x) :
    0 ≤ Ring.choose x k := by
  rw [ringChoose_eq_prod]
  refine Finset.prod_nonneg fun i hi ↦ ?_
  have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
  exact div_nonneg (by linarith) (by positivity)

/-- The real binomial coefficient `x ↦ Ring.choose x k` is nondecreasing on `[k - 1, ∞)`. -/
theorem ringChoose_mono {x y : ℝ} (k : ℕ) (hx : (k : ℝ) - 1 ≤ x) (hxy : x ≤ y) :
    Ring.choose x k ≤ Ring.choose y k := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i _hi ↦
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
  exact div_nonneg (by linarith) (by positivity)

/-- For `x ≥ k`, the real binomial coefficient `Ring.choose x k` is at least `1`. -/
theorem one_le_ringChoose {x : ℝ} {k : ℕ} (hx : (k : ℝ) ≤ x) :
    1 ≤ Ring.choose x k := by
  calc (1 : ℝ) = (Nat.choose k k : ℝ) := by simp
    _ = Ring.choose (k : ℝ) k := (Ring.choose_natCast k k).symm
    _ ≤ Ring.choose x k := ringChoose_mono k (by linarith) hx

/-- For `x ≥ k - 1`, `Ring.choose x k` is bounded above by the integer binomial coefficient
`Nat.choose ⌈x⌉₊ k`. -/
theorem ringChoose_le_natChoose_ceil {x : ℝ} (k : ℕ) (hx : (k : ℝ) - 1 ≤ x) :
    Ring.choose x k ≤ (Nat.choose ⌈x⌉₊ k : ℝ) := by
  rw [← Ring.choose_natCast]
  exact ringChoose_mono k hx (Nat.le_ceil x)

/-! ### Discrete and monotone product maximization under a sum constraint -/

/-- If `a₁ < s₁` or `a₂ < s₂`, the product `Nat.choose a₁ s₁ * Nat.choose a₂ s₂` vanishes. -/
theorem natChoose_mul_eq_zero_of_lt {a₁ a₂ s₁ s₂ : ℕ} (h : a₁ < s₁ ∨ a₂ < s₂) :
    (Nat.choose a₁ s₁ : ℝ) * (Nat.choose a₂ s₂ : ℝ) = 0 := by
  rcases h with h₁ | h₂ <;> simp [Nat.choose_eq_zero_of_lt ‹_›]

private lemma choose_succ_mul_sub_eq (b s : ℕ) (hs : s ≤ b) :
    (b + 1 - s) * (b + 1).choose s = (b + 1) * b.choose s := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hs)
  have h2 := Nat.choose_mul_factorial_mul_factorial hs
  have hfac : 0 < s.factorial * (b - s).factorial :=
    Nat.mul_pos s.factorial_pos (b - s).factorial_pos
  apply Nat.eq_of_mul_eq_mul_right hfac
  calc (b + 1 - s) * (b + 1).choose s * (s.factorial * (b - s).factorial)
      = (b + 1).choose s * s.factorial * ((b + 1 - s) * (b - s).factorial) := by ring
    _ = (b + 1).choose s * s.factorial * (b + 1 - s).factorial := by
        rw [Nat.succ_sub hs, Nat.factorial_succ]
    _ = (b + 1) * (b.choose s * s.factorial * (b - s).factorial) := by
        rw [h1, Nat.factorial_succ, h2]
    _ = (b + 1) * b.choose s * (s.factorial * (b - s).factorial) := by ring

private lemma prod_choose_step_eq (A s₁ s₂ b : ℕ) (hb₁ : s₂ ≤ b) (hb₂ : b + 1 ≤ A - s₁) :
    (b + 1 - s₂) * (A - b) * ((A - (b + 1)).choose s₁ * (b + 1).choose s₂) =
      (b + 1) * (A - b - s₁) * ((A - b).choose s₁ * b.choose s₂) := by
  have hAb : A - b = (A - (b + 1)) + 1 := by omega
  have eq1 := choose_succ_mul_sub_eq b s₂ hb₁
  have eq2 := choose_succ_mul_sub_eq (A - (b + 1)) s₁ (by omega)
  rw [← hAb] at eq2
  calc (b + 1 - s₂) * (A - b) * ((A - (b + 1)).choose s₁ * (b + 1).choose s₂)
      = ((b + 1 - s₂) * (b + 1).choose s₂) * ((A - b) * (A - (b + 1)).choose s₁) := by ring
    _ = ((b + 1) * b.choose s₂) * ((A - b - s₁) * (A - b).choose s₁) := by rw [eq1, eq2]
    _ = (b + 1) * (A - b - s₁) * ((A - b).choose s₁ * b.choose s₂) := by ring

private lemma prod_choose_le_of_le_peak (A s₁ s₂ b bStar : ℕ) (hS : 0 < s₁ + s₂)
    (hbStar_eq : bStar = (s₂ * (A + 1)) / (s₁ + s₂))
    (hs₂ : s₂ ≤ b) (hbb : b ≤ bStar) (hbStar_hi : bStar ≤ A - s₁) :
    (A - b).choose s₁ * b.choose s₂ ≤ (A - bStar).choose s₁ * bStar.choose s₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, bStar = b + k := Nat.exists_eq_add_of_le hbb
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have hb_lt : b + 1 ≤ b + (k + 1) := by omega
    have hb₂ : b + 1 ≤ A - s₁ := hb_lt.trans hbStar_hi
    have hmul_le : (b + 1) * (s₁ + s₂) ≤ s₂ * (A + 1) :=
      (Nat.le_div_iff_mul_le hS).mp (hbStar_eq ▸ hb_lt)
    have hcoeff : (b + 1 - s₂) * (A - b) ≤ (b + 1) * (A - b - s₁) := by
      have h1 : s₂ ≤ b + 1 := by omega
      have h2 : b ≤ A := by omega
      have h3 : s₁ ≤ A - b := by omega
      zify [h1, h2, h3] at hmul_le ⊢
      nlinarith
    have hstep : (A - b).choose s₁ * b.choose s₂ ≤
        (A - (b + 1)).choose s₁ * (b + 1).choose s₂ := by
      refine Nat.le_of_mul_le_mul_left ?_
        (show 0 < (b + 1 - s₂) * (A - b) from Nat.mul_pos (by omega) (by omega))
      calc (b + 1 - s₂) * (A - b) * ((A - b).choose s₁ * b.choose s₂)
          ≤ (b + 1) * (A - b - s₁) * ((A - b).choose s₁ * b.choose s₂) :=
            Nat.mul_le_mul_right _ hcoeff
        _ = (b + 1 - s₂) * (A - b) * ((A - (b + 1)).choose s₁ * (b + 1).choose s₂) :=
            (prod_choose_step_eq A s₁ s₂ b hs₂ hb₂).symm
    have heq' : (b + 1) + k = b + (k + 1) := by omega
    have hnext := ih (b + 1) (by omega) (heq'.trans hbStar_eq) (by omega) (heq' ▸ hbStar_hi)
    rw [heq'] at hnext
    exact hstep.trans hnext

private lemma prod_choose_le_of_peak_le (A s₁ s₂ b bStar : ℕ) (hS : 0 < s₁ + s₂)
    (hbStar_eq : bStar = (s₂ * (A + 1)) / (s₁ + s₂))
    (hs₂ : s₂ ≤ bStar) (hbb : bStar ≤ b) (hb_hi : b ≤ A - s₁) :
    (A - b).choose s₁ * b.choose s₂ ≤ (A - bStar).choose s₁ * bStar.choose s₂ := by
  obtain ⟨k, rfl⟩ : ∃ k, b = bStar + k := Nat.exists_eq_add_of_le hbb
  induction k with
  | zero => simp
  | succ k ih =>
    have hb₁ : s₂ ≤ bStar + k := by omega
    have hmul_gt : s₂ * (A + 1) < (bStar + k + 1) * (s₁ + s₂) :=
      (Nat.div_lt_iff_lt_mul hS).mp (by omega)
    have hcoeff : (bStar + k + 1) * (A - (bStar + k) - s₁) ≤
        (bStar + k + 1 - s₂) * (A - (bStar + k)) := by
      have h1 : s₂ ≤ bStar + k + 1 := by omega
      have h2 : bStar + k ≤ A := by omega
      have h3 : s₁ ≤ A - (bStar + k) := by omega
      zify [h1, h2, h3] at hmul_gt ⊢
      nlinarith
    have hstep : (A - (bStar + k + 1)).choose s₁ * (bStar + k + 1).choose s₂ ≤
        (A - (bStar + k)).choose s₁ * (bStar + k).choose s₂ := by
      refine Nat.le_of_mul_le_mul_left ?_
        (show 0 < (bStar + k + 1 - s₂) * (A - (bStar + k)) from Nat.mul_pos (by omega) (by omega))
      calc (bStar + k + 1 - s₂) * (A - (bStar + k)) *
            ((A - (bStar + k + 1)).choose s₁ * (bStar + k + 1).choose s₂)
          = (bStar + k + 1) * (A - (bStar + k) - s₁) *
              ((A - (bStar + k)).choose s₁ * (bStar + k).choose s₂) :=
            prod_choose_step_eq A s₁ s₂ (bStar + k) hb₁ hb_hi
        _ ≤ (bStar + k + 1 - s₂) * (A - (bStar + k)) *
              ((A - (bStar + k)).choose s₁ * (bStar + k).choose s₂) :=
            Nat.mul_le_mul_right _ hcoeff
    exact hstep.trans (ih (by omega) (by omega))

/-- For natural numbers `a₁, a₂, s₁, s₂` with `1 ≤ s₁ + s₂` and a real bound `M` satisfying
`a₁ + a₂ ≤ M` and `s₁ + s₂ ≤ M`, the product `Nat.choose a₁ s₁ * Nat.choose a₂ s₂` is bounded above
by `Ring.choose (s₁ * (M + 1) / (s₁ + s₂)) s₁ * Ring.choose (s₂ * (M + 1) / (s₁ + s₂)) s₂`. -/
theorem natChoose_mul_le_ringChoose_add_one {a₁ a₂ s₁ s₂ : ℕ} {M : ℝ}
    (hs : 1 ≤ s₁ + s₂) (haM : (a₁ : ℝ) + (a₂ : ℝ) ≤ M) (hsM : (s₁ : ℝ) + (s₂ : ℝ) ≤ M) :
    (Nat.choose a₁ s₁ : ℝ) * (Nat.choose a₂ s₂ : ℝ) ≤
      Ring.choose ((s₁ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  have hS_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by exact_mod_cast hs
  have harg₁ : (s₁ : ℝ) ≤ (s₁ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ)) :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith)
  have harg₂ : (s₂ : ℝ) ≤ (s₂ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ)) :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith)
  by_cases hlt : a₁ < s₁ ∨ a₂ < s₂
  · rw [natChoose_mul_eq_zero_of_lt hlt]
    exact mul_nonneg (ringChoose_nonneg (by linarith)) (ringChoose_nonneg (by linarith))
  push Not at hlt
  rcases hlt with ⟨ha₁, ha₂⟩
  rcases Nat.eq_zero_or_pos s₁ with rfl | hs₁_pos
  · have hs₂_ne : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha₂_real : (s₂ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_div,
      zero_add, Ring.choose_zero_right]
    rw [mul_div_cancel_left₀ (M + 1) hs₂_ne, ← Ring.choose_natCast]
    exact ringChoose_mono s₂ (by linarith) (by linarith [show (0 : ℝ) ≤ a₁ by positivity])
  rcases Nat.eq_zero_or_pos s₂ with rfl | hs₂_pos
  · have hs₁_ne : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁_pos.ne'
    have ha₁_real : (s₁ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_mul, zero_div,
      add_zero, Ring.choose_zero_right]
    rw [mul_div_cancel_left₀ (M + 1) hs₁_ne, ← Ring.choose_natCast]
    exact ringChoose_mono s₁ (by linarith) (by linarith [show (0 : ℝ) ≤ a₂ by positivity])
  let A : ℕ := a₁ + a₂
  let bStar : ℕ := (s₂ * (A + 1)) / (s₁ + s₂)
  have hA_ge : s₁ + s₂ ≤ A := by omega
  have hbStar_lo : s₂ ≤ bStar := (Nat.le_div_iff_mul_le hs).mpr (by nlinarith)
  have hbStar_hi : bStar ≤ A - s₁ := by
    have hlt_succ : bStar < A - s₁ + 1 := by
      dsimp only [bStar]
      rw [Nat.div_lt_iff_lt_mul hs]
      have hs1A : s₁ ≤ A := by omega
      zify [hs1A] at hA_ge hs₁_pos ⊢
      nlinarith
    omega
  have hpeak_nat : a₁.choose s₁ * a₂.choose s₂ ≤ (A - bStar).choose s₁ * bStar.choose s₂ := by
    rw [show a₁ = A - a₂ by omega]
    rcases le_total a₂ bStar with hle | hge
    · exact prod_choose_le_of_le_peak A s₁ s₂ a₂ bStar hs rfl ha₂ hle hbStar_hi
    · exact prod_choose_le_of_peak_le A s₁ s₂ a₂ bStar hs rfl hbStar_lo hge (by omega)
  have hAM : (A : ℝ) ≤ M := by dsimp only [A]; push_cast; exact haM
  have hAbStar_le : ((A - bStar : ℕ) : ℝ) ≤ (s₁ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ)) := by
    have hdiv : s₂ * (A + 1) < (bStar + 1) * (s₁ + s₂) :=
      (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self bStar)
    have hnat : (A - bStar) * (s₁ + s₂) ≤ s₁ * (A + 1) := by
      zify [show bStar ≤ A by omega] at hdiv ⊢; linarith
    have hcast : ((A - bStar : ℕ) : ℝ) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (s₁ : ℝ) * ((A : ℝ) + 1) := by
      exact_mod_cast hnat
    exact (le_div_iff₀ hS_pos).mpr (by nlinarith)
  have hbStar_le : (bStar : ℝ) ≤ (s₂ : ℝ) * (M + 1) / ((s₁ : ℝ) + (s₂ : ℝ)) := by
    have hcast : (bStar : ℝ) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (s₂ : ℝ) * ((A : ℝ) + 1) := by
      exact_mod_cast Nat.div_mul_le_self (s₂ * (A + 1)) (s₁ + s₂)
    exact (le_div_iff₀ hS_pos).mpr (by nlinarith)
  have hcast_peak : (a₁.choose s₁ : ℝ) * (a₂.choose s₂ : ℝ) ≤
      ((A - bStar).choose s₁ : ℝ) * (bStar.choose s₂ : ℝ) := by exact_mod_cast hpeak_nat
  refine hcast_peak.trans ?_
  rw [← Ring.choose_natCast, ← Ring.choose_natCast]
  have hs₁_Ab : (s₁ : ℝ) ≤ ((A - bStar : ℕ) : ℝ) := by
    exact_mod_cast (show s₁ ≤ A - bStar by omega)
  have hs₂_b : (s₂ : ℝ) ≤ (bStar : ℝ) := by exact_mod_cast hbStar_lo
  exact mul_le_mul (ringChoose_mono s₁ (by linarith) hAbStar_le)
    (ringChoose_mono s₂ (by linarith) hbStar_le)
    (ringChoose_nonneg (by linarith)) (ringChoose_nonneg (by linarith))

private lemma sum_inv_sub_le_log {X : ℝ} {k : ℕ} (hX : (k : ℝ) < X) :
    ∑ j ∈ range k, 1 / (X - (j : ℝ)) ≤ Real.log (X / (X - (k : ℝ))) := by
  have hX_pos : 0 < X := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hstep : ∀ j ∈ range k, 1 / (X - (j : ℝ)) ≤
      Real.log (X - (j : ℝ)) - Real.log (X - ((j + 1 : ℕ) : ℝ)) := by
    intro j hj
    have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hj
    have hpos₁ : 0 < X - (j : ℝ) := by linarith
    have hpos₂ : 0 < X - ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos₁ hpos₂)
    rw [inv_div, Real.log_div hpos₁.ne' hpos₂.ne'] at hlog
    have hsub : 1 - (X - ((j + 1 : ℕ) : ℝ)) / (X - (j : ℝ)) = 1 / (X - (j : ℝ)) := by
      push_cast; field_simp; ring
    linarith
  calc ∑ j ∈ range k, 1 / (X - (j : ℝ))
      ≤ ∑ j ∈ range k, (Real.log (X - (j : ℝ)) - Real.log (X - ((j + 1 : ℕ) : ℝ))) :=
        sum_le_sum hstep
    _ = Real.log (X - ((0 : ℕ) : ℝ)) - Real.log (X - (k : ℝ)) :=
        sum_range_sub' (fun j ↦ Real.log (X - (j : ℝ))) k
    _ = Real.log (X / (X - (k : ℝ))) := by
        rw [Nat.cast_zero, sub_zero, Real.log_div hX_pos.ne' (by linarith)]

private lemma log_le_sum_inv_sub_succ {X : ℝ} {k : ℕ} (hX : (k : ℝ) < X) :
    Real.log (X / (X - (k : ℝ))) ≤ ∑ i ∈ range k, 1 / (X - ((i + 1 : ℕ) : ℝ)) := by
  have hX_pos : 0 < X := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hstep : ∀ i ∈ range k,
      Real.log (X - (i : ℝ)) - Real.log (X - ((i + 1 : ℕ) : ℝ)) ≤
        1 / (X - ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
    have hpos₁ : 0 < X - (i : ℝ) := by linarith
    have hpos₂ : 0 < X - ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos₁ hpos₂)
    rw [Real.log_div hpos₁.ne' hpos₂.ne'] at hlog
    have hsub : (X - (i : ℝ)) / (X - ((i + 1 : ℕ) : ℝ)) - 1 =
        1 / (X - ((i + 1 : ℕ) : ℝ)) := by
      rw [div_sub_one hpos₂.ne']; push_cast; ring_nf
    linarith
  calc Real.log (X / (X - (k : ℝ)))
      = Real.log (X - ((0 : ℕ) : ℝ)) - Real.log (X - (k : ℝ)) := by
        rw [Nat.cast_zero, sub_zero, Real.log_div hX_pos.ne' (by linarith)]
    _ = ∑ i ∈ range k, (Real.log (X - (i : ℝ)) - Real.log (X - ((i + 1 : ℕ) : ℝ))) :=
        (sum_range_sub' (fun i ↦ Real.log (X - (i : ℝ))) k).symm
    _ ≤ ∑ i ∈ range k, 1 / (X - ((i + 1 : ℕ) : ℝ)) := sum_le_sum hstep

/-- Beyond the peak threshold `s₂ * (M + 1) ≤ (s₁ + s₂) * X₂`, any integer pair `(a₁, a₂)` with
`a₁ + a₂ ≤ M` and `X₂ ≤ a₂` satisfies
`Nat.choose a₁ s₁ * Nat.choose a₂ s₂ ≤ Ring.choose (M - X₂) s₁ * Ring.choose X₂ s₂`. -/
theorem natChoose_mul_le_ringChoose_of_ge {a₁ a₂ s₁ s₂ : ℕ} {M X₂ : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hsM : (s₁ : ℝ) + (s₂ : ℝ) ≤ M)
    (hX₂_peak : (s₂ : ℝ) * (M + 1) ≤ ((s₁ : ℝ) + (s₂ : ℝ)) * X₂)
    (hX₁_lo : (s₁ : ℝ) - 1 ≤ M - X₂)
    (haM : (a₁ : ℝ) + (a₂ : ℝ) ≤ M) (ha₂ : X₂ ≤ (a₂ : ℝ)) :
    (Nat.choose a₁ s₁ : ℝ) * (Nat.choose a₂ s₂ : ℝ) ≤
      Ring.choose (M - X₂) s₁ * Ring.choose X₂ s₂ := by
  have hs₁_real : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs₂_real : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
  have hX₂_gt : (s₂ : ℝ) < X₂ := by nlinarith
  by_cases ha₁_lt : a₁ < s₁
  · rw [natChoose_mul_eq_zero_of_lt (Or.inl ha₁_lt)]
    exact mul_nonneg (ringChoose_nonneg hX₁_lo) (ringChoose_nonneg (by linarith))
  push Not at ha₁_lt
  have ha₁_real : (s₁ : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁_lt
  have ha₂_hi : (a₂ : ℝ) ≤ M - (s₁ : ℝ) := by linarith
  have hstep₁ : (Nat.choose a₁ s₁ : ℝ) * (Nat.choose a₂ s₂ : ℝ) ≤
      Ring.choose (M - (a₂ : ℝ)) s₁ * Ring.choose (a₂ : ℝ) s₂ := by
    rw [← Ring.choose_natCast, ← Ring.choose_natCast]
    exact mul_le_mul_of_nonneg_right
      (ringChoose_mono s₁ (by linarith) (by linarith)) (ringChoose_nonneg (by linarith))
  refine hstep₁.trans ?_
  let L : ℝ → ℝ := fun x ↦
    (∑ i ∈ range s₁, Real.log (M - x - (i : ℝ))) + ∑ j ∈ range s₂, Real.log (x - (j : ℝ))
  let L' : ℝ → ℝ := fun x ↦
    (∑ j ∈ range s₂, 1 / (x - (j : ℝ))) - ∑ i ∈ range s₁, 1 / (M - x - (i : ℝ))
  have hderiv : ∀ x ∈ Set.Icc X₂ (M - (s₁ : ℝ)), HasDerivAt L (L' x) x := by
    intro x ⟨hx₁, hx₂⟩
    have hd₁ : HasDerivAt (fun y ↦ ∑ i ∈ range s₁, Real.log (M - y - (i : ℝ)))
        (∑ i ∈ range s₁, -1 / (M - x - (i : ℝ))) x := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      have hi_lt : (i : ℝ) + 1 ≤ (s₁ : ℝ) := by exact_mod_cast mem_range.mp hi
      have hlin : HasDerivAt (fun y ↦ M - y - (i : ℝ)) (-1) x := by
        simpa using ((hasDerivAt_id x).const_sub M).sub_const (i : ℝ)
      exact hlin.log (by linarith)
    have hd₂ : HasDerivAt (fun y ↦ ∑ j ∈ range s₂, Real.log (y - (j : ℝ)))
        (∑ j ∈ range s₂, 1 / (x - (j : ℝ))) x := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hj_lt : (j : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast mem_range.mp hj
      exact ((hasDerivAt_id x).sub_const (j : ℝ)).log (by dsimp only [id]; linarith)
    refine (hd₁.add hd₂).congr_deriv ?_
    simp only [L', neg_div, sum_neg_distrib]; ring
  have hanti : AntitoneOn L (Set.Icc X₂ (M - (s₁ : ℝ))) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc X₂ (M - (s₁ : ℝ)))
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    rcases interior_subset hx with ⟨hx₁, hx₂⟩
    have hub : ∑ j ∈ range s₂, 1 / (x - (j : ℝ)) ≤ Real.log (x / (x - (s₂ : ℝ))) :=
      sum_inv_sub_le_log (by linarith)
    have hlb : Real.log ((M - x + 1) / (M - x + 1 - (s₁ : ℝ))) ≤
        ∑ i ∈ range s₁, 1 / (M - x - (i : ℝ)) := by
      refine (log_le_sum_inv_sub_succ (X := M - x + 1) (k := s₁) (by linarith)).trans_eq ?_
      exact sum_congr rfl fun _ _ ↦ by push_cast; ring_nf
    have hlog_le : Real.log (x / (x - (s₂ : ℝ))) ≤
        Real.log ((M - x + 1) / (M - x + 1 - (s₁ : ℝ))) := by
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    dsimp only [L']; linarith
  have hLa : L (a₂ : ℝ) ≤ L X₂ := hanti ⟨le_rfl, ha₂.trans ha₂_hi⟩ ⟨ha₂, ha₂_hi⟩ ha₂
  have hexp_eq : ∀ x ∈ Set.Icc X₂ (M - (s₁ : ℝ)),
      Ring.choose (M - x) s₁ * Ring.choose x s₂ =
        Real.exp (L x) / ((s₁.factorial : ℝ) * (s₂.factorial : ℝ)) := by
    intro x ⟨hx₁, hx₂⟩
    rw [ringChoose_eq_prod_div_factorial, ringChoose_eq_prod_div_factorial, div_mul_div_comm]
    congr 1; dsimp only [L]; rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
    congr 1
    · refine prod_congr rfl fun i hi ↦ ?_
      have : (i : ℝ) + 1 ≤ (s₁ : ℝ) := by exact_mod_cast mem_range.mp hi
      exact (Real.exp_log (by linarith)).symm
    · refine prod_congr rfl fun j hj ↦ ?_
      have : (j : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast mem_range.mp hj
      exact (Real.exp_log (by linarith)).symm
  rw [hexp_eq (a₂ : ℝ) ⟨ha₂, ha₂_hi⟩, hexp_eq X₂ ⟨le_rfl, ha₂.trans ha₂_hi⟩]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hLa) (by positivity)

/-! ### Multiplicative scaling and subset-tail bounds -/

/-- For `c < b ≤ a`, the real binomial coefficient scales by at most `((a - c) / (b - c)) ^ c`:
`Ring.choose a c ≤ ((a - c) / (b - c)) ^ c * Ring.choose b c`. -/
theorem ringChoose_le_pow_mul_ringChoose {a b : ℝ} (c : ℕ) (hb : (c : ℝ) < b) (hba : b ≤ a) :
    Ring.choose a c ≤ ((a - (c : ℝ)) / (b - (c : ℝ))) ^ c * Ring.choose b c := by
  have hconst : ∏ _i ∈ range c, ((a - (c : ℝ)) / (b - (c : ℝ))) =
      ((a - (c : ℝ)) / (b - (c : ℝ))) ^ c := by rw [prod_const, card_range]
  rw [ringChoose_eq_prod, ringChoose_eq_prod, ← hconst, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
  · have hic : (i : ℝ) < (c : ℝ) := by exact_mod_cast mem_range.mp hi
    exact div_nonneg (by linarith) (by positivity)
  · have hic : (i : ℝ) < (c : ℝ) := by exact_mod_cast mem_range.mp hi
    have hbc : 0 < b - (c : ℝ) := by linarith
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hbc]
    nlinarith

/-- Multiplicative contraction upper bound on `Ring.choose ((1 - δ) * x) k`: for `0 ≤ δ ≤ 1` and
`k ≤ (1 - δ) * x`, `Ring.choose ((1 - δ) * x) k ≤ exp (-δ * k) * Ring.choose x k`. -/
theorem ringChoose_one_sub_mul_le {x δ : ℝ} (k : ℕ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hk : (k : ℝ) ≤ (1 - δ) * x) :
    Ring.choose ((1 - δ) * x) k ≤ Real.exp (-δ * (k : ℝ)) * Ring.choose x k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have h1δ_pos : 0 < 1 - δ := by
    rcases eq_or_lt_of_le hδ₁ with rfl | hlt <;> linarith
  have hx_pos : 0 < x := by nlinarith
  have hx_ge : (1 - δ) * x ≤ x := by nlinarith
  have hconst : ∏ _i ∈ range k, Real.exp (-δ) = Real.exp (-δ * (k : ℝ)) := by
    rw [prod_const, card_range, ← Real.exp_nat_mul, mul_comm]
  rw [ringChoose_eq_prod, ringChoose_eq_prod, ← hconst, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
  · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
    exact div_nonneg (by linarith) (by positivity)
  · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
    have hxi : 0 ≤ x - (i : ℝ) := by linarith
    have h1 : (1 - δ) * x - (i : ℝ) ≤ (1 - δ) * (x - (i : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    have h2 : (1 - δ) * (x - (i : ℝ)) ≤ Real.exp (-δ) * (x - (i : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-δ)]) hxi
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h1.trans h2) (by positivity)

/-- Multiplicative expansion upper bound on `Ring.choose ((1 + δ) * a) b`: for `0 ≤ δ`, `1 ≤ b`,
and `b ≤ a`, `Ring.choose ((1 + δ) * a) b ≤ exp (δ * a * (log a + 1)) * Ring.choose a b`. -/
theorem ringChoose_one_add_mul_le_exp_log {a δ : ℝ} (b : ℕ) (hδ : 0 ≤ δ) (hb : 1 ≤ b)
    (hba : (b : ℝ) ≤ a) :
    Ring.choose ((1 + δ) * a) b ≤ Real.exp (δ * a * (Real.log a + 1)) * Ring.choose a b := by
  have ha1 : 1 ≤ a := by linarith [show (1 : ℝ) ≤ (b : ℝ) by exact_mod_cast hb]
  have hsum_le : ∑ i ∈ range b, 1 / (a - (i : ℝ)) ≤ Real.log a + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [sum_range_succ]
    have hm_lt : (m : ℝ) < a := by push_cast at hba; linarith
    have h1 := sum_inv_sub_le_log hm_lt
    have h2 : Real.log (a / (a - (m : ℝ))) ≤ Real.log a := by
      rw [Real.log_div (by positivity) (by linarith)]
      linarith [Real.log_nonneg (show 1 ≤ a - (m : ℝ) by push_cast at hba; linarith)]
    have h3 : 1 / (a - (m : ℝ)) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by push_cast at hba; linarith)
    linarith
  have hprod : Ring.choose ((1 + δ) * a) b ≤
      (∏ i ∈ range b, Real.exp (δ * a * (1 / (a - (i : ℝ))))) * Ring.choose a b := by
    rw [ringChoose_eq_prod, ringChoose_eq_prod, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · have hib : (i : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast mem_range.mp hi
      exact div_nonneg (by nlinarith) (by positivity)
    · have hib : (i : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast mem_range.mp hi
      have hai : 0 < a - (i : ℝ) := by linarith
      have hfactor : (1 + δ) * a - (i : ℝ) =
          (1 + δ * a * (1 / (a - (i : ℝ)))) * (a - (i : ℝ)) := by field_simp; ring
      rw [hfactor, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (δ * a * (1 / (a - (i : ℝ))))])
        (div_nonneg hai.le (by positivity))
  refine hprod.trans ?_
  rw [← Real.exp_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    (ringChoose_nonneg (by linarith))

private lemma pow_mul_factorial_le_add_factorial (k d : ℕ) :
    k.factorial * k ^ d ≤ (k + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc k.factorial * k ^ (d + 1) = (k.factorial * k ^ d) * k := by ring
      _ ≤ (k + d).factorial * (k + d + 1) := Nat.mul_le_mul ih (by omega)
      _ = (k + (d + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm]

private lemma add_factorial_le_factorial_mul_pow (m d : ℕ) :
    (m + d).factorial ≤ m.factorial * (m + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc (m + (d + 1)).factorial
        = (m + d + 1) * (m + d).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ]
      _ ≤ (m + d + 1) * (m.factorial * (m + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + d + 1) * (m.factorial * (m + d + 1) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
      _ = m.factorial * (m + (d + 1)) ^ (d + 1) := by rw [← Nat.add_assoc]; ring

private lemma choose_sub_mul_pow_le (a c d : ℕ) (hdc : d ≤ c) (hca : c ≤ a) :
    a.choose (c - d) * (a - c) ^ d ≤ a.choose c * c ^ d := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show c - d ≤ a by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hca
  have hf1 := pow_mul_factorial_le_add_factorial (a - c) d
  have hf2 := add_factorial_le_factorial_mul_pow (c - d) d
  rw [← show a - (c - d) = (a - c) + d by omega] at hf1
  rw [Nat.sub_add_cancel hdc] at hf2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (c - d).factorial_pos (a - c).factorial_pos)
  calc a.choose (c - d) * (a - c) ^ d * ((c - d).factorial * (a - c).factorial)
      = a.choose (c - d) * (c - d).factorial * ((a - c).factorial * (a - c) ^ d) := by ring
    _ ≤ a.choose (c - d) * (c - d).factorial * (a - (c - d)).factorial :=
        Nat.mul_le_mul_left _ hf1
    _ = a.choose c * c.factorial * (a - c).factorial := h1.trans h2.symm
    _ ≤ a.choose c * ((c - d).factorial * c ^ d) * (a - c).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf2)
    _ = a.choose c * c ^ d * ((c - d).factorial * (a - c).factorial) := by ring

/-- Subset-tail binomial product bound: for `1 ≤ d ≤ c` and `4 * c ≤ a`,
`Nat.choose a (c - d) * Nat.choose b d ≤ Nat.choose a c * (4 * b * c / (a * d)) ^ d`. -/
theorem natChoose_sub_mul_le {a b c d : ℕ} (hd : 1 ≤ d) (hdc : d ≤ c) (hca : 4 * c ≤ a) :
    (Nat.choose a (c - d) : ℝ) * (Nat.choose b d : ℝ) ≤
      (Nat.choose a c : ℝ) * (4 * (b : ℝ) * (c : ℝ) / ((a : ℝ) * (d : ℝ))) ^ d := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1_nat : a.choose (c - d) * (3 * a) ^ d ≤ a.choose c * (4 * c) ^ d := by
    calc a.choose (c - d) * (3 * a) ^ d
        ≤ a.choose (c - d) * (4 * (a - c)) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
      _ = 4 ^ d * (a.choose (c - d) * (a - c) ^ d) := by ring
      _ ≤ 4 ^ d * (a.choose c * c ^ d) :=
          Nat.mul_le_mul_left _ (choose_sub_mul_pow_le a c d hdc (by omega))
      _ = a.choose c * (4 * c) ^ d := by ring
  have h1 : (a.choose (c - d) : ℝ) ≤ (a.choose c : ℝ) * (4 * (c : ℝ) / (3 * (a : ℝ))) ^ d := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast h1_nat
  have h2 : (b.choose d : ℝ) ≤ (Real.exp 1 * (b : ℝ) / (d : ℝ)) ^ d := by
    have hexp : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ (Real.exp 1) ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp (x := (d : ℝ)) (Nat.cast_nonneg d) d
    calc (b.choose d : ℝ) ≤ (b : ℝ) ^ d / (d.factorial : ℝ) := Nat.choose_le_pow_div d b
      _ = ((b : ℝ) / (d : ℝ)) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ ((b : ℝ) / (d : ℝ)) ^ d * (Real.exp 1) ^ d :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.exp 1 * (b : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; ring_nf
  calc (a.choose (c - d) : ℝ) * (b.choose d : ℝ)
      ≤ ((a.choose c : ℝ) * (4 * (c : ℝ) / (3 * (a : ℝ))) ^ d) *
          (Real.exp 1 * (b : ℝ) / (d : ℝ)) ^ d := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (a.choose c : ℝ) *
          ((4 * Real.exp 1 / 3) * (b : ℝ) * (c : ℝ) / ((a : ℝ) * (d : ℝ))) ^ d := by
        rw [mul_assoc, ← mul_pow]; congr 2; field_simp
    _ ≤ (a.choose c : ℝ) * (4 * (b : ℝ) * (c : ℝ) / ((a : ℝ) * (d : ℝ))) ^ d := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.exp_one_lt_three.le, show (0 : ℝ) ≤ (b : ℝ) * (c : ℝ) by positivity]

/-- Specialization of `natChoose_sub_mul_le` when `b ≤ ε * a`:
`Nat.choose a (c - d) * Nat.choose b d ≤ Nat.choose a c * (4 * ε * c / d) ^ d`. -/
theorem natChoose_sub_mul_le_of_le_mul {a b c d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hdc : d ≤ c) (hca : 4 * c ≤ a) (hbε : (b : ℝ) ≤ ε * (a : ℝ)) :
    (Nat.choose a (c - d) : ℝ) * (Nat.choose b d : ℝ) ≤
      (Nat.choose a c : ℝ) * (4 * ε * (c : ℝ) / (d : ℝ)) ^ d := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hε_nonneg : 0 ≤ ε := by nlinarith [show (0 : ℝ) ≤ (b : ℝ) by positivity]
  refine (natChoose_sub_mul_le hd hdc hca).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hd_pos]
  nlinarith [show (0 : ℝ) ≤ (c : ℝ) * (d : ℝ) by positivity]

/-! ### Logarithmic inequalities and large-deviation product bound -/

/-- For all `x > 0`, `x * log (1 + x⁻¹) ≤ 1`. -/
theorem mul_log_one_add_inv_le_one {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 + x⁻¹) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x⁻¹ by positivity)
  calc x * Real.log (1 + x⁻¹) ≤ x * x⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hx.le
    _ = 1 := mul_inv_cancel₀ hx.ne'

/-- Cubic Taylor upper bound `log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3` valid for all `-1 < x`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let F : ℝ → ℝ := fun y ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)
  let F' : ℝ → ℝ := fun y ↦ y ^ 3 / (1 + y)
  have hderiv : ∀ y : ℝ, -1 < y → HasDerivAt F (F' y) y := by
    intro y hy
    have hpos : 0 < 1 + y := by linarith
    have hd1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + z ^ 3 / 3)
        (1 - (2 * y ^ 1) / 2 + (3 * y ^ 2) / 3) y :=
      ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 3)
    refine (hd1.sub (((hasDerivAt_id y).const_add 1).log hpos.ne')).congr_deriv ?_
    dsimp only [F', id]; field_simp; ring
  suffices h0 : 0 ≤ F x by dsimp only [F] at h0; linarith
  have hF0 : F 0 = 0 := by simp [F]
  rcases le_total x 0 with hx0 | hx0
  · have hanti : AntitoneOn F (Set.Icc x 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 0)
        (fun y hy ↦ (hderiv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv y (by linarith [(interior_subset hy).1])).hasDerivWithinAt)
        fun y hy ↦ div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg y, (interior_subset hy).2])
          (by linarith [(interior_subset hy).1])
    linarith [hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0]
  · have hmono : MonotoneOn F (Set.Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun y hy ↦ (hderiv y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv y (by linarith [(interior_subset hy).1])).hasDerivWithinAt)
        fun y hy ↦ div_nonneg (by linarith [pow_nonneg (interior_subset hy).1 3])
          (by linarith [(interior_subset hy).1])
    linarith [hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0]

private lemma log_sub_le_sum_inv_sub {X : ℝ} {k : ℕ} (hX : (k : ℝ) < X) :
    Real.log (X / (X - (k : ℝ))) - (k : ℝ) / (X * (X - (k : ℝ))) ≤
      ∑ i ∈ range k, 1 / (X - (i : ℝ)) := by
  have hX_pos : 0 < X := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hXk_pos : 0 < X - (k : ℝ) := by linarith
  have hshift : (∑ i ∈ range k, 1 / (X - ((i + 1 : ℕ) : ℝ))) -
      (∑ i ∈ range k, 1 / (X - (i : ℝ))) = (k : ℝ) / (X * (X - (k : ℝ))) := by
    have htel := sum_range_sub (fun i : ℕ ↦ 1 / (X - (i : ℝ))) k
    rw [sum_sub_distrib] at htel
    rw [htel, Nat.cast_zero, sub_zero]; field_simp; ring
  linarith [log_le_sum_inv_sub_succ hX]

private lemma sum_inv_sub_sq_ge {X : ℝ} {k : ℕ} (hX : (k : ℝ) < X) :
    (k : ℝ) / ((X + 1 - (k : ℝ)) * (X + 1)) ≤ ∑ i ∈ range k, 1 / (X - (i : ℝ)) ^ 2 := by
  have hstep : ∀ i ∈ range k,
      1 / (X + 1 - ((i + 1 : ℕ) : ℝ)) - 1 / (X + 1 - (i : ℝ)) ≤ 1 / (X - (i : ℝ)) ^ 2 := by
    intro i hi
    have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
    have hpos₁ : 0 < X - (i : ℝ) := by linarith
    have hpos₂ : 0 < X + 1 - (i : ℝ) := by linarith
    have hsub_eq : X + 1 - ((i + 1 : ℕ) : ℝ) = X - (i : ℝ) := by push_cast; ring
    have heq : 1 / (X + 1 - ((i + 1 : ℕ) : ℝ)) - 1 / (X + 1 - (i : ℝ)) =
        1 / ((X - (i : ℝ)) * (X + 1 - (i : ℝ))) := by
      rw [hsub_eq]; field_simp; ring
    rw [heq, one_div_le_one_div (mul_pos hpos₁ hpos₂) (sq_pos_of_pos hpos₁)]
    nlinarith
  calc (k : ℝ) / ((X + 1 - (k : ℝ)) * (X + 1))
      = 1 / (X + 1 - (k : ℝ)) - 1 / (X + 1 - ((0 : ℕ) : ℝ)) := by
        rw [Nat.cast_zero, sub_zero]
        have h1 : 0 < X + 1 - (k : ℝ) := by linarith
        have h2 : 0 < X + 1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        field_simp; ring
    _ = ∑ i ∈ range k, (1 / (X + 1 - ((i + 1 : ℕ) : ℝ)) - 1 / (X + 1 - (i : ℝ))) :=
        (sum_range_sub (fun i : ℕ ↦ 1 / (X + 1 - (i : ℝ))) k).symm
    _ ≤ ∑ i ∈ range k, 1 / (X - (i : ℝ)) ^ 2 := sum_le_sum hstep

private lemma quad_sum_scaled_ge {k : ℕ} {K : ℝ} (hk : 0 < k) (hK1 : 0 < K - 1)
    (hgap : 512 ≤ (k : ℝ) * (K - 1)) :
    (512 / 513) ^ 2 / ((k : ℝ) * K * (K - 1)) ≤
      ∑ i ∈ range k, 1 / ((k : ℝ) * K - (i : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK_pos : 0 < K := by linarith
  have hsq_lb := sum_inv_sub_sq_ge (X := (k : ℝ) * K) (k := k) (by nlinarith)
  have h1 : (k : ℝ) * K + 1 - (k : ℝ) ≤ (513 / 512) * ((k : ℝ) * (K - 1)) := by linarith
  have h2 : (k : ℝ) * K + 1 ≤ (513 / 512) * ((k : ℝ) * K) := by nlinarith
  have hden : ((k : ℝ) * K + 1 - (k : ℝ)) * ((k : ℝ) * K + 1) ≤
      (513 / 512) ^ 2 * ((k : ℝ) * (K - 1)) * ((k : ℝ) * K) := by
    calc ((k : ℝ) * K + 1 - (k : ℝ)) * ((k : ℝ) * K + 1)
        ≤ ((513 / 512) * ((k : ℝ) * (K - 1))) * ((513 / 512) * ((k : ℝ) * K)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (513 / 512) ^ 2 * ((k : ℝ) * (K - 1)) * ((k : ℝ) * K) := by ring
  refine le_trans ?_ hsq_lb
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  calc (512 / 513) ^ 2 * (((k : ℝ) * K + 1 - (k : ℝ)) * ((k : ℝ) * K + 1))
      ≤ (512 / 513) ^ 2 * ((513 / 512) ^ 2 * ((k : ℝ) * (K - 1)) * ((k : ℝ) * K)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (k : ℝ) * ((k : ℝ) * K * (K - 1)) := by ring

private lemma sum_inv_sub_cube_le {X : ℝ} {k : ℕ} (hX : (k : ℝ) + 1 ≤ X) :
    ∑ j ∈ range k, 1 / (X - (j : ℝ)) ^ 3 ≤
      (2 * X - (k : ℝ)) * (k : ℝ) / (2 * X ^ 2 * (X - (k : ℝ)) ^ 2) := by
  have hX_pos : 0 < X := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hXk_pos : 0 < X - (k : ℝ) := by linarith
  have hstep : ∀ j ∈ range k, 1 / (X - (j : ℝ)) ^ 3 ≤
      1 / (2 * (X - ((j + 1 : ℕ) : ℝ)) ^ 2) - 1 / (2 * (X - (j : ℝ)) ^ 2) := by
    intro j hj
    have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hj
    set u : ℝ := X - (j : ℝ)
    have hu1_pos : 0 < u - 1 := by dsimp only [u]; linarith
    have hu_pos : 0 < u := by linarith
    rw [show X - ((j + 1 : ℕ) : ℝ) = u - 1 by dsimp only [u]; push_cast; ring]
    have hdiff : 1 / (2 * (u - 1) ^ 2) - 1 / (2 * u ^ 2) - 1 / u ^ 3 =
        (3 * u - 2) / (2 * u ^ 3 * (u - 1) ^ 2) := by field_simp; ring
    have hnn : 0 ≤ (3 * u - 2) / (2 * u ^ 3 * (u - 1) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  calc ∑ j ∈ range k, 1 / (X - (j : ℝ)) ^ 3
      ≤ ∑ j ∈ range k,
          (1 / (2 * (X - ((j + 1 : ℕ) : ℝ)) ^ 2) - 1 / (2 * (X - (j : ℝ)) ^ 2)) :=
        sum_le_sum hstep
    _ = 1 / (2 * (X - (k : ℝ)) ^ 2) - 1 / (2 * (X - ((0 : ℕ) : ℝ)) ^ 2) :=
        sum_range_sub (fun j : ℕ ↦ 1 / (2 * (X - (j : ℝ)) ^ 2)) k
    _ = (2 * X - (k : ℝ)) * (k : ℝ) / (2 * X ^ 2 * (X - (k : ℝ)) ^ 2) := by
        rw [Nat.cast_zero, sub_zero]; field_simp; ring

private lemma ringChoose_add_eq_prod_mul {X u : ℝ} {k : ℕ} (hX : (k : ℝ) - 1 < X) :
    Ring.choose (X + u) k =
      (∏ i ∈ range k, (1 + u / (X - (i : ℝ)))) * Ring.choose X k := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast mem_range.mp hi
  have hXi : 0 < X - (i : ℝ) := by linarith
  field_simp; ring

private lemma main_quad_balance {s t K ε : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hK : 1 < K) (hε : 0 ≤ ε) :
    2 * ε * K * (s + t) / (K - 1) -
        (15 / 8) * (ε * K * (s + t) ^ 2 / (t * (K - 1))) -
        (15 / 8) * (ε * K * (s + t) ^ 2 / (s * (K - 1))) ≤
      -(3 / 2) * (ε * K * (s + t) ^ 2 / (min s t * (K - 1))) := by
  set S : ℝ := s + t
  set μ : ℝ := min s t
  set Mst : ℝ := max s t
  have hS_pos : 0 < S := by positivity
  have hK1_pos : 0 < K - 1 := by linarith
  have hμ_pos : 0 < μ := lt_min hs ht
  have hMst_pos : 0 < Mst := lt_max_of_lt_left hs
  have hsum_st : μ + Mst = S := min_add_max s t
  have hinv_st : 1 / t + 1 / s = 1 / μ + 1 / Mst := by
    rcases le_total s t with hst | hts <;> dsimp only [μ, Mst]
    · rw [min_eq_left hst, max_eq_right hst, add_comm]
    · rw [min_eq_right hts, max_eq_left hts]
  have hfactor : 2 * ε * K * S / (K - 1) -
      (15 / 8) * (ε * K * S ^ 2 / (t * (K - 1))) -
      (15 / 8) * (ε * K * S ^ 2 / (s * (K - 1))) +
      (3 / 2) * (ε * K * S ^ 2 / (μ * (K - 1))) =
      (ε * K * S ^ 2 / (K - 1)) * (2 / S - (3 / 8) * (1 / μ) - (15 / 8) * (1 / Mst)) := by
    have hts_sum : ε * K * S ^ 2 / (t * (K - 1)) + ε * K * S ^ 2 / (s * (K - 1)) =
        (ε * K * S ^ 2 / (K - 1)) * (1 / t + 1 / s) := by field_simp
    linarith [hts_sum, congrArg ((15 / 8) * (ε * K * S ^ 2 / (K - 1)) * ·) hinv_st,
      show 2 * ε * K * S / (K - 1) = (ε * K * S ^ 2 / (K - 1)) * (2 / S) by field_simp,
      show ε * K * S ^ 2 / (μ * (K - 1)) = (ε * K * S ^ 2 / (K - 1)) * (1 / μ) by field_simp]
  have hneg_coeff : 2 / S - (3 / 8) * (1 / μ) - (15 / 8) * (1 / Mst) ≤ 0 := by
    rw [← hsum_st]
    have hpos_den : 0 < 8 * μ * Mst * (μ + Mst) := by positivity
    have heq_num : 2 / (μ + Mst) - (3 / 8) * (1 / μ) - (15 / 8) * (1 / Mst) =
        -(3 * Mst ^ 2 + 2 * μ * Mst + 15 * μ ^ 2) / (8 * μ * Mst * (μ + Mst)) := by
      field_simp; ring
    rw [heq_num]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hpos_den.le
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ ε * K * S ^ 2 / (K - 1) by positivity) hneg_coeff]

private lemma prod_neg_shift_le_exp {t : ℕ} {K S ε δ : ℝ}
    (ht : 0 < t) (hK1 : 0 < K - 1) (hS : 0 < S) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_sq : δ ^ 2 = ε) (hδ_le : δ ≤ 1 / 64)
    (ht_gap : 512 ≤ (t : ℝ) * (K - 1))
    (hu_hi : 2 * (δ - ε) * (K * S) ≤ (t : ℝ) * (K - 1) / 8) :
    ∏ i ∈ range t, (1 + (-(2 * (δ - ε) * (K * S))) / ((t : ℝ) * K - (i : ℝ))) ≤
      Real.exp (-(2 * (δ - ε) * (K * S)) * Real.log (K / (K - 1)) +
        2 * δ * S / ((t : ℝ) * (K - 1)) -
        (15 / 8) * (ε * K * S ^ 2 / ((t : ℝ) * (K - 1)))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hK_pos : 0 < K := by linarith
  have hδ2_le : δ * δ ≤ (1 / 64) * δ := mul_le_mul_of_nonneg_right hδ_le hδ_pos.le
  have hδ_sub_pos : 0 < δ - ε := by linarith [show δ ^ 2 = δ * δ by ring, hδ_sq]
  set A : ℝ := (t : ℝ) * K
  set u : ℝ := 2 * (δ - ε) * (K * S)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hAt_sub : A - (t : ℝ) = (t : ℝ) * (K - 1) := by dsimp only [A]; ring
  have hexp_t : ∏ i ∈ range t, (1 + (-u) / (A - (i : ℝ))) =
      Real.exp (∑ i ∈ range t, Real.log (1 + (-u) / (A - (i : ℝ)))) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i hi ↦ ?_
    have hit : (i : ℝ) < (t : ℝ) := by exact_mod_cast mem_range.mp hi
    have h1 : u / (A - (i : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact (Real.exp_log (by rw [neg_div]; linarith)).symm
  rw [hexp_t]
  refine Real.exp_le_exp.mpr ?_
  have htaylor_t : ∑ i ∈ range t, Real.log (1 + (-u) / (A - (i : ℝ))) ≤
      -u * (∑ i ∈ range t, 1 / (A - (i : ℝ))) -
        (u ^ 2 / 2) * (∑ i ∈ range t, 1 / (A - (i : ℝ)) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have hit : (i : ℝ) < (t : ℝ) := by exact_mod_cast mem_range.mp hi
    have hAi_pos : 0 < A - (i : ℝ) := by linarith
    have hx_gt : -1 < (-u) / (A - (i : ℝ)) := by
      rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hAi_pos).mpr (by linarith)
    have hneg : (-u) / (A - (i : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hAi_pos.le
    have hcube_neg : ((-u) / (A - (i : ℝ))) ^ 3 ≤ 0 := by
      rw [show ((-u) / (A - (i : ℝ))) ^ 3 =
        ((-u) / (A - (i : ℝ))) * ((-u) / (A - (i : ℝ))) ^ 2 by ring]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
    linarith [log_one_add_le_cubic hx_gt,
      show ((-u) / (A - (i : ℝ))) - ((-u) / (A - (i : ℝ))) ^ 2 / 2 =
        -u * (1 / (A - (i : ℝ))) - (u ^ 2 / 2) * (1 / (A - (i : ℝ)) ^ 2) by rw [div_pow]; ring]
  have hlin_t : -u * (∑ i ∈ range t, 1 / (A - (i : ℝ))) ≤
      -u * Real.log (K / (K - 1)) + 2 * δ * S / ((t : ℝ) * (K - 1)) := by
    have hlb := log_sub_le_sum_inv_sub (X := A) (k := t) (by linarith)
    rw [show A / (A - (t : ℝ)) = K / (K - 1) by rw [hAt_sub]; dsimp only [A]; field_simp] at hlb
    have herr_eq : u * ((t : ℝ) / (A * (A - (t : ℝ)))) ≤ 2 * δ * S / ((t : ℝ) * (K - 1)) := by
      rw [hAt_sub]
      have h1 : u ≤ 2 * δ * K * S := by
        dsimp only [u]; linarith [show 0 < ε * (K * S) by positivity]
      calc u * ((t : ℝ) / (A * ((t : ℝ) * (K - 1))))
          ≤ (2 * δ * K * S) * ((t : ℝ) / (A * ((t : ℝ) * (K - 1)))) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * δ * S / ((t : ℝ) * (K - 1)) := by dsimp only [A]; field_simp
    have hmul := mul_le_mul_of_nonpos_left hlb (show -u ≤ 0 by linarith)
    have hexpand : -u * (Real.log (K / (K - 1)) - (t : ℝ) / (A * (A - (t : ℝ)))) =
        -u * Real.log (K / (K - 1)) + u * ((t : ℝ) / (A * (A - (t : ℝ)))) := by ring
    linarith
  have hquad_t : (15 / 8) * (ε * K * S ^ 2 / ((t : ℝ) * (K - 1))) ≤
      (u ^ 2 / 2) * (∑ i ∈ range t, 1 / (A - (i : ℝ)) ^ 2) := by
    have hsum_ge := quad_sum_scaled_ge ht hK1 ht_gap
    have hu2_ge : (63 / 64) ^ 2 * 2 * ε * K ^ 2 * S ^ 2 ≤ u ^ 2 / 2 := by
      have h63 : (63 / 64) * δ ≤ δ - ε := by linarith [show δ ^ 2 = δ * δ by ring, hδ_sq]
      have h2 : (63 / 64) * 2 * δ * (K * S) ≤ u := by
        dsimp only [u]
        calc (63 / 64) * 2 * δ * (K * S) = (2 * ((63 / 64) * δ)) * (K * S) := by ring
          _ ≤ (2 * (δ - ε)) * (K * S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      linarith [show (63 / 64) ^ 2 * 2 * ε * K ^ 2 * S ^ 2 =
        ((63 / 64) * 2 * δ * (K * S)) ^ 2 / 2 by rw [← hδ_sq]; ring]
    calc (15 / 8) * (ε * K * S ^ 2 / ((t : ℝ) * (K - 1)))
        ≤ ((63 / 64) ^ 2 * (512 / 513) ^ 2 * 2) * (ε * K * S ^ 2 / ((t : ℝ) * (K - 1))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((63 / 64) ^ 2 * 2 * ε * K ^ 2 * S ^ 2) *
            ((512 / 513) ^ 2 / ((t : ℝ) * K * (K - 1))) := by field_simp
      _ ≤ (u ^ 2 / 2) * (∑ i ∈ range t, 1 / (A - (i : ℝ)) ^ 2) :=
          mul_le_mul hu2_ge hsum_ge (by positivity) (by positivity)
  linarith

private lemma prod_pos_shift_le_exp {s : ℕ} {K S μ ε δ : ℝ}
    (hs : 0 < s) (hK1 : 0 < K - 1) (hS : 0 < S) (hμ_pos : 0 < μ) (hμ_le_s : μ ≤ (s : ℝ))
    (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_sq : δ ^ 2 = ε)
    (hs_gap : 512 ≤ (s : ℝ) * (K - 1))
    (hδKS_hi : δ * (K * S) ≤ (K - 1) * μ / 16) :
    ∏ j ∈ range s, (1 + (2 * δ * (K * S)) / ((s : ℝ) * K - (j : ℝ))) ≤
      Real.exp ((2 * δ * (K * S)) * Real.log (K / (K - 1)) -
        (15 / 8) * (ε * K * S ^ 2 / ((s : ℝ) * (K - 1))) +
        (1 / 4) * (ε * K * S ^ 2 / (μ * (K - 1)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hK_pos : 0 < K := by linarith
  set Bs : ℝ := (s : ℝ) * K
  set v : ℝ := 2 * δ * (K * S)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hBs_sub : Bs - (s : ℝ) = (s : ℝ) * (K - 1) := by dsimp only [Bs]; ring
  have hexp_s : ∏ j ∈ range s, (1 + v / (Bs - (j : ℝ))) =
      Real.exp (∑ j ∈ range s, Real.log (1 + v / (Bs - (j : ℝ)))) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun j hj ↦ ?_
    have hjs : (j : ℝ) < (s : ℝ) := by exact_mod_cast mem_range.mp hj
    have hBsj : 0 < Bs - (j : ℝ) := by linarith
    exact (Real.exp_log (by linarith [div_pos hv_pos hBsj])).symm
  rw [hexp_s]
  refine Real.exp_le_exp.mpr ?_
  have htaylor_s : ∑ j ∈ range s, Real.log (1 + v / (Bs - (j : ℝ))) ≤
      v * (∑ j ∈ range s, 1 / (Bs - (j : ℝ))) -
        (v ^ 2 / 2) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 2) +
        (v ^ 3 / 3) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 3) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have hjs : (j : ℝ) < (s : ℝ) := by exact_mod_cast mem_range.mp hj
    have hBsj_pos : 0 < Bs - (j : ℝ) := by linarith
    have hv_gt : -1 < v / (Bs - (j : ℝ)) := by linarith [div_pos hv_pos hBsj_pos]
    linarith [log_one_add_le_cubic hv_gt,
      show (v / (Bs - (j : ℝ))) - (v / (Bs - (j : ℝ))) ^ 2 / 2 +
          (v / (Bs - (j : ℝ))) ^ 3 / 3 =
        v * (1 / (Bs - (j : ℝ))) - (v ^ 2 / 2) * (1 / (Bs - (j : ℝ)) ^ 2) +
          (v ^ 3 / 3) * (1 / (Bs - (j : ℝ)) ^ 3) by rw [div_pow, div_pow]; ring]
  have hlin_s : v * (∑ j ∈ range s, 1 / (Bs - (j : ℝ))) ≤ v * Real.log (K / (K - 1)) := by
    have hub := sum_inv_sub_le_log (X := Bs) (k := s) (by linarith)
    rw [show Bs / (Bs - (s : ℝ)) = K / (K - 1) by rw [hBs_sub]; dsimp only [Bs]; field_simp] at hub
    exact mul_le_mul_of_nonneg_left hub hv_pos.le
  have hquad_s : (15 / 8) * (ε * K * S ^ 2 / ((s : ℝ) * (K - 1))) ≤
      (v ^ 2 / 2) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 2) := by
    have hsum_ge := quad_sum_scaled_ge hs hK1 hs_gap
    have hv2_eq : v ^ 2 / 2 = 2 * ε * K ^ 2 * S ^ 2 := by
      rw [← hδ_sq]; dsimp only [v]; ring
    calc (15 / 8) * (ε * K * S ^ 2 / ((s : ℝ) * (K - 1)))
        ≤ ((512 / 513) ^ 2 * 2) * (ε * K * S ^ 2 / ((s : ℝ) * (K - 1))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (v ^ 2 / 2) * ((512 / 513) ^ 2 / ((s : ℝ) * K * (K - 1))) := by
          rw [hv2_eq]; field_simp
      _ ≤ (v ^ 2 / 2) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hcube_s : (v ^ 3 / 3) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 3) ≤
      (1 / 4) * (ε * K * S ^ 2 / (μ * (K - 1))) := by
    have hcub_ub' : ∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 3 ≤
        1 / ((s : ℝ) ^ 2 * K * (K - 1) ^ 2) := by
      refine (sum_inv_sub_cube_le (X := Bs) (k := s) (by linarith)).trans ?_
      rw [hBs_sub]; dsimp only [Bs]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) ≤ (s : ℝ) ^ 4 * K * (K - 1) ^ 2 by positivity,
        show ((2 * ((s : ℝ) * K) - (s : ℝ)) * (s : ℝ)) * ((s : ℝ) ^ 2 * K * (K - 1) ^ 2) =
          1 * (2 * ((s : ℝ) * K) ^ 2 * ((s : ℝ) * (K - 1)) ^ 2) -
            (s : ℝ) ^ 4 * K * (K - 1) ^ 2 by ring]
    have hv3_eq : v ^ 3 / 3 = (8 / 3) * ε * δ * K ^ 3 * S ^ 3 := by
      dsimp only [v]; rw [← hδ_sq]; ring
    have hμs : μ * (K - 1) ≤ (s : ℝ) * (K - 1) := mul_le_mul_of_nonneg_right hμ_le_s hK1.le
    have hdiv1 : δ * (K * S) / ((s : ℝ) * (K - 1)) ≤ δ * (K * S) / (μ * (K - 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hμs
    have hdiv2 : ε * K * S ^ 2 / ((s : ℝ) * (K - 1)) ≤ ε * K * S ^ 2 / (μ * (K - 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hμs
    calc (v ^ 3 / 3) * (∑ j ∈ range s, 1 / (Bs - (j : ℝ)) ^ 3)
        ≤ ((8 / 3) * ε * δ * K ^ 3 * S ^ 3) * (1 / ((s : ℝ) ^ 2 * K * (K - 1) ^ 2)) := by
          rw [hv3_eq]; exact mul_le_mul_of_nonneg_left hcub_ub' (by positivity)
      _ = ((8 / 3) * (δ * (K * S) / ((s : ℝ) * (K - 1)))) *
            (ε * K * S ^ 2 / ((s : ℝ) * (K - 1))) := by field_simp
      _ ≤ ((8 / 3) * (δ * (K * S) / (μ * (K - 1)))) * (ε * K * S ^ 2 / (μ * (K - 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv1 (by norm_num)) hdiv2
            (by positivity) (by positivity)
      _ ≤ (1 / 4) * (ε * K * S ^ 2 / (μ * (K - 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          linarith [mul_comm μ (K - 1)]
  linarith

/-- Large-deviation upper bound on a perturbed product of two generalized binomial coefficients:
for positive integers `m, s, t`, `0 < α ≤ 1`, `(1 + α) * (s + t) ≤ m`, and
`2^10 / m^2 ≤ ε ≤ α^2 * min(s^2, t^2) / (2^10 * (s + t)^2)` (without needing the paper's extra
assumption `2^5 * α⁻¹ ≤ s + t`), shifting the two upper arguments from `s * m / (s + t)` and
`t * m / (s + t)` by `+2 * √ε * m` and `-(2 * √ε - 2 * ε) * m` multiplies the product by at most
`exp (-ε * (s + t))`. -/
theorem lem_binom_prod_bound {m s t : ℕ} {α ε : ℝ}
    (hm : 0 < m) (hs : 0 < s) (ht : 0 < t)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hm_lo : (1 + α) * ((s : ℝ) + (t : ℝ)) ≤ (m : ℝ))
    (hε_lo : 2 ^ 10 / (m : ℝ) ^ 2 ≤ ε)
    (hε_hi : ε ≤ α ^ 2 * min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) / (2 ^ 10 * ((s : ℝ) + (t : ℝ)) ^ 2)) :
    Ring.choose (((t : ℝ) / ((s : ℝ) + (t : ℝ)) - 2 * Real.sqrt ε + 2 * ε) * (m : ℝ)) t *
      Ring.choose (((s : ℝ) / ((s : ℝ) + (t : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ)) s ≤
      Real.exp (-ε * ((s : ℝ) + (t : ℝ))) *
        Ring.choose ((s : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) s *
        Ring.choose ((t : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) t := by
  set S : ℝ := (s : ℝ) + (t : ℝ)
  set K : ℝ := (m : ℝ) / S
  set μ : ℝ := min (s : ℝ) (t : ℝ)
  set δ : ℝ := Real.sqrt ε
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_pos : 0 < S := by positivity
  have hμ_pos : 0 < μ := lt_min hs_pos ht_pos
  have hμ_le_s : μ ≤ (s : ℝ) := min_le_left _ _
  have hμ_le_t : μ ≤ (t : ℝ) := min_le_right _ _
  have h2μ_le_S : 2 * μ ≤ S := by
    dsimp only [S, μ]
    linarith [min_le_left (s : ℝ) (t : ℝ), min_le_right (s : ℝ) (t : ℝ)]
  have hm_eq : (m : ℝ) = K * S := (div_mul_cancel₀ (m : ℝ) hS_pos.ne').symm
  have hK_lo : 1 + α ≤ K := (le_div_iff₀ hS_pos).mpr hm_lo
  have hK1_pos : 0 < K - 1 := by linarith
  have hK_pos : 0 < K := by linarith
  have hαK_le : α * K ≤ 2 * (K - 1) := by
    have h1 : α * (K - 1) ≤ 1 * (K - 1) := mul_le_mul_of_nonneg_right hα₁ hK1_pos.le
    linarith
  have hmin_sq : min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) = μ ^ 2 := by
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts <;> dsimp only [μ]
    · rw [min_eq_left (pow_le_pow_left₀ hs_pos.le hst 2), min_eq_left hst]
    · rw [min_eq_right (pow_le_pow_left₀ ht_pos.le hts 2), min_eq_right hts]
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε_pos
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hδm_lo : 32 ≤ δ * (m : ℝ) := by
    have hsq : (32 / (m : ℝ)) ^ 2 ≤ δ ^ 2 := by rw [hδ_sq]; convert hε_lo using 1; ring
    exact (div_le_iff₀ hm_pos).mp (abs_le_of_sq_le_sq' hsq hδ_pos.le).2
  have hδ_hi : δ ≤ α * μ / (32 * S) := by
    have hsq : δ ^ 2 ≤ (α * μ / (32 * S)) ^ 2 := by
      rw [hδ_sq]; rw [hmin_sq] at hε_hi; convert hε_hi using 1; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hδS_hi : δ * S ≤ α * μ / 32 := by
    have h := mul_le_mul_of_nonneg_right hδ_hi hS_pos.le
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hS_pos.ne'] at h
  have hδ_le_inv64 : δ ≤ 1 / 64 := by
    have hαμ : α * μ ≤ μ := by simpa using mul_le_mul_of_nonneg_right hα₁ hμ_pos.le
    have hS64 : δ * S ≤ S * (1 / 64) := by linarith
    exact le_of_mul_le_mul_right (by rwa [mul_comm S] at hS64) hS_pos
  have hδm_hi : δ * (m : ℝ) ≤ (K - 1) * μ / 16 := by
    calc δ * (m : ℝ) = (δ * S) * K := by rw [hm_eq]; ring
      _ ≤ (α * μ / 32) * K := mul_le_mul_of_nonneg_right hδS_hi hK_pos.le
      _ = (α * K) * μ / 32 := by ring
      _ ≤ (2 * (K - 1)) * μ / 32 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαK_le hμ_pos.le) (by norm_num)
      _ = (K - 1) * μ / 16 := by ring
  have hK1μ_lo : 512 ≤ (K - 1) * μ := by linarith
  have ht_gap : 512 ≤ (t : ℝ) * (K - 1) := by
    calc (512 : ℝ) ≤ (K - 1) * μ := hK1μ_lo
      _ ≤ (K - 1) * (t : ℝ) := mul_le_mul_of_nonneg_left hμ_le_t hK1_pos.le
      _ = (t : ℝ) * (K - 1) := mul_comm _ _
  have hs_gap : 512 ≤ (s : ℝ) * (K - 1) := by
    calc (512 : ℝ) ≤ (K - 1) * μ := hK1μ_lo
      _ ≤ (K - 1) * (s : ℝ) := mul_le_mul_of_nonneg_left hμ_le_s hK1_pos.le
      _ = (s : ℝ) * (K - 1) := mul_comm _ _
  have hδKS_hi : δ * (K * S) ≤ (K - 1) * μ / 16 := by rwa [← hm_eq]
  have hu_hi : 2 * (δ - ε) * (K * S) ≤ (t : ℝ) * (K - 1) / 8 := by
    have h1 : 2 * (δ - ε) * (K * S) ≤ 2 * (δ * (K * S)) := by
      linarith [show 0 < ε * (K * S) by positivity]
    have h2 : (K - 1) * μ ≤ (t : ℝ) * (K - 1) := by
      rw [mul_comm (t : ℝ)]; exact mul_le_mul_of_nonneg_left hμ_le_t hK1_pos.le
    linarith
  have hAt_eq : (t : ℝ) * (m : ℝ) / S = (t : ℝ) * K := by rw [hm_eq]; field_simp
  have hBs_eq : (s : ℝ) * (m : ℝ) / S = (s : ℝ) * K := by rw [hm_eq]; field_simp
  have harg_t : ((t : ℝ) / S - 2 * δ + 2 * ε) * (m : ℝ) =
      (t : ℝ) * K + (-(2 * (δ - ε) * (K * S))) := by rw [hm_eq]; field_simp; ring
  have harg_s : ((s : ℝ) / S + 2 * δ) * (m : ℝ) =
      (s : ℝ) * K + 2 * δ * (K * S) := by rw [hm_eq]; field_simp
  have ht_arg_gt : (t : ℝ) - 1 < (t : ℝ) * K := by
    linarith [show (t : ℝ) * K - (t : ℝ) = (t : ℝ) * (K - 1) by ring]
  have hs_arg_gt : (s : ℝ) - 1 < (s : ℝ) * K := by
    linarith [show (s : ℝ) * K - (s : ℝ) = (s : ℝ) * (K - 1) by ring]
  rw [harg_t, harg_s, hBs_eq, hAt_eq, ringChoose_add_eq_prod_mul ht_arg_gt,
    ringChoose_add_eq_prod_mul hs_arg_gt]
  have hrearr :
      ((∏ i ∈ range t, (1 + (-(2 * (δ - ε) * (K * S))) / ((t : ℝ) * K - (i : ℝ)))) *
          Ring.choose ((t : ℝ) * K) t) *
        ((∏ j ∈ range s, (1 + (2 * δ * (K * S)) / ((s : ℝ) * K - (j : ℝ)))) *
          Ring.choose ((s : ℝ) * K) s) =
      ((∏ i ∈ range t, (1 + (-(2 * (δ - ε) * (K * S))) / ((t : ℝ) * K - (i : ℝ)))) *
        (∏ j ∈ range s, (1 + (2 * δ * (K * S)) / ((s : ℝ) * K - (j : ℝ))))) *
        (Ring.choose ((s : ℝ) * K) s * Ring.choose ((t : ℝ) * K) t) := by ring
  rw [hrearr, mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (ringChoose_nonneg hs_arg_gt.le) (ringChoose_nonneg ht_arg_gt.le))
  have hpt := prod_neg_shift_le_exp ht hK1_pos hS_pos hε_pos hδ_pos hδ_sq hδ_le_inv64 ht_gap hu_hi
  have hps := prod_pos_shift_le_exp hs hK1_pos hS_pos hμ_pos hμ_le_s hε_pos hδ_pos hδ_sq
    hs_gap hδKS_hi
  refine (mul_le_mul hpt hps (Finset.prod_nonneg fun j hj ↦ by
    have hjs : (j : ℝ) < (s : ℝ) := by exact_mod_cast mem_range.mp hj
    have hBsj : 0 < (s : ℝ) * K - (j : ℝ) := by linarith
    positivity) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin_comb : -(2 * (δ - ε) * (K * S)) * Real.log (K / (K - 1)) +
      (2 * δ * (K * S)) * Real.log (K / (K - 1)) ≤ 2 * ε * K * S / (K - 1) := by
    have huv : -(2 * (δ - ε) * (K * S)) * Real.log (K / (K - 1)) +
        (2 * δ * (K * S)) * Real.log (K / (K - 1)) =
        (2 * ε * K * S) * Real.log (K / (K - 1)) := by ring
    have hlog_K : Real.log (K / (K - 1)) ≤ 1 / (K - 1) := by
      rw [show K / (K - 1) = 1 + (K - 1)⁻¹ by field_simp; ring]
      exact (le_div_iff₀' hK1_pos).mpr (mul_log_one_add_inv_le_one hK1_pos)
    rw [huv, div_eq_mul_one_div (2 * ε * K * S) (K - 1)]
    exact mul_le_mul_of_nonneg_left hlog_K (by positivity)
  have herr_lin : 2 * δ * S / ((t : ℝ) * (K - 1)) ≤
      (1 / 4) * (ε * K * S ^ 2 / (μ * (K - 1))) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hμ_le_t hK1_pos.le)).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : 32 * δ ≤ ε * K * S := by
      calc 32 * δ ≤ (δ * (m : ℝ)) * δ := mul_le_mul_of_nonneg_right hδm_lo hδ_pos.le
        _ = ε * K * S := by rw [hm_eq, ← hδ_sq]; ring
    have h3 : (32 * δ) * S ≤ (ε * K * S) * S := mul_le_mul_of_nonneg_right h2 hS_pos.le
    linarith [show (32 * δ) * S = 16 * (2 * δ * S) by ring,
      show (ε * K * S) * S = ε * K * S ^ 2 by ring,
      show 0 ≤ ε * K * S ^ 2 by positivity]
  have hmain_quad : 2 * ε * K * S / (K - 1) -
      (15 / 8) * (ε * K * S ^ 2 / ((t : ℝ) * (K - 1))) -
      (15 / 8) * (ε * K * S ^ 2 / ((s : ℝ) * (K - 1))) ≤
      -(3 / 2) * (ε * K * S ^ 2 / (μ * (K - 1))) :=
    main_quad_balance hs_pos ht_pos (by linarith) hε_pos.le
  have hfinal_step : -(ε * K * S ^ 2 / (μ * (K - 1))) ≤ -ε * S := by
    have hμK_le : μ * (K - 1) ≤ K * S := by
      calc μ * (K - 1) ≤ S * (K - 1) := mul_le_mul_of_nonneg_right (by linarith) hK1_pos.le
        _ ≤ S * K := mul_le_mul_of_nonneg_left (by linarith) hS_pos.le
        _ = K * S := mul_comm _ _
    have h1 : 1 ≤ K * S / (μ * (K - 1)) := (one_le_div (by positivity)).mpr hμK_le
    have h2 : ε * S ≤ ε * K * S ^ 2 / (μ * (K - 1)) := by
      calc ε * S = (ε * S) * 1 := (mul_one _).symm
        _ ≤ (ε * S) * (K * S / (μ * (K - 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε * K * S ^ 2 / (μ * (K - 1)) := by ring
    rw [neg_mul]
    exact neg_le_neg h2
  linarith

private lemma bernoulli_block_le_prod {X u c : ℝ} (n : ℕ) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hX : (n : ℝ) ≤ X) (hc_le : c ≤ u / X) :
    1 + (n : ℝ) * c ≤ ∏ j ∈ range n, (1 + u / (X - (j : ℝ))) := by
  have hb := one_add_mul_le_pow (a := c) (by linarith) n
  refine hb.trans ?_
  have hconst : (1 + c) ^ n = ∏ _j ∈ range n, (1 + c) := by rw [prod_const, card_range]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _j _hj ↦ by linarith) fun j hj ↦ ?_
  have hlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast mem_range.mp hj
  have hpos : 0 < X - (j : ℝ) := by linarith
  have hdiv : u / X ≤ u / (X - (j : ℝ)) :=
    div_le_div_of_nonneg_left hu hpos (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity])
  linarith

/-- Counterexample on genuine `ℕ` and `ℝ` carriers (`m = 2050`, `s = 1024`, `t = 1`, `α = 1`, and
`ε = 2^10 * min(s^2, t^2) / ((s + t)^2 * m^2)`) showing that all hypotheses of the unadjusted
binomial product lemma hold while its inequality fails strictly. -/
theorem not_lem_binom_prod_bound_paper_lo :
    ∃ (m s t : ℕ) (α ε : ℝ),
      0 < m ∧ 0 < s ∧ 0 < t ∧
      0 < α ∧ α ≤ 1 ∧
      (1 + α) * ((s : ℝ) + (t : ℝ)) ≤ (m : ℝ) ∧
      2 ^ 5 * α⁻¹ ≤ (s : ℝ) + (t : ℝ) ∧
      0 < ε ∧
      2 ^ 10 * min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) / (((s : ℝ) + (t : ℝ)) ^ 2 * (m : ℝ) ^ 2) ≤ ε ∧
      ε ≤ α ^ 2 * min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) / (2 ^ 10 * ((s : ℝ) + (t : ℝ)) ^ 2) ∧
      Real.exp (-ε * ((s : ℝ) + (t : ℝ))) *
          Ring.choose ((s : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) s *
          Ring.choose ((t : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) t <
        Ring.choose (((t : ℝ) / ((s : ℝ) + (t : ℝ)) - 2 * Real.sqrt ε + 2 * ε) * (m : ℝ)) t *
          Ring.choose (((s : ℝ) / ((s : ℝ) + (t : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ)) s := by
  let δ : ℝ := 32 / (1025 * 2050)
  refine ⟨2050, 1024, 1, 1, δ ^ 2, by decide, by decide, by decide, by norm_num, le_rfl,
    by norm_num, by norm_num, by positivity, by norm_num [δ], by norm_num [δ], ?_⟩
  push_cast
  have hsqrt : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq (by positivity)
  rw [hsqrt]
  have hexp_le : Real.exp (-(δ ^ 2) * (1024 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num [δ])
  rw [show (1024 : ℝ) * 2050 / (1024 + 1) = 2048 by norm_num,
    show (1 : ℝ) * 2050 / (1024 + 1) = 2 by norm_num,
    show ((1024 : ℝ) / (1024 + 1) + 2 * δ) * 2050 = 2048 + 64 / 1025 by norm_num [δ],
    Ring.choose_one_right, Ring.choose_one_right]
  have ht_gt : 2 * (993 / 1025 : ℝ) < (1 / (1024 + 1) - 2 * δ + 2 * δ ^ 2) * 2050 := by
    norm_num [δ]
  have hc_pos : 0 < Ring.choose (2048 : ℝ) 1024 := ringChoose_pos (by norm_num)
  refine lt_of_le_of_lt (show Real.exp (-(δ ^ 2) * (1024 + 1)) * Ring.choose (2048 : ℝ) 1024 * 2 ≤
      Ring.choose (2048 : ℝ) 1024 * 2 by nlinarith) ?_
  have hs_ratio : (1041 / 1025 : ℝ) * (3139 / 3075 : ℝ) * Ring.choose (2048 : ℝ) 1024 ≤
      Ring.choose (2048 + 64 / 1025 : ℝ) 1024 := by
    rw [ringChoose_add_eq_prod_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ hc_pos.le
    change _ ≤ ∏ j ∈ range (512 + 512), _
    rw [prod_range_add]
    have hb1 : (1041 / 1025 : ℝ) ≤ ∏ j ∈ range 512, (1 + (64 / 1025 : ℝ) / (2048 - (j : ℝ))) := by
      have h := bernoulli_block_le_prod (X := 2048) (u := 64 / 1025) (c := 1 / (32 * 1025))
        512 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) + (512 : ℝ) * (1 / (32 * 1025)) = 1041 / 1025 by norm_num]
    have hb2 : (3139 / 3075 : ℝ) ≤
        ∏ k ∈ range 512, (1 + (64 / 1025 : ℝ) / (2048 - ((512 + k : ℕ) : ℝ))) := by
      have h := bernoulli_block_le_prod (X := 1536) (u := 64 / 1025) (c := 1 / (24 * 1025))
        512 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have heq_prod : ∏ k ∈ range 512, (1 + (64 / 1025 : ℝ) / (1536 - (k : ℝ))) =
          ∏ k ∈ range 512, (1 + (64 / 1025 : ℝ) / (2048 - ((512 + k : ℕ) : ℝ))) :=
        prod_congr rfl fun _ _ ↦ by push_cast; ring_nf
      rw [heq_prod] at h
      linarith [show (1 : ℝ) + (512 : ℝ) * (1 / (24 * 1025)) = 3139 / 3075 by norm_num]
    exact mul_le_mul hb1 hb2 (by norm_num) (by linarith)
  have hnum : (2 : ℝ) < 2 * (993 / 1025) * ((1041 / 1025) * (3139 / 3075)) := by norm_num
  nlinarith

end Papers.arxiv_2108_06253
