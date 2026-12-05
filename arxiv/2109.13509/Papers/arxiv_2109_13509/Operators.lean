module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevi\u{c} functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Mittag-Leffler Linear Operator and Classical Specializations

Formalizes the introductory series identities, the Elhaddad et al. Mittag-Leffler linear operator
$\mathcal{E}^m_{\lambda,\alpha,\beta} : \mathcal{A} \to \mathcal{A}$, its differential and
`dslope` recurrences on `Metric.ball (0 : ℂ) 1`, its specializations to the Al-Oboudi operator,
the Sălăgean differential operator, and Hadamard convolution with $\mathbb{E}_{\alpha,\beta}$,
and a divergence counterexample on the imaginary axis $\alpha = i$. Proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2109_13509.isNormalizedAnalytic_hasSum_tail`,
  `Papers.arxiv_2109_13509.isNormalizedAnalytic_eq_add_tsum_tail`,
  `Papers.arxiv_2109_13509.hasSum_mittagLefflerOne_series`,
  `Papers.arxiv_2109_13509.hasSum_mittagLeffler_series`: normalized analytic power series on the
  unit disc and Mittag-Leffler special-function series bridges.
- `Papers.arxiv_2109_13509.mittagLefflerMultiplier`,
  `Papers.arxiv_2109_13509.mittagLefflerOp`: coefficient multiplier and Mittag-Leffler linear
  operator $\mathcal{E}^m_{\lambda,\alpha,\beta}$.
- `Papers.arxiv_2109_13509.gamma_arg_ne_neg_nat_of_re_pos`,
  `Papers.arxiv_2109_13509.gamma_ne_zero_of_poleFree`,
  `Papers.arxiv_2109_13509.hasSum_mittagLefflerOp`,
  `Papers.arxiv_2109_13509.mittagLefflerOp_eq_add_tsum`,
  `Papers.arxiv_2109_13509.differentiableOn_mittagLefflerOp`,
  `Papers.arxiv_2109_13509.taylorCoeffZero_mittagLefflerOp`,
  `Papers.arxiv_2109_13509.isNormalizedAnalytic_mittagLefflerOp`: pole-freeness, disc
  convergence, analyticity, and $\mathcal{A}$-preservation when `0 < α.re ∨ α = 0` and
  `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`.
- `Papers.arxiv_2109_13509.mittagLefflerOp_succ`,
  `Papers.arxiv_2109_13509.dslope_mittagLefflerOp_succ`: differential and `dslope` recurrences.
- `Papers.arxiv_2109_13509.alOboudiOp`, `Papers.arxiv_2109_13509.salageanOp`,
  `Papers.arxiv_2109_13509.normalizedMittagLefflerFun`,
  `Papers.arxiv_2109_13509.mittagLefflerOp_zero_eq_hadamardProd`: operator specializations.
- `Papers.arxiv_2109_13509.not_summable_mittagLeffler_series_imag_axis`: divergence at
  `z = 1 / 2` when `α = I` (`α.re = 0`), `β = 1`, and `f(z) = z / (1 - z)`.

## Source correspondence

In `main.tex` (`arXiv:2109.13509v1`, Section 1, lines 81–111):
- `\eqref{aa}` (lines 81–85): `isNormalizedAnalytic_hasSum_tail`,
  `isNormalizedAnalytic_eq_add_tsum_tail`.
- `\eqref{eq:mıttag}`, `\eqref{eq:wiman}` (lines 87–95): `hasSum_mittagLefflerOne_series`,
  `hasSum_mittagLeffler_series`.
- `\eqref{eq:sri-tom}` (lines 97–101): `mittagLefflerMultiplier`, `mittagLefflerOp`,
  `hasSum_mittagLefflerOp`, `hasSum_mittagLefflerOp_tail`, `mittagLefflerOp_eq_add_tsum`,
  `isNormalizedAnalytic_mittagLefflerOp`.
- `\eqref{eq:recurrence}` (lines 102–105): `mittagLefflerMultiplier_succ_eq`,
  `mittagLefflerOp_succ`, `dslope_mittagLefflerOp_succ`.
- Specializations 1–3 (lines 106–111): `alOboudiOp`, `mittagLefflerOp_zero_zero_one_eqOn`,
  `alOboudiOp_zero_eqOn`, `alOboudiOp_succ`, `salageanOp`, `salageanOp_zero_eqOn`,
  `salageanOp_one_eq`, `dslope_salageanOp_one_eq`, `normalizedMittagLefflerFun`,
  `hasSum_normalizedMittagLefflerFun`, `normalizedMittagLefflerFun_eq_add_tsum`,
  `isNormalizedAnalytic_normalizedMittagLefflerFun`, `mittagLefflerOp_zero_eq_hadamardProd`.

## Formalization Notes

- On lines 100–101 of `main.tex` (`arXiv:2109.13509v1`), the
  parameter condition for `\eqref{eq:sri-tom}` writes $\mathrm{Re}(\alpha) > 0$,
  $\mathrm{Re}(\beta) > 0$, and when $\mathrm{Re}(\alpha) = 0$, then $\beta \neq 0$. At
  $\alpha = i$ ($\mathrm{Re}(\alpha) = 0$) and $\beta = 1 \neq 0$,
  $|\Gamma(i(n - 1) + 1)| = \sqrt{\pi(n - 1) / \sinh(\pi(n - 1))}$ decays like
  $\sqrt{2\pi n}\,e^{-\pi n / 2}$, so `\eqref{eq:sri-tom}` for $f(z) = z / (1 - z) \in \mathcal{A}$
  diverges at $z = 1 / 2 \in \mathbb{D}$ (`not_summable_mittagLeffler_series_imag_axis`); also, if
  the $\mathrm{Re}(\alpha) = 0$ clause is read disjunctively as relaxing $\mathrm{Re}(\beta) > 0$
  to $\beta \neq 0$, negative-integer poles $\beta \in -\mathbb{N}_{>0}$ of $\Gamma(\beta)$ arise.
  The sharp hypothesis enforced across `hasSum_mittagLefflerOp`,
  `isNormalizedAnalytic_mittagLefflerOp`, `mittagLefflerOp_succ`, and the Section 2–4 theorems is
  `(0 < α.re ∨ α = 0)` together with `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)` (derived from
  `0 < β.re` in `gamma_arg_ne_neg_nat_of_re_pos`, yielding nonvanishing denominators in
  `gamma_ne_zero_of_poleFree`).
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### Normalized Analytic Taylor Series and Mittag-Leffler Special Functions -/

/-- Tail Taylor series $\sum_{k=0}^\infty a_{k+2} z^{k+2} = f(z) - z$ on $\mathbb{D}$ for
$f \in \mathcal{A}$. -/
theorem isNormalizedAnalytic_hasSum_tail {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffZero f (k + 2) * z ^ (k + 2)) (f z - z) := by
  have h := (hasSum_nat_add_iff' 2).mpr (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
  simpa [Finset.sum_range_succ, hf.map_zero, hf.deriv_zero] using h
/-- Normalized Taylor expansion $f(z) = z + \sum_{k=0}^\infty a_{k+2} z^{k+2}$ on $\mathbb{D}$
for $f \in \mathcal{A}$. -/
theorem isNormalizedAnalytic_eq_add_tsum_tail {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = z + ∑' k : ℕ, taylorCoeffZero f (k + 2) * z ^ (k + 2) := by
  rw [(isNormalizedAnalytic_hasSum_tail hf hz).tsum_eq]; ring
/-- Pole-freeness and series convergence for `Complex.mittagLefflerOne α z` when `0 < α.re`. -/
theorem hasSum_mittagLefflerOne_series {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    (∀ n : ℕ, Complex.Gamma (α * (n : ℂ) + 1) ≠ 0) ∧
      HasSum (fun n : ℕ ↦ z ^ n / Complex.Gamma (α * (n : ℂ) + 1))
        (Complex.mittagLefflerOne α z) := by
  refine ⟨fun n ↦ Complex.Gamma_ne_zero_of_re_pos ?_,
    Complex.mittagLefflerOne_def α z ▸ Complex.hasSum_mittagLeffler hα 1 z⟩
  rw [show (α * (n : ℂ) + 1).re = α.re * (n : ℝ) + 1 by simp]; positivity
/-- Pole-freeness and Wiman series convergence for `Complex.mittagLeffler α β z` when `0 < α.re`
and `0 < β.re`. -/
theorem hasSum_mittagLeffler_series {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (z : ℂ) :
    (∀ n : ℕ, Complex.Gamma (α * (n : ℂ) + β) ≠ 0) ∧
      HasSum (fun n : ℕ ↦ z ^ n / Complex.Gamma (α * (n : ℂ) + β))
        (Complex.mittagLeffler α β z) := by
  refine ⟨fun n ↦ Complex.Gamma_ne_zero_of_re_pos ?_, Complex.hasSum_mittagLeffler hα β z⟩
  rw [show (α * (n : ℂ) + β).re = α.re * (n : ℝ) + β.re by simp]
  linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]

/-! ### Elhaddad et al. Mittag-Leffler Linear Operator -/

/-- Coefficient multiplier sequence for $\mathcal{E}^m_{\lambda,\alpha,\beta}$. -/
noncomputable def mittagLefflerMultiplier (m : ℕ) (lam : ℝ) (α β : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 => (Complex.Gamma β * (1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m) /
      Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β)
/-- Unapplied definitional equation for `mittagLefflerMultiplier`. -/
theorem mittagLefflerMultiplier_def (m : ℕ) (lam : ℝ) (α β : ℂ) :
    mittagLefflerMultiplier m lam α β = fun
      | 0 => 0
      | 1 => 1
      | k + 2 => (Complex.Gamma β * (1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m) /
          Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β) := by ext (_ | _ | _) <;> rfl
/-- Origin multiplier value `mittagLefflerMultiplier m lam α β 0 = 0`. -/
@[simp, grind =] theorem mittagLefflerMultiplier_zero (m : ℕ) (lam : ℝ) (α β : ℂ) :
    mittagLefflerMultiplier m lam α β 0 = 0 := by rfl
/-- First-degree multiplier value `mittagLefflerMultiplier m lam α β 1 = 1`. -/
@[simp, grind =] theorem mittagLefflerMultiplier_one (m : ℕ) (lam : ℝ) (α β : ℂ) :
    mittagLefflerMultiplier m lam α β 1 = 1 := by rfl
/-- Higher-degree multiplier formula at index `k + 2`. -/
@[simp, grind =] theorem mittagLefflerMultiplier_add_two (m : ℕ) (lam : ℝ) (α β : ℂ) (k : ℕ) :
    mittagLefflerMultiplier m lam α β (k + 2) =
      (Complex.Gamma β * (1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m) /
        Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β) := by rfl
/-- Step recurrence in the iteration order `m` for `mittagLefflerMultiplier`. -/
theorem mittagLefflerMultiplier_succ_eq (m : ℕ) (lam : ℝ) (α β : ℂ) (n : ℕ) :
    mittagLefflerMultiplier (m + 1) lam α β n =
      ((1 - (lam : ℂ)) + (lam : ℂ) * (n : ℂ)) * mittagLefflerMultiplier m lam α β n := by
  match n with
  | 0 | 1 => simp
  | k + 2 => simp only [mittagLefflerMultiplier_add_two, pow_succ]; push_cast; ring
/-- The Mittag-Leffler linear operator $\mathcal{E}^m_{\lambda,\alpha,\beta} f$. -/
noncomputable def mittagLefflerOp (m : ℕ) (lam : ℝ) (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, mittagLefflerMultiplier m lam α β n * taylorCoeffZero f n * z ^ n
/-- Unapplied definitional equation for `mittagLefflerOp`. -/
theorem mittagLefflerOp_def (m : ℕ) (lam : ℝ) (α β : ℂ) (f : ℂ → ℂ) :
    mittagLefflerOp m lam α β f =
      fun z ↦ ∑' n : ℕ, mittagLefflerMultiplier m lam α β n * taylorCoeffZero f n * z ^ n := by
  rfl
/-- Pointwise evaluation formula for `mittagLefflerOp`. -/
@[grind =] theorem mittagLefflerOp_apply (m : ℕ) (lam : ℝ) (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    mittagLefflerOp m lam α β f z =
      ∑' n : ℕ, mittagLefflerMultiplier m lam α β n * taylorCoeffZero f n * z ^ n := by rfl
/-- The Mittag-Leffler linear operator vanishes at the origin for every function `f`. -/
@[simp] theorem mittagLefflerOp_zero_arg (m : ℕ) (lam : ℝ) (α β : ℂ) (f : ℂ → ℂ) :
    mittagLefflerOp m lam α β f 0 = 0 := by
  rw [mittagLefflerOp_apply, tsum_eq_single 0]; · simp
  exact fun n hn ↦ by simp [zero_pow hn]
/-- The Mittag-Leffler linear operator fixes the identity function pointwise. -/
@[simp] theorem mittagLefflerOp_id (m : ℕ) (lam : ℝ) (α β : ℂ) (z : ℂ) :
    mittagLefflerOp m lam α β id z = z := by
  rw [mittagLefflerOp_apply, tsum_eq_single 1]; · simp
  intro n hn; match n with
  | 0 => simp
  | 1 => exact absurd rfl hn
  | k + 2 =>
    have hd : iteratedDeriv (k + 2) (id : ℂ → ℂ) 0 = 0 := by
      rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) from deriv_id'',
        iteratedDeriv_const]; simp
    simp [taylorCoeffZero_def, hd]

/-! ### Pole-Freeness and Power-Series Convergence on the Unit Disc -/

/-- When `0 < α.re ∨ α = 0` and `0 < β.re`, `α * n + β` avoids $-\mathbb{N}$ and
`Complex.Gamma (α * n + β) ≠ 0`. -/
theorem gamma_arg_ne_neg_nat_of_re_pos {α β : ℂ} (hα : 0 < α.re ∨ α = 0) (hβ : 0 < β.re) :
    (∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) ∧
      ∀ n : ℕ, Complex.Gamma (α * (n : ℂ) + β) ≠ 0 := by
  have hre : ∀ n : ℕ, 0 < (α * (n : ℂ) + β).re := fun n ↦ by
    rcases hα with hα_pos | rfl
    · rw [show (α * (n : ℂ) + β).re = α.re * (n : ℝ) + β.re by simp]
      linarith [mul_nonneg hα_pos.le (Nat.cast_nonneg (α := ℝ) n)]
    · simpa using hβ
  refine ⟨fun n k hEq ↦ ?_, fun n ↦ Complex.Gamma_ne_zero_of_re_pos (hre n)⟩
  have h1 := hre n; rw [hEq] at h1
  simp only [neg_re, natCast_re, Right.neg_pos_iff] at h1
  exact (Nat.cast_nonneg (α := ℝ) k).not_gt h1
/-- Under `∀ n k : ℕ, α * n + β ≠ -k`, both `Complex.Gamma β` and every
`Complex.Gamma (α * n + β)` are nonzero. -/
theorem gamma_ne_zero_of_poleFree {α β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) :
    Complex.Gamma β ≠ 0 ∧ ∀ n : ℕ, Complex.Gamma (α * (n : ℂ) + β) ≠ 0 := by
  have hall : ∀ n : ℕ, Complex.Gamma (α * (n : ℂ) + β) ≠ 0 := fun n hzero ↦ by
    obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp hzero; exact hβ n k hk
  exact ⟨by simpa using hall 0, hall⟩
private noncomputable def opKernel (m : ℕ) (lam : ℝ) (α β z : ℂ) : ℂ :=
  ∑' n : ℕ, mittagLefflerMultiplier m lam α β n * z ^ n
private lemma norm_one_add_mul_lam_pow_le (m : ℕ) (lam : ℝ) (k : ℕ) :
    ‖(1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m‖ ≤
      (1 + |lam|) ^ m * (((k + 2 : ℕ) : ℝ) ^ m) := by
  rw [norm_pow, ← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  calc ‖(1 : ℂ) + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)‖
      ≤ ‖(1 : ℂ)‖ + ‖((k + 1 : ℕ) : ℂ) * (lam : ℂ)‖ := norm_add_le _ _
    _ = 1 + ((k + 1 : ℕ) : ℝ) * |lam| := by
        rw [norm_one, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (1 + |lam|) * ((k + 2 : ℕ) : ℝ) := by
        push_cast; nlinarith [abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
private lemma summable_norm_opKernel_term (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖mittagLefflerMultiplier m lam α β n * z ^ n‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [← summable_nat_add_iff 2]; rcases hα with hα_pos | rfl
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Complex.summable_pow_div_norm_Gamma hα_pos (α + β) (R := (2 : ℝ) ^ m)
        (by positivity)).mul_left (‖Complex.Gamma β‖ * ((1 + |lam|) * 4) ^ m))
    have hpow2 : ((k + 2 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
      exact_mod_cast (show k + 2 ≤ 4 * 2 ^ k by have := (k + 1).lt_two_pow_self.le; omega)
    have hnum : ‖(1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m‖ ≤
        ((1 + |lam|) * 4) ^ m * ((2 : ℝ) ^ m) ^ k :=
      (norm_one_add_mul_lam_pow_le m lam k).trans <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpow2 m)
          (by positivity)).trans_eq
          (by rw [mul_pow (4 : ℝ), mul_pow (1 + |lam|), ← pow_mul, ← pow_mul, mul_comm k m]; ring)
    have hz_pow : ‖z ^ (k + 2)‖ ≤ 1 :=
      (norm_pow z (k + 2)).symm ▸ pow_le_one₀ (norm_nonneg z) hz_lt.le
    have hfrac : ‖Complex.Gamma β‖ * ‖(1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m‖ /
        ‖Complex.Gamma (α * (k : ℂ) + (α + β))‖ ≤
        ‖Complex.Gamma β‖ * (((1 + |lam|) * 4) ^ m * ((2 : ℝ) ^ m) ^ k) /
        ‖Complex.Gamma (α * (k : ℂ) + (α + β))‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)) (norm_nonneg _)
    rw [mittagLefflerMultiplier_add_two, norm_mul, norm_div, norm_mul,
      show α * ((k + 1 : ℕ) : ℂ) + β = α * (k : ℂ) + (α + β) by push_cast; ring]
    exact (mul_le_mul hfrac hz_pow (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hgeom : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ m * ‖z‖ ^ (k + 2)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ m * ‖z‖ ^ n) 2).mpr
        (summable_pow_mul_geometric_of_norm_lt_one m
          (by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz_lt))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hgeom.mul_left ((1 + |lam|) ^ m))
    have hG : ‖Complex.Gamma β / Complex.Gamma β‖ ≤ 1 := by
      rw [div_self (gamma_ne_zero_of_poleFree hβ).1, norm_one]
    rw [mittagLefflerMultiplier_add_two, zero_mul, zero_add, mul_div_right_comm, norm_mul,
      norm_mul, norm_pow z (k + 2)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hG (norm_one_add_mul_lam_pow_le m lam k) (norm_nonneg _) zero_le_one)
      (by positivity)).trans_eq (by ring)
private lemma differentiableOn_opKernel (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) :
    DifferentiableOn ℂ (opKernel m lam α β) (Metric.ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (mittagLefflerMultiplier m lam α β)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ p.le_radius_of_summable_norm ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
    refine (summable_norm_opKernel_term m lam hα hβ hmem).congr fun n ↦ ?_
    dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
  have hp : HasFPowerSeriesOnBall (opKernel m lam α β) p 0 1 :=
    ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ by
      change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (mittagLefflerMultiplier m lam α β) z =
        opKernel m lam α β z
      rw [FormalMultilinearSeries.ofScalars_sum_eq]; rfl
  rw [← show Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))]
  exact hp.analyticOnNhd.differentiableOn
private lemma taylorCoeffZero_opKernel (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (n : ℕ) :
    taylorCoeffZero (opKernel m lam α β) n = mittagLefflerMultiplier m lam α β n :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ (summable_norm_opKernel_term m lam hα hβ hz).of_norm.hasSum) n
private lemma mittagLefflerOp_eq_hadamardProd_opKernel (m : ℕ) (lam : ℝ) {α β : ℂ}
    (hα : 0 < α.re ∨ α = 0) (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (f : ℂ → ℂ) :
    mittagLefflerOp m lam α β f = hadamardProd (opKernel m lam α β) f := by
  ext z
  simp only [mittagLefflerOp_apply, hadamardProd_apply, taylorCoeffZero_opKernel m lam hα hβ]
/-- Power-series convergence of `mittagLefflerOp` on `Metric.ball 0 1` when `0 < α.re ∨ α = 0`
and `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem hasSum_mittagLefflerOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ mittagLefflerMultiplier m lam α β n * taylorCoeffZero f n * z ^ n)
      (mittagLefflerOp m lam α β f z) := by
  rw [mittagLefflerOp_eq_hadamardProd_opKernel m lam hα hβ f]
  exact (hasSum_hadamardProd (differentiableOn_opKernel m lam hα hβ) hf hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_opKernel m lam hα hβ n]
/-- Tail series convergence of $\mathcal{E}^m_{\lambda,\alpha,\beta} f(z)$ on `Metric.ball 0 1`
for $f \in \mathcal{A}$, `0 < α.re ∨ α = 0`, and `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem hasSum_mittagLefflerOp_tail (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((Complex.Gamma β * (1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m) /
        Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β)) *
        taylorCoeffZero f (k + 2) * z ^ (k + 2))
      (mittagLefflerOp m lam α β f z - z) := by
  have h :=
    (hasSum_nat_add_iff' 2).mpr (hasSum_mittagLefflerOp m lam hα hβ hf.differentiableOn hz)
  simpa [Finset.sum_range_succ, hf.deriv_zero] using h
/-- Normalized series expansion of $\mathcal{E}^m_{\lambda,\alpha,\beta} f(z)$ on
`Metric.ball 0 1` for $f \in \mathcal{A}$, `0 < α.re ∨ α = 0`, and
`∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem mittagLefflerOp_eq_add_tsum (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mittagLefflerOp m lam α β f z = z + ∑' k : ℕ,
      ((Complex.Gamma β * (1 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ)) ^ m) /
        Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β)) *
        taylorCoeffZero f (k + 2) * z ^ (k + 2) := by
  rw [(hasSum_mittagLefflerOp_tail m lam hα hβ hf hz).tsum_eq]; ring
/-- `mittagLefflerOp m lam α β f` is complex analytic on `Metric.ball 0 1` when
`0 < α.re ∨ α = 0`, `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`, and `f` is holomorphic on
`Metric.ball 0 1`. -/
theorem analyticOnNhd_mittagLefflerOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (mittagLefflerOp m lam α β f) (Metric.ball 0 1) := by
  rw [mittagLefflerOp_eq_hadamardProd_opKernel m lam hα hβ f]
  exact analyticOnNhd_hadamardProd (differentiableOn_opKernel m lam hα hβ) hf
/-- `mittagLefflerOp m lam α β f` is complex differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_mittagLefflerOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (mittagLefflerOp m lam α β f) (Metric.ball 0 1) :=
  (analyticOnNhd_mittagLefflerOp m lam hα hβ hf).differentiableOn
/-- Taylor coefficients at `0` of `mittagLefflerOp m lam α β f`. -/
theorem taylorCoeffZero_mittagLefflerOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (mittagLefflerOp m lam α β f) n =
      mittagLefflerMultiplier m lam α β n * taylorCoeffZero f n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_mittagLefflerOp m lam hα hβ hf hz) n
/-- The Mittag-Leffler linear operator preserves $\mathcal{A}$ when `0 < α.re ∨ α = 0` and
`∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem isNormalizedAnalytic_mittagLefflerOp (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (mittagLefflerOp m lam α β f) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_mittagLefflerOp m lam hα hβ hf.differentiableOn,
    mittagLefflerOp_zero_arg m lam α β f, ?_⟩
  simpa [hf.deriv_zero] using taylorCoeffZero_mittagLefflerOp m lam hα hβ hf.differentiableOn 1
/-- Congruence of `mittagLefflerOp` for functions agreeing on `Metric.ball 0 1`. -/
theorem mittagLefflerOp_congr (m : ℕ) (lam : ℝ) (α β : ℂ) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    mittagLefflerOp m lam α β f₁ = mittagLefflerOp m lam α β f₂ := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ := heq.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
  ext z; simp only [mittagLefflerOp_apply, taylorCoeffZero_def f₁, taylorCoeffZero_def f₂,
    hev.iteratedDeriv_eq]
/-- Scalar-multiplication linearity of `mittagLefflerOp`. -/
theorem mittagLefflerOp_smul (m : ℕ) (lam : ℝ) (α β c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    mittagLefflerOp m lam α β (c • f) z = c • mittagLefflerOp m lam α β f z := by
  simp only [mittagLefflerOp_apply, taylorCoeffZero_def, iteratedDeriv_const_smul_field,
    smul_eq_mul]
  rw [← tsum_mul_left]; congr 1 with n; ring
/-- Additive linearity of `mittagLefflerOp` on `Metric.ball 0 1` for holomorphic functions. -/
theorem mittagLefflerOp_add (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mittagLefflerOp m lam α β (f + g) z =
      mittagLefflerOp m lam α β f z + mittagLefflerOp m lam α β g z := by
  have hcoeff : ∀ n : ℕ, taylorCoeffZero (f + g) n = taylorCoeffZero f n + taylorCoeffZero g n :=
    fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun k ↦ taylorCoeffZero f k + taylorCoeffZero g k) (fun w hw ↦
        ((hasSum_taylorCoeffZero_mul_pow hf hw).add
          (hasSum_taylorCoeffZero_mul_pow hg hw)).congr_fun fun _ ↦ by ring) n
  refine (hasSum_mittagLefflerOp m lam hα hβ (hf.add hg) hz).unique
    (((hasSum_mittagLefflerOp m lam hα hβ hf hz).add
      (hasSum_mittagLefflerOp m lam hα hβ hg hz)).congr_fun fun n ↦ ?_)
  rw [hcoeff n]; ring

/-! ### Differential and `dslope` Recurrence Formulas -/

private lemma hasSum_mul_deriv_on_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * taylorCoeffZero g n * z ^ n) (z * deriv g z) := by
  have hderiv : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero g (k + 1) * z ^ k)
      (deriv g z) :=
    (hasSum_taylorCoeffZero_mul_pow (hg.deriv isOpen_ball) hz).congr_fun fun k ↦ by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [show ((k + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
  have hmul : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * taylorCoeffZero g (k + 1) * z ^ (k + 1))
      (z * deriv g z) := (hderiv.mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hmul)
/-- First-order differential recurrence for $\mathcal{E}^{m+1}_{\lambda,\alpha,\beta} f(z)$ on
`Metric.ball 0 1`. -/
theorem mittagLefflerOp_succ (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mittagLefflerOp (m + 1) lam α β f z =
      (1 - (lam : ℂ)) * mittagLefflerOp m lam α β f z +
        (lam : ℂ) * (z * deriv (mittagLefflerOp m lam α β f) z) := by
  have h1 := hasSum_mittagLefflerOp m lam hα hβ hf hz
  have h2 := hasSum_mul_deriv_on_ball (differentiableOn_mittagLefflerOp m lam hα hβ hf) hz
  refine (hasSum_mittagLefflerOp (m + 1) lam hα hβ hf hz).unique
    (((h1.mul_left (1 - (lam : ℂ))).add (h2.mul_left (lam : ℂ))).congr_fun fun n ↦ ?_)
  rw [taylorCoeffZero_mittagLefflerOp m lam hα hβ hf n, mittagLefflerMultiplier_succ_eq]; ring
/-- Difference-quotient (`dslope` at `0`) form of the Mittag-Leffler operator recurrence on
`Metric.ball 0 1`. -/
theorem dslope_mittagLefflerOp_succ (m : ℕ) (lam : ℝ) {α β : ℂ} (hα : 0 < α.re ∨ α = 0)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (mittagLefflerOp (m + 1) lam α β f) 0 z =
      dslope (mittagLefflerOp m lam α β f) 0 z +
        (lam : ℂ) * (z * deriv (dslope (mittagLefflerOp m lam α β f) 0) z) := by
  have hg := differentiableOn_mittagLefflerOp m lam hα hβ hf
  by_cases hz0 : z = 0
  · subst hz0; simp only [dslope_same, zero_mul, mul_zero, add_zero]
    have hL := taylorCoeffZero_mittagLefflerOp (m + 1) lam hα hβ hf 1
    have hR := taylorCoeffZero_mittagLefflerOp m lam hα hβ hf 1
    simp only [taylorCoeffZero_one, mittagLefflerMultiplier_one, one_mul] at hL hR
    exact hL.trans hR.symm
  · have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg
    have hfeq : (fun w ↦ w * dslope (mittagLefflerOp m lam α β f) 0 w) =
        mittagLefflerOp m lam α β f := funext fun w ↦ by
      have hs := sub_smul_dslope (mittagLefflerOp m lam α β f) 0 w
      rwa [sub_zero, smul_eq_mul, mittagLefflerOp_zero_arg, sub_zero] at hs
    have hprod := (hasDerivAt_id' z).fun_mul
      ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    rw [hfeq, one_mul] at hprod
    rw [dslope_of_ne _ hz0, slope_def_field, mittagLefflerOp_zero_arg, sub_zero, sub_zero,
      mittagLefflerOp_succ m lam hα hβ hf hz, hprod.deriv, dslope_of_ne _ hz0, slope_def_field,
      mittagLefflerOp_zero_arg, sub_zero, sub_zero]; field_simp [hz0]; ring

/-! ### Classical Operator Specializations -/

/-- The Al-Oboudi differential operator $D^m_\lambda f = \mathcal{E}^m_{\lambda,0,1} f$. -/
noncomputable def alOboudiOp (m : ℕ) (lam : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := mittagLefflerOp m lam 0 1 f
/-- Unapplied definitional equation for `alOboudiOp`. -/
theorem alOboudiOp_def (m : ℕ) (lam : ℝ) (f : ℂ → ℂ) :
    alOboudiOp m lam f = mittagLefflerOp m lam 0 1 f := by rfl
/-- Pointwise evaluation of `alOboudiOp`. -/
@[simp, grind =] theorem alOboudiOp_apply (m : ℕ) (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    alOboudiOp m lam f z = mittagLefflerOp m lam 0 1 f z := by rfl
/-- `mittagLefflerOp 0 lam 0 1 f` agrees with `f` on `Metric.ball 0 1` for $f \in \mathcal{A}$. -/
theorem mittagLefflerOp_zero_zero_one_eqOn (lam : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (mittagLefflerOp 0 lam 0 1 f) f (Metric.ball 0 1) := fun z hz ↦ by
  refine (hasSum_mittagLefflerOp 0 lam (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
      hf.differentiableOn hz).unique
    ((hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz).congr_fun fun n ↦ ?_)
  match n with
  | 0 => simp [hf.map_zero]
  | 1 => simp
  | k + 2 => simp [Complex.Gamma_one]
/-- Base case $D^0_\lambda f = f$ on `Metric.ball 0 1` for $f \in \mathcal{A}$. -/
theorem alOboudiOp_zero_eqOn (lam : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (alOboudiOp 0 lam f) f (Metric.ball 0 1) := mittagLefflerOp_zero_zero_one_eqOn lam hf
/-- Differential recurrence for the Al-Oboudi operator on `Metric.ball 0 1`. -/
theorem alOboudiOp_succ (m : ℕ) (lam : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    alOboudiOp (m + 1) lam f z =
      (1 - (lam : ℂ)) * alOboudiOp m lam f z + (lam : ℂ) * (z * deriv (alOboudiOp m lam f) z) := by
  rw [alOboudiOp_apply, alOboudiOp_apply, alOboudiOp_def,
    mittagLefflerOp_succ m lam (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1 hf hz]
/-- The Sălăgean differential operator $D^m f = \mathcal{E}^m_{1,0,1} f$. -/
noncomputable def salageanOp (m : ℕ) (f : ℂ → ℂ) : ℂ → ℂ := mittagLefflerOp m 1 0 1 f
/-- Unapplied definitional equation for `salageanOp`. -/
theorem salageanOp_def (m : ℕ) (f : ℂ → ℂ) : salageanOp m f = mittagLefflerOp m 1 0 1 f := by rfl
/-- Pointwise evaluation of `salageanOp`. -/
@[simp, grind =] theorem salageanOp_apply (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    salageanOp m f z = mittagLefflerOp m 1 0 1 f z := by rfl
/-- Base case $D^0 f = f$ on `Metric.ball 0 1` for $f \in \mathcal{A}$. -/
theorem salageanOp_zero_eqOn {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    Set.EqOn (salageanOp 0 f) f (Metric.ball 0 1) := mittagLefflerOp_zero_zero_one_eqOn 1 hf
/-- Step recurrence $D^{m+1} f(z) = z (D^m f)'(z)$ for the Sălăgean operator on
`Metric.ball 0 1`. -/
theorem salageanOp_succ (m : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    salageanOp (m + 1) f z = z * deriv (salageanOp m f) z := by
  simpa [salageanOp_def] using mittagLefflerOp_succ m 1 (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1 hf hz
/-- First Sălăgean iterate $D^1 f(z) = z f'(z)$ on `Metric.ball 0 1`. -/
theorem salageanOp_one_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    salageanOp 1 f z = z * deriv f z := by
  rw [salageanOp_apply]
  refine (hasSum_mittagLefflerOp 1 1 (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1 hf hz).unique
    ((hasSum_mul_deriv_on_ball hf hz).congr_fun fun n ↦ ?_)
  match n with
  | 0 | 1 => simp
  | k + 2 =>
    simp only [mittagLefflerMultiplier_add_two, Complex.Gamma_one, zero_mul, zero_add, pow_one,
      ofReal_one, mul_one, div_one]; push_cast; ring
/-- The difference quotient at `0` of `salageanOp 1 f` equals `deriv f` on `Metric.ball 0 1`. -/
theorem dslope_salageanOp_one_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (salageanOp 1 f) 0 z = deriv f z := by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, salageanOp_def]
    simpa using taylorCoeffZero_mittagLefflerOp 1 1 (Or.inr rfl)
      (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1 hf 1
  · rw [dslope_of_ne _ hz0, slope_def_field, salageanOp_one_eq hf hz, salageanOp_apply,
      mittagLefflerOp_zero_arg, sub_zero, sub_zero, mul_div_cancel_left₀ _ hz0]
/-- Normalized complex Mittag-Leffler kernel
$\mathbb{E}_{\alpha,\beta}(z) = z\,\Gamma(\beta)\,E_{\alpha,\beta}(z)$. -/
noncomputable def normalizedMittagLefflerFun (α β z : ℂ) : ℂ :=
  z * Complex.Gamma β * Complex.mittagLeffler α β z
/-- Unapplied definitional equation for `normalizedMittagLefflerFun`. -/
theorem normalizedMittagLefflerFun_def (α β : ℂ) :
    normalizedMittagLefflerFun α β = fun z ↦ z * Complex.Gamma β * Complex.mittagLeffler α β z := by
  rfl
/-- Pointwise evaluation of `normalizedMittagLefflerFun`. -/
@[simp, grind =] theorem normalizedMittagLefflerFun_apply (α β z : ℂ) :
    normalizedMittagLefflerFun α β z = z * Complex.Gamma β * Complex.mittagLeffler α β z := by rfl
/-- Tail series convergence of $\mathbb{E}_{\alpha,\beta}(z)$ on $\mathbb{C}$ for `0 < α.re` and
`∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem hasSum_normalizedMittagLefflerFun {α β : ℂ} (hα : 0 < α.re)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      (Complex.Gamma β / Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β)) * z ^ (k + 2))
      (normalizedMittagLefflerFun α β z - z) := by
  have hGβ : Complex.Gamma β ≠ 0 := (gamma_ne_zero_of_poleFree hβ).1
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((Complex.hasSum_mittagLeffler hα β z).mul_left (z * Complex.Gamma β))
  rw [Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, zero_add,
    ← normalizedMittagLefflerFun_apply,
    show z * Complex.Gamma β * (1 / Complex.Gamma β) = z by field_simp [hGβ]] at hshift
  exact hshift.congr_fun fun k ↦ by rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]; ring
/-- Entire series representation of $\mathbb{E}_{\alpha,\beta}(z)$ for `0 < α.re` and
`∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`. -/
theorem normalizedMittagLefflerFun_eq_add_tsum {α β : ℂ} (hα : 0 < α.re)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (z : ℂ) :
    normalizedMittagLefflerFun α β z = z + ∑' k : ℕ,
      (Complex.Gamma β / Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + β)) * z ^ (k + 2) := by
  rw [(hasSum_normalizedMittagLefflerFun hα hβ z).tsum_eq]; ring
/-- For `0 < α.re` and `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`, $\mathbb{E}_{\alpha,\beta}$
belongs to $\mathcal{A}$. -/
theorem isNormalizedAnalytic_normalizedMittagLefflerFun {α β : ℂ} (hα : 0 < α.re)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) :
    IsNormalizedAnalytic (normalizedMittagLefflerFun α β) := by
  have hGβ : Complex.Gamma β ≠ 0 := (gamma_ne_zero_of_poleFree hβ).1
  have hd : HasDerivAt (normalizedMittagLefflerFun α β) 1 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z * Complex.Gamma β) (Complex.Gamma β) 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).mul_const (Complex.Gamma β)
    exact (h1.mul (Complex.differentiable_mittagLeffler hα β 0).hasDerivAt).congr_deriv
      (by simp [Complex.mittagLeffler_zero, mul_inv_cancel₀ hGβ])
  rw [isNormalizedAnalytic_iff, normalizedMittagLefflerFun_def]
  exact ⟨((differentiable_id.mul_const (Complex.Gamma β)).mul
    (Complex.differentiable_mittagLeffler hα β)).differentiableOn, by simp,
    normalizedMittagLefflerFun_def α β ▸ hd.deriv⟩
/-- For $m = 0$, `0 < α.re`, and `∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)`,
$\mathcal{E}^0_{\lambda,\alpha,\beta} f$ equals `hadamardProd (normalizedMittagLefflerFun α β) f`.
-/
theorem mittagLefflerOp_zero_eq_hadamardProd (lam : ℝ) {α β : ℂ} (hα : 0 < α.re)
    (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (f : ℂ → ℂ) :
    mittagLefflerOp 0 lam α β f = hadamardProd (normalizedMittagLefflerFun α β) f := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ mittagLefflerMultiplier 0 lam α β n * z ^ n)
        (normalizedMittagLefflerFun α β z) := fun z _ ↦ by
    have htail : HasSum
        (fun k : ℕ ↦ mittagLefflerMultiplier 0 lam α β (k + 2) * z ^ (k + 2))
        (normalizedMittagLefflerFun α β z - z) :=
      (hasSum_normalizedMittagLefflerFun hα hβ z).congr_fun fun _ ↦ by simp
    exact (hasSum_nat_add_iff' (f := fun n ↦ mittagLefflerMultiplier 0 lam α β n * z ^ n) 2).mp
      (by simpa [Finset.sum_range_succ] using htail)
  ext z
  simp only [mittagLefflerOp_apply, hadamardProd_apply, taylorCoeffZero_eq_of_hasSum_on_ball hsum]

/-! ### Imaginary-Axis Divergence Counterexample (`α = I`, `β = 1`) -/

/-- The geometric extremal function $z \mapsto z / (1 - z)$ belongs to $\mathcal{A}$. -/
theorem isNormalizedAnalytic_div_one_sub :
    IsNormalizedAnalytic (fun z : ℂ ↦ z / (1 - z)) := by
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ w / (1 - w)) (1 / (1 - z) ^ 2) z := fun z hz ↦ by
    have hne : 1 - z ≠ 0 := sub_ne_zero.mpr fun hEq ↦
      lt_irrefl (1 : ℝ) (by simpa [← hEq] using mem_ball_zero_iff.mp hz)
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' z).div hsub hne).congr_deriv (by ring)
  rw [isNormalizedAnalytic_iff]
  exact ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, by simp,
    by simpa using (hd 0 (mem_ball_self one_pos)).deriv⟩
/-- Every positive-degree Taylor coefficient of $z \mapsto z / (1 - z)$ at `0` equals `1`. -/
theorem taylorCoeffZero_div_one_sub_succ (n : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ w / (1 - w)) (n + 1) = 1 := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | _ + 1 => 1
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z / (1 - z)) := fun z hz ↦ by
    have hgeom : HasSum (fun m : ℕ ↦ (1 : ℂ) * z ^ (m + 1)) (z / (1 - z)) := by
      rw [div_eq_mul_inv]
      exact ((hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z).congr_fun
        fun _ ↦ by rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp
      (by simpa [a, Finset.sum_range_one] using hgeom)
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)
private lemma real_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (neg_lt_self hx)]
private lemma norm_sq_Gamma_imag_add_one (y : ℝ) (hy : 0 < y) :
    ‖Complex.Gamma (I * (y : ℂ) + 1)‖ ^ 2 = (Real.pi * y) / Real.sinh (Real.pi * y) := by
  have hy_ne : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy.ne')
  have hconj_G : conj (Complex.Gamma (I * (y : ℂ) + 1)) = Complex.Gamma (1 - I * (y : ℂ)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp [sub_eq_add_neg, add_comm]
  have hsinh_ne : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (real_sinh_pos_of_pos (mul_pos Real.pi_pos hy)).ne'
  have hsin : Complex.sin ((Real.pi : ℂ) * (I * (y : ℂ))) =
      (Real.sinh (Real.pi * y) : ℂ) * I := by
    rw [show (Real.pi : ℂ) * (I * (y : ℂ)) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hprod : ((‖Complex.Gamma (I * (y : ℂ) + 1)‖ ^ 2 : ℝ) : ℂ) =
      (((Real.pi * y) / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj_G,
      Complex.Gamma_add_one _ hy_ne, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hsin]
    push_cast; field_simp [I_ne_zero, hsinh_ne]
  exact ofReal_inj.mp hprod
/-- At $m = 0$, $\lambda = 1$, $\alpha = i$ ($\mathrm{Re}(\alpha) = 0$), and $\beta = 1 \neq 0$,
the defining series of $\mathcal{E}^0_{1,i,1} f(z)$ for $f(z) = z / (1 - z) \in \mathcal{A}$
diverges at $z = 1 / 2 \in \mathbb{D}$. -/
theorem not_summable_mittagLeffler_series_imag_axis :
    ¬ Summable (fun k : ℕ ↦
      ((Complex.Gamma (1 : ℂ) * (1 + ((k + 1 : ℕ) : ℂ) * (1 : ℂ)) ^ 0) /
        Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)) *
        taylorCoeffZero (fun w : ℂ ↦ w / (1 - w)) (k + 2) * (1 / 2 : ℂ) ^ (k + 2)) := by
  intro hsum
  have hexp_pi : (9 : ℝ) ≤ Real.exp Real.pi := by
    have h74 : (7 / 4 : ℝ) ≤ Real.exp (Real.pi / 4) :=
      (by norm_num : (7 / 4 : ℝ) ≤ 3 / 4 + 1).trans <|
        (Real.add_one_le_exp (3 / 4)).trans
          (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
    exact (by norm_num : (9 : ℝ) ≤ (7 / 4 : ℝ) ^ 4).trans <|
      (pow_le_pow_left₀ (by positivity) h74 4).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have hlow : ∀ k : ℕ, (1 / 8 : ℝ) ≤
      ‖((Complex.Gamma (1 : ℂ) * (1 + ((k + 1 : ℕ) : ℂ) * (1 : ℂ)) ^ 0) /
        Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)) *
        taylorCoeffZero (fun w : ℂ ↦ w / (1 - w)) (k + 2) * (1 / 2 : ℂ) ^ (k + 2)‖ := fun k ↦ by
    let y : ℝ := ((k + 1 : ℕ) : ℝ)
    have hy : 1 ≤ y := by dsimp only [y]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hy_pos : 0 < y := by linarith
    have hexp_y : (9 : ℝ) ^ (k + 1) ≤ Real.exp (Real.pi * y) :=
      (pow_le_pow_left₀ (by positivity) hexp_pi (k + 1)).trans_eq
        (by dsimp only [y]; rw [← Real.exp_nat_mul]; ring_nf)
    have hsinh_ge : (9 : ℝ) ^ (k + 1) / 4 ≤ Real.sinh (Real.pi * y) := by
      have hneg : Real.exp (-(Real.pi * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_gt_three])
      have h9 : (9 : ℝ) ≤ (9 : ℝ) ^ (k + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k)
      rw [Real.sinh_eq]; linarith
    have hy_le : Real.pi * y ≤ 4 * (2 : ℝ) ^ (k + 1) := by
      have hk2 : y ≤ (2 : ℝ) ^ (k + 1) := by
        simpa [y] using (Nat.cast_le (α := ℝ).mpr (k + 1).lt_two_pow_self.le)
      nlinarith [Real.pi_lt_four, pow_pos (zero_lt_two : (0 : ℝ) < 2) (k + 1)]
    have hG_sq_eq : ‖Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)‖ ^ 2 =
        (Real.pi * y) / Real.sinh (Real.pi * y) := by
      simpa [y] using norm_sq_Gamma_imag_add_one y hy_pos
    have hG_pos : 0 < ‖Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)‖ := by
      by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      have hpos : 0 < (Real.pi * y) / Real.sinh (Real.pi * y) :=
        div_pos (mul_pos Real.pi_pos hy_pos) (real_sinh_pos_of_pos (mul_pos Real.pi_pos hy_pos))
      rw [h0] at hG_sq_eq; norm_num at hG_sq_eq; linarith
    have hG_sq_le : ‖Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)‖ ^ 2 ≤
        (8 * (1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
      rw [hG_sq_eq]
      calc (Real.pi * y) / Real.sinh (Real.pi * y)
          ≤ (4 * (2 : ℝ) ^ (k + 1)) / ((9 : ℝ) ^ (k + 1) / 4) :=
            div_le_div₀ (by positivity) hy_le (by positivity) hsinh_ge
        _ = 16 * (2 / 9 : ℝ) ^ (k + 1) := by rw [div_pow]; ring
        _ ≤ 16 * (1 / 4 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1)) (by norm_num)
        _ = (8 * (1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
            ring_nf
    have hG_le : ‖Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)‖ ≤ 8 * (1 / 2 : ℝ) ^ (k + 2) :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hG_sq_le
    have hterm :
        ‖((Complex.Gamma (1 : ℂ) * (1 + ((k + 1 : ℕ) : ℂ) * (1 : ℂ)) ^ 0) /
          Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)) *
          taylorCoeffZero (fun w : ℂ ↦ w / (1 - w)) (k + 2) * (1 / 2 : ℂ) ^ (k + 2)‖ =
        (1 / 2 : ℝ) ^ (k + 2) / ‖Complex.Gamma (I * ((k + 1 : ℕ) : ℂ) + 1)‖ := by
      rw [taylorCoeffZero_div_one_sub_succ (k + 1), Complex.Gamma_one, pow_zero, mul_one,
        mul_one, one_div_mul_eq_div, norm_div, norm_pow]; simp
    rw [hterm, le_div_iff₀ hG_pos]; linarith
  have htend := hsum.tendsto_atTop_zero.norm; rw [norm_zero] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 8))).exists
  exact (not_lt_of_ge (hlow k)) hk

end Papers.arxiv_2109_13509
