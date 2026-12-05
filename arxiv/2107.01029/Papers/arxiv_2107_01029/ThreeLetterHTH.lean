module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2107_01029.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2107_01029.GeneratingFunctions
import Papers.arxiv_2107_01029.ThreeLetterRecurrences

/-!
# Corollary 3.5: Three-Letter Word `HTH` and Its Bit-Complement Dual `THT`

This module formalizes Corollary 3.5 of Ennis, Holland, Mujawar, Narayanan, Neubrander,
Neubrander, and Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`), under
standard Lean axioms.

## Main declarations

- `hthK`, `hthRootA`, `hthRootB`, `hthRootC`, `hth_factor`, `half_lt_hthRootA_re`, and
  `hthRootA_re_lt`: Cardano roots $a, b, c = \overline{b}$ of $x^3 - x^2 + 2x - 1 = 0$ and
  bounds $\frac{1}{2} < a < \frac{5}{8}$.
- `firstAppearanceCount_HTH_round` and `firstAppearanceCount_THT_round`: the exact rounding
  formula $a_W(n) = \mathrm{Round}[\mathrm{Re}(a^{2-n} / ((a - b)(a - c)))]$ for $n \ge 3$ and
  $W \in \{HTH, THT\}$.
- `partialGenFun_HTH`, `hasSum_genFun_HTH`, `genFun_HTH` (and `wordTHT` duals): the finite
  generating polynomial $f_{W,m}(x)$ and infinite generating function
  $f_W(x) = \frac{-x^3}{x^3 - x^2 + 2x - 1}$ for $|x| < a$.
- `expectedFlips_HTH`, `varianceFlips_HTH`, `stdDevFlips_HTH` (and `wordTHT` duals): waiting-time
  moments $\mu_W = 10$, $\mathrm{Var}_W = 58$, and $\sigma_W = \sqrt{58}$.
- `probAtLeast_HTH_three_ne_paper_formula`, `probAtLeast_HTH`, `probAtLeast_THT`,
  `probAtLeast_HTH_twentyTwo`, and `abs_probAtLeast_HTH_twentyTwo_sub`: counterexample at $N = 3$
  to the published tail-probability expression $\frac{6 a_W(N) - a_W(N-1)}{2^{N-1}}$ together with
  the sharp identity $p_W(\ge N) = \frac{2 a_W(N+1) + a_W(N-1)}{2^{N-1}}$ for all $N \ge 2$ and
  the evaluation $p_{HTH}(\ge 22) = \frac{170625}{2097152} \approx 0.1$.

## Source correspondence

- Corollary 3.5 (``): `PaperFinalEdits.tex`, Section 3 (lines 492–540).

## Formalization Notes

- In Corollary 3.5 (`PaperFinalEdits.tex`, line 508 and lines 537–538), the tail probability is
  stated as $p_{HTH}(\ge N) = (6 a_{HTH}(N) - a_{HTH}(N-1)) / 2^{N-1}$ because $+2a_{m-1}$ in
  $R_m(1/2) = (1/2)^m(4a_{m+1} + 2(-a_m + a_{m-1}) + a_m)$ was misread as $+2a_{m+1}$. At $N = 3$
  this gives $3/2 \ne 1 = p_{HTH}(\ge 3)$ (`probAtLeast_HTH_three_ne_paper_formula`); the
  corrected formula is $p_{HTH}(\ge N) = (2 a_{HTH}(N+1) + a_{HTH}(N-1)) / 2^{N-1}$ for all
  $N \ge 2$ (`probAtLeast_HTH`).
-/

open Filter Topology
open scoped BigOperators

public section

namespace Papers.arxiv_2107_01029

/-! ### Cardano roots of $x^3 - x^2 + 2x - 1 = 0$ -/

/-- Auxiliary real constant $K = \left(\frac{11 + 3\sqrt{69}}{2}\right)^{1/3}$ in Cardano's
formula for the roots of $x^3 - x^2 + 2x - 1 = 0$. -/
noncomputable def hthK : ℝ :=
  ((11 + 3 * Real.sqrt 69) / 2) ^ ((1 : ℝ) / 3)

theorem hthK_def : hthK = ((11 + 3 * Real.sqrt 69) / 2) ^ ((1 : ℝ) / 3) := by
  rfl

/-- The unique real root $a = \frac{1}{3} - \frac{5}{3K} + \frac{K}{3}$ of
$x^3 - x^2 + 2x - 1 = 0$. -/
noncomputable def hthRootA : ℂ :=
  ((1 / 3 - 5 / (3 * hthK) + hthK / 3 : ℝ) : ℂ)

theorem hthRootA_def : hthRootA = ((1 / 3 - 5 / (3 * hthK) + hthK / 3 : ℝ) : ℂ) := by
  rfl

/-- The complex root
$b = \frac{1}{3} - \frac{(1 + i\sqrt{3})K}{6} + \frac{5(1 - i\sqrt{3})}{6K}$ of
$x^3 - x^2 + 2x - 1 = 0$. -/
noncomputable def hthRootB : ℂ :=
  (1 / 3 : ℂ) - ((1 + Complex.I * Real.sqrt 3) * (hthK : ℂ)) / 6 +
    (5 * (1 - Complex.I * Real.sqrt 3)) / (6 * (hthK : ℂ))

theorem hthRootB_def :
    hthRootB =
      (1 / 3 : ℂ) - ((1 + Complex.I * Real.sqrt 3) * (hthK : ℂ)) / 6 +
        (5 * (1 - Complex.I * Real.sqrt 3)) / (6 * (hthK : ℂ)) := by
  rfl

/-- The complex conjugate root $c = \overline{b}$ of $x^3 - x^2 + 2x - 1 = 0$. -/
noncomputable def hthRootC : ℂ :=
  starRingEnd ℂ hthRootB

theorem hthRootC_def : hthRootC = starRingEnd ℂ hthRootB := by
  rfl

private lemma eight_lt_sqrt69 : 8 < Real.sqrt 69 := by
  have h8 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [← h8]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt69_lt_nine : Real.sqrt 69 < 9 := by
  have h9 : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [← h9]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma five_half_lt_hthK : (5 / 2 : ℝ) < hthK := by
  have h69 := eight_lt_sqrt69
  have hrad : (5 / 2 : ℝ) ^ 3 < (11 + 3 * Real.sqrt 69) / 2 := by linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hrad (by norm_num : (0 : ℝ) < 1 / 3)
  have hlhs : ((5 / 2 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 5 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs, ← hthK_def] at hpow
  exact hpow

private lemma hthK_lt_twentySeven_tenth : hthK < 27 / 10 := by
  have h69 := sqrt69_lt_nine
  have hrad : (11 + 3 * Real.sqrt 69) / 2 < (27 / 10 : ℝ) ^ 3 := by linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hrad (by norm_num : (0 : ℝ) < 1 / 3)
  have hrhs : ((27 / 10 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 27 / 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrhs, ← hthK_def] at hpow
  exact hpow

private lemma hthK_pos : 0 < hthK := by
  linarith [five_half_lt_hthK]

private lemma hthK_ne_zero : hthK ≠ 0 :=
  ne_of_gt hthK_pos

private lemma hthK_cube : hthK ^ 3 = (11 + 3 * Real.sqrt 69) / 2 := by
  have hnonneg : 0 ≤ (11 + 3 * Real.sqrt 69) / 2 := by positivity
  rw [hthK_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Lower bound $\frac{1}{2} < a$ on the real root $a$ of $x^3 - x^2 + 2x - 1 = 0$. -/
theorem half_lt_hthRootA_re : 1 / 2 < hthRootA.re := by
  have hK1 := five_half_lt_hthK
  have hKpos := hthK_pos
  have hinv : 5 / (3 * hthK) < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hthRootA_def, Complex.ofReal_re]
  linarith

/-- Upper bound $a < \frac{5}{8}$ on the real root $a$ of $x^3 - x^2 + 2x - 1 = 0$. -/
theorem hthRootA_re_lt : hthRootA.re < 5 / 8 := by
  have hK2 := hthK_lt_twentySeven_tenth
  have hKpos := hthK_pos
  have hinv : 50 / 81 < 5 / (3 * hthK) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [hthRootA_def, Complex.ofReal_re]
  linarith

/-- Factorization $x^3 - x^2 + 2x - 1 = (x - a)(x - b)(x - c)$ over $\mathbb{C}$. -/
theorem hth_factor (x : ℂ) :
    x ^ 3 - x ^ 2 + 2 * x - 1 = (x - hthRootA) * (x - hthRootB) * (x - hthRootC) := by
  have hK_ne : (hthK : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hthK_ne_zero
  have h6K_ne : (6 * (hthK : ℂ)) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hK_ne)
  apply mul_left_cancel₀ h6K_ne
  have hA : (6 * (hthK : ℂ)) * hthRootA = 2 * (hthK : ℂ) ^ 2 + 2 * (hthK : ℂ) - 10 := by
    rw [hthRootA_def]
    push_cast
    field_simp
    ring
  have hB : (6 * (hthK : ℂ)) * hthRootB =
      2 * (hthK : ℂ) - (1 + Complex.I * Real.sqrt 3) * (hthK : ℂ) ^ 2 +
        5 * (1 - Complex.I * Real.sqrt 3) := by
    rw [hthRootB_def]
    field_simp
    ring
  have hC : (6 * (hthK : ℂ)) * hthRootC =
      2 * (hthK : ℂ) - (1 - Complex.I * Real.sqrt 3) * (hthK : ℂ) ^ 2 +
        5 * (1 + Complex.I * Real.sqrt 3) := by
    have hconj : starRingEnd ℂ ((6 * (hthK : ℂ)) * hthRootB) = (6 * (hthK : ℂ)) * hthRootC := by
      rw [map_mul, map_mul, map_ofNat, Complex.conj_ofReal, hthRootC_def]
    rw [← hconj, hB]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  have hscale :
      (6 * (hthK : ℂ)) ^ 3 * ((x - hthRootA) * (x - hthRootB) * (x - hthRootC)) =
        ((6 * (hthK : ℂ)) * x - (6 * (hthK : ℂ)) * hthRootA) *
          ((6 * (hthK : ℂ)) * x - (6 * (hthK : ℂ)) * hthRootB) *
          ((6 * (hthK : ℂ)) * x - (6 * (hthK : ℂ)) * hthRootC) := by
    ring
  rw [hscale, hA, hB, hC]
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hu2 : (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, hs3]
    norm_num
  have hs69 : ((Real.sqrt 69 : ℝ) : ℂ) ^ 2 = 69 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 69 by norm_num)
  have hKc : (hthK : ℂ) ^ 3 = (11 + 3 * (Real.sqrt 69 : ℝ)) / 2 := by
    exact_mod_cast hthK_cube
  have hstep1 :
      ((6 * (hthK : ℂ)) * x - (2 * (hthK : ℂ) ^ 2 + 2 * (hthK : ℂ) - 10)) *
        ((6 * (hthK : ℂ)) * x -
          (2 * (hthK : ℂ) - (1 + Complex.I * Real.sqrt 3) * (hthK : ℂ) ^ 2 +
            5 * (1 - Complex.I * Real.sqrt 3))) *
        ((6 * (hthK : ℂ)) * x -
          (2 * (hthK : ℂ) - (1 - Complex.I * Real.sqrt 3) * (hthK : ℂ) ^ 2 +
            5 * (1 + Complex.I * Real.sqrt 3))) =
        216 * (hthK : ℂ) ^ 3 * x ^ 3 - 216 * (hthK : ℂ) ^ 3 * x ^ 2 +
          432 * (hthK : ℂ) ^ 3 * x - 8 * ((hthK : ℂ) ^ 3) ^ 2 - 128 * (hthK : ℂ) ^ 3 + 1000 := by
    set u : ℂ := Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)
    calc
      _ = 250 + (hthK : ℂ) * 150 - (hthK : ℂ) * x * 450 -
            (hthK : ℂ) * x * u ^ 2 * 150 + (hthK : ℂ) * u ^ 2 * 50 -
            (hthK : ℂ) ^ 2 * 150 - (hthK : ℂ) ^ 2 * u ^ 2 * 50 -
            (hthK : ℂ) ^ 3 * 68 + (hthK : ℂ) ^ 3 * x * 252 -
            (hthK : ℂ) ^ 3 * x * u ^ 2 * 60 - (hthK : ℂ) ^ 3 * x ^ 2 * 216 +
            (hthK : ℂ) ^ 3 * x ^ 3 * 216 + (hthK : ℂ) ^ 3 * u ^ 2 * 20 +
            (hthK : ℂ) ^ 4 * 30 + (hthK : ℂ) ^ 4 * u ^ 2 * 10 +
            (hthK : ℂ) ^ 5 * 6 - (hthK : ℂ) ^ 5 * x * 18 -
            (hthK : ℂ) ^ 5 * x * u ^ 2 * 6 + (hthK : ℂ) ^ 5 * u ^ 2 * 2 -
            (hthK : ℂ) ^ 6 * 2 + (hthK : ℂ) ^ 6 * u ^ 2 * 2 - u ^ 2 * 250 := by
          ring
      _ = 216 * (hthK : ℂ) ^ 3 * x ^ 3 - 216 * (hthK : ℂ) ^ 3 * x ^ 2 +
            432 * (hthK : ℂ) ^ 3 * x - 8 * ((hthK : ℂ) ^ 3) ^ 2 - 128 * (hthK : ℂ) ^ 3 + 1000 := by
          rw [hu2]
          ring
  rw [hstep1, hKc]
  calc
    (6 * (hthK : ℂ)) ^ 3 * (x ^ 3 - x ^ 2 + 2 * x - 1) =
        216 * (hthK : ℂ) ^ 3 * (x ^ 3 - x ^ 2 + 2 * x - 1) := by ring
    _ = 216 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * (x ^ 3 - x ^ 2 + 2 * x - 1) := by rw [hKc]
    _ = 216 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x ^ 3 -
          216 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x ^ 2 +
          432 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x -
          2 * (121 + 66 * (Real.sqrt 69 : ℝ) + 9 * ((Real.sqrt 69 : ℝ) ^ 2)) -
          128 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) + 1000 := by
        rw [hs69]
        ring
    _ = 216 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x ^ 3 -
          216 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x ^ 2 +
          432 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) * x -
          8 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) ^ 2 -
          128 * ((11 + 3 * (Real.sqrt 69 : ℝ)) / 2) + 1000 := by
        ring

private lemma hthRootA_im : hthRootA.im = 0 := by
  rw [hthRootA_def, Complex.ofReal_im]

private lemma hthRootB_im_neg : hthRootB.im < 0 := by
  have hKpos := hthK_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him : hthRootB.im = -(Real.sqrt 3 * hthK) / 6 - 5 * Real.sqrt 3 / (6 * hthK) := by
    rw [hthRootB_def]
    have hdiv : ((5 * (1 - Complex.I * Real.sqrt 3)) / (6 * (hthK : ℂ))).im =
        -5 * Real.sqrt 3 / (6 * hthK) := by
      have hcast : (6 * (hthK : ℂ)) = ((6 * hthK : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.div_ofReal_im]
      simp [sub_eq_add_neg]
    simp only [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, hdiv]
    ring
  rw [him]
  have h1 : 0 < Real.sqrt 3 * hthK / 6 := by positivity
  have h2 : 0 < 5 * Real.sqrt 3 / (6 * hthK) := by positivity
  linarith

private lemma hthRootC_im_pos : 0 < hthRootC.im := by
  rw [hthRootC_def, Complex.conj_im]
  linarith [hthRootB_im_neg]

private lemma hthRootA_ne_B : hthRootA ≠ hthRootB := by
  intro h
  have him := congrArg Complex.im h
  linarith [hthRootA_im, hthRootB_im_neg]

private lemma hthRootA_ne_C : hthRootA ≠ hthRootC := by
  intro h
  have him := congrArg Complex.im h
  linarith [hthRootA_im, hthRootC_im_pos]

private lemma hthRootB_ne_C : hthRootB ≠ hthRootC := by
  intro h
  have him := congrArg Complex.im h
  linarith [hthRootB_im_neg, hthRootC_im_pos]

private lemma hthRootA_re_eq : (hthRootA.re : ℂ) = hthRootA := by
  rw [hthRootA_def, Complex.ofReal_re]

private lemma hthRootA_cube_eq :
    hthRootA.re ^ 3 - hthRootA.re ^ 2 + 2 * hthRootA.re - 1 = 0 := by
  have h0 := hth_factor hthRootA
  simp only [sub_self, zero_mul] at h0
  rw [← hthRootA_re_eq] at h0
  exact_mod_cast h0

private lemma hthRootB_re_eq : hthRootB.re = (1 - hthRootA.re) / 2 := by
  have hsum : hthRootA + hthRootB + hthRootC = 1 := by
    have hpoly := congrArg (fun f : ℂ → ℂ ↦ (f 1 + f (-1) - 2 * f 0) / 2) (funext hth_factor)
    norm_num at hpoly
    linear_combination hpoly
  have hsum_re := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re, hthRootC_def, Complex.conj_re] at hsum_re
  linarith

private lemma hthRootB_normSq_eq : ‖hthRootB‖ ^ 2 = 1 / hthRootA.re := by
  have h0 := hth_factor 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub] at h0
  have hprod : hthRootA * (hthRootB * hthRootC) = 1 := by
    linear_combination h0
  have hbc : hthRootB * hthRootC = ((‖hthRootB‖ ^ 2 : ℝ) : ℂ) := by
    rw [hthRootC_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hthRootA_re_eq, hbc] at hprod
  have hprod_re : hthRootA.re * ‖hthRootB‖ ^ 2 = 1 := by exact_mod_cast hprod
  have ha_ne : hthRootA.re ≠ 0 := by linarith [half_lt_hthRootA_re]
  rw [eq_div_iff ha_ne]
  linarith

private lemma hthRootA_sub_B_norm_sq :
    ‖hthRootA - hthRootB‖ ^ 2 = 3 * hthRootA.re ^ 2 - 2 * hthRootA.re + 2 := by
  have ha_ne : hthRootA.re ≠ 0 := by linarith [half_lt_hthRootA_re]
  have hinv : 1 / hthRootA.re = hthRootA.re ^ 2 - hthRootA.re + 2 := by
    rw [div_eq_iff ha_ne]
    linear_combination -hthRootA_cube_eq
  have hnsq : ‖hthRootA - hthRootB‖ ^ 2 =
      (hthRootA - hthRootB).re ^ 2 + (hthRootA - hthRootB).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hbnsq : ‖hthRootB‖ ^ 2 = hthRootB.re ^ 2 + hthRootB.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnsq]
  simp only [Complex.sub_re, Complex.sub_im, hthRootA_im, zero_sub, neg_sq]
  rw [hthRootB_re_eq] at hbnsq ⊢
  linarith [hthRootB_normSq_eq]

private lemma hthRootB_sub_C_norm_sq :
    ‖hthRootB - hthRootC‖ ^ 2 = 4 / hthRootA.re - (1 - hthRootA.re) ^ 2 := by
  have hdiff : hthRootB - hthRootC = ((2 * hthRootB.im : ℝ) : ℂ) * Complex.I := by
    rw [hthRootC_def]
    apply Complex.ext <;> simp
    ring
  have hnorm : ‖hthRootB - hthRootC‖ = |2 * hthRootB.im| := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hbnsq : ‖hthRootB‖ ^ 2 = hthRootB.re ^ 2 + hthRootB.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnorm, sq_abs]
  rw [hthRootB_re_eq, hthRootB_normSq_eq] at hbnsq
  linear_combination -4 * hbnsq

private lemma hthRootA_sub_C_norm : ‖hthRootA - hthRootC‖ = ‖hthRootA - hthRootB‖ := by
  have hconj : starRingEnd ℂ (hthRootA - hthRootB) = hthRootA - hthRootC := by
    rw [map_sub, ← hthRootA_re_eq, Complex.conj_ofReal, hthRootA_re_eq, hthRootC_def]
  rw [← hconj, Complex.norm_conj]

private lemma hth_rem_norm_lt_half {n : ℕ} (hn : 3 ≤ n) :
    ‖(-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
        hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)) /
      ((hthRootA - hthRootB) * (hthRootA - hthRootC) * (hthRootB - hthRootC))‖ < 1 / 2 := by
  have hab_ne : hthRootA - hthRootB ≠ 0 := sub_ne_zero.mpr hthRootA_ne_B
  have hac_ne : hthRootA - hthRootC ≠ 0 := sub_ne_zero.mpr hthRootA_ne_C
  have hbc_ne : hthRootB - hthRootC ≠ 0 := sub_ne_zero.mpr hthRootB_ne_C
  have hab_pos : 0 < ‖hthRootA - hthRootB‖ := norm_pos_iff.mpr hab_ne
  have hac_pos : 0 < ‖hthRootA - hthRootC‖ := norm_pos_iff.mpr hac_ne
  have hbc_pos : 0 < ‖hthRootB - hthRootC‖ := norm_pos_iff.mpr hbc_ne
  have hc_norm : ‖hthRootC‖ = ‖hthRootB‖ := by
    rw [hthRootC_def, Complex.norm_conj]
  have hb_sq_gt : 8 / 5 < ‖hthRootB‖ ^ 2 := by
    rw [hthRootB_normSq_eq, lt_div_iff₀ (by linarith [half_lt_hthRootA_re])]
    linarith [hthRootA_re_lt]
  have hab_sq_gt : 7 / 4 < ‖hthRootA - hthRootB‖ ^ 2 := by
    rw [hthRootA_sub_B_norm_sq]
    nlinarith [half_lt_hthRootA_re]
  have hbc_sq_gt : 6 < ‖hthRootB - hthRootC‖ ^ 2 := by
    rw [hthRootB_sub_C_norm_sq]
    have h4 : 32 / 5 < 4 / hthRootA.re := by
      rw [lt_div_iff₀ (by linarith [half_lt_hthRootA_re])]
      linarith [hthRootA_re_lt]
    have h1r : (1 - hthRootA.re) ^ 2 < 1 / 4 := by
      nlinarith [half_lt_hthRootA_re, hthRootA_re_lt]
    linarith
  have hb_gt_one : 1 < ‖hthRootB‖ := by
    nlinarith [norm_nonneg hthRootB]
  have hb_pos : 0 < ‖hthRootB‖ := by linarith
  have hpow_le : ‖hthRootB‖ ^ (2 - (n : ℤ)) ≤ ‖hthRootB‖⁻¹ := by
    have hexp : 2 - (n : ℤ) = (-1 : ℤ) + (-((n - 3 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (ne_of_gt hb_pos), zpow_neg_one, zpow_neg, zpow_natCast]
    have hge1 : 1 ≤ ‖hthRootB‖ ^ (n - 3) := one_le_pow₀ (le_of_lt hb_gt_one)
    have hinv_le : (‖hthRootB‖ ^ (n - 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    calc
      ‖hthRootB‖⁻¹ * (‖hthRootB‖ ^ (n - 3))⁻¹ ≤ ‖hthRootB‖⁻¹ * 1 := by gcongr
      _ = ‖hthRootB‖⁻¹ := mul_one _
  have hbound :
      ‖(-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
          hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)) /
        ((hthRootA - hthRootB) * (hthRootA - hthRootC) * (hthRootB - hthRootC))‖ ≤
        2 / (‖hthRootB‖ * ‖hthRootA - hthRootB‖ * ‖hthRootB - hthRootC‖) := by
    rw [norm_div, norm_mul, norm_mul]
    have hnum :
        ‖-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
            hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)‖ ≤
          2 * ‖hthRootB‖⁻¹ * ‖hthRootA - hthRootB‖ := by
      calc
        ‖-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
            hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)‖
          ≤ ‖-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC)‖ +
              ‖hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)‖ := norm_add_le _ _
        _ = ‖hthRootB‖ ^ (2 - (n : ℤ)) * ‖hthRootA - hthRootB‖ +
              ‖hthRootB‖ ^ (2 - (n : ℤ)) * ‖hthRootA - hthRootB‖ := by
            rw [norm_mul, norm_neg, norm_zpow, norm_mul, norm_zpow, hc_norm, hthRootA_sub_C_norm]
        _ = 2 * ‖hthRootB‖ ^ (2 - (n : ℤ)) * ‖hthRootA - hthRootB‖ := by ring
        _ ≤ 2 * ‖hthRootB‖⁻¹ * ‖hthRootA - hthRootB‖ := by gcongr
    rw [hthRootA_sub_C_norm]
    calc
      ‖-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
          hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)‖ /
        (‖hthRootA - hthRootB‖ * ‖hthRootA - hthRootB‖ * ‖hthRootB - hthRootC‖)
        ≤ (2 * ‖hthRootB‖⁻¹ * ‖hthRootA - hthRootB‖) /
            (‖hthRootA - hthRootB‖ * ‖hthRootA - hthRootB‖ * ‖hthRootB - hthRootC‖) := by gcongr
      _ = 2 / (‖hthRootB‖ * ‖hthRootA - hthRootB‖ * ‖hthRootB - hthRootC‖) := by
          have hb_ne : ‖hthRootB‖ ≠ 0 := ne_of_gt hb_pos
          have hab_ne' : ‖hthRootA - hthRootB‖ ≠ 0 := ne_of_gt hab_pos
          have hbc_ne' : ‖hthRootB - hthRootC‖ ≠ 0 := ne_of_gt hbc_pos
          field_simp
  set R : ℝ :=
    ‖(-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
        hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)) /
      ((hthRootA - hthRootB) * (hthRootA - hthRootC) * (hthRootB - hthRootC))‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  set D : ℝ := ‖hthRootB‖ * ‖hthRootA - hthRootB‖ * ‖hthRootB - hthRootC‖
  have hD_pos : 0 < D := by positivity
  have hab_bc_sq : 21 / 2 < ‖hthRootA - hthRootB‖ ^ 2 * ‖hthRootB - hthRootC‖ ^ 2 := by
    nlinarith [sq_nonneg ‖hthRootA - hthRootB‖, sq_nonneg ‖hthRootB - hthRootC‖]
  have hD_sq : 84 / 5 < D ^ 2 := by
    have hD_eq :
        D ^ 2 = ‖hthRootB‖ ^ 2 * (‖hthRootA - hthRootB‖ ^ 2 * ‖hthRootB - hthRootC‖ ^ 2) := by
      dsimp [D]
      ring
    rw [hD_eq]
    nlinarith [sq_nonneg ‖hthRootB‖]
  have hR_sq : R ^ 2 < (1 / 2) ^ 2 := by
    have h1 : R ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ hR_nonneg hbound 2
    have h2 : (2 / D) ^ 2 = 4 / D ^ 2 := by ring
    have h3 : 4 / D ^ 2 < (1 / 2) ^ 2 := by
      rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        div_lt_div_iff₀ (sq_pos_of_pos hD_pos) (by norm_num)]
      linarith
    linarith
  nlinarith

/-! ### Rounding closed form for $a_{HTH}(n)$ and $a_{THT}(n)$ (Equation `\ref{HTHa}`) -/

private lemma firstAppearanceCount_HTH_rec_cast {K : Type*} [CommRing K] {k : ℕ} (hk : 4 ≤ k) :
    (firstAppearanceCount wordHTH k : K) =
      2 * (firstAppearanceCount wordHTH (k - 1) : K) +
        (-1) * (firstAppearanceCount wordHTH (k - 2) : K) +
        1 * (firstAppearanceCount wordHTH (k - 3) : K) := by
  have hsum :
      firstAppearanceCount wordHTH ((k - 3) + 3) +
        firstAppearanceCount wordHTH ((k - 3) + 1) =
        2 * firstAppearanceCount wordHTH ((k - 3) + 2) +
          firstAppearanceCount wordHTH (k - 3) :=
    firstAppearanceCount_HTH_add_three_sum (by omega : 1 ≤ k - 3)
  have hk3 : k - 3 + 3 = k := by omega
  have hk2 : k - 3 + 2 = k - 1 := by omega
  have hk1 : k - 3 + 1 = k - 2 := by omega
  rw [hk3, hk2, hk1] at hsum
  have hsumK := congrArg (Nat.cast : ℕ → K) hsum
  push_cast at hsumK
  linear_combination hsumK

/-- Corollary 3.5 (``): for every $n \ge 3$,
$a_{HTH}(n) = \mathrm{Round}\!\left[\mathrm{Re}\!\left(\frac{a^{2-n}}{(a-b)(a-c)}\right)\right]$.
-/
theorem firstAppearanceCount_HTH_round {n : ℕ} (hn : 3 ≤ n) :
    (firstAppearanceCount wordHTH n : ℤ) =
      round
        ((hthRootA ^ (2 - (n : ℤ)) / ((hthRootA - hthRootB) * (hthRootA - hthRootC))).re) := by
  have hclosed :=
    rec3_closedForm (K := ℂ) (A := 2) (B := -1) (C := 1)
      (a := fun k ↦ (firstAppearanceCount wordHTH k : ℂ))
      (by exact_mod_cast firstAppearanceCount_HTH_one)
      (by exact_mod_cast firstAppearanceCount_HTH_two)
      (by exact_mod_cast firstAppearanceCount_HTH_three)
      (fun _ hk ↦ firstAppearanceCount_HTH_rec_cast hk)
      one_ne_zero hthRootA_ne_B hthRootA_ne_C hthRootB_ne_C
      (fun x ↦ by
        calc
          1 * x ^ 3 + (-1) * x ^ 2 + 2 * x - 1 = x ^ 3 - x ^ 2 + 2 * x - 1 := by ring
          _ = (x - hthRootA) * (x - hthRootB) * (x - hthRootC) := hth_factor x
          _ = 1 * (x - hthRootA) * (x - hthRootB) * (x - hthRootC) := by ring)
      (by omega : 1 ≤ n)
  have hac_ne : hthRootA - hthRootC ≠ 0 := sub_ne_zero.mpr hthRootA_ne_C
  have hbc_ne : hthRootB - hthRootC ≠ 0 := sub_ne_zero.mpr hthRootB_ne_C
  set rem : ℂ :=
    (-hthRootB ^ (2 - (n : ℤ)) * (hthRootA - hthRootC) +
        hthRootC ^ (2 - (n : ℤ)) * (hthRootA - hthRootB)) /
      ((hthRootA - hthRootB) * (hthRootA - hthRootC) * (hthRootB - hthRootC))
  have hsplit :
      (firstAppearanceCount wordHTH n : ℂ) =
        hthRootA ^ (2 - (n : ℤ)) / ((hthRootA - hthRootB) * (hthRootA - hthRootC)) + rem := by
    rw [hclosed]
    dsimp [rem]
    field_simp
    ring
  have hre :
      (firstAppearanceCount wordHTH n : ℝ) =
        (hthRootA ^ (2 - (n : ℤ)) / ((hthRootA - hthRootB) * (hthRootA - hthRootC))).re +
          rem.re := by
    have h := congrArg Complex.re hsplit
    simpa using h
  have hrem_abs : |rem.re| < 1 / 2 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm rem) (hth_rem_norm_lt_half hn)
  have hrem_bounds := abs_lt.mp hrem_abs
  symm
  rw [round_eq_iff]
  push_cast
  constructor <;> linarith

/-- Bit-complement dual of `firstAppearanceCount_HTH_round` for $W = THT$. -/
theorem firstAppearanceCount_THT_round {n : ℕ} (hn : 3 ≤ n) :
    (firstAppearanceCount wordTHT n : ℤ) =
      round
        ((hthRootA ^ (2 - (n : ℤ)) / ((hthRootA - hthRootB) * (hthRootA - hthRootC))).re) := by
  rw [firstAppearanceCount_THT_eq_HTH]
  exact firstAppearanceCount_HTH_round hn

/-! ### Partial and infinite generating functions for `HTH` and `THT` -/

/-- Corollary 3.5 (partial generating polynomial): for $m \ge 3$, $x \ne 0$, and
$x^3 - x^2 + 2x - 1 \ne 0$,
$$f_{HTH,m}(x) = \frac{-x^3}{x^3 - x^2 + 2x - 1}
\left(1 - x^m\left(\frac{a_{HTH}(m+1)}{x^2} + \frac{-a_{HTH}(m) + a_{HTH}(m-1)}{x} +
a_{HTH}(m)\right)\right).$$ -/
theorem partialGenFun_HTH {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : x ^ 3 - x ^ 2 + 2 * x - 1 ≠ 0) :
    partialGenFun wordHTH m x =
      (-x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) *
        (1 - x ^ m * ((firstAppearanceCount wordHTH (m + 1) : ℝ) / x ^ 2 +
          (-(firstAppearanceCount wordHTH m : ℝ) +
            (firstAppearanceCount wordHTH (m - 1) : ℝ)) / x +
          (firstAppearanceCount wordHTH m : ℝ))) := by
  rw [partialGenFun_def]
  have hden' : 1 * x ^ 3 + (-1) * x ^ 2 + 2 * x - 1 ≠ 0 := by
    convert hden using 1
    ring
  have hrec3 :=
    rec3_partialGenFun (K := ℝ) (A := 2) (B := -1) (C := 1)
      (a := fun n ↦ (firstAppearanceCount wordHTH n : ℝ))
      (by exact_mod_cast firstAppearanceCount_HTH_one)
      (by exact_mod_cast firstAppearanceCount_HTH_two)
      (by exact_mod_cast firstAppearanceCount_HTH_three)
      (fun _ hk ↦ firstAppearanceCount_HTH_rec_cast hk)
      hm hx hden'
  convert hrec3 using 3 <;> ring

/-- Bit-complement dual of `partialGenFun_HTH` for $W = THT$. -/
theorem partialGenFun_THT {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : x ^ 3 - x ^ 2 + 2 * x - 1 ≠ 0) :
    partialGenFun wordTHT m x =
      (-x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) *
        (1 - x ^ m * ((firstAppearanceCount wordTHT (m + 1) : ℝ) / x ^ 2 +
          (-(firstAppearanceCount wordTHT m : ℝ) +
            (firstAppearanceCount wordTHT (m - 1) : ℝ)) / x +
          (firstAppearanceCount wordTHT m : ℝ))) := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  rw [partialGenFun_def, hfn, ← partialGenFun_def]
  exact partialGenFun_HTH hm hx hden

private lemma hth_cubic_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < hthRootA.re) :
    x ^ 3 - x ^ 2 + 2 * x - 1 ≠ 0 := by
  intro h0
  have h0C : ((x : ℂ) - hthRootA) * ((x : ℂ) - hthRootB) * ((x : ℂ) - hthRootC) = 0 := by
    rw [← hth_factor (x : ℂ)]
    exact_mod_cast h0
  rcases mul_eq_zero.mp h0C with hAB | hC
  · rcases mul_eq_zero.mp hAB with hA | hB
    · have hre := congrArg Complex.re hA
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hle : x ≤ |x| := le_abs_self x
      linarith
    · have him := congrArg Complex.im hB
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
      linarith [hthRootB_im_neg]
  · have him := congrArg Complex.im hC
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
    linarith [hthRootC_im_pos]

private lemma exists_hth_geom_bound :
    ∃ M : ℝ, ∀ n : ℕ, ‖(firstAppearanceCount wordHTH n : ℝ)‖ ≤ M * (hthRootA.re⁻¹) ^ n := by
  have ha_pos : 0 < hthRootA.re := by linarith [half_lt_hthRootA_re]
  have ha_lt_one : hthRootA.re < 1 := by linarith [hthRootA_re_lt]
  have hinv_gt_one : 1 < hthRootA.re⁻¹ := (one_lt_inv₀ ha_pos).mpr ha_lt_one
  have hab_ne : hthRootA - hthRootB ≠ 0 := sub_ne_zero.mpr hthRootA_ne_B
  have hac_ne : hthRootA - hthRootC ≠ 0 := sub_ne_zero.mpr hthRootA_ne_C
  have hab_pos : 0 < ‖hthRootA - hthRootB‖ := norm_pos_iff.mpr hab_ne
  have hac_pos : 0 < ‖hthRootA - hthRootC‖ := norm_pos_iff.mpr hac_ne
  let M : ℝ := hthRootA.re ^ 2 / (‖hthRootA - hthRootB‖ * ‖hthRootA - hthRootC‖) + 1
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, fun n ↦ ?_⟩
  rw [Real.norm_natCast]
  cases n with
  | zero => simp [firstAppearanceCount_threeLetter_zero length_wordHTH, hM_nonneg]
  | succ k =>
    cases k with
    | zero =>
      rw [firstAppearanceCount_HTH_one, Nat.cast_zero]
      positivity
    | succ k' =>
      cases k' with
      | zero =>
        rw [firstAppearanceCount_HTH_two, Nat.cast_zero]
        positivity
      | succ k'' =>
        set m : ℕ := k'' + 3
        set z : ℂ := hthRootA ^ (2 - (m : ℤ)) / ((hthRootA - hthRootB) * (hthRootA - hthRootC))
        have hround := firstAppearanceCount_HTH_round (show 3 ≤ m by omega)
        have hbounds := round_eq_iff.mp hround.symm
        have hle_z : (firstAppearanceCount wordHTH m : ℝ) ≤ ‖z‖ + 1 / 2 := by
          have h1 : (firstAppearanceCount wordHTH m : ℝ) - 1 / 2 ≤ z.re := by
            exact_mod_cast hbounds.1
          linarith [Complex.abs_re_le_norm z, le_abs_self z.re]
        have hz_norm : ‖z‖ =
            (hthRootA.re ^ 2 / (‖hthRootA - hthRootB‖ * ‖hthRootA - hthRootC‖)) *
              (hthRootA.re⁻¹) ^ m := by
          dsimp [z]
          rw [norm_div, norm_mul, norm_zpow, ← hthRootA_re_eq]
          simp only [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha_pos), Complex.ofReal_re]
          have hpow : hthRootA.re ^ (2 - (m : ℤ)) = hthRootA.re ^ 2 * (hthRootA.re⁻¹) ^ m := by
            rw [zpow_sub₀ (ne_of_gt ha_pos), zpow_ofNat, zpow_natCast, div_eq_mul_inv, inv_pow]
          rw [hpow]
          ring
        have h1_le_pow : 1 ≤ (hthRootA.re⁻¹) ^ m := one_le_pow₀ (le_of_lt hinv_gt_one)
        calc
          (firstAppearanceCount wordHTH m : ℝ) ≤ ‖z‖ + 1 / 2 := hle_z
          _ ≤ ‖z‖ + 1 * (hthRootA.re⁻¹) ^ m := by linarith
          _ = M * (hthRootA.re⁻¹) ^ m := by
              rw [hz_norm]
              dsimp [M]
              ring

/-- Corollary 3.5: for $|x| < a$,
$\sum_{n=0}^\infty a_{HTH}(n+1) x^{n+1} = \frac{-x^3}{x^3 - x^2 + 2x - 1}$. -/
theorem hasSum_genFun_HTH {x : ℝ} (hx : |x| < hthRootA.re) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHTH (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) := by
  obtain ⟨M, hM⟩ := exists_hth_geom_bound
  have ha_pos : 0 < hthRootA.re := by linarith [half_lt_hthRootA_re]
  have hxR : ‖x‖ * hthRootA.re⁻¹ < 1 := by
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, div_lt_one ha_pos]
    exact hx
  have hden' : 1 * x ^ 3 + (-1) * x ^ 2 + 2 * x - 1 ≠ 0 := by
    convert hth_cubic_ne_zero_of_abs_lt hx using 1
    ring
  have hsum :=
    rec3_hasSum_of_bound (K := ℝ) (A := 2) (B := -1) (C := 1)
      (a := fun n ↦ (firstAppearanceCount wordHTH n : ℝ))
      (by exact_mod_cast firstAppearanceCount_HTH_one)
      (by exact_mod_cast firstAppearanceCount_HTH_two)
      (by exact_mod_cast firstAppearanceCount_HTH_three)
      (fun _ hk ↦ firstAppearanceCount_HTH_rec_cast hk)
      hden' (inv_nonneg.mpr (le_of_lt ha_pos)) hxR hM
  convert hsum using 2
  ring

/-- Bit-complement dual of `hasSum_genFun_HTH` for $W = THT$. -/
theorem hasSum_genFun_THT {x : ℝ} (hx : |x| < hthRootA.re) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordTHT (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) := by
  simpa only [firstAppearanceCount_THT_eq_HTH] using hasSum_genFun_HTH hx

/-- Corollary 3.5: for $|x| < a$, $f_{HTH}(x) = \frac{-x^3}{x^3 - x^2 + 2x - 1}$. -/
theorem genFun_HTH {x : ℝ} (hx : |x| < hthRootA.re) :
    genFun wordHTH x = -x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1) := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHTH k : ℝ)) n (fun _ ↦ x))
      (-x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HTH hx
  exact h0.tsum_eq

/-- Bit-complement dual of `genFun_HTH` for $W = THT$. -/
theorem genFun_THT {x : ℝ} (hx : |x| < hthRootA.re) :
    genFun wordTHT x = -x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1) := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  rw [genFun_def, genSeries_def, hfn, ← genSeries_def, ← genFun_def]
  exact genFun_HTH hx

/-! ### Expectation, variance, and standard deviation for `HTH` and `THT` -/

private noncomputable def hthRatFun (x : ℝ) : ℝ :=
  -x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)

private lemma hasDerivAt_hthRatFun {x : ℝ} (hq : x ^ 3 - x ^ 2 + 2 * x - 1 ≠ 0) :
    HasDerivAt hthRatFun
      ((x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2) / (x ^ 3 - x ^ 2 + 2 * x - 1) ^ 2) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3) (-3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-1 : ℝ)
  have hq' : HasDerivAt (fun t : ℝ ↦ t ^ 3 - t ^ 2 + 2 * t - 1) (3 * x ^ 2 - 2 * x + 2) x := by
    have h1 := ((hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)).add
      ((hasDerivAt_id x).const_mul (2 : ℝ))
    simpa using h1.sub_const 1
  have hdiv := hp.div hq' hq
  have hval :
      (-3 * x ^ 2 * (x ^ 3 - x ^ 2 + 2 * x - 1) - -x ^ 3 * (3 * x ^ 2 - 2 * x + 2)) /
          (x ^ 3 - x ^ 2 + 2 * x - 1) ^ 2 =
        (x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2) / (x ^ 3 - x ^ 2 + 2 * x - 1) ^ 2 := by
    ring
  rwa [hval] at hdiv

private lemma deriv_hthRatFun_half : deriv hthRatFun (1 / 2) = 20 := by
  have hq : (1 / 2 : ℝ) ^ 3 - (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) - 1 ≠ 0 := by norm_num
  rw [(hasDerivAt_hthRatFun hq).deriv]
  norm_num

private lemma deriv_deriv_hthRatFun_half : deriv (deriv hthRatFun) (1 / 2) = 592 := by
  let q : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 + 2 * x - 1
  have hq_cont : Continuous q := by
    dsimp [q]
    fun_prop
  have hq_half : q (1 / 2) ≠ 0 := by
    dsimp [q]
    norm_num
  have hev : deriv hthRatFun =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun x ↦ (x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2) / (q x) ^ 2 := by
    filter_upwards [hq_cont.continuousAt.eventually_ne hq_half] with x hx
    exact (hasDerivAt_hthRatFun hx).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2)
      (4 * (1 / 2 : ℝ) ^ 3 - 12 * (1 / 2 : ℝ) ^ 2 + 6 * (1 / 2 : ℝ)) (1 / 2) := by
    have h1 := ((hasDerivAt_pow 4 (1 / 2 : ℝ)).sub
      ((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul (4 : ℝ))).add
      ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (3 : ℝ))
    convert h1 using 1
    ring
  have hq_deriv : HasDerivAt q (3 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) + 2) (1 / 2) := by
    dsimp [q]
    have h1 := ((hasDerivAt_pow 3 (1 / 2 : ℝ)).sub (hasDerivAt_pow 2 (1 / 2 : ℝ))).add
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 : ℝ))
    simpa using h1.sub_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ (q x) ^ 2)
      (2 * q (1 / 2) * (3 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) + 2)) (1 / 2) := by
    convert hq_deriv.pow 2 using 1
    ring
  have hquot :
      deriv (fun x : ℝ ↦ (x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2) / (q x) ^ 2) (1 / 2) =
        ((4 * (1 / 2 : ℝ) ^ 3 - 12 * (1 / 2 : ℝ) ^ 2 + 6 * (1 / 2 : ℝ)) * (q (1 / 2)) ^ 2 -
          ((1 / 2 : ℝ) ^ 4 - 4 * (1 / 2 : ℝ) ^ 3 + 3 * (1 / 2 : ℝ) ^ 2) *
            (2 * q (1 / 2) * (3 * (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) + 2))) /
          ((q (1 / 2)) ^ 2) ^ 2 :=
    (hnum.div hden (pow_ne_zero 2 hq_half)).deriv
  rw [hquot]
  dsimp [q]
  norm_num

/-- Corollary 3.5: the expected number of fair coin flips until `HTH` first appears is
$\mu_{HTH} = 10$. -/
theorem expectedFlips_HTH : expectedFlips wordHTH = 10 := by
  have hfn : (fun x : ℝ ↦ -x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) = hthRatFun := rfl
  rw [expectedFlips_eq_of_hasSum half_lt_hthRootA_re (fun _ hx ↦ hasSum_genFun_HTH hx), hfn,
    deriv_hthRatFun_half]
  norm_num

/-- Corollary 3.5: the variance of the number of fair coin flips until `HTH` first appears is
$\mathrm{Var}_{HTH} = 58$. -/
theorem varianceFlips_HTH : varianceFlips wordHTH = 58 := by
  have hfn : (fun x : ℝ ↦ -x ^ 3 / (x ^ 3 - x ^ 2 + 2 * x - 1)) = hthRatFun := rfl
  rw [varianceFlips_eq_of_hasSum half_lt_hthRootA_re (fun _ hx ↦ hasSum_genFun_HTH hx), hfn,
    deriv_deriv_hthRatFun_half, expectedFlips_HTH]
  norm_num

/-- Corollary 3.5: the standard deviation of the number of fair coin flips until `HTH` first
appears is $\sigma_{HTH} = \sqrt{58}$. -/
theorem stdDevFlips_HTH : stdDevFlips wordHTH = Real.sqrt 58 := by
  rw [stdDevFlips_def, varianceFlips_HTH]

/-- Bit-complement dual of `expectedFlips_HTH` for $W = THT$: $\mu_{THT} = 10$. -/
theorem expectedFlips_THT : expectedFlips wordTHT = 10 := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  simp only [expectedFlips_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← expectedFlips_def]
  exact expectedFlips_HTH

/-- Bit-complement dual of `varianceFlips_HTH` for $W = THT$: $\mathrm{Var}_{THT} = 58$. -/
theorem varianceFlips_THT : varianceFlips wordTHT = 58 := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  simp only [varianceFlips_def, expectedFlips_THT, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← expectedFlips_HTH, ← varianceFlips_def]
  exact varianceFlips_HTH

/-- Bit-complement dual of `stdDevFlips_HTH` for $W = THT$: $\sigma_{THT} = \sqrt{58}$. -/
theorem stdDevFlips_THT : stdDevFlips wordTHT = Real.sqrt 58 := by
  rw [stdDevFlips_def, varianceFlips_THT]

/-! ### Tail probability erratum disproof and sharp repair -/

/-- Counterexample at $N = 3$ to the tail-probability formula
$p_{HTH}(\ge N) = \frac{6 a_{HTH}(N) - a_{HTH}(N-1)}{2^{N-1}}$ printed in Corollary 3.5:
$p_{HTH}(\ge 3) = 1 \ne \frac{3}{2}$. -/
theorem probAtLeast_HTH_three_ne_paper_formula :
    probAtLeast wordHTH 3 ≠
      (6 * (firstAppearanceCount wordHTH 3 : ℝ) -
        (firstAppearanceCount wordHTH 2 : ℝ)) / (2 : ℝ) ^ (3 - 1) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [probAtLeast_def, probAtMost_def, show (3 : ℕ) - 1 = 2 by rfl, hIcc]
  simp [firstAppearanceProb_def, firstAppearanceCount_HTH_one,
    firstAppearanceCount_HTH_two, firstAppearanceCount_HTH_three]
  norm_num

/-- Sharp tail-probability identity for $W = HTH$ (repairing Corollary 3.5): for every $N \ge 2$,
$$p_{HTH}(\ge N) = \frac{2 a_{HTH}(N + 1) + a_{HTH}(N - 1)}{2^{N - 1}}.$$ -/
theorem probAtLeast_HTH {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordHTH N =
      (2 * (firstAppearanceCount wordHTH (N + 1) : ℝ) +
        (firstAppearanceCount wordHTH (N - 1) : ℝ)) / (2 : ℝ) ^ (N - 1) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have ha4 : firstAppearanceCount wordHTH 4 = 2 := by
      simpa [firstAppearanceCount_HTH_three, firstAppearanceCount_HTH_two,
        firstAppearanceCount_HTH_one] using firstAppearanceCount_HTH_add_three (n := 1) (by omega)
    rw [probAtLeast_def, probAtMost_def, Finset.Icc_self, Finset.sum_singleton]
    simp [firstAppearanceProb_def, firstAppearanceCount_HTH_one]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN3) with rfl | hN4
  · have ha4 : firstAppearanceCount wordHTH 4 = 2 := by
      simpa [firstAppearanceCount_HTH_three, firstAppearanceCount_HTH_two,
        firstAppearanceCount_HTH_one] using firstAppearanceCount_HTH_add_three (n := 1) (by omega)
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [probAtLeast_def, probAtMost_def, show (3 : ℕ) - 1 = 2 by rfl, hIcc]
    simp [firstAppearanceProb_def, firstAppearanceCount_HTH_one,
      firstAppearanceCount_HTH_two, ha4]
    norm_num
  · set m : ℕ := N - 1
    have hm : 3 ≤ m := by omega
    have hN_eq : N = m + 1 := by omega
    rw [probAtLeast_def, probAtMost_eq_partialGenFun,
      partialGenFun_HTH hm (by norm_num) (by norm_num)]
    have hrec :
        2 * (firstAppearanceCount wordHTH (m + 2) : ℝ) +
          (firstAppearanceCount wordHTH m : ℝ) =
          4 * (firstAppearanceCount wordHTH (m + 1) : ℝ) -
            (firstAppearanceCount wordHTH m : ℝ) +
            2 * (firstAppearanceCount wordHTH (m - 1) : ℝ) := by
      have hsum :
          firstAppearanceCount wordHTH ((m - 1) + 3) +
            firstAppearanceCount wordHTH ((m - 1) + 1) =
            2 * firstAppearanceCount wordHTH ((m - 1) + 2) +
              firstAppearanceCount wordHTH (m - 1) :=
        firstAppearanceCount_HTH_add_three_sum (by omega : 1 ≤ m - 1)
      have hm3 : m - 1 + 3 = m + 2 := by omega
      have hm2 : m - 1 + 2 = m + 1 := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm3, hm2, hm1] at hsum
      have hsumR :
          (firstAppearanceCount wordHTH (m + 2) : ℝ) +
            (firstAppearanceCount wordHTH m : ℝ) =
            2 * (firstAppearanceCount wordHTH (m + 1) : ℝ) +
              (firstAppearanceCount wordHTH (m - 1) : ℝ) := by
        exact_mod_cast hsum
      linarith
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hfrac :
        (-(1 / 2 : ℝ) ^ 3 / ((1 / 2 : ℝ) ^ 3 - (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) - 1)) = 1 := by
      norm_num
    rw [hN_eq]
    rw [hfrac, one_mul, sub_sub_cancel, one_div, inv_pow,
      ← div_eq_inv_mul, div_eq_div_iff h2ne h2ne, hrec]
    field_simp
    ring

/-- Bit-complement dual of `probAtLeast_HTH` for $W = THT$: for every $N \ge 2$,
$p_{THT}(\ge N) = \frac{2 a_{THT}(N + 1) + a_{THT}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_THT {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordTHT N =
      (2 * (firstAppearanceCount wordTHT (N + 1) : ℝ) +
        (firstAppearanceCount wordTHT (N - 1) : ℝ)) / (2 : ℝ) ^ (N - 1) := by
  have hfn : firstAppearanceCount wordTHT = firstAppearanceCount wordHTH :=
    funext firstAppearanceCount_THT_eq_HTH
  simp only [probAtLeast_def, probAtMost_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← probAtMost_def, ← probAtLeast_def]
  exact probAtLeast_HTH hN

private lemma firstAppearanceCount_HTH_twentyOne_twentyThree :
    firstAppearanceCount wordHTH 21 = 23833 ∧ firstAppearanceCount wordHTH 23 = 73396 := by
  have h13 : firstAppearanceCount wordHTH 13 = 265 := by
    have ht := congrArg (fun l : List ℕ ↦ l[12]?) firstAppearanceCount_HTH_table15
    simpa [List.Ico] using ht
  have h14 : firstAppearanceCount wordHTH 14 = 465 := by
    have ht := congrArg (fun l : List ℕ ↦ l[13]?) firstAppearanceCount_HTH_table15
    simpa [List.Ico] using ht
  have h15 : firstAppearanceCount wordHTH 15 = 816 := by
    have ht := congrArg (fun l : List ℕ ↦ l[14]?) firstAppearanceCount_HTH_table15
    simpa [List.Ico] using ht
  have h16 : firstAppearanceCount wordHTH 16 = 1432 := by
    simpa [h15, h14, h13] using firstAppearanceCount_HTH_add_three (n := 13) (by omega)
  have h17 : firstAppearanceCount wordHTH 17 = 2513 := by
    simpa [h16, h15, h14] using firstAppearanceCount_HTH_add_three (n := 14) (by omega)
  have h18 : firstAppearanceCount wordHTH 18 = 4410 := by
    simpa [h17, h16, h15] using firstAppearanceCount_HTH_add_three (n := 15) (by omega)
  have h19 : firstAppearanceCount wordHTH 19 = 7739 := by
    simpa [h18, h17, h16] using firstAppearanceCount_HTH_add_three (n := 16) (by omega)
  have h20 : firstAppearanceCount wordHTH 20 = 13581 := by
    simpa [h19, h18, h17] using firstAppearanceCount_HTH_add_three (n := 17) (by omega)
  have h21 : firstAppearanceCount wordHTH 21 = 23833 := by
    simpa [h20, h19, h18] using firstAppearanceCount_HTH_add_three (n := 18) (by omega)
  have h22 : firstAppearanceCount wordHTH 22 = 41824 := by
    simpa [h21, h20, h19] using firstAppearanceCount_HTH_add_three (n := 19) (by omega)
  have h23 : firstAppearanceCount wordHTH 23 = 73396 := by
    simpa [h22, h21, h20] using firstAppearanceCount_HTH_add_three (n := 20) (by omega)
  exact ⟨h21, h23⟩

/-- Corollary 3.5: $p_{HTH}(\ge 22) = \frac{170625}{2097152}$. -/
theorem probAtLeast_HTH_twentyTwo : probAtLeast wordHTH 22 = 170625 / 2097152 := by
  obtain ⟨h21, h23⟩ := firstAppearanceCount_HTH_twentyOne_twentyThree
  rw [probAtLeast_HTH (by omega : 2 ≤ 22), show (22 : ℕ) + 1 = 23 by rfl,
    show (22 : ℕ) - 1 = 21 by rfl, h23, h21]
  norm_num

/-- Corollary 3.5: $|p_{HTH}(\ge 22) - \frac{1}{10}| < \frac{1}{50}$
($p_{HTH}(\ge 22) \approx 0.1$). -/
theorem abs_probAtLeast_HTH_twentyTwo_sub : |probAtLeast wordHTH 22 - 1 / 10| < 1 / 50 := by
  rw [probAtLeast_HTH_twentyTwo]
  norm_num

end Papers.arxiv_2107_01029
