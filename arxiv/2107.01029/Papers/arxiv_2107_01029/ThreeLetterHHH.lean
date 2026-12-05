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
# Corollary 3.3: Three-Letter Word `HHH` and Its Bit-Complement Dual `TTT`

This module formalizes Corollary 3.3 of Ennis, Holland, Mujawar, Narayanan, Neubrander,
Neubrander, and Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`), under
standard Lean axioms.

## Main declarations

- `hhhK`, `hhhRootA`, `hhhRootB`, `hhhRootC`, `hhh_factor`, `half_lt_hhhRootA_re`, and
  `hhhRootA_re_lt`: Cardano roots $a, b, c = \overline{b}$ of $x^3 + x^2 + x - 1 = 0$ and
  bounds $\frac{1}{2} < a < \frac{5}{9}$.
- `firstAppearanceCount_HHH_round` and `firstAppearanceCount_TTT_round`: the exact rounding
  formula `(\ref{HHH})`
  $a_W(n) = \mathrm{Round}[\mathrm{Re}(a^{2-n} / ((a - b)(a - c)))]$ for $n \ge 1$ and
  $W \in \{HHH, TTT\}$.
- `partialGenFun_HHH`, `hasSum_genFun_HHH`, `genFun_HHH` (and `wordTTT` duals): the finite
  generating polynomial $f_{W,m}(x)$ and infinite generating function
  $f_W(x) = \frac{-x^3}{x^3 + x^2 + x - 1}$ for $|x| < a$.
- `expectedFlips_HHH`, `varianceFlips_HHH`, `stdDevFlips_HHH` (and `wordTTT` duals): waiting-time
  moments $\mu_W = 14$, $\mathrm{Var}_W = 142$, and standard deviation $\sigma_W = \sqrt{142}$.
- `probAtLeast_HHH`, `probAtLeast_TTT`, `probAtLeast_HHH_thirty`, and
  `abs_probAtLeast_HHH_thirty_sub`: tail probability
  $p_W(\ge N) = \frac{2 a_W(N+2) - a_W(N-1)}{2^{N-1}}$ for all $N \ge 2$ and the evaluation
  $p_{HHH}(\ge 30) = \frac{840595}{8388608} \approx 0.1$.

## Source correspondence

- Corollary 3.3 (``): `PaperFinalEdits.tex`, Section 3 (lines 389–437).

## Formalization Notes

None.
-/

open Filter Topology
open scoped BigOperators

public section

namespace Papers.arxiv_2107_01029

/-! ### Cardano roots of $x^3 + x^2 + x - 1 = 0$ -/

/-- Auxiliary real constant $K = (17 + 3\sqrt{33})^{1/3}$ in Cardano's formula for the roots of
$x^3 + x^2 + x - 1 = 0$. -/
noncomputable def hhhK : ℝ :=
  (17 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3)

theorem hhhK_def : hhhK = (17 + 3 * Real.sqrt 33) ^ ((1 : ℝ) / 3) := by
  rfl

/-- The unique real root $a = -\frac{1}{3} - \frac{2}{3K} + \frac{K}{3}$ of
$x^3 + x^2 + x - 1 = 0$. -/
noncomputable def hhhRootA : ℂ :=
  ((-1 / 3 - 2 / (3 * hhhK) + hhhK / 3 : ℝ) : ℂ)

theorem hhhRootA_def : hhhRootA = ((-1 / 3 - 2 / (3 * hhhK) + hhhK / 3 : ℝ) : ℂ) := by
  rfl

/-- The complex root
$b = \frac{1}{3}\left(-1 + \frac{1 + i\sqrt{3}}{K} - \frac{K(1 - i\sqrt{3})}{2}\right)$ of
$x^3 + x^2 + x - 1 = 0$. -/
noncomputable def hhhRootB : ℂ :=
  (1 / 3 : ℂ) *
    (-1 + (1 + Complex.I * Real.sqrt 3) / (hhhK : ℂ) -
      (hhhK : ℂ) * (1 - Complex.I * Real.sqrt 3) / 2)

theorem hhhRootB_def :
    hhhRootB =
      (1 / 3 : ℂ) *
        (-1 + (1 + Complex.I * Real.sqrt 3) / (hhhK : ℂ) -
          (hhhK : ℂ) * (1 - Complex.I * Real.sqrt 3) / 2) := by
  rfl

/-- The complex conjugate root $c = \overline{b}$ of $x^3 + x^2 + x - 1 = 0$. -/
noncomputable def hhhRootC : ℂ :=
  starRingEnd ℂ hhhRootB

theorem hhhRootC_def : hhhRootC = starRingEnd ℂ hhhRootB := by
  rfl

private lemma fiftySeven_tenth_lt_sqrt33 : (57 / 10 : ℝ) < Real.sqrt 33 := by
  have h57 : Real.sqrt ((57 / 10 : ℝ) ^ 2) = 57 / 10 := Real.sqrt_sq (by norm_num)
  rw [← h57]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt33_lt_twentyThree_fourth : Real.sqrt 33 < 23 / 4 := by
  have h23 : Real.sqrt ((23 / 4 : ℝ) ^ 2) = 23 / 4 := Real.sqrt_sq (by norm_num)
  rw [← h23]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sixteen_fifth_lt_hhhK : (16 / 5 : ℝ) < hhhK := by
  have h33 := fiftySeven_tenth_lt_sqrt33
  have hrad : (16 / 5 : ℝ) ^ 3 < 17 + 3 * Real.sqrt 33 := by linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hrad (by norm_num : (0 : ℝ) < 1 / 3)
  have hlhs : ((16 / 5 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 16 / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hlhs, ← hhhK_def] at hpow
  exact hpow

private lemma hhhK_lt_thirteen_fourth : hhhK < 13 / 4 := by
  have h33 := sqrt33_lt_twentyThree_fourth
  have hrad : 17 + 3 * Real.sqrt 33 < (13 / 4 : ℝ) ^ 3 := by linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hrad (by norm_num : (0 : ℝ) < 1 / 3)
  have hrhs : ((13 / 4 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 13 / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrhs, ← hhhK_def] at hpow
  exact hpow

private lemma hhhK_pos : 0 < hhhK := by
  linarith [sixteen_fifth_lt_hhhK]

private lemma hhhK_ne_zero : hhhK ≠ 0 :=
  ne_of_gt hhhK_pos

private lemma hhhK_cube : hhhK ^ 3 = 17 + 3 * Real.sqrt 33 := by
  have hnonneg : 0 ≤ 17 + 3 * Real.sqrt 33 := by positivity
  rw [hhhK_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Lower bound $\frac{1}{2} < a$ on the real root $a$ of $x^3 + x^2 + x - 1 = 0$. -/
theorem half_lt_hhhRootA_re : 1 / 2 < hhhRootA.re := by
  have hK1 := sixteen_fifth_lt_hhhK
  have hKpos := hhhK_pos
  have hinv : 2 / (3 * hhhK) < 5 / 24 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [hhhRootA_def, Complex.ofReal_re]
  linarith

/-- Upper bound $a < \frac{5}{9}$ on the real root $a$ of $x^3 + x^2 + x - 1 = 0$. -/
theorem hhhRootA_re_lt : hhhRootA.re < 5 / 9 := by
  have hK2 := hhhK_lt_thirteen_fourth
  have hKpos := hhhK_pos
  have hinv : 8 / 39 < 2 / (3 * hhhK) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [hhhRootA_def, Complex.ofReal_re]
  linarith

/-- Factorization $x^3 + x^2 + x - 1 = (x - a)(x - b)(x - c)$ over $\mathbb{C}$. -/
theorem hhh_factor (x : ℂ) :
    x ^ 3 + x ^ 2 + x - 1 = (x - hhhRootA) * (x - hhhRootB) * (x - hhhRootC) := by
  have hK_ne : (hhhK : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhhK_ne_zero
  have h6K_ne : (6 * (hhhK : ℂ)) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hK_ne)
  apply mul_left_cancel₀ h6K_ne
  have hA : (6 * (hhhK : ℂ)) * hhhRootA = 2 * (hhhK : ℂ) ^ 2 - 2 * (hhhK : ℂ) - 4 := by
    rw [hhhRootA_def]
    push_cast
    field_simp
    ring
  have hB : (6 * (hhhK : ℂ)) * hhhRootB =
      -2 * (hhhK : ℂ) + 2 * (1 + Complex.I * Real.sqrt 3) -
        (hhhK : ℂ) ^ 2 * (1 - Complex.I * Real.sqrt 3) := by
    rw [hhhRootB_def]
    field_simp
    ring
  have hC : (6 * (hhhK : ℂ)) * hhhRootC =
      -2 * (hhhK : ℂ) + 2 * (1 - Complex.I * Real.sqrt 3) -
        (hhhK : ℂ) ^ 2 * (1 + Complex.I * Real.sqrt 3) := by
    have hconj : hhhRootC =
        (1 / 3 : ℂ) *
          (-1 + (1 - Complex.I * Real.sqrt 3) / (hhhK : ℂ) -
            (hhhK : ℂ) * (1 + Complex.I * Real.sqrt 3) / 2) := by
      rw [hhhRootC_def, hhhRootB_def]
      simp [map_add, map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    field_simp [hK_ne]
    ring
  have hscale :
      (6 * (hhhK : ℂ)) ^ 3 * ((x - hhhRootA) * (x - hhhRootB) * (x - hhhRootC)) =
        ((6 * (hhhK : ℂ)) * x - (6 * (hhhK : ℂ)) * hhhRootA) *
          ((6 * (hhhK : ℂ)) * x - (6 * (hhhK : ℂ)) * hhhRootB) *
          ((6 * (hhhK : ℂ)) * x - (6 * (hhhK : ℂ)) * hhhRootC) := by
    ring
  rw [hscale, hA, hB, hC]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs33 : ((Real.sqrt 33 : ℝ) : ℂ) ^ 2 = 33 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)
  have hKc : (hhhK : ℂ) ^ 3 = 17 + 3 * (Real.sqrt 33 : ℝ) := by
    exact_mod_cast hhhK_cube
  have hbc :
      ((6 * (hhhK : ℂ)) * x -
        (-2 * (hhhK : ℂ) + 2 * (1 + Complex.I * Real.sqrt 3) -
          (hhhK : ℂ) ^ 2 * (1 - Complex.I * Real.sqrt 3))) *
      ((6 * (hhhK : ℂ)) * x -
        (-2 * (hhhK : ℂ) + 2 * (1 - Complex.I * Real.sqrt 3) -
          (hhhK : ℂ) ^ 2 * (1 + Complex.I * Real.sqrt 3))) =
      ((6 * (hhhK : ℂ)) * x - (-2 * (hhhK : ℂ) + 2 - (hhhK : ℂ) ^ 2)) ^ 2 +
        3 * ((hhhK : ℂ) ^ 2 + 2) ^ 2 := by
    calc
      _ = ((6 * (hhhK : ℂ)) * x - (-2 * (hhhK : ℂ) + 2 - (hhhK : ℂ) ^ 2)) ^ 2 -
            Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * ((hhhK : ℂ) ^ 2 + 2) ^ 2 := by ring
      _ = ((6 * (hhhK : ℂ)) * x - (-2 * (hhhK : ℂ) + 2 - (hhhK : ℂ) ^ 2)) ^ 2 +
            3 * ((hhhK : ℂ) ^ 2 + 2) ^ 2 := by rw [hI2, hs3]; ring
  have hstep1 :
      ((6 * (hhhK : ℂ)) * x - (2 * (hhhK : ℂ) ^ 2 - 2 * (hhhK : ℂ) - 4)) *
        ((6 * (hhhK : ℂ)) * x -
          (-2 * (hhhK : ℂ) + 2 * (1 + Complex.I * Real.sqrt 3) -
            (hhhK : ℂ) ^ 2 * (1 - Complex.I * Real.sqrt 3))) *
        ((6 * (hhhK : ℂ)) * x -
          (-2 * (hhhK : ℂ) + 2 * (1 - Complex.I * Real.sqrt 3) -
            (hhhK : ℂ) ^ 2 * (1 + Complex.I * Real.sqrt 3))) =
        216 * (hhhK : ℂ) ^ 3 * x ^ 3 + 216 * (hhhK : ℂ) ^ 3 * x ^ 2 +
          216 * (hhhK : ℂ) ^ 3 * x - 8 * ((hhhK : ℂ) ^ 3) ^ 2 + 56 * (hhhK : ℂ) ^ 3 + 64 := by
    rw [mul_assoc, hbc]
    ring
  rw [hstep1, hKc]
  calc
    (6 * (hhhK : ℂ)) ^ 3 * (x ^ 3 + x ^ 2 + x - 1) =
        216 * (hhhK : ℂ) ^ 3 * (x ^ 3 + x ^ 2 + x - 1) := by ring
    _ = 216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * (x ^ 3 + x ^ 2 + x - 1) := by rw [hKc]
    _ = 216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x ^ 3 +
          216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x ^ 2 +
          216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x -
          8 * (289 + 102 * (Real.sqrt 33 : ℝ) + 9 * ((Real.sqrt 33 : ℝ) ^ 2)) +
          56 * (17 + 3 * (Real.sqrt 33 : ℝ)) + 64 := by
        rw [hs33]
        ring
    _ = 216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x ^ 3 +
          216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x ^ 2 +
          216 * (17 + 3 * (Real.sqrt 33 : ℝ)) * x -
          8 * (17 + 3 * (Real.sqrt 33 : ℝ)) ^ 2 +
          56 * (17 + 3 * (Real.sqrt 33 : ℝ)) + 64 := by
        ring

private lemma hhhRootA_im : hhhRootA.im = 0 := by
  rw [hhhRootA_def, Complex.ofReal_im]

private lemma hhhRootB_im_pos : 0 < hhhRootB.im := by
  have hKpos := hhhK_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him : hhhRootB.im = (Real.sqrt 3 / hhhK + hhhK * Real.sqrt 3 / 2) / 3 := by
    rw [hhhRootB_def]
    have hdiv : ((1 + Complex.I * Real.sqrt 3) / (hhhK : ℂ)).im = Real.sqrt 3 / hhhK := by
      rw [Complex.div_ofReal_im]
      simp
    have hre1 : ((1 : ℂ) / 3).re = 1 / 3 := by norm_num
    have him1 : ((1 : ℂ) / 3).im = 0 := by norm_num
    simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_im, Complex.neg_im, hdiv, hre1, him1]
    ring
  rw [him]
  positivity

private lemma hhhRootC_im_neg : hhhRootC.im < 0 := by
  rw [hhhRootC_def, Complex.conj_im]
  linarith [hhhRootB_im_pos]

private lemma hhhRootA_ne_B : hhhRootA ≠ hhhRootB := by
  intro h
  have him := congrArg Complex.im h
  linarith [hhhRootA_im, hhhRootB_im_pos]

private lemma hhhRootA_ne_C : hhhRootA ≠ hhhRootC := by
  intro h
  have him := congrArg Complex.im h
  linarith [hhhRootA_im, hhhRootC_im_neg]

private lemma hhhRootB_ne_C : hhhRootB ≠ hhhRootC := by
  intro h
  have him := congrArg Complex.im h
  linarith [hhhRootB_im_pos, hhhRootC_im_neg]

private lemma hhhRootA_re_eq : (hhhRootA.re : ℂ) = hhhRootA := by
  rw [hhhRootA_def, Complex.ofReal_re]

private lemma hhhRootB_re_eq : hhhRootB.re = -(1 + hhhRootA.re) / 2 := by
  have hsum : hhhRootA + hhhRootB + hhhRootC = -1 := by
    have hpoly := congrArg (fun f : ℂ → ℂ ↦ (f 1 + f (-1) - 2 * f 0) / 2) (funext hhh_factor)
    norm_num at hpoly
    linear_combination hpoly
  have hsum_re := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.neg_re, Complex.one_re,
    hhhRootC_def, Complex.conj_re] at hsum_re
  linarith

private lemma hhhRootB_normSq_eq : ‖hhhRootB‖ ^ 2 = 1 / hhhRootA.re := by
  have h0 := hhh_factor 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub] at h0
  have hprod : hhhRootA * (hhhRootB * hhhRootC) = 1 := by
    linear_combination h0
  have hbc : hhhRootB * hhhRootC = ((‖hhhRootB‖ ^ 2 : ℝ) : ℂ) := by
    rw [hhhRootC_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hhhRootA_re_eq, hbc] at hprod
  have hprod_re : hhhRootA.re * ‖hhhRootB‖ ^ 2 = 1 := by exact_mod_cast hprod
  have ha_ne : hhhRootA.re ≠ 0 := by linarith [half_lt_hhhRootA_re]
  rw [eq_div_iff ha_ne]
  linarith

private lemma hhhRootA_sub_B_norm_sq :
    ‖hhhRootA - hhhRootB‖ ^ 2 = 2 * hhhRootA.re ^ 2 + hhhRootA.re + 1 / hhhRootA.re := by
  have hnsq : ‖hhhRootA - hhhRootB‖ ^ 2 =
      (hhhRootA - hhhRootB).re ^ 2 + (hhhRootA - hhhRootB).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hbnsq : ‖hhhRootB‖ ^ 2 = hhhRootB.re ^ 2 + hhhRootB.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnsq]
  simp only [Complex.sub_re, Complex.sub_im, hhhRootA_im, zero_sub, neg_sq]
  rw [hhhRootB_re_eq] at hbnsq ⊢
  linarith [hhhRootB_normSq_eq]

private lemma hhhRootB_sub_C_norm_sq :
    ‖hhhRootB - hhhRootC‖ ^ 2 = 4 / hhhRootA.re - (1 + hhhRootA.re) ^ 2 := by
  have hdiff : hhhRootB - hhhRootC = ((2 * hhhRootB.im : ℝ) : ℂ) * Complex.I := by
    rw [hhhRootC_def]
    apply Complex.ext <;> simp
    ring
  have hnorm : ‖hhhRootB - hhhRootC‖ = |2 * hhhRootB.im| := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hbnsq : ‖hhhRootB‖ ^ 2 = hhhRootB.re ^ 2 + hhhRootB.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnorm, sq_abs]
  rw [hhhRootB_re_eq, hhhRootB_normSq_eq] at hbnsq
  linear_combination -4 * hbnsq

private lemma hhhRootA_sub_C_norm : ‖hhhRootA - hhhRootC‖ = ‖hhhRootA - hhhRootB‖ := by
  have hconj : starRingEnd ℂ (hhhRootA - hhhRootB) = hhhRootA - hhhRootC := by
    rw [map_sub, ← hhhRootA_re_eq, Complex.conj_ofReal, hhhRootA_re_eq, hhhRootC_def]
  rw [← hconj, Complex.norm_conj]

private lemma hhhRootA_sub_B_norm_sq_gt : 14 / 5 < ‖hhhRootA - hhhRootB‖ ^ 2 := by
  rw [hhhRootA_sub_B_norm_sq]
  have hinv : 9 / 5 < 1 / hhhRootA.re := by
    rw [lt_div_iff₀ (by linarith [half_lt_hhhRootA_re])]
    linarith [hhhRootA_re_lt]
  nlinarith [half_lt_hhhRootA_re]

private lemma hhh_rem_norm_lt_half {n : ℕ} (hn : 3 ≤ n) :
    ‖(-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
        hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)) /
      ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC) * (hhhRootB - hhhRootC))‖ < 1 / 2 := by
  have hab_ne : hhhRootA - hhhRootB ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_B
  have hac_ne : hhhRootA - hhhRootC ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_C
  have hbc_ne : hhhRootB - hhhRootC ≠ 0 := sub_ne_zero.mpr hhhRootB_ne_C
  have hab_pos : 0 < ‖hhhRootA - hhhRootB‖ := norm_pos_iff.mpr hab_ne
  have hac_pos : 0 < ‖hhhRootA - hhhRootC‖ := norm_pos_iff.mpr hac_ne
  have hbc_pos : 0 < ‖hhhRootB - hhhRootC‖ := norm_pos_iff.mpr hbc_ne
  have hc_norm : ‖hhhRootC‖ = ‖hhhRootB‖ := by
    rw [hhhRootC_def, Complex.norm_conj]
  have hb_sq_gt : 9 / 5 < ‖hhhRootB‖ ^ 2 := by
    rw [hhhRootB_normSq_eq, lt_div_iff₀ (by linarith [half_lt_hhhRootA_re])]
    linarith [hhhRootA_re_lt]
  have hab_sq_gt : 14 / 5 < ‖hhhRootA - hhhRootB‖ ^ 2 := hhhRootA_sub_B_norm_sq_gt
  have hbc_sq_gt : 47 / 10 < ‖hhhRootB - hhhRootC‖ ^ 2 := by
    rw [hhhRootB_sub_C_norm_sq]
    have h4 : 36 / 5 < 4 / hhhRootA.re := by
      rw [lt_div_iff₀ (by linarith [half_lt_hhhRootA_re])]
      linarith [hhhRootA_re_lt]
    have h1r : (1 + hhhRootA.re) ^ 2 < 5 / 2 := by
      nlinarith [half_lt_hhhRootA_re, hhhRootA_re_lt]
    linarith
  have hb_gt_one : 1 < ‖hhhRootB‖ := by
    nlinarith [norm_nonneg hhhRootB]
  have hb_pos : 0 < ‖hhhRootB‖ := by linarith
  have hpow_le : ‖hhhRootB‖ ^ (2 - (n : ℤ)) ≤ ‖hhhRootB‖⁻¹ := by
    have hexp : 2 - (n : ℤ) = (-1 : ℤ) + (-((n - 3 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (ne_of_gt hb_pos), zpow_neg_one, zpow_neg, zpow_natCast]
    have hge1 : 1 ≤ ‖hhhRootB‖ ^ (n - 3) := one_le_pow₀ (le_of_lt hb_gt_one)
    have hinv_le : (‖hhhRootB‖ ^ (n - 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    calc
      ‖hhhRootB‖⁻¹ * (‖hhhRootB‖ ^ (n - 3))⁻¹ ≤ ‖hhhRootB‖⁻¹ * 1 := by gcongr
      _ = ‖hhhRootB‖⁻¹ := mul_one _
  have hbound :
      ‖(-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
          hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)) /
        ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC) * (hhhRootB - hhhRootC))‖ ≤
        2 / (‖hhhRootB‖ * ‖hhhRootA - hhhRootB‖ * ‖hhhRootB - hhhRootC‖) := by
    rw [norm_div, norm_mul, norm_mul]
    have hnum :
        ‖-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
            hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)‖ ≤
          2 * ‖hhhRootB‖⁻¹ * ‖hhhRootA - hhhRootB‖ := by
      calc
        ‖-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
            hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)‖
          ≤ ‖-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC)‖ +
              ‖hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)‖ := norm_add_le _ _
        _ = ‖hhhRootB‖ ^ (2 - (n : ℤ)) * ‖hhhRootA - hhhRootB‖ +
              ‖hhhRootB‖ ^ (2 - (n : ℤ)) * ‖hhhRootA - hhhRootB‖ := by
            rw [norm_mul, norm_neg, norm_zpow, norm_mul, norm_zpow, hc_norm, hhhRootA_sub_C_norm]
        _ = 2 * ‖hhhRootB‖ ^ (2 - (n : ℤ)) * ‖hhhRootA - hhhRootB‖ := by ring
        _ ≤ 2 * ‖hhhRootB‖⁻¹ * ‖hhhRootA - hhhRootB‖ := by gcongr
    rw [hhhRootA_sub_C_norm]
    calc
      ‖-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
          hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)‖ /
        (‖hhhRootA - hhhRootB‖ * ‖hhhRootA - hhhRootB‖ * ‖hhhRootB - hhhRootC‖)
        ≤ (2 * ‖hhhRootB‖⁻¹ * ‖hhhRootA - hhhRootB‖) /
            (‖hhhRootA - hhhRootB‖ * ‖hhhRootA - hhhRootB‖ * ‖hhhRootB - hhhRootC‖) := by gcongr
      _ = 2 / (‖hhhRootB‖ * ‖hhhRootA - hhhRootB‖ * ‖hhhRootB - hhhRootC‖) := by
          have hb_ne : ‖hhhRootB‖ ≠ 0 := ne_of_gt hb_pos
          have hab_ne' : ‖hhhRootA - hhhRootB‖ ≠ 0 := ne_of_gt hab_pos
          have hbc_ne' : ‖hhhRootB - hhhRootC‖ ≠ 0 := ne_of_gt hbc_pos
          field_simp
  set R : ℝ :=
    ‖(-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
        hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)) /
      ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC) * (hhhRootB - hhhRootC))‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  set D : ℝ := ‖hhhRootB‖ * ‖hhhRootA - hhhRootB‖ * ‖hhhRootB - hhhRootC‖
  have hD_pos : 0 < D := by positivity
  have hab_bc_sq : 13 < ‖hhhRootA - hhhRootB‖ ^ 2 * ‖hhhRootB - hhhRootC‖ ^ 2 := by
    nlinarith [sq_nonneg ‖hhhRootA - hhhRootB‖, sq_nonneg ‖hhhRootB - hhhRootC‖]
  have hD_sq : 16 < D ^ 2 := by
    have hD_eq :
        D ^ 2 = ‖hhhRootB‖ ^ 2 * (‖hhhRootA - hhhRootB‖ ^ 2 * ‖hhhRootB - hhhRootC‖ ^ 2) := by
      dsimp [D]
      ring
    rw [hD_eq]
    nlinarith [sq_nonneg ‖hhhRootB‖]
  have hR_sq : R ^ 2 < (1 / 2) ^ 2 := by
    have h1 : R ^ 2 ≤ (2 / D) ^ 2 := pow_le_pow_left₀ hR_nonneg hbound 2
    have h2 : (2 / D) ^ 2 = 4 / D ^ 2 := by ring
    have h3 : 4 / D ^ 2 < (1 / 2) ^ 2 := by
      rw [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        div_lt_div_iff₀ (sq_pos_of_pos hD_pos) (by norm_num)]
      linarith
    linarith
  nlinarith

private lemma firstAppearanceCount_HHH_rec_cast {K : Type*} [CommRing K] {k : ℕ} (hk : 4 ≤ k) :
    (firstAppearanceCount wordHHH k : K) =
      1 * (firstAppearanceCount wordHHH (k - 1) : K) +
        1 * (firstAppearanceCount wordHHH (k - 2) : K) +
        1 * (firstAppearanceCount wordHHH (k - 3) : K) := by
  have hnat := firstAppearanceCount_HHH_add_three (by omega : 1 ≤ k - 3)
  have hk3 : k - 3 + 3 = k := by omega
  have hk2 : k - 3 + 2 = k - 1 := by omega
  have hk1 : k - 3 + 1 = k - 2 := by omega
  rw [hk3, hk2, hk1] at hnat
  have hK := congrArg (Nat.cast : ℕ → K) hnat
  push_cast at hK
  linear_combination hK

private lemma hhh_denom_real :
    (hhhRootA - hhhRootB) * (hhhRootA - hhhRootC) = ((‖hhhRootA - hhhRootB‖ ^ 2 : ℝ) : ℂ) := by
  have hconj : starRingEnd ℂ (hhhRootA - hhhRootB) = hhhRootA - hhhRootC := by
    rw [map_sub, ← hhhRootA_re_eq, Complex.conj_ofReal, hhhRootA_re_eq, hhhRootC_def]
  rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Rounding closed form for $a_{HHH}(n)$ and $a_{TTT}(n)$ (Equation `\ref{HHH}`) -/

/-- Corollary 3.3 (``): for every $n \ge 1$,
$a_{HHH}(n) = \mathrm{Round}\!\left[\mathrm{Re}\!\left(\frac{a^{2-n}}{(a-b)(a-c)}\right)\right]$.
-/
theorem firstAppearanceCount_HHH_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHHH n : ℤ) =
      round
        ((hhhRootA ^ (2 - (n : ℤ)) / ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC))).re) := by
  have hab_ne : hhhRootA - hhhRootB ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_B
  have hden_pos : 0 < ‖hhhRootA - hhhRootB‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab_ne)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · symm
    rw [round_eq_iff, firstAppearanceCount_HHH_one]
    have hexp : (2 : ℤ) - ((1 : ℕ) : ℤ) = 1 := by ring
    rw [hexp, zpow_one, hhh_denom_real, Complex.div_ofReal_re]
    push_cast
    have hlt1 : 0 < hhhRootA.re / ‖hhhRootA - hhhRootB‖ ^ 2 :=
      div_pos (by linarith [half_lt_hhhRootA_re]) hden_pos
    have hlt2 : hhhRootA.re / ‖hhhRootA - hhhRootB‖ ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      linarith [hhhRootA_re_lt, hhhRootA_sub_B_norm_sq_gt]
    constructor <;> linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
  · symm
    rw [round_eq_iff, firstAppearanceCount_HHH_two]
    have hexp : (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 := by ring
    rw [hexp, zpow_zero, hhh_denom_real, Complex.div_ofReal_re, Complex.one_re]
    push_cast
    have hlt1 : 0 < 1 / ‖hhhRootA - hhhRootB‖ ^ 2 := div_pos zero_lt_one hden_pos
    have hlt2 : 1 / ‖hhhRootA - hhhRootB‖ ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      linarith [hhhRootA_sub_B_norm_sq_gt]
    constructor <;> linarith
  have hn3' : 3 ≤ n := Nat.succ_le_of_lt hn3
  have hclosed :=
    rec3_closedForm (K := ℂ) (A := 1) (B := 1) (C := 1)
      (a := fun k ↦ (firstAppearanceCount wordHHH k : ℂ))
      (by exact_mod_cast firstAppearanceCount_HHH_one)
      (by exact_mod_cast firstAppearanceCount_HHH_two)
      (by exact_mod_cast firstAppearanceCount_HHH_three)
      (fun _ hk ↦ firstAppearanceCount_HHH_rec_cast hk)
      one_ne_zero hhhRootA_ne_B hhhRootA_ne_C hhhRootB_ne_C
      (fun x ↦ by
        calc
          1 * x ^ 3 + 1 * x ^ 2 + 1 * x - 1 = x ^ 3 + x ^ 2 + x - 1 := by ring
          _ = (x - hhhRootA) * (x - hhhRootB) * (x - hhhRootC) := hhh_factor x
          _ = 1 * (x - hhhRootA) * (x - hhhRootB) * (x - hhhRootC) := by ring)
      hn
  have hac_ne : hhhRootA - hhhRootC ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_C
  have hbc_ne : hhhRootB - hhhRootC ≠ 0 := sub_ne_zero.mpr hhhRootB_ne_C
  set rem : ℂ :=
    (-hhhRootB ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootC) +
        hhhRootC ^ (2 - (n : ℤ)) * (hhhRootA - hhhRootB)) /
      ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC) * (hhhRootB - hhhRootC))
  have hsplit :
      (firstAppearanceCount wordHHH n : ℂ) =
        hhhRootA ^ (2 - (n : ℤ)) / ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC)) + rem := by
    rw [hclosed]
    dsimp [rem]
    field_simp
    ring
  have hre :
      (firstAppearanceCount wordHHH n : ℝ) =
        (hhhRootA ^ (2 - (n : ℤ)) / ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC))).re +
          rem.re := by
    have h := congrArg Complex.re hsplit
    simpa using h
  have hrem_abs : |rem.re| < 1 / 2 :=
    lt_of_le_of_lt (Complex.abs_re_le_norm rem) (hhh_rem_norm_lt_half hn3')
  have hrem_bounds := abs_lt.mp hrem_abs
  symm
  rw [round_eq_iff]
  push_cast
  constructor <;> linarith

/-- Bit-complement dual of `firstAppearanceCount_HHH_round` for $W = TTT$. -/
theorem firstAppearanceCount_TTT_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordTTT n : ℤ) =
      round
        ((hhhRootA ^ (2 - (n : ℤ)) / ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC))).re) := by
  rw [firstAppearanceCount_TTT_eq_HHH]
  exact firstAppearanceCount_HHH_round hn

/-! ### Partial and infinite generating functions for `HHH` and `TTT` -/

/-- Corollary 3.3 (partial generating polynomial): for $m \ge 3$, $x \ne 0$, and
$x^3 + x^2 + x - 1 \ne 0$,
$$f_{HHH,m}(x) = \frac{-x^3}{x^3 + x^2 + x - 1}
\left(1 - x^m\left(\frac{a_{HHH}(m+1)}{x^2} + \frac{a_{HHH}(m) + a_{HHH}(m-1)}{x} +
a_{HHH}(m)\right)\right).$$ -/
theorem partialGenFun_HHH {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : x ^ 3 + x ^ 2 + x - 1 ≠ 0) :
    partialGenFun wordHHH m x =
      (-x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) *
        (1 - x ^ m * ((firstAppearanceCount wordHHH (m + 1) : ℝ) / x ^ 2 +
          ((firstAppearanceCount wordHHH m : ℝ) +
            (firstAppearanceCount wordHHH (m - 1) : ℝ)) / x +
          (firstAppearanceCount wordHHH m : ℝ))) := by
  rw [partialGenFun_def]
  have hden' : 1 * x ^ 3 + 1 * x ^ 2 + 1 * x - 1 ≠ 0 := by
    convert hden using 1
    ring
  have hrec3 :=
    rec3_partialGenFun (K := ℝ) (A := 1) (B := 1) (C := 1)
      (a := fun n ↦ (firstAppearanceCount wordHHH n : ℝ))
      (by exact_mod_cast firstAppearanceCount_HHH_one)
      (by exact_mod_cast firstAppearanceCount_HHH_two)
      (by exact_mod_cast firstAppearanceCount_HHH_three)
      (fun _ hk ↦ firstAppearanceCount_HHH_rec_cast hk)
      hm hx hden'
  convert hrec3 using 3 <;> ring

/-- Bit-complement dual of `partialGenFun_HHH` for $W = TTT$. -/
theorem partialGenFun_TTT {m : ℕ} (hm : 3 ≤ m) {x : ℝ} (hx : x ≠ 0)
    (hden : x ^ 3 + x ^ 2 + x - 1 ≠ 0) :
    partialGenFun wordTTT m x =
      (-x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) *
        (1 - x ^ m * ((firstAppearanceCount wordTTT (m + 1) : ℝ) / x ^ 2 +
          ((firstAppearanceCount wordTTT m : ℝ) +
            (firstAppearanceCount wordTTT (m - 1) : ℝ)) / x +
          (firstAppearanceCount wordTTT m : ℝ))) := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  rw [partialGenFun_def, hfn, ← partialGenFun_def]
  exact partialGenFun_HHH hm hx hden

private lemma hhh_cubic_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < hhhRootA.re) :
    x ^ 3 + x ^ 2 + x - 1 ≠ 0 := by
  intro h0
  have h0C : ((x : ℂ) - hhhRootA) * ((x : ℂ) - hhhRootB) * ((x : ℂ) - hhhRootC) = 0 := by
    rw [← hhh_factor (x : ℂ)]
    exact_mod_cast h0
  rcases mul_eq_zero.mp h0C with hAB | hC
  · rcases mul_eq_zero.mp hAB with hA | hB
    · have hre := congrArg Complex.re hA
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hle : x ≤ |x| := le_abs_self x
      linarith
    · have him := congrArg Complex.im hB
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
      linarith [hhhRootB_im_pos]
  · have him := congrArg Complex.im hC
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im] at him
    linarith [hhhRootC_im_neg]

private lemma exists_hhh_geom_bound :
    ∃ M : ℝ, ∀ n : ℕ, ‖(firstAppearanceCount wordHHH n : ℝ)‖ ≤ M * (hhhRootA.re⁻¹) ^ n := by
  have ha_pos : 0 < hhhRootA.re := by linarith [half_lt_hhhRootA_re]
  have ha_lt_one : hhhRootA.re < 1 := by linarith [hhhRootA_re_lt]
  have hinv_gt_one : 1 < hhhRootA.re⁻¹ := (one_lt_inv₀ ha_pos).mpr ha_lt_one
  have hab_ne : hhhRootA - hhhRootB ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_B
  have hac_ne : hhhRootA - hhhRootC ≠ 0 := sub_ne_zero.mpr hhhRootA_ne_C
  have hab_pos : 0 < ‖hhhRootA - hhhRootB‖ := norm_pos_iff.mpr hab_ne
  have hac_pos : 0 < ‖hhhRootA - hhhRootC‖ := norm_pos_iff.mpr hac_ne
  let M : ℝ := hhhRootA.re ^ 2 / (‖hhhRootA - hhhRootB‖ * ‖hhhRootA - hhhRootC‖) + 1
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, fun n ↦ ?_⟩
  rw [Real.norm_natCast]
  cases n with
  | zero =>
    simp [firstAppearanceCount_threeLetter_zero length_wordHHH, hM_nonneg]
  | succ k =>
    set m : ℕ := k + 1
    set z : ℂ := hhhRootA ^ (2 - (m : ℤ)) / ((hhhRootA - hhhRootB) * (hhhRootA - hhhRootC))
    have hround := firstAppearanceCount_HHH_round (show 1 ≤ m by omega)
    have hbounds := round_eq_iff.mp hround.symm
    have hle_z : (firstAppearanceCount wordHHH m : ℝ) ≤ ‖z‖ + 1 / 2 := by
      have h1 : (firstAppearanceCount wordHHH m : ℝ) - 1 / 2 ≤ z.re := by
        exact_mod_cast hbounds.1
      linarith [Complex.abs_re_le_norm z, le_abs_self z.re]
    have hz_norm : ‖z‖ =
        (hhhRootA.re ^ 2 / (‖hhhRootA - hhhRootB‖ * ‖hhhRootA - hhhRootC‖)) *
          (hhhRootA.re⁻¹) ^ m := by
      dsimp [z]
      rw [norm_div, norm_mul, norm_zpow, ← hhhRootA_re_eq]
      simp only [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha_pos), Complex.ofReal_re]
      have hpow : hhhRootA.re ^ (2 - (m : ℤ)) = hhhRootA.re ^ 2 * (hhhRootA.re⁻¹) ^ m := by
        rw [zpow_sub₀ (ne_of_gt ha_pos), zpow_ofNat, zpow_natCast, div_eq_mul_inv, inv_pow]
      rw [hpow]
      ring
    have h1_le_pow : 1 ≤ (hhhRootA.re⁻¹) ^ m := one_le_pow₀ (le_of_lt hinv_gt_one)
    calc
      (firstAppearanceCount wordHHH m : ℝ) ≤ ‖z‖ + 1 / 2 := hle_z
      _ ≤ ‖z‖ + 1 * (hhhRootA.re⁻¹) ^ m := by linarith
      _ = M * (hhhRootA.re⁻¹) ^ m := by
          rw [hz_norm]
          dsimp [M]
          ring

/-- Corollary 3.3: for $|x| < a$,
$\sum_{n=0}^\infty a_{HHH}(n+1) x^{n+1} = \frac{-x^3}{x^3 + x^2 + x - 1}$. -/
theorem hasSum_genFun_HHH {x : ℝ} (hx : |x| < hhhRootA.re) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHHH (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) := by
  obtain ⟨M, hM⟩ := exists_hhh_geom_bound
  have ha_pos : 0 < hhhRootA.re := by linarith [half_lt_hhhRootA_re]
  have hxR : ‖x‖ * hhhRootA.re⁻¹ < 1 := by
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, div_lt_one ha_pos]
    exact hx
  have hden' : 1 * x ^ 3 + 1 * x ^ 2 + 1 * x - 1 ≠ 0 := by
    convert hhh_cubic_ne_zero_of_abs_lt hx using 1
    ring
  have hsum :=
    rec3_hasSum_of_bound (K := ℝ) (A := 1) (B := 1) (C := 1)
      (a := fun n ↦ (firstAppearanceCount wordHHH n : ℝ))
      (by exact_mod_cast firstAppearanceCount_HHH_one)
      (by exact_mod_cast firstAppearanceCount_HHH_two)
      (by exact_mod_cast firstAppearanceCount_HHH_three)
      (fun _ hk ↦ firstAppearanceCount_HHH_rec_cast hk)
      hden' (inv_nonneg.mpr (le_of_lt ha_pos)) hxR hM
  convert hsum using 2
  ring

/-- Bit-complement dual of `hasSum_genFun_HHH` for $W = TTT$. -/
theorem hasSum_genFun_TTT {x : ℝ} (hx : |x| < hhhRootA.re) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordTTT (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) := by
  simpa only [firstAppearanceCount_TTT_eq_HHH] using hasSum_genFun_HHH hx

/-- Corollary 3.3: for $|x| < a$, $f_{HHH}(x) = \frac{-x^3}{x^3 + x^2 + x - 1}$. -/
theorem genFun_HHH {x : ℝ} (hx : |x| < hhhRootA.re) :
    genFun wordHHH x = -x ^ 3 / (x ^ 3 + x ^ 2 + x - 1) := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHHH k : ℝ)) n (fun _ ↦ x))
      (-x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HHH hx
  exact h0.tsum_eq

/-- Bit-complement dual of `genFun_HHH` for $W = TTT$. -/
theorem genFun_TTT {x : ℝ} (hx : |x| < hhhRootA.re) :
    genFun wordTTT x = -x ^ 3 / (x ^ 3 + x ^ 2 + x - 1) := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  rw [genFun_def, genSeries_def, hfn, ← genSeries_def, ← genFun_def]
  exact genFun_HHH hx

/-! ### Expectation, variance, and standard deviation for `HHH` and `TTT` -/

private noncomputable def hhhRatFun (x : ℝ) : ℝ :=
  -x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)

private lemma hasDerivAt_hhhRatFun {x : ℝ} (hq : x ^ 3 + x ^ 2 + x - 1 ≠ 0) :
    HasDerivAt hhhRatFun
      (-(x ^ 2 * (x - 1) * (x + 3)) / (x ^ 3 + x ^ 2 + x - 1) ^ 2) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3) (-3 * x ^ 2) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-1 : ℝ)
  have hq' : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t - 1) (3 * x ^ 2 + 2 * x + 1) x := by
    have h1 := ((hasDerivAt_pow 3 x).add (hasDerivAt_pow 2 x)).add (hasDerivAt_id x)
    simpa using h1.sub_const 1
  have hdiv := hp.div hq' hq
  have hval :
      (-3 * x ^ 2 * (x ^ 3 + x ^ 2 + x - 1) - -x ^ 3 * (3 * x ^ 2 + 2 * x + 1)) /
          (x ^ 3 + x ^ 2 + x - 1) ^ 2 =
        -(x ^ 2 * (x - 1) * (x + 3)) / (x ^ 3 + x ^ 2 + x - 1) ^ 2 := by
    ring
  rwa [hval] at hdiv

private lemma deriv_hhhRatFun_half : deriv hhhRatFun (1 / 2) = 28 := by
  have hq : (1 / 2 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) - 1 ≠ 0 := by norm_num
  rw [(hasDerivAt_hhhRatFun hq).deriv]
  norm_num

private lemma deriv_deriv_hhhRatFun_half : deriv (deriv hhhRatFun) (1 / 2) = 1296 := by
  let q : ℝ → ℝ := fun x ↦ x ^ 3 + x ^ 2 + x - 1
  have hq_cont : Continuous q := by
    dsimp [q]
    fun_prop
  have hq_half : q (1 / 2) ≠ 0 := by
    dsimp [q]
    norm_num
  have hev : deriv hhhRatFun =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun x ↦ -(x ^ 2 * (x - 1) * (x + 3)) / (q x) ^ 2 := by
    filter_upwards [hq_cont.continuousAt.eventually_ne hq_half] with x hx
    exact (hasDerivAt_hhhRatFun hx).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 * (x - 1) * (x + 3)))
      (-(2 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) + 3) +
        (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) + 3) +
        (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - 1))) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 / 2 : ℝ) ^ 1) (1 / 2) :=
      hasDerivAt_pow 2 (1 / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 (1 / 2) := (hasDerivAt_id (1 / 2 : ℝ)).sub_const 1
    have h3 : HasDerivAt (fun x : ℝ ↦ x + 3) 1 (1 / 2) := (hasDerivAt_id (1 / 2 : ℝ)).add_const 3
    have h12 := h1.mul h2
    have h123 := h12.mul h3
    convert h123.const_mul (-1 : ℝ) using 1
    · ext x
      simp only [Pi.mul_apply]
      ring
    · simp only [Pi.mul_apply]
      ring
  have hq_deriv : HasDerivAt q (3 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1) (1 / 2) := by
    dsimp [q]
    have h1 := ((hasDerivAt_pow 3 (1 / 2 : ℝ)).add (hasDerivAt_pow 2 (1 / 2 : ℝ))).add
      (hasDerivAt_id (1 / 2 : ℝ))
    simpa using h1.sub_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ (q x) ^ 2)
      (2 * q (1 / 2) * (3 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1)) (1 / 2) := by
    convert hq_deriv.pow 2 using 1
    ring
  have hquot :
      deriv (fun x : ℝ ↦ -(x ^ 2 * (x - 1) * (x + 3)) / (q x) ^ 2) (1 / 2) =
        (-(2 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) + 3) +
            (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) + 3) +
            (1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - 1)) * (q (1 / 2)) ^ 2 -
          -((1 / 2 : ℝ) ^ 2 * ((1 / 2 : ℝ) - 1) * ((1 / 2 : ℝ) + 3)) *
            (2 * q (1 / 2) * (3 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) + 1))) /
          ((q (1 / 2)) ^ 2) ^ 2 :=
    (hnum.div hden (pow_ne_zero 2 hq_half)).deriv
  rw [hquot]
  dsimp [q]
  norm_num

/-- Corollary 3.3: the expected number of fair coin flips until `HHH` first appears is
$\mu_{HHH} = 14$. -/
theorem expectedFlips_HHH : expectedFlips wordHHH = 14 := by
  have hfn : (fun x : ℝ ↦ -x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) = hhhRatFun := rfl
  rw [expectedFlips_eq_of_hasSum half_lt_hhhRootA_re (fun _ hx ↦ hasSum_genFun_HHH hx), hfn,
    deriv_hhhRatFun_half]
  norm_num

/-- Corollary 3.3: the variance of the number of fair coin flips until `HHH` first appears is
$\mathrm{Var}_{HHH} = 142$. -/
theorem varianceFlips_HHH : varianceFlips wordHHH = 142 := by
  have hfn : (fun x : ℝ ↦ -x ^ 3 / (x ^ 3 + x ^ 2 + x - 1)) = hhhRatFun := rfl
  rw [varianceFlips_eq_of_hasSum half_lt_hhhRootA_re (fun _ hx ↦ hasSum_genFun_HHH hx), hfn,
    deriv_deriv_hhhRatFun_half, expectedFlips_HHH]
  norm_num

/-- Corollary 3.3: the standard deviation of the number of fair coin flips until `HHH` first
appears is $\sigma_{HHH} = \sqrt{142}$. -/
theorem stdDevFlips_HHH : stdDevFlips wordHHH = Real.sqrt 142 := by
  rw [stdDevFlips_def, varianceFlips_HHH]

/-- Bit-complement dual of `expectedFlips_HHH` for $W = TTT$: $\mu_{TTT} = 14$. -/
theorem expectedFlips_TTT : expectedFlips wordTTT = 14 := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  simp only [expectedFlips_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← expectedFlips_def]
  exact expectedFlips_HHH

/-- Bit-complement dual of `varianceFlips_HHH` for $W = TTT$: $\mathrm{Var}_{TTT} = 142$. -/
theorem varianceFlips_TTT : varianceFlips wordTTT = 142 := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  simp only [varianceFlips_def, expectedFlips_TTT, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← expectedFlips_HHH, ← varianceFlips_def]
  exact varianceFlips_HHH

/-- Bit-complement dual of `stdDevFlips_HHH` for $W = TTT$: $\sigma_{TTT} = \sqrt{142}$. -/
theorem stdDevFlips_TTT : stdDevFlips wordTTT = Real.sqrt 142 := by
  rw [stdDevFlips_def, varianceFlips_TTT]

/-! ### Tail probability $p_{HHH}(\ge N)$ and evaluation at $N = 30$ -/

/-- Corollary 3.3: for every $N \ge 2$,
$$p_{HHH}(\ge N) = \frac{2 a_{HHH}(N + 2) - a_{HHH}(N - 1)}{2^{N - 1}}.$$ -/
theorem probAtLeast_HHH {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordHHH N =
      (2 * (firstAppearanceCount wordHHH (N + 2) : ℝ) -
        (firstAppearanceCount wordHHH (N - 1) : ℝ)) / (2 : ℝ) ^ (N - 1) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · have ha4 : firstAppearanceCount wordHHH 4 = 1 := by
      simpa [firstAppearanceCount_HHH_three, firstAppearanceCount_HHH_two,
        firstAppearanceCount_HHH_one] using firstAppearanceCount_HHH_add_three (n := 1) (by omega)
    rw [probAtLeast_def, probAtMost_def, Finset.Icc_self, Finset.sum_singleton]
    simp [firstAppearanceProb_def, firstAppearanceCount_HHH_one, ha4]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN3) with rfl | hN4
  · have ha4 : firstAppearanceCount wordHHH 4 = 1 := by
      simpa [firstAppearanceCount_HHH_three, firstAppearanceCount_HHH_two,
        firstAppearanceCount_HHH_one] using firstAppearanceCount_HHH_add_three (n := 1) (by omega)
    have ha5 : firstAppearanceCount wordHHH 5 = 2 := by
      simpa [ha4, firstAppearanceCount_HHH_three,
        firstAppearanceCount_HHH_two] using firstAppearanceCount_HHH_add_three (n := 2) (by omega)
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [probAtLeast_def, probAtMost_def, show (3 : ℕ) - 1 = 2 by rfl, hIcc]
    simp [firstAppearanceProb_def, firstAppearanceCount_HHH_one,
      firstAppearanceCount_HHH_two, ha5]
    norm_num
  · set m : ℕ := N - 1
    have hm : 3 ≤ m := by omega
    have hN_eq : N = m + 1 := by omega
    rw [probAtLeast_def, probAtMost_eq_partialGenFun,
      partialGenFun_HHH hm (by norm_num) (by norm_num)]
    have hrec :
        2 * (firstAppearanceCount wordHHH (m + 3) : ℝ) -
          (firstAppearanceCount wordHHH m : ℝ) =
          4 * (firstAppearanceCount wordHHH (m + 1) : ℝ) +
            3 * (firstAppearanceCount wordHHH m : ℝ) +
            2 * (firstAppearanceCount wordHHH (m - 1) : ℝ) := by
      have hnat := firstAppearanceCount_HHH_add_three (n := m) (by omega : 1 ≤ m)
      have hnat2 := firstAppearanceCount_HHH_add_three (n := m - 1) (by omega : 1 ≤ m - 1)
      have hm3 : m - 1 + 3 = m + 2 := by omega
      have hm2 : m - 1 + 2 = m + 1 := by omega
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm3, hm2, hm1] at hnat2
      have hR1 :
          (firstAppearanceCount wordHHH (m + 3) : ℝ) =
            (firstAppearanceCount wordHHH (m + 2) : ℝ) +
              (firstAppearanceCount wordHHH (m + 1) : ℝ) +
              (firstAppearanceCount wordHHH m : ℝ) := by
        exact_mod_cast hnat
      have hR2 :
          (firstAppearanceCount wordHHH (m + 2) : ℝ) =
            (firstAppearanceCount wordHHH (m + 1) : ℝ) +
              (firstAppearanceCount wordHHH m : ℝ) +
              (firstAppearanceCount wordHHH (m - 1) : ℝ) := by
        exact_mod_cast hnat2
      linarith
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hfrac :
        (-(1 / 2 : ℝ) ^ 3 / ((1 / 2 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) - 1)) = 1 := by
      norm_num
    rw [hN_eq]
    have hadd2 : m + 1 + 2 = m + 3 := by omega
    rw [hadd2, hfrac, one_mul, sub_sub_cancel, one_div, inv_pow,
      ← div_eq_inv_mul, div_eq_div_iff h2ne h2ne, hrec]
    field_simp
    ring

/-- Bit-complement dual of `probAtLeast_HHH` for $W = TTT$: for every $N \ge 2$,
$p_{TTT}(\ge N) = \frac{2 a_{TTT}(N + 2) - a_{TTT}(N - 1)}{2^{N - 1}}$. -/
theorem probAtLeast_TTT {N : ℕ} (hN : 2 ≤ N) :
    probAtLeast wordTTT N =
      (2 * (firstAppearanceCount wordTTT (N + 2) : ℝ) -
        (firstAppearanceCount wordTTT (N - 1) : ℝ)) / (2 : ℝ) ^ (N - 1) := by
  have hfn : firstAppearanceCount wordTTT = firstAppearanceCount wordHHH :=
    funext firstAppearanceCount_TTT_eq_HHH
  simp only [probAtLeast_def, probAtMost_def, firstAppearanceProb_def, hfn]
  simp only [← firstAppearanceProb_def, ← probAtMost_def, ← probAtLeast_def]
  exact probAtLeast_HHH hN

private lemma firstAppearanceCount_HHH_twentyNine_thirtyTwo :
    firstAppearanceCount wordHHH 29 = 4700770 ∧ firstAppearanceCount wordHHH 32 = 29249425 := by
  have h13 : firstAppearanceCount wordHHH 13 = 274 := by
    have ht := congrArg (fun l : List ℕ ↦ l[12]?) firstAppearanceCount_HHH_table15
    simpa [List.Ico] using ht
  have h14 : firstAppearanceCount wordHHH 14 = 504 := by
    have ht := congrArg (fun l : List ℕ ↦ l[13]?) firstAppearanceCount_HHH_table15
    simpa [List.Ico] using ht
  have h15 : firstAppearanceCount wordHHH 15 = 927 := by
    have ht := congrArg (fun l : List ℕ ↦ l[14]?) firstAppearanceCount_HHH_table15
    simpa [List.Ico] using ht
  have h16 : firstAppearanceCount wordHHH 16 = 1705 := by
    simpa [h15, h14, h13] using firstAppearanceCount_HHH_add_three (n := 13) (by omega)
  have h17 : firstAppearanceCount wordHHH 17 = 3136 := by
    simpa [h16, h15, h14] using firstAppearanceCount_HHH_add_three (n := 14) (by omega)
  have h18 : firstAppearanceCount wordHHH 18 = 5768 := by
    simpa [h17, h16, h15] using firstAppearanceCount_HHH_add_three (n := 15) (by omega)
  have h19 : firstAppearanceCount wordHHH 19 = 10609 := by
    simpa [h18, h17, h16] using firstAppearanceCount_HHH_add_three (n := 16) (by omega)
  have h20 : firstAppearanceCount wordHHH 20 = 19513 := by
    simpa [h19, h18, h17] using firstAppearanceCount_HHH_add_three (n := 17) (by omega)
  have h21 : firstAppearanceCount wordHHH 21 = 35890 := by
    simpa [h20, h19, h18] using firstAppearanceCount_HHH_add_three (n := 18) (by omega)
  have h22 : firstAppearanceCount wordHHH 22 = 66012 := by
    simpa [h21, h20, h19] using firstAppearanceCount_HHH_add_three (n := 19) (by omega)
  have h23 : firstAppearanceCount wordHHH 23 = 121415 := by
    simpa [h22, h21, h20] using firstAppearanceCount_HHH_add_three (n := 20) (by omega)
  have h24 : firstAppearanceCount wordHHH 24 = 223317 := by
    simpa [h23, h22, h21] using firstAppearanceCount_HHH_add_three (n := 21) (by omega)
  have h25 : firstAppearanceCount wordHHH 25 = 410744 := by
    simpa [h24, h23, h22] using firstAppearanceCount_HHH_add_three (n := 22) (by omega)
  have h26 : firstAppearanceCount wordHHH 26 = 755476 := by
    simpa [h25, h24, h23] using firstAppearanceCount_HHH_add_three (n := 23) (by omega)
  have h27 : firstAppearanceCount wordHHH 27 = 1389537 := by
    simpa [h26, h25, h24] using firstAppearanceCount_HHH_add_three (n := 24) (by omega)
  have h28 : firstAppearanceCount wordHHH 28 = 2555757 := by
    simpa [h27, h26, h25] using firstAppearanceCount_HHH_add_three (n := 25) (by omega)
  have h29 : firstAppearanceCount wordHHH 29 = 4700770 := by
    simpa [h28, h27, h26] using firstAppearanceCount_HHH_add_three (n := 26) (by omega)
  have h30 : firstAppearanceCount wordHHH 30 = 8646064 := by
    simpa [h29, h28, h27] using firstAppearanceCount_HHH_add_three (n := 27) (by omega)
  have h31 : firstAppearanceCount wordHHH 31 = 15902591 := by
    simpa [h30, h29, h28] using firstAppearanceCount_HHH_add_three (n := 28) (by omega)
  have h32 : firstAppearanceCount wordHHH 32 = 29249425 := by
    simpa [h31, h30, h29] using firstAppearanceCount_HHH_add_three (n := 29) (by omega)
  exact ⟨h29, h32⟩

/-- Corollary 3.3: $p_{HHH}(\ge 30) = \frac{840595}{8388608}$. -/
theorem probAtLeast_HHH_thirty : probAtLeast wordHHH 30 = 840595 / 8388608 := by
  obtain ⟨h29, h32⟩ := firstAppearanceCount_HHH_twentyNine_thirtyTwo
  rw [probAtLeast_HHH (by omega : 2 ≤ 30), show (30 : ℕ) + 2 = 32 by rfl,
    show (30 : ℕ) - 1 = 29 by rfl, h32, h29]
  norm_num

/-- Corollary 3.3: $|p_{HHH}(\ge 30) - \frac{1}{10}| < \frac{1}{100}$
($p_{HHH}(\ge 30) \approx 0.1$). -/
theorem abs_probAtLeast_HHH_thirty_sub : |probAtLeast wordHHH 30 - 1 / 10| < 1 / 100 := by
  rw [probAtLeast_HHH_thirty]
  norm_num

end Papers.arxiv_2107_01029
