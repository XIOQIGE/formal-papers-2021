module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Computing the Barnes
   $G$-function and the gamma function in the entire complex plane", arXiv:2109.12061,
   https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexey Kuznetsov, "Computing the Barnes G-function and the gamma function in the entire complex
plane", arXiv:2109.12061 (v2), https://arxiv.org/abs/2109.12061. Original paper copyright (c) 2021
Alexey Kuznetsov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Numerical Parameter Tables for Exponential-Sum Approximations

This module formalizes the concrete rational-decimal parameter tables $\{\lambda_j, c_j\}$ for the
exponential-sum approximations $\phi(x) = \sum_{j=1}^p c_j e^{-\lambda_j x}$ to the Barnes-$G$ /
Binet kernel $f(x)$ from Section 4 ($p = N_1 = N_2 = 3$) and Appendix B ($p = 15$, $N_1 = 22$,
$N_2 = 8$) of Alexey Kuznetsov, *Computing the Barnes $G$-function and the gamma function in the
entire complex plane* (`arXiv:2109.12061v2`), together with positivity of $\mathrm{Re}(\lambda_j)$,
pairwise distinctness of nodes, real-valuedness of $\phi(x)$ on $\mathbb{R}$ via conjugate-pair
symmetry, and certified numerical accuracy bounds for the Taylor coefficients $\phi^{(n)}(0)$ and
initial moment $\mu_0$.

## Main declarations

* `lamTest3`, `cTest3`: exact rational-decimal parameter vectors in `Fin 3 → ℂ` for the three-term
  test approximation ($p = N_1 = N_2 = 3$).
* `re_lamTest3_gt_one`, `re_lamTest3_pos`, `lamTest3_ne_zero`, `lamTest3_injective`,
  `expSum_test3_real_on_real`: structural properties of `lamTest3` and `cTest3`.
* `norm_sum_cTest3_sub_lt`, `norm_deriv_one_test3_sub_lt`, `norm_deriv_two_test3_sub_lt`,
  `abs_re_moment_zero_test3_sub_lt`: certified moment and Taylor-derivative accuracy bounds for the
  $p = 3$ parameter set.
* `lamP15`, `cP15`: exact 19-digit rational-decimal parameter vectors in `Fin 15 → ℂ` for the
  double-precision approximation ($p = 15$, $N_1 = 22$, $N_2 = 8$).
* `re_lamP15_gt_one`, `re_lamP15_pos`, `lamP15_ne_zero`, `lamP15_injective`,
  `expSum_p15_real_on_real`: structural properties of `lamP15` and `cP15`.
* `norm_sum_cP15_sub_lt`, `norm_neg_sum_lamP15_mul_cP15_sub_lt`, `norm_deriv_two_p15_sub_lt`,
  `norm_deriv_three_p15_sub_lt`, `norm_deriv_four_p15_sub_lt`, `norm_deriv_five_p15_sub_lt`,
  `norm_deriv_six_p15_sub_lt`, `norm_deriv_seven_p15_sub_lt`, `abs_re_moment_zero_p15_sub_lt`:
  certified 19–22 digit accuracy bounds matching all eight prescribed Taylor derivatives
  $f^{(n)}(0)$ ($0 \le n \le 7$) and the zeroth moment $\mu_0$.

## Source correspondence

* `Barnes_G_function_revision2.tex`: - Section 4 ``
  (lines 522–532, $p = N_1 = N_2 = 3$): `lamTest3`, `cTest3`, `re_lamTest3_pos`,
  `lamTest3_injective`, `expSum_test3_real_on_real`, `norm_sum_cTest3_sub_lt`,
  `norm_deriv_one_test3_sub_lt`, `norm_deriv_two_test3_sub_lt`, `abs_re_moment_zero_test3_sub_lt`. -
  Appendix B `` (lines 840–870, $p = 15$, $N_1 = 22$, $N_2 = 8$): `lamP15`, `cP15`,
  `re_lamP15_pos`, `lamP15_injective`, `expSum_p15_real_on_real`, `norm_sum_cP15_sub_lt`,
  `norm_neg_sum_lamP15_mul_cP15_sub_lt`, `norm_deriv_two_p15_sub_lt`, `norm_deriv_three_p15_sub_lt`,
  `norm_deriv_four_p15_sub_lt`, `norm_deriv_five_p15_sub_lt`, `norm_deriv_six_p15_sub_lt`,
  `norm_deriv_seven_p15_sub_lt`, `abs_re_moment_zero_p15_sub_lt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_12061

/-! ### Private Gaussian-rational arithmetic and conjugate-pair helpers -/

private def mkRatComplex (re im : ℚ) : ℂ :=
  (re : ℂ) + (im : ℂ) * Complex.I

private lemma re_mkRatComplex (a b : ℚ) : (mkRatComplex a b).re = (a : ℝ) := by
  simp [mkRatComplex]

private lemma im_mkRatComplex (a b : ℚ) : (mkRatComplex a b).im = (b : ℝ) := by
  simp [mkRatComplex]

private lemma mkRatComplex_zero_right (a : ℚ) : mkRatComplex a 0 = (a : ℂ) := by
  simp [mkRatComplex]

private lemma conj_mkRatComplex (a b : ℚ) :
    starRingEnd ℂ (mkRatComplex a b) = mkRatComplex a (-b) := by
  simp [mkRatComplex]

private lemma neg_mkRatComplex (a b : ℚ) :
    -mkRatComplex a b = mkRatComplex (-a) (-b) := by
  simp only [mkRatComplex, Rat.cast_neg]
  ring

private lemma mul_mkRatComplex (a b c d : ℚ) :
    mkRatComplex a b * mkRatComplex c d = mkRatComplex (a * c - b * d) (a * d + b * c) := by
  apply Complex.ext <;> simp [mkRatComplex]

private lemma div_mkRatComplex (a b c d : ℚ) (hcd : c ^ 2 + d ^ 2 ≠ 0) :
    mkRatComplex a b / mkRatComplex c d =
      mkRatComplex ((a * c + b * d) / (c ^ 2 + d ^ 2))
        ((b * c - a * d) / (c ^ 2 + d ^ 2)) := by
  have hne : mkRatComplex c d ≠ 0 := by
    intro h0
    have hre : c = 0 := by exact_mod_cast (by simpa [mkRatComplex] using congrArg Complex.re h0)
    have him : d = 0 := by exact_mod_cast (by simpa [mkRatComplex] using congrArg Complex.im h0)
    exact hcd (by simp [hre, him])
  rw [div_eq_iff hne, mul_mkRatComplex]
  congr 1 <;> field_simp [hcd] <;> ring

private lemma pow_two_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 2 = mkRatComplex (a ^ 2 - b ^ 2) (2 * a * b) := by
  rw [sq, mul_mkRatComplex]
  congr 1 <;> ring

private lemma pow_three_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 3 = mkRatComplex (a ^ 3 - 3 * a * b ^ 2) (3 * a ^ 2 * b - b ^ 3) := by
  rw [pow_succ, pow_two_mkRatComplex, mul_mkRatComplex]
  congr 1 <;> ring

private lemma pow_four_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 4 =
      mkRatComplex (a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) (4 * a ^ 3 * b - 4 * a * b ^ 3) := by
  rw [pow_succ, pow_three_mkRatComplex, mul_mkRatComplex]
  congr 1 <;> ring

private lemma pow_five_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 5 =
      mkRatComplex (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4)
        (5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5) := by
  rw [pow_succ, pow_four_mkRatComplex, mul_mkRatComplex]
  congr 1 <;> ring

private lemma pow_six_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 6 =
      mkRatComplex (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6)
        (6 * a ^ 5 * b - 20 * a ^ 3 * b ^ 3 + 6 * a * b ^ 5) := by
  rw [pow_succ, pow_five_mkRatComplex, mul_mkRatComplex]
  congr 1 <;> ring

private lemma pow_seven_mkRatComplex (a b : ℚ) :
    (mkRatComplex a b) ^ 7 =
      mkRatComplex (a ^ 7 - 21 * a ^ 5 * b ^ 2 + 35 * a ^ 3 * b ^ 4 - 7 * a * b ^ 6)
        (7 * a ^ 6 * b - 35 * a ^ 4 * b ^ 3 + 21 * a ^ 2 * b ^ 5 - b ^ 7) := by
  rw [pow_succ, pow_six_mkRatComplex, mul_mkRatComplex]
  congr 1 <;> ring

private lemma im_eq_zero_of_conj_comm {F : ℂ → ℂ → ℂ}
    (hF : ∀ z w : ℂ, F (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (F z w))
    {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (F z w).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← hF, Complex.conj_eq_iff_im.mpr hz, Complex.conj_eq_iff_im.mpr hw]

private lemma im_add_conj_pair_eq_zero {F : ℂ → ℂ → ℂ}
    (hF : ∀ z w : ℂ, F (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (F z w))
    (z w : ℂ) :
    (F z w + F (starRingEnd ℂ z) (starRingEnd ℂ w)).im = 0 := by
  rw [hF, Complex.add_im, Complex.conj_im, add_neg_cancel]

private lemma norm_sub_ofReal_eq_abs_re {z : ℂ} (hz : z.im = 0) (r : ℝ) :
    ‖z - (r : ℂ)‖ = |z.re - r| := by
  have heq : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]

private lemma re_sum_fin :
    ∀ {m : ℕ} (g : Fin m → ℂ), (∑ j : Fin m, g j).re = ∑ j : Fin m, (g j).re
  | 0, _ => by simp
  | m + 1, g => by rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Complex.add_re, re_sum_fin]

private lemma im_sum_fin :
    ∀ {m : ℕ} (g : Fin m → ℂ), (∑ j : Fin m, g j).im = ∑ j : Fin m, (g j).im
  | 0, _ => by simp
  | m + 1, g => by rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Complex.add_im, im_sum_fin]

private lemma ratCast_sum_fin :
    ∀ {m : ℕ} (g : Fin m → ℚ), ((∑ j : Fin m, g j : ℚ) : ℝ) = ∑ j : Fin m, (g j : ℝ)
  | 0, _ => by simp
  | m + 1, g => by rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Rat.cast_add, ratCast_sum_fin]

private lemma sum_fin15_apply {α : Type*} [AddCommMonoid α] (g : Fin 15 → α) :
    (∑ j : Fin 15, g j) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 +
        g 14 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-! ### 1. Three-term two-point Padé test parameters (`p = N₁ = N₂ = 3`) -/

/-- Exponents $\lambda_1, \lambda_2, \lambda_3 \in \mathbb{C}$ (indexed `0, 1, 2`) from the
three-term two-point Padé test approximation ($p = N_1 = N_2 = 3$), with
$\lambda_3 = \overline{\lambda_2}$. -/
def lamTest3 : Fin 3 → ℂ :=
  ![1119578657398 / 10 ^ 12,
    1348997960953 / 10 ^ 12 + (462842303653 / 10 ^ 12) * Complex.I,
    starRingEnd ℂ (1348997960953 / 10 ^ 12 + (462842303653 / 10 ^ 12) * Complex.I)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.lamTest3`. -/
theorem lamTest3_def :
    lamTest3 =
      ![1119578657398 / 10 ^ 12,
        1348997960953 / 10 ^ 12 + (462842303653 / 10 ^ 12) * Complex.I,
        starRingEnd ℂ (1348997960953 / 10 ^ 12 + (462842303653 / 10 ^ 12) * Complex.I)] :=
  rfl

/-- Weights $c_1, c_2, c_3 \in \mathbb{C}$ (indexed `0, 1, 2`) from the three-term two-point Padé
test approximation ($p = N_1 = N_2 = 3$), with $c_3 = \overline{c_2}$. -/
def cTest3 : Fin 3 → ℂ :=
  ![-1501034759773 / 10 ^ 15,
    5607293544244 / 10 ^ 17 - (1516208003305 / 10 ^ 16) * Complex.I,
    starRingEnd ℂ (5607293544244 / 10 ^ 17 - (1516208003305 / 10 ^ 16) * Complex.I)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.cTest3`. -/
theorem cTest3_def :
    cTest3 =
      ![-1501034759773 / 10 ^ 15,
        5607293544244 / 10 ^ 17 - (1516208003305 / 10 ^ 16) * Complex.I,
        starRingEnd ℂ (5607293544244 / 10 ^ 17 - (1516208003305 / 10 ^ 16) * Complex.I)] :=
  rfl

@[simp, grind =]
theorem lamTest3_zero : lamTest3 0 = 1119578657398 / 10 ^ 12 := rfl

@[simp, grind =]
theorem lamTest3_one :
    lamTest3 1 = 1348997960953 / 10 ^ 12 + (462842303653 / 10 ^ 12) * Complex.I := rfl

/-- Conjugate-pair relation $\lambda_3 = \overline{\lambda_2}$ for
`Papers.arxiv_2109_12061.lamTest3`. -/
theorem lamTest3_two_eq_conj : lamTest3 2 = starRingEnd ℂ (lamTest3 1) := rfl

@[simp, grind =]
theorem cTest3_zero : cTest3 0 = -1501034759773 / 10 ^ 15 := rfl

@[simp, grind =]
theorem cTest3_one :
    cTest3 1 = 5607293544244 / 10 ^ 17 - (1516208003305 / 10 ^ 16) * Complex.I := rfl

/-- Conjugate-pair relation $c_3 = \overline{c_2}$ for `Papers.arxiv_2109_12061.cTest3`. -/
theorem cTest3_two_eq_conj : cTest3 2 = starRingEnd ℂ (cTest3 1) := rfl

private def lamTest3ReInt : Fin 3 → ℤ :=
  ![1119578657398, 1348997960953, 1348997960953]

private def lamTest3ImInt : Fin 3 → ℤ :=
  ![0, 462842303653, -462842303653]

private def lamTest3Re (j : Fin 3) : ℚ :=
  (lamTest3ReInt j : ℚ) / 10 ^ 12

private def lamTest3Im (j : Fin 3) : ℚ :=
  (lamTest3ImInt j : ℚ) / 10 ^ 12

private def cTest3Re : Fin 3 → ℚ :=
  ![-1501034759773 / 10 ^ 15, 5607293544244 / 10 ^ 17, 5607293544244 / 10 ^ 17]

private def cTest3Im : Fin 3 → ℚ :=
  ![0, -(1516208003305 / 10 ^ 16), 1516208003305 / 10 ^ 16]

private lemma lamTest3_eq_mkRatComplex (j : Fin 3) :
    lamTest3 j = mkRatComplex (lamTest3Re j) (lamTest3Im j) := by
  fin_cases j
  · simp [lamTest3_def, lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, mkRatComplex]
  · simp [lamTest3_def, lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, mkRatComplex]
  · simp [lamTest3_def, lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, mkRatComplex,
      map_ofNat]
    ring

private lemma cTest3_eq_mkRatComplex (j : Fin 3) :
    cTest3 j = mkRatComplex (cTest3Re j) (cTest3Im j) := by
  fin_cases j
  · simp [cTest3_def, cTest3Re, cTest3Im, mkRatComplex]
  · simp [cTest3_def, cTest3Re, cTest3Im, mkRatComplex]
    norm_num
    ring
  · simp [cTest3_def, cTest3Re, cTest3Im, mkRatComplex, map_ofNat]

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamTest3` satisfies
$\mathrm{Re}(\lambda_j) > 1$. -/
theorem re_lamTest3_gt_one (j : Fin 3) : 1 < (lamTest3 j).re := by
  rw [lamTest3_eq_mkRatComplex, re_mkRatComplex]
  fin_cases j <;> norm_num [lamTest3Re, lamTest3ReInt]

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamTest3` has strictly positive real
part. -/
theorem re_lamTest3_pos (j : Fin 3) : 0 < (lamTest3 j).re :=
  lt_trans zero_lt_one (re_lamTest3_gt_one j)

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamTest3` is nonzero. -/
theorem lamTest3_ne_zero (j : Fin 3) : lamTest3 j ≠ 0 :=
  fun h ↦ (re_lamTest3_pos j).ne' (by simp [h])

private lemma lamTest3_intPair_injective :
    ∀ i j : Fin 3,
      (lamTest3ReInt i, lamTest3ImInt i) = (lamTest3ReInt j, lamTest3ImInt j) → i = j := by
  decide

/-- The three nodes in `Papers.arxiv_2109_12061.lamTest3` are pairwise distinct. -/
theorem lamTest3_injective : Function.Injective lamTest3 := by
  intro i j hij
  have h10 : (10 : ℚ) ^ 12 ≠ 0 := by norm_num
  have hreQ : lamTest3Re i = lamTest3Re j := by
    exact_mod_cast (by
      simpa [lamTest3_eq_mkRatComplex, re_mkRatComplex] using congrArg Complex.re hij)
  have himQ : lamTest3Im i = lamTest3Im j := by
    exact_mod_cast (by
      simpa [lamTest3_eq_mkRatComplex, im_mkRatComplex] using congrArg Complex.im hij)
  have hre : lamTest3ReInt i = lamTest3ReInt j :=
    Int.cast_injective ((div_left_inj₀ h10).mp hreQ)
  have him : lamTest3ImInt i = lamTest3ImInt j :=
    Int.cast_injective ((div_left_inj₀ h10).mp himQ)
  exact lamTest3_intPair_injective i j (Prod.ext hre him)

private lemma im_sum_test3_eq_zero {F : ℂ → ℂ → ℂ}
    (hF : ∀ z w : ℂ, F (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (F z w)) :
    (∑ j : Fin 3, F (cTest3 j) (lamTest3 j)).im = 0 := by
  rw [Fin.sum_univ_three, lamTest3_two_eq_conj, cTest3_two_eq_conj, add_assoc, Complex.add_im]
  have h0 : (F (cTest3 0) (lamTest3 0)).im = 0 :=
    im_eq_zero_of_conj_comm hF
      (by simp [cTest3_eq_mkRatComplex, im_mkRatComplex, cTest3Im])
      (by simp [lamTest3_eq_mkRatComplex, im_mkRatComplex, lamTest3Im, lamTest3ImInt])
  rw [h0, zero_add, im_add_conj_pair_eq_zero hF]

/-- For every real argument $x \in \mathbb{R}$, the three-term exponential sum
$\sum_{j=0}^2 c_j e^{-\lambda_j x}$ associated with `Papers.arxiv_2109_12061.cTest3` and
`Papers.arxiv_2109_12061.lamTest3` has zero imaginary part. -/
theorem expSum_test3_real_on_real (x : ℝ) :
    (∑ j : Fin 3, cTest3 j * Complex.exp (-lamTest3 j * (x : ℂ))).im = 0 := by
  refine im_sum_test3_eq_zero (F := fun z w ↦ z * Complex.exp (-w * (x : ℂ))) fun z w ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  simp

/-- For every $n \in \mathbb{N}$, the $n$-th Taylor derivative combination
$\sum_{j=0}^2 (-\lambda_j)^n c_j$ of the $p = 3$ exponential sum has zero imaginary part. -/
theorem im_deriv_test3_eq_zero (n : ℕ) :
    (∑ j : Fin 3, (-lamTest3 j) ^ n * cTest3 j).im = 0 :=
  im_sum_test3_eq_zero (F := fun z w ↦ (-w) ^ n * z) fun z w ↦ by simp

/-- For every $n \in \mathbb{N}$, the $n$-th moment combination
$\sum_{j=0}^2 c_j / \lambda_j^{n+1}$ of the $p = 3$ exponential sum has zero imaginary part. -/
theorem im_moment_test3_eq_zero (n : ℕ) :
    (∑ j : Fin 3, cTest3 j / (lamTest3 j) ^ (n + 1)).im = 0 :=
  im_sum_test3_eq_zero (F := fun z w ↦ z / w ^ (n + 1)) fun z w ↦ by simp

/-- Value sanity check at $n = 0$ for the $p = 3$ test parameters:
$\left\lVert \sum_{j=0}^2 c_j - (-1 / 720) \right\rVert < 10^{-11}$ (in fact $\approx 7.7 \times
10^{-16}$), matching $f(0) = -1 / 720$. -/
theorem norm_sum_cTest3_sub_lt :
    ‖(∑ j : Fin 3, cTest3 j) - (-1 / 720 : ℂ)‖ < 1e-11 := by
  have him : (∑ j : Fin 3, cTest3 j).im = 0 := by
    simpa using im_deriv_test3_eq_zero 0
  have hcast : (-1 / 720 : ℂ) = ((-1 / 720 : ℝ) : ℂ) := by norm_num
  rw [hcast, norm_sub_ofReal_eq_abs_re him, Fin.sum_univ_three]
  simp only [cTest3_eq_mkRatComplex, Complex.add_re, re_mkRatComplex]
  norm_num [cTest3Re]

/-- First-derivative sanity check at $n = 1$ for the $p = 3$ test parameters:
$\left\lVert \sum_{j=0}^2 (-\lambda_j) c_j - 1 / 720 \right\rVert < 10^{-11}$, matching
$f'(0) = 1 / 720$. -/
theorem norm_deriv_one_test3_sub_lt :
    ‖(∑ j : Fin 3, (-lamTest3 j) * cTest3 j) - (1 / 720 : ℂ)‖ < 1e-11 := by
  have him : (∑ j : Fin 3, (-lamTest3 j) * cTest3 j).im = 0 := by
    simpa using im_deriv_test3_eq_zero 1
  have hcast : (1 / 720 : ℂ) = ((1 / 720 : ℝ) : ℂ) := by norm_num
  rw [hcast, norm_sub_ofReal_eq_abs_re him, Fin.sum_univ_three]
  simp only [lamTest3_eq_mkRatComplex, cTest3_eq_mkRatComplex, neg_mkRatComplex, mul_mkRatComplex,
    Complex.add_re, re_mkRatComplex]
  norm_num [lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, cTest3Re, cTest3Im]

/-- Second-derivative sanity check at $n = 2$ for the $p = 3$ test parameters:
$\left\lVert \sum_{j=0}^2 (-\lambda_j)^2 c_j - (-1 / 756) \right\rVert < 10^{-11}$, matching
$f''(0) = -1 / 756$. -/
theorem norm_deriv_two_test3_sub_lt :
    ‖(∑ j : Fin 3, (-lamTest3 j) ^ 2 * cTest3 j) - (-1 / 756 : ℂ)‖ < 1e-11 := by
  have him := im_deriv_test3_eq_zero 2
  have hcast : (-1 / 756 : ℂ) = ((-1 / 756 : ℝ) : ℂ) := by norm_num
  rw [hcast, norm_sub_ofReal_eq_abs_re him, Fin.sum_univ_three]
  simp only [lamTest3_eq_mkRatComplex, cTest3_eq_mkRatComplex, neg_mkRatComplex,
    pow_two_mkRatComplex, mul_mkRatComplex, Complex.add_re, re_mkRatComplex]
  norm_num [lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, cTest3Re, cTest3Im]

/-- Zeroth-moment sanity check at $n = 0$ for the $p = 3$ test parameters:
$\left| \mathrm{Re}\left(\sum_{j=0}^2 c_j / \lambda_j\right) - (-0.001335339640) \right| < 10^{-9}$,
matching $\mu_0 = -\zeta(3) / (8 \pi^2) + 1 / 72 \approx -0.001335339640$. -/
theorem abs_re_moment_zero_test3_sub_lt :
    |(∑ j : Fin 3, cTest3 j / lamTest3 j).re - (-0.001335339640 : ℝ)| < 1e-9 := by
  have hden (j : Fin 3) : lamTest3Re j ^ 2 + lamTest3Im j ^ 2 ≠ 0 := by
    fin_cases j <;> norm_num [lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt]
  have hdiv (j : Fin 3) :
      (cTest3 j / lamTest3 j).re =
        (((cTest3Re j * lamTest3Re j + cTest3Im j * lamTest3Im j) /
          (lamTest3Re j ^ 2 + lamTest3Im j ^ 2) : ℚ) : ℝ) := by
    rw [cTest3_eq_mkRatComplex, lamTest3_eq_mkRatComplex, div_mkRatComplex _ _ _ _ (hden j),
      re_mkRatComplex]
  rw [Fin.sum_univ_three, Complex.add_re, Complex.add_re, hdiv 0, hdiv 1, hdiv 2]
  norm_num [lamTest3Re, lamTest3Im, lamTest3ReInt, lamTest3ImInt, cTest3Re, cTest3Im]

/-! ### 2. Fifteen-term double-precision parameters (`p = 15`, `N₁ = 22`, `N₂ = 8`) -/

/-- Exponents $\lambda_1, \dots, \lambda_{15} \in \mathbb{C}$ (indexed `0, ..., 14`) for the
double-precision two-point Padé approximation ($p = 15$, $N_1 = 22$, $N_2 = 8$), where
$\lambda_1, \dots, \lambda_7 \in \mathbb{R}$ and $\lambda_{2n+1} = \overline{\lambda_{2n}}$ for
$4 \le n \le 7$. -/
def lamP15 : Fin 15 → ℂ :=
  ![1015816941860969308 / 10 ^ 18,
    1053963061918305102 / 10 ^ 18,
    1116651540074509609 / 10 ^ 18,
    1207738507792217625 / 10 ^ 18,
    1332888622825204091 / 10 ^ 18,
    1719941572880692604 / 10 ^ 18,
    2930503690937967271 / 10 ^ 18,
    2231464874614817990 / 10 ^ 18 - (280912039207008020 / 10 ^ 18) * Complex.I,
    starRingEnd ℂ
      (2231464874614817990 / 10 ^ 18 - (280912039207008020 / 10 ^ 18) * Complex.I),
    2639898812086004465 / 10 ^ 18 - (873853916915943961 / 10 ^ 18) * Complex.I,
    starRingEnd ℂ
      (2639898812086004465 / 10 ^ 18 - (873853916915943961 / 10 ^ 18) * Complex.I),
    2941124258312725471 / 10 ^ 18 - (1605727317761697042 / 10 ^ 18) * Complex.I,
    starRingEnd ℂ
      (2941124258312725471 / 10 ^ 18 - (1605727317761697042 / 10 ^ 18) * Complex.I),
    3229198135526167105 / 10 ^ 18 + (2596457178929701727 / 10 ^ 18) * Complex.I,
    starRingEnd ℂ
      (3229198135526167105 / 10 ^ 18 + (2596457178929701727 / 10 ^ 18) * Complex.I)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.lamP15`. -/
theorem lamP15_def :
    lamP15 =
      ![1015816941860969308 / 10 ^ 18,
        1053963061918305102 / 10 ^ 18,
        1116651540074509609 / 10 ^ 18,
        1207738507792217625 / 10 ^ 18,
        1332888622825204091 / 10 ^ 18,
        1719941572880692604 / 10 ^ 18,
        2930503690937967271 / 10 ^ 18,
        2231464874614817990 / 10 ^ 18 - (280912039207008020 / 10 ^ 18) * Complex.I,
        starRingEnd ℂ
          (2231464874614817990 / 10 ^ 18 - (280912039207008020 / 10 ^ 18) * Complex.I),
        2639898812086004465 / 10 ^ 18 - (873853916915943961 / 10 ^ 18) * Complex.I,
        starRingEnd ℂ
          (2639898812086004465 / 10 ^ 18 - (873853916915943961 / 10 ^ 18) * Complex.I),
        2941124258312725471 / 10 ^ 18 - (1605727317761697042 / 10 ^ 18) * Complex.I,
        starRingEnd ℂ
          (2941124258312725471 / 10 ^ 18 - (1605727317761697042 / 10 ^ 18) * Complex.I),
        3229198135526167105 / 10 ^ 18 + (2596457178929701727 / 10 ^ 18) * Complex.I,
        starRingEnd ℂ
          (3229198135526167105 / 10 ^ 18 + (2596457178929701727 / 10 ^ 18) * Complex.I)] :=
  rfl

/-- Weights $c_1, \dots, c_{15} \in \mathbb{C}$ (indexed `0, ..., 14`) for the double-precision
two-point Padé approximation ($p = 15$, $N_1 = 22$, $N_2 = 8$), where
$c_1, \dots, c_7 \in \mathbb{R}$ and $c_{2n+1} = \overline{c_{2n}}$ for $4 \le n \le 7$. -/
def cP15 : Fin 15 → ℂ :=
  ![-3361986110456561101 / 10 ^ 23,
    -1894144561517152089 / 10 ^ 22,
    -5010483210821698243 / 10 ^ 22,
    -8578556468220969250 / 10 ^ 22,
    -8943696088058549902 / 10 ^ 22,
    1854241163038972664 / 10 ^ 21,
    -1918606889602829249 / 10 ^ 23,
    -3849191533344471619 / 10 ^ 22 + (2988868248105834482 / 10 ^ 22) * Complex.I,
    starRingEnd ℂ
      (-3849191533344471619 / 10 ^ 22 + (2988868248105834482 / 10 ^ 22) * Complex.I),
    1121264751590328248 / 10 ^ 23 - (4979727219667585924 / 10 ^ 24) * Complex.I,
    starRingEnd ℂ
      (1121264751590328248 / 10 ^ 23 - (4979727219667585924 / 10 ^ 24) * Complex.I),
    -1113878636296735895 / 10 ^ 25 - (9472403853117676266 / 10 ^ 26) * Complex.I,
    starRingEnd ℂ
      (-1113878636296735895 / 10 ^ 25 - (9472403853117676266 / 10 ^ 26) * Complex.I),
    -1508505417972961883 / 10 ^ 28 - (3899201018438800852 / 10 ^ 28) * Complex.I,
    starRingEnd ℂ
      (-1508505417972961883 / 10 ^ 28 - (3899201018438800852 / 10 ^ 28) * Complex.I)]

/-- Definitional unfolding of `Papers.arxiv_2109_12061.cP15`. -/
theorem cP15_def :
    cP15 =
      ![-3361986110456561101 / 10 ^ 23,
        -1894144561517152089 / 10 ^ 22,
        -5010483210821698243 / 10 ^ 22,
        -8578556468220969250 / 10 ^ 22,
        -8943696088058549902 / 10 ^ 22,
        1854241163038972664 / 10 ^ 21,
        -1918606889602829249 / 10 ^ 23,
        -3849191533344471619 / 10 ^ 22 + (2988868248105834482 / 10 ^ 22) * Complex.I,
        starRingEnd ℂ
          (-3849191533344471619 / 10 ^ 22 + (2988868248105834482 / 10 ^ 22) * Complex.I),
        1121264751590328248 / 10 ^ 23 - (4979727219667585924 / 10 ^ 24) * Complex.I,
        starRingEnd ℂ
          (1121264751590328248 / 10 ^ 23 - (4979727219667585924 / 10 ^ 24) * Complex.I),
        -1113878636296735895 / 10 ^ 25 - (9472403853117676266 / 10 ^ 26) * Complex.I,
        starRingEnd ℂ
          (-1113878636296735895 / 10 ^ 25 - (9472403853117676266 / 10 ^ 26) * Complex.I),
        -1508505417972961883 / 10 ^ 28 - (3899201018438800852 / 10 ^ 28) * Complex.I,
        starRingEnd ℂ
          (-1508505417972961883 / 10 ^ 28 - (3899201018438800852 / 10 ^ 28) * Complex.I)] :=
  rfl

private def lamP15ReInt : Fin 15 → ℤ :=
  ![1015816941860969308, 1053963061918305102, 1116651540074509609, 1207738507792217625,
    1332888622825204091, 1719941572880692604, 2930503690937967271, 2231464874614817990,
    2231464874614817990, 2639898812086004465, 2639898812086004465, 2941124258312725471,
    2941124258312725471, 3229198135526167105, 3229198135526167105]

private def lamP15ImInt : Fin 15 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0,
    -280912039207008020, 280912039207008020,
    -873853916915943961, 873853916915943961,
    -1605727317761697042, 1605727317761697042,
    2596457178929701727, -2596457178929701727]

private def lamP15Re (j : Fin 15) : ℚ :=
  (lamP15ReInt j : ℚ) / 10 ^ 18

private def lamP15Im (j : Fin 15) : ℚ :=
  (lamP15ImInt j : ℚ) / 10 ^ 18

private def cP15Re : Fin 15 → ℚ :=
  ![-3361986110456561101 / 10 ^ 23,
    -1894144561517152089 / 10 ^ 22,
    -5010483210821698243 / 10 ^ 22,
    -8578556468220969250 / 10 ^ 22,
    -8943696088058549902 / 10 ^ 22,
    1854241163038972664 / 10 ^ 21,
    -1918606889602829249 / 10 ^ 23,
    -3849191533344471619 / 10 ^ 22,
    -3849191533344471619 / 10 ^ 22,
    1121264751590328248 / 10 ^ 23,
    1121264751590328248 / 10 ^ 23,
    -1113878636296735895 / 10 ^ 25,
    -1113878636296735895 / 10 ^ 25,
    -1508505417972961883 / 10 ^ 28,
    -1508505417972961883 / 10 ^ 28]

private def cP15Im : Fin 15 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0,
    2988868248105834482 / 10 ^ 22,
    -(2988868248105834482 / 10 ^ 22),
    -(4979727219667585924 / 10 ^ 24),
    4979727219667585924 / 10 ^ 24,
    -(9472403853117676266 / 10 ^ 26),
    9472403853117676266 / 10 ^ 26,
    -(3899201018438800852 / 10 ^ 28),
    3899201018438800852 / 10 ^ 28]

private lemma lamP15_eq_mkRatComplex (j : Fin 15) :
    lamP15 j = mkRatComplex (lamP15Re j) (lamP15Im j) := by
  fin_cases j <;>
    simp [lamP15_def, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt, mkRatComplex, map_ofNat] <;>
    norm_num <;> ring

private lemma cP15_eq_mkRatComplex (j : Fin 15) :
    cP15 j = mkRatComplex (cP15Re j) (cP15Im j) := by
  fin_cases j <;>
    simp [cP15_def, cP15Re, cP15Im, mkRatComplex, map_ofNat] <;>
    norm_num <;> ring

/-- The first seven exponents $\lambda_1, \dots, \lambda_7$ (`0`-indexed `0..6`) in
`Papers.arxiv_2109_12061.lamP15` are purely real. -/
theorem im_lamP15_eq_zero_of_lt_seven {j : Fin 15} (hj : j.1 < 7) : (lamP15 j).im = 0 := by
  rw [lamP15_eq_mkRatComplex, im_mkRatComplex]
  fin_cases j <;> simp_all [lamP15Im, lamP15ImInt]

/-- The first seven weights $c_1, \dots, c_7$ (`0`-indexed `0..6`) in
`Papers.arxiv_2109_12061.cP15` are
purely real. -/
theorem im_cP15_eq_zero_of_lt_seven {j : Fin 15} (hj : j.1 < 7) : (cP15 j).im = 0 := by
  rw [cP15_eq_mkRatComplex, im_mkRatComplex]
  fin_cases j <;> simp_all [cP15Im]

/-- Conjugate-pair relation $\lambda_{2k+9} = \overline{\lambda_{2k+8}}$ (`0`-indexed indices
`(7, 8)`, `(9, 10)`, `(11, 12)`, `(13, 14)`) for `Papers.arxiv_2109_12061.lamP15`. -/
theorem lamP15_conj_pair (k : Fin 4) :
    lamP15 ⟨2 * k.1 + 8, by omega⟩ = starRingEnd ℂ (lamP15 ⟨2 * k.1 + 7, by omega⟩) := by
  fin_cases k <;> rfl

/-- Conjugate-pair relation $c_{2k+9} = \overline{c_{2k+8}}$ (`0`-indexed indices `(7, 8)`,
`(9, 10)`, `(11, 12)`, `(13, 14)`) for `Papers.arxiv_2109_12061.cP15`. -/
theorem cP15_conj_pair (k : Fin 4) :
    cP15 ⟨2 * k.1 + 8, by omega⟩ = starRingEnd ℂ (cP15 ⟨2 * k.1 + 7, by omega⟩) := by
  fin_cases k <;> rfl

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamP15` satisfies $\mathrm{Re}(\lambda_j)
> 1$ (and
in particular $\mathrm{Re}(\lambda_j) > 0.95$). -/
theorem re_lamP15_gt_one (j : Fin 15) : 1 < (lamP15 j).re := by
  rw [lamP15_eq_mkRatComplex, re_mkRatComplex]
  fin_cases j <;> norm_num [lamP15Re, lamP15ReInt]

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamP15` has strictly positive real part. -/
theorem re_lamP15_pos (j : Fin 15) : 0 < (lamP15 j).re :=
  lt_trans zero_lt_one (re_lamP15_gt_one j)

/-- Every node $\lambda_j$ in `Papers.arxiv_2109_12061.lamP15` is nonzero. -/
theorem lamP15_ne_zero (j : Fin 15) : lamP15 j ≠ 0 :=
  fun h ↦ (re_lamP15_pos j).ne' (by simp [h])

private lemma lamP15_intPair_injective :
    ∀ i j : Fin 15, (lamP15ReInt i, lamP15ImInt i) = (lamP15ReInt j, lamP15ImInt j) → i = j := by
  decide

/-- The fifteen nodes in `Papers.arxiv_2109_12061.lamP15` are pairwise distinct. -/
theorem lamP15_injective : Function.Injective lamP15 := by
  intro i j hij
  have h10 : (10 : ℚ) ^ 18 ≠ 0 := by norm_num
  have hreQ : lamP15Re i = lamP15Re j := by
    exact_mod_cast (by
      simpa [lamP15_eq_mkRatComplex, re_mkRatComplex] using congrArg Complex.re hij)
  have himQ : lamP15Im i = lamP15Im j := by
    exact_mod_cast (by
      simpa [lamP15_eq_mkRatComplex, im_mkRatComplex] using congrArg Complex.im hij)
  have hre : lamP15ReInt i = lamP15ReInt j :=
    Int.cast_injective ((div_left_inj₀ h10).mp hreQ)
  have him : lamP15ImInt i = lamP15ImInt j :=
    Int.cast_injective ((div_left_inj₀ h10).mp himQ)
  exact lamP15_intPair_injective i j (Prod.ext hre him)

private lemma im_sum_p15_eq_zero {F : ℂ → ℂ → ℂ}
    (hF : ∀ z w : ℂ, F (starRingEnd ℂ z) (starRingEnd ℂ w) = starRingEnd ℂ (F z w)) :
    (∑ j : Fin 15, F (cP15 j) (lamP15 j)).im = 0 := by
  have hreal (j : Fin 15) (hj : j.1 < 7) : (F (cP15 j) (lamP15 j)).im = 0 :=
    im_eq_zero_of_conj_comm hF (im_cP15_eq_zero_of_lt_seven hj) (im_lamP15_eq_zero_of_lt_seven hj)
  have hconj (k : Fin 4) :
      (F (cP15 ⟨2 * k.1 + 7, by omega⟩) (lamP15 ⟨2 * k.1 + 7, by omega⟩)).im +
        (F (cP15 ⟨2 * k.1 + 8, by omega⟩) (lamP15 ⟨2 * k.1 + 8, by omega⟩)).im = 0 := by
    rw [← Complex.add_im, cP15_conj_pair k, lamP15_conj_pair k]
    exact im_add_conj_pair_eq_zero hF _ _
  rw [im_sum_fin, sum_fin15_apply,
    hreal 0 (by decide), hreal 1 (by decide), hreal 2 (by decide), hreal 3 (by decide),
    hreal 4 (by decide), hreal 5 (by decide), hreal 6 (by decide)]
  have hp0 : (F (cP15 7) (lamP15 7)).im + (F (cP15 8) (lamP15 8)).im = 0 := hconj 0
  have hp1 : (F (cP15 9) (lamP15 9)).im + (F (cP15 10) (lamP15 10)).im = 0 := hconj 1
  have hp2 : (F (cP15 11) (lamP15 11)).im + (F (cP15 12) (lamP15 12)).im = 0 := hconj 2
  have hp3 : (F (cP15 13) (lamP15 13)).im + (F (cP15 14) (lamP15 14)).im = 0 := hconj 3
  linarith

/-- For every real argument $x \in \mathbb{R}$, the fifteen-term exponential sum
$\sum_{j=0}^{14} c_j e^{-\lambda_j x}$ associated with `Papers.arxiv_2109_12061.cP15` and
`Papers.arxiv_2109_12061.lamP15` has zero imaginary part. -/
theorem expSum_p15_real_on_real (x : ℝ) :
    (∑ j : Fin 15, cP15 j * Complex.exp (-lamP15 j * (x : ℂ))).im = 0 := by
  refine im_sum_p15_eq_zero (F := fun z w ↦ z * Complex.exp (-w * (x : ℂ))) fun z w ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  simp

/-- For every $n \in \mathbb{N}$, the $n$-th Taylor derivative combination
$\sum_{j=0}^{14} \lambda_j^n (-1)^n c_j$ of the $p = 15$ exponential sum has zero imaginary part. -/
theorem im_deriv_p15_eq_zero (n : ℕ) :
    (∑ j : Fin 15, (lamP15 j) ^ n * (-1 : ℂ) ^ n * cP15 j).im = 0 :=
  im_sum_p15_eq_zero (F := fun z w ↦ w ^ n * (-1 : ℂ) ^ n * z) fun z w ↦ by simp

/-- For every $n \in \mathbb{N}$, the $n$-th moment combination
$\sum_{j=0}^{14} c_j / \lambda_j^{n+1}$ of the $p = 15$ exponential sum has zero imaginary part. -/
theorem im_moment_p15_eq_zero (n : ℕ) :
    (∑ j : Fin 15, cP15 j / (lamP15 j) ^ (n + 1)).im = 0 :=
  im_sum_p15_eq_zero (F := fun z w ↦ z / w ^ (n + 1)) fun z w ↦ by simp

private def ratPowRe (a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => a
  | 2 => a ^ 2 - b ^ 2
  | 3 => a ^ 3 - 3 * a * b ^ 2
  | 4 => a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4
  | 5 => a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4
  | 6 => a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6
  | 7 => a ^ 7 - 21 * a ^ 5 * b ^ 2 + 35 * a ^ 3 * b ^ 4 - 7 * a * b ^ 6
  | _ => 0

private def ratPowIm (a b : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => b
  | 2 => 2 * a * b
  | 3 => 3 * a ^ 2 * b - b ^ 3
  | 4 => 4 * a ^ 3 * b - 4 * a * b ^ 3
  | 5 => 5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5
  | 6 => 6 * a ^ 5 * b - 20 * a ^ 3 * b ^ 3 + 6 * a * b ^ 5
  | 7 => 7 * a ^ 6 * b - 35 * a ^ 4 * b ^ 3 + 21 * a ^ 2 * b ^ 5 - b ^ 7
  | _ => 0

private lemma pow_mkRatComplex_of_lt_eight (a b : ℚ) :
    ∀ {n : ℕ}, n < 8 → (mkRatComplex a b) ^ n = mkRatComplex (ratPowRe a b n) (ratPowIm a b n)
  | 0, _ => by simp [ratPowRe, ratPowIm, mkRatComplex]
  | 1, _ => by simp [ratPowRe, ratPowIm]
  | 2, _ => pow_two_mkRatComplex a b
  | 3, _ => pow_three_mkRatComplex a b
  | 4, _ => pow_four_mkRatComplex a b
  | 5, _ => pow_five_mkRatComplex a b
  | 6, _ => pow_six_mkRatComplex a b
  | 7, _ => pow_seven_mkRatComplex a b
  | n + 8, hn => absurd hn (by omega)

private lemma re_deriv_term_p15 {n : ℕ} (hn : n < 8) (j : Fin 15) :
    ((lamP15 j) ^ n * (-1 : ℂ) ^ n * cP15 j).re =
      (((-1 : ℚ) ^ n *
        (ratPowRe (lamP15Re j) (lamP15Im j) n * cP15Re j -
          ratPowIm (lamP15Re j) (lamP15Im j) n * cP15Im j) : ℚ) : ℝ) := by
  have hrearr :
      (lamP15 j) ^ n * (-1 : ℂ) ^ n * cP15 j =
        mkRatComplex ((-1 : ℚ) ^ n) 0 * ((lamP15 j) ^ n * cP15 j) := by
    rw [mkRatComplex_zero_right, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    ring
  rw [hrearr, lamP15_eq_mkRatComplex, cP15_eq_mkRatComplex, pow_mkRatComplex_of_lt_eight _ _ hn,
    mul_mkRatComplex, mul_mkRatComplex, re_mkRatComplex]
  congr 1
  ring

private def derivTermP15Rat (n : ℕ) (j : Fin 15) : ℚ :=
  (-1 : ℚ) ^ n *
    (ratPowRe (lamP15Re j) (lamP15Im j) n * cP15Re j -
      ratPowIm (lamP15Re j) (lamP15Im j) n * cP15Im j)

private lemma norm_deriv_p15_sub_lt_of_rat {n : ℕ} (hn : n < 8) (target eps : ℚ)
    {targetC : ℂ} {epsR : ℝ} (htarget : targetC = (target : ℂ)) (heps : epsR = (eps : ℝ))
    (hbound : |(∑ j : Fin 15, derivTermP15Rat n j) - target| < eps) :
    ‖(∑ j : Fin 15, (lamP15 j) ^ n * (-1 : ℂ) ^ n * cP15 j) - targetC‖ < epsR := by
  have him := im_deriv_p15_eq_zero n
  have hcast : targetC = ((target : ℝ) : ℂ) := by
    rw [htarget]
    norm_cast
  have hdeq (j : Fin 15) :
      ((lamP15 j) ^ n * (-1 : ℂ) ^ n * cP15 j).re = (derivTermP15Rat n j : ℝ) :=
    re_deriv_term_p15 hn j
  have hR : ((|(∑ j : Fin 15, derivTermP15Rat n j) - target| : ℚ) : ℝ) < (eps : ℝ) := by
    exact_mod_cast hbound
  push_cast at hR
  rw [hcast, heps, norm_sub_ofReal_eq_abs_re him, re_sum_fin]
  simp only [hdeq, ← ratCast_sum_fin]
  exact hR

/-- Accuracy check at $n = 0$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} c_j - (-1 / 720) \right\rVert < 10^{-21}$, matching
$f(0) = -1 / 720$. -/
theorem norm_sum_cP15_sub_lt :
    ‖(∑ j : Fin 15, cP15 j) - (-1 / 720 : ℂ)‖ < 1e-21 := by
  have h0 := norm_deriv_p15_sub_lt_of_rat (n := 0) (by omega) (-1 / 720) (1 / 10 ^ 21)
    (targetC := (-1 / 720 : ℂ)) (epsR := 1e-21) (by norm_num) (by norm_num) (by
      rw [sum_fin15_apply]
      norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
        cP15Re, cP15Im])
  simpa using h0

/-- Accuracy check at $n = 1$ for the $p = 15$ parameters:
$\left\lVert -\sum_{j=0}^{14} \lambda_j c_j - 1 / 720 \right\rVert < 10^{-21}$, matching
$f'(0) = 1 / 720$. -/
theorem norm_neg_sum_lamP15_mul_cP15_sub_lt :
    ‖(-∑ j : Fin 15, lamP15 j * cP15 j) - (1 / 720 : ℂ)‖ < 1e-21 := by
  have h1 := norm_deriv_p15_sub_lt_of_rat (n := 1) (by omega) (1 / 720) (1 / 10 ^ 21)
    (targetC := (1 / 720 : ℂ)) (epsR := 1e-21) (by norm_num) (by norm_num) (by
      rw [sum_fin15_apply]
      norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
        cP15Re, cP15Im])
  have heq : (-∑ j : Fin 15, lamP15 j * cP15 j) =
      ∑ j : Fin 15, (lamP15 j) ^ 1 * (-1 : ℂ) ^ 1 * cP15 j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [heq]

/-- Accuracy check at $n = 2$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^2 (-1)^2 c_j - (-1 / 756) \right\rVert < 10^{-20}$,
matching $f''(0) = -1 / 756$. -/
theorem norm_deriv_two_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 2 * (-1 : ℂ) ^ 2 * cP15 j) - (-1 / 756 : ℂ)‖ < 1e-20 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (-1 / 756) (1 / 10 ^ 20) (by norm_num) (by norm_num) (by
    rw [sum_fin15_apply]
    norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
      cP15Re, cP15Im])

/-- Accuracy check at $n = 3$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^3 (-1)^3 c_j - 1 / 840 \right\rVert < 10^{-20}$,
matching $f^{(3)}(0) = 1 / 840$. -/
theorem norm_deriv_three_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 3 * (-1 : ℂ) ^ 3 * cP15 j) - (1 / 840 : ℂ)‖ < 1e-20 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (1 / 840) (1 / 10 ^ 20) (by norm_num) (by norm_num) (by
    rw [sum_fin15_apply]
    norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
      cP15Re, cP15Im])

/-- Accuracy check at $n = 4$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^4 (-1)^4 c_j - (-17 / 16800) \right\rVert < 10^{-19}$,
matching $f^{(4)}(0) = -17 / 16800$. -/
theorem norm_deriv_four_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 4 * (-1 : ℂ) ^ 4 * cP15 j) - (-17 / 16800 : ℂ)‖ < 1e-19 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (-17 / 16800) (1 / 10 ^ 19) (by norm_num) (by norm_num)
    (by
      rw [sum_fin15_apply]
      norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
        cP15Re, cP15Im])

/-- Accuracy check at $n = 5$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^5 (-1)^5 c_j - 5 / 6048 \right\rVert < 10^{-19}$,
matching $f^{(5)}(0) = 5 / 6048$. -/
theorem norm_deriv_five_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 5 * (-1 : ℂ) ^ 5 * cP15 j) - (5 / 6048 : ℂ)‖ < 1e-19 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (5 / 6048) (1 / 10 ^ 19) (by norm_num) (by norm_num) (by
    rw [sum_fin15_apply]
    norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
      cP15Re, cP15Im])

/-- Accuracy check at $n = 6$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^6 (-1)^6 c_j - (-113 / 166320) \right\rVert < 10^{-18}$,
matching $f^{(6)}(0) = -113 / 166320$. -/
theorem norm_deriv_six_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 6 * (-1 : ℂ) ^ 6 * cP15 j) - (-113 / 166320 : ℂ)‖ < 1e-18 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (-113 / 166320) (1 / 10 ^ 18) (by norm_num) (by norm_num)
    (by
      rw [sum_fin15_apply]
      norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
        cP15Re, cP15Im])

/-- Accuracy check at $n = 7$ for the $p = 15$ parameters:
$\left\lVert \sum_{j=0}^{14} \lambda_j^7 (-1)^7 c_j - 7 / 11880 \right\rVert < 10^{-18}$,
matching $f^{(7)}(0) = 7 / 11880$ (completing all $N_2 = 8$ prescribed Taylor conditions). -/
theorem norm_deriv_seven_p15_sub_lt :
    ‖(∑ j : Fin 15, (lamP15 j) ^ 7 * (-1 : ℂ) ^ 7 * cP15 j) - (7 / 11880 : ℂ)‖ < 1e-18 :=
  norm_deriv_p15_sub_lt_of_rat (by omega) (7 / 11880) (1 / 10 ^ 18) (by norm_num) (by norm_num) (by
    rw [sum_fin15_apply]
    norm_num [derivTermP15Rat, ratPowRe, ratPowIm, lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt,
      cP15Re, cP15Im])

/-- Zeroth-moment accuracy check at $n = 0$ for the $p = 15$ parameters:
$\left| \mathrm{Re}\left(\sum_{j=0}^{14} c_j / \lambda_j\right) -
(-1335339640307746501 / 10^{21}) \right| < 10^{-21}$, matching
$\mu_0 = -\zeta(3) / (8 \pi^2) + 1 / 72 \approx -0.001335339640307746501$. -/
theorem abs_re_moment_zero_p15_sub_lt :
    |(∑ j : Fin 15, cP15 j / lamP15 j).re - (-1335339640307746501 / 10 ^ 21 : ℝ)| < 1e-21 := by
  have hden (j : Fin 15) : lamP15Re j ^ 2 + lamP15Im j ^ 2 ≠ 0 := by
    fin_cases j <;> norm_num [lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt]
  have hdiv (j : Fin 15) :
      (cP15 j / lamP15 j).re =
        (((cP15Re j * lamP15Re j + cP15Im j * lamP15Im j) /
          (lamP15Re j ^ 2 + lamP15Im j ^ 2) : ℚ) : ℝ) := by
    rw [cP15_eq_mkRatComplex, lamP15_eq_mkRatComplex, div_mkRatComplex _ _ _ _ (hden j),
      re_mkRatComplex]
  rw [re_sum_fin]
  simp only [hdiv, ← ratCast_sum_fin]
  have hrat :
      |(∑ j : Fin 15,
          (cP15Re j * lamP15Re j + cP15Im j * lamP15Im j) /
            (lamP15Re j ^ 2 + lamP15Im j ^ 2)) -
        (-1335339640307746501 / 10 ^ 21 : ℚ)| < (1 / 10 ^ 21 : ℚ) := by
    rw [sum_fin15_apply]
    norm_num [lamP15Re, lamP15Im, lamP15ReInt, lamP15ImInt, cP15Re, cP15Im]
  have hR :
      ((|(∑ j : Fin 15,
          (cP15Re j * lamP15Re j + cP15Im j * lamP15Im j) /
            (lamP15Re j ^ 2 + lamP15Im j ^ 2)) -
        (-1335339640307746501 / 10 ^ 21 : ℚ)| : ℚ) : ℝ) < ((1 / 10 ^ 21 : ℚ) : ℝ) := by
    exact_mod_cast hrat
  rw [Rat.cast_abs, Rat.cast_sub] at hR
  have h1 : (1e-21 : ℝ) = ((1 / 10 ^ 21 : ℚ) : ℝ) := by norm_num
  have h2 : (-1335339640307746501 / 10 ^ 21 : ℝ) =
      ((-1335339640307746501 / 10 ^ 21 : ℚ) : ℝ) := by norm_num
  rw [h1, h2]
  exact hR

end Papers.arxiv_2109_12061

end
