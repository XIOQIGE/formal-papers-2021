module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Kraus, Annika Moucha, and Oliver Roth,
   "A sharp Bernstein-type inequality and application to the Carleson embedding theorem with matrix
   weights", arXiv:2110.10730 (v1), https://arxiv.org/abs/2110.10730v1. Original paper copyright (c)
   2021 Daniela Kraus, Annika Moucha, and Oliver Roth, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
   or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.Norm
public import Papers.arxiv_2110_10730.ChebyshevExtremal

import Papers.arxiv_2110_10730.FejerRiesz

/-!
# Sharp Bernstein-Type Origin Inequalities for Polynomials Bounded on the Positive Ray

This module formalizes the main sharp Bernstein-type inequality at the origin for complex
polynomials that are nonnegative and satisfy a rational growth bound on the positive real axis,
together with the unconditional quadratic origin bound without positivity, from Kraus, Moucha, and
Roth (`arXiv:2110.10730v1`):

1. **Positive-ray Koebe map on the punctured unit circle**: defines `Complex.posKoebeFun`
   ($k(z) = z / (1 + z)^2$), establishes the Cayley-square algebraic identity
   $k(z) = \frac{1}{4}\bigl(1 - ((1 - z) / (1 + z))^2\bigr)$ away from $z = -1$, and proves that
   $k$ maps $\{z \in \mathbb{C} : |z| = 1 \wedge z \ne -1\}$ onto the real ray $[1/4, \infty)$.
2. **Degree cutoff and Cayley auxiliary polynomial**: proves that any $p \in \mathbb{C}[X]$
   satisfying $|p(s)| \le s^{-1}(1 + s)^n$ for all $s > 0$ has vanishing coefficients in degrees
   $k \ge n$, constructs the homogenized Cayley auxiliary polynomial `Polynomial.cayleyAuxPoly`
   ($g(z) = 4^{-n} (1 + z)^{2n} (X p)\bigl(-((1 - z) / (1 + z))^2\bigr)$) of degree at most $2n$,
   verifies $g(1) = g'(1) = 0$ and $p(0) = -2 g''(1)$ (for $n \ge 1$), and establishes both
   $\|g\|_{\mathbb{T}} \le 1$ under the growth bound and $z^{-n} g(z) \ge 0$ on $|z| = 1$ when $p$
   is also nonnegative on $[0, \infty)$.
3. **Sharp positive-ray Bernstein-type inequality**: combines outer Fejér–Riesz factorization of
   `Polynomial.cayleyAuxPoly` with Lax's unit-circle derivative inequality to prove
   $|p(0)| \le n^2$ (`Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`), real specializations,
   and sharpness on `Polynomial.chebyshevPosRayPoly` (`Polynomial.sharp_bernstein_posRay_lemma`).
4. **General quadratic origin bound without positivity**: combines Blaschke root-flip disk-free
   reduction, Lax's inequality, and the closed-disk polar-derivative bound at $z = 1$ to prove
   $|p(0)| \le 2 n^2 - n$ (`Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`) and
   $|p(0)| \le e^2 n^2$ (`Polynomial.norm_eval_zero_le_exp_sq_mul_sq_of_bound`), together with an
   explicit $n = 2$ polynomial witness showing that $|p(0)| \le n^2$ fails without positivity
   (`Polynomial.exists_poly_bound_gt_sq_without_nonneg`).

## Main declarations

- Positive-ray Koebe map:
  `Complex.posKoebeFun`, `Complex.posKoebeFun_def`, `Complex.posKoebeFun_apply`,
  `Complex.posKoebeFun_eq_quarter_mul_one_sub_sq`,
  `Complex.image_posKoebeFun_unitCircle_diff_neg_one`.
- Degree cutoff and Cayley auxiliary polynomial:
  `Polynomial.degree_lt_of_norm_eval_le_inv_mul_add_one_pow`,
  `Polynomial.coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow`,
  `Polynomial.eq_zero_of_norm_eval_le_inv`, `Polynomial.cayleyAuxPoly`,
  `Polynomial.cayleyAuxPoly_def`, `Polynomial.coeff_cayleyAuxPoly_eq_zero_of_gt`,
  `Polynomial.eval_one_cayleyAuxPoly`, `Polynomial.eval_one_derivative_cayleyAuxPoly`,
  `Polynomial.eval_zero_eq_neg_two_mul_secondDeriv_cayleyAuxPoly`,
  `Polynomial.eval_cayleyAuxPoly_of_one_add_ne_zero`,
  `Polynomial.norm_eval_cayleyAuxPoly_le_one`, `Polynomial.circleSupNorm_cayleyAuxPoly_le_one`,
  `Polynomial.nonneg_zpow_mul_eval_cayleyAuxPoly`.
- Sharp positive-ray origin bound and Chebyshev equality:
  `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`,
  `Polynomial.re_eval_zero_le_sq_of_nonneg_of_bound`,
  `Polynomial.abs_eval_zero_le_sq_of_nonneg_of_bound`,
  `Polynomial.sharp_bernstein_posRay_lemma`.
- Unconditional origin bounds without positivity and sharpness witness:
  `Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`,
  `Polynomial.abs_eval_zero_le_two_mul_sq_sub_of_bound`,
  `Polynomial.norm_eval_zero_le_exp_sq_mul_sq_of_bound`,
  `Polynomial.exists_poly_bound_gt_sq_without_nonneg`.

## Source correspondence

- `main.tex` (`arXiv:2110.10730v1`):
  - `\label{lem:1}`, `\label{eq:bound}`, `\label{eq:1}`, `\label{eq:chebyshev}` (lines 312–326,
    373–402): `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`,
    `Polynomial.re_eval_zero_le_sq_of_nonneg_of_bound`,
    `Polynomial.abs_eval_zero_le_sq_of_nonneg_of_bound`,
    `Polynomial.sharp_bernstein_posRay_lemma`.
  - Koebe function and Laurent/Cayley auxiliary polynomial (lines 375–391, 406–413):
    `Complex.posKoebeFun`, `Complex.posKoebeFun_eq_quarter_mul_one_sub_sq`,
    `Complex.image_posKoebeFun_unitCircle_diff_neg_one`,
    `Polynomial.coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow`, `Polynomial.cayleyAuxPoly`,
    `Polynomial.eval_zero_eq_neg_two_mul_secondDeriv_cayleyAuxPoly`,
    `Polynomial.eval_cayleyAuxPoly_of_one_add_ne_zero`,
    `Polynomial.circleSupNorm_cayleyAuxPoly_le_one`,
    `Polynomial.nonneg_zpow_mul_eval_cayleyAuxPoly`.
  - `\label{eq:bct}` (lines 329–332): `Polynomial.norm_eval_zero_le_exp_sq_mul_sq_of_bound`.
  - `\label{eq:b1}` (lines 359–365, 404–421):
    `Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`,
    `Polynomial.abs_eval_zero_le_two_mul_sq_sub_of_bound`,
    `Polynomial.exists_poly_bound_gt_sq_without_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_10730

open _root_.Complex _root_.Polynomial
open scoped Polynomial ComplexOrder

/-! ### 1. Positive-Ray Koebe Function on the Punctured Unit Circle -/

namespace Complex

/-- The positive-ray Koebe function $k(z) = z / (1 + z)^2$ on `ℂ`, having its double pole at
$z = -1$ and mapping $\{|z| = 1, z \ne -1\}$ onto $[1/4, \infty)$. -/
def posKoebeFun (z : ℂ) : ℂ :=
  z / (1 + z) ^ 2

/-- Definitional formula for `Complex.posKoebeFun` as a function `ℂ → ℂ`. -/
theorem posKoebeFun_def : posKoebeFun = fun z : ℂ ↦ z / (1 + z) ^ 2 :=
  rfl

/-- Pointwise evaluation formula `posKoebeFun z = z / (1 + z) ^ 2`. -/
@[simp, grind =]
theorem posKoebeFun_apply (z : ℂ) : posKoebeFun z = z / (1 + z) ^ 2 :=
  rfl

/-- Cayley-square identity $z / (1 + z)^2 = \frac{1}{4}\bigl(1 - ((1 - z) / (1 + z))^2\bigr)$ for
every $z \in \mathbb{C}$ with $1 + z \ne 0$. -/
theorem posKoebeFun_eq_quarter_mul_one_sub_sq {z : ℂ} (h1z : 1 + z ≠ 0) :
    posKoebeFun z = (1 / 4 : ℂ) * (1 - ((1 - z) / (1 + z)) ^ 2) := by
  rw [posKoebeFun_apply]
  field_simp [h1z]
  ring

private lemma cayley_re_eq_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h1z : 1 + z ≠ 0) :
    ((1 - z) / (1 + z)).re = 0 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hzbar : starRingEnd ℂ z = z⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one])
  have hconj : starRingEnd ℂ ((1 - z) / (1 + z)) = -((1 - z) / (1 + z)) := by
    have hnum : 1 - z⁻¹ = z⁻¹ * (z - 1) := by rw [mul_sub, inv_mul_cancel₀ hz0, mul_one]
    have hden : 1 + z⁻¹ = z⁻¹ * (1 + z) := by rw [mul_add, mul_one, inv_mul_cancel₀ hz0, add_comm]
    rw [map_div₀, map_sub, map_add, map_one, hzbar, hnum, hden,
      mul_div_mul_left _ _ (inv_ne_zero hz0)]
    field_simp [h1z]
    ring
  have hre := congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma neg_cayley_sq_eq_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h1z : 1 + z ≠ 0) :
    -((1 - z) / (1 + z)) ^ 2 = ((((1 - z) / (1 + z)).im ^ 2 : ℝ) : ℂ) := by
  set u : ℂ := (1 - z) / (1 + z)
  have hre : u.re = 0 := cayley_re_eq_zero_of_norm_eq_one hz h1z
  have hu : u = (u.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  conv_lhs => rw [hu]
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- The positive-ray Koebe function `Complex.posKoebeFun` maps the punctured unit circle
`{z : ℂ | ‖z‖ = 1 ∧ z ≠ -1}` onto the real ray `{w : ℂ | w.im = 0 ∧ (1 / 4 : ℝ) ≤ w.re}`. -/
theorem image_posKoebeFun_unitCircle_diff_neg_one :
    posKoebeFun '' {z : ℂ | ‖z‖ = 1 ∧ z ≠ -1} =
      {w : ℂ | w.im = 0 ∧ (1 / 4 : ℝ) ≤ w.re} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz, hzne⟩, rfl⟩
    have h1z : 1 + z ≠ 0 := fun h0 ↦ hzne (eq_neg_of_add_eq_zero_right h0)
    set t : ℝ := ((1 - z) / (1 + z)).im
    have hsq := neg_cayley_sq_eq_im_sq_of_norm_eq_one hz h1z
    have hval : posKoebeFun z = (((1 + t ^ 2) / 4 : ℝ) : ℂ) := by
      rw [posKoebeFun_eq_quarter_mul_one_sub_sq h1z,
        show (1 : ℂ) - ((1 - z) / (1 + z)) ^ 2 = 1 + -((1 - z) / (1 + z)) ^ 2 by ring, hsq]
      push_cast
      ring
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by nlinarith [sq_nonneg t]⟩
  · rintro ⟨hw_im, hw_re⟩
    let t : ℝ := Real.sqrt (4 * w.re - 1)
    have ht_sq : t ^ 2 = 4 * w.re - 1 := Real.sq_sqrt (by linarith)
    let z : ℂ := (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I)
    have hden : 1 + (t : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      have hconj : 1 - (t : ℂ) * Complex.I = starRingEnd ℂ (1 + (t : ℂ) * Complex.I) := by
        simp [sub_eq_add_neg]
      rw [norm_div, hconj, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.mpr hden)
    have h1z_eq : 1 + z = 2 / (1 + (t : ℂ) * Complex.I) := by
      dsimp only [z]
      field_simp [hden]
      ring
    have h1z_ne : 1 + z ≠ 0 := by
      rw [h1z_eq]
      exact div_ne_zero two_ne_zero hden
    have hz_ne : z ≠ -1 := fun heq ↦ h1z_ne (by simp [heq])
    have hcay : (1 - z) / (1 + z) = (t : ℂ) * Complex.I := by
      have h1mz : 1 - z = 2 * (t : ℂ) * Complex.I / (1 + (t : ℂ) * Complex.I) := by
        dsimp only [z]
        field_simp [hden]
        ring
      rw [h1mz, h1z_eq]
      field_simp [hden]
    refine ⟨z, ⟨hz_norm, hz_ne⟩, ?_⟩
    rw [posKoebeFun_eq_quarter_mul_one_sub_sq h1z_ne, hcay, mul_pow, Complex.I_sq]
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
    have hcalc : (1 / 4 : ℂ) * (1 - (t : ℂ) ^ 2 * (-1)) = (((1 + t ^ 2) / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcalc, ht_sq]
    conv_rhs => rw [hw_eq]
    push_cast
    ring

end Complex

/-! ### 2. Degree Cutoff and the Homogenized Cayley Auxiliary Polynomial -/

namespace Polynomial

/-- If $p \in \mathbb{C}[X]$ satisfies $\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, then
$\deg p < n$. -/
theorem degree_lt_of_norm_eval_le_inv_mul_add_one_pow {n : ℕ} {p : ℂ[X]}
    (hp : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    p.degree < n := by
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [degree_eq_natDegree hp0]
  norm_cast
  by_contra! hle
  set d := p.natDegree
  set B : ℝ := ∑ k ∈ Finset.range d, ‖p.coeff k‖
  have hlc_pos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
  have hlin : ∀ s : ℝ, 1 ≤ s → s * ‖p.leadingCoeff‖ ≤ (2 : ℝ) ^ n + B := by
    intro s hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hsplit :
        p.eval (s : ℂ) =
          (∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k) + p.leadingCoeff * (s : ℂ) ^ d := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
    have hlead_le :
        ‖p.leadingCoeff‖ * s ^ d ≤
          ‖p.eval (s : ℂ)‖ + ‖∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k‖ := by
      have hsub :
          p.leadingCoeff * (s : ℂ) ^ d =
            p.eval (s : ℂ) - ∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k := by
        linear_combination -hsplit
      calc
        ‖p.leadingCoeff‖ * s ^ d
          = ‖p.leadingCoeff * (s : ℂ) ^ d‖ := by
              rw [norm_mul, norm_pow, Complex.norm_of_nonneg hs_pos.le]
        _ = ‖p.eval (s : ℂ) - ∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k‖ := by rw [hsub]
        _ ≤ ‖p.eval (s : ℂ)‖ + ‖∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k‖ :=
              norm_sub_le _ _
    have htail : s * ‖∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k‖ ≤ B * s ^ d := by
      calc
        s * ‖∑ k ∈ Finset.range d, p.coeff k * (s : ℂ) ^ k‖
          ≤ s * ∑ k ∈ Finset.range d, ‖p.coeff k * (s : ℂ) ^ k‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs_pos.le
        _ = ∑ k ∈ Finset.range d, ‖p.coeff k‖ * s ^ (k + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [norm_mul, norm_pow, Complex.norm_of_nonneg hs_pos.le, pow_succ']
              ring
        _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * s ^ d := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkd : k + 1 ≤ d := Finset.mem_range.mp hk
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hkd) (norm_nonneg _)
        _ = B * s ^ d := by rw [Finset.sum_mul]
    have hval : s * ‖p.eval (s : ℂ)‖ ≤ (2 : ℝ) ^ n * s ^ d := by
      have h1 : s * ‖p.eval (s : ℂ)‖ ≤ (1 + s) ^ n := by
        have h := mul_le_mul_of_nonneg_left (hp s hs_pos) hs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at h
      calc
        s * ‖p.eval (s : ℂ)‖ ≤ (1 + s) ^ n := h1
        _ ≤ (2 * s) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = (2 : ℝ) ^ n * s ^ n := mul_pow 2 s n
        _ ≤ (2 : ℝ) ^ n * s ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hle) (by positivity)
    have hcomb : s * ‖p.leadingCoeff‖ * s ^ d ≤ ((2 : ℝ) ^ n + B) * s ^ d := by
      nlinarith [mul_le_mul_of_nonneg_left hlead_le hs_pos.le]
    exact le_of_mul_le_mul_right hcomb (pow_pos hs_pos d)
  set s₀ : ℝ := max 1 (((2 : ℝ) ^ n + B + 1) / ‖p.leadingCoeff‖)
  have hs₀_ge : 1 ≤ s₀ := le_max_left _ _
  have hs₀_mul : (2 : ℝ) ^ n + B + 1 ≤ s₀ * ‖p.leadingCoeff‖ :=
    (div_le_iff₀ hlc_pos).mp (le_max_right 1 (((2 : ℝ) ^ n + B + 1) / ‖p.leadingCoeff‖))
  linarith [hlin s₀ hs₀_ge]

/-- If $p \in \mathbb{C}[X]$ satisfies $\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, then every
coefficient of $p$ in degree $k \ge n$ vanishes. -/
theorem coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow {n : ℕ} {p : ℂ[X]}
    (hp : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) {k : ℕ} (hk : n ≤ k) :
    p.coeff k = 0 :=
  coeff_eq_zero_of_degree_lt <|
    (degree_lt_of_norm_eval_le_inv_mul_add_one_pow hp).trans_le (WithBot.coe_le_coe.mpr hk)

/-- At $n = 0$, the growth bound $\|p(s)\| \le s^{-1}$ for all $s > 0$ forces $p = 0$. -/
theorem eq_zero_of_norm_eval_le_inv {p : ℂ[X]}
    (hp : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹) :
    p = 0 := by
  ext k
  rw [coeff_zero]
  exact coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow (n := 0)
    (fun s hs ↦ by simpa using hp s hs) (Nat.zero_le k)

/-- The homogenized Cayley auxiliary polynomial
$$g(X) = 4^{-n} \sum_{k=1}^n (X p)_k (-1)^k (1 - X)^{2k} (1 + X)^{2(n - k)} \in \mathbb{C}[X],$$
which has degree at most $2n$ and equals $4^{-n}(1 + z)^{2n} (X p)\bigl(-((1 - z)/(1 + z))^2\bigr)$
for $1 + z \ne 0$ whenever $p$ has coefficients vanishing in degrees $\ge n$. -/
def cayleyAuxPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((4 : ℂ)⁻¹ ^ n) *
    ∑ k ∈ Finset.Icc 1 n, C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
      (1 + X) ^ (2 * (n - k))

/-- Unfolding equation for `Polynomial.cayleyAuxPoly`. -/
theorem cayleyAuxPoly_def (n : ℕ) (p : ℂ[X]) :
    cayleyAuxPoly n p =
      C ((4 : ℂ)⁻¹ ^ n) *
        ∑ k ∈ Finset.Icc 1 n, C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
          (1 + X) ^ (2 * (n - k)) :=
  rfl

private lemma natDegree_one_sub_X_pow_le_complex (m : ℕ) :
    ((1 - X : ℂ[X]) ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans <|
    (Nat.mul_le_mul_left m ((natDegree_sub_le _ _).trans (by simp))).trans (Nat.mul_one m).le

private lemma natDegree_one_add_X_pow_le_complex (m : ℕ) :
    ((1 + X : ℂ[X]) ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans <|
    (Nat.mul_le_mul_left m ((natDegree_add_le _ _).trans (by simp))).trans (Nat.mul_one m).le

/-- Every coefficient of `cayleyAuxPoly n p` strictly above degree `2 * n` vanishes. -/
theorem coeff_cayleyAuxPoly_eq_zero_of_gt (n : ℕ) (p : ℂ[X]) {j : ℕ} (hj : j > 2 * n) :
    (cayleyAuxPoly n p).coeff j = 0 := by
  refine coeff_eq_zero_of_natDegree_lt ((?_: (cayleyAuxPoly n p).natDegree ≤ 2 * n).trans_lt hj)
  rw [cayleyAuxPoly_def]
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (Nat.add_le_add (natDegree_one_sub_X_pow_le_complex (2 * k))
    (natDegree_one_add_X_pow_le_complex (2 * (n - k)))).trans (by omega)

private lemma one_sub_X_two_mul_pow_eq (k : ℕ) (hk : 1 ≤ k) :
    (1 - X : ℂ[X]) ^ (2 * k) = (X - 1) ^ 2 * (X - 1) ^ (2 * (k - 1)) := by
  have heven : (1 - X : ℂ[X]) ^ (2 * k) = (X - 1) ^ (2 * k) := by
    rw [pow_mul, pow_mul, show (1 - X : ℂ[X]) ^ 2 = (X - 1) ^ 2 by ring]
  rw [heven, ← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]

private lemma eval_one_derivs_X_sub_one_sq_mul (B : ℂ[X]) :
    ((X - 1) ^ 2 * B).eval 1 = 0 ∧
      ((X - 1) ^ 2 * B).derivative.eval 1 = 0 ∧
      ((X - 1) ^ 2 * B).derivative.derivative.eval 1 = 2 * B.eval 1 := by
  have hsq : (X - 1 : ℂ[X]) ^ 2 = (X - 1) * (X - 1) := sq (X - 1)
  have hd1 : ((X - 1) ^ 2 * B).derivative = 2 * (X - 1) * B + (X - 1) ^ 2 * B.derivative := by
    rw [hsq, mul_assoc, derivative_mul, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_one, sub_zero]
    ring
  have hd2 :
      ((X - 1) ^ 2 * B).derivative.derivative =
        2 * B + 4 * (X - 1) * B.derivative + (X - 1) ^ 2 * B.derivative.derivative := by
    rw [hd1, derivative_add, mul_assoc 2 (X - 1) B, derivative_mul, derivative_mul,
      hsq, mul_assoc (X - 1) (X - 1) B.derivative, derivative_mul, derivative_mul]
    simp only [derivative_ofNat, derivative_sub, derivative_X, derivative_one, sub_zero]
    ring
  refine ⟨by simp, ?_, ?_⟩
  · rw [hd1]
    simp
  · rw [hd2]
    simp

private lemma cayleySummand_eq_X_sub_one_sq_mul (n k : ℕ) (hk1 : 1 ≤ k) (p : ℂ[X]) :
    (C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
        (1 + X) ^ (2 * (n - k)) : ℂ[X]) =
      (X - 1) ^ 2 * (C ((X * p).coeff k * (-1 : ℂ) ^ k) *
        (X - 1) ^ (2 * (k - 1)) * (1 + X) ^ (2 * (n - k))) := by
  rw [one_sub_X_two_mul_pow_eq k hk1]
  ring

/-- `cayleyAuxPoly n p` vanishes at `z = 1`. -/
@[simp, grind =]
theorem eval_one_cayleyAuxPoly (n : ℕ) (p : ℂ[X]) :
    (cayleyAuxPoly n p).eval 1 = 0 := by
  rw [cayleyAuxPoly_def, eval_mul, eval_C, eval_finsetSum]
  suffices ∑ k ∈ Finset.Icc 1 n,
      (C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
        (1 + X) ^ (2 * (n - k))).eval 1 = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [cayleySummand_eq_X_sub_one_sq_mul n k (Finset.mem_Icc.mp hk).1 p]
  exact (eval_one_derivs_X_sub_one_sq_mul _).1

/-- The first derivative of `cayleyAuxPoly n p` vanishes at `z = 1`. -/
@[simp, grind =]
theorem eval_one_derivative_cayleyAuxPoly (n : ℕ) (p : ℂ[X]) :
    (cayleyAuxPoly n p).derivative.eval 1 = 0 := by
  rw [cayleyAuxPoly_def, derivative_C_mul, eval_mul, eval_C, derivative_sum, eval_finsetSum]
  suffices ∑ k ∈ Finset.Icc 1 n,
      (C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
        (1 + X) ^ (2 * (n - k))).derivative.eval 1 = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [cayleySummand_eq_X_sub_one_sq_mul n k (Finset.mem_Icc.mp hk).1 p]
  exact (eval_one_derivs_X_sub_one_sq_mul _).2.1

/-- Second-derivative origin identity: for $n > 0$ and any $p \in \mathbb{C}[X]$,
$p(0) = -2 g''(1)$ where $g = \mathrm{cayleyAuxPoly}\,n\,p$. -/
theorem eval_zero_eq_neg_two_mul_secondDeriv_cayleyAuxPoly {n : ℕ} (hn : 0 < n) (p : ℂ[X]) :
    p.eval 0 = -2 * (cayleyAuxPoly n p).derivative.derivative.eval 1 := by
  rw [cayleyAuxPoly_def, derivative_C_mul, derivative_C_mul, eval_mul, eval_C,
    derivative_sum, derivative_sum, eval_finsetSum]
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
          (C ((X * p).coeff k * (-1 : ℂ) ^ k) * (1 - X) ^ (2 * k) *
            (1 + X) ^ (2 * (n - k))).derivative.derivative.eval 1 =
        2 * (-(p.eval 0) * (4 : ℂ) ^ (n - 1)) := by
    rw [Finset.sum_eq_single 1]
    · rw [cayleySummand_eq_X_sub_one_sq_mul n 1 le_rfl p,
        (eval_one_derivs_X_sub_one_sq_mul _).2.2]
      have hc1 : (X * p).coeff 1 = p.eval 0 := by
        rw [mul_comm, coeff_mul_X, coeff_zero_eq_eval_zero]
      have hpow4 : ((1 + (1 : ℂ)) ^ (2 * (n - 1))) = (4 : ℂ) ^ (n - 1) := by
        rw [pow_mul]
        norm_num
      simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, pow_one, hc1, eval_mul, eval_C,
        eval_pow, eval_add, eval_one, eval_X, hpow4]
      ring
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_gt : 0 < 2 * (k - 1) := by omega
      rw [cayleySummand_eq_X_sub_one_sq_mul n k hk1 p,
        (eval_one_derivs_X_sub_one_sq_mul _).2.2]
      simp [zero_pow hk_gt.ne']
    · intro h1
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h1
  rw [hsum]
  have h4pow : (4 : ℂ)⁻¹ ^ n * ((4 : ℂ) * (4 : ℂ) ^ (n - 1)) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  linear_combination -p.eval 0 * h4pow

/-- Rational evaluation formula for `cayleyAuxPoly n p`: when all coefficients of $p$ in degrees
$k \ge n$ vanish and $1 + z \ne 0$, $(\mathrm{cayleyAuxPoly}\,n\,p)(z)$ equals
$((1 + z)^{2n} / 4^n)\,(X p)\bigl(-((1 - z) / (1 + z))^2\bigr)$. -/
theorem eval_cayleyAuxPoly_of_one_add_ne_zero {n : ℕ} {p : ℂ[X]}
    (hp_deg : ∀ k ≥ n, p.coeff k = 0) {z : ℂ} (h1z : 1 + z ≠ 0) :
    (cayleyAuxPoly n p).eval z =
      ((1 + z) ^ (2 * n) / (4 : ℂ) ^ n) * (X * p).eval (-((1 - z) / (1 + z)) ^ 2) := by
  have hXp_deg : ∀ k > n, (X * p).coeff k = 0 := fun k hk ↦ by
    rcases k with _ | m
    · omega
    · rw [mul_comm, coeff_mul_X]
      exact hp_deg m (by omega)
  have hXp_eval : ∀ w : ℂ, (X * p).eval w = ∑ k ∈ Finset.Icc 1 n, (X * p).coeff k * w ^ k := by
    intro w
    rw [eval_eq_sum, Polynomial.sum_def]
    have hsub : (X * p).support ⊆ Finset.Icc 1 n := fun k hk ↦ by
      rw [mem_support_iff] at hk
      rw [Finset.mem_Icc]
      rcases k with _ | m
      · exfalso; apply hk; simp
      · refine ⟨by omega, ?_⟩
        by_contra! hgt
        exact hk (hXp_deg (m + 1) hgt)
    exact Finset.sum_subset hsub fun k _ hk ↦ by simp [notMem_support_iff.mp hk]
  rw [cayleyAuxPoly_def, eval_mul, eval_C, eval_finsetSum, hXp_eval, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X]
  have hpow_split : (1 + z) ^ (2 * n) = (1 + z) ^ (2 * k) * (1 + z) ^ (2 * (n - k)) := by
    rw [← pow_add, show 2 * k + 2 * (n - k) = 2 * n by omega]
  have hw_pow :
      (-((1 - z) / (1 + z)) ^ 2) ^ k =
        (-1 : ℂ) ^ k * ((1 - z) ^ (2 * k) / (1 + z) ^ (2 * k)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, div_pow]
  have hden_k : (1 + z) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) h1z
  have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hw_pow, hpow_split, inv_pow]
  field_simp [hden_k, h4n]

private lemma eval_cayleyAuxPoly_unitCircle_ne_neg_one {n : ℕ} {p : ℂ[X]}
    (hp_deg : ∀ k ≥ n, p.coeff k = 0) {z : ℂ} (hz : ‖z‖ = 1) (hzne : z ≠ -1) :
    let s : ℝ := ((1 - z) / (1 + z)).im ^ 2
    (cayleyAuxPoly n p).eval z =
      z ^ n * (((s / (1 + s) ^ n : ℝ) : ℂ) * p.eval (s : ℂ)) := by
  intro s
  have h1z : 1 + z ≠ 0 := fun h0 ↦ hzne (eq_neg_of_add_eq_zero_right h0)
  have hs_nonneg : 0 ≤ s := sq_nonneg _
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ne : (1 + (s : ℂ)) ≠ 0 := by
    exact_mod_cast h1s_pos.ne'
  have hsq : -((1 - z) / (1 + z)) ^ 2 = (s : ℂ) :=
    Complex.neg_cayley_sq_eq_im_sq_of_norm_eq_one hz h1z
  have hkoebe := Complex.posKoebeFun_eq_quarter_mul_one_sub_sq h1z
  rw [Complex.posKoebeFun_apply,
    show (1 : ℂ) - ((1 - z) / (1 + z)) ^ 2 = 1 + -((1 - z) / (1 + z)) ^ 2 by ring, hsq] at hkoebe
  have hbase : (1 + z) ^ 2 / 4 = z / (1 + (s : ℂ)) := by
    have h1z2 : (1 + z) ^ 2 ≠ 0 := pow_ne_zero 2 h1z
    field_simp [h1z2, h1s_ne] at hkoebe ⊢
    linear_combination -hkoebe
  have hbase_pow : (1 + z) ^ (2 * n) / (4 : ℂ) ^ n = z ^ n / (1 + (s : ℂ)) ^ n := by
    rw [pow_mul, ← div_pow, hbase, div_pow]
  rw [eval_cayleyAuxPoly_of_one_add_ne_zero hp_deg h1z, hsq, eval_mul, eval_X, hbase_pow]
  have hcast : ((s / (1 + s) ^ n : ℝ) : ℂ) = (s : ℂ) / (1 + (s : ℂ)) ^ n := by
    push_cast
    rfl
  rw [hcast]
  ring

private lemma le_zero_of_continuous_at_zero_Ioo {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ 0) : g 0 ≤ 0 := by
  suffices ∀ ε > (0 : ℝ), g 0 ≤ 0 + ε from le_of_forall_pos_le_add this
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp (hg.tendsto 0) ε hε
  let t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht₀_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  have ht₀_dist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hd := hclose ht₀_dist
  rw [Real.dist_eq] at hd
  linarith [h t₀ ht₀_mem, abs_lt.mp hd]

private lemma neg_exp_mul_I_ne_neg_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    -Complex.exp ((t : ℂ) * Complex.I) ≠ -1 := by
  intro heq
  have hexp : Complex.exp ((t : ℂ) * Complex.I) = 1 := neg_inj.mp heq
  have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])).ne' him

/-- Pointwise unit-circle bound: if $\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, then
$\|(\mathrm{cayleyAuxPoly}\,n\,p)(z)\| \le 1$ for every $z \in \mathbb{C}$ with $\|z\| = 1$. -/
theorem norm_eval_cayleyAuxPoly_le_one {n : ℕ} {p : ℂ[X]}
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(cayleyAuxPoly n p).eval z‖ ≤ 1 := by
  have hp_deg : ∀ k ≥ n, p.coeff k = 0 :=
    fun _ hk ↦ coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow hp_bound hk
  have haway : ∀ w : ℂ, ‖w‖ = 1 → w ≠ -1 → ‖(cayleyAuxPoly n p).eval w‖ ≤ 1 := by
    intro w hw hwne
    rw [eval_cayleyAuxPoly_unitCircle_ne_neg_one hp_deg hw hwne]
    set s : ℝ := ((1 - w) / (1 + w)).im ^ 2
    have hs_nonneg : 0 ≤ s := sq_nonneg _
    have h1s_pos : 0 < (1 + s) ^ n := pow_pos (by linarith) n
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · simp [← hs0]
    · rw [norm_mul, norm_pow, hw, one_pow, one_mul, norm_mul,
        Complex.norm_of_nonneg (div_nonneg hs_nonneg h1s_pos.le)]
      calc
        s / (1 + s) ^ n * ‖p.eval (s : ℂ)‖
          ≤ s / (1 + s) ^ n * (s⁻¹ * (1 + s) ^ n) :=
              mul_le_mul_of_nonneg_left (hp_bound s hs_pos) (div_nonneg hs_nonneg h1s_pos.le)
        _ = 1 := by field_simp [hs_pos.ne', h1s_pos.ne']
  by_cases hzne : z = -1
  · subst hzne
    let γ : ℝ → ℂ := fun t ↦ -Complex.exp ((t : ℂ) * Complex.I)
    have hcont : Continuous fun t : ℝ ↦ ‖(cayleyAuxPoly n p).eval (γ t)‖ - 1 := by fun_prop
    have hle := le_zero_of_continuous_at_zero_Ioo hcont fun t ht ↦
      sub_nonpos.mpr (haway (γ t) (by simp [γ, Complex.norm_exp_ofReal_mul_I])
        (neg_exp_mul_I_ne_neg_one_of_mem_Ioo ht))
    simpa [γ] using hle
  · exact haway z hz hzne

/-- Uniform unit-circle norm bound $\|\mathrm{cayleyAuxPoly}\,n\,p\|_{\mathbb{T}} \le 1$ under the
positive-ray growth hypothesis $\|p(s)\| \le s^{-1}(1 + s)^n$ for $s > 0$. -/
theorem circleSupNorm_cayleyAuxPoly_le_one {n : ℕ} {p : ℂ[X]}
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    (cayleyAuxPoly n p).circleSupNorm ≤ 1 :=
  circleSupNorm_le_iff.mpr fun _ hz ↦ norm_eval_cayleyAuxPoly_le_one hp_bound hz

/-- Unit-circle Laurent nonnegativity: if $p(s) \ge 0$ for all $s \ge 0$ and
$\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, then
$0 \le z^{-n} (\mathrm{cayleyAuxPoly}\,n\,p)(z)$ for every $z \in \mathbb{C}$ with $\|z\| = 1$. -/
theorem nonneg_zpow_mul_eval_cayleyAuxPoly {n : ℕ} {p : ℂ[X]}
    (hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ))
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ z⁻¹ ^ n * (cayleyAuxPoly n p).eval z := by
  have hp_deg : ∀ k ≥ n, p.coeff k = 0 :=
    fun _ hk ↦ coeff_eq_zero_of_norm_eval_le_inv_mul_add_one_pow hp_bound hk
  have haway : ∀ w : ℂ, ‖w‖ = 1 → w ≠ -1 → 0 ≤ w⁻¹ ^ n * (cayleyAuxPoly n p).eval w := by
    intro w hw hwne
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw.symm ▸ one_ne_zero)
    rw [eval_cayleyAuxPoly_unitCircle_ne_neg_one hp_deg hw hwne]
    set s : ℝ := ((1 - w) / (1 + w)).im ^ 2
    have hs_nonneg : 0 ≤ s := sq_nonneg _
    have hcancel :
        w⁻¹ ^ n * (w ^ n * (((s / (1 + s) ^ n : ℝ) : ℂ) * p.eval (s : ℂ))) =
          ((s / (1 + s) ^ n : ℝ) : ℂ) * p.eval (s : ℂ) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, one_mul]
    rw [hcancel]
    have hps := Complex.nonneg_iff.mp (hp_nonneg s hs_nonneg)
    have hcoef_nn : 0 ≤ s / (1 + s) ^ n :=
      div_nonneg hs_nonneg (pow_nonneg (by linarith) n)
    rw [Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨mul_nonneg hcoef_nn hps.1, by rw [← hps.2, mul_zero]⟩
  by_cases hzne : z = -1
  · subst hzne
    let γ : ℝ → ℂ := fun t ↦ -Complex.exp ((t : ℂ) * Complex.I)
    let η : ℝ → ℂ := fun t ↦ (-Complex.exp (-(t : ℂ) * Complex.I)) ^ n *
      (cayleyAuxPoly n p).eval (γ t)
    have hη_eq : ∀ t : ℝ, η t = (γ t)⁻¹ ^ n * (cayleyAuxPoly n p).eval (γ t) := fun t ↦ by
      dsimp only [η, γ]
      rw [inv_neg, ← Complex.exp_neg, neg_mul]
    have hη_away : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ η t := fun t ht ↦ by
      rw [hη_eq t]
      exact haway (γ t) (by simp [γ, Complex.norm_exp_ofReal_mul_I])
        (neg_exp_mul_I_ne_neg_one_of_mem_Ioo ht)
    have hre0 : 0 ≤ (η 0).re := by
      have hneg := le_zero_of_continuous_at_zero_Ioo (g := fun t ↦ -(η t).re) (by fun_prop)
        fun t ht ↦ neg_nonpos.mpr (Complex.nonneg_iff.mp (hη_away t ht)).1
      linarith
    have him_le : (η 0).im ≤ 0 :=
      le_zero_of_continuous_at_zero_Ioo (g := fun t ↦ (η t).im) (by fun_prop)
        fun t ht ↦ (Complex.nonneg_iff.mp (hη_away t ht)).2.symm.le
    have him_ge : 0 ≤ (η 0).im := by
      have hneg := le_zero_of_continuous_at_zero_Ioo (g := fun t ↦ -(η t).im) (by fun_prop)
        fun t ht ↦ neg_nonpos.mpr (Complex.nonneg_iff.mp (hη_away t ht)).2.le
      linarith
    have hη0 : η 0 = (-1 : ℂ)⁻¹ ^ n * (cayleyAuxPoly n p).eval (-1) := by simp [η, γ]
    rw [← hη0, Complex.nonneg_iff]
    exact ⟨hre0, le_antisymm him_ge him_le⟩
  · exact haway z hz hzne

/-! ### 3. Sharp Positive-Ray Bernstein-Type Origin Inequality -/

private lemma norm_eval_zero_le_sq_of_pos_of_nonneg_of_bound {n : ℕ} (hn : 0 < n) {p : ℂ[X]}
    (hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ))
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    ‖p.eval 0‖ ≤ (n : ℝ) ^ 2 := by
  let G : ℂ[X] := cayleyAuxPoly n p
  have hp0_eq : p.eval 0 = -2 * G.derivative.derivative.eval 1 :=
    eval_zero_eq_neg_two_mul_secondDeriv_cayleyAuxPoly hn p
  have hG_deg : ∀ j > 2 * n, G.coeff j = 0 := fun _ hj ↦ coeff_cayleyAuxPoly_eq_zero_of_gt n p hj
  by_cases hG0 : G = 0
  · rw [hp0_eq, hG0]
    simp
  · obtain ⟨P, hP_deg, hP_free, hG_fac, _, hP_sq⟩ :=
      exists_outer_fejerRiesz_conjReverse hG_deg
        (fun _ hz ↦ nonneg_zpow_mul_eval_cayleyAuxPoly hp_nonneg hp_bound hz)
    have hP_sup : P.circleSupNorm ≤ 1 := circleSupNorm_le_iff.mpr fun z hz ↦ by
      have hre_le : (z⁻¹ ^ n * G.eval z).re ≤ 1 := by
        calc
          (z⁻¹ ^ n * G.eval z).re ≤ ‖z⁻¹ ^ n * G.eval z‖ := Complex.re_le_norm _
          _ = ‖G.eval z‖ := by rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul]
          _ ≤ 1 := norm_eval_cayleyAuxPoly_le_one hp_bound hz
      have hsq_le : ‖P.eval z‖ ^ 2 ≤ 1 := (hP_sq z hz).trans_le hre_le
      nlinarith [norm_nonneg (P.eval z)]
    have hP1_sq : ‖P.eval 1‖ ^ 2 = 0 := by
      have h1 := hP_sq 1 norm_one
      have hG1 : G.eval 1 = 0 := eval_one_cayleyAuxPoly n p
      simpa [hG1] using h1
    have hP1 : P.eval 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hP1_sq)
    have hPcr1 : (P.conjReverse n).eval 1 = 0 := by
      rw [eval_conjReverse_of_norm_eq_one hP_deg norm_one, hP1, map_zero, mul_zero]
    have hPcr_deriv1 : (P.conjReverse n).derivative.eval 1 = -starRingEnd ℂ (P.derivative.eval 1) :=
      by
        have h := mul_eval_derivative_conjReverse_of_norm_eq_one hP_deg (z := 1) norm_one
        simpa [hPcr1] using h
    have hG_d2 :
        G.derivative.derivative.eval 1 =
          -2 * ((‖P.derivative.eval 1‖ ^ 2 : ℝ) : ℂ) := by
      have hd2 :
          (P * P.conjReverse n).derivative.derivative =
            P.derivative.derivative * P.conjReverse n +
              2 * P.derivative * (P.conjReverse n).derivative +
              P * (P.conjReverse n).derivative.derivative := by
        rw [derivative_mul, derivative_add, derivative_mul, derivative_mul]
        ring
      rw [hG_fac, hd2]
      simp only [eval_add, eval_mul, eval_ofNat, hP1, hPcr1, mul_zero, zero_mul, zero_add, add_zero,
        hPcr_deriv1]
      rw [mul_neg, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      ring
    have hp0_norm : ‖p.eval 0‖ = 4 * ‖P.derivative.eval 1‖ ^ 2 := by
      rw [hp0_eq, hG_d2,
        show (-2 : ℂ) * (-2 * ((‖P.derivative.eval 1‖ ^ 2 : ℝ) : ℂ)) =
          ((4 * ‖P.derivative.eval 1‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
    have hP'_le : ‖P.derivative.eval 1‖ ≤ (n : ℝ) / 2 := by
      calc
        ‖P.derivative.eval 1‖ ≤ P.derivative.circleSupNorm :=
          norm_eval_le_circleSupNorm_of_norm_eq_one norm_one
        _ ≤ (n : ℝ) / 2 * P.circleSupNorm :=
          circleSupNorm_derivative_le_half_of_eval_ne_zero_ball hP_deg (hP_free hG0)
        _ ≤ (n : ℝ) / 2 * 1 :=
          mul_le_mul_of_nonneg_left hP_sup (by positivity)
        _ = (n : ℝ) / 2 := mul_one _
    rw [hp0_norm]
    have hsq : ‖P.derivative.eval 1‖ ^ 2 ≤ ((n : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hP'_le 2
    linarith

/-- **Sharp Bernstein-type positive-ray origin inequality**: for every $n \in \mathbb{N}$ and every
polynomial $p \in \mathbb{C}[X]$ satisfying $0 \le p(s)$ for all $s \ge 0$ and
$\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, one has $\|p(0)\| \le n^2$. -/
theorem norm_eval_zero_le_sq_of_nonneg_of_bound {n : ℕ} {p : ℂ[X]}
    (hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ))
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    ‖p.eval 0‖ ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : p = 0 := eq_zero_of_norm_eval_le_inv fun s hs ↦ by simpa using hp_bound s hs
    simp [hp0]
  · exact norm_eval_zero_le_sq_of_pos_of_nonneg_of_bound hn hp_nonneg hp_bound

/-- Real-part specialization of `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`: under the
same positive-ray hypotheses, $\mathrm{Re}(p(0)) \le n^2$. -/
theorem re_eval_zero_le_sq_of_nonneg_of_bound {n : ℕ} {p : ℂ[X]}
    (hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ))
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    (p.eval 0).re ≤ (n : ℝ) ^ 2 :=
  (Complex.re_le_norm (p.eval 0)).trans
    (norm_eval_zero_le_sq_of_nonneg_of_bound hp_nonneg hp_bound)

private lemma eval_map_real_to_complex (p : ℝ[X]) (s : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (s : ℂ) = ((p.eval s : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) s

/-- Real-polynomial specialization of `Polynomial.norm_eval_zero_le_sq_of_nonneg_of_bound`: if
$p \in \mathbb{R}[X]$ satisfies $0 \le p(s)$ for all $s \ge 0$ and $|p(s)| \le s^{-1}(1 + s)^n$ for
all $s > 0$, then $|p(0)| \le n^2$. -/
theorem abs_eval_zero_le_sq_of_nonneg_of_bound {n : ℕ} {p : ℝ[X]}
    (hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval s)
    (hp_bound : ∀ s : ℝ, 0 < s → |p.eval s| ≤ s⁻¹ * (1 + s) ^ n) :
    |p.eval 0| ≤ (n : ℝ) ^ 2 := by
  have h := norm_eval_zero_le_sq_of_nonneg_of_bound (n := n) (p := p.map (algebraMap ℝ ℂ))
    (fun s hs ↦ by
      rw [eval_map_real_to_complex, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨hp_nonneg s hs, rfl⟩)
    (fun s hs ↦ by
      rw [eval_map_real_to_complex, Complex.norm_real, Real.norm_eq_abs]
      exact hp_bound s hs)
  have h0 := eval_map_real_to_complex p 0
  rw [Complex.ofReal_zero] at h0
  rwa [h0, Complex.norm_real, Real.norm_eq_abs] at h

/-- **Sharp positive-ray Bernstein-type inequality and Chebyshev equality**: for every positive
integer $n > 0$, every $p \in \mathbb{C}[X]$ that is nonnegative on $[0, \infty)$ and bounded by
$s^{-1}(1 + s)^n$ on $(0, \infty)$ satisfies $\|p(0)\| \le n^2$, and the Chebyshev extremal
polynomial `chebyshevPosRayPoly n` satisfies both admissibility conditions and attains
$\|(\mathrm{chebyshevPosRayPoly}\,n)(0)\| = n^2$. -/
theorem sharp_bernstein_posRay_lemma {n : ℕ} (hn : 0 < n) :
    (∀ p : ℂ[X], (∀ s : ℝ, 0 ≤ s → 0 ≤ p.eval (s : ℂ)) →
      (∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) →
      ‖p.eval 0‖ ≤ (n : ℝ) ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s → 0 ≤ (chebyshevPosRayPoly n).eval (s : ℂ)) ∧
    (∀ s : ℝ, 0 < s → ‖(chebyshevPosRayPoly n).eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) ∧
    ‖(chebyshevPosRayPoly n).eval 0‖ = (n : ℝ) ^ 2 :=
  ⟨fun _ hp_nn hp_bd ↦ norm_eval_zero_le_sq_of_pos_of_nonneg_of_bound hn hp_nn hp_bd,
    fun _ hs ↦ eval_chebyshevPosRayPoly_nonneg n hs,
    fun _ hs ↦ norm_eval_chebyshevPosRayPoly_le n hs,
    norm_eval_zero_chebyshevPosRayPoly n⟩

/-! ### 4. Quadratic Origin Bounds Without Positivity and Sharpness Witness -/

/-- **General Bernstein-type origin inequality without positivity**: for every $n \in \mathbb{N}$
and every polynomial $p \in \mathbb{C}[X]$ satisfying $\|p(s)\| \le s^{-1}(1 + s)^n$ for all
$s > 0$, one has $\|p(0)\| \le 2 n^2 - n$. -/
theorem norm_eval_zero_le_two_mul_sq_sub_of_bound {n : ℕ} {p : ℂ[X]}
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    ‖p.eval 0‖ ≤ 2 * (n : ℝ) ^ 2 - (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : p = 0 := eq_zero_of_norm_eval_le_inv fun s hs ↦ by simpa using hp_bound s hs
    simp [hp0]
  · let g : ℂ[X] := cayleyAuxPoly n p
    have hp0_eq : p.eval 0 = -2 * g.derivative.derivative.eval 1 :=
      eval_zero_eq_neg_two_mul_secondDeriv_cayleyAuxPoly hn p
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    by_cases hg0 : g = 0
    · rw [hp0_eq, hg0]
      simp only [derivative_zero, eval_zero, mul_zero, norm_zero]
      nlinarith
    · have hg_deg : ∀ j > 2 * n, g.coeff j = 0 :=
        fun _ hj ↦ coeff_cayleyAuxPoly_eq_zero_of_gt n p hj
      obtain ⟨q, hq_deg, hq_free, _, hq_sup, _, hq'1, hq''1⟩ :=
        exists_diskFree_preserve_circle_and_secondDeriv_one hg_deg
          (eval_one_cayleyAuxPoly n p)
          (eval_one_derivative_cayleyAuxPoly n p)
      have hg_sup : g.circleSupNorm ≤ 1 := circleSupNorm_cayleyAuxPoly_le_one hp_bound
      have hq'_sup : q.derivative.circleSupNorm ≤ (n : ℝ) := by
        calc
          q.derivative.circleSupNorm
            ≤ ((2 * n : ℕ) : ℝ) / 2 * q.circleSupNorm :=
              circleSupNorm_derivative_le_half_of_eval_ne_zero_ball hq_deg (hq_free hg0)
          _ = (n : ℝ) * g.circleSupNorm := by rw [hq_sup]; push_cast; ring
          _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hg_sup (Nat.cast_nonneg n)
          _ = (n : ℝ) := mul_one _
      have hq'_deg : ∀ k > 2 * n - 1, q.derivative.coeff k = 0 := fun k hk ↦ by
        rw [coeff_derivative, hq_deg (k + 1) (by omega), zero_mul]
      have hpolar :=
        two_mul_norm_eval_derivative_one_le_of_eval_one_eq_zero hq'_deg hq'1
      have h2n1_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hp0_norm : ‖p.eval 0‖ = 2 * ‖q.derivative.derivative.eval 1‖ := by
        rw [hp0_eq, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num, ← hq''1]
      rw [hp0_norm]
      calc
        2 * ‖q.derivative.derivative.eval 1‖
          ≤ ((2 * n - 1 : ℕ) : ℝ) * q.derivative.circleSupNorm := hpolar
        _ ≤ (2 * (n : ℝ) - 1) * (n : ℝ) := by
            rw [h2n1_cast]
            exact mul_le_mul_of_nonneg_left hq'_sup (by linarith)
        _ = 2 * (n : ℝ) ^ 2 - (n : ℝ) := by ring

/-- Real-polynomial specialization of `Polynomial.norm_eval_zero_le_two_mul_sq_sub_of_bound`: if
$p \in \mathbb{R}[X]$ satisfies $|p(s)| \le s^{-1}(1 + s)^n$ for all $s > 0$, then
$|p(0)| \le 2 n^2 - n$. -/
theorem abs_eval_zero_le_two_mul_sq_sub_of_bound {n : ℕ} {p : ℝ[X]}
    (hp_bound : ∀ s : ℝ, 0 < s → |p.eval s| ≤ s⁻¹ * (1 + s) ^ n) :
    |p.eval 0| ≤ 2 * (n : ℝ) ^ 2 - (n : ℝ) := by
  have h := norm_eval_zero_le_two_mul_sq_sub_of_bound (n := n) (p := p.map (algebraMap ℝ ℂ))
    fun s hs ↦ by
      rw [eval_map_real_to_complex, Complex.norm_real, Real.norm_eq_abs]
      exact hp_bound s hs
  have h0 := eval_map_real_to_complex p 0
  rw [Complex.ofReal_zero] at h0
  rwa [h0, Complex.norm_real, Real.norm_eq_abs] at h

/-- Exponential-constant origin bound without positivity: if $p \in \mathbb{C}[X]$ satisfies
$\|p(s)\| \le s^{-1}(1 + s)^n$ for all $s > 0$, then $\|p(0)\| \le e^2 n^2$. -/
theorem norm_eval_zero_le_exp_sq_mul_sq_of_bound {n : ℕ} {p : ℂ[X]}
    (hp_bound : ∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ n) :
    ‖p.eval 0‖ ≤ Real.exp 1 ^ 2 * (n : ℝ) ^ 2 := by
  have hmain := norm_eval_zero_le_two_mul_sq_sub_of_bound hp_bound
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

/-- **Positivity-hypothesis sharpness witness**: at $n = 2$, the linear polynomial
$p(X) = \frac{9}{2} - X \in \mathbb{C}[X]$ satisfies $\|p(s)\| \le s^{-1}(1 + s)^2$ for all
$s > 0$ while attaining $\|p(0)\| = \frac{9}{2} > 4 = 2^2$, demonstrating that the bound
$\|p(0)\| \le n^2$ does not hold without the positive-ray nonnegativity hypothesis. -/
theorem exists_poly_bound_gt_sq_without_nonneg :
    ∃ p : ℂ[X],
      (∀ s : ℝ, 0 < s → ‖p.eval (s : ℂ)‖ ≤ s⁻¹ * (1 + s) ^ 2) ∧
      (2 : ℝ) ^ 2 < ‖p.eval 0‖ := by
  refine ⟨C (9 / 2 : ℂ) - X, fun s hs ↦ ?_, ?_⟩
  · have hev : (C (9 / 2 : ℂ) - X).eval (s : ℂ) = ((9 / 2 - s : ℝ) : ℂ) := by
      simp only [eval_sub, eval_C, eval_X]
      push_cast
      ring
    have habs : s * |9 / 2 - s| = |s * (9 / 2 - s)| := by rw [abs_mul, abs_of_pos hs]
    rw [hev, Complex.norm_real, Real.norm_eq_abs, le_inv_mul_iff₀ hs, habs, abs_le]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (s - 5 / 8)]⟩
  · simp only [eval_sub, eval_C, eval_X, sub_zero]
    norm_num

end Polynomial

end Papers.arxiv_2110_10730

end
