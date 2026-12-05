module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13352.Errata

/-!
# Geometric Counterexamples for `arXiv:2111.13352v2`

Lean 4 counterexamples and refutations under standard axioms for Kwok-Kun Kwong
(`arXiv:2111.13352v2`, *A unified approach to higher order discrete and smooth isoperimetric
inequalities*, `main.tex`):

1. **Even-`m` minus sign (Section 5, Remark 1 & Corollary 2)**: dividing the higher-order discrete
   geometric inequality by $S_{m,0} = -|S_{m,0}| < 0$ for even $2 \le m \le \lfloor k/2 \rfloor$
   yields a `+` sign before $|S_{m,0}|^{-1} \sum \dots$, whereas v2 `main.tex` prints a `-` sign.
   - In Remark 1 (`m ≤ ⌊k/2⌋`), at `k = 4, m = 2` on `DiscreteFourier.regularKgon 4 2`, the
     verbatim `-` RHS equals `0` while the LHS equals `16` (`not_remark_even_minus_sign`).
   - In Corollary 2 (`m < k / 2`), at `k = 6, m = 2` (satisfying `2 < 6 / 2`) on
     `DiscreteFourier.regularKgon 6 3`, the verbatim `-` RHS equals `-54` while the LHS equals
     `216` (`not_corDiscreteHigher_even_minus_sign`).
2. **Missing anti-aliasing condition `4 * m < k` (Section 5, Corollary 2)**: the single-mode
   equality characterization omits `4 * m < k`. Even after repairing the sign, the aliased
   equilateral octagon `octagonAlias` (`k = 8, m = 2`, satisfying v2 Corollary 2's strict
   `2 < 8 / 2` and showing sharpness at `k = 4 * m`) has zero sum and attains exact equality while
   having two nonzero Fourier modes (`not_corDiscreteHigher_even_eq_iff_k8`). The equilateral
   rhombus `rhombusFour` (`k = 4, m = 2`, on the `m ≤ ⌊k/2⌋` boundary) is also recorded
   (`not_corDiscreteHigher_even_eq_iff_k4`).
3. **Positive-orientation-only equality claim for `I₁` (Section 1, Introduction)**: the
   Introduction states the stronger inequality of Theorem 2 (`\label{thm1}`) while claiming
   equality holds iff `P` is a positively oriented regular `k`-gon. At `k = 4`, the negatively
   oriented square `DiscreteFourier.regularKgon 4 3` attains exact equality (`16 = 16`) yet is
   not a multiple of `DiscreteFourier.regularKgon 4 1` (`not_intro_I1_pos_regular_eq_iff`).
===
4. **v1-preprint scaling exponent `2l - 1` (`not_smoothThm_exp_two_l_sub_one_m2`)**: records a
   refutation of the v1-preprint exponent `(L / (2π))^{2l - 1}` (already corrected to `2l - 3` in
   v2 `main.tex` Theorem 1, Theorem 5, and Theorem 5's proof, lingering only in one informal
   prose remark after Theorem 1).
===

## Main declarations

* Erratum 5: `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_remark_even_minus_sign`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_corDiscreteHigher_even_minus_sign`.
* Erratum 6: `Papers.«arxiv-2111.13352».IsoperimetricErrata.rhombusFour`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.rhombusFour_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.rhombusFour_apply`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_corDiscreteHigher_even_eq_iff_k4`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.octagonAlias`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.octagonAlias_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.octagonAlias_apply`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_corDiscreteHigher_even_eq_iff_k8`.
* Erratum 7: `Papers.«arxiv-2111.13352».IsoperimetricErrata.scaledErratumCurve`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.scaledErratumCurve_def`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.scaledErratumCurve_apply`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.scaledErratumCurve_props`,
  `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_smoothThm_exp_two_l_sub_one_m2`.
* Erratum 8: `Papers.«arxiv-2111.13352».IsoperimetricErrata.not_intro_I1_pos_regular_eq_iff`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`):
  - Section 1 (Introduction `I₁` equality claim): `not_intro_I1_pos_regular_eq_iff`.
  - Section 5 (Remark 1 & Corollary 2): `not_remark_even_minus_sign`,
    `not_corDiscreteHigher_even_minus_sign`, `rhombusFour`,
    `not_corDiscreteHigher_even_eq_iff_k4`, `octagonAlias`,
    `not_corDiscreteHigher_even_eq_iff_k8`.
  - Section 1 / Section 6 (v1-preprint exponent `2l - 1`): `scaledErratumCurve`,
    `scaledErratumCurve_props`, `not_smoothThm_exp_two_l_sub_one_m2`.
-/

@[expose] public section

open MeasureTheory Set Complex intervalIntegral
open scoped BigOperators Real Interval ContDiff

namespace Papers.arxiv_2111_13352.IsoperimetricErrata

/-! ### Shared Discrete Helpers -/

private lemma fourierCoeff_regularKgon_nat {k n : ℕ} (hn : n < k) (μ : Fin k) :
    DiscreteFourier.fourierCoeff k (DiscreteFourier.regularKgon k n) μ =
      if n = μ.1 then 1 else 0 := by
  simpa only [Fin.ext_iff] using
    DiscreteFourier.fourierCoeff_regularKgon (by omega : 1 ≤ k) ⟨n, hn⟩ μ

private lemma cycShiftRight_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) :
    DiscreteFourier.cycShiftRight (c • z) = c • DiscreteFourier.cycShiftRight z := by
  ext j; simp only [DiscreteFourier.cycShiftRight_apply, Pi.smul_apply]

private lemma cycShiftRight_sub {k : ℕ} (z w : Fin k → ℂ) :
    DiscreteFourier.cycShiftRight (z - w) =
      DiscreteFourier.cycShiftRight z - DiscreteFourier.cycShiftRight w := by
  ext j; simp only [DiscreteFourier.cycShiftRight_apply, Pi.sub_apply]

private lemma omega_four_one : DiscreteFourier.omega 4 1 = Complex.I := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma omega_four_two : DiscreteFourier.omega 4 2 = -1 := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma omega_four_three : DiscreteFourier.omega 4 3 = -Complex.I := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      Real.pi * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

private lemma omega_six_three : DiscreteFourier.omega 6 3 = -1 := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((6 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma omega_eight_two : DiscreteFourier.omega 8 2 = Complex.I := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma omega_eight_six : DiscreteFourier.omega 8 6 = -Complex.I := by
  rw [DiscreteFourier.omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ((6 : ℕ) : ℂ) / ((8 : ℕ) : ℂ) =
      Real.pi * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

private lemma finL2Sq_regularKgon (k ν : ℕ) :
    DiscreteFourier.finL2Sq (DiscreteFourier.regularKgon k ν) = (k : ℝ) := by
  rw [DiscreteFourier.finL2Sq_apply]
  have h1 : ∀ j : Fin k, ‖DiscreteFourier.regularKgon k ν j‖ ^ 2 = 1 := fun j ↦ by
    rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.norm_omega, one_pow]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma four_sin_sq_pi_div_four_complex :
    (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) = (2 : ℂ) := by
  exact_mod_cast (by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num :
    (4 * Real.sin (Real.pi / 4) ^ 2 : ℝ) = 2)

private lemma four_sin_sq_pi_div_six_complex :
    (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) = (1 : ℂ) := by
  exact_mod_cast (by rw [Real.sin_pi_div_six]; norm_num :
    (4 * Real.sin (Real.pi / 6) ^ 2 : ℝ) = 1)

private lemma two_I_sin_pi_div_four_exp :
    2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) =
      Complex.I - 1 := by
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hexp, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc 2 * Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 : ℂ) ^ 2 / 2) * (Complex.I + Complex.I ^ 2) := by push_cast; ring
    _ = (2 / 2) * (Complex.I + -1) := by rw [hsq, Complex.I_sq]
    _ = Complex.I - 1 := by ring

private lemma two_I_sin_pi_div_six_exp :
    2 * Complex.I * Real.sin (Real.pi / 6) * Complex.exp (Complex.I * Real.pi / 6) =
      -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) / 6) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  rw [hexp, Real.sin_pi_div_six]
  push_cast
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

private lemma coeffS_four_two_vals :
    DiscreteFourier.coeffS 4 2 0 = -2 ∧ DiscreteFourier.coeffS 4 2 1 = 1 := by
  have h0 : DiscreteFourier.coeffS 4 2 0 = -2 := by
    rw [DiscreteFourier.coeffS_zero_eq_prod (by decide : 1 ≤ 2)]
    simp only [Nat.reduceSub, pow_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_ofNat]
    rw [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_four,
      Real.sin_pi_div_two, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : DiscreteFourier.coeffS 4 2 1 = 1 := by
    have hs := DiscreteFourier.coeffS_succ_succ (k := 4) (m := 1) le_rfl 0
    have hs10 : DiscreteFourier.coeffS 4 1 0 = 1 := by
      rw [DiscreteFourier.coeffS_zero_eq_prod le_rfl]; simp
    rw [hs, hs10, DiscreteFourier.coeffS_eq_zero_of_le le_rfl le_rfl]; ring
  exact ⟨h0, h1⟩

private lemma coeffS_six_two_vals :
    DiscreteFourier.coeffS 6 2 0 = -2 ∧ DiscreteFourier.coeffS 6 2 1 = 1 := by
  have h0 : DiscreteFourier.coeffS 6 2 0 = -2 := by
    rw [DiscreteFourier.coeffS_zero_eq_prod (by decide : 1 ≤ 2)]
    simp only [Nat.reduceSub, pow_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_ofNat]
    rw [show (2 : ℝ) * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_six,
      Real.sin_pi_div_three, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : DiscreteFourier.coeffS 6 2 1 = 1 := by
    have hs := DiscreteFourier.coeffS_succ_succ (k := 6) (m := 1) le_rfl 0
    have hs10 : DiscreteFourier.coeffS 6 1 0 = 1 := by
      rw [DiscreteFourier.coeffS_zero_eq_prod le_rfl]; simp
    rw [hs, hs10, DiscreteFourier.coeffS_eq_zero_of_le le_rfl le_rfl]; ring
  exact ⟨h0, h1⟩

private lemma polygonal_wirtinger_aux {k : ℕ} (z : Fin k → ℂ) :
    DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) -
        4 * Real.sin (Real.pi / k) ^ 2 * DiscreteFourier.finL2Sq z =
      2 * Real.cos (Real.pi / k) ^ 2 *
          (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) -
            4 * Real.tan (Real.pi / k) *
              (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) -
        DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
          (2 * Complex.I * Real.sin (Real.pi / k) *
            Complex.exp (Complex.I * Real.pi / k)) • z) := by
  set α : ℝ := Real.pi / k
  set μ : ℂ := 2 * Complex.I * Real.sin α * Complex.exp (Complex.I * α)
  have hμ_eq : 2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k) =
      μ := by dsimp only [μ, α]; congr 2; push_cast; ring
  have hre_inner : (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re =
      -(1 / 2 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    have hcast : ((2 * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re : ℝ) : ℂ) =
        -(DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) : ℂ) := by
      rw [DiscreteFourier.finL2Sq_eq_finInner]
      have h2re : ((2 * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re : ℝ) : ℂ) =
          DiscreteFourier.finInner z (DiscreteFourier.cycDiff z) +
            DiscreteFourier.finInner (DiscreteFourier.cycDiff z) z := by
        rw [← DiscreteFourier.finInner_conj_symm z (DiscreteFourier.cycDiff z), Complex.star_def,
          Complex.add_conj]
      rw [h2re, DiscreteFourier.finInner_apply, DiscreteFourier.finInner_apply,
        DiscreteFourier.finInner_apply, ← Finset.sum_add_distrib]
      have hrot : ∑ j : Fin k, z (finRotate k j) * star (z (finRotate k j)) =
          ∑ j : Fin k, z j * star (z j) := Fintype.sum_equiv (finRotate k) _ _ fun _ ↦ rfl
      have hexp : ∑ j : Fin k, DiscreteFourier.cycDiff z j * star (DiscreteFourier.cycDiff z j) =
          (∑ j : Fin k, z (finRotate k j) * star (z (finRotate k j))) +
            (∑ j : Fin k, z j * star (z j)) -
            ∑ j : Fin k, (z (finRotate k j) * star (z j) + z j * star (z (finRotate k j))) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [DiscreteFourier.cycDiff_apply, star_sub]; ring
      have hsum : ∑ j : Fin k, (z j * star (DiscreteFourier.cycDiff z j) +
            DiscreteFourier.cycDiff z j * star (z j)) =
          (∑ j : Fin k, (z (finRotate k j) * star (z j) + z j * star (z (finRotate k j)))) -
            ((∑ j : Fin k, z j * star (z j)) + ∑ j : Fin k, z j * star (z j)) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [DiscreteFourier.cycDiff_apply, star_sub]; ring
      rw [hexp, hrot, hsum]; ring
    have hreal : 2 * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re =
        -DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) := by exact_mod_cast hcast
    linarith
  have hnorm_μ : ‖μ‖ ^ 2 = 4 * Real.sin α ^ 2 := by
    dsimp only [μ]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (α : ℂ) = ((α : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs]; ring
  have hexp_norm : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z - μ • z) =
      DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) +
        4 * Real.sin α ^ 2 * DiscreteFourier.finL2Sq z -
        2 * (DiscreteFourier.finInner (DiscreteFourier.cycDiff z) (μ • z)).re := by
    rw [sub_eq_add_neg, ← neg_smul, DiscreteFourier.finL2Sq_add, DiscreteFourier.finL2Sq_smul,
      norm_neg, hnorm_μ, DiscreteFourier.finInner_smul_right, star_neg, neg_mul, Complex.neg_re,
      ← DiscreteFourier.finInner_smul_right]; ring
  have hcross : (DiscreteFourier.finInner (DiscreteFourier.cycDiff z) (μ • z)).re =
      -2 * Real.sin α *
        (Complex.exp (Complex.I * α) *
          DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im := by
    have hconj : (DiscreteFourier.finInner (DiscreteFourier.cycDiff z) (μ • z)).re =
        (μ * DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re := by
      rw [DiscreteFourier.finInner_smul_right,
        ← DiscreteFourier.finInner_conj_symm z (DiscreteFourier.cycDiff z), ← star_mul,
        Complex.star_def, Complex.conj_re, mul_comm]
    rw [hconj]; dsimp only [μ]
    rw [show (2 : ℂ) * Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * α) *
          DiscreteFourier.finInner z (DiscreteFourier.cycDiff z) =
        ((2 * Real.sin α : ℝ) : ℂ) *
          (Complex.I * (Complex.exp (Complex.I * α) *
            DiscreteFourier.finInner z (DiscreteFourier.cycDiff z))) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have him_exp : (Complex.exp (Complex.I * α) *
        DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im =
      Real.sin α * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).re +
        Real.cos α * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im := by
    rw [show Complex.I * (α : ℂ) = ((α : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  have hcos_tan : Real.cos α ^ 2 * Real.tan α = Real.sin α * Real.cos α := by
    by_cases hc : Real.cos α = 0
    · simp [hc]
    · rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
  rw [hμ_eq, hexp_norm, hcross, him_exp, hre_inner]
  linear_combination -2 * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) *
      Real.sin_sq_add_cos_sq α -
    4 * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im * hcos_tan

/-! ### Erratum 5: Wrong `-` Sign in the Even-`m` Remark and Even-`m` Corollary -/

private lemma erratum5_eval :
    let z := DiscreteFourier.regularKgon 4 2
    (∑ j : Fin 4, z j = 0) ∧
      DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) = 16 ∧
      (∑ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖) = 8 ∧
      (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 0 ∧
      DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
        (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) • z) = 8 ∧
      DiscreteFourier.finL2Sq (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
        (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • z) = 16 := by
  intro z
  have hz : z = DiscreteFourier.regularKgon 4 2 := rfl
  have hsum : ∑ j : Fin 4, z j = 0 := by
    rw [DiscreteFourier.sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 4), hz,
      fourierCoeff_regularKgon_nat (by decide)]; norm_num
  have hcyc : DiscreteFourier.cycDiff z = (-2 : ℂ) • z := by
    rw [hz, DiscreteFourier.cycDiff_regularKgon, omega_four_two]; norm_num
  have hzl2 : DiscreteFourier.finL2Sq z = 4 := by rw [hz, finL2Sq_regularKgon]; norm_num
  have hS : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) = 16 := by
    rw [hcyc, DiscreteFourier.finL2Sq_smul, hzl2]; norm_num
  have hL : ∑ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖ = 8 := by
    have hpt : ∀ j : Fin 4, ‖DiscreteFourier.cycDiff z j‖ = 2 := fun j ↦ by
      rw [hcyc, Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_ofNat, hz,
        DiscreteFourier.regularKgon_apply, DiscreteFourier.norm_omega, mul_one]
    simp_rw [hpt]; norm_num
  have hF : (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 0 := by
    have hzz : DiscreteFourier.finInner z z = 4 := by
      rw [← DiscreteFourier.finL2Sq_eq_finInner, hzl2]; norm_num
    rw [hcyc, DiscreteFourier.finInner_smul_right, hzz]; simp
  have hE : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
      (2 * Complex.I * Real.sin (Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4)) • z) = 8 := by
    have hn : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    rw [hcyc, two_I_sin_pi_div_four_exp, ← sub_smul,
      show (-2 : ℂ) - (Complex.I - 1) = -1 - Complex.I by ring,
      DiscreteFourier.finL2Sq_smul, hzl2, hn]; norm_num
  have hK : DiscreteFourier.finL2Sq
      (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
        (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • z) = 16 := by
    have hiter : DiscreteFourier.iterCycDiff 2 z = (4 : ℂ) • z := by
      rw [hz, DiscreteFourier.iterCycDiff_regularKgon, omega_four_two]; norm_num
    have hsh : DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) = (-4 : ℂ) • z := by
      rw [hiter, cycShiftRight_smul, hz, DiscreteFourier.cycShiftRight_regularKgon, omega_four_two,
        smul_smul]; norm_num
    rw [hsh, four_sin_sq_pi_div_four_complex, ← add_smul, show (-4 : ℂ) + 2 = -2 by ring,
      DiscreteFourier.finL2Sq_smul, hzl2]; norm_num
  exact ⟨hsum, hS, hL, hF, hE, hK⟩

/-- Refutation of the verbatim `-` sign in the even-`m` squared-side-sum upper bound:
at `k = 4, m = 2` on `regularKgon 4 2`, the verbatim `-` RHS (`0`) is strictly less than the LHS
(`16`). -/
theorem not_remark_even_minus_sign :
    let z := DiscreteFourier.regularKgon 4 2
    Even (2 : ℕ) ∧ 2 ≤ 4 / 2 ∧ ∑ j : Fin 4, z j = 0 ∧
      DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
          (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) • z) -
        |DiscreteFourier.coeffS 4 2 0|⁻¹ *
          (∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 4 2 (l + 1) *
            DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff l
              (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
                (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • z))) <
      2 * Real.cos (Real.pi / 4) ^ 2 *
        (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) -
          4 * Real.tan (Real.pi / 4) *
            (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) := by
  intro z
  obtain ⟨hsum, hS, _, hF, hE, hK⟩ := erratum5_eval
  obtain ⟨hs0, hs1⟩ := coeffS_four_two_vals
  refine ⟨⟨1, rfl⟩, by decide, hsum, ?_⟩
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add,
    DiscreteFourier.iterCycDiff_zero, hs0, hs1, hS, hF, hE, hK,
    Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Refutation of the verbatim `-` sign in the even-`m` polygonal perimeter upper bound
(Corollary 2,
which requires `m < k / 2`): at `k = 6, m = 2` (satisfying `2 < 6 / 2`) on `regularKgon 6 3`, the
verbatim `-` RHS (`-54`) is strictly less than the LHS (`216`). -/
theorem not_corDiscreteHigher_even_minus_sign :
    let z := DiscreteFourier.regularKgon 6 3
    Even (2 : ℕ) ∧ 2 < 6 / 2 ∧ ∑ j : Fin 6, z j = 0 ∧
      (6 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
          (2 * Complex.I * Real.sin (Real.pi / 6) * Complex.exp (Complex.I * Real.pi / 6)) • z) -
        (6 : ℝ) * |DiscreteFourier.coeffS 6 2 0|⁻¹ *
          (∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 6 2 (l + 1) *
            DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff l
              (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
                (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • z))) <
      2 * Real.cos (Real.pi / 6) ^ 2 *
        ((∑ j : Fin 6, ‖DiscreteFourier.cycDiff z j‖) ^ 2 -
          4 * (6 : ℝ) * Real.tan (Real.pi / 6) *
            (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) := by
  intro z
  have hz : z = DiscreteFourier.regularKgon 6 3 := rfl
  have hsum : ∑ j : Fin 6, z j = 0 := by
    rw [DiscreteFourier.sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 6), hz,
      fourierCoeff_regularKgon_nat (by decide)]
    norm_num
  have hcyc : DiscreteFourier.cycDiff z = (-2 : ℂ) • z := by
    rw [hz, DiscreteFourier.cycDiff_regularKgon, omega_six_three]
    norm_num
  have hzl2 : DiscreteFourier.finL2Sq z = 6 := by
    rw [hz, finL2Sq_regularKgon]
    norm_num
  have hL : ∑ j : Fin 6, ‖DiscreteFourier.cycDiff z j‖ = 12 := by
    have hpt : ∀ j : Fin 6, ‖DiscreteFourier.cycDiff z j‖ = 2 := fun j ↦ by
      rw [hcyc, Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_ofNat, hz,
        DiscreteFourier.regularKgon_apply, DiscreteFourier.norm_omega, mul_one]
    simp_rw [hpt]
    norm_num
  have hF : (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 0 := by
    have hzz : DiscreteFourier.finInner z z = 6 := by
      rw [← DiscreteFourier.finL2Sq_eq_finInner, hzl2]
      norm_num
    rw [hcyc, DiscreteFourier.finInner_smul_right, hzz]
    simp
  have hE : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
      (2 * Complex.I * Real.sin (Real.pi / 6) *
        Complex.exp (Complex.I * Real.pi / 6)) • z) = 18 := by
    have hn : ‖(-(3 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 3 := by
      rw [show -(3 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I =
        ((-(3 / 2 : ℝ) : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.sq_norm, Complex.normSq_add_mul_I]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hcyc, two_I_sin_pi_div_six_exp, ← sub_smul,
      show (-2 : ℂ) - (-(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
        -(3 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I by ring,
      DiscreteFourier.finL2Sq_smul, hzl2, hn]
    norm_num
  have hK : DiscreteFourier.finL2Sq
      (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) +
        (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • z) = 54 := by
    have hiter : DiscreteFourier.iterCycDiff 2 z = (4 : ℂ) • z := by
      rw [hz, DiscreteFourier.iterCycDiff_regularKgon, omega_six_three]
      norm_num
    have hsh : DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 z) = (-4 : ℂ) • z := by
      rw [hiter, cycShiftRight_smul, hz, DiscreteFourier.cycShiftRight_regularKgon, omega_six_three,
        smul_smul]
      norm_num
    rw [hsh, four_sin_sq_pi_div_six_complex, ← add_smul, show (-4 : ℂ) + 1 = -3 by ring,
      DiscreteFourier.finL2Sq_smul, hzl2]
    norm_num
  obtain ⟨hs0, hs1⟩ := coeffS_six_two_vals
  refine ⟨⟨1, rfl⟩, by decide, hsum, ?_⟩
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add,
    DiscreteFourier.iterCycDiff_zero, hs0, hs1, hL, hF, hE, hK,
    Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Erratum 6: Missing Anti-Aliasing Condition `4 * m < k` in Even-`m` Rigidity -/

/-- Equilateral rhombus `(1, 2i, -1, -2i)` in `Fin 4 → ℂ` given by
`(3 / 2) • R₁ - (1 / 2) • R₃`. -/
noncomputable def rhombusFour : Fin 4 → ℂ :=
  (3 / 2 : ℂ) • DiscreteFourier.regularKgon 4 1 - (1 / 2 : ℂ) • DiscreteFourier.regularKgon 4 3

/-- Definitional unfolding of `IsoperimetricErrata.rhombusFour`. -/
theorem rhombusFour_def :
    rhombusFour =
      (3 / 2 : ℂ) • DiscreteFourier.regularKgon 4 1 -
        (1 / 2 : ℂ) • DiscreteFourier.regularKgon 4 3 := rfl

@[simp, grind =]
theorem rhombusFour_apply (j : Fin 4) :
    rhombusFour j =
      (3 / 2 : ℂ) * DiscreteFourier.omega 4 (1 * j.1) -
        (1 / 2 : ℂ) * DiscreteFourier.omega 4 (3 * j.1) := rfl

/-- Refutation of the single-mode equality characterization in the even-`m` polygonal perimeter
inequality without `4 * m < k` (at `k = 4, m = 2`): `rhombusFour` has zero sum and attains exact
equality in
the sign-repaired inequality (`16 = 16`), yet is not a single mode `ζ • R_ν`. -/
theorem not_corDiscreteHigher_even_eq_iff_k4 :
    Even (2 : ℕ) ∧ 2 ≤ 4 / 2 ∧ ∑ j : Fin 4, rhombusFour j = 0 ∧
      2 * Real.cos (Real.pi / 4) ^ 2 *
          ((∑ j : Fin 4, ‖DiscreteFourier.cycDiff rhombusFour j‖) ^ 2 -
            4 * (4 : ℝ) * Real.tan (Real.pi / 4) *
              (-(1 / 2 : ℝ) *
                (DiscreteFourier.finInner rhombusFour
                  (DiscreteFourier.cycDiff rhombusFour)).im)) =
        (4 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff rhombusFour -
            (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) •
              rhombusFour) +
          (4 : ℝ) * |DiscreteFourier.coeffS 4 2 0|⁻¹ *
            (∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 4 2 (l + 1) *
              DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff l
                (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 rhombusFour) +
                  (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • rhombusFour))) ∧
      ¬ (∃ (ν : Fin 4) (ζ : ℂ), rhombusFour = ζ • DiscreteFourier.regularKgon 4 ν) := by
  have hr_sum : ∑ j : Fin 4, rhombusFour j = 0 := by
    rw [DiscreteFourier.sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 4), rhombusFour_def,
      sub_eq_add_neg, ← neg_smul, DiscreteFourier.fourierCoeff_add,
      DiscreteFourier.fourierCoeff_smul, DiscreteFourier.fourierCoeff_smul,
      fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide)]
    norm_num
  have hval : ∀ j : Fin 4,
      DiscreteFourier.regularKgon 4 1 j = Complex.I ^ j.1 ∧
        DiscreteFourier.regularKgon 4 3 j = (-Complex.I) ^ j.1 := fun j ↦
    ⟨by rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.omega_mul, omega_four_one],
     by rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.omega_mul, omega_four_three]⟩
  have hcyc : DiscreteFourier.cycDiff rhombusFour =
      ((3 / 2 : ℂ) * (Complex.I - 1)) • DiscreteFourier.regularKgon 4 1 -
        ((1 / 2 : ℂ) * (-Complex.I - 1)) • DiscreteFourier.regularKgon 4 3 := by
    rw [rhombusFour_def, sub_eq_add_neg, ← neg_smul, DiscreteFourier.cycDiff_add,
      DiscreteFourier.cycDiff_smul, DiscreteFourier.cycDiff_smul,
      DiscreteFourier.cycDiff_regularKgon, DiscreteFourier.cycDiff_regularKgon,
      omega_four_one, omega_four_three, smul_smul, smul_smul]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcd : ∀ j : Fin 4, ‖DiscreteFourier.cycDiff rhombusFour j‖ = Real.sqrt 5 := fun j ↦ by
    rw [hcyc, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      (hval j).1, (hval j).2]
    refine ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr ?_).symm
    rw [Complex.sq_norm]
    fin_cases j <;> simp [pow_succ, Complex.normSq_apply] <;> norm_num
  have hLsq : (∑ j : Fin 4, ‖DiscreteFourier.cycDiff rhombusFour j‖) ^ 2 = 80 := by
    have hL : ∑ j : Fin 4, ‖DiscreteFourier.cycDiff rhombusFour j‖ = 4 * Real.sqrt 5 := by
      simp_rw [hcd]; norm_num
    rw [hL, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hF :
      (DiscreteFourier.finInner rhombusFour (DiscreteFourier.cycDiff rhombusFour)).im = -8 := by
    rw [DiscreteFourier.finInner_apply, hcyc, rhombusFour_def, Fin.sum_univ_four]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (hval _).1, (hval _).2]
    simp [pow_succ]; norm_num
  have hE : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff rhombusFour -
      (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) •
        rhombusFour) = 4 := by
    have hdiff : DiscreteFourier.cycDiff rhombusFour -
        (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) •
          rhombusFour = Complex.I • DiscreteFourier.regularKgon 4 3 := by
      rw [two_I_sin_pi_div_four_exp, hcyc, rhombusFour_def]
      ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, DiscreteFourier.finL2Sq_smul, finL2Sq_regularKgon, Complex.norm_I]; norm_num
  have hK : DiscreteFourier.finL2Sq
      (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 rhombusFour) +
        (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • rhombusFour) = 0 := by
    have h2 : DiscreteFourier.iterCycDiff 2 rhombusFour =
        (-3 * Complex.I) • DiscreteFourier.regularKgon 4 1 -
          Complex.I • DiscreteFourier.regularKgon 4 3 := by
      rw [DiscreteFourier.iterCycDiff_succ, DiscreteFourier.iterCycDiff_succ,
        DiscreteFourier.iterCycDiff_zero, hcyc, sub_eq_add_neg, ← neg_smul,
        DiscreteFourier.cycDiff_add, DiscreteFourier.cycDiff_smul, DiscreteFourier.cycDiff_smul,
        DiscreteFourier.cycDiff_regularKgon, DiscreteFourier.cycDiff_regularKgon,
        omega_four_one, omega_four_three, smul_smul, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    have hzero : DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 rhombusFour) +
        (4 * Real.sin (Real.pi / 4) ^ 2 : ℂ) • rhombusFour = 0 := by
      rw [h2, cycShiftRight_sub, cycShiftRight_smul, cycShiftRight_smul,
        DiscreteFourier.cycShiftRight_regularKgon, DiscreteFourier.cycShiftRight_regularKgon,
        omega_four_one, omega_four_three, four_sin_sq_pi_div_four_complex, rhombusFour_def]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
        Complex.star_def, map_neg, Complex.conj_I, neg_neg]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hzero, DiscreteFourier.finL2Sq_eq_zero_iff]
  obtain ⟨hs0, hs1⟩ := coeffS_four_two_vals
  refine ⟨⟨1, rfl⟩, by decide, hr_sum, ?_, ?_⟩
  · rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add,
      DiscreteFourier.iterCycDiff_zero, hLsq, hF, hE, hK, hs0, hs1,
      Real.cos_pi_div_four, Real.tan_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rintro ⟨ν, ζ, hz⟩
    have hf1 : DiscreteFourier.fourierCoeff 4 rhombusFour (1 : Fin 4) = 3 / 2 := by
      rw [rhombusFour_def, sub_eq_add_neg, ← neg_smul, DiscreteFourier.fourierCoeff_add,
        DiscreteFourier.fourierCoeff_smul, DiscreteFourier.fourierCoeff_smul,
        fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide)]
      norm_num
    have hf3 : DiscreteFourier.fourierCoeff 4 rhombusFour (3 : Fin 4) = -(1 / 2 : ℂ) := by
      rw [rhombusFour_def, sub_eq_add_neg, ← neg_smul, DiscreteFourier.fourierCoeff_add,
        DiscreteFourier.fourierCoeff_smul, DiscreteFourier.fourierCoeff_smul,
        fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide)]
      norm_num
    by_cases hν1 : ν = (1 : Fin 4)
    · subst hν1
      have h := congrArg (fun w ↦ DiscreteFourier.fourierCoeff 4 w (3 : Fin 4)) hz
      rw [hf3, DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide)] at h
      norm_num at h
    · have h := congrArg (fun w ↦ DiscreteFourier.fourierCoeff 4 w (1 : Fin 4)) hz
      rw [hf1, DiscreteFourier.fourierCoeff_smul,
        DiscreteFourier.fourierCoeff_regularKgon (by decide : 1 ≤ 4) ν (1 : Fin 4),
        ite_eq_right hν1, mul_zero] at h
      norm_num at h

/-- Sharp anti-aliasing counterexample at `k = 8, m = 2` (`k = 4 * m`): equilateral two-mode
octagon with `cycDiff octagonAlias = R₂ + i R₆`. -/
noncomputable def octagonAlias : Fin 8 → ℂ :=
  (DiscreteFourier.omega 8 2 - 1)⁻¹ • DiscreteFourier.regularKgon 8 2 +
    (Complex.I * (DiscreteFourier.omega 8 6 - 1)⁻¹) • DiscreteFourier.regularKgon 8 6

/-- Definitional unfolding of `IsoperimetricErrata.octagonAlias`. -/
theorem octagonAlias_def :
    octagonAlias =
      (DiscreteFourier.omega 8 2 - 1)⁻¹ • DiscreteFourier.regularKgon 8 2 +
        (Complex.I * (DiscreteFourier.omega 8 6 - 1)⁻¹) • DiscreteFourier.regularKgon 8 6 := rfl

@[simp, grind =]
theorem octagonAlias_apply (j : Fin 8) :
    octagonAlias j =
      (DiscreteFourier.omega 8 2 - 1)⁻¹ * DiscreteFourier.omega 8 (2 * j.1) +
        Complex.I * (DiscreteFourier.omega 8 6 - 1)⁻¹ * DiscreteFourier.omega 8 (6 * j.1) := rfl

/-- Refutation of the single-mode equality characterization in the even-`m` polygonal perimeter
inequality at
the sharp boundary `k = 4 * m` (`k = 8, m = 2`): `octagonAlias` has zero sum, is equilateral with
side length `√2`, attains exact equality in the sign-repaired inequality, yet is not a single mode
`ζ • R_ν`. -/
theorem not_corDiscreteHigher_even_eq_iff_k8 :
    Even (2 : ℕ) ∧ 2 ≤ 8 / 2 ∧ 4 * 2 = 8 ∧ ∑ j : Fin 8, octagonAlias j = 0 ∧
      (∀ i j : Fin 8, ‖DiscreteFourier.cycDiff octagonAlias i‖ =
        ‖DiscreteFourier.cycDiff octagonAlias j‖) ∧
      2 * Real.cos (Real.pi / 8) ^ 2 *
          ((∑ j : Fin 8, ‖DiscreteFourier.cycDiff octagonAlias j‖) ^ 2 -
            4 * (8 : ℝ) * Real.tan (Real.pi / 8) *
              (-(1 / 2 : ℝ) *
                (DiscreteFourier.finInner octagonAlias
                  (DiscreteFourier.cycDiff octagonAlias)).im)) =
        (8 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias -
            (2 * Complex.I * Real.sin (Real.pi / 8) * Complex.exp (Complex.I * Real.pi / 8)) •
              octagonAlias) +
          (8 : ℝ) * |DiscreteFourier.coeffS 8 2 0|⁻¹ *
            (∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 8 2 (l + 1) *
              DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff l
                (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 octagonAlias) +
                  (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) • octagonAlias))) ∧
      ¬ (∃ (ν : Fin 8) (ζ : ℂ), octagonAlias = ζ • DiscreteFourier.regularKgon 8 ν) := by
  have hne2 : DiscreteFourier.omega 8 2 - 1 ≠ 0 := by
    rw [omega_eight_two]; intro h; have := congrArg Complex.re h; simp at this
  have hne6 : DiscreteFourier.omega 8 6 - 1 ≠ 0 := by
    rw [omega_eight_six]; intro h; have := congrArg Complex.re h; simp at this
  have hsum : ∑ j : Fin 8, octagonAlias j = 0 := by
    rw [DiscreteFourier.sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 8), octagonAlias_def,
      DiscreteFourier.fourierCoeff_add, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon_nat (by decide)]
    norm_num
  have hcyc : DiscreteFourier.cycDiff octagonAlias =
      DiscreteFourier.regularKgon 8 2 + Complex.I • DiscreteFourier.regularKgon 8 6 := by
    rw [octagonAlias_def, DiscreteFourier.cycDiff_add, DiscreteFourier.cycDiff_smul,
      DiscreteFourier.cycDiff_smul, DiscreteFourier.cycDiff_regularKgon,
      DiscreteFourier.cycDiff_regularKgon, smul_smul, smul_smul, inv_mul_cancel₀ hne2, one_smul,
      mul_assoc, inv_mul_cancel₀ hne6, mul_one]
  have hnorm_cd : ∀ j : Fin 8, ‖DiscreteFourier.cycDiff octagonAlias j‖ = Real.sqrt 2 := fun j ↦ by
    have hr2 : DiscreteFourier.regularKgon 8 2 j = Complex.I ^ j.1 := by
      rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.omega_mul, omega_eight_two]
    have hr6 : DiscreteFourier.regularKgon 8 6 j = (-Complex.I) ^ j.1 := by
      rw [DiscreteFourier.regularKgon_apply, DiscreteFourier.omega_mul, omega_eight_six]
    rw [hcyc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr2, hr6]
    refine ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr ?_).symm
    rw [Complex.sq_norm]
    fin_cases j <;> simp [pow_succ, Complex.normSq_apply] <;> norm_num
  have hequil : ∀ i j : Fin 8,
      ‖DiscreteFourier.cycDiff octagonAlias i‖ = ‖DiscreteFourier.cycDiff octagonAlias j‖ :=
    fun i j ↦ by rw [hnorm_cd i, hnorm_cd j]
  have hLsq : (∑ j : Fin 8, ‖DiscreteFourier.cycDiff octagonAlias j‖) ^ 2 =
      (8 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias) := by
    rw [DiscreteFourier.finL2Sq_apply]
    simp_rw [hnorm_cd, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hw0 : DiscreteFourier.coeffS 8 2 0 *
        (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias) -
          4 * Real.sin (Real.pi / 8) ^ 2 * DiscreteFourier.finL2Sq octagonAlias) +
      ∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 8 2 (l + 1) *
        DiscreteFourier.finL2Sq
          (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff (l + 2) octagonAlias) +
            (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) •
              DiscreteFourier.iterCycDiff l octagonAlias) = 0 := by
    have hiff := DiscreteFourier.discrete_wirtinger_S_eq_iff (k := 8) (m := 2) (by decide)
      (by decide) hsum
    simp only [Nat.cast_ofNat] at hiff; rw [hiff]
    intro ν h1 h2
    rw [octagonAlias_def, DiscreteFourier.fourierCoeff_add, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon_nat (by decide), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hs0_neg : DiscreteFourier.coeffS 8 2 0 < 0 :=
    DiscreteFourier.coeffS_zero_neg_of_even (k := 8) (m := 2) (by decide) (by decide) ⟨1, rfl⟩
  have heq : 2 * Real.cos (Real.pi / 8) ^ 2 *
        ((∑ j : Fin 8, ‖DiscreteFourier.cycDiff octagonAlias j‖) ^ 2 -
          4 * (8 : ℝ) * Real.tan (Real.pi / 8) *
            (-(1 / 2 : ℝ) *
              (DiscreteFourier.finInner octagonAlias
                (DiscreteFourier.cycDiff octagonAlias)).im)) =
      (8 : ℝ) * DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias -
          (2 * Complex.I * Real.sin (Real.pi / 8) * Complex.exp (Complex.I * Real.pi / 8)) •
            octagonAlias) +
        (8 : ℝ) * |DiscreteFourier.coeffS 8 2 0|⁻¹ *
          (∑ l ∈ Finset.range (2 - 1), DiscreteFourier.coeffS 8 2 (l + 1) *
            DiscreteFourier.finL2Sq (DiscreteFourier.iterCycDiff l
              (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 octagonAlias) +
                (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) • octagonAlias))) := by
    have hprop := polygonal_wirtinger_aux octagonAlias
    simp only [Nat.cast_ofNat] at hprop
    rw [hprop, show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add, zero_add,
      DiscreteFourier.iterCycDiff_zero] at hw0
    rw [hLsq, show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add,
      DiscreteFourier.iterCycDiff_zero, abs_of_neg hs0_neg]
    have hc0 : -(DiscreteFourier.coeffS 8 2 0) ≠ 0 := by linarith
    have hstep : 2 * Real.cos (Real.pi / 8) ^ 2 *
        (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias) -
          4 * Real.tan (Real.pi / 8) *
            (-(1 / 2 : ℝ) * (DiscreteFourier.finInner octagonAlias
              (DiscreteFourier.cycDiff octagonAlias)).im)) -
      DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff octagonAlias -
        (2 * Complex.I * Real.sin (Real.pi / 8) * Complex.exp (Complex.I * Real.pi / 8)) •
          octagonAlias) =
      (-(DiscreteFourier.coeffS 8 2 0))⁻¹ * (DiscreteFourier.coeffS 8 2 1 *
        DiscreteFourier.finL2Sq
          (DiscreteFourier.cycShiftRight (DiscreteFourier.iterCycDiff 2 octagonAlias) +
            (4 * Real.sin (Real.pi / 8) ^ 2 : ℂ) • octagonAlias)) := by
      apply mul_left_cancel₀ hc0; rw [mul_inv_cancel_left₀ hc0]; linarith
    linear_combination 8 * hstep
  refine ⟨⟨1, rfl⟩, by decide, rfl, hsum, hequil, heq, ?_⟩
  rintro ⟨ν, ζ, hz⟩
  have hf2 : DiscreteFourier.fourierCoeff 8 octagonAlias (2 : Fin 8) =
      (DiscreteFourier.omega 8 2 - 1)⁻¹ := by
    rw [octagonAlias_def, DiscreteFourier.fourierCoeff_add, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon_nat (by decide)]
    norm_num
  have hf6 : DiscreteFourier.fourierCoeff 8 octagonAlias (6 : Fin 8) =
      Complex.I * (DiscreteFourier.omega 8 6 - 1)⁻¹ := by
    rw [octagonAlias_def, DiscreteFourier.fourierCoeff_add, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon_nat (by decide)]
    norm_num
  by_cases hν2 : ν = (2 : Fin 8)
  · subst hν2
    have h := congrArg (fun w ↦ DiscreteFourier.fourierCoeff 8 w (6 : Fin 8)) hz
    rw [hf6, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_regularKgon (by decide : 1 ≤ 8) (2 : Fin 8) (6 : Fin 8),
      ite_eq_right (by decide : (2 : Fin 8) ≠ 6), mul_zero] at h
    exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hne6) h
  · have h := congrArg (fun w ↦ DiscreteFourier.fourierCoeff 8 w (2 : Fin 8)) hz
    rw [hf2, DiscreteFourier.fourierCoeff_smul,
      DiscreteFourier.fourierCoeff_regularKgon (by decide : 1 ≤ 8) ν (2 : Fin 8),
      ite_eq_right hν2, mul_zero] at h
    exact inv_ne_zero hne2 h

/-! ### Erratum 7: Dimensional Scaling Exponent `2 * l - 1` in Smooth Isoperimetric Theorem -/

/-- Rescaled unit-speed version $z_\lambda(s) = \lambda z_0(s / \lambda)$ of `erratumCurve`
of length $2\pi\lambda$. -/
noncomputable def scaledErratumCurve (lam : ℝ) (s : ℝ) : ℂ :=
  (lam : ℂ) * erratumCurve (s / lam)

/-- Definitional unfolding of `IsoperimetricErrata.scaledErratumCurve`. -/
theorem scaledErratumCurve_def (lam : ℝ) :
    scaledErratumCurve lam = fun s : ℝ ↦ (lam : ℂ) * erratumCurve (s / lam) := rfl

@[simp, grind =]
theorem scaledErratumCurve_apply (lam s : ℝ) :
    scaledErratumCurve lam s = (lam : ℂ) * erratumCurve (s / lam) := rfl

private lemma deriv_scaledErratumCurve {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    deriv (scaledErratumCurve lam) s = deriv erratumCurve (s / lam) := by
  have hd_z0 : DifferentiableAt ℝ erratumCurve (s / lam) :=
    (erratumCurve_props.1.differentiable (by simp)) (s / lam)
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / lam) lam⁻¹ s := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' s).mul_const lam⁻¹
  have hcomp : HasDerivAt (erratumCurve ∘ fun u : ℝ ↦ u / lam)
      (lam⁻¹ • deriv erratumCurve (s / lam)) s := (hd_z0.hasDerivAt).scomp s hdiv
  have hmul : HasDerivAt (scaledErratumCurve lam)
      ((lam : ℂ) * (lam⁻¹ • deriv erratumCurve (s / lam))) s :=
    hcomp.const_mul (lam : ℂ)
  rw [hmul.deriv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam.ne'), one_mul]

private lemma iteratedDeriv_two_scaledErratumCurve {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    iteratedDeriv 2 (scaledErratumCurve lam) s =
      ((lam : ℂ)⁻¹) * iteratedDeriv 2 erratumCurve (s / lam) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (scaledErratumCurve lam) = fun u : ℝ ↦ deriv erratumCurve (u / lam) from
      funext fun u ↦ deriv_scaledErratumCurve hlam u]
  have hd1 : DifferentiableAt ℝ (deriv erratumCurve) (s / lam) :=
    ((contDiff_infty_iff_deriv.mp erratumCurve_props.1).2.differentiable (by simp)) (s / lam)
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / lam) lam⁻¹ s := by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' s).mul_const lam⁻¹
  have hcomp : HasDerivAt ((deriv erratumCurve) ∘ fun u : ℝ ↦ u / lam)
      (lam⁻¹ • deriv (deriv erratumCurve) (s / lam)) s := (hd1.hasDerivAt).scomp s hdiv
  have hd_eq : deriv (fun u : ℝ ↦ deriv erratumCurve (u / lam)) s =
      lam⁻¹ • deriv (deriv erratumCurve) (s / lam) := hcomp.deriv
  rw [hd_eq, Complex.real_smul, Complex.ofReal_inv]

/-- For every `0 < lam`, `scaledErratumCurve lam` is smooth ($C^\infty$), `(2 * π * lam)`-periodic,
injective on `[0, 2 * π * lam)`, unit-speed, zero-mean on `[0, 2 * π * lam]`, and encloses positive
signed area `lam ^ 2 * TauCeti.signedArea erratumCurve 0 (2 * π)`. -/
theorem scaledErratumCurve_props {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ ∞ (scaledErratumCurve lam) ∧
      Function.Periodic (scaledErratumCurve lam) (2 * Real.pi * lam) ∧
      Set.InjOn (scaledErratumCurve lam) (Set.Ico 0 (2 * Real.pi * lam)) ∧
      (∀ s, ‖deriv (scaledErratumCurve lam) s‖ = 1) ∧
      (∫ s in (0 : ℝ)..(2 * Real.pi * lam), scaledErratumCurve lam s) = 0 ∧
      TauCeti.signedArea (scaledErratumCurve lam) 0 (2 * Real.pi * lam) =
        lam ^ 2 * TauCeti.signedArea erratumCurve 0 (2 * Real.pi) ∧
      0 < TauCeti.signedArea (scaledErratumCurve lam) 0 (2 * Real.pi * lam) := by
  have hp := erratumCurve_props
  have hcd : ContDiff ℝ ∞ (scaledErratumCurve lam) := by
    rw [scaledErratumCurve_def]; exact contDiff_const.mul (hp.1.comp (contDiff_id.div_const lam))
  have hper : Function.Periodic (scaledErratumCurve lam) (2 * Real.pi * lam) := fun s ↦ by
    simp only [scaledErratumCurve_apply]
    rw [show (s + 2 * Real.pi * lam) / lam = s / lam + 2 * Real.pi by field_simp [hlam.ne'], hp.2.1]
  have hinj : Set.InjOn (scaledErratumCurve lam) (Set.Ico 0 (2 * Real.pi * lam)) := by
    intro a ha b hb heq
    simp only [scaledErratumCurve_apply] at heq
    have heq' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam.ne') heq
    have hdiv := hp.2.2.1 ⟨div_nonneg ha.1 hlam.le, (div_lt_iff₀ hlam).mpr ha.2⟩
      ⟨div_nonneg hb.1 hlam.le, (div_lt_iff₀ hlam).mpr hb.2⟩ heq'
    exact (div_left_inj₀ hlam.ne').mp hdiv
  have hunit : ∀ s, ‖deriv (scaledErratumCurve lam) s‖ = 1 := fun s ↦ by
    rw [deriv_scaledErratumCurve hlam s, hp.2.2.2.1]
  have hmean : (∫ s in (0 : ℝ)..(2 * Real.pi * lam), scaledErratumCurve lam s) = 0 := by
    simp_rw [scaledErratumCurve_apply]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f := erratumCurve) hlam.ne',
      zero_div, mul_div_cancel_right₀ _ hlam.ne', hp.2.2.2.2, smul_zero, mul_zero]
  have harea : TauCeti.signedArea (scaledErratumCurve lam) 0 (2 * Real.pi * lam) =
      lam ^ 2 * TauCeti.signedArea erratumCurve 0 (2 * Real.pi) := by
    rw [TauCeti.signedArea_def, TauCeti.signedArea_def]
    have hpt : ∀ s : ℝ,
        (scaledErratumCurve lam s).re * (deriv (scaledErratumCurve lam) s).im -
          (scaledErratumCurve lam s).im * (deriv (scaledErratumCurve lam) s).re =
        lam * ((erratumCurve (s / lam)).re * (deriv erratumCurve (s / lam)).im -
          (erratumCurve (s / lam)).im * (deriv erratumCurve (s / lam)).re) := fun s ↦ by
      rw [scaledErratumCurve_apply, deriv_scaledErratumCurve hlam s, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div
        (f := fun t ↦ (erratumCurve t).re * (deriv erratumCurve t).im -
          (erratumCurve t).im * (deriv erratumCurve t).re) hlam.ne',
      zero_div, mul_div_cancel_right₀ _ hlam.ne', smul_eq_mul]; ring
  exact ⟨hcd, hper, hinj, hunit, hmean, harea,
    by rw [harea]; exact mul_pos (sq_pos_of_pos hlam) erratumCurve_signedArea_pos⟩

private lemma smoothWirePolyS_two_coeff_zero : (smoothWirePolyS 2).coeff 0 = 1 := by
  have hp2 : smoothWirePolyP 2 = Polynomial.X - Polynomial.C 4 := by
    rw [smoothWirePolyP_def, Finset.Icc_self, Finset.prod_singleton]; norm_num
  have hev : (smoothWirePolyP 2).eval 1 = -3 := by rw [hp2]; simp; norm_num
  have hsub : smoothWirePolyP 2 - Polynomial.C ((smoothWirePolyP 2).eval 1) =
      Polynomial.X - Polynomial.C 1 := by
    rw [hev, hp2]; simp only [Polynomial.C_neg, Polynomial.C_ofNat, Polynomial.C_1]; ring
  have hdiv : (Polynomial.X - Polynomial.C (1 : ℝ)) /ₘ (Polynomial.X - Polynomial.C 1) = 1 :=
    (Polynomial.div_modByMonic_unique 1 0 (Polynomial.monic_X_sub_C 1)
      ⟨by simp, by
        rw [Polynomial.degree_zero, Polynomial.degree_X_sub_C]; exact WithBot.bot_lt_coe 1⟩).1
  rw [smoothWirePolyS_def, hsub, hdiv]; simp

/-- Refutation of the dimensional scaling exponent `2 * l - 1` in the smooth higher-order
isoperimetric inequality: at `m = 2`, there exists `0 < lam` such that
`smoothThmRHS 2 (2 * π * lam) (lam^2 * F₀) (scaledErratumCurve lam) < 0`. -/
theorem not_smoothThm_exp_two_l_sub_one_m2 :
    ∃ lam : ℝ, 0 < lam ∧
      smoothThmRHS 2 (2 * Real.pi * lam)
        (lam ^ 2 * TauCeti.signedArea erratumCurve 0 (2 * Real.pi))
        (scaledErratumCurve lam) < 0 := by
  set F₀ : ℝ := TauCeti.signedArea erratumCurve 0 (2 * Real.pi)
  set W : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), (‖deriv erratumCurve t‖ ^ 2 - ‖erratumCurve t‖ ^ 2)
  set C : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve t + iteratedDeriv 2 erratumCurve t‖ ^ 2
  have hW_pos : 0 < W := erratumCurve_wirtinger_pos
  have hC_nn : 0 ≤ C :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  set lam : ℝ := Real.sqrt (W / (C + 1))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hW_pos (by linarith))
  have hlam_sq : lam ^ 2 = W / (C + 1) := Real.sq_sqrt (div_nonneg hW_pos.le (by linarith))
  have hp := erratumCurve_props
  have hcd1 : Continuous (deriv erratumCurve) := (contDiff_infty_iff_deriv.mp hp.1).2.continuous
  have hL_ratio : 2 * Real.pi * lam / (2 * Real.pi) = lam :=
    mul_div_cancel_left₀ lam Real.two_pi_pos.ne'
  have hL_ratioC : ((2 * Real.pi * lam : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) = (lam : ℂ) := by
    have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [h2piC]
  have h2pi_L : 2 * Real.pi / (2 * Real.pi * lam) = lam⁻¹ := by
    field_simp [Real.two_pi_pos.ne', hlam_pos.ne']
  have hterm1 : (∫ s in (0 : ℝ)..(2 * Real.pi * lam),
      ‖iteratedDeriv 0 (fun u ↦ scaledErratumCurve lam u +
          (lam : ℂ) ^ 2 * iteratedDeriv 2 (scaledErratumCurve lam) u) s‖ ^ 2) = lam ^ 3 * C := by
    have hpt : ∀ s : ℝ, ‖iteratedDeriv 0 (fun u ↦ scaledErratumCurve lam u +
          (lam : ℂ) ^ 2 * iteratedDeriv 2 (scaledErratumCurve lam) u) s‖ ^ 2 =
        lam ^ 2 * ‖erratumCurve (s / lam) + iteratedDeriv 2 erratumCurve (s / lam)‖ ^ 2 := by
      intro s
      rw [iteratedDeriv_zero, scaledErratumCurve_apply,
        iteratedDeriv_two_scaledErratumCurve hlam_pos s]
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      have hfac : (lam : ℂ) * erratumCurve (s / lam) +
          (lam : ℂ) ^ 2 * ((lam : ℂ)⁻¹ * iteratedDeriv 2 erratumCurve (s / lam)) =
          (lam : ℂ) * (erratumCurve (s / lam) + iteratedDeriv 2 erratumCurve (s / lam)) := by
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hlamC, mul_add]
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div
        (f := fun t ↦ ‖erratumCurve t + iteratedDeriv 2 erratumCurve t‖ ^ 2) hlam_pos.ne',
      zero_div, mul_div_cancel_right₀ _ hlam_pos.ne', smul_eq_mul]; ring
  have hterm2_int : (∫ s in (0 : ℝ)..(2 * Real.pi * lam),
      ‖scaledErratumCurve lam s -
          (lam : ℂ) * (-Complex.I * deriv (scaledErratumCurve lam) s)‖ ^ 2) =
      lam ^ 3 * ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve t‖ ^ 2) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve t‖ ^ 2) - 4 * F₀) := by
    have hpt : ∀ s : ℝ, ‖scaledErratumCurve lam s -
        (lam : ℂ) * (-Complex.I * deriv (scaledErratumCurve lam) s)‖ ^ 2 =
        lam ^ 2 * ‖erratumCurve (s / lam) - (-Complex.I * deriv erratumCurve (s / lam))‖ ^ 2 :=
      fun s ↦ by
        rw [scaledErratumCurve_apply, deriv_scaledErratumCurve hlam_pos s, ← mul_sub,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_pow]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div
        (f := fun t ↦ ‖erratumCurve t - (-Complex.I * deriv erratumCurve t)‖ ^ 2) hlam_pos.ne',
      zero_div, mul_div_cancel_right₀ _ hlam_pos.ne', smul_eq_mul]
    have hpt0 : ∀ t : ℝ, ‖erratumCurve t - (-Complex.I * deriv erratumCurve t)‖ ^ 2 =
        ‖erratumCurve t‖ ^ 2 + ‖deriv erratumCurve t‖ ^ 2 -
          2 * ((erratumCurve t).re * (deriv erratumCurve t).im -
            (erratumCurve t).im * (deriv erratumCurve t).re) := fun t ↦ by
      have hri : (-Complex.I * deriv erratumCurve t).re = (deriv erratumCurve t).im ∧
          (-Complex.I * deriv erratumCurve t).im = -(deriv erratumCurve t).re := by simp
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hri.1,
        hri.2]; ring
    have hi1 : IntervalIntegrable (fun t ↦ ‖erratumCurve t‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hp.1.continuous.norm.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t ↦ ‖deriv erratumCurve t‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hcd1.norm.pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t ↦ 2 * ((erratumCurve t).re * (deriv erratumCurve t).im -
        (erratumCurve t).im * (deriv erratumCurve t).re)) volume 0 (2 * Real.pi) :=
      (((Complex.continuous_re.comp hp.1.continuous).mul (Complex.continuous_im.comp hcd1)).sub
        ((Complex.continuous_im.comp hp.1.continuous).mul
          (Complex.continuous_re.comp hcd1))).const_mul 2 |>.intervalIntegrable _ _
    have harea0 : (∫ t in (0 : ℝ)..(2 * Real.pi), ((erratumCurve t).re * (deriv erratumCurve t).im -
        (erratumCurve t).im * (deriv erratumCurve t).re)) = 2 * F₀ := by
      dsimp [F₀]; rw [TauCeti.signedArea_def]; ring
    simp_rw [hpt0]
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, harea0]; ring
  have hndz : (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve t‖ ^ 2) = 2 * Real.pi := by
    simp_rw [hp.2.2.2.1]; simp
  have hW_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve t‖ ^ 2) -
      (∫ t in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve t‖ ^ 2) = W :=
    (intervalIntegral.integral_sub ((hcd1.norm.pow 2).intervalIntegrable _ _)
      ((hp.1.continuous.norm.pow 2).intervalIntegrable _ _)).symm
  have hrhs_val : smoothThmRHS 2 (2 * Real.pi * lam) (lam ^ 2 * F₀) (scaledErratumCurve lam) =
      lam ^ 2 * (lam ^ 2 * C - 3 * W) := by
    rw [smoothThmRHS_def, show Finset.Icc (1 : ℕ) (2 - 1) = {1} by decide, Finset.sum_singleton,
      Nat.sub_self, smoothWirePolyS_two_coeff_zero, one_mul, show 2 * 1 - 1 = 1 from rfl, pow_one,
      hL_ratio, hL_ratioC, hterm1, h2pi_L, hterm2_int]
    simp only [Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    have hlam3 : ∀ a : ℝ, lam⁻¹ * (lam ^ 3 * a) = lam ^ 2 * a := fun a ↦ by
      field_simp [hlam_pos.ne']
    have hbracket : (1 / Real.pi) * ((2 * Real.pi * lam) ^ 2 - 4 * Real.pi * (lam ^ 2 * F₀)) -
        lam⁻¹ * (lam ^ 3 * ((∫ t in (0 : ℝ)..(2 * Real.pi), ‖erratumCurve t‖ ^ 2) +
          (∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv erratumCurve t‖ ^ 2) - 4 * F₀)) =
        lam ^ 2 * W := by
      rw [hlam3, ← hW_eq, hndz]; field_simp [Real.pi_ne_zero]; ring
    rw [hbracket]; ring
  refine ⟨lam, hlam_pos, ?_⟩
  rw [hrhs_val]
  have hdiv_lt : W / (C + 1) * C < W := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C + 1)]; nlinarith
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hlam_pos) (by rw [hlam_sq]; linarith)

/-! ### Erratum 8: Wrong Positively-Oriented Regular `k`-Gon Equality Claim for `I₁` -/

/-- Refutation of the positive-orientation-only equality claim for `I₁`: at `k = 4`,
the negatively oriented square `DiscreteFourier.regularKgon 4 3` has zero sum and attains exact
equality (`16 = 16`) in
`2 cos²(π/4) (S - 4 tan(π/4) F) = ‖t - 2i sin(π/4) e^{iπ/4} z‖²`,
yet is not of the form `a • DiscreteFourier.regularKgon 4 1`. -/
theorem not_intro_I1_pos_regular_eq_iff :
    let z := DiscreteFourier.regularKgon 4 3
    ∑ j : Fin 4, z j = 0 ∧
      2 * Real.cos (Real.pi / 4) ^ 2 *
          (DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) -
            4 * Real.tan (Real.pi / 4) *
              (-(1 / 2 : ℝ) * (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im)) =
        DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
          (2 * Complex.I * Real.sin (Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) • z) ∧
      ¬ (∃ a : ℂ, z = a • DiscreteFourier.regularKgon 4 1) := by
  intro z
  have hz : z = DiscreteFourier.regularKgon 4 3 := rfl
  have hsum : ∑ j : Fin 4, z j = 0 := by
    rw [DiscreteFourier.sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 4), hz,
      fourierCoeff_regularKgon_nat (by decide)]; norm_num
  have hcyc : DiscreteFourier.cycDiff z = (-Complex.I - 1) • z := by
    rw [hz, DiscreteFourier.cycDiff_regularKgon, omega_four_three]
  have hzl2 : DiscreteFourier.finL2Sq z = 4 := by rw [hz, finL2Sq_regularKgon]; norm_num
  have hS : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z) = 8 := by
    have hn : ‖(-Complex.I - 1 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    rw [hcyc, DiscreteFourier.finL2Sq_smul, hzl2, hn]; norm_num
  have hF : (DiscreteFourier.finInner z (DiscreteFourier.cycDiff z)).im = 4 := by
    have hzz : DiscreteFourier.finInner z z = 4 := by
      rw [← DiscreteFourier.finL2Sq_eq_finInner, hzl2]; norm_num
    rw [hcyc, DiscreteFourier.finInner_smul_right, hzz]; simp
  have hE : DiscreteFourier.finL2Sq (DiscreteFourier.cycDiff z -
      (2 * Complex.I * Real.sin (Real.pi / 4) *
        Complex.exp (Complex.I * Real.pi / 4)) • z) = 16 := by
    have hn : ‖(-2 * Complex.I : ℂ)‖ ^ 2 = 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
    rw [hcyc, two_I_sin_pi_div_four_exp, ← sub_smul,
      show (-Complex.I - 1 : ℂ) - (Complex.I - 1) = -2 * Complex.I by ring,
      DiscreteFourier.finL2Sq_smul, hzl2, hn]
    norm_num
  refine ⟨hsum, ?_, ?_⟩
  · rw [hS, hF, hE, Real.cos_pi_div_four, Real.tan_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rintro ⟨a, ha⟩
    have h := congrArg (fun w ↦ DiscreteFourier.fourierCoeff 4 w (3 : Fin 4)) ha
    rw [hz, DiscreteFourier.fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon_nat (by decide)] at h
    norm_num at h

end Papers.arxiv_2111_13352.IsoperimetricErrata
