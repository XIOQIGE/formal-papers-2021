module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Certain
   properties of the class of univalent functions with real coefficients", arXiv:2112.15449,
   https://arxiv.org/abs/2112.15449. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15449.CoeffRelations

/-!
# Second and Third Hankel Determinants for $\mathcal{U}^+(\lambda)$ and $f^{-1}$

This module formalizes Section 3 (Theorems 3 and 4) of Obradović–Tuneski (`arXiv:2112.15449`),
establishing sharp bounds on the second and third Hankel determinants $H_2(2)(f)$, $H_3(1)(f)$,
$H_2(2)(f^{-1})$, and $H_3(1)(f^{-1})$ for functions $f \in \mathcal{U}^+(\lambda)$, both in
terms of `localInvZero f` and `Function.invFunOn f (Metric.ball 0 1)`.

## Main declarations

- `Papers.arxiv_2112_15449.theorem_three_part_one_lower`,
  `Papers.arxiv_2112_15449.theorem_three_part_one_lower_sharp`:
  Theorem 3(i) lower bound $-\lambda^2 \le H_2(2)(f)$ and sharpness via
  $z / (1 + \lambda z^2)$.
- `Papers.arxiv_2112_15449.theorem_three_part_one_upper_of_le_half`,
  `Papers.arxiv_2112_15449.theorem_three_part_one_upper_of_le_half_sharp`:
  Theorem 3(i) upper bound $H_2(2)(f) \le (1 - \lambda/2)\lambda/2$ for $\lambda \le 1/2$ and
  sharpness via $z / (1 + (1 - \lambda/2)z + (\lambda/2)z^3)$.
- `Papers.arxiv_2112_15449.theorem_three_part_two`,
  `Papers.arxiv_2112_15449.theorem_three_part_two_lower_sharp`,
  `Papers.arxiv_2112_15449.theorem_three_part_two_upper_sharp`:
  Theorem 3(ii) bounds $-\lambda^2/4 \le H_3(1)(f) \le \lambda^2/12$ and sharpness via
  $z / (1 + (\lambda/2)z^3)$ and $z / (1 + (\lambda/2)z^2 + (\lambda/6)z^4)$.
- `Papers.arxiv_2112_15449.theorem_four_part_one`,
  `Papers.arxiv_2112_15449.theorem_four_part_one_invFunOn`,
  `Papers.arxiv_2112_15449.theorem_four_part_one_lower_sharp`,
  `Papers.arxiv_2112_15449.theorem_four_part_one_upper_sharp`:
  Theorem 4(i) bounds $-\lambda^2 \le H_2(2)(f^{-1}) \le \lambda(1 + \lambda + \lambda^2)$
  and sharpness via $z / (1 + \lambda z^2)$ and `extremalFun lam`.
- `Papers.arxiv_2112_15449.theorem_four_part_two_lower`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_lower_invFunOn`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_lower_sharp`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_upper_of_ge_one_ninth`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_upper_invFunOn_of_ge_one_ninth`,
  `Papers.arxiv_2112_15449.theorem_four_part_two_upper_of_ge_one_ninth_sharp`:
  Theorem 4(ii) lower bound $-\lambda^2/4 \le H_3(1)(f^{-1})$ (sharp via
  $z / (1 + (\lambda/2)z^3)$) and upper bound $H_3(1)(f^{-1}) \le \lambda^3$ for
  $1/9 \le \lambda \le 1$ (sharp via $z / (1 + \lambda z^2)$).

## Source correspondence

In `main.tex` (`arXiv:2112.15449`):
- Section 3, Theorem 3 (`main.tex:507–557`): `theorem_three_*`.
- Section 3, Theorem 4 (`main.tex:565–596`): `theorem_four_*`.

## Formalization Notes

- Theorem 3(i) upper bound (`main.tex:510`) fails for $\lambda > 1/2$; the counterexample and
  sharp repair $(1 + 10\lambda - 3\lambda^2)/28$ are formalized in `Errata.lean`.
- Theorem 4(ii) upper bound (`main.tex:569`) fails for $0 < \lambda < 1/9$; the counterexample
  and sharp repair are formalized in `Errata.lean`.
- In the sharpness remark for Theorem 4(ii) (`main.tex:590`), `z / (1 + \lambda z^3)` is
  misprinted for `z / (1 + \lambda z^2)` (from $b_2 = \lambda, b_3 = b_4 = 0$ on
  `main.tex:588`): `not_isClassUPlus_invQuot_cube` records that `z / (1 + \lambda z^3)` fails
  $2 b_3 \le \lambda$ and has inverse third Hankel determinant $-\lambda^2$, while
  `theorem_four_part_two_upper_of_ge_one_ninth_sharp` verifies sharpness via
  `z / (1 + \lambda z^2)`.
-/

public section

open Filter Metric Set Topology Complex

namespace Papers.arxiv_2112_15449

/-! ### Shared nonvanishing and `invFunOn` helpers -/

section Helpers

private lemma poly4_denom_ne_zero_of_sum_le_one {c₁ c₂ c₃ c₄ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hsum : c₁ + c₂ + c₃ + c₄ ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0 := by
  intro hzero
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  let S : ℂ := (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4
  have hS_eq : S = -1 := by
    apply eq_neg_of_add_eq_zero_right
    simpa [S, add_assoc] using hzero
  have hS_norm : ‖S‖ = 1 := by rw [hS_eq, norm_neg, norm_one]
  have hpow2 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith
  have hpow3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith
  have hpow4 : ‖z‖ ^ 4 ≤ ‖z‖ := by nlinarith
  have hS_lt : ‖S‖ < 1 := by
    have htri1 := norm_add_le
      ((c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3) ((c₄ : ℂ) * z ^ 4)
    have htri2 := norm_add_le ((c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2) ((c₃ : ℂ) * z ^ 3)
    have htri3 := norm_add_le ((c₁ : ℂ) * z) ((c₂ : ℂ) * z ^ 2)
    have hnorm_sum :
        ‖S‖ ≤ c₁ * ‖z‖ + c₂ * ‖z‖ ^ 2 + c₃ * ‖z‖ ^ 3 + c₄ * ‖z‖ ^ 4 := by
      have h1 : ‖S‖ ≤ ‖(c₁ : ℂ) * z‖ + ‖(c₂ : ℂ) * z ^ 2‖ +
          ‖(c₃ : ℂ) * z ^ 3‖ + ‖(c₄ : ℂ) * z ^ 4‖ := by
        dsimp [S]; linarith
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
        Real.norm_of_nonneg hc₃, Real.norm_of_nonneg hc₄] at h1
      exact h1
    have hsum_z : c₁ * ‖z‖ + c₂ * ‖z‖ ^ 2 + c₃ * ‖z‖ ^ 3 + c₄ * ‖z‖ ^ 4 ≤
        (c₁ + c₂ + c₃ + c₄) * ‖z‖ := by
      nlinarith
    have hmul1 : (c₁ + c₂ + c₃ + c₄) * ‖z‖ ≤ 1 * ‖z‖ :=
      mul_le_mul_of_nonneg_right hsum hz_nn
    linarith
  linarith

private lemma isClassUPlus_poly4_spec {lam : ℝ} (hlam0 : 0 < lam) (c₁ c₂ c₃ c₄ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hle : c₂ + 2 * c₃ + 3 * c₄ ≤ lam) (hball : c₁ + c₂ + c₃ + c₄ ≤ 1) :
    IsClassUPlus lam (invQuotPoly4 c₁ c₂ c₃ c₄) ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 1 = c₁ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 2 = c₂ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 3 = c₃ ∧
      invQuotCoeff (invQuotPoly4 c₁ c₂ c₃ c₄) 4 = c₄ := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (c₁ : ℂ) * z + (c₂ : ℂ) * z ^ 2 + (c₃ : ℂ) * z ^ 3 + (c₄ : ℂ) * z ^ 4 ≠ 0 :=
    fun _ hz ↦ poly4_denom_ne_zero_of_sum_le_one hc₁ hc₂ hc₃ hc₄ hball hz
  have hgU := isClassUPlus_invQuotPoly4 hlam0 hc₁ hc₂ hc₃ hc₄ hle hne
  obtain ⟨h1, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4 hne
  exact ⟨hgU, h1, h2, h3, h4⟩

private lemma isClassUPlus_witness_sq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + (lam : ℂ) * z ^ 2)
    IsClassUPlus lam g ∧ invQuotCoeff g 1 = 0 ∧ invQuotCoeff g 2 = lam ∧
      invQuotCoeff g 3 = 0 ∧ invQuotCoeff g 4 = 0 := by
  intro g
  have hge : g = invQuotPoly4 0 lam 0 0 := by
    ext z; simp only [g, invQuotPoly4_apply, ofReal_zero, zero_mul, add_zero]
  rw [hge]
  exact isClassUPlus_poly4_spec hlam0 0 lam 0 0
    le_rfl hlam0.le le_rfl le_rfl (by linarith) (by linarith)

private lemma isClassUPlus_witness_half_cube {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)
    IsClassUPlus lam g ∧ invQuotCoeff g 1 = 0 ∧ invQuotCoeff g 2 = 0 ∧
      invQuotCoeff g 3 = lam / 2 ∧ invQuotCoeff g 4 = 0 := by
  intro g
  have hge : g = invQuotPoly4 0 0 (lam / 2) 0 := by
    ext z; simp only [g, invQuotPoly4_apply, ofReal_zero, zero_mul, add_zero]
  rw [hge]
  exact isClassUPlus_poly4_spec hlam0 0 0 (lam / 2) 0
    le_rfl le_rfl (by linarith) le_rfl (by linarith) (by linarith)

/-- For `f ∈ IsClassUPlus lam` with `lam ≤ 1`, the `H_2(2)` Hankel determinant of
`Function.invFunOn f (Metric.ball 0 1)` agrees with that of `localInvZero f`. -/
theorem IsClassUPlus.taylorHankelDet_invFunOn_two_two {lam : ℝ} (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 2 2 =
      taylorHankelDet (localInvZero f) 2 2 := by
  have hfS : IsSchlicht f := hf.isSchlicht hlam1
  have hfA : IsNormalizedAnalytic f := hf.hasNonnegInvQuotCoeffs.isNormalizedAnalytic
  exact taylorHankelDet_congr_nhds
    (hfA.eq_eventuallyEq_of_isLocalInverseAtZero hfS.isLocalInverseAtZero_invFunOn
      hfA.localInvZero_spec) 2 2

end Helpers

/-! ### Theorem 3: Hankel determinants $H_2(2)(f)$ and $H_3(1)(f)$ -/

section Theorem3

/-- Reality of $H_2(2)(f)$ under `HasNonnegInvQuotCoeffs f`. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_two_two_im_eq_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    (taylorHankelDet f 2 2).im = 0 := by
  rw [hf.taylorHankelDet_two_two_eq, ofReal_im]

/-- Reality of $H_3(1)(f)$ under `HasNonnegInvQuotCoeffs f`. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_three_one_im_eq_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    (taylorHankelDet f 3 1).im = 0 := by
  rw [hf.taylorHankelDet_three_one_eq, ofReal_im]

/-- **Theorem 3(i), lower bound (`main.tex:510`)**:
For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_2(2)(f)$ is real and satisfies
$-\lambda^2 \le H_2(2)(f)$. -/
theorem theorem_three_part_one_lower {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 ≤ (taylorHankelDet f 2 2).re ∧ (taylorHankelDet f 2 2).im = 0 := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  refine ⟨?_, hfH.taylorHankelDet_two_two_im_eq_zero⟩
  rw [hfH.taylorHankelDet_two_two_eq, ofReal_re]
  have hb1 : 0 ≤ invQuotCoeff f 1 := hfH.invQuotCoeff_nonneg 1
  have hb2 : 0 ≤ invQuotCoeff f 2 := hfH.invQuotCoeff_nonneg 2
  have hb3 : 0 ≤ invQuotCoeff f 3 := hfH.invQuotCoeff_nonneg 3
  have hb2_le : invQuotCoeff f 2 ≤ lam := hf.b2_le hlam0
  nlinarith

/-- Sharpness of Theorem 3(i) lower bound via $f(z) = z / (1 + \lambda z^2)$
(`main.tex:520`). -/
theorem theorem_three_part_one_lower_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + (lam : ℂ) * z ^ 2)
    IsClassUPlus lam g ∧ taylorHankelDet g 2 2 = ((-lam ^ 2 : ℝ) : ℂ) := by
  intro g
  obtain ⟨hgU, h1, h2, h3, -⟩ := isClassUPlus_witness_sq hlam0 hlam1
  refine ⟨hgU, ?_⟩
  rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_two_two_eq, h1, h2, h3]
  push_cast; ring

/-- **Theorem 3(i), upper bound for $\lambda \le 1/2$ (`main.tex:510`)**:
For $0 < \lambda \le 1/2$ and $f \in \mathcal{U}^+(\lambda)$,
$H_2(2)(f) \le (1 - \lambda/2)(\lambda/2)$. -/
theorem theorem_three_part_one_upper_of_le_half {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_half : lam ≤ 1 / 2) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet f 2 2).re ≤ (1 - lam / 2) * (lam / 2) := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  rw [hfH.taylorHankelDet_two_two_eq, ofReal_re]
  set b₁ := invQuotCoeff f 1
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set u := lam - b₂ - 2 * b₃
  have hb2 : 0 ≤ b₂ := hfH.invQuotCoeff_nonneg 2
  have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
  have hu : 0 ≤ u := by
    have hsum := hf.b2_add_two_b3_le hlam0
    dsimp [u]; linarith
  have hb1 : b₁ ≤ 1 + (lam + 2 * b₂ - 5 * b₃) / 3 :=
    hf.b1_le_one_add_b2_sub_b3_bound hlam0
  have hb1_mul : b₁ * b₃ - b₂ ^ 2 ≤ (1 + (lam + 2 * b₂ - 5 * b₃) / 3) * b₃ - b₂ ^ 2 := by
    nlinarith
  have hid :
      12 * ((1 - lam / 2) * (lam / 2) -
          ((1 + (lam + 2 * b₂ - 5 * b₃) / 3) * b₃ - b₂ ^ 2)) =
        6 * (1 - 2 * lam) * b₂ + (6 - 8 * lam) * u + 21 * b₂ ^ 2 + 14 * b₂ * u +
          5 * u ^ 2 := by
    dsimp [u]
    ring
  have hnonneg :
      0 ≤ 6 * (1 - 2 * lam) * b₂ + (6 - 8 * lam) * u + 21 * b₂ ^ 2 + 14 * b₂ * u +
        5 * u ^ 2 := by
    have h1 : 0 ≤ 1 - 2 * lam := by linarith
    have h2 : 0 ≤ 6 - 8 * lam := by linarith
    positivity
  linarith

/-- Sharpness of Theorem 3(i) upper bound for $0 < \lambda \le 1/2$ via
$f(z) = z / (1 + (1 - \lambda/2) z + (\lambda/2) z^3)$ (`main.tex:543`). -/
theorem theorem_three_part_one_upper_of_le_half_sharp {lam : ℝ} (hlam0 : 0 < lam)
    (hlam_half : lam ≤ 1 / 2) :
    let g : ℂ → ℂ :=
      fun z ↦ z / (1 + ((1 - lam / 2 : ℝ) : ℂ) * z + ((lam / 2 : ℝ) : ℂ) * z ^ 3)
    IsClassUPlus lam g ∧ taylorHankelDet g 2 2 = (((1 - lam / 2) * (lam / 2) : ℝ) : ℂ) := by
  intro g
  have hge : g = invQuotPoly4 (1 - lam / 2) 0 (lam / 2) 0 := by
    ext z
    simp only [g, invQuotPoly4_apply, ofReal_zero, zero_mul, add_zero]
  rw [hge]
  obtain ⟨hgU, h1, h2, h3, -⟩ := isClassUPlus_poly4_spec hlam0 (1 - lam / 2) 0 (lam / 2) 0
    (by linarith) le_rfl (by linarith) le_rfl (by linarith) (by linarith)
  refine ⟨hgU, ?_⟩
  rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_two_two_eq, h1, h2, h3]
  push_cast; ring

/-- **Theorem 3(ii) (`main.tex:511`)**:
For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_3(1)(f)$ is real and satisfies
$-\lambda^2/4 \le H_3(1)(f) \le \lambda^2/12$. -/
theorem theorem_three_part_two {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 / 4 ≤ (taylorHankelDet f 3 1).re ∧
      (taylorHankelDet f 3 1).re ≤ lam ^ 2 / 12 ∧
      (taylorHankelDet f 3 1).im = 0 := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  refine ⟨?_, ?_, hfH.taylorHankelDet_three_one_im_eq_zero⟩
  · rw [hfH.taylorHankelDet_three_one_eq, ofReal_re]
    have hb2 : 0 ≤ invQuotCoeff f 2 := hfH.invQuotCoeff_nonneg 2
    have hb3 : 0 ≤ invQuotCoeff f 3 := hfH.invQuotCoeff_nonneg 3
    have hb4 : 0 ≤ invQuotCoeff f 4 := hfH.invQuotCoeff_nonneg 4
    have hb3_le : invQuotCoeff f 3 ≤ lam / 2 := hf.b3_le hlam0
    nlinarith
  · rw [hfH.taylorHankelDet_three_one_eq, ofReal_re]
    set b₂ := invQuotCoeff f 2
    set b₃ := invQuotCoeff f 3
    set b₄ := invQuotCoeff f 4
    have hb2 : 0 ≤ b₂ := hfH.invQuotCoeff_nonneg 2
    have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
    have hsum : b₂ + 2 * b₃ + 3 * b₄ ≤ lam := hf.b2_add_two_b3_add_three_b4_le hlam0
    have hmul : 3 * (b₂ * b₄ - b₃ ^ 2) ≤ b₂ * (lam - b₂ - 2 * b₃) - 3 * b₃ ^ 2 := by
      nlinarith
    have hid :
        12 * (lam ^ 2 / 12 - (b₂ * (lam - b₂ - 2 * b₃) / 3 - b₃ ^ 2)) =
          (2 * b₂ - lam) ^ 2 + 8 * b₂ * b₃ + 12 * b₃ ^ 2 := by
      ring
    have hnonneg : 0 ≤ (2 * b₂ - lam) ^ 2 + 8 * b₂ * b₃ + 12 * b₃ ^ 2 := by positivity
    linarith

/-- Sharpness of Theorem 3(ii) lower bound via $f(z) = z / (1 + (\lambda/2) z^3)$
(`main.tex:555`). -/
theorem theorem_three_part_two_lower_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)
    IsClassUPlus lam g ∧ taylorHankelDet g 3 1 = ((-lam ^ 2 / 4 : ℝ) : ℂ) := by
  intro g
  obtain ⟨hgU, -, h2, h3, h4⟩ := isClassUPlus_witness_half_cube hlam0 hlam1
  refine ⟨hgU, ?_⟩
  rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_three_one_eq, h2, h3, h4]
  push_cast; ring

/-- Sharpness of Theorem 3(ii) upper bound via
$f(z) = z / (1 + (\lambda/2) z^2 + (\lambda/6) z^4)$ (`main.tex:555`). -/
theorem theorem_three_part_two_upper_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ :=
      fun z ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 2 + ((lam / 6 : ℝ) : ℂ) * z ^ 4)
    IsClassUPlus lam g ∧ taylorHankelDet g 3 1 = ((lam ^ 2 / 12 : ℝ) : ℂ) := by
  intro g
  have hge : g = invQuotPoly4 0 (lam / 2) 0 (lam / 6) := by
    ext z; simp only [g, invQuotPoly4_apply, ofReal_zero, zero_mul, add_zero]
  rw [hge]
  obtain ⟨hgU, -, h2, h3, h4⟩ := isClassUPlus_poly4_spec hlam0 0 (lam / 2) 0 (lam / 6)
    le_rfl (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  refine ⟨hgU, ?_⟩
  rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_three_one_eq, h2, h3, h4]
  push_cast; ring

end Theorem3

/-! ### Theorem 4: Hankel determinants $H_2(2)(f^{-1})$ and $H_3(1)(f^{-1})$ -/

section Theorem4

/-- Reality of $H_2(2)(f^{-1})$ under `HasNonnegInvQuotCoeffs f`. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_two_two_im_eq_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    (taylorHankelDet (localInvZero f) 2 2).im = 0 := by
  rw [hf.taylorHankelDet_localInvZero_two_two_eq, ofReal_im]

/-- Reality of $H_3(1)(f^{-1})$ under `HasNonnegInvQuotCoeffs f`. -/
theorem HasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_three_one_im_eq_zero {f : ℂ → ℂ}
    (hf : HasNonnegInvQuotCoeffs f) :
    (taylorHankelDet (localInvZero f) 3 1).im = 0 := by
  rw [hf.taylorHankelDet_localInvZero_three_one_eq, ofReal_im]

/-- **Theorem 4(i) (`main.tex:568`)**:
For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_2(2)(f^{-1})$ is real and
satisfies $-\lambda^2 \le H_2(2)(f^{-1}) \le \lambda(1 + \lambda + \lambda^2)$. -/
theorem theorem_four_part_one {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 ≤ (taylorHankelDet (localInvZero f) 2 2).re ∧
      (taylorHankelDet (localInvZero f) 2 2).re ≤ lam * (1 + lam + lam ^ 2) ∧
      (taylorHankelDet (localInvZero f) 2 2).im = 0 := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  refine ⟨?_, ?_, hfH.taylorHankelDet_localInvZero_two_two_im_eq_zero⟩
  · rw [hfH.taylorHankelDet_localInvZero_two_two_eq, ofReal_re]
    have hb1 : 0 ≤ invQuotCoeff f 1 := hfH.invQuotCoeff_nonneg 1
    have hb2 : 0 ≤ invQuotCoeff f 2 := hfH.invQuotCoeff_nonneg 2
    have hb3 : 0 ≤ invQuotCoeff f 3 := hfH.invQuotCoeff_nonneg 3
    have hb2_le : invQuotCoeff f 2 ≤ lam := hf.b2_le hlam0
    nlinarith
  · rw [hfH.taylorHankelDet_localInvZero_two_two_eq, ofReal_re]
    set b₁ := invQuotCoeff f 1
    set b₂ := invQuotCoeff f 2
    set b₃ := invQuotCoeff f 3
    set t := lam - b₂
    have hb1 : 0 ≤ b₁ := hfH.invQuotCoeff_nonneg 1
    have hb2 : 0 ≤ b₂ := hfH.invQuotCoeff_nonneg 2
    have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
    have ht : 0 ≤ t := by
      have h := hf.b2_le hlam0
      dsimp [t]; linarith
    have hb3_le : b₃ ≤ t / 2 := by
      have h := hf.b2_add_two_b3_le hlam0
      dsimp [t]; linarith
    have hb1_le : b₁ ≤ 1 + lam - t / 2 := by
      have h := hf.b1_le_one_add_half_sum hlam0
      dsimp [t]; linarith
    have hA_nn : 0 ≤ 1 + lam - t / 2 := by linarith
    have hprod :
        b₁ * b₃ + b₁ ^ 2 * b₂ - b₂ ^ 2 ≤
          (1 + lam - t / 2) * (t / 2) + (1 + lam - t / 2) ^ 2 * (lam - t) -
            (lam - t) ^ 2 := by
      have h13 : b₁ * b₃ ≤ (1 + lam - t / 2) * (t / 2) :=
        mul_le_mul hb1_le hb3_le hb3 hA_nn
      have h1sq : b₁ ^ 2 ≤ (1 + lam - t / 2) ^ 2 := by nlinarith
      have h12 : b₁ ^ 2 * b₂ ≤ (1 + lam - t / 2) ^ 2 * (lam - t) := by
        have hlt : b₂ = lam - t := by dsimp [t]; ring
        rw [hlt]
        exact mul_le_mul_of_nonneg_right h1sq (by linarith)
      have hb2_sq : b₂ ^ 2 = (lam - t) ^ 2 := by dsimp [t]; ring
      linarith
    have hid :
        lam * (1 + lam + lam ^ 2) -
            ((1 + lam - t / 2) * (t / 2) + (1 + lam - t / 2) ^ 2 * (lam - t) -
              (lam - t) ^ 2) =
          (t / 4) * (2 + 2 * lam + 3 * lam ^ 2 + t + 5 * lam * (lam - t) + t ^ 2) := by
      ring
    have hnonneg :
        0 ≤ (t / 4) * (2 + 2 * lam + 3 * lam ^ 2 + t + 5 * lam * (lam - t) + t ^ 2) := by
      have hlt : 0 ≤ lam - t := by dsimp [t]; linarith
      positivity
    linarith

/-- **Theorem 4(i) in terms of `Function.invFunOn f (Metric.ball 0 1)` (`main.tex:568`)**. -/
theorem theorem_four_part_one_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 ≤ (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 2 2).re ∧
      (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 2 2).re ≤
        lam * (1 + lam + lam ^ 2) ∧
      (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 2 2).im = 0 := by
  rw [hf.taylorHankelDet_invFunOn_two_two hlam1]
  exact theorem_four_part_one hlam0 hlam1 hf

/-- Sharpness of Theorem 4(i) lower bound via $f(z) = z / (1 + \lambda z^2)$
(`main.tex:582`). -/
theorem theorem_four_part_one_lower_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + (lam : ℂ) * z ^ 2)
    IsClassUPlus lam g ∧
      taylorHankelDet (localInvZero g) 2 2 = ((-lam ^ 2 : ℝ) : ℂ) ∧
      taylorHankelDet (Function.invFunOn g (Metric.ball 0 1)) 2 2 = ((-lam ^ 2 : ℝ) : ℂ) := by
  intro g
  obtain ⟨hgU, h1, h2, h3, -⟩ := isClassUPlus_witness_sq hlam0 hlam1
  have hdet : taylorHankelDet (localInvZero g) 2 2 = ((-lam ^ 2 : ℝ) : ℂ) := by
    rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_two_two_eq, h1, h2, h3]
    push_cast; ring
  exact ⟨hgU, hdet, (hgU.taylorHankelDet_invFunOn_two_two hlam1).trans hdet⟩

/-- Sharpness of Theorem 4(i) upper bound via `extremalFun lam` (`main.tex:578`). -/
theorem theorem_four_part_one_upper_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassUPlus lam (extremalFun lam) ∧
      taylorHankelDet (localInvZero (extremalFun lam)) 2 2 =
        ((lam * (1 + lam + lam ^ 2) : ℝ) : ℂ) ∧
      taylorHankelDet (Function.invFunOn (extremalFun lam) (Metric.ball 0 1)) 2 2 =
        ((lam * (1 + lam + lam ^ 2) : ℝ) : ℂ) := by
  have hgU := isClassUPlus_extremalFun hlam0 hlam1
  obtain ⟨h1, h2, h3, -⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hdet : taylorHankelDet (localInvZero (extremalFun lam)) 2 2 =
      ((lam * (1 + lam + lam ^ 2) : ℝ) : ℂ) := by
    rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_two_two_eq, h1, h2, h3]
    push_cast; ring
  exact ⟨hgU, hdet, (hgU.taylorHankelDet_invFunOn_two_two hlam1).trans hdet⟩

/-- **Theorem 4(ii), lower bound (`main.tex:569`)**:
For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_3(1)(f^{-1})$ is real and satisfies
$-\lambda^2/4 \le H_3(1)(f^{-1})$. -/
theorem theorem_four_part_two_lower {lam : ℝ} (hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 / 4 ≤ (taylorHankelDet (localInvZero f) 3 1).re ∧
      (taylorHankelDet (localInvZero f) 3 1).im = 0 := by
  have hfH := hf.hasNonnegInvQuotCoeffs
  refine ⟨?_, hfH.taylorHankelDet_localInvZero_three_one_im_eq_zero⟩
  rw [hfH.taylorHankelDet_localInvZero_three_one_eq, ofReal_re]
  have hb2 : 0 ≤ invQuotCoeff f 2 := hfH.invQuotCoeff_nonneg 2
  have hb3 : 0 ≤ invQuotCoeff f 3 := hfH.invQuotCoeff_nonneg 3
  have hb4 : 0 ≤ invQuotCoeff f 4 := hfH.invQuotCoeff_nonneg 4
  have hb3_le : invQuotCoeff f 3 ≤ lam / 2 := hf.b3_le hlam0
  nlinarith [pow_nonneg hb2 3]

/-- **Theorem 4(ii), lower bound in terms of `Function.invFunOn f (Metric.ball 0 1)`**. -/
theorem theorem_four_part_two_lower_invFunOn {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -lam ^ 2 / 4 ≤ (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).re ∧
      (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).im = 0 := by
  rw [(hf.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one]
  exact theorem_four_part_two_lower hlam0 hlam1 hf

/-- Sharpness of Theorem 4(ii) lower bound via $f(z) = z / (1 + (\lambda/2) z^3)$
(`main.tex:594`). -/
theorem theorem_four_part_two_lower_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)
    IsClassUPlus lam g ∧
      taylorHankelDet (localInvZero g) 3 1 = ((-lam ^ 2 / 4 : ℝ) : ℂ) ∧
      taylorHankelDet (Function.invFunOn g (Metric.ball 0 1)) 3 1 = ((-lam ^ 2 / 4 : ℝ) : ℂ) := by
  intro g
  obtain ⟨hgU, -, h2, h3, h4⟩ := isClassUPlus_witness_half_cube hlam0 hlam1
  have hdet : taylorHankelDet (localInvZero g) 3 1 = ((-lam ^ 2 / 4 : ℝ) : ℂ) := by
    rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_three_one_eq, h2, h3, h4]
    push_cast; ring
  exact ⟨hgU, hdet, (hgU.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one.trans hdet⟩

/-- **Theorem 4(ii), upper bound for $1/9 \le \lambda \le 1$ (`main.tex:569`)**:
For $1/9 \le \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$,
$H_3(1)(f^{-1}) \le \lambda^3$. -/
theorem theorem_four_part_two_upper_of_ge_one_ninth {lam : ℝ} (hlam9 : 1 / 9 ≤ lam)
    (_hlam1 : lam ≤ 1) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet (localInvZero f) 3 1).re ≤ lam ^ 3 := by
  have hlam0 : 0 < lam := by linarith
  have hfH := hf.hasNonnegInvQuotCoeffs
  rw [hfH.taylorHankelDet_localInvZero_three_one_eq, ofReal_re]
  set b₂ := invQuotCoeff f 2
  set b₃ := invQuotCoeff f 3
  set b₄ := invQuotCoeff f 4
  have hb2 : 0 ≤ b₂ := hfH.invQuotCoeff_nonneg 2
  have hb3 : 0 ≤ b₃ := hfH.invQuotCoeff_nonneg 3
  have hb2_le : b₂ ≤ lam := hf.b2_le hlam0
  have hsum : b₂ + 2 * b₃ + 3 * b₄ ≤ lam := hf.b2_add_two_b3_add_three_b4_le hlam0
  have hle1 : b₂ * b₄ - b₃ ^ 2 + b₂ ^ 3 ≤ b₂ * (lam - b₂) / 3 + b₂ ^ 3 := by
    nlinarith
  have hid :
      lam ^ 3 - (b₂ * (lam - b₂) / 3 + b₂ ^ 3) =
        (lam - b₂) * ((b₂ + (lam - 1 / 3) / 2) ^ 2 + (3 * lam + 1) * (9 * lam - 1) / 36) := by
    ring
  have hnonneg :
      0 ≤ (lam - b₂) *
        ((b₂ + (lam - 1 / 3) / 2) ^ 2 + (3 * lam + 1) * (9 * lam - 1) / 36) := by
    have hdiff : 0 ≤ lam - b₂ := by linarith
    have h3 : 0 ≤ 3 * lam + 1 := by linarith
    have h9 : 0 ≤ 9 * lam - 1 := by linarith
    positivity
  linarith

/-- **Theorem 4(ii), upper bound for $1/9 \le \lambda \le 1$ in terms of
`Function.invFunOn f (Metric.ball 0 1)`**. -/
theorem theorem_four_part_two_upper_invFunOn_of_ge_one_ninth {lam : ℝ} (hlam9 : 1 / 9 ≤ lam)
    (hlam1 : lam ≤ 1) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    (taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).re ≤ lam ^ 3 := by
  rw [(hf.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one]
  exact theorem_four_part_two_upper_of_ge_one_ninth hlam9 hlam1 hf

/-- Sharpness of Theorem 4(ii) upper bound (for $1/9 \le \lambda \le 1$, and indeed all
$0 < \lambda \le 1$) via $f(z) = z / (1 + \lambda z^2)$ ($b_2 = \lambda, b_3 = b_4 = 0$ from
`main.tex:588`). -/
theorem theorem_four_part_two_upper_of_ge_one_ninth_sharp {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + (lam : ℂ) * z ^ 2)
    IsClassUPlus lam g ∧
      taylorHankelDet (localInvZero g) 3 1 = ((lam ^ 3 : ℝ) : ℂ) ∧
      taylorHankelDet (Function.invFunOn g (Metric.ball 0 1)) 3 1 = ((lam ^ 3 : ℝ) : ℂ) := by
  intro g
  obtain ⟨hgU, -, h2, h3, h4⟩ := isClassUPlus_witness_sq hlam0 hlam1
  have hdet : taylorHankelDet (localInvZero g) 3 1 = ((lam ^ 3 : ℝ) : ℂ) := by
    rw [hgU.hasNonnegInvQuotCoeffs.taylorHankelDet_localInvZero_three_one_eq, h2, h3, h4]
    push_cast; ring
  exact ⟨hgU, hdet, (hgU.isSchlicht hlam1).taylorHankelDet_invFunOn_three_one.trans hdet⟩

/-- Clarification of `main.tex:590`: the misprinted function $z / (1 + \lambda z^3)$ has
nonnegative inverse-quotient coefficients with $b_3 = \lambda$, hence fails $b_3 \le \lambda/2$
(so it is not in $\mathcal{U}^+(\lambda)$ for $0 < \lambda \le 1$) and yields
$H_3(1)(g^{-1}) = -\lambda^2$ rather than $\lambda^3$. -/
theorem not_isClassUPlus_invQuot_cube {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + (lam : ℂ) * z ^ 3)
    HasNonnegInvQuotCoeffs g ∧ ¬ IsClassUPlus lam g ∧
      taylorHankelDet (localInvZero g) 3 1 = ((-lam ^ 2 : ℝ) : ℂ) := by
  intro g
  have hge : g = invQuotPoly4 0 0 lam 0 := by
    ext z; simp only [g, invQuotPoly4_apply, ofReal_zero, zero_mul, add_zero]
  rw [hge]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + ((0 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) * z ^ 2 +
        (lam : ℂ) * z ^ 3 + ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 :=
    fun _ hz ↦ poly4_denom_ne_zero_of_sum_le_one le_rfl le_rfl hlam0.le le_rfl
      (by linarith) hz
  have hgH : HasNonnegInvQuotCoeffs (invQuotPoly4 0 0 lam 0) :=
    hasNonnegInvQuotCoeffs_invQuotPoly4 le_rfl le_rfl hlam0.le le_rfl hne
  obtain ⟨-, h2, h3, h4, -⟩ := invQuotCoeff_invQuotPoly4 hne
  refine ⟨hgH, ?_, ?_⟩
  · intro hgU
    have hb3 : invQuotCoeff (invQuotPoly4 0 0 lam 0) 3 ≤ lam / 2 := hgU.b3_le hlam0
    rw [h3] at hb3
    linarith
  · rw [hgH.taylorHankelDet_localInvZero_three_one_eq, h2, h3, h4]
    push_cast; ring

end Theorem4

end Papers.arxiv_2112_15449
