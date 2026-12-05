module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces",
   arXiv:2112.02181, https://arxiv.org/abs/2112.02181. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02181.Hyperbola

/-!
# Closed-Form Projections onto Bilinear Constraint Sets and Negative-Parameter Hyperbolas

Closed-form metric projection formulas onto the bilinear constraint set
$C_\gamma = \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$ for $\gamma > 0$
and $\gamma < 0$, as well as onto the hyperbola
$\tilde{C}_\gamma = \{(u, v) \in X \times X \mid \|u\|^2 - \|v\|^2 = 2\gamma\}$ for $\gamma < 0$,
in an arbitrary real inner product space $X$. All proofs are formalized under standard Lean
axioms.

## Main declarations

- `projSet_bilinearSet_pos_of_ne_pm`, `projSet_bilinearSet_pos_neg_self`,
  `projSet_bilinearSet_pos_self_of_ge`, `projSet_bilinearSet_pos_self_of_lt`:
  **Theorem 4.1**, complete closed-form projection formulas onto
  $C_\gamma$ when $\gamma > 0$.
- `projSet_hyperbolaSet_neg_of_ne_zero`, `projSet_hyperbolaSet_neg_zero_right`,
  `projSet_hyperbolaSet_neg_zero_left_of_ge`, `projSet_hyperbolaSet_neg_zero_left_of_lt`:
  **Theorem 5.1**, complete closed-form projection formulas onto
  $\tilde{C}_\gamma$ when $\gamma < 0$.
- `projSet_bilinearSet_neg_of_ne_pm`, `projSet_bilinearSet_neg_self`,
  `projSet_bilinearSet_neg_neg_self_of_ge`, `projSet_bilinearSet_neg_neg_self_of_lt`:
  **Theorem 5.2**, complete closed-form projection formulas onto
  $C_\gamma$ when $\gamma < 0$.

## Source correspondence

Formalizes Sections 4 and 5 of `BLW.tex` (`arXiv:2112.02181`):

- Section 4, Theorem 4.1:
  `projSet_bilinearSet_pos_of_ne_pm`, `projSet_bilinearSet_pos_neg_self`,
  `projSet_bilinearSet_pos_self_of_ge`, `projSet_bilinearSet_pos_self_of_lt`.
- Section 5, Theorem 5.1:
  `projSet_hyperbolaSet_neg_of_ne_zero`, `projSet_hyperbolaSet_neg_zero_right`,
  `projSet_hyperbolaSet_neg_zero_left_of_ge`, `projSet_hyperbolaSet_neg_zero_left_of_lt`.
- Section 5, Theorem 5.2:
  `projSet_bilinearSet_neg_of_ne_pm`, `projSet_bilinearSet_neg_self`,
  `projSet_bilinearSet_neg_neg_self_of_ge`, `projSet_bilinearSet_neg_neg_self_of_lt`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2112_02181

/-! ### Auxiliary Scalar and Norm Helpers -/

section Helpers

private lemma sqrt_two_ne_zero : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two

private lemma inv_sqrt_two_mul_self : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two]

private lemma inv_sqrt_two_mul_two : (√2)⁻¹ * 2 = √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  calc (√2)⁻¹ * 2 = (√2)⁻¹ * (√2 * √2) := by rw [h2]
    _ = ((√2)⁻¹ * √2) * √2 := by ring
    _ = √2 := by rw [inv_mul_cancel₀ sqrt_two_ne_zero, one_mul]

private lemma half_mul_sqrt_two : (2 : ℝ)⁻¹ * √2 = (√2)⁻¹ := by
  calc (2 : ℝ)⁻¹ * √2 = (2 : ℝ)⁻¹ * ((√2)⁻¹ * 2) := by rw [inv_sqrt_two_mul_two]
    _ = ((2 : ℝ)⁻¹ * 2) * (√2)⁻¹ := by ring
    _ = (√2)⁻¹ := by norm_num

private lemma inv_sqrt_two_mul_sqrt_two_mul (c : ℝ) : (√2)⁻¹ * √(2 * c) = √c := by
  rw [Real.sqrt_mul zero_le_two c, ← mul_assoc, inv_mul_cancel₀ sqrt_two_ne_zero, one_mul]

private lemma norm_inv_sqrt_two_smul_sq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : X) : ‖(√2)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
    inv_pow, Real.sq_sqrt zero_le_two]
  ring

private lemma norm_sqrt_two_smul {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : X) : ‖√2 • x‖ = √2 * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

private lemma rotOp_neg_pi_div_four_diag_self {X : Type*} [AddCommGroup X] [Module ℝ X] (x : X) :
    rotOp X (-(Real.pi / 4)) (x, x) = (√2 • x, 0) := by
  rw [rotOp_neg_pi_div_four_apply]
  ext
  · calc (√2)⁻¹ • (x + x) = ((√2)⁻¹ * 2) • x := by module
      _ = √2 • x := by rw [inv_sqrt_two_mul_two]
  · simp [neg_add_cancel]

private lemma rotOp_neg_pi_div_four_anti_diag {X : Type*} [AddCommGroup X] [Module ℝ X] (x : X) :
    rotOp X (-(Real.pi / 4)) (x, -x) = (0, -(√2 • x)) := by
  rw [rotOp_neg_pi_div_four_apply]
  ext
  · simp [add_neg_cancel]
  · calc (√2)⁻¹ • (-x + -x) = -(((√2)⁻¹ * 2) • x) := by module
      _ = -(√2 • x) := by rw [inv_sqrt_two_mul_two]

private lemma rotOp_pi_div_four_secular_point {X : Type*} [AddCommGroup X] [Module ℝ X]
    {lam : ℝ} (h1p : 1 + lam ≠ 0) (h1m : 1 - lam ≠ 0) (x₀ y₀ : X) :
    rotOp X (Real.pi / 4)
      ((1 + lam)⁻¹ • ((√2)⁻¹ • (x₀ + y₀)), (1 - lam)⁻¹ • ((√2)⁻¹ • (-x₀ + y₀))) =
      ((1 - lam ^ 2)⁻¹ • (x₀ - lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ - lam • x₀)) := by
  have h1sq : 1 - lam ^ 2 ≠ 0 := by
    rw [show 1 - lam ^ 2 = (1 + lam) * (1 - lam) by ring]
    exact mul_ne_zero h1p h1m
  have hc_plus : (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) + (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹) =
      (1 - lam ^ 2)⁻¹ := by
    have hs : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := inv_sqrt_two_mul_self
    calc (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) + (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)
        = ((√2)⁻¹ * (√2)⁻¹) * ((1 + lam)⁻¹ + (1 - lam)⁻¹) := by ring
      _ = (2 : ℝ)⁻¹ * ((1 + lam)⁻¹ + (1 - lam)⁻¹) := by rw [hs]
      _ = (1 - lam ^ 2)⁻¹ := by field_simp [h1p, h1m, h1sq]; ring
  have hc_minus : (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) - (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹) =
      -lam * (1 - lam ^ 2)⁻¹ := by
    have hs : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := inv_sqrt_two_mul_self
    calc (√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) - (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)
        = ((√2)⁻¹ * (√2)⁻¹) * ((1 + lam)⁻¹ - (1 - lam)⁻¹) := by ring
      _ = (2 : ℝ)⁻¹ * ((1 + lam)⁻¹ - (1 - lam)⁻¹) := by rw [hs]
      _ = -lam * (1 - lam ^ 2)⁻¹ := by field_simp [h1p, h1m, h1sq]; ring
  rw [rotOp_pi_div_four_apply]
  ext
  · simp only [smul_sub, smul_add, smul_neg, smul_smul]
    calc ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹)) • x₀ + ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹)) • y₀ -
          (-(((√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • x₀) +
            ((√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • y₀)
        = ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) + (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • x₀ +
            ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) - (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • y₀ := by
          module
      _ = (1 - lam ^ 2)⁻¹ • x₀ - ((1 - lam ^ 2)⁻¹ * lam) • y₀ := by
          rw [hc_plus, hc_minus, neg_mul, neg_smul, mul_comm lam]; abel
  · simp only [smul_sub, smul_add, smul_neg, smul_smul]
    calc ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹)) • x₀ + ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹)) • y₀ +
          (-(((√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • x₀) +
            ((√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • y₀)
        = ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) + (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • y₀ +
            ((√2)⁻¹ * ((1 + lam)⁻¹ * (√2)⁻¹) - (√2)⁻¹ * ((1 - lam)⁻¹ * (√2)⁻¹)) • x₀ := by
          module
      _ = (1 - lam ^ 2)⁻¹ • y₀ - ((1 - lam ^ 2)⁻¹ * lam) • x₀ := by
          rw [hc_plus, hc_minus, neg_mul, neg_smul, mul_comm lam]; abel

end Helpers

/-! ### Theorem 4.1: Projections onto $C_\gamma$ when $\gamma > 0$ -/

section PositiveGammaBilinear

/-- Closed-form projection onto $C_\gamma$ ($\gamma > 0$) when $x_0 \neq \pm y_0$:
$P_{C_\gamma}(x_0, y_0) = \{((1 - \lambda^2)^{-1}(x_0 - \lambda y_0),
(1 - \lambda^2)^{-1}(y_0 - \lambda x_0))\}$, where $\lambda \in (-1, 1)$ is the unique root of
the secular equation $H(\lambda) = 0$. -/
theorem projSet_bilinearSet_pos_of_ne_pm {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {x₀ y₀ : X}
    (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    projSet (bilinearSet γ) (x₀, y₀) =
      {let lam := secularRoot (2 * ⟪x₀, y₀⟫_ℝ) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) γ;
       ((1 - lam ^ 2)⁻¹ • (x₀ - lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ - lam • x₀))} := by
  let u₀ : X := (√2)⁻¹ • (x₀ + y₀)
  let v₀ : X := (√2)⁻¹ • (-x₀ + y₀)
  have hu₀ : u₀ ≠ 0 := by
    intro h0
    have hsum : x₀ + y₀ = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero sqrt_two_ne_zero)
    exact hne_neg (eq_neg_of_add_eq_zero_left hsum)
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hdiff : -x₀ + y₀ = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero sqrt_two_ne_zero)
    exact hne_pos (neg_add_eq_zero.mp hdiff)
  have hp_eq : ‖u₀‖ ^ 2 - ‖v₀‖ ^ 2 = 2 * ⟪x₀, y₀⟫_ℝ := by
    dsimp only [u₀, v₀]
    rw [norm_inv_sqrt_two_smul_sq, norm_inv_sqrt_two_smul_sq, norm_add_sq_real,
      norm_add_sq_real (-x₀) y₀, norm_neg, inner_neg_left]
    linarith
  have hq_eq : ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 = ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 := by
    dsimp only [u₀, v₀]
    rw [norm_inv_sqrt_two_smul_sq, norm_inv_sqrt_two_smul_sq, norm_add_sq_real,
      norm_add_sq_real (-x₀) y₀, norm_neg, inner_neg_left]
    linarith
  have hpq : |2 * ⟪x₀, y₀⟫_ℝ| < ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 := by
    rw [← hp_eq, ← hq_eq]
    exact abs_lt.mpr
      ⟨by linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₀)],
       by linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₀)]⟩
  obtain ⟨hlam_ioo, _⟩ := secularRoot_spec hpq γ
  have h1p : 1 + secularRoot (2 * ⟪x₀, y₀⟫_ℝ) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) γ ≠ 0 := by
    linarith [hlam_ioo.1]
  have h1m : 1 - secularRoot (2 * ⟪x₀, y₀⟫_ℝ) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) γ ≠ 0 := by
    linarith [hlam_ioo.2]
  rw [projSet_bilinearSet_eq_rotOp, rotOp_neg_pi_div_four_apply]
  change rotOp X (Real.pi / 4) '' projSet (hyperbolaSet γ) (u₀, v₀) = _
  rw [projSet_hyperbolaSet_pos_of_ne_zero hγ hu₀ hv₀, Set.image_singleton]
  simp only [hp_eq, hq_eq]
  exact congrArg Set.singleton (rotOp_pi_div_four_secular_point h1p h1m x₀ y₀)

/-- Closed-form projection onto $C_\gamma$ ($\gamma > 0$) along the anti-diagonal $(x_0, -x_0)$:
$P_{C_\gamma}(x_0, -x_0) = \{(\frac{1}{2} x_0 + \frac{1}{\sqrt{2}} u,
-\frac{1}{2} x_0 + \frac{1}{\sqrt{2}} u) \mid \|u\|^2 = 2\gamma + \frac{1}{2}\|x_0\|^2\}$. -/
theorem projSet_bilinearSet_pos_neg_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) (x₀ : X) :
    projSet (bilinearSet γ) (x₀, -x₀) =
      {p : X × X | ∃ u : X, ‖u‖ ^ 2 = 2 * γ + ‖x₀‖ ^ 2 / 2 ∧
        p = ((2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • u, -((2 : ℝ)⁻¹ • x₀) + (√2)⁻¹ • u)} := by
  have hnorm_sq : ‖-(√2 • x₀)‖ ^ 2 / 4 = ‖x₀‖ ^ 2 / 2 := by
    rw [norm_neg, norm_sqrt_two_smul, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hhalf : (2 : ℝ)⁻¹ • (-(√2 • x₀)) = -((√2)⁻¹ • x₀) := by
    calc (2 : ℝ)⁻¹ • (-(√2 • x₀)) = -(((2 : ℝ)⁻¹ * √2) • x₀) := by module
      _ = -((√2)⁻¹ • x₀) := by rw [half_mul_sqrt_two]
  rw [projSet_bilinearSet_eq_rotOp, rotOp_neg_pi_div_four_anti_diag,
    projSet_hyperbolaSet_pos_zero_left hγ]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, hnorm_sq, hhalf]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨rfl, hu⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [rotOp_pi_div_four_apply]
    ext
    · calc (√2)⁻¹ • (u - -((√2)⁻¹ • x₀))
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ + (√2)⁻¹ • u := by module
        _ = (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • u := by rw [inv_sqrt_two_mul_self]
    · calc (√2)⁻¹ • (u + -((√2)⁻¹ • x₀))
          = -(((√2)⁻¹ * (√2)⁻¹) • x₀) + (√2)⁻¹ • u := by module
        _ = -((2 : ℝ)⁻¹ • x₀) + (√2)⁻¹ • u := by rw [inv_sqrt_two_mul_self]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(u, -((√2)⁻¹ • x₀)), ⟨rfl, hu⟩, ?_⟩
    rw [rotOp_pi_div_four_apply]
    ext
    · calc (√2)⁻¹ • (u - -((√2)⁻¹ • x₀))
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ + (√2)⁻¹ • u := by module
        _ = (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • u := by rw [inv_sqrt_two_mul_self]
    · calc (√2)⁻¹ • (u + -((√2)⁻¹ • x₀))
          = -(((√2)⁻¹ * (√2)⁻¹) • x₀) + (√2)⁻¹ • u := by module
        _ = -((2 : ℝ)⁻¹ • x₀) + (√2)⁻¹ • u := by rw [inv_sqrt_two_mul_self]

/-- Closed-form projection onto $C_\gamma$ ($\gamma > 0$) along the diagonal $(x_0, x_0)$ when
$\|x_0\| \ge 2\sqrt{\gamma}$:
$P_{C_\gamma}(x_0, x_0) = \{(\frac{1}{2} x_0 - \frac{1}{\sqrt{2}} v,
\frac{1}{2} x_0 + \frac{1}{\sqrt{2}} v) \mid \|v\|^2 = \frac{1}{2}\|x_0\|^2 - 2\gamma\}$. -/
theorem projSet_bilinearSet_pos_self_of_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {x₀ : X} (hx₀ : 2 * √γ ≤ ‖x₀‖) :
    projSet (bilinearSet γ) (x₀, x₀) =
      {p : X × X | ∃ v : X, ‖v‖ ^ 2 = ‖x₀‖ ^ 2 / 2 - 2 * γ ∧
        p = ((2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • v, (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • v)} := by
  have hge' : 2 * √(2 * γ) ≤ ‖√2 • x₀‖ := by
    rw [norm_sqrt_two_smul, Real.sqrt_mul zero_le_two γ]
    nlinarith [Real.sqrt_nonneg 2]
  have hnorm_sq : ‖√2 • x₀‖ ^ 2 / 4 = ‖x₀‖ ^ 2 / 2 := by
    rw [norm_sqrt_two_smul, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hhalf : (2 : ℝ)⁻¹ • (√2 • x₀) = (√2)⁻¹ • x₀ := by
    calc (2 : ℝ)⁻¹ • (√2 • x₀) = ((2 : ℝ)⁻¹ * √2) • x₀ := by module
      _ = (√2)⁻¹ • x₀ := by rw [half_mul_sqrt_two]
  rw [projSet_bilinearSet_eq_rotOp, rotOp_neg_pi_div_four_diag_self,
    projSet_hyperbolaSet_pos_zero_right_of_ge hγ hge']
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, hnorm_sq, hhalf]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [rotOp_pi_div_four_apply]
    ext
    · calc (√2)⁻¹ • ((√2)⁻¹ • x₀ - v)
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ - (√2)⁻¹ • v := by module
        _ = (2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • v := by rw [inv_sqrt_two_mul_self]
    · calc (√2)⁻¹ • ((√2)⁻¹ • x₀ + v)
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ + (√2)⁻¹ • v := by module
        _ = (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • v := by rw [inv_sqrt_two_mul_self]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨((√2)⁻¹ • x₀, v), ⟨rfl, hv⟩, ?_⟩
    rw [rotOp_pi_div_four_apply]
    ext
    · calc (√2)⁻¹ • ((√2)⁻¹ • x₀ - v)
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ - (√2)⁻¹ • v := by module
        _ = (2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • v := by rw [inv_sqrt_two_mul_self]
    · calc (√2)⁻¹ • ((√2)⁻¹ • x₀ + v)
          = ((√2)⁻¹ * (√2)⁻¹) • x₀ + (√2)⁻¹ • v := by module
        _ = (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • v := by rw [inv_sqrt_two_mul_self]

/-- Closed-form projection onto $C_\gamma$ ($\gamma > 0$) along the diagonal $(x_0, x_0)$ when
$0 < \|x_0\| < 2\sqrt{\gamma}$:
$P_{C_\gamma}(x_0, x_0) = \{(\sqrt{\gamma}\frac{x_0}{\|x_0\|},
\sqrt{\gamma}\frac{x_0}{\|x_0\|})\}$. -/
theorem projSet_bilinearSet_pos_self_of_lt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : 0 < γ) {x₀ : X}
    (hx₀_pos : 0 < ‖x₀‖) (hx₀_lt : ‖x₀‖ < 2 * √γ) :
    projSet (bilinearSet γ) (x₀, x₀) = {((√γ / ‖x₀‖) • x₀, (√γ / ‖x₀‖) • x₀)} := by
  have hpos' : 0 < ‖√2 • x₀‖ := by
    rw [norm_sqrt_two_smul]
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) hx₀_pos
  have hlt' : ‖√2 • x₀‖ < 2 * √(2 * γ) := by
    rw [norm_sqrt_two_smul, Real.sqrt_mul zero_le_two γ]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hcoeff : (√2)⁻¹ * (√(2 * γ) / ‖√2 • x₀‖ * √2) = √γ / ‖x₀‖ := by
    rw [norm_sqrt_two_smul]
    have hmul : (√2)⁻¹ * √(2 * γ) = √γ := inv_sqrt_two_mul_sqrt_two_mul γ
    calc (√2)⁻¹ * (√(2 * γ) / (√2 * ‖x₀‖) * √2)
        = ((√2)⁻¹ * √(2 * γ)) / ‖x₀‖ * (√2 * (√2)⁻¹) := by ring
      _ = √γ / ‖x₀‖ := by rw [hmul, mul_inv_cancel₀ sqrt_two_ne_zero, mul_one]
  rw [projSet_bilinearSet_eq_rotOp, rotOp_neg_pi_div_four_diag_self,
    projSet_hyperbolaSet_pos_zero_right_of_lt hγ hpos' hlt', Set.image_singleton,
    rotOp_pi_div_four_apply]
  simp only [sub_zero, add_zero, smul_smul, hcoeff]

end PositiveGammaBilinear

/-! ### Theorem 5.1: Projections onto $\tilde{C}_\gamma$ when $\gamma < 0$ -/

section NegativeGammaHyperbola

/-- Closed-form projection onto $\tilde{C}_\gamma$ ($\gamma < 0$) when $\tilde{u}_0 \neq 0$ and
$\tilde{v}_0 \neq 0$:
$P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0) = \{((1 - \lambda)^{-1}\tilde{u}_0,
(1 + \lambda)^{-1}\tilde{v}_0)\}$, where $\lambda \in (-1, 1)$ is the unique root of
$H(\lambda) = 0$. -/
theorem projSet_hyperbolaSet_neg_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {u₀ v₀ : X} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    projSet (hyperbolaSet γ) (u₀, v₀) =
      {let lam := secularRoot (‖v₀‖ ^ 2 - ‖u₀‖ ^ 2) (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) (-γ);
       ((1 - lam)⁻¹ • u₀, (1 + lam)⁻¹ • v₀)} := by
  rw [projSet_hyperbolaSet_neg_eq, swapLinearEquiv_apply,
    projSet_hyperbolaSet_pos_of_ne_zero (neg_pos.mpr hγ) hv₀ hu₀, Set.image_singleton,
    swapLinearEquiv_apply]
  simp only [add_comm (‖v₀‖ ^ 2)]

/-- Closed-form projection onto $\tilde{C}_\gamma$ ($\gamma < 0$) when $\tilde{v}_0 = 0$:
$P_{\tilde{C}_\gamma}(\tilde{u}_0, 0) = \{(\frac{1}{2}\tilde{u}_0, \tilde{v}) \mid
\|\tilde{v}\|^2 = \frac{1}{4}\|\tilde{u}_0\|^2 - 2\gamma\}$. -/
theorem projSet_hyperbolaSet_neg_zero_right {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) (u₀ : X) :
    projSet (hyperbolaSet γ) (u₀, 0) =
      {p : X × X | p.1 = (2 : ℝ)⁻¹ • u₀ ∧ ‖p.2‖ ^ 2 = ‖u₀‖ ^ 2 / 4 - 2 * γ} := by
  rw [projSet_hyperbolaSet_neg_eq, swapLinearEquiv_apply,
    projSet_hyperbolaSet_pos_zero_left (neg_pos.mpr hγ) u₀]
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, swapLinearEquiv_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨rfl, ha⟩, rfl, rfl⟩
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨(v, (2 : ℝ)⁻¹ • u₀), ⟨rfl, by linarith⟩, rfl, rfl⟩

/-- Closed-form projection onto $\tilde{C}_\gamma$ ($\gamma < 0$) when $\tilde{u}_0 = 0$ and
$\|\tilde{v}_0\| \ge 2\sqrt{2(-\gamma)}$:
$P_{\tilde{C}_\gamma}(0, \tilde{v}_0) = \{(\tilde{u}, \frac{1}{2}\tilde{v}_0) \mid
\|\tilde{u}\|^2 = \frac{1}{4}\|\tilde{v}_0\|^2 + 2\gamma\}$. -/
theorem projSet_hyperbolaSet_neg_zero_left_of_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {v₀ : X} (hv₀ : 2 * √(2 * (-γ)) ≤ ‖v₀‖) :
    projSet (hyperbolaSet γ) (0, v₀) =
      {p : X × X | p.2 = (2 : ℝ)⁻¹ • v₀ ∧ ‖p.1‖ ^ 2 = ‖v₀‖ ^ 2 / 4 + 2 * γ} := by
  rw [projSet_hyperbolaSet_neg_eq, swapLinearEquiv_apply,
    projSet_hyperbolaSet_pos_zero_right_of_ge (neg_pos.mpr hγ) hv₀]
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, swapLinearEquiv_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨rfl, hb⟩, rfl, rfl⟩
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨((2 : ℝ)⁻¹ • v₀, u), ⟨rfl, by linarith⟩, rfl, rfl⟩

/-- Closed-form projection onto $\tilde{C}_\gamma$ ($\gamma < 0$) when $\tilde{u}_0 = 0$ and
$0 < \|\tilde{v}_0\| < 2\sqrt{2(-\gamma)}$:
$P_{\tilde{C}_\gamma}(0, \tilde{v}_0) =
\{(0, \sqrt{2(-\gamma)}\frac{\tilde{v}_0}{\|\tilde{v}_0\|})\}$. -/
theorem projSet_hyperbolaSet_neg_zero_left_of_lt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {v₀ : X}
    (hv₀_pos : 0 < ‖v₀‖) (hv₀_lt : ‖v₀‖ < 2 * √(2 * (-γ))) :
    projSet (hyperbolaSet γ) (0, v₀) = {(0, (√(2 * (-γ)) / ‖v₀‖) • v₀)} := by
  rw [projSet_hyperbolaSet_neg_eq, swapLinearEquiv_apply,
    projSet_hyperbolaSet_pos_zero_right_of_lt (neg_pos.mpr hγ) hv₀_pos hv₀_lt,
    Set.image_singleton, swapLinearEquiv_apply]

end NegativeGammaHyperbola

/-! ### Theorem 5.2: Projections onto $C_\gamma$ when $\gamma < 0$ -/

section NegativeGammaBilinear

/-- Closed-form projection onto $C_\gamma$ ($\gamma < 0$) when $x_0 \neq \pm y_0$:
$P_{C_\gamma}(x_0, y_0) = \{((1 - \lambda^2)^{-1}(x_0 + \lambda y_0),
(1 - \lambda^2)^{-1}(y_0 + \lambda x_0))\}$, where $\lambda \in (-1, 1)$ is the unique root of
$H(\lambda) = 0$. -/
theorem projSet_bilinearSet_neg_of_ne_pm {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {x₀ y₀ : X}
    (hne_pos : x₀ ≠ y₀) (hne_neg : x₀ ≠ -y₀) :
    projSet (bilinearSet γ) (x₀, y₀) =
      {let lam := secularRoot (-(2 * ⟪x₀, y₀⟫_ℝ)) (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) (-γ);
       ((1 - lam ^ 2)⁻¹ • (x₀ + lam • y₀), (1 - lam ^ 2)⁻¹ • (y₀ + lam • x₀))} := by
  have hne_neg' : x₀ ≠ -(-y₀) := by rwa [neg_neg]
  rw [projSet_bilinearSet_neg_eq, negSndLinearEquiv_apply,
    projSet_bilinearSet_pos_of_ne_pm (neg_pos.mpr hγ) hne_neg hne_neg',
    Set.image_singleton, negSndLinearEquiv_apply]
  have hp : 2 * ⟪x₀, -y₀⟫_ℝ = -(2 * ⟪x₀, y₀⟫_ℝ) := by rw [inner_neg_right]; ring
  have hq : ‖x₀‖ ^ 2 + ‖-y₀‖ ^ 2 = ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 := by rw [norm_neg]
  simp only [hp, hq, smul_neg, sub_neg_eq_add]
  refine congrArg Set.singleton (Prod.ext rfl ?_)
  module

/-- Closed-form projection onto $C_\gamma$ ($\gamma < 0$) along the diagonal $(x_0, x_0)$:
$P_{C_\gamma}(x_0, x_0) = \{(\frac{1}{2} x_0 + \frac{1}{\sqrt{2}} u,
\frac{1}{2} x_0 - \frac{1}{\sqrt{2}} u) \mid \|u\|^2 = -2\gamma + \frac{1}{2}\|x_0\|^2\}$. -/
theorem projSet_bilinearSet_neg_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) (x₀ : X) :
    projSet (bilinearSet γ) (x₀, x₀) =
      {p : X × X | ∃ u : X, ‖u‖ ^ 2 = -2 * γ + ‖x₀‖ ^ 2 / 2 ∧
        p = ((2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • u, (2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • u)} := by
  rw [projSet_bilinearSet_neg_eq, negSndLinearEquiv_apply,
    projSet_bilinearSet_pos_neg_self (neg_pos.mpr hγ) x₀]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, negSndLinearEquiv_apply]
  constructor
  · rintro ⟨q, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, by linarith, ?_⟩
    ext <;> module
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • u, -((2 : ℝ)⁻¹ • x₀) + (√2)⁻¹ • u),
      ⟨u, by linarith, rfl⟩, ?_⟩
    ext <;> module

/-- Closed-form projection onto $C_\gamma$ ($\gamma < 0$) along the anti-diagonal $(x_0, -x_0)$
when $\|x_0\| \ge 2\sqrt{-\gamma}$:
$P_{C_\gamma}(x_0, -x_0) = \{(\frac{1}{2} x_0 - \frac{1}{\sqrt{2}} v,
-\frac{1}{2} x_0 - \frac{1}{\sqrt{2}} v) \mid \|v\|^2 = \frac{1}{2}\|x_0\|^2 + 2\gamma\}$. -/
theorem projSet_bilinearSet_neg_neg_self_of_ge {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {x₀ : X} (hx₀ : 2 * √(-γ) ≤ ‖x₀‖) :
    projSet (bilinearSet γ) (x₀, -x₀) =
      {p : X × X | ∃ v : X, ‖v‖ ^ 2 = ‖x₀‖ ^ 2 / 2 + 2 * γ ∧
        p = ((2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • v, -((2 : ℝ)⁻¹ • x₀) - (√2)⁻¹ • v)} := by
  rw [projSet_bilinearSet_neg_eq, negSndLinearEquiv_apply, neg_neg,
    projSet_bilinearSet_pos_self_of_ge (neg_pos.mpr hγ) hx₀]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, negSndLinearEquiv_apply]
  constructor
  · rintro ⟨q, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, by linarith, ?_⟩
    ext <;> module
  · rintro ⟨v, hv, rfl⟩
    refine ⟨((2 : ℝ)⁻¹ • x₀ - (√2)⁻¹ • v, (2 : ℝ)⁻¹ • x₀ + (√2)⁻¹ • v),
      ⟨v, by linarith, rfl⟩, ?_⟩
    ext <;> module

/-- Closed-form projection onto $C_\gamma$ ($\gamma < 0$) along the anti-diagonal $(x_0, -x_0)$
when $0 < \|x_0\| < 2\sqrt{-\gamma}$:
$P_{C_\gamma}(x_0, -x_0) = \{(\sqrt{-\gamma}\frac{x_0}{\|x_0\|},
-\sqrt{-\gamma}\frac{x_0}{\|x_0\|})\}$. -/
theorem projSet_bilinearSet_neg_neg_self_of_lt {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {γ : ℝ} (hγ : γ < 0) {x₀ : X}
    (hx₀_pos : 0 < ‖x₀‖) (hx₀_lt : ‖x₀‖ < 2 * √(-γ)) :
    projSet (bilinearSet γ) (x₀, -x₀) =
      {((√(-γ) / ‖x₀‖) • x₀, -((√(-γ) / ‖x₀‖) • x₀))} := by
  rw [projSet_bilinearSet_neg_eq, negSndLinearEquiv_apply, neg_neg,
    projSet_bilinearSet_pos_self_of_lt (neg_pos.mpr hγ) hx₀_pos hx₀_lt,
    Set.image_singleton, negSndLinearEquiv_apply]

end NegativeGammaBilinear

end Papers.arxiv_2112_02181
