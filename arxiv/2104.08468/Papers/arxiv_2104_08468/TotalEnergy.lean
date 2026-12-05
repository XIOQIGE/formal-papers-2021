module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.Existence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Higher-Order Total Energy and Dissipation Identity

Higher-order total energy $E(t)$ from Section 2.1 (`arXiv:2104.08468`, `main.tex:399-403`),
its Hilbert norm-squared representation, its exact derivative dissipation identity
$\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}t}E(t) + \|u_t(t)\|_{L^2}^2 = 0$, and its non-increasing
monotonicity along strong, `\eqref{eq2}`, and weak Fourier-multiplier solutions.

## Main declarations

- **State energy & Hilbert identity**: `totalEnergyOf`, `totalEnergyOf_def`,
  `totalEnergyOf_eq_norm_sq`.
- **Dissipation identity & monotonicity**: `hasDerivWithinAt_totalEnergyOf`,
  `antitoneOn_totalEnergyOf`, `hasDerivWithinAt_totalEnergyOf_eq2`,
  `antitoneOn_totalEnergyOf_eq2`.
- **Weak-data `plateSolution` total energy**: `totalEnergy`, `totalEnergy_zero`,
  `totalEnergy_antitone`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Higher-order total energy $E(t)$ (`main.tex:401-402`), differential identity
    $\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}t}E(t) + \|u_t(t)\|^2 = 0$ (`main.tex:400`), and
    non-increasing monotonicity (`main.tex:403`): `totalEnergyOf`, `hasDerivWithinAt_totalEnergyOf`,
    `antitoneOn_totalEnergyOf`, `hasDerivWithinAt_totalEnergyOf_eq2`,
    `antitoneOn_totalEnergyOf_eq2`, `totalEnergy`, `totalEnergy_zero`, `totalEnergy_antitone`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_08468

private theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y)]

private theorem eq_neg_sub_of_add_eq_zero {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a + b + c = 0) : a = -b - c := by
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_assoc, add_comm c b, ← add_assoc]
  exact h

/-- Higher-order total energy from Section 2.1 (`main.tex:401-402`):
$E(t) = \|u_t\|_{L^2}^2 + \|L^{1/2} u_t\|_{L^2}^2 + \|L u\|_{L^2}^2 + \|L^{1/2} u\|_{L^2}^2$,
evaluated at state `(u, v) ∈ Y^2 × Y^1`. -/
def totalEnergyOf {n : ℕ} (u : YSpace n 2) (v : YSpace n 1) : ℝ :=
  ‖v.toLp‖ ^ 2 + ‖logLaplacianSqrt v‖ ^ 2 + ‖logLaplacian u‖ ^ 2 +
    ‖logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)‖ ^ 2

/-- Definitional unfolding of `totalEnergyOf`. -/
theorem totalEnergyOf_def {n : ℕ} (u : YSpace n 2) (v : YSpace n 1) :
    totalEnergyOf u v = ‖v.toLp‖ ^ 2 + ‖logLaplacianSqrt v‖ ^ 2 + ‖logLaplacian u‖ ^ 2 +
      ‖logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u)‖ ^ 2 := by
  unfold totalEnergyOf
  rfl

/-- Norm-squared Hilbert formula:
$E(u, v) = (2\pi)^{-n} (\|v\|_{Y^1}^2 + \|L^{1/2} u\|_{Y^1}^2)$. -/
theorem totalEnergyOf_eq_norm_sq {n : ℕ} (u : YSpace n 2) (v : YSpace n 1) :
    totalEnergyOf u v =
      ((2 * Real.pi) ^ n)⁻¹ * (‖v‖ ^ 2 + ‖logLaplacianSqrtToY1 u‖ ^ 2) := by
  unfold totalEnergyOf
  rw [mul_add, inv_two_pi_pow_mul_norm_sq_ySpace_one v,
    inv_two_pi_pow_mul_norm_sq_logLaplacianSqrtToY1 u]
  ring

/-- Higher-order energy dissipation identity (`main.tex:400`): along any strong solution
$(u, u', u'')$ of `\eqref{eqn}`,
$\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}t} E(t) = -\|u_t(t)\|_{L^2}^2$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_totalEnergyOf {n : ℕ} {u : ℝ → YSpace n 3} {u' : ℝ → YSpace n 2}
    {u'' : ℝ → YSpace n 1}
    (hdu : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (u' t) (Set.Ici 0) t)
    (hdu' : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s))
        (u'' t) (Set.Ici 0) t)
    (hpde : ∀ t : ℝ, 0 ≤ t →
      (u'' t).toLp + logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u t)) +
        invOneAddLogLaplacian (u' t).toLp = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s)))
      (-‖(u' t).toLp‖ ^ 2) (Set.Ici 0) t := by
  have hdv := (hdu' t ht).norm_sq
  have hdw :=
    (((logLaplacianSqrtToY1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hdu t ht)).norm_sq)
  have hsum := (hdv.add hdw).const_mul (((2 * Real.pi) ^ n)⁻¹ * (1 / 2 : ℝ))
  have hfun : (fun s ↦ ((2 * Real.pi) ^ n)⁻¹ * (1 / 2 : ℝ) *
      (‖YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s)‖ ^ 2 +
        ‖logLaplacianSqrtToY1 (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))‖ ^ 2)) =
      fun s ↦ (1 / 2 : ℝ) * totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s)) := by
    ext s; rw [totalEnergyOf_eq_norm_sq]; ring
  have hder : ((2 * Real.pi) ^ n)⁻¹ * (1 / 2 : ℝ) *
      (2 * ⟪YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' t), u'' t⟫_ℝ +
        2 * ⟪logLaplacianSqrtToY1 (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u t)),
          logLaplacianSqrtToY1 (u' t)⟫_ℝ) = -‖(u' t).toLp‖ ^ 2 := by
    rw [← inner_ySpace_one_add_logLaplacianSqrtToY1_of_eq
      (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u t)) (u' t)
      (eq_neg_sub_of_add_eq_zero (hpde t ht))]
    ring
  exact hfun ▸ hder ▸ hsum

/-- Non-increasing monotonicity of the total energy $E(t)$ along strong solutions
(`main.tex:403`). -/
theorem antitoneOn_totalEnergyOf {n : ℕ} {u : ℝ → YSpace n 3} {u' : ℝ → YSpace n 2}
    {u'' : ℝ → YSpace n 1}
    (hdu : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (u' t) (Set.Ici 0) t)
    (hdu' : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s))
        (u'' t) (Set.Ici 0) t)
    (hpde : ∀ t : ℝ, 0 ≤ t →
      (u'' t).toLp + logLaplacian (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u t)) +
        invOneAddLogLaplacian (u' t).toLp = 0) :
    AntitoneOn
      (fun s ↦ totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s)))
      (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) (u' s)))
      (-‖(u' t).toLp‖ ^ 2) (Set.Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_totalEnergyOf hdu hdu' hpde ht
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ neg_nonpos.2 (sq_nonneg _))
  intro s hs t ht hst
  linarith [hanti hs ht hst]

/-- Total energy dissipation identity (`main.tex:400`) along solutions of `\eqref{eq2}`. -/
theorem hasDerivWithinAt_totalEnergyOf_eq2 {n : ℕ} {u : ℝ → YSpace n 4} {u' : ℝ → YSpace n 3}
    {u'' : ℝ → YSpace n 2}
    (hdu : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (3 : ℝ) ≤ 4) (u s))
        (u' t) (Set.Ici 0) t)
    (hdu' : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u' s))
        (u'' t) (Set.Ici 0) t)
    (hpde : ∀ t : ℝ, 0 ≤ t →
      oneAddLogLaplacian (u'' t) + logLaplacian (oneAddLogLaplacianToY2 (u t)) +
        (u' t).toLp = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 3) (u' s)))
      (-‖(u' t).toLp‖ ^ 2) (Set.Ici 0) t := by
  have h23 : (2 : ℝ) ≤ 3 := by norm_num
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hd := hasDerivWithinAt_totalEnergyOf
    (u := fun s ↦ YSpace.yIncl (by norm_num : (3 : ℝ) ≤ 4) (u s))
    (u' := fun s ↦ YSpace.yIncl h23 (u' s))
    (u'' := fun s ↦ YSpace.yIncl h12 (u'' s))
    (fun s hs ↦ ((YSpace.yIncl h23).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hdu s hs))
    (fun s hs ↦ ((YSpace.yIncl h12).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hdu' s hs))
    (fun s hs ↦ by
      rw [YSpace.toLp_yIncl, YSpace.toLp_yIncl,
        show YSpace.yIncl h23 (YSpace.yIncl (by norm_num : (3 : ℝ) ≤ 4) (u s)) =
          YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) (u s) from YSpace.ext rfl]
      exact (eq2_pointwise_iff (u s) (u'' s) (u' s).toLp).2 (hpde s hs))
    ht
  simpa only [YSpace.toLp_yIncl,
    show ∀ s, YSpace.yIncl h23 (YSpace.yIncl (by norm_num : (3 : ℝ) ≤ 4) (u s)) =
      YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) (u s) from fun _ ↦ YSpace.ext rfl,
    show ∀ s, YSpace.yIncl h12 (YSpace.yIncl h23 (u' s)) =
      YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 3) (u' s) from fun _ ↦ YSpace.ext rfl] using hd

/-- Monotonicity of total energy $E(t)$ (`main.tex:403`) along solutions of `\eqref{eq2}`. -/
theorem antitoneOn_totalEnergyOf_eq2 {n : ℕ} {u : ℝ → YSpace n 4} {u' : ℝ → YSpace n 3}
    {u'' : ℝ → YSpace n 2}
    (hdu : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (3 : ℝ) ≤ 4) (u s))
        (u' t) (Set.Ici 0) t)
    (hdu' : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 3) (u' s))
        (u'' t) (Set.Ici 0) t)
    (hpde : ∀ t : ℝ, 0 ≤ t →
      oneAddLogLaplacian (u'' t) + logLaplacian (oneAddLogLaplacianToY2 (u t)) +
        (u' t).toLp = 0) :
    AntitoneOn
      (fun s ↦ totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 3) (u' s)))
      (Set.Ici 0) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt
      (fun s ↦ (1 / 2 : ℝ) * totalEnergyOf
        (YSpace.yIncl (by norm_num : (2 : ℝ) ≤ 4) (u s))
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 3) (u' s)))
      (-‖(u' t).toLp‖ ^ 2) (Set.Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_totalEnergyOf_eq2 hdu hdu' hpde ht
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ neg_nonpos.2 (sq_nonneg _))
  intro s hs t ht hst
  linarith [hanti hs ht hst]

private theorem memY_one_plateSolutionDeriv {n : ℕ} (u₀ : YSpace n 2) (u₁ : YSpace n 1)
    {t : ℝ} (ht : 0 ≤ t) :
    MemY 1 (plateSolutionDeriv (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u₀) u₁.toLp ht) := by
  refine ((u₀.memY.const_mul 2).add (u₁.memY.const_mul 2)).mono'
    ((aestronglyMeasurable_shiftedLogWeight_rpow n 1).mul
      ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [coeFn_paperFourierLp_plateSolutionDeriv
    (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u₀) u₁.toLp ht] with ξ hξ
  have hw := (shiftedLogWeight_pos ξ).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hw _) (sq_nonneg _)), hξ,
    YSpace.toLp_yIncl]
  have htri : ‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) t ξ‖ ^ 2 ≤
      2 * (‖(solMult0Deriv t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₀.toLp ξ‖ ^ 2) +
        2 * (‖(solMult1Deriv t ξ : ℂ)‖ ^ 2 * ‖paperFourierLp n u₁.toLp ξ‖ ^ 2) := by
    change ‖(solMult0Deriv t ξ : ℂ) * _ + (solMult1Deriv t ξ : ℂ) * _‖ ^ 2 ≤ _
    simpa only [norm_mul, mul_pow] using
      norm_add_sq_le_two ((solMult0Deriv t ξ : ℂ) * paperFourierLp n u₀.toLp ξ)
        ((solMult1Deriv t ξ : ℂ) * paperFourierLp n u₁.toLp ξ)
  have hM0 : ‖(solMult0Deriv t ξ : ℂ)‖ ^ 2 ≤ shiftedLogWeight ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |solMult0Deriv t ξ| ^ 2 ≤ Real.sqrt (logWeight ξ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_solMult0Deriv_le_sqrt_logWeight ht ξ) 2
      _ = logWeight ξ := Real.sq_sqrt (logWeight_nonneg ξ)
      _ ≤ shiftedLogWeight ξ := logWeight_le_shiftedLogWeight ξ
  have hM1 : ‖(solMult1Deriv t ξ : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_solMult1Deriv_le ht ξ)
  simp only [Pi.add_apply, Real.rpow_two, Real.rpow_one]
  have hA := mul_le_mul_of_nonneg_right (by linarith : 2 * ‖(solMult0Deriv t ξ : ℂ)‖ ^ 2 ≤
    2 * shiftedLogWeight ξ) (mul_nonneg hw (sq_nonneg ‖paperFourierLp n u₀.toLp ξ‖))
  have hB := mul_le_mul_of_nonneg_right (by linarith : 2 * ‖(solMult1Deriv t ξ : ℂ)‖ ^ 2 ≤ 2 * 1)
    (mul_nonneg hw (sq_nonneg ‖paperFourierLp n u₁.toLp ξ‖))
  have hC := mul_le_mul_of_nonneg_left htri hw
  linarith

/-- Higher-order total energy $E(t)$ (`main.tex:401-402`) evaluated along the Fourier-multiplier
solution `plateSolution` for weak energy data $(u_0, u_1) \in X = Y^2 \times Y^1$. -/
def totalEnergy {n : ℕ} (u₀ : YSpace n 2) (u₁ : YSpace n 1) {t : ℝ} (ht : 0 ≤ t) : ℝ :=
  totalEnergyOf
    ⟨plateSolution u₀.toLp u₁.toLp t,
      memY_plateSolution ht u₀.memY (by simpa [show (2 : ℝ) - 1 = 1 by ring] using u₁.memY)⟩
    ⟨plateSolutionDeriv (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u₀) u₁.toLp ht,
      memY_one_plateSolutionDeriv u₀ u₁ ht⟩

/-- Initial higher-order total energy formula `totalEnergy u₀ u₁ le_rfl = totalEnergyOf u₀ u₁`. -/
theorem totalEnergy_zero {n : ℕ} (u₀ : YSpace n 2) (u₁ : YSpace n 1) :
    totalEnergy u₀ u₁ (le_refl 0) = totalEnergyOf u₀ u₁ := by
  unfold totalEnergy
  congr 1 <;> exact YSpace.ext (by simp [plateSolution_zero, plateSolutionDeriv_zero])

private theorem totalEnergy_fourier_rep {n : ℕ} (u₀ : YSpace n 2) (u₁ : YSpace n 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ shiftedLogWeight ξ *
      (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2 +
        logWeight ξ *
          ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2)) ∧
    (2 * Real.pi) ^ n * totalEnergy u₀ u₁ hτ =
      ∫ ξ : EuclideanSpace ℝ (Fin n), shiftedLogWeight ξ *
        (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2 +
          logWeight ξ *
            ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2) := by
  let uτ : YSpace n 2 := ⟨plateSolution u₀.toLp u₁.toLp τ,
    memY_plateSolution hτ u₀.memY (by simpa [show (2 : ℝ) - 1 = 1 by ring] using u₁.memY)⟩
  let vτ : YSpace n 1 := ⟨plateSolutionDeriv
    (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u₀) u₁.toLp hτ,
    memY_one_plateSolutionDeriv u₀ u₁ hτ⟩
  have hae : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      shiftedLogWeight ξ ^ (1 : ℝ) * ‖paperFourierLp n vτ.toLp ξ‖ ^ 2 +
        shiftedLogWeight ξ ^ (1 : ℝ) *
          ‖paperFourierLp n (logLaplacianSqrtToY1 uτ).toLp ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ shiftedLogWeight ξ *
        (‖fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2 +
          logWeight ξ *
            ‖fourierSol (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ‖ ^ 2) := by
    filter_upwards [coeFn_paperFourierLp_plateSolutionDeriv
        (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) u₀) u₁.toLp hτ,
      coeFn_paperFourierLp_logLaplacianSqrt (YSpace.yIncl (by norm_num : (1 : ℝ) ≤ 2) uτ),
      coeFn_paperFourierLp_plateSolution u₀.toLp u₁.toLp τ] with ξ hv hL hu
    rw [Real.rpow_one, toLp_logLaplacianSqrtToY1, hL, YSpace.toLp_yIncl, hu, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (logWeight_nonneg ξ)]
    have hv' : paperFourierLp n vτ.toLp ξ =
        fourierSolDeriv (paperFourierLp n u₀.toLp ξ) (paperFourierLp n u₁.toLp ξ) τ ξ := by
      simpa [vτ, YSpace.toLp_yIncl] using hv
    rw [hv']
    ring
  have hint := (vτ.memY.add (logLaplacianSqrtToY1 uτ).memY).congr hae
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  have hE : totalEnergy u₀ u₁ hτ =
      ((2 * Real.pi) ^ n)⁻¹ * (‖vτ‖ ^ 2 + ‖logLaplacianSqrtToY1 uτ‖ ^ 2) := by
    unfold totalEnergy
    exact totalEnergyOf_eq_norm_sq uτ vτ
  refine ⟨hint, ?_⟩
  rw [hE, mul_inv_cancel_left₀ hpi.ne', YSpace.norm_sq_eq_yNormSq,
    YSpace.norm_sq_eq_yNormSq, yNormSq_def, yNormSq_def,
    ← integral_add vτ.memY (logLaplacianSqrtToY1 uτ).memY]
  exact integral_congr_ae hae

/-- Monotonicity of `totalEnergy` along `plateSolution` for all $(u_0, u_1) \in Y^2 \times Y^1$
and $0 \le s \le t$ (`main.tex:403`). -/
theorem totalEnergy_antitone {n : ℕ} (u₀ : YSpace n 2) (u₁ : YSpace n 1) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    totalEnergy u₀ u₁ (le_trans hs hst) ≤ totalEnergy u₀ u₁ hs := by
  have ht : 0 ≤ t := le_trans hs hst
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  obtain ⟨hint_t, hrep_t⟩ := totalEnergy_fourier_rep u₀ u₁ ht
  obtain ⟨hint_s, hrep_s⟩ := totalEnergy_fourier_rep u₀ u₁ hs
  have hle : (2 * Real.pi) ^ n * totalEnergy u₀ u₁ ht ≤
      (2 * Real.pi) ^ n * totalEnergy u₀ u₁ hs := by
    rw [hrep_t, hrep_s]
    refine integral_mono hint_t hint_s fun ξ ↦ ?_
    have hE := pointwiseEnergy_antitone (paperFourierLp n u₀.toLp ξ)
      (paperFourierLp n u₁.toLp ξ) ξ hst
    unfold pointwiseEnergy at hE
    dsimp only at hE
    linarith
  exact le_of_mul_le_mul_left hle hpi

end Papers.arxiv_2104_08468
