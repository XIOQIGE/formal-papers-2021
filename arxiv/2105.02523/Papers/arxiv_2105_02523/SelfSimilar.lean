module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léonard Dekens, Florian Lavigne, "Front
   propagation of a sexual population with evolution of dispersion: a formal analysis",
   arXiv:2105.02523, https://arxiv.org/abs/2105.02523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.DyadicMidpoint
public import Papers.arxiv_2105_02523.Model

/-!
# Self-Similar Hopf–Cole Transformation and Asymptotic Limit Equation (`arXiv:2105.02523`)

Formalization of Sections 4.1 and 4.2 of Dekens and Lavigne, *Front propagation of a sexual
population with evolution of dispersion: a formal analysis*
(`main.tex`, lines 379–557): self-similar Hopf–Cole transform, PDE
equivalence, uniform little-$o$, quadratic leading profile and variance selection, 1D/2D Laplace
method limits, and asymptotic limit equation.

## Main declarations (all in `namespace Papers.arxiv_2105_02523`)

* **Hopf–Cole & PDE equivalence**: `hopfColeDensity`, `hopfColeLogProfile`, `hopfColePopSize`,
  `hopfColeReprodIntegral`, `IsHopfColePDESolutionAt`, `IsHopfColePDESolution`,
  `isRescaledPDESolutionAt_hopfColeDensity_of_isHopfColePDESolutionAt`,
  `isHopfColePDESolutionAt_iff_isRescaledPDESolutionAt`,
  `isHopfColePDESolution_iff_isRescaledPDESolution`, `IsUniformLittleO`,
  `isUniformLittleO_iff_tendsto_sSup`.
* **Quadratic profile & variance selection**: `quadraticProfile`, `reprodPhase0`, `reprodPhase1`,
  `reprodPhase0_quadraticProfile_eq`, `reprodPhase0_quadraticProfile_zoom`,
  `quadraticSaddleForm_eq_sum_sq`, `quadraticSaddleForm_pos_of_ne`,
  `reprodPhase0_quadraticProfile_add_le_zero`, `isLUB_reprodPhase0_quadraticProfile`,
  `isLUB_reprodPhase0_general_quadratic_iff`.
* **Laplace limits & asymptotic equation**: `integral_gaussian_denominator_prefactor`,
  `integral_gaussian_numerator_prefactor`, `tendsto_laplace_denominator`,
  `tendsto_laplace_numerator`, `tendsto_hopfColeReprodIntegral`,
  `tendsto_hopfColePopSize_of_eq_zero`, `tendsto_hopfColePopSize_of_pos`,
  `popSize_normalization_iff`, `asymptoticLHS`, `asymptoticPoly`, `SatisfiesAsymptoticLimitEqAt`,
  and positive/negative witnesses.

## Source correspondence

* `main.tex`: Hopf–Cole transform
  `` and PDE `` (lines 391–410);
  uniform $o_{\epsilon \to 0}(\epsilon^p)$ (lines 413–418); quadratic profile
  `` and saddle-point condition ``
  (lines 431–520); Laplace limits and asymptotic equation
  `` (lines 506–567).

## Formalization Notes

* `main.tex` line 394 writes $t \ge 0$ and $\eta \ge e^{-s/2}$,
  whereas $s(t) = \log t$ ranges over $\mathbb{R}$ for $t > 0$ and the rescaled PDE is posed on
  $\theta > 1$ ($\eta > e^{-s/2}$). `IsHopfColePDESolution` quantifies over `s y : ℝ` and
  `η > Real.exp (-s / 2)`.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2105_02523

/-! ### 1. Self-Similar Hopf–Cole Transformation and PDE Equivalence -/

/-- Self-similar Hopf–Cole density
$f(t, x, \theta) = \exp(-t\,u(\log t, t^{-5/4} x, t^{-1/2} \theta))$. -/
noncomputable def hopfColeDensity (u : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  Real.exp (-t * u (Real.log t) (t ^ (-(5 : ℝ) / 4) * x) (t ^ (-(1 : ℝ) / 2) * θ))

theorem hopfColeDensity_def (u : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : hopfColeDensity u t x θ =
    Real.exp (-t * u (Real.log t) (t ^ (-(5 : ℝ) / 4) * x) (t ^ (-(1 : ℝ) / 2) * θ)) := by rfl

/-- `hopfColeDensity` is strictly positive everywhere. -/
theorem hopfColeDensity_pos (u : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : 0 < hopfColeDensity u t x θ :=
  Real.exp_pos _

private lemma exp_add_eq_one {a b : ℝ} (h : a + b = 0) : Real.exp a * Real.exp b = 1 := by
  rw [← Real.exp_add, h, Real.exp_zero]

private lemma exp_neg_mul_exp (p s z : ℝ) : (Real.exp s) ^ (-p) * (Real.exp (p * s) * z) = z := by
  rw [← Real.exp_mul, ← mul_assoc, exp_add_eq_one (by ring), one_mul]

private lemma rpow_cancel_mul {t p : ℝ} (ht : 0 < t) (z : ℝ) :
    Real.exp (p * Real.log t) * (t ^ (-p) * z) = z := by
  rw [mul_comm p (Real.log t), ← Real.rpow_def_of_pos ht, ← mul_assoc, ← Real.rpow_add ht,
    add_neg_cancel, Real.rpow_zero, one_mul]

/-- Evaluation of `hopfColeDensity` at `(e^s, e^{5s/4} y, e^{s/2} η)`. -/
@[simp, grind =] theorem hopfColeDensity_exp (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) =
      Real.exp (-Real.exp s * u s y η) := by
  rw [hopfColeDensity_def, Real.log_exp, show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring,
    show 5 * s / 4 = (5 : ℝ) / 4 * s by ring, exp_neg_mul_exp,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, show s / 2 = (1 : ℝ) / 2 * s by ring,
    exp_neg_mul_exp]

/-- Inverse self-similar Hopf–Cole map recovering `u(s, y, η)` from `f`. -/
noncomputable def hopfColeLogProfile (f : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) : ℝ :=
  -Real.log (f (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η)) / Real.exp s

theorem hopfColeLogProfile_def (f : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    hopfColeLogProfile f s y η = -Real.log (f (Real.exp s) (Real.exp (5 * s / 4) * y)
      (Real.exp (s / 2) * η)) / Real.exp s := by rfl

/-- `hopfColeLogProfile` is an unconditional left inverse to `hopfColeDensity`. -/
@[simp, grind =] theorem hopfColeLogProfile_hopfColeDensity (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    hopfColeLogProfile (hopfColeDensity u) s y η = u s y η := by
  rw [hopfColeLogProfile_def, hopfColeDensity_exp, Real.log_exp]
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'; field_simp

/-- Pointwise right inverse identity for `0 < t` and `0 < f t x θ`. -/
theorem hopfColeDensity_hopfColeLogProfile {f : ℝ → ℝ → ℝ → ℝ} {t x θ : ℝ}
    (ht : 0 < t) (hf : 0 < f t x θ) :
    hopfColeDensity (hopfColeLogProfile f) t x θ = f t x θ := by
  rw [hopfColeDensity_def, hopfColeLogProfile_def, Real.exp_log ht,
    show 5 * Real.log t / 4 = ((5 : ℝ) / 4) * Real.log t by ring,
    show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, rpow_cancel_mul ht x,
    show Real.log t / 2 = ((1 : ℝ) / 2) * Real.log t by ring,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, rpow_cancel_mul ht θ,
    show -t * (-Real.log (f t x θ) / t) = Real.log (f t x θ) by field_simp [ht.ne']]
  exact Real.exp_log hf

/-- Local population size $\varrho_u(s, y)$ in self-similar Hopf–Cole variables. -/
noncomputable def hopfColePopSize (u : ℝ → ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  Real.exp (s / 2) * ∫ η in Set.Ioi (Real.exp (-s / 2)), Real.exp (-Real.exp s * u s y η)

theorem hopfColePopSize_def (u : ℝ → ℝ → ℝ → ℝ) (s y : ℝ) : hopfColePopSize u s y =
    Real.exp (s / 2) * ∫ η in Set.Ioi (Real.exp (-s / 2)), Real.exp (-Real.exp s * u s y η) := by
  rfl

/-- `hopfColePopSize` is everywhere nonnegative. -/
theorem hopfColePopSize_nonneg (u : ℝ → ℝ → ℝ → ℝ) (s y : ℝ) : 0 ≤ hopfColePopSize u s y :=
  mul_nonneg (Real.exp_pos _).le <|
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le

private lemma hopfColeDensity_slice_eq (u : ℝ → ℝ → ℝ → ℝ) (s y θ : ℝ) :
    hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) θ =
      Real.exp (-Real.exp s * u s y (Real.exp (-s / 2) * θ)) := by
  rw [hopfColeDensity_def, Real.log_exp, show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring,
    show 5 * s / 4 = (5 : ℝ) / 4 * s by ring, exp_neg_mul_exp, ← Real.exp_mul,
    show s * (-(1 : ℝ) / 2) = -s / 2 by ring]

/-- Trait integrability equivalence on `(1, ∞)` vs `(e^{-s/2}, ∞)`. -/
theorem integrableOn_hopfColeDensity_iff (u : ℝ → ℝ → ℝ → ℝ) (s y : ℝ) :
    IntegrableOn (hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y)) (Set.Ioi 1) ↔
      IntegrableOn (fun η ↦ Real.exp (-Real.exp s * u s y η)) (Set.Ioi (Real.exp (-s / 2))) := by
  rw [show hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) =
    fun θ ↦ Real.exp (-Real.exp s * u s y (Real.exp (-s / 2) * θ))
    from funext (hopfColeDensity_slice_eq u s y)]
  simpa only [mul_one] using integrableOn_Ioi_comp_mul_left_iff
    (fun η ↦ Real.exp (-Real.exp s * u s y η)) 1 (Real.exp_pos (-s / 2))

/-- Exact change-of-variables identity between `rescaledPopSize` and `hopfColePopSize`. -/
theorem rescaledPopSize_hopfColeDensity (u : ℝ → ℝ → ℝ → ℝ) (s y : ℝ) :
    rescaledPopSize (hopfColeDensity u) (Real.exp s) (Real.exp (5 * s / 4) * y) =
      hopfColePopSize u s y := by
  rw [rescaledPopSize_def, hopfColePopSize_def,
    show hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) =
      fun θ ↦ Real.exp (-Real.exp s * u s y (Real.exp (-s / 2) * θ))
      from funext (hopfColeDensity_slice_eq u s y),
    integral_comp_mul_left_Ioi (fun η ↦ Real.exp (-Real.exp s * u s y η)) 1
      (Real.exp_pos (-s / 2)), mul_one, smul_eq_mul, ← Real.exp_neg, neg_div, neg_neg]

/-- Self-similar Hopf–Cole reproduction integral $I[u](s, y, \eta)$. -/
noncomputable def hopfColeReprodIntegral (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) : ℝ :=
  (Real.exp s / (Real.sqrt (2 * Real.pi * lam ^ 2) * hopfColePopSize u s y)) *
    ∫ p in (Set.Ioi (Real.exp (-s / 2))) ×ˢ (Set.Ioi (Real.exp (-s / 2))), Real.exp (Real.exp s *
      (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) + (u s y η - u s y p.1 - u s y p.2)))

theorem hopfColeReprodIntegral_def (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    hopfColeReprodIntegral lam u s y η =
      (Real.exp s / (Real.sqrt (2 * Real.pi * lam ^ 2) * hopfColePopSize u s y)) *
        ∫ p in (Set.Ioi (Real.exp (-s / 2))) ×ˢ (Set.Ioi (Real.exp (-s / 2))), Real.exp (Real.exp s
          * (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) + (u s y η - u s y p.1 - u s y p.2))) :=
  by rfl

@[simp, grind =] theorem hopfColeReprodIntegral_zero_left (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    hopfColeReprodIntegral 0 u s y η = 0 := by simp [hopfColeReprodIntegral_def]

/-- `hopfColeReprodIntegral` is everywhere nonnegative. -/
theorem hopfColeReprodIntegral_nonneg (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    0 ≤ hopfColeReprodIntegral lam u s y η :=
  mul_nonneg (div_nonneg (Real.exp_pos _).le (mul_nonneg (Real.sqrt_nonneg _)
    (hopfColePopSize_nonneg u s y)))
    (setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun _ _ ↦ (Real.exp_pos _).le)

/-- 2D integrability of the `hopfColeReprodIntegral` integrand on `(e^{-s/2}, ∞)^2`. -/
theorem integrableOn_hopfColeReprodIntegrand (lam : ℝ) {u : ℝ → ℝ → ℝ → ℝ} {s y : ℝ} (η : ℝ)
    (hu : IntegrableOn (fun η' ↦ Real.exp (-Real.exp s * u s y η'))
      (Set.Ioi (Real.exp (-s / 2)))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (Real.exp s *
        (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) + (u s y η - u s y p.1 - u s y p.2))))
      ((Set.Ioi (Real.exp (-s / 2))) ×ˢ (Set.Ioi (Real.exp (-s / 2)))) := by
  let g : ℝ → ℝ := fun η' ↦ Real.exp (-Real.exp s * u s y η')
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 * g p.2)
      ((Set.Ioi (Real.exp (-s / 2))) ×ˢ (Set.Ioi (Real.exp (-s / 2)))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hu.mul_prod hu
  have hbdd : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (Real.exp s *
      (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) + u s y η)) * (g p.1 * g p.2))
      ((Set.Ioi (Real.exp (-s / 2))) ×ˢ (Set.Ioi (Real.exp (-s / 2)))) := by
    refine hprod.bdd_mul (c := Real.exp (Real.exp s * u s y η))
      (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hnonpos : -(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    nlinarith [Real.exp_pos s]
  refine hbdd.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioi)
  dsimp only [g]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Exact identity relating `rescaledReprodOp (hopfColeDensity u)` to `hopfColeReprodIntegral`. -/
theorem rescaledReprodOp_hopfColeDensity (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    rescaledReprodOp lam (hopfColeDensity u) (Real.exp s) (Real.exp (5 * s / 4) * y)
        (Real.exp (s / 2) * η) = hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y)
          (Real.exp (s / 2) * η) * hopfColeReprodIntegral lam u s y η := by
  by_cases hlam : lam = 0
  · subst hlam; simp [rescaledReprodOp_def]
  by_cases hint : IntegrableOn (fun η' ↦ Real.exp (-Real.exp s * u s y η'))
      (Set.Ioi (Real.exp (-s / 2)))
  · have h2d_res := integrableOn_segregationKernel_mul_prod lam
      (Real.exp (s / 2) * η) ((integrableOn_hopfColeDensity_iff u s y).mpr hint)
    have h2d_hc := integrableOn_hopfColeReprodIntegrand lam η hint
    rw [Measure.volume_eq_prod] at h2d_res h2d_hc
    rw [rescaledReprodOp_eq, rescaledPopSize_hopfColeDensity, hopfColeReprodIntegral_def,
      hopfColeDensity_exp, Measure.volume_eq_prod, setIntegral_prod _ h2d_res,
      setIntegral_prod _ h2d_hc]
    have hc_pos : 0 < Real.exp (-s / 2) := Real.exp_pos _
    have hc_inv : (Real.exp (-s / 2))⁻¹ = Real.exp (s / 2) := by
      rw [← Real.exp_neg, neg_div, neg_neg]
    have hsq_exp : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoint : ∀ θ₁ θ₂ : ℝ, segregationKernel lam (Real.exp (s / 2) * η - (θ₁ + θ₂) / 2) *
          (hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) θ₁ *
            hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) θ₂) =
        (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * Real.exp (-Real.exp s * u s y η) *
          Real.exp (Real.exp s * (-(η - (Real.exp (-s / 2) * θ₁ + Real.exp (-s / 2) * θ₂) / 2) ^ 2
            / (2 * lam ^ 2) + (u s y η - u s y (Real.exp (-s / 2) * θ₁) -
              u s y (Real.exp (-s / 2) * θ₂)))) := fun θ₁ θ₂ ↦ by
      rw [segregationKernel_def, hopfColeDensity_slice_eq, hopfColeDensity_slice_eq]
      have hid : Real.exp (s / 2) * Real.exp (-s / 2) = 1 := exp_add_eq_one (by ring)
      have harg : Real.exp (s / 2) * η - (θ₁ + θ₂) / 2 = Real.exp (s / 2) *
          (η - (Real.exp (-s / 2) * θ₁ + Real.exp (-s / 2) * θ₂) / 2) := by
        have h1 : Real.exp (s / 2) * (Real.exp (-s / 2) * θ₁) = θ₁ := by
          rw [← mul_assoc, hid, one_mul]
        have h2 : Real.exp (s / 2) * (Real.exp (-s / 2) * θ₂) = θ₂ := by
          rw [← mul_assoc, hid, one_mul]
        linear_combination (h1 + h2) / 2
      rw [harg, mul_pow, show Real.exp (s / 2) ^ 2 = Real.exp s by rw [sq, hsq_exp],
        mul_assoc ((Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹), ← Real.exp_add, ← Real.exp_add,
        mul_assoc ((Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹), ← Real.exp_add]
      congr 2; ring
    simp_rw [hpoint, integral_const_mul]
    have hinner : ∀ θ₁ : ℝ, (∫ θ₂ in Set.Ioi (1 : ℝ), Real.exp (Real.exp s *
          (-(η - (Real.exp (-s / 2) * θ₁ + Real.exp (-s / 2) * θ₂) / 2) ^ 2 / (2 * lam ^ 2) +
            (u s y η - u s y (Real.exp (-s / 2) * θ₁) - u s y (Real.exp (-s / 2) * θ₂))))) =
        Real.exp (s / 2) * ∫ η₂ in Set.Ioi (Real.exp (-s / 2)), Real.exp (Real.exp s *
          (-(η - (Real.exp (-s / 2) * θ₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) +
            (u s y η - u s y (Real.exp (-s / 2) * θ₁) - u s y η₂))) := fun θ₁ ↦ by
      simpa [mul_one, smul_eq_mul, hc_inv] using integral_comp_mul_left_Ioi (fun η₂ ↦
        Real.exp (Real.exp s * (-(η - (Real.exp (-s / 2) * θ₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) +
          (u s y η - u s y (Real.exp (-s / 2) * θ₁) - u s y η₂)))) 1 hc_pos
    simp_rw [hinner, integral_const_mul]
    have houter := integral_comp_mul_left_Ioi
      (fun η₁ ↦ ∫ η₂ in Set.Ioi (Real.exp (-s / 2)), Real.exp (Real.exp s *
        (-(η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) + (u s y η - u s y η₁ - u s y η₂)))) 1 hc_pos
    simp only [mul_one, smul_eq_mul, hc_inv] at houter; rw [houter]
    linear_combination (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * Real.exp (-Real.exp s * u s y η) *
      (∫ η₁ in Set.Ioi (Real.exp (-s / 2)), ∫ η₂ in Set.Ioi (Real.exp (-s / 2)), Real.exp
        (Real.exp s * (-(η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) +
          (u s y η - u s y η₁ - u s y η₂)))) / hopfColePopSize u s y * hsq_exp
  · have hpop0 : hopfColePopSize u s y = 0 := by
      rw [hopfColePopSize_def, integral_undef, mul_zero]; simpa [IntegrableOn] using hint
    rw [rescaledReprodOp_eq, rescaledPopSize_hopfColeDensity, hpop0, div_zero,
      hopfColeReprodIntegral_def, hpop0, mul_zero, div_zero, zero_mul, mul_zero]

/-- Pointwise solution predicate for the self-similar Hopf–Cole PDE on `u(s, y, η)`. -/
def IsHopfColePDESolutionAt (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) : Prop :=
  IntegrableOn (fun η' ↦ Real.exp (-Real.exp s * u s y η')) (Set.Ioi (Real.exp (-s / 2))) ∧
    0 < hopfColePopSize u s y ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (s, y, η) ∧
    DifferentiableAt ℝ (deriv (fun y' ↦ u s y' η)) y ∧
    -u s y η - deriv (fun s' ↦ u s' y η) s + (5 / 4 : ℝ) * y * deriv (fun y' ↦ u s y' η) y +
        (η / 2) * deriv (fun η' ↦ u s y η') η =
      η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
        Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y) +
        (hopfColeReprodIntegral lam u s y η - hopfColePopSize u s y)

theorem isHopfColePDESolutionAt_def (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    IsHopfColePDESolutionAt lam u s y η =
      (IntegrableOn (fun η' ↦ Real.exp (-Real.exp s * u s y η')) (Set.Ioi (Real.exp (-s / 2))) ∧
        0 < hopfColePopSize u s y ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (s, y, η) ∧
        DifferentiableAt ℝ (deriv (fun y' ↦ u s y' η)) y ∧
        -u s y η - deriv (fun s' ↦ u s' y η) s + (5 / 4 : ℝ) * y * deriv (fun y' ↦ u s y' η) y +
            (η / 2) * deriv (fun η' ↦ u s y η') η =
          η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
            Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y) +
            (hopfColeReprodIntegral lam u s y η - hopfColePopSize u s y)) := by rfl

@[simp, grind =] theorem isHopfColePDESolutionAt_iff (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    IsHopfColePDESolutionAt lam u s y η ↔
      IntegrableOn (fun η' ↦ Real.exp (-Real.exp s * u s y η')) (Set.Ioi (Real.exp (-s / 2))) ∧
        0 < hopfColePopSize u s y ∧
        DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (s, y, η) ∧
        DifferentiableAt ℝ (deriv (fun y' ↦ u s y' η)) y ∧
        -u s y η - deriv (fun s' ↦ u s' y η) s + (5 / 4 : ℝ) * y * deriv (fun y' ↦ u s y' η) y +
            (η / 2) * deriv (fun η' ↦ u s y η') η =
          η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
            Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y) +
            (hopfColeReprodIntegral lam u s y η - hopfColePopSize u s y) := Iff.rfl

/-- Global solution predicate for the self-similar Hopf–Cole PDE on `s y : ℝ`, `η > e^{-s/2}`. -/
def IsHopfColePDESolution (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∀ y : ℝ, ∀ η > Real.exp (-s / 2), IsHopfColePDESolutionAt lam u s y η

theorem isHopfColePDESolution_def (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : IsHopfColePDESolution lam u =
    ∀ s : ℝ, ∀ y : ℝ, ∀ η > Real.exp (-s / 2), IsHopfColePDESolutionAt lam u s y η := by rfl

@[simp, grind =] theorem isHopfColePDESolution_iff (lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    IsHopfColePDESolution lam u ↔
      ∀ s : ℝ, ∀ y : ℝ, ∀ η > Real.exp (-s / 2), IsHopfColePDESolutionAt lam u s y η := Iff.rfl

private noncomputable def hopfColeCoords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.log p.1, p.1 ^ (-(5 : ℝ) / 4) * p.2.1, p.1 ^ (-(1 : ℝ) / 2) * p.2.2)

private noncomputable def invHopfColeCoords (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp q.1, Real.exp (5 * q.1 / 4) * q.2.1, Real.exp (q.1 / 2) * q.2.2)

private lemma hopfColeCoords_invHopfColeCoords (q : ℝ × ℝ × ℝ) :
    hopfColeCoords (invHopfColeCoords q) = q := by
  ext <;> simp [hopfColeCoords, invHopfColeCoords,
    show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, show 5 * q.1 / 4 = (5 : ℝ) / 4 * q.1 by ring,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, show q.1 / 2 = (1 : ℝ) / 2 * q.1 by ring,
    exp_neg_mul_exp]

/-- Joint differentiability of `hopfColeDensity u` at `(e^s, e^{5s/4} y, e^{s/2} η)` is
equivalent to joint differentiability of `u` at `(s, y, η)`. -/
theorem differentiableAt_hopfColeDensity_iff (u : ℝ → ℝ → ℝ → ℝ) (s y η : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ hopfColeDensity u p.1 p.2.1 p.2.2)
        (Real.exp s, Real.exp (5 * s / 4) * y, Real.exp (s / 2) * η) ↔
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (s, y, η) := by
  let U : ℝ × ℝ × ℝ → ℝ := fun q ↦ u q.1 q.2.1 q.2.2
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ hopfColeDensity u p.1 p.2.1 p.2.2
  constructor
  · intro hF
    have hinv : DifferentiableAt ℝ invHopfColeCoords (s, y, η) := by
      change DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦
        (Real.exp q.1, Real.exp (5 * q.1 / 4) * q.2.1, Real.exp (q.1 / 2) * q.2.2)) (s, y, η)
      fun_prop
    have hU_eq : U = fun q ↦ -Real.exp (-q.1) * Real.log ((F ∘ invHopfColeCoords) q) := by
      ext q; change u q.1 q.2.1 q.2.2 = -Real.exp (-q.1) * Real.log (hopfColeDensity u
        (Real.exp q.1) (Real.exp (5 * q.1 / 4) * q.2.1) (Real.exp (q.1 / 2) * q.2.2))
      rw [hopfColeDensity_exp, Real.log_exp]
      have h1 : Real.exp (-q.1) * Real.exp q.1 = 1 := exp_add_eq_one (by ring)
      linear_combination -(u q.1 q.2.1 q.2.2) * h1
    rw [show (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) = U from rfl, hU_eq]
    exact (differentiableAt_fst.neg.exp.neg).mul ((hF.comp (s, y, η) hinv).log (Real.exp_pos _).ne')
  · intro hU
    have hp1 : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ p.1) (invHopfColeCoords (s, y, η)) :=
      differentiableAt_fst
    have hhc : DifferentiableAt ℝ hopfColeCoords (invHopfColeCoords (s, y, η)) :=
      (hp1.log (Real.exp_pos s).ne').prodMk
        (((hp1.rpow_const (Or.inl (Real.exp_pos s).ne')).mul (by fun_prop)).prodMk
          ((hp1.rpow_const (Or.inl (Real.exp_pos s).ne')).mul (by fun_prop)))
    have hU' : DifferentiableAt ℝ U (hopfColeCoords (invHopfColeCoords (s, y, η))) := by
      simpa only [hopfColeCoords_invHopfColeCoords] using hU
    rw [show (fun p : ℝ × ℝ × ℝ ↦ hopfColeDensity u p.1 p.2.1 p.2.2) =
      fun p ↦ Real.exp (-p.1 * U (hopfColeCoords p)) from rfl]
    exact (differentiableAt_fst.neg.mul (hU'.comp _ hhc)).exp

private lemma hasDerivAt_rpow_mul_exp (p s z : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ t' ^ (-p) * (Real.exp (p * s) * z)) (-p * Real.exp (-s) * z)
      (Real.exp s) := by
  have hr := ((hasDerivAt_id' (Real.exp s)).rpow_const (Or.inl (Real.exp_pos s).ne')
    (p := -p)).mul_const (Real.exp (p * s) * z)
  have hexp : Real.exp s ^ (-p - 1) * Real.exp (p * s) = Real.exp (-s) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hval : 1 * -p * Real.exp s ^ (-p - 1) * (Real.exp (p * s) * z) = -p * Real.exp (-s) * z := by
    linear_combination -p * z * hexp
  rwa [hval] at hr

private lemma hasDerivAt_hopfColeDensity_t {u : ℝ → ℝ → ℝ → ℝ} {s y η : ℝ}
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (s, y, η)) :
    HasDerivAt (fun t' ↦ hopfColeDensity u t' (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η))
      (hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) *
        (-u s y η - deriv (fun s' ↦ u s' y η) s + (5 / 4 : ℝ) * y * deriv (fun y' ↦ u s y' η) y +
          (η / 2) * deriv (fun η' ↦ u s y η') η)) (Real.exp s) := by
  let U : ℝ × ℝ × ℝ → ℝ := fun q ↦ u q.1 q.2.1 q.2.2
  let L := fderiv ℝ U (s, y, η); have hU : HasFDerivAt U L (s, y, η) := hu.hasFDerivAt
  have hs_cur : HasDerivAt (fun s' : ℝ ↦ (s', y, η)) (1, 0, 0) s :=
    (hasDerivAt_id' s).prodMk ((hasDerivAt_const s y).prodMk (hasDerivAt_const s η))
  have hy_cur : HasDerivAt (fun y' : ℝ ↦ (s, y', η)) (0, 1, 0) y :=
    (hasDerivAt_const y s).prodMk ((hasDerivAt_id' y).prodMk (hasDerivAt_const y η))
  have hη_cur : HasDerivAt (fun η' : ℝ ↦ (s, y, η')) (0, 0, 1) η :=
    (hasDerivAt_const η s).prodMk ((hasDerivAt_const η y).prodMk (hasDerivAt_id' η))
  have hds : deriv (fun s' ↦ u s' y η) s = L (1, 0, 0) := by
    simpa [U, Function.comp_def] using (hU.comp_hasDerivAt s hs_cur).deriv
  have hdy : deriv (fun y' ↦ u s y' η) y = L (0, 1, 0) := by
    simpa [U, Function.comp_def] using (hU.comp_hasDerivAt y hy_cur).deriv
  have hdη : deriv (fun η' ↦ u s y η') η = L (0, 0, 1) := by
    simpa [U, Function.comp_def] using (hU.comp_hasDerivAt η hη_cur).deriv
  let t0 := Real.exp s
  have hlog : HasDerivAt Real.log (Real.exp (-s)) t0 := by
    rw [Real.exp_neg]; exact Real.hasDerivAt_log (Real.exp_pos s).ne'
  have hpow54 : HasDerivAt (fun t' : ℝ ↦ t' ^ (-(5 : ℝ) / 4) * (Real.exp (5 * s / 4) * y))
      ((-(5 : ℝ) / 4) * Real.exp (-s) * y) t0 := by
    simpa [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, show 5 * s / 4 = (5 : ℝ) / 4 * s by ring]
      using hasDerivAt_rpow_mul_exp (5 / 4) s y
  have hpow12 : HasDerivAt (fun t' : ℝ ↦ t' ^ (-(1 : ℝ) / 2) * (Real.exp (s / 2) * η))
      ((-(1 : ℝ) / 2) * Real.exp (-s) * η) t0 := by
    simpa [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, show s / 2 = (1 : ℝ) / 2 * s by ring]
      using hasDerivAt_rpow_mul_exp (1 / 2) s η
  have hcurve : HasDerivAt (fun t' : ℝ ↦ (Real.log t', t' ^ (-(5 : ℝ) / 4) *
        (Real.exp (5 * s / 4) * y), t' ^ (-(1 : ℝ) / 2) * (Real.exp (s / 2) * η)))
      (Real.exp (-s), (-(5 : ℝ) / 4) * Real.exp (-s) * y, (-(1 : ℝ) / 2) * Real.exp (-s) * η)
      t0 := hlog.prodMk (hpow54.prodMk hpow12)
  have hpt : (Real.log t0, t0 ^ (-(5 : ℝ) / 4) * (Real.exp (5 * s / 4) * y),
      t0 ^ (-(1 : ℝ) / 2) * (Real.exp (s / 2) * η)) = (s, y, η) := by
    simpa [t0, hopfColeCoords, invHopfColeCoords] using hopfColeCoords_invHopfColeCoords (s, y, η)
  have hneg : HasDerivAt (fun t' : ℝ ↦ -t') (-1) t0 := hasDerivAt_neg t0
  have hexp_d := (hneg.mul ((hpt ▸ hU).comp_hasDerivAt t0 hcurve)).exp
  have hvec : (Real.exp (-s), (-(5 : ℝ) / 4) * Real.exp (-s) * y,
        (-(1 : ℝ) / 2) * Real.exp (-s) * η) = Real.exp (-s) • (1, 0, 0) +
        ((-(5 : ℝ) / 4) * Real.exp (-s) * y) • (0, 1, 0) +
        ((-(1 : ℝ) / 2) * Real.exp (-s) * η) • (0, 0, 1) := by ext <;> simp
  have hLval : L (Real.exp (-s), (-(5 : ℝ) / 4) * Real.exp (-s) * y,
        (-(1 : ℝ) / 2) * Real.exp (-s) * η) = Real.exp (-s) * L (1, 0, 0) +
        (-(5 : ℝ) / 4) * Real.exp (-s) * y * L (0, 1, 0) +
        (-(1 : ℝ) / 2) * Real.exp (-s) * η * L (0, 0, 1) := by
    rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  refine (hexp_d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.mul_apply]; rw [hpt, hLval, hds, hdy, hdη]
  have hcancel : Real.exp s * Real.exp (-s) = 1 := exp_add_eq_one (by ring)
  change Real.exp (-t0 * U (s, y, η)) * _ =
    hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) * _
  rw [hopfColeDensity_exp]; dsimp only [t0, U]; congr 1
  linear_combination
    -(L (1, 0, 0) - (5 / 4 : ℝ) * y * L (0, 1, 0) - (η / 2) * L (0, 0, 1)) * hcancel

private lemma hopfColeDensity_x_slice (u : ℝ → ℝ → ℝ → ℝ) (s η x' : ℝ) :
    hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η) =
      Real.exp (-Real.exp s * u s (Real.exp (-5 * s / 4) * x') η) := by
  rw [hopfColeDensity_def, Real.log_exp, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
    show s / 2 = (1 : ℝ) / 2 * s by ring, exp_neg_mul_exp, ← Real.exp_mul,
    show s * (-(5 : ℝ) / 4) = -5 * s / 4 by ring]

private lemma hopfColeDensity_x_facts (u : ℝ → ℝ → ℝ → ℝ) (s η : ℝ) :
    (∀ y', DifferentiableAt ℝ (fun x' ↦ hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η))
        (Real.exp (5 * s / 4) * y') ↔ DifferentiableAt ℝ (fun z ↦ u s z η) y') ∧
    (∀ x', deriv (fun z ↦ hopfColeDensity u (Real.exp s) z (Real.exp (s / 2) * η)) x' =
        hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η) *
          (-Real.exp (-s / 4) * deriv (fun y' ↦ u s y' η) (Real.exp (-5 * s / 4) * x'))) := by
  let g := fun z ↦ u s z η
  let h := fun x' ↦ hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η)
  let c := Real.exp (-5 * s / 4)
  have hh_eq : h = fun x' ↦ Real.exp (-Real.exp s * g (c * x')) :=
    funext (hopfColeDensity_x_slice u s η)
  have hiff : ∀ y', DifferentiableAt ℝ h (Real.exp (5 * s / 4) * y') ↔ DifferentiableAt ℝ g y' := by
    intro y'; constructor
    · intro hh
      have hg_eq : g = fun z ↦ -Real.exp (-s) * Real.log (h (Real.exp (5 * s / 4) * z)) := by
        ext z; dsimp [h, g]
        rw [hopfColeDensity_exp, Real.log_exp]
        have h1 : Real.exp (-s) * Real.exp s = 1 := exp_add_eq_one (by ring)
        linear_combination -(u s z η) * h1
      rw [hg_eq]; exact ((hh.comp y' ((differentiableAt_const _).mul differentiableAt_id)).log
        (Real.exp_pos _).ne').const_mul (-Real.exp (-s))
    · intro hg
      have hcy : c * (Real.exp (5 * s / 4) * y') = y' := by
        dsimp [c]; rw [← mul_assoc, exp_add_eq_one (by ring), one_mul]
      have hg' : DifferentiableAt ℝ g (c * (Real.exp (5 * s / 4) * y')) := by rwa [hcy]
      rw [hh_eq]; exact ((hg'.comp _ ((differentiableAt_const _).mul differentiableAt_id)).const_mul
        (-Real.exp s)).exp
  refine ⟨hiff, fun x' ↦ ?_⟩
  have harg : x' = Real.exp (5 * s / 4) * (c * x') := by
    dsimp [c]; rw [← mul_assoc, exp_add_eq_one (by ring), one_mul]
  by_cases hg : DifferentiableAt ℝ g (c * x')
  · have hlin : HasDerivAt (fun z ↦ c * z) c x' := by
      simpa [mul_one] using (hasDerivAt_id' x').const_mul c
    have hexp : HasDerivAt (fun z ↦ Real.exp (-Real.exp s * g (c * z)))
        (Real.exp (-Real.exp s * g (c * x')) * (-Real.exp s * (deriv g (c * x') * c))) x' :=
      ((hg.hasDerivAt.comp x' hlin).const_mul (-Real.exp s)).exp
    have heq : -Real.exp s * c = -Real.exp (-s / 4) := by
      dsimp [c]; rw [neg_mul, ← Real.exp_add]; congr 2; ring
    change deriv h x' = h x' * (-Real.exp (-s / 4) * deriv g (c * x'))
    rw [hh_eq, hexp.deriv]
    linear_combination Real.exp (-Real.exp s * g (c * x')) * deriv g (c * x') * heq
  · have hnh : ¬ DifferentiableAt ℝ h x' := by rw [harg]; exact fun hh ↦ hg ((hiff _).mp hh)
    rw [deriv_zero_of_not_differentiableAt hnh, deriv_zero_of_not_differentiableAt hg,
      mul_zero, mul_zero]

private lemma hopfColeDensity_xx_facts {u : ℝ → ℝ → ℝ → ℝ} {s y η : ℝ}
    (hy : DifferentiableAt ℝ (fun y' ↦ u s y' η) y) :
    (DifferentiableAt ℝ (deriv (fun x' ↦ hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η)))
        (Real.exp (5 * s / 4) * y) ↔ DifferentiableAt ℝ (deriv (fun y' ↦ u s y' η)) y) ∧
    (DifferentiableAt ℝ (deriv (fun y' ↦ u s y' η)) y →
      (Real.exp (s / 2) * η) *
          deriv (deriv (fun x' ↦ hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η)))
            (Real.exp (5 * s / 4) * y) =
        hopfColeDensity u (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) *
          (η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
            Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y))) := by
  let x := Real.exp (5 * s / 4) * y; let c := Real.exp (-5 * s / 4)
  let h := fun x' ↦ hopfColeDensity u (Real.exp s) x' (Real.exp (s / 2) * η)
  let g := fun y' ↦ u s y' η
  have hcx : c * x = y := by dsimp [c, x]; rw [← mul_assoc, exp_add_eq_one (by ring), one_mul]
  have hfun : deriv h = fun x' ↦ h x' * (-Real.exp (-s / 4) * deriv g (c * x')) :=
    funext (hopfColeDensity_x_facts u s η).2
  have hh_diff : DifferentiableAt ℝ h x := ((hopfColeDensity_x_facts u s η).1 y).mpr hy
  have hk_ne : -Real.exp (-s / 4) ≠ 0 := neg_ne_zero.mpr (Real.exp_pos _).ne'
  have hsc : DifferentiableAt ℝ (fun y' : ℝ ↦ Real.exp (5 * s / 4) * y') y :=
    (differentiableAt_const _).mul differentiableAt_id
  refine ⟨⟨fun hd_h ↦ ?_, fun hd_g ↦ ?_⟩, fun hyy ↦ ?_⟩
  · rw [hfun] at hd_h
    have hcomp_mul : DifferentiableAt ℝ (fun x' ↦ -Real.exp (-s / 4) * deriv g (c * x')) x :=
      (hd_h.div hh_diff (hopfColeDensity_pos _ _ _ _).ne').congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x' ↦ by
          dsimp only; exact (mul_div_cancel_left₀ _ (hopfColeDensity_pos _ _ _ _).ne').symm)
    have hcomp : DifferentiableAt ℝ (fun x' ↦ deriv g (c * x')) x := by
      simpa only [inv_mul_cancel_left₀ hk_ne] using hcomp_mul.const_mul (-Real.exp (-s / 4))⁻¹
    exact (hcomp.comp y hsc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ by
      congr 1; dsimp only [c]
      change y' = Real.exp (-5 * s / 4) * (Real.exp (5 * s / 4) * y')
      rw [← mul_assoc, exp_add_eq_one (by ring), one_mul])
  · rw [hfun]
    exact hh_diff.mul (((by rwa [hcx] : DifferentiableAt ℝ (deriv g) (c * x)).comp x
      ((differentiableAt_const _).mul differentiableAt_id)).const_mul (-Real.exp (-s / 4)))
  · have hdh : deriv h x = h x * (-Real.exp (-s / 4) * deriv g y) := by
      rw [hfun]; dsimp only; rw [hcx]
    have hh_hd : HasDerivAt h (h x * (-Real.exp (-s / 4) * deriv g y)) x := by
      rw [← hdh]; exact hh_diff.hasDerivAt
    have hlin : HasDerivAt (fun x' ↦ c * x') c x := by
      simpa [mul_one] using (hasDerivAt_id' x).const_mul c
    have hdg : HasDerivAt (deriv g) (deriv (deriv g) y) (c * x) := by rw [hcx]; exact hyy.hasDerivAt
    have hprod : HasDerivAt (fun x' ↦ h x' * (-Real.exp (-s / 4) * deriv g (c * x')))
        ((h x * (-Real.exp (-s / 4) * deriv g y)) * (-Real.exp (-s / 4) * deriv g (c * x)) +
          h x * (-Real.exp (-s / 4) * (deriv (deriv g) y * c))) x :=
      hh_hd.mul ((hdg.comp x hlin).const_mul (-Real.exp (-s / 4)))
    have hderiv2 : deriv (deriv h) x =
        (h x * (-Real.exp (-s / 4) * deriv g y)) * (-Real.exp (-s / 4) * deriv g y) +
          h x * (-Real.exp (-s / 4) * (deriv (deriv g) y * c)) := by
      rw [hfun]; simpa [hcx] using hprod.deriv
    have he1 : Real.exp (s / 2) * Real.exp (-s / 4) * Real.exp (-s / 4) = 1 := by
      rw [← Real.exp_add, exp_add_eq_one (by ring)]
    have he2 : Real.exp (s / 2) * Real.exp (-s / 4) * c = Real.exp (-s) := by
      dsimp [c]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    change (Real.exp (s / 2) * η) * deriv (deriv h) x = h x * _
    rw [hderiv2]
    linear_combination h x * η * (deriv g y) ^ 2 * he1 - h x * η * deriv (deriv g) y * he2

private lemma isHopfColePDESolutionAt_iff_of_differentiableAt {lam : ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} {s y η : ℝ}
    (hu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ u q.1 q.2.1 q.2.2) (s, y, η)) :
    IsHopfColePDESolutionAt lam u s y η ↔
      IsRescaledPDESolutionAt lam (hopfColeDensity u)
        (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) := by
  let f := hopfColeDensity u
  have hcur : DifferentiableAt ℝ (fun y' : ℝ ↦ (s, y', η)) y :=
    (differentiableAt_const s).prodMk (differentiableAt_id.prodMk (differentiableAt_const η))
  have hy : DifferentiableAt ℝ (fun y' ↦ u s y' η) y := by
    simpa [Function.comp_def] using DifferentiableAt.comp y hu hcur
  have hdt := (hasDerivAt_hopfColeDensity_t hu).differentiableAt
  have hdx := ((hopfColeDensity_x_facts u s η).1 y).mpr hy
  have hdxx := (hopfColeDensity_xx_facts hy).1.symm
  rw [isHopfColePDESolutionAt_iff, isRescaledPDESolutionAt_iff,
    ← integrableOn_hopfColeDensity_iff u s y, rescaledPopSize_hopfColeDensity]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [hu, hdt, hdx, true_and]; rw [hdxx]
  refine and_congr_right fun hdxx' ↦ ?_
  rw [(hasDerivAt_hopfColeDensity_t hu).deriv, rescaledReprodOp_hopfColeDensity,
    (hopfColeDensity_xx_facts hy).2 (hdxx.mpr hdxx')]
  have hrhs : f (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) *
        hopfColeReprodIntegral lam u s y η - hopfColePopSize u s y *
        f (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) +
      f (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) *
        (η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
          Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y)) =
      f (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) *
        (η * ((deriv (fun y' ↦ u s y' η) y) ^ 2 -
          Real.exp (-s) * deriv (deriv (fun y' ↦ u s y' η)) y) +
          (hopfColeReprodIntegral lam u s y η - hopfColePopSize u s y)) := by ring
  rw [hrhs, mul_left_cancel_iff_of_pos (hopfColeDensity_pos u _ _ _)]

/-- Forward implication: every pointwise Hopf–Cole PDE solution yields a rescaled PDE solution. -/
theorem isRescaledPDESolutionAt_hopfColeDensity_of_isHopfColePDESolutionAt
    {lam : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {s y η : ℝ} (hu : IsHopfColePDESolutionAt lam u s y η) :
    IsRescaledPDESolutionAt lam (hopfColeDensity u)
      (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) :=
  (isHopfColePDESolutionAt_iff_of_differentiableAt
    ((isHopfColePDESolutionAt_iff lam u s y η).mp hu).2.2.1).mp hu

/-- Full pointwise equivalence between `IsHopfColePDESolutionAt` and `IsRescaledPDESolutionAt`. -/
theorem isHopfColePDESolutionAt_iff_isRescaledPDESolutionAt
    {lam : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {s y η : ℝ} (hf : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ ↦ hopfColeDensity u p.1 p.2.1 p.2.2)
      (Real.exp s, Real.exp (5 * s / 4) * y, Real.exp (s / 2) * η)) :
    IsHopfColePDESolutionAt lam u s y η ↔ IsRescaledPDESolutionAt lam (hopfColeDensity u)
      (Real.exp s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η) :=
  isHopfColePDESolutionAt_iff_of_differentiableAt
    ((differentiableAt_hopfColeDensity_iff u s y η).mp hf)

/-- Global equivalence between `IsHopfColePDESolution lam u` and
`IsRescaledPDESolution lam (hopfColeDensity u)`. -/
theorem isHopfColePDESolution_iff_isRescaledPDESolution {lam : ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ t > 0, ∀ x : ℝ, ∀ θ > 1,
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ hopfColeDensity u p.1 p.2.1 p.2.2) (t, x, θ)) :
    IsHopfColePDESolution lam u ↔ IsRescaledPDESolution lam (hopfColeDensity u) := by
  rw [isHopfColePDESolution_iff, isRescaledPDESolution_iff]; constructor
  · intro hu t ht x θ hθ
    let s := Real.log t; let y := t ^ (-(5 : ℝ) / 4) * x; let η := t ^ (-(1 : ℝ) / 2) * θ
    have hη : Real.exp (-s / 2) < η := by
      rw [show Real.exp (-s / 2) = t ^ (-(1 : ℝ) / 2) by
        dsimp [s]; rw [show -Real.log t / 2 = Real.log t * (-(1 : ℝ) / 2) by ring,
          ← Real.rpow_def_of_pos ht]]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hθ (Real.rpow_pos_of_pos ht _)
    have hsol := isRescaledPDESolutionAt_hopfColeDensity_of_isHopfColePDESolutionAt (hu s y η hη)
    have hx : Real.exp (5 * s / 4) * y = x := by
      dsimp [s, y]; rw [show 5 * Real.log t / 4 = ((5 : ℝ) / 4) * Real.log t by ring,
        show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring]; exact rpow_cancel_mul ht x
    have hθ' : Real.exp (s / 2) * η = θ := by
      dsimp [s, η]; rw [show Real.log t / 2 = ((1 : ℝ) / 2) * Real.log t by ring,
        show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring]; exact rpow_cancel_mul ht θ
    rwa [Real.exp_log ht, hx, hθ'] at hsol
  · intro hres s y η hη
    have hθ : 1 < Real.exp (s / 2) * η := by
      calc 1 = Real.exp (s / 2) * Real.exp (-s / 2) := (exp_add_eq_one (by ring)).symm
        _ < Real.exp (s / 2) * η := mul_lt_mul_of_pos_left hη (Real.exp_pos _)
    exact (isHopfColePDESolutionAt_iff_isRescaledPDESolutionAt
      (hf (Real.exp s) (Real.exp_pos s) (Real.exp (5 * s / 4) * y) (Real.exp (s / 2) * η)
        hθ)).mpr (hres (Real.exp s) (Real.exp_pos s) (Real.exp (5 * s / 4) * y)
          (Real.exp (s / 2) * η) hθ)

/-- Uniform little-$o$ predicate $r_\varepsilon(y, \eta) = o_{\varepsilon \to 0}(\varepsilon^p)$. -/
def IsUniformLittleO (p : ℝ) (r : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y η : ℝ, |ε ^ (-p) * r ε y η| ≤ δ

theorem isUniformLittleO_def (p : ℝ) (r : ℝ → ℝ → ℝ → ℝ) : IsUniformLittleO p r =
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y η : ℝ, |ε ^ (-p) * r ε y η| ≤ δ := by rfl

@[simp, grind =] theorem isUniformLittleO_iff (p : ℝ) (r : ℝ → ℝ → ℝ → ℝ) :
    IsUniformLittleO p r ↔
      ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y η : ℝ, |ε ^ (-p) * r ε y η| ≤ δ := Iff.rfl

/-- Bridge between `IsUniformLittleO p r` and `sSup` convergence to `0` as $\varepsilon \to 0^+$. -/
theorem isUniformLittleO_iff_tendsto_sSup (p : ℝ) (r : ℝ → ℝ → ℝ → ℝ) :
    IsUniformLittleO p r ↔
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), BddAbove (Set.range fun q : ℝ × ℝ ↦ |ε ^ (-p) * r ε q.1 q.2|)) ∧
      Filter.Tendsto (fun ε ↦ sSup (Set.range fun q : ℝ × ℝ ↦ |ε ^ (-p) * r ε q.1 q.2|))
        (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hr
    refine ⟨(hr 1 zero_lt_one).mono fun ε hε ↦ ⟨1, by rintro _ ⟨q, rfl⟩; exact hε q.1 q.2⟩, ?_⟩
    rw [Metric.tendsto_nhds]; intro δ hδ
    refine (hr (δ / 2) (half_pos hδ)).mono fun ε hε ↦ ?_
    have hnonneg : 0 ≤ sSup (Set.range fun q : ℝ × ℝ ↦ |ε ^ (-p) * r ε q.1 q.2|) :=
      le_csSup_of_le ⟨δ / 2, by rintro _ ⟨q, rfl⟩; exact hε q.1 q.2⟩ ⟨(0, 0), rfl⟩ (abs_nonneg _)
    have hle : sSup (Set.range fun q : ℝ × ℝ ↦ |ε ^ (-p) * r ε q.1 q.2|) ≤ δ / 2 :=
      csSup_le ⟨_, ⟨(0, 0), rfl⟩⟩ (by rintro _ ⟨q, rfl⟩; exact hε q.1 q.2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith
  · rintro ⟨hbdd, htend⟩ δ hδ
    rw [Metric.tendsto_nhds] at htend
    refine (hbdd.and (htend δ hδ)).mono fun ε ⟨hε_bdd, hε_lt⟩ y η ↦ ?_
    rw [Real.dist_eq, sub_zero] at hε_lt
    exact (le_csSup hε_bdd ⟨(y, η), rfl⟩).trans ((le_abs_self _).trans_lt hε_lt).le

/-! ### 2. Quadratic Leading Profile and Saddle-Point Variance Selection -/

/-- Quadratic leading profile $u_0(y, \eta) = b(y) + (\eta - a(y))^2 / (4\lambda^2)$. -/
noncomputable def quadraticProfile (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : ℝ :=
  b y + (η - a y) ^ 2 / (4 * lam ^ 2)

theorem quadraticProfile_def (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    quadraticProfile lam a b y η = b y + (η - a y) ^ 2 / (4 * lam ^ 2) := by rfl

@[simp, grind =] theorem quadraticProfile_self (lam : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    quadraticProfile lam a b y (a y) = b y := by simp [quadraticProfile_def]

/-- `quadraticProfile lam a b y η` is bounded below by `b y`. -/
theorem le_quadraticProfile (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    b y ≤ quadraticProfile lam a b y η := by
  rw [quadraticProfile_def]; exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

theorem quadraticProfile_eq_iff {lam : ℝ} (hlam : lam ≠ 0) (a b : ℝ → ℝ) (y η : ℝ) :
    quadraticProfile lam a b y η = b y ↔ η = a y := by
  rw [quadraticProfile_def, add_eq_left, div_eq_zero_iff]; simp [hlam, sub_eq_zero]

theorem lt_quadraticProfile_iff {lam : ℝ} (hlam : lam ≠ 0) (a b : ℝ → ℝ) (y η : ℝ) :
    b y < quadraticProfile lam a b y η ↔ η ≠ a y := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, quadraticProfile_eq_iff hlam]
  exact and_iff_right (le_quadraticProfile lam a b y η)

/-- For `0 < a y`, `b y` is the greatest lower bound of `quadraticProfile lam a b y` on `(0, ∞)`. -/
theorem isGLB_quadraticProfile_Ioi (lam : ℝ) (a b : ℝ → ℝ) {y : ℝ} (ha : 0 < a y) :
    IsGLB (quadraticProfile lam a b y '' Set.Ioi 0) (b y) :=
  ⟨by rintro _ ⟨η, _, rfl⟩; exact le_quadraticProfile lam a b y η,
   fun _ hm ↦ hm ⟨a y, ha, quadraticProfile_self lam a b y⟩⟩

/-- For `0 < a y`, `sInf (quadraticProfile lam a b y '' Set.Ioi 0) = b y`. -/
theorem sInf_quadraticProfile_Ioi (lam : ℝ) (a b : ℝ → ℝ) {y : ℝ} (ha : 0 < a y) :
    sInf (quadraticProfile lam a b y '' Set.Ioi 0) = b y :=
  (isGLB_quadraticProfile_Ioi lam a b ha).csInf_eq ⟨b y, ⟨a y, ha, quadraticProfile_self lam a b y⟩⟩

/-- Leading-order reproduction phase $A^0_{y, \eta}(\eta_1, \eta_2)$. -/
noncomputable def reprodPhase0 (lam : ℝ) (u₀ : ℝ → ℝ → ℝ) (y η η₁ η₂ : ℝ) : ℝ :=
  -(η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) + u₀ y η - u₀ y η₁ - u₀ y η₂

theorem reprodPhase0_def (lam : ℝ) (u₀ : ℝ → ℝ → ℝ) (y η η₁ η₂ : ℝ) :
    reprodPhase0 lam u₀ y η η₁ η₂ =
      -(η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2) + u₀ y η - u₀ y η₁ - u₀ y η₂ := by rfl

/-- First-order reproduction phase $A^1_{y, \eta}(\eta_1, \eta_2)$. -/
def reprodPhase1 (u₁ : ℝ → ℝ → ℝ) (y η η₁ η₂ : ℝ) : ℝ := u₁ y η - u₁ y η₁ - u₁ y η₂

theorem reprodPhase1_def (u₁ : ℝ → ℝ → ℝ) (y η η₁ η₂ : ℝ) :
    reprodPhase1 u₁ y η η₁ η₂ = u₁ y η - u₁ y η₁ - u₁ y η₂ := by rfl

/-- Evaluation of `reprodPhase1` at `((η + a y)/2, (η + a y)/2)` plus `u₁ y (a y)`
recovers `Real.dyadicMidpointOp (a y) (u₁ y) η`. -/
theorem reprodPhase1_midpoint_add_eq_dyadicMidpointOp (a : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (y η : ℝ) :
    reprodPhase1 u₁ y η ((η + a y) / 2) ((η + a y) / 2) + u₁ y (a y) =
      Real.dyadicMidpointOp (a y) (u₁ y) η := by
  rw [reprodPhase1_def, Real.dyadicMidpointOp_apply]; ring

/-- Quadratic expansion of the shifted leading phase around `((η + a y) / 2, (η + a y) / 2)`. -/
theorem reprodPhase0_quadraticProfile_eq {lam : ℝ} (hlam : lam ≠ 0) (a b : ℝ → ℝ) (y η η₁ η₂ : ℝ) :
    reprodPhase0 lam (quadraticProfile lam a b) y η η₁ η₂ + b y =
      -((η₁ - (η + a y) / 2) * (η₂ - (η + a y) / 2) / (4 * lam ^ 2) +
        3 * ((η₁ - (η + a y) / 2) ^ 2 + (η₂ - (η + a y) / 2) ^ 2) / (8 * lam ^ 2)) := by
  rw [reprodPhase0_def, quadraticProfile_def, quadraticProfile_def, quadraticProfile_def]
  field_simp; ring

/-- Exact rescaled zoom identity for the quadratic saddle-point phase. -/
theorem reprodPhase0_quadraticProfile_zoom {lam ε : ℝ} (hlam : lam ≠ 0) (hε : ε ≠ 0)
    (a b : ℝ → ℝ) (y η z₁ z₂ : ℝ) : -(reprodPhase0 lam (quadraticProfile lam a b) y η
      ((η + a y) / 2 + ε * z₁) ((η + a y) / 2 + ε * z₂) + b y) / ε ^ 2 =
      z₁ * z₂ / (4 * lam ^ 2) + 3 * (z₁ ^ 2 + z₂ ^ 2) / (8 * lam ^ 2) := by
  rw [reprodPhase0_quadraticProfile_eq hlam]; simp only [add_sub_cancel_left]; field_simp

/-- Sum-of-squares decomposition of the quadratic saddle-point form. -/
theorem quadraticSaddleForm_eq_sum_sq (lam z₁ z₂ : ℝ) :
    z₁ * z₂ / (4 * lam ^ 2) + 3 * (z₁ ^ 2 + z₂ ^ 2) / (8 * lam ^ 2) =
      (z₁ + z₂) ^ 2 / (8 * lam ^ 2) + (z₁ ^ 2 + z₂ ^ 2) / (4 * lam ^ 2) := by ring

private lemma le_quadraticSaddleForm (lam z₁ z₂ : ℝ) :
    (z₁ ^ 2 + z₂ ^ 2) / (4 * lam ^ 2) ≤
      z₁ * z₂ / (4 * lam ^ 2) + 3 * (z₁ ^ 2 + z₂ ^ 2) / (8 * lam ^ 2) := by
  rw [quadraticSaddleForm_eq_sum_sq]
  exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by positivity))

/-- Strict positive-definiteness of the quadratic saddle-point form for `lam ≠ 0`,
`(z₁, z₂) ≠ (0, 0)`. -/
theorem quadraticSaddleForm_pos_of_ne {lam z₁ z₂ : ℝ} (hlam : lam ≠ 0) (hz : (z₁, z₂) ≠ (0, 0)) :
    0 < z₁ * z₂ / (4 * lam ^ 2) + 3 * (z₁ ^ 2 + z₂ ^ 2) / (8 * lam ^ 2) := by
  have hsq : 0 < z₁ ^ 2 + z₂ ^ 2 := by
    by_contra h
    have h0 : z₁ ^ 2 + z₂ ^ 2 = 0 := le_antisymm (not_lt.mp h) (by positivity)
    exact hz (Prod.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg z₁, sq_nonneg z₂]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg z₁, sq_nonneg z₂])))
  exact (div_pos hsq (mul_pos (by norm_num) (sq_pos_of_ne_zero hlam))).trans_le
    (le_quadraticSaddleForm lam z₁ z₂)

/-- Nonpositivity of `reprodPhase0 lam (quadraticProfile lam a b) y η η₁ η₂ + b y`. -/
theorem reprodPhase0_quadraticProfile_add_le_zero (lam : ℝ) (a b : ℝ → ℝ) (y η η₁ η₂ : ℝ) :
    reprodPhase0 lam (quadraticProfile lam a b) y η η₁ η₂ + b y ≤ 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp [reprodPhase0_def, quadraticProfile_def]
  · rw [reprodPhase0_quadraticProfile_eq hlam, quadraticSaddleForm_eq_sum_sq, neg_nonpos]
    exact add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity))

/-- Equality characterization for `reprodPhase0 lam (quadraticProfile lam a b) y η + b y = 0`. -/
theorem reprodPhase0_quadraticProfile_add_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0)
    (a b : ℝ → ℝ) (y η η₁ η₂ : ℝ) :
    reprodPhase0 lam (quadraticProfile lam a b) y η η₁ η₂ + b y = 0 ↔
      η₁ = (η + a y) / 2 ∧ η₂ = (η + a y) / 2 := by
  rw [reprodPhase0_quadraticProfile_eq hlam, neg_eq_zero]
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩; by_contra hne
  exact (quadraticSaddleForm_pos_of_ne hlam fun h0 ↦
    hne ⟨sub_eq_zero.mp (congr_arg Prod.fst h0), sub_eq_zero.mp (congr_arg Prod.snd h0)⟩).ne' heq

/-- `0` is the least upper bound of
`p ↦ reprodPhase0 lam (quadraticProfile lam a b) y η p.1 p.2 + b y`. -/
theorem isLUB_reprodPhase0_quadraticProfile (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    IsLUB (Set.range fun p : ℝ × ℝ ↦
      reprodPhase0 lam (quadraticProfile lam a b) y η p.1 p.2 + b y) 0 := by
  refine ⟨by rintro _ ⟨p, rfl⟩; exact reprodPhase0_quadraticProfile_add_le_zero lam a b y η p.1 p.2,
    fun u hu ↦ hu ⟨((η + a y) / 2, (η + a y) / 2), ?_⟩⟩
  by_cases hlam : lam = 0
  · subst hlam; simp [reprodPhase0_def, quadraticProfile_def]
  · exact (reprodPhase0_quadraticProfile_add_eq_zero_iff hlam a b y η _ _).mpr ⟨rfl, rfl⟩

/-- Supremum identity $\sup_{(\eta_1, \eta_2)} (A^0_{y,\eta}(\eta_1, \eta_2) + b(y)) = 0$. -/
theorem ciSup_reprodPhase0_quadraticProfile (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    (⨆ p : ℝ × ℝ, reprodPhase0 lam (quadraticProfile lam a b) y η p.1 p.2 + b y) = 0 :=
  (isLUB_reprodPhase0_quadraticProfile lam a b y η).ciSup_eq

/-- **Variance selection theorem**: among positive quadratic profiles `b y' + c * (η' - a y')^2`,
the saddle-point balance condition holds iff `c = 1 / (4 * lam ^ 2)`. -/
theorem isLUB_reprodPhase0_general_quadratic_iff {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (a b : ℝ → ℝ) (y : ℝ) :
    (∀ η : ℝ, IsLUB (Set.range fun p : ℝ × ℝ ↦
      reprodPhase0 lam (fun y' η' ↦ b y' + c * (η' - a y') ^ 2) y η p.1 p.2 + b y) 0) ↔
      c = 1 / (4 * lam ^ 2) := by
  constructor
  · intro h
    let η := a y + 1; let k := 1 / (2 * lam ^ 2); let m := k / (k + 2 * c)
    have hkc_pos : 0 < k + 2 * c := by positivity
    have hid : ∀ η₁ η₂ : ℝ,
        reprodPhase0 lam (fun y' η' ↦ b y' + c * (η' - a y') ^ 2) y η η₁ η₂ + b y =
          -((η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2)) +
            c * (η - a y) ^ 2 - c * (η₁ - a y) ^ 2 - c * (η₂ - a y) ^ 2 := fun η₁ η₂ ↦ by
      rw [reprodPhase0_def]; ring
    have hval_at :
        reprodPhase0 lam (fun y' η' ↦ b y' + c * (η' - a y') ^ 2) y η (a y + m) (a y + m) + b y =
          c * (2 * c - k) / (k + 2 * c) := by
      rw [hid, show η - a y = 1 by dsimp [η]; ring,
        show η - (a y + m + (a y + m)) / 2 = 1 - m by dsimp [η]; ring, add_sub_cancel_left]
      have hlam_ne : lam ≠ 0 := hlam.ne'; dsimp [m, k]; field_simp; ring
    have hub_le : c * (2 * c - k) / (k + 2 * c) ≤ 0 := by
      rw [← hval_at]; exact (h η).1 ⟨(a y + m, a y + m), rfl⟩
    have hpt_le : ∀ η₁ η₂ : ℝ,
        reprodPhase0 lam (fun y' η' ↦ b y' + c * (η' - a y') ^ 2) y η η₁ η₂ + b y ≤
          c * (2 * c - k) / (k + 2 * c) := fun η₁ η₂ ↦ by
      rw [hid]; let s₁ := η₁ - a y; let s₂ := η₂ - a y; let sbar := (s₁ + s₂) / 2
      have hsub_nonneg : 0 ≤ c * (s₁ - s₂) ^ 2 / 2 + (k + 2 * c) * (sbar - m) ^ 2 := by positivity
      have heq : -((η - (η₁ + η₂) / 2) ^ 2 / (2 * lam ^ 2)) + c * (η - a y) ^ 2 -
          c * s₁ ^ 2 - c * s₂ ^ 2 - c * (2 * c - k) / (k + 2 * c) =
          -(c * (s₁ - s₂) ^ 2 / 2 + (k + 2 * c) * (sbar - m) ^ 2) := by
        rw [show η - a y = 1 by dsimp [η]; ring,
          show η - (η₁ + η₂) / 2 = 1 - sbar by dsimp [η, sbar, s₁, s₂]; ring,
          show (1 - sbar) ^ 2 / (2 * lam ^ 2) = (1 - sbar) ^ 2 * k by dsimp [k]; ring]
        dsimp [m, sbar]; field_simp; ring
      linarith
    have hzero : c * (2 * c - k) / (k + 2 * c) = 0 :=
      le_antisymm hub_le ((h η).2 (by rintro _ ⟨p, rfl⟩; exact hpt_le p.1 p.2))
    have h2c : 2 * c - k = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hkc_pos.ne')).resolve_left hc.ne'
    have hck : c = k / 2 := by linarith
    rw [hck]; dsimp [k]; ring
  · rintro rfl η
    rw [show (fun y' η' ↦ b y' + (1 / (4 * lam ^ 2)) * (η' - a y') ^ 2) =
      quadraticProfile lam a b from by ext y' η'; rw [quadraticProfile_def]; ring]
    exact isLUB_reprodPhase0_quadraticProfile lam a b y η

/-! ### 3. Rigorous Laplace Method Limits and Asymptotic Limit Equation -/

/-- Exact 1D Gaussian denominator prefactor integral. -/
theorem integral_gaussian_denominator_prefactor {lam : ℝ} (hlam : 0 < lam) :
    (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * lam ^ 2)) =
      Real.sqrt 2 := by
  rw [show (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * lam ^ 2))) =
    fun z ↦ Real.exp (-(1 / (4 * lam ^ 2)) * z ^ 2) from funext fun z ↦ by ring_nf,
    integral_gaussian (1 / (4 * lam ^ 2))]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hs1 : Real.sqrt (2 * Real.pi * lam ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * lam := by
    rw [show 2 * Real.pi * lam ^ 2 = 2 * (Real.pi * lam ^ 2) by ring, Real.sqrt_mul zero_le_two,
      Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hlam.le]; ring
  have hs2 : Real.sqrt (Real.pi / (1 / (4 * lam ^ 2))) = 2 * Real.sqrt Real.pi * lam := by
    rw [show Real.pi / (1 / (4 * lam ^ 2)) = (2 * lam) ^ 2 * Real.pi by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [hs1, hs2]; field_simp; exact (Real.sq_sqrt zero_le_two).symm

/-- Exact 2D Gaussian numerator prefactor integral. -/
theorem integral_gaussian_numerator_prefactor {lam : ℝ} (hlam : 0 < lam) :
    (2 * Real.pi * lam ^ 2)⁻¹ * ∫ p : ℝ × ℝ,
        Real.exp (-(p.1 * p.2 / (4 * lam ^ 2) + 3 * (p.1 ^ 2 + p.2 ^ 2) / (8 * lam ^ 2))) =
      Real.sqrt 2 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(p.1 * p.2 / (4 * lam ^ 2) + 3 * (p.1 ^ 2 + p.2 ^ 2) / (8 * lam ^ 2)))) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * lam ^ 2))).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * lam ^ 2)))).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have hcoerc := le_quadraticSaddleForm lam p.1 p.2
    have heq : -(1 / (4 * lam ^ 2)) * p.1 ^ 2 + -(1 / (4 * lam ^ 2)) * p.2 ^ 2 =
        -((p.1 ^ 2 + p.2 ^ 2) / (4 * lam ^ 2)) := by ring
    linarith
  rw [Measure.volume_eq_prod] at hint ⊢; rw [integral_prod _ hint]
  have hsplit : ∀ z₁ z₂ : ℝ,
      Real.exp (-(z₁ * z₂ / (4 * lam ^ 2) + 3 * (z₁ ^ 2 + z₂ ^ 2) / (8 * lam ^ 2))) =
        Real.exp (-(1 / (3 * lam ^ 2)) * z₁ ^ 2) *
          Real.exp (-(3 / (8 * lam ^ 2)) * (z₂ + z₁ / 3) ^ 2) := fun z₁ z₂ ↦ by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [hsplit, integral_const_mul]
  have hinner : ∀ z₁ : ℝ, ∫ z₂ : ℝ, Real.exp (-(3 / (8 * lam ^ 2)) * (z₂ + z₁ / 3) ^ 2) =
      Real.sqrt (Real.pi / (3 / (8 * lam ^ 2))) := fun z₁ ↦ by
    rw [integral_add_right_eq_self (fun u ↦ Real.exp (-(3 / (8 * lam ^ 2)) * u ^ 2)) (z₁ / 3)]
    exact integral_gaussian (3 / (8 * lam ^ 2))
  simp_rw [hinner, integral_mul_const]; rw [integral_gaussian (1 / (3 * lam ^ 2))]
  have hprod_sqrt :
      Real.sqrt (Real.pi / (1 / (3 * lam ^ 2))) * Real.sqrt (Real.pi / (3 / (8 * lam ^ 2))) =
        2 * Real.sqrt 2 * Real.pi * lam ^ 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (Real.pi / (1 / (3 * lam ^ 2))) * (Real.pi / (3 / (8 * lam ^ 2))) =
        2 * (2 * Real.pi * lam ^ 2) ^ 2 by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero; have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [hprod_sqrt]; field_simp

private lemma tendsto_one_sub_div_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ ↦ 1 - a / ε) (𝓝[>] 0) Filter.atBot := by
  have hdiv := Filter.Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero
  rw [Filter.tendsto_atBot]; intro b; filter_upwards [hdiv.eventually_gt_atTop (1 - b)] with x hx
  rw [div_eq_mul_inv]; linarith

private lemma tendsto_add_mul_nhdsGT_zero (a z : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ a + ε * z) (𝓝[>] 0) (𝓝 a) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ a + ε * z) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma integral_Ioi_sub_mul_eq {ε a l : ℝ} (hε : 0 < ε) (F : ℝ → ℝ) :
    ε⁻¹ * ∫ η' in Set.Ioi l, F η' = ∫ z in Set.Ioi ((l - a) / ε), F (a + ε * z) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h1 := Measure.integral_comp_mul_left (Set.indicator (Set.Ioi l) F) ε
  rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at h1
  rw [← h1, ← integral_add_right_eq_self (fun z ↦ Set.indicator (Set.Ioi l) F (ε * z)) (a / ε)]
  congr 1; ext z
  have hmul : ε * (z + a / ε) = a + ε * z := by field_simp [hε.ne']; ring
  have hmem : z ∈ Set.Ioi ((l - a) / ε) ↔ a + ε * z ∈ Set.Ioi l := by
    simp only [Set.mem_Ioi, div_lt_iff₀ hε]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul]; by_cases hz : z ∈ Set.Ioi ((l - a) / ε)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.mpr hz)]

/-- Rigorous 1D Laplace method limit for the self-similar denominator as $\varepsilon \to 0^+$. -/
theorem tendsto_laplace_denominator {lam a_y M : ℝ} (hlam : 0 < lam) (ha : 0 < a_y)
    {u₁_y : ℝ → ℝ} (hm : Measurable u₁_y) (hc : ContinuousAt u₁_y a_y)
    (hbdd : ∀ η' > 0, -M ≤ u₁_y η') :
    Filter.Tendsto
      (fun ε ↦ (ε * Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ *
        ∫ η' in Set.Ioi ε, Real.exp (-(η' - a_y) ^ 2 / (4 * lam ^ 2 * ε ^ 2) - u₁_y η'))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2 * Real.exp (-u₁_y a_y))) := by
  let F : ℝ → ℝ → ℝ := fun ε z ↦ Set.indicator (Set.Ioi (1 - a_y / ε))
    (fun z ↦ Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y (a_y + ε * z))) z
  let bound : ℝ → ℝ := fun z ↦ Real.exp M * Real.exp (-(1 / (4 * lam ^ 2)) * z ^ 2)
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume :=
    Filter.Eventually.of_forall fun ε ↦ ((((measurable_id.pow_const 2).neg.div_const _).sub
      (hm.comp (measurable_const.add (measurable_const.mul measurable_id)))).exp.indicator
        measurableSet_Ioi).aestronglyMeasurable
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂volume, ‖F ε z‖ ≤ bound z :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp [F, bound]; by_cases hz : 1 - a_y / ε < z
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), abs_of_nonneg (Real.exp_pos _).le,
          ← Real.exp_add, Real.exp_le_exp]
        have h1 := mul_lt_mul_of_pos_left hz hε; field_simp at h1
        have hlow := hbdd (a_y + ε * z) (by linarith)
        linarith [show -z ^ 2 / (4 * lam ^ 2) = -(1 / (4 * lam ^ 2)) * z ^ 2 by ring]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hz), abs_zero]; positivity
  have hlim_pt : ∀ᵐ z ∂volume, Filter.Tendsto (fun ε ↦ F ε z) (𝓝[>] 0)
      (𝓝 (Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y a_y))) := Filter.Eventually.of_forall fun z ↦ by
    have hev := (tendsto_one_sub_div_nhdsGT_zero ha).eventually (Filter.eventually_lt_atBot z)
    have hlim : Filter.Tendsto (fun ε ↦ Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y (a_y + ε * z)))
        (𝓝[>] 0) (𝓝 (Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y a_y))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hc.tendsto.comp (tendsto_add_mul_nhdsGT_zero a_y z)))
    exact hlim.congr' (hev.mono fun ε hε ↦ by dsimp [F]; rw [Set.indicator_of_mem hε])
  have htend := (tendsto_integral_filter_of_dominated_convergence bound hmeas hdom
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * lam ^ 2))).const_mul _)
      hlim_pt).const_mul (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹
  have hlim_val : (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ *
      ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y a_y) =
      Real.sqrt 2 * Real.exp (-u₁_y a_y) := by
    rw [show (fun z : ℝ ↦ Real.exp (-z ^ 2 / (4 * lam ^ 2) - u₁_y a_y)) =
        fun z ↦ Real.exp (-u₁_y a_y) * Real.exp (-z ^ 2 / (4 * lam ^ 2))
        from funext fun z ↦ by rw [← Real.exp_add]; congr 1; ring,
      integral_const_mul, mul_left_comm, integral_gaussian_denominator_prefactor hlam]; ring
  rw [hlim_val] at htend
  refine htend.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  have hsub := integral_Ioi_sub_mul_eq hε (a := a_y) (l := ε)
    (fun η' ↦ Real.exp (-(η' - a_y) ^ 2 / (4 * lam ^ 2 * ε ^ 2) - u₁_y η'))
  rw [show (ε - a_y) / ε = 1 - a_y / ε by field_simp [hε.ne']] at hsub
  have hint_eq : (∫ z : ℝ, F ε z) =
      ε⁻¹ * ∫ η' in Set.Ioi ε, Real.exp (-(η' - a_y) ^ 2 / (4 * lam ^ 2 * ε ^ 2) - u₁_y η') := by
    rw [hsub, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp [F]
    by_cases hz : z ∈ Set.Ioi (1 - a_y / ε)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; congr 2; field_simp [hε.ne']; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  dsimp only; rw [hint_eq]; ring

private lemma integral_Ioi_prod_sub_mul_eq {ε ηbar : ℝ} (hε : 0 < ε) (G H : ℝ × ℝ → ℝ)
    (hG : Integrable G) (hH : IntegrableOn H ((Set.Ioi ε) ×ˢ (Set.Ioi ε)))
    (hGH : ∀ z₁ z₂ : ℝ, G (z₁, z₂) = Set.indicator (Set.Ioi (1 - ηbar / ε)) (fun z₁ ↦
      Set.indicator (Set.Ioi (1 - ηbar / ε)) (fun z₂ ↦ H (ηbar + ε * z₁, ηbar + ε * z₂)) z₂) z₁) :
    ∫ z : ℝ × ℝ, G z = ε⁻¹ * ε⁻¹ * ∫ p in (Set.Ioi ε) ×ˢ (Set.Ioi ε), H p := by
  rw [Measure.volume_eq_prod] at hG hH ⊢
  rw [integral_prod _ hG, setIntegral_prod _ hH]
  have hinner : ∀ z₁ : ℝ, ∫ z₂ : ℝ, G (z₁, z₂) = Set.indicator (Set.Ioi (1 - ηbar / ε))
      (fun z₁ ↦ ε⁻¹ * ∫ p₂ in Set.Ioi ε, H (ηbar + ε * z₁, p₂)) z₁ := fun z₁ ↦ by
    simp_rw [hGH z₁]; by_cases h1 : z₁ ∈ Set.Ioi (1 - ηbar / ε)
    · simp only [Set.indicator_of_mem h1, integral_indicator measurableSet_Ioi]
      have hsub := integral_Ioi_sub_mul_eq hε (a := ηbar) (l := ε) (fun p₂ ↦ H (ηbar + ε * z₁, p₂))
      rw [show (ε - ηbar) / ε = 1 - ηbar / ε by field_simp [hε.ne']] at hsub; exact hsub.symm
    · simp [Set.indicator_of_notMem h1]
  simp_rw [hinner, integral_indicator measurableSet_Ioi]
  have hsub := integral_Ioi_sub_mul_eq hε (a := ηbar) (l := ε)
    (fun p₁ ↦ ε⁻¹ * ∫ p₂ in Set.Ioi ε, H (p₁, p₂))
  rw [show (ε - ηbar) / ε = 1 - ηbar / ε by field_simp [hε.ne']] at hsub
  rw [← hsub, integral_const_mul]; ring

/-- Rigorous 2D Laplace method limit for the self-similar numerator as $\varepsilon \to 0^+$. -/
theorem tendsto_laplace_numerator {lam a_y η M : ℝ} (hlam : 0 < lam) (ha : 0 < a_y)
    (hη : 0 < η) {u₁_y : ℝ → ℝ} (hm : Measurable u₁_y)
    (hc : ContinuousAt u₁_y ((η + a_y) / 2)) (hbdd : ∀ η' > 0, -M ≤ u₁_y η') :
    Filter.Tendsto
      (fun ε ↦ (ε * Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ ^ 2 *
        ∫ p in (Set.Ioi ε) ×ˢ (Set.Ioi ε),
          Real.exp ((-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
            (η - a_y) ^ 2 / (4 * lam ^ 2) - (p.1 - a_y) ^ 2 / (4 * lam ^ 2) -
            (p.2 - a_y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 +
            (u₁_y η - u₁_y p.1 - u₁_y p.2)))
      (𝓝[>] 0) (𝓝 (Real.sqrt 2 * Real.exp (u₁_y η - 2 * u₁_y ((η + a_y) / 2)))) := by
  let ηbar := (η + a_y) / 2; have hηbar : 0 < ηbar := by dsimp [ηbar]; positivity
  let G : ℝ → ℝ × ℝ → ℝ := fun ε z ↦ Set.indicator
    ((Set.Ioi (1 - ηbar / ε)) ×ˢ (Set.Ioi (1 - ηbar / ε))) (fun z ↦ Real.exp
      (-(z.1 * z.2 / (4 * lam ^ 2) + 3 * (z.1 ^ 2 + z.2 ^ 2) / (8 * lam ^ 2)) +
        (u₁_y η - u₁_y (ηbar + ε * z.1) - u₁_y (ηbar + ε * z.2)))) z
  let bound : ℝ × ℝ → ℝ := fun z ↦ Real.exp (u₁_y η + 2 * M) *
    (Real.exp (-(1 / (4 * lam ^ 2)) * z.1 ^ 2) * Real.exp (-(1 / (4 * lam ^ 2)) * z.2 ^ 2))
  have hbound_int : Integrable bound :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * lam ^ 2))).mul_prod
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * lam ^ 2)))).const_mul _
  have hG_meas : ∀ ε : ℝ, Measurable (G ε) := fun ε ↦
    ((((by fun_prop : Continuous (fun z : ℝ × ℝ ↦ -(z.1 * z.2 / (4 * lam ^ 2) +
      3 * (z.1 ^ 2 + z.2 ^ 2) / (8 * lam ^ 2)))).measurable).add
        ((measurable_const.sub (hm.comp (measurable_const.add
          (measurable_const.mul measurable_fst)))).sub (hm.comp (measurable_const.add
            (measurable_const.mul measurable_snd))))).exp).indicator
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have hG_dom : ∀ {ε : ℝ}, 0 < ε → ∀ z : ℝ × ℝ, ‖G ε z‖ ≤ bound z := fun {ε} hε z ↦ by
    rw [Real.norm_eq_abs]; dsimp [G, bound]
    by_cases hz : z ∈ (Set.Ioi (1 - ηbar / ε)) ×ˢ (Set.Ioi (1 - ηbar / ε))
    · rw [Set.indicator_of_mem hz, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
        ← Real.exp_add, Real.exp_le_exp]
      have hz1 := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hz.1) hε; field_simp at hz1
      have hz2 := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hz.2) hε; field_simp at hz2
      have h1 := hbdd (ηbar + ε * z.1) (by linarith); have h2 := hbdd (ηbar + ε * z.2) (by linarith)
      have hcoerc := le_quadraticSaddleForm lam z.1 z.2
      have heq : -(1 / (4 * lam ^ 2)) * z.1 ^ 2 + -(1 / (4 * lam ^ 2)) * z.2 ^ 2 =
          -((z.1 ^ 2 + z.2 ^ 2) / (4 * lam ^ 2)) := by ring
      linarith
    · rw [Set.indicator_of_notMem hz, abs_zero]; positivity
  have hlim_pt : ∀ᵐ z ∂volume, Filter.Tendsto (fun ε ↦ G ε z) (𝓝[>] 0)
      (𝓝 (Real.exp (-(z.1 * z.2 / (4 * lam ^ 2) + 3 * (z.1 ^ 2 + z.2 ^ 2) / (8 * lam ^ 2)) +
        (u₁_y η - 2 * u₁_y ηbar)))) := Filter.Eventually.of_forall fun z ↦ by
    have hev1 := (tendsto_one_sub_div_nhdsGT_zero hηbar).eventually (Filter.eventually_lt_atBot z.1)
    have hev2 := (tendsto_one_sub_div_nhdsGT_zero hηbar).eventually (Filter.eventually_lt_atBot z.2)
    have hsub : Filter.Tendsto (fun ε ↦ u₁_y η - u₁_y (ηbar + ε * z.1) - u₁_y (ηbar + ε * z.2))
        (𝓝[>] 0) (𝓝 (u₁_y η - 2 * u₁_y ηbar)) := by
      rw [show u₁_y η - 2 * u₁_y ηbar = u₁_y η - u₁_y ηbar - u₁_y ηbar by ring]
      exact (tendsto_const_nhds.sub (hc.tendsto.comp (tendsto_add_mul_nhdsGT_zero ηbar z.1))).sub
        (hc.tendsto.comp (tendsto_add_mul_nhdsGT_zero ηbar z.2))
    have hlim : Filter.Tendsto (fun ε ↦ Real.exp (-(z.1 * z.2 / (4 * lam ^ 2) +
        3 * (z.1 ^ 2 + z.2 ^ 2) / (8 * lam ^ 2)) + (u₁_y η - u₁_y (ηbar + ε * z.1) -
        u₁_y (ηbar + ε * z.2)))) (𝓝[>] 0) (𝓝 (Real.exp (-(z.1 * z.2 / (4 * lam ^ 2) +
        3 * (z.1 ^ 2 + z.2 ^ 2) / (8 * lam ^ 2)) + (u₁_y η - 2 * u₁_y ηbar)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add hsub)
    exact hlim.congr' ((hev1.and hev2).mono fun ε ⟨h1, h2⟩ ↦ by
      dsimp [G]; rw [Set.indicator_of_mem (Set.mk_mem_prod h1 h2)])
  have htend := (tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall fun ε ↦ (hG_meas ε).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun _ hε ↦ Filter.Eventually.of_forall (hG_dom hε))
    hbound_int hlim_pt).const_mul (2 * Real.pi * lam ^ 2)⁻¹
  have hlim_val : (2 * Real.pi * lam ^ 2)⁻¹ * ∫ p : ℝ × ℝ, Real.exp
      (-(p.1 * p.2 / (4 * lam ^ 2) + 3 * (p.1 ^ 2 + p.2 ^ 2) / (8 * lam ^ 2)) +
        (u₁_y η - 2 * u₁_y ηbar)) = Real.sqrt 2 * Real.exp (u₁_y η - 2 * u₁_y ηbar) := by
    rw [show (fun p : ℝ × ℝ ↦ Real.exp
        (-(p.1 * p.2 / (4 * lam ^ 2) + 3 * (p.1 ^ 2 + p.2 ^ 2) / (8 * lam ^ 2)) +
          (u₁_y η - 2 * u₁_y ηbar))) = fun p ↦ Real.exp (u₁_y η - 2 * u₁_y ηbar) *
        Real.exp (-(p.1 * p.2 / (4 * lam ^ 2) + 3 * (p.1 ^ 2 + p.2 ^ 2) / (8 * lam ^ 2)))
        from funext fun p ↦ by rw [← Real.exp_add]; congr 1; ring,
      integral_const_mul, mul_left_comm, integral_gaussian_numerator_prefactor hlam]; ring
  rw [hlim_val] at htend
  refine htend.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  let H : ℝ × ℝ → ℝ := fun p ↦ Real.exp
    ((-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
      (η - a_y) ^ 2 / (4 * lam ^ 2) - (p.1 - a_y) ^ 2 / (4 * lam ^ 2) -
      (p.2 - a_y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 + (u₁_y η - u₁_y p.1 - u₁_y p.2))
  have hG_int : Integrable (G ε) :=
    hbound_int.mono' (hG_meas ε).aestronglyMeasurable (Filter.Eventually.of_forall (hG_dom hε))
  have hH_int : IntegrableOn H ((Set.Ioi ε) ×ˢ (Set.Ioi ε)) := by
    have hH_meas : AEStronglyMeasurable H (volume.restrict ((Set.Ioi ε) ×ˢ (Set.Ioi ε))) :=
      (((by fun_prop : Continuous (fun p : ℝ × ℝ ↦ (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
        (η - a_y) ^ 2 / (4 * lam ^ 2) - (p.1 - a_y) ^ 2 / (4 * lam ^ 2) -
        (p.2 - a_y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2)).measurable.add
          ((measurable_const.sub (hm.comp measurable_fst)).sub
            (hm.comp measurable_snd))).exp).aestronglyMeasurable
    have hr1 : 0 < 1 / (4 * lam ^ 2 * ε ^ 2) := by positivity
    refine ((((integrable_exp_neg_mul_sq hr1).comp_sub_right ηbar).mul_prod
      ((integrable_exp_neg_mul_sq hr1).comp_sub_right ηbar)).const_mul
        (Real.exp (u₁_y η + 2 * M))).integrableOn.mono' hH_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_eq_abs]; dsimp [H]
    rw [abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 := hbdd p.1 (hε.trans hp.1); have h2 := hbdd p.2 (hε.trans hp.2)
    have hzoom := reprodPhase0_quadraticProfile_zoom hlam.ne' hε.ne'
      (fun _ ↦ a_y) (fun _ ↦ 0) 0 η ((p.1 - ηbar) / ε) ((p.2 - ηbar) / ε)
    rw [reprodPhase0_def, quadraticProfile_def, quadraticProfile_def, quadraticProfile_def,
      show ηbar + ε * ((p.1 - ηbar) / ε) = p.1 by field_simp [hε.ne']; ring,
      show ηbar + ε * ((p.2 - ηbar) / ε) = p.2 by field_simp [hε.ne']; ring] at hzoom
    simp only [zero_add, add_zero] at hzoom; rw [neg_div] at hzoom
    have hcoerc := le_quadraticSaddleForm lam ((p.1 - ηbar) / ε) ((p.2 - ηbar) / ε)
    have heq : (((p.1 - ηbar) / ε) ^ 2 + ((p.2 - ηbar) / ε) ^ 2) / (4 * lam ^ 2) =
        (1 / (4 * lam ^ 2 * ε ^ 2)) * (p.1 - ηbar) ^ 2 +
          (1 / (4 * lam ^ 2 * ε ^ 2)) * (p.2 - ηbar) ^ 2 := by field_simp [hε.ne']
    dsimp only [ηbar] at hzoom hcoerc heq ⊢; linarith
  have hGH : ∀ z₁ z₂ : ℝ, G ε (z₁, z₂) = Set.indicator (Set.Ioi (1 - ηbar / ε)) (fun z₁ ↦
      Set.indicator (Set.Ioi (1 - ηbar / ε)) (fun z₂ ↦ H (ηbar + ε * z₁, ηbar + ε * z₂)) z₂)
      z₁ := fun z₁ z₂ ↦ by
    by_cases h1 : z₁ ∈ Set.Ioi (1 - ηbar / ε) <;> by_cases h2 : z₂ ∈ Set.Ioi (1 - ηbar / ε)
    · dsimp [G, H]; rw [Set.indicator_of_mem (Set.mk_mem_prod h1 h2), Set.indicator_of_mem h1,
        Set.indicator_of_mem h2]; congr 2
      have hzoom := reprodPhase0_quadraticProfile_zoom hlam.ne' hε.ne'
        (fun _ ↦ a_y) (fun _ ↦ 0) 0 η z₁ z₂
      rw [reprodPhase0_def, quadraticProfile_def, quadraticProfile_def, quadraticProfile_def]
        at hzoom
      simp only [zero_add, add_zero] at hzoom; rw [neg_div] at hzoom
      dsimp only [ηbar] at hzoom ⊢; linarith
    · dsimp [G]; rw [Set.indicator_of_notMem (fun h ↦ h2 (Set.mem_prod.mp h).2),
        Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · dsimp [G]; rw [Set.indicator_of_notMem (fun h ↦ h1 (Set.mem_prod.mp h).1),
        Set.indicator_of_notMem h1]
    · dsimp [G]; rw [Set.indicator_of_notMem (fun h ↦ h1 (Set.mem_prod.mp h).1),
        Set.indicator_of_notMem h1]
  dsimp only; rw [integral_Ioi_prod_sub_mul_eq hε (G ε) H hG_int hH_int hGH,
    inv_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma tendsto_exp_neg_half_atTop :
    Filter.Tendsto (fun s : ℝ ↦ Real.exp (-s / 2)) Filter.atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.atBot_div_const zero_lt_two Filter.tendsto_neg_atTop_atBot),
    Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _⟩

private lemma hopfColePopSize_ansatz_eq {lam : ℝ} (hlam : 0 < lam)
    (a b : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (s y : ℝ) :
    hopfColePopSize
        (fun s' y' η' ↦ b y' + (η' - a y') ^ 2 / (4 * lam ^ 2) + Real.exp (-s') * u₁ y' η') s y =
      Real.exp (-Real.exp s * b y) * Real.sqrt (2 * Real.pi * lam ^ 2) *
        ((Real.exp (-s / 2) * Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ *
          ∫ η' in Set.Ioi (Real.exp (-s / 2)),
            Real.exp (-(η' - a y) ^ 2 / (4 * lam ^ 2 * (Real.exp (-s / 2)) ^ 2) - u₁ y η')) := by
  let ε := Real.exp (-s / 2)
  have hε_sq : ε ^ 2 = Real.exp (-s) := by dsimp [ε]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hε_inv : ε⁻¹ = Real.exp (s / 2) := by dsimp [ε]; rw [← Real.exp_neg, neg_div, neg_neg]
  have hε_inv_sq : (ε ^ 2)⁻¹ = Real.exp s := by rw [hε_sq, ← Real.exp_neg, neg_neg]
  have hslice : (fun η' ↦ Real.exp (-Real.exp s *
      (b y + (η' - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y η'))) =
      fun η' ↦ Real.exp (-Real.exp s * b y) *
        Real.exp (-(η' - a y) ^ 2 / (4 * lam ^ 2 * ε ^ 2) - u₁ y η') := by
    ext η'; rw [← Real.exp_add]; congr 1
    have h1 : Real.exp s * ((η' - a y) ^ 2 / (4 * lam ^ 2)) =
        (η' - a y) ^ 2 / (4 * lam ^ 2 * ε ^ 2) := by rw [← hε_inv_sq, div_eq_mul_inv]; ring
    have h2 : Real.exp s * Real.exp (-s) = 1 := exp_add_eq_one (by ring)
    linear_combination -(u₁ y η') * h2 - h1
  rw [hopfColePopSize_def, hslice, integral_const_mul]
  have hs_ne : Real.sqrt (2 * Real.pi * lam ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hε_ne : ε ≠ 0 := (Real.exp_pos _).ne'
  have hcoeff : Real.exp (s / 2) * Real.exp (-Real.exp s * b y) =
      Real.exp (-Real.exp s * b y) * Real.sqrt (2 * Real.pi * lam ^ 2) *
        (ε * Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ := by rw [← hε_inv]; field_simp
  rw [← mul_assoc, hcoeff, mul_assoc]

private lemma reprod_ratio_algebra {s b r D N ε : ℝ} (hs : r ≠ 0) (hD : D ≠ 0)
    (hcancel : Real.exp s * ε ^ 2 = 1) : (Real.exp s / (r * (Real.exp (-Real.exp s * b) * r * D)))
      * (Real.exp (-Real.exp s * b) * ((ε * r) ^ 2 * N)) = N / D := by
  field_simp; linear_combination N * hcancel

/-- Combined large-time limit of `hopfColeReprodIntegral` for the self-similar ansatz. -/
theorem tendsto_hopfColeReprodIntegral {lam y η M : ℝ} (hlam : 0 < lam)
    {a b : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ} (ha : 0 < a y) (hη : 0 < η)
    (hm : Measurable (u₁ y)) (hc_a : ContinuousAt (u₁ y) (a y))
    (hc_mid : ContinuousAt (u₁ y) ((η + a y) / 2)) (hbdd : ∀ η' > 0, -M ≤ u₁ y η') :
    Filter.Tendsto (fun s ↦ hopfColeReprodIntegral lam
        (fun s' y' η' ↦ b y' + (η' - a y') ^ 2 / (4 * lam ^ 2) + Real.exp (-s') * u₁ y' η')
        s y η) Filter.atTop (𝓝 (Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η))) := by
  let N : ℝ → ℝ := fun ε ↦ (ε * Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ ^ 2 *
    ∫ p in (Set.Ioi ε) ×ˢ (Set.Ioi ε), Real.exp ((-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
      (η - a y) ^ 2 / (4 * lam ^ 2) - (p.1 - a y) ^ 2 / (4 * lam ^ 2) -
      (p.2 - a y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 + (u₁ y η - u₁ y p.1 - u₁ y p.2))
  have hD_tend := (tendsto_laplace_denominator hlam ha hm hc_a hbdd).comp tendsto_exp_neg_half_atTop
  have hN_tend := (tendsto_laplace_numerator hlam ha hη hm hc_mid hbdd).comp
    tendsto_exp_neg_half_atTop
  have hdiv_tend := hN_tend.div hD_tend (by positivity : Real.sqrt 2 * Real.exp (-u₁ y (a y)) ≠ 0)
  rw [show (Real.sqrt 2 * Real.exp (u₁ y η - 2 * u₁ y ((η + a y) / 2))) /
      (Real.sqrt 2 * Real.exp (-u₁ y (a y))) = Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) by
    rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne', ← Real.exp_sub,
      Real.dyadicMidpointOp_apply]; congr 1; ring] at hdiv_tend
  refine hdiv_tend.congr' ((hD_tend.eventually (eventually_gt_nhds (by positivity))).mono
    fun s hs ↦ ?_)
  dsimp only [Function.comp_def]; let ε := Real.exp (-s / 2)
  have hε_sq : ε ^ 2 = Real.exp (-s) := by dsimp [ε]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hε_inv_sq : (ε ^ 2)⁻¹ = Real.exp s := by rw [hε_sq, ← Real.exp_neg, neg_neg]
  have hnum_slice : (fun p : ℝ × ℝ ↦ Real.exp (Real.exp s *
      (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
        ((b y + (η - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y η) -
          (b y + (p.1 - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y p.1) -
          (b y + (p.2 - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y p.2))))) =
      fun p ↦ Real.exp (-Real.exp s * b y) * Real.exp
        ((-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
          (η - a y) ^ 2 / (4 * lam ^ 2) - (p.1 - a y) ^ 2 / (4 * lam ^ 2) -
          (p.2 - a y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 + (u₁ y η - u₁ y p.1 - u₁ y p.2)) := by
    ext p; rw [← Real.exp_add]; congr 1
    have h1 : Real.exp s * (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
        ((η - a y) ^ 2 / (4 * lam ^ 2) - (p.1 - a y) ^ 2 / (4 * lam ^ 2) -
          (p.2 - a y) ^ 2 / (4 * lam ^ 2))) =
        (-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) + (η - a y) ^ 2 / (4 * lam ^ 2) -
          (p.1 - a y) ^ 2 / (4 * lam ^ 2) - (p.2 - a y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 := by
      rw [← hε_inv_sq, div_eq_mul_inv]; ring
    have h2 : Real.exp s * Real.exp (-s) = 1 := exp_add_eq_one (by ring)
    linear_combination h1 + (u₁ y η - u₁ y p.1 - u₁ y p.2) * h2
  have hnum_eq :
      ∫ p in (Set.Ioi ε) ×ˢ (Set.Ioi ε), Real.exp
        ((-(η - (p.1 + p.2) / 2) ^ 2 / (2 * lam ^ 2) +
          (η - a y) ^ 2 / (4 * lam ^ 2) - (p.1 - a y) ^ 2 / (4 * lam ^ 2) -
          (p.2 - a y) ^ 2 / (4 * lam ^ 2)) / ε ^ 2 + (u₁ y η - u₁ y p.1 - u₁ y p.2)) =
      (ε * Real.sqrt (2 * Real.pi * lam ^ 2)) ^ 2 * N ε := by
    dsimp [N]; rw [inv_pow, mul_inv_cancel_left₀
      (pow_ne_zero 2 (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).ne')]
  have hcancel_s : Real.exp s * ε ^ 2 = 1 := by
    rw [← hε_inv_sq]; exact inv_mul_cancel₀ (pow_ne_zero 2 (Real.exp_pos _).ne')
  rw [hopfColeReprodIntegral_def, hopfColePopSize_ansatz_eq hlam a b u₁ s y, hnum_slice,
    integral_const_mul, show Set.Ioi (Real.exp (-s / 2)) = Set.Ioi ε from rfl, hnum_eq]
  exact (reprod_ratio_algebra (Real.sqrt_pos.mpr (by positivity)).ne' hs.ne' hcancel_s).symm

/-- Large-time limit of `hopfColePopSize` at `b y = 0` under the self-similar ansatz. -/
theorem tendsto_hopfColePopSize_of_eq_zero {lam y M : ℝ} (hlam : 0 < lam)
    {a b : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ} (ha : 0 < a y) (hb : b y = 0)
    (hm : Measurable (u₁ y)) (hc_a : ContinuousAt (u₁ y) (a y))
    (hbdd : ∀ η' > 0, -M ≤ u₁ y η') :
    Filter.Tendsto (fun s ↦ hopfColePopSize
        (fun s' y' η' ↦ b y' + (η' - a y') ^ 2 / (4 * lam ^ 2) + Real.exp (-s') * u₁ y' η') s y)
      Filter.atTop (𝓝 (2 * Real.sqrt Real.pi * lam * Real.exp (-u₁ y (a y)))) := by
  have hD_tend := ((tendsto_laplace_denominator hlam ha hm hc_a hbdd).comp
    tendsto_exp_neg_half_atTop).const_mul (Real.sqrt (2 * Real.pi * lam ^ 2))
  have hs : Real.sqrt (2 * Real.pi * lam ^ 2) * Real.sqrt 2 = 2 * Real.sqrt Real.pi * lam := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * lam ^ 2 * 2 = (2 * lam) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [show Real.sqrt (2 * Real.pi * lam ^ 2) * (Real.sqrt 2 * Real.exp (-u₁ y (a y))) =
    2 * Real.sqrt Real.pi * lam * Real.exp (-u₁ y (a y))
    from by linear_combination Real.exp (-u₁ y (a y)) * hs] at hD_tend
  refine hD_tend.congr fun s ↦ ?_; dsimp only [Function.comp_def]
  rw [hopfColePopSize_ansatz_eq hlam a b u₁ s y, hb, mul_zero, Real.exp_zero, one_mul]

/-- Large-time vanishing of `hopfColePopSize` when `0 < b y`. -/
theorem tendsto_hopfColePopSize_of_pos {lam y M : ℝ} (hlam : 0 < lam)
    {a b : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ} (ha : 0 < a y) (hb : 0 < b y)
    (hm : Measurable (u₁ y)) (hc_a : ContinuousAt (u₁ y) (a y))
    (hbdd : ∀ η' > 0, -M ≤ u₁ y η') :
    Filter.Tendsto (fun s ↦ hopfColePopSize
        (fun s' y' η' ↦ b y' + (η' - a y') ^ 2 / (4 * lam ^ 2) + Real.exp (-s') * u₁ y' η') s y)
      Filter.atTop (𝓝 0) := by
  have hzero : Filter.Tendsto (fun s : ℝ ↦ Real.exp (-Real.exp s * b y)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.atTop_mul_const hb)).congr fun s ↦ by dsimp [Function.comp_def]; ring)
  have hprod := hzero.mul (tendsto_hopfColePopSize_of_eq_zero hlam ha (a := a) (b := fun _ ↦ 0)
    rfl hm hc_a hbdd)
  rw [zero_mul] at hprod; refine hprod.congr fun s ↦ ?_
  rw [hopfColePopSize_def, hopfColePopSize_def]
  have hslice : (fun η' ↦ Real.exp (-Real.exp s *
      (b y + (η' - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y η'))) =
      fun η' ↦ Real.exp (-Real.exp s * b y) * Real.exp (-Real.exp s *
        (0 + (η' - a y) ^ 2 / (4 * lam ^ 2) + Real.exp (-s) * u₁ y η')) := by
    ext η'; rw [← Real.exp_add]; congr 1; ring
  rw [hslice, integral_const_mul]; ring

/-- Normalization equivalence for `u₁ y (a y)` when the leading population size equals `1`. -/
theorem popSize_normalization_iff {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    2 * Real.sqrt Real.pi * lam * Real.exp (-v) = 1 ↔
      v = Real.log (2 * Real.sqrt Real.pi * lam) := by
  have hc_pos : 0 < 2 * Real.sqrt Real.pi * lam := by positivity
  rw [mul_comm (2 * Real.sqrt Real.pi * lam), ← eq_div_iff_mul_eq hc_pos.ne', one_div,
    Real.exp_neg, inv_inj, ← Real.exp_log hc_pos, Real.exp_eq_exp, Real.log_exp]

/-- Left-hand side of the self-similar asymptotic limit equation evaluated at `(y, η)`. -/
noncomputable def asymptoticLHS (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : ℝ :=
  -b y - (η - a y) ^ 2 / (4 * lam ^ 2) +
    (5 / 4 : ℝ) * y * (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) +
    (1 / 2 : ℝ) * η * ((η - a y) / (2 * lam ^ 2)) -
    η * (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) ^ 2

theorem asymptoticLHS_def (lam : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : asymptoticLHS lam a b y η =
    -b y - (η - a y) ^ 2 / (4 * lam ^ 2) +
      (5 / 4 : ℝ) * y * (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) +
      (1 / 2 : ℝ) * η * ((η - a y) / (2 * lam ^ 2)) -
      η * (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) ^ 2 := by rfl

@[simp, grind =] theorem asymptoticLHS_self (lam : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    asymptoticLHS lam a b y (a y) = -b y + (5 / 4 : ℝ) * y * deriv b y - a y * (deriv b y) ^ 2 := by
  rw [asymptoticLHS_def]; ring

/-- Identification of `asymptoticLHS` with the formal $e^{-s} \to 0$ PDE balance of
`quadraticProfile lam a b`. -/
theorem asymptoticLHS_eq_quadraticProfile_balance (lam : ℝ) {a b : ℝ → ℝ} {y : ℝ}
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) (η : ℝ) :
    asymptoticLHS lam a b y η = -quadraticProfile lam a b y η +
        (5 / 4 : ℝ) * y * deriv (fun y' ↦ quadraticProfile lam a b y' η) y +
        (η / 2) * deriv (fun η' ↦ quadraticProfile lam a b y η') η -
        η * (deriv (fun y' ↦ quadraticProfile lam a b y' η) y) ^ 2 := by
  have hdy : HasDerivAt (fun y' ↦ quadraticProfile lam a b y' η)
      (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) y := by
    have hadd := hb.hasDerivAt.fun_add
      ((((hasDerivAt_const y η).fun_sub ha.hasDerivAt).fun_pow 2).div_const (4 * lam ^ 2))
    refine hadd.congr_deriv (by simp; ring)
  have hdη : HasDerivAt (fun η' ↦ quadraticProfile lam a b y η') ((η - a y) / (2 * lam ^ 2)) η := by
    have hadd := (hasDerivAt_const η (b y)).fun_add
      ((((hasDerivAt_id' η).sub_const (a y)).fun_pow 2).div_const (4 * lam ^ 2))
    refine hadd.congr_deriv (by simp; ring)
  rw [asymptoticLHS_def, quadraticProfile_def, hdy.deriv, hdη.deriv]; ring

/-- Cubic polynomial $g(y, \eta)$ obtained by moving $\mathbf{1}_{\{y < y_c\}}$ to the LHS. -/
noncomputable def asymptoticPoly (lam y_c : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : ℝ :=
  asymptoticLHS lam a b y η + if y < y_c then 1 else 0

theorem asymptoticPoly_def (lam y_c : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : asymptoticPoly lam y_c a b y η =
    asymptoticLHS lam a b y η + if y < y_c then 1 else 0 := by rfl

/-- Away from `y = y_c`, the strict indicator `y < y_c` agrees with `y ≤ y_c`. -/
theorem asymptoticPoly_eq_of_ne (lam y_c : ℝ) (a b : ℝ → ℝ) {y : ℝ} (hy : y ≠ y_c) (η : ℝ) :
    asymptoticPoly lam y_c a b y η = asymptoticLHS lam a b y η + if y ≤ y_c then 1 else 0 := by
  simp only [asymptoticPoly_def, lt_iff_le_and_ne, hy, and_true, ne_eq, not_false_eq_true]

/-- Evaluation of `asymptoticPoly` for `y < y_c`. -/
theorem asymptoticPoly_of_lt (lam y_c : ℝ) (a b : ℝ → ℝ) {y : ℝ} (hy : y < y_c) (η : ℝ) :
    asymptoticPoly lam y_c a b y η = asymptoticLHS lam a b y η + 1 := by
  simp [asymptoticPoly_def, hy]

/-- Evaluation of `asymptoticPoly` for `y_c < y`. -/
theorem asymptoticPoly_of_gt (lam y_c : ℝ) (a b : ℝ → ℝ) {y : ℝ} (hy : y_c < y) (η : ℝ) :
    asymptoticPoly lam y_c a b y η = asymptoticLHS lam a b y η := by
  simp [asymptoticPoly_def, not_lt.mpr hy.le]

/-- Pointwise asymptotic limit equation satisfied by `(a, b, u₁)` at `(y, η)`. -/
def SatisfiesAsymptoticLimitEqAt (lam y_c : ℝ) (a b : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (y η : ℝ) : Prop :=
  DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧ asymptoticLHS lam a b y η =
    Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) - if y < y_c then 1 else 0

theorem satisfiesAsymptoticLimitEqAt_def (lam y_c : ℝ) (a b : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (y η : ℝ) :
    SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η = (DifferentiableAt ℝ a y ∧
      DifferentiableAt ℝ b y ∧ asymptoticLHS lam a b y η =
        Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) - if y < y_c then 1 else 0) := by rfl

@[simp, grind =] theorem satisfiesAsymptoticLimitEqAt_iff (lam y_c : ℝ) (a b : ℝ → ℝ)
    (u₁ : ℝ → ℝ → ℝ) (y η : ℝ) : SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η ↔
      DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧ asymptoticLHS lam a b y η =
        Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) - if y < y_c then 1 else 0 := Iff.rfl

/-- Equivalence of `SatisfiesAsymptoticLimitEqAt` with
`asymptoticPoly lam y_c a b y η = Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η)`. -/
theorem satisfiesAsymptoticLimitEqAt_iff_asymptoticPoly (lam y_c : ℝ) (a b : ℝ → ℝ)
    (u₁ : ℝ → ℝ → ℝ) (y η : ℝ) : SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η ↔
      DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
        asymptoticPoly lam y_c a b y η = Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) := by
  rw [satisfiesAsymptoticLimitEqAt_iff, asymptoticPoly_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Evaluating `SatisfiesAsymptoticLimitEqAt` at `η = a y` gives `asymptoticPoly ... (a y) = 1`. -/
theorem asymptoticPoly_self_eq_one_of_satisfiesAsymptoticLimitEqAt {lam y_c : ℝ} {a b : ℝ → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {y : ℝ} (h : SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y (a y)) :
    asymptoticPoly lam y_c a b y (a y) = 1 := by
  have heq := ((satisfiesAsymptoticLimitEqAt_iff_asymptoticPoly lam y_c a b u₁ y (a y)).mp h).2.2
  rwa [Real.dyadicMidpointOp_self, Real.exp_zero] at heq

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

private lemma hasDerivAt_neg_exp_neg (η : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-η)) η := by
  simpa using ((hasDerivAt_neg η).exp).const_mul (-1)

private lemma tendsto_neg_exp_neg :
    Filter.Tendsto (fun η : ℝ ↦ -Real.exp (-η)) Filter.atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg

private lemma integrableOn_exp_neg_Ioi_one : IntegrableOn (fun η : ℝ ↦ Real.exp (-η)) (Set.Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun η _ ↦ hasDerivAt_neg_exp_neg η)
    (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_exp_neg

private lemma integral_exp_neg_Ioi_one : ∫ η in Set.Ioi (1 : ℝ), Real.exp (-η) = Real.exp (-1) := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (a := 1)
    (fun η _ ↦ hasDerivAt_neg_exp_neg η) (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_exp_neg

private noncomputable def hopfColeWitness (c s _ η : ℝ) : ℝ := η + c * s

private lemma isHopfColePDESolutionAt_witness_iff (lam c : ℝ) :
    IsHopfColePDESolutionAt lam (hopfColeWitness c) 0 0 2 ↔
      -1 - c = hopfColeReprodIntegral lam (hopfColeWitness 0) 0 0 2 - Real.exp (-1) := by
  have hslice : ∀ k : ℝ, (fun η' ↦ Real.exp (-Real.exp 0 * hopfColeWitness k 0 0 η')) =
      fun η' ↦ Real.exp (-η') := fun k ↦ by ext η'; simp [hopfColeWitness]
  have hpop : ∀ k : ℝ, hopfColePopSize (hopfColeWitness k) 0 0 = Real.exp (-1) := fun k ↦ by
    rw [hopfColePopSize_def, hslice k, neg_zero, zero_div, Real.exp_zero, one_mul,
      integral_exp_neg_Ioi_one]
  have hreprod : hopfColeReprodIntegral lam (hopfColeWitness c) 0 0 2 =
      hopfColeReprodIntegral lam (hopfColeWitness 0) 0 0 2 := by
    simp only [hopfColeReprodIntegral_def, hpop, hopfColeWitness, mul_zero, add_zero]
  have hjoint : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ hopfColeWitness c p.1 p.2.1 p.2.2)
      (0, 0, 2) := by
    dsimp [hopfColeWitness]; exact differentiableAt_snd.snd.add (differentiableAt_fst.const_mul c)
  have hdy : (fun y' ↦ hopfColeWitness c 0 y' 2) = fun _ ↦ 2 := by ext y'; simp [hopfColeWitness]
  have hds : deriv (fun s' ↦ hopfColeWitness c s' 0 2) 0 = c := by
    rw [show (fun s' ↦ hopfColeWitness c s' 0 2) = fun s' ↦ 2 + c * s'
      from funext fun s' ↦ by simp [hopfColeWitness]]
    rw [(((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 2).deriv]; simp
  have hdη : deriv (fun η' ↦ hopfColeWitness c 0 0 η') 2 = 1 := by simp [hopfColeWitness]
  rw [isHopfColePDESolutionAt_iff, hslice c, neg_zero, zero_div, Real.exp_zero, hpop c, hreprod,
    hdy, deriv_const', deriv_const', show hopfColeWitness c 0 0 2 = 2 by simp [hopfColeWitness],
    hds, hdη]
  simp only [integrableOn_exp_neg_Ioi_one, Real.exp_pos, hjoint, differentiableAt_const,
    mul_zero, add_zero, true_and]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Concrete positive witness for `IsHopfColePDESolutionAt` at `(0, 0, 2)`. -/
theorem exists_isHopfColePDESolutionAt (lam : ℝ) :
    ∃ u : ℝ → ℝ → ℝ → ℝ, IsHopfColePDESolutionAt lam u 0 0 2 := by
  let b := hopfColeReprodIntegral lam (hopfColeWitness 0) 0 0 2 - Real.exp (-1)
  exact ⟨hopfColeWitness (-1 - b), (isHopfColePDESolutionAt_witness_iff lam (-1 - b)).mpr
    (by dsimp [b]; ring)⟩

/-- Concrete negative witness for `IsHopfColePDESolutionAt` at `(0, 0, 2)`. -/
theorem exists_not_isHopfColePDESolutionAt (lam : ℝ) :
    ∃ u : ℝ → ℝ → ℝ → ℝ,
      IntegrableOn (fun η' ↦ Real.exp (-Real.exp 0 * u 0 0 η')) (Set.Ioi (Real.exp (-0 / 2))) ∧
      0 < hopfColePopSize u 0 0 ∧
      DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) (0, 0, 2) ∧
      DifferentiableAt ℝ (deriv (fun y' ↦ u 0 y' 2)) 0 ∧ ¬ IsHopfColePDESolutionAt lam u 0 0 2 := by
  let b := hopfColeReprodIntegral lam (hopfColeWitness 0) 0 0 2 - Real.exp (-1)
  have hslice : (fun η' ↦ Real.exp (-Real.exp 0 * hopfColeWitness (-b) 0 0 η')) =
      fun η' ↦ Real.exp (-η') := by ext η'; simp [hopfColeWitness]
  refine ⟨hopfColeWitness (-b), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hslice, neg_zero, zero_div, Real.exp_zero]; exact integrableOn_exp_neg_Ioi_one
  · rw [hopfColePopSize_def, hslice, neg_zero, zero_div, Real.exp_zero, one_mul,
      integral_exp_neg_Ioi_one]; exact Real.exp_pos _
  · dsimp [hopfColeWitness]
    exact differentiableAt_snd.snd.add (differentiableAt_fst.const_mul (-b))
  · rw [show (fun y' ↦ hopfColeWitness (-b) 0 y' 2) = fun _ ↦ 2
      from funext fun _ ↦ by simp [hopfColeWitness], deriv_const']
    exact differentiableAt_const 0
  · rw [isHopfColePDESolutionAt_witness_iff]; dsimp [b]; linarith

/-- Positive non-vacuity witness for `IsUniformLittleO`. -/
theorem exists_isUniformLittleO (p : ℝ) : ∃ r : ℝ → ℝ → ℝ → ℝ, IsUniformLittleO p r :=
  ⟨0, fun _ hδ ↦ Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hδ.le⟩

/-- Negative non-tautology witness for `IsUniformLittleO`. -/
theorem exists_not_isUniformLittleO (p : ℝ) : ∃ r : ℝ → ℝ → ℝ → ℝ, ¬ IsUniformLittleO p r := by
  refine ⟨fun ε _ _ ↦ ε ^ p, fun h ↦ ?_⟩
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 : ℝ) ≤ 1 / 2 :=
    ((h (1 / 2) (by norm_num)).and eventually_mem_nhdsWithin).mono fun ε ⟨hε_le, hε_pos⟩ ↦ by
      have hprod : ε ^ (-p) * ε ^ p = 1 := by
        rw [← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero]
      simpa [hprod] using hε_le 0 0
  obtain ⟨ε, hbad⟩ := h1.exists; linarith

/-- Positive non-vacuity witness for `SatisfiesAsymptoticLimitEqAt`. -/
theorem exists_satisfiesAsymptoticLimitEqAt (lam y_c : ℝ) : ∃ (a b : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ)
    (y η : ℝ), SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η := by
  refine ⟨fun _ ↦ 0, fun _ ↦ -1, fun _ _ ↦ 0, y_c, 0, ?_⟩
  rw [satisfiesAsymptoticLimitEqAt_iff, asymptoticLHS_def]; simp [differentiableAt_const]

/-- Negative witness for `SatisfiesAsymptoticLimitEqAt` with differentiable `a`, `b`. -/
theorem exists_not_satisfiesAsymptoticLimitEqAt (lam y_c : ℝ) :
    ∃ (a b : ℝ → ℝ) (u₁ : ℝ → ℝ → ℝ) (y η : ℝ), DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
      ¬ SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, y_c, 0,
    differentiableAt_const _, differentiableAt_const _, ?_⟩
  rw [satisfiesAsymptoticLimitEqAt_iff, asymptoticLHS_def]; simp

end Papers.arxiv_2105_02523

end
