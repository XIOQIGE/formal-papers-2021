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

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Deterministic Integro-Differential Model and Nondimensionalization (`arXiv:2105.02523`)

Formalization of the deterministic reaction-diffusion-reproduction model, allelic segregation
kernel, asexual/sexual reproduction operators, Gaussian trait-variance equilibrium, and
nondimensionalization equivalence of Léonard Dekens and Florian Lavigne,
*Front propagation of a sexual population with evolution of dispersion: a formal analysis*
(`main.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_02523`:

* **Segregation kernel**: `segregationKernel`, bridged to `ProbabilityTheory.gaussianPDFReal`, with
  symmetry, positivity, scaling (`segregationKernel_div`, `segregationKernel_mul`), integrability,
  and unit-mass normalization (`integral_segregationKernel`).
* **Population size, reproduction operators, and Gaussian trait equilibrium**: `popSize`,
  `rescaledPopSize`, `asexualReprodOp`, `sexualReprodOp`, `rescaledReprodOp`, `untruncatedReprodOp`,
  automatic 2D integrability (`integrableOn_segregationKernel_mul_prod`), and `gaussianTraitProfile`
  (variance $2\lambda^2$ equilibrium of `untruncatedReprodOp`).
* **PDEs and nondimensionalization**: `IsUnrescaledPDESolutionAt`, `IsUnrescaledPDESolution`,
  `IsRescaledPDESolutionAt`, `IsRescaledPDESolution`, `rescaleDensity`, `unrescaleDensity`, exact
  PDE equivalence (`isRescaledPDESolution_rescaleDensity_iff`), and pointwise PDE witnesses.

## Source correspondence

* `main.tex`:
  - Introduction PDE `` & asexual operator (lines 101–111):
    `asexualReprodOp`, `IsUnrescaledPDESolution`.
  - Unrescaled PDE `` & sexual operator (lines 135–150):
    `popSize`, `sexualReprodOp`, `IsUnrescaledPDESolutionAt`, `IsUnrescaledPDESolution`.
  - Segregation kernel `` (lines 151–153): `segregationKernel`,
    `segregationKernel_eq_gaussianPDFReal`, `integral_segregationKernel`.
  - Nondimensionalization & rescaled PDE
    `` (lines 155–170):
    `rescaleDensity`, `unrescaleDensity`, `rescaledPopSize`, `rescaledReprodOp`,
    `IsRescaledPDESolutionAt`, `IsRescaledPDESolution`, `isRescaledPDESolution_rescaleDensity_iff`.
  - Variance-$2\lambda^2$ Gaussian equilibrium profile (lines 212–216, 323–350):
    `gaussianTraitProfile`, `untruncatedReprodOp_gaussianTraitProfile`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2105_02523

/-! ### 1. Allelic Segregation Kernel -/

/-- Normalized Gaussian allelic segregation kernel
$\mathcal{G}_\lambda(\theta) = (2\pi\lambda^2)^{-1/2} \exp(-\theta^2 / (2\lambda^2))$. -/
noncomputable def segregationKernel (lam θ : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * Real.exp (-θ ^ 2 / (2 * lam ^ 2))

theorem segregationKernel_def (lam θ : ℝ) :
    segregationKernel lam θ =
      (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * Real.exp (-θ ^ 2 / (2 * lam ^ 2)) := by rfl

@[simp, grind =] theorem segregationKernel_neg (lam θ : ℝ) :
    segregationKernel lam (-θ) = segregationKernel lam θ := by simp [segregationKernel_def]

@[simp, grind =] theorem segregationKernel_neg_left (lam θ : ℝ) :
    segregationKernel (-lam) θ = segregationKernel lam θ := by simp [segregationKernel_def]

@[simp, grind =] theorem segregationKernel_zero (lam : ℝ) :
    segregationKernel lam 0 = (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ := by
  simp [segregationKernel_def]

@[simp, grind =] theorem segregationKernel_zero_left (θ : ℝ) :
    segregationKernel 0 θ = 0 := by simp [segregationKernel_def]

/-- Identification of `segregationKernel` with `ProbabilityTheory.gaussianPDFReal` of mean `0` and
variance `lam ^ 2`. -/
theorem segregationKernel_eq_gaussianPDFReal (lam θ : ℝ) :
    segregationKernel lam θ =
      ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) θ := by
  rw [segregationKernel_def, ProbabilityTheory.gaussianPDFReal_def]; simp

/-- The segregation kernel is everywhere nonnegative. -/
theorem segregationKernel_nonneg (lam θ : ℝ) : 0 ≤ segregationKernel lam θ := by
  rw [segregationKernel_eq_gaussianPDFReal]; exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

/-- The segregation kernel is bounded above by its value at `0`. -/
theorem segregationKernel_le (lam θ : ℝ) :
    segregationKernel lam θ ≤ (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ := by
  rw [segregationKernel_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg θ)) (by positivity)

/-- Strict positivity of `segregationKernel lam θ` for `lam ≠ 0`. -/
theorem segregationKernel_pos_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (θ : ℝ) :
    0 < segregationKernel lam θ := by
  rw [segregationKernel_eq_gaussianPDFReal]
  exact ProbabilityTheory.gaussianPDFReal_pos 0 _ θ (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hlam))

/-- Strict positivity of `segregationKernel lam θ` for `0 < lam`. -/
theorem segregationKernel_pos {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    0 < segregationKernel lam θ :=
  segregationKernel_pos_of_ne_zero hlam.ne' θ

/-- Homogeneous scaling $\mathcal{G}_{\lambda / c}(\theta / c) = c\,\mathcal{G}_\lambda(\theta)$
for `0 < c`. -/
theorem segregationKernel_div {lam θ c : ℝ} (hc : 0 < c) :
    segregationKernel (lam / c) (θ / c) = c * segregationKernel lam θ := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · rw [segregationKernel_def, segregationKernel_def]
    have hc0 : c ≠ 0 := hc.ne'
    have hsqrt : (Real.sqrt (2 * Real.pi * (lam / c) ^ 2))⁻¹ =
        c * (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ := by
      have harg : 2 * Real.pi * (lam / c) ^ 2 = (2 * Real.pi * lam ^ 2) / c ^ 2 := by field_simp
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hc.le, inv_div, div_eq_mul_inv]
    have hexp : -(θ / c) ^ 2 / (2 * (lam / c) ^ 2) = -θ ^ 2 / (2 * lam ^ 2) := by field_simp
    rw [hsqrt, hexp, mul_assoc]

/-- Multiplicative scaling $\mathcal{G}_{c\lambda}(c\theta) = c^{-1}\mathcal{G}_\lambda(\theta)$
for `0 < c`. -/
theorem segregationKernel_mul {lam θ c : ℝ} (hc : 0 < c) :
    segregationKernel (c * lam) (c * θ) = c⁻¹ * segregationKernel lam θ := by
  have h := segregationKernel_div (lam := c * lam) (θ := c * θ) hc
  rw [mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne'] at h
  have hc0 : c ≠ 0 := hc.ne'
  field_simp at h ⊢; linarith

/-- `segregationKernel lam` is Lebesgue integrable on `ℝ`. -/
theorem integrable_segregationKernel (lam : ℝ) : Integrable (segregationKernel lam) := by
  have hfun : segregationKernel lam =
      ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk (lam ^ 2) (sq_nonneg lam)) :=
    funext (segregationKernel_eq_gaussianPDFReal lam)
  rw [hfun]; exact ProbabilityTheory.integrable_gaussianPDFReal _ _

/-- For `lam ≠ 0`, `segregationKernel lam` integrates to `1` over `ℝ`. -/
theorem integral_segregationKernel_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∫ θ : ℝ, segregationKernel lam θ = 1 := by
  simp_rw [segregationKernel_eq_gaussianPDFReal]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0
    (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hlam))

/-- Normalization $\int_{\mathbb{R}} \mathcal{G}_\lambda(\theta)\,\mathrm{d}\theta = 1$ for
`0 < lam`. -/
theorem integral_segregationKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ θ : ℝ, segregationKernel lam θ = 1 :=
  integral_segregationKernel_of_ne_zero hlam.ne'

/-- Shifted normalization
$\int_{\mathbb{R}} \mathcal{G}_\lambda(\theta - \mu)\,\mathrm{d}\theta = 1$ for `0 < lam`. -/
theorem integral_segregationKernel_sub {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) :
    ∫ θ : ℝ, segregationKernel lam (θ - μ) = 1 := by
  rw [integral_sub_right_eq_self (segregationKernel lam) μ]; exact integral_segregationKernel hlam

/-! ### 2. Population Size, Reproduction Operators, and Gaussian Equilibrium -/

/-- Local population size
$\varrho(t, x) = \int_{\theta_{\min}}^\infty f(t, x, \theta)\,\mathrm{d}\theta$
on $(\theta_{\min}, \infty)$. -/
noncomputable def popSize (θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ θ in Set.Ioi θ_min, f t x θ

theorem popSize_def (θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    popSize θ_min f t x = ∫ θ in Set.Ioi θ_min, f t x θ := by rfl

@[simp, grind =] theorem popSize_zero (θ_min t x : ℝ) : popSize θ_min 0 t x = 0 := by
  simp [popSize_def]

/-- `popSize θ_min` scales linearly under pointwise multiplication by a constant `c`. -/
theorem popSize_const_mul (θ_min c : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    popSize θ_min (fun t' x' θ ↦ c * f t' x' θ) t x = c * popSize θ_min f t x := by
  simp [popSize_def, integral_const_mul]

/-- `popSize θ_min f t x` is nonnegative whenever `f t x θ ≥ 0` on `(θ_min, ∞)`. -/
theorem popSize_nonneg {θ_min : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ∀ θ > θ_min, 0 ≤ f t x θ) : 0 ≤ popSize θ_min f t x :=
  setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦ hf θ hθ

/-- Rescaled local population size $\varrho(t, x) = \int_1^\infty f(t, x, \theta)\,\mathrm{d}\theta$
for traits $\theta > 1$. -/
noncomputable def rescaledPopSize (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ θ in Set.Ioi (1 : ℝ), f t x θ

theorem rescaledPopSize_def (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaledPopSize f t x = ∫ θ in Set.Ioi (1 : ℝ), f t x θ := by rfl

@[simp, grind =] theorem popSize_one (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    popSize 1 f t x = rescaledPopSize f t x := by rfl

/-- `rescaledPopSize` coincides with `popSize` at `θ_min = 1`. -/
theorem rescaledPopSize_eq_popSize_one (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaledPopSize f t x = popSize 1 f t x := by rfl

@[simp, grind =] theorem rescaledPopSize_zero (t x : ℝ) : rescaledPopSize 0 t x = 0 := by
  simp [rescaledPopSize_def]

/-- Clonal mutation-reproduction operator $f(t, x, \theta) + \sigma^2 \partial_{\theta\theta} f$. -/
noncomputable def asexualReprodOp (σ_sq : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  f t x θ + σ_sq * deriv (deriv (fun θ' ↦ f t x θ')) θ

theorem asexualReprodOp_def (σ_sq : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    asexualReprodOp σ_sq f t x θ = f t x θ + σ_sq * deriv (deriv (fun θ' ↦ f t x θ')) θ := by rfl

@[simp, grind =] theorem asexualReprodOp_zero (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    asexualReprodOp 0 f t x θ = f t x θ := by simp [asexualReprodOp_def]

@[simp, grind =] theorem asexualReprodOp_zero_density (σ_sq t x θ : ℝ) :
    asexualReprodOp σ_sq 0 t x θ = 0 := by simp [asexualReprodOp_def]

/-- Fisher's infinitesimal sexual reproduction operator on $(\theta_{\min}, \infty)^2$. -/
noncomputable def sexualReprodOp (θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  (∫ p in (Set.Ioi θ_min) ×ˢ (Set.Ioi θ_min),
    segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2)) /
    popSize θ_min f t x

theorem sexualReprodOp_def (θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    sexualReprodOp θ_min lam f t x θ =
      (∫ p in (Set.Ioi θ_min) ×ˢ (Set.Ioi θ_min),
        segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2)) /
        popSize θ_min f t x := by rfl

@[simp, grind =] theorem sexualReprodOp_zero_left (θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    sexualReprodOp θ_min 0 f t x θ = 0 := by simp [sexualReprodOp_def]

@[simp, grind =] theorem sexualReprodOp_zero_density (θ_min lam t x θ : ℝ) :
    sexualReprodOp θ_min lam 0 t x θ = 0 := by simp [sexualReprodOp_def]

/-- Rescaled sexual reproduction operator on $(1, \infty)^2$. -/
noncomputable def rescaledReprodOp (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  sexualReprodOp 1 lam f t x θ

theorem rescaledReprodOp_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    rescaledReprodOp lam f t x θ = sexualReprodOp 1 lam f t x θ := by rfl

@[simp, grind =] theorem sexualReprodOp_one (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    sexualReprodOp 1 lam f t x θ = rescaledReprodOp lam f t x θ := by rfl

/-- Explicit integral quotient formula for `rescaledReprodOp` on `(1, ∞)²`. -/
theorem rescaledReprodOp_eq (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    rescaledReprodOp lam f t x θ =
      (∫ p in (Set.Ioi (1 : ℝ)) ×ˢ (Set.Ioi (1 : ℝ)),
        segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2)) /
        rescaledPopSize f t x := by rfl

/-- Whenever `g` is integrable on `s`, the two-parent segregation integrand is integrable on
`s ×ˢ s`. -/
theorem integrableOn_segregationKernel_mul_prod_set {s : Set ℝ} {g : ℝ → ℝ}
    (lam θ : ℝ) (hg : IntegrableOn g s) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ segregationKernel lam (θ - (p.1 + p.2) / 2) * (g p.1 * g p.2))
      (s ×ˢ s) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ segregationKernel lam (θ - (p.1 + p.2) / 2)) := by
    simp only [segregationKernel_def]; fun_prop
  refine (hg.mul_prod hg).bdd_mul (c := (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹)
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (segregationKernel_nonneg lam _)]
  exact segregationKernel_le lam _

/-- Automatic 2D integrability of the sexual reproduction integrand on
`(Set.Ioi θ_min) ×ˢ (Set.Ioi θ_min)` from 1D integrability on `Set.Ioi θ_min`. -/
theorem integrableOn_segregationKernel_mul_prod {θ_min : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (lam θ : ℝ) (hf : IntegrableOn (f t x) (Set.Ioi θ_min)) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2))
      ((Set.Ioi θ_min) ×ˢ (Set.Ioi θ_min)) :=
  integrableOn_segregationKernel_mul_prod_set lam θ hf

/-- Fubini iterated-integral representation of `sexualReprodOp` under `IntegrableOn`. -/
theorem sexualReprodOp_eq_iterated_integral {θ_min : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (lam θ : ℝ) (hf : IntegrableOn (f t x) (Set.Ioi θ_min)) :
    sexualReprodOp θ_min lam f t x θ =
      (∫ θ₁ in Set.Ioi θ_min, ∫ θ₂ in Set.Ioi θ_min,
        segregationKernel lam (θ - (θ₁ + θ₂) / 2) * (f t x θ₁ * f t x θ₂)) /
        popSize θ_min f t x := by
  rw [sexualReprodOp_def]; congr 1
  have hint := integrableOn_segregationKernel_mul_prod lam θ hf
  rw [Measure.volume_eq_prod] at hint ⊢
  exact setIntegral_prod _ hint

/-- Nonnegativity of `sexualReprodOp` for nonnegative trait profiles. -/
theorem sexualReprodOp_nonneg {θ_min lam : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {t x θ : ℝ}
    (hf : ∀ θ' > θ_min, 0 ≤ f t x θ') : 0 ≤ sexualReprodOp θ_min lam f t x θ := by
  rw [sexualReprodOp_def]
  refine div_nonneg (setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_)
    (popSize_nonneg hf)
  exact mul_nonneg (segregationKernel_nonneg _ _) (mul_nonneg (hf p.1 hp.1) (hf p.2 hp.2))

/-- Untruncated Fisher infinitesimal sexual reproduction operator over all traits on `ℝ`. -/
noncomputable def untruncatedReprodOp (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  (∫ p : ℝ × ℝ, segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2)) /
    (∫ θ' : ℝ, f t x θ')

theorem untruncatedReprodOp_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    untruncatedReprodOp lam f t x θ =
      (∫ p : ℝ × ℝ, segregationKernel lam (θ - (p.1 + p.2) / 2) * (f t x p.1 * f t x p.2)) /
        (∫ θ' : ℝ, f t x θ') := by rfl

/-- Integrability of the untruncated two-parent segregation integrand on `ℝ × ℝ`. -/
theorem integrable_segregationKernel_mul_prod {g : ℝ → ℝ} (lam θ : ℝ) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦
      segregationKernel lam (θ - (p.1 + p.2) / 2) * (g p.1 * g p.2)) := by
  rw [← integrableOn_univ, ← Set.univ_prod_univ]
  exact integrableOn_segregationKernel_mul_prod_set lam θ hg.integrableOn

/-- Normalized Gaussian trait profile $(2\sqrt{\pi}\lambda)^{-1}\exp(-(\theta - \theta_0)^2 /
(4\lambda^2))$ with equilibrium variance $2\lambda^2$. -/
noncomputable def gaussianTraitProfile (lam θ₀ θ : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi * lam)⁻¹ * Real.exp (-(θ - θ₀) ^ 2 / (4 * lam ^ 2))

theorem gaussianTraitProfile_def (lam θ₀ θ : ℝ) :
    gaussianTraitProfile lam θ₀ θ =
      (2 * Real.sqrt Real.pi * lam)⁻¹ * Real.exp (-(θ - θ₀) ^ 2 / (4 * lam ^ 2)) := by rfl

/-- Identification of `gaussianTraitProfile` with `ProbabilityTheory.gaussianPDFReal` of mean `θ₀`
and variance `2 * lam ^ 2` for `0 ≤ lam`. -/
theorem gaussianTraitProfile_eq_gaussianPDFReal {lam : ℝ} (hlam : 0 ≤ lam) (θ₀ θ : ℝ) :
    gaussianTraitProfile lam θ₀ θ =
      ProbabilityTheory.gaussianPDFReal θ₀ (NNReal.mk (2 * lam ^ 2) (by positivity)) θ := by
  rw [gaussianTraitProfile_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * lam ^ 2)) = 2 * Real.sqrt Real.pi * lam := by
    rw [show 2 * Real.pi * (2 * lam ^ 2) = (2 * lam) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [hsqrt, show (2 : ℝ) * (2 * lam ^ 2) = 4 * lam ^ 2 by ring]

/-- Strict positivity of `gaussianTraitProfile lam θ₀ θ` for `0 < lam`. -/
theorem gaussianTraitProfile_pos {lam : ℝ} (hlam : 0 < lam) (θ₀ θ : ℝ) :
    0 < gaussianTraitProfile lam θ₀ θ := by
  rw [gaussianTraitProfile_eq_gaussianPDFReal hlam.le]
  exact ProbabilityTheory.gaussianPDFReal_pos θ₀ _ θ
    (NNReal.coe_ne_zero.mp (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam.ne')))

/-- Integrability of `gaussianTraitProfile lam θ₀` on `ℝ` for `0 < lam`. -/
theorem integrable_gaussianTraitProfile {lam : ℝ} (hlam : 0 < lam) (θ₀ : ℝ) :
    Integrable (gaussianTraitProfile lam θ₀) := by
  have hfun : gaussianTraitProfile lam θ₀ =
      ProbabilityTheory.gaussianPDFReal θ₀ (NNReal.mk (2 * lam ^ 2) (by positivity)) :=
    funext (gaussianTraitProfile_eq_gaussianPDFReal hlam.le θ₀)
  rw [hfun]; exact ProbabilityTheory.integrable_gaussianPDFReal _ _

/-- Total mass of `gaussianTraitProfile lam θ₀` on `ℝ` equals `1` for `0 < lam`. -/
theorem integral_gaussianTraitProfile {lam : ℝ} (hlam : 0 < lam) (θ₀ : ℝ) :
    ∫ θ : ℝ, gaussianTraitProfile lam θ₀ θ = 1 := by
  simp_rw [gaussianTraitProfile_eq_gaussianPDFReal hlam.le]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one θ₀
    (NNReal.coe_ne_zero.mp (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam.ne')))

/-- Exact 2D Gaussian convolution identity for Fisher's infinitesimal model: a Gaussian trait
distribution with variance $2\lambda^2$ reproduces itself under parental averaging and segregation
of variance $\lambda^2$. -/
theorem integral_segregationKernel_gaussianTraitProfile {lam : ℝ} (hlam : 0 < lam) (θ₀ θ : ℝ) :
    (∫ p : ℝ × ℝ,
      segregationKernel lam (θ - (p.1 + p.2) / 2) *
        (gaussianTraitProfile lam θ₀ p.1 * gaussianTraitProfile lam θ₀ p.2)) =
      gaussianTraitProfile lam θ₀ θ := by
  have hint := integrable_segregationKernel_mul_prod lam θ
    (integrable_gaussianTraitProfile hlam θ₀)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hsq : ∀ θ₁ θ₂ : ℝ,
      segregationKernel lam (θ - (θ₁ + θ₂) / 2) *
          (gaussianTraitProfile lam θ₀ θ₁ * gaussianTraitProfile lam θ₀ θ₂) =
        ((Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ * (2 * Real.sqrt Real.pi * lam)⁻¹ ^ 2 *
          Real.exp (-(θ - θ₀) ^ 2 / (4 * lam ^ 2))) *
          Real.exp (-(1 / (3 * lam ^ 2)) * (θ₁ - (θ₀ + (θ - θ₀) / 2)) ^ 2) *
          Real.exp (-(3 / (8 * lam ^ 2)) * (θ₂ - ((2 * θ + 2 * θ₀ - θ₁) / 3)) ^ 2) := by
    intro θ₁ θ₂
    rw [segregationKernel_def, gaussianTraitProfile_def, gaussianTraitProfile_def]
    have hexp :
        -(θ - (θ₁ + θ₂) / 2) ^ 2 / (2 * lam ^ 2) +
            (-(θ₁ - θ₀) ^ 2 / (4 * lam ^ 2) + -(θ₂ - θ₀) ^ 2 / (4 * lam ^ 2)) =
          -(θ - θ₀) ^ 2 / (4 * lam ^ 2) +
            (-(1 / (3 * lam ^ 2)) * (θ₁ - (θ₀ + (θ - θ₀) / 2)) ^ 2 +
              -(3 / (8 * lam ^ 2)) * (θ₂ - ((2 * θ + 2 * θ₀ - θ₁) / 3)) ^ 2) := by
      field_simp; ring
    have hmul :
        Real.exp (-(θ - (θ₁ + θ₂) / 2) ^ 2 / (2 * lam ^ 2)) *
            Real.exp (-(θ₁ - θ₀) ^ 2 / (4 * lam ^ 2)) *
            Real.exp (-(θ₂ - θ₀) ^ 2 / (4 * lam ^ 2)) =
          Real.exp (-(θ - θ₀) ^ 2 / (4 * lam ^ 2)) *
            Real.exp (-(1 / (3 * lam ^ 2)) * (θ₁ - (θ₀ + (θ - θ₀) / 2)) ^ 2) *
            Real.exp (-(3 / (8 * lam ^ 2)) * (θ₂ - ((2 * θ + 2 * θ₀ - θ₁) / 3)) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, hexp, Real.exp_add, Real.exp_add, mul_assoc]
    linear_combination (Real.sqrt (2 * Real.pi * lam ^ 2))⁻¹ *
      (2 * Real.sqrt Real.pi * lam)⁻¹ ^ 2 * hmul
  simp_rw [hsq]
  have h_inner : ∀ θ₁ : ℝ,
      ∫ θ₂ : ℝ, Real.exp (-(3 / (8 * lam ^ 2)) * (θ₂ - ((2 * θ + 2 * θ₀ - θ₁) / 3)) ^ 2) =
        Real.sqrt (Real.pi / (3 / (8 * lam ^ 2))) := fun θ₁ ↦ by
    rw [integral_sub_right_eq_self
      (fun u ↦ Real.exp (-(3 / (8 * lam ^ 2)) * u ^ 2)) ((2 * θ + 2 * θ₀ - θ₁) / 3)]
    exact integral_gaussian (3 / (8 * lam ^ 2))
  simp_rw [integral_const_mul, h_inner, integral_mul_const, integral_const_mul]
  rw [integral_sub_right_eq_self
    (fun u ↦ Real.exp (-(1 / (3 * lam ^ 2)) * u ^ 2)) (θ₀ + (θ - θ₀) / 2),
    integral_gaussian (1 / (3 * lam ^ 2)), gaussianTraitProfile_def]
  have hprod_sqrt :
      Real.sqrt (Real.pi / (1 / (3 * lam ^ 2))) * Real.sqrt (Real.pi / (3 / (8 * lam ^ 2))) =
        2 * Real.sqrt 2 * Real.pi * lam ^ 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show (Real.pi / (1 / (3 * lam ^ 2))) * (Real.pi / (3 / (8 * lam ^ 2))) =
        2 * (2 * Real.pi * lam ^ 2) ^ 2 by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hsqrt_lam : Real.sqrt (2 * Real.pi * lam ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * lam := by
    rw [show 2 * Real.pi * lam ^ 2 = 2 * (Real.pi * lam ^ 2) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hlam.le]; ring
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [mul_assoc _ (Real.sqrt (Real.pi / (1 / (3 * lam ^ 2)))) _, hprod_sqrt, hsqrt_lam]
  field_simp
  exact (Real.sq_sqrt Real.pi_nonneg).symm

/-- Any Gaussian trait profile family with variance $2\lambda^2$ and center $\theta_0(t, x)$ is an
exact equilibrium of `untruncatedReprodOp lam`. -/
theorem untruncatedReprodOp_gaussianTraitProfile_family {lam : ℝ} (hlam : 0 < lam)
    (θ₀ : ℝ → ℝ → ℝ) (t x θ : ℝ) :
    untruncatedReprodOp lam (fun t' x' θ' ↦ gaussianTraitProfile lam (θ₀ t' x') θ') t x θ =
      gaussianTraitProfile lam (θ₀ t x) θ := by
  rw [untruncatedReprodOp_def, integral_gaussianTraitProfile hlam (θ₀ t x), div_one]
  exact integral_segregationKernel_gaussianTraitProfile hlam (θ₀ t x) θ

/-- For `0 < lam` and constant center `θ₀`, `gaussianTraitProfile lam θ₀` is a fixed point of
`untruncatedReprodOp lam`. -/
theorem untruncatedReprodOp_gaussianTraitProfile {lam : ℝ} (hlam : 0 < lam) (θ₀ t x θ : ℝ) :
    untruncatedReprodOp lam (fun _ _ θ' ↦ gaussianTraitProfile lam θ₀ θ') t x θ =
      gaussianTraitProfile lam θ₀ θ :=
  untruncatedReprodOp_gaussianTraitProfile_family hlam (fun _ _ ↦ θ₀) t x θ

/-! ### 3. Unrescaled & Rescaled PDEs and Nondimensionalization Equivalence -/

/-- Pointwise solution predicate for the unrescaled reaction-diffusion-reproduction equation
$\partial_t f = r(B[f] - K^{-1} \varrho f) + \theta\,\partial_{xx} f$, with explicit integrability,
positivity, and differentiability guards. -/
def IsUnrescaledPDESolutionAt (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : Prop :=
  IntegrableOn (f t x) (Set.Ioi θ_min) ∧ 0 < popSize θ_min f t x ∧
    DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
    DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
    deriv (fun t' ↦ f t' x θ) t =
      r * (sexualReprodOp θ_min lam f t x θ - K⁻¹ * popSize θ_min f t x * f t x θ) +
        θ * deriv (deriv (fun x' ↦ f t x' θ)) x

theorem isUnrescaledPDESolutionAt_def (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsUnrescaledPDESolutionAt r K θ_min lam f t x θ =
      (IntegrableOn (f t x) (Set.Ioi θ_min) ∧ 0 < popSize θ_min f t x ∧
        DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
        DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
        deriv (fun t' ↦ f t' x θ) t =
          r * (sexualReprodOp θ_min lam f t x θ - K⁻¹ * popSize θ_min f t x * f t x θ) +
            θ * deriv (deriv (fun x' ↦ f t x' θ)) x) := by rfl

@[simp, grind =]
theorem isUnrescaledPDESolutionAt_iff (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsUnrescaledPDESolutionAt r K θ_min lam f t x θ ↔
      IntegrableOn (f t x) (Set.Ioi θ_min) ∧ 0 < popSize θ_min f t x ∧
        DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
        DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
        deriv (fun t' ↦ f t' x θ) t =
          r * (sexualReprodOp θ_min lam f t x θ - K⁻¹ * popSize θ_min f t x * f t x θ) +
            θ * deriv (deriv (fun x' ↦ f t x' θ)) x := by rfl

/-- Global solution predicate for the unrescaled PDE on `t > 0`, `x ∈ ℝ`, `θ > θ_min`. -/
def IsUnrescaledPDESolution (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x : ℝ, ∀ θ > θ_min, IsUnrescaledPDESolutionAt r K θ_min lam f t x θ

theorem isUnrescaledPDESolution_def (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsUnrescaledPDESolution r K θ_min lam f =
      ∀ t > 0, ∀ x : ℝ, ∀ θ > θ_min, IsUnrescaledPDESolutionAt r K θ_min lam f t x θ := by rfl

@[simp, grind =] theorem isUnrescaledPDESolution_iff (r K θ_min lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsUnrescaledPDESolution r K θ_min lam f ↔
      ∀ t > 0, ∀ x : ℝ, ∀ θ > θ_min, IsUnrescaledPDESolutionAt r K θ_min lam f t x θ := by rfl

/-- Pointwise solution predicate for the nondimensionalized PDE
$\partial_t f = B[f] - \varrho f + \theta\,\partial_{xx} f$ with explicit guards. -/
def IsRescaledPDESolutionAt (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : Prop :=
  IntegrableOn (f t x) (Set.Ioi 1) ∧ 0 < rescaledPopSize f t x ∧
    DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
    DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
    deriv (fun t' ↦ f t' x θ) t =
      rescaledReprodOp lam f t x θ - rescaledPopSize f t x * f t x θ +
        θ * deriv (deriv (fun x' ↦ f t x' θ)) x

theorem isRescaledPDESolutionAt_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsRescaledPDESolutionAt lam f t x θ =
      (IntegrableOn (f t x) (Set.Ioi 1) ∧ 0 < rescaledPopSize f t x ∧
        DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
        DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
        deriv (fun t' ↦ f t' x θ) t =
          rescaledReprodOp lam f t x θ - rescaledPopSize f t x * f t x θ +
            θ * deriv (deriv (fun x' ↦ f t x' θ)) x) := by rfl

@[simp, grind =]
theorem isRescaledPDESolutionAt_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsRescaledPDESolutionAt lam f t x θ ↔
      IntegrableOn (f t x) (Set.Ioi 1) ∧ 0 < rescaledPopSize f t x ∧
        DifferentiableAt ℝ (fun t' ↦ f t' x θ) t ∧ DifferentiableAt ℝ (fun x' ↦ f t x' θ) x ∧
        DifferentiableAt ℝ (deriv (fun x' ↦ f t x' θ)) x ∧
        deriv (fun t' ↦ f t' x θ) t =
          rescaledReprodOp lam f t x θ - rescaledPopSize f t x * f t x θ +
            θ * deriv (deriv (fun x' ↦ f t x' θ)) x := by rfl

/-- Global solution predicate for the rescaled PDE on `t > 0`, `x ∈ ℝ`, `θ > 1`. -/
def IsRescaledPDESolution (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t > 0, ∀ x : ℝ, ∀ θ > 1, IsRescaledPDESolutionAt lam f t x θ

theorem isRescaledPDESolution_def (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsRescaledPDESolution lam f =
      ∀ t > 0, ∀ x : ℝ, ∀ θ > 1, IsRescaledPDESolutionAt lam f t x θ := by rfl

@[simp, grind =] theorem isRescaledPDESolution_iff (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsRescaledPDESolution lam f ↔
      ∀ t > 0, ∀ x : ℝ, ∀ θ > 1, IsRescaledPDESolutionAt lam f t x θ := by rfl

/-- At unit parameters `(1, 1, 1)`, `IsUnrescaledPDESolutionAt` reduces to
`IsRescaledPDESolutionAt`. -/
theorem isUnrescaledPDESolutionAt_one (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsUnrescaledPDESolutionAt 1 1 1 lam f t x θ ↔ IsRescaledPDESolutionAt lam f t x θ := by
  simp [IsUnrescaledPDESolutionAt, IsRescaledPDESolutionAt]

/-- Nondimensionalization map $f(t, x, \theta) = (\theta_{\min} / K)\,\boldsymbol{f}(t / r,
\sqrt{\theta_{\min} / r}\,x, \theta_{\min}\theta)$. -/
noncomputable def rescaleDensity (r K θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  (θ_min / K) * f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ)

theorem rescaleDensity_def (r K θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    rescaleDensity r K θ_min f t x θ =
      (θ_min / K) * f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ) := by rfl

/-- Inverse nondimensionalization map $\boldsymbol{f}(\boldsymbol{t}, \boldsymbol{x},
\boldsymbol{\theta}) = (K / \theta_{\min})\,f(r\boldsymbol{t},
\sqrt{r / \theta_{\min}}\,\boldsymbol{x}, \boldsymbol{\theta} / \theta_{\min})$. -/
noncomputable def unrescaleDensity (r K θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) : ℝ :=
  (K / θ_min) * f (r * t) (Real.sqrt (r / θ_min) * x) (θ / θ_min)

theorem unrescaleDensity_def (r K θ_min : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    unrescaleDensity r K θ_min f t x θ =
      (K / θ_min) * f (r * t) (Real.sqrt (r / θ_min) * x) (θ / θ_min) := by rfl

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Real.sqrt (a / b) * (Real.sqrt (b / a) * x) = x := by
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ hb.ne', div_self ha.ne', Real.sqrt_one, one_mul]

/-- `unrescaleDensity` is a left inverse to `rescaleDensity` for `0 < r`, `K ≠ 0`, `0 < θ_min`. -/
theorem unrescaleDensity_rescaleDensity {r K θ_min : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : 0 < θ_min) (f : ℝ → ℝ → ℝ → ℝ) :
    unrescaleDensity r K θ_min (rescaleDensity r K θ_min f) = f := by
  ext t x θ
  rw [unrescaleDensity_def, rescaleDensity_def, mul_div_cancel_left₀ t hr.ne',
    sqrt_div_mul_sqrt_div hθ hr x, mul_div_cancel₀ θ hθ.ne']
  field_simp

/-- `rescaleDensity` is a left inverse to `unrescaleDensity` for `0 < r`, `K ≠ 0`, `0 < θ_min`. -/
theorem rescaleDensity_unrescaleDensity {r K θ_min : ℝ}
    (hr : 0 < r) (hK : K ≠ 0) (hθ : 0 < θ_min) (f : ℝ → ℝ → ℝ → ℝ) :
    rescaleDensity r K θ_min (unrescaleDensity r K θ_min f) = f := by
  ext t x θ
  rw [rescaleDensity_def, unrescaleDensity_def, mul_div_cancel₀ t hr.ne',
    sqrt_div_mul_sqrt_div hr hθ x, mul_div_cancel_left₀ θ hθ.ne']
  field_simp

/-- Trait-integrability equivalence between `rescaleDensity` on `(1, ∞)` and `f` on
`(θ_min, ∞)`. -/
theorem integrableOn_rescaleDensity_iff {r K θ_min : ℝ}
    (hK : K ≠ 0) (hθ : 0 < θ_min) (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    IntegrableOn (rescaleDensity r K θ_min f t x) (Set.Ioi 1) ↔
      IntegrableOn (f (t / r) (Real.sqrt (θ_min / r) * x)) (Set.Ioi θ_min) := by
  have hc : θ_min / K ≠ 0 := div_ne_zero hθ.ne' hK
  have hfun : rescaleDensity r K θ_min f t x =
      fun θ ↦ (θ_min / K) * f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ) :=
    funext (rescaleDensity_def r K θ_min f t x)
  rw [hfun, IntegrableOn, integrable_const_mul_iff hc.isUnit, ← IntegrableOn,
    integrableOn_Ioi_comp_mul_left_iff _ 1 hθ, mul_one]

/-- Exact scaling law for local population size under nondimensionalization. -/
theorem rescaledPopSize_rescaleDensity {r K θ_min : ℝ}
    (hθ : 0 < θ_min) (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaledPopSize (rescaleDensity r K θ_min f) t x =
      K⁻¹ * popSize θ_min f (t / r) (Real.sqrt (θ_min / r) * x) := by
  rw [rescaledPopSize_def, popSize_def]
  simp_rw [rescaleDensity_def, integral_const_mul]
  rw [integral_comp_mul_left_Ioi _ 1 hθ, mul_one, smul_eq_mul]
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  field_simp

/-- Exact scaling law for the sexual reproduction operator under nondimensionalization. -/
theorem rescaledReprodOp_rescaleDensity {r K θ_min lam : ℝ}
    (hK : K ≠ 0) (hθ : 0 < θ_min) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ)
    (hf : IntegrableOn (f (t / r) (Real.sqrt (θ_min / r) * x)) (Set.Ioi θ_min)) :
    rescaledReprodOp (lam / θ_min) (rescaleDensity r K θ_min f) t x θ =
      (θ_min / K) *
        sexualReprodOp θ_min lam f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ) := by
  have hf_res : IntegrableOn (rescaleDensity r K θ_min f t x) (Set.Ioi 1) :=
    (integrableOn_rescaleDensity_iff hK hθ f t x).mpr hf
  rw [rescaledReprodOp_def, sexualReprodOp_eq_iterated_integral _ _ hf_res,
    sexualReprodOp_eq_iterated_integral _ _ hf, popSize_one, rescaledPopSize_rescaleDensity hθ]
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  have hpoint : ∀ θ₁ θ₂ : ℝ,
      segregationKernel (lam / θ_min) (θ - (θ₁ + θ₂) / 2) *
          (rescaleDensity r K θ_min f t x θ₁ * rescaleDensity r K θ_min f t x θ₂) =
        (θ_min ^ 3 / K ^ 2) *
          (segregationKernel lam (θ_min * θ - (θ_min * θ₁ + θ_min * θ₂) / 2) *
            (f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₁) *
              f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₂))) := fun θ₁ θ₂ ↦ by
    rw [show θ - (θ₁ + θ₂) / 2 = (θ_min * θ - (θ_min * θ₁ + θ_min * θ₂) / 2) / θ_min by field_simp,
      segregationKernel_div hθ, rescaleDensity_def, rescaleDensity_def]; ring
  simp_rw [hpoint, integral_const_mul]
  have hinner : ∀ θ₁ : ℝ,
      (∫ θ₂ in Set.Ioi (1 : ℝ),
        segregationKernel lam (θ_min * θ - (θ_min * θ₁ + θ_min * θ₂) / 2) *
          (f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₁) *
            f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₂))) =
      θ_min⁻¹ * ∫ u₂ in Set.Ioi θ_min,
        segregationKernel lam (θ_min * θ - (θ_min * θ₁ + u₂) / 2) *
          (f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₁) *
            f (t / r) (Real.sqrt (θ_min / r) * x) u₂) := fun θ₁ ↦ by
    simpa [mul_one, smul_eq_mul] using integral_comp_mul_left_Ioi
      (fun u₂ ↦ segregationKernel lam (θ_min * θ - (θ_min * θ₁ + u₂) / 2) *
        (f (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ₁) *
          f (t / r) (Real.sqrt (θ_min / r) * x) u₂)) 1 hθ
  simp_rw [hinner, integral_const_mul]
  have houter := integral_comp_mul_left_Ioi
    (fun u₁ ↦ ∫ u₂ in Set.Ioi θ_min, segregationKernel lam (θ_min * θ - (u₁ + u₂) / 2) *
      (f (t / r) (Real.sqrt (θ_min / r) * x) u₁ *
        f (t / r) (Real.sqrt (θ_min / r) * x) u₂)) 1 hθ
  simp only [mul_one, smul_eq_mul] at houter
  rw [houter]; field_simp

private lemma differentiableAt_const_mul_comp_mul_iff {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (g : ℝ → ℝ) (y : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ c * g (a * y')) y ↔ DifferentiableAt ℝ g (a * y) := by
  constructor
  · intro h
    have hy : a⁻¹ * id (a * y) = y := by simp [ha]
    have h' : DifferentiableAt ℝ (fun y' ↦ c * g (a * y')) (a⁻¹ * id (a * y)) := by rwa [hy]
    have hcomp := (h'.comp (a * y) (differentiableAt_id.const_mul a⁻¹)).const_mul c⁻¹
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def, id_eq]
    rw [inv_mul_cancel_left₀ hc, mul_inv_cancel_left₀ ha]
  · exact fun hg ↦ (hg.comp y (differentiableAt_id.const_mul a)).const_mul c

private lemma deriv_const_mul_comp_mul {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (g : ℝ → ℝ) (y : ℝ) :
    deriv (fun y' ↦ c * g (a * y')) y = c * a * deriv g (a * y) := by
  by_cases hg : DifferentiableAt ℝ g (a * y)
  · have hlin : HasDerivAt (fun y' ↦ a * y') a y := by
      simpa [mul_one] using (hasDerivAt_id y).const_mul a
    have hcomp : HasDerivAt (fun y' ↦ c * g (a * y')) (c * (deriv g (a * y) * a)) y :=
      (hg.hasDerivAt.comp y hlin).const_mul c
    rw [hcomp.deriv]; ring
  · have hng : ¬ DifferentiableAt ℝ (fun y' ↦ c * g (a * y')) y := by
      rwa [differentiableAt_const_mul_comp_mul_iff hc ha]
    rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, mul_zero]

/-- Pointwise equivalence between the rescaled PDE for `rescaleDensity r K θ_min f` and the
unrescaled PDE for `f`. -/
theorem isRescaledPDESolutionAt_rescaleDensity_iff {r K θ_min : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min) (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsRescaledPDESolutionAt (lam / θ_min) (rescaleDensity r K θ_min f) t x θ ↔
      IsUnrescaledPDESolutionAt r K θ_min lam f
        (t / r) (Real.sqrt (θ_min / r) * x) (θ_min * θ) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hK0 : K ≠ 0 := hK.ne'
  have hθ0 : θ_min ≠ 0 := hθ.ne'
  have hc0 : θ_min / K ≠ 0 := div_ne_zero hθ0 hK0
  have ha_t : r⁻¹ ≠ 0 := inv_ne_zero hr0
  have ha_x : Real.sqrt (θ_min / r) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hθ hr)).ne'
  let gt : ℝ → ℝ := fun z ↦ f z (Real.sqrt (θ_min / r) * x) (θ_min * θ)
  let gx : ℝ → ℝ := fun z ↦ f (t / r) z (θ_min * θ)
  have ht_fun : (fun t' ↦ rescaleDensity r K θ_min f t' x θ) =
      fun t' ↦ (θ_min / K) * gt (r⁻¹ * t') := by
    ext t'; simp [rescaleDensity_def, gt, div_eq_inv_mul]
  have hx_fun : (fun x' ↦ rescaleDensity r K θ_min f t x' θ) =
      fun x' ↦ (θ_min / K) * gx (Real.sqrt (θ_min / r) * x') := rfl
  have hx_deriv : deriv (fun x' ↦ rescaleDensity r K θ_min f t x' θ) =
      fun x' ↦ ((θ_min / K) * Real.sqrt (θ_min / r)) *
        deriv gx (Real.sqrt (θ_min / r) * x') := by
    ext x'; rw [hx_fun]; exact deriv_const_mul_comp_mul hc0 ha_x gx x'
  rw [IsRescaledPDESolutionAt, IsUnrescaledPDESolutionAt,
    integrableOn_rescaleDensity_iff hK0 hθ, rescaledPopSize_rescaleDensity hθ]
  refine and_congr_right fun hf_int ↦ ?_
  have hdt_iff :
      DifferentiableAt ℝ (fun t' ↦ rescaleDensity r K θ_min f t' x θ) t ↔
        DifferentiableAt ℝ gt (t / r) := by
    rw [ht_fun, differentiableAt_const_mul_comp_mul_iff hc0 ha_t gt t, inv_mul_eq_div]
  have hdx_iff :
      DifferentiableAt ℝ (fun x' ↦ rescaleDensity r K θ_min f t x' θ) x ↔
        DifferentiableAt ℝ gx (Real.sqrt (θ_min / r) * x) := by
    rw [hx_fun]; exact differentiableAt_const_mul_comp_mul_iff hc0 ha_x gx x
  have hdxx_iff :
      DifferentiableAt ℝ (deriv (fun x' ↦ rescaleDensity r K θ_min f t x' θ)) x ↔
        DifferentiableAt ℝ (deriv gx) (Real.sqrt (θ_min / r) * x) := by
    rw [hx_deriv]
    exact differentiableAt_const_mul_comp_mul_iff (mul_ne_zero hc0 ha_x) ha_x (deriv gx) x
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr hK), hdt_iff, hdx_iff, hdxx_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hdt_val :
      deriv (fun t' ↦ rescaleDensity r K θ_min f t' x θ) t =
        (θ_min / K) * r⁻¹ * deriv gt (t / r) := by
    rw [ht_fun, deriv_const_mul_comp_mul hc0 ha_t gt t, inv_mul_eq_div]
  have hdxx_val :
      deriv (deriv (fun x' ↦ rescaleDensity r K θ_min f t x' θ)) x =
        (θ_min / K) * (θ_min / r) * deriv (deriv gx) (Real.sqrt (θ_min / r) * x) := by
    rw [hx_deriv, deriv_const_mul_comp_mul (mul_ne_zero hc0 ha_x) ha_x (deriv gx) x,
      mul_assoc (θ_min / K), Real.mul_self_sqrt (div_nonneg hθ.le hr.le)]
  rw [rescaledReprodOp_rescaleDensity hK0 hθ f t x θ hf_int, hdt_val, hdxx_val, rescaleDensity_def]
  constructor <;> intro heq
  · have hmul := congr_arg (fun v ↦ (K * r / θ_min) * v) heq; field_simp at hmul ⊢; linarith
  · have hmul := congr_arg (fun v ↦ (θ_min / (K * r)) * v) heq; field_simp at hmul ⊢; linarith

/-- Pointwise equivalence between the unrescaled PDE for `unrescaleDensity` and the rescaled PDE. -/
theorem isUnrescaledPDESolutionAt_unrescaleDensity_iff {r K θ_min : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min) (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t x θ : ℝ) :
    IsUnrescaledPDESolutionAt r K θ_min lam (unrescaleDensity r K θ_min f) t x θ ↔
      IsRescaledPDESolutionAt (lam / θ_min) f (r * t) (Real.sqrt (r / θ_min) * x) (θ / θ_min) := by
  have h := isRescaledPDESolutionAt_rescaleDensity_iff hr hK hθ lam
    (unrescaleDensity r K θ_min f) (r * t) (Real.sqrt (r / θ_min) * x) (θ / θ_min)
  rw [rescaleDensity_unrescaleDensity hr hK.ne' hθ, mul_div_cancel_left₀ t hr.ne',
    sqrt_div_mul_sqrt_div hθ hr x, mul_div_cancel₀ θ hθ.ne'] at h
  exact h.symm

/-- Exact global nondimensionalization equivalence between `IsRescaledPDESolution` and
`IsUnrescaledPDESolution` for `0 < r`, `0 < K`, `0 < θ_min`. -/
theorem isRescaledPDESolution_rescaleDensity_iff {r K θ_min : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min) (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsRescaledPDESolution (lam / θ_min) (rescaleDensity r K θ_min f) ↔
      IsUnrescaledPDESolution r K θ_min lam f := by
  constructor
  · intro hres t ht x θ hθ_gt
    have hpt := (isRescaledPDESolutionAt_rescaleDensity_iff hr hK hθ lam f
      (r * t) (Real.sqrt (r / θ_min) * x) (θ / θ_min)).mp
      (hres (r * t) (mul_pos hr ht) (Real.sqrt (r / θ_min) * x) (θ / θ_min)
        ((one_lt_div hθ).mpr hθ_gt))
    rwa [mul_div_cancel_left₀ t hr.ne', sqrt_div_mul_sqrt_div hθ hr x,
      mul_div_cancel₀ θ hθ.ne'] at hpt
  · intro hunres t ht x θ hθ_gt
    exact (isRescaledPDESolutionAt_rescaleDensity_iff hr hK hθ lam f t x θ).mpr
      (hunres (t / r) (div_pos ht hr) (Real.sqrt (θ_min / r) * x) (θ_min * θ) (by nlinarith))

/-- Dual global equivalence for `unrescaleDensity`. -/
theorem isUnrescaledPDESolution_unrescaleDensity_iff {r K θ_min : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ_min) (lam : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    IsUnrescaledPDESolution r K θ_min lam (unrescaleDensity r K θ_min f) ↔
      IsRescaledPDESolution (lam / θ_min) f := by
  rw [← isRescaledPDESolution_rescaleDensity_iff hr hK hθ lam,
    rescaleDensity_unrescaleDensity hr hK.ne' hθ]

/-! #### Pointwise PDE Witnesses -/

private lemma hasDerivAt_neg_exp_one_sub (θ : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (1 - x)) (Real.exp (1 - θ)) θ := by
  convert ((hasDerivAt_id' θ).const_sub 1).exp.const_mul (-1) using 1 <;> [ext x; skip] <;> ring

private lemma tendsto_neg_exp_one_sub :
    Filter.Tendsto (fun θ : ℝ ↦ -Real.exp (1 - θ)) Filter.atTop (nhds 0) := by
  simp_rw [show ∀ θ : ℝ, 1 - θ = -θ + 1 by intro θ; ring]
  simpa using (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_atBot_add_const_right _ 1 Filter.tendsto_neg_atTop_atBot)).neg

private lemma integrableOn_exp_one_sub :
    IntegrableOn (fun θ : ℝ ↦ Real.exp (1 - θ)) (Set.Ioi 1) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun θ _ ↦ hasDerivAt_neg_exp_one_sub θ)
    (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_exp_one_sub

private lemma integral_exp_one_sub : ∫ θ in Set.Ioi (1 : ℝ), Real.exp (1 - θ) = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' (a := 1)
    (fun θ _ ↦ hasDerivAt_neg_exp_one_sub θ) (fun _ _ ↦ (Real.exp_pos _).le) tendsto_neg_exp_one_sub

private noncomputable def witnessDensity (c t _ θ : ℝ) : ℝ :=
  Real.exp (1 - θ) * (1 + c * (t - 1))

private lemma isRescaledPDESolutionAt_witnessDensity_iff (lam c : ℝ) :
    IsRescaledPDESolutionAt lam (witnessDensity c) 1 0 2 ↔
      Real.exp (-1) * c =
        rescaledReprodOp lam (witnessDensity 0) 1 0 2 - Real.exp (-1) := by
  have hslice : witnessDensity c 1 0 = fun θ ↦ Real.exp (1 - θ) := by ext θ; simp [witnessDensity]
  have hslice0 : witnessDensity 0 1 0 = fun θ ↦ Real.exp (1 - θ) := by ext θ; simp [witnessDensity]
  have hpop : rescaledPopSize (witnessDensity c) 1 0 = 1 := by
    rw [rescaledPopSize_def, hslice]; exact integral_exp_one_sub
  have hpop0 : rescaledPopSize (witnessDensity 0) 1 0 = 1 := by
    rw [rescaledPopSize_def, hslice0]; exact integral_exp_one_sub
  have hreprod : rescaledReprodOp lam (witnessDensity c) 1 0 2 =
      rescaledReprodOp lam (witnessDensity 0) 1 0 2 := by
    simp only [rescaledReprodOp_eq, hslice, hslice0, hpop, hpop0]
  have hdt_eq : (fun t' : ℝ ↦ witnessDensity c t' 0 2) =
      fun t' ↦ Real.exp (-1) * (1 + c * (t' - 1)) := by
    ext t'; dsimp [witnessDensity]; norm_num
  have hdt : HasDerivAt (fun t' : ℝ ↦ witnessDensity c t' 0 2) (Real.exp (-1) * c) 1 := by
    rw [hdt_eq]
    have hlin : HasDerivAt (fun t' : ℝ ↦ 1 + c * (t' - 1)) c 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul c).const_add 1
    exact hlin.const_mul (Real.exp (-1))
  have hconst : (fun x' : ℝ ↦ witnessDensity c 1 x' 2) = fun _ ↦ Real.exp (-1) := by
    ext x'; dsimp [witnessDensity]; norm_num
  have hf102 : witnessDensity c 1 0 2 = Real.exp (-1) := by dsimp [witnessDensity]; norm_num
  rw [IsRescaledPDESolutionAt, hreprod, hpop, hf102, hdt.deriv, hconst, deriv_const',
    deriv_const', hslice]
  simp only [integrableOn_exp_one_sub, zero_lt_one, hdt.differentiableAt,
    differentiableAt_const, mul_zero, add_zero, one_mul, true_and]

/-- Concrete positive witness for `IsRescaledPDESolutionAt` at `(1, 0, 2)`. -/
theorem exists_isRescaledPDESolutionAt (lam : ℝ) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, IsRescaledPDESolutionAt lam f 1 0 2 := by
  let b := rescaledReprodOp lam (witnessDensity 0) 1 0 2
  refine ⟨witnessDensity (Real.exp 1 * b - 1),
    (isRescaledPDESolutionAt_witnessDensity_iff lam _).mpr ?_⟩
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  linear_combination b * hexp

/-- Concrete negative witness for `IsRescaledPDESolutionAt`: a smooth positive integrable density
violating the PDE balance at `(1, 0, 2)`. -/
theorem exists_not_isRescaledPDESolutionAt (lam : ℝ) :
    ∃ f : ℝ → ℝ → ℝ → ℝ, IntegrableOn (f 1 0) (Set.Ioi 1) ∧ 0 < rescaledPopSize f 1 0 ∧
      ¬ IsRescaledPDESolutionAt lam f 1 0 2 := by
  let b := rescaledReprodOp lam (witnessDensity 0) 1 0 2
  refine ⟨witnessDensity (Real.exp 1 * b), ?_, ?_, ?_⟩
  · have hslice : witnessDensity (Real.exp 1 * b) 1 0 = fun θ ↦ Real.exp (1 - θ) := by
      ext θ; simp [witnessDensity]
    rw [hslice]; exact integrableOn_exp_one_sub
  · have hslice : witnessDensity (Real.exp 1 * b) 1 0 = fun θ ↦ Real.exp (1 - θ) := by
      ext θ; simp [witnessDensity]
    rw [rescaledPopSize_def, hslice, integral_exp_one_sub]; exact zero_lt_one
  · rw [isRescaledPDESolutionAt_witnessDensity_iff]
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (-1) := Real.exp_pos _
    intro heq
    have hlhs : Real.exp (-1) * (Real.exp 1 * b) = b := by linear_combination b * hexp
    linarith

end Papers.arxiv_2105_02523

end
