module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Collisionless Relativistic Oscillator Periodicity and Finite-Time Gradient Blow-Up

This module formalizes the singularity-free phase-angle parametrization of the collisionless
($\nu = 0$) relativistic plasma oscillator, its exact amplitude-dependent oscillation period and
strict period-energy monotonicity, secular linear growth of the characteristic Jacobian under
nonconstant initial energy, unconditional finite-time gradient blow-up for nonconstant-energy $C^2$
initial data (including arbitrarily small smooth perturbations of equilibrium), and the
constant-energy simple-wave converse relation for Olga S. Rozanova and Eugeniy V. Chizhonkov,
*Stabilization and blow-up in the relativistic model of cold collisional plasma*
(`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.collisionlessOscP`,
  `Papers.arxiv_2103_11685.collisionlessOscE`,
  `Papers.arxiv_2103_11685.collisionlessAngleFreq`,
  `Papers.arxiv_2103_11685.collisionlessPhase`: globally smooth angle parametrization of the
  collisionless relativistic oscillator with energy $2 + a^2$.
* `Papers.arxiv_2103_11685.collisionlessPeriodIntegrand`,
  `Papers.arxiv_2103_11685.collisionlessOscPeriod`,
  `Papers.arxiv_2103_11685.collisionlessCharPeriod`,
  `Papers.arxiv_2103_11685.charP_zero_periodic`,
  `Papers.arxiv_2103_11685.charE_zero_periodic`,
  `Papers.arxiv_2103_11685.deriv_collisionlessOscPeriod_pos`: exact integral period formula,
  characteristic periodicity, and strict period-energy monotonicity.
* `Papers.arxiv_2103_11685.charETilde_zero_add_nat_mul_period`,
  `Papers.arxiv_2103_11685.charJacobian_zero_add_nat_mul_period`: secular linear growth of
  variational derivatives along periodic collisionless characteristics.
* `Papers.arxiv_2103_11685.collisionless_blowup_of_charEnergy_nonconst`,
  `Papers.arxiv_2103_11685.eulerian_deriv_blowup_of_isC1PlasmaSolution_Ico`,
  `Papers.arxiv_2103_11685.exists_arbitrarily_small_collisionless_blowup`: finite-time Jacobian
  vanishing, gradient blow-up $Q^2 + D^2 \to +\infty$, and breakdown of $C^1$ Eulerian solutions.
* `Papers.arxiv_2103_11685.mul_deriv_eq_neg_relVelocity_mul_deriv_of_charEnergy_const`,
  `Papers.arxiv_2103_11685.isSimpleWaveProfile_zero_sqrt_sub_lorentzGamma`: constant
  characteristic energy characterization of collisionless simple waves.

## Source correspondence

* Section 3.3:
  - `\label{T2.4}` -> `Papers.arxiv_2103_11685.collisionless_blowup_of_charEnergy_nonconst`,
    `Papers.arxiv_2103_11685.eulerian_deriv_blowup_of_isC1PlasmaSolution_Ico`,
    `Papers.arxiv_2103_11685.not_exists_c1PlasmaSolution_Ici_zero_of_charEnergy_nonconst`,
    `Papers.arxiv_2103_11685.exists_arbitrarily_small_collisionless_blowup`
  - Constant-energy simple-wave remark (`\eqref{SW}`) ->
    `Papers.arxiv_2103_11685.mul_deriv_eq_neg_relVelocity_mul_deriv_of_charEnergy_const`,
    `Papers.arxiv_2103_11685.isSimpleWaveProfile_zero_sqrt_sub_lorentzGamma`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2103_11685

/-! ### Smooth angle parametrization of the collisionless relativistic oscillator -/

/-- Momentum coordinate $P(a, \varphi) = a \cos\varphi \sqrt{1 + \frac{1}{4} a^2 \cos^2\varphi}$
of the collisionless relativistic oscillator with amplitude parameter $a$ and phase $\varphi$. -/
def collisionlessOscP (a φ : ℝ) : ℝ :=
  a * Real.cos φ * √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2)
theorem collisionlessOscP_def :
    collisionlessOscP = fun a φ ↦ a * Real.cos φ * √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2) := by
  rfl
@[grind =] theorem collisionlessOscP_apply (a φ : ℝ) :
    collisionlessOscP a φ = a * Real.cos φ * √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2) := by rfl
@[simp, grind =] theorem collisionlessOscP_zero_left (φ : ℝ) : collisionlessOscP 0 φ = 0 := by
  simp [collisionlessOscP_apply]

/-- Electric-field coordinate $E(a, \varphi) = a \sin\varphi$ of the collisionless relativistic
oscillator with amplitude parameter $a$ and phase $\varphi$. -/
def collisionlessOscE (a φ : ℝ) : ℝ := a * Real.sin φ
theorem collisionlessOscE_def : collisionlessOscE = fun a φ ↦ a * Real.sin φ := by rfl
@[grind =] theorem collisionlessOscE_apply (a φ : ℝ) :
    collisionlessOscE a φ = a * Real.sin φ := by rfl
@[simp, grind =] theorem collisionlessOscE_zero_left (φ : ℝ) : collisionlessOscE 0 φ = 0 := by
  simp [collisionlessOscE_apply]

/-- Angular frequency
$\omega(a, \varphi) =
\sqrt{1 + \frac{1}{4} a^2 \cos^2\varphi} / (1 + \frac{1}{2} a^2 \cos^2\varphi)$
of the collisionless relativistic oscillator. -/
def collisionlessAngleFreq (a φ : ℝ) : ℝ :=
  √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2) / (1 + (1 / 2) * a ^ 2 * Real.cos φ ^ 2)
theorem collisionlessAngleFreq_def :
    collisionlessAngleFreq = fun a φ ↦
      √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2) / (1 + (1 / 2) * a ^ 2 * Real.cos φ ^ 2) := by rfl
@[grind =] theorem collisionlessAngleFreq_apply (a φ : ℝ) :
    collisionlessAngleFreq a φ =
      √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2) / (1 + (1 / 2) * a ^ 2 * Real.cos φ ^ 2) := by rfl

/-- Strict positivity $0 < \omega(a, \varphi)$ for all $a, \varphi \in \mathbb{R}$. -/
theorem collisionlessAngleFreq_pos (a φ : ℝ) : 0 < collisionlessAngleFreq a φ := by
  rw [collisionlessAngleFreq_apply]; exact div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)

/-- $2\pi$-periodicity of `collisionlessOscP a`. -/
theorem periodic_collisionlessOscP (a : ℝ) :
    Function.Periodic (collisionlessOscP a) (2 * Real.pi) := fun φ ↦ by
  simp [collisionlessOscP_apply, Real.cos_add_two_pi]

/-- $2\pi$-periodicity of `collisionlessOscE a`. -/
theorem periodic_collisionlessOscE (a : ℝ) :
    Function.Periodic (collisionlessOscE a) (2 * Real.pi) := fun φ ↦ by
  simp [collisionlessOscE_apply, Real.sin_add_two_pi]

/-- Exact rationalized Lorentz factor identity
$\gamma(P(a, \varphi)) = 1 + \frac{1}{2} a^2 \cos^2\varphi$. -/
theorem lorentzGamma_collisionlessOscP (a φ : ℝ) :
    lorentzGamma (collisionlessOscP a φ) = 1 + (1 / 2) * a ^ 2 * Real.cos φ ^ 2 := by
  rw [lorentzGamma_apply, collisionlessOscP_apply]
  have hsq : 1 + (a * Real.cos φ * √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2)) ^ 2 =
      (1 + (1 / 2) * a ^ 2 * Real.cos φ ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Exact energy identity $\mathcal{E}(P(a, \varphi), E(a, \varphi)) = 2 + a^2$. -/
theorem charEnergy_collisionlessOsc (a φ : ℝ) :
    charEnergy (collisionlessOscP a φ) (collisionlessOscE a φ) = 2 + a ^ 2 := by
  rw [charEnergy_apply, ← lorentzGamma_apply, lorentzGamma_collisionlessOscP,
    collisionlessOscE_apply]
  linear_combination a ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Exact velocity identity $V(P(a, \varphi)) = a \cos\varphi \, \omega(a, \varphi)$. -/
theorem relVelocity_collisionlessOscP (a φ : ℝ) :
    relVelocity (collisionlessOscP a φ) = a * Real.cos φ * collisionlessAngleFreq a φ := by
  rw [relVelocity_eq_div_lorentzGamma, lorentzGamma_collisionlessOscP, collisionlessOscP_apply,
    collisionlessAngleFreq_apply, mul_div_assoc]

/-- Phase derivative $\partial_\varphi E(a, \varphi) = a \cos\varphi$. -/
theorem hasDerivAt_collisionlessOscE (a φ : ℝ) :
    HasDerivAt (collisionlessOscE a) (a * Real.cos φ) φ := by
  rw [collisionlessOscE_def]; exact (Real.hasDerivAt_sin φ).const_mul a

/-- Phase derivative $\partial_\varphi P(a, \varphi) = -a \sin\varphi / \omega(a, \varphi)$. -/
theorem hasDerivAt_collisionlessOscP (a φ : ℝ) :
    HasDerivAt (collisionlessOscP a) (-a * Real.sin φ / collisionlessAngleFreq a φ) φ := by
  let g : ℝ → ℝ := fun x ↦ x * √(1 + (1 / 4) * x ^ 2)
  let c : ℝ → ℝ := fun ψ ↦ a * Real.cos ψ
  have hc : HasDerivAt c (-a * Real.sin φ) φ := by
    simpa [c, neg_mul] using (Real.hasDerivAt_cos φ).const_mul a
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + (1 / 4) * x ^ 2) ((1 / 2) * c φ) (c φ) :=
    (((hasDerivAt_pow 2 (c φ)).const_mul (1 / 4 : ℝ)).const_add 1).congr_deriv (by ring)
  have hu_pos : 0 < 1 + (1 / 4 : ℝ) * c φ ^ 2 := by positivity
  have hg : HasDerivAt g ((1 + (1 / 2) * c φ ^ 2) / √(1 + (1 / 4) * c φ ^ 2)) (c φ) := by
    refine ((hasDerivAt_id (c φ)).mul (hpoly.sqrt hu_pos.ne')).congr_deriv ?_
    set S := √(1 + (1 / 4) * c φ ^ 2)
    have hS : S ≠ 0 := (Real.sqrt_pos.2 hu_pos).ne'
    have hS2 : S ^ 2 = 1 + (1 / 4) * c φ ^ 2 := Real.sq_sqrt hu_pos.le
    dsimp only [id, c] at hS2 ⊢; field_simp [hS]; rw [hS2]; ring
  rw [show collisionlessOscP a = fun ψ ↦ g (c ψ) from
    funext fun ψ ↦ by simp only [collisionlessOscP_apply, g, c]; ring_nf]
  refine (hg.comp φ hc).congr_deriv ?_
  have hc_sq : c φ ^ 2 = a ^ 2 * Real.cos φ ^ 2 := by dsimp [c]; ring
  rw [collisionlessAngleFreq_apply, hc_sq,
    show (1 / 4 : ℝ) * (a ^ 2 * Real.cos φ ^ 2) = (1 / 4) * a ^ 2 * Real.cos φ ^ 2 by ring,
    show (1 / 2 : ℝ) * (a ^ 2 * Real.cos φ ^ 2) = (1 / 2) * a ^ 2 * Real.cos φ ^ 2 by ring]
  set S := √(1 + (1 / 4) * a ^ 2 * Real.cos φ ^ 2)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hw : 1 + (1 / 2 : ℝ) * a ^ 2 * Real.cos φ ^ 2 ≠ 0 := by positivity
  field_simp [hS, hw]

/-- Global Lipschitz bound on $\varphi \mapsto \omega(a, \varphi)$ on $\mathbb{R}$. -/
theorem lipschitzWith_collisionlessAngleFreq (a : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (collisionlessAngleFreq a) := by
  let g : ℝ → ℝ := fun c ↦ √(1 + (1 / 4) * a ^ 2 * c ^ 2) / (1 + (1 / 2) * a ^ 2 * c ^ 2)
  have hg_cd : ContDiff ℝ 2 g := ContDiff.div
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun _ ↦ by positivity)
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))) fun _ ↦ by positivity
  obtain ⟨cmax, -, hcmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp (hg_cd.continuous_deriv one_le_two)).continuousOn
  let K : ℝ≥0 := ⟨|deriv g cmax|, abs_nonneg _⟩
  have hg_lip : LipschitzOnWith K g (Icc (-1) 1) :=
    (convex_Icc (-1) 1).lipschitzOnWith_of_nnNorm_deriv_le
      (fun c _ ↦ (hg_cd.differentiable two_ne_zero) c) fun c hc ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact hcmax hc
  have hcos_lip : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_cos fun φ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.deriv_cos, abs_neg,
        NNReal.coe_one]; exact Real.abs_sin_le_one φ
  refine ⟨K, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
  have h2 := hcos_lip.dist_le_mul φ₁ φ₂; rw [NNReal.coe_one, one_mul] at h2
  exact (hg_lip.dist_le_mul _ (Real.cos_mem_Icc φ₁) _ (Real.cos_mem_Icc φ₂)).trans
    (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- Global phase trajectory $\varphi(\theta)$ solving
$\varphi'(\theta) = \omega(a, \varphi(\theta))$ with initial phase $\varphi(0) = \varphi_0$. -/
def collisionlessPhase (a φ₀ θ : ℝ) : ℝ :=
  ODE.globalSolution (collisionlessAngleFreq a)
    (lipschitzWith_collisionlessAngleFreq a).choose_spec φ₀ θ
theorem collisionlessPhase_def (a φ₀ : ℝ) :
    collisionlessPhase a φ₀ = ODE.globalSolution (collisionlessAngleFreq a)
      (lipschitzWith_collisionlessAngleFreq a).choose_spec φ₀ := by rfl
@[simp, grind =] theorem collisionlessPhase_zero (a φ₀ : ℝ) : collisionlessPhase a φ₀ 0 = φ₀ := by
  simp [collisionlessPhase]

/-- Phase ODE $\frac{\mathrm{d}}{\mathrm{d}\theta} \varphi(\theta) = \omega(a, \varphi(\theta))$. -/
theorem hasDerivAt_collisionlessPhase (a φ₀ θ : ℝ) :
    HasDerivAt (collisionlessPhase a φ₀)
      (collisionlessAngleFreq a (collisionlessPhase a φ₀ θ)) θ :=
  ODE.hasDerivAt_globalSolution (collisionlessAngleFreq a)
    (lipschitzWith_collisionlessAngleFreq a).choose_spec φ₀ θ

/-- Composing `collisionlessOscP` and `collisionlessOscE` with `collisionlessPhase` yields an exact
global solution of the collisionless ($\nu = 0$) characteristic ODEs $P' = -E$, $E' = V(P)$. -/
theorem hasDerivAt_collisionlessOsc_comp_phase (a φ₀ θ : ℝ) :
    HasDerivAt (fun t ↦ collisionlessOscP a (collisionlessPhase a φ₀ t))
        (-collisionlessOscE a (collisionlessPhase a φ₀ θ)) θ ∧
      HasDerivAt (fun t ↦ collisionlessOscE a (collisionlessPhase a φ₀ t))
        (relVelocity (collisionlessOscP a (collisionlessPhase a φ₀ θ))) θ := by
  set φ := collisionlessPhase a φ₀ θ
  have hφ := hasDerivAt_collisionlessPhase a φ₀ θ
  refine ⟨((hasDerivAt_collisionlessOscP a φ).comp θ hφ).congr_deriv ?_,
    ((hasDerivAt_collisionlessOscE a φ).comp θ hφ).congr_deriv
      (relVelocity_collisionlessOscP a φ).symm⟩
  rw [collisionlessOscE_apply, div_mul_cancel₀ _ (collisionlessAngleFreq_pos a φ).ne']; ring

/-- Every state $(p_0, e_0) \in \mathbb{R}^2$ lies on the collisionless oscillator curve of
amplitude $a = \sqrt{\mathcal{E}(p_0, e_0) - 2}$ for some initial phase
$\varphi_0 \in \mathbb{R}$. -/
theorem exists_collisionlessOsc_eq (p₀ e₀ : ℝ) :
    let a := √(charEnergy p₀ e₀ - 2)
    ∃ φ₀ : ℝ, collisionlessOscP a φ₀ = p₀ ∧ collisionlessOscE a φ₀ = e₀ := by
  intro a
  have hE_ge : 2 ≤ charEnergy p₀ e₀ := two_le_charEnergy p₀ e₀
  have ha_sq : a ^ 2 = charEnergy p₀ e₀ - 2 := Real.sq_sqrt (sub_nonneg.2 hE_ge)
  by_cases hzero : p₀ = 0 ∧ e₀ = 0
  · obtain ⟨rfl, rfl⟩ := hzero; exact ⟨0, by simp [a]⟩
  · have hE_ne : charEnergy p₀ e₀ ≠ 2 := mt (charEnergy_eq_two_iff p₀ e₀).mp hzero
    have ha_pos : 0 < a := Real.sqrt_pos.2 (sub_pos.2 (lt_of_le_of_ne hE_ge hE_ne.symm))
    let s : ℝ := e₀ / a
    obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp (show |s| ≤ 1 by
      rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos, ← abs_of_pos ha_pos, ← sq_le_sq, ha_sq]
      exact sq_le_charEnergy_sub_two p₀ e₀)
    let φ₀ : ℝ := if 0 ≤ p₀ then Real.arcsin s else Real.pi - Real.arcsin s
    refine ⟨φ₀, ?_, ?_⟩
    · have hc2 : Real.cos φ₀ ^ 2 = 1 - s ^ 2 := by
        dsimp only [φ₀]; split_ifs
        · rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
        · rw [Real.cos_pi_sub, neg_sq, Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
      have hcos_sq : (a * Real.cos φ₀) ^ 2 = 2 * (√(1 + p₀ ^ 2) - 1) := by
        have has : (a * s) ^ 2 = e₀ ^ 2 := by dsimp [s]; rw [mul_div_cancel₀ _ ha_pos.ne']
        rw [mul_pow, hc2, show a ^ 2 * (1 - s ^ 2) = a ^ 2 - (a * s) ^ 2 by ring, ha_sq, has,
          charEnergy_apply]; ring
      have hP_sq : collisionlessOscP a φ₀ ^ 2 = p₀ ^ 2 := by
        rw [collisionlessOscP_apply, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + (1 / 4 : ℝ) * a ^ 2 * Real.cos φ₀ ^ 2),
          show (1 / 4 : ℝ) * a ^ 2 * Real.cos φ₀ ^ 2 = (1 / 4) * (a * Real.cos φ₀) ^ 2 by ring,
          hcos_sq]
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + p₀ ^ 2)]
      have hrad_pos : 0 < √(1 + (1 / 4 : ℝ) * a ^ 2 * Real.cos φ₀ ^ 2) := by positivity
      by_cases hp : 0 ≤ p₀
      · have hc_nn : 0 ≤ Real.cos φ₀ := by
          simp only [φ₀, hp, ↓reduceIte]; exact Real.cos_arcsin_nonneg s
        nlinarith [sq_nonneg (collisionlessOscP a φ₀ - p₀),
          (collisionlessOscP_apply a φ₀).symm ▸ mul_nonneg (mul_nonneg ha_pos.le hc_nn) hrad_pos.le]
      · have hc_np : Real.cos φ₀ ≤ 0 := by
          simp only [φ₀, hp, ↓reduceIte, Real.cos_pi_sub]
          exact neg_nonpos.2 (Real.cos_arcsin_nonneg s)
        nlinarith [sq_nonneg (collisionlessOscP a φ₀ - p₀), lt_of_not_ge hp,
          (collisionlessOscP_apply a φ₀).symm ▸ mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hc_np) hrad_pos.le]
    · rw [collisionlessOscE_apply, show Real.sin φ₀ = s by
        dsimp only [φ₀]; split_ifs
        · exact Real.sin_arcsin hs_lo hs_hi
        · rw [Real.sin_pi_sub]; exact Real.sin_arcsin hs_lo hs_hi]
      exact mul_div_cancel₀ e₀ ha_pos.ne'

/-- Exact representation of every collisionless ($\nu = 0$) characteristic trajectory
$(\mathrm{charP}, \mathrm{charE})$ in terms of the global smooth angle oscillator. -/
theorem exists_phase_charP_charE_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    let a := √(charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2)
    ∃ φ₀ : ℝ, ∀ θ : ℝ,
      charP 0 P₀ E₀ ρ₀ θ = collisionlessOscP a (collisionlessPhase a φ₀ θ) ∧
      charE 0 P₀ E₀ ρ₀ θ = collisionlessOscE a (collisionlessPhase a φ₀ θ) := by
  intro a
  obtain ⟨φ₀, hP0, hE0⟩ := exists_collisionlessOsc_eq (P₀ ρ₀) (E₀ ρ₀)
  refine ⟨φ₀, fun θ ↦ ?_⟩
  let P : ℝ → ℝ := fun t ↦ collisionlessOscP a (collisionlessPhase a φ₀ t)
  let E : ℝ → ℝ := fun t ↦ collisionlessOscE a (collisionlessPhase a φ₀ t)
  have h0P : P 0 = P₀ ρ₀ := by simpa [P, a] using hP0
  have h0E : E 0 = E₀ ρ₀ := by simpa [E, a] using hE0
  have hP_der : ∀ t, HasDerivAt P (-E t - 0 * P t) t := fun t ↦ by
    simpa [P, E] using (hasDerivAt_collisionlessOsc_comp_phase a φ₀ t).1
  have hE_der : ∀ t, HasDerivAt E (relVelocity (P t)) t := fun t ↦
    (hasDerivAt_collisionlessOsc_comp_phase a φ₀ t).2
  obtain ⟨heqP, heqE, -⟩ := eq_charFlow_of_hasDerivAt h0P h0E (by simp [h0E]) hP_der hE_der
    (fun t ↦ (hE_der t).const_add (ρ₀ - E₀ ρ₀)) θ
  exact ⟨heqP.symm, heqE.symm⟩

/-! ### Exact period formula, periodicity, and strict period monotonicity -/

/-- Integrand $\frac{1 + \frac{1}{2} s \cos^2\varphi}{\sqrt{1 + \frac{1}{4} s \cos^2\varphi}}$ of
the relativistic collisionless oscillation period as a function of $s = \mathcal{E}_0 - 2$ and
phase $\varphi$. -/
def collisionlessPeriodIntegrand (s φ : ℝ) : ℝ :=
  (1 + (1 / 2) * s * Real.cos φ ^ 2) / √(1 + (1 / 4) * s * Real.cos φ ^ 2)
theorem collisionlessPeriodIntegrand_def :
    collisionlessPeriodIntegrand = fun s φ ↦
      (1 + (1 / 2) * s * Real.cos φ ^ 2) / √(1 + (1 / 4) * s * Real.cos φ ^ 2) := by rfl
@[grind =] theorem collisionlessPeriodIntegrand_apply (s φ : ℝ) :
    collisionlessPeriodIntegrand s φ =
      (1 + (1 / 2) * s * Real.cos φ ^ 2) / √(1 + (1 / 4) * s * Real.cos φ ^ 2) := by rfl
@[simp, grind =] theorem collisionlessPeriodIntegrand_zero_left (φ : ℝ) :
    collisionlessPeriodIntegrand 0 φ = 1 := by simp [collisionlessPeriodIntegrand_apply]

/-- Reciprocal relation between `collisionlessPeriodIntegrand (a ^ 2)` and
`collisionlessAngleFreq a`. -/
theorem collisionlessPeriodIntegrand_sq_eq_inv_freq (a φ : ℝ) :
    collisionlessPeriodIntegrand (a ^ 2) φ = (collisionlessAngleFreq a φ)⁻¹ := by
  rw [collisionlessPeriodIntegrand_apply, collisionlessAngleFreq_apply, inv_div]

private lemma periodic_collisionlessPeriodIntegrand (s : ℝ) :
    Function.Periodic (collisionlessPeriodIntegrand s) (2 * Real.pi) := fun φ ↦ by
  simp [collisionlessPeriodIntegrand_apply, Real.cos_add_two_pi]

private lemma one_add_quarter_mul_cos_sq_pos {s : ℝ} (hs : -4 < s) (φ : ℝ) :
    0 < 1 + (1 / 4) * s * Real.cos φ ^ 2 := by
  rcases le_or_gt 0 s with hs0 | hs0
  · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hs0) (sq_nonneg (Real.cos φ))]
  · nlinarith [sq_nonneg (Real.cos φ), Real.cos_sq_le_one φ]

private lemma continuous_collisionlessPeriodIntegrand {s : ℝ} (hs : -4 < s) :
    Continuous (collisionlessPeriodIntegrand s) := by
  rw [collisionlessPeriodIntegrand_def]
  exact Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun φ ↦
    (Real.sqrt_pos.2 (one_add_quarter_mul_cos_sq_pos hs φ)).ne'

private lemma collisionlessPeriodIntegrand_pos {s : ℝ} (hs : -2 < s) (φ : ℝ) :
    0 < collisionlessPeriodIntegrand s φ := by
  rw [collisionlessPeriodIntegrand_apply]
  have hnum : 0 < 1 + (1 / 2) * s * Real.cos φ ^ 2 := by
    rcases le_or_gt 0 s with hs0 | hs0
    · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs0)
        (sq_nonneg (Real.cos φ))]
    · nlinarith [sq_nonneg (Real.cos φ), Real.cos_sq_le_one φ]
  exact div_pos hnum (Real.sqrt_pos.2 (one_add_quarter_mul_cos_sq_pos (by linarith) φ))

/-- Exact relativistic collisionless oscillation period
$T(s) = \int_0^{2\pi}
\frac{1 + \frac{1}{2} s \cos^2\varphi}{\sqrt{1 + \frac{1}{4} s \cos^2\varphi}} \, \mathrm{d}\varphi$
at excess energy $s = \mathcal{E}_0 - 2 \ge 0$. -/
def collisionlessOscPeriod (s : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), collisionlessPeriodIntegrand s φ
theorem collisionlessOscPeriod_def :
    collisionlessOscPeriod =
      fun s ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), collisionlessPeriodIntegrand s φ := by rfl
@[grind =] theorem collisionlessOscPeriod_apply (s : ℝ) :
    collisionlessOscPeriod s =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), collisionlessPeriodIntegrand s φ := by rfl
@[simp, grind =] theorem collisionlessOscPeriod_zero : collisionlessOscPeriod 0 = 2 * Real.pi := by
  simp [collisionlessOscPeriod_apply]

private lemma collisionlessOscPeriod_pos {s : ℝ} (hs : -2 < s) :
    0 < collisionlessOscPeriod s := by
  rw [collisionlessOscPeriod_apply]
  exact intervalIntegral.integral_pos Real.two_pi_pos
    (continuous_collisionlessPeriodIntegrand (by linarith)).continuousOn
    (fun φ _ ↦ (collisionlessPeriodIntegrand_pos hs φ).le)
    ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, collisionlessPeriodIntegrand_pos hs 0⟩

/-- Advancing time by one period $T(a^2)$ advances the global phase `collisionlessPhase` by
$2\pi$. -/
theorem collisionlessPhase_add_period (a φ₀ θ : ℝ) :
    collisionlessPhase a φ₀ (θ + collisionlessOscPeriod (a ^ 2)) =
      collisionlessPhase a φ₀ θ + 2 * Real.pi := by
  have hcont := continuous_collisionlessPeriodIntegrand (s := a ^ 2) (by linarith [sq_nonneg a])
  have hint : ∀ x y : ℝ, IntervalIntegrable (collisionlessPeriodIntegrand (a ^ 2)) volume x y :=
    fun x y ↦ hcont.intervalIntegrable x y
  let G : ℝ → ℝ := fun ψ ↦ ∫ u in φ₀..ψ, collisionlessPeriodIntegrand (a ^ 2) u
  have hG_der : ∀ ψ : ℝ, HasDerivAt G (collisionlessPeriodIntegrand (a ^ 2) ψ) ψ := fun ψ ↦
    intervalIntegral.integral_hasDerivAt_right (hint φ₀ ψ)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hG_strict : StrictMono G := strictMono_of_deriv_pos fun ψ ↦ by
    rw [(hG_der ψ).deriv]; exact collisionlessPeriodIntegrand_pos (by linarith [sq_nonneg a]) ψ
  have hG_comp : ∀ t : ℝ, G (collisionlessPhase a φ₀ t) = t := by
    have hh_der : ∀ t : ℝ, HasDerivAt (fun s ↦ G (collisionlessPhase a φ₀ s) - s) 0 t := fun t ↦ by
      refine (((hG_der _).comp t (hasDerivAt_collisionlessPhase a φ₀ t)).sub
        (hasDerivAt_id t)).congr_deriv ?_
      rw [collisionlessPeriodIntegrand_sq_eq_inv_freq,
        inv_mul_cancel₀ (collisionlessAngleFreq_pos a _).ne', sub_self]
    intro t
    have ht0 := is_const_of_deriv_eq_zero (fun s ↦ (hh_der s).differentiableAt)
      (fun s ↦ (hh_der s).deriv) t 0
    simpa [G] using sub_eq_zero.mp (by simpa [G] using ht0)
  apply hG_strict.injective
  rw [hG_comp, show G (collisionlessPhase a φ₀ θ + 2 * Real.pi) =
      G (collisionlessPhase a φ₀ θ) + collisionlessOscPeriod (a ^ 2) from by
    dsimp only [G]
    rw [(periodic_collisionlessPeriodIntegrand (a ^ 2)).intervalIntegral_add_eq_add φ₀ _ hint,
      (periodic_collisionlessPeriodIntegrand (a ^ 2)).intervalIntegral_add_eq φ₀ 0, zero_add,
      ← collisionlessOscPeriod_apply], hG_comp]

/-- Advancing time by $n$ periods $n \, T(a^2)$ advances the global phase `collisionlessPhase` by
$2\pi n$. -/
theorem collisionlessPhase_add_nat_mul_period (a φ₀ θ : ℝ) (n : ℕ) :
    collisionlessPhase a φ₀ (θ + n * collisionlessOscPeriod (a ^ 2)) =
      collisionlessPhase a φ₀ θ + n * (2 * Real.pi) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show θ + ((k + 1 : ℕ) : ℝ) * collisionlessOscPeriod (a ^ 2) =
        (θ + (k : ℝ) * collisionlessOscPeriod (a ^ 2)) + collisionlessOscPeriod (a ^ 2) by
      push_cast; ring, collisionlessPhase_add_period, ih]
    push_cast; ring

/-- Characteristic oscillation period
$T_0(\rho_0) = T(\mathcal{E}(P_0(\rho_0), E_0(\rho_0)) - 2)$ along the collisionless
characteristic starting from $\rho_0$. -/
def collisionlessCharPeriod (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) : ℝ :=
  collisionlessOscPeriod (charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2)
theorem collisionlessCharPeriod_def (P₀ E₀ : ℝ → ℝ) :
    collisionlessCharPeriod P₀ E₀ =
      fun ρ₀ ↦ collisionlessOscPeriod (charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2) := by rfl
@[grind =] theorem collisionlessCharPeriod_apply (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    collisionlessCharPeriod P₀ E₀ ρ₀ =
      collisionlessOscPeriod (charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2) := by rfl

/-- Strict positivity $0 < T_0(\rho_0)$ of the characteristic period for every
$\rho_0 \in \mathbb{R}$. -/
theorem collisionlessCharPeriod_pos (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    0 < collisionlessCharPeriod P₀ E₀ ρ₀ := by
  rw [collisionlessCharPeriod_apply]
  exact collisionlessOscPeriod_pos (by linarith [two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)])

/-- Exact time-periodicity of the collisionless characteristic momentum `charP 0 P₀ E₀ ρ₀` with
period $T_0(\rho_0) = \mathrm{collisionlessOscPeriod}(\mathcal{E}(P_0(\rho_0), E_0(\rho_0)) - 2)$.
-/
theorem charP_zero_periodic (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) (n : ℕ) :
    charP 0 P₀ E₀ ρ₀ (θ + n * collisionlessCharPeriod P₀ E₀ ρ₀) = charP 0 P₀ E₀ ρ₀ θ := by
  obtain ⟨φ₀, hchar⟩ := exists_phase_charP_charE_zero P₀ E₀ ρ₀
  set a := √(charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2)
  have ha_sq : a ^ 2 = charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2 :=
    Real.sq_sqrt (sub_nonneg.2 (two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)))
  rw [(hchar _).1, (hchar θ).1, collisionlessCharPeriod_apply, ← ha_sq,
    collisionlessPhase_add_nat_mul_period]
  exact (periodic_collisionlessOscP a).nat_mul n _

/-- Exact time-periodicity of the collisionless characteristic electric field `charE 0 P₀ E₀ ρ₀`
with period
$T_0(\rho_0) = \mathrm{collisionlessOscPeriod}(\mathcal{E}(P_0(\rho_0), E_0(\rho_0)) - 2)$. -/
theorem charE_zero_periodic (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) (n : ℕ) :
    charE 0 P₀ E₀ ρ₀ (θ + n * collisionlessCharPeriod P₀ E₀ ρ₀) = charE 0 P₀ E₀ ρ₀ θ := by
  obtain ⟨φ₀, hchar⟩ := exists_phase_charP_charE_zero P₀ E₀ ρ₀
  set a := √(charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2)
  have ha_sq : a ^ 2 = charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2 :=
    Real.sq_sqrt (sub_nonneg.2 (two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)))
  rw [(hchar _).2, (hchar θ).2, collisionlessCharPeriod_apply, ← ha_sq,
    collisionlessPhase_add_nat_mul_period]
  exact (periodic_collisionlessOscE a).nat_mul n _

private def periodDerivIntegrand (s φ : ℝ) : ℝ :=
  ((3 + (1 / 2) * s * Real.cos φ ^ 2) /
    (8 * (1 + (1 / 4) * s * Real.cos φ ^ 2) ^ (3 / 2 : ℝ))) * Real.cos φ ^ 2

private lemma continuousOn_periodDerivIntegrand :
    ContinuousOn (fun q : ℝ × ℝ ↦ periodDerivIntegrand q.1 q.2) (Ioi (-4) ×ˢ univ) := by
  have hbase : ContinuousOn (fun q : ℝ × ℝ ↦ 1 + (1 / 4) * q.1 * Real.cos q.2 ^ 2)
      (Ioi (-4) ×ˢ univ) := by fun_prop
  have hrpow := hbase.rpow_const (p := (3 / 2 : ℝ)) fun q hq ↦
    Or.inl (one_add_quarter_mul_cos_sq_pos hq.1 q.2).ne'
  exact ContinuousOn.mul
    (ContinuousOn.div (by fun_prop) (continuousOn_const.mul hrpow) fun q hq ↦
      mul_ne_zero (by norm_num)
        (Real.rpow_pos_of_pos (one_add_quarter_mul_cos_sq_pos hq.1 q.2) _).ne') (by fun_prop)

private lemma hasDerivAt_collisionlessPeriodIntegrand {s : ℝ} (hs : -4 < s) (φ : ℝ) :
    HasDerivAt (fun x ↦ collisionlessPeriodIntegrand x φ) (periodDerivIntegrand s φ) s := by
  have hu_pos : 0 < 1 + (1 / 4) * s * Real.cos φ ^ 2 := one_add_quarter_mul_cos_sq_pos hs φ
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + (1 / 2) * x * Real.cos φ ^ 2)
      ((1 / 2) * Real.cos φ ^ 2) s :=
    ((((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).mul_const (Real.cos φ ^ 2)).const_add 1).congr_deriv
      (by ring)
  have hrad_in : HasDerivAt (fun x : ℝ ↦ 1 + (1 / 4) * x * Real.cos φ ^ 2)
      ((1 / 4) * Real.cos φ ^ 2) s :=
    ((((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).mul_const (Real.cos φ ^ 2)).const_add 1).congr_deriv
      (by ring)
  have hdiv := hnum.div (hrad_in.sqrt hu_pos.ne') (Real.sqrt_pos.2 hu_pos).ne'
  rw [show (fun x ↦ collisionlessPeriodIntegrand x φ) =
      fun x ↦ (1 + (1 / 2) * x * Real.cos φ ^ 2) / √(1 + (1 / 4) * x * Real.cos φ ^ 2) from
    funext fun x ↦ collisionlessPeriodIntegrand_apply x φ]
  refine hdiv.congr_deriv ?_
  dsimp only [periodDerivIntegrand]
  rw [Real.rpow_div_two_eq_sqrt _ hu_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  set S := √(1 + (1 / 4) * s * Real.cos φ ^ 2)
  have hS : S ≠ 0 := (Real.sqrt_pos.2 hu_pos).ne'
  have hS2 : S ^ 2 = 1 + (1 / 4) * s * Real.cos φ ^ 2 := Real.sq_sqrt hu_pos.le
  field_simp [hS]; rw [hS2]; ring

/-- Differentiation under the integral sign for the relativistic oscillation period $T(s)$ on
$s > -4$. -/
theorem hasDerivAt_collisionlessOscPeriod {s : ℝ} (hs : -4 < s) :
    HasDerivAt collisionlessOscPeriod
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((3 + (1 / 2) * s * Real.cos φ ^ 2) /
          (8 * (1 + (1 / 4) * s * Real.cos φ ^ 2) ^ (3 / 2 : ℝ))) * Real.cos φ ^ 2) s := by
  let δ : ℝ := (s + 4) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcball_gt : ∀ x ∈ closedBall s δ, -4 < x := fun x hx ↦ by
    have h1 := (abs_le.mp (mem_closedBall.mp hx)).1; dsimp [δ] at h1; linarith
  let Kset : Set (ℝ × ℝ) := closedBall s δ ×ˢ Icc 0 (2 * Real.pi)
  obtain ⟨qmax, -, hqmax⟩ := (isCompact_closedBall s δ |>.prod isCompact_Icc).exists_isMaxOn
    ⟨(s, 0), mem_closedBall_self hδ.le, le_rfl, Real.two_pi_pos.le⟩
    (continuous_norm.comp_continuousOn
      (continuousOn_periodDerivIntegrand.mono fun q hq ↦ ⟨hcball_gt q.1 hq.1, trivial⟩))
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (collisionlessPeriodIntegrand x)
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with x hx
    exact (continuous_collisionlessPeriodIntegrand
      (hcball_gt x (ball_subset_closedBall hx))).aestronglyMeasurable
  have hF's_cont : Continuous (periodDerivIntegrand s) :=
    continuousOn_periodDerivIntegrand.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hs, trivial⟩
  have h_bound : ∀ᵐ φ ∂volume, φ ∈ uIoc 0 (2 * Real.pi) → ∀ x ∈ ball s δ,
      ‖periodDerivIntegrand x φ‖ ≤ ‖periodDerivIntegrand qmax.1 qmax.2‖ :=
    .of_forall fun φ hφ x hx ↦ by
      rw [uIoc_of_le Real.two_pi_pos.le] at hφ
      exact hqmax (show (x, φ) ∈ Kset from ⟨ball_subset_closedBall hx, Ioc_subset_Icc_self hφ⟩)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self hδ)) hF_meas
    ((continuous_collisionlessPeriodIntegrand hs).intervalIntegrable _ _)
    hF's_cont.aestronglyMeasurable h_bound intervalIntegrable_const
    (.of_forall fun φ _ x hx ↦
      hasDerivAt_collisionlessPeriodIntegrand (hcball_gt x (ball_subset_closedBall hx)) φ)).2

private lemma deriv_collisionlessOscPeriod_pos_of_gt {s : ℝ} (hs : -4 < s) :
    0 < deriv collisionlessOscPeriod s := by
  rw [(hasDerivAt_collisionlessOscPeriod hs).deriv]
  have hg_cont : Continuous (periodDerivIntegrand s) :=
    continuousOn_periodDerivIntegrand.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hs, trivial⟩
  have hg_nonneg : ∀ φ ∈ Ioc 0 (2 * Real.pi), 0 ≤ periodDerivIntegrand s φ := fun φ _ ↦ by
    dsimp only [periodDerivIntegrand]
    have hc0 : 0 ≤ Real.cos φ ^ 2 := sq_nonneg _
    have hnum : 0 < 3 + (1 / 2) * s * Real.cos φ ^ 2 := by
      rcases le_or_gt 0 s with hs0 | hs0
      · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs0) hc0]
      · nlinarith [Real.cos_sq_le_one φ]
    exact mul_nonneg (div_nonneg hnum.le
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (one_add_quarter_mul_cos_sq_pos hs φ) _)).le) hc0
  have hg_zero : 0 < periodDerivIntegrand s 0 := by
    simp only [periodDerivIntegrand, Real.cos_zero, one_pow, mul_one]
    exact div_pos (by linarith) (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
  exact intervalIntegral.integral_pos Real.two_pi_pos hg_cont.continuousOn hg_nonneg
    ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, hg_zero⟩

/-- Strict positivity $0 < T'(s)$ of the collisionless period derivative for all $s \ge 0$. -/
theorem deriv_collisionlessOscPeriod_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < deriv collisionlessOscPeriod s := deriv_collisionlessOscPeriod_pos_of_gt (by linarith)

/-- Strict monotonicity of the relativistic collisionless oscillation period $T(s)$ on
$[0, \infty)$. -/
theorem strictMonoOn_collisionlessOscPeriod : StrictMonoOn collisionlessOscPeriod (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s hs ↦ (hasDerivAt_collisionlessOscPeriod
      (by linarith [mem_Ici.mp hs])).continuousAt.continuousWithinAt)
    fun _ hs ↦ deriv_collisionlessOscPeriod_pos (interior_subset hs)

/-- For every positive excess energy $s > 0$, the relativistic oscillation period strictly exceeds
the nonrelativistic plasma period $2\pi$. -/
theorem two_mul_pi_lt_collisionlessOscPeriod {s : ℝ} (hs : 0 < s) :
    2 * Real.pi < collisionlessOscPeriod s := by
  rw [← collisionlessOscPeriod_zero]
  exact strictMonoOn_collisionlessOscPeriod self_mem_Ici hs.le hs

/-! ### Secular Jacobian growth, finite-time gradient blow-up, and simple-wave converse -/

private lemma hasDerivAt_charEnergy_comp {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ}
    (hP₀ : DifferentiableAt ℝ P₀ ρ₀) (hE₀ : DifferentiableAt ℝ E₀ ρ₀) :
    HasDerivAt (fun r ↦ charEnergy (P₀ r) (E₀ r))
      (2 * relVelocity (P₀ ρ₀) * deriv P₀ ρ₀ + 2 * E₀ ρ₀ * deriv E₀ ρ₀) ρ₀ := by
  rw [show (fun r ↦ charEnergy (P₀ r) (E₀ r)) = fun r ↦ 2 * lorentzGamma (P₀ r) + E₀ r ^ 2 from
    funext fun r ↦ by simp [charEnergy_apply, lorentzGamma_apply]]
  exact ((((hasDerivAt_lorentzGamma (P₀ ρ₀)).comp ρ₀ hP₀.hasDerivAt).const_mul 2).add
    (hE₀.hasDerivAt.pow 2)).congr_deriv (by ring)

/-- Spatial derivative of the collisionless characteristic period $T_0(\rho_0)$. -/
theorem hasDerivAt_collisionlessCharPeriod {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ}
    (hP₀ : DifferentiableAt ℝ P₀ ρ₀) (hE₀ : DifferentiableAt ℝ E₀ ρ₀) :
    HasDerivAt (collisionlessCharPeriod P₀ E₀)
      (deriv collisionlessOscPeriod (charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2) *
        (2 * relVelocity (P₀ ρ₀) * deriv P₀ ρ₀ + 2 * E₀ ρ₀ * deriv E₀ ρ₀)) ρ₀ := by
  have hs : (-4 : ℝ) < charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2 := by
    linarith [two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)]
  rw [collisionlessCharPeriod_def]
  exact (hasDerivAt_collisionlessOscPeriod hs).differentiableAt.hasDerivAt.comp ρ₀
    ((hasDerivAt_charEnergy_comp hP₀ hE₀).sub_const 2)

/-- Secular linear growth of $\widetilde{E}(\rho_0, \theta) = \partial_{\rho_0} E_c(\rho_0, \theta)$
over $n$ characteristic periods in the collisionless model ($\nu = 0$). -/
theorem charETilde_zero_add_nat_mul_period {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ₀ : ℝ) (n : ℕ) :
    charETilde 0 P₀ E₀ ρ₀ (θ₀ + n * collisionlessCharPeriod P₀ E₀ ρ₀) +
      relVelocity (charP 0 P₀ E₀ ρ₀ θ₀) * (n * deriv (collisionlessCharPeriod P₀ E₀) ρ₀) =
    charETilde 0 P₀ E₀ ρ₀ θ₀ := by
  let T₀ := collisionlessCharPeriod P₀ E₀
  let θn := θ₀ + n * T₀ ρ₀
  have hT₀_der : HasDerivAt T₀ (deriv T₀ ρ₀) ρ₀ :=
    (hasDerivAt_collisionlessCharPeriod ((hP₀.differentiable one_ne_zero) ρ₀)
      ((hE₀.differentiable one_ne_zero) ρ₀)).differentiableAt.hasDerivAt
  let F : ℝ × ℝ → ℝ := fun q ↦ charE 0 P₀ E₀ q.1 q.2
  have hF_diff : Differentiable ℝ F := (contDiff_charE le_rfl 0 hP₀ hE₀).differentiable one_ne_zero
  have hrhs : HasDerivAt (fun r ↦ F (r, θ₀)) (charETilde 0 P₀ E₀ ρ₀ θ₀) ρ₀ := by
    simpa [F, charETilde_def] using (hasDerivAt_partialRho_of_differentiableAt (hF_diff (ρ₀, θ₀))).1
  have hγ : HasDerivAt (fun r ↦ (r, θ₀ + (n : ℝ) * T₀ r)) (1, n * deriv T₀ ρ₀) ρ₀ :=
    (hasDerivAt_id ρ₀).prodMk ((hT₀_der.const_mul (n : ℝ)).const_add θ₀)
  have hlhs_raw : HasDerivAt (fun r ↦ F (r, θ₀ + (n : ℝ) * T₀ r))
      (fderiv ℝ F (ρ₀, θn) (1, n * deriv T₀ ρ₀)) ρ₀ := by
    simpa only [Function.comp_def] using (hF_diff (ρ₀, θn)).hasFDerivAt.comp_hasDerivAt ρ₀ hγ
  rw [show (fun r ↦ F (r, θ₀ + (n : ℝ) * T₀ r)) = fun r ↦ F (r, θ₀) from
    funext fun r ↦ charE_zero_periodic P₀ E₀ r θ₀ n] at hlhs_raw
  have hfd := hlhs_raw.unique hrhs
  have hvec : ((1 : ℝ), (n : ℝ) * deriv T₀ ρ₀) =
      ((1 : ℝ), (0 : ℝ)) + ((n : ℝ) * deriv T₀ ρ₀) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul,
    (hasDerivAt_partialRho_of_differentiableAt (hF_diff (ρ₀, θn))).2,
    (hasDerivAt_partialTheta_of_differentiableAt (hF_diff (ρ₀, θn))).2,
    show partialTheta F ρ₀ θn = relVelocity (charP 0 P₀ E₀ ρ₀ θ₀) from by
      rw [partialTheta_apply, (hasDerivAt_charE 0 P₀ E₀ ρ₀ θn).deriv]
      exact congrArg relVelocity (charP_zero_periodic P₀ E₀ ρ₀ θ₀ n),
    show partialRho F ρ₀ θn = charETilde 0 P₀ E₀ ρ₀ θn by simp [F, charETilde_def]] at hfd
  linarith

/-- Secular linear evolution of the characteristic Jacobian $J(\rho_0, \theta)$ over $n$
characteristic periods in the collisionless model ($\nu = 0$). -/
theorem charJacobian_zero_add_nat_mul_period {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ₀ : ℝ) (n : ℕ) :
    charJacobian 0 P₀ E₀ ρ₀ (θ₀ + n * collisionlessCharPeriod P₀ E₀ ρ₀) =
      charJacobian 0 P₀ E₀ ρ₀ θ₀ -
        n * deriv (collisionlessCharPeriod P₀ E₀) ρ₀ * relVelocity (charP 0 P₀ E₀ ρ₀ θ₀) := by
  rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ _,
    charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ θ₀]
  linarith [charETilde_zero_add_nat_mul_period hP₀ hE₀ ρ₀ θ₀ n]

private lemma exists_nonneg_collisionlessPhase_eq (a φ₀ ψ : ℝ) (hψ : φ₀ ≤ ψ) :
    ∃ θ ≥ 0, collisionlessPhase a φ₀ θ = ψ := by
  have hcont : Continuous (collisionlessPhase a φ₀) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_collisionlessPhase a φ₀ t).continuousAt
  obtain ⟨m, hm⟩ := exists_nat_gt ((ψ - φ₀) / (2 * Real.pi))
  have hhi : ψ ≤ collisionlessPhase a φ₀ (m * collisionlessOscPeriod (a ^ 2)) := by
    have hshift := collisionlessPhase_add_nat_mul_period a φ₀ 0 m
    rw [zero_add, collisionlessPhase_zero] at hshift; rw [hshift]
    linarith [(div_lt_iff₀ Real.two_pi_pos).mp hm]
  obtain ⟨θ, hθ, hval⟩ := intermediate_value_Icc
    (mul_nonneg (Nat.cast_nonneg _) (collisionlessOscPeriod_pos (by linarith [sq_nonneg a])).le)
    hcont.continuousOn ⟨by simpa using hψ, hhi⟩
  exact ⟨θ, hθ.1, hval⟩

private lemma exists_nonneg_relVelocity_pos_and_neg {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ}
    (hne : charEnergy (P₀ ρ₀) (E₀ ρ₀) ≠ 2) :
    (∃ θ ≥ 0, 0 < relVelocity (charP 0 P₀ E₀ ρ₀ θ)) ∧
      (∃ θ ≥ 0, relVelocity (charP 0 P₀ E₀ ρ₀ θ) < 0) := by
  obtain ⟨φ₀, hchar⟩ := exists_phase_charP_charE_zero P₀ E₀ ρ₀
  set a := √(charEnergy (P₀ ρ₀) (E₀ ρ₀) - 2)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (sub_pos.2
    (lt_of_le_of_ne (two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)) hne.symm))
  obtain ⟨k, hk⟩ := exists_nat_gt (φ₀ / (2 * Real.pi))
  have hk_ge : φ₀ ≤ (k : ℝ) * (2 * Real.pi) := le_of_lt ((div_lt_iff₀ Real.two_pi_pos).mp hk)
  have hper : Function.Periodic Real.cos (2 * Real.pi) := Real.cos_add_two_pi
  constructor
  · obtain ⟨θPos, hθPos, hvalPos⟩ := exists_nonneg_collisionlessPhase_eq a φ₀ _ hk_ge
    refine ⟨θPos, hθPos, ?_⟩
    rw [(hchar θPos).1, relVelocity_collisionlessOscP, hvalPos,
      show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      hper.nat_mul k 0, Real.cos_zero, mul_one]
    exact mul_pos ha_pos (collisionlessAngleFreq_pos a _)
  · obtain ⟨θNeg, hθNeg, hvalNeg⟩ :=
      exists_nonneg_collisionlessPhase_eq a φ₀ (Real.pi + (k : ℝ) * (2 * Real.pi))
        (by linarith [Real.pi_pos])
    refine ⟨θNeg, hθNeg, ?_⟩
    rw [(hchar θNeg).1, relVelocity_collisionlessOscP, hvalNeg, hper.nat_mul k Real.pi, Real.cos_pi]
    nlinarith [collisionlessAngleFreq_pos a (Real.pi + (k : ℝ) * (2 * Real.pi))]

private lemma exists_charJacobian_neg_of_charEnergy_nonconst {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀)
    (hnc : ∃ ρ₁ ρ₂ : ℝ, charEnergy (P₀ ρ₁) (E₀ ρ₁) ≠ charEnergy (P₀ ρ₂) (E₀ ρ₂)) :
    ∃ ρ₀ : ℝ, ∃ Θ > 0, charJacobian 0 P₀ E₀ ρ₀ Θ < 0 := by
  have hP₀_diff : Differentiable ℝ P₀ := hP₀.differentiable one_ne_zero
  have hE₀_diff : Differentiable ℝ E₀ := hE₀.differentiable one_ne_zero
  obtain ⟨ρ₁, ρ₂, hneE⟩ := hnc
  obtain ⟨ρ₀, hdE_ne⟩ : ∃ ρ₀ : ℝ, deriv (fun r ↦ charEnergy (P₀ r) (E₀ r)) ρ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hneE (is_const_of_deriv_eq_zero
      (fun r ↦ (hasDerivAt_charEnergy_comp (hP₀_diff r) (hE₀_diff r)).differentiableAt) hall ρ₁ ρ₂)
  rw [(hasDerivAt_charEnergy_comp (hP₀_diff ρ₀) (hE₀_diff ρ₀)).deriv] at hdE_ne
  have hE0_ne_two : charEnergy (P₀ ρ₀) (E₀ ρ₀) ≠ 2 := fun h2 ↦ by
    obtain ⟨hP00, hE00⟩ := (charEnergy_eq_two_iff (P₀ ρ₀) (E₀ ρ₀)).mp h2
    simp [hP00, hE00] at hdE_ne
  have hdT₀_ne : deriv (collisionlessCharPeriod P₀ E₀) ρ₀ ≠ 0 := by
    rw [(hasDerivAt_collisionlessCharPeriod (hP₀_diff ρ₀) (hE₀_diff ρ₀)).deriv]
    exact mul_ne_zero
      (deriv_collisionlessOscPeriod_pos (sub_nonneg.2 (two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)))).ne'
      hdE_ne
  obtain ⟨⟨θPos, hθPos, hVPos⟩, ⟨θNeg, hθNeg, hVNeg⟩⟩ :=
    exists_nonneg_relVelocity_pos_and_neg hE0_ne_two
  obtain ⟨θ₀, hθ₀_nn, hc_pos⟩ : ∃ θ₀ ≥ 0,
      0 < deriv (collisionlessCharPeriod P₀ E₀) ρ₀ * relVelocity (charP 0 P₀ E₀ ρ₀ θ₀) := by
    rcases lt_or_gt_of_ne hdT₀_ne with hneg | hpos
    · exact ⟨θNeg, hθNeg, mul_pos_of_neg_of_neg hneg hVNeg⟩
    · exact ⟨θPos, hθPos, mul_pos hpos hVPos⟩
  set c := deriv (collisionlessCharPeriod P₀ E₀) ρ₀ * relVelocity (charP 0 P₀ E₀ ρ₀ θ₀)
  obtain ⟨m, hm⟩ := exists_nat_gt (charJacobian 0 P₀ E₀ ρ₀ θ₀ / c)
  let n : ℕ := m + 1
  have hm_lt : (m : ℝ) < n := by dsimp [n]; push_cast; linarith
  have hc_gt : charJacobian 0 P₀ E₀ ρ₀ θ₀ < n * c := by
    linarith [(div_lt_iff₀ hc_pos).mp (hm.trans hm_lt)]
  refine ⟨ρ₀, θ₀ + n * collisionlessCharPeriod P₀ E₀ ρ₀, add_pos_of_nonneg_of_pos hθ₀_nn
    (mul_pos (by positivity) (collisionlessCharPeriod_pos P₀ E₀ ρ₀)), ?_⟩
  have hsec := charJacobian_zero_add_nat_mul_period hP₀ hE₀ ρ₀ θ₀ n
  dsimp only [c] at hc_gt; linarith

private lemma charPTilde_ne_zero_or_charETilde_ne_zero_of_charJacobian_eq_zero
    {ν : ℝ} {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    {ρ₀ T : ℝ} (hJ : charJacobian ν P₀ E₀ ρ₀ T = 0) :
    charPTilde ν P₀ E₀ ρ₀ T ≠ 0 ∨ charETilde ν P₀ E₀ ρ₀ T ≠ 0 := by
  by_contra hboth; push Not at hboth; obtain ⟨hPt, hEt⟩ := hboth
  have hE0' : deriv E₀ ρ₀ = 1 := by
    linarith [charETilde_sub_charJacobian (ν := ν) (hP₀.of_le one_le_two) (hE₀.of_le one_le_two)
      ρ₀ T]
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t y ↦
    (-y.2 - ν * y.1, relCurvature (charP ν P₀ E₀ ρ₀ t) * y.1)
  let K : ℝ≥0 := ⟨|ν| + 1, by positivity⟩
  have hv_lip : ∀ t : ℝ, LipschitzWith K (v t) := fun t ↦ LipschitzWith.of_dist_le_mul fun y z ↦ by
    change dist (v t y) (v t z) ≤ (|ν| + 1) * dist y z
    rw [Prod.dist_eq, Prod.dist_eq]
    have hyz1 : |y.1 - z.1| ≤ dist y z := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hyz2 : |y.2 - z.2| ≤ dist y z := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    have hc1 : dist (-y.2 - ν * y.1) (-z.2 - ν * z.1) ≤ (|ν| + 1) * dist y z := by
      rw [Real.dist_eq, show (-y.2 - ν * y.1) - (-z.2 - ν * z.1) =
        -(y.2 - z.2) - ν * (y.1 - z.1) by ring]
      have hsub := abs_sub (-(y.2 - z.2)) (ν * (y.1 - z.1))
      rw [abs_neg, abs_mul] at hsub; nlinarith [abs_nonneg ν]
    have hc2 : dist (relCurvature (charP ν P₀ E₀ ρ₀ t) * y.1)
        (relCurvature (charP ν P₀ E₀ ρ₀ t) * z.1) ≤ (|ν| + 1) * dist y z := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (relCurvature_pos _)]
      nlinarith [relCurvature_le_one (charP ν P₀ E₀ ρ₀ t), abs_nonneg ν, abs_nonneg (y.1 - z.1),
        dist_nonneg (x := y) (y := z)]
    exact max_le hc1 hc2
  let Y : ℝ → ℝ × ℝ := fun t ↦ (charPTilde ν P₀ E₀ ρ₀ t, charETilde ν P₀ E₀ ρ₀ t)
  let Z : ℝ → ℝ × ℝ := fun _ ↦ (0, 0)
  have hY : ∀ t : ℝ, HasDerivAt Y (v t (Y t)) t := fun t ↦
    (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).1.prodMk
      (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).2
  have hZ : ∀ t : ℝ, HasDerivAt Z (v t (Z t)) t := fun t ↦ by
    simpa [Z, v] using (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))
  have hYZ : Y = Z := ODE_solution_unique_univ (v := v) (s := fun _ ↦ univ) (t₀ := T)
    (fun t ↦ (hv_lip t).lipschitzOnWith) (fun t ↦ ⟨hY t, trivial⟩) (fun t ↦ ⟨hZ t, trivial⟩)
    (by simp [Y, Z, hPt, hEt])
  have h0 : deriv E₀ ρ₀ = 0 := by simpa [Y, Z] using congrArg (fun f : ℝ → ℝ × ℝ ↦ (f 0).2) hYZ
  linarith

/-- Finite-time gradient blow-up in the collisionless ($\nu = 0$) relativistic cold plasma model:
for any $P_0, E_0 \in C^2(\mathbb{R})$ whose initial characteristic energy
$\rho \mapsto 2\sqrt{1 + P_0(\rho)^2} + E_0(\rho)^2$ is not identically constant on $\mathbb{R}$,
there exist a characteristic starting point $\rho_0 \in \mathbb{R}$ and a finite first blow-up time
$T_* > 0$ at which the characteristic Jacobian hits zero, $Q^2 + D^2 \to +\infty$ as
$\theta \to T_*^-$, and no $C^1$ Eulerian solution exists on $\mathbb{R} \times [0, T_*]$. -/
theorem collisionless_blowup_of_charEnergy_nonconst {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hnc : ∃ ρ₁ ρ₂ : ℝ, charEnergy (P₀ ρ₁) (E₀ ρ₁) ≠ charEnergy (P₀ ρ₂) (E₀ ρ₂)) :
    ∃ ρ₀ : ℝ, ∃ Tstar > 0,
      (∀ θ ∈ Ico 0 Tstar, 0 < charJacobian 0 P₀ E₀ ρ₀ θ) ∧
      charJacobian 0 P₀ E₀ ρ₀ Tstar = 0 ∧
      Tendsto (fun θ ↦ charQ 0 P₀ E₀ ρ₀ θ ^ 2 + charD 0 P₀ E₀ ρ₀ θ ^ 2) (𝓝[<] Tstar) atTop ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution 0 P₀ E₀ (Icc 0 Tstar) P E := by
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  obtain ⟨ρ₀, Θ, hΘ_pos, hJΘ_neg⟩ := exists_charJacobian_neg_of_charEnergy_nonconst hP₀1 hE₀1 hnc
  let J : ℝ → ℝ := charJacobian 0 P₀ E₀ ρ₀
  have hJ_cont : Continuous J :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_charJacobian hP₀ hE₀ ρ₀ t).continuousAt
  have hJ0 : J 0 = 1 := charJacobian_zero hP₀1 hE₀1 ρ₀
  let Zset : Set ℝ := Icc 0 Θ ∩ {t : ℝ | J t = 0}
  have hZ_bdd : BddBelow Zset := ⟨0, fun _ ht ↦ ht.1.1⟩
  obtain ⟨t₀, ht₀, hJt₀⟩ := intermediate_value_Icc' hΘ_pos.le hJ_cont.continuousOn
    ⟨hJΘ_neg.le, by linarith [hJ0]⟩
  let Tstar : ℝ := sInf Zset
  have hTstar_mem : Tstar ∈ Zset :=
    (isClosed_Icc.inter (isClosed_eq hJ_cont continuous_const)).csInf_mem ⟨t₀, ht₀, hJt₀⟩ hZ_bdd
  have hJTstar : J Tstar = 0 := hTstar_mem.2
  have hTstar_pos : 0 < Tstar := lt_of_le_of_ne hTstar_mem.1.1 fun h0 ↦ by
    rw [← h0, hJ0] at hJTstar; norm_num at hJTstar
  have hJ_pos_Ico : ∀ θ ∈ Ico 0 Tstar, 0 < J θ := fun θ hθ ↦ by
    by_contra hle; push Not at hle
    obtain ⟨τ, hτ_icc, hJτ⟩ := intermediate_value_Icc' hθ.1 hJ_cont.continuousOn
      ⟨hle, by linarith [hJ0]⟩
    exact absurd (csInf_le hZ_bdd ⟨⟨hτ_icc.1, hτ_icc.2.trans (hθ.2.le.trans hTstar_mem.1.2)⟩, hJτ⟩)
      (not_le.2 (lt_of_le_of_lt hτ_icc.2 hθ.2))
  have hne_tilde :=
    charPTilde_ne_zero_or_charETilde_ne_zero_of_charJacobian_eq_zero hP₀ hE₀ hJTstar
  have hnum_pos : 0 < charPTilde 0 P₀ E₀ ρ₀ Tstar ^ 2 + charETilde 0 P₀ E₀ ρ₀ Tstar ^ 2 := by
    rcases hne_tilde with hPne | hEne
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hPne) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hEne)
  have hPt_cont : Continuous (charPTilde 0 P₀ E₀ ρ₀) := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).1.continuousAt
  have hEt_cont : Continuous (charETilde 0 P₀ E₀ ρ₀) := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ t).2.continuousAt
  have hnum_cont : Continuous fun θ ↦ charPTilde 0 P₀ E₀ ρ₀ θ ^ 2 + charETilde 0 P₀ E₀ ρ₀ θ ^ 2 :=
    ((continuous_pow 2).comp hPt_cont).add ((continuous_pow 2).comp hEt_cont)
  have hJ2_cont : Continuous fun θ ↦ J θ ^ 2 := (continuous_pow 2).comp hJ_cont
  have hJ2_nhds0 : Tendsto (fun θ ↦ J θ ^ 2) (𝓝[<] Tstar) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have h0 : (0 : ℝ) = J Tstar ^ 2 := by simp [hJTstar]
      rw [h0]; exact (hJ2_cont.continuousAt (x := Tstar)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hTstar_pos] with θ hθ_gt hθ_lt
      exact sq_pos_of_pos (hJ_pos_Ico θ ⟨hθ_gt.le, hθ_lt⟩)
  have hblow : Tendsto (fun θ ↦ charQ 0 P₀ E₀ ρ₀ θ ^ 2 + charD 0 P₀ E₀ ρ₀ θ ^ 2)
      (𝓝[<] Tstar) atTop := by
    refine (Filter.Tendsto.pos_mul_atTop hnum_pos
      ((hnum_cont.continuousAt (x := Tstar)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_inv_nhdsGT_zero.comp hJ2_nhds0)).congr fun θ ↦ ?_
    dsimp only [Function.comp_def, J]; rw [charQ_def, charD_def, ← inv_pow]; ring
  exact ⟨ρ₀, Tstar, hTstar_pos, hJ_pos_Ico, hJTstar, hblow,
    not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hTstar_pos.le hJTstar hne_tilde⟩

/-- Along the blow-up characteristic of any $C^1$ Eulerian solution $(P, E)$ defined on
$\mathbb{R} \times [0, T_*)$, the squared Eulerian spatial gradient
$(\partial_\rho P)^2 + (\partial_\rho E)^2$ diverges to $+\infty$ as $\theta \to T_*^-$. -/
theorem eulerian_deriv_blowup_of_isC1PlasmaSolution_Ico {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρ₀ Tstar : ℝ} (hTstar : 0 < Tstar)
    (hJ_pos : ∀ θ ∈ Ico 0 Tstar, 0 < charJacobian ν P₀ E₀ ρ₀ θ)
    (hblow : Tendsto (fun θ ↦ charQ ν P₀ E₀ ρ₀ θ ^ 2 + charD ν P₀ E₀ ρ₀ θ ^ 2) (𝓝[<] Tstar) atTop)
    {P E : ℝ × ℝ → ℝ} (hsol : IsC1PlasmaSolution ν P₀ E₀ (Ico 0 Tstar) P E) :
    Tendsto (fun θ ↦
      partialRho P (charRho ν P₀ E₀ ρ₀ θ) θ ^ 2 + partialRho E (charRho ν P₀ E₀ ρ₀ θ) θ ^ 2)
      (𝓝[<] Tstar) atTop := by
  refine hblow.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [isOpen_Ioi.mem_nhds hTstar] with θ hθ_gt hθ_lt
  have hθ_ico : θ ∈ Ico 0 Tstar := ⟨hθ_gt.le, hθ_lt⟩
  have heq : ∀ r, P (charRho ν P₀ E₀ r θ, θ) = charP ν P₀ E₀ r θ ∧
      E (charRho ν P₀ E₀ r θ, θ) = charE ν P₀ E₀ r θ := fun r ↦
    eq_char_of_isC1PlasmaSolution_Icc hθ_gt.le
      (hsol.mono (left_mem_Icc.2 hθ_gt.le) fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hθ_lt⟩)
      r (right_mem_Icc.2 hθ_gt.le)
  have hder := (isC1PlasmaSolution_iff ν P₀ E₀ (Ico 0 Tstar) P E |>.mp hsol).2.2.2.2
  have hρ_diff : HasDerivAt (fun r ↦ charRho ν P₀ E₀ r θ) (charJacobian ν P₀ E₀ ρ₀ θ) ρ₀ := by
    rw [charJacobian_def]; exact (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charRho le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, θ))).1
  have hP_diff : HasDerivAt (fun r ↦ charP ν P₀ E₀ r θ) (charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
    rw [charPTilde_def]; exact (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charP le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, θ))).1
  have hE_diff : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ) (charETilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
    rw [charETilde_def]; exact (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charE le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, θ))).1
  have hP_comp := (hder (charRho ν P₀ E₀ ρ₀ θ) θ hθ_ico).1.comp ρ₀ hρ_diff
  have hE_comp := (hder (charRho ν P₀ E₀ ρ₀ θ) θ hθ_ico).2.1.comp ρ₀ hρ_diff
  have hP_lhs : HasDerivAt ((fun r ↦ P (r, θ)) ∘ fun r ↦ charRho ν P₀ E₀ r θ)
      (charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ := hP_diff.congr_of_eventuallyEq (.of_forall fun r ↦ (heq r).1)
  have hE_lhs : HasDerivAt ((fun r ↦ E (r, θ)) ∘ fun r ↦ charRho ν P₀ E₀ r θ)
      (charETilde ν P₀ E₀ ρ₀ θ) ρ₀ := hE_diff.congr_of_eventuallyEq (.of_forall fun r ↦ (heq r).2)
  have hJ_ne : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0 := (hJ_pos θ hθ_ico).ne'
  rw [show partialRho P (charRho ν P₀ E₀ ρ₀ θ) θ = charQ ν P₀ E₀ ρ₀ θ from by
        rw [charQ_def]; exact eq_div_of_mul_eq hJ_ne (hP_comp.unique hP_lhs),
      show partialRho E (charRho ν P₀ E₀ ρ₀ θ) θ = charD ν P₀ E₀ ρ₀ θ from by
        rw [charD_def]; exact eq_div_of_mul_eq hJ_ne (hE_comp.unique hE_lhs)]

/-- No global-in-time $C^1$ Eulerian solution exists on $\mathbb{R} \times [0, \infty)$ for the
collisionless ($\nu = 0$) Cauchy problem whenever $P_0, E_0 \in C^2(\mathbb{R})$ have nonconstant
characteristic energy. -/
theorem not_exists_c1PlasmaSolution_Ici_zero_of_charEnergy_nonconst {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hnc : ∃ ρ₁ ρ₂ : ℝ, charEnergy (P₀ ρ₁) (E₀ ρ₁) ≠ charEnergy (P₀ ρ₂) (E₀ ρ₂)) :
    ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution 0 P₀ E₀ (Ici 0) P E := by
  obtain ⟨_, Tstar, hTstar, -, -, -, hno⟩ := collisionless_blowup_of_charEnergy_nonconst hP₀ hE₀ hnc
  rintro ⟨P, E, hsol⟩
  exact hno ⟨P, E, hsol.mono (left_mem_Icc.2 hTstar.le) fun _ ht ↦ ht.1⟩

/-- Arbitrarily small smooth perturbations of the trivial equilibrium $(P, E) = (0, 0)$ blow up in
finite time when $\nu = 0$: for every $\varepsilon > 0$, there exist $P_0, E_0 \in
C^\infty(\mathbb{R})$ satisfying $P_0(\rho)^2 + E_0(\rho)^2 + P_0'(\rho)^2 + E_0'(\rho)^2 \le
\varepsilon^2$ uniformly in $\rho \in \mathbb{R}$, with nonconstant characteristic energy, whose
collisionless Cauchy problem suffers finite-time gradient blow-up. -/
theorem exists_arbitrarily_small_collisionless_blowup {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ E₀ : ℝ → ℝ, ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
      (∀ ρ : ℝ, P₀ ρ ^ 2 + E₀ ρ ^ 2 + deriv P₀ ρ ^ 2 + deriv E₀ ρ ^ 2 ≤ ε ^ 2) ∧
      (∃ ρ₁ ρ₂ : ℝ, charEnergy (P₀ ρ₁) (E₀ ρ₁) ≠ charEnergy (P₀ ρ₂) (E₀ ρ₂)) ∧
      ∃ ρ₀ : ℝ, ∃ Tstar > 0,
        (∀ θ ∈ Ico 0 Tstar, 0 < charJacobian 0 P₀ E₀ ρ₀ θ) ∧
        charJacobian 0 P₀ E₀ ρ₀ Tstar = 0 ∧
        Tendsto (fun θ ↦ charQ 0 P₀ E₀ ρ₀ θ ^ 2 + charD 0 P₀ E₀ ρ₀ θ ^ 2) (𝓝[<] Tstar) atTop ∧
        ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution 0 P₀ E₀ (Icc 0 Tstar) P E := by
  let P₀ : ℝ → ℝ := fun _ ↦ 0
  let E₀ : ℝ → ℝ := fun ρ ↦ (ε / 2) * Real.sin ρ
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_const
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const.mul Real.contDiff_sin
  have hsmall : ∀ ρ : ℝ, P₀ ρ ^ 2 + E₀ ρ ^ 2 + deriv P₀ ρ ^ 2 + deriv E₀ ρ ^ 2 ≤ ε ^ 2 := by
    intro ρ
    rw [show deriv P₀ ρ = 0 from deriv_const ρ (0 : ℝ),
      show deriv E₀ ρ = (ε / 2) * Real.cos ρ from ((Real.hasDerivAt_sin ρ).const_mul (ε / 2)).deriv]
    dsimp only [P₀, E₀]
    have hsc : ((ε / 2) * Real.sin ρ) ^ 2 + ((ε / 2) * Real.cos ρ) ^ 2 = (ε / 2) ^ 2 := by
      linear_combination (ε / 2) ^ 2 * Real.sin_sq_add_cos_sq ρ
    nlinarith [sq_pos_of_pos hε]
  have hnc : ∃ ρ₁ ρ₂ : ℝ, charEnergy (P₀ ρ₁) (E₀ ρ₁) ≠ charEnergy (P₀ ρ₂) (E₀ ρ₂) := by
    refine ⟨0, Real.pi / 2, ?_⟩
    simp only [P₀, E₀, Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one, charEnergy_apply,
      ne_eq]
    rw [show √(1 + (0 : ℝ) ^ 2) = 1 by norm_num]; nlinarith [sq_pos_of_pos hε]
  exact ⟨P₀, E₀, hP₀, hE₀, hsmall, hnc,
    collisionless_blowup_of_charEnergy_nonconst (hP₀.of_le (by simp)) (hE₀.of_le (by simp)) hnc⟩

/-- Converse simple-wave relation for spatially constant characteristic energy at $\nu = 0$: if
$P_0, E_0$ are differentiable on $\mathbb{R}$ and $2\sqrt{1 + P_0(\rho)^2} + E_0(\rho)^2 = C$ for
all $\rho \in \mathbb{R}$, then $E_0(\rho) E_0'(\rho) = -V(P_0(\rho)) P_0'(\rho)$ everywhere on
$\mathbb{R}$. -/
theorem mul_deriv_eq_neg_relVelocity_mul_deriv_of_charEnergy_const {P₀ E₀ : ℝ → ℝ} {C : ℝ}
    (hP₀ : Differentiable ℝ P₀) (hE₀ : Differentiable ℝ E₀)
    (hC : ∀ ρ : ℝ, charEnergy (P₀ ρ) (E₀ ρ) = C) (ρ : ℝ) :
    E₀ ρ * deriv E₀ ρ = -relVelocity (P₀ ρ) * deriv P₀ ρ := by
  have hc_der : HasDerivAt (fun r ↦ charEnergy (P₀ r) (E₀ r)) 0 ρ :=
    (hasDerivAt_const ρ C).congr_of_eventuallyEq (.of_forall hC)
  linarith [(hasDerivAt_charEnergy_comp (hP₀ ρ) (hE₀ ρ)).unique hc_der]

/-- Branch $w(p) = \sqrt{C - 2\gamma(p)}$ of the constant-energy level curve solves the
collisionless ($\nu = 0$) simple-wave profile equation on $\{p \mid 2\gamma(p) < C\}$. -/
theorem isSimpleWaveProfile_zero_sqrt_sub_lorentzGamma (C : ℝ) :
    IsSimpleWaveProfile 0 (fun p ↦ √(C - 2 * lorentzGamma p)) {p : ℝ | 2 * lorentzGamma p < C} := by
  rw [isSimpleWaveProfile_iff]; intro p hp
  have hin : HasDerivAt (fun x ↦ C - 2 * lorentzGamma x) (-2 * relVelocity p) p := by
    simpa [neg_mul] using ((hasDerivAt_lorentzGamma p).const_mul 2).const_sub C
  have hda := hin.sqrt (sub_pos.2 hp).ne'
  refine ⟨hda.differentiableAt, ?_⟩
  rw [hda.deriv]; field_simp [(Real.sqrt_pos.2 (sub_pos.2 hp)).ne']; ring

end Papers.arxiv_2103_11685

end

end
