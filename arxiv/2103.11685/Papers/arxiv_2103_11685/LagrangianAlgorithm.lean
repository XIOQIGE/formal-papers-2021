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
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lagrangian Formulation, Discrete Particle-Grid Method, and Laser-Wakefield Data

This module formalizes the equilibrium Lagrangian coordinate and Dawson displacement formulation,
the discrete $M$-particle Lagrangian ODE method and its exact Eulerian consistency, particle
ordering preservation and overturning blow-up, odd spatial symmetry preservation, the Gaussian
laser-wakefield initial profile, and the electron-ion collision-frequency formulas for Olga S.
Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of cold
collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.lagrangianCoord`, `Papers.arxiv_2103_11685.lagrangianDisp`,
  `Papers.arxiv_2103_11685.charRho_eq_lagrangianCoord_add_lagrangianDisp`,
  `Papers.arxiv_2103_11685.charRho_sub_integral_relVelocity`,
  `Papers.arxiv_2103_11685.lagrangianDisp_eq_add_integral_relVelocity`,
  `Papers.arxiv_2103_11685.lagrangianDisp_eq_eulerian_E`,
  `Papers.arxiv_2103_11685.strictMono_lagrangianCoord`,
  `Papers.arxiv_2103_11685.bijective_lagrangianCoord`: equilibrium coordinate $\rho^L$,
  displacement $R$, integral transition laws, Eulerian field relation, and invertibility under
  positive density.
* `Papers.arxiv_2103_11685.particleLagCoord`, `Papers.arxiv_2103_11685.particleP`,
  `Papers.arxiv_2103_11685.particleR`, `Papers.arxiv_2103_11685.particleQ`,
  `Papers.arxiv_2103_11685.particleD`, `Papers.arxiv_2103_11685.particleRho`,
  `Papers.arxiv_2103_11685.particleDensity`, `Papers.arxiv_2103_11685.particleSpacing`,
  `Papers.arxiv_2103_11685.hasDerivAt_particleP`,
  `Papers.arxiv_2103_11685.hasDerivAt_particleR`,
  `Papers.arxiv_2103_11685.hasDerivAt_particleQ`,
  `Papers.arxiv_2103_11685.hasDerivAt_particleD`, `Papers.arxiv_2103_11685.particleRho_eq`,
  `Papers.arxiv_2103_11685.particleDensity_eq_eulerian`,
  `Papers.arxiv_2103_11685.strictMono_particleRho_of_charJacobian_pos`,
  `Papers.arxiv_2103_11685.particleSpacing_pos_of_charJacobian_pos`,
  `Papers.arxiv_2103_11685.not_isC1PlasmaSolution_of_particle_crossing`: discrete $M$-particle
  ODEs, Eulerian consistency, ordering preservation, and trajectory-crossing blow-up obstruction.
* `Papers.arxiv_2103_11685.charP_neg_of_odd`, `Papers.arxiv_2103_11685.charE_neg_of_odd`,
  `Papers.arxiv_2103_11685.charRho_neg_of_odd`,
  `Papers.arxiv_2103_11685.charJacobian_neg_of_odd`,
  `Papers.arxiv_2103_11685.odd_of_isC1PlasmaSolution_Icc`: odd spatial symmetry of
  characteristics, evenness of the Jacobian, and Eulerian odd symmetry preservation.
* `Papers.arxiv_2103_11685.gaussianElectricInit`,
  `Papers.arxiv_2103_11685.contDiff_gaussianElectricInit`,
  `Papers.arxiv_2103_11685.deriv_gaussianElectricInit`,
  `Papers.arxiv_2103_11685.electronDensity_gaussianElectricInit_zero`,
  `Papers.arxiv_2103_11685.le_electronDensity_gaussianElectricInit`,
  `Papers.arxiv_2103_11685.lt_electronDensity_gaussianElectricInit_of_ne_zero`,
  `Papers.arxiv_2103_11685.tendsto_electronDensity_gaussianElectricInit_cocompact`,
  `Papers.arxiv_2103_11685.not_isSimpleWaveData_gaussianElectricInit`: Gaussian laser-wakefield
  initial profile, global density minimum at the origin, cocompact decay to equilibrium, and
  non-simple-wave status.
* `Papers.arxiv_2103_11685.plasmaCouplingEta`,
  `Papers.arxiv_2103_11685.collisionalFreqFormula`,
  `Papers.arxiv_2103_11685.plasmaCouplingEta_pos`,
  `Papers.arxiv_2103_11685.collisionalFreqFormula_pos`,
  `Papers.arxiv_2103_11685.collisionalFreqFormula_lt_of_tE_lt`: coupling parameter $\eta$,
  collision frequency $\nu$, positivity, and strict decrease with electron temperature.

## Source correspondence

* Section 4:
  - `\eqref{ptraek}`, `\eqref{peq3}`, line 764 -> `Papers.arxiv_2103_11685.lagrangianCoord`,
    `Papers.arxiv_2103_11685.lagrangianDisp`,
    `Papers.arxiv_2103_11685.charRho_eq_lagrangianCoord_add_lagrangianDisp`,
    `Papers.arxiv_2103_11685.charRho_sub_integral_relVelocity`,
    `Papers.arxiv_2103_11685.lagrangianDisp_eq_add_integral_relVelocity`,
    `Papers.arxiv_2103_11685.lagrangianDisp_eq_eulerian_E`,
    `Papers.arxiv_2103_11685.strictMono_lagrangianCoord`,
    `Papers.arxiv_2103_11685.bijective_lagrangianCoord`
  - `\eqref{peq4}`–`\eqref{peq8}`, lines 819–845 -> `Papers.arxiv_2103_11685.particleLagCoord`,
    `Papers.arxiv_2103_11685.particleP`, `Papers.arxiv_2103_11685.particleR`,
    `Papers.arxiv_2103_11685.particleQ`, `Papers.arxiv_2103_11685.particleD`,
    `Papers.arxiv_2103_11685.particleRho`, `Papers.arxiv_2103_11685.particleDensity`,
    `Papers.arxiv_2103_11685.particleSpacing`,
    `Papers.arxiv_2103_11685.hasDerivAt_particleP`,
    `Papers.arxiv_2103_11685.hasDerivAt_particleR`,
    `Papers.arxiv_2103_11685.hasDerivAt_particleQ`,
    `Papers.arxiv_2103_11685.hasDerivAt_particleD`, `Papers.arxiv_2103_11685.particleRho_eq`,
    `Papers.arxiv_2103_11685.particleDensity_eq_eulerian`,
    `Papers.arxiv_2103_11685.strictMono_particleRho_of_charJacobian_pos`,
    `Papers.arxiv_2103_11685.particleSpacing_pos_of_charJacobian_pos`,
    `Papers.arxiv_2103_11685.not_isC1PlasmaSolution_of_particle_crossing`
  - `\eqref{gauss}`, lines 862–868 -> `Papers.arxiv_2103_11685.gaussianElectricInit`,
    `Papers.arxiv_2103_11685.contDiff_gaussianElectricInit`,
    `Papers.arxiv_2103_11685.gaussianElectricInit_neg`,
    `Papers.arxiv_2103_11685.deriv_gaussianElectricInit`,
    `Papers.arxiv_2103_11685.isBounded_range_gaussianElectricInit`,
    `Papers.arxiv_2103_11685.isBounded_range_deriv_gaussianElectricInit`,
    `Papers.arxiv_2103_11685.electronDensity_gaussianElectricInit_zero`,
    `Papers.arxiv_2103_11685.le_electronDensity_gaussianElectricInit`,
    `Papers.arxiv_2103_11685.lt_electronDensity_gaussianElectricInit_of_ne_zero`,
    `Papers.arxiv_2103_11685.tendsto_electronDensity_gaussianElectricInit_cocompact`,
    `Papers.arxiv_2103_11685.not_isSimpleWaveData_gaussianElectricInit`
  - line 922 -> `Papers.arxiv_2103_11685.charP_neg_of_odd`,
    `Papers.arxiv_2103_11685.charE_neg_of_odd`, `Papers.arxiv_2103_11685.charRho_neg_of_odd`,
    `Papers.arxiv_2103_11685.charJacobian_neg_of_odd`,
    `Papers.arxiv_2103_11685.odd_of_isC1PlasmaSolution_Icc`
  - `\eqref{fornu}`, `\eqref{foreta}`, lines 937–945 ->
    `Papers.arxiv_2103_11685.plasmaCouplingEta`,
    `Papers.arxiv_2103_11685.collisionalFreqFormula`,
    `Papers.arxiv_2103_11685.plasmaCouplingEta_pos`,
    `Papers.arxiv_2103_11685.collisionalFreqFormula_pos`,
    `Papers.arxiv_2103_11685.collisionalFreqFormula_lt_of_tE_lt`

## Formalization Notes

In `\eqref{peq6}`, the quadratic momentum-gradient term is printed with the typographical symbol
$W^2(\rho^L_k, \theta)$ in place of $Q^2(\rho^L_k, \theta)$ from `\eqref{du1}` and
`\eqref{char1d}`; `Papers.arxiv_2103_11685.hasDerivAt_particleQ` uses `particleQ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2103_11685

/-! ### Private calculus and characteristic regularity helpers -/

private lemma contDiff_init_of_contDiffOn_Icc {n : WithTop ℕ∞} {F : ℝ × ℝ → ℝ} {F₀ : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hF : ContDiffOn ℝ n F (univ ×ˢ Icc 0 T))
    (hinit : ∀ ρ, F (ρ, 0) = F₀ ρ) : ContDiff ℝ n F₀ := by
  have hslice : ContDiffOn ℝ n (fun ρ : ℝ ↦ (ρ, (0 : ℝ))) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmaps : MapsTo (fun ρ : ℝ ↦ (ρ, (0 : ℝ))) univ (univ ×ˢ Icc 0 T) :=
    fun _ _ ↦ ⟨trivial, left_mem_Icc.2 hT⟩
  have hcomp : ContDiff ℝ n (fun ρ ↦ F (ρ, 0)) := contDiffOn_univ.mp (hF.comp hslice hmaps)
  simpa [funext hinit] using hcomp

private lemma hasDerivAt_charRho_rho₀ {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ : ℝ) :
    HasDerivAt (fun r ↦ charRho ν P₀ E₀ r θ) (charJacobian ν P₀ E₀ ρ₀ θ) ρ₀ := by
  have h := (hasDerivAt_partialRho_of_differentiableAt
    (((contDiff_charRho le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, θ))).1
  rwa [← congrFun (congrFun (charJacobian_def ν P₀ E₀) ρ₀) θ] at h

private lemma continuous_charJacobian_time {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ : ℝ) :
    Continuous (charJacobian ν P₀ E₀ ρ₀) := by
  have hc1 := contDiff_charRho le_rfl ν hP₀ hE₀
  have hfd_cont : Continuous fun t : ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ ↦ charRho ν P₀ E₀ q.1 q.2) (ρ₀, t) (1, 0) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hc1.continuous_fderiv one_ne_zero)).comp (continuous_const.prodMk continuous_id)
  refine hfd_cont.congr fun t ↦ ?_
  exact (hasDerivAt_partialRho_of_differentiableAt
    ((hc1.differentiable one_ne_zero) (ρ₀, t))).2.trans
    (congrFun (congrFun (charJacobian_def ν P₀ E₀) ρ₀) t).symm

private lemma intervalIntegrable_relVelocity_charP (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ a b : ℝ) :
    IntervalIntegrable (fun τ ↦ relVelocity (charP ν P₀ E₀ ρ₀ τ)) volume a b := by
  have hcont : Continuous (charP ν P₀ E₀ ρ₀) :=
    continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_charP ν P₀ E₀ ρ₀ τ).continuousAt
  exact (contDiff_relVelocity.continuous.comp hcont).intervalIntegrable a b

private lemma deriv_neg_of_odd {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) : deriv f (-x) = deriv f x := by
  have hda : HasDerivAt f (deriv f x) (-(-x)) := by simpa only [neg_neg] using hf.hasDerivAt
  have hcomp : HasDerivAt f (-(deriv f x * -1)) (-x) :=
    ((hda.comp (-x) (hasDerivAt_neg (-x))).neg).congr_of_eventuallyEq
      (.of_forall fun y ↦ by change f y = -f (-y); rw [hodd y, neg_neg])
  simpa using hcomp.deriv

/-! ### Equilibrium Lagrangian coordinate and Dawson displacement formulation -/

/-- Equilibrium Lagrangian coordinate $\rho^L(\rho_0) = \rho_0 - E_0(\rho_0)$ of the electron
initially at $\rho_0$. -/
def lagrangianCoord (E₀ : ℝ → ℝ) (ρ₀ : ℝ) : ℝ := ρ₀ - E₀ ρ₀

theorem lagrangianCoord_def (E₀ : ℝ → ℝ) :
    lagrangianCoord E₀ = fun ρ₀ ↦ ρ₀ - E₀ ρ₀ := by rfl

@[simp, grind =]
theorem lagrangianCoord_apply (E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    lagrangianCoord E₀ ρ₀ = ρ₀ - E₀ ρ₀ := by rfl

/-- Particle displacement $R(\rho_0, \theta) = E_c(\rho_0, \theta)$ relative to its equilibrium
Lagrangian coordinate along the characteristic starting at $\rho_0$. -/
def lagrangianDisp (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ := charE ν P₀ E₀ ρ₀ θ

theorem lagrangianDisp_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    lagrangianDisp ν P₀ E₀ = fun ρ₀ θ ↦ charE ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =]
theorem lagrangianDisp_apply (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    lagrangianDisp ν P₀ E₀ ρ₀ θ = charE ν P₀ E₀ ρ₀ θ := by rfl

/-- Decomposition of the characteristic trajectory into equilibrium Lagrangian coordinate plus
displacement: $\rho_c(\rho_0, \theta) = \rho^L(\rho_0) + R(\rho_0, \theta)$. -/
theorem charRho_eq_lagrangianCoord_add_lagrangianDisp (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charRho ν P₀ E₀ ρ₀ θ = lagrangianCoord E₀ ρ₀ + lagrangianDisp ν P₀ E₀ ρ₀ θ := by
  rw [lagrangianCoord_apply, lagrangianDisp_apply]
  exact charRho_eq_add_charE ν P₀ E₀ ρ₀ θ

/-- Integral kinematic transition identity
$\rho_c(\rho_0, \theta) - \int_0^\theta V(P_c(\rho_0, \tau))\,\mathrm{d}\tau = \rho_0$. -/
theorem charRho_sub_integral_relVelocity (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charRho ν P₀ E₀ ρ₀ θ - ∫ τ in (0 : ℝ)..θ, relVelocity (charP ν P₀ E₀ ρ₀ τ) = ρ₀ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_charRho ν P₀ E₀ ρ₀ τ)
    (intervalIntegrable_relVelocity_charP ν P₀ E₀ ρ₀ 0 θ)
  rw [hftc, charRho_zero]; ring

/-- Integral representation of the particle displacement:
$R(\rho_0, \theta) = E_0(\rho_0) + \int_0^\theta V(P_c(\rho_0, \tau))\,\mathrm{d}\tau$. -/
theorem lagrangianDisp_eq_add_integral_relVelocity (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    lagrangianDisp ν P₀ E₀ ρ₀ θ =
      E₀ ρ₀ + ∫ τ in (0 : ℝ)..θ, relVelocity (charP ν P₀ E₀ ρ₀ τ) := by
  rw [lagrangianDisp_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_charE ν P₀ E₀ ρ₀ τ)
    (intervalIntegrable_relVelocity_charP ν P₀ E₀ ρ₀ 0 θ)
  rw [hftc, charE_zero]; ring

/-- Dawson field-displacement relation along characteristics: for any $C^1$ solution $(P, E)$ on
$\mathbb{R} \times [0, T]$ ($T \ge 0$) and $\theta \in [0, T]$,
$R(\rho_0, \theta) = E(\rho^L(\rho_0) + R(\rho_0, \theta), \theta)$. -/
theorem lagrangianDisp_eq_eulerian_E {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {P E : ℝ × ℝ → ℝ} (hsol : IsC1PlasmaSolution ν P₀ E₀ (Icc 0 T) P E)
    (ρ₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    lagrangianDisp ν P₀ E₀ ρ₀ θ =
      E (lagrangianCoord E₀ ρ₀ + lagrangianDisp ν P₀ E₀ ρ₀ θ, θ) := by
  rw [← charRho_eq_lagrangianCoord_add_lagrangianDisp ν P₀ E₀ ρ₀ θ, lagrangianDisp_apply]
  exact (eq_char_of_isC1PlasmaSolution_Icc hT hsol ρ₀ hθ).2.symm

/-- When $E_0$ is differentiable and $1 - E_0'(\rho) > 0$ everywhere, the equilibrium Lagrangian
coordinate map $\rho_0 \mapsto \rho^L(\rho_0)$ is strictly increasing. -/
theorem strictMono_lagrangianCoord {E₀ : ℝ → ℝ} (hE₀ : Differentiable ℝ E₀)
    (hdens : ∀ ρ, 0 < 1 - deriv E₀ ρ) : StrictMono (lagrangianCoord E₀) := by
  refine strictMono_of_deriv_pos fun ρ ↦ ?_
  have hda : HasDerivAt (lagrangianCoord E₀) (1 - deriv E₀ ρ) ρ := by
    rw [lagrangianCoord_def]; exact (hasDerivAt_id ρ).sub (hE₀ ρ).hasDerivAt
  rw [hda.deriv]; exact hdens ρ

/-- When $E_0$ is differentiable and the initial electron density is uniformly bounded below by a
positive constant $\delta > 0$ ($\forall \rho,\, \delta \le 1 - E_0'(\rho)$), the equilibrium
Lagrangian coordinate map $\rho_0 \mapsto \rho^L(\rho_0)$ is strictly increasing and bijective on
$\mathbb{R}$. -/
theorem bijective_lagrangianCoord {E₀ : ℝ → ℝ} (hE₀ : Differentiable ℝ E₀)
    (hdens : ∃ δ > 0, ∀ ρ, δ ≤ 1 - deriv E₀ ρ) :
    StrictMono (lagrangianCoord E₀) ∧ Function.Bijective (lagrangianCoord E₀) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hdens
  have hsm := strictMono_lagrangianCoord hE₀ fun ρ ↦ lt_of_lt_of_le hδ_pos (hδ ρ)
  refine ⟨hsm, hsm.injective, fun y ↦ ?_⟩
  let g : ℝ → ℝ := fun ρ ↦ lagrangianCoord E₀ ρ - δ * ρ
  have hg_der : ∀ ρ, HasDerivAt g ((1 - deriv E₀ ρ) - δ) ρ := fun ρ ↦ by
    have hf : HasDerivAt (lagrangianCoord E₀) (1 - deriv E₀ ρ) ρ := by
      rw [lagrangianCoord_def]; exact (hasDerivAt_id ρ).sub (hE₀ ρ).hasDerivAt
    exact hf.sub (by simpa using (hasDerivAt_id ρ).const_mul δ)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun ρ ↦ (hg_der ρ).differentiableAt) (fun ρ ↦ by rw [(hg_der ρ).deriv]; linarith [hδ ρ])
  let R : ℝ := (|y - lagrangianCoord E₀ 0| + 1) / δ
  have hR_pos : 0 < R := div_pos (by positivity) hδ_pos
  have hδR : δ * R = |y - lagrangianCoord E₀ 0| + 1 := mul_div_cancel₀ _ hδ_pos.ne'
  have habs := abs_le.mp (le_rfl : |y - lagrangianCoord E₀ 0| ≤ |y - lagrangianCoord E₀ 0|)
  have hlo : lagrangianCoord E₀ (-R) ≤ y := by
    have h1 : lagrangianCoord E₀ (-R) + δ * R ≤ lagrangianCoord E₀ 0 := by
      simpa [g] using hg_mono (by linarith : -R ≤ 0)
    linarith [habs.1]
  have hhi : y ≤ lagrangianCoord E₀ R := by
    have h1 : lagrangianCoord E₀ 0 ≤ lagrangianCoord E₀ R - δ * R := by
      simpa [g] using hg_mono hR_pos.le
    linarith [habs.2]
  have hcont : Continuous (lagrangianCoord E₀) := by
    rw [lagrangianCoord_def]; exact continuous_id.sub hE₀.continuous
  exact (intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩).imp
    fun x hx ↦ hx.2

/-! ### Discrete $M$-particle Lagrangian system, ordering, and overturning blow-up -/

/-- Equilibrium Lagrangian coordinate $\rho^L_k = \rho_k(0) - E_0(\rho_k(0))$ of particle $k$. -/
def particleLagCoord {M : ℕ} (E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) : ℝ :=
  lagrangianCoord E₀ (ρGrid k)
theorem particleLagCoord_def {M : ℕ} (E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleLagCoord E₀ ρGrid = fun k ↦ lagrangianCoord E₀ (ρGrid k) := by rfl
@[simp, grind =] theorem particleLagCoord_apply {M : ℕ} (E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) : particleLagCoord E₀ ρGrid k = ρGrid k - E₀ (ρGrid k) := by rfl

/-- Momentum $P(\rho^L_k, \theta)$ of the $k$-th Lagrangian particle at time $\theta$. -/
def particleP {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) : ℝ :=
  charP ν P₀ E₀ (ρGrid k) θ
theorem particleP_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleP ν P₀ E₀ ρGrid = fun k θ ↦ charP ν P₀ E₀ (ρGrid k) θ := by rfl
@[grind =] theorem particleP_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : particleP ν P₀ E₀ ρGrid k θ = charP ν P₀ E₀ (ρGrid k) θ := by rfl

/-- Displacement $R(\rho^L_k, \theta)$ of the $k$-th Lagrangian particle at time $\theta$. -/
def particleR {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) : ℝ :=
  lagrangianDisp ν P₀ E₀ (ρGrid k) θ
theorem particleR_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleR ν P₀ E₀ ρGrid = fun k θ ↦ lagrangianDisp ν P₀ E₀ (ρGrid k) θ := by rfl
@[grind =] theorem particleR_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : particleR ν P₀ E₀ ρGrid k θ = charE ν P₀ E₀ (ρGrid k) θ := by rfl

/-- Spatial momentum gradient $Q(\rho^L_k, \theta)$ transported along the $k$-th particle. -/
def particleQ {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) : ℝ :=
  charQ ν P₀ E₀ (ρGrid k) θ
theorem particleQ_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleQ ν P₀ E₀ ρGrid = fun k θ ↦ charQ ν P₀ E₀ (ρGrid k) θ := by rfl
@[grind =] theorem particleQ_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : particleQ ν P₀ E₀ ρGrid k θ = charQ ν P₀ E₀ (ρGrid k) θ := by rfl

/-- Spatial electric-field gradient $D(\rho^L_k, \theta)$ transported along the $k$-th particle. -/
def particleD {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) : ℝ :=
  charD ν P₀ E₀ (ρGrid k) θ
theorem particleD_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleD ν P₀ E₀ ρGrid = fun k θ ↦ charD ν P₀ E₀ (ρGrid k) θ := by rfl
@[grind =] theorem particleD_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : particleD ν P₀ E₀ ρGrid k θ = charD ν P₀ E₀ (ρGrid k) θ := by rfl

/-- Eulerian trajectory position $\rho_k(\theta)$ of the $k$-th particle at time $\theta$. -/
def particleRho {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) : ℝ :=
  charRho ν P₀ E₀ (ρGrid k) θ
theorem particleRho_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleRho ν P₀ E₀ ρGrid = fun k θ ↦ charRho ν P₀ E₀ (ρGrid k) θ := by rfl
@[grind =] theorem particleRho_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : particleRho ν P₀ E₀ ρGrid k θ = charRho ν P₀ E₀ (ρGrid k) θ := by rfl

/-- Electron density $1 - D(\rho^L_k, \theta)$ along the $k$-th particle trajectory. -/
def particleDensity {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) : ℝ := 1 - particleD ν P₀ E₀ ρGrid k θ
theorem particleDensity_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) :
    particleDensity ν P₀ E₀ ρGrid = fun k θ ↦ 1 - particleD ν P₀ E₀ ρGrid k θ := by rfl
@[simp, grind =] theorem particleDensity_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) :
    particleDensity ν P₀ E₀ ρGrid k θ = 1 - particleD ν P₀ E₀ ρGrid k θ := by rfl

/-- Adjacent Eulerian inter-particle spacing $h_k(\theta) = \rho_{k+1}(\theta) - \rho_k(\theta)$ for
an $(M + 1)$-node initial grid. -/
def particleSpacing {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin (M + 1) → ℝ)
    (k : Fin M) (θ : ℝ) : ℝ :=
  charRho ν P₀ E₀ (ρGrid k.succ) θ - charRho ν P₀ E₀ (ρGrid k.castSucc) θ
theorem particleSpacing_def {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin (M + 1) → ℝ) :
    particleSpacing ν P₀ E₀ ρGrid =
      fun k θ ↦ charRho ν P₀ E₀ (ρGrid k.succ) θ - charRho ν P₀ E₀ (ρGrid k.castSucc) θ := by rfl
@[simp, grind =] theorem particleSpacing_apply {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ)
    (ρGrid : Fin (M + 1) → ℝ) (k : Fin M) (θ : ℝ) :
    particleSpacing ν P₀ E₀ ρGrid k θ =
      charRho ν P₀ E₀ (ρGrid k.succ) θ - charRho ν P₀ E₀ (ρGrid k.castSucc) θ := by rfl

/-- Initial momentum condition $P(\rho^L_k, 0) = P_0(\rho_k)$ for the $k$-th particle. -/
@[simp, grind =] theorem particleP_zero {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) : particleP ν P₀ E₀ ρGrid k 0 = P₀ (ρGrid k) := by rw [particleP_apply, charP_zero]

/-- Initial displacement condition $R(\rho^L_k, 0) = E_0(\rho_k)$ for the $k$-th particle. -/
@[simp, grind =] theorem particleR_zero {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) : particleR ν P₀ E₀ ρGrid k 0 = E₀ (ρGrid k) := by rw [particleR_apply, charE_zero]

/-- Initial Eulerian position $\rho_k(0) = \rho_k$ of the $k$-th particle. -/
@[simp, grind =] theorem particleRho_zero {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) : particleRho ν P₀ E₀ ρGrid k 0 = ρGrid k := by rw [particleRho_apply, charRho_zero]

/-- Exact momentum ODE $\mathrm{d}P(\rho^L_k, \theta) / \mathrm{d}\theta =
-R(\rho^L_k, \theta) - \nu P(\rho^L_k, \theta)$ for the $k$-th Lagrangian particle. -/
theorem hasDerivAt_particleP {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) :
    HasDerivAt (particleP ν P₀ E₀ ρGrid k)
      (-particleR ν P₀ E₀ ρGrid k θ - ν * particleP ν P₀ E₀ ρGrid k θ) θ := by
  have hfun : particleP ν P₀ E₀ ρGrid k = charP ν P₀ E₀ (ρGrid k) :=
    funext fun t ↦ particleP_apply ν P₀ E₀ ρGrid k t
  rw [particleR_apply, hfun]
  exact hasDerivAt_charP ν P₀ E₀ (ρGrid k) θ

/-- Exact displacement ODE $\mathrm{d}R(\rho^L_k, \theta) / \mathrm{d}\theta =
V(P(\rho^L_k, \theta))$ for the $k$-th Lagrangian particle. -/
theorem hasDerivAt_particleR {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ)
    (k : Fin M) (θ : ℝ) :
    HasDerivAt (particleR ν P₀ E₀ ρGrid k) (relVelocity (particleP ν P₀ E₀ ρGrid k θ)) θ := by
  have hfun : particleR ν P₀ E₀ ρGrid k = charE ν P₀ E₀ (ρGrid k) :=
    funext fun t ↦ particleR_apply ν P₀ E₀ ρGrid k t
  rw [hfun, particleP_apply]
  exact hasDerivAt_charE ν P₀ E₀ (ρGrid k) θ

/-- Initial momentum-gradient condition $Q(\rho^L_k, 0) = P_0'(\rho_k)$ for $P_0, E_0 \in C^1$. -/
@[simp, grind =]
theorem particleQ_zero {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρGrid : Fin M → ℝ) (k : Fin M) :
    particleQ ν P₀ E₀ ρGrid k 0 = deriv P₀ (ρGrid k) := by rw [particleQ_apply, charQ_zero hP₀ hE₀]

/-- Initial field-gradient condition $D(\rho^L_k, 0) = E_0'(\rho_k)$ for $P_0, E_0 \in C^1$. -/
@[simp, grind =]
theorem particleD_zero {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρGrid : Fin M → ℝ) (k : Fin M) :
    particleD ν P₀ E₀ ρGrid k 0 = deriv E₀ (ρGrid k) := by rw [particleD_apply, charD_zero hP₀ hE₀]

/-- Exact momentum-gradient ODE $\mathrm{d}Q(\rho^L_k, \theta) / \mathrm{d}\theta =
-D(\rho^L_k, \theta) - K(P(\rho^L_k, \theta)) Q(\rho^L_k, \theta)^2 - \nu Q(\rho^L_k, \theta)$
along the $k$-th particle when $P_0, E_0 \in C^2(\mathbb{R})$ and $J(\rho_k, \theta) \ne 0$. -/
theorem hasDerivAt_particleQ {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ (ρGrid k) θ ≠ 0) :
    HasDerivAt (particleQ ν P₀ E₀ ρGrid k)
      (-particleD ν P₀ E₀ ρGrid k θ -
        relCurvature (particleP ν P₀ E₀ ρGrid k θ) * particleQ ν P₀ E₀ ρGrid k θ ^ 2 -
        ν * particleQ ν P₀ E₀ ρGrid k θ) θ := by
  have hfun : particleQ ν P₀ E₀ ρGrid k = charQ ν P₀ E₀ (ρGrid k) :=
    funext fun t ↦ particleQ_apply ν P₀ E₀ ρGrid k t
  rw [particleD_apply, particleP_apply, hfun]
  exact (hasDerivAt_charQ hP₀ hE₀ (ρGrid k) θ hJ).congr_deriv (by ring)

/-- Exact field-gradient ODE $\mathrm{d}D(\rho^L_k, \theta) / \mathrm{d}\theta =
(1 - D(\rho^L_k, \theta)) K(P(\rho^L_k, \theta)) Q(\rho^L_k, \theta)$ along the $k$-th particle
when $P_0, E_0 \in C^2(\mathbb{R})$ and $J(\rho_k, \theta) \ne 0$. -/
theorem hasDerivAt_particleD {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ (ρGrid k) θ ≠ 0) :
    HasDerivAt (particleD ν P₀ E₀ ρGrid k)
      ((1 - particleD ν P₀ E₀ ρGrid k θ) *
        relCurvature (particleP ν P₀ E₀ ρGrid k θ) * particleQ ν P₀ E₀ ρGrid k θ) θ := by
  have hfun : particleD ν P₀ E₀ ρGrid k = charD ν P₀ E₀ (ρGrid k) :=
    funext fun t ↦ particleD_apply ν P₀ E₀ ρGrid k t
  rw [particleP_apply, particleQ_apply, hfun]
  exact (hasDerivAt_charD hP₀ hE₀ (ρGrid k) θ hJ).congr_deriv (by ring)

/-- Eulerian trajectory decomposition $\rho_k(\theta) = \rho^L_k + R(\rho^L_k, \theta)$ for the
$k$-th particle. -/
theorem particleRho_eq {M : ℕ} (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρGrid : Fin M → ℝ) (k : Fin M) (θ : ℝ) :
    particleRho ν P₀ E₀ ρGrid k θ =
      particleLagCoord E₀ ρGrid k + particleR ν P₀ E₀ ρGrid k θ := by
  rw [particleRho_apply, particleLagCoord_apply, particleR_apply,
    charRho_eq_lagrangianCoord_add_lagrangianDisp, lagrangianCoord_apply, lagrangianDisp_apply]

/-- For every classical $C^2$ plasma solution $(P, E)$ on $\mathbb{R} \times [0, T]$ ($T \ge 0$),
the characteristic Jacobian $J(\rho_0, \theta)$ is strictly positive for all $\rho_0 \in
\mathbb{R}$ and $\theta \in [0, T]$. -/
theorem charJacobian_pos_of_isClassicalPlasmaSolution_Icc {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) {P E : ℝ × ℝ → ℝ} (hsol : IsClassicalPlasmaSolution ν P₀ E₀ (Icc 0 T) P E)
    (ρ₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) : 0 < charJacobian ν P₀ E₀ ρ₀ θ := by
  obtain ⟨hP2, hE2, hsol1⟩ := (isClassicalPlasmaSolution_iff ν P₀ E₀ (Icc 0 T) P E).mp hsol
  have hinit := ((isC1PlasmaSolution_iff ν P₀ E₀ (Icc 0 T) P E).mp hsol1).2.2.2.1
  have hP₀2 : ContDiff ℝ 2 P₀ := contDiff_init_of_contDiffOn_Icc hT hP2 fun r ↦ (hinit r).1
  have hE₀2 : ContDiff ℝ 2 E₀ := contDiff_init_of_contDiffOn_Icc hT hE2 fun r ↦ (hinit r).2
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀2.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀2.of_le one_le_two
  have hne : ∀ τ ∈ Icc 0 T, charJacobian ν P₀ E₀ ρ₀ τ ≠ 0 := by
    intro τ hτ hJ0
    have hsol_τ := hsol1.mono (left_mem_Icc.2 hτ.1) (Icc_subset_Icc_right hτ.2)
    have hboth : ¬ (charPTilde ν P₀ E₀ ρ₀ τ ≠ 0 ∨ charETilde ν P₀ E₀ ρ₀ τ ≠ 0) :=
      fun hor ↦ not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hτ.1 hJ0 hor ⟨P, E, hsol_τ⟩
    push Not at hboth
    obtain ⟨hPt0, hEt0⟩ := hboth
    have hdE_one : deriv E₀ ρ₀ = 1 := by
      linarith [charETilde_sub_charJacobian (ν := ν) hP₀1 hE₀1 ρ₀ τ]
    let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z ↦
      (z.2 + ν * z.1, -relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * z.1)
    let K : ℝ≥0 := ⟨|ν| + 1, by positivity⟩
    have hv_lip : ∀ s : ℝ, LipschitzWith K (v s) := fun s ↦ by
      refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
      change dist (v s z) (v s w) ≤ (|ν| + 1) * dist z w
      rw [Prod.dist_eq]
      have h1 : |z.1 - w.1| ≤ dist z w := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
      have h2 : |z.2 - w.2| ≤ dist z w := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
      have hc1 : dist (z.2 + ν * z.1) (w.2 + ν * w.1) ≤ (|ν| + 1) * dist z w := by
        rw [Real.dist_eq, show (z.2 + ν * z.1) - (w.2 + ν * w.1) =
          (z.2 - w.2) + ν * (z.1 - w.1) by ring]
        calc
          |(z.2 - w.2) + ν * (z.1 - w.1)|
              ≤ |z.2 - w.2| + |ν * (z.1 - w.1)| := abs_add_le _ _
          _ = |z.2 - w.2| + |ν| * |z.1 - w.1| := by rw [abs_mul]
          _ ≤ dist z w + |ν| * dist z w := by gcongr
          _ = (|ν| + 1) * dist z w := by ring
      have hc2 : dist (-relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * z.1)
          (-relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * w.1) ≤ (|ν| + 1) * dist z w := by
        rw [Real.dist_eq, show -relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * z.1 -
            (-relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * w.1) =
            -relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * (z.1 - w.1) by ring,
          abs_mul, abs_neg, abs_of_pos (relCurvature_pos _)]
        exact mul_le_mul ((relCurvature_le_one _).trans (by linarith [abs_nonneg ν])) h1
          (abs_nonneg _) (by positivity)
      exact max_le hc1 hc2
    let u : ℝ → ℝ × ℝ := fun s ↦ (charPTilde ν P₀ E₀ ρ₀ (τ - s), charETilde ν P₀ E₀ ρ₀ (τ - s))
    have hu_der : ∀ s : ℝ, HasDerivAt u (v s (u s)) s := fun s ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) s := (hasDerivAt_id s).const_sub τ
      obtain ⟨hPd, hEd⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀2 hE₀2 ρ₀ (τ - s)
      have h1 : HasDerivAt (fun r ↦ charPTilde ν P₀ E₀ ρ₀ (τ - r))
          (charETilde ν P₀ E₀ ρ₀ (τ - s) + ν * charPTilde ν P₀ E₀ ρ₀ (τ - s)) s := by
        simpa [Function.comp_def] using (hPd.comp s hsub).congr_deriv (by ring)
      have h2 : HasDerivAt (fun r ↦ charETilde ν P₀ E₀ ρ₀ (τ - r))
          (-relCurvature (charP ν P₀ E₀ ρ₀ (τ - s)) * charPTilde ν P₀ E₀ ρ₀ (τ - s)) s := by
        simpa [Function.comp_def] using (hEd.comp s hsub).congr_deriv (by ring)
      exact h1.prodMk h2
    have hz_der : ∀ s ∈ Ico 0 τ,
        HasDerivWithinAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (v s (0, 0)) (Ici s) s :=
      fun s _ ↦ (HasDerivWithinAt.prodMk (hasDerivWithinAt_const s (Ici s) (0 : ℝ))
        (hasDerivWithinAt_const s (Ici s) (0 : ℝ))).congr_deriv (by simp [v])
    have heq := ODE_solution_unique hv_lip
      (fun s _ ↦ (hu_der s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hu_der s).hasDerivWithinAt) continuousOn_const hz_der
      (by simp [u, hPt0, hEt0]) (right_mem_Icc.2 hτ.1)
    have hdE_zero : deriv E₀ ρ₀ = 0 := by simpa [u] using congrArg Prod.snd heq
    linarith
  by_contra hle
  push Not at hle
  obtain ⟨τ, hτ, hJτ⟩ := intermediate_value_Icc' hθ.1
    (continuous_charJacobian_time hP₀1 hE₀1 ρ₀).continuousOn
    ⟨hle, by rw [charJacobian_zero hP₀1 hE₀1]; norm_num⟩
  exact hne τ ⟨hτ.1, hτ.2.trans hθ.2⟩ hJτ

/-- Exact consistency of the discrete $M$-particle Lagrangian density with the Eulerian electron
density $N(\rho_k(\theta), \theta) = 1 - D(\rho^L_k, \theta)$ for any classical $C^2$ plasma
solution on $\mathbb{R} \times [0, T]$ ($T \ge 0$). -/
theorem particleDensity_eq_eulerian {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {P E : ℝ × ℝ → ℝ} (hsol : IsClassicalPlasmaSolution ν P₀ E₀ (Icc 0 T) P E)
    (ρGrid : Fin M → ℝ) (k : Fin M) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    particleDensity ν P₀ E₀ ρGrid k θ =
      electronDensity E (particleRho ν P₀ E₀ ρGrid k θ) θ := by
  have hJ := charJacobian_pos_of_isClassicalPlasmaSolution_Icc hT hsol (ρGrid k) hθ
  obtain ⟨hP2, hE2, hsol1⟩ := (isClassicalPlasmaSolution_iff ν P₀ E₀ (Icc 0 T) P E).mp hsol
  obtain ⟨-, -, -, hinit, hder⟩ := (isC1PlasmaSolution_iff ν P₀ E₀ (Icc 0 T) P E).mp hsol1
  have hP₀1 : ContDiff ℝ 1 P₀ :=
    (contDiff_init_of_contDiffOn_Icc hT hP2 fun r ↦ (hinit r).1).of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ :=
    (contDiff_init_of_contDiffOn_Icc hT hE2 fun r ↦ (hinit r).2).of_le one_le_two
  have hρ_da := hasDerivAt_charRho_rho₀ (ν := ν) hP₀1 hE₀1 (ρGrid k) θ
  have hE_da : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ) (charETilde ν P₀ E₀ (ρGrid k) θ)
      (ρGrid k) := by
    have h := (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charE le_rfl ν hP₀1 hE₀1).differentiable one_ne_zero) (ρGrid k, θ))).1
    rwa [← congrFun (congrFun (charETilde_def ν P₀ E₀) (ρGrid k)) θ] at h
  have hcomp : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ)
      (partialRho E (charRho ν P₀ E₀ (ρGrid k) θ) θ * charJacobian ν P₀ E₀ (ρGrid k) θ)
      (ρGrid k) := by
    have hc := (hder (charRho ν P₀ E₀ (ρGrid k) θ) θ hθ).2.1.comp (ρGrid k) hρ_da
    exact hc.congr_of_eventuallyEq
      (.of_forall fun r ↦ (eq_char_of_isC1PlasmaSolution_Icc hT hsol1 r hθ).2.symm)
  rw [particleDensity_apply, electronDensity_apply, particleRho_apply, particleD_apply,
    congrFun (congrFun (charD_def ν P₀ E₀) (ρGrid k)) θ, hE_da.unique hcomp,
    mul_div_cancel_right₀ _ hJ.ne']

/-- Strict monotonicity of the discrete particle positions $k \mapsto \rho_k(\theta)$ whenever the
initial grid is strictly increasing and the characteristic Jacobian is everywhere positive at time
$\theta$. -/
theorem strictMono_particleRho_of_charJacobian_pos {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρGrid : Fin M → ℝ}
    (hGrid : StrictMono ρGrid) {θ : ℝ} (hJ : ∀ ρ₀, 0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    StrictMono (fun k ↦ particleRho ν P₀ E₀ ρGrid k θ) := by
  have hρ_mono : StrictMono (fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ) :=
    strictMono_of_deriv_pos fun ρ₀ ↦ by
      rw [(hasDerivAt_charRho_rho₀ hP₀ hE₀ ρ₀ θ).deriv]; exact hJ ρ₀
  intro i j hij
  dsimp only
  rw [particleRho_apply, particleRho_apply]
  exact hρ_mono (hGrid hij)

/-- Strict positivity of every inter-particle spacing $h_k(\theta) > 0$ whenever the initial grid is
strictly increasing and the characteristic Jacobian is everywhere positive at time $\theta$. -/
theorem particleSpacing_pos_of_charJacobian_pos {M : ℕ} {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρGrid : Fin (M + 1) → ℝ}
    (hGrid : StrictMono ρGrid) (k : Fin M) {θ : ℝ} (hJ : ∀ ρ₀, 0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    0 < particleSpacing ν P₀ E₀ ρGrid k θ := by
  have hsm := strictMono_particleRho_of_charJacobian_pos hP₀ hE₀ hGrid hJ
  have hlt : particleRho ν P₀ E₀ ρGrid k.castSucc θ < particleRho ν P₀ E₀ ρGrid k.succ θ :=
    hsm Fin.castSucc_lt_succ
  rw [particleRho_apply, particleRho_apply] at hlt
  rw [particleSpacing_apply]; linarith

/-- Overturning (particle-crossing) blow-up obstruction: if $P_0, E_0 \in C^1(\mathbb{R})$ with
$E_0'(\rho) \ne 1$ for all $\rho \in \mathbb{R}$ (in particular when the initial electron density
$1 - E_0'(\rho)$ is strictly positive everywhere) and two particles starting at $\rho_1 < \rho_2$
satisfy $\rho_c(\rho_2, T) \le \rho_c(\rho_1, T)$ at some $T \ge 0$, then no $C^1$ Eulerian
solution can exist on $\mathbb{R} \times [0, T]$. -/
theorem not_isC1PlasmaSolution_of_particle_crossing {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (hdE₀ : ∀ ρ, deriv E₀ ρ ≠ 1)
    {ρ₁ ρ₂ T : ℝ} (hρ : ρ₁ < ρ₂) (hT : 0 ≤ T)
    (hcross : charRho ν P₀ E₀ ρ₂ T ≤ charRho ν P₀ E₀ ρ₁ T) :
    ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 T) P E := by
  let f : ℝ → ℝ := fun r ↦ charRho ν P₀ E₀ r T
  have hf_da : ∀ r, HasDerivAt f (charJacobian ν P₀ E₀ r T) r :=
    fun r ↦ hasDerivAt_charRho_rho₀ hP₀ hE₀ r T
  obtain ⟨c, -, hc_eq⟩ := exists_deriv_eq_slope f hρ
    (fun r _ ↦ (hf_da r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hf_da r).differentiableAt.differentiableWithinAt)
  rw [(hf_da c).deriv] at hc_eq
  have hJc_le : charJacobian ν P₀ E₀ c T ≤ 0 := by
    rw [hc_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hcross]) (by linarith [hρ])
  obtain ⟨τ, hτ, hJτ⟩ := intermediate_value_Icc' hT
    (continuous_charJacobian_time hP₀ hE₀ c).continuousOn
    ⟨hJc_le, by rw [charJacobian_zero hP₀ hE₀ c]; norm_num⟩
  have hEt_ne : charETilde ν P₀ E₀ c τ ≠ 0 := fun hEt0 ↦ by
    have hrel := charETilde_sub_charJacobian (ν := ν) hP₀ hE₀ c τ
    rw [hEt0, hJτ] at hrel; exact hdE₀ c (by linarith)
  rintro ⟨P, E, hsol⟩
  exact not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀ hE₀ hτ.1 hJτ (Or.inr hEt_ne)
    ⟨P, E, hsol.mono (left_mem_Icc.2 hτ.1) (Icc_subset_Icc_right hτ.2)⟩

/-! ### Odd spatial symmetry preservation -/

private lemma char_neg_of_odd_aux {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ) (ρ₀ θ : ℝ) :
    charP ν P₀ E₀ (-ρ₀) θ = -charP ν P₀ E₀ ρ₀ θ ∧
      charE ν P₀ E₀ (-ρ₀) θ = -charE ν P₀ E₀ ρ₀ θ ∧
      charRho ν P₀ E₀ (-ρ₀) θ = -charRho ν P₀ E₀ ρ₀ θ := by
  have heq := eq_charFlow_of_hasDerivAt (ν := ν) (P₀ := P₀) (E₀ := E₀) (ρ₀ := -ρ₀)
    (P := fun t ↦ -charP ν P₀ E₀ ρ₀ t) (E := fun t ↦ -charE ν P₀ E₀ ρ₀ t)
    (ρ := fun t ↦ -charRho ν P₀ E₀ ρ₀ t)
    (by simp [hP₀ ρ₀]) (by simp [hE₀ ρ₀]) (by simp)
    (fun t ↦ (hasDerivAt_charP ν P₀ E₀ ρ₀ t).neg.congr_deriv (by ring))
    (fun t ↦ (hasDerivAt_charE ν P₀ E₀ ρ₀ t).neg.congr_deriv (relVelocity_neg _).symm)
    (fun t ↦ (hasDerivAt_charRho ν P₀ E₀ ρ₀ t).neg.congr_deriv (relVelocity_neg _).symm) θ
  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩

/-- For odd initial data $P_0, E_0$, $P_c(-\rho_0, \theta) = -P_c(\rho_0, \theta)$. -/
theorem charP_neg_of_odd {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ) (ρ₀ θ : ℝ) :
    charP ν P₀ E₀ (-ρ₀) θ = -charP ν P₀ E₀ ρ₀ θ :=
  (char_neg_of_odd_aux hP₀ hE₀ ρ₀ θ).1

/-- For odd initial data $P_0, E_0$, $E_c(-\rho_0, \theta) = -E_c(\rho_0, \theta)$. -/
theorem charE_neg_of_odd {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ) (ρ₀ θ : ℝ) :
    charE ν P₀ E₀ (-ρ₀) θ = -charE ν P₀ E₀ ρ₀ θ :=
  (char_neg_of_odd_aux hP₀ hE₀ ρ₀ θ).2.1

/-- For odd initial data $P_0, E_0$, $\rho_c(-\rho_0, \theta) = -\rho_c(\rho_0, \theta)$. -/
theorem charRho_neg_of_odd {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ) (ρ₀ θ : ℝ) :
    charRho ν P₀ E₀ (-ρ₀) θ = -charRho ν P₀ E₀ ρ₀ θ :=
  (char_neg_of_odd_aux hP₀ hE₀ ρ₀ θ).2.2

/-- For odd $C^1$ initial data $P_0, E_0$, the characteristic Jacobian is even:
$J(-\rho_0, \theta) = J(\rho_0, \theta)$. -/
theorem charJacobian_neg_of_odd {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀_c1 : ContDiff ℝ 1 P₀) (hE₀_c1 : ContDiff ℝ 1 E₀)
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ) (ρ₀ θ : ℝ) :
    charJacobian ν P₀ E₀ (-ρ₀) θ = charJacobian ν P₀ E₀ ρ₀ θ := by
  rw [congrFun (congrFun (charJacobian_def ν P₀ E₀) (-ρ₀)) θ,
    congrFun (congrFun (charJacobian_def ν P₀ E₀) ρ₀) θ, partialRho_apply, partialRho_apply]
  exact deriv_neg_of_odd (fun r ↦ charRho_neg_of_odd hP₀ hE₀ r θ)
    (hasDerivAt_charRho_rho₀ hP₀_c1 hE₀_c1 ρ₀ θ).differentiableAt

/-- Preservation of spatial parity for Eulerian $C^1$ solutions: if the initial profiles $P_0$ and
$E_0$ are odd on $\mathbb{R}$, then for any $C^1$ plasma solution $(P, E)$ on
$\mathbb{R} \times [0, T]$ ($T \ge 0$), $P(\cdot, \theta)$ and $E(\cdot, \theta)$ remain odd in
space while the electron density $N(\cdot, \theta)$ is even in space for every
$\theta \in [0, T]$. -/
theorem odd_of_isC1PlasmaSolution_Icc {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ∀ ρ, P₀ (-ρ) = -P₀ ρ) (hE₀ : ∀ ρ, E₀ (-ρ) = -E₀ ρ)
    {T : ℝ} (hT : 0 ≤ T) {P E : ℝ × ℝ → ℝ}
    (hsol : IsC1PlasmaSolution ν P₀ E₀ (Icc 0 T) P E) (ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    P (-ρ, θ) = -P (ρ, θ) ∧ E (-ρ, θ) = -E (ρ, θ) ∧
      electronDensity E (-ρ) θ = electronDensity E ρ θ := by
  obtain ⟨-, hPc1, hEc1, hinit, hder⟩ :=
    (isC1PlasmaSolution_iff ν P₀ E₀ (Icc 0 T) P E).mp hsol
  have hP₀_c1 : ContDiff ℝ 1 P₀ := contDiff_init_of_contDiffOn_Icc hT hPc1 fun r ↦ (hinit r).1
  have hE₀_c1 : ContDiff ℝ 1 E₀ := contDiff_init_of_contDiffOn_Icc hT hEc1 fun r ↦ (hinit r).2
  have hsurj : Function.Surjective (fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ) :=
    charRho_surjective_of_continuous <|
      (contDiff_charRho le_rfl ν hP₀_c1 hE₀_c1).continuous.comp
        (continuous_id.prodMk continuous_const)
  have hodd_PE : ∀ r, P (-r, θ) = -P (r, θ) ∧ E (-r, θ) = -E (r, θ) := fun r ↦ by
    obtain ⟨ρ₀, rfl⟩ := hsurj r
    have hpos := eq_char_of_isC1PlasmaSolution_Icc hT hsol ρ₀ hθ
    have hneg := eq_char_of_isC1PlasmaSolution_Icc hT hsol (-ρ₀) hθ
    rw [charRho_neg_of_odd hP₀ hE₀ ρ₀ θ, charP_neg_of_odd hP₀ hE₀ ρ₀ θ,
      charE_neg_of_odd hP₀ hE₀ ρ₀ θ] at hneg
    exact ⟨hneg.1.trans (congrArg Neg.neg hpos.1.symm),
      hneg.2.trans (congrArg Neg.neg hpos.2.symm)⟩
  refine ⟨(hodd_PE ρ).1, (hodd_PE ρ).2, ?_⟩
  rw [electronDensity_apply, electronDensity_apply, partialRho_apply, partialRho_apply]
  rw [deriv_neg_of_odd (fun r ↦ (hodd_PE r).2) (hder ρ θ hθ).2.1.differentiableAt]

/-! ### Gaussian laser-wakefield initial data -/

/-- Gaussian laser-wakefield initial electric-field profile
$E_0(\rho) = (a_* / \rho_*)^2 \rho \exp(-2 \rho^2 / \rho_*^2)$. -/
def gaussianElectricInit (aStar rhoStar ρ : ℝ) : ℝ :=
  (aStar / rhoStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / rhoStar ^ 2)

theorem gaussianElectricInit_def (aStar rhoStar : ℝ) :
    gaussianElectricInit aStar rhoStar =
      fun ρ ↦ (aStar / rhoStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / rhoStar ^ 2) := by rfl

@[simp, grind =]
theorem gaussianElectricInit_apply (aStar rhoStar ρ : ℝ) :
    gaussianElectricInit aStar rhoStar ρ =
      (aStar / rhoStar) ^ 2 * ρ * Real.exp (-2 * ρ ^ 2 / rhoStar ^ 2) := by rfl

/-- The Gaussian laser-wakefield initial profile is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_gaussianElectricInit (aStar rhoStar : ℝ) :
    ContDiff ℝ ∞ (gaussianElectricInit aStar rhoStar) := by
  have hfun : gaussianElectricInit aStar rhoStar =
      fun ρ ↦ ((aStar / rhoStar) ^ 2 * ρ) * Real.exp ((-2 / rhoStar ^ 2) * ρ ^ 2) :=
    funext fun ρ ↦ by rw [gaussianElectricInit_apply]; ring_nf
  rw [hfun]
  exact (contDiff_const.mul contDiff_id).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2)))

/-- Spatial oddness $E_0(-\rho) = -E_0(\rho)$ of the Gaussian laser-wakefield initial profile. -/
theorem gaussianElectricInit_neg (aStar rhoStar ρ : ℝ) :
    gaussianElectricInit aStar rhoStar (-ρ) = -gaussianElectricInit aStar rhoStar ρ := by
  rw [gaussianElectricInit_apply, gaussianElectricInit_apply, neg_sq]; ring

/-- Pointwise derivative of `gaussianElectricInit aStar rhoStar` when $\rho_* \ne 0$. -/
theorem hasDerivAt_gaussianElectricInit (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0) (ρ : ℝ) :
    HasDerivAt (gaussianElectricInit aStar rhoStar)
      ((aStar / rhoStar) ^ 2 * (1 - 4 * ρ ^ 2 / rhoStar ^ 2) *
        Real.exp (-2 * ρ ^ 2 / rhoStar ^ 2)) ρ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (aStar / rhoStar) ^ 2 * x) ((aStar / rhoStar) ^ 2 * 1) ρ :=
    (hasDerivAt_id ρ).const_mul ((aStar / rhoStar) ^ 2)
  have hquad : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 2 / rhoStar ^ 2) (-4 * ρ / rhoStar ^ 2) ρ := by
    have h1 := (((hasDerivAt_id ρ).pow 2).const_mul (-2 / rhoStar ^ 2)).congr_of_eventuallyEq
      (.of_forall fun x : ℝ ↦ show -2 * x ^ 2 / rhoStar ^ 2 = -2 / rhoStar ^ 2 * x ^ 2 by ring)
    exact h1.congr_deriv (by norm_num; ring)
  have hprod := (hlin.mul hquad.exp).congr_of_eventuallyEq
    (.of_forall fun x ↦ (gaussianElectricInit_apply aStar rhoStar x).symm)
  refine hprod.congr_deriv ?_
  have hne2 : rhoStar ^ 2 ≠ 0 := pow_ne_zero 2 hrho
  field_simp [hne2]; ring

/-- Explicit derivative formula for the Gaussian laser-wakefield initial electric field when
$\rho_* \ne 0$:
$E_0'(\rho) = (a_* / \rho_*)^2 (1 - 4 \rho^2 / \rho_*^2) \exp(-2 \rho^2 / \rho_*^2)$. -/
theorem deriv_gaussianElectricInit (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0) (ρ : ℝ) :
    deriv (gaussianElectricInit aStar rhoStar) ρ =
      (aStar / rhoStar) ^ 2 * (1 - 4 * ρ ^ 2 / rhoStar ^ 2) *
        Real.exp (-2 * ρ ^ 2 / rhoStar ^ 2) :=
  (hasDerivAt_gaussianElectricInit aStar hrho ρ).deriv

/-- Uniform global bound $|E_0(\rho)| \le a_*^2 / |\rho_*|$ on $\mathbb{R}$ when $\rho_* \ne 0$. -/
theorem abs_gaussianElectricInit_le (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0) (ρ : ℝ) :
    |gaussianElectricInit aStar rhoStar ρ| ≤ aStar ^ 2 / |rhoStar| := by
  let u : ℝ := 2 * ρ ^ 2 / rhoStar ^ 2
  have hs_le : |ρ| / |rhoStar| ≤ Real.exp u := by
    have hsq : (|ρ| / |rhoStar|) ^ 2 = ρ ^ 2 / rhoStar ^ 2 := by rw [div_pow, sq_abs, sq_abs]
    have ham : |ρ| / |rhoStar| ≤ 1 + u := by
      nlinarith [sq_nonneg (|ρ| / |rhoStar| - 1), hsq, show u = 2 * (ρ ^ 2 / rhoStar ^ 2) by ring]
    exact ham.trans (by linarith [Real.add_one_le_exp u])
  have hprod_le : (|ρ| / |rhoStar|) * Real.exp (-u) ≤ 1 := by
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
  rw [gaussianElectricInit_apply, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (Real.exp_pos _), show -2 * ρ ^ 2 / rhoStar ^ 2 = -u by ring]
  have hrew : (aStar / rhoStar) ^ 2 * |ρ| * Real.exp (-u) =
      (aStar ^ 2 / |rhoStar|) * ((|ρ| / |rhoStar|) * Real.exp (-u)) := by
    have habs_ne : |rhoStar| ≠ 0 := abs_ne_zero.2 hrho
    field_simp [hrho, habs_ne]; rw [sq_abs rhoStar]; ring
  rw [hrew]
  exact mul_le_of_le_one_right (by positivity) hprod_le

/-- Sharp uniform global bound $|E_0'(\rho)| \le (a_* / \rho_*)^2$ on $\mathbb{R}$ when
$\rho_* \ne 0$. -/
theorem abs_deriv_gaussianElectricInit_le (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0) (ρ : ℝ) :
    |deriv (gaussianElectricInit aStar rhoStar) ρ| ≤ (aStar / rhoStar) ^ 2 := by
  rw [deriv_gaussianElectricInit aStar hrho ρ]
  let u : ℝ := 2 * ρ ^ 2 / rhoStar ^ 2
  have hu_nn : 0 ≤ u := by positivity
  have hexp_quad : (1 + u / 2) ^ 2 ≤ Real.exp u := by
    have hsq : (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 2)]) 2
    have hexp2 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add, add_halves]
    rwa [hexp2] at hsq
  have hfac_le : |1 - 2 * u| * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u), abs_le]
    exact ⟨by nlinarith [sq_nonneg (u / 2 - 1)], by nlinarith [sq_nonneg (u / 2)]⟩
  rw [show 1 - 4 * ρ ^ 2 / rhoStar ^ 2 = 1 - 2 * u by dsimp [u]; ring,
    show -2 * ρ ^ 2 / rhoStar ^ 2 = -u by dsimp [u]; ring,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _) hfac_le

/-- The Gaussian laser-wakefield initial profile is globally bounded on $\mathbb{R}$. -/
theorem isBounded_range_gaussianElectricInit (aStar rhoStar : ℝ) :
    Bornology.IsBounded (range (gaussianElectricInit aStar rhoStar)) := by
  rw [isBounded_iff_forall_norm_le]
  by_cases hrho : rhoStar = 0
  · refine ⟨0, ?_⟩; rintro _ ⟨ρ, rfl⟩; simp [hrho]
  · refine ⟨aStar ^ 2 / |rhoStar|, ?_⟩; rintro _ ⟨ρ, rfl⟩
    rw [Real.norm_eq_abs]; exact abs_gaussianElectricInit_le aStar hrho ρ

/-- The spatial derivative of the Gaussian laser-wakefield initial profile is globally bounded on
$\mathbb{R}$. -/
theorem isBounded_range_deriv_gaussianElectricInit (aStar rhoStar : ℝ) :
    Bornology.IsBounded (range (deriv (gaussianElectricInit aStar rhoStar))) := by
  rw [isBounded_iff_forall_norm_le]
  by_cases hrho : rhoStar = 0
  · refine ⟨0, ?_⟩; rintro _ ⟨ρ, rfl⟩
    have hfun : gaussianElectricInit aStar 0 = fun _ ↦ 0 := funext fun x ↦ by simp
    simp [hrho, hfun]
  · refine ⟨(aStar / rhoStar) ^ 2, ?_⟩; rintro _ ⟨ρ, rfl⟩
    rw [Real.norm_eq_abs]; exact abs_deriv_gaussianElectricInit_le aStar hrho ρ

/-- Initial electron density at the origin for the Gaussian laser-wakefield profile when
$\rho_* \ne 0$: $N(0, 0) = 1 - (a_* / \rho_*)^2$. -/
theorem electronDensity_gaussianElectricInit_zero (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0) :
    electronDensity (fun q ↦ gaussianElectricInit aStar rhoStar q.1) 0 0 =
      1 - (aStar / rhoStar) ^ 2 := by
  rw [electronDensity_apply, partialRho_apply, deriv_gaussianElectricInit aStar hrho 0]; simp

/-- Global initial density minimum at the origin: for $\rho_* \ne 0$ and every $\rho \in
\mathbb{R}$, $1 - (a_* / \rho_*)^2 \le N(\rho, 0)$. -/
theorem le_electronDensity_gaussianElectricInit (aStar : ℝ) {rhoStar : ℝ} (hrho : rhoStar ≠ 0)
    (ρ : ℝ) :
    1 - (aStar / rhoStar) ^ 2 ≤
      electronDensity (fun q ↦ gaussianElectricInit aStar rhoStar q.1) ρ 0 := by
  rw [electronDensity_apply, partialRho_apply, deriv_gaussianElectricInit aStar hrho ρ]
  let u : ℝ := 2 * ρ ^ 2 / rhoStar ^ 2
  have hu_nn : 0 ≤ u := by positivity
  have h1 : (1 - 2 * u) * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    linarith [Real.add_one_le_exp u]
  rw [show 1 - 4 * ρ ^ 2 / rhoStar ^ 2 = 1 - 2 * u by dsimp [u]; ring,
    show -2 * ρ ^ 2 / rhoStar ^ 2 = -u by dsimp [u]; ring, mul_assoc]
  linarith [mul_le_of_le_one_right (sq_nonneg (aStar / rhoStar)) h1]

/-- Strict global minimum of the initial electron density at the origin: whenever $a_* \ne 0$,
$\rho_* \ne 0$, and $\rho \ne 0$, $1 - (a_* / \rho_*)^2 < N(\rho, 0)$. -/
theorem lt_electronDensity_gaussianElectricInit_of_ne_zero {aStar rhoStar ρ : ℝ}
    (ha : aStar ≠ 0) (hrho : rhoStar ≠ 0) (hρ : ρ ≠ 0) :
    1 - (aStar / rhoStar) ^ 2 <
      electronDensity (fun q ↦ gaussianElectricInit aStar rhoStar q.1) ρ 0 := by
  rw [electronDensity_apply, partialRho_apply, deriv_gaussianElectricInit aStar hrho ρ]
  let u : ℝ := 2 * ρ ^ 2 / rhoStar ^ 2
  have hu_pos : 0 < u := div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hρ))
    (sq_pos_of_ne_zero hrho)
  have h1 : (1 - 2 * u) * Real.exp (-u) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos u)]
    linarith [Real.add_one_le_exp u]
  have hcoef_pos : 0 < (aStar / rhoStar) ^ 2 := sq_pos_of_ne_zero (div_ne_zero ha hrho)
  rw [show 1 - 4 * ρ ^ 2 / rhoStar ^ 2 = 1 - 2 * u by dsimp [u]; ring,
    show -2 * ρ ^ 2 / rhoStar ^ 2 = -u by dsimp [u]; ring, mul_assoc]
  linarith [mul_lt_of_lt_one_right hcoef_pos h1]

/-- For $|a_*| < |\rho_*|$, the initial electron density of the Gaussian laser-wakefield profile is
uniformly bounded below by $1 - (a_* / \rho_*)^2 > 0$, so its equilibrium Lagrangian coordinate map
`lagrangianCoord (gaussianElectricInit aStar rhoStar)` is strictly increasing and bijective on
$\mathbb{R}$. -/
theorem bijective_lagrangianCoord_gaussianElectricInit {aStar rhoStar : ℝ}
    (h : |aStar| < |rhoStar|) :
    StrictMono (lagrangianCoord (gaussianElectricInit aStar rhoStar)) ∧
      Function.Bijective (lagrangianCoord (gaussianElectricInit aStar rhoStar)) := by
  have hrho_pos : 0 < |rhoStar| := lt_of_le_of_lt (abs_nonneg aStar) h
  have hrho : rhoStar ≠ 0 := abs_ne_zero.mp hrho_pos.ne'
  have hratio_lt : (aStar / rhoStar) ^ 2 < 1 := by
    rw [div_pow, ← sq_abs aStar, ← sq_abs rhoStar, div_lt_one (sq_pos_of_pos hrho_pos)]
    exact pow_lt_pow_left₀ h (abs_nonneg aStar) two_ne_zero
  refine bijective_lagrangianCoord
    ((contDiff_gaussianElectricInit aStar rhoStar).differentiable (by simp))
    ⟨1 - (aStar / rhoStar) ^ 2, by linarith, fun ρ ↦ ?_⟩
  have hle := le_electronDensity_gaussianElectricInit aStar hrho ρ
  rw [electronDensity_apply, partialRho_apply] at hle
  exact hle

/-- Decay of the initial electron density to the unit ion-background equilibrium as $|\rho| \to
\infty$ (along `Filter.cocompact ℝ`) when $\rho_* \ne 0$. -/
theorem tendsto_electronDensity_gaussianElectricInit_cocompact (aStar : ℝ) {rhoStar : ℝ}
    (hrho : rhoStar ≠ 0) :
    Tendsto (fun ρ ↦ electronDensity (fun q ↦ gaussianElectricInit aStar rhoStar q.1) ρ 0)
      (cocompact ℝ) (𝓝 1) := by
  suffices h0 : Tendsto (fun ρ ↦ deriv (gaussianElectricInit aStar rhoStar) ρ)
      (cocompact ℝ) (𝓝 0) by
    have hsub : Tendsto (fun ρ ↦ 1 - deriv (gaussianElectricInit aStar rhoStar) ρ)
        (cocompact ℝ) (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    exact hsub.congr fun ρ ↦ by rw [electronDensity_apply, partialRho_apply]
  have hbound : ∀ ρ : ℝ, |deriv (gaussianElectricInit aStar rhoStar) ρ| ≤
      6 * (aStar / rhoStar) ^ 2 / (1 + 2 * ρ ^ 2 / rhoStar ^ 2) := fun ρ ↦ by
    rw [deriv_gaussianElectricInit aStar hrho ρ]
    let u : ℝ := 2 * ρ ^ 2 / rhoStar ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hexp_cube : (1 + u / 3) ^ 3 ≤ Real.exp u := by
      have hc : (1 + u / 3) ^ 3 ≤ Real.exp (u / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u / 3)]) 3
      have hexp3 : Real.exp (u / 3) ^ 3 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
      rwa [hexp3] at hc
    have hfac : |1 - 2 * u| * Real.exp (-u) ≤ 6 / (1 + u) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      have habs_le : |1 - 2 * u| ≤ 1 + 2 * u := abs_le.2 ⟨by linarith, by linarith⟩
      calc |1 - 2 * u| * (1 + u) ≤ (1 + 2 * u) * (1 + u) := by gcongr
        _ ≤ 6 * (1 + u / 3) ^ 3 := by nlinarith [sq_nonneg u, pow_nonneg hu_nn 3]
        _ ≤ 6 * Real.exp u := by gcongr
    rw [show 1 - 4 * ρ ^ 2 / rhoStar ^ 2 = 1 - 2 * u by dsimp [u]; ring,
      show -2 * ρ ^ 2 / rhoStar ^ 2 = -u by dsimp [u]; ring,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hfac (sq_nonneg _)).trans_eq (by dsimp [u]; ring)
  have hsq_top : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) (cocompact ℝ) atTop := by
    simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using
      (tendsto_pow_atTop (n := 2) two_ne_zero).comp
        (tendsto_norm_cocompact_atTop (E := ℝ))
  have hden_top : Tendsto (fun ρ : ℝ ↦ 1 + 2 * ρ ^ 2 / rhoStar ^ 2) (cocompact ℝ) atTop := by
    have hmul : Tendsto (fun ρ : ℝ ↦ (2 / rhoStar ^ 2) * ρ ^ 2) (cocompact ℝ) atTop :=
      Tendsto.const_mul_atTop (div_pos (by norm_num) (sq_pos_of_ne_zero hrho)) hsq_top
    exact (tendsto_atTop_add_const_left (cocompact ℝ) (1 : ℝ) hmul).congr fun ρ ↦ by ring
  have hmaj_zero : Tendsto
      (fun ρ : ℝ ↦ 6 * (aStar / rhoStar) ^ 2 / (1 + 2 * ρ ^ 2 / rhoStar ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := 6 * (aStar / rhoStar) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp hden_top)
  exact squeeze_zero_norm (fun ρ ↦ by simpa [Real.norm_eq_abs] using hbound ρ) hmaj_zero

/-- For nonzero amplitude $a_* \ne 0$ and scale $\rho_* \ne 0$, the Gaussian laser-wakefield
initial data $(0, E_0)$ is not a simple wave for any collision rate $\nu \in \mathbb{R}$. -/
theorem not_isSimpleWaveData_gaussianElectricInit {aStar rhoStar : ℝ}
    (ha : aStar ≠ 0) (hrho : rhoStar ≠ 0) (ν : ℝ) :
    ¬ IsSimpleWaveData ν 0 (gaussianElectricInit aStar rhoStar) := by
  intro hsw
  obtain ⟨w, -, hw_eq, -⟩ := (isSimpleWaveData_iff ν 0 (gaussianElectricInit aStar rhoStar)).mp hsw
  have h0 : w 0 = 0 := by simpa using (hw_eq 0).symm
  have hpt : gaussianElectricInit aStar rhoStar rhoStar = 0 := by simpa [h0] using hw_eq rhoStar
  rw [gaussianElectricInit_apply] at hpt
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (div_ne_zero ha hrho)) hrho) (Real.exp_pos _).ne'
    hpt

/-! ### Physical electron-ion collision-frequency formulas -/

/-- Dimensionless electron-electron coupling parameter $\eta = e^2 N_{0e}^{1/3} / T_e$, the ratio
of characteristic electrostatic interaction energy to electron thermal energy. -/
def plasmaCouplingEta (eCharge n0e tE : ℝ) : ℝ := eCharge ^ 2 * n0e ^ (1 / 3 : ℝ) / tE
theorem plasmaCouplingEta_def :
    plasmaCouplingEta = fun eCharge n0e tE ↦ eCharge ^ 2 * n0e ^ (1 / 3 : ℝ) / tE := by rfl
@[simp, grind =] theorem plasmaCouplingEta_apply (eCharge n0e tE : ℝ) :
    plasmaCouplingEta eCharge n0e tE = eCharge ^ 2 * n0e ^ (1 / 3 : ℝ) / tE := by rfl

/-- Dimensionless electron-ion collision frequency
$\nu = Z (\sqrt{8} / 3) \eta^{3/2} \ln \Lambda$ in a fully ionized plasma. -/
def collisionalFreqFormula (zIon eta coulombLog : ℝ) : ℝ :=
  zIon * (√8 / 3) * eta ^ (3 / 2 : ℝ) * coulombLog
theorem collisionalFreqFormula_def : collisionalFreqFormula =
    fun zIon eta coulombLog ↦ zIon * (√8 / 3) * eta ^ (3 / 2 : ℝ) * coulombLog := by rfl
@[simp, grind =] theorem collisionalFreqFormula_apply (zIon eta coulombLog : ℝ) :
    collisionalFreqFormula zIon eta coulombLog =
      zIon * (√8 / 3) * eta ^ (3 / 2 : ℝ) * coulombLog := by rfl

/-- Strict positivity $0 < \eta$ of the coupling parameter for nonzero charge $e \ne 0$, positive
electron density $N_{0e} > 0$, and positive electron temperature $T_e > 0$. -/
theorem plasmaCouplingEta_pos {eCharge n0e tE : ℝ} (he : eCharge ≠ 0) (hn : 0 < n0e)
    (ht : 0 < tE) : 0 < plasmaCouplingEta eCharge n0e tE := by
  rw [plasmaCouplingEta_apply]
  exact div_pos (mul_pos (sq_pos_of_ne_zero he) (Real.rpow_pos_of_pos hn _)) ht

/-- Strict positivity $0 < \nu$ of the dimensionless electron-ion collision frequency for positive
ion charge number $Z > 0$, coupling parameter $\eta > 0$, and Coulomb logarithm $\ln \Lambda > 0$.
-/
theorem collisionalFreqFormula_pos {zIon eta coulombLog : ℝ} (hz : 0 < zIon) (heta : 0 < eta)
    (hlog : 0 < coulombLog) : 0 < collisionalFreqFormula zIon eta coulombLog := by
  rw [collisionalFreqFormula_apply]
  have hc : 0 < √8 / 3 := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  exact mul_pos (mul_pos (mul_pos hz hc) (Real.rpow_pos_of_pos heta _)) hlog

/-- Strict decrease of the dimensionless electron-ion collision frequency with increasing electron
temperature $0 < T_{e,1} < T_{e,2}$ at fixed nonzero charge, density, ion charge number, and
Coulomb logarithm. -/
theorem collisionalFreqFormula_lt_of_tE_lt {eCharge n0e zIon coulombLog tE₁ tE₂ : ℝ}
    (he : eCharge ≠ 0) (hn : 0 < n0e) (hz : 0 < zIon) (hlog : 0 < coulombLog)
    (ht₁ : 0 < tE₁) (ht : tE₁ < tE₂) :
    collisionalFreqFormula zIon (plasmaCouplingEta eCharge n0e tE₂) coulombLog <
      collisionalFreqFormula zIon (plasmaCouplingEta eCharge n0e tE₁) coulombLog := by
  have heta₂_pos : 0 < plasmaCouplingEta eCharge n0e tE₂ :=
    plasmaCouplingEta_pos he hn (ht₁.trans ht)
  have heta_lt : plasmaCouplingEta eCharge n0e tE₂ < plasmaCouplingEta eCharge n0e tE₁ := by
    rw [plasmaCouplingEta_apply, plasmaCouplingEta_apply]
    exact div_lt_div_of_pos_left
      (mul_pos (sq_pos_of_ne_zero he) (Real.rpow_pos_of_pos hn _)) ht₁ ht
  have hrpow_lt := Real.rpow_lt_rpow heta₂_pos.le heta_lt (by norm_num : (0 : ℝ) < 3 / 2)
  have hpre_pos : 0 < zIon * (√8 / 3) :=
    mul_pos hz (div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num))
  rw [collisionalFreqFormula_apply, collisionalFreqFormula_apply]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrpow_lt hpre_pos) hlog

end Papers.arxiv_2103_11685

end

end
