module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098 (v2), https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14098.ForwardModel

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Born Perturbation Theory, Fréchet Kernels, and Gauss–Newton Hessian for Ultrasound Tomography

Formalization of Sections 4.1, 4.2, and the Appendix of Ashkan Javaherian and Ben Cox, *Ray-based
inversion accounting for scattering for biomedical ultrasound tomography* (`arXiv:2105.14098v2`,
`RayToWave_v3.tex`).

## Main declarations

* **Section 4.1**: `scatteringPotential`, `hasDerivAt_complexWavenumber_sq`,
  `lossyHelmholtzOp_perturbed_sub`, `lossyHelmholtzOp_bornPerturbation_eq`,
  `lossyHelmholtzOp_sub_losslessHelmholtzOp`, `spatialPlaneWave_losslessBornPDE_false`,
  `exists_spatialPlaneWave_losslessBornPDE_false`, `hasDerivAt_pressure_comp_dispersion`,
  `wavenumberFrechetKernel`, `bornWavenumberPerturbation`,
  `bornWavenumberPerturbation_eq_integral_kernel`, `delta_bornWavenumberKernel_apply`,
  `szaboSoundSpeedPotential`, `szaboSoundSpeedPotential_eq_mul_scatteringPotential`,
  `hasDerivAt_szaboComplexWavenumber_sq`, `soundSpeedFrechetKernel`,
  `soundSpeedFrechetKernel_eq_chainRule`, `bornSoundSpeedPerturbation`.
* **Section 4.2 & Appendix**: `hasFDerivAt_discreteMisfitObjective`,
  `fderiv_discreteMisfitObjective_apply`, `hasFDerivAt_misfitObjective`, `misfitGradientField`,
  `discreteMisfitGradientField`, `misfitGradientField_eq_forward_backward`,
  `misfitGradientField_of_reciprocity`, `gaussNewtonHessianAction`,
  `discreteGaussNewtonHessianAction`, `gaussNewtonHessianKernel`, `gaussNewtonHessianKernel_symm`,
  `discreteGaussNewton_quadraticForm_eq`, `discreteGaussNewton_quadraticForm_nonneg`,
  `gaussNewton_quadraticForm_eq`, `gaussNewton_quadraticForm_nonneg`,
  `szaboSoundSpeedPotentialDeriv`, `hasDerivAt_szaboSoundSpeedPotential`,
  `szaboSoundSpeedPotentialDeriv_ne_zero`, `doubleScatteringGreensDeriv`,
  `doubleScatteringFrechetKernel`, `doubleScatteringFrechetKernel_symm`,
  `delta_localPotentialDeriv_apply`, `secondOrderFrechetAction`,
  `hasDerivAt_greensPair_eq_doubleScattering`,
  `hasDerivAt_soundSpeedFrechetKernel_eq_secondOrderFrechetAction`,
  `hessianFirstTermAction`, `discreteHessianFirstTermAction`,
  `exactHessianAction`, `discreteExactHessianAction`,
  `hessianFirstTermAction_zero_residual`, `discreteHessianFirstTermAction_zero_residual`,
  `abs_hessianFirstTermAction_le`, `hasDerivAt_discreteMisfitGradientField_eq_exactHessianAction`,
  `hasFDerivAt_discreteMisfitGradient`, `exists_offRay_perturbation_bornGaussNewton_pos`.

## Source correspondence

* Section 4.1 (lines 433–486): line 438 (`hasDerivAt_pressure_comp_dispersion`), lines 441–448
  (`scatteringPotential`, `lossyHelmholtzOp_perturbed_sub`, `lossyHelmholtzOp_bornPerturbation_eq`,
  `spatialPlaneWave_losslessBornPDE_false`), ``,
  ``, ``.
* Sections 4.0, 4.2 & Appendix (lines 424–431, 488–503, 1272–1326):
  ``, ``, ``,
  ``, ``, ``.

## Formalization notes

* **Lossless-LHS Born PDE (`RayToWave_v3.tex`, line 447)**: Line 447 prints
  `(k² + ∇²) δp = -p Υ δk δ(x - x')`, omitting `(-α² + 2 i α k) δp` on the LHS while lines
  452–456 invert using the lossy Green's function of `((k + i α)² + ∇²)`. See
  `lossyHelmholtzOp_sub_losslessHelmholtzOp`, `spatialPlaneWave_losslessBornPDE_false`, and
  `lossyHelmholtzOp_bornPerturbation_eq`.
* Domain and regularity guards (`c ≠ 0`, `ContDiffAt ℝ 2`, `Integrable`, dominated `HasFDerivAt`)
  are stated explicitly wherever required. -/

public section

namespace Papers.arxiv_2105_14098

open ContinuousLinearMap Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Real RealInnerProductSpace SchwartzMap Topology

/-! ### Section 1: Complex Scattering Potential, Lossy Born PDE, and Erratum 2 Disproof -/

/-- Complex wavenumber scattering potential `Υ(k, α) = 2 (k + i α)`. -/
def scatteringPotential (k α : ℝ) : ℂ := 2 * ((k : ℂ) + Complex.I * (α : ℂ))
lemma scatteringPotential_def (k α : ℝ) :
    scatteringPotential k α = 2 * ((k : ℂ) + Complex.I * (α : ℂ)) := by rfl
@[simp, grind =] theorem re_scatteringPotential (k α : ℝ) :
    (scatteringPotential k α).re = 2 * k := by simp [scatteringPotential_def]
@[simp, grind =] theorem im_scatteringPotential (k α : ℝ) :
    (scatteringPotential k α).im = 2 * α := by simp [scatteringPotential_def]

/-- Non-vanishing of `scatteringPotential k α` whenever `k ≠ 0` or `α ≠ 0`. -/
theorem scatteringPotential_ne_zero {k α : ℝ} (h : k ≠ 0 ∨ α ≠ 0) :
    scatteringPotential k α ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
  rw [re_scatteringPotential, Complex.zero_re] at hre
  rw [im_scatteringPotential, Complex.zero_im] at him
  rcases h with hk | hα <;> [exact hk (by linarith); exact hα (by linarith)]

/-- Derivative `∂((k' + i α)²) / ∂k' = scatteringPotential k α` with respect to real wavenumber. -/
theorem hasDerivAt_complexWavenumber_sq (k α : ℝ) :
    HasDerivAt (fun k' : ℝ ↦ ((k' : ℂ) + Complex.I * (α : ℂ)) ^ 2)
      (scatteringPotential k α) k := by
  have hd : HasDerivAt (fun k' : ℝ ↦ (k' : ℂ) + Complex.I * (α : ℂ)) 1 k := by
    simpa using ((hasDerivAt_id' k).ofReal_comp).add_const (Complex.I * (α : ℂ))
  exact (hd.pow 2).congr_deriv (by rw [scatteringPotential_def]; ring)

section BornPDE

variable {d : ℕ}

/-- **Exact Perturbed Lossy Helmholtz Decomposition** into linear lossy Helmholtz on `δp`,
Born scattering term `Υ(k, α) δk p`, and remainder `(δk)² p + (Υ δk + (δk)²) δp`. -/
theorem lossyHelmholtzOp_perturbed_sub (k δk α : EuclideanSpace ℝ (Fin d) → ℝ)
    {p δp : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hδp : ContDiffAt ℝ 2 δp x) :
    lossyHelmholtzOp (fun y ↦ ((k y + δk y : ℝ) : ℂ) + Complex.I * (α y : ℂ)) (p + δp) x -
        lossyHelmholtzOp (fun y ↦ (k y : ℂ) + Complex.I * (α y : ℂ)) p x =
      lossyHelmholtzOp (fun y ↦ (k y : ℂ) + Complex.I * (α y : ℂ)) δp x +
        scatteringPotential (k x) (α x) * (δk x : ℂ) * p x + ((δk x : ℂ) ^ 2 * p x +
          (scatteringPotential (k x) (α x) * (δk x : ℂ) + (δk x : ℂ) ^ 2) * δp x) := by
  rw [lossyHelmholtzOp_def, lossyHelmholtzOp_def, lossyHelmholtzOp_def, hp.laplacian_add hδp,
    scatteringPotential_def, Pi.add_apply]; push_cast; ring

/-- **Repaired First-Order Lossy Born Perturbation PDE**: differentiating the lossy Helmholtz PDE
`(((k + ε δk) + i α)² + Δ) p_ε = -s` at `ε = 0` yields `((k + i α)² + Δ) δp = -p_ε(0) Υ δk`. -/
theorem lossyHelmholtzOp_bornPerturbation_eq (k δk α : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : EuclideanSpace ℝ (Fin d) → ℂ) {p_ε : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {δp : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hpde : ∀ᶠ ε in 𝓝 (0 : ℝ),
      lossyHelmholtzOp (fun y ↦ ((k y + ε * δk y : ℝ) : ℂ) + Complex.I * (α y : ℂ)) (p_ε ε) x =
        -s x)
    (hp : HasDerivAt (fun ε ↦ p_ε ε x) (δp x) 0)
    (hΔ : HasDerivAt (fun ε ↦ Δ (p_ε ε) x) (Δ δp x) 0) :
    lossyHelmholtzOp (fun y ↦ (k y : ℂ) + Complex.I * (α y : ℂ)) δp x =
      -p_ε 0 x * scatteringPotential (k x) (α x) * (δk x : ℂ) := by
  have hk_lin : HasDerivAt (fun ε : ℝ ↦ k x + ε * δk x) (δk x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (δk x)).const_add (k x)
  have h0 : k x + (0 : ℝ) * δk x = k x := by ring
  have hk_sq : HasDerivAt (fun ε : ℝ ↦ (((k x + ε * δk x : ℝ) : ℂ) + Complex.I * (α x : ℂ)) ^ 2)
      (scatteringPotential (k x) (α x) * (δk x : ℂ)) 0 :=
    (((h0 ▸ hasDerivAt_complexWavenumber_sq (k x) (α x)).scomp (0 : ℝ) hk_lin).congr_deriv
      (by rw [h0, Complex.real_smul, mul_comm])).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hlhs : HasDerivAt (fun ε : ℝ ↦ lossyHelmholtzOp
        (fun y ↦ ((k y + ε * δk y : ℝ) : ℂ) + Complex.I * (α y : ℂ)) (p_ε ε) x)
      ((scatteringPotential (k x) (α x) * (δk x : ℂ)) * p_ε 0 x +
        (((k x : ℂ) + Complex.I * (α x : ℂ)) ^ 2 * δp x + Δ δp x)) 0 := by
    have hmul := hk_sq.mul hp; simp only [zero_mul, add_zero] at hmul
    exact ((hmul.add hΔ).congr_of_eventuallyEq
      (.of_forall fun _ ↦ lossyHelmholtzOp_def _ _ _)).congr_deriv (by ring)
  have heq := hlhs.unique ((hasDerivAt_const (0 : ℝ) (-s x)).congr_of_eventuallyEq hpde)
  rw [lossyHelmholtzOp_def]; linear_combination heq

/-- Exact operator discrepancy `(-α(x)² + 2 i α(x) k(x)) δp(x)` between lossy and lossless
Helmholtz operators. -/
theorem lossyHelmholtzOp_sub_losslessHelmholtzOp (k α : EuclideanSpace ℝ (Fin d) → ℝ)
    (δp : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    lossyHelmholtzOp (fun y ↦ (k y : ℂ) + Complex.I * (α y : ℂ)) δp x -
        lossyHelmholtzOp (fun y ↦ (k y : ℂ)) δp x =
      ((-(α x ^ 2) : ℝ) + 2 * Complex.I * (α x : ℂ) * (k x : ℂ)) * δp x := by
  rw [lossyHelmholtzOp_def, lossyHelmholtzOp_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma spatialPlaneWave_smul_unit {k : ℝ} (hk : 0 < k) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (α₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialPlaneWave (k • u) α₀ x =
      Complex.exp (Complex.I * ((k : ℂ) + Complex.I * (α₀ : ℂ)) * (⟪u, x⟫_ℝ : ℂ)) := by
  have hnorm : ‖k • u‖ = k := by rw [norm_smul, Real.norm_of_nonneg hk.le, hu, mul_one]
  rw [spatialPlaneWave_eq_exp_attenuation_mul_phase, show ‖k • u‖⁻¹ • (k • u) = u by
    rw [hnorm, inv_smul_smul₀ hk.ne'], real_inner_smul_left, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Lossless-LHS Born PDE Disproof via Attenuated Plane Waves**: for `0 < k₀`, `α₀ ≠ 0`,
`δk₀ ≠ 0`, and `‖u‖ = 1`, `p_ε ε = spatialPlaneWave ((k₀ + ε * δk₀) • u) α₀` and
`δp x = i δk₀ ⟪u, x⟫ p₀(x)` solve the lossy Helmholtz family and lossy Born PDE everywhere while
refuting `(k₀² + Δ) δp(u) = -p₀(u) Υ δk₀`. -/
theorem spatialPlaneWave_losslessBornPDE_false {k₀ α₀ δk₀ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : α₀ ≠ 0) (hδk₀ : δk₀ ≠ 0) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    let p_ε : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun ε ↦ spatialPlaneWave ((k₀ + ε * δk₀) • u) α₀
    let δp : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x ↦ Complex.I * (δk₀ : ℂ) * (⟪u, x⟫_ℝ : ℂ) * spatialPlaneWave (k₀ • u) α₀ x
    (∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < k₀ + ε * δk₀ →
      lossyHelmholtzOp (fun _ ↦ ((k₀ + ε * δk₀ : ℝ) : ℂ) + Complex.I * (α₀ : ℂ)) (p_ε ε) x = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), HasDerivAt (fun ε ↦ p_ε ε x) (δp x) 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ) + Complex.I * (α₀ : ℂ)) δp x =
        -p_ε 0 x * scatteringPotential k₀ α₀ * (δk₀ : ℂ)) ∧
    lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ)) δp u ≠
      -p_ε 0 u * scatteringPotential k₀ α₀ * (δk₀ : ℂ) := by
  intro p_ε δp
  have hp0_eq : p_ε 0 = spatialPlaneWave (k₀ • u) α₀ := by dsimp [p_ε]; rw [zero_mul, add_zero]
  have hpart1 : ∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < k₀ + ε * δk₀ →
      lossyHelmholtzOp (fun _ ↦ ((k₀ + ε * δk₀ : ℝ) : ℂ) + Complex.I * (α₀ : ℂ)) (p_ε ε) x = 0 := by
    intro ε x hpos
    have hnorm : ‖(k₀ + ε * δk₀) • u‖ = k₀ + ε * δk₀ := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hu, mul_one]
    have hne : (k₀ + ε * δk₀) • u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
    simpa [p_ε, hnorm] using lossyHelmholtzOp_spatialPlaneWave_eq_zero hne α₀ x
  have hpart2 : ∀ x : EuclideanSpace ℝ (Fin d), HasDerivAt (fun ε ↦ p_ε ε x) (δp x) 0 := fun x ↦ by
    have hcont : Continuous (fun ε : ℝ ↦ k₀ + ε * δk₀) := by fun_prop
    have hev_eq : (fun ε : ℝ ↦ p_ε ε x) =ᶠ[𝓝 0] (Complex.exp ∘ fun ε : ℝ ↦
        Complex.I * (((k₀ + ε * δk₀ : ℝ) : ℂ) + Complex.I * (α₀ : ℂ)) * (⟪u, x⟫_ℝ : ℂ)) :=
      (hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hk₀))).mono fun _ hpos ↦
        spatialPlaneWave_smul_unit hpos hu α₀ x
    have hd1 : HasDerivAt (fun ε : ℝ ↦ (k₀ : ℂ) + (ε : ℂ) * (δk₀ : ℂ) + Complex.I * (α₀ : ℂ))
        (δk₀ : ℂ) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (δk₀ : ℂ)).const_add
        (k₀ : ℂ)).add_const (Complex.I * (α₀ : ℂ))
    have hlin : HasDerivAt
        (fun ε : ℝ ↦ Complex.I * (((k₀ + ε * δk₀ : ℝ) : ℂ) + Complex.I * (α₀ : ℂ)) * (⟪u, x⟫_ℝ : ℂ))
        (Complex.I * (δk₀ : ℂ) * (⟪u, x⟫_ℝ : ℂ)) 0 :=
      (((hd1.const_mul Complex.I).mul_const (⟪u, x⟫_ℝ : ℂ)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ by dsimp only; push_cast; rfl)).congr_deriv (by ring)
    refine (((Complex.hasDerivAt_exp _).scomp (0 : ℝ) hlin).congr_of_eventuallyEq
      hev_eq).congr_deriv ?_
    simp only [zero_mul, add_zero, smul_eq_mul]; rw [← spatialPlaneWave_smul_unit hk₀ hu α₀ x]
  have hpart3 : ∀ x : EuclideanSpace ℝ (Fin d),
      lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ) + Complex.I * (α₀ : ℂ)) δp x =
        -p_ε 0 x * scatteringPotential k₀ α₀ * (δk₀ : ℂ) := fun x ↦ by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := innerSL ℝ u
    let g := spatialPlaneWave (k₀ • u) α₀
    let L := (Complex.I * ((k₀ : ℂ) + Complex.I * (α₀ : ℂ))) •
      (Complex.ofRealCLM.comp (innerSL ℝ u))
    have hg_L : ∀ y, g y = Complex.exp (L y) := fun y ↦ by
      dsimp [g]; rw [spatialPlaneWave_smul_unit hk₀ hu]; simp [L, smul_eq_mul]
    have hf_c2 : ContDiffAt ℝ 2 f x := (innerSL ℝ u).contDiff.contDiffAt
    have hg_c2 : ContDiffAt ℝ 2 g x := by rw [funext hg_L]; exact L.contDiff.contDiffAt.cexp
    have hgrad_f : ∇ f x = u := (hasGradientAt_iff_hasFDerivAt.mpr
      ((innerSL ℝ u).hasFDerivAt.congr_fderiv (by ext v; simp [toDual_apply_apply]))).gradient
    have hlap_f : Δ f x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ f = fun _ ↦ innerSL ℝ u from
        funext fun _ ↦ (innerSL ℝ u).fderiv, fderiv_const_apply, map_zero]
    have hlap_g : Δ g x = -((k₀ : ℂ) + Complex.I * (α₀ : ℂ)) ^ 2 * g x := by
      have h0 := hpart1 0 x (by simpa using hk₀)
      simp only [zero_mul, add_zero, hp0_eq, lossyHelmholtzOp_def] at h0; linear_combination h0
    have hexp : HasFDerivAt Complex.exp (Complex.exp (L x) • ContinuousLinearMap.id ℝ ℂ) (L x) :=
      ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).congr_fderiv
        (by ext z; simp [mul_comm])
    have hfd_g : HasFDerivAt g (Complex.exp (L x) • L) x :=
      ((hexp.comp x L.hasFDerivAt).congr_of_eventuallyEq (.of_forall hg_L)).congr_fderiv
        (by ext v; simp)
    have hfderiv_g : fderiv ℝ g x (∇ f x) =
        Complex.I * ((k₀ : ℂ) + Complex.I * (α₀ : ℂ)) * g x := by
      rw [hfd_g.fderiv, hgrad_f, ← hg_L x]
      simp only [L, smul_apply, comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hu, one_pow, Complex.ofReal_one, smul_eq_mul, mul_one]; ring
    have hδp_eq : δp = (Complex.I * (δk₀ : ℂ)) • (f • g) := by
      ext y; change _ = (Complex.I * (δk₀ : ℂ)) * ((f y : ℂ) * g y)
      simp only [δp, f, g, innerSL_apply_apply]; ring
    have hδp_x : ((Complex.I * (δk₀ : ℂ)) • (f • g)) x =
        (Complex.I * (δk₀ : ℂ)) * ((⟪u, x⟫_ℝ : ℂ) * g x) := by
      simp [Pi.smul_apply, f, Complex.real_smul]
    have hlap_smul : Δ (f • g) x = f x • Δ g x + (2 : ℝ) • fderiv ℝ g x (∇ f x) + Δ f x • g x :=
      hf_c2.laplacian_fun_smul hg_c2
    rw [lossyHelmholtzOp_def, hδp_eq, hδp_x,
      InnerProductSpace.laplacian_smul (Complex.I * (δk₀ : ℂ)) (hf_c2.smul hg_c2),
      hlap_smul, hlap_g, hfderiv_g, hlap_f, hp0_eq, scatteringPotential_def]
    simp only [f, g, innerSL_apply_apply, zero_smul, add_zero, Complex.real_smul,
      Complex.ofReal_ofNat, smul_eq_mul]
    ring_nf; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
    ring
  refine ⟨hpart1, hpart2, hpart3, fun hfalse ↦ ?_⟩
  have hdiff := lossyHelmholtzOp_sub_losslessHelmholtzOp (fun _ ↦ k₀) (fun _ ↦ α₀) δp u
  rw [hpart3 u, hfalse, sub_self] at hdiff
  have hcoef_ne : ((-(α₀ ^ 2) : ℝ) : ℂ) + 2 * Complex.I * (α₀ : ℂ) * (k₀ : ℂ) ≠ 0 := fun hc0 ↦ by
    have hre := congrArg Complex.re hc0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re] at hre
    nlinarith [sq_pos_of_ne_zero hα₀]
  have hδp_ne : δp u ≠ 0 := by
    dsimp [δp]; rw [real_inner_self_eq_norm_sq, hu, one_pow, Complex.ofReal_one, mul_one,
      spatialPlaneWave_def]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδk₀))
      (Complex.exp_ne_zero _)
  exact mul_ne_zero hcoef_ne hδp_ne hdiff.symm

/-- Non-vacuity witness for `spatialPlaneWave_losslessBornPDE_false` on `ℝ^d` (`[NeZero d]`). -/
theorem exists_spatialPlaneWave_losslessBornPDE_false [NeZero d] {k₀ α₀ δk₀ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : α₀ ≠ 0) (hδk₀ : δk₀ ≠ 0) : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      lossyHelmholtzOp (fun _ ↦ (k₀ : ℂ))
        (fun x ↦ Complex.I * (δk₀ : ℂ) * (⟪u, x⟫_ℝ : ℂ) * spatialPlaneWave (k₀ • u) α₀ x) u ≠
      -spatialPlaneWave (k₀ • u) α₀ u * scatteringPotential k₀ α₀ * (δk₀ : ℂ) := by
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have h := (spatialPlaneWave_losslessBornPDE_false hk₀ hα₀ hδk₀ hu).2.2.2
  dsimp only at h; rw [zero_mul, add_zero] at h; exact ⟨u, hu, h⟩

end BornPDE

/-! ### Section 2: Dispersion Chain Rule, Born Integral Perturbation, and Szabo Fréchet Kernel -/

/-- **Dispersion Chain Rule**: composing `HasDerivAt P dP_dk (ζ ω c α)` with
`HasDerivAt (fun c' ↦ ζ ω c' α) dk_dc c` gives derivative `dP_dk * dk_dc` at `c`. -/
theorem hasDerivAt_pressure_comp_dispersion {P : ℝ → ℂ} {dP_dk : ℂ} {ζ : ℝ → ℝ → ℝ → ℝ}
    {ω c α dk_dc : ℝ} (hP : HasDerivAt P dP_dk (ζ ω c α))
    (hk : HasDerivAt (fun c' ↦ ζ ω c' α) dk_dc c) :
    HasDerivAt (fun c' ↦ P (ζ ω c' α)) (dP_dk * (dk_dc : ℂ)) c :=
  (hP.scomp c hk).congr_deriv (by rw [Complex.real_smul, mul_comm])

/-- Complex Szabo sound-speed scattering potential `Υ_c(c, α, y, ω)`. -/
noncomputable def szaboSoundSpeedPotential (c α y ω : ℝ) : ℂ := (-2 * (ω : ℂ) / (c : ℂ) ^ 2) *
  ((ω / c : ℂ) + (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I))
lemma szaboSoundSpeedPotential_def (c α y ω : ℝ) : szaboSoundSpeedPotential c α y ω =
    (-2 * (ω : ℂ) / (c : ℂ) ^ 2) *
      ((ω / c : ℂ) + (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)) := by rfl
@[simp, grind =] theorem szaboSoundSpeedPotential_zero_absorption (c y ω : ℝ) :
    szaboSoundSpeedPotential c 0 y ω = -2 * (ω : ℂ) ^ 2 / (c : ℂ) ^ 3 := by
  rw [szaboSoundSpeedPotential_def]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; ring

/-- Factorization `Υ_c(c, α, y, ω) = (-ω / c²) Υ(k_Szabo(c, α, y, ω), α)`. -/
theorem szaboSoundSpeedPotential_eq_mul_scatteringPotential (c α y ω : ℝ) :
    szaboSoundSpeedPotential c α y ω =
      ((-ω / c ^ 2 : ℝ) : ℂ) * scatteringPotential (szaboRealWavenumber c α y ω) α := by
  rw [szaboSoundSpeedPotential_def, scatteringPotential_def, szaboRealWavenumber_def]
  push_cast; ring

/-- Sound-speed derivative `∂(k̃_Szabo(c', α, y, ω)²) / ∂c' = szaboSoundSpeedPotential c α y ω`
for `c ≠ 0`. -/
theorem hasDerivAt_szaboComplexWavenumber_sq {c : ℝ} (hc : c ≠ 0) (α y ω : ℝ) :
    HasDerivAt (fun c' ↦ szaboComplexWavenumber c' α y ω ^ 2)
      (szaboSoundSpeedPotential c α y ω) c := by
  rw [show (fun c' : ℝ ↦ szaboComplexWavenumber c' α y ω ^ 2) =
      fun c' : ℝ ↦ ((szaboRealWavenumber c' α y ω : ℂ) + Complex.I * (α : ℂ)) ^ 2 from
    funext fun _ ↦ by rw [szaboComplexWavenumber_def]]
  exact (hasDerivAt_pressure_comp_dispersion (ζ := fun ω' c' α' ↦ szaboRealWavenumber c' α' y ω')
    (hasDerivAt_complexWavenumber_sq (szaboRealWavenumber c α y ω) α)
    (hasDerivAt_szaboRealWavenumber_soundSpeed hc α y ω)).congr_deriv
    (by rw [mul_comm, ← szaboSoundSpeedPotential_eq_mul_scatteringPotential])

section WavenumberBorn

variable {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (k α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ)

/-- Wavenumber Fréchet derivative kernel `∂p(ω, x; x_e) / ∂k(x')`. -/
def wavenumberFrechetKernel (x x_e x' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  g ω x x' * scatteringPotential (k ω x') (α ω x') * g ω x' x_e * s ω x_e
lemma wavenumberFrechetKernel_def (x x_e x' : EuclideanSpace ℝ (Fin d)) :
    wavenumberFrechetKernel g s k α ω x x_e x' =
      g ω x x' * scatteringPotential (k ω x') (α ω x') * g ω x' x_e * s ω x_e := by rfl

/-- Single-scattering Born wavenumber pressure perturbation `δp(ω, x; x_e)[δk]`. -/
noncomputable def bornWavenumberPerturbation (x x_e : EuclideanSpace ℝ (Fin d))
    (δk : EuclideanSpace ℝ (Fin d) → ℝ) : ℂ :=
  ∫ x', g ω x x' * pointSourcePressure g s ω x' x_e *
    scatteringPotential (k ω x') (α ω x') * (δk x' : ℂ)
lemma bornWavenumberPerturbation_def (x x_e : EuclideanSpace ℝ (Fin d))
    (δk : EuclideanSpace ℝ (Fin d) → ℝ) : bornWavenumberPerturbation g s k α ω x x_e δk =
      ∫ x', g ω x x' * pointSourcePressure g s ω x' x_e *
        scatteringPotential (k ω x') (α ω x') * (δk x' : ℂ) := by rfl

/-- Integral-kernel representation of `bornWavenumberPerturbation` via `wavenumberFrechetKernel`. -/
theorem bornWavenumberPerturbation_eq_integral_kernel (x x_e : EuclideanSpace ℝ (Fin d))
    (δk : EuclideanSpace ℝ (Fin d) → ℝ) : bornWavenumberPerturbation g s k α ω x x_e δk =
      ∫ x', wavenumberFrechetKernel g s k α ω x x_e x' * (δk x' : ℂ) := by
  rw [bornWavenumberPerturbation_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [wavenumberFrechetKernel_def, pointSourcePressure_def]; ring)

@[simp, grind =] theorem bornWavenumberPerturbation_zero (x x_e : EuclideanSpace ℝ (Fin d)) :
    bornWavenumberPerturbation g s k α ω x x_e 0 = 0 := by simp [bornWavenumberPerturbation_def]
@[simp, grind =] theorem bornWavenumberPerturbation_smul (x x_e : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (δk : EuclideanSpace ℝ (Fin d) → ℝ) :
    bornWavenumberPerturbation g s k α ω x x_e (a • δk) =
      (a : ℂ) * bornWavenumberPerturbation g s k α ω x x_e δk := by
  rw [bornWavenumberPerturbation_eq_integral_kernel, bornWavenumberPerturbation_eq_integral_kernel,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring)

/-- Additivity of `bornWavenumberPerturbation` on integrable wavenumber perturbations. -/
theorem bornWavenumberPerturbation_add (x x_e : EuclideanSpace ℝ (Fin d))
    {δk₁ δk₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable (fun x' ↦ wavenumberFrechetKernel g s k α ω x x_e x' * (δk₁ x' : ℂ)))
    (h₂ : Integrable (fun x' ↦ wavenumberFrechetKernel g s k α ω x x_e x' * (δk₂ x' : ℂ))) :
    bornWavenumberPerturbation g s k α ω x x_e (δk₁ + δk₂) =
      bornWavenumberPerturbation g s k α ω x x_e δk₁ +
        bornWavenumberPerturbation g s k α ω x x_e δk₂ := by
  rw [bornWavenumberPerturbation_eq_integral_kernel, bornWavenumberPerturbation_eq_integral_kernel,
    bornWavenumberPerturbation_eq_integral_kernel, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.add_apply, Complex.ofReal_add]; ring)

/-- **Distributional Point-Scatterer Sifting (`TemperedDistribution.delta`)** against Schwartz
perturbations `δk : 𝓢(ℝ^d, ℂ)`. -/
theorem delta_bornWavenumberKernel_apply (x x_e x' : EuclideanSpace ℝ (Fin d))
    (hK : Function.HasTemperateGrowth (fun x'' ↦
      g ω x x'' * pointSourcePressure g s ω x'' x_e * scatteringPotential (k ω x'') (α ω x'')))
    (δk : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : TemperedDistribution.smulLeftCLM ℂ
      (fun x'' ↦ g ω x x'' * pointSourcePressure g s ω x'' x_e *
        scatteringPotential (k ω x'') (α ω x''))
      (TemperedDistribution.delta x') δk =
        wavenumberFrechetKernel g s k α ω x x_e x' * δk x' := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
    SchwartzMap.smulLeftCLM_apply_apply hK, smul_eq_mul, wavenumberFrechetKernel_def,
    pointSourcePressure_def]; ring

end WavenumberBorn

/-- Sound-speed derivative `∂Υ_c(c, α, y, ω) / ∂c = (2 ω / c³) (3 ω / c + 2 α (tan(π y / 2) + i))`.
-/
noncomputable def szaboSoundSpeedPotentialDeriv (c α y ω : ℝ) : ℂ := (2 * (ω : ℂ) / (c : ℂ) ^ 3) *
  (3 * (ω / c : ℂ) + 2 * (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I))
lemma szaboSoundSpeedPotentialDeriv_def (c α y ω : ℝ) : szaboSoundSpeedPotentialDeriv c α y ω =
    (2 * (ω : ℂ) / (c : ℂ) ^ 3) *
      (3 * (ω / c : ℂ) + 2 * (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)) := by rfl

/-- Exact derivative `HasDerivAt` of `szaboSoundSpeedPotential` wrt `c` for `c ≠ 0`. -/
theorem hasDerivAt_szaboSoundSpeedPotential {c : ℝ} (hc : c ≠ 0) (α y ω : ℝ) :
    HasDerivAt (fun c' ↦ szaboSoundSpeedPotential c' α y ω)
      (szaboSoundSpeedPotentialDeriv c α y ω) c := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let z : ℂ := (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)
  have hsq : HasDerivAt (fun c' : ℝ ↦ (c' : ℂ) ^ 2) ((2 : ℂ) * (c : ℂ)) c :=
    ((hasDerivAt_pow 2 (c : ℂ)).scomp c (hasDerivAt_id' c).ofReal_comp).congr_deriv (by simp)
  have hu : HasDerivAt (fun c' : ℝ ↦ -2 * (ω : ℂ) * ((c' : ℂ) ^ 2)⁻¹)
      (4 * (ω : ℂ) / (c : ℂ) ^ 3) c :=
    ((hsq.inv (pow_ne_zero 2 hcc)).const_mul (-2 * (ω : ℂ))).congr_deriv
      (by field_simp [hcc]; ring)
  have hv : HasDerivAt (fun c' : ℝ ↦ (ω : ℂ) * (c' : ℂ)⁻¹ + z) (-(ω : ℂ) / (c : ℂ) ^ 2) c :=
    ((((hasDerivAt_id' c).ofReal_comp.inv hcc).const_mul (ω : ℂ)).add_const z).congr_deriv
      (by simp only [Complex.ofReal_one]; field_simp [hcc])
  refine ((hu.mul hv).congr_of_eventuallyEq (.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · dsimp only [z, Pi.mul_apply]; rw [szaboSoundSpeedPotential_def, div_eq_mul_inv, div_eq_mul_inv]
  · dsimp only [z]; rw [szaboSoundSpeedPotentialDeriv_def]; field_simp [hcc]; ring

/-- Non-vanishing of `szaboSoundSpeedPotentialDeriv c α y ω` for every `c ≠ 0`, `ω ≠ 0`, and
arbitrary attenuation parameters `α, y : ℝ`. -/
theorem szaboSoundSpeedPotentialDeriv_ne_zero {c ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0) (α y : ℝ) :
    szaboSoundSpeedPotentialDeriv c α y ω ≠ 0 := by
  intro h0
  rw [szaboSoundSpeedPotentialDeriv_def, mul_eq_zero] at h0
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hpref : (2 * (ω : ℂ) / (c : ℂ) ^ 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hωc) (pow_ne_zero 3 hcc)
  rcases h0 with hp | hz
  · exact hpref hp
  · have him : (3 * (ω / c : ℂ) +
        2 * (α : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)).im = 0 := by
      rw [hz, Complex.zero_im]
    have hα : α = 0 := by
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.div_ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.I_im, zero_div, zero_mul, mul_zero] at him
      linarith
    subst hα
    have hre : (3 * (ω / c : ℂ) +
        2 * ((0 : ℝ) : ℂ) * ((Real.tan (Real.pi * y / 2) : ℂ) + Complex.I)).re = 0 := by
      rw [hz, Complex.zero_re]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.mul_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.re_ofNat,
      Complex.im_ofNat, sub_zero] at hre
    exact mul_ne_zero three_ne_zero (div_ne_zero hω hc) hre

section SoundSpeedBorn

variable {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
  (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y ω : ℝ)

/-- Sound-speed Fréchet derivative kernel `∂p(ω, x_r; x_e) / ∂c(x')` under Szabo's model. -/
noncomputable def soundSpeedFrechetKernel (x_r x_e x' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  g ω x_r x' * szaboSoundSpeedPotential (c x') (α ω x') y ω * g ω x' x_e * s ω x_e
lemma soundSpeedFrechetKernel_def (x_r x_e x' : EuclideanSpace ℝ (Fin d)) :
    soundSpeedFrechetKernel g s c α y ω x_r x_e x' =
      g ω x_r x' * szaboSoundSpeedPotential (c x') (α ω x') y ω * g ω x' x_e * s ω x_e := by rfl

/-- **Szabo Fréchet Kernel Chain Rule**: when `c x' ≠ 0` and `k ω x'` satisfies Szabo's dispersion
equation, `soundSpeedFrechetKernel` equals `(∂k / ∂c) * wavenumberFrechetKernel`. -/
theorem soundSpeedFrechetKernel_eq_chainRule (k : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_r x_e x' : EuclideanSpace ℝ (Fin d)) (hc : c x' ≠ 0)
    (hk : k ω x' = szaboRealWavenumber (c x') (α ω x') y ω) :
    soundSpeedFrechetKernel g s c α y ω x_r x_e x' =
        ((deriv (fun c' ↦ szaboRealWavenumber c' (α ω x') y ω) (c x') : ℝ) : ℂ) *
          wavenumberFrechetKernel g s k α ω x_r x_e x' ∧
      soundSpeedFrechetKernel g s c α y ω x_r x_e x' =
        ((-ω / c x' ^ 2 : ℝ) : ℂ) * wavenumberFrechetKernel g s k α ω x_r x_e x' := by
  have halg : soundSpeedFrechetKernel g s c α y ω x_r x_e x' =
      ((-ω / c x' ^ 2 : ℝ) : ℂ) * wavenumberFrechetKernel g s k α ω x_r x_e x' := by
    rw [soundSpeedFrechetKernel_def, wavenumberFrechetKernel_def, hk,
      szaboSoundSpeedPotential_eq_mul_scatteringPotential]; ring
  exact ⟨by rw [deriv_szaboRealWavenumber_soundSpeed hc, halg], halg⟩

/-- Linearized single-scattering Born sound-speed pressure perturbation `δp(ω, x_r; x_e)[δc]`. -/
noncomputable def bornSoundSpeedPerturbation (x_r x_e : EuclideanSpace ℝ (Fin d))
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) : ℂ :=
  ∫ x', soundSpeedFrechetKernel g s c α y ω x_r x_e x' * (δc x' : ℂ)
lemma bornSoundSpeedPerturbation_def (x_r x_e : EuclideanSpace ℝ (Fin d))
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) : bornSoundSpeedPerturbation g s c α y ω x_r x_e δc =
      ∫ x', soundSpeedFrechetKernel g s c α y ω x_r x_e x' * (δc x' : ℂ) := by rfl

@[simp, grind =] theorem bornSoundSpeedPerturbation_zero (x_r x_e : EuclideanSpace ℝ (Fin d)) :
    bornSoundSpeedPerturbation g s c α y ω x_r x_e 0 = 0 := by simp [bornSoundSpeedPerturbation_def]
@[simp, grind =] theorem bornSoundSpeedPerturbation_smul (x_r x_e : EuclideanSpace ℝ (Fin d))
    (a : ℝ) (δc : EuclideanSpace ℝ (Fin d) → ℝ) :
    bornSoundSpeedPerturbation g s c α y ω x_r x_e (a • δc) =
      (a : ℂ) * bornSoundSpeedPerturbation g s c α y ω x_r x_e δc := by
  rw [bornSoundSpeedPerturbation_def, bornSoundSpeedPerturbation_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring)

/-- Additivity of `bornSoundSpeedPerturbation` on integrable sound-speed perturbations. -/
theorem bornSoundSpeedPerturbation_add (x_r x_e : EuclideanSpace ℝ (Fin d))
    {δc₁ δc₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable (fun x' ↦ soundSpeedFrechetKernel g s c α y ω x_r x_e x' * (δc₁ x' : ℂ)))
    (h₂ : Integrable (fun x' ↦ soundSpeedFrechetKernel g s c α y ω x_r x_e x' * (δc₂ x' : ℂ))) :
    bornSoundSpeedPerturbation g s c α y ω x_r x_e (δc₁ + δc₂) =
      bornSoundSpeedPerturbation g s c α y ω x_r x_e δc₁ +
        bornSoundSpeedPerturbation g s c α y ω x_r x_e δc₂ := by
  rw [bornSoundSpeedPerturbation_def, bornSoundSpeedPerturbation_def,
    bornSoundSpeedPerturbation_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Pi.add_apply, Complex.ofReal_add]; ring)

/-- Double-scattering sound-speed derivative of `g(x_r; x') [g(x'; x_e) s(x_e)]` wrt `c(x)`. -/
noncomputable def doubleScatteringGreensDeriv (x_r x_e x x' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  g ω x_r x * szaboSoundSpeedPotential (c x) (α ω x) y ω * g ω x x' * (g ω x' x_e * s ω x_e) +
    g ω x_r x' * g ω x' x * szaboSoundSpeedPotential (c x) (α ω x) y ω * g ω x x_e * s ω x_e
lemma doubleScatteringGreensDeriv_def (x_r x_e x x' : EuclideanSpace ℝ (Fin d)) :
    doubleScatteringGreensDeriv g s c α y ω x_r x_e x x' =
      g ω x_r x * szaboSoundSpeedPotential (c x) (α ω x) y ω * g ω x x' * (g ω x' x_e * s ω x_e) +
        g ω x_r x' * g ω x' x * szaboSoundSpeedPotential (c x) (α ω x) y ω *
          g ω x x_e * s ω x_e := by rfl

/-- Off-diagonal double-scattering Fréchet kernel `K_ds(x, x')` multiplying `Υ_c(x')` by the
sound-speed derivative of `g(x_r; x') [g(x'; x_e) s(x_e)]` with respect to `c(x)`. -/
noncomputable def doubleScatteringFrechetKernel (x_r x_e x x' : EuclideanSpace ℝ (Fin d)) : ℂ :=
  szaboSoundSpeedPotential (c x') (α ω x') y ω *
    doubleScatteringGreensDeriv g s c α y ω x_r x_e x x'
lemma doubleScatteringFrechetKernel_def (x_r x_e x x' : EuclideanSpace ℝ (Fin d)) :
    doubleScatteringFrechetKernel g s c α y ω x_r x_e x x' =
      szaboSoundSpeedPotential (c x') (α ω x') y ω *
        doubleScatteringGreensDeriv g s c α y ω x_r x_e x x' := by rfl

/-- Exact symmetry `K_ds(x, x') = K_ds(x', x)` swapping the two double-scattering paths
`x_e → x' → x → x_r` and `x_e → x → x' → x_r`. -/
theorem doubleScatteringFrechetKernel_symm (x_r x_e x x' : EuclideanSpace ℝ (Fin d)) :
    doubleScatteringFrechetKernel g s c α y ω x_r x_e x x' =
      doubleScatteringFrechetKernel g s c α y ω x_r x_e x' x := by
  rw [doubleScatteringFrechetKernel_def, doubleScatteringFrechetKernel_def,
    doubleScatteringGreensDeriv_def, doubleScatteringGreensDeriv_def]
  ring

/-- **Distributional Diagonal Potential-Derivative Sifting (`TemperedDistribution.delta`)**
against Schwartz perturbations `δc : 𝓢(ℝ^d, ℂ)`. -/
theorem delta_localPotentialDeriv_apply (x_r x_e x : EuclideanSpace ℝ (Fin d))
    (hK : Function.HasTemperateGrowth (fun x' ↦
      szaboSoundSpeedPotentialDeriv (c x') (α ω x') y ω *
        (g ω x_r x' * (g ω x' x_e * s ω x_e))))
    (δc : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ
      (fun x' ↦ szaboSoundSpeedPotentialDeriv (c x') (α ω x') y ω *
        (g ω x_r x' * (g ω x' x_e * s ω x_e)))
      (TemperedDistribution.delta x) δc =
    szaboSoundSpeedPotentialDeriv (c x) (α ω x) y ω *
      (g ω x_r x * (g ω x x_e * s ω x_e)) * δc x := by
  rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.delta_apply,
    SchwartzMap.smulLeftCLM_apply_apply hK, smul_eq_mul]

/-- Continuum second-order pressure Fréchet action `(∂/∂c[δc])(∂p(ω, x_r; x_e)/∂c(x))` combining
the local diagonal `∂Υ_c/∂c` multiplication at `x` with the double-scattering integral over `x'`. -/
noncomputable def secondOrderFrechetAction (x_r x_e : EuclideanSpace ℝ (Fin d))
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  szaboSoundSpeedPotentialDeriv (c x) (α ω x) y ω * (δc x : ℂ) *
      (g ω x_r x * (g ω x x_e * s ω x_e)) +
    ∫ x', doubleScatteringFrechetKernel g s c α y ω x_r x_e x x' * (δc x' : ℂ)
lemma secondOrderFrechetAction_def (x_r x_e : EuclideanSpace ℝ (Fin d))
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    secondOrderFrechetAction g s c α y ω x_r x_e δc x =
      szaboSoundSpeedPotentialDeriv (c x) (α ω x) y ω * (δc x : ℂ) *
          (g ω x_r x * (g ω x x_e * s ω x_e)) +
        ∫ x', doubleScatteringFrechetKernel g s c α y ω x_r x_e x x' * (δc x' : ℂ) := by rfl
@[simp, grind =] theorem secondOrderFrechetAction_zero
    (x_r x_e x : EuclideanSpace ℝ (Fin d)) :
    secondOrderFrechetAction g s c α y ω x_r x_e 0 x = 0 := by
  simp [secondOrderFrechetAction_def]

end SoundSpeedBorn

/-- **Double-Scattering Product Rule**: differentiating
`t ↦ g_t t ω x_r x' * (g_t t ω x' x_e * s_e)` at `t = 0` gives `doubleScatteringGreensDeriv`. -/
theorem hasDerivAt_greensPair_eq_doubleScattering {d : ℕ}
    (g_t : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y ω : ℝ) (x_r x_e x x' : EuclideanSpace ℝ (Fin d))
    (hg1 : HasDerivAt (fun t ↦ g_t t ω x_r x')
      (g_t 0 ω x_r x * szaboSoundSpeedPotential (c x) (α ω x) y ω * g_t 0 ω x x') 0)
    (hg2 : HasDerivAt (fun t ↦ g_t t ω x' x_e)
      (g_t 0 ω x' x * szaboSoundSpeedPotential (c x) (α ω x) y ω * g_t 0 ω x x_e) 0) :
    HasDerivAt (fun t ↦ g_t t ω x_r x' * (g_t t ω x' x_e * s ω x_e))
      (doubleScatteringGreensDeriv (g_t 0) s c α y ω x_r x_e x x') 0 :=
  (hg1.mul (hg2.mul_const (s ω x_e))).congr_deriv (by rw [doubleScatteringGreensDeriv_def]; ring)

/-- **Second-Order Fréchet Directional Derivative Identity**: differentiating
`soundSpeedFrechetKernel (g_t t) s (c + t • δc)` at `t = 0` yields `secondOrderFrechetAction`
(retaining the non-zero diagonal `szaboSoundSpeedPotentialDeriv` term alongside the integrated
double-scattering kernel). -/
theorem hasDerivAt_soundSpeedFrechetKernel_eq_secondOrderFrechetAction {d : ℕ}
    (g_t : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y ω : ℝ) (x_r x_e x : EuclideanSpace ℝ (Fin d))
    (hc : c x ≠ 0)
    (hg1 : HasDerivAt (fun t ↦ g_t t ω x_r x)
      (∫ x', g_t 0 ω x_r x' * szaboSoundSpeedPotential (c x') (α ω x') y ω *
        g_t 0 ω x' x * (δc x' : ℂ)) 0)
    (hg2 : HasDerivAt (fun t ↦ g_t t ω x x_e)
      (∫ x', g_t 0 ω x x' * szaboSoundSpeedPotential (c x') (α ω x') y ω *
        g_t 0 ω x' x_e * (δc x' : ℂ)) 0)
    (hInt1 : Integrable (fun x' ↦ g_t 0 ω x_r x' * szaboSoundSpeedPotential (c x') (α ω x') y ω *
      g_t 0 ω x' x * (δc x' : ℂ)))
    (hInt2 : Integrable (fun x' ↦ g_t 0 ω x x' * szaboSoundSpeedPotential (c x') (α ω x') y ω *
      g_t 0 ω x' x_e * (δc x' : ℂ))) :
    HasDerivAt (fun t ↦ soundSpeedFrechetKernel (g_t t) s (c + t • δc) α y ω x_r x_e x)
      (secondOrderFrechetAction (g_t 0) s c α y ω x_r x_e δc x) 0 := by
  have hc_line : HasDerivAt (fun t : ℝ ↦ c x + t * δc x) (δc x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δc x)).const_add (c x)
  have hpot : HasDerivAt (fun t : ℝ ↦ szaboSoundSpeedPotential (c x + t * δc x) (α ω x) y ω)
      (szaboSoundSpeedPotentialDeriv (c x) (α ω x) y ω * (δc x : ℂ)) 0 := by
    have hcomp := (hasDerivAt_szaboSoundSpeedPotential (by simpa using hc) (α ω x) y ω).scomp
      (0 : ℝ) hc_line
    exact hcomp.congr_deriv (by simp [Complex.real_smul, mul_comm])
  have hprod := ((hg1.fun_mul hpot).fun_mul hg2).mul_const (s ω x_e)
  have heq_fn : (fun t ↦ soundSpeedFrechetKernel (g_t t) s (c + t • δc) α y ω x_r x_e x) =
      fun t ↦ g_t t ω x_r x * szaboSoundSpeedPotential (c x + t * δc x) (α ω x) y ω *
        g_t t ω x x_e * s ω x_e := by
    ext t; simp [soundSpeedFrechetKernel_def]
  rw [heq_fn]
  refine hprod.congr_deriv ?_
  let Υx := szaboSoundSpeedPotential (c x) (α ω x) y ω
  have hI1 : (∫ x', g_t 0 ω x_r x' * szaboSoundSpeedPotential (c x') (α ω x') y ω *
        g_t 0 ω x' x * (δc x' : ℂ)) * Υx * g_t 0 ω x x_e * s ω x_e =
      ∫ x', (szaboSoundSpeedPotential (c x') (α ω x') y ω *
        (g_t 0 ω x_r x' * g_t 0 ω x' x * Υx * g_t 0 ω x x_e * s ω x_e)) * (δc x' : ℂ) := by
    rw [mul_assoc, mul_assoc, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x' ↦ by dsimp [Υx]; ring)
  have hI2 : g_t 0 ω x_r x * Υx * (∫ x', g_t 0 ω x x' *
        szaboSoundSpeedPotential (c x') (α ω x') y ω * g_t 0 ω x' x_e * (δc x' : ℂ)) *
        s ω x_e =
      ∫ x', (szaboSoundSpeedPotential (c x') (α ω x') y ω *
        (g_t 0 ω x_r x * Υx * g_t 0 ω x x' * (g_t 0 ω x' x_e * s ω x_e))) * (δc x' : ℂ) := by
    rw [mul_assoc (g_t 0 ω x_r x * Υx), ← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x' ↦ by dsimp [Υx]; ring)
  have hIntA : Integrable (fun x' ↦ (szaboSoundSpeedPotential (c x') (α ω x') y ω *
      (g_t 0 ω x_r x * Υx * g_t 0 ω x x' * (g_t 0 ω x' x_e * s ω x_e))) * (δc x' : ℂ)) :=
    (hInt2.const_mul (g_t 0 ω x_r x * Υx * s ω x_e)).congr (.of_forall fun x' ↦ by
      dsimp [Υx]; ring)
  have hIntB : Integrable (fun x' ↦ (szaboSoundSpeedPotential (c x') (α ω x') y ω *
      (g_t 0 ω x_r x' * g_t 0 ω x' x * Υx * g_t 0 ω x x_e * s ω x_e)) * (δc x' : ℂ)) :=
    (hInt1.mul_const (Υx * g_t 0 ω x x_e * s ω x_e)).congr (.of_forall fun x' ↦ by
      dsimp [Υx]; ring)
  have hsum : ∫ x', doubleScatteringFrechetKernel (g_t 0) s c α y ω x_r x_e x x' * (δc x' : ℂ) =
      (∫ x', (szaboSoundSpeedPotential (c x') (α ω x') y ω *
        (g_t 0 ω x_r x * Υx * g_t 0 ω x x' * (g_t 0 ω x' x_e * s ω x_e))) * (δc x' : ℂ)) +
      (∫ x', (szaboSoundSpeedPotential (c x') (α ω x') y ω *
        (g_t 0 ω x_r x' * g_t 0 ω x' x * Υx * g_t 0 ω x x_e * s ω x_e)) * (δc x' : ℂ)) := by
    rw [← integral_add hIntA hIntB]
    refine integral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only
    rw [doubleScatteringFrechetKernel_def, doubleScatteringGreensDeriv_def]
    dsimp [Υx]; ring
  simp only [zero_mul, add_zero]
  rw [secondOrderFrechetAction_def, hsum, ← hI1, ← hI2]
  dsimp [Υx]; ring

/-! ### Section 3: Functional Gradient, Gauss–Newton Hessian, and Appendix Exact Hessian -/

private lemma innerSL_complex_apply (w z : ℂ) : innerSL ℝ w z = (z * starRingEnd ℂ w).re := by
  rw [innerSL_apply_apply, Complex.inner]
private lemma re_mul_conj_symm (z w : ℂ) :
    (z * starRingEnd ℂ w).re = (w * starRingEnd ℂ z).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
private noncomputable def reConjCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
  ((ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap)
private lemma reConjCLM_eq_innerSL (w : ℂ) : reConjCLM w = innerSL ℝ w := by
  ext z; exact (innerSL_complex_apply w z).symm

section AbstractMisfitCalculus

variable {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

private lemma hasFDerivAt_half_norm_sub_sq {f : C → ℂ} {p₀ : ℂ} {c : C} {L : C →L[ℝ] ℂ}
    (hf : HasFDerivAt f L c) :
    HasFDerivAt (fun c' ↦ (1 / 2 : ℝ) * ‖f c' - p₀‖ ^ 2)
      ((innerSL ℝ (f c - p₀)).comp L) c :=
  ((hf.sub_const p₀).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext δc; simp only [smul_apply, comp_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring)

/-- **Exact Fréchet Derivative of `discreteMisfitObjective`** on any real normed space `C`. -/
theorem hasFDerivAt_discreteMisfitObjective (freqs : Finset ℝ)
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) {c : C}
    {J : ℝ → Rec → Emit → C →L[ℝ] ℂ}
    (hJ : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit), HasFDerivAt (fun c' ↦ A c' ω r e) (J ω r e) c) :
    HasFDerivAt (discreteMisfitObjective freqs A pHat) (∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
      (innerSL ℝ (pressureResidual (A c) pHat ω r e)).comp (J ω r e)) c :=
  (HasFDerivAt.fun_sum fun ω hω ↦ HasFDerivAt.fun_sum fun e _ ↦ HasFDerivAt.fun_sum fun r _ ↦ by
    rw [pressureResidual_def]; exact hasFDerivAt_half_norm_sub_sq (hJ ω hω r e))
    |>.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      dsimp only; rw [discreteMisfitObjective_def]; simp_rw [Finset.mul_sum])

/-- Directional evaluation `Re { J ω r e δc * conj(δp_res) }` of `fderiv ℝ discreteMisfitObjective`.
-/
theorem fderiv_discreteMisfitObjective_apply (freqs : Finset ℝ)
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) {c : C}
    {J : ℝ → Rec → Emit → C →L[ℝ] ℂ}
    (hJ : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit), HasFDerivAt (fun c' ↦ A c' ω r e) (J ω r e) c)
    (δc : C) : fderiv ℝ (discreteMisfitObjective freqs A pHat) c δc = ∑ ω ∈ freqs, ∑ e : Emit,
      ∑ r : Rec, (J ω r e δc * starRingEnd ℂ (pressureResidual (A c) pHat ω r e)).re := by
  rw [(hasFDerivAt_discreteMisfitObjective freqs A pHat hJ).fderiv]
  simp only [sum_apply, comp_apply, innerSL_complex_apply]

/-- **Exact Fréchet Derivative of `misfitObjective`** under dominated differentiability across `ω`.
-/
theorem hasFDerivAt_misfitObjective (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ)
    {c₀ : C} {U : Set C} (hU : U ∈ 𝓝 c₀) {J : C → ℝ → Rec → Emit → C →L[ℝ] ℂ} {bound : ℝ → ℝ}
    (hF_meas : ∀ᶠ c in 𝓝 c₀, AEStronglyMeasurable
      (fun ω : ℝ ↦ ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2) volume)
    (hF_int : Integrable (fun ω : ℝ ↦ ∑ e : Emit, ∑ r : Rec, ‖A c₀ ω r e - pHat ω r e‖ ^ 2))
    (hRes_meas : ∀ (r : Rec) (e : Emit),
      AEStronglyMeasurable (fun ω : ℝ ↦ pressureResidual (A c₀) pHat ω r e) volume)
    (hJ_meas : ∀ (r : Rec) (e : Emit), AEStronglyMeasurable (fun ω : ℝ ↦ J c₀ ω r e) volume)
    (h_diff : ∀ᵐ ω : ℝ, ∀ c ∈ U, ∀ (r : Rec) (e : Emit),
      HasFDerivAt (fun c' ↦ A c' ω r e) (J c ω r e) c)
    (h_bound : ∀ᵐ ω : ℝ, ∀ c ∈ U, ∀ (r : Rec) (e : Emit),
      ‖pressureResidual (A c) pHat ω r e‖ * ‖J c ω r e‖ ≤ bound ω)
    (hbound_int : Integrable bound) : HasFDerivAt (misfitObjective A pHat)
      (∫ ω : ℝ, ∑ e : Emit, ∑ r : Rec,
        (innerSL ℝ (pressureResidual (A c₀) pHat ω r e)).comp (J c₀ ω r e)) c₀ := by
  let F : C → ℝ → ℝ := fun c ω ↦ ∑ e : Emit, ∑ r : Rec, (1 / 2 : ℝ) * ‖A c ω r e - pHat ω r e‖ ^ 2
  let F' : C → ℝ → C →L[ℝ] ℝ := fun c ω ↦
    ∑ e : Emit, ∑ r : Rec, (innerSL ℝ (pressureResidual (A c) pHat ω r e)).comp (J c ω r e)
  let B : ℂ →L[ℝ] (C →L[ℝ] ℂ) →L[ℝ] (C →L[ℝ] ℝ) := (compL ℝ C ℂ ℝ).comp reConjCLM
  have hF_eq : ∀ c, F c = fun ω ↦
      (1 / 2 : ℝ) * ∑ e : Emit, ∑ r : Rec, ‖A c ω r e - pHat ω r e‖ ^ 2 :=
    fun c ↦ funext fun _ ↦ by dsimp [F]; simp_rw [Finset.mul_sum]
  have hF'_meas : AEStronglyMeasurable (F' c₀) volume :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun e _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        (B.continuous₂.comp_aestronglyMeasurable₂ (hRes_meas r e) (hJ_meas r e)).congr
          (.of_forall fun _ ↦ by dsimp [B]; rw [reConjCLM_eq_innerSL])
  have hF'_bound : ∀ᵐ ω : ℝ, ∀ c ∈ U,
      ‖F' c ω‖ ≤ (Fintype.card Emit * Fintype.card Rec : ℝ) * bound ω := by
    filter_upwards [h_bound] with ω hω c hc
    refine (norm_sum_le Finset.univ _).trans ?_
    rw [← show (∑ _e : Emit, ∑ _r : Rec, bound ω) =
      (Fintype.card Emit * Fintype.card Rec : ℝ) * bound ω by simp [mul_assoc]]
    refine Finset.sum_le_sum fun e _ ↦ (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum fun r _ ↦ ?_)
    refine ((innerSL ℝ (pressureResidual (A c) pHat ω r e)).opNorm_comp_le (J c ω r e)).trans ?_
    rw [innerSL_apply_norm]; exact hω c hc r e
  have hF_diff : ∀ᵐ ω : ℝ, ∀ c ∈ U, HasFDerivAt (F · ω) (F' c ω) c := by
    filter_upwards [h_diff] with ω hω c hc
    refine HasFDerivAt.fun_sum fun e _ ↦ HasFDerivAt.fun_sum fun r _ ↦ ?_
    rw [pressureResidual_def]; exact hasFDerivAt_half_norm_sub_sq (hω c hc r e)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le hU
    (hF_meas.mono fun c hc ↦ by rw [hF_eq c]; exact hc.const_mul (1 / 2 : ℝ))
    (by rw [hF_eq c₀]; exact hF_int.const_mul (1 / 2 : ℝ)) hF'_meas hF'_bound
    (hbound_int.const_mul (Fintype.card Emit * Fintype.card Rec : ℝ)) hF_diff).congr_of_eventuallyEq
    (.of_forall fun c ↦ by dsimp only; rw [misfitObjective_def, hF_eq c, integral_const_mul])

/-- **Abstract Exact Second Fréchet Derivative (`H = H₁ + H₂`)**: `fderiv ℝ discreteMisfitObjective`
differentiates at `c` on any real normed space `C` into `H₁(H_A, δp_res) + H₂(J, J)`. -/
theorem hasFDerivAt_discreteMisfitGradient (freqs : Finset ℝ)
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) {c : C}
    {J : C → ℝ → Rec → Emit → C →L[ℝ] ℂ} {H_A : ℝ → Rec → Emit → C →L[ℝ] C →L[ℝ] ℂ}
    (hJ_nhds : ∀ᶠ c' in 𝓝 c, ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit),
      HasFDerivAt (fun c'' ↦ A c'' ω r e) (J c' ω r e) c')
    (hH_A : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit), HasFDerivAt (fun c' ↦ J c' ω r e) (H_A ω r e) c) :
    ∃ H : C →L[ℝ] C →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (discreteMisfitObjective freqs A pHat)) H c ∧
      ∀ δc₁ δc₂ : C, H δc₁ δc₂ =
        (∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
          (H_A ω r e δc₁ δc₂ * starRingEnd ℂ (pressureResidual (A c) pHat ω r e)).re) +
        (∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
          (J c ω r e δc₂ * starRingEnd ℂ (J c ω r e δc₁)).re) := by
  let H : C →L[ℝ] C →L[ℝ] ℝ := ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
    ((compL ℝ C ℂ ℝ (reConjCLM (pressureResidual (A c) pHat ω r e))).comp (H_A ω r e) +
      ((compL ℝ C ℂ ℝ).flip (J c ω r e)).comp (reConjCLM.comp (J c ω r e)))
  have hJc := hJ_nhds.self_of_nhds
  have hg_deriv : HasFDerivAt (fun c' ↦ ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
      (reConjCLM (pressureResidual (A c') pHat ω r e)).comp (J c' ω r e)) H c := by
    refine HasFDerivAt.fun_sum fun ω hω ↦ HasFDerivAt.fun_sum fun e _ ↦
      HasFDerivAt.fun_sum fun r _ ↦ ?_
    have hsub : HasFDerivAt (fun c' ↦ pressureResidual (A c') pHat ω r e) (J c ω r e) c := by
      simpa [pressureResidual_def] using (hJc ω hω r e).sub_const (pHat ω r e)
    exact (reConjCLM.hasFDerivAt.comp c hsub).clm_comp (hH_A ω hω r e)
  have hev : fderiv ℝ (discreteMisfitObjective freqs A pHat) =ᶠ[𝓝 c] fun c' ↦
      ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
        (reConjCLM (pressureResidual (A c') pHat ω r e)).comp (J c' ω r e) :=
    hJ_nhds.mono fun _ hc' ↦ by
      rw [(hasFDerivAt_discreteMisfitObjective freqs A pHat hc').fderiv]
      simp_rw [reConjCLM_eq_innerSL]
  refine ⟨H, hg_deriv.congr_of_eventuallyEq hev, fun δc₁ δc₂ ↦ ?_⟩
  simp only [H, sum_apply, add_apply, comp_apply, compL_apply, flip_apply,
    reConjCLM_eq_innerSL, innerSL_complex_apply, Finset.sum_add_distrib]

end AbstractMisfitCalculus

private lemma integral_re_mul_conj_eq_norm_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℂ} {δc : E → ℝ} (hf : Integrable (fun x ↦ f x * (δc x : ℂ)) μ) :
    Integrable (fun x ↦ δc x * (f x * starRingEnd ℂ (∫ y, f y * (δc y : ℂ) ∂μ)).re) μ ∧
      (∫ x, δc x * (f x * starRingEnd ℂ (∫ y, f y * (δc y : ℂ) ∂μ)).re ∂μ) =
        ‖∫ y, f y * (δc y : ℂ) ∂μ‖ ^ 2 := by
  set I : ℂ := ∫ y, f y * (δc y : ℂ) ∂μ
  have hpt : (fun x ↦ δc x * (f x * starRingEnd ℂ I).re) =
      fun x ↦ Complex.reCLM ((f x * (δc x : ℂ)) * starRingEnd ℂ I) := by
    ext x; change _ = ((f x * (δc x : ℂ)) * starRingEnd ℂ I).re
    rw [show (f x * (δc x : ℂ)) * starRingEnd ℂ I = (δc x : ℂ) * (f x * starRingEnd ℂ I) by ring,
      Complex.re_ofReal_mul]
  have hm := hf.mul_const (starRingEnd ℂ I)
  rw [hpt]; refine ⟨Complex.reCLM.integrable_comp hm, ?_⟩
  rw [Complex.reCLM.integral_comp_comm hm, integral_mul_const]
  change (I * starRingEnd ℂ I).re = ‖I‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

section SpatialGradientAndHessian

variable {d : ℕ} {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
  (xEmit : Emit → EuclideanSpace ℝ (Fin d)) (xRec : Rec → EuclideanSpace ℝ (Fin d))
  (g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
  (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y : ℝ)

/-- Continuous-frequency functional gradient field `∇ℱ(x)`. -/
noncomputable def misfitGradientField (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
    (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * starRingEnd ℂ (δpRes ω r e)).re
lemma misfitGradientField_def (δpRes : ℝ → Rec → Emit → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    misfitGradientField xEmit xRec g s c α y δpRes x = ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
      (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (δpRes ω r e)).re := by rfl

/-- Discrete-frequency functional gradient field summed over `freqs : Finset ℝ`. -/
noncomputable def discreteMisfitGradientField (freqs : Finset ℝ) (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
    (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * starRingEnd ℂ (δpRes ω r e)).re
lemma discreteMisfitGradientField_def (freqs : Finset ℝ) (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteMisfitGradientField xEmit xRec g s c α y freqs δpRes x = ∑ ω ∈ freqs, ∑ e : Emit,
      ∑ r : Rec, (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (δpRes ω r e)).re := by rfl
@[simp, grind =] theorem misfitGradientField_zero_residual (x : EuclideanSpace ℝ (Fin d)) :
    misfitGradientField xEmit xRec g s c α y 0 x = 0 := by simp [misfitGradientField_def]

/-- **Forward–Backward Factorization of `misfitGradientField`**. -/
theorem misfitGradientField_eq_forward_backward (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : misfitGradientField xEmit xRec g s c α y δpRes x =
      ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
        (szaboSoundSpeedPotential (c x) (α ω x) y ω * (g ω x (xEmit e) * s ω (xEmit e)) *
          (g ω (xRec r) x * starRingEnd ℂ (δpRes ω r e))).re := by
  rw [misfitGradientField_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [soundSpeedFrechetKernel_def]; congr 1; ring)

/-- **Adjoint Backpropagation via Green's Reciprocity** (`g ω (xRec r) x = g ω x (xRec r)`). -/
theorem misfitGradientField_of_reciprocity (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (hrecip : ∀ (ω : ℝ) (r : Rec), g ω (xRec r) x = g ω x (xRec r)) :
    misfitGradientField xEmit xRec g s c α y δpRes x = ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
      (szaboSoundSpeedPotential (c x) (α ω x) y ω * (g ω x (xEmit e) * s ω (xEmit e)) *
        (g ω x (xRec r) * starRingEnd ℂ (δpRes ω r e))).re := by
  rw [misfitGradientField_eq_forward_backward]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun r _ ↦
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hrecip ω r])

/-- Continuous-frequency Gauss–Newton Hessian action `(H_GN δc)(x)`. -/
noncomputable def gaussNewtonHessianAction (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
  (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
    starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re
lemma gaussNewtonHessianAction_def (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gaussNewtonHessianAction xEmit xRec g s c α y δc x =
      ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ, (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re := by
  rfl

/-- Discrete-frequency Gauss–Newton Hessian action `(H_GN δc)(x)` summed over `freqs : Finset ℝ`. -/
noncomputable def discreteGaussNewtonHessianAction (freqs : Finset ℝ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
  (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
    starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re
lemma discreteGaussNewtonHessianAction_def (freqs : Finset ℝ) (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x = ∑ ω ∈ freqs, ∑ e : Emit,
      ∑ r : Rec, (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re := by
  rfl
@[simp, grind =] theorem gaussNewtonHessianAction_zero (x : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonHessianAction xEmit xRec g s c α y 0 x = 0 := by simp [gaussNewtonHessianAction_def]

/-- Continuous-frequency Gauss–Newton Hessian kernel `H₂(x, x')`. -/
noncomputable def gaussNewtonHessianKernel (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ, (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
    starRingEnd ℂ (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x')).re
lemma gaussNewtonHessianKernel_def (x x' : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonHessianKernel xEmit xRec g s c α y x x' = ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
      (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x')).re := by rfl

/-- Symmetry `H₂(x, x') = H₂(x', x)` of the Gauss–Newton Hessian kernel. -/
theorem gaussNewtonHessianKernel_symm (x x' : EuclideanSpace ℝ (Fin d)) :
    gaussNewtonHessianKernel xEmit xRec g s c α y x x' =
      gaussNewtonHessianKernel xEmit xRec g s c α y x' x := by
  rw [gaussNewtonHessianKernel_def, gaussNewtonHessianKernel_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    integral_congr_ae (.of_forall fun _ ↦ re_mul_conj_symm _ _)

/-- **Discrete Gauss–Newton Quadratic-Form Identity**: `∫ δc(x) (H_GN δc)(x) dx` equals
`∑ ω ∈ freqs, ∑ e, ∑ r, ‖δp(ω, x_r; x_e)[δc]‖ ^ 2`. -/
theorem discreteGaussNewton_quadraticForm_eq (freqs : Finset ℝ) {δc : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit),
      Integrable (fun x ↦ soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * (δc x : ℂ))) :
    ∫ x, δc x * discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x =
      ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
        ‖bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc‖ ^ 2 := by
  have hchan : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit), Integrable (fun x ↦ δc x *
      (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re) ∧
      (∫ x, δc x * (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re) =
      ‖bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc‖ ^ 2 := fun ω hω r e ↦ by
    simpa [← bornSoundSpeedPerturbation_def] using integral_re_mul_conj_eq_norm_sq (hInt ω hω r e)
  simp_rw [discreteGaussNewtonHessianAction_def, Finset.mul_sum]
  rw [integral_finsetSum freqs fun ω hω ↦ integrable_finsetSum Finset.univ fun e _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ (hchan ω hω r e).1]
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  rw [integral_finsetSum Finset.univ fun e _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ (hchan ω hω r e).1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r _ ↦ (hchan ω hω r e).1]
  exact Finset.sum_congr rfl fun r _ ↦ (hchan ω hω r e).2

/-- Positive semidefiniteness `0 ≤ ∫ δc(x) (H_GN δc)(x) dx` of the discrete Gauss–Newton Hessian. -/
theorem discreteGaussNewton_quadraticForm_nonneg (freqs : Finset ℝ)
    {δc : EuclideanSpace ℝ (Fin d) → ℝ} (hInt : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit),
      Integrable (fun x ↦ soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * (δc x : ℂ))) :
    0 ≤ ∫ x, δc x * discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x := by
  rw [discreteGaussNewton_quadraticForm_eq xEmit xRec g s c α y freqs hInt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Continuous-Frequency Gauss–Newton Quadratic-Form Identity** via Fubini. -/
theorem gaussNewton_quadraticForm_eq {δc : EuclideanSpace ℝ (Fin d) → ℝ}
    (hBorn : ∀ (ω : ℝ) (r : Rec) (e : Emit),
      Integrable (fun x ↦ soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * (δc x : ℂ)))
    (hProd : ∀ (r : Rec) (e : Emit), Integrable (Function.uncurry fun x (ω : ℝ) ↦ δc x *
      (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re)) :
    ∫ x, δc x * gaussNewtonHessianAction xEmit xRec g s c α y δc x = ∑ e : Emit, ∑ r : Rec,
      ∫ ω : ℝ, ‖bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc‖ ^ 2 := by
  have hchan : ∀ (r : Rec) (e : Emit), Integrable (fun x ↦ δc x * ∫ ω : ℝ,
        (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
          starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re) ∧
      (∫ x, δc x * ∫ ω : ℝ, (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
          starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re) =
        ∫ ω : ℝ, ‖bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc‖ ^ 2 := fun r e ↦ by
    simp_rw [← integral_const_mul (δc _)]; refine ⟨(hProd r e).integral_prod_left, ?_⟩
    rw [integral_integral_swap (hProd r e)]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_re_mul_conj_eq_norm_sq (hBorn ω r e)).2
  simp_rw [gaussNewtonHessianAction_def, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun e _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ (hchan r e).1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r _ ↦ (hchan r e).1]
  exact Finset.sum_congr rfl fun r _ ↦ (hchan r e).2

/-- Positive semidefiniteness `0 ≤ ∫ δc(x) (H_GN δc)(x) dx` of `gaussNewtonHessianAction`. -/
theorem gaussNewton_quadraticForm_nonneg {δc : EuclideanSpace ℝ (Fin d) → ℝ}
    (hBorn : ∀ (ω : ℝ) (r : Rec) (e : Emit),
      Integrable (fun x ↦ soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x * (δc x : ℂ)))
    (hProd : ∀ (r : Rec) (e : Emit), Integrable (Function.uncurry fun x (ω : ℝ) ↦ δc x *
      (soundSpeedFrechetKernel g s c α y ω (xRec r) (xEmit e) x *
        starRingEnd ℂ (bornSoundSpeedPerturbation g s c α y ω (xRec r) (xEmit e) δc)).re)) :
    0 ≤ ∫ x, δc x * gaussNewtonHessianAction xEmit xRec g s c α y δc x := by
  rw [gaussNewton_quadraticForm_eq xEmit xRec g s c α y hBorn hProd]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Continuous-frequency first Hessian operator action `(H₁ δc)(x)` pairing
`secondOrderFrechetAction` against `conj(δpRes)`. -/
noncomputable def hessianFirstTermAction (δpRes : ℝ → Rec → Emit → ℂ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
    (secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x *
      starRingEnd ℂ (δpRes ω r e)).re
lemma hessianFirstTermAction_def (δpRes : ℝ → Rec → Emit → ℂ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianFirstTermAction xEmit xRec g s c α y δpRes δc x = ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
      (secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x *
        starRingEnd ℂ (δpRes ω r e)).re := by rfl

/-- Discrete-frequency first Hessian operator action `(H₁ δc)(x)` summed over `freqs : Finset ℝ`. -/
noncomputable def discreteHessianFirstTermAction (freqs : Finset ℝ)
    (δpRes : ℝ → Rec → Emit → ℂ) (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
    (secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x *
      starRingEnd ℂ (δpRes ω r e)).re
lemma discreteHessianFirstTermAction_def (freqs : Finset ℝ)
    (δpRes : ℝ → Rec → Emit → ℂ) (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteHessianFirstTermAction xEmit xRec g s c α y freqs δpRes δc x =
      ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec,
        (secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x *
          starRingEnd ℂ (δpRes ω r e)).re := by rfl

/-- Continuous-frequency exact Hessian operator action `(H δc)(x) = (H₁ δc)(x) + (H_GN δc)(x)`. -/
noncomputable def exactHessianAction (δpRes : ℝ → Rec → Emit → ℂ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hessianFirstTermAction xEmit xRec g s c α y δpRes δc x +
    gaussNewtonHessianAction xEmit xRec g s c α y δc x
lemma exactHessianAction_def (δpRes : ℝ → Rec → Emit → ℂ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    exactHessianAction xEmit xRec g s c α y δpRes δc x =
      hessianFirstTermAction xEmit xRec g s c α y δpRes δc x +
        gaussNewtonHessianAction xEmit xRec g s c α y δc x := by rfl

/-- Discrete-frequency exact Hessian operator action `(H δc)(x) = (H₁ δc)(x) + (H_GN δc)(x)`. -/
noncomputable def discreteExactHessianAction (freqs : Finset ℝ)
    (δpRes : ℝ → Rec → Emit → ℂ) (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  discreteHessianFirstTermAction xEmit xRec g s c α y freqs δpRes δc x +
    discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x
lemma discreteExactHessianAction_def (freqs : Finset ℝ)
    (δpRes : ℝ → Rec → Emit → ℂ) (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteExactHessianAction xEmit xRec g s c α y freqs δpRes δc x =
      discreteHessianFirstTermAction xEmit xRec g s c α y freqs δpRes δc x +
        discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x := by rfl

@[simp, grind =] theorem hessianFirstTermAction_zero (δpRes : ℝ → Rec → Emit → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianFirstTermAction xEmit xRec g s c α y δpRes 0 x = 0 := by
  simp [hessianFirstTermAction_def]

/-- **Zero-Residual Exactness of Gauss–Newton**: when `δpRes = 0`, `H₁ δc = 0` and
`H δc = H_GN δc`. -/
theorem hessianFirstTermAction_zero_residual (δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianFirstTermAction xEmit xRec g s c α y 0 δc x = 0 ∧
      exactHessianAction xEmit xRec g s c α y 0 δc x =
        gaussNewtonHessianAction xEmit xRec g s c α y δc x := by
  have h0 : hessianFirstTermAction xEmit xRec g s c α y 0 δc x = 0 := by
    simp [hessianFirstTermAction_def]
  exact ⟨h0, by rw [exactHessianAction_def, h0, zero_add]⟩

/-- Discrete-frequency zero-residual collapse `H₁ δc = 0` and `H δc = H_GN δc`. -/
theorem discreteHessianFirstTermAction_zero_residual (freqs : Finset ℝ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteHessianFirstTermAction xEmit xRec g s c α y freqs 0 δc x = 0 ∧
      discreteExactHessianAction xEmit xRec g s c α y freqs 0 δc x =
        discreteGaussNewtonHessianAction xEmit xRec g s c α y freqs δc x := by
  have h0 : discreteHessianFirstTermAction xEmit xRec g s c α y freqs 0 δc x = 0 := by
    simp [discreteHessianFirstTermAction_def]
  exact ⟨h0, by rw [discreteExactHessianAction_def, h0, zero_add]⟩

/-- **Residual Magnitude Bound on `(H₁ δc)(x)`** via the `L¹` norm pairing against `‖δpRes‖`. -/
theorem abs_hessianFirstTermAction_le (δpRes : ℝ → Rec → Emit → ℂ)
    (δc : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hInt : ∀ (r : Rec) (e : Emit), Integrable (fun ω : ℝ ↦
      ‖secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x‖ * ‖δpRes ω r e‖)) :
    |hessianFirstTermAction xEmit xRec g s c α y δpRes δc x| ≤ ∑ e : Emit, ∑ r : Rec, ∫ ω : ℝ,
      ‖secondOrderFrechetAction g s c α y ω (xRec r) (xEmit e) δc x‖ * ‖δpRes ω r e‖ := by
  rw [hessianFirstTermAction_def, ← Real.norm_eq_abs]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun _ _ ↦
    (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun r _ ↦
      norm_integral_le_of_norm_le (hInt r _) (.of_forall fun _ ↦ ?_)))
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])

end SpatialGradientAndHessian

/-- **Exact Directional Derivative of `discreteMisfitGradientField` Along `c + t • δc`**:
differentiating `discreteMisfitGradientField` along `t ↦ c + t • δc` at `t = 0` yields
`discreteExactHessianAction = discreteHessianFirstTermAction + discreteGaussNewtonHessianAction`. -/
theorem hasDerivAt_discreteMisfitGradientField_eq_exactHessianAction
    {d : ℕ} {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    (xEmit : Emit → EuclideanSpace ℝ (Fin d)) (xRec : Rec → EuclideanSpace ℝ (Fin d))
    (g_t : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (c δc : EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (y : ℝ) (freqs : Finset ℝ)
    (δpRes_t : ℝ → ℝ → Rec → Emit → ℂ) (x : EuclideanSpace ℝ (Fin d))
    (hK : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit),
      HasDerivAt (fun t ↦ soundSpeedFrechetKernel (g_t t) s (c + t • δc) α y ω (xRec r) (xEmit e) x)
        (secondOrderFrechetAction (g_t 0) s c α y ω (xRec r) (xEmit e) δc x) 0)
    (hRes : ∀ ω ∈ freqs, ∀ (r : Rec) (e : Emit),
      HasDerivAt (fun t ↦ δpRes_t t ω r e)
        (bornSoundSpeedPerturbation (g_t 0) s c α y ω (xRec r) (xEmit e) δc) 0) :
    HasDerivAt (fun t ↦ discreteMisfitGradientField xEmit xRec (g_t t) s (c + t • δc) α y freqs
        (δpRes_t t) x)
      (discreteExactHessianAction xEmit xRec (g_t 0) s c α y freqs (δpRes_t 0) δc x) 0 := by
  have hterm : ∀ ω ∈ freqs, ∀ (e : Emit) (r : Rec),
      HasDerivAt (fun t ↦ (soundSpeedFrechetKernel (g_t t) s (c + t • δc) α y ω
          (xRec r) (xEmit e) x * starRingEnd ℂ (δpRes_t t ω r e)).re)
        ((secondOrderFrechetAction (g_t 0) s c α y ω (xRec r) (xEmit e) δc x *
            starRingEnd ℂ (δpRes_t 0 ω r e)).re +
          (soundSpeedFrechetKernel (g_t 0) s c α y ω (xRec r) (xEmit e) x *
            starRingEnd ℂ
              (bornSoundSpeedPerturbation (g_t 0) s c α y ω (xRec r) (xEmit e) δc)).re) 0 := by
    intro ω hω e r
    have hconj : HasDerivAt (fun t ↦ starRingEnd ℂ (δpRes_t t ω r e))
        (starRingEnd ℂ (bornSoundSpeedPerturbation (g_t 0) s c α y ω (xRec r) (xEmit e) δc)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hRes ω hω r e)
    have hmul := (hK ω hω r e).fun_mul hconj
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hmul).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp [Complex.add_re])
  have hsum := HasDerivAt.fun_sum (u := freqs) fun ω hω ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun e _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm ω hω e r
  refine (hsum.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [discreteMisfitGradientField_def]
  · simp only [discreteExactHessianAction_def, discreteHessianFirstTermAction_def,
      discreteGaussNewtonHessianAction_def, Finset.sum_add_distrib]

/-! ### Section 4: Single-Scattering Off-Ray Sensitivity Theorem -/

section OffRaySensitivity

open scoped ContDiff

private lemma continuousAt_greensAsymp2D_right {x x' : EuclideanSpace ℝ (Fin 2)} (hxx' : x ≠ x') :
    ContinuousAt (fun y ↦ greensAsymp2D (homogAmp2D 1) (homogPhase 1) x y) x' := by
  have hpos : 0 < 8 * Real.pi * (1 * ‖x - x'‖) :=
    mul_pos (by positivity) (mul_pos zero_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hxx')))
  have hbase : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 8 * Real.pi * (1 * ‖x - y‖)) x' :=
    by fun_prop
  have hamp : ContinuousAt (fun y ↦ homogAmp2D 1 x y) x' :=
    (hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).congr
      (.of_forall fun _ ↦ by dsimp only; rw [homogAmp2D_def, homogPhase_def])
  have hph : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((homogPhase 1 x y : ℂ) + (Real.pi / 4 : ℂ)))) := by
    simp_rw [homogPhase_def]; fun_prop
  exact ((Complex.continuous_ofReal.continuousAt.comp hamp).mul hph.continuousAt).congr
    (.of_forall fun _ ↦ (greensAsymp2D_def _ _ _ _).symm)

/-- **Single-Scattering Off-Ray Sensitivity Theorem**: in `ℝ²` with `x_e = (-2, 0)` and
`x_r = (2, 0)` linked by `γ(s) = x_e + s e₀` (`s ∈ [0, 4]`), there exists `δc ∈ C_c^∞(ℝ²)`
vanishing along `γ` (`∀ s ∈ [0, 4], δc(γ(s)) = 0` and `∫₀⁴ δc(γ(s)) ds = 0`) that generates
nonzero Born pressure perturbation and strictly positive Gauss–Newton quadratic energy. -/
theorem exists_offRay_perturbation_bornGaussNewton_pos :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x_e : EuclideanSpace ℝ (Fin 2) := (-2 : ℝ) • e₀
    let x_r : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x_e + s • e₀
    let g2D : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun _ ↦ greensAsymp2D (homogAmp2D 1) (homogPhase 1)
    ∃ δc : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ δc ∧ HasCompactSupport δc ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 4, δc (γ s) = 0) ∧ (∫ s in (0 : ℝ)..4, δc (γ s)) = 0 ∧
      bornSoundSpeedPerturbation g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) 2 1 x_r x_e δc ≠ 0 ∧
      0 < ‖bornSoundSpeedPerturbation g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0)
        2 1 x_r x_e δc‖ ^ 2 ∧
      0 < ∫ x, δc x * discreteGaussNewtonHessianAction (fun _ : Unit ↦ x_e) (fun _ : Unit ↦ x_r)
        g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) 2 {1} δc x := by
  intro e₀ x_e x_r γ g2D
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let K := fun x' ↦
    soundSpeedFrechetKernel g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) 2 1 x_r x_e x'
  have hx_ne : ∀ y, dist y x₀ < 1 → y ≠ x_r ∧ y ≠ x_e := fun y hy ↦ by
    have hy1 : |y 1 - 1| < 1 :=
      (PiLp.norm_apply_le (y - x₀) 1).trans_lt (by simpa [x₀, dist_eq_norm] using hy)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { have h0 : y 1 = 0 := by simp [h, x_r, x_e, e₀]
        rw [h0] at hy1; norm_num at hy1 }
  have hK_contOn : ContinuousOn K (Metric.ball x₀ 1) := fun y hy ↦ by
    obtain ⟨hyr, hye⟩ := hx_ne y hy
    have hc_e : ContinuousAt (fun z ↦ g2D 1 z x_e) y :=
      (continuousAt_greensAsymp2D_right hye.symm).congr (.of_forall fun _ ↦ by
        dsimp [g2D]; rw [greensAsymp2D_def, greensAsymp2D_def, homogAmp2D_symm, homogPhase_symm])
    have hcK : ContinuousAt K y := by
      dsimp [K]; simp_rw [soundSpeedFrechetKernel_def]
      exact (((continuousAt_greensAsymp2D_right hyr.symm).mul continuousAt_const).mul hc_e).mul
        continuousAt_const
    exact hcK.continuousWithinAt
  have hg_ne : ∀ {z w}, z ≠ w → g2D 1 z w ≠ 0 := fun hzw ↦ by
    have hamp : homogAmp2D 1 _ _ ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (by positivity) (homogPhase_pos zero_lt_one hzw)) _).ne'
    dsimp [g2D]; rw [greensAsymp2D_def]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hamp) (Complex.exp_ne_zero _)
  have hK_x₀_ne : K x₀ ≠ 0 := by
    obtain ⟨h0r, h0e⟩ := hx_ne x₀ (mem_ball_self zero_lt_one)
    have hpot : szaboSoundSpeedPotential 1 0 2 1 ≠ 0 := by
      rw [szaboSoundSpeedPotential_zero_absorption]; norm_num
    dsimp [K]; rw [soundSpeedFrechetKernel_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hg_ne h0r.symm) hpot) (hg_ne h0e)) one_ne_zero
  let φ := fun y ↦ (starRingEnd ℂ (K x₀) * K y).re
  have hφ_pos0 : 0 < φ x₀ := by
    dsimp [φ]; rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hK_x₀_ne
  have hφ_contAt : ContinuousAt φ x₀ := Complex.continuous_re.continuousAt.comp
    (continuousAt_const.mul (hK_contOn.continuousAt (ball_mem_nhds x₀ zero_lt_one)))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hφ_contAt.eventually (lt_mem_nhds hφ_pos0))
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by positivity)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_lt_one : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let δc : EuclideanSpace ℝ (Fin 2) → ℝ := b
  have hray_zero : ∀ s : ℝ, δc (γ s) = 0 := fun s ↦ b.zero_of_le_dist <| by
    change r ≤ dist (γ s) x₀; have hcoord : |(γ s - x₀) 1| = 1 := by simp [γ, x_e, x₀, e₀]
    rw [dist_eq_norm]; exact hr_lt_one.le.trans (hcoord ▸ PiLp.norm_apply_le (γ s - x₀) 1)
  have hKδc_cont : Continuous (fun y ↦ K y * (δc y : ℂ)) := by
    refine ContinuousOn.continuous_of_tsupport_subset
      (hK_contOn.mul (Complex.continuous_ofReal.comp b.continuous).continuousOn) isOpen_ball ?_
    intro y hy
    have hy1 := tsupport_comp_subset Complex.ofReal_zero δc (tsupport_mul_subset_right hy)
    dsimp [δc] at hy1; rw [b.tsupport_eq] at hy1; exact closedBall_subset_ball hr_lt_one hy1
  have hKδc_int : Integrable (fun y ↦ K y * (δc y : ℂ)) :=
    hKδc_cont.integrable_of_hasCompactSupport
      ((b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
  have hborn_ne :
      bornSoundSpeedPerturbation g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) 2 1 x_r x_e δc ≠
        0 := fun hzero ↦ by
    rw [bornSoundSpeedPerturbation_def] at hzero; change ∫ y, K y * (δc y : ℂ) = 0 at hzero
    let ψ := fun y ↦ φ y * δc y
    have hψ_eq : ψ = fun y ↦ Complex.reCLM (starRingEnd ℂ (K x₀) * (K y * (δc y : ℂ))) := by
      ext y; change φ y * δc y = (starRingEnd ℂ (K x₀) * (K y * (δc y : ℂ))).re
      rw [show starRingEnd ℂ (K x₀) * (K y * (δc y : ℂ)) =
        (δc y : ℂ) * (starRingEnd ℂ (K x₀) * K y) by ring, Complex.re_ofReal_mul, mul_comm]
    have hψ_cont : Continuous ψ :=
      hψ_eq ▸ Complex.reCLM.continuous.comp (continuous_const.mul hKδc_cont)
    have hψ_nonneg : 0 ≤ ψ := fun y ↦ by
      by_cases hy : dist y x₀ < r
      · exact mul_nonneg (le_of_lt (hδ_ball (mem_ball.mpr (hy.trans hr_lt_δ)))) (b.nonneg' y)
      · simp [ψ, δc, b.zero_of_le_dist (not_lt.mp hy)]
    have hψ_x₀ : ψ x₀ ≠ 0 := by
      have hb0 : δc x₀ = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      dsimp [ψ]; rw [hb0, mul_one]; exact hφ_pos0.ne'
    have hpos_int : 0 < ∫ y, ψ y :=
      hψ_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport.mul_left
        hψ_nonneg hψ_x₀
    have hzero_int : ∫ y, ψ y = 0 := by
      rw [hψ_eq, Complex.reCLM.integral_comp_comm (hKδc_int.const_mul _),
        integral_const_mul, hzero, mul_zero, map_zero]
    linarith
  have hnorm_pos : 0 < ‖bornSoundSpeedPerturbation g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0)
      2 1 x_r x_e δc‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hborn_ne)
  have hgn_eq := discreteGaussNewton_quadraticForm_eq
    (fun _ : Unit ↦ x_e) (fun _ : Unit ↦ x_r) g2D (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) 2 {1}
    (δc := δc) (fun _ hω _ _ ↦ by rw [Finset.mem_singleton.mp hω]; exact hKδc_int)
  refine ⟨δc, b.contDiff, b.hasCompactSupport, fun s _ ↦ hray_zero s, by simp [hray_zero],
    hborn_ne, hnorm_pos, ?_⟩
  rw [hgn_eq]; simpa using hnorm_pos

end OffRaySensitivity

end Papers.arxiv_2105_14098
