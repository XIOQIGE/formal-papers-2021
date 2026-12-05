module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Piecewise-Constant Wavenumber Scattering and Numerical Benchmark Theory

This module formalizes under standard Lean axioms the analytical scattering solutions for
piecewise-constant wavenumbers, numerical benchmark functions, and grid self-convergence theory for
North, Tsynkov, and Turkel (`arXiv:2103.12172v1`).

## Main declarations

* `Papers.arxiv_2103_12172.twoDomainWave`: piecewise plane wave on `ℝ²` across `x = 0` with
  open-half-plane Helmholtz PDE theorems `laplacian_twoDomainWave_of_neg` and
  `laplacian_twoDomainWave_of_pos`, continuity criterion `continuous_twoDomainWave_iff`, and `C¹`
  transmission criterion `contDiff_one_twoDomainWave_iff`.
* `Papers.arxiv_2103_12172.printedReflectionCoeff`,
  `Papers.arxiv_2103_12172.printedTransmissionCoeff`: printed two-domain coefficients, disproved
  for `0 < k₁, 0 < k₂, k₁ ≠ k₂` in `printedCoeffs_not_deriv_cond_of_pos_ne`,
  `not_differentiableAt_twoDomainWave_printedCoeffs`, and `benchmark_k5_k13_printedCoeffs_disproof`.
* `Papers.arxiv_2103_12172.fresnelReflection`, `Papers.arxiv_2103_12172.fresnelTransmission`:
  unique Fresnel amplitudes (`twoDomain_interface_iff_fresnel`,
  `contDiff_one_twoDomainWave_iff_fresnel`) conserving energy flux (`fresnel_flux_conservation`).
* `Papers.arxiv_2103_12172.scatteringMatrix`, `Papers.arxiv_2103_12172.scatteringRHS`,
  `Papers.arxiv_2103_12172.multiDomainWave`: `(N + 2)`-subdomain scattering system, `6 × 6`
  four-subdomain system `fourDomain_scatteringSystem_iff` and `existsUnique_table8_scattering` at
  `![3, 5, 13, 20]`, universal invertibility and unique solvability (`isUnit_scatteringMatrix`,
  `existsUnique_scattering_amplitudes`), flux conservation (`multiDomain_flux_conservation`), and
  global `C¹` regularity plus stripwise PDE (`contDiff_one_multiDomainWave`,
  `laplacian_multiDomainWave_on_strip`).
* `Papers.arxiv_2103_12172.diagonalPlaneWave`: diagonal plane wave `exp(i (k / √2) (x + y))`
  satisfying `Δ u + k² u = 0` on `ℝ²`.
* `Papers.arxiv_2103_12172.printedBumpSource`, `Papers.arxiv_2103_12172.repairedBumpSource`:
  unboundedness and discontinuity on `(-1, 1)²` for cutoff `x² + y² < 1 / 2`, and `C^∞` smoothness,
  bounds `0 ≤ f ≤ exp(-4)`, and compact support inside `(-1, 1)²` for cutoff `x² + y² < 1 / 4`.
* `Papers.arxiv_2103_12172.dyadicNode1D`, `Papers.arxiv_2103_12172.dyadicNode2D`,
  `Papers.arxiv_2103_12172.dyadicSelfDiffNorm`,
  `Papers.arxiv_2103_12172.empiricalConvergenceRate`: dyadic node nesting on `[-L, L]²`,
  `dyadicSelfDiffNorm_le_of_error_bound`, and `tendsto_empiricalConvergenceRate_dyadic`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 919–931), `` (lines 939–957),
  `` and `` (lines 1068–1145), and
  ``, ``–`` (lines 1258–1318).

## Formalization Notes

1. Appendix A, `` (line 1287; Erratum #5): `R = k₂ / (2 k₁) - 1 / 2` and
   `T = k₂ / (2 k₁) + 1 / 2` violate `1 - R = (k₂ / k₁) T` and fail differentiability at `(0, y)`
   for `0 < k₁, 0 < k₂, k₁ ≠ k₂` (including `k₁ = 5, k₂ = 13`). For `k₁ ≠ 0` and `k₁ + k₂ ≠ 0`, the
   unique solution is `R = (k₁ - k₂) / (k₁ + k₂)` and `T = 2 k₁ / (k₁ + k₂)`.
2. Section 4.2, `` (line 1143; Erratum #4): cutoff `x² + y² < 1 / 2` with
   denominator `1 / 4 - (x² + y²)` is unbounded on `(-1, 1)²` and discontinuous at `(1 / 2, 0)` and
   `(1 / √2, 0)`; cutoff `x² + y² < 1 / 4` yields a bounded `C^∞` bump supported in `(-1, 1)²`.
-/

@[expose] public section

namespace Papers.arxiv_2103_12172

open scoped Laplacian ContDiff Topology
open Filter Set InnerProductSpace

/-! ### Private 1D-to-2D calculus and Laplacian helpers -/

private noncomputable def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 2 ↦ ℝ) i

@[simp]
private theorem coordProj_apply (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    coordProj i p = p i := rfl

private noncomputable def xAxisEmbed : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

@[simp]
private theorem xAxisEmbed_apply_zero (t : ℝ) : xAxisEmbed t 0 = t := by simp [xAxisEmbed]

@[simp]
private theorem xAxisEmbed_apply_one (t : ℝ) : xAxisEmbed t 1 = 0 := by simp [xAxisEmbed]

private theorem laplacian_comp_clm {g g' g'' : ℝ → ℂ} (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q ↦ g (L q)) p =
      ((L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ^ 2 +
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ^ 2 : ℝ) • g'' (L p) := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ g (L q)
  let dφ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    fun q ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' (L q))).comp L
  have hfeq : fderiv ℝ φ = dφ := funext fun q ↦ ((hg (L q)).hasFDerivAt.comp q L.hasFDerivAt).fderiv
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) p := by
    rw [hfeq]
    let B : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ℂ).flip L ∘L
        (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ))
    change DifferentiableAt ℝ (fun q ↦ B (g' (L q))) p
    exact B.differentiableAt.comp p ((hg' (L p)).differentiableAt.comp p L.differentiableAt)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdφ_diff,
    Fin.sum_univ_two]
  have hterm : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun y ↦ fderiv ℝ φ y v) p v = ((L v) ^ 2 : ℝ) • g'' (L p) := fun v ↦ by
    have hfun : (fun y ↦ fderiv ℝ φ y v) = L v • (g' ∘ L) := by ext y; simp [hfeq, dφ]
    have h1 := ((hg' (L p)).hasFDerivAt.comp p L.hasFDerivAt).const_smul (L v)
    rw [hfun, h1.fderiv]; simp [sq, mul_smul]
  rw [hterm, hterm, ← add_smul]

private noncomputable def wave1D (k a b : ℂ) (x : ℝ) : ℂ :=
  a * Complex.exp (Complex.I * k * x) + b * Complex.exp (-Complex.I * k * x)

private noncomputable def wave1DDeriv (k a b : ℂ) (x : ℝ) : ℂ :=
  Complex.I * k * a * Complex.exp (Complex.I * k * x) -
    Complex.I * k * b * Complex.exp (-Complex.I * k * x)

private theorem hasDerivAt_cexp_linear (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (c * Complex.exp (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa [mul_one] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using hlin.cexp

private theorem hasDerivAt_wave1D (k a b : ℂ) (x : ℝ) :
    HasDerivAt (wave1D k a b) (wave1DDeriv k a b x) x := by
  unfold wave1D wave1DDeriv
  convert ((hasDerivAt_cexp_linear (Complex.I * k) x).const_mul a).add
    ((hasDerivAt_cexp_linear (-Complex.I * k) x).const_mul b) using 1
  ring

private theorem hasDerivAt_wave1DDeriv (k a b : ℂ) (x : ℝ) :
    HasDerivAt (wave1DDeriv k a b) (-(k ^ 2) * wave1D k a b x) x := by
  unfold wave1D wave1DDeriv
  convert ((hasDerivAt_cexp_linear (Complex.I * k) x).const_mul (Complex.I * k * a)).sub
    ((hasDerivAt_cexp_linear (-Complex.I * k) x).const_mul (Complex.I * k * b)) using 1
  linear_combination -(a * k ^ 2 * Complex.exp (Complex.I * k * x) +
    b * k ^ 2 * Complex.exp (-Complex.I * k * x)) * Complex.I_sq

private theorem contDiff_wave1D {n : WithTop ℕ∞} (k a b : ℂ) : ContDiff ℝ n (wave1D k a b) := by
  unfold wave1D
  have hc : ContDiff ℝ n (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

private theorem deriv_wave1D (k a b : ℂ) (x : ℝ) : deriv (wave1D k a b) x = wave1DDeriv k a b x :=
  (hasDerivAt_wave1D k a b x).deriv

private theorem laplacian_wave1D_proj (k a b : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ wave1D k a b (q 0)) p =
      -(k ^ 2) * wave1D k a b (p 0) := by
  have h := laplacian_comp_clm (coordProj 0) (hasDerivAt_wave1D k a b)
    (hasDerivAt_wave1DDeriv k a b) p
  have hb0 : coordProj 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp [coordProj]
  have hb1 : coordProj 0 (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by simp [coordProj]
  simpa [coordProj_apply, hb0, hb1] using h

private theorem contDiff_one_if_le {x₀ : ℝ} {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : f x₀ = g x₀) (hder : deriv f x₀ = deriv g x₀) :
    ContDiff ℝ 1 (fun t : ℝ ↦ if t ≤ x₀ then f t else g t) := by
  let h : ℝ → ℂ := fun t ↦ if t ≤ x₀ then f t else g t
  let h' : ℝ → ℂ := fun t ↦ if t ≤ x₀ then deriv f t else deriv g t
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hhas : ∀ t, HasDerivAt h (h' t) t := fun t ↦ by
    rcases lt_trichotomy t x₀ with hlt | rfl | hgt
    · have heq : h =ᶠ[𝓝 t] f := by filter_upwards [gt_mem_nhds hlt] with s hs; simp [h, hs.le]
      simpa [h', hlt.le] using (hf_diff t).hasDerivAt.congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt h (deriv f t) (Iic t) t :=
        (hf_diff t).hasDerivAt.hasDerivWithinAt.congr
          (fun s hs ↦ by simp [h, mem_Iic.mp hs]) (by simp [h])
      have hright : HasDerivWithinAt h (deriv f t) (Ici t) t := by
        rw [hder]
        refine (hg_diff t).hasDerivAt.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [h, hval])
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hslt
        · simp [h, hval]
        · simp [h, not_le.mpr hslt]
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [h'] using hunion
    · have heq : h =ᶠ[𝓝 t] g := by
        filter_upwards [lt_mem_nhds hgt] with s hs; simp [h, not_le.mpr hs]
      simpa [h', not_le.mpr hgt] using (hg_diff t).hasDerivAt.congr_of_eventuallyEq heq
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hhas t).differentiableAt, ?_⟩
  rw [show deriv h = h' from funext fun t ↦ (hhas t).deriv]
  exact Continuous.if_le (hf.continuous_deriv le_rfl) (hg.continuous_deriv le_rfl)
    continuous_id continuous_const (fun _ ht ↦ ht ▸ hder)

/-! ### Part 1: Two-Subdomain Piecewise-Constant Wavenumber Wave -/

/-- Two-subdomain piecewise plane-wave field on `ℝ²` across the vertical interface `x = 0`,
combining a unit-amplitude right-going incident wave and reflected wave of amplitude `R` at
wavenumber `k₁` on `x ≤ 0` with a transmitted right-going wave of amplitude `T` at wavenumber `k₂`
on `x > 0`. -/
noncomputable def twoDomainWave (k₁ k₂ R T : ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if p 0 ≤ 0 then Complex.exp (Complex.I * k₁ * p 0) + R * Complex.exp (-Complex.I * k₁ * p 0)
  else T * Complex.exp (Complex.I * k₂ * p 0)

theorem twoDomainWave_def (k₁ k₂ R T : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    twoDomainWave k₁ k₂ R T p =
      if p 0 ≤ 0 then Complex.exp (Complex.I * k₁ * p 0) + R * Complex.exp (-Complex.I * k₁ * p 0)
      else T * Complex.exp (Complex.I * k₂ * p 0) := rfl

@[simp, grind =]
theorem twoDomainWave_of_nonpos (k₁ k₂ R T : ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ≤ 0) :
    twoDomainWave k₁ k₂ R T p =
      Complex.exp (Complex.I * k₁ * p 0) + R * Complex.exp (-Complex.I * k₁ * p 0) := by
  simp [twoDomainWave, hp]

@[simp, grind =]
theorem twoDomainWave_of_pos (k₁ k₂ R T : ℂ) {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    twoDomainWave k₁ k₂ R T p = T * Complex.exp (Complex.I * k₂ * p 0) := by
  simp [twoDomainWave, not_le.mpr hp]

/-- Compatibility of the closed-half-plane right branch `x ≥ 0` with `twoDomainWave`: the formula
`T exp(i k₂ x)` holds on all of `{p | 0 ≤ p 0}` if and only if `1 + R = T`. -/
theorem twoDomainWave_eq_transmitted_on_nonneg_iff (k₁ k₂ R T : ℂ) :
    (∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ p 0 →
      twoDomainWave k₁ k₂ R T p = T * Complex.exp (Complex.I * k₂ * p 0)) ↔ 1 + R = T := by
  refine ⟨fun h ↦ by simpa [twoDomainWave] using h 0 le_rfl, fun h p hp ↦ ?_⟩
  rcases eq_or_lt_of_le hp with heq | hpos
  · simp [twoDomainWave, ← heq, h]
  · exact twoDomainWave_of_pos k₁ k₂ R T hpos

/-- On the open left half-plane `{p | p 0 < 0}`, `twoDomainWave` satisfies the homogeneous
Helmholtz equation with wavenumber `k₁`. -/
theorem laplacian_twoDomainWave_of_neg (k₁ k₂ R T : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 < 0) :
    Δ (twoDomainWave k₁ k₂ R T) p + k₁ ^ 2 * twoDomainWave k₁ k₂ R T p = 0 := by
  have heq : twoDomainWave k₁ k₂ R T =ᶠ[𝓝 p] fun q ↦ wave1D k₁ 1 R (q 0) := by
    filter_upwards [(isOpen_lt (coordProj 0).continuous continuous_const).mem_nhds hp] with q hq
    rw [twoDomainWave_of_nonpos k₁ k₂ R T (le_of_lt hq)]; simp [wave1D]
  rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_wave1D_proj,
    twoDomainWave_of_nonpos k₁ k₂ R T hp.le]; simp [wave1D]

/-- On the open right half-plane `{p | 0 < p 0}`, `twoDomainWave` satisfies the homogeneous
Helmholtz equation with wavenumber `k₂`. -/
theorem laplacian_twoDomainWave_of_pos (k₁ k₂ R T : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 < p 0) :
    Δ (twoDomainWave k₁ k₂ R T) p + k₂ ^ 2 * twoDomainWave k₁ k₂ R T p = 0 := by
  have heq : twoDomainWave k₁ k₂ R T =ᶠ[𝓝 p] fun q ↦ wave1D k₂ T 0 (q 0) := by
    filter_upwards [(isOpen_lt continuous_const (coordProj 0).continuous).mem_nhds hp] with q hq
    rw [twoDomainWave_of_pos k₁ k₂ R T hq]; simp [wave1D]
  rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_wave1D_proj,
    twoDomainWave_of_pos k₁ k₂ R T hp]; simp [wave1D]

/-- Global continuity of `twoDomainWave k₁ k₂ R T` on `ℝ²` holds if and only if `1 + R = T`. -/
theorem continuous_twoDomainWave_iff (k₁ k₂ R T : ℂ) :
    Continuous (twoDomainWave k₁ k₂ R T) ↔ 1 + R = T := by
  constructor
  · intro hcont
    have hline := hcont.comp xAxisEmbed.continuous
    let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have htend1 : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimL : Tendsto ((fun t ↦ twoDomainWave k₁ k₂ R T (xAxisEmbed t)) ∘ seq)
        atTop (𝓝 (1 + R)) :=
      (show twoDomainWave k₁ k₂ R T (xAxisEmbed 0) = 1 + R by simp [twoDomainWave]) ▸
        (hline.tendsto 0).comp htend1
    have hcontR : Continuous (fun t : ℝ ↦ T * Complex.exp (Complex.I * k₂ * (t : ℂ))) := by
      have hc : Continuous (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.continuous; fun_prop
    have hlimR : Tendsto ((fun t ↦ twoDomainWave k₁ k₂ R T (xAxisEmbed t)) ∘ seq) atTop (𝓝 T) := by
      have hbase : Tendsto ((fun t : ℝ ↦ T * Complex.exp (Complex.I * k₂ * (t : ℂ))) ∘ seq)
          atTop (𝓝 T) := by simpa using (hcontR.tendsto 0).comp htend1
      refine hbase.congr fun n ↦ ?_
      simp [Function.comp_apply, twoDomainWave, not_le.mpr (show 0 < seq n by positivity)]
    exact tendsto_nhds_unique hlimL hlimR
  · intro hRT
    let g : ℝ → ℂ := fun t ↦ if t ≤ 0 then wave1D k₁ 1 R t else wave1D k₂ T 0 t
    have hg : Continuous g := Continuous.if_le (contDiff_wave1D (n := 0) k₁ 1 R).continuous
      (contDiff_wave1D (n := 0) k₂ T 0).continuous continuous_id continuous_const
      (fun t ht ↦ by subst ht; simpa [wave1D] using hRT)
    have heq : twoDomainWave k₁ k₂ R T = fun p ↦ g (coordProj 0 p) := by
      ext p; dsimp [twoDomainWave, g, wave1D, coordProj]; split_ifs <;> ring
    exact heq ▸ hg.comp (coordProj 0).continuous

private theorem deriv_cond_of_differentiableAt_interface {k₁ : ℂ} (hk₁ : k₁ ≠ 0) {k₂ R T : ℂ}
    (hRT : 1 + R = T) {y : ℝ}
    (hdiff : DifferentiableAt ℝ (twoDomainWave k₁ k₂ R T) !₂[0, y]) :
    1 - R = (k₂ / k₁) * T := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[0, y] + xAxisEmbed t
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const !₂[0, y]).add xAxisEmbed.differentiableAt
  have hγ0 : γ 0 = !₂[0, y] := by simp [γ, map_zero]
  have hhas := (DifferentiableAt.comp (x := (0 : ℝ)) (hγ0.symm ▸ hdiff) hγ_diff).hasDerivAt
  have hγ_coord : ∀ t : ℝ, (γ t) 0 = t := fun t ↦ by simp [γ]
  have hleft_eq : HasDerivWithinAt ((twoDomainWave k₁ k₂ R T) ∘ γ)
      (wave1DDeriv k₁ 1 R 0) (Iic 0) 0 :=
    (hasDerivAt_wave1D k₁ 1 R 0).hasDerivWithinAt.congr
      (fun t ht ↦ by
        simp only [Function.comp_apply, twoDomainWave, hγ_coord, mem_Iic.mp ht, ↓reduceIte, wave1D]
        ring)
      (by simp [Function.comp_apply, twoDomainWave, hγ_coord, wave1D])
  have hright_eq : HasDerivWithinAt ((twoDomainWave k₁ k₂ R T) ∘ γ)
      (wave1DDeriv k₂ T 0 0) (Ioi 0) 0 :=
    (hasDerivAt_wave1D k₂ T 0 0).hasDerivWithinAt.congr
      (fun t ht ↦ by
        simp [Function.comp_apply, twoDomainWave, hγ_coord, not_le.mpr (mem_Ioi.mp ht), wave1D])
      (by simp [Function.comp_apply, twoDomainWave, hγ_coord, wave1D, hRT])
  have hL1 : wave1DDeriv k₁ 1 R 0 = deriv ((twoDomainWave k₁ k₂ R T) ∘ γ) 0 := by
    simpa using congrArg (fun φ : ℝ →L[ℝ] ℂ ↦ φ 1)
      ((uniqueDiffOn_Iic 0 0 self_mem_Iic).eq hleft_eq hhas.hasDerivWithinAt)
  have hL2 : wave1DDeriv k₂ T 0 0 = deriv ((twoDomainWave k₁ k₂ R T) ∘ γ) 0 := by
    simpa using congrArg (fun φ : ℝ →L[ℝ] ℂ ↦ φ 1)
      ((uniqueDiffWithinAt_Ioi 0).eq hright_eq hhas.hasDerivWithinAt)
  have heqI : wave1DDeriv k₁ 1 R 0 = wave1DDeriv k₂ T 0 0 := hL1.trans hL2.symm
  simp only [wave1DDeriv, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero]
    at heqI
  have hk_eq : k₁ * (1 - R) = k₂ * T :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination heqI)
  field_simp [hk₁]; linear_combination hk_eq

/-- For nonzero incident wavenumber `k₁ ≠ 0`, `twoDomainWave k₁ k₂ R T` is globally `C¹` on `ℝ²`
if and only if both `1 + R = T` and `1 - R = (k₂ / k₁) * T` hold. -/
theorem contDiff_one_twoDomainWave_iff {k₁ : ℂ} (hk₁ : k₁ ≠ 0) (k₂ R T : ℂ) :
    ContDiff ℝ 1 (twoDomainWave k₁ k₂ R T) ↔ 1 + R = T ∧ 1 - R = (k₂ / k₁) * T := by
  constructor
  · intro hC1
    have hRT : 1 + R = T := (continuous_twoDomainWave_iff k₁ k₂ R T).mp hC1.continuous
    exact ⟨hRT, deriv_cond_of_differentiableAt_interface hk₁ hRT
      ((hC1.differentiable one_ne_zero) !₂[0, 0])⟩
  · rintro ⟨hRT, hder⟩
    have hk_eq : k₁ * (1 - R) = k₂ * T := by
      have h := congrArg (k₁ * ·) hder; field_simp [hk₁] at h; linear_combination h
    have hgC1 : ContDiff ℝ 1 (fun t : ℝ ↦ if t ≤ 0 then wave1D k₁ 1 R t else wave1D k₂ T 0 t) := by
      refine contDiff_one_if_le (contDiff_wave1D k₁ 1 R) (contDiff_wave1D k₂ T 0)
        (by simpa [wave1D] using hRT) ?_
      rw [deriv_wave1D, deriv_wave1D]
      simp only [wave1DDeriv, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero]
      linear_combination Complex.I * hk_eq
    have heq : twoDomainWave k₁ k₂ R T =
        (fun t : ℝ ↦ if t ≤ 0 then wave1D k₁ 1 R t else wave1D k₂ T 0 t) ∘ coordProj 0 := by
      ext p; dsimp [twoDomainWave, wave1D, coordProj]; split_ifs <;> ring
    exact heq ▸ hgC1.comp (coordProj 0).contDiff

/-! ### Erratum #5 Disproof and Sharp Fresnel Repair -/

/-- Printed reflection coefficient `k₂ / (2 k₁) - 1 / 2` in the two-subdomain derivation. -/
noncomputable def printedReflectionCoeff (k₁ k₂ : ℂ) : ℂ := k₂ / (2 * k₁) - 1 / 2

/-- Printed transmission coefficient `k₂ / (2 k₁) + 1 / 2` in the two-subdomain derivation. -/
noncomputable def printedTransmissionCoeff (k₁ k₂ : ℂ) : ℂ := k₂ / (2 * k₁) + 1 / 2

@[simp, grind =]
theorem one_add_printedReflectionCoeff (k₁ k₂ : ℂ) :
    1 + printedReflectionCoeff k₁ k₂ = printedTransmissionCoeff k₁ k₂ := by
  unfold printedReflectionCoeff printedTransmissionCoeff; ring

/-- Exact algebraic residual of normal-derivative matching for `(printedReflectionCoeff k₁ k₂,
printedTransmissionCoeff k₁ k₂)` when `k₁ ≠ 0`. -/
theorem printedCoeffs_deriv_residual {k₁ : ℂ} (hk₁ : k₁ ≠ 0) (k₂ : ℂ) :
    (1 - printedReflectionCoeff k₁ k₂) - (k₂ / k₁) * printedTransmissionCoeff k₁ k₂ =
      (3 * k₁ + k₂) * (k₁ - k₂) / (2 * k₁ ^ 2) := by
  unfold printedReflectionCoeff printedTransmissionCoeff; field_simp [hk₁]; ring

/-- For all positive distinct real wavenumbers `0 < k₁`, `0 < k₂`, `k₁ ≠ k₂`, the printed pair
violates `1 - R = (k₂ / k₁) * T`. -/
theorem printedCoeffs_not_deriv_cond_of_pos_ne {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) :
    1 - printedReflectionCoeff k₁ k₂ ≠ (k₂ / k₁ : ℂ) * printedTransmissionCoeff k₁ k₂ := by
  intro heq
  have hk₁_ne : (k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₁.ne'
  have hres := printedCoeffs_deriv_residual hk₁_ne (k₂ : ℂ)
  rw [sub_eq_zero.mpr heq] at hres
  have h3pos : (3 * (k₁ : ℂ) + k₂) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 3 * k₁ + k₂ by linarith).ne'
  have hdiff_ne : (k₁ : ℂ) - k₂ ≠ 0 := sub_ne_zero.mpr (mt Complex.ofReal_inj.mp hne)
  exact div_ne_zero (mul_ne_zero h3pos hdiff_ne)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hk₁_ne)) hres.symm

/-- For all positive distinct real wavenumbers `0 < k₁`, `0 < k₂`, `k₁ ≠ k₂` and `y : ℝ`,
`twoDomainWave` with the printed coefficients is not `ℝ`-differentiable at `(0, y)`. -/
theorem not_differentiableAt_twoDomainWave_printedCoeffs {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hne : k₁ ≠ k₂) (y : ℝ) :
    ¬ DifferentiableAt ℝ
      (twoDomainWave k₁ k₂ (printedReflectionCoeff k₁ k₂) (printedTransmissionCoeff k₁ k₂))
      !₂[0, y] := fun hdiff ↦
  printedCoeffs_not_deriv_cond_of_pos_ne hk₁ hk₂ hne
    (deriv_cond_of_differentiableAt_interface (Complex.ofReal_ne_zero.mpr hk₁.ne')
      (one_add_printedReflectionCoeff (k₁ : ℂ) (k₂ : ℂ)) hdiff)

/-- Explicit disproof on the benchmark wavenumber jump `k₁ = 5`, `k₂ = 13`. -/
theorem benchmark_k5_k13_printedCoeffs_disproof (y : ℝ) :
    1 - printedReflectionCoeff 5 13 ≠ ((13 : ℂ) / 5) * printedTransmissionCoeff 5 13 ∧
      ¬ DifferentiableAt ℝ
        (twoDomainWave 5 13 (printedReflectionCoeff 5 13) (printedTransmissionCoeff 5 13))
        !₂[0, y] := by
  simpa using ⟨printedCoeffs_not_deriv_cond_of_pos_ne (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 13) (by norm_num),
    not_differentiableAt_twoDomainWave_printedCoeffs (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 13) (by norm_num) y⟩

/-- Fresnel reflection coefficient `(k₁ - k₂) / (k₁ + k₂)`. -/
noncomputable def fresnelReflection (k₁ k₂ : ℂ) : ℂ := (k₁ - k₂) / (k₁ + k₂)

/-- Fresnel transmission coefficient `2 k₁ / (k₁ + k₂)`. -/
noncomputable def fresnelTransmission (k₁ k₂ : ℂ) : ℂ := (2 * k₁) / (k₁ + k₂)

theorem fresnelReflection_def (k₁ k₂ : ℂ) : fresnelReflection k₁ k₂ = (k₁ - k₂) / (k₁ + k₂) := rfl

theorem fresnelTransmission_def (k₁ k₂ : ℂ) :
    fresnelTransmission k₁ k₂ = (2 * k₁) / (k₁ + k₂) := rfl

/-- Sharp repaired characterization of the two-subdomain interface algebraic system when `k₁ ≠ 0`
and `k₁ + k₂ ≠ 0`. -/
theorem twoDomain_interface_iff_fresnel {k₁ k₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (R T : ℂ) :
    (1 + R = T ∧ 1 - R = (k₂ / k₁) * T) ↔
      (R = fresnelReflection k₁ k₂ ∧ T = fresnelTransmission k₁ k₂) := by
  unfold fresnelReflection fresnelTransmission; constructor
  · rintro ⟨hT, hR⟩
    have hkR : k₁ * (1 - R) = k₂ * T := by
      have h := congrArg (k₁ * ·) hR; field_simp [hk₁] at h; linear_combination h
    have hT_eq : T = 2 * k₁ / (k₁ + k₂) :=
      eq_div_of_mul_eq hk₁₂ (by linear_combination -k₁ * hT - hkR)
    exact ⟨by rw [show R = T - 1 by linear_combination hT, hT_eq]; field_simp [hk₁₂]; ring, hT_eq⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by field_simp [hk₁₂]; ring, by field_simp [hk₁, hk₁₂]; ring⟩

/-- Global `C¹` characterization of `twoDomainWave` when `k₁ ≠ 0` and `k₁ + k₂ ≠ 0`. -/
theorem contDiff_one_twoDomainWave_iff_fresnel {k₁ k₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (R T : ℂ) :
    ContDiff ℝ 1 (twoDomainWave k₁ k₂ R T) ↔
      (R = fresnelReflection k₁ k₂ ∧ T = fresnelTransmission k₁ k₂) :=
  (contDiff_one_twoDomainWave_iff hk₁ k₂ R T).trans (twoDomain_interface_iff_fresnel hk₁ hk₁₂ R T)

/-- Conservation of acoustic energy flux for real positive wavenumbers `0 < k₁`, `0 < k₂`. -/
theorem fresnel_flux_conservation {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ‖fresnelReflection k₁ k₂‖ ^ 2 + (k₂ / k₁) * ‖fresnelTransmission k₁ k₂‖ ^ 2 = 1 := by
  have hsum : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hR : fresnelReflection (k₁ : ℂ) (k₂ : ℂ) = (((k₁ - k₂) / (k₁ + k₂) : ℝ) : ℂ) := by
    unfold fresnelReflection; push_cast; rfl
  have hT : fresnelTransmission (k₁ : ℂ) (k₂ : ℂ) = (((2 * k₁) / (k₁ + k₂) : ℝ) : ℂ) := by
    unfold fresnelTransmission; push_cast; rfl
  rw [hR, hT, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  field_simp [hk₁.ne', hsum.ne']; ring

/-! ### Part 2: Four-Subdomain and General `(N + 2)`-Subdomain Scattering System -/

/-- Forward (right-going) wave amplitude in subdomain `j : Fin (N + 2)` given incident amplitude
`inc` in subdomain `0` and unknown vector `v : Fin (2 * (N + 1)) → ℂ`. -/
def forwardAmp {N : ℕ} (inc : ℂ) (v : Fin (2 * (N + 1)) → ℂ) (j : Fin (N + 2)) : ℂ :=
  if h : j.val = 0 then inc else v ⟨2 * j.val - 1, by omega⟩

/-- Backward (left-going) wave amplitude in subdomain `j : Fin (N + 2)` given non-reflective right
boundary condition (`0` in subdomain `N + 1`) and unknown vector `v : Fin (2 * (N + 1)) → ℂ`. -/
def backwardAmp {N : ℕ} (v : Fin (2 * (N + 1)) → ℂ) (j : Fin (N + 2)) : ℂ :=
  if h : j.val < N + 1 then v ⟨2 * j.val, by omega⟩ else 0

@[simp, grind =]
theorem forwardAmp_zero_index {N : ℕ} (inc : ℂ) (v : Fin (2 * (N + 1)) → ℂ) :
    forwardAmp inc v 0 = inc := by simp [forwardAmp]

@[simp, grind =]
theorem forwardAmp_succ {N : ℕ} (inc : ℂ) (v : Fin (2 * (N + 1)) → ℂ) (r : Fin (N + 1)) :
    forwardAmp inc v r.succ = v ⟨2 * r.val + 1, by omega⟩ := by
  simp only [forwardAmp, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  exact congrArg v (Fin.ext (by dsimp; omega))

@[simp, grind =]
theorem backwardAmp_castSucc {N : ℕ} (v : Fin (2 * (N + 1)) → ℂ) (r : Fin (N + 1)) :
    backwardAmp v r.castSucc = v ⟨2 * r.val, by omega⟩ := by
  simp [backwardAmp, Fin.val_castSucc, r.isLt]

@[simp, grind =]
theorem backwardAmp_last {N : ℕ} (v : Fin (2 * (N + 1)) → ℂ) :
    backwardAmp v (Fin.last (N + 1)) = 0 := by simp [backwardAmp]

private theorem forwardAmp_add_zero {N : ℕ} (inc : ℂ) (v : Fin (2 * (N + 1)) → ℂ)
    (j : Fin (N + 2)) :
    forwardAmp inc v j = forwardAmp 0 v j + (if j.val = 0 then inc else 0) := by
  unfold forwardAmp; split_ifs <;> simp

private theorem eq_zero_of_all_amps_zero {N : ℕ} {v : Fin (2 * (N + 1)) → ℂ}
    (hf : ∀ j : Fin (N + 2), forwardAmp 0 v j = 0)
    (hb : ∀ j : Fin (N + 2), backwardAmp v j = 0) : v = 0 := by
  ext ⟨m, hm⟩
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hq : q < N + 1 := by omega
    simpa [backwardAmp, hq] using hb ⟨q, by omega⟩
  · have hq : q < N + 1 := by omega
    rw [← forwardAmp_succ 0 v ⟨q, hq⟩]; exact hf (Fin.succ ⟨q, hq⟩)

/-- Homogeneous `ℂ`-linear map sending an unknown amplitude vector `v : Fin (2 * (N + 1)) → ℂ` to
its `N + 1` interface value jumps (rows `0 .. N`) followed by its `N + 1` scaled derivative jumps
(rows `N + 1 .. 2N + 1`). -/
noncomputable def scatteringLinearMap {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ) :
    (Fin (2 * (N + 1)) → ℂ) →ₗ[ℂ] (Fin (2 * (N + 1)) → ℂ) where
  toFun v idx :=
    if h : idx.val < N + 1 then
      let r : Fin (N + 1) := ⟨idx.val, h⟩
      forwardAmp 0 v r.castSucc * Complex.exp (Complex.I * k r.castSucc * x r) +
        backwardAmp v r.castSucc * Complex.exp (-Complex.I * k r.castSucc * x r) -
        forwardAmp 0 v r.succ * Complex.exp (Complex.I * k r.succ * x r) -
        backwardAmp v r.succ * Complex.exp (-Complex.I * k r.succ * x r)
    else
      let r : Fin (N + 1) := ⟨idx.val - (N + 1), by omega⟩
      k r.castSucc * forwardAmp 0 v r.castSucc * Complex.exp (Complex.I * k r.castSucc * x r) -
        k r.castSucc * backwardAmp v r.castSucc * Complex.exp (-Complex.I * k r.castSucc * x r) -
        k r.succ * forwardAmp 0 v r.succ * Complex.exp (Complex.I * k r.succ * x r) +
        k r.succ * backwardAmp v r.succ * Complex.exp (-Complex.I * k r.succ * x r)
  map_add' u v := by
    ext idx
    have hf : ∀ j, forwardAmp 0 (u + v) j = forwardAmp 0 u j + forwardAmp 0 v j := by
      intro j; unfold forwardAmp; split_ifs <;> simp
    have hb : ∀ j, backwardAmp (u + v) j = backwardAmp u j + backwardAmp v j := by
      intro j; unfold backwardAmp; split_ifs <;> simp
    simp only [Pi.add_apply]; split_ifs with h
    · generalize (⟨idx.val, h⟩ : Fin (N + 1)) = r; simp only [hf, hb]; ring
    · generalize (⟨idx.val - (N + 1), _⟩ : Fin (N + 1)) = r; simp only [hf, hb]; ring
  map_smul' c v := by
    ext idx
    have hf : ∀ j, forwardAmp 0 (c • v) j = c * forwardAmp 0 v j := by
      intro j; unfold forwardAmp; split_ifs <;> simp
    have hb : ∀ j, backwardAmp (c • v) j = c * backwardAmp v j := by
      intro j; unfold backwardAmp; split_ifs <;> simp
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs with h
    · generalize (⟨idx.val, h⟩ : Fin (N + 1)) = r; simp only [hf, hb]; ring
    · generalize (⟨idx.val - (N + 1), _⟩ : Fin (N + 1)) = r; simp only [hf, hb]; ring

/-- The `(2N + 2) × (2N + 2)` complex scattering matrix enforcing continuity of `u` and `∂_x u`
across the `N + 1` interfaces `x` separating `N + 2` piecewise-constant wavenumber subdomains. -/
noncomputable def scatteringMatrix {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ) :
    Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℂ :=
  LinearMap.toMatrix' (scatteringLinearMap k x)

/-- Right-hand side vector of the `(2N + 2) × (2N + 2)` scattering system generated by the unit
incident wave `exp(i k₀ x)` in the leftmost subdomain at the first interface `x₀`. -/
noncomputable def scatteringRHS {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ) :
    Fin (2 * (N + 1)) → ℂ := fun idx ↦
  if idx.val = 0 then -Complex.exp (Complex.I * k 0 * x 0)
  else if idx.val = N + 1 then -(k 0 : ℂ) * Complex.exp (Complex.I * k 0 * x 0)
  else 0

@[simp, grind =]
theorem scatteringMatrix_mulVec {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ)
    (v : Fin (2 * (N + 1)) → ℂ) :
    (scatteringMatrix k x).mulVec v = scatteringLinearMap k x v :=
  LinearMap.toMatrix'_mulVec (scatteringLinearMap k x) v

/-- Matrix-vector equation `(scatteringMatrix k x).mulVec v = scatteringRHS k x` holds if and only
if at every interface `x r`, both the wave value and scaled `x`-derivative are continuous across
subdomains `r` and `r + 1` with unit incident wave `a₀ = 1` and non-reflective `b_{N+1} = 0`. -/
theorem scatteringMatrix_mulVec_eq_rhs_iff {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ)
    (v : Fin (2 * (N + 1)) → ℂ) :
    (scatteringMatrix k x).mulVec v = scatteringRHS k x ↔
      (∀ r : Fin (N + 1),
        forwardAmp 1 v r.castSucc * Complex.exp (Complex.I * k r.castSucc * x r) +
          backwardAmp v r.castSucc * Complex.exp (-Complex.I * k r.castSucc * x r) -
          forwardAmp 1 v r.succ * Complex.exp (Complex.I * k r.succ * x r) -
          backwardAmp v r.succ * Complex.exp (-Complex.I * k r.succ * x r) = 0) ∧
      (∀ r : Fin (N + 1),
        k r.castSucc * forwardAmp 1 v r.castSucc * Complex.exp (Complex.I * k r.castSucc * x r) -
          k r.castSucc * backwardAmp v r.castSucc * Complex.exp (-Complex.I * k r.castSucc * x r) -
          k r.succ * forwardAmp 1 v r.succ * Complex.exp (Complex.I * k r.succ * x r) +
          k r.succ * backwardAmp v r.succ * Complex.exp (-Complex.I * k r.succ * x r) = 0) := by
  rw [scatteringMatrix_mulVec, funext_iff]; constructor
  · intro h; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · have hr := h ⟨r.val, by omega⟩
      have hne : r.val ≠ N + 1 := by omega
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, r.isLt, ↓reduceDIte,
        scatteringRHS, hne, ite_false, Fin.eta] at hr
      rw [forwardAmp_add_zero 1 v r.castSucc, forwardAmp_add_zero 1 v r.succ]
      have hsucc : (r.succ).val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero r)
      simp only [Fin.val_castSucc, hsucc, ite_false, add_zero]
      rcases eq_or_ne r.val 0 with hr0 | hr0
      · obtain rfl : r = 0 := Fin.ext hr0
        simp only [Fin.val_zero, ite_true, Fin.castSucc_zero] at hr ⊢; linear_combination hr
      · simp only [hr0, ite_false, add_zero] at hr ⊢; exact hr
    · have hr := h ⟨N + 1 + r.val, by omega⟩
      have hnotlt : ¬ (N + 1 + r.val < N + 1) := by omega
      have hne0 : N + 1 + r.val ≠ 0 := by omega
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hnotlt, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta, scatteringRHS, hne0, ite_false] at hr
      rw [forwardAmp_add_zero 1 v r.castSucc, forwardAmp_add_zero 1 v r.succ]
      have hsucc : (r.succ).val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero r)
      simp only [Fin.val_castSucc, hsucc, ite_false, add_zero]
      rcases eq_or_ne r.val 0 with hr0 | hr0
      · obtain rfl : r = 0 := Fin.ext hr0
        simp only [Fin.val_zero, add_zero, ite_true, Fin.castSucc_zero] at hr ⊢
        linear_combination hr
      · have hneN : N + 1 + r.val ≠ N + 1 := by omega
        simp only [hr0, hneN, ite_false, add_zero] at hr ⊢; exact hr
  · rintro ⟨hval, hder⟩ ⟨m, hm⟩; by_cases hlt : m < N + 1
    · let r : Fin (N + 1) := ⟨m, hlt⟩
      have hv := hval r; have hneN : m ≠ N + 1 := by omega
      rw [forwardAmp_add_zero 1 v r.castSucc, forwardAmp_add_zero 1 v r.succ] at hv
      have hsucc : (r.succ).val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero r)
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte,
        scatteringRHS, hneN, ite_false]
      simp only [Fin.val_castSucc, hsucc, ite_false, add_zero] at hv
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [r, ite_true, Fin.mk_zero, Fin.castSucc_zero] at hv ⊢; linear_combination hv
      · simp only [r, hm0, ite_false, add_zero] at hv ⊢; exact hv
    · let r : Fin (N + 1) := ⟨m - (N + 1), by omega⟩
      have hd := hder r; have hne0 : m ≠ 0 := by omega
      rw [forwardAmp_add_zero 1 v r.castSucc, forwardAmp_add_zero 1 v r.succ] at hd
      have hsucc : (r.succ).val ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero r)
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hlt, ↓reduceDIte,
        scatteringRHS, hne0, ite_false]
      simp only [Fin.val_castSucc, hsucc, ite_false, add_zero] at hd
      rcases eq_or_ne m (N + 1) with rfl | hmN
      · simp only [r, Nat.sub_self, ite_true, Fin.mk_zero, Fin.castSucc_zero] at hd ⊢
        linear_combination hd
      · have hr0 : r.val ≠ 0 := by dsimp [r]; omega
        simp only [hr0, hmN, ite_false, add_zero] at hd ⊢; exact hd

/-- Explicit verification of the `6 × 6` four-subdomain (`N = 2`, `m = 4`) linear system in
unknowns `(c 0, c 1, c 2, c 3, c 4, c 5) = (c₂, c₃, c₄, c₅, c₆, c₇)` with `c₁ = 1` and `c₈ = 0`
across three interfaces `x 0, x 1, x 2`. -/
theorem fourDomain_scatteringSystem_iff (k : Fin 4 → ℝ) (x : Fin 3 → ℝ) (c : Fin 6 → ℂ) :
    (scatteringMatrix (N := 2) k x).mulVec c = scatteringRHS (N := 2) k x ↔
      (Complex.exp (Complex.I * k 0 * x 0) + c 0 * Complex.exp (-Complex.I * k 0 * x 0) -
        c 1 * Complex.exp (Complex.I * k 1 * x 0) - c 2 * Complex.exp (-Complex.I * k 1 * x 0) =
        0) ∧
      (c 1 * Complex.exp (Complex.I * k 1 * x 1) + c 2 * Complex.exp (-Complex.I * k 1 * x 1) -
        c 3 * Complex.exp (Complex.I * k 2 * x 1) - c 4 * Complex.exp (-Complex.I * k 2 * x 1) =
        0) ∧
      (c 3 * Complex.exp (Complex.I * k 2 * x 2) + c 4 * Complex.exp (-Complex.I * k 2 * x 2) -
        c 5 * Complex.exp (Complex.I * k 3 * x 2) = 0) ∧
      (k 0 * Complex.exp (Complex.I * k 0 * x 0) -
        k 0 * c 0 * Complex.exp (-Complex.I * k 0 * x 0) -
        k 1 * c 1 * Complex.exp (Complex.I * k 1 * x 0) +
        k 1 * c 2 * Complex.exp (-Complex.I * k 1 * x 0) = 0) ∧
      (k 1 * c 1 * Complex.exp (Complex.I * k 1 * x 1) -
        k 1 * c 2 * Complex.exp (-Complex.I * k 1 * x 1) -
        k 2 * c 3 * Complex.exp (Complex.I * k 2 * x 1) +
        k 2 * c 4 * Complex.exp (-Complex.I * k 2 * x 1) = 0) ∧
      (k 2 * c 3 * Complex.exp (Complex.I * k 2 * x 2) -
        k 2 * c 4 * Complex.exp (-Complex.I * k 2 * x 2) -
        k 3 * c 5 * Complex.exp (Complex.I * k 3 * x 2) = 0) := by
  rw [scatteringMatrix_mulVec_eq_rhs_iff]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; dsimp [forwardAmp, backwardAmp]
  simp only [one_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero]; tauto

private theorem wronskian_current_identity (κ x₀ : ℝ) (α β : ℂ) :
    ((starRingEnd ℂ (wave1D κ α β x₀)) * wave1DDeriv κ α β x₀).im = κ * (‖α‖ ^ 2 - ‖β‖ ^ 2) := by
  let p : ℂ := α * Complex.exp (Complex.I * κ * x₀)
  let q : ℂ := β * Complex.exp (-Complex.I * κ * x₀)
  rw [show wave1D κ α β x₀ = p + q from rfl,
    show wave1DDeriv κ α β x₀ = Complex.I * κ * (p - q) by unfold wave1DDeriv p q; ring]
  have him : ((starRingEnd ℂ (p + q)) * (Complex.I * κ * (p - q))).im =
      κ * (Complex.normSq p - Complex.normSq q) := by
    simp only [map_add, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]; ring
  rw [him, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hp_norm : ‖Complex.exp (Complex.I * κ * x₀)‖ = 1 := by
    rw [show Complex.I * (κ : ℂ) * (x₀ : ℂ) = ((κ * x₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (κ * x₀)
  have hq_norm : ‖Complex.exp (-Complex.I * κ * x₀)‖ = 1 := by
    rw [show -Complex.I * (κ : ℂ) * (x₀ : ℂ) = ((-(κ * x₀) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-(κ * x₀))
  simp only [p, q, norm_mul, hp_norm, hq_norm, mul_one]

private theorem current_eq_zero_slab {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ)
    (a b : Fin (N + 2) → ℂ)
    (hv : ∀ r : Fin (N + 1), wave1D (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
      wave1D (k r.succ) (a r.succ) (b r.succ) (x r))
    (hd : ∀ r : Fin (N + 1), wave1DDeriv (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
      wave1DDeriv (k r.succ) (a r.succ) (b r.succ) (x r)) :
    ∀ j : Fin (N + 2), k j * (‖a j‖ ^ 2 - ‖b j‖ ^ 2) = k 0 * (‖a 0‖ ^ 2 - ‖b 0‖ ^ 2) :=
  Fin.induction rfl fun r ih ↦ (by
    rw [← wronskian_current_identity (k r.castSucc) (x r),
      ← wronskian_current_identity (k r.succ) (x r), hv r, hd r] :
    k r.castSucc * (‖a r.castSucc‖ ^ 2 - ‖b r.castSucc‖ ^ 2) =
      k r.succ * (‖a r.succ‖ ^ 2 - ‖b r.succ‖ ^ 2)).symm.trans ih

/-- Universal invertibility of the `(2N + 2) × (2N + 2)` multi-subdomain scattering matrix: for
every `N : ℕ`, all positive wavenumbers `k : Fin (N + 2) → ℝ`, and all interface locations
`x : Fin (N + 1) → ℝ`, `scatteringMatrix k x` is invertible (`IsUnit`). -/
theorem isUnit_scatteringMatrix {N : ℕ} {k : Fin (N + 2) → ℝ} (hk : ∀ i, 0 < k i)
    (x : Fin (N + 1) → ℝ) : IsUnit (scatteringMatrix k x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ v : Fin (2 * (N + 1)) → ℂ, (scatteringMatrix k x).mulVec v = 0 → v = 0 := by
    intro v hv0; rw [scatteringMatrix_mulVec] at hv0
    let a : Fin (N + 2) → ℂ := forwardAmp 0 v
    let b : Fin (N + 2) → ℂ := backwardAmp v
    have hval : ∀ r : Fin (N + 1), wave1D (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
        wave1D (k r.succ) (a r.succ) (b r.succ) (x r) := fun r ↦ by
      have hr := congr_fun hv0 ⟨r.val, by omega⟩
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, r.isLt, ↓reduceDIte,
        Pi.zero_apply, Fin.eta] at hr; unfold wave1D a b; linear_combination hr
    have hder : ∀ r : Fin (N + 1),
        wave1DDeriv (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
          wave1DDeriv (k r.succ) (a r.succ) (b r.succ) (x r) := fun r ↦ by
      have hr := congr_fun hv0 ⟨N + 1 + r.val, by omega⟩
      have hnotlt : ¬ (N + 1 + r.val < N + 1) := by omega
      simp only [scatteringLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hnotlt, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta, Pi.zero_apply] at hr
      unfold wave1DDeriv a b; linear_combination Complex.I * hr
    have hcurr := current_eq_zero_slab k x a b hval hder (Fin.last (N + 1))
    have ha0 : a 0 = 0 := by simp [a]
    have hblast : b (Fin.last (N + 1)) = 0 := by simp [b]
    rw [ha0, hblast, norm_zero, zero_pow two_ne_zero, sub_zero, zero_sub, mul_neg] at hcurr
    have hb0_prod : k 0 * ‖b 0‖ ^ 2 = 0 := by
      linarith [mul_nonneg (hk (Fin.last (N + 1))).le (sq_nonneg ‖a (Fin.last (N + 1))‖),
        mul_nonneg (hk 0).le (sq_nonneg ‖b 0‖)]
    have hb0 : b 0 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb0_prod).resolve_left (hk 0).ne'))
    have hall : ∀ j : Fin (N + 2), a j = 0 ∧ b j = 0 := by
      refine Fin.induction ⟨ha0, hb0⟩ fun r ⟨har, hbr⟩ ↦ ?_
      have hv_r := hval r; have hd_r := hder r
      rw [har, hbr, show wave1D (k r.castSucc) 0 0 (x r) = 0 by simp [wave1D]] at hv_r
      rw [har, hbr, show wave1DDeriv (k r.castSucc) 0 0 (x r) = 0 by simp [wave1DDeriv]] at hd_r
      let p := a r.succ * Complex.exp (Complex.I * k r.succ * x r)
      let q := b r.succ * Complex.exp (-Complex.I * k r.succ * x r)
      have hpq_sum : p + q = 0 := hv_r.symm
      have hpq_diff : p - q = 0 := by
        apply mul_left_cancel₀
          (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hk r.succ).ne'))
        rw [show Complex.I * (k r.succ : ℂ) * (p - q) =
          wave1DDeriv (k r.succ) (a r.succ) (b r.succ) (x r) by unfold wave1DDeriv p q; ring,
          hd_r.symm, mul_zero]
      have hp0 : p = 0 := by linear_combination (1 / 2 : ℂ) * hpq_sum + (1 / 2 : ℂ) * hpq_diff
      have hq0 : q = 0 := by linear_combination (1 / 2 : ℂ) * hpq_sum - (1 / 2 : ℂ) * hpq_diff
      exact ⟨(mul_eq_zero.mp hp0).resolve_right (Complex.exp_ne_zero _),
        (mul_eq_zero.mp hq0).resolve_right (Complex.exp_ne_zero _)⟩
    exact eq_zero_of_all_amps_zero (fun j ↦ (hall j).1) (fun j ↦ (hall j).2)
  exact fun u v huv ↦ sub_eq_zero.mp (hker (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))

/-- Universal existence and uniqueness of the `(2N + 2)`-component scattering amplitude vector for
every `N : ℕ`, all positive wavenumbers `k : Fin (N + 2) → ℝ`, and all `x : Fin (N + 1) → ℝ`. -/
theorem existsUnique_scattering_amplitudes {N : ℕ} {k : Fin (N + 2) → ℝ} (hk : ∀ i, 0 < k i)
    (x : Fin (N + 1) → ℝ) :
    ∃! v : Fin (2 * (N + 1)) → ℂ, (scatteringMatrix k x).mulVec v = scatteringRHS k x := by
  have hu : IsUnit (scatteringMatrix k x) := isUnit_scatteringMatrix hk x
  obtain ⟨v, hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu) (scatteringRHS k x)
  exact ⟨v, hv, fun w hw ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hw.trans hv.symm)⟩

/-- Conservation of acoustic energy flux across `(N + 2)` piecewise-constant wavenumber slabs. -/
theorem multiDomain_flux_conservation {N : ℕ} {k : Fin (N + 2) → ℝ} (hk : ∀ i, 0 < k i)
    {x : Fin (N + 1) → ℝ} {v : Fin (2 * (N + 1)) → ℂ}
    (hv : (scatteringMatrix k x).mulVec v = scatteringRHS k x) :
    ‖backwardAmp v 0‖ ^ 2 +
      (k (Fin.last (N + 1)) / k 0) * ‖forwardAmp 1 v (Fin.last (N + 1))‖ ^ 2 = 1 := by
  obtain ⟨hval, hder⟩ := (scatteringMatrix_mulVec_eq_rhs_iff k x v).mp hv
  have hcurr := current_eq_zero_slab k x (forwardAmp 1 v) (backwardAmp v)
    (fun r ↦ by unfold wave1D; linear_combination hval r)
    (fun r ↦ by unfold wave1DDeriv; linear_combination Complex.I * hder r) (Fin.last (N + 1))
  simp only [forwardAmp_zero_index, norm_one, one_pow, backwardAmp_last, norm_zero,
    zero_pow two_ne_zero, sub_zero] at hcurr
  field_simp [(hk 0).ne']; linarith

/-- Benchmark four-subdomain wavenumbers `(3, 5, 13, 20)`. -/
def table8Wavenumbers : Fin 4 → ℝ := ![3, 5, 13, 20]

/-- Definitional unfolding of `table8Wavenumbers`. -/
theorem table8Wavenumbers_def : table8Wavenumbers = ![3, 5, 13, 20] := rfl

/-- Unique solvability of the `6 × 6` four-subdomain scattering system at `![3, 5, 13, 20]`. -/
theorem existsUnique_table8_scattering (x : Fin 3 → ℝ) :
    IsUnit (scatteringMatrix (N := 2) table8Wavenumbers x) ∧
      ∃! c : Fin 6 → ℂ, (scatteringMatrix (N := 2) table8Wavenumbers x).mulVec c =
        scatteringRHS (N := 2) table8Wavenumbers x := by
  have hk : ∀ i : Fin 4, 0 < table8Wavenumbers i := fun i ↦ by
    fin_cases i <;> norm_num [table8Wavenumbers]
  exact ⟨isUnit_scatteringMatrix hk x, existsUnique_scattering_amplitudes hk x⟩

/-- Subdomain index selector partitioning `ℝ` along interfaces `x : Fin (N + 1) → ℝ`. -/
noncomputable def multiDomainRegion : {N : ℕ} → (Fin (N + 1) → ℝ) → ℝ → Fin (N + 2)
  | 0, x, s => if s ≤ x 0 then 0 else 1
  | N + 1, x, s =>
      if s ≤ x 0 then 0 else (multiDomainRegion (fun i : Fin (N + 1) ↦ x i.succ) s).succ

private theorem multiDomainRegion_of_le_zero {N : ℕ} (x : Fin (N + 1) → ℝ) {s : ℝ}
    (hs : s ≤ x 0) : multiDomainRegion x s = 0 := by cases N <;> simp [multiDomainRegion, hs]

/-- Pasted 2D multi-subdomain wave field on `ℝ²` for wavenumbers `k`, interfaces `x`, and `v`. -/
noncomputable def multiDomainWave {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ)
    (v : Fin (2 * (N + 1)) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let j := multiDomainRegion x (p 0)
  forwardAmp 1 v j * Complex.exp (Complex.I * k j * p 0) +
    backwardAmp v j * Complex.exp (-Complex.I * k j * p 0)

private theorem multiDomainWave_eq_wave1D {N : ℕ} (k : Fin (N + 2) → ℝ) (x : Fin (N + 1) → ℝ)
    (v : Fin (2 * (N + 1)) → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    multiDomainWave k x v p =
      let j := multiDomainRegion x (p 0)
      wave1D (k j) (forwardAmp 1 v j) (backwardAmp v j) (p 0) := rfl

/-- Open vertical strip `Ω_j ⊂ ℝ²` for subdomain `j : Fin (N + 2)` delimited by interfaces `x`. -/
def subdomainStrip {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N + 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  if hj0 : j.val = 0 then {p | p 0 < x 0}
  else if hjn : j.val < N + 1 then {p | x ⟨j.val - 1, by omega⟩ < p 0 ∧ p 0 < x ⟨j.val, hjn⟩}
  else {p | x (Fin.last N) < p 0}

private theorem isOpen_subdomainStrip {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N + 2)) :
    IsOpen (subdomainStrip x j) := by
  unfold subdomainStrip; split_ifs
  · exact isOpen_lt (coordProj 0).continuous continuous_const
  · exact (isOpen_lt continuous_const (coordProj 0).continuous).inter
      (isOpen_lt (coordProj 0).continuous continuous_const)
  · exact isOpen_lt continuous_const (coordProj 0).continuous

private theorem multiDomainRegion_eq_on_strip :
    ∀ {N : ℕ} {x : Fin (N + 1) → ℝ}, StrictMono x → ∀ (j : Fin (N + 2))
      {p : EuclideanSpace ℝ (Fin 2)}, p ∈ subdomainStrip x j →
      multiDomainRegion x (p 0) = j
  | 0, x, _, j, p, hp => by
    fin_cases j
    · have hp' : p 0 < x 0 := by simpa [subdomainStrip] using hp
      simp [multiDomainRegion, hp'.le]
    · have hp' : x 0 < p 0 := by simpa [subdomainStrip] using hp
      simp [multiDomainRegion, not_le.mpr hp']
  | N + 1, x, hx, j, p, hp => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have hp' : p 0 < x 0 := by simpa [subdomainStrip] using hp
      simp [multiDomainRegion, hp'.le]
    · have hx_tail : StrictMono (fun i : Fin (N + 1) ↦ x i.succ) :=
        fun a b hab ↦ hx (Fin.succ_lt_succ_iff.mpr hab)
      have hp_gt0 : x 0 < p 0 := by
        unfold subdomainStrip at hp; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte] at hp
        split_ifs at hp with hlt
        · have hle : x 0 ≤ x ⟨j'.val, by omega⟩ := by
            rcases Nat.eq_zero_or_pos j'.val with hj0 | hjpos
            · rw [show (⟨j'.val, by omega⟩ : Fin (N + 2)) = 0 from Fin.ext hj0]
            · exact (hx (show (0 : Fin (N + 2)) < ⟨j'.val, by omega⟩ from hjpos)).le
          exact hle.trans_lt hp.1
        · exact (hx (show (0 : Fin (N + 2)) < Fin.last (N + 1) from Nat.succ_pos _)).trans hp
      have hp_tail : p ∈ subdomainStrip (fun i : Fin (N + 1) ↦ x i.succ) j' := by
        unfold subdomainStrip at hp ⊢
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hp
        split_ifs with hj'0 hj'n
        · have hlt : j'.val + 1 < N + 2 := by omega
          simp only [hlt, ↓reduceDIte] at hp
          have h1 : (⟨j'.val + 1, hlt⟩ : Fin (N + 2)) = (0 : Fin (N + 1)).succ := by
            ext; simp [hj'0]
          simpa [h1] using hp.2
        · have hlt : j'.val + 1 < N + 2 := by omega
          simp only [hlt, ↓reduceDIte] at hp
          exact ⟨by convert hp.1 using 2; ext; simp; omega, by convert hp.2 using 2; ext; simp⟩
        · have hnot : ¬ (j'.val + 1 < N + 2) := by omega
          simp only [hnot, ↓reduceDIte] at hp; simpa [Fin.succ_last] using hp
      simp [multiDomainRegion, not_le.mpr hp_gt0, multiDomainRegion_eq_on_strip hx_tail j' hp_tail]

private theorem contDiff_one_multiDomain1D :
    ∀ {N : ℕ} (k : Fin (N + 2) → ℝ) {x : Fin (N + 1) → ℝ}, StrictMono x →
      ∀ (a b : Fin (N + 2) → ℂ),
      (∀ r : Fin (N + 1), wave1D (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
        wave1D (k r.succ) (a r.succ) (b r.succ) (x r)) →
      (∀ r : Fin (N + 1), wave1DDeriv (k r.castSucc) (a r.castSucc) (b r.castSucc) (x r) =
        wave1DDeriv (k r.succ) (a r.succ) (b r.succ) (x r)) →
      ContDiff ℝ 1 (fun s : ℝ ↦
        let j := multiDomainRegion x s
        wave1D (k j) (a j) (b j) s)
  | 0, k, x, _, a, b, hv, hd => by
    have hfun : (fun s : ℝ ↦
        let j := multiDomainRegion x s
        wave1D (k j) (a j) (b j) s) =
        fun s : ℝ ↦ if s ≤ x 0 then wave1D (k 0) (a 0) (b 0) s else wave1D (k 1) (a 1) (b 1) s := by
      ext s; dsimp [multiDomainRegion]; split_ifs <;> rfl
    rw [hfun]
    refine contDiff_one_if_le (contDiff_wave1D _ _ _) (contDiff_wave1D _ _ _) (hv 0) ?_
    rw [deriv_wave1D, deriv_wave1D]; exact hd 0
  | N + 1, k, x, hx, a, b, hv, hd => by
    let k' : Fin (N + 2) → ℝ := fun i ↦ k i.succ
    let x' : Fin (N + 1) → ℝ := fun i ↦ x i.succ
    let a' : Fin (N + 2) → ℂ := fun i ↦ a i.succ
    let b' : Fin (N + 2) → ℂ := fun i ↦ b i.succ
    have hx' : StrictMono x' := fun i j hij ↦ hx (Fin.succ_lt_succ_iff.mpr hij)
    have hv' : ∀ r : Fin (N + 1), wave1D (k' r.castSucc) (a' r.castSucc) (b' r.castSucc) (x' r) =
        wave1D (k' r.succ) (a' r.succ) (b' r.succ) (x' r) := fun r ↦ by
      simpa only [k', x', a', b', Fin.castSucc_succ] using hv r.succ
    have hd' : ∀ r : Fin (N + 1),
        wave1DDeriv (k' r.castSucc) (a' r.castSucc) (b' r.castSucc) (x' r) =
          wave1DDeriv (k' r.succ) (a' r.succ) (b' r.succ) (x' r) := fun r ↦ by
      simpa only [k', x', a', b', Fin.castSucc_succ] using hd r.succ
    let F_tail : ℝ → ℂ := fun s ↦
      let j := multiDomainRegion x' s
      wave1D (k' j) (a' j) (b' j) s
    have hC1_tail : ContDiff ℝ 1 F_tail := contDiff_one_multiDomain1D k' hx' a' b' hv' hd'
    have hfun : (fun s : ℝ ↦
        let j := multiDomainRegion x s
        wave1D (k j) (a j) (b j) s) =
        fun s : ℝ ↦ if s ≤ x 0 then wave1D (k 0) (a 0) (b 0) s else F_tail s := by
      ext s; dsimp [multiDomainRegion, F_tail, k', a', b', x']; split_ifs <;> rfl
    rw [hfun]
    have hloc : F_tail =ᶠ[𝓝 (x 0)] wave1D (k 1) (a 1) (b 1) := by
      filter_upwards [gt_mem_nhds (hx Fin.zero_lt_one)] with s hs
      simp [F_tail, multiDomainRegion_of_le_zero x' hs.le, k', a', b']
    refine contDiff_one_if_le (contDiff_wave1D _ _ _) hC1_tail
      (by rw [hloc.eq_of_nhds]; exact hv 0) ?_
    rw [hloc.deriv_eq, deriv_wave1D, deriv_wave1D]; exact hd 0

/-- When the interfaces `x : Fin (N + 1) → ℝ` are strictly increasing and `v` solves the
multi-subdomain scattering system, `multiDomainWave k x v` is globally `ContDiff ℝ 1` on `ℝ²`. -/
theorem contDiff_one_multiDomainWave {N : ℕ} (k : Fin (N + 2) → ℝ) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {v : Fin (2 * (N + 1)) → ℂ}
    (hv : (scatteringMatrix k x).mulVec v = scatteringRHS k x) :
    ContDiff ℝ 1 (multiDomainWave k x v) := by
  obtain ⟨hval, hder⟩ := (scatteringMatrix_mulVec_eq_rhs_iff k x v).mp hv
  have h1D := contDiff_one_multiDomain1D k hx (forwardAmp 1 v) (backwardAmp v)
    (fun r ↦ by unfold wave1D; linear_combination hval r)
    (fun r ↦ by unfold wave1DDeriv; linear_combination Complex.I * hder r)
  have heq : multiDomainWave k x v =
      (fun s ↦
        let j := multiDomainRegion x s
        wave1D (k j) (forwardAmp 1 v j) (backwardAmp v j) s) ∘ coordProj 0 := by ext p; rfl
  exact heq ▸ h1D.comp (coordProj 0).contDiff

/-- When `StrictMono x`, `multiDomainWave k x v` satisfies the homogeneous Helmholtz equation
`Δ u p + (k j)² u p = 0` on every open subdomain strip `subdomainStrip x j`. -/
theorem laplacian_multiDomainWave_on_strip {N : ℕ} (k : Fin (N + 2) → ℝ) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (v : Fin (2 * (N + 1)) → ℂ) (j : Fin (N + 2))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ subdomainStrip x j) :
    Δ (multiDomainWave k x v) p + (k j : ℂ) ^ 2 * multiDomainWave k x v p = 0 := by
  have heq : multiDomainWave k x v =ᶠ[𝓝 p]
      fun q ↦ wave1D (k j) (forwardAmp 1 v j) (backwardAmp v j) (q 0) := by
    filter_upwards [(isOpen_subdomainStrip x j).mem_nhds hp] with q hq
    rw [multiDomainWave_eq_wave1D]; dsimp only
    rw [multiDomainRegion_eq_on_strip hx j hq]
  rw [(laplacian_congr_nhds heq).eq_of_nhds, laplacian_wave1D_proj, multiDomainWave_eq_wave1D]
  dsimp only; rw [multiDomainRegion_eq_on_strip hx j hp]; ring

/-! ### Part 3: Benchmark Test Functions and Dyadic Self-Convergence Metric -/

/-- Diagonal plane-wave benchmark solution `u(x, y) = exp(i (k / √2) (x + y))` on `ℝ²`. -/
noncomputable def diagonalPlaneWave (k : ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (k / Real.sqrt 2) * (p 0 + p 1))

theorem diagonalPlaneWave_def (k : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    diagonalPlaneWave k p = Complex.exp (Complex.I * (k / Real.sqrt 2) * (p 0 + p 1)) := rfl

/-- `diagonalPlaneWave k` is infinitely differentiable (`C^∞`) on `ℝ²`. -/
theorem contDiff_diagonalPlaneWave (k : ℂ) : ContDiff ℝ ∞ (diagonalPlaneWave k) := by
  have heq : diagonalPlaneWave k = fun p ↦
      Complex.exp (Complex.I * (k / Real.sqrt 2) *
        Complex.ofRealCLM (coordProj 0 p + coordProj 1 p)) := by ext p; simp [diagonalPlaneWave]
  rw [heq]
  have h0 := (coordProj 0).contDiff (n := (∞ : WithTop ℕ∞))
  have h1 := (coordProj 1).contDiff (n := (∞ : WithTop ℕ∞))
  have hc := Complex.ofRealCLM.contDiff (n := (∞ : WithTop ℕ∞))
  fun_prop

/-- `diagonalPlaneWave k` satisfies the homogeneous Helmholtz equation `Δ u + k² u = 0` everywhere
on `ℝ²`. -/
theorem laplacian_diagonalPlaneWave (k : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (diagonalPlaneWave k) p + k ^ 2 * diagonalPlaneWave k p = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := coordProj 0 + coordProj 1
  let α : ℂ := Complex.I * (k / Real.sqrt 2)
  let g : ℝ → ℂ := fun t ↦ Complex.exp (α * t)
  let g' : ℝ → ℂ := fun t ↦ α * Complex.exp (α * t)
  let g'' : ℝ → ℂ := fun t ↦ α ^ 2 * Complex.exp (α * t)
  have hg' : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦ by
    convert (hasDerivAt_cexp_linear α t).const_mul α using 1; dsimp [g'']; ring
  have hfun : diagonalPlaneWave k = fun q ↦ g (L q) := by ext q; simp [diagonalPlaneWave, g, α, L]
  rw [hfun, laplacian_comp_clm L (hasDerivAt_cexp_linear α) hg' p]
  have hb0 : L (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp [L, coordProj]
  have hb1 : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by simp [L, coordProj]
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
  have hα2 : α ^ 2 = -(k ^ 2 / 2) := by dsimp [α]; rw [mul_pow, Complex.I_sq, div_pow, hsq2]; ring
  rw [hb0, hb1]; norm_num [g'', g, hα2]; ring

/-! ### Erratum #4: Bump Source Disproof and `C^∞` Repair -/

/-- The bump source function printed with cutoff threshold `x² + y² < 1 / 2` and denominator
`1 / 4 - (x² + y²)`. -/
noncomputable def printedBumpSource (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p 0 ^ 2 + p 1 ^ 2 < 1 / 2 then Real.exp (-1 / (1 / 4 - (p 0 ^ 2 + p 1 ^ 2))) else 0

/-- `printedBumpSource` is not bounded above on the open base subdomain `(-1, 1)²`: for every real
bound `B`, there exists `p` strictly inside `(-1, 1)²` with `B < printedBumpSource p`. -/
theorem printedBumpSource_unbounded_on_unitSquare (B : ℝ) :
    ∃ p : EuclideanSpace ℝ (Fin 2), |p 0| < 1 ∧ |p 1| < 1 ∧ B < printedBumpSource p := by
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 8) (1 / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (2 * M) := min_le_right _ _
  let s : ℝ := 1 / 4 + δ
  have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
  have hs_lt_half : s < 1 / 2 := by dsimp [s]; linarith
  let p : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt s, 0]
  refine ⟨p, ?_, by simp [p], ?_⟩
  · rw [show p 0 = Real.sqrt s by simp [p], abs_of_nonneg (Real.sqrt_nonneg s)]
    calc Real.sqrt s < Real.sqrt 1 := Real.sqrt_lt_sqrt hs_nonneg (by dsimp [s]; linarith)
      _ = 1 := Real.sqrt_one
  · have hnorm : p 0 ^ 2 + p 1 ^ 2 = s := by simp [p, Real.sq_sqrt hs_nonneg]
    have hval : printedBumpSource p = Real.exp (1 / δ) := by
      unfold printedBumpSource; rw [hnorm]; split_ifs with hif
      · congr 1; rw [show 1 / 4 - s = -δ by dsimp [s]; ring]; ring
      · exact absurd hs_lt_half hif
    rw [hval]
    have hinv : 2 * M ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith [(le_div_iff₀ (by positivity : 0 < 2 * M)).mp hδ_le2]
    have hBM : B < 2 * M := by dsimp [M]; linarith [le_max_left B 0]
    linarith [Real.add_one_le_exp (1 / δ)]

private theorem tendsto_xAxis_sqrt (c a : ℝ) :
    Tendsto (fun n : ℕ ↦ xAxisEmbed (Real.sqrt (c + a * (1 / ((n : ℝ) + 1)))))
      atTop (𝓝 !₂[Real.sqrt c, 0]) := by
  have harg : Tendsto (fun n : ℕ ↦ c + a * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a)
  have hpt : xAxisEmbed (Real.sqrt c) = !₂[Real.sqrt c, 0] := by ext i; fin_cases i <;> simp
  exact hpt ▸ (xAxisEmbed.continuous.tendsto (Real.sqrt c)).comp
    ((Real.continuous_sqrt.tendsto c).comp harg)

/-- `printedBumpSource` is not continuous at `(1 / 2, 0)` inside `(-1, 1)²`. -/
theorem not_continuousAt_printedBumpSource_half :
    ¬ ContinuousAt printedBumpSource !₂[(1 / 2 : ℝ), 0] := by
  intro hcont
  let step : ℕ → ℝ := fun n ↦ (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ xAxisEmbed (Real.sqrt (1 / 4 + step n))
  have hsqrt : Real.sqrt (1 / 4) = (1 / 2 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htend_seq : Tendsto seq atTop (𝓝 !₂[(1 / 2 : ℝ), 0]) := hsqrt ▸ tendsto_xAxis_sqrt _ _
  let L := printedBumpSource !₂[(1 / 2 : ℝ), 0]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hcont.tendsto.comp htend_seq).eventually (gt_mem_nhds (lt_add_one L)))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (L + 1) (N : ℝ))
  have hlt_bound : printedBumpSource (seq m) < L + 1 :=
    hN m (Nat.cast_le.mp ((le_max_right (L + 1) (N : ℝ)).trans hm.le))
  have hmL : L + 1 < (m : ℝ) := (le_max_left (L + 1) (N : ℝ)).trans_lt hm
  have hs_pos : 0 ≤ (1 / 4 : ℝ) + step m := by dsimp [step]; positivity
  have hs_lt : (1 / 4 : ℝ) + step m < 1 / 2 := by
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    dsimp [step]; linarith
  have hnorm : (seq m) 0 ^ 2 + (seq m) 1 ^ 2 = 1 / 4 + step m := by
    dsimp [seq]; rw [xAxisEmbed_apply_zero, xAxisEmbed_apply_one, Real.sq_sqrt hs_pos]; ring
  have hseq_val : printedBumpSource (seq m) = Real.exp (8 * ((m : ℝ) + 1)) := by
    unfold printedBumpSource; rw [hnorm]; split_ifs with hif
    · congr 1; dsimp [step]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
    · exact absurd hs_lt hif
  rw [hseq_val] at hlt_bound
  linarith [Real.add_one_le_exp (8 * ((m : ℝ) + 1)), Nat.cast_nonneg (α := ℝ) m]

/-- `printedBumpSource` is also not continuous at `(1 / √2, 0)` inside `(-1, 1)²`. -/
theorem not_continuousAt_printedBumpSource_inv_sqrt_two :
    ¬ ContinuousAt printedBumpSource !₂[1 / Real.sqrt 2, 0] := by
  intro hcont
  let step : ℕ → ℝ := fun n ↦ (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ xAxisEmbed (Real.sqrt (1 / 2 - step n))
  have hsqrt : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have htend_seq : Tendsto seq atTop (𝓝 !₂[1 / Real.sqrt 2, 0]) := by
    have h := tendsto_xAxis_sqrt (1 / 2) (-(1 / 8))
    rw [hsqrt] at h; exact h.congr fun n ↦ by dsimp [seq, step]; ring_nf
  have hval_lim : printedBumpSource !₂[1 / Real.sqrt 2, 0] = 0 := by
    unfold printedBumpSource
    have hcoord : (!₂[1 / Real.sqrt 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (!₂[1 / Real.sqrt 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 / 2 := by
      simp [Real.sq_sqrt zero_le_two]
    rw [hcoord]; split_ifs with hlt <;> [exact absurd hlt (lt_irrefl _); rfl]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hval_lim ▸ hcont.tendsto.comp htend_seq).eventually (gt_mem_nhds zero_lt_one))
  have hlt1 : printedBumpSource (seq N) < 1 := hN N le_rfl
  have hstep_le : step N ≤ 1 / 8 := by
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    dsimp [step]; linarith
  have hs_pos : 0 ≤ (1 / 2 : ℝ) - step N := by linarith
  have hs_lt : (1 / 2 : ℝ) - step N < 1 / 2 := by
    have : 0 < step N := by dsimp [step]; positivity
    linarith
  have hnorm : (seq N) 0 ^ 2 + (seq N) 1 ^ 2 = 1 / 2 - step N := by
    dsimp [seq]; rw [xAxisEmbed_apply_zero, xAxisEmbed_apply_one, Real.sq_sqrt hs_pos]; ring
  have hge1 : 1 ≤ printedBumpSource (seq N) := by
    unfold printedBumpSource; rw [hnorm]; split_ifs with hif
    · refine Real.one_le_exp ?_; rw [neg_div, neg_nonneg]
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    · exact absurd hs_lt hif
  linarith

/-- Repaired smooth radial bump source function supported on the disk `x² + y² < 1 / 4` (radius
`1 / 2`), matching the zero locus of `1 / 4 - (x² + y²)`. -/
noncomputable def repairedBumpSource (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p 0 ^ 2 + p 1 ^ 2 < 1 / 4 then Real.exp (-1 / (1 / 4 - (p 0 ^ 2 + p 1 ^ 2))) else 0

theorem repairedBumpSource_def (p : EuclideanSpace ℝ (Fin 2)) :
    repairedBumpSource p = if p 0 ^ 2 + p 1 ^ 2 < 1 / 4 then
      Real.exp (-1 / (1 / 4 - (p 0 ^ 2 + p 1 ^ 2))) else 0 := rfl

private theorem repairedBumpSource_eq_expNegInvGlue (p : EuclideanSpace ℝ (Fin 2)) :
    repairedBumpSource p = expNegInvGlue (1 / 4 - (p 0 ^ 2 + p 1 ^ 2)) := by
  unfold repairedBumpSource expNegInvGlue; split_ifs with h1 h2
  · linarith
  · congr 1; ring
  · rfl
  · linarith

private theorem norm_sq_eq_coords (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- `repairedBumpSource` is everywhere nonnegative on `ℝ²`. -/
theorem repairedBumpSource_nonneg (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ repairedBumpSource p := by
  rw [repairedBumpSource_eq_expNegInvGlue]; exact expNegInvGlue.nonneg _

@[simp, grind =]
theorem repairedBumpSource_zero : repairedBumpSource 0 = Real.exp (-4) := by
  unfold repairedBumpSource; norm_num

/-- `repairedBumpSource` is bounded above everywhere on `ℝ²` by `exp(-4)`, achieved at `p = 0`. -/
theorem repairedBumpSource_le_exp_neg_four (p : EuclideanSpace ℝ (Fin 2)) :
    repairedBumpSource p ≤ Real.exp (-4) := by
  rw [repairedBumpSource_eq_expNegInvGlue]
  exact (expNegInvGlue.monotone (by linarith [sq_nonneg (p 0), sq_nonneg (p 1)] :
    1 / 4 - (p 0 ^ 2 + p 1 ^ 2) ≤ 1 / 4)).trans_eq (by unfold expNegInvGlue; norm_num)

/-- `repairedBumpSource p = 0` whenever `1 / 4 ≤ ‖p‖²`. -/
theorem repairedBumpSource_eq_zero_of_quarter_le_norm_sq {p : EuclideanSpace ℝ (Fin 2)}
    (hp : 1 / 4 ≤ ‖p‖ ^ 2) : repairedBumpSource p = 0 := by
  rw [norm_sq_eq_coords] at hp; unfold repairedBumpSource
  split_ifs with hlt <;> [linarith; rfl]

private theorem support_repairedBumpSource_subset :
    Function.support repairedBumpSource ⊆ Metric.closedBall 0 (1 / 2) := fun p hp ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
  exact hp (repairedBumpSource_eq_zero_of_quarter_le_norm_sq (by nlinarith))

/-- Topological support of `repairedBumpSource` is contained strictly inside `(-1, 1)²`. -/
theorem tsupport_repairedBumpSource_subset_unitSquare :
    tsupport repairedBumpSource ⊆ {p : EuclideanSpace ℝ (Fin 2) | |p 0| < 1 ∧ |p 1| < 1} := by
  intro p hp
  have hball := closure_minimal support_repairedBumpSource_subset Metric.isClosed_closedBall hp
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← norm_sq_eq_coords]; nlinarith [norm_nonneg p]
  exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 1)]⟩,
    abs_lt.mpr ⟨by nlinarith [sq_nonneg (p 0)], by nlinarith [sq_nonneg (p 0)]⟩⟩

/-- `repairedBumpSource` has compact support on `ℝ²`. -/
theorem hasCompactSupport_repairedBumpSource : HasCompactSupport repairedBumpSource :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) support_repairedBumpSource_subset

/-- `repairedBumpSource` is infinitely smooth (`ContDiff ℝ ∞`) on `ℝ²`. -/
theorem contDiff_repairedBumpSource : ContDiff ℝ ∞ repairedBumpSource := by
  rw [show repairedBumpSource = fun p ↦
      expNegInvGlue (1 / 4 - (coordProj 0 p ^ 2 + coordProj 1 p ^ 2)) from
    funext repairedBumpSource_eq_expNegInvGlue]
  exact expNegInvGlue.contDiff.comp
    (contDiff_const.sub (((coordProj 0).contDiff.pow 2).add ((coordProj 1).contDiff.pow 2)))

/-! ### Dyadic Grid Nesting and Self-Convergence Metric -/

/-- Uniform Cartesian mesh spacing `h_n = 2 L / n` on `[-L, L]`. -/
noncomputable def dyadicStep (L : ℝ) (n : ℕ) : ℝ := 2 * L / (n : ℝ)

/-- Uniform 1D grid node `-L + m * h_n` on `[-L, L]`. -/
noncomputable def dyadicNode1D (L : ℝ) (n m : ℕ) : ℝ := -L + (m : ℝ) * dyadicStep L n

/-- Exact 1D dyadic node nesting on `[-L, L]`. -/
@[simp, grind =]
theorem dyadicNode1D_double (L : ℝ) (n m : ℕ) :
    dyadicNode1D L (2 * n) (2 * m) = dyadicNode1D L n m := by
  unfold dyadicNode1D dyadicStep
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; push_cast; field_simp [hn']

/-- Embedding of 2D coarse-grid node indices `(m₁, m₂)` into fine-grid indices `(2 m₁, 2 m₂)`. -/
def dyadicEmbed2D {n : ℕ} (idx : Fin (n + 1) × Fin (n + 1)) :
    Fin (2 * n + 1) × Fin (2 * n + 1) := (⟨2 * idx.1.val, by omega⟩, ⟨2 * idx.2.val, by omega⟩)

/-- Uniform 2D Cartesian grid node on `[-L, L]²` indexed by `Fin (n + 1) × Fin (n + 1)`. -/
noncomputable def dyadicNode2D (L : ℝ) (n : ℕ) (idx : Fin (n + 1) × Fin (n + 1)) :
    EuclideanSpace ℝ (Fin 2) := !₂[dyadicNode1D L n idx.1.val, dyadicNode1D L n idx.2.val]

/-- Exact 2D dyadic node nesting on `[-L, L]²`. -/
@[simp, grind =]
theorem dyadicNode2D_embed (L : ℝ) (n : ℕ) (idx : Fin (n + 1) × Fin (n + 1)) :
    dyadicNode2D L (2 * n) (dyadicEmbed2D idx) = dyadicNode2D L n idx := by
  simp [dyadicNode2D, dyadicEmbed2D]

/-- Discrete `ℓ^∞` grid norm over `(n + 1) × (n + 1)` Cartesian nodes. -/
noncomputable def gridInfNorm {n : ℕ} (w : Fin (n + 1) × Fin (n + 1) → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun idx ↦ ‖w idx‖

/-- Coarse-grid infinity-norm self-difference `‖u_{2n}|_coarse - u_n‖_∞` on shared nodes. -/
noncomputable def dyadicSelfDiffNorm {n : ℕ}
    (uFine : Fin (2 * n + 1) × Fin (2 * n + 1) → ℂ)
    (uCoarse : Fin (n + 1) × Fin (n + 1) → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun idx ↦ ‖uFine (dyadicEmbed2D idx) - uCoarse idx‖

/-- Empirical binary-logarithm convergence rate `log₂(eCoarse / eFine)`. -/
noncomputable def empiricalConvergenceRate (eCoarse eFine : ℝ) : ℝ := Real.logb 2 (eCoarse / eFine)

theorem empiricalConvergenceRate_def (eCoarse eFine : ℝ) :
    empiricalConvergenceRate eCoarse eFine = Real.logb 2 (eCoarse / eFine) := rfl

private theorem le_gridInfNorm {n : ℕ} (w : Fin (n + 1) × Fin (n + 1) → ℂ)
    (idx : Fin (n + 1) × Fin (n + 1)) : ‖w idx‖ ≤ gridInfNorm w :=
  Finset.le_sup' (fun i ↦ ‖w i‖) (Finset.mem_univ idx)

/-- If discrete approximations `uCoarse` and `uFine` approximate `u` on `[-L, L]²` with pointwise
error `C · n^(-p)` and `C · (2n)^(-p)`, then `dyadicSelfDiffNorm uFine uCoarse` is bounded by
`C (1 + 2^(-p)) n^(-p)`. -/
theorem dyadicSelfDiffNorm_le_of_error_bound {L C p : ℝ} {n : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    {uCoarse : Fin (n + 1) × Fin (n + 1) → ℂ}
    {uFine : Fin (2 * n + 1) × Fin (2 * n + 1) → ℂ}
    (hCoarse : ∀ idx, ‖uCoarse idx - u (dyadicNode2D L n idx)‖ ≤ C * (n : ℝ) ^ (-p))
    (hFine : ∀ idx, ‖uFine idx - u (dyadicNode2D L (2 * n) idx)‖ ≤
      C * ((2 * n : ℕ) : ℝ) ^ (-p)) :
    dyadicSelfDiffNorm uFine uCoarse ≤ C * (1 + (2 : ℝ) ^ (-p)) * (n : ℝ) ^ (-p) := by
  unfold dyadicSelfDiffNorm; rw [Finset.sup'_le_iff]; intro idx _
  have hsplit : uFine (dyadicEmbed2D idx) - uCoarse idx =
      (uFine (dyadicEmbed2D idx) - u (dyadicNode2D L (2 * n) (dyadicEmbed2D idx))) -
        (uCoarse idx - u (dyadicNode2D L n idx)) := by rw [dyadicNode2D_embed]; ring
  rw [hsplit]
  have htri := norm_sub_le
    (uFine (dyadicEmbed2D idx) - u (dyadicNode2D L (2 * n) (dyadicEmbed2D idx)))
    (uCoarse idx - u (dyadicNode2D L n idx))
  have hf := hFine (dyadicEmbed2D idx)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (Nat.cast_nonneg n)] at hf
  linarith [hCoarse idx]

/-- Closed square `[-L, L]² ⊂ ℝ²` on which the Cartesian grids `dyadicNode2D L n` reside. -/
def closedSquare2D (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Icc (-L) L ∧ q 1 ∈ Icc (-L) L}

private theorem dyadicNode1D_mem_Icc {L : ℝ} (hL : 0 ≤ L) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    dyadicNode1D L n m ∈ Icc (-L) L := by
  unfold dyadicNode1D dyadicStep
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  refine ⟨by linarith [show 0 ≤ (m : ℝ) * (2 * L / (n : ℝ)) by positivity], ?_⟩
  have hle : (m : ℝ) * (2 * L / (n : ℝ)) ≤ 2 * L := by
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]; nlinarith
  linarith

private theorem exists_grid_approx_1D {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (-L) L) {n : ℕ}
    (hn : 0 < n) :
    ∃ m : Fin (n + 1), |dyadicNode1D L n m.val - t| ≤ 2 * L / (n : ℝ) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simp only [neg_zero, Icc_self, mem_singleton_iff] at ht
    exact ⟨0, by simp [ht, dyadicNode1D]⟩
  · let h : ℝ := 2 * L / (n : ℝ)
    have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hn)
    let u : ℝ := (t + L) / h
    have hu_nonneg : 0 ≤ u := div_nonneg (by linarith [ht.1]) hh_pos.le
    have hu_le_n : u ≤ n := by
      dsimp [u, h]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith [ht.2]
    let k : ℕ := min n ⌊u⌋₊
    refine ⟨⟨k, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_⟩
    have h_ident : dyadicNode1D L n k - t = ((k : ℝ) - u) * h := by
      dsimp [dyadicNode1D, dyadicStep, u, h]; field_simp [hh_pos.ne']; ring
    rw [h_ident, abs_mul, abs_of_pos hh_pos]
    rcases le_or_gt ⌊u⌋₊ n with hkn | hkn
    · rw [show k = ⌊u⌋₊ from min_eq_right hkn]
      have habs : |(⌊u⌋₊ : ℝ) - u| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one u], by linarith [Nat.floor_le hu_nonneg]⟩
      simpa [h] using mul_le_mul_of_nonneg_right habs hh_pos.le
    · linarith [Nat.cast_lt (α := ℝ).mpr hkn, Nat.floor_le hu_nonneg]

private theorem isCompact_closedSquare2D (L : ℝ) : IsCompact (closedSquare2D L) := by
  rcases lt_or_ge L 0 with hL | hL
  · convert isCompact_empty; ext q
    simp only [closedSquare2D, Set.mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _; linarith
  · refine IsCompact.of_isClosed_subset
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * L))
      ((isClosed_Icc.preimage (coordProj 0).continuous).inter
        (isClosed_Icc.preimage (coordProj 1).continuous)) fun q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |q 0| ≤ L := abs_le.mpr hq.1
    have h1 : |q 1| ≤ L := abs_le.mpr hq.2
    have hsq : ‖q‖ ^ 2 ≤ (2 * L) ^ 2 := by
      rw [norm_sq_eq_coords]
      nlinarith [sq_le_sq.mpr (by rwa [abs_of_nonneg hL] : |q 0| ≤ |L|),
        sq_le_sq.mpr (by rwa [abs_of_nonneg hL] : |q 1| ≤ |L|)]
    nlinarith [norm_nonneg q]

private theorem tendsto_gridInfNorm_dyadic {L : ℝ} (hL : 0 ≤ L)
    {c : EuclideanSpace ℝ (Fin 2) → ℂ} (hc : ContinuousOn c (closedSquare2D L))
    (hc_ne : ∃ q ∈ closedSquare2D L, c q ≠ 0) :
    ∃ M : ℝ, 0 < M ∧
      Tendsto (fun j : ℕ ↦ gridInfNorm (fun idx ↦ c (dyadicNode2D L (2 ^ j) idx)))
        atTop (𝓝 M) := by
  obtain ⟨q_ne, hq_ne_mem, hq_ne⟩ := hc_ne
  have hcont_norm : ContinuousOn (fun q ↦ ‖c q‖) (closedSquare2D L) :=
    continuous_norm.comp_continuousOn hc
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    (isCompact_closedSquare2D L).exists_isMaxOn ⟨q_ne, hq_ne_mem⟩ hcont_norm
  let M : ℝ := ‖c q₀‖
  refine ⟨M, (norm_pos_iff.mpr hq_ne).trans_le (hq₀_max hq_ne_mem),
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont_norm q₀ hq₀_mem ε hε
  have htend0 : Tendsto (fun j : ℕ ↦ (4 * L) * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * L)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend0.eventually (gt_mem_nhds hδ_pos))
  refine ⟨J, fun j hj ↦ ?_⟩
  have hn_pos : 0 < 2 ^ j := pow_pos (by norm_num) j
  have hupper : gridInfNorm (fun idx ↦ c (dyadicNode2D L (2 ^ j) idx)) ≤ M := by
    unfold gridInfNorm; rw [Finset.sup'_le_iff]
    exact fun idx _ ↦ hq₀_max ⟨dyadicNode1D_mem_Icc hL hn_pos (Nat.le_of_lt_succ idx.1.isLt),
      dyadicNode1D_mem_Icc hL hn_pos (Nat.le_of_lt_succ idx.2.isLt)⟩
  obtain ⟨m₁, hm₁⟩ := exists_grid_approx_1D hL hq₀_mem.1 hn_pos
  obtain ⟨m₂, hm₂⟩ := exists_grid_approx_1D hL hq₀_mem.2 hn_pos
  let idx₀ : Fin (2 ^ j + 1) × Fin (2 ^ j + 1) := (m₁, m₂)
  have hdist : dist (dyadicNode2D L (2 ^ j) idx₀) q₀ < δ := by
    have hpow_eq : 2 * L / ((2 ^ j : ℕ) : ℝ) = (2 * L) * ((1 / 2 : ℝ) ^ j) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, div_eq_mul_inv]
    let w : ℝ := (2 * L) * ((1 / 2 : ℝ) ^ j)
    have hw : 0 ≤ w := by positivity
    have h0_sq : (dyadicNode1D L (2 ^ j) m₁.val - q₀ 0) ^ 2 ≤ w ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hw]; rwa [hpow_eq] at hm₁)
    have h1_sq : (dyadicNode1D L (2 ^ j) m₂.val - q₀ 1) ^ 2 ≤ w ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hw]; rwa [hpow_eq] at hm₂)
    have hd_sq : dist (dyadicNode2D L (2 ^ j) idx₀) q₀ ^ 2 ≤ (2 * w) ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_coords]
      change (dyadicNode1D L (2 ^ j) m₁.val - q₀ 0) ^ 2 +
        (dyadicNode1D L (2 ^ j) m₂.val - q₀ 1) ^ 2 ≤ (2 * w) ^ 2
      nlinarith
    have hd_le : dist (dyadicNode2D L (2 ^ j) idx₀) q₀ ≤ (4 * L) * ((1 / 2 : ℝ) ^ j) := by
      have : dist (dyadicNode2D L (2 ^ j) idx₀) q₀ ≤ 2 * w := by
        nlinarith [dist_nonneg (x := dyadicNode2D L (2 ^ j) idx₀) (y := q₀)]
      linarith [show 2 * w = (4 * L) * ((1 / 2 : ℝ) ^ j) by dsimp [w]; ring]
    exact hd_le.trans_lt (hJ j hj)
  have hnode_mem : dyadicNode2D L (2 ^ j) idx₀ ∈ closedSquare2D L :=
    ⟨dyadicNode1D_mem_Icc hL hn_pos (Nat.le_of_lt_succ m₁.isLt),
      dyadicNode1D_mem_Icc hL hn_pos (Nat.le_of_lt_succ m₂.isLt)⟩
  have hclose : |‖c (dyadicNode2D L (2 ^ j) idx₀)‖ - M| < ε := hδ _ hnode_mem hdist
  have hlower : M - ε < gridInfNorm (fun idx ↦ c (dyadicNode2D L (2 ^ j) idx)) :=
    (show M - ε < ‖c (dyadicNode2D L (2 ^ j) idx₀)‖ by linarith [(abs_lt.mp hclose).1]).trans_le
      (le_gridInfNorm (fun idx ↦ c (dyadicNode2D L (2 ^ j) idx)) idx₀)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Asymptotic convergence of the empirical binary-logarithm self-convergence rate along dyadic
grid refinements `n = 2^j` on `[-L, L]²`: if `uSeq n` admits the asymptotic error expansion
`u(x) + c(x) n^(-p) + rem n` with `p > 0`, `c` continuous and not identically zero on `[-L, L]²`,
and `‖rem (2^j)‖_∞ = o((2^j)^(-p))`, then the empirical rate converges to `p` as `j → ∞`. -/
theorem tendsto_empiricalConvergenceRate_dyadic {L p : ℝ} (hL : 0 ≤ L) (hp : 0 < p)
    {u c : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hc : ContinuousOn c (closedSquare2D L))
    (hc_ne : ∃ q ∈ closedSquare2D L, c q ≠ 0)
    {uSeq rem : ∀ n : ℕ, Fin (n + 1) × Fin (n + 1) → ℂ}
    (hExp : ∀ n : ℕ, (∃ j : ℕ, n = 2 ^ j) → ∀ idx : Fin (n + 1) × Fin (n + 1),
      uSeq n idx = u (dyadicNode2D L n idx) +
        c (dyadicNode2D L n idx) * (((n : ℝ) ^ (-p) : ℝ) : ℂ) + rem n idx)
    (hRem : Tendsto (fun j : ℕ ↦ gridInfNorm (rem (2 ^ j)) / ((2 ^ j : ℕ) : ℝ) ^ (-p))
      atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦
      empiricalConvergenceRate
        (dyadicSelfDiffNorm (uSeq (2 * 2 ^ j)) (uSeq (2 ^ j)))
        (dyadicSelfDiffNorm (uSeq (2 * 2 ^ (j + 1))) (uSeq (2 ^ (j + 1)))))
      atTop (𝓝 p) := by
  obtain ⟨M, hM_pos, hM_lim⟩ := tendsto_gridInfNorm_dyadic hL hc hc_ne
  let α : ℝ := 1 - (2 : ℝ) ^ (-p)
  have hα_pos : 0 < α :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
  let e : ℕ → ℝ := fun j ↦ dyadicSelfDiffNorm (uSeq (2 * 2 ^ j)) (uSeq (2 ^ j))
  let s : ℕ → ℝ := fun j ↦ ((2 ^ j : ℕ) : ℝ) ^ (-p)
  let rNorm : ℕ → ℝ := fun n ↦ gridInfNorm (rem n)
  let Mseq : ℕ → ℝ := fun j ↦ gridInfNorm (fun idx ↦ c (dyadicNode2D L (2 ^ j) idx))
  have hs_pos : ∀ j, 0 < s j := fun j ↦ Real.rpow_pos_of_pos (by positivity) (-p)
  have hs_step : ∀ j, s (j + 1) = (2 : ℝ) ^ (-p) * s j := fun j ↦ by
    dsimp [s]
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (by positivity)]
  have he_bound : ∀ j : ℕ, |e j - α * Mseq j * s j| ≤ rNorm (2 ^ (j + 1)) + rNorm (2 ^ j) := by
    intro j
    have h_ident : ∀ idx : Fin (2 ^ j + 1) × Fin (2 ^ j + 1),
        uSeq (2 * 2 ^ j) (dyadicEmbed2D idx) - uSeq (2 ^ j) idx =
          -(c (dyadicNode2D L (2 ^ j) idx) * ((α * s j : ℝ) : ℂ)) +
            (rem (2 * 2 ^ j) (dyadicEmbed2D idx) - rem (2 ^ j) idx) := fun idx ↦ by
      rw [hExp (2 * 2 ^ j) ⟨j + 1, by ring⟩ (dyadicEmbed2D idx),
        hExp (2 ^ j) ⟨j, rfl⟩ idx, dyadicNode2D_embed]
      have hcast : (((2 * 2 ^ j : ℕ) : ℝ)) ^ (-p) = (2 : ℝ) ^ (-p) * s j := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (by positivity)]
      rw [hcast]; dsimp [α, s]; push_cast; ring
    have hr_eq : rNorm (2 * 2 ^ j) = rNorm (2 ^ (j + 1)) := congrArg rNorm (by ring)
    have h_up : e j ≤ α * Mseq j * s j + (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j)) := by
      dsimp [e, dyadicSelfDiffNorm]; rw [Finset.sup'_le_iff]; intro idx _
      rw [h_ident idx]
      have h1 := norm_add_le (-(c (dyadicNode2D L (2 ^ j) idx) * ((α * s j : ℝ) : ℂ)))
        (rem (2 * 2 ^ j) (dyadicEmbed2D idx) - rem (2 ^ j) idx)
      have h2 := norm_sub_le (rem (2 * 2 ^ j) (dyadicEmbed2D idx)) (rem (2 ^ j) idx)
      have hlead : ‖-(c (dyadicNode2D L (2 ^ j) idx) * ((α * s j : ℝ) : ℂ))‖ ≤
          α * Mseq j * s j := by
        rw [norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hα_pos.le (hs_pos j).le)]
        calc ‖c (dyadicNode2D L (2 ^ j) idx)‖ * (α * s j)
            ≤ Mseq j * (α * s j) :=
              mul_le_mul_of_nonneg_right
                (le_gridInfNorm (fun i ↦ c (dyadicNode2D L (2 ^ j) i)) idx)
                (mul_nonneg hα_pos.le (hs_pos j).le)
          _ = α * Mseq j * s j := by ring
      have hr1 : ‖rem (2 * 2 ^ j) (dyadicEmbed2D idx)‖ ≤ rNorm (2 ^ (j + 1)) :=
        hr_eq ▸ le_gridInfNorm (rem (2 * 2 ^ j)) (dyadicEmbed2D idx)
      linarith [le_gridInfNorm (rem (2 ^ j)) idx]
    have h_low : α * Mseq j * s j - (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j)) ≤ e j := by
      have hpos_fac : 0 ≤ α * s j := mul_nonneg hα_pos.le (hs_pos j).le
      have hM_le : Mseq j ≤ (e j + (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j))) / (α * s j) := by
        dsimp [Mseq, gridInfNorm]; rw [Finset.sup'_le_iff]; intro idx _
        rw [le_div_iff₀ (mul_pos hα_pos (hs_pos j)),
          show ‖c (dyadicNode2D L (2 ^ j) idx)‖ * (α * s j) =
            ‖-(c (dyadicNode2D L (2 ^ j) idx) * ((α * s j : ℝ) : ℂ))‖ by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_fac]]
        have hrev : ‖-(c (dyadicNode2D L (2 ^ j) idx) * ((α * s j : ℝ) : ℂ))‖ ≤
            ‖uSeq (2 * 2 ^ j) (dyadicEmbed2D idx) - uSeq (2 ^ j) idx‖ +
              ‖rem (2 * 2 ^ j) (dyadicEmbed2D idx) - rem (2 ^ j) idx‖ := by
          have htri := norm_sub_le (uSeq (2 * 2 ^ j) (dyadicEmbed2D idx) - uSeq (2 ^ j) idx)
            (rem (2 * 2 ^ j) (dyadicEmbed2D idx) - rem (2 ^ j) idx)
          nth_rw 1 [h_ident idx] at htri; rwa [add_sub_cancel_right] at htri
        have he_idx : ‖uSeq (2 * 2 ^ j) (dyadicEmbed2D idx) - uSeq (2 ^ j) idx‖ ≤ e j :=
          Finset.le_sup' (fun i ↦ ‖uSeq (2 * 2 ^ j) (dyadicEmbed2D i) - uSeq (2 ^ j) i‖)
            (Finset.mem_univ idx)
        have h2 := norm_sub_le (rem (2 * 2 ^ j) (dyadicEmbed2D idx)) (rem (2 ^ j) idx)
        have hr1 : ‖rem (2 * 2 ^ j) (dyadicEmbed2D idx)‖ ≤ rNorm (2 ^ (j + 1)) :=
          hr_eq ▸ le_gridInfNorm (rem (2 * 2 ^ j)) (dyadicEmbed2D idx)
        linarith [le_gridInfNorm (rem (2 ^ j)) idx]
      linarith [(le_div_iff₀ (mul_pos hα_pos (hs_pos j))).mp hM_le]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hscaled_lim : Tendsto (fun j ↦ e j / s j) atTop (𝓝 (α * M)) := by
    rw [Metric.tendsto_atTop]
    have hrem_next : Tendsto (fun j ↦ rNorm (2 ^ (j + 1)) / s j) atTop (𝓝 0) := by
      have hshift : Tendsto (fun j ↦ rNorm (2 ^ (j + 1)) / s (j + 1)) atTop (𝓝 0) :=
        hRem.comp (tendsto_add_atTop_nat 1)
      have heq_fn : (fun j ↦ rNorm (2 ^ (j + 1)) / s j) =
          fun j ↦ (2 : ℝ) ^ (-p) * (rNorm (2 ^ (j + 1)) / s (j + 1)) := by
        ext j; rw [hs_step j]
        field_simp [(Real.rpow_pos_of_pos zero_lt_two (-p)).ne', (hs_pos j).ne']
      rw [heq_fn]; simpa using hshift.const_mul ((2 : ℝ) ^ (-p))
    have h1 : Tendsto (fun j ↦ (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j)) / s j) atTop (𝓝 0) := by
      simpa [add_div, rNorm, s] using hrem_next.add hRem
    have h2 : Tendsto (fun j ↦ |α * Mseq j - α * M|) atTop (𝓝 0) := by
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hM_lim.const_mul α)
    have herr_lim : Tendsto (fun j ↦ (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j)) / s j +
        |α * Mseq j - α * M|) atTop (𝓝 0) := by simpa using h1.add h2
    intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (herr_lim.eventually (gt_mem_nhds hε))
    refine ⟨J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq]
    have hsj : 0 < s j := hs_pos j
    have hdiv_le : |e j / s j - α * Mseq j| ≤ (rNorm (2 ^ (j + 1)) + rNorm (2 ^ j)) / s j := by
      rw [show e j / s j - α * Mseq j = (e j - α * Mseq j * s j) / s j by field_simp [hsj.ne'],
        abs_div, abs_of_pos hsj]
      exact div_le_div_of_nonneg_right (he_bound j) hsj.le
    linarith [abs_sub_le (e j / s j) (α * Mseq j) (α * M), hJ j hj]
  have hscaled_next : Tendsto (fun j ↦ e (j + 1) / s (j + 1)) atTop (𝓝 (α * M)) :=
    hscaled_lim.comp (tendsto_add_atTop_nat 1)
  have hαM_pos : 0 < α * M := mul_pos hα_pos hM_pos
  have hratio : Tendsto (fun j ↦ e j / e (j + 1)) atTop (𝓝 ((2 : ℝ) ^ p)) := by
    have hq : Tendsto (fun j ↦ ((e j / s j) / (e (j + 1) / s (j + 1))) * (2 : ℝ) ^ p)
        atTop (𝓝 (((α * M) / (α * M)) * (2 : ℝ) ^ p)) :=
      (hscaled_lim.div hscaled_next hαM_pos.ne').mul_const ((2 : ℝ) ^ p)
    rw [div_self hαM_pos.ne', one_mul] at hq
    refine hq.congr' ?_
    filter_upwards [hscaled_next.eventually (lt_mem_nhds hαM_pos)] with j hj_pos
    have hsj : 0 < s j := hs_pos j
    have hsj1 : 0 < s (j + 1) := hs_pos (j + 1)
    have hej1 : 0 < e (j + 1) := (div_pos_iff_of_pos_right hsj1).mp hj_pos
    have h2p : s j / s (j + 1) = (2 : ℝ) ^ p := by
      rw [hs_step j]
      have h2inv : ((2 : ℝ) ^ (-p))⁻¹ = (2 : ℝ) ^ p := by rw [Real.rpow_neg zero_le_two, inv_inv]
      field_simp [hsj.ne', (Real.rpow_pos_of_pos zero_lt_two (-p)).ne']
      rw [← h2inv]; field_simp [(Real.rpow_pos_of_pos zero_lt_two (-p)).ne']
    rw [← h2p]; field_simp [hsj.ne', hsj1.ne', hej1.ne']
  have hlog := hratio.logb (b := 2) (Real.rpow_pos_of_pos zero_lt_two p).ne'
  rwa [Real.logb_rpow zero_lt_two one_lt_two.ne'] at hlog

end Papers.arxiv_2103_12172
