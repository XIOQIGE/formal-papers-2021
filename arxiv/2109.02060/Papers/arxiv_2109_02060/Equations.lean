module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Chen-Lee-Liu Equation, Madelung System, and Point Symmetries

Formalizes the gCLL PDE, its Madelung hydrodynamic system with the Bohm quantum potential, the
exact Madelung transformation, finite 1-parameter Lie point symmetry group actions,
first-prolongation invariance on the continuity equation, and plane-wave witnesses.

## Main declarations

- `IsGCLLSolution`, `isGCLLSolution_def`, `isGCLLSolution_iff`.
- `quantumPotential`, `quantumPotential_sq_alg`, `quantumPotential_sq_deriv`.
- `IsMadelungSolution`, `isMadelungSolution_def`, `hasDerivAt_flux1`.
- `isGCLLSolution_of_madelung_phase`, `isMadelungSolution_of_madelung_phase`,
  `madelung_linear_amplitude_counterexample`.
- `timeTranslate`, `spaceTranslate`, `scaleTime`, `scaleSpace`, `scaleRho`, `scaleU`,
  `isMadelungSolution_timeTranslate`, `isMadelungSolution_spaceTranslate`,
  `isMadelungSolution_scale`.
- `continuityResidual`, `prolongation1Continuity`, `prolongation1_Y3_continuity`,
  `prolongation1_X3True_continuity`, `prolongation1_paper_X3_continuity_ne_zero`.
- `planeWaveQ`, `planeWaveRho`, `planeWaveU`, `isMadelungSolution_planeWave`,
  `isGCLLSolution_planeWave`.

## Source correspondence

Corresponds to `draftCCL.tex` (`arXiv:2109.02060v1`):
- Section 1 (`\label{sec1}`, `\eqref{gc.01}`–`\eqref{gc.03}`): `IsGCLLSolution`,
  `quantumPotential`, `IsMadelungSolution`, `isGCLLSolution_of_madelung_phase`,
  `isMadelungSolution_of_madelung_phase`, `madelung_linear_amplitude_counterexample`.
- Section 2: `timeTranslate`, `spaceTranslate`, `scaleTime`, `scaleSpace`,
  `scaleRho`, `scaleU`, `isMadelungSolution_timeTranslate`, `isMadelungSolution_spaceTranslate`,
  `isMadelungSolution_scale`, `continuityResidual`, `prolongation1Continuity`,
  `prolongation1_Y3_continuity`, `prolongation1_X3True_continuity`,
  `prolongation1_paper_X3_continuity_ne_zero`.

## Formalization Notes

Two statement discrepancies in `arXiv:2109.02060v1` are documented and witnessed here:
1. Section 1 (lines 134–136) writes the Madelung ansatz as `q = ρ exp(i ∫ u dx')`, omitting the
   square root on `ρ` and the Bernoulli time-dependence of the phase
   (`madelung_linear_amplitude_counterexample`).
2. Section 2 (lines 207–209) writes the scaling generator `X_3` without the factor `δ` on
   `2 t ∂_t` and `-ρ ∂_ρ`, violating first-prolongation invariance of the continuity equation for
   `δ ≠ 1` (`prolongation1_paper_X3_continuity_ne_zero`).
-/

namespace Papers.arxiv_2109_02060

@[expose] public section

/-! ### Section 1: The generalized Chen-Lee-Liu PDE -/

/-- Classical solution predicate for the generalized Chen-Lee-Liu PDE
`i q_t + (1 / 2) q_xx - |q|^2 q + i δ |q|^2 q_x = 0` on `U ⊆ ℝ × ℝ`. -/
def IsGCLLSolution (δ : ℝ) (q : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, ∃ qt qx qxx : ℂ,
    HasDerivAt (fun s ↦ q s p.2) qt p.1 ∧
    HasDerivAt (fun y ↦ q p.1 y) qx p.2 ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ q p.1 z) y) qxx p.2 ∧
    Complex.I * qt + (1 / 2 : ℂ) * qxx - (Complex.normSq (q p.1 p.2) : ℂ) * q p.1 p.2 +
      Complex.I * (δ : ℂ) * (Complex.normSq (q p.1 p.2) : ℂ) * qx = 0

lemma isGCLLSolution_def (δ : ℝ) (q : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) :
    IsGCLLSolution δ q U ↔ ∀ p ∈ U, ∃ qt qx qxx : ℂ,
      HasDerivAt (fun s ↦ q s p.2) qt p.1 ∧ HasDerivAt (fun y ↦ q p.1 y) qx p.2 ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ q p.1 z) y) qxx p.2 ∧
      Complex.I * qt + (1 / 2 : ℂ) * qxx - (Complex.normSq (q p.1 p.2) : ℂ) * q p.1 p.2 +
        Complex.I * (δ : ℂ) * (Complex.normSq (q p.1 p.2) : ℂ) * qx = 0 := Iff.rfl

/-- Equivalent formulation of `IsGCLLSolution` using `‖q t x‖ ^ 2`. -/
lemma isGCLLSolution_iff (δ : ℝ) (q : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)) :
    IsGCLLSolution δ q U ↔ ∀ t x, (t, x) ∈ U → ∃ qt qx qxx : ℂ,
      HasDerivAt (fun s ↦ q s x) qt t ∧ HasDerivAt (fun y ↦ q t y) qx x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ q t z) y) qxx x ∧
      Complex.I * qt + (1 / 2 : ℂ) * qxx - ((‖q t x‖ ^ 2 : ℝ) : ℂ) * q t x +
        Complex.I * (δ : ℂ) * ((‖q t x‖ ^ 2 : ℝ) : ℂ) * qx = 0 := by
  simp only [IsGCLLSolution, Prod.forall, Complex.normSq_eq_norm_sq]

/-! ### Section 2: The Bohm quantum potential and Madelung hydrodynamic system -/

/-- The Bohm quantum potential `Q(ρ, ρ_x, ρ_xx) = ρ_x^2 / (8 ρ^2) - ρ_xx / (4 ρ)`. -/
noncomputable def quantumPotential (ρ ρx ρxx : ℝ) : ℝ := ρx ^ 2 / (8 * ρ ^ 2) - ρxx / (4 * ρ)

lemma quantumPotential_def (ρ ρx ρxx : ℝ) :
    quantumPotential ρ ρx ρxx = ρx ^ 2 / (8 * ρ ^ 2) - ρxx / (4 * ρ) := rfl

@[simp]
lemma quantumPotential_apply (ρ ρx ρxx : ℝ) :
    quantumPotential ρ ρx ρxx = ρx ^ 2 / (8 * ρ ^ 2) - ρxx / (4 * ρ) := rfl

/-- Algebraic square-root identity `Q(r^2, 2 r r', 2 (r')^2 + 2 r r'') = -r'' / (2 r)` (`r ≠ 0`). -/
theorem quantumPotential_sq_alg {r r' r'' : ℝ} (hr : r ≠ 0) :
    quantumPotential (r ^ 2) (2 * r * r') (2 * r' ^ 2 + 2 * r * r'') = -r'' / (2 * r) := by
  rw [quantumPotential_def]; field_simp [hr]; ring

private lemma hasDerivAt_sq_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x := by
  have h := hf.mul hf
  change HasDerivAt (fun y ↦ f y * f y) (f' * f x + f x * f') x at h
  convert h using 1
  · ext y; ring
  · ring

/-- Calculus square-root identity for `quantumPotential` applied to `y ↦ (r y)^2`. -/
theorem quantumPotential_sq_deriv {r : ℝ → ℝ} {x r' r'' : ℝ}
    (hr0 : r x ≠ 0) (hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ r y)
    (hr1 : HasDerivAt r r' x) (hr2 : HasDerivAt (deriv r) r'' x) :
    HasDerivAt (fun y ↦ (r y) ^ 2) (2 * r x * r') x ∧
    HasDerivAt (deriv (fun y ↦ (r y) ^ 2)) (2 * r' ^ 2 + 2 * r x * r'') x ∧
    quantumPotential ((r x) ^ 2) (deriv (fun y ↦ (r y) ^ 2) x)
      (deriv (deriv (fun y ↦ (r y) ^ 2)) x) = -r'' / (2 * r x) := by
  have h1 := hasDerivAt_sq_real hr1
  have hderiv_eq : (deriv (fun y ↦ (r y) ^ 2)) =ᶠ[nhds x] (fun y ↦ 2 * r y * deriv r y) := by
    filter_upwards [hdiff] with y hy; exact (hasDerivAt_sq_real hy.hasDerivAt).deriv
  have h2_prod : HasDerivAt (fun y ↦ 2 * r y * deriv r y) (2 * r' ^ 2 + 2 * r x * r'') x := by
    have hmul := (hr1.const_mul 2).mul hr2
    rw [hr1.deriv] at hmul; convert hmul using 1; ring
  have h2 := h2_prod.congr_of_eventuallyEq hderiv_eq
  refine ⟨h1, h2, ?_⟩
  rw [h1.deriv, h2.deriv]; exact quantumPotential_sq_alg hr0

/-- Spatial derivative of the hydrodynamic flux `ρ u + (1/2) δ ρ^2`. -/
theorem hasDerivAt_flux1 {δ x ρx ux : ℝ} {ρ u : ℝ → ℝ}
    (hρ : HasDerivAt ρ ρx x) (hu : HasDerivAt u ux x) :
    HasDerivAt (fun y ↦ ρ y * u y + (1 / 2 : ℝ) * δ * (ρ y) ^ 2)
      (ρx * u x + ρ x * ux + δ * ρ x * ρx) x := by
  convert (hρ.mul hu).add ((hasDerivAt_sq_real hρ).const_mul ((1 / 2 : ℝ) * δ)) using 1; ring

/-- Classical solution predicate for the Madelung hydrodynamic system of the generalized
Chen-Lee-Liu equation with strictly positive density `ρ > 0` on `U ⊆ ℝ × ℝ`. -/
def IsMadelungSolution (δ : ℝ) (ρ u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, 0 < ρ p.1 p.2 ∧ ∃ ρt ρx ρxx ut ux Qx : ℝ,
    HasDerivAt (fun s ↦ ρ s p.2) ρt p.1 ∧ HasDerivAt (fun y ↦ ρ p.1 y) ρx p.2 ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ ρ p.1 z) y) ρxx p.2 ∧
    HasDerivAt (fun s ↦ u s p.2) ut p.1 ∧ HasDerivAt (fun y ↦ u p.1 y) ux p.2 ∧
    HasDerivAt (fun y ↦ quantumPotential (ρ p.1 y) (deriv (fun z ↦ ρ p.1 z) y)
      (deriv (deriv (fun z ↦ ρ p.1 z)) y)) Qx p.2 ∧
    ρt + (ρx * u p.1 p.2 + ρ p.1 p.2 * ux + δ * ρ p.1 p.2 * ρx) = 0 ∧
    ut + u p.1 p.2 * ux + ρx + δ * (ρx * u p.1 p.2 + ρ p.1 p.2 * ux) + Qx = 0

lemma isMadelungSolution_def (δ : ℝ) (ρ u : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsMadelungSolution δ ρ u U ↔ ∀ p ∈ U, 0 < ρ p.1 p.2 ∧ ∃ ρt ρx ρxx ut ux Qx : ℝ,
      HasDerivAt (fun s ↦ ρ s p.2) ρt p.1 ∧ HasDerivAt (fun y ↦ ρ p.1 y) ρx p.2 ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ ρ p.1 z) y) ρxx p.2 ∧
      HasDerivAt (fun s ↦ u s p.2) ut p.1 ∧ HasDerivAt (fun y ↦ u p.1 y) ux p.2 ∧
      HasDerivAt (fun y ↦ quantumPotential (ρ p.1 y) (deriv (fun z ↦ ρ p.1 z) y)
        (deriv (deriv (fun z ↦ ρ p.1 z)) y)) Qx p.2 ∧
      ρt + (ρx * u p.1 p.2 + ρ p.1 p.2 * ux + δ * ρ p.1 p.2 * ρx) = 0 ∧
      ut + u p.1 p.2 * ux + ρx + δ * (ρx * u p.1 p.2 + ρ p.1 p.2 * ux) + Qx = 0 := Iff.rfl

/-! ### Section 3: Exact Madelung transformation and amplitude counterexample -/

private lemma complex_exp_I_ofReal_hasDerivAt {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Complex.exp (Complex.I * (f y : ℂ)))
      (Complex.I * (f' : ℂ) * Complex.exp (Complex.I * (f x : ℂ))) x := by
  convert (hf.ofReal_comp.const_mul Complex.I).cexp using 1; ring

private lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    HasDerivAt (fun y ↦ Real.sqrt (f y)) (f' / (2 * Real.sqrt (f x))) x := by
  have h := (Real.hasDerivAt_sqrt hfx).comp x hf
  change HasDerivAt (fun y ↦ Real.sqrt (f y)) (1 / (2 * Real.sqrt (f x)) * f') x at h
  convert h using 1; ring

private lemma normSq_sqrt_mul_exp_I {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Complex.normSq ((Real.sqrt a : ℂ) * Complex.exp (Complex.I * (b : ℂ))) = a := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp : Complex.normSq (Complex.exp (Complex.I * (b : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [hexp, mul_one, Real.mul_self_sqrt ha]

/-- Exact Madelung transformation into the gCLL PDE: if `ρ > 0`, `θ_x = u`, and `(ρ, θ, u)`
satisfy continuity and `θ_t + (1/2) u^2 + ρ + δ ρ u + Q(ρ) = 0` on `U`, then
`q(t, x) = √(ρ(t, x)) exp(i θ(t, x))` satisfies `IsGCLLSolution δ q U`. -/
theorem isGCLLSolution_of_madelung_phase {δ : ℝ} {ρ θ u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hsol : ∀ p ∈ U,
      0 < ρ p.1 p.2 ∧
      (∀ᶠ y in nhds p.2, 0 < ρ p.1 y ∧ DifferentiableAt ℝ (fun z ↦ ρ p.1 z) y ∧
        HasDerivAt (fun z ↦ θ p.1 z) (u p.1 y) y) ∧
      ∃ ρt ρx ρxx θt ux : ℝ,
        HasDerivAt (fun s ↦ ρ s p.2) ρt p.1 ∧ HasDerivAt (fun y ↦ ρ p.1 y) ρx p.2 ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ ρ p.1 z) y) ρxx p.2 ∧
        HasDerivAt (fun s ↦ θ s p.2) θt p.1 ∧ HasDerivAt (fun y ↦ u p.1 y) ux p.2 ∧
        ρt + (ρx * u p.1 p.2 + ρ p.1 p.2 * ux + δ * ρ p.1 p.2 * ρx) = 0 ∧
        θt + (1 / 2 : ℝ) * (u p.1 p.2) ^ 2 + ρ p.1 p.2 + δ * ρ p.1 p.2 * u p.1 p.2 +
          quantumPotential (ρ p.1 p.2) ρx ρxx = 0) :
    IsGCLLSolution δ
      (fun t x ↦ (Real.sqrt (ρ t x) : ℂ) * Complex.exp (Complex.I * (θ t x : ℂ))) U := by
  intro ⟨t, x⟩ hp
  obtain ⟨hρpos, hloc, ρt, ρx, ρxx, θt, ux, hρt, hρx, hρxx, hθt, hux, hcont, hphase⟩ :=
    hsol (t, x) hp
  set r := Real.sqrt (ρ t x); set E := Complex.exp (Complex.I * (θ t x : ℂ))
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hρpos).ne'
  have hr_sq : r ^ 2 = ρ t x := Real.sq_sqrt hρpos.le
  have hθx : HasDerivAt (fun y ↦ θ t y) (u t x) x := hloc.self_of_nhds.2.2
  have hsqrt_t := hasDerivAt_sqrt_comp hρt hρpos.ne'
  have hsqrt_x := hasDerivAt_sqrt_comp hρx hρpos.ne'
  have hqt := hsqrt_t.ofReal_comp.mul (complex_exp_I_ofReal_hasDerivAt hθt)
  have hqx := hsqrt_x.ofReal_comp.mul (complex_exp_I_ofReal_hasDerivAt hθx)
  have hqx_ev :
      (fun y ↦ deriv (fun z ↦ (Real.sqrt (ρ t z) : ℂ) * Complex.exp (Complex.I * (θ t z : ℂ))) y)
        =ᶠ[nhds x]
      (fun y ↦ (((deriv (fun z ↦ ρ t z) y / (2 * Real.sqrt (ρ t y)) : ℝ) : ℂ) +
        (Real.sqrt (ρ t y) : ℂ) * Complex.I * (u t y : ℂ)) *
        Complex.exp (Complex.I * (θ t y : ℂ))) := by
    filter_upwards [hloc] with y ⟨hρy_pos, hρy_diff, hθy⟩
    have hqy := (hasDerivAt_sqrt_comp hρy_diff.hasDerivAt hρy_pos.ne').ofReal_comp.mul
      (complex_exp_I_ofReal_hasDerivAt hθy)
    change HasDerivAt
      (fun z ↦ (Real.sqrt (ρ t z) : ℂ) * Complex.exp (Complex.I * (θ t z : ℂ))) _ y at hqy
    rw [hqy.deriv]; ring
  have hA_real : HasDerivAt (fun y ↦ deriv (fun z ↦ ρ t z) y / (2 * Real.sqrt (ρ t y)))
      ((ρxx * (2 * r) - ρx * (2 * (ρx / (2 * r)))) / (2 * r) ^ 2) x := by
    have h := hρxx.div (hsqrt_x.const_mul 2) (mul_ne_zero two_ne_zero hr_ne)
    rwa [hρx.deriv] at h
  have hB_real : HasDerivAt (fun y ↦ Real.sqrt (ρ t y) * u t y)
      (ρx / (2 * r) * u t x + r * ux) x := hsqrt_x.mul hux
  set a' : ℝ := (ρxx * (2 * r) - ρx * (2 * (ρx / (2 * r)))) / (2 * r) ^ 2
  set b' : ℝ := (ρx / (2 * r)) * u t x + r * ux
  have hfactor : HasDerivAt
      (fun y ↦ (((deriv (fun z ↦ ρ t z) y / (2 * Real.sqrt (ρ t y)) : ℝ) : ℂ) +
        (Real.sqrt (ρ t y) : ℂ) * Complex.I * (u t y : ℂ)))
      ((a' : ℂ) + Complex.I * (b' : ℂ)) x := by
    have hsum := hA_real.ofReal_comp.add (hB_real.ofReal_comp.const_mul Complex.I)
    change HasDerivAt
      (fun y ↦ ((deriv (fun z ↦ ρ t z) y / (2 * Real.sqrt (ρ t y)) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (ρ t y) * u t y : ℝ) : ℂ))
      ((a' : ℂ) + Complex.I * (b' : ℂ)) x at hsum
    convert hsum using 1; ext y; push_cast; ring
  set qxx : ℂ := ((a' : ℂ) + Complex.I * (b' : ℂ)) * E +
    (((ρx / (2 * r) : ℝ) : ℂ) + (r : ℂ) * Complex.I * (u t x : ℂ)) * (Complex.I * (u t x : ℂ) * E)
  have hqxx : HasDerivAt
      (fun y ↦ deriv (fun z ↦ (Real.sqrt (ρ t z) : ℂ) * Complex.exp (Complex.I * (θ t z : ℂ))) y)
      qxx x := by
    have hprod := hfactor.mul (complex_exp_I_ofReal_hasDerivAt hθx)
    rw [hρx.deriv] at hprod
    exact hprod.congr_of_eventuallyEq hqx_ev
  refine ⟨_, _, qxx, hqt, hqx, hqxx, ?_⟩
  rw [normSq_sqrt_mul_exp_I hρpos.le]
  have hqpot : quantumPotential (ρ t x) ρx ρxx = -a' / (2 * r) := by
    rw [quantumPotential_def, ← hr_sq]; dsimp only [a']; field_simp [hr_ne]; ring
  have hre_eq : -r * θt + (1 / 2 : ℝ) * (a' - r * (u t x) ^ 2) -
      ρ t x * r - δ * ρ t x * r * u t x = 0 := by
    rw [hqpot] at hphase
    have hscaled : -r * (θt + (1 / 2 : ℝ) * (u t x) ^ 2 + ρ t x + δ * ρ t x * u t x +
        -a' / (2 * r)) = 0 := by rw [hphase, mul_zero]
    have hkey : -r * (-a' / (2 * r)) = (1 / 2 : ℝ) * a' := by field_simp [hr_ne]
    linarith
  have him_eq : ρt / (2 * r) + (1 / 2 : ℝ) * (b' + (ρx / (2 * r)) * u t x) +
      δ * ρ t x * (ρx / (2 * r)) = 0 := by
    dsimp only [b']
    have hdiv : (ρt + (ρx * u t x + ρ t x * ux + δ * ρ t x * ρx)) / (2 * r) = 0 := by
      rw [hcont, zero_div]
    rw [← hr_sq] at hdiv ⊢
    have hdiff : ρt / (2 * r) + (1 / 2 : ℝ) * (ρx / (2 * r) * u t x + r * ux +
        ρx / (2 * r) * u t x) + δ * r ^ 2 * (ρx / (2 * r)) =
        (ρt + (ρx * u t x + r ^ 2 * ux + δ * r ^ 2 * ρx)) / (2 * r) := by
      field_simp [hr_ne]; ring
    linarith
  have hreC : (((-r * θt + (1 / 2 : ℝ) * (a' - r * (u t x) ^ 2) -
      ρ t x * r - δ * ρ t x * r * u t x : ℝ) : ℂ)) = 0 := by exact_mod_cast hre_eq
  have himC : (((ρt / (2 * r) + (1 / 2 : ℝ) * (b' + (ρx / (2 * r)) * u t x) +
      δ * ρ t x * (ρx / (2 * r)) : ℝ) : ℂ)) = 0 := by exact_mod_cast him_eq
  have hcomb : Complex.I * (((ρt / (2 * r) : ℝ) : ℂ) * E + (r : ℂ) * (Complex.I * (θt : ℂ) * E)) +
      (1 / 2 : ℂ) * qxx - (ρ t x : ℂ) * ((r : ℂ) * E) + Complex.I * (δ : ℂ) * (ρ t x : ℂ) *
      (((ρx / (2 * r) : ℝ) : ℂ) * E + (r : ℂ) * (Complex.I * (u t x : ℂ) * E)) =
      ((((-r * θt + (1 / 2 : ℝ) * (a' - r * (u t x) ^ 2) -
        ρ t x * r - δ * ρ t x * r * u t x : ℝ) : ℂ)) +
      Complex.I * (((ρt / (2 * r) + (1 / 2 : ℝ) * (b' + (ρx / (2 * r)) * u t x) +
        δ * ρ t x * (ρx / (2 * r)) : ℝ) : ℂ))) * E := by
    dsimp only [qxx]; push_cast
    linear_combination Complex.I_sq * ((r : ℂ) * (θt : ℂ) * E +
      (1 / 2 : ℂ) * (r : ℂ) * (u t x : ℂ) ^ 2 * E +
      (δ : ℂ) * (ρ t x : ℂ) * (r : ℂ) * (u t x : ℂ) * E)
  rw [hcomb, hreC, himC]; simp

/-- From continuity and the Bernoulli phase equation `θ_t + (1/2) u^2 + ρ + δ ρ u + Q(ρ) = 0`,
spatial differentiation recovers the Madelung momentum equation. -/
theorem isMadelungSolution_of_madelung_phase {δ : ℝ} {ρ θ u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hphase : ∀ p ∈ U, 0 < ρ p.1 p.2 ∧ ∃ ρt ρx ρxx ut ux Qx : ℝ,
      HasDerivAt (fun s ↦ ρ s p.2) ρt p.1 ∧ HasDerivAt (fun y ↦ ρ p.1 y) ρx p.2 ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ ρ p.1 z) y) ρxx p.2 ∧
      HasDerivAt (fun s ↦ u s p.2) ut p.1 ∧ HasDerivAt (fun y ↦ u p.1 y) ux p.2 ∧
      HasDerivAt (fun y ↦ deriv (fun s ↦ θ s y) p.1) ut p.2 ∧
      HasDerivAt (fun y ↦ quantumPotential (ρ p.1 y) (deriv (fun z ↦ ρ p.1 z) y)
        (deriv (deriv (fun z ↦ ρ p.1 z)) y)) Qx p.2 ∧
      (∀ᶠ y in nhds p.2, deriv (fun s ↦ θ s y) p.1 + (1 / 2 : ℝ) * (u p.1 y) ^ 2 + ρ p.1 y +
        δ * ρ p.1 y * u p.1 y + quantumPotential (ρ p.1 y) (deriv (fun z ↦ ρ p.1 z) y)
          (deriv (deriv (fun z ↦ ρ p.1 z)) y) = 0) ∧
      ρt + (ρx * u p.1 p.2 + ρ p.1 p.2 * ux + δ * ρ p.1 p.2 * ρx) = 0) :
    IsMadelungSolution δ ρ u U := by
  intro ⟨t, x⟩ hp
  obtain ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, hρx, hρxx, hut, hux, hθtx, hQx, hBern, hcont⟩ :=
    hphase (t, x) hp
  refine ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, hρx, hρxx, hut, hux, hQx, hcont, ?_⟩
  have h1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (u t y) ^ 2) (u t x * ux) x := by
    convert (hasDerivAt_sq_real hux).const_mul (1 / 2 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun y ↦ δ * ρ t y * u t y) (δ * (ρx * u t x + ρ t x * ux)) x := by
    have hmul := (hρx.mul hux).const_mul δ
    change HasDerivAt (fun y ↦ δ * (ρ t y * u t y)) (δ * (ρx * u t x + ρ t x * ux)) x at hmul
    convert hmul using 1; ext y; ring
  have htot := (((hθtx.add h1).add hρx).add h2).add hQx
  have hzero : HasDerivAt
      (fun y ↦ deriv (fun s ↦ θ s y) t + (1 / 2 : ℝ) * (u t y) ^ 2 + ρ t y +
        δ * ρ t y * u t y + quantumPotential (ρ t y) (deriv (fun z ↦ ρ t z) y)
          (deriv (deriv (fun z ↦ ρ t z)) y)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hBern
  exact htot.unique hzero

private lemma hasDerivAt_const_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ) (c : E) : HasDerivAt (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ c) y) (0 : E) x := by
  rw [show (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ c) y) = fun _ : ℝ ↦ (0 : E) from
    funext fun y ↦ deriv_const y c]
  exact hasDerivAt_const x (0 : E)

private lemma hasDerivAt_const_quantumPotential (x c : ℝ) :
    HasDerivAt (fun y : ℝ ↦ quantumPotential c (deriv (fun _ : ℝ ↦ c) y)
      (deriv (deriv (fun _ : ℝ ↦ c)) y)) 0 x := by
  have h1 : deriv (fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y c
  have h2 : deriv (deriv (fun _ : ℝ ↦ c)) = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [h1]; exact funext fun y ↦ deriv_const y (0 : ℝ)
  rw [show (fun y : ℝ ↦ quantumPotential c (deriv (fun _ : ℝ ↦ c) y)
      (deriv (deriv (fun _ : ℝ ↦ c)) y)) = fun _ : ℝ ↦ quantumPotential c 0 0 from
    funext fun y ↦ by rw [congrFun h1 y, congrFun h2 y]]
  exact hasDerivAt_const x (quantumPotential c 0 0)

private lemma isMadelungSolution_const (δ : ℝ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    IsMadelungSolution δ (fun _ _ ↦ c) (fun _ _ ↦ k) Set.univ := by
  intro ⟨t, x⟩ _
  exact ⟨hc, 0, 0, 0, 0, 0, 0,
    hasDerivAt_const t c, hasDerivAt_const x c, hasDerivAt_const_deriv x c,
    hasDerivAt_const t k, hasDerivAt_const x k, hasDerivAt_const_quantumPotential x c,
    by ring, by ring⟩

/-- Erratum counterexample for the Madelung ansatz printed without the square root and without
time-dependent phase: for `δ : ℝ`, taking `ρ = 2`, `u = 0`, `θ(t, x) = -2 t`, `(ρ, u)` solves the
Madelung system and `q_sqrt = √ρ exp(i θ)` solves the gCLL PDE, whereas `q_linear = ρ exp(i θ)`
and `q_no_time = ρ exp(i · 0)` both fail to solve the gCLL PDE. -/
theorem madelung_linear_amplitude_counterexample (δ : ℝ) :
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let θ : ℝ → ℝ → ℝ := fun t _ ↦ -2 * t
    let q_sqrt : ℝ → ℝ → ℂ := fun t x ↦ (Real.sqrt (ρ t x) : ℂ) * Complex.exp (Complex.I * θ t x)
    let q_linear : ℝ → ℝ → ℂ := fun t x ↦ (ρ t x : ℂ) * Complex.exp (Complex.I * θ t x)
    let q_no_time : ℝ → ℝ → ℂ := fun t x ↦ (ρ t x : ℂ) * Complex.exp (Complex.I * (0 : ℂ))
    IsMadelungSolution δ ρ u Set.univ ∧ IsGCLLSolution δ q_sqrt Set.univ ∧
    ¬ IsGCLLSolution δ q_linear Set.univ ∧ ¬ IsGCLLSolution δ q_no_time Set.univ := by
  intro ρ u θ q_sqrt q_linear q_no_time
  refine ⟨isMadelungSolution_const δ (by norm_num) 0, ?_, ?_, ?_⟩
  · apply isGCLLSolution_of_madelung_phase (ρ := ρ) (θ := θ) (u := u)
    intro ⟨t, x⟩ _
    refine ⟨by norm_num [ρ], ?_, 0, 0, 0, -2, 0,
      hasDerivAt_const t (2 : ℝ), hasDerivAt_const x (2 : ℝ), hasDerivAt_const_deriv x (2 : ℝ),
      ?_, hasDerivAt_const x (0 : ℝ), by ring, ?_⟩
    · exact Filter.Eventually.of_forall fun y ↦
        ⟨by norm_num [ρ], differentiableAt_const (2 : ℝ), hasDerivAt_const y (-2 * t)⟩
    · simpa [θ] using (hasDerivAt_id t).const_mul (-2 : ℝ)
    · simp only [ρ, u, quantumPotential_apply]; norm_num
  · intro h
    obtain ⟨qt, qx, qxx, hqt, hqx, hqxx, heq⟩ := h (0, 0) (Set.mem_univ _)
    have hqt0 : HasDerivAt (fun s ↦ q_linear s 0)
        ((2 : ℂ) * (Complex.I * (-2 : ℂ) * Complex.exp (Complex.I * (0 : ℂ)))) 0 := by
      have hθ : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      simpa [q_linear, ρ, θ] using (complex_exp_I_ofReal_hasDerivAt hθ).const_mul (2 : ℂ)
    have hqt_eq : qt = -4 * Complex.I := by
      have hu := hqt.unique hqt0; simp only [mul_zero, Complex.exp_zero, mul_one] at hu
      linear_combination hu
    have hqx_eq : qx = 0 := hqx.unique (hasDerivAt_const (0 : ℝ) (q_linear 0 0))
    have hqxx_eq : qxx = 0 := hqxx.unique (hasDerivAt_const_deriv (0 : ℝ) (q_linear 0 0))
    rw [hqt_eq, hqx_eq, hqxx_eq] at heq
    have hq0 : q_linear 0 0 = 2 := by simp [q_linear, ρ, θ]
    have hnorm : Complex.normSq (2 : ℂ) = 4 := by rw [Complex.normSq_ofNat]; norm_num
    rw [hq0, hnorm] at heq; push_cast at heq
    have hcontra : (-4 : ℂ) = 0 := by linear_combination heq - (-4 : ℂ) * Complex.I_sq
    norm_num at hcontra
  · intro h
    obtain ⟨qt, qx, qxx, hqt, hqx, hqxx, heq⟩ := h (0, 0) (Set.mem_univ _)
    have hqt_eq : qt = 0 := hqt.unique (hasDerivAt_const (0 : ℝ) (q_no_time 0 0))
    have hqx_eq : qx = 0 := hqx.unique (hasDerivAt_const (0 : ℝ) (q_no_time 0 0))
    have hqxx_eq : qxx = 0 := hqxx.unique (hasDerivAt_const_deriv (0 : ℝ) (q_no_time 0 0))
    rw [hqt_eq, hqx_eq, hqxx_eq] at heq
    have hq0 : q_no_time 0 0 = 2 := by simp [q_no_time, ρ]
    have hnorm : Complex.normSq (2 : ℂ) = 4 := by rw [Complex.normSq_ofNat]; norm_num
    rw [hq0, hnorm] at heq; norm_num at heq

/-! ### Section 4: Finite one-parameter Lie point symmetry groups -/

/-- Time translation action `(T_ε f)(t, x) = f(t + ε, x)` generated by `X_1 = ∂_t`. -/
def timeTranslate (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := f (t + ε) x

lemma timeTranslate_def (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeTranslate ε f t x = f (t + ε) x := rfl

@[simp] lemma timeTranslate_apply (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeTranslate ε f t x = f (t + ε) x := rfl

/-- Space translation action `(S_ε f)(t, x) = f(t, x + ε)` generated by `X_2 = ∂_x`. -/
def spaceTranslate (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := f t (x + ε)

lemma spaceTranslate_def (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceTranslate ε f t x = f t (x + ε) := rfl

@[simp] lemma spaceTranslate_apply (ε : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spaceTranslate ε f t x = f t (x + ε) := rfl

/-- Time-translation invariance of the Madelung hydrodynamic system (`X_1 = ∂_t`). -/
theorem isMadelungSolution_timeTranslate {δ ε : ℝ} {ρ u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hsol : IsMadelungSolution δ ρ u U) :
    IsMadelungSolution δ (timeTranslate ε ρ) (timeTranslate ε u) {p | (p.1 + ε, p.2) ∈ U} := by
  intro ⟨t, x⟩ hp
  obtain ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, hρx, hρxx, hut, hux, hQx, hcont, hmom⟩ :=
    hsol (t + ε, x) hp
  exact ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx,
    by simpa [timeTranslate] using hρt.comp_add_const t ε, hρx, hρxx,
    by simpa [timeTranslate] using hut.comp_add_const t ε, hux, hQx, hcont, hmom⟩

/-- Space-translation invariance of the Madelung hydrodynamic system (`X_2 = ∂_x`). -/
theorem isMadelungSolution_spaceTranslate {δ ε : ℝ} {ρ u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hsol : IsMadelungSolution δ ρ u U) :
    IsMadelungSolution δ (spaceTranslate ε ρ) (spaceTranslate ε u) {p | (p.1, p.2 + ε) ∈ U} := by
  intro ⟨t, x⟩ hp
  obtain ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, hρx, hρxx, hut, hux, hQx, hcont, hmom⟩ :=
    hsol (t, x + ε) hp
  have hd1 : ∀ y, deriv (fun z ↦ spaceTranslate ε ρ t z) y = deriv (fun z ↦ ρ t z) (y + ε) :=
    fun y ↦ by simpa [spaceTranslate] using deriv_comp_add_const (fun z ↦ ρ t z) ε y
  have hd2 : ∀ y, deriv (deriv (fun z ↦ spaceTranslate ε ρ t z)) y =
      deriv (deriv (fun z ↦ ρ t z)) (y + ε) := fun y ↦ by
    rw [show deriv (fun z ↦ spaceTranslate ε ρ t z) = fun z ↦ deriv (fun w ↦ ρ t w) (z + ε) from
      funext hd1]
    exact deriv_comp_add_const (deriv (fun w ↦ ρ t w)) ε y
  refine ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, ?_, ?_, hut, ?_, ?_, hcont, hmom⟩
  · simpa [spaceTranslate] using hρx.comp_add_const x ε
  · simpa only [hd1] using hρxx.comp_add_const x ε
  · simpa [spaceTranslate] using hux.comp_add_const x ε
  · have h := hQx.comp_add_const x ε
    rwa [show (fun y ↦ quantumPotential (ρ t (y + ε)) (deriv (fun z ↦ ρ t z) (y + ε))
        (deriv (deriv (fun z ↦ ρ t z)) (y + ε))) =
      fun y ↦ quantumPotential (spaceTranslate ε ρ t y)
        (deriv (fun z ↦ spaceTranslate ε ρ t z) y)
        (deriv (deriv (fun z ↦ spaceTranslate ε ρ t z)) y) from
      funext fun y ↦ by rw [spaceTranslate_apply, hd1 y, hd2 y]] at h

/-- Time component of the scaling-Galilean transformation: `t ↦ λ^2 t`. -/
def scaleTime (l t : ℝ) : ℝ := l ^ 2 * t

lemma scaleTime_def (l t : ℝ) : scaleTime l t = l ^ 2 * t := rfl
@[simp] lemma scaleTime_apply (l t : ℝ) : scaleTime l t = l ^ 2 * t := rfl

/-- Space component of the scaling-Galilean transformation: `x ↦ λ x + (λ - λ^2) t / δ`. -/
noncomputable def scaleSpace (δ l t x : ℝ) : ℝ := l * x + (l - l ^ 2) * t / δ

lemma scaleSpace_def (δ l t x : ℝ) : scaleSpace δ l t x = l * x + (l - l ^ 2) * t / δ := rfl
@[simp] lemma scaleSpace_apply (δ l t x : ℝ) :
    scaleSpace δ l t x = l * x + (l - l ^ 2) * t / δ := rfl

/-- Density pullback under the scaling-Galilean transformation:
`ρ̃(t, x) = λ ρ(λ^2 t, λ x + (λ - λ^2) t / δ)`. -/
noncomputable def scaleRho (δ l : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  l * ρ (scaleTime l t) (scaleSpace δ l t x)

lemma scaleRho_def (δ l : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleRho δ l ρ t x = l * ρ (scaleTime l t) (scaleSpace δ l t x) := rfl
@[simp] lemma scaleRho_apply (δ l : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleRho δ l ρ t x = l * ρ (scaleTime l t) (scaleSpace δ l t x) := rfl

/-- Velocity pullback under the scaling-Galilean transformation:
`ũ(t, x) = -1 / δ + λ (u(λ^2 t, λ x + (λ - λ^2) t / δ) + 1 / δ)`. -/
noncomputable def scaleU (δ l : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -1 / δ + l * (u (scaleTime l t) (scaleSpace δ l t x) + 1 / δ)

lemma scaleU_def (δ l : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleU δ l u t x = -1 / δ + l * (u (scaleTime l t) (scaleSpace δ l t x) + 1 / δ) := rfl
@[simp] lemma scaleU_apply (δ l : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleU δ l u t x = -1 / δ + l * (u (scaleTime l t) (scaleSpace δ l t x) + 1 / δ) := rfl

/-- Identity law for `scaleTime` at scaling parameter `1`. -/
lemma scaleTime_one (t : ℝ) : scaleTime 1 t = t := by simp [scaleTime]
/-- Multiplicative composition law for `scaleTime`. -/
lemma scaleTime_mul (l₁ l₂ t : ℝ) : scaleTime l₁ (scaleTime l₂ t) = scaleTime (l₁ * l₂) t := by
  simp only [scaleTime]; ring
/-- Identity law for `scaleSpace` at scaling parameter `1`. -/
lemma scaleSpace_one (δ t x : ℝ) : scaleSpace δ 1 t x = x := by simp [scaleSpace]
/-- Multiplicative composition law for `scaleSpace`. -/
lemma scaleSpace_mul (δ l₁ l₂ t x : ℝ) :
    scaleSpace δ l₁ (scaleTime l₂ t) (scaleSpace δ l₂ t x) = scaleSpace δ (l₁ * l₂) t x := by
  simp only [scaleTime, scaleSpace]; ring
/-- Identity law for `scaleRho` at scaling parameter `1`. -/
lemma scaleRho_one (δ : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) : scaleRho δ 1 ρ t x = ρ t x := by
  simp [scaleRho]
/-- Multiplicative composition law for `scaleRho`. -/
lemma scaleRho_mul (δ l₁ l₂ : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleRho δ l₂ (scaleRho δ l₁ ρ) t x = scaleRho δ (l₁ * l₂) ρ t x := by
  simp only [scaleRho, scaleTime_mul, scaleSpace_mul]; ring
/-- Identity law for `scaleU` at scaling parameter `1`. -/
lemma scaleU_one (δ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : scaleU δ 1 u t x = u t x := by
  simp only [scaleU, scaleTime_one, scaleSpace_one, one_mul]; ring
/-- Multiplicative composition law for `scaleU`. -/
lemma scaleU_mul (δ l₁ l₂ : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    scaleU δ l₂ (scaleU δ l₁ u) t x = scaleU δ (l₁ * l₂) u t x := by
  simp only [scaleU, scaleTime_mul, scaleSpace_mul]; ring

/-- Infinitesimal time generator of `scaleTime` at `λ = 1`: `∂_λ (λ^2 t)|_{λ=1} = 2 t`. -/
theorem hasDerivAt_scaleTime_one (t : ℝ) : HasDerivAt (fun l ↦ scaleTime l t) (2 * t) 1 := by
  simpa [scaleTime] using (hasDerivAt_sq_real (hasDerivAt_id (1 : ℝ))).mul_const t

/-- Infinitesimal space generator of `scaleSpace` at `λ = 1`: `x - t / δ`. -/
theorem hasDerivAt_scaleSpace_one (δ t x : ℝ) :
    HasDerivAt (fun l ↦ scaleSpace δ l t x) (x - t / δ) 1 := by
  have h1 : HasDerivAt (fun l : ℝ ↦ l * x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).mul_const x
  have hsq : HasDerivAt (fun l : ℝ ↦ l ^ 2) 2 1 := by
    simpa using hasDerivAt_sq_real (hasDerivAt_id (1 : ℝ))
  have h2 : HasDerivAt (fun l : ℝ ↦ l - l ^ 2) (-1 : ℝ) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).sub hsq
    change HasDerivAt (fun l : ℝ ↦ l - l ^ 2) (1 - 2) 1 at h; convert h using 1; ring
  have hsum := h1.add ((h2.mul_const t).div_const δ)
  change HasDerivAt (fun l : ℝ ↦ scaleSpace δ l t x) (x + -1 * t / δ) 1 at hsum
  convert hsum using 1; ring

private lemma hasFDerivAt_of_partials {f : ℝ → ℝ → ℝ} {T X ft fx : ℝ}
    (hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (T, X))
    (hft : HasDerivAt (fun s ↦ f s X) ft T) (hfx : HasDerivAt (fun y ↦ f T y) fx X) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ f q.1 q.2)
      (ft • ContinuousLinearMap.fst ℝ ℝ ℝ + fx • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, X) := by
  have hL := hdiff.hasFDerivAt
  set L := fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (T, X)
  have h1 : L (1, 0) = ft := by
    have h := hL.comp_hasDerivAt T ((hasDerivAt_id T).prodMk (hasDerivAt_const T X))
    change HasDerivAt (fun s ↦ f s X) (L ((1 : ℝ), (0 : ℝ))) T at h; exact h.unique hft
  have h2 : L (0, 1) = fx := by
    have h := hL.comp_hasDerivAt X ((hasDerivAt_const X T).prodMk (hasDerivAt_id X))
    change HasDerivAt (fun y ↦ f T y) (L ((0 : ℝ), (1 : ℝ))) X at h; exact h.unique hfx
  have hLeq : L = ft • ContinuousLinearMap.fst ℝ ℝ ℝ + fx • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; rintro ⟨v1, v2⟩
    rw [show (v1, v2) = v1 • ((1 : ℝ), (0 : ℝ)) + v2 • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
      map_add, map_smul, map_smul, h1, h2]
    simp [smul_eq_mul, mul_comm]
  rwa [← hLeq]

private lemma hasDerivAt_comp_affine_prod {f : ℝ → ℝ → ℝ} {a b c t ft fx : ℝ}
    (hf : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (ft • ContinuousLinearMap.fst ℝ ℝ ℝ + fx • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (a * t, b * t + c)) :
    HasDerivAt (fun s ↦ f (a * s) (b * s + c)) (a * ft + b * fx) t := by
  have hg1 : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  have hg2 : HasDerivAt (fun s ↦ b * s + c) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).add_const c
  have h := hf.comp_hasDerivAt t (hg1.prodMk hg2)
  change HasDerivAt (fun s ↦ f (a * s) (b * s + c)) _ t at h
  convert h using 1; simp [smul_eq_mul, mul_comm]

private lemma hasDerivAt_scaleSpace (δ l t x : ℝ) :
    HasDerivAt (fun y ↦ scaleSpace δ l t y) l x := by
  have h := ((hasDerivAt_id x).const_mul l).add_const ((l - l ^ 2) * t / δ)
  convert h using 1
  · ext y; simp [scaleSpace]
  · ring

private lemma hasDerivAt_comp_scale {g : ℝ → ℝ} {δ l t x g' k : ℝ}
    (hg : HasDerivAt g g' (scaleSpace δ l t x)) :
    HasDerivAt (fun y ↦ k * g (scaleSpace δ l t y)) (k * l * g') x := by
  have h := (hg.comp x (hasDerivAt_scaleSpace δ l t x)).const_mul k
  change HasDerivAt (fun y ↦ k * g (scaleSpace δ l t y)) (k * (g' * l)) x at h
  convert h using 1; ring

/-- Scaling-Galilean invariance of the Madelung hydrodynamic system (`δ ≠ 0`, `λ > 0`): if `(ρ, u)`
is a jointly Fréchet-differentiable Madelung solution on an open domain `U`, then
`(scaleRho δ λ ρ, scaleU δ λ u)` is a Madelung solution on the pulled-back open domain. -/
theorem isMadelungSolution_scale {δ l : ℝ} {ρ u : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hδ : δ ≠ 0) (hl : 0 < l) (hU : IsOpen U) (hsol : IsMadelungSolution δ ρ u U)
    (hdiffρ : ∀ p ∈ U, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ρ q.1 q.2) p)
    (hdiffu : ∀ p ∈ U, DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) p) :
    IsMadelungSolution δ (scaleRho δ l ρ) (scaleU δ l u)
      {p | (scaleTime l p.1, scaleSpace δ l p.1 p.2) ∈ U} := by
  intro ⟨t, x⟩ hp
  set T : ℝ := scaleTime l t; set X : ℝ := scaleSpace δ l t x; set c : ℝ := (l - l ^ 2) / δ
  have hl_ne : l ≠ 0 := hl.ne'
  obtain ⟨hρpos, ρt, ρx, ρxx, ut, ux, Qx, hρt, hρx, hρxx, hut, hux, hQx, hcont, hmom⟩ :=
    hsol (T, X) hp
  have hFρ := hasFDerivAt_of_partials (hdiffρ (T, X) hp) hρt hρx
  have hFu := hasFDerivAt_of_partials (hdiffu (T, X) hp) hut hux
  have hTX_eq : (l ^ 2 * t, c * t + l * x) = (T, X) :=
    Prod.ext rfl (by simp only [X, scaleSpace, c]; ring)
  have hρ_time : HasDerivAt (fun s ↦ scaleRho δ l ρ s x) (l * (l ^ 2 * ρt + c * ρx)) t := by
    have h := (hasDerivAt_comp_affine_prod (f := ρ) (a := l ^ 2) (b := c) (c := l * x) (t := t)
      (hTX_eq.symm ▸ hFρ)).const_mul l
    change HasDerivAt (fun s ↦ l * ρ (l ^ 2 * s) (c * s + l * x)) _ t at h
    convert h using 1; ext s; simp only [scaleRho, scaleTime, scaleSpace, c]; ring_nf
  have hu_time : HasDerivAt (fun s ↦ scaleU δ l u s x) (l * (l ^ 2 * ut + c * ux)) t := by
    have h := (((hasDerivAt_comp_affine_prod (f := u) (a := l ^ 2) (b := c) (c := l * x)
      (t := t) (hTX_eq.symm ▸ hFu)).add_const (1 / δ)).const_mul l).const_add (-1 / δ)
    change HasDerivAt (fun s ↦ -1 / δ + l * (u (l ^ 2 * s) (c * s + l * x) + 1 / δ)) _ t at h
    convert h using 1; ext s; simp only [scaleU, scaleTime, scaleSpace, c]; ring_nf
  have hρ_x : HasDerivAt (fun y ↦ scaleRho δ l ρ t y) (l ^ 2 * ρx) x := by
    have h := hasDerivAt_comp_scale (g := fun z ↦ ρ T z) (δ := δ) (l := l) (t := t) (k := l) hρx
    change HasDerivAt (fun y ↦ scaleRho δ l ρ t y) (l * l * ρx) x at h
    convert h using 1; ring
  have hu_x : HasDerivAt (fun y ↦ scaleU δ l u t y) (l ^ 2 * ux) x := by
    have h := (((hux.comp x (hasDerivAt_scaleSpace δ l t x)).add_const (1 / δ)).const_mul
      l).const_add (-1 / δ)
    change HasDerivAt (fun y ↦ scaleU δ l u t y) (l * (ux * l)) x at h
    convert h using 1; ring
  have hU_ev : ∀ᶠ y in nhds x, (T, scaleSpace δ l t y) ∈ U :=
    (show Continuous (fun y ↦ (T, scaleSpace δ l t y)) from by
      unfold scaleSpace; fun_prop).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  have hd1_ev : (fun y ↦ deriv (fun z ↦ scaleRho δ l ρ t z) y) =ᶠ[nhds x]
      (fun y ↦ l ^ 2 * deriv (fun z ↦ ρ T z) (scaleSpace δ l t y)) := by
    filter_upwards [hU_ev] with y hy
    obtain ⟨_, _, ρxy, _, _, _, _, _, hρxy, _, _, _, _, _, _⟩ := hsol (T, scaleSpace δ l t y) hy
    have hsy := hasDerivAt_comp_scale (g := fun z ↦ ρ T z) (δ := δ) (l := l) (t := t) (k := l) hρxy
    change HasDerivAt (fun z ↦ scaleRho δ l ρ t z) (l * l * ρxy) y at hsy
    rw [hsy.deriv, hρxy.deriv]; ring
  have hρ_xx : HasDerivAt (fun y ↦ deriv (fun z ↦ scaleRho δ l ρ t z) y) (l ^ 3 * ρxx) x := by
    have h := hasDerivAt_comp_scale (g := fun z ↦ deriv (fun w ↦ ρ T w) z)
      (δ := δ) (l := l) (t := t) (k := l ^ 2) hρxx
    have h' : HasDerivAt (fun y ↦ l ^ 2 * deriv (fun z ↦ ρ T z) (scaleSpace δ l t y))
        (l ^ 3 * ρxx) x := by convert h using 1; ring
    exact h'.congr_of_eventuallyEq hd1_ev
  have hd2_ev : (fun y ↦ deriv (deriv (fun z ↦ scaleRho δ l ρ t z)) y) =ᶠ[nhds x]
      (fun y ↦ l ^ 3 * deriv (deriv (fun z ↦ ρ T z)) (scaleSpace δ l t y)) := by
    filter_upwards [hU_ev, hd1_ev.eventually_nhds] with y hy hloc_d1
    obtain ⟨_, _, _, ρxxy, _, _, _, _, _, hρxxy, _, _, _, _, _⟩ := hsol (T, scaleSpace δ l t y) hy
    have hcomp : HasDerivAt (fun z ↦ l ^ 2 * deriv (fun w ↦ ρ T w) (scaleSpace δ l t z))
        (l ^ 2 * l * ρxxy) y :=
      hasDerivAt_comp_scale (g := fun z ↦ deriv (fun w ↦ ρ T w) z)
        (δ := δ) (l := l) (t := t) (k := l ^ 2) hρxxy
    rw [(hcomp.congr_of_eventuallyEq hloc_d1).deriv, hρxxy.deriv]; ring
  have hQ_ev :
      (fun y ↦ quantumPotential (scaleRho δ l ρ t y)
        (deriv (fun z ↦ scaleRho δ l ρ t z) y)
        (deriv (deriv (fun z ↦ scaleRho δ l ρ t z)) y)) =ᶠ[nhds x]
      (fun y ↦ l ^ 2 * quantumPotential (ρ T (scaleSpace δ l t y))
        (deriv (fun z ↦ ρ T z) (scaleSpace δ l t y))
        (deriv (deriv (fun z ↦ ρ T z)) (scaleSpace δ l t y))) := by
    filter_upwards [hU_ev, hd1_ev, hd2_ev] with y hy h1y h2y
    have hρy_ne : ρ T (scaleSpace δ l t y) ≠ 0 := (hsol (T, scaleSpace δ l t y) hy).1.ne'
    rw [h1y, h2y, scaleRho_apply, quantumPotential_def, quantumPotential_def]
    change (l ^ 2 * deriv (fun z ↦ ρ T z) (scaleSpace δ l t y)) ^ 2 /
        (8 * (l * ρ T (scaleSpace δ l t y)) ^ 2) -
        l ^ 3 * deriv (deriv (fun z ↦ ρ T z)) (scaleSpace δ l t y) /
        (4 * (l * ρ T (scaleSpace δ l t y))) = _
    field_simp [hl_ne, hρy_ne]
  have hQ_x : HasDerivAt
      (fun y ↦ quantumPotential (scaleRho δ l ρ t y)
        (deriv (fun z ↦ scaleRho δ l ρ t z) y)
        (deriv (deriv (fun z ↦ scaleRho δ l ρ t z)) y)) (l ^ 3 * Qx) x := by
    have h := hasDerivAt_comp_scale
      (g := fun z ↦ quantumPotential (ρ T z) (deriv (fun w ↦ ρ T w) z)
        (deriv (deriv (fun w ↦ ρ T w)) z)) (δ := δ) (l := l) (t := t) (k := l ^ 2) hQx
    have h' : HasDerivAt
        (fun y ↦ l ^ 2 * quantumPotential (ρ T (scaleSpace δ l t y))
          (deriv (fun z ↦ ρ T z) (scaleSpace δ l t y))
          (deriv (deriv (fun z ↦ ρ T z)) (scaleSpace δ l t y))) (l ^ 3 * Qx) x := by
      convert h using 1; ring
    exact h'.congr_of_eventuallyEq hQ_ev
  refine ⟨mul_pos hl hρpos, l * (l ^ 2 * ρt + c * ρx), l ^ 2 * ρx, l ^ 3 * ρxx,
    l * (l ^ 2 * ut + c * ux), l ^ 2 * ux, l ^ 3 * Qx,
    hρ_time, hρ_x, hρ_xx, hu_time, hu_x, hQ_x, ?_, ?_⟩
  · simp only [scaleRho, scaleU, c]
    rw [show l * (l ^ 2 * ρt + (l - l ^ 2) / δ * ρx) +
        (l ^ 2 * ρx * (-1 / δ + l * (u T X + 1 / δ)) +
          l * ρ T X * (l ^ 2 * ux) + δ * (l * ρ T X) * (l ^ 2 * ρx)) =
        l ^ 3 * (ρt + (ρx * u T X + ρ T X * ux + δ * ρ T X * ρx)) from by
      field_simp [hδ]; ring, hcont, mul_zero]
  · simp only [scaleRho, scaleU, c]
    rw [show l * (l ^ 2 * ut + (l - l ^ 2) / δ * ux) +
        (-1 / δ + l * (u T X + 1 / δ)) * (l ^ 2 * ux) + l ^ 2 * ρx +
        δ * (l ^ 2 * ρx * (-1 / δ + l * (u T X + 1 / δ)) + l * ρ T X * (l ^ 2 * ux)) +
        l ^ 3 * Qx =
        l ^ 3 * (ut + u T X * ux + ρx + δ * (ρx * u T X + ρ T X * ux) + Qx) from by
      field_simp [hδ]; ring, hmom, mul_zero]

/-! ### Section 5: First prolongation on the continuity equation -/

/-- The continuity equation residual `Δ_1 = ρ_t + ρ_x u + ρ u_x + δ ρ ρ_x`. -/
def continuityResidual (δ ρ u ρt ρx ux : ℝ) : ℝ := ρt + ρx * u + ρ * ux + δ * ρ * ρx

lemma continuityResidual_def (δ ρ u ρt ρx ux : ℝ) :
    continuityResidual δ ρ u ρt ρx ux = ρt + ρx * u + ρ * ux + δ * ρ * ρx := rfl

@[simp]
lemma continuityResidual_apply (δ ρ u ρt ρx ux : ℝ) :
    continuityResidual δ ρ u ρt ρx ux = ρt + ρx * u + ρ * ux + δ * ρ * ρx := rfl

/-- First prolongation of an affine point vector field `(ξ^t, ξ^x, η^ρ, η^u)` with coordinate
partials `(ξt_t, ξt_x, ξx_t, ξx_x, ηρ_ρ, ηρ_u, ηu_ρ, ηu_u)` acting on `continuityResidual`. -/
def prolongation1Continuity
    (δ ρ u ρt ρx ut ux ηρ ηu ξt_t ξt_x ξx_t ξx_x ηρ_ρ ηρ_u ηu_ρ ηu_u : ℝ) : ℝ :=
  let ηρ_t := ηρ_ρ * ρt + ηρ_u * ut - ρt * ξt_t - ρx * ξx_t
  let ηρ_x := ηρ_ρ * ρx + ηρ_u * ux - ρt * ξt_x - ρx * ξx_x
  let ηu_x := ηu_ρ * ρx + ηu_u * ux - ut * ξt_x - ux * ξx_x
  (ux + δ * ρx) * ηρ + ρx * ηu + ηρ_t + (u + δ * ρ) * ηρ_x + ρ * ηu_x

lemma prolongation1Continuity_def
    (δ ρ u ρt ρx ut ux ηρ ηu ξt_t ξt_x ξx_t ξx_x ηρ_ρ ηρ_u ηu_ρ ηu_u : ℝ) :
    prolongation1Continuity δ ρ u ρt ρx ut ux ηρ ηu ξt_t ξt_x ξx_t ξx_x ηρ_ρ ηρ_u ηu_ρ ηu_u =
      (ux + δ * ρx) * ηρ + ρx * ηu + (ηρ_ρ * ρt + ηρ_u * ut - ρt * ξt_t - ρx * ξx_t) +
        (u + δ * ρ) * (ηρ_ρ * ρx + ηρ_u * ux - ρt * ξt_x - ρx * ξx_x) +
        ρ * (ηu_ρ * ρx + ηu_u * ux - ut * ξt_x - ux * ξx_x) := rfl

/-- First-prolongation invariance of `continuityResidual` under `Y_3` (`δ ≠ 0`):
`pr^(1)(Y_3)(Δ_1) = -3 Δ_1`. -/
theorem prolongation1_Y3_continuity {δ : ℝ} (hδ : δ ≠ 0) (ρ u ρt ρx ut ux : ℝ) :
    prolongation1Continuity δ ρ u ρt ρx ut ux (-ρ) (-(u + 1 / δ)) 2 0 (-1 / δ) 1 (-1) 0 0 (-1) =
      -3 * continuityResidual δ ρ u ρt ρx ux := by
  rw [prolongation1Continuity_def, continuityResidual_def]; field_simp [hδ]; ring

/-- First-prolongation invariance of `continuityResidual` under `X_{3,\mathrm{true}} = δ Y_3`:
`pr^(1)(X_{3,\mathrm{true}})(Δ_1) = -3 δ Δ_1`. -/
theorem prolongation1_X3True_continuity (δ ρ u ρt ρx ut ux : ℝ) :
    prolongation1Continuity δ ρ u ρt ρx ut ux
      (-δ * ρ) (-(1 + δ * u)) (2 * δ) 0 (-1) δ (-δ) 0 0 (-δ) =
      -3 * δ * continuityResidual δ ρ u ρt ρx ux := by
  rw [prolongation1Continuity_def, continuityResidual_def]; ring

/-- First-prolongation non-invariance of `continuityResidual` under the unscaled vector field
`2 t ∂_t + (δ x - t) ∂_x - ρ ∂_ρ - (1 + δ u) ∂_u`: at `δ = 2` and `(ρ, u, ρ_t, ρ_x, u_x) =
(1, 0, -3, 1, 1)`, `Δ_1 = 0` while `pr^(1)(X)(Δ_1) = -4 ≠ 0`. -/
theorem prolongation1_paper_X3_continuity_ne_zero (ut : ℝ) :
    continuityResidual 2 1 0 (-3) 1 1 = 0 ∧
    prolongation1Continuity 2 1 0 (-3) 1 ut 1 (-1) (-(1 + 2 * 0)) 2 0 (-1) 2 (-1) 0 0 (-2) = -4 :=
  ⟨by norm_num [continuityResidual_def], by rw [prolongation1Continuity_def]; ring⟩

/-! ### Section 6: Plane-wave non-vacuity witnesses -/

/-- Plane-wave solution of the gCLL PDE with amplitude `√c` (`c > 0`) and wavenumber `k`. -/
noncomputable def planeWaveQ (δ c k : ℝ) (t x : ℝ) : ℂ :=
  (Real.sqrt c : ℂ) *
    Complex.exp (Complex.I * ((k * x - ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) * t : ℝ) : ℂ))

lemma planeWaveQ_def (δ c k t x : ℝ) :
    planeWaveQ δ c k t x = (Real.sqrt c : ℂ) *
      Complex.exp (Complex.I * ((k * x - ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) * t : ℝ) : ℂ)) :=
  rfl

/-- Constant density profile `ρ(t, x) = c` of a plane-wave Madelung solution. -/
def planeWaveRho (c : ℝ) (_t _x : ℝ) : ℝ := c

lemma planeWaveRho_def (c t x : ℝ) : planeWaveRho c t x = c := rfl

@[simp] lemma planeWaveRho_apply (c t x : ℝ) : planeWaveRho c t x = c := rfl

/-- Constant velocity profile `u(t, x) = k` of a plane-wave Madelung solution. -/
def planeWaveU (k : ℝ) (_t _x : ℝ) : ℝ := k

lemma planeWaveU_def (k t x : ℝ) : planeWaveU k t x = k := rfl

@[simp] lemma planeWaveU_apply (k t x : ℝ) : planeWaveU k t x = k := rfl

/-- Constant positive density `c > 0` and velocity `k` solve the Madelung system on `ℝ × ℝ`. -/
theorem isMadelungSolution_planeWave (δ : ℝ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    IsMadelungSolution δ (planeWaveRho c) (planeWaveU k) Set.univ :=
  isMadelungSolution_const δ hc k

/-- Every plane wave `planeWaveQ δ c k` (`c > 0`) solves the gCLL PDE on `ℝ × ℝ`. -/
theorem isGCLLSolution_planeWave (δ : ℝ) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    IsGCLLSolution δ (planeWaveQ δ c k) Set.univ := by
  let θ : ℝ → ℝ → ℝ := fun t x ↦ k * x - ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) * t
  apply isGCLLSolution_of_madelung_phase (ρ := planeWaveRho c) (θ := θ) (u := planeWaveU k)
  intro ⟨t, x⟩ _
  refine ⟨hc, ?_, 0, 0, 0, -((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k), 0,
    hasDerivAt_const t c, hasDerivAt_const x c, hasDerivAt_const_deriv x c, ?_,
    hasDerivAt_const x k, by ring, ?_⟩
  · exact Filter.Eventually.of_forall fun y ↦ ⟨hc, differentiableAt_const c, by
      have hkx : HasDerivAt (fun z ↦ k * z) k y := by simpa using (hasDerivAt_id y).const_mul k
      simpa [θ, planeWaveU] using hkx.sub_const (((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) * t)⟩
  · have ht : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) * s)
        ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k) t := by
      simpa using (hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * k ^ 2 + c + δ * c * k)
    simpa [θ] using ht.const_sub (k * x)
  · simp only [planeWaveRho, planeWaveU, quantumPotential_apply]; ring

end

end Papers.arxiv_2109_02060
