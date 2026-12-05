module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12163.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional and General Two-Dimensional Vector Fields (Sections 4 and 6)

Formalization of Sections 4 and 6 of Bollt and Ross (*Is the Finite-Time Lyapunov Exponent Field a
Koopman Eigenfunction?*, `arXiv:2109.12163v1`), together with sharp repairs and counterexamples
for the unrestricted claims in those sections:

- **Section 4 (1D vector fields)**: equivalence between the Koopman PDE for `s_1 = f'` and
  `f''(x) f(x) = lambda f'(x)`, the `lambda = 0` affine solution `f(x) = a x + b` with explicit
  global flow equivariance, sharp impossibility repairs for polynomials (`P' = 0`) and for `C^1`
  functions with a zero (`f' = 0`), and a global `C^\infty` non-vanishing counterexample
  `f_lambda(x) = L⁻¹(lambda x)` with explicit global flow `Phi(t, x)`.
- **Section 6 (General 2D vector fields)**: formulation of the `s_2` Koopman PDE, the zero-shear
  condition `du/dy = -dv/dx`, sharp `min`/`max` formulas for `s_1` and `s_2`, the simplified
  second-order PDEs on `{dv/dy <= du/dx}` and swapped PDEs on `{du/dx <= dv/dy}`, and the
  counterexample at `(3, 0)` using the paper's own cubic vector field.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace ContDiff

namespace Papers.arxiv_2109_12163

/-! ### 1. Section 4: 1D Vector Fields, Attraction Rate, and Koopman PDE -/

section OneDimVectorFields

private lemma hasDerivAt_lineVec1 (x : ℝ) :
    HasDerivAt lineVec1 (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)) x := by
  have heq : lineVec1 = fun t : ℝ ↦ t • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ) := by
    ext t i; fin_cases i; simp [lineVec1_zero, EuclideanSpace.single]
  rw [heq]
  have h := (hasDerivAt_id x).smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ))
  simpa only [id_eq, one_smul] using h

private lemma continuous_proj0_fin1 :
    Continuous (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous

private lemma lineVec1_surjective : Function.Surjective lineVec1 :=
  fun q ↦ ⟨q 0, lineVec1_eta q⟩

/-- In 1D (`EuclideanSpace ℝ (Fin 1)`), the attraction rate at `lineVec1 x` equals `deriv f x`
whenever `f` is differentiable at `x`. -/
theorem attractionRate_lineVecField_lineVec1 {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    attractionRate (lineVecField f) (lineVec1 x) = deriv f x := by
  have h : HasDerivAt f (deriv f x) ((lineVec1 x) 0) := by
    simpa only [lineVec1_zero] using hf.hasDerivAt
  exact attractionRate_lineVecField h

/-- Orbit equivalence between scalar ODEs `x' = f(x)` and `HasOrbitOn (lineVecField f)`. -/
theorem hasOrbitOn_lineVecField_iff {f : ℝ → ℝ} {M : Set ℝ} {J : Set ℝ} {γ : ℝ → ℝ} :
    HasOrbitOn (lineVecField f) (lineVec1 '' M) J (fun t ↦ lineVec1 (γ t)) ↔
      ∀ t ∈ J, γ t ∈ M ∧ HasDerivAt γ (f (γ t)) t := by
  rw [hasOrbitOn_iff]
  constructor
  · intro h t ht
    obtain ⟨hmem, hd⟩ := h t ht
    refine ⟨?_, ?_⟩
    · rcases hmem with ⟨y, hyM, hy⟩
      have hy0 : y = γ t := by simpa [lineVec1_zero] using congrArg (· 0) hy
      rwa [← hy0]
    · have hp := (EuclideanSpace.proj (𝕜 := ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
      change HasDerivAt (fun s ↦ lineVec1 (γ s) 0) (lineVecField f (lineVec1 (γ t)) 0) t at hp
      simpa only [lineVec1_zero, lineVecField_apply_zero] using hp
  · intro h t ht
    obtain ⟨htM, hd⟩ := h t ht
    refine ⟨⟨γ t, htM, rfl⟩, ?_⟩
    have hc := (hasDerivAt_lineVec1 (γ t)).hasFDerivAt.comp_hasDerivAt t hd
    refine hc.congr_deriv ?_
    ext i; fin_cases i
    simp [lineVecField_apply_zero, lineVec1_zero, EuclideanSpace.single]

/-- Action of `koopmanGenOp (lineVecField f)` on a real scalar observable `φ (p 0)`. -/
theorem koopmanGenOp_lineVecField_real {f φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenOp (lineVecField f) (fun p ↦ φ (p 0)) (lineVec1 x) = f x * deriv φ x := by
  have hproj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) (lineVec1 x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ φ (p 0))
      (deriv φ x • EuclideanSpace.proj (𝕜 := ℝ) 0) (lineVec1 x) :=
    HasDerivAt.comp_hasFDerivAt_of_eq (lineVec1 x) hφ.hasDerivAt hproj (lineVec1_zero x).symm
  rw [koopmanGenOp_def, hcomp.fderiv]
  simp [lineVecField_apply_zero, lineVec1_zero, smul_eq_mul, mul_comm]

/-- Action of `koopmanGenOp (lineVecField f)` on a complex scalar observable `φ (p 0)`. -/
theorem koopmanGenOp_lineVecField_complex {f : ℝ → ℝ} {φ : ℝ → ℂ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenOp (lineVecField f) (fun p ↦ φ (p 0)) (lineVec1 x) = (f x : ℂ) * deriv φ x := by
  have hproj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) (lineVec1 x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ φ (p 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (deriv φ x)) (lineVec1 x) := by
    have hφ' : HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ x))
        ((lineVec1 x) 0) := by
      simpa only [lineVec1_zero] using hφ.hasDerivAt.hasFDerivAt
    have h0 := hφ'.comp (lineVec1 x) hproj
    refine h0.congr_fderiv ?_
    ext u
    simp [ContinuousLinearMap.smulRight_apply]
  rw [koopmanGenOp_def, hcomp.fderiv]
  simp [lineVecField_apply_zero, lineVec1_zero, ContinuousLinearMap.smulRight_apply,
    Complex.real_smul]

private lemma attractionRate_lineVecField_eventuallyEq {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) {x : ℝ} (hx : x ∈ U) :
    attractionRate (lineVecField f) =ᶠ[𝓝 (lineVec1 x)] fun p ↦ deriv f (p 0) := by
  have hnhds : (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) ⁻¹' U ∈ 𝓝 (lineVec1 x) :=
    continuous_proj0_fin1.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx))
  filter_upwards [hnhds] with p hp
  exact attractionRate_lineVecField (hf (p 0) hp).hasDerivAt

/-- Infinitesimal Koopman generator of `s₁` in 1D equals `f''(x) * f(x)`. -/
theorem koopmanGenOp_attractionRate_lineVecField {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) {x : ℝ} (hx : x ∈ U)
    (hf2 : DifferentiableAt ℝ (deriv f) x) :
    DifferentiableAt ℝ (attractionRate (lineVecField f)) (lineVec1 x) ∧
      koopmanGenOp (lineVecField f) (attractionRate (lineVecField f)) (lineVec1 x) =
        deriv (deriv f) x * f x := by
  have hev := attractionRate_lineVecField_eventuallyEq hU hf hx
  have hproj : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) (lineVec1 x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  have hcomp_diff : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦ deriv f (p 0))
      (lineVec1 x) :=
    (HasDerivAt.comp_hasFDerivAt_of_eq (lineVec1 x) hf2.hasDerivAt hproj
      (lineVec1_zero x).symm).differentiableAt
  have hdiff : DifferentiableAt ℝ (attractionRate (lineVecField f)) (lineVec1 x) :=
    hcomp_diff.congr_of_eventuallyEq hev
  have hfd : fderiv ℝ (attractionRate (lineVecField f)) (lineVec1 x) =
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 1) ↦ deriv f (p 0)) (lineVec1 x) :=
    hev.fderiv_eq
  refine ⟨hdiff, ?_⟩
  rw [koopmanGenOp_def, hfd, ← koopmanGenOp_def, koopmanGenOp_lineVecField_real hf2, mul_comm]

/-- Equivalence between the real Koopman eigenfunction PDE for `s₁` in 1D on an open set `U` and
the ODE `f''(x) f(x) = λ f'(x)` (Equation (24)). -/
theorem isKoopmanPDE_attractionRate_lineVecField_iff_real {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hf2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv f) x)
    (lam : ℝ) :
    IsKoopmanPDE (lineVecField f) (lineVec1 '' U) lam (attractionRate (lineVecField f)) ↔
      ∀ x ∈ U, deriv (deriv f) x * f x = lam * deriv f x := by
  rw [isKoopmanPDE_iff]
  constructor
  · intro hpde x hx
    have hk := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).2
    have hx' := hpde (lineVec1 x) ⟨x, hx, rfl⟩
    rw [hk, attractionRate_lineVecField_lineVec1 (hf x hx)] at hx'
    exact hx'
  · intro heq p hp
    rcases hp with ⟨x, hx, rfl⟩
    have hk := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).2
    rw [hk, attractionRate_lineVecField_lineVec1 (hf x hx)]
    exact heq x hx

/-- Equivalence between the complex Koopman eigenfunction PDE for `s₁` in 1D on an open set `U`
and `f''(x) f(x) = λ f'(x)` for `λ : ℂ` (Equation (24)). -/
theorem isKoopmanPDE_attractionRate_lineVecField_iff_complex {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hf2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv f) x)
    (lam : ℂ) :
    IsKoopmanPDE (lineVecField f) (lineVec1 '' U) lam
        (fun p ↦ (attractionRate (lineVecField f) p : ℂ)) ↔
      ∀ x ∈ U, ((deriv (deriv f) x * f x : ℝ) : ℂ) = lam * ((deriv f x : ℝ) : ℂ) := by
  rw [isKoopmanPDE_iff]
  constructor
  · intro hpde x hx
    have hdiff := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).1
    have hk := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).2
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (lineVec1 x) hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ (attractionRate (lineVecField f) p : ℂ)) (lineVec1 x) = _ at hcomp
    have hx' := hpde (lineVec1 x) ⟨x, hx, rfl⟩
    rw [koopmanGenOp_def, hcomp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ← koopmanGenOp_def, hk, attractionRate_lineVecField_lineVec1 (hf x hx)] at hx'
    exact hx'
  · intro heq p hp
    rcases hp with ⟨x, hx, rfl⟩
    have hdiff := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).1
    have hk := (koopmanGenOp_attractionRate_lineVecField hU hf hx (hf2 x hx)).2
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (lineVec1 x) hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun p ↦ (attractionRate (lineVecField f) p : ℂ)) (lineVec1 x) = _ at hcomp
    rw [koopmanGenOp_def, hcomp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ← koopmanGenOp_def, hk, attractionRate_lineVecField_lineVec1 (hf x hx)]
    exact heq x hx

/-- **Integral form of the 1D Koopman PDE for `s₁ = g` (Equation (25))**: for `g : ℝ → ℝ`
continuous on `ℝ` and `f(x) = c + ∫_{x₀}^x g(s) ds`, we have `f'(x) = g(x)`, `s₁(f)(x) = g(x)`,
and when `g` is differentiable on `ℝ`, `s₁` solves the Koopman PDE with eigenvalue `λ` iff
`g'(x) (c + ∫_{x₀}^x g(s) ds) = λ g(x)` for all `x ∈ ℝ`. -/
theorem isKoopmanPDE_integral_iff_real {g : ℝ → ℝ} (hg : Continuous g) (x₀ c : ℝ) :
    (∀ x : ℝ, HasDerivAt (fun y ↦ c + ∫ s in x₀..y, g s) (g x) x) ∧
      (∀ x : ℝ,
        attractionRate (lineVecField (fun y ↦ c + ∫ s in x₀..y, g s)) (lineVec1 x) = g x) ∧
      (Differentiable ℝ g → ∀ lam : ℝ,
        IsKoopmanPDE (lineVecField (fun y ↦ c + ∫ s in x₀..y, g s)) univ lam
            (attractionRate (lineVecField (fun y ↦ c + ∫ s in x₀..y, g s))) ↔
          ∀ x : ℝ, deriv g x * (c + ∫ s in x₀..x, g s) = lam * g x) := by
  let f : ℝ → ℝ := fun y ↦ c + ∫ s in x₀..y, g s
  have hf : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    have hint : HasDerivAt (fun y ↦ ∫ s in x₀..y, g s) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable x₀ x)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    exact ((hasDerivAt_const x c).add hint).congr_deriv (zero_add (g x))
  have hderiv_f : deriv f = g := funext fun x ↦ (hf x).deriv
  have hs1 : ∀ x : ℝ, attractionRate (lineVecField f) (lineVec1 x) = g x := by
    intro x
    rw [attractionRate_lineVecField_lineVec1 (hf x).differentiableAt, hderiv_f]
  refine ⟨hf, hs1, fun hg_diff lam ↦ ?_⟩
  have hf2 : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ (deriv f) x := by
    intro x _
    rw [hderiv_f]
    exact hg_diff x
  have hiff := isKoopmanPDE_attractionRate_lineVecField_iff_real isOpen_univ
    (fun x _ ↦ (hf x).differentiableAt) hf2 lam
  rw [image_univ_of_surjective lineVec1_surjective] at hiff
  refine hiff.trans ⟨fun h x ↦ ?_, fun h x _ ↦ ?_⟩
  · have hx := h x (mem_univ x)
    rw [hderiv_f] at hx
    exact hx
  · rw [hderiv_f]
    exact h x

end OneDimVectorFields

/-! ### 2. Section 4: The `λ = 0` Affine Solution and Its Global Flow -/

section AffineSolution

/-- Explicit global scalar flow of the 1D affine ODE `x' = a x + b`, written uniformly via
`x * exp (a * t) + b * ∫ s in 0..t, exp (a * s)`. -/
noncomputable def affineFlow1D (a b t x : ℝ) : ℝ :=
  x * Real.exp (a * t) + b * ∫ s in (0 : ℝ)..t, Real.exp (a * s)

theorem affineFlow1D_def (a b t x : ℝ) :
    affineFlow1D a b t x = x * Real.exp (a * t) + b * ∫ s in (0 : ℝ)..t, Real.exp (a * s) := by
  rfl

/-- Lift of `affineFlow1D` to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def affineVecFlow1D (a b t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  lineVec1 (affineFlow1D a b t (p 0))

theorem affineVecFlow1D_def (a b t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    affineVecFlow1D a b t p = lineVec1 (affineFlow1D a b t (p 0)) := by rfl

@[simp]
theorem affineVecFlow1D_apply_zero (a b t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    affineVecFlow1D a b t p 0 = affineFlow1D a b t (p 0) := by
  simp [affineVecFlow1D_def]

private lemma hasDerivAt_affine_fun (a b x : ℝ) :
    HasDerivAt (fun y ↦ a * y + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

/-- The attraction rate of an affine 1D vector field `f(x) = a x + b` is constant `a`. -/
@[simp]
theorem attractionRate_affine1D (a b : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    attractionRate (lineVecField (fun y ↦ a * y + b)) p = a :=
  attractionRate_lineVecField (hasDerivAt_affine_fun a b (p 0))

/-- Constant `s₁ = a` solves the `λ = 0` real Koopman PDE on `ℝ`. -/
theorem isKoopmanPDE_attractionRate_affine1D_real (a b : ℝ) :
    IsKoopmanPDE (lineVecField (fun y ↦ a * y + b)) univ (0 : ℝ)
      (attractionRate (lineVecField (fun y ↦ a * y + b))) := by
  have heq : attractionRate (lineVecField (fun y ↦ a * y + b)) = fun _ ↦ a :=
    funext (attractionRate_affine1D a b)
  rw [heq]
  exact isKoopmanPDE_const_zero _ univ a

/-- Constant `s₁ = a` solves the `λ = 0` complex Koopman PDE on `ℝ`. -/
theorem isKoopmanPDE_attractionRate_affine1D_complex (a b : ℝ) :
    IsKoopmanPDE (lineVecField (fun y ↦ a * y + b)) univ (0 : ℂ)
      (fun p ↦ (attractionRate (lineVecField (fun y ↦ a * y + b)) p : ℂ)) := by
  have heq : (fun p ↦ (attractionRate (lineVecField (fun y ↦ a * y + b)) p : ℂ)) =
      fun _ ↦ (a : ℂ) :=
    funext fun q ↦ by simp
  rw [heq]
  exact isKoopmanPDE_const_zero _ univ (a : ℂ)

@[simp]
theorem affineFlow1D_zero (a b x : ℝ) : affineFlow1D a b 0 x = x := by
  simp [affineFlow1D_def]

/-- `affineFlow1D` solves the ODE `d/dt Φ(t, x) = a * Φ(t, x) + b` for all `t, x ∈ ℝ`. -/
theorem hasDerivAt_affineFlow1D (a b x t : ℝ) :
    HasDerivAt (fun s ↦ affineFlow1D a b s x) (a * affineFlow1D a b t x + b) t := by
  have hcont_exp : Continuous (fun τ : ℝ ↦ Real.exp (a * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (a * τ))
      (Real.exp (a * t)) t := by
    refine intervalIntegral.integral_hasDerivAt_right (hcont_exp.intervalIntegrable 0 t) ?_ ?_
    · exact hcont_exp.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (mem_univ t)
    · exact hcont_exp.continuousAt
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
    have h := ((hasDerivAt_id t).const_mul a).exp
    simpa [id_eq, mul_one, mul_comm (Real.exp (a * t))] using h
  have hsum := (hexp_deriv.const_mul x).add (hint_deriv.const_mul b)
  have hid : a * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ) = Real.exp (a * t) - 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ show HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * τ)) τ by
        have h := ((hasDerivAt_id τ).const_mul a).exp
        simpa [id_eq, mul_one, mul_comm (Real.exp (a * τ))] using h)
      ((hcont_exp.const_mul a).intervalIntegrable 0 t)
    simpa only [mul_zero, Real.exp_zero, intervalIntegral.integral_const_mul] using hftc
  refine hsum.congr_deriv ?_
  calc x * (a * Real.exp (a * t)) + b * Real.exp (a * t)
      = a * (x * Real.exp (a * t)) + b * (Real.exp (a * t) - 1) + b := by ring
    _ = a * (x * Real.exp (a * t)) + b * (a * ∫ τ in (0 : ℝ)..t, Real.exp (a * τ)) + b := by
        rw [hid]
    _ = a * (x * Real.exp (a * t) + b * ∫ s in (0 : ℝ)..t, Real.exp (a * s)) + b := by ring
    _ = a * affineFlow1D a b t x + b := by rw [affineFlow1D_def]

/-- `affineVecFlow1D` generates an orbit of `lineVecField (fun y ↦ a * y + b)` on `ℝ`. -/
theorem hasOrbitOn_affineVecFlow1D (a b : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    HasOrbitOn (lineVecField (fun y ↦ a * y + b)) univ univ
      (fun t ↦ affineVecFlow1D a b t p) := by
  have heq : (fun t ↦ affineVecFlow1D a b t p) = fun t ↦ lineVec1 (affineFlow1D a b t (p 0)) :=
    funext fun t ↦ affineVecFlow1D_def a b t p
  rw [heq, ← image_univ_of_surjective lineVec1_surjective]
  exact hasOrbitOn_lineVecField_iff.mpr fun t _ ↦ ⟨mem_univ _, hasDerivAt_affineFlow1D a b (p 0) t⟩

/-- Flow equivariance `s₁(Φ(t, p)) = e^{0 · t} s₁(p)` for the `λ = 0` affine flow. -/
theorem attractionRate_affineVecFlow1D (a b t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    attractionRate (lineVecField (fun y ↦ a * y + b)) (affineVecFlow1D a b t p) =
      Real.exp ((0 : ℝ) * t) * attractionRate (lineVecField (fun y ↦ a * y + b)) p := by
  simp

end AffineSolution

/-! ### 3. Section 4: Sharp Repairs (Polynomials and `C¹` Functions with a Zero) -/

section SharpRepairsOneDim

/-- **Sharp repair 1 (polynomials, real `λ`)**: a polynomial solution of `P'' P = λ P'` with
`λ ≠ 0` must be constant (`P' = 0`). -/
theorem polynomial_koopman_eq_const_of_ne_zero_real {P : Polynomial ℝ} {lam : ℝ}
    (hlam : lam ≠ 0)
    (hpde : ∀ x : ℝ, P.derivative.derivative.eval x * P.eval x = lam * P.derivative.eval x) :
    P.derivative = 0 := by
  by_contra hP'
  have hpoly : P.derivative.derivative * P = Polynomial.C lam * P.derivative := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_mul, Polynomial.eval_C] using hpde x
  have hC : Polynomial.C lam ≠ 0 := Polynomial.C_ne_zero.mpr hlam
  have hRHS : Polynomial.C lam * P.derivative ≠ 0 := mul_ne_zero hC hP'
  have hP0 : P ≠ 0 := by
    intro h0
    have hpoly0 : P.derivative.derivative * 0 = Polynomial.C lam * P.derivative := by
      conv_lhs => rhs; rw [← h0]
      exact hpoly
    rw [mul_zero] at hpoly0
    exact hRHS hpoly0.symm
  have hP'' : P.derivative.derivative ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hpoly
    exact hRHS hpoly.symm
  have hdeg1 : 1 ≤ P.natDegree := by
    by_contra hlt
    have hd0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C] at hP'
    exact hP' rfl
  have hdeg2 : 2 ≤ P.natDegree := by
    by_contra hlt
    have hd1 : P.natDegree = 1 := by omega
    have hdegP' : P.derivative.natDegree = 0 := by
      rw [Polynomial.natDegree_derivative, hd1]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegP', Polynomial.derivative_C] at hP''
    exact hP'' rfl
  have hdeg_eq := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hP'' hP0, Polynomial.natDegree_C_mul hlam,
    Polynomial.natDegree_derivative, Polynomial.natDegree_derivative] at hdeg_eq
  omega

/-- **Sharp repair 1 (polynomials, complex `λ`)**: a real polynomial solving `P'' P = λ P'` for
`λ : ℂ` with `λ ≠ 0` must be constant (`P' = 0`). -/
theorem polynomial_koopman_eq_const_of_ne_zero {P : Polynomial ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    (hpde : ∀ x : ℝ,
      ((P.derivative.derivative.eval x * P.eval x : ℝ) : ℂ) =
        lam * ((P.derivative.eval x : ℝ) : ℂ)) :
    P.derivative = 0 := by
  by_cases him : lam.im = 0
  · have hre : lam.re ≠ 0 := fun h0 ↦ hlam (Complex.ext h0 him)
    refine polynomial_koopman_eq_const_of_ne_zero_real hre fun x ↦ ?_
    have h := congrArg Complex.re (hpde x)
    simpa [him] using h
  · apply Polynomial.funext
    intro x
    have h := congrArg Complex.im (hpde x)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at h
    rw [Polynomial.eval_zero]
    exact (mul_eq_zero.mp h.symm).resolve_left him

/-- Polynomial `IsKoopmanPDE` corollary in 1D: for `λ ≠ 0`, `P' = 0` and `s₁ = 0`. -/
theorem attractionRate_polynomial_eq_zero_of_isKoopmanPDE {P : Polynomial ℝ} {lam : ℂ}
    (hlam : lam ≠ 0)
    (hpde : IsKoopmanPDE (lineVecField (fun x ↦ P.eval x)) univ lam
      (fun p ↦ (attractionRate (lineVecField (fun x ↦ P.eval x)) p : ℂ))) :
    P.derivative = 0 ∧
      ∀ p : EuclideanSpace ℝ (Fin 1), attractionRate (lineVecField (fun x ↦ P.eval x)) p = 0 := by
  have heq1 : deriv (fun y ↦ P.eval y) = fun y ↦ P.derivative.eval y :=
    funext fun y ↦ (Polynomial.hasDerivAt P y).deriv
  have hiff := (isKoopmanPDE_attractionRate_lineVecField_iff_complex isOpen_univ
    (fun x _ ↦ Polynomial.differentiableAt P)
    (fun x _ ↦ by rw [heq1]; exact Polynomial.differentiableAt P.derivative) lam).mp
  have hpde' : ∀ x ∈ (univ : Set ℝ),
      ((deriv (deriv (fun y ↦ P.eval y)) x * P.eval x : ℝ) : ℂ) =
        lam * ((deriv (fun y ↦ P.eval y) x : ℝ) : ℂ) := by
    refine hiff ?_
    rw [image_univ_of_surjective lineVec1_surjective]
    exact hpde
  have hd : P.derivative = 0 := by
    refine polynomial_koopman_eq_const_of_ne_zero hlam fun x ↦ ?_
    have heq2 : deriv (fun y ↦ P.derivative.eval y) x = P.derivative.derivative.eval x :=
      (Polynomial.hasDerivAt P.derivative x).deriv
    have hx := hpde' x (mem_univ x)
    rwa [heq1, heq2] at hx
  refine ⟨hd, fun p ↦ ?_⟩
  rw [← lineVec1_eta p, attractionRate_lineVecField_lineVec1 (Polynomial.differentiableAt P),
    (Polynomial.hasDerivAt P (p 0)).deriv, hd, Polynomial.eval_zero]

private lemma false_of_zero_left_endpoint {f : ℝ → ℝ} {lam : ℂ} (hf1 : ContDiff ℝ 1 f)
    (hf2 : ∀ x, f x ≠ 0 → DifferentiableAt ℝ (deriv f) x) (hlam : lam ≠ 0)
    (hpde : ∀ x, f x ≠ 0 → ((deriv (deriv f) x * f x : ℝ) : ℂ) = lam * ((deriv f x : ℝ) : ℂ))
    {a b : ℝ} (hab : a < b) (hfa : f a = 0) (hnz : ∀ t ∈ Ioc a b, f t ≠ 0) : False := by
  have hcont_f : Continuous f := hf1.continuous
  have hdiff_f : Differentiable ℝ f := hf1.differentiable (by decide)
  have hcont_df : Continuous (deriv f) := hf1.continuous_deriv (by decide)
  have hsub : ∀ t ∈ Ioc a b, ((deriv (deriv f) t * f t : ℝ) : ℂ) = lam * ((deriv f t : ℝ) : ℂ) :=
    fun t ht ↦ hpde t (hnz t ht)
  by_cases him : lam.im = 0
  · have hre : lam.re ≠ 0 := fun h0 ↦ hlam (Complex.ext h0 him)
    have hpde_r : ∀ t ∈ Ioc a b, deriv (deriv f) t * f t = lam.re * deriv f t := by
      intro t ht
      have h := congrArg Complex.re (hsub t ht)
      simpa [him] using h
    let ψ : ℝ → ℝ := fun t ↦ deriv f t - lam.re * Real.log (f t)
    have hψ_deriv : ∀ t ∈ Ioo a b, HasDerivAt ψ 0 t := by
      intro t ht
      have hft : f t ≠ 0 := hnz t ⟨ht.1, ht.2.le⟩
      have hd2 : HasDerivAt (deriv f) (deriv (deriv f) t) t := (hf2 t hft).hasDerivAt
      have hlog : HasDerivAt (fun s ↦ Real.log (f s)) (deriv f t / f t) t := by
        have h := (Real.hasDerivAt_log hft).comp t (hdiff_f t).hasDerivAt
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h
      have hsub_d := hd2.sub (hlog.const_mul lam.re)
      refine hsub_d.congr_deriv ?_
      have heq := hpde_r t ⟨ht.1, ht.2.le⟩
      field_simp [hft]
      linarith
    have hψ_diff : DifferentiableOn ℝ ψ (Ioo a b) :=
      fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt
    have hψ_eqOn : (Ioo a b).EqOn (deriv ψ) 0 :=
      fun t ht ↦ (hψ_deriv t ht).deriv
    let m : ℝ := (a + b) / 2
    have hm_def : m = (a + b) / 2 := rfl
    have hm : m ∈ Ioo a b := ⟨by linarith [hab, hm_def], by linarith [hab, hm_def]⟩
    have hψ_const : ∀ t ∈ Ioo a b, ψ t = ψ m :=
      fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hψ_diff hψ_eqOn ht hm
    have hev_eq : deriv f =ᶠ[𝓝[>] a] fun t ↦ ψ m + lam.re * Real.log (f t) := by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have h := hψ_const t ht
      dsimp [ψ] at h
      linarith
    have hf_lim : Tendsto (fun t ↦ |f t|) (𝓝[>] a) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t ↦ |f t|) (𝓝 a) (𝓝 |f a|) :=
          (continuous_abs.comp hcont_f).continuousAt.tendsto
        rw [hfa, abs_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
        exact abs_pos.mpr (hnz t ⟨ht.1, ht.2.le⟩)
    have hlog_lim : Tendsto (fun t ↦ Real.log (f t)) (𝓝[>] a) atBot := by
      have h := Real.tendsto_log_nhdsGT_zero.comp hf_lim
      simpa only [Function.comp_def, Real.log_abs] using h
    have hderiv_lim : Tendsto (deriv f) (𝓝[>] a) (𝓝 (deriv f a)) :=
      hcont_df.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrhs_lim : Tendsto (fun t ↦ ψ m + lam.re * Real.log (f t)) (𝓝[>] a)
        (𝓝 (deriv f a)) :=
      hderiv_lim.congr' hev_eq
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · have htop : Tendsto (fun t ↦ ψ m + lam.re * Real.log (f t)) (𝓝[>] a) atTop :=
        tendsto_const_nhds.add_atTop (hlog_lim.const_mul_atBot_of_neg hlt)
      exact not_tendsto_atTop_of_tendsto_nhds hrhs_lim htop
    · have hbot : Tendsto (fun t ↦ ψ m + lam.re * Real.log (f t)) (𝓝[>] a) atBot :=
        tendsto_const_nhds.add_atBot (hlog_lim.const_mul_atBot hgt)
      exact not_tendsto_atBot_of_tendsto_nhds hrhs_lim hbot
  · have h0 : ∀ t ∈ Ioo a b, deriv f t = 0 := by
      intro t ht
      have h := congrArg Complex.im (hsub t ⟨ht.1, ht.2.le⟩)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left him
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hcont_f.continuousOn
      fun t _ ↦ (hdiff_f t).hasDerivAt
    have hfc : deriv f c = 0 := h0 c hc_mem
    rw [hfc, hfa, sub_zero] at hc
    have hfb : f b = 0 := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    exact hnz b ⟨hab, le_rfl⟩ hfb

/-- **Sharp repair 2 (`C¹` functions with a zero)**: if `f : ℝ → ℝ` is `C¹`, twice
differentiable on `{f ≠ 0}`, vanishes at some `x₀`, and satisfies `f'' f = λ f'` on `{f ≠ 0}`
for `λ : ℂ` with `λ ≠ 0`, then `f = 0` and `f' = 0` identically on `ℝ`. -/
theorem deriv_eq_zero_of_contDiff_one_with_zero {f : ℝ → ℝ} {lam : ℂ}
    (hf1 : ContDiff ℝ 1 f) (hf2 : ∀ x, f x ≠ 0 → DifferentiableAt ℝ (deriv f) x)
    (hlam : lam ≠ 0) (hzero : ∃ x₀, f x₀ = 0)
    (hpde : ∀ x, f x ≠ 0 → ((deriv (deriv f) x * f x : ℝ) : ℂ) = lam * ((deriv f x : ℝ) : ℂ)) :
    (∀ x, f x = 0) ∧ (∀ x, deriv f x = 0) := by
  have hcont_f : Continuous f := hf1.continuous
  have hf_zero : ∀ x, f x = 0 := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨x₁, hx₁⟩
    rcases hzero with ⟨x₀, hx₀⟩
    have hne01 : x₀ ≠ x₁ := fun heq ↦ hx₁ (heq ▸ hx₀)
    rcases lt_or_gt_of_ne hne01 with hlt | hgt
    · let S : Set ℝ := {t ∈ Icc x₀ x₁ | f t = 0}
      have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hcont_f continuous_const)
      have hS_ne : S.Nonempty := ⟨x₀, ⟨le_rfl, hlt.le⟩, hx₀⟩
      have hS_bdd : BddAbove S := ⟨x₁, fun t ht ↦ ht.1.2⟩
      let a := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hax₁ : a < x₁ := lt_of_le_of_ne ha_mem.1.2 fun h ↦ hx₁ (h ▸ ha_mem.2)
      have hnz : ∀ t ∈ Ioc a x₁, f t ≠ 0 := by
        intro t ht hft
        have htS : t ∈ S := ⟨⟨ha_mem.1.1.trans ht.1.le, ht.2⟩, hft⟩
        exact (le_csSup hS_bdd htS).not_gt ht.1
      exact false_of_zero_left_endpoint hf1 hf2 hlam hpde hax₁ ha_mem.2 hnz
    · let g : ℝ → ℝ := fun t ↦ f (-t)
      have hg1 : ContDiff ℝ 1 g := hf1.comp contDiff_neg
      have hdiff_f : Differentiable ℝ f := hf1.differentiable (by decide)
      have hderiv_g : deriv g = fun t ↦ -deriv f (-t) := by
        ext t
        have h := ((hdiff_f (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).deriv
        simpa only [Function.comp_def, g, mul_neg, mul_one] using h
      have hg2 : ∀ t, g t ≠ 0 → DifferentiableAt ℝ (deriv g) t := by
        intro t ht
        rw [hderiv_g]
        exact ((hf2 (-t) ht).comp t (hasDerivAt_neg t).differentiableAt).neg
      have hgpde : ∀ t, g t ≠ 0 →
          ((deriv (deriv g) t * g t : ℝ) : ℂ) = (-lam) * ((deriv g t : ℝ) : ℂ) := by
        intro t ht
        have hddg : deriv (deriv g) t = deriv (deriv f) (-t) := by
          rw [hderiv_g]
          have h := ((((hf2 (-t) ht).hasDerivAt.comp t (hasDerivAt_neg t)).neg).congr_deriv
            (by simp : -(deriv (deriv f) (-t) * -1) = deriv (deriv f) (-t))).deriv
          change deriv (fun s ↦ -deriv f (-s)) t = deriv (deriv f) (-t) at h
          exact h
        have hdg : deriv g t = -deriv f (-t) := congrFun hderiv_g t
        rw [hddg, hdg]
        change ((deriv (deriv f) (-t) * f (-t) : ℝ) : ℂ) = (-lam) * ((-deriv f (-t) : ℝ) : ℂ)
        rw [hpde (-t) ht]
        push_cast
        ring
      let S : Set ℝ := {t ∈ Icc (-x₀) (-x₁) | g t = 0}
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_eq hg1.continuous continuous_const)
      have hlt' : -x₀ < -x₁ := neg_lt_neg hgt
      have hS_ne : S.Nonempty := ⟨-x₀, ⟨le_rfl, hlt'.le⟩, by simpa [g] using hx₀⟩
      have hS_bdd : BddAbove S := ⟨-x₁, fun t ht ↦ ht.1.2⟩
      let a := sSup S
      have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hax₁ : a < -x₁ := lt_of_le_of_ne ha_mem.1.2 fun h ↦ by
        apply hx₁
        simpa [g, h] using ha_mem.2
      have hnz : ∀ t ∈ Ioc a (-x₁), g t ≠ 0 := by
        intro t ht hgt0
        have htS : t ∈ S := ⟨⟨ha_mem.1.1.trans ht.1.le, ht.2⟩, hgt0⟩
        exact (le_csSup hS_bdd htS).not_gt ht.1
      exact false_of_zero_left_endpoint hg1 hg2 (neg_ne_zero.mpr hlam) hgpde hax₁ ha_mem.2 hnz
  refine ⟨hf_zero, fun x ↦ ?_⟩
  have hfun : f = fun _ ↦ (0 : ℝ) := funext hf_zero
  rw [hfun]
  simp

/-- `IsKoopmanPDE` corollary of Sharp Repair 2 in 1D. -/
theorem deriv_eq_zero_of_isKoopmanPDE_with_zero {f : ℝ → ℝ} {lam : ℂ}
    (hf1 : ContDiff ℝ 1 f) (hf2 : ∀ x, f x ≠ 0 → DifferentiableAt ℝ (deriv f) x)
    (hlam : lam ≠ 0) (hzero : ∃ x₀, f x₀ = 0)
    (hpde : IsKoopmanPDE (lineVecField f) univ lam
      (fun p ↦ (attractionRate (lineVecField f) p : ℂ))) :
    (∀ x, deriv f x = 0) ∧
      ∀ p : EuclideanSpace ℝ (Fin 1), attractionRate (lineVecField f) p = 0 := by
  let U : Set ℝ := {x | f x ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage hf1.continuous
  have hdiffU : ∀ x ∈ U, DifferentiableAt ℝ f x :=
    fun x _ ↦ (hf1.differentiable (by decide)) x
  have hpdeU : IsKoopmanPDE (lineVecField f) (lineVec1 '' U) lam
      (fun p ↦ (attractionRate (lineVecField f) p : ℂ)) := by
    rw [isKoopmanPDE_iff]
    exact fun p _ ↦ isKoopmanPDE_iff.mp hpde p (mem_univ p)
  have hiff := (isKoopmanPDE_attractionRate_lineVecField_iff_complex hU hdiffU hf2 lam).mp hpdeU
  have hd := (deriv_eq_zero_of_contDiff_one_with_zero hf1 hf2 hlam hzero hiff).2
  refine ⟨hd, fun p ↦ ?_⟩
  rw [← lineVec1_eta p, attractionRate_lineVecField_lineVec1
    ((hf1.differentiable (by decide)) (p 0)), hd]

end SharpRepairsOneDim

/-! ### 4. Section 4: Global `C^\infty` Non-Vanishing Counterexample (Erratum #1) -/

section CounterexampleOneDim

/-- Integral `L(y) = ∫ s in 2..y, (log s)⁻¹` on `(1, ∞)`. -/
noncomputable def logRecipIntegral (y : ℝ) : ℝ :=
  ∫ s in (2 : ℝ)..y, (Real.log s)⁻¹

theorem logRecipIntegral_def (y : ℝ) :
    logRecipIntegral y = ∫ s in (2 : ℝ)..y, (Real.log s)⁻¹ := by rfl

private lemma continuousOn_inv_log : ContinuousOn (fun s : ℝ ↦ (Real.log s)⁻¹) (Ioi 1) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hs0 : s ≠ 0 := by linarith [mem_Ioi.mp hs]
  have hlog0 : Real.log s ≠ 0 := ne_of_gt (Real.log_pos (mem_Ioi.mp hs))
  exact (Real.continuousAt_log hs0).inv₀ hlog0

private lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.log s)⁻¹) MeasureTheory.volume a b :=
  (continuousOn_inv_log.mono (ordConnected_Ioi.uIcc_subset ha hb)).intervalIntegrable

theorem hasDerivAt_logRecipIntegral {y : ℝ} (hy : 1 < y) :
    HasDerivAt logRecipIntegral (Real.log y)⁻¹ y := by
  refine intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv_log one_lt_two hy) ?_ ?_
  · exact continuousOn_inv_log.stronglyMeasurableAtFilter isOpen_Ioi y (mem_Ioi.mpr hy)
  · exact continuousOn_inv_log.continuousAt (isOpen_Ioi.mem_nhds hy)

theorem continuousOn_logRecipIntegral : ContinuousOn logRecipIntegral (Ioi 1) :=
  fun _ hy ↦ (hasDerivAt_logRecipIntegral hy).continuousAt.continuousWithinAt

theorem strictMonoOn_logRecipIntegral : StrictMonoOn logRecipIntegral (Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) continuousOn_logRecipIntegral fun y hy ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hy
  rw [(hasDerivAt_logRecipIntegral hy).deriv]
  exact inv_pos.mpr (Real.log_pos hy)

theorem tendsto_logRecipIntegral_atTop : Tendsto logRecipIntegral atTop atTop := by
  have hlog_top : Tendsto (fun y : ℝ ↦ Real.log y - Real.log 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlog_top
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  have hcont1 : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc 2 y) := fun s hs ↦
    (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) MeasureTheory.volume 2 y :=
    hcont1.intervalIntegrable_of_Icc hy
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (Real.log s)⁻¹) MeasureTheory.volume 2 y :=
    intervalIntegrable_inv_log one_lt_two (by linarith)
  have hle : ∀ s ∈ Icc (2 : ℝ) y, s⁻¹ ≤ (Real.log s)⁻¹ := by
    intro s hs
    have hs1 : 1 < s := by linarith [hs.1]
    have hlog_pos : 0 < Real.log s := Real.log_pos hs1
    have hlog_le : Real.log s ≤ s := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < s)]
    exact (inv_le_inv₀ (by linarith) hlog_pos).mpr hlog_le
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy hint1 hint2 hle
  rw [integral_inv_of_pos (a := (2 : ℝ)) (b := y) zero_lt_two (by linarith),
    Real.log_div (by linarith) two_ne_zero] at hmono
  exact hmono

theorem tendsto_logRecipIntegral_nhdsGT_one : Tendsto logRecipIntegral (𝓝[>] 1) atBot := by
  have hsub : Tendsto (fun y : ℝ ↦ y - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun y : ℝ ↦ y - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr hy
  have hlog_bot : Tendsto (fun y : ℝ ↦ Real.log (y - 1)) (𝓝[>] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  refine tendsto_atBot_mono' (𝓝[>] 1) ?_ hlog_bot
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with y hy
  have hcont1 : ContinuousOn (fun s : ℝ ↦ (s - 1)⁻¹) (Icc y 2) := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by linarith [hs.1, hy.1]
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hs1).continuousWithinAt
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (s - 1)⁻¹) MeasureTheory.volume y 2 :=
    hcont1.intervalIntegrable_of_Icc hy.2.le
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (Real.log s)⁻¹) MeasureTheory.volume y 2 :=
    intervalIntegrable_inv_log hy.1 one_lt_two
  have hle : ∀ s ∈ Icc y 2, (s - 1)⁻¹ ≤ (Real.log s)⁻¹ := by
    intro s hs
    have hs1 : 1 < s := by linarith [hs.1, hy.1]
    have hlog_pos : 0 < Real.log s := Real.log_pos hs1
    have hlog_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    exact (inv_le_inv₀ (sub_pos.mpr hs1) hlog_pos).mpr hlog_le
  have hmono :=
    intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy.2.le hint1 hint2 hle
  have hint_val : ∫ s in y..2, (s - 1)⁻¹ = -Real.log (y - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ show HasDerivAt (fun t ↦ Real.log (t - 1)) (s - 1)⁻¹ s by
        have hs' : s ∈ Icc y 2 := by simpa [uIcc_of_le hy.2.le] using hs
        have hs1 : s - 1 ≠ 0 := by linarith [hs'.1, hy.1]
        have h := (Real.hasDerivAt_log hs1).comp s ((hasDerivAt_id s).sub_const 1)
        simpa [Function.comp_def] using h)
      hint1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_sub] at hftc
    exact hftc
  rw [hint_val] at hmono
  have hsymm : logRecipIntegral y = -∫ s in y..2, (Real.log s)⁻¹ := by
    rw [logRecipIntegral_def, intervalIntegral.integral_symm]
  rw [hsymm]
  linarith

theorem exists_unique_logRecipIntegral_eq (u : ℝ) : ∃! y : ℝ, 1 < y ∧ logRecipIntegral y = u := by
  have hbot := (tendsto_logRecipIntegral_nhdsGT_one.eventually (eventually_lt_atBot u)).and
    (Ioo_mem_nhdsGT one_lt_two)
  obtain ⟨a, ha_lt, ha_mem⟩ := hbot.exists
  have htop := (tendsto_logRecipIntegral_atTop.eventually (eventually_gt_atTop u)).and
    (eventually_ge_atTop (2 : ℝ))
  obtain ⟨b, hb_gt, hb_ge⟩ := htop.exists
  have hab : a ≤ b := ha_mem.2.le.trans hb_ge
  have hcont : ContinuousOn logRecipIntegral (Icc a b) :=
    continuousOn_logRecipIntegral.mono fun s hs ↦ lt_of_lt_of_le ha_mem.1 hs.1
  have hu : u ∈ Icc (logRecipIntegral a) (logRecipIntegral b) := ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hab hcont hu
  refine ⟨y, ⟨lt_of_lt_of_le ha_mem.1 hy_mem.1, hy_eq⟩, ?_⟩
  intro y' hy'
  exact strictMonoOn_logRecipIntegral.injOn hy'.1 (lt_of_lt_of_le ha_mem.1 hy_mem.1)
    (hy'.2.trans hy_eq.symm)

/-- Global inverse `L⁻¹ : ℝ → (1, ∞)` of `logRecipIntegral`. -/
noncomputable def logRecipInv (u : ℝ) : ℝ :=
  (exists_unique_logRecipIntegral_eq u).choose

theorem logRecipInv_def (u : ℝ) :
    logRecipInv u = (exists_unique_logRecipIntegral_eq u).choose := by rfl

theorem one_lt_logRecipInv (u : ℝ) : 1 < logRecipInv u :=
  (exists_unique_logRecipIntegral_eq u).choose_spec.1.1

@[simp]
theorem logRecipIntegral_logRecipInv (u : ℝ) : logRecipIntegral (logRecipInv u) = u :=
  (exists_unique_logRecipIntegral_eq u).choose_spec.1.2

@[simp]
theorem logRecipInv_logRecipIntegral {y : ℝ} (hy : 1 < y) :
    logRecipInv (logRecipIntegral y) = y := by
  have h := (exists_unique_logRecipIntegral_eq (logRecipIntegral y)).choose_spec.2
  exact (h y ⟨hy, rfl⟩).symm

theorem strictMono_logRecipInv : StrictMono logRecipInv := by
  intro a b hab
  by_contra hle
  push Not at hle
  have hL := strictMonoOn_logRecipIntegral.monotoneOn
    (one_lt_logRecipInv b) (one_lt_logRecipInv a) hle
  simp only [logRecipIntegral_logRecipInv] at hL
  linarith

theorem continuous_logRecipInv : Continuous logRecipInv := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  let y := logRecipInv u
  have hy_def : y = logRecipInv u := rfl
  have hy1 : 1 < y := one_lt_logRecipInv u
  let y₁ := max ((1 + y) / 2) (y - ε / 2)
  let y₂ := y + ε / 2
  have hy₂_def : y₂ = y + ε / 2 := rfl
  have hy₁_gt : 1 < y₁ := lt_max_of_lt_left (by linarith)
  have hy₁_lt : y₁ < y := max_lt (by linarith) (by linarith)
  have hy₂_gt : y < y₂ := by rw [hy₂_def]; linarith
  have hy₂_1 : 1 < y₂ := hy1.trans hy₂_gt
  have hu₁ : logRecipIntegral y₁ < u := by
    calc logRecipIntegral y₁ < logRecipIntegral y :=
          strictMonoOn_logRecipIntegral hy₁_gt hy1 hy₁_lt
      _ = u := logRecipIntegral_logRecipInv u
  have hu₂ : u < logRecipIntegral y₂ := by
    calc u = logRecipIntegral y := (logRecipIntegral_logRecipInv u).symm
      _ < logRecipIntegral y₂ :=
          strictMonoOn_logRecipIntegral hy1 hy₂_1 hy₂_gt
  let δ := min (u - logRecipIntegral y₁) (logRecipIntegral y₂ - u)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hu₁) (sub_pos.mpr hu₂)
  refine ⟨δ, hδ, fun {v} hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_abs := abs_lt.mp hv
  have hv₁ : logRecipIntegral y₁ < v := by
    have := min_le_left (u - logRecipIntegral y₁) (logRecipIntegral y₂ - u)
    linarith [hv_abs.1]
  have hv₂ : v < logRecipIntegral y₂ := by
    have := min_le_right (u - logRecipIntegral y₁) (logRecipIntegral y₂ - u)
    linarith [hv_abs.2]
  have hlow : y₁ < logRecipInv v := by
    simpa [logRecipInv_logRecipIntegral hy₁_gt] using strictMono_logRecipInv hv₁
  have hhigh : logRecipInv v < y₂ := by
    simpa [logRecipInv_logRecipIntegral hy₂_1] using strictMono_logRecipInv hv₂
  have hle_left : y - ε / 2 ≤ y₁ := le_max_right _ _
  rw [abs_lt]
  constructor <;> linarith [hy_def, hy₂_def]

theorem hasDerivAt_logRecipInv (u : ℝ) :
    HasDerivAt logRecipInv (Real.log (logRecipInv u)) u := by
  have hy : 1 < logRecipInv u := one_lt_logRecipInv u
  have hL := hasDerivAt_logRecipIntegral hy
  have hne : (Real.log (logRecipInv u))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.log_pos hy))
  have hinv := HasDerivAt.of_local_left_inverse continuous_logRecipInv.continuousAt hL hne
    (Eventually.of_forall fun v ↦ logRecipIntegral_logRecipInv v)
  simpa only [inv_inv] using hinv

/-- Global `C^\infty` non-vanishing 1D vector field `f_lam(x) = L⁻¹(lam * x)` solving
`f'' * f = lam * f'` everywhere on `ℝ` (counterexample to unrestricted Section 4). -/
noncomputable def counterexampleVec1D (lam x : ℝ) : ℝ :=
  logRecipInv (lam * x)

theorem counterexampleVec1D_def (lam x : ℝ) :
    counterexampleVec1D lam x = logRecipInv (lam * x) := by rfl

theorem one_lt_counterexampleVec1D (lam x : ℝ) : 1 < counterexampleVec1D lam x :=
  one_lt_logRecipInv (lam * x)

theorem hasDerivAt_counterexampleVec1D (lam x : ℝ) :
    HasDerivAt (counterexampleVec1D lam) (lam * Real.log (counterexampleVec1D lam x)) x := by
  have hmul : HasDerivAt (fun s ↦ lam * s) lam x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul lam
  have hfn : (fun s ↦ logRecipInv (lam * s)) = counterexampleVec1D lam :=
    funext fun s ↦ (counterexampleVec1D_def lam s).symm
  have hcomp : HasDerivAt (counterexampleVec1D lam) (Real.log (logRecipInv (lam * x)) * lam) x := by
    have h0 := (hasDerivAt_logRecipInv (lam * x)).comp x hmul
    rw [Function.comp_def, hfn] at h0
    exact h0
  simpa only [counterexampleVec1D_def, mul_comm] using hcomp

theorem deriv_counterexampleVec1D (lam x : ℝ) :
    deriv (counterexampleVec1D lam) x = lam * Real.log (counterexampleVec1D lam x) :=
  (hasDerivAt_counterexampleVec1D lam x).deriv

theorem deriv_counterexampleVec1D_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    deriv (counterexampleVec1D lam) x ≠ 0 := by
  rw [deriv_counterexampleVec1D]
  exact mul_ne_zero hlam (ne_of_gt (Real.log_pos (one_lt_counterexampleVec1D lam x)))

theorem contDiff_counterexampleVec1D (lam : ℝ) (n : ℕ) :
    ContDiff ℝ n (counterexampleVec1D lam) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_counterexampleVec1D lam x).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_counterexampleVec1D lam x).differentiableAt,
      by simp, ?_⟩
    have heq : deriv (counterexampleVec1D lam) =
        fun x ↦ lam * Real.log (counterexampleVec1D lam x) :=
      funext (deriv_counterexampleVec1D lam)
    rw [heq]
    exact contDiff_const.mul
      (ContDiff.log ih fun x ↦ ne_of_gt (by linarith [one_lt_counterexampleVec1D lam x]))

theorem contDiff_infty_counterexampleVec1D (lam : ℝ) :
    ContDiff ℝ ∞ (counterexampleVec1D lam) :=
  contDiff_infty.mpr (contDiff_counterexampleVec1D lam)

private lemma hasDerivAt_deriv_counterexampleVec1D (lam x : ℝ) :
    HasDerivAt (deriv (counterexampleVec1D lam))
      (lam * (deriv (counterexampleVec1D lam) x / counterexampleVec1D lam x)) x := by
  have heq : deriv (counterexampleVec1D lam) =
      fun s ↦ lam * Real.log (counterexampleVec1D lam s) :=
    funext (deriv_counterexampleVec1D lam)
  have hpos : counterexampleVec1D lam x ≠ 0 :=
    ne_of_gt (by linarith [one_lt_counterexampleVec1D lam x])
  have hl := (Real.hasDerivAt_log hpos).comp x (hasDerivAt_counterexampleVec1D lam x)
  have hl' : HasDerivAt (fun s ↦ Real.log (counterexampleVec1D lam s))
      (deriv (counterexampleVec1D lam) x / counterexampleVec1D lam x) x := by
    have hl0 : HasDerivAt (fun s ↦ Real.log (counterexampleVec1D lam s))
        ((counterexampleVec1D lam x)⁻¹ * (lam * Real.log (counterexampleVec1D lam x))) x :=
      by simpa only [Function.comp_def] using hl
    refine hl0.congr_deriv ?_
    rw [deriv_counterexampleVec1D]
    ring
  have h_res := hl'.const_mul lam
  rwa [← heq] at h_res

theorem counterexampleVec1D_pde_eq (lam x : ℝ) :
    deriv (deriv (counterexampleVec1D lam)) x * counterexampleVec1D lam x =
      lam * deriv (counterexampleVec1D lam) x := by
  have hpos : counterexampleVec1D lam x ≠ 0 :=
    ne_of_gt (by linarith [one_lt_counterexampleVec1D lam x])
  rw [(hasDerivAt_deriv_counterexampleVec1D lam x).deriv]
  field_simp [hpos]

theorem isKoopmanPDE_attractionRate_counterexampleVec1D (lam : ℝ) :
    IsKoopmanPDE (lineVecField (counterexampleVec1D lam)) univ lam
      (attractionRate (lineVecField (counterexampleVec1D lam))) := by
  have hiff := isKoopmanPDE_attractionRate_lineVecField_iff_real isOpen_univ
    (fun x _ ↦ (hasDerivAt_counterexampleVec1D lam x).differentiableAt)
    (fun x _ ↦ (hasDerivAt_deriv_counterexampleVec1D lam x).differentiableAt) lam
  rw [image_univ_of_surjective lineVec1_surjective] at hiff
  exact hiff.mpr fun x _ ↦ counterexampleVec1D_pde_eq lam x

/-- Explicit global flow `Φ(t, x) = λ⁻¹ L(exp((log f_λ(x)) e^{λ t}))` of `x' = f_λ(x)`. -/
noncomputable def counterexampleFlow1D (lam t x : ℝ) : ℝ :=
  lam⁻¹ * logRecipIntegral (Real.exp (Real.log (counterexampleVec1D lam x) * Real.exp (lam * t)))

theorem counterexampleFlow1D_def (lam t x : ℝ) :
    counterexampleFlow1D lam t x =
      lam⁻¹ * logRecipIntegral
        (Real.exp (Real.log (counterexampleVec1D lam x) * Real.exp (lam * t))) := by rfl

/-- Lift of `counterexampleFlow1D` to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def counterexampleVecFlow1D (lam t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  lineVec1 (counterexampleFlow1D lam t (p 0))

theorem counterexampleVecFlow1D_def (lam t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    counterexampleVecFlow1D lam t p = lineVec1 (counterexampleFlow1D lam t (p 0)) := by rfl

@[simp]
theorem counterexampleVecFlow1D_apply_zero (lam t : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    counterexampleVecFlow1D lam t p 0 = counterexampleFlow1D lam t (p 0) := by
  simp [counterexampleVecFlow1D_def]

private lemma one_lt_exp_arg (lam t x : ℝ) :
    1 < Real.exp (Real.log (counterexampleVec1D lam x) * Real.exp (lam * t)) := by
  rw [Real.one_lt_exp_iff]
  exact mul_pos (Real.log_pos (one_lt_counterexampleVec1D lam x)) (Real.exp_pos _)

@[simp]
theorem counterexampleFlow1D_zero {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    counterexampleFlow1D lam 0 x = x := by
  have hpos : 0 < counterexampleVec1D lam x :=
    lt_trans zero_lt_one (one_lt_counterexampleVec1D lam x)
  rw [counterexampleFlow1D_def, mul_zero, Real.exp_zero, mul_one, Real.exp_log hpos,
    counterexampleVec1D_def, logRecipIntegral_logRecipInv, inv_mul_cancel_left₀ hlam]

theorem counterexampleVec1D_counterexampleFlow1D {lam : ℝ} (hlam : lam ≠ 0) (t x : ℝ) :
    counterexampleVec1D lam (counterexampleFlow1D lam t x) =
      Real.exp (Real.log (counterexampleVec1D lam x) * Real.exp (lam * t)) := by
  rw [counterexampleVec1D_def, counterexampleFlow1D_def, mul_inv_cancel_left₀ hlam,
    logRecipInv_logRecipIntegral (one_lt_exp_arg lam t x)]

theorem counterexampleFlow1D_add {lam : ℝ} (hlam : lam ≠ 0) (s t x : ℝ) :
    counterexampleFlow1D lam (s + t) x =
      counterexampleFlow1D lam s (counterexampleFlow1D lam t x) := by
  rw [counterexampleFlow1D_def, counterexampleFlow1D_def,
    counterexampleVec1D_counterexampleFlow1D hlam t x, Real.log_exp, mul_assoc, ← Real.exp_add]
  congr 2
  ring_nf

theorem hasDerivAt_counterexampleFlow1D {lam : ℝ} (hlam : lam ≠ 0) (x t : ℝ) :
    HasDerivAt (fun s ↦ counterexampleFlow1D lam s x)
      (counterexampleVec1D lam (counterexampleFlow1D lam t x)) t := by
  let c := Real.log (counterexampleVec1D lam x)
  have hc_def : c = Real.log (counterexampleVec1D lam x) := rfl
  have hc0 : c ≠ 0 := ne_of_gt (Real.log_pos (one_lt_counterexampleVec1D lam x))
  let u : ℝ → ℝ := fun s ↦ c * Real.exp (lam * s)
  have hu : ∀ s, HasDerivAt u (lam * u s) s := by
    intro s
    have h := ((hasDerivAt_id s).const_mul lam).exp.const_mul c
    refine h.congr_deriv ?_
    dsimp [u]; ring
  have hy : HasDerivAt (fun s ↦ Real.exp (u s)) (Real.exp (u t) * (lam * u t)) t :=
    (Real.hasDerivAt_exp (u t)).comp t (hu t)
  have hL : HasDerivAt logRecipIntegral (u t)⁻¹ (Real.exp (u t)) := by
    have h := hasDerivAt_logRecipIntegral (by rw [← hc_def] at *; exact one_lt_exp_arg lam t x)
    rwa [Real.log_exp] at h
  have hcomp : HasDerivAt (fun s ↦ counterexampleFlow1D lam s x)
      (lam⁻¹ * ((u t)⁻¹ * (Real.exp (u t) * (lam * u t)))) t := by
    have h0 := (hL.comp t hy).const_mul lam⁻¹
    simpa only [Function.comp_def, counterexampleFlow1D_def, u, hc_def] using h0
  have hu0 : u t ≠ 0 := mul_ne_zero hc0 (Real.exp_ne_zero _)
  refine hcomp.congr_deriv ?_
  rw [counterexampleVec1D_counterexampleFlow1D hlam t x]
  have hcancel : lam⁻¹ * ((u t)⁻¹ * (Real.exp (u t) * (lam * u t))) = Real.exp (u t) := by
    field_simp [hlam, hu0]
  exact hcancel

theorem hasOrbitOn_counterexampleVecFlow1D {lam : ℝ} (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 1)) :
    HasOrbitOn (lineVecField (counterexampleVec1D lam)) univ univ
      (fun t ↦ counterexampleVecFlow1D lam t p) := by
  have heq : (fun t ↦ counterexampleVecFlow1D lam t p) =
      fun t ↦ lineVec1 (counterexampleFlow1D lam t (p 0)) :=
    funext fun t ↦ counterexampleVecFlow1D_def lam t p
  rw [heq, ← image_univ_of_surjective lineVec1_surjective]
  exact hasOrbitOn_lineVecField_iff.mpr fun t _ ↦
    ⟨mem_univ _, hasDerivAt_counterexampleFlow1D hlam (p 0) t⟩

theorem attractionRate_counterexampleVecFlow1D {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 1)) :
    attractionRate (lineVecField (counterexampleVec1D lam)) (counterexampleVecFlow1D lam t p) =
      Real.exp (lam * t) * attractionRate (lineVecField (counterexampleVec1D lam)) p := by
  rw [counterexampleVecFlow1D_def, attractionRate_lineVecField_lineVec1
      (hasDerivAt_counterexampleVec1D lam _).differentiableAt,
    ← lineVec1_eta p, attractionRate_lineVecField_lineVec1
      (hasDerivAt_counterexampleVec1D lam _).differentiableAt,
    deriv_counterexampleVec1D, deriv_counterexampleVec1D]
  simp only [lineVec1_zero]
  rw [counterexampleVec1D_counterexampleFlow1D hlam t (p 0), Real.log_exp]
  ring

/-- Combined Section 4 counterexample theorem: for every `λ ≠ 0`, `counterexampleVec1D lam` is
`C^2` (in fact `C^\infty`), solves `f'' * f = λ * f'` globally on `ℝ`, has `f' ≠ 0` everywhere,
and generates a global flow `Φ` satisfying `s₁(Φ(t, p)) = e^{λ t} s₁(p)` for all `t, p`. -/
theorem counterexample_section4_claim {lam : ℝ} (hlam : lam ≠ 0) :
    ContDiff ℝ ∞ (counterexampleVec1D lam) ∧
      ContDiff ℝ 2 (counterexampleVec1D lam) ∧
      (∀ x, deriv (counterexampleVec1D lam) x ≠ 0) ∧
      IsKoopmanPDE (lineVecField (counterexampleVec1D lam)) univ lam
        (attractionRate (lineVecField (counterexampleVec1D lam))) ∧
      (∀ p t, HasOrbitOn (lineVecField (counterexampleVec1D lam)) univ univ
          (fun s ↦ counterexampleVecFlow1D lam s p) ∧
        counterexampleVecFlow1D lam 0 p = p ∧
        attractionRate (lineVecField (counterexampleVec1D lam)) (counterexampleVecFlow1D lam t p) =
          Real.exp (lam * t) * attractionRate (lineVecField (counterexampleVec1D lam)) p) :=
  ⟨contDiff_infty_counterexampleVec1D lam,
    by simpa using contDiff_counterexampleVec1D lam 2,
    deriv_counterexampleVec1D_ne_zero hlam,
    isKoopmanPDE_attractionRate_counterexampleVec1D lam,
    fun p t ↦ ⟨hasOrbitOn_counterexampleVecFlow1D hlam p,
      by ext i; fin_cases i; simp [counterexampleFlow1D_zero hlam],
      attractionRate_counterexampleVecFlow1D hlam t p⟩⟩

/-- Integral-equation instantiation (Equation (25)) of the Section 4 counterexample: for
`lam ≠ 0` and `g = deriv (counterexampleVec1D lam)`, `g` is nowhere zero on `ℝ` and solves
`g'(x) (f(0) + ∫₀ˣ g(s) ds) = lam * g(x)` for all `x ∈ ℝ`. -/
theorem counterexampleVec1D_integral_eq {lam : ℝ} (hlam : lam ≠ 0) :
    (∀ x : ℝ, deriv (counterexampleVec1D lam) x ≠ 0) ∧
      ∀ x : ℝ,
        deriv (deriv (counterexampleVec1D lam)) x *
          (counterexampleVec1D lam 0 + ∫ s in (0 : ℝ)..x, deriv (counterexampleVec1D lam) s) =
            lam * deriv (counterexampleVec1D lam) x := by
  let g : ℝ → ℝ := deriv (counterexampleVec1D lam)
  have hg_diff : Differentiable ℝ g :=
    fun x ↦ (hasDerivAt_deriv_counterexampleVec1D lam x).differentiableAt
  have hftc : (fun x : ℝ ↦ counterexampleVec1D lam 0 + ∫ s in (0 : ℝ)..x, g s) =
      counterexampleVec1D lam := by
    ext x
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hasDerivAt_counterexampleVec1D lam s).differentiableAt.hasDerivAt)
      (hg_diff.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 x)
    dsimp only [g]
    rw [hint]
    ring
  have hiff := (isKoopmanPDE_integral_iff_real hg_diff.continuous 0
    (counterexampleVec1D lam 0)).2.2 hg_diff lam
  rw [hftc] at hiff
  exact ⟨deriv_counterexampleVec1D_ne_zero hlam,
    hiff.mp (isKoopmanPDE_attractionRate_counterexampleVec1D lam)⟩

end CounterexampleOneDim

/-! ### 5. Section 6: General 2D Vector Fields, Zero-Shear Formulas, and Counterexample -/

section GeneralTwoDim

/-- Zero-shear condition `∂u/∂y = -∂v/∂x` on `M ⊆ ℝ²` (Equation (44)). -/
def HasZeroShear (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (M : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ M, partialY (fun q ↦ w q 0) p = -partialX (fun q ↦ w q 1) p

theorem hasZeroShear_def (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (M : Set (EuclideanSpace ℝ (Fin 2))) :
    HasZeroShear w M = (∀ p ∈ M, partialY (fun q ↦ w q 0) p = -partialX (fun q ↦ w q 1) p) := by
  rfl

@[simp]
theorem hasZeroShear_iff {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} :
    HasZeroShear w M ↔ ∀ p ∈ M, partialY (fun q ↦ w q 0) p = -partialX (fun q ↦ w q 1) p :=
  Iff.rfl

theorem hasZeroShear_planarVecField_iff {u v : ℝ → ℝ → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin 2))} :
    HasZeroShear (planarVecField u v) M ↔
      ∀ p ∈ M, partialY (fun q ↦ u (q 0) (q 1)) p = -partialX (fun q ↦ v (q 0) (q 1)) p := by
  simp only [hasZeroShear_iff, planarVecField_apply_zero, planarVecField_apply_one]

/-- Equation (43): Koopman eigenfunction PDE `u ∂_x s₂ + v ∂_y s₂ = λ s₂` for `s₂` in 2D. -/
theorem isKoopmanPDE_repulsionRate_planarVecField_iff {u v : ℝ → ℝ → ℝ}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (lam : ℝ)
    (hs2 : ∀ p ∈ M, DifferentiableAt ℝ (repulsionRate (planarVecField u v)) p) :
    IsKoopmanPDE (planarVecField u v) M lam (repulsionRate (planarVecField u v)) ↔
      ∀ p ∈ M,
        u (p 0) (p 1) * partialX (repulsionRate (planarVecField u v)) p +
          v (p 0) (p 1) * partialY (repulsionRate (planarVecField u v)) p =
            lam * repulsionRate (planarVecField u v) p := by
  rw [isKoopmanPDE_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [koopmanGenOp_fin_two (hs2 p hp)]
  simp [smul_eq_mul]

/-- Sharp zero-shear attraction rate `s₁(p) = min(∂_x u(p), ∂_y v(p))`. -/
theorem attractionRate_eq_min_of_zeroShear
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hw : ∀ p ∈ M, DifferentiableAt ℝ w p)
    (hz : HasZeroShear w M) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ M) :
    attractionRate w p = min (partialX (fun q ↦ w q 0) p) (partialY (fun q ↦ w q 1) p) :=
  attractionRate_fin_two_eq_min_of_zeroShear
    (hasFDerivAt_fin_two_of_differentiableAt (hw p hp)) (hz p hp)

/-- Sharp zero-shear repulsion rate `s₂(p) = max(∂_x u(p), ∂_y v(p))`. -/
theorem repulsionRate_eq_max_of_zeroShear
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hw : ∀ p ∈ M, DifferentiableAt ℝ w p)
    (hz : HasZeroShear w M) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ M) :
    repulsionRate w p = max (partialX (fun q ↦ w q 0) p) (partialY (fun q ↦ w q 1) p) :=
  repulsionRate_fin_two_eq_max_of_zeroShear
    (hasFDerivAt_fin_two_of_differentiableAt (hw p hp)) (hz p hp)

/-- Schwarz mixed-partial symmetry `∂_y (∂_x φ) = ∂_x (∂_y φ)` for `C²` planar functions. -/
theorem partialY_partialX_eq_partialX_partialY {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ p) :
    partialY (partialX φ) p = partialX (partialY φ) p := by
  have hφ' : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ∞ω) φ p := by
    rwa [show ((1 : ℕ) + 1 : ℕ∞ω) = 2 by norm_num]
  have hsucc := contDiffAt_succ_iff_hasFDerivAt.mp hφ'
  rcases hsucc with ⟨f', ⟨u, hu, hfd_u⟩, hfd_cd⟩
  have hev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ φ q := by
    filter_upwards [hu] with q hq
    exact (hfd_u q hq).differentiableAt
  have hevX : partialX φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 0 1) := by
    filter_upwards [hev] with q hq
    exact partialX_eq_fderiv_single hq
  have hevY : partialY φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 1 1) := by
    filter_upwards [hev] with q hq
    exact partialY_eq_fderiv_single hq
  have hfd_eq : fderiv ℝ φ =ᶠ[𝓝 p] f' := by
    filter_upwards [hu] with q hq
    exact (hfd_u q hq).fderiv
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hfd_cd.differentiableAt (by simp)).congr_of_eventuallyEq hfd_eq
  have hfdX : HasFDerivAt (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 0 1))
      ((fderiv ℝ (fderiv ℝ φ) p).flip (EuclideanSpace.single (𝕜 := ℝ) 0 1)) p := by
    have h0 :=
      hdiff_fd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single (𝕜 := ℝ) 0 1) p)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h0
  have hfdY : HasFDerivAt (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 1 1))
      ((fderiv ℝ (fderiv ℝ φ) p).flip (EuclideanSpace.single (𝕜 := ℝ) 1 1)) p := by
    have h0 :=
      hdiff_fd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single (𝕜 := ℝ) 1 1) p)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h0
  have hdiffX : DifferentiableAt ℝ (partialX φ) p :=
    hfdX.differentiableAt.congr_of_eventuallyEq hevX
  have hdiffY : DifferentiableAt ℝ (partialY φ) p :=
    hfdY.differentiableAt.congr_of_eventuallyEq hevY
  rw [partialY_eq_fderiv_single hdiffX, partialX_eq_fderiv_single hdiffY,
    hevX.fderiv_eq, hevY.fderiv_eq, hfdX.fderiv, hfdY.fderiv,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact (hφ.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- On an open zero-shear region where `∂_y v ≤ ∂_x u`, `s₂ = ∂_x u` and Equation (47) holds
iff `s₂` is a Koopman eigenfunction. -/
theorem isKoopmanPDE_repulsionRate_iff_of_zeroShear_le
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialY (fun q ↦ w q 1) p ≤ partialX (fun q ↦ w q 0) p)
    (hdx : ∀ p ∈ M, DifferentiableAt ℝ (partialX (fun q ↦ w q 0)) p) (lam : ℝ) :
    IsKoopmanPDE w M lam (repulsionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialX (fun q ↦ w q 0)) p +
          w p 1 * partialY (partialX (fun q ↦ w q 0)) p =
            lam * partialX (fun q ↦ w q 0) p := by
  have hs2 : ∀ p ∈ M, repulsionRate w p = partialX (fun q ↦ w q 0) p := fun p hp ↦ by
    rw [repulsionRate_eq_max_of_zeroShear hw hz hp, max_eq_left (hle p hp)]
  rw [isKoopmanPDE_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have hev : repulsionRate w =ᶠ[𝓝 p] partialX (fun q ↦ w q 0) := by
    filter_upwards [hM.mem_nhds hp] with q hq
    exact hs2 q hq
  have hdiff : DifferentiableAt ℝ (repulsionRate w) p := (hdx p hp).congr_of_eventuallyEq hev
  rw [koopmanGenOp_fin_two hdiff, partialX_eq_fderiv_single hdiff, partialY_eq_fderiv_single hdiff,
    hev.fderiv_eq, ← partialX_eq_fderiv_single (hdx p hp), ← partialY_eq_fderiv_single (hdx p hp),
    hs2 p hp]
  simp [smul_eq_mul]

/-- On an open zero-shear region where `∂_y v ≤ ∂_x u`, `s₁ = ∂_y v` and Equation (50) holds
iff `s₁` is a Koopman eigenfunction. -/
theorem isKoopmanPDE_attractionRate_iff_of_zeroShear_le
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialY (fun q ↦ w q 1) p ≤ partialX (fun q ↦ w q 0) p)
    (hdy : ∀ p ∈ M, DifferentiableAt ℝ (partialY (fun q ↦ w q 1)) p) (lam : ℝ) :
    IsKoopmanPDE w M lam (attractionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialY (fun q ↦ w q 1)) p +
          w p 1 * partialY (partialY (fun q ↦ w q 1)) p =
            lam * partialY (fun q ↦ w q 1) p := by
  have hs1 : ∀ p ∈ M, attractionRate w p = partialY (fun q ↦ w q 1) p := fun p hp ↦ by
    rw [attractionRate_eq_min_of_zeroShear hw hz hp, min_eq_right (hle p hp)]
  rw [isKoopmanPDE_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have hev : attractionRate w =ᶠ[𝓝 p] partialY (fun q ↦ w q 1) := by
    filter_upwards [hM.mem_nhds hp] with q hq
    exact hs1 q hq
  have hdiff : DifferentiableAt ℝ (attractionRate w) p := (hdy p hp).congr_of_eventuallyEq hev
  rw [koopmanGenOp_fin_two hdiff, partialX_eq_fderiv_single hdiff, partialY_eq_fderiv_single hdiff,
    hev.fderiv_eq, ← partialX_eq_fderiv_single (hdy p hp), ← partialY_eq_fderiv_single (hdy p hp),
    hs1 p hp]
  simp [smul_eq_mul]

/-- Swapped regime on an open zero-shear region where `∂_x u ≤ ∂_y v`: `s₂ = ∂_y v`, giving the
swapped second-order PDE for `s₂`. -/
theorem isKoopmanPDE_repulsionRate_iff_of_zeroShear_swapped
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialX (fun q ↦ w q 0) p ≤ partialY (fun q ↦ w q 1) p)
    (hdy : ∀ p ∈ M, DifferentiableAt ℝ (partialY (fun q ↦ w q 1)) p) (lam : ℝ) :
    IsKoopmanPDE w M lam (repulsionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialY (fun q ↦ w q 1)) p +
          w p 1 * partialY (partialY (fun q ↦ w q 1)) p =
            lam * partialY (fun q ↦ w q 1) p := by
  have hs2 : ∀ p ∈ M, repulsionRate w p = partialY (fun q ↦ w q 1) p := fun p hp ↦ by
    rw [repulsionRate_eq_max_of_zeroShear hw hz hp, max_eq_right (hle p hp)]
  rw [isKoopmanPDE_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have hev : repulsionRate w =ᶠ[𝓝 p] partialY (fun q ↦ w q 1) := by
    filter_upwards [hM.mem_nhds hp] with q hq
    exact hs2 q hq
  have hdiff : DifferentiableAt ℝ (repulsionRate w) p := (hdy p hp).congr_of_eventuallyEq hev
  rw [koopmanGenOp_fin_two hdiff, partialX_eq_fderiv_single hdiff, partialY_eq_fderiv_single hdiff,
    hev.fderiv_eq, ← partialX_eq_fderiv_single (hdy p hp), ← partialY_eq_fderiv_single (hdy p hp),
    hs2 p hp]
  simp [smul_eq_mul]

/-- Swapped regime on an open zero-shear region where `∂_x u ≤ ∂_y v`: `s₁ = ∂_x u`, giving the
swapped second-order PDE for `s₁`. -/
theorem isKoopmanPDE_attractionRate_iff_of_zeroShear_swapped
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialX (fun q ↦ w q 0) p ≤ partialY (fun q ↦ w q 1) p)
    (hdx : ∀ p ∈ M, DifferentiableAt ℝ (partialX (fun q ↦ w q 0)) p) (lam : ℝ) :
    IsKoopmanPDE w M lam (attractionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialX (fun q ↦ w q 0)) p +
          w p 1 * partialY (partialX (fun q ↦ w q 0)) p =
            lam * partialX (fun q ↦ w q 0) p := by
  have hs1 : ∀ p ∈ M, attractionRate w p = partialX (fun q ↦ w q 0) p := fun p hp ↦ by
    rw [attractionRate_eq_min_of_zeroShear hw hz hp, min_eq_left (hle p hp)]
  rw [isKoopmanPDE_iff]
  refine forall₂_congr fun p hp ↦ ?_
  have hev : attractionRate w =ᶠ[𝓝 p] partialX (fun q ↦ w q 0) := by
    filter_upwards [hM.mem_nhds hp] with q hq
    exact hs1 q hq
  have hdiff : DifferentiableAt ℝ (attractionRate w) p := (hdx p hp).congr_of_eventuallyEq hev
  rw [koopmanGenOp_fin_two hdiff, partialX_eq_fderiv_single hdiff, partialY_eq_fderiv_single hdiff,
    hev.fderiv_eq, ← partialX_eq_fderiv_single (hdx p hp), ← partialY_eq_fderiv_single (hdx p hp),
    hs1 p hp]
  simp [smul_eq_mul]

private lemma differentiableAt_partialX_of_contDiffAt {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (partialX φ) p := by
  have hφ' : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ∞ω) φ p := by
    rwa [show ((1 : ℕ) + 1 : ℕ∞ω) = 2 by norm_num]
  rcases contDiffAt_succ_iff_hasFDerivAt.mp hφ' with ⟨f', ⟨u, hu, hfd_u⟩, hfd_cd⟩
  have hevX : partialX φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 0 1) := by
    filter_upwards [hu] with q hq
    exact partialX_eq_fderiv_single (hfd_u q hq).differentiableAt
  have hfd_eq : fderiv ℝ φ =ᶠ[𝓝 p] f' := by
    filter_upwards [hu] with q hq
    exact (hfd_u q hq).fderiv
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hfd_cd.differentiableAt (by simp)).congr_of_eventuallyEq hfd_eq
  have hfdX : HasFDerivAt (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single (𝕜 := ℝ) 0 1))
      ((fderiv ℝ (fderiv ℝ φ) p).flip (EuclideanSpace.single (𝕜 := ℝ) 0 1)) p := by
    have h0 :=
      hdiff_fd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single (𝕜 := ℝ) 0 1) p)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h0
  exact hfdX.differentiableAt.congr_of_eventuallyEq hevX

/-- `C²` literal form of Equation (47) using Schwarz symmetry `∂_y (∂_x u) = ∂_x (∂_y u)` on an
open zero-shear region where `∂_y v ≤ ∂_x u`. -/
theorem isKoopmanPDE_repulsionRate_iff_of_zeroShear_le_contDiff
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialY (fun q ↦ w q 1) p ≤ partialX (fun q ↦ w q 0) p)
    (hcd : ContDiffOn ℝ 2 (fun q ↦ w q 0) M) (lam : ℝ) :
    IsKoopmanPDE w M lam (repulsionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialX (fun q ↦ w q 0)) p +
          w p 1 * partialX (partialY (fun q ↦ w q 0)) p =
            lam * partialX (fun q ↦ w q 0) p := by
  have hdx : ∀ p ∈ M, DifferentiableAt ℝ (partialX (fun q ↦ w q 0)) p := fun p hp ↦
    differentiableAt_partialX_of_contDiffAt (hcd.contDiffAt (hM.mem_nhds hp))
  rw [isKoopmanPDE_repulsionRate_iff_of_zeroShear_le hM hw hz hle hdx lam]
  refine forall₂_congr fun p hp ↦ ?_
  rw [partialY_partialX_eq_partialX_partialY (hcd.contDiffAt (hM.mem_nhds hp))]

/-- `C²` literal swapped form of Equation (47) for `s₁` on an open zero-shear region where
`∂_x u ≤ ∂_y v`. -/
theorem isKoopmanPDE_attractionRate_iff_of_zeroShear_swapped_contDiff
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {M : Set (EuclideanSpace ℝ (Fin 2))} (hM : IsOpen M)
    (hw : ∀ p ∈ M, DifferentiableAt ℝ w p) (hz : HasZeroShear w M)
    (hle : ∀ p ∈ M, partialX (fun q ↦ w q 0) p ≤ partialY (fun q ↦ w q 1) p)
    (hcd : ContDiffOn ℝ 2 (fun q ↦ w q 0) M) (lam : ℝ) :
    IsKoopmanPDE w M lam (attractionRate w) ↔
      ∀ p ∈ M,
        w p 0 * partialX (partialX (fun q ↦ w q 0)) p +
          w p 1 * partialX (partialY (fun q ↦ w q 0)) p =
            lam * partialX (fun q ↦ w q 0) p := by
  have hdx : ∀ p ∈ M, DifferentiableAt ℝ (partialX (fun q ↦ w q 0)) p := fun p hp ↦
    differentiableAt_partialX_of_contDiffAt (hcd.contDiffAt (hM.mem_nhds hp))
  rw [isKoopmanPDE_attractionRate_iff_of_zeroShear_swapped hM hw hz hle hdx lam]
  refine forall₂_congr fun p hp ↦ ?_
  rw [partialY_partialX_eq_partialX_partialY (hcd.contDiffAt (hM.mem_nhds hp))]

/-- First component `u(x, y) = -2 + x + (x + y)^2 - (1/3) (x + y)^3` of Equation (71). -/
noncomputable def cubicCounterexampleU (x y : ℝ) : ℝ :=
  -2 + x + (x + y) ^ 2 - (1 / 3 : ℝ) * (x + y) ^ 3

/-- Second component `v(x, y) = 1 + y - (x + y)^2 + (1/3) (x + y)^3` of Equation (71). -/
noncomputable def cubicCounterexampleV (x y : ℝ) : ℝ :=
  1 + y - (x + y) ^ 2 + (1 / 3 : ℝ) * (x + y) ^ 3

theorem cubicCounterexampleU_def (x y : ℝ) :
    cubicCounterexampleU x y = -2 + x + (x + y) ^ 2 - (1 / 3 : ℝ) * (x + y) ^ 3 := by rfl

theorem cubicCounterexampleV_def (x y : ℝ) :
    cubicCounterexampleV x y = 1 + y - (x + y) ^ 2 + (1 / 3 : ℝ) * (x + y) ^ 3 := by rfl

@[simp]
theorem cubicCounterexampleU_apply (x y : ℝ) :
    cubicCounterexampleU x y = -2 + x + (x + y) ^ 2 - (1 / 3 : ℝ) * (x + y) ^ 3 := by rfl

@[simp]
theorem cubicCounterexampleV_apply (x y : ℝ) :
    cubicCounterexampleV x y = 1 + y - (x + y) ^ 2 + (1 / 3 : ℝ) * (x + y) ^ 3 := by rfl

theorem hasFDerivAt_cubicCounterexample (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planarVecField cubicCounterexampleU cubicCounterexampleV)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![1 + 2 * (p 0 + p 1) - (p 0 + p 1) ^ 2, 2 * (p 0 + p 1) - (p 0 + p 1) ^ 2],
          ![-2 * (p 0 + p 1) + (p 0 + p 1) ^ 2,
            1 - 2 * (p 0 + p 1) + (p 0 + p 1) ^ 2]])) p := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) L0 p := L0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) L1 p := L1.hasFDerivAt
  have hs : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + q 1) (L0 + L1) p := h0.add h1
  have hs2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + q 1) ^ 2)
      ((2 * (p 0 + p 1)) • (L0 + L1)) p := by
    have := hs.pow 2
    refine this.congr_fderiv ?_
    ext v; simp [L0, L1]; ring
  have hs3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * (q 0 + q 1) ^ 3)
      (((p 0 + p 1) ^ 2) • (L0 + L1)) p := by
    have := (hs.pow 3).const_mul (1 / 3 : ℝ)
    refine this.congr_fderiv ?_
    ext v; simp [L0, L1]; ring
  have hu_fn : (fun q : EuclideanSpace ℝ (Fin 2) ↦ cubicCounterexampleU (q 0) (q 1)) =
      fun q ↦ -2 + q 0 + (q 0 + q 1) ^ 2 - (1 / 3 : ℝ) * (q 0 + q 1) ^ 3 :=
    funext fun q ↦ cubicCounterexampleU_def (q 0) (q 1)
  have hv_fn : (fun q : EuclideanSpace ℝ (Fin 2) ↦ cubicCounterexampleV (q 0) (q 1)) =
      fun q ↦ 1 + q 1 - (q 0 + q 1) ^ 2 + (1 / 3 : ℝ) * (q 0 + q 1) ^ 3 :=
    funext fun q ↦ cubicCounterexampleV_def (q 0) (q 1)
  have hu : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ cubicCounterexampleU (q 0) (q 1))
      ((1 + 2 * (p 0 + p 1) - (p 0 + p 1) ^ 2) • L0 +
        (2 * (p 0 + p 1) - (p 0 + p 1) ^ 2) • L1) p := by
    rw [hu_fn]
    have hc := (((hasFDerivAt_const (-2 : ℝ) p).add h0).add hs2).sub hs3
    refine hc.congr_fderiv ?_
    ext v; simp [L0, L1]; ring
  have hv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ cubicCounterexampleV (q 0) (q 1))
      ((-2 * (p 0 + p 1) + (p 0 + p 1) ^ 2) • L0 +
        (1 - 2 * (p 0 + p 1) + (p 0 + p 1) ^ 2) • L1) p := by
    rw [hv_fn]
    have hc := (((hasFDerivAt_const (1 : ℝ) p).add h1).sub hs2).add hs3
    refine hc.congr_fderiv ?_
    ext v; simp [L0, L1]; ring
  exact hasFDerivAt_planarVecField hu hv

private lemma partialX_cubicU (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun q ↦ cubicCounterexampleU (q 0) (q 1)) p =
      1 + 2 * (p 0 + p 1) - (p 0 + p 1) ^ 2 := by
  have hd := (hasFDerivAt_cubicCounterexample p).differentiableAt
  have hM := deformationMatrix_fin_two hd
  have hM' := deformationMatrix_fin_two_of_hasFDerivAt (hasFDerivAt_cubicCounterexample p)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hM.symm.trans hM')
  simpa using h00

private lemma partialY_cubicU (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ cubicCounterexampleU (q 0) (q 1)) p =
      2 * (p 0 + p 1) - (p 0 + p 1) ^ 2 := by
  have hd := (hasFDerivAt_cubicCounterexample p).differentiableAt
  have hM := deformationMatrix_fin_two hd
  have hM' := deformationMatrix_fin_two_of_hasFDerivAt (hasFDerivAt_cubicCounterexample p)
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hM.symm.trans hM')
  simpa using h01

private lemma partialX_cubicV (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun q ↦ cubicCounterexampleV (q 0) (q 1)) p =
      -2 * (p 0 + p 1) + (p 0 + p 1) ^ 2 := by
  have hd := (hasFDerivAt_cubicCounterexample p).differentiableAt
  have hM := deformationMatrix_fin_two hd
  have hM' := deformationMatrix_fin_two_of_hasFDerivAt (hasFDerivAt_cubicCounterexample p)
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) (hM.symm.trans hM')
  simpa using h10

private lemma partialY_cubicV (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ cubicCounterexampleV (q 0) (q 1)) p =
      1 - 2 * (p 0 + p 1) + (p 0 + p 1) ^ 2 := by
  have hd := (hasFDerivAt_cubicCounterexample p).differentiableAt
  have hM := deformationMatrix_fin_two hd
  have hM' := deformationMatrix_fin_two_of_hasFDerivAt (hasFDerivAt_cubicCounterexample p)
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hM.symm.trans hM')
  simpa using h11

/-- The cubic vector field (Equation (71)) satisfies zero shear everywhere on `ℝ²`. -/
theorem hasZeroShear_cubicCounterexample :
    HasZeroShear (planarVecField cubicCounterexampleU cubicCounterexampleV) univ := by
  intro p _
  simp only [planarVecField_apply_zero, planarVecField_apply_one, partialY_cubicU, partialX_cubicV]
  ring

/-- Counterexample to the unrestricted Section 6 equations (45) and (48) (Erratum #4):
the cubic vector field of Equation (71) satisfies zero shear globally, yet at `(3, 0)` we have
`∂_x u = -2 < 4 = ∂_y v`, so `s₁ = -2 ≠ ∂_y v` and `s₂ = 4 ≠ ∂_x u`. -/
theorem counterexample_section6_zeroShear_formula :
    let w := planarVecField cubicCounterexampleU cubicCounterexampleV
    let p := planarVec2 3 0
    HasZeroShear w univ ∧
      partialX (fun q ↦ w q 0) p = -2 ∧
      partialY (fun q ↦ w q 1) p = 4 ∧
      attractionRate w p = -2 ∧
      repulsionRate w p = 4 ∧
      attractionRate w p ≠ partialY (fun q ↦ w q 1) p ∧
      repulsionRate w p ≠ partialX (fun q ↦ w q 0) p := by
  intro w p
  have hz : HasZeroShear w univ := hasZeroShear_cubicCounterexample
  have hux : partialX (fun q ↦ w q 0) p = -2 := by
    simp only [w, p, planarVecField_apply_zero, partialX_cubicU, planarVec2_zero, planarVec2_one]
    norm_num
  have hvy : partialY (fun q ↦ w q 1) p = 4 := by
    simp only [w, p, planarVecField_apply_one, partialY_cubicV, planarVec2_zero, planarVec2_one]
    norm_num
  have hs1 : attractionRate w p = -2 := by
    have hdiff : ∀ q ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w q :=
      fun q _ ↦ (hasFDerivAt_cubicCounterexample q).differentiableAt
    rw [attractionRate_eq_min_of_zeroShear hdiff hz (mem_univ p), hux, hvy]
    norm_num
  have hs2 : repulsionRate w p = 4 := by
    have hdiff : ∀ q ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w q :=
      fun q _ ↦ (hasFDerivAt_cubicCounterexample q).differentiableAt
    rw [repulsionRate_eq_max_of_zeroShear hdiff hz (mem_univ p), hux, hvy]
    norm_num
  refine ⟨hz, hux, hvy, hs1, hs2, ?_, ?_⟩
  · rw [hs1, hvy]; norm_num
  · rw [hs2, hux]; norm_num

end GeneralTwoDim

end Papers.arxiv_2109_12163
