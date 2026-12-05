module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

/-!
# Closed Generating Curves and Reinhardt Real Hypersurfaces

This module formalizes the geometric foundations for compact strictly pseudoconvex Reinhardt
real hypersurfaces in `ℂ²` with closed generating curves, following Dall'Ara and Son, proved
under standard Lean axioms.

## Main declarations

* `GeneratingCurve`: closed simple smooth unit-speed generating curve `γ(s) = (ξ(s), η(s))`
  with positive curvature `κ(s) > 0` satisfying the Frenet equations `p' = κ q` and `q' = -κ p`.
* `GeneratingCurve.integral_kappa_eq_two_pi`: Hopf's Umlaufsatz gives `∫₀^ℓ κ(s) ds = 2π`,
  together with the `AddCircle γ.ell` integral version `GeneratingCurve.integral_addCircle_kappa`.
* `reinhardtToricAction`, `IsReinhardtSet`, `singularFreePart`, `HasClosedGeneratingCurve`,
  `reinhardtParam`, `reinhardtHypersurface`: the `𝕋²`-action on `ℂ²`, its singular-free locus
  `M*`, the closed-generating-curve condition `M = M*`, and the compact, connected,
  `𝕋²`-invariant hypersurface `M = M* ≃ (ℝ/ℓℤ) × 𝕋²` with free `𝕋²`-action.
* `GeneratingCurve.IsCircle`, `circleGeneratingCurve`,
  `GeneratingCurve.isCircle_iff_exists_circle_params`, `reinhardtHypersurface_circle_iff`:
  characterization of constant-curvature curves and the logarithmic circle equation for `M`.
* `normalizedTheta`, `thetaForm`, `thetaFormℂ`, `reebVec`, `Z1Vec`, `Z1BarVec`, `theta1Form`,
  `dthetaForm`: the normalized pseudohermitian structure, CR frame, dual coframe, and exterior
  derivative identities `θ(T) = 1`, `θ(Z₁) = 0`, `θ¹(Z₁) = 1`, `θ¹(Z₁̄) = 0`, `θ¹(T) = 0`,
  `dθ(T, Z₁) = 0`, and `-i dθ(Z₁, Z₁̄) = 1`.
* `websterScalarCurvature`, `volume_reinhardtHypersurface`, `integral_websterScalarCurvature`:
  the total volume `8π³` and integrated Webster scalar curvature `2π² ∫₀^ℓ κ² ds`.

## Source correspondence

Formalizes Section 1, Section 2 (CR frame and connection preliminaries), and Section 4 (circle
parametrization) of `main.tex` (`arXiv:2110.06704v1`).

## Formalization Notes

In `main.tex` (Section 1, Theorem 1.2 display), the second
logarithm in the circle-model defining equation repeats `|z|` in place of `|w|`; here
`reinhardtHypersurface_circle_iff` formalizes the corrected equation using `‖p.1‖` and `‖p.2‖`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2110_06704

/-! ### Part 1: Closed strictly convex generating curves and Hopf's Umlaufsatz -/

/-- A closed strictly convex simple unit-speed generating curve `γ(s) = (ξ(s), η(s))` of length
`ell > 0` in `ℝ²`, with positive curvature `κ` and Frenet equations `(η')' = κ ξ'` and
`(ξ')' = -κ η'`. -/
@[ext]
structure GeneratingCurve where
  /-- Length of the closed generating curve. -/
  ell : ℝ
  /-- Positivity of the curve length. -/
  ell_pos : 0 < ell
  /-- First logarithmic coordinate `ξ(s)`. -/
  xi : ℝ → ℝ
  /-- Second logarithmic coordinate `η(s)`. -/
  eta : ℝ → ℝ
  /-- Smoothness of `ξ`. -/
  xi_contDiff : ContDiff ℝ ∞ xi
  /-- Smoothness of `η`. -/
  eta_contDiff : ContDiff ℝ ∞ eta
  /-- `ell`-periodicity of `ξ`. -/
  xi_periodic : Function.Periodic xi ell
  /-- `ell`-periodicity of `η`. -/
  eta_periodic : Function.Periodic eta ell
  /-- Curvature function `κ(s)`. -/
  kappa : ℝ → ℝ
  /-- Strict positivity of the curvature. -/
  kappa_pos : ∀ s, 0 < kappa s
  /-- Simplicity of the closed curve on `[0, ell)`. -/
  injOn : Set.InjOn (fun s ↦ (xi s, eta s)) (Set.Ico 0 ell)
  /-- Unit-speed parametrization `η'(s)² + ξ'(s)² = 1`. -/
  unitSpeed : ∀ s, (deriv eta s) ^ 2 + (deriv xi s) ^ 2 = 1
  /-- Frenet relation `η''(s) = κ(s) ξ'(s)`. -/
  frenet_p : ∀ s, deriv (deriv eta) s = kappa s * deriv xi s
  /-- Frenet relation `ξ''(s) = -κ(s) η'(s)`. -/
  frenet_q : ∀ s, deriv (deriv xi) s = -kappa s * deriv eta s

private lemma periodic_deriv_real {f : ℝ → ℝ} {T : ℝ} (hf : Differentiable ℝ f)
    (hper : Function.Periodic f T) : Function.Periodic (deriv f) T := fun s ↦ by
  have hlin : HasDerivAt (fun x : ℝ ↦ x + T) 1 s := (hasDerivAt_id' s).add_const T
  have h := (hf (s + T)).hasDerivAt.scomp s hlin
  rw [one_smul] at h
  have heq : (f ∘ fun x : ℝ ↦ x + T) = f := funext hper
  rw [heq] at h
  exact h.deriv.symm

namespace GeneratingCurve

/-- Tangent component `p(s) = η'(s)`. -/
abbrev p (γ : GeneratingCurve) : ℝ → ℝ := deriv γ.eta

/-- Tangent component `q(s) = ξ'(s)`. -/
abbrev q (γ : GeneratingCurve) : ℝ → ℝ := deriv γ.xi

/-- Planar generating curve viewed in `ℂ`, `s ↦ ξ(s) + i η(s)`. -/
abbrev complexCurve (γ : GeneratingCurve) (s : ℝ) : ℂ :=
  (γ.xi s : ℂ) + Complex.I * (γ.eta s : ℂ)

@[simp]
theorem p_apply (γ : GeneratingCurve) (s : ℝ) : γ.p s = deriv γ.eta s := rfl

@[simp]
theorem q_apply (γ : GeneratingCurve) (s : ℝ) : γ.q s = deriv γ.xi s := rfl

@[simp]
theorem complexCurve_apply (γ : GeneratingCurve) (s : ℝ) :
    γ.complexCurve s = (γ.xi s : ℂ) + Complex.I * (γ.eta s : ℂ) := rfl

instance instFactEllPos (γ : GeneratingCurve) : Fact (0 < γ.ell) := ⟨γ.ell_pos⟩

theorem xi_differentiable (γ : GeneratingCurve) : Differentiable ℝ γ.xi :=
  γ.xi_contDiff.differentiable (by simp)

theorem eta_differentiable (γ : GeneratingCurve) : Differentiable ℝ γ.eta :=
  γ.eta_contDiff.differentiable (by simp)

theorem xi_continuous (γ : GeneratingCurve) : Continuous γ.xi :=
  γ.xi_contDiff.continuous

theorem eta_continuous (γ : GeneratingCurve) : Continuous γ.eta :=
  γ.eta_contDiff.continuous

theorem p_contDiff (γ : GeneratingCurve) : ContDiff ℝ ∞ γ.p :=
  γ.eta_contDiff.deriv' (n := ∞)

theorem q_contDiff (γ : GeneratingCurve) : ContDiff ℝ ∞ γ.q :=
  γ.xi_contDiff.deriv' (n := ∞)

theorem p_differentiable (γ : GeneratingCurve) : Differentiable ℝ γ.p :=
  γ.p_contDiff.differentiable (by simp)

theorem q_differentiable (γ : GeneratingCurve) : Differentiable ℝ γ.q :=
  γ.q_contDiff.differentiable (by simp)

theorem p_continuous (γ : GeneratingCurve) : Continuous γ.p :=
  γ.p_contDiff.continuous

theorem q_continuous (γ : GeneratingCurve) : Continuous γ.q :=
  γ.q_contDiff.continuous

theorem p_periodic (γ : GeneratingCurve) : Function.Periodic γ.p γ.ell :=
  periodic_deriv_real γ.eta_differentiable γ.eta_periodic

theorem q_periodic (γ : GeneratingCurve) : Function.Periodic γ.q γ.ell :=
  periodic_deriv_real γ.xi_differentiable γ.xi_periodic

theorem unitSpeed_pq (γ : GeneratingCurve) (s : ℝ) : γ.p s ^ 2 + γ.q s ^ 2 = 1 :=
  γ.unitSpeed s

theorem frenet_p_eq (γ : GeneratingCurve) (s : ℝ) : deriv γ.p s = γ.kappa s * γ.q s :=
  γ.frenet_p s

theorem frenet_q_eq (γ : GeneratingCurve) (s : ℝ) : deriv γ.q s = -γ.kappa s * γ.p s :=
  γ.frenet_q s

theorem kappa_ne_zero (γ : GeneratingCurve) (s : ℝ) : γ.kappa s ≠ 0 :=
  (γ.kappa_pos s).ne'

/-- Curvature recovered as `κ = p' q - q' p`. -/
theorem kappa_eq_frenet (γ : GeneratingCurve) (s : ℝ) :
    γ.kappa s = deriv γ.p s * γ.q s - deriv γ.q s * γ.p s := by
  rw [γ.frenet_p_eq s, γ.frenet_q_eq s]
  calc
    γ.kappa s = γ.kappa s * 1 := (mul_one _).symm
    _ = γ.kappa s * (γ.p s ^ 2 + γ.q s ^ 2) := by rw [γ.unitSpeed_pq s]
    _ = γ.kappa s * γ.q s * γ.q s - -γ.kappa s * γ.p s * γ.p s := by ring

/-- Smoothness of the curvature function `κ`, proved from `κ = p' q - q' p`. -/
theorem kappa_contDiff (γ : GeneratingCurve) : ContDiff ℝ ∞ γ.kappa := by
  have heq : γ.kappa = fun s ↦ deriv γ.p s * γ.q s - deriv γ.q s * γ.p s :=
    funext γ.kappa_eq_frenet
  rw [heq]
  exact ((γ.p_contDiff.deriv' (n := ∞)).mul γ.q_contDiff).sub
    ((γ.q_contDiff.deriv' (n := ∞)).mul γ.p_contDiff)

theorem kappa_differentiable (γ : GeneratingCurve) : Differentiable ℝ γ.kappa :=
  γ.kappa_contDiff.differentiable (by simp)

theorem kappa_continuous (γ : GeneratingCurve) : Continuous γ.kappa :=
  γ.kappa_contDiff.continuous

theorem kappa_periodic (γ : GeneratingCurve) : Function.Periodic γ.kappa γ.ell := fun s ↦ by
  rw [γ.kappa_eq_frenet (s + γ.ell), γ.kappa_eq_frenet s,
    periodic_deriv_real γ.p_differentiable γ.p_periodic s,
    periodic_deriv_real γ.q_differentiable γ.q_periodic s,
    γ.q_periodic s, γ.p_periodic s]

theorem complexCurve_contDiff (γ : GeneratingCurve) : ContDiff ℝ ∞ γ.complexCurve := by
  have hre : ContDiff ℝ ∞ (fun s : ℝ ↦ (γ.xi s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp γ.xi_contDiff
  have him : ContDiff ℝ ∞ (fun s : ℝ ↦ (γ.eta s : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp γ.eta_contDiff
  exact hre.add (contDiff_const.mul him)

theorem complexCurve_periodic (γ : GeneratingCurve) : Function.Periodic γ.complexCurve γ.ell :=
  fun s ↦ by simp only [complexCurve_apply, γ.xi_periodic s, γ.eta_periodic s]

theorem complexCurve_injOn (γ : GeneratingCurve) : Set.InjOn γ.complexCurve (Set.Ico 0 γ.ell) := by
  intro s hs t ht hst
  simp only [complexCurve_apply, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero] at hst
  exact γ.injOn hs ht (Prod.ext hst.1 hst.2)

theorem hasDerivAt_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    HasDerivAt γ.complexCurve ((γ.q s : ℂ) + Complex.I * (γ.p s : ℂ)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (γ.xi t : ℂ)) (γ.q s : ℂ) s :=
    (γ.xi_differentiable s).hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ ↦ (γ.eta t : ℂ)) (γ.p s : ℂ) s :=
    (γ.eta_differentiable s).hasDerivAt.ofReal_comp
  exact h1.add (h2.const_mul Complex.I)

theorem deriv_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    deriv γ.complexCurve s = (γ.q s : ℂ) + Complex.I * (γ.p s : ℂ) :=
  (γ.hasDerivAt_complexCurve s).deriv

theorem norm_sq_deriv_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    ‖deriv γ.complexCurve s‖ ^ 2 = 1 := by
  rw [γ.deriv_complexCurve s, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero]
  rw [← sq, ← sq, add_comm]
  exact γ.unitSpeed_pq s

theorem norm_deriv_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    ‖deriv γ.complexCurve s‖ = 1 := by
  have hsq : ‖deriv γ.complexCurve s‖ ^ 2 = 1 ^ 2 := by
    rw [one_pow]; exact γ.norm_sq_deriv_complexCurve s
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem deriv_complexCurve_ne_zero (γ : GeneratingCurve) (s : ℝ) :
    deriv γ.complexCurve s ≠ 0 := by
  intro h0
  have hn := γ.norm_deriv_complexCurve s
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

theorem deriv_deriv_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    deriv (deriv γ.complexCurve) s = Complex.I * (γ.kappa s : ℂ) * deriv γ.complexCurve s := by
  have hd_fun : deriv γ.complexCurve = fun t ↦ (γ.q t : ℂ) + Complex.I * (γ.p t : ℂ) :=
    funext γ.deriv_complexCurve
  have h1 : HasDerivAt (fun t : ℝ ↦ (γ.q t : ℂ)) ((deriv γ.q s : ℝ) : ℂ) s :=
    (γ.q_differentiable s).hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ ↦ (γ.p t : ℂ)) ((deriv γ.p s : ℝ) : ℂ) s :=
    (γ.p_differentiable s).hasDerivAt.ofReal_comp
  have hd2 : HasDerivAt (deriv γ.complexCurve)
      (((deriv γ.q s : ℝ) : ℂ) + Complex.I * ((deriv γ.p s : ℝ) : ℂ)) s := by
    rw [hd_fun]
    exact h1.add (h2.const_mul Complex.I)
  rw [hd2.deriv, γ.deriv_complexCurve s, γ.frenet_q_eq s, γ.frenet_p_eq s]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem angleDeriv_deriv_complexCurve (γ : GeneratingCurve) (s : ℝ) :
    TauCeti.angleDeriv (deriv γ.complexCurve) s = γ.kappa s := by
  rw [TauCeti.angleDeriv_apply, γ.deriv_deriv_complexCurve s, γ.norm_sq_deriv_complexCurve s,
    div_one, γ.deriv_complexCurve s]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero]
  calc
    γ.q s * (γ.kappa s * γ.q s) + -γ.p s * (0 - γ.kappa s * γ.p s)
      = γ.kappa s * (γ.p s ^ 2 + γ.q s ^ 2) := by ring
    _ = γ.kappa s := by rw [γ.unitSpeed_pq s, mul_one]

theorem turningIntegral_complexCurve (γ : GeneratingCurve) :
    TauCeti.turningIntegral γ.complexCurve 0 γ.ell = ∫ s in (0 : ℝ)..γ.ell, γ.kappa s := by
  rw [TauCeti.turningIntegral_def]
  exact intervalIntegral.integral_congr fun s _ ↦ γ.angleDeriv_deriv_complexCurve s

/-- Total curvature of a closed strictly convex generating curve equals `2π` by Hopf's
Umlaufsatz. -/
theorem integral_kappa_eq_two_pi (γ : GeneratingCurve) :
    ∫ s in (0 : ℝ)..γ.ell, γ.kappa s = 2 * Real.pi := by
  have hturn := TauCeti.turningIntegral_eq_two_pi_mul_jordanSign γ.ell_pos
    (γ.complexCurve_contDiff.of_le (by simp)) γ.complexCurve_periodic
    γ.deriv_complexCurve_ne_zero γ.complexCurve_injOn
  rw [γ.turningIntegral_complexCurve] at hturn
  have hpos : 0 < ∫ s in (0 : ℝ)..γ.ell, γ.kappa s :=
    intervalIntegral.integral_pos γ.ell_pos γ.kappa_continuous.continuousOn
      (fun s _ ↦ (γ.kappa_pos s).le) ⟨0, left_mem_Icc.mpr γ.ell_pos.le, γ.kappa_pos 0⟩
  have hjs : TauCeti.Contour.jordanSign γ.complexCurve 0 γ.ell = 1 := by
    rcases TauCeti.Contour.jordanSign_eq_one_or_neg_one_or_zero γ.complexCurve 0 γ.ell with
      h1 | hn1 | h0
    · exact h1
    · exfalso
      rw [hn1, Int.cast_neg, Int.cast_one, mul_neg_one] at hturn
      linarith [Real.pi_pos]
    · exfalso
      rw [h0, Int.cast_zero, mul_zero] at hturn
      linarith
  rw [hturn, hjs, Int.cast_one, mul_one]

/-- Total curvature over any shifted period `[a, a + ℓ]` equals `2π`. -/
theorem integral_kappa_eq_two_pi_of_shift (γ : GeneratingCurve) (a : ℝ) :
    ∫ s in a..a + γ.ell, γ.kappa s = 2 * Real.pi := by
  rw [γ.kappa_periodic.intervalIntegral_add_eq a 0, zero_add]
  exact γ.integral_kappa_eq_two_pi

/-- Total curvature integrated over `AddCircle γ.ell` equals `2π`. -/
theorem integral_addCircle_kappa (γ : GeneratingCurve) :
    ∫ s : AddCircle γ.ell, γ.kappa_periodic.lift s = 2 * Real.pi := by
  rw [← AddCircle.intervalIntegral_preimage γ.ell 0]
  have heq : (fun s : ℝ ↦ γ.kappa_periodic.lift (s : AddCircle γ.ell)) = γ.kappa :=
    funext fun s ↦ Function.Periodic.lift_coe γ.kappa_periodic s
  rw [heq, zero_add]
  exact γ.integral_kappa_eq_two_pi

end GeneratingCurve

/-! ### Part 2: Reinhardt hypersurfaces in `ℂ²` -/

/-- Standard `𝕋²`-toric action `(x, y) ⋅ (z, w) = (e^{ix} z, e^{iy} w)` on `ℂ²`. -/
def reinhardtToricAction (x y : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * (x : ℂ)) * z.1, Complex.exp (Complex.I * (y : ℂ)) * z.2)

@[simp]
theorem reinhardtToricAction_apply (x y : ℝ) (z : ℂ × ℂ) :
    reinhardtToricAction x y z =
      (Complex.exp (Complex.I * (x : ℂ)) * z.1, Complex.exp (Complex.I * (y : ℂ)) * z.2) := rfl

theorem reinhardtToricAction_zero (z : ℂ × ℂ) : reinhardtToricAction 0 0 z = z := by
  simp [reinhardtToricAction]

theorem reinhardtToricAction_add (x₁ y₁ x₂ y₂ : ℝ) (z : ℂ × ℂ) :
    reinhardtToricAction x₁ y₁ (reinhardtToricAction x₂ y₂ z) =
      reinhardtToricAction (x₁ + x₂) (y₁ + y₂) z := by
  ext <;>
    simp [reinhardtToricAction, mul_add, Complex.exp_add, mul_assoc]

/-- A subset `M ⊂ ℂ²` is Reinhardt if it is invariant under the standard `𝕋²`-action. -/
def IsReinhardtSet (M : Set (ℂ × ℂ)) : Prop :=
  ∀ x y : ℝ, ∀ p ∈ M, reinhardtToricAction x y p ∈ M

theorem isReinhardtSet_def (M : Set (ℂ × ℂ)) :
    IsReinhardtSet M ↔ ∀ x y : ℝ, ∀ p ∈ M, reinhardtToricAction x y p ∈ M := Iff.rfl

/-- The singular-free locus `M* = {(z, w) ∈ M | z w ≠ 0}` of a set `M ⊂ ℂ²`. -/
def singularFreePart (M : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  {p ∈ M | p.1 * p.2 ≠ 0}

@[simp]
theorem mem_singularFreePart_iff {M : Set (ℂ × ℂ)} {p : ℂ × ℂ} :
    p ∈ singularFreePart M ↔ p ∈ M ∧ p.1 * p.2 ≠ 0 := Iff.rfl

/-- A Reinhardt subset `M ⊂ ℂ²` has a closed generating curve if `M` is compact, connected, and
equals its singular-free locus `M = M*`. -/
def HasClosedGeneratingCurve (M : Set (ℂ × ℂ)) : Prop :=
  IsReinhardtSet M ∧ IsCompact M ∧ IsConnected M ∧ singularFreePart M = M

@[simp]
theorem hasClosedGeneratingCurve_iff (M : Set (ℂ × ℂ)) :
    HasClosedGeneratingCurve M ↔
      IsReinhardtSet M ∧ IsCompact M ∧ IsConnected M ∧ singularFreePart M = M := Iff.rfl

/-- Standard parametrization `(s, x, y) ↦ (exp(ξ(s) + ix), exp(η(s) + iy))` of the Reinhardt
hypersurface associated to `γ`. -/
def reinhardtParam (γ : GeneratingCurve) (s x y : ℝ) : ℂ × ℂ :=
  (Complex.exp ((γ.xi s : ℂ) + Complex.I * (x : ℂ)),
   Complex.exp ((γ.eta s : ℂ) + Complex.I * (y : ℂ)))

@[simp]
theorem reinhardtParam_apply (γ : GeneratingCurve) (s x y : ℝ) :
    reinhardtParam γ s x y =
      (Complex.exp ((γ.xi s : ℂ) + Complex.I * (x : ℂ)),
       Complex.exp ((γ.eta s : ℂ) + Complex.I * (y : ℂ))) := rfl

theorem reinhardtToricAction_reinhardtParam (γ : GeneratingCurve) (x' y' s x y : ℝ) :
    reinhardtToricAction x' y' (reinhardtParam γ s x y) =
      reinhardtParam γ s (x + x') (y + y') := by
  ext <;>
    simp [reinhardtToricAction, reinhardtParam, ← Complex.exp_add] <;>
    congr 1 <;> ring

theorem reinhardtParam_periodic_s (γ : GeneratingCurve) (s x y : ℝ) :
    reinhardtParam γ (s + γ.ell) x y = reinhardtParam γ s x y := by
  simp only [reinhardtParam, γ.xi_periodic s, γ.eta_periodic s]

theorem reinhardtParam_periodic_x (γ : GeneratingCurve) (s x y : ℝ) :
    reinhardtParam γ s (x + 2 * Real.pi) y = reinhardtParam γ s x y := by
  ext
  · simp only [reinhardtParam, Complex.ofReal_add, mul_add, ← add_assoc, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      simpa [mul_comm] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  · rfl

theorem reinhardtParam_periodic_y (γ : GeneratingCurve) (s x y : ℝ) :
    reinhardtParam γ s x (y + 2 * Real.pi) = reinhardtParam γ s x y := by
  ext
  · rfl
  · simp only [reinhardtParam, Complex.ofReal_add, mul_add, ← add_assoc, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      simpa [mul_comm] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]

/-- The closed Reinhardt real hypersurface `M ⊂ ℂ²` generated by `γ`. -/
def reinhardtHypersurface (γ : GeneratingCurve) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | ∃ s x y : ℝ, p = reinhardtParam γ s x y}

@[simp]
theorem mem_reinhardtHypersurface_iff {γ : GeneratingCurve} {p : ℂ × ℂ} :
    p ∈ reinhardtHypersurface γ ↔ ∃ s x y : ℝ, p = reinhardtParam γ s x y := Iff.rfl

theorem reinhardtParam_mem (γ : GeneratingCurve) (s x y : ℝ) :
    reinhardtParam γ s x y ∈ reinhardtHypersurface γ := ⟨s, x, y, rfl⟩

theorem nonempty_reinhardtHypersurface (γ : GeneratingCurve) :
    (reinhardtHypersurface γ).Nonempty :=
  ⟨reinhardtParam γ 0 0 0, reinhardtParam_mem γ 0 0 0⟩

theorem norm_reinhardtParam_fst (γ : GeneratingCurve) (s x y : ℝ) :
    ‖(reinhardtParam γ s x y).1‖ = Real.exp (γ.xi s) := by
  simp only [reinhardtParam, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]

theorem norm_reinhardtParam_snd (γ : GeneratingCurve) (s x y : ℝ) :
    ‖(reinhardtParam γ s x y).2‖ = Real.exp (γ.eta s) := by
  simp only [reinhardtParam, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]

/-- Membership characterization of `reinhardtHypersurface γ` in logarithmic coordinates. -/
theorem mem_reinhardtHypersurface_iff_log {γ : GeneratingCurve} {p : ℂ × ℂ} :
    p ∈ reinhardtHypersurface γ ↔
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∃ s : ℝ, Real.log ‖p.1‖ = γ.xi s ∧ Real.log ‖p.2‖ = γ.eta s := by
  constructor
  · rintro ⟨s, x, y, rfl⟩
    refine ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, s, ?_, ?_⟩
    · rw [norm_reinhardtParam_fst, Real.log_exp]
    · rw [norm_reinhardtParam_snd, Real.log_exp]
  · rintro ⟨hp1, hp2, s, h1, h2⟩
    refine ⟨s, Complex.arg p.1, Complex.arg p.2, ?_⟩
    ext
    · simp only [reinhardtParam, Complex.exp_add]
      have hnorm : (Real.exp (γ.xi s) : ℂ) = (‖p.1‖ : ℂ) := by
        rw [← h1, Real.exp_log (norm_pos_iff.mpr hp1)]
      rw [← Complex.ofReal_exp, hnorm]
      exact (Complex.norm_mul_exp_arg_mul_I p.1).symm.trans (by rw [mul_comm Complex.I])
    · simp only [reinhardtParam, Complex.exp_add]
      have hnorm : (Real.exp (γ.eta s) : ℂ) = (‖p.2‖ : ℂ) := by
        rw [← h2, Real.exp_log (norm_pos_iff.mpr hp2)]
      rw [← Complex.ofReal_exp, hnorm]
      exact (Complex.norm_mul_exp_arg_mul_I p.2).symm.trans (by rw [mul_comm Complex.I])

theorem isReinhardtSet_reinhardtHypersurface (γ : GeneratingCurve) :
    IsReinhardtSet (reinhardtHypersurface γ) := by
  rintro x' y' p ⟨s, x, y, rfl⟩
  rw [reinhardtToricAction_reinhardtParam]
  exact reinhardtParam_mem γ s (x + x') (y + y')

theorem singularFreePart_reinhardtHypersurface (γ : GeneratingCurve) :
    singularFreePart (reinhardtHypersurface γ) = reinhardtHypersurface γ := by
  ext p
  simp only [mem_singularFreePart_iff, and_iff_left_iff_imp]
  rintro ⟨s, x, y, rfl⟩
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

private lemma continuous_reinhardtParam (γ : GeneratingCurve) :
    Continuous (fun t : ℝ × ℝ × ℝ ↦ reinhardtParam γ t.1 t.2.1 t.2.2) := by
  have h1 : Continuous (fun t : ℝ × ℝ × ℝ ↦ ((γ.xi t.1 : ℂ) + Complex.I * (t.2.1 : ℂ))) :=
    (Complex.continuous_ofReal.comp (γ.xi_continuous.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_snd)))
  have h2 : Continuous (fun t : ℝ × ℝ × ℝ ↦ ((γ.eta t.1 : ℂ) + Complex.I * (t.2.2 : ℂ))) :=
    (Complex.continuous_ofReal.comp (γ.eta_continuous.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.comp continuous_snd)))
  exact (Complex.continuous_exp.comp h1).prodMk (Complex.continuous_exp.comp h2)

private lemma exists_mem_Ico_addCircle_eq {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ x' ∈ Set.Ico 0 T, (x' : AddCircle T) = (x : AddCircle T) := by
  let _ : Fact (0 < T) := ⟨hT⟩
  exact AddCircle.eq_coe_Ico (x : AddCircle T)

private lemma periodic_addCircle_eq {α : Type*} {f : ℝ → α} {T : ℝ}
    (hper : Function.Periodic f T) {a b : ℝ}
    (hab : (a : AddCircle T) = (b : AddCircle T)) : f a = f b := by
  have hmem : -b + a ∈ AddSubgroup.zmultiples T :=
    QuotientAddGroup.eq.mp hab.symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  rw [zsmul_eq_mul] at hk
  have ha : a = b + (k : ℝ) * T := by linarith
  rw [ha]
  exact hper.int_mul k b

theorem exp_xi_periodic (γ : GeneratingCurve) :
    Function.Periodic (fun s ↦ (Real.exp (γ.xi s) : ℂ)) γ.ell := fun s ↦ by
  simp [γ.xi_periodic s]

theorem exp_eta_periodic (γ : GeneratingCurve) :
    Function.Periodic (fun s ↦ (Real.exp (γ.eta s) : ℂ)) γ.ell := fun s ↦ by
  simp [γ.eta_periodic s]

theorem exp_I_periodic :
    Function.Periodic (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) (2 * Real.pi) := fun x ↦ by
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    simpa [mul_comm] using Complex.exp_two_pi_mul_I
  rw [h2pi, mul_one]

/-- The closed Reinhardt hypersurface `M` is the image of `[0, ℓ] × [0, 2π] × [0, 2π]` under
`reinhardtParam γ`. -/
theorem reinhardtHypersurface_eq_image_Icc (γ : GeneratingCurve) :
    reinhardtHypersurface γ =
      (fun t : ℝ × ℝ × ℝ ↦ reinhardtParam γ t.1 t.2.1 t.2.2) ''
        (Set.Icc 0 γ.ell ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  ext p
  constructor
  · rintro ⟨s, x, y, rfl⟩
    obtain ⟨s', hs', hs_eq⟩ := exists_mem_Ico_addCircle_eq γ.ell_pos s
    obtain ⟨x', hx', hx_eq⟩ := exists_mem_Ico_addCircle_eq Real.two_pi_pos x
    obtain ⟨y', hy', hy_eq⟩ := exists_mem_Ico_addCircle_eq Real.two_pi_pos y
    refine ⟨(s', x', y'),
      ⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩, ?_⟩
    dsimp only
    have hxi := periodic_addCircle_eq γ.xi_periodic hs_eq
    have heta := periodic_addCircle_eq γ.eta_periodic hs_eq
    have hexpx := periodic_addCircle_eq exp_I_periodic hx_eq
    have hexpy := periodic_addCircle_eq exp_I_periodic hy_eq
    ext <;> simp only [reinhardtParam_apply, Complex.exp_add, hxi, heta, hexpx, hexpy]
  · rintro ⟨⟨s, x, y⟩, _, rfl⟩
    exact reinhardtParam_mem γ s x y

theorem isCompact_reinhardtHypersurface (γ : GeneratingCurve) :
    IsCompact (reinhardtHypersurface γ) := by
  rw [reinhardtHypersurface_eq_image_Icc]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    (continuous_reinhardtParam γ)

theorem isPathConnected_reinhardtHypersurface (γ : GeneratingCurve) :
    IsPathConnected (reinhardtHypersurface γ) := by
  rw [reinhardtHypersurface_eq_image_Icc]
  have hconv : Convex ℝ
      (Set.Icc 0 γ.ell ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hne : (Set.Icc 0 γ.ell ×ˢ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)).Nonempty :=
    ⟨(0, 0, 0), ⟨left_mem_Icc.mpr γ.ell_pos.le,
      left_mem_Icc.mpr Real.two_pi_pos.le, left_mem_Icc.mpr Real.two_pi_pos.le⟩⟩
  exact (hconv.isPathConnected hne).image (continuous_reinhardtParam γ)

theorem isConnected_reinhardtHypersurface (γ : GeneratingCurve) :
    IsConnected (reinhardtHypersurface γ) :=
  (isPathConnected_reinhardtHypersurface γ).isConnected

/-- Parametrization map from the 3-torus `(ℝ/ℓℤ) × (ℝ/2πℤ) × (ℝ/2πℤ)` onto
`reinhardtHypersurface γ`. -/
def reinhardtTorusMap (γ : GeneratingCurve)
    (t : AddCircle γ.ell × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    reinhardtHypersurface γ :=
  ⟨((exp_xi_periodic γ).lift t.1 * exp_I_periodic.lift t.2.1,
    (exp_eta_periodic γ).lift t.1 * exp_I_periodic.lift t.2.2),
   by
    rcases t with ⟨t₁, t₂, t₃⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t₁
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t₂
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t₃
    refine ⟨s, x, y, ?_⟩
    simp only [Function.Periodic.lift_coe, reinhardtParam_apply, Complex.exp_add,
      Complex.ofReal_exp]⟩

@[simp]
theorem reinhardtTorusMap_coe (γ : GeneratingCurve) (s x y : ℝ) :
    ((reinhardtTorusMap γ ((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)),
        (y : AddCircle (2 * Real.pi))) : reinhardtHypersurface γ) : ℂ × ℂ) =
      reinhardtParam γ s x y := by
  simp [reinhardtTorusMap, Complex.exp_add]

private lemma exp_I_mul_eq_iff {x₁ x₂ : ℝ} :
    Complex.exp (Complex.I * (x₁ : ℂ)) = Complex.exp (Complex.I * (x₂ : ℂ)) ↔
      (x₁ : AddCircle (2 * Real.pi)) = (x₂ : AddCircle (2 * Real.pi)) := by
  have h1 : Complex.exp (Complex.I * (x₁ : ℂ)) = (Circle.exp x₁ : ℂ) := by
    rw [Circle.coe_exp, mul_comm]
  have h2 : Complex.exp (Complex.I * (x₂ : ℂ)) = (Circle.exp x₂ : ℂ) := by
    rw [Circle.coe_exp, mul_comm]
  constructor
  · intro h
    have hcirc : Circle.exp x₁ = Circle.exp x₂ := Subtype.ext (h1.symm.trans (h.trans h2))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hcirc
    rw [eq_comm]
    refine QuotientAddGroup.eq.mpr ?_
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
    rw [zsmul_eq_mul]
    linarith
  · intro h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h.symm)
    rw [zsmul_eq_mul] at hk
    have hx : x₁ = x₂ + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [h1, h2]
    exact congrArg Subtype.val (Circle.exp_eq_exp.mpr ⟨k, hx⟩)

theorem reinhardtTorusMap_bijective (γ : GeneratingCurve) :
    Function.Bijective (reinhardtTorusMap γ) := by
  constructor
  · rintro ⟨t₁, t₂, t₃⟩ ⟨u₁, u₂, u₃⟩ ht
    obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective t₁
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective t₂
    obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective t₃
    obtain ⟨s₂, rfl⟩ := QuotientAddGroup.mk_surjective u₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective u₂
    obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk_surjective u₃
    have hval := congrArg Subtype.val ht
    simp only [reinhardtTorusMap_coe] at hval
    have hn1 := congrArg (fun p : ℂ × ℂ ↦ ‖p.1‖) hval
    have hn2 := congrArg (fun p : ℂ × ℂ ↦ ‖p.2‖) hval
    simp only [norm_reinhardtParam_fst, norm_reinhardtParam_snd, Real.exp_eq_exp] at hn1 hn2
    obtain ⟨s₁', hs₁', hs₁_eq⟩ := exists_mem_Ico_addCircle_eq γ.ell_pos s₁
    obtain ⟨s₂', hs₂', hs₂_eq⟩ := exists_mem_Ico_addCircle_eq γ.ell_pos s₂
    have hxi' : γ.xi s₁' = γ.xi s₂' := by
      rw [periodic_addCircle_eq γ.xi_periodic hs₁_eq,
        periodic_addCircle_eq γ.xi_periodic hs₂_eq, hn1]
    have heta' : γ.eta s₁' = γ.eta s₂' := by
      rw [periodic_addCircle_eq γ.eta_periodic hs₁_eq,
        periodic_addCircle_eq γ.eta_periodic hs₂_eq, hn2]
    have hs'_eq : s₁' = s₂' := γ.injOn hs₁' hs₂' (Prod.ext hxi' heta')
    have hs_eq : (s₁ : AddCircle γ.ell) = (s₂ : AddCircle γ.ell) := by
      rw [← hs₁_eq, ← hs₂_eq, hs'_eq]
    have hf1 := congrArg Prod.fst hval
    have hf2 := congrArg Prod.snd hval
    simp only [reinhardtParam_apply, Complex.exp_add, hn1, hn2] at hf1 hf2
    have hx_eq : (x₁ : AddCircle (2 * Real.pi)) = (x₂ : AddCircle (2 * Real.pi)) :=
      exp_I_mul_eq_iff.mp (mul_left_cancel₀ (Complex.exp_ne_zero _) hf1)
    have hy_eq : (y₁ : AddCircle (2 * Real.pi)) = (y₂ : AddCircle (2 * Real.pi)) :=
      exp_I_mul_eq_iff.mp (mul_left_cancel₀ (Complex.exp_ne_zero _) hf2)
    ext1
    · exact hs_eq
    · ext1
      · exact hx_eq
      · exact hy_eq
  · rintro ⟨p, s, x, y, rfl⟩
    refine ⟨((s : AddCircle γ.ell), (x : AddCircle (2 * Real.pi)),
        (y : AddCircle (2 * Real.pi))), Subtype.ext ?_⟩
    exact reinhardtTorusMap_coe γ s x y

/-- Canonical homeomorphism `(ℝ/ℓℤ) × (ℝ/2πℤ) × (ℝ/2πℤ) ≃ₜ reinhardtHypersurface γ`. -/
def reinhardtHypersurfaceHomeomorph (γ : GeneratingCurve) :
    (AddCircle γ.ell × AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) ≃ₜ
      reinhardtHypersurface γ := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcont_xi : Continuous (exp_xi_periodic γ).lift :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp γ.xi_continuous)).quotient_liftOn' _
  have hcont_eta : Continuous (exp_eta_periodic γ).lift :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp γ.eta_continuous)).quotient_liftOn' _
  have hcont_e : Continuous exp_I_periodic.lift :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).quotient_liftOn' _
  have hcont_val : Continuous (fun t ↦ (reinhardtTorusMap γ t : ℂ × ℂ)) :=
    ((hcont_xi.comp continuous_fst).mul (hcont_e.comp (continuous_fst.comp continuous_snd))).prodMk
      ((hcont_eta.comp continuous_fst).mul (hcont_e.comp (continuous_snd.comp continuous_snd)))
  have hcont : Continuous (reinhardtTorusMap γ) := hcont_val.subtype_mk _
  have hbij := reinhardtTorusMap_bijective γ
  exact (hcont.isClosedEmbedding hbij.1).isEmbedding.toHomeomorphOfSurjective hbij.2

/-- Freeness of the `𝕋²`-action on `reinhardtHypersurface γ`: `reinhardtToricAction x₁ y₁ p =
reinhardtToricAction x₂ y₂ p` implies `x₁ ≡ x₂ [mod 2π]` and `y₁ ≡ y₂ [mod 2π]`. -/
theorem reinhardtToricAction_eq_iff (γ : GeneratingCurve) {p : ℂ × ℂ}
    (hp : p ∈ reinhardtHypersurface γ) (x₁ y₁ x₂ y₂ : ℝ) :
    reinhardtToricAction x₁ y₁ p = reinhardtToricAction x₂ y₂ p ↔
      (x₁ : AddCircle (2 * Real.pi)) = (x₂ : AddCircle (2 * Real.pi)) ∧
      (y₁ : AddCircle (2 * Real.pi)) = (y₂ : AddCircle (2 * Real.pi)) := by
  have hne : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    obtain ⟨s, x, y, rfl⟩ := hp
    exact ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩
  simp only [reinhardtToricAction_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨exp_I_mul_eq_iff.mp (mul_right_cancel₀ hne.1 h1),
      exp_I_mul_eq_iff.mp (mul_right_cancel₀ hne.2 h2)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by rw [exp_I_mul_eq_iff.mpr hx], by rw [exp_I_mul_eq_iff.mpr hy]⟩

theorem reinhardtToricAction_free (γ : GeneratingCurve) {p : ℂ × ℂ}
    (hp : p ∈ reinhardtHypersurface γ) {x y : ℝ}
    (hfix : reinhardtToricAction x y p = p) :
    (x : AddCircle (2 * Real.pi)) = 0 ∧ (y : AddCircle (2 * Real.pi)) = 0 := by
  have hfix' : reinhardtToricAction x y p = reinhardtToricAction 0 0 p := by
    simpa [reinhardtToricAction_zero] using hfix
  simpa using (reinhardtToricAction_eq_iff γ hp x y 0 0).mp hfix'

/-- A Reinhardt subset `M ⊂ ℂ²` satisfies `M = M*` if and only if the induced `𝕋²`-action on `M`
is free. -/
theorem singularFreePart_eq_self_iff_free_action {M : Set (ℂ × ℂ)} :
    singularFreePart M = M ↔
      ∀ p ∈ M, ∀ x y : ℝ, reinhardtToricAction x y p = p →
        (x : AddCircle (2 * Real.pi)) = 0 ∧ (y : AddCircle (2 * Real.pi)) = 0 := by
  constructor
  · intro hM p hp x y hfix
    have hp' : p ∈ singularFreePart M := hM.symm ▸ hp
    have hnz : p.1 ≠ 0 ∧ p.2 ≠ 0 := mul_ne_zero_iff.mp hp'.2
    have h1 := congrArg Prod.fst hfix
    have h2 := congrArg Prod.snd hfix
    simp only [reinhardtToricAction_apply] at h1 h2
    have hx : Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (0 : ℂ)) := by
      simpa using mul_right_cancel₀ hnz.1 (h1.trans (one_mul p.1).symm)
    have hy : Complex.exp (Complex.I * (y : ℂ)) = Complex.exp (Complex.I * (0 : ℂ)) := by
      simpa using mul_right_cancel₀ hnz.2 (h2.trans (one_mul p.2).symm)
    exact ⟨by simpa using exp_I_mul_eq_iff.mp hx, by simpa using exp_I_mul_eq_iff.mp hy⟩
  · intro hfree
    ext p
    simp only [mem_singularFreePart_iff, and_iff_left_iff_imp]
    intro hp
    have hpi_ne : (Real.pi : AddCircle (2 * Real.pi)) ≠ 0 := by
      intro h0
      have hexp := exp_I_mul_eq_iff.mpr h0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hexp
      rw [mul_comm, Complex.exp_pi_mul_I] at hexp
      norm_num at hexp
    refine mul_ne_zero (fun hz ↦ hpi_ne ?_) (fun hw ↦ hpi_ne ?_)
    · refine (hfree p hp Real.pi 0 ?_).1
      ext <;> simp [reinhardtToricAction_apply, hz]
    · refine (hfree p hp 0 Real.pi ?_).2
      ext <;> simp [reinhardtToricAction_apply, hw]

/-- Every `reinhardtHypersurface γ` has a closed generating curve. -/
theorem hasClosedGeneratingCurve_reinhardtHypersurface (γ : GeneratingCurve) :
    HasClosedGeneratingCurve (reinhardtHypersurface γ) :=
  ⟨isReinhardtSet_reinhardtHypersurface γ, isCompact_reinhardtHypersurface γ,
    isConnected_reinhardtHypersurface γ, singularFreePart_reinhardtHypersurface γ⟩

/-- Negative benchmark: the Euclidean unit sphere in `ℂ²` is Reinhardt, compact, and connected,
yet does not satisfy `HasClosedGeneratingCurve` because `(1, 0)` lies outside the singular-free
locus `M*`. -/
theorem not_hasClosedGeneratingCurve_unitSphere :
    IsReinhardtSet {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} ∧
      ¬ HasClosedGeneratingCurve {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := by
  refine ⟨fun x y p hp ↦ ?_, fun h ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, reinhardtToricAction_apply, norm_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul] at hp ⊢
    exact hp
  · have hmem : ((1 : ℂ), (0 : ℂ)) ∈ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := by simp
    rw [← h.2.2.2] at hmem
    exact hmem.2 (by simp)

/-! ### Part 3: Circle generating curves and hypersurface characterization -/

namespace GeneratingCurve

/-- A generating curve is a circle if its curvature function `κ` is constant. -/
def IsCircle (γ : GeneratingCurve) : Prop :=
  ∃ c : ℝ, ∀ s, γ.kappa s = c

theorem isCircle_def (γ : GeneratingCurve) : γ.IsCircle ↔ ∃ c : ℝ, ∀ s, γ.kappa s = c :=
  Iff.rfl

private lemma deriv_inv_mul_sin {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    deriv (fun t : ℝ ↦ c⁻¹ * Real.sin (c * t)) s = Real.cos (c * s) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  have h := (hlin.sin.const_mul c⁻¹).deriv
  rw [h]
  field_simp [hc]

private lemma deriv_inv_mul_cos {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    deriv (fun t : ℝ ↦ c⁻¹ * Real.cos (c * t)) s = -Real.sin (c * s) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  have h := (hlin.cos.const_mul c⁻¹).deriv
  rw [h]
  field_simp [hc]

/-- Standard circle generating curve of constant curvature `c > 0`, radius `c⁻¹`, and length
`2π / c`. -/
def circleGeneratingCurve (c : ℝ) (hc : 0 < c) : GeneratingCurve where
  ell := 2 * Real.pi / c
  ell_pos := by exact div_pos Real.two_pi_pos hc
  xi := fun s ↦ c⁻¹ * Real.cos (c * s)
  eta := fun s ↦ c⁻¹ * Real.sin (c * s)
  xi_contDiff := by exact contDiff_const.mul (ContDiff.cos (contDiff_const.mul contDiff_id))
  eta_contDiff := by exact contDiff_const.mul (ContDiff.sin (contDiff_const.mul contDiff_id))
  xi_periodic := fun s ↦ by
    simp only [mul_add, mul_div_cancel₀ _ hc.ne', Real.cos_add_two_pi]
  eta_periodic := fun s ↦ by
    simp only [mul_add, mul_div_cancel₀ _ hc.ne', Real.sin_add_two_pi]
  kappa := fun _ ↦ c
  kappa_pos := by exact fun _ ↦ hc
  injOn := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [Prod.ext_iff, mul_eq_mul_left_iff, inv_eq_zero, hc.ne', or_false] at heq
    have hcirc : Circle.exp (c * s₁) = Circle.exp (c * s₂) := by
      apply Subtype.ext
      simp only [Circle.coe_exp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_sin, heq.1, heq.2]
    have hs₁' : c * s₁ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg hc.le hs₁.1, (lt_div_iff₀' hc).mp hs₁.2⟩
    have hs₂' : c * s₂ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg hc.le hs₂.1, (lt_div_iff₀' hc).mp hs₂.2⟩
    exact mul_left_cancel₀ hc.ne'
      (Circle.exp_injOn_Ico (by linarith : 2 * Real.pi - 0 ≤ 2 * Real.pi) hs₁' hs₂' hcirc)
  unitSpeed := fun s ↦ by
    rw [deriv_inv_mul_sin hc.ne' s, deriv_inv_mul_cos hc.ne' s, neg_sq]
    exact Real.cos_sq_add_sin_sq (c * s)
  frenet_p := fun s ↦ by
    have hd_eta : deriv (fun t : ℝ ↦ c⁻¹ * Real.sin (c * t)) = fun t ↦ Real.cos (c * t) :=
      funext (deriv_inv_mul_sin hc.ne')
    rw [hd_eta, deriv_inv_mul_cos hc.ne' s]
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    simpa [mul_comm] using hlin.cos.deriv
  frenet_q := fun s ↦ by
    have hd_xi : deriv (fun t : ℝ ↦ c⁻¹ * Real.cos (c * t)) = fun t ↦ -Real.sin (c * t) :=
      funext (deriv_inv_mul_cos hc.ne')
    rw [hd_xi, deriv_inv_mul_sin hc.ne' s]
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
      simpa using (hasDerivAt_id' s).const_mul c
    simpa [mul_comm] using hlin.sin.neg.deriv

theorem isCircle_circleGeneratingCurve (c : ℝ) (hc : 0 < c) :
    (circleGeneratingCurve c hc).IsCircle :=
  ⟨c, fun _ ↦ rfl⟩

/-- Non-degeneracy witness for `circleGeneratingCurve`: distinct points exist on the curve and its
Reinhardt hypersurface is nontrivial. -/
theorem circleGeneratingCurve_nondegenerate (c : ℝ) (hc : 0 < c) :
    (circleGeneratingCurve c hc).xi 0 ≠ (circleGeneratingCurve c hc).xi (Real.pi / c) ∧
      reinhardtParam (circleGeneratingCurve c hc) 0 0 0 ≠
        reinhardtParam (circleGeneratingCurve c hc) (Real.pi / c) 0 0 := by
  have hne : (circleGeneratingCurve c hc).xi 0 ≠ (circleGeneratingCurve c hc).xi (Real.pi / c) := by
    simp only [circleGeneratingCurve, mul_zero, Real.cos_zero, mul_div_cancel₀ _ hc.ne',
      Real.cos_pi, mul_one, mul_neg_one]
    intro heq
    have h2 : c⁻¹ = 0 := by linarith
    exact inv_ne_zero hc.ne' h2
  refine ⟨hne, fun h ↦ ?_⟩
  have h1 := congrArg (fun p : ℂ × ℂ ↦ ‖p.1‖) h
  rw [norm_reinhardtParam_fst, norm_reinhardtParam_fst, Real.exp_eq_exp] at h1
  exact hne h1

private lemma constant_curvature_center_params (γ : GeneratingCurve) (hcirc : γ.IsCircle) :
    ∃ x₀ y₀ c : ℝ, 0 < c ∧ c = 2 * Real.pi / γ.ell ∧ (∀ s, γ.kappa s = c) ∧
      (∀ s, γ.xi s - x₀ = c⁻¹ * γ.p s) ∧
      (∀ s, γ.eta s - y₀ = -c⁻¹ * γ.q s) ∧
      (∀ s, (γ.xi s - x₀) ^ 2 + (γ.eta s - y₀) ^ 2 = (γ.ell / (2 * Real.pi)) ^ 2) := by
  obtain ⟨c, hc⟩ := hcirc
  have hc_pos : 0 < c := by rw [← hc 0]; exact γ.kappa_pos 0
  have hint := γ.integral_kappa_eq_two_pi
  have hkappa_int : ∫ s in (0 : ℝ)..γ.ell, γ.kappa s = c * γ.ell := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ hc s), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  have hc_val : c = 2 * Real.pi / γ.ell := by
    rw [eq_div_iff γ.ell_pos.ne']
    linarith
  have hinv_eq : c⁻¹ = γ.ell / (2 * Real.pi) := by
    rw [hc_val, inv_div]
  let x₀ : ℝ := γ.xi 0 - c⁻¹ * γ.p 0
  let y₀ : ℝ := γ.eta 0 + c⁻¹ * γ.q 0
  have h1 : ∀ s, γ.xi s - c⁻¹ * γ.p s = x₀ := by
    have hd : Differentiable ℝ (fun s ↦ γ.xi s - c⁻¹ * γ.p s) :=
      γ.xi_differentiable.sub (γ.p_differentiable.const_mul c⁻¹)
    have hzero : ∀ s, deriv (fun t ↦ γ.xi t - c⁻¹ * γ.p t) s = 0 := fun s ↦ by
      have h := ((γ.xi_differentiable s).hasDerivAt.sub
        ((γ.p_differentiable s).hasDerivAt.const_mul c⁻¹)).deriv
      rw [← q_apply, γ.frenet_p_eq s, hc s, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne',
        one_mul, sub_self] at h
      exact h
    exact fun s ↦ is_const_of_deriv_eq_zero hd hzero s 0
  have h2 : ∀ s, γ.eta s + c⁻¹ * γ.q s = y₀ := by
    have hd : Differentiable ℝ (fun s ↦ γ.eta s + c⁻¹ * γ.q s) :=
      γ.eta_differentiable.add (γ.q_differentiable.const_mul c⁻¹)
    have hzero : ∀ s, deriv (fun t ↦ γ.eta t + c⁻¹ * γ.q t) s = 0 := fun s ↦ by
      have h := ((γ.eta_differentiable s).hasDerivAt.add
        ((γ.q_differentiable s).hasDerivAt.const_mul c⁻¹)).deriv
      rw [← p_apply, γ.frenet_q_eq s, hc s] at h
      calc
        deriv (fun t ↦ γ.eta t + c⁻¹ * γ.q t) s
          = γ.p s + c⁻¹ * (-c * γ.p s) := h
        _ = 0 := by field_simp [hc_pos.ne']; ring
    exact fun s ↦ is_const_of_deriv_eq_zero hd hzero s 0
  refine ⟨x₀, y₀, c, hc_pos, hc_val, hc, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · linarith [h1 s]
  · linarith [h2 s]
  · have hx : γ.xi s - x₀ = c⁻¹ * γ.p s := by linarith [h1 s]
    have hy : γ.eta s - y₀ = -c⁻¹ * γ.q s := by linarith [h2 s]
    rw [hx, hy, ← hinv_eq]
    calc
      (c⁻¹ * γ.p s) ^ 2 + (-c⁻¹ * γ.q s) ^ 2
        = c⁻¹ ^ 2 * (γ.p s ^ 2 + γ.q s ^ 2) := by ring
      _ = c⁻¹ ^ 2 := by rw [γ.unitSpeed_pq s, mul_one]

/-- A generating curve has constant curvature if and only if its trace lies on a circle in `ℝ²`,
necessarily of radius `ℓ / (2π)`. -/
theorem isCircle_iff_exists_circle_params (γ : GeneratingCurve) :
    γ.IsCircle ↔
      ∃ x₀ y₀ r : ℝ, 0 < r ∧ ∀ s, (γ.xi s - x₀) ^ 2 + (γ.eta s - y₀) ^ 2 = r ^ 2 := by
  constructor
  · intro hcirc
    obtain ⟨x₀, y₀, _, _, _, _, _, _, hrad⟩ := constant_curvature_center_params γ hcirc
    exact ⟨x₀, y₀, γ.ell / (2 * Real.pi), div_pos γ.ell_pos Real.two_pi_pos, hrad⟩
  · rintro ⟨x₀, y₀, r, hr, hcirc⟩
    refine ⟨r⁻¹, fun s ↦ ?_⟩
    have hdiff1 : ∀ t, (γ.xi t - x₀) * γ.q t + (γ.eta t - y₀) * γ.p t = 0 := fun t ↦ by
      have hx := ((γ.xi_differentiable t).hasDerivAt.sub_const x₀).pow 2
      have hy := ((γ.eta_differentiable t).hasDerivAt.sub_const y₀).pow 2
      have h1 : HasDerivAt (fun u ↦ (γ.xi u - x₀) ^ 2 + (γ.eta u - y₀) ^ 2)
          (2 * (γ.xi t - x₀) * γ.q t + 2 * (γ.eta t - y₀) * γ.p t) t := by
        convert hx.add hy using 1
        ring
      have hconst : (fun u ↦ (γ.xi u - x₀) ^ 2 + (γ.eta u - y₀) ^ 2) = fun _ ↦ r ^ 2 :=
        funext hcirc
      rw [hconst] at h1
      have h0 : 2 * (γ.xi t - x₀) * γ.q t + 2 * (γ.eta t - y₀) * γ.p t = 0 :=
        h1.unique (hasDerivAt_const t (r ^ 2))
      linarith
    have hdiff2 : γ.kappa s * ((γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s) = 1 := by
      have hx : HasDerivAt (fun u ↦ (γ.xi u - x₀) * γ.q u)
          (γ.q s * γ.q s + (γ.xi s - x₀) * deriv γ.q s) s :=
        ((γ.xi_differentiable s).hasDerivAt.sub_const x₀).mul (γ.q_differentiable s).hasDerivAt
      have hy : HasDerivAt (fun u ↦ (γ.eta u - y₀) * γ.p u)
          (γ.p s * γ.p s + (γ.eta s - y₀) * deriv γ.p s) s :=
        ((γ.eta_differentiable s).hasDerivAt.sub_const y₀).mul (γ.p_differentiable s).hasDerivAt
      have hsum : HasDerivAt (fun u ↦ (γ.xi u - x₀) * γ.q u + (γ.eta u - y₀) * γ.p u)
          ((γ.q s * γ.q s + (γ.xi s - x₀) * deriv γ.q s) +
            (γ.p s * γ.p s + (γ.eta s - y₀) * deriv γ.p s)) s :=
        hx.add hy
      have hconst : (fun u ↦ (γ.xi u - x₀) * γ.q u + (γ.eta u - y₀) * γ.p u) = fun _ ↦ 0 :=
        funext hdiff1
      rw [hconst] at hsum
      have h0 := hsum.unique (hasDerivAt_const s (0 : ℝ))
      rw [γ.frenet_q_eq s, γ.frenet_p_eq s] at h0
      have hus := γ.unitSpeed_pq s
      linarith
    have hlag : ((γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s) ^ 2 = r ^ 2 := by
      have hid : ((γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s) ^ 2 +
          ((γ.xi s - x₀) * γ.q s + (γ.eta s - y₀) * γ.p s) ^ 2 =
          ((γ.xi s - x₀) ^ 2 + (γ.eta s - y₀) ^ 2) * (γ.p s ^ 2 + γ.q s ^ 2) := by ring
      rw [hdiff1 s, zero_pow two_ne_zero, add_zero, hcirc s, γ.unitSpeed_pq s, mul_one] at hid
      exact hid
    have hpos_val : 0 < (γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s := by
      by_contra hle
      push Not at hle
      have hnonpos : γ.kappa s * ((γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (γ.kappa_pos s).le hle
      linarith
    have hval : (γ.xi s - x₀) * γ.p s - (γ.eta s - y₀) * γ.q s = r :=
      (sq_eq_sq₀ hpos_val.le hr.le).mp hlag
    rw [hval] at hdiff2
    exact eq_inv_of_mul_eq_one_left (by linarith)

end GeneratingCurve

/-- Characterization of circular generating curves via the logarithmic equation of `M`:
`γ.IsCircle` holds if and only if there exist `a, b > 0` such that `reinhardtHypersurface γ`
equals `{p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (log (a ‖p.1‖))² + (log (b ‖p.2‖))² = ℓ² / (4π²)}`. -/
theorem reinhardtHypersurface_circle_iff (γ : GeneratingCurve) :
    γ.IsCircle ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        reinhardtHypersurface γ = {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
          (Real.log (a * ‖p.1‖)) ^ 2 + (Real.log (b * ‖p.2‖)) ^ 2 =
            γ.ell ^ 2 / (4 * Real.pi ^ 2)} := by
  constructor
  · intro hcirc
    obtain ⟨x₀, y₀, c, hc_pos, hc_val, _, hx_eq, hy_eq, hrad⟩ :=
      GeneratingCurve.constant_curvature_center_params γ hcirc
    refine ⟨Real.exp (-x₀), Real.exp (-y₀), Real.exp_pos _, Real.exp_pos _, ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq]
    have hr_sq : (γ.ell / (2 * Real.pi)) ^ 2 = γ.ell ^ 2 / (4 * Real.pi ^ 2) := by ring
    constructor
    · intro hp
      obtain ⟨hp1, hp2, s, h1, h2⟩ := mem_reinhardtHypersurface_iff_log.mp hp
      refine ⟨hp1, hp2, ?_⟩
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp1), Real.log_exp, h1,
        Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp2), Real.log_exp, h2]
      simpa [sub_eq_add_neg, add_comm, hr_sq] using hrad s
    · rintro ⟨hp1, hp2, heq⟩
      rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp1), Real.log_exp,
        Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hp2), Real.log_exp] at heq
      let u : ℝ := Real.log ‖p.1‖ - x₀
      let v : ℝ := Real.log ‖p.2‖ - y₀
      let ζ : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
      have huv_sq : u ^ 2 + v ^ 2 = c⁻¹ ^ 2 := by
        have hinv : c⁻¹ = γ.ell / (2 * Real.pi) := by rw [hc_val, inv_div]
        rw [hinv, hr_sq]
        simpa [u, v, sub_eq_add_neg, add_comm] using heq
      have hζ_norm : ‖ζ‖ = c⁻¹ := by
        have hns : ‖ζ‖ ^ 2 = u ^ 2 + v ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [ζ, sq]
        rw [huv_sq] at hns
        exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)).mp hns
      let w : ℝ → ℂ := fun s ↦ ((γ.xi s - x₀ : ℝ) : ℂ) + Complex.I * ((γ.eta s - y₀ : ℝ) : ℂ)
      have hw_ode : ∀ s, HasDerivAt w (Complex.I * (c : ℂ) * w s) s := fun s ↦ by
        have h1 : HasDerivAt (fun t ↦ ((γ.xi t - x₀ : ℝ) : ℂ)) (γ.q s : ℂ) s :=
          ((γ.xi_differentiable s).hasDerivAt.sub_const x₀).ofReal_comp
        have h2 : HasDerivAt (fun t ↦ ((γ.eta t - y₀ : ℝ) : ℂ)) (γ.p s : ℂ) s :=
          ((γ.eta_differentiable s).hasDerivAt.sub_const y₀).ofReal_comp
        have hsum := h1.add (h2.const_mul Complex.I)
        refine hsum.congr_deriv ?_
        dsimp only [w]
        rw [hx_eq s, hy_eq s]
        push_cast
        have hcinv : (c : ℂ) * (c⁻¹ : ℂ) = 1 := by
          norm_cast; exact mul_inv_cancel₀ hc_pos.ne'
        calc
          (γ.q s : ℂ) + Complex.I * (γ.p s : ℂ)
            = -(Complex.I * Complex.I) * ((c : ℂ) * (c⁻¹ : ℂ)) * (γ.q s : ℂ) +
                Complex.I * ((c : ℂ) * (c⁻¹ : ℂ)) * (γ.p s : ℂ) := by
              rw [hcinv, Complex.I_mul_I]; ring
          _ = Complex.I * (c : ℂ) * ((c⁻¹ : ℂ) * (γ.p s : ℂ) +
                Complex.I * (-(c⁻¹ : ℂ) * (γ.q s : ℂ))) := by ring
      have hw_exp : ∀ s : ℝ, w s = Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)) * w 0 := fun s ↦ by
        let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)) * w t
        have hg_deriv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (c : ℂ) * (r : ℂ))
              (-Complex.I * (c : ℂ)) t := by
            simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I * (c : ℂ))
          have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (r : ℂ)))
              (Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)) * (-Complex.I * (c : ℂ))) t :=
            hlin.cexp
          exact (hexp.mul (hw_ode t)).congr_deriv (by ring)
        have hg_const : g s = g 0 := is_const_of_deriv_eq_zero
          (fun t ↦ (hg_deriv t).differentiableAt) (fun t ↦ (hg_deriv t).deriv) s 0
        have hga : g 0 = w 0 := by simp [g]
        rw [hga] at hg_const
        have hmul := congrArg (Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)) * ·) hg_const
        simp only [g, ← mul_assoc, ← Complex.exp_add] at hmul
        have hzero : Complex.I * (c : ℂ) * (s : ℂ) + -Complex.I * (c : ℂ) * (s : ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero, one_mul] at hmul
        exact hmul
      have hw0_norm : ‖w 0‖ = c⁻¹ := by
        have hns : ‖w 0‖ ^ 2 = (γ.xi 0 - x₀) ^ 2 + (γ.eta 0 - y₀) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
        rw [hx_eq 0, hy_eq 0] at hns
        have hpq : (c⁻¹ * γ.p 0) ^ 2 + (-c⁻¹ * γ.q 0) ^ 2 = c⁻¹ ^ 2 := by
          calc
            (c⁻¹ * γ.p 0) ^ 2 + (-c⁻¹ * γ.q 0) ^ 2
              = c⁻¹ ^ 2 * (γ.p 0 ^ 2 + γ.q 0 ^ 2) := by ring
            _ = c⁻¹ ^ 2 := by rw [γ.unitSpeed_pq 0, mul_one]
        rw [hpq] at hns
        exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)).mp hns
      let s : ℝ := c⁻¹ * (Complex.arg ζ - Complex.arg (w 0))
      have hws : w s = ζ := by
        have harg_w0 :
            w 0 = ((c⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg (w 0) : ℂ)) := by
          have h := Complex.norm_mul_exp_arg_mul_I (w 0)
          rw [hw0_norm, mul_comm (Complex.arg (w 0) : ℂ)] at h
          exact h.symm
        have harg_ζ :
            ζ = ((c⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) := by
          have h := Complex.norm_mul_exp_arg_mul_I ζ
          rw [hζ_norm, mul_comm (Complex.arg ζ : ℂ)] at h
          exact h.symm
        rw [hw_exp s, harg_w0, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        have hcs : Complex.I * (c : ℂ) * (s : ℂ) + Complex.I * (Complex.arg (w 0) : ℂ) =
            Complex.I * (Complex.arg ζ : ℂ) := by
          have hc_eq : (c : ℂ) * (s : ℂ) = (Complex.arg ζ - Complex.arg (w 0) : ℝ) := by
            norm_cast
            dsimp only [s]
            rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
          calc
            Complex.I * (c : ℂ) * (s : ℂ) + Complex.I * (Complex.arg (w 0) : ℂ)
              = Complex.I * ((c : ℂ) * (s : ℂ) + (Complex.arg (w 0) : ℂ)) := by ring
            _ = Complex.I * (Complex.arg ζ : ℂ) := by
                rw [hc_eq]; push_cast; ring
        rw [hcs, ← harg_ζ]
      have hre := congrArg Complex.re hws
      have him := congrArg Complex.im hws
      simp only [w, ζ, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero] at hre him
      refine mem_reinhardtHypersurface_iff_log.mpr ⟨hp1, hp2, s, ?_, ?_⟩
      · change γ.xi s - x₀ = Real.log ‖p.1‖ - x₀ at hre; linarith
      · change γ.eta s - y₀ = Real.log ‖p.2‖ - y₀ at him; linarith
  · rintro ⟨a, b, ha, hb, heq⟩
    refine (GeneratingCurve.isCircle_iff_exists_circle_params γ).mpr ?_
    refine ⟨-Real.log a, -Real.log b, γ.ell / (2 * Real.pi),
      div_pos γ.ell_pos Real.two_pi_pos, fun s ↦ ?_⟩
    have hmem : reinhardtParam γ s 0 0 ∈ reinhardtHypersurface γ := reinhardtParam_mem γ s 0 0
    rw [heq] at hmem
    rcases hmem with ⟨hp1, hp2, hs⟩
    rw [norm_reinhardtParam_fst, norm_reinhardtParam_snd,
      Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at hs
    have hr_sq : (γ.ell / (2 * Real.pi)) ^ 2 = γ.ell ^ 2 / (4 * Real.pi ^ 2) := by ring
    rw [hr_sq]
    simpa [sub_neg_eq_add, add_comm] using hs

/-! ### Part 4: Normalized pseudohermitian structure, volume, and Webster scalar curvature -/

/-- Pair `(η'(s), ξ'(s))` encoding the normalized contact 1-form `θ = η' dx - ξ' dy`. -/
def normalizedTheta (γ : GeneratingCurve) (s : ℝ) : ℝ × ℝ :=
  (γ.p s, γ.q s)

@[simp]
theorem normalizedTheta_apply (γ : GeneratingCurve) (s : ℝ) :
    normalizedTheta γ s = (γ.p s, γ.q s) := rfl

/-- Normalized contact 1-form `θ = η'(s) dx - ξ'(s) dy` on tangent vectors `(ds, dx, dy) : ℝ³`. -/
def thetaForm (γ : GeneratingCurve) (s : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := γ.p s * v.2.1 - γ.q s * v.2.2
  map_add' u v := by simp; ring
  map_smul' r v := by simp; ring

@[simp]
theorem thetaForm_apply (γ : GeneratingCurve) (s : ℝ) (ds dx dy : ℝ) :
    thetaForm γ s (ds, dx, dy) = γ.p s * dx - γ.q s * dy := rfl

/-- Complexification map `ℝ³ → ℂ³` on tangent vectors `(ds, dx, dy)`. -/
def complexifyVec (v : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ :=
  ((v.1 : ℂ), (v.2.1 : ℂ), (v.2.2 : ℂ))

@[simp]
theorem complexifyVec_apply (ds dx dy : ℝ) :
    complexifyVec (ds, dx, dy) = ((ds : ℂ), (dx : ℂ), (dy : ℂ)) := rfl

/-- `ℂ`-linear extension of the normalized contact 1-form `θ = η'(s) dx - ξ'(s) dy` to `ℂ³`. -/
def thetaFormℂ (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun v := (γ.p s : ℂ) * v.2.1 - (γ.q s : ℂ) * v.2.2
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

@[simp]
theorem thetaFormℂ_apply (γ : GeneratingCurve) (s : ℝ) (ds dx dy : ℂ) :
    thetaFormℂ γ s (ds, dx, dy) = (γ.p s : ℂ) * dx - (γ.q s : ℂ) * dy := rfl

@[simp]
theorem thetaFormℂ_complexifyVec (γ : GeneratingCurve) (s : ℝ) (v : ℝ × ℝ × ℝ) :
    thetaFormℂ γ s (complexifyVec v) = (thetaForm γ s v : ℂ) := by
  rcases v with ⟨ds, dx, dy⟩
  simp [thetaForm, thetaFormℂ, complexifyVec]

/-- Reeb vector field `T = η'(s) ∂_x - ξ'(s) ∂_y` in coordinates `(s, x, y)`. -/
def reebVec (γ : GeneratingCurve) (s : ℝ) : ℝ × ℝ × ℝ :=
  (0, γ.p s, -γ.q s)

@[simp]
theorem reebVec_apply (γ : GeneratingCurve) (s : ℝ) :
    reebVec γ s = (0, γ.p s, -γ.q s) := rfl

/-- Normalized CR frame vector `Z₁ = (2κ)^{-1/2} (∂_s - i ξ' ∂_x - i η' ∂_y)`. -/
def Z1Vec (γ : GeneratingCurve) (s : ℝ) : ℂ × ℂ × ℂ :=
  ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) •
    ((1 : ℂ), -Complex.I * (γ.q s : ℂ), -Complex.I * (γ.p s : ℂ))

@[simp]
theorem Z1Vec_apply (γ : GeneratingCurve) (s : ℝ) :
    Z1Vec γ s = ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) •
      ((1 : ℂ), -Complex.I * (γ.q s : ℂ), -Complex.I * (γ.p s : ℂ)) := rfl

/-- Conjugate CR frame vector `Z₁̄ = (2κ)^{-1/2} (∂_s + i ξ' ∂_x + i η' ∂_y)`. -/
def Z1BarVec (γ : GeneratingCurve) (s : ℝ) : ℂ × ℂ × ℂ :=
  ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) •
    ((1 : ℂ), Complex.I * (γ.q s : ℂ), Complex.I * (γ.p s : ℂ))

@[simp]
theorem Z1BarVec_apply (γ : GeneratingCurve) (s : ℝ) :
    Z1BarVec γ s = ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) •
      ((1 : ℂ), Complex.I * (γ.q s : ℂ), Complex.I * (γ.p s : ℂ)) := rfl

/-- Dual CR coframe 1-form `θ¹ = √(κ/2) (ds + i ξ' dx + i η' dy)` on `ℂ³`. -/
def theta1Form (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun v := ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
    (v.1 + Complex.I * (γ.q s : ℂ) * v.2.1 + Complex.I * (γ.p s : ℂ) * v.2.2)
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

@[simp]
theorem theta1Form_apply (γ : GeneratingCurve) (s : ℝ) (ds dx dy : ℂ) :
    theta1Form γ s (ds, dx, dy) = ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
      (ds + Complex.I * (γ.q s : ℂ) * dx + Complex.I * (γ.p s : ℂ) * dy) := rfl

/-- Exterior derivative `dθ = κ(s) (q(s) ds ∧ dx + p(s) ds ∧ dy)` as an alternating 2-form
on `ℂ³`. -/
def dthetaForm (γ : GeneratingCurve) (s : ℝ) : (ℂ × ℂ × ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ where
  toFun v := (γ.kappa s : ℂ) *
    ((γ.q s : ℂ) * ((v 0).1 * (v 1).2.1 - (v 1).1 * (v 0).2.1) +
     (γ.p s : ℂ) * ((v 0).1 * (v 1).2.2 - (v 1).1 * (v 0).2.2))
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp <;> ring
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp]
theorem dthetaForm_apply (γ : GeneratingCurve) (s : ℝ) (u v : ℂ × ℂ × ℂ) :
    dthetaForm γ s ![u, v] = (γ.kappa s : ℂ) *
      ((γ.q s : ℂ) * (u.1 * v.2.1 - v.1 * u.2.1) +
       (γ.p s : ℂ) * (u.1 * v.2.2 - v.1 * u.2.2)) := rfl

/-- Cartan compatibility between `thetaForm` and `dthetaForm` on constant vector fields `u, v`. -/
theorem deriv_thetaForm_sub (γ : GeneratingCurve) (s : ℝ) (u v : ℝ × ℝ × ℝ) :
    ((u.1 : ℂ) * ((deriv (fun t ↦ thetaForm γ t v) s : ℝ) : ℂ) -
        (v.1 : ℂ) * ((deriv (fun t ↦ thetaForm γ t u) s : ℝ) : ℂ)) =
      dthetaForm γ s ![complexifyVec u, complexifyVec v] := by
  have hd : ∀ w : ℝ × ℝ × ℝ, deriv (fun t ↦ thetaForm γ t w) s =
      γ.kappa s * (γ.q s * w.2.1 + γ.p s * w.2.2) := fun w ↦ by
    have h : HasDerivAt (fun t ↦ γ.p t * w.2.1 - γ.q t * w.2.2)
        (deriv γ.p s * w.2.1 - deriv γ.q s * w.2.2) s :=
      ((γ.p_differentiable s).hasDerivAt.mul_const w.2.1).sub
        ((γ.q_differentiable s).hasDerivAt.mul_const w.2.2)
    have hd_eq : deriv (fun t ↦ thetaForm γ t w) s =
        deriv γ.p s * w.2.1 - deriv γ.q s * w.2.2 := h.deriv
    rw [hd_eq, γ.frenet_p_eq s, γ.frenet_q_eq s]
    ring
  rw [hd v, hd u, dthetaForm_apply]
  simp only [complexifyVec]
  push_cast
  ring

theorem thetaForm_reeb (γ : GeneratingCurve) (s : ℝ) :
    thetaForm γ s (reebVec γ s) = 1 := by
  simp only [thetaForm, reebVec, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    γ.p s * γ.p s - γ.q s * -γ.q s = γ.p s ^ 2 + γ.q s ^ 2 := by ring
    _ = 1 := γ.unitSpeed_pq s

theorem thetaForm_Z1 (γ : GeneratingCurve) (s : ℝ) :
    thetaFormℂ γ s (Z1Vec γ s) = 0 := by
  simp only [thetaFormℂ, Z1Vec, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem thetaForm_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    thetaFormℂ γ s (Z1BarVec γ s) = 0 := by
  simp only [thetaFormℂ, Z1BarVec, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

private lemma sqrt_half_kappa_mul_inv (γ : GeneratingCurve) (s : ℝ) :
    Real.sqrt (γ.kappa s / 2) * Real.sqrt (2 * γ.kappa s)⁻¹ = 1 / 2 := by
  have hk := γ.kappa_pos s
  rw [← Real.sqrt_mul (by positivity)]
  have heq : γ.kappa s / 2 * (2 * γ.kappa s)⁻¹ = (1 / 2) ^ 2 := by
    field_simp [hk.ne']
  rw [heq, Real.sqrt_sq (by norm_num)]

theorem theta1Form_Z1 (γ : GeneratingCurve) (s : ℝ) :
    theta1Form γ s (Z1Vec γ s) = 1 := by
  simp only [theta1Form, Z1Vec, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hsqrt : ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
      ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, sqrt_half_kappa_mul_inv γ s]
    norm_num
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by
    norm_cast
    exact γ.unitSpeed_pq s
  calc
    ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
        (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 +
          Complex.I * (γ.q s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
            (-Complex.I * (γ.q s : ℂ))) +
          Complex.I * (γ.p s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
            (-Complex.I * (γ.p s : ℂ))))
      = ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * Complex.I * ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2)) := by ring
    _ = (1 / 2 : ℂ) * (1 - (-1) * 1) := by rw [hsqrt, Complex.I_mul_I, hpq]
    _ = 1 := by norm_num

theorem theta1Form_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    theta1Form γ s (Z1BarVec γ s) = 0 := by
  simp only [theta1Form, Z1BarVec, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by
    norm_cast
    exact γ.unitSpeed_pq s
  calc
    ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) *
        (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 +
          Complex.I * (γ.q s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
            (Complex.I * (γ.q s : ℂ))) +
          Complex.I * (γ.p s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
            (Complex.I * (γ.p s : ℂ))))
      = ((Real.sqrt (γ.kappa s / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) *
          (1 + Complex.I * Complex.I * ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2)) := by ring
    _ = 0 := by rw [Complex.I_mul_I, hpq]; ring

theorem theta1Form_reeb (γ : GeneratingCurve) (s : ℝ) :
    theta1Form γ s (complexifyVec (reebVec γ s)) = 0 := by
  simp only [theta1Form, complexifyVec, reebVec, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.ofReal_zero, Complex.ofReal_neg, zero_add]
  ring

theorem dtheta_reeb_Z1 (γ : GeneratingCurve) (s : ℝ) :
    dthetaForm γ s ![complexifyVec (reebVec γ s), Z1Vec γ s] = 0 := by
  simp only [dthetaForm_apply, complexifyVec, reebVec, Z1Vec, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, zero_sub]
  ring

theorem neg_I_mul_dtheta_Z1_Z1Bar (γ : GeneratingCurve) (s : ℝ) :
    -Complex.I * dthetaForm γ s ![Z1Vec γ s, Z1BarVec γ s] = 1 := by
  simp only [dthetaForm_apply, Z1Vec, Z1BarVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hsq : Real.sqrt (2 * γ.kappa s)⁻¹ * Real.sqrt (2 * γ.kappa s)⁻¹ = (2 * γ.kappa s)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (by linarith [γ.kappa_pos s]))
  have hsqC : ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) ^ 2 = (2 * (γ.kappa s : ℂ))⁻¹ := by
    rw [sq]
    norm_cast
  have hpq : ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) = 1 := by
    norm_cast
    exact γ.unitSpeed_pq s
  have hk_ne : (γ.kappa s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s)
  calc
    -Complex.I * ((γ.kappa s : ℂ) *
        ((γ.q s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 *
            (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * (Complex.I * (γ.q s : ℂ))) -
          ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 *
            (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * (-Complex.I * (γ.q s : ℂ)))) +
         (γ.p s : ℂ) * (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 *
            (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * (Complex.I * (γ.p s : ℂ))) -
          ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * 1 *
            (((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) * (-Complex.I * (γ.p s : ℂ))))))
      = (-Complex.I * Complex.I) * (2 * (γ.kappa s : ℂ) *
          ((Real.sqrt (2 * γ.kappa s)⁻¹ : ℝ) : ℂ) ^ 2) *
          ((γ.p s : ℂ) ^ 2 + (γ.q s : ℂ) ^ 2) := by ring
    _ = (1 : ℂ) * (2 * (γ.kappa s : ℂ) * (2 * (γ.kappa s : ℂ))⁻¹) * 1 := by
        rw [hsqC, hpq]
        have hII : -Complex.I * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [hII]
    _ = 1 := by
        rw [one_mul, mul_one, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hk_ne)]

/-- Webster scalar curvature `R(s) = (κ(s) - (log κ)''(s) / κ(s)) / 2` of the normalized
pseudohermitian structure. -/
def websterScalarCurvature (γ : GeneratingCurve) (s : ℝ) : ℝ :=
  (γ.kappa s - deriv (deriv (fun t ↦ Real.log (γ.kappa t))) s / γ.kappa s) / 2

theorem websterScalarCurvature_def (γ : GeneratingCurve) (s : ℝ) :
    websterScalarCurvature γ s =
      (γ.kappa s - deriv (deriv (fun t ↦ Real.log (γ.kappa t))) s / γ.kappa s) / 2 := rfl

/-- Volume `4π² ∫₀^ℓ κ(s) ds = 8π³` of the closed Reinhardt hypersurface `M`. -/
theorem volume_reinhardtHypersurface (γ : GeneratingCurve) :
    4 * Real.pi ^ 2 * (∫ s in (0 : ℝ)..γ.ell, γ.kappa s) = 8 * Real.pi ^ 3 := by
  rw [γ.integral_kappa_eq_two_pi]
  ring

/-- Integrated Webster scalar curvature `4π² ∫₀^ℓ R(s) κ(s) ds = 2π² ∫₀^ℓ κ(s)² ds`. -/
theorem integral_websterScalarCurvature (γ : GeneratingCurve) :
    4 * Real.pi ^ 2 * (∫ s in (0 : ℝ)..γ.ell, websterScalarCurvature γ s * γ.kappa s) =
      2 * Real.pi ^ 2 * (∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) := by
  let L : ℝ → ℝ := fun t ↦ Real.log (γ.kappa t)
  have hL_cd : ContDiff ℝ ∞ L := γ.kappa_contDiff.log γ.kappa_ne_zero
  have hdL_cd : ContDiff ℝ ∞ (deriv L) := hL_cd.deriv' (n := ∞)
  have hdL_diff : Differentiable ℝ (deriv L) := hdL_cd.differentiable (by simp)
  have hddL_cont : Continuous (deriv (deriv L)) := hdL_cd.continuous_deriv (by simp)
  have hL_per : Function.Periodic L γ.ell := fun s ↦ by
    dsimp only [L]; rw [γ.kappa_periodic s]
  have hdL_per : Function.Periodic (deriv L) γ.ell :=
    periodic_deriv_real (hL_cd.differentiable (by simp)) hL_per
  have hftc : ∫ s in (0 : ℝ)..γ.ell, deriv (deriv L) s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hdL_diff s).hasDerivAt) (hddL_cont.intervalIntegrable 0 γ.ell)]
    have h0 := hdL_per 0
    rw [zero_add] at h0
    linarith
  have hpt : (fun s ↦ websterScalarCurvature γ s * γ.kappa s) =
      fun s ↦ (γ.kappa s) ^ 2 / 2 - deriv (deriv L) s / 2 := funext fun s ↦ by
    have hk := γ.kappa_ne_zero s
    dsimp only [websterScalarCurvature, L]
    field_simp [hk]
  have hint1 : IntervalIntegrable (fun s ↦ (γ.kappa s) ^ 2 / 2) volume 0 γ.ell :=
    ((γ.kappa_continuous.pow 2).div_const 2).intervalIntegrable 0 γ.ell
  have hint2 : IntervalIntegrable (fun s ↦ deriv (deriv L) s / 2) volume 0 γ.ell :=
    (hddL_cont.div_const 2).intervalIntegrable 0 γ.ell
  have hint_sub : ∫ s in (0 : ℝ)..γ.ell, websterScalarCurvature γ s * γ.kappa s =
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) := by
    rw [hpt, intervalIntegral.integral_sub hint1 hint2]
    have ha : (∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2 / 2) =
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..γ.ell, (γ.kappa s) ^ 2) := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      rw [intervalIntegral.integral_const_mul]
      norm_num
    have hb : (∫ s in (0 : ℝ)..γ.ell, deriv (deriv L) s / 2) = 0 := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      rw [intervalIntegral.integral_const_mul, hftc, mul_zero]
    rw [ha, hb, sub_zero]
  rw [hint_sub]
  ring

end Papers.arxiv_2110_06704

end
