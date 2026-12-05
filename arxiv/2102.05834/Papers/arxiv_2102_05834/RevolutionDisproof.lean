module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05834.GeneralPDE

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Minimal Surfaces of Revolution and Refutation of Theorem 1.1

Formalizes the surface-of-revolution immersion in three-dimensional Kropina Minkowski space,
the six Section 3 jet-contraction identities, the exact minimal-surface revolution ODE
`3 f (1 + 2 f'²) f'' + (2 f'² - 1)(1 + f'²) = 0`, the Shen minimality of both positive- and
negative-slope circular cones `f(t) = ±t / √2 + c`, and the refutation of the source paper's
literal Theorem 1.1 (showing that the paper's claimed non-conical generating curve is never
Shen minimal and that the negative-slope minimal cone is omitted), together with a non-vacuity
witness inhabiting all standing hypotheses.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2102_05834

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Private Calculus and Coordinate Helpers -/

section Helpers

private lemma contDiff_coord2 {n : WithTop ℕ∞} (k : Fin 2) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

private lemma euclideanSpace_single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma partialDeriv_congr_of_eventuallyEq {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (heq : g₁ =ᶠ[𝓝 x] g₂) (ε : Fin n) :
    partialDeriv g₁ x ε = partialDeriv g₂ x ε := by
  rw [partialDeriv_apply, partialDeriv_apply, heq.fderiv_eq]

private lemma partialDeriv_eq_deriv_line {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (ε : Fin n) :
    partialDeriv f x ε =
      deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single ε (1 : ℝ))) 0 := by
  rw [partialDeriv_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single ε (1 : ℝ))
      (EuclideanSpace.single ε (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single ε (1 : ℝ))).const_add x
  have h0 : x + (0 : ℝ) • EuclideanSpace.single ε (1 : ℝ) = x := by simp
  have hhf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single ε (1 : ℝ)) := by
    simpa [h0] using hf.hasFDerivAt
  exact (hhf.comp_hasDerivAt 0 hline).deriv.symm

private lemma partialDeriv_mul_coords {g h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (x 0)) (hh : DifferentiableAt ℝ h (x 1)) (ε : Fin 2) :
    partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0) * h (y 1)) x ε =
      if ε = 0 then deriv g (x 0) * h (x 1) else g (x 0) * deriv h (x 1) := by
  have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0) * h (y 1)) x :=
    (hg.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).fun_mul
      (hh.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
  rw [partialDeriv_eq_deriv_line hd]
  fin_cases ε
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte,
      one_ne_zero]
    have hg0 : HasDerivAt (fun t : ℝ ↦ g (x 0 + t)) (deriv g (x 0)) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 0)
      have hg' : HasDerivAt g (deriv g (x 0)) (x 0 + 0) := by
        simpa only [add_zero] using hg.hasDerivAt
      simpa only [Function.comp_def, mul_one] using hg'.comp (0 : ℝ) hadd
    exact (hg0.mul_const (h (x 1))).deriv
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte,
      zero_ne_one, one_ne_zero]
    have hh0 : HasDerivAt (fun t : ℝ ↦ h (x 1 + t)) (deriv h (x 1)) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
      have hh' : HasDerivAt h (deriv h (x 1)) (x 1 + 0) := by
        simpa only [add_zero] using hh.hasDerivAt
      simpa only [Function.comp_def, mul_one] using hh'.comp (0 : ℝ) hadd
    exact (hh0.const_mul (g (x 0))).deriv

private lemma partialDeriv_coord0 (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x ε = if ε = 0 then 1 else 0 := by
  have h := partialDeriv_mul_coords (g := id) (h := fun _ ↦ (1 : ℝ)) (x := x)
    differentiableAt_id (differentiableAt_const 1) ε
  simpa only [id_eq, mul_one, deriv_id, deriv_const', mul_zero] using h

private lemma contDiffAt_two_eventually_differentiableAt {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  exact (hcu.differentiableOn two_ne_zero).eventually_differentiableAt hu

private lemma contDiffAt_two_differentiableAt_deriv {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  have ht_int : t ∈ interior u := mem_interior_iff_mem_nhds.mpr hu
  have hcu' : ContDiffOn ℝ 2 f (interior u) := hcu.mono interior_subset
  have hcd : ContDiffOn ℝ 1 (deriv f) (interior u) :=
    hcu'.deriv_of_isOpen isOpen_interior (m := 1) (by norm_cast)
  exact (hcd.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds ht_int)

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

end Helpers

/-! ### 2. Surface of Revolution Carrier, Normal Vector, and Jet Invariants -/

section RevolutionSurface

/-- The surface-of-revolution immersion
`φ(x⁰, x¹) = (f(x⁰) cos x¹, f(x⁰) sin x¹, x⁰)` generated by a profile `f : ℝ → ℝ`. -/
noncomputable def revImmersion (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![f (x 0) * Real.cos (x 1), f (x 0) * Real.sin (x 1), x 0]

/-- Definitional formula for `revImmersion`. -/
theorem revImmersion_def (f : ℝ → ℝ) :
    revImmersion f = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![f (x 0) * Real.cos (x 1), f (x 0) * Real.sin (x 1), x 0] := by rfl

/-- Pointwise evaluation of `revImmersion`. -/
@[simp, grind =]
theorem revImmersion_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revImmersion f x =
      WithLp.toLp 2 ![f (x 0) * Real.cos (x 1), f (x 0) * Real.sin (x 1), x 0] := by rfl

/-- Zeroth coordinate of `revImmersion`. -/
@[grind =]
theorem revImmersion_zero (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revImmersion f x 0 = f (x 0) * Real.cos (x 1) := by rfl

/-- First coordinate of `revImmersion`. -/
@[grind =]
theorem revImmersion_one (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revImmersion f x 1 = f (x 0) * Real.sin (x 1) := by rfl

/-- Second coordinate of `revImmersion`. -/
@[grind =]
theorem revImmersion_two (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revImmersion f x 2 = x 0 := by rfl

/-- Regularity of `revImmersion f` at `x` follows from regularity of `f` at `x 0`. -/
theorem contDiffAt_revImmersion {n : WithTop ℕ∞} {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ n f (x 0)) :
    ContDiffAt ℝ n (revImmersion f) x := by
  have hcomp : revImmersion f =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![f (y 0) * Real.cos (y 1), f (y 0) * Real.sin (y 1), y 0] := rfl
  rw [hcomp]
  refine (ContinuousLinearMap.contDiff _).contDiffAt.comp x ?_
  rw [contDiffAt_pi]
  intro i
  have hf0 : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) x :=
    hf.comp x (contDiff_coord2 0).contDiffAt
  fin_cases i
  · exact hf0.mul (Real.contDiff_cos.comp (contDiff_coord2 1)).contDiffAt
  · exact hf0.mul (Real.contDiff_sin.comp (contDiff_coord2 1)).contDiffAt
  · exact (contDiff_coord2 0).contDiffAt

/-- Regularity of `revImmersion f` on `{x | x 0 ∈ I}` follows from regularity of `f` on `I`. -/
theorem contDiffOn_revImmersion {n : WithTop ℕ∞} {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (revImmersion f) {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ I} := by
  have hcomp : revImmersion f =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![f (y 0) * Real.cos (y 1), f (y 0) * Real.sin (y 1), y 0] := rfl
  rw [hcomp]
  refine (ContinuousLinearMap.contDiff _).contDiffOn.comp ?_ (mapsTo_univ _ _)
  rw [contDiffOn_pi]
  intro i
  have hf0 : ContDiffOn ℝ n (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0))
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ I} :=
    hf.comp (contDiff_coord2 0).contDiffOn (fun _ hx ↦ hx)
  fin_cases i
  · exact hf0.mul (Real.contDiff_cos.comp (contDiff_coord2 1)).contDiffOn
  · exact hf0.mul (Real.contDiff_sin.comp (contDiff_coord2 1)).contDiffOn
  · exact (contDiff_coord2 0).contDiffOn

/-- The transverse normal vector field `v(x⁰, x¹) = (-cos x¹, -sin x¹, f'(x⁰))` along the surface
of revolution. -/
noncomputable def revNormalVec (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.cos (x 1), -Real.sin (x 1), deriv f (x 0)]

/-- Definitional formula for `revNormalVec`. -/
theorem revNormalVec_def (f : ℝ → ℝ) :
    revNormalVec f = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-Real.cos (x 1), -Real.sin (x 1), deriv f (x 0)] := by rfl

/-- Pointwise evaluation of `revNormalVec`. -/
@[simp, grind =]
theorem revNormalVec_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revNormalVec f x = WithLp.toLp 2 ![-Real.cos (x 1), -Real.sin (x 1), deriv f (x 0)] := by rfl

/-- Zeroth coordinate of `revNormalVec`. -/
@[grind =]
theorem revNormalVec_zero (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revNormalVec f x 0 = -Real.cos (x 1) := by rfl

/-- First coordinate of `revNormalVec`. -/
@[grind =]
theorem revNormalVec_one (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revNormalVec f x 1 = -Real.sin (x 1) := by rfl

/-- Second coordinate of `revNormalVec`. -/
@[grind =]
theorem revNormalVec_two (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    revNormalVec f x 2 = deriv f (x 0) := by rfl

private lemma differentiableAt_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) : DifferentiableAt ℝ (revImmersion f) x := by
  have hcomp : revImmersion f =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ![f (y 0) * Real.cos (y 1), f (y 0) * Real.sin (y 1), y 0] := rfl
  rw [hcomp]
  refine (ContinuousLinearMap.differentiableAt _).comp x ?_
  rw [differentiableAt_pi]
  intro i
  have hf0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) x :=
    hf.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  fin_cases i
  · exact hf0.fun_mul
      (Real.differentiableAt_cos.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
  · exact hf0.fun_mul
      (Real.differentiableAt_sin.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt

/-- Exact `3 × 2` Jacobian matrix of `revImmersion f` at `x`. -/
theorem jacobianMatrix_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    jacobianMatrix (revImmersion f) x =
      ![![deriv f (x 0) * Real.cos (x 1), -(f (x 0) * Real.sin (x 1))],
        ![deriv f (x 0) * Real.sin (x 1), f (x 0) * Real.cos (x 1)],
        ![1, 0]] := by
  ext i ε
  rw [jacobianMatrix_eq_partialDeriv (differentiableAt_revImmersion hf)]
  fin_cases i
  · change partialDeriv (fun y ↦ f (y 0) * Real.cos (y 1)) x ε = _
    rw [partialDeriv_mul_coords hf Real.differentiableAt_cos, Real.deriv_cos]
    fin_cases ε <;> simp [mul_neg]
  · change partialDeriv (fun y ↦ f (y 0) * Real.sin (y 1)) x ε = _
    rw [partialDeriv_mul_coords hf Real.differentiableAt_sin, Real.deriv_sin]
    fin_cases ε <;> simp
  · change partialDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x ε = _
    rw [partialDeriv_coord0]
    fin_cases ε <;> simp

/-- Exact second partial derivatives of `revImmersion f` at `x` for a `C^2` profile `f`. -/
theorem partialDeriv2_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (j : Fin 3) (ε η : Fin 2) :
    partialDeriv2 (revImmersion f) x j ε η =
      ![![![deriv (deriv f) (x 0) * Real.cos (x 1), -(deriv f (x 0) * Real.sin (x 1))],
          ![-(deriv f (x 0) * Real.sin (x 1)), -(f (x 0) * Real.cos (x 1))]],
        ![![deriv (deriv f) (x 0) * Real.sin (x 1), deriv f (x 0) * Real.cos (x 1)],
          ![deriv f (x 0) * Real.cos (x 1), -(f (x 0) * Real.sin (x 1))]],
        ![![0, 0], ![0, 0]]] j ε η := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hfd : DifferentiableAt ℝ (deriv f) (x 0) := contDiffAt_two_differentiableAt_deriv hf
  have hev : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 x, DifferentiableAt ℝ f (y 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt).eventually
      (contDiffAt_two_eventually_differentiableAt hf)
  rw [← partialDeriv_partialDeriv_eq_partialDeriv2 (contDiffAt_revImmersion hf)]
  fin_cases j
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 0) y ε) x η = _
    have hstep : (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 0) y ε) =ᶠ[𝓝 x]
        fun y ↦ if ε = 0 then deriv f (y 0) * Real.cos (y 1)
          else f (y 0) * (-Real.sin (y 1)) := by
      filter_upwards [hev] with y hy
      change partialDeriv (fun z ↦ f (z 0) * Real.cos (z 1)) y ε = _
      rw [partialDeriv_mul_coords hy Real.differentiableAt_cos, Real.deriv_cos]
    rw [partialDeriv_congr_of_eventuallyEq hstep]
    fin_cases ε
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [partialDeriv_mul_coords hfd Real.differentiableAt_cos, Real.deriv_cos]
      fin_cases η <;> simp [mul_neg]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [partialDeriv_mul_coords hf1 Real.differentiableAt_sin.fun_neg, deriv.fun_neg,
        Real.deriv_sin]
      fin_cases η <;> simp [mul_neg]
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 1) y ε) x η = _
    have hstep : (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 1) y ε) =ᶠ[𝓝 x]
        fun y ↦ if ε = 0 then deriv f (y 0) * Real.sin (y 1)
          else f (y 0) * Real.cos (y 1) := by
      filter_upwards [hev] with y hy
      change partialDeriv (fun z ↦ f (z 0) * Real.sin (z 1)) y ε = _
      rw [partialDeriv_mul_coords hy Real.differentiableAt_sin, Real.deriv_sin]
    rw [partialDeriv_congr_of_eventuallyEq hstep]
    fin_cases ε
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      rw [partialDeriv_mul_coords hfd Real.differentiableAt_sin, Real.deriv_sin]
      fin_cases η <;> simp
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [partialDeriv_mul_coords hf1 Real.differentiableAt_cos, Real.deriv_cos]
      fin_cases η <;> simp [mul_neg]
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 2) y ε) x η = _
    have hstep : (fun y ↦ partialDeriv (fun z ↦ revImmersion f z 2) y ε) =
        fun _ ↦ if ε = 0 then (1 : ℝ) else 0 :=
      funext fun y ↦ partialDeriv_coord0 y ε
    rw [hstep]
    fin_cases ε <;> fin_cases η <;> simp [partialDeriv_apply]

/-- The induced Gram matrix `A = zᵀ z` of `revImmersion f` is diagonal with entries
`1 + f'(x⁰)²` and `f(x⁰)²`. -/
theorem jetGramMatrix_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    jetGramMatrix (jacobianMatrix (revImmersion f) x) =
      ![![1 + deriv f (x 0) ^ 2, 0], ![0, f (x 0) ^ 2]] := by
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  ext a b
  rw [jetGramMatrix_apply, Fin.sum_univ_three, jacobianMatrix_revImmersion hf]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · linear_combination deriv f (x 0) ^ 2 * hcs
  · ring
  · ring
  · linear_combination f (x 0) ^ 2 * hcs

/-- The squared area element `C² = det(zᵀ z)` of `revImmersion f` equals
`f(x⁰)² (1 + f'(x⁰)²)`. -/
theorem jetAreaSq_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    jetAreaSq (jacobianMatrix (revImmersion f) x) = f (x 0) ^ 2 * (1 + deriv f (x 0) ^ 2) := by
  rw [jetAreaSq_apply, Matrix.det_fin_two, jetGramMatrix_revImmersion hf]
  simp
  ring

/-- The area element `C = √det(zᵀ z)` of `revImmersion f` equals `f(x⁰) √(1 + f'(x⁰)²)` whenever
`0 < f(x⁰)`. -/
theorem jetAreaElement_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hfpos : 0 < f (x 0)) :
    jetAreaElement (jacobianMatrix (revImmersion f) x) =
      f (x 0) * Real.sqrt (1 + deriv f (x 0) ^ 2) := by
  rw [jetAreaElement_def, ← jetAreaSq_apply, jetAreaSq_revImmersion hf,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfpos.le]

/-- The cross-product normal `surfaceNormalCross` of `revImmersion f` equals
`f(x⁰) • revNormalVec f x`. -/
theorem surfaceNormalCross_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    surfaceNormalCross (jacobianMatrix (revImmersion f) x) = f (x 0) • revNormalVec f x := by
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  ext i
  fin_cases i
  · change surfaceNormalCross (jacobianMatrix (revImmersion f) x) 0 = _
    rw [surfaceNormalCross_zero, jacobianMatrix_revImmersion hf]
    simp [PiLp.smul_apply, smul_eq_mul]
  · change surfaceNormalCross (jacobianMatrix (revImmersion f) x) 1 = _
    rw [surfaceNormalCross_one, jacobianMatrix_revImmersion hf]
    simp [PiLp.smul_apply, smul_eq_mul]
  · change surfaceNormalCross (jacobianMatrix (revImmersion f) x) 2 = _
    rw [surfaceNormalCross_two, jacobianMatrix_revImmersion hf]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, revNormalVec_two, smul_eq_mul]
    linear_combination f (x 0) * deriv f (x 0) * hcs

/-- Full-rank Jacobian of `revImmersion f` at `x` whenever `f` is differentiable at `x 0` and
`0 < f (x 0)`. -/
theorem injective_mulVec_jacobianMatrix_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hfpos : 0 < f (x 0)) :
    Function.Injective (jacobianMatrix (revImmersion f) x).mulVec := by
  rw [← det_jetGramMatrix_pos_iff, ← jetAreaSq_apply, jetAreaSq_revImmersion hf]
  positivity

/-- `revImmersion f` is an immersion at `x` whenever `f` is differentiable at `x 0` and
`0 < f (x 0)`. -/
theorem isImmersionAt_revImmersion {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hfpos : 0 < f (x 0)) :
    IsImmersionAt (revImmersion f) x :=
  ⟨differentiableAt_revImmersion hf,
    (injective_fderiv_iff_injective_mulVec_jacobianMatrix _ _).mpr
      (injective_mulVec_jacobianMatrix_revImmersion hf hfpos)⟩

/-- Exact value of the Kropina/Matsumoto invariant `E = b² f(x⁰)²` for `revImmersion f`. -/
theorem matsumotoJetE_revImmersion (b : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) :
    matsumotoJetE b (jacobianMatrix (revImmersion f) x) = b ^ 2 * f (x 0) ^ 2 := by
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  rw [matsumotoJetE_apply, surfaceNormalCross_revImmersion hf]
  simp only [PiLp.smul_apply, revNormalVec_zero, revNormalVec_one, smul_eq_mul]
  linear_combination b ^ 2 * f (x 0) ^ 2 * hcs

/-- Strict positivity of `matsumotoJetE b` along `revImmersion f` for `b ≠ 0` and `0 < f(x⁰)`. -/
theorem matsumotoJetE_revImmersion_pos {b : ℝ} (hb : b ≠ 0) {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f (x 0)) (hfpos : 0 < f (x 0)) :
    0 < matsumotoJetE b (jacobianMatrix (revImmersion f) x) := by
  rw [matsumotoJetE_revImmersion b hf]
  positivity

end RevolutionSurface

/-! ### 3. The Six Section 3 Jet-Contraction Identities -/

section ContractionIdentities

/-- **Section 3 Identity 1 (`∂C / ∂z^i_ε · v^i = 0`).** Contracting the first jet partial of the
area element with `revNormalVec f x` vanishes identically. -/
theorem rev_dC_v {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (hfpos : 0 < f (x 0)) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv jetAreaElement (jacobianMatrix (revImmersion f) x) i ε *
        revNormalVec f x i = 0 := by
  have hz := injective_mulVec_jacobianMatrix_revImmersion hf hfpos
  have hv : revNormalVec f x =
      (f (x 0))⁻¹ • surfaceNormalCross (jacobianMatrix (revImmersion f) x) := by
    rw [surfaceNormalCross_revImmersion hf, inv_smul_smul₀ hfpos.ne']
  rw [hv]
  exact sum_jetPartialDeriv_jetAreaElement_mul_smul_surfaceNormalCross hz (f (x 0))⁻¹ ε

/-- **Section 3 Identity 2 (`∂E / ∂z^i_ε · v^i = 2 b² δ_{ε 0} f² f'`).** -/
theorem rev_dE_v (b : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (x 0)) (ε : Fin 2) :
    ∑ i : Fin 3,
      jetPartialDeriv (matsumotoJetE b) (jacobianMatrix (revImmersion f) x) i ε *
        revNormalVec f x i =
      if ε = 0 then 2 * b ^ 2 * f (x 0) ^ 2 * deriv f (x 0) else 0 := by
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  simp_rw [jetPartialDeriv_matsumotoJetE, surfaceNormalCross_revImmersion hf,
    jacobianMatrix_revImmersion hf]
  rw [Fin.sum_univ_three]
  fin_cases ε
  · simp only [Fin.zero_eta, Fin.isValue, pow_zero, mul_one, sub_zero, ↓reduceIte,
      PiLp.smul_apply, revNormalVec_zero, revNormalVec_one, revNormalVec_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_ne_one, Fin.reduceEq, sub_self, zero_sub, mul_zero, add_zero]
    linear_combination 2 * b ^ 2 * f (x 0) ^ 2 * deriv f (x 0) * hcs
  · simp only [Fin.mk_one, Fin.isValue, pow_one, sub_self, one_ne_zero, ↓reduceIte,
      PiLp.smul_apply, revNormalVec_zero, revNormalVec_one, revNormalVec_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_ne_one, Fin.reduceEq, zero_sub, sub_zero]
    ring

/-- **Section 3 Identity 3 (`∂C / ∂z^j_η · φ^j_{εη}`).** -/
theorem rev_dC_d2 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hfpos : 0 < f (x 0)) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv jetAreaElement (jacobianMatrix (revImmersion f) x) j η *
        partialDeriv2 (revImmersion f) x j ε η =
      if ε = 0 then
        deriv f (x 0) / Real.sqrt (1 + deriv f (x 0) ^ 2) *
          (f (x 0) * deriv (deriv f) (x 0) + 1 + deriv f (x 0) ^ 2)
      else 0 := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hz := injective_mulVec_jacobianMatrix_revImmersion hf1 hfpos
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  have hsq_pos : 0 < Real.sqrt (1 + deriv f (x 0) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  simp_rw [jetPartialDeriv_jetAreaElement hz, jetPartialDeriv_jetAreaSq,
    jetGramMatrix_revImmersion hf1, jetAreaElement_revImmersion hf1 hfpos,
    jacobianMatrix_revImmersion hf1, partialDeriv2_revImmersion hf]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, Fin.isValue, sub_zero, sub_self, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fin_cases ε
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    field_simp [hfpos.ne', hsq_pos.ne']
    linear_combination
      (f (x 0) ^ 2 * deriv f (x 0) * deriv (deriv f) (x 0) +
        f (x 0) * deriv f (x 0) * (1 + deriv f (x 0) ^ 2)) * hcs
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
      ↓reduceIte]
    field_simp [hfpos.ne', hsq_pos.ne']
    ring

/-- **Section 3 Identity 4 (`∂E / ∂z^j_η · φ^j_{εη} = 2 b² δ_{ε 0} f f'`).** -/
theorem rev_dE_d2 (b : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (ε : Fin 2) :
    ∑ j : Fin 3, ∑ η : Fin 2,
      jetPartialDeriv (matsumotoJetE b) (jacobianMatrix (revImmersion f) x) j η *
        partialDeriv2 (revImmersion f) x j ε η =
      if ε = 0 then 2 * b ^ 2 * f (x 0) * deriv f (x 0) else 0 := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  simp_rw [jetPartialDeriv_matsumotoJetE, surfaceNormalCross_revImmersion hf1,
    jacobianMatrix_revImmersion hf1, partialDeriv2_revImmersion hf]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    sub_zero, sub_self, PiLp.smul_apply, revNormalVec_zero, revNormalVec_one, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq]
  fin_cases ε
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    linear_combination 2 * b ^ 2 * f (x 0) * deriv f (x 0) * hcs
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero,
      ↓reduceIte]
    ring

/-- **Section 3 Identity 5 (`∂²E / (∂z^i_ε ∂z^j_η) · φ^j_{εη} · v^i = 2 b² f (1 + 2 f'²)`).** -/
theorem rev_d2E_v (b : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 (matsumotoJetE b) (jacobianMatrix (revImmersion f) x) i ε j η *
        partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i =
      2 * b ^ 2 * f (x 0) * (1 + 2 * deriv f (x 0) ^ 2) := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  simp_rw [jetPartialDeriv2_matsumotoJetE, jetPartialDeriv_surfaceNormalCross_zero,
    jetPartialDeriv_surfaceNormalCross_one, jetPartialDeriv2_surfaceNormalCross_zero,
    jetPartialDeriv2_surfaceNormalCross_one, surfaceNormalCross_revImmersion hf1,
    jacobianMatrix_revImmersion hf1, partialDeriv2_revImmersion hf]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, sub_zero, sub_self, PiLp.smul_apply, revNormalVec_zero, revNormalVec_one,
    revNormalVec_two, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
    and_true, and_false]
  linear_combination
    2 * b ^ 2 * f (x 0) * (1 + 2 * deriv f (x 0) ^ 2) * hcs

/-- **Section 3 Identity 6 (`(1/2) ∂²(C²) / (∂z^i_ε ∂z^j_η) · φ^j_{εη} · v^i`).** -/
theorem rev_d2C2_v {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
        partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i =
      f (x 0) * (-f (x 0) * deriv (deriv f) (x 0) + 1 + deriv f (x 0) ^ 2) := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  have hv0 : ∑ i : Fin 3, jacobianMatrix (revImmersion f) x i 0 * revNormalVec f x i = 0 := by
    rw [Fin.sum_univ_three, jacobianMatrix_revImmersion hf1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, revNormalVec_zero, revNormalVec_one, revNormalVec_two]
    linear_combination -deriv f (x 0) * hcs
  have hv1 : ∑ i : Fin 3, jacobianMatrix (revImmersion f) x i 1 * revNormalVec f x i = 0 := by
    rw [Fin.sum_univ_three, jacobianMatrix_revImmersion hf1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, revNormalVec_zero, revNormalVec_one, revNormalVec_two]
    ring
  have hswap : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
        partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i =
      ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        partialDeriv2 (revImmersion f) x j ε η *
          (∑ i : Fin 3, jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
            revNormalVec f x i) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
            jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
              partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i
        = ∑ j : Fin 3, ∑ i : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
            jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
              partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i := Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ ε : Fin 2, ∑ i : Fin 3, ∑ η : Fin 2,
            jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
              partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2, ∑ i : Fin 3,
            partialDeriv2 (revImmersion f) x j ε η *
              (jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
                revNormalVec f x i) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [hswap]
  simp_rw [sum_jetPartialDeriv2_jetAreaSq_mul_of_ortho hv0 hv1, jetGramMatrix_revImmersion hf1,
    partialDeriv2_revImmersion hf]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, sub_zero, sub_self, ↓reduceIte,
    zero_ne_one, one_ne_zero, revNormalVec_zero, revNormalVec_one, revNormalVec_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination f (x 0) * (-f (x 0) * deriv (deriv f) (x 0) + 1 + deriv f (x 0) ^ 2) * hcs

end ContractionIdentities

/-! ### 4. Exact Revolution Minimal Surface ODE and Circular Cones -/

section RevolutionODE

/-- The exact second-order ODE governing minimal surfaces of revolution in three-dimensional
Kropina Minkowski space: `3 f (1 + 2 f'²) f'' + (2 f'² - 1)(1 + f'²) = 0`. -/
noncomputable def revMinimalODE (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * f t * (1 + 2 * deriv f t ^ 2) * deriv (deriv f) t +
    (2 * deriv f t ^ 2 - 1) * (1 + deriv f t ^ 2)

/-- Definitional formula for `revMinimalODE`. -/
theorem revMinimalODE_def (f : ℝ → ℝ) :
    revMinimalODE f = fun t ↦
      3 * f t * (1 + 2 * deriv f t ^ 2) * deriv (deriv f) t +
        (2 * deriv f t ^ 2 - 1) * (1 + deriv f t ^ 2) := by rfl

/-- Pointwise evaluation of `revMinimalODE`. -/
@[simp, grind =]
theorem revMinimalODE_apply (f : ℝ → ℝ) (t : ℝ) :
    revMinimalODE f t =
      3 * f t * (1 + 2 * deriv f t ^ 2) * deriv (deriv f) t +
        (2 * deriv f t ^ 2 - 1) * (1 + deriv f t ^ 2) := by rfl

/-- Exact evaluation of `kropinaPDELHS` along `revNormalVec f x` for a surface of revolution:
`kropinaPDELHS b (revImmersion f) x (revNormalVec f x) = -2 b⁴ f(x⁰)⁵ revMinimalODE f (x⁰)`. -/
theorem kropinaPDELHS_revImmersion (b : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ 2 f (x 0)) (hfpos : 0 < f (x 0)) :
    kropinaPDELHS b (revImmersion f) x (revNormalVec f x) =
      -2 * b ^ 4 * f (x 0) ^ 5 * revMinimalODE f (x 0) := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hsq_pos : 0 < Real.sqrt (1 + deriv f (x 0) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq_sq : Real.sqrt (1 + deriv f (x 0) ^ 2) ^ 2 = 1 + deriv f (x 0) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hC2_sum : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 jetAreaSq (jacobianMatrix (revImmersion f) x) i ε j η *
        partialDeriv2 (revImmersion f) x j ε η * revNormalVec f x i =
      2 * f (x 0) * (-f (x 0) * deriv (deriv f) (x 0) + 1 + deriv f (x 0) ^ 2) := by
    have h6 := rev_d2C2_v hf
    linarith
  rw [kropinaPDELHS_eq_of_dC_v_zero (rev_dC_v hf1 hfpos)]
  dsimp only
  simp_rw [rev_d2E_v b hf, rev_dE_v b hf1, rev_dE_d2 b hf, rev_dC_d2 hf hfpos, hC2_sum,
    jetAreaElement_revImmersion hf1 hfpos, matsumotoJetE_revImmersion b hf1, revMinimalODE_apply]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
  simp_rw [mul_pow, hsq_sq]
  field_simp [hsq_pos.ne']
  ring

/-- **Exact Shen Minimality Characterization for Surfaces of Revolution.** For `b ≠ 0`, a `C^2`
profile `f` with `0 < f (x 0)` generates a Shen minimal surface of revolution at `x` in
`minkowskiKropina3 b` iff `revMinimalODE f (x 0) = 0`. -/
theorem isShenMinimalImmersionAt_revImmersion_iff {b : ℝ} (hb : b ≠ 0) {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f (x 0)) (hfpos : 0 < f (x 0)) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f) x ↔
      revMinimalODE f (x 0) = 0 := by
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt two_ne_zero
  have hz := injective_mulVec_jacobianMatrix_revImmersion hf1 hfpos
  have hE := matsumotoJetE_revImmersion_pos hb hf1 hfpos
  have hφ2 : ContDiffAt ℝ 2 (revImmersion f) x := contDiffAt_revImmersion hf
  have hcs : Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 1)
  have hv : ⟪revNormalVec f x, surfaceNormalCross (jacobianMatrix (revImmersion f) x)⟫ ≠ 0 := by
    rw [surfaceNormalCross_revImmersion hf1, real_inner_smul_right, inner_eq_dotProduct,
      dotProduct, Fin.sum_univ_three]
    have hnorm : revNormalVec f x 0 * revNormalVec f x 0 +
        revNormalVec f x 1 * revNormalVec f x 1 +
        revNormalVec f x 2 * revNormalVec f x 2 = 1 + deriv f (x 0) ^ 2 := by
      simp only [revNormalVec_zero, revNormalVec_one, revNormalVec_two]
      linear_combination hcs
    change f (x 0) * (revNormalVec f x 0 * revNormalVec f x 0 +
        revNormalVec f x 1 * revNormalVec f x 1 +
        revNormalVec f x 2 * revNormalVec f x 2) ≠ 0
    rw [hnorm]
    positivity
  rw [theorem_2_1_minimal_iff_normal hφ2 hz hE hv, kropinaPDELHS_revImmersion b hf hfpos,
    mul_eq_zero]
  have hpref : -2 * b ^ 4 * f (x 0) ^ 5 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hb)) (pow_ne_zero 5 hfpos.ne')
  exact or_iff_right hpref

/-- Any affine profile `f(s) = c₁ s + c₂` with `c₁² = 1/2` satisfies `revMinimalODE f t = 0`. -/
theorem revMinimalODE_affine_cone {c₁ c₂ : ℝ} (hc₁ : c₁ ^ 2 = 1 / 2) (t : ℝ) :
    revMinimalODE (fun s ↦ c₁ * s + c₂) t = 0 := by
  have hd1 : ∀ s : ℝ, deriv (fun u ↦ c₁ * u + c₂) s = c₁ := fun s ↦ by
    have h : HasDerivAt (fun u ↦ c₁ * u + c₂) c₁ s := by
      simpa only [mul_one, add_zero] using ((hasDerivAt_id' s).const_mul c₁).add_const c₂
    exact h.deriv
  have hd2 : deriv (deriv (fun u ↦ c₁ * u + c₂)) t = 0 := by
    rw [show deriv (fun u ↦ c₁ * u + c₂) = fun _ ↦ c₁ from funext hd1, deriv_const]
  rw [revMinimalODE_apply, hd1, hd2]
  linear_combination 2 * (1 + c₁ ^ 2) * hc₁

/-- Both positive-slope (`c₁ = 1 / √2`) and negative-slope (`c₁ = -1 / √2`) open circular cones
are Shen minimal at every point where `0 < c₁ x⁰ + c₂`. -/
theorem isShenMinimalImmersionAt_revImmersion_cone {b c₁ c₂ : ℝ} (hb : b ≠ 0)
    (hc₁ : c₁ ^ 2 = 1 / 2) {x : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < c₁ * x 0 + c₂) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b)
      (revImmersion (fun s ↦ c₁ * s + c₂)) x := by
  have hcd : ContDiffAt ℝ 2 (fun s ↦ c₁ * s + c₂) (x 0) :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  exact (isShenMinimalImmersionAt_revImmersion_iff hb hcd hpos).mpr
    (revMinimalODE_affine_cone hc₁ (x 0))

end RevolutionODE

/-! ### 5. Refutation of Literal Theorem 1.1 and Standing-Hypothesis Non-Vacuity -/

section Theorem11Refutation

/-- The implicit profile relation claimed in the second branch of Theorem 1.1:
`0 < f(t)`, `f(t)^(2/3) < a`, and `t = (-f(t)^(2/3) - 2 a) √(a - f(t)^(2/3)) + d` on `I`. -/
def IsClaimedPaperRevCurve (f : ℝ → ℝ) (I : Set ℝ) (a d : ℝ) : Prop :=
  ∀ t ∈ I, 0 < f t ∧ f t ^ (2 / 3 : ℝ) < a ∧
    t = (-(f t ^ (2 / 3 : ℝ)) - 2 * a) * Real.sqrt (a - f t ^ (2 / 3 : ℝ)) + d

/-- Definitional formula for `IsClaimedPaperRevCurve`. -/
theorem isClaimedPaperRevCurve_def (f : ℝ → ℝ) (I : Set ℝ) (a d : ℝ) :
    IsClaimedPaperRevCurve f I a d =
      ∀ t ∈ I, 0 < f t ∧ f t ^ (2 / 3 : ℝ) < a ∧
        t = (-(f t ^ (2 / 3 : ℝ)) - 2 * a) * Real.sqrt (a - f t ^ (2 / 3 : ℝ)) + d := by rfl

/-- Pointwise characterization of `IsClaimedPaperRevCurve`. -/
@[simp, grind =]
theorem isClaimedPaperRevCurve_iff (f : ℝ → ℝ) (I : Set ℝ) (a d : ℝ) :
    IsClaimedPaperRevCurve f I a d ↔
      ∀ t ∈ I, 0 < f t ∧ f t ^ (2 / 3 : ℝ) < a ∧
        t = (-(f t ^ (2 / 3 : ℝ)) - 2 * a) * Real.sqrt (a - f t ^ (2 / 3 : ℝ)) + d := by rfl

private noncomputable def claimedPaperInv (a d r : ℝ) : ℝ :=
  (-(r ^ (2 / 3 : ℝ)) - 2 * a) * Real.sqrt (a - r ^ (2 / 3 : ℝ)) + d

private lemma hasDerivAt_claimedPaperInv {a d r : ℝ} (hr : 0 < r)
    (hra : r ^ (2 / 3 : ℝ) < a) :
    HasDerivAt (claimedPaperInv a d) (r ^ (1 / 3 : ℝ) / Real.sqrt (a - r ^ (2 / 3 : ℝ))) r := by
  have h23 : (2 / 3 - 1 : ℝ) = -(1 / 3 : ℝ) := by norm_num
  have hu : HasDerivAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) r := by
    simpa only [one_mul, h23] using
      (hasDerivAt_id' r).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hr.ne')
  have hlin : HasDerivAt (fun x : ℝ ↦ -(x ^ (2 / 3 : ℝ)) - 2 * a)
      (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ)))) r :=
    (hu.neg).sub_const (2 * a)
  have hsub : HasDerivAt (fun x : ℝ ↦ a - x ^ (2 / 3 : ℝ))
      (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ)))) r := by
    simpa only [zero_sub] using (hasDerivAt_const r a).fun_sub hu
  have hdiff_pos : 0 < a - r ^ (2 / 3 : ℝ) := sub_pos.mpr hra
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (a - x ^ (2 / 3 : ℝ)))
      (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) / (2 * Real.sqrt (a - r ^ (2 / 3 : ℝ)))) r :=
    hsub.sqrt hdiff_pos.ne'
  have hprod : HasDerivAt (claimedPaperInv a d)
      (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) * Real.sqrt (a - r ^ (2 / 3 : ℝ)) +
        (-(r ^ (2 / 3 : ℝ)) - 2 * a) *
          (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) / (2 * Real.sqrt (a - r ^ (2 / 3 : ℝ))))) r :=
    (hlin.fun_mul hsqrt).add_const d
  have hsq_pos : 0 < Real.sqrt (a - r ^ (2 / 3 : ℝ)) := Real.sqrt_pos.mpr hdiff_pos
  have hsq_sq : Real.sqrt (a - r ^ (2 / 3 : ℝ)) ^ 2 = a - r ^ (2 / 3 : ℝ) :=
    Real.sq_sqrt hdiff_pos.le
  have hrpow_mul : r ^ (2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ)) = r ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hr]
    norm_num
  have hval : -((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) * Real.sqrt (a - r ^ (2 / 3 : ℝ)) +
      (-(r ^ (2 / 3 : ℝ)) - 2 * a) *
        (-((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) / (2 * Real.sqrt (a - r ^ (2 / 3 : ℝ)))) =
      r ^ (1 / 3 : ℝ) / Real.sqrt (a - r ^ (2 / 3 : ℝ)) := by
    refine (eq_div_iff hsq_pos.ne').mpr ?_
    have hcancel : -((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) /
        (2 * Real.sqrt (a - r ^ (2 / 3 : ℝ))) * Real.sqrt (a - r ^ (2 / 3 : ℝ)) =
        -((1 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) := by
      field_simp [hsq_pos.ne']
    rw [add_mul, mul_assoc, ← sq, hsq_sq, mul_assoc, hcancel]
    linear_combination hrpow_mul
  rwa [hval] at hprod

private lemma contDiffAt_claimedPaperInv {a d r : ℝ} (hr : 0 < r)
    (hra : r ^ (2 / 3 : ℝ) < a) :
    ContDiffAt ℝ ω (claimedPaperInv a d) r := by
  have hu : ContDiffAt ℝ ω (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) r :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  have hlin : ContDiffAt ℝ ω (fun x : ℝ ↦ -(x ^ (2 / 3 : ℝ)) - 2 * a) r :=
    hu.neg.sub contDiffAt_const
  have hsub : ContDiffAt ℝ ω (fun x : ℝ ↦ a - x ^ (2 / 3 : ℝ)) r :=
    contDiffAt_const.sub hu
  have hsqrt : ContDiffAt ℝ ω (fun x : ℝ ↦ Real.sqrt (a - x ^ (2 / 3 : ℝ))) r :=
    (Real.contDiffAt_sqrt (sub_pos.mpr hra).ne').comp r hsub
  exact (hlin.mul hsqrt).add contDiffAt_const

/-- Any `C^2` profile `f` on an open set `I` satisfying the paper's claimed implicit curve
satisfies `1 + f'(t)² = a f(t)^(-2/3)`, the paper's erroneous ODE `1 + 3 f f'' + f'² = 0`,
and therefore `revMinimalODE f t = -2 (1 + f'(t)²) < 0`. -/
theorem paper_claimed_ode_of_isClaimedPaperRevCurve {f : ℝ → ℝ} {I : Set ℝ} {a d t : ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hf : ContDiffOn ℝ 2 f I)
    (hcurve : IsClaimedPaperRevCurve f I a d) :
    1 + deriv f t ^ 2 = a * f t ^ (-(2 / 3 : ℝ)) ∧
      1 + 3 * f t * deriv (deriv f) t + deriv f t ^ 2 = 0 ∧
      revMinimalODE f t = -2 * (1 + deriv f t ^ 2) := by
  have hderiv_pos : ∀ s ∈ I,
      0 < deriv f s ∧ f s ^ (2 / 3 : ℝ) * (1 + deriv f s ^ 2) = a := by
    intro s hs
    obtain ⟨hfs_pos, hfs_lt, hfs_eq⟩ := hcurve s hs
    have hdiff_s : DifferentiableAt ℝ f s :=
      (hf.differentiableOn two_ne_zero).differentiableAt (hI.mem_nhds hs)
    have hcomp : HasDerivAt (fun u ↦ claimedPaperInv a d (f u))
        (f s ^ (1 / 3 : ℝ) / Real.sqrt (a - f s ^ (2 / 3 : ℝ)) * deriv f s) s :=
      (hasDerivAt_claimedPaperInv hfs_pos hfs_lt).comp s hdiff_s.hasDerivAt
    have hev : (fun u ↦ claimedPaperInv a d (f u)) =ᶠ[𝓝 s] id := by
      filter_upwards [hI.mem_nhds hs] with u hu
      exact (hcurve u hu).2.2.symm
    have hchain : f s ^ (1 / 3 : ℝ) / Real.sqrt (a - f s ^ (2 / 3 : ℝ)) * deriv f s = 1 := by
      have h1 := hcomp.deriv
      rw [hev.deriv_eq, deriv_id] at h1
      exact h1.symm
    have hsub_pos : 0 < a - f s ^ (2 / 3 : ℝ) := sub_pos.mpr hfs_lt
    have hsq_pos : 0 < Real.sqrt (a - f s ^ (2 / 3 : ℝ)) := Real.sqrt_pos.mpr hsub_pos
    have hsq_sq : Real.sqrt (a - f s ^ (2 / 3 : ℝ)) ^ 2 = a - f s ^ (2 / 3 : ℝ) :=
      Real.sq_sqrt hsub_pos.le
    have hr13_pos : 0 < f s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hfs_pos (1 / 3 : ℝ)
    have hdf_eq : deriv f s = Real.sqrt (a - f s ^ (2 / 3 : ℝ)) / f s ^ (1 / 3 : ℝ) := by
      field_simp [hsq_pos.ne', hr13_pos.ne'] at hchain ⊢
      linarith
    have hr13_sq : (f s ^ (1 / 3 : ℝ)) ^ 2 = f s ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hfs_pos.le]
      norm_num
    refine ⟨by rw [hdf_eq]; positivity, ?_⟩
    rw [hdf_eq, div_pow, hsq_sq, hr13_sq]
    have hr23_ne : f s ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hfs_pos (2 / 3 : ℝ)).ne'
    field_simp [hr23_ne]
    ring
  obtain ⟨hft_pos, _, _⟩ := hcurve t ht
  obtain ⟨hdt_pos, hfirst_int⟩ := hderiv_pos t ht
  have hfirst_eq : 1 + deriv f t ^ 2 = a * f t ^ (-(2 / 3 : ℝ)) := by
    have hr23_ne : f t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hft_pos (2 / 3 : ℝ)).ne'
    rw [Real.rpow_neg hft_pos.le]
    field_simp [hr23_ne]
    linarith
  have hf_at : ContDiffAt ℝ 2 f t := hf.contDiffAt (hI.mem_nhds ht)
  have hdiff_t : DifferentiableAt ℝ f t := hf_at.differentiableAt two_ne_zero
  have hdiff2_t : DifferentiableAt ℝ (deriv f) t := contDiffAt_two_differentiableAt_deriv hf_at
  have hrpow_deriv : HasDerivAt (fun s ↦ f s ^ (2 / 3 : ℝ))
      (deriv f t * (2 / 3 : ℝ) * f t ^ (2 / 3 - 1 : ℝ)) t :=
    hdiff_t.hasDerivAt.rpow_const (Or.inl hft_pos.ne')
  have hfactor_deriv : HasDerivAt (fun s ↦ 1 + deriv f s ^ 2)
      (2 * deriv f t * deriv (deriv f) t) t := by
    have hsq : HasDerivAt (fun s ↦ deriv f s ^ 2) (2 * deriv f t * deriv (deriv f) t) t := by
      convert hdiff2_t.hasDerivAt.fun_pow 2 using 1
      norm_num
    exact hsq.const_add 1
  have hprod_deriv := hrpow_deriv.fun_mul hfactor_deriv
  have hev_const : (fun s ↦ f s ^ (2 / 3 : ℝ) * (1 + deriv f s ^ 2)) =ᶠ[𝓝 t] fun _ ↦ a := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (hderiv_pos s hs).2
  have hzero : deriv f t * (2 / 3 : ℝ) * f t ^ (2 / 3 - 1 : ℝ) * (1 + deriv f t ^ 2) +
      f t ^ (2 / 3 : ℝ) * (2 * deriv f t * deriv (deriv f) t) = 0 := by
    have h0 := hprod_deriv.deriv
    rw [hev_const.deriv_eq, deriv_const] at h0
    exact h0.symm
  have hrpow_split : f t ^ (2 / 3 : ℝ) = f t * f t ^ (2 / 3 - 1 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hft_pos.ne']
    ring_nf
  have hfac : (2 / 3 : ℝ) * deriv f t * f t ^ (2 / 3 - 1 : ℝ) *
      (1 + 3 * f t * deriv (deriv f) t + deriv f t ^ 2) = 0 := by
    rw [hrpow_split] at hzero
    linarith
  have hpref_pos : 0 < (2 / 3 : ℝ) * deriv f t * f t ^ (2 / 3 - 1 : ℝ) := by
    have hrpow_pos : 0 < f t ^ (2 / 3 - 1 : ℝ) := Real.rpow_pos_of_pos hft_pos _
    positivity
  have hode_paper : 1 + 3 * f t * deriv (deriv f) t + deriv f t ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpref_pos.ne'
  have hrev_ode : revMinimalODE f t = -2 * (1 + deriv f t ^ 2) := by
    rw [revMinimalODE_apply]
    linear_combination (1 + 2 * deriv f t ^ 2) * hode_paper
  exact ⟨hfirst_eq, hode_paper, hrev_ode⟩

/-- No `C^2` profile satisfying the source paper's claimed implicit curve on an open interval `I`
can generate a Shen minimal surface of revolution at any point of `I × ℝ`. -/
theorem not_isShenMinimalImmersionAt_of_isClaimedPaperRevCurve {b : ℝ} (hb : 0 < b)
    {f : ℝ → ℝ} {I : Set ℝ} {a d t : ℝ} (hI : IsOpen I) (ht : t ∈ I)
    (hf : ContDiffOn ℝ 2 f I) (hcurve : IsClaimedPaperRevCurve f I a d) (θ : ℝ) :
    ¬ IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f) (WithLp.toLp 2 ![t, θ]) := by
  have hft_pos : 0 < f t := (hcurve t ht).1
  have hf_at : ContDiffAt ℝ 2 f t := hf.contDiffAt (hI.mem_nhds ht)
  have hode := (paper_claimed_ode_of_isClaimedPaperRevCurve hI ht hf hcurve).2.2
  rw [isShenMinimalImmersionAt_revImmersion_iff hb.ne' hf_at hft_pos]
  change revMinimalODE f t ≠ 0
  rw [hode]
  have hpos : 0 < 1 + deriv f t ^ 2 := by positivity
  linarith

/-- **Refutation of Literal Theorem 1.1 (Claimed Non-Conical Branch Is Never Minimal).**
For every `b > 0`, there exist constants `a, d : ℝ`, a nonempty open set `I ⊆ ℝ`, and a smooth
(`C^∞`) strictly positive profile `f` on `I` satisfying the exact implicit curve
`t = (-f(t)^(2/3) - 2a) √(a - f(t)^(2/3)) + d` of Theorem 1.1, whose surface of revolution fails
to be Shen minimal at every point `(t, θ) ∈ I × ℝ`. -/
theorem refute_theorem_1_1_claimed_noncone_not_minimal {b : ℝ} (hb : 0 < b) :
    ∃ (a d : ℝ) (I : Set ℝ) (f : ℝ → ℝ),
      IsOpen I ∧ I.Nonempty ∧ ContDiffOn ℝ ∞ f I ∧ (∀ t ∈ I, 0 < f t) ∧
      IsClaimedPaperRevCurve f I a d ∧
      ∀ t ∈ I, ∀ θ : ℝ,
        ¬ IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
          (WithLp.toLp 2 ![t, θ]) := by
  let r₀ : ℝ := 1 / 8
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have hr₀_rpow : r₀ ^ (2 / 3 : ℝ) = 1 / 4 := by
    have h8 : r₀ = (1 / 2 : ℝ) ^ (3 : ℕ) := by norm_num [r₀]
    rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hr₀_lt : r₀ ^ (2 / 3 : ℝ) < 1 := by rw [hr₀_rpow]; norm_num
  have hΦ_smooth : ContDiffAt ℝ ω (claimedPaperInv 1 0) r₀ :=
    contDiffAt_claimedPaperInv hr₀_pos hr₀_lt
  let c : ℝ := r₀ ^ (1 / 3 : ℝ) / Real.sqrt (1 - r₀ ^ (2 / 3 : ℝ))
  have hc_pos : 0 < c := by
    have h1 : 0 < r₀ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr₀_pos _
    have h2 : 0 < Real.sqrt (1 - r₀ ^ (2 / 3 : ℝ)) := Real.sqrt_pos.mpr (sub_pos.mpr hr₀_lt)
    exact div_pos h1 h2
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc_pos.ne')
  have hΦ_fderiv : HasFDerivAt (claimedPaperInv 1 0) (f' : ℝ →L[ℝ] ℝ) r₀ := by
    have hd := (hasDerivAt_claimedPaperInv (a := 1) (d := 0) hr₀_pos hr₀_lt).hasFDerivAt
    convert hd using 1
    ext
    simp [f', c]
  let e : OpenPartialHomeomorph ℝ ℝ :=
    hΦ_smooth.toOpenPartialHomeomorph (claimedPaperInv 1 0) hΦ_fderiv (by simp)
  have he_symm_smooth : ContDiffAt ℝ ω e.symm (claimedPaperInv 1 0 r₀) :=
    hΦ_smooth.to_localInverse hΦ_fderiv (by simp)
  obtain ⟨V, hV_nhds, hV_cd⟩ := he_symm_smooth.contDiffOn (m := ∞) le_top (fun _ ↦ rfl)
  let U : Set ℝ := {r : ℝ | 0 < r ∧ r ^ (2 / 3 : ℝ) < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)) continuous_const)
  let I : Set ℝ := interior V ∩ (e.target ∩ e.symm ⁻¹' U)
  have hI_open : IsOpen I :=
    isOpen_interior.inter (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open)
  have hr₀_mem_source : r₀ ∈ e.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ_smooth hΦ_fderiv (by simp)
  have hΦr₀_mem_target : claimedPaperInv 1 0 r₀ ∈ e.target := by
    have hcoe : e r₀ = claimedPaperInv 1 0 r₀ := by
      exact congrFun (hΦ_smooth.toOpenPartialHomeomorph_coe hΦ_fderiv (by simp)) r₀
    rw [← hcoe]
    exact e.map_source hr₀_mem_source
  have he_symm_at : e.symm (claimedPaperInv 1 0 r₀) = r₀ := by
    have hcoe : e r₀ = claimedPaperInv 1 0 r₀ :=
      congrFun (hΦ_smooth.toOpenPartialHomeomorph_coe hΦ_fderiv (by simp)) r₀
    rw [← hcoe]
    exact e.left_inv hr₀_mem_source
  have hΦr₀_mem_I : claimedPaperInv 1 0 r₀ ∈ I := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hV_nhds, hΦr₀_mem_target, ?_⟩
    change e.symm (claimedPaperInv 1 0 r₀) ∈ U
    rw [he_symm_at]
    exact ⟨hr₀_pos, hr₀_lt⟩
  have hf_smooth : ContDiffOn ℝ ∞ e.symm I :=
    hV_cd.mono (inter_subset_left.trans interior_subset)
  have hcurve : IsClaimedPaperRevCurve e.symm I 1 0 := by
    intro t ht
    have ht_tgt : t ∈ e.target := ht.2.1
    have ht_U : e.symm t ∈ U := ht.2.2
    have hinv : claimedPaperInv 1 0 (e.symm t) = t := by
      have hcoe : e (e.symm t) = claimedPaperInv 1 0 (e.symm t) :=
        congrFun (hΦ_smooth.toOpenPartialHomeomorph_coe hΦ_fderiv (by simp)) (e.symm t)
      rw [← hcoe]
      exact e.right_inv ht_tgt
    exact ⟨ht_U.1, ht_U.2, hinv.symm⟩
  refine ⟨1, 0, I, e.symm, hI_open, ⟨_, hΦr₀_mem_I⟩, hf_smooth,
    fun t ht ↦ (hcurve t ht).1, hcurve, ?_⟩
  intro t ht θ
  exact not_isShenMinimalImmersionAt_of_isClaimedPaperRevCurve hb hI_open ht
    (hf_smooth.of_le (by simp)) hcurve θ

/-- **Refutation of Literal Theorem 1.1 (Negative-Slope Minimal Cone Omitted).**
For every `b > 0`, the smooth strictly positive profile `f(t) = -(1 / √2) t + 2` on `(0, 1)`
generates a Shen minimal surface of revolution everywhere on `(0, 1) × ℝ`, yet neither matches
the paper's positive-slope cone family `t ↦ (1 / √2) t + c` nor satisfies `IsClaimedPaperRevCurve`
for any constants `a, d : ℝ`. -/
theorem refute_theorem_1_1_negative_cone_omitted {b : ℝ} (hb : 0 < b) :
    let I : Set ℝ := Set.Ioo 0 1
    let f : ℝ → ℝ := fun t ↦ -(1 / Real.sqrt 2) * t + 2
    IsOpen I ∧ I.Nonempty ∧ ContDiffOn ℝ ∞ f I ∧ (∀ t ∈ I, 0 < f t) ∧
      (∀ t ∈ I, ∀ θ : ℝ,
        IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
          (WithLp.toLp 2 ![t, θ])) ∧
      (¬ ∃ c : ℝ, ∀ t ∈ I, f t = (1 / Real.sqrt 2) * t + c) ∧
      (¬ ∃ a d : ℝ, IsClaimedPaperRevCurve f I a d) := by
  intro I f
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one hsq2_pos]
    exact hsq2_gt
  have hpos : ∀ t ∈ I, 0 < f t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hmul : (1 / Real.sqrt 2) * t < 1 := by nlinarith
    change 0 < -(1 / Real.sqrt 2) * t + 2
    linarith
  have hc1_sq : (-(1 / Real.sqrt 2)) ^ 2 = 1 / 2 := by
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsmooth : ContDiffOn ℝ ∞ f I :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  have hmin : ∀ t ∈ I, ∀ θ : ℝ,
      IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
        (WithLp.toLp 2 ![t, θ]) := by
    intro t ht θ
    exact isShenMinimalImmersionAt_revImmersion_cone hb.ne' hc1_sq (hpos t ht)
  refine ⟨isOpen_Ioo, ⟨1 / 2, by norm_num [I]⟩, hsmooth, hpos, hmin, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := hc (1 / 4) (by norm_num [I])
    have h2 := hc (3 / 4) (by norm_num [I])
    have hsub : f (3 / 4) - f (1 / 4) = (1 / Real.sqrt 2) * (3 / 4 - 1 / 4) := by linarith
    have hsub' : f (3 / 4) - f (1 / 4) = -(1 / Real.sqrt 2) * (3 / 4 - 1 / 4) := by
      simp only [f]; ring
    have hzero : 1 / Real.sqrt 2 = 0 := by linarith
    exact (div_pos one_pos hsq2_pos).ne' hzero
  · rintro ⟨a, d, hcurve⟩
    exact not_isShenMinimalImmersionAt_of_isClaimedPaperRevCurve hb isOpen_Ioo
      (by norm_num [I] : (1 / 2 : ℝ) ∈ I) (hsmooth.of_le (by simp)) hcurve 0
      (hmin (1 / 2) (by norm_num [I]) 0)

/-- **Standing-Hypothesis Non-Vacuity Witness for Theorem 1.1.** Inhabits all standing hypotheses
of Theorem 1.1 (`0 < b`, nonempty open `I`, smooth strictly positive `f`, immersion, positive `E`,
and Shen minimality) on the positive-slope circular cone `f(t) = (1 / √2) t + 1`. -/
theorem theorem_1_1_standing_hypotheses_nonvacuous :
    ∃ (b : ℝ) (I : Set ℝ) (f : ℝ → ℝ),
      0 < b ∧ IsOpen I ∧ I.Nonempty ∧ ContDiffOn ℝ ∞ f I ∧ (∀ t ∈ I, 0 < f t) ∧
      ∀ t ∈ I, ∀ θ : ℝ,
        IsImmersionAt (revImmersion f) (WithLp.toLp 2 ![t, θ]) ∧
        0 < matsumotoJetE b (jacobianMatrix (revImmersion f) (WithLp.toLp 2 ![t, θ])) ∧
        IsShenMinimalImmersionAt (minkowskiKropina3 b) (revImmersion f)
          (WithLp.toLp 2 ![t, θ]) := by
  let I : Set ℝ := Set.Ioo 0 1
  let f : ℝ → ℝ := fun t ↦ (1 / Real.sqrt 2) * t + 1
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc1_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsmooth : ContDiff ℝ ∞ f := (contDiff_const.mul contDiff_id).add contDiff_const
  have hpos : ∀ t ∈ I, 0 < f t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    change 0 < (1 / Real.sqrt 2) * t + 1
    positivity
  refine ⟨1, I, f, one_pos, isOpen_Ioo, ⟨1 / 2, by norm_num [I]⟩, hsmooth.contDiffOn, hpos, ?_⟩
  intro t ht θ
  have hf_diff : DifferentiableAt ℝ f ((WithLp.toLp 2 ![t, θ] : EuclideanSpace ℝ (Fin 2)) 0) :=
    hsmooth.differentiable (by simp) _
  have hft_pos : 0 < f ((WithLp.toLp 2 ![t, θ] : EuclideanSpace ℝ (Fin 2)) 0) := by
    simpa using hpos t ht
  exact ⟨isImmersionAt_revImmersion hf_diff hft_pos,
    matsumotoJetE_revImmersion_pos one_ne_zero hf_diff hft_pos,
    isShenMinimalImmersionAt_revImmersion_cone one_ne_zero hc1_sq hft_pos⟩

end Theorem11Refutation

end Papers.arxiv_2102_05834
