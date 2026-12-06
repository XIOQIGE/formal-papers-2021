/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A Dynamical approach to
   Quasi-Analytic type Problems", arXiv:2103.16343v2, https://arxiv.org/abs/2103.16343v2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Flatness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Dynamical Definitions for Quasi-Analytic Vanishing Problems

Core definitions for Ali Taghavi, *"A Dynamical Approach to Quasi-Analytic type Problems"*
(`arXiv:2103.16343v2`):

1. **Quasi-analytic classes (`quasianalyticClass`, `IsQuasianalyticClass`)**:
   smooth functions on `[a, b]` satisfying `‖iteratedDerivWithin n f (Icc a b) x‖ ≤ B ^ n * m n`
   for some constant `B > 0`, and the quasi-analyticity property that vanishing of all derivatives
   at a point in `[a, b]` implies identical vanishing on `[a, b]`.
2. **Right-isolated zeros (`IsRightIsolatedZero`)**:
   points `t₀` where `u t₀ = 0` while `u` does not vanish on `(t₀, t₀ + δ]`.
3. **Integral curves, semi-orbits, singularities, and hyperbolic sinks/sources**:
   autonomous integral curves using Mathlib's canonical `IsIntegralCurveOn γ (fun _ ↦ X) I`,
   orbits `orbit`, positive/negative semi-orbits `forwardSemiOrbit`/`negativeSemiOrbit`,
   singularities `IsSingularity`, and spectral hyperbolicity predicates `IsHyperbolicSink` and
   `IsHyperbolicSource` defined via complex eigenvalues of the Jacobian / Fréchet derivative.
4. **Derivational operators, Lyapunov functions, `G.S.` operators, and flatness equivalence**:
   the directional derivative operator `derivationalOp X f x = ∑ i, X x i * ∂ᵢ f(x)`, the
   chain rule along integral curves (`hasDerivAt_comp_integralCurve`), strict Lyapunov functions
   `IsLyapunovFunction`, generalized Stoica (`G.S.`) differential operators `IsGSOperatorAt`, and
   the 1-to-1 flatness equivalence recalls (Eq. (1), `main.tex`, line 61).

## Main declarations

* `Papers.arxiv_2103_16343.quasianalyticClass`,
  `Papers.arxiv_2103_16343.IsQuasianalyticClass`: Carleman-type quasi-analytic classes.
* `Papers.arxiv_2103_16343.IsRightIsolatedZero`: right-isolated zeros on intervals.
* `Papers.arxiv_2103_16343.orbit`, `Papers.arxiv_2103_16343.forwardSemiOrbit`,
  `Papers.arxiv_2103_16343.negativeSemiOrbit`,
  `Papers.arxiv_2103_16343.isIntegralCurveOn_neg_field`: autonomous ODE trajectories and orbits.
* `Papers.arxiv_2103_16343.IsSingularity`, `Papers.arxiv_2103_16343.IsHyperbolicSink`,
  `Papers.arxiv_2103_16343.IsHyperbolicSource`,
  `Papers.arxiv_2103_16343.isHyperbolicSource_iff_neg_isHyperbolicSink`:
  singularities and hyperbolic sinks/sources.
* `Papers.arxiv_2103_16343.derivationalOp`,
  `Papers.arxiv_2103_16343.derivationalOp_eq_fderiv`,
  `Papers.arxiv_2103_16343.hasDerivAt_comp_integralCurve`:
  derivational operator `X.f` and differentiation along integral curves.
* `Papers.arxiv_2103_16343.IsLyapunovFunction`: strict Lyapunov functions around a singularity.
* `Papers.arxiv_2103_16343.IsGSOperatorAt`,
  `Papers.arxiv_2103_16343.isGSOperatorAt_modelSpace_iff`:
  `G.S.` differential operators on smooth manifolds and model-space specialization.
* `Papers.arxiv_2103_16343.isFlatAt_iff_tendsto_div_pow`,
  `Papers.arxiv_2103_16343.isFlatAt_iff_coordinateDeriv_eq_zero`,
  `Papers.arxiv_2103_16343.forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow`:
  flatness equivalence recalls (Eq. (1)).

## Source correspondence

* `main.tex` (`arXiv:2103.16343v2`):
  * Introduction (line 32): `quasianalyticClass`, `IsQuasianalyticClass`.
  * Flatness equivalence Eq. (1) (line 61):
    `isFlatAt_iff_tendsto_div_pow`, `isFlatAt_iff_coordinateDeriv_eq_zero`,
    `forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow`.
  * Section "Backgrounds from Dynamics and Proofs of the main Theorems" (lines 68, 75, 77):
    `orbit`, `forwardSemiOrbit`, `negativeSemiOrbit`, `IsSingularity`, `IsHyperbolicSink`,
    `IsHyperbolicSource`, `derivationalOp`, `IsLyapunovFunction`.
  * Proof of Theorem 1 / Theorem 2 (lines 89, 107): `IsRightIsolatedZero`.
  * Section "Discussions and further Researches" (lines 126, 143): `IsGSOperatorAt`,
    `isGSOperatorAt_modelSpace_iff`, `flatSmoothIcc`.

## Formalization notes

In `main.tex` line 126 (and lines 123, 141, 148), the inequality in the definition of a `G.S.`
operator is misprinted as `|D(f)(x)| ≤ c|x|` instead of `|D(f)(x)| ≤ c|f(x)|` (the same
typographical slip as in the Example on line 47); `IsGSOperatorAt` uses the intended inequality
`|D f x| ≤ c * |f x|`. See `README.md#formalization-notes`.
-/

noncomputable section

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2103_16343

/-! ### 1. Quasi-Analytic Classes and Right-Isolated Zeros -/

/-- The class `C({m_n})` of `C^∞` functions on `[a, b]` whose `n`-th derivatives within `[a, b]`
satisfy `‖iteratedDerivWithin n f (Icc a b) x‖ ≤ B ^ n * m n` on `[a, b]` for some constant `B > 0`
depending on `f`. -/
@[expose, nolint defsWithUnderscore]
def quasianalyticClass (a b : ℝ) (m : ℕ → ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContDiffOn ℝ ∞ f (Icc a b) ∧
    ∃ B > 0, ∀ (n : ℕ) (x : ℝ), x ∈ Icc a b →
      ‖iteratedDerivWithin n f (Icc a b) x‖ ≤ B ^ n * m n}

@[simp]
lemma mem_quasianalyticClass_iff {a b : ℝ} {m : ℕ → ℝ} {f : ℝ → ℝ} :
    f ∈ quasianalyticClass a b m ↔
      ContDiffOn ℝ ∞ f (Icc a b) ∧
        ∃ B > 0, ∀ (n : ℕ) (x : ℝ), x ∈ Icc a b →
          ‖iteratedDerivWithin n f (Icc a b) x‖ ≤ B ^ n * m n :=
  Iff.rfl

/-- A weight sequence `m : ℕ → ℝ` defines a **quasi-analytic class** on `[a, b]` if every
function `f ∈ C({m_n})` with `iteratedDerivWithin n f (Icc a b) x₀ = 0` for all `n : ℕ` at some
`x₀ ∈ [a, b]` vanishes identically on `[a, b]`. -/
@[expose, nolint defsWithUnderscore]
def IsQuasianalyticClass (a b : ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ f ∈ quasianalyticClass a b m, ∀ x₀ ∈ Icc a b,
    (∀ n : ℕ, iteratedDerivWithin n f (Icc a b) x₀ = 0) → EqOn f 0 (Icc a b)

lemma isQuasianalyticClass_def (a b : ℝ) (m : ℕ → ℝ) :
    IsQuasianalyticClass a b m ↔
      ∀ f ∈ quasianalyticClass a b m, ∀ x₀ ∈ Icc a b,
        (∀ n : ℕ, iteratedDerivWithin n f (Icc a b) x₀ = 0) → EqOn f 0 (Icc a b) :=
  Iff.rfl

/-- A point `t₀` is a **right-isolated zero** of `u : ℝ → ℝ` on `I` if `t₀ ∈ I`, `u t₀ = 0`, and
there exists `δ > 0` such that `(t₀, t₀ + δ] ⊆ I` and `u t ≠ 0` for all `t ∈ (t₀, t₀ + δ]`. -/
@[expose, nolint defsWithUnderscore]
def IsRightIsolatedZero (u : ℝ → ℝ) (I : Set ℝ) (t₀ : ℝ) : Prop :=
  t₀ ∈ I ∧ u t₀ = 0 ∧ ∃ δ > 0, Ioc t₀ (t₀ + δ) ⊆ I ∧ ∀ t ∈ Ioc t₀ (t₀ + δ), u t ≠ 0

lemma isRightIsolatedZero_def (u : ℝ → ℝ) (I : Set ℝ) (t₀ : ℝ) :
    IsRightIsolatedZero u I t₀ ↔
      t₀ ∈ I ∧ u t₀ = 0 ∧ ∃ δ > 0, Ioc t₀ (t₀ + δ) ⊆ I ∧ ∀ t ∈ Ioc t₀ (t₀ + δ), u t ≠ 0 :=
  Iff.rfl

/-! ### 2. Vector Fields, Integral Curves, Orbits, and Hyperbolic Singularities -/

section Singularity

variable {E : Type*}

/-- A point `a : E` is a **singularity** (equilibrium) of `X : E → E` if `X a = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsSingularity [Zero E] (X : E → E) (a : E) : Prop :=
  X a = 0

@[simp, grind =]
lemma isSingularity_iff [Zero E] (X : E → E) (a : E) : IsSingularity X a ↔ X a = 0 :=
  Iff.rfl

/-- The **orbit** of a trajectory `γ` over a time domain `I`. -/
@[expose, nolint defsWithUnderscore]
def orbit (γ : ℝ → E) (I : Set ℝ) : Set E :=
  γ '' I

@[simp]
lemma mem_orbit_iff {γ : ℝ → E} {I : Set ℝ} {x : E} :
    x ∈ orbit γ I ↔ ∃ t ∈ I, γ t = x :=
  Iff.rfl

/-- The **positive semi-orbit** `{γ t | t ∈ I ∧ 0 ≤ t}` of a trajectory `γ` over `I`. -/
@[expose, nolint defsWithUnderscore]
def forwardSemiOrbit (γ : ℝ → E) (I : Set ℝ) : Set E :=
  γ '' (I ∩ Ici 0)

@[simp]
lemma mem_forwardSemiOrbit_iff {γ : ℝ → E} {I : Set ℝ} {x : E} :
    x ∈ forwardSemiOrbit γ I ↔ ∃ t ∈ I, 0 ≤ t ∧ γ t = x := by
  simp [forwardSemiOrbit, and_assoc]

/-- The **negative semi-orbit** `{γ t | t ∈ I ∧ t ≤ 0}` of a trajectory `γ` over `I`. -/
@[expose, nolint defsWithUnderscore]
def negativeSemiOrbit (γ : ℝ → E) (I : Set ℝ) : Set E :=
  γ '' (I ∩ Iic 0)

@[simp]
lemma mem_negativeSemiOrbit_iff {γ : ℝ → E} {I : Set ℝ} {x : E} :
    x ∈ negativeSemiOrbit γ I ↔ ∃ t ∈ I, t ≤ 0 ∧ γ t = x := by
  simp [negativeSemiOrbit, and_assoc]

end Singularity

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time reversal turns an integral curve `γ` of the autonomous vector field `X` on `I`
into an integral curve `t ↦ γ (-t)` of `-X` on `Neg.neg ⁻¹' I`. -/
theorem isIntegralCurveOn_neg_field {X : E → E} {γ : ℝ → E} {I : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X) I) :
    IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ ↦ -X) (Neg.neg ⁻¹' I) := by
  intro t ht
  have hmap : MapsTo Neg.neg (Neg.neg ⁻¹' I) I := fun _ hs ↦ hs
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ γ (-s)) ((-1 : ℝ) • X (γ (-t))) (Neg.neg ⁻¹' I) t :=
    (hγ (-t) ht).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmap
  simpa only [neg_smul, one_smul, Pi.neg_apply] using h1

/-- A singularity `a : E` of `X : E → E` is a **hyperbolic sink** if `X` is differentiable at `a`,
`X a = 0`, and every complex eigenvalue `μ` of the complexified Fréchet derivative
`(fderiv ℝ X a).toLinearMap.baseChange ℂ` satisfies `μ.re < 0`. -/
@[expose, nolint defsWithUnderscore]
def IsHyperbolicSink (X : E → E) (a : E) : Prop :=
  DifferentiableAt ℝ X a ∧ IsSingularity X a ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue ((fderiv ℝ X a).toLinearMap.baseChange ℂ) μ → μ.re < 0

/-- A singularity `a : E` of `X : E → E` is a **hyperbolic source** if `X` is differentiable at `a`,
`X a = 0`, and every complex eigenvalue `μ` of the complexified Fréchet derivative
`(fderiv ℝ X a).toLinearMap.baseChange ℂ` satisfies `0 < μ.re`. -/
@[expose, nolint defsWithUnderscore]
def IsHyperbolicSource (X : E → E) (a : E) : Prop :=
  DifferentiableAt ℝ X a ∧ IsSingularity X a ∧
    ∀ μ : ℂ, Module.End.HasEigenvalue ((fderiv ℝ X a).toLinearMap.baseChange ℂ) μ → 0 < μ.re

lemma isHyperbolicSink_def (X : E → E) (a : E) :
    IsHyperbolicSink X a ↔
      DifferentiableAt ℝ X a ∧ IsSingularity X a ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue ((fderiv ℝ X a).toLinearMap.baseChange ℂ) μ → μ.re < 0 :=
  Iff.rfl

lemma isHyperbolicSource_def (X : E → E) (a : E) :
    IsHyperbolicSource X a ↔
      DifferentiableAt ℝ X a ∧ IsSingularity X a ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue ((fderiv ℝ X a).toLinearMap.baseChange ℂ) μ → 0 < μ.re :=
  Iff.rfl

/-- A singularity `a` is a hyperbolic source for `X` if and only if it is a hyperbolic sink for
`-X`. -/
theorem isHyperbolicSource_iff_neg_isHyperbolicSink (X : E → E) (a : E) :
    IsHyperbolicSource X a ↔ IsHyperbolicSink (-X) a := by
  have hdiff : DifferentiableAt ℝ (-X) a ↔ DifferentiableAt ℝ X a :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have hsing : IsSingularity (-X) a ↔ IsSingularity X a := by
    simp [IsSingularity]
  have hfderiv : fderiv ℝ (-X) a = -(fderiv ℝ X a) := fderiv_neg
  have hbase : ((-fderiv ℝ X a).toLinearMap).baseChange ℂ =
      -((fderiv ℝ X a).toLinearMap.baseChange ℂ) := by
    ext v
    simp [LinearMap.baseChange, TensorProduct.tmul_neg]
  constructor
  · rintro ⟨hd, hs, heig⟩
    refine ⟨hdiff.mpr hd, hsing.mpr hs, fun μ hμ ↦ ?_⟩
    rw [hfderiv, hbase] at hμ
    have hμ' : Module.End.HasEigenvalue ((fderiv ℝ X a).toLinearMap.baseChange ℂ) (-μ) := by
      rw [Module.End.hasEigenvalue_iff] at hμ ⊢
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      rw [ne_eq, Submodule.eq_bot_iff]
      push Not
      refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
      have hv_neg : -(((fderiv ℝ X a).toLinearMap.baseChange ℂ) v) = μ • v := by
        simpa using hv_mem
      calc ((fderiv ℝ X a).toLinearMap.baseChange ℂ) v =
          -(-(((fderiv ℝ X a).toLinearMap.baseChange ℂ) v)) := (neg_neg _).symm
        _ = -(μ • v) := by rw [hv_neg]
        _ = (-μ) • v := by rw [neg_smul]
    have hpos := heig (-μ) hμ'
    simp only [Complex.neg_re] at hpos
    linarith
  · rintro ⟨hd, hs, heig⟩
    refine ⟨hdiff.mp hd, hsing.mp hs, fun μ hμ ↦ ?_⟩
    have hμ' : Module.End.HasEigenvalue ((fderiv ℝ (-X) a).toLinearMap.baseChange ℂ) (-μ) := by
      rw [hfderiv, hbase, Module.End.hasEigenvalue_iff]
      rw [Module.End.hasEigenvalue_iff] at hμ
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      rw [ne_eq, Submodule.eq_bot_iff]
      push Not
      refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
      simp [hv_mem, neg_smul]
    have hneg := heig (-μ) hμ'
    simp only [Complex.neg_re] at hneg
    linarith

end VectorField

/-! ### 3. Euclidean Jacobian Matrix Eigenvalues, Derivational Operator, Lyapunov & `G.S.` -/

section Euclidean

variable {n : ℕ}

/-- The Jacobian matrix `Jh(a) : Matrix (Fin n) (Fin n) ℝ` of `h : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)` at `a`, represented in the standard orthonormal basis. -/
@[expose, nolint defsWithUnderscore]
def jacobianMatrix (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ h a).toLinearMap

lemma jacobianMatrix_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix h a =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ h a).toLinearMap :=
  rfl

/-- Complex eigenvalues of the Jacobian matrix `Jh(a)` coincide with complex eigenvalues of the
complexified Fréchet derivative `(fderiv ℝ h a).toLinearMap.baseChange ℂ`. -/
theorem hasEigenvalue_jacobianMatrix_iff
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (μ : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((jacobianMatrix h a).map (algebraMap ℝ ℂ))) μ ↔
      Module.End.HasEigenvalue ((fderiv ℝ h a).toLinearMap.baseChange ℂ) μ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let coord (i : Fin n) : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℂ] ℂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : ℂ ↦
          { toFun := fun x ↦ c * (b.repr x i : ℂ)
            map_add' := fun x y ↦ by simp [mul_add]
            map_smul' := fun r x ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
                RingHom.id_apply, Complex.real_smul]
              ring }
        map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul]
        map_smul' := fun c₁ c₂ ↦ by
          ext x
          simp only [smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply]
          ring }
  let φ : (Fin n → ℂ) ≃ₗ[ℂ] (ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun v ↦ ∑ j : Fin n, v j ⊗ₜ[ℝ] b j
      map_add' := fun v w ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp [TensorProduct.smul_tmul', Finset.smul_sum]
      invFun := fun w i ↦ coord i w
      left_inv := fun v ↦ by
        ext i
        simp [coord, b.repr_self, Finsupp.single_apply, apply_ite]
      right_inv := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul c x =>
          have hx : x = ∑ j : Fin n, b.repr x j • b j := (b.sum_repr x).symm
          calc ∑ j : Fin n, (coord j (c ⊗ₜ[ℝ] x)) ⊗ₜ[ℝ] b j
              = ∑ j : Fin n, c ⊗ₜ[ℝ] (b.repr x j • b j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [coord, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
                  AddHom.coe_mk, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  Complex.real_smul]
                rw [mul_comm]
            _ = c ⊗ₜ[ℝ] (∑ j : Fin n, b.repr x j • b j) := (TensorProduct.tmul_sum _ _ _).symm
            _ = c ⊗ₜ[ℝ] x := by rw [← hx]
        | add x y ihx ihy =>
          simp [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ihx, ihy] }
  have hcomm : ∀ v : Fin n → ℂ,
      ((fderiv ℝ h a).toLinearMap.baseChange ℂ) (φ v) =
        φ (Matrix.toLin' ((jacobianMatrix h a).map (algebraMap ℝ ℂ)) v) := by
    intro v
    have hterm : ∀ j : Fin n,
        ((fderiv ℝ h a).toLinearMap.baseChange ℂ) (v j ⊗ₜ[ℝ] b j) =
          ∑ i : Fin n, (v j * (jacobianMatrix h a i j : ℂ)) ⊗ₜ[ℝ] b i := by
      intro j
      rw [LinearMap.baseChange_tmul]
      have hbj : (fderiv ℝ h a).toLinearMap (b j) = ∑ i : Fin n, jacobianMatrix h a i j • b i := by
        have hrepr := (b.sum_repr ((fderiv ℝ h a).toLinearMap (b j))).symm
        convert hrepr using 2 with i
        simp [jacobianMatrix, LinearMap.toMatrix_apply, b]
      rw [hbj, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, mul_comm]
    calc ((fderiv ℝ h a).toLinearMap.baseChange ℂ) (φ v)
        = ∑ j : Fin n, ((fderiv ℝ h a).toLinearMap.baseChange ℂ) (v j ⊗ₜ[ℝ] b j) := by
          simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      _ = ∑ j : Fin n, ∑ i : Fin n, (v j * (jacobianMatrix h a i j : ℂ)) ⊗ₜ[ℝ] b i :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ i : Fin n, ∑ j : Fin n, (v j * (jacobianMatrix h a i j : ℂ)) ⊗ₜ[ℝ] b i :=
          Finset.sum_comm
      _ = φ (Matrix.toLin' ((jacobianMatrix h a).map (algebraMap ℝ ℂ)) v) := by
          simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← TensorProduct.sum_tmul]
          congr 1
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro hμ
    rw [Module.End.hasEigenvalue_iff] at hμ ⊢
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    rw [ne_eq, Submodule.eq_bot_iff]
    push Not
    refine ⟨φ v, Module.End.mem_eigenspace_iff.mpr ?_,
      fun h0 ↦ hv_ne (φ.injective (by simpa using h0))⟩
    rw [hcomm, hv_mem, map_smul]
  · intro hμ
    rw [Module.End.hasEigenvalue_iff] at hμ ⊢
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hw_mem
    rw [ne_eq, Submodule.eq_bot_iff]
    push Not
    refine ⟨φ.symm w, Module.End.mem_eigenspace_iff.mpr ?_,
      fun h0 ↦ hw_ne (φ.symm.injective (by simpa using h0))⟩
    apply φ.injective
    rw [← hcomm, φ.apply_symm_apply, hw_mem, map_smul, φ.apply_symm_apply]

/-- The **derivational operator** `(X.f)(x) = ∑ i : Fin n, X x i * ∂ᵢ f(x)` associated to a
vector field `X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` acting on
`f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def derivationalOp (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, X x i * fderiv ℝ f x (EuclideanSpace.single i 1)

lemma derivationalOp_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    derivationalOp X f x = ∑ i : Fin n, X x i * fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

/-- At any point `x`, `(X.f)(x)` equals the Fréchet derivative `fderiv ℝ f x (X x)`. -/
theorem derivationalOp_eq_fderiv (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    derivationalOp X f x = fderiv ℝ f x (X x) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hx : X x = ∑ i : Fin n, X x i • EuclideanSpace.single i (1 : ℝ) := by
    have hb := (b.sum_repr (X x)).symm
    simpa [b, EuclideanSpace.basisFun_apply] using hb
  rw [derivationalOp]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **Chain rule along integral curves (within `I`)**: if `γ` is an integral curve of `X` on `I`
and `f` is differentiable at `γ t` (`t ∈ I`), then `(f ∘ γ)` has derivative `(X.f)(γ t)` within
`I` at `t`. -/
theorem hasDerivWithinAt_comp_integralCurve
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X) I) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} (ht : t ∈ I) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivWithinAt (fun s ↦ f (γ s)) (derivationalOp X f (γ t)) I t := by
  rw [derivationalOp_eq_fderiv]
  exact hf.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)

/-- **Chain rule along integral curves**: if `γ` is an integral curve of `X` on `I`, `I ∈ 𝓝 t`,
and `f` is differentiable at `γ t`, then `(f ∘ γ)'(t) = (X.f)(γ t)`. -/
theorem hasDerivAt_comp_integralCurve
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X) I) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {t : ℝ} (ht : I ∈ 𝓝 t) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun s ↦ f (γ s)) (derivationalOp X f (γ t)) t := by
  rw [derivationalOp_eq_fderiv]
  exact hf.hasFDerivAt.comp_hasDerivAt t (hγ.isIntegralCurveAt ht).hasDerivAt

/-- For the radial potential `L(x) = ‖x‖ ^ 2`, `(X.L)(x) = 2 * ⟪X x, x⟫`. -/
theorem derivationalOp_norm_sq
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    derivationalOp X (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = 2 * ⟪X x, x⟫ := by
  rw [derivationalOp_eq_fderiv]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) = fun y ↦ ∑ i : Fin n, y i ^ 2 := by
    ext y
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, y i ^ 2)
      (∑ i : Fin n, (2 * x i) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_pow 2 (x i)).congr_deriv
      (show (2 : ℕ) * x i ^ (2 - 1) = 2 * x i by norm_num)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [heq, hf.fderiv, PiLp.inner_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- A function `V : EuclideanSpace ℝ (Fin n) → ℝ` is a **strict Lyapunov function** for `X` on
an open neighborhood `U` of a singularity `a ∈ U` if `X a = 0`, `V` is `C^1` on `U`, `V` attains
a strict minimum at `a` on `U`, and `(X.V)(x) < 0` for all `x ∈ U \ {a}`. -/
@[expose, nolint defsWithUnderscore]
def IsLyapunovFunction (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen U ∧ a ∈ U ∧ IsSingularity X a ∧ ContDiffOn ℝ 1 V U ∧
    (∀ x ∈ U, x ≠ a → V a < V x) ∧ (∀ x ∈ U, x ≠ a → derivationalOp X V x < 0)

lemma isLyapunovFunction_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) :
    IsLyapunovFunction X V U a ↔
      IsOpen U ∧ a ∈ U ∧ IsSingularity X a ∧ ContDiffOn ℝ 1 V U ∧
        (∀ x ∈ U, x ≠ a → V a < V x) ∧ (∀ x ∈ U, x ≠ a → derivationalOp X V x < 0) :=
  Iff.rfl

/-- A differential operator `D` on real-valued functions on a manifold `M` (modeled on a normed
space `E` via `I : ModelWithCorners ℝ E H` and `[ChartedSpace H M]`) is a **`G.S.` operator at
`p : M`** if every function `f : M → ℝ` that is smooth and flat at `p` in the local chart
`extChartAt I p` and satisfies `∀ᶠ x in 𝓝 p, |D f x| ≤ c * |f x|` for some `c : ℝ` vanishes
identically on a neighborhood of `p`. -/
@[expose, nolint defsWithUnderscore]
def IsGSOperatorAt
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    (D : (M → ℝ) → (M → ℝ)) (p : M) : Prop :=
  ∀ (f : M → ℝ) (c : ℝ),
    ContDiff.IsFlatAt (f ∘ (extChartAt I p).symm) (extChartAt I p p) →
    (∀ᶠ x in 𝓝 p, |D f x| ≤ c * |f x|) →
    f =ᶠ[𝓝 p] 0

lemma isGSOperatorAt_def
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    (D : (M → ℝ) → (M → ℝ)) (p : M) :
    IsGSOperatorAt I D p ↔
      ∀ (f : M → ℝ) (c : ℝ),
        ContDiff.IsFlatAt (f ∘ (extChartAt I p).symm) (extChartAt I p p) →
        (∀ᶠ x in 𝓝 p, |D f x| ≤ c * |f x|) →
        f =ᶠ[𝓝 p] 0 :=
  Iff.rfl

/-- On a normed space `E` (such as `EuclideanSpace ℝ (Fin n)`) with its canonical manifold
structure `𝓘(ℝ, E)`, `IsGSOperatorAt 𝓘(ℝ, E) D p` reduces to Euclidean flatness
`ContDiff.IsFlatAt f p`. -/
theorem isGSOperatorAt_modelSpace_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (E → ℝ) → (E → ℝ)) (p : E) :
    IsGSOperatorAt 𝓘(ℝ, E) D p ↔
      ∀ (f : E → ℝ) (c : ℝ),
        ContDiff.IsFlatAt f p → (∀ᶠ x in 𝓝 p, |D f x| ≤ c * |f x|) → f =ᶠ[𝓝 p] 0 := by
  simp [IsGSOperatorAt]

/-! ### 4. Flatness Equivalences (Eq. (1), `main.tex`, line 61) -/

/-- **Flatness equivalence (Eq. (1), `main.tex`, line 61)**: a function
`f : EuclideanSpace ℝ (Fin n) → ℝ` is flat at `0` (`ContDiff.IsFlatAt f 0`) if and only if it is
`C^∞` at `0`, `f 0 = 0`, and `|f x| / ‖x‖ ^ k → 0` as `x → 0` (`x ≠ 0`) for every `k : ℕ`. -/
theorem isFlatAt_iff_tendsto_div_pow (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ContDiff.IsFlatAt f 0 ↔
      ContDiffAt ℝ ∞ f 0 ∧ f 0 = 0 ∧
        ∀ k : ℕ, Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ |f x| / ‖x‖ ^ k) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    simpa [sub_zero, Real.norm_eq_abs] using
      hf.1.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mp hf.2
  · rintro ⟨hcd, hf0, hlim⟩
    refine ⟨hcd, hcd.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mpr ?_⟩
    simpa [sub_zero, Real.norm_eq_abs] using And.intro hf0 hlim

/-- **Partial-derivative characterization of flatness (`main.tex`, line 61)**: a function
`f : EuclideanSpace ℝ (Fin n) → ℝ` is flat at `0` if and only if it is `C^∞` at `0` and all
iterated coordinate partial derivatives at `0` vanish. -/
theorem isFlatAt_iff_coordinateDeriv_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ContDiff.IsFlatAt f 0 ↔
      ContDiffAt ℝ ∞ f 0 ∧ ∀ α : List (Fin n), TauCeti.coordinateDeriv α f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.1.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero.mp hf.2⟩
  · rintro ⟨hcd, hcoord⟩
    exact ⟨hcd, hcd.forall_iteratedFDeriv_eq_zero_iff_coordinateDeriv_eq_zero.mpr hcoord⟩

/-- **Equivalence Eq. (1) (`main.tex`, line 61)**: for `f` smooth at `0`, all
iterated coordinate partial derivatives at `0` vanish if and only if `f 0 = 0` and
`|f x| / ‖x‖ ^ k → 0` as `x → 0` (`x ≠ 0`) for every `k : ℕ`. -/
theorem forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    (∀ α : List (Fin n), TauCeti.coordinateDeriv α f 0 = 0) ↔
      f 0 = 0 ∧
        ∀ k : ℕ, Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ |f x| / ‖x‖ ^ k) (𝓝[≠] 0) (𝓝 0) := by
  simpa [sub_zero, Real.norm_eq_abs] using hf.forall_coordinateDeriv_eq_zero_iff_tendsto_div_pow

end Euclidean

/-- The space `V = {f ∈ C^∞([0, 1]) | f is flat at 0}` considered in Remark 2 of
`arXiv:2103.16343v2` (line 143). -/
@[expose, nolint defsWithUnderscore]
def flatSmoothIcc : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ContDiffOn ℝ ∞ f (Icc 0 1) ∧
    ∀ n : ℕ, iteratedDerivWithin n f (Icc 0 1) 0 = 0}

@[simp]
lemma mem_flatSmoothIcc_iff {f : ℝ → ℝ} :
    f ∈ flatSmoothIcc ↔
      ContDiffOn ℝ ∞ f (Icc 0 1) ∧ ∀ n : ℕ, iteratedDerivWithin n f (Icc 0 1) 0 = 0 :=
  Iff.rfl

end Papers.arxiv_2103_16343

end
