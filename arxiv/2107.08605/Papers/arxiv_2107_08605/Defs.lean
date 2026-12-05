module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.WaveFront.Defs
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Evolutoids, Singular Evolutoids Sets, and Extended Evolutoids Fronts

This module defines the shared geometric objects and predicates for the formalization of
Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front*
(`arXiv:2107.08605`), built on the canonical Euclidean planar curve API
(`PaperLib.Geometry.Euclidean.PlanarCurve`), wave-front API (`PaperLib.Geometry.WaveFront`),
and parametric surface curvature API
(`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic`).

## Main declarations

- Planar curve singularities and curvature points: `IsRegularAt`, `IsUnitSpeedAt`, `IsCuspAt`,
  `IsAtMostCuspAt`, `radiusOfCurvature`, `IsInflectionAt`, `IsUndulationAt`,
  `IsInflectionOrUndulationAt`, `IsNonDegenerateInflectionAt`, `HasFiniteOrderCurvatureZeroAt`.
- Evolutoids: `evolutoidLine`, `evolutoid`, `IsAsymptoteAt`.
- Hedgehogs and support functions: `hedgehogTangent`, `hedgehogNormal`, `hedgehogCurve`,
  `hedgehogRadius`, `evolutoidSupport`, `orientedArea`, `hedgehogPeriod`, `IsKHedgehog`,
  `IsGenericHedgehog`.
- Singular evolutoids sets: `singularEvolutoidsSet`, `sesParam`, `sesParamRational`.
- Extended evolutoids fronts and wave-front curvature invariants: `extProj`, `hedgehogEvolutoid`,
  `eefMap`, `eefNormal`, `eefFrontSet`, `eefCurveFront`, `eefSingAlpha`, `eefSingCurve`,
  `frontGeodesicCurvature`, `frontSingularCurvature`.

## Source correspondence

- `Z_SES_and_EEF_2021.tex` Section 2 (``, ``,
  ``, ``, ``).
- `Z_SES_and_EEF_2021.tex` Section 3 (``, ``).
- `Z_SES_and_EEF_2021.tex` Section 4 (extended evolutoids front definition,
  ``, geodesic/singular/Gaussian curvature definitions).

## Formalization Notes

None in the core definitions; statement discrepancies in downstream results are documented in
`README.md#formalization-notes`.
-/

public section

open Filter Topology MeasureTheory
open scoped ContDiff Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

/-! ### Section 1: Planar Curves, Singularities, and Inflection/Undulation Points -/

section PlanarCurveNotions

/-- A parameterized planar curve `f : ℝ → EuclideanSpace ℝ (Fin 2)` is **regular** at `s` if its
velocity vector `deriv f s` does not vanish. -/
def IsRegularAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  deriv f s ≠ 0

@[simp, grind =]
theorem isRegularAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsRegularAt f s ↔ deriv f s ≠ 0 := by rfl

/-- A parameterized planar curve `f` has **unit speed** (arc-length parameterization) at `s` if
`‖deriv f s‖ = 1`. -/
def IsUnitSpeedAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  ‖deriv f s‖ = 1

@[simp, grind =]
theorem isUnitSpeedAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsUnitSpeedAt f s ↔ ‖deriv f s‖ = 1 := by rfl

/-- Unit speed implies regularity. -/
theorem IsUnitSpeedAt.isRegularAt {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : IsUnitSpeedAt f s) : IsRegularAt f s := by
  intro h0
  rw [isUnitSpeedAt_iff, h0, norm_zero] at h
  norm_num at h

/-- A singular point `f s` is an **ordinary cusp** if `f'(s) = 0` and the vectors `f''(s)` and
`f'''(s)` are linearly independent, equivalently `planarCross (f''(s)) (f'''(s)) ≠ 0`. -/
def IsCuspAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  deriv f s = 0 ∧
    EuclideanGeometry.planarCross (iteratedDeriv 2 f s) (iteratedDeriv 3 f s) ≠ 0

@[simp, grind =]
theorem isCuspAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsCuspAt f s ↔
      deriv f s = 0 ∧
        EuclideanGeometry.planarCross (iteratedDeriv 2 f s) (iteratedDeriv 3 f s) ≠ 0 := by rfl

/-- The cross-product condition in `IsCuspAt` is equivalent to linear independence of
`iteratedDeriv 2 f s` and `iteratedDeriv 3 f s`. -/
theorem planarCross_ne_zero_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  constructor
  · intro hne
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hg
      simpa [Fin.sum_univ_two] using this
    have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hg
      simpa [Fin.sum_univ_two] using this
    have hcross : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
      simpa [EuclideanGeometry.planarCross_def] using hne
    fin_cases i
    · have : g 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        calc g 0 * (u 0 * v 1 - u 1 * v 0)
            = (g 0 * u 0 + g 1 * v 0) * v 1 - (g 0 * u 1 + g 1 * v 1) * v 0 := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp this).resolve_right hcross
    · have : g 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        calc g 1 * (u 0 * v 1 - u 1 * v 0)
            = u 0 * (g 0 * u 1 + g 1 * v 1) - u 1 * (g 0 * u 0 + g 1 * v 0) := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp this).resolve_right hcross
  · intro hli hzero
    have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by
      simpa [EuclideanGeometry.planarCross_def] using hzero
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · have hu : u = 0 := by ext i; fin_cases i <;> assumption
        have h := hli ![1, 0] (by simp [Fin.sum_univ_two, hu]) 0
        norm_num at h
      · have hv0 : v 0 = 0 := by
          have hdet' : u 0 * v 1 - u 1 * v 0 = 0 := hdet
          rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet'
          exact (mul_eq_zero.mp hdet').resolve_left hu1
        have h := hli ![v 1, -u 1] (by
          ext i; fin_cases i
          · simp [Fin.sum_univ_two, hu0, hv0]
          · simp [Fin.sum_univ_two]; ring) 1
        simp [hu1] at h
    · have h := hli ![v 0, -u 0] (by
        ext i; fin_cases i
        · simp [Fin.sum_univ_two]; ring
        · simp [Fin.sum_univ_two]; linarith) 1
      simp [hu0] at h

/-- A curve has **at most cusp singularities** at `s` if it is either regular or has a cusp
at `s`. -/
def IsAtMostCuspAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  IsRegularAt f s ∨ IsCuspAt f s

@[simp, grind =]
theorem isAtMostCuspAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsAtMostCuspAt f s ↔ IsRegularAt f s ∨ IsCuspAt f s := by rfl

/-- The **radius of curvature** $\rho_C(s) = \kappa_C(s)^{-1}$ of a planar curve `f` at `s`.
Uses Lean's convention `0⁻¹ = 0` when curvature vanishes; theorems guard with
`planarSignedCurvature f s ≠ 0`. -/
noncomputable def radiusOfCurvature (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (EuclideanGeometry.planarSignedCurvature f s)⁻¹

/-- Definitional unfolding of `radiusOfCurvature`. -/
theorem radiusOfCurvature_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    radiusOfCurvature f s = (EuclideanGeometry.planarSignedCurvature f s)⁻¹ := by rfl

/-- A regular point `f s` is an **inflection point** if the signed curvature vanishes at `s` and
takes opposite signs on the two punctured half-neighborhoods of `s`. -/
def IsInflectionAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0 ∧
    ((∀ᶠ t in 𝓝[<] s, EuclideanGeometry.planarSignedCurvature f t < 0) ∧
      (∀ᶠ t in 𝓝[>] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∨
     (∀ᶠ t in 𝓝[<] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∧
      (∀ᶠ t in 𝓝[>] s, EuclideanGeometry.planarSignedCurvature f t < 0))

/-- Definitional unfolding of `IsInflectionAt`. -/
theorem isInflectionAt_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsInflectionAt f s ↔
      IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0 ∧
        ((∀ᶠ t in 𝓝[<] s, EuclideanGeometry.planarSignedCurvature f t < 0) ∧
          (∀ᶠ t in 𝓝[>] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∨
         (∀ᶠ t in 𝓝[<] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∧
          (∀ᶠ t in 𝓝[>] s, EuclideanGeometry.planarSignedCurvature f t < 0)) := by rfl

/-- A regular point `f s` is an **undulation point** if the signed curvature vanishes at `s` and
has constant nonzero sign in a punctured neighborhood of `s`. -/
def IsUndulationAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0 ∧
    ((∀ᶠ t in 𝓝[≠] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∨
     (∀ᶠ t in 𝓝[≠] s, EuclideanGeometry.planarSignedCurvature f t < 0))

/-- Definitional unfolding of `IsUndulationAt`. -/
theorem isUndulationAt_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsUndulationAt f s ↔
      IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0 ∧
        ((∀ᶠ t in 𝓝[≠] s, 0 < EuclideanGeometry.planarSignedCurvature f t) ∨
         (∀ᶠ t in 𝓝[≠] s, EuclideanGeometry.planarSignedCurvature f t < 0)) := by rfl

/-- A regular point `f s` is an **inflection or undulation point** (zero-curvature regular point)
if `f'(s) ≠ 0` and `planarSignedCurvature f s = 0`. -/
def IsInflectionOrUndulationAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0

@[simp, grind =]
theorem isInflectionOrUndulationAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsInflectionOrUndulationAt f s ↔
      IsRegularAt f s ∧ EuclideanGeometry.planarSignedCurvature f s = 0 := by rfl

theorem IsInflectionAt.isInflectionOrUndulationAt {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : IsInflectionAt f s) : IsInflectionOrUndulationAt f s := ⟨h.1, h.2.1⟩

theorem IsUndulationAt.isInflectionOrUndulationAt {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h : IsUndulationAt f s) : IsInflectionOrUndulationAt f s := ⟨h.1, h.2.1⟩

/-- A regular point `f s` is a **non-degenerate inflection point** if
`det(f'(s), f''(s)) = 0` and `det(f'(s), f'''(s)) ≠ 0`. -/
def IsNonDegenerateInflectionAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  IsRegularAt f s ∧
    EuclideanGeometry.planarCross (deriv f s) (iteratedDeriv 2 f s) = 0 ∧
    EuclideanGeometry.planarCross (deriv f s) (iteratedDeriv 3 f s) ≠ 0

@[simp, grind =]
theorem isNonDegenerateInflectionAt_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IsNonDegenerateInflectionAt f s ↔
      IsRegularAt f s ∧
        EuclideanGeometry.planarCross (deriv f s) (iteratedDeriv 2 f s) = 0 ∧
        EuclideanGeometry.planarCross (deriv f s) (iteratedDeriv 3 f s) ≠ 0 := by rfl

/-- The curvature of `f` vanishes to **finite order** at `s` if some derivative of order
`m ≥ 1` of `planarSignedCurvature f` is nonzero at `s`. -/
def HasFiniteOrderCurvatureZeroAt (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : Prop :=
  EuclideanGeometry.planarSignedCurvature f s = 0 ∧
    ∃ m : ℕ, 1 ≤ m ∧ iteratedDeriv m (EuclideanGeometry.planarSignedCurvature f) s ≠ 0

/-- Definitional unfolding of `HasFiniteOrderCurvatureZeroAt`. -/
theorem hasFiniteOrderCurvatureZeroAt_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasFiniteOrderCurvatureZeroAt f s ↔
      EuclideanGeometry.planarSignedCurvature f s = 0 ∧
        ∃ m : ℕ, 1 ≤ m ∧ iteratedDeriv m (EuclideanGeometry.planarSignedCurvature f) s ≠ 0 := by
  rfl

end PlanarCurveNotions

/-! ### Section 2: Evolutoids and Asymptotes -/

section Evolutoids

/-- The line $\ell_{\alpha, s}$ obtained by rotating the tangent line of `f` at `f s`
counterclockwise by angle `α` around `f s`. -/
noncomputable def evolutoidLine (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ,
    x = f s + t • EuclideanGeometry.planarRot α (EuclideanGeometry.planarUnitTangent f s)}

@[simp, grind =]
theorem mem_evolutoidLine_iff (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ evolutoidLine α f s ↔
      ∃ t : ℝ,
        x = f s + t • EuclideanGeometry.planarRot α (EuclideanGeometry.planarUnitTangent f s) := by
  simp [evolutoidLine]

/-- The parameterized **$\alpha$-evolutoid** $\gamma_\alpha(s)$ of a planar curve `f`:
$$\gamma_\alpha(s) = f(s) + \rho(s)\sin\alpha \cdot e^{i\alpha}\mathbbm{t}(s).$$ -/
noncomputable def evolutoid (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  f s +
    (radiusOfCurvature f s * Real.sin α) •
      EuclideanGeometry.planarRot α (EuclideanGeometry.planarUnitTangent f s)

/-- Definitional unfolding of `evolutoid`. -/
theorem evolutoid_def (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid α f s =
      f s +
        (radiusOfCurvature f s * Real.sin α) •
          EuclideanGeometry.planarRot α (EuclideanGeometry.planarUnitTangent f s) := by
  rfl

/-- Expanded tangent-normal form of `evolutoid`:
`γ_α(s) = f(s) + (ρ(s) sin α cos α) • t(s) + (ρ(s) sin² α) • n(s)`. -/
theorem evolutoid_eq_tangent_normal (α : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    evolutoid α f s =
      f s +
        (radiusOfCurvature f s * Real.sin α * Real.cos α) •
          EuclideanGeometry.planarUnitTangent f s +
        (radiusOfCurvature f s * Real.sin α ^ 2) •
          EuclideanGeometry.planarUnitNormal f s := by
  rw [evolutoid_def, EuclideanGeometry.planarRot_apply, EuclideanGeometry.planarUnitNormal_def,
    smul_add, smul_smul, smul_smul, add_assoc]
  ring_nf

/-- A set `L` (typically a straight line) is an **asymptote** of `γ` as `s → s₀` if
`‖γ s‖ → ∞` and `Metric.infDist (γ s) L → 0` as `s → s₀` (`s ≠ s₀`). -/
def IsAsymptoteAt (L : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) : Prop :=
  Tendsto (fun s ↦ ‖γ s‖) (𝓝[≠] s₀) atTop ∧
    Tendsto (fun s ↦ Metric.infDist (γ s) L) (𝓝[≠] s₀) (𝓝 0)

/-- Definitional unfolding of `IsAsymptoteAt`. -/
theorem isAsymptoteAt_def (L : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) :
    IsAsymptoteAt L γ s₀ ↔
      Tendsto (fun s ↦ ‖γ s‖) (𝓝[≠] s₀) atTop ∧
        Tendsto (fun s ↦ Metric.infDist (γ s) L) (𝓝[≠] s₀) (𝓝 0) := by
  rfl

end Evolutoids

/-! ### Section 3: Support Functions, Hedgehogs, and Oriented Area -/

section Hedgehogs

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- The polar-tangential unit tangent vector $\mathbbm{t}_C(\theta) = (-\sin\theta, \cos\theta)$. -/
noncomputable def hedgehogTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- The polar-tangential inward unit normal vector
$\mathbbm{n}_C(\theta) = (-\cos\theta, -\sin\theta)$. -/
noncomputable def hedgehogNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.cos θ, -Real.sin θ]

@[simp]
theorem hedgehogTangent_zero_coord (θ : ℝ) : hedgehogTangent θ 0 = -Real.sin θ := by
  rfl

@[simp]
theorem hedgehogTangent_one_coord (θ : ℝ) : hedgehogTangent θ 1 = Real.cos θ := by
  rfl

@[simp]
theorem hedgehogNormal_zero_coord (θ : ℝ) : hedgehogNormal θ 0 = -Real.cos θ := by
  rfl

@[simp]
theorem hedgehogNormal_one_coord (θ : ℝ) : hedgehogNormal θ 1 = -Real.sin θ := by
  rfl

theorem rot90_hedgehogTangent (θ : ℝ) :
    EuclideanGeometry.rot90 (hedgehogTangent θ) = hedgehogNormal θ := by
  ext i; fin_cases i <;> simp [EuclideanGeometry.rot90_apply_zero,
    EuclideanGeometry.rot90_apply_one]

theorem rot90_hedgehogNormal (θ : ℝ) :
    EuclideanGeometry.rot90 (hedgehogNormal θ) = -hedgehogTangent θ := by
  ext i; fin_cases i <;> simp [EuclideanGeometry.rot90_apply_zero,
    EuclideanGeometry.rot90_apply_one]

theorem planarRot_hedgehogTangent (α θ : ℝ) :
    EuclideanGeometry.planarRot α (hedgehogTangent θ) = hedgehogTangent (θ + α) := by
  ext i
  fin_cases i
  · change EuclideanGeometry.planarRot α (hedgehogTangent θ) 0 = hedgehogTangent (θ + α) 0
    rw [EuclideanGeometry.planarRot_apply_zero, hedgehogTangent_zero_coord,
      hedgehogTangent_one_coord, hedgehogTangent_zero_coord, Real.sin_add]
    ring
  · change EuclideanGeometry.planarRot α (hedgehogTangent θ) 1 = hedgehogTangent (θ + α) 1
    rw [EuclideanGeometry.planarRot_apply_one, hedgehogTangent_zero_coord,
      hedgehogTangent_one_coord, hedgehogTangent_one_coord, Real.cos_add]
    ring

theorem hasDerivAt_hedgehogTangent (θ : ℝ) :
    HasDerivAt hedgehogTangent (hedgehogNormal θ) θ :=
  hasDerivAt_toLp_fin2 (Real.hasDerivAt_sin θ).neg (Real.hasDerivAt_cos θ)

theorem hasDerivAt_hedgehogNormal (θ : ℝ) :
    HasDerivAt hedgehogNormal (-hedgehogTangent θ) θ := by
  have hd : HasDerivAt hedgehogNormal (WithLp.toLp 2 ![- -Real.sin θ, -Real.cos θ]) θ :=
    hasDerivAt_toLp_fin2 (Real.hasDerivAt_cos θ).neg (Real.hasDerivAt_sin θ).neg
  have heq : WithLp.toLp 2 ![- -Real.sin θ, -Real.cos θ] = -hedgehogTangent θ := by
    ext i; fin_cases i <;> simp
  exact heq ▸ hd

/-- The polar-tangential parameterization of the hedgehog with support function `p`:
$$\theta \mapsto \big(p(\theta)\cos\theta - p'(\theta)\sin\theta,\,
p(\theta)\sin\theta + p'(\theta)\cos\theta\big).$$ -/
noncomputable def hedgehogCurve (p : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![p θ * Real.cos θ - deriv p θ * Real.sin θ,
      p θ * Real.sin θ + deriv p θ * Real.cos θ]

/-- Definitional unfolding of `hedgehogCurve`. -/
theorem hedgehogCurve_def (p : ℝ → ℝ) (θ : ℝ) :
    hedgehogCurve p θ =
      WithLp.toLp 2
        ![p θ * Real.cos θ - deriv p θ * Real.sin θ,
          p θ * Real.sin θ + deriv p θ * Real.cos θ] := by
  rfl

@[simp]
theorem hedgehogCurve_zero_coord (p : ℝ → ℝ) (θ : ℝ) :
    hedgehogCurve p θ 0 = p θ * Real.cos θ - deriv p θ * Real.sin θ := by
  rfl

@[simp]
theorem hedgehogCurve_one_coord (p : ℝ → ℝ) (θ : ℝ) :
    hedgehogCurve p θ 1 = p θ * Real.sin θ + deriv p θ * Real.cos θ := by
  rfl

/-- The signed radius of curvature $\rho_C(\theta) = p(\theta) + p''(\theta)$ of a hedgehog
with support function `p`. -/
noncomputable def hedgehogRadius (p : ℝ → ℝ) (θ : ℝ) : ℝ :=
  p θ + deriv (deriv p) θ

/-- Definitional unfolding of `hedgehogRadius`. -/
theorem hedgehogRadius_def (p : ℝ → ℝ) (θ : ℝ) :
    hedgehogRadius p θ = p θ + deriv (deriv p) θ := by
  rfl

/-- The support function of the $\alpha$-evolutoid of a hedgehog with support function `p`:
$$p_\alpha(\theta) = p(\theta - \alpha)\cos\alpha + p'(\theta - \alpha)\sin\alpha.$$ -/
noncomputable def evolutoidSupport (α : ℝ) (p : ℝ → ℝ) (θ : ℝ) : ℝ :=
  p (θ - α) * Real.cos α + deriv p (θ - α) * Real.sin α

/-- Definitional unfolding of `evolutoidSupport`. -/
theorem evolutoidSupport_def (α : ℝ) (p : ℝ → ℝ) (θ : ℝ) :
    evolutoidSupport α p θ = p (θ - α) * Real.cos α + deriv p (θ - α) * Real.sin α := by
  rfl

/-- The **oriented (algebraic) area** enclosed by a planar curve `f` over `[a, b]`:
$$\widetilde{A} = \frac{1}{2}\int_a^b (-y(t)\,x'(t) + x(t)\,y'(t))\,\mathrm{d}t.$$ -/
noncomputable def orientedArea (f : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) : ℝ :=
  (1 / 2) * ∫ t in a..b, EuclideanGeometry.planarCross (f t) (deriv f t)

/-- Definitional unfolding of `orientedArea`. -/
theorem orientedArea_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    orientedArea f a b =
      (1 / 2) * ∫ t in a..b, EuclideanGeometry.planarCross (f t) (deriv f t) := by
  rfl

/-- The orientable period $2\tilde{k}\pi$ associated with a half-integer rotation number
$k = m / 2$: if $m = 2k$ is even ($k$ integer), then $2\tilde{k}\pi = m\pi = 2k\pi$;
if $m = 2k$ is odd (proper half-integer $k$), the orientable double cover has period
$2\tilde{k}\pi = 2m\pi = 4k\pi$. -/
noncomputable def hedgehogPeriod (m : ℕ) : ℝ :=
  if Even m then (m : ℝ) * Real.pi else 2 * (m : ℝ) * Real.pi

/-- Definitional unfolding of `hedgehogPeriod`. -/
theorem hedgehogPeriod_def (m : ℕ) :
    hedgehogPeriod m = if Even m then (m : ℝ) * Real.pi else 2 * (m : ℝ) * Real.pi := by
  rfl

@[simp]
theorem hedgehogPeriod_two_mul (k : ℕ) :
    hedgehogPeriod (2 * k) = 2 * (k : ℝ) * Real.pi := by
  simp [hedgehogPeriod_def]

/-- A smooth **$k$-hedgehog** with half-integer rotation number $k = m / 2$ ($m \ge 1$) is given
by a $C^\infty$ support function `p : ℝ → ℝ` satisfying $p(\theta + m\pi) = (-1)^m p(\theta)$,
so that the hedgehog curve $f_p$ closes after angle $m\pi = 2k\pi$ and `p` is
`hedgehogPeriod m`-periodic on the orientable cover. -/
def IsKHedgehog (m : ℕ) (p : ℝ → ℝ) : Prop :=
  1 ≤ m ∧ ContDiff ℝ ∞ p ∧ ∀ θ : ℝ, p (θ + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * p θ

/-- Definitional unfolding of `IsKHedgehog`. -/
theorem isKHedgehog_def (m : ℕ) (p : ℝ → ℝ) :
    IsKHedgehog m p ↔
      1 ≤ m ∧ ContDiff ℝ ∞ p ∧ ∀ θ : ℝ, p (θ + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * p θ := by
  rfl

/-- Every `k`-hedgehog support function is periodic with period `hedgehogPeriod m`. -/
theorem IsKHedgehog.periodic {m : ℕ} {p : ℝ → ℝ} (hp : IsKHedgehog m p) :
    Function.Periodic p (hedgehogPeriod m) := by
  intro θ
  rw [hedgehogPeriod_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have h := hp.2.2 θ
    have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    simpa [hpow] using h
  · have h1 := hp.2.2 (θ + (m : ℝ) * Real.pi)
    have h2 := hp.2.2 θ
    have hadd : θ + 2 * (m : ℝ) * Real.pi = θ + (m : ℝ) * Real.pi + (m : ℝ) * Real.pi := by ring
    rw [hadd, h1, h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-- A **$k$-hedgehog** ($k = m / 2$) is **generic** if it is a smooth $k$-hedgehog whose signed
radius of curvature $\rho = p + p''$ has only simple zeros (so the hedgehog has at most cusp
singularities) and whose singular evolutoids set has at most cusp singularities, no undulation
points, and at most non-degenerate inflection points. -/
def IsGenericHedgehog (m : ℕ) (p : ℝ → ℝ) : Prop :=
  IsKHedgehog m p ∧
    (∀ θ : ℝ, hedgehogRadius p θ = 0 → deriv (hedgehogRadius p) θ ≠ 0) ∧
    (∀ θ : ℝ,
      let ρ := hedgehogRadius p
      ρ θ ≠ 0 →
      ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2 = 0 →
      ρ θ * (ρ θ * iteratedDeriv 3 ρ θ - deriv ρ θ * deriv (deriv ρ) θ) -
        3 * deriv ρ θ * (ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2) ≠ 0) ∧
    (∀ θ : ℝ,
      let ρ := hedgehogRadius p
      ρ θ ≠ 0 →
      ρ θ ^ 2 - deriv ρ θ ^ 2 + 2 * ρ θ * deriv (deriv ρ) θ = 0 →
      ρ θ ^ 2 * deriv ρ θ + deriv ρ θ ^ 3 -
        (ρ θ * (ρ θ * iteratedDeriv 3 ρ θ - deriv ρ θ * deriv (deriv ρ) θ) -
          3 * deriv ρ θ * (ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2)) ≠ 0)

/-- Definitional unfolding of `IsGenericHedgehog`. -/
theorem isGenericHedgehog_def (m : ℕ) (p : ℝ → ℝ) :
    IsGenericHedgehog m p ↔
      IsKHedgehog m p ∧
        (∀ θ : ℝ, hedgehogRadius p θ = 0 → deriv (hedgehogRadius p) θ ≠ 0) ∧
        (∀ θ : ℝ,
          let ρ := hedgehogRadius p
          ρ θ ≠ 0 →
          ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2 = 0 →
          ρ θ * (ρ θ * iteratedDeriv 3 ρ θ - deriv ρ θ * deriv (deriv ρ) θ) -
            3 * deriv ρ θ * (ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2) ≠ 0) ∧
        (∀ θ : ℝ,
          let ρ := hedgehogRadius p
          ρ θ ≠ 0 →
          ρ θ ^ 2 - deriv ρ θ ^ 2 + 2 * ρ θ * deriv (deriv ρ) θ = 0 →
          ρ θ ^ 2 * deriv ρ θ + deriv ρ θ ^ 3 -
            (ρ θ * (ρ θ * iteratedDeriv 3 ρ θ - deriv ρ θ * deriv (deriv ρ) θ) -
              3 * deriv ρ θ * (ρ θ * deriv (deriv ρ) θ - deriv ρ θ ^ 2)) ≠ 0) := by
  rfl

/-- Every generic `k`-hedgehog is a smooth `k`-hedgehog. -/
theorem IsGenericHedgehog.isKHedgehog {m : ℕ} {p : ℝ → ℝ} (hp : IsGenericHedgehog m p) :
    IsKHedgehog m p := hp.1

/-- The support function of a generic `k`-hedgehog is smooth. -/
theorem IsGenericHedgehog.contDiff {m : ℕ} {p : ℝ → ℝ} (hp : IsGenericHedgehog m p) :
    ContDiff ℝ ∞ p := hp.1.2.1

/-- Every zero of the signed radius of curvature of a generic hedgehog is simple. -/
theorem IsGenericHedgehog.simple_radius_zero {m : ℕ} {p : ℝ → ℝ} (hp : IsGenericHedgehog m p)
    {θ : ℝ} (h0 : hedgehogRadius p θ = 0) : deriv (hedgehogRadius p) θ ≠ 0 := hp.2.1 θ h0

/-- At any zero of `ρ ρ'' - (ρ')²` with `ρ ≠ 0` on a generic hedgehog, the derivative
`ρ ρ''' - ρ' ρ''` does not vanish. -/
theorem IsGenericHedgehog.simple_peak_zero {m : ℕ} {p : ℝ → ℝ} (hp : IsGenericHedgehog m p)
    {θ : ℝ} (hρ : hedgehogRadius p θ ≠ 0)
    (hpeak : hedgehogRadius p θ * deriv (deriv (hedgehogRadius p)) θ -
      deriv (hedgehogRadius p) θ ^ 2 = 0) :
    hedgehogRadius p θ * iteratedDeriv 3 (hedgehogRadius p) θ -
      deriv (hedgehogRadius p) θ * deriv (deriv (hedgehogRadius p)) θ ≠ 0 := by
  have h := hp.2.2.1 θ hρ hpeak
  simp only [hpeak, mul_zero, sub_zero] at h
  exact (mul_ne_zero_iff.mp h).2

/-- For a generic hedgehog, `ρ θ ^ 2 + (deriv ρ θ) ^ 2 > 0` everywhere. -/
theorem IsGenericHedgehog.radius_sq_add_deriv_sq_pos {m : ℕ} {p : ℝ → ℝ}
    (hp : IsGenericHedgehog m p) (θ : ℝ) :
    0 < hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2 := by
  by_cases h0 : hedgehogRadius p θ = 0
  · have h1 : deriv (hedgehogRadius p) θ ≠ 0 := hp.2.1 θ h0
    positivity
  · positivity

end Hedgehogs

/-! ### Section 4: The Singular Evolutoids Set -/

section SingularEvolutoidsSet

/-- The **singular evolutoids set** $\mathrm{SES}(\mathcal{C})$ of a planar curve `f`: the set of
all singular points of the family of $\alpha$-evolutoids for $\alpha \in [0, \pi]$.
For $\alpha \in (0, \pi)$ a point $\gamma_\alpha(s)$ is singular when $\gamma_\alpha'(s) = 0$
(at regular non-inflection points), and at $\alpha \in \{0, \pi\}$ the singular points of
$\mathcal{E}_0(\mathcal{C}) = \mathcal{E}_\pi(\mathcal{C})$ are the singular points (cusps) of
`f` itself. -/
def singularEvolutoidsSet (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (∃ α ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ s : ℝ,
          EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
          deriv (evolutoid α f) s = 0 ∧ x = evolutoid α f s) ∨
        (∃ s : ℝ, deriv f s = 0 ∧ x = f s)}

/-- Definitional unfolding of `singularEvolutoidsSet`. -/
theorem singularEvolutoidsSet_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    singularEvolutoidsSet f =
      {x | (∃ α ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ s : ℝ,
              EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
              deriv (evolutoid α f) s = 0 ∧ x = evolutoid α f s) ∨
            (∃ s : ℝ, deriv f s = 0 ∧ x = f s)} := by rfl

/-- The arc-length parameterization $\gamma_{\mathrm{SES}(\mathcal{C})}$ of the singular
evolutoids set:
$$\gamma_{\mathrm{SES}(\mathcal{C})}(s) = f(s) +
\frac{-\rho(s)\rho'(s)\,\mathbbm{t}(s) + \rho(s)\,\mathbbm{n}(s)}{1 + \rho'(s)^2}.$$ -/
noncomputable def sesParam (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let ρ := radiusOfCurvature f s
  let ρ' := deriv (radiusOfCurvature f) s
  f s + (-(ρ * ρ') / (1 + ρ' ^ 2)) • EuclideanGeometry.planarUnitTangent f s +
    (ρ / (1 + ρ' ^ 2)) • EuclideanGeometry.planarUnitNormal f s

/-- Definitional unfolding of `sesParam`. -/
theorem sesParam_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    sesParam f s =
      f s +
        (-(radiusOfCurvature f s * deriv (radiusOfCurvature f) s) /
          (1 + deriv (radiusOfCurvature f) s ^ 2)) •
          EuclideanGeometry.planarUnitTangent f s +
        (radiusOfCurvature f s / (1 + deriv (radiusOfCurvature f) s ^ 2)) •
          EuclideanGeometry.planarUnitNormal f s := by rfl

/-- The square-root-free rational parameterization of the singular evolutoids set for an
arbitrary smooth parameterization `f : ℝ → EuclideanSpace ℝ (Fin 2)`. It agrees with `sesParam`
on arc-length curves wherever curvature is nonzero, and extends smoothly across both finite-order
inflection/undulation points and ordinary cusps. -/
noncomputable def sesParamRational (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let v := ‖deriv f t‖ ^ 2
  let D := EuclideanGeometry.planarCross (deriv f t) (iteratedDeriv 2 f t)
  let v' := 2 * inner ℝ (deriv f t) (iteratedDeriv 2 f t)
  let D' := EuclideanGeometry.planarCross (deriv f t) (iteratedDeriv 3 f t)
  let N := (3 / 2 : ℝ) * v' * D - v * D'
  let denom := D ^ 4 + N ^ 2
  f t + (v * D / denom) • ((-N) • deriv f t + (D ^ 2) • EuclideanGeometry.rot90 (deriv f t))

/-- Definitional unfolding of `sesParamRational`. -/
theorem sesParamRational_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sesParamRational f t =
      let v := ‖deriv f t‖ ^ 2
      let D := EuclideanGeometry.planarCross (deriv f t) (iteratedDeriv 2 f t)
      let v' := 2 * inner ℝ (deriv f t) (iteratedDeriv 2 f t)
      let D' := EuclideanGeometry.planarCross (deriv f t) (iteratedDeriv 3 f t)
      let N := (3 / 2 : ℝ) * v' * D - v * D'
      let denom := D ^ 4 + N ^ 2
      f t +
        (v * D / denom) • ((-N) • deriv f t + (D ^ 2) • EuclideanGeometry.rot90 (deriv f t)) := by
  rfl

end SingularEvolutoidsSet

/-! ### Section 5: Extended Evolutoids Front and Wave-Front Curvatures -/

section ExtendedFront

/-- Projection $\pi : \mathbb{R}^3_e \to \mathbb{R}^2$, $\pi(\alpha, x, y) = (x, y)$, discarding
the time coordinate $\alpha$. -/
def extProj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 2]

@[simp]
theorem extProj_zero_coord (x : EuclideanSpace ℝ (Fin 3)) : extProj x 0 = x 1 := by rfl

@[simp]
theorem extProj_one_coord (x : EuclideanSpace ℝ (Fin 3)) : extProj x 1 = x 2 := by rfl

/-- The $\alpha$-evolutoid parameterization $f_\alpha(\theta)$ of a hedgehog with support
function `p`:
$$f_\alpha(\theta) = f_C(\theta) + \rho_C(\theta)\sin\alpha \cdot
\mathbbm{t}_C(\theta + \alpha).$$ -/
noncomputable def hedgehogEvolutoid (p : ℝ → ℝ) (α θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  hedgehogCurve p θ + (hedgehogRadius p θ * Real.sin α) • hedgehogTangent (θ + α)

/-- Definitional unfolding of `hedgehogEvolutoid`. -/
theorem hedgehogEvolutoid_def (p : ℝ → ℝ) (α θ : ℝ) :
    hedgehogEvolutoid p α θ =
      hedgehogCurve p θ + (hedgehogRadius p θ * Real.sin α) • hedgehogTangent (θ + α) := by rfl

/-- The **extended evolutoids front** parameterization
$\mathfrak{F}(\alpha, \theta) = (\alpha, f_\alpha(\theta)) \in \mathbb{R}^3_e$ for a hedgehog
with support function `p` (with `q 0 = α` and `q 1 = θ`). -/
noncomputable def eefMap (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0, hedgehogEvolutoid p (q 0) (q 1) 0, hedgehogEvolutoid p (q 0) (q 1) 1]

/-- Definitional unfolding of `eefMap`. -/
theorem eefMap_def (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefMap p q =
      WithLp.toLp 2
        ![q 0, hedgehogEvolutoid p (q 0) (q 1) 0, hedgehogEvolutoid p (q 0) (q 1) 1] := by rfl

@[simp]
theorem eefMap_zero_coord (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefMap p q 0 = q 0 := by rfl

@[simp]
theorem eefMap_one_coord (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefMap p q 1 = hedgehogEvolutoid p (q 0) (q 1) 0 := by rfl

@[simp]
theorem eefMap_two_coord (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefMap p q 2 = hedgehogEvolutoid p (q 0) (q 1) 1 := by rfl

@[simp]
theorem extProj_eefMap (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    extProj (eefMap p q) = hedgehogEvolutoid p (q 0) (q 1) := by
  ext i; fin_cases i <;> rfl

/-- The Legendrian unit normal field $\nu(\alpha, \theta) \in S^2$ of the extended evolutoids
front $\mathfrak{F}$:
$$\nu(\alpha, \theta) = \frac{\big(-\rho_C(\theta)\sin\alpha,\,
\mathbbm{n}_C(\theta+\alpha)\big)}{\sqrt{1 + \rho_C(\theta)^2\sin^2\alpha}}.$$ -/
noncomputable def eefNormal (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2)
  WithLp.toLp 2
    ![-(hedgehogRadius p (q 1) * Real.sin (q 0)) / s,
      -Real.cos (q 1 + q 0) / s,
      -Real.sin (q 1 + q 0) / s]

/-- Definitional unfolding of `eefNormal`. -/
theorem eefNormal_def (p : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    eefNormal p q =
      let s := Real.sqrt (1 + hedgehogRadius p (q 1) ^ 2 * Real.sin (q 0) ^ 2)
      WithLp.toLp 2
        ![-(hedgehogRadius p (q 1) * Real.sin (q 0)) / s,
          -Real.cos (q 1 + q 0) / s,
          -Real.sin (q 1 + q 0) / s] := by rfl

/-- The **extended evolutoids front** parameterization
$(\alpha, s) \mapsto (\alpha, \gamma_\alpha(s))$ for a general planar curve `f`. -/
noncomputable def eefCurveFront (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0, evolutoid (q 0) f (q 1) 0, evolutoid (q 0) f (q 1) 1]

/-- Definitional unfolding of `eefCurveFront`. -/
theorem eefCurveFront_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) :
    eefCurveFront f q =
      WithLp.toLp 2 ![q 0, evolutoid (q 0) f (q 1) 0, evolutoid (q 0) f (q 1) 1] := by rfl

@[simp]
theorem extProj_eefCurveFront (f : ℝ → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) :
    extProj (eefCurveFront f q) = evolutoid (q 0) f (q 1) := by
  ext i; fin_cases i <;> rfl

/-- The **extended evolutoids front** as a subset of $\mathbb{R}^3_e$:
$$\mathbb{E}(\mathcal{C}) = \bigcup_{\alpha \in [0, \pi]} \{\alpha\} \times
\mathcal{E}_\alpha(\mathcal{C}).$$ -/
def eefFrontSet (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x 0 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
          ∃ s : ℝ, EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
            x = eefCurveFront f (WithLp.toLp 2 ![x 0, s])) ∨
        ((x 0 = 0 ∨ x 0 = Real.pi) ∧
          ∃ s : ℝ, x = WithLp.toLp 2 ![x 0, f s 0, f s 1])}

/-- Definitional unfolding of `eefFrontSet`. -/
theorem eefFrontSet_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    eefFrontSet f =
      {x | (x 0 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
              ∃ s : ℝ, EuclideanGeometry.planarSignedCurvature f s ≠ 0 ∧
                x = eefCurveFront f (WithLp.toLp 2 ![x 0, s])) ∨
            ((x 0 = 0 ∨ x 0 = Real.pi) ∧
              ∃ s : ℝ, x = WithLp.toLp 2 ![x 0, f s 0, f s 1])} := by rfl

/-- The unique singular angle $\alpha(\theta) = \mathrm{arccot}(-\rho'(\theta)/\rho(\theta))
\in (0, \pi)$ solving $\rho(\theta)\cos\alpha + \rho'(\theta)\sin\alpha = 0$ when
$\rho(\theta) \neq 0$. -/
noncomputable def eefSingAlpha (p : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ))

/-- Definitional unfolding of `eefSingAlpha`. -/
theorem eefSingAlpha_def (p : ℝ → ℝ) (θ : ℝ) :
    eefSingAlpha p θ =
      Real.pi / 2 - Real.arctan (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ)) := by rfl

/-- `eefSingAlpha p θ` always lies in `(0, π)`. -/
theorem eefSingAlpha_mem_Ioo (p : ℝ → ℝ) (θ : ℝ) :
    eefSingAlpha p θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
  rw [eefSingAlpha_def]
  have h1 := Real.neg_pi_div_two_lt_arctan (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ))
  have h2 := Real.arctan_lt_pi_div_two (-(deriv (hedgehogRadius p) θ / hedgehogRadius p θ))
  constructor <;> linarith

/-- The singular curve $\gamma(\theta) = (\alpha(\theta), \theta)$ in the parameter domain of
$\mathfrak{F}$. -/
noncomputable def eefSingCurve (p : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![eefSingAlpha p θ, θ]

/-- Definitional unfolding of `eefSingCurve`. -/
theorem eefSingCurve_def (p : ℝ → ℝ) (θ : ℝ) :
    eefSingCurve p θ = WithLp.toLp 2 ![eefSingAlpha p θ, θ] := by rfl

/-- The $\mathcal{E}$-geodesic curvature of a curve `γ : ℝ → ℝ²` on a wave front `(f, ν)` at `t`:
$$\hat{\kappa}_g(t) =
\frac{\det\big(\hat\gamma'(t), \hat\gamma''(t), \nu(\gamma(t))\big)}{\|\hat\gamma'(t)\|^3},
\qquad \hat\gamma = f \circ \gamma.$$ -/
noncomputable def frontGeodesicCurvature
    (f ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  InnerProductGeometry.tripleProduct3 (deriv (f ∘ γ) t) (iteratedDeriv 2 (f ∘ γ) t) (ν (γ t)) /
    ‖deriv (f ∘ γ) t‖ ^ 3

/-- Definitional unfolding of `frontGeodesicCurvature`. -/
theorem frontGeodesicCurvature_def
    (f ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frontGeodesicCurvature f ν γ t =
      InnerProductGeometry.tripleProduct3
          (deriv (f ∘ γ) t) (iteratedDeriv 2 (f ∘ γ) t) (ν (γ t)) /
        ‖deriv (f ∘ γ) t‖ ^ 3 := by rfl

/-- The **singular curvature** $\kappa_s(t)$ of a singular curve `γ` on a wave front `(f, ν)`
with positively oriented null vector field `η` along `γ`:
$$\kappa_s(t) = \mathrm{sgn}\big(\mathrm{d}\lambda_{\gamma(t)}(\eta(t))\big) \cdot
\hat\kappa_g(t),$$
where $\lambda = \mathrm{WaveFront.signedAreaDensity}\;f\;\nu$. -/
noncomputable def frontSingularCurvature
    (f ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ η : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Real.sign (fderiv ℝ (WaveFront.signedAreaDensity f ν) (γ t) (η t)) *
    frontGeodesicCurvature f ν γ t

/-- Definitional unfolding of `frontSingularCurvature`. -/
theorem frontSingularCurvature_def
    (f ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (γ η : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    frontSingularCurvature f ν γ η t =
      Real.sign (fderiv ℝ (WaveFront.signedAreaDensity f ν) (γ t) (η t)) *
        frontGeodesicCurvature f ν γ t := by rfl

end ExtendedFront

end Papers.arxiv_2107_08605
