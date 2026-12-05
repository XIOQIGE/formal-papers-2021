module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/

public import Papers.arxiv_2104_11126.StaticGeneral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Static Self-Gravitating Elastic Balls: Type Classification and Truncation Construction

Formalization of Definition `\label{typeballdef}` and the general static self-gravitating elastic
ball truncation construction from Section 2.6 (`Polytropic_prestressed12.tex`, lines 1310–1325) of
Simone Calogero, *On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* **Static ball types and truncation fields**:
  `StaticBallType`, `StaticBallType.matchesMaxRadius`, `StaticBallType.eq_of_matchesMaxRadius`,
  `staticTruncRho`, `staticTruncPRad`, `staticTruncPTan`, `staticTruncU`.
* **Static self-gravitating elastic ball predicates**:
  `IsStaticElasticBallWith`, `IsStaticElasticBallOfType`, `IsMaximalStaticElasticSol.unique`,
  `IsStaticElasticBallOfType.centralDensity_eq`.
* **Center regularity of `avgDensityStatic`**:
  `tendsto_deriv_avgDensityStatic_zero`, `contDiffOn_avgDensityStatic_of_tendsto_deriv`.
* **General truncation and uniqueness theorems**:
  `isStaticElasticBallWith_of_truncation`,
  `isStaticElasticBallWith_of_truncation_of_weakBakerEricksen`,
  `isStaticElasticBallOfType_of_truncation`,
  `isStaticElasticBallOfType_of_truncation_of_weakBakerEricksen`,
  `isStaticElasticBallOfType_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2104_11126

/-! ### 1. Static Ball Types and Truncation Fields -/

section StaticBallTypes

/-- Classification of static self-gravitating elastic balls into Type A (`R_max < ∞`) and
Type B (`R_max = ∞`) (Definition `\label{typeballdef}`, `Polytropic_prestressed12.tex`,
line 1319). -/
inductive StaticBallType where
  | typeA
  | typeB
  deriving DecidableEq, Repr

/-- Compatibility between a `StaticBallType` label and a maximal existence radius
`R_max : WithTop ℝ`: `typeA` corresponds to `R_max < ⊤` and `typeB` to `R_max = ⊤`. -/
def StaticBallType.matchesMaxRadius (ty : StaticBallType) (R_max : WithTop ℝ) : Prop :=
  match ty with
  | .typeA => R_max < ⊤
  | .typeB => R_max = ⊤

/-- Characterization of `StaticBallType.typeA.matchesMaxRadius`. -/
@[simp]
theorem StaticBallType.matchesMaxRadius_typeA (R_max : WithTop ℝ) :
    StaticBallType.typeA.matchesMaxRadius R_max ↔ R_max < ⊤ := Iff.rfl

/-- Characterization of `StaticBallType.typeB.matchesMaxRadius`. -/
@[simp]
theorem StaticBallType.matchesMaxRadius_typeB (R_max : WithTop ℝ) :
    StaticBallType.typeB.matchesMaxRadius R_max ↔ R_max = ⊤ := Iff.rfl

/-- A maximal existence radius `R_max : WithTop ℝ` uniquely determines the `StaticBallType`. -/
theorem StaticBallType.eq_of_matchesMaxRadius {ty₁ ty₂ : StaticBallType} {R_max : WithTop ℝ}
    (h₁ : ty₁.matchesMaxRadius R_max) (h₂ : ty₂.matchesMaxRadius R_max) : ty₁ = ty₂ := by
  cases ty₁ <;> cases ty₂ <;> simp_all

end StaticBallTypes

noncomputable section

section StaticTruncationFields

/-- Truncated static mass density `ρ(t, r) = K δ(r) 𝕀_{r ≤ R}`
(`Polytropic_prestressed12.tex`, lines 1315, 2265). -/
def staticTruncRho (K R : ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r ≤ R then K * δ r else 0

/-- Defining equation for `staticTruncRho`. -/
theorem staticTruncRho_def (K R : ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticTruncRho K R δ t r = if r ≤ R then K * δ r else 0 := rfl

/-- Evaluation of `staticTruncRho` inside and on the ball boundary (`r ≤ R`). -/
@[simp]
theorem staticTruncRho_of_le {K R : ℝ} {δ : ℝ → ℝ} {t r : ℝ} (hr : r ≤ R) :
    staticTruncRho K R δ t r = K * δ r :=
  ite_eq_left hr

/-- Evaluation of `staticTruncRho` in the exterior vacuum (`R < r`). -/
@[simp]
theorem staticTruncRho_of_gt {K R : ℝ} {δ : ℝ → ℝ} {t r : ℝ} (hr : R < r) :
    staticTruncRho K R δ t r = 0 :=
  ite_eq_right (not_le.mpr hr)

/-- Truncated static radial pressure `p_rad(t, r) = (P + pRadHat(δ(r), η(r))) 𝕀_{r ≤ R}`
(`Polytropic_prestressed12.tex`, lines 1315, 2265). -/
def staticTruncPRad (P R : ℝ) (pRadHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r ≤ R then P + pRadHat (δ r) (avgDensityStatic δ r) else 0

/-- Defining equation for `staticTruncPRad`. -/
theorem staticTruncPRad_def (P R : ℝ) (pRadHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticTruncPRad P R pRadHat δ t r =
      if r ≤ R then P + pRadHat (δ r) (avgDensityStatic δ r) else 0 := rfl

/-- Evaluation of `staticTruncPRad` inside and on the ball boundary (`r ≤ R`). -/
@[simp]
theorem staticTruncPRad_of_le {P R : ℝ} {pRadHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : r ≤ R) :
    staticTruncPRad P R pRadHat δ t r = P + pRadHat (δ r) (avgDensityStatic δ r) :=
  ite_eq_left hr

/-- Evaluation of `staticTruncPRad` in the exterior vacuum (`R < r`). -/
@[simp]
theorem staticTruncPRad_of_gt {P R : ℝ} {pRadHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : R < r) :
    staticTruncPRad P R pRadHat δ t r = 0 :=
  ite_eq_right (not_le.mpr hr)

/-- Truncated static tangential pressure `p_tan(t, r) = (P + pTanHat(δ(r), η(r))) 𝕀_{r ≤ R}`
(`Polytropic_prestressed12.tex`, lines 1315, 2265). -/
def staticTruncPTan (P R : ℝ) (pTanHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r ≤ R then P + pTanHat (δ r) (avgDensityStatic δ r) else 0

/-- Defining equation for `staticTruncPTan`. -/
theorem staticTruncPTan_def (P R : ℝ) (pTanHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticTruncPTan P R pTanHat δ t r =
      if r ≤ R then P + pTanHat (δ r) (avgDensityStatic δ r) else 0 := rfl

/-- Evaluation of `staticTruncPTan` inside and on the ball boundary (`r ≤ R`). -/
@[simp]
theorem staticTruncPTan_of_le {P R : ℝ} {pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : r ≤ R) :
    staticTruncPTan P R pTanHat δ t r = P + pTanHat (δ r) (avgDensityStatic δ r) :=
  ite_eq_left hr

/-- Evaluation of `staticTruncPTan` in the exterior vacuum (`R < r`). -/
@[simp]
theorem staticTruncPTan_of_gt {P R : ℝ} {pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : R < r) :
    staticTruncPTan P R pTanHat δ t r = 0 :=
  ite_eq_right (not_le.mpr hr)

/-- Static radial velocity field `u(t, r) = 0`. -/
def staticTruncU (_ _ : ℝ) : ℝ := 0

/-- Defining equation for `staticTruncU`. -/
@[simp]
theorem staticTruncU_def (t r : ℝ) : staticTruncU t r = 0 := rfl

/-- Boundary-extinction static mass density `ρ(t, r) = K δ(r) 𝕀_{r < R}` for vanishing-density
(`R_max = R`, `y_b = 0`) static balls (`Polytropic_prestressed12.tex`, §4, lines 1837–1840). -/
def staticExtinctRho (K R : ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r < R then K * δ r else 0

/-- Defining equation for `staticExtinctRho`. -/
theorem staticExtinctRho_def (K R : ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticExtinctRho K R δ t r = if r < R then K * δ r else 0 := rfl

/-- Evaluation of `staticExtinctRho` in the ball interior (`r < R`). -/
@[simp]
theorem staticExtinctRho_of_lt {K R : ℝ} {δ : ℝ → ℝ} {t r : ℝ} (hr : r < R) :
    staticExtinctRho K R δ t r = K * δ r :=
  ite_eq_left hr

/-- Evaluation of `staticExtinctRho` on and outside the ball boundary (`R ≤ r`). -/
@[simp]
theorem staticExtinctRho_of_ge {K R : ℝ} {δ : ℝ → ℝ} {t r : ℝ} (hr : R ≤ r) :
    staticExtinctRho K R δ t r = 0 :=
  ite_eq_right (not_lt.mpr hr)

/-- Boundary-extinction static radial pressure `(P + pRadHat(δ(r), η(r))) 𝕀_{r < R}`. -/
def staticExtinctPRad (P R : ℝ) (pRadHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r < R then P + pRadHat (δ r) (avgDensityStatic δ r) else 0

/-- Defining equation for `staticExtinctPRad`. -/
theorem staticExtinctPRad_def (P R : ℝ) (pRadHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticExtinctPRad P R pRadHat δ t r =
      if r < R then P + pRadHat (δ r) (avgDensityStatic δ r) else 0 := rfl

/-- Evaluation of `staticExtinctPRad` in the ball interior (`r < R`). -/
@[simp]
theorem staticExtinctPRad_of_lt {P R : ℝ} {pRadHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : r < R) :
    staticExtinctPRad P R pRadHat δ t r = P + pRadHat (δ r) (avgDensityStatic δ r) :=
  ite_eq_left hr

/-- Evaluation of `staticExtinctPRad` on and outside the ball boundary (`R ≤ r`). -/
@[simp]
theorem staticExtinctPRad_of_ge {P R : ℝ} {pRadHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : R ≤ r) :
    staticExtinctPRad P R pRadHat δ t r = 0 :=
  ite_eq_right (not_lt.mpr hr)

/-- Boundary-extinction static tangential pressure `(P + pTanHat(δ(r), η(r))) 𝕀_{r < R}`. -/
def staticExtinctPTan (P R : ℝ) (pTanHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (_t r : ℝ) : ℝ :=
  if r < R then P + pTanHat (δ r) (avgDensityStatic δ r) else 0

/-- Defining equation for `staticExtinctPTan`. -/
theorem staticExtinctPTan_def (P R : ℝ) (pTanHat : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (t r : ℝ) :
    staticExtinctPTan P R pTanHat δ t r =
      if r < R then P + pTanHat (δ r) (avgDensityStatic δ r) else 0 := rfl

/-- Evaluation of `staticExtinctPTan` in the ball interior (`r < R`). -/
@[simp]
theorem staticExtinctPTan_of_lt {P R : ℝ} {pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : r < R) :
    staticExtinctPTan P R pTanHat δ t r = P + pTanHat (δ r) (avgDensityStatic δ r) :=
  ite_eq_left hr

/-- Evaluation of `staticExtinctPTan` on and outside the ball boundary (`R ≤ r`). -/
@[simp]
theorem staticExtinctPTan_of_ge {P R : ℝ} {pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ} {t r : ℝ}
    (hr : R ≤ r) :
    staticExtinctPTan P R pTanHat δ t r = 0 :=
  ite_eq_right (not_lt.mpr hr)

end StaticTruncationFields

/-! ### 2. Static Self-Gravitating Elastic Ball Predicates -/

section StaticBallPredicates

/-- Static self-gravitating elastic ball of constant radius `R > 0`, reference density `K`,
reference pressure `P`, and constitutive function `(pRadHat, pTanHat)`, solving the strongly
regular Euler–Poisson elastic system with comoving vacuum boundary on every `[0, T]` (`T > 0`)
(`Polytropic_prestressed12.tex`, §2.6, lines 1210–1325). -/
def IsStaticElasticBallWith (G K P R : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  0 < R ∧
  (∀ t r, u t r = 0) ∧
  (∀ t r, rho t r = rho 0 r ∧ pRad t r = pRad 0 r ∧ pTan t r = pTan 0 r) ∧
  ∀ T > 0,
    IsStronglyRegularBallWith T (fun _ ↦ R) rho pRad pTan u ∧
    IsSelfGravitatingBall G T (fun _ ↦ R) rho pRad pTan u ∧
    IsElasticBallWith K P T (fun _ ↦ R) rho pRad pTan u pRadHat pTanHat ∧
    HasComovingVacuumBoundary T (fun _ ↦ R) pRad u

/-- Defining equation for `IsStaticElasticBallWith`. -/
theorem isStaticElasticBallWith_def (G K P R : ℝ) (pRadHat pTanHat : ℝ → ℝ → ℝ)
    (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsStaticElasticBallWith G K P R pRadHat pTanHat rho pRad pTan u ↔
      0 < R ∧
      (∀ t r, u t r = 0) ∧
      (∀ t r, rho t r = rho 0 r ∧ pRad t r = pRad 0 r ∧ pTan t r = pTan 0 r) ∧
      ∀ T > 0,
        IsStronglyRegularBallWith T (fun _ ↦ R) rho pRad pTan u ∧
        IsSelfGravitatingBall G T (fun _ ↦ R) rho pRad pTan u ∧
        IsElasticBallWith K P T (fun _ ↦ R) rho pRad pTan u pRadHat pTanHat ∧
        HasComovingVacuumBoundary T (fun _ ↦ R) pRad u := Iff.rfl

/-- Static self-gravitating elastic ball of Type A or Type B obtained by truncating the maximal
strongly regular solution of `\eqref{staticsystem}` with central dimensionless density `δc` at
the first radius `R > 0` where `P + pRadHat(δ(r), η(r))` vanishes — either at an interior radius
`R < R_max` (`P + pRadHat(δ(R), η(R)) = 0`, positive boundary density) or at finite maximal
existence radius `R_max = R < ∞` where `δ(r) → 0⁺` and `P + pRadHat(δ(r), η(r)) → 0` as
`r → R⁻` (zero-boundary-shear Type A ball, including polytropic fluid balls; Definition
`\label{typeballdef}`, `Polytropic_prestressed12.tex`, lines 1315–1321, 1836–1840, 1889). -/
def IsStaticElasticBallOfType (ty : StaticBallType) (G K P δc R : ℝ)
    (pRadHat pTanHat : ℝ → ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) : Prop :=
  IsStaticElasticBallWith G K P R pRadHat pTanHat rho pRad pTan u ∧
  ∃ (R_max : WithTop ℝ) (δ : ℝ → ℝ),
    IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max δ ∧
    ty.matchesMaxRadius R_max ∧
    (∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r)) ∧
    (((R : WithTop ℝ) < R_max ∧
      P + pRadHat (δ R) (avgDensityStatic δ R) = 0 ∧
      ∀ t ≥ 0, ∀ r ≥ 0,
        rho t r = staticTruncRho K R δ t r ∧
        pRad t r = staticTruncPRad P R pRadHat δ t r ∧
        pTan t r = staticTruncPTan P R pTanHat δ t r ∧
        u t r = staticTruncU t r) ∨
     (R_max = (R : WithTop ℝ) ∧
      Tendsto δ (𝓝[<] R) (𝓝 0) ∧
      Tendsto (fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0) ∧
      ∀ t ≥ 0, ∀ r ∈ Set.Ico 0 R,
        rho t r = K * δ r ∧
        pRad t r = P + pRadHat (δ r) (avgDensityStatic δ r) ∧
        pTan t r = P + pTanHat (δ r) (avgDensityStatic δ r) ∧
        u t r = 0))

/-- Defining equation for `IsStaticElasticBallOfType`. -/
theorem isStaticElasticBallOfType_def (ty : StaticBallType) (G K P δc R : ℝ)
    (pRadHat pTanHat : ℝ → ℝ → ℝ) (rho pRad pTan u : ℝ → ℝ → ℝ) :
    IsStaticElasticBallOfType ty G K P δc R pRadHat pTanHat rho pRad pTan u ↔
      IsStaticElasticBallWith G K P R pRadHat pTanHat rho pRad pTan u ∧
      ∃ (R_max : WithTop ℝ) (δ : ℝ → ℝ),
        IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max δ ∧
        ty.matchesMaxRadius R_max ∧
        (∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r)) ∧
        (((R : WithTop ℝ) < R_max ∧
          P + pRadHat (δ R) (avgDensityStatic δ R) = 0 ∧
          ∀ t ≥ 0, ∀ r ≥ 0,
            rho t r = staticTruncRho K R δ t r ∧
            pRad t r = staticTruncPRad P R pRadHat δ t r ∧
            pTan t r = staticTruncPTan P R pTanHat δ t r ∧
            u t r = staticTruncU t r) ∨
         (R_max = (R : WithTop ℝ) ∧
          Tendsto δ (𝓝[<] R) (𝓝 0) ∧
          Tendsto (fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0) ∧
          ∀ t ≥ 0, ∀ r ∈ Set.Ico 0 R,
            rho t r = K * δ r ∧
            pRad t r = P + pRadHat (δ r) (avgDensityStatic δ r) ∧
            pTan t r = P + pTanHat (δ r) (avgDensityStatic δ r) ∧
            u t r = 0)) := Iff.rfl

/-- Two maximal static elastic solutions with the same central density `δc` have identical maximal
radius and agree everywhere on `staticInterval R_max`. -/
theorem IsMaximalStaticElasticSol.unique {G K : ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {δc : ℝ}
    {R_max₁ R_max₂ : WithTop ℝ} {δ₁ δ₂ : ℝ → ℝ}
    (h₁ : IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max₁ δ₁)
    (h₂ : IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max₂ δ₂) :
    R_max₁ = R_max₂ ∧ Set.EqOn δ₁ δ₂ (staticInterval R_max₁) := by
  have hle₂₁ := (h₁.2.2 R_max₂ δ₂ h₂.1.1 h₂.2.1).1
  have h₁₂ := h₂.2.2 R_max₁ δ₁ h₁.1.1 h₁.2.1
  exact ⟨le_antisymm h₁₂.1 hle₂₁, h₁₂.2⟩

/-- The central mass density of a static elastic ball of type `ty` equals `K * δc` for all
`t ≥ 0`. -/
theorem IsStaticElasticBallOfType.centralDensity_eq {ty : StaticBallType} {G K P δc R : ℝ}
    {pRadHat pTanHat rho pRad pTan u : ℝ → ℝ → ℝ}
    (h : IsStaticElasticBallOfType ty G K P δc R pRadHat pTanHat rho pRad pTan u)
    {t : ℝ} (ht : 0 ≤ t) : rho t 0 = K * δc := by
  rcases h with ⟨hball, R_max, δ, hmax, _, _, hcase⟩
  rcases hcase with ⟨_, _, heq⟩ | ⟨_, _, _, heq⟩
  · rw [(heq t ht 0 le_rfl).1, staticTruncRho_of_le hball.1.le, hmax.2.1]
  · rw [(heq t ht 0 ⟨le_rfl, hball.1⟩).1, hmax.2.1]

end StaticBallPredicates

/-! ### 3. Center Regularity of `avgDensityStatic` and Composed Pressures -/

section CenterRegularity

private lemma isOpen_posProd : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.prod isOpen_Ioi

private lemma uniqueDiffOn_staticInterval {R : WithTop ℝ} : UniqueDiffOn ℝ (staticInterval R) := by
  cases R with
  | top => simpa using uniqueDiffOn_Ici (0 : ℝ)
  | coe R₀ => simpa using uniqueDiffOn_Ico (0 : ℝ) R₀

private lemma exists_pos_lt_of_pos_withTop {R : WithTop ℝ} (hR : 0 < R) :
    ∃ r₀ > (0 : ℝ), (r₀ : WithTop ℝ) < R := by
  cases R with
  | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top 1⟩
  | coe R₀ =>
    have hR₀ : (0 : ℝ) < R₀ := by exact_mod_cast hR
    exact ⟨R₀ / 2, half_pos hR₀, WithTop.coe_lt_coe.mpr (half_lt_self hR₀)⟩

private lemma tendsto_nhdsGT_zero_of_continuousOn_Icc {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn f (Set.Icc 0 a)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  have hnhds : 𝓝[Set.Ioo 0 a] (0 : ℝ) = 𝓝[>] 0 := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds ha))]
  exact ((hf 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left
    (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds.ge

private lemma hasDerivAt_integral_zero_of_continuousOn_Ioo {f : ℝ → ℝ} {a r : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 a)) (hr : r ∈ Set.Ioo 0 a) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hf.mono Set.Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))

private lemma hasDerivAt_uncurry_comp {f : ℝ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {t a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (g₁ t, g₂ t))
    (h₁ : HasDerivAt g₁ a t) (h₂ : HasDerivAt g₂ b t) :
    HasDerivAt (fun s ↦ f (g₁ s) (g₂ s))
      (a * partialDelta f (g₁ t) (g₂ t) + b * partialEta f (g₁ t) (g₂ t)) t := by
  have hcur : HasDerivAt (fun s ↦ (g₁ s, g₂ s)) (a, b) t := h₁.prodMk h₂
  have hfd := hf.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (g₁ s, g₂ s)) t hcur
  refine hfd.congr_deriv ?_
  have hv : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialDelta_eq_fderiv hf, ← partialEta_eq_fderiv hf]

private lemma avgDensityStatic_sub_zero_eq {R : WithTop ℝ} {δ : ℝ → ℝ}
    (hcont : ContinuousOn δ (staticInterval R)) {r : ℝ} (hr : r ∈ staticIntervalOpen R) :
    avgDensityStatic δ r - δ 0 = (3 / r ^ 3) * ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2 := by
  have hIcc : Set.Icc 0 r ⊆ staticInterval R := icc_subset_staticInterval ⟨hr.1.le, hr.2⟩
  have hi1 : IntervalIntegrable (fun s ↦ δ s * s ^ 2) volume 0 r :=
    ((hcont.mono hIcc).mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hr.1.le
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ δ 0 * s ^ 2) volume 0 r :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 r
  have hsub : ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2 =
      (∫ s in (0 : ℝ)..r, δ s * s ^ 2) - δ 0 * (r ^ 3 / 3) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hsub, avgDensityStatic_of_pos δ hr.1]; field_simp [hr.1.ne']

/-- If `δ` is continuous on `[0, R)`, `C¹` on `(0, R)`, and `δ'(r) → 0` as `r → 0⁺`, then both
the difference quotient `(η(r) - δ(0)) / r` and the radial derivative `η'(r)` of
`η = avgDensityStatic δ` tend to `0` as `r → 0⁺`. -/
theorem tendsto_deriv_avgDensityStatic_zero {R : WithTop ℝ} {δ : ℝ → ℝ} (hR : 0 < R)
    (hcont : ContinuousOn δ (staticInterval R)) (hc1 : ContDiffOn ℝ 1 δ (staticIntervalOpen R))
    (hderiv0 : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (deriv (avgDensityStatic δ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR
  have hIcc : Set.Icc 0 rₐ ⊆ staticInterval R := icc_subset_staticInterval ⟨hrₐpos.le, hrₐR⟩
  have hdiff : ∀ r ∈ staticIntervalOpen R, DifferentiableAt ℝ δ r := fun r hr ↦
    (hc1.differentiableOn one_ne_zero r hr).differentiableAt
      ((isOpen_staticIntervalOpen R).mem_nhds hr)
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hδ0 : Tendsto (fun r ↦ δ r - δ 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos (hcont.mono hIcc)).sub_const (δ 0)
  have hδ_slope : Tendsto (fun r ↦ (δ r - δ 0) / r) (𝓝[>] 0) (𝓝 0) :=
    HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos (f' := deriv δ) (g' := fun _ ↦ 1)
      (fun r hr ↦ (hdiff r ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩
        |>.hasDerivAt).sub_const (δ 0))
      (fun r _ ↦ hasDerivAt_id' r) (fun _ _ ↦ one_ne_zero) hδ0 hid0 (by simpa using hderiv0)
  have hfc : ContinuousOn (fun s ↦ (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
    ((hcont.mono hIcc).sub continuousOn_const).mul (continuousOn_id.pow 2)
  have hFcont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (Set.Icc 0 rₐ) :=
    Set.uIcc_of_le hrₐpos.le ▸ intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hrₐpos.le]; exact hfc.integrableOn_Icc)
  have hF0 : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuousOn_Icc hrₐpos hFcont
  have hG0 : Tendsto (fun r : ℝ ↦ r ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by norm_num : 4 ≠ 0)] using hid0.pow 4
  have hlh := HasDerivAt.lhopital_zero_right_on_Ioo hrₐpos
    (f' := fun r ↦ (δ r - δ 0) * r ^ 2) (g' := fun r ↦ (4 : ℝ) * r ^ 3)
    (fun r hr ↦ hasDerivAt_integral_zero_of_continuousOn_Ioo hfc hr)
    (fun r _ ↦ by simpa using hasDerivAt_pow 4 r)
    (fun r hr ↦ by have hp := hr.1; positivity) hF0 hG0
    ((hδ_slope.div_const 4).congr' (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ by
      field_simp [hr.ne']))
  have hη_slope : Tendsto (fun r ↦ (avgDensityStatic δ r - δ 0) / r) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun r ↦ (avgDensityStatic δ r - δ 0) / r) =ᶠ[𝓝[>] 0]
        fun r ↦ 3 * ((∫ s in (0 : ℝ)..r, (δ s - δ 0) * s ^ 2) / r ^ 4) := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
      rw [avgDensityStatic_sub_zero_eq hcont
        ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩]
      field_simp [hr.1.ne']
    simpa using (hlh.const_mul 3).congr' hev.symm
  have hη'_zero : Tendsto (deriv (avgDensityStatic δ)) (𝓝[>] 0) (𝓝 0) := by
    have hev : deriv (avgDensityStatic δ) =ᶠ[𝓝[>] 0]
        fun r ↦ -3 * ((avgDensityStatic δ r - δ 0) / r - (δ r - δ 0) / r) := by
      filter_upwards [Ioo_mem_nhdsGT hrₐpos] with r hr
      rw [(hasDerivAt_avgDensityStatic hcont
        ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hrₐR.le⟩).deriv]
      field_simp [hr.1.ne']; ring
    simpa using ((hη_slope.sub hδ_slope).const_mul (-3)).congr' hev.symm
  exact ⟨hη_slope, hη'_zero⟩

/-- If `δ` is continuous on `[0, R)`, `C¹` on `(0, R)`, and `δ'(r) → 0` as `r → 0⁺`, then
`avgDensityStatic δ` is `C¹` on the full half-open interval `[0, R)` with vanishing right-hand
derivative limit at `0`. -/
theorem contDiffOn_avgDensityStatic_of_tendsto_deriv {R : WithTop ℝ} {δ : ℝ → ℝ} (hR : 0 < R)
    (hcont : ContinuousOn δ (staticInterval R)) (hc1 : ContDiffOn ℝ 1 δ (staticIntervalOpen R))
    (hderiv0 : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ 1 (avgDensityStatic δ) (staticInterval R) ∧
    Tendsto (deriv (avgDensityStatic δ)) (𝓝[>] 0) (𝓝 0) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  obtain ⟨rₐ, hrₐpos, hrₐR⟩ := exists_pos_lt_of_pos_withTop hR
  obtain ⟨hη_slope, hη'_zero⟩ := tendsto_deriv_avgDensityStatic_zero hR hcont hc1 hderiv0
  have hhd0 : HasDerivWithinAt η 0 (staticInterval R) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsub : staticInterval R \ {0} ⊆ Set.Ioi 0 := fun r hr ↦
      lt_of_le_of_ne hr.1.1 (Ne.symm hr.2)
    exact (hη_slope.mono_left (nhdsWithin_mono _ hsub)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun r _ ↦ by
        rw [slope_def_field, sub_zero]; simp [η])
  have hdw_open : ∀ r ∈ staticIntervalOpen R, derivWithin η (staticInterval R) r = deriv η r :=
    fun r hr ↦ (hasDerivAt_avgDensityStatic hcont hr).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_staticInterval r (staticIntervalOpen_subset_staticInterval R hr))
      |>.trans (hasDerivAt_avgDensityStatic hcont hr).deriv.symm
  have hC1 : ContDiffOn ℝ 1 η (staticInterval R) := by
    rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_staticInterval]
    refine ⟨fun r hr ↦ (eq_or_lt_of_le hr.1).elim (fun h ↦ h ▸ hhd0.differentiableWithinAt)
        fun hrp ↦ (hasDerivAt_avgDensityStatic hcont ⟨hrp, hr.2⟩).differentiableAt
          |>.differentiableWithinAt, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hrp
    · refine continuousWithinAt_zero_of_tendsto_nhdsGT ?_
      rw [hhd0.derivWithin (uniqueDiffOn_staticInterval 0 (zero_mem_staticInterval hR))]
      exact hη'_zero.congr' (eventually_of_mem (Ioo_mem_nhdsGT hrₐpos) fun s hs ↦
        (hdw_open s ⟨hs.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hrₐR.le⟩).symm)
    · have hrO : r ∈ staticIntervalOpen R := ⟨hrp, hr.2⟩
      have hcont_expr : ContinuousOn (fun s ↦ -(3 / s) * (η s - δ s)) (staticIntervalOpen R) :=
        ((continuousOn_const.div continuousOn_id
          fun s (hs : s ∈ staticIntervalOpen R) ↦ hs.1.ne').neg).mul
          (((continuousOn_avgDensityStatic hcont).sub hcont).mono
            (staticIntervalOpen_subset_staticInterval R))
      have hev : derivWithin η (staticInterval R) =ᶠ[𝓝 r]
          fun s ↦ -(3 / s) * (η s - δ s) := by
        filter_upwards [(isOpen_staticIntervalOpen R).mem_nhds hrO] with s hs
        rw [hdw_open s hs, (hasDerivAt_avgDensityStatic hcont hs).deriv]
      exact ((hcont_expr.continuousAt
        ((isOpen_staticIntervalOpen R).mem_nhds hrO)).congr hev.symm).continuousWithinAt
  exact ⟨hC1, hη'_zero⟩

private lemma contDiffOn_staticTrunc_constitutive {P R T : ℝ} {R_max : WithTop ℝ}
    {f : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hRlt : (R : WithTop ℝ) < R_max) (hδ_c1 : ContDiffOn ℝ 1 δ (staticInterval R_max))
    (hη_c1 : ContDiffOn ℝ 1 (avgDensityStatic δ) (staticInterval R_max))
    (hδ_pos : ∀ r ∈ staticInterval R_max, 0 < δ r)
    (hη_pos : ∀ r ∈ staticInterval R_max, 0 < avgDensityStatic δ r) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ if p.2 ≤ R then P + f (δ p.2) (avgDensityStatic δ p.2) else 0)
      (ballRegionClosed T (fun _ ↦ R)) := by
  have hmem : ∀ p ∈ ballRegionClosed T (fun _ ↦ R), p.2 ∈ staticInterval R_max := fun p hp ↦
    ⟨hp.2.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hp.2.2) hRlt⟩
  have hpair : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (δ p.2, avgDensityStatic δ p.2))
      (ballRegionClosed T (fun _ ↦ R)) :=
    (hδ_c1.comp contDiffOn_snd hmem).prodMk (hη_c1.comp contDiffOn_snd hmem)
  have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ P + f (δ p.2) (avgDensityStatic δ p.2))
      (ballRegionClosed T (fun _ ↦ R)) :=
    contDiffOn_const.add ((hf.of_le (by norm_num)).comp hpair fun p hp ↦
      ⟨hδ_pos p.2 (hmem p hp), hη_pos p.2 (hmem p hp)⟩)
  exact hcomp.congr fun p hp ↦ by rw [ite_eq_left hp.2.2]

private lemma tendsto_deriv_staticTrunc_constitutive {P R : ℝ} {R_max : WithTop ℝ}
    {f : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hcont : ContinuousOn δ (staticInterval R_max))
    (hdiff : ∀ r ∈ staticIntervalOpen R_max, DifferentiableAt ℝ δ r)
    (hδ_pos : ∀ r ∈ staticInterval R_max, 0 < δ r)
    (hη_pos : ∀ r ∈ staticInterval R_max, 0 < avgDensityStatic δ r)
    (hδ'_zero : Tendsto (deriv δ) (𝓝[>] 0) (𝓝 0))
    (hη'_zero : Tendsto (deriv (avgDensityStatic δ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (deriv fun r ↦ if r ≤ R then P + f (δ r) (avgDensityStatic δ r) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hIcc : Set.Icc 0 R ⊆ staticInterval R_max := icc_subset_staticInterval ⟨hRpos.le, hRlt⟩
  have hδ0 : 0 < δ 0 := hδ_pos 0 (hIcc ⟨le_rfl, hRpos.le⟩)
  have hδt : Tendsto δ (𝓝[>] 0) (𝓝 (δ 0)) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc hRpos (hcont.mono hIcc)
  have hηt : Tendsto η (𝓝[>] 0) (𝓝 (δ 0)) := by
    simpa [η] using tendsto_nhdsGT_zero_of_continuousOn_Icc hRpos
      ((continuousOn_avgDensityStatic hcont).mono hIcc)
  have hpair : Tendsto (fun r ↦ (δ r, η r)) (𝓝[>] 0) (𝓝 (δ 0, δ 0)) := hδt.prodMk_nhds hηt
  have hpd_c : ContinuousAt (Function.uncurry (partialDelta f)) (δ 0, δ 0) :=
    (contDiffOn_partialDelta (n := 1) hf).continuousOn.continuousAt
      (isOpen_posProd.mem_nhds ⟨hδ0, hδ0⟩)
  have hpe_c : ContinuousAt (Function.uncurry (partialEta f)) (δ 0, δ 0) :=
    (contDiffOn_partialEta (n := 1) hf).continuousOn.continuousAt
      (isOpen_posProd.mem_nhds ⟨hδ0, hδ0⟩)
  have hlim : Tendsto (fun r ↦ deriv δ r * partialDelta f (δ r) (η r) +
      deriv η r * partialEta f (δ r) (η r)) (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun r ↦ deriv δ r * partialDelta f (δ r) (η r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hδ'_zero.mul (hpd_c.tendsto.comp hpair)
    have ht2 : Tendsto (fun r ↦ deriv η r * partialEta f (δ r) (η r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hη'_zero.mul (hpe_c.tendsto.comp hpair)
    simpa using ht1.add ht2
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hRpos] with r hr
  have hrO : r ∈ staticIntervalOpen R_max :=
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hRlt.le⟩
  have hrM : r ∈ staticInterval R_max := staticIntervalOpen_subset_staticInterval R_max hrO
  have hf_diff : DifferentiableAt ℝ (Function.uncurry f) (δ r, η r) :=
    (hf.differentiableOn (by norm_num) (δ r, η r) ⟨hδ_pos r hrM, hη_pos r hrM⟩).differentiableAt
      (isOpen_posProd.mem_nhds ⟨hδ_pos r hrM, hη_pos r hrM⟩)
  have hηd : HasDerivAt η (deriv η r) r :=
    (hasDerivAt_avgDensityStatic hcont hrO).deriv ▸ hasDerivAt_avgDensityStatic hcont hrO
  have hcomp := (hasDerivAt_uncurry_comp hf_diff (hdiff r hrO).hasDerivAt hηd).const_add P
  have hev : (fun s ↦ if s ≤ R then P + f (δ s) (η s) else 0) =ᶠ[𝓝 r]
      fun s ↦ P + f (δ s) (η s) :=
    eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ ite_eq_left hs.2.le
  rw [hev.deriv_eq, hcomp.deriv]

end CenterRegularity

/-! ### 4. General Static Ball Truncation and Uniqueness Theorems -/

section StaticBallTruncation

/-- General static self-gravitating elastic ball truncation construction
(`Polytropic_prestressed12.tex`, §2.6, lines 1315–1321): truncating a strongly regular solution `δ`
of `\eqref{staticsystem}` at an interior radius `R ∈ (0, R_max)` where radial pressure first
vanishes and tangential pressure remains positive on `[0, R)` yields a static self-gravitating
elastic ball solving the full Euler–Poisson elastic system with comoving vacuum boundary on every
`[0, T]` (`T > 0`). -/
theorem isStaticElasticBallWith_of_truncation {G K P κ ν R : ℝ} {R_max : WithTop ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hK : 0 < K) (hP : 0 ≤ P)
    (hsol : IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R_max δ)
    (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpRad_zero : P + pRadHat (δ R) (avgDensityStatic δ R) = 0)
    (hpTan_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pTanHat (δ r) (avgDensityStatic δ r)) :
    IsStaticElasticBallWith G K P R pRadHat pTanHat
      (staticTruncRho K R δ) (staticTruncPRad P R pRadHat δ)
      (staticTruncPTan P R pTanHat δ) staticTruncU := by
  have hbase := hsol.1
  obtain ⟨hη_c1, hη'_zero⟩ :=
    contDiffOn_avgDensityStatic_of_tendsto_deriv hbase.1 hbase.2.1 hbase.2.2.1 hsol.2.2
  have hmem_closed : ∀ {T : ℝ} {p : ℝ × ℝ}, p ∈ ballRegionClosed T (fun _ ↦ R) →
      p.2 ∈ staticInterval R_max := fun hp ↦
    ⟨hp.2.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hp.2.2) hRlt⟩
  have hIco_sub : Set.Ico 0 R ⊆ staticInterval R_max := fun r hr ↦
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hRlt.le⟩
  have hIoo_sub : Set.Ioo 0 R ⊆ staticIntervalOpen R_max := fun r hr ↦
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hRlt.le⟩
  have hρ_tend : ∀ t : ℝ, Tendsto (deriv (staticTruncRho K R δ t)) (𝓝[>] 0) (𝓝 0) := fun t ↦ by
    have hlim : Tendsto (fun r ↦ K * deriv δ r) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsol.2.2.const_mul K
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hRpos] with r hr
    have hev : staticTruncRho K R δ t =ᶠ[𝓝 r] fun s ↦ K * δ s :=
      eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ staticTruncRho_of_le hs.2.le
    rw [hev.deriv_eq, ((hbase.differentiableAt_open (hIoo_sub hr)).hasDerivAt.const_mul K).deriv]
  have hpRad_tend : ∀ t : ℝ, Tendsto (deriv (staticTruncPRad P R pRadHat δ t)) (𝓝[>] 0) (𝓝 0) :=
    fun _ ↦ tendsto_deriv_staticTrunc_constitutive hel.contDiffOn_pRad hRpos hRlt hbase.2.1
      (fun _ hr ↦ hbase.differentiableAt_open hr) hbase.2.2.2.1
      (fun _ hr ↦ hbase.avgDensityStatic_pos hr) hsol.2.2 hη'_zero
  have hpTan_tend : ∀ t : ℝ, Tendsto (deriv (staticTruncPTan P R pTanHat δ t)) (𝓝[>] 0) (𝓝 0) :=
    fun _ ↦ tendsto_deriv_staticTrunc_constitutive hel.contDiffOn_pTan hRpos hRlt hbase.2.1
      (fun _ hr ↦ hbase.differentiableAt_open hr) hbase.2.2.2.1
      (fun _ hr ↦ hbase.avgDensityStatic_pos hr) hsol.2.2 hη'_zero
  have hstat_eq : IsGeneralStaticEq G R (staticTruncRho K R δ 0)
      (staticTruncPRad P R pRadHat δ 0) (staticTruncPTan P R pTanHat δ 0) := by
    have hsolR : IsStaticElasticSol G K pRadHat pTanHat R δ :=
      hbase.mono (WithTop.coe_pos.mpr hRpos) hRlt.le
    have hraw := (isGeneralStaticEq_iff_isStaticElasticSol (P := P) hel hRpos
      (by simpa [staticInterval_coe] using hsolR.2.1)
      (by simpa [staticIntervalOpen_coe] using hsolR.2.2.1)
      (by simpa [staticInterval_coe] using hsolR.2.2.2.1)).mpr hsolR
    intro r hr
    have hEq := hraw r hr
    have hev : staticTruncPRad P R pRadHat δ 0 =ᶠ[𝓝 r]
        fun s ↦ P + pRadHat (δ s) (avgDensityStatic δ s) :=
      eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ staticTruncPRad_of_le hs.2.le
    have hint : ∫ s in (0 : ℝ)..r, staticTruncRho K R δ 0 s * s ^ 2 =
        ∫ s in (0 : ℝ)..r, (K * δ s) * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1.le] at hs
      rw [staticTruncRho_of_le (hs.2.trans hr.2.le)]
    rw [hev.deriv_eq, staticTruncRho_of_le hr.2.le, staticTruncPRad_of_le hr.2.le,
      staticTruncPTan_of_le hr.2.le, hint]
    exact hEq
  refine ⟨hRpos, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun T hT ↦ ?_⟩
  have hdw_const : ∀ (c : ℝ) {t : ℝ}, t ∈ Set.Icc 0 T →
      derivWithin (fun _ : ℝ ↦ c) (Set.Icc 0 T) t = 0 := fun c _ ht ↦
    (hasDerivWithinAt_const _ (Set.Icc 0 T) c).derivWithin (uniqueDiffOn_Icc hT _ ht)
  have hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticTruncRho K R δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    ((contDiffOn_const (c := K)).mul (hsol.2.1.comp contDiffOn_snd fun _ hp ↦ hmem_closed hp)).congr
      fun p hp ↦ staticTruncRho_of_le hp.2.2
  have hpRad_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticTruncPRad P R pRadHat δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    contDiffOn_staticTrunc_constitutive hel.contDiffOn_pRad hRlt hsol.2.1 hη_c1 hbase.2.2.2.1
      fun _ hr ↦ hbase.avgDensityStatic_pos hr
  have hpTan_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticTruncPTan P R pTanHat δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    contDiffOn_staticTrunc_constitutive hel.contDiffOn_pTan hRlt hsol.2.1 hη_c1 hbase.2.2.2.1
      fun _ hr ↦ hbase.avgDensityStatic_pos hr
  have hreg : IsStronglyRegularBallWith T (fun _ ↦ R) (staticTruncRho K R δ)
      (staticTruncPRad P R pRadHat δ) (staticTruncPTan P R pTanHat δ) staticTruncU := by
    refine ⟨hT, fun _ _ ↦ hRpos, contDiffOn_const, fun t _ r hr ↦ ?_,
      ⟨hρ_c1.continuousOn, hρ_c1.mono (ballRegionOpen_subset_ballRegionClosed _ _)⟩,
      ⟨hpRad_c1.continuousOn, hpRad_c1.mono (ballRegionOpen_subset_ballRegionClosed _ _)⟩,
      ⟨hpTan_c1.continuousOn, hpTan_c1.mono (ballRegionOpen_subset_ballRegionClosed _ _)⟩,
      ⟨continuousOn_const, contDiffOn_const⟩,
      fun _ _ _ _ hgt ↦ ⟨staticTruncRho_of_gt hgt, staticTruncPRad_of_gt hgt,
        staticTruncPTan_of_gt hgt, rfl⟩,
      fun t ht ↦ ?_,
      fun t _ ↦ ⟨hρ_tend t, hpRad_tend t, hpTan_tend t⟩,
      ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦
        ⟨by
          change Tendsto (deriv (fun _ : ℝ ↦ (0 : ℝ))) (𝓝[>] 0) (𝓝 0)
          rw [deriv_const']; exact tendsto_const_nhds,
          by simp [staticTruncU]⟩⟩⟩
    · rw [staticTruncRho_of_le hr.2.le, staticTruncPRad_of_le hr.2.le,
        staticTruncPTan_of_le hr.2.le]
      exact ⟨mul_pos hK (hbase.2.2.2.1 r (hIco_sub hr)), hpRad_pos r hr, hpTan_pos r hr⟩
    · have h0 : ∀ τ, staticTruncPRad P R pRadHat δ τ 0 = staticTruncPTan P R pTanHat δ τ 0 :=
        fun _ ↦ by
          rw [staticTruncPRad_of_le hRpos.le, staticTruncPTan_of_le hRpos.le, avgDensityStatic_zero,
            hel.pRad_diag_eq_pTan hbase.pos_zero]
      refine ⟨h0 t, ?_, rfl, hdw_const 0 ht⟩
      congr 1; exact funext h0
  have hsg : IsSelfGravitatingBall G T (fun _ ↦ R) (staticTruncRho K R δ)
      (staticTruncPRad P R pRadHat δ) (staticTruncPTan P R pTanHat δ) staticTruncU :=
    (isSelfGravitatingBall_static_iff hT (staticTruncRho K R δ 0)
      (staticTruncPRad P R pRadHat δ 0) (staticTruncPTan P R pTanHat δ 0)).mpr hstat_eq
  have helBall : IsElasticBallWith K P T (fun _ ↦ R) (staticTruncRho K R δ)
      (staticTruncPRad P R pRadHat δ) (staticTruncPTan P R pTanHat δ) staticTruncU
      pRadHat pTanHat := by
    refine ⟨hK, hP, hreg, ⟨κ, ν, hel⟩, fun t _ r hr ↦ ?_⟩
    have hη_eq : avgDensity K (staticTruncRho K R δ) t r = avgDensityStatic δ r := by
      rw [← avgDensityStatic_eq_avgDensity hK.ne' (staticTruncRho K R δ) t hr.1,
        avgDensityStatic_of_pos _ hr.1, avgDensityStatic_of_pos _ hr.1]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1.le] at hs
      rw [staticTruncRho_of_le (hs.2.trans hr.2.le), mul_div_cancel_left₀ _ hK.ne']
    rw [staticTruncRho_of_le hr.2.le, mul_div_cancel_left₀ _ hK.ne', hη_eq,
      staticTruncPRad_of_le hr.2.le, staticTruncPTan_of_le hr.2.le]
    exact ⟨rfl, rfl⟩
  have hbc : HasComovingVacuumBoundary T (fun _ ↦ R)
      (staticTruncPRad P R pRadHat δ) staticTruncU := fun t ht ↦
    ⟨(hdw_const R ht).symm, by rw [staticTruncPRad_of_le le_rfl, hpRad_zero]⟩
  exact ⟨hreg, hsg, helBall, hbc⟩

/-- Remark after Lemma `\label{propostatic}` (`Polytropic_prestressed12.tex`, line 1310): when the
constitutive function satisfies the weak Baker–Ericksen inequality and `\widehat{a}(d, d) > 0` for
all `d > 0` (with `G > 0`, `K > 0`), interior positivity of the tangential pressure follows
automatically from interior positivity of the radial pressure. -/
theorem isStaticElasticBallWith_of_truncation_of_weakBakerEricksen {G K P κ ν R : ℝ}
    {R_max : WithTop ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hG : 0 < G) (hK : 0 < K) (hP : 0 ≤ P)
    (hadiag : ∀ d > 0, 0 < aHat pRadHat d d) (hBE : SatisfiesWeakBakerEricksen pRadHat pTanHat)
    (hsol : IsStronglyRegularStaticElasticSol G K pRadHat pTanHat R_max δ)
    (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpRad_zero : P + pRadHat (δ R) (avgDensityStatic δ R) = 0) :
    IsStaticElasticBallWith G K P R pRadHat pTanHat
      (staticTruncRho K R δ) (staticTruncPRad P R pRadHat δ)
      (staticTruncPTan P R pTanHat δ) staticTruncU := by
  refine isStaticElasticBallWith_of_truncation hel hK hP hsol hRpos hRlt hpRad_pos hpRad_zero ?_
  intro r hr
  have hmem : r ∈ staticInterval R_max :=
    ⟨hr.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr.2) hRlt.le⟩
  linarith [hpRad_pos r hr, hsol.1.pRad_le_pTan hel hG hK hadiag hBE r hmem]

/-- Truncation of a maximal strongly regular static elastic solution `(R_max, δ)` with type label
`ty` matching `R_max` at an interior first zero `R < R_max` yields a static self-gravitating
elastic ball of type `ty` (Definition `\label{typeballdef}`). -/
theorem isStaticElasticBallOfType_of_truncation {ty : StaticBallType} {G K P κ ν δc R : ℝ}
    {R_max : WithTop ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hK : 0 < K) (hP : 0 ≤ P)
    (hmax : IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max δ)
    (hty : ty.matchesMaxRadius R_max) (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpRad_zero : P + pRadHat (δ R) (avgDensityStatic δ R) = 0)
    (hpTan_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pTanHat (δ r) (avgDensityStatic δ r)) :
    IsStaticElasticBallOfType ty G K P δc R pRadHat pTanHat
      (staticTruncRho K R δ) (staticTruncPRad P R pRadHat δ)
      (staticTruncPTan P R pTanHat δ) staticTruncU :=
  ⟨isStaticElasticBallWith_of_truncation hel hK hP hmax.1 hRpos hRlt hpRad_pos hpRad_zero
      hpTan_pos,
    R_max, δ, hmax, hty, hpRad_pos,
    Or.inl ⟨hRlt, hpRad_zero, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩⟩

/-- Weak Baker–Ericksen version of `isStaticElasticBallOfType_of_truncation`, removing the separate
tangential-pressure positivity hypothesis via Lemma `\label{propostatic}`(iii). -/
theorem isStaticElasticBallOfType_of_truncation_of_weakBakerEricksen {ty : StaticBallType}
    {G K P κ ν δc R : ℝ} {R_max : WithTop ℝ} {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hG : 0 < G) (hK : 0 < K) (hP : 0 ≤ P)
    (hadiag : ∀ d > 0, 0 < aHat pRadHat d d) (hBE : SatisfiesWeakBakerEricksen pRadHat pTanHat)
    (hmax : IsMaximalStaticElasticSol G K pRadHat pTanHat δc R_max δ)
    (hty : ty.matchesMaxRadius R_max) (hRpos : 0 < R) (hRlt : (R : WithTop ℝ) < R_max)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpRad_zero : P + pRadHat (δ R) (avgDensityStatic δ R) = 0) :
    IsStaticElasticBallOfType ty G K P δc R pRadHat pTanHat
      (staticTruncRho K R δ) (staticTruncPRad P R pRadHat δ)
      (staticTruncPTan P R pTanHat δ) staticTruncU :=
  ⟨isStaticElasticBallWith_of_truncation_of_weakBakerEricksen hel hG hK hP hadiag hBE hmax.1
      hRpos hRlt hpRad_pos hpRad_zero,
    R_max, δ, hmax, hty, hpRad_pos,
    Or.inl ⟨hRlt, hpRad_zero, fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩⟩

private lemma continuousOn_extinct_ballRegionClosed {T R : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ico 0 R))
    (hg_zero : Tendsto g (𝓝[<] R) (𝓝 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ if p.2 < R then g p.2 else 0)
      (ballRegionClosed T (fun _ ↦ R)) := by
  intro p hp
  rcases eq_or_lt_of_le hp.2.2 with hpR | hp_lt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg_zero ε hε
    refine ⟨δ₁, hδ₁, fun q hq hdist ↦ ?_⟩
    rw [hpR, ite_eq_right (lt_irrefl R)]
    by_cases hq_lt : q.2 < R
    · rw [ite_eq_left hq_lt]
      have hdist2 : dist q.2 R < δ₁ := by
        rw [Prod.dist_eq] at hdist
        simpa [hpR] using (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hdist
      exact hclose hq_lt hdist2
    · rw [ite_eq_right hq_lt, dist_self]; exact hε
  · have hopen : ballRegionOpen T (fun _ ↦ R) ∈
        𝓝[ballRegionClosed T (fun _ ↦ R)] p := by
      refine mem_nhdsWithin.mpr ⟨{q : ℝ × ℝ | q.2 < R}, isOpen_lt continuous_snd continuous_const,
        hp_lt, fun q ⟨hqlt, hqcl⟩ ↦ ⟨hqcl.1, hqcl.2.1, hqlt⟩⟩
    have hcont_open : ContinuousOn (fun q : ℝ × ℝ ↦ g q.2) (ballRegionOpen T (fun _ ↦ R)) :=
      hg_cont.comp continuousOn_snd fun q hq ↦ hq.2
    have hca : ContinuousWithinAt (fun q : ℝ × ℝ ↦ g q.2) (ballRegionClosed T (fun _ ↦ R)) p :=
      (hcont_open p ⟨hp.1, hp.2.1, hp_lt⟩).mono_of_mem_nhdsWithin hopen
    refine hca.congr_of_eventuallyEq ?_ (ite_eq_left hp_lt)
    exact Filter.mem_of_superset hopen fun q hq ↦ ite_eq_left hq.2.2

/-- Boundary-extinction static self-gravitating elastic ball construction
(`Polytropic_prestressed12.tex`, §2.6 & §4, lines 1315–1321, 1837–1840, 1889): when a strongly
regular static solution `δ` on `[0, R)` has `δ(r) → 0`, `P + pRadHat(δ(r), η(r)) → 0`, and
`P + pTanHat(δ(r), η(r)) → 0` as `r → R⁻` while remaining positive on `[0, R)`, setting the fields
to `0` on `[R, ∞)` produces a static self-gravitating elastic ball of radius `R`. -/
theorem isStaticElasticBallWith_of_extinction {G K P κ ν R : ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hK : 0 < K) (hP : 0 ≤ P)
    (hsol : IsStronglyRegularStaticElasticSol G K pRadHat pTanHat (R : WithTop ℝ) δ)
    (hRpos : 0 < R)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpTan_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pTanHat (δ r) (avgDensityStatic δ r))
    (hδ_zero : Tendsto δ (𝓝[<] R) (𝓝 0))
    (hpRad_zero : Tendsto (fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0))
    (hpTan_zero : Tendsto (fun r ↦ P + pTanHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0)) :
    IsStaticElasticBallWith G K P R pRadHat pTanHat
      (staticExtinctRho K R δ) (staticExtinctPRad P R pRadHat δ)
      (staticExtinctPTan P R pTanHat δ) staticTruncU := by
  have hbase := hsol.1
  obtain ⟨hη_c1, hη'_zero⟩ :=
    contDiffOn_avgDensityStatic_of_tendsto_deriv hbase.1 hbase.2.1 hbase.2.2.1 hsol.2.2
  have hIco : staticInterval (R : WithTop ℝ) = Set.Ico 0 R := staticInterval_coe R
  have hIoo : staticIntervalOpen (R : WithTop ℝ) = Set.Ioo 0 R := staticIntervalOpen_coe R
  have hhalf_pos : 0 < R / 2 := half_pos hRpos
  have hhalf_lt : ((R / 2 : ℝ) : WithTop ℝ) < (R : WithTop ℝ) :=
    WithTop.coe_lt_coe.mpr (half_lt_self hRpos)
  have hρ_tend : ∀ t : ℝ, Tendsto (deriv (staticExtinctRho K R δ t)) (𝓝[>] 0) (𝓝 0) := fun t ↦ by
    have hlim : Tendsto (fun r ↦ K * deriv δ r) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsol.2.2.const_mul K
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hRpos] with r hr
    have hev : staticExtinctRho K R δ t =ᶠ[𝓝 r] fun s ↦ K * δ s :=
      eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ staticExtinctRho_of_lt hs.2
    rw [hev.deriv_eq,
      ((hbase.differentiableAt_open (hIoo ▸ hr)).hasDerivAt.const_mul K).deriv]
  have hpRad_tend : ∀ t : ℝ,
      Tendsto (deriv (staticExtinctPRad P R pRadHat δ t)) (𝓝[>] 0) (𝓝 0) := fun t ↦ by
    have hlim := tendsto_deriv_staticTrunc_constitutive (P := P) (R := R / 2)
      hel.contDiffOn_pRad hhalf_pos hhalf_lt hbase.2.1
      (fun _ hr ↦ hbase.differentiableAt_open hr) hbase.2.2.2.1
      (fun _ hr ↦ hbase.avgDensityStatic_pos hr) hsol.2.2 hη'_zero
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with r hr
    have hev : (fun s ↦ if s ≤ R / 2 then P + pRadHat (δ s) (avgDensityStatic δ s) else 0) =ᶠ[𝓝 r]
        staticExtinctPRad P R pRadHat δ t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      rw [ite_eq_left hs.2.le, staticExtinctPRad_of_lt (hs.2.trans (half_lt_self hRpos))]
    exact hev.deriv_eq
  have hpTan_tend : ∀ t : ℝ,
      Tendsto (deriv (staticExtinctPTan P R pTanHat δ t)) (𝓝[>] 0) (𝓝 0) := fun t ↦ by
    have hlim := tendsto_deriv_staticTrunc_constitutive (P := P) (R := R / 2)
      hel.contDiffOn_pTan hhalf_pos hhalf_lt hbase.2.1
      (fun _ hr ↦ hbase.differentiableAt_open hr) hbase.2.2.2.1
      (fun _ hr ↦ hbase.avgDensityStatic_pos hr) hsol.2.2 hη'_zero
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with r hr
    have hev : (fun s ↦ if s ≤ R / 2 then P + pTanHat (δ s) (avgDensityStatic δ s) else 0) =ᶠ[𝓝 r]
        staticExtinctPTan P R pTanHat δ t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      rw [ite_eq_left hs.2.le, staticExtinctPTan_of_lt (hs.2.trans (half_lt_self hRpos))]
    exact hev.deriv_eq
  have hstat_eq : IsGeneralStaticEq G R (staticExtinctRho K R δ 0)
      (staticExtinctPRad P R pRadHat δ 0) (staticExtinctPTan P R pTanHat δ 0) := by
    have hraw := (isGeneralStaticEq_iff_isStaticElasticSol (P := P) hel hRpos
      (hIco ▸ hbase.2.1) (hIoo ▸ hbase.2.2.1) (hIco ▸ hbase.2.2.2.1)).mpr hbase
    intro r hr
    have hEq := hraw r hr
    have hev : staticExtinctPRad P R pRadHat δ 0 =ᶠ[𝓝 r]
        fun s ↦ P + pRadHat (δ s) (avgDensityStatic δ s) :=
      eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) fun s hs ↦ staticExtinctPRad_of_lt hs.2
    have hint : ∫ s in (0 : ℝ)..r, staticExtinctRho K R δ 0 s * s ^ 2 =
        ∫ s in (0 : ℝ)..r, (K * δ s) * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1.le] at hs
      rw [staticExtinctRho_of_lt (hs.2.trans_lt hr.2)]
    rw [hev.deriv_eq, staticExtinctRho_of_lt hr.2, staticExtinctPRad_of_lt hr.2,
      staticExtinctPTan_of_lt hr.2, hint]
    exact hEq
  refine ⟨hRpos, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun T hT ↦ ?_⟩
  have hdw_const : ∀ (c : ℝ) {t : ℝ}, t ∈ Set.Icc 0 T →
      derivWithin (fun _ : ℝ ↦ c) (Set.Icc 0 T) t = 0 := fun c _ ht ↦
    (hasDerivWithinAt_const _ (Set.Icc 0 T) c).derivWithin (uniqueDiffOn_Icc hT _ ht)
  have hpair_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (δ p.2, avgDensityStatic δ p.2))
      (ballRegionOpen T (fun _ ↦ R)) :=
    (hsol.2.1.comp contDiffOn_snd fun _ hp ↦ hIco.symm ▸ hp.2).prodMk
      (hη_c1.comp contDiffOn_snd fun _ hp ↦ hIco.symm ▸ hp.2)
  have hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticExtinctRho K R δ))
      (ballRegionOpen T (fun _ ↦ R)) :=
    ((contDiffOn_const (c := K)).mul
      (hsol.2.1.comp contDiffOn_snd fun _ hp ↦ hIco.symm ▸ hp.2)).congr
      fun p hp ↦ staticExtinctRho_of_lt hp.2.2
  have hpRad_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticExtinctPRad P R pRadHat δ))
      (ballRegionOpen T (fun _ ↦ R)) :=
    (contDiffOn_const.add ((hel.contDiffOn_pRad.of_le (by norm_num)).comp hpair_c1 fun p hp ↦
      ⟨hbase.2.2.2.1 p.2 (hIco.symm ▸ hp.2),
        hbase.avgDensityStatic_pos (hIco.symm ▸ hp.2)⟩)).congr
      fun p hp ↦ staticExtinctPRad_of_lt hp.2.2
  have hpTan_c1 : ContDiffOn ℝ 1 (Function.uncurry (staticExtinctPTan P R pTanHat δ))
      (ballRegionOpen T (fun _ ↦ R)) :=
    (contDiffOn_const.add ((hel.contDiffOn_pTan.of_le (by norm_num)).comp hpair_c1 fun p hp ↦
      ⟨hbase.2.2.2.1 p.2 (hIco.symm ▸ hp.2),
        hbase.avgDensityStatic_pos (hIco.symm ▸ hp.2)⟩)).congr
      fun p hp ↦ staticExtinctPTan_of_lt hp.2.2
  have hpair_cont : ContinuousOn (fun r ↦ (δ r, avgDensityStatic δ r)) (Set.Ico 0 R) :=
    (hIco ▸ hbase.2.1).prodMk (hIco ▸ continuousOn_avgDensityStatic hbase.2.1)
  have hρ_cont : ContinuousOn (Function.uncurry (staticExtinctRho K R δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    continuousOn_extinct_ballRegionClosed (g := fun r ↦ K * δ r)
      (continuousOn_const.mul (hIco ▸ hbase.2.1))
      (by simpa using hδ_zero.const_mul K)
  have hpRad_cont : ContinuousOn (Function.uncurry (staticExtinctPRad P R pRadHat δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    continuousOn_extinct_ballRegionClosed (g := fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r))
      (continuousOn_const.add (hel.contDiffOn_pRad.continuousOn.comp hpair_cont fun r hr ↦
        ⟨hbase.2.2.2.1 r (hIco.symm ▸ hr), hbase.avgDensityStatic_pos (hIco.symm ▸ hr)⟩))
      hpRad_zero
  have hpTan_cont : ContinuousOn (Function.uncurry (staticExtinctPTan P R pTanHat δ))
      (ballRegionClosed T (fun _ ↦ R)) :=
    continuousOn_extinct_ballRegionClosed (g := fun r ↦ P + pTanHat (δ r) (avgDensityStatic δ r))
      (continuousOn_const.add (hel.contDiffOn_pTan.continuousOn.comp hpair_cont fun r hr ↦
        ⟨hbase.2.2.2.1 r (hIco.symm ▸ hr), hbase.avgDensityStatic_pos (hIco.symm ▸ hr)⟩))
      hpTan_zero
  have hreg : IsStronglyRegularBallWith T (fun _ ↦ R) (staticExtinctRho K R δ)
      (staticExtinctPRad P R pRadHat δ) (staticExtinctPTan P R pTanHat δ) staticTruncU := by
    refine ⟨hT, fun _ _ ↦ hRpos, contDiffOn_const, fun t _ r hr ↦ ?_,
      ⟨hρ_cont, hρ_c1⟩, ⟨hpRad_cont, hpRad_c1⟩, ⟨hpTan_cont, hpTan_c1⟩,
      ⟨continuousOn_const, contDiffOn_const⟩,
      fun _ _ _ _ hgt ↦ ⟨staticExtinctRho_of_ge hgt.le, staticExtinctPRad_of_ge hgt.le,
        staticExtinctPTan_of_ge hgt.le, rfl⟩,
      fun t ht ↦ ?_,
      fun t _ ↦ ⟨hρ_tend t, hpRad_tend t, hpTan_tend t⟩,
      ⟨fun _ ↦ 0, continuousOn_const, fun _ _ ↦
        ⟨by
          change Tendsto (deriv (fun _ : ℝ ↦ (0 : ℝ))) (𝓝[>] 0) (𝓝 0)
          rw [deriv_const']; exact tendsto_const_nhds,
          by simp [staticTruncU]⟩⟩⟩
    · rw [staticExtinctRho_of_lt hr.2, staticExtinctPRad_of_lt hr.2, staticExtinctPTan_of_lt hr.2]
      exact ⟨mul_pos hK (hbase.2.2.2.1 r (hIco.symm ▸ hr)), hpRad_pos r hr, hpTan_pos r hr⟩
    · have h0 : ∀ τ, staticExtinctPRad P R pRadHat δ τ 0 = staticExtinctPTan P R pTanHat δ τ 0 :=
        fun _ ↦ by
          rw [staticExtinctPRad_of_lt hRpos, staticExtinctPTan_of_lt hRpos, avgDensityStatic_zero,
            hel.pRad_diag_eq_pTan hbase.pos_zero]
      refine ⟨h0 t, ?_, rfl, hdw_const 0 ht⟩
      congr 1; exact funext h0
  have hsg : IsSelfGravitatingBall G T (fun _ ↦ R) (staticExtinctRho K R δ)
      (staticExtinctPRad P R pRadHat δ) (staticExtinctPTan P R pTanHat δ) staticTruncU :=
    (isSelfGravitatingBall_static_iff hT (staticExtinctRho K R δ 0)
      (staticExtinctPRad P R pRadHat δ 0) (staticExtinctPTan P R pTanHat δ 0)).mpr hstat_eq
  have helBall : IsElasticBallWith K P T (fun _ ↦ R) (staticExtinctRho K R δ)
      (staticExtinctPRad P R pRadHat δ) (staticExtinctPTan P R pTanHat δ) staticTruncU
      pRadHat pTanHat := by
    refine ⟨hK, hP, hreg, ⟨κ, ν, hel⟩, fun t _ r hr ↦ ?_⟩
    have hη_eq : avgDensity K (staticExtinctRho K R δ) t r = avgDensityStatic δ r := by
      rw [← avgDensityStatic_eq_avgDensity hK.ne' (staticExtinctRho K R δ) t hr.1,
        avgDensityStatic_of_pos _ hr.1, avgDensityStatic_of_pos _ hr.1]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1.le] at hs
      rw [staticExtinctRho_of_lt (hs.2.trans_lt hr.2), mul_div_cancel_left₀ _ hK.ne']
    rw [staticExtinctRho_of_lt hr.2, mul_div_cancel_left₀ _ hK.ne', hη_eq,
      staticExtinctPRad_of_lt hr.2, staticExtinctPTan_of_lt hr.2]
    exact ⟨rfl, rfl⟩
  have hbc : HasComovingVacuumBoundary T (fun _ ↦ R)
      (staticExtinctPRad P R pRadHat δ) staticTruncU := fun t ht ↦
    ⟨(hdw_const R ht).symm, staticExtinctPRad_of_ge le_rfl⟩
  exact ⟨hreg, hsg, helBall, hbc⟩

/-- Boundary-extinction truncation of a maximal strongly regular static elastic solution on
`[0, R)` with vanishing density and pressures at `R` yields a Type A static self-gravitating
elastic ball (Definition `\label{typeballdef}`, zero-boundary-shear case). -/
theorem isStaticElasticBallOfType_of_extinction {G K P κ ν δc R : ℝ}
    {pRadHat pTanHat : ℝ → ℝ → ℝ} {δ : ℝ → ℝ}
    (hel : IsElasticConstitutive κ ν pRadHat pTanHat) (hK : 0 < K) (hP : 0 ≤ P)
    (hmax : IsMaximalStaticElasticSol G K pRadHat pTanHat δc (R : WithTop ℝ) δ)
    (hRpos : 0 < R)
    (hpRad_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pRadHat (δ r) (avgDensityStatic δ r))
    (hpTan_pos : ∀ r ∈ Set.Ico 0 R, 0 < P + pTanHat (δ r) (avgDensityStatic δ r))
    (hδ_zero : Tendsto δ (𝓝[<] R) (𝓝 0))
    (hpRad_zero : Tendsto (fun r ↦ P + pRadHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0))
    (hpTan_zero : Tendsto (fun r ↦ P + pTanHat (δ r) (avgDensityStatic δ r)) (𝓝[<] R) (𝓝 0)) :
    IsStaticElasticBallOfType .typeA G K P δc R pRadHat pTanHat
      (staticExtinctRho K R δ) (staticExtinctPRad P R pRadHat δ)
      (staticExtinctPTan P R pTanHat δ) staticTruncU :=
  ⟨isStaticElasticBallWith_of_extinction hel hK hP hmax.1 hRpos hpRad_pos hpTan_pos
      hδ_zero hpRad_zero hpTan_zero,
    (R : WithTop ℝ), δ, hmax, WithTop.coe_lt_top R, hpRad_pos,
    Or.inr ⟨rfl, hδ_zero, hpRad_zero, fun _ _ _ hr ↦
      ⟨staticExtinctRho_of_lt hr.2, staticExtinctPRad_of_lt hr.2,
        staticExtinctPTan_of_lt hr.2, rfl⟩⟩⟩

private lemma eq_at_right_of_continuousOn_Icc {R : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hRpos : 0 < R) (hc₁ : ContinuousOn f₁ (Set.Icc 0 R)) (hc₂ : ContinuousOn f₂ (Set.Icc 0 R))
    (heq : ∀ r ∈ Set.Ioo 0 R, f₁ r = f₂ r) : f₁ R = f₂ R := by
  have hnhds : 𝓝[Set.Ioo 0 R] R = 𝓝[<] R := by
    rw [← Set.Ioi_inter_Iio, Set.inter_comm,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds hRpos))]
  have ht₁ : Tendsto f₁ (𝓝[<] R) (𝓝 (f₁ R)) :=
    ((hc₁ R ⟨hRpos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds.ge
  have ht₂ : Tendsto f₂ (𝓝[<] R) (𝓝 (f₂ R)) :=
    ((hc₂ R ⟨hRpos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).mono_left hnhds.ge
  exact tendsto_nhds_unique ht₁ (ht₂.congr' (eventually_of_mem (Ioo_mem_nhdsLT hRpos)
    fun r hr ↦ (heq r hr).symm))

/-- Uniqueness of static self-gravitating elastic balls of a given central dimensionless density
`δc`: any two static elastic balls obtained by first-zero or boundary-extinction truncation of a
maximal static solution for `(G, K, P, pRadHat, pTanHat, δc)` have the same `StaticBallType`, the
same radius `R`, and identical physical fields `(rho, pRad, pTan, u)` on `[0, ∞) × [0, ∞)`. -/
theorem isStaticElasticBallOfType_unique {ty₁ ty₂ : StaticBallType} {G K P δc R₁ R₂ : ℝ}
    {pRadHat pTanHat rho₁ pRad₁ pTan₁ u₁ rho₂ pRad₂ pTan₂ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsStaticElasticBallOfType ty₁ G K P δc R₁ pRadHat pTanHat rho₁ pRad₁ pTan₁ u₁)
    (h₂ : IsStaticElasticBallOfType ty₂ G K P δc R₂ pRadHat pTanHat rho₂ pRad₂ pTan₂ u₂) :
    ty₁ = ty₂ ∧ R₁ = R₂ ∧ ∀ t ≥ 0, ∀ r ≥ 0,
      rho₁ t r = rho₂ t r ∧ pRad₁ t r = pRad₂ t r ∧
      pTan₁ t r = pTan₂ t r ∧ u₁ t r = u₂ t r := by
  rcases h₁ with ⟨hball₁, R_max₁, δ₁, hmax₁, hty₁, hpos₁, hcase₁⟩
  rcases h₂ with ⟨hball₂, R_max₂, δ₂, hmax₂, hty₂, hpos₂, hcase₂⟩
  obtain ⟨hRmax, hδ_eq⟩ := hmax₁.unique hmax₂
  have hη_eq : Set.EqOn (avgDensityStatic δ₁) (avgDensityStatic δ₂) (staticInterval R_max₁) :=
    avgDensityStatic_congr hδ_eq
  have hty : ty₁ = ty₂ :=
    StaticBallType.eq_of_matchesMaxRadius (hRmax ▸ hty₁) hty₂
  have hR₁le : (R₁ : WithTop ℝ) ≤ R_max₁ := hcase₁.elim (fun h ↦ h.1.le) (fun h ↦ h.1.ge)
  have hR₂le : (R₂ : WithTop ℝ) ≤ R_max₁ :=
    hRmax ▸ hcase₂.elim (fun h ↦ h.1.le) (fun h ↦ h.1.ge)
  have hR : R₁ = R₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hR₁lt : (R₁ : WithTop ℝ) < R_max₁ :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt) hR₂le
      rcases hcase₁ with ⟨_, hzero₁, _⟩ | ⟨hRmax₁, _⟩
      · have hmem : R₁ ∈ staticInterval R_max₁ := ⟨hball₁.1.le, hR₁lt⟩
        have hpos := hpos₂ R₁ ⟨hball₁.1.le, hlt⟩
        rw [← hδ_eq hmem, ← hη_eq hmem] at hpos
        linarith
      · exact (hRmax₁ ▸ hR₁lt).false
    · have hR₂lt : (R₂ : WithTop ℝ) < R_max₁ :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hgt) hR₁le
      rcases hcase₂ with ⟨_, hzero₂, _⟩ | ⟨hRmax₂, _⟩
      · have hmem : R₂ ∈ staticInterval R_max₁ := ⟨hball₂.1.le, hR₂lt⟩
        have hpos := hpos₁ R₂ ⟨hball₂.1.le, hgt⟩
        rw [hδ_eq hmem, hη_eq hmem] at hpos
        linarith
      · exact ((hRmax ▸ hRmax₂) ▸ hR₂lt).false
  refine ⟨hty, hR, fun t ht r hr ↦ ?_⟩
  rcases hcase₁ with ⟨hR₁lt, _, heq₁⟩ | ⟨hRmax₁, _, _, heq₁⟩
  · rcases hcase₂ with ⟨_, _, heq₂⟩ | ⟨hRmax₂, _⟩
    · rcases heq₁ t ht r hr with ⟨hρ₁, hpR₁, hpT₁, hu₁⟩
      rcases heq₂ t ht r hr with ⟨hρ₂, hpR₂, hpT₂, hu₂⟩
      rw [hρ₁, hρ₂, hpR₁, hpR₂, hpT₁, hpT₂, hu₁, hu₂, hR]
      by_cases hle : r ≤ R₂
      · have hmem : r ∈ staticInterval R_max₁ :=
          ⟨hr, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hR ▸ hle)) hR₁lt⟩
        rw [staticTruncRho_of_le hle, staticTruncRho_of_le hle,
          staticTruncPRad_of_le hle, staticTruncPRad_of_le hle,
          staticTruncPTan_of_le hle, staticTruncPTan_of_le hle,
          hδ_eq hmem, hη_eq hmem]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · have hgt : R₂ < r := lt_of_not_ge hle
        rw [staticTruncRho_of_gt hgt, staticTruncRho_of_gt hgt,
          staticTruncPRad_of_gt hgt, staticTruncPRad_of_gt hgt,
          staticTruncPTan_of_gt hgt, staticTruncPTan_of_gt hgt]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ((hRmax ▸ hRmax₂) ▸ (hR ▸ hR₁lt)).false.elim
  · rcases hcase₂ with ⟨hR₂lt, _⟩ | ⟨_, _, _, heq₂⟩
    · exact (hRmax₁ ▸ (hR ▸ (hRmax ▸ hR₂lt))).false.elim
    · have hIco_eq : ∀ s ∈ Set.Ico 0 R₁,
          rho₁ t s = rho₂ t s ∧ pRad₁ t s = pRad₂ t s ∧
          pTan₁ t s = pTan₂ t s ∧ u₁ t s = u₂ t s := fun s hs ↦ by
        have hmem : s ∈ staticInterval R_max₁ := by
          rw [hRmax₁, staticInterval_coe]; exact hs
        rcases heq₁ t ht s hs with ⟨hρ₁, hpR₁, hpT₁, hu₁⟩
        rcases heq₂ t ht s (hR ▸ hs) with ⟨hρ₂, hpR₂, hpT₂, hu₂⟩
        rw [hρ₁, hρ₂, hpR₁, hpR₂, hpT₁, hpT₂, hu₁, hu₂, hδ_eq hmem, hη_eq hmem]
        exact ⟨rfl, rfl, rfl, rfl⟩
      rcases lt_trichotomy r R₁ with hlt | heqr | hgt
      · exact hIco_eq r ⟨hr, hlt⟩
      · rw [heqr]
        have hT : 0 < t + 1 := by linarith
        have htT : t ∈ Set.Icc 0 (t + 1) := ⟨ht, by linarith⟩
        have hreg₁ := (hball₁.2.2.2 (t + 1) hT).1
        have hreg₂ := (hball₂.2.2.2 (t + 1) hT).1
        have hcont₁ : ∀ {f : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry f) (ballRegionClosed (t + 1) (fun _ ↦ R₁)) →
            ContinuousOn (f t) (Set.Icc 0 R₁) := fun hf ↦
          hf.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨htT, hs⟩
        have hcont₂ : ∀ {f : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry f) (ballRegionClosed (t + 1) (fun _ ↦ R₂)) →
            ContinuousOn (f t) (Set.Icc 0 R₁) := fun hf ↦
          hf.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨htT, hR ▸ hs⟩
        refine ⟨eq_at_right_of_continuousOn_Icc hball₁.1 (hcont₁ hreg₁.2.2.2.2.1.1)
            (hcont₂ hreg₂.2.2.2.2.1.1) fun s hs ↦ (hIco_eq s ⟨hs.1.le, hs.2⟩).1,
          eq_at_right_of_continuousOn_Icc hball₁.1 (hcont₁ hreg₁.2.2.2.2.2.1.1)
            (hcont₂ hreg₂.2.2.2.2.2.1.1) fun s hs ↦ (hIco_eq s ⟨hs.1.le, hs.2⟩).2.1,
          eq_at_right_of_continuousOn_Icc hball₁.1 (hcont₁ hreg₁.2.2.2.2.2.2.1.1)
            (hcont₂ hreg₂.2.2.2.2.2.2.1.1) fun s hs ↦ (hIco_eq s ⟨hs.1.le, hs.2⟩).2.2.1,
          by rw [hball₁.2.1, hball₂.2.1]⟩
      · have hT : 0 < t + 1 := by linarith
        have htT : t ∈ Set.Icc 0 (t + 1) := ⟨ht, by linarith⟩
        have hz₁ := (hball₁.2.2.2 (t + 1) hT).1.2.2.2.2.2.2.2.2.1 t htT r hr hgt
        have hz₂ := (hball₂.2.2.2 (t + 1) hT).1.2.2.2.2.2.2.2.2.1 t htT r hr (hR ▸ hgt)
        rw [hz₁.1, hz₁.2.1, hz₁.2.2.1, hz₁.2.2.2, hz₂.1, hz₂.2.1, hz₂.2.2.1, hz₂.2.2.2]
        exact ⟨rfl, rfl, rfl, rfl⟩

end StaticBallTruncation

end

end Papers.arxiv_2104_11126
