module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core PDE Residuals, Classical Solution Predicates, and Affine Projectable Vector Fields

Foundational third-order scalar jet residuals, classical solution predicates, and the unified
nine-parameter affine projectable point vector field family `affineGen` for Paliathanasis and
Leach, *"Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation"*
(`arXiv:2107.01647v1`), built on `Manifold.ScalarJet3 3` and `Manifold.ScalarPdeVectorField 3`.

Independent coordinates on `Fin 3 → ℝ` are indexed as `0 ↦ t`, `1 ↦ x`, `2 ↦ z`.

## Main declarations

- `mkCoord`: coordinate constructor `![t, x, z]` on `Fin 3 → ℝ`.
- `qzkPde`, `genQzkPde`, `timeVarQzkPde`: third-order scalar jet residuals for equations (1), (2),
  and (3) (`\label{kz.02}`, `\label{kz.03}`, `\label{kz.04}`).
- `IsClassicalQzkSolOn`, `IsClassicalGenQzkSolOn`, `IsClassicalTimeVarQzkSolOn`: classical `C³`
  solution predicates on subsets of `ℝ³`.
- `affineGen`, `affineGen_eq_iff`, `isSmooth_affineGen`, `lieBracket_affineGen`,
  `prolong1_affineGen_zero`, `prolong1_affineGen_two`, `prolong3_affineGen_222`,
  `prolong3_affineGen_112`: closed-form smoothness, injectivity, Lie bracket, and prolongation
  calculus for nine-parameter affine projectable point vector fields.

## Source correspondence

- `main.tex`, `\label{kz.02}` (lines 117–119), `\label{kz.03}`
  (lines 135–137), `\label{kz.04}` (lines 144–147), and Section 2 (`\label{sec2}`, lines 169–213).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold
open scoped ContDiff

/-! ### 1. Spacetime coordinates `(t, x, z)` on `Fin 3 → ℝ` -/

/-- Spacetime tuple `(t, x, z)` in `Fin 3 → ℝ` with `0 ↦ t`, `1 ↦ x`, `2 ↦ z`. -/
def mkCoord (t x z : ℝ) : Fin 3 → ℝ := ![t, x, z]

theorem mkCoord_def (t x z : ℝ) : mkCoord t x z = ![t, x, z] := by rfl

@[simp] theorem mkCoord_zero (t x z : ℝ) : mkCoord t x z 0 = t := by rfl
@[simp] theorem mkCoord_one (t x z : ℝ) : mkCoord t x z 1 = x := by rfl
@[simp] theorem mkCoord_two (t x z : ℝ) : mkCoord t x z 2 = z := by rfl

/-! ### 2. Third-order scalar PDE residuals and classical solution predicates -/

/-- Generalized `(2+1)` quantum Zakharov–Kuznetsov 3-jet residual
`u_t + f(u) u_z + u_{zzz} + u_{xxz}` (`\label{kz.03}`). -/
def genQzkPde (f : ℝ → ℝ) (q : ScalarJet3 3) : ℝ :=
  q.2.2.1 0 + f q.2.1 * q.2.2.1 2 + q.2.2.2.2 2 2 2 + q.2.2.2.2 1 1 2

theorem genQzkPde_def (f : ℝ → ℝ) (q : ScalarJet3 3) :
    genQzkPde f q = q.2.2.1 0 + f q.2.1 * q.2.2.1 2 + q.2.2.2.2 2 2 2 + q.2.2.2.2 1 1 2 := by
  rfl

@[simp]
theorem genQzkPde_apply (f : ℝ → ℝ) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    genQzkPde f (w, u, u₁, u₂, u₃) = u₁ 0 + f u * u₁ 2 + u₃ 2 2 2 + u₃ 1 1 2 := by rfl

/-- Standard `(2+1)` quantum Zakharov–Kuznetsov 3-jet residual
`u_t + u u_z + u_{zzz} + u_{xxz}` (`\label{kz.02}`). -/
def qzkPde (q : ScalarJet3 3) : ℝ :=
  q.2.2.1 0 + q.2.1 * q.2.2.1 2 + q.2.2.2.2 2 2 2 + q.2.2.2.2 1 1 2

theorem qzkPde_def (q : ScalarJet3 3) :
    qzkPde q = q.2.2.1 0 + q.2.1 * q.2.2.1 2 + q.2.2.2.2 2 2 2 + q.2.2.2.2 1 1 2 := by rfl

@[simp]
theorem qzkPde_apply (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    qzkPde (w, u, u₁, u₂, u₃) = u₁ 0 + u * u₁ 2 + u₃ 2 2 2 + u₃ 1 1 2 := by rfl

@[simp]
theorem genQzkPde_id : genQzkPde id = qzkPde := by rfl

/-- Time-varying `(2+1)` quantum Zakharov–Kuznetsov 3-jet residual
`u_t + δ(t) u u_z + λ(t) u_{zzz} + ε(t) u_{xxz}` (`\label{kz.04}`). -/
def timeVarQzkPde (δ lam eps : ℝ → ℝ) (q : ScalarJet3 3) : ℝ :=
  q.2.2.1 0 + δ (q.1 0) * q.2.1 * q.2.2.1 2 +
    lam (q.1 0) * q.2.2.2.2 2 2 2 + eps (q.1 0) * q.2.2.2.2 1 1 2

theorem timeVarQzkPde_def (δ lam eps : ℝ → ℝ) (q : ScalarJet3 3) :
    timeVarQzkPde δ lam eps q =
      q.2.2.1 0 + δ (q.1 0) * q.2.1 * q.2.2.1 2 +
        lam (q.1 0) * q.2.2.2.2 2 2 2 + eps (q.1 0) * q.2.2.2.2 1 1 2 := by rfl

@[simp]
theorem timeVarQzkPde_apply (δ lam eps : ℝ → ℝ) (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    timeVarQzkPde δ lam eps (w, u, u₁, u₂, u₃) =
      u₁ 0 + δ (w 0) * u * u₁ 2 + lam (w 0) * u₃ 2 2 2 + eps (w 0) * u₃ 1 1 2 := by rfl

@[simp]
theorem timeVarQzkPde_const_one :
    timeVarQzkPde (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = qzkPde := by
  funext ⟨w, u, u₁, u₂, u₃⟩
  simp

/-- Classical `C³` solution of the generalized `(2+1)` qZK equation on `S ⊆ ℝ³`. -/
def IsClassicalGenQzkSolOn (f : ℝ → ℝ) (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, genQzkPde f (jet3Ext u w) = 0

theorem isClassicalGenQzkSolOn_def (f : ℝ → ℝ) (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalGenQzkSolOn f S u =
      (ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, genQzkPde f (jet3Ext u w) = 0) := by rfl

@[simp]
theorem isClassicalGenQzkSolOn_iff (f : ℝ → ℝ) (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalGenQzkSolOn f S u ↔
      ContDiffOn ℝ 3 u S ∧
        ∀ w ∈ S, spatialPartial 0 u w + f (u w) * spatialPartial 2 u w +
          spatialPartial 2 (spatialPartial 2 (spatialPartial 2 u)) w +
          spatialPartial 1 (spatialPartial 1 (spatialPartial 2 u)) w = 0 := by
  simp [IsClassicalGenQzkSolOn, jet3Ext_def]

/-- Classical `C³` solution of the standard `(2+1)` qZK equation on `S ⊆ ℝ³`. -/
def IsClassicalQzkSolOn (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, qzkPde (jet3Ext u w) = 0

theorem isClassicalQzkSolOn_def (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalQzkSolOn S u = (ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, qzkPde (jet3Ext u w) = 0) := by rfl

@[simp]
theorem isClassicalQzkSolOn_iff (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalQzkSolOn S u ↔
      ContDiffOn ℝ 3 u S ∧
        ∀ w ∈ S, spatialPartial 0 u w + u w * spatialPartial 2 u w +
          spatialPartial 2 (spatialPartial 2 (spatialPartial 2 u)) w +
          spatialPartial 1 (spatialPartial 1 (spatialPartial 2 u)) w = 0 := by
  simp [IsClassicalQzkSolOn, jet3Ext_def]

theorem isClassicalGenQzkSolOn_id_iff (S : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalGenQzkSolOn id S u ↔ IsClassicalQzkSolOn S u := by
  simp

/-- Classical `C³` solution of the time-varying `(2+1)` qZK equation on `S ⊆ ℝ³`. -/
def IsClassicalTimeVarQzkSolOn (δ lam eps : ℝ → ℝ) (S : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, timeVarQzkPde δ lam eps (jet3Ext u w) = 0

theorem isClassicalTimeVarQzkSolOn_def (δ lam eps : ℝ → ℝ) (S : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalTimeVarQzkSolOn δ lam eps S u =
      (ContDiffOn ℝ 3 u S ∧ ∀ w ∈ S, timeVarQzkPde δ lam eps (jet3Ext u w) = 0) := by rfl

@[simp]
theorem isClassicalTimeVarQzkSolOn_iff (δ lam eps : ℝ → ℝ) (S : Set (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → ℝ) :
    IsClassicalTimeVarQzkSolOn δ lam eps S u ↔
      ContDiffOn ℝ 3 u S ∧
        ∀ w ∈ S, spatialPartial 0 u w + δ (w 0) * u w * spatialPartial 2 u w +
          lam (w 0) * spatialPartial 2 (spatialPartial 2 (spatialPartial 2 u)) w +
          eps (w 0) * spatialPartial 1 (spatialPartial 1 (spatialPartial 2 u)) w = 0 := by
  simp [IsClassicalTimeVarQzkSolOn, jet3Ext_def]

/-! ### 3. Master nine-parameter affine projectable generator family -/

/-- Nine-parameter affine projectable point vector field
`(a₀ t + b₀) ∂_t + (a₁ x + b₁) ∂_x + (a₂ z + c₂ t + b₂) ∂_z + (α u + β) ∂_u` on `ℝ³ × ℝ`. -/
def affineGen (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) : ScalarPdeVectorField 3 where
  xi w _ := ![a₀ * w 0 + b₀, a₁ * w 1 + b₁, a₂ * w 2 + c₂ * w 0 + b₂]
  eta _ u := α * u + β

theorem affineGen_def (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β =
      ⟨fun w _ ↦ ![a₀ * w 0 + b₀, a₁ * w 1 + b₁, a₂ * w 2 + c₂ * w 0 + b₂],
       fun _ u ↦ α * u + β⟩ := by rfl

@[simp]
theorem affineGen_xi_zero (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi w u 0 = a₀ * w 0 + b₀ := by rfl

@[simp]
theorem affineGen_xi_one (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi w u 1 = a₁ * w 1 + b₁ := by rfl

@[simp]
theorem affineGen_xi_two (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi w u 2 = a₂ * w 2 + c₂ * w 0 + b₂ := by rfl

@[simp]
theorem affineGen_eta (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).eta w u = α * u + β := by rfl

@[simp]
theorem affineGen_zero : affineGen 0 0 0 0 0 0 0 0 0 = (0 : ScalarPdeVectorField 3) := by
  ext w u i
  · fin_cases i <;> simp
  · simp

theorem affineGen_add (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ) :
    affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β + affineGen a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' =
      affineGen (a₀ + a₀') (b₀ + b₀') (a₁ + a₁') (b₁ + b₁') (a₂ + a₂') (c₂ + c₂')
        (b₂ + b₂') (α + α') (β + β') := by
  ext w u i
  · fin_cases i <;> simp <;> ring
  · simp; ring

theorem affineGen_neg (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    -affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β =
      affineGen (-a₀) (-b₀) (-a₁) (-b₁) (-a₂) (-c₂) (-b₂) (-α) (-β) := by
  ext w u i
  · fin_cases i <;> simp <;> ring
  · simp; ring

theorem affineGen_sub (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ) :
    affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β - affineGen a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' =
      affineGen (a₀ - a₀') (b₀ - b₀') (a₁ - a₁') (b₁ - b₁') (a₂ - a₂') (c₂ - c₂')
        (b₂ - b₂') (α - α') (β - β') := by
  ext w u i
  · fin_cases i <;> simp <;> ring
  · simp; ring

theorem affineGen_smul (r a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    r • affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β =
      affineGen (r * a₀) (r * b₀) (r * a₁) (r * b₁) (r * a₂) (r * c₂)
        (r * b₂) (r * α) (r * β) := by
  ext w u i
  · fin_cases i <;> simp <;> ring
  · simp; ring

/-- Injectivity of `affineGen` in all nine real parameters. -/
theorem affineGen_eq_iff {a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ} :
    affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β = affineGen a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' ↔
      a₀ = a₀' ∧ b₀ = b₀' ∧ a₁ = a₁' ∧ b₁ = b₁' ∧ a₂ = a₂' ∧ c₂ = c₂' ∧ b₂ = b₂' ∧
        α = α' ∧ β = β' := by
  constructor
  · intro h
    have hxi00 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi 0 0 0) h
    have hxi10 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi (mkCoord 1 0 0) 0 0) h
    have hxi01 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi 0 0 1) h
    have hxi11 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi (mkCoord 0 1 0) 0 1) h
    have hxi02 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi 0 0 2) h
    have hxi12 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi (mkCoord 0 0 1) 0 2) h
    have hxi22 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.xi (mkCoord 1 0 0) 0 2) h
    have heta0 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.eta 0 0) h
    have heta1 := congrArg (fun X : ScalarPdeVectorField 3 ↦ X.eta 0 1) h
    simp at hxi00 hxi10 hxi01 hxi11
    simp at hxi02 hxi12 hxi22 heta0 heta1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

private lemma contDiff_coord_fst (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst

/-- Every `affineGen` point vector field is `C^∞`-smooth on `ℝ³ × ℝ`. -/
theorem isSmooth_affineGen (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).IsSmooth := by
  refine ScalarPdeVectorField.isSmooth_iff.mpr
    ⟨contDiff_pi.mpr fun i ↦ ?_, (contDiff_const.mul contDiff_snd).add contDiff_const⟩
  fin_cases i
  · exact (contDiff_const.mul (contDiff_coord_fst 0)).add contDiff_const
  · exact (contDiff_const.mul (contDiff_coord_fst 1)).add contDiff_const
  · exact ((contDiff_const.mul (contDiff_coord_fst 2)).add
      (contDiff_const.mul (contDiff_coord_fst 0))).add contDiff_const

private lemma fderiv_affine_base (k₀ k₁ k₂ ku kc : ℝ) (w : Fin 3 → ℝ) (u : ℝ)
    (v : (Fin 3 → ℝ) × ℝ) :
    fderiv ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
        k₀ * q.1 0 + k₁ * q.1 1 + k₂ * q.1 2 + ku * q.2 + kc) (w, u) v =
      k₀ * v.1 0 + k₁ * v.1 1 + k₂ * v.1 2 + ku * v.2 := by
  let L : (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ :=
    k₀ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      k₁ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      k₂ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)) +
      ku • ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ
  have h : HasFDerivAt (fun q : (Fin 3 → ℝ) × ℝ ↦ L q + kc) L (w, u) := by
    simpa using L.hasFDerivAt.add_const kc
  have heq : (fun q : (Fin 3 → ℝ) × ℝ ↦
      k₀ * q.1 0 + k₁ * q.1 1 + k₂ * q.1 2 + ku * q.2 + kc) = fun q ↦ L q + kc := by
    funext q; simp [L]
  rw [heq, h.fderiv]
  simp [L]

/-- Exact closed-form Lie bracket of two `affineGen` point vector fields. -/
theorem lieBracket_affineGen
    (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).lieBracket
        (affineGen a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β') =
      affineGen 0 (b₀ * a₀' - b₀' * a₀) 0 (b₁ * a₁' - b₁' * a₁) 0
        (a₀ * c₂' + c₂ * a₂' - (a₀' * c₂ + c₂' * a₂))
        (b₀ * c₂' + b₂ * a₂' - (b₀' * c₂ + b₂' * a₂))
        0 (β * α' - β' * α) := by
  let X := affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β
  let Y := affineGen a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β'
  change X.lieBracket Y = _
  ext w u i
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ScalarPdeVectorField.lieBracket_xi,
        ScalarPdeVectorField.actionBase_def, X, Y, affineGen_xi_zero]
      have h1 := fderiv_affine_base a₀' 0 0 0 b₀' w u (X.xi w u, X.eta w u)
      have h2 := fderiv_affine_base a₀ 0 0 0 b₀ w u (Y.xi w u, Y.eta w u)
      simp only [zero_mul, add_zero] at h1 h2
      rw [h1, h2]
      simp [X, Y]; ring
    · simp only [Fin.mk_one, Fin.isValue, ScalarPdeVectorField.lieBracket_xi,
        ScalarPdeVectorField.actionBase_def, X, Y, affineGen_xi_one]
      have h1 := fderiv_affine_base 0 a₁' 0 0 b₁' w u (X.xi w u, X.eta w u)
      have h2 := fderiv_affine_base 0 a₁ 0 0 b₁ w u (Y.xi w u, Y.eta w u)
      simp only [zero_mul, zero_add, add_zero] at h1 h2
      rw [h1, h2]
      simp [X, Y]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, ScalarPdeVectorField.lieBracket_xi,
        ScalarPdeVectorField.actionBase_def, X, Y, affineGen_xi_two]
      have h1 := fderiv_affine_base c₂' 0 a₂' 0 b₂' w u (X.xi w u, X.eta w u)
      have h2 := fderiv_affine_base c₂ 0 a₂ 0 b₂ w u (Y.xi w u, Y.eta w u)
      have e1 : (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂' * q.1 2 + c₂' * q.1 0 + b₂') =
          fun q ↦ c₂' * q.1 0 + 0 * q.1 1 + a₂' * q.1 2 + 0 * q.2 + b₂' := by
        funext q; ring
      have e2 : (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂ * q.1 2 + c₂ * q.1 0 + b₂) =
          fun q ↦ c₂ * q.1 0 + 0 * q.1 1 + a₂ * q.1 2 + 0 * q.2 + b₂ := by
        funext q; ring
      rw [e1, e2, h1, h2]
      simp [X, Y]; ring
  · simp only [ScalarPdeVectorField.lieBracket_eta, ScalarPdeVectorField.actionBase_def,
      X, Y, affineGen_eta]
    have h1 := fderiv_affine_base 0 0 0 α' β' w u (X.xi w u, X.eta w u)
    have h2 := fderiv_affine_base 0 0 0 α β w u (Y.xi w u, Y.eta w u)
    simp only [zero_mul, zero_add, X, Y, affineGen_eta] at h1 h2
    rw [h1, h2]
    ring

/-! ### 4. Closed-form prolongations of `affineGen` -/

private lemma spatialPartial_affine3 (i : Fin 3) (k₀ k₁ k₂ kc : ℝ) (w : Fin 3 → ℝ) :
    spatialPartial i (fun y : Fin 3 → ℝ ↦ k₀ * y 0 + k₁ * y 1 + k₂ * y 2 + kc) w =
      ![k₀, k₁, k₂] i := by
  let e : Fin 3 → ℝ := Pi.single i 1
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    k₀ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
      k₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      k₂ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have h : HasDerivAt (fun τ : ℝ ↦ L (w + τ • e) + kc) (L e) 0 := by
    have hline : HasDerivAt (fun τ : ℝ ↦ w + τ • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
    simpa using (L.hasFDerivAt.comp_hasDerivAt 0 hline).add_const kc
  have heq : (fun τ : ℝ ↦ k₀ * (w + τ • e) 0 + k₁ * (w + τ • e) 1 + k₂ * (w + τ • e) 2 + kc) =
      fun τ ↦ L (w + τ • e) + kc := by
    funext τ; simp [L]
  rw [spatialPartial_def]
  change deriv (fun τ : ℝ ↦ k₀ * (w + τ • e) 0 + k₁ * (w + τ • e) 1 +
      k₂ * (w + τ • e) 2 + kc) 0 = _
  rw [heq, h.deriv]
  fin_cases i <;> simp [L, e]

private lemma pdeTotalDeriv1_affineGen_eta (i : Fin 3) (α β : ℝ) :
    (fun q : ScalarJet1 3 ↦ pdeTotalDeriv1 i (fun s : (Fin 3 → ℝ) × ℝ ↦ α * s.2 + β)
        q.1 q.2.1 q.2.2) = fun q ↦ α * q.2.2 i := by
  funext ⟨w, u, u₁⟩
  rw [pdeTotalDeriv1_def]
  have h := fderiv_affine_base 0 0 0 α β w u (Pi.single i 1, u₁ i)
  simpa using h

private lemma pdeTotalDeriv2_u1_mul (i j : Fin 3) (α : ℝ) :
    (fun q : ScalarJet2 3 ↦ pdeTotalDeriv2 i (fun r : ScalarJet1 3 ↦ α * r.2.2 j)
        q.1 q.2.1 q.2.2.1 q.2.2.2) = fun q ↦ α * q.2.2.2 i j := by
  funext ⟨w, u, u₁, u₂⟩
  rw [pdeTotalDeriv2_def]
  let L : ScalarJet1 3 →L[ℝ] ℝ :=
    α • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (ℝ × (Fin 3 → ℝ)))))
  have h : HasFDerivAt (fun r : ScalarJet1 3 ↦ L r) L (w, u, u₁) := L.hasFDerivAt
  change fderiv ℝ (fun r : ScalarJet1 3 ↦ L r) (w, u, u₁) (Pi.single i 1, u₁ i, u₂ i) = _
  rw [h.fderiv]
  simp [L]

private lemma pdeTotalDeriv3_u2_mul (i j k : Fin 3) (α : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 3 ↦ α * q.2.2.2 j k) w u u₁ u₂ u₃ = α * u₃ i j k := by
  rw [pdeTotalDeriv3_def]
  let L : ScalarJet2 3 →L[ℝ] ℝ :=
    α • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) j).comp
        (((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _))))
  have h : HasFDerivAt (fun q : ScalarJet2 3 ↦ L q) L (w, u, u₁, u₂) := L.hasFDerivAt
  change fderiv ℝ (fun q : ScalarJet2 3 ↦ L q) (w, u, u₁, u₂)
      (Pi.single i 1, u₁ i, u₂ i, u₃ i) = _
  rw [h.fderiv]
  simp [L]

/-- First prolongation of `affineGen` along `t` (`i = 0`). -/
theorem prolong1_affineGen_zero (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong1 w u u₁ 0 =
      (α - a₀) * u₁ 0 - c₂ * u₁ 2 := by
  rw [ScalarPdeVectorField.prolong1_def]
  simp only [affineGen_eta]
  have heta := congrFun (pdeTotalDeriv1_affineGen_eta 0 α β) (w, u, u₁)
  simp only at heta
  rw [heta]
  have h0 : pdeTotalDeriv1 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ a₀ * q.1 0 + b₀) w u u₁ = a₀ := by
    rw [pdeTotalDeriv1_def]
    simpa using fderiv_affine_base a₀ 0 0 0 b₀ w u (Pi.single 0 1, u₁ 0)
  have h1 : pdeTotalDeriv1 0 (fun q : (Fin 3 → ℝ) × ℝ ↦ a₁ * q.1 1 + b₁) w u u₁ = 0 := by
    rw [pdeTotalDeriv1_def]
    simpa using fderiv_affine_base 0 a₁ 0 0 b₁ w u (Pi.single 0 1, u₁ 0)
  have h2 : pdeTotalDeriv1 0
      (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂ * q.1 2 + c₂ * q.1 0 + b₂) w u u₁ = c₂ := by
    rw [pdeTotalDeriv1_def]
    have e : (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂ * q.1 2 + c₂ * q.1 0 + b₂) =
        fun q ↦ c₂ * q.1 0 + 0 * q.1 1 + a₂ * q.1 2 + 0 * q.2 + b₂ := by funext q; ring
    rw [e]
    simpa using fderiv_affine_base c₂ 0 a₂ 0 b₂ w u (Pi.single 0 1, u₁ 0)
  rw [Fin.sum_univ_three]
  simp only [affineGen_xi_zero, affineGen_xi_one, affineGen_xi_two, h0, h1, h2]
  ring

/-- First prolongation of `affineGen` along `z` (`i = 2`). -/
theorem prolong1_affineGen_two (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong1 w u u₁ 2 = (α - a₂) * u₁ 2 := by
  rw [ScalarPdeVectorField.prolong1_def]
  simp only [affineGen_eta]
  have heta := congrFun (pdeTotalDeriv1_affineGen_eta 2 α β) (w, u, u₁)
  simp only at heta
  rw [heta]
  have h0 : pdeTotalDeriv1 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ a₀ * q.1 0 + b₀) w u u₁ = 0 := by
    rw [pdeTotalDeriv1_def]
    simpa using fderiv_affine_base a₀ 0 0 0 b₀ w u (Pi.single 2 1, u₁ 2)
  have h1 : pdeTotalDeriv1 2 (fun q : (Fin 3 → ℝ) × ℝ ↦ a₁ * q.1 1 + b₁) w u u₁ = 0 := by
    rw [pdeTotalDeriv1_def]
    simpa using fderiv_affine_base 0 a₁ 0 0 b₁ w u (Pi.single 2 1, u₁ 2)
  have h2 : pdeTotalDeriv1 2
      (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂ * q.1 2 + c₂ * q.1 0 + b₂) w u u₁ = a₂ := by
    rw [pdeTotalDeriv1_def]
    have e : (fun q : (Fin 3 → ℝ) × ℝ ↦ a₂ * q.1 2 + c₂ * q.1 0 + b₂) =
        fun q ↦ c₂ * q.1 0 + 0 * q.1 1 + a₂ * q.1 2 + 0 * q.2 + b₂ := by funext q; ring
    rw [e]
    simpa using fderiv_affine_base c₂ 0 a₂ 0 b₂ w u (Pi.single 2 1, u₁ 2)
  rw [Fin.sum_univ_three]
  simp only [affineGen_xi_zero, affineGen_xi_one, affineGen_xi_two, h0, h1, h2]
  ring

private lemma spatialPartial_affineGen_xi (a₀ b₀ a₁ b₁ a₂ c₂ b₂ : ℝ) (j m : Fin 3) :
    (fun y : Fin 3 → ℝ ↦ spatialPartial j
        (fun v : Fin 3 → ℝ ↦
          (![a₀ * v 0 + b₀, a₁ * v 1 + b₁, a₂ * v 2 + c₂ * v 0 + b₂] : Fin 3 → ℝ) m) y) =
      fun _ ↦
        if m = 0 then ![a₀, 0, 0] j
        else if m = 1 then ![0, a₁, 0] j
        else ![c₂, 0, a₂] j := by
  funext y
  fin_cases m
  · simpa using spatialPartial_affine3 j a₀ 0 0 b₀ y
  · simpa using spatialPartial_affine3 j 0 a₁ 0 b₁ y
  · have e : (fun v : Fin 3 → ℝ ↦ a₂ * v 2 + c₂ * v 0 + b₂) =
        fun v ↦ c₂ * v 0 + 0 * v 1 + a₂ * v 2 + b₂ := by funext v; ring
    simpa [e] using spatialPartial_affine3 j c₂ 0 a₂ b₂ y

/-- General third prolongation of `affineGen` at `(i, j, k)`. -/
theorem prolong3_affineGen (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3 w u u₁ u₂ u₃ i j k =
      α * u₃ i j k -
        (∑ m : Fin 3, u₃ i j m *
          (if m = 0 then ![a₀, 0, 0] k else if m = 1 then ![0, a₁, 0] k else ![c₂, 0, a₂] k)) -
        (∑ m : Fin 3, u₃ i m k *
          (if m = 0 then ![a₀, 0, 0] j else if m = 1 then ![0, a₁, 0] j else ![c₂, 0, a₂] j)) -
        (∑ m : Fin 3, u₃ m j k *
          (if m = 0 then ![a₀, 0, 0] i else if m = 1 then ![0, a₁, 0] i else ![c₂, 0, a₂] i)) := by
  let ξ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun v ↦ ![a₀ * v 0 + b₀, a₁ * v 1 + b₁, a₂ * v 2 + c₂ * v 0 + b₂]
  have hsm := isSmooth_affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β
  have hproj : ∀ z u', (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).xi z u' = ξ₀ z := by
    intro z u'
    ext m
    fin_cases m <;> simp [ξ₀]
  rw [ScalarPdeVectorField.prolong3_of_projectable hsm hproj]
  have hD1 := pdeTotalDeriv1_affineGen_eta k α β
  have hD2 : (fun q : ScalarJet2 3 ↦ pdeTotalDeriv2 j
      (fun r ↦ pdeTotalDeriv1 k
        (fun s : (Fin 3 → ℝ) × ℝ ↦ (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).eta s.1 s.2)
          r.1 r.2.1 r.2.2) q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ α * q.2.2.2 j k := by
    simp only [affineGen_eta]
    rw [hD1]
    exact pdeTotalDeriv2_u1_mul j k α
  rw [hD2, pdeTotalDeriv3_u2_mul i j k α w u u₁ u₂ u₃]
  have hsp : ∀ a m : Fin 3,
      (fun y : Fin 3 → ℝ ↦ spatialPartial a (fun v ↦ ξ₀ v m) y) =
        fun _ ↦ if m = 0 then ![a₀, 0, 0] a else if m = 1 then ![0, a₁, 0] a
          else ![c₂, 0, a₂] a := fun a m ↦
    spatialPartial_affineGen_xi a₀ b₀ a₁ b₁ a₂ c₂ b₂ a m
  simp only [hsp, spatialPartial_const, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Third prolongation of `affineGen` for `u_{zzz}` (`(2, 2, 2)`). -/
theorem prolong3_affineGen_222 (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3 w u u₁ u₂ u₃ 2 2 2 =
      (α - 3 * a₂) * u₃ 2 2 2 := by
  rw [prolong3_affineGen, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp
  ring

/-- Third prolongation of `affineGen` for `u_{xxz}` (`(1, 1, 2)`). -/
theorem prolong3_affineGen_112 (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3 w u u₁ u₂ u₃ 1 1 2 =
      (α - 2 * a₁ - a₂) * u₃ 1 1 2 := by
  rw [prolong3_affineGen, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp
  ring

end Papers.arxiv_2107_01647
