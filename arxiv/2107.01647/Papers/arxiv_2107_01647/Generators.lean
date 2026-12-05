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

public import Mathlib.Algebra.Lie.Basic
public import Papers.arxiv_2107_01647.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Prolongation Action Formulas, Concrete Symmetry Generators, and Smooth Vector Field Lie Algebra

Third-order prolongation evaluation formulas on `genQzkPde`, `qzkPde`, and `timeVarQzkPde`,
definitions of all concrete Lie point symmetry vector fields from Sections 3–5 of
`arXiv:2107.01647v1`, and the ambient real Lie algebra `SmoothPdeVec3` of smooth point vector
fields on `ℝ³ × ℝ`.

## Main declarations

- `prolong3Action_genQzkPde`, `prolong3Action_qzkPde`, `prolong3Action_timeVarQzkPde`,
  `prolong3Action_affineGen_genQzkPde`, `prolong3Action_affineGen_timeVarQzkPde`: third-prolongation
  action formulas on `ScalarJet3 3`.
- `symX1`, `symX2`, `symX3`, `symX4`, `symX5`, `symX5Printed`, `symX4A`, `symX5A`, `symXbA`,
  `symX4B`, `symX4BPrinted`, `symX4C`, `symX4D`, `symX4E`, `symXT1`, `symXT2`: Lie point symmetry
  generators across Sections 3–5.
- `SmoothPdeVec3`, `mkAffineSmooth`, `sX1`..`sXT2`: real Lie algebra of smooth point vector fields
  on `ℝ³ × ℝ` and lifted symmetry generators.

## Source correspondence

- `main.tex`, Section 2 (`\label{sv.17}`, lines 205–213),
  Section 3 generators (lines 276–280), Section 4 generators (lines 465–469, 548–551, 620–624,
  686–690, 699–701), and Section 5 generators (lines 727–735).

## Formalization Notes

Both repaired generators (`symX5` with `-2u ∂_u`, `symX4B` with `-(2u / μ) ∂_u`) and verbatim
source-printed generators (`symX5Printed`, `symX4BPrinted`) are provided for downstream proofs and
genuine-carrier refutations; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold
open scoped ContDiff

/-! ### 1. Third-prolongation action on `genQzkPde`, `qzkPde`, and `timeVarQzkPde` -/

private noncomputable def jet3W0CLM : ScalarJet3 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _)

private noncomputable def jet3UCLM : ScalarJet3 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)

private noncomputable def jet3U1CLM (i : Fin 3) : ScalarJet3 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _)))

private noncomputable def jet3U3CLM (i j k : Fin 3) : ScalarJet3 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → Fin 3 → ℝ) i).comp
        (((ContinuousLinearMap.snd ℝ (Fin 3 → Fin 3 → ℝ) _).comp
          ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _).comp
            (ContinuousLinearMap.snd ℝ ℝ _))).comp
              (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) _))))

/-- Explicit third-prolongation action of any point vector field `X` on `genQzkPde f`. -/
theorem prolong3Action_genQzkPde {f : ℝ → ℝ} (X : ScalarPdeVectorField 3)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hf : DifferentiableAt ℝ f u) :
    X.prolong3Action (genQzkPde f) (w, u, u₁, u₂, u₃) =
      X.prolong1 w u u₁ 0 +
        deriv f u * X.eta w u * u₁ 2 +
        f u * X.prolong1 w u u₁ 2 +
        X.prolong3 w u u₁ u₂ u₃ 2 2 2 +
        X.prolong3 w u u₁ u₂ u₃ 1 1 2 := by
  let q : ScalarJet3 3 := (w, u, u₁, u₂, u₃)
  have hfcomp : HasFDerivAt (fun r : ScalarJet3 3 ↦ f (jet3UCLM r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f u)).comp jet3UCLM) q :=
    hf.hasDerivAt.hasFDerivAt.comp q jet3UCLM.hasFDerivAt
  have hmul := hfcomp.fun_mul (jet3U1CLM 2).hasFDerivAt
  have hall := (((jet3U1CLM 0).hasFDerivAt.fun_add hmul).fun_add
      (jet3U3CLM 2 2 2).hasFDerivAt).fun_add (jet3U3CLM 1 1 2).hasFDerivAt
  have heq : genQzkPde f = fun r : ScalarJet3 3 ↦
      jet3U1CLM 0 r + f (jet3UCLM r) * jet3U1CLM 2 r +
        jet3U3CLM 2 2 2 r + jet3U3CLM 1 1 2 r := by
    funext ⟨_, _, _, _, _⟩; simp [jet3UCLM, jet3U1CLM, jet3U3CLM]
  rw [ScalarPdeVectorField.prolong3Action_def, heq]
  change (fderiv ℝ _ q) _ = _
  rw [hall.fderiv]
  simp [q, jet3UCLM, jet3U1CLM, jet3U3CLM]
  ring

/-- Explicit third-prolongation action of any point vector field `X` on `qzkPde`. -/
theorem prolong3Action_qzkPde (X : ScalarPdeVectorField 3)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    X.prolong3Action qzkPde (w, u, u₁, u₂, u₃) =
      X.prolong1 w u u₁ 0 +
        X.eta w u * u₁ 2 +
        u * X.prolong1 w u u₁ 2 +
        X.prolong3 w u u₁ u₂ u₃ 2 2 2 +
        X.prolong3 w u u₁ u₂ u₃ 1 1 2 := by
  rw [← genQzkPde_id]
  simpa using prolong3Action_genQzkPde X w u u₁ u₂ u₃ differentiableAt_id

/-- Explicit third-prolongation action of any point vector field `X` on `timeVarQzkPde`. -/
theorem prolong3Action_timeVarQzkPde {δ lam eps : ℝ → ℝ} (X : ScalarPdeVectorField 3)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hδ : DifferentiableAt ℝ δ (w 0)) (hlam : DifferentiableAt ℝ lam (w 0))
    (heps : DifferentiableAt ℝ eps (w 0)) :
    X.prolong3Action (timeVarQzkPde δ lam eps) (w, u, u₁, u₂, u₃) =
      X.prolong1 w u u₁ 0 +
        (deriv δ (w 0) * X.xi w u 0 * u * u₁ 2 +
          δ (w 0) * X.eta w u * u₁ 2 +
          δ (w 0) * u * X.prolong1 w u u₁ 2) +
        (deriv lam (w 0) * X.xi w u 0 * u₃ 2 2 2 +
          lam (w 0) * X.prolong3 w u u₁ u₂ u₃ 2 2 2) +
        (deriv eps (w 0) * X.xi w u 0 * u₃ 1 1 2 +
          eps (w 0) * X.prolong3 w u u₁ u₂ u₃ 1 1 2) := by
  let q : ScalarJet3 3 := (w, u, u₁, u₂, u₃)
  have hδc : HasFDerivAt (fun r : ScalarJet3 3 ↦ δ (jet3W0CLM r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv δ (w 0))).comp jet3W0CLM) q :=
    hδ.hasDerivAt.hasFDerivAt.comp q jet3W0CLM.hasFDerivAt
  have hlamc : HasFDerivAt (fun r : ScalarJet3 3 ↦ lam (jet3W0CLM r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv lam (w 0))).comp jet3W0CLM) q :=
    hlam.hasDerivAt.hasFDerivAt.comp q jet3W0CLM.hasFDerivAt
  have hepsc : HasFDerivAt (fun r : ScalarJet3 3 ↦ eps (jet3W0CLM r))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv eps (w 0))).comp jet3W0CLM) q :=
    heps.hasDerivAt.hasFDerivAt.comp q jet3W0CLM.hasFDerivAt
  have ht1 := (hδc.fun_mul jet3UCLM.hasFDerivAt).fun_mul (jet3U1CLM 2).hasFDerivAt
  have ht2 := hlamc.fun_mul (jet3U3CLM 2 2 2).hasFDerivAt
  have ht3 := hepsc.fun_mul (jet3U3CLM 1 1 2).hasFDerivAt
  have hall := (((jet3U1CLM 0).hasFDerivAt.fun_add ht1).fun_add ht2).fun_add ht3
  have heq : timeVarQzkPde δ lam eps = fun r : ScalarJet3 3 ↦
      jet3U1CLM 0 r + δ (jet3W0CLM r) * jet3UCLM r * jet3U1CLM 2 r +
        lam (jet3W0CLM r) * jet3U3CLM 2 2 2 r +
        eps (jet3W0CLM r) * jet3U3CLM 1 1 2 r := by
    funext ⟨_, _, _, _, _⟩; simp [jet3W0CLM, jet3UCLM, jet3U1CLM, jet3U3CLM]
  rw [ScalarPdeVectorField.prolong3Action_def, heq]
  change (fderiv ℝ _ q) _ = _
  rw [hall.fderiv]
  simp [q, jet3W0CLM, jet3UCLM, jet3U1CLM, jet3U3CLM]
  ring

/-- Closed-form prolongation residual of `affineGen` on `genQzkPde f`. -/
theorem prolong3Action_affineGen_genQzkPde {f : ℝ → ℝ}
    (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hf : DifferentiableAt ℝ f u) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3Action (genQzkPde f) (w, u, u₁, u₂, u₃) =
      (α - a₀) * u₁ 0 +
        (deriv f u * (α * u + β) + f u * (α - a₂) - c₂) * u₁ 2 +
        (α - 3 * a₂) * u₃ 2 2 2 +
        (α - 2 * a₁ - a₂) * u₃ 1 1 2 := by
  rw [prolong3Action_genQzkPde _ w u u₁ u₂ u₃ hf,
    prolong1_affineGen_zero, prolong1_affineGen_two,
    prolong3_affineGen_222, prolong3_affineGen_112, affineGen_eta]
  ring

/-- Closed-form prolongation residual of `affineGen` on `timeVarQzkPde`. -/
theorem prolong3Action_affineGen_timeVarQzkPde {δ lam eps : ℝ → ℝ}
    (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hδ : DifferentiableAt ℝ δ (w 0)) (hlam : DifferentiableAt ℝ lam (w 0))
    (heps : DifferentiableAt ℝ eps (w 0)) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3Action (timeVarQzkPde δ lam eps)
        (w, u, u₁, u₂, u₃) =
      (α - a₀) * u₁ 0 +
        ((deriv δ (w 0) * (a₀ * w 0 + b₀) + δ (w 0) * (2 * α - a₂)) * u +
          δ (w 0) * β - c₂) * u₁ 2 +
        (deriv lam (w 0) * (a₀ * w 0 + b₀) + lam (w 0) * (α - 3 * a₂)) * u₃ 2 2 2 +
        (deriv eps (w 0) * (a₀ * w 0 + b₀) + eps (w 0) * (α - 2 * a₁ - a₂)) * u₃ 1 1 2 := by
  rw [prolong3Action_timeVarQzkPde _ w u u₁ u₂ u₃ hδ hlam heps,
    prolong1_affineGen_zero, prolong1_affineGen_two,
    prolong3_affineGen_222, prolong3_affineGen_112, affineGen_xi_zero, affineGen_eta]
  ring

/-! ### 2. Concrete Lie symmetry generators of Sections 3, 4, and 5 -/

/-- Time translation generator `X₁ = ∂_t`. -/
def symX1 : ScalarPdeVectorField 3 := affineGen 0 1 0 0 0 0 0 0 0
/-- `x`-translation generator `X₂ = ∂_x`. -/
def symX2 : ScalarPdeVectorField 3 := affineGen 0 0 0 1 0 0 0 0 0
/-- `z`-translation generator `X₃ = ∂_z`. -/
def symX3 : ScalarPdeVectorField 3 := affineGen 0 0 0 0 0 0 1 0 0
/-- Galilean boost generator `X₄ = t ∂_z + ∂_u` of the `(2+1)` qZK equation. -/
def symX4 : ScalarPdeVectorField 3 := affineGen 0 0 0 0 0 1 0 0 1
/-- Scaling generator `X₅ = 3t ∂_t + x ∂_x + z ∂_z - 2u ∂_u` of the `(2+1)` qZK equation
(with `-2u ∂_u` restored; see `README.md#formalization-notes`). -/
def symX5 : ScalarPdeVectorField 3 := affineGen 3 0 1 0 1 0 0 (-2) 0
/-- Verbatim source-printed vector field `3t ∂_t + x ∂_x + z ∂_z` (Section 3, lines 278–279),
used to prove the `README.md#formalization-notes` refutation. -/
def symX5Printed : ScalarPdeVectorField 3 := affineGen 3 0 1 0 1 0 0 0 0

/-- Homogeneity generator `X₄^A = u ∂_u` for Case A (`f(u) = u₀`). -/
def symX4A : ScalarPdeVectorField 3 := affineGen 0 0 0 0 0 0 0 1 0
/-- Scaling-drift generator `X₅^A = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z` for Case A (`f(u) = u₀`). -/
def symX5A (u₀ : ℝ) : ScalarPdeVectorField 3 := affineGen 3 0 1 0 1 (2 * u₀) 0 0 0
/-- Linear-superposition generator `X_b^A = b(t, x, z) ∂_u` for Case A (`f(u) = u₀`). -/
def symXbA (b : (Fin 3 → ℝ) → ℝ) : ScalarPdeVectorField 3 := ⟨fun _ _ ↦ 0, fun w _ ↦ b w⟩

/-- Power-law scaling generator `X₄^B = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (2 / μ) u ∂_u` for
Case B (`f(u) = u^μ + u₀`, repaired coefficient `-2 / μ`; see `README.md#formalization-notes`). -/
noncomputable def symX4B (μ u₀ : ℝ) : ScalarPdeVectorField 3 :=
  affineGen 3 0 1 0 1 (2 * u₀) 0 (-2 / μ) 0
/-- Verbatim source-printed generator `3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (1 / μ) u ∂_u`
(Section 4.2, lines 549–551), used to prove the `README.md#formalization-notes` refutation. -/
noncomputable def symX4BPrinted (μ u₀ : ℝ) : ScalarPdeVectorField 3 :=
  affineGen 3 0 1 0 1 (2 * u₀) 0 (-1 / μ) 0

/-- Quadratic-nonlinearity generator
`X₄^C = 6κ t ∂_t + 2κ x ∂_x + (2κ z + (4 u₀ κ - 1) t) ∂_z - (1 + 2κ u) ∂_u`
for Case C (`f(u) = u + κ u² + u₀`). -/
def symX4C (κ u₀ : ℝ) : ScalarPdeVectorField 3 :=
  affineGen (6 * κ) 0 (2 * κ) 0 (2 * κ) (4 * u₀ * κ - 1) 0 (-2 * κ) (-1)

/-- Exponential-nonlinearity generator
`X₄^D = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (2 / μ) ∂_u`
for Case D (`f(u) = e^{μ u} + u₀`). -/
noncomputable def symX4D (μ u₀ : ℝ) : ScalarPdeVectorField 3 :=
  affineGen 3 0 1 0 1 (2 * u₀) 0 0 (-2 / μ)

/-- Logarithmic-nonlinearity generator `X₄^E = t ∂_z + u ∂_u` for Case E (`f(u) = ln u + u₀`). -/
def symX4E : ScalarPdeVectorField 3 := affineGen 0 0 0 0 0 1 0 1 0

/-- Power-law time-varying scaling generator
`X_T¹ = t ∂_t - ((p - 3q - 2) / 6) x ∂_x + ((p + 1) / 3) z ∂_z + ((p - 2) / 3) u ∂_u`
(Proposition 2, lines 730–731). -/
noncomputable def symXT1 (p q : ℝ) : ScalarPdeVectorField 3 :=
  affineGen 1 0 (-(p - 3 * q - 2) / 6) 0 ((p + 1) / 3) 0 0 ((p - 2) / 3) 0

/-- Exponential time-varying translation-scaling generator
`X_T² = ∂_t - ((p - 3q) / 6) x ∂_x + (p / 3) z ∂_z + (p / 3) u ∂_u`
(Proposition 2, lines 733–734). -/
noncomputable def symXT2 (p q : ℝ) : ScalarPdeVectorField 3 :=
  affineGen 0 1 (-(p - 3 * q) / 6) 0 (p / 3) 0 0 (p / 3) 0

theorem symX1_def : symX1 = affineGen 0 1 0 0 0 0 0 0 0 := by rfl
theorem symX2_def : symX2 = affineGen 0 0 0 1 0 0 0 0 0 := by rfl
theorem symX3_def : symX3 = affineGen 0 0 0 0 0 0 1 0 0 := by rfl
theorem symX4_def : symX4 = affineGen 0 0 0 0 0 1 0 0 1 := by rfl
theorem symX5_def : symX5 = affineGen 3 0 1 0 1 0 0 (-2) 0 := by rfl
theorem symX5Printed_def : symX5Printed = affineGen 3 0 1 0 1 0 0 0 0 := by rfl
theorem symX4A_def : symX4A = affineGen 0 0 0 0 0 0 0 1 0 := by rfl
theorem symX5A_def (u₀ : ℝ) : symX5A u₀ = affineGen 3 0 1 0 1 (2 * u₀) 0 0 0 := by rfl
theorem symXbA_def (b : (Fin 3 → ℝ) → ℝ) : symXbA b = ⟨fun _ _ ↦ 0, fun w _ ↦ b w⟩ := by rfl
theorem symX4B_def (μ u₀ : ℝ) : symX4B μ u₀ = affineGen 3 0 1 0 1 (2 * u₀) 0 (-2 / μ) 0 := by rfl
theorem symX4BPrinted_def (μ u₀ : ℝ) :
    symX4BPrinted μ u₀ = affineGen 3 0 1 0 1 (2 * u₀) 0 (-1 / μ) 0 := by rfl
theorem symX4C_def (κ u₀ : ℝ) :
    symX4C κ u₀ = affineGen (6 * κ) 0 (2 * κ) 0 (2 * κ) (4 * u₀ * κ - 1) 0 (-2 * κ) (-1) := by rfl
theorem symX4D_def (μ u₀ : ℝ) : symX4D μ u₀ = affineGen 3 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) := by rfl
theorem symX4E_def : symX4E = affineGen 0 0 0 0 0 1 0 1 0 := by rfl
theorem symXT1_def (p q : ℝ) :
    symXT1 p q = affineGen 1 0 (-(p - 3 * q - 2) / 6) 0 ((p + 1) / 3) 0 0 ((p - 2) / 3) 0 := by
  rfl
theorem symXT2_def (p q : ℝ) :
    symXT2 p q = affineGen 0 1 (-(p - 3 * q) / 6) 0 (p / 3) 0 0 (p / 3) 0 := by rfl

@[simp] theorem symXbA_xi (b : (Fin 3 → ℝ) → ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (symXbA b).xi w u = 0 := by rfl
@[simp] theorem symXbA_eta (b : (Fin 3 → ℝ) → ℝ) (w : Fin 3 → ℝ) (u : ℝ) :
    (symXbA b).eta w u = b w := by rfl

theorem isSmooth_symX1 : symX1.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX2 : symX2.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX3 : symX3.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4 : symX4.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX5 : symX5.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX5Printed : symX5Printed.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4A : symX4A.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX5A (u₀ : ℝ) : (symX5A u₀).IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symXbA {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b) : (symXbA b).IsSmooth :=
  ScalarPdeVectorField.isSmooth_iff.mpr ⟨contDiff_const, hb.comp contDiff_fst⟩
theorem isSmooth_symX4B (μ u₀ : ℝ) : (symX4B μ u₀).IsSmooth :=
  isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4BPrinted (μ u₀ : ℝ) : (symX4BPrinted μ u₀).IsSmooth :=
  isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4C (κ u₀ : ℝ) : (symX4C κ u₀).IsSmooth :=
  isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4D (μ u₀ : ℝ) : (symX4D μ u₀).IsSmooth :=
  isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symX4E : symX4E.IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symXT1 (p q : ℝ) : (symXT1 p q).IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _
theorem isSmooth_symXT2 (p q : ℝ) : (symXT2 p q).IsSmooth := isSmooth_affineGen _ _ _ _ _ _ _ _ _

/-! ### 3. Real Lie algebra `SmoothPdeVec3` of smooth point vector fields on `ℝ³ × ℝ` -/

/-- Smooth (`C^∞`) point vector fields on `ℝ³ × ℝ`, carrying a canonical real Lie algebra
structure induced by `ScalarPdeVectorField.lieBracket`. -/
@[ext]
structure SmoothPdeVec3 where
  /-- Underlying scalar PDE point vector field on `ℝ³ × ℝ`. -/
  val : ScalarPdeVectorField 3
  /-- Smoothness of both coordinate and field components. -/
  isSmooth : val.IsSmooth

namespace SmoothPdeVec3

instance instZero : Zero SmoothPdeVec3 := ⟨⟨0, ScalarPdeVectorField.isSmooth_zero⟩⟩
instance instAdd : Add SmoothPdeVec3 := ⟨fun X Y ↦ ⟨X.val + Y.val, X.isSmooth.add Y.isSmooth⟩⟩
instance instNeg : Neg SmoothPdeVec3 := ⟨fun X ↦ ⟨-X.val, X.isSmooth.neg⟩⟩
instance instSub : Sub SmoothPdeVec3 := ⟨fun X Y ↦ ⟨X.val - Y.val, X.isSmooth.sub Y.isSmooth⟩⟩
instance instSMul : SMul ℝ SmoothPdeVec3 := ⟨fun c X ↦ ⟨c • X.val, X.isSmooth.smul c⟩⟩

@[simp] theorem zero_val : (0 : SmoothPdeVec3).val = 0 := by rfl
@[simp] theorem add_val (X Y : SmoothPdeVec3) : (X + Y).val = X.val + Y.val := by rfl
@[simp] theorem neg_val (X : SmoothPdeVec3) : (-X).val = -X.val := by rfl
@[simp] theorem sub_val (X Y : SmoothPdeVec3) : (X - Y).val = X.val - Y.val := by rfl
@[simp] theorem smul_val (c : ℝ) (X : SmoothPdeVec3) : (c • X).val = c • X.val := by rfl

instance instAddCommGroup : AddCommGroup SmoothPdeVec3 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc X Y Z := SmoothPdeVec3.ext (add_assoc X.val Y.val Z.val)
  zero_add X := SmoothPdeVec3.ext (zero_add X.val)
  add_zero X := SmoothPdeVec3.ext (add_zero X.val)
  add_comm X Y := SmoothPdeVec3.ext (add_comm X.val Y.val)
  neg_add_cancel X := SmoothPdeVec3.ext (neg_add_cancel X.val)
  sub_eq_add_neg X Y := SmoothPdeVec3.ext (sub_eq_add_neg X.val Y.val)

instance instModule : Module ℝ SmoothPdeVec3 where
  one_smul X := SmoothPdeVec3.ext (one_smul ℝ X.val)
  mul_smul c d X := SmoothPdeVec3.ext (mul_smul c d X.val)
  smul_zero c := SmoothPdeVec3.ext (smul_zero c)
  smul_add c X Y := SmoothPdeVec3.ext (smul_add c X.val Y.val)
  add_smul c d X := SmoothPdeVec3.ext (add_smul c d X.val)
  zero_smul X := SmoothPdeVec3.ext (zero_smul ℝ X.val)

@[simp]
theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → SmoothPdeVec3) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

noncomputable instance instBracket : Bracket SmoothPdeVec3 SmoothPdeVec3 where
  bracket X Y := ⟨X.val.lieBracket Y.val, X.isSmooth.lieBracket Y.isSmooth⟩

@[simp]
theorem lie_val (X Y : SmoothPdeVec3) : ⁅X, Y⁆.val = X.val.lieBracket Y.val := by rfl

noncomputable instance instLieRing : LieRing SmoothPdeVec3 where
  add_lie X Y Z := SmoothPdeVec3.ext <|
    ScalarPdeVectorField.lieBracket_add_left
      (fun i ↦ (X.isSmooth.contDiff_xi_coord i).differentiable (by simp))
      (fun i ↦ (Y.isSmooth.contDiff_xi_coord i).differentiable (by simp))
      (X.isSmooth.contDiff_eta.differentiable (by simp))
      (Y.isSmooth.contDiff_eta.differentiable (by simp))
  lie_add X Y Z := SmoothPdeVec3.ext <|
    ScalarPdeVectorField.lieBracket_add_right
      (fun i ↦ (Y.isSmooth.contDiff_xi_coord i).differentiable (by simp))
      (fun i ↦ (Z.isSmooth.contDiff_xi_coord i).differentiable (by simp))
      (Y.isSmooth.contDiff_eta.differentiable (by simp))
      (Z.isSmooth.contDiff_eta.differentiable (by simp))
  lie_self X := SmoothPdeVec3.ext (ScalarPdeVectorField.lieBracket_self X.val)
  leibniz_lie X Y Z := SmoothPdeVec3.ext <| by
    have hjac := ScalarPdeVectorField.lieBracket_jacobi X.isSmooth Y.isSmooth Z.isSmooth
    rw [add_assoc] at hjac
    have hskew : Z.val.lieBracket (X.val.lieBracket Y.val) =
        -((X.val.lieBracket Y.val).lieBracket Z.val) :=
      ScalarPdeVectorField.lieBracket_skew _ _
    have hskew2 : Y.val.lieBracket (Z.val.lieBracket X.val) =
        -(Y.val.lieBracket (X.val.lieBracket Z.val)) := by
      rw [ScalarPdeVectorField.lieBracket_skew Z.val X.val]
      simpa using ScalarPdeVectorField.lieBracket_smul_right (-1 : ℝ) Y.val
        (X.val.lieBracket Z.val)
    simp only [lie_val, add_val]
    calc
      X.val.lieBracket (Y.val.lieBracket Z.val) =
          -(Y.val.lieBracket (Z.val.lieBracket X.val) +
            Z.val.lieBracket (X.val.lieBracket Y.val)) := eq_neg_of_add_eq_zero_left hjac
      _ = (X.val.lieBracket Y.val).lieBracket Z.val +
          Y.val.lieBracket (X.val.lieBracket Z.val) := by
        rw [hskew, hskew2]
        abel

noncomputable instance instLieAlgebra : LieAlgebra ℝ SmoothPdeVec3 where
  lie_smul c X Y := SmoothPdeVec3.ext (ScalarPdeVectorField.lieBracket_smul_right c X.val Y.val)

end SmoothPdeVec3

/-- Lift of `affineGen` into the smooth vector field Lie algebra `SmoothPdeVec3`. -/
def mkAffineSmooth (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) : SmoothPdeVec3 :=
  ⟨affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β, isSmooth_affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β⟩

@[simp]
theorem mkAffineSmooth_val (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    (mkAffineSmooth a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).val = affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β := by rfl

theorem mkAffineSmooth_eq_iff {a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ} :
    mkAffineSmooth a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β = mkAffineSmooth a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' ↔
      a₀ = a₀' ∧ b₀ = b₀' ∧ a₁ = a₁' ∧ b₁ = b₁' ∧ a₂ = a₂' ∧ c₂ = c₂' ∧ b₂ = b₂' ∧
        α = α' ∧ β = β' := by
  rw [SmoothPdeVec3.ext_iff, mkAffineSmooth_val, mkAffineSmooth_val, affineGen_eq_iff]

theorem mkAffineSmooth_add (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ) :
    mkAffineSmooth a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β + mkAffineSmooth a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' =
      mkAffineSmooth (a₀ + a₀') (b₀ + b₀') (a₁ + a₁') (b₁ + b₁') (a₂ + a₂') (c₂ + c₂')
        (b₂ + b₂') (α + α') (β + β') :=
  SmoothPdeVec3.ext (affineGen_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem mkAffineSmooth_smul (r a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ) :
    r • mkAffineSmooth a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β =
      mkAffineSmooth (r * a₀) (r * b₀) (r * a₁) (r * b₁) (r * a₂) (r * c₂)
        (r * b₂) (r * α) (r * β) :=
  SmoothPdeVec3.ext (affineGen_smul _ _ _ _ _ _ _ _ _ _)

theorem lie_mkAffineSmooth (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β' : ℝ) :
    ⁅mkAffineSmooth a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β,
      mkAffineSmooth a₀' b₀' a₁' b₁' a₂' c₂' b₂' α' β'⁆ =
      mkAffineSmooth 0 (b₀ * a₀' - b₀' * a₀) 0 (b₁ * a₁' - b₁' * a₁) 0
        (a₀ * c₂' + c₂ * a₂' - (a₀' * c₂ + c₂' * a₂))
        (b₀ * c₂' + b₂ * a₂' - (b₀' * c₂ + b₂' * a₂))
        0 (β * α' - β' * α) :=
  SmoothPdeVec3.ext (lieBracket_affineGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- Smooth Lie-algebra element `X₁ = ∂_t`. -/
def sX1 : SmoothPdeVec3 := ⟨symX1, isSmooth_symX1⟩
/-- Smooth Lie-algebra element `X₂ = ∂_x`. -/
def sX2 : SmoothPdeVec3 := ⟨symX2, isSmooth_symX2⟩
/-- Smooth Lie-algebra element `X₃ = ∂_z`. -/
def sX3 : SmoothPdeVec3 := ⟨symX3, isSmooth_symX3⟩
/-- Smooth Lie-algebra element `X₄ = t ∂_z + ∂_u`. -/
def sX4 : SmoothPdeVec3 := ⟨symX4, isSmooth_symX4⟩
/-- Smooth Lie-algebra element `X₅ = 3t ∂_t + x ∂_x + z ∂_z - 2u ∂_u`. -/
def sX5 : SmoothPdeVec3 := ⟨symX5, isSmooth_symX5⟩
/-- Smooth Lie-algebra element `X₄^A = u ∂_u`. -/
def sX4A : SmoothPdeVec3 := ⟨symX4A, isSmooth_symX4A⟩
/-- Smooth Lie-algebra element `X₅^A(u₀)`. -/
def sX5A (u₀ : ℝ) : SmoothPdeVec3 := ⟨symX5A u₀, isSmooth_symX5A u₀⟩
/-- Smooth Lie-algebra element `X₄^B(μ, u₀)`. -/
noncomputable def sX4B (μ u₀ : ℝ) : SmoothPdeVec3 := ⟨symX4B μ u₀, isSmooth_symX4B μ u₀⟩
/-- Smooth Lie-algebra element `X₄^C(κ, u₀)`. -/
def sX4C (κ u₀ : ℝ) : SmoothPdeVec3 := ⟨symX4C κ u₀, isSmooth_symX4C κ u₀⟩
/-- Smooth Lie-algebra element `X₄^D(μ, u₀)`. -/
noncomputable def sX4D (μ u₀ : ℝ) : SmoothPdeVec3 := ⟨symX4D μ u₀, isSmooth_symX4D μ u₀⟩
/-- Smooth Lie-algebra element `X₄^E = t ∂_z + u ∂_u`. -/
def sX4E : SmoothPdeVec3 := ⟨symX4E, isSmooth_symX4E⟩
/-- Smooth Lie-algebra element `X_T¹(p, q)`. -/
noncomputable def sXT1 (p q : ℝ) : SmoothPdeVec3 := ⟨symXT1 p q, isSmooth_symXT1 p q⟩
/-- Smooth Lie-algebra element `X_T²(p, q)`. -/
noncomputable def sXT2 (p q : ℝ) : SmoothPdeVec3 := ⟨symXT2 p q, isSmooth_symXT2 p q⟩

@[simp] theorem sX1_val : sX1.val = symX1 := by rfl
@[simp] theorem sX2_val : sX2.val = symX2 := by rfl
@[simp] theorem sX3_val : sX3.val = symX3 := by rfl
@[simp] theorem sX4_val : sX4.val = symX4 := by rfl
@[simp] theorem sX5_val : sX5.val = symX5 := by rfl
@[simp] theorem sX4A_val : sX4A.val = symX4A := by rfl
@[simp] theorem sX5A_val (u₀ : ℝ) : (sX5A u₀).val = symX5A u₀ := by rfl
@[simp] theorem sX4B_val (μ u₀ : ℝ) : (sX4B μ u₀).val = symX4B μ u₀ := by rfl
@[simp] theorem sX4C_val (κ u₀ : ℝ) : (sX4C κ u₀).val = symX4C κ u₀ := by rfl
@[simp] theorem sX4D_val (μ u₀ : ℝ) : (sX4D μ u₀).val = symX4D μ u₀ := by rfl
@[simp] theorem sX4E_val : sX4E.val = symX4E := by rfl
@[simp] theorem sXT1_val (p q : ℝ) : (sXT1 p q).val = symXT1 p q := by rfl
@[simp] theorem sXT2_val (p q : ℝ) : (sXT2 p q).val = symXT2 p q := by rfl

theorem sX1_eq : sX1 = mkAffineSmooth 0 1 0 0 0 0 0 0 0 := by rfl
theorem sX2_eq : sX2 = mkAffineSmooth 0 0 0 1 0 0 0 0 0 := by rfl
theorem sX3_eq : sX3 = mkAffineSmooth 0 0 0 0 0 0 1 0 0 := by rfl
theorem sX4_eq : sX4 = mkAffineSmooth 0 0 0 0 0 1 0 0 1 := by rfl
theorem sX5_eq : sX5 = mkAffineSmooth 3 0 1 0 1 0 0 (-2) 0 := by rfl
theorem sX4A_eq : sX4A = mkAffineSmooth 0 0 0 0 0 0 0 1 0 := by rfl
theorem sX5A_eq (u₀ : ℝ) : sX5A u₀ = mkAffineSmooth 3 0 1 0 1 (2 * u₀) 0 0 0 := by rfl
theorem sX4B_eq (μ u₀ : ℝ) : sX4B μ u₀ = mkAffineSmooth 3 0 1 0 1 (2 * u₀) 0 (-2 / μ) 0 := by rfl
theorem sX4C_eq (κ u₀ : ℝ) :
    sX4C κ u₀ = mkAffineSmooth (6 * κ) 0 (2 * κ) 0 (2 * κ) (4 * u₀ * κ - 1) 0 (-2 * κ) (-1) := by
  rfl
theorem sX4D_eq (μ u₀ : ℝ) : sX4D μ u₀ = mkAffineSmooth 3 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) := by rfl
theorem sX4E_eq : sX4E = mkAffineSmooth 0 0 0 0 0 1 0 1 0 := by rfl
theorem sXT1_eq (p q : ℝ) :
    sXT1 p q = mkAffineSmooth 1 0 (-(p - 3 * q - 2) / 6) 0 ((p + 1) / 3) 0 0 ((p - 2) / 3) 0 := by
  rfl
theorem sXT2_eq (p q : ℝ) :
    sXT2 p q = mkAffineSmooth 0 1 (-(p - 3 * q) / 6) 0 (p / 3) 0 0 (p / 3) 0 := by rfl

end Papers.arxiv_2107_01647
