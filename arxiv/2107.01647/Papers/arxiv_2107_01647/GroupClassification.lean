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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_01647.DeterminingSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Classification and Ovsiannikov ODE Analysis for the Generalized `(2+1)` qZK Equation

Complete Lie point symmetry classification (Proposition 1 and Table `\label{tabf}`) and full
Ovsiannikov classifying ODE integration for the generalized `(2+1)` quantum Zakharov-Kuznetsov
equation `u_t + f(u) u_z + u_{zzz} + u_{xxz} = 0` (`\label{kz.03}`) from Section 4 of
Paliathanasis and Leach (`arXiv:2107.01647v1`).

## Main declarations

- `isScalarPde3SymmetryOn_symX1_genQzkPde`, `isScalarPde3SymmetryOn_symX2_genQzkPde`,
  `isScalarPde3SymmetryOn_symX3_genQzkPde`, `isScalarPde3SymmetryOn_generic_iff`,
  `isScalarPde3SymmetryOn_generic_cubic_iff`: universal `3A₁` translation symmetries for
  arbitrary `f : ℝ → ℝ`, generic exactness, and concrete cubic witness `f(u) = u³ + u`.
- `isScalarPde3SymmetryOn_caseA_iff`, `isScalarPde3SymmetryOn_linear_iff`,
  `isScalarPde3SymmetryOn_genQzkPde_id_iff`, `isScalarPde3SymmetryOn_caseB_iff`,
  `not_isScalarPde3SymmetryOn_symX4BPrinted`, `isScalarPde3SymmetryOn_caseC_iff`,
  `isScalarPde3SymmetryOn_caseD_iff`, `isScalarPde3SymmetryOn_caseE_iff`: exact forward and
  inverse symmetry characterizations for all rows of Table `\label{tabf}`, plus the Errata #2
  counterexample for `symX4BPrinted`.
- `ovsiannikov_ode_classification`, `ovsiannikov_classification`,
  `ovsiannikov_classification_iff`, `proposition1_group_classification`: complete Ovsiannikov
  integration of `(c₄ u + c₆) f'(u) + 2 c₅ f(u) = c₀` into the four equivalence classes (linear,
  exponential, logarithmic, power law) and unified Proposition 1 theorem.

## Source correspondence

- `main.tex`, Section 4 Proposition 1 and Table `\label{tabf}`
  (lines 406–459), Case A (lines 460–475), Case B (lines 545–552), Case C (lines 617–624),
  Case D (lines 683–690), and Case E (lines 696–702).

## Formalization Notes

Refutes the verbatim source-printed generator `symX4BPrinted` (`-(u / μ) ∂_u` instead of
`-(2 u / μ) ∂_u`) in Section 4.2 (lines 549–551); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold
open scoped ContDiff

/-! ### 1. Universal `3A₁` translation symmetries, open-domain congruence, and generic exactness -/

private lemma symX1_eq_coordTrans : symX1 = ScalarPdeVectorField.coordTrans 0 := by
  ext w u i
  · fin_cases i <;> simp [symX1_def]
  · simp [symX1_def]

private lemma symX2_eq_coordTrans : symX2 = ScalarPdeVectorField.coordTrans 1 := by
  ext w u i
  · fin_cases i <;> simp [symX2_def]
  · simp [symX2_def]

private lemma symX3_eq_coordTrans : symX3 = ScalarPdeVectorField.coordTrans 2 := by
  ext w u i
  · fin_cases i <;> simp [symX3_def]
  · simp [symX3_def]

private lemma prolong3Action_coordTrans_genQzkPde (a : Fin 3) (f : ℝ → ℝ) (q : ScalarJet3 3) :
    (ScalarPdeVectorField.coordTrans a).prolong3Action (genQzkPde f) q = 0 := by
  rcases q with ⟨w, u, u₁, u₂, u₃⟩
  rw [ScalarPdeVectorField.prolong3Action_def]
  have hp1 : (ScalarPdeVectorField.coordTrans a).prolong1 w u u₁ = 0 :=
    funext fun i ↦ ScalarPdeVectorField.prolong1_coordTrans ..
  have hp2 : (ScalarPdeVectorField.coordTrans a).prolong2 w u u₁ u₂ = 0 :=
    funext fun i ↦ funext fun j ↦ ScalarPdeVectorField.prolong2_coordTrans ..
  have hp3 : (ScalarPdeVectorField.coordTrans a).prolong3 w u u₁ u₂ u₃ = 0 :=
    funext fun i ↦ funext fun j ↦ funext fun k ↦ ScalarPdeVectorField.prolong3_coordTrans ..
  simp only [ScalarPdeVectorField.coordTrans_xi, ScalarPdeVectorField.coordTrans_eta,
    hp1, hp2, hp3]
  by_cases hd : DifferentiableAt ℝ (genQzkPde f) (w, u, u₁, u₂, u₃)
  · let L : (Fin 3 → ℝ) →L[ℝ] ScalarJet3 3 :=
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod 0
    let γ : (Fin 3 → ℝ) → ScalarJet3 3 := fun y ↦ (y, u, u₁, u₂, u₃)
    have hγ : HasFDerivAt γ L w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const (u, u₁, u₂, u₃) w)
    have hcomp : HasFDerivAt (fun y ↦ genQzkPde f (γ y))
        ((fderiv ℝ (genQzkPde f) (w, u, u₁, u₂, u₃)).comp L) w :=
      hd.hasFDerivAt.comp w hγ
    have hconst : HasFDerivAt (fun y ↦ genQzkPde f (γ y)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) w := by
      have heq : (fun y ↦ genQzkPde f (γ y)) = fun _ ↦ genQzkPde f (w, u, u₁, u₂, u₃) := by
        funext y; simp [γ, genQzkPde_apply]
      rw [heq]; exact hasFDerivAt_const _ _
    have hL0 := congrArg (fun φ : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ φ (Pi.single a 1))
      (hcomp.unique hconst)
    simpa [L, Prod.mk_zero_zero] using hL0
  · rw [fderiv_zero_of_not_differentiableAt hd]; simp

/-- `X₁ = ∂_t` is a Lie point symmetry of `genQzkPde f` for every `f : ℝ → ℝ` on every `S`. -/
theorem isScalarPde3SymmetryOn_symX1_genQzkPde (f : ℝ → ℝ) (S : Set ((Fin 3 → ℝ) × ℝ)) :
    IsScalarPde3SymmetryOn S symX1 (genQzkPde f) := by
  rw [isScalarPde3SymmetryOn_def]
  intro _ _ _ _ _
  rw [symX1_eq_coordTrans, prolong3Action_coordTrans_genQzkPde]

/-- `X₂ = ∂_x` is a Lie point symmetry of `genQzkPde f` for every `f : ℝ → ℝ` on every `S`. -/
theorem isScalarPde3SymmetryOn_symX2_genQzkPde (f : ℝ → ℝ) (S : Set ((Fin 3 → ℝ) × ℝ)) :
    IsScalarPde3SymmetryOn S symX2 (genQzkPde f) := by
  rw [isScalarPde3SymmetryOn_def]
  intro _ _ _ _ _
  rw [symX2_eq_coordTrans, prolong3Action_coordTrans_genQzkPde]

/-- `X₃ = ∂_z` is a Lie point symmetry of `genQzkPde f` for every `f : ℝ → ℝ` on every `S`. -/
theorem isScalarPde3SymmetryOn_symX3_genQzkPde (f : ℝ → ℝ) (S : Set ((Fin 3 → ℝ) × ℝ)) :
    IsScalarPde3SymmetryOn S symX3 (genQzkPde f) := by
  rw [isScalarPde3SymmetryOn_def]
  intro _ _ _ _ _
  rw [symX3_eq_coordTrans, prolong3Action_coordTrans_genQzkPde]

/-- Every `ℝ`-linear combination `c₁ X₁ + c₂ X₂ + c₃ X₃` is a Lie point symmetry of
`genQzkPde f` for every `f : ℝ → ℝ` on every `S`. -/
theorem isScalarPde3SymmetryOn_transSpan_genQzkPde (f : ℝ → ℝ) (S : Set ((Fin 3 → ℝ) × ℝ))
    (c₁ c₂ c₃ : ℝ) :
    IsScalarPde3SymmetryOn S (c₁ • symX1 + c₂ • symX2 + c₃ • symX3) (genQzkPde f) := by
  refine ((isScalarPde3SymmetryOn_symX1_genQzkPde f S).smul c₁).add
    ((isScalarPde3SymmetryOn_symX2_genQzkPde f S).smul c₂)
    (isSmooth_symX1.smul c₁) (isSmooth_symX2.smul c₂) |>.add
    ((isScalarPde3SymmetryOn_symX3_genQzkPde f S).smul c₃)
    ((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)) (isSmooth_symX3.smul c₃)

private lemma isOpen_fieldDom {U : Set ℝ} (hUo : IsOpen U) : IsOpen (fieldDom U) := by
  rw [fieldDom_def]; exact hUo.preimage continuous_snd

private lemma prolong1_congr_open {p : ℕ} {Ω : Set ((Fin p → ℝ) × ℝ)} (hΩ : IsOpen Ω)
    {X Y : ScalarPdeVectorField p} (hXY : ∀ w u, (w, u) ∈ Ω → X.xi w u = Y.xi w u ∧
      X.eta w u = Y.eta w u) :
    ∀ {w : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ), (w, u) ∈ Ω →
      X.prolong1 w u u₁ = Y.prolong1 w u u₁ := by
  intro w u u₁ hw
  funext i
  rw [ScalarPdeVectorField.prolong1_def, ScalarPdeVectorField.prolong1_def]
  have heta : (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) =ᶠ[nhds (w, u)]
      fun q ↦ Y.eta q.1 q.2 :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun q hq ↦ (hXY q.1 q.2 hq).2
  have hxi : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[nhds (w, u)]
      fun q ↦ Y.xi q.1 q.2 m := fun m ↦
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun q hq ↦ congrFun (hXY q.1 q.2 hq).1 m
  rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def, heta.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def, (hxi m).fderiv_eq]

private lemma prolong2_congr_open {p : ℕ} {Ω : Set ((Fin p → ℝ) × ℝ)} (hΩ : IsOpen Ω)
    {X Y : ScalarPdeVectorField p} (hXY : ∀ w u, (w, u) ∈ Ω → X.xi w u = Y.xi w u ∧
      X.eta w u = Y.eta w u) :
    ∀ {w : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ), (w, u) ∈ Ω →
      X.prolong2 w u u₁ u₂ = Y.prolong2 w u u₁ u₂ := by
  intro w u u₁ u₂ hw
  funext i j
  rw [ScalarPdeVectorField.prolong2_def, ScalarPdeVectorField.prolong2_def]
  have hΩ₁ : IsOpen {q : ScalarJet1 p | (q.1, q.2.1) ∈ Ω} :=
    hΩ.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hp1 : (fun q : ScalarJet1 p ↦ X.prolong1 q.1 q.2.1 q.2.2 j) =ᶠ[nhds (w, u, u₁)]
      fun q ↦ Y.prolong1 q.1 q.2.1 q.2.2 j :=
    Filter.eventuallyEq_of_mem (hΩ₁.mem_nhds hw) fun q hq ↦
      congrFun (prolong1_congr_open hΩ hXY q.2.2 hq) j
  have hxi : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[nhds (w, u)]
      fun q ↦ Y.xi q.1 q.2 m := fun m ↦
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun q hq ↦ congrFun (hXY q.1 q.2 hq).1 m
  rw [pdeTotalDeriv2_def, pdeTotalDeriv2_def, hp1.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def, (hxi m).fderiv_eq]

private lemma prolong3_congr_open {p : ℕ} {Ω : Set ((Fin p → ℝ) × ℝ)} (hΩ : IsOpen Ω)
    {X Y : ScalarPdeVectorField p} (hXY : ∀ w u, (w, u) ∈ Ω → X.xi w u = Y.xi w u ∧
      X.eta w u = Y.eta w u) :
    ∀ {w : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
      (u₃ : Fin p → Fin p → Fin p → ℝ), (w, u) ∈ Ω →
      X.prolong3 w u u₁ u₂ u₃ = Y.prolong3 w u u₁ u₂ u₃ := by
  intro w u u₁ u₂ u₃ hw
  funext i j k
  rw [ScalarPdeVectorField.prolong3_def, ScalarPdeVectorField.prolong3_def]
  have hΩ₂ : IsOpen {q : ScalarJet2 p | (q.1, q.2.1) ∈ Ω} :=
    hΩ.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hp2 : (fun q : ScalarJet2 p ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) =ᶠ[
      nhds (w, u, u₁, u₂)] fun q ↦ Y.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k :=
    Filter.eventuallyEq_of_mem (hΩ₂.mem_nhds hw) fun q hq ↦
      congrFun (congrFun (prolong2_congr_open hΩ hXY q.2.2.1 q.2.2.2 hq) j) k
  have hxi : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) =ᶠ[nhds (w, u)]
      fun q ↦ Y.xi q.1 q.2 m := fun m ↦
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) fun q hq ↦ congrFun (hXY q.1 q.2 hq).1 m
  rw [pdeTotalDeriv3_def, pdeTotalDeriv3_def, hp2.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def, (hxi m).fderiv_eq]

private lemma isScalarPde3SymmetryOn_congr_open {p : ℕ} {Ω : Set ((Fin p → ℝ) × ℝ)}
    (hΩ : IsOpen Ω) {X Y : ScalarPdeVectorField p}
    (hXY : ∀ w u, (w, u) ∈ Ω → X.xi w u = Y.xi w u ∧ X.eta w u = Y.eta w u)
    {H : ScalarJet3 p → ℝ} :
    IsScalarPde3SymmetryOn Ω X H ↔ IsScalarPde3SymmetryOn Ω Y H := by
  have hact : ∀ X₁ Y₁ : ScalarPdeVectorField p,
      (∀ w u, (w, u) ∈ Ω → X₁.xi w u = Y₁.xi w u ∧ X₁.eta w u = Y₁.eta w u) →
      IsScalarPde3SymmetryOn Ω Y₁ H → IsScalarPde3SymmetryOn Ω X₁ H := by
    intro X₁ Y₁ heq hY₁
    rw [isScalarPde3SymmetryOn_def] at hY₁ ⊢
    intro u hu z hz hH
    have heq' := heq z (u z) hz
    have hp1 := prolong1_congr_open hΩ heq (fun i ↦ spatialPartial i u z) hz
    have hp2 := prolong2_congr_open hΩ heq (fun i ↦ spatialPartial i u z)
      (fun i j ↦ spatialPartial i (spatialPartial j u) z) hz
    have hp3 := prolong3_congr_open hΩ heq (fun i ↦ spatialPartial i u z)
      (fun i j ↦ spatialPartial i (spatialPartial j u) z)
      (fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) z) hz
    have hactY := hY₁ u hu z hz hH
    rw [ScalarPdeVectorField.prolong3Action_def] at hactY ⊢
    simpa [jet3Ext_def, heq'.1, heq'.2, hp1, hp2, hp3] using hactY
  exact ⟨fun hX ↦ hact Y X (fun w u hw ↦ ⟨(hXY w u hw).1.symm, (hXY w u hw).2.symm⟩) hX,
    hact X Y hXY⟩

/-- Closed-form prolongation action of an Ovsiannikov affine generator
`affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆` on `genQzkPde f`. -/
theorem prolong3Action_ovsiannikovGen {f : ℝ → ℝ} (c₁ c₂ c₃ c₄ c₅ c₆ c₀ : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hf : DifferentiableAt ℝ f u) :
    (affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆).prolong3Action (genQzkPde f)
        (w, u, u₁, u₂, u₃) =
      (c₄ - 3 * c₅) * genQzkPde f (w, u, u₁, u₂, u₃) +
        ((c₄ * u + c₆) * deriv f u + 2 * c₅ * f u - c₀) * u₁ 2 := by
  rw [prolong3Action_affineGen_genQzkPde _ _ _ _ _ _ _ _ _ w u u₁ u₂ u₃ hf, genQzkPde_apply]
  ring

private lemma isScalarPde3SymmetryOn_ovsiannikovGen {f : ℝ → ℝ} {U : Set ℝ}
    (c₁ c₂ c₃ c₄ c₅ c₆ c₀ : ℝ) (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hode : ∀ u ∈ U, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) :
    IsScalarPde3SymmetryOn (fieldDom U) (affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆)
      (genQzkPde f) := by
  rw [isScalarPde3SymmetryOn_iff_symmJet3]
  intro w u u₁ u₂ u₃ hu _ hH
  rw [mem_fieldDom_iff] at hu
  rw [prolong3Action_ovsiannikovGen _ _ _ _ _ _ _ w u u₁ u₂ u₃ (hf u hu), hH, hode u hu]
  ring

private lemma isScalarPde3SymmetryOn_ovsiannikovGen_univ {f : ℝ → ℝ}
    (c₁ c₂ c₃ c₄ c₅ c₆ c₀ : ℝ) (hf : ∀ u : ℝ, DifferentiableAt ℝ f u)
    (hode : ∀ u : ℝ, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) :
    IsScalarPde3SymmetryOn Set.univ (affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆)
      (genQzkPde f) := by
  rw [← fieldDom_univ]
  exact isScalarPde3SymmetryOn_ovsiannikovGen c₁ c₂ c₃ c₄ c₅ c₆ c₀ (fun u _ ↦ hf u)
    (fun u _ ↦ hode u)

/-- For a generic differentiable function `f` on an open connected set `U ⊆ ℝ` (meaning no
nonzero `(c₄, c₅, c₆, c₀)` solves `(c₄ u + c₆) f'(u) + 2 c₅ f(u) = c₀` on `U`), every smooth Lie
point symmetry on `fieldDom U` agrees on `fieldDom U` with a combination of `symX1`, `symX2`,
and `symX3`. -/
theorem isScalarPde3SymmetryOn_generic_iff {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u)
    (hgen : ∀ c₄ c₅ c₆ c₀ : ℝ,
      (∀ u ∈ U, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) →
      c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 ∧ c₀ = 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde f) ↔
      ∃ c₁ c₂ c₃ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ U,
        X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).xi w u ∧
        X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).eta w u := by
  constructor
  · intro hsym
    have hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact one_ne_zero (hgen 1 0 0 0 fun u hu ↦ by simp [h u hu]).1
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXY, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst hUo hUc hf hnc hX hsym
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hgen c₄ c₅ c₆ c₀ hode
    refine ⟨c₁, c₂, c₃, fun w u hu ↦ ?_⟩
    have hcomb : affineGen 0 c₁ 0 c₂ 0 0 c₃ 0 0 = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 := by
      ext w' u' i
      · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def]
      · simp [symX1_def, symX2_def, symX3_def]
    simpa [hcomb] using hXY w u hu
  · rintro ⟨c₁, c₂, c₃, hXY⟩
    rw [isScalarPde3SymmetryOn_congr_open (isOpen_fieldDom hUo)
      (fun w u hu ↦ hXY w u (mem_fieldDom_iff.mp hu))]
    exact isScalarPde3SymmetryOn_transSpan_genQzkPde f (fieldDom U) c₁ c₂ c₃

/-- Global (`U = Set.univ`) specialization of `isScalarPde3SymmetryOn_generic_iff`. -/
theorem isScalarPde3SymmetryOn_generic_univ_iff {f : ℝ → ℝ}
    (hf : ∀ u : ℝ, DifferentiableAt ℝ f u)
    (hgen : ∀ c₄ c₅ c₆ c₀ : ℝ,
      (∀ u : ℝ, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) →
      c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 ∧ c₀ = 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde f) ↔
      ∃ c₁ c₂ c₃ : ℝ, X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 := by
  have hgen' : ∀ c₄ c₅ c₆ c₀ : ℝ,
      (∀ u ∈ (Set.univ : Set ℝ), (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) →
      c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 ∧ c₀ = 0 :=
    fun c₄ c₅ c₆ c₀ h ↦ hgen c₄ c₅ c₆ c₀ fun u ↦ h u trivial
  rw [← fieldDom_univ, isScalarPde3SymmetryOn_generic_iff isOpen_univ isPreconnected_univ
    (fun u _ ↦ hf u) hgen' hX]
  constructor
  · rintro ⟨c₁, c₂, c₃, hXY⟩
    refine ⟨c₁, c₂, c₃, ?_⟩
    ext w u i
    · exact congrFun (hXY w u trivial).1 i
    · exact (hXY w u trivial).2
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    exact ⟨c₁, c₂, c₃, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- The concrete nonlinearity `f(u) = u^3 + u` admits only the trivial solution `(0, 0, 0, 0)`
of the Ovsiannikov classifying ODE on `ℝ`. -/
theorem generic_cubic_witness_ode {c₄ c₅ c₆ c₀ : ℝ}
    (h : ∀ u : ℝ, (c₄ * u + c₆) * deriv (fun x : ℝ ↦ x ^ 3 + x) u +
      2 * c₅ * (u ^ 3 + u) = c₀) :
    c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 ∧ c₀ = 0 := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ x ^ 3 + x) u = 3 * u ^ 2 + 1 := fun u ↦ by
    have hda : HasDerivAt (fun x : ℝ ↦ x ^ 3 + x) (3 * u ^ 2 + 1) u := by
      simpa using ((hasDerivAt_pow 3 u).fun_add (hasDerivAt_id u))
    exact hda.deriv
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  rw [hd] at h0 h1 hm1 h2
  norm_num at h0 h1 hm1 h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Concrete non-vacuity witness for the generic `3A₁` case: the symmetry algebra of
`u_t + (u^3 + u) u_z + u_{zzz} + u_{xxz} = 0` on `Set.univ` is exact `span{symX1, symX2, symX3}`.
-/
theorem isScalarPde3SymmetryOn_generic_cubic_iff {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u : ℝ ↦ u ^ 3 + u)) ↔
      ∃ c₁ c₂ c₃ : ℝ, X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 :=
  isScalarPde3SymmetryOn_generic_univ_iff
    (fun _ ↦ (differentiableAt_pow 3).fun_add differentiableAt_id)
    (fun _ _ _ _ h ↦ generic_cubic_witness_ode h) hX

/-- Linear independence of `symX1`, `symX2`, `symX3` over `ℝ`. -/
theorem symX1_symX2_symX3_linearIndependent {c₁ c₂ c₃ : ℝ}
    (h : c₁ • symX1 + c₂ • symX2 + c₃ • symX3 = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have heq : affineGen 0 c₁ 0 c₂ 0 0 c₃ 0 0 = affineGen 0 0 0 0 0 0 0 0 0 := by
    simpa [symX1_def, symX2_def, symX3_def, affineGen_smul, affineGen_add, affineGen_zero] using h
  obtain ⟨-, hc1, -, hc2, -, -, hc3, -, -⟩ := affineGen_eq_iff.mp heq
  exact ⟨hc1, hc2, hc3⟩

/-! ### 2. Exact symmetry classifications for Table `\label{tabf}` (Cases A–E & Errata #2) -/

private lemma prolong1_symXbA {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (i : Fin 3) :
    (symXbA b).prolong1 w u u₁ i = spatialPartial i b w := by
  rw [ScalarPdeVectorField.prolong1_def]
  have hxi : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ (symXbA b).xi q.1 q.2 m) = 0 := fun m ↦
    funext fun q ↦ by simp [symXbA_xi]
  have heta : (fun q : (Fin 3 → ℝ) × ℝ ↦ (symXbA b).eta q.1 q.2) = fun q ↦ b q.1 :=
    funext fun q ↦ symXbA_eta b q.1 q.2
  simp only [hxi, heta, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  exact pdeTotalDeriv1_fst_only i (hb.differentiable (by simp) w)

private lemma prolong2_symXbA {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (symXbA b).prolong2 w u u₁ u₂ i j = spatialPartial i (spatialPartial j b) w := by
  rw [ScalarPdeVectorField.prolong2_def]
  have hxi : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ (symXbA b).xi q.1 q.2 m) = 0 := fun m ↦
    funext fun q ↦ by simp [symXbA_xi]
  have hp1 : (fun q : ScalarJet1 3 ↦ (symXbA b).prolong1 q.1 q.2.1 q.2.2 j) =
      fun q ↦ spatialPartial j b q.1 := funext fun q ↦ prolong1_symXbA hb q.1 q.2.1 q.2.2 j
  simp only [hxi, hp1, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  exact pdeTotalDeriv2_fst_only i ((contDiff_spatialPartial j hb).differentiable (by simp) w)

private lemma prolong3_symXbA {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    (symXbA b).prolong3 w u u₁ u₂ u₃ i j k =
      spatialPartial i (spatialPartial j (spatialPartial k b)) w := by
  rw [ScalarPdeVectorField.prolong3_def]
  have hxi : ∀ m : Fin 3, (fun q : (Fin 3 → ℝ) × ℝ ↦ (symXbA b).xi q.1 q.2 m) = 0 := fun m ↦
    funext fun q ↦ by simp [symXbA_xi]
  have hp2 : (fun q : ScalarJet2 3 ↦ (symXbA b).prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) =
      fun q ↦ spatialPartial j (spatialPartial k b) q.1 :=
    funext fun q ↦ prolong2_symXbA hb q.1 q.2.1 q.2.2.1 q.2.2.2 j k
  simp only [hxi, hp2, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  exact pdeTotalDeriv3_fst_only i
    ((contDiff_spatialPartial j (contDiff_spatialPartial k hb)).differentiable (by simp) w)

/-- Prolongation action of `symXbA b` on the constant-coefficient PDE `genQzkPde (fun _ ↦ u₀)`. -/
theorem prolong3Action_symXbA_genQzkPde (u₀ : ℝ) {b : (Fin 3 → ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (symXbA b).prolong3Action (genQzkPde (fun _ ↦ u₀)) (w, u, u₁, u₂, u₃) =
      genQzkPde (fun _ ↦ u₀) (jet3Ext b w) := by
  rw [prolong3Action_genQzkPde _ w u u₁ u₂ u₃ (differentiableAt_const u₀)]
  simp [prolong1_symXbA hb, prolong3_symXbA hb, jet3Ext_def, genQzkPde_apply]

/-- Every smooth classical solution `b` generates an infinite-dimensional Case A symmetry
`symXbA b` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symXbA_genQzkPde (u₀ : ℝ) {b : (Fin 3 → ℝ) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hsol : IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b) :
    IsScalarPde3SymmetryOn Set.univ (symXbA b) (genQzkPde (fun _ ↦ u₀)) := by
  rw [isScalarPde3SymmetryOn_def]
  intro _ _ w _ _
  rw [jet3Ext_def, prolong3Action_symXbA_genQzkPde u₀ hb]
  rw [isClassicalGenQzkSolOn_def] at hsol
  exact hsol.2 w trivial

/-- Complete symmetry iff classification for Case A (`f(u) = u₀`) on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_caseA_iff (u₀ : ℝ) {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun _ ↦ u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ b : (Fin 3 → ℝ) → ℝ,
        ContDiff ℝ ∞ b ∧ IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b ∧
          X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A + c₅ • symX5A u₀ + symXbA b := by
  constructor
  · exact eq_caseA_of_isScalarPde3SymmetryOn_const_univ u₀ hX
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, b, hb, hsol, rfl⟩
    have haff : affineGen (3 * c₅) c₁ c₅ c₂ c₅ (2 * u₀ * c₅) c₃ c₄ 0 =
        c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A + c₅ • symX5A u₀ := by
      ext w u i
      · fin_cases i <;>
          simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def] <;> ring
      · simp [symX1_def, symX2_def, symX3_def, symX4A_def, symX5A_def]
    have h1 : IsScalarPde3SymmetryOn Set.univ
        (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A + c₅ • symX5A u₀)
        (genQzkPde (fun _ ↦ u₀)) := by
      rw [← haff]
      exact isScalarPde3SymmetryOn_ovsiannikovGen_univ c₁ c₂ c₃ c₄ c₅ 0 (2 * u₀ * c₅)
        (fun _ ↦ differentiableAt_const u₀) fun u ↦ by simp; ring
    have hsm1 : (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4A + c₅ • symX5A u₀).IsSmooth := by
      rw [← haff]; exact isSmooth_affineGen _ _ _ _ _ _ _ _ _
    exact h1.add (isScalarPde3SymmetryOn_symXbA_genQzkPde u₀ hb hsol) hsm1 (isSmooth_symXbA hb)

/-- Complete symmetry iff classification for the general linear case `f(u) = a * u + u₀`
(`a ≠ 0`) on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_linear_iff {a : ℝ} (ha : a ≠ 0) (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u ↦ a * u + u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ,
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 +
          c₄ • affineGen 0 0 0 0 0 a 0 0 1 +
          c₅ • affineGen 3 0 1 0 1 (2 * u₀) 0 (-2) 0 := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ a * x + u₀) u = a := fun u ↦ by
    have hda : HasDerivAt (fun x : ℝ ↦ a * x + u₀) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).fun_add (hasDerivAt_const u u₀)
    exact hda.deriv
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun x : ℝ ↦ a * x + u₀) u := fun _ ↦
    (differentiableAt_id.const_mul a).fun_add (differentiableAt_const u₀)
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, rfl, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ hdiff ⟨0, by simp [hd 0, ha]⟩ hX hsym
    have h1 := hode 0; have h2 := hode 1
    rw [hd] at h1 h2
    have hc4 : c₄ = -2 * c₅ := by
      have hm : a * (c₄ + 2 * c₅) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left ha]
    have hc0 : c₀ = a * c₆ + 2 * c₅ * u₀ := by linarith
    refine ⟨c₁, c₂, c₃, c₆, c₅, ?_⟩
    ext w u i
    · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def, hc0, hc4] <;> ring
    · simp [symX1_def, symX2_def, symX3_def, hc4]; ring
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩
    have haff : c₁ • symX1 + c₂ • symX2 + c₃ • symX3 +
        c₄ • affineGen 0 0 0 0 0 a 0 0 1 +
        c₅ • affineGen 3 0 1 0 1 (2 * u₀) 0 (-2) 0 =
        affineGen (3 * c₅) c₁ c₅ c₂ c₅ (a * c₄ + 2 * c₅ * u₀) c₃ (-2 * c₅) c₄ := by
      ext w u i
      · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def] <;> ring
      · simp [symX1_def, symX2_def, symX3_def]; ring
    rw [haff]
    exact isScalarPde3SymmetryOn_ovsiannikovGen_univ c₁ c₂ c₃ (-2 * c₅) c₅ c₄
      (a * c₄ + 2 * c₅ * u₀) hdiff fun u ↦ by rw [hd]; ring

/-- Exact 5D symmetry iff classification for the standard qZK equation (`f(u) = u`,
`qzkPde`) on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_genQzkPde_id_iff {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X qzkPde ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ,
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5 := by
  have heq : qzkPde = genQzkPde (fun u : ℝ ↦ 1 * u + 0) := by
    rw [← genQzkPde_id]; congr 1; funext u; simp
  rw [heq, isScalarPde3SymmetryOn_linear_iff one_ne_zero 0 hX]
  simp [symX4_def, symX5_def]

/-- Case B forward symmetry: `X₄^B = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (2 / μ) u ∂_u`
is a Lie point symmetry of `genQzkPde (fun u ↦ u ^ μ + u₀)` on `fieldDom (Set.Ioi 0)` for all
`μ ≠ 0` and `u₀ : ℝ`. -/
theorem isScalarPde3SymmetryOn_symX4B_genQzkPde {μ : ℝ} (hμ : μ ≠ 0) (u₀ : ℝ) :
    IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) (symX4B μ u₀)
      (genQzkPde (fun u ↦ u ^ μ + u₀)) := by
  rw [symX4B_def]
  have h : affineGen 3 0 1 0 1 (2 * u₀) 0 (-2 / μ) 0 =
      affineGen (3 * 1) 0 1 0 1 (2 * u₀) 0 (-2 / μ) 0 := by norm_num
  rw [h]
  refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 (-2 / μ) 1 0 (2 * u₀)
    (fun u hu ↦ (Real.differentiableAt_rpow_const_of_ne μ (ne_of_gt hu)).fun_add
      (differentiableAt_const u₀)) ?_
  intro u hu
  have hda : HasDerivAt (fun x : ℝ ↦ x ^ μ + u₀) (μ * u ^ (μ - 1)) u := by
    simpa using (Real.hasDerivAt_rpow_const (p := μ) (Or.inl (ne_of_gt hu))).fun_add
      (hasDerivAt_const u u₀)
  rw [hda.deriv]
  have hur : u * u ^ (μ - 1) = u ^ μ := by
    have hadd := Real.rpow_add hu 1 (μ - 1)
    simpa [Real.rpow_one, add_sub_cancel] using hadd.symm
  calc
    ((-2 / μ) * u + 0) * (μ * u ^ (μ - 1)) + 2 * 1 * (u ^ μ + u₀) =
        (-2 / μ * μ) * (u * u ^ (μ - 1)) + 2 * u ^ μ + 2 * u₀ := by ring
    _ = -2 * u ^ μ + 2 * u ^ μ + 2 * u₀ := by rw [div_mul_cancel₀ _ hμ, hur]
    _ = 2 * u₀ := by ring

/-- Errata #2 counterexample: the verbatim source-printed generator
`symX4BPrinted μ u₀ = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (1 / μ) u ∂_u` (Section 4.2,
lines 549–551) is NOT a Lie point symmetry of `genQzkPde (fun u ↦ u ^ μ + u₀)` on
`fieldDom (Set.Ioi 0)` for any `μ ≠ 0`. -/
theorem not_isScalarPde3SymmetryOn_symX4BPrinted {μ : ℝ} (hμ : μ ≠ 0) (u₀ : ℝ) :
    ¬ IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) (symX4BPrinted μ u₀)
      (genQzkPde (fun u ↦ u ^ μ + u₀)) := by
  intro hsym
  rw [isScalarPde3SymmetryOn_iff_symmJet3] at hsym
  let u₁ : Fin 3 → ℝ := mkCoord (-(1 + u₀)) 0 1
  have hjet := hsym 0 1 u₁ 0 0 (by simp)
    (isSymmJet3_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩)
    (by simp [genQzkPde_apply, u₁])
  have hda : HasDerivAt (fun x : ℝ ↦ x ^ μ + u₀) (μ * (1 : ℝ) ^ (μ - 1)) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := μ) (Or.inl one_ne_zero)).fun_add
      (hasDerivAt_const 1 u₀)
  rw [symX4BPrinted_def,
    prolong3Action_affineGen_genQzkPde _ _ _ _ _ _ _ _ _ 0 1 u₁ 0 0 hda.differentiableAt,
    hda.deriv] at hjet
  simp only [Real.one_rpow, mul_one, mul_zero, add_zero, Pi.zero_apply,
    u₁, mkCoord_zero, mkCoord_two] at hjet
  have hm : μ * (-1 / μ) = -1 := by field_simp [hμ]
  have heq : (-1 / μ - 3) * -(1 + u₀) + (μ * (-1 / μ) + (1 + u₀) * (-1 / μ - 1) - 2 * u₀) =
      1 := by
    calc
      (-1 / μ - 3) * -(1 + u₀) + (μ * (-1 / μ) + (1 + u₀) * (-1 / μ - 1) - 2 * u₀) =
          μ * (-1 / μ) + 2 := by ring
      _ = 1 := by rw [hm]; norm_num
  linarith

/-- Complete symmetry iff classification for Case B (`f(u) = u ^ μ + u₀` on `fieldDom (Set.Ioi 0)`)
when `μ ≠ 0` and `μ ≠ 1`. -/
theorem isScalarPde3SymmetryOn_caseB_iff {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) X (genQzkPde (fun u ↦ u ^ μ + u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
        X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4B μ u₀).xi w u ∧
        X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4B μ u₀).eta w u := by
  have hd : ∀ u : ℝ, 0 < u → deriv (fun x : ℝ ↦ x ^ μ + u₀) u = μ * u ^ (μ - 1) :=
    fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl (ne_of_gt hu))).add_const u₀).deriv
  have hdiff : ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun x : ℝ ↦ x ^ μ + u₀) u :=
    fun u hu ↦ (Real.differentiableAt_rpow_const_of_ne μ (ne_of_gt hu)).fun_add
      (differentiableAt_const u₀)
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXY, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst isOpen_Ioi isPreconnected_Ioi hdiff
        ⟨1, by norm_num, by rw [hd 1 (by norm_num)]; simpa using hμ0⟩ hX hsym
    have hfun : ∀ u : ℝ, 0 < u →
        (μ * c₄ + 2 * c₅) * u ^ μ + (μ * c₆) * u ^ (μ - 1) + (2 * c₅ * u₀ - c₀) = 0 := by
      intro u hu
      have h := hode u hu
      rw [hd u hu] at h
      have hur : u * u ^ (μ - 1) = u ^ μ := by
        have hadd := Real.rpow_add hu 1 (μ - 1)
        simpa [Real.rpow_one, add_sub_cancel] using hadd.symm
      calc
        (μ * c₄ + 2 * c₅) * u ^ μ + (μ * c₆) * u ^ (μ - 1) + (2 * c₅ * u₀ - c₀) =
            c₄ * μ * (u * u ^ (μ - 1)) + c₆ * μ * u ^ (μ - 1) + 2 * c₅ * (u ^ μ + u₀) - c₀ := by
          rw [hur]; ring
        _ = (c₄ * u + c₆) * (μ * u ^ (μ - 1)) + 2 * c₅ * (u ^ μ + u₀) - c₀ := by ring
        _ = 0 := by linarith
    have hderiv : ∀ u : ℝ, 0 < u →
        (μ * c₄ + 2 * c₅) * μ * u ^ (μ - 1) + (μ * c₆) * (μ - 1) * u ^ (μ - 2) = 0 := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hda : HasDerivAt (fun x : ℝ ↦ (μ * c₄ + 2 * c₅) * x ^ μ +
            (μ * c₆) * x ^ (μ - 1) + (2 * c₅ * u₀ - c₀))
          ((μ * c₄ + 2 * c₅) * (μ * u ^ (μ - 1)) + (μ * c₆) * ((μ - 1) * u ^ (μ - 1 - 1)))
          u :=
        (((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hu0)).const_mul _).fun_add
          ((Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl hu0)).const_mul _)).add_const _
      have hev : (fun x : ℝ ↦ (μ * c₄ + 2 * c₅) * x ^ μ +
            (μ * c₆) * x ^ (μ - 1) + (2 * c₅ * u₀ - c₀)) =ᶠ[nhds u] 0 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ hfun x hx
      have hd0 : deriv (fun x : ℝ ↦ (μ * c₄ + 2 * c₅) * x ^ μ +
            (μ * c₆) * x ^ (μ - 1) + (2 * c₅ * u₀ - c₀)) u = 0 := by
        rw [hev.deriv_eq]; simp
      rw [hda.deriv, show μ - 1 - 1 = μ - 2 by ring] at hd0
      linarith
    have hlin : ∀ u : ℝ, 0 < u →
        (μ * c₄ + 2 * c₅) * μ * u + (μ * c₆) * (μ - 1) = 0 := by
      intro u hu
      have hd0 := congrArg (· * u ^ (2 - μ)) (hderiv u hu)
      have h1 : u ^ (μ - 1) * u ^ (2 - μ) = u := by
        have hadd := Real.rpow_add hu (μ - 1) (2 - μ)
        rw [show μ - 1 + (2 - μ) = 1 by ring, Real.rpow_one] at hadd; exact hadd.symm
      have h2 : u ^ (μ - 2) * u ^ (2 - μ) = 1 := by
        have hadd := Real.rpow_add hu (μ - 2) (2 - μ)
        rw [show μ - 2 + (2 - μ) = 0 by ring, Real.rpow_zero] at hadd; exact hadd.symm
      calc
        (μ * c₄ + 2 * c₅) * μ * u + (μ * c₆) * (μ - 1) =
            (μ * c₄ + 2 * c₅) * μ * (u ^ (μ - 1) * u ^ (2 - μ)) +
              (μ * c₆) * (μ - 1) * (u ^ (μ - 2) * u ^ (2 - μ)) := by rw [h1, h2, mul_one]
        _ = ((μ * c₄ + 2 * c₅) * μ * u ^ (μ - 1) +
              (μ * c₆) * (μ - 1) * u ^ (μ - 2)) * u ^ (2 - μ) := by ring
        _ = 0 := by rw [hd0, zero_mul]
    have hl1 := hlin 1 (by norm_num); have hl2 := hlin 2 (by norm_num)
    have hA0 : μ * c₄ + 2 * c₅ = 0 :=
      (mul_eq_zero.mp (by linarith : (μ * c₄ + 2 * c₅) * μ = 0)).resolve_right hμ0
    have hB0 : μ * c₆ = 0 :=
      (mul_eq_zero.mp (by rw [hA0] at hl1; linarith)).resolve_right (sub_ne_zero.mpr hμ1)
    have hc6 : c₆ = 0 := (mul_eq_zero.mp hB0).resolve_left hμ0
    have hc4 : c₄ = (-2 / μ) * c₅ := by field_simp [hμ0]; linarith
    have hc0 : c₀ = 2 * u₀ * c₅ := by
      have hf1 := hfun 1 (by norm_num)
      simp only [Real.one_rpow, mul_one] at hf1
      rw [hA0, hB0] at hf1; linarith
    refine ⟨c₁, c₂, c₃, c₅, fun w u hu ↦ ?_⟩
    have hcomb : affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆ =
        c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₅ • symX4B μ u₀ := by
      ext w' u' i
      · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def, symX4B_def, hc0] <;> ring
      · simp [symX1_def, symX2_def, symX3_def, symX4B_def, hc4, hc6]; ring
    simpa [hcomb] using hXY w u hu
  · rintro ⟨c₁, c₂, c₃, c₄, hXY⟩
    rw [isScalarPde3SymmetryOn_congr_open (isOpen_fieldDom isOpen_Ioi)
      (fun w u hu ↦ hXY w u (mem_fieldDom_iff.mp hu))]
    have h123 := isScalarPde3SymmetryOn_transSpan_genQzkPde (fun u ↦ u ^ μ + u₀)
      (fieldDom (Set.Ioi 0)) c₁ c₂ c₃
    have h4 := (isScalarPde3SymmetryOn_symX4B_genQzkPde hμ0 u₀).smul c₄
    have hsm : (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).IsSmooth :=
      ((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)).add (isSmooth_symX3.smul c₃)
    exact h123.add h4 hsm ((isSmooth_symX4B μ u₀).smul c₄)

/-- Case C quadratic nonlinearity as an affine `u`-shift of the `μ = 2` power law:
`u + κ u² + u₀ = κ (u + 1 / (2 κ))² + (u₀ - 1 / (4 κ))`. -/
theorem caseC_eq_shifted_sq {κ : ℝ} (hκ : κ ≠ 0) (u₀ u : ℝ) :
    u + κ * u ^ 2 + u₀ = κ * (u + 1 / (2 * κ)) ^ 2 + (u₀ - 1 / (4 * κ)) := by
  field_simp [hκ]; ring

/-- Case C forward symmetry: `X₄^C` is a Lie point symmetry of
`genQzkPde (fun u ↦ u + κ u² + u₀)` on `Set.univ` for all `κ, u₀ : ℝ`. -/
theorem isScalarPde3SymmetryOn_symX4C_genQzkPde (κ u₀ : ℝ) :
    IsScalarPde3SymmetryOn Set.univ (symX4C κ u₀)
      (genQzkPde (fun u ↦ u + κ * u ^ 2 + u₀)) := by
  rw [symX4C_def]
  have h : affineGen (6 * κ) 0 (2 * κ) 0 (2 * κ) (4 * u₀ * κ - 1) 0 (-2 * κ) (-1) =
      affineGen (3 * (2 * κ)) 0 (2 * κ) 0 (2 * κ) (4 * u₀ * κ - 1) 0 (-2 * κ) (-1) := by
    congr 1; ring
  rw [h]
  refine isScalarPde3SymmetryOn_ovsiannikovGen_univ 0 0 0 (-2 * κ) (2 * κ) (-1) (4 * u₀ * κ - 1)
    (fun _ ↦ (differentiableAt_id.fun_add ((differentiableAt_pow 2).const_mul κ)).fun_add
      (differentiableAt_const u₀)) fun u ↦ ?_
  have hda : HasDerivAt (fun x : ℝ ↦ x + κ * x ^ 2 + u₀) (1 + κ * (2 * u)) u := by
    simpa using ((hasDerivAt_id u).fun_add ((hasDerivAt_pow 2 u).const_mul κ)).fun_add
      (hasDerivAt_const u u₀)
  rw [hda.deriv]; ring

/-- Complete symmetry iff classification for Case C (`f(u) = u + κ u² + u₀`, `κ ≠ 0`) on
`Set.univ`. -/
theorem isScalarPde3SymmetryOn_caseC_iff {κ : ℝ} (hκ : κ ≠ 0) (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u ↦ u + κ * u ^ 2 + u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ,
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4C κ u₀ := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ x + κ * x ^ 2 + u₀) u = 1 + 2 * κ * u := fun u ↦ by
    have hda : HasDerivAt (fun x : ℝ ↦ x + κ * x ^ 2 + u₀) (1 + 2 * κ * u) u := by
      simpa [mul_assoc, mul_left_comm] using
        ((hasDerivAt_id u).fun_add ((hasDerivAt_pow 2 u).const_mul κ)).fun_add
          (hasDerivAt_const u u₀)
    exact hda.deriv
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun x : ℝ ↦ x + κ * x ^ 2 + u₀) u := fun _ ↦
    (differentiableAt_id.fun_add ((differentiableAt_pow 2).const_mul κ)).fun_add
      (differentiableAt_const u₀)
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, rfl, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ hdiff ⟨0, by simp [hd 0]⟩ hX hsym
    have h0 := hode 0; have h1 := hode 1; have hm1 := hode (-1)
    rw [hd] at h0 h1 hm1
    have hc4 : c₄ = -c₅ := by
      have hm : 4 * κ * (c₄ + c₅) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hκ)]
    have hc6 : c₆ = -(c₅ / (2 * κ)) := by
      have hlin : c₅ + 2 * κ * c₆ = 0 := by rw [hc4] at h1; linarith
      field_simp [hκ]; linarith
    have hc0 : c₀ = (4 * u₀ * κ - 1) * (c₅ / (2 * κ)) := by
      have h0' : c₆ + 2 * c₅ * u₀ = c₀ := by simpa using h0
      rw [hc6] at h0'; field_simp [hκ] at h0' ⊢; linarith
    refine ⟨c₁, c₂, c₃, c₅ / (2 * κ), ?_⟩
    ext w u i
    · fin_cases i <;>
        simp [symX1_def, symX2_def, symX3_def, symX4C_def, hc0] <;> field_simp [hκ] <;> ring
    · simp [symX1_def, symX2_def, symX3_def, symX4C_def, hc4, hc6]; field_simp [hκ]
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    have hsm : (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).IsSmooth :=
      ((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)).add (isSmooth_symX3.smul c₃)
    exact (isScalarPde3SymmetryOn_transSpan_genQzkPde _ Set.univ c₁ c₂ c₃).add
      ((isScalarPde3SymmetryOn_symX4C_genQzkPde κ u₀).smul c₄) hsm
      ((isSmooth_symX4C κ u₀).smul c₄)

/-- Case D forward symmetry: `X₄^D = 3t ∂_t + x ∂_x + (z + 2 u₀ t) ∂_z - (2 / μ) ∂_u`
is a Lie point symmetry of `genQzkPde (fun u ↦ Real.exp (μ * u) + u₀)` on `Set.univ` for all
`μ ≠ 0` and `u₀ : ℝ`. -/
theorem isScalarPde3SymmetryOn_symX4D_genQzkPde {μ : ℝ} (hμ : μ ≠ 0) (u₀ : ℝ) :
    IsScalarPde3SymmetryOn Set.univ (symX4D μ u₀)
      (genQzkPde (fun u ↦ Real.exp (μ * u) + u₀)) := by
  rw [symX4D_def]
  have h : affineGen 3 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) =
      affineGen (3 * 1) 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) := by norm_num
  rw [h]
  refine isScalarPde3SymmetryOn_ovsiannikovGen_univ 0 0 0 0 1 (-2 / μ) (2 * u₀)
    (fun _ ↦ ((differentiableAt_id.const_mul μ).exp).fun_add (differentiableAt_const u₀))
    fun u ↦ ?_
  have hda : HasDerivAt (fun x : ℝ ↦ Real.exp (μ * x) + u₀) (μ * Real.exp (μ * u)) u := by
    simpa [mul_comm μ] using (((hasDerivAt_id u).const_mul μ).exp).fun_add (hasDerivAt_const u u₀)
  rw [hda.deriv]; field_simp [hμ]; ring

/-- Complete symmetry iff classification for Case D (`f(u) = exp(μ u) + u₀`, `μ ≠ 0`) on
`Set.univ`. -/
theorem isScalarPde3SymmetryOn_caseD_iff {μ : ℝ} (hμ : μ ≠ 0) (u₀ : ℝ)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u ↦ Real.exp (μ * u) + u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ,
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4D μ u₀ := by
  have hd : ∀ u : ℝ, deriv (fun x : ℝ ↦ Real.exp (μ * x) + u₀) u = μ * Real.exp (μ * u) :=
    fun u ↦ by
      have hda : HasDerivAt (fun x : ℝ ↦ Real.exp (μ * x) + u₀) (μ * Real.exp (μ * u)) u := by
        simpa [mul_comm μ] using
          (((hasDerivAt_id u).const_mul μ).exp).fun_add (hasDerivAt_const u u₀)
      exact hda.deriv
  have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun x : ℝ ↦ Real.exp (μ * x) + u₀) u := fun _ ↦
    ((differentiableAt_id.const_mul μ).exp).fun_add (differentiableAt_const u₀)
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, rfl, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ hdiff ⟨0, by simp [hd 0, hμ]⟩ hX hsym
    have hfun : ∀ u : ℝ,
        (μ * c₄ * u + (μ * c₆ + 2 * c₅)) * Real.exp (μ * u) + (2 * c₅ * u₀ - c₀) = 0 := by
      intro u; have h := hode u; rw [hd u] at h; linarith
    have hderiv : ∀ u : ℝ,
        (μ * c₄ * μ * u + (μ * c₄ + (μ * c₆ + 2 * c₅) * μ)) * Real.exp (μ * u) = 0 := by
      intro u
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (μ * x)) (μ * Real.exp (μ * u)) u := by
        simpa [mul_comm μ] using ((hasDerivAt_id u).const_mul μ).exp
      have hlin : HasDerivAt (fun x : ℝ ↦ μ * c₄ * x + (μ * c₆ + 2 * c₅)) (μ * c₄) u := by
        simpa using ((hasDerivAt_id u).const_mul (μ * c₄)).fun_add
          (hasDerivAt_const u (μ * c₆ + 2 * c₅))
      have hda := (hlin.fun_mul hexp).fun_add (hasDerivAt_const u (2 * c₅ * u₀ - c₀))
      have hev : (fun x : ℝ ↦ (μ * c₄ * x + (μ * c₆ + 2 * c₅)) * Real.exp (μ * x) +
            (2 * c₅ * u₀ - c₀)) =ᶠ[nhds u] 0 :=
        Filter.Eventually.of_forall hfun
      have hd0 : deriv (fun x : ℝ ↦ (μ * c₄ * x + (μ * c₆ + 2 * c₅)) * Real.exp (μ * x) +
            (2 * c₅ * u₀ - c₀)) u = 0 := by rw [hev.deriv_eq]; simp
      rw [hda.deriv] at hd0; linarith
    have hlin : ∀ u : ℝ, μ * c₄ * μ * u + (μ * c₄ + (μ * c₆ + 2 * c₅) * μ) = 0 := fun u ↦
      (mul_eq_zero.mp (hderiv u)).resolve_right (Real.exp_ne_zero _)
    have hl0 := hlin 0; have hl1 := hlin 1
    have hA0 : μ * c₄ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hμ
    have hc4 : c₄ = 0 := (mul_eq_zero.mp hA0).resolve_left hμ
    have hc6 : c₆ = -(2 / μ) * c₅ := by
      have hm := (mul_eq_zero.mp (by rw [hA0] at hl0; linarith :
        (μ * c₆ + 2 * c₅) * μ = 0)).resolve_right hμ
      field_simp [hμ]; linarith
    have hc0 : c₀ = 2 * u₀ * c₅ := by
      have hf0 := hfun 0
      simp only [mul_zero, Real.exp_zero, mul_one, hc4, zero_add] at hf0
      have hm : μ * c₆ + 2 * c₅ = 0 := by field_simp [hμ]; rw [hc6]; field_simp [hμ]; ring
      rw [hm] at hf0; linarith
    refine ⟨c₁, c₂, c₃, c₅, ?_⟩
    ext w u i
    · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def, symX4D_def, hc0] <;> ring
    · simp [symX1_def, symX2_def, symX3_def, symX4D_def, hc4, hc6]; ring
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    have hsm : (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).IsSmooth :=
      ((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)).add (isSmooth_symX3.smul c₃)
    exact (isScalarPde3SymmetryOn_transSpan_genQzkPde _ Set.univ c₁ c₂ c₃).add
      ((isScalarPde3SymmetryOn_symX4D_genQzkPde hμ u₀).smul c₄) hsm
      ((isSmooth_symX4D μ u₀).smul c₄)

/-- Case E forward symmetry: `X₄^E = t ∂_z + u ∂_u` is a Lie point symmetry of
`genQzkPde (fun u ↦ Real.log u + u₀)` on `fieldDom (Set.Ioi 0)`. -/
theorem isScalarPde3SymmetryOn_symX4E_genQzkPde (u₀ : ℝ) :
    IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) symX4E
      (genQzkPde (fun u ↦ Real.log u + u₀)) := by
  rw [symX4E_def]
  have h : affineGen 0 0 0 0 0 1 0 1 0 = affineGen (3 * 0) 0 0 0 0 1 0 1 0 := by norm_num
  rw [h]
  refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 1 0 0 1
    (fun u hu ↦ (Real.differentiableAt_log (ne_of_gt hu)).fun_add (differentiableAt_const u₀))
    fun u hu ↦ ?_
  have hda : HasDerivAt (fun x : ℝ ↦ Real.log x + u₀) u⁻¹ u :=
    (Real.hasDerivAt_log (ne_of_gt hu)).add_const u₀
  rw [hda.deriv]; field_simp [ne_of_gt hu]; ring

/-- Complete symmetry iff classification for Case E (`f(u) = ln u + u₀` on
`fieldDom (Set.Ioi 0)`). -/
theorem isScalarPde3SymmetryOn_caseE_iff (u₀ : ℝ) {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) X (genQzkPde (fun u ↦ Real.log u + u₀)) ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
        X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4E).xi w u ∧
        X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4E).eta w u := by
  have hd : ∀ u : ℝ, 0 < u → deriv (fun x : ℝ ↦ Real.log x + u₀) u = u⁻¹ :=
    fun u hu ↦ ((Real.hasDerivAt_log (ne_of_gt hu)).add_const u₀).deriv
  have hdiff : ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun x : ℝ ↦ Real.log x + u₀) u :=
    fun u hu ↦ (Real.differentiableAt_log (ne_of_gt hu)).fun_add (differentiableAt_const u₀)
  constructor
  · intro hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXY, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst isOpen_Ioi isPreconnected_Ioi hdiff
        ⟨1, by norm_num, by rw [hd 1 (by norm_num)]; norm_num⟩ hX hsym
    have hfun : ∀ u : ℝ, 0 < u →
        (c₄ + 2 * c₅ * u₀ - c₀) + c₆ * u⁻¹ + 2 * c₅ * Real.log u = 0 := by
      intro u hu; have h := hode u hu; rw [hd u hu] at h
      have hu0 : u ≠ 0 := ne_of_gt hu
      calc
        (c₄ + 2 * c₅ * u₀ - c₀) + c₆ * u⁻¹ + 2 * c₅ * Real.log u =
            (c₄ * u + c₆) * u⁻¹ + 2 * c₅ * (Real.log u + u₀) - c₀ := by field_simp [hu0]; ring
        _ = 0 := by linarith
    have h1 := hfun 1 (by norm_num)
    have hderiv : ∀ u : ℝ, 0 < u → -c₆ * u ^ (-2 : ℤ) + 2 * c₅ * u⁻¹ = 0 := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hda := ((hasDerivAt_const u (c₄ + 2 * c₅ * u₀ - c₀)).fun_add
        ((hasDerivAt_inv hu0).const_mul c₆)).fun_add ((Real.hasDerivAt_log hu0).const_mul (2 * c₅))
      have hev : (fun x : ℝ ↦ (c₄ + 2 * c₅ * u₀ - c₀) + c₆ * x⁻¹ + 2 * c₅ * Real.log x) =ᶠ[
          nhds u] 0 :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ hfun x hx
      have hd0 : deriv (fun x : ℝ ↦ (c₄ + 2 * c₅ * u₀ - c₀) + c₆ * x⁻¹ +
            2 * c₅ * Real.log x) u = 0 := by rw [hev.deriv_eq]; simp
      rw [hda.deriv, zero_add,
        show -(u ^ 2)⁻¹ = -u ^ (-2 : ℤ) by rw [zpow_neg, zpow_two, sq]] at hd0
      linarith
    have hlin : ∀ u : ℝ, 0 < u → -c₆ + 2 * c₅ * u = 0 := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hd0 := congrArg (· * u ^ (2 : ℤ)) (hderiv u hu)
      have hz1 : u ^ (-2 : ℤ) * u ^ (2 : ℤ) = 1 := by rw [← zpow_add₀ hu0]; norm_num
      have hz2 : u⁻¹ * u ^ (2 : ℤ) = u := by field_simp [hu0]
      calc
        -c₆ + 2 * c₅ * u = -c₆ * (u ^ (-2 : ℤ) * u ^ (2 : ℤ)) +
            2 * c₅ * (u⁻¹ * u ^ (2 : ℤ)) := by rw [hz1, hz2, mul_one]
        _ = (-c₆ * u ^ (-2 : ℤ) + 2 * c₅ * u⁻¹) * u ^ (2 : ℤ) := by ring
        _ = 0 := by rw [hd0, zero_mul]
    have hl1 := hlin 1 (by norm_num); have hl2 := hlin 2 (by norm_num)
    have hc5 : c₅ = 0 := by linarith
    have hc6 : c₆ = 0 := by linarith
    have hc0 : c₀ = c₄ := by
      simp only [Real.log_one, inv_one, mul_one, mul_zero, add_zero, hc5, hc6] at h1; linarith
    refine ⟨c₁, c₂, c₃, c₄, fun w u hu ↦ ?_⟩
    have hcomb : affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆ =
        c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4E := by
      ext w' u' i
      · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def, symX4E_def, hc5, hc0]; ring
      · simp [symX1_def, symX2_def, symX3_def, symX4E_def, hc6]
    simpa [hcomb] using hXY w u hu
  · rintro ⟨c₁, c₂, c₃, c₄, hXY⟩
    rw [isScalarPde3SymmetryOn_congr_open (isOpen_fieldDom isOpen_Ioi)
      (fun w u hu ↦ hXY w u (mem_fieldDom_iff.mp hu))]
    have h123 := isScalarPde3SymmetryOn_transSpan_genQzkPde (fun u ↦ Real.log u + u₀)
      (fieldDom (Set.Ioi 0)) c₁ c₂ c₃
    have h4 := (isScalarPde3SymmetryOn_symX4E_genQzkPde u₀).smul c₄
    have hsm : (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).IsSmooth :=
      ((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)).add (isSmooth_symX3.smul c₃)
    exact h123.add h4 hsm (isSmooth_symX4E.smul c₄)

/-! ### 3. Complete Ovsiannikov Classification and Proposition 1 -/

private lemma const_ode_false {U : Set ℝ} (hUo : IsOpen U) {f : ℝ → ℝ}
    (hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0) (hc : ∃ c : ℝ, ∀ u ∈ U, f u = c) : False := by
  obtain ⟨u₁, hu₁, hne⟩ := hnc
  obtain ⟨c, hc⟩ := hc
  have hev : f =ᶠ[nhds u₁] fun _ ↦ c := Filter.eventuallyEq_of_mem (hUo.mem_nhds hu₁) hc
  exact hne (by rw [hev.deriv_eq]; simp)

private lemma eq_of_deriv_eq_zero_avoiding_point {U : Set ℝ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) {a : ℝ}
    (hd : ∀ u ∈ U, u ≠ a → deriv f u = 0) :
    ∃ c : ℝ, ∀ u ∈ U, f u = c := by
  have hcont : ContinuousOn f U := fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt
  by_cases ha : a ∈ U
  · refine ⟨f a, fun u hu ↦ ?_⟩
    rcases lt_trichotomy u a with hlt | rfl | hgt
    · have hsub : Set.Icc u a ⊆ U := hUc.ordConnected.out hu ha
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt (hcont.mono hsub)
        (fun x hx ↦ (hf x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableWithinAt)
      rw [hd ξ (hsub ⟨hξ.1.le, hξ.2.le⟩) (ne_of_lt hξ.2)] at hslope
      have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
      linarith
    · rfl
    · have hsub : Set.Icc a u ⊆ U := hUc.ordConnected.out ha hu
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hgt (hcont.mono hsub)
        (fun x hx ↦ (hf x (hsub ⟨hx.1.le, hx.2.le⟩)).differentiableWithinAt)
      rw [hd ξ (hsub ⟨hξ.1.le, hξ.2.le⟩) (ne_of_gt hξ.1)] at hslope
      have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hgt))
      linarith
  · have hd' : ∀ u ∈ U, deriv f u = 0 := fun u hu ↦ hd u hu (fun h ↦ ha (h ▸ hu))
    by_cases hne : U.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      exact ⟨f u₀, fun u hu ↦ hUo.is_const_of_deriv_eq_zero hUc
        (fun x hx ↦ (hf x hx).differentiableWithinAt) hd' hu hu₀⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h ↦ h.elim⟩

private lemma pow_ode_const_pos {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) {μ u₀ b : ℝ}
    (hode : ∀ u ∈ U, (u + b) * deriv f u - μ * (f u - u₀) = 0) :
    ∃ Apos : ℝ, ∀ u ∈ U, 0 < u + b → f u = Apos * (u + b) ^ μ + u₀ := by
  let Upos := U ∩ Set.Ioi (-b)
  by_cases hne : Upos.Nonempty
  · obtain ⟨up, hup⟩ := hne
    let hp : ℝ → ℝ := fun u ↦ (f u - u₀) * (u + b) ^ (-μ)
    have hdhp : ∀ x ∈ Upos, deriv hp x = 0 := fun x hx ↦ by
      have hxpos : 0 < x + b := by
        simp only [Upos, Set.mem_inter_iff, Set.mem_Ioi] at hx; linarith
      have hpow : HasDerivAt (fun t : ℝ ↦ (t + b) ^ (-μ)) ((-μ) * (x + b) ^ (-μ - 1)) x := by
        simpa using
          ((hasDerivAt_id x).add_const b).rpow_const (p := -μ) (Or.inl (ne_of_gt hxpos))
      have hda := ((hf x hx.1).hasDerivAt.sub_const u₀).fun_mul hpow
      have hadd : (x + b) ^ (-μ) = (x + b) * (x + b) ^ (-μ - 1) := by
        have ha := Real.rpow_add hxpos 1 (-μ - 1)
        rw [show (1 : ℝ) + (-μ - 1) = -μ by ring, Real.rpow_one] at ha; exact ha
      rw [hda.deriv]
      calc
        deriv f x * (x + b) ^ (-μ) + (f x - u₀) * (-μ * (x + b) ^ (-μ - 1)) =
            ((x + b) * deriv f x - μ * (f x - u₀)) * (x + b) ^ (-μ - 1) := by rw [hadd]; ring
        _ = 0 := by rw [hode x hx.1, zero_mul]
    have hdiff : DifferentiableOn ℝ hp Upos := fun x hx ↦ by
      have hxpos : 0 < x + b := by
        simp only [Upos, Set.mem_inter_iff, Set.mem_Ioi] at hx; linarith
      exact (((hf x hx.1).fun_sub (differentiableAt_const u₀)).fun_mul
        ((Real.differentiableAt_rpow_const_of_ne (-μ) (ne_of_gt hxpos)).comp x
          (differentiableAt_id.fun_add (differentiableAt_const b)))).differentiableWithinAt
    refine ⟨hp up, fun u hu hpos ↦ ?_⟩
    have heq := (hUo.inter isOpen_Ioi).is_const_of_deriv_eq_zero
      (hUc.ordConnected.inter Set.ordConnected_Ioi).isPreconnected hdiff hdhp
      ⟨hu, by simpa using by linarith⟩ hup
    have hr : (u + b) ^ (-μ) * (u + b) ^ μ = 1 := by rw [← Real.rpow_add hpos]; simp
    calc
      f u = ((f u - u₀) * (u + b) ^ (-μ)) * (u + b) ^ μ + u₀ := by
            rw [mul_assoc, hr, mul_one, sub_add_cancel]
      _ = hp up * (u + b) ^ μ + u₀ := by rw [← heq]
  · exact ⟨0, fun u hu hpos ↦ absurd ⟨u, hu, by simp only [Set.mem_Ioi]; linarith⟩ hne⟩

private lemma pow_ode_const_neg {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) {μ u₀ b : ℝ}
    (hode : ∀ u ∈ U, (u + b) * deriv f u - μ * (f u - u₀) = 0) :
    ∃ Aneg : ℝ, ∀ u ∈ U, u + b < 0 → f u = Aneg * (-(u + b)) ^ μ + u₀ := by
  let Uneg := U ∩ Set.Iio (-b)
  by_cases hne : Uneg.Nonempty
  · obtain ⟨un, hun⟩ := hne
    let hn : ℝ → ℝ := fun u ↦ (f u - u₀) * (-(u + b)) ^ (-μ)
    have hdhn : ∀ x ∈ Uneg, deriv hn x = 0 := fun x hx ↦ by
      have hxneg : x + b < 0 := by
        simp only [Uneg, Set.mem_inter_iff, Set.mem_Iio] at hx; linarith
      have hnpos : 0 < -(x + b) := by linarith
      have hpow : HasDerivAt (fun t : ℝ ↦ (-(t + b)) ^ (-μ))
          ((-μ) * (-(x + b)) ^ (-μ - 1) * (-1)) x := by
        simpa [mul_comm, mul_assoc] using
          (((hasDerivAt_id x).add_const b).fun_neg).rpow_const (p := -μ)
            (Or.inl (ne_of_gt hnpos))
      have hda := ((hf x hx.1).hasDerivAt.sub_const u₀).fun_mul hpow
      have hadd : (-(x + b)) ^ (-μ) = (-(x + b)) * (-(x + b)) ^ (-μ - 1) := by
        have ha := Real.rpow_add hnpos 1 (-μ - 1)
        rw [show (1 : ℝ) + (-μ - 1) = -μ by ring, Real.rpow_one] at ha; exact ha
      rw [hda.deriv]
      calc
        deriv f x * (-(x + b)) ^ (-μ) + (f x - u₀) * (-μ * (-(x + b)) ^ (-μ - 1) * -1) =
            (-((x + b) * deriv f x - μ * (f x - u₀))) * (-(x + b)) ^ (-μ - 1) := by
          rw [hadd]; ring
        _ = 0 := by rw [hode x hx.1]; ring
    have hdiff : DifferentiableOn ℝ hn Uneg := fun x hx ↦ by
      have hxneg : x + b < 0 := by
        simp only [Uneg, Set.mem_inter_iff, Set.mem_Iio] at hx; linarith
      have hnpos : 0 < -(x + b) := by linarith
      exact (((hf x hx.1).fun_sub (differentiableAt_const u₀)).fun_mul
        ((Real.differentiableAt_rpow_const_of_ne (-μ) (ne_of_gt hnpos)).comp x
          (differentiableAt_id.fun_add (differentiableAt_const b)).fun_neg)).differentiableWithinAt
    refine ⟨hn un, fun u hu hneg ↦ ?_⟩
    have hpos : 0 < -(u + b) := by linarith
    have heq := (hUo.inter isOpen_Iio).is_const_of_deriv_eq_zero
      (hUc.ordConnected.inter Set.ordConnected_Iio).isPreconnected hdiff hdhn
      ⟨hu, by simpa using by linarith⟩ hun
    have hr : (-(u + b)) ^ (-μ) * (-(u + b)) ^ μ = 1 := by rw [← Real.rpow_add hpos]; simp
    calc
      f u = ((f u - u₀) * (-(u + b)) ^ (-μ)) * (-(u + b)) ^ μ + u₀ := by
            rw [mul_assoc, hr, mul_one, sub_add_cancel]
      _ = hn un * (-(u + b)) ^ μ + u₀ := by rw [← heq]
  · exact ⟨0, fun u hu hneg ↦ absurd ⟨u, hu, by simp only [Set.mem_Iio]; linarith⟩ hne⟩

private lemma linear_branch_glue_at_node {U : Set ℝ} (hUo : IsOpen U) {f : ℝ → ℝ}
    {Apos Aneg u₀ b : ℝ} (hmem : -b ∈ U) (hf : DifferentiableAt ℝ f (-b))
    (hpos : ∀ u ∈ U, 0 < u + b → f u = Apos * (u + b) + u₀)
    (hneg : ∀ u ∈ U, u + b < 0 → f u = Aneg * (-(u + b)) + u₀)
    (hzero : f (-b) = u₀) : Aneg = -Apos := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo (-b) hmem
  have htend := hf.hasDerivAt.tendsto_slope_zero
  have hslopeR : Filter.Tendsto (fun n : ℕ ↦ ((ε / (n + 2))⁻¹ *
      (f (-b + ε / (n + 2)) - f (-b)))) Filter.atTop (nhds (deriv f (-b))) := by
    refine htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · simpa using (tendsto_const_nhds (x := ε)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Filter.Eventually.of_forall fun _ ↦ div_ne_zero (ne_of_gt hε) (by positivity)
  have hconstR : Filter.Tendsto (fun n : ℕ ↦ ((ε / (n + 2))⁻¹ *
      (f (-b + ε / (n + 2)) - f (-b)))) Filter.atTop (nhds Apos) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ by
      have hn0 : (0 : ℝ) < ε / (n + 2) := div_pos hε (by positivity)
      have hnε : ε / (n + 2) < ε := div_lt_self hε (by norm_cast; omega)
      have hmt : -b + ε / (n + 2) ∈ U := hball (by
        simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hn0]; exact hnε)
      dsimp only
      rw [hpos _ hmt (by linarith), hzero]; field_simp [ne_of_gt hn0]; ring)
  have hslopeL : Filter.Tendsto (fun n : ℕ ↦ ((-(ε / (n + 2)))⁻¹ *
      (f (-b + -(ε / (n + 2))) - f (-b)))) Filter.atTop (nhds (deriv f (-b))) := by
    refine htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · simpa using ((tendsto_const_nhds (x := ε)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg
    · exact Filter.Eventually.of_forall fun _ ↦
        neg_ne_zero.mpr (div_ne_zero (ne_of_gt hε) (by positivity))
  have hconstL : Filter.Tendsto (fun n : ℕ ↦ ((-(ε / (n + 2)))⁻¹ *
      (f (-b + -(ε / (n + 2))) - f (-b)))) Filter.atTop (nhds (-Aneg)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ by
      have hn0 : (0 : ℝ) < ε / (n + 2) := div_pos hε (by positivity)
      have hnε : ε / (n + 2) < ε := div_lt_self hε (by norm_cast; omega)
      have hmt : -b + -(ε / (n + 2)) ∈ U := hball (by
        simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_neg, abs_of_pos hn0]
        exact hnε)
      dsimp only
      rw [hneg _ hmt (by linarith), hzero]; field_simp [ne_of_gt hn0]; ring)
  have hA1 : deriv f (-b) = Apos := tendsto_nhds_unique hslopeR hconstR
  have hA2 : deriv f (-b) = -Aneg := tendsto_nhds_unique hslopeL hconstL
  linarith

/-- Complete Ovsiannikov ODE classification: if `U ⊆ ℝ` is open and connected, `f` is
differentiable on `U` with `∃ u₁ ∈ U, deriv f u₁ ≠ 0`, and there exist `(c₄, c₅, c₆, c₀)` with
`(c₄, c₅, c₆) ≠ (0, 0, 0)` satisfying `(c₄ u + c₆) f'(u) + 2 c₅ f(u) = c₀` on `U`, then `f`
belongs to one of the four Ovsiannikov equivalence classes:
(i) linear, (ii) exponential, (iii) logarithmic, or (iv) power law. -/
theorem ovsiannikov_ode_classification {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) (hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0)
    {c₄ c₅ c₆ c₀ : ℝ} (hnz : c₄ ≠ 0 ∨ c₅ ≠ 0 ∨ c₆ ≠ 0)
    (hode : ∀ u ∈ U, (c₄ * u + c₆) * deriv f u + 2 * c₅ * f u = c₀) :
    (∃ A u₀ : ℝ, A ≠ 0 ∧ ∀ u ∈ U, f u = A * u + u₀) ∨
    (∃ A μ u₀ : ℝ, A ≠ 0 ∧ μ ≠ 0 ∧ ∀ u ∈ U, f u = A * Real.exp (μ * u) + u₀) ∨
    (∃ A u₀ b : ℝ, A ≠ 0 ∧ (∀ u ∈ U, u + b ≠ 0) ∧
      ∀ u ∈ U, f u = A * Real.log |u + b| + u₀) ∨
    (∃ Apos Aneg μ u₀ b : ℝ, μ ≠ 0 ∧ μ ≠ 1 ∧
      ((∃ u ∈ U, 0 < u + b ∧ Apos ≠ 0) ∨ (∃ u ∈ U, u + b < 0 ∧ Aneg ≠ 0)) ∧
      (∀ u ∈ U, 0 < u + b → f u = Apos * (u + b) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b < 0 → f u = Aneg * (-(u + b)) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b = 0 → f u = u₀)) := by
  obtain ⟨u₁, hu₁, hne1⟩ := hnc
  by_cases hc4 : c₄ = 0
  · subst hc4
    by_cases hc5 : c₅ = 0
    · subst hc5
      have hc6 : c₆ ≠ 0 := by rcases hnz with h | h | h <;> simp_all
      left
      let A : ℝ := c₀ / c₆
      have hA : A ≠ 0 := by
        intro h0
        have h1 := hode u₁ hu₁
        have hc0 : c₀ = 0 := by simp [A, div_eq_zero_iff] at h0; exact h0.resolve_right hc6
        simp only [zero_mul, mul_zero, zero_add, add_zero, hc0] at h1
        exact hne1 ((mul_eq_zero.mp h1).resolve_left hc6)
      let g : ℝ → ℝ := fun u ↦ f u - A * u
      have hdg : ∀ u ∈ U, deriv g u = 0 := fun u hu ↦ by
        have hda : HasDerivAt g (deriv f u - A) u := by
          simpa using (hf u hu).hasDerivAt.fun_sub ((hasDerivAt_id u).const_mul A)
        have h1 := hode u hu
        simp only [zero_mul, mul_zero, zero_add, add_zero] at h1
        have hd : deriv f u = A := by simp only [A]; field_simp [hc6]; linarith
        rw [hda.deriv, hd, sub_self]
      refine ⟨A, g u₁, hA, fun u hu ↦ ?_⟩
      have hcon := hUo.is_const_of_deriv_eq_zero hUc
        (fun x hx ↦ ((hf x hx).fun_sub (differentiableAt_id.const_mul A)).differentiableWithinAt)
        hdg hu hu₁
      dsimp only [g] at hcon ⊢; linarith
    · have hc6 : c₆ ≠ 0 := by
        intro h0; subst h0
        refine (const_ode_false hUo ⟨u₁, hu₁, hne1⟩ ⟨c₀ / (2 * c₅), fun u hu ↦ ?_⟩).elim
        have h1 := hode u hu; simp only [zero_mul, add_zero] at h1
        field_simp [hc5]; linarith
      right; left
      let μ : ℝ := -(2 * c₅ / c₆)
      let u₀ : ℝ := c₀ / (2 * c₅)
      have hμ : μ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hc5) hc6)
      let h : ℝ → ℝ := fun u ↦ (f u - u₀) * Real.exp (-μ * u)
      have hdh : ∀ u ∈ U, deriv h u = 0 := fun u hu ↦ by
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-μ * x)) (-μ * Real.exp (-μ * u)) u := by
          simpa [mul_comm (-μ)] using ((hasDerivAt_id u).const_mul (-μ)).exp
        have hda := ((hf u hu).hasDerivAt.sub_const u₀).fun_mul hexp
        have h1 := hode u hu; simp only [zero_mul, zero_add] at h1
        have hrel : deriv f u + (-μ) * (f u - u₀) = 0 := by
          simp only [μ, u₀]; field_simp [hc5, hc6]; linarith
        rw [hda.deriv]
        calc
          deriv f u * Real.exp (-μ * u) + (f u - u₀) * (-μ * Real.exp (-μ * u)) =
              (deriv f u + (-μ) * (f u - u₀)) * Real.exp (-μ * u) := by ring
          _ = 0 := by rw [hrel, zero_mul]
      have hcon : ∀ u ∈ U, f u = h u₁ * Real.exp (μ * u) + u₀ := fun u hu ↦ by
        have heq := hUo.is_const_of_deriv_eq_zero hUc
          (fun x hx ↦ (((hf x hx).fun_sub (differentiableAt_const u₀)).fun_mul
            ((differentiableAt_id.const_mul (-μ)).exp)).differentiableWithinAt)
          hdh hu hu₁
        have he1 : Real.exp (-μ * u) * Real.exp (μ * u) = 1 := by rw [← Real.exp_add]; simp
        calc
          f u = ((f u - u₀) * Real.exp (-μ * u)) * Real.exp (μ * u) + u₀ := by
                rw [mul_assoc, he1, mul_one, sub_add_cancel]
          _ = h u₁ * Real.exp (μ * u) + u₀ := by dsimp only [h] at heq ⊢; rw [heq]
      have hA : h u₁ ≠ 0 := by
        intro hA0
        exact const_ode_false hUo ⟨u₁, hu₁, hne1⟩ ⟨u₀, fun u hu ↦ by simpa [hA0] using hcon u hu⟩
      exact ⟨h u₁, μ, u₀, hA, hμ, hcon⟩
  · let b : ℝ := c₆ / c₄
    have hlin_b : ∀ u : ℝ, c₄ * u + c₆ = c₄ * (u + b) := fun u ↦ by
      simp only [b]; field_simp [hc4]
    by_cases hc5 : c₅ = 0
    · subst hc5
      right; right; left
      have hnb : -b ∉ U := by
        intro hmem
        have hc0 : c₀ = 0 := by
          have h1 := hode (-b) hmem; rw [hlin_b] at h1; simpa using h1.symm
        have hd : ∀ u ∈ U, u ≠ -b → deriv f u = 0 := fun u hu hne ↦ by
          have h1 := hode u hu; rw [hlin_b, hc0] at h1
          have hmul : c₄ * (u + b) ≠ 0 := mul_ne_zero hc4 (fun h ↦ hne (by linarith))
          exact (mul_eq_zero.mp (by linarith : (c₄ * (u + b)) * deriv f u = 0)).resolve_left hmul
        exact const_ode_false hUo ⟨u₁, hu₁, hne1⟩
          (eq_of_deriv_eq_zero_avoiding_point hUo hUc hf hd)
      have hne_b : ∀ u ∈ U, u + b ≠ 0 := fun u hu h0 ↦
        hnb (by convert hu using 1; linarith)
      let A : ℝ := c₀ / c₄
      let g : ℝ → ℝ := fun u ↦ f u - A * Real.log |u + b|
      have hdg : ∀ u ∈ U, deriv g u = 0 := fun u hu ↦ by
        have hux : u + b ≠ 0 := hne_b u hu
        have hlog : HasDerivAt (fun x : ℝ ↦ Real.log |x + b|) (u + b)⁻¹ u := by
          have heq : (fun x : ℝ ↦ Real.log |x + b|) = fun x ↦ Real.log (x + b) := by
            funext x; exact Real.log_abs (x + b)
          rw [heq]
          simpa [Function.comp_def] using
            (Real.hasDerivAt_log hux).comp u ((hasDerivAt_id u).fun_add (hasDerivAt_const u b))
        have hda := (hf u hu).hasDerivAt.fun_sub (hlog.const_mul A)
        have h1 := hode u hu; rw [hlin_b] at h1
        have hdx : deriv f u = A * (u + b)⁻¹ := by simp only [A]; field_simp [hc4, hux]; linarith
        rw [hda.deriv, hdx, sub_self]
      have hdiffg : ∀ u ∈ U, DifferentiableAt ℝ g u := fun u hu ↦ by
        have hux : u + b ≠ 0 := hne_b u hu
        refine (hf u hu).fun_sub (((Real.differentiableAt_log hux).comp u
          (differentiableAt_id.fun_add (differentiableAt_const b))).congr_of_eventuallyEq ?_
            |>.const_mul A)
        exact Filter.Eventually.of_forall fun x ↦ Real.log_abs (x + b)
      have hcon : ∀ u ∈ U, f u = A * Real.log |u + b| + g u₁ := fun u hu ↦ by
        have heq := hUo.is_const_of_deriv_eq_zero hUc
          (fun x hx ↦ (hdiffg x hx).differentiableWithinAt) hdg hu hu₁
        dsimp only [g] at heq ⊢; linarith
      have hA : A ≠ 0 := by
        intro hA0
        exact const_ode_false hUo ⟨u₁, hu₁, hne1⟩ ⟨g u₁, fun u hu ↦ by simpa [hA0] using hcon u hu⟩
      exact ⟨A, g u₁, b, hA, hne_b, hcon⟩
    · let μ : ℝ := -(2 * c₅ / c₄)
      let u₀ : ℝ := c₀ / (2 * c₅)
      have hμ : μ ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hc5) hc4)
      have hode_norm : ∀ u ∈ U, (u + b) * deriv f u - μ * (f u - u₀) = 0 := fun u hu ↦ by
        have h1 := hode u hu; rw [hlin_b] at h1
        simp only [μ, u₀]; field_simp [hc4, hc5]; linarith
      obtain ⟨Apos, hpos⟩ := pow_ode_const_pos hUo hUc hf hode_norm
      obtain ⟨Aneg, hneg⟩ := pow_ode_const_neg hUo hUc hf hode_norm
      have hzero : ∀ u ∈ U, u + b = 0 → f u = u₀ := fun u hu h0 ↦ by
        have hn' := hode_norm u hu
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hn'
        linarith [(mul_eq_zero.mp hn').resolve_left hμ]
      by_cases hμ1 : μ = 1
      · left
        rw [hμ1] at hpos hneg
        simp only [Real.rpow_one] at hpos hneg
        by_cases hmem : -b ∈ U
        · have hAnegs := linear_branch_glue_at_node hUo hmem (hf (-b) hmem) hpos hneg
            (hzero (-b) hmem (by ring))
          have hApos0 : Apos ≠ 0 := by
            intro h0
            refine const_ode_false hUo ⟨u₁, hu₁, hne1⟩ ⟨u₀, fun u hu ↦ ?_⟩
            rcases lt_trichotomy (u + b) 0 with hlt | heq0 | hgt
            · simp [hneg u hu hlt, hAnegs, h0]
            · exact hzero u hu heq0
            · simp [hpos u hu hgt, h0]
          refine ⟨Apos, Apos * b + u₀, hApos0, fun u hu ↦ ?_⟩
          rcases lt_trichotomy (u + b) 0 with hlt | heq0 | hgt
          · rw [hneg u hu hlt, hAnegs]; ring
          · rw [hzero u hu heq0]; linear_combination -Apos * heq0
          · rw [hpos u hu hgt]; ring
        · have hord : (∀ u ∈ U, 0 < u + b) ∨ (∀ u ∈ U, u + b < 0) := by
            rcases lt_trichotomy (u₁ + b) 0 with h1 | h1 | h1
            · right; intro u hu; by_contra hge; push Not at hge
              exact hmem (hUc.ordConnected.out hu₁ hu ⟨by linarith, by linarith⟩)
            · exact absurd (by convert hu₁ using 1; linarith) hmem
            · left; intro u hu; by_contra hle; push Not at hle
              exact hmem (hUc.ordConnected.out hu hu₁ ⟨by linarith, by linarith⟩)
          rcases hord with hall | hall
          · have hApos0 : Apos ≠ 0 := fun h0 ↦ const_ode_false hUo ⟨u₁, hu₁, hne1⟩
              ⟨u₀, fun u hu ↦ by simpa [h0] using hpos u hu (hall u hu)⟩
            exact ⟨Apos, Apos * b + u₀, hApos0, fun u hu ↦ by rw [hpos u hu (hall u hu)]; ring⟩
          · have hAneg0 : -Aneg ≠ 0 := fun h0 ↦ const_ode_false hUo ⟨u₁, hu₁, hne1⟩
              ⟨u₀, fun u hu ↦ by
                have hA0 : Aneg = 0 := by linarith
                simpa [hA0] using hneg u hu (hall u hu)⟩
            exact ⟨-Aneg, (-Aneg) * b + u₀, hAneg0,
              fun u hu ↦ by rw [hneg u hu (hall u hu)]; ring⟩
      · right; right; right
        have hnz_branch : (∃ u ∈ U, 0 < u + b ∧ Apos ≠ 0) ∨
            (∃ u ∈ U, u + b < 0 ∧ Aneg ≠ 0) := by
          by_contra hnone; push Not at hnone
          refine const_ode_false hUo ⟨u₁, hu₁, hne1⟩ ⟨u₀, fun u hu ↦ ?_⟩
          rcases lt_trichotomy (u + b) 0 with hlt | heq0 | hgt
          · simp [hneg u hu hlt, hnone.2 u hu hlt]
          · exact hzero u hu heq0
          · simp [hpos u hu hgt, hnone.1 u hu hgt]
        exact ⟨Apos, Aneg, μ, u₀, b, hμ, hμ1, hnz_branch, hpos, hneg, hzero⟩

/-- Complete Ovsiannikov classification theorem (Proposition 1 converse): if `U ⊆ ℝ` is open and
connected, `f` is differentiable on `U` with `∃ u₁ ∈ U, deriv f u₁ ≠ 0`, and `f` admits a smooth
Lie point symmetry on `fieldDom U` not agreeing on `fieldDom U` with any `ℝ`-linear combination
of `symX1, symX2, symX3`, then `f` belongs to one of the four Ovsiannikov equivalence classes. -/
theorem ovsiannikov_classification {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) (hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0)
    {X : ScalarPdeVectorField 3} (hX : X.IsSmooth)
    (hsym : IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde f))
    (hnot : ¬ ∃ c₁ c₂ c₃ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ U,
      X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).xi w u ∧
      X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).eta w u) :
    (∃ A u₀ : ℝ, A ≠ 0 ∧ ∀ u ∈ U, f u = A * u + u₀) ∨
    (∃ A μ u₀ : ℝ, A ≠ 0 ∧ μ ≠ 0 ∧ ∀ u ∈ U, f u = A * Real.exp (μ * u) + u₀) ∨
    (∃ A u₀ b : ℝ, A ≠ 0 ∧ (∀ u ∈ U, u + b ≠ 0) ∧
      ∀ u ∈ U, f u = A * Real.log |u + b| + u₀) ∨
    (∃ Apos Aneg μ u₀ b : ℝ, μ ≠ 0 ∧ μ ≠ 1 ∧
      ((∃ u ∈ U, 0 < u + b ∧ Apos ≠ 0) ∨ (∃ u ∈ U, u + b < 0 ∧ Aneg ≠ 0)) ∧
      (∀ u ∈ U, 0 < u + b → f u = Apos * (u + b) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b < 0 → f u = Aneg * (-(u + b)) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b = 0 → f u = u₀)) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXY, hode⟩ :=
    eq_affineGen_of_isScalarPde3SymmetryOn_nonconst hUo hUc hf hnc hX hsym
  have hnz : c₄ ≠ 0 ∨ c₅ ≠ 0 ∨ c₆ ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨hc4, hc5, hc6⟩ := h0
    obtain ⟨u₁, hu₁, _⟩ := hnc
    have hc0 : c₀ = 0 := by have h := hode u₁ hu₁; simpa [hc4, hc5, hc6] using h.symm
    refine hnot ⟨c₁, c₂, c₃, fun w u hu ↦ ?_⟩
    have hcomb : affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆ =
        c₁ • symX1 + c₂ • symX2 + c₃ • symX3 := by
      ext w' u' i
      · fin_cases i <;> simp [symX1_def, symX2_def, symX3_def, hc4, hc5, hc6, hc0]
      · simp [symX1_def, symX2_def, symX3_def, hc4, hc6]
    simpa [hcomb] using hXY w u hu
  exact ovsiannikov_ode_classification hUo hUc hf hnc hnz hode

/-- Bidirectional Ovsiannikov classification theorem: a non-constant differentiable function `f`
on an open connected interval `U ⊆ ℝ` admits a smooth symmetry of `genQzkPde f` on `fieldDom U`
outside `span{symX1, symX2, symX3}` if and only if `f` lies in one of the four Ovsiannikov
equivalence classes. -/
theorem ovsiannikov_classification_iff {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f : ℝ → ℝ} (hf : ∀ u ∈ U, DifferentiableAt ℝ f u) (hnc : ∃ u₁ ∈ U, deriv f u₁ ≠ 0) :
    (∃ X : ScalarPdeVectorField 3, X.IsSmooth ∧
      IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde f) ∧
      ¬ ∃ c₁ c₂ c₃ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ U,
        X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).xi w u ∧
        X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3).eta w u) ↔
    ((∃ A u₀ : ℝ, A ≠ 0 ∧ ∀ u ∈ U, f u = A * u + u₀) ∨
    (∃ A μ u₀ : ℝ, A ≠ 0 ∧ μ ≠ 0 ∧ ∀ u ∈ U, f u = A * Real.exp (μ * u) + u₀) ∨
    (∃ A u₀ b : ℝ, A ≠ 0 ∧ (∀ u ∈ U, u + b ≠ 0) ∧
      ∀ u ∈ U, f u = A * Real.log |u + b| + u₀) ∨
    (∃ Apos Aneg μ u₀ b : ℝ, μ ≠ 0 ∧ μ ≠ 1 ∧
      ((∃ u ∈ U, 0 < u + b ∧ Apos ≠ 0) ∨ (∃ u ∈ U, u + b < 0 ∧ Aneg ≠ 0)) ∧
      (∀ u ∈ U, 0 < u + b → f u = Apos * (u + b) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b < 0 → f u = Aneg * (-(u + b)) ^ μ + u₀) ∧
      (∀ u ∈ U, u + b = 0 → f u = u₀))) := by
  obtain ⟨u₁, hu₁, hne1⟩ := hnc
  constructor
  · rintro ⟨X, hX, hsym, hnot⟩
    exact ovsiannikov_classification hUo hUc hf ⟨u₁, hu₁, hne1⟩ hX hsym hnot
  · rintro (⟨A, u₀, _, hlin⟩ | ⟨A, μ, u₀, _, hμ, hexp⟩ | ⟨A, u₀, b, _, hnb, hlog⟩ |
      ⟨Apos, Aneg, μ, u₀, b, hμ, -, -, hpos, hneg, hzero⟩)
    · let X := affineGen 0 0 0 0 0 A 0 0 1
      refine ⟨X, isSmooth_affineGen _ _ _ _ _ _ _ _ _, ?_, ?_⟩
      · have heq : X = affineGen (3 * 0) 0 0 0 0 A 0 0 1 := by simp [X]
        rw [heq]
        refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 0 0 1 A hf fun u hu ↦ ?_
        have hda : HasDerivAt (fun x : ℝ ↦ A * x + u₀) A u := by
          simpa using ((hasDerivAt_id u).const_mul A).fun_add (hasDerivAt_const u u₀)
        have hev : f =ᶠ[nhds u] fun x ↦ A * x + u₀ :=
          Filter.eventuallyEq_of_mem (hUo.mem_nhds hu) hlin
        rw [hev.deriv_eq, hda.deriv]; ring
      · rintro ⟨c₁, c₂, c₃, hXY⟩
        have he := (hXY 0 u₁ hu₁).2
        simp [X, symX1_def, symX2_def, symX3_def] at he
    · refine ⟨symX4D μ u₀, isSmooth_symX4D μ u₀, ?_, ?_⟩
      · rw [symX4D_def]
        have heq : affineGen 3 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) =
            affineGen (3 * 1) 0 1 0 1 (2 * u₀) 0 0 (-2 / μ) := by norm_num
        rw [heq]
        refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 0 1 (-2 / μ) (2 * u₀) hf fun u hu ↦ ?_
        have hda : HasDerivAt (fun x : ℝ ↦ A * Real.exp (μ * x) + u₀)
            (A * (μ * Real.exp (μ * u))) u := by
          simpa [mul_comm μ] using
            ((((hasDerivAt_id u).const_mul μ).exp).const_mul A).fun_add (hasDerivAt_const u u₀)
        have hev : f =ᶠ[nhds u] fun x ↦ A * Real.exp (μ * x) + u₀ :=
          Filter.eventuallyEq_of_mem (hUo.mem_nhds hu) hexp
        rw [hev.deriv_eq, hda.deriv, hexp u hu]; field_simp [hμ]; ring
      · rintro ⟨c₁, c₂, c₃, hXY⟩
        have hx0 := congrFun (hXY (mkCoord 0 0 0) u₁ hu₁).1 0
        have hx1 := congrFun (hXY (mkCoord 1 0 0) u₁ hu₁).1 0
        simp [symX1_def, symX2_def, symX3_def, symX4D_def] at hx0 hx1; linarith
    · let X := affineGen 0 0 0 0 0 A 0 1 b
      refine ⟨X, isSmooth_affineGen _ _ _ _ _ _ _ _ _, ?_, ?_⟩
      · have heq : X = affineGen (3 * 0) 0 0 0 0 A 0 1 b := by simp [X]
        rw [heq]
        refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 1 0 b A hf fun u hu ↦ ?_
        have hux : u + b ≠ 0 := hnb u hu
        have hda : HasDerivAt (fun x : ℝ ↦ A * Real.log |x + b| + u₀) (A * (u + b)⁻¹) u := by
          have he : (fun x : ℝ ↦ A * Real.log |x + b| + u₀) =
              fun x ↦ A * Real.log (x + b) + u₀ := by funext x; rw [Real.log_abs]
          rw [he]
          simpa [Function.comp_def] using (((Real.hasDerivAt_log hux).comp u
            ((hasDerivAt_id u).fun_add (hasDerivAt_const u b))).const_mul A).fun_add
            (hasDerivAt_const u u₀)
        have hev : f =ᶠ[nhds u] fun x ↦ A * Real.log |x + b| + u₀ :=
          Filter.eventuallyEq_of_mem (hUo.mem_nhds hu) hlog
        rw [hev.deriv_eq, hda.deriv]; field_simp [hux]; ring
      · rintro ⟨c₁, c₂, c₃, hXY⟩
        have he := (hXY 0 u₁ hu₁).2
        suffices u₁ + b = 0 from hnb u₁ hu₁ this
        simpa [X, symX1_def, symX2_def, symX3_def] using he
    · let X := affineGen 3 0 1 0 1 (2 * u₀) 0 (-2 / μ) (-2 * b / μ)
      refine ⟨X, isSmooth_affineGen _ _ _ _ _ _ _ _ _, ?_, ?_⟩
      · have heq : X = affineGen (3 * 1) 0 1 0 1 (2 * u₀) 0 (-2 / μ) (-2 * b / μ) := by
          simp [X]
        rw [heq]
        refine isScalarPde3SymmetryOn_ovsiannikovGen 0 0 0 (-2 / μ) 1 (-2 * b / μ) (2 * u₀) hf
          fun u hu ↦ ?_
        rcases lt_trichotomy (u + b) 0 with hlt | heq0 | hgt
        · have hnpos : 0 < -(u + b) := by linarith
          have hda : HasDerivAt (fun x : ℝ ↦ Aneg * (-(x + b)) ^ μ + u₀)
              (Aneg * (μ * (-(u + b)) ^ (μ - 1) * (-1))) u := by
            have hp := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl (ne_of_gt hnpos))).comp
              u ((hasDerivAt_id u).fun_add (hasDerivAt_const u b)).fun_neg
            simpa [Function.comp_def, mul_assoc] using
              (hp.const_mul Aneg).fun_add (hasDerivAt_const u u₀)
          have hev : f =ᶠ[nhds u] fun x ↦ Aneg * (-(x + b)) ^ μ + u₀ :=
            Filter.eventuallyEq_of_mem ((hUo.inter (isOpen_Iio (a := -b))).mem_nhds
              ⟨hu, Set.mem_Iio.mpr (by linarith)⟩)
              fun x hx ↦ hneg x hx.1 (by linarith [Set.mem_Iio.mp hx.2])
          have hur : -(u + b) * (-(u + b)) ^ (μ - 1) = (-(u + b)) ^ μ := by
            have ha := Real.rpow_add hnpos 1 (μ - 1)
            simpa [Real.rpow_one, add_sub_cancel] using ha.symm
          rw [hev.deriv_eq, hda.deriv, hneg u hu hlt,
            show (-2 / μ) * u + -2 * b / μ = (-2 / μ) * (u + b) by ring]
          calc
            (-2 / μ) * (u + b) * (Aneg * (μ * (-(u + b)) ^ (μ - 1) * -1)) +
                2 * 1 * (Aneg * (-(u + b)) ^ μ + u₀) =
                (-2 / μ * μ) * Aneg * (-(u + b) * (-(u + b)) ^ (μ - 1)) +
                  2 * Aneg * (-(u + b)) ^ μ + 2 * u₀ := by ring
            _ = -2 * Aneg * (-(u + b)) ^ μ + 2 * Aneg * (-(u + b)) ^ μ + 2 * u₀ := by
                  rw [div_mul_cancel₀ _ hμ, hur]
            _ = 2 * u₀ := by ring
        · have hub : u = -b := by linarith
          rw [hzero u hu heq0, show (-2 / μ) * u + (-2 * b / μ) = 0 by rw [hub]; ring,
            zero_mul, zero_add]
          ring
        · have hda : HasDerivAt (fun x : ℝ ↦ Apos * (x + b) ^ μ + u₀)
              (Apos * (μ * (u + b) ^ (μ - 1))) u := by
            have hp := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl (ne_of_gt hgt))).comp
              u ((hasDerivAt_id u).fun_add (hasDerivAt_const u b))
            simpa [Function.comp_def, mul_assoc] using
              (hp.const_mul Apos).fun_add (hasDerivAt_const u u₀)
          have hev : f =ᶠ[nhds u] fun x ↦ Apos * (x + b) ^ μ + u₀ :=
            Filter.eventuallyEq_of_mem ((hUo.inter (isOpen_Ioi (a := -b))).mem_nhds
              ⟨hu, Set.mem_Ioi.mpr (by linarith)⟩)
              fun x hx ↦ hpos x hx.1 (by linarith [Set.mem_Ioi.mp hx.2])
          have hur : (u + b) * (u + b) ^ (μ - 1) = (u + b) ^ μ := by
            have ha := Real.rpow_add hgt 1 (μ - 1)
            simpa [Real.rpow_one, add_sub_cancel] using ha.symm
          rw [hev.deriv_eq, hda.deriv, hpos u hu hgt,
            show (-2 / μ) * u + -2 * b / μ = (-2 / μ) * (u + b) by ring]
          calc
            (-2 / μ) * (u + b) * (Apos * (μ * (u + b) ^ (μ - 1))) +
                2 * 1 * (Apos * (u + b) ^ μ + u₀) =
                (-2 / μ * μ) * Apos * ((u + b) * (u + b) ^ (μ - 1)) +
                  2 * Apos * (u + b) ^ μ + 2 * u₀ := by ring
            _ = -2 * Apos * (u + b) ^ μ + 2 * Apos * (u + b) ^ μ + 2 * u₀ := by
                  rw [div_mul_cancel₀ _ hμ, hur]
            _ = 2 * u₀ := by ring
      · rintro ⟨c₁, c₂, c₃, hXY⟩
        have hx0 := congrFun (hXY (mkCoord 0 0 0) u₁ hu₁).1 0
        have hx1 := congrFun (hXY (mkCoord 1 0 0) u₁ hu₁).1 0
        simp [X, symX1_def, symX2_def, symX3_def] at hx0 hx1; linarith

/-- Unified Proposition 1 group classification theorem (`main.tex` lines 417–430): combines the
universal `3A₁` algebra for arbitrary `f`, exact generic `3A₁` cubic witness, complete symmetry
iff classifications for Case A (`u₀`), standard qZK (`u`), Case B (`u^μ + u₀`), Case C
(`u + κ u² + u₀`), Case D (`e^{μ u} + u₀`), and Case E (`ln u + u₀`), and Errata #2 refutation of
`symX4BPrinted`. -/
theorem proposition1_group_classification :
    (∀ f : ℝ → ℝ, ∀ S : Set ((Fin 3 → ℝ) × ℝ), ∀ c₁ c₂ c₃ : ℝ,
      IsScalarPde3SymmetryOn S (c₁ • symX1 + c₂ • symX2 + c₃ • symX3) (genQzkPde f)) ∧
    (∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u : ℝ ↦ u ^ 3 + u)) ↔
        ∃ c₁ c₂ c₃ : ℝ, X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3)) ∧
    (∀ u₀ : ℝ, ∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun _ ↦ u₀)) ↔
        ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∃ b : (Fin 3 → ℝ) → ℝ,
          ContDiff ℝ ∞ b ∧ IsClassicalGenQzkSolOn (fun _ ↦ u₀) Set.univ b ∧
            X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 +
              c₄ • symX4A + c₅ • symX5A u₀ + symXbA b)) ∧
    (∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn Set.univ X qzkPde ↔
        ∃ c₁ c₂ c₃ c₄ c₅ : ℝ,
          X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5)) ∧
    (∀ μ u₀ : ℝ, μ ≠ 0 → μ ≠ 1 → ∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) X (genQzkPde (fun u ↦ u ^ μ + u₀)) ↔
        ∃ c₁ c₂ c₃ c₄ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
          X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4B μ u₀).xi w u ∧
          X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4B μ u₀).eta w u)) ∧
    (∀ μ u₀ : ℝ, μ ≠ 0 →
      ¬ IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) (symX4BPrinted μ u₀)
        (genQzkPde (fun u ↦ u ^ μ + u₀))) ∧
    (∀ κ u₀ : ℝ, κ ≠ 0 → ∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u ↦ u + κ * u ^ 2 + u₀)) ↔
        ∃ c₁ c₂ c₃ c₄ : ℝ,
          X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4C κ u₀)) ∧
    (∀ μ u₀ : ℝ, μ ≠ 0 → ∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn Set.univ X (genQzkPde (fun u ↦ Real.exp (μ * u) + u₀)) ↔
        ∃ c₁ c₂ c₃ c₄ : ℝ,
          X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4D μ u₀)) ∧
    (∀ u₀ : ℝ, ∀ X : ScalarPdeVectorField 3, X.IsSmooth →
      (IsScalarPde3SymmetryOn (fieldDom (Set.Ioi 0)) X (genQzkPde (fun u ↦ Real.log u + u₀)) ↔
        ∃ c₁ c₂ c₃ c₄ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
          X.xi w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4E).xi w u ∧
          X.eta w u = (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4E).eta w u)) :=
  ⟨fun f S c₁ c₂ c₃ ↦ isScalarPde3SymmetryOn_transSpan_genQzkPde f S c₁ c₂ c₃,
   fun _ hX ↦ isScalarPde3SymmetryOn_generic_cubic_iff hX,
   fun u₀ _ hX ↦ isScalarPde3SymmetryOn_caseA_iff u₀ hX,
   fun _ hX ↦ isScalarPde3SymmetryOn_genQzkPde_id_iff hX,
   fun _ u₀ hμ0 hμ1 _ hX ↦ isScalarPde3SymmetryOn_caseB_iff hμ0 hμ1 u₀ hX,
   fun _ u₀ hμ ↦ not_isScalarPde3SymmetryOn_symX4BPrinted hμ u₀,
   fun _ u₀ hκ _ hX ↦ isScalarPde3SymmetryOn_caseC_iff hκ u₀ hX,
   fun _ u₀ hμ _ hX ↦ isScalarPde3SymmetryOn_caseD_iff hμ u₀ hX,
   fun u₀ _ hX ↦ isScalarPde3SymmetryOn_caseE_iff u₀ hX⟩

end Papers.arxiv_2107_01647
