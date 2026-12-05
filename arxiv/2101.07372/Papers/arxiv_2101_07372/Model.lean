module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik A Dawi, Jose J Munoz, "Stability
   bounds of a delay visco-elastic rheological model with substrate friction", arXiv:2101.07372
   (v1), https://arxiv.org/abs/2101.07372. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delay Visco-Elastic Rheological Model with Substrate Friction

This module formalizes the one-dimensional delay visco-elastic rheological model with substrate
viscous friction introduced in Sections 2 and 3 of Dawi and Muñoz (`arXiv:2101.07372v1`).

## Main declarations

- `Papers.arxiv_2101_07372.linearStrain` and `Papers.arxiv_2101_07372.nonlinearStrain`:
  dimensional and non-dimensional strain measures.
- `Papers.arxiv_2101_07372.IsForcedLinearDelaySol` and
  `Papers.arxiv_2101_07372.IsLinearDelaySol`: coupled linear delay differential equation system
  for apparent length `l(t)` and rest-length `L(t)`.
- `Papers.arxiv_2101_07372.stateMatrixA`, `Papers.arxiv_2101_07372.stateMatrixB`,
  `Papers.arxiv_2101_07372.forcingVec`, `Papers.arxiv_2101_07372.printedForcingVec`, and
  `Papers.arxiv_2101_07372.IsMatrixDelaySol`: first-order two-dimensional matrix-vector DDE
  formulation, equivalence theorem `isLinearDelaySol_iff_isMatrixDelaySol`, and erratum disproofs
  `printedForcingVec_steady_state` and `printedForcingVec_not_equiv_linearDelaySol`.
- `Papers.arxiv_2101_07372.steady_state_unique`,
  `Papers.arxiv_2101_07372.steady_state_isForcedLinearDelaySol`, and
  `Papers.arxiv_2101_07372.isForcedLinearDelaySol_iff_shifted`: equilibrium characterization,
  non-vacuity, and force-shift reduction to the unloaded system.
- `Papers.arxiv_2101_07372.existsUnique_linearDelaySol`: global existence and uniqueness of the
  initial-value problem with constant history on `[-τ, 0]` via the method of steps.

## Source correspondence

- `MalikMunoz_DDE.tex` Section 2 (``, ``, ``,
  ``).
- `MalikMunoz_DDE.tex` Section 3.1 (``, ``, ``) and
  Section 3.2.3 (``).

## Formalization Notes

- In Eq. (7) (``, `MalikMunoz_DDE.tex:191`), the first component of the forcing
  vector `c` is printed as `+k₁ l₀ / η`; expanding Eq. (5) (``),
  `-η l'(t) = k₁(l(t) - l₀) + k₂(l(t) - L(t))`, in `ℒ'(t) + A ℒ(t) + B ℒ(t - τ) + c = 0` yields
  `c₀ = -k₁ l₀ / η`, which matches the equilibrium `l* = L* = l₀` (formalized in
  `printedForcingVec_steady_state` and `printedForcingVec_not_equiv_linearDelaySol`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2101_07372

open scoped Interval

@[expose] public section

/-- Linear dimensional strain measure `ε(l, l₀) = l - l₀`. -/
def linearStrain (l l₀ : ℝ) : ℝ := l - l₀

theorem linearStrain_def (l l₀ : ℝ) : linearStrain l l₀ = l - l₀ := rfl

@[simp]
theorem linearStrain_apply (l l₀ : ℝ) : linearStrain l l₀ = l - l₀ := rfl

/-- Non-dimensional relative strain measure `ε(l, l₀) = (l - l₀) / l₀`. -/
noncomputable def nonlinearStrain (l l₀ : ℝ) : ℝ := (l - l₀) / l₀

theorem nonlinearStrain_def (l l₀ : ℝ) : nonlinearStrain l l₀ = (l - l₀) / l₀ := rfl

@[simp]
theorem nonlinearStrain_apply (l l₀ : ℝ) : nonlinearStrain l l₀ = (l - l₀) / l₀ := rfl

/-- Purely elastic branch stress `σᵉ = k₁ ε`. -/
def elasticStress (k₁ ε : ℝ) : ℝ := k₁ * ε

theorem elasticStress_def (k₁ ε : ℝ) : elasticStress k₁ ε = k₁ * ε := rfl

@[simp]
theorem elasticStress_apply (k₁ ε : ℝ) : elasticStress k₁ ε = k₁ * ε := rfl

/-- Visco-elastic branch stress `σᵛ = k₂ εᵉ`. -/
def viscoelasticStress (k₂ εe : ℝ) : ℝ := k₂ * εe

theorem viscoelasticStress_def (k₂ εe : ℝ) : viscoelasticStress k₂ εe = k₂ * εe := rfl

@[simp]
theorem viscoelasticStress_apply (k₂ εe : ℝ) : viscoelasticStress k₂ εe = k₂ * εe := rfl

/-- Constant initial history condition `l(t) = l₀` and `L(t) = L₀` on `[-τ, 0]`. -/
def HasConstantHistory (τ l₀ L₀ : ℝ) (l L : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-τ) 0, l t = l₀ ∧ L t = L₀

theorem hasConstantHistory_def (τ l₀ L₀ : ℝ) (l L : ℝ → ℝ) :
    HasConstantHistory τ l₀ L₀ l L = ∀ t ∈ Set.Icc (-τ) 0, l t = l₀ ∧ L t = L₀ :=
  rfl

@[simp]
theorem hasConstantHistory_iff (τ l₀ L₀ : ℝ) (l L : ℝ → ℝ) :
    HasConstantHistory τ l₀ L₀ l L ↔ ∀ t ∈ Set.Icc (-τ) 0, l t = l₀ ∧ L t = L₀ :=
  Iff.rfl

/-- Forced coupled linear delay differential system for apparent length `l(t)` and
rest-length `L(t)` on `t > 0`:
`-η l'(t) + f = k₁ (l(t) - l₀) + k₂ (l(t) - L(t))` and `L'(t) = γ (l(t - τ) - L(t - τ))`. -/
def IsForcedLinearDelaySol (k₁ k₂ η γ τ l₀ f : ℝ) (l L : ℝ → ℝ) : Prop :=
  ∀ t > 0, ∃ lDot LDot : ℝ,
    HasDerivAt l lDot t ∧
    HasDerivAt L LDot t ∧
    -η * lDot + f = k₁ * linearStrain (l t) l₀ + k₂ * linearStrain (l t) (L t) ∧
    LDot = γ * (l (t - τ) - L (t - τ))

theorem isForcedLinearDelaySol_def (k₁ k₂ η γ τ l₀ f : ℝ) (l L : ℝ → ℝ) :
    IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f l L =
      ∀ t > 0, ∃ lDot LDot : ℝ,
        HasDerivAt l lDot t ∧
        HasDerivAt L LDot t ∧
        -η * lDot + f = k₁ * linearStrain (l t) l₀ + k₂ * linearStrain (l t) (L t) ∧
        LDot = γ * (l (t - τ) - L (t - τ)) :=
  rfl

theorem isForcedLinearDelaySol_iff_hasDerivAt {k₁ k₂ η γ τ l₀ f : ℝ} (hη : η ≠ 0)
    (l L : ℝ → ℝ) :
    IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f l L ↔
      ∀ t > 0,
        HasDerivAt l ((f - k₁ * (l t - l₀) - k₂ * (l t - L t)) / η) t ∧
        HasDerivAt L (γ * (l (t - τ) - L (t - τ))) t := by
  constructor
  · intro h t ht
    obtain ⟨lDot, LDot, hl, hL, hbal, hevol⟩ := h t ht
    have hlDot : lDot = (f - k₁ * (l t - l₀) - k₂ * (l t - L t)) / η := by
      rw [eq_div_iff hη]
      simp only [linearStrain_apply] at hbal
      linarith
    exact ⟨hlDot ▸ hl, hevol ▸ hL⟩
  · intro h t ht
    obtain ⟨hl, hL⟩ := h t ht
    refine ⟨(f - k₁ * (l t - l₀) - k₂ * (l t - L t)) / η, γ * (l (t - τ) - L (t - τ)),
      hl, hL, ?_, rfl⟩
    simp only [linearStrain_apply]
    field_simp [hη]
    ring

/-- Unloaded coupled linear delay differential system (`f = 0`). -/
def IsLinearDelaySol (k₁ k₂ η γ τ l₀ : ℝ) (l L : ℝ → ℝ) : Prop :=
  IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ 0 l L

theorem isLinearDelaySol_def (k₁ k₂ η γ τ l₀ : ℝ) (l L : ℝ → ℝ) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀ l L = IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ 0 l L :=
  rfl

@[simp]
theorem isLinearDelaySol_iff (k₁ k₂ η γ τ l₀ : ℝ) (l L : ℝ → ℝ) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀ l L ↔ IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ 0 l L :=
  Iff.rfl

/-- Instantaneous coefficient matrix `A` in `ℒ'(t) + A ℒ(t) + B ℒ(t - τ) + c = 0`. -/
noncomputable def stateMatrixA (k₁ k₂ η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (k₁ + k₂) / η
    | 0, 1 => -k₂ / η
    | 1, 0 => 0
    | 1, 1 => 0

theorem stateMatrixA_def (k₁ k₂ η : ℝ) :
    stateMatrixA k₁ k₂ η = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (k₁ + k₂) / η
      | 0, 1 => -k₂ / η
      | 1, 0 => 0
      | 1, 1 => 0 :=
  rfl

@[simp]
theorem stateMatrixA_apply (k₁ k₂ η : ℝ) (i j : Fin 2) :
    stateMatrixA k₁ k₂ η i j = match i, j with
      | 0, 0 => (k₁ + k₂) / η
      | 0, 1 => -k₂ / η
      | 1, 0 => 0
      | 1, 1 => 0 :=
  rfl

/-- Delayed coefficient matrix `B` in `ℒ'(t) + A ℒ(t) + B ℒ(t - τ) + c = 0`. -/
def stateMatrixB (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => -γ
    | 1, 1 => γ

theorem stateMatrixB_def (γ : ℝ) :
    stateMatrixB γ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => -γ
      | 1, 1 => γ :=
  rfl

@[simp]
theorem stateMatrixB_apply (γ : ℝ) (i j : Fin 2) :
    stateMatrixB γ i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 0
      | 1, 0 => -γ
      | 1, 1 => γ :=
  rfl

/-- Constant forcing vector `c = (-k₁ l₀ / η, 0)ᵀ` in `ℒ'(t) + A ℒ(t) + B ℒ(t - τ) + c = 0`. -/
noncomputable def forcingVec (k₁ η l₀ : ℝ) : Fin 2 → ℝ := fun i ↦
  match i with
  | 0 => -(k₁ * l₀) / η
  | 1 => 0

theorem forcingVec_def (k₁ η l₀ : ℝ) :
    forcingVec k₁ η l₀ = fun i ↦ match i with | 0 => -(k₁ * l₀) / η | 1 => 0 :=
  rfl

@[simp]
theorem forcingVec_apply (k₁ η l₀ : ℝ) (i : Fin 2) :
    forcingVec k₁ η l₀ i = match i with | 0 => -(k₁ * l₀) / η | 1 => 0 :=
  rfl

/-- Combined state vector `ℒ(t) = (l(t), L(t))ᵀ`. -/
def stateVec (l L : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := fun i ↦
  match i with
  | 0 => l t
  | 1 => L t

theorem stateVec_def (l L : ℝ → ℝ) :
    stateVec l L = fun t i ↦ match i with | 0 => l t | 1 => L t :=
  rfl

@[simp]
theorem stateVec_apply (l L : ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    stateVec l L t i = match i with | 0 => l t | 1 => L t :=
  rfl

/-- First-order vector delay differential equation `ℒ'(t) + A ℒ(t) + B ℒ(t - τ) + c = 0`. -/
def IsMatrixDelaySol (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (τ : ℝ)
    (ℒ : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t > 0, HasDerivAt ℒ (-(A.mulVec (ℒ t) + B.mulVec (ℒ (t - τ)) + c)) t

theorem isMatrixDelaySol_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (τ : ℝ)
    (ℒ : ℝ → Fin 2 → ℝ) :
    IsMatrixDelaySol A B c τ ℒ =
      ∀ t > 0, HasDerivAt ℒ (-(A.mulVec (ℒ t) + B.mulVec (ℒ (t - τ)) + c)) t :=
  rfl

/-- Equivalence between the scalar unloaded DDE system and the matrix-vector DDE system. -/
theorem isLinearDelaySol_iff_isMatrixDelaySol {k₁ k₂ η γ τ l₀ : ℝ} (hη : η ≠ 0)
    (l L : ℝ → ℝ) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀ l L ↔
      IsMatrixDelaySol (stateMatrixA k₁ k₂ η) (stateMatrixB γ) (forcingVec k₁ η l₀) τ
        (stateVec l L) := by
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη, isMatrixDelaySol_def]
  refine forall₂_congr fun t _ ↦ ?_
  have hvec_eq :
      stateVec l L = fun s ↦ Pi.single (0 : Fin 2) (l s) + Pi.single (1 : Fin 2) (L s) := by
    ext s i
    fin_cases i <;> simp [stateVec_apply]
  constructor
  · intro ⟨hl, hL⟩
    rw [hvec_eq]
    have hd0 := (hasDerivAt_single (0 : Fin 2) (l t)).scomp t hl
    have hd1 := (hasDerivAt_single (1 : Fin 2) (L t)).scomp t hL
    convert hd0.add hd1 using 1
    · funext s i
      fin_cases i <;> simp
    · funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp [hη]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
  · intro h
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        t h
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        t h
    refine ⟨?_, ?_⟩
    · convert hp0 using 1
      · ext s; rfl
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        field_simp [hη]
        ring
    · convert hp1 using 1
      · ext s; rfl
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring

/-- Uniqueness of the constant steady-state equilibrium `(l₀ + f / k₁, l₀ + f / k₁)`. -/
theorem steady_state_unique {k₁ k₂ η γ τ l₀ f lStar LStar : ℝ}
    (hk₁ : k₁ ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hsol : IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f (fun _ ↦ lStar) (fun _ ↦ LStar)) :
    lStar = l₀ + f / k₁ ∧ LStar = l₀ + f / k₁ := by
  rw [isForcedLinearDelaySol_iff_hasDerivAt hη] at hsol
  obtain ⟨hl, hL⟩ := hsol 1 zero_lt_one
  have hl0 : (f - k₁ * (lStar - l₀) - k₂ * (lStar - LStar)) / η = 0 :=
    hl.unique (hasDerivAt_const (1 : ℝ) lStar)
  have hL0 : γ * (lStar - LStar) = 0 :=
    hL.unique (hasDerivAt_const (1 : ℝ) LStar)
  have hdiff : lStar = LStar := sub_eq_zero.mp ((mul_eq_zero.mp hL0).resolve_left hγ)
  have hnum : f - k₁ * (lStar - l₀) - k₂ * (lStar - LStar) = 0 :=
    (div_eq_zero_iff.mp hl0).resolve_right hη
  rw [hdiff, sub_self, mul_zero, sub_zero, sub_eq_zero, ← hdiff] at hnum
  have hsub : lStar - l₀ = f / k₁ := (eq_div_iff hk₁).mpr (by linarith)
  have hlStar : lStar = l₀ + f / k₁ := by linarith
  exact ⟨hlStar, hdiff ▸ hlStar⟩

/-- Non-vacuity of the forced equilibrium: the constant state `(l₀ + f / k₁, l₀ + f / k₁)`
satisfies the forced coupled linear delay differential system. -/
theorem steady_state_isForcedLinearDelaySol {k₁ k₂ η γ τ l₀ f : ℝ} (hk₁ : k₁ ≠ 0) :
    IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f (fun _ ↦ l₀ + f / k₁) (fun _ ↦ l₀ + f / k₁) := by
  intro t _
  refine ⟨0, 0, hasDerivAt_const t _, hasDerivAt_const t _, ?_, ?_⟩
  · simp only [linearStrain_apply, mul_zero, zero_add, add_sub_cancel_left, sub_self, add_zero]
    rw [mul_div_cancel₀ f hk₁]
  · simp

/-- Constant forcing vector `(k₁ l₀ / η, 0)ᵀ` corresponding to the sign printed in the matrix
formulation of the unloaded linear delay system. -/
noncomputable def printedForcingVec (k₁ η l₀ : ℝ) : Fin 2 → ℝ := fun i ↦
  match i with
  | 0 => (k₁ * l₀) / η
  | 1 => 0

theorem printedForcingVec_def (k₁ η l₀ : ℝ) :
    printedForcingVec k₁ η l₀ = fun i ↦ match i with | 0 => (k₁ * l₀) / η | 1 => 0 :=
  rfl

@[simp]
theorem printedForcingVec_apply (k₁ η l₀ : ℝ) (i : Fin 2) :
    printedForcingVec k₁ η l₀ i = match i with | 0 => (k₁ * l₀) / η | 1 => 0 :=
  rfl

/-- Under `printedForcingVec`, any constant steady state of the matrix-vector DDE equals
`(-l₀, -l₀)` rather than `(l₀, l₀)`. -/
theorem printedForcingVec_steady_state {k₁ k₂ η γ τ l₀ lStar LStar : ℝ}
    (hk₁ : k₁ ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0)
    (hsol : IsMatrixDelaySol (stateMatrixA k₁ k₂ η) (stateMatrixB γ)
      (printedForcingVec k₁ η l₀) τ (stateVec (fun _ ↦ lStar) (fun _ ↦ LStar))) :
    lStar = -l₀ ∧ LStar = -l₀ := by
  have hvec : printedForcingVec k₁ η l₀ = forcingVec k₁ η (-l₀) := by
    funext i
    fin_cases i <;> simp [printedForcingVec_apply, forcingVec_apply]
  rw [hvec, ← isLinearDelaySol_iff_isMatrixDelaySol hη, isLinearDelaySol_iff] at hsol
  simpa using steady_state_unique hk₁ hη hγ hsol

/-- Disproof of equivalence between the scalar unloaded linear delay system and the matrix-vector
system using `printedForcingVec`: for nonzero `k₁`, `η`, `γ`, `l₀`, the unloaded rest state
`(l₀, l₀)` satisfies `IsLinearDelaySol` yet fails `IsMatrixDelaySol` with `printedForcingVec`. -/
theorem printedForcingVec_not_equiv_linearDelaySol {k₁ k₂ η γ τ l₀ : ℝ}
    (hk₁ : k₁ ≠ 0) (hη : η ≠ 0) (hγ : γ ≠ 0) (hl₀ : l₀ ≠ 0) :
    IsLinearDelaySol k₁ k₂ η γ τ l₀ (fun _ ↦ l₀) (fun _ ↦ l₀) ∧
      ¬ IsMatrixDelaySol (stateMatrixA k₁ k₂ η) (stateMatrixB γ)
          (printedForcingVec k₁ η l₀) τ (stateVec (fun _ ↦ l₀) (fun _ ↦ l₀)) := by
  refine ⟨?_, ?_⟩
  · simpa [isLinearDelaySol_iff] using
      steady_state_isForcedLinearDelaySol (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ) (τ := τ)
        (l₀ := l₀) (f := 0) hk₁
  · intro hmat
    have hss := printedForcingVec_steady_state hk₁ hη hγ hmat
    exact hl₀ (by linarith [hss.1])

/-- Shifting `(l, L)` by the equilibrium offset `f / k₁` reduces the forced linear DDE to the
unloaded linear DDE. -/
theorem isForcedLinearDelaySol_iff_shifted {k₁ k₂ η γ τ l₀ f : ℝ} (hk₁ : k₁ ≠ 0)
    (l L : ℝ → ℝ) :
    IsForcedLinearDelaySol k₁ k₂ η γ τ l₀ f l L ↔
      IsLinearDelaySol k₁ k₂ η γ τ l₀ (fun t ↦ l t - f / k₁) (fun t ↦ L t - f / k₁) := by
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_def, isForcedLinearDelaySol_def]
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · intro ⟨lDot, LDot, hl, hL, hbal, hevol⟩
    refine ⟨lDot, LDot, hl.sub_const (f / k₁), hL.sub_const (f / k₁), ?_, ?_⟩
    · simp only [linearStrain_apply] at hbal ⊢
      have hfk : k₁ * (f / k₁) = f := mul_div_cancel₀ f hk₁
      linarith
    · linarith
  · intro ⟨lDot, LDot, hl, hL, hbal, hevol⟩
    have hl' : HasDerivAt l lDot t := by
      simpa using hl.add_const (f / k₁)
    have hL' : HasDerivAt L LDot t := by
      simpa using hL.add_const (f / k₁)
    refine ⟨lDot, LDot, hl', hL', ?_, ?_⟩
    · simp only [linearStrain_apply] at hbal ⊢
      have hfk : k₁ * (f / k₁) = f := mul_div_cancel₀ f hk₁
      linarith
    · linarith

end

section StepMethod

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d c : ℝ}
    (hleft : HasDerivWithinAt f d (Set.Iic c) c)
    (hright : HasDerivWithinAt f d (Set.Ici c) c) :
    HasDerivAt f d c := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := c)]
  exact hleft.union hright

private lemma continuous_if_le_const {f g : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (heq : f c = g c) :
    Continuous (fun t ↦ if t ≤ c then f t else g t) :=
  hf.if_le hg continuous_id continuous_const fun t h ↦ by rw [h, heq]

private noncomputable def stepExtend (k₁ k₂ η γ τ l₀ : ℝ) (n : ℕ) (prevl prevL : ℝ → ℝ)
    (t : ℝ) : ℝ × ℝ :=
  let t0 := (n : ℝ) * τ
  let L0 := prevL t0
  let l0Val := prevl t0
  let a := (k₁ + k₂) / η
  let Lnew : ℝ → ℝ := fun s ↦ L0 + ∫ r in t0..s, γ * (prevl (r - τ) - prevL (r - τ))
  let lnew : ℝ → ℝ := fun s ↦
    Real.exp (-a * s) *
      (Real.exp (a * t0) * l0Val +
        ∫ r in t0..s, Real.exp (a * r) * ((k₁ * l₀ + k₂ * Lnew r) / η))
  if t ≤ t0 then (prevl t, prevL t) else (lnew t, Lnew t)

private lemma stepExtend_of_le {k₁ k₂ η γ τ l₀ : ℝ} {n : ℕ} {prevl prevL : ℝ → ℝ} {t : ℝ}
    (ht : t ≤ (n : ℝ) * τ) :
    stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t = (prevl t, prevL t) := by
  simp [stepExtend, ht]

private lemma stepExtend_properties {k₁ k₂ η γ τ l₀ : ℝ} (hη : η ≠ 0) (hτ : 0 < τ)
    (n : ℕ) {prevl prevL : ℝ → ℝ}
    (hprevlC : Continuous prevl) (hprevLC : Continuous prevL)
    (hprev_sol : ∀ t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * τ),
      HasDerivAt prevl ((-k₁ * (prevl t - l₀) - k₂ * (prevl t - prevL t)) / η) t ∧
      HasDerivAt prevL (γ * (prevl (t - τ) - prevL (t - τ))) t)
    (hprev_left : 0 < n →
      HasDerivWithinAt prevl
        ((-k₁ * (prevl ((n : ℝ) * τ) - l₀) -
          k₂ * (prevl ((n : ℝ) * τ) - prevL ((n : ℝ) * τ))) / η)
        (Set.Iic ((n : ℝ) * τ)) ((n : ℝ) * τ) ∧
      HasDerivWithinAt prevL
        (γ * (prevl ((n : ℝ) * τ - τ) - prevL ((n : ℝ) * τ - τ)))
        (Set.Iic ((n : ℝ) * τ)) ((n : ℝ) * τ)) :
    let next := stepExtend k₁ k₂ η γ τ l₀ n prevl prevL
    Continuous (fun t ↦ (next t).1) ∧
    Continuous (fun t ↦ (next t).2) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) (((n + 1 : ℕ) : ℝ) * τ),
      HasDerivAt (fun s ↦ (next s).1)
        ((-k₁ * ((next t).1 - l₀) - k₂ * ((next t).1 - (next t).2)) / η) t ∧
      HasDerivAt (fun s ↦ (next s).2)
        (γ * ((next (t - τ)).1 - (next (t - τ)).2)) t) ∧
    HasDerivWithinAt (fun s ↦ (next s).1)
      ((-k₁ * ((next (((n + 1 : ℕ) : ℝ) * τ)).1 - l₀) -
        k₂ * ((next (((n + 1 : ℕ) : ℝ) * τ)).1 - (next (((n + 1 : ℕ) : ℝ) * τ)).2)) / η)
      (Set.Iic (((n + 1 : ℕ) : ℝ) * τ)) (((n + 1 : ℕ) : ℝ) * τ) ∧
    HasDerivWithinAt (fun s ↦ (next s).2)
      (γ * ((next (((n + 1 : ℕ) : ℝ) * τ - τ)).1 - (next (((n + 1 : ℕ) : ℝ) * τ - τ)).2))
      (Set.Iic (((n + 1 : ℕ) : ℝ) * τ)) (((n + 1 : ℕ) : ℝ) * τ) := by
  dsimp only
  set t0 : ℝ := (n : ℝ) * τ
  set t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  set a : ℝ := (k₁ + k₂) / η
  set gL : ℝ → ℝ := fun r ↦ γ * (prevl (r - τ) - prevL (r - τ))
  set Lnew : ℝ → ℝ := fun s ↦ prevL t0 + ∫ r in t0..s, gL r
  set gl : ℝ → ℝ := fun r ↦ Real.exp (a * r) * ((k₁ * l₀ + k₂ * Lnew r) / η)
  set lnew : ℝ → ℝ := fun s ↦
    Real.exp (-a * s) * (Real.exp (a * t0) * prevl t0 + ∫ r in t0..s, gl r)
  have ht0t1 : t0 < t1 := by
    simp only [t0, t1, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hgL_cont : Continuous gL :=
    continuous_const.mul ((hprevlC.comp (continuous_id.sub continuous_const)).sub
      (hprevLC.comp (continuous_id.sub continuous_const)))
  have hLnew_hasDeriv : ∀ s : ℝ, HasDerivAt Lnew (gL s) s := fun s ↦
    (hgL_cont.integral_hasStrictDerivAt t0 s).hasDerivAt.const_add (prevL t0)
  have hLnew_cont : Continuous Lnew :=
    continuous_iff_continuousAt.mpr fun s ↦ (hLnew_hasDeriv s).continuousAt
  have hgl_cont : Continuous gl :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.add (continuous_const.mul hLnew_cont))).div_const η)
  have hlnew_hasDeriv : ∀ s : ℝ,
      HasDerivAt lnew ((-k₁ * (lnew s - l₀) - k₂ * (lnew s - Lnew s)) / η) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
    have h2 : HasDerivAt (fun u ↦ Real.exp (a * t0) * prevl t0 + ∫ r in t0..u, gl r) (gl s) s :=
      (hgl_cont.integral_hasStrictDerivAt t0 s).hasDerivAt.const_add _
    have hprod := h1.mul h2
    convert hprod using 1
    have hexp : Real.exp (-a * s) * Real.exp (a * s) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hlin : -a * Real.exp (-a * s) *
        (Real.exp (a * t0) * prevl t0 + ∫ r in t0..s, gl r) +
        Real.exp (-a * s) * gl s =
        -a * lnew s + (Real.exp (-a * s) * Real.exp (a * s)) *
          ((k₁ * l₀ + k₂ * Lnew s) / η) := by
      dsimp only [lnew, gl]
      ring
    rw [hlin, hexp, one_mul]
    dsimp only [a]
    field_simp [hη]
    ring
  have hlnew_cont : Continuous lnew :=
    continuous_iff_continuousAt.mpr fun s ↦ (hlnew_hasDeriv s).continuousAt
  have hLnew_t0 : Lnew t0 = prevL t0 := by simp [Lnew]
  have hlnew_t0 : lnew t0 = prevl t0 := by
    simp only [lnew, intervalIntegral.integral_same, add_zero]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hnext1_val : ∀ t : ℝ, (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).1 =
      if t ≤ t0 then prevl t else lnew t := by
    intro t
    dsimp only [stepExtend]
    split_ifs <;> rfl
  have hnext2_val : ∀ t : ℝ, (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).2 =
      if t ≤ t0 then prevL t else Lnew t := by
    intro t
    dsimp only [stepExtend]
    split_ifs <;> rfl
  have hnext1_cont : Continuous (fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).1) := by
    have heq : (fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).1) =
        fun t ↦ if t ≤ t0 then prevl t else lnew t := funext hnext1_val
    rw [heq]
    exact continuous_if_le_const hprevlC hlnew_cont hlnew_t0.symm
  have hnext2_cont : Continuous (fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).2) := by
    have heq : (fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).2) =
        fun t ↦ if t ≤ t0 then prevL t else Lnew t := funext hnext2_val
    rw [heq]
    exact continuous_if_le_const hprevLC hLnew_cont hLnew_t0.symm
  have hnext_right_t0 :
      HasDerivWithinAt (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).1)
        ((-k₁ * (prevl t0 - l₀) - k₂ * (prevl t0 - prevL t0)) / η) (Set.Ici t0) t0 ∧
      HasDerivWithinAt (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).2)
        (gL t0) (Set.Ici t0) t0 := by
    refine ⟨?_, ?_⟩
    · have hd1 : HasDerivWithinAt lnew
          ((-k₁ * (prevl t0 - l₀) - k₂ * (prevl t0 - prevL t0)) / η) (Set.Ici t0) t0 := by
        simpa [hlnew_t0, hLnew_t0] using (hlnew_hasDeriv t0).hasDerivWithinAt
      refine hd1.congr (fun s hs ↦ ?_) (by rw [hnext1_val]; simp [hlnew_t0])
      rw [hnext1_val]
      rcases eq_or_lt_of_le (show t0 ≤ s from hs) with rfl | hlt
      · simp [hlnew_t0]
      · simp [not_le.mpr hlt]
    · have hd2 : HasDerivWithinAt Lnew (gL t0) (Set.Ici t0) t0 :=
        (hLnew_hasDeriv t0).hasDerivWithinAt
      refine hd2.congr (fun s hs ↦ ?_) (by rw [hnext2_val]; simp [hLnew_t0])
      rw [hnext2_val]
      rcases eq_or_lt_of_le (show t0 ≤ s from hs) with rfl | hlt
      · simp [hLnew_t0]
      · simp [not_le.mpr hlt]
  refine ⟨hnext1_cont, hnext2_cont, ?_, ?_, ?_⟩
  · intro t ht
    have hshift_le : t - τ ≤ t0 := by
      have : t1 = t0 + τ := by simp [t0, t1]; ring
      linarith [ht.2]
    have hnext_shift1 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL (t - τ)).1 = prevl (t - τ) := by
      rw [stepExtend_of_le hshift_le]
    have hnext_shift2 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL (t - τ)).2 = prevL (t - τ) := by
      rw [stepExtend_of_le hshift_le]
    rw [hnext_shift1, hnext_shift2]
    rcases lt_trichotomy t t0 with hlt | rfl | hgt
    · have h1_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).1) =ᶠ[nhds t] prevl := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [stepExtend_of_le hs.le]
      have h2_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).2) =ᶠ[nhds t] prevL := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        rw [stepExtend_of_le hs.le]
      rw [stepExtend_of_le hlt.le]
      obtain ⟨hd1, hd2⟩ := hprev_sol t ⟨ht.1, hlt⟩
      exact ⟨hd1.congr_of_eventuallyEq h1_eq, hd2.congr_of_eventuallyEq h2_eq⟩
    · have hn_pos : 0 < n := by
        by_contra hn0
        simp only [not_lt, nonpos_iff_eq_zero] at hn0
        subst hn0
        simp [t0] at ht
      rw [stepExtend_of_le le_rfl]
      obtain ⟨hleft1, hleft2⟩ := hprev_left hn_pos
      have hleft1' : HasDerivWithinAt (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).1)
          ((-k₁ * (prevl t0 - l₀) - k₂ * (prevl t0 - prevL t0)) / η) (Set.Iic t0) t0 :=
        hleft1.congr (fun s hs ↦ by rw [stepExtend_of_le hs]) (by rw [stepExtend_of_le le_rfl])
      have hleft2' : HasDerivWithinAt (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).2)
          (gL t0) (Set.Iic t0) t0 :=
        hleft2.congr (fun s hs ↦ by rw [stepExtend_of_le hs]) (by rw [stepExtend_of_le le_rfl])
      exact ⟨hasDerivAt_of_left_right hleft1' hnext_right_t0.1,
        hasDerivAt_of_left_right hleft2' hnext_right_t0.2⟩
    · have h1_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).1) =ᶠ[nhds t] lnew := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [hnext1_val]; simp [not_le.mpr hs]
      have h2_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).2) =ᶠ[nhds t] Lnew := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        rw [hnext2_val]; simp [not_le.mpr hs]
      have hv1 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).1 = lnew t := by
        rw [hnext1_val]; simp [not_le.mpr hgt]
      have hv2 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t).2 = Lnew t := by
        rw [hnext2_val]; simp [not_le.mpr hgt]
      rw [hv1, hv2]
      exact ⟨(hlnew_hasDeriv t).congr_of_eventuallyEq h1_eq,
        (hLnew_hasDeriv t).congr_of_eventuallyEq h2_eq⟩
  · have h1_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).1) =ᶠ[nhds t1] lnew := by
      filter_upwards [Ioi_mem_nhds ht0t1] with s hs
      rw [hnext1_val]; simp [not_le.mpr hs]
    have hv1 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t1).1 = lnew t1 := by
      rw [hnext1_val]; simp [not_le.mpr ht0t1]
    have hv2 : (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL t1).2 = Lnew t1 := by
      rw [hnext2_val]; simp [not_le.mpr ht0t1]
    rw [hv1, hv2]
    exact ((hlnew_hasDeriv t1).congr_of_eventuallyEq h1_eq).hasDerivWithinAt
  · have h2_eq : (fun s ↦ (stepExtend k₁ k₂ η γ τ l₀ n prevl prevL s).2) =ᶠ[nhds t1] Lnew := by
      filter_upwards [Ioi_mem_nhds ht0t1] with s hs
      rw [hnext2_val]; simp [not_le.mpr hs]
    have ht1_shift : t1 - τ ≤ t0 := by
      have : t1 = t0 + τ := by simp [t0, t1]; ring
      linarith
    rw [stepExtend_of_le ht1_shift]
    exact ((hLnew_hasDeriv t1).congr_of_eventuallyEq h2_eq).hasDerivWithinAt

private noncomputable def nthStepSol (k₁ k₂ η γ τ l₀ L₀ : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ l₀, fun _ ↦ L₀)
  | n + 1 =>
    let prev := nthStepSol k₁ k₂ η γ τ l₀ L₀ n
    (fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prev.1 prev.2 t).1,
     fun t ↦ (stepExtend k₁ k₂ η γ τ l₀ n prev.1 prev.2 t).2)

private lemma nthStepSol_agree {k₁ k₂ η γ τ l₀ L₀ : ℝ} (hτ : 0 < τ) :
    ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * τ,
      (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ m).1 t ∧
      (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ m).2 t := by
  intro m n hmn t ht
  induction hmn with
  | refl => exact ⟨rfl, rfl⟩
  | @step k hmk ih =>
    have hle : t ≤ (k : ℝ) * τ := by
      have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
      nlinarith
    have hstep1 :
        (nthStepSol k₁ k₂ η γ τ l₀ L₀ (k + 1)).1 t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ k).1 t := by
      dsimp only [nthStepSol]
      rw [stepExtend_of_le hle]
    have hstep2 :
        (nthStepSol k₁ k₂ η γ τ l₀ L₀ (k + 1)).2 t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ k).2 t := by
      dsimp only [nthStepSol]
      rw [stepExtend_of_le hle]
    rw [hstep1, hstep2]
    exact ih

private lemma nthStepSol_properties {k₁ k₂ η γ τ l₀ L₀ : ℝ} (hη : η ≠ 0) (hτ : 0 < τ) (n : ℕ) :
    let sol := nthStepSol k₁ k₂ η γ τ l₀ L₀ n
    Continuous sol.1 ∧
    Continuous sol.2 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) ((n : ℝ) * τ),
      HasDerivAt sol.1 ((-k₁ * (sol.1 t - l₀) - k₂ * (sol.1 t - sol.2 t)) / η) t ∧
      HasDerivAt sol.2 (γ * (sol.1 (t - τ) - sol.2 (t - τ))) t) ∧
    (0 < n →
      HasDerivWithinAt sol.1
        ((-k₁ * (sol.1 ((n : ℝ) * τ) - l₀) -
          k₂ * (sol.1 ((n : ℝ) * τ) - sol.2 ((n : ℝ) * τ))) / η)
        (Set.Iic ((n : ℝ) * τ)) ((n : ℝ) * τ) ∧
      HasDerivWithinAt sol.2
        (γ * (sol.1 ((n : ℝ) * τ - τ) - sol.2 ((n : ℝ) * τ - τ)))
        (Set.Iic ((n : ℝ) * τ)) ((n : ℝ) * τ)) := by
  induction n with
  | zero =>
    refine ⟨continuous_const, continuous_const, ?_, fun h ↦ (lt_irrefl 0 h).elim⟩
    intro t ht
    simp at ht
  | succ n ih =>
    obtain ⟨hc1, hc2, hsol, hleft⟩ := ih
    obtain ⟨nc1, nc2, nsol, nleft1, nleft2⟩ :=
      stepExtend_properties hη hτ n hc1 hc2 hsol hleft
    exact ⟨nc1, nc2, nsol, fun _ ↦ ⟨nleft1, nleft2⟩⟩

private noncomputable def stepIndex (τ t : ℝ) : ℕ :=
  if t ≤ 0 then 0 else Nat.floor (t / τ) + 1

private lemma le_stepIndex_mul {τ t : ℝ} (hτ : 0 < τ) : t ≤ (stepIndex τ t : ℝ) * τ := by
  unfold stepIndex
  split_ifs with ht
  · simp [ht]
  · push Not at ht
    have hfl : t / τ < (Nat.floor (t / τ) : ℝ) + 1 := Nat.lt_floor_add_one (t / τ)
    have hcast : ((Nat.floor (t / τ) + 1 : ℕ) : ℝ) = (Nat.floor (t / τ) : ℝ) + 1 := by
      push_cast; rfl
    rw [hcast]
    exact (div_lt_iff₀ hτ).mp hfl |>.le

private lemma eq_zero_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {u v : ℝ}
    (hf : ContinuousOn f (Set.Icc u v))
    (hd : ∀ t ∈ Set.Ioo u v, HasDerivAt f 0 t)
    (h0 : f u = 0) :
    ∀ t ∈ Set.Icc u v, f t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hut
  · exact h0
  · set m : ℝ := (u + t) / 2
    have hm : m ∈ Set.Ioo u t := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
    have hconst_open : ∀ x ∈ Set.Ioo u t, f x = f m := by
      intro x hx
      have hle := (convex_Ioo u t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Ioo u t) (f' := fun _ ↦ (0 : ℝ)) (C := (0 : ℝ))
        (fun z hz ↦ (hd z ⟨hz.1, lt_of_lt_of_le hz.2 ht.2⟩).hasDerivWithinAt)
        (fun _ _ ↦ by simp) hm hx
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
      exact hle
    have hne_nhds : Filter.NeBot (nhdsWithin u (Set.Ioo u t)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hut.ne]; exact ⟨le_rfl, hut.le⟩)
    have hne_nhds' : Filter.NeBot (nhdsWithin t (Set.Ioo u t)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hut.ne]; exact ⟨hut.le, le_rfl⟩)
    have hlim_u : Filter.Tendsto f (nhdsWithin u (Set.Ioo u t)) (nhds (f u)) :=
      (hf.mono (Set.Icc_subset_Icc_right ht.2) u ⟨le_rfl, hut.le⟩).mono_left
        (nhdsWithin_mono u Set.Ioo_subset_Icc_self)
    have hlim_t : Filter.Tendsto f (nhdsWithin t (Set.Ioo u t)) (nhds (f t)) :=
      (hf.mono (Set.Icc_subset_Icc_right ht.2) t ⟨hut.le, le_rfl⟩).mono_left
        (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
    have hfu : f u = f m := tendsto_nhds_unique hlim_u
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hconst_open x hx).symm))
    have hft : f t = f m := tendsto_nhds_unique hlim_t
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x hx ↦ (hconst_open x hx).symm))
    rw [hft, ← hfu, h0]

private lemma stepSol_unique_on_step {k₁ k₂ η γ τ l₀ L₀ : ℝ} (hη : η ≠ 0) (hτ : 0 < τ)
    {l₁ L₁ l₂ L₂ : ℝ → ℝ}
    (hc1 : ContinuousOn l₁ (Set.Ici (-τ))) (hC1 : ContinuousOn L₁ (Set.Ici (-τ)))
    (hc2 : ContinuousOn l₂ (Set.Ici (-τ))) (hC2 : ContinuousOn L₂ (Set.Ici (-τ)))
    (hh1 : HasConstantHistory τ l₀ L₀ l₁ L₁) (hh2 : HasConstantHistory τ l₀ L₀ l₂ L₂)
    (hs1 : IsLinearDelaySol k₁ k₂ η γ τ l₀ l₁ L₁)
    (hs2 : IsLinearDelaySol k₁ k₂ η γ τ l₀ l₂ L₂)
    (n : ℕ) :
    ∀ t ∈ Set.Icc (-τ) ((n : ℝ) * τ), l₁ t = l₂ t ∧ L₁ t = L₂ t := by
  rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη] at hs1 hs2
  induction n with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_mul] at ht
    exact ⟨(hh1 t ht).1.trans (hh2 t ht).1.symm, (hh1 t ht).2.trans (hh2 t ht).2.symm⟩
  | succ n ih =>
    set t0 : ℝ := (n : ℝ) * τ
    set t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    set a : ℝ := (k₁ + k₂) / η
    have ht0_nonneg : 0 ≤ t0 := mul_nonneg (Nat.cast_nonneg n) hτ.le
    have hneg_le_t0 : -τ ≤ t0 := by linarith
    have ht0t1 : t0 ≤ t1 := by
      simp only [t0, t1, Nat.cast_add, Nat.cast_one]
      nlinarith
    have hsub_Ici : Set.Icc t0 t1 ⊆ Set.Ici (-τ) := fun _ hx ↦ le_trans hneg_le_t0 hx.1
    have hL_eq : ∀ t ∈ Set.Icc t0 t1, L₁ t = L₂ t := by
      have hdL : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt (fun s ↦ L₁ s - L₂ s) 0 t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_le_of_lt ht0_nonneg ht.1
        have hshift_mem : t - τ ∈ Set.Icc (-τ) t0 := by
          have : t1 = t0 + τ := by simp [t0, t1]; ring
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h1 := (hs1 t ht_pos).2.sub (hs2 t ht_pos).2
        rw [(ih (t - τ) hshift_mem).1, (ih (t - τ) hshift_mem).2, sub_self] at h1
        exact h1
      have hsub := eq_zero_of_hasDerivAt_zero_on_Icc
        ((hC1.mono hsub_Ici).sub (hC2.mono hsub_Ici))
        hdL (sub_eq_zero.mpr (ih t0 ⟨hneg_le_t0, le_rfl⟩).2)
      intro t ht
      exact sub_eq_zero.mp (hsub t ht)
    have hl_eq : ∀ t ∈ Set.Icc t0 t1, l₁ t = l₂ t := by
      set d : ℝ → ℝ := fun s ↦ Real.exp (a * s) * (l₁ s - l₂ s)
      have hdd : ∀ t ∈ Set.Ioo t0 t1, HasDerivAt d 0 t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_le_of_lt ht0_nonneg ht.1
        have h1 : HasDerivAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
        have h2 := (hs1 t ht_pos).1.sub (hs2 t ht_pos).1
        convert h1.mul h2 using 1
        dsimp only [a, Pi.sub_apply]
        rw [hL_eq t ⟨ht.1.le, ht.2.le⟩]
        field_simp [hη]
        ring
      have hd_cont : ContinuousOn d (Set.Icc t0 t1) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hc1.mono hsub_Ici).sub (hc2.mono hsub_Ici))
      have hsub := eq_zero_of_hasDerivAt_zero_on_Icc hd_cont hdd (by
        dsimp only [d]
        rw [(ih t0 ⟨hneg_le_t0, le_rfl⟩).1, sub_self, mul_zero])
      intro t ht
      have hdt : d t = 0 := hsub t ht
      dsimp only [d] at hdt
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdt).resolve_left (Real.exp_ne_zero _))
    intro t ht
    rcases le_or_gt t t0 with hle | hgt
    · exact ih t ⟨ht.1, hle⟩
    · exact ⟨hl_eq t ⟨hgt.le, ht.2⟩, hL_eq t ⟨hgt.le, ht.2⟩⟩

end StepMethod

public section

/-- Global existence and uniqueness of the solution `(l, L)` to the unloaded linear DDE
initial-value problem (`t > 0`) with constant initial history `(l₀, L₀)` on `[-τ, 0]`,
constructed by the method of steps. -/
theorem existsUnique_linearDelaySol {k₁ k₂ η γ τ l₀ L₀ : ℝ} (hη : η ≠ 0) (hτ : 0 < τ) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
      ContinuousOn p.1 (Set.Ici (-τ)) ∧
      ContinuousOn p.2 (Set.Ici (-τ)) ∧
      HasConstantHistory τ l₀ L₀ p.1 p.2 ∧
      IsLinearDelaySol k₁ k₂ η γ τ l₀ p.1 p.2 ∧
      (∀ t < -τ, p.1 t = l₀ ∧ p.2 t = L₀) := by
  let l : ℝ → ℝ := fun t ↦ (nthStepSol k₁ k₂ η γ τ l₀ L₀ (stepIndex τ t)).1 t
  let L : ℝ → ℝ := fun t ↦ (nthStepSol k₁ k₂ η γ τ l₀ L₀ (stepIndex τ t)).2 t
  have hagree : ∀ (n : ℕ) {t : ℝ}, t ≤ (n : ℝ) * τ →
      l t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 t ∧
      L t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 t := by
    intro n t ht
    let k := stepIndex τ t
    have htk : t ≤ (k : ℝ) * τ := le_stepIndex_mul hτ
    rcases le_total k n with hkn | hnk
    · have h := nthStepSol_agree (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ) (l₀ := l₀) (L₀ := L₀)
        hτ hkn t htk
      exact ⟨h.1.symm, h.2.symm⟩
    · exact nthStepSol_agree (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ) (l₀ := l₀) (L₀ := L₀)
        hτ hnk t ht
  have hprops :
      ContinuousOn l (Set.Ici (-τ)) ∧
      ContinuousOn L (Set.Ici (-τ)) ∧
      HasConstantHistory τ l₀ L₀ l L ∧
      IsLinearDelaySol k₁ k₂ η γ τ l₀ l L ∧
      (∀ t < -τ, l t = l₀ ∧ L t = L₀) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      let n := stepIndex τ x.1 + 1
      have hx_lt : x.1 < (n : ℝ) * τ := by
        have h1 : x.1 ≤ (stepIndex τ x.1 : ℝ) * τ := le_stepIndex_mul hτ
        have h2 : (n : ℝ) * τ = (stepIndex τ x.1 : ℝ) * τ + τ := by
          simp only [n, Nat.cast_add, Nat.cast_one]; ring
        linarith
      obtain ⟨hc1, _, _, _⟩ := nthStepSol_properties (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ)
        (l₀ := l₀) (L₀ := L₀) hη hτ n
      have hev : (Set.Ici (-τ)).domRestrict l =ᶠ[nhds x]
          (Set.Ici (-τ)).domRestrict (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 := by
        have hmem : {y : Set.Ici (-τ) | y.1 < (n : ℝ) * τ} ∈ nhds x :=
          (continuous_subtype_val.isOpen_preimage _ isOpen_Iio).mem_nhds hx_lt
        filter_upwards [hmem] with y hy
        exact (hagree n (le_of_lt hy)).1
      exact (hc1.continuousOn.domRestrict.continuousAt).congr_of_eventuallyEq hev
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      let n := stepIndex τ x.1 + 1
      have hx_lt : x.1 < (n : ℝ) * τ := by
        have h1 : x.1 ≤ (stepIndex τ x.1 : ℝ) * τ := le_stepIndex_mul hτ
        have h2 : (n : ℝ) * τ = (stepIndex τ x.1 : ℝ) * τ + τ := by
          simp only [n, Nat.cast_add, Nat.cast_one]; ring
        linarith
      obtain ⟨_, hc2, _, _⟩ := nthStepSol_properties (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ)
        (l₀ := l₀) (L₀ := L₀) hη hτ n
      have hev : (Set.Ici (-τ)).domRestrict L =ᶠ[nhds x]
          (Set.Ici (-τ)).domRestrict (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 := by
        have hmem : {y : Set.Ici (-τ) | y.1 < (n : ℝ) * τ} ∈ nhds x :=
          (continuous_subtype_val.isOpen_preimage _ isOpen_Iio).mem_nhds hx_lt
        filter_upwards [hmem] with y hy
        exact (hagree n (le_of_lt hy)).2
      exact (hc2.continuousOn.domRestrict.continuousAt).congr_of_eventuallyEq hev
    · intro t ht
      have ht0 : t ≤ (0 : ℕ) * τ := by simpa using ht.2
      obtain ⟨h1, h2⟩ := hagree 0 ht0
      simpa [nthStepSol] using And.intro h1 h2
    · rw [isLinearDelaySol_iff, isForcedLinearDelaySol_iff_hasDerivAt hη]
      intro t ht
      let n := stepIndex τ t + 1
      have ht_lt : t < (n : ℝ) * τ := by
        have h1 : t ≤ (stepIndex τ t : ℝ) * τ := le_stepIndex_mul hτ
        have h2 : (n : ℝ) * τ = (stepIndex τ t : ℝ) * τ + τ := by
          simp only [n, Nat.cast_add, Nat.cast_one]; ring
        linarith
      obtain ⟨_, _, hsol, _⟩ := nthStepSol_properties (k₁ := k₁) (k₂ := k₂) (η := η) (γ := γ)
        (l₀ := l₀) (L₀ := L₀) hη hτ n
      obtain ⟨hd1, hd2⟩ := hsol t ⟨ht, ht_lt⟩
      have h1_ev : l =ᶠ[nhds t] (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        exact (hagree n hs.le).1
      have h2_ev : L =ᶠ[nhds t] (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 := by
        filter_upwards [Iio_mem_nhds ht_lt] with s hs
        exact (hagree n hs.le).2
      have hvt : l t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 t := (hagree n ht_lt.le).1
      have hvL : L t = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 t := (hagree n ht_lt.le).2
      have hvt_shift : l (t - τ) = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).1 (t - τ) :=
        (hagree n (by linarith)).1
      have hvL_shift : L (t - τ) = (nthStepSol k₁ k₂ η γ τ l₀ L₀ n).2 (t - τ) :=
        (hagree n (by linarith)).2
      refine ⟨?_, ?_⟩
      · rw [hvt, hvL]
        convert hd1.congr_of_eventuallyEq h1_ev using 2
        ring
      · rw [hvt_shift, hvL_shift]
        exact hd2.congr_of_eventuallyEq h2_ev
    · intro t ht
      have ht0 : t ≤ (0 : ℕ) * τ := by
        simp only [Nat.cast_zero, zero_mul]
        linarith
      obtain ⟨h1, h2⟩ := hagree 0 ht0
      simpa [nthStepSol] using And.intro h1 h2
  refine ⟨(l, L), hprops, ?_⟩
  obtain ⟨hc1, hc2, hh, hs, hneg⟩ := hprops
  rintro ⟨l', L'⟩ ⟨hc1', hc2', hh', hs', hneg'⟩
  ext t
  · rcases lt_or_ge t (-τ) with hlt | hge
    · exact (hneg' t hlt).1.trans (hneg t hlt).1.symm
    · exact (stepSol_unique_on_step hη hτ hc1' hc2' hc1 hc2 hh' hh hs' hs
        (stepIndex τ t) t ⟨hge, le_stepIndex_mul hτ⟩).1
  · rcases lt_or_ge t (-τ) with hlt | hge
    · exact (hneg' t hlt).2.trans (hneg t hlt).2.symm
    · exact (stepSol_unique_on_step hη hτ hc1' hc2' hc1 hc2 hh' hh hs' hs
        (stepIndex τ t) t ⟨hge, le_stepIndex_mul hτ⟩).2

end

end Papers.arxiv_2101_07372
