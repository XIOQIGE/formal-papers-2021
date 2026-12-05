module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Ackermann
public import PaperLib.Optimization.Control.Controllability.KroneckerIndices
public import PaperLib.Topology.Path.PlanarArc
public import TauCeti.LinearAlgebra.Matrix.Triangular

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Parameter-Dependent Feedback Groups, Equivalence, and Fundamental Continuity Lemma

Section 2's parameter-dependent feedback groups, group action, equivalence characterization,
Kronecker invariance, and Lemma 1 (`lem:fundlemma`) from `main.tex`
(lines 405–475, `arXiv:2106.00658`): `IsFullFeedback`, `IsRestrictedFeedback` (`S(θ) ∈ U_m`),
`FullFeedback`, `RestrictedFeedback`, `MulAction` `(T, F, S) • (A, B)` =
`(T(A - B S⁻¹ F)T⁻¹, T B S⁻¹)`, `FullFeedbackEquiv`, `RestrictedFeedbackEquiv`,
`restrictedFeedbackEquiv_iff_eq` (`eq:restr_feedback_equiv_FH`), Kronecker and controllability
invariance, Lemma 1 (`continuousMapInv`, `continuousCoords`, Jordan arc specializations), and
witnesses.

## Main declarations

* `IsFullFeedback`, `IsRestrictedFeedback`, `isUpperUnitriangular_inv_apply`,
  `isUpperUnitriangular_inv_iff`, `IsRestrictedFeedback.isFullFeedback`.
* `FullFeedback`, `FullFeedback.toT`/`toF`/`toS`, `FullFeedback.ext`,
  `FullFeedback.continuous_toT`/`toF`/`toS`, `FullFeedback.det_toT_ne_zero`/`det_toS_ne_zero`,
  `FullFeedback.isUnit_det_toT`/`isUnit_det_toS`, `FullFeedback.instGroup`,
  `FullFeedback.one_toT`..`inv_toS`.
* `restrictedFeedbackSubgroup`, `RestrictedFeedback`, `RestrictedFeedback.ext`,
  `RestrictedFeedback.toT`/`toF`/`toS`, `RestrictedFeedback.isUpperUnitriangular_toS`.
* `FullFeedback.instMulActionProdContinuousMap`, `FullFeedback.smul_fst_apply`/`smul_snd_apply`,
  `RestrictedFeedback.smul_fst_apply`/`smul_snd_apply`, `FullFeedbackEquiv`,
  `RestrictedFeedbackEquiv`, `equivalence_fullFeedbackEquiv`, `equivalence_restrictedFeedbackEquiv`,
  `fullFeedbackEquiv_iff_eq`, `restrictedFeedbackEquiv_iff_eq`.
* `kroneckerIndices_smul_restrictedFeedback`, `kroneckerIndices_conj_add_mul_restrictedFeedback`,
  `kroneckerIndices_eq_of_restrictedFeedbackEquiv`, `isControllable_smul_fullFeedback_iff`,
  `isControllable_smul_restrictedFeedback_iff`, `continuousMapInv`, `continuousCoords`,
  `continuous_inv_of_isJordanArc`, `continuous_solve_of_isJordanArc`.
* `restrictedFeedback_witness_Icc`, `restrictedFeedback_witness_jordanArc`,
  `fullFeedback_not_restrictedFeedback_diag_witness`.

## Source correspondence

`main.tex` (`arXiv:2106.00658`, Section 2, lines 405–475):
lines 416–428 (``) -> `IsFullFeedback`, `IsRestrictedFeedback`, `FullFeedback`,
`instGroup`, `restrictedFeedbackSubgroup`, `RestrictedFeedback`; lines 429–460
(``) -> `instMulActionProdContinuousMap`, `FullFeedbackEquiv`,
`RestrictedFeedbackEquiv`, `equivalence_*`, `*_iff_eq`; lines 461–465 -> `kroneckerIndices_*`;
lines 468–474 (``) -> `continuous_inv_of_det_ne_zero`,
`continuous_solve_of_det_ne_zero`, `existsUnique_continuous_basis_coords_of_det_ne_zero`,
`continuousMapInv`, `continuousCoords`, `continuous_inv_of_isJordanArc`,
`continuous_solve_of_isJordanArc`.

## Formalization Notes

Line 416 prints `U(θ)` for `S(θ)` and `\GL_n(\C^n)` for `\GL_n(\C)`; line 427 prints `0_{n,m}`
for `0_{m,n}`; line 464 writes `T (A + B F) T⁻¹` whereas line 435 defines the action with
`T (A - B S⁻¹ F) T⁻¹` (both preserve `Matrix.kroneckerIndices`).
-/

@[expose] public section

namespace Papers.arxiv_2106_00658

open Matrix

/-! ### 1. Feedback predicates and upper-unitriangular inversion -/

section Predicates

section PredicateDefs
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]

/-- A continuous triple `(T, F, S)` is a **full feedback transformation** over `P` if `T θ` and
`S θ` have nonzero determinant at every `θ : P`. -/
def IsFullFeedback (T : P → Matrix (Fin n) (Fin n) 𝕜) (F : P → Matrix (Fin m) (Fin n) 𝕜)
    (S : P → Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  Continuous T ∧ Continuous F ∧ Continuous S ∧ (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).det ≠ 0)

theorem isFullFeedback_def (T : P → Matrix (Fin n) (Fin n) 𝕜) (F : P → Matrix (Fin m) (Fin n) 𝕜)
    (S : P → Matrix (Fin m) (Fin m) 𝕜) : IsFullFeedback T F S =
      (Continuous T ∧ Continuous F ∧ Continuous S ∧ (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).det ≠ 0)) :=
  rfl

@[simp, grind =] theorem isFullFeedback_iff {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜} :
    IsFullFeedback T F S ↔ Continuous T ∧ Continuous F ∧ Continuous S ∧
      (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).det ≠ 0) := Iff.rfl

/-- A continuous triple `(T, F, S)` is a **restricted feedback transformation** over `P` if
`T θ` has nonzero determinant and `S θ` is upper unitriangular at every `θ : P`. -/
def IsRestrictedFeedback (T : P → Matrix (Fin n) (Fin n) 𝕜) (F : P → Matrix (Fin m) (Fin n) 𝕜)
    (S : P → Matrix (Fin m) (Fin m) 𝕜) : Prop :=
  Continuous T ∧ Continuous F ∧ Continuous S ∧
    (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).IsUpperUnitriangular)

theorem isRestrictedFeedback_def (T : P → Matrix (Fin n) (Fin n) 𝕜)
    (F : P → Matrix (Fin m) (Fin n) 𝕜) (S : P → Matrix (Fin m) (Fin m) 𝕜) :
    IsRestrictedFeedback T F S = (Continuous T ∧ Continuous F ∧ Continuous S ∧
      (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).IsUpperUnitriangular)) := rfl

@[simp, grind =] theorem isRestrictedFeedback_iff {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜} :
    IsRestrictedFeedback T F S ↔ Continuous T ∧ Continuous F ∧ Continuous S ∧
      (∀ θ, (T θ).det ≠ 0) ∧ (∀ θ, (S θ).IsUpperUnitriangular) := Iff.rfl

/-- Every restricted feedback transformation is a full feedback transformation. -/
theorem IsRestrictedFeedback.isFullFeedback {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsRestrictedFeedback T F S) : IsFullFeedback T F S :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun θ ↦ by rw [(h.2.2.2.2 θ).det_eq_one]; exact one_ne_zero⟩

end PredicateDefs

/-- Pointwise inverse preservation for upper-unitriangular matrix families. -/
theorem isUpperUnitriangular_inv_apply {P R : Type*} {m : ℕ} [CommRing R]
    {S : P → Matrix (Fin m) (Fin m) R} (hS : ∀ θ, (S θ).IsUpperUnitriangular) (θ : P) :
    (S θ)⁻¹.IsUpperUnitriangular := (hS θ).inv

/-- An invertible matrix `M` has upper-unitriangular inverse iff `M` is upper unitriangular. -/
theorem isUpperUnitriangular_inv_iff {R p : Type*} [CommRing R] [Fintype p] [LinearOrder p]
    {M : Matrix p p R} (hM : IsUnit M.det) : M⁻¹.IsUpperUnitriangular ↔ M.IsUpperUnitriangular :=
  ⟨fun hinv ↦ by simpa only [Matrix.nonsing_inv_nonsing_inv M hM] using hinv.inv,
    fun htri ↦ htri.inv⟩

section AlgebraicClosure
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]

/-- The identity triple `(1, 0, 1)` is a full feedback transformation. -/
theorem isFullFeedback_one : IsFullFeedback (fun _ : P ↦ (1 : Matrix (Fin n) (Fin n) 𝕜))
    (fun _ : P ↦ (0 : Matrix (Fin m) (Fin n) 𝕜)) (fun _ : P ↦ (1 : Matrix (Fin m) (Fin m) 𝕜)) :=
  ⟨continuous_const, continuous_const, continuous_const, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The identity triple `(1, 0, 1)` is a restricted feedback transformation. -/
theorem isRestrictedFeedback_one :
    IsRestrictedFeedback (fun _ : P ↦ (1 : Matrix (Fin n) (Fin n) 𝕜))
      (fun _ : P ↦ (0 : Matrix (Fin m) (Fin n) 𝕜))
      (fun _ : P ↦ (1 : Matrix (Fin m) (Fin m) 𝕜)) :=
  ⟨continuous_const, continuous_const, continuous_const,
    fun _ ↦ by simp, fun _ ↦ isUpperUnitriangular_one⟩

variable [IsTopologicalRing 𝕜]

/-- Composition of full feedback transformations is a full feedback transformation. -/
theorem IsFullFeedback.mul {T₁ T₂ : P → Matrix (Fin n) (Fin n) 𝕜}
    {F₁ F₂ : P → Matrix (Fin m) (Fin n) 𝕜} {S₁ S₂ : P → Matrix (Fin m) (Fin m) 𝕜}
    (h₁ : IsFullFeedback T₁ F₁ S₁) (h₂ : IsFullFeedback T₂ F₂ S₂) :
    IsFullFeedback (fun θ ↦ T₁ θ * T₂ θ) (fun θ ↦ F₁ θ * T₂ θ + S₁ θ * F₂ θ)
      (fun θ ↦ S₁ θ * S₂ θ) := by
  refine ⟨h₁.1.matrix_mul h₂.1, (h₁.2.1.matrix_mul h₂.1).add (h₁.2.2.1.matrix_mul h₂.2.1),
    h₁.2.2.1.matrix_mul h₂.2.2.1, fun θ ↦ ?_, fun θ ↦ ?_⟩ <;>
    rw [Matrix.det_mul] <;> exact mul_ne_zero (by grind) (by grind)

/-- Composition of restricted feedback transformations is restricted. -/
theorem IsRestrictedFeedback.mul {T₁ T₂ : P → Matrix (Fin n) (Fin n) 𝕜}
    {F₁ F₂ : P → Matrix (Fin m) (Fin n) 𝕜} {S₁ S₂ : P → Matrix (Fin m) (Fin m) 𝕜}
    (h₁ : IsRestrictedFeedback T₁ F₁ S₁) (h₂ : IsRestrictedFeedback T₂ F₂ S₂) :
    IsRestrictedFeedback (fun θ ↦ T₁ θ * T₂ θ) (fun θ ↦ F₁ θ * T₂ θ + S₁ θ * F₂ θ)
      (fun θ ↦ S₁ θ * S₂ θ) :=
  ⟨h₁.1.matrix_mul h₂.1, (h₁.2.1.matrix_mul h₂.1).add (h₁.2.2.1.matrix_mul h₂.2.1),
    h₁.2.2.1.matrix_mul h₂.2.2.1,
    fun θ ↦ by rw [Matrix.det_mul]; exact mul_ne_zero (h₁.2.2.2.1 θ) (h₂.2.2.2.1 θ),
    fun θ ↦ (h₁.2.2.2.2 θ).mul (h₂.2.2.2.2 θ)⟩

variable [ContinuousInv₀ 𝕜]

/-- The inverse triple `(T⁻¹, -S⁻¹ F T⁻¹, S⁻¹)` of a full feedback transformation is full. -/
theorem IsFullFeedback.inv {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsFullFeedback T F S) : IsFullFeedback (fun θ ↦ (T θ)⁻¹)
      (fun θ ↦ -((S θ)⁻¹ * F θ * (T θ)⁻¹)) (fun θ ↦ (S θ)⁻¹) := by
  have hTinv := continuous_inv_of_det_ne_zero h.1 h.2.2.2.1
  have hSinv := continuous_inv_of_det_ne_zero h.2.2.1 h.2.2.2.2
  refine ⟨hTinv, ((hSinv.matrix_mul h.2.1).matrix_mul hTinv).neg, hSinv,
    fun θ ↦ ?_, fun θ ↦ ?_⟩ <;>
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (by grind)

/-- The inverse triple `(T⁻¹, -S⁻¹ F T⁻¹, S⁻¹)` of a restricted feedback transformation is
restricted. -/
theorem IsRestrictedFeedback.inv {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsRestrictedFeedback T F S) : IsRestrictedFeedback (fun θ ↦ (T θ)⁻¹)
      (fun θ ↦ -((S θ)⁻¹ * F θ * (T θ)⁻¹)) (fun θ ↦ (S θ)⁻¹) :=
  ⟨h.isFullFeedback.inv.1, h.isFullFeedback.inv.2.1, h.isFullFeedback.inv.2.2.1,
    h.isFullFeedback.inv.2.2.2.1, fun θ ↦ (h.2.2.2.2 θ).inv⟩

end AlgebraicClosure

end Predicates

/-! ### 2. The full feedback group `FullFeedback` -/

/-- The **full feedback group** of continuous parameter-dependent triples `(T, F, S)` over `P`
with `T(θ) ∈ GLₙ(𝕜)` and `S(θ) ∈ GLₘ(𝕜)` everywhere. -/
def FullFeedback (P : Type*) [TopologicalSpace P] (n m : ℕ) (𝕜 : Type*)
    [Field 𝕜] [TopologicalSpace 𝕜] :=
  { g : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin m) (Fin n) 𝕜) ×
      C(P, Matrix (Fin m) (Fin m) 𝕜) // (∀ θ, (g.1 θ).det ≠ 0) ∧ (∀ θ, (g.2.2 θ).det ≠ 0) }

namespace FullFeedback

section Basic
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]

theorem fullFeedback_def : FullFeedback P n m 𝕜 =
    { g : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin m) (Fin n) 𝕜) ×
        C(P, Matrix (Fin m) (Fin m) 𝕜) //
      (∀ θ, (g.1 θ).det ≠ 0) ∧ (∀ θ, (g.2.2 θ).det ≠ 0) } := rfl

/-- State-transformation component `T` of a `FullFeedback` element. -/
def toT (g : FullFeedback P n m 𝕜) : P → Matrix (Fin n) (Fin n) 𝕜 := g.1.1
/-- State-feedback component `F` of a `FullFeedback` element. -/
def toF (g : FullFeedback P n m 𝕜) : P → Matrix (Fin m) (Fin n) 𝕜 := g.1.2.1
/-- Input-transformation component `S` of a `FullFeedback` element. -/
def toS (g : FullFeedback P n m 𝕜) : P → Matrix (Fin m) (Fin m) 𝕜 := g.1.2.2

/-- Construct a `FullFeedback` element from continuous matrix maps and determinant guards. -/
def mk (T : C(P, Matrix (Fin n) (Fin n) 𝕜)) (F : C(P, Matrix (Fin m) (Fin n) 𝕜))
    (S : C(P, Matrix (Fin m) (Fin m) 𝕜)) (hT : ∀ θ, (T θ).det ≠ 0)
    (hS : ∀ θ, (S θ).det ≠ 0) : FullFeedback P n m 𝕜 := ⟨(T, F, S), hT, hS⟩

/-- Construct a `FullFeedback` element from `Matrix.IsFullFeedback`. -/
def ofIsFullFeedback {T : P → Matrix (Fin n) (Fin n) 𝕜} {F : P → Matrix (Fin m) (Fin n) 𝕜}
    {S : P → Matrix (Fin m) (Fin m) 𝕜} (h : IsFullFeedback T F S) : FullFeedback P n m 𝕜 :=
  ⟨(⟨T, h.1⟩, ⟨F, h.2.1⟩, ⟨S, h.2.2.1⟩), h.2.2.2.1, h.2.2.2.2⟩

section Simps
variable {T : C(P, Matrix (Fin n) (Fin n) 𝕜)} {F : C(P, Matrix (Fin m) (Fin n) 𝕜)}
  {S : C(P, Matrix (Fin m) (Fin m) 𝕜)} {hT : ∀ θ, (T θ).det ≠ 0} {hS : ∀ θ, (S θ).det ≠ 0}
@[simp, grind =] theorem toT_mk (θ : P) : (mk T F S hT hS).toT θ = T θ := rfl
@[simp, grind =] theorem toF_mk (θ : P) : (mk T F S hT hS).toF θ = F θ := rfl
@[simp, grind =] theorem toS_mk (θ : P) : (mk T F S hT hS).toS θ = S θ := rfl
end Simps

section OfSimps
variable {T : P → Matrix (Fin n) (Fin n) 𝕜} {F : P → Matrix (Fin m) (Fin n) 𝕜}
  {S : P → Matrix (Fin m) (Fin m) 𝕜} (h : IsFullFeedback T F S)
@[simp, grind =] theorem toT_ofIsFullFeedback (θ : P) : (ofIsFullFeedback h).toT θ = T θ := rfl
@[simp, grind =] theorem toF_ofIsFullFeedback (θ : P) : (ofIsFullFeedback h).toF θ = F θ := rfl
@[simp, grind =] theorem toS_ofIsFullFeedback (θ : P) : (ofIsFullFeedback h).toS θ = S θ := rfl
end OfSimps

/-- Extensionality for `FullFeedback`. -/
@[ext] theorem ext {g₁ g₂ : FullFeedback P n m 𝕜}
    (hT : g₁.toT = g₂.toT) (hF : g₁.toF = g₂.toF) (hS : g₁.toS = g₂.toS) : g₁ = g₂ := by
  rcases g₁ with ⟨⟨T₁, F₁, S₁⟩, h₁⟩; rcases g₂ with ⟨⟨T₂, F₂, S₂⟩, h₂⟩
  obtain rfl : T₁ = T₂ := DFunLike.coe_injective hT
  obtain rfl : F₁ = F₂ := DFunLike.coe_injective hF
  obtain rfl : S₁ = S₂ := DFunLike.coe_injective hS; rfl

theorem continuous_toT (g : FullFeedback P n m 𝕜) : Continuous g.toT := g.1.1.continuous
theorem continuous_toF (g : FullFeedback P n m 𝕜) : Continuous g.toF := g.1.2.1.continuous
theorem continuous_toS (g : FullFeedback P n m 𝕜) : Continuous g.toS := g.1.2.2.continuous
theorem det_toT_ne_zero (g : FullFeedback P n m 𝕜) (θ : P) : (g.toT θ).det ≠ 0 := g.2.1 θ
theorem det_toS_ne_zero (g : FullFeedback P n m 𝕜) (θ : P) : (g.toS θ).det ≠ 0 := g.2.2 θ
theorem isUnit_det_toT (g : FullFeedback P n m 𝕜) (θ : P) : IsUnit (g.toT θ).det :=
  (g.det_toT_ne_zero θ).isUnit
theorem isUnit_det_toS (g : FullFeedback P n m 𝕜) (θ : P) : IsUnit (g.toS θ).det :=
  (g.det_toS_ne_zero θ).isUnit
theorem isFullFeedback (g : FullFeedback P n m 𝕜) : IsFullFeedback g.toT g.toF g.toS :=
  ⟨g.continuous_toT, g.continuous_toF, g.continuous_toS, g.det_toT_ne_zero, g.det_toS_ne_zero⟩

end Basic

section GroupStructure
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

/-- Group structure on `FullFeedback P n m 𝕜` with composition
`(T₁, F₁, S₁) * (T₂, F₂, S₂) = (T₁ T₂, F₁ T₂ + S₁ F₂, S₁ S₂)`, identity `(1, 0, 1)`, and
inverse `(T⁻¹, -S⁻¹ F T⁻¹, S⁻¹)`. -/
noncomputable instance instGroup : Group (FullFeedback P n m 𝕜) where
  one := ofIsFullFeedback isFullFeedback_one
  mul g₁ g₂ := ofIsFullFeedback (g₁.isFullFeedback.mul g₂.isFullFeedback)
  inv g := ofIsFullFeedback g.isFullFeedback.inv
  mul_assoc g₁ g₂ g₃ := by
    apply ext <;> funext θ
    · change g₁.toT θ * g₂.toT θ * g₃.toT θ = g₁.toT θ * (g₂.toT θ * g₃.toT θ)
      rw [Matrix.mul_assoc]
    · change (g₁.toF θ * g₂.toT θ + g₁.toS θ * g₂.toF θ) * g₃.toT θ +
          (g₁.toS θ * g₂.toS θ) * g₃.toF θ =
        g₁.toF θ * (g₂.toT θ * g₃.toT θ) + g₁.toS θ * (g₂.toF θ * g₃.toT θ + g₂.toS θ * g₃.toF θ)
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
        add_assoc]
    · change g₁.toS θ * g₂.toS θ * g₃.toS θ = g₁.toS θ * (g₂.toS θ * g₃.toS θ)
      rw [Matrix.mul_assoc]
  one_mul g := by
    apply ext <;> funext θ
    · change (1 : Matrix (Fin n) (Fin n) 𝕜) * g.toT θ = g.toT θ; rw [Matrix.one_mul]
    · change (0 : Matrix (Fin m) (Fin n) 𝕜) * g.toT θ +
          (1 : Matrix (Fin m) (Fin m) 𝕜) * g.toF θ = g.toF θ
      rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
    · change (1 : Matrix (Fin m) (Fin m) 𝕜) * g.toS θ = g.toS θ; rw [Matrix.one_mul]
  mul_one g := by
    apply ext <;> funext θ
    · change g.toT θ * (1 : Matrix (Fin n) (Fin n) 𝕜) = g.toT θ; rw [Matrix.mul_one]
    · change g.toF θ * (1 : Matrix (Fin n) (Fin n) 𝕜) +
          g.toS θ * (0 : Matrix (Fin m) (Fin n) 𝕜) = g.toF θ
      rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · change g.toS θ * (1 : Matrix (Fin m) (Fin m) 𝕜) = g.toS θ; rw [Matrix.mul_one]
  inv_mul_cancel g := by
    apply ext <;> funext θ
    · change (g.toT θ)⁻¹ * g.toT θ = 1; exact Matrix.nonsing_inv_mul _ (g.isUnit_det_toT θ)
    · change -((g.toS θ)⁻¹ * g.toF θ * (g.toT θ)⁻¹) * g.toT θ + (g.toS θ)⁻¹ * g.toF θ = 0
      rw [Matrix.neg_mul, Matrix.mul_assoc ((g.toS θ)⁻¹ * g.toF θ) (g.toT θ)⁻¹ (g.toT θ),
        Matrix.nonsing_inv_mul _ (g.isUnit_det_toT θ), Matrix.mul_one, neg_add_cancel]
    · change (g.toS θ)⁻¹ * g.toS θ = 1; exact Matrix.nonsing_inv_mul _ (g.isUnit_det_toS θ)

@[simp, grind =] theorem one_toT (θ : P) : (1 : FullFeedback P n m 𝕜).toT θ = 1 := rfl
@[simp, grind =] theorem one_toF (θ : P) : (1 : FullFeedback P n m 𝕜).toF θ = 0 := rfl
@[simp, grind =] theorem one_toS (θ : P) : (1 : FullFeedback P n m 𝕜).toS θ = 1 := rfl
@[simp, grind =] theorem mul_toT (g₁ g₂ : FullFeedback P n m 𝕜) (θ : P) :
    (g₁ * g₂).toT θ = g₁.toT θ * g₂.toT θ := rfl
@[simp, grind =] theorem mul_toF (g₁ g₂ : FullFeedback P n m 𝕜) (θ : P) :
    (g₁ * g₂).toF θ = g₁.toF θ * g₂.toT θ + g₁.toS θ * g₂.toF θ := rfl
@[simp, grind =] theorem mul_toS (g₁ g₂ : FullFeedback P n m 𝕜) (θ : P) :
    (g₁ * g₂).toS θ = g₁.toS θ * g₂.toS θ := rfl
@[simp, grind =] theorem inv_toT (g : FullFeedback P n m 𝕜) (θ : P) : g⁻¹.toT θ = (g.toT θ)⁻¹ := rfl
@[simp, grind =] theorem inv_toF (g : FullFeedback P n m 𝕜) (θ : P) :
    g⁻¹.toF θ = -((g.toS θ)⁻¹ * g.toF θ * (g.toT θ)⁻¹) := rfl
@[simp, grind =] theorem inv_toS (g : FullFeedback P n m 𝕜) (θ : P) : g⁻¹.toS θ = (g.toS θ)⁻¹ := rfl

end GroupStructure

end FullFeedback

/-! ### 3. The restricted feedback subgroup `RestrictedFeedback` -/

/-- The **restricted feedback subgroup** of `FullFeedback P n m 𝕜` where `S θ` is upper
unitriangular (`S θ ∈ U_m`) for all `θ : P`. -/
def restrictedFeedbackSubgroup (P : Type*) [TopologicalSpace P] (n m : ℕ) (𝕜 : Type*)
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] :
    Subgroup (FullFeedback P n m 𝕜) where
  carrier := { g | ∀ θ, (g.toS θ).IsUpperUnitriangular }
  one_mem' θ := by rw [FullFeedback.one_toS]; exact isUpperUnitriangular_one
  mul_mem' {g₁ g₂} h₁ h₂ θ := by rw [FullFeedback.mul_toS]; exact (h₁ θ).mul (h₂ θ)
  inv_mem' {g} h θ := by rw [FullFeedback.inv_toS]; exact (h θ).inv

@[simp, grind =]
theorem mem_restrictedFeedbackSubgroup {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    {g : FullFeedback P n m 𝕜} :
    g ∈ restrictedFeedbackSubgroup P n m 𝕜 ↔ ∀ θ, (g.toS θ).IsUpperUnitriangular := Iff.rfl

/-- The **restricted feedback group** `RestrictedFeedback P n m 𝕜` (`Subgroup.toGroup`). -/
abbrev RestrictedFeedback (P : Type*) [TopologicalSpace P] (n m : ℕ) (𝕜 : Type*)
    [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] :=
  restrictedFeedbackSubgroup P n m 𝕜

namespace RestrictedFeedback

variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

/-- State-transformation component `T` of a restricted feedback element. -/
def toT (g : RestrictedFeedback P n m 𝕜) : P → Matrix (Fin n) (Fin n) 𝕜 :=
  (g : FullFeedback P n m 𝕜).toT
/-- State-feedback component `F` of a restricted feedback element. -/
def toF (g : RestrictedFeedback P n m 𝕜) : P → Matrix (Fin m) (Fin n) 𝕜 :=
  (g : FullFeedback P n m 𝕜).toF
/-- Input-transformation component `S` of a restricted feedback element. -/
def toS (g : RestrictedFeedback P n m 𝕜) : P → Matrix (Fin m) (Fin m) 𝕜 :=
  (g : FullFeedback P n m 𝕜).toS

/-- Construct a `RestrictedFeedback` element from continuous maps with nonsingular `T` and
upper-unitriangular `S`. -/
def mk (T : C(P, Matrix (Fin n) (Fin n) 𝕜)) (F : C(P, Matrix (Fin m) (Fin n) 𝕜))
    (S : C(P, Matrix (Fin m) (Fin m) 𝕜)) (hT : ∀ θ, (T θ).det ≠ 0)
    (hS : ∀ θ, (S θ).IsUpperUnitriangular) : RestrictedFeedback P n m 𝕜 :=
  ⟨FullFeedback.mk T F S hT fun θ ↦ by rw [(hS θ).det_eq_one]; exact one_ne_zero, hS⟩

/-- Construct a `RestrictedFeedback` element from `Matrix.IsRestrictedFeedback`. -/
def ofIsRestrictedFeedback {T : P → Matrix (Fin n) (Fin n) 𝕜}
    {F : P → Matrix (Fin m) (Fin n) 𝕜} {S : P → Matrix (Fin m) (Fin m) 𝕜}
    (h : IsRestrictedFeedback T F S) : RestrictedFeedback P n m 𝕜 :=
  ⟨FullFeedback.ofIsFullFeedback h.isFullFeedback, h.2.2.2.2⟩

section MkSimps
variable {T : C(P, Matrix (Fin n) (Fin n) 𝕜)} {F : C(P, Matrix (Fin m) (Fin n) 𝕜)}
  {S : C(P, Matrix (Fin m) (Fin m) 𝕜)} {hT : ∀ θ, (T θ).det ≠ 0}
  {hS : ∀ θ, (S θ).IsUpperUnitriangular}
@[simp, grind =] theorem toT_mk (θ : P) : toT (mk T F S hT hS) θ = T θ := rfl
@[simp, grind =] theorem toF_mk (θ : P) : toF (mk T F S hT hS) θ = F θ := rfl
@[simp, grind =] theorem toS_mk (θ : P) : toS (mk T F S hT hS) θ = S θ := rfl
end MkSimps

section OfSimps
variable {T : P → Matrix (Fin n) (Fin n) 𝕜} {F : P → Matrix (Fin m) (Fin n) 𝕜}
  {S : P → Matrix (Fin m) (Fin m) 𝕜} (h : IsRestrictedFeedback T F S)
@[simp, grind =] theorem toT_ofIsRestrictedFeedback (θ : P) :
    toT (ofIsRestrictedFeedback h) θ = T θ := rfl
@[simp, grind =] theorem toF_ofIsRestrictedFeedback (θ : P) :
    toF (ofIsRestrictedFeedback h) θ = F θ := rfl
@[simp, grind =] theorem toS_ofIsRestrictedFeedback (θ : P) :
    toS (ofIsRestrictedFeedback h) θ = S θ := rfl
end OfSimps

/-- Extensionality for `RestrictedFeedback`. -/
@[ext] theorem ext {g₁ g₂ : RestrictedFeedback P n m 𝕜}
    (hT : toT g₁ = toT g₂) (hF : toF g₁ = toF g₂) (hS : toS g₁ = toS g₂) : g₁ = g₂ :=
  Subtype.ext (FullFeedback.ext hT hF hS)

/-- Upper unitriangularity of `toS g θ` for every `θ : P`. -/
theorem isUpperUnitriangular_toS (g : RestrictedFeedback P n m 𝕜) (θ : P) :
    (toS g θ).IsUpperUnitriangular := g.2 θ
theorem continuous_toT (g : RestrictedFeedback P n m 𝕜) : Continuous (toT g) :=
  (g : FullFeedback P n m 𝕜).continuous_toT
theorem continuous_toF (g : RestrictedFeedback P n m 𝕜) : Continuous (toF g) :=
  (g : FullFeedback P n m 𝕜).continuous_toF
theorem continuous_toS (g : RestrictedFeedback P n m 𝕜) : Continuous (toS g) :=
  (g : FullFeedback P n m 𝕜).continuous_toS
theorem det_toT_ne_zero (g : RestrictedFeedback P n m 𝕜) (θ : P) : (toT g θ).det ≠ 0 :=
  (g : FullFeedback P n m 𝕜).det_toT_ne_zero θ
theorem isUnit_det_toT (g : RestrictedFeedback P n m 𝕜) (θ : P) : IsUnit (toT g θ).det :=
  (g : FullFeedback P n m 𝕜).isUnit_det_toT θ
@[simp, grind =] theorem det_toS_eq_one (g : RestrictedFeedback P n m 𝕜) (θ : P) :
    (toS g θ).det = 1 := (isUpperUnitriangular_toS g θ).det_eq_one
theorem det_toS_ne_zero (g : RestrictedFeedback P n m 𝕜) (θ : P) : (toS g θ).det ≠ 0 :=
  (g : FullFeedback P n m 𝕜).det_toS_ne_zero θ
theorem isUnit_det_toS (g : RestrictedFeedback P n m 𝕜) (θ : P) : IsUnit (toS g θ).det :=
  (g : FullFeedback P n m 𝕜).isUnit_det_toS θ
theorem isRestrictedFeedback (g : RestrictedFeedback P n m 𝕜) :
    IsRestrictedFeedback (toT g) (toF g) (toS g) :=
  ⟨continuous_toT g, continuous_toF g, continuous_toS g,
    det_toT_ne_zero g, isUpperUnitriangular_toS g⟩

@[simp, grind =] theorem one_toT (θ : P) : toT (1 : RestrictedFeedback P n m 𝕜) θ = 1 := rfl
@[simp, grind =] theorem one_toF (θ : P) : toF (1 : RestrictedFeedback P n m 𝕜) θ = 0 := rfl
@[simp, grind =] theorem one_toS (θ : P) : toS (1 : RestrictedFeedback P n m 𝕜) θ = 1 := rfl
@[simp, grind =] theorem mul_toT (g₁ g₂ : RestrictedFeedback P n m 𝕜) (θ : P) :
    toT (g₁ * g₂) θ = toT g₁ θ * toT g₂ θ := rfl
@[simp, grind =] theorem mul_toF (g₁ g₂ : RestrictedFeedback P n m 𝕜) (θ : P) :
    toF (g₁ * g₂) θ = toF g₁ θ * toT g₂ θ + toS g₁ θ * toF g₂ θ := rfl
@[simp, grind =] theorem mul_toS (g₁ g₂ : RestrictedFeedback P n m 𝕜) (θ : P) :
    toS (g₁ * g₂) θ = toS g₁ θ * toS g₂ θ := rfl
@[simp, grind =] theorem inv_toT (g : RestrictedFeedback P n m 𝕜) (θ : P) :
    toT g⁻¹ θ = (toT g θ)⁻¹ := rfl
@[simp, grind =] theorem inv_toF (g : RestrictedFeedback P n m 𝕜) (θ : P) :
    toF g⁻¹ θ = -((toS g θ)⁻¹ * toF g θ * (toT g θ)⁻¹) := rfl
@[simp, grind =] theorem inv_toS (g : RestrictedFeedback P n m 𝕜) (θ : P) :
    toS g⁻¹ θ = (toS g θ)⁻¹ := rfl

end RestrictedFeedback

/-! ### 4. Group action on continuous matrix pairs -/

section Action
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

private lemma matrix_feedback_mul_step {R : Type*} [CommRing R] {n m : ℕ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) R) (F₁ F₂ : Matrix (Fin m) (Fin n) R)
    (S₁ S₂ : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) (hT₂ : T₂ * T₂⁻¹ = 1) (hS₁ : S₁⁻¹ * S₁ = 1) :
    (T₁ * T₂) * (A - B * (S₂⁻¹ * S₁⁻¹) * (F₁ * T₂ + S₁ * F₂)) * (T₂⁻¹ * T₁⁻¹) =
      T₁ * (T₂ * (A - B * S₂⁻¹ * F₂) * T₂⁻¹ - (T₂ * B * S₂⁻¹) * S₁⁻¹ * F₁) * T₁⁻¹ := by
  have h1 : B * (S₂⁻¹ * S₁⁻¹) * (F₁ * T₂ + S₁ * F₂) =
      B * S₂⁻¹ * S₁⁻¹ * F₁ * T₂ + B * S₂⁻¹ * F₂ := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc B S₂⁻¹ S₁⁻¹,
      Matrix.mul_assoc (B * S₂⁻¹) S₁⁻¹ (S₁ * F₂), ← Matrix.mul_assoc S₁⁻¹ S₁ F₂, hS₁,
      Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have h2 : A - (B * S₂⁻¹ * S₁⁻¹ * F₁ * T₂ + B * S₂⁻¹ * F₂) =
      (A - B * S₂⁻¹ * F₂) - B * S₂⁻¹ * S₁⁻¹ * F₁ * T₂ := by rw [sub_add_eq_sub_sub, sub_right_comm]
  have h3 : T₂ * (B * S₂⁻¹ * S₁⁻¹ * F₁ * T₂) * T₂⁻¹ = (T₂ * B * S₂⁻¹) * S₁⁻¹ * F₁ := by
    calc T₂ * (B * S₂⁻¹ * S₁⁻¹ * F₁ * T₂) * T₂⁻¹
        = (T₂ * (B * S₂⁻¹ * S₁⁻¹ * F₁)) * (T₂ * T₂⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (T₂ * B * S₂⁻¹) * S₁⁻¹ * F₁ := by rw [hT₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconj (X : Matrix (Fin n) (Fin n) R) :
      (T₁ * T₂) * X * (T₂⁻¹ * T₁⁻¹) = T₁ * (T₂ * X * T₂⁻¹) * T₁⁻¹ := by simp only [Matrix.mul_assoc]
  rw [h1, h2, hconj, Matrix.mul_sub, Matrix.sub_mul, h3]

/-- Left group action of `FullFeedback P n m 𝕜` on continuous control pairs `(A, B)`:
`(T, F, S) • (A, B) = (T (A - B S⁻¹ F) T⁻¹, T B S⁻¹)`.
`RestrictedFeedback P n m 𝕜` inherits this `MulAction` via `Subgroup`. -/
noncomputable instance FullFeedback.instMulActionProdContinuousMap :
    MulAction (FullFeedback P n m 𝕜)
      (C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜)) where
  smul g sys :=
    let hTinv := continuous_inv_of_det_ne_zero g.continuous_toT g.det_toT_ne_zero
    let hSinv := continuous_inv_of_det_ne_zero g.continuous_toS g.det_toS_ne_zero
    (⟨fun θ ↦ g.toT θ * (sys.1 θ - sys.2 θ * (g.toS θ)⁻¹ * g.toF θ) * (g.toT θ)⁻¹,
        (g.continuous_toT.matrix_mul
          (sys.1.continuous.sub ((sys.2.continuous.matrix_mul hSinv).matrix_mul g.continuous_toF))
          ).matrix_mul hTinv⟩,
      ⟨fun θ ↦ g.toT θ * sys.2 θ * (g.toS θ)⁻¹,
        (g.continuous_toT.matrix_mul sys.2.continuous).matrix_mul hSinv⟩)
  one_smul sys := by
    refine Prod.ext (DFunLike.coe_injective (funext fun θ ↦ ?_))
      (DFunLike.coe_injective (funext fun θ ↦ ?_))
    · change (1 : Matrix (Fin n) (Fin n) 𝕜) *
          (sys.1 θ - sys.2 θ * (1 : Matrix (Fin m) (Fin m) 𝕜)⁻¹ *
            (0 : Matrix (Fin m) (Fin n) 𝕜)) * (1 : Matrix (Fin n) (Fin n) 𝕜)⁻¹ = sys.1 θ; simp
    · change (1 : Matrix (Fin n) (Fin n) 𝕜) * sys.2 θ *
          (1 : Matrix (Fin m) (Fin m) 𝕜)⁻¹ = sys.2 θ; simp
  mul_smul g₁ g₂ sys := by
    refine Prod.ext (DFunLike.coe_injective (funext fun θ ↦ ?_))
      (DFunLike.coe_injective (funext fun θ ↦ ?_))
    · change (g₁ * g₂).toT θ * (sys.1 θ - sys.2 θ * ((g₁ * g₂).toS θ)⁻¹ * (g₁ * g₂).toF θ) *
          ((g₁ * g₂).toT θ)⁻¹ =
        g₁.toT θ * ((g₂.toT θ * (sys.1 θ - sys.2 θ * (g₂.toS θ)⁻¹ * g₂.toF θ) * (g₂.toT θ)⁻¹) -
          (g₂.toT θ * sys.2 θ * (g₂.toS θ)⁻¹) * (g₁.toS θ)⁻¹ * g₁.toF θ) * (g₁.toT θ)⁻¹
      simp only [FullFeedback.mul_toT, FullFeedback.mul_toF, FullFeedback.mul_toS,
        Matrix.mul_inv_rev]
      exact matrix_feedback_mul_step (g₁.toT θ) (g₂.toT θ) (g₁.toF θ) (g₂.toF θ)
        (g₁.toS θ) (g₂.toS θ) (sys.1 θ) (sys.2 θ)
        (Matrix.mul_nonsing_inv _ (g₂.isUnit_det_toT θ))
        (Matrix.nonsing_inv_mul _ (g₁.isUnit_det_toS θ))
    · change (g₁ * g₂).toT θ * sys.2 θ * ((g₁ * g₂).toS θ)⁻¹ =
        g₁.toT θ * (g₂.toT θ * sys.2 θ * (g₂.toS θ)⁻¹) * (g₁.toS θ)⁻¹
      simp only [FullFeedback.mul_toT, FullFeedback.mul_toS, Matrix.mul_inv_rev, Matrix.mul_assoc]

@[simp, grind =] theorem FullFeedback.smul_fst_apply (g : FullFeedback P n m 𝕜)
    (sys : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    (g • sys).1 θ = g.toT θ * (sys.1 θ - sys.2 θ * (g.toS θ)⁻¹ * g.toF θ) * (g.toT θ)⁻¹ := rfl
@[simp, grind =] theorem FullFeedback.smul_snd_apply (g : FullFeedback P n m 𝕜)
    (sys : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    (g • sys).2 θ = g.toT θ * sys.2 θ * (g.toS θ)⁻¹ := rfl
theorem RestrictedFeedback.smul_fst_apply (g : RestrictedFeedback P n m 𝕜)
    (sys : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    (g • sys).1 θ = toT g θ * (sys.1 θ - sys.2 θ * (toS g θ)⁻¹ * toF g θ) * (toT g θ)⁻¹ := rfl
theorem RestrictedFeedback.smul_snd_apply (g : RestrictedFeedback P n m 𝕜)
    (sys : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    (g • sys).2 θ = toT g θ * sys.2 θ * (toS g θ)⁻¹ := rfl

end Action

/-! ### 5. Feedback equivalence relations and Fuhrmann–Helmke characterization -/

section Equivalence

private lemma feedback_smul_eq_iff_fh {P : Type*} {n m : ℕ} {𝕜 : Type*} [Field 𝕜]
    {T : P → Matrix (Fin n) (Fin n) 𝕜} {F : P → Matrix (Fin m) (Fin n) 𝕜}
    {S : P → Matrix (Fin m) (Fin m) 𝕜} (hT : ∀ θ, IsUnit (T θ).det)
    (hS : ∀ θ, IsUnit (S θ).det) (A₁ A₂ : P → Matrix (Fin n) (Fin n) 𝕜)
    (B₁ B₂ : P → Matrix (Fin n) (Fin m) 𝕜) :
    ((∀ θ, T θ * (A₁ θ - B₁ θ * (S θ)⁻¹ * F θ) * (T θ)⁻¹ = A₂ θ) ∧
        (∀ θ, T θ * B₁ θ * (S θ)⁻¹ = B₂ θ)) ↔
      (∀ θ, T θ * A₁ θ - A₂ θ * T θ = B₂ θ * F θ) ∧ (∀ θ, T θ * B₁ θ = B₂ θ * S θ) := by
  constructor
  · rintro ⟨hA, hB⟩; refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
    · have hAθ := congrArg (· * T θ) (hA θ)
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hT θ), Matrix.mul_one, Matrix.mul_sub,
        ← Matrix.mul_assoc (T θ) (B₁ θ * (S θ)⁻¹) (F θ),
        ← Matrix.mul_assoc (T θ) (B₁ θ) (S θ)⁻¹, hB θ] at hAθ
      have hadd := eq_add_of_sub_eq hAθ
      rw [add_comm] at hadd; exact sub_eq_of_eq_add hadd
    · have hBθ := congrArg (· * S θ) (hB θ)
      rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hS θ), Matrix.mul_one] at hBθ
  · rintro ⟨hA, hB⟩
    have hBinv : ∀ θ, T θ * B₁ θ * (S θ)⁻¹ = B₂ θ := fun θ ↦ by
      rw [hB θ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hS θ), Matrix.mul_one]
    refine ⟨fun θ ↦ ?_, hBinv⟩
    have hsub : T θ * A₁ θ - B₂ θ * F θ = A₂ θ * T θ := by
      have hθ := hA θ; rw [sub_eq_iff_eq_add] at hθ ⊢; rw [hθ, add_comm]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (T θ) (B₁ θ * (S θ)⁻¹) (F θ),
      ← Matrix.mul_assoc (T θ) (B₁ θ) (S θ)⁻¹, hBinv θ, hsub, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hT θ), Matrix.mul_one]

variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

/-- Two continuous pairs `(A₁, B₁)` and `(A₂, B₂)` are **full feedback equivalent** on `P` if
some `g : FullFeedback P n m 𝕜` satisfies `g • (A₁, B₁) = (A₂, B₂)`. -/
def FullFeedbackEquiv (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) : Prop :=
  ∃ g : FullFeedback P n m 𝕜, g • (A₁, B₁) = (A₂, B₂)

/-- Two continuous pairs `(A₁, B₁)` and `(A₂, B₂)` are **restricted feedback equivalent** on `P`
(`~_P`) if some `g : RestrictedFeedback P n m 𝕜` satisfies `g • (A₁, B₁) = (A₂, B₂)`. -/
def RestrictedFeedbackEquiv (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) : Prop :=
  ∃ g : RestrictedFeedback P n m 𝕜, g • (A₁, B₁) = (A₂, B₂)

theorem fullFeedbackEquiv_def (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) :
    FullFeedbackEquiv A₁ B₁ A₂ B₂ = (∃ g : FullFeedback P n m 𝕜, g • (A₁, B₁) = (A₂, B₂)) := rfl

theorem restrictedFeedbackEquiv_def (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) :
    RestrictedFeedbackEquiv A₁ B₁ A₂ B₂ =
      (∃ g : RestrictedFeedback P n m 𝕜, g • (A₁, B₁) = (A₂, B₂)) := rfl

theorem fullFeedbackEquiv_refl (A : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) : FullFeedbackEquiv A B A B := ⟨1, one_smul _ _⟩
theorem fullFeedbackEquiv_symm {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : FullFeedbackEquiv A₁ B₁ A₂ B₂) :
    FullFeedbackEquiv A₂ B₂ A₁ B₁ := by
  obtain ⟨g, hg⟩ := h; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
theorem fullFeedbackEquiv_trans {A₁ A₂ A₃ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ B₃ : C(P, Matrix (Fin n) (Fin m) 𝕜)}
    (h₁₂ : FullFeedbackEquiv A₁ B₁ A₂ B₂) (h₂₃ : FullFeedbackEquiv A₂ B₂ A₃ B₃) :
    FullFeedbackEquiv A₁ B₁ A₃ B₃ := by
  obtain ⟨g₁, hg₁⟩ := h₁₂; obtain ⟨g₂, hg₂⟩ := h₂₃; exact ⟨g₂ * g₁, by rw [mul_smul, hg₁, hg₂]⟩

/-- `FullFeedbackEquiv` is an equivalence relation on continuous pairs `(A, B)`. -/
theorem equivalence_fullFeedbackEquiv :
    Equivalence (fun p q : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜) ↦
      FullFeedbackEquiv p.1 p.2 q.1 q.2) :=
  ⟨fun p ↦ fullFeedbackEquiv_refl p.1 p.2,
    fun h ↦ fullFeedbackEquiv_symm h, fun h₁₂ h₂₃ ↦ fullFeedbackEquiv_trans h₁₂ h₂₃⟩

theorem restrictedFeedbackEquiv_refl (A : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) : RestrictedFeedbackEquiv A B A B := ⟨1, one_smul _ _⟩
theorem restrictedFeedbackEquiv_symm {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : RestrictedFeedbackEquiv A₁ B₁ A₂ B₂) :
    RestrictedFeedbackEquiv A₂ B₂ A₁ B₁ := by
  obtain ⟨g, hg⟩ := h; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
theorem restrictedFeedbackEquiv_trans {A₁ A₂ A₃ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ B₃ : C(P, Matrix (Fin n) (Fin m) 𝕜)}
    (h₁₂ : RestrictedFeedbackEquiv A₁ B₁ A₂ B₂) (h₂₃ : RestrictedFeedbackEquiv A₂ B₂ A₃ B₃) :
    RestrictedFeedbackEquiv A₁ B₁ A₃ B₃ := by
  obtain ⟨g₁, hg₁⟩ := h₁₂; obtain ⟨g₂, hg₂⟩ := h₂₃; exact ⟨g₂ * g₁, by rw [mul_smul, hg₁, hg₂]⟩

/-- `RestrictedFeedbackEquiv` is an equivalence relation on continuous pairs `(A, B)`. -/
theorem equivalence_restrictedFeedbackEquiv :
    Equivalence (fun p q : C(P, Matrix (Fin n) (Fin n) 𝕜) × C(P, Matrix (Fin n) (Fin m) 𝕜) ↦
      RestrictedFeedbackEquiv p.1 p.2 q.1 q.2) :=
  ⟨fun p ↦ restrictedFeedbackEquiv_refl p.1 p.2,
    fun h ↦ restrictedFeedbackEquiv_symm h, fun h₁₂ h₂₃ ↦ restrictedFeedbackEquiv_trans h₁₂ h₂₃⟩

/-- Restricted feedback equivalence implies full feedback equivalence. -/
theorem RestrictedFeedbackEquiv.fullFeedbackEquiv {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : RestrictedFeedbackEquiv A₁ B₁ A₂ B₂) :
    FullFeedbackEquiv A₁ B₁ A₂ B₂ := by obtain ⟨g, hg⟩ := h; exact ⟨g, hg⟩

private lemma feedback_smul_eq_iff_pair {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (g : FullFeedback P n m 𝕜) :
    g • (A₁, B₁) = (A₂, B₂) ↔
      (∀ θ, g.toT θ * A₁ θ - A₂ θ * g.toT θ = B₂ θ * g.toF θ) ∧
        (∀ θ, g.toT θ * B₁ θ = B₂ θ * g.toS θ) := by
  have hfh := feedback_smul_eq_iff_fh (F := g.toF) g.isUnit_det_toT g.isUnit_det_toS A₁ A₂ B₁ B₂
  refine ⟨fun hg ↦ hfh.mp ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  · simpa [FullFeedback.smul_fst_apply] using DFunLike.congr_fun (congrArg Prod.fst hg) θ
  · simpa [FullFeedback.smul_snd_apply] using DFunLike.congr_fun (congrArg Prod.snd hg) θ
  · have hAB := hfh.mpr ⟨hA, hB⟩
    refine Prod.ext (DFunLike.coe_injective (funext fun θ ↦ ?_))
      (DFunLike.coe_injective (funext fun θ ↦ ?_))
    · simpa [FullFeedback.smul_fst_apply] using hAB.1 θ
    · simpa [FullFeedback.smul_snd_apply] using hAB.2 θ

/-- Intertwining equation characterization of `FullFeedbackEquiv`. -/
theorem fullFeedbackEquiv_iff_eq (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) :
    FullFeedbackEquiv A₁ B₁ A₂ B₂ ↔ ∃ T F S, IsFullFeedback T F S ∧
      (∀ θ, T θ * A₁ θ - A₂ θ * T θ = B₂ θ * F θ) ∧ (∀ θ, T θ * B₁ θ = B₂ θ * S θ) :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g.toT, g.toF, g.toS, g.isFullFeedback, (feedback_smul_eq_iff_pair g).mp hg⟩,
   fun ⟨_, _, _, hTFS, hA, hB⟩ ↦
    ⟨FullFeedback.ofIsFullFeedback hTFS, (feedback_smul_eq_iff_pair _).mpr ⟨hA, hB⟩⟩⟩

/-- Intertwining equation characterization of `RestrictedFeedbackEquiv`: `(A₁, B₁) ~_P (A₂, B₂)`
iff there exists a restricted feedback transformation `(T, F, S)` satisfying
`T A₁ - A₂ T = B₂ F` and `T B₁ = B₂ S` everywhere on `P`. -/
theorem restrictedFeedbackEquiv_iff_eq (A₁ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₁ : C(P, Matrix (Fin n) (Fin m) 𝕜)) (A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)) :
    RestrictedFeedbackEquiv A₁ B₁ A₂ B₂ ↔ ∃ T F S, IsRestrictedFeedback T F S ∧
      (∀ θ, T θ * A₁ θ - A₂ θ * T θ = B₂ θ * F θ) ∧ (∀ θ, T θ * B₁ θ = B₂ θ * S θ) :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨RestrictedFeedback.toT g, RestrictedFeedback.toF g, RestrictedFeedback.toS g,
      RestrictedFeedback.isRestrictedFeedback g,
      (feedback_smul_eq_iff_pair (g : FullFeedback P n m 𝕜)).mp hg⟩,
   fun ⟨_, _, _, hTFS, hA, hB⟩ ↦ ⟨RestrictedFeedback.ofIsRestrictedFeedback hTFS,
    (feedback_smul_eq_iff_pair (RestrictedFeedback.ofIsRestrictedFeedback hTFS :
      FullFeedback P n m 𝕜)).mpr ⟨hA, hB⟩⟩⟩

end Equivalence

/-! ### 6. Kronecker invariance, controllability invariance, and Lemma 1 -/

section InvarianceAndContinuity

section Invariance
variable {P : Type*} [TopologicalSpace P] {n m : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

/-- Pointwise invariance of `Matrix.kroneckerIndices` under the `RestrictedFeedback` action. -/
theorem kroneckerIndices_smul_restrictedFeedback (g : RestrictedFeedback P n m 𝕜)
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    kroneckerIndices ((g • (A, B)).1 θ) ((g • (A, B)).2 θ) = kroneckerIndices (A θ) (B θ) := by
  rw [RestrictedFeedback.smul_fst_apply, RestrictedFeedback.smul_snd_apply]
  exact kroneckerIndices_conj_sub_mul_inv_mul (A θ) (B θ)
    (RestrictedFeedback.isUnit_det_toT g θ) (RestrictedFeedback.isUnit_det_toS g θ)
    (RestrictedFeedback.isUpperUnitriangular_toS g θ).isUpperTriangular
    (RestrictedFeedback.toF g θ)

/-- Pointwise invariance of `Matrix.kroneckerIndices` in the `+ B F` sign convention. -/
theorem kroneckerIndices_conj_add_mul_restrictedFeedback (g : RestrictedFeedback P n m 𝕜)
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    kroneckerIndices (RestrictedFeedback.toT g θ * (A θ + B θ * RestrictedFeedback.toF g θ) *
      (RestrictedFeedback.toT g θ)⁻¹)
      (RestrictedFeedback.toT g θ * B θ * (RestrictedFeedback.toS g θ)⁻¹) =
      kroneckerIndices (A θ) (B θ) :=
  kroneckerIndices_conj_add_mul (A θ) (B θ)
    (RestrictedFeedback.isUnit_det_toT g θ) (RestrictedFeedback.isUnit_det_toS g θ)
    (RestrictedFeedback.isUpperUnitriangular_toS g θ).isUpperTriangular
    (RestrictedFeedback.toF g θ)

/-- Restricted feedback equivalent continuous pairs have identical pointwise Kronecker indices. -/
theorem kroneckerIndices_eq_of_restrictedFeedbackEquiv {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : RestrictedFeedbackEquiv A₁ B₁ A₂ B₂) (θ : P) :
    kroneckerIndices (A₁ θ) (B₁ θ) = kroneckerIndices (A₂ θ) (B₂ θ) := by
  obtain ⟨g, hg⟩ := h; rw [← kroneckerIndices_smul_restrictedFeedback g A₁ B₁ θ, hg]

private lemma isControllable_conj_of_isUnit {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    {T : Matrix (Fin n) (Fin n) K} (hT : IsUnit T.det) :
    IsControllable (T * A * T⁻¹) (T * B) ↔ IsControllable A B := by
  rw [← sum_hermiteIndices_eq_iff_isControllable, hermiteIndices_conj A B hT,
    sum_hermiteIndices_eq_iff_isControllable]

private lemma reachableSubmodule_mul_right_le {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (W : Matrix (Fin m) (Fin m) R) :
    reachableSubmodule A (B * W) ≤ reachableSubmodule A B := by
  rw [reachableSubmodule_def]; refine iSup_le fun k ↦ ?_; rintro _ ⟨v, rfl⟩
  change (A ^ k * (B * W)) *ᵥ v ∈ reachableSubmodule A B
  rw [← Matrix.mul_assoc, ← mulVec_mulVec]; exact pow_mul_mulVec_mem_reachableSubmodule A B k _

private lemma isControllable_mul_right_of_isUnit {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    {S : Matrix (Fin m) (Fin m) R} (hS : IsUnit S.det) :
    IsControllable A (B * S) ↔ IsControllable A B := by
  have hsub : reachableSubmodule A (B * S) = reachableSubmodule A B := by
    refine le_antisymm (reachableSubmodule_mul_right_le A B S) ?_
    have hback := reachableSubmodule_mul_right_le A (B * S) S⁻¹
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS, Matrix.mul_one] at hback
  rw [isControllable_iff, isControllable_iff, hsub]

/-- Pointwise invariance of `Matrix.IsControllable` under the `FullFeedback` action. -/
theorem isControllable_smul_fullFeedback_iff (g : FullFeedback P n m 𝕜)
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    IsControllable ((g • (A, B)).1 θ) ((g • (A, B)).2 θ) ↔ IsControllable (A θ) (B θ) := by
  rw [FullFeedback.smul_fst_apply, FullFeedback.smul_snd_apply]; dsimp only
  rw [Matrix.mul_assoc (g.toT θ) (B θ) (g.toS θ)⁻¹,
    isControllable_conj_of_isUnit _ _ (g.isUnit_det_toT θ),
    show A θ - B θ * (g.toS θ)⁻¹ * g.toF θ = A θ + (B θ * (g.toS θ)⁻¹) * (-g.toF θ) by
      rw [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc],
    isControllable_add_mul_iff,
    isControllable_mul_right_of_isUnit _ _ (Matrix.isUnit_nonsing_inv_det _ (g.isUnit_det_toS θ))]

/-- Pointwise invariance of `Matrix.IsControllable` under the `RestrictedFeedback` action. -/
theorem isControllable_smul_restrictedFeedback_iff (g : RestrictedFeedback P n m 𝕜)
    (A : C(P, Matrix (Fin n) (Fin n) 𝕜)) (B : C(P, Matrix (Fin n) (Fin m) 𝕜)) (θ : P) :
    IsControllable ((g • (A, B)).1 θ) ((g • (A, B)).2 θ) ↔ IsControllable (A θ) (B θ) :=
  isControllable_smul_fullFeedback_iff (g : FullFeedback P n m 𝕜) A B θ

/-- Full feedback equivalent continuous pairs share pointwise controllability. -/
theorem isControllable_iff_of_fullFeedbackEquiv {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : FullFeedbackEquiv A₁ B₁ A₂ B₂) (θ : P) :
    IsControllable (A₁ θ) (B₁ θ) ↔ IsControllable (A₂ θ) (B₂ θ) := by
  obtain ⟨g, hg⟩ := h; rw [← isControllable_smul_fullFeedback_iff g A₁ B₁ θ, hg]

/-- Restricted feedback equivalent continuous pairs share pointwise controllability. -/
theorem isControllable_iff_of_restrictedFeedbackEquiv {A₁ A₂ : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    {B₁ B₂ : C(P, Matrix (Fin n) (Fin m) 𝕜)} (h : RestrictedFeedbackEquiv A₁ B₁ A₂ B₂) (θ : P) :
    IsControllable (A₁ θ) (B₁ θ) ↔ IsControllable (A₂ θ) (B₂ θ) :=
  isControllable_iff_of_fullFeedbackEquiv h.fullFeedbackEquiv θ

end Invariance

section FundamentalLemma
variable {P : Type*} [TopologicalSpace P] {n : ℕ} {𝕜 : Type*}
  [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]

/-- **Continuous matrix inverse map**: packages `θ ↦ (T θ)⁻¹` in `C(P, Mₙ(𝕜))`. -/
noncomputable def continuousMapInv (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) : C(P, Matrix (Fin n) (Fin n) 𝕜) :=
  ⟨fun θ ↦ (T θ)⁻¹, continuous_inv_of_det_ne_zero T.continuous hdet⟩

theorem continuousMapInv_def (T : C(P, Matrix (Fin n) (Fin n) 𝕜)) (hdet : ∀ θ, (T θ).det ≠ 0) :
    (continuousMapInv T hdet : P → Matrix (Fin n) (Fin n) 𝕜) = fun θ ↦ (T θ)⁻¹ := rfl
@[simp, grind =] theorem continuousMapInv_apply (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) (θ : P) : continuousMapInv T hdet θ = (T θ)⁻¹ := rfl

/-- **Continuous moving-basis coordinate map**: packages `θ ↦ (T θ)⁻¹ *ᵥ v θ`. -/
noncomputable def continuousCoords (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) (v : C(P, Fin n → 𝕜)) : C(P, Fin n → 𝕜) :=
  ⟨fun θ ↦ (T θ)⁻¹ *ᵥ v θ, (continuous_solve_of_det_ne_zero T.continuous v.continuous hdet).1⟩

theorem continuousCoords_def (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) (v : C(P, Fin n → 𝕜)) :
    (continuousCoords T hdet v : P → Fin n → 𝕜) = fun θ ↦ (T θ)⁻¹ *ᵥ v θ := rfl
@[simp, grind =] theorem continuousCoords_apply (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) (v : C(P, Fin n → 𝕜)) (θ : P) :
    continuousCoords T hdet v θ = (T θ)⁻¹ *ᵥ v θ := rfl

/-- Basis expansion identity for `continuousCoords`. -/
theorem sum_smul_col_continuousCoords (T : C(P, Matrix (Fin n) (Fin n) 𝕜))
    (hdet : ∀ θ, (T θ).det ≠ 0) (v : C(P, Fin n → 𝕜)) (θ : P) :
    ∑ j : Fin n, continuousCoords T hdet v θ j • (T θ).col j = v θ :=
  (continuous_solve_of_det_ne_zero T.continuous v.continuous hdet).2.2.1 θ

/-- Pointwise uniqueness of basis coordinates for `continuousCoords`. -/
theorem eq_continuousCoords_of_sum_smul_col {T : C(P, Matrix (Fin n) (Fin n) 𝕜)}
    (hdet : ∀ θ, (T θ).det ≠ 0) {v : C(P, Fin n → 𝕜)} {θ : P} {β : Fin n → 𝕜}
    (hβ : ∑ j : Fin n, β j • (T θ).col j = v θ) : β = continuousCoords T hdet v θ := by
  refine (continuous_solve_of_det_ne_zero T.continuous v.continuous hdet).2.2.2 θ β ?_
  calc T θ *ᵥ β = ∑ j : Fin n, β j • (T θ).col j := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = v θ := hβ

/-- **Continuous matrix inversion on a planar Jordan arc**: continuous inversion with compact image
on `K`. -/
theorem continuous_inv_of_isJordanArc {K : Set ℂ} (hK : Complex.IsJordanArc K) {n : ℕ}
    {T : K → Matrix (Fin n) (Fin n) ℂ} (hT : Continuous T) (hdet : ∀ θ, (T θ).det ≠ 0) :
    Continuous (fun θ ↦ (T θ)⁻¹) ∧ IsCompact (Set.range fun θ ↦ (T θ)⁻¹) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hcont := continuous_inv_of_det_ne_zero hT hdet; exact ⟨hcont, isCompact_range hcont⟩

/-- **Continuous moving-basis coordinates on a planar Jordan arc**: continuous moving-basis
coordinates with compact image, basis expansion, and uniqueness on `K`. -/
theorem continuous_solve_of_isJordanArc {K : Set ℂ} (hK : Complex.IsJordanArc K) {n : ℕ}
    {T : K → Matrix (Fin n) (Fin n) ℂ} {v : K → Fin n → ℂ}
    (hT : Continuous T) (hv : Continuous v) (hdet : ∀ θ, (T θ).det ≠ 0) :
    Continuous (fun θ ↦ (T θ)⁻¹ *ᵥ v θ) ∧ IsCompact (Set.range fun θ ↦ (T θ)⁻¹ *ᵥ v θ) ∧
      (∀ θ, T θ *ᵥ ((T θ)⁻¹ *ᵥ v θ) = v θ) ∧
      (∀ θ, ∑ j : Fin n, ((T θ)⁻¹ *ᵥ v θ) j • (T θ).col j = v θ) ∧
      (∀ θ (β : Fin n → ℂ), T θ *ᵥ β = v θ → β = (T θ)⁻¹ *ᵥ v θ) := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨hcont, hsol, hsum, huniq⟩ := continuous_solve_of_det_ne_zero hT hv hdet
  exact ⟨hcont, isCompact_range hcont, hsol, hsum, huniq⟩

end FundamentalLemma

end InvarianceAndContinuity

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma kroneckerIndices_shift_fin_two {𝕜 : Type*} [Field 𝕜] (t : 𝕜) :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then t else 0
    kroneckerIndices A B = ![2, 0] := by
  intro A B
  have hAB0 : A ^ 1 *ᵥ B.col 0 = Pi.single 1 (1 : 𝕜) := by
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct]
  have hpiv10 : IsKroneckerPivot A B 1 0 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]
    dsimp only [ofLex_toLex, Fin.val_one]; rw [hAB0]; intro hmem
    have hzero : ∀ w ∈ Submodule.span 𝕜
        ((fun p : Lex (Fin 2 × Fin 2) ↦ A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) ''
          {q | q < toLex (1, 0)}), (w : Fin 2 → 𝕜) 1 = 0 := by
      intro w hw; refine Submodule.span_induction ?_ rfl
        (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ hx ↦ by simp [hx]) hw
      rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
      have hq1 : (ofLex q).1 = 0 := by
        rcases hq with h1 | ⟨_, h2⟩
        · exact Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h1))
        · exact absurd h2 (Fin.not_lt_zero _)
      dsimp only; rw [hq1]; generalize (ofLex q).2 = j
      fin_cases j <;> simp [B, Matrix.mulVec, dotProduct]
    have h1 := hzero (Pi.single 1 1) hmem; simp at h1
  have hk0_ge : 2 ≤ kroneckerIndices A B 0 := (isKroneckerPivot_iff_val_lt A B 1 0).mp hpiv10
  have hsum_le : kroneckerIndices A B 0 + kroneckerIndices A B 1 ≤ 2 := by
    have h := sum_kroneckerIndices_eq_controllabilityRank A B; rw [Fin.sum_univ_two] at h
    have hle := controllabilityRank_le A B; rw [Fintype.card_fin] at hle; omega
  ext j; fin_cases j <;> simp <;> omega

private lemma fin_two_unitriangular_of_entry {𝕜 : Type*} [Ring 𝕜] (x : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : 𝕜) else if i = 0 ∧ j = 1 then x else 0).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]; refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  fin_cases i <;> fin_cases j <;> simp_all

private lemma fin_two_unitriangular_det_ne_zero {𝕜 : Type*} [Field 𝕜] (x : 𝕜) :
    (Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : 𝕜) else if i = 0 ∧ j = 1 then x else 0).det ≠ 0 := by
  rw [(fin_two_unitriangular_of_entry x).det_eq_one]; exact one_ne_zero

private def contFinTwoMat (P 𝕜 : Type*) [TopologicalSpace P] [TopologicalSpace 𝕜]
    (a b c d : P → 𝕜) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) : C(P, Matrix (Fin 2) (Fin 2) 𝕜) :=
  ⟨fun θ ↦ Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a θ else b θ) else (if j = 0 then c θ else d θ),
    continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp <;> first | exact ha | exact hb | exact hc | exact hd⟩

private lemma restrictedFeedback_witness_build {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜] (φ : C(P, 𝕜))
    {θ₁ : P} (hθ₁ : φ θ₁ ≠ 0) :
    ∃ (A₁ B₁ : C(P, Matrix (Fin 2) (Fin 2) 𝕜)) (g : RestrictedFeedback P 2 2 𝕜),
      (∀ θ, A₁ θ 1 0 = 1 ∧ B₁ θ 0 0 = 1 ∧ B₁ θ 0 1 = φ θ ∧
        RestrictedFeedback.toT g θ 0 1 = φ θ ∧ RestrictedFeedback.toS g θ 0 1 = φ θ) ∧
      g ≠ 1 ∧ RestrictedFeedbackEquiv A₁ B₁ (g • (A₁, B₁)).1 (g • (A₁, B₁)).2 ∧
      (∀ θ, RestrictedFeedback.toT g θ * A₁ θ - (g • (A₁, B₁)).1 θ * RestrictedFeedback.toT g θ =
        (g • (A₁, B₁)).2 θ * RestrictedFeedback.toF g θ) ∧
      (∀ θ, RestrictedFeedback.toT g θ * B₁ θ = (g • (A₁, B₁)).2 θ * RestrictedFeedback.toS g θ) ∧
      (∀ θ, kroneckerIndices ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ) =
        kroneckerIndices (A₁ θ) (B₁ θ)) ∧
      (∀ θ, kroneckerIndices (A₁ θ) (B₁ θ) = ![2, 0]) ∧ (∀ θ, IsControllable (A₁ θ) (B₁ θ)) ∧
      (∀ θ, IsControllable ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ)) := by
  let A₁ := contFinTwoMat P 𝕜 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    continuous_const continuous_const continuous_const continuous_const
  let B₁ := contFinTwoMat P 𝕜 (fun _ ↦ 1) φ (fun _ ↦ 0) (fun _ ↦ 0)
    continuous_const φ.2 continuous_const continuous_const
  let T := contFinTwoMat P 𝕜 (fun _ ↦ 1) φ (fun _ ↦ 0) (fun _ ↦ 1)
    continuous_const φ.2 continuous_const continuous_const
  let F := contFinTwoMat P 𝕜 (fun θ ↦ φ θ + 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 2)
    (φ.2.add continuous_const) continuous_const continuous_const continuous_const
  have hT_eq (θ : P) : T θ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then φ θ else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, contFinTwoMat]
  let g : RestrictedFeedback P 2 2 𝕜 := RestrictedFeedback.mk T F T
    (fun θ ↦ hT_eq θ ▸ fin_two_unitriangular_det_ne_zero (φ θ))
    (fun θ ↦ hT_eq θ ▸ fin_two_unitriangular_of_entry (φ θ))
  have hg_ne : g ≠ 1 := fun h1 ↦ by
    have h01 := congrFun (congrFun (congrArg (fun x ↦ RestrictedFeedback.toS x θ₁) h1) 0) 1
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    have h1val : RestrictedFeedback.toS (1 : RestrictedFeedback P 2 2 𝕜) θ₁ 0 1 = 0 := by
      rw [RestrictedFeedback.one_toS, Matrix.one_apply_ne hne01]
    have hgval : RestrictedFeedback.toS g θ₁ 0 1 = φ θ₁ := by simp [g, T, contFinTwoMat]
    exact hθ₁ (hgval.symm.trans (h01.trans h1val))
  have hfh := (feedback_smul_eq_iff_fh (RestrictedFeedback.isUnit_det_toT g)
    (RestrictedFeedback.isUnit_det_toS g) A₁ (g • (A₁, B₁)).1 B₁ (g • (A₁, B₁)).2).mp
    ⟨fun θ ↦ by rw [RestrictedFeedback.smul_fst_apply],
     fun θ ↦ by rw [RestrictedFeedback.smul_snd_apply]⟩
  have hA₁ (θ : P) : A₁ θ = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, contFinTwoMat]
  have hB₁ (θ : P) : B₁ θ = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then φ θ else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, contFinTwoMat]
  have hkron (θ : P) : kroneckerIndices (A₁ θ) (B₁ θ) = ![2, 0] := by
    rw [hA₁ θ, hB₁ θ]; exact kroneckerIndices_shift_fin_two (φ θ)
  have hctrl₁ (θ : P) : IsControllable (A₁ θ) (B₁ θ) := by
    rw [← sum_kroneckerIndices_eq_iff_isControllable, hkron θ, Fin.sum_univ_two]; norm_num
  exact ⟨A₁, B₁, g, fun θ ↦ ⟨by simp [A₁, contFinTwoMat], by simp [B₁, contFinTwoMat],
      by simp [B₁, contFinTwoMat], by simp [g, T, contFinTwoMat], by simp [g, T, contFinTwoMat]⟩,
    hg_ne, ⟨g, rfl⟩, hfh.1, hfh.2, fun θ ↦ kroneckerIndices_smul_restrictedFeedback g A₁ B₁ θ,
    hkron, hctrl₁, fun θ ↦ (isControllable_smul_restrictedFeedback_iff g A₁ B₁ θ).mpr (hctrl₁ θ)⟩

/-- Concrete non-vacuity witness on `P = Set.Icc (-1 : ℝ) 1` (`n = 2`, `m = 2`, `𝕜 = ℝ`):
exists a controllable continuous pair `(A₁, B₁)` and non-identity `g : RestrictedFeedback P 2 2 ℝ`
with `T θ 0 1 = S θ 0 1 = θ` satisfying `eq:restr_feedback_equiv_FH` and Kronecker index
invariance (`kroneckerIndices = ![2, 0]`). -/
theorem restrictedFeedback_witness_Icc :
    let P := Set.Icc (-1 : ℝ) 1
    ∃ (A₁ B₁ : C(P, Matrix (Fin 2) (Fin 2) ℝ)) (g : RestrictedFeedback P 2 2 ℝ),
      (∀ θ, A₁ θ 1 0 = 1 ∧ B₁ θ 0 0 = 1 ∧ B₁ θ 0 1 = (θ : ℝ) ∧
        RestrictedFeedback.toT g θ 0 1 = (θ : ℝ) ∧ RestrictedFeedback.toS g θ 0 1 = (θ : ℝ)) ∧
      g ≠ 1 ∧ RestrictedFeedbackEquiv A₁ B₁ (g • (A₁, B₁)).1 (g • (A₁, B₁)).2 ∧
      (∀ θ, RestrictedFeedback.toT g θ * A₁ θ - (g • (A₁, B₁)).1 θ * RestrictedFeedback.toT g θ =
        (g • (A₁, B₁)).2 θ * RestrictedFeedback.toF g θ) ∧
      (∀ θ, RestrictedFeedback.toT g θ * B₁ θ = (g • (A₁, B₁)).2 θ * RestrictedFeedback.toS g θ) ∧
      (∀ θ, kroneckerIndices ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ) =
        kroneckerIndices (A₁ θ) (B₁ θ)) ∧
      (∀ θ, kroneckerIndices (A₁ θ) (B₁ θ) = ![2, 0]) ∧ (∀ θ, IsControllable (A₁ θ) (B₁ θ)) ∧
      (∀ θ, IsControllable ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ)) :=
  restrictedFeedback_witness_build
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (θ₁ := ⟨1, ⟨by norm_num, by norm_num⟩⟩) (by norm_num)

/-- Concrete non-vacuity witness on the planar Jordan arc `K = [0, 1] ⊂ ℂ` (`n = 2`, `m = 2`,
`𝕜 = ℂ`): verifies `Complex.IsJordanArc K`, constructs a non-identity `RestrictedFeedback K 2 2 ℂ`
element, and verifies `eq:restr_feedback_equiv_FH`, Kronecker invariance, and Lemma 1. -/
theorem restrictedFeedback_witness_jordanArc :
    let K : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc 0 1
    Complex.IsJordanArc K ∧
      ∃ (A₁ B₁ : C(K, Matrix (Fin 2) (Fin 2) ℂ)) (g : RestrictedFeedback K 2 2 ℂ),
        g ≠ 1 ∧ RestrictedFeedbackEquiv A₁ B₁ (g • (A₁, B₁)).1 (g • (A₁, B₁)).2 ∧
        (∀ θ, RestrictedFeedback.toT g θ * A₁ θ -
          (g • (A₁, B₁)).1 θ * RestrictedFeedback.toT g θ =
          (g • (A₁, B₁)).2 θ * RestrictedFeedback.toF g θ) ∧
        (∀ θ, RestrictedFeedback.toT g θ * B₁ θ =
          (g • (A₁, B₁)).2 θ * RestrictedFeedback.toS g θ) ∧
        (∀ θ, kroneckerIndices ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ) =
          kroneckerIndices (A₁ θ) (B₁ θ)) ∧
        (∀ θ, kroneckerIndices (A₁ θ) (B₁ θ) = ![2, 0]) ∧
        (∀ θ, IsControllable ((g • (A₁, B₁)).1 θ) ((g • (A₁, B₁)).2 θ)) ∧
        (Continuous (fun θ ↦ (RestrictedFeedback.toT g θ)⁻¹) ∧
          IsCompact (Set.range fun θ ↦ (RestrictedFeedback.toT g θ)⁻¹)) := by
  intro K; have hK : Complex.IsJordanArc K := Complex.isJordanArc_ofReal_Icc
  obtain ⟨A₁, B₁, g, _, hne, heq, hfh₁, hfh₂, hk_inv, hk, _, hctrl⟩ :=
    restrictedFeedback_witness_build (⟨Subtype.val, continuous_subtype_val⟩ : C(K, ℂ))
      (θ₁ := ⟨1, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩) one_ne_zero
  exact ⟨hK, A₁, B₁, g, hne, heq, hfh₁, hfh₂, hk_inv, hk, hctrl,
    continuous_inv_of_isJordanArc hK (RestrictedFeedback.continuous_toT g)
      (RestrictedFeedback.det_toT_ne_zero g)⟩

private lemma fullFeedback_diag_not_restricted_of {P 𝕜 : Type*} [TopologicalSpace P] [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [ContinuousInv₀ 𝕜]
    (p₀ : P) (h20 : (2 : 𝕜) ≠ 0) (h21 : (2 : 𝕜) ≠ 1) :
    ∃ g : FullFeedback P 2 2 𝕜,
      (∀ θ, g.toT θ = 1) ∧ (∀ θ, g.toF θ = 0) ∧ (∀ θ, g.toS θ = Matrix.diagonal ![1, 2]) ∧
      g ∉ restrictedFeedbackSubgroup P 2 2 𝕜 ∧ ¬ IsRestrictedFeedback g.toT g.toF g.toS := by
  let S : C(P, Matrix (Fin 2) (Fin 2) 𝕜) := ⟨fun _ ↦ Matrix.diagonal ![1, 2], continuous_const⟩
  let g : FullFeedback P 2 2 𝕜 :=
    FullFeedback.mk ⟨fun _ ↦ 1, continuous_const⟩ ⟨fun _ ↦ 0, continuous_const⟩ S
      (fun _ ↦ by simp) fun _ ↦ by simp [S, Matrix.det_diagonal, Fin.prod_univ_two, h20]
  have hnot : g ∉ restrictedFeedbackSubgroup P 2 2 𝕜 := fun hmem ↦ by
    have hdiag := (mem_restrictedFeedbackSubgroup.mp hmem p₀).apply_diag 1
    simp only [g, FullFeedback.toS_mk, ContinuousMap.coe_mk, S, Matrix.diagonal_apply_eq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdiag; exact h21 hdiag
  exact ⟨g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hnot, fun hrf ↦ hnot hrf.2.2.2.2⟩

/-- **Sharpness witness**: on both `Set.Icc (-1 : ℝ) 1` and `[0, 1] ⊂ ℂ`, `S = diag(1, 2)`
defines a `FullFeedback` element outside `restrictedFeedbackSubgroup` and `IsRestrictedFeedback`. -/
theorem fullFeedback_not_restrictedFeedback_diag_witness :
    (∃ g : FullFeedback (Set.Icc (-1 : ℝ) 1) 2 2 ℝ,
      (∀ θ, g.toT θ = 1) ∧ (∀ θ, g.toF θ = 0) ∧ (∀ θ, g.toS θ = Matrix.diagonal ![1, 2]) ∧
      g ∉ restrictedFeedbackSubgroup (Set.Icc (-1 : ℝ) 1) 2 2 ℝ ∧
      ¬ IsRestrictedFeedback g.toT g.toF g.toS) ∧
    (∃ g : FullFeedback ((Complex.ofReal : ℝ → ℂ) '' Set.Icc 0 1) 2 2 ℂ,
      (∀ θ, g.toT θ = 1) ∧ (∀ θ, g.toF θ = 0) ∧ (∀ θ, g.toS θ = Matrix.diagonal ![1, 2]) ∧
      g ∉ restrictedFeedbackSubgroup ((Complex.ofReal : ℝ → ℂ) '' Set.Icc 0 1) 2 2 ℂ ∧
      ¬ IsRestrictedFeedback g.toT g.toF g.toS) :=
  ⟨fullFeedback_diag_not_restricted_of ⟨0, ⟨by norm_num, by norm_num⟩⟩ (by norm_num) (by norm_num),
   fullFeedback_diag_not_restricted_of
     ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩ (by norm_num) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2106_00658
