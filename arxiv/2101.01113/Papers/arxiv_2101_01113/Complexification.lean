module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01113.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Complexification of Real $3$-Bihom-Lie Algebras and Induced Complex Structures

This module formalizes the complexification infrastructure from Section 4 of Juan Li, Ying Hou,
and Liangyun Chen, *Product and complex structures on 3-Bihom-Lie algebras*
(`arXiv:2101.01113v1`), using Mathlib's tensor-product complexification `ℂ ⊗[ℝ] V`:

1. **Complexification of a real $3$-Bihom-Lie algebra**: `complexifyBracket`,
   `Bihom3LieAlgebra.complexify`, and surjectivity transfer via `LinearMap.baseChange ℂ`.
2. **Complex conjugation `σ` and real embedding**: `conjEquiv`, `realEmbed`, `rePart`, `imPart`,
   the canonical decomposition
   `X = realEmbed V (rePart V X) + Complex.I • realEmbed V (imPart V X)`,
   the fixed-point characterization `conjEquiv V X = X ↔ ∃ x, X = realEmbed V x`, and real
   restriction `restrictToReal` of `conjEquiv`-commuting `ℂ`-linear endomorphisms.
3. **Induced complex vector space structure and eigenspace isomorphisms**:
   `WithComplexAction J hJ` with `(a + b * i) • x = a • x + b • J x`, the `ℂ`-linear isomorphism
   `phiEquiv` onto `Module.End.eigenspace (J.baseChange ℂ) Complex.I`, the antilinear isomorphism
   `psiEquiv` onto `Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)` with `ψ = σ ∘ φ`, and the
   conjugation and direct-sum properties of the `±i`-eigenspaces.

## Main declarations

- `complexifyBracket`, `Bihom3LieAlgebra.complexify`: complexification of a real $3$-Bihom-Lie
  algebra on `ℂ ⊗[ℝ] V`.
- `conjEquiv`, `realEmbed`, `rePart`, `imPart`, `restrictToReal`: complex conjugation `σ`,
  canonical real embedding, real/imaginary projections, and restriction to the real fixed-point
  subspace.
- `WithComplexAction`, `phiEquiv`, `psiEquiv`: induced complex vector space structure on `V` and
  linear/antilinear isomorphisms onto the `+i` and `-i` eigenspaces of `J.baseChange ℂ`.

## Source correspondence

From `main.tex` (`arXiv:2101.01113v1`, Section 4):
- Complexification `L_ℂ = L ⊗_ℝ ℂ` and conjugation `σ(x + iy) = x - iy` (lines 512–516).
- `±i`-eigenspaces `L_±i = {x ∓ i J x | x ∈ L}` and `L_{-i} = σ(L_i)` (lines 536–540).
- Induced complex vector space `(a + bi)x = ax + bJx` and maps `φ`, `ψ` (lines 641–658).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_01113

universe v w

/-! ### 1. Complexification of a Real $3$-Bihom-Lie Algebra -/

section Complexify

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

private def extendToComplex {P : Type*} [AddCommGroup P] [Module ℂ P]
    (F : V →ₗ[ℝ] P) : (ℂ ⊗[ℝ] V) →ₗ[ℂ] P :=
  AlgebraTensorModule.lift
    { toFun := fun a ↦
        { toFun := fun x ↦ a • F x
          map_add' := fun x y ↦ by simp [map_add, smul_add]
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, map_smul]; exact smul_comm a r (F x) }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ by simp [add_smul]
      map_smul' := fun c a ↦ LinearMap.ext fun x ↦ by simp [smul_smul] }

private theorem extendToComplex_tmul {P : Type*} [AddCommGroup P] [Module ℂ P]
    (F : V →ₗ[ℝ] P) (a : ℂ) (x : V) :
    extendToComplex F (a ⊗ₜ[ℝ] x) = a • F x :=
  rfl

/-- Complex trilinear extension of a real trilinear bracket `V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V` to
the complexification `ℂ ⊗[ℝ] V`. -/
def complexifyBracket (bracket : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) :
    (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
  extendToComplex
    { toFun := fun x₁ ↦
        extendToComplex
          { toFun := fun x₂ ↦ (bracket x₁ x₂).baseChange ℂ
            map_add' := fun y₁ y₂ ↦ by simp [map_add, LinearMap.baseChange_add]
            map_smul' := fun r y ↦ AlgebraTensorModule.ext fun a z ↦ by
              rw [RingHom.id_apply, ← Complex.coe_smul r, LinearMap.smul_apply]
              simp [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul, Complex.real_smul] }
      map_add' := fun x₁ x₂ ↦ AlgebraTensorModule.ext fun a₂ y ↦ by
        simp [extendToComplex_tmul, map_add, LinearMap.baseChange_add]
      map_smul' := fun r x ↦
        AlgebraTensorModule.ext fun a₂ y ↦ AlgebraTensorModule.ext fun a₃ z ↦ by
          rw [RingHom.id_apply, ← Complex.coe_smul r, LinearMap.smul_apply, LinearMap.smul_apply]
          simp [extendToComplex_tmul, LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul,
            Complex.real_smul, mul_left_comm] }

/-- Evaluation of `complexifyBracket` on pure tensors. -/
@[simp, grind =]
theorem complexifyBracket_tmul (bracket : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (a₁ a₂ a₃ : ℂ) (x₁ x₂ x₃ : V) :
    complexifyBracket bracket (a₁ ⊗ₜ[ℝ] x₁) (a₂ ⊗ₜ[ℝ] x₂) (a₃ ⊗ₜ[ℝ] x₃) =
      (a₁ * a₂ * a₃) ⊗ₜ[ℝ] bracket x₁ x₂ x₃ := by
  simp [complexifyBracket, extendToComplex_tmul, smul_tmul', smul_eq_mul, mul_assoc]

private theorem tmul_three_induction
    {P : (ℂ ⊗[ℝ] V) → (ℂ ⊗[ℝ] V) → (ℂ ⊗[ℝ] V) → Prop} (X Y Z : ℂ ⊗[ℝ] V)
    (ht : ∀ (a₁ a₂ a₃ : ℂ) (x₁ x₂ x₃ : V), P (a₁ ⊗ₜ x₁) (a₂ ⊗ₜ x₂) (a₃ ⊗ₜ x₃))
    (hadd₁ : ∀ X₁ X₂ Y Z, P X₁ Y Z → P X₂ Y Z → P (X₁ + X₂) Y Z)
    (hadd₂ : ∀ X Y₁ Y₂ Z, P X Y₁ Z → P X Y₂ Z → P X (Y₁ + Y₂) Z)
    (hadd₃ : ∀ X Y Z₁ Z₂, P X Y Z₁ → P X Y Z₂ → P X Y (Z₁ + Z₂)) : P X Y Z := by
  induction X using TensorProduct.inductionOn with
  | tmul a₁ x₁ =>
    induction Y using TensorProduct.inductionOn with
    | tmul a₂ x₂ =>
      induction Z using TensorProduct.inductionOn with
      | tmul a₃ x₃ => exact ht a₁ a₂ a₃ x₁ x₂ x₃
      | add _ _ h₁ h₂ => exact hadd₃ _ _ _ _ h₁ h₂
    | add _ _ h₁ h₂ => exact hadd₂ _ _ _ _ h₁ h₂
  | add _ _ h₁ h₂ => exact hadd₁ _ _ _ _ h₁ h₂

private theorem complexify_isBihom3LieBracket (L : Bihom3LieAlgebra ℝ V) :
    IsBihom3LieBracket (complexifyBracket L.bracket)
      (L.alpha.baseChange ℂ) (L.beta.baseChange ℂ) where
  alpha_beta_comm := by
    rw [← LinearMap.baseChange_comp, L.alpha_beta_comm, LinearMap.baseChange_comp]
  alpha_bracket X Y Z := by
    apply tmul_three_induction X Y Z
    · intro a₁ a₂ a₃ x₁ x₂ x₃; simp [L.map_alpha_bracket]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
    · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]
  beta_bracket X Y Z := by
    apply tmul_three_induction X Y Z
    · intro a₁ a₂ a₃ x₁ x₂ x₃; simp [L.map_beta_bracket]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
    · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]
  bihom_skew_left X Y Z := by
    apply tmul_three_induction X Y Z
    · intro a₁ a₂ a₃ x₁ x₂ x₃
      simp only [LinearMap.baseChange_tmul, complexifyBracket_tmul]
      rw [L.bihom_skew_left, tmul_neg, mul_comm a₂ a₁]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
    · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]; abel
  bihom_skew_right X Y Z := by
    apply tmul_three_induction X Y Z
    · intro a₁ a₂ a₃ x₁ x₂ x₃
      simp only [LinearMap.baseChange_tmul, complexifyBracket_tmul]
      rw [L.bihom_skew_right, tmul_neg, mul_right_comm a₁ a₃ a₂]
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
    · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
  bihom_jacobi U V' X Y Z := by
    induction U using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
    | tmul a₁ u₁ =>
      induction V' using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
      | tmul a₂ u₂ =>
        induction X using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
        | tmul a₃ x₃ =>
          induction Y using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
          | tmul a₄ x₄ =>
            induction Z using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]; abel
            | tmul a₅ x₅ =>
              simp only [LinearMap.baseChange_tmul, complexifyBracket_tmul]
              rw [show a₁ * a₂ * (a₃ * a₄ * a₅) = a₁ * a₂ * a₃ * a₄ * a₅ by ring,
                show a₄ * a₅ * (a₁ * a₂ * a₃) = a₁ * a₂ * a₃ * a₄ * a₅ by ring,
                show a₃ * a₅ * (a₁ * a₂ * a₄) = a₁ * a₂ * a₃ * a₄ * a₅ by ring,
                show a₃ * a₄ * (a₁ * a₂ * a₅) = a₁ * a₂ * a₃ * a₄ * a₅ by ring,
                ← tmul_sub, ← tmul_add, L.bihom_jacobi]

/-- The complexification `L_ℂ = ℂ ⊗[ℝ] V` of a real $3$-Bihom-Lie algebra `L`. -/
def Bihom3LieAlgebra.complexify (L : Bihom3LieAlgebra ℝ V) : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  Bihom3LieAlgebra.mk' (complexifyBracket L.bracket) (L.alpha.baseChange ℂ)
    (L.beta.baseChange ℂ) (complexify_isBihom3LieBracket L)

theorem Bihom3LieAlgebra.complexify_bracket_eq (L : Bihom3LieAlgebra ℝ V) :
    L.complexify.bracket = complexifyBracket L.bracket := by rfl

theorem Bihom3LieAlgebra.complexify_alpha_eq (L : Bihom3LieAlgebra ℝ V) :
    L.complexify.alpha = L.alpha.baseChange ℂ := by rfl

theorem Bihom3LieAlgebra.complexify_beta_eq (L : Bihom3LieAlgebra ℝ V) :
    L.complexify.beta = L.beta.baseChange ℂ := by rfl

@[simp, grind =]
theorem Bihom3LieAlgebra.complexify_bracket_tmul (L : Bihom3LieAlgebra ℝ V)
    (a₁ a₂ a₃ : ℂ) (x₁ x₂ x₃ : V) :
    L.complexify.bracket (a₁ ⊗ₜ[ℝ] x₁) (a₂ ⊗ₜ[ℝ] x₂) (a₃ ⊗ₜ[ℝ] x₃) =
      (a₁ * a₂ * a₃) ⊗ₜ[ℝ] L.bracket x₁ x₂ x₃ := by
  simp [Bihom3LieAlgebra.complexify_bracket_eq]

@[simp, grind =]
theorem Bihom3LieAlgebra.complexify_alpha_tmul (L : Bihom3LieAlgebra ℝ V) (a : ℂ) (x : V) :
    L.complexify.alpha (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] L.alpha x := by
  simp [Bihom3LieAlgebra.complexify_alpha_eq]

@[simp, grind =]
theorem Bihom3LieAlgebra.complexify_beta_tmul (L : Bihom3LieAlgebra ℝ V) (a : ℂ) (x : V) :
    L.complexify.beta (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] L.beta x := by
  simp [Bihom3LieAlgebra.complexify_beta_eq]

/-- Surjectivity of `L.alpha` transfers to `L.complexify.alpha`. -/
theorem Bihom3LieAlgebra.complexify_alpha_surjective (L : Bihom3LieAlgebra ℝ V)
    (hα : Function.Surjective L.alpha) : Function.Surjective L.complexify.alpha := by
  rw [L.complexify_alpha_eq]; exact LinearMap.baseChange_surjective ℂ hα

/-- Surjectivity of `L.beta` transfers to `L.complexify.beta`. -/
theorem Bihom3LieAlgebra.complexify_beta_surjective (L : Bihom3LieAlgebra ℝ V)
    (hβ : Function.Surjective L.beta) : Function.Surjective L.complexify.beta := by
  rw [L.complexify_beta_eq]; exact LinearMap.baseChange_surjective ℂ hβ

end Complexify

/-! ### 2. Complex Conjugation `σ`, Real Embedding, and Real Restriction -/

section ConjugationAndRealPart

variable {V : Type v} {W : Type w}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

open TensorProduct

private theorem conj_rTensor_idem (X : ℂ ⊗[ℝ] V) :
    Complex.conjAe.toLinearMap.rTensor V (Complex.conjAe.toLinearMap.rTensor V X) = X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp
  | add _ _ hX hY => simp only [map_add]; rw [hX, hY]

variable (V) in
/-- Complex conjugation `σ : ℂ ⊗[ℝ] V ≃ₛₗ[starRingEnd ℂ] ℂ ⊗[ℝ] V`, sending `z ⊗ₜ x ↦ star z ⊗ₜ x`
(i.e. `σ(x + i y) = x - i y`). -/
def conjEquiv : (ℂ ⊗[ℝ] V) ≃ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] V) :=
  let conjLinear : (ℂ ⊗[ℝ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] V) :=
    { toFun := Complex.conjAe.toLinearMap.rTensor V
      map_add' := map_add (Complex.conjAe.toLinearMap.rTensor V)
      map_smul' := fun w X ↦ by
        induction X using TensorProduct.inductionOn with
        | tmul z x => simp [TensorProduct.smul_tmul', smul_eq_mul, map_mul]
        | add _ _ hX hY => simp only [smul_add, map_add]; rw [hX, hY] }
  { conjLinear with
    invFun := conjLinear
    left_inv := conj_rTensor_idem
    right_inv := conj_rTensor_idem }

@[simp, grind =]
theorem conjEquiv_tmul (z : ℂ) (x : V) :
    conjEquiv V (z ⊗ₜ[ℝ] x) = star z ⊗ₜ[ℝ] x := by rfl

@[simp]
theorem conjEquiv_conjEquiv (X : ℂ ⊗[ℝ] V) : conjEquiv V (conjEquiv V X) = X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp
  | add _ _ hX hY => simp only [map_add]; rw [hX, hY]

@[simp]
theorem conjEquiv_symm_eq : (conjEquiv V).symm = conjEquiv V := by ext X; rfl

@[simp]
theorem conjEquiv_real_smul (r : ℝ) (X : ℂ ⊗[ℝ] V) :
    conjEquiv V (r • X) = r • conjEquiv V X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x =>
    rw [TensorProduct.smul_tmul', conjEquiv_tmul, conjEquiv_tmul,
      TensorProduct.smul_tmul', star_smul, star_trivial]
  | add _ _ hX hY => simp only [smul_add, map_add]; rw [hX, hY]

@[simp]
theorem conjEquiv_baseChange (f : V →ₗ[ℝ] W) (X : ℂ ⊗[ℝ] V) :
    conjEquiv W (f.baseChange ℂ X) = f.baseChange ℂ (conjEquiv V X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp
  | add _ _ hX hY => simp only [map_add]; rw [hX, hY]

@[simp]
theorem conjEquiv_bracket (bracket : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y Z : ℂ ⊗[ℝ] V) :
    conjEquiv V (complexifyBracket bracket X Y Z) =
      complexifyBracket bracket (conjEquiv V X) (conjEquiv V Y) (conjEquiv V Z) := by
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃; simp
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]

@[simp]
theorem conjEquiv_complexify_bracket (L : Bihom3LieAlgebra ℝ V) (X Y Z : ℂ ⊗[ℝ] V) :
    conjEquiv V (L.complexify.bracket X Y Z) =
      L.complexify.bracket (conjEquiv V X) (conjEquiv V Y) (conjEquiv V Z) := by
  simp [L.complexify_bracket_eq]

@[simp]
theorem conjEquiv_alpha (L : Bihom3LieAlgebra ℝ V) (X : ℂ ⊗[ℝ] V) :
    conjEquiv V (L.complexify.alpha X) = L.complexify.alpha (conjEquiv V X) := by
  simp [L.complexify_alpha_eq]

@[simp]
theorem conjEquiv_beta (L : Bihom3LieAlgebra ℝ V) (X : ℂ ⊗[ℝ] V) :
    conjEquiv V (L.complexify.beta X) = L.complexify.beta (conjEquiv V X) := by
  simp [L.complexify_beta_eq]

variable (V) in
/-- The canonical `ℝ`-linear embedding `V →ₗ[ℝ] ℂ ⊗[ℝ] V`, `x ↦ 1 ⊗ₜ x`. -/
def realEmbed : V →ₗ[ℝ] (ℂ ⊗[ℝ] V) :=
  TensorProduct.mk ℝ ℂ V 1

theorem realEmbed_def : realEmbed V = TensorProduct.mk ℝ ℂ V 1 := by rfl

@[simp, grind =]
theorem realEmbed_apply (x : V) : realEmbed V x = (1 : ℂ) ⊗ₜ[ℝ] x := by rfl

variable (V) in
/-- Real part projection `(ℂ ⊗[ℝ] V) →ₗ[ℝ] V`, sending `z ⊗ₜ x ↦ z.re • x`. -/
def rePart : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (Complex.reLm.rTensor V)

variable (V) in
/-- Imaginary part projection `(ℂ ⊗[ℝ] V) →ₗ[ℝ] V`, sending `z ⊗ₜ x ↦ z.im • x`. -/
def imPart : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (Complex.imLm.rTensor V)

@[simp, grind =]
theorem rePart_tmul (z : ℂ) (x : V) : rePart V (z ⊗ₜ[ℝ] x) = z.re • x := by rfl

@[simp, grind =]
theorem imPart_tmul (z : ℂ) (x : V) : imPart V (z ⊗ₜ[ℝ] x) = z.im • x := by rfl

theorem rePart_realEmbed (x : V) : rePart V (realEmbed V x) = x := by simp

theorem imPart_realEmbed (x : V) : imPart V (realEmbed V x) = 0 := by simp

@[simp]
theorem rePart_I_smul (X : ℂ ⊗[ℝ] V) : rePart V (Complex.I • X) = -imPart V X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp [smul_tmul', smul_eq_mul, neg_smul]
  | add _ _ hX hY => simp only [smul_add, map_add, hX, hY]; abel

@[simp]
theorem imPart_I_smul (X : ℂ ⊗[ℝ] V) : imPart V (Complex.I • X) = rePart V X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp [smul_tmul', smul_eq_mul]
  | add _ _ hX hY => simp only [smul_add, map_add, hX, hY]

@[simp]
theorem rePart_conjEquiv (X : ℂ ⊗[ℝ] V) : rePart V (conjEquiv V X) = rePart V X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp
  | add _ _ hX hY => simp only [map_add, hX, hY]

@[simp]
theorem imPart_conjEquiv (X : ℂ ⊗[ℝ] V) : imPart V (conjEquiv V X) = -imPart V X := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp [neg_smul]
  | add _ _ hX hY => simp only [map_add, hX, hY]; abel

@[simp]
theorem rePart_baseChange (f : V →ₗ[ℝ] W) (X : ℂ ⊗[ℝ] V) :
    rePart W (f.baseChange ℂ X) = f (rePart V X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp [map_smul]
  | add _ _ hX hY => simp only [map_add, hX, hY]

@[simp]
theorem imPart_baseChange (f : V →ₗ[ℝ] W) (X : ℂ ⊗[ℝ] V) :
    imPart W (f.baseChange ℂ X) = f (imPart V X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z x => simp [map_smul]
  | add _ _ hX hY => simp only [map_add, hX, hY]

/-- Canonical decomposition `X = realEmbed V (rePart V X) + i • realEmbed V (imPart V X)`. -/
theorem eq_realEmbed_add_I_smul (X : ℂ ⊗[ℝ] V) :
    X = realEmbed V (rePart V X) + Complex.I • realEmbed V (imPart V X) := by
  induction X using TensorProduct.inductionOn with
  | tmul z x =>
    simp only [rePart_tmul, imPart_tmul, realEmbed_apply, smul_tmul', smul_eq_mul, mul_one]
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      Complex.real_smul, Complex.real_smul, mul_one,
      ← TensorProduct.add_tmul, Complex.re_add_im]
  | add _ _ hX hY => nth_rw 1 [hX, hY]; simp only [map_add, smul_add]; abel

theorem realEmbed_injective : Function.Injective (realEmbed V) := fun _ _ h ↦ by
  simpa using congrArg (rePart V) h

theorem conjEquiv_realEmbed (x : V) : conjEquiv V (realEmbed V x) = realEmbed V x := by simp

/-- An element of `ℂ ⊗[ℝ] V` has vanishing imaginary part if and only if it is fixed by `σ`. -/
theorem imPart_eq_zero_iff_conjEquiv_eq_self (X : ℂ ⊗[ℝ] V) :
    imPart V X = 0 ↔ conjEquiv V X = X := by
  constructor
  · intro him
    have hX := eq_realEmbed_add_I_smul X
    rw [him, map_zero, smul_zero, add_zero] at hX
    rw [hX, conjEquiv_realEmbed]
  · intro hconj
    have him : -imPart V X = imPart V X := by simpa using congrArg (imPart V) hconj
    have h2 : (2 : ℝ) • imPart V X = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp him.symm
    simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      congrArg (fun v : V ↦ (2 : ℝ)⁻¹ • v) h2

/-- Fixed-point theorem for conjugation `σ`: `σ(X) = X` if and only if `X` lies in the real
subspace `realEmbed V`. -/
theorem conjEquiv_eq_self_iff (X : ℂ ⊗[ℝ] V) :
    conjEquiv V X = X ↔ ∃ x : V, X = realEmbed V x := by
  refine ⟨fun hconj ↦ ⟨rePart V X, ?_⟩, fun ⟨x, hx⟩ ↦ hx ▸ conjEquiv_realEmbed x⟩
  have him := (imPart_eq_zero_iff_conjEquiv_eq_self X).mpr hconj
  have hX := eq_realEmbed_add_I_smul X
  rwa [him, map_zero, smul_zero, add_zero] at hX

/-- Restrict a `ℂ`-linear endomorphism `T` of `ℂ ⊗[ℝ] V` commuting with conjugation `σ` to an
`ℝ`-linear endomorphism of `V`. -/
def restrictToReal (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (_hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X)) : Module.End ℝ V :=
  (rePart V).comp ((T.restrictScalars ℝ).comp (realEmbed V))

theorem restrictToReal_apply (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X)) (x : V) :
    restrictToReal T hT x = rePart V (T (realEmbed V x)) := by rfl

theorem realEmbed_restrictToReal (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X)) (x : V) :
    realEmbed V (restrictToReal T hT x) = T (realEmbed V x) := by
  have hfix : conjEquiv V (T (realEmbed V x)) = T (realEmbed V x) := by
    rw [hT, conjEquiv_realEmbed]
  have him := (imPart_eq_zero_iff_conjEquiv_eq_self _).mpr hfix
  have hdecomp := eq_realEmbed_add_I_smul (T (realEmbed V x))
  rw [him, map_zero, smul_zero, add_zero] at hdecomp
  exact hdecomp.symm

@[simp]
theorem baseChange_restrictToReal (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X)) :
    (restrictToReal T hT).baseChange ℂ = T := by
  refine AlgebraTensorModule.ext fun z x ↦ ?_
  rw [LinearMap.baseChange_tmul, ← mul_one z, ← smul_eq_mul, ← smul_tmul',
    ← realEmbed_apply, realEmbed_restrictToReal, ← T.map_smul, realEmbed_apply,
    smul_tmul', smul_eq_mul, mul_one]

theorem restrictToReal_unique (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X))
    (f : Module.End ℝ V) (hf : f.baseChange ℂ = T) :
    restrictToReal T hT = f := by
  ext x; apply realEmbed_injective; rw [realEmbed_restrictToReal, ← hf]; simp

theorem restrictToReal_sq (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (hT : ∀ X : ℂ ⊗[ℝ] V, conjEquiv V (T X) = T (conjEquiv V X))
    (hsq : T ^ 2 = -1) :
    restrictToReal T hT ^ 2 = -1 := by
  ext x; apply realEmbed_injective
  simp only [pow_two, mul_apply_eq_comp, realEmbed_restrictToReal, LinearMap.neg_apply,
    one_apply_eq_self, map_neg]
  simpa [pow_two, mul_apply_eq_comp] using LinearMap.congr_fun hsq (realEmbed V x)

end ConjugationAndRealPart

/-! ### 3. Induced Complex Vector Space Structure `WithComplexAction` and `φ`, `ψ` -/

section ComplexActionAndEigenspaces

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

/-- Wrapper equipping the real vector space `V` with the complex vector space structure
`(a + b * i) • x = a • x + b • J x` induced by an operator `J : Module.End ℝ V` satisfying
`J ^ 2 = -1`. -/
@[ext]
structure WithComplexAction (J : Module.End ℝ V) (hJ : J ^ 2 = -1) : Type v where
  /-- Underlying vector in the real vector space `V`. -/
  toReal : V

namespace WithComplexAction

variable {J : Module.End ℝ V} {hJ : J ^ 2 = -1}

private theorem j_apply_j (hJ : J ^ 2 = -1) (x : V) : J (J x) = -x := by
  simpa [pow_two, mul_apply_eq_comp] using LinearMap.congr_fun hJ x

instance instAddCommGroup : AddCommGroup (WithComplexAction J hJ) where
  add x y := ⟨x.toReal + y.toReal⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toReal⟩
  sub x y := ⟨x.toReal - y.toReal⟩
  nsmul n x := ⟨n • x.toReal⟩
  zsmul n x := ⟨n • x.toReal⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext; change ((n : ℤ) + 1) • x.toReal = (n : ℤ) • x.toReal + x.toReal
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext; change (Int.negSucc n) • x.toReal = -((n + 1 : ℤ) • x.toReal)
    rw [negSucc_zsmul]; norm_cast
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

instance instModuleComplex : Module ℂ (WithComplexAction J hJ) where
  smul z x := ⟨z.re • x.toReal + z.im • J x.toReal⟩
  one_smul x := by
    ext; change (1 : ℂ).re • x.toReal + (1 : ℂ).im • J x.toReal = x.toReal; simp
  mul_smul z w x := by
    ext
    change (z * w).re • x.toReal + (z * w).im • J x.toReal =
      z.re • (w.re • x.toReal + w.im • J x.toReal) +
        z.im • J (w.re • x.toReal + w.im • J x.toReal)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, j_apply_j hJ, smul_add,
      smul_neg, smul_smul, sub_smul, add_smul]
    module
  smul_zero z := by ext; change z.re • (0 : V) + z.im • J 0 = (0 : V); simp
  smul_add z x y := by
    ext
    change z.re • (x.toReal + y.toReal) + z.im • J (x.toReal + y.toReal) =
      (z.re • x.toReal + z.im • J x.toReal) + (z.re • y.toReal + z.im • J y.toReal)
    simp only [map_add, smul_add]; abel
  add_smul z w x := by
    ext
    change (z + w).re • x.toReal + (z + w).im • J x.toReal =
      (z.re • x.toReal + z.im • J x.toReal) + (w.re • x.toReal + w.im • J x.toReal)
    simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul x := by
    ext; change (0 : ℂ).re • x.toReal + (0 : ℂ).im • J x.toReal = (0 : V); simp

@[simp] theorem toReal_zero : (0 : WithComplexAction J hJ).toReal = 0 := by rfl
@[simp] theorem toReal_add (x y : WithComplexAction J hJ) :
    (x + y).toReal = x.toReal + y.toReal := by rfl
@[simp] theorem toReal_neg (x : WithComplexAction J hJ) : (-x).toReal = -x.toReal := by rfl
@[simp] theorem toReal_sub (x y : WithComplexAction J hJ) :
    (x - y).toReal = x.toReal - y.toReal := by rfl
@[simp] theorem toReal_smul (z : ℂ) (x : WithComplexAction J hJ) :
    (z • x).toReal = z.re • x.toReal + z.im • J x.toReal := by rfl
@[simp] theorem toReal_real_smul (r : ℝ) (x : WithComplexAction J hJ) :
    (r • x).toReal = r • x.toReal := by
  rw [← Complex.coe_smul r x, toReal_smul]; simp

theorem toReal_I_smul (x : WithComplexAction J hJ) :
    (Complex.I • x).toReal = J x.toReal := by simp

/-- The canonical `ℝ`-linear equivalence between `WithComplexAction J hJ` and `V`. -/
def toRealLinearEquiv : WithComplexAction J hJ ≃ₗ[ℝ] V where
  toFun := WithComplexAction.toReal
  invFun := WithComplexAction.mk
  left_inv x := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := toReal_real_smul r x

@[simp] theorem toRealLinearEquiv_apply (x : WithComplexAction J hJ) :
    (toRealLinearEquiv (J := J) (hJ := hJ)) x = x.toReal := by rfl

@[simp] theorem toRealLinearEquiv_symm_apply (x : V) :
    (toRealLinearEquiv (J := J) (hJ := hJ)).symm x = ⟨x⟩ := by rfl

end WithComplexAction

private theorem real_smul_tmul (r : ℝ) (a : ℂ) (v : V) :
    r • (a ⊗ₜ[ℝ] v) = ((r : ℂ) * a) ⊗ₜ[ℝ] v := by
  rw [smul_tmul', Complex.real_smul]

private theorem j_baseChange_sq (J : Module.End ℝ V) (hJ : J ^ 2 = -1) (X : ℂ ⊗[ℝ] V) :
    J.baseChange ℂ (J.baseChange ℂ X) = -X := by
  have h := LinearMap.congr_fun (congrArg (fun f : Module.End ℝ V ↦ f.baseChange ℂ) hJ) X
  simpa [pow_two, mul_apply_eq_comp, LinearMap.baseChange_mul] using h

private theorem eigenspace_I_imPart {J : Module.End ℝ V} {X : ℂ ⊗[ℝ] V}
    (hX : X ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    imPart V X = -J (rePart V X) := by
  have hre := congrArg (rePart V) (Module.End.mem_eigenspace_iff.mp hX)
  simp only [rePart_baseChange, rePart_I_smul] at hre
  exact neg_eq_iff_eq_neg.mp hre.symm

private theorem mem_eigenspace_I_half (J : Module.End ℝ V) (hJ : J ^ 2 = -1) (x : V) :
    (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x) ∈
      Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  rw [Module.End.mem_eigenspace_iff]
  have hJJ := WithComplexAction.j_apply_j hJ x
  calc
    J.baseChange ℂ ((2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x))
      = (2⁻¹ : ℂ) • (Complex.I ⊗ₜ[ℝ] x + (1 : ℂ) ⊗ₜ[ℝ] J x) := by
        simp [map_smul, map_sub, hJJ, tmul_neg, add_comm]
    _ = Complex.I • ((2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x)) := by
        rw [smul_comm Complex.I (2⁻¹ : ℂ), smul_sub, smul_tmul', smul_tmul',
          smul_eq_mul, smul_eq_mul, mul_one, Complex.I_mul_I, neg_tmul, sub_neg_eq_add]

/-- The `ℂ`-linear isomorphism `φ : WithComplexAction J hJ ≃ₗ[ℂ] eigenspace (J.baseChange ℂ) i`
given by `φ(x) = (1 / 2) • (1 ⊗ₜ x - i ⊗ₜ J x)`. -/
noncomputable def phiEquiv (J : Module.End ℝ V) (hJ : J ^ 2 = -1) :
    WithComplexAction J hJ ≃ₗ[ℂ] Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦
        ⟨(2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x.toReal - Complex.I ⊗ₜ[ℝ] J x.toReal),
          mem_eigenspace_I_half J hJ x.toReal⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, WithComplexAction.toReal_add, map_add, tmul_add]; module
      map_smul' := fun z x ↦ Subtype.ext <| by
        have hJJ := WithComplexAction.j_apply_j hJ x.toReal
        simp only [RingHom.id_apply, SetLike.val_smul, WithComplexAction.toReal_smul, map_add,
          map_smul, hJJ, tmul_add, tmul_smul, smul_neg, tmul_neg, real_smul_tmul, mul_one]
        rw [smul_comm z (2⁻¹ : ℂ)]; congr 1
        conv_rhs => rw [← Complex.re_add_im z]
        simp only [add_smul, smul_sub, smul_tmul', smul_eq_mul, mul_one, mul_assoc,
          Complex.I_mul_I, mul_neg, neg_tmul]
        abel }
    { toFun := fun Y ↦ ⟨(2 : ℝ) • rePart V Y.1⟩
      map_add' := fun Y₁ Y₂ ↦ by ext; simp [map_add, smul_add]
      map_smul' := fun z Y ↦ by
        ext
        have him := eigenspace_I_imPart Y.2
        have hz : rePart V (z • Y.1) = z.re • rePart V Y.1 + z.im • J (rePart V Y.1) := by
          have hz1 : z • Y.1 = (z • realEmbed V (rePart V Y.1)) +
              (z * Complex.I) • realEmbed V (imPart V Y.1) := by
            conv_lhs => rw [eq_realEmbed_add_I_smul Y.1]; rw [smul_add, smul_smul]
          have hrez : ∀ a : ℂ, ∀ v : V, rePart V (a • realEmbed V v) = a.re • v := fun a v ↦ by
            simp [smul_tmul', smul_eq_mul]
          rw [hz1, map_add, hrez, hrez, him]; simp [Complex.mul_re, smul_neg]
        simp [hz, smul_add, smul_comm (2 : ℝ)] }
    (LinearMap.ext fun Y ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      have h2 : (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • rePart V Y.1) -
          Complex.I ⊗ₜ[ℝ] J ((2 : ℝ) • rePart V Y.1)) =
          (1 : ℂ) ⊗ₜ[ℝ] rePart V Y.1 - Complex.I ⊗ₜ[ℝ] J (rePart V Y.1) := by
        simp only [map_smul, tmul_smul, ← smul_sub]
        rw [smul_comm (2⁻¹ : ℂ) (2 : ℝ), ← smul_assoc, Complex.real_smul]; simp
      rw [h2]; conv_rhs => rw [eq_realEmbed_add_I_smul Y.1]
      rw [eigenspace_I_imPart Y.2, realEmbed_apply, realEmbed_apply, tmul_neg, smul_neg,
        smul_tmul', smul_eq_mul, mul_one, sub_eq_add_neg])
    (LinearMap.ext fun x ↦ by
      ext; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, map_sub,
        rePart_tmul, rePart_tmul, show (2⁻¹ : ℂ).re = (2⁻¹ : ℝ) by norm_num,
        show ((2⁻¹ : ℂ) * Complex.I).re = 0 by simp [Complex.mul_re],
        zero_smul, sub_zero, smul_smul]; norm_num)

@[simp] theorem coe_phiEquiv_apply (J : Module.End ℝ V) (hJ : J ^ 2 = -1)
    (x : WithComplexAction J hJ) :
    (phiEquiv J hJ x : ℂ ⊗[ℝ] V) =
      (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x.toReal - Complex.I ⊗ₜ[ℝ] J x.toReal) := by rfl

@[simp] theorem phiEquiv_symm_toReal (J : Module.End ℝ V) (hJ : J ^ 2 = -1)
    (Y : Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    ((phiEquiv J hJ).symm Y).toReal = (2 : ℝ) • rePart V Y.1 := by rfl

private theorem mem_eigenspace_neg_I_conj {J : Module.End ℝ V}
    {X : ℂ ⊗[ℝ] V} (hX : X ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    conjEquiv V X ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
  rw [Module.End.mem_eigenspace_iff] at hX ⊢
  rw [← conjEquiv_baseChange, hX, map_smulₛₗ]; simp

private theorem mem_eigenspace_I_conj {J : Module.End ℝ V}
    {Y : ℂ ⊗[ℝ] V} (hY : Y ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    conjEquiv V Y ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
  rw [Module.End.mem_eigenspace_iff] at hY ⊢
  rw [← conjEquiv_baseChange, hY, map_smulₛₗ]; simp

/-- Conjugation `σ` restricts to a complex-antilinear isomorphism from the `+i`-eigenspace
to the `-i`-eigenspace of `J.baseChange ℂ`. -/
def conjEigenspaceEquiv (J : Module.End ℝ V) :
    Module.End.eigenspace (J.baseChange ℂ) Complex.I ≃ₛₗ[starRingEnd ℂ]
      Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) where
  toFun X := ⟨conjEquiv V X.1, mem_eigenspace_neg_I_conj X.2⟩
  invFun Y := ⟨conjEquiv V Y.1, mem_eigenspace_I_conj Y.2⟩
  left_inv X := Subtype.ext (conjEquiv_conjEquiv X.1)
  right_inv Y := Subtype.ext (conjEquiv_conjEquiv Y.1)
  map_add' X₁ X₂ := Subtype.ext (map_add (conjEquiv V) X₁.1 X₂.1)
  map_smul' z X := Subtype.ext ((conjEquiv V).map_smulₛₗ z X.1)

@[simp] theorem coe_conjEigenspaceEquiv_apply (J : Module.End ℝ V)
    (X : Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    (conjEigenspaceEquiv J X : ℂ ⊗[ℝ] V) = conjEquiv V X.1 := by rfl

@[simp] theorem coe_conjEigenspaceEquiv_symm_apply (J : Module.End ℝ V)
    (Y : Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    ((conjEigenspaceEquiv J).symm Y : ℂ ⊗[ℝ] V) = conjEquiv V Y.1 := by rfl

/-- The complex-antilinear isomorphism `ψ = σ ∘ φ : WithComplexAction J hJ ≃ₛₗ[starRingEnd ℂ]
eigenspace (J.baseChange ℂ) (-i)` given by `ψ(x) = (1 / 2) • (1 ⊗ₜ x + i ⊗ₜ J x)`. -/
noncomputable def psiEquiv (J : Module.End ℝ V) (hJ : J ^ 2 = -1) :
    WithComplexAction J hJ ≃ₛₗ[starRingEnd ℂ]
      Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) :=
  (phiEquiv J hJ).trans (conjEigenspaceEquiv J)

theorem psiEquiv_eq_conjEquiv_phiEquiv (J : Module.End ℝ V) (hJ : J ^ 2 = -1)
    (x : WithComplexAction J hJ) :
    (psiEquiv J hJ x : ℂ ⊗[ℝ] V) = conjEquiv V (phiEquiv J hJ x : ℂ ⊗[ℝ] V) := by rfl

@[simp] theorem coe_psiEquiv_apply (J : Module.End ℝ V) (hJ : J ^ 2 = -1)
    (x : WithComplexAction J hJ) :
    (psiEquiv J hJ x : ℂ ⊗[ℝ] V) =
      (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x.toReal + Complex.I ⊗ₜ[ℝ] J x.toReal) := by
  rw [psiEquiv_eq_conjEquiv_phiEquiv, coe_phiEquiv_apply, map_smulₛₗ, map_sub,
    conjEquiv_tmul, conjEquiv_tmul, show starRingEnd ℂ (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by
      rw [map_inv₀, map_ofNat], star_one, Complex.star_def, Complex.conj_I,
    neg_tmul, sub_neg_eq_add]

@[simp] theorem psiEquiv_symm_toReal (J : Module.End ℝ V) (hJ : J ^ 2 = -1)
    (Y : Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    ((psiEquiv J hJ).symm Y).toReal = (2 : ℝ) • rePart V Y.1 := by simp [psiEquiv]

/-- The `-i`-eigenspace of `J.baseChange ℂ` equals the image of the `+i`-eigenspace under `σ`. -/
theorem eigenspace_neg_I_eq_map_conjEquiv (J : Module.End ℝ V) :
    Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) =
      (Module.End.eigenspace (J.baseChange ℂ) Complex.I).map (conjEquiv V).toLinearMap := by
  ext Y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun hY ↦ ⟨conjEquiv V Y, mem_eigenspace_I_conj hY, conjEquiv_conjEquiv Y⟩,
    fun ⟨X, hX, hXY⟩ ↦ hXY ▸ mem_eigenspace_neg_I_conj hX⟩

/-- The `+i`-eigenspace of `J.baseChange ℂ` equals the image of the `-i`-eigenspace under `σ`. -/
theorem eigenspace_I_eq_map_conjEquiv_neg_I (J : Module.End ℝ V) :
    Module.End.eigenspace (J.baseChange ℂ) Complex.I =
      (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)).map (conjEquiv V).toLinearMap := by
  ext X; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun hX ↦ ⟨conjEquiv V X, mem_eigenspace_neg_I_conj hX, conjEquiv_conjEquiv X⟩,
    fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ mem_eigenspace_I_conj hY⟩

/-- Elements of the `+i`-eigenspace of `J.baseChange ℂ` are precisely
`{1 ⊗ₜ x - i ⊗ₜ J x | x ∈ V}`. -/
theorem mem_eigenspace_I_iff_exists (J : Module.End ℝ V) (hJ : J ^ 2 = -1) (X : ℂ ⊗[ℝ] V) :
    X ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I ↔
      ∃ x : V, X = (1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] J x := by
  constructor
  · intro hX; refine ⟨rePart V X, ?_⟩
    conv_lhs => rw [eq_realEmbed_add_I_smul X]
    rw [eigenspace_I_imPart hX, realEmbed_apply, realEmbed_apply, tmul_neg, smul_neg, smul_tmul',
      smul_eq_mul, mul_one, sub_eq_add_neg]
  · rintro ⟨x, rfl⟩; rw [Module.End.mem_eigenspace_iff]
    have hJJ := WithComplexAction.j_apply_j hJ x
    simp [map_sub, hJJ, tmul_neg, smul_sub, smul_tmul', smul_eq_mul, neg_tmul, sub_neg_eq_add,
      add_comm]

/-- Elements of the `-i`-eigenspace of `J.baseChange ℂ` are precisely
`{1 ⊗ₜ x + i ⊗ₜ J x | x ∈ V}`. -/
theorem mem_eigenspace_neg_I_iff_exists (J : Module.End ℝ V) (hJ : J ^ 2 = -1) (X : ℂ ⊗[ℝ] V) :
    X ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) ↔
      ∃ x : V, X = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] J x := by
  constructor
  · intro hX; refine ⟨rePart V X, ?_⟩
    have hre := congrArg (rePart V) (Module.End.mem_eigenspace_iff.mp hX)
    simp only [rePart_baseChange, neg_smul, map_neg, rePart_I_smul, neg_neg] at hre
    conv_lhs => rw [eq_realEmbed_add_I_smul X]
    rw [← hre, realEmbed_apply, realEmbed_apply, smul_tmul', smul_eq_mul, mul_one]
  · rintro ⟨x, rfl⟩; rw [Module.End.mem_eigenspace_iff]
    have hJJ := WithComplexAction.j_apply_j hJ x
    simp [map_add, hJJ, tmul_neg, smul_add, neg_smul, smul_tmul', smul_eq_mul, neg_tmul, add_comm]

/-- Direct-sum decomposition `ℂ ⊗[ℝ] V = L_i ⊕ L_{-i}` for any `J` with `J ^ 2 = -1`. -/
theorem isCompl_eigenspace_I_neg_I (J : Module.End ℝ V) (hJ : J ^ 2 = -1) :
    IsCompl (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
      (Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) := by
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro X hX
    rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff] at hX
    have h2I : (2 * Complex.I : ℂ) • X = 0 := by
      have heq : Complex.I • X = (-Complex.I) • X := hX.1.symm.trans hX.2
      rwa [neg_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← two_mul] at heq
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    simpa [inv_smul_smul₀ hne] using congrArg (fun v : ℂ ⊗[ℝ] V ↦ (2 * Complex.I : ℂ)⁻¹ • v) h2I
  · rw [codisjoint_iff, Submodule.eq_top_iff']; intro X
    let X₁ : ℂ ⊗[ℝ] V := (2⁻¹ : ℂ) • (X - Complex.I • J.baseChange ℂ X)
    let X₂ : ℂ ⊗[ℝ] V := (2⁻¹ : ℂ) • (X + Complex.I • J.baseChange ℂ X)
    have hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by
      rw [Module.End.mem_eigenspace_iff]; dsimp [X₁]
      rw [map_smul, map_sub, map_smul, j_baseChange_sq J hJ X, smul_neg, sub_neg_eq_add,
        smul_comm Complex.I (2⁻¹ : ℂ), smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
        sub_neg_eq_add, add_comm]
    have hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by
      rw [Module.End.mem_eigenspace_iff]; dsimp [X₂]
      rw [map_smul, map_add, map_smul, j_baseChange_sq J hJ X, smul_neg, ← sub_eq_add_neg,
        smul_comm (-Complex.I) (2⁻¹ : ℂ), smul_add, neg_smul, smul_smul]
      simp [neg_mul, Complex.I_mul_I, add_comm, sub_eq_add_neg]
    have hsum : X₁ + X₂ = X := by
      dsimp [X₁, X₂]; rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ X, smul_smul]; norm_num
    rw [← hsum]; exact Submodule.add_mem_sup hX₁ hX₂

end ComplexActionAndEigenspaces

end Papers.arxiv_2101_01113
