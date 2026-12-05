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

public import Papers.arxiv_2101_01113.ProductStructures
public import Papers.arxiv_2101_01113.Complexification

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Complex and Strict Complex Structures on $3$-Bihom-Lie Algebras

This module formalizes Section 4.1 and Section 4.2 of Juan Li, Ying Hou, and Liangyun Chen,
*Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), covering:
- Almost complex and complex structures (`IsAlmostComplexStructure`, `IsComplexStructure`) and
  their Nijenhuis operator characterization (Def. 4.1, Rem. 4.2, lines 489–502);
- Complexification `baseChange`, `±i`-eigenspace Bihom subalgebras `iSubalgebra` and
  `negISubalgebra`, and `exists_complexStructure_iff` (Rem. 4.4, Thm. 4.5, lines 518–573);
- Strict complex structures `IsStrictComplexStructure`, vanishing of `[L_i, L_i, L_{-i}]` and
  `[L_{-i}, L_{-i}, L_i]`, `exists_strictComplexStructure_iff`, and the induced complex
  $3$-Bihom-Lie algebra `toComplexBihom3LieAlgebra` (Prop. 4.6–Cor. 4.8, lines 575–658);
- The deformed bracket `deformedBracket`, eq. `(fai)` `phiEquiv_bracket`, `deformedAlgebra`,
  `deformedComplexBihomEquiv`, and `isStrictComplexStructure_iff_deformedBracket_eq`
  (Section 4.2).

## Main declarations

- `Bihom3LieAlgebra.IsAlmostComplexStructure`, `Bihom3LieAlgebra.IsComplexStructure`,
  `Bihom3LieAlgebra.isComplexStructure_iff_isNijenhuisOp`: almost complex and complex structures
  and their Nijenhuis operator characterization.
- `Bihom3LieAlgebra.IsComplexStructure.iSubalgebra`,
  `Bihom3LieAlgebra.IsComplexStructure.negISubalgebra`,
  `Bihom3LieAlgebra.exists_complexStructure_iff`: `±i`-eigenspace Bihom subalgebras and
  complexification decomposition `L_ℂ = Q ⊕ σ(Q)`.
- `Bihom3LieAlgebra.IsStrictComplexStructure`,
  `Bihom3LieAlgebra.exists_strictComplexStructure_iff`,
  `Bihom3LieAlgebra.IsStrictComplexStructure.toComplexBihom3LieAlgebra`: strict complex structures,
  complexification decomposition, and induced complex $3$-Bihom-Lie algebra.
- `Bihom3LieAlgebra.deformedBracket`, `Bihom3LieAlgebra.IsComplexStructure.deformedAlgebra`,
  `Bihom3LieAlgebra.IsComplexStructure.deformedComplexBihomEquiv`,
  `Bihom3LieAlgebra.isStrictComplexStructure_iff_deformedBracket_eq`: deformed bracket `[·, ·, ·]_J`
  and isomorphism with `L_i`.

## Source correspondence

From `main.tex` (Sections 4.1–4.2, `arXiv:2101.01113v1`):
- Definition 4.1 (`\label{4.1}`, l. 489–497), Remark 4.2 (l. 499–502):
  `IsAlmostComplexStructure`, `IsComplexStructure`, `isComplexStructure_iff_isNijenhuisOp`,
  `IsNijenhuisOp.isComplexStructure`.
- Remark 4.4 (`\label{re4.4}`, l. 518–524), Theorem 4.5 (`\label{thm4}`, l. 526–573):
  `IsComplexStructure.baseChange`, `exists_complexStructure_iff`.
- Proposition 4.6 (`\label{prop4.6}`, l. 575–582), Definition 4.7 (l. 595–598),
  Corollary 4.8 (l. 600–639), lines 652–658:
  `IsStrictComplexStructure.isComplexStructure`, `IsStrictComplexStructure`,
  `exists_strictComplexStructure_iff`, `IsStrictComplexStructure.toComplexBihom3LieAlgebra`.
- Equation `(J)` (`\label{J}`, l. 660–664), Proposition 4.9 (`\label{prop4.9}`, l. 666–710),
  Proposition 4.10 (l. 712–739): `deformedBracket`, `IsComplexStructure.phiEquiv_bracket`,
  `IsComplexStructure.deformedAlgebra`,
  `IsComplexStructure.isStrictComplexStructure_deformedAlgebra`,
  `IsComplexStructure.deformedComplexBihomEquiv`, `isStrictComplexStructure_iff_deformedBracket_eq`.

## Formalization notes

None in Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

namespace Bihom3LieAlgebra

/-! ### 1. Almost Complex and Complex Structures -/

section Definitions

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
  (L : Bihom3LieAlgebra R V)

/-- An *almost complex structure* on a $3$-Bihom-Lie algebra `L` is an `R`-linear endomorphism
`J : Module.End R V` satisfying `J ^ 2 = -1`, `α ∘ J = J ∘ α`, and `β ∘ J = J ∘ β`. -/
@[expose]
def IsAlmostComplexStructure (J : Module.End R V) : Prop :=
  J ^ 2 = -1 ∧ L.alpha.comp J = J.comp L.alpha ∧ L.beta.comp J = J.comp L.beta

/-- Definitional unfolding of `Bihom3LieAlgebra.IsAlmostComplexStructure`. -/
theorem isAlmostComplexStructure_def (J : Module.End R V) :
    L.IsAlmostComplexStructure J =
      (J ^ 2 = -1 ∧ L.alpha.comp J = J.comp L.alpha ∧ L.beta.comp J = J.comp L.beta) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsAlmostComplexStructure`. -/
@[simp, grind =]
theorem isAlmostComplexStructure_iff (J : Module.End R V) :
    L.IsAlmostComplexStructure J ↔
      J ^ 2 = -1 ∧ L.alpha.comp J = J.comp L.alpha ∧ L.beta.comp J = J.comp L.beta := Iff.rfl

/-- A *complex structure* on a $3$-Bihom-Lie algebra `L` is an almost complex structure `J`
satisfying the integrability equation
`J [x, y, z] = -[Jx, Jy, Jz] + [Jx, y, z] + [x, Jy, z] + [x, y, Jz]
  + J [Jx, Jy, z] + J [x, Jy, Jz] + J [Jx, y, Jz]`. -/
@[expose]
def IsComplexStructure (J : Module.End R V) : Prop :=
  L.IsAlmostComplexStructure J ∧
  ∀ x y z : V,
    J (L.bracket x y z) =
      -L.bracket (J x) (J y) (J z) + L.bracket (J x) y z + L.bracket x (J y) z +
      L.bracket x y (J z) + J (L.bracket (J x) (J y) z) +
      J (L.bracket x (J y) (J z)) + J (L.bracket (J x) y (J z))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsComplexStructure`. -/
theorem isComplexStructure_def (J : Module.End R V) :
    L.IsComplexStructure J =
      (L.IsAlmostComplexStructure J ∧
        ∀ x y z : V,
          J (L.bracket x y z) =
            -L.bracket (J x) (J y) (J z) + L.bracket (J x) y z + L.bracket x (J y) z +
            L.bracket x y (J z) + J (L.bracket (J x) (J y) z) +
            J (L.bracket x (J y) (J z)) + J (L.bracket (J x) y (J z))) := rfl

/-- Characterization of `Bihom3LieAlgebra.IsComplexStructure`. -/
@[simp, grind =]
theorem isComplexStructure_iff (J : Module.End R V) :
    L.IsComplexStructure J ↔
      L.IsAlmostComplexStructure J ∧
      ∀ x y z : V,
        J (L.bracket x y z) =
          -L.bracket (J x) (J y) (J z) + L.bracket (J x) y z + L.bracket x (J y) z +
          L.bracket x y (J z) + J (L.bracket (J x) (J y) z) +
          J (L.bracket x (J y) (J z)) + J (L.bracket (J x) y (J z)) := Iff.rfl

private theorem apply_sq_eq_neg {J : Module.End R V} (hsq : J ^ 2 = -1) (w : V) : J (J w) = -w := by
  simpa [pow_two, mul_apply_eq_comp] using LinearMap.congr_fun hsq w

/-- An almost complex structure `J` is a complex structure if and only if `J` is a Nijenhuis
operator on `L`. -/
theorem isComplexStructure_iff_isNijenhuisOp {J : Module.End R V}
    (hJ : L.IsAlmostComplexStructure J) :
    L.IsComplexStructure J ↔ L.IsNijenhuisOp J := by
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1
  have hcube : ∀ w : V, J (J (J w)) = -J w := fun w ↦ by rw [hsq]
  rw [isComplexStructure_iff, isNijenhuisOp_def]
  refine ⟨fun ⟨_, hbr⟩ ↦ ⟨hJ.2.1, hJ.2.2, fun x y z ↦ ?_⟩, fun ⟨_, _, hnij⟩ ↦ ⟨hJ, fun x y z ↦ ?_⟩⟩
  · have h := hbr x y z
    rw [hcube, hsq, hsq, hsq, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add]
    calc L.bracket (J x) (J y) (J z)
        = -(J (L.bracket x y z)) + J (L.bracket (J x) (J y) z) + J (L.bracket (J x) y (J z)) +
            J (L.bracket x (J y) (J z)) + L.bracket (J x) y z + L.bracket x (J y) z +
            L.bracket x y (J z) := by rw [h]; abel
      _ = _ := by abel
  · have h := hnij x y z
    rw [hsq, hsq, hsq, hcube, sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add] at h
    calc J (L.bracket x y z)
        = -(L.bracket (J x) (J y) (J z)) + J (L.bracket (J x) (J y) z) +
            J (L.bracket (J x) y (J z)) + J (L.bracket x (J y) (J z)) +
            L.bracket (J x) y z + L.bracket x (J y) z + L.bracket x y (J z) := by rw [h]; abel
      _ = _ := by abel

/-- A Nijenhuis operator `J` satisfying `J ^ 2 = -1` is a complex structure. -/
theorem IsNijenhuisOp.isComplexStructure {L : Bihom3LieAlgebra R V} {J : Module.End R V}
    (hN : L.IsNijenhuisOp J) (hsq : J ^ 2 = -1) : L.IsComplexStructure J :=
  (L.isComplexStructure_iff_isNijenhuisOp ⟨hsq, hN.1, hN.2.1⟩).mpr hN

/-- A *strict complex structure* on a $3$-Bihom-Lie algebra `L` is an almost complex structure `J`
satisfying `J [x, y, z] = [J x, y, z]` for all `x, y, z ∈ L`. -/
@[expose]
def IsStrictComplexStructure (J : Module.End R V) : Prop :=
  L.IsAlmostComplexStructure J ∧
  ∀ x y z : V, J (L.bracket x y z) = L.bracket (J x) y z

/-- Definitional unfolding of `Bihom3LieAlgebra.IsStrictComplexStructure`. -/
theorem isStrictComplexStructure_def (J : Module.End R V) :
    L.IsStrictComplexStructure J =
      (L.IsAlmostComplexStructure J ∧ ∀ x y z : V, J (L.bracket x y z) = L.bracket (J x) y z) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsStrictComplexStructure`. -/
@[simp, grind =]
theorem isStrictComplexStructure_iff (J : Module.End R V) :
    L.IsStrictComplexStructure J ↔
      L.IsAlmostComplexStructure J ∧ ∀ x y z : V, J (L.bracket x y z) = L.bracket (J x) y z :=
  Iff.rfl

/-- Every strict complex structure is a complex structure. -/
theorem IsStrictComplexStructure.isComplexStructure {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsStrictComplexStructure J) : L.IsComplexStructure J := by
  refine ⟨hJ.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, J (J w) = -w := apply_sq_eq_neg hJ.1.1
  calc J (L.bracket x y z)
      = -L.bracket (J x) (J y) (J z) + J (L.bracket x y z) + L.bracket x (J y) z +
          L.bracket x y (J z) - L.bracket x (J y) z + L.bracket (J x) (J y) (J z) -
          L.bracket x y (J z) := by abel
    _ = -L.bracket (J x) (J y) (J z) + L.bracket (J x) y z + L.bracket x (J y) z +
        L.bracket x y (J z) + L.bracket (J (J x)) (J y) z + L.bracket (J x) (J y) (J z) +
        L.bracket (J (J x)) y (J z) := by
          rw [← hJ.2 x y z, hsq]; simp only [map_neg, LinearMap.neg_apply]; abel
    _ = -L.bracket (J x) (J y) (J z) + L.bracket (J x) y z + L.bracket x (J y) z +
        L.bracket x y (J z) + J (L.bracket (J x) (J y) z) +
        J (L.bracket x (J y) (J z)) + J (L.bracket (J x) y (J z)) := by
          rw [← hJ.2 (J x) (J y) z, ← hJ.2 x (J y) (J z), ← hJ.2 (J x) y (J z)]

/-- When `α` and `β` are surjective and `J` is a strict complex structure,
`J [x, y, z] = [x, J y, z]`. -/
theorem IsStrictComplexStructure.bracket_mid {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) (x y z : V) :
    J (L.bracket x y z) = L.bracket x (J y) z := by
  obtain ⟨x', rfl⟩ := hβ x; obtain ⟨y', rfl⟩ := hβ y; obtain ⟨z', rfl⟩ := hα z
  have hβJ : J (L.beta y') = L.beta (J y') := LinearMap.congr_fun hJ.1.2.2.symm y'
  calc J (L.bracket (L.beta x') (L.beta y') (L.alpha z'))
      = J (-L.bracket (L.beta y') (L.beta x') (L.alpha z')) := by rw [L.bihom_skew_left]
    _ = -L.bracket (J (L.beta y')) (L.beta x') (L.alpha z') := by rw [map_neg, hJ.2]
    _ = -L.bracket (L.beta (J y')) (L.beta x') (L.alpha z') := by rw [hβJ]
    _ = L.bracket (L.beta x') (L.beta (J y')) (L.alpha z') := by rw [L.bihom_skew_left, neg_neg]
    _ = L.bracket (L.beta x') (J (L.beta y')) (L.alpha z') := by rw [hβJ]

/-- When `α` and `β` are surjective and `J` is a strict complex structure,
`J [x, y, z] = [x, y, J z]`. -/
theorem IsStrictComplexStructure.bracket_right {L : Bihom3LieAlgebra R V}
    {J : Module.End R V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) (x y z : V) :
    J (L.bracket x y z) = L.bracket x y (J z) := by
  obtain ⟨x', rfl⟩ := hβ x; obtain ⟨y', rfl⟩ := hβ y; obtain ⟨z', rfl⟩ := hα z
  have hαJ : J (L.alpha z') = L.alpha (J z') := LinearMap.congr_fun hJ.1.2.1.symm z'
  have hβJ : J (L.beta z') = L.beta (J z') := LinearMap.congr_fun hJ.1.2.2.symm z'
  calc J (L.bracket (L.beta x') (L.beta y') (L.alpha z'))
      = J (L.bracket (L.beta z') (L.beta x') (L.alpha y')) := by rw [L.bihom_skew_cyclic]
    _ = L.bracket (J (L.beta z')) (L.beta x') (L.alpha y') := hJ.2 _ _ _
    _ = L.bracket (L.beta (J z')) (L.beta x') (L.alpha y') := by rw [hβJ]
    _ = L.bracket (L.beta x') (L.beta y') (L.alpha (J z')) := (L.bihom_skew_cyclic _ _ _).symm
    _ = L.bracket (L.beta x') (L.beta y') (J (L.alpha z')) := by rw [hαJ]

end Definitions

/-! ### 2. Complexification and Eigenspace Decomposition -/

section RealStructures

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

open TensorProduct

/-- Induction principle for additive properties of three vectors in `ℂ ⊗[ℝ] V`. -/
theorem tmul_three_induction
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

/-- An almost complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on
`L.complexify`. -/
theorem IsAlmostComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsAlmostComplexStructure J) :
    L.complexify.IsAlmostComplexStructure (J.baseChange ℂ) := by
  refine ⟨AlgebraTensorModule.ext fun z x ↦ ?_, ?_, ?_⟩
  · simp [pow_two, mul_apply_eq_comp, apply_sq_eq_neg hJ.1 x, tmul_neg]
  · rw [L.complexify_alpha_eq, ← LinearMap.baseChange_comp, hJ.2.1, LinearMap.baseChange_comp]
  · rw [L.complexify_beta_eq, ← LinearMap.baseChange_comp, hJ.2.2, LinearMap.baseChange_comp]

/-- `J.baseChange ℂ` is an almost complex structure on `L.complexify` if and only if `J` is an
almost complex structure on `L`. -/
theorem isAlmostComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    L.complexify.IsAlmostComplexStructure (J.baseChange ℂ) ↔ L.IsAlmostComplexStructure J := by
  refine ⟨fun ⟨hsq, hα, hβ⟩ ↦ ⟨?_, ?_, ?_⟩, IsAlmostComplexStructure.baseChange⟩
  · ext x; apply realEmbed_injective
    simpa [pow_two, mul_apply_eq_comp, realEmbed_apply, tmul_neg] using
      LinearMap.congr_fun hsq ((1 : ℂ) ⊗ₜ[ℝ] x)
  · ext x; apply realEmbed_injective
    simpa [LinearMap.comp_apply, L.complexify_alpha_eq, realEmbed_apply] using
      LinearMap.congr_fun hα ((1 : ℂ) ⊗ₜ[ℝ] x)
  · ext x; apply realEmbed_injective
    simpa [LinearMap.comp_apply, L.complexify_beta_eq, realEmbed_apply] using
      LinearMap.congr_fun hβ ((1 : ℂ) ⊗ₜ[ℝ] x)

private def complexEqGap (M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)) (T : Module.End ℂ (ℂ ⊗[ℝ] V))
    (X Y Z : ℂ ⊗[ℝ] V) : ℂ ⊗[ℝ] V :=
  T (M.bracket X Y Z) -
    (-M.bracket (T X) (T Y) (T Z) + M.bracket (T X) Y Z + M.bracket X (T Y) Z +
      M.bracket X Y (T Z) + T (M.bracket (T X) (T Y) Z) +
      T (M.bracket X (T Y) (T Z)) + T (M.bracket (T X) Y (T Z)))

private theorem complexEqGap_add₁ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (X₁ X₂ Y Z : ℂ ⊗[ℝ] V) :
    complexEqGap M T (X₁ + X₂) Y Z = complexEqGap M T X₁ Y Z + complexEqGap M T X₂ Y Z := by
  simp only [complexEqGap, map_add, LinearMap.add_apply]; abel

private theorem complexEqGap_add₂ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (X Y₁ Y₂ Z : ℂ ⊗[ℝ] V) :
    complexEqGap M T X (Y₁ + Y₂) Z = complexEqGap M T X Y₁ Z + complexEqGap M T X Y₂ Z := by
  simp only [complexEqGap, map_add, LinearMap.add_apply]; abel

private theorem complexEqGap_add₃ {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} (X Y Z₁ Z₂ : ℂ ⊗[ℝ] V) :
    complexEqGap M T X Y (Z₁ + Z₂) = complexEqGap M T X Y Z₁ + complexEqGap M T X Y Z₂ := by
  simp only [complexEqGap, map_add]; abel

private theorem complexEqGap_baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) (X Y Z : ℂ ⊗[ℝ] V) :
    complexEqGap L.complexify (J.baseChange ℂ) X Y Z = 0 := by
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃
    simp only [complexEqGap, LinearMap.baseChange_tmul, Bihom3LieAlgebra.complexify_bracket_tmul,
      ← tmul_neg, ← tmul_add, hJ.2 x₁ x₂ x₃, sub_self]
  · intro _ _ _ _ h₁ h₂; rw [complexEqGap_add₁, h₁, h₂, add_zero]
  · intro _ _ _ _ h₁ h₂; rw [complexEqGap_add₂, h₁, h₂, add_zero]
  · intro _ _ _ _ h₁ h₂; rw [complexEqGap_add₃, h₁, h₂, add_zero]

/-- A complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on `L.complexify`. -/
theorem IsComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) :
    L.complexify.IsComplexStructure (J.baseChange ℂ) :=
  ⟨hJ.1.baseChange, fun X Y Z ↦ sub_eq_zero.mp (complexEqGap_baseChange hJ X Y Z)⟩

/-- `J.baseChange ℂ` is a complex structure on `L.complexify` iff `J` is one on `L`. -/
theorem isComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    L.complexify.IsComplexStructure (J.baseChange ℂ) ↔ L.IsComplexStructure J := by
  refine ⟨fun ⟨halm, hbr⟩ ↦
    ⟨(L.isAlmostComplexStructure_baseChange_iff J).mp halm, fun x y z ↦ ?_⟩,
    IsComplexStructure.baseChange⟩
  apply realEmbed_injective
  simpa [realEmbed_apply, ← tmul_neg, ← tmul_add] using
    hbr ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)

private theorem eigenspace_isSubalgebra_of_sq_eq_neg_one {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) {μ : ℂ} (hμ : μ ^ 2 = -1) :
    L.complexify.IsSubalgebra (Module.End.eigenspace (J.baseChange ℂ) μ) := by
  have hJC := hJ.baseChange
  have hsq : μ * μ = -1 := by simpa [pow_two] using hμ
  refine ⟨fun _ hX ↦ Module.End.mapsTo_genEigenspace_of_comm (hJC.1.2.1.symm : Commute _ _) μ 1 hX,
    fun _ hX ↦ Module.End.mapsTo_genEigenspace_of_comm (hJC.1.2.2.symm : Commute _ _) μ 1 hX,
    fun X hX Y hY Z hZ ↦ ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hX hY hZ ⊢
  have hbr := hJC.2 X Y Z
  rw [hX, hY, hZ] at hbr
  simp only [map_smul, LinearMap.smul_apply, smul_smul, hsq, neg_smul, one_smul,
    map_neg, LinearMap.neg_apply] at hbr
  refine cancel_four_smul (K := ℂ) ?_
  calc (4 : ℂ) • J.baseChange ℂ (L.complexify.bracket X Y Z)
      = J.baseChange ℂ (L.complexify.bracket X Y Z) + J.baseChange ℂ (L.complexify.bracket X Y Z) +
          J.baseChange ℂ (L.complexify.bracket X Y Z) +
          J.baseChange ℂ (L.complexify.bracket X Y Z) := by module
    _ = μ • L.complexify.bracket X Y Z + μ • L.complexify.bracket X Y Z +
          μ • L.complexify.bracket X Y Z + μ • L.complexify.bracket X Y Z := by
        nth_rw 1 [hbr]; module
    _ = (4 : ℂ) • (μ • L.complexify.bracket X Y Z) := by module

/-- The `+i`-eigenspace of `J.baseChange ℂ` is a Bihom subalgebra of `L.complexify`. -/
def IsComplexStructure.iSubalgebra {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) : BihomSubalgebra L.complexify :=
  ⟨Module.End.eigenspace (J.baseChange ℂ) Complex.I,
    eigenspace_isSubalgebra_of_sq_eq_neg_one hJ Complex.I_sq⟩

@[simp] theorem IsComplexStructure.iSubalgebra_toSubmodule {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.iSubalgebra.toSubmodule = Module.End.eigenspace (J.baseChange ℂ) Complex.I := by rfl

@[simp] theorem IsComplexStructure.mem_iSubalgebra {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) {X : ℂ ⊗[ℝ] V} :
    X ∈ hJ.iSubalgebra ↔ X ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := by rfl

/-- The `-i`-eigenspace of `J.baseChange ℂ` is a Bihom subalgebra of `L.complexify`. -/
def IsComplexStructure.negISubalgebra {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) : BihomSubalgebra L.complexify :=
  ⟨Module.End.eigenspace (J.baseChange ℂ) (-Complex.I),
    eigenspace_isSubalgebra_of_sq_eq_neg_one hJ (by simp [pow_two, Complex.I_mul_I])⟩

@[simp] theorem IsComplexStructure.negISubalgebra_toSubmodule {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.negISubalgebra.toSubmodule = Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by rfl

@[simp] theorem IsComplexStructure.mem_negISubalgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) {X : ℂ ⊗[ℝ] V} :
    X ∈ hJ.negISubalgebra ↔ X ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) := by rfl

/-- Given a complementary decomposition `ℂ ⊗[ℝ] V = Q ⊕ P`, the `ℂ`-linear endomorphism acting as
`+i` on `Q` and `-i` on `P`. -/
noncomputable def complexOfIsCompl {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hcompl : IsCompl Q P) : Module.End ℂ (ℂ ⊗[ℝ] V) :=
  LinearMap.ofIsCompl hcompl (Complex.I • Q.subtype) ((-Complex.I) • P.subtype)

@[simp] theorem complexOfIsCompl_apply_left {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hcompl : IsCompl Q P) {X : ℂ ⊗[ℝ] V} (hX : X ∈ Q) :
    complexOfIsCompl hcompl X = Complex.I • X :=
  LinearMap.ofIsCompl_apply_left hcompl ⟨X, hX⟩

@[simp] theorem complexOfIsCompl_apply_right {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hcompl : IsCompl Q P) {Y : ℂ ⊗[ℝ] V} (hY : Y ∈ P) :
    complexOfIsCompl hcompl Y = (-Complex.I) • Y :=
  LinearMap.ofIsCompl_apply_right hcompl ⟨Y, hY⟩

/-- The endomorphism `complexOfIsCompl hcompl` satisfies `J_ℂ ^ 2 = -1`. -/
theorem complexOfIsCompl_sq {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)} (hcompl : IsCompl Q P) :
    complexOfIsCompl hcompl ^ 2 = -1 := by
  apply LinearMap.ext; intro Z
  obtain ⟨X, hX, Y, hY, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := Z))
  have hXI : Complex.I • X ∈ Q := Q.smul_mem Complex.I hX
  have hYI : (-Complex.I) • Y ∈ P := P.smul_mem (-Complex.I) hY
  simp only [pow_two, mul_apply_eq_comp, map_add, complexOfIsCompl_apply_left hcompl hX,
    complexOfIsCompl_apply_right hcompl hY, complexOfIsCompl_apply_left hcompl hXI,
    complexOfIsCompl_apply_right hcompl hYI, smul_smul, Complex.I_mul_I, neg_mul_neg,
    neg_one_smul, LinearMap.neg_apply, one_apply_eq_self]

private theorem isCompl_end_comm {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)} (hcompl : IsCompl Q P)
    (T f : Module.End ℂ (ℂ ⊗[ℝ] V)) (c₁ c₂ : ℂ) (hTQ : ∀ X ∈ Q, T X = c₁ • X)
    (hTP : ∀ Y ∈ P, T Y = c₂ • Y) (hfQ : ∀ X ∈ Q, f X ∈ Q) (hfP : ∀ Y ∈ P, f Y ∈ P) :
    f.comp T = T.comp f := by
  apply LinearMap.ext; intro Z
  obtain ⟨X, hX, Y, hY, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := Z))
  simp only [LinearMap.comp_apply, map_add, hTQ X hX, hTP Y hY, hTQ (f X) (hfQ X hX),
    hTP (f Y) (hfP Y hY), map_smul]

/-- When `P = σ(Q)`, `complexOfIsCompl hcompl` commutes with complex conjugation `σ`. -/
theorem complexOfIsCompl_conj {Q P : Submodule ℂ (ℂ ⊗[ℝ] V)}
    (hcompl : IsCompl Q P) (hPQ : P = Q.map (conjEquiv V).toLinearMap) (Z : ℂ ⊗[ℝ] V) :
    conjEquiv V (complexOfIsCompl hcompl Z) = complexOfIsCompl hcompl (conjEquiv V Z) := by
  obtain ⟨X, hX, Y, hY, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top (x := Z))
  have hcX : conjEquiv V X ∈ P := by rw [hPQ]; exact ⟨X, hX, rfl⟩
  have hcY : conjEquiv V Y ∈ Q := by
    rcases (hPQ ▸ hY) with ⟨X', hX', rfl⟩; simpa [conjEquiv_conjEquiv] using hX'
  simp only [map_add, complexOfIsCompl_apply_left hcompl hX,
    complexOfIsCompl_apply_right hcompl hY, complexOfIsCompl_apply_left hcompl hcY,
    complexOfIsCompl_apply_right hcompl hcX, map_smulₛₗ, map_neg, Complex.conj_I,
    neg_neg, add_comm]

private theorem complexEqGap_of_pure {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {X₁ X₂ X₃ : ℂ ⊗[ℝ] V} {μ : ℂ} (hμ : μ * μ = -1)
    (h1 : T X₁ = μ • X₁) (h2 : T X₂ = μ • X₂) (h3 : T X₃ = μ • X₃)
    (hb : T (M.bracket X₁ X₂ X₃) = μ • M.bracket X₁ X₂ X₃) :
    complexEqGap M T X₁ X₂ X₃ = 0 := by
  simp only [complexEqGap, h1, h2, h3, map_smul, LinearMap.smul_apply, hb, smul_smul, hμ,
    neg_smul, one_smul, map_neg, LinearMap.neg_apply]
  module

private theorem complexEqGap_of_mixed {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {T : Module.End ℂ (ℂ ⊗[ℝ] V)} {X₁ X₂ X₃ : ℂ ⊗[ℝ] V} {a₁ a₂ a₃ : ℂ}
    (h1 : T X₁ = a₁ • X₁) (h2 : T X₂ = a₂ • X₂) (h3 : T X₃ = a₃ • X₃)
    (hsum : -(a₁ * a₂ * a₃) + a₁ + a₂ + a₃ = 0)
    (hprod : a₁ * a₂ + a₁ * a₃ + a₂ * a₃ = 1) :
    complexEqGap M T X₁ X₂ X₃ = 0 := by
  simp only [complexEqGap, h1, h2, h3, map_smul, LinearMap.smul_apply, smul_smul]
  calc T (M.bracket X₁ X₂ X₃) - (-((a₃ * (a₂ * a₁)) • M.bracket X₁ X₂ X₃) +
          a₁ • M.bracket X₁ X₂ X₃ + a₂ • M.bracket X₁ X₂ X₃ + a₃ • M.bracket X₁ X₂ X₃ +
          (a₂ * a₁) • T (M.bracket X₁ X₂ X₃) + (a₃ * a₂) • T (M.bracket X₁ X₂ X₃) +
          (a₃ * a₁) • T (M.bracket X₁ X₂ X₃))
      = (1 - (a₁ * a₂ + a₁ * a₃ + a₂ * a₃)) • T (M.bracket X₁ X₂ X₃) -
          (-(a₁ * a₂ * a₃) + a₁ + a₂ + a₃) • M.bracket X₁ X₂ X₃ := by module
    _ = 0 := by rw [hsum, hprod, sub_self, zero_smul, zero_smul, sub_self]

/-- Given complementary Bihom subalgebras `Q, P` of `L.complexify`, `complexOfIsCompl hcompl` is
a complex structure on `L.complexify`. -/
theorem complexOfIsCompl_isComplexStructure {L : Bihom3LieAlgebra ℝ V}
    {Q P : BihomSubalgebra L.complexify} (hcompl : IsCompl Q.toSubmodule P.toSubmodule) :
    L.complexify.IsComplexStructure (complexOfIsCompl hcompl) := by
  let T := complexOfIsCompl hcompl
  have hL : ∀ X ∈ Q.toSubmodule, T X = Complex.I • X :=
    fun _ hX ↦ complexOfIsCompl_apply_left hcompl hX
  have hR : ∀ Y ∈ P.toSubmodule, T Y = (-Complex.I) • Y :=
    fun _ hY ↦ complexOfIsCompl_apply_right hcompl hY
  refine ⟨⟨complexOfIsCompl_sq hcompl,
      isCompl_end_comm hcompl _ L.complexify.alpha _ _ hL hR
        (fun _ ↦ Q.alpha_mem) (fun _ ↦ P.alpha_mem),
      isCompl_end_comm hcompl _ L.complexify.beta _ _ hL hR
        (fun _ ↦ Q.beta_mem) (fun _ ↦ P.beta_mem)⟩,
    fun X Y Z ↦ sub_eq_zero.mp ?_⟩
  apply trilinear_eq_of_isCompl hcompl (fun u v w ↦ complexEqGap L.complexify T u v w = 0)
  intro X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ X₃ hX₃ Y₃ hY₃
  have hM : ∀ {Z₁ Z₂ Z₃ : ℂ ⊗[ℝ] V} {a₁ a₂ a₃ : ℂ},
      T Z₁ = a₁ • Z₁ → T Z₂ = a₂ • Z₂ → T Z₃ = a₃ • Z₃ →
      -(a₁ * a₂ * a₃) + a₁ + a₂ + a₃ = 0 → a₁ * a₂ + a₁ * a₃ + a₂ * a₃ = 1 →
      complexEqGap L.complexify T Z₁ Z₂ Z₃ = 0 :=
    fun h1 h2 h3 hs hp ↦ complexEqGap_of_mixed h1 h2 h3 hs hp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact hI
  have h111 := complexEqGap_of_pure (M := L.complexify) (T := T) hI
    (hL _ hX₁) (hL _ hX₂) (hL _ hX₃) (hL _ (Q.bracket_mem hX₁ hX₂ hX₃))
  have h222 := complexEqGap_of_pure (M := L.complexify) (T := T) hI2
    (hR _ hY₁) (hR _ hY₂) (hR _ hY₃) (hR _ (P.bracket_mem hY₁ hY₂ hY₃))
  have h211 := hM (hR _ hY₁) (hL _ hX₂) (hL _ hX₃) (by simp [hI]) (by simp [hI])
  have h121 := hM (hL _ hX₁) (hR _ hY₂) (hL _ hX₃) (by simp [hI]) (by simp [hI])
  have h221 := hM (hR _ hY₁) (hR _ hY₂) (hL _ hX₃) (by simp [hI]) (by simp [hI])
  have h112 := hM (hL _ hX₁) (hL _ hX₂) (hR _ hY₃) (by simp [hI]) (by simp [hI])
  have h212 := hM (hR _ hY₁) (hL _ hX₂) (hR _ hY₃) (by simp [hI]) (by simp [hI])
  have h122 := hM (hL _ hX₁) (hR _ hY₂) (hR _ hY₃) (by simp [hI]) (by simp [hI])
  simp only [complexEqGap_add₁, complexEqGap_add₂, complexEqGap_add₃,
    h111, h211, h121, h221, h112, h212, h122, h222, add_zero]

/-- A real $3$-Bihom-Lie algebra `L` admits a complex structure if and only if its complexification
decomposes as `L_ℂ = Q ⊕ P` into two Bihom subalgebras with `P = σ(Q)`. -/
theorem exists_complexStructure_iff (L : Bihom3LieAlgebra ℝ V) :
    Nonempty { J : Module.End ℝ V // L.IsComplexStructure J } ↔
      ∃ Q P : BihomSubalgebra L.complexify,
        IsCompl Q.toSubmodule P.toSubmodule ∧
        P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap := by
  constructor
  · rintro ⟨⟨J, hJ⟩⟩
    exact ⟨hJ.iSubalgebra, hJ.negISubalgebra, isCompl_eigenspace_I_neg_I J hJ.1.1,
      eigenspace_neg_I_eq_map_conjEquiv J⟩
  · rintro ⟨Q, P, hcompl, hPQ⟩
    let Jℂ := complexOfIsCompl hcompl
    have hconj := complexOfIsCompl_conj hcompl hPQ
    let J := restrictToReal Jℂ hconj
    refine ⟨⟨J, (L.isComplexStructure_baseChange_iff J).mp ?_⟩⟩
    rw [baseChange_restrictToReal Jℂ hconj]
    exact complexOfIsCompl_isComplexStructure hcompl

/-! ### 3. Strict Complex Structures and Induced Complex $3$-Bihom-Lie Algebras -/

/-- A strict complex structure `J` on `L` extends `ℂ`-linearly to `J.baseChange ℂ` on
`L.complexify`. -/
theorem IsStrictComplexStructure.baseChange {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsStrictComplexStructure J) :
    L.complexify.IsStrictComplexStructure (J.baseChange ℂ) := by
  refine ⟨hJ.1.baseChange, fun X Y Z ↦ ?_⟩
  apply tmul_three_induction X Y Z
  · intro a₁ a₂ a₃ x₁ x₂ x₃; simp [hJ.2 x₁ x₂ x₃]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  · intro _ _ _ _ h₁ h₂; simp only [map_add, LinearMap.add_apply]; rw [h₁, h₂]
  · intro _ _ _ _ h₁ h₂; simp only [map_add]; rw [h₁, h₂]

/-- `J.baseChange ℂ` is a strict complex structure on `L.complexify` iff `J` is one on `L`. -/
theorem isStrictComplexStructure_baseChange_iff (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    L.complexify.IsStrictComplexStructure (J.baseChange ℂ) ↔ L.IsStrictComplexStructure J := by
  refine ⟨fun ⟨halm, hbr⟩ ↦
    ⟨(L.isAlmostComplexStructure_baseChange_iff J).mp halm, fun x y z ↦ ?_⟩,
    IsStrictComplexStructure.baseChange⟩
  apply realEmbed_injective
  simpa [realEmbed_apply] using hbr ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)

private theorem strict_bracket_eigenspace_opp_eq_zero {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {μ : ℂ} (hμ : μ ≠ 0) {X₁ X₂ Z : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) μ)
    (hZ : Z ∈ Module.End.eigenspace (J.baseChange ℂ) (-μ)) :
    L.complexify.bracket X₁ X₂ Z = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hX₁ hZ
  have hJC := hJ.baseChange
  have h1 : J.baseChange ℂ (L.complexify.bracket X₁ X₂ Z) = μ • L.complexify.bracket X₁ X₂ Z := by
    rw [hJC.2, hX₁]; simp only [map_smul, LinearMap.smul_apply]
  have h2 : J.baseChange ℂ (L.complexify.bracket X₁ X₂ Z) =
      (-μ) • L.complexify.bracket X₁ X₂ Z := by
    rw [hJC.bracket_right (L.complexify_alpha_surjective hα) (L.complexify_beta_surjective hβ),
      hZ, map_smul]
  have heq : μ • L.complexify.bracket X₁ X₂ Z = (-μ) • L.complexify.bracket X₁ X₂ Z :=
    h1.symm.trans h2
  have h2μ : (2 * μ) • L.complexify.bracket X₁ X₂ Z = 0 := by
    rw [two_mul, add_smul]; rw [neg_smul] at heq; exact eq_neg_iff_add_eq_zero.mp heq
  have hne : (2 * μ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hμ
  calc L.complexify.bracket X₁ X₂ Z
      = (2 * μ : ℂ)⁻¹ • ((2 * μ) • L.complexify.bracket X₁ X₂ Z) := (inv_smul_smul₀ hne _).symm
    _ = (2 * μ : ℂ)⁻¹ • 0 := by rw [h2μ]
    _ = 0 := smul_zero _

/-- When `α, β` are surjective and `J` is a strict complex structure, `[L_i, L_i, L_{-i}] = 0`. -/
theorem IsStrictComplexStructure.bracket_i_i_neg_i_eq_zero {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {X₁ X₂ Y₃ : ℂ ⊗[ℝ] V}
    (hX₁ : X₁ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (_hX₂ : X₂ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hY₃ : Y₃ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I)) :
    L.complexify.bracket X₁ X₂ Y₃ = 0 :=
  strict_bracket_eigenspace_opp_eq_zero hJ hα hβ Complex.I_ne_zero hX₁ hY₃

/-- When `α, β` are surjective and `J` is a strict complex structure,
`[L_{-i}, L_{-i}, L_i] = 0`. -/
theorem IsStrictComplexStructure.bracket_neg_i_neg_i_i_eq_zero {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {Y₁ Y₂ X₃ : ℂ ⊗[ℝ] V}
    (hY₁ : Y₁ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (_hY₂ : Y₂ ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I))
    (hX₃ : X₃ ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I) :
    L.complexify.bracket Y₁ Y₂ X₃ = 0 :=
  strict_bracket_eigenspace_opp_eq_zero hJ hα hβ (neg_ne_zero.mpr Complex.I_ne_zero) hY₁
    (by simpa [neg_neg] using hX₃)

private theorem mixed_vanish_of_eigenspace {M : Bihom3LieAlgebra ℂ (ℂ ⊗[ℝ] V)}
    {E : Module.End ℂ (ℂ ⊗[ℝ] V)} (hsq : E ^ 2 = 1)
    (hαE : M.alpha.comp E = E.comp M.alpha) (hβE : M.beta.comp E = E.comp M.beta)
    (hα : Function.Surjective M.alpha) (hβ : Function.Surjective M.beta)
    {μ ν : ℂ} (hμ : μ ^ 2 = 1) (hν : ν ^ 2 = 1)
    (h : ∀ a ∈ E.eigenspace μ, ∀ b ∈ E.eigenspace μ, ∀ c ∈ E.eigenspace ν, M.bracket a b c = 0) :
    (∀ a ∈ E.eigenspace μ, ∀ c ∈ E.eigenspace ν, ∀ b ∈ E.eigenspace μ, M.bracket a c b = 0) ∧
    (∀ c ∈ E.eigenspace ν, ∀ a ∈ E.eigenspace μ, ∀ b ∈ E.eigenspace μ, M.bracket c a b = 0) := by
  have mapB : ∀ {c : ℂ} {x : ℂ ⊗[ℝ] V}, x ∈ E.eigenspace c → M.beta x ∈ E.eigenspace c :=
    fun {c _} hx ↦ Module.End.mapsTo_genEigenspace_of_comm (hβE.symm : Commute E M.beta) c 1 hx
  have mapA : ∀ {c : ℂ} {x : ℂ ⊗[ℝ] V}, x ∈ E.eigenspace c → M.alpha x ∈ E.eigenspace c :=
    fun {c _} hx ↦ Module.End.mapsTo_genEigenspace_of_comm (hαE.symm : Commute E M.alpha) c 1 hx
  have h1 : ∀ a ∈ E.eigenspace μ, ∀ c ∈ E.eigenspace ν, ∀ b ∈ E.eigenspace μ,
      M.bracket a c b = 0 := by
    intro a ha c hc b hb
    obtain ⟨a', ha', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hβE hβ hμ ha
    obtain ⟨c', hc', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hβE hβ hν hc
    obtain ⟨b', hb', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hαE hα hμ hb
    rw [M.bihom_skew_right, h _ (mapB ha') _ (mapB hb') _ (mapA hc'), neg_zero]
  refine ⟨h1, fun c hc a ha b hb ↦ ?_⟩
  obtain ⟨c', hc', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hβE hβ hν hc
  obtain ⟨a', ha', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hβE hβ hμ ha
  obtain ⟨b', hb', rfl⟩ := surj_eigenspace_of_sq_eq_one hsq hαE hα hμ hb
  rw [M.bihom_skew_left, h1 _ (mapB ha') _ (mapB hc') _ (mapA hb'), neg_zero]

private theorem complex_mixed_brackets_vanish {L : Bihom3LieAlgebra ℝ V}
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {Q P : BihomSubalgebra L.complexify} (hcompl : IsCompl Q.toSubmodule P.toSubmodule)
    (hqqp : ∀ X₁ ∈ Q, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket X₁ X₂ Y₃ = 0)
    (hppq : ∀ Y₁ ∈ P, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ Y₂ X₃ = 0) :
    (∀ x ∈ Q, ∀ y ∈ P, ∀ z ∈ Q, L.complexify.bracket x y z = 0) ∧
    (∀ y ∈ P, ∀ x ∈ Q, ∀ z ∈ Q, L.complexify.bracket y x z = 0) ∧
    (∀ y ∈ P, ∀ x ∈ Q, ∀ z ∈ P, L.complexify.bracket y x z = 0) ∧
    (∀ x ∈ Q, ∀ y ∈ P, ∀ z ∈ P, L.complexify.bracket x y z = 0) := by
  let E := productMapOfIsCompl hcompl
  have hEsq : E ^ 2 = 1 := productMapOfIsCompl_sq hcompl
  have hαℂ := L.complexify_alpha_surjective hα
  have hβℂ := L.complexify_beta_surjective hβ
  have hαE : L.complexify.alpha.comp E = E.comp L.complexify.alpha :=
    isCompl_end_comm hcompl E L.complexify.alpha 1 (-1)
      (fun X hX ↦ by simp [E, productMapOfIsCompl_apply_left hcompl hX])
      (fun Y hY ↦ by simp [E, productMapOfIsCompl_apply_right hcompl hY])
      (fun _ ↦ Q.alpha_mem) (fun _ ↦ P.alpha_mem)
  have hβE : L.complexify.beta.comp E = E.comp L.complexify.beta :=
    isCompl_end_comm hcompl E L.complexify.beta 1 (-1)
      (fun X hX ↦ by simp [E, productMapOfIsCompl_apply_left hcompl hX])
      (fun Y hY ↦ by simp [E, productMapOfIsCompl_apply_right hcompl hY])
      (fun _ ↦ Q.beta_mem) (fun _ ↦ P.beta_mem)
  have hEp : E.eigenspace (1 : ℂ) = Q.toSubmodule := plusSubmodule_productMapOfIsCompl hcompl
  have hEm : E.eigenspace (-1 : ℂ) = P.toSubmodule := minusSubmodule_productMapOfIsCompl hcompl
  have memQ : ∀ {u}, u ∈ E.eigenspace (1 : ℂ) ↔ u ∈ Q := fun {u} ↦
    (SetLike.ext_iff.mp hEp u).trans Q.mem_toSubmodule
  have memP : ∀ {u}, u ∈ E.eigenspace (-1 : ℂ) ↔ u ∈ P := fun {u} ↦
    (SetLike.ext_iff.mp hEm u).trans P.mem_toSubmodule
  obtain ⟨h1m1, hm11⟩ := mixed_vanish_of_eigenspace hEsq hαE hβE hαℂ hβℂ (one_pow 2) neg_one_sq
    (fun a ha b hb c hc ↦ hqqp a (memQ.mp ha) b (memQ.mp hb) c (memP.mp hc))
  obtain ⟨hm1m, h1mm⟩ := mixed_vanish_of_eigenspace hEsq hαE hβE hαℂ hβℂ neg_one_sq (one_pow 2)
    (fun a ha b hb c hc ↦ hppq a (memP.mp ha) b (memP.mp hb) c (memQ.mp hc))
  exact ⟨fun x hx y hy z hz ↦ h1m1 x (memQ.mpr hx) y (memP.mpr hy) z (memQ.mpr hz),
    fun y hy x hx z hz ↦ hm11 y (memP.mpr hy) x (memQ.mpr hx) z (memQ.mpr hz),
    fun y hy x hx z hz ↦ hm1m y (memP.mpr hy) x (memQ.mpr hx) z (memP.mpr hz),
    fun x hx y hy z hz ↦ h1mm x (memQ.mpr hx) y (memP.mpr hy) z (memP.mpr hz)⟩

/-- When `α, β` are surjective, a real $3$-Bihom-Lie algebra `L` admits a strict complex structure
if and only if `L_ℂ = Q ⊕ P` for Bihom subalgebras `Q` and `P = σ(Q)` satisfying
`[Q, Q, P] = 0` and `[P, P, Q] = 0`. -/
theorem exists_strictComplexStructure_iff (L : Bihom3LieAlgebra ℝ V)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    Nonempty { J : Module.End ℝ V // L.IsStrictComplexStructure J } ↔
      ∃ Q P : BihomSubalgebra L.complexify,
        IsCompl Q.toSubmodule P.toSubmodule ∧
        P.toSubmodule = Q.toSubmodule.map (conjEquiv V).toLinearMap ∧
        (∀ X₁ ∈ Q, ∀ X₂ ∈ Q, ∀ Y₃ ∈ P, L.complexify.bracket X₁ X₂ Y₃ = 0) ∧
        (∀ Y₁ ∈ P, ∀ Y₂ ∈ P, ∀ X₃ ∈ Q, L.complexify.bracket Y₁ Y₂ X₃ = 0) := by
  constructor
  · rintro ⟨⟨J, hJ⟩⟩
    exact ⟨hJ.isComplexStructure.iSubalgebra, hJ.isComplexStructure.negISubalgebra,
      isCompl_eigenspace_I_neg_I J hJ.1.1, eigenspace_neg_I_eq_map_conjEquiv J,
      fun _ hX₁ _ hX₂ _ hY₃ ↦ hJ.bracket_i_i_neg_i_eq_zero hα hβ hX₁ hX₂ hY₃,
      fun _ hY₁ _ hY₂ _ hX₃ ↦ hJ.bracket_neg_i_neg_i_i_eq_zero hα hβ hY₁ hY₂ hX₃⟩
  · rintro ⟨Q, P, hcompl, hPQ, hqqp, hppq⟩
    let Jℂ := complexOfIsCompl hcompl
    have hconj := complexOfIsCompl_conj hcompl hPQ
    let J := restrictToReal Jℂ hconj
    obtain ⟨h1m1, hm11, hm1m, h1mm⟩ := complex_mixed_brackets_vanish hα hβ hcompl hqqp hppq
    refine ⟨⟨J, (L.isStrictComplexStructure_baseChange_iff J).mp ?_⟩⟩
    rw [baseChange_restrictToReal Jℂ hconj]
    refine ⟨(complexOfIsCompl_isComplexStructure hcompl).1,
      trilinear_eq_of_isCompl hcompl _ fun X₁ hX₁ Y₁ hY₁ X₂ hX₂ Y₂ hY₂ X₃ hX₃ Y₃ hY₃ ↦ ?_⟩
    have hQbr : L.complexify.bracket X₁ X₂ X₃ ∈ Q.toSubmodule := Q.bracket_mem hX₁ hX₂ hX₃
    have hPbr : L.complexify.bracket Y₁ Y₂ Y₃ ∈ P.toSubmodule := P.bracket_mem hY₁ hY₂ hY₃
    simp only [Jℂ, complexOfIsCompl_apply_left hcompl hX₁,
      complexOfIsCompl_apply_right hcompl hY₁, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, hqqp X₁ hX₁ X₂ hX₂ Y₃ hY₃, h1m1 X₁ hX₁ Y₂ hY₂ X₃ hX₃,
      h1mm X₁ hX₁ Y₂ hY₂ Y₃ hY₃, hm11 Y₁ hY₁ X₂ hX₂ X₃ hX₃, hm1m Y₁ hY₁ X₂ hX₂ Y₃ hY₃,
      hppq Y₁ hY₁ Y₂ hY₂ X₃ hX₃, complexOfIsCompl_apply_left hcompl hQbr,
      complexOfIsCompl_apply_right hcompl hPbr, smul_zero, add_zero, zero_add]

/-! #### Induced Complex $3$-Bihom-Lie Algebra on `WithComplexAction` -/

private def liftComplexEnd {J : Module.End ℝ V} (hsq : J ^ 2 = -1) (f : Module.End ℝ V)
    (hfJ : f.comp J = J.comp f) : Module.End ℂ (WithComplexAction J hsq) where
  toFun x := ⟨f x.toReal⟩
  map_add' x y := by ext; simp [map_add]
  map_smul' z x := by
    ext
    have hfx : f (J x.toReal) = J (f x.toReal) := LinearMap.congr_fun hfJ x.toReal
    simp [map_add, map_smul, hfx]

/-- A strict complex structure `J` on `L` (with `α, β` surjective) induces a complex $3$-Bihom-Lie
algebra structure on `WithComplexAction J hJ.1.1`. -/
def IsStrictComplexStructure.toComplexBihom3LieAlgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    Bihom3LieAlgebra ℂ (WithComplexAction J hJ.1.1) :=
  let br : WithComplexAction J hJ.1.1 →ₗ[ℂ] WithComplexAction J hJ.1.1 →ₗ[ℂ]
      WithComplexAction J hJ.1.1 →ₗ[ℂ] WithComplexAction J hJ.1.1 :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ ⟨L.bracket x.toReal y.toReal z.toReal⟩
              map_add' := fun z₁ z₂ ↦ by ext; simp [map_add]
              map_smul' := fun c z ↦ by
                ext; simp [map_add, map_smul, hJ.bracket_right hα hβ] }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by ext; simp [map_add]
          map_smul' := fun c y ↦ LinearMap.ext fun z ↦ by
            ext; simp [map_add, map_smul, hJ.bracket_mid hα hβ] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by ext; simp [map_add]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        ext; simp [map_add, map_smul, hJ.2] }
  Bihom3LieAlgebra.mk' br
    (liftComplexEnd hJ.1.1 L.alpha hJ.1.2.1) (liftComplexEnd hJ.1.1 L.beta hJ.1.2.2)
    { alpha_beta_comm := LinearMap.ext fun x ↦ by ext; exact L.alpha_beta_apply x.toReal
      alpha_bracket := fun x y z ↦ by ext; exact L.map_alpha_bracket x.toReal y.toReal z.toReal
      beta_bracket := fun x y z ↦ by ext; exact L.map_beta_bracket x.toReal y.toReal z.toReal
      bihom_skew_left := fun x y z ↦ by ext; exact L.bihom_skew_left x.toReal y.toReal z.toReal
      bihom_skew_right := fun x y z ↦ by ext; exact L.bihom_skew_right x.toReal y.toReal z.toReal
      bihom_jacobi := fun u v x y z ↦ by
        ext; exact L.bihom_jacobi u.toReal v.toReal x.toReal y.toReal z.toReal }

@[simp] theorem IsStrictComplexStructure.bracket_toReal {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    (x y z : WithComplexAction J hJ.1.1) :
    ((hJ.toComplexBihom3LieAlgebra hα hβ).bracket x y z).toReal =
      L.bracket x.toReal y.toReal z.toReal := by rfl

@[simp] theorem IsStrictComplexStructure.alpha_toReal {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    (x : WithComplexAction J hJ.1.1) :
    ((hJ.toComplexBihom3LieAlgebra hα hβ).alpha x).toReal = L.alpha x.toReal := by rfl

@[simp] theorem IsStrictComplexStructure.beta_toReal {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsStrictComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    (x : WithComplexAction J hJ.1.1) :
    ((hJ.toComplexBihom3LieAlgebra hα hβ).beta x).toReal = L.beta x.toReal := by rfl

/-! ### 4. Deformed Bracket and Associated Strict Complex Structure -/

/-- The deformed ternary bracket
`[x, y, z]_J = (1 / 4) ([x, y, z] - [x, Jy, Jz] - [Jx, y, Jz] - [Jx, Jy, z])`
associated to an endomorphism `J : Module.End ℝ V`. -/
noncomputable def deformedBracket (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            (4⁻¹ : ℝ) • (L.bracket x y z - L.bracket x (J y) (J z) -
              L.bracket (J x) y (J z) - L.bracket (J x) (J y) z)
          map_add' := fun z₁ z₂ ↦ by simp only [map_add]; rw [← smul_add]; congr 1; abel
          map_smul' := fun r z ↦ by
            simp only [RingHom.id_apply, map_smul, smul_sub, smul_comm (4⁻¹ : ℝ) r] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        rw [← smul_add]; congr 1; abel
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul,
          LinearMap.smul_apply, smul_sub, smul_comm (4⁻¹ : ℝ) r] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    rw [← smul_add]; congr 1; abel
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul,
      LinearMap.smul_apply, smul_sub, smul_comm (4⁻¹ : ℝ) r]

@[simp] theorem deformedBracket_apply (L : Bihom3LieAlgebra ℝ V) (J : Module.End ℝ V) (x y z : V) :
    L.deformedBracket J x y z =
      (4⁻¹ : ℝ) • (L.bracket x y z - L.bracket x (J y) (J z) -
        L.bracket (J x) y (J z) - L.bracket (J x) (J y) z) := by rfl

/-- Key identity relating `phiEquiv` and `deformedBracket`:
`[φ(x), φ(y), φ(z)]_{L_ℂ} = φ([x, y, z]_J)`. -/
theorem IsComplexStructure.phiEquiv_bracket {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) (x y z : WithComplexAction J hJ.1.1) :
    L.complexify.bracket (phiEquiv J hJ.1.1 x).1 (phiEquiv J hJ.1.1 y).1
        (phiEquiv J hJ.1.1 z).1 =
      (phiEquiv J hJ.1.1 ⟨L.deformedBracket J x.toReal y.toReal z.toReal⟩).1 := by
  let x₀ := x.toReal; let y₀ := y.toReal; let z₀ := z.toReal
  let reTerm : V := L.bracket x₀ y₀ z₀ - L.bracket x₀ (J y₀) (J z₀) -
    L.bracket (J x₀) y₀ (J z₀) - L.bracket (J x₀) (J y₀) z₀
  have him : L.bracket x₀ y₀ (J z₀) + L.bracket x₀ (J y₀) z₀ +
      L.bracket (J x₀) y₀ z₀ - L.bracket (J x₀) (J y₀) (J z₀) = J reTerm := by
    have h41 := hJ.2 x₀ y₀ z₀; dsimp [reTerm]; simp only [map_sub]; rw [h41]; abel
  have h8 : (2⁻¹ * (2⁻¹ * 2⁻¹) : ℂ) = (2⁻¹ : ℂ) * ((4⁻¹ : ℝ) : ℂ) := by norm_num
  have hL : L.complexify.bracket (phiEquiv J hJ.1.1 x).1 (phiEquiv J hJ.1.1 y).1
      (phiEquiv J hJ.1.1 z).1 =
      (2⁻¹ * (2⁻¹ * 2⁻¹) : ℂ) •
        ((1 : ℂ) ⊗ₜ[ℝ] reTerm - Complex.I ⊗ₜ[ℝ] J reTerm) := by
    simp only [coe_phiEquiv_apply, map_smul, LinearMap.smul_apply, smul_smul]; congr 1
    simp only [map_sub, LinearMap.sub_apply, L.complexify_bracket_tmul, one_mul, mul_one,
      Complex.I_mul_I, neg_one_mul, neg_tmul, sub_neg_eq_add]
    rw [← him]; dsimp only [reTerm]; simp only [tmul_add, tmul_sub]; abel
  have h4smul : ((4⁻¹ : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] reTerm - Complex.I ⊗ₜ[ℝ] J reTerm) =
      (1 : ℂ) ⊗ₜ[ℝ] ((4⁻¹ : ℝ) • reTerm) - Complex.I ⊗ₜ[ℝ] J ((4⁻¹ : ℝ) • reTerm) := by
    simp [map_smul, smul_sub, smul_tmul', smul_eq_mul, Complex.real_smul]
  rw [hL, coe_phiEquiv_apply, deformedBracket_apply]
  change (2⁻¹ * (2⁻¹ * 2⁻¹) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] reTerm - Complex.I ⊗ₜ[ℝ] J reTerm) =
    (2⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ((4⁻¹ : ℝ) • reTerm) -
      Complex.I ⊗ₜ[ℝ] J ((4⁻¹ : ℝ) • reTerm))
  rw [← h4smul, smul_smul, h8]

private theorem phiEquiv_comm_val {J : Module.End ℝ V} (hsq : J ^ 2 = -1)
    (f : Module.End ℝ V) (hfJ : f.comp J = J.comp f) (x : V) :
    (phiEquiv J hsq ⟨f x⟩).1 = f.baseChange ℂ (phiEquiv J hsq ⟨x⟩).1 := by
  have hfJx : J (f x) = f (J x) := LinearMap.congr_fun hfJ.symm x
  simp [coe_phiEquiv_apply, map_smul, map_sub, hfJx]

private theorem deformed_isBihom3LieBracket {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V}
    (hJ : L.IsComplexStructure J) :
    IsBihom3LieBracket (L.deformedBracket J) L.alpha L.beta := by
  let S := hJ.iSubalgebra.toBihom3LieAlgebra
  let ι : V → hJ.iSubalgebra := fun x ↦ ⟨(phiEquiv J hJ.1.1 ⟨x⟩).1, (phiEquiv J hJ.1.1 ⟨x⟩).2⟩
  have hι_inj : Function.Injective ι := fun x y h ↦ congrArg WithComplexAction.toReal
    ((phiEquiv J hJ.1.1).injective (Subtype.ext (congrArg Subtype.val h)))
  have hι_neg : ∀ x : V, ι (-x) = -ι x := fun x ↦
    Subtype.ext (congrArg Subtype.val ((phiEquiv J hJ.1.1).map_neg ⟨x⟩))
  have hι_add : ∀ x y : V, ι (x + y) = ι x + ι y := fun x y ↦
    Subtype.ext (congrArg Subtype.val ((phiEquiv J hJ.1.1).map_add ⟨x⟩ ⟨y⟩))
  have hι_sub : ∀ x y : V, ι (x - y) = ι x - ι y := fun x y ↦
    Subtype.ext (congrArg Subtype.val ((phiEquiv J hJ.1.1).map_sub ⟨x⟩ ⟨y⟩))
  have hι_α : ∀ x : V, ι (L.alpha x) = S.alpha (ι x) := fun x ↦ Subtype.ext <| by
    have h := phiEquiv_comm_val hJ.1.1 L.alpha hJ.1.2.1 x
    rw [← L.complexify_alpha_eq] at h; exact h
  have hι_β : ∀ x : V, ι (L.beta x) = S.beta (ι x) := fun x ↦ Subtype.ext <| by
    have h := phiEquiv_comm_val hJ.1.1 L.beta hJ.1.2.2 x
    rw [← L.complexify_beta_eq] at h; exact h
  have hι_br : ∀ x y z : V, ι (L.deformedBracket J x y z) = S.bracket (ι x) (ι y) (ι z) :=
    fun x y z ↦ Subtype.ext (hJ.phiEquiv_bracket ⟨x⟩ ⟨y⟩ ⟨z⟩).symm
  exact
    { alpha_beta_comm := L.alpha_beta_comm
      alpha_bracket := fun x y z ↦ hι_inj <| by
        rw [hι_α, hι_br, S.map_alpha_bracket, hι_br, hι_α, hι_α, hι_α]
      beta_bracket := fun x y z ↦ hι_inj <| by
        rw [hι_β, hι_br, S.map_beta_bracket, hι_br, hι_β, hι_β, hι_β]
      bihom_skew_left := fun x y z ↦ hι_inj <| by
        rw [hι_neg, hι_br, hι_β, hι_β, hι_α, S.bihom_skew_left, hι_br, hι_β, hι_β, hι_α]
      bihom_skew_right := fun x y z ↦ hι_inj <| by
        rw [hι_neg, hι_br, hι_β, hι_β, hι_α, S.bihom_skew_right, hι_br, hι_β, hι_β, hι_α]
      bihom_jacobi := fun u v x y z ↦ hι_inj <| by
        simp only [hι_add, hι_sub, hι_br, hι_α, hι_β]
        exact S.bihom_jacobi (ι u) (ι v) (ι x) (ι y) (ι z) }

/-- The deformed real $3$-Bihom-Lie algebra `(V, [·, ·, ·]_J, α, β)` induced by a complex
structure `J` on `L`. -/
noncomputable def IsComplexStructure.deformedAlgebra {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) : Bihom3LieAlgebra ℝ V :=
  Bihom3LieAlgebra.mk' (L.deformedBracket J) L.alpha L.beta (deformed_isBihom3LieBracket hJ)

@[simp] theorem IsComplexStructure.deformedAlgebra_bracket {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.deformedAlgebra.bracket = L.deformedBracket J := by rfl

@[simp] theorem IsComplexStructure.deformedAlgebra_alpha {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.deformedAlgebra.alpha = L.alpha := by rfl

@[simp] theorem IsComplexStructure.deformedAlgebra_beta {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.deformedAlgebra.beta = L.beta := by rfl

/-- `J` is a strict complex structure on the deformed algebra `hJ.deformedAlgebra`. -/
theorem IsComplexStructure.isStrictComplexStructure_deformedAlgebra
    {L : Bihom3LieAlgebra ℝ V} {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    hJ.deformedAlgebra.IsStrictComplexStructure J := by
  refine ⟨⟨hJ.1.1, hJ.1.2.1, hJ.1.2.2⟩, fun x y z ↦ ?_⟩
  have hsq := apply_sq_eq_neg hJ.1.1 x
  simp only [deformedAlgebra_bracket, deformedBracket_apply, map_smul, map_sub]
  congr 1; rw [hJ.2 x y z, hsq]; simp only [map_neg, LinearMap.neg_apply]; abel

/-- When `α, β` are surjective, `φ` defines an isomorphism of complex $3$-Bihom-Lie algebras from
the complexification of `hJ.deformedAlgebra` to `hJ.iSubalgebra`. -/
noncomputable def IsComplexStructure.deformedComplexBihomEquiv {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    Bihom3LieEquiv
      (hJ.isStrictComplexStructure_deformedAlgebra.toComplexBihom3LieAlgebra
        (by simpa using hα) (by simpa using hβ))
      hJ.iSubalgebra.toBihom3LieAlgebra :=
  let φ := phiEquiv J hJ.1.1
  let e : WithComplexAction J hJ.isStrictComplexStructure_deformedAlgebra.1.1 ≃ₗ[ℂ]
      hJ.iSubalgebra :=
    { toFun := fun x ↦ ⟨(φ x).1, (φ x).2⟩
      invFun := fun Y ↦ φ.symm ⟨Y.1, Y.2⟩
      left_inv := fun x ↦ φ.left_inv x
      right_inv := fun Y ↦ Subtype.ext (congrArg Subtype.val (φ.right_inv ⟨Y.1, Y.2⟩))
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (φ.map_add x y))
      map_smul' := fun z x ↦ Subtype.ext (congrArg Subtype.val (φ.map_smul z x)) }
  ⟨e,
    ⟨fun x ↦ Subtype.ext <| by
      have h := phiEquiv_comm_val hJ.1.1 L.alpha hJ.1.2.1 x.toReal
      rw [← L.complexify_alpha_eq] at h; exact h,
     fun x ↦ Subtype.ext <| by
      have h := phiEquiv_comm_val hJ.1.1 L.beta hJ.1.2.2 x.toReal
      rw [← L.complexify_beta_eq] at h; exact h,
     fun x y z ↦ Subtype.ext (hJ.phiEquiv_bracket x y z).symm⟩⟩

@[simp] theorem IsComplexStructure.coe_deformedComplexBihomEquiv_apply {L : Bihom3LieAlgebra ℝ V}
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    (x : WithComplexAction J hJ.isStrictComplexStructure_deformedAlgebra.1.1) :
    ((hJ.deformedComplexBihomEquiv hα hβ x : hJ.iSubalgebra) : ℂ ⊗[ℝ] V) =
      (phiEquiv J hJ.1.1 x : ℂ ⊗[ℝ] V) := by rfl

/-- When `α, β` are surjective, a complex structure `J` on `L` is strict if and only if
`[·, ·, ·]_J = [·, ·, ·]`. -/
theorem isStrictComplexStructure_iff_deformedBracket_eq (L : Bihom3LieAlgebra ℝ V)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta)
    {J : Module.End ℝ V} (hJ : L.IsComplexStructure J) :
    L.IsStrictComplexStructure J ↔ L.deformedBracket J = L.bracket := by
  constructor
  · intro hs; ext x y z; rw [deformedBracket_apply]
    have h1 : L.bracket x (J y) (J z) = -L.bracket x y z := by
      rw [← hs.bracket_mid hα hβ x y (J z), ← hs.bracket_right hα hβ x y z, apply_sq_eq_neg hJ.1.1]
    have h2 : L.bracket (J x) y (J z) = -L.bracket x y z := by
      rw [← hs.2 x y (J z), ← hs.bracket_right hα hβ x y z, apply_sq_eq_neg hJ.1.1]
    have h3 : L.bracket (J x) (J y) z = -L.bracket x y z := by
      rw [← hs.2 x (J y) z, ← hs.bracket_mid hα hβ x y z, apply_sq_eq_neg hJ.1.1]
    rw [h1, h2, h3]
    have hsum : L.bracket x y z - -L.bracket x y z - -L.bracket x y z - -L.bracket x y z =
        (4 : ℝ) • L.bracket x y z := by module
    rw [hsum, smul_smul]; norm_num
  · intro heq; refine ⟨hJ.1, fun x y z ↦ ?_⟩
    have h := hJ.isStrictComplexStructure_deformedAlgebra.2 x y z; simpa [heq] using h

end RealStructures

end Bihom3LieAlgebra

end Papers.arxiv_2101_01113
