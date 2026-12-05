module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.WeakFano
public import PaperLib.Geometry.Toric.PlanarFan
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Papers.arxiv_2102_02686.ToricGITFoundations
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme

import PaperLib.Geometry.Convex.PolyhedralFan.Basic
import PaperLib.Geometry.Toric.SimplicialCone
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Amply Equivalent Complete Toric Fans, Rational Lattice Isomorphisms, and Smoothness Rigidity

This module formalizes under standard Lean axioms Warning 1.1, Section 5.5.1 (through Equation
`\label{adjunction}`), and Proposition 5.30 of Section 5.5.2 of Chi-yu Cheng, *Variation of
Stratifications From Toric GIT* (`arXiv:2102.02686v1`):

1. **Ample Equivalence (§5.5.1, Definition 5.24)**: `IsAmplyEquivalentVia`, `AreAmplyEquivalent`,
   `isAmplyEquivalentVia_iff_sum`, and `Module.finrank ℤ N₁ = Module.finrank ℤ N₂`.
2. **Rational Lattice, Cone Poset, and 1-PS Isomorphisms (§5.5.1, Proposition 5.25 &
   `\label{amply_equi_diagram_SES}`)**: `amplyEquivRatLatticeIso`, `amplyEquivRealIso`,
   `mem_cones_iff_map_amplyEquivRealIso`, `amplyEquivConeOrderIso`, `amplyEquivOneParamAddEquiv`,
   `amplyEquivOneParamRatIso`, `amplyEquivOneParamRealIso`, `amplyEquiv_shortExactSequence_rat`.
3. **Smoothness Rigidity & Toric Scheme Isomorphism (§5.5.1, Corollary 5.26)**:
   `span_eq_top_of_isComplete_of_maximal`, `amplyEquivIntLatticeHom`,
   `isSimplicial_of_amplyEquivalent_isRegular`, `amplyEquiv_isRegular_tfae`, `amplyEquivFanEquiv`,
   `fanEquivToricSchemeIso`, and `amplyEquivToricSchemeIso`.
4. **Counterexample, Perfect-Pairing Adjunction & Primitive Cover (Warning 1.1, Example 5.27,
   `\label{adjunction}`, Proposition 5.30)**: `chengSingularProjPlaneFan`,
   `chengSingularProjPlane_counterexample`, `pairingAdjoint`, `pairingAdjointEquiv`,
   `exists_isPrimitiveCollection_mem`, `biUnion_isPrimitiveCollection_eq_univ`.

## Main declarations

- `Papers.«arxiv-2102.02686».IsAmplyEquivalentVia`, `AreAmplyEquivalent`
- `Papers.«arxiv-2102.02686».amplyEquivRatLatticeIso`, `amplyEquivRealIso`,
  `mem_cones_iff_map_amplyEquivRealIso`, `amplyEquivConeOrderIso`, `amplyEquivOneParamAddEquiv`,
  `amplyEquivOneParamRatIso`, `amplyEquivOneParamRealIso`, `amplyEquiv_shortExactSequence_rat`
- `Papers.«arxiv-2102.02686».amplyEquivIntLatticeHom`, `isSimplicial_of_amplyEquivalent_isRegular`,
  `amplyEquiv_isRegular_tfae`, `amplyEquivFanEquiv`, `amplyEquivToricSchemeIso`
- `Papers.«arxiv-2102.02686».chengSingularProjPlaneFan`, `chengSingularProjPlane_counterexample`,
  `pairingAdjoint`, `pairingAdjointEquiv`, `biUnion_isPrimitiveCollection_eq_univ`

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`), Warning 1.1 (174–176),
Definition 5.24 (1525–1533), Proposition 5.25 & `\label{amply_equi_diagram_SES}` (1538–1598),
Corollary 5.26 (1602–1628), Example 5.27 (1632–1634), `\label{adjunction}` (1636–1641), and
Proposition 5.30 (1708–1714).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Ample Equivalence Between Complete Fans -/

section AmpleEquivalence

variable {N₁ V₁ N₂ V₂ N₃ V₃ : Type*}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}
  [AddCommGroup N₃] [AddCommGroup V₃] [Module ℝ V₃] {i₃ : N₃ →+ V₃}

/-- Two fans `Φ₁` and `Φ₂` are *amply equivalent via* `Ψ : Φ₁.Ray ≃ Φ₂.Ray` when `Ψ` preserves
primitive collections in both directions and preserves integer ray-generator relations. -/
def IsAmplyEquivalentVia (Φ₁ : Fan i₁) (Φ₂ : Fan i₂) (Ψ : Φ₁.Ray ≃ Φ₂.Ray) : Prop :=
  (∀ C : Finset Φ₁.Ray,
    Φ₂.IsPrimitiveCollection (C.map Ψ.toEmbedding) ↔ Φ₁.IsPrimitiveCollection C) ∧
    ∀ a : Φ₁.Ray →₀ ℤ, rayRelationMap Φ₁ a = 0 ↔ rayRelationMap Φ₂ (a.equivMapDomain Ψ) = 0
/-- Definitional unfolding of `IsAmplyEquivalentVia`. -/
theorem isAmplyEquivalentVia_def (Φ₁ : Fan i₁) (Φ₂ : Fan i₂) (Ψ : Φ₁.Ray ≃ Φ₂.Ray) :
    IsAmplyEquivalentVia Φ₁ Φ₂ Ψ ↔
      (∀ C : Finset Φ₁.Ray,
        Φ₂.IsPrimitiveCollection (C.map Ψ.toEmbedding) ↔ Φ₁.IsPrimitiveCollection C) ∧
        ∀ a : Φ₁.Ray →₀ ℤ,
          rayRelationMap Φ₁ a = 0 ↔ rayRelationMap Φ₂ (a.equivMapDomain Ψ) = 0 := Iff.rfl
@[grind =]
theorem isAmplyEquivalentVia_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray} :
    IsAmplyEquivalentVia Φ₁ Φ₂ Ψ ↔
      (∀ C : Finset Φ₁.Ray,
        Φ₂.IsPrimitiveCollection (C.map Ψ.toEmbedding) ↔ Φ₁.IsPrimitiveCollection C) ∧
        ∀ a : Φ₁.Ray →₀ ℤ,
          rayRelationMap Φ₁ a = 0 ↔ rayRelationMap Φ₂ (a.equivMapDomain Ψ) = 0 := Iff.rfl
/-- Primitive collections correspond along `Ψ` under `IsAmplyEquivalentVia`. -/
theorem IsAmplyEquivalentVia.isPrimitiveCollection_map_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (C : Finset Φ₁.Ray) :
    Φ₂.IsPrimitiveCollection (C.map Ψ.toEmbedding) ↔ Φ₁.IsPrimitiveCollection C := hΨ.1 C
/-- Integer ray-generator relations correspond along `Finsupp.equivMapDomain Ψ`. -/
theorem IsAmplyEquivalentVia.rayRelationMap_eq_zero_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (a : Φ₁.Ray →₀ ℤ) :
    rayRelationMap Φ₁ a = 0 ↔ rayRelationMap Φ₂ (a.equivMapDomain Ψ) = 0 := hΨ.2 a
/-- Finite-sum expansion of `rayRelationMap Φ₂ (a.equivMapDomain Ψ)` indexed over `Φ₁.Ray`. -/
@[simp, grind =]
theorem rayRelationMap_equivMapDomain_eq_sum {Φ₁ : Fan i₁} (Φ₂ : Fan i₂)
    (Ψ : Φ₁.Ray ≃ Φ₂.Ray) [Fintype Φ₁.Ray] (a : Φ₁.Ray →₀ ℤ) :
    rayRelationMap Φ₂ (a.equivMapDomain Ψ) = ∑ ρ : Φ₁.Ray, a ρ • Φ₂.rayGenerator (Ψ ρ) := by
  let _ := Fintype.ofFinite Φ₂.Ray
  rw [rayRelationMap_apply_fintype,
    ← Ψ.sum_comp (fun ν : Φ₂.Ray ↦ (a.equivMapDomain Ψ) ν • Φ₂.rayGenerator ν)]
  exact Finset.sum_congr rfl fun ρ _ ↦ by simp
/-- Equivalence rewriting the `Finsupp` ray-relation condition to finite sums. -/
theorem rayRelationMap_eq_zero_iff_equivMapDomain_sum {Φ₁ : Fan i₁} (Φ₂ : Fan i₂)
    (Ψ : Φ₁.Ray ≃ Φ₂.Ray) [Fintype Φ₁.Ray] (a : Φ₁.Ray →₀ ℤ) :
    (rayRelationMap Φ₁ a = 0 ↔ rayRelationMap Φ₂ (a.equivMapDomain Ψ) = 0) ↔
      (∑ ρ : Φ₁.Ray, a ρ • Φ₁.rayGenerator ρ = 0 ↔
        ∑ ρ : Φ₁.Ray, a ρ • Φ₂.rayGenerator (Ψ ρ) = 0) := by
  rw [rayRelationMap_apply_fintype, rayRelationMap_equivMapDomain_eq_sum]
/-- Characterization of `IsAmplyEquivalentVia` via finite `ℤ`-linear combinations over `Φ₁.Ray`. -/
theorem isAmplyEquivalentVia_iff_sum {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (Ψ : Φ₁.Ray ≃ Φ₂.Ray) [Fintype Φ₁.Ray] :
    IsAmplyEquivalentVia Φ₁ Φ₂ Ψ ↔
      (∀ C : Finset Φ₁.Ray,
        Φ₂.IsPrimitiveCollection (C.map Ψ.toEmbedding) ↔ Φ₁.IsPrimitiveCollection C) ∧
        ∀ a : Φ₁.Ray → ℤ,
          ∑ ρ : Φ₁.Ray, a ρ • Φ₁.rayGenerator ρ = 0 ↔
            ∑ ρ : Φ₁.Ray, a ρ • Φ₂.rayGenerator (Ψ ρ) = 0 := by
  rw [isAmplyEquivalentVia_iff]; refine and_congr_right' ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · simpa [rayRelationMap_apply_fintype] using h (Finsupp.equivFunOnFinite.symm a)
  · rw [rayRelationMap_apply_fintype, rayRelationMap_equivMapDomain_eq_sum]; exact h a
/-- Under `IsAmplyEquivalentVia`, finite integer ray-generator relations correspond via `Ψ`. -/
theorem IsAmplyEquivalentVia.sum_zsmul_rayGenerator_eq_zero_iff {Φ₁ : Fan i₁}
    {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) [Fintype Φ₁.Ray]
    (a : Φ₁.Ray → ℤ) :
    ∑ ρ : Φ₁.Ray, a ρ • Φ₁.rayGenerator ρ = 0 ↔
      ∑ ρ : Φ₁.Ray, a ρ • Φ₂.rayGenerator (Ψ ρ) = 0 :=
  ((isAmplyEquivalentVia_iff_sum Ψ).1 hΨ).2 a
/-- Reflexivity of `IsAmplyEquivalentVia` along `Equiv.refl`. -/
theorem IsAmplyEquivalentVia.refl (Φ₁ : Fan i₁) :
    IsAmplyEquivalentVia Φ₁ Φ₁ (Equiv.refl Φ₁.Ray) :=
  ⟨fun C ↦ by simp, fun a ↦ by rw [Finsupp.equivMapDomain_refl]⟩
/-- Symmetry of `IsAmplyEquivalentVia` along `Ψ.symm`. -/
theorem IsAmplyEquivalentVia.symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : IsAmplyEquivalentVia Φ₂ Φ₁ Ψ.symm := by
  refine ⟨fun C ↦ ?_, fun b ↦ ?_⟩
  · have hC : (C.map Ψ.symm.toEmbedding).map Ψ.toEmbedding = C := by ext ν; simp
    exact (hC ▸ hΨ.1 (C.map Ψ.symm.toEmbedding)).symm
  · have hb : (b.equivMapDomain Ψ.symm).equivMapDomain Ψ = b := by ext ν; simp
    exact (hb ▸ hΨ.2 (b.equivMapDomain Ψ.symm)).symm
/-- Transitivity of `IsAmplyEquivalentVia` along `Ψ₁₂.trans Ψ₂₃`. -/
theorem IsAmplyEquivalentVia.trans {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Φ₃ : Fan i₃}
    {Ψ₁₂ : Φ₁.Ray ≃ Φ₂.Ray} {Ψ₂₃ : Φ₂.Ray ≃ Φ₃.Ray}
    (h₁₂ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ₁₂) (h₂₃ : IsAmplyEquivalentVia Φ₂ Φ₃ Ψ₂₃) :
    IsAmplyEquivalentVia Φ₁ Φ₃ (Ψ₁₂.trans Ψ₂₃) := by
  refine ⟨fun C ↦ ?_, fun a ↦ ?_⟩
  · have hmap : C.map (Ψ₁₂.trans Ψ₂₃).toEmbedding =
        (C.map Ψ₁₂.toEmbedding).map Ψ₂₃.toEmbedding := by rw [Finset.map_map]; rfl
    rw [hmap, h₂₃.1, h₁₂.1]
  · have heq : a.equivMapDomain (Ψ₁₂.trans Ψ₂₃) =
        (a.equivMapDomain Ψ₁₂).equivMapDomain Ψ₂₃ := by ext; simp
    rw [heq, h₁₂.2, h₂₃.2]
/-- Two fans `Φ₁` and `Φ₂` are *amply equivalent* when both are complete and admit `Ψ` with
`IsAmplyEquivalentVia Φ₁ Φ₂ Ψ`. -/
def AreAmplyEquivalent (Φ₁ : Fan i₁) (Φ₂ : Fan i₂) : Prop :=
  Φ₁.IsComplete ∧ Φ₂.IsComplete ∧ ∃ Ψ : Φ₁.Ray ≃ Φ₂.Ray, IsAmplyEquivalentVia Φ₁ Φ₂ Ψ
/-- Definitional unfolding of `AreAmplyEquivalent`. -/
theorem areAmplyEquivalent_def (Φ₁ : Fan i₁) (Φ₂ : Fan i₂) :
    AreAmplyEquivalent Φ₁ Φ₂ ↔
      Φ₁.IsComplete ∧ Φ₂.IsComplete ∧ ∃ Ψ : Φ₁.Ray ≃ Φ₂.Ray, IsAmplyEquivalentVia Φ₁ Φ₂ Ψ :=
  Iff.rfl
@[grind =]
theorem areAmplyEquivalent_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} :
    AreAmplyEquivalent Φ₁ Φ₂ ↔
      Φ₁.IsComplete ∧ Φ₂.IsComplete ∧ ∃ Ψ : Φ₁.Ray ≃ Φ₂.Ray, IsAmplyEquivalentVia Φ₁ Φ₂ Ψ :=
  Iff.rfl
/-- Every complete fan is amply equivalent to itself. -/
theorem AreAmplyEquivalent.refl {Φ₁ : Fan i₁} (h₁ : Φ₁.IsComplete) : AreAmplyEquivalent Φ₁ Φ₁ :=
  ⟨h₁, h₁, Equiv.refl Φ₁.Ray, IsAmplyEquivalentVia.refl Φ₁⟩
/-- Symmetry of `AreAmplyEquivalent`. -/
@[symm]
theorem AreAmplyEquivalent.symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} (h : AreAmplyEquivalent Φ₁ Φ₂) :
    AreAmplyEquivalent Φ₂ Φ₁ :=
  let ⟨h₁, h₂, Ψ, hΨ⟩ := h; ⟨h₂, h₁, Ψ.symm, hΨ.symm⟩
/-- Transitivity of `AreAmplyEquivalent`. -/
theorem AreAmplyEquivalent.trans {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Φ₃ : Fan i₃}
    (h₁₂ : AreAmplyEquivalent Φ₁ Φ₂) (h₂₃ : AreAmplyEquivalent Φ₂ Φ₃) :
    AreAmplyEquivalent Φ₁ Φ₃ :=
  let ⟨h₁, _, Ψ₁₂, hΨ₁₂⟩ := h₁₂; let ⟨_, h₃, Ψ₂₃, hΨ₂₃⟩ := h₂₃
  ⟨h₁, h₃, Ψ₁₂.trans Ψ₂₃, hΨ₁₂.trans hΨ₂₃⟩
end AmpleEquivalence

/-! ### 2. Rational Lattice, Cone Poset, and 1-PS Isomorphisms -/

section StructureOfCompleteFans

variable {N V N₁ V₁ N₂ V₂ N₃ V₃ : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}
  [AddCommGroup N₃] [AddCommGroup V₃] [Module ℝ V₃] {i₃ : N₃ →+ V₃}

private noncomputable def tensorFinsuppIntEquiv (R : Type*) [CommRing R] (ι : Type*) :
    (R ⊗[ℤ] (ι →₀ ℤ)) ≃ₗ[R] (ι →₀ R) :=
  ((Finsupp.basisSingleOne (R := ℤ) (ι := ι)).baseChange R).equiv
    (Finsupp.basisSingleOne (R := R) (ι := ι)) (Equiv.refl ι)
@[simp]
private theorem tensorFinsuppIntEquiv_tmul_single (R : Type*) [CommRing R] {ι : Type*}
    (r : R) (j : ι) (k : ℤ) :
    tensorFinsuppIntEquiv R ι (r ⊗ₜ[ℤ] Finsupp.single j k) = Finsupp.single j (r * (k : R)) := by
  have hk : Finsupp.single j k = k • (Finsupp.basisSingleOne (R := ℤ) (ι := ι)) j := by simp
  have h1 : r ⊗ₜ[ℤ] (Finsupp.basisSingleOne (R := ℤ) (ι := ι)) j =
      r • ((Finsupp.basisSingleOne (R := ℤ) (ι := ι)).baseChange R) j := by
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul']; simp
  rw [hk, TensorProduct.tmul_smul, map_zsmul, h1, map_smul, tensorFinsuppIntEquiv,
    Module.Basis.equiv_apply]
  ext x; simp only [Equiv.refl_apply, Finsupp.coe_basisSingleOne]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single, zsmul_eq_mul, mul_comm]
private theorem tensorFinsuppIntEquiv_one_tmul_apply (R : Type*) [CommRing R] {ι : Type*}
    (d : ι →₀ ℤ) (j : ι) : tensorFinsuppIntEquiv R ι ((1 : R) ⊗ₜ[ℤ] d) j = (d j : R) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d₁ d₂ h₁ h₂ => simp [TensorProduct.tmul_add, h₁, h₂]
  | single x k =>
    rw [tensorFinsuppIntEquiv_tmul_single, one_mul, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

private noncomputable def oneParamToRayScalar (R : Type*) [CommRing R] (Φ : Fan i) :
    (R ⊗[ℤ] OneParamSubgroup Φ) →ₗ[R] (Φ.Ray →₀ R) :=
  (tensorFinsuppIntEquiv R Φ.Ray).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor R R (oneParamToRayDivisor Φ).toIntLinearMap)
private theorem oneParamToRayScalar_tmul_apply (R : Type*) [CommRing R] (Φ : Fan i)
    (r : R) (lam : OneParamSubgroup Φ) (ρ : Φ.Ray) :
    oneParamToRayScalar R Φ (r ⊗ₜ[ℤ] lam) ρ = r * (oneParamToRayDivisor Φ lam ρ : R) := by
  have hr : r ⊗ₜ[ℤ] lam = r • ((1 : R) ⊗ₜ[ℤ] lam) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  simpa [oneParamToRayScalar] using
    tensorFinsuppIntEquiv_one_tmul_apply R (oneParamToRayDivisor Φ lam) ρ
private noncomputable def rayRelationScalar (R : Type*) [CommRing R] (Φ : Fan i) :
    (Φ.Ray →₀ R) →ₗ[R] (R ⊗[ℤ] N) :=
  Finsupp.linearCombination R (fun ρ : Φ.Ray ↦ (1 : R) ⊗ₜ[ℤ] Φ.rayGenerator ρ)
private theorem rayRelationScalar_single (R : Type*) [CommRing R] (Φ : Fan i) (ρ : Φ.Ray) (r : R) :
    rayRelationScalar R Φ (Finsupp.single ρ r) = r ⊗ₜ[ℤ] Φ.rayGenerator ρ := by
  rw [rayRelationScalar, Finsupp.linearCombination_single, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
private theorem rayRelationScalar_comp_tensorFinsuppIntEquiv (R : Type*) [CommRing R] (Φ : Fan i) :
    (rayRelationScalar R Φ).comp (tensorFinsuppIntEquiv R Φ.Ray).toLinearMap =
      TensorProduct.AlgebraTensorModule.lTensor R R (rayRelationMap Φ).toIntLinearMap := by
  apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
  | tmul r d =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
    | single ρ k =>
      change rayRelationScalar R Φ (tensorFinsuppIntEquiv R Φ.Ray (r ⊗ₜ[ℤ] Finsupp.single ρ k)) =
        r ⊗ₜ[ℤ] rayRelationMap Φ (Finsupp.single ρ k)
      rw [tensorFinsuppIntEquiv_tmul_single, rayRelationScalar_single, rayRelationMap_single,
        ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
private theorem algebraLTeq_lTensor (R : Type*) [CommRing R] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (f : A →ₗ[ℤ] B) (x : R ⊗[ℤ] A) :
    TensorProduct.AlgebraTensorModule.lTensor R R f x = LinearMap.lTensor R f x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
private theorem oneParamToRayScalar_injective (R : Type*) [CommRing R] [Module.Flat ℤ R]
    (Φ : Fan i) : Function.Injective (oneParamToRayScalar R Φ) := fun x y hxy ↦ by
  have h1 : TensorProduct.AlgebraTensorModule.lTensor R R (oneParamToRayDivisor Φ).toIntLinearMap x
      = TensorProduct.AlgebraTensorModule.lTensor R R (oneParamToRayDivisor Φ).toIntLinearMap y :=
    (tensorFinsuppIntEquiv R Φ.Ray).injective hxy
  rw [algebraLTeq_lTensor, algebraLTeq_lTensor] at h1
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (oneParamToRayDivisor_injective Φ) h1
private theorem exact_oneParamToRayScalar_rayRelationScalar (R : Type*) [CommRing R]
    [Module.Flat ℤ R] (Φ : Fan i) :
    Function.Exact (oneParamToRayScalar R Φ) (rayRelationScalar R Φ) := by
  let f := (oneParamToRayDivisor Φ).toIntLinearMap
  let g := (rayRelationMap Φ).toIntLinearMap
  have hex_r : Function.Exact f g.rangeRestrict := fun b ↦ by
    rw [Subtype.ext_iff]; exact exact_oneParamToRayDivisor_rayRelationMap Φ b
  have hex_R := lTensor_exact R hex_r g.surjective_rangeRestrict
  have hcomp : LinearMap.lTensor R g =
      (LinearMap.lTensor R (LinearMap.range g).subtype).comp
        (LinearMap.lTensor R g.rangeRestrict) := by rw [← LinearMap.lTensor_comp]; rfl
  have hinj : Function.Injective (LinearMap.lTensor R (LinearMap.range g).subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hex : Function.Exact (LinearMap.lTensor R f) (LinearMap.lTensor R g) := by
    rw [LinearMap.exact_iff] at hex_R ⊢
    rw [hcomp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hinj), hex_R]
  intro c; have hc := hex ((tensorFinsuppIntEquiv R Φ.Ray).symm c)
  have hrel : LinearMap.lTensor R g ((tensorFinsuppIntEquiv R Φ.Ray).symm c) =
      rayRelationScalar R Φ c := by
    rw [← algebraLTeq_lTensor R g, ← rayRelationScalar_comp_tensorFinsuppIntEquiv R Φ,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [hrel] at hc
  refine hc.trans ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · rw [← algebraLTeq_lTensor] at hx
    simpa [oneParamToRayScalar, f] using congrArg (tensorFinsuppIntEquiv R Φ.Ray) hx
  · rw [← algebraLTeq_lTensor]
    exact (tensorFinsuppIntEquiv R Φ.Ray).injective (by simpa [oneParamToRayScalar, f] using hx)
/-- `ℚ`-linear ray-coordinate embedding `(ℚ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℚ] (Φ.Ray →₀ ℚ)`. -/
noncomputable def oneParamToRayRat (Φ : Fan i) :
    (ℚ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℚ] (Φ.Ray →₀ ℚ) := oneParamToRayScalar ℚ Φ
@[simp, grind =]
theorem oneParamToRayRat_tmul_apply (Φ : Fan i) (q : ℚ) (lam : OneParamSubgroup Φ) (ρ : Φ.Ray) :
    oneParamToRayRat Φ (q ⊗ₜ[ℤ] lam) ρ = q * (oneParamToRayDivisor Φ lam ρ : ℚ) :=
  oneParamToRayScalar_tmul_apply ℚ Φ q lam ρ
/-- `ℚ`-linear ray-generator relation map `(Φ.Ray →₀ ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] N)`. -/
noncomputable def rayRelationRat (Φ : Fan i) : (Φ.Ray →₀ ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] N) :=
  rayRelationScalar ℚ Φ
@[simp, grind =]
theorem rayRelationRat_single (Φ : Fan i) (ρ : Φ.Ray) (q : ℚ) :
    rayRelationRat Φ (Finsupp.single ρ q) = q ⊗ₜ[ℤ] Φ.rayGenerator ρ :=
  rayRelationScalar_single ℚ Φ ρ q
/-- `ℝ`-linear ray-coordinate embedding `(ℝ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℝ] (Φ.Ray →₀ ℝ)`. -/
noncomputable def oneParamToRayReal (Φ : Fan i) :
    (ℝ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℝ] (Φ.Ray →₀ ℝ) := oneParamToRayScalar ℝ Φ
@[simp, grind =]
theorem oneParamToRayReal_tmul_apply (Φ : Fan i) (r : ℝ) (lam : OneParamSubgroup Φ) (ρ : Φ.Ray) :
    oneParamToRayReal Φ (r ⊗ₜ[ℤ] lam) ρ = r * (oneParamToRayDivisor Φ lam ρ : ℝ) :=
  oneParamToRayScalar_tmul_apply ℝ Φ r lam ρ
/-- `ℝ`-linear ray-generator relation map `(Φ.Ray →₀ ℝ) →ₗ[ℝ] (ℝ ⊗[ℤ] N)`. -/
noncomputable def rayRelationReal (Φ : Fan i) : (Φ.Ray →₀ ℝ) →ₗ[ℝ] (ℝ ⊗[ℤ] N) :=
  rayRelationScalar ℝ Φ
@[simp, grind =]
theorem rayRelationReal_single (Φ : Fan i) (ρ : Φ.Ray) (r : ℝ) :
    rayRelationReal Φ (Finsupp.single ρ r) = r ⊗ₜ[ℤ] Φ.rayGenerator ρ :=
  rayRelationScalar_single ℝ Φ ρ r
/-- Injectivity of `oneParamToRayRat Φ`. -/
theorem oneParamToRayRat_injective (Φ : Fan i) : Function.Injective (oneParamToRayRat Φ) :=
  oneParamToRayScalar_injective ℚ Φ
/-- Injectivity of `oneParamToRayReal Φ`. -/
theorem oneParamToRayReal_injective (Φ : Fan i) : Function.Injective (oneParamToRayReal Φ) :=
  oneParamToRayScalar_injective ℝ Φ
/-- Exactness of `0 → ℚ ⊗[ℤ] OneParamSubgroup Φ → (Φ.Ray →₀ ℚ) → ℚ ⊗[ℤ] N` at `Φ.Ray →₀ ℚ`. -/
theorem exact_oneParamToRayRat_rayRelationRat (Φ : Fan i) :
    Function.Exact (oneParamToRayRat Φ) (rayRelationRat Φ) :=
  exact_oneParamToRayScalar_rayRelationScalar ℚ Φ
/-- Exactness of `0 → ℝ ⊗[ℤ] OneParamSubgroup Φ → (Φ.Ray →₀ ℝ) → ℝ ⊗[ℤ] N` at `Φ.Ray →₀ ℝ`. -/
theorem exact_oneParamToRayReal_rayRelationReal (Φ : Fan i) :
    Function.Exact (oneParamToRayReal Φ) (rayRelationReal Φ) :=
  exact_oneParamToRayScalar_rayRelationScalar ℝ Φ
private theorem exists_pos_nat_mul_eq_intCast {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧ ∀ j : ι, (D : ℚ) * q j = (a j : ℚ) := by
  let _ := Fintype.ofFinite ι; let D : ℕ := ∏ j : ι, (q j).den
  refine ⟨D, fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ),
    Finset.prod_pos fun j _ ↦ (q j).den_pos, fun j ↦ ?_⟩
  let d : ℕ := (q j).den; let k : ℕ := D / d; let m : ℤ := (q j).num
  have hmul : (k : ℚ) * (d : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hq : q j = (m : ℚ) / (d : ℚ) := (q j).num_div_den.symm
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q j).den_pos.ne'
  change (D : ℚ) * q j = ((m * (k : ℤ) : ℤ) : ℚ)
  rw [hq, ← hmul, mul_assoc, mul_div_cancel₀ _ hd0, Int.cast_mul, Int.cast_natCast, mul_comm]
/-- When `Φ.HasSpanningRays`, `rayRelationRat Φ` is surjective. -/
theorem rayRelationRat_surjective_of_hasSpanningRays {Φ : Fan i} (hspan : Φ.HasSpanningRays) :
    Function.Surjective (rayRelationRat Φ) := by
  let _ := Φ.lattice.free; let _ := Φ.lattice.finite; let b := Module.Free.chooseBasis ℤ N
  rw [← LinearMap.range_eq_top]; by_contra hlt
  obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hlt)
    (Module.Projective.of_basis (Module.Basis.ofVectorSpace ℚ _))
  obtain ⟨D, a, hDpos, ha⟩ := exists_pos_nat_mul_eq_intCast (fun j ↦ f ((1 : ℚ) ⊗ₜ[ℤ] b j))
  let mLin : N →ₗ[ℤ] ℤ := b.constr ℤ a
  have hm_eq : ∀ n : N, (mLin n : ℚ) = (D : ℚ) * f ((1 : ℚ) ⊗ₜ[ℤ] n) := fun n ↦ by
    conv_lhs => rw [← b.sum_repr n]
    conv_rhs => rw [← b.sum_repr n]
    rw [map_sum, Int.cast_sum, TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, smul_eq_mul, Int.cast_mul, b.constr_basis ℤ a j, ← ha j,
      TensorProduct.tmul_smul, map_zsmul, zsmul_eq_mul]; ring
  have hm0 : Φ.principalDivisorHom mLin.toAddMonoidHom = 0 := by
    ext ρ; simp only [Fan.principalDivisorHom_apply, Finsupp.coe_zero, Pi.zero_apply]
    have h1 : f ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) ∈ (LinearMap.range (rayRelationRat Φ)).map f :=
      ⟨_, ⟨Finsupp.single ρ 1, rayRelationRat_single Φ ρ 1⟩, rfl⟩
    rw [hf_ker, Submodule.mem_bot] at h1
    exact_mod_cast (by rw [hm_eq, h1, mul_zero] : (mLin (Φ.rayGenerator ρ) : ℚ) = 0)
  have hm_zero := (Φ.principalDivisorHom_injective_iff.2 hspan) (hm0.trans (map_zero _).symm)
  apply hf_ne; refine (b.baseChange ℚ).ext fun j ↦ ?_
  rw [Module.Basis.baseChange_apply, LinearMap.zero_apply]
  have h0 := hm_eq (b j)
  rw [show mLin (b j) = 0 from DFunLike.congr_fun hm_zero (b j), Int.cast_zero] at h0
  exact (mul_eq_zero.1 h0.symm).resolve_left (Nat.cast_ne_zero.2 hDpos.ne')
/-- For a complete fan `Φ`, `rayRelationRat Φ : (Φ.Ray →₀ ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] N)` is surjective. -/
theorem rayRelationRat_surjective {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Function.Surjective (rayRelationRat Φ) :=
  rayRelationRat_surjective_of_hasSpanningRays hΦ.hasSpanningRays
/-- For a complete fan `Φ`, `rayRelationReal Φ : (Φ.Ray →₀ ℝ) →ₗ[ℝ] (ℝ ⊗[ℤ] N)` is surjective. -/
theorem rayRelationReal_surjective {Φ : Fan i} (hΦ : Φ.IsComplete) :
    Function.Surjective (rayRelationReal Φ) := by
  intro x
  let eCancel := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N
  obtain ⟨y, rfl⟩ : ∃ y : ℝ ⊗[ℚ] (ℚ ⊗[ℤ] N), eCancel y = x := ⟨eCancel.symm x, by simp⟩
  induction y using TensorProduct.inductionOn with
  | tmul r z =>
    obtain ⟨c, rfl⟩ := rayRelationRat_surjective hΦ z
    refine ⟨c.mapRange (fun q : ℚ ↦ r * (q : ℝ)) (by simp), ?_⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ h₁ h₂ =>
      rw [Finsupp.mapRange_add (fun _ _ ↦ by push_cast; ring), map_add, map_add,
        TensorProduct.tmul_add, map_add, h₁, h₂]
    | single ρ q =>
      rw [Finsupp.mapRange_single, rayRelationReal_single, rayRelationRat_single,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_comm]; rfl
  | add y₁ y₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
    exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂]⟩

/-! #### Induced Cocharacter Isomorphisms (`ℤ`, `ℚ`, and `ℝ`) -/

private theorem oneParamToRayDivisor_symm_ker {Φ : Fan i} (x : (rayRelationMap Φ).ker) :
    oneParamToRayDivisor Φ ((oneParamEquivRayRelations Φ).symm x) = x.1 := by
  rw [← coe_oneParamEquivRayRelations, AddEquiv.apply_symm_apply]

/-- Under `IsAmplyEquivalentVia`, `Finsupp.equivMapDomain Ψ` induces
`OneParamSubgroup Φ₁ ≃+ OneParamSubgroup Φ₂`. -/
noncomputable def amplyEquivOneParamAddEquiv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    OneParamSubgroup Φ₁ ≃+ OneParamSubgroup Φ₂ where
  toFun lam := (oneParamEquivRayRelations Φ₂).symm
    ⟨(oneParamToRayDivisor Φ₁ lam).equivMapDomain Ψ,
      (hΨ.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₁ lam).2⟩
  invFun mu := (oneParamEquivRayRelations Φ₁).symm
    ⟨(oneParamToRayDivisor Φ₂ mu).equivMapDomain Ψ.symm,
      (hΨ.symm.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₂ mu).2⟩
  left_inv lam := oneParamToRayDivisor_injective Φ₁ <| by
    let x₁ : (rayRelationMap Φ₂).ker := ⟨(oneParamToRayDivisor Φ₁ lam).equivMapDomain Ψ,
      (hΨ.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₁ lam).2⟩
    let x₂ : (rayRelationMap Φ₁).ker :=
      ⟨(oneParamToRayDivisor Φ₂ ((oneParamEquivRayRelations Φ₂).symm x₁)).equivMapDomain Ψ.symm,
        (hΨ.symm.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₂ _).2⟩
    refine (oneParamToRayDivisor_symm_ker x₂).trans ?_
    change (oneParamToRayDivisor Φ₂ ((oneParamEquivRayRelations Φ₂).symm x₁)).equivMapDomain Ψ.symm
      = oneParamToRayDivisor Φ₁ lam
    rw [oneParamToRayDivisor_symm_ker x₁]; ext ρ; simp [x₁]
  right_inv mu := oneParamToRayDivisor_injective Φ₂ <| by
    let y₁ : (rayRelationMap Φ₁).ker := ⟨(oneParamToRayDivisor Φ₂ mu).equivMapDomain Ψ.symm,
      (hΨ.symm.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₂ mu).2⟩
    let y₂ : (rayRelationMap Φ₂).ker :=
      ⟨(oneParamToRayDivisor Φ₁ ((oneParamEquivRayRelations Φ₁).symm y₁)).equivMapDomain Ψ,
        (hΨ.rayRelationMap_eq_zero_iff _).1 (oneParamEquivRayRelations Φ₁ _).2⟩
    refine (oneParamToRayDivisor_symm_ker y₂).trans ?_
    change (oneParamToRayDivisor Φ₁ ((oneParamEquivRayRelations Φ₁).symm y₁)).equivMapDomain Ψ =
      oneParamToRayDivisor Φ₂ mu
    rw [oneParamToRayDivisor_symm_ker y₁]; ext ν; simp [y₁]
  map_add' lam₁ lam₂ := oneParamToRayDivisor_injective Φ₂ <| by
    refine (oneParamToRayDivisor_symm_ker _).trans (Eq.symm <|
      (map_add (oneParamToRayDivisor Φ₂) _ _).trans ?_)
    rw [oneParamToRayDivisor_symm_ker, oneParamToRayDivisor_symm_ker]; ext ν; simp
@[simp, grind =]
theorem oneParamToRayDivisor_amplyEquivOneParamAddEquiv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (lam : OneParamSubgroup Φ₁) :
    oneParamToRayDivisor Φ₂ (amplyEquivOneParamAddEquiv hΨ lam) =
      (oneParamToRayDivisor Φ₁ lam).equivMapDomain Ψ :=
  oneParamToRayDivisor_symm_ker _
theorem oneParamToRayDivisor_amplyEquivOneParamAddEquiv_apply_psi {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (lam : OneParamSubgroup Φ₁)
    (ρ : Φ₁.Ray) :
    oneParamToRayDivisor Φ₂ (amplyEquivOneParamAddEquiv hΨ lam) (Ψ ρ) =
      oneParamToRayDivisor Φ₁ lam ρ := by
  rw [oneParamToRayDivisor_amplyEquivOneParamAddEquiv]; simp
@[simp]
theorem amplyEquivOneParamAddEquiv_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivOneParamAddEquiv hΨ).symm = amplyEquivOneParamAddEquiv hΨ.symm := by
  apply AddEquiv.ext; intro lam; apply oneParamToRayDivisor_injective Φ₁
  rw [oneParamToRayDivisor_amplyEquivOneParamAddEquiv]; ext ρ
  have h := congrArg (fun d ↦ d (Ψ ρ))
    (oneParamToRayDivisor_amplyEquivOneParamAddEquiv hΨ ((amplyEquivOneParamAddEquiv hΨ).symm lam))
  rw [AddEquiv.apply_symm_apply] at h; simpa using h.symm

/-- Induced `ℚ`-linear isomorphism between rational one-parameter subgroup spaces. -/
noncomputable def amplyEquivOneParamRatIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (ℚ ⊗[ℤ] OneParamSubgroup Φ₁) ≃ₗ[ℚ] (ℚ ⊗[ℤ] OneParamSubgroup Φ₂) :=
  (amplyEquivOneParamAddEquiv hΨ).toIntLinearEquiv.baseChange ℤ ℚ _ _
@[simp, grind =]
theorem amplyEquivOneParamRatIso_tmul {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (q : ℚ) (lam : OneParamSubgroup Φ₁) :
    amplyEquivOneParamRatIso hΨ (q ⊗ₜ[ℤ] lam) = q ⊗ₜ[ℤ] amplyEquivOneParamAddEquiv hΨ lam := (rfl)
/-- Under `oneParamToRayRat`, `amplyEquivOneParamRatIso hΨ` acts by `Finsupp.equivMapDomain Ψ`. -/
@[simp, grind =]
theorem oneParamToRayRat_amplyEquivOneParamRatIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    oneParamToRayRat Φ₂ (amplyEquivOneParamRatIso hΨ x) =
      (oneParamToRayRat Φ₁ x).equivMapDomain Ψ := by
  induction x using TensorProduct.inductionOn with
  | tmul q lam =>
    ext ν; rw [amplyEquivOneParamRatIso_tmul, oneParamToRayRat_tmul_apply,
      oneParamToRayDivisor_amplyEquivOneParamAddEquiv]; simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; ext ν; simp
theorem oneParamToRayRat_amplyEquivOneParamRatIso_apply_psi {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁)
    (ρ : Φ₁.Ray) :
    oneParamToRayRat Φ₂ (amplyEquivOneParamRatIso hΨ x) (Ψ ρ) =
      oneParamToRayRat Φ₁ x ρ := by simp
@[simp]
theorem amplyEquivOneParamRatIso_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivOneParamRatIso hΨ).symm = amplyEquivOneParamRatIso hΨ.symm := by
  apply LinearEquiv.toLinearMap_injective; apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'; intro q lam
  change (amplyEquivOneParamRatIso hΨ).symm (q ⊗ₜ[ℤ] lam) =
    amplyEquivOneParamRatIso hΨ.symm (q ⊗ₜ[ℤ] lam)
  apply (amplyEquivOneParamRatIso hΨ).injective
  rw [LinearEquiv.apply_symm_apply, amplyEquivOneParamRatIso_tmul, amplyEquivOneParamRatIso_tmul,
    ← amplyEquivOneParamAddEquiv_symm hΨ, AddEquiv.apply_symm_apply]
/-- Induced `ℝ`-linear isomorphism between real one-parameter subgroup spaces. -/
noncomputable def amplyEquivOneParamRealIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (ℝ ⊗[ℤ] OneParamSubgroup Φ₁) ≃ₗ[ℝ] (ℝ ⊗[ℤ] OneParamSubgroup Φ₂) :=
  (amplyEquivOneParamAddEquiv hΨ).toIntLinearEquiv.baseChange ℤ ℝ _ _
@[simp, grind =]
theorem amplyEquivOneParamRealIso_tmul {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (r : ℝ) (lam : OneParamSubgroup Φ₁) :
    amplyEquivOneParamRealIso hΨ (r ⊗ₜ[ℤ] lam) = r ⊗ₜ[ℤ] amplyEquivOneParamAddEquiv hΨ lam := (rfl)
/-- Under `oneParamToRayReal`, `amplyEquivOneParamRealIso hΨ` acts by `Finsupp.equivMapDomain Ψ`. -/
@[simp, grind =]
theorem oneParamToRayReal_amplyEquivOneParamRealIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℝ ⊗[ℤ] OneParamSubgroup Φ₁) :
    oneParamToRayReal Φ₂ (amplyEquivOneParamRealIso hΨ x) =
      (oneParamToRayReal Φ₁ x).equivMapDomain Ψ := by
  induction x using TensorProduct.inductionOn with
  | tmul r lam =>
    ext ν; rw [amplyEquivOneParamRealIso_tmul, oneParamToRayReal_tmul_apply,
      oneParamToRayDivisor_amplyEquivOneParamAddEquiv]; simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; ext ν; simp
theorem oneParamToRayReal_amplyEquivOneParamRealIso_apply_psi {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℝ ⊗[ℤ] OneParamSubgroup Φ₁)
    (ρ : Φ₁.Ray) :
    oneParamToRayReal Φ₂ (amplyEquivOneParamRealIso hΨ x) (Ψ ρ) =
      oneParamToRayReal Φ₁ x ρ := by simp
@[simp]
theorem amplyEquivOneParamRealIso_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivOneParamRealIso hΨ).symm = amplyEquivOneParamRealIso hΨ.symm := by
  apply LinearEquiv.toLinearMap_injective; apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'; intro r lam
  change (amplyEquivOneParamRealIso hΨ).symm (r ⊗ₜ[ℤ] lam) =
    amplyEquivOneParamRealIso hΨ.symm (r ⊗ₜ[ℤ] lam)
  apply (amplyEquivOneParamRealIso hΨ).injective
  rw [LinearEquiv.apply_symm_apply, amplyEquivOneParamRealIso_tmul, amplyEquivOneParamRealIso_tmul,
    ← amplyEquivOneParamAddEquiv_symm hΨ, AddEquiv.apply_symm_apply]

/-! #### Rational and Real Lattice Isomorphisms and Cone Poset Equivalence -/

private theorem rayRelationRat_eq_zero_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (c : Φ₁.Ray →₀ ℚ) :
    rayRelationRat Φ₁ c = 0 ↔ rayRelationRat Φ₂ (c.equivMapDomain Ψ) = 0 := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (exact_oneParamToRayRat_rayRelationRat Φ₁ c).1 hc
    rw [← oneParamToRayRat_amplyEquivOneParamRatIso hΨ x]
    exact (exact_oneParamToRayRat_rayRelationRat Φ₂ _).2 ⟨amplyEquivOneParamRatIso hΨ x, rfl⟩
  · obtain ⟨y, hy⟩ := (exact_oneParamToRayRat_rayRelationRat Φ₂ _).1 hc
    have hx : oneParamToRayRat Φ₁ (amplyEquivOneParamRatIso hΨ.symm y) = c := by
      rw [oneParamToRayRat_amplyEquivOneParamRatIso hΨ.symm y, hy]; ext ρ; simp
    exact (exact_oneParamToRayRat_rayRelationRat Φ₁ c).2 ⟨_, hx⟩

/-- The unique `ℚ`-linear isomorphism `(ℚ ⊗[ℤ] N₁) ≃ₗ[ℚ] (ℚ ⊗[ℤ] N₂)` sending
`1 ⊗ₜ u_ρ ↦ 1 ⊗ₜ u_{Ψ(ρ)}`. -/
noncomputable def amplyEquivRatLatticeIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : (ℚ ⊗[ℤ] N₁) ≃ₗ[ℚ] (ℚ ⊗[ℤ] N₂) := by
  let eDom : (Φ₁.Ray →₀ ℚ) ≃ₗ[ℚ] (Φ₂.Ray →₀ ℚ) := Finsupp.domLCongr (R := ℚ) (M := ℚ) Ψ
  have hle₁ : LinearMap.ker (rayRelationRat Φ₁) ≤
      (LinearMap.ker (rayRelationRat Φ₂)).comap eDom.toLinearMap := fun c hc ↦ by
    change rayRelationRat Φ₂ (eDom c) = 0
    have heq : eDom c = c.equivMapDomain Ψ := by ext ν; simp [eDom, Finsupp.domLCongr_apply]
    exact heq ▸ (rayRelationRat_eq_zero_iff hΨ c).1 hc
  have hle₂ : LinearMap.ker (rayRelationRat Φ₂) ≤
      (LinearMap.ker (rayRelationRat Φ₁)).comap eDom.symm.toLinearMap := fun d hd ↦ by
    change rayRelationRat Φ₁ (eDom.symm d) = 0
    have heq : (eDom.symm d).equivMapDomain Ψ = d := by ext ν; simp [eDom, Finsupp.domLCongr_apply]
    have hd' : rayRelationRat Φ₂ d = 0 := hd
    exact (rayRelationRat_eq_zero_iff hΨ _).2 (by rwa [heq])
  let eQuot : ((Φ₁.Ray →₀ ℚ) ⧸ LinearMap.ker (rayRelationRat Φ₁)) ≃ₗ[ℚ]
      ((Φ₂.Ray →₀ ℚ) ⧸ LinearMap.ker (rayRelationRat Φ₂)) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ eDom.toLinearMap hle₁) (Submodule.mapQ _ _ eDom.symm.toLinearMap hle₂)
      (by ext d; simp) (by ext c; simp)
  exact (LinearMap.quotKerEquivOfSurjective (rayRelationRat Φ₁)
    (rayRelationRat_surjective h₁)).symm.trans <|
    eQuot.trans
      (LinearMap.quotKerEquivOfSurjective (rayRelationRat Φ₂) (rayRelationRat_surjective h₂))
/-- `amplyEquivRatLatticeIso` commutes with `rayRelationRat` and `Finsupp.equivMapDomain Ψ`. -/
@[simp, grind =]
theorem amplyEquivRatLatticeIso_rayRelationRat {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (c : Φ₁.Ray →₀ ℚ) :
    amplyEquivRatLatticeIso h₁ h₂ hΨ (rayRelationRat Φ₁ c) =
      rayRelationRat Φ₂ (c.equivMapDomain Ψ) := by
  dsimp only [amplyEquivRatLatticeIso]
  have hsymm : (LinearMap.quotKerEquivOfSurjective (rayRelationRat Φ₁)
      (rayRelationRat_surjective h₁)).symm (rayRelationRat Φ₁ c) = Submodule.Quotient.mk c :=
    (LinearMap.quotKerEquivOfSurjective (rayRelationRat Φ₁)
      (rayRelationRat_surjective h₁)).injective (by simp)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hsymm]
  change rayRelationRat Φ₂ (Finsupp.domLCongr (R := ℚ) (M := ℚ) Ψ c) = _
  congr 1

/-- `amplyEquivRatLatticeIso` maps `q ⊗ₜ Φ₁.rayGenerator ρ` to `q ⊗ₜ Φ₂.rayGenerator (Ψ ρ)`. -/
@[simp, grind =]
theorem amplyEquivRatLatticeIso_tmul_rayGenerator {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (q : ℚ) (ρ : Φ₁.Ray) :
    amplyEquivRatLatticeIso h₁ h₂ hΨ (q ⊗ₜ[ℤ] Φ₁.rayGenerator ρ) =
      q ⊗ₜ[ℤ] Φ₂.rayGenerator (Ψ ρ) := by
  rw [← rayRelationRat_single Φ₁ ρ q, amplyEquivRatLatticeIso_rayRelationRat,
    Finsupp.equivMapDomain_single, rayRelationRat_single]
/-- Any `ℚ`-linear map out of `ℚ ⊗[ℤ] N₁` is uniquely determined on `1 ⊗ₜ Φ₁.rayGenerator ρ`. -/
theorem eq_of_tmul_rayGenerator_eq {Φ₁ : Fan i₁} (h₁ : Φ₁.IsComplete)
    {W : Type*} [AddCommGroup W] [Module ℚ W] {f g : (ℚ ⊗[ℤ] N₁) →ₗ[ℚ] W}
    (hfg : ∀ ρ : Φ₁.Ray, f ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.rayGenerator ρ) =
      g ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.rayGenerator ρ)) : f = g := by
  apply LinearMap.ext; intro x; obtain ⟨c, rfl⟩ := rayRelationRat_surjective h₁ x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ hc₁ hc₂ => simp [hc₁, hc₂]
  | single ρ q =>
    rw [rayRelationRat_single, show q ⊗ₜ[ℤ] Φ₁.rayGenerator ρ =
      q • ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.rayGenerator ρ) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, hfg ρ]
/-- Uniqueness of `amplyEquivRatLatticeIso` on `1 ⊗ₜ u_ρ ↦ 1 ⊗ₜ u_{Ψ(ρ)}`. -/
theorem eq_amplyEquivRatLatticeIso_of_tmul_rayGenerator {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (f : (ℚ ⊗[ℤ] N₁) →ₗ[ℚ] (ℚ ⊗[ℤ] N₂))
    (hf : ∀ ρ : Φ₁.Ray, f ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.rayGenerator ρ) =
      (1 : ℚ) ⊗ₜ[ℤ] Φ₂.rayGenerator (Ψ ρ)) :
    f = (amplyEquivRatLatticeIso h₁ h₂ hΨ).toLinearMap :=
  eq_of_tmul_rayGenerator_eq h₁ fun ρ ↦
    (hf ρ).trans (amplyEquivRatLatticeIso_tmul_rayGenerator h₁ h₂ hΨ 1 ρ).symm
/-- Existence and uniqueness of the `ℚ`-linear isomorphism sending `1 ⊗ₜ u_ρ ↦ 1 ⊗ₜ u_{Ψ(ρ)}`. -/
theorem amplyEquivRatLatticeIso_unique {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    ∃! e : (ℚ ⊗[ℤ] N₁) ≃ₗ[ℚ] (ℚ ⊗[ℤ] N₂), ∀ ρ : Φ₁.Ray,
      e ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.rayGenerator ρ) = (1 : ℚ) ⊗ₜ[ℤ] Φ₂.rayGenerator (Ψ ρ) :=
  ⟨amplyEquivRatLatticeIso h₁ h₂ hΨ, fun ρ ↦ amplyEquivRatLatticeIso_tmul_rayGenerator h₁ h₂ hΨ 1 ρ,
    fun e he ↦ LinearEquiv.toLinearMap_injective
      (eq_amplyEquivRatLatticeIso_of_tmul_rayGenerator h₁ h₂ hΨ e.toLinearMap he)⟩
@[simp]
theorem amplyEquivRatLatticeIso_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivRatLatticeIso h₁ h₂ hΨ).symm = amplyEquivRatLatticeIso h₂ h₁ hΨ.symm :=
  LinearEquiv.toLinearMap_injective <|
    eq_amplyEquivRatLatticeIso_of_tmul_rayGenerator h₂ h₁ hΨ.symm _ fun ν ↦
      (amplyEquivRatLatticeIso h₁ h₂ hΨ).injective (by simp)
/-- Automatic equality of integral lattice ranks `Module.finrank ℤ N₁ = Module.finrank ℤ N₂`. -/
theorem IsAmplyEquivalentVia.finrank_eq {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : Module.finrank ℤ N₁ = Module.finrank ℤ N₂ := by
  let _ := Φ₁.lattice.free; let _ := Φ₂.lattice.free
  rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := N₁),
    ← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := N₂)]
  exact (amplyEquivRatLatticeIso h₁ h₂ hΨ).finrank_eq
/-- Amply equivalent fans automatically live in lattices of equal integral rank. -/
theorem AreAmplyEquivalent.finrank_eq {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h : AreAmplyEquivalent Φ₁ Φ₂) : Module.finrank ℤ N₁ = Module.finrank ℤ N₂ :=
  let ⟨h₁, h₂, _, hΨ⟩ := h; hΨ.finrank_eq h₁ h₂
/-- Commutative diagram of rational cocharacter-to-ray-to-lattice short exact sequences. -/
theorem amplyEquiv_shortExactSequence_rat {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    Function.Injective (oneParamToRayRat Φ₁) ∧
      Function.Exact (oneParamToRayRat Φ₁) (rayRelationRat Φ₁) ∧
      Function.Surjective (rayRelationRat Φ₁) ∧
      Function.Injective (oneParamToRayRat Φ₂) ∧
      Function.Exact (oneParamToRayRat Φ₂) (rayRelationRat Φ₂) ∧
      Function.Surjective (rayRelationRat Φ₂) ∧
      (∀ x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁,
        oneParamToRayRat Φ₂ (amplyEquivOneParamRatIso hΨ x) =
          (oneParamToRayRat Φ₁ x).equivMapDomain Ψ) ∧
      ∀ c : Φ₁.Ray →₀ ℚ,
        amplyEquivRatLatticeIso h₁ h₂ hΨ (rayRelationRat Φ₁ c) =
          rayRelationRat Φ₂ (c.equivMapDomain Ψ) :=
  ⟨oneParamToRayRat_injective Φ₁, exact_oneParamToRayRat_rayRelationRat Φ₁,
    rayRelationRat_surjective h₁, oneParamToRayRat_injective Φ₂,
    exact_oneParamToRayRat_rayRelationRat Φ₂, rayRelationRat_surjective h₂,
    oneParamToRayRat_amplyEquivOneParamRatIso hΨ,
    amplyEquivRatLatticeIso_rayRelationRat h₁ h₂ hΨ⟩

/-- Canonical additive embedding `(ℚ ⊗[ℤ] N) →+ V` sending `q ⊗ₜ n ↦ (q : ℝ) • i n`. -/
noncomputable def ratLatticeToReal (Φ : Fan i) : (ℚ ⊗[ℤ] N) →+ V :=
  Φ.lattice.isBaseChange.equiv.toAddMonoidHom.comp <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N).toAddMonoidHom.comp
      (TensorProduct.mk ℚ ℝ (ℚ ⊗[ℤ] N) 1).toAddMonoidHom
@[simp, grind =]
theorem ratLatticeToReal_tmul (Φ : Fan i) (q : ℚ) (n : N) :
    ratLatticeToReal Φ (q ⊗ₜ[ℤ] n) = (q : ℝ) • i n := by
  change Φ.lattice.isBaseChange.equiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N) ((1 : ℝ) ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] n))) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Rat.smul_one_eq_cast,
    Φ.lattice.isBaseChange.equiv_tmul]; rfl
/-- `ratLatticeToReal Φ` is injective. -/
theorem ratLatticeToReal_injective (Φ : Fan i) : Function.Injective (ratLatticeToReal Φ) :=
  Φ.lattice.isBaseChange.equiv.injective.comp <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N).injective.comp
      (Module.Flat.tensorProduct_mk_injective (R := ℚ) (S := ℝ) (M := ℚ ⊗[ℤ] N))

/-- Compatible `ℝ`-linear isomorphism `V₁ ≃ₗ[ℝ] V₂` extending `amplyEquivRatLatticeIso h₁ h₂ hΨ`. -/
noncomputable def amplyEquivRealIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : V₁ ≃ₗ[ℝ] V₂ :=
  Φ₁.lattice.isBaseChange.equiv.symm.trans <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N₁).symm.trans <|
      ((amplyEquivRatLatticeIso h₁ h₂ hΨ).baseChange ℚ ℝ _ _).trans <|
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N₂).trans
          Φ₂.lattice.isBaseChange.equiv
/-- Compatibility of `amplyEquivRealIso` with `amplyEquivRatLatticeIso` via `ratLatticeToReal`. -/
theorem amplyEquivRealIso_ratLatticeToReal {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℚ ⊗[ℤ] N₁) :
    amplyEquivRealIso h₁ h₂ hΨ (ratLatticeToReal Φ₁ x) =
      ratLatticeToReal Φ₂ (amplyEquivRatLatticeIso h₁ h₂ hΨ x) := by
  dsimp [amplyEquivRealIso, ratLatticeToReal]; simp
/-- Action of `amplyEquivRealIso` on lattice vectors `i₁ n` via `amplyEquivRatLatticeIso`. -/
theorem amplyEquivRealIso_lattice {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (n : N₁) :
    amplyEquivRealIso h₁ h₂ hΨ (i₁ n) =
      ratLatticeToReal Φ₂ (amplyEquivRatLatticeIso h₁ h₂ hΨ ((1 : ℚ) ⊗ₜ[ℤ] n)) := by
  rw [show i₁ n = ratLatticeToReal Φ₁ ((1 : ℚ) ⊗ₜ[ℤ] n) by simp, amplyEquivRealIso_ratLatticeToReal]
/-- `amplyEquivRealIso` maps `i₁ (Φ₁.rayGenerator ρ)` to `i₂ (Φ₂.rayGenerator (Ψ ρ))`. -/
@[simp, grind =]
theorem amplyEquivRealIso_rayGenerator {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (ρ : Φ₁.Ray) :
    amplyEquivRealIso h₁ h₂ hΨ (i₁ (Φ₁.rayGenerator ρ)) = i₂ (Φ₂.rayGenerator (Ψ ρ)) := by
  rw [amplyEquivRealIso_lattice, amplyEquivRatLatticeIso_tmul_rayGenerator, ratLatticeToReal_tmul,
    Rat.cast_one, one_smul]
/-- Uniqueness of `amplyEquivRealIso` among `ℝ`-linear maps matching on ray generators. -/
theorem eq_amplyEquivRealIso_of_rayGenerator {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (g : V₁ →ₗ[ℝ] V₂)
    (hg : ∀ ρ : Φ₁.Ray, g (i₁ (Φ₁.rayGenerator ρ)) = i₂ (Φ₂.rayGenerator (Ψ ρ))) :
    g = (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap := by
  have hker : Submodule.span ℝ (Set.range (i₁ ∘ Φ₁.rayGenerator)) ≤
      LinearMap.ker (g - (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap) := by
    rw [Submodule.span_le, Set.range_subset_iff]; intro ρ; simp [LinearMap.mem_ker, hg ρ]
  rw [Φ₁.hasSpanningRays_def.1 h₁.hasSpanningRays, top_le_iff] at hker
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 hker)
@[simp]
theorem amplyEquivRealIso_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivRealIso h₁ h₂ hΨ).symm = amplyEquivRealIso h₂ h₁ hΨ.symm :=
  LinearEquiv.toLinearMap_injective <|
    eq_amplyEquivRealIso_of_rayGenerator h₂ h₁ hΨ.symm _ fun ν ↦
      (amplyEquivRealIso h₁ h₂ hΨ).injective (by simp)

private theorem exists_primitiveCollection_subset {Φ : Fan i} {S : Finset Φ.Ray}
    (hS : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ S, ρ.toCone.1 ≤ σ) :
    ∃ P ⊆ S, Φ.IsPrimitiveCollection P := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hprop : ∀ Q : Finset Φ.Ray, Q ⊂ S → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ σ
    · exact ⟨S, Finset.Subset.rfl, (Φ.isPrimitiveCollection_def S).2 ⟨hS, hprop⟩⟩
    · simp only [not_forall] at hprop; obtain ⟨Q, hQS, hQ⟩ := hprop
      obtain ⟨P, hPQ, hP⟩ := ih Q.card (hn ▸ Finset.card_lt_card hQS) hQ rfl
      exact ⟨P, hPQ.trans hQS.subset, hP⟩
private theorem isFaceOf_map_linearEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) {τ σ : PointedCone ℝ E₁}
    (h : τ.IsFaceOf σ) :
    (PointedCone.map e.toLinearMap τ).IsFaceOf (PointedCone.map e.toLinearMap σ) := by
  refine ⟨Submodule.map_mono h.le, fun {x y a} hx hy ha hxy ↦ ?_⟩
  obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy; obtain ⟨z', hz', hz_eq⟩ := hxy
  have hsum : a • x' + y' = z' := e.injective (by simpa [map_add, map_smul] using hz_eq.symm)
  exact ⟨x', h.mem_of_smul_add_mem hx' hy' ha (hsum ▸ hz'), rfl⟩
private theorem exists_cone_le_map_amplyEquivRealIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {σ₁ : PointedCone ℝ V₁} (hσ₁ : σ₁ ∈ Φ₁.cones) :
    ∃ σ₂ ∈ Φ₂.cones, PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ₁ ≤ σ₂ := by
  classical
  let _ := Fintype.ofFinite Φ₁.Ray
  let L₁ : Finset Φ₁.Ray := Finset.univ.filter fun ρ ↦ ρ.toCone ≤ ⟨σ₁, hσ₁⟩
  have hcone₂ : ∃ σ₂ ∈ Φ₂.cones, ∀ ν ∈ L₁.map Ψ.toEmbedding, ν.toCone.1 ≤ σ₂ := by
    by_contra hnot
    obtain ⟨P₂, hP₂_sub, hP₂_prim⟩ := exists_primitiveCollection_subset hnot
    let P₁ : Finset Φ₁.Ray := P₂.map Ψ.symm.toEmbedding
    have hP₂_eq : P₁.map Ψ.toEmbedding = P₂ := by ext ν; simp [P₁]
    have hP₁_prim : Φ₁.IsPrimitiveCollection P₁ := (hΨ.1 P₁).1 (hP₂_eq ▸ hP₂_prim)
    refine ((Φ₁.isPrimitiveCollection_def P₁).1 hP₁_prim).1 ⟨σ₁, hσ₁, fun ρ hρ ↦ ?_⟩
    have hΨρ : Ψ ρ ∈ L₁.map Ψ.toEmbedding := hP₂_sub (by simpa [P₁] using hρ)
    have hρL₁ : ρ ∈ L₁ := by simpa using hΨρ
    exact (Finset.mem_filter.1 hρL₁).2
  obtain ⟨σ₂, hσ₂, hle₂⟩ := hcone₂; refine ⟨σ₂, hσ₂, ?_⟩
  have hhull := Φ₁.hull_rayGenerator_eq_cone ⟨σ₁, hσ₁⟩; dsimp only at hhull
  rw [← hhull, PointedCone.map, PointedCone.hull, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
  change amplyEquivRealIso h₁ h₂ hΨ (i₁ (Φ₁.rayGenerator ρ)) ∈ σ₂
  rw [amplyEquivRealIso_rayGenerator]
  exact hle₂ (Ψ ρ) (Finset.mem_map.2 ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_univ ρ, hρ⟩, rfl⟩)
    (Φ₂.rayGenerator_mem (Ψ ρ))
private theorem map_amplyEquivRealIso_mem_cones {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {τ₁ : PointedCone ℝ V₁} (hτ₁ : τ₁ ∈ Φ₁.cones) :
    PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap τ₁ ∈ Φ₂.cones := by
  obtain ⟨μ₁, hτμ, hμmax⟩ := Φ₁.finite_cones.exists_le_maximal hτ₁
  obtain ⟨σ₂, hσ₂, hμ_le⟩ := exists_cone_le_map_amplyEquivRealIso h₁ h₂ hΨ hμmax.prop
  obtain ⟨μ₁', hμ₁', hσ₂_le⟩ := exists_cone_le_map_amplyEquivRealIso h₂ h₁ hΨ.symm hσ₂
  have hcomp : PointedCone.map (amplyEquivRealIso h₂ h₁ hΨ.symm).toLinearMap
      (PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap μ₁) = μ₁ := by
    rw [← amplyEquivRealIso_symm h₁ h₂ hΨ, PointedCone.map_map, LinearEquiv.symm_comp,
      PointedCone.map_id]
  have hμ_le_μ' : μ₁ ≤ μ₁' := hcomp ▸ (Submodule.map_mono hμ_le).trans hσ₂_le
  have hμ'_eq : μ₁' = μ₁ := le_antisymm (hμmax.le_of_ge hμ₁' hμ_le_μ') hμ_le_μ'
  have hmap_eq : PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap μ₁ = σ₂ := by
    refine le_antisymm hμ_le ?_
    have hσ₂_μ₁ : PointedCone.map (amplyEquivRealIso h₂ h₁ hΨ.symm).toLinearMap σ₂ ≤ μ₁ :=
      hμ'_eq ▸ hσ₂_le
    have h1 : PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap
        (PointedCone.map (amplyEquivRealIso h₂ h₁ hΨ.symm).toLinearMap σ₂) ≤
        PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap μ₁ :=
      Submodule.map_mono hσ₂_μ₁
    rwa [← amplyEquivRealIso_symm h₁ h₂ hΨ, PointedCone.map_map, LinearEquiv.comp_symm,
      PointedCone.map_id] at h1
  exact Φ₂.mem_of_isFaceOf (hmap_eq ▸ hσ₂)
    (isFaceOf_map_linearEquiv (amplyEquivRealIso h₁ h₂ hΨ)
      (Φ₁.isFaceOf_of_le hμmax.prop hτ₁ hτμ))

/-- **Cone preservation under ample equivalence**: `σ₁ ∈ Φ₁.cones` iff its image under
`amplyEquivRealIso h₁ h₂ hΨ` belongs to `Φ₂.cones`. -/
theorem mem_cones_iff_map_amplyEquivRealIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (σ₁ : PointedCone ℝ V₁) :
    σ₁ ∈ Φ₁.cones ↔
      PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ₁ ∈ Φ₂.cones := by
  refine ⟨map_amplyEquivRealIso_mem_cones h₁ h₂ hΨ, fun hmap ↦ ?_⟩
  have hback := map_amplyEquivRealIso_mem_cones h₂ h₁ hΨ.symm hmap
  rwa [← amplyEquivRealIso_symm h₁ h₂ hΨ, PointedCone.map_map, LinearEquiv.symm_comp,
    PointedCone.map_id] at hback

/-- Order isomorphism `Φ₁.cones ≃o Φ₂.cones` induced by `amplyEquivRealIso h₁ h₂ hΨ`. -/
noncomputable def amplyEquivConeOrderIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : Φ₁.cones ≃o Φ₂.cones where
  toFun σ := ⟨PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ.1,
    (mem_cones_iff_map_amplyEquivRealIso h₁ h₂ hΨ σ.1).1 σ.2⟩
  invFun τ := ⟨PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).symm.toLinearMap τ.1,
    amplyEquivRealIso_symm h₁ h₂ hΨ ▸ (mem_cones_iff_map_amplyEquivRealIso h₂ h₁ hΨ.symm τ.1).1 τ.2⟩
  left_inv σ := Subtype.ext <| by
    dsimp only; rw [PointedCone.map_map, LinearEquiv.symm_comp, PointedCone.map_id]
  right_inv τ := Subtype.ext <| by
    dsimp only; rw [PointedCone.map_map, LinearEquiv.comp_symm, PointedCone.map_id]
  map_rel_iff' {σ τ} := by
    refine ⟨fun h ↦ ?_, fun h ↦ Submodule.map_mono h⟩
    have hmap : PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ.1 ≤
        PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap τ.1 := h
    have h' : PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).symm.toLinearMap
        (PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ.1) ≤
        PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).symm.toLinearMap
          (PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap τ.1) :=
      Submodule.map_mono hmap
    simp only [PointedCone.map_map, LinearEquiv.symm_comp, PointedCone.map_id] at h'
    exact h'
@[simp, grind =]
theorem coe_amplyEquivConeOrderIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (σ : Φ₁.cones) :
    (amplyEquivConeOrderIso h₁ h₂ hΨ σ : PointedCone ℝ V₂) =
      PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ.1 := (rfl)
@[simp]
theorem amplyEquivConeOrderIso_symm {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivConeOrderIso h₁ h₂ hΨ).symm = amplyEquivConeOrderIso h₂ h₁ hΨ.symm := by
  apply OrderIso.ext; funext τ; apply Subtype.ext
  change PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).symm.toLinearMap τ.1 = _
  rw [amplyEquivRealIso_symm]; rfl

/-- `amplyEquivConeOrderIso` carries maximal cones of `Φ₁` to maximal cones of `Φ₂`. -/
theorem maximal_amplyEquivConeOrderIso_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (σ : Φ₁.cones) :
    Maximal (· ∈ Φ₂.cones) (amplyEquivConeOrderIso h₁ h₂ hΨ σ).1 ↔
      Maximal (· ∈ Φ₁.cones) σ.1 := by
  refine ⟨fun hmax ↦ ⟨σ.2, fun τ hτ hστ ↦ ?_⟩,
    fun hmax ↦ ⟨(amplyEquivConeOrderIso h₁ h₂ hΨ σ).2, fun τ hτ hστ ↦ ?_⟩⟩
  · exact (amplyEquivConeOrderIso h₁ h₂ hΨ).le_iff_le.1 <|
      hmax.le_of_ge (amplyEquivConeOrderIso h₁ h₂ hΨ ⟨τ, hτ⟩).2
        ((amplyEquivConeOrderIso h₁ h₂ hΨ).monotone hστ)
  · let τ₁ : Φ₁.cones := (amplyEquivConeOrderIso h₁ h₂ hΨ).symm ⟨τ, hτ⟩
    exact (amplyEquivConeOrderIso h₁ h₂ hΨ).symm_apply_le.1 <|
      hmax.le_of_ge τ₁.2 ((amplyEquivConeOrderIso h₁ h₂ hΨ).le_symm_apply.2 hστ)
/-- Unbundled maximal-cone invariance under `PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ)`. -/
theorem maximal_map_amplyEquivRealIso_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) {σ₁ : PointedCone ℝ V₁} :
    Maximal (· ∈ Φ₂.cones) (PointedCone.map (amplyEquivRealIso h₁ h₂ hΨ).toLinearMap σ₁) ↔
      Maximal (· ∈ Φ₁.cones) σ₁ := by
  by_cases hσ₁ : σ₁ ∈ Φ₁.cones
  · exact maximal_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ⟨σ₁, hσ₁⟩
  · have hσ₂ := mt (mem_cones_iff_map_amplyEquivRealIso h₁ h₂ hΨ σ₁).2 hσ₁
    exact ⟨fun h ↦ (hσ₂ h.prop).elim, fun h ↦ (hσ₁ h.prop).elim⟩
/-- `amplyEquivConeOrderIso` transports `ρ.toCone` to `(Ψ ρ).toCone`. -/
@[simp, grind =]
theorem amplyEquivConeOrderIso_toCone {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (ρ : Φ₁.Ray) :
    amplyEquivConeOrderIso h₁ h₂ hΨ ρ.toCone = (Ψ ρ).toCone := by
  apply Subtype.ext
  rw [coe_amplyEquivConeOrderIso, Φ₁.toCone_eq_hull_rayGenerator ρ,
    Φ₂.toCone_eq_hull_rayGenerator (Ψ ρ), PointedCone.map, PointedCone.hull, PointedCone.hull,
    Submodule.map_span, Set.image_singleton]; simp
/-- Ray containment in a cone is preserved along `Ψ` and `amplyEquivConeOrderIso`. -/
@[simp, grind =]
theorem toCone_psi_le_amplyEquivConeOrderIso_iff {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (ρ : Φ₁.Ray) (σ : Φ₁.cones) :
    (Ψ ρ).toCone ≤ amplyEquivConeOrderIso h₁ h₂ hΨ σ ↔ ρ.toCone ≤ σ := by
  rw [← amplyEquivConeOrderIso_toCone h₁ h₂ hΨ ρ, (amplyEquivConeOrderIso h₁ h₂ hΨ).le_iff_le]
/-- `amplyEquivConeOrderIso` maps the ray set of `σ : Φ₁.cones` onto the ray set of its image via
`Ψ`. -/
theorem coneRays_amplyEquivConeOrderIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (σ : Φ₁.cones) :
    {ν : Φ₂.Ray | ν.toCone ≤ amplyEquivConeOrderIso h₁ h₂ hΨ σ} =
      Ψ '' {ρ : Φ₁.Ray | ρ.toCone ≤ σ} := by
  ext ν; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hν ↦ ⟨Ψ.symm ν, ?_, Ψ.apply_symm_apply ν⟩,
    fun ⟨ρ, hρ, h⟩ ↦ h ▸ (toCone_psi_le_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ρ σ).2 hρ⟩
  exact (toCone_psi_le_amplyEquivConeOrderIso_iff h₁ h₂ hΨ (Ψ.symm ν) σ).1 (by simpa using hν)

end StructureOfCompleteFans

/-! ### 3. Smoothness Rigidity and Toric Scheme Isomorphism -/

section SmoothRigidity

variable {N V N₁ V₁ N₂ V₂ : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}

/-- Every maximal cone of a complete fan spans the ambient real vector space `V`. -/
theorem span_eq_top_of_isComplete_of_maximal {Φ : Fan i} (hΦ : Φ.IsComplete)
    {σ : PointedCone ℝ V} (hσ : Maximal (· ∈ Φ.cones) σ) :
    Submodule.span ℝ (σ : Set V) = ⊤ := by
  classical
  let _ := Φ.lattice.free; let _ := Φ.lattice.finite; have _ := Φ.lattice.finiteDimensional
  let d := Module.finrank ℤ N
  let eV : V ≃ₗ[ℝ] (Fin d → ℝ) :=
    (Φ.lattice.isBaseChange.basis (Module.finBasis ℤ N)).repr.trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin d))
  let σE : PointedCone ℝ (Fin d → ℝ) := PointedCone.map eV.toLinearMap σ
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior σE.toConvexCone.convex
    (⟨0, zero_mem σE⟩ : (σE : Set (Fin d → ℝ)).Nonempty)
  let S : Set (PointedCone ℝ V) := {τ ∈ Φ.cones | ¬ σ ≤ τ}
  have hSfin : S.Finite := Φ.finite_cones.subset fun _ hτ ↦ hτ.1
  let F : Set (Fin d → ℝ) := ⋃ τ ∈ S, (PointedCone.map eV.toLinearMap τ : Set (Fin d → ℝ))
  have hFclosed : IsClosed F := hSfin.isClosed_biUnion fun τ hτ ↦
    PointedCone.FG.isClosed ((Φ.isToricCone hτ.1).fg.map (eV.toLinearMap.restrictScalars _))
  have hx₀_not : x₀ ∉ F := by
    rw [Set.mem_iUnion₂]; rintro ⟨τ, hτS, hx₀τ⟩
    have hface : (PointedCone.map eV.toLinearMap (σ ⊓ τ)).IsFaceOf σE :=
      isFaceOf_map_linearEquiv eV (Φ.inf_isFaceOf_left hσ.prop hτS.1)
    have hx₀_inf : x₀ ∈ PointedCone.map eV.toLinearMap (σ ⊓ τ) := by
      obtain ⟨u, huσ, rfl⟩ := intrinsicInterior_subset hx₀; obtain ⟨u', hu'τ, hu_eq⟩ := hx₀τ
      exact ⟨u, ⟨huσ, (eV.injective hu_eq.symm).symm ▸ hu'τ⟩, rfl⟩
    have heq := hface.eq_of_mem_intrinsicInterior hx₀ hx₀_inf
    refine hτS.2 fun v hv ↦ ?_
    have hv_map : eV v ∈ PointedCone.map eV.toLinearMap (σ ⊓ τ) := by rw [heq]; exact ⟨v, hv, rfl⟩
    obtain ⟨v', hv', hv_eq⟩ := hv_map; exact (eV.injective hv_eq) ▸ hv'.2
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hFclosed.isOpen_compl x₀ hx₀_not
  have hball_sub : Metric.ball x₀ ε ⊆ (σE : Set (Fin d → ℝ)) := fun y hy ↦ by
    obtain ⟨τ, hτ, hyτ⟩ := Φ.isComplete_iff.1 hΦ (eV.symm y)
    have hy_map : y ∈ PointedCone.map eV.toLinearMap τ := ⟨eV.symm y, hyτ, eV.apply_symm_apply y⟩
    have hστ : σ ≤ τ := by_contra fun hnot ↦ hball hy (Set.mem_biUnion ⟨hτ, hnot⟩ hy_map)
    have hτ_eq : τ = σ := le_antisymm (hσ.le_of_ge hτ hστ) hστ
    subst hτ_eq; exact hy_map
  rw [eq_top_iff]; intro v _
  let w : Fin d → ℝ := eV v; let δ : ℝ := ε / (2 * (‖w‖ + 1))
  have hδpos : 0 < δ := div_pos hεpos (by positivity)
  have hdist : dist (x₀ + δ • w) x₀ < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδpos.le]
    calc (ε / (2 * (‖w‖ + 1))) * ‖w‖
      _ ≤ (ε / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) hδpos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hεpos
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := hball_sub hdist
  obtain ⟨u₀, hu₀, hu₀_eq⟩ := intrinsicInterior_subset hx₀
  change eV u₁ = x₀ + δ • w at hu₁_eq; change eV u₀ = x₀ at hu₀_eq
  have hv_eq : v = δ⁻¹ • (u₁ - u₀) := eV.injective <| by
    rw [map_smul, map_sub, hu₁_eq, hu₀_eq, add_sub_cancel_left, inv_smul_smul₀ hδpos.ne']
  rw [hv_eq]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span hu₁) (Submodule.subset_span hu₀))

private theorem closure_rayGenerators_eq_top_of_maximal_isRegularCone {Φ : Fan i}
    (hΦ : Φ.IsComplete) {σ : PointedCone ℝ V} (hσ : Maximal (· ∈ Φ.cones) σ)
    (hreg : IsRegularCone i σ) :
    AddSubgroup.closure (Φ.rayGenerator '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ.prop⟩}) = ⊤ := by
  let _ := Φ.lattice.free; let _ := Φ.lattice.finite
  have _ : Finite (ToricRay σ) := ToricRay.finite_of_fg hreg.fg
  obtain ⟨b, r, hb⟩ := hreg.exists_basis_finrank
  have hcard : Nat.card (ToricRay σ) = Module.finrank ℤ N := by
    rw [← (hreg.isSimplicialCone Φ.lattice).finrank_span,
      span_eq_top_of_isComplete_of_maximal hΦ hσ, finrank_top, Φ.lattice.finrank_eq]
  have hr_surj : Function.Surjective r := by
    let _ := Fintype.ofFinite (ToricRay σ)
    refine ((Fintype.bijective_iff_injective_and_card r).2 ⟨r.injective, ?_⟩).2
    rw [← Nat.card_eq_fintype_card, hcard, ← Nat.card_eq_fintype_card, Nat.card_fin]
  rw [eq_top_iff]; intro n _
  let H := AddSubgroup.closure (Φ.rayGenerator '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ.prop⟩})
  have hbH : ∀ j : Fin (Module.finrank ℤ N), b j ∈ H := fun j ↦ by
    obtain ⟨ν, rfl⟩ := hr_surj j
    rw [(hb.isPrimitiveGenerator_apply ν).eq_primitiveGenerator Φ.lattice hreg.toIsToricCone,
      ← Φ.rayGenerator_ofToricRay ⟨σ, hσ.prop⟩ ν]
    exact AddSubgroup.subset_closure
      ⟨Fan.Ray.ofToricRay Φ ⟨σ, hσ.prop⟩ ν, Fan.Ray.toCone_ofToricRay_le Φ ⟨σ, hσ.prop⟩ ν, rfl⟩
  rw [← b.sum_repr n]; exact sum_mem fun j _ ↦ zsmul_mem (hbH j) _

private theorem exists_intLattice_of_isRegular {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (n : N₁) :
    ∃ m : N₂, i₂ m = amplyEquivRealIso h₁ h₂ hΨ (i₁ n) := by
  obtain ⟨σ₀⟩ := h₁.nonempty_cones
  obtain ⟨σ₁, _, hσ₁max⟩ := Φ₁.finite_cones.exists_le_maximal σ₀.2
  have htop := closure_rayGenerators_eq_top_of_maximal_isRegularCone h₁ hσ₁max
    (Φ₁.isRegular_iff.1 hreg₁ σ₁ hσ₁max.prop)
  have hn : n ∈ AddSubgroup.closure
      (Φ₁.rayGenerator '' {ρ : Φ₁.Ray | ρ.toCone ≤ ⟨σ₁, hσ₁max.prop⟩}) := htop ▸ trivial
  exact AddSubgroup.closure_induction
    (by rintro _ ⟨ρ, _, rfl⟩
        exact ⟨Φ₂.rayGenerator (Ψ ρ), (amplyEquivRealIso_rayGenerator h₁ h₂ hΨ ρ).symm⟩)
    ⟨0, by simp⟩
    (fun x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩ ↦ ⟨mx + my, by rw [map_add, map_add, map_add, hmx, hmy]⟩)
    (fun x _ ⟨mx, hmx⟩ ↦ ⟨-mx, by rw [map_neg, map_neg, map_neg, hmx]⟩) hn

/-- Integral lattice homomorphism `N₁ →+ N₂` factoring `amplyEquivRatLatticeIso` when `Φ₁` is
smooth (`IsRegular`). -/
noncomputable def amplyEquivIntLatticeHom {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) : N₁ →+ N₂ where
  toFun n := (exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ n).choose
  map_zero' := Φ₂.lattice.injective <| by
    rw [(exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ 0).choose_spec]; simp
  map_add' x y := Φ₂.lattice.injective <|
    ((exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ (x + y)).choose_spec).trans <| by
      rw [map_add, map_add, map_add, (exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ x).choose_spec,
        (exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ y).choose_spec]
@[simp, grind =]
theorem map_amplyEquivIntLatticeHom {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (n : N₁) :
    i₂ (amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ n) = amplyEquivRealIso h₁ h₂ hΨ (i₁ n) :=
  (exists_intLattice_of_isRegular h₁ h₂ hΨ hreg₁ n).choose_spec
/-- `amplyEquivIntLatticeHom` factors `amplyEquivRatLatticeIso` on `N₁`. -/
theorem amplyEquivRatLatticeIso_tmul_eq_intLatticeHom {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (n : N₁) :
    amplyEquivRatLatticeIso h₁ h₂ hΨ ((1 : ℚ) ⊗ₜ[ℤ] n) =
      (1 : ℚ) ⊗ₜ[ℤ] amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ n := by
  apply ratLatticeToReal_injective Φ₂
  rw [← amplyEquivRealIso_lattice, ratLatticeToReal_tmul, Rat.cast_one, one_smul,
    map_amplyEquivIntLatticeHom]
@[simp, grind =]
theorem amplyEquivIntLatticeHom_rayGenerator {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (ρ : Φ₁.Ray) :
    amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ (Φ₁.rayGenerator ρ) = Φ₂.rayGenerator (Ψ ρ) :=
  Φ₂.lattice.injective (by simp)
/-- Injectivity of `amplyEquivIntLatticeHom : N₁ →+ N₂`. -/
theorem amplyEquivIntLatticeHom_injective {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) :
    Function.Injective (amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁) := fun x y hxy ↦
  Φ₁.lattice.injective <| (amplyEquivRealIso h₁ h₂ hΨ).injective <| by
    rw [← map_amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ x,
      ← map_amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ y, hxy]
/-- Any complete fan amply equivalent to a smooth complete fan is simplicial. -/
theorem isSimplicial_of_amplyEquivalent_isRegular {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) : Φ₂.IsSimplicial := by
  rw [Fan.isSimplicial_iff]; intro σ₂ hσ₂
  let σ₁ : Φ₁.cones := (amplyEquivConeOrderIso h₁ h₂ hΨ).symm ⟨σ₂, hσ₂⟩
  obtain ⟨s, hsfin, hli, hs_eq⟩ :=
    ((Φ₁.isRegular_iff.1 hreg₁ σ₁.1 σ₁.2).isSimplicialCone Φ₁.lattice).isSimplicial
  let e := amplyEquivRealIso h₁ h₂ hΨ
  have hσ₂_eq : σ₂ = PointedCone.map e.toLinearMap σ₁.1 :=
    (congrArg Subtype.val ((amplyEquivConeOrderIso h₁ h₂ hΨ).apply_symm_apply ⟨σ₂, hσ₂⟩)).symm
  refine ⟨Φ₂.isToricCone hσ₂, e '' s, hsfin.image e,
    hli.image (f := e.toLinearMap) (by simp [LinearEquiv.ker]), ?_⟩
  rw [hσ₂_eq, ← hs_eq]
  exact (Submodule.map_span (e.toLinearMap.restrictScalars (Nonneg ℝ)) s).symm
/-- Construct `TauCeti.Toric.FanEquiv Φ₁ Φ₂` when `amplyEquivIntLatticeHom` is bijective. -/
noncomputable def amplyEquivFanEquivOfBijective {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular)
    (hbij : Function.Bijective (amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁)) : FanEquiv Φ₁ Φ₂ where
  latticeEquiv := AddEquiv.ofBijective (amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁) hbij
  realEquiv := amplyEquivRealIso h₁ h₂ hΨ
  map_lattice n := (map_amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ n).symm
  map_mem σ := (mem_cones_iff_map_amplyEquivRealIso h₁ h₂ hΨ σ).symm
/-- **Smoothness rigidity for amply equivalent complete fans**: when `Φ₁` is smooth, smoothness of
some maximal cone of `Φ₂`, bijectivity of `amplyEquivIntLatticeHom : N₁ →+ N₂`, and smoothness of
`Φ₂` are equivalent. -/
theorem amplyEquiv_isRegular_tfae {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) :
    [(∃ σ₂, Maximal (· ∈ Φ₂.cones) σ₂ ∧ IsRegularCone i₂ σ₂),
      Function.Bijective (amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁),
      Φ₂.IsRegular].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨σ₂, hσ₂max, hσ₂reg⟩
    refine ⟨amplyEquivIntLatticeHom_injective h₁ h₂ hΨ hreg₁, ?_⟩
    rw [← AddMonoidHom.range_eq_top, eq_top_iff,
      ← closure_rayGenerators_eq_top_of_maximal_isRegularCone h₂ hσ₂max hσ₂reg,
      AddSubgroup.closure_le]
    rintro _ ⟨ν, _, rfl⟩; exact ⟨Φ₁.rayGenerator (Ψ.symm ν), by simp⟩
  tfae_have 2 → 3 := fun hbij ↦
    (amplyEquivFanEquivOfBijective h₁ h₂ hΨ hreg₁ hbij).isRegular_iff.2 hreg₁
  tfae_have 3 → 1 := fun hreg₂ ↦ by
    obtain ⟨τ₀⟩ := h₂.nonempty_cones
    obtain ⟨σ₂, _, hσ₂max⟩ := Φ₂.finite_cones.exists_le_maximal τ₀.2
    exact ⟨σ₂, hσ₂max, Φ₂.isRegular_iff.1 hreg₂ σ₂ hσ₂max.prop⟩
  tfae_finish
/-- Combinatorial fan equivalence `FanEquiv Φ₁ Φ₂` between smooth amply equivalent complete fans. -/
noncomputable def amplyEquivFanEquiv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (hreg₂ : Φ₂.IsRegular) :
    FanEquiv Φ₁ Φ₂ :=
  amplyEquivFanEquivOfBijective h₁ h₂ hΨ hreg₁
    (((amplyEquiv_isRegular_tfae h₁ h₂ hΨ hreg₁).out 3 2).1 hreg₂)
@[simp] theorem amplyEquivFanEquiv_realEquiv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (hreg₂ : Φ₂.IsRegular) :
    (amplyEquivFanEquiv h₁ h₂ hΨ hreg₁ hreg₂).realEquiv = amplyEquivRealIso h₁ h₂ hΨ := (rfl)
@[simp] theorem coe_amplyEquivFanEquiv_latticeEquiv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (hreg₂ : Φ₂.IsRegular) :
    ((amplyEquivFanEquiv h₁ h₂ hΨ hreg₁ hreg₂).latticeEquiv : N₁ →+ N₂) =
      amplyEquivIntLatticeHom h₁ h₂ hΨ hreg₁ := (rfl)
end SmoothRigidity

section ToricSchemeIso
universe u
variable {N₁ N₂ : Type u} {V₁ V₂ : Type*}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂}
/-- Every `FanEquiv Φ₁ Φ₂` induces an isomorphism of toric schemes in `AlgebraicGeometry.Scheme`
via `FanHom.algebraicMap`. -/
noncomputable def fanEquivToricSchemeIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂} (e : FanEquiv Φ₁ Φ₂) :
    Φ₁.algebraicRealization ≅ Φ₂.algebraicRealization where
  hom := e.toFanHom.algebraicMap
  inv := e.symm.toFanHom.algebraicMap
  hom_inv_id := by
    rw [← FanHom.algebraicMap_comp, ← FanEquiv.toFanHom_trans, FanEquiv.self_trans_symm,
      FanEquiv.toFanHom_refl, FanHom.algebraicMap_id]
  inv_hom_id := by
    rw [← FanHom.algebraicMap_comp, ← FanEquiv.toFanHom_trans, FanEquiv.symm_trans_self,
      FanEquiv.toFanHom_refl, FanHom.algebraicMap_id]
@[simp, grind =] theorem fanEquivToricSchemeIso_hom {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (e : FanEquiv Φ₁ Φ₂) : (fanEquivToricSchemeIso e).hom = e.toFanHom.algebraicMap := (rfl)
@[simp, grind =] theorem fanEquivToricSchemeIso_inv {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (e : FanEquiv Φ₁ Φ₂) : (fanEquivToricSchemeIso e).inv = e.symm.toFanHom.algebraicMap := (rfl)
/-- Isomorphism of toric schemes `Φ₁.algebraicRealization ≅ Φ₂.algebraicRealization` induced when
both amply equivalent complete fans `Φ₁` and `Φ₂` are smooth. -/
noncomputable def amplyEquivToricSchemeIso {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (hreg₂ : Φ₂.IsRegular) :
    Φ₁.algebraicRealization ≅ Φ₂.algebraicRealization :=
  fanEquivToricSchemeIso (amplyEquivFanEquiv h₁ h₂ hΨ hreg₁ hreg₂)
@[simp] theorem amplyEquivToricSchemeIso_hom {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}
    (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hreg₁ : Φ₁.IsRegular) (hreg₂ : Φ₂.IsRegular) :
    (amplyEquivToricSchemeIso h₁ h₂ hΨ hreg₁ hreg₂).hom =
      (amplyEquivFanEquiv h₁ h₂ hΨ hreg₁ hreg₂).toFanHom.algebraicMap := (rfl)
end ToricSchemeIso

/-! ### 4. Projective Plane Counterexample, Perfect-Pairing Adjunction, and Primitive Cover -/

section FakeProjPlaneWitness
private lemma finThree_ne_cases {k k₀ : Fin 3} (h : k ≠ k₀) :
    k = cyclicNext k₀ ∨ k = cyclicNext (cyclicNext k₀) := by revert k k₀ h; decide
/-- On any fake toric projective plane, `C` is a primitive collection iff every ray is in `C`. -/
theorem isPrimitiveCollection_fakeProjPlaneFan_iff {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) (C : Finset (fakeProjPlaneFan h).Ray) :
    (fakeProjPlaneFan h).IsPrimitiveCollection C ↔ ∀ ρ, ρ ∈ C := by
  revert C; rw [fakeProjPlaneFan_def]; intro C
  let hc := h.isCyclicPlanarFanRays; let Φ := planarCyclicFan hc
  let _ := Fintype.ofFinite Φ.Ray; let e : Fin 3 ≃ Φ.Ray := planarCyclicFanRayEquiv hc
  have hle_ray : ∀ k : Fin 3, (e k).toCone.1 ≤ planarCyclicMaxCone ![n₁, n₂, n₃] k ∧
      (e (cyclicNext k)).toCone.1 ≤ planarCyclicMaxCone ![n₁, n₂, n₃] k := fun k ↦ by
    rw [toCone_planarCyclicFanRayEquiv, toCone_planarCyclicFanRayEquiv, planarCyclicMaxCone_def,
      PointedCone.hull, PointedCone.hull, Submodule.span_le, Submodule.span_le,
      Set.singleton_subset_iff, Set.singleton_subset_iff]
    exact ⟨fst_mem_planarTwoRayCone _ _, snd_mem_planarTwoRayCone _ _⟩
  have hproper_cone : ∀ Q : Finset Φ.Ray, Q ⊂ Finset.univ →
      ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ σ := fun Q hQ ↦ by
    obtain ⟨ρ₀, _, hρ₀_not⟩ := Finset.exists_of_ssubset hQ
    let m : Fin 3 := cyclicNext (e.symm ρ₀)
    refine ⟨planarCyclicMaxCone ![n₁, n₂, n₃] m,
      planarCyclicMaxCone_mem_planarCyclicFan hc m, fun ρ hρ ↦ ?_⟩
    have hne : e.symm ρ ≠ e.symm ρ₀ := fun hk ↦ hρ₀_not ((e.symm.injective hk) ▸ hρ)
    rcases finThree_ne_cases hne with h1 | h2
    · have hρm : e m = ρ := by rw [← e.apply_symm_apply ρ]; congr 1; exact h1.symm
      exact hρm ▸ (hle_ray m).1
    · have hρm : e (cyclicNext m) = ρ := by rw [← e.apply_symm_apply ρ]; congr 1; exact h2.symm
      exact hρm ▸ (hle_ray m).2
  have huniv_not_cone : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ (Finset.univ : Finset Φ.Ray), ρ.toCone.1 ≤ σ := by
    rintro ⟨σ, hσ, hle⟩
    have hmem : ∀ k : Fin 3, intCastVec (![n₁, n₂, n₃] k) ∈ σ := fun k ↦ by
      have hm := Φ.rayGenerator_mem (e k)
      rw [rayGenerator_planarCyclicFanRayEquiv] at hm; exact hle (e k) (Finset.mem_univ _) hm
    have hneg : -intCastVec n₁ ∈ σ := by
      have hsum : intCastVec n₂ + intCastVec n₃ = -intCastVec n₁ := by
        rw [← map_add, ← map_neg]; congr 1
        ext j; have hj := congrFun h.2.2.2.1 j; simp at hj ⊢; omega
      exact hsum ▸ add_mem (hmem 1) (hmem 2)
    exact (Φ.isToricCone hσ).salient (intCastVec n₁) (hmem 0)
      (mt intCastVec_eq_zero_iff.1 h.1.ne_zero) hneg
  rw [Φ.isPrimitiveCollection_def, ← Finset.eq_univ_iff_forall]
  refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ ⟨huniv_not_cone, hproper_cone⟩⟩
  by_contra hne_univ; exact hC.1 (hproper_cone C (Finset.ssubset_univ_iff.2 hne_univ))
private theorem sum_fakeProjPlaneRays_eq_zero_iff {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) (c₀ c₁ c₂ : ℤ) :
    c₀ • n₁ + c₁ • n₂ + c₂ • n₃ = 0 ↔ c₀ = c₂ ∧ c₁ = c₂ := by
  have hn₃ : n₃ = -(n₁ + n₂) := by ext j; have hj := congrFun h.2.2.2.1 j; simp at hj ⊢; omega
  rw [show c₀ • n₁ + c₁ • n₂ + c₂ • n₃ = (c₀ - c₂) • n₁ + (c₁ - c₂) • n₂ by
    rw [hn₃]; ext j; simp; ring]
  refine ⟨fun h0 ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  have h00 : (c₀ - c₂) * n₁ 0 + (c₁ - c₂) * n₂ 0 = 0 := by simpa using congrFun h0 0
  have h01 : (c₀ - c₂) * n₁ 1 + (c₁ - c₂) * n₂ 1 = 0 := by simpa using congrFun h0 1
  have hdet_ne : n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0 ≠ 0 := by simpa [finTwoDet_apply] using h.2.2.2.2.ne'
  have hd1 : (c₀ - c₂) * (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) = 0 := by
    linear_combination n₂ 1 * h00 - n₂ 0 * h01
  have hd2 : (c₁ - c₂) * (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) = 0 := by
    linear_combination n₁ 0 * h01 - n₁ 1 * h00
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 hd1).resolve_right hdet_ne),
    sub_eq_zero.1 ((mul_eq_zero.1 hd2).resolve_right hdet_ne)⟩
/-- Any ray bijection between two fake toric projective plane fans is an ample equivalence. -/
theorem isAmplyEquivalentVia_fakeProjPlaneFan {u₁ u₂ u₃ v₁ v₂ v₃ : Fin 2 → ℤ}
    (hu : IsFakeProjPlaneRays u₁ u₂ u₃) (hv : IsFakeProjPlaneRays v₁ v₂ v₃)
    (Ψ : (fakeProjPlaneFan hu).Ray ≃ (fakeProjPlaneFan hv).Ray) :
    IsAmplyEquivalentVia (fakeProjPlaneFan hu) (fakeProjPlaneFan hv) Ψ := by
  have hprim_u := isPrimitiveCollection_fakeProjPlaneFan_iff hu
  have hprim_v := isPrimitiveCollection_fakeProjPlaneFan_iff hv
  rw [fakeProjPlaneFan_def] at hprim_u hprim_v
  revert Ψ; rw [fakeProjPlaneFan_def hu, fakeProjPlaneFan_def hv]; intro Ψ
  let Φu := planarCyclicFan hu.isCyclicPlanarFanRays
  let Φv := planarCyclicFan hv.isCyclicPlanarFanRays
  let _ := Fintype.ofFinite Φu.Ray; let _ := Fintype.ofFinite Φv.Ray
  rw [isAmplyEquivalentVia_iff_sum]; refine ⟨fun C ↦ ?_, fun a ↦ ?_⟩
  · rw [hprim_v, hprim_u]
    exact ⟨fun hall ρ ↦ by simpa using hall (Ψ ρ),
      fun hall ν ↦ Finset.mem_map.2 ⟨Ψ.symm ν, hall _, Ψ.apply_symm_apply ν⟩⟩
  · let eu : Fin 3 ≃ Φu.Ray := planarCyclicFanRayEquiv hu.isCyclicPlanarFanRays
    let ev : Fin 3 ≃ Φv.Ray := planarCyclicFanRayEquiv hv.isCyclicPlanarFanRays
    have hsum_u : (∑ ρ : Φu.Ray, a ρ • Φu.rayGenerator ρ) =
        a (eu 0) • u₁ + a (eu 1) • u₂ + a (eu 2) • u₃ := by
      rw [← eu.sum_comp (fun ρ ↦ a ρ • Φu.rayGenerator ρ), Fin.sum_univ_three]; simp [Φu, eu]
    have hsum_v : (∑ ρ : Φu.Ray, a ρ • Φv.rayGenerator (Ψ ρ)) =
        a (Ψ.symm (ev 0)) • v₁ + a (Ψ.symm (ev 1)) • v₂ + a (Ψ.symm (ev 2)) • v₃ := by
      rw [← (ev.trans Ψ.symm).sum_comp (fun ρ ↦ a ρ • Φv.rayGenerator (Ψ ρ)), Fin.sum_univ_three]
      simp [Φv, ev]
    rw [hsum_u, hsum_v, sum_fakeProjPlaneRays_eq_zero_iff hu, sum_fakeProjPlaneRays_eq_zero_iff hv]
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have hval : ∀ k : Fin 3, a (eu k) = a (eu 2) := fun k ↦ by
        fin_cases k; exacts [hc.1, hc.2, rfl]
      have heq : ∀ ρ : Φu.Ray, a ρ = a (eu 2) := fun ρ ↦ by rw [← eu.apply_symm_apply ρ, hval]
      exact ⟨(heq _).trans (heq _).symm, (heq _).trans (heq _).symm⟩
    · have hval : ∀ k : Fin 3, a (Ψ.symm (ev k)) = a (Ψ.symm (ev 2)) := fun k ↦ by
        fin_cases k; exacts [hc.1, hc.2, rfl]
      have heq : ∀ ρ : Φu.Ray, a ρ = a (Ψ.symm (ev 2)) := fun ρ ↦ by
        have h1 := hval (ev.symm (Ψ ρ)); rwa [ev.apply_symm_apply, Ψ.symm_apply_apply] at h1
      exact ⟨(heq _).trans (heq _).symm, (heq _).trans (heq _).symm⟩
/-- Any two fake toric projective plane fans are amply equivalent. -/
theorem areAmplyEquivalent_fakeProjPlaneFan {u₁ u₂ u₃ v₁ v₂ v₃ : Fin 2 → ℤ}
    (hu : IsFakeProjPlaneRays u₁ u₂ u₃) (hv : IsFakeProjPlaneRays v₁ v₂ v₃) :
    AreAmplyEquivalent (fakeProjPlaneFan hu) (fakeProjPlaneFan hv) := by
  let e : (fakeProjPlaneFan hu).Ray ≃ (fakeProjPlaneFan hv).Ray :=
    (Equiv.cast (congrArg Fan.Ray (fakeProjPlaneFan_def hu))).trans <|
      (planarCyclicFanRayEquiv hu.isCyclicPlanarFanRays).symm.trans <|
        (planarCyclicFanRayEquiv hv.isCyclicPlanarFanRays).trans
          (Equiv.cast (congrArg Fan.Ray (fakeProjPlaneFan_def hv).symm))
  exact ⟨isComplete_fakeProjPlaneFan hu, isComplete_fakeProjPlaneFan hv,
    e, isAmplyEquivalentVia_fakeProjPlaneFan hu hv e⟩
/-- The three primitive ray generators `(2, 3)`, `(1, -1)`, `(-3, -2)` contrasted with `ℙ²`. -/
def chengSingularProjPlaneRays : Fin 3 → (Fin 2 → ℤ) := ![![2, 3], ![1, -1], ![-3, -2]]
@[simp, grind =] theorem chengSingularProjPlaneRays_zero :
    chengSingularProjPlaneRays 0 = ![2, 3] := (rfl)
@[simp, grind =] theorem chengSingularProjPlaneRays_one :
    chengSingularProjPlaneRays 1 = ![1, -1] := (rfl)
@[simp, grind =] theorem chengSingularProjPlaneRays_two :
    chengSingularProjPlaneRays 2 = ![-3, -2] := (rfl)
/-- Counter-clockwise ordering `((2, 3), (-3, -2), (1, -1))` of `chengSingularProjPlaneRays`. -/
theorem isFakeProjPlaneRays_chengSingularProjPlane :
    IsFakeProjPlaneRays ![2, 3] ![-3, -2] ![1, -1] :=
  ⟨isPrimitive_def.2 ⟨2 • LinearMap.proj 0 - LinearMap.proj 1, by decide⟩,
    isPrimitive_def.2 ⟨LinearMap.proj 0 - 2 • LinearMap.proj 1, by decide⟩,
    isPrimitive_def.2 ⟨LinearMap.proj 0, by decide⟩, by decide, by decide⟩
/-- The complete planar fan in `ℝ²` with ray generators `(2, 3)`, `(1, -1)`, `(-3, -2)`. -/
noncomputable abbrev chengSingularProjPlaneFan : Fan (intCastVec (d := 2)) :=
  fakeProjPlaneFan isFakeProjPlaneRays_chengSingularProjPlane
/-- Explicit ray bijection from standard `ℙ²` to `chengSingularProjPlaneFan` sending
`(1, 0) ↦ (2, 3)`, `(0, 1) ↦ (1, -1)`, `(-1, -1) ↦ (-3, -2)`. -/
noncomputable def chengProjPlaneRayEquiv :
    (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).Ray ≃ chengSingularProjPlaneFan.Ray :=
  (Equiv.cast (congrArg Fan.Ray (fakeProjPlaneFan_def isFakeProjPlaneRays_stdProjPlane))).trans <|
    (planarCyclicFanRayEquiv isFakeProjPlaneRays_stdProjPlane.isCyclicPlanarFanRays).symm.trans <|
      (Equiv.swap (1 : Fin 3) 2).trans <|
        (planarCyclicFanRayEquiv
          isFakeProjPlaneRays_chengSingularProjPlane.isCyclicPlanarFanRays).trans
          (Equiv.cast (congrArg Fan.Ray
            (fakeProjPlaneFan_def isFakeProjPlaneRays_chengSingularProjPlane).symm))
/-- `chengProjPlaneRayEquiv` sends ray `stdProjPlaneRays k` to `chengSingularProjPlaneRays k`. -/
theorem exists_rayGenerator_chengProjPlaneRayEquiv (k : Fin 3) :
    ∃ ρ : (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).Ray,
      (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).rayGenerator ρ = stdProjPlaneRays k ∧
        chengSingularProjPlaneFan.rayGenerator (chengProjPlaneRayEquiv ρ) =
          chengSingularProjPlaneRays k := by
  have hgen : ∀ {Φ Ψ : Fan (intCastVec (d := 2))} (h : Φ = Ψ) (r : Ψ.Ray),
      Φ.rayGenerator (Equiv.cast (congrArg Fan.Ray h.symm) r) = Ψ.rayGenerator r := by
    rintro Φ _ rfl r; rfl
  let hstd := fakeProjPlaneFan_def isFakeProjPlaneRays_stdProjPlane
  let hch := fakeProjPlaneFan_def isFakeProjPlaneRays_chengSingularProjPlane
  let ρ₀ := planarCyclicFanRayEquiv isFakeProjPlaneRays_stdProjPlane.isCyclicPlanarFanRays k
  refine ⟨Equiv.cast (congrArg Fan.Ray hstd.symm) ρ₀, ?_, ?_⟩
  · rw [hgen hstd ρ₀, rayGenerator_planarCyclicFanRayEquiv]; fin_cases k <;> rfl
  · dsimp only [chengProjPlaneRayEquiv, Equiv.trans_apply]
    have hcast : Equiv.cast (congrArg Fan.Ray hstd)
        (Equiv.cast (congrArg Fan.Ray hstd.symm) ρ₀) = ρ₀ := by simp
    rw [hcast, Equiv.symm_apply_apply, hgen hch, rayGenerator_planarCyclicFanRayEquiv]
    fin_cases k <;> decide
/-- `chengSingularProjPlaneFan` is complete. -/
theorem isComplete_chengSingularProjPlaneFan : chengSingularProjPlaneFan.IsComplete :=
  isComplete_fakeProjPlaneFan isFakeProjPlaneRays_chengSingularProjPlane
/-- `chengSingularProjPlaneFan` is simplicial. -/
theorem isSimplicial_chengSingularProjPlaneFan : chengSingularProjPlaneFan.IsSimplicial :=
  isSimplicial_fakeProjPlaneFan isFakeProjPlaneRays_chengSingularProjPlane
/-- `chengSingularProjPlaneFan` is not smooth (`¬ IsRegular`), since adjacent determinant is `5`. -/
theorem not_isRegular_chengSingularProjPlaneFan : ¬ chengSingularProjPlaneFan.IsRegular := by
  rw [chengSingularProjPlaneFan, isRegular_fakeProjPlaneFan_iff]; decide
/-- `ℙ²` and `chengSingularProjPlaneFan` are amply equivalent via `chengProjPlaneRayEquiv`. -/
theorem isAmplyEquivalentVia_stdProjPlane_chengSingularProjPlane :
    IsAmplyEquivalentVia (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane)
      chengSingularProjPlaneFan chengProjPlaneRayEquiv :=
  isAmplyEquivalentVia_fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane
    isFakeProjPlaneRays_chengSingularProjPlane chengProjPlaneRayEquiv
/-- Standard `ℙ²` and `chengSingularProjPlaneFan` are amply equivalent complete fans. -/
theorem areAmplyEquivalent_stdProjPlane_chengSingularProjPlane :
    AreAmplyEquivalent (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane)
      chengSingularProjPlaneFan :=
  ⟨isComplete_fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane,
    isComplete_chengSingularProjPlaneFan,
    chengProjPlaneRayEquiv, isAmplyEquivalentVia_stdProjPlane_chengSingularProjPlane⟩
/-- Ample equivalence does not imply fan equivalence or smoothness: `ℙ²` and
`chengSingularProjPlaneFan` are complete and `AreAmplyEquivalent`, `ℙ²` is smooth, while
`chengSingularProjPlaneFan` is simplicial, not smooth, and admits no `FanEquiv` to `ℙ²`. -/
theorem chengSingularProjPlane_counterexample :
    (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).IsComplete ∧
      chengSingularProjPlaneFan.IsComplete ∧
      AreAmplyEquivalent (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane)
        chengSingularProjPlaneFan ∧
      (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).IsRegular ∧
      chengSingularProjPlaneFan.IsSimplicial ∧
      ¬ chengSingularProjPlaneFan.IsRegular ∧
      ¬ Nonempty (FanEquiv (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane)
        chengSingularProjPlaneFan) :=
  ⟨isComplete_fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane,
    isComplete_chengSingularProjPlaneFan, areAmplyEquivalent_stdProjPlane_chengSingularProjPlane,
    isRegular_fakeProjPlaneFan_stdProjPlane, isSimplicial_chengSingularProjPlaneFan,
    not_isRegular_chengSingularProjPlaneFan, fun ⟨e⟩ ↦ not_isRegular_chengSingularProjPlaneFan
      (e.isRegular_iff.2 isRegular_fakeProjPlaneFan_stdProjPlane)⟩
end FakeProjPlaneWitness

section PerfectPairingAdjunction
variable {K V₁ W₁ V₂ W₂ V₃ W₃ : Type*} [CommSemiring K]
  [AddCommMonoid V₁] [AddCommMonoid W₁] [Module K V₁] [Module K W₁]
  [AddCommMonoid V₂] [AddCommMonoid W₂] [Module K V₂] [Module K W₂]
  [AddCommMonoid V₃] [AddCommMonoid W₃] [Module K V₃] [Module K W₃]
/-- Given perfect pairings `p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K` and `p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K`, the dual
linear map `f^* : V₂ →ₗ[K] V₁` of `f : W₁ →ₗ[K] W₂` characterized by
`p₂ v₂ (f w₁) = p₁ (f^* v₂) w₁`. -/
noncomputable def pairingAdjoint {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (f : W₁ →ₗ[K] W₂) : V₂ →ₗ[K] V₁ :=
  let _ := hp₁; let _ := hp₂
  p₁.toPerfPair.symm.toLinearMap.comp (f.dualMap.comp p₂.toPerfPair.toLinearMap)
@[simp, grind =] theorem pairingAdjoint_apply {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (f : W₁ →ₗ[K] W₂) (v₂ : V₂) (w₁ : W₁) :
    p₁ (pairingAdjoint hp₁ hp₂ f v₂) w₁ = p₂ v₂ (f w₁) := by
  let _ := hp₁; let _ := hp₂; simp [pairingAdjoint]
/-- Symmetric orientation `p₂ v₂ (f w₁) = p₁ (pairingAdjoint hp₁ hp₂ f v₂) w₁`. -/
theorem pairing_apply_eq_pairingAdjoint {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (f : W₁ →ₗ[K] W₂) (v₂ : V₂) (w₁ : W₁) :
    p₂ v₂ (f w₁) = p₁ (pairingAdjoint hp₁ hp₂ f v₂) w₁ :=
  (pairingAdjoint_apply hp₁ hp₂ f v₂ w₁).symm
/-- Uniqueness of `pairingAdjoint hp₁ hp₂ f v₂` characterized by pairing against all `w₁ : W₁`. -/
theorem eq_pairingAdjoint_iff {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (f : W₁ →ₗ[K] W₂) (v₁ : V₁) (v₂ : V₂) :
    v₁ = pairingAdjoint hp₁ hp₂ f v₂ ↔ ∀ w₁ : W₁, p₁ v₁ w₁ = p₂ v₂ (f w₁) := by
  refine ⟨fun h w₁ ↦ by subst h; exact pairingAdjoint_apply hp₁ hp₂ f v₂ w₁, fun h ↦ ?_⟩
  apply hp₁.bijective_left.injective; ext w₁; rw [h w₁, pairingAdjoint_apply]
@[simp] theorem pairingAdjoint_id {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} (hp₁ : p₁.IsPerfPair) :
    pairingAdjoint hp₁ hp₁ (LinearMap.id : W₁ →ₗ[K] W₁) = LinearMap.id := by
  ext v₁; exact ((eq_pairingAdjoint_iff hp₁ hp₁ LinearMap.id v₁ v₁).2 fun _ ↦ rfl).symm
/-- Contravariant functoriality `(g ∘ f)^* = f^* ∘ g^*` of `pairingAdjoint`. -/
theorem pairingAdjoint_comp {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    {p₃ : V₃ →ₗ[K] W₃ →ₗ[K] K} (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (hp₃ : p₃.IsPerfPair)
    (g : W₂ →ₗ[K] W₃) (f : W₁ →ₗ[K] W₂) :
    pairingAdjoint hp₁ hp₃ (g.comp f) =
      (pairingAdjoint hp₁ hp₂ f).comp (pairingAdjoint hp₂ hp₃ g) := by
  ext v₃; exact ((eq_pairingAdjoint_iff hp₁ hp₃ (g.comp f) _ v₃).2 fun w₁ ↦ by simp).symm
/-- Contravariant linear equivalence `V₂ ≃ₗ[K] V₁` induced by `e : W₁ ≃ₗ[K] W₂`. -/
noncomputable def pairingAdjointEquiv {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (e : W₁ ≃ₗ[K] W₂) : V₂ ≃ₗ[K] V₁ :=
  LinearEquiv.ofLinearMap (pairingAdjoint hp₁ hp₂ e.toLinearMap)
    (pairingAdjoint hp₂ hp₁ e.symm.toLinearMap)
    (by rw [← pairingAdjoint_comp, e.symm_comp, pairingAdjoint_id])
    (by rw [← pairingAdjoint_comp, e.comp_symm, pairingAdjoint_id])
@[simp, grind =] theorem coe_pairingAdjointEquiv {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K}
    {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K} (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (e : W₁ ≃ₗ[K] W₂) :
    (pairingAdjointEquiv hp₁ hp₂ e : V₂ →ₗ[K] V₁) = pairingAdjoint hp₁ hp₂ e.toLinearMap := (rfl)
@[simp, grind =] theorem pairingAdjointEquiv_apply {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K}
    {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K} (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (e : W₁ ≃ₗ[K] W₂)
    (v₂ : V₂) (w₁ : W₁) :
    p₁ (pairingAdjointEquiv hp₁ hp₂ e v₂) w₁ = p₂ v₂ (e w₁) :=
  pairingAdjoint_apply hp₁ hp₂ e.toLinearMap v₂ w₁
@[simp] theorem pairingAdjointEquiv_symm {p₁ : V₁ →ₗ[K] W₁ →ₗ[K] K} {p₂ : V₂ →ₗ[K] W₂ →ₗ[K] K}
    (hp₁ : p₁.IsPerfPair) (hp₂ : p₂.IsPerfPair) (e : W₁ ≃ₗ[K] W₂) :
    (pairingAdjointEquiv hp₁ hp₂ e).symm = pairingAdjointEquiv hp₂ hp₁ e.symm := (rfl)
/-- Over a field `F`, `p.IsPerfPair` into finite-dimensional `W` holds iff `p` is bijective. -/
theorem isPerfPair_iff_bijective {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] [FiniteDimensional F W] (p : V →ₗ[F] W →ₗ[F] F) :
    p.IsPerfPair ↔ Function.Bijective p :=
  ⟨fun hp ↦ hp.bijective_left, fun hp ↦ LinearMap.IsPerfPair.of_bijective p hp⟩
/-- Over a field `F`, left- and right-separating pairings on finite-dimensional `V` are perfect. -/
theorem isPerfPair_of_separating {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] [FiniteDimensional F V] {p : V →ₗ[F] W →ₗ[F] F}
    (hL : p.SeparatingLeft) (hR : p.SeparatingRight) : p.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hL))
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hR))
end PerfectPairingAdjunction

section UnionOfPrimitiveCollections
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
/-- In any complete fan `Φ`, every ray `ρ : Φ.Ray` belongs to some primitive collection of `Φ`. -/
theorem exists_isPrimitiveCollection_mem {Φ : Fan i} (hΦ : Φ.IsComplete) (ρ : Φ.Ray) :
    ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ ρ ∈ C := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  obtain ⟨σ, hσ, hneg⟩ := Φ.isComplete_iff.1 hΦ (-i (Φ.rayGenerator ρ))
  let S : Finset Φ.Ray := Finset.univ.filter fun ν : Φ.Ray ↦ ν.toCone ≤ ⟨σ, hσ⟩
  have hnot_cone : ¬ ∃ τ ∈ Φ.cones, ∀ ν ∈ insert ρ S, ν.toCone.1 ≤ τ := by
    rintro ⟨τ, hτ, hle⟩
    have hστ : (⟨σ, hσ⟩ : Φ.cones) ≤ ⟨τ, hτ⟩ :=
      Φ.le_iff_forall_ray_le.2 fun ν hν ↦
        hle ν (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ ν, hν⟩))
    exact (Φ.isToricCone hτ).salient (i (Φ.rayGenerator ρ))
      (hle ρ (Finset.mem_insert_self ρ S) (Φ.rayGenerator_mem ρ))
      (Φ.map_rayGenerator_ne_zero ρ) (hστ hneg)
  obtain ⟨C, hC_sub, hC_prim⟩ := exists_primitiveCollection_subset hnot_cone
  refine ⟨C, hC_prim, ?_⟩
  by_contra hρ_not
  exact ((Φ.isPrimitiveCollection_def C).1 hC_prim).1 ⟨σ, hσ, fun ν hν ↦
    (Finset.mem_filter.1 ((Finset.mem_insert.1 (hC_sub hν)).resolve_left
      fun h ↦ hρ_not (h ▸ hν))).2⟩
/-- **Union of primitive collections**: for any complete fan `Φ`, the union of all primitive
collections of `Φ` equals `Set.univ : Set Φ.Ray`. -/
theorem biUnion_isPrimitiveCollection_eq_univ {Φ : Fan i} (hΦ : Φ.IsComplete) :
    (⋃ (C : Finset Φ.Ray) (_ : Φ.IsPrimitiveCollection C), (C : Set Φ.Ray)) = Set.univ := by
  ext ρ; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
  obtain ⟨C, hC, hρ⟩ := exists_isPrimitiveCollection_mem hΦ ρ
  exact ⟨C, hC, hρ⟩
end UnionOfPrimitiveCollections
end Papers.arxiv_2102_02686
