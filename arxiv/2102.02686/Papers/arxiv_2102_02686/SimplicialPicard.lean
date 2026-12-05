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

public import PaperLib.Geometry.Toric.PlanarFan
public import PaperLib.Geometry.Toric.SimplicialCone
public import Papers.arxiv_2102_02686.ToricAmpleCone

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Simplicial Picard Groups, Toric Divisor Bases, and Rational Ray-Relation Ampleness

This module formalizes under standard Lean axioms Section 6.2 (Corollary 6.2, Proposition 6.3,
Corollary 6.4, and the rational ray-relation ampleness criterion) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Divisorial simplicial characterization (Corollary 6.2)**:
  `picardOffConeMap`, `picardOffConeRatMap`, `picardOffConeRealMap`,
  `divisorial_simplicial_characterization`.
- **Simplicial Picard group characterization (Proposition 6.3)**:
  `simplicial_picard_group`, `simplicialPicardRatEquivClassGroupRat`.
- **Explicit divisor bases of `Pic` and `Cl` (Corollary 6.4)**:
  `picardRatEquivOffCone`, `picardRatBasis`, `classGroupRatBasis`,
  `finrank_picardRat_of_isSimplicial`, `finrank_classGroupRat_of_isSimplicial`,
  `picardEquivOffConeOfIsRegular`, `picardEquivClassGroupOfIsRegular`,
  `picardPrimeDivisorOfIsRegular`, `picardBasisOfIsRegular`, `classGroupBasisOfIsRegular`,
  `cDiv_basis_isRegular`.
- **Rational ray-relation ampleness criterion (§6.2) and planar toric examples**:
  `isAmpleCartierDivisor_iff_forall_ratRelation`, `wallFunctionalReal_eq_sub_sum_of_ratRelation`,
  `mem_ampleCone_iff_forall_ratRelation`, `isProjectiveToricFan_p1ProdP1`,
  `mem_ampleCone_p1ProdP1_iff`, `isProjectiveToricFan_hirzebruchOne`,
  `mem_ampleCone_hirzebruchOne_iff`, `mem_ampleCone_hirzebruchOne_exceptional_iff`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 6.2: Corollary 6.2 (`\label{divisorial_simplicial_characterization}`),
  Proposition 6.3 (`\label{simplicial_picard_group}`),
  Corollary 6.4 (`\label{CDiv_basis}`), and the rational ray-relation ampleness proposition
  (lines 1895–1937) together with the `ℙ¹ × ℙ¹` and `F₁` ample-cone instantiations.

## Formalization notes

None.
-/

public section

open TauCeti TauCeti.Toric
open scoped Pointwise TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 0. Rational Tensor-Product Localization Helpers -/

section RatTensorHelpers

private theorem ratTensor_tmul_nsmul {M : Type*} [AddCommGroup M] (q : ℚ) (n : ℕ) (m : M) :
    q ⊗ₜ[ℤ] (n • m) = (q * (n : ℚ)) ⊗ₜ[ℤ] m := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp [add_nsmul, TensorProduct.tmul_add, ih, mul_add, TensorProduct.add_tmul]

private theorem isLocalizedModule_ratTensor (M : Type*) [AddCommGroup M] :
    IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
  (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ (TensorProduct.mk ℤ ℚ M 1)).mpr
    (TensorProduct.isBaseChange ℤ M ℚ)

private theorem ratTensor_exists_pos_nsmul_eq {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ K : ℕ, 0 < K ∧ ∃ m : M, x = (K : ℚ)⁻¹ ⊗ₜ[ℤ] m := by
  obtain ⟨⟨m, s⟩, hs⟩ := (isLocalizedModule_ratTensor M).surj x
  have hK : 0 < (s : ℤ).natAbs := Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero s.2)
  have hK0 : ((s : ℤ).natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hs' : ((s : ℤ) : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] m := by
    have h1 : (s : ℤ) • x = (1 : ℚ) ⊗ₜ[ℤ] m := hs
    rwa [← Int.cast_smul_eq_zsmul ℚ] at h1
  refine ⟨(s : ℤ).natAbs, hK, ?_⟩
  rcases Int.natAbs_eq (s : ℤ) with hpos | hneg
  · refine ⟨m, ?_⟩
    rw [show ((s : ℤ) : ℚ) = ((s : ℤ).natAbs : ℚ) by simpa using congrArg (Int.cast (R := ℚ)) hpos]
      at hs'
    have hinv := congrArg (fun y : ℚ ⊗[ℤ] M ↦ ((s : ℤ).natAbs : ℚ)⁻¹ • y) hs'
    rwa [inv_smul_smul₀ hK0, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hinv
  · refine ⟨-m, ?_⟩
    rw [show ((s : ℤ) : ℚ) = -((s : ℤ).natAbs : ℚ) by
      simpa using congrArg (Int.cast (R := ℚ)) hneg, neg_smul] at hs'
    have hsm' : ((s : ℤ).natAbs : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] (-m) := by
      rw [TensorProduct.tmul_neg, ← hs', neg_neg]
    have hinv := congrArg (fun y : ℚ ⊗[ℤ] M ↦ ((s : ℤ).natAbs : ℚ)⁻¹ • y) hsm'
    rwa [inv_smul_smul₀ hK0, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hinv

private theorem ratTensor_one_tmul_eq_zero_iff {M : Type*} [AddCommGroup M] (m : M) :
    (1 : ℚ) ⊗ₜ[ℤ] m = 0 ↔ ∃ K : ℕ, 0 < K ∧ K • m = 0 := by
  have _ := isLocalizedModule_ratTensor M
  refine ⟨fun h ↦ ?_, fun ⟨K, hK, hKm⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
      (TensorProduct.mk ℤ ℚ M 1)).mp h
    have hs' : (s : ℤ) • m = 0 := hs
    refine ⟨(s : ℤ).natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero s.2), ?_⟩
    rcases Int.natAbs_eq (s : ℤ) with hpos | hneg
    · rwa [hpos, natCast_zsmul] at hs'
    · rwa [hneg, neg_smul, neg_eq_zero, natCast_zsmul] at hs'
  · have h1 : (K : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] m) = 0 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← one_mul (K : ℚ),
        ← ratTensor_tmul_nsmul, hKm, TensorProduct.tmul_zero]
    exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hK.ne')

private theorem piTensorEquivPi_injective {S : Type*} [Finite S] {L : Type*} [AddCommGroup L]
    (K : Type*) [Field K] [Module.Flat ℤ K] (f : L →ₗ[ℤ] (S → ℤ)) (hf : Function.Injective f) :
    Function.Injective (LinearMap.liftBaseChange K
      ((LinearMap.compLeft (Algebra.ofId ℤ K).toLinearMap S).comp f)) := by
  classical
  let _ := Fintype.ofFinite S
  let ψ : (K ⊗[ℤ] (S → ℤ)) →ₗ[K] (S → K) :=
    LinearMap.liftBaseChange K (LinearMap.compLeft (Algebra.ofId ℤ K).toLinearMap S)
  have hψ_inj : Function.Injective ψ := by
    let bZ := Pi.basisFun ℤ S
    let bK := (TensorProduct.isBaseChange ℤ (S → ℤ) K).basis bZ
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx
    refine bK.ext_elem fun s ↦ ?_; rw [map_zero, Finsupp.zero_apply]
    have hx_eval : ψ x s = 0 := congrFun hx s
    rw [← bK.sum_repr x, map_sum, Finset.sum_apply] at hx_eval
    have hterm (t : S) : ψ (bK.repr x t • bK t) s = if t = s then bK.repr x t else 0 := by
      have hbt : bK t = (1 : K) ⊗ₜ[ℤ] Pi.single t (1 : ℤ) := by
        simpa [bK, bZ] using (TensorProduct.isBaseChange ℤ (S → ℤ) K).basis_apply bZ t
      rw [map_smul, hbt, Pi.smul_apply, smul_eq_mul]; simp [ψ, Pi.single_apply, eq_comm]
    simp_rw [hterm] at hx_eval; simpa using hx_eval
  have hcomp : (LinearMap.liftBaseChange K
      ((LinearMap.compLeft (Algebra.ofId ℤ K).toLinearMap S).comp f)).restrictScalars ℤ =
      (ψ.restrictScalars ℤ).comp (LinearMap.lTensor K f) :=
    TensorProduct.ext' fun r l ↦ by
      change LinearMap.liftBaseChange K _ (r ⊗ₜ[ℤ] l) = ψ (LinearMap.lTensor K f (r ⊗ₜ[ℤ] l))
      simp [ψ]
  exact fun x y hxy ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := K) f hf <| hψ_inj <|
    (DFunLike.congr_fun hcomp x).symm.trans (hxy.trans (DFunLike.congr_fun hcomp y))

end RatTensorHelpers

/-! ### 1. Corollary 6.2: Divisorial Simplicial Characterization -/

section DivisorialSimplicial

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Canonical coordinate inclusion `Pic(X_Φ) → ({ρ ∉ σ₀(1)} → ℤ)` induced by
`picardSublatticeEquiv`. -/
noncomputable def picardOffConeMap (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Φ.ToricPicardGroup →ₗ[ℤ] ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℤ) where
  toFun p ρ := ((picardSublatticeEquiv hσ₀ hspan).symm p : Φ.Ray →₀ ℤ) ρ.1
  map_add' _ _ := by ext ρ; simp
  map_smul' _ _ := by ext ρ; simp

@[simp, grind =]
theorem picardOffConeMap_apply (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (p : Φ.ToricPicardGroup)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardOffConeMap Φ hσ₀ hspan p ρ =
      ((picardSublatticeEquiv hσ₀ hspan).symm p : Φ.Ray →₀ ℤ) ρ.1 := by rfl

theorem picardOffConeMap_eq_wallFunctionalInt (Φ : Fan i) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (p : Φ.ToricPicardGroup)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardOffConeMap Φ hσ₀ hspan p ρ = wallFunctionalInt Φ hσ₀ hspan ρ.1 p := by
  obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
  rw [picardOffConeMap_apply, coe_picardSublatticeEquiv_symm_toToricPicardGroup]

/-- `picardOffConeMap` is injective whenever `σ₀ ∈ Φ.cones` is full-dimensional. -/
theorem picardOffConeMap_injective (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Function.Injective (picardOffConeMap Φ hσ₀ hspan) := fun p q hpq ↦ by
  apply (picardSublatticeEquiv hσ₀ hspan).symm.injective; apply Subtype.ext; ext ρ
  by_cases hρ : ρ.toCone.1 ≤ σ₀
  · exact (((mem_picardConeZeroSubgroup_iff Φ σ₀ _).mp
      ((picardSublatticeEquiv hσ₀ hspan).symm p).2).2 ρ hρ).trans
      (((mem_picardConeZeroSubgroup_iff Φ σ₀ _).mp
        ((picardSublatticeEquiv hσ₀ hspan).symm q).2).2 ρ hρ).symm
  · exact congrFun hpq ⟨ρ, hρ⟩

/-- `ℚ`-base change `Pic(X_Φ)_ℚ → ({ρ ∉ σ₀(1)} → ℚ)` of `picardOffConeMap`. -/
noncomputable def picardOffConeRatMap (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    PicardRat Φ →ₗ[ℚ] ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℚ) :=
  LinearMap.liftBaseChange ℚ
    ((LinearMap.compLeft (Algebra.ofId ℤ ℚ).toLinearMap _).comp (picardOffConeMap Φ hσ₀ hspan))

@[simp, grind =]
theorem picardOffConeRatMap_tmul (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (q : ℚ) (p : Φ.ToricPicardGroup)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardOffConeRatMap Φ hσ₀ hspan (q ⊗ₜ[ℤ] p) ρ =
      q * (picardOffConeMap Φ hσ₀ hspan p ρ : ℚ) := by simp [picardOffConeRatMap]

theorem picardOffConeRatMap_injective (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Function.Injective (picardOffConeRatMap Φ hσ₀ hspan) :=
  piTensorEquivPi_injective ℚ (picardOffConeMap Φ hσ₀ hspan)
    (picardOffConeMap_injective Φ hσ₀ hspan)

/-- `ℝ`-base change `Pic(X_Φ)_ℝ → ({ρ ∉ σ₀(1)} → ℝ)` of `picardOffConeMap`. -/
noncomputable def picardOffConeRealMap (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    PicardReal Φ →ₗ[ℝ] ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℝ) :=
  LinearMap.liftBaseChange ℝ
    ((LinearMap.compLeft (Algebra.ofId ℤ ℝ).toLinearMap _).comp (picardOffConeMap Φ hσ₀ hspan))

@[simp, grind =]
theorem picardOffConeRealMap_tmul (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (r : ℝ) (p : Φ.ToricPicardGroup)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardOffConeRealMap Φ hσ₀ hspan (r ⊗ₜ[ℤ] p) ρ =
      r * (picardOffConeMap Φ hσ₀ hspan p ρ : ℝ) := by simp [picardOffConeRealMap]

theorem picardOffConeRealMap_apply_eq_wallFunctionalReal (Φ : Fan i) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (x : PicardReal Φ)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardOffConeRealMap Φ hσ₀ hspan x ρ = wallFunctionalReal Φ hσ₀ hspan ρ.1 x := by
  have hcomp : ((LinearMap.proj ρ).comp (picardOffConeRealMap Φ hσ₀ hspan)).restrictScalars ℤ =
      (wallFunctionalReal Φ hσ₀ hspan ρ.1).restrictScalars ℤ :=
    TensorProduct.ext' fun r p ↦ by
      have hrt : r ⊗ₜ[ℤ] p = r • ((1 : ℝ) ⊗ₜ[ℤ] p) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change picardOffConeRealMap Φ hσ₀ hspan (r ⊗ₜ[ℤ] p) ρ =
        wallFunctionalReal Φ hσ₀ hspan ρ.1 (r ⊗ₜ[ℤ] p)
      rw [picardOffConeRealMap_tmul, hrt, map_smul, wallFunctionalReal_tmul_one, smul_eq_mul,
        picardOffConeMap_eq_wallFunctionalInt]
  exact DFunLike.congr_fun hcomp x

theorem picardOffConeRealMap_injective (Φ : Fan i) {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Function.Injective (picardOffConeRealMap Φ hσ₀ hspan) :=
  piTensorEquivPi_injective ℝ (picardOffConeMap Φ hσ₀ hspan)
    (picardOffConeMap_injective Φ hσ₀ hspan)

/-- **Corollary 6.2** (`divisorial_simplicial_characterization`): for a full-dimensional cone
`σ₀ ∈ Φ.cones`, bijectivity of `Pic(X_Φ)_ℝ → ⨁_{ρ ∉ σ₀(1)} ℝ D_ρ`, bijectivity of
`Pic(X_Φ)_ℚ → ⨁_{ρ ∉ σ₀(1)} ℚ D_ρ`, and `ℚ`-Cartierness of all prime divisors `D_ρ` with
`ρ ∉ σ₀(1)` are equivalent. -/
theorem divisorial_simplicial_characterization (Φ : Fan i) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    List.TFAE
      [ Function.Bijective (picardOffConeRealMap Φ hσ₀ hspan),
        Function.Bijective (picardOffConeRatMap Φ hσ₀ hspan),
        ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ₀ →
          ∃ K : ℕ, 0 < K ∧ K • Φ.primeDivisor ρ ∈ Φ.divisorOfSupportFunction.range ] := by
  classical
  let _ := Fintype.ofFinite {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}
  tfae_have 1 → 2 := fun hbijR ↦ by
    have _ : Module.Free ℤ Φ.ToricPicardGroup := module_free_toricPicardGroup ⟨σ₀, hσ₀, hspan⟩
    let bZ := Module.finBasis ℤ Φ.ToricPicardGroup
    have hfinQ : Module.finrank ℚ (PicardRat Φ) = Module.finrank ℤ Φ.ToricPicardGroup := by
      rw [Module.finrank_eq_card_basis ((TensorProduct.isBaseChange ℤ _ ℚ).basis bZ),
        Fintype.card_fin]
    have hfinR : Module.finrank ℝ (PicardReal Φ) = Module.finrank ℤ Φ.ToricPicardGroup := by
      rw [Module.finrank_eq_card_basis ((TensorProduct.isBaseChange ℤ _ ℝ).basis bZ),
        Fintype.card_fin]
    have hfinEqQ : Module.finrank ℚ (PicardRat Φ) =
        Module.finrank ℚ ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℚ) := by
      have hR : Module.finrank ℝ (PicardReal Φ) =
          Fintype.card {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} := by
        simpa using (LinearEquiv.ofBijective _ hbijR).finrank_eq
      rw [hfinQ, ← hfinR, hR, Module.finrank_pi]
    exact ⟨picardOffConeRatMap_injective Φ hσ₀ hspan,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinEqQ).mp
        (picardOffConeRatMap_injective Φ hσ₀ hspan)⟩
  tfae_have 2 → 1 := fun hbijQ ↦ ⟨picardOffConeRealMap_injective Φ hσ₀ hspan, fun v ↦ by
    have hunit (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
        Pi.single ρ (1 : ℝ) ∈ LinearMap.range (picardOffConeRealMap Φ hσ₀ hspan) := by
      obtain ⟨x, hx⟩ := hbijQ.2 (Pi.single ρ (1 : ℚ))
      obtain ⟨K, _, p, rfl⟩ := ratTensor_exists_pos_nsmul_eq x
      refine ⟨((K : ℝ)⁻¹) ⊗ₜ[ℤ] p, ?_⟩; ext ν
      have hν := congrArg (Rat.cast (K := ℝ)) (congrFun hx ν)
      rw [picardOffConeRatMap_tmul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
        Rat.cast_intCast] at hν
      rw [picardOffConeRealMap_tmul, hν]
      by_cases heq : ν = ρ
      · subst heq; simp
      · simp [heq]
    have hv : v = ∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}, v ρ • Pi.single ρ (1 : ℝ) := by
      ext ν; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]; exact Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (hunit ρ)⟩
  tfae_have 2 → 3 := fun hbijQ ρ hρ ↦ by
    let ρ' : {r : Φ.Ray // ¬ r.toCone.1 ≤ σ₀} := ⟨ρ, hρ⟩
    obtain ⟨x, hx⟩ := hbijQ.2 (Pi.single ρ' (1 : ℚ))
    obtain ⟨K, hK, p, rfl⟩ := ratTensor_exists_pos_nsmul_eq x
    refine ⟨K, hK, ?_⟩
    let D := (picardSublatticeEquiv hσ₀ hspan).symm p
    have hDK : D.1 = K • Φ.primeDivisor ρ := by
      ext ν
      by_cases hν : ν.toCone.1 ≤ σ₀
      · have hne : ρ ≠ ν := fun h ↦ hρ (h ▸ hν)
        rw [((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).2 ν hν]
        simp [Fan.primeDivisor_def, hne]
      · let ν' : {r : Φ.Ray // ¬ r.toCone.1 ≤ σ₀} := ⟨ν, hν⟩
        have hq := congrFun hx ν'
        rw [picardOffConeRatMap_tmul, picardOffConeMap_apply] at hq
        have hmul : (D.1 ν : ℚ) =
            (K : ℚ) * (Pi.single ρ' (1 : ℚ) : {r : Φ.Ray // ¬ r.toCone.1 ≤ σ₀} → ℚ) ν' := by
          have := congrArg (fun t : ℚ ↦ (K : ℚ) * t) hq
          rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), one_mul] at this
        by_cases heq : ν = ρ
        · subst heq
          have hQ : (D.1 ν : ℚ) = (K : ℚ) := by simpa [ρ', ν'] using hmul
          have hZ : D.1 ν = (K : ℤ) := by exact_mod_cast hQ
          simp [hZ, Fan.primeDivisor_def]
        · have hne : ν' ≠ ρ' := fun h ↦ heq (congrArg Subtype.val h)
          have hQ : (D.1 ν : ℚ) = 0 := by simpa [hne] using hmul
          have hZ : D.1 ν = 0 := by exact_mod_cast hQ
          simp [hZ, Fan.primeDivisor_def, Ne.symm heq]
    rw [← hDK]; exact ((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).1
  tfae_have 3 → 2 := fun hQCartier ↦ ⟨picardOffConeRatMap_injective Φ hσ₀ hspan, fun v ↦ by
    have hunit (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
        Pi.single ρ (1 : ℚ) ∈ LinearMap.range (picardOffConeRatMap Φ hσ₀ hspan) := by
      obtain ⟨K, hK, hKmem⟩ := hQCartier ρ.1 ρ.2
      let D : picardConeZeroSubgroup Φ σ₀ :=
        ⟨K • Φ.primeDivisor ρ.1, (mem_picardConeZeroSubgroup_iff Φ σ₀ _).mpr ⟨hKmem, fun ν hν ↦ by
          have hne : ρ.1 ≠ ν := fun h ↦ ρ.2 (h ▸ hν)
          simp [Fan.primeDivisor_def, hne]⟩⟩
      refine ⟨((K : ℚ)⁻¹) ⊗ₜ[ℤ] picardSublatticeEquiv hσ₀ hspan D, ?_⟩; ext ν
      rw [picardOffConeRatMap_tmul, picardOffConeMap_apply,
        (picardSublatticeEquiv hσ₀ hspan).symm_apply_apply]
      have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      by_cases heq : ν = ρ
      · subst heq; simp [D, Fan.primeDivisor_def, inv_mul_cancel₀ hK0]
      · have hne : ρ.1 ≠ ν.1 := fun h ↦ heq (Subtype.ext h.symm)
        simp [D, Fan.primeDivisor_def, hne, heq]
    have hv : v = ∑ ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}, v ρ • Pi.single ρ (1 : ℚ) := by
      ext ν; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]; exact Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (hunit ρ)⟩
  tfae_finish

end DivisorialSimplicial

/-! ### 2. Proposition 6.3: Simplicial Picard Group Characterization -/

section SimplicialPicardGroup

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Proposition 6.3** (`simplicial_picard_group`): a fan `Φ` is simplicial iff every Weil divisor
class is `ℚ`-Cartier, iff `Pic(X_Φ)` has finite exponent/index in `Cl(X_Φ)`, iff
`Pic(X_Φ)_ℚ → Cl(X_Φ)_ℚ` is an isomorphism. -/
theorem simplicial_picard_group (Φ : Fan i) :
    List.TFAE
      [ Φ.IsSimplicial,
        ∀ D : Φ.ToricClassGroup, ∃ K : ℕ, 0 < K ∧ K • D ∈ Φ.picardToClassGroupHom.range,
        ∃ K : ℕ, 0 < K ∧ ∀ D : Φ.ToricClassGroup, K • D ∈ Φ.picardToClassGroupHom.range,
        Function.Bijective (LinearMap.baseChange ℚ Φ.picardToClassGroupHom.toIntLinearMap) ] := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  tfae_have 1 → 2 := fun hsim c ↦
    Φ.exists_pos_nsmul_mem_range_picardToClassGroupHom
      (fun σ hσ ↦ ((Fan.isSimplicial_iff.mp hsim) σ hσ).isSimplicial) c
  tfae_have 2 → 3 := fun hQC ↦ by
    choose k hk_pos hk_mem using fun ρ : Φ.Ray ↦ hQC (Φ.toToricClassGroup (Φ.primeDivisor ρ))
    refine ⟨∏ ρ : Φ.Ray, k ρ, Finset.prod_pos fun ρ _ ↦ hk_pos ρ, fun c ↦ ?_⟩
    obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective c
    have hD : D = ∑ ρ : Φ.Ray, D ρ • Φ.primeDivisor ρ := by ext ν; simp [Fan.primeDivisor_def]
    rw [hD, map_sum, Finset.smul_sum]
    refine AddSubgroup.sum_mem _ fun ρ _ ↦ ?_
    rw [map_zsmul, smul_comm]; refine AddSubgroup.zsmul_mem _ ?_ (D ρ)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ ρ)
    rw [hq, mul_comm, mul_nsmul']; exact AddSubgroup.nsmul_mem _ (hk_mem ρ) q
  tfae_have 3 → 4 := fun ⟨K, hK, hKmem⟩ ↦
    ⟨Module.Flat.lTensor_preserves_injective_linearMap
        Φ.picardToClassGroupHom.toIntLinearMap Φ.picardToClassGroupHom_injective,
      fun y ↦ TensorProduct.inductionOn y (fun q c ↦ by
        obtain ⟨p, hp⟩ := hKmem c
        exact ⟨(q / (K : ℚ)) ⊗ₜ[ℤ] p, by
          rw [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hp,
            ratTensor_tmul_nsmul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hK.ne')]⟩)
        fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩⟩
  tfae_have 4 → 1 := fun hbij ↦ by
    have hprime (ρ : Φ.Ray) :
        ∃ K : ℕ, 0 < K ∧ K • Φ.primeDivisor ρ ∈ Φ.divisorOfSupportFunction.range := by
      obtain ⟨x, hx⟩ := hbij.2 ((1 : ℚ) ⊗ₜ[ℤ] Φ.toToricClassGroup (Φ.primeDivisor ρ))
      obtain ⟨K, hK, p, rfl⟩ := ratTensor_exists_pos_nsmul_eq x
      have hdiff : (1 : ℚ) ⊗ₜ[ℤ] (Φ.picardToClassGroupHom p -
          K • Φ.toToricClassGroup (Φ.primeDivisor ρ)) = 0 := by
        have hx' := congrArg (fun z : ℚ ⊗[ℤ] Φ.ToricClassGroup ↦ (K : ℚ) • z) hx
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne'), AddMonoidHom.coe_toIntLinearMap,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hx'
        rw [TensorProduct.tmul_sub, hx', ratTensor_tmul_nsmul, one_mul, sub_self]
      obtain ⟨n, hn, hndiff⟩ := (ratTensor_one_tmul_eq_zero_iff _).mp hdiff
      obtain ⟨ψ, hψ⟩ := Φ.toToricPicardGroup_surjective (n • p)
      have heq_cl : Φ.toToricClassGroup ((n * K) • Φ.primeDivisor ρ) =
          Φ.toToricClassGroup (Φ.divisorOfSupportFunction ψ) := by
        rw [← Φ.picardToClassGroupHom_toToricPicardGroup, hψ, map_nsmul, map_nsmul, mul_nsmul']
        rw [nsmul_sub, sub_eq_zero] at hndiff; exact hndiff.symm
      obtain ⟨m₀, hm₀⟩ := (Φ.toToricClassGroup_eq_iff).mp heq_cl
      exact ⟨n * K, Nat.mul_pos hn hK, ψ + Φ.ofCharacter m₀, by
        rw [map_add, Φ.divisorOfSupportFunction_ofCharacter, hm₀, add_sub_cancel]⟩
    rw [Fan.isSimplicial_iff]; intro σ hσ
    rw [isSimplicialCone_iff_linearIndependent_primitiveGenerator Φ.lattice]
    refine ⟨Φ.isToricCone hσ, ?_⟩
    have hli_sub : LinearIndependent ℝ
        (fun ρ : {ρ : Φ.Ray // ρ.toCone ≤ ⟨σ, hσ⟩} ↦ i (Φ.rayGenerator ρ.1)) := by
      let _ := Fintype.ofFinite {ρ : Φ.Ray // ρ.toCone ≤ ⟨σ, hσ⟩}
      rw [Fintype.linearIndependent_iff]; intro c hc ρ₀
      obtain ⟨K, hK, ψ, hψ⟩ := hprime ρ₀.1
      obtain ⟨m, hm⟩ := ψ.exists_character σ hσ
      have h0 := congrArg (Φ.lattice.realCharacter m) hc; rw [map_sum, map_zero] at h0
      have hterm (ρ : {ρ : Φ.Ray // ρ.toCone ≤ ⟨σ, hσ⟩}) :
          Φ.lattice.realCharacter m (c ρ • i (Φ.rayGenerator ρ.1)) =
            if ρ = ρ₀ then -(K : ℝ) * c ρ₀ else 0 := by
        rw [map_smul, Φ.lattice.realCharacter_apply, smul_eq_mul]
        have hval := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter (σ := ⟨σ, hσ⟩) hm ρ.2
        have hneg : m (Φ.rayGenerator ρ.1) = -(K • Φ.primeDivisor ρ₀.1) ρ.1 := by
          rw [← hψ]; omega
        split_ifs with heq
        · subst heq
          have : m (Φ.rayGenerator ρ.1) = -(K : ℤ) := by simpa [Fan.primeDivisor_def] using hneg
          rw [this]; push_cast; ring
        · have hne : ρ₀.1 ≠ ρ.1 := fun h ↦ heq (Subtype.ext h.symm)
          have : m (Φ.rayGenerator ρ.1) = 0 := by simpa [Fan.primeDivisor_def, hne] using hneg
          rw [this, Int.cast_zero, mul_zero]
      simp_rw [hterm] at h0; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hK.ne'))
    have heq_fun : (fun r : ToricRay σ ↦ i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r)) =
        (fun ρ : {ρ : Φ.Ray // ρ.toCone ≤ ⟨σ, hσ⟩} ↦ i (Φ.rayGenerator ρ.1)) ∘
          (Φ.rayEquiv ⟨σ, hσ⟩).symm := funext fun r ↦ by
      simpa using congrArg i (Φ.primitiveGenerator_rayEquiv ⟨σ, hσ⟩ ((Φ.rayEquiv ⟨σ, hσ⟩).symm r))
    rw [heq_fun]; exact hli_sub.comp _ (Φ.rayEquiv ⟨σ, hσ⟩).symm.injective
  tfae_finish

/-- Canonical `ℚ`-linear isomorphism `Pic(X_Φ)_ℚ ≃ₗ[ℚ] Cl(X_Φ)_ℚ` on a simplicial fan `Φ`. -/
noncomputable def simplicialPicardRatEquivClassGroupRat {Φ : Fan i} (hsim : Φ.IsSimplicial) :
    PicardRat Φ ≃ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
  LinearEquiv.ofBijective (LinearMap.baseChange ℚ Φ.picardToClassGroupHom.toIntLinearMap)
    (((simplicial_picard_group Φ).out 1 4).mp hsim)

@[simp, grind =]
theorem simplicialPicardRatEquivClassGroupRat_tmul {Φ : Fan i} (hsim : Φ.IsSimplicial) (q : ℚ)
    (p : Φ.ToricPicardGroup) :
    simplicialPicardRatEquivClassGroupRat hsim (q ⊗ₜ[ℤ] p) =
      q ⊗ₜ[ℤ] Φ.picardToClassGroupHom p := by simp [simplicialPicardRatEquivClassGroupRat]

end SimplicialPicardGroup

/-! ### 3. Corollary 6.4: Explicit `ℚ`- and `ℤ`-Bases of `Pic` and `Cl` -/

section DivisorBases

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On a simplicial fan `Φ` with full-dimensional cone `σ₀`, `picardOffConeRatMap` is an
isomorphism `Pic(X_Φ)_ℚ ≃ₗ[ℚ] ({ρ ∉ σ₀(1)} → ℚ)`. -/
noncomputable def picardRatEquivOffCone {Φ : Fan i} (hsim : Φ.IsSimplicial) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    PicardRat Φ ≃ₗ[ℚ] ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℚ) :=
  LinearEquiv.ofBijective (picardOffConeRatMap Φ hσ₀ hspan) <|
    ((divisorial_simplicial_characterization Φ hσ₀ hspan).out 3 2).mp fun ρ _ ↦
      Φ.exists_pos_nsmul_mem_range_divisorOfSupportFunction
        (fun σ hσ ↦ ((Fan.isSimplicial_iff.mp hsim) σ hσ).isSimplicial) (Φ.primeDivisor ρ)

@[simp, grind =]
theorem picardRatEquivOffCone_apply {Φ : Fan i} (hsim : Φ.IsSimplicial) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) (x : PicardRat Φ) :
    picardRatEquivOffCone hsim hσ₀ hspan x = picardOffConeRatMap Φ hσ₀ hspan x := by
  simp [picardRatEquivOffCone]

/-- Explicit `ℚ`-basis of `Pic(X_Φ)_ℚ` indexed by `{ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}`. -/
noncomputable def picardRatBasis {Φ : Fan i} (hsim : Φ.IsSimplicial) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.Basis {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} ℚ (PicardRat Φ) :=
  let _ := Fintype.ofFinite {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}
  (Pi.basisFun ℚ {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}).map (picardRatEquivOffCone hsim hσ₀ hspan).symm

/-- Explicit `ℚ`-basis of `Cl(X_Φ)_ℚ` indexed by `{ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}` formed by
`1 ⊗ₜ [D_ρ]`. -/
noncomputable def classGroupRatBasis {Φ : Fan i} (hsim : Φ.IsSimplicial) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.Basis {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
  (picardRatBasis hsim hσ₀ hspan).map (simplicialPicardRatEquivClassGroupRat hsim)

@[simp, grind =]
theorem simplicialPicardRatEquivClassGroupRat_picardRatBasis {Φ : Fan i} (hsim : Φ.IsSimplicial)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    simplicialPicardRatEquivClassGroupRat hsim (picardRatBasis hsim hσ₀ hspan ρ) =
      (1 : ℚ) ⊗ₜ[ℤ] Φ.toToricClassGroup (Φ.primeDivisor ρ.1) := by
  classical
  obtain ⟨K, hK, ψ, hψ⟩ := Φ.exists_pos_nsmul_mem_range_divisorOfSupportFunction
    (fun σ hσ ↦ ((Fan.isSimplicial_iff.mp hsim) σ hσ).isSimplicial) (Φ.primeDivisor ρ.1)
  have hK0 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let D : picardConeZeroSubgroup Φ σ₀ :=
    ⟨K • Φ.primeDivisor ρ.1, (mem_picardConeZeroSubgroup_iff Φ σ₀ _).mpr ⟨⟨ψ, hψ⟩, fun ν hν ↦ by
      have hne : ρ.1 ≠ ν := fun h ↦ ρ.2 (h ▸ hν); simp [Fan.primeDivisor_def, hne]⟩⟩
  let p := picardSublatticeEquiv hσ₀ hspan D
  have hbas : picardRatBasis hsim hσ₀ hspan ρ = ((K : ℚ)⁻¹) ⊗ₜ[ℤ] p := by
    apply (picardRatEquivOffCone hsim hσ₀ hspan).injective; ext ν
    have hL : picardRatEquivOffCone hsim hσ₀ hspan (picardRatBasis hsim hσ₀ hspan ρ) =
        Pi.single ρ (1 : ℚ) := by simp [picardRatBasis]
    rw [hL, picardRatEquivOffCone_apply, picardOffConeRatMap_tmul, picardOffConeMap_apply,
      (picardSublatticeEquiv hσ₀ hspan).symm_apply_apply]
    by_cases heq : ν = ρ
    · subst heq; simp [D, Fan.primeDivisor_def, inv_mul_cancel₀ hK0]
    · have hne : ρ.1 ≠ ν.1 := fun h ↦ heq (Subtype.ext h.symm)
      simp [D, Fan.primeDivisor_def, hne, heq]
  have hp_cl : Φ.picardToClassGroupHom p = K • Φ.toToricClassGroup (Φ.primeDivisor ρ.1) := by
    have hval := DFunLike.congr_fun (exact_principalCartierRangeHom_cartierRangeToPicardHom Φ).2
      ⟨D.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).1⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at hval
    simpa [p, D, map_nsmul] using hval
  rw [hbas, simplicialPicardRatEquivClassGroupRat_tmul, hp_cl, ratTensor_tmul_nsmul,
    inv_mul_cancel₀ hK0]

@[simp, grind =]
theorem classGroupRatBasis_apply {Φ : Fan i} (hsim : Φ.IsSimplicial) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    classGroupRatBasis hsim hσ₀ hspan ρ =
      (1 : ℚ) ⊗ₜ[ℤ] Φ.toToricClassGroup (Φ.primeDivisor ρ.1) := by simp [classGroupRatBasis]

/-- **Corollary 6.4 (rank of `Pic_ℚ`)**: `dim_ℚ Pic(X_Φ)_ℚ = #{ρ ∉ σ₀(1)}`. -/
theorem finrank_picardRat_of_isSimplicial {Φ : Fan i} (hsim : Φ.IsSimplicial)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.finrank ℚ (PicardRat Φ) = Nat.card {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} :=
  Module.finrank_eq_nat_card_basis (picardRatBasis hsim hσ₀ hspan)

/-- **Corollary 6.4 (rank of `Cl_ℚ`)**: `dim_ℚ Cl(X_Φ)_ℚ = #{ρ ∉ σ₀(1)}`. -/
theorem finrank_classGroupRat_of_isSimplicial {Φ : Fan i} (hsim : Φ.IsSimplicial)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) = Nat.card {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} :=
  Module.finrank_eq_nat_card_basis (classGroupRatBasis hsim hσ₀ hspan)

/-- On a regular fan `Φ` with full-dimensional cone `σ₀`, `picardOffConeMap` is bijective. -/
theorem picardOffConeMap_bijective_of_isRegular {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Function.Bijective (picardOffConeMap Φ hσ₀ hspan) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  refine ⟨picardOffConeMap_injective Φ hσ₀ hspan, fun a ↦ ?_⟩
  let D : Φ.Ray →₀ ℤ := Finsupp.onFinset Finset.univ
    (fun ρ ↦ if hρ : ρ.toCone.1 ≤ σ₀ then 0 else a ⟨ρ, hρ⟩) (fun _ _ ↦ Finset.mem_univ _)
  let Dsub : picardConeZeroSubgroup Φ σ₀ :=
    ⟨D, (mem_picardConeZeroSubgroup_iff Φ σ₀ D).mpr
      ⟨let ⟨ψ, hψ⟩ := Φ.divisorOfSupportFunction_surjective hreg D; ⟨ψ, hψ⟩,
       fun ν hν ↦ by simp [D, hν]⟩⟩
  refine ⟨picardSublatticeEquiv hσ₀ hspan Dsub, ?_⟩; ext ν
  rw [picardOffConeMap_apply, (picardSublatticeEquiv hσ₀ hspan).symm_apply_apply]
  simp [Dsub, D, ν.2]

/-- Explicit `ℤ`-linear isomorphism `Pic(X_Φ) ≃ₗ[ℤ] ({ρ ∉ σ₀(1)} → ℤ)` on a regular fan. -/
noncomputable def picardEquivOffConeOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Φ.ToricPicardGroup ≃ₗ[ℤ] ({ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} → ℤ) :=
  LinearEquiv.ofBijective (picardOffConeMap Φ hσ₀ hspan)
    (picardOffConeMap_bijective_of_isRegular hreg hσ₀ hspan)

@[simp, grind =]
theorem picardEquivOffConeOfIsRegular_apply {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (p : Φ.ToricPicardGroup) :
    picardEquivOffConeOfIsRegular hreg hσ₀ hspan p = picardOffConeMap Φ hσ₀ hspan p := by
  simp [picardEquivOffConeOfIsRegular]

/-- Canonical `ℤ`-linear isomorphism `Pic(X_Φ) ≃ₗ[ℤ] Cl(X_Φ)` on a regular fan. -/
noncomputable def picardEquivClassGroupOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular) :
    Φ.ToricPicardGroup ≃ₗ[ℤ] Φ.ToricClassGroup :=
  LinearEquiv.ofBijective Φ.picardToClassGroupHom.toIntLinearMap
    ⟨Φ.picardToClassGroupHom_injective, Φ.picardToClassGroupHom_surjective hreg⟩

@[simp, grind =]
theorem picardEquivClassGroupOfIsRegular_apply {Φ : Fan i} (hreg : Φ.IsRegular)
    (p : Φ.ToricPicardGroup) :
    picardEquivClassGroupOfIsRegular hreg p = Φ.picardToClassGroupHom p := by rfl

/-- On a regular fan `Φ`, the Picard class `[D_ρ] ∈ Pic(X_Φ)` of a prime ray divisor `D_ρ`. -/
noncomputable def picardPrimeDivisorOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular) (ρ : Φ.Ray) :
    Φ.ToricPicardGroup :=
  (picardEquivClassGroupOfIsRegular hreg).symm (Φ.toToricClassGroup (Φ.primeDivisor ρ))

@[simp, grind =]
theorem picardToClassGroupHom_picardPrimeDivisorOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular)
    (ρ : Φ.Ray) :
    Φ.picardToClassGroupHom (picardPrimeDivisorOfIsRegular hreg ρ) =
      Φ.toToricClassGroup (Φ.primeDivisor ρ) :=
  (picardEquivClassGroupOfIsRegular hreg).apply_symm_apply _

/-- Explicit `ℤ`-basis of `Pic(X_Φ)` indexed by `{ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}` on a regular
fan `Φ` with full-dimensional cone `σ₀`. -/
noncomputable def picardBasisOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.Basis {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} ℤ Φ.ToricPicardGroup :=
  let _ := Fintype.ofFinite {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}
  (Pi.basisFun ℤ {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}).map
    (picardEquivOffConeOfIsRegular hreg hσ₀ hspan).symm

/-- Explicit `ℤ`-basis of `Cl(X_Φ)` indexed by `{ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}` formed by
`[D_ρ]` on a regular fan `Φ` with full-dimensional cone `σ₀`. -/
noncomputable def classGroupBasisOfIsRegular {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Module.Basis {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀} ℤ Φ.ToricClassGroup :=
  (picardBasisOfIsRegular hreg hσ₀ hspan).map (picardEquivClassGroupOfIsRegular hreg)

@[simp, grind =]
theorem picardBasisOfIsRegular_apply {Φ : Fan i} (hreg : Φ.IsRegular) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    picardBasisOfIsRegular hreg hσ₀ hspan ρ = picardPrimeDivisorOfIsRegular hreg ρ.1 := by
  classical
  apply (picardEquivOffConeOfIsRegular hreg hσ₀ hspan).injective
  have hL : picardEquivOffConeOfIsRegular hreg hσ₀ hspan
      (picardBasisOfIsRegular hreg hσ₀ hspan ρ) = Pi.single ρ (1 : ℤ) := by
    simp [picardBasisOfIsRegular]
  rw [hL]
  let D : picardConeZeroSubgroup Φ σ₀ :=
    ⟨Φ.primeDivisor ρ.1, (mem_picardConeZeroSubgroup_iff Φ σ₀ _).mpr
      ⟨let ⟨ψ, hψ⟩ := Φ.divisorOfSupportFunction_surjective hreg (Φ.primeDivisor ρ.1); ⟨ψ, hψ⟩,
       fun ν hν ↦ by
         have hne : ρ.1 ≠ ν := fun h ↦ ρ.2 (h ▸ hν); simp [Fan.primeDivisor_def, hne]⟩⟩
  have hp_eq : picardPrimeDivisorOfIsRegular hreg ρ.1 = picardSublatticeEquiv hσ₀ hspan D := by
    apply Φ.picardToClassGroupHom_injective
    rw [picardToClassGroupHom_picardPrimeDivisorOfIsRegular]
    have hval := DFunLike.congr_fun (exact_principalCartierRangeHom_cartierRangeToPicardHom Φ).2
      ⟨D.1, ((mem_picardConeZeroSubgroup_iff Φ σ₀ D.1).mp D.2).1⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at hval
    simpa [D] using hval.symm
  rw [hp_eq]; ext ν
  rw [picardEquivOffConeOfIsRegular_apply, picardOffConeMap_apply,
    (picardSublatticeEquiv hσ₀ hspan).symm_apply_apply]
  by_cases heq : ν = ρ
  · subst heq; simp [D, Fan.primeDivisor_def]
  · have hne : ρ.1 ≠ ν.1 := fun h ↦ heq (Subtype.ext h.symm)
    simp [D, Fan.primeDivisor_def, hne, heq]

@[simp, grind =]
theorem classGroupBasisOfIsRegular_apply {Φ : Fan i} (hreg : Φ.IsRegular) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}) :
    classGroupBasisOfIsRegular hreg hσ₀ hspan ρ = Φ.toToricClassGroup (Φ.primeDivisor ρ.1) := by
  simp [classGroupBasisOfIsRegular]

/-- **Corollary 6.4 (smooth/regular case)**: when `Φ` is regular and `σ₀ ∈ Φ.cones` is
full-dimensional, `Pic(X_Φ) ≃ Cl(X_Φ)` is free over `ℤ` with explicit `ℤ`-basis
`{[D_ρ]}_{ρ ∉ σ₀(1)}`. -/
theorem cDiv_basis_isRegular {Φ : Fan i} (hreg : Φ.IsRegular) {σ₀ : PointedCone ℝ V}
    (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤) :
    Function.Bijective Φ.picardToClassGroupHom ∧
      Module.Free ℤ Φ.ToricPicardGroup ∧
      Module.Free ℤ Φ.ToricClassGroup ∧
      (∀ ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀},
        picardBasisOfIsRegular hreg hσ₀ hspan ρ = picardPrimeDivisorOfIsRegular hreg ρ.1) ∧
      (∀ ρ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀},
        classGroupBasisOfIsRegular hreg hσ₀ hspan ρ = Φ.toToricClassGroup (Φ.primeDivisor ρ.1)) :=
  ⟨⟨Φ.picardToClassGroupHom_injective, Φ.picardToClassGroupHom_surjective hreg⟩,
   Module.Free.of_basis (picardBasisOfIsRegular hreg hσ₀ hspan),
   Module.Free.of_basis (classGroupBasisOfIsRegular hreg hσ₀ hspan),
   picardBasisOfIsRegular_apply hreg hσ₀ hspan,
   classGroupBasisOfIsRegular_apply hreg hσ₀ hspan⟩

end DivisorBases

/-! ### 4. Rational Ray-Relation Ampleness Criterion (§6.2) and Planar Examples -/

section RationalRayRelationAmpleness

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem character_eval_of_ratRelation {Φ : Fan i} [Fintype Φ.Ray] {σ : PointedCone ℝ V}
    {m : N →+ ℤ} {D : Φ.Ray →₀ ℤ}
    (hm : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ → m (Φ.rayGenerator ρ) = -D ρ)
    {ρ' : Φ.Ray} {b : Φ.Ray → ℚ}
    (hb_supp : ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ → b ρ = 0)
    (hb_rel : ∑ ρ : Φ.Ray, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) =
      (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ') :
    (m (Φ.rayGenerator ρ') : ℚ) = -∑ ρ : Φ.Ray, b ρ * (D ρ : ℚ) := by
  let mQ : (ℚ ⊗[ℤ] N) →ₗ[ℚ] ℚ :=
    LinearMap.liftBaseChange ℚ ((Algebra.ofId ℤ ℚ).toLinearMap.comp m.toIntLinearMap)
  have hmQ (n : N) : mQ ((1 : ℚ) ⊗ₜ[ℤ] n) = (m n : ℚ) := by simp [mQ]
  have heval := congrArg mQ hb_rel
  rw [map_sum, hmQ] at heval; rw [← heval, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, hmQ, smul_eq_mul]
  by_cases hρ : ρ.toCone.1 ≤ σ
  · rw [hm ρ hρ, Int.cast_neg, mul_neg]
  · rw [hb_supp ρ hρ, zero_mul, zero_mul, neg_zero]

/-- **Section 6.2 Rational Ray-Relation Ampleness Criterion**: on a complete fan `Φ`, given a
Cartier divisor `D` and for each maximal cone `σ` and outside ray `ρ' ∉ σ(1)` any rational
relation `u_{ρ'} = ∑_{ρ ∈ σ(1)} b_{σ, ρ', ρ} u_ρ` in `ℚ ⊗[ℤ] N`, `D` is ample iff
`∑_ρ b_{σ, ρ', ρ} D(ρ) < D(ρ')` for all maximal `σ` and `ρ' ∉ σ(1)`. -/
theorem isAmpleCartierDivisor_iff_forall_ratRelation {Φ : Fan i}
    (hΦ : Φ.IsComplete) [Fintype Φ.Ray] {D : Φ.Ray →₀ ℤ} (hD : D ∈ Φ.divisorOfSupportFunction.range)
    (b : PointedCone ℝ V → Φ.Ray → Φ.Ray → ℚ)
    (hb_supp : ∀ σ, Maximal (· ∈ Φ.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → b σ ρ' ρ = 0)
    (hb_rel : ∀ σ, Maximal (· ∈ Φ.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : Φ.Ray, b σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ') :
    IsAmpleCartierDivisor Φ D ↔
      ∀ (σ : PointedCone ℝ V), Maximal (· ∈ Φ.cones) σ →
        ∀ ρ' : Φ.Ray, ¬ ρ'.toCone.1 ≤ σ →
          ∑ ρ : Φ.Ray, b σ ρ' ρ * (D ρ : ℚ) < (D ρ' : ℚ) := by
  rw [isAmpleCartierDivisor_iff_forall_maximal_of_isComplete hΦ hD]
  obtain ⟨ψ, rfl⟩ := hD
  refine ⟨fun h σ hσ ρ' hρ' ↦ ?_, fun h σ hσ m hm ρ' hρ' ↦ ?_⟩
  · let hspan := isComplete_span_eq_top_of_maximal hΦ hσ
    let m := coneCharacterHom Φ hσ.prop hspan ψ
    have hm (ρ : Φ.Ray) (hρ : ρ.toCone.1 ≤ σ) := coneCharacterHom_rayGenerator Φ hσ.prop hspan ψ hρ
    have hlt : (-(Φ.divisorOfSupportFunction ψ ρ') : ℚ) < (m (Φ.rayGenerator ρ') : ℚ) := by
      exact_mod_cast h σ hσ m hm ρ' hρ'
    rw [character_eval_of_ratRelation hm (hb_supp σ hσ ρ' hρ') (hb_rel σ hσ ρ' hρ')] at hlt
    linarith
  · have hlt := h σ hσ ρ' hρ'
    have heq := character_eval_of_ratRelation hm (hb_supp σ hσ ρ' hρ') (hb_rel σ hσ ρ' hρ')
    exact_mod_cast (by linarith :
      (-(Φ.divisorOfSupportFunction ψ ρ') : ℚ) < (m (Φ.rayGenerator ρ') : ℚ))

/-- Expressing any maximal-cone real wall functional `wallFunctionalReal Φ hσ hspan_σ ρ'` in terms
of the reference cone `σ₀`'s wall functionals via a rational ray relation. -/
theorem wallFunctionalReal_eq_sub_sum_of_ratRelation {Φ : Fan i}
    {σ₀ σ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) [Fintype Φ.Ray]
    (hspan₀ : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (hσ : σ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ : Set V) = ⊤)
    {ρ' : Φ.Ray} {b : Φ.Ray → ℚ}
    (hb_supp : ∀ ρ : Φ.Ray, ¬ ρ.toCone.1 ≤ σ → b ρ = 0)
    (hb_rel : ∑ ρ : Φ.Ray, b ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) =
      (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ')
    (x : PicardReal Φ) :
    wallFunctionalReal Φ hσ hspan ρ' x =
      wallFunctionalReal Φ hσ₀ hspan₀ ρ' x -
        ∑ ρ : Φ.Ray, (b ρ : ℝ) * wallFunctionalReal Φ hσ₀ hspan₀ ρ x := by
  let rhs : PicardReal Φ →ₗ[ℝ] ℝ :=
    wallFunctionalReal Φ hσ₀ hspan₀ ρ' -
      ∑ ρ : Φ.Ray, (b ρ : ℝ) • wallFunctionalReal Φ hσ₀ hspan₀ ρ
  have hrhs_apply (y : PicardReal Φ) :
      rhs y = wallFunctionalReal Φ hσ₀ hspan₀ ρ' y -
        ∑ ρ : Φ.Ray, (b ρ : ℝ) * wallFunctionalReal Φ hσ₀ hspan₀ ρ y := by simp [rhs]
  rw [← hrhs_apply]
  have hcomp : (wallFunctionalReal Φ hσ hspan ρ').restrictScalars ℤ = rhs.restrictScalars ℤ := by
    refine TensorProduct.ext' fun r p ↦ ?_
    obtain ⟨ψ, rfl⟩ := Φ.toToricPicardGroup_surjective p
    let ψ' := ψ + Φ.ofCharacter (coneCharacterHom Φ hσ₀ hspan₀ ψ)
    have hψ'_eq : Φ.toToricPicardGroup ψ' = Φ.toToricPicardGroup ψ := by simp [ψ']
    have hD_wall (ν : Φ.Ray) :
        Φ.divisorOfSupportFunction ψ' ν =
          wallFunctionalInt Φ hσ₀ hspan₀ ν (Φ.toToricPicardGroup ψ) := by
      simp [ψ', map_add, Φ.divisorOfSupportFunction_ofCharacter, add_comm]
    have hR : (coneCharacterHom Φ hσ hspan ψ' (Φ.rayGenerator ρ') : ℝ) =
        -∑ ρ : Φ.Ray, (b ρ : ℝ) * (Φ.divisorOfSupportFunction ψ' ρ : ℝ) := by
      simpa using congrArg (Rat.cast (K := ℝ)) <| character_eval_of_ratRelation
        (fun ρ hρ ↦ coneCharacterHom_rayGenerator Φ hσ hspan ψ' hρ) hb_supp hb_rel
    have hrt : r ⊗ₜ[ℤ] Φ.toToricPicardGroup ψ = r • ((1 : ℝ) ⊗ₜ[ℤ] Φ.toToricPicardGroup ψ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change wallFunctionalReal Φ hσ hspan ρ' (r ⊗ₜ[ℤ] Φ.toToricPicardGroup ψ) =
      rhs (r ⊗ₜ[ℤ] Φ.toToricPicardGroup ψ)
    rw [hrhs_apply, hrt]; simp only [map_smul, wallFunctionalReal_tmul_one, smul_eq_mul]
    rw [← hψ'_eq, wallFunctionalInt_toToricPicardGroup, Int.cast_add, hR]
    simp_rw [hD_wall, hψ'_eq]
    have hsum : r * ∑ ρ : Φ.Ray, (b ρ : ℝ) *
          (wallFunctionalInt Φ hσ₀ hspan₀ ρ (Φ.toToricPicardGroup ψ) : ℝ) =
        ∑ ρ : Φ.Ray, (b ρ : ℝ) *
          (r * (wallFunctionalInt Φ hσ₀ hspan₀ ρ (Φ.toToricPicardGroup ψ) : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  exact DFunLike.congr_fun hcomp x

/-- **Section 6.2 `ℝ`-Ample Specialization (`L_red`)**: on a projective toric fan `Φ` with
full-dimensional cone `σ₀`, a real Picard class `x : PicardReal Φ` represented by `a : Φ.Ray → ℝ`
vanishing on `σ₀(1)` lies in `ampleCone Φ` iff `∑_ρ b_{σ, ρ', ρ} a_ρ < a_{ρ'}` for all maximal
cones `σ` and rays `ρ' ∉ σ(1)`. -/
theorem mem_ampleCone_iff_forall_ratRelation {Φ : Fan i}
    (hproj : IsProjectiveToricFan Φ) [Fintype Φ.Ray] {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones)
    (hspan₀ : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (b : PointedCone ℝ V → Φ.Ray → Φ.Ray → ℚ)
    (hb_supp : ∀ σ, Maximal (· ∈ Φ.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → b σ ρ' ρ = 0)
    (hb_rel : ∀ σ, Maximal (· ∈ Φ.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : Φ.Ray, b σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] Φ.rayGenerator ρ')
    (x : PicardReal Φ) (a : Φ.Ray → ℝ)
    (ha_zero : ∀ ρ : Φ.Ray, ρ.toCone.1 ≤ σ₀ → a ρ = 0)
    (ha_rep : ∀ (ρ : Φ.Ray) (hρ : ¬ ρ.toCone.1 ≤ σ₀),
      picardOffConeRealMap Φ hσ₀ hspan₀ x ⟨ρ, hρ⟩ = a ρ) :
    x ∈ ampleCone Φ ↔
      ∀ (σ : PointedCone ℝ V), Maximal (· ∈ Φ.cones) σ →
        ∀ ρ' : Φ.Ray, ¬ ρ'.toCone.1 ≤ σ →
          ∑ ρ : Φ.Ray, (b σ ρ' ρ : ℝ) * a ρ < a ρ' := by
  have ha_eq (ρ : Φ.Ray) : wallFunctionalReal Φ hσ₀ hspan₀ ρ x = a ρ := by
    by_cases hρ : ρ.toCone.1 ≤ σ₀
    · rw [wallFunctionalReal_eq_zero_of_le Φ hσ₀ hspan₀ hρ, LinearMap.zero_apply, ha_zero ρ hρ]
    · rw [← picardOffConeRealMap_apply_eq_wallFunctionalReal Φ hσ₀ hspan₀ x ⟨ρ, hρ⟩, ha_rep ρ hρ]
  rw [mem_ampleCone_iff_forall_wallFunctionalReal hproj]
  refine forall_congr' fun σ ↦ forall_congr' fun hσ ↦ forall_congr' fun ρ' ↦
    forall_congr' fun hρ' ↦ ?_
  rw [wallFunctionalReal_eq_sub_sum_of_ratRelation hσ₀ hspan₀ hσ.prop
    (isComplete_span_eq_top_of_maximal hproj.isComplete hσ)
    (hb_supp σ hσ ρ' hρ') (hb_rel σ hσ ρ' hρ') x]
  simp_rw [ha_eq]; exact sub_pos

/-! #### Planar Cyclic Fan Helpers and Instantiations on `ℙ¹ × ℙ¹` and `F₁` -/

private theorem cyclicNext_cyclicNext_ne_self {c : ℕ} (hc : 3 ≤ c) (j : Fin c) :
    cyclicNext (cyclicNext j) ≠ j := fun heq ↦ by
  have hval := congrArg Fin.val heq; simp only [cyclicNext_val] at hval
  have hmod (n : ℕ) (hn : n < c) : (n + 1) % c = if n + 1 < c then n + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show n + 1 = c by omega, Nat.mod_self]
  rw [hmod j.1 j.2] at hval
  split_ifs at hval with hlt
  · rw [hmod (j.1 + 1) hlt] at hval; split_ifs at hval <;> omega
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega

private theorem planarCyclicMaxCone_eq_of_le {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {k j : Fin c}
    (hle : planarCyclicMaxCone r k ≤ planarCyclicMaxCone r j) : k = j := by
  by_contra hkj; have hc3 : 3 ≤ c := (isCyclicPlanarFanRays_iff.mp h).1
  have h1 : intCastVec (r k) ∈ planarCyclicMaxCone r j :=
    hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have h2 : intCastVec (r (cyclicNext k)) ∈ planarCyclicMaxCone r j :=
    hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have hk_eq : k = cyclicNext j := by by_contra hkn; exact h.notMem_cone_of_ne hkj hkn h1
  exact h.notMem_cone_of_ne (hk_eq ▸ cyclicNext_cyclicNext_ne_self hc3 j)
    (hk_eq ▸ cyclicNext_ne_self (by omega) k) h2

private theorem planarCyclicFan_maximal_cones_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    Maximal (· ∈ (planarCyclicFan h).cones) σ ↔ ∃ k : Fin c, σ = planarCyclicMaxCone r k := by
  have hc3 : 3 ≤ c := (isCyclicPlanarFanRays_iff.mp h).1
  refine ⟨fun hσ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨planarCyclicMaxCone_mem_planarCyclicFan h k,
    fun τ hτ hle ↦ ?_⟩⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases h).mp hσ.prop with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hne : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ≠ planarCyclicMaxCone r ⟨0, by omega⟩ :=
        fun heq ↦ by
          have hm : intCastVec (r ⟨0, by omega⟩) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
            heq ▸ (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
          exact (h.isPrimitive ⟨0, by omega⟩).ne_zero <|
            (isIntegralLattice_intCastVec 2).injective (by simpa using hm)
      exact (hne (hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan h ⟨0, by omega⟩)
        bot_le).symm).elim
    · exact ⟨k, (hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan h k)
        (by rw [planarCyclicMaxCone_def]; exact Submodule.span_mono (by simp))).symm⟩
    · exact ⟨k, rfl⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases h).mp hτ with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hm : intCastVec (r k) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
        hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
      exact ((h.isPrimitive k).ne_zero <|
        (isIntegralLattice_intCastVec 2).injective (by simpa using hm)).elim
    · exfalso
      have h1 : intCastVec (r k) ∈ PointedCone.hull ℝ {intCastVec (r j)} :=
        hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
      have h2 : intCastVec (r (cyclicNext k)) ∈ PointedCone.hull ℝ {intCastVec (r j)} :=
        hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
      obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp h1
      obtain ⟨b, hb⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp h2
      have hdet0 : finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) = 0 := by
        rw [← ha, ← hb, finTwoDet_apply]
        change (a : ℝ) * intCastVec (r j) 0 * ((b : ℝ) * intCastVec (r j) 1) -
          (a : ℝ) * intCastVec (r j) 1 * ((b : ℝ) * intCastVec (r j) 0) = 0; ring
      have hpos : (0 : ℝ) < ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℝ) := by
        exact_mod_cast h.det_pos k
      have hcast : ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℝ) =
          finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
        simp [finTwoDet_apply, intCastVec_def]
      linarith
    · rw [planarCyclicMaxCone_eq_of_le h hle]

private theorem planarCyclicFan_ray_le_maxCone_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (j k : Fin c) :
    (planarCyclicFanRayEquiv h j).toCone.1 ≤ planarCyclicMaxCone r k ↔
      j = k ∨ j = cyclicNext k :=
  ⟨fun hle ↦ by
    by_contra hne; push Not at hne
    exact h.notMem_cone_of_ne hne.1 hne.2 <| hle <| by
      rw [toCone_planarCyclicFanRayEquiv]; exact PointedCone.subset_hull (Set.mem_singleton _),
   fun hjk ↦ by
    rcases hjk with rfl | rfl <;>
      · rw [toCone_planarCyclicFanRayEquiv, planarCyclicMaxCone_def]
        exact Submodule.span_mono (by simp)⟩

private theorem planarCyclicFan_ratRelation {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (k j : Fin c) :
    (((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
        ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) •
        ((1 : ℚ) ⊗ₜ[ℤ] (planarCyclicFan h).rayGenerator (planarCyclicFanRayEquiv h k)) +
      (((finTwoDet (r k) (r j) : ℤ) : ℚ) /
        ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) •
        ((1 : ℚ) ⊗ₜ[ℤ]
          (planarCyclicFan h).rayGenerator (planarCyclicFanRayEquiv h (cyclicNext k))) =
      (1 : ℚ) ⊗ₜ[ℤ] (planarCyclicFan h).rayGenerator (planarCyclicFanRayEquiv h j) := by
  have hd0 : (((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) ≠ 0 := by
    exact_mod_cast (h.det_pos k).ne'
  rw [rayGenerator_planarCyclicFanRayEquiv, rayGenerator_planarCyclicFanRayEquiv,
    rayGenerator_planarCyclicFanRayEquiv]
  have hztmul (z : ℤ) (v : Fin 2 → ℤ) :
      ((z : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] v)) = (1 : ℚ) ⊗ₜ[ℤ] (z • v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      zsmul_eq_mul, mul_one]
  have h1 : ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] r j) =
      ((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] r k) +
        ((finTwoDet (r k) (r j) : ℤ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] r (cyclicNext k)) := by
    rw [hztmul, hztmul, hztmul, ← TensorProduct.tmul_add, finTwoDet_smul_eq]
  have hdiv := congrArg
    (fun z : ℚ ⊗[ℤ] (Fin 2 → ℤ) ↦ (((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ))⁻¹ • z) h1
  rw [inv_smul_smul₀ hd0, smul_add, smul_smul, smul_smul] at hdiv
  simpa [div_eq_inv_mul] using hdiv.symm

private noncomputable def planarCyclicFanRatCoeff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) :
    PointedCone ℝ (Fin 2 → ℝ) → (planarCyclicFan h).Ray → (planarCyclicFan h).Ray → ℚ := by
  classical
  exact fun σ ρ' ρ ↦
    if hσ : ∃ k : Fin c, σ = planarCyclicMaxCone r k then
      let k := hσ.choose; let j := (planarCyclicFanRayEquiv h).symm ρ'
      let i := (planarCyclicFanRayEquiv h).symm ρ
      let d : ℚ := ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)
      if i = k then ((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) / d
      else if i = cyclicNext k then ((finTwoDet (r k) (r j) : ℤ) : ℚ) / d else 0
    else 0

private theorem planarCyclicFanRatCoeff_apply_maxCone {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (k j i : Fin c) :
    planarCyclicFanRatCoeff h (planarCyclicMaxCone r k) (planarCyclicFanRayEquiv h j)
        (planarCyclicFanRayEquiv h i) =
      if i = k then
        ((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)
      else if i = cyclicNext k then
        ((finTwoDet (r k) (r j) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) else 0 := by
  classical
  have hex : ∃ k' : Fin c, planarCyclicMaxCone r k = planarCyclicMaxCone r k' := ⟨k, rfl⟩
  have hkeq : hex.choose = k := planarCyclicMaxCone_eq_of_le h hex.choose_spec.symm.le
  simp [planarCyclicFanRatCoeff, hex, hkeq]

private theorem planarCyclicFanRatCoeff_supp {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) :
    ∀ σ, Maximal (· ∈ (planarCyclicFan h).cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → planarCyclicFanRatCoeff h σ ρ' ρ = 0 := by
  intro σ hσ ρ' _ ρ hρ; obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff h).mp hσ
  rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ',
    ← (planarCyclicFanRayEquiv h).apply_symm_apply ρ, planarCyclicFanRatCoeff_apply_maxCone]
  have h1 : (planarCyclicFanRayEquiv h).symm ρ ≠ k := fun he ↦ hρ <| by
    rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ, he]
    exact (planarCyclicFan_ray_le_maxCone_iff h _ _).mpr (Or.inl rfl)
  have h2 : (planarCyclicFanRayEquiv h).symm ρ ≠ cyclicNext k := fun he ↦ hρ <| by
    rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ, he]
    exact (planarCyclicFan_ray_le_maxCone_iff h _ _).mpr (Or.inr rfl)
  simp [h1, h2]

private theorem planarCyclicFanRatCoeff_sum {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) [Fintype (planarCyclicFan h).Ray] {M : Type*} [AddCommMonoid M]
    [Module ℚ M] (k j : Fin c) (f : (planarCyclicFan h).Ray → M) :
    ∑ ρ : (planarCyclicFan h).Ray,
        planarCyclicFanRatCoeff h (planarCyclicMaxCone r k) (planarCyclicFanRayEquiv h j) ρ •
          f ρ =
      (((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) • f (planarCyclicFanRayEquiv h k) +
        (((finTwoDet (r k) (r j) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) •
          f (planarCyclicFanRayEquiv h (cyclicNext k)) := by
  have hc3 : 3 ≤ c := (isCyclicPlanarFanRays_iff.mp h).1
  have hne : cyclicNext k ≠ k := cyclicNext_ne_self (by omega) k
  rw [← (planarCyclicFanRayEquiv h).sum_comp,
    ← Finset.sum_subset (Finset.subset_univ ({k, cyclicNext k} : Finset (Fin c)))]
  · rw [Finset.sum_pair hne.symm]
    simp only [planarCyclicFanRatCoeff_apply_maxCone, ↓reduceIte, hne]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [planarCyclicFanRatCoeff_apply_maxCone]; simp [hi.1, hi.2]

private theorem planarCyclicFanRatCoeff_rel {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) [Fintype (planarCyclicFan h).Ray] :
    ∀ σ, Maximal (· ∈ (planarCyclicFan h).cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : (planarCyclicFan h).Ray,
        planarCyclicFanRatCoeff h σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] (planarCyclicFan h).rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] (planarCyclicFan h).rayGenerator ρ' := by
  intro σ hσ ρ' _; obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff h).mp hσ
  rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ', planarCyclicFanRatCoeff_sum]
  exact planarCyclicFan_ratRelation h k ((planarCyclicFanRayEquiv h).symm ρ')

private theorem planarCyclicFan_isProjective_of_divisor {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    (D : (planarCyclicFan h).Ray →₀ ℤ)
    (hamp : ∀ (k j : Fin c), j ≠ k → j ≠ cyclicNext k →
      (((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) *
          (D (planarCyclicFanRayEquiv h k) : ℚ) +
        (((finTwoDet (r k) (r j) : ℤ) : ℚ) /
          ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ)) *
          (D (planarCyclicFanRayEquiv h (cyclicNext k)) : ℚ) <
        (D (planarCyclicFanRayEquiv h j) : ℚ)) :
    IsProjectiveToricFan (planarCyclicFan h) := by
  let _ : Fintype (planarCyclicFan h).Ray := Fintype.ofEquiv (Fin c) (planarCyclicFanRayEquiv h)
  obtain ⟨ψ, hψ⟩ := (planarCyclicFan h).divisorOfSupportFunction_surjective hreg D
  rw [isProjectiveToricFan_iff]
  refine ⟨isComplete_planarCyclicFan h, (planarCyclicFan h).toToricPicardGroup ψ, ?_⟩
  rw [isAmplePicardClass_toToricPicardGroup, ← isAmpleCartierDivisor_divisorOfSupportFunction, hψ,
    isAmpleCartierDivisor_iff_forall_ratRelation (isComplete_planarCyclicFan h) ⟨ψ, hψ⟩
      (planarCyclicFanRatCoeff h) (planarCyclicFanRatCoeff_supp h) (planarCyclicFanRatCoeff_rel h)]
  intro σ hσ ρ' hρ'; obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff h).mp hσ
  have hj : ¬ (planarCyclicFanRayEquiv h ((planarCyclicFanRayEquiv h).symm ρ')).toCone.1 ≤
      planarCyclicMaxCone r k := by simpa using hρ'
  rw [planarCyclicFan_ray_le_maxCone_iff] at hj; push Not at hj
  have hsum := planarCyclicFanRatCoeff_sum h k ((planarCyclicFanRayEquiv h).symm ρ')
    (fun ρ ↦ (D ρ : ℚ))
  simp only [smul_eq_mul] at hsum
  rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ', hsum]
  exact hamp k ((planarCyclicFanRayEquiv h).symm ρ') hj.1 hj.2

private theorem planarCyclicFan_mem_ampleCone_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (hreg : (planarCyclicFan h).IsRegular)
    (hproj : IsProjectiveToricFan (planarCyclicFan h))
    (k₀ : Fin c) (a : Fin c → ℝ) (ha0 : a k₀ = 0) (ha1 : a (cyclicNext k₀) = 0) :
    (∑ j : Fin c, a j • picardToReal (planarCyclicFan h)
        (picardPrimeDivisorOfIsRegular hreg (planarCyclicFanRayEquiv h j))) ∈
        ampleCone (planarCyclicFan h) ↔
      ∀ (k j : Fin c), j ≠ k → j ≠ cyclicNext k →
        ((((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
            ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) : ℚ) : ℝ) * a k +
          ((((finTwoDet (r k) (r j) : ℤ) : ℚ) /
            ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) : ℚ) : ℝ) * a (cyclicNext k) <
          a j := by
  classical
  let _ : Fintype (planarCyclicFan h).Ray := Fintype.ofEquiv (Fin c) (planarCyclicFanRayEquiv h)
  let σ₀ := planarCyclicMaxCone r k₀
  have hσ₀ : σ₀ ∈ (planarCyclicFan h).cones := planarCyclicMaxCone_mem_planarCyclicFan h k₀
  have hspan₀ : Submodule.span ℝ (σ₀ : Set (Fin 2 → ℝ)) = ⊤ :=
    isComplete_span_eq_top_of_maximal (isComplete_planarCyclicFan h)
      ((planarCyclicFan_maximal_cones_iff h).mpr ⟨k₀, rfl⟩)
  let aRay : (planarCyclicFan h).Ray → ℝ := fun ρ ↦ a ((planarCyclicFanRayEquiv h).symm ρ)
  have ha_zero : ∀ ρ : (planarCyclicFan h).Ray, ρ.toCone.1 ≤ σ₀ → aRay ρ = 0 := fun ρ hρ ↦ by
    have hρ' : (planarCyclicFanRayEquiv h ((planarCyclicFanRayEquiv h).symm ρ)).toCone.1 ≤ σ₀ := by
      simpa using hρ
    rcases (planarCyclicFan_ray_le_maxCone_iff h _ k₀).mp hρ' with h1 | h2
    · simp [aRay, h1, ha0]
    · simp [aRay, h2, ha1]
  have ha_rep : ∀ (ρ : (planarCyclicFan h).Ray) (hρ : ¬ ρ.toCone.1 ≤ σ₀),
      picardOffConeRealMap (planarCyclicFan h) hσ₀ hspan₀
        (∑ j : Fin c, a j • picardToReal (planarCyclicFan h)
          (picardPrimeDivisorOfIsRegular hreg (planarCyclicFanRayEquiv h j))) ⟨ρ, hρ⟩ =
        aRay ρ := by
    intro ρ hρ
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      picardToReal_apply, picardOffConeRealMap_tmul, one_mul]
    have hterm (j : Fin c) :
        a j * (picardOffConeMap (planarCyclicFan h) hσ₀ hspan₀
            (picardPrimeDivisorOfIsRegular hreg (planarCyclicFanRayEquiv h j)) ⟨ρ, hρ⟩ : ℝ) =
          if j = (planarCyclicFanRayEquiv h).symm ρ then a j else 0 := by
      by_cases hj : (planarCyclicFanRayEquiv h j).toCone.1 ≤ σ₀
      · rcases (planarCyclicFan_ray_le_maxCone_iff h j k₀).mp hj with h1 | h2
        · simp [h1, ha0]
        · simp [h2, ha1]
      · have hmap : picardOffConeMap (planarCyclicFan h) hσ₀ hspan₀
            (picardPrimeDivisorOfIsRegular hreg (planarCyclicFanRayEquiv h j)) =
            Pi.single ⟨planarCyclicFanRayEquiv h j, hj⟩ (1 : ℤ) := by
          rw [← picardBasisOfIsRegular_apply hreg hσ₀ hspan₀ ⟨planarCyclicFanRayEquiv h j, hj⟩,
            ← picardEquivOffConeOfIsRegular_apply hreg hσ₀ hspan₀]; simp [picardBasisOfIsRegular]
        rw [hmap]
        by_cases hje : j = (planarCyclicFanRayEquiv h).symm ρ
        · subst hje
          have heq : (⟨ρ, hρ⟩ : {ν : (planarCyclicFan h).Ray // ¬ ν.toCone.1 ≤ σ₀}) =
              ⟨planarCyclicFanRayEquiv h ((planarCyclicFanRayEquiv h).symm ρ), hj⟩ := by ext; simp
          simp [heq]
        · have hne : (⟨ρ, hρ⟩ : {ν : (planarCyclicFan h).Ray // ¬ ν.toCone.1 ≤ σ₀}) ≠
              ⟨planarCyclicFanRayEquiv h j, hj⟩ := fun h' ↦
            hje (by rw [show ρ = planarCyclicFanRayEquiv h j from congrArg Subtype.val h']; simp)
          simp [hne, hje]
    simp_rw [hterm]; simp [aRay]
  rw [mem_ampleCone_iff_forall_ratRelation hproj hσ₀ hspan₀
    (planarCyclicFanRatCoeff h) (planarCyclicFanRatCoeff_supp h) (planarCyclicFanRatCoeff_rel h)
    _ aRay ha_zero ha_rep]
  have hsum (k j : Fin c) :
      ∑ ρ : (planarCyclicFan h).Ray,
          (planarCyclicFanRatCoeff h (planarCyclicMaxCone r k)
            (planarCyclicFanRayEquiv h j) ρ : ℝ) * aRay ρ =
        ((((finTwoDet (r j) (r (cyclicNext k)) : ℤ) : ℚ) /
            ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) : ℚ) : ℝ) * a k +
          ((((finTwoDet (r k) (r j) : ℤ) : ℚ) /
            ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℚ) : ℚ) : ℝ) * a (cyclicNext k) := by
    simpa [Rat.smul_def, aRay] using
      planarCyclicFanRatCoeff_sum h k j aRay
  refine ⟨fun H k j hjk hjn ↦ ?_, fun H σ hσ ρ' hρ' ↦ ?_⟩
  · have hρ' : ¬ (planarCyclicFanRayEquiv h j).toCone.1 ≤ planarCyclicMaxCone r k := by
      rw [planarCyclicFan_ray_le_maxCone_iff]; push Not; exact ⟨hjk, hjn⟩
    have hH := H (planarCyclicMaxCone r k) ((planarCyclicFan_maximal_cones_iff h).mpr ⟨k, rfl⟩)
      (planarCyclicFanRayEquiv h j) hρ'
    rw [hsum] at hH; simpa [aRay] using hH
  · obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff h).mp hσ
    have hj : ¬ (planarCyclicFanRayEquiv h ((planarCyclicFanRayEquiv h).symm ρ')).toCone.1 ≤
        planarCyclicMaxCone r k := by simpa using hρ'
    rw [planarCyclicFan_ray_le_maxCone_iff] at hj; push Not at hj
    have hkj := H k ((planarCyclicFanRayEquiv h).symm ρ') hj.1 hj.2
    rw [← (planarCyclicFanRayEquiv h).apply_symm_apply ρ', hsum]; simpa [aRay] using hkj

private theorem cyclicNext_fin4_zero : cyclicNext (0 : Fin 4) = 1 :=
  Fin.ext (by simp [cyclicNext_val])
private theorem cyclicNext_fin4_one : cyclicNext (1 : Fin 4) = 2 :=
  Fin.ext (by simp [cyclicNext_val])
private theorem cyclicNext_fin4_two : cyclicNext (2 : Fin 4) = 3 :=
  Fin.ext (by simp [cyclicNext_val])
private theorem cyclicNext_fin4_three : cyclicNext (3 : Fin 4) = 0 :=
  Fin.ext (by simp [cyclicNext_val])

/-- The smooth complete fan of `ℙ¹ × ℙ¹` is projective (`D₀ + D₁` is ample). -/
theorem isProjectiveToricFan_p1ProdP1 :
    IsProjectiveToricFan (planarCyclicFan isCyclicPlanarFanRays_p1ProdP1) := by
  let h := isCyclicPlanarFanRays_p1ProdP1
  let e := planarCyclicFanRayEquiv h
  let D := (planarCyclicFan h).primeDivisor (e 0) + (planarCyclicFan h).primeDivisor (e 1)
  refine planarCyclicFan_isProjective_of_divisor h isRegular_planarCyclicFan_p1ProdP1 D ?_
  have hD (i : Fin 4) : D (e i) = (if 0 = i then 1 else 0) + (if 1 = i then 1 else 0) := by
    simp only [D, Finsupp.add_apply, Fan.primeDivisor_def, Finsupp.single_apply, e.injective.eq_iff]
  intro k j hjk hjn; simp_rw [show planarCyclicFanRayEquiv h = e from rfl, hD]
  fin_cases k <;> fin_cases j <;>
    simp_all [cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
      cyclicNext_fin4_three, finTwoDet_apply]

/-- **Ample cone of `ℙ¹ × ℙ¹`** (§6.2): in the cyclic ray ordering `r₀ = (1, 0)`, `r₁ = (0, 1)`,
`r₂ = (-1, 0)`, `r₃ = (0, -1)` of `p1ProdP1Rays` (where `D₀, D₁` correspond to `𝒪(1, 0), 𝒪(0, 1)`
off `Cone((-1, 0), (0, -1))`), `a₀ • [D₀] + a₁ • [D₁] ∈ ampleCone` iff `0 < a₀ ∧ 0 < a₁`. -/
theorem mem_ampleCone_p1ProdP1_iff (a₀ a₁ : ℝ) :
    let h := isCyclicPlanarFanRays_p1ProdP1
    let Φ := planarCyclicFan h
    let hreg := isRegular_planarCyclicFan_p1ProdP1
    let e := planarCyclicFanRayEquiv h
    a₀ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 0)) +
        a₁ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 1)) ∈ ampleCone Φ ↔
      0 < a₀ ∧ 0 < a₁ := by
  intro h Φ hreg e; let a : Fin 4 → ℝ := ![a₀, a₁, 0, 0]
  have hsum : (∑ j : Fin 4, a j • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e j))) =
      a₀ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 0)) +
        a₁ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 1)) := by
    simp [Fin.sum_univ_four, a]
  rw [← hsum, planarCyclicFan_mem_ampleCone_iff h hreg isProjectiveToricFan_p1ProdP1 2 a rfl
    (by simp [cyclicNext_fin4_two, a])]
  refine ⟨fun H ↦ ?_, fun ⟨h0, h1⟩ k j hjk hjn ↦ ?_⟩
  · have h1 := H 2 0 (by decide) (by rw [cyclicNext_fin4_two]; decide)
    have h2 := H 2 1 (by decide) (by rw [cyclicNext_fin4_two]; decide)
    norm_num [a, cyclicNext_fin4_two, finTwoDet_apply] at h1 h2; exact ⟨h1, h2⟩
  · fin_cases k <;> fin_cases j <;>
      simp_all [a, cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
        cyclicNext_fin4_three, finTwoDet_apply]

/-- The smooth complete fan of the Hirzebruch surface `F₁ = Bl₁ ℙ²` is projective
(`D₀ + D₁` is ample). -/
theorem isProjectiveToricFan_hirzebruchOne :
    IsProjectiveToricFan (planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne) := by
  let h := isCyclicPlanarFanRays_hirzebruchOne
  let e := planarCyclicFanRayEquiv h
  let D := (planarCyclicFan h).primeDivisor (e 0) + (planarCyclicFan h).primeDivisor (e 1)
  refine planarCyclicFan_isProjective_of_divisor h isRegular_planarCyclicFan_hirzebruchOne D ?_
  have hD (i : Fin 4) : D (e i) = (if 0 = i then 1 else 0) + (if 1 = i then 1 else 0) := by
    simp only [D, Finsupp.add_apply, Fan.primeDivisor_def, Finsupp.single_apply, e.injective.eq_iff]
  intro k j hjk hjn; simp_rw [show planarCyclicFanRayEquiv h = e from rfl, hD]
  fin_cases k <;> fin_cases j <;>
    simp_all [cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
      cyclicNext_fin4_three, finTwoDet_apply]

/-- **Ample cone of `F₁ = Bl₁ ℙ²` in the nef basis `(D₀, D₁) = (H, F)`** off
`Cone((-1, 0), (-1, -1))`: `a₀ • [D₀] + a₁ • [D₁] ∈ ampleCone` iff `0 < a₀ ∧ 0 < a₁`. -/
theorem mem_ampleCone_hirzebruchOne_iff (a₀ a₁ : ℝ) :
    let h := isCyclicPlanarFanRays_hirzebruchOne
    let Φ := planarCyclicFan h
    let hreg := isRegular_planarCyclicFan_hirzebruchOne
    let e := planarCyclicFanRayEquiv h
    a₀ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 0)) +
        a₁ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 1)) ∈ ampleCone Φ ↔
      0 < a₀ ∧ 0 < a₁ := by
  intro h Φ hreg e; let a : Fin 4 → ℝ := ![a₀, a₁, 0, 0]
  have hsum : (∑ j : Fin 4, a j • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e j))) =
      a₀ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 0)) +
        a₁ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 1)) := by
    simp [Fin.sum_univ_four, a]
  rw [← hsum, planarCyclicFan_mem_ampleCone_iff h hreg isProjectiveToricFan_hirzebruchOne 2 a rfl
    (by simp [cyclicNext_fin4_two, a])]
  refine ⟨fun H ↦ ?_, fun ⟨h0, h1⟩ k j hjk hjn ↦ ?_⟩
  · have h1 := H 2 0 (by decide) (by rw [cyclicNext_fin4_two]; decide)
    have h2 := H 2 1 (by decide) (by rw [cyclicNext_fin4_two]; decide)
    norm_num [a, cyclicNext_fin4_two, finTwoDet_apply] at h1 h2; exact ⟨h1, h2⟩
  · fin_cases k <;> fin_cases j <;>
      simp_all [a, cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
        cyclicNext_fin4_three, finTwoDet_apply] <;> linarith

/-- **Ample cone of `F₁ = Bl₁ ℙ²` in the `(E, F) = (D₂, D₃)` basis** off `Cone((1, 0), (0, 1))`:
`a₂ • [D₂] + a₃ • [D₃] ∈ ampleCone` iff `0 < a₂ ∧ a₂ < a₃`. -/
theorem mem_ampleCone_hirzebruchOne_exceptional_iff (a₂ a₃ : ℝ) :
    let h := isCyclicPlanarFanRays_hirzebruchOne
    let Φ := planarCyclicFan h
    let hreg := isRegular_planarCyclicFan_hirzebruchOne
    let e := planarCyclicFanRayEquiv h
    a₂ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 2)) +
        a₃ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 3)) ∈ ampleCone Φ ↔
      0 < a₂ ∧ a₂ < a₃ := by
  intro h Φ hreg e; let a : Fin 4 → ℝ := ![0, 0, a₂, a₃]
  have hsum : (∑ j : Fin 4, a j • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e j))) =
      a₂ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 2)) +
        a₃ • picardToReal Φ (picardPrimeDivisorOfIsRegular hreg (e 3)) := by
    simp [Fin.sum_univ_four, a]
  rw [← hsum, planarCyclicFan_mem_ampleCone_iff h hreg isProjectiveToricFan_hirzebruchOne 0 a rfl
    (by simp [cyclicNext_fin4_zero, a])]
  refine ⟨fun H ↦ ?_, fun ⟨h2, h23⟩ k j hjk hjn ↦ ?_⟩
  · have h1 := H 0 2 (by decide) (by rw [cyclicNext_fin4_zero]; decide)
    have h2 := H 2 1 (by decide) (by rw [cyclicNext_fin4_two]; decide)
    norm_num [a, cyclicNext_fin4_zero, cyclicNext_fin4_two, finTwoDet_apply] at h1 h2
    exact ⟨h1, by linarith⟩
  · fin_cases k <;> fin_cases j <;>
      simp_all [a, cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
        cyclicNext_fin4_three, finTwoDet_apply] <;> linarith

end RationalRayRelationAmpleness

end Papers.arxiv_2102_02686
