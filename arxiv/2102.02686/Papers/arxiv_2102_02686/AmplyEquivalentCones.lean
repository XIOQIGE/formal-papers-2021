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

public import Papers.arxiv_2102_02686.AmplyEquivalentFans
public import Papers.arxiv_2102_02686.InstabilityStratification
public import Papers.arxiv_2102_02686.ToricAmpleCone

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Euclidean Cox 1-PS Spaces, Toric State Cones, and Isomorphism of Ample Cones

Formalization under standard Lean axioms of §5.1, Remark 6.5 (§6.3), and Proposition 5.28 (§5.5.1)
of Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Source correspondence

- §5.1 (`\label{Notations and conventions_Toric_VSIT_}`, Fact 5.1
  `\label{fact_subspace_spanned_by_a_face}`, lines 933–949): `OneParamEuclidean`,
  `picardRieszDual`, `unstableStateFinset`, `toricStateCone`, `toricStateSubspace`,
  `toricCandidateFinset`, `fact_subspace_spanned_by_a_face`.
- §5.5.1 Prop. 5.28 (`\label{why_amply_equivalent}`, lines 1645–1673):
  `amplyEquivOneParamLinearIsometryEquiv`, `amplyEquivClassRatIso`, `amplyEquivPicardRatIso`,
  `why_amply_equivalent`, `amplyEquivPicardRealIso`.
- §6.3 Remark 6.5 (`\label{remark_subspaces_for_worst_one_PS}`, lines 1943–1944):
  `toricAmbientStateSubspace`, `remark_subspaces_for_worst_one_PS`.

## Formalization notes

None.
-/

public section

open Set TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Euclidean Cox 1-PS Space, Integral Lattice, and Riesz Dual (§5.1) -/

section EuclideanOneParam
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Canonical finite-type instance on the ray set `Φ.Ray` of a fan `Φ`. -/
noncomputable scoped instance instFintypeFanRay (Φ : Fan i) : Fintype Φ.Ray :=
  Fintype.ofFinite Φ.Ray
private theorem module_finite_toricClassGroup (Φ : Fan i) : Module.Finite ℤ Φ.ToricClassGroup :=
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  Module.Finite.of_surjective Φ.toToricClassGroup.toIntLinearMap Φ.toToricClassGroup_surjective
/-- Injective `ℝ`-linear inclusion `(ℝ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℝ] EuclideanSpace ℝ Φ.Ray`. -/
noncomputable def oneParamRealToEuclidean (Φ : Fan i) :
    (ℝ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℝ] EuclideanSpace ℝ Φ.Ray :=
  (EuclideanSpace.equiv Φ.Ray ℝ).symm.toLinearEquiv.toLinearMap.comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ Φ.Ray).toLinearMap.comp (oneParamToRayReal Φ))
theorem oneParamRealToEuclidean_def (Φ : Fan i) (v : ℝ ⊗[ℤ] OneParamSubgroup Φ) :
    oneParamRealToEuclidean Φ v = WithLp.toLp 2 (fun ρ ↦ oneParamToRayReal Φ v ρ) := by rfl
@[simp, grind =] theorem oneParamRealToEuclidean_ofLp (Φ : Fan i)
    (v : ℝ ⊗[ℤ] OneParamSubgroup Φ) (ρ : Φ.Ray) :
    (oneParamRealToEuclidean Φ v).ofLp ρ = oneParamToRayReal Φ v ρ := by rfl
theorem oneParamRealToEuclidean_injective (Φ : Fan i) :
    Function.Injective (oneParamRealToEuclidean Φ) :=
  (EuclideanSpace.equiv Φ.Ray ℝ).symm.injective.comp <|
    (Finsupp.linearEquivFunOnFinite ℝ ℝ Φ.Ray).injective.comp (oneParamToRayReal_injective Φ)
/-- Image submodule of `oneParamRealToEuclidean Φ` inside `EuclideanSpace ℝ Φ.Ray`. -/
noncomputable def OneParamEuclideanSubmodule (Φ : Fan i) :
    Submodule ℝ (EuclideanSpace ℝ Φ.Ray) := LinearMap.range (oneParamRealToEuclidean Φ)
theorem mem_oneParamEuclideanSubmodule_iff (Φ : Fan i) (u : EuclideanSpace ℝ Φ.Ray) :
    u ∈ OneParamEuclideanSubmodule Φ ↔
      rayRelationReal Φ (Finsupp.equivFunOnFinite.symm u.ofLp) = 0 := by
  rw [OneParamEuclideanSubmodule, LinearMap.mem_range,
    exact_oneParamToRayReal_rayRelationReal Φ (Finsupp.equivFunOnFinite.symm u.ofLp)]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, Finsupp.ext fun ρ ↦ congrArg (fun x ↦ x.ofLp ρ) hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, PiLp.ext fun ρ ↦ DFunLike.congr_fun hv ρ⟩⟩
/-- The real vector space `Γ(G)_ℝ` with the restricted Euclidean inner product on `ℝ^{Φ(1)}`. -/
abbrev OneParamEuclidean (Φ : Fan i) : Type _ := OneParamEuclideanSubmodule Φ
/-- Canonical `ℝ`-linear equivalence `(ℝ ⊗[ℤ] OneParamSubgroup Φ) ≃ₗ[ℝ] OneParamEuclidean Φ`. -/
noncomputable def oneParamRealEquivEuclidean (Φ : Fan i) :
    (ℝ ⊗[ℤ] OneParamSubgroup Φ) ≃ₗ[ℝ] OneParamEuclidean Φ :=
  LinearEquiv.ofInjective (oneParamRealToEuclidean Φ) (oneParamRealToEuclidean_injective Φ)
@[simp, grind =] theorem coe_oneParamRealEquivEuclidean (Φ : Fan i)
    (v : ℝ ⊗[ℤ] OneParamSubgroup Φ) :
    (oneParamRealEquivEuclidean Φ v : EuclideanSpace ℝ Φ.Ray) =
      oneParamRealToEuclidean Φ v := by rfl
@[simp, grind =] theorem oneParamToRayReal_oneParamRealEquivEuclidean_symm (Φ : Fan i)
    (v : OneParamEuclidean Φ) (ρ : Φ.Ray) :
    oneParamToRayReal Φ ((oneParamRealEquivEuclidean Φ).symm v) ρ = v.1.ofLp ρ := by
  have h := congrArg (fun w : OneParamEuclidean Φ ↦ w.1.ofLp ρ)
    ((oneParamRealEquivEuclidean Φ).apply_symm_apply v)
  dsimp only at h; rwa [coe_oneParamRealEquivEuclidean, oneParamRealToEuclidean_ofLp] at h
/-- Coordinate evaluation `v_ρ = v.1.ofLp ρ` of `v : OneParamEuclidean Φ` at `ρ : Φ.Ray`. -/
def oneParamEuclideanCoord (Φ : Fan i) (v : OneParamEuclidean Φ) (ρ : Φ.Ray) : ℝ := v.1.ofLp ρ
@[simp, grind =] theorem oneParamEuclideanCoord_apply (Φ : Fan i) (v : OneParamEuclidean Φ)
    (ρ : Φ.Ray) : oneParamEuclideanCoord Φ v ρ = v.1.ofLp ρ := by rfl
theorem oneParamEuclidean_ext {Φ : Fan i} {u v : OneParamEuclidean Φ}
    (h : ∀ ρ : Φ.Ray, u.1.ofLp ρ = v.1.ofLp ρ) : u = v := Subtype.ext <| PiLp.ext h
theorem oneParamEuclidean_inner_eq_sum (Φ : Fan i) (u v : OneParamEuclidean Φ) :
    ⟪u, v⟫ = ∑ ρ : Φ.Ray, u.1.ofLp ρ * v.1.ofLp ρ := by
  change ⟪(u : EuclideanSpace ℝ Φ.Ray), (v : EuclideanSpace ℝ Φ.Ray)⟫ = _
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem oneParamEuclidean_norm_sq_eq_sum (Φ : Fan i) (v : OneParamEuclidean Φ) :
    ‖v‖ ^ 2 = ∑ ρ : Φ.Ray, (v.1.ofLp ρ) ^ 2 := EuclideanSpace.real_norm_sq_eq v.1
/-- Additive lattice embedding `Γ(G) →+ OneParamEuclidean Φ` sending `λ ↦ 1 ⊗ₜ λ`. -/
noncomputable def oneParamToEuclidean (Φ : Fan i) : OneParamSubgroup Φ →+ OneParamEuclidean Φ :=
  (oneParamRealEquivEuclidean Φ).toAddMonoidHom.comp
    (TensorProduct.mk ℤ ℝ (OneParamSubgroup Φ) 1).toAddMonoidHom
theorem oneParamToEuclidean_def (Φ : Fan i) (lam : OneParamSubgroup Φ) :
    oneParamToEuclidean Φ lam = oneParamRealEquivEuclidean Φ ((1 : ℝ) ⊗ₜ[ℤ] lam) := by rfl
@[simp, grind =] theorem oneParamToEuclidean_ofLp (Φ : Fan i) (lam : OneParamSubgroup Φ)
    (ρ : Φ.Ray) : (oneParamToEuclidean Φ lam).1.ofLp ρ = (oneParamToRayDivisor Φ lam ρ : ℝ) := by
  simp [oneParamToEuclidean_def]
/-- `ℚ`-linear embedding `(ℚ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℚ] OneParamEuclidean Φ`. -/
noncomputable def oneParamRatToEuclidean (Φ : Fan i) :
    (ℚ ⊗[ℤ] OneParamSubgroup Φ) →ₗ[ℚ] OneParamEuclidean Φ :=
  ((oneParamRealEquivEuclidean Φ).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ
      (OneParamSubgroup Φ)).toLinearMap).restrictScalars ℚ ∘ₗ
    TensorProduct.mk ℚ ℝ (ℚ ⊗[ℤ] OneParamSubgroup Φ) 1
@[simp, grind =] theorem oneParamRatToEuclidean_tmul (Φ : Fan i) (q : ℚ)
    (lam : OneParamSubgroup Φ) :
    oneParamRatToEuclidean Φ (q ⊗ₜ[ℤ] lam) = (q : ℝ) • oneParamToEuclidean Φ lam := by
  change oneParamRealEquivEuclidean Φ ((TensorProduct.AlgebraTensorModule.cancelBaseChange
    ℤ ℚ ℝ ℝ (OneParamSubgroup Φ)) ((1 : ℝ) ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] lam))) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Rat.smul_one_eq_cast,
    show (q : ℝ) ⊗ₜ[ℤ] lam = (q : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] lam) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, ← oneParamToEuclidean_def]
@[simp, grind =] theorem oneParamRatToEuclidean_ofLp (Φ : Fan i)
    (x : ℚ ⊗[ℤ] OneParamSubgroup Φ) (ρ : Φ.Ray) :
    (oneParamRatToEuclidean Φ x).1.ofLp ρ = (oneParamToRayRat Φ x ρ : ℝ) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
theorem isIntegralLattice_oneParamToEuclidean (Φ : Fan i) :
    IsIntegralLattice (oneParamToEuclidean Φ) :=
  have := module_finite_toricClassGroup Φ
  isIntegralLattice_iff.mpr ⟨diagCochar_module_free Φ.ToricClassGroup,
    diagCochar_module_finite Φ.ToricClassGroup, ⟨oneParamRealEquivEuclidean Φ, fun _ ↦ rfl⟩⟩
theorem oneParamToEuclidean_inner_int (Φ : Fan i) (lam₁ lam₂ : OneParamSubgroup Φ) :
    ∃ k : ℤ, ⟪oneParamToEuclidean Φ lam₁, oneParamToEuclidean Φ lam₂⟫ = k :=
  ⟨∑ ρ : Φ.Ray, oneParamToRayDivisor Φ lam₁ ρ * oneParamToRayDivisor Φ lam₂ ρ, by
    rw [oneParamEuclidean_inner_eq_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp⟩
@[simp, grind =] theorem realCharacter_primeDivisor_apply (Φ : Fan i) (ρ : Φ.Ray)
    (v : OneParamEuclidean Φ) :
    (isIntegralLattice_oneParamToEuclidean Φ).realCharacter
      (evalWeightHom (Φ.toToricClassGroup (Φ.primeDivisor ρ))) v = v.1.ofLp ρ := by
  let f : Module.Dual ℝ (OneParamEuclidean Φ) :=
    { toFun := fun u ↦ u.1.ofLp ρ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hf : f = (isIntegralLattice_oneParamToEuclidean Φ).realCharacter
      (evalWeightHom (Φ.toToricClassGroup (Φ.primeDivisor ρ))) :=
    (isIntegralLattice_oneParamToEuclidean Φ).eq_realCharacter fun _ ↦ by
      change (oneParamToEuclidean Φ _).1.ofLp ρ = _; simp
  exact (DFunLike.congr_fun hf v).symm
@[grind =] theorem realCharacter_coxRayWeight_apply (Φ : Fan i) (ρ : Φ.Ray)
    (v : OneParamEuclidean Φ) :
    (isIntegralLattice_oneParamToEuclidean Φ).realCharacter
      (evalWeightHom (Φ.coxRayWeight ρ)) v = v.1.ofLp ρ := by
  rw [Fan.coxRayWeight_apply, realCharacter_primeDivisor_apply]
/-- Real pairing functional `(ℝ ⊗[ℤ] Φ.ToricClassGroup) →ₗ[ℝ] Dual ℝ (OneParamEuclidean Φ)`. -/
noncomputable def classRealFunctional (Φ : Fan i) :
    (ℝ ⊗[ℤ] Φ.ToricClassGroup) →ₗ[ℝ] Module.Dual ℝ (OneParamEuclidean Φ) where
  toFun c := (scalarDiagPairing ℝ Φ.ToricClassGroup c).comp
    (oneParamRealEquivEuclidean Φ).symm.toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
theorem classRealFunctional_def (Φ : Fan i) (c : ℝ ⊗[ℤ] Φ.ToricClassGroup)
    (v : OneParamEuclidean Φ) : classRealFunctional Φ c v =
      scalarDiagPairing ℝ Φ.ToricClassGroup c ((oneParamRealEquivEuclidean Φ).symm v) := by rfl
@[simp, grind =] theorem classRealFunctional_tmul_oneParamToEuclidean (Φ : Fan i) (r : ℝ)
    (c : Φ.ToricClassGroup) (lam : OneParamSubgroup Φ) :
    classRealFunctional Φ (r ⊗ₜ[ℤ] c) (oneParamToEuclidean Φ lam) = r * (lam c : ℝ) := by
  simp [classRealFunctional_def, oneParamToEuclidean_def]
@[simp, grind =] theorem classRealFunctional_primeDivisor_apply (Φ : Fan i) (ρ : Φ.Ray)
    (v : OneParamEuclidean Φ) :
    classRealFunctional Φ ((1 : ℝ) ⊗ₜ[ℤ] Φ.toToricClassGroup (Φ.primeDivisor ρ)) v =
      v.1.ofLp ρ := by
  have hf : classRealFunctional Φ ((1 : ℝ) ⊗ₜ[ℤ] Φ.toToricClassGroup (Φ.primeDivisor ρ)) =
      (isIntegralLattice_oneParamToEuclidean Φ).realCharacter
        (evalWeightHom (Φ.toToricClassGroup (Φ.primeDivisor ρ))) :=
    (isIntegralLattice_oneParamToEuclidean Φ).eq_realCharacter fun _ ↦ by simp
  rw [hf, realCharacter_primeDivisor_apply]
@[grind =] theorem classRealFunctional_coxRayWeight_apply (Φ : Fan i) (ρ : Φ.Ray)
    (v : OneParamEuclidean Φ) :
    classRealFunctional Φ ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ) v = v.1.ofLp ρ := by
  rw [Fan.coxRayWeight_apply, classRealFunctional_primeDivisor_apply]
/-- `ℝ`-linear map `PicardReal Φ →ₗ[ℝ] (ℝ ⊗[ℤ] Φ.ToricClassGroup)`. -/
noncomputable def picardToClassReal (Φ : Fan i) : PicardReal Φ →ₗ[ℝ] (ℝ ⊗[ℤ] Φ.ToricClassGroup) :=
  Φ.picardToClassGroupHom.toIntLinearMap.baseChange ℝ
@[simp, grind =] theorem picardToClassReal_tmul (Φ : Fan i) (r : ℝ) (p : Φ.ToricPicardGroup) :
    picardToClassReal Φ (r ⊗ₜ[ℤ] p) = r ⊗ₜ[ℤ] Φ.picardToClassGroupHom p := by rfl
/-- Real pairing functional `⟨χ_D, -⟩ : PicardReal Φ →ₗ[ℝ] Dual ℝ (OneParamEuclidean Φ)`. -/
noncomputable def picardRealFunctional (Φ : Fan i) :
    PicardReal Φ →ₗ[ℝ] Module.Dual ℝ (OneParamEuclidean Φ) :=
  (classRealFunctional Φ).comp (picardToClassReal Φ)
@[simp, grind =] theorem picardRealFunctional_apply (Φ : Fan i) (D : PicardReal Φ)
    (v : OneParamEuclidean Φ) :
    picardRealFunctional Φ D v = classRealFunctional Φ (picardToClassReal Φ D) v := by rfl
/-- Riesz dual linear map `(ℝ ⊗[ℤ] Φ.ToricClassGroup) →ₗ[ℝ] OneParamEuclidean Φ`. -/
noncomputable def classRieszDual (Φ : Fan i) :
    (ℝ ⊗[ℤ] Φ.ToricClassGroup) →ₗ[ℝ] OneParamEuclidean Φ where
  toFun c := rieszDual (classRealFunctional Φ c)
  map_add' _ _ := by rw [map_add, rieszDual_add]
  map_smul' _ _ := by rw [map_smul, rieszDual_smul, RingHom.id_apply]
@[simp, grind =] theorem inner_classRieszDual_right (Φ : Fan i) (c : ℝ ⊗[ℤ] Φ.ToricClassGroup)
    (v : OneParamEuclidean Φ) : ⟪v, classRieszDual Φ c⟫ = classRealFunctional Φ c v :=
  inner_rieszDual (classRealFunctional Φ c) v
/-- Riesz dual map `D ↦ χ_D^*` (`PicardReal Φ →ₗ[ℝ] OneParamEuclidean Φ`). -/
noncomputable def picardRieszDual (Φ : Fan i) : PicardReal Φ →ₗ[ℝ] OneParamEuclidean Φ :=
  (classRieszDual Φ).comp (picardToClassReal Φ)
theorem picardRieszDual_def (Φ : Fan i) (D : PicardReal Φ) :
    picardRieszDual Φ D = rieszDual (picardRealFunctional Φ D) := by rfl
@[simp, grind =] theorem inner_picardRieszDual_left (Φ : Fan i) (D : PicardReal Φ)
    (v : OneParamEuclidean Φ) : ⟪picardRieszDual Φ D, v⟫ = picardRealFunctional Φ D v :=
  inner_rieszDual_left (picardRealFunctional Φ D) v
@[simp, grind =] theorem inner_picardRieszDual_right (Φ : Fan i) (D : PicardReal Φ)
    (v : OneParamEuclidean Φ) : ⟪v, picardRieszDual Φ D⟫ = picardRealFunctional Φ D v :=
  inner_rieszDual (picardRealFunctional Φ D) v
theorem orthProj_subtype_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (W : Submodule ℝ U) (u : U) :
    (orthProj W u : E) = orthProj (W.map U.subtype) (u : E) := by
  rw [eq_orthProj_iff]; refine ⟨⟨orthProj W u, orthProj_mem W u, rfl⟩, fun _ ⟨w, hw, hw_eq⟩ ↦ ?_⟩
  subst hw_eq; exact inner_sub_orthProj_eq_zero W u hw
theorem orthProj_trans {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Submodule ℝ E} (W : Submodule ℝ U) {u : U} {x : E}
    (hu : (u : E) = orthProj U x) : (orthProj W u : E) = orthProj (W.map U.subtype) x := by
  rw [orthProj_subtype_eq U W u, hu]; exact orthProj_of_le (Submodule.map_subtype_le U W) x
/-- Explicit ray-divisor projection formula for `classRieszDual Φ c`. -/
theorem coe_classRieszDual_eq_orthProj (Φ : Fan i) (a : Φ.Ray → ℝ) {c : ℝ ⊗[ℤ] Φ.ToricClassGroup}
    (hc : c = ∑ ρ : Φ.Ray, a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ)) :
    (classRieszDual Φ c : EuclideanSpace ℝ Φ.Ray) =
      orthProj (OneParamEuclideanSubmodule Φ) (WithLp.toLp 2 a) := by
  let u₀ : OneParamEuclidean Φ :=
    ⟨orthProj (OneParamEuclideanSubmodule Φ) (WithLp.toLp 2 a), orthProj_mem _ _⟩
  suffices h : classRieszDual Φ c = u₀ from congrArg Subtype.val h
  symm; change u₀ = rieszDual (classRealFunctional Φ c); rw [eq_rieszDual_iff]; intro v
  have h0 := inner_sub_orthProj_eq_zero (OneParamEuclideanSubmodule Φ) (WithLp.toLp 2 a) v.2
  rw [inner_sub_left, sub_eq_zero] at h0
  rw [show ⟪v, u₀⟫ = ⟪(u₀ : EuclideanSpace ℝ Φ.Ray), (v : EuclideanSpace ℝ Φ.Ray)⟫ from
    real_inner_comm _ _, ← h0, PiLp.inner_apply, hc, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, classRealFunctional_coxRayWeight_apply,
      RCLike.inner_apply, smul_eq_mul, mul_comm]; rfl
theorem coe_picardRieszDual_eq_orthProj (Φ : Fan i) (a : Φ.Ray → ℝ) {D : PicardReal Φ}
    (hD : picardToClassReal Φ D = ∑ ρ : Φ.Ray, a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ)) :
    (picardRieszDual Φ D : EuclideanSpace ℝ Φ.Ray) =
      orthProj (OneParamEuclideanSubmodule Φ) (WithLp.toLp 2 a) :=
  coe_classRieszDual_eq_orthProj Φ a hD
end EuclideanOneParam

/-! ### 2. Unstable States, State Cones, State Subspaces, Candidates, and Fact 5.1 (§5.1) -/

section ToricStateConesAndFaces
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The finite family `L(Φ)` of unstable states: subsets `S ⊆ Φ(1)` disjoint from some
primitive collection `C` of `Φ`. -/
noncomputable def unstableStateFinset (Φ : Fan i) : Finset (Finset Φ.Ray) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ Disjoint S C
@[simp, grind =] theorem mem_unstableStateFinset_iff {Φ : Fan i} {S : Finset Φ.Ray} :
    S ∈ unstableStateFinset Φ ↔ ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ Disjoint S C := by
  classical simp [unstableStateFinset]
private theorem exists_isPrimitiveCollection_subset_of_not_cone {Φ : Fan i} {T : Finset Φ.Ray}
    (hT : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ T, ρ.toCone.1 ≤ σ) : ∃ C ⊆ T, Φ.IsPrimitiveCollection C := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases hprop : ∀ Q ⊂ T, ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.1 ≤ σ
    · exact ⟨T, Finset.Subset.rfl, (Φ.isPrimitiveCollection_def T).mpr ⟨hT, hprop⟩⟩
    · simp only [not_forall] at hprop; obtain ⟨Q, hQT, hQ⟩ := hprop
      obtain ⟨C, hCQ, hC⟩ := ih Q.card (hn ▸ Finset.card_lt_card hQT) hQ rfl
      exact ⟨C, hCQ.trans hQT.subset, hC⟩
theorem mem_unstableStateFinset_iff_not_exists_cone {Φ : Fan i} {S : Finset Φ.Ray} :
    S ∈ unstableStateFinset Φ ↔ ¬ ∃ σ : Φ.cones, ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → ρ ∈ S := by
  classical rw [mem_unstableStateFinset_iff]
  refine ⟨fun ⟨C, hC, hdisj⟩ ⟨σ, hσ⟩ ↦ ((Φ.isPrimitiveCollection_def C).mp hC).1 ⟨σ.1, σ.2,
      fun ρ hρ ↦ by_contra fun hnot ↦ Finset.disjoint_left.mp hdisj (hσ ρ hnot) hρ⟩,
    fun hnot ↦ ?_⟩
  obtain ⟨C, hCT, hC⟩ := exists_isPrimitiveCollection_subset_of_not_cone
    (T := Finset.univ.filter (· ∉ S)) fun ⟨σ, hσ, hle⟩ ↦ hnot ⟨⟨σ, hσ⟩, fun ρ hρ ↦
      by_contra fun hρS ↦ hρ (hle ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρS⟩))⟩
  exact ⟨C, hC, Finset.disjoint_right.mpr fun ρ hρC hρS ↦ (Finset.mem_filter.mp (hCT hρC)).2 hρS⟩
theorem pointState_mem_unstableStateFinset_iff (Φ : Fan i) (x : Φ.Ray → ℂ) :
    pointState x ∈ unstableStateFinset Φ ↔
      ∃ C : Finset Φ.Ray, Φ.IsPrimitiveCollection C ∧ ∀ ρ ∈ C, x ρ = 0 := by
  rw [mem_unstableStateFinset_iff]
  exact exists_congr fun _ ↦ and_congr_right' <| Finset.disjoint_right.trans <| by simp
/-- The polyhedral state cone `σ_S = {v ∈ Γ(G)_ℝ | ∀ ρ ∈ S, ⟨χ_{D_ρ}, v⟩ ≥ 0}`. -/
noncomputable def toricStateCone (Φ : Fan i) (S : Finset Φ.Ray) :
    PointedCone ℝ (OneParamEuclidean Φ) :=
  stateCone (isIntegralLattice_oneParamToEuclidean Φ) Φ.coxRayWeight S
@[simp, grind =] theorem mem_toricStateCone_iff {Φ : Fan i} {S : Finset Φ.Ray}
    {v : OneParamEuclidean Φ} : v ∈ toricStateCone Φ S ↔ ∀ ρ ∈ S, 0 ≤ v.1.ofLp ρ := by
  rw [toricStateCone, mem_stateCone_iff]
  exact forall₂_congr fun ρ _ ↦ by rw [realCharacter_coxRayWeight_apply]
theorem fg_toricStateCone (Φ : Fan i) (S : Finset Φ.Ray) : (toricStateCone Φ S).FG :=
  (isRationalPolyhedralCone_stateCone (isIntegralLattice_oneParamToEuclidean Φ)
    Φ.coxRayWeight S).fg
/-- The linear state subspace `W_S = {v ∈ Γ(G)_ℝ | ∀ ρ ∈ S, ⟨χ_{D_ρ}, v⟩ = 0}`. -/
noncomputable def toricStateSubspace (Φ : Fan i) (S : Finset Φ.Ray) :
    Submodule ℝ (OneParamEuclidean Φ) where
  carrier := {v | ∀ ρ ∈ S, (isIntegralLattice_oneParamToEuclidean Φ).realCharacter
      (evalWeightHom (Φ.coxRayWeight ρ)) v = 0}
  add_mem' {u v} hu hv ρ hρ := by rw [map_add, hu ρ hρ, hv ρ hρ, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c {v} hv ρ hρ := by rw [map_smul, hv ρ hρ, smul_zero]
@[simp, grind =] theorem mem_toricStateSubspace_iff {Φ : Fan i} {S : Finset Φ.Ray}
    {v : OneParamEuclidean Φ} : v ∈ toricStateSubspace Φ S ↔ ∀ ρ ∈ S, v.1.ofLp ρ = 0 :=
  forall₂_congr fun ρ _ ↦ by rw [realCharacter_coxRayWeight_apply]
/-- Ambient coordinate description of `W_S` inside `EuclideanSpace ℝ Φ.Ray`. -/
noncomputable def toricAmbientStateSubspace (Φ : Fan i) (S : Finset Φ.Ray) :
    Submodule ℝ (EuclideanSpace ℝ Φ.Ray) where
  carrier := {u | rayRelationReal Φ (Finsupp.equivFunOnFinite.symm u.ofLp) = 0 ∧
    ∀ ρ ∈ S, u.ofLp ρ = 0}
  add_mem' {u v} hu hv := ⟨by
    rw [show Finsupp.equivFunOnFinite.symm (u + v).ofLp = Finsupp.equivFunOnFinite.symm u.ofLp +
      Finsupp.equivFunOnFinite.symm v.ofLp by ext; simp, map_add, hu.1, hv.1, add_zero],
    fun ρ hρ ↦ by simp [hu.2 ρ hρ, hv.2 ρ hρ]⟩
  zero_mem' := ⟨by
    rw [show Finsupp.equivFunOnFinite.symm (0 : EuclideanSpace ℝ Φ.Ray).ofLp = 0 by ext; simp,
      map_zero], fun _ _ ↦ rfl⟩
  smul_mem' c {u} hu := ⟨by
    rw [show Finsupp.equivFunOnFinite.symm (c • u).ofLp =
      c • Finsupp.equivFunOnFinite.symm u.ofLp by ext; simp, map_smul, hu.1, smul_zero],
    fun ρ hρ ↦ by simp [hu.2 ρ hρ]⟩
@[simp, grind =] theorem mem_toricAmbientStateSubspace_iff {Φ : Fan i} {S : Finset Φ.Ray}
    {u : EuclideanSpace ℝ Φ.Ray} : u ∈ toricAmbientStateSubspace Φ S ↔
      rayRelationReal Φ (Finsupp.equivFunOnFinite.symm u.ofLp) = 0 ∧ ∀ ρ ∈ S, u.ofLp ρ = 0 :=
  Iff.rfl
/-- **Remark 6.5 (`\label{remark_subspaces_for_worst_one_PS}`)**: viewing `OneParamEuclidean Φ`
inside `EuclideanSpace ℝ Φ.Ray`, `W_S` equals `toricAmbientStateSubspace Φ S`. -/
theorem remark_subspaces_for_worst_one_PS (Φ : Fan i) (S : Finset Φ.Ray) :
    (toricStateSubspace Φ S).map (OneParamEuclideanSubmodule Φ).subtype =
      toricAmbientStateSubspace Φ S := by
  ext u; simp only [Submodule.mem_map, Submodule.coe_subtype, mem_toricStateSubspace_iff,
    mem_toricAmbientStateSubspace_iff, ← mem_oneParamEuclideanSubmodule_iff]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ ⟨v.2, hv⟩, fun ⟨hu, h0⟩ ↦ ⟨⟨u, hu⟩, h0, rfl⟩⟩
theorem coe_orthProj_toricStateSubspace_classRieszDual (Φ : Fan i) (Z : Finset Φ.Ray)
    (a : Φ.Ray → ℝ) {c : ℝ ⊗[ℤ] Φ.ToricClassGroup}
    (hc : c = ∑ ρ : Φ.Ray, a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ)) :
    (orthProj (toricStateSubspace Φ Z) (classRieszDual Φ c) : EuclideanSpace ℝ Φ.Ray) =
      orthProj (toricAmbientStateSubspace Φ Z) (WithLp.toLp 2 a) := by
  rw [← remark_subspaces_for_worst_one_PS]
  exact orthProj_trans (toricStateSubspace Φ Z) (coe_classRieszDual_eq_orthProj Φ a hc)
theorem coe_orthProj_toricStateSubspace_picardRieszDual (Φ : Fan i) (Z : Finset Φ.Ray)
    (a : Φ.Ray → ℝ) {D : PicardReal Φ}
    (hD : picardToClassReal Φ D = ∑ ρ : Φ.Ray, a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ)) :
    (orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) : EuclideanSpace ℝ Φ.Ray) =
      orthProj (toricAmbientStateSubspace Φ Z) (WithLp.toLp 2 a) :=
  coe_orthProj_toricStateSubspace_classRieszDual Φ Z a hD
/-- The finite candidate set `Λ^D_S = {-Proj_{W_Z} χ_D^* | Z ⊆ S, -Proj_{W_Z} χ_D^* ∈ σ_S}`. -/
noncomputable def toricCandidateFinset (Φ : Fan i) (D : PicardReal Φ)
    (S : Finset Φ.Ray) : Finset (OneParamEuclidean Φ) := by
  classical
  exact (S.powerset.image fun Z ↦ -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)).filter
    (· ∈ toricStateCone Φ S)
@[simp, grind =] theorem mem_toricCandidateFinset_iff {Φ : Fan i} {D : PicardReal Φ}
    {S : Finset Φ.Ray} {v : OneParamEuclidean Φ} : v ∈ toricCandidateFinset Φ D S ↔
      ∃ Z ⊆ S, -orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = v ∧
        v ∈ toricStateCone Φ S := by
  classical
  simp only [toricCandidateFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  exact ⟨fun ⟨⟨Z, hZ, hv⟩, hm⟩ ↦ ⟨Z, hZ, hv, hm⟩, fun ⟨Z, hZ, hv, hm⟩ ↦ ⟨⟨Z, hZ, hv⟩, hm⟩⟩
/-- Point candidate set `Λ^D_x = Λ^D_{S_x}` attached to `x : Φ.Ray → ℂ`. -/
noncomputable def toricPointCandidateFinset (Φ : Fan i) (D : PicardReal Φ)
    (x : Φ.Ray → ℂ) : Finset (OneParamEuclidean Φ) := toricCandidateFinset Φ D (pointState x)

theorem toricPointCandidateFinset_def (Φ : Fan i) (D : PicardReal Φ) (x : Φ.Ray → ℂ) :
    toricPointCandidateFinset Φ D x = toricCandidateFinset Φ D (pointState x) := by
  delta toricPointCandidateFinset; rfl
theorem isFaceOf_toricStateCone_inf_toricStateSubspace (Φ : Fan i) {S Z : Finset Φ.Ray}
    (hZS : Z ⊆ S) :
    (toricStateCone Φ S ⊓ PointedCone.ofSubmodule (toricStateSubspace Φ Z)).IsFaceOf
      (toricStateCone Φ S) := by
  rw [isFaceOf_iff_exists_supportingHyperplane (fg_toricStateCone Φ S)]
  refine ⟨{ toFun := fun v ↦ ∑ ρ ∈ Z, v.1.ofLp ρ
            map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] },
    fun v hv ↦ Finset.sum_nonneg fun ρ hρ ↦ (mem_toricStateCone_iff.mp hv) ρ (hZS hρ),
    Set.ext fun v ↦ ?_⟩
  simp only [Submodule.coe_inf, PointedCone.coe_ofSubmodule, Set.mem_inter_iff, SetLike.mem_coe,
    mem_toricStateSubspace_iff, mem_hyperplane_iff]
  exact ⟨fun ⟨hS, hZ⟩ ↦ ⟨Finset.sum_eq_zero hZ, hS⟩, fun ⟨hsum, hS⟩ ↦ ⟨hS, fun ρ hρ ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun ν hν ↦
      (mem_toricStateCone_iff.mp hS) ν (hZS hν)).mp hsum ρ hρ⟩⟩
/-- **Fact 5.1 (`\label{fact_subspace_spanned_by_a_face}`)**: for every face `F` of
`toricStateCone Φ S`, there exists `Z ⊆ S` such that `(F : Set _) = W_Z ∩ σ_S` and
`Submodule.span ℝ (F : Set _) = W_Z`. -/
theorem fact_subspace_spanned_by_a_face (Φ : Fan i) (S : Finset Φ.Ray)
    {F : PointedCone ℝ (OneParamEuclidean Φ)} (hF : F.IsFaceOf (toricStateCone Φ S)) :
    ∃ Z ⊆ S, (F : Set (OneParamEuclidean Φ)) = (toricStateSubspace Φ Z : Set _) ∩
        (toricStateCone Φ S : Set _) ∧
      Submodule.span ℝ (F : Set (OneParamEuclidean Φ)) = toricStateSubspace Φ Z := by
  classical
  let Z : Finset Φ.Ray := S.filter fun ρ ↦ ∀ v ∈ F, v.1.ofLp ρ = 0
  have hex_pos : ∀ ρ : {ν // ν ∈ S \ Z}, ∃ v ∈ F, 0 < v.1.ofLp ρ.1 := fun ρ ↦ by
    obtain ⟨hρS, hρZ⟩ := Finset.mem_sdiff.mp ρ.2; rw [Finset.mem_filter, not_and] at hρZ
    have hnot := hρZ hρS; push Not at hnot; obtain ⟨v, hvF, hv_ne⟩ := hnot
    exact ⟨v, hvF, lt_of_le_of_ne ((mem_toricStateCone_iff.mp (hF.le hvF)) ρ.1 hρS) hv_ne.symm⟩
  choose vPos hvPos_mem hvPos_gt using hex_pos
  let v₀ : OneParamEuclidean Φ := ∑ ρ : {ν // ν ∈ S \ Z}, vPos ρ
  have hv₀_F : v₀ ∈ F := Submodule.sum_mem F fun ρ _ ↦ hvPos_mem ρ
  have hv₀_Z : ∀ ν ∈ Z, v₀.1.ofLp ν = 0 := fun ν hν ↦ by
    simpa [v₀] using Finset.sum_eq_zero fun ρ _ ↦ (Finset.mem_filter.mp hν).2 _ (hvPos_mem ρ)
  have hsmall : ∀ w ∈ toricStateSubspace Φ Z, ∃ t : ℝ, 0 < t ∧
      v₀ - t • w ∈ toricStateCone Φ S ∧ v₀ + t • w ∈ toricStateCone Φ S := fun w hw ↦ by
    have hwZ := mem_toricStateSubspace_iff.mp hw
    let M : ℝ := 1 + ∑ ν ∈ S \ Z, |w.1.ofLp ν|
    have hM_pos : 0 < M :=
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rcases (S \ Z).eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, ?_, ?_⟩ <;> exact mem_toricStateCone_iff.mpr fun ρ hρ ↦ by
        have hρZ : ρ ∈ Z := by_contra fun h ↦
          Finset.notMem_empty ρ (hemp ▸ Finset.mem_sdiff.mpr ⟨hρ, h⟩)
        simp [hv₀_Z ρ hρZ, hwZ ρ hρZ]
    · let t : ℝ := ((S \ Z).inf' hne fun ν ↦ v₀.1.ofLp ν) / M
      have ht_pos : 0 < t := div_pos ((Finset.lt_inf'_iff hne).mpr fun ν hν ↦ by
        simpa [v₀] using Finset.sum_pos' (fun r _ ↦
          (mem_toricStateCone_iff.mp (hF.le (hvPos_mem r))) ν (Finset.mem_sdiff.mp hν).1)
          ⟨⟨ν, hν⟩, Finset.mem_univ _, hvPos_gt ⟨ν, hν⟩⟩) hM_pos
      have hbd (ρ) (hρ : ρ ∈ S \ Z) : t * |w.1.ofLp ρ| ≤ v₀.1.ofLp ρ := by
        have hM_ge : |w.1.ofLp ρ| ≤ M := by
          linarith [Finset.single_le_sum (f := fun r ↦ |w.1.ofLp r|) (fun _ _ ↦ abs_nonneg _) hρ]
        exact ((mul_le_mul_of_nonneg_left hM_ge ht_pos.le).trans_eq
          (div_mul_cancel₀ _ hM_pos.ne')).trans (Finset.inf'_le _ hρ)
      refine ⟨t, ht_pos, ?_, ?_⟩ <;> refine mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_ <;>
        by_cases hρZ : ρ ∈ Z
      · simp [hv₀_Z ρ hρZ, hwZ ρ hρZ]
      · nlinarith [hbd ρ (Finset.mem_sdiff.mpr ⟨hρ, hρZ⟩), le_abs_self (w.1.ofLp ρ), ht_pos.le,
          show (v₀ - t • w).1.ofLp ρ = v₀.1.ofLp ρ - t * w.1.ofLp ρ from rfl]
      · simp [hv₀_Z ρ hρZ, hwZ ρ hρZ]
      · nlinarith [hbd ρ (Finset.mem_sdiff.mpr ⟨hρ, hρZ⟩), neg_le_abs (w.1.ofLp ρ), ht_pos.le,
          show (v₀ + t • w).1.ofLp ρ = v₀.1.ofLp ρ + t * w.1.ofLp ρ from rfl]
  have hF_eq : (F : Set (OneParamEuclidean Φ)) =
      (toricStateSubspace Φ Z : Set _) ∩ (toricStateCone Φ S : Set _) := Set.ext fun w ↦
    ⟨fun hwF ↦ ⟨mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2 w hwF,
      hF.le hwF⟩, fun ⟨hwZ, hwS⟩ ↦ by
      obtain ⟨t, ht, hs, -⟩ := hsmall w hwZ
      exact hF.mem_of_smul_add_mem hwS hs ht (by abel_nf; exact hv₀_F)⟩
  refine ⟨Z, Finset.filter_subset _ S, hF_eq, le_antisymm
    (Submodule.span_le.mpr fun w hwF ↦ ((Set.ext_iff.mp hF_eq w).mp hwF).1) fun w hwZ ↦ ?_⟩
  obtain ⟨t, ht, -, hadd⟩ := hsmall w hwZ
  have hadd_F : v₀ + t • w ∈ F := (Set.ext_iff.mp hF_eq _).mpr
    ⟨Submodule.add_mem _ (mem_toricStateSubspace_iff.mpr hv₀_Z) (Submodule.smul_mem _ t hwZ), hadd⟩
  rw [show w = t⁻¹ • ((v₀ + t • w) - v₀) by rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']]
  exact Submodule.smul_mem _ t⁻¹ (Submodule.sub_mem _ (Submodule.subset_span hadd_F)
    (Submodule.subset_span hv₀_F))
/-- Corollary of Fact 5.1: `toricCandidateFinset Φ D S` coincides with `coneMinCandidates`. -/
theorem coe_toricCandidateFinset_eq_coneMinCandidates (Φ : Fan i) (D : PicardReal Φ)
    (S : Finset Φ.Ray) : (toricCandidateFinset Φ D S : Set (OneParamEuclidean Φ)) =
      (coneMinCandidates (picardRealFunctional Φ D) (toricStateCone Φ S)
        (fg_toricStateCone Φ S) : Set (OneParamEuclidean Φ)) := by
  ext v; rw [Finset.mem_coe, mem_toricCandidateFinset_iff, coe_coneMinCandidates,
    Set.mem_ofPred_eq, ← picardRieszDual_def]
  refine ⟨fun ⟨Z, hZS, hZ, hvS⟩ ↦ ?_, fun ⟨F, hF, hFv, hvS⟩ ↦ ?_⟩
  · let FZ := toricStateCone Φ S ⊓ PointedCone.ofSubmodule (toricStateSubspace Φ Z)
    have hle : Submodule.span ℝ (FZ : Set (OneParamEuclidean Φ)) ≤ toricStateSubspace Φ Z :=
      Submodule.span_le.mpr fun _ hu ↦ (Submodule.mem_inf.mp hu).2
    refine ⟨FZ, isFaceOf_toricStateCone_inf_toricStateSubspace Φ hZS, ?_, hvS⟩
    rw [← map_neg, ← orthProj_of_le hle (-picardRieszDual Φ D), map_neg, hZ,
      orthProj_eq_self_iff.mpr (Submodule.subset_span
        (Submodule.mem_inf.mpr ⟨hvS, hZ ▸ Submodule.neg_mem _ (orthProj_mem _ _)⟩))]
  · obtain ⟨Z, hZS, -, hspan⟩ := fact_subspace_spanned_by_a_face Φ S hF
    exact ⟨Z, hZS, by rw [← hspan, hFv], hvS⟩
theorem toricCandidateFinset_eq_coneMinCandidates (Φ : Fan i) (D : PicardReal Φ)
    (S : Finset Φ.Ray) : toricCandidateFinset Φ D S =
      coneMinCandidates (picardRealFunctional Φ D) (toricStateCone Φ S) (fg_toricStateCone Φ S) :=
  Finset.coe_injective (coe_toricCandidateFinset_eq_coneMinCandidates Φ D S)
end ToricStateConesAndFaces

/-! ### 3. Isomorphism of Picard Spaces and Ample Cones Under Ample Equivalence (§5.5.1) -/

section AmplyEquivalentCones
variable {N₁ V₁ N₂ V₂ : Type*}
  [AddCommGroup N₁] [AddCommGroup V₁] [Module ℝ V₁] {i₁ : N₁ →+ V₁}
  [AddCommGroup N₂] [AddCommGroup V₂] [Module ℝ V₂] {i₂ : N₂ →+ V₂} {Φ₁ : Fan i₁} {Φ₂ : Fan i₂}

/-- Linear isometry equivalence `φ : OneParamEuclidean Φ₁ ≃ₗᵢ[ℝ] OneParamEuclidean Φ₂`. -/
noncomputable def amplyEquivOneParamLinearIsometryEquiv {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) : OneParamEuclidean Φ₁ ≃ₗᵢ[ℝ] OneParamEuclidean Φ₂ :=
  let eLin : OneParamEuclidean Φ₁ ≃ₗ[ℝ] OneParamEuclidean Φ₂ :=
    (oneParamRealEquivEuclidean Φ₁).symm.trans
      ((amplyEquivOneParamRealIso hΨ).trans (oneParamRealEquivEuclidean Φ₂))
  { eLin with
    norm_map' := fun v ↦ by
      have hcoord (ν : Φ₂.Ray) : (eLin v).1.ofLp ν = v.1.ofLp (Ψ.symm ν) := by
        dsimp [eLin]; rw [coe_oneParamRealEquivEuclidean, oneParamRealToEuclidean_ofLp,
          oneParamToRayReal_amplyEquivOneParamRealIso, Finsupp.equivMapDomain_apply,
          oneParamToRayReal_oneParamRealEquivEuclidean_symm]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [oneParamEuclidean_norm_sq_eq_sum, oneParamEuclidean_norm_sq_eq_sum]
      simp_rw [hcoord]; exact Ψ.symm.sum_comp (fun ρ : Φ₁.Ray ↦ (v.1.ofLp ρ) ^ 2) }
@[simp, grind =] theorem amplyEquivOneParamLinearIsometryEquiv_ofLp_symm {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (v : OneParamEuclidean Φ₁) (ν : Φ₂.Ray) :
    (amplyEquivOneParamLinearIsometryEquiv hΨ v).1.ofLp ν = v.1.ofLp (Ψ.symm ν) := by
  change (oneParamRealEquivEuclidean Φ₂
    (amplyEquivOneParamRealIso hΨ ((oneParamRealEquivEuclidean Φ₁).symm v))).1.ofLp ν = _
  simp [oneParamToRayReal_amplyEquivOneParamRealIso]
theorem amplyEquivOneParamLinearIsometryEquiv_ofLp_psi {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (v : OneParamEuclidean Φ₁) (ρ : Φ₁.Ray) :
    (amplyEquivOneParamLinearIsometryEquiv hΨ v).1.ofLp (Ψ ρ) = v.1.ofLp ρ := by
  rw [amplyEquivOneParamLinearIsometryEquiv_ofLp_symm, Equiv.symm_apply_apply]
@[simp, grind =] theorem amplyEquivOneParamLinearIsometryEquiv_oneParamRealEquivEuclidean
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℝ ⊗[ℤ] OneParamSubgroup Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ (oneParamRealEquivEuclidean Φ₁ x) =
      oneParamRealEquivEuclidean Φ₂ (amplyEquivOneParamRealIso hΨ x) :=
  oneParamEuclidean_ext fun _ ↦ by simp [oneParamToRayReal_amplyEquivOneParamRealIso]
@[simp, grind =] theorem amplyEquivOneParamLinearIsometryEquiv_oneParamRatToEuclidean
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ (oneParamRatToEuclidean Φ₁ x) =
      oneParamRatToEuclidean Φ₂ (amplyEquivOneParamRatIso hΨ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [map_smul, oneParamToEuclidean_def] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp, grind =] theorem amplyEquivOneParamLinearIsometryEquiv_oneParamToEuclidean
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (lam : OneParamSubgroup Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ (oneParamToEuclidean Φ₁ lam) =
      oneParamToEuclidean Φ₂ (amplyEquivOneParamAddEquiv hΨ lam) :=
  oneParamEuclidean_ext fun _ ↦ by simp [oneParamToRayDivisor_amplyEquivOneParamAddEquiv]
@[simp] theorem amplyEquivOneParamLinearIsometryEquiv_symm {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivOneParamLinearIsometryEquiv hΨ).symm =
      amplyEquivOneParamLinearIsometryEquiv hΨ.symm := by
  ext v ρ
  have h := amplyEquivOneParamLinearIsometryEquiv_ofLp_psi hΨ
    ((amplyEquivOneParamLinearIsometryEquiv hΨ).symm v) ρ
  rw [LinearIsometryEquiv.apply_symm_apply] at h; exact h.symm.trans (by simp)
theorem IsAmplyEquivalentVia.mem_unstableStateFinset_map_iff {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (S : Finset Φ₁.Ray) :
    S.map Ψ.toEmbedding ∈ unstableStateFinset Φ₂ ↔ S ∈ unstableStateFinset Φ₁ := by
  rw [mem_unstableStateFinset_iff, mem_unstableStateFinset_iff]
  refine ⟨fun ⟨C₂, hC₂, hdisj⟩ ↦ ⟨C₂.map Ψ.symm.toEmbedding, (hΨ.isPrimitiveCollection_map_iff _).mp
      (by rwa [show (C₂.map Ψ.symm.toEmbedding).map Ψ.toEmbedding = C₂ by ext; simp]),
      Finset.disjoint_left.mpr fun ρ hρS hρC ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_map_of_mem _ hρS) (by simpa using hρC)⟩,
    fun ⟨C₁, hC₁, hdisj⟩ ↦ ⟨C₁.map Ψ.toEmbedding, (hΨ.isPrimitiveCollection_map_iff C₁).mpr hC₁,
      (Finset.disjoint_map Ψ.toEmbedding).mpr hdisj⟩⟩
theorem amplyEquivOneParamLinearIsometryEquiv_mem_toricStateCone_iff {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (S : Finset Φ₁.Ray) (v : OneParamEuclidean Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ v ∈ toricStateCone Φ₂ (S.map Ψ.toEmbedding) ↔
      v ∈ toricStateCone Φ₁ S := by
  rw [mem_toricStateCone_iff, mem_toricStateCone_iff]
  exact ⟨fun h ρ hρ ↦ by simpa using h (Ψ ρ) (Finset.mem_map_of_mem _ hρ), fun h ν hν ↦ by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hν; simpa using h ρ hρ⟩
theorem amplyEquivOneParamLinearIsometryEquiv_mem_toricStateSubspace_iff
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (Z : Finset Φ₁.Ray)
    (v : OneParamEuclidean Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ v ∈ toricStateSubspace Φ₂ (Z.map Ψ.toEmbedding) ↔
      v ∈ toricStateSubspace Φ₁ Z := by
  rw [mem_toricStateSubspace_iff, mem_toricStateSubspace_iff]
  exact ⟨fun h ρ hρ ↦ by simpa using h (Ψ ρ) (Finset.mem_map_of_mem _ hρ), fun h ν hν ↦ by
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hν; simpa using h ρ hρ⟩
theorem amplyEquivOneParamLinearIsometryEquiv_orthProj_toricStateSubspace {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (Z : Finset Φ₁.Ray) (v : OneParamEuclidean Φ₁) :
    amplyEquivOneParamLinearIsometryEquiv hΨ (orthProj (toricStateSubspace Φ₁ Z) v) =
      orthProj (toricStateSubspace Φ₂ (Z.map Ψ.toEmbedding))
        (amplyEquivOneParamLinearIsometryEquiv hΨ v) := by
  let φ := amplyEquivOneParamLinearIsometryEquiv hΨ; rw [eq_orthProj_iff]
  refine ⟨(amplyEquivOneParamLinearIsometryEquiv_mem_toricStateSubspace_iff hΨ Z _).mpr
    (orthProj_mem _ v), fun w hw ↦ ?_⟩
  have hw' : φ.symm w ∈ toricStateSubspace Φ₁ Z :=
    (amplyEquivOneParamLinearIsometryEquiv_mem_toricStateSubspace_iff hΨ Z _).mp
      (by simpa [φ] using hw)
  rw [← φ.apply_symm_apply w, ← φ.map_sub, φ.inner_map_map]
  exact inner_sub_orthProj_eq_zero _ v hw'
theorem isPerfPair_ratDiagPairing (Φ : Fan i₁) :
    (scalarDiagPairing ℚ Φ.ToricClassGroup).IsPerfPair :=
  have := module_finite_toricClassGroup Φ
  (isPerfPair_iff_bijective _).mpr (scalarDiagPairingEquivDualLeft ℚ Φ.ToricClassGroup).bijective
theorem isPerfPair_realDiagPairing (Φ : Fan i₁) :
    (scalarDiagPairing ℝ Φ.ToricClassGroup).IsPerfPair :=
  have := module_finite_toricClassGroup Φ
  (isPerfPair_iff_bijective _).mpr (scalarDiagPairingEquivDualLeft ℝ Φ.ToricClassGroup).bijective
/-- Dual `ℚ`-linear isomorphism `φ^* : Cl(X_{Φ₂})_ℚ ≃ₗ[ℚ] Cl(X_{Φ₁})_ℚ`. -/
noncomputable def amplyEquivClassRatIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (ℚ ⊗[ℤ] Φ₂.ToricClassGroup) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Φ₁.ToricClassGroup) :=
  pairingAdjointEquiv (isPerfPair_ratDiagPairing Φ₁) (isPerfPair_ratDiagPairing Φ₂)
    (amplyEquivOneParamRatIso hΨ)
@[simp, grind =] theorem scalarDiagPairing_amplyEquivClassRatIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (c : ℚ ⊗[ℤ] Φ₂.ToricClassGroup)
    (x : ℚ ⊗[ℤ] OneParamSubgroup Φ₁) :
    scalarDiagPairing ℚ Φ₁.ToricClassGroup (amplyEquivClassRatIso hΨ c) x =
      scalarDiagPairing ℚ Φ₂.ToricClassGroup c (amplyEquivOneParamRatIso hΨ x) :=
  pairingAdjointEquiv_apply _ _ _ c x
@[simp, grind =] theorem amplyEquivClassRatIso_tmul_primeDivisor {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (q : ℚ) (ρ : Φ₁.Ray) :
    amplyEquivClassRatIso hΨ (q ⊗ₜ[ℤ] Φ₂.toToricClassGroup (Φ₂.primeDivisor (Ψ ρ))) =
      q ⊗ₜ[ℤ] Φ₁.toToricClassGroup (Φ₁.primeDivisor ρ) := by
  apply (isPerfPair_ratDiagPairing Φ₁).bijective_left.injective
  refine LinearMap.ext fun x ↦ ?_; rw [scalarDiagPairing_amplyEquivClassRatIso]
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [diagPairing_apply, ← oneParamToRayDivisor_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp] theorem amplyEquivClassRatIso_symm {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivClassRatIso hΨ).symm = amplyEquivClassRatIso hΨ.symm := by
  simp only [amplyEquivClassRatIso, pairingAdjointEquiv_symm, amplyEquivOneParamRatIso_symm]
/-- Dual `ℝ`-linear isomorphism `φ^* : Cl(X_{Φ₂})_ℝ ≃ₗ[ℝ] Cl(X_{Φ₁})_ℝ`. -/
noncomputable def amplyEquivClassRealIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (ℝ ⊗[ℤ] Φ₂.ToricClassGroup) ≃ₗ[ℝ] (ℝ ⊗[ℤ] Φ₁.ToricClassGroup) :=
  pairingAdjointEquiv (isPerfPair_realDiagPairing Φ₁) (isPerfPair_realDiagPairing Φ₂)
    (amplyEquivOneParamRealIso hΨ)
@[simp, grind =] theorem scalarDiagPairing_amplyEquivClassRealIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (c : ℝ ⊗[ℤ] Φ₂.ToricClassGroup)
    (x : ℝ ⊗[ℤ] OneParamSubgroup Φ₁) :
    scalarDiagPairing ℝ Φ₁.ToricClassGroup (amplyEquivClassRealIso hΨ c) x =
      scalarDiagPairing ℝ Φ₂.ToricClassGroup c (amplyEquivOneParamRealIso hΨ x) :=
  pairingAdjointEquiv_apply _ _ _ c x
@[simp, grind =] theorem amplyEquivClassRealIso_tmul_primeDivisor {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (r : ℝ) (ρ : Φ₁.Ray) :
    amplyEquivClassRealIso hΨ (r ⊗ₜ[ℤ] Φ₂.toToricClassGroup (Φ₂.primeDivisor (Ψ ρ))) =
      r ⊗ₜ[ℤ] Φ₁.toToricClassGroup (Φ₁.primeDivisor ρ) := by
  apply (isPerfPair_realDiagPairing Φ₁).bijective_left.injective
  refine LinearMap.ext fun x ↦ ?_; rw [scalarDiagPairing_amplyEquivClassRealIso]
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [diagPairing_apply, ← oneParamToRayDivisor_apply]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
@[simp, grind =] theorem classRealFunctional_amplyEquivClassRealIso {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (c : ℝ ⊗[ℤ] Φ₂.ToricClassGroup) (v : OneParamEuclidean Φ₁) :
    classRealFunctional Φ₁ (amplyEquivClassRealIso hΨ c) v =
      classRealFunctional Φ₂ c (amplyEquivOneParamLinearIsometryEquiv hΨ v) := by
  obtain ⟨x, rfl⟩ := (oneParamRealEquivEuclidean Φ₁).surjective v
  rw [amplyEquivOneParamLinearIsometryEquiv_oneParamRealEquivEuclidean, classRealFunctional_def,
    classRealFunctional_def, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    scalarDiagPairing_amplyEquivClassRealIso]
/-- `ℚ`-linear inclusion `PicardRat Φ →ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup)`. -/
noncomputable def picardToClassRat (Φ : Fan i₁) : PicardRat Φ →ₗ[ℚ] (ℚ ⊗[ℤ] Φ.ToricClassGroup) :=
  Φ.picardToClassGroupHom.toIntLinearMap.baseChange ℚ
@[simp, grind =] theorem picardToClassRat_tmul (Φ : Fan i₁) (q : ℚ) (p : Φ.ToricPicardGroup) :
    picardToClassRat Φ (q ⊗ₜ[ℤ] p) = q ⊗ₜ[ℤ] Φ.picardToClassGroupHom p := by rfl
theorem picardToClassRat_injective (Φ : Fan i₁) : Function.Injective (picardToClassRat Φ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ Φ.picardToClassGroupHom_injective
theorem picardToClassReal_injective (Φ : Fan i₁) : Function.Injective (picardToClassReal Φ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ Φ.picardToClassGroupHom_injective
/-- Canonical `ℚ`-linear scalar-extension map `PicardRat Φ →ₗ[ℚ] PicardReal Φ`. -/
noncomputable def picardRatToReal (Φ : Fan i₁) : PicardRat Φ →ₗ[ℚ] PicardReal Φ :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ
    Φ.ToricPicardGroup).toLinearMap.restrictScalars ℚ ∘ₗ
    TensorProduct.mk ℚ ℝ (PicardRat Φ) 1
@[simp, grind =] theorem picardRatToReal_tmul (Φ : Fan i₁) (q : ℚ) (p : Φ.ToricPicardGroup) :
    picardRatToReal Φ (q ⊗ₜ[ℤ] p) = (q : ℝ) • picardToReal Φ p := by
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ Φ.ToricPicardGroup)
    ((1 : ℝ) ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] p)) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Rat.smul_one_eq_cast,
    picardToReal_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
/-- **The rational ample cone** `Amp(X_Φ)_ℚ ⊆ PicardRat Φ`. -/
noncomputable def ampleConeRat (Φ : Fan i₁) : Set (PicardRat Φ) := picardRatToReal Φ ⁻¹' ampleCone Φ
@[simp, grind =] theorem mem_ampleConeRat_iff {Φ : Fan i₁} {D : PicardRat Φ} :
    D ∈ ampleConeRat Φ ↔ picardRatToReal Φ D ∈ ampleCone Φ := Iff.rfl
private theorem exists_pos_nat_smul_eq_tmul {A : Type*} [AddCommGroup A] (x : ℚ ⊗[ℤ] A) :
    ∃ (k : ℕ) (a : A), 0 < k ∧ (k : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] a := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.num • a, q.den_pos, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm (q.den : ℚ), q.mul_den_eq_num,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  | add _ _ h₁ h₂ =>
    obtain ⟨k₁, a₁, hk₁, hx₁⟩ := h₁; obtain ⟨k₂, a₂, hk₂, hx₂⟩ := h₂
    refine ⟨k₁ * k₂, (k₂ : ℤ) • a₁ + (k₁ : ℤ) • a₂, Nat.mul_pos hk₁ hk₂, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_comm (k₁ : ℚ), mul_smul, hx₁, mul_comm (k₂ : ℚ), mul_smul,
      hx₂, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Int.cast_natCast]
theorem ampleConeRat_eq_convexConeHull_ample {Φ : Fan i₁} (hproj : IsProjectiveToricFan Φ) :
    ampleConeRat Φ = (ConvexCone.hull ℚ ((fun p ↦ (1 : ℚ) ⊗ₜ[ℤ] p) ''
      {p : Φ.ToricPicardGroup | IsAmplePicardClass Φ p}) : Set (PicardRat Φ)) := by
  have hamp_smul {c : ℝ} (hc : 0 < c) {y : PicardReal Φ} (hy : y ∈ ampleCone Φ) :
      c • y ∈ ampleCone Φ := by
    rw [ampleCone_eq_convexConeHull_ample hproj] at hy ⊢; exact (ConvexCone.hull ℝ _).smul_mem hc hy
  refine Set.Subset.antisymm (fun D hD ↦ ?_) ?_
  · obtain ⟨k, p, hk, hkD⟩ := exists_pos_nat_smul_eq_tmul D
    have hp_amp : IsAmplePicardClass Φ p := by
      rw [isAmplePicardClass_iff_mem_ampleCone hproj]
      have hreal := congrArg (picardRatToReal Φ) hkD
      rw [map_smul, picardRatToReal_tmul, Rat.cast_one, one_smul] at hreal
      exact hreal ▸ hamp_smul (Nat.cast_pos.mpr hk) hD
    rw [show D = (k : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] p) by
      rw [← hkD, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hk.ne')]]
    exact (ConvexCone.hull ℚ _).smul_mem (inv_pos.mpr (Nat.cast_pos.mpr hk))
      (ConvexCone.subset_hull ⟨p, hp_amp, rfl⟩)
  · let C_rat : ConvexCone ℚ (PicardRat Φ) :=
      { carrier := ampleConeRat Φ
        smul_mem' := fun c hc x hx ↦ by
          change picardRatToReal Φ (c • x) ∈ ampleCone Φ
          rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]; exact hamp_smul (Rat.cast_pos.mpr hc) hx
        add_mem' := fun x hx y hy ↦ by
          change picardRatToReal Φ (x + y) ∈ ampleCone Φ
          rw [map_add, ampleCone_eq_convexConeHull_ample hproj]
          exact (ConvexCone.hull ℝ _).add_mem ((ampleCone_eq_convexConeHull_ample hproj).subset hx)
            ((ampleCone_eq_convexConeHull_ample hproj).subset hy) }
    exact ConvexCone.hull_min (C := C_rat) fun x ⟨p, hp, hx⟩ ↦ by
      subst hx; change picardRatToReal Φ ((1 : ℚ) ⊗ₜ[ℤ] p) ∈ ampleCone Φ
      simpa using (isAmplePicardClass_iff_mem_ampleCone hproj p).mp hp
private theorem exists_pos_nat_mul_ratFunctional {N : Type*} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (ℓ : (ℚ ⊗[ℤ] N) →ₗ[ℚ] ℚ) :
    ∃ (k : ℕ) (m : N →+ ℤ), 0 < k ∧ ∀ n : N, (m n : ℚ) = (k : ℚ) * ℓ ((1 : ℚ) ⊗ₜ[ℤ] n) := by
  let b := Module.Free.chooseBasis ℤ N; let κ := Module.Free.ChooseBasisIndex ℤ N
  let _ := Fintype.ofFinite κ; let q : κ → ℚ := fun j ↦ ℓ ((1 : ℚ) ⊗ₜ[ℤ] b j)
  let k : ℕ := ∏ j : κ, (q j).den; let a : κ → ℤ := fun j ↦ (q j).num * Int.ofNat (k / (q j).den)
  have ha (j : κ) : (k : ℚ) * q j = (a j : ℚ) := by
    have hmul : ((k / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    rw [← hmul, mul_assoc, mul_comm ((q j).den : ℚ), (q j).mul_den_eq_num, mul_comm]; dsimp [a]
    rw [Int.cast_mul]; rfl
  refine ⟨k, (b.constr ℤ a).toAddMonoidHom, Finset.prod_pos fun j _ ↦ (q j).den_pos, fun n ↦ ?_⟩
  change ((b.constr ℤ a) n : ℚ) = _; conv_lhs => rw [← b.sum_repr n]
  conv_rhs => rw [← b.sum_repr n]
  rw [map_sum, Int.cast_sum, TensorProduct.tmul_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_zsmul, smul_eq_mul, Int.cast_mul, b.constr_basis ℤ a j, ← ha j,
      TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul]; ring
private theorem exists_pullback_supportFunction_of_amplyEquiv (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (ψ₂ : Φ₂.SupportFunction) : ∃ (K : ℕ) (ψ₁ : Φ₁.SupportFunction), 0 < K ∧
      amplyEquivClassRatIso hΨ
          ((1 : ℚ) ⊗ₜ[ℤ] Φ₂.picardToClassGroupHom (Φ₂.toToricPicardGroup ψ₂)) =
        (K : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.picardToClassGroupHom (Φ₁.toToricPicardGroup ψ₁)) ∧
      (IsNefPicardClass Φ₂ (Φ₂.toToricPicardGroup ψ₂) →
        IsNefPicardClass Φ₁ (Φ₁.toToricPicardGroup ψ₁)) ∧
      (IsAmplePicardClass Φ₂ (Φ₂.toToricPicardGroup ψ₂) →
        IsAmplePicardClass Φ₁ (Φ₁.toToricPicardGroup ψ₁)) := by
  classical
  let _ := Φ₁.lattice.free; let _ := Φ₁.lattice.finite; let _ := Fintype.ofFinite Φ₁.cones
  let d₂ := Φ₂.divisorOfSupportFunction ψ₂; let d₁ := d₂.equivMapDomain Ψ.symm
  have hd₁_ρ (ρ : Φ₁.Ray) : d₁ ρ = d₂ (Ψ ρ) := by simp [d₁]
  let m₂Of (σ : Φ₁.cones) : N₂ →+ ℤ := if hmax : Maximal (· ∈ Φ₁.cones) σ.1 then
    coneCharacterHom Φ₂ (amplyEquivConeOrderIso h₁ h₂ hΨ σ).2 (isComplete_span_eq_top_of_maximal
      h₂ ((maximal_amplyEquivConeOrderIso_iff h₁ h₂ hΨ σ).mpr hmax)) ψ₂ else 0
  let ℓOf (σ : Φ₁.cones) : (ℚ ⊗[ℤ] N₁) →ₗ[ℚ] ℚ := (LinearMap.liftBaseChange ℚ
    ((Algebra.ofId ℤ ℚ).toLinearMap.comp (m₂Of σ).toIntLinearMap)).comp
      (amplyEquivRatLatticeIso h₁ h₂ hΨ).toLinearMap
  choose kOf m₁Of hkOf hm₁Of using fun σ : Φ₁.cones ↦ exists_pos_nat_mul_ratFunctional (ℓOf σ)
  let K : ℕ := ∏ σ : Φ₁.cones, kOf σ; have hK_pos : 0 < K := Finset.prod_pos fun σ _ ↦ hkOf σ
  let MOf (σ : Φ₁.cones) : N₁ →+ ℤ := (K / kOf σ) • m₁Of σ
  have hMOf_ray (σ : Φ₁.cones) (ρ : Φ₁.Ray) :
      MOf σ (Φ₁.rayGenerator ρ) = (K : ℤ) * m₂Of σ (Φ₂.rayGenerator (Ψ ρ)) := by
    have hdiv : ((K / kOf σ : ℕ) : ℚ) * (kOf σ : ℚ) = (K : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
    exact_mod_cast show (((K / kOf σ) • m₁Of σ (Φ₁.rayGenerator ρ) : ℤ) : ℚ) =
        (K : ℚ) * (m₂Of σ (Φ₂.rayGenerator (Ψ ρ)) : ℚ) by
      rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hm₁Of σ, ← mul_assoc, hdiv]; simp [ℓOf]
  have hm₂_val {σ₁ : PointedCone ℝ V₁} (hσ₁ : Maximal (· ∈ Φ₁.cones) σ₁) : m₂Of ⟨σ₁, hσ₁.prop⟩ =
      coneCharacterHom Φ₂ (amplyEquivConeOrderIso h₁ h₂ hΨ ⟨σ₁, hσ₁.prop⟩).2
        (isComplete_span_eq_top_of_maximal h₂
          ((maximal_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ⟨σ₁, hσ₁.prop⟩).mpr hσ₁)) ψ₂ := by
    dsimp only [m₂Of]; split_ifs; · rfl
  have hMOf_le {σ₁ : PointedCone ℝ V₁} (hσ₁ : Maximal (· ∈ Φ₁.cones) σ₁) {ρ : Φ₁.Ray}
      (hρ : ρ.toCone.1 ≤ σ₁) : MOf ⟨σ₁, hσ₁.prop⟩ (Φ₁.rayGenerator ρ) = -(K • d₁) ρ := by
    rw [hMOf_ray, hm₂_val hσ₁, coneCharacterHom_rayGenerator Φ₂ _ _ ψ₂
        ((toCone_psi_le_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ρ ⟨σ₁, hσ₁.prop⟩).mpr hρ),
      Finsupp.smul_apply, nsmul_eq_mul, hd₁_ρ, mul_neg]
  obtain ⟨ψ₁, hψ₁⟩ : K • d₁ ∈ Φ₁.divisorOfSupportFunction.range := by
    rw [mem_range_divisorOfSupportFunction_iff_maximal]
    exact fun σ₁ hσ₁ ↦ ⟨MOf ⟨σ₁, hσ₁.prop⟩, fun ρ hρ ↦ hMOf_le hσ₁ hρ⟩
  have hcone_eq {σ₁ : PointedCone ℝ V₁} (hσ₁ : Maximal (· ∈ Φ₁.cones) σ₁) :
      coneCharacterHom Φ₁ hσ₁.prop (isComplete_span_eq_top_of_maximal h₁ hσ₁) ψ₁ =
        MOf ⟨σ₁, hσ₁.prop⟩ :=
    eq_of_rayGenerator_eq_of_span_eq_top hσ₁.prop (isComplete_span_eq_top_of_maximal h₁ hσ₁)
      fun ρ hρ ↦ by rw [coneCharacterHom_rayGenerator Φ₁ hσ₁.prop _ ψ₁ hρ, hψ₁, hMOf_le hσ₁ hρ]
  have hclass_d₂ : amplyEquivClassRatIso hΨ ((1 : ℚ) ⊗ₜ[ℤ] Φ₂.toToricClassGroup d₂) =
      (1 : ℚ) ⊗ₜ[ℤ] Φ₁.toToricClassGroup d₁ := by
    have hd₂_sum : d₂ = ∑ ρ : Φ₁.Ray, d₂ (Ψ ρ) • Φ₂.primeDivisor (Ψ ρ) := by
      ext ν; simp [Fan.primeDivisor_def, Finsupp.single_apply, ← Equiv.eq_symm_apply]
    have hd₁_sum : d₁ = ∑ ρ : Φ₁.Ray, d₂ (Ψ ρ) • Φ₁.primeDivisor ρ := by
      ext ρ; simp [d₁, Fan.primeDivisor_def, Finsupp.single_apply]
    rw [hd₂_sum, map_sum, TensorProduct.tmul_sum, map_sum, hd₁_sum, map_sum,
      TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by simp
  refine ⟨K, ψ₁, hK_pos, ?_, ?_, ?_⟩
  · rw [Φ₂.picardToClassGroupHom_toToricPicardGroup, Φ₁.picardToClassGroupHom_toToricPicardGroup,
      hψ₁, map_nsmul, ← natCast_zsmul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
      Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hK_pos.ne')]; exact hclass_d₂
  · rw [isNefPicardClass_iff_forall_wallFunctionalInt h₂,
      isNefPicardClass_iff_forall_wallFunctionalInt h₁]
    intro hnef σ₁ hσ₁ ρ
    rw [wallFunctionalInt_toToricPicardGroup, hcone_eq hσ₁, hψ₁, hMOf_ray, hm₂_val hσ₁,
      Finsupp.smul_apply, nsmul_eq_mul, hd₁_ρ, ← mul_add, ← wallFunctionalInt_toToricPicardGroup]
    exact mul_nonneg (Nat.cast_nonneg K)
      (hnef _ ((maximal_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ⟨σ₁, hσ₁.prop⟩).mpr hσ₁) (Ψ ρ))
  · rw [isAmplePicardClass_iff_forall_maximal_of_isComplete h₂,
      isAmplePicardClass_iff_forall_maximal_of_isComplete h₁]
    intro hamp σ₁ hσ₁ m hm ρ hρ
    have hm_eq : m = MOf ⟨σ₁, hσ₁.prop⟩ := eq_of_rayGenerator_eq_of_span_eq_top hσ₁.prop
      (isComplete_span_eq_top_of_maximal h₁ hσ₁) fun ν hν ↦ by
        rw [← hcone_eq hσ₁, coneCharacterHom_rayGenerator Φ₁ hσ₁.prop _ ψ₁ hν, hm ν hν]
    subst hm_eq; rw [hψ₁, hMOf_ray, Finsupp.smul_apply, nsmul_eq_mul]
    have hlt := hamp _ ((maximal_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ⟨σ₁, hσ₁.prop⟩).mpr hσ₁)
      (m₂Of ⟨σ₁, hσ₁.prop⟩) (fun ν hν ↦ by
        rw [hm₂_val hσ₁]; exact coneCharacterHom_rayGenerator Φ₂ _ _ ψ₂ hν) (Ψ ρ)
      fun hle ↦ hρ ((toCone_psi_le_amplyEquivConeOrderIso_iff h₁ h₂ hΨ ρ ⟨σ₁, hσ₁.prop⟩).mp hle)
    rw [hd₁_ρ, neg_mul_eq_mul_neg]; exact mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hK_pos)
private theorem isProjectiveToricFan_of_amplyEquiv (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) (hp : IsProjectiveToricFan Φ₂) :
    IsProjectiveToricFan Φ₁ := by
  obtain ⟨p₂, hp₂⟩ := hp.exists_ample; rw [isAmplePicardClass_def] at hp₂
  obtain ⟨ψ₂, rfl, hψ₂⟩ := hp₂
  obtain ⟨_, ψ₁, -, -, -, hamp⟩ := exists_pullback_supportFunction_of_amplyEquiv h₁ h₂ hΨ ψ₂
  exact (isProjectiveToricFan_iff Φ₁).mpr ⟨h₁, Φ₁.toToricPicardGroup ψ₁,
    hamp ((isAmplePicardClass_toToricPicardGroup Φ₂ ψ₂).mpr hψ₂)⟩
theorem IsAmplyEquivalentVia.isProjectiveToricFan_iff (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    IsProjectiveToricFan Φ₁ ↔ IsProjectiveToricFan Φ₂ :=
  ⟨isProjectiveToricFan_of_amplyEquiv h₂ h₁ hΨ.symm, isProjectiveToricFan_of_amplyEquiv h₁ h₂ hΨ⟩
private theorem amplyEquivClassRatIso_mem_range_picardToClassRat (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardRat Φ₂) :
    amplyEquivClassRatIso hΨ (picardToClassRat Φ₂ D) ∈ LinearMap.range (picardToClassRat Φ₁) := by
  induction D using TensorProduct.inductionOn with
  | tmul q p₂ =>
    obtain ⟨ψ₂, rfl⟩ := Φ₂.toToricPicardGroup_surjective p₂
    obtain ⟨K, ψ₁, -, hclass, -, -⟩ := exists_pullback_supportFunction_of_amplyEquiv h₁ h₂ hΨ ψ₂
    refine ⟨(q * (K : ℚ)⁻¹) • ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.toToricPicardGroup ψ₁), ?_⟩
    rw [show q ⊗ₜ[ℤ] Φ₂.toToricPicardGroup ψ₂ = q • ((1 : ℚ) ⊗ₜ[ℤ] Φ₂.toToricPicardGroup ψ₂)
        by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, picardToClassRat_tmul, map_smul, picardToClassRat_tmul, map_smul, hclass,
      ← mul_smul, mul_comm q, mul_smul]
  | add _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
/-- Restriction of `amplyEquivClassRatIso hΨ` to `PicardRat Φ₂ ≃ₗ[ℚ] PicardRat Φ₁`. -/
noncomputable def amplyEquivPicardRatIso (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    PicardRat Φ₂ ≃ₗ[ℚ] PicardRat Φ₁ := by
  let e₁ := LinearEquiv.ofInjective (picardToClassRat Φ₁) (picardToClassRat_injective Φ₁)
  let e₂ := LinearEquiv.ofInjective (picardToClassRat Φ₂) (picardToClassRat_injective Φ₂)
  let fwd := e₁.symm.toLinearMap.comp <|
    ((amplyEquivClassRatIso hΨ).toLinearMap.comp (picardToClassRat Φ₂)).codRestrict _
      (amplyEquivClassRatIso_mem_range_picardToClassRat h₁ h₂ hΨ)
  let bwd := e₂.symm.toLinearMap.comp <|
    ((amplyEquivClassRatIso hΨ.symm).toLinearMap.comp (picardToClassRat Φ₁)).codRestrict _
      (amplyEquivClassRatIso_mem_range_picardToClassRat h₂ h₁ hΨ.symm)
  have h₁' (z) : picardToClassRat Φ₁ (e₁.symm z) = z.1 :=
    congrArg Subtype.val (e₁.apply_symm_apply z)
  have h₂' (z) : picardToClassRat Φ₂ (e₂.symm z) = z.1 :=
    congrArg Subtype.val (e₂.apply_symm_apply z)
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · apply picardToClassRat_injective Φ₁; dsimp [fwd, bwd]
    rw [h₁', LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h₂',
      LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← amplyEquivClassRatIso_symm hΨ, LinearEquiv.apply_symm_apply]
  · apply picardToClassRat_injective Φ₂; dsimp [fwd, bwd]
    rw [h₂', LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h₁',
      LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← amplyEquivClassRatIso_symm hΨ, LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem picardToClassRat_amplyEquivPicardRatIso (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardRat Φ₂) : picardToClassRat Φ₁ (amplyEquivPicardRatIso h₁ h₂ hΨ D) =
      amplyEquivClassRatIso hΨ (picardToClassRat Φ₂ D) :=
  congrArg Subtype.val <| (LinearEquiv.ofInjective (picardToClassRat Φ₁)
    (picardToClassRat_injective Φ₁)).apply_symm_apply _
@[simp] theorem amplyEquivPicardRatIso_symm (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivPicardRatIso h₁ h₂ hΨ).symm = amplyEquivPicardRatIso h₂ h₁ hΨ.symm := by
  refine LinearEquiv.ext fun x ↦
    picardToClassRat_injective Φ₂ <| (amplyEquivClassRatIso hΨ).injective ?_
  rw [← picardToClassRat_amplyEquivPicardRatIso h₁ h₂ hΨ, LinearEquiv.apply_symm_apply,
    picardToClassRat_amplyEquivPicardRatIso h₂ h₁ hΨ.symm, ← amplyEquivClassRatIso_symm hΨ,
    LinearEquiv.apply_symm_apply]
/-- `ℝ`-linear extension `PicardReal Φ₂ ≃ₗ[ℝ] PicardReal Φ₁` of `amplyEquivPicardRatIso`. -/
noncomputable def amplyEquivPicardRealIso (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    PicardReal Φ₂ ≃ₗ[ℝ] PicardReal Φ₁ :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ Φ₂.ToricPicardGroup).symm.trans <|
    ((amplyEquivPicardRatIso h₁ h₂ hΨ).baseChange ℚ ℝ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ Φ₁.ToricPicardGroup)
@[simp, grind =] theorem amplyEquivPicardRealIso_picardRatToReal (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardRat Φ₂) : amplyEquivPicardRealIso h₁ h₂ hΨ (picardRatToReal Φ₂ D) =
      picardRatToReal Φ₁ (amplyEquivPicardRatIso h₁ h₂ hΨ D) := by
  dsimp [amplyEquivPicardRealIso, picardRatToReal]; simp
@[simp] theorem amplyEquivPicardRealIso_symm (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (amplyEquivPicardRealIso h₁ h₂ hΨ).symm = amplyEquivPicardRealIso h₂ h₁ hΨ.symm := by
  apply LinearEquiv.toLinearMap_injective; apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'; intro r p₂
  have hp : r ⊗ₜ[ℤ] p₂ = r • picardRatToReal Φ₁ ((1 : ℚ) ⊗ₜ[ℤ] p₂) := by
    simp [TensorProduct.smul_tmul']
  change (amplyEquivPicardRealIso h₁ h₂ hΨ).symm (r ⊗ₜ[ℤ] p₂) =
    amplyEquivPicardRealIso h₂ h₁ hΨ.symm (r ⊗ₜ[ℤ] p₂)
  rw [hp, map_smul, map_smul, amplyEquivPicardRealIso_picardRatToReal,
    ← amplyEquivPicardRatIso_symm h₁ h₂ hΨ]; apply (amplyEquivPicardRealIso h₁ h₂ hΨ).injective
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply,
    amplyEquivPicardRealIso_picardRatToReal, LinearEquiv.apply_symm_apply]
private theorem scalarDiagPairing_picardRatToReal (Φ : Fan i₁) (x : PicardRat Φ)
    (lam : OneParamSubgroup Φ) :
    scalarDiagPairing ℝ Φ.ToricClassGroup (picardToClassReal Φ (picardRatToReal Φ x))
        ((1 : ℝ) ⊗ₜ[ℤ] lam) =
      (scalarDiagPairing ℚ Φ.ToricClassGroup (picardToClassRat Φ x) ((1 : ℚ) ⊗ₜ[ℤ] lam) : ℝ) := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.smul_tmul'] | add _ _ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
@[simp, grind =] theorem picardToClassReal_amplyEquivPicardRealIso (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardReal Φ₂) : picardToClassReal Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) =
      amplyEquivClassRealIso hΨ (picardToClassReal Φ₂ D) := by
  induction D using TensorProduct.inductionOn with
  | tmul r p₂ =>
    rw [show r ⊗ₜ[ℤ] p₂ = r • picardRatToReal Φ₂ ((1 : ℚ) ⊗ₜ[ℤ] p₂) by
        simp [TensorProduct.smul_tmul'],
      map_smul, map_smul, map_smul, map_smul, amplyEquivPicardRealIso_picardRatToReal]
    congr 1; apply (isPerfPair_realDiagPairing Φ₁).bijective_left.injective
    apply LinearMap.restrictScalars_injective ℤ; apply TensorProduct.ext'; intro s lam
    have hs : s ⊗ₜ[ℤ] lam = s • ((1 : ℝ) ⊗ₜ[ℤ] lam) := by simp [TensorProduct.smul_tmul']
    change (scalarDiagPairing ℝ Φ₁.ToricClassGroup _) (s ⊗ₜ[ℤ] lam) =
      (scalarDiagPairing ℝ Φ₁.ToricClassGroup _) (s ⊗ₜ[ℤ] lam)
    rw [hs, map_smul, map_smul, scalarDiagPairing_picardRatToReal Φ₁,
      scalarDiagPairing_amplyEquivClassRealIso, amplyEquivOneParamRealIso_tmul,
      scalarDiagPairing_picardRatToReal Φ₂, picardToClassRat_amplyEquivPicardRatIso,
      scalarDiagPairing_amplyEquivClassRatIso, amplyEquivOneParamRatIso_tmul]
  | add _ _ hD₁ hD₂ => simp [map_add, hD₁, hD₂]
theorem picardRealFunctional_amplyEquivPicardRealIso (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardReal Φ₂) (v : OneParamEuclidean Φ₁) :
    picardRealFunctional Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D) v =
      picardRealFunctional Φ₂ D (amplyEquivOneParamLinearIsometryEquiv hΨ v) := by
  rw [picardRealFunctional_apply, picardToClassReal_amplyEquivPicardRealIso,
    classRealFunctional_amplyEquivClassRealIso, picardRealFunctional_apply]
@[simp, grind =] theorem amplyEquivOneParamLinearIsometryEquiv_picardRieszDual (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardReal Φ₂) :
    amplyEquivOneParamLinearIsometryEquiv hΨ
        (picardRieszDual Φ₁ (amplyEquivPicardRealIso h₁ h₂ hΨ D)) = picardRieszDual Φ₂ D := by
  rw [picardRieszDual_def Φ₂, eq_rieszDual_iff]; intro w
  let φ := amplyEquivOneParamLinearIsometryEquiv hΨ
  rw [← φ.apply_symm_apply w, φ.inner_map_map, inner_picardRieszDual_right,
    picardRealFunctional_amplyEquivPicardRealIso, φ.apply_symm_apply]
private theorem map_amplyEquivPicardRealIso_nefCone_le (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    PointedCone.map (amplyEquivPicardRealIso h₁ h₂ hΨ).toLinearMap (nefCone Φ₂) ≤ nefCone Φ₁ := by
  rw [nefCone_eq_hull_nef h₂, PointedCone.map, PointedCone.hull, Submodule.map_span,
    Submodule.span_le]; rintro _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩
  obtain ⟨ψ₂, rfl⟩ := Φ₂.toToricPicardGroup_surjective p₂
  obtain ⟨K, ψ₁, -, hclass, hnef, -⟩ := exists_pullback_supportFunction_of_amplyEquiv h₁ h₂ hΨ ψ₂
  have hrat : amplyEquivPicardRatIso h₁ h₂ hΨ ((1 : ℚ) ⊗ₜ[ℤ] Φ₂.toToricPicardGroup ψ₂) =
      (K : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] Φ₁.toToricPicardGroup ψ₁) :=
    picardToClassRat_injective Φ₁ <| by
      rw [picardToClassRat_amplyEquivPicardRatIso, picardToClassRat_tmul, map_smul,
        picardToClassRat_tmul, hclass]
  rw [show picardToReal Φ₂ (Φ₂.toToricPicardGroup ψ₂) =
      picardRatToReal Φ₂ ((1 : ℚ) ⊗ₜ[ℤ] Φ₂.toToricPicardGroup ψ₂) by simp]
  change amplyEquivPicardRealIso h₁ h₂ hΨ (picardRatToReal Φ₂ _) ∈ nefCone Φ₁
  rw [amplyEquivPicardRealIso_picardRatToReal, hrat, map_smul, picardRatToReal_tmul, Rat.cast_one,
    one_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
  exact PointedCone.smul_mem _ (inv_nonneg.mpr (Nat.cast_nonneg K))
    ((isNefPicardClass_iff_mem_nefCone h₁ _).mp (hnef hp₂))
theorem map_amplyEquivPicardRealIso_nefCone (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    PointedCone.map (amplyEquivPicardRealIso h₁ h₂ hΨ).toLinearMap (nefCone Φ₂) = nefCone Φ₁ := by
  refine le_antisymm (map_amplyEquivPicardRealIso_nefCone_le h₁ h₂ hΨ) ?_
  have hback : PointedCone.map (amplyEquivPicardRealIso h₁ h₂ hΨ).toLinearMap
      (PointedCone.map (amplyEquivPicardRealIso h₂ h₁ hΨ.symm).toLinearMap (nefCone Φ₁)) ≤
      PointedCone.map (amplyEquivPicardRealIso h₁ h₂ hΨ).toLinearMap (nefCone Φ₂) :=
    Submodule.map_mono (map_amplyEquivPicardRealIso_nefCone_le h₂ h₁ hΨ.symm)
  rwa [← amplyEquivPicardRealIso_symm h₁ h₂ hΨ, PointedCone.map_map, LinearEquiv.comp_symm,
    PointedCone.map_id] at hback
theorem image_amplyEquivPicardRealIso_nefCone (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    amplyEquivPicardRealIso h₁ h₂ hΨ '' (nefCone Φ₂ : Set (PicardReal Φ₂)) =
      (nefCone Φ₁ : Set (PicardReal Φ₁)) := by
  simpa using congrArg SetLike.coe (map_amplyEquivPicardRealIso_nefCone h₁ h₂ hΨ)
@[simp] theorem image_amplyEquivPicardRealIso_ampleCone (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete)
    {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    amplyEquivPicardRealIso h₁ h₂ hΨ '' ampleCone Φ₂ = ampleCone Φ₁ := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ₁)
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ₂)
  let e := amplyEquivPicardRealIso h₁ h₂ hΨ
  let hhomeo : PicardReal Φ₂ ≃ₜ PicardReal Φ₁ :=
    { toEquiv := e.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  change (hhomeo : PicardReal Φ₂ → PicardReal Φ₁) '' ampleCone Φ₂ = ampleCone Φ₁
  rw [ampleCone_def, ampleCone_def, hhomeo.image_interior]
  exact congrArg interior (congrArg SetLike.coe (map_amplyEquivPicardRealIso_nefCone h₁ h₂ hΨ))
@[simp, grind =] theorem amplyEquivPicardRealIso_mem_ampleCone_iff (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardReal Φ₂) :
    amplyEquivPicardRealIso h₁ h₂ hΨ D ∈ ampleCone Φ₁ ↔ D ∈ ampleCone Φ₂ := by
  rw [← image_amplyEquivPicardRealIso_ampleCone h₁ h₂ hΨ]
  exact (amplyEquivPicardRealIso h₁ h₂ hΨ).injective.mem_set_image
theorem amplyEquivPicardRatIso_mem_ampleConeRat_iff (h₁ : Φ₁.IsComplete)
    (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray} (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ)
    (D : PicardRat Φ₂) :
    amplyEquivPicardRatIso h₁ h₂ hΨ D ∈ ampleConeRat Φ₁ ↔ D ∈ ampleConeRat Φ₂ := by
  rw [mem_ampleConeRat_iff, ← amplyEquivPicardRealIso_picardRatToReal,
    amplyEquivPicardRealIso_mem_ampleCone_iff, ← mem_ampleConeRat_iff]
/-- **Proposition 5.28 (`\label{why_amply_equivalent}`)**: for amply equivalent complete fans `Φ₁`
and `Φ₂`, the dual isomorphism `φ^* : Cl(X_{Φ₂})_ℚ ≃ₗ[ℚ] Cl(X_{Φ₁})_ℚ` restricts to a `ℚ`-linear
isomorphism `Pic(X_{Φ₂})_ℚ ≃ₗ[ℚ] Pic(X_{Φ₁})_ℚ` (`amplyEquivPicardRatIso`) satisfying
`φ^*(Amp(X_{Φ₂})_ℚ) = Amp(X_{Φ₁})_ℚ`. -/
theorem why_amply_equivalent (h₁ : Φ₁.IsComplete) (h₂ : Φ₂.IsComplete) {Ψ : Φ₁.Ray ≃ Φ₂.Ray}
    (hΨ : IsAmplyEquivalentVia Φ₁ Φ₂ Ψ) :
    (∀ D : PicardRat Φ₂, picardToClassRat Φ₁ (amplyEquivPicardRatIso h₁ h₂ hΨ D) =
        amplyEquivClassRatIso hΨ (picardToClassRat Φ₂ D)) ∧
      amplyEquivPicardRatIso h₁ h₂ hΨ '' ampleConeRat Φ₂ = ampleConeRat Φ₁ := by
  refine ⟨picardToClassRat_amplyEquivPicardRatIso h₁ h₂ hΨ, ?_⟩; ext x
  refine ⟨fun ⟨D, hD, hx⟩ ↦ hx ▸ (amplyEquivPicardRatIso_mem_ampleConeRat_iff h₁ h₂ hΨ D).mpr hD,
    fun hx ↦ ⟨(amplyEquivPicardRatIso h₁ h₂ hΨ).symm x, ?_,
      (amplyEquivPicardRatIso h₁ h₂ hΨ).apply_symm_apply x⟩⟩
  rwa [← amplyEquivPicardRatIso_mem_ampleConeRat_iff h₁ h₂ hΨ, LinearEquiv.apply_symm_apply]
end AmplyEquivalentCones

end Papers.arxiv_2102_02686
