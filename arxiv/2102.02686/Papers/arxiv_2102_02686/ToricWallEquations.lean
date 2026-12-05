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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2102_02686.ToricWalls

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Linarith

/-!
# Rational Wall Equations and Semi-Chambers in the Ample Cone

Formalization under standard Lean axioms of the second half of Section 5.3.1 (Proposition 5.11(4)
on integral bases, Gram matrices, and rational defining equations of walls; Definition 5.12 on
semi-chambers; and Proposition 5.13 on finiteness and cone properties) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).

## Main declarations

- **Prop. 5.11(4) & Gram matrix equation**: `toricStateSubspaceInt`,
  `toricStateSubspaceIntegralBasis`, `toricStateSubspaceBasisReal`, `toricStateGramMatrixInt`,
  `toricStateGramMatrixRat`, `toricStateGramMatrixReal`, `potential_one_PS_matrix_eq`,
  `wallTypeOneRayCoeffRat`, `wallTypeOneFunctional_eq_rat_ray_sum`, `projNormSqRayCoeffRat`,
  `wallQuadRayCoeffRat`, `wallQuadraticForm_eq_rat_ray_sum`, `exists_ray_coords_picardToClassReal`,
  `struct_walls`.
- **Def. 5.12 & Prop. 5.13**: `IsTypeOneWallPair`, `IsTypeTwoWallPair`, `WallIndex`,
  `wallEquation`, `wallSet`, `semiChamberOfSigns`, `IsSemiChamber`, `finite_isTypeOneWall`,
  `finite_isTypeTwoWall`, `finite_isWall`, `finite_isSemiChamber`,
  `ampleCone_eq_sUnion_walls_union_semiChambers`, `pairwise_disjoint_isSemiChamber`,
  `finite_wall_semi_chamber`.

## Source correspondence

`main.tex` §5.3.1 (lines 1118–1156): `\label{struct_walls}`,
`\label{potential_one_PS_matrix_eq}`, `\label{semi-chamber_def}`,
`\label{finite_wall_semi-chamber}`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2102_02686
open Set Filter Topology TauCeti TauCeti.Toric
open scoped Matrix Pointwise RealInnerProductSpace TensorProduct

/-! ### 1. Integral Basis, Gram Matrix, and Rationality of Wall Equations (Prop. 5.11(4)) -/

section RationalWallEquations
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem module_finite_toricClassGroup_local (Φ : Fan i) :
    Module.Finite ℤ Φ.ToricClassGroup :=
  have : Module.Finite ℤ (Φ.Ray →₀ ℤ) := Module.Finite.of_basis Finsupp.basisSingleOne
  Module.Finite.of_surjective Φ.toToricClassGroup.toIntLinearMap Φ.toToricClassGroup_surjective

/-- Integral lattice `W_Z ∩ Γ(G)` of one-parameter subgroups vanishing on all rays of `Z`. -/
noncomputable def toricStateSubspaceInt (Φ : Fan i) (Z : Finset Φ.Ray) :
    Submodule ℤ (OneParamSubgroup Φ) where
  carrier := {lam | ∀ ρ ∈ Z, oneParamToRayDivisor Φ lam ρ = 0}
  add_mem' h₁ h₂ ρ hρ := by simp [h₁ ρ hρ, h₂ ρ hρ]
  zero_mem' _ _ := by simp
  smul_mem' c {lam} h ρ hρ := by
    rw [oneParamToRayDivisor_apply, AddMonoidHom.zsmul_apply,
      ← oneParamToRayDivisor_apply, h ρ hρ, smul_zero]

@[simp, grind =] theorem mem_toricStateSubspaceInt_iff {Φ : Fan i} {Z : Finset Φ.Ray}
    {lam : OneParamSubgroup Φ} :
    lam ∈ toricStateSubspaceInt Φ Z ↔ ∀ ρ ∈ Z, oneParamToRayDivisor Φ lam ρ = 0 := Iff.rfl

theorem module_finite_toricStateSubspaceInt (Φ : Fan i) (Z : Finset Φ.Ray) :
    Module.Finite ℤ (toricStateSubspaceInt Φ Z) :=
  let _ := module_finite_toricClassGroup_local Φ
  let _ := diagCochar_module_finite Φ.ToricClassGroup
  Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)

theorem module_free_toricStateSubspaceInt (Φ : Fan i) (Z : Finset Φ.Ray) :
    Module.Free ℤ (toricStateSubspaceInt Φ Z) :=
  let _ := module_finite_toricClassGroup_local Φ
  let _ := diagCochar_module_free Φ.ToricClassGroup
  let _ := module_finite_toricStateSubspaceInt Φ Z; inferInstance

/-- Integral `ℤ`-basis `{λ_1, …, λ_q}` of `W_Z ∩ Γ(G)`. -/
noncomputable def toricStateSubspaceIntegralBasis (Φ : Fan i) (Z : Finset Φ.Ray) :
    Module.Basis (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) ℤ
      (toricStateSubspaceInt Φ Z) :=
  let _ := module_free_toricStateSubspaceInt Φ Z
  let _ := module_finite_toricStateSubspaceInt Φ Z
  Module.finBasis ℤ (toricStateSubspaceInt Φ Z)

private noncomputable def toricStateSubspaceBaseChangeEquiv (Φ : Fan i) (Z : Finset Φ.Ray) :
    (ℝ ⊗[ℤ] toricStateSubspaceInt Φ Z) ≃ₗ[ℝ] toricStateSubspace Φ Z := by
  let incl : (ℝ ⊗[ℤ] toricStateSubspaceInt Φ Z) →ₗ[ℝ] OneParamEuclidean Φ :=
    (oneParamRealEquivEuclidean Φ).toLinearMap.comp
      ((toricStateSubspaceInt Φ Z).subtype.baseChange ℝ)
  have hinj : Function.Injective incl := (oneParamRealEquivEuclidean Φ).injective.comp <|
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have htmul (r : ℝ) (lam : OneParamSubgroup Φ) :
      oneParamRealEquivEuclidean Φ (r ⊗ₜ[ℤ] lam) = r • oneParamToEuclidean Φ lam := by
    rw [show r ⊗ₜ[ℤ] lam = r • ((1 : ℝ) ⊗ₜ[ℤ] lam) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, ← oneParamToEuclidean_def]
  have hle : LinearMap.range incl ≤ toricStateSubspace Φ Z := by
    rintro _ ⟨x, rfl⟩; induction x using TensorProduct.inductionOn with
    | tmul r lam =>
      rw [mem_toricStateSubspace_iff]; intro ρ hρ
      change (oneParamRealEquivEuclidean Φ (r ⊗ₜ[ℤ] lam.1)).1.ofLp ρ = 0
      simp [htmul, mem_toricStateSubspaceInt_iff.mp lam.2 ρ hρ]
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hge : toricStateSubspace Φ Z ≤ LinearMap.range incl := by
    intro v hv
    let coordZ : OneParamSubgroup Φ →ₗ[ℤ] (Z → ℤ) :=
      { toFun := fun lam ρ ↦ oneParamToRayDivisor Φ lam ρ.1,
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp,
        map_smul' := fun c lam ↦ funext fun ρ ↦ by
          change oneParamToRayDivisor Φ (c • lam) ρ.1 = c * oneParamToRayDivisor Φ lam ρ.1
          rw [oneParamToRayDivisor_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id,
            ← oneParamToRayDivisor_apply] }
    have hexactZ : Function.Exact (toricStateSubspaceInt Φ Z).subtype coordZ := fun lam ↦ by
      simp [funext_iff, Subtype.forall, coordZ, mem_toricStateSubspaceInt_iff]
    let eZ_to : (ℝ ⊗[ℤ] (Z → ℤ)) →ₗ[ℝ] (Z → ℝ) := LinearMap.liftBaseChange ℝ
      { toFun := fun f ρ ↦ (f ρ : ℝ), map_add' := fun _ _ ↦ funext fun _ ↦ Int.cast_add _ _,
        map_smul' := fun c f ↦ funext fun ρ ↦ by simp }
    have eZ_inj : Function.Injective eZ_to := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
      let inv : (Z → ℝ) →ₗ[ℝ] (ℝ ⊗[ℤ] (Z → ℤ)) :=
        { toFun := fun f ↦ ∑ ρ : Z, f ρ ⊗ₜ[ℤ] Pi.single ρ (1 : ℤ),
          map_add' := fun _ _ ↦ by
            simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib],
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
            exact Finset.sum_congr rfl fun ρ _ ↦ by rw [TensorProduct.smul_tmul', smul_eq_mul] }
      have hleft (y : ℝ ⊗[ℤ] (Z → ℤ)) : inv (eZ_to y) = y := by
        induction y using TensorProduct.inductionOn with
        | tmul r f =>
          dsimp only [inv, eZ_to]; rw [LinearMap.liftBaseChange_tmul]
          simp only [Pi.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
          rw [show (∑ ρ : Z, (r * (f ρ : ℝ)) ⊗ₜ[ℤ] Pi.single ρ (1 : ℤ)) =
              r ⊗ₜ[ℤ] (∑ ρ : Z, f ρ • Pi.single ρ (1 : ℤ)) by
            rw [TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by
              rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul',
                smul_eq_mul, mul_comm]]
          congr 1; ext ρ; simp [Finset.sum_apply, Pi.single_apply]
        | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      simpa [hx] using (hleft x).symm
    have heZ_eq (x : ℝ ⊗[ℤ] OneParamSubgroup Φ) (ρ : Z) :
        eZ_to (LinearMap.lTensor ℝ coordZ x) ρ = (oneParamRealEquivEuclidean Φ x).1.ofLp ρ.1 := by
      induction x using TensorProduct.inductionOn with
      | tmul r lam => change r * (coordZ lam ρ : ℝ) = _; simp [htmul, coordZ]
      | add _ _ hx hy => simp [map_add, hx, hy]
    obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact ℝ hexactZ
      ((oneParamRealEquivEuclidean Φ).symm v)).mp <| eZ_inj <| funext fun ρ ↦ by
      rw [map_zero, Pi.zero_apply, heZ_eq, LinearEquiv.apply_symm_apply,
        mem_toricStateSubspace_iff.mp hv ρ.1 ρ.2]
    exact ⟨y, by change oneParamRealEquivEuclidean Φ (LinearMap.lTensor ℝ _ y) = v; rw [hy]; simp⟩
  exact LinearEquiv.ofBijective (incl.codRestrict (toricStateSubspace Φ Z) fun x ↦ hle ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hw⟩ ↦
      have ⟨y, hy⟩ := hge hw; ⟨y, Subtype.ext hy⟩⟩

/-- Real basis of `toricStateSubspace Φ Z` transported from `toricStateSubspaceIntegralBasis`. -/
noncomputable def toricStateSubspaceBasisReal (Φ : Fan i) (Z : Finset Φ.Ray) :
    Module.Basis (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) ℝ
      (toricStateSubspace Φ Z) :=
  ((TensorProduct.isBaseChange ℤ (toricStateSubspaceInt Φ Z) ℝ).basis
    (toricStateSubspaceIntegralBasis Φ Z)).map (toricStateSubspaceBaseChangeEquiv Φ Z)

@[simp, grind =] theorem toricStateSubspaceBasisReal_coe (Φ : Fan i) (Z : Finset Φ.Ray)
    (j : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) :
    ((toricStateSubspaceBasisReal Φ Z j : toricStateSubspace Φ Z) : OneParamEuclidean Φ) =
      oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) := by
  delta toricStateSubspaceBasisReal toricStateSubspaceBaseChangeEquiv
  rw [Module.Basis.map_apply,
    (TensorProduct.isBaseChange ℤ (toricStateSubspaceInt Φ Z) ℝ).basis_apply,
    oneParamToEuclidean_def]; rfl

/-- Integral Gram matrix `A = (⟨λ_i, λ_j⟩)_{i,j}` of `toricStateSubspaceIntegralBasis Φ Z`. -/
noncomputable def toricStateGramMatrixInt (Φ : Fan i) (Z : Finset Φ.Ray) :
    Matrix (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)))
      (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) ℤ :=
  let _ := Fintype.ofFinite Φ.Ray
  Matrix.of fun j₁ j₂ ↦ ∑ ρ : Φ.Ray,
    oneParamToRayDivisor Φ (toricStateSubspaceIntegralBasis Φ Z j₁ : OneParamSubgroup Φ) ρ *
      oneParamToRayDivisor Φ (toricStateSubspaceIntegralBasis Φ Z j₂ : OneParamSubgroup Φ) ρ

/-- Rational Gram matrix `A_ℚ` of `toricStateSubspaceIntegralBasis Φ Z`. -/
noncomputable def toricStateGramMatrixRat (Φ : Fan i) (Z : Finset Φ.Ray) :
    Matrix (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)))
      (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) ℚ :=
  (toricStateGramMatrixInt Φ Z).map (Int.castRingHom ℚ)

/-- Real Gram matrix `A_ℝ` of `toricStateSubspaceIntegralBasis Φ Z`. -/
noncomputable def toricStateGramMatrixReal (Φ : Fan i) (Z : Finset Φ.Ray) :
    Matrix (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)))
      (Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) ℝ :=
  (toricStateGramMatrixInt Φ Z).map (Int.castRingHom ℝ)

theorem toricStateGramMatrixReal_apply (Φ : Fan i) (Z : Finset Φ.Ray)
    (j₁ j₂ : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) :
    toricStateGramMatrixReal Φ Z j₁ j₂ =
      ⟪oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j₁ : OneParamSubgroup Φ),
        oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j₂ : OneParamSubgroup Φ)⟫ := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [oneParamEuclidean_inner_eq_sum]; simp [toricStateGramMatrixReal, toricStateGramMatrixInt]

theorem toricStateGramMatrixReal_posDef (Φ : Fan i) (Z : Finset Φ.Ray) :
    (toricStateGramMatrixReal Φ Z).PosDef := by
  let bR := toricStateSubspaceBasisReal Φ Z
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext j₁ j₂; rw [Matrix.conjTranspose_apply, star_trivial, toricStateGramMatrixReal_apply,
      toricStateGramMatrixReal_apply, real_inner_comm]
  · have hlin : ∑ j, x j • (bR j : OneParamEuclidean Φ) ≠ 0 := fun h0 ↦ hx <| funext fun j ↦
      Fintype.linearIndependent_iff.mp bR.linearIndependent x
        (Subtype.ext (by simpa [Submodule.coe_sum] using h0)) j
    have hdot : star x ⬝ᵥ (toricStateGramMatrixReal Φ Z *ᵥ x) =
        ‖∑ j, x j • (bR j : OneParamEuclidean Φ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, toricStateSubspaceBasisReal_coe,
          toricStateSubspaceBasisReal_coe, ← toricStateGramMatrixReal_apply]; ring
    rw [hdot]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hlin)

theorem det_pos_toricStateGramMatrixRat (Φ : Fan i) (Z : Finset Φ.Ray) :
    0 < (toricStateGramMatrixRat Φ Z).det := by
  have hreal : (toricStateGramMatrixReal Φ Z).det = ((toricStateGramMatrixRat Φ Z).det : ℝ) := by
    rw [show toricStateGramMatrixReal Φ Z = (toricStateGramMatrixRat Φ Z).map (Rat.castHom ℝ) by
      ext j₁ j₂; simp [toricStateGramMatrixReal, toricStateGramMatrixRat]]
    exact (RingHom.map_det (Rat.castHom ℝ) (toricStateGramMatrixRat Φ Z)).symm
  exact_mod_cast hreal ▸ (toricStateGramMatrixReal_posDef Φ Z).det_pos

theorem isUnit_toricStateGramMatrixRat (Φ : Fan i) (Z : Finset Φ.Ray) :
    IsUnit (toricStateGramMatrixRat Φ Z) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_pos_toricStateGramMatrixRat Φ Z).ne')

private theorem gram_inv_map_real (Φ : Fan i) (Z : Finset Φ.Ray) :
    ((toricStateGramMatrixRat Φ Z)⁻¹).map (Rat.castHom ℝ) = (toricStateGramMatrixReal Φ Z)⁻¹ := by
  have hm := congrArg (Matrix.map · (Rat.castHom ℝ))
    (Matrix.mul_nonsing_inv (toricStateGramMatrixRat Φ Z)
      (isUnit_iff_ne_zero.mpr (det_pos_toricStateGramMatrixRat Φ Z).ne'))
  rw [Matrix.map_mul, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _),
    show (toricStateGramMatrixRat Φ Z).map (Rat.castHom ℝ) = toricStateGramMatrixReal Φ Z by
      ext a b; simp [toricStateGramMatrixRat, toricStateGramMatrixReal]] at hm
  have hleft := congrArg ((toricStateGramMatrixReal Φ Z)⁻¹ * ·) hm
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (toricStateGramMatrixReal_posDef Φ Z).det_pos.ne'), Matrix.one_mul, Matrix.mul_one] at hleft

/-- Rational ray-coordinate matrix entries for `Proj_{W_Z} χ_D^*`. -/
noncomputable def projRayCoeffRat (Φ : Fan i) (Z : Finset Φ.Ray)
    (j : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z))) (ν : Φ.Ray) : ℚ :=
  ∑ k : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)), (toricStateGramMatrixRat Φ Z)⁻¹ j k *
    (oneParamToRayDivisor Φ (toricStateSubspaceIntegralBasis Φ Z k : OneParamSubgroup Φ) ν : ℚ)

private theorem picardRealFunctional_oneParam_eq_ray_sum (Φ : Fan i) (D : PicardReal Φ)
    (lam : OneParamSubgroup Φ) (a : Φ.Ray → ℝ)
    (ha : picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν)) :
    let _ := Fintype.ofFinite Φ.Ray
    picardRealFunctional Φ D (oneParamToEuclidean Φ lam) =
      ∑ ν : Φ.Ray, (oneParamToRayDivisor Φ lam ν : ℝ) * a ν := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [picardRealFunctional_apply, ha, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, LinearMap.smul_apply, classRealFunctional_coxRayWeight_apply, smul_eq_mul,
      oneParamToEuclidean_ofLp, mul_comm]

/-- **Equation `\label{potential_one_PS_matrix_eq}`**:
In `toricStateSubspaceIntegralBasis Φ Z`, `Proj_{W_Z} χ_D^* = ∑ j, b j • λ_j` satisfies
`A *ᵥ b = (⟨χ_D, λ_i⟩)_i` and `b = A⁻¹ *ᵥ (⟨χ_D, λ_i⟩)_i`, so each `b j` is a `ℚ`-linear
combination of ray coordinates of `D`. -/
theorem potential_one_PS_matrix_eq (Φ : Fan i) (Z : Finset Φ.Ray) (D : PicardReal Φ) :
    let bR := toricStateSubspaceBasisReal Φ Z
    let b := bR.repr ⟨orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D), orthProj_mem _ _⟩
    let rhs : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)) → ℝ := fun j ↦
      picardRealFunctional Φ D
        (oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ))
    orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) =
      ∑ j, b j • oneParamToEuclidean Φ
        (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) ∧
    toricStateGramMatrixReal Φ Z *ᵥ b = rhs ∧
    b = ((toricStateGramMatrixRat Φ Z)⁻¹.map (Rat.castHom ℝ)) *ᵥ rhs ∧
    (∀ (a : Φ.Ray → ℝ),
      picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
      ∀ j, b j = ∑ ν : Φ.Ray, (projRayCoeffRat Φ Z j ν : ℝ) * a ν) := by
  let _ := Fintype.ofFinite Φ.Ray; intro bR b rhs
  have hw_repr : orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = ∑ j, b j •
      oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) := by
    have hr := congrArg Subtype.val
      (bR.sum_repr ⟨orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D), orthProj_mem _ _⟩)
    rw [Submodule.coe_sum] at hr; exact hr.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [SetLike.val_smul, toricStateSubspaceBasisReal_coe])
  have hmat : toricStateGramMatrixReal Φ Z *ᵥ b = rhs := by
    ext j
    have hmem : oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) ∈
        toricStateSubspace Φ Z := by rw [← toricStateSubspaceBasisReal_coe Φ Z j]; exact (bR j).2
    have h1 : rhs j = ⟪oneParamToEuclidean Φ (toricStateSubspaceIntegralBasis Φ Z j :
        OneParamSubgroup Φ), orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)⟫ := by
      dsimp only [rhs]; rw [← inner_picardRieszDual_right, ← inner_orthProj_left,
        orthProj_eq_self_iff.mpr hmem]
    rw [h1, hw_repr, inner_sum]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_right, toricStateGramMatrixReal_apply, mul_comm]
  have hinv : b = ((toricStateGramMatrixRat Φ Z)⁻¹.map (Rat.castHom ℝ)) *ᵥ rhs := by
    rw [← hmat, gram_inv_map_real, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (toricStateGramMatrixReal_posDef Φ Z).det_pos.ne'), Matrix.one_mulVec]
  refine ⟨hw_repr, hmat, hinv, fun a ha j ↦ ?_⟩
  have hrhs (k) : rhs k = ∑ ν : Φ.Ray, (oneParamToRayDivisor Φ
      (toricStateSubspaceIntegralBasis Φ Z k : OneParamSubgroup Φ) ν : ℝ) * a ν :=
    picardRealFunctional_oneParam_eq_ray_sum Φ D _ a ha
  rw [hinv]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hrhs, Finset.mul_sum,
    projRayCoeffRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    change ((toricStateGramMatrixRat Φ Z)⁻¹ j k : ℝ) * _ = _; ring

/-- Rational ray-coordinate coefficients of `wallTypeOneFunctional Φ Z ρ`. -/
noncomputable def wallTypeOneRayCoeffRat (Φ : Fan i) (Z : Finset Φ.Ray) (ρ ν : Φ.Ray) : ℚ :=
  ∑ j : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)),
    (oneParamToRayDivisor Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) ρ : ℚ) *
      projRayCoeffRat Φ Z j ν

theorem wallTypeOneFunctional_eq_rat_ray_sum (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray)
    (D : PicardReal Φ) (a : Φ.Ray → ℝ)
    (ha : picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν)) :
    wallTypeOneFunctional Φ Z ρ D =
      ∑ ν : Φ.Ray, (wallTypeOneRayCoeffRat Φ Z ρ ν : ℝ) * a ν := by
  let _ := Fintype.ofFinite Φ.Ray
  obtain ⟨hw, _, _, hb⟩ := potential_one_PS_matrix_eq Φ Z D
  rw [wallTypeOneFunctional_apply, hw, ← oneParamCoordLinear_apply Φ ρ, map_sum]
  simp_rw [map_smul, smul_eq_mul, hb a ha, oneParamCoordLinear_apply, oneParamToEuclidean_ofLp,
    Finset.sum_mul, wallTypeOneRayCoeffRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ν _ ↦
    by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rational ray-coordinate Gram coefficients for `‖Proj_{W_Z} χ_D^*‖^2`. -/
noncomputable def projNormSqRayCoeffRat (Φ : Fan i) (Z : Finset Φ.Ray) (ν₁ ν₂ : Φ.Ray) : ℚ :=
  ∑ j : Fin (Module.finrank ℤ (toricStateSubspaceInt Φ Z)),
    (oneParamToRayDivisor Φ (toricStateSubspaceIntegralBasis Φ Z j : OneParamSubgroup Φ) ν₁ : ℚ) *
      projRayCoeffRat Φ Z j ν₂

/-- Rational ray-coordinate coefficients of `wallQuadraticForm Φ Z₁ Z₂`. -/
noncomputable def wallQuadRayCoeffRat (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) (ν₁ ν₂ : Φ.Ray) : ℚ :=
  projNormSqRayCoeffRat Φ Z₁ ν₁ ν₂ - projNormSqRayCoeffRat Φ Z₂ ν₁ ν₂

private theorem norm_sq_orthProj_eq_rat_ray_sum (Φ : Fan i) (Z : Finset Φ.Ray)
    (D : PicardReal Φ) (a : Φ.Ray → ℝ)
    (ha : picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν)) :
    ‖orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)‖ ^ 2 =
      ∑ ν₁ : Φ.Ray, ∑ ν₂ : Φ.Ray, (projNormSqRayCoeffRat Φ Z ν₁ ν₂ : ℝ) * (a ν₁ * a ν₂) := by
  let _ := Fintype.ofFinite Φ.Ray
  obtain ⟨hw, _, _, hb⟩ := potential_one_PS_matrix_eq Φ Z D
  rw [← inner_orthProj_self_right, hw, inner_sum]
  simp_rw [real_inner_smul_right, inner_picardRieszDual_left, hb a ha,
    picardRealFunctional_oneParam_eq_ray_sum Φ D _ a ha, Finset.mul_sum, Finset.sum_mul,
    projNormSqRayCoeffRat, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem wallQuadraticForm_eq_rat_ray_sum (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray)
    (D : PicardReal Φ) (a : Φ.Ray → ℝ)
    (ha : picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν)) :
    wallQuadraticForm Φ Z₁ Z₂ D =
      ∑ ν₁ : Φ.Ray, ∑ ν₂ : Φ.Ray, (wallQuadRayCoeffRat Φ Z₁ Z₂ ν₁ ν₂ : ℝ) * (a ν₁ * a ν₂) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [wallQuadraticForm_apply, norm_sq_orthProj_eq_rat_ray_sum Φ Z₁ D a ha,
    norm_sq_orthProj_eq_rat_ray_sum Φ Z₂ D a ha, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ν₂ _ ↦ by simp [wallQuadRayCoeffRat, sub_mul]

/-- Every `D : PicardReal Φ` admits a ray-divisor expansion `∑_ν a_ν D_ν` in `Cl(X_Φ)_ℝ`. -/
theorem exists_ray_coords_picardToClassReal (Φ : Fan i) (D : PicardReal Φ) :
    ∃ a : Φ.Ray → ℝ,
      picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) := by
  let _ := Fintype.ofFinite Φ.Ray
  induction D using TensorProduct.inductionOn with
  | tmul r p =>
    obtain ⟨Dweil, hDweil⟩ := Φ.toToricClassGroup_surjective (Φ.picardToClassGroupHom p)
    exact ⟨fun ν ↦ r * (Dweil ν : ℝ), by
      rw [picardToClassReal_tmul, ← hDweil, toToricClassGroup_tmul_eq]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
    exact ⟨a₁ + a₂, by simp [map_add, ha₁, ha₂, add_smul, Finset.sum_add_distrib]⟩

/-- **Proposition 5.11 (`\label{struct_walls}`)**: combined structural characterization of
type-one walls, type-two walls, simplicial type-two walls, and rationality of defining linear and
homogeneous quadratic equations in ray coordinates. -/
theorem struct_walls {Φ : Fan i} :
    (∀ H, IsTypeOneWall Φ H → ∃ (Z : Finset Φ.Ray) (ρ : Φ.Ray),
      H = (LinearMap.ker (wallTypeOneFunctional Φ Z ρ) : Set (PicardReal Φ)) ∩ ampleCone Φ ∧
      wallTypeOneFunctional Φ Z ρ ≠ 0 ∧
      Module.finrank ℝ (Submodule.span ℝ H) + 1 = Module.finrank ℝ (PicardReal Φ) ∧
      IsEmbeddedCodimOneSubmanifold Φ ⟨ampleCone Φ, isOpen_ampleCone Φ⟩ H ∧
      (∃ c : Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H ↔ D ∈ ampleCone Φ ∧ ∑ ν : Φ.Ray, (c ν : ℝ) * a ν = 0))) ∧
    (∀ H', IsTypeTwoWall Φ H' → ∃ (Z₁ Z₂ : Finset Φ.Ray),
      let Q := wallQuadraticForm Φ Z₁ Z₂
      H' = {D : PicardReal Φ | Q D = 0} ∩ ampleCone Φ ∧ Q ≠ 0 ∧
      ((sigPos Q = 0 ∨ sigNeg Q = 0) →
        {D : PicardReal Φ | Q D = 0} = (Q.radical : Set (PicardReal Φ)) ∧
        Module.finrank ℝ (Submodule.span ℝ H') + 1 ≤ Module.finrank ℝ (PicardReal Φ)) ∧
      ((0 < sigPos Q ∧ 0 < sigNeg Q) →
        Module.finrank ℝ Q.radical + 2 ≤ Module.finrank ℝ (PicardReal Φ) ∧
        (H' \ (Q.radical : Set (PicardReal Φ))).Nonempty ∧
        IsEmbeddedCodimOneSubmanifold Φ ⟨(Q.radical : Set (PicardReal Φ))ᶜ,
          let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal Φ)
          (Q.radical.isClosed_of_isModuleTopology).isOpen_compl⟩
          {D : PicardReal Φ | Q D = 0}) ∧
      (Φ.IsSimplicial → 0 < sigPos Q ∧ 0 < sigNeg Q) ∧
      (∃ c : Φ.Ray → Φ.Ray → ℚ, ∀ (D : PicardReal Φ) (a : Φ.Ray → ℝ),
        picardToClassReal Φ D = ∑ ν : Φ.Ray, a ν • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ν) →
        (D ∈ H' ↔ D ∈ ampleCone Φ ∧
          ∑ ν₁ : Φ.Ray, ∑ ν₂ : Φ.Ray, (c ν₁ ν₂ : ℝ) * (a ν₁ * a ν₂) = 0))) := by
  refine ⟨fun H hH ↦ ?_, fun H' hH' ↦ ?_⟩
  · obtain ⟨Z, ρ, hker, hν, _, _, hdim, hsub⟩ := struct_walls_type_one hH
    refine ⟨Z, ρ, hker, hν, hdim, hsub, wallTypeOneRayCoeffRat Φ Z ρ, fun D a ha ↦ ?_⟩
    rw [hker, Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_ker,
      wallTypeOneFunctional_eq_rat_ray_sum Φ Z ρ D a ha, and_comm]
  · rw [isTypeTwoWall_def] at hH'
    obtain ⟨hH_ne, hH_ss, Z₁, Z₂, _, _, h12, h21, rfl⟩ := hH'
    obtain ⟨hQ_eq, hQ_ne, _, _, hdeg⟩ := wallQuadraticForm_props hH_ss
    refine ⟨Z₁, Z₂, hQ_eq, hQ_ne, fun h ↦ ⟨(hdeg h).1, (hdeg h).2.2.2⟩,
      fun ⟨hm, hn⟩ ↦ wallQuadraticForm_nondeg_props hH_ne hm hn,
      fun hsim ↦ simplicial_type_two_sig_pos hsim h12 h21,
      wallQuadRayCoeffRat Φ Z₁ Z₂, fun D a ha ↦ ?_⟩
    rw [hQ_eq, Set.mem_inter_iff, Set.mem_ofPred_eq,
      wallQuadraticForm_eq_rat_ray_sum Φ Z₁ Z₂ D a ha, and_comm]
end RationalWallEquations

/-! ### 2. Semi-Chambers and Finiteness (Def. 5.12 & Prop. 5.13) -/

section SemiChambers
variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Valid type-one wall parameter pair `(Z, ρ)`. -/
def IsTypeOneWallPair (Φ : Fan i) (Z : Finset Φ.Ray) (ρ : Φ.Ray) : Prop :=
  Z ∈ unstableStateFinset Φ ∧ ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ ∧
    Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
      Module.finrank ℝ (toricStateSubspace Φ Z) ∧
    (toricProjEqualLocus Φ Z (insert ρ Z)).Nonempty ∧
    toricProjEqualLocus Φ Z (insert ρ Z) ⊂ ampleCone Φ

@[simp, grind =] theorem isTypeOneWallPair_iff {Φ : Fan i} {Z : Finset Φ.Ray} {ρ : Φ.Ray} :
    IsTypeOneWallPair Φ Z ρ ↔
      Z ∈ unstableStateFinset Φ ∧ ({ρ} : Finset Φ.Ray) ∈ unstableStateFinset Φ ∧
        Module.finrank ℝ (toricStateSubspace Φ (insert ρ Z)) + 1 =
          Module.finrank ℝ (toricStateSubspace Φ Z) ∧
        (toricProjEqualLocus Φ Z (insert ρ Z)).Nonempty ∧
        toricProjEqualLocus Φ Z (insert ρ Z) ⊂ ampleCone Φ := by
  delta IsTypeOneWallPair; rfl

/-- Valid type-two wall parameter pair `(Z₁, Z₂)`. -/
def IsTypeTwoWallPair (Φ : Fan i) (Z₁ Z₂ : Finset Φ.Ray) : Prop :=
  Z₁ ∈ unstableStateFinset Φ ∧ Z₂ ∈ unstableStateFinset Φ ∧
    ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∧
    ¬ toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁ ∧
    (toricProjNormEqualLocus Φ Z₁ Z₂).Nonempty ∧ toricProjNormEqualLocus Φ Z₁ Z₂ ⊂ ampleCone Φ

@[simp, grind =] theorem isTypeTwoWallPair_iff {Φ : Fan i} {Z₁ Z₂ : Finset Φ.Ray} :
    IsTypeTwoWallPair Φ Z₁ Z₂ ↔
      Z₁ ∈ unstableStateFinset Φ ∧ Z₂ ∈ unstableStateFinset Φ ∧
        ¬ toricStateSubspace Φ Z₁ ≤ toricStateSubspace Φ Z₂ ∧
        ¬ toricStateSubspace Φ Z₂ ≤ toricStateSubspace Φ Z₁ ∧
        (toricProjNormEqualLocus Φ Z₁ Z₂).Nonempty ∧
        toricProjNormEqualLocus Φ Z₁ Z₂ ⊂ ampleCone Φ := by
  delta IsTypeTwoWallPair; rfl

/-- Finite index type parametrizing all defining equations of walls in `ampleCone Φ`. -/
def WallIndex (Φ : Fan i) : Type _ :=
  {p : Finset Φ.Ray × Φ.Ray // IsTypeOneWallPair Φ p.1 p.2} ⊕
    {p : Finset Φ.Ray × Finset Φ.Ray // IsTypeTwoWallPair Φ p.1 p.2}

noncomputable scoped instance instFiniteWallIndex (Φ : Fan i) : Finite (WallIndex Φ) := by
  let _ := Fintype.ofFinite Φ.Ray
  change Finite ({p : Finset Φ.Ray × Φ.Ray // IsTypeOneWallPair Φ p.1 p.2} ⊕
    {p : Finset Φ.Ray × Finset Φ.Ray // IsTypeTwoWallPair Φ p.1 p.2}); infer_instance

/-- Defining homogeneous polynomial equation `F_i : PicardReal Φ → ℝ` of the `i`-th wall. -/
noncomputable def wallEquation (Φ : Fan i) : WallIndex Φ → PicardReal Φ → ℝ
  | Sum.inl p => wallTypeOneFunctional Φ p.1.1 p.1.2
  | Sum.inr p => wallQuadraticForm Φ p.1.1 p.1.2

/-- Wall subset `H_i = {D ∈ ampleCone Φ | wallEquation Φ i D = 0}` indexed by `i : WallIndex Φ`. -/
noncomputable def wallSet (Φ : Fan i) : WallIndex Φ → Set (PicardReal Φ)
  | Sum.inl p => toricProjEqualLocus Φ p.1.1 (insert p.1.2 p.1.1)
  | Sum.inr p => toricProjNormEqualLocus Φ p.1.1 p.1.2

theorem mem_wallSet_iff {Φ : Fan i} (idx : WallIndex Φ) (D : PicardReal Φ) :
    D ∈ wallSet Φ idx ↔ D ∈ ampleCone Φ ∧ wallEquation Φ idx D = 0 := by
  rcases idx with ⟨⟨Z, ρ⟩, _⟩ | ⟨⟨Z₁, Z₂⟩, _⟩
  · rw [wallSet, wallEquation, toricProjEqualLocus_insert_eq_ker_inter_ampleCone]; simp [and_comm]
  · rw [wallSet, wallEquation, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone]
    simp [and_comm]

theorem isWall_wallSet (Φ : Fan i) (idx : WallIndex Φ) : IsWall Φ (wallSet Φ idx) := by
  rw [isWall_def]
  rcases idx with ⟨⟨Z, ρ⟩, hp⟩ | ⟨⟨Z₁, Z₂⟩, hp⟩
  · left; rw [isTypeOneWall_def]
    exact ⟨hp.2.2.2.1, hp.2.2.2.2, Z, ρ, hp.1, hp.2.1, hp.2.2.1, rfl⟩
  · right; rw [isTypeTwoWall_def]
    exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2, Z₁, Z₂, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl⟩

theorem isWall_iff_exists_wallIndex (Φ : Fan i) (H : Set (PicardReal Φ)) :
    IsWall Φ H ↔ ∃ idx : WallIndex Φ, wallSet Φ idx = H := by
  refine ⟨fun h ↦ ?_, fun ⟨idx, h⟩ ↦ h ▸ isWall_wallSet Φ idx⟩
  rw [isWall_def, isTypeOneWall_def, isTypeTwoWall_def] at h
  rcases h with ⟨hne, hss, Z, ρ, hZ, hρ, hcod, rfl⟩ | ⟨hne, hss, Z₁, Z₂, hZ₁, hZ₂, h12, h21, rfl⟩
  · exact ⟨Sum.inl ⟨(Z, ρ), hZ, hρ, hcod, hne, hss⟩, rfl⟩
  · exact ⟨Sum.inr ⟨(Z₁, Z₂), hZ₁, hZ₂, h12, h21, hne, hss⟩, rfl⟩

/-- Open subset `{D ∈ ampleCone Φ | ± F_i(D) > 0 for all i}` attached to
`σ : WallIndex Φ → Bool`. -/
noncomputable def semiChamberOfSigns (Φ : Fan i) (σ : WallIndex Φ → Bool) : Set (PicardReal Φ) :=
  {D ∈ ampleCone Φ | ∀ idx : WallIndex Φ,
    if σ idx then 0 < wallEquation Φ idx D else wallEquation Φ idx D < 0}

@[simp, grind =] theorem mem_semiChamberOfSigns_iff {Φ : Fan i} {σ : WallIndex Φ → Bool}
    {D : PicardReal Φ} : D ∈ semiChamberOfSigns Φ σ ↔ D ∈ ampleCone Φ ∧ ∀ idx : WallIndex Φ,
      if σ idx then 0 < wallEquation Φ idx D else wallEquation Φ idx D < 0 := by
  delta semiChamberOfSigns; rfl

/-- **Definition 5.12 (`\label{semi-chamber_def}`)**: a semi-chamber is a nonempty open set in
`ampleCone Φ` of the form `{D ∈ ampleCone Φ | ± F_i(D) > 0 for all i}`. -/
def IsSemiChamber (Φ : Fan i) (S : Set (PicardReal Φ)) : Prop :=
  S.Nonempty ∧ ∃ σ : WallIndex Φ → Bool, S = semiChamberOfSigns Φ σ

theorem isSemiChamber_def (Φ : Fan i) (S : Set (PicardReal Φ)) :
    IsSemiChamber Φ S = (S.Nonempty ∧ ∃ σ : WallIndex Φ → Bool, S = semiChamberOfSigns Φ σ) := by
  delta IsSemiChamber; rfl

theorem IsSemiChamber.nonempty {Φ : Fan i} {S : Set (PicardReal Φ)} (h : IsSemiChamber Φ S) :
    S.Nonempty := h.1

theorem IsSemiChamber.subset_ampleCone {Φ : Fan i} {S : Set (PicardReal Φ)}
    (h : IsSemiChamber Φ S) : S ⊆ ampleCone Φ := by obtain ⟨_, _, rfl⟩ := h; exact fun _ hD ↦ hD.1

theorem IsSemiChamber.isOpen {Φ : Fan i} {S : Set (PicardReal Φ)} (h : IsSemiChamber Φ S) :
    IsOpen S := by
  obtain ⟨_, σ, rfl⟩ := h
  have heq : semiChamberOfSigns Φ σ = ampleCone Φ ∩ ⋂ idx : WallIndex Φ,
      (wallEquation Φ idx) ⁻¹' (if σ idx then Set.Ioi 0 else Set.Iio 0) := by
    ext D; simp only [mem_semiChamberOfSigns_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
    exact and_congr_right fun _ ↦ forall_congr' fun idx ↦ by split_ifs <;> rfl
  rw [heq]; refine (isOpen_ampleCone Φ).inter (isOpen_iInter_of_finite fun idx ↦ ?_)
  have hc : Continuous (wallEquation Φ idx) := match idx with
    | .inl ⟨⟨Z, ρ⟩, _⟩ => continuous_wallTypeOneFunctional Φ Z ρ
    | .inr ⟨⟨Z₁, Z₂⟩, _⟩ => continuous_wallQuadraticForm Φ Z₁ Z₂
  split_ifs <;> [exact isOpen_Ioi.preimage hc; exact isOpen_Iio.preimage hc]

theorem IsSemiChamber.disjoint_isWall {Φ : Fan i} {S H : Set (PicardReal Φ)}
    (hS : IsSemiChamber Φ S) (hH : IsWall Φ H) : Disjoint S H := by
  obtain ⟨_, σ, rfl⟩ := hS; obtain ⟨idx, rfl⟩ := (isWall_iff_exists_wallIndex Φ H).mp hH
  refine Set.disjoint_left.mpr fun D hD hW ↦ ?_
  have h0 := ((mem_wallSet_iff idx D).mp hW).2; have hs := hD.2 idx; split_ifs at hs <;> linarith

theorem IsSemiChamber.same_sign_typeOne {Φ : Fan i} {S : Set (PicardReal Φ)}
    (hS : IsSemiChamber Φ S) {Z : Finset Φ.Ray} {ρ : Φ.Ray} (hpair : IsTypeOneWallPair Φ Z ρ)
    {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ S) (h₂ : D₂ ∈ S) :
    (0 < wallTypeOneFunctional Φ Z ρ D₁ ∧ 0 < wallTypeOneFunctional Φ Z ρ D₂) ∨
      (wallTypeOneFunctional Φ Z ρ D₁ < 0 ∧ wallTypeOneFunctional Φ Z ρ D₂ < 0) := by
  obtain ⟨_, σ, rfl⟩ := hS
  have s₁ := h₁.2 (Sum.inl ⟨(Z, ρ), hpair⟩); have s₂ := h₂.2 (Sum.inl ⟨(Z, ρ), hpair⟩)
  cases h : σ (Sum.inl ⟨(Z, ρ), hpair⟩) <;> simp_all [wallEquation]

theorem IsSemiChamber.same_sign_typeTwo {Φ : Fan i} {S : Set (PicardReal Φ)}
    (hS : IsSemiChamber Φ S) {Z₁ Z₂ : Finset Φ.Ray} (hpair : IsTypeTwoWallPair Φ Z₁ Z₂)
    {D₁ D₂ : PicardReal Φ} (h₁ : D₁ ∈ S) (h₂ : D₂ ∈ S) :
    (0 < wallQuadraticForm Φ Z₁ Z₂ D₁ ∧ 0 < wallQuadraticForm Φ Z₁ Z₂ D₂) ∨
      (wallQuadraticForm Φ Z₁ Z₂ D₁ < 0 ∧ wallQuadraticForm Φ Z₁ Z₂ D₂ < 0) := by
  obtain ⟨_, σ, rfl⟩ := hS
  have s₁ := h₁.2 (Sum.inr ⟨(Z₁, Z₂), hpair⟩); have s₂ := h₂.2 (Sum.inr ⟨(Z₁, Z₂), hpair⟩)
  cases h : σ (Sum.inr ⟨(Z₁, Z₂), hpair⟩) <;> simp_all [wallEquation]

theorem IsSemiChamber.smul_mem {Φ : Fan i} {S : Set (PicardReal Φ)} (hS : IsSemiChamber Φ S)
    {c : ℝ} (hc : 0 < c) {D : PicardReal Φ} (hD : D ∈ S) : c • D ∈ S := by
  obtain ⟨_, σ, rfl⟩ := hS; refine ⟨ampleCone_smul_mem hc hD.1, fun idx ↦ ?_⟩
  have hDidx := hD.2 idx
  rcases idx with ⟨⟨Z, ρ⟩, _⟩ | ⟨⟨Z₁, Z₂⟩, _⟩ <;>
    simp only [wallEquation, map_smul, smul_eq_mul, QuadraticMap.map_smul] at hDidx ⊢
  · split_ifs at hDidx ⊢ <;> [exact mul_pos hc hDidx; exact mul_neg_of_pos_of_neg hc hDidx]
  · split_ifs at hDidx ⊢ <;>
      [exact mul_pos (mul_pos hc hc) hDidx; exact mul_neg_of_pos_of_neg (mul_pos hc hc) hDidx]

theorem IsWall.smul_mem {Φ : Fan i} {H : Set (PicardReal Φ)} (hH : IsWall Φ H) {c : ℝ}
    (hc : 0 < c) {D : PicardReal Φ} (hD : D ∈ H) : c • D ∈ H := by
  rw [isWall_def, isTypeOneWall_def, isTypeTwoWall_def] at hH
  rcases hH with ⟨_, _, Z, ρ, _, _, _, rfl⟩ | ⟨_, _, Z₁, Z₂, _, _, _, _, rfl⟩
  · exact toricProjEqualLocus_smul_of_pos Φ Z (insert ρ Z) hc hD
  · exact toricProjNormEqualLocus_smul_of_pos Φ Z₁ Z₂ hc hD

theorem finite_isTypeOneWall (Φ : Fan i) :
    {H : Set (PicardReal Φ) | IsTypeOneWall Φ H}.Finite := by
  let _ := Fintype.ofFinite Φ.Ray
  refine (Set.finite_range (fun p : {p : Finset Φ.Ray × Φ.Ray // IsTypeOneWallPair Φ p.1 p.2} ↦
    toricProjEqualLocus Φ p.1.1 (insert p.1.2 p.1.1))).subset fun H hH ↦ ?_
  rw [Set.mem_ofPred_eq, isTypeOneWall_def] at hH
  obtain ⟨hne, hss, Z, ρ, hZ, hρ, hcod, rfl⟩ := hH; exact ⟨⟨(Z, ρ), hZ, hρ, hcod, hne, hss⟩, rfl⟩

theorem finite_isTypeTwoWall (Φ : Fan i) :
    {H : Set (PicardReal Φ) | IsTypeTwoWall Φ H}.Finite := by
  let _ := Fintype.ofFinite Φ.Ray
  refine (Set.finite_range (fun p : {p : Finset Φ.Ray × Finset Φ.Ray //
      IsTypeTwoWallPair Φ p.1 p.2} ↦ toricProjNormEqualLocus Φ p.1.1 p.1.2)).subset fun H hH ↦ ?_
  rw [Set.mem_ofPred_eq, isTypeTwoWall_def] at hH
  obtain ⟨hne, hss, Z₁, Z₂, hZ₁, hZ₂, h12, h21, rfl⟩ := hH
  exact ⟨⟨(Z₁, Z₂), hZ₁, hZ₂, h12, h21, hne, hss⟩, rfl⟩

theorem finite_isWall (Φ : Fan i) : {H : Set (PicardReal Φ) | IsWall Φ H}.Finite := by
  have heq : {H : Set (PicardReal Φ) | IsWall Φ H} =
      {H | IsTypeOneWall Φ H} ∪ {H | IsTypeTwoWall Φ H} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_union, isWall_def]
  rw [heq]; exact (finite_isTypeOneWall Φ).union (finite_isTypeTwoWall Φ)

theorem finite_isSemiChamber (Φ : Fan i) : {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Finite :=
  (Set.finite_range (semiChamberOfSigns Φ)).subset fun _ ⟨_, σ, hS⟩ ↦ ⟨σ, hS.symm⟩

theorem ampleCone_eq_sUnion_walls_union_semiChambers (Φ : Fan i) :
    ampleCone Φ = (⋃₀ {H : Set (PicardReal Φ) | IsWall Φ H}) ∪
      (⋃₀ {S : Set (PicardReal Φ) | IsSemiChamber Φ S}) := by
  classical
  refine Set.Subset.antisymm (fun D hD ↦ ?_) fun D h ↦
    h.elim (fun ⟨_, hH, hDH⟩ ↦ hH.subset_ampleCone hDH) (fun ⟨_, hS, hDS⟩ ↦ hS.subset_ampleCone hDS)
  by_cases hW : ∃ H : Set (PicardReal Φ), IsWall Φ H ∧ D ∈ H
  · obtain ⟨H, hH, hDH⟩ := hW; exact Or.inl ⟨H, hH, hDH⟩
  · push Not at hW; let σ : WallIndex Φ → Bool := fun idx ↦ decide (0 < wallEquation Φ idx D)
    have hD_sc : D ∈ semiChamberOfSigns Φ σ := ⟨hD, fun idx ↦ by
      have hne : wallEquation Φ idx D ≠ 0 := fun h0 ↦
        hW (wallSet Φ idx) (isWall_wallSet Φ idx) ((mem_wallSet_iff idx D).mpr ⟨hD, h0⟩)
      by_cases h : 0 < wallEquation Φ idx D
      · simp only [σ, h, decide_true, ↓reduceIte]
      · simp only [σ, h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.mp h) hne⟩
    exact Or.inr ⟨semiChamberOfSigns Φ σ, ⟨⟨D, hD_sc⟩, σ, rfl⟩, hD_sc⟩

theorem pairwise_disjoint_isSemiChamber (Φ : Fan i) :
    {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Pairwise Disjoint := by
  rintro S₁ ⟨_, σ₁, rfl⟩ S₂ ⟨_, σ₂, rfl⟩ hne; refine Set.disjoint_left.mpr fun D hD₁ hD₂ ↦ hne ?_
  have heq : σ₁ = σ₂ := funext fun idx ↦ by
    have s₁ := hD₁.2 idx; have s₂ := hD₂.2 idx
    cases h₁ : σ₁ idx <;> cases h₂ : σ₂ idx <;> simp_all <;> linarith
  rw [heq]

/-- **Proposition 5.13 (`\label{finite_wall_semi-chamber}`)**:
Each wall and semi-chamber is a cone; there are finitely many walls and semi-chambers; `ampleCone Φ`
is their union; every semi-chamber is open and disjoint from every wall; and distinct semi-chambers
are pairwise disjoint. -/
theorem finite_wall_semi_chamber {Φ : Fan i} :
    (∀ H, IsWall Φ H → ∀ c : ℝ, 0 < c → ∀ D ∈ H, c • D ∈ H) ∧
    (∀ S, IsSemiChamber Φ S →
      IsOpen S ∧ S.Nonempty ∧ S ⊆ ampleCone Φ ∧ ∀ c : ℝ, 0 < c → ∀ D ∈ S, c • D ∈ S) ∧
    {H : Set (PicardReal Φ) | IsWall Φ H}.Finite ∧
    {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Finite ∧
    ampleCone Φ = (⋃₀ {H : Set (PicardReal Φ) | IsWall Φ H}) ∪
      (⋃₀ {S : Set (PicardReal Φ) | IsSemiChamber Φ S}) ∧
    (∀ S H, IsSemiChamber Φ S → IsWall Φ H → Disjoint S H) ∧
    {S : Set (PicardReal Φ) | IsSemiChamber Φ S}.Pairwise Disjoint :=
  ⟨fun _ hH _ hc _ hD ↦ hH.smul_mem hc hD,
    fun _ hS ↦ ⟨hS.isOpen, hS.nonempty, hS.subset_ampleCone, fun _ hc _ hD ↦ hS.smul_mem hc hD⟩,
    finite_isWall Φ, finite_isSemiChamber Φ, ampleCone_eq_sUnion_walls_union_semiChambers Φ,
    fun _ _ hS hH ↦ hS.disjoint_isWall hH, pairwise_disjoint_isSemiChamber Φ⟩

end SemiChambers

end Papers.arxiv_2102_02686
