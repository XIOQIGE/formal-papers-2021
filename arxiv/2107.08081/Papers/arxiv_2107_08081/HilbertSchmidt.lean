module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Hilbert–Schmidt Inner Products and Orthogonal Covariants

This file builds the reusable linear-algebraic and representation-theoretic infrastructure for §2.2
(*Covariants et sommes de carrés*) and the symmetric-pair sections of Mustapha Raïs,
*Discriminants et Sommes de carrés* (arXiv:2107.08081v1). All proofs use only standard Lean axioms.
This module also re-exports `TauCeti.NormedLieRing`, `TauCeti.NormedLieAlgebra`, and
`LieAlgebra.InnerProductLieAlgebra` from `PaperLib.Geometry.MetricLieGroup.Milnor`.

## Main declarations

* `exteriorPowerIso`, `exteriorPowerHom`: isometric `m`-th exterior power equivalences and group
  homomorphisms induced by orthogonal representations.
* `HilbertSchmidt`, `hilbertSchmidtInner`, `hilbertSchmidtNormSq`,
  `HilbertSchmidt.orthonormalBasis`, `HilbertSchmidt.conjLinearIsometryEquiv`,
  `HilbertSchmidt.homRep`: the Hilbert–Schmidt inner product `(S.adjoint ∘ₗ T).trace`, its
  `InnerProductSpace ℝ` carrier on `E →ₗ[ℝ] F`, orthonormal bases of rank-one operators, and the
  induced orthogonal `K`-representation on `Hom_ℝ(E, F)`.
* `hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors`,
  `hilbertSchmidtNormSq_exteriorPower_map_adjoint`: expansion of the squared Hilbert–Schmidt norm
  of `exteriorPower.map m T` as the sum of squared `m × m` minors and symmetry under adjoints.
* `IsPolynomialMap`, `IsHomogeneousPolynomialMap`, `IsCovariant`, `IsHomogeneousCovariant`:
  basis-independent polynomial and homogeneous polynomial maps, orthogonal `K`-covariants, and
  sum-of-squares `K`-invariance of `x ↦ ‖φ x‖ ^ 2`.

## Source correspondence

* `\subsection{Covariants et sommes de carrés}` (lines 735–749):
  `IsPolynomialMap`, `IsCovariant`, `IsCovariant.norm_sq_invariant`,
  `IsCovariant.isPolynomial_norm_sq`, `IsCovariant.exists_sum_sq_mvPolynomial_norm_sq`,
  `IsHomogeneousCovariant.exists_homogeneous_sum_sq_norm_sq`.
* Matrix minors and transpose symmetry (lines 786–795):
  `hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors`,
  `hilbertSchmidtNormSq_exteriorPower_map_adjoint`.
-/

public section

universe u v

namespace Papers.arxiv_2107_08081

open Matrix Module Set Set.powersetCard
open scoped RealInnerProductSpace

/-! ### Isometric actions on exterior powers -/

section ExteriorPower

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The linear isometry equivalence on `m`-th exterior powers induced by a linear isometry
equivalence between finite-dimensional real inner product spaces. -/
noncomputable def exteriorPowerIso (m : ℕ) (e : E ≃ₗᵢ[ℝ] F) : ⋀[ℝ]^m E ≃ₗᵢ[ℝ] ⋀[ℝ]^m F :=
  (e.toLinearEquiv.exteriorPower m).isometryOfInner fun x y ↦
    _root_.exteriorPower.inner_map_map e.toLinearIsometry x y

@[simp, grind =]
theorem exteriorPowerIso_toLinearEquiv (m : ℕ) (e : E ≃ₗᵢ[ℝ] F) :
    (exteriorPowerIso m e).toLinearEquiv = e.toLinearEquiv.exteriorPower m := by
  rfl

@[simp, grind =]
theorem exteriorPowerIso_apply (m : ℕ) (e : E ≃ₗᵢ[ℝ] F) (x : ⋀[ℝ]^m E) :
    exteriorPowerIso m e x = _root_.exteriorPower.map m e.toLinearMap x := by
  change (exteriorPowerIso m e).toLinearEquiv x = _root_.exteriorPower.map m e.toLinearMap x
  rw [exteriorPowerIso_toLinearEquiv]
  rfl

@[simp, grind =]
theorem exteriorPowerIso_symm (m : ℕ) (e : E ≃ₗᵢ[ℝ] F) :
    (exteriorPowerIso m e).symm = exteriorPowerIso m e.symm :=
  LinearIsometryEquiv.toLinearEquiv_injective rfl

@[simp]
theorem exteriorPowerIso_refl (m : ℕ) :
    exteriorPowerIso m (LinearIsometryEquiv.refl ℝ E) =
      LinearIsometryEquiv.refl ℝ (⋀[ℝ]^m E) := by
  ext x
  simp [exteriorPowerIso_apply]

@[simp]
theorem exteriorPowerIso_trans (m : ℕ) (e₁ : E ≃ₗᵢ[ℝ] F) (e₂ : F ≃ₗᵢ[ℝ] G) :
    exteriorPowerIso m (e₁.trans e₂) =
      (exteriorPowerIso m e₁).trans (exteriorPowerIso m e₂) := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  exact LinearEquiv.exteriorPower_trans e₁.toLinearEquiv e₂.toLinearEquiv m

/-- Group homomorphism pushing an orthogonal `K`-representation to its `m`-th exterior power. -/
noncomputable def exteriorPowerHom {K : Type*} [Group K] (m : ℕ)
    (ρ : K →* (E ≃ₗᵢ[ℝ] E)) : K →* (⋀[ℝ]^m E ≃ₗᵢ[ℝ] ⋀[ℝ]^m E) where
  toFun g := exteriorPowerIso m (ρ g)
  map_one' := by
    rw [map_one]
    exact exteriorPowerIso_refl m
  map_mul' g h := by
    ext x
    simp [map_mul, LinearIsometryEquiv.mul_def, exteriorPowerIso_apply]

@[simp, grind =]
theorem exteriorPowerHom_apply {K : Type*} [Group K] (m : ℕ)
    (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (g : K) (x : ⋀[ℝ]^m E) :
    exteriorPowerHom m ρ g x = _root_.exteriorPower.map m (ρ g).toLinearMap x :=
  exteriorPowerIso_apply m (ρ g) x

@[simp, grind =]
theorem exteriorPowerHom_symm_apply {K : Type*} [Group K] (m : ℕ)
    (ρ : K →* (E ≃ₗᵢ[ℝ] E)) (g : K) (x : ⋀[ℝ]^m E) :
    (exteriorPowerHom m ρ g).symm x = _root_.exteriorPower.map m (ρ g).symm.toLinearMap x :=
  exteriorPowerIso_apply m (ρ g).symm x

end ExteriorPower

/-! ### Hilbert–Schmidt inner product, carrier, and minor sum-of-squares formula -/

/-- Type wrapper equipping `E →ₗ[ℝ] F` with the Hilbert–Schmidt `InnerProductSpace ℝ` structure. -/
@[expose]
def HilbertSchmidt (E F : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :
    Type _ :=
  E →ₗ[ℝ] F

section HilbertSchmidtAlgebraic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

namespace HilbertSchmidt

/-- Equivalence from `E →ₗ[ℝ] F` to `HilbertSchmidt E F`. -/
def toHS : (E →ₗ[ℝ] F) ≃ HilbertSchmidt E F := Equiv.refl _

/-- Equivalence from `HilbertSchmidt E F` to `E →ₗ[ℝ] F`. -/
def ofHS : HilbertSchmidt E F ≃ (E →ₗ[ℝ] F) := Equiv.refl _

@[simp, grind =]
theorem ofHS_toHS (T : E →ₗ[ℝ] F) : ofHS (toHS T) = T := by rfl

@[simp, grind =]
theorem toHS_ofHS (T : HilbertSchmidt E F) : toHS (ofHS T) = T := by rfl

instance instAddCommGroup : AddCommGroup (HilbertSchmidt E F) :=
  inferInstanceAs (AddCommGroup (E →ₗ[ℝ] F))

instance instModule : Module ℝ (HilbertSchmidt E F) :=
  inferInstanceAs (Module ℝ (E →ₗ[ℝ] F))

instance instFiniteDimensional [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (HilbertSchmidt E F) :=
  inferInstanceAs (FiniteDimensional ℝ (E →ₗ[ℝ] F))

@[simp] theorem ofHS_zero : ofHS (0 : HilbertSchmidt E F) = 0 := by rfl
@[simp] theorem ofHS_add (S T : HilbertSchmidt E F) : ofHS (S + T) = ofHS S + ofHS T := by rfl
@[simp] theorem ofHS_smul (c : ℝ) (T : HilbertSchmidt E F) : ofHS (c • T) = c • ofHS T := by rfl
@[simp] theorem toHS_zero : toHS (0 : E →ₗ[ℝ] F) = 0 := by rfl
@[simp] theorem toHS_add (S T : E →ₗ[ℝ] F) : toHS (S + T) = toHS S + toHS T := by rfl
@[simp] theorem toHS_smul (c : ℝ) (T : E →ₗ[ℝ] F) : toHS (c • T) = c • toHS T := by rfl

/-- Linear equivalence between `E →ₗ[ℝ] F` and `HilbertSchmidt E F`. -/
def linearEquiv : (E →ₗ[ℝ] F) ≃ₗ[ℝ] HilbertSchmidt E F := LinearEquiv.refl ℝ (E →ₗ[ℝ] F)

@[simp] theorem linearEquiv_apply (T : E →ₗ[ℝ] F) : linearEquiv T = toHS T := by rfl
@[simp] theorem linearEquiv_symm_apply (T : HilbertSchmidt E F) :
    linearEquiv.symm T = ofHS T := by rfl

end HilbertSchmidt

end HilbertSchmidtAlgebraic

section HilbertSchmidtMetric

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The Hilbert–Schmidt inner product `(S.adjoint ∘ₗ T).trace` on `E →ₗ[ℝ] F` between
finite-dimensional real inner product spaces. -/
noncomputable def hilbertSchmidtInner (S T : E →ₗ[ℝ] F) : ℝ :=
  LinearMap.trace ℝ E (S.adjoint ∘ₗ T)

theorem hilbertSchmidtInner_def (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S T = LinearMap.trace ℝ E (S.adjoint ∘ₗ T) := by
  rfl

/-- The squared Hilbert–Schmidt norm `hilbertSchmidtInner T T` of a linear map `T : E →ₗ[ℝ] F`. -/
noncomputable def hilbertSchmidtNormSq (T : E →ₗ[ℝ] F) : ℝ :=
  hilbertSchmidtInner T T

theorem hilbertSchmidtNormSq_def (T : E →ₗ[ℝ] F) :
    hilbertSchmidtNormSq T = hilbertSchmidtInner T T := by
  rfl

/-- In any orthonormal basis `a` of `E`, the Hilbert–Schmidt inner product of `S, T : E →ₗ[ℝ] F`
equals `∑ i, ⟪S (a i), T (a i)⟫`. -/
theorem hilbertSchmidtInner_eq_sum_inner {ι : Type*} [Fintype ι]
    (a : OrthonormalBasis ι ℝ E) (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S T = ∑ i, ⟪S (a i), T (a i)⟫ := by
  classical
  rw [hilbertSchmidtInner_def, LinearMap.trace_eq_matrix_trace ℝ a.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, a.repr_apply_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- In any orthonormal bases `a` of `E` and `b` of `F`, the Hilbert–Schmidt inner product is the
sum of entrywise products of the matrices of `S` and `T`. -/
theorem hilbertSchmidtInner_eq_sum_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F) (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S T =
      ∑ i, ∑ j, LinearMap.toMatrix a.toBasis b.toBasis S j i *
        LinearMap.toMatrix a.toBasis b.toBasis T j i := by
  rw [hilbertSchmidtInner_eq_sum_inner a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.inner_eq_sum_repr]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [LinearMap.toMatrix_apply]

/-- In any orthonormal basis `a` of `E`, `hilbertSchmidtNormSq T = ∑ i, ‖T (a i)‖ ^ 2`. -/
theorem hilbertSchmidtNormSq_eq_sum_norm_sq {ι : Type*} [Fintype ι]
    (a : OrthonormalBasis ι ℝ E) (T : E →ₗ[ℝ] F) :
    hilbertSchmidtNormSq T = ∑ i, ‖T (a i)‖ ^ 2 := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_eq_sum_inner a]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (T (a i))

/-- In any orthonormal bases `a` of `E` and `b` of `F`, `hilbertSchmidtNormSq T` is the sum of
squares of the entries of `LinearMap.toMatrix a.toBasis b.toBasis T`. -/
theorem hilbertSchmidtNormSq_eq_sum_sq_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F) (T : E →ₗ[ℝ] F) :
    hilbertSchmidtNormSq T = ∑ j, ∑ i, (LinearMap.toMatrix a.toBasis b.toBasis T j i) ^ 2 := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_eq_sum_toMatrix a b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hilbertSchmidtInner_comm (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S T = hilbertSchmidtInner T S := by
  rw [hilbertSchmidtInner_eq_sum_inner (stdOrthonormalBasis ℝ E),
    hilbertSchmidtInner_eq_sum_inner (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

@[simp]
theorem hilbertSchmidtInner_add_left (S₁ S₂ T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner (S₁ + S₂) T = hilbertSchmidtInner S₁ T + hilbertSchmidtInner S₂ T := by
  simp [hilbertSchmidtInner_def, map_add, LinearMap.add_comp]

@[simp]
theorem hilbertSchmidtInner_add_right (S T₁ T₂ : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S (T₁ + T₂) = hilbertSchmidtInner S T₁ + hilbertSchmidtInner S T₂ := by
  simp [hilbertSchmidtInner_def, LinearMap.comp_add]

@[simp]
theorem hilbertSchmidtInner_smul_left (c : ℝ) (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner (c • S) T = c * hilbertSchmidtInner S T := by
  simp [hilbertSchmidtInner_def, LinearMap.smul_comp]

@[simp]
theorem hilbertSchmidtInner_smul_right (c : ℝ) (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S (c • T) = c * hilbertSchmidtInner S T := by
  simp [hilbertSchmidtInner_def, LinearMap.comp_smul]

@[simp]
theorem hilbertSchmidtInner_zero_left (T : E →ₗ[ℝ] F) : hilbertSchmidtInner 0 T = 0 := by
  simp [hilbertSchmidtInner_def]

@[simp]
theorem hilbertSchmidtInner_zero_right (S : E →ₗ[ℝ] F) : hilbertSchmidtInner S 0 = 0 := by
  simp [hilbertSchmidtInner_def]

theorem hilbertSchmidtNormSq_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ hilbertSchmidtNormSq T := by
  rw [hilbertSchmidtNormSq_eq_sum_norm_sq (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem hilbertSchmidtNormSq_eq_zero_iff {T : E →ₗ[ℝ] F} :
    hilbertSchmidtNormSq T = 0 ↔ T = 0 := by
  let a := stdOrthonormalBasis ℝ E
  rw [hilbertSchmidtNormSq_eq_sum_norm_sq a,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ a.toBasis.ext fun i ↦ ?_, fun h _ _ ↦ by simp [h]⟩
  simpa using h i (Finset.mem_univ i)

/-- Taking adjoints preserves the Hilbert–Schmidt inner product. -/
theorem hilbertSchmidtInner_adjoint (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner S.adjoint T.adjoint = hilbertSchmidtInner S T := by
  classical
  let a := stdOrthonormalBasis ℝ E
  let b := stdOrthonormalBasis ℝ F
  rw [hilbertSchmidtInner_eq_sum_toMatrix b a S.adjoint T.adjoint,
    hilbertSchmidtInner_eq_sum_toMatrix a b S T,
    LinearMap.toMatrix_adjoint a b S, LinearMap.toMatrix_adjoint a b T, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [conjTranspose_apply]

/-- Taking adjoints preserves the squared Hilbert–Schmidt norm. -/
@[simp, grind =]
theorem hilbertSchmidtNormSq_adjoint (T : E →ₗ[ℝ] F) :
    hilbertSchmidtNormSq T.adjoint = hilbertSchmidtNormSq T :=
  hilbertSchmidtInner_adjoint T T

/-- Conjugation of linear maps by linear isometry equivalences preserves the Hilbert–Schmidt inner
product. -/
theorem hilbertSchmidtInner_comp_linearIsometryEquiv (eE : G ≃ₗᵢ[ℝ] E) (eF : F ≃ₗᵢ[ℝ] H)
    (S T : E →ₗ[ℝ] F) :
    hilbertSchmidtInner (eF.toLinearMap ∘ₗ S ∘ₗ eE.toLinearMap)
      (eF.toLinearMap ∘ₗ T ∘ₗ eE.toLinearMap) = hilbertSchmidtInner S T := by
  let a := stdOrthonormalBasis ℝ G
  rw [hilbertSchmidtInner_eq_sum_inner a, hilbertSchmidtInner_eq_sum_inner (a.map eE)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [LinearMap.comp_apply, eF.inner_map_map]

namespace HilbertSchmidt

noncomputable instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (HilbertSchmidt E F) where
  inner S T := hilbertSchmidtInner (ofHS S) (ofHS T)
  conj_inner_symm S T := by simpa using hilbertSchmidtInner_comm (ofHS T) (ofHS S)
  re_inner_nonneg T := by
    simpa [hilbertSchmidtNormSq_def] using hilbertSchmidtNormSq_nonneg (ofHS T)
  add_left S₁ S₂ T := by
    rw [ofHS_add]
    exact hilbertSchmidtInner_add_left (ofHS S₁) (ofHS S₂) (ofHS T)
  smul_left S T c := by simp
  definite T hT := by
    rw [← hilbertSchmidtNormSq_def] at hT
    exact ofHS.injective (by simpa using hilbertSchmidtNormSq_eq_zero_iff.mp hT)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertSchmidt E F) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (HilbertSchmidt E F) :=
  InnerProductSpace.ofCore _

@[grind =]
theorem inner_def (S T : HilbertSchmidt E F) :
    ⟪S, T⟫ = hilbertSchmidtInner (ofHS S) (ofHS T) := by
  rfl

@[simp, grind =]
theorem norm_sq_eq (T : HilbertSchmidt E F) :
    ‖T‖ ^ 2 = hilbertSchmidtNormSq (ofHS T) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, hilbertSchmidtNormSq_def]

/-- Given orthonormal bases `a` of `E` and `b` of `F`, the rank-one operators `x ↦ ⟪a i, x⟫ • b j`
form an orthonormal basis of `HilbertSchmidt E F`. -/
noncomputable def orthonormalBasis {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F) :
    OrthonormalBasis (κ × ι) ℝ (HilbertSchmidt E F) := by
  let e : HilbertSchmidt E F ≃ₗ[ℝ] Matrix κ ι ℝ :=
    linearEquiv.symm.trans (LinearMap.toMatrix a.toBasis b.toBasis)
  let B : Basis (κ × ι) ℝ (HilbertSchmidt E F) := (Matrix.stdBasis ℝ κ ι).map e.symm
  refine B.toOrthonormalBasis ?_
  rw [orthonormal_iff_ite]
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [inner_def, hilbertSchmidtInner_eq_sum_toMatrix a b]
  have hB : ∀ p : κ × ι,
      LinearMap.toMatrix a.toBasis b.toBasis (ofHS (B p)) = Matrix.stdBasis ℝ κ ι p :=
    fun p ↦ by simp [B, e]
  rw [hB, hB]
  simp only [Matrix.stdBasis_eq_single, Matrix.single_apply, Prod.mk.injEq]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single i₁, Finset.sum_eq_single j₁]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : j₁ = j ∧ i₁ = i
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬(j₂ = j₁ ∧ i₂ = i₁) := fun ⟨hj, hi⟩ ↦ h ⟨hj.symm, hi.symm⟩
      simp [h2]
    · simp [h1]

@[simp]
theorem repr_orthonormalBasis_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F)
    (T : HilbertSchmidt E F) (p : κ × ι) :
    (orthonormalBasis a b).repr T p = ⟪b p.1, ofHS T (a p.2)⟫ := by
  rw [OrthonormalBasis.repr_apply_apply, inner_def, hilbertSchmidtInner_eq_sum_toMatrix a b]
  have hB : ∀ j i, LinearMap.toMatrix a.toBasis b.toBasis (ofHS (orthonormalBasis a b p)) j i =
      Matrix.single p.1 p.2 (1 : ℝ) j i := fun j i ↦ by
    have h1 : LinearMap.toMatrix a.toBasis b.toBasis (ofHS (orthonormalBasis a b p)) =
        Matrix.stdBasis ℝ κ ι p := by
      rw [orthonormalBasis, Basis.coe_toOrthonormalBasis]
      simp
    rw [h1, Matrix.stdBasis_eq_single]
  simp_rw [hB]
  rw [Finset.sum_eq_single p.2, Finset.sum_eq_single p.1]
  · simp [LinearMap.toMatrix_apply, b.repr_apply_apply]
  · intro j _ hj; simp [Ne.symm hj]
  · simp
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
  · simp

/-- Conjugating `T : HilbertSchmidt E F` by `eE : E ≃ₗᵢ[ℝ] E` on the right (via `eE.symm`) and
`eF : F ≃ₗᵢ[ℝ] F` on the left is a linear isometry equivalence of `HilbertSchmidt E F`. -/
noncomputable def conjLinearIsometryEquiv (eE : E ≃ₗᵢ[ℝ] E) (eF : F ≃ₗᵢ[ℝ] F) :
    HilbertSchmidt E F ≃ₗᵢ[ℝ] HilbertSchmidt E F :=
  (linearEquiv.symm.trans <|
    (LinearEquiv.arrowCongr eE.toLinearEquiv eF.toLinearEquiv).trans linearEquiv).isometryOfInner
    fun S T ↦ by
      rw [inner_def, inner_def]
      simp only [LinearEquiv.trans_apply, linearEquiv_symm_apply, linearEquiv_apply, ofHS_toHS]
      exact hilbertSchmidtInner_comp_linearIsometryEquiv eE.symm eF (ofHS S) (ofHS T)

@[simp, grind =]
theorem ofHS_conjLinearIsometryEquiv_apply (eE : E ≃ₗᵢ[ℝ] E) (eF : F ≃ₗᵢ[ℝ] F)
    (T : HilbertSchmidt E F) (x : E) :
    ofHS (conjLinearIsometryEquiv eE eF T) x = eF (ofHS T (eE.symm x)) := by
  rfl

/-- Natural orthogonal `K`-representation on `HilbertSchmidt E F` induced by orthogonal
representations `ρE` on `E` and `ρF` on `F`, acting by `(g • T)(x) = ρF g (T ((ρE g)⁻¹ x))`. -/
noncomputable def homRep {K : Type*} [Group K]
    (ρE : K →* (E ≃ₗᵢ[ℝ] E)) (ρF : K →* (F ≃ₗᵢ[ℝ] F)) :
    K →* (HilbertSchmidt E F ≃ₗᵢ[ℝ] HilbertSchmidt E F) where
  toFun g := conjLinearIsometryEquiv (ρE g) (ρF g)
  map_one' := by
    ext T : 1
    apply ofHS.injective
    ext x
    simp [map_one]
    rfl
  map_mul' g h := by
    ext T : 1
    apply ofHS.injective
    ext x
    simp [map_mul, LinearIsometryEquiv.mul_def]

@[simp, grind =]
theorem ofHS_homRep_apply {K : Type*} [Group K]
    (ρE : K →* (E ≃ₗᵢ[ℝ] E)) (ρF : K →* (F ≃ₗᵢ[ℝ] F))
    (g : K) (T : HilbertSchmidt E F) (x : E) :
    ofHS (homRep ρE ρF g T) x = ρF g (ofHS T ((ρE g).symm x)) := by
  rfl

end HilbertSchmidt

/-! ### Sum of squared minors and transpose symmetry for exterior power maps -/

/-- For any linear map `T : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces with
linearly ordered orthonormal bases `a` and `b`, the squared Hilbert–Schmidt norm of
`exteriorPower.map m T` is the sum of squares of all `m × m` minors of the matrix of `T`. -/
theorem hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (T : E →ₗ[ℝ] F) (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ F) (m : ℕ) :
    hilbertSchmidtNormSq (_root_.exteriorPower.map m T) =
      ∑ I : powersetCard ι m, ∑ J : powersetCard κ m,
        ((LinearMap.toMatrix a.toBasis b.toBasis T).submatrix
          (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det ^ 2 := by
  rw [hilbertSchmidtNormSq_eq_sum_sq_toMatrix (a.exteriorPower m) (b.exteriorPower m)
    (_root_.exteriorPower.map m T), Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.toBasis_exteriorPower,
    Basis.toMatrix_exteriorPower_map]
  have hdet :
      (Matrix.of fun i j : Fin m ↦
        LinearMap.toMatrix a.toBasis b.toBasis T (ofFinEmbEquiv.symm J j)
          (ofFinEmbEquiv.symm I i)).det =
      ((LinearMap.toMatrix a.toBasis b.toBasis T).submatrix
        (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I)).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hdet]

/-- The squared Hilbert–Schmidt norm of `exteriorPower.map m T` is invariant under replacing `T`
by its adjoint `T.adjoint` (symmetry under matrix transpose). -/
theorem hilbertSchmidtNormSq_exteriorPower_map_adjoint (T : E →ₗ[ℝ] F) (m : ℕ) :
    hilbertSchmidtNormSq (_root_.exteriorPower.map m T) =
      hilbertSchmidtNormSq (_root_.exteriorPower.map m T.adjoint) := by
  classical
  let a : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F := stdOrthonormalBasis ℝ F
  rw [hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors T a b m,
    hilbertSchmidtNormSq_exteriorPower_map_eq_sum_sq_minors T.adjoint b a m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  rw [LinearMap.toMatrix_adjoint a b T]
  have hsub :
      ((LinearMap.toMatrix a.toBasis b.toBasis T)ᴴ.submatrix
        (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)) =
      ((LinearMap.toMatrix a.toBasis b.toBasis T).submatrix
        (ofFinEmbEquiv.symm J) (ofFinEmbEquiv.symm I))ᵀ := by
    ext
    simp
  rw [hsub, Matrix.det_transpose]

end HilbertSchmidtMetric

/-! ### Polynomial maps, orthogonal `K`-covariants, and sums of squares -/

section PolynomialCovariants

private noncomputable def basisChangePoly {W V ι₀ κ₀ ι κ : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V] [Fintype κ₀] [Fintype ι]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) (bW : Basis ι ℝ W) (bV : Basis κ ℝ V)
    (P₀ : κ₀ → MvPolynomial ι₀ ℝ) (j : κ) : MvPolynomial ι ℝ :=
  ∑ j₀ : κ₀, MvPolynomial.C (bV.repr (bV₀ j₀) j) *
    MvPolynomial.aeval (fun i₀ ↦ ∑ i : ι, MvPolynomial.C (bW₀.repr (bW i) i₀) * MvPolynomial.X i)
      (P₀ j₀)

private lemma eval_basisChangePoly {W V ι₀ κ₀ ι κ : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V] [Fintype κ₀] [Fintype ι]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) (bW : Basis ι ℝ W) (bV : Basis κ ℝ V)
    {φ : W → V} (P₀ : κ₀ → MvPolynomial ι₀ ℝ)
    (hP₀ : ∀ (j₀ : κ₀) (x : W), bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) (P₀ j₀))
    (j : κ) (x : W) :
    bV.repr (φ x) j =
      MvPolynomial.eval (bW.repr x) (basisChangePoly bW₀ bV₀ bW bV P₀ j) := by
  let L : ι₀ → MvPolynomial ι ℝ :=
    fun i₀ ↦ ∑ i : ι, MvPolynomial.C (bW₀.repr (bW i) i₀) * MvPolynomial.X i
  have hL_eval : ∀ i₀, MvPolynomial.eval (bW.repr x) (L i₀) = bW₀.repr x i₀ := fun i₀ ↦ by
    have hx := congrArg (bW₀.coord i₀) (bW.sum_repr x).symm
    rw [map_sum] at hx
    simp only [Basis.coord_apply, map_smul, smul_eq_mul] at hx
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hx]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv := congrArg (bV.coord j) (bV₀.sum_repr (φ x)).symm
  rw [map_sum] at hv
  simp only [Basis.coord_apply, map_smul, smul_eq_mul] at hv
  rw [hv, basisChangePoly, map_sum]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C]
  have haeval : MvPolynomial.eval (bW.repr x) (MvPolynomial.aeval L (P₀ j₀)) =
      MvPolynomial.eval (bW₀.repr x) (P₀ j₀) := by
    change (MvPolynomial.aeval (R := ℝ) (bW.repr x)) (MvPolynomial.aeval L (P₀ j₀)) =
      (MvPolynomial.aeval (R := ℝ) (bW₀.repr x)) (P₀ j₀)
    rw [← AlgHom.comp_apply]
    congr 1
    exact MvPolynomial.algHom_ext fun i₀ ↦ by simpa using hL_eval i₀
  rw [haeval, hP₀ j₀ x, mul_comm]

private lemma basis_change_homogeneous {W V ι₀ κ₀ ι κ : Type*}
    [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V] [Finite κ₀] [Finite ι]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) (bW : Basis ι ℝ W) (bV : Basis κ ℝ V)
    {d : ℕ} {φ : W → V}
    (h₀ : ∀ j₀ : κ₀, ∃ P₀ : MvPolynomial ι₀ ℝ, P₀.IsHomogeneous d ∧
      ∀ x : W, bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) P₀) (j : κ) :
    ∃ P : MvPolynomial ι ℝ, P.IsHomogeneous d ∧
      ∀ x : W, bV.repr (φ x) j = MvPolynomial.eval (bW.repr x) P := by
  cases nonempty_fintype κ₀
  cases nonempty_fintype ι
  choose P₀ hP₀_hom hP₀_eval using h₀
  refine ⟨basisChangePoly bW₀ bV₀ bW bV P₀ j, ?_,
    eval_basisChangePoly bW₀ bV₀ bW bV P₀ hP₀_eval j⟩
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j₀ _ ↦ ?_
  have h1 : (MvPolynomial.aeval
      (fun i₀ ↦ ∑ i : ι, MvPolynomial.C (bW₀.repr (bW i) i₀) * MvPolynomial.X i)
      (P₀ j₀)).IsHomogeneous d := by
    simpa only [one_mul] using (hP₀_hom j₀).aeval _ fun i₀ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
        MvPolynomial.isHomogeneous_C_mul_X (bW₀.repr (bW i) i₀) i
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ (bV.repr (bV₀ j₀) j)).mul h1

section PolynomialMaps

variable (W : Type u) (V : Type v) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A map `φ : W → V` between finite-dimensional real vector spaces is polynomial if in the
canonical `Fin (finrank)` bases of `W` and `V` (and equivalently in every pair of finite bases, see
`IsPolynomialMap.eval_basis` and `isPolynomialMap_iff_basis`), each coordinate is given by
evaluating a real multivariate polynomial on the coordinates of `x`. -/
def IsPolynomialMap (φ : W → V) : Prop :=
  ∀ j : Fin (Module.finrank ℝ V),
    ∃ P : MvPolynomial (Fin (Module.finrank ℝ W)) ℝ,
      ∀ x : W, (Module.finBasis ℝ V).repr (φ x) j =
        MvPolynomial.eval ((Module.finBasis ℝ W).repr x) P

/-- A map `φ : W → V` between finite-dimensional real vector spaces is homogeneous polynomial of
degree `d` if in the canonical `Fin (finrank)` bases of `W` and `V` (and equivalently in every pair
of finite bases, see `IsHomogeneousPolynomialMap.eval_basis` and
`isHomogeneousPolynomialMap_iff_basis`), each coordinate is given by evaluating a homogeneous
polynomial of degree `d` on the coordinates of `x`. -/
def IsHomogeneousPolynomialMap (d : ℕ) (φ : W → V) : Prop :=
  ∀ j : Fin (Module.finrank ℝ V),
    ∃ P : MvPolynomial (Fin (Module.finrank ℝ W)) ℝ, P.IsHomogeneous d ∧
      ∀ x : W, (Module.finBasis ℝ V).repr (φ x) j =
        MvPolynomial.eval ((Module.finBasis ℝ W).repr x) P

variable {W V}

theorem isPolynomialMap_def {φ : W → V} :
    IsPolynomialMap W V φ ↔
      ∀ j : Fin (Module.finrank ℝ V),
        ∃ P : MvPolynomial (Fin (Module.finrank ℝ W)) ℝ,
          ∀ x : W, (Module.finBasis ℝ V).repr (φ x) j =
            MvPolynomial.eval ((Module.finBasis ℝ W).repr x) P :=
  Iff.rfl

theorem isHomogeneousPolynomialMap_def {d : ℕ} {φ : W → V} :
    IsHomogeneousPolynomialMap W V d φ ↔
      ∀ j : Fin (Module.finrank ℝ V),
        ∃ P : MvPolynomial (Fin (Module.finrank ℝ W)) ℝ, P.IsHomogeneous d ∧
          ∀ x : W, (Module.finBasis ℝ V).repr (φ x) j =
            MvPolynomial.eval ((Module.finBasis ℝ W).repr x) P :=
  Iff.rfl

theorem IsHomogeneousPolynomialMap.isPolynomialMap {d : ℕ} {φ : W → V}
    (hφ : IsHomogeneousPolynomialMap W V d φ) : IsPolynomialMap W V φ :=
  fun j ↦ let ⟨P, _, hP⟩ := hφ j; ⟨P, hP⟩

/-- In every pair of bases `bW` of `W` and `bV` of `V`, the coordinates of a homogeneous polynomial
map of degree `d` are homogeneous polynomials of degree `d`. -/
theorem IsHomogeneousPolynomialMap.eval_basis {ι κ : Type*} [Finite ι]
    {d : ℕ} {φ : W → V} (hφ : IsHomogeneousPolynomialMap W V d φ)
    (bW : Basis ι ℝ W) (bV : Basis κ ℝ V) (j : κ) :
    ∃ P : MvPolynomial ι ℝ, P.IsHomogeneous d ∧
      ∀ x : W, bV.repr (φ x) j = MvPolynomial.eval (bW.repr x) P :=
  basis_change_homogeneous (Module.finBasis ℝ W) (Module.finBasis ℝ V) bW bV hφ j

/-- Basis-independence criterion for `IsHomogeneousPolynomialMap`: if the coordinates of `φ` with
respect to one pair of bases `(bW₀, bV₀)` are homogeneous polynomials of degree `d`, then `φ` is a
homogeneous polynomial map of degree `d`. -/
theorem isHomogeneousPolynomialMap_of_basis {ι₀ κ₀ : Type*} [Finite κ₀]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) {d : ℕ} {φ : W → V}
    (h₀ : ∀ j₀ : κ₀, ∃ P₀ : MvPolynomial ι₀ ℝ, P₀.IsHomogeneous d ∧
      ∀ x : W, bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) P₀) :
    IsHomogeneousPolynomialMap W V d φ :=
  fun j ↦ basis_change_homogeneous bW₀ bV₀ (Module.finBasis ℝ W) (Module.finBasis ℝ V) h₀ j

/-- Basis-independence equivalence for `IsHomogeneousPolynomialMap`. -/
theorem isHomogeneousPolynomialMap_iff_basis {ι₀ κ₀ : Type*} [Finite ι₀] [Finite κ₀]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) {d : ℕ} {φ : W → V} :
    IsHomogeneousPolynomialMap W V d φ ↔
      ∀ j₀ : κ₀, ∃ P₀ : MvPolynomial ι₀ ℝ, P₀.IsHomogeneous d ∧
        ∀ x : W, bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) P₀ :=
  ⟨fun h j₀ ↦ h.eval_basis bW₀ bV₀ j₀, isHomogeneousPolynomialMap_of_basis bW₀ bV₀⟩

/-- In every pair of bases `bW` of `W` and `bV` of `V`, the coordinates of a polynomial map are
given by multivariate polynomials. -/
theorem IsPolynomialMap.eval_basis {ι κ : Type*} [Finite ι]
    {φ : W → V} (hφ : IsPolynomialMap W V φ)
    (bW : Basis ι ℝ W) (bV : Basis κ ℝ V) (j : κ) :
    ∃ P : MvPolynomial ι ℝ, ∀ x : W, bV.repr (φ x) j = MvPolynomial.eval (bW.repr x) P := by
  cases nonempty_fintype ι
  choose P₀ hP₀ using hφ
  exact ⟨basisChangePoly (Module.finBasis ℝ W) (Module.finBasis ℝ V) bW bV P₀ j,
    eval_basisChangePoly (Module.finBasis ℝ W) (Module.finBasis ℝ V) bW bV P₀ hP₀ j⟩

/-- Basis-independence criterion for `IsPolynomialMap`: polynomiality in one pair of bases implies
polynomiality in every pair of bases. -/
theorem isPolynomialMap_of_basis {ι₀ κ₀ : Type*} [Finite κ₀]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) {φ : W → V}
    (h₀ : ∀ j₀ : κ₀, ∃ P₀ : MvPolynomial ι₀ ℝ,
      ∀ x : W, bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) P₀) :
    IsPolynomialMap W V φ := by
  cases nonempty_fintype κ₀
  choose P₀ hP₀ using h₀
  exact fun j ↦ ⟨basisChangePoly bW₀ bV₀ (Module.finBasis ℝ W) (Module.finBasis ℝ V) P₀ j,
    eval_basisChangePoly bW₀ bV₀ (Module.finBasis ℝ W) (Module.finBasis ℝ V) P₀ hP₀ j⟩

/-- Basis-independence equivalence for `IsPolynomialMap`. -/
theorem isPolynomialMap_iff_basis {ι₀ κ₀ : Type*} [Finite ι₀] [Finite κ₀]
    (bW₀ : Basis ι₀ ℝ W) (bV₀ : Basis κ₀ ℝ V) {φ : W → V} :
    IsPolynomialMap W V φ ↔
      ∀ j₀ : κ₀, ∃ P₀ : MvPolynomial ι₀ ℝ,
        ∀ x : W, bV₀.repr (φ x) j₀ = MvPolynomial.eval (bW₀.repr x) P₀ :=
  ⟨fun h j₀ ↦ h.eval_basis bW₀ bV₀ j₀, isPolynomialMap_of_basis bW₀ bV₀⟩

/-- Every linear map between finite-dimensional real vector spaces is a homogeneous polynomial map
of degree `1`. -/
theorem isHomogeneousPolynomialMap_linearMap_one (L : W →ₗ[ℝ] V) :
    IsHomogeneousPolynomialMap W V 1 L := by
  let bW := Module.finBasis ℝ W
  let bV := Module.finBasis ℝ V
  intro j
  refine ⟨∑ i, MvPolynomial.C (bV.repr (L (bW i)) j) * MvPolynomial.X i,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ i, fun x ↦ ?_⟩
  have hx := congrArg ((bV.coord j).comp L) (bW.sum_repr x).symm
  rw [map_sum] at hx
  simp only [LinearMap.comp_apply, Basis.coord_apply, map_smul, smul_eq_mul] at hx
  rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

theorem isPolynomialMap_linearMap (L : W →ₗ[ℝ] V) : IsPolynomialMap W V L :=
  (isHomogeneousPolynomialMap_linearMap_one L).isPolynomialMap

end PolynomialMaps

private lemma norm_sq_eq_sum_sq_inner {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (e : OrthonormalBasis ι ℝ V) (v : V) :
    ‖v‖ ^ 2 = ∑ i : ι, ⟪e i, v⟫ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (e.sum_sq_inner_right v).symm

section OrthogonalCovariants

variable {K W V : Type*} [Group K]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρW : K →* (W ≃ₗᵢ[ℝ] W)) (ρV : K →* (V ≃ₗᵢ[ℝ] V))

/-- A map `φ : W → V` between orthogonal `K`-representations is a polynomial `K`-covariant if `φ`
is polynomial and `K`-equivariant: `φ (ρW g x) = ρV g (φ x)` for all `g : K` and `x : W`. -/
def IsCovariant (φ : W → V) : Prop :=
  IsPolynomialMap W V φ ∧ ∀ (g : K) (x : W), φ (ρW g x) = ρV g (φ x)

/-- A map `φ : W → V` is a homogeneous polynomial `K`-covariant of degree `d` if it is a
homogeneous polynomial map of degree `d` and is `K`-equivariant. -/
def IsHomogeneousCovariant (d : ℕ) (φ : W → V) : Prop :=
  IsHomogeneousPolynomialMap W V d φ ∧ ∀ (g : K) (x : W), φ (ρW g x) = ρV g (φ x)

@[grind =]
theorem isCovariant_iff {φ : W → V} :
    IsCovariant ρW ρV φ ↔ IsPolynomialMap W V φ ∧ ∀ (g : K) (x : W), φ (ρW g x) = ρV g (φ x) :=
  Iff.rfl

@[grind =]
theorem isHomogeneousCovariant_iff {d : ℕ} {φ : W → V} :
    IsHomogeneousCovariant ρW ρV d φ ↔
      IsHomogeneousPolynomialMap W V d φ ∧ ∀ (g : K) (x : W), φ (ρW g x) = ρV g (φ x) :=
  Iff.rfl

variable {ρW ρV}

theorem IsHomogeneousCovariant.isCovariant {d : ℕ} {φ : W → V}
    (hφ : IsHomogeneousCovariant ρW ρV d φ) : IsCovariant ρW ρV φ :=
  ⟨IsHomogeneousPolynomialMap.isPolynomialMap hφ.1, hφ.2⟩

theorem IsCovariant.map_action {φ : W → V} (hφ : IsCovariant ρW ρV φ) (g : K) (x : W) :
    φ (ρW g x) = ρV g (φ x) :=
  hφ.2 g x

/-- If `φ : W → V` is a `K`-covariant between orthogonal `K`-modules, then `F(x) = ‖φ x‖ ^ 2`
(`= ⟪φ x, φ x⟫`) is `K`-invariant. -/
theorem IsCovariant.norm_sq_invariant {φ : W → V} (hφ : IsCovariant ρW ρV φ)
    (g : K) (x : W) : ‖φ (ρW g x)‖ ^ 2 = ‖φ x‖ ^ 2 := by
  rw [hφ.map_action, LinearIsometryEquiv.norm_map]

/-- If `φ : W → V` is a `K`-covariant between orthogonal `K`-modules, then `x ↦ ⟪φ x, φ x⟫` is
`K`-invariant. -/
theorem IsCovariant.inner_self_invariant {φ : W → V} (hφ : IsCovariant ρW ρV φ)
    (g : K) (x : W) : ⟪φ (ρW g x), φ (ρW g x)⟫ = ⟪φ x, φ x⟫ := by
  rw [hφ.map_action, LinearIsometryEquiv.inner_map_map]

/-- For a polynomial map `φ : W → V` and any basis `bW` of `W` and orthonormal basis `e` of `V`,
`x ↦ ‖φ x‖ ^ 2` is represented by a sum-of-squares polynomial in `bW.repr x`. -/
theorem IsPolynomialMap.exists_sum_sq_mvPolynomial_norm_sq {ι κ : Type*} [Finite ι] [Fintype κ]
    {φ : W → V} (hφ : IsPolynomialMap W V φ) (bW : Basis ι ℝ W) (e : OrthonormalBasis κ ℝ V) :
    ∃ P : κ → MvPolynomial ι ℝ,
      (∀ j x, ⟪e j, φ x⟫ = MvPolynomial.eval (bW.repr x) (P j)) ∧
      ∀ x, ‖φ x‖ ^ 2 = MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2) := by
  choose P hP using fun j ↦ hφ.eval_basis bW e.toBasis j
  refine ⟨P, fun j x ↦ by simpa [e.repr_apply_apply] using hP j x, fun x ↦ ?_⟩
  rw [norm_sq_eq_sum_sq_inner e (φ x), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ⟪e j, φ x⟫ = MvPolynomial.eval (bW.repr x) (P j) := by
    simpa [e.repr_apply_apply] using hP j x
  rw [hj, map_pow]

/-- If `φ : W → V` is a polynomial `K`-covariant, then relative to every basis `bW` of `W` and
orthonormal basis `e` of `V`, `x ↦ ‖φ x‖ ^ 2` is `K`-invariant and represented by the sum of squares
of the coordinate polynomials `x ↦ ⟪e j, φ x⟫`. -/
theorem IsCovariant.exists_sum_sq_mvPolynomial_norm_sq {ι κ : Type*} [Finite ι] [Fintype κ]
    {φ : W → V} (hφ : IsCovariant ρW ρV φ) (bW : Basis ι ℝ W) (e : OrthonormalBasis κ ℝ V) :
    ∃ P : κ → MvPolynomial ι ℝ,
      (∀ j x, ⟪e j, φ x⟫ = MvPolynomial.eval (bW.repr x) (P j)) ∧
      (∀ x, ‖φ x‖ ^ 2 = MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2)) ∧
      (∀ g x, MvPolynomial.eval (bW.repr (ρW g x)) (∑ j, P j ^ 2) =
        MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2)) := by
  obtain ⟨P, hcoord, hsum⟩ := hφ.1.exists_sum_sq_mvPolynomial_norm_sq bW e
  refine ⟨P, hcoord, hsum, fun g x ↦ ?_⟩
  rw [← hsum (ρW g x), ← hsum x]
  exact hφ.norm_sq_invariant g x

/-- If `φ : W → V` is a polynomial `K`-covariant, then relative to every basis `bW` of `W` there
exists a `K`-invariant real multivariate polynomial `Q` representing `x ↦ ‖φ x‖ ^ 2` (and `Q` is a
sum of squares of coordinate polynomials). -/
theorem IsCovariant.isPolynomial_norm_sq {ι : Type*} [Finite ι] {φ : W → V}
    (hφ : IsCovariant ρW ρV φ) (bW : Basis ι ℝ W) :
    ∃ Q : MvPolynomial ι ℝ,
      (∀ x : W, ‖φ x‖ ^ 2 = MvPolynomial.eval (bW.repr x) Q) ∧
      ∀ g x, MvPolynomial.eval (bW.repr (ρW g x)) Q = MvPolynomial.eval (bW.repr x) Q := by
  obtain ⟨P, -, hsum, hinv⟩ :=
    hφ.exists_sum_sq_mvPolynomial_norm_sq bW (stdOrthonormalBasis ℝ V)
  exact ⟨∑ j, P j ^ 2, hsum, hinv⟩

/-- If `φ : W → V` is a homogeneous polynomial `K`-covariant of degree `d`, then in every basis
`bW` of `W` and orthonormal basis `e` of `V`, `x ↦ ‖φ x‖ ^ 2` is the evaluation of a `K`-invariant
sum of squares of homogeneous polynomials of degree `d`, hence homogeneous of degree `2 * d`. -/
theorem IsHomogeneousCovariant.exists_homogeneous_sum_sq_norm_sq {ι κ : Type*}
    [Finite ι] [Fintype κ] {d : ℕ} {φ : W → V} (hφ : IsHomogeneousCovariant ρW ρV d φ)
    (bW : Basis ι ℝ W) (e : OrthonormalBasis κ ℝ V) :
    ∃ P : κ → MvPolynomial ι ℝ,
      (∀ j, (P j).IsHomogeneous d) ∧
      (∑ j, P j ^ 2).IsHomogeneous (2 * d) ∧
      (∀ x : W, ‖φ x‖ ^ 2 = MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2)) ∧
      (∀ g x, MvPolynomial.eval (bW.repr (ρW g x)) (∑ j, P j ^ 2) =
        MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2)) := by
  choose P hP_hom hP_eval using fun j ↦ hφ.1.eval_basis bW e.toBasis j
  have hsum : ∀ x : W, ‖φ x‖ ^ 2 = MvPolynomial.eval (bW.repr x) (∑ j, P j ^ 2) := fun x ↦ by
    rw [norm_sq_eq_sum_sq_inner e (φ x), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ⟪e j, φ x⟫ = MvPolynomial.eval (bW.repr x) (P j) := by
      simpa [e.repr_apply_apply] using hP_eval j x
    rw [hj, map_pow]
  refine ⟨P, hP_hom, MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa [two_mul, pow_two] using (hP_hom j).mul (hP_hom j), hsum, fun g x ↦ ?_⟩
  rw [← hsum (ρW g x), ← hsum x]
  exact hφ.isCovariant.norm_sq_invariant g x

end OrthogonalCovariants

end PolynomialCovariants

end Papers.arxiv_2107_08081
