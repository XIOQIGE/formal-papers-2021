module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14166.EuclideanIntegrator
public import Papers.arxiv_2103_14166.SO3Integrator
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Product Lie Group `SO(3) × ℝ^n` Decomposition for Bregman Variational Integrators

Section IV.C of Lee, Tao, and Leok (`arXiv:2103.14166v1`, `CDC21.1.tex` L486–495) under standard
Lean axioms: Lie/dual/inertia/adjoint/gradient splitting, continuous EL (`satisfiesBregmanEL_*`,
`satisfiesContinuousEL_*`), and discrete product integrator (`so3ProdEucKinEnergy`,
`so3ProdEuc_momentumMinus_eq`, repaired `so3ProdEuc_momentumPlus_eq` for `\eqref{eqn:mukp_SO3}`
erratum $\theta_k \to \theta_{k+1}$, `satisfiesDiscreteEL_so3ProdEuc_iff`).
-/

public section
noncomputable section
namespace Papers.arxiv_2103_14166

open Asymptotics Filter Function Manifold Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Product Lie Group Setup on `SO(3) × Multiplicative (EuclideanSpace ℝ (Fin n))` -/

section ProductLieSetup
/-- Model with corners for the direct product Lie group `SO(3) × ℝ^n`. -/
abbrev so3ProdEucI (n : ℕ) := so3I.prod (eucI n)
private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
private abbrev EucM (n : ℕ) := Multiplicative (EuclideanSpace ℝ (Fin n))
private abbrev SO3Euc (n : ℕ) := SO3 × EucM n
private abbrev ProdAlg (n : ℕ) := GroupLieAlgebra (so3ProdEucI n) (SO3Euc n)
private abbrev ProdDual (n : ℕ) := StrongDual ℝ (ProdAlg n)
/-- Lie algebra equivalence for `SO(3) × ℝ^n` with `(Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)`. -/
def so3ProdEucAlgEquiv (n : ℕ) : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) ≃L[ℝ]
      (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n) :=
  (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).trans
    (so3AlgEquiv.prodCongr (eucAlgEquiv n))
theorem so3ProdEucAlgEquiv_def (n : ℕ) : so3ProdEucAlgEquiv n =
    (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).trans
      (so3AlgEquiv.prodCongr (eucAlgEquiv n)) := by rfl
@[simp] theorem so3ProdEucAlgEquiv_apply (n : ℕ) (ξ : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    so3ProdEucAlgEquiv n ξ = (so3AlgEquiv (tangentSpaceProdEquiv (I := so3I) (J := eucI n)
      (1, 1) ξ).1, eucAlgEquiv n (tangentSpaceProdEquiv (I := so3I) (J := eucI n)
      (1, 1) ξ).2) := by rfl
@[simp] theorem so3ProdEucAlgEquiv_symm_apply (n : ℕ) (v : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)) :
    (so3ProdEucAlgEquiv n).symm v = (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm
      (so3AlgEquiv.symm v.1, (eucAlgEquiv n).symm v.2) := by rfl
/-- Inclusion of the `SO(3)` Lie algebra factor into the product Lie algebra. -/
def so3ProdEucInl (n : ℕ) : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ) →L[ℝ]
    GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)
/-- Inclusion of the `ℝ^n` Lie algebra factor into the product Lie algebra. -/
def so3ProdEucInr (n : ℕ) : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))
    →L[ℝ] GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)
@[simp] theorem so3ProdEucInl_apply (n : ℕ)
    (ξ₁ : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) : so3ProdEucInl n ξ₁ =
    (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm (ξ₁, 0) := by rfl
@[simp] theorem so3ProdEucInr_apply (n : ℕ)
    (ξ₂ : GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))) : so3ProdEucInr n ξ₂
    = (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm (0, ξ₂) := by rfl
/-- Coproduct pairing factor duals into the strong dual of the product Lie algebra. -/
def so3ProdEucDualCoprod (n : ℕ)
    (μ₁ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (μ₂ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) :=
  (μ₁.coprod μ₂).comp (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).toContinuousLinearMap
@[simp] theorem so3ProdEucDualCoprod_apply (n : ℕ)
    (μ₁ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (μ₂ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n)))))
    (η : GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) : so3ProdEucDualCoprod n μ₁ μ₂ η =
    μ₁ (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1 +
      μ₂ (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2 := by rfl
@[simp] theorem so3ProdEucDualCoprod_comp_inl (n : ℕ)
    (μ₁ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (μ₂ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    (so3ProdEucDualCoprod n μ₁ μ₂).comp (so3ProdEucInl n) = μ₁ := by
  ext ξ₁; simp only [ContinuousLinearMap.comp_apply, so3ProdEucDualCoprod_apply,
    so3ProdEucInl_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero]
@[simp] theorem so3ProdEucDualCoprod_comp_inr (n : ℕ)
    (μ₁ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (μ₂ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    (so3ProdEucDualCoprod n μ₁ μ₂).comp (so3ProdEucInr n) = μ₂ := by
  ext ξ₂; simp only [ContinuousLinearMap.comp_apply, so3ProdEucDualCoprod_apply,
    so3ProdEucInr_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add]
/-- Dual Lie algebra equivalence for `SO(3) × ℝ^n` with `(Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)`. -/
def so3ProdEucDualEquiv (n : ℕ) : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))) ≃L[ℝ]
      (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n) :=
  ((ContinuousLinearEquiv.arrowCongr (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1))
        (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearMap.coprodEquivL ℝ).symm).trans
    (so3DualEquiv.prodCongr (eucDualEquiv (n := n)))
@[simp] theorem so3ProdEucDualEquiv_apply (n : ℕ) (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    so3ProdEucDualEquiv n μ = (so3DualEquiv (μ.comp (so3ProdEucInl n)),
      eucDualEquiv (μ.comp (so3ProdEucInr n))) := by rfl
@[simp] theorem so3ProdEucDualEquiv_symm_apply_apply (n : ℕ)
    (v : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)) (η : GroupLieAlgebra (so3ProdEucI n)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    (so3ProdEucDualEquiv n).symm v η = v.1 ⬝ᵥ so3AlgEquiv (tangentSpaceProdEquiv (I := so3I)
      (J := eucI n) (1, 1) η).1 + inner ℝ v.2 (eucAlgEquiv n
      (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2) := by
  change ((so3DualEquiv.symm v.1).coprod ((eucDualEquiv (n := n)).symm v.2)) _ = _
  rw [ContinuousLinearMap.coprod_apply]
  exact congrArg₂ (· + ·) (so3DualEquiv_symm_apply_apply v.1 _) (eucDualEquiv_symm_apply v.2 _)
theorem apply_eq_so3ProdEucDualEquiv (n : ℕ) (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))))
    (η : GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) : μ η = (so3ProdEucDualEquiv n μ).1 ⬝ᵥ
      so3AlgEquiv (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1 + inner ℝ
        (so3ProdEucDualEquiv n μ).2 (eucAlgEquiv n (tangentSpaceProdEquiv (I := so3I)
        (J := eucI n) (1, 1) η).2) := by
  conv_lhs => rw [← (so3ProdEucDualEquiv n).symm_apply_apply μ]
  exact so3ProdEucDualEquiv_symm_apply_apply n (so3ProdEucDualEquiv n μ) η
theorem so3ProdEucDualEquiv_coprod (n : ℕ)
    (μ₁ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)))
    (μ₂ : StrongDual ℝ (GroupLieAlgebra (eucI n) (Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    so3ProdEucDualEquiv n (so3ProdEucDualCoprod n μ₁ μ₂) = (so3DualEquiv μ₁, eucDualEquiv μ₂) := by
  rw [so3ProdEucDualEquiv_apply, so3ProdEucDualCoprod_comp_inl, so3ProdEucDualCoprod_comp_inr]
/-- Product inertia operator on `SO(3) × ℝ^n` induced by `J : ℝ^{3×3}` and `ℝ^n` norm. -/
def so3ProdEucInertiaOp (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
        Multiplicative (EuclideanSpace ℝ (Fin n)))) :=
  (so3ProdEucDualEquiv n).symm.toContinuousLinearMap.comp (((LinearMap.toContinuousLinearMap
    J.mulVecLin).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))).comp
    (so3ProdEucAlgEquiv n).toContinuousLinearMap)
@[simp] theorem so3ProdEucInertiaOp_apply (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ η : GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) : so3ProdEucInertiaOp n J ξ η =
    so3InertiaOp J (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).1
        (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1 +
      eucInertiaOp n (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).2
        (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2 := by
  change ((so3ProdEucDualEquiv n).symm _) η = _
  exact (so3ProdEucDualEquiv_symm_apply_apply n _ η).trans
    (congrArg₂ (· + ·) (so3InertiaOp_apply J _ _).symm (eucInertiaOp_apply n _ _).symm)
theorem so3ProdEucDualEquiv_so3ProdEucInertiaOp (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) : so3ProdEucDualEquiv n
    (so3ProdEucInertiaOp n J ξ) = (J *ᵥ (so3ProdEucAlgEquiv n ξ).1, (so3ProdEucAlgEquiv n ξ).2)
    := by change so3ProdEucDualEquiv n ((so3ProdEucDualEquiv n).symm _) = _
          exact (so3ProdEucDualEquiv n).apply_symm_apply _
private theorem so3ProdEucInertiaOp_apply_coord (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ η : ProdAlg n) : so3ProdEucInertiaOp n J ξ η =
    (J *ᵥ (so3ProdEucAlgEquiv n ξ).1) ⬝ᵥ (so3ProdEucAlgEquiv n η).1 +
      inner ℝ (so3ProdEucAlgEquiv n ξ).2 (so3ProdEucAlgEquiv n η).2 :=
  so3ProdEucDualEquiv_symm_apply_apply n _ η
private lemma so3ProdEucInertiaOp_symm {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (ξ ζ : ProdAlg n) : so3ProdEucInertiaOp n J ξ ζ = so3ProdEucInertiaOp n J ζ ξ := by
  rw [so3ProdEucInertiaOp_apply_coord, so3ProdEucInertiaOp_apply_coord, real_inner_comm]
  congr 1; rw [dotProduct_comm (J *ᵥ _), Matrix.dotProduct_mulVec]
  conv_lhs => rw [← Matrix.transpose_transpose J, Matrix.vecMul_transpose, hJ]
/-- Symmetric positive-definite `J` induces an `IsInertiaOperator` on `SO(3) × ℝ^n`. -/
theorem isInertiaOperator_so3ProdEucInertiaOp (n : ℕ) {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) : IsInertiaOperator (so3ProdEucInertiaOp n J) := by
  refine (isInertiaOperator_iff _).mpr ⟨so3ProdEucInertiaOp_symm hJ.isHermitian.eq, fun ξ hξ ↦ ?_⟩
  rw [so3ProdEucInertiaOp_apply_coord]
  rcases eq_or_ne (so3ProdEucAlgEquiv n ξ).1 0 with hu | hu
  · rw [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact real_inner_self_pos.mpr fun hv ↦ hξ ((so3ProdEucAlgEquiv n).injective
      ((Prod.ext hu hv).trans (so3ProdEucAlgEquiv n).map_zero.symm))
  · have hp := hJ.dotProduct_mulVec_pos hu; rw [star_trivial, dotProduct_comm] at hp
    exact add_pos_of_pos_of_nonneg hp real_inner_self_nonneg
private theorem prodFst_groupLieAlgebraMap (n : ℕ) (ξ : ProdAlg n) :
    (MonoidHom.fst _ _).groupLieAlgebraMap (so3ProdEucI n) so3I ξ =
      (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).1 := by
  rw [MonoidHom.groupLieAlgebraMap_apply]; change mfderiv (so3ProdEucI n) so3I Prod.fst (1, 1) ξ
    = _; rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
private theorem prodSnd_groupLieAlgebraMap (n : ℕ) (ξ : ProdAlg n) :
    (MonoidHom.snd _ _).groupLieAlgebraMap (so3ProdEucI n) (eucI n) ξ =
      (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).2 := by
  rw [MonoidHom.groupLieAlgebraMap_apply]; change mfderiv (so3ProdEucI n) (eucI n) Prod.snd (1, 1)
    ξ = _; rw [mfderiv_snd, tangentSpaceProdEquiv_apply]; rfl
/-- The Lie bracket on `GroupLieAlgebra (so3ProdEucI n)` splits componentwise. -/
@[simp] theorem so3ProdEuc_lie (n : ℕ) (ξ η : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    ⁅ξ, η⁆ = (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm
      (⁅(tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).1,
        (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1⁆, 0) := by
  let e := tangentSpaceProdEquiv (I := so3I) (J := eucI n) ((1 : SO3), (1 : EucM n))
  refine e.injective (Prod.ext ?_ ?_)
  · have h := ({ toMonoidHom := MonoidHom.fst _ _, contMDiff_toFun := contMDiff_fst } :
        ContMDiffMonoidMorphism (so3ProdEucI n) so3I ∞ _ _).groupLieAlgebraMap_lie ξ η
    dsimp only at h; simp only [prodFst_groupLieAlgebraMap] at h
    exact h.trans (congrArg Prod.fst (e.apply_symm_apply (⁅(e ξ).1, (e η).1⁆, 0))).symm
  · have h := ({ toMonoidHom := MonoidHom.snd _ _, contMDiff_toFun := contMDiff_snd } :
        ContMDiffMonoidMorphism (so3ProdEucI n) (eucI n) ∞ _ _).groupLieAlgebraMap_lie ξ η
    dsimp only at h; rw [prodSnd_groupLieAlgebraMap, lie_eq_zero_euc] at h
    exact h.trans (congrArg Prod.snd (e.apply_symm_apply (⁅(e ξ).1, (e η).1⁆, 0))).symm
/-- Splitting of `dualInfAd` on `SO(3) × ℝ^n`. -/
@[simp] theorem so3ProdEuc_dualInfAd (n : ℕ) (ξ : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))))
    (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))))) : dualInfAd (so3ProdEucI n) ξ μ =
    so3ProdEucDualCoprod n (dualInfAd so3I
      (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).1 (μ.comp (so3ProdEucInl n)))
      0 := by
  refine ContinuousLinearMap.ext fun η ↦ ((dualInfAd_apply (I := so3ProdEucI n) ξ μ η).trans
    ((congrArg μ ((so3ProdEuc_lie n ξ η).trans (so3ProdEucInl_apply n _).symm)).trans
      (dualInfAd_apply (I := so3I) _ (μ.comp (so3ProdEucInl n)) _).symm)).trans ?_
  exact ((add_zero _).symm.trans (congrArg (_ + ·) (zero_apply (x :=
    (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2)).symm)).trans
    (so3ProdEucDualCoprod_apply n _ 0 η).symm
/-- Coordinate identification of `dualInfAd` on `SO(3) × ℝ^n` under `so3ProdEucDualEquiv`. -/
theorem so3ProdEucDualEquiv_dualInfAd (n : ℕ) (ξ : GroupLieAlgebra (so3ProdEucI n)
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))))
    (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))))) :
    so3ProdEucDualEquiv n (dualInfAd (so3ProdEucI n) ξ μ) = ((so3ProdEucDualEquiv n μ).1 ⨯₃
      so3AlgEquiv (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) ξ).1, 0) :=
  (congrArg (so3ProdEucDualEquiv n) (so3ProdEuc_dualInfAd n ξ μ)).trans
    ((so3ProdEucDualEquiv_coprod n _ 0).trans (Prod.ext ((so3DualEquiv_dualInfAd _ _).trans
      (congrArg (· ⨯₃ _) (congrArg Prod.fst (so3ProdEucDualEquiv_apply n μ)).symm))
      (eucDualEquiv (n := n)).map_zero))
/-- Splitting of the group adjoint `adjointContinuousLinearMap` on `SO(3) × ℝ^n`. -/
theorem so3ProdEuc_adjointContinuousLinearMap (n : ℕ)
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))
    (η : GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)))) :
    adjointContinuousLinearMap (I := so3ProdEucI n) p η =
      (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1)).symm
        (adjointContinuousLinearMap (I := so3I) p.1
            (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1,
          (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2) := by
  let e := tangentSpaceProdEquiv (I := so3I) (J := eucI n) ((1 : SO3), (1 : EucM n))
  let w := (adjointContinuousLinearMap (I := so3I) p.1 (e η).1, (e η).2)
  refine e.injective (Prod.ext ?_ ?_)
  · exact ((prodFst_groupLieAlgebraMap n _).symm.trans (((MonoidHom.fst _
        _).groupLieAlgebraMap_adjointContinuousLinearMap (J := so3ProdEucI n) (I := so3I) p
        η).trans (congrArg _ (prodFst_groupLieAlgebraMap n η)))).trans
      (congrArg Prod.fst (e.apply_symm_apply w)).symm
  · exact ((prodSnd_groupLieAlgebraMap n _).symm.trans (((MonoidHom.snd _
        _).groupLieAlgebraMap_adjointContinuousLinearMap (J := so3ProdEucI n) (I := eucI n) p
        η).trans (by change adjointContinuousLinearMap (I := eucI n) p.2 _ = _
                     rw [adjointContinuousLinearMap_euc n p.2, ContinuousLinearMap.id_apply,
                       prodSnd_groupLieAlgebraMap]))).trans
      (congrArg Prod.snd (e.apply_symm_apply w)).symm
/-- Splitting of the coadjoint action `dualAd` on `SO(3) × ℝ^n`. -/
@[simp] theorem so3ProdEuc_dualAd (n : ℕ)
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))
    (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))))) : dualAd (so3ProdEucI n) p μ =
    so3ProdEucDualCoprod n (dualAd so3I p.1 (μ.comp (so3ProdEucInl n)))
      (μ.comp (so3ProdEucInr n)) := by
  refine ContinuousLinearMap.ext fun η ↦ (dualAd_apply (I := so3ProdEucI n) p μ η).trans ?_
  let e := tangentSpaceProdEquiv (I := so3I) (J := eucI n) ((1 : SO3), (1 : EucM n))
  have hsum : e.symm (adjointContinuousLinearMap (I := so3I) p.1 (e η).1, (e η).2) =
      so3ProdEucInl n (adjointContinuousLinearMap (I := so3I) p.1 (e η).1) +
        so3ProdEucInr n (e η).2 :=
    (congrArg e.symm (Prod.ext (add_zero _).symm (zero_add _).symm)).trans (e.symm.map_add _ _)
  exact ((congrArg μ ((so3ProdEuc_adjointContinuousLinearMap n p η).trans hsum)).trans
    (μ.map_add _ _)).trans (((congrArg (· + (μ.comp (so3ProdEucInr n)) (e η).2) (dualAd_apply
      (I := so3I) p.1 (μ.comp (so3ProdEucInl n)) (e η).1).symm)).trans
      (so3ProdEucDualCoprod_apply n _ _ η).symm)
/-- Coordinate identification of `dualAd` on `SO(3) × ℝ^n` under `so3ProdEucDualEquiv`. -/
theorem so3ProdEucDualEquiv_dualAd (n : ℕ)
    (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)))
    (μ : StrongDual ℝ (GroupLieAlgebra (so3ProdEucI n) (Matrix.specialOrthogonalGroup (Fin 3) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n))))) : so3ProdEucDualEquiv n
    (dualAd (so3ProdEucI n) p μ) =
      (p.1.1ᵀ *ᵥ (so3ProdEucDualEquiv n μ).1, (so3ProdEucDualEquiv n μ).2) :=
  (congrArg (so3ProdEucDualEquiv n) (so3ProdEuc_dualAd n p μ)).trans
    ((so3ProdEucDualEquiv_coprod n _ _).trans (Prod.ext ((so3DualEquiv_dualAd p.1 _).trans
      (congrArg (p.1.1ᵀ *ᵥ ·) (congrArg Prod.fst (so3ProdEucDualEquiv_apply n μ)).symm))
      (congrArg Prod.snd (so3ProdEucDualEquiv_apply n μ)).symm))
private theorem mulInvariantVectorField_so3ProdEuc (n : ℕ) (p : SO3Euc n) (η : ProdAlg n) :
    tangentSpaceProdEquiv (I := so3I) (J := eucI n) p (mulInvariantVectorField η p) =
      (mulInvariantVectorField (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).1 p.1,
        mulInvariantVectorField
          (tangentSpaceProdEquiv (I := so3I) (J := eucI n) (1, 1) η).2 p.2) := by
  have hm : MDifferentiableAt (so3ProdEucI n) (so3ProdEucI n) (p * ·) 1 :=
    (contMDiffAt_mul_left (I := so3ProdEucI n) (n := 1)).mdifferentiableAt one_ne_zero
  refine (tangentSpaceProdEquiv_apply p (mulInvariantVectorField η p)).trans (Prod.ext ?_ ?_)
  · refine ((congrArg Prod.fst (GroupLieAlgebra.mulInvariantVectorField_apply
        (I := so3ProdEucI n) η p)).trans (hm.mfderiv_fst_apply η).symm).trans
      ((DFunLike.congr_fun (TauCeti.mfderiv_comp_fst (I := so3I) (J := eucI n) (I'' := so3I)
        (p.1 * ·) 1) η).trans ((congrArg (mfderiv so3I so3I (p.1 * ·) 1) (congrArg Prod.fst
          (tangentSpaceProdEquiv_apply 1 η).symm)).trans
        (GroupLieAlgebra.mulInvariantVectorField_apply (I := so3I) _ p.1).symm))
  · refine ((congrArg Prod.snd (GroupLieAlgebra.mulInvariantVectorField_apply
        (I := so3ProdEucI n) η p)).trans (hm.mfderiv_snd_apply η).symm).trans
      ((DFunLike.congr_fun (TauCeti.mfderiv_comp_snd (I := so3I) (J := eucI n) (I'' := eucI n)
        (p.2 * ·) 1) η).trans ((congrArg (mfderiv (eucI n) (eucI n) (p.2 * ·) 1) (congrArg Prod.snd
          (tangentSpaceProdEquiv_apply 1 η).symm)).trans
        (GroupLieAlgebra.mulInvariantVectorField_apply (I := eucI n) _ p.2).symm))
/-- Splitting of `leftTrivializedDiff` on `SO(3) × ℝ^n` into partial differentials. -/
theorem so3ProdEuc_leftTrivializedDiff {n : ℕ}
    {Φ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ}
    {q : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))}
    (hΦ : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) Φ q) :
    leftTrivializedDiff (so3ProdEucI n) Φ q =
      so3ProdEucDualCoprod n (leftTrivializedDiff so3I (fun M ↦ Φ (M, q.2)) q.1)
        (leftTrivializedDiff (eucI n) (fun y ↦ Φ (q.1, y)) q.2) := by
  refine ContinuousLinearMap.ext fun η ↦ ?_
  have hmv := (tangentSpaceProdEquiv_apply q (mulInvariantVectorField η q)).symm.trans
    (mulInvariantVectorField_so3ProdEuc n q η)
  exact ((leftTrivializedDiff_apply (I := so3ProdEucI n) Φ q η).trans (mfderiv_prod_eq_add_apply
      (f := Φ) (p := q) (v := mulInvariantVectorField η q) hΦ)).trans ((congrArg₂ (· + ·)
    ((congrArg (mfderiv so3I 𝓘(ℝ, ℝ) (fun M ↦ Φ (M, q.2)) q.1) (congrArg Prod.fst hmv)).trans
      (leftTrivializedDiff_apply (I := so3I) (fun M ↦ Φ (M, q.2)) q.1 _).symm)
    ((congrArg (mfderiv (eucI n) 𝓘(ℝ, ℝ) (fun y ↦ Φ (q.1, y)) q.2) (congrArg Prod.snd hmv)).trans
      (leftTrivializedDiff_apply (I := eucI n) (fun y ↦ Φ (q.1, y)) q.2 _).symm)).trans
    (so3ProdEucDualCoprod_apply n _ _ η).symm)
/-- Splitting of `leftTrivializedGrad` on `SO(3) × ℝ^n` into partial gradients. -/
theorem so3ProdEuc_leftTrivializedGrad {n : ℕ}
    {Φ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n)) → ℝ}
    {q : Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))}
    (hΦ : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) Φ q) :
    leftTrivializedGrad (so3ProdEucI n) Φ q =
      so3ProdEucDualCoprod n (leftTrivializedGrad so3I (fun M ↦ Φ (M, q.2)) q.1)
        (leftTrivializedGrad (eucI n) (fun y ↦ Φ (q.1, y)) q.2) := by
  simp only [leftTrivializedGrad_def]; exact so3ProdEuc_leftTrivializedDiff hΦ
/-- Coordinate identification of `leftTrivializedGrad` under `so3ProdEucDualEquiv` (L490). -/
theorem so3ProdEucDualEquiv_leftTrivializedGrad {n : ℕ}
    {f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) (fun q ↦ f q.1 q.2.toAdd)
      (R, Multiplicative.ofAdd x)) : so3ProdEucDualEquiv n (leftTrivializedGrad (so3ProdEucI n)
      (fun q ↦ f q.1 q.2.toAdd) (R, Multiplicative.ofAdd x)) =
    (so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M x) R), gradient (f R) x) := by
  rw [so3ProdEuc_leftTrivializedGrad hf, so3ProdEucDualEquiv_coprod]
  congr 1; exact eucDualEquiv_leftTrivializedGrad (f R) x
end ProductLieSetup

/-! ### 2. Continuous Product Euler–Lagrange Decomposition (`CDC21.1.tex` L489–490) -/

section ContinuousProductEL
private theorem so3ProdEuc_isKinematicsCurve_iff {n : ℕ} (R : ℝ → SO3) (Ω : ℝ → Fin 3 → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (S : Set ℝ)
    (hR : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t) (hx : ∀ t ∈ S, DifferentiableAt ℝ x t) :
    IsKinematicsCurve (so3ProdEucI n) (fun t ↦ (R t, Multiplicative.ofAdd (x t)))
        (fun t ↦ (so3ProdEucAlgEquiv n).symm (Ω t, deriv x t)) S ↔
      ∀ t ∈ S, deriv (fun τ ↦ (R τ).1) t = (R t).1 * so3HatMatrix (Ω t) := by
  rw [← isKinematicsCurve_so3_iff R Ω S hR, isKinematicsCurve_iff, isKinematicsCurve_iff]
  refine forall₂_congr fun t ht ↦ ?_
  let ofA : EuclideanSpace ℝ (Fin n) → _ := Multiplicative.ofAdd
  have ho : MDifferentiableAt (eucI n) (eucI n) ofA (x t) := by
    rw [mdifferentiableAt_iff]; exact ⟨continuous_ofAdd.continuousAt,
      (show writtenInExtChartAt (eucI n) (eucI n) (x t) ofA = id from funext fun _ ↦ rfl) ▸
        differentiableWithinAt_id⟩
  have hγ := (hR t ht).prodMk (ho.comp t (mdifferentiableAt_iff_differentiableAt.mpr (hx t ht)))
  let eq := tangentSpaceProdEquiv (I := so3I) (J := eucI n) (R t, ofA (x t))
  have hv := curveVelocity_apply (I := so3ProdEucI n) (γ := fun τ ↦ (R τ, ofA (x τ))) (t := t)
  have hvel : eq (curveVelocity (so3ProdEucI n) (fun τ ↦ (R τ, ofA (x τ))) t) =
      (curveVelocity so3I R t, curveVelocity (eucI n) (fun τ ↦ ofA (x τ)) t) :=
    (tangentSpaceProdEquiv_apply _ _).trans (Prod.ext ((congrArg Prod.fst hv).trans
      ((hγ.mfderiv_fst_apply 1).symm.trans (curveVelocity_apply (I := so3I) (γ := R)).symm))
      ((congrArg Prod.snd hv).trans ((hγ.mfderiv_snd_apply 1).symm.trans
        (curveVelocity_apply (I := eucI n) (γ := fun τ ↦ ofA (x τ))).symm)))
  have hmul : eq (mulInvariantVectorField ((so3ProdEucAlgEquiv n).symm (Ω t, deriv x t)) _) =
      (mulInvariantVectorField (so3AlgEquiv.symm (Ω t)) (R t),
        mulInvariantVectorField ((eucAlgEquiv n).symm (deriv x t)) (ofA (x t))) := by
    rw [mulInvariantVectorField_so3ProdEuc, so3ProdEucAlgEquiv_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  exact eq.injective.eq_iff.symm.trans ((congrArg₂ (· = ·) hvel hmul).to_iff.trans
    (Prod.ext_iff.trans (and_iff_left (by rw [← leftTrivializedVelocity_ofAdd_eq x t,
      mulInvariantVectorField_leftTrivializedVelocity]))))
private theorem apply_so3ProdEucAlgEquiv_symm (n : ℕ) (μ : ProdDual n)
    (x : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)) : μ ((so3ProdEucAlgEquiv n).symm x) =
      (so3ProdEucDualEquiv n μ).1 ⬝ᵥ x.1 + inner ℝ (so3ProdEucDualEquiv n μ).2 x.2 :=
  have hb := (so3ProdEucAlgEquiv_apply n ((so3ProdEucAlgEquiv n).symm x)).symm.trans
    ((so3ProdEucAlgEquiv n).apply_symm_apply x)
  (apply_eq_so3ProdEucDualEquiv n μ _).trans (congrArg₂ (· + ·) (congrArg
    ((so3ProdEucDualEquiv n μ).1 ⬝ᵥ ·) (congrArg Prod.fst hb))
    (congrArg (inner ℝ (so3ProdEucDualEquiv n μ).2 ·) (congrArg Prod.snd hb)))
private theorem so3ProdEucDualEquiv_eq_iff {n : ℕ} (μ : ProdDual n)
    (v : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)) : so3ProdEucDualEquiv n μ = v ↔
      ∀ x : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n),
        μ ((so3ProdEucAlgEquiv n).symm x) = v.1 ⬝ᵥ x.1 + inner ℝ v.2 x.2 :=
  ⟨fun h x ↦ (apply_so3ProdEucAlgEquiv_symm n μ x).trans (by rw [h]), fun h ↦
    (so3ProdEucDualEquiv n).symm.injective <| ContinuousLinearMap.ext fun η ↦ by
      rw [(so3ProdEucDualEquiv n).symm_apply_apply, so3ProdEucDualEquiv_symm_apply_apply]
      have hη := h (so3ProdEucAlgEquiv n η)
      rwa [(so3ProdEucAlgEquiv n).symm_apply_apply, so3ProdEucAlgEquiv_apply] at hη⟩
private theorem so3ProdEucDualEquiv_inertia_symm (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (v : (Fin 3 → ℝ) × EuclideanSpace ℝ (Fin n)) : so3ProdEucDualEquiv n
    (so3ProdEucInertiaOp n J ((so3ProdEucAlgEquiv n).symm v)) = (J *ᵥ v.1, v.2) := by
  rw [so3ProdEucDualEquiv_so3ProdEucInertiaOp, (so3ProdEucAlgEquiv n).apply_symm_apply]
private lemma so3ProdEucDualEquiv_el_zero_iff {n : ℕ} {μ₁ μ₂ μ₃ μ₄ : ProdDual n}
    {c₁ c₁' c₂ : ℝ} (hc₁ : c₁ = c₁') {u₁ u₂ u₃ u₄ : Fin 3 → ℝ}
    {v₁ v₂ v₄ : EuclideanSpace ℝ (Fin n)} (h₁ : so3ProdEucDualEquiv n μ₁ = (u₁, v₁))
    (h₂ : so3ProdEucDualEquiv n μ₂ = (u₂, v₂)) (h₃ : so3ProdEucDualEquiv n μ₃ = (-u₃, 0))
    (h₄ : so3ProdEucDualEquiv n μ₄ = (u₄, v₄)) : μ₁ + c₁ • μ₂ - μ₃ + c₂ • μ₄ = 0 ↔
      (u₁ + c₁' • u₂ + u₃ + c₂ • u₄ = 0) ∧ (v₁ + c₁' • v₂ + c₂ • v₄ = 0) := by
  have heq : so3ProdEucDualEquiv n (μ₁ + c₁ • μ₂ - μ₃ + c₂ • μ₄) =
      (u₁ + c₁' • u₂ + u₃ + c₂ • u₄, v₁ + c₁' • v₂ + c₂ • v₄) :=
    (so3ProdEucDualEquiv_eq_iff _ _).mpr fun x ↦ by
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, apply_so3ProdEucAlgEquiv_symm,
        h₁, h₂, h₃, h₄, hc₁, add_dotProduct, smul_dotProduct, neg_dotProduct, inner_add_left,
        real_inner_smul_left, inner_zero_left]; ring
  rw [← (so3ProdEucDualEquiv n).map_eq_zero_iff, heq, Prod.ext_iff]; rfl
private lemma forall₂_and_iff {α : Type*} {S : Set α} {P Q : α → Prop} :
    (∀ t ∈ S, P t ∧ Q t) ↔ (∀ t ∈ S, P t) ∧ (∀ t ∈ S, Q t) :=
  ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩, fun ⟨h1, h2⟩ t ht ↦ ⟨h1 t ht, h2 t ht⟩⟩
/-- **Continuous product Bregman Euler–Lagrange decomposition (`CDC21.1.tex` L489–490)**. -/
theorem satisfiesBregmanEL_so3ProdEuc_iff {n : ℕ} (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : ℝ → Fin 3 → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (S : Set ℝ)
    (hR : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t) (hΩ : ∀ t ∈ S, DifferentiableAt ℝ Ω t)
    (hx₁ : ∀ t ∈ S, DifferentiableAt ℝ x t) (hx₂ : ∀ t ∈ S, DifferentiableAt ℝ (deriv x) t)
    (hf : ∀ t ∈ S, MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) (fun q ↦ f q.1 q.2.toAdd)
      (R t, Multiplicative.ofAdd (x t))) :
    SatisfiesBregmanEL (so3ProdEucI n) (so3ProdEucInertiaOp n J) p C 1
        (fun q ↦ f q.1 q.2.toAdd) (fun t ↦ (R t, Multiplicative.ofAdd (x t)))
        (fun t ↦ (so3ProdEucAlgEquiv n).symm (Ω t, deriv x t)) S ↔
      ((∀ t ∈ S, deriv (fun τ ↦ (R τ).1) t = (R t).1 * so3HatMatrix (Ω t)) ∧
        ∀ t ∈ S, J *ᵥ deriv Ω t + ((p + 1) / t) • (J *ᵥ Ω t) + so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) +
          (C * p ^ 2 * t ^ (p - 2)) •
            so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M (x t)) (R t)) = 0) ∧
      (∀ t ∈ S, deriv (deriv x) t + ((p + 1) / t) • deriv x t +
        (C * p ^ 2 * t ^ (p - 2)) • gradient (f (R t)) (x t) = 0) := by
  refine ((satisfiesBregmanEL_iff (I := so3ProdEucI n) (so3ProdEucInertiaOp n J) p C 1 _ _ _
      S).trans (and_congr (so3ProdEuc_isKinematicsCurve_iff R Ω x S hR hx₁)
    ((forall₂_congr fun t ht ↦ ?_).trans forall₂_and_iff))).trans and_assoc.symm
  have hder : lieAlgCurveDeriv (so3ProdEucI n)
      (fun τ ↦ (so3ProdEucAlgEquiv n).symm (Ω τ, deriv x τ)) t =
      (so3ProdEucAlgEquiv n).symm (deriv Ω t, deriv (deriv x) t) := by
    let ψ := (lieAlgEquivModel (so3ProdEucI n) _).toContinuousLinearMap.comp
      (so3ProdEucAlgEquiv n).symm.toContinuousLinearMap
    have hc : HasDerivAt (fun τ ↦ ψ (Ω τ, deriv x τ)) (ψ (deriv Ω t, deriv (deriv x) t)) t :=
      ψ.hasFDerivAt.comp_hasDerivAt t ((hΩ t ht).hasDerivAt.prodMk (hx₂ t ht).hasDerivAt)
    rw [lieAlgCurveDeriv_def]; exact (congrArg (lieAlgEquivModel (so3ProdEucI n) _).symm
      hc.deriv).trans ((lieAlgEquivModel (so3ProdEucI n) _).symm_apply_apply _)
  have hcross : (J *ᵥ Ω t) ⨯₃ Ω t = -(so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t)) := by
    rw [so3HatMatrix_mulVec]; ext i; fin_cases i <;> simp [cross_apply] <;> ring
  refine so3ProdEucDualEquiv_el_zero_iff (by rw [one_mul]) (by rw [hder,
    so3ProdEucDualEquiv_inertia_symm]) (by rw [so3ProdEucDualEquiv_inertia_symm]) ?_
    (so3ProdEucDualEquiv_leftTrivializedGrad (hf t ht))
  rw [so3ProdEucDualEquiv_dualInfAd, so3ProdEucDualEquiv_inertia_symm]
  have h0 := (so3ProdEucAlgEquiv_apply n ((so3ProdEucAlgEquiv n).symm
    (Ω t, deriv x t))).symm.trans ((so3ProdEucAlgEquiv n).apply_symm_apply (Ω t, deriv x t))
  exact Prod.ext ((congrArg ((J *ᵥ Ω t) ⨯₃ ·) (congrArg Prod.fst h0)).trans hcross) rfl
/-- **Full continuous Euler–Lagrange characterization on `SO(3) × ℝ^n`** on
$S \subseteq (0,\infty)$. -/
theorem satisfiesContinuousEL_so3ProdEuc_iff
    {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) {p C : ℝ} (hp : p ≠ 0)
    {f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} (hS : IsOpen S) (hS_pos : S ⊆ Ioi 0)
    (hR : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t) (hΩ : ∀ t ∈ S, DifferentiableAt ℝ Ω t)
    (hx₁ : ∀ t ∈ S, DifferentiableAt ℝ x t) (hx₂ : ∀ t ∈ S, DifferentiableAt ℝ (deriv x) t)
    (hf : ∀ t ∈ S, MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) (fun q ↦ f q.1 q.2.toAdd)
      (R t, Multiplicative.ofAdd (x t))) :
    SatisfiesContinuousEL (so3ProdEucI n) (bregmanLagrangian (so3ProdEucI n)
        (so3ProdEucInertiaOp n J) p C 1 (fun q ↦ f q.1 q.2.toAdd))
        (fun t ↦ (R t, Multiplicative.ofAdd (x t)))
        (fun t ↦ (so3ProdEucAlgEquiv n).symm (Ω t, deriv x t)) S ↔
      ((∀ t ∈ S, deriv (fun τ ↦ (R τ).1) t = (R t).1 * so3HatMatrix (Ω t)) ∧
        ∀ t ∈ S, J *ᵥ deriv Ω t + ((p + 1) / t) • (J *ᵥ Ω t) + so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) +
          (C * p ^ 2 * t ^ (p - 2)) •
            so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M (x t)) (R t)) = 0) ∧
      (∀ t ∈ S, deriv (deriv x) t + ((p + 1) / t) • deriv x t +
        (C * p ^ 2 * t ^ (p - 2)) • gradient (f (R t)) (x t) = 0) :=
  (satisfiesContinuousEL_bregmanLagrangian_iff (so3ProdEucInertiaOp_symm hJ) hp hS hS_pos
    (fun t ht ↦ ((lieAlgEquivModel (so3ProdEucI n) _).toContinuousLinearMap.comp
      (so3ProdEucAlgEquiv n).symm.toContinuousLinearMap).differentiableAt.comp t
      ((hΩ t ht).prodMk (hx₂ t ht))) hf).trans
    (satisfiesBregmanEL_so3ProdEuc_iff J p C f R Ω x S hR hΩ hx₁ hx₂ hf)
end ContinuousProductEL

/-! ### 3. Discrete Product Bregman Integrator Decomposition (`CDC21.1.tex` L492–495) -/

section DiscreteProductIntegrator
/-- Discrete kinetic energy
$T_d(F, \Delta x) = \frac{1}{2}\|\Delta x\|^2 + \mathrm{tr}[(I - F) J_d]$. -/
def so3ProdEucKinEnergy (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) (p :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) : ℝ :=
  eucDiscreteKinEnergy p.2 + so3DiscreteKinEnergy J p.1
theorem so3ProdEucKinEnergy_def (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) : so3ProdEucKinEnergy n J =
    fun p ↦ eucDiscreteKinEnergy p.2 + so3DiscreteKinEnergy J p.1 := by rfl
@[simp] theorem so3ProdEucKinEnergy_apply (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) (p :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) :
    so3ProdEucKinEnergy n J p = eucDiscreteKinEnergy p.2 + so3DiscreteKinEnergy J p.1 := by rfl
/-- Time-reversal symmetry $T_d(p^{-1}) = T_d(p)$ on `SO(3) × ℝ^n` for symmetric $J$. -/
theorem so3ProdEucKinEnergy_inv {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) (p :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) :
    so3ProdEucKinEnergy n J p⁻¹ = so3ProdEucKinEnergy n J p := by
  simp only [so3ProdEucKinEnergy_apply, Prod.fst_inv, Prod.snd_inv,
    eucDiscreteKinEnergy_inv, so3DiscreteKinEnergy_inv hJ]
/-- Self-adjointness of the discrete Bregman Lagrangian on `SO(3) × ℝ^n` for symmetric $J$. -/
theorem isSelfAdjointDiscreteLagrangian_so3ProdEuc {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : Jᵀ = J) (p C lam : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSelfAdjointDiscreteLagrangian (bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C lam
      (fun q ↦ f q.1 q.2.toAdd)) :=
  isSelfAdjointDiscreteLagrangian_bregman _ p C lam _ (so3ProdEucKinEnergy_inv hJ)
theorem mdifferentiableAt_so3ProdEucKinEnergy (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) (p :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × Multiplicative (EuclideanSpace ℝ (Fin n))) :
    MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ) (so3ProdEucKinEnergy n J) p :=
  ((mdifferentiableAt_eucDiscreteKinEnergy p.2).comp p mdifferentiableAt_snd).add
    ((mdifferentiableAt_so3DiscreteKinEnergy J p.1).comp p mdifferentiableAt_fst)
/-- Coordinate identification of `leftTrivializedDiff` of `so3ProdEucKinEnergy` when $J^T = J$. -/
theorem so3ProdEucDualEquiv_leftTrivializedDiff_kinEnergy {n : ℕ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Δx : EuclideanSpace ℝ (Fin n)) :
    so3ProdEucDualEquiv n (leftTrivializedDiff (so3ProdEucI n) (so3ProdEucKinEnergy n J)
        (F, Multiplicative.ofAdd Δx)) = (so3VeeMatrix (so3Jd J * F.1 - F.1ᵀ * so3Jd J), Δx) := by
  rw [so3ProdEuc_leftTrivializedDiff (mdifferentiableAt_so3ProdEucKinEnergy n J _),
    so3ProdEucDualEquiv_coprod]; dsimp only; simp_rw [so3ProdEucKinEnergy_def]
  rw [leftTrivializedDiff_add mdifferentiableAt_const (mdifferentiableAt_so3DiscreteKinEnergy J F),
    leftTrivializedDiff_const, zero_add, leftTrivializedDiff_add
    (mdifferentiableAt_eucDiscreteKinEnergy _) mdifferentiableAt_const, leftTrivializedDiff_const,
    add_zero, so3DualEquiv_leftTrivializedDiff_kinEnergy hJ,
    eucDualEquiv_leftTrivializedDiff_kinEnergy]
private theorem so3ProdEucDualEquiv_dualAd_inv_kinEnergy {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : Jᵀ = J) (F₀ : SO3) (Δx : EuclideanSpace ℝ (Fin n)) : so3ProdEucDualEquiv n
      (dualAd (so3ProdEucI n) (F₀, Multiplicative.ofAdd Δx)⁻¹ (leftTrivializedDiff (so3ProdEucI n)
        (so3ProdEucKinEnergy n J) (F₀, Multiplicative.ofAdd Δx))) =
      (so3VeeMatrix (F₀.1 * so3Jd J - so3Jd J * F₀.1ᵀ), Δx) := by
  have h := so3DualEquiv_dualAd_inv_kinEnergy hJ F₀
  rw [so3DualEquiv_dualAd, so3DualEquiv_leftTrivializedDiff_kinEnergy hJ] at h
  rw [so3ProdEucDualEquiv_dualAd, so3ProdEucDualEquiv_leftTrivializedDiff_kinEnergy hJ]
  exact Prod.ext h rfl
/-- **Discrete minus momentum decomposition on `SO(3) × ℝ^n` (`CDC21.1.tex` L492)**. -/
theorem so3ProdEuc_momentumMinus_eq {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (p C : ℝ) (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ t₁ : ℝ) (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x₀ Δx : EuclideanSpace ℝ (Fin n)) (hf₀ : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ)
      (fun q ↦ f q.1 q.2.toAdd) (R₀, Multiplicative.ofAdd x₀)) (hf₁ : MDifferentiableAt
      (so3ProdEucI n) 𝓘(ℝ, ℝ) (fun q ↦ f q.1 q.2.toAdd)
      ((R₀, Multiplicative.ofAdd x₀) * (F₀, Multiplicative.ofAdd Δx))) :
    so3ProdEucDualEquiv n (discreteMomentumMinus (so3ProdEucI n)
        (bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1 (fun q ↦ f q.1 q.2.toAdd))
        t₀ t₁ (R₀, Multiplicative.ofAdd x₀) (F₀, Multiplicative.ofAdd Δx)) =
      ((bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀)) •
          so3VeeMatrix (F₀.1 * so3Jd J - so3Jd J * F₀.1ᵀ) +
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
          so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M x₀) R₀),
       (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀)) • Δx +
        ((t₁ - t₀) * bregmanTheta p C 1 t₀ / 2) • gradient (f R₀) x₀) := by
  refine (so3ProdEucDualEquiv_eq_iff _ _).mpr fun x ↦ (DFunLike.congr_fun
    (discreteMomentumMinus_bregmanDiscreteLagrangian p C 1 t₀ t₁
      (mdifferentiableAt_so3ProdEucKinEnergy n J _) hf₀ hf₁) _).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, apply_so3ProdEucAlgEquiv_symm,
    so3ProdEucDualEquiv_dualAd_inv_kinEnergy hJ, so3ProdEucDualEquiv_leftTrivializedGrad hf₀,
    bregmanTimeMidpoint_eq, add_dotProduct, smul_dotProduct, inner_add_left,
    real_inner_smul_left]; ring
/-- **Discrete plus momentum recursive update on `SO(3) × ℝ^n` (`CDC21.1.tex` L492)**. -/
theorem so3ProdEuc_momentumPlus_eq {n : ℕ} (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t₀ t₁ : ℝ) (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x₀ Δx : EuclideanSpace ℝ (Fin n)) (hf₀ : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ)
      (fun q ↦ f q.1 q.2.toAdd) (R₀, Multiplicative.ofAdd x₀)) (hf₁ : MDifferentiableAt
      (so3ProdEucI n) 𝓘(ℝ, ℝ) (fun q ↦ f q.1 q.2.toAdd)
      ((R₀, Multiplicative.ofAdd x₀) * (F₀, Multiplicative.ofAdd Δx))) :
    let L_d := bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1 (fun q ↦ f q.1 q.2.toAdd)
    let μ₀ := so3ProdEucDualEquiv n (discreteMomentumMinus (so3ProdEucI n) L_d t₀ t₁
      (R₀, Multiplicative.ofAdd x₀) (F₀, Multiplicative.ofAdd Δx))
    so3ProdEucDualEquiv n (discreteMomentumPlus (so3ProdEucI n) L_d t₀ t₁
        (R₀, Multiplicative.ofAdd x₀) (F₀, Multiplicative.ofAdd Δx)) =
      (F₀.1ᵀ *ᵥ (μ₀.1 - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
          so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M x₀) R₀)) -
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₁) •
          so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M (x₀ + Δx)) (R₀ * F₀)),
       μ₀.2 - ((t₁ - t₀) * bregmanTheta p C 1 t₀ / 2) • gradient (f R₀) x₀ -
        ((t₁ - t₀) * bregmanTheta p C 1 t₁ / 2) • gradient (f (R₀ * F₀)) (x₀ + Δx)) := by
  intro L_d μ₀; have h1 := discreteMomentumPlus_bregmanDiscreteLagrangian_eq_dualAd p C 1 t₀ t₁
    (mdifferentiableAt_so3ProdEucKinEnergy n J _) hf₀ hf₁; rw [dualAd_sub, dualAd_smul] at h1
  have hmul : (R₀, Multiplicative.ofAdd x₀) * (F₀, Multiplicative.ofAdd Δx) =
      (R₀ * F₀, Multiplicative.ofAdd (x₀ + Δx)) := by rw [Prod.mul_def, ← ofAdd_add]
  have hf₁' : MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ)
      (fun q ↦ f q.1 q.2.toAdd) (R₀ * F₀, Multiplicative.ofAdd (x₀ + Δx)) := by rwa [← hmul]
  refine (so3ProdEucDualEquiv_eq_iff _ _).mpr fun x ↦ (DFunLike.congr_fun h1 _).trans ?_
  simp only [sub_apply, smul_apply, smul_eq_mul, apply_so3ProdEucAlgEquiv_symm,
    so3ProdEucDualEquiv_dualAd, so3ProdEucDualEquiv_leftTrivializedGrad hf₀, hmul,
    so3ProdEucDualEquiv_leftTrivializedGrad hf₁', Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, smul_dotProduct, inner_sub_left, real_inner_smul_left]; ring
/-- **Minus discrete energy on `SO(3) × ℝ^n` (`\label{eqn:Ek_Breg}`, L492–495)**. -/
theorem so3ProdEuc_discreteEnergyMinus_eq (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0)
    (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x₀ Δx : EuclideanSpace ℝ (Fin n)) :
    discreteEnergyMinus (bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1
        (fun q ↦ f q.1 q.2.toAdd)) t₀ t₁ (R₀, Multiplicative.ofAdd x₀)
        (F₀, Multiplicative.ofAdd Δx) = (bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) *
        ((1 / 2 : ℝ) * ‖Δx‖ ^ 2 + ((1 - F₀.1) * so3Jd J).trace) -
      ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₀ * f R₀ x₀ +
      (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) *
        ((1 / 2 : ℝ) * ‖Δx‖ ^ 2 + ((1 - F₀.1) * so3Jd J).trace) +
      (bregmanTheta p C 1 t₀ / 2) * f R₀ x₀ + (bregmanTheta p C 1 t₁ / 2) * f (R₀ * F₀) (x₀ + Δx)
    := by
  rw [discreteEnergyMinus_bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1 _ ht₀ ht₁ hh]
  simp only [so3ProdEucKinEnergy_apply, eucDiscreteKinEnergy_apply, so3DiscreteKinEnergy_apply,
    toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
/-- **Plus discrete energy on `SO(3) × ℝ^n` (`\label{eqn:Ekp_Breg}`, L492–495)**. -/
theorem so3ProdEuc_discreteEnergyPlus_eq (n : ℕ) (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0)
    (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x₀ Δx : EuclideanSpace ℝ (Fin n)) :
    discreteEnergyPlus (bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1
        (fun q ↦ f q.1 q.2.toAdd)) t₀ t₁ (R₀, Multiplicative.ofAdd x₀)
        (F₀, Multiplicative.ofAdd Δx) = -(bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) *
        ((1 / 2 : ℝ) * ‖Δx‖ ^ 2 + ((1 - F₀.1) * so3Jd J).trace) +
      ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₁ * f (R₀ * F₀) (x₀ + Δx) +
      (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) *
        ((1 / 2 : ℝ) * ‖Δx‖ ^ 2 + ((1 - F₀.1) * so3Jd J).trace) +
      (bregmanTheta p C 1 t₀ / 2) * f R₀ x₀ + (bregmanTheta p C 1 t₁ / 2) * f (R₀ * F₀) (x₀ + Δx)
    := by
  rw [discreteEnergyPlus_bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1 _ ht₀ ht₁ hh]
  simp only [so3ProdEucKinEnergy_apply, eucDiscreteKinEnergy_apply, so3DiscreteKinEnergy_apply,
    toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
private lemma so3ProdEucDualEquiv_discrete_match_iff {n : ℕ} {c₁ c₂ c₂' c₃ c₄ c₄' : ℝ}
    (hc₂ : c₂ = c₂') (hc₄ : c₄ = c₄') {μ₁ μ₂ μ₃ μ₄ : ProdDual n}
    {u₁ u₂ u₃ u₄ : Fin 3 → ℝ} {v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin n)}
    (h₁ : so3ProdEucDualEquiv n μ₁ = (u₁, v₁)) (h₂ : so3ProdEucDualEquiv n μ₂ = (u₂, v₂))
    (h₃ : so3ProdEucDualEquiv n μ₃ = (u₃, v₃)) (h₄ : so3ProdEucDualEquiv n μ₄ = (u₄, v₄)) :
    c₁ • μ₁ - c₂ • μ₂ = c₃ • μ₃ + c₄ • μ₄ ↔
      (c₁ • u₁ - c₂ • u₂ = c₃ • u₃ + c₄ • u₄) ∧ (c₁ • v₁ - c₂' • v₂ = c₃ • v₃ + c₄' • v₄) := by
  have hL : so3ProdEucDualEquiv n (c₁ • μ₁ - c₂ • μ₂) =
      (c₁ • u₁ - c₂ • u₂, c₁ • v₁ - c₂' • v₂) := (so3ProdEucDualEquiv_eq_iff _ _).mpr fun x ↦ by
    simp only [sub_apply, smul_apply, smul_eq_mul, apply_so3ProdEucAlgEquiv_symm, h₁, h₂, hc₂,
      sub_dotProduct, smul_dotProduct, inner_sub_left, real_inner_smul_left]; ring
  have hR : so3ProdEucDualEquiv n (c₃ • μ₃ + c₄ • μ₄) =
      (c₃ • u₃ + c₄ • u₄, c₃ • v₃ + c₄' • v₄) := (so3ProdEucDualEquiv_eq_iff _ _).mpr fun x ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul, apply_so3ProdEucAlgEquiv_symm, h₃, h₄, hc₄,
      add_dotProduct, smul_dotProduct, inner_add_left, real_inner_smul_left]; ring
  rw [← (so3ProdEucDualEquiv n).injective.eq_iff, hL, hR, Prod.ext_iff]
/-- **Discrete Euler–Lagrange decomposition on `SO(3) × ℝ^n` (`CDC21.1.tex` L492–495)**. -/
theorem satisfiesDiscreteEL_so3ProdEuc_iff
    {n : ℕ} {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) (p C : ℝ)
    (f : Matrix.specialOrthogonalGroup (Fin 3) ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (R : Fin (N + 1) → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Fin N → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (Δx : Fin N → EuclideanSpace ℝ (Fin n))
    (hkin_R : IsDiscreteKinematics R F) (hkin_x : ∀ k : Fin N, x k.succ = x k.castSucc + Δx k)
    (ht_pos : ∀ i : Fin (N + 1), 0 < t i) (ht_ne : ∀ k : Fin N, t k.succ - t k.castSucc ≠ 0)
    (hf : ∀ i : Fin (N + 1), MDifferentiableAt (so3ProdEucI n) 𝓘(ℝ, ℝ)
      (fun q ↦ f q.1 q.2.toAdd) (R i, Multiplicative.ofAdd (x i))) :
    SatisfiesDiscreteEL (so3ProdEucI n) (bregmanDiscreteLagrangian (so3ProdEucKinEnergy n J) p C 1
        (fun q ↦ f q.1 q.2.toAdd)) t (fun i ↦ (R i, Multiplicative.ofAdd (x i)))
        (fun k ↦ (F k, Multiplicative.ofAdd (Δx k))) ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N), let k' : Fin N := ⟨k.1 + 1, hk⟩
        let h_k := t k.succ - t k.castSucc; let h_k' := t k'.succ - t k'.castSucc
        let t_mid := (t k.castSucc + t k.succ) / 2; let t_mid' := (t k'.castSucc + t k'.succ) / 2
        ((bregmanPhi p 1 t_mid / h_k) • so3VeeMatrix (so3Jd J * (F k).1 - (F k).1ᵀ * so3Jd J) -
            ((h_k / 2) * bregmanTheta p C 1 (t k.succ)) •
              so3DualEquiv (leftTrivializedGrad so3I (fun M ↦ f M (x k.succ)) (R k.succ)) =
          (bregmanPhi p 1 t_mid' / h_k') • so3VeeMatrix ((F k').1 * so3Jd J - so3Jd J * (F k').1ᵀ)
            + ((h_k' / 2) * bregmanTheta p C 1 (t k'.castSucc)) • so3DualEquiv
              (leftTrivializedGrad so3I (fun M ↦ f M (x k'.castSucc)) (R k'.castSucc))) ∧
        ((bregmanPhi p 1 t_mid / h_k) • Δx k - (h_k * bregmanTheta p C 1 (t k.succ) / 2) •
            gradient (f (R k.succ)) (x k.succ) = (bregmanPhi p 1 t_mid' / h_k') • Δx k' +
          (h_k' * bregmanTheta p C 1 (t k'.castSucc) / 2) •
            gradient (f (R k'.castSucc)) (x k'.castSucc)) ∧
        (-(bregmanPhiDeriv p 1 t_mid / (2 * h_k)) * ((1 / 2 : ℝ) * ‖Δx k‖ ^ 2 +
            ((1 - (F k).1) * so3Jd J).trace) + (h_k / 2) * bregmanThetaDeriv p C 1 (t k.succ) *
            f (R k.succ) (x k.succ) + (bregmanPhi p 1 t_mid / h_k ^ 2) * ((1 / 2 : ℝ) * ‖Δx k‖ ^ 2
            + ((1 - (F k).1) * so3Jd J).trace) + (bregmanTheta p C 1 (t k.castSucc) / 2) *
            f (R k.castSucc) (x k.castSucc) + (bregmanTheta p C 1 (t k.succ) / 2) *
            f (R k.succ) (x k.succ) =
          (bregmanPhiDeriv p 1 t_mid' / (2 * h_k')) * ((1 / 2 : ℝ) * ‖Δx k'‖ ^ 2 +
            ((1 - (F k').1) * so3Jd J).trace) - (h_k' / 2) * bregmanThetaDeriv p C 1
            (t k'.castSucc) * f (R k'.castSucc) (x k'.castSucc) + (bregmanPhi p 1 t_mid' /
            h_k' ^ 2) * ((1 / 2 : ℝ) * ‖Δx k'‖ ^ 2 + ((1 - (F k').1) * so3Jd J).trace) +
            (bregmanTheta p C 1 (t k'.castSucc) / 2) * f (R k'.castSucc) (x k'.castSucc) +
            (bregmanTheta p C 1 (t k'.succ) / 2) * f (R k'.succ) (x k'.succ)) := by
  have hkinG : IsDiscreteKinematics (fun i ↦ (R i, Multiplicative.ofAdd (x i)))
      (fun k ↦ (F k, Multiplicative.ofAdd (Δx k))) := (isDiscreteKinematics_iff _ _).mpr fun k ↦
    Prod.ext ((isDiscreteKinematics_iff R F).mp hkin_R k)
      ((congrArg Multiplicative.ofAdd (hkin_x k)).trans (ofAdd_add _ _))
  refine ((satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff (so3ProdEucKinEnergy n J) p C 1 _ t _
    _ hkinG ht_pos ht_ne (fun k ↦ mdifferentiableAt_so3ProdEucKinEnergy n J _) hf).trans
    (forall₂_congr fun k hk ↦ ?_))
  dsimp only; rw [← and_assoc]
  refine and_congr (so3ProdEucDualEquiv_discrete_match_iff (div_mul_eq_mul_div _ 2 _)
    (div_mul_eq_mul_div _ 2 _) (so3ProdEucDualEquiv_leftTrivializedDiff_kinEnergy hJ (F k) (Δx k))
    (so3ProdEucDualEquiv_leftTrivializedGrad (hf k.succ))
    (so3ProdEucDualEquiv_dualAd_inv_kinEnergy hJ (F ⟨k.1 + 1, hk⟩) (Δx ⟨k.1 + 1, hk⟩))
    (so3ProdEucDualEquiv_leftTrivializedGrad (hf (⟨k.1 + 1, hk⟩ : Fin N).castSucc)))
    (by simp only [so3ProdEucKinEnergy_apply, eucDiscreteKinEnergy_apply,
      so3DiscreteKinEnergy_apply, toAdd_ofAdd])
end DiscreteProductIntegrator
end Papers.arxiv_2103_14166
