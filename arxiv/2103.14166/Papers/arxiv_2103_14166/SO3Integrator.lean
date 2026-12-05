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

public import Papers.arxiv_2103_14166.BregmanDiscrete
public import Papers.arxiv_2103_14166.SO3LieCalculus
public import Papers.arxiv_2103_14166.WahbaReprojection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Continuous and Discrete Bregman Variational Integrators on `SO(3)`

Formalization of Section IV.B of Lee, Tao, and Leok (`arXiv:2103.14166v1`, `CDC21.1.tex` lines
431–458, 463–474, 476–485) under standard Lean axioms: continuous Bregman dynamics
(`\label{eqn:EL_SO3}`, `\label{eqn:R_dot}`), discrete kinetic energy (`\label{eqn:Td_SO3}`),
Proposition 5 (`\label{prop:DEL_Breg_SO3}`, `\label{eqn:muk_SO3}`), sharp repair and erratum
counterexample for `\label{eqn:mukp_SO3}`, and explicit `arcsin` momentum solver
(`\label{eqn:Fk_SO3}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Manifold Matrix Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Continuous Bregman Dynamics on `SO(3)` -/

section ContinuousSO3Dynamics
/-- Continuous Bregman Lagrangian on `SO(3)` (`CDC21.1.tex` line 433) with $\lambda = 1$ and
inertia matrix $J$. -/
def so3BregmanLagrangian (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (t : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) : ℝ :=
  bregmanLagrangian so3I (so3InertiaOp J) p C 1 (fun g ↦ f g.1) t R (so3AlgEquiv.symm Ω)
theorem so3BregmanLagrangian_def (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :
    so3BregmanLagrangian J p C f = fun t R Ω ↦ bregmanLagrangian so3I
      (so3InertiaOp J) p C 1 (fun g ↦ f g.1) t R (so3AlgEquiv.symm Ω) := by rfl

/-- Explicit coordinate expansion $L(t, R, \Omega) = \frac{t^{p+1}}{2p} \Omega \cdot J\Omega -
C p t^{2p-1} f(R)$ (`CDC21.1.tex` line 433). -/
@[simp]
theorem so3BregmanLagrangian_eq (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (t : ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    so3BregmanLagrangian J p C f t R Ω =
      (t ^ (p + 1) / (2 * p)) * (Ω ⬝ᵥ (J *ᵥ Ω)) - C * p * t ^ (2 * p - 1) * f R.1 := by
  rw [so3BregmanLagrangian_def]; dsimp only
  rw [bregmanLagrangian_apply, so3InertiaOp_apply, so3AlgEquiv.apply_symm_apply,
    dotProduct_comm (J *ᵥ Ω) Ω, one_mul, show (1 + 1 : ℝ) = 2 by norm_num]
private lemma mfderiv_subtypeVal_specialOrthogonal_curveVelocity
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {t : ℝ}
    (hR : MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t) :
    mfderiv so3I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) (R t)
        (curveVelocity so3I R t) = deriv (fun τ ↦ (R τ).1) t := by
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := so3I)
    (I'' := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) t
    (Matrix.mdifferentiable_subtypeVal_specialUnitaryGroup (Fin 3) ℝ (R t)) hR (1 : ℝ)
  rw [curveVelocity_apply, ← hcomp]
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (fun τ ↦ (R τ).1) t (1 : ℝ) = _
  rw [← curveVelocity_apply, curveVelocity_eq_deriv]
private lemma mfderiv_subtypeVal_specialOrthogonal_injective
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Injective (mfderiv so3I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) g) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  let w : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    mfderiv so3I so3I (g⁻¹ * ·) g v
  have hw : mulInvariantVectorField w g = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  rw [← hw, Matrix.coe_mfderiv_subtypeVal_specialOrthogonal (Fin 3) g w,
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix] at hv
  have hgT : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2.1
  have hv' : g.1 * so3HatMatrix (so3AlgEquiv w) = 0 := hv
  have hhat : so3HatMatrix (so3AlgEquiv w) = 0 := by
    rw [← one_mul (so3HatMatrix (so3AlgEquiv w)), ← hgT, Matrix.mul_assoc, hv', Matrix.mul_zero]
  rw [← hw, show w = 0 from so3AlgEquiv.injective (by
    rw [map_zero]; exact so3HatMatrix_injective (hhat.trans so3HatMatrix_zero.symm)),
    GroupLieAlgebra.mulInvariantVectorField_apply, map_zero]; rfl

/-- **Left-trivialized `SO(3)` kinematics (`\label{eqn:R_dot}`, `CDC21.1.tex` line 438)**: along a
differentiable curve $R$, `IsKinematicsCurve` holds iff $\dot R(t) = R(t)\widehat{\Omega}(t)$. -/
theorem isKinematicsCurve_so3_iff
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : ℝ → Fin 3 → ℝ) (S : Set ℝ)
    (hR : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t) :
    IsKinematicsCurve so3I R (fun t ↦ so3AlgEquiv.symm (Ω t)) S ↔
      ∀ t ∈ S, deriv (fun τ ↦ (R τ).1) t = (R t).1 * so3HatMatrix (Ω t) := by
  rw [isKinematicsCurve_iff]
  refine forall₂_congr fun t ht ↦ ?_
  rw [← (mfderiv_subtypeVal_specialOrthogonal_injective (R t)).eq_iff,
    mfderiv_subtypeVal_specialOrthogonal_curveVelocity (hR t ht),
    Matrix.coe_mfderiv_subtypeVal_specialOrthogonal (Fin 3) (R t) (so3AlgEquiv.symm (Ω t)),
    coe_specialOrthogonalGroupLieAlgebraLieEquivSo_so3AlgEquiv_symm]; exact Iff.rfl
private lemma strongDual_eq_iff_dotProduct
    (μ ν : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :
    μ = ν ↔ ∀ x : Fin 3 → ℝ, μ (so3AlgEquiv.symm x) = ν (so3AlgEquiv.symm x) :=
  ⟨fun h x ↦ h ▸ rfl, fun h ↦ ContinuousLinearMap.ext fun η ↦ by
    simpa only [so3AlgEquiv.symm_apply_apply] using h (so3AlgEquiv η)⟩
private lemma vec_eq_iff_dotProduct (u v : Fin 3 → ℝ) :
    u = v ↔ ∀ x : Fin 3 → ℝ, u ⬝ᵥ x = v ⬝ᵥ x :=
  ⟨fun h x ↦ h ▸ rfl, fun h ↦ by ext i; simpa [dotProduct_single] using h (Pi.single i 1)⟩
private lemma so3_el_eq_zero_iff
    {μ₁ μ₂ μ₃ μ₄ : StrongDual ℝ (GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ))}
    {c₁ c₁' c₂ : ℝ} (hc₁ : c₁ = c₁') {v₁ v₂ v₃ v₄ : Fin 3 → ℝ}
    (h₁ : so3DualEquiv μ₁ = v₁) (h₂ : so3DualEquiv μ₂ = v₂)
    (h₃ : so3DualEquiv μ₃ = -v₃) (h₄ : so3DualEquiv μ₄ = v₄) :
    μ₁ + c₁ • μ₂ - μ₃ + c₂ • μ₄ = 0 ↔ v₁ + c₁' • v₂ + v₃ + c₂ • v₄ = 0 := by
  have hel : so3DualEquiv (μ₁ + c₁ • μ₂ - μ₃ + c₂ • μ₄) =
      so3DualEquiv μ₁ + c₁ • so3DualEquiv μ₂ - so3DualEquiv μ₃ + c₂ • so3DualEquiv μ₄ :=
    (so3DualEquiv_eq_iff _ _).mpr fun x ↦ by
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, apply_eq_dotProduct_so3DualEquiv,
        so3AlgEquiv.apply_symm_apply, add_dotProduct, sub_dotProduct, smul_dotProduct]
  rw [← so3DualEquiv.map_eq_zero_iff, hel, hc₁, h₁, h₂, h₃, h₄, sub_neg_eq_add]

/-- **Continuous Bregman Euler–Lagrange equation on `SO(3)` (`\label{eqn:EL_SO3}`, `CDC21.1.tex`
line 437)** for differentiable $\Omega$ on $S$ and $\lambda = 1$. -/
theorem satisfiesBregmanEL_so3_iff
    (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : ℝ → Fin 3 → ℝ) (S : Set ℝ)
    (hΩ : ∀ t ∈ S, DifferentiableAt ℝ Ω t) :
    SatisfiesBregmanEL so3I (so3InertiaOp J) p C 1 (fun g ↦ f g.1) R
        (fun t ↦ so3AlgEquiv.symm (Ω t)) S ↔
      IsKinematicsCurve so3I R (fun t ↦ so3AlgEquiv.symm (Ω t)) S ∧
        ∀ t ∈ S,
          J *ᵥ deriv Ω t + ((p + 1) / t) • (J *ᵥ Ω t) +
            so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) +
            (C * p ^ 2 * t ^ (p - 2)) •
              so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R t)) = 0 := by
  rw [satisfiesBregmanEL_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  let φ : (Fin 3 → ℝ) →L[ℝ] so3Model :=
    (lieAlgEquivModel so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).toContinuousLinearMap.comp
      so3AlgEquiv.symm.toContinuousLinearMap
  have hderiv : lieAlgCurveDeriv so3I (fun τ ↦ so3AlgEquiv.symm (Ω τ)) t =
      so3AlgEquiv.symm (deriv Ω t) := by
    have hc : HasDerivAt (fun τ ↦ φ (Ω τ)) (φ (deriv Ω t)) t :=
      φ.hasFDerivAt.comp_hasDerivAt t (hΩ t ht).hasDerivAt
    rw [lieAlgCurveDeriv_def]
    change (lieAlgEquivModel so3I _).symm (deriv (fun τ ↦ φ (Ω τ)) t) = _
    rw [hc.deriv]; exact lieAlgEquivModel_symm_apply_lieAlgEquivModel _
  have hcross : so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) = -((J *ᵥ Ω t) ⨯₃ Ω t) := by
    rw [so3HatMatrix_mulVec]; ext i; fin_cases i <;> simp [cross_apply] <;> ring
  refine so3_el_eq_zero_iff (by rw [one_mul]) ?_ ?_ ?_ rfl
  · rw [so3DualEquiv_so3InertiaOp, congrArg (J *ᵥ so3AlgEquiv ·) hderiv,
      so3AlgEquiv.apply_symm_apply]
  · rw [so3DualEquiv_so3InertiaOp, so3AlgEquiv.apply_symm_apply]
  · rw [so3DualEquiv_dualInfAd, so3DualEquiv_so3InertiaOp, so3AlgEquiv.apply_symm_apply, hcross,
      neg_neg]

/-- **Full continuous Bregman Euler–Lagrange equivalence on `SO(3)` (`\label{eqn:EL_SO3}`,
`\label{eqn:R_dot}`, `CDC21.1.tex` lines 433–439)** on open $S \subseteq (0, \infty)$ with
$J^T = J$ and $p \ne 0$. -/
theorem satisfiesContinuousEL_so3_iff
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) {p C : ℝ} (hp : p ≠ 0)
    {f : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {R : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hS_pos : S ⊆ Ioi 0)
    (hR : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) so3I R t)
    (hΩ : ∀ t ∈ S, DifferentiableAt ℝ Ω t)
    (hf : ∀ t ∈ S, MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1) (R t)) :
    SatisfiesContinuousEL so3I
        (bregmanLagrangian so3I (so3InertiaOp J) p C 1 (fun g ↦ f g.1)) R
        (fun t ↦ so3AlgEquiv.symm (Ω t)) S ↔
      (∀ t ∈ S, deriv (fun τ ↦ (R τ).1) t = (R t).1 * so3HatMatrix (Ω t)) ∧
        ∀ t ∈ S,
          J *ᵥ deriv Ω t + ((p + 1) / t) • (J *ᵥ Ω t) +
            so3HatMatrix (Ω t) *ᵥ (J *ᵥ Ω t) +
            (C * p ^ 2 * t ^ (p - 2)) •
              so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R t)) = 0 := by
  have hsymm : ∀ ξ ζ : GroupLieAlgebra so3I (Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      so3InertiaOp J ξ ζ = so3InertiaOp J ζ ξ := fun ξ ζ ↦ by
    simp only [so3InertiaOp_apply]; rw [dotProduct_comm (J *ᵥ _), Matrix.dotProduct_mulVec]
    conv_lhs => rw [← Matrix.transpose_transpose J, Matrix.vecMul_transpose, hJ]
  have hξ : ∀ t ∈ S, DifferentiableAt ℝ (fun τ ↦ lieAlgEquivModel so3I
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) (so3AlgEquiv.symm (Ω τ))) t := fun t ht ↦
    ((lieAlgEquivModel so3I _).toContinuousLinearMap.comp
      so3AlgEquiv.symm.toContinuousLinearMap).differentiableAt.comp t (hΩ t ht)
  rw [satisfiesContinuousEL_bregmanLagrangian_iff hsymm hp hS hS_pos hξ hf,
    satisfiesBregmanEL_so3_iff J p C f R Ω S hΩ, isKinematicsCurve_so3_iff R Ω S hR]
end ContinuousSO3Dynamics

/-! ### 2. Discrete Kinetic Energy and Proposition 5 on `SO(3)` -/

section DiscreteSO3Energy
/-- Discrete kinetic energy $T_d(F) = \mathrm{tr}((I - F) J_d)$ on `SO(3)` (`\label{eqn:Td_SO3}`,
`CDC21.1.tex` line 450). -/
def so3DiscreteKinEnergy (J : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  ((1 - F.1) * so3Jd J).trace
theorem so3DiscreteKinEnergy_def (J : Matrix (Fin 3) (Fin 3) ℝ) :
    so3DiscreteKinEnergy J = fun F ↦ ((1 - F.1) * so3Jd J).trace := by rfl
@[simp] theorem so3DiscreteKinEnergy_apply (J : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DiscreteKinEnergy J F = ((1 - F.1) * so3Jd J).trace := by rfl
theorem coe_inv_specialOrthogonal (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (F⁻¹).1 = F.1ᵀ := by
  have hinv : (F⁻¹).1 * F.1 = 1 := congrArg Subtype.val (inv_mul_cancel F)
  rw [← mul_one (F⁻¹).1, ← (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.2.1,
    ← Matrix.mul_assoc, hinv, one_mul]

/-- Time-reversal symmetry $T_d(F^{-1}) = T_d(F)$ (`CDC21.1.tex` line 452) for symmetric $J$. -/
theorem so3DiscreteKinEnergy_inv {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DiscreteKinEnergy J F⁻¹ = so3DiscreteKinEnergy J F := by
  rw [so3DiscreteKinEnergy_apply, so3DiscreteKinEnergy_apply, coe_inv_specialOrthogonal,
    ← Matrix.trace_transpose, Matrix.transpose_mul, so3Jd_transpose hJ,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- Self-adjointness of the discrete Bregman Lagrangian on `SO(3)` for symmetric $J$. -/
theorem isSelfAdjointDiscreteLagrangian_so3 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (p C lam : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) : IsSelfAdjointDiscreteLagrangian
      (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C lam (fun R ↦ f R.1)) :=
  isSelfAdjointDiscreteLagrangian_bregman _ p C lam _ fun F ↦ so3DiscreteKinEnergy_inv hJ F
private lemma traceMul_continuous (B : Matrix (Fin 3) (Fin 3) ℝ) :
    @Continuous _ _ (Matrix.linftyOpTopologicalSpace (Fin 3) (Fin 3) ℝ) _
      (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ (X * B).trace) := by
  rw [Matrix.linftyOpTopologicalSpace_eq]
  have e (i j : Fin 3) : Continuous (fun X : Fin 3 → Fin 3 → ℝ ↦ X i j * B j i) := by
    have h : Continuous (fun X : Fin 3 → Fin 3 → ℝ ↦ X i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact h.mul continuous_const
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have r (i : Fin 3) := ((e i 0).add (e i 1)).add (e i 2)
  exact ((r 0).add (r 1)).add (r 2)
private def traceMulCLM_normed (B : Matrix (Fin 3) (Fin 3) ℝ) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup.toAddCommMonoid ℝ _ _
      Matrix.linftyOpNormedSpace.toModule _ where
  toFun X := (X * B).trace
  map_add' X Y := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]
  cont := traceMul_continuous B
private lemma hasFDerivAt_congr_inst {E : Type*} {A₁ A₂ : AddCommGroup E} (hA : A₁ = A₂)
    {M₁ : @Module ℝ E _ A₁.toAddCommMonoid} {M₂ : @Module ℝ E _ A₂.toAddCommMonoid}
    (hsmul : ∀ (c : ℝ) (x : E), @HSMul.hSMul _ _ _ (@instHSMul _ _ M₁.toSMul) c x =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ M₂.toSMul) c x)
    {T₁ T₂ : TopologicalSpace E} (hT : T₁ = T₂) {f : E → ℝ}
    {f' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E T₁ A₁.toAddCommMonoid ℝ _ _ M₁ _}
    {f'' : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E T₂ A₂.toAddCommMonoid ℝ _ _ M₂ _}
    {x : E} (hf' : ∀ v, f' v = f'' v) (h : @HasFDerivAt ℝ _ E A₁ M₁ T₁ ℝ _ _ _ f f' x) :
    @HasFDerivAt ℝ _ E A₂ M₂ T₂ ℝ _ _ _ f f'' x := by
  subst hA hT; have hME := Module.ext' M₁ M₂ hsmul; subst hME
  rw [← ContinuousLinearMap.ext hf']; exact h
private lemma hasFDerivAt_so3DiscreteKinAmbient_normed (J M : Matrix (Fin 3) (Fin 3) ℝ) :
    @HasFDerivAt ℝ _ (Matrix (Fin 3) (Fin 3) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      ℝ _ _ _ (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ((1 - X) * so3Jd J).trace)
      (-traceMulCLM_normed (so3Jd J)) M := by
  rw [show (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ((1 - X) * so3Jd J).trace) = fun X ↦
      (so3Jd J).trace - traceMulCLM_normed (so3Jd J) X from funext fun X ↦ by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]; rfl]
  exact ((hasFDerivAt_const (so3Jd J).trace M).sub
    (traceMulCLM_normed (so3Jd J)).hasFDerivAt).congr_fderiv (by ext; simp)

/-- Manifold differentiability of `so3DiscreteKinEnergy J` everywhere on `SO(3)`. -/
theorem mdifferentiableAt_so3DiscreteKinEnergy (J : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    MDifferentiableAt so3I 𝓘(ℝ, ℝ) (so3DiscreteKinEnergy J) F :=
  (hasFDerivAt_so3DiscreteKinAmbient_normed J F.1).differentiableAt.mdifferentiableAt.comp F
    (Matrix.mdifferentiable_subtypeVal_specialUnitaryGroup (Fin 3) ℝ F)

/-- Left-trivialized differential of `so3DiscreteKinEnergy J` without assuming $J^T = J$. -/
theorem so3DualEquiv_leftTrivializedDiff_kinEnergy_gen (J : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DualEquiv (leftTrivializedDiff so3I (so3DiscreteKinEnergy J) F) =
      so3VeeMatrix (so3Jd J * F.1 - F.1ᵀ * (so3Jd J)ᵀ) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ (X * so3Jd J).trace
      map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
      cont := traceMul_continuous (so3Jd J) }
  have hL : HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ((1 - X) * so3Jd J).trace) (-L) F.1 :=
    hasFDerivAt_congr_inst (AddCommGroup.ext (funext fun _ ↦ funext fun _ ↦ rfl)) (fun _ _ ↦ rfl)
      (Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ) (fun _ ↦ by simp only [neg_apply]; rfl)
      (hasFDerivAt_so3DiscreteKinAmbient_normed J F.1)
  have hgrad : so3AmbientGrad (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ((1 - X) * so3Jd J).trace) F.1 =
      -(so3Jd J)ᵀ := by
    ext a b; rw [so3AmbientGrad_def, Matrix.of_apply, hL.fderiv]
    change -(Matrix.single a b (1 : ℝ) * so3Jd J).trace = -so3Jd J b a
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
  change so3DualEquiv (leftTrivializedDiff so3I
      (fun X : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ ((1 - X.1) * so3Jd J).trace) F) = _
  rw [so3DualEquiv_leftTrivializedDiff_comp_val hL.differentiableAt, hgrad, Matrix.mul_neg,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, sub_neg_eq_add,
    neg_add_eq_sub]

/-- **Left-trivialized differential of `so3DiscreteKinEnergy J`** (`CDC21.1.tex` line 473):
when $J^T = J$, `(T^*_I L_F (D_F T_d))^∨ = (J_d F - F^T J_d)^∨`. -/
theorem so3DualEquiv_leftTrivializedDiff_kinEnergy {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DualEquiv (leftTrivializedDiff so3I (so3DiscreteKinEnergy J) F) =
      so3VeeMatrix (so3Jd J * F.1 - F.1ᵀ * so3Jd J) := by
  rw [so3DualEquiv_leftTrivializedDiff_kinEnergy_gen, so3Jd_transpose hJ]
private lemma mulVec_so3VeeMatrix_so3Jd_sub {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    F.1 *ᵥ so3VeeMatrix (so3Jd J * F.1 - F.1ᵀ * so3Jd J) =
      so3VeeMatrix (F.1 * so3Jd J - so3Jd J * F.1ᵀ) := by
  let A := so3Jd J * F.1 - F.1ᵀ * so3Jd J
  have hA_skew : Aᵀ = -A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      so3Jd_transpose hJ]; abel
  let η := so3AlgEquiv.symm (so3VeeMatrix A)
  have hhat : so3HatMatrix (F.1 *ᵥ so3VeeMatrix A) = F.1 * A * F.1ᵀ := by
    rw [show so3VeeMatrix A = so3AlgEquiv η from (so3AlgEquiv.apply_symm_apply _).symm,
      ← so3AlgEquiv_tangentAd F η, ← coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix,
      Matrix.coe_specialOrthogonalGroupLieAlgebraLieEquivSo_tangentAd,
      coe_specialOrthogonalGroupLieAlgebraLieEquivSo_eq_so3HatMatrix, so3AlgEquiv.apply_symm_apply,
      so3HatMatrix_so3VeeMatrix_of_skew hA_skew]
  have hFFT : F.1 * F.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.2.1
  rw [← so3VeeMatrix_so3HatMatrix (F.1 *ᵥ so3VeeMatrix A), hhat]
  simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hFFT, Matrix.mul_one]
  rw [← Matrix.mul_assoc F.1 F.1ᵀ, hFFT, Matrix.one_mul]

/-- **Coadjoint kinetic-energy differential on `SO(3)` (`CDC21.1.tex` line 457)**: when $J^T = J$,
`so3DualEquiv (dualAd so3I F⁻¹ (leftTrivializedDiff so3I (so3DiscreteKinEnergy J) F)) =
(F J_d - J_d F^T)^∨`. -/
theorem so3DualEquiv_dualAd_inv_kinEnergy {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J)
    (F : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3DualEquiv (dualAd so3I F⁻¹ (leftTrivializedDiff so3I (so3DiscreteKinEnergy J) F)) =
      so3VeeMatrix (F.1 * so3Jd J - so3Jd J * F.1ᵀ) := by
  rw [so3DualEquiv_dualAd, coe_inv_specialOrthogonal, Matrix.transpose_transpose,
    so3DualEquiv_leftTrivializedDiff_kinEnergy hJ]; exact mulVec_so3VeeMatrix_so3Jd_sub hJ F

/-- **Proposition 5 (`\label{prop:DEL_Breg_SO3}`, `\label{eqn:muk_SO3}`, `CDC21.1.tex` line
457)**: explicit minus discrete momentum $\mu_k$ on `SO(3)`. -/
theorem so3MomentumMinus_bregman
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (t₀ t₁ : ℝ)
    {R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hf₀ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1) R₀)
    (hf₁ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1) (R₀ * F₀)) :
    so3DualEquiv (discreteMomentumMinus so3I
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ F₀) =
      (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀)) •
          so3VeeMatrix (F₀.1 * so3Jd J - so3Jd J * F₀.1ᵀ) +
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
          so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀) := by
  refine (so3DualEquiv_eq_iff _ _).mpr fun x ↦ (DFunLike.congr_fun
    (discreteMomentumMinus_bregmanDiscreteLagrangian p C 1 t₀ t₁
      (mdifferentiableAt_so3DiscreteKinEnergy J F₀) hf₀ hf₁ (f := fun R ↦ f R.1) (g₀ := R₀))
    (so3AlgEquiv.symm x)).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, apply_eq_dotProduct_so3DualEquiv,
    so3AlgEquiv.apply_symm_apply, so3DualEquiv_dualAd_inv_kinEnergy hJ F₀, bregmanTimeMidpoint_eq,
    add_dotProduct, smul_dotProduct]

/-- **Proposition 5 (`\label{prop:DEL_Breg_SO3}`, `\label{eqn:Ek_Breg}`)**: explicit minus discrete
energy $E_k$ on `SO(3)`. -/
theorem so3DiscreteEnergyMinus_bregman (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hh : t₁ - t₀ ≠ 0) (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    discreteEnergyMinus
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ F₀ =
      (bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * ((1 - F₀.1) * so3Jd J).trace -
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₀ * f R₀.1 +
        (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * ((1 - F₀.1) * so3Jd J).trace +
        (bregmanTheta p C 1 t₀ / 2) * f R₀.1 + (bregmanTheta p C 1 t₁ / 2) * f (R₀ * F₀).1 := by
  simpa only [so3DiscreteKinEnergy_apply] using discreteEnergyMinus_bregmanDiscreteLagrangian
    (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1) ht₀ ht₁ hh R₀ F₀

/-- **Proposition 5 (`\label{prop:DEL_Breg_SO3}`, `\label{eqn:Ekp_Breg}`)**: explicit plus discrete
energy $E_{k+1}$ on `SO(3)`. -/
theorem so3DiscreteEnergyPlus_bregman (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ)
    (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hh : t₁ - t₀ ≠ 0) (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    discreteEnergyPlus
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ F₀ =
      -(bregmanPhiDeriv p 1 ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * ((1 - F₀.1) * so3Jd J).trace +
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C 1 t₁ * f (R₀ * F₀).1 +
        (bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * ((1 - F₀.1) * so3Jd J).trace +
        (bregmanTheta p C 1 t₀ / 2) * f R₀.1 + (bregmanTheta p C 1 t₁ / 2) * f (R₀ * F₀).1 := by
  simpa only [so3DiscreteKinEnergy_apply] using discreteEnergyPlus_bregmanDiscreteLagrangian
    (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1) ht₀ ht₁ hh R₀ F₀

/-- **Sharp Repair of `\label{eqn:mukp_SO3}` (`CDC21.1.tex` line 458)**: exact recursive momentum
update $\mu_{k+1} = F_k^T(\mu_k - \frac{h_k\theta_k}{2}\nabla_{\mathsf{L}} f_k) -
\frac{h_k\theta_{k+1}}{2}\nabla_{\mathsf{L}} f_{k+1}$. -/
theorem so3MomentumPlus_bregman_true
    (J : Matrix (Fin 3) (Fin 3) ℝ) (p C : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (t₀ t₁ : ℝ) {R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hf₀ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1) R₀)
    (hf₁ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1) (R₀ * F₀)) :
    so3DualEquiv (discreteMomentumPlus so3I
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ F₀) =
      F₀.1ᵀ *ᵥ (so3DualEquiv (discreteMomentumMinus so3I
          (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1))
          t₀ t₁ R₀ F₀) -
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
          so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)) -
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₁) •
          so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) (R₀ * F₀)) := by
  have h1 := discreteMomentumPlus_bregmanDiscreteLagrangian_eq_dualAd p C 1 t₀ t₁
    (mdifferentiableAt_so3DiscreteKinEnergy J F₀) hf₀ hf₁
  rw [dualAd_sub, dualAd_smul] at h1
  refine (so3DualEquiv_eq_iff _ _).mpr fun x ↦
    (DFunLike.congr_fun h1 (so3AlgEquiv.symm x)).trans ?_
  simp only [sub_apply, smul_apply, smul_eq_mul, apply_eq_dotProduct_so3DualEquiv,
    so3AlgEquiv.apply_symm_apply, so3DualEquiv_dualAd, sub_dotProduct, smul_dotProduct,
    Matrix.mulVec_sub, Matrix.mulVec_smul]

/-- **Proposition 5 (`\label{prop:DEL_Breg_SO3}`)**: characterization of `SatisfiesDiscreteEL` for
the discrete Bregman Lagrangian on `SO(3)`. -/
theorem satisfiesDiscreteEL_so3_iff
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : Jᵀ = J) (p C : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (R : Fin (N + 1) → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : Fin N → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hkin : IsDiscreteKinematics R F) (ht_pos : ∀ i : Fin (N + 1), 0 < t i)
    (ht_ne : ∀ k : Fin N, t k.succ - t k.castSucc ≠ 0)
    (hf : ∀ i : Fin (N + 1), MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1) (R i)) :
    SatisfiesDiscreteEL so3I
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun g ↦ f g.1)) t R F ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        let h_k := t k.succ - t k.castSucc; let h_k' := t k'.succ - t k'.castSucc
        let t_mid := (t k.castSucc + t k.succ) / 2; let t_mid' := (t k'.castSucc + t k'.succ) / 2
        (bregmanPhi p 1 t_mid / h_k) •
              so3VeeMatrix (so3Jd J * (F k).1 - (F k).1ᵀ * so3Jd J) -
            ((h_k / 2) * bregmanTheta p C 1 (t k.succ)) •
              so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R k.succ)) =
          (bregmanPhi p 1 t_mid' / h_k') •
              so3VeeMatrix ((F k').1 * so3Jd J - so3Jd J * (F k').1ᵀ) +
            ((h_k' / 2) * bregmanTheta p C 1 (t k'.castSucc)) •
              so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) (R k'.castSucc)) ∧
        -(bregmanPhiDeriv p 1 t_mid / (2 * h_k)) * ((1 - (F k).1) * so3Jd J).trace +
            (h_k / 2) * bregmanThetaDeriv p C 1 (t k.succ) * f (R k.succ).1 +
            (bregmanPhi p 1 t_mid / h_k ^ 2) * ((1 - (F k).1) * so3Jd J).trace +
            (bregmanTheta p C 1 (t k.castSucc) / 2) * f (R k.castSucc).1 +
            (bregmanTheta p C 1 (t k.succ) / 2) * f (R k.succ).1 =
          (bregmanPhiDeriv p 1 t_mid' / (2 * h_k')) * ((1 - (F k').1) * so3Jd J).trace -
            (h_k' / 2) * bregmanThetaDeriv p C 1 (t k'.castSucc) * f (R k'.castSucc).1 +
            (bregmanPhi p 1 t_mid' / h_k' ^ 2) * ((1 - (F k').1) * so3Jd J).trace +
            (bregmanTheta p C 1 (t k'.castSucc) / 2) * f (R k'.castSucc).1 +
            (bregmanTheta p C 1 (t k'.succ) / 2) * f (R k'.succ).1 := by
  rw [satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff (so3DiscreteKinEnergy J) p C 1
      (fun g ↦ f g.1) t R F hkin ht_pos ht_ne
      (fun k ↦ mdifferentiableAt_so3DiscreteKinEnergy J (F k)) hf]
  refine forall₂_congr fun k hk ↦ and_congr ?_ Iff.rfl
  rw [strongDual_eq_iff_dotProduct, vec_eq_iff_dotProduct]; refine forall_congr' fun x ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, apply_eq_dotProduct_so3DualEquiv,
    so3AlgEquiv.apply_symm_apply, so3DualEquiv_leftTrivializedDiff_kinEnergy hJ,
    so3DualEquiv_dualAd_inv_kinEnergy hJ, sub_dotProduct, add_dotProduct, smul_dotProduct]

end DiscreteSO3Energy

/-! ### 3. Explicit `arcsin` Momentum Solver (`\label{eqn:Fk_SO3}`) -/

section ExplicitMomentumSolver
private lemma dotProduct_self_eq_norm_sq (a : Fin 3 → ℝ) : a ⬝ᵥ a = ‖WithLp.toLp 2 a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) (WithLp.toLp 2 a)]
  simp [dotProduct, Real.norm_eq_abs, sq]
private lemma normalize_dot_self {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    ((‖WithLp.toLp 2 w‖)⁻¹ • w) ⬝ᵥ ((‖WithLp.toLp 2 w‖)⁻¹ • w) = 1 := by
  have hr : ‖WithLp.toLp 2 w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
    hw (WithLp.toLp_injective 2 (h0.trans (WithLp.toLp_zero 2).symm))
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_self_eq_norm_sq]
  field_simp [hr]
private lemma so3HatMatrix_sq_trace_of_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) :
    (so3HatMatrix u ^ 2).trace = -2 := by
  rw [pow_two, so3HatMatrix_mul_so3HatMatrix, Matrix.trace_sub, Matrix.trace_vecMulVec, hu,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp [smul_eq_mul]; norm_num
private lemma so3_eq_one_of_sq_one_of_one_le_trace
    {F : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hsq : F.1 * F.1 = 1) (htr : 1 ≤ F.1.trace) :
    F.1 = 1 := by
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, (1 - F.1) i j ≠ 0 := by
    by_contra h; push Not at h; exact hne (sub_eq_zero.mp (Matrix.ext h)).symm
  let w : Fin 3 → ℝ := (1 - F.1) *ᵥ Pi.single j 1
  have hw_ne : w ≠ 0 := fun hw0 ↦ hij (by
    simpa [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hw0 i)
  have hFw : F.1 *ᵥ w = -w := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hsq,
      ← neg_sub (1 : Matrix (Fin 3) (Fin 3) ℝ) F.1, Matrix.neg_mulVec]
  let u : Fin 3 → ℝ := (‖WithLp.toLp 2 w‖)⁻¹ • w
  have hu : u ⬝ᵥ u = 1 := normalize_dot_self hw_ne
  have hFu : F.1 *ᵥ u = -u := by simp only [u, Matrix.mulVec_smul, hFw, smul_neg]
  let U : Matrix (Fin 3) (Fin 3) ℝ := so3HatMatrix u
  have hFU : F.1 * U = -U * F.1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, U,
      so3HatMatrix_mulVec, ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup F.2, hFu]
    ext a; fin_cases a <;> simp [cross_apply]
  have hU2F_tr : (U ^ 2 * F.1).trace = 0 := by
    have htr_neg : (U ^ 2 * F.1).trace = -(U ^ 2 * F.1).trace := calc
      (U ^ 2 * F.1).trace = (U * (U * F.1)).trace := by rw [pow_two, Matrix.mul_assoc]
      _ = (U * -(F.1 * U)).trace := by rw [hFU, neg_mul, neg_neg]
      _ = -(U ^ 2 * F.1).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (U * F.1), ← Matrix.mul_assoc, ← pow_two]
    linarith
  have huuF_tr : (Matrix.vecMulVec u u * F.1).trace = -1 := by
    rw [Matrix.trace_mul_comm, show (F.1 * Matrix.vecMulVec u u).trace = (F.1 *ᵥ u) ⬝ᵥ u from by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring, hFu, neg_dotProduct, hu]
  rw [← Matrix.one_mul F.1, show (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.vecMulVec u u - U ^ 2
      from by rw [pow_two U, show U = so3HatMatrix u from rfl, so3HatMatrix_mul_so3HatMatrix, hu,
        one_smul]; abel, Matrix.sub_mul, Matrix.trace_sub, huuF_tr, hU2F_tr] at htr; linarith
private lemma skew_part_and_trace_determine_so3
    {F : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {a : Fin 3 → ℝ}
    (ha : ‖WithLp.toLp 2 a‖ ≤ 1) (hskew : (1 / 2 : ℝ) • so3VeeMatrix (F.1 - F.1ᵀ) = a)
    (htr : 1 ≤ F.1.trace) : F = so3ExplicitUpdate a := by
  apply Subtype.ext; by_cases ha0 : a = 0
  · subst ha0
    have hvee0 : so3VeeMatrix (F.1 - F.1ᵀ) = 0 := by
      have h := congrArg ((2 : ℝ) • ·) hskew; rw [smul_smul] at h; norm_num at h; exact h
    have hFT : F.1ᵀ = F.1 := (sub_eq_zero.mp (by rw [← so3HatMatrix_so3VeeMatrix_of_skew
      (A := F.1 - F.1ᵀ) (by simp [Matrix.transpose_sub]), hvee0, so3HatMatrix_zero])).symm
    have hsq : F.1 * F.1 = 1 := by
      have hFF := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.2.1; rwa [hFT] at hFF
    rw [so3_eq_one_of_sq_one_of_one_le_trace hsq htr, coe_so3ExplicitUpdate]; simp
  · have hr_pos : 0 < ‖WithLp.toLp 2 a‖ := norm_pos_iff.mpr fun h0 ↦
      ha0 (WithLp.toLp_injective 2 (h0.trans (WithLp.toLp_zero 2).symm))
    let r := ‖WithLp.toLp 2 a‖; have hr' : r ≠ 0 := hr_pos.ne'
    let u := r⁻¹ • a; have hu : u ⬝ᵥ u = 1 := normalize_dot_self ha0
    let U := so3HatMatrix u; let S := so3HatMatrix a; let C := (1 / 2 : ℝ) • (F.1 + F.1ᵀ)
    have hS_eq : S = (1 / 2 : ℝ) • (F.1 - F.1ᵀ) := by dsimp only [S]; rw [← hskew,
      so3HatMatrix_smul, so3HatMatrix_so3VeeMatrix_of_skew (by simp [Matrix.transpose_sub])]
    have hS_rU : S = r • U := by
      dsimp only [S, U]; rw [← so3HatMatrix_smul, show r • u = a from by simp [u, smul_smul, hr']]
    have hF_add : F.1 = C + S := by rw [hS_eq]; ext i j; simp [C, smul_eq_mul]; ring
    have hFT_sub : F.1ᵀ = C - S := by rw [hS_eq]; ext i j; simp [C, smul_eq_mul]; ring
    have hC_symm : Cᵀ = C := by simp [C, add_comm]
    have hFF1 : (C + S) * (C - S) = 1 := by
      rw [← hF_add, ← hFT_sub]; exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.2.1
    have hFF2 : (C - S) * (C + S) = 1 := by
      rw [← hF_add, ← hFT_sub]; exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp F.2.1
    have hCU_comm : C * U = U * C := by
      have h2 : (2 : ℝ) • (S * C - C * S) = 0 := by
        rw [← show (C + S) * (C - S) - (C - S) * (C + S) = 0 from by rw [hFF1, hFF2, sub_self]]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; module
      have hCS := (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)).symm
      rw [hS_rU, Matrix.mul_smul C r U, Matrix.smul_mul r U C] at hCS
      exact (smul_right_inj hr').mp hCS
    have hC_sq : C ^ 2 = 1 + S ^ 2 := by
      have h2 : (2 : ℝ) • (C ^ 2 - S ^ 2) = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [← show (C + S) * (C - S) + (C - S) * (C + S) = (2 : ℝ) • 1 from by
          rw [hFF1, hFF2, two_smul], pow_two, pow_two]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]; module
      exact eq_add_of_sub_eq ((smul_right_inj two_ne_zero).mp h2)
    have hUC_skew : (U * C)ᵀ = -(U * C) := by
      rw [Matrix.transpose_mul, hC_symm, so3HatMatrix_transpose, Matrix.mul_neg, hCU_comm]
    let w := so3VeeMatrix (U * C); let β := w ⬝ᵥ u
    have hUUC : so3HatMatrix u * so3HatMatrix w = so3HatMatrix w * so3HatMatrix u := by
      rw [show so3HatMatrix w = U * C from so3HatMatrix_so3VeeMatrix_of_skew hUC_skew]
      change U * (U * C) = (U * C) * U; rw [Matrix.mul_assoc, hCU_comm, ← Matrix.mul_assoc]
    rw [so3HatMatrix_mul_so3HatMatrix, so3HatMatrix_mul_so3HatMatrix,
      dotProduct_comm w u] at hUUC
    have hUC_eq : U * C = β • U := by
      have hm := congrArg (· *ᵥ u)
        (by simpa using hUUC : Matrix.vecMulVec w u = Matrix.vecMulVec u w)
      have hw : so3VeeMatrix (U * C) = β • u := by
        simpa [w, Matrix.vecMulVec_mulVec, dotProduct_comm, hu, β] using hm
      rw [← so3HatMatrix_so3VeeMatrix_of_skew hUC_skew, hw, so3HatMatrix_smul]
    have hU2_eq : U ^ 2 = Matrix.vecMulVec u u - 1 := by
      rw [pow_two]; exact (so3HatMatrix_mul_so3HatMatrix u u).trans (by rw [hu, one_smul])
    let lam := u ⬝ᵥ (C *ᵥ u)
    have hCu : C *ᵥ u = lam • u := by
      have hU2Cu : U ^ 2 *ᵥ (C *ᵥ u) = 0 := by
        rw [pow_two, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUC_eq, Matrix.mul_smul,
          Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]; simp [U, so3HatMatrix_mulVec]
      have hsub := congrArg (· *ᵥ (C *ᵥ u)) (show Matrix.vecMulVec u u - U ^ 2 = 1 by
        rw [hU2_eq]; abel)
      rw [Matrix.sub_mulVec, hU2Cu, sub_zero, Matrix.one_mulVec, Matrix.vecMulVec_mulVec] at hsub
      simpa [lam, dotProduct_comm, smul_eq_mul] using hsub.symm
    have hC_eq : C = lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (lam - β) • U ^ 2 := by
      have h1U2 : (1 + U ^ 2) * C = lam • (1 + U ^ 2) := by
        rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) + U ^ 2 = Matrix.vecMulVec u u by
          rw [hU2_eq]; abel, Matrix.vecMulVec_mul, show u ᵥ* C = lam • u by
          rw [← Matrix.mulVec_transpose, hC_symm, hCu]]
        ext i j; simp [Matrix.vecMulVec_apply]; ring
      rw [show C = (1 + U ^ 2) * C - U ^ 2 * C by
          rw [Matrix.add_mul, Matrix.one_mul, add_sub_cancel_right], h1U2,
        show U ^ 2 * C = β • U ^ 2 by rw [pow_two, Matrix.mul_assoc, hUC_eq, Matrix.mul_smul,
          ← pow_two]]; module
    have hF_form : F.1 = lam • 1 + (lam - β) • U ^ 2 + r • U := by rw [hF_add, hC_eq, hS_rU]
    have hlam2 : lam ^ 2 = 1 := by
      have hFu : F.1 *ᵥ u = lam • u := by
        rw [hF_add, hS_rU, Matrix.add_mulVec, Matrix.smul_mulVec r U u, hCu,
          show U *ᵥ u = 0 by simp [U, so3HatMatrix_mulVec], smul_zero, add_zero]
      have hdot : (F.1 *ᵥ u) ⬝ᵥ (F.1 *ᵥ u) = u ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp F.2.1, Matrix.one_mulVec]
      simpa [hFu, dotProduct_smul, smul_dotProduct, hu, ← sq] using hdot
    have hU2_tr : (U ^ 2).trace = -2 := so3HatMatrix_sq_trace_of_unit hu
    have hβ2 : β ^ 2 = 1 - r ^ 2 := by
      have hU3 : U ^ 3 = -U := by simpa [U, hu] using so3HatMatrix_pow_three u
      have h1 : U * C ^ 2 = β ^ 2 • U := by
        rw [pow_two C, ← Matrix.mul_assoc, hUC_eq, Matrix.smul_mul, hUC_eq, smul_smul, ← pow_two]
      have h2 : U * C ^ 2 = (1 - r ^ 2) • U := by
        rw [hC_sq, hS_rU, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two,
          ← pow_two, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← pow_succ' U 2, hU3]
        module
      simpa [so3VeeMatrix_smul, show so3VeeMatrix U = u from so3VeeMatrix_so3HatMatrix u,
        smul_dotProduct, hu] using congrArg (fun M ↦ so3VeeMatrix M ⬝ᵥ u) (h1.symm.trans h2)
    have hF_tr : F.1.trace = lam + 2 * β := by
      rw [hF_form, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hU2_tr, so3HatMatrix_trace]
      simp [smul_eq_mul]; ring
    have hβ_lt : β < 1 := by nlinarith [sq_pos_of_pos hr_pos]
    have hlam : lam = 1 := (sq_eq_one_iff.mp hlam2).resolve_right fun h ↦ by linarith
    have hβ_nonneg : 0 ≤ β := by linarith
    have hcos_eq : Real.cos (Real.arcsin r) = β := by
      have hsq_cos : Real.cos (Real.arcsin r) ^ 2 = β ^ 2 := by
        rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [norm_nonneg (WithLp.toLp 2 a)]), hβ2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_cos with hpos | _ <;>
        first | exact hpos | linarith [Real.cos_arcsin_nonneg r]
    rw [hF_form, hlam, one_smul, ← hcos_eq, coe_so3ExplicitUpdate,
      show (Real.arcsin r / r) • so3HatMatrix a = Real.arcsin r • U by
        simp only [U, so3HatMatrix_smul, u, smul_smul, div_eq_mul_inv], rodrigues_exp hu _,
      show (r • U : Matrix (Fin 3) (Fin 3) ℝ) = Real.sin (Real.arcsin r) • U by
        rw [Real.sin_arcsin (by linarith [norm_nonneg (WithLp.toLp 2 a)]) ha]]; module

/-- Trace lower bound $1 \le \mathrm{tr}(F)$ (`|\theta| \le \pi/2`) for `so3ExplicitUpdate a`. -/
theorem one_le_trace_so3ExplicitUpdate {a : Fin 3 → ℝ} (ha : ‖WithLp.toLp 2 a‖ ≤ 1) :
    1 ≤ (so3ExplicitUpdate a : Matrix (Fin 3) (Fin 3) ℝ).trace := by
  rw [coe_so3ExplicitUpdate]; by_cases ha0 : a = 0
  · subst ha0; simp [NormedSpace.exp_zero, Matrix.trace_one]
  · have hu : (‖WithLp.toLp 2 a‖⁻¹ • a) ⬝ᵥ (‖WithLp.toLp 2 a‖⁻¹ • a) = 1 := normalize_dot_self ha0
    rw [show (Real.arcsin ‖WithLp.toLp 2 a‖ / ‖WithLp.toLp 2 a‖) • so3HatMatrix a =
        Real.arcsin ‖WithLp.toLp 2 a‖ • so3HatMatrix (‖WithLp.toLp 2 a‖⁻¹ • a) by
      simp only [so3HatMatrix_smul, smul_smul, div_eq_mul_inv], rodrigues_exp hu _]
    simp only [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
      so3HatMatrix_trace, so3HatMatrix_sq_trace_of_unit hu, smul_eq_mul, mul_zero, add_zero,
      Nat.cast_ofNat]; linarith [Real.cos_arcsin_nonneg ‖WithLp.toLp 2 a‖]

/-- **Explicit `arcsin` momentum solver (`\label{eqn:Fk_SO3}`, `CDC21.1.tex` lines 479–484)**:
for $J = I$, $\|a\|_2 \le 1$, `F₀ = so3ExplicitUpdate a` solves $\mu_k = \mu_{0,\mathrm{vec}}$. -/
theorem so3MomentumMinus_explicitUpdate (p C : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    {t₀ t₁ : ℝ} (hΦ : bregmanPhi p 1 ((t₀ + t₁) / 2) ≠ 0) (hh : t₁ - t₀ ≠ 0)
    (R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ₀_vec : Fin 3 → ℝ)
    (hf₀ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1) R₀)
    (hf₁ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun R ↦ f R.1)
      (R₀ * so3ExplicitUpdate (((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
        (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
          so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)))))
    (ha : ‖WithLp.toLp 2 (((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
      (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
        so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)))‖ ≤ 1) :
    let a := ((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
      (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
        so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀))
    so3DualEquiv (discreteMomentumMinus so3I
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ (so3ExplicitUpdate a)) = μ₀_vec := by
  intro a; rw [so3MomentumMinus_bregman Matrix.transpose_one p C f t₀ t₁ hf₀ hf₁,
    so3ExplicitUpdate_solves_momentum ha, smul_smul, show (bregmanPhi p 1 ((t₀ + t₁) / 2) /
      (t₁ - t₀)) * ((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) = 1 from by field_simp [hΦ, hh],
    one_smul, sub_add_cancel]

/-- **Characterization of the explicit `arcsin` momentum solver (`\label{eqn:Fk_SO3}`,
`CDC21.1.tex` lines 479–484)** in the forward hemisphere $1 \le \mathrm{tr}(F_0)$. -/
theorem so3MomentumMinus_eq_iff_explicitUpdate (p C : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    {t₀ t₁ : ℝ} (hΦ : bregmanPhi p 1 ((t₀ + t₁) / 2) ≠ 0) (hh : t₁ - t₀ ≠ 0)
    (R₀ F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ₀_vec : Fin 3 → ℝ)
    (hf : MDifferentiable so3I 𝓘(ℝ, ℝ) (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ f R.1))
    (ha : ‖WithLp.toLp 2 (((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
      (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
        so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)))‖ ≤ 1) :
    let a := ((t₁ - t₀) / bregmanPhi p 1 ((t₀ + t₁) / 2)) •
      (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) •
        so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀))
    (so3DualEquiv (discreteMomentumMinus so3I
        (bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) p C 1 (fun R ↦ f R.1))
        t₀ t₁ R₀ F₀) = μ₀_vec ∧ 1 ≤ F₀.1.trace) ↔
      F₀ = so3ExplicitUpdate a := by
  intro a; have ha' : ‖WithLp.toLp 2 a‖ ≤ 1 := ha; constructor
  · rintro ⟨hμ, htr⟩
    rw [so3MomentumMinus_bregman Matrix.transpose_one p C f t₀ t₁ (hf R₀) (hf (R₀ * F₀)),
      so3Jd_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, ← smul_sub,
      so3VeeMatrix_smul] at hμ
    set g₀ := so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)
    let c := bregmanPhi p 1 ((t₀ + t₁) / 2) / (t₁ - t₀); have hc : c ≠ 0 := div_ne_zero hΦ hh
    have hμ' : c • ((1 / 2 : ℝ) • so3VeeMatrix (F₀.1 - F₀.1ᵀ)) = c • a := by
      rw [eq_sub_of_add_eq hμ, show a = c⁻¹ • (μ₀_vec - (((t₁ - t₀) / 2) *
          bregmanTheta p C 1 t₀) • g₀) from by dsimp only [a, c, g₀]; rw [inv_div],
        smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact skew_part_and_trace_determine_so3 ha' ((smul_right_inj hc).mp hμ') htr
  · rintro rfl; exact ⟨so3MomentumMinus_explicitUpdate p C f hΦ hh R₀ μ₀_vec (hf R₀)
      (hf (R₀ * so3ExplicitUpdate a)) ha', one_le_trace_so3ExplicitUpdate ha'⟩
end ExplicitMomentumSolver

/-! ### 4. Erratum Counterexample for Printed `\label{eqn:mukp_SO3}` -/

section ErratumCounterexample
private lemma contMDiff_wahbaObj (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ContMDiff so3I 𝓘(ℝ, ℝ) ∞
      (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ wahbaObj A R.1) := by
  let e (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := Matrix.linftyOpTopologicalSpace_eq (Fin 3) (Fin 3) ℝ ▸
        (continuous_apply j).comp (continuous_apply i) }
  exact (show ContDiff ℝ ∞ (wahbaObj A) from by
    rw [show wahbaObj A = fun X ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, (A i j - e i j X) ^ 2 from
      funext fun X ↦ wahbaObj_eq_sum_sq A X]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.sub (e i j).contDiff).pow 2)).contMDiff.comp
    (Matrix.contMDiff_subtypeVal_specialUnitaryGroup (Fin 3) ℝ)

/-- **Erratum counterexample for printed `\label{eqn:mukp_SO3}` (`CDC21.1.tex` line 458)**:
with $J = I \succ 0$, $p = 2$, $C = 1$, $t_0 = 1 < t_1 = 2$, $R_0 = I$,
$F_0 = \exp(\frac{\pi}{2}\hat e_1)$, and $f(R) = \mathrm{wahbaObj}(e_1 e_2^T, R)$,
`discreteMomentumPlus` strictly differs from both the printed formula and its parenthesized
$\theta_0$-only variant. -/
theorem eqn_mukp_SO3_counterexample :
    let J : Matrix (Fin 3) (Fin 3) ℝ := 1; let p : ℝ := 2; let C : ℝ := 1
    let t₀ : ℝ := 1; let t₁ : ℝ := 2; let R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
    let F₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := so3ExplicitUpdate ![1, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := wahbaObj A
    let L_d := bregmanDiscreteLagrangian (so3DiscreteKinEnergy J) p C 1 (fun R ↦ f R.1)
    let μ₀_vec := so3DualEquiv (discreteMomentumMinus so3I L_d t₀ t₁ R₀ F₀)
    let μ₁_vec := so3DualEquiv (discreteMomentumPlus so3I L_d t₀ t₁ R₀ F₀)
    let grad₀ := so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) R₀)
    let grad₁ := so3DualEquiv (leftTrivializedGrad so3I (fun R ↦ f R.1) (R₀ * F₀))
    J.PosDef ∧ 0 < t₀ ∧ t₀ < t₁ ∧ 0 < p ∧ 0 < C ∧
      ContMDiff so3I 𝓘(ℝ, ℝ) ∞ (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ f R.1) ∧
      μ₁_vec ≠ F₀.1ᵀ *ᵥ μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) • grad₀ -
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) • grad₁ ∧
      μ₁_vec ≠ F₀.1ᵀ *ᵥ (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) • grad₀) -
        (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) • grad₁ := by
  intro J p C t₀ t₁ R₀ F₀ A f L_d μ₀_vec μ₁_vec grad₀ grad₁
  have hF₀ : F₀.1 = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
    let u : Fin 3 → ℝ := ![1, 0, 0]
    have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]
    have hnorm : ‖WithLp.toLp 2 u‖ = 1 := by simp [u, PiLp.norm_eq_of_L2, Fin.sum_univ_three]
    rw [show F₀.1 = (so3ExplicitUpdate u).1 from rfl, coe_so3ExplicitUpdate, hnorm,
      Real.arcsin_one, div_one, rodrigues_exp hu (Real.pi / 2), Real.sin_pi_div_two,
      Real.cos_pi_div_two, sub_zero, one_smul, one_smul, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, so3HatMatrix_apply]
  have hf_smooth := contMDiff_wahbaObj A
  have hgrad₀ : grad₀ = ![0, 0, 1] := by
    dsimp only [grad₀, f]
    rw [leftTrivializedGrad_def, so3DualEquiv_leftTrivializedDiff_wahbaObj]
    ext i; fin_cases i <;> simp [R₀, so3VeeMatrix_def] <;> simp [A]
  have hgrad₁ : grad₁ = ![0, 0, 1] := by
    dsimp only [grad₁, f]
    rw [leftTrivializedGrad_def, so3DualEquiv_leftTrivializedDiff_wahbaObj,
      show (R₀ * F₀).1 = F₀.1 from by simp [R₀]]
    ext i; fin_cases i <;> simp [so3VeeMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp [A, hF₀]
  have htrue : μ₁_vec = F₀.1ᵀ *ᵥ (μ₀_vec - (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀) • grad₀) -
      (((t₁ - t₀) / 2) * bregmanTheta p C 1 t₁) • grad₁ :=
    so3MomentumPlus_bregman_true J p C f t₀ t₁ ((hf_smooth.mdifferentiable (by simp)) R₀)
      ((hf_smooth.mdifferentiable (by simp)) (R₀ * F₀))
  have hθ₀ : ((t₁ - t₀) / 2) * bregmanTheta p C 1 t₀ = 1 := by simp [t₀, t₁, p, C]; norm_num
  have hθ₁ : ((t₁ - t₀) / 2) * bregmanTheta p C 1 t₁ = 8 := by simp [t₀, t₁, p, C]; norm_num
  have hFgrad : F₀.1ᵀ *ᵥ ![0, 0, 1] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> simp [hF₀]
  refine ⟨Matrix.PosDef.one, by norm_num, by norm_num, by norm_num, by norm_num, hf_smooth, ?_, ?_⟩
  all_goals
    intro heq; have h2 := congrFun (htrue.symm.trans heq) 2
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hθ₀, hθ₁, hgrad₀, hgrad₁, hFgrad] at h2; simp at h2
    first | done | linarith
end ErratumCounterexample
end Papers.arxiv_2103_14166
