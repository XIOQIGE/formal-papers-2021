module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Papers.arxiv_2112_13887.Defs
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Double Lie Algebroid, Differential of `H(X, X')`, and Characteristic Distribution

Formalizes Section 5 of Marcelo Epstein, *Double groupoids in the theory of material uniformity*
(`arXiv:2112.13887v1`), under standard Lean axioms (`main.tex`, lines 707–895):
`pairLieAlgebroid` (`ex:algebroid`),
`mem_ker_mfderiv_fst_pair_unit_iff`, `pairTargetKerEquiv`, `frameEndo`, `materialMap` (`eq100`),
`christoffelOp` (`eq102`), `hasFDerivAt_materialMap`,
`fderiv_materialMap_eq_inv_add_pos` (`eq101`), `fderiv_materialMap_apply` (`eq103`),
`fderiv_materialMap_diag` (`eq103a`), basis coordinate identities (`coord_eq100`, `coord_eq101`,
`coord_eq103`, `coord_eq103a`), and the infinitesimal commutation condition (`eq104`–`eq107`) with
all three corollaries (`infinitesimal_comm_of_nonUniformity_eq_zero`,
`infinitesimal_comm_trivial_ker`, `infinitesimal_comm_core_trivial_ker`,
`infinitesimal_comm_mem_nullSpace`, `singular_distribution_finrank_varies`).
-/

public section

open Bundle Manifold Module
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13887

noncomputable section

section PairLieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Example 5.1 (`ex:algebroid`, `main.tex:752–753`): the pair Lie algebroid of `M`. -/
def pairLieAlgebroid [IsManifold I ∞ M] [FiniteDimensional ℝ E] :
    TauCeti.LieAlgebroid I E (TangentSpace I : M → Type _) :=
  TauCeti.LieAlgebroid.tangent I M

theorem pairLieAlgebroid_def [IsManifold I ∞ M] [FiniteDimensional ℝ E] :
    pairLieAlgebroid I M = TauCeti.LieAlgebroid.tangent I M := by rfl

@[simp] theorem pairLieAlgebroid_anchor_apply [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (x : M) (v : TangentSpace I x) : (pairLieAlgebroid I M).anchor x v = v :=
  TauCeti.LieAlgebroid.tangent_anchor_apply x v

@[simp] theorem pairLieAlgebroid_bracket_apply [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (pairLieAlgebroid I M).bracket X Y x = VectorField.mlieBracket I X Y x :=
  TauCeti.LieAlgebroid.tangent_bracket_apply X Y x

variable {M}

/-- Tangent vectors to the `Prod.fst`-target fiber at `(x, x)` have vanishing first component. -/
theorem mem_ker_mfderiv_fst_pair_unit_iff (x : M) (v : TangentSpace (I.prod I) (x, x)) :
    v ∈ LinearMap.ker (mfderiv (I.prod I) I Prod.fst (x, x)).toLinearMap ↔ v.1 = 0 := by
  simp only [LinearMap.mem_ker, mfderiv_fst]; rfl

/-- Canonical equivalence `ker d(Prod.fst)_{(x, x)} ≃L[ℝ] TangentSpace I x` (`main.tex:712`). -/
def pairTargetKerEquiv (x : M) :
    LinearMap.ker (mfderiv (I.prod I) I Prod.fst (x, x)).toLinearMap ≃L[ℝ] TangentSpace I x where
  toFun v := v.1.2
  invFun w := ⟨((0 : TangentSpace I x), w), (mem_ker_mfderiv_fst_pair_unit_iff I x _).2 rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <|
    Prod.ext ((mem_ker_mfderiv_fst_pair_unit_iff I x v.1).1 v.2).symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _

@[simp] theorem pairTargetKerEquiv_apply (x : M)
    (v : LinearMap.ker (mfderiv (I.prod I) I Prod.fst (x, x)).toLinearMap) :
    pairTargetKerEquiv I x v = v.1.2 := by rfl

@[simp] theorem pairTargetKerEquiv_symm_apply (x : M) (w : TangentSpace I x) :
    ((pairTargetKerEquiv I x).symm w : TangentSpace (I.prod I) (x, x)) =
      ((0 : TangentSpace I x), w) := by rfl

theorem pairTargetKerEquiv_symm_eq_mfderiv_prod_right (x : M) (w : TangentSpace I x) :
    ((pairTargetKerEquiv I x).symm w : TangentSpace (I.prod I) (x, x)) =
      mfderiv I (I.prod I) (fun y : M ↦ (x, y)) x w := by
  rw [mfderiv_prod_right]; rfl

/-- Under `pairTargetKerEquiv`, `d(Prod.snd)_{(x, x)}` is the identity anchor (`main.tex:712`). -/
theorem mfderiv_snd_pairTargetKerEquiv_eq_anchor [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (x : M) (v : LinearMap.ker (mfderiv (I.prod I) I Prod.fst (x, x)).toLinearMap) :
    mfderiv (I.prod I) I Prod.snd (x, x) v.1 =
      (pairLieAlgebroid I M).anchor x (pairTargetKerEquiv I x v) := by
  rw [mfderiv_snd, pairLieAlgebroid_anchor_apply, pairTargetKerEquiv_apply]; rfl

theorem mfderiv_snd_pairTargetKerEquiv_symm (x : M) (w : TangentSpace I x) :
    mfderiv (I.prod I) I Prod.snd (x, x) ((pairTargetKerEquiv I x).symm w).1 = w := by
  rw [mfderiv_snd]; rfl

end PairLieAlgebroid

section MaterialMapDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- View a frame `P(x) : E ≃L[ℝ] T_x E` on the model space `E` as `E ≃L[ℝ] E`. -/
def frameEndo (P : FrameField 𝓘(ℝ, E) E) (x : E) : E ≃L[ℝ] E :=
  (P x).trans (NormedSpace.fromTangentSpace x)

theorem frameEndo_def (P : FrameField 𝓘(ℝ, E) E) (x : E) :
    frameEndo P x = (P x).trans (NormedSpace.fromTangentSpace x) := by rfl

@[simp] theorem frameEndo_apply (P : FrameField 𝓘(ℝ, E) E) (x v : E) :
    frameEndo P x v = NormedSpace.fromTangentSpace x (P x v) := by rfl

@[simp] theorem frameEndo_symm_apply (P : FrameField 𝓘(ℝ, E) E) (x v : E) :
    (frameEndo P x).symm v = (P x).symm ((NormedSpace.fromTangentSpace x).symm v) := by rfl

/-- Equation (`eq100`, `main.tex:831`): material isomorphism
`H(x, x') = P(x') ∘ P(x)⁻¹` on `E`. -/
def materialMap (P : FrameField 𝓘(ℝ, E) E) (x x' : E) : E ≃L[ℝ] E :=
  (frameEndo P x).symm.trans (frameEndo P x')

theorem materialMap_def (P : FrameField 𝓘(ℝ, E) E) (x x' : E) :
    materialMap P x x' = (frameEndo P x).symm.trans (frameEndo P x') := by rfl

@[simp] theorem materialMap_apply (P : FrameField 𝓘(ℝ, E) E) (x x' v : E) :
    materialMap P x x' v = frameEndo P x' ((frameEndo P x).symm v) := by rfl

@[simp] theorem materialMap_self (P : FrameField 𝓘(ℝ, E) E) (x : E) :
    materialMap P x x = ContinuousLinearEquiv.refl ℝ E := by ext v; simp

theorem materialMap_eq_materialIso (P : FrameField 𝓘(ℝ, E) E) (x x' : E) :
    materialMap P x x' = (NormedSpace.fromTangentSpace x).symm.trans
      ((P.materialIso x x').trans (NormedSpace.fromTangentSpace x')) := by
  ext v; simp [FrameField.materialIso_apply]

/-- Smoothness of `x ↦ (frameEndo P x : E →L[ℝ] E)` on `E`. -/
theorem contDiff_frameEndo (P : FrameField 𝓘(ℝ, E) E) :
    ContDiff ℝ ∞ (fun x ↦ (frameEndo P x : E →L[ℝ] E)) := by
  rw [contDiff_iff_contDiffAt]; intro x; rw [← contMDiffAt_iff_contDiffAt]
  refine ((contMDiffAt_hom_bundle _).mp (P.contMDiff_toFun x)).2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, frameEndo_apply, Bundle.Trivial.fiberBundle_trivializationAt']
  rw [Bundle.Trivialization.symmL_apply (R := ℝ) _ (Set.mem_univ y),
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (Set.mem_univ y)]
  simp only [Bundle.Trivial.trivialization_symm_apply, trivializationAt_model_space_apply]; rfl

theorem differentiableAt_frameEndo (P : FrameField 𝓘(ℝ, E) E) (x : E) :
    DifferentiableAt ℝ (fun y ↦ (frameEndo P y : E →L[ℝ] E)) x :=
  (contDiff_frameEndo P).contDiffAt.differentiableAt (by simp)

private lemma fderiv_clm_eval_const {A : E → E →L[ℝ] E} {x : E} (hA : DifferentiableAt ℝ A x)
    (w dx : E) : fderiv ℝ (fun y ↦ A y w) x dx = fderiv ℝ A x dx w := by
  have := congrArg (fun L : E →L[ℝ] E ↦ L dx) (fderiv_clm_apply hA (differentiableAt_const w))
  simpa [(hasFDerivAt_const w x).fderiv, ContinuousLinearMap.comp_zero, zero_add] using this

private lemma fderiv_coord_comp {f : E → E} (c : E →L[ℝ] ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x) (dx : E) :
    c (fderiv ℝ f x dx) = fderiv ℝ (fun y ↦ c (f y)) x dx :=
  (congrArg (fun L : E →L[ℝ] ℝ ↦ L dx) (c.hasFDerivAt.comp x hf.hasFDerivAt).fderiv).symm

section Complete

variable [CompleteSpace E]

/-- Smoothness of `x ↦ ((frameEndo P x).symm : E →L[ℝ] E)` on a Banach model space `E`. -/
theorem contDiff_frameEndo_symm (P : FrameField 𝓘(ℝ, E) E) :
    ContDiff ℝ ∞ (fun x ↦ ((frameEndo P x).symm : E →L[ℝ] E)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have hinv : (fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) =
      fun y ↦ ContinuousLinearMap.inverse (frameEndo P y : E →L[ℝ] E) := by
    ext y v; simp [ContinuousLinearMap.inverse_equiv]
  exact hinv ▸
    (contDiff_frameEndo P).contDiffAt.clm_inverse ContinuousLinearMap.isInvertible_equiv

theorem differentiableAt_frameEndo_symm (P : FrameField 𝓘(ℝ, E) E) (x : E) :
    DifferentiableAt ℝ (fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) x :=
  (contDiff_frameEndo_symm P).contDiffAt.differentiableAt (by simp)

/-- Christoffel operator `Γ^P_x(u, dx) = (∇^P_{dx} u)(x)` of a frame field `P` on `E`. -/
def christoffelOp (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) : E :=
  NormedSpace.fromTangentSpace x
    (P.covariantDerivative (fun y ↦ (NormedSpace.fromTangentSpace y).symm u) x
      ((NormedSpace.fromTangentSpace x).symm dx))

theorem christoffelOp_def (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) :
    christoffelOp P x u dx = NormedSpace.fromTangentSpace x
      (P.covariantDerivative (fun y ↦ (NormedSpace.fromTangentSpace y).symm u) x
        ((NormedSpace.fromTangentSpace x).symm dx)) := by rfl

/-- First Christoffel formula: `Γ^P_x(u, dx) = P(x) (∂_{dx} (y ↦ P(y)⁻¹ u)(x))`. -/
theorem christoffelOp_eq_inv_fderiv (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) :
    christoffelOp P x u dx = frameEndo P x (fderiv ℝ (fun y ↦ (frameEndo P y).symm u) x dx) := by
  simp only [christoffelOp, FrameField.covariantDerivative_apply, frameEndo_apply]
  congr 1; rw [TauCeti.mvfderiv_eq_fderiv_apply]; rfl

private lemma fderiv_frameEndo_symm_eval (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) :
    fderiv ℝ (fun y ↦ (frameEndo P y).symm u) x dx =
      fderiv ℝ (fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) x dx u :=
  fderiv_clm_eval_const (differentiableAt_frameEndo_symm P x) u dx

/-- Equation (`eq102`, `main.tex:839`): `Γ^P_x(u, dx) = - ∂_{dx} (y ↦ P(y) (P(x)⁻¹ u))(x)`. -/
theorem christoffelOp_eq_neg_fderiv (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) :
    christoffelOp P x u dx = -fderiv ℝ (fun y ↦ frameEndo P y ((frameEndo P x).symm u)) x dx := by
  let A : E → E →L[ℝ] E := fun y ↦ (frameEndo P y : E →L[ℝ] E)
  let B : E → E →L[ℝ] E := fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)
  have hA := differentiableAt_frameEndo P x
  have hB := differentiableAt_frameEndo_symm P x
  have hzero : fderiv ℝ (fun y ↦ A y (B y u)) x = 0 := by
    rw [show (fun y ↦ A y (B y u)) = fun _ ↦ u from funext fun y ↦ by simp [A, B]]
    exact (hasFDerivAt_const u x).fderiv
  rw [fderiv_clm_apply hA (hB.clm_apply (differentiableAt_const u))] at hzero
  have h0dx := congrArg (fun L : E →L[ℝ] E ↦ L dx) hzero
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at h0dx
  rw [christoffelOp_eq_inv_fderiv, show (fun y ↦ frameEndo P y ((frameEndo P x).symm u)) =
    fun y ↦ A y (B x u) from rfl, fderiv_clm_eval_const hA]
  exact eq_neg_of_add_eq_zero_left h0dx

@[simp] theorem christoffelOp_add_right (P : FrameField 𝓘(ℝ, E) E) (x u dx₁ dx₂ : E) :
    christoffelOp P x u (dx₁ + dx₂) =
      christoffelOp P x u dx₁ + christoffelOp P x u dx₂ := by simp only [christoffelOp, map_add]

@[simp] theorem christoffelOp_sub_right (P : FrameField 𝓘(ℝ, E) E) (x u dx₁ dx₂ : E) :
    christoffelOp P x u (dx₁ - dx₂) =
      christoffelOp P x u dx₁ - christoffelOp P x u dx₂ := by simp only [christoffelOp, map_sub]

@[simp] theorem christoffelOp_neg_right (P : FrameField 𝓘(ℝ, E) E) (x u dx : E) :
    christoffelOp P x u (-dx) = -christoffelOp P x u dx := by simp only [christoffelOp, map_neg]

@[simp] theorem christoffelOp_smul_right (P : FrameField 𝓘(ℝ, E) E) (x u : E) (c : ℝ) (dx : E) :
    christoffelOp P x u (c • dx) = c • christoffelOp P x u dx := by
  simp only [christoffelOp, map_smul]

@[simp] theorem christoffelOp_zero_right (P : FrameField 𝓘(ℝ, E) E) (x u : E) :
    christoffelOp P x u 0 = 0 := by simp only [christoffelOp, map_zero]

theorem christoffelOp_sum_right {κ : Type*} (s : Finset κ) (P : FrameField 𝓘(ℝ, E) E)
    (x u : E) (f : κ → E) :
    christoffelOp P x u (∑ k ∈ s, f k) = ∑ k ∈ s, christoffelOp P x u (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ h ih => simp [h, ih]

@[simp] theorem christoffelOp_add_left (P : FrameField 𝓘(ℝ, E) E) (x u₁ u₂ dx : E) :
    christoffelOp P x (u₁ + u₂) dx = christoffelOp P x u₁ dx + christoffelOp P x u₂ dx := by
  simp only [christoffelOp_eq_inv_fderiv, fderiv_frameEndo_symm_eval]; rw [map_add, map_add]

@[simp] theorem christoffelOp_smul_left (P : FrameField 𝓘(ℝ, E) E) (x : E) (c : ℝ) (u dx : E) :
    christoffelOp P x (c • u) dx = c • christoffelOp P x u dx := by
  simp only [christoffelOp_eq_inv_fderiv, fderiv_frameEndo_symm_eval]; rw [map_smul, map_smul]

@[simp] theorem christoffelOp_zero_left (P : FrameField 𝓘(ℝ, E) E) (x dx : E) :
    christoffelOp P x 0 dx = 0 := by simpa using christoffelOp_smul_left P x 0 0 dx

theorem christoffelOp_sum_left {κ : Type*} (s : Finset κ) (P : FrameField 𝓘(ℝ, E) E)
    (x : E) (f : κ → E) (dx : E) :
    christoffelOp P x (∑ k ∈ s, f k) dx = ∑ k ∈ s, christoffelOp P x (f k) dx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ h ih => simp [h, ih]

/-- Fréchet derivative of `(x, x') ↦ H(x, x') = P(x') ∘ P(x)⁻¹` via `HasFDerivAt.clm_comp`. -/
theorem hasFDerivAt_materialMap (P : FrameField 𝓘(ℝ, E) E) (x x' : E) :
    HasFDerivAt (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E))
      ((ContinuousLinearMap.compL ℝ E E E (frameEndo P x' : E →L[ℝ] E)).comp
          ((fderiv ℝ (fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) x).comp
            (ContinuousLinearMap.fst ℝ E E)) +
        ((ContinuousLinearMap.compL ℝ E E E).flip ((frameEndo P x).symm : E →L[ℝ] E)).comp
          ((fderiv ℝ (fun y ↦ (frameEndo P y : E →L[ℝ] E)) x').comp
            (ContinuousLinearMap.snd ℝ E E))) (x, x') := by
  have hA : HasFDerivAt ((fun y ↦ (frameEndo P y : E →L[ℝ] E)) ∘ Prod.snd)
      ((fderiv ℝ (fun y ↦ (frameEndo P y : E →L[ℝ] E)) x').comp
        (ContinuousLinearMap.snd ℝ E E)) (x, x') :=
    (differentiableAt_frameEndo P x').hasFDerivAt.comp (x, x') hasFDerivAt_snd
  have hB : HasFDerivAt ((fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) ∘ Prod.fst)
      ((fderiv ℝ (fun y ↦ ((frameEndo P y).symm : E →L[ℝ] E)) x).comp
        (ContinuousLinearMap.fst ℝ E E)) (x, x') :=
    (differentiableAt_frameEndo_symm P x).hasFDerivAt.comp (x, x') hasFDerivAt_fst
  exact (hA.clm_comp hB).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by ext u; rfl)

/-- Equation (`eq101`, `main.tex:835`) in operator form:
`dH(x, x')(dx, dx') u = P(x') (∂_{dx} (y ↦ P(y)⁻¹ u)(x)) + ∂_{dx'} (y ↦ P(y) (P(x)⁻¹ u))(x')`. -/
theorem fderiv_materialMap_eq_inv_add_pos (P : FrameField 𝓘(ℝ, E) E) (x x' dx dx' u : E) :
    fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E)) (x, x') (dx, dx') u =
      frameEndo P x' (fderiv ℝ (fun y ↦ (frameEndo P y).symm u) x dx) +
        fderiv ℝ (fun y ↦ frameEndo P y ((frameEndo P x).symm u)) x' dx' := by
  rw [(hasFDerivAt_materialMap P x x').fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe]
  rw [← fderiv_frameEndo_symm_eval, show (fun y ↦ frameEndo P y ((frameEndo P x).symm u)) =
    fun y ↦ (frameEndo P y : E →L[ℝ] E) ((frameEndo P x).symm u) from rfl,
    fderiv_clm_eval_const (differentiableAt_frameEndo P x')]

/-- Equation (`eq103`, `main.tex:843`) in operator form:
`dH(x, x')(dx, dx') u = H(x, x') (Γ^P_x(u, dx)) - Γ^P_{x'}(H(x, x') u, dx')`. -/
theorem fderiv_materialMap_apply (P : FrameField 𝓘(ℝ, E) E) (x x' dx dx' u : E) :
    fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E)) (x, x') (dx, dx') u =
      materialMap P x x' (christoffelOp P x u dx) -
        christoffelOp P x' (materialMap P x x' u) dx' := by
  rw [fderiv_materialMap_eq_inv_add_pos, christoffelOp_eq_inv_fderiv, christoffelOp_eq_neg_fderiv]
  simp [materialMap_apply, sub_eq_add_neg]

/-- Equation (`eq103a`, `main.tex:847`): `dH(x, x)(dx, dx') u = Γ^P_x(u, dx - dx')`. -/
theorem fderiv_materialMap_diag (P : FrameField 𝓘(ℝ, E) E) (x dx dx' u : E) :
    fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E)) (x, x) (dx, dx') u =
      christoffelOp P x u (dx - dx') := by
  rw [fderiv_materialMap_apply]
  simp only [materialMap_self, ContinuousLinearEquiv.refl_apply, christoffelOp_sub_right]

end Complete

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- Coordinate identity (`eq100`, `main.tex:831`):
`H^I_J = ∑ α, P^I_α(X') P^{-α}_J(X)`. -/
theorem coord_eq100 (P : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) (x x' : E) (i j : ι) :
    b.coord i (materialMap P x x' (b j)) =
      ∑ α, b.coord i (frameEndo P x' (b α)) * b.coord α ((frameEndo P x).symm (b j)) := by
  rw [materialMap_apply]
  conv_lhs => rw [← b.sum_repr ((frameEndo P x).symm (b j))]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]

private lemma coord_fderiv_sum (b : Basis ι ℝ E) {g : E → E} {x : E}
    (hg : DifferentiableAt ℝ g x) (α : ι) (dx : E) :
    b.coord α (fderiv ℝ g x dx) =
      ∑ k, fderiv ℝ (fun y ↦ b.coord α (g y)) x (b k) * b.coord k dx := by
  have := Module.Finite.of_basis b
  change (LinearMap.toContinuousLinearMap (b.coord α)) (fderiv ℝ g x dx) = _
  rw [fderiv_coord_comp (LinearMap.toContinuousLinearMap (b.coord α)) hg dx]
  change fderiv ℝ (fun y ↦ b.coord α (g y)) x dx = _
  conv_lhs => rw [← b.sum_repr dx]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]

variable [CompleteSpace E]

/-- Coordinate identity (`eq101`, `main.tex:835`):
`dH^I_J = ∑ α, ∑ K, P^I_α(X') P^{-α}_{J,K}(X) dX^K +`
`∑ α, ∑ K, P^I_{α,K}(X') P^{-α}_J(X) dX'^K`. -/
theorem coord_eq101 (P : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E)
    (x x' dx dx' : E) (i j : ι) :
    b.coord i (fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E))
      (x, x') (dx, dx') (b j)) =
      ∑ α, ∑ k, b.coord i (frameEndo P x' (b α)) *
        fderiv ℝ (fun y ↦ b.coord α ((frameEndo P y).symm (b j))) x (b k) * b.coord k dx +
      ∑ α, ∑ k, fderiv ℝ (fun y ↦ b.coord i (frameEndo P y (b α))) x' (b k) *
        b.coord α ((frameEndo P x).symm (b j)) * b.coord k dx' := by
  rw [fderiv_materialMap_eq_inv_add_pos, map_add]
  have hB := differentiableAt_frameEndo_symm P x
  have hA := differentiableAt_frameEndo P x'
  have h1 : b.coord i (frameEndo P x' (fderiv ℝ (fun y ↦ (frameEndo P y).symm (b j)) x dx)) =
      ∑ α, ∑ k, b.coord i (frameEndo P x' (b α)) *
        fderiv ℝ (fun y ↦ b.coord α ((frameEndo P y).symm (b j))) x (b k) * b.coord k dx := by
    have hdiff1 : DifferentiableAt ℝ (fun y ↦ (frameEndo P y).symm (b j)) x :=
      hB.clm_apply (differentiableAt_const (b j))
    conv_lhs => rw [← b.sum_repr (fderiv ℝ (fun y ↦ (frameEndo P y).symm (b j)) x dx)]
    simp only [map_sum, map_smul, smul_eq_mul, ← Basis.coord_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [coord_fderiv_sum b hdiff1 α dx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : b.coord i (fderiv ℝ (fun y ↦ frameEndo P y ((frameEndo P x).symm (b j))) x' dx') =
      ∑ α, ∑ k, fderiv ℝ (fun y ↦ b.coord i (frameEndo P y (b α))) x' (b k) *
        b.coord α ((frameEndo P x).symm (b j)) * b.coord k dx' := by
    have hdiff2 (α : ι) : DifferentiableAt ℝ (fun y ↦ frameEndo P y (b α)) x' :=
      hA.clm_apply (differentiableAt_const (b α))
    rw [show (fun y ↦ frameEndo P y ((frameEndo P x).symm (b j))) =
      fun y ↦ (frameEndo P y : E →L[ℝ] E) ((frameEndo P x).symm (b j)) from rfl,
      fderiv_clm_eval_const hA]
    conv_lhs => rw [← b.sum_repr ((frameEndo P x).symm (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, ← Basis.coord_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← fderiv_clm_eval_const hA (b α) dx',
      show (fun y ↦ (frameEndo P y : E →L[ℝ] E) (b α)) = fun y ↦ frameEndo P y (b α) from rfl,
      coord_fderiv_sum b (hdiff2 α) i dx', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Coordinate identity (`eq103`, `main.tex:843`):
`dH^I_J = ∑ M, ∑ K, H^I_M Γ^M_{JK}(X) dX^K - ∑ M, ∑ K, H^M_J Γ^I_{MK}(X') dX'^K`. -/
theorem coord_eq103 (P : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E)
    (x x' dx dx' : E) (i j : ι) :
    b.coord i (fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E))
      (x, x') (dx, dx') (b j)) =
      ∑ m, ∑ k, b.coord i (materialMap P x x' (b m)) *
        b.coord m (christoffelOp P x (b j) (b k)) * b.coord k dx -
      ∑ m, ∑ k, b.coord m (materialMap P x x' (b j)) *
        b.coord i (christoffelOp P x' (b m) (b k)) * b.coord k dx' := by
  rw [fderiv_materialMap_apply, map_sub]
  have h1 : b.coord i (materialMap P x x' (christoffelOp P x (b j) dx)) =
      ∑ m, ∑ k, b.coord i (materialMap P x x' (b m)) *
        b.coord m (christoffelOp P x (b j) (b k)) * b.coord k dx := by
    conv_lhs => rw [← b.sum_repr (christoffelOp P x (b j) dx)]
    simp only [map_sum, map_smul, smul_eq_mul, ← Basis.coord_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← b.sum_repr dx]
    simp only [christoffelOp_sum_right, christoffelOp_smul_right, map_sum, map_smul, smul_eq_mul,
      Basis.coord_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : b.coord i (christoffelOp P x' (materialMap P x x' (b j)) dx') =
      ∑ m, ∑ k, b.coord m (materialMap P x x' (b j)) *
        b.coord i (christoffelOp P x' (b m) (b k)) * b.coord k dx' := by
    conv_lhs => rw [← b.sum_repr (materialMap P x x' (b j))]
    simp only [christoffelOp_sum_left, christoffelOp_smul_left, map_sum, map_smul, smul_eq_mul,
      ← Basis.coord_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← b.sum_repr dx']
    simp only [christoffelOp_sum_right, christoffelOp_smul_right, map_sum, map_smul, smul_eq_mul,
      Basis.coord_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Coordinate identity (`eq103a`, `main.tex:847`):
`dH^I_J = ∑ K, Γ^I_{JK}(X) (dX^K - dX'^K)`. -/
theorem coord_eq103a (P : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E)
    (x dx dx' : E) (i j : ι) :
    b.coord i (fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E))
      (x, x) (dx, dx') (b j)) =
      ∑ k, b.coord i (christoffelOp P x (b j) (b k)) * (b.coord k dx - b.coord k dx') := by
  rw [fderiv_materialMap_diag]
  conv_lhs => rw [← b.sum_repr (dx - dx')]
  simp only [christoffelOp_sum_right, christoffelOp_smul_right, map_sum, map_smul, smul_eq_mul,
    Basis.coord_apply, map_sub, Finsupp.coe_sub, Pi.sub_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Coordinates

end MaterialMapDifferential

section InfinitesimalCommutation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinitesimal variation `dH(w, w)(dx, dx') : E →L[ℝ] E` at the unit `(w, w)`
(`main.tex:845–889`). -/
def dArrow (P : FrameField 𝓘(ℝ, E) E) (w dx dx' : E) : E →L[ℝ] E :=
  fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E)) (w, w) (dx, dx')

theorem dArrow_def (P : FrameField 𝓘(ℝ, E) E) (w dx dx' : E) :
    dArrow P w dx dx' =
      fderiv ℝ (fun p : E × E ↦ (materialMap P p.1 p.2 : E →L[ℝ] E)) (w, w) (dx, dx') := by rfl

@[simp] theorem dArrow_apply [CompleteSpace E] (P : FrameField 𝓘(ℝ, E) E) (w dx dx' u : E) :
    dArrow P w dx dx' u = christoffelOp P w u (dx - dx') :=
  fderiv_materialMap_diag P w dx dx' u

/-- Pointwise non-uniformity operator `B_w(u, v) = Γ¹_w(u, v) - Γ²_w(u, v)` (`eq1`, `eq107`). -/
def infinitesimalNonUniformity [CompleteSpace E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w u v : E) : E :=
  christoffelOp P₁ w u v - christoffelOp P₂ w u v

theorem infinitesimalNonUniformity_def [CompleteSpace E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w u v : E) :
    infinitesimalNonUniformity P₁ P₂ w u v =
      christoffelOp P₁ w u v - christoffelOp P₂ w u v := by rfl

/-- `infinitesimalNonUniformity` agrees with `CovariantDerivative.difference`. -/
theorem infinitesimalNonUniformity_eq_difference [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w u v : E) :
    infinitesimalNonUniformity P₁ P₂ w u v =
      NormedSpace.fromTangentSpace w
        (CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
          ((NormedSpace.fromTangentSpace w).symm u)
          ((NormedSpace.fromTangentSpace w).symm v)) := by
  let σ : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm u
  have hσ : MDiffAt (T% σ) w :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const u)
  have hdiff := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) w →L[ℝ] TangentSpace 𝓘(ℝ, E) w ↦
      L ((NormedSpace.fromTangentSpace w).symm v))
    (CovariantDerivative.difference_apply P₁.covariantDerivative P₂.covariantDerivative hσ)
  rw [sub_apply] at hdiff
  have hdiff' := congrArg (NormedSpace.fromTangentSpace w) hdiff
  rw [map_sub] at hdiff'
  exact hdiff'.symm

/-- Equation (`eq106`, `main.tex:885`): Christoffel expansion of
`dŝ + dt = ds + dt̂` (`eq104`). -/
theorem infinitesimal_comm_eq_christoffelOp [CompleteSpace E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ ↔
      ∀ u : E,
        christoffelOp P₂ w u (-dX) + christoffelOp P₁ w u (dX - dZ) =
          christoffelOp P₁ w u (-dY) + christoffelOp P₂ w u (dY - dZ) := by
  simp only [ContinuousLinearMap.ext_iff, add_apply, dArrow_apply, zero_sub]

theorem dArrow_comm_sub_eq [CompleteSpace E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w dX dY dZ u : E) :
    (dArrow P₂ w 0 dX + dArrow P₁ w dX dZ) u - (dArrow P₁ w 0 dY + dArrow P₂ w dY dZ) u =
      infinitesimalNonUniformity P₁ P₂ w u (dX + dY - dZ) := by
  simp only [add_apply, dArrow_apply, zero_sub, christoffelOp_neg_right, christoffelOp_sub_right,
    christoffelOp_add_right, infinitesimalNonUniformity_def]
  abel

theorem infinitesimal_comm_iff_nonUniformity [CompleteSpace E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ ↔
      ∀ u : E, infinitesimalNonUniformity P₁ P₂ w u (dX + dY - dZ) = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  exact forall_congr' fun u ↦ by rw [← sub_eq_zero, dArrow_comm_sub_eq]

/-- Main Equivalence (`eq104`–`eq107`, `main.tex:876–889`): infinitesimal squares at `w` commute
iff `CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative` annihilates
`dX + dY - dZ`. -/
theorem infinitesimal_comm_iff [FiniteDimensional ℝ E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ ↔
      ∀ u : E,
        CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
          ((NormedSpace.fromTangentSpace w).symm u)
          ((NormedSpace.fromTangentSpace w).symm (dX + dY - dZ)) = 0 := by
  rw [infinitesimal_comm_iff_nonUniformity]
  refine forall_congr' fun u ↦ ?_
  rw [infinitesimalNonUniformity_eq_difference, (NormedSpace.fromTangentSpace w).map_eq_zero_iff]

/-- Corollary 1 (`main.tex:891`): if `CovariantDerivative.difference` vanishes at `w`, then every
infinitesimal square at `w` commutes. -/
theorem infinitesimal_comm_of_nonUniformity_eq_zero [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w : E)
    (hB : CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w = 0)
    (dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ := by
  rw [infinitesimal_comm_iff]; intro u; simp [hB]

/-- Corollary 2 (`main.tex:891`): if the non-uniformity tensor has trivial right kernel at `w`,
commutative infinitesimal squares satisfy `dZ = dX + dY`. -/
theorem infinitesimal_comm_trivial_ker [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w : E)
    (hker : ∀ v : E,
      (∀ u : E,
        CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
          ((NormedSpace.fromTangentSpace w).symm u)
          ((NormedSpace.fromTangentSpace w).symm v) = 0) →
      v = 0)
    (dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ ↔
      dZ = dX + dY := by
  rw [infinitesimal_comm_iff]
  exact ⟨fun h ↦ (sub_eq_zero.mp (hker _ h)).symm, fun h u ↦ by simp [h]⟩

/-- Corollary 2, core specialization (`main.tex:891`): for core variations `dX = dY = 0` with
trivial kernel, only the double unit (`dZ = 0`) survives. -/
theorem infinitesimal_comm_core_trivial_ker [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w : E)
    (hker : ∀ v : E,
      (∀ u : E,
        CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
          ((NormedSpace.fromTangentSpace w).symm u)
          ((NormedSpace.fromTangentSpace w).symm v) = 0) →
      v = 0)
    (dZ : E) :
    dArrow P₂ w 0 0 + dArrow P₁ w 0 dZ = dArrow P₁ w 0 0 + dArrow P₂ w 0 dZ ↔ dZ = 0 := by
  simpa using infinitesimal_comm_trivial_ker P₁ P₂ w hker 0 0 dZ

/-- Pointwise annihilator subspace (characteristic distribution fiber) of the non-uniformity
tensor `CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w`
(`main.tex:891`). -/
def nonUniformityNullSpace [FiniteDimensional ℝ E] (P₁ P₂ : FrameField 𝓘(ℝ, E) E)
    (w : E) : Submodule ℝ E where
  carrier := {v : E | ∀ u : E,
    CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
      ((NormedSpace.fromTangentSpace w).symm u)
      ((NormedSpace.fromTangentSpace w).symm v) = 0}
  zero_mem' u := by simp
  add_mem' ha hb u := by simp [ha u, hb u]
  smul_mem' c _ ha u := by simp [ha u]

@[simp] theorem mem_nonUniformityNullSpace_iff [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w v : E) :
    v ∈ nonUniformityNullSpace P₁ P₂ w ↔
      ∀ u : E,
        CovariantDerivative.difference P₁.covariantDerivative P₂.covariantDerivative w
          ((NormedSpace.fromTangentSpace w).symm u)
          ((NormedSpace.fromTangentSpace w).symm v) = 0 := by rfl

/-- Corollary 3 (`main.tex:891`): an infinitesimal square commutes iff `dX + dY - dZ` lies in
`nonUniformityNullSpace P₁ P₂ w`. -/
theorem infinitesimal_comm_mem_nullSpace [FiniteDimensional ℝ E]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (w dX dY dZ : E) :
    dArrow P₂ w 0 dX + dArrow P₁ w dX dZ = dArrow P₁ w 0 dY + dArrow P₂ w dY dZ ↔
      dX + dY - dZ ∈ nonUniformityNullSpace P₁ P₂ w :=
  infinitesimal_comm_iff P₁ P₂ w dX dY dZ

/-- Concrete realization of Corollary 3 (`main.tex:750, 891`): the fiber dimension of
`nonUniformityNullSpace P₁ P₂ w` can vary pointwise, forming a singular distribution. -/
theorem singular_distribution_finrank_varies :
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) ℝ),
      Module.finrank ℝ (nonUniformityNullSpace P₁ P₂ 0) = 1 ∧
        Module.finrank ℝ (nonUniformityNullSpace P₁ P₂ 1) = 0 := by
  let f : ℝ → ℝ := fun x ↦ 1 + x * x
  have hf_ne : ∀ x : ℝ, f x ≠ 0 :=
    fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg x))
  let Q : ℝ → ℝ ≃L[ℝ] ℝ := fun x ↦
    { toFun := (f x * ·), invFun := ((f x)⁻¹ * ·),
      left_inv := fun v ↦ by simp [hf_ne x], right_inv := fun v ↦ by simp [hf_ne x],
      map_add' := mul_add _,
      map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring,
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id }
  have hQ : ContDiff ℝ ∞ (fun x ↦ (Q x : ℝ →L[ℝ] ℝ)) := by
    rw [show (fun x ↦ (Q x : ℝ →L[ℝ] ℝ)) = f • fun _ ↦ ContinuousLinearMap.id ℝ ℝ from
      funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp [Q]]
    exact (contDiff_const.add (contDiff_id.mul contDiff_id)).smul contDiff_const
  let P₁ := FrameField.stdModelFrame ℝ
  let P₂ := FrameField.ofModelSpace Q hQ
  have hfe1 (y v : ℝ) : frameEndo P₁ y v = v := by simp [P₁]; rfl
  have hfe1s (y v : ℝ) : (frameEndo P₁ y).symm v = v := by
    rw [frameEndo_symm_apply, FrameField.stdModelFrame_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply]
  have hfe2 (y v : ℝ) : frameEndo P₂ y v = f y * v := by simp [P₂, Q]; rfl
  have hfe2s (y v : ℝ) : (frameEndo P₂ y).symm v = (f y)⁻¹ * v := by
    rw [frameEndo_symm_apply, FrameField.ofModelSpace_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply]; rfl
  have hfderiv (x : ℝ) : HasDerivAt f (x + x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).mul (hasDerivAt_id x))
    simp only [zero_add, one_mul, mul_one] at h; exact h
  have hstd (w u v : ℝ) : christoffelOp P₁ w u v = 0 := by
    rw [christoffelOp_eq_neg_fderiv, show (fun y : ℝ ↦ frameEndo P₁ y ((frameEndo P₁ w).symm u)) =
      fun _ ↦ u from funext fun y ↦ by rw [hfe1s, hfe1], (hasFDerivAt_const u w).fderiv]; simp
  refine ⟨P₁, P₂, ?_, ?_⟩
  · have htop : nonUniformityNullSpace P₁ P₂ 0 = ⊤ := by
      rw [eq_top_iff]; intro v _ u
      rw [← (NormedSpace.fromTangentSpace (0 : ℝ)).map_eq_zero_iff,
        ← infinitesimalNonUniformity_eq_difference, infinitesimalNonUniformity_def, hstd,
        christoffelOp_eq_neg_fderiv, show (fun y : ℝ ↦ frameEndo P₂ y ((frameEndo P₂ 0).symm u)) =
          fun y ↦ f y * u from funext fun y ↦ by simp [hfe2, hfe2s, f]]
      have hd : HasDerivAt (fun y : ℝ ↦ f y * u) 0 0 := by simpa using (hfderiv 0).mul_const u
      rw [hd.hasFDerivAt.fderiv]; simp
    rw [(LinearEquiv.ofEq _ _ htop ≪≫ₗ Submodule.topEquiv).finrank_eq, Module.finrank_self]
  · have hbot : nonUniformityNullSpace P₁ P₂ 1 = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hv1 := hv 1
      rw [← (NormedSpace.fromTangentSpace (1 : ℝ)).map_eq_zero_iff,
        ← infinitesimalNonUniformity_eq_difference, infinitesimalNonUniformity_def, hstd,
        christoffelOp_eq_neg_fderiv, show (fun y : ℝ ↦ frameEndo P₂ y ((frameEndo P₂ 1).symm 1)) =
          fun y ↦ f y * (2 : ℝ)⁻¹ from funext fun y ↦ by rw [hfe2s, hfe2]; norm_num [f]] at hv1
      have hd : HasDerivAt (fun y : ℝ ↦ f y * (2 : ℝ)⁻¹) 1 1 := by
        convert (hfderiv 1).mul_const (2 : ℝ)⁻¹ using 1; norm_num
      rw [hd.hasFDerivAt.fderiv] at hv1
      simpa [ContinuousLinearMap.toSpanSingleton_apply] using hv1
    exact Submodule.finrank_eq_zero.mpr hbot

end InfinitesimalCommutation

end

end Papers.arxiv_2112_13887
