module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Friedrichs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UniformSpace.Equiv

/-!
# The Hilbert Energy Space `V¹_{a,0}(Ω)` (`Corollary (1.0.0)`)

This module constructs the Hilbert space structure on any closed intermediate zero-trace space
`V¹_{a,0}(Ω)` (`H¹_{a,0}(Ω) ≤ V¹_{a,0}(Ω) ≤ W¹_{a,0}(Ω)`) endowed with the homogeneous Dirichlet
inner product `⟪u, v⟫_{V¹_{a,0}(Ω)} = ∫_Ω a(x) u'(x) v'(x) dx` (`(2.2)` and `(1.0.0)`), together
with its norm-equivalence `toSubmoduleEquiv` to the ambient `‖·‖_a`-closed submodule `V.submodule`.

## Main declarations

* `Papers.«arxiv-2103.08260».V1a0Energy`: carrier of `V¹_{a,0}(Ω)` equipped with the Hilbert norm
  `‖u‖ = ‖u_x‖_{L²(Ω, a dx)}` and inner product `⟪u, v⟫ = ∫_Ω a u' v' dx`.
* `Papers.«arxiv-2103.08260».V1a0Energy.inner_eq_integral`: explicit integral formula `(1.0.0)`.
* `Papers.«arxiv-2103.08260».V1a0Energy.toSubmoduleEquiv`: continuous linear equivalence between
  `V1a0Energy V` and `V.submodule`.
* `Papers.«arxiv-2103.08260».V1a0Energy.instCompleteSpace`: completeness of `V1a0Energy V`
  (`Corollary (1.0.0)`).
* `Papers.«arxiv-2103.08260».V1a0Energy.valueCLM` and `derivCLM`: continuous linear embeddings
  into `L²(Ω)` and `L²(Ω, a dx)`.

## Source correspondence

* `main.tex`:
  * Inner product `(2.2)` (lines 294–298).
  * Corollary (`(1.0.0)`, lines 457–463).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-- Element of an intermediate zero-trace space `V¹_{a,0}(Ω)` equipped with the homogeneous
Dirichlet norm `‖u‖ = ‖u_x‖_{L²(Ω, a dx)}` and inner product
`⟪u, v⟫ = ∫_Ω a(x) u'(x) v'(x) dx` (`Cor 1.0.0`, `main.tex:457-463`). -/
@[ext]
structure V1a0Energy {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W) where
  /-- Underlying weighted Sobolev jet in `V.submodule`. -/
  toSubmodule : V.submodule

namespace V1a0Energy

variable {D : SpatialDomain} {W : DegenerateWeight D} {V : V1a0Space D W}

/-- Underlying ambient `WeightedH1Jet D W` of an element of `V1a0Energy V`. -/
def jet (u : V1a0Energy V) : WeightedH1Jet D W := u.toSubmodule.1

lemma jet_def (u : V1a0Energy V) : u.jet = u.toSubmodule.1 := by rfl

lemma jet_mem (u : V1a0Energy V) : u.jet ∈ V.submodule := by
  exact u.toSubmodule.2

lemma jet_mem_w1a0 (u : V1a0Energy V) : u.jet ∈ w1a0Submodule D W := by
  exact V.le_w1a0 u.jet_mem

lemma jet_mem_w1a (u : V1a0Energy V) : u.jet ∈ w1aSubmodule D W := by
  exact V.le_w1a u.jet_mem

/-- Underlying `W1a D W` element of `u ∈ V1a0Energy V`. -/
def toW1a (u : V1a0Energy V) : W1a D W := ⟨u.jet, u.jet_mem_w1a⟩

lemma toW1a_def (u : V1a0Energy V) : u.toW1a = ⟨u.jet, u.jet_mem_w1a⟩ := by rfl

@[simp]
lemma traceLeft_eq_zero (u : V1a0Energy V) : traceLeftL D W u.toW1a = 0 := by
  exact traceLeftL_eq_zero_of_mem_w1a0 u.jet_mem_w1a0

@[simp]
lemma traceRight_eq_zero (u : V1a0Energy V) : traceRightL D W u.toW1a = 0 := by
  exact traceRightL_eq_zero_of_mem_w1a0 u.jet_mem_w1a0

instance instAddCommGroup : AddCommGroup (V1a0Energy V) where
  zero := ⟨0⟩
  add u v := ⟨u.toSubmodule + v.toSubmodule⟩
  neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  nsmul n u := ⟨n • u.toSubmodule⟩
  zsmul z u := ⟨z • u.toSubmodule⟩
  add_assoc _ _ _ := by apply V1a0Energy.ext; exact add_assoc _ _ _
  zero_add _ := by apply V1a0Energy.ext; exact zero_add _
  add_zero _ := by apply V1a0Energy.ext; exact add_zero _
  add_comm _ _ := by apply V1a0Energy.ext; exact add_comm _ _
  neg_add_cancel _ := by apply V1a0Energy.ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply V1a0Energy.ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply V1a0Energy.ext; exact zero_smul _ _
  nsmul_succ _ _ := by apply V1a0Energy.ext; exact succ_nsmul _ _
  zsmul_zero' _ := by apply V1a0Energy.ext; exact zero_smul _ _
  zsmul_succ' _ _ := by apply V1a0Energy.ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply V1a0Energy.ext; exact SubNegMonoid.zsmul_neg' _ _

instance instModule : Module ℝ (V1a0Energy V) where
  smul c u := ⟨c • u.toSubmodule⟩
  one_smul _ := by apply V1a0Energy.ext; exact one_smul _ _
  mul_smul _ _ _ := by apply V1a0Energy.ext; exact mul_smul _ _ _
  smul_zero _ := by apply V1a0Energy.ext; exact smul_zero _
  smul_add _ _ _ := by apply V1a0Energy.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply V1a0Energy.ext; exact add_smul _ _ _
  zero_smul _ := by apply V1a0Energy.ext; exact zero_smul _ _

@[simp] lemma toSubmodule_zero : (0 : V1a0Energy V).toSubmodule = 0 := by rfl
@[simp] lemma toSubmodule_add (u v : V1a0Energy V) :
    (u + v).toSubmodule = u.toSubmodule + v.toSubmodule := by rfl
@[simp] lemma toSubmodule_sub (u v : V1a0Energy V) :
    (u - v).toSubmodule = u.toSubmodule - v.toSubmodule := by rfl
@[simp] lemma toSubmodule_neg (u : V1a0Energy V) : (-u).toSubmodule = -u.toSubmodule := by rfl
@[simp] lemma toSubmodule_smul (c : ℝ) (u : V1a0Energy V) :
    (c • u).toSubmodule = c • u.toSubmodule := by rfl

@[simp] lemma jet_zero : (0 : V1a0Energy V).jet = 0 := by rfl
@[simp] lemma jet_add (u v : V1a0Energy V) : (u + v).jet = u.jet + v.jet := by rfl
@[simp] lemma jet_sub (u v : V1a0Energy V) : (u - v).jet = u.jet - v.jet := by rfl
@[simp] lemma jet_neg (u : V1a0Energy V) : (-u).jet = -u.jet := by rfl
@[simp] lemma jet_smul (c : ℝ) (u : V1a0Energy V) : (c • u).jet = c • u.jet := by rfl

/-- Linear injection `u ↦ u.jet.deriv` into `L²(Ω, a dx)` (injective by `Prop 1.0c`). -/
def derivLinearMap (V : V1a0Space D W) : V1a0Energy V →ₗ[ℝ] Lp ℝ 2 (weightedMeasure D W) where
  toFun u := u.jet.deriv
  map_add' u v := by rw [jet_add, WeightedH1Jet.deriv_add]
  map_smul' c u := by rw [jet_smul, WeightedH1Jet.deriv_smul]; rfl

@[simp]
lemma derivLinearMap_apply (u : V1a0Energy V) : derivLinearMap V u = u.jet.deriv := by rfl

lemma derivLinearMap_injective (V : V1a0Space D W) :
    Function.Injective (derivLinearMap V) := by
  intro u v huv
  have hsub : (u - v).jet.deriv = 0 := by
    rw [jet_sub, WeightedH1Jet.deriv_sub]
    exact sub_eq_zero.2 huv
  have hval_le := norm_value_le_friedrichsC_mul_norm_deriv V (u - v).jet_mem
  rw [hsub, norm_zero, mul_zero] at hval_le
  have hval : (u - v).jet.value = 0 := norm_le_zero_iff.1 hval_le
  have h0v : (0 : WeightedH1Jet D W).value = 0 :=
    (WeightedH1Jet.valueL_apply (0 : WeightedH1Jet D W)).symm.trans
      (map_zero (WeightedH1Jet.valueL D W))
  have h0d : (0 : WeightedH1Jet D W).deriv = 0 :=
    (WeightedH1Jet.derivL_apply (0 : WeightedH1Jet D W)).symm.trans
      (map_zero (WeightedH1Jet.derivL D W))
  have hjet : (u - v).jet = 0 := WeightedH1Jet.ext (hval.trans h0v.symm) (hsub.trans h0d.symm)
  have hsub0 : u - v = 0 := V1a0Energy.ext (Subtype.ext hjet)
  exact sub_eq_zero.1 hsub0

/-- Core real inner product structure on `V1a0Energy V` induced by `⟪u, v⟫ = ⟪u', v'⟫_{L²(a)}`. -/
@[instance_reducible]
def instInnerProductSpaceCore (V : V1a0Space D W) :
    InnerProductSpace.Core ℝ (V1a0Energy V) where
  inner u v := ⟪u.jet.deriv, v.jet.deriv⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact real_inner_comm u.jet.deriv v.jet.deriv
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact real_inner_self_nonneg
  definite u hu := by
    have hder : derivLinearMap V u = derivLinearMap V 0 := by
      rw [derivLinearMap_apply, map_zero]
      exact inner_self_eq_zero.1 hu
    exact derivLinearMap_injective V hder
  add_left u v w := by
    rw [jet_add, WeightedH1Jet.deriv_add, inner_add_left]
  smul_left u v c := by
    rw [jet_smul, WeightedH1Jet.deriv_smul, inner_smul_left]

instance instNormedAddCommGroup : NormedAddCommGroup (V1a0Energy V) :=
  (instInnerProductSpaceCore V).toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (V1a0Energy V) :=
  InnerProductSpace.ofCore (instInnerProductSpaceCore V).toCore

lemma inner_def (u v : V1a0Energy V) : ⟪u, v⟫_ℝ = ⟪u.jet.deriv, v.jet.deriv⟫_ℝ := by rfl

lemma norm_sq_eq_norm_deriv_sq (u : V1a0Energy V) : ‖u‖ ^ 2 = ‖u.jet.deriv‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]

lemma norm_eq_norm_deriv (u : V1a0Energy V) : ‖u‖ = ‖u.jet.deriv‖ := by
  have hsq := norm_sq_eq_norm_deriv_sq u
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

lemma norm_sq_eq_integral (u : V1a0Energy V) :
    ‖u‖ ^ 2 = ∫ x in D.omega, W.a x * (u.jet.deriv x) ^ 2 := by
  rw [norm_sq_eq_norm_deriv_sq, WeightedH1Jet.norm_deriv_sq_eq_integral]

/-- Explicit integral formula `(1.0.0)` (`main.tex:460-461`) for the inner product on
`V¹_{a,0}(Ω)`: `⟪u, v⟫_{V¹_{a,0}(Ω)} = ∫_Ω a(x) u'(x) v'(x) dx`. -/
theorem inner_eq_integral (u v : V1a0Energy V) :
    ⟪u, v⟫_ℝ = ∫ x in D.omega, W.a x * (u.jet.deriv x * v.jet.deriv x) := by
  rw [inner_def, L2.inner_def, integral_weightedMeasure]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [RCLike.inner_apply, mul_comm (v.jet.deriv x) (u.jet.deriv x)]

/-- Continuous linear map `u ↦ u.toSubmodule` from `V1a0Energy V` to `V.submodule`. -/
def toSubmoduleCLM (V : V1a0Space D W) : V1a0Energy V →L[ℝ] V.submodule :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.toSubmodule
      map_add' := toSubmodule_add
      map_smul' := toSubmodule_smul }
    (Real.sqrt (1 + W.friedrichsCSq))
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(u.toSubmodule : WeightedH1Jet D W)‖ ^ 2 ≤
          (Real.sqrt (1 + W.friedrichsCSq) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith [W.friedrichsCSq_pos]),
          WeightedH1Jet.norm_sq_eq_integral, ← WeightedH1Jet.norm_value_sq_eq_integral,
          ← WeightedH1Jet.norm_deriv_sq_eq_integral, norm_sq_eq_norm_deriv_sq]
        have hf := norm_value_sq_le_friedrichsCSq_mul_norm_deriv_sq V u.jet_mem
        rw [← jet_def]
        linarith
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsqrt)

@[simp]
lemma toSubmoduleCLM_apply (u : V1a0Energy V) : toSubmoduleCLM V u = u.toSubmodule := by
  rw [toSubmoduleCLM]; rfl

/-- Continuous linear map `v ↦ ⟨v⟩` from `V.submodule` to `V1a0Energy V`. -/
def ofSubmoduleCLM (V : V1a0Space D W) : V.submodule →L[ℝ] V1a0Energy V :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨v⟩
      map_add' := fun x y ↦ V1a0Energy.ext (toSubmodule_add ⟨x⟩ ⟨y⟩).symm
      map_smul' := fun c x ↦ V1a0Energy.ext (toSubmodule_smul c ⟨x⟩).symm }
    1
    (fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_eq_norm_deriv]
      have hsq : ‖({ toSubmodule := v } : V1a0Energy V).jet.deriv‖ ^ 2 ≤
          ‖(v : WeightedH1Jet D W)‖ ^ 2 := by
        rw [jet_def, WeightedH1Jet.norm_sq_eq_integral, ← WeightedH1Jet.norm_value_sq_eq_integral,
          ← WeightedH1Jet.norm_deriv_sq_eq_integral]
        linarith [sq_nonneg ‖(v : WeightedH1Jet D W).value‖]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt)

@[simp]
lemma ofSubmoduleCLM_apply (v : V.submodule) : ofSubmoduleCLM V v = ⟨v⟩ := by
  rw [ofSubmoduleCLM]; rfl

/-- Continuous linear equivalence between `V1a0Energy V` (`‖u'‖_{L²(a)}`) and `V.submodule`
(`‖u‖_a`), establishing equivalence of the norms via Friedrichs's inequality. -/
def toSubmoduleEquiv (V : V1a0Space D W) : V1a0Energy V ≃L[ℝ] V.submodule :=
  ContinuousLinearEquiv.equivOfInverse
    (toSubmoduleCLM V)
    (ofSubmoduleCLM V)
    (fun u ↦ by rw [toSubmoduleCLM_apply, ofSubmoduleCLM_apply])
    (fun v ↦ by rw [ofSubmoduleCLM_apply, toSubmoduleCLM_apply])

@[simp]
lemma toSubmoduleEquiv_apply (u : V1a0Energy V) : toSubmoduleEquiv V u = u.toSubmodule := by
  rw [toSubmoduleEquiv]
  exact toSubmoduleCLM_apply u

@[simp]
lemma toSubmoduleEquiv_symm_apply (v : V.submodule) :
    (toSubmoduleEquiv V).symm v = ⟨v⟩ := by
  rw [toSubmoduleEquiv]
  exact ofSubmoduleCLM_apply v

/-- Corollary `(1.0.0)` (`main.tex:457-463`): `V¹_{a,0}(Ω)` is a complete Hilbert space with
respect to the inner product `⟪u, v⟫ = ∫_Ω a(x) u'(x) v'(x) dx`. -/
instance instCompleteSpace : CompleteSpace (V1a0Energy V) := by
  have : CompleteSpace V.submodule := V.submodule.isClosed.completeSpace_coe
  let ue : V1a0Energy V ≃ᵤ V.submodule :=
    { toFun := toSubmoduleEquiv V
      invFun := (toSubmoduleEquiv V).symm
      left_inv := (toSubmoduleEquiv V).left_inv
      right_inv := (toSubmoduleEquiv V).right_inv
      uniformContinuous_toFun := (toSubmoduleEquiv V : V1a0Energy V →L[ℝ] V.submodule)
        |>.uniformContinuous
      uniformContinuous_invFun := ((toSubmoduleEquiv V).symm : V.submodule →L[ℝ] V1a0Energy V)
        |>.uniformContinuous }
  exact ue.completeSpace_iff.2 this

/-- Continuous linear map `u ↦ u.jet.value` embedding `V1a0Energy V` into `L²(Ω)`. -/
def valueCLM (V : V1a0Space D W) :
    V1a0Energy V →L[ℝ] Lp ℝ 2 (volume.restrict D.omega) :=
  ((WeightedH1Jet.valueL D W).comp V.submodule.toSubmodule.subtypeL).comp
    (toSubmoduleEquiv V).toContinuousLinearMap

@[simp]
lemma valueCLM_apply (u : V1a0Energy V) : valueCLM V u = u.jet.value := by
  rw [valueCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp [jet_def]

lemma norm_valueCLM_apply_le (u : V1a0Energy V) :
    ‖valueCLM V u‖ ≤ W.friedrichsC * ‖u‖ := by
  rw [valueCLM_apply, norm_eq_norm_deriv]
  exact norm_value_le_friedrichsC_mul_norm_deriv V u.jet_mem

/-- Continuous linear isometric embedding `u ↦ u.jet.deriv` into `L²(Ω, a dx)`. -/
def derivCLM (V : V1a0Space D W) :
    V1a0Energy V →L[ℝ] Lp ℝ 2 (weightedMeasure D W) :=
  LinearMap.mkContinuous (derivLinearMap V) 1 fun u ↦ by
    rw [one_mul, derivLinearMap_apply, norm_eq_norm_deriv]

@[simp]
lemma derivCLM_apply (u : V1a0Energy V) : derivCLM V u = u.jet.deriv := by
  rw [derivCLM]; rfl

end V1a0Energy

end Papers.arxiv_2103_08260
