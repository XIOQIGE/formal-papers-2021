module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Menon, Xiaoyu Song, "A stabilized
   computational nonlocal poromechanics model for dynamic analysis of saturated porous media",
   arXiv:2103.12259v1, https://arxiv.org/abs/2103.12259. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2103_12259.DiscreteScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# Coupled Tangent Operators, Local Stiffness Blocks, and Algorithm 1 Assembly

Formalizes in Lean under standard Lean axioms Section 3.3 (global Newmark residual chain-rule
tangents, local nodal/horizon tangent blocks, and Algorithm 1 nested-loop assembly equivalence) of
Shashank Menon and Xiaoyu Song, *A stabilized computational nonlocal poromechanics model for
dynamic analysis of saturated porous media* (`arXiv:2103.12259v1`).

## Main declarations

- **Combined densities & porosity chain rule**: `combinedForceDensity`, `combinedFlowDensity`,
  `porosityDensity_hasFDerivAt`.
- **Global Newmark tangent operators**: `coupledMomentumTangentNodeUU`,
  `coupledMomentumResidual_hasFDerivAt_accel`, `coupledMomentumResidual_hasFDerivAt_pdot`,
  `discreteVolRateLinear`, `discreteVolRate_hasFDerivAt`, `discreteVolRate_deriv_self`,
  `discreteVolRate_deriv_neighbor`, `discreteVolRateLinear_const`,
  `coupledMassResidual_hasFDerivAt_accel`, `coupledMassResidual_hasFDerivAt_pdot`.
- **Local tangent blocks & Algorithm 1 assembly**: `inertialTangentSelf`,
  `inertialTangentNeighbor`, `localTangentUU`, `localTangentUP`, `localTangentPU`,
  `localTangentPP`, `assembleGlobalTangentUU`, `assembleGlobalTangentUP`,
  `assembleGlobalTangentPU`, `assembleGlobalTangentPP`, `algorithm1AssembleTangents`,
  `algorithm1AssembleTangents_eq`.

## Source correspondence

- Section 3.3 (`\label{momentum-simple-linear-displ}`–`\label{mass-press-tangent}` and Algorithm 1,
  lines 487–648): global chain-rule Newmark tangents, local nodal/horizon tangent blocks, and
  Algorithm 1 nested-loop assembly equivalence.

## Formalization Notes

See `Papers.arxiv-2103.12259.DiscreteCounterexamples` for the Sections 3.3–3.4 2-hop stencil and
pressure-derivative sign analyses.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_12259

open scoped Matrix RealInnerProductSpace

private lemma hasDerivAt_update_add_smul {ι W : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ι → W) (i : ι) (e : W) :
    HasDerivAt (fun t : ℝ ↦ Function.update f i (f i + t • e)) (Pi.single i e) 0 := by
  let _ := Fintype.ofFinite ι
  have heq : (fun t : ℝ ↦ Function.update f i (f i + t • e)) =
      fun t ↦ f + t • (Pi.single i e : ι → W) := by
    ext t k; by_cases hk : k = i <;> simp [hk, Function.update]
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i e : ι → W)).const_add f

/-! ### Section 3.3: Coupled Tangent Operators, Local Stiffness Blocks & Algorithm 1 -/

/-- Combined internal force density $\widehat{\vec{\mathcal{T}}}_i = \vec{\mathcal{T}}_i +
\vec{\mathcal{T}}^s_i$. -/
def combinedForceDensity {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (u : ι → EuclideanSpace ℝ (Fin d))
    (p : ι → ℝ) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  discreteForceUnstab x H V ω σBar Ftilde p i + discreteForceStab x H V ω G C ω₀ u i

/-- Unfolding identity for `combinedForceDensity`. -/
theorem combinedForceDensity_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G C ω₀ : ℝ)
    (σBar Ftilde : ι → Matrix (Fin d) (Fin d) ℝ) (u : ι → EuclideanSpace ℝ (Fin d))
    (p : ι → ℝ) (i : ι) :
    combinedForceDensity x H V ω G C ω₀ σBar Ftilde u p i =
      discreteForceUnstab x H V ω σBar Ftilde p i + discreteForceStab x H V ω G C ω₀ u i := rfl

/-- Combined fluid flow density $\widehat{\mathcal{Q}}_i = \mathcal{Q}_i + \mathcal{Q}^s_i$. -/
def combinedFlowDensity {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ kw : ℝ)
    (uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) : ℝ :=
  discreteFlowUnstab x H V ω kw uddot p i + discreteFlowStab x H V ω G Kp ω₀ p i

/-- Unfolding identity for `combinedFlowDensity`. -/
theorem combinedFlowDensity_def {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (G Kp ω₀ kw : ℝ)
    (uddot : ι → EuclideanSpace ℝ (Fin d)) (p : ι → ℝ) (i : ι) :
    combinedFlowDensity x H V ω G Kp ω₀ kw uddot p i =
      discreteFlowUnstab x H V ω kw uddot p i + discreteFlowStab x H V ω G Kp ω₀ p i := rfl

/-- Chain rule for nodal effective mixture density $\rho_i(\boldsymbol{u}) =
\rho_s (1 - \phi_i(\boldsymbol{u})) + \rho_w \phi_i(\boldsymbol{u})$:
$D_{\boldsymbol{u}} \rho_i = (\rho_w - \rho_s) D_{\boldsymbol{u}} \phi_i$. -/
theorem porosityDensity_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρs ρw : ℝ) {φ : E → ℝ} {Dφ : E →L[ℝ] ℝ} {u : E} (hφ : HasFDerivAt φ Dφ u) :
    HasFDerivAt (fun w ↦ mixtureDensity ρs ρw (φ w)) ((ρw - ρs) • Dφ) u :=
  (hasDerivAt_mixtureDensity ρs ρw (φ u)).comp_hasFDerivAt u hφ

/-- Nodal Newmark solid residual tangent block action
$\bar{\mathbb{K}}_{uu,i}(\delta\ddot{\boldsymbol{u}})$ matching
$\vec{\rho}\vec{I}_1 + \frac{1}{2}\beta_1\Delta t^2\left(\frac{\partial\vec{\rho}}{\partial
\vec{u}}(\ddot{\boldsymbol{u}} - \vec{g}) - \frac{\partial\widehat{\vec{T}}}{\partial
\vec{u}}\right)$. -/
def coupledMomentumTangentNodeUU {ι : Type*} {d : ℕ} (V : ι → ℝ) (ρVal : ℝ)
    (Dρ : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (DT : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Δt β₁ : ℝ) (uddot_np1 g : EuclideanSpace ℝ (Fin d)) (i : ι) :
    (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  V i • (ρVal • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) i +
    (β₁ * (Δt ^ 2 / 2)) • (Dρ.smulRight (uddot_np1 - g) - DT))

/-- Evaluation identity for `coupledMomentumTangentNodeUU`. -/
@[simp, grind =] theorem coupledMomentumTangentNodeUU_apply {ι : Type*} {d : ℕ} (V : ι → ℝ)
    (ρVal : ℝ) (Dρ : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (DT : (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Δt β₁ : ℝ) (uddot_np1 g : EuclideanSpace ℝ (Fin d)) (i : ι)
    (δuddot : ι → EuclideanSpace ℝ (Fin d)) :
    coupledMomentumTangentNodeUU V ρVal Dρ DT Δt β₁ uddot_np1 g i δuddot =
      V i • (ρVal • δuddot i +
        (β₁ * (Δt ^ 2 / 2)) • (Dρ δuddot • (uddot_np1 - g) - DT δuddot)) := by
  simp [coupledMomentumTangentNodeUU]

/-- Exact Fréchet derivative of the Newmark-parameterized global momentum residual with respect to
the acceleration increment $\Delta\ddot{\boldsymbol{u}}$. -/
theorem coupledMomentumResidual_hasFDerivAt_accel {ι : Type*} {d : ℕ} [Finite ι]
    (V : ι → ℝ) (ρ : ι → (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (Dρ : ι → (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (That : ι → (ι → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (DT : ι → (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Δt β₁ : ℝ) (u_n udot_n uddot_n Δuddot : ι → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d))
    (hρ : ∀ i, HasFDerivAt (ρ i) (Dρ i) (newmarkDispl Δt β₁ u_n udot_n uddot_n Δuddot))
    (hT : ∀ i, HasFDerivAt (That i) (DT i) (newmarkDispl Δt β₁ u_n udot_n uddot_n Δuddot)) :
    HasFDerivAt (fun w i ↦
        V i • (ρ i (newmarkDispl Δt β₁ u_n udot_n uddot_n w) •
          (newmarkAccel uddot_n w i - g) -
          That i (newmarkDispl Δt β₁ u_n udot_n uddot_n w)))
      (ContinuousLinearMap.pi fun i ↦
        coupledMomentumTangentNodeUU V
          (ρ i (newmarkDispl Δt β₁ u_n udot_n uddot_n Δuddot)) (Dρ i) (DT i)
          Δt β₁ (newmarkAccel uddot_n Δuddot i) g i)
      Δuddot := by
  have _ := Fintype.ofFinite ι
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hu := newmarkDispl_hasFDerivAt Δt β₁ u_n udot_n uddot_n Δuddot
  have hρc : HasFDerivAt (fun w ↦ ρ i (newmarkDispl Δt β₁ u_n udot_n uddot_n w))
      ((Dρ i).comp ((β₁ * (Δt ^ 2 / 2)) • ContinuousLinearMap.id ℝ _)) Δuddot :=
    (hρ i).comp Δuddot hu
  have hTc : HasFDerivAt (fun w ↦ That i (newmarkDispl Δt β₁ u_n udot_n uddot_n w))
      ((DT i).comp ((β₁ * (Δt ^ 2 / 2)) • ContinuousLinearMap.id ℝ _)) Δuddot :=
    (hT i).comp Δuddot hu
  have ha : HasFDerivAt (fun w ↦ newmarkAccel uddot_n w i - g)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) i)
      Δuddot := by
    have hp := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt.comp Δuddot
      (newmarkAccel_hasFDerivAt uddot_n Δuddot)
    simpa [Function.comp_def] using hp.sub_const g
  have hprod := (hρc.smul ha).sub hTc
  refine (hprod.const_smul (V i)).congr_fderiv ?_
  ext δuddot k
  simp only [coupledMomentumTangentNodeUU_apply, FunLike.coe_smul, FunLike.coe_sub,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id', ContinuousLinearMap.proj_apply,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq, map_smul, add_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    smul_eq_mul]
  ring

/-- Exact Fréchet derivative of the Newmark-parameterized global momentum residual with respect to
the pore-pressure rate increment $\Delta\dot{\boldsymbol{p}}$:
$\bar{\mathbb{K}}_{up} = -\beta_3 \Delta t \frac{\partial \widehat{\vec{T}}}{\partial \vec{p}}$.
-/
theorem coupledMomentumResidual_hasFDerivAt_pdot {ι : Type*} {d : ℕ} [Finite ι]
    (V ρ : ι → ℝ) (uddot : ι → EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d))
    (That : ι → (ι → ℝ) → EuclideanSpace ℝ (Fin d))
    (DTp : ι → (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Δt β₃ : ℝ) (p_n pdot_n Δpdot : ι → ℝ)
    (hTp : ∀ i, HasFDerivAt (That i) (DTp i) (newmarkPress Δt β₃ p_n pdot_n Δpdot)) :
    HasFDerivAt (fun q i ↦
        V i • (ρ i • uddot i - That i (newmarkPress Δt β₃ p_n pdot_n q) - ρ i • g))
      (ContinuousLinearMap.pi fun i ↦ -((β₃ * Δt) • (V i • DTp i))) Δpdot := by
  have _ := Fintype.ofFinite ι
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hp := newmarkPress_hasFDerivAt Δt β₃ p_n pdot_n Δpdot
  have hTc : HasFDerivAt (fun q ↦ That i (newmarkPress Δt β₃ p_n pdot_n q))
      ((DTp i).comp ((β₃ * Δt) • ContinuousLinearMap.id ℝ _)) Δpdot :=
    (hTp i).comp Δpdot hp
  have hdiff : HasFDerivAt (fun q ↦ ρ i • uddot i - That i (newmarkPress Δt β₃ p_n pdot_n q) -
      ρ i • g) (-((DTp i).comp ((β₃ * Δt) • ContinuousLinearMap.id ℝ _))) Δpdot := by
    have h1 := (hasFDerivAt_const (ρ i • uddot i) Δpdot).sub hTc
    simpa using h1.sub_const (ρ i • g)
  refine (hdiff.const_smul (V i)).congr_fderiv ?_
  ext δpdot; simp [smul_neg, smul_comm (V i)]

/-- Exact linear operator of `discreteVolRate` at node `i` with respect to nodal velocities. -/
def discreteVolRateLinear {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ) (i : ι) :
    (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ discreteVolRate x H V ω v i
      map_add' := fun u v ↦ by
        simp only [discreteVolRate_def, Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : ((u j + v j) - (u i + v i)).ofLp =
            (u j - u i).ofLp + (v j - v i).ofLp := by ext a; simp; ring
        rw [hsub, add_dotProduct]; ring
      map_smul' := fun r v ↦ by
        simp only [discreteVolRate_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : (r • v j - r • v i).ofLp = r • (v j - v i).ofLp := by ext a; simp; ring
        rw [hsub, smul_dotProduct]; ring }

/-- Evaluation identity for `discreteVolRateLinear`. -/
@[simp, grind =] theorem discreteVolRateLinear_apply {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    discreteVolRateLinear x H V ω i v = discreteVolRate x H V ω v i := rfl

/-- Exact Fréchet derivative of `discreteVolRate` wrt nodal velocities $\dot{\vec{u}}$. -/
theorem discreteVolRate_hasFDerivAt {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (udot : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v ↦ discreteVolRate x H V ω v i)
      (discreteVolRateLinear x H V ω i) udot :=
  (discreteVolRateLinear x H V ω i).hasFDerivAt

/-- Exact self-node velocity derivative of `discreteVolRate` at node `i` ($i \notin \mathcal{H}_i$):
$\partial \dot{\mathcal{V}}_i / \partial \dot{\boldsymbol{u}}_i =
-\sum_{j \in \mathcal{H}_i} \omega_{ij} V_j (\boldsymbol{K}_{(i)}^{-1} \boldsymbol{\xi}_{(ij)})$.
-/
theorem discreteVolRate_deriv_self {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    {i : ι} (hi : i ∉ H i) (udot : ι → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ discreteVolRate x H V ω (Function.update udot i (udot i + t • e)) i)
      (-(∑ j ∈ H i, ω i j * dotProduct e.ofLp
        ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i j).ofLp) * V j)) 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun v ↦ discreteVolRate x H V ω v i)
      (discreteVolRateLinear x H V ω i) (Function.update udot i (udot i + (0 : ℝ) • e)) := by
    simpa using discreteVolRate_hasFDerivAt x H V ω i udot
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_smul udot i e)
  refine hc.congr_deriv ?_
  rw [discreteVolRateLinear_apply, discreteVolRate_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  have hsub : ((Pi.single i e : ι → EuclideanSpace ℝ (Fin d)) j -
      (Pi.single i e : ι → EuclideanSpace ℝ (Fin d)) i).ofLp = -e.ofLp := by
    ext a; simp [hji]
  rw [hsub, neg_dotProduct]; ring

/-- Exact neighbor-node velocity derivative of `discreteVolRate` at $l \in \mathcal{H}_i$:
$\partial \dot{\mathcal{V}}_i / \partial \dot{\boldsymbol{u}}_l =
\omega_{il} V_l (\boldsymbol{K}_{(i)}^{-1} \boldsymbol{\xi}_{(il)})$. -/
theorem discreteVolRate_deriv_neighbor {ι : Type*} {d : ℕ} [Finite ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    {i l : ι} (hl : l ∈ H i) (hli : l ≠ i) (udot : ι → EuclideanSpace ℝ (Fin d))
    (e : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun t : ℝ ↦ discreteVolRate x H V ω (Function.update udot l (udot l + t • e)) i)
      (ω i l * dotProduct e.ofLp
        ((discreteShapeTensor x H V ω i)⁻¹.mulVec (discreteBond x i l).ofLp) * V l) 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hf : HasFDerivAt (fun v ↦ discreteVolRate x H V ω v i)
      (discreteVolRateLinear x H V ω i) (Function.update udot l (udot l + (0 : ℝ) • e)) := by
    simpa using discreteVolRate_hasFDerivAt x H V ω i udot
  have hc := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update_add_smul udot l e)
  refine hc.congr_deriv ?_
  rw [discreteVolRateLinear_apply, discreteVolRate_def, Finset.sum_eq_single l]
  · have hsub : ((Pi.single l e : ι → EuclideanSpace ℝ (Fin d)) l -
        (Pi.single l e : ι → EuclideanSpace ℝ (Fin d)) i).ofLp = e.ofLp := by
      ext a; simp [hli.symm]
    rw [hsub]
  · intro j _ hjl
    have hsub : ((Pi.single l e : ι → EuclideanSpace ℝ (Fin d)) j -
        (Pi.single l e : ι → EuclideanSpace ℝ (Fin d)) i).ofLp = 0 := by
      ext a; simp [hjl, hli.symm]
    rw [hsub, zero_dotProduct, mul_zero, zero_mul]
  · intro h; exact absurd hl h

/-- Constant velocity fields lie in the kernel of `discreteVolRateLinear`. -/
theorem discreteVolRateLinear_const {ι : Type*} {d : ℕ} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (i : ι) (c : EuclideanSpace ℝ (Fin d)) :
    discreteVolRateLinear x H V ω i (fun _ ↦ c) = 0 := by
  simp [discreteVolRateLinear_apply, discreteVolRate_def]

/-- Exact Fréchet derivative of the Newmark-parameterized global mass residual with respect to the
acceleration increment $\Delta\ddot{\boldsymbol{u}}$:
$\bar{\mathbb{K}}_{pu} = \beta_2 \Delta t
\frac{\partial \dot{\mathcal{V}}}{\partial \dot{\vec{u}}}$. -/
theorem coupledMassResidual_hasFDerivAt_accel {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (H : ι → Finset ι) (V : ι → ℝ) (ω : ι → ι → ℝ)
    (G Kp ω₀ kw Δt β₂ : ℝ) (udot_n uddot_n Δuddot uddot : ι → EuclideanSpace ℝ (Fin d))
    (p : ι → ℝ) :
    HasFDerivAt (fun w ↦
        discreteMassResidual x H V ω G Kp ω₀ kw (newmarkVel Δt β₂ udot_n uddot_n w) uddot p)
      (ContinuousLinearMap.pi fun i ↦
        (β₂ * Δt) • (V i • discreteVolRateLinear x H V ω i)) Δuddot := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hv := newmarkVel_hasFDerivAt Δt β₂ udot_n uddot_n Δuddot
  have hd : HasFDerivAt
      (fun w ↦ discreteVolRate x H V ω (newmarkVel Δt β₂ udot_n uddot_n w) i)
      ((discreteVolRateLinear x H V ω i).comp ((β₂ * Δt) • ContinuousLinearMap.id ℝ _))
      Δuddot :=
    (discreteVolRate_hasFDerivAt x H V ω i (newmarkVel Δt β₂ udot_n uddot_n Δuddot)).comp
      Δuddot hv
  have hsum := ((hd.add_const (discreteFlowUnstab x H V ω kw uddot p i)).add_const
    (discreteFlowStab x H V ω G Kp ω₀ p i)).const_smul (V i)
  have heq : (fun w ↦ discreteMassResidual x H V ω G Kp ω₀ kw
      (newmarkVel Δt β₂ udot_n uddot_n w) uddot p i) =
      fun w ↦ V i * (discreteVolRate x H V ω (newmarkVel Δt β₂ udot_n uddot_n w) i +
        discreteFlowUnstab x H V ω kw uddot p i + discreteFlowStab x H V ω G Kp ω₀ p i) := by
    ext w; simp [discreteMassResidual_apply]
  rw [heq]; refine hsum.congr_fderiv ?_; ext δuddot; simp [smul_eq_mul]; ring

/-- Exact Fréchet derivative of the Newmark-parameterized global mass residual with respect to the
pore-pressure rate increment $\Delta\dot{\boldsymbol{p}}$:
$\bar{\mathbb{K}}_{pp} = \beta_3 \Delta t \frac{\partial \widehat{\mathcal{Q}}}{\partial \vec{p}}$.
-/
theorem coupledMassResidual_hasFDerivAt_pdot {ι : Type*} [Finite ι]
    (V Vdot : ι → ℝ) (Qhat : ι → (ι → ℝ) → ℝ) (DQp : ι → (ι → ℝ) →L[ℝ] ℝ)
    (Δt β₃ : ℝ) (p_n pdot_n Δpdot : ι → ℝ)
    (hQp : ∀ i, HasFDerivAt (Qhat i) (DQp i) (newmarkPress Δt β₃ p_n pdot_n Δpdot)) :
    HasFDerivAt (fun q i ↦ V i * (Vdot i + Qhat i (newmarkPress Δt β₃ p_n pdot_n q)))
      (ContinuousLinearMap.pi fun i ↦ (β₃ * Δt) • (V i • DQp i)) Δpdot := by
  have _ := Fintype.ofFinite ι
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hp := newmarkPress_hasFDerivAt Δt β₃ p_n pdot_n Δpdot
  have hQc : HasFDerivAt (fun q ↦ Qhat i (newmarkPress Δt β₃ p_n pdot_n q))
      ((DQp i).comp ((β₃ * Δt) • ContinuousLinearMap.id ℝ _)) Δpdot :=
    (hQp i).comp Δpdot hp
  have hmul := (hQc.const_add (Vdot i)).const_smul (V i)
  refine hmul.congr_fderiv ?_; ext δpdot; simp [smul_eq_mul]; ring

/-- Self-node inertial block $\mathbb{M}_i = \rho_i \boldsymbol{1} +
\frac{\beta_1 \Delta t^2}{2} (\ddot{\boldsymbol{u}}_i - \boldsymbol{g}) \otimes
\frac{\partial \rho_i}{\partial \boldsymbol{u}_i}$. -/
def inertialTangentSelf {d : ℕ} (Δt β₁ ρ_i : ℝ)
    (uddot_i g dρ_self : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ρ_i • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (β₁ * Δt ^ 2 / 2) • Matrix.vecMulVec (uddot_i - g) dρ_self

/-- Neighbor-node inertial block $\mathbb{M}_l =
\frac{\beta_1 \Delta t^2}{2} (\ddot{\boldsymbol{u}}_i - \boldsymbol{g}) \otimes
\frac{\partial \rho_i}{\partial \boldsymbol{u}_l}$. -/
def inertialTangentNeighbor {d : ℕ} (Δt β₁ : ℝ)
    (uddot_i g dρ_nbr : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (β₁ * Δt ^ 2 / 2) • Matrix.vecMulVec (uddot_i - g) dρ_nbr

/-- Local scattered solid tangent block $\bar{\mathbb{K}}^i_{uu}$ at node `i`. -/
def localTangentUU {ι : Type*} {d : ℕ} [DecidableEq ι] (H : ι → Finset ι) (V : ι → ℝ)
    (Δt β₁ : ℝ) (Mi : Matrix (Fin d) (Fin d) ℝ)
    (Ml : ι → Matrix (Fin d) (Fin d) ℝ) (dT_self : Matrix (Fin d) (Fin d) ℝ)
    (dT_nbr : ι → Matrix (Fin d) (Fin d) ℝ) (i : ι) : Matrix (ι × Fin d) (ι × Fin d) ℝ :=
  fun r c ↦ if r.1 = i then
    V i * (if c.1 = i then (Mi - (β₁ * Δt ^ 2 / 2) • dT_self) r.2 c.2
      else if c.1 ∈ H i then (Ml c.1 - (β₁ * Δt ^ 2 / 2) • dT_nbr c.1) r.2 c.2 else 0)
  else 0

/-- Local scattered solid-pressure coupling block $\bar{\mathbb{K}}^i_{up}$ at node `i`. -/
def localTangentUP {ι : Type*} {d : ℕ} [DecidableEq ι] (H : ι → Finset ι) (V : ι → ℝ)
    (Δt β₃ : ℝ) (dTp_self : EuclideanSpace ℝ (Fin d))
    (dTp_nbr : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : Matrix (ι × Fin d) ι ℝ :=
  fun r c ↦ if r.1 = i then
    -(β₃ * Δt) * V i * (if c = i then dTp_self r.2 else if c ∈ H i then dTp_nbr c r.2 else 0)
  else 0

/-- Local scattered mass-displacement coupling block $\bar{\mathbb{K}}^i_{pu}$ at node `i`. -/
def localTangentPU {ι : Type*} {d : ℕ} [DecidableEq ι] (H : ι → Finset ι) (V : ι → ℝ)
    (Δt β₂ : ℝ) (dV_self : EuclideanSpace ℝ (Fin d))
    (dV_nbr : ι → EuclideanSpace ℝ (Fin d)) (i : ι) : Matrix ι (ι × Fin d) ℝ :=
  fun r c ↦ if r = i then
    (β₂ * Δt) * V i * (if c.1 = i then dV_self c.2
      else if c.1 ∈ H i then dV_nbr c.1 c.2 else 0)
  else 0

/-- Local scattered fluid tangent block $\bar{\mathbb{K}}^i_{pp}$ at node `i`. -/
def localTangentPP {ι : Type*} [DecidableEq ι] (H : ι → Finset ι) (V : ι → ℝ)
    (Δt β₃ : ℝ) (dQp_self : ℝ) (dQp_nbr : ι → ℝ) (i : ι) : Matrix ι ι ℝ :=
  fun r c ↦ if r = i then
    (β₃ * Δt) * V i * (if c = i then dQp_self else if c ∈ H i then dQp_nbr c else 0)
  else 0

/-- Global assembled solid tangent $\bar{\mathbb{K}}_{uu} =
\mathscr{A}_{i=1}^{\mathscr{P}} \bar{\mathbb{K}}^i_{uu}$. -/
def assembleGlobalTangentUU {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₁ : ℝ)
    (Mi : ι → Matrix (Fin d) (Fin d) ℝ) (Ml : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dT_self : ι → Matrix (Fin d) (Fin d) ℝ) (dT_nbr : ι → ι → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (ι × Fin d) (ι × Fin d) ℝ :=
  assembleMatrix fun i ↦ localTangentUU H V Δt β₁ (Mi i) (Ml i) (dT_self i) (dT_nbr i) i

/-- Global assembled solid-pressure coupling $\bar{\mathbb{K}}_{up} =
\mathscr{A}_{i=1}^{\mathscr{P}} \bar{\mathbb{K}}^i_{up}$. -/
def assembleGlobalTangentUP {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₃ : ℝ) (dTp_self : ι → EuclideanSpace ℝ (Fin d))
    (dTp_nbr : ι → ι → EuclideanSpace ℝ (Fin d)) : Matrix (ι × Fin d) ι ℝ :=
  assembleMatrix fun i ↦ localTangentUP H V Δt β₃ (dTp_self i) (dTp_nbr i) i

/-- Global assembled mass-displacement coupling $\bar{\mathbb{K}}_{pu} =
\mathscr{A}_{i=1}^{\mathscr{P}} \bar{\mathbb{K}}^i_{pu}$. -/
def assembleGlobalTangentPU {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₂ : ℝ) (dV_self : ι → EuclideanSpace ℝ (Fin d))
    (dV_nbr : ι → ι → EuclideanSpace ℝ (Fin d)) : Matrix ι (ι × Fin d) ℝ :=
  assembleMatrix fun i ↦ localTangentPU H V Δt β₂ (dV_self i) (dV_nbr i) i

/-- Global assembled fluid tangent $\bar{\mathbb{K}}_{pp} =
\mathscr{A}_{i=1}^{\mathscr{P}} \bar{\mathbb{K}}^i_{pp}$. -/
def assembleGlobalTangentPP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₃ : ℝ) (dQp_self : ι → ℝ) (dQp_nbr : ι → ι → ℝ) :
    Matrix ι ι ℝ :=
  assembleMatrix fun i ↦ localTangentPP H V Δt β₃ (dQp_self i) (dQp_nbr i) i

/-- Algorithm 1 explicit nested-loop tangent assembly over nodes $i \in \mathscr{P}$, neighbors
$j \in \mathcal{H}_i$, and inner neighbors $l \in \mathcal{H}_i$ (with the $j == l$ filter for
$\partial\vec{\mathcal{T}}_i / \partial p_l$). -/
def algorithm1AssembleTangents {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₁ β₂ β₃ : ℝ)
    (Mi : ι → Matrix (Fin d) (Fin d) ℝ) (Ml : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dT_self_bond : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dT_nbr_bond : ι → ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dTp_self_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dTp_nbr_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dV_self_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dV_nbr_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dQp_self_bond : ι → ι → ℝ) (dQp_nbr_bond : ι → ι → ι → ℝ) :
    Matrix (ι × Fin d) (ι × Fin d) ℝ × Matrix (ι × Fin d) ι ℝ ×
      Matrix ι (ι × Fin d) ℝ × Matrix ι ι ℝ :=
  ( assembleGlobalTangentUU H V Δt β₁ Mi Ml (fun i ↦ ∑ j ∈ H i, dT_self_bond i j)
      (fun i l ↦ ∑ j ∈ H i, dT_nbr_bond i j l),
    assembleGlobalTangentUP H V Δt β₃ (fun i ↦ ∑ j ∈ H i, dTp_self_bond i j)
      (fun i l ↦ ∑ j ∈ H i, if j = l then dTp_nbr_bond i j else 0),
    assembleGlobalTangentPU H V Δt β₂ (fun i ↦ ∑ j ∈ H i, dV_self_bond i j)
      (fun i l ↦ ∑ j ∈ H i, if j = l then dV_nbr_bond i j else 0),
    assembleGlobalTangentPP H V Δt β₃ (fun i ↦ ∑ j ∈ H i, dQp_self_bond i j)
      (fun i l ↦ ∑ j ∈ H i, dQp_nbr_bond i j l) )

/-- Algorithm 1 equivalence theorem: the nested `j ∈ H i`, `l ∈ H i` loop produces the exact same
four global tangent blocks as direct `assembleMatrix` assembly. -/
theorem algorithm1AssembleTangents_eq {ι : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
    (H : ι → Finset ι) (V : ι → ℝ) (Δt β₁ β₂ β₃ : ℝ)
    (Mi : ι → Matrix (Fin d) (Fin d) ℝ) (Ml : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dT_self_bond : ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dT_nbr_bond : ι → ι → ι → Matrix (Fin d) (Fin d) ℝ)
    (dTp_self_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dTp_nbr : ι → ι → EuclideanSpace ℝ (Fin d))
    (dV_self_bond : ι → ι → EuclideanSpace ℝ (Fin d))
    (dV_nbr : ι → ι → EuclideanSpace ℝ (Fin d))
    (dQp_self_bond : ι → ι → ℝ) (dQp_nbr_bond : ι → ι → ι → ℝ) :
    algorithm1AssembleTangents H V Δt β₁ β₂ β₃ Mi Ml dT_self_bond dT_nbr_bond dTp_self_bond
        dTp_nbr dV_self_bond dV_nbr dQp_self_bond dQp_nbr_bond =
      ( assembleGlobalTangentUU H V Δt β₁ Mi Ml (fun i ↦ ∑ j ∈ H i, dT_self_bond i j)
          (fun i l ↦ ∑ j ∈ H i, dT_nbr_bond i j l),
        assembleGlobalTangentUP H V Δt β₃ (fun i ↦ ∑ j ∈ H i, dTp_self_bond i j) dTp_nbr,
        assembleGlobalTangentPU H V Δt β₂ (fun i ↦ ∑ j ∈ H i, dV_self_bond i j) dV_nbr,
        assembleGlobalTangentPP H V Δt β₃ (fun i ↦ ∑ j ∈ H i, dQp_self_bond i j)
          (fun i l ↦ ∑ j ∈ H i, dQp_nbr_bond i j l) ) := by
  have hTp : ∀ i l, l ∈ H i → (∑ j ∈ H i, if j = l then dTp_nbr i j else 0) = dTp_nbr i l :=
    fun i l hl ↦ by simp [hl]
  have hV : ∀ i l, l ∈ H i → (∑ j ∈ H i, if j = l then dV_nbr i j else 0) = dV_nbr i l :=
    fun i l hl ↦ by simp [hl]
  dsimp only [algorithm1AssembleTangents]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp only [assembleGlobalTangentUP]
    congr 1; funext i; ext r c; simp only [localTangentUP]
    split_ifs with hr hci hcH
    · rfl
    · rw [hTp i c hcH]
    · rfl
    · rfl
  · simp only [assembleGlobalTangentPU]
    congr 1; funext i; ext r c; simp only [localTangentPU]
    split_ifs with hr hci hcH
    · rfl
    · rw [hV i c.1 hcH]
    · rfl
    · rfl

end Papers.arxiv_2103_12259

end
