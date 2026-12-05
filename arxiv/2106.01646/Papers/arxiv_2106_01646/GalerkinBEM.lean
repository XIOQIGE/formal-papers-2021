module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.InverseInequality
public import Papers.arxiv_2106_01646.PiecewiseConstApprox
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Space-Time Variational Formulation (``) and Galerkin BEM Error Estimates

This module formalizes Section 4 (`lines 952–982`) of Steinbach, Urzúa-Torres, and Zank
(`arXiv:2106.01646v1`) under standard Lean axioms, specializing every statement directly to
`modifiedHilbertForm`, `piecewiseConstSpaceSigma`, `PiecewiseConstApprox`, and
`InverseInequality`:

1. Unique solvability of the coercive space-time variational formulation (``):
   `\langle v, \mathcal{H}_T V w \rangle_\Sigma = \langle v, \mathcal{H}_T g \rangle_\Sigma`
   and equivalence with `V w = g`.
2. Discrete Galerkin boundary element formulation on any complete subspace
   `W_h \subset [H^{1/2}_{,0}(\Sigma)]'` and Céa's quasi-optimality estimate in the energy norm.
3. Energy-norm and `L^2(\Sigma)` a priori error estimates (``) for the conforming
   piecewise-constant ansatz space `S_h^0(\Sigma)` and `w \in H^s(\Sigma)` (`0 \le s \le 1`).
4. Concrete joint non-vacuity witness on `L = 1`, `T = 2` with `N_0 = N_L = 4`.

## Main declarations

* `Papers.arxiv_2106_01646.variationalRHS`,
  `Papers.arxiv_2106_01646.variationalSolution`,
  `Papers.arxiv_2106_01646.existsUnique_variationalSolution`,
  `Papers.arxiv_2106_01646.singleLayerEnergyCLE_variationalSolution`: unique solvability of
  `` and equivalence with `V w = g`.
* `Papers.arxiv_2106_01646.galerkinBEMSolution`,
  `Papers.arxiv_2106_01646.existsUnique_galerkinBEM`,
  `Papers.arxiv_2106_01646.galerkinBEM_cea_quasiOptimal`,
  `Papers.arxiv_2106_01646.galerkinBEM_cea_error`: discrete Galerkin BEM well-posedness and
  energy-norm Céa error bounds.
* `Papers.arxiv_2106_01646.galerkinBEMSolutionL2`,
  `Papers.arxiv_2106_01646.galerkinBEM_l2_error`: extracted `L^2(\Sigma)` discrete solution and
  a priori `L^2(\Sigma)` convergence estimate (``).
* `Papers.arxiv_2106_01646.concrete_galerkinBEM_witness`: non-vacuity witness on a non-trivial
  mesh.

## Source correspondence

* `paper.tex`, Section 4 (`lines 952–982`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Riesz Isometric Bridge and Continuous Variational Formulation (``) -/

section ContinuousVariational

/-- Riesz isometric isomorphism `[H^{1/2}_{,0}(\Sigma)]' \simeq_{li} H^{1/2}_{,0}(\Sigma)`. -/
def dualToRieszLinIso {T : ℝ} (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) ≃ₗᵢ[ℝ] HHalfRightZeroSigma hT where
  toLinearEquiv := (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm.toLinearEquiv
  norm_map' := (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm.norm_map

private def pullbackModifiedHilbertForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfRightZeroSigma hT →L[ℝ] HHalfRightZeroSigma hT →L[ℝ] ℝ :=
  (modifiedHilbertForm hL hT).bilinearComp
    (dualToRieszLinIso hT).symm.toContinuousLinearEquiv.toContinuousLinearMap
    (dualToRieszLinIso hT).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma isCoercive_pullbackModifiedHilbertForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsCoercive (pullbackModifiedHilbertForm hL hT) := by
  refine ⟨Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2,
    sin_sq_aimi_pos hL hT, fun u ↦ ?_⟩
  change _ * ‖u‖ * ‖u‖ ≤ modifiedHilbertForm hL hT ((dualToRieszLinIso hT).symm u)
    ((dualToRieszLinIso hT).symm u)
  rw [← (dualToRieszLinIso hT).symm.norm_map u, mul_assoc, ← sq]
  exact ellipticity_hv_unconditional hL hT ((dualToRieszLinIso hT).symm u)

/-- Right-hand side continuous linear functional
`v \mapsto \langle v, \mathcal{H}_T g \rangle_\Sigma` on `[H^{1/2}_{,0}(\Sigma)]'` for a Dirichlet
datum `g \in H^{1/2}_{0,}(\Sigma)`. -/
def variationalRHS {T : ℝ} (hT : 0 < T) (g : HHalfLeftZeroSigma hT) :
    StrongDual ℝ (StrongDual ℝ (HHalfRightZeroSigma hT)) :=
  NormedSpace.inclusionInDoubleDual ℝ (HHalfRightZeroSigma hT) (modifiedHilbertHHalf hT g)

/-- Definitional expansion of `variationalRHS`. -/
theorem variationalRHS_def {T : ℝ} (hT : 0 < T) (g : HHalfLeftZeroSigma hT) :
    variationalRHS hT g =
      NormedSpace.inclusionInDoubleDual ℝ (HHalfRightZeroSigma hT)
        (modifiedHilbertHHalf hT g) := by
  rfl

/-- Evaluation formula `variationalRHS hT g v = v (\mathcal{H}_T g)`. -/
@[simp]
theorem variationalRHS_apply {T : ℝ} (hT : 0 < T) (g : HHalfLeftZeroSigma hT)
    (v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    variationalRHS hT g v = v (modifiedHilbertHHalf hT g) := by
  rfl

private def pullbackRHS {T : ℝ} (hT : 0 < T) (g : HHalfLeftZeroSigma hT) :
    StrongDual ℝ (HHalfRightZeroSigma hT) :=
  (variationalRHS hT g).comp
    (dualToRieszLinIso hT).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Image of a subspace `W_h \le [H^{1/2}_{,0}(\Sigma)]'` in `H^{1/2}_{,0}(\Sigma)` under the
Riesz isomorphism `dualToRieszLinIso hT`. -/
def subspaceRieszMap {T : ℝ} (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) :
    Submodule ℝ (HHalfRightZeroSigma hT) :=
  W_h.map (dualToRieszLinIso hT).toLinearEquiv.toLinearMap

/-- Restricted linear isometry between `W_h` and `subspaceRieszMap hT W_h`. -/
def subspaceRieszIso {T : ℝ} (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) :
    W_h ≃ₗᵢ[ℝ] subspaceRieszMap hT W_h where
  toFun v := ⟨dualToRieszLinIso hT v.1, Submodule.mem_map_of_mem v.2⟩
  invFun u := ⟨(dualToRieszLinIso hT).symm u.1, by
    rcases u.2 with ⟨v, hv, hvu⟩; simpa [← hvu] using hv⟩
  map_add' _ _ := Subtype.ext ((dualToRieszLinIso hT).map_add _ _)
  map_smul' _ _ := Subtype.ext ((dualToRieszLinIso hT).map_smul _ _)
  left_inv v := Subtype.ext ((dualToRieszLinIso hT).symm_apply_apply v.1)
  right_inv u := Subtype.ext ((dualToRieszLinIso hT).apply_symm_apply u.1)
  norm_map' v := (dualToRieszLinIso hT).norm_map v.1

/-- Completeness of `subspaceRieszMap hT W_h` inherited from `W_h` via `dualToRieszLinIso`. -/
instance completeSpace_subspaceRieszMap {T : ℝ} (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h] :
    CompleteSpace (subspaceRieszMap hT W_h) :=
  (dualToRieszLinIso hT).completeSpace_map W_h

/-- Unique solution `w \in [H^{1/2}_{,0}(\Sigma)]'` of the coercive space-time variational
formulation (``, lines 952–958):
`a_{\mathcal{H}_T}(w, v) = \langle v, \mathcal{H}_T g \rangle_\Sigma` for all
`v \in [H^{1/2}_{,0}(\Sigma)]'`. -/
def variationalSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) : StrongDual ℝ (HHalfRightZeroSigma hT) :=
  (dualToRieszLinIso hT).symm
    ((isCoercive_pullbackModifiedHilbertForm hL hT).solutionOfFunctional (pullbackRHS hT g))

private lemma variationalSolution_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    variationalSolution hL hT g =
      (dualToRieszLinIso hT).symm
        ((isCoercive_pullbackModifiedHilbertForm hL hT).solutionOfFunctional (pullbackRHS hT g)) :=
  rfl

/-- Variational identity satisfied by `variationalSolution`. -/
theorem apply_variationalSolution_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) (v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    modifiedHilbertForm hL hT (variationalSolution hL hT g) v =
      v (modifiedHilbertHHalf hT g) := by
  have h1 := (isCoercive_pullbackModifiedHilbertForm hL hT).apply_solutionOfFunctional_eq
    (pullbackRHS hT g) (dualToRieszLinIso hT v)
  simpa only [variationalSolution_def, pullbackModifiedHilbertForm, pullbackRHS,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply, variationalRHS_apply] using h1

/-- Uniqueness characterization of `variationalSolution`. -/
theorem eq_variationalSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) {w : StrongDual ℝ (HHalfRightZeroSigma hT)}
    (hw : ∀ v : StrongDual ℝ (HHalfRightZeroSigma hT),
      modifiedHilbertForm hL hT w v = v (modifiedHilbertHHalf hT g)) :
    w = variationalSolution hL hT g := by
  have hu : dualToRieszLinIso hT w =
      (isCoercive_pullbackModifiedHilbertForm hL hT).solutionOfFunctional (pullbackRHS hT g) := by
    refine (isCoercive_pullbackModifiedHilbertForm hL hT).eq_solutionOfFunctional fun u ↦ ?_
    have h := hw ((dualToRieszLinIso hT).symm u)
    simpa only [pullbackModifiedHilbertForm, pullbackRHS, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
      variationalRHS_apply] using h
  rw [variationalSolution_def, ← hu, LinearIsometryEquiv.symm_apply_apply]

/-- **Unique solvability of the variational formulation (``)**: there exists a unique
`w \in [H^{1/2}_{,0}(\Sigma)]'` satisfying
`\langle v, \mathcal{H}_T V w \rangle_\Sigma = \langle v, \mathcal{H}_T g \rangle_\Sigma` for
all `v \in [H^{1/2}_{,0}(\Sigma)]'`. -/
theorem existsUnique_variationalSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    ∃! w : StrongDual ℝ (HHalfRightZeroSigma hT),
      ∀ v : StrongDual ℝ (HHalfRightZeroSigma hT),
        modifiedHilbertForm hL hT w v = v (modifiedHilbertHHalf hT g) :=
  ⟨variationalSolution hL hT g, apply_variationalSolution_eq hL hT g,
    fun _ hw ↦ eq_variationalSolution hL hT g hw⟩

/-- Operator equivalence: the variational solution satisfies `V w = g` in
`H^{1/2}_{0,}(\Sigma)`. -/
@[simp]
theorem singleLayerEnergyCLE_variationalSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    singleLayerEnergyCLE hL hT (variationalSolution hL hT g) = g := by
  let diff := modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT (variationalSolution hL hT g) - g)
  let v : StrongDual ℝ (HHalfRightZeroSigma hT) :=
    InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT) diff
  have hv0 : v diff = 0 := by
    have h1 := apply_variationalSolution_eq hL hT g v
    rw [modifiedHilbertForm_apply] at h1
    dsimp only [diff]
    rw [map_sub, map_sub, h1, sub_self]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
    norm_eq_zero] at hv0
  exact sub_eq_zero.mp ((modifiedHilbertHHalf hT).injective (by simpa [diff] using hv0))

/-- Closed-form identification `variationalSolution hL hT g = V^{-1} g`. -/
theorem variationalSolution_eq_singleLayerEnergyCLE_symm {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    variationalSolution hL hT g = (singleLayerEnergyCLE hL hT).symm g :=
  (singleLayerEnergyCLE hL hT).injective <| by
    rw [singleLayerEnergyCLE_variationalSolution, (singleLayerEnergyCLE hL hT).apply_symm_apply]

end ContinuousVariational

/-! ### 2. Discrete Galerkin BEM Formulation and Céa's Lemma -/

section DiscreteGalerkin

/-- Discrete Galerkin boundary element solution `w_h \in W_h` solving
`a_{\mathcal{H}_T}(w_h, v_h) = \langle v_h, \mathcal{H}_T g \rangle_\Sigma` for all
`v_h \in W_h`. -/
def galerkinBEMSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT) : W_h :=
  (subspaceRieszIso hT W_h).symm
    ((isCoercive_pullbackModifiedHilbertForm hL hT).galerkinSolution
      (subspaceRieszMap hT W_h) (pullbackRHS hT g))

private lemma galerkinBEMSolution_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT) :
    galerkinBEMSolution hL hT W_h g =
      (subspaceRieszIso hT W_h).symm
        ((isCoercive_pullbackModifiedHilbertForm hL hT).galerkinSolution
          (subspaceRieszMap hT W_h) (pullbackRHS hT g)) :=
  rfl

/-- Discrete variational identity satisfied by `galerkinBEMSolution`. -/
theorem apply_galerkinBEMSolution_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT)
    {v_h : StrongDual ℝ (HHalfRightZeroSigma hT)} (hv : v_h ∈ W_h) :
    modifiedHilbertForm hL hT (galerkinBEMSolution hL hT W_h g) v_h =
      v_h (modifiedHilbertHHalf hT g) := by
  have hmem : dualToRieszLinIso hT v_h ∈ subspaceRieszMap hT W_h :=
    Submodule.mem_map_of_mem hv
  have h1 := (isCoercive_pullbackModifiedHilbertForm hL hT).apply_galerkinSolution_eq
    (subspaceRieszMap hT W_h) (pullbackRHS hT g) hmem
  have hcoe : ((galerkinBEMSolution hL hT W_h g : W_h) :
      StrongDual ℝ (HHalfRightZeroSigma hT)) =
      (dualToRieszLinIso hT).symm
        (((isCoercive_pullbackModifiedHilbertForm hL hT).galerkinSolution
          (subspaceRieszMap hT W_h) (pullbackRHS hT g) : subspaceRieszMap hT W_h) :
          HHalfRightZeroSigma hT) := rfl
  rw [hcoe]
  simpa only [pullbackModifiedHilbertForm, pullbackRHS, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    variationalRHS_apply] using h1

/-- Uniqueness characterization of `galerkinBEMSolution` inside `W_h`. -/
theorem eq_galerkinBEMSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT) {w_h : W_h}
    (hw : ∀ v_h ∈ W_h, modifiedHilbertForm hL hT w_h v_h = v_h (modifiedHilbertHHalf hT g)) :
    w_h = galerkinBEMSolution hL hT W_h g := by
  have hu : subspaceRieszIso hT W_h w_h =
      (isCoercive_pullbackModifiedHilbertForm hL hT).galerkinSolution
        (subspaceRieszMap hT W_h) (pullbackRHS hT g) := by
    refine (isCoercive_pullbackModifiedHilbertForm hL hT).eq_galerkinSolution
      (subspaceRieszMap hT W_h) ?_
    rintro u ⟨v_h, hv, rfl⟩
    change modifiedHilbertForm hL hT ((dualToRieszLinIso hT).symm (dualToRieszLinIso hT w_h))
        ((dualToRieszLinIso hT).symm (dualToRieszLinIso hT v_h)) =
      (dualToRieszLinIso hT).symm (dualToRieszLinIso hT v_h) (modifiedHilbertHHalf hT g)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hw v_h hv
  rw [galerkinBEMSolution_def, ← hu, LinearIsometryEquiv.symm_apply_apply]

/-- Unique solvability of the discrete space-time Galerkin BEM problem in a complete subspace
`W_h \subset [H^{1/2}_{,0}(\Sigma)]'` (Section 4, lines 964–970). -/
theorem existsUnique_galerkinBEM {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT) :
    ∃! w_h : StrongDual ℝ (HHalfRightZeroSigma hT),
      w_h ∈ W_h ∧ ∀ v_h ∈ W_h,
        modifiedHilbertForm hL hT w_h v_h = v_h (modifiedHilbertHHalf hT g) :=
  ⟨galerkinBEMSolution hL hT W_h g,
    ⟨(galerkinBEMSolution hL hT W_h g).2, fun _ hv ↦ apply_galerkinBEMSolution_eq hL hT W_h g hv⟩,
    fun v ⟨hvW, hv⟩ ↦
      congr_arg Subtype.val (eq_galerkinBEMSolution hL hT W_h g (w_h := ⟨v, hvW⟩) hv)⟩

/-- **Céa's quasi-optimality lemma for `modifiedHilbertForm`**:
`‖w - w_h‖_{[H^{1/2}_{,0}(\Sigma)]'} \le \sin^{-2}(\pi / (2(n + 1))) \, \mathrm{dist}(w, W_h)`. -/
theorem galerkinBEM_cea_quasiOptimal {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (W_h : Submodule ℝ (StrongDual ℝ (HHalfRightZeroSigma hT))) [CompleteSpace W_h]
    (g : HHalfLeftZeroSigma hT) :
    ‖variationalSolution hL hT g -
        (galerkinBEMSolution hL hT W_h g : StrongDual ℝ (HHalfRightZeroSigma hT))‖ ≤
      (Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)⁻¹ *
        Metric.infDist (variationalSolution hL hT g)
          (W_h : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) := by
  let e := dualToRieszLinIso hT
  let hB' := isCoercive_pullbackModifiedHilbertForm hL hT
  let W_h' := subspaceRieszMap hT W_h
  let α : ℝ := Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2
  have hα : 0 < α := sin_sq_aimi_pos hL hT
  have hproj :
      e (galerkinBEMSolution hL hT W_h g : StrongDual ℝ (HHalfRightZeroSigma hT)) =
        hB'.galerkinProjector W_h' (e (variationalSolution hL hT g)) := by
    have hcoe : ((galerkinBEMSolution hL hT W_h g : W_h) :
        StrongDual ℝ (HHalfRightZeroSigma hT)) =
        e.symm ((hB'.galerkinSolution W_h' (pullbackRHS hT g) : W_h') :
          HHalfRightZeroSigma hT) := rfl
    have hew : e (variationalSolution hL hT g) =
        hB'.solutionOfFunctional (pullbackRHS hT g) := by
      rw [variationalSolution_def, e.apply_symm_apply]
    rw [hcoe, e.apply_symm_apply, hB'.coe_galerkinSolution_eq_galerkinProjector W_h', ← hew]
  have hcoer' : ∀ u : HHalfRightZeroSigma hT,
      α * ‖u‖ ^ 2 ≤ pullbackModifiedHilbertForm hL hT u u := fun u ↦ by
    change α * ‖u‖ ^ 2 ≤ modifiedHilbertForm hL hT (e.symm u) (e.symm u)
    rw [← e.symm.norm_map u]
    exact ellipticity_hv_unconditional hL hT (e.symm u)
  have hbdd' : ∀ x y : HHalfRightZeroSigma hT,
      |pullbackModifiedHilbertForm hL hT x y| ≤ 1 * ‖x‖ * ‖y‖ := fun x y ↦ by
    change |modifiedHilbertForm hL hT (e.symm x) (e.symm y)| ≤ 1 * ‖x‖ * ‖y‖
    rw [one_mul, mul_comm ‖x‖ ‖y‖, ← e.symm.norm_map x, ← e.symm.norm_map y]
    exact abs_modifiedHilbertForm_le hL hT (e.symm x) (e.symm y)
  have hinfDist : Metric.infDist (e (variationalSolution hL hT g))
      (W_h' : Set (HHalfRightZeroSigma hT)) =
      Metric.infDist (variationalSolution hL hT g)
        (W_h : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) := by
    have hset : (W_h' : Set (HHalfRightZeroSigma hT)) = e '' (W_h : Set _) := rfl
    rw [hset, Metric.infDist_image e.isometry]
  have hnorm_eq :
      ‖variationalSolution hL hT g -
          (galerkinBEMSolution hL hT W_h g : StrongDual ℝ (HHalfRightZeroSigma hT))‖ =
        ‖e (variationalSolution hL hT g) -
          hB'.galerkinProjector W_h' (e (variationalSolution hL hT g))‖ := by
    rw [← e.norm_map, e.map_sub, hproj]
  rw [hnorm_eq, ← one_div]
  calc ‖e (variationalSolution hL hT g) -
          hB'.galerkinProjector W_h' (e (variationalSolution hL hT g))‖
      ≤ (1 / α) * Metric.infDist (e (variationalSolution hL hT g))
          (W_h' : Set (HHalfRightZeroSigma hT)) :=
        hB'.norm_sub_galerkinProjector_le_mul_infDist_of_bound W_h' hα hcoer' zero_le_one hbdd' _
    _ = (1 / α) * Metric.infDist (variationalSolution hL hT g)
          (W_h : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) := by
        rw [hinfDist]

/-- **Energy-norm a priori error estimate (`paper.tex:971–977`)**: for `W_h = S_h^0(\Sigma)` and
exact solution `w \in H^s(\Sigma)` (`0 \le s \le 1`),
`‖w - w_h‖_{[H^{1/2}_{,0}(\Sigma)]'} \le (4 / \sin^2(\pi / (2(n + 1)))) h^{s + 1/2}
‖w‖_{H^s(\Sigma)}`. -/
theorem galerkinBEM_cea_error {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (g : HHalfLeftZeroSigma hT) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (w_reg : HsSigma hT s hs)
    (hw : variationalSolution hL hT g = l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w_reg)) :
    ‖variationalSolution hL hT g -
        (galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g :
          StrongDual ℝ (HHalfRightZeroSigma hT))‖ ≤
      (4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
        (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
          (s + 1 / 2 : ℝ) *
        ‖w_reg‖ := by
  have hcea := galerkinBEM_cea_quasiOptimal hL hT (piecewiseConstSpaceSigma hT M₀ ML) g
  have hinf := infDist_piecewiseConstSpaceSigma_le_of_hs hT M₀ ML hs hs1 w_reg
  rw [← hw] at hinf
  have hsin : 0 < Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 :=
    sin_sq_aimi_pos hL hT
  calc ‖variationalSolution hL hT g -
          (galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g :
            StrongDual ℝ (HHalfRightZeroSigma hT))‖
      ≤ (Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)⁻¹ *
          Metric.infDist (variationalSolution hL hT g)
            (piecewiseConstSpaceSigma hT M₀ ML : Set (StrongDual ℝ (HHalfRightZeroSigma hT))) :=
        hcea
    _ ≤ (Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)⁻¹ *
          (4 * (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
            (s + 1 / 2 : ℝ) * ‖w_reg‖) :=
        mul_le_mul_of_nonneg_left hinf (inv_nonneg.mpr hsin.le)
    _ = (4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
          (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^
            (s + 1 / 2 : ℝ) * ‖w_reg‖ := by ring

end DiscreteGalerkin

/-! ### 3. `L^2(\Sigma)` Solution Extraction and A Priori Error Estimate (``) -/

section L2Convergence

/-- Identification of `piecewiseConstSpaceSigma` as the image of `piecewiseConstSubmoduleSigmaL2`
under `l2ToHHalfRightZeroSigmaDual`. -/
theorem piecewiseConstSpaceSigma_eq_map {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    piecewiseConstSpaceSigma hT M₀ ML =
      (piecewiseConstSubmoduleSigmaL2 hT M₀ ML).map
        (l2ToHHalfRightZeroSigmaDual hT).toLinearMap := by
  rw [piecewiseConstSubmoduleSigmaL2_def, Submodule.map_span, ← Set.range_comp,
    piecewiseConstSpaceSigma_def,
    show (⇑(l2ToHHalfRightZeroSigmaDual hT).toLinearMap ∘ piecewiseConstBasisSigmaL2 hT M₀ ML) =
      piecewiseConstBasisDual hT M₀ ML from
      funext fun k ↦ (piecewiseConstBasisDual_def hT M₀ ML k).symm]

/-- Linear equivalence between `S_h^0(\Sigma) \subset L^2(\Sigma)` and its dual image
`S_h^0(\Sigma) \subset [H^{1/2}_{,0}(\Sigma)]'`. -/
def piecewiseConstSubmoduleL2EquivDual {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    piecewiseConstSubmoduleSigmaL2 hT M₀ ML ≃ₗ[ℝ] piecewiseConstSpaceSigma hT M₀ ML :=
  ((piecewiseConstSubmoduleSigmaL2 hT M₀ ML).equivMapOfInjective
    (l2ToHHalfRightZeroSigmaDual hT).toLinearMap
    (l2ToHHalfRightZeroSigmaDual_injective hT)).trans
    (LinearEquiv.ofEq _ _ (piecewiseConstSpaceSigma_eq_map hT M₀ ML).symm)

/-- Canonical `L^2(\Sigma)` representative `w_h \in S_h^0(\Sigma)` of the discrete Galerkin BEM
solution. -/
def galerkinBEMSolutionL2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (g : HHalfLeftZeroSigma hT) : L2Sigma T :=
  ((piecewiseConstSubmoduleL2EquivDual hT M₀ ML).symm
    (galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g) :
    piecewiseConstSubmoduleSigmaL2 hT M₀ ML)

/-- The extracted discrete solution `galerkinBEMSolutionL2` lies in `S_h^0(\Sigma) \subset
L^2(\Sigma)`. -/
theorem galerkinBEMSolutionL2_mem {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (g : HHalfLeftZeroSigma hT) :
    galerkinBEMSolutionL2 hL hT M₀ ML g ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML :=
  SetLike.coe_mem _

/-- Embedding `galerkinBEMSolutionL2` into `[H^{1/2}_{,0}(\Sigma)]'` recovers
`galerkinBEMSolution`. -/
@[simp]
theorem l2ToHHalfRightZeroSigmaDual_galerkinBEMSolutionL2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (g : HHalfLeftZeroSigma hT) :
    l2ToHHalfRightZeroSigmaDual hT (galerkinBEMSolutionL2 hL hT M₀ ML g) =
      (galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g :
        StrongDual ℝ (HHalfRightZeroSigma hT)) := by
  have h1 : (piecewiseConstSubmoduleL2EquivDual hT M₀ ML
      ((piecewiseConstSubmoduleL2EquivDual hT M₀ ML).symm
        (galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g)) :
      StrongDual ℝ (HHalfRightZeroSigma hT)) =
      galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML) g :=
    congr_arg Subtype.val ((piecewiseConstSubmoduleL2EquivDual hT M₀ ML).apply_symm_apply _)
  exact h1

/-- **`L^2(\Sigma)` a priori error estimate (``, lines 978–982)**: for a
globally quasi-uniform mesh pair `(M₀, M_L)` with constant `c_{\mathrm{qu}} > 0` and maximal mesh
size `h = \max(h_0, h_L)`, if `w \in H^s(\Sigma)` for some `s \in [0, 1]`, then
`‖w - w_h‖_{L^2(\Sigma)} \le c \, h^s \, ‖w‖_{H^s(\Sigma)}` with explicit constant
`c = 2 + \sqrt{8 / c_{\mathrm{qu}}} (4 + 4 / \sin^2(\pi / (2(n + 1))))`. -/
theorem galerkinBEM_l2_error {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {c_qu : ℝ}
    (hq : IsQuasiUniformSigmaMesh hT M₀ ML c_qu) (g : HHalfLeftZeroSigma hT)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (w_reg : HsSigma hT s hs)
    (hw : variationalSolution hL hT g = l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w_reg)) :
    ‖HsSigma.coeL2 w_reg - galerkinBEMSolutionL2 hL hT M₀ ML g‖ ≤
      (2 + Real.sqrt (8 / c_qu) *
        (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)) *
        (max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))) ^ s *
        ‖w_reg‖ := by
  let w : L2Sigma T := HsSigma.coeL2 w_reg
  let w_h : L2Sigma T := galerkinBEMSolutionL2 hL hT M₀ ML g
  let pi_h_w : L2Sigma T := l2ProjPiecewiseConstSigma hT M₀ ML w
  let h : ℝ := max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))
  have hh : 0 < h := lt_of_lt_of_le (M₀.maxMeshSize_pos (M₀.numElem_pos hT)) (le_max_left _ _)
  have hc_inv : 0 ≤ Real.sqrt (8 / c_qu) := Real.sqrt_nonneg _
  have hl2_interp : ‖w - pi_h_w‖ ≤ 2 * h ^ s * ‖w_reg‖ :=
    norm_sub_l2ProjPiecewiseConstSigma_le_of_hs hT M₀ ML hs hs1 w_reg
  have hdual_interp : ‖l2ToHHalfRightZeroSigmaDual hT (w - pi_h_w)‖ ≤
      4 * h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ :=
    norm_dual_sub_l2ProjPiecewiseConstSigma_le_of_hs hT M₀ ML hs hs1 w_reg
  have hdual_err : ‖l2ToHHalfRightZeroSigmaDual hT (w - w_h)‖ ≤
      (4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
        h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ := by
    rw [map_sub, ← hw, l2ToHHalfRightZeroSigmaDual_galerkinBEMSolutionL2]
    exact galerkinBEM_cea_error hL hT M₀ ML g hs hs1 w_reg hw
  have hdiff_mem : pi_h_w - w_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML :=
    Submodule.sub_mem _ (l2ProjPiecewiseConstSigma_mem hT M₀ ML w)
      (galerkinBEMSolutionL2_mem hL hT M₀ ML g)
  have hdual_diff : ‖l2ToHHalfRightZeroSigmaDual hT (pi_h_w - w_h)‖ ≤
      (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
        h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ := by
    have hsub : l2ToHHalfRightZeroSigmaDual hT (pi_h_w - w_h) =
        l2ToHHalfRightZeroSigmaDual hT (w - w_h) - l2ToHHalfRightZeroSigmaDual hT (w - pi_h_w) := by
      rw [← map_sub, sub_sub_sub_cancel_left]
    rw [hsub]
    calc ‖l2ToHHalfRightZeroSigmaDual hT (w - w_h) - l2ToHHalfRightZeroSigmaDual hT (w - pi_h_w)‖
        ≤ ‖l2ToHHalfRightZeroSigmaDual hT (w - w_h)‖ +
            ‖l2ToHHalfRightZeroSigmaDual hT (w - pi_h_w)‖ := norm_sub_le _ _
      _ ≤ (4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
            h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ + 4 * h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ :=
          add_le_add hdual_err hdual_interp
      _ = (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
            h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖ := by ring
  have hl2_disc : ‖pi_h_w - w_h‖ ≤
      Real.sqrt (8 / c_qu) *
        (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
        h ^ s * ‖w_reg‖ := by
    calc ‖pi_h_w - w_h‖
        ≤ Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) *
            ‖l2ToHHalfRightZeroSigmaDual hT (pi_h_w - w_h)‖ :=
          inverse_ineq_piecewiseConstSubmoduleSigmaL2 hT M₀ ML hq hdiff_mem
      _ ≤ Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) *
            ((4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
              h ^ (s + 1 / 2 : ℝ) * ‖w_reg‖) :=
          mul_le_mul_of_nonneg_left hdual_diff (mul_nonneg hc_inv (Real.rpow_nonneg hh.le _))
      _ = Real.sqrt (8 / c_qu) *
            (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
            (h ^ (-(1 / 2 : ℝ)) * h ^ (s + 1 / 2 : ℝ)) * ‖w_reg‖ := by ring
      _ = Real.sqrt (8 / c_qu) *
            (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
            h ^ s * ‖w_reg‖ := by
          rw [← Real.rpow_add hh, show -(1 / 2 : ℝ) + (s + 1 / 2 : ℝ) = s by ring]
  calc ‖w - w_h‖
      = ‖(w - pi_h_w) + (pi_h_w - w_h)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - pi_h_w‖ + ‖pi_h_w - w_h‖ := norm_add_le _ _
    _ ≤ 2 * h ^ s * ‖w_reg‖ +
          Real.sqrt (8 / c_qu) *
            (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2) *
            h ^ s * ‖w_reg‖ := add_le_add hl2_interp hl2_disc
    _ = (2 + Real.sqrt (8 / c_qu) *
          (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)) *
          h ^ s * ‖w_reg‖ := by ring

/-- Concrete joint non-vacuity witness for the Section 4 variational and Galerkin BEM results on
`L = 1`, `T = 2` (`n = 2`, `\sin^2(\pi / 6) = 1 / 4`), with uniform 4-element meshes (`h = 1 / 2`,
`c_{\mathrm{qu}} = 1`) and a nonzero `H^1(\Sigma)` solution `w`. -/
theorem concrete_galerkinBEM_witness :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hT : (0 : ℝ) < 2 := by norm_num
    let M := uniformTimeMesh hT 4 (by norm_num)
    let w₀ : HsInterval hT 1 zero_le_one :=
      h1IntervalEquivHsOne hT (h1IntervalOfConstAddVolterraL2 hT 1 0)
    let w_reg : HsSigma hT 1 zero_le_one := WithLp.toLp 2 (w₀, 0)
    let g : HHalfLeftZeroSigma hT :=
      singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w_reg))
    0 < ‖w_reg‖ ∧
      variationalSolution hL hT g = l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w_reg) ∧
      ‖HsSigma.coeL2 w_reg - galerkinBEMSolutionL2 hL hT M M g‖ ≤
        (2 + Real.sqrt 8 * 20) * (1 / 2 : ℝ) * ‖w_reg‖ := by
  intro hL hT M w₀ w_reg g
  have hw₀_val : w₀.val = constInterval hT 1 := by
    simp only [w₀, h1IntervalEquivHsOne_val, value_h1IntervalOfConstAddVolterraL2, map_zero,
      add_zero]
  have hw_norm : 0 < ‖w_reg‖ := by
    have hpos : 0 < ‖w₀.val‖ := by
      rw [hw₀_val, norm_constInterval hT 1, abs_one, one_mul]
      exact Real.sqrt_pos.mpr hT
    have hle : ‖w₀.val‖ ≤ ‖w_reg‖ := by
      calc ‖w₀.val‖ ≤ ‖w₀‖ := w₀.norm_coeL2_le
        _ ≤ Real.sqrt (‖w₀‖ ^ 2 + ‖(0 : HsInterval hT 1 zero_le_one)‖ ^ 2) := by
          rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
        _ = ‖w_reg‖ := (WithLp.prod_norm_eq_of_L2 w_reg).symm
    exact hpos.trans_le hle
  have hsol :
      variationalSolution hL hT g = l2ToHHalfRightZeroSigmaDual hT (HsSigma.coeL2 w_reg) := by
    rw [variationalSolution_eq_singleLayerEnergyCLE_symm]
    exact (singleLayerEnergyCLE hL hT).symm_apply_apply _
  have herr := galerkinBEM_l2_error hL hT M M (isQuasiUniformSigmaMesh_uniform hT 4 (by norm_num))
    g zero_le_one le_rfl w_reg hsol
  have hn2 : numTimeSlices 2 1 = 2 := by rw [numTimeSlices_def]; norm_num
  have hsin : Real.sin (Real.pi / (2 * ((numTimeSlices 2 1 : ℝ) + 1))) ^ 2 = 1 / 4 := by
    rw [hn2]
    norm_num [show Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 by push_cast; ring]
  have hmax : max (M.maxMeshSize (M.numElem_pos hT)) (M.maxMeshSize (M.numElem_pos hT)) =
      (1 / 2 : ℝ) := by
    simp only [M, uniformTimeMesh_maxMeshSize, max_self]
    norm_num
  rw [hsin, hmax, Real.rpow_one] at herr
  have hnum : (2 + Real.sqrt (8 / 1) * (4 + 4 / (1 / 4 : ℝ))) = 2 + Real.sqrt 8 * 20 := by
    rw [div_one]; norm_num
  rw [hnum] at herr
  exact ⟨hw_norm, hsol, herr⟩

end L2Convergence

end Papers.arxiv_2106_01646
