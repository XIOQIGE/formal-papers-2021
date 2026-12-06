module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannah Scanlon and John Gemmer, "Epidemic Conditions with Temporary Link Deactivation on a
Network SIR Disease Model", arXiv:2107.10940 (v1, 2021-07-22), https://arxiv.org/abs/2107.10940.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_10940.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Adaptive Network SIR 14-ODE System: Conservation Laws, Well-Posedness, and Structural Properties

Formalization of the qualitative ODE analysis for the 14-compartment adaptive network SIR system
from Section 2.3 and Section 3.3 of Hannah Scanlon and John Gemmer,
*Epidemic Conditions with Temporary Link Deactivation on a Network SIR Disease Model*
(`main.tex`, `arXiv:2107.10940v1`).

## Main declarations

- **Conservation laws**:
  - `Papers.arxiv_2107_10940.totalNodes_unclosedVectorField_eq_zero`,
    `Papers.arxiv_2107_10940.totalNodes_vectorField_eq_zero`,
    `Papers.arxiv_2107_10940.totalNodes_cutoffVectorField_eq_zero`,
    `Papers.arxiv_2107_10940.totalEdges_unclosedVectorField_eq_zero`,
    `Papers.arxiv_2107_10940.totalEdges_vectorField_eq_zero`,
    `Papers.arxiv_2107_10940.totalEdges_cutoffVectorField_eq_zero`.
  - `Papers.arxiv_2107_10940.totalActiveEdges_unclosedVectorField_eq`,
    `Papers.arxiv_2107_10940.totalActiveEdges_vectorField_eq`,
    `Papers.arxiv_2107_10940.totalDeactivatedEdges_unclosedVectorField_eq`,
    `Papers.arxiv_2107_10940.totalDeactivatedEdges_vectorField_eq`.
  - `Papers.arxiv_2107_10940.totalNodes_eq_const_along_vectorField`,
    `Papers.arxiv_2107_10940.totalEdges_eq_const_along_vectorField`,
    `Papers.arxiv_2107_10940.totalNodes_eq_const_along_cutoffVectorField`,
    `Papers.arxiv_2107_10940.totalEdges_eq_const_along_cutoffVectorField`
    (plus `_within` variants on arbitrary `Set.OrdConnected` intervals).
- **Smoothness and maximal ODE well-posedness on `posS = {S > 0}`**:
  - `Papers.arxiv_2107_10940.contDiffOn_momentClosure_posS`,
    `Papers.arxiv_2107_10940.contDiffOn_vectorField_posS`,
    `Papers.arxiv_2107_10940.exists_maximalSolution_posS`,
    `Papers.arxiv_2107_10940.eqOn_Ici_solution_posS`,
    `Papers.arxiv_2107_10940.exists_maximalSolution_simInitState`,
    `Papers.arxiv_2107_10940.exists_maximalSolution_initState`.
- **First and second coordinate derivatives along solutions**:
  - `Papers.arxiv_2107_10940.hasDerivAt_coord_of_solution`,
    `Papers.arxiv_2107_10940.deriv_coord_of_solution`,
    `Papers.arxiv_2107_10940.hasDerivAt_deriv_S_of_solution`,
    `Papers.arxiv_2107_10940.deriv_deriv_S_of_solution`,
    `Papers.arxiv_2107_10940.hasDerivAt_deriv_I_of_solution`,
    `Papers.arxiv_2107_10940.deriv_deriv_I_of_solution`,
    `Papers.arxiv_2107_10940.hasDerivAt_deriv_R_of_solution`,
    `Papers.arxiv_2107_10940.deriv_deriv_R_of_solution`,
    `Papers.arxiv_2107_10940.secondDeriv_S_add_secondDeriv_I_eq`,
    `Papers.arxiv_2107_10940.not_pos_secondDeriv_S_and_I`.
- **Qualitative structural properties**:
  - `Papers.arxiv_2107_10940.IsDiseaseFreeEquilibrium`,
    `Papers.arxiv_2107_10940.vectorField_eq_zero_of_diseaseFree`,
    `Papers.arxiv_2107_10940.isDiseaseFreeEquilibrium_iff_vanishing`,
    `Papers.arxiv_2107_10940.const_solution_of_diseaseFree`.
  - `Papers.arxiv_2107_10940.vectorField_deactivated_eq_zero_of_p_eq_zero`,
    `Papers.arxiv_2107_10940.deactivatedEdges_eq_zero_of_p_eq_zero_within`,
    `Papers.arxiv_2107_10940.deactivatedEdges_eq_zero_of_p_eq_zero`.
  - `Papers.arxiv_2107_10940.antitoneOn_S_of_solution`,
    `Papers.arxiv_2107_10940.S_le_of_solution`,
    `Papers.arxiv_2107_10940.monotoneOn_R_of_solution`,
    `Papers.arxiv_2107_10940.R_le_of_solution`,
    `Papers.arxiv_2107_10940.cumulative_infections_eq_of_solution`,
    `Papers.arxiv_2107_10940.ending_R_eq_cumulative_infections`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.3, Equations (10) and (11) (`lines 305–335`):
  exact node and edge conservation laws, smoothness on `{S > 0}`, maximal local existence,
  forward uniqueness, disease-free equilibrium manifold, and zero-deactivation invariance.
- Section 3.2 & Section 3.3 (`lines 384, 445, 451, 460, 462`):
  first and second derivatives of `S`, `I`, `R`, the identity
  $\ddot{S} + \ddot{I} = -\gamma\dot{I}$, monotonicity of `S` and `R`, and cumulative infection
  identity $R(t_f) = S(0) + I(0) - S(t_f)$.

## Formalization Notes

- **Section 3.3 (`line 462`, Region IV second-derivative signs)**: The text describes Region IV
  as satisfying $\dot{I}(0) > 0$, $\ddot{S}(0) > 0$, and $\ddot{I}(0) > 0$. By
  `secondDeriv_S_add_secondDeriv_I_eq` ($\ddot{S} + \ddot{I} = -\gamma \dot{I}$), whenever
  $\gamma > 0$ and $\dot{I}(t) > 0$ it is impossible for $\ddot{S}(t)$ and $\ddot{I}(t)$ to
  both be positive (`not_pos_secondDeriv_S_and_I`).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_10940

/-! ### 1. Exact Conservation Laws for the 14-ODE System -/

section ConservationLaws

/-- Pointwise node conservation for any triple-link closure: the total node drift vanishes
identically (`Ṡ + İ + Ṙ = 0`). -/
theorem totalNodes_unclosedVectorField_eq_zero (P : Params) (T : TripleLinks) (x : State) :
    totalNodes (unclosedVectorField P T x) = 0 := by
  rw [totalNodes_def]
  simp only [unclosedVectorField_S, unclosedVectorField_I, unclosedVectorField_R]
  ring

/-- Pointwise node conservation for the moment-closed 14-ODE vector field. -/
@[simp]
theorem totalNodes_vectorField_eq_zero (P : Params) (x : State) :
    totalNodes (vectorField P x) = 0 := by
  rw [vectorField_def, totalNodes_unclosedVectorField_eq_zero]

/-- Pointwise node conservation for the cutoff-regularized 14-ODE vector field. -/
@[simp]
theorem totalNodes_cutoffVectorField_eq_zero (ε : ℝ) (P : Params) (x : State) :
    totalNodes (cutoffVectorField ε P x) = 0 := by
  rw [cutoffVectorField_def, totalNodes_unclosedVectorField_eq_zero]

/-- Active edge exchange identity for any triple-link closure: total active edges change only
by deactivation at rate `p [SI]` and reconnection at rate `r ([\widehat{SR}] + [\widehat{RR}])`. -/
theorem totalActiveEdges_unclosedVectorField_eq (P : Params) (T : TripleLinks) (x : State) :
    totalActiveEdges (unclosedVectorField P T x) = -P.p * x .SI + P.r * (x .dSR + x .dRR) := by
  rw [totalActiveEdges_def]
  simp only [unclosedVectorField_SS, unclosedVectorField_SI, unclosedVectorField_SR,
    unclosedVectorField_II, unclosedVectorField_IR, unclosedVectorField_RR]
  ring

/-- Active edge exchange identity for the moment-closed 14-ODE vector field. -/
@[simp]
theorem totalActiveEdges_vectorField_eq (P : Params) (x : State) :
    totalActiveEdges (vectorField P x) = -P.p * x .SI + P.r * (x .dSR + x .dRR) := by
  rw [vectorField_def, totalActiveEdges_unclosedVectorField_eq]

/-- Active edge exchange identity for the cutoff-regularized 14-ODE vector field. -/
@[simp]
theorem totalActiveEdges_cutoffVectorField_eq (ε : ℝ) (P : Params) (x : State) :
    totalActiveEdges (cutoffVectorField ε P x) = -P.p * x .SI + P.r * (x .dSR + x .dRR) := by
  rw [cutoffVectorField_def, totalActiveEdges_unclosedVectorField_eq]

/-- Deactivated edge exchange identity for any triple-link closure, opposite in sign to the
active edge drift. -/
theorem totalDeactivatedEdges_unclosedVectorField_eq (P : Params) (T : TripleLinks) (x : State) :
    totalDeactivatedEdges (unclosedVectorField P T x) =
      P.p * x .SI - P.r * (x .dSR + x .dRR) := by
  rw [totalDeactivatedEdges_def]
  simp only [unclosedVectorField_dSI, unclosedVectorField_dSR, unclosedVectorField_dII,
    unclosedVectorField_dIR, unclosedVectorField_dRR]
  ring

/-- Deactivated edge exchange identity for the moment-closed 14-ODE vector field. -/
@[simp]
theorem totalDeactivatedEdges_vectorField_eq (P : Params) (x : State) :
    totalDeactivatedEdges (vectorField P x) = P.p * x .SI - P.r * (x .dSR + x .dRR) := by
  rw [vectorField_def, totalDeactivatedEdges_unclosedVectorField_eq]

/-- Deactivated edge exchange identity for the cutoff-regularized 14-ODE vector field. -/
@[simp]
theorem totalDeactivatedEdges_cutoffVectorField_eq (ε : ℝ) (P : Params) (x : State) :
    totalDeactivatedEdges (cutoffVectorField ε P x) = P.p * x .SI - P.r * (x .dSR + x .dRR) := by
  rw [cutoffVectorField_def, totalDeactivatedEdges_unclosedVectorField_eq]

/-- Pointwise total edge conservation for any triple-link closure: active and deactivated edge
drifts sum identically to `0`. -/
theorem totalEdges_unclosedVectorField_eq_zero (P : Params) (T : TripleLinks) (x : State) :
    totalEdges (unclosedVectorField P T x) = 0 := by
  rw [totalEdges_def, totalActiveEdges_unclosedVectorField_eq,
    totalDeactivatedEdges_unclosedVectorField_eq]
  ring

/-- Pointwise total edge conservation for the moment-closed 14-ODE vector field. -/
@[simp]
theorem totalEdges_vectorField_eq_zero (P : Params) (x : State) :
    totalEdges (vectorField P x) = 0 := by
  rw [vectorField_def, totalEdges_unclosedVectorField_eq_zero]

/-- Pointwise total edge conservation for the cutoff-regularized 14-ODE vector field. -/
@[simp]
theorem totalEdges_cutoffVectorField_eq_zero (ε : ℝ) (P : Params) (x : State) :
    totalEdges (cutoffVectorField ε P x) = 0 := by
  rw [cutoffVectorField_def, totalEdges_unclosedVectorField_eq_zero]

private noncomputable def totalNodesCLM : State →L[ℝ] ℝ :=
  ∑ c ∈ nodeCompartments, EuclideanSpace.proj (𝕜 := ℝ) (ι := Compartment) c

private lemma totalNodesCLM_apply (x : State) : totalNodesCLM x = totalNodes x := by
  rw [totalNodes_eq_sum]
  simp [totalNodesCLM]

private noncomputable def totalEdgesCLM : State →L[ℝ] ℝ :=
  ∑ c ∈ edgeCompartments, EuclideanSpace.proj (𝕜 := ℝ) (ι := Compartment) c

private lemma totalEdgesCLM_apply (x : State) : totalEdgesCLM x = totalEdges x := by
  rw [totalEdges_eq_sum]
  simp [totalEdgesCLM]

private lemma linearFunctional_const_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {F : State → State} (L : State →L[ℝ] ℝ) (hLF : ∀ x, L (F x) = 0)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivWithinAt γ (F (γ t)) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    L (γ t) = L (γ t₀) := by
  have hIcc : ∀ a b, a < b → a ∈ J → b ∈ J → L (γ a) = L (γ b) := fun a b hab ha hb ↦ by
    have hsub : Icc a b ⊆ J := hJ.out ha hb
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero (f := L ∘ γ)
      (fun s hs ↦
        (L.hasFDerivAt.comp_hasDerivWithinAt s ((hγ s (hsub hs)).mono hsub)).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (L ∘ γ) 0 (Icc a b) s := by
          have h1 := L.hasFDerivAt.comp_hasDerivWithinAt s ((hγ s (hsub hs)).mono hsub)
          rwa [hLF (γ s)] at h1
        have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact (hIcc t₀ t hlt ht₀ ht).symm
  · rfl
  · exact hIcc t t₀ hgt ht ht₀

/-- Integral total node conservation along any solution of `vectorField P` on an `OrdConnected`
interval `J` in the `HasDerivWithinAt` sense. -/
theorem totalNodes_eq_const_along_vectorField_within {P : Params} {J : Set ℝ}
    (hJ : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (vectorField P (γ t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalNodes (γ t) = totalNodes (γ t₀) := fun t ht ↦ by
  simpa only [totalNodesCLM_apply] using
    linearFunctional_const_of_ordConnected hJ totalNodesCLM
      (fun x ↦ by rw [totalNodesCLM_apply, totalNodes_vectorField_eq_zero]) hγ ht₀ ht

/-- Integral total node conservation along any solution of `vectorField P` on an open
`OrdConnected` interval `J`. -/
theorem totalNodes_eq_const_along_vectorField {P : Params} {J : Set ℝ}
    (hJ_ord : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalNodes (γ t) = totalNodes (γ t₀) :=
  totalNodes_eq_const_along_vectorField_within hJ_ord
    (fun t ht ↦ (hγ t ht).hasDerivWithinAt) ht₀

/-- Integral total edge conservation along any solution of `vectorField P` on an `OrdConnected`
interval `J` in the `HasDerivWithinAt` sense. -/
theorem totalEdges_eq_const_along_vectorField_within {P : Params} {J : Set ℝ}
    (hJ : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (vectorField P (γ t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalEdges (γ t) = totalEdges (γ t₀) := fun t ht ↦ by
  simpa only [totalEdgesCLM_apply] using
    linearFunctional_const_of_ordConnected hJ totalEdgesCLM
      (fun x ↦ by rw [totalEdgesCLM_apply, totalEdges_vectorField_eq_zero]) hγ ht₀ ht

/-- Integral total edge conservation along any solution of `vectorField P` on an `OrdConnected`
interval `J` in the `HasDerivAt` sense. -/
theorem totalEdges_eq_const_along_vectorField {P : Params} {J : Set ℝ}
    (hJ_ord : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalEdges (γ t) = totalEdges (γ t₀) :=
  totalEdges_eq_const_along_vectorField_within hJ_ord
    (fun t ht ↦ (hγ t ht).hasDerivWithinAt) ht₀

/-- Integral total node conservation along any solution of `cutoffVectorField ε P` on an
`OrdConnected` interval `J` in the `HasDerivWithinAt` sense. -/
theorem totalNodes_eq_const_along_cutoffVectorField_within {ε : ℝ} {P : Params} {J : Set ℝ}
    (hJ : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (cutoffVectorField ε P (γ t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalNodes (γ t) = totalNodes (γ t₀) := fun t ht ↦ by
  simpa only [totalNodesCLM_apply] using
    linearFunctional_const_of_ordConnected hJ totalNodesCLM
      (fun x ↦ by rw [totalNodesCLM_apply, totalNodes_cutoffVectorField_eq_zero]) hγ ht₀ ht

/-- Integral total node conservation along any solution of `cutoffVectorField ε P` on an
`OrdConnected` interval `J` in the `HasDerivAt` sense. -/
theorem totalNodes_eq_const_along_cutoffVectorField {ε : ℝ} {P : Params} {J : Set ℝ}
    (hJ_ord : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (cutoffVectorField ε P (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalNodes (γ t) = totalNodes (γ t₀) :=
  totalNodes_eq_const_along_cutoffVectorField_within hJ_ord
    (fun t ht ↦ (hγ t ht).hasDerivWithinAt) ht₀

/-- Integral total edge conservation along any solution of `cutoffVectorField ε P` on an
`OrdConnected` interval `J` in the `HasDerivWithinAt` sense. -/
theorem totalEdges_eq_const_along_cutoffVectorField_within {ε : ℝ} {P : Params} {J : Set ℝ}
    (hJ : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (cutoffVectorField ε P (γ t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalEdges (γ t) = totalEdges (γ t₀) := fun t ht ↦ by
  simpa only [totalEdgesCLM_apply] using
    linearFunctional_const_of_ordConnected hJ totalEdgesCLM
      (fun x ↦ by rw [totalEdgesCLM_apply, totalEdges_cutoffVectorField_eq_zero]) hγ ht₀ ht

/-- Integral total edge conservation along any solution of `cutoffVectorField ε P` on an
`OrdConnected` interval `J` in the `HasDerivAt` sense. -/
theorem totalEdges_eq_const_along_cutoffVectorField {ε : ℝ} {P : Params} {J : Set ℝ}
    (hJ_ord : J.OrdConnected) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, HasDerivAt γ (cutoffVectorField ε P (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, totalEdges (γ t) = totalEdges (γ t₀) :=
  totalEdges_eq_const_along_cutoffVectorField_within hJ_ord
    (fun t ht ↦ (hγ t ht).hasDerivWithinAt) ht₀

end ConservationLaws

/-! ### 2. Smoothness (`C^∞`) and Maximal ODE Well-Posedness on `{S > 0}` -/

section WellPosedness

/-- On the positive-susceptible domain `posS = {x | 0 < x .S}`, every moment-closure term
`x ↦ momentClosure k (x a) (x b) (x .S)` is `C^∞` smooth. -/
theorem contDiffOn_momentClosure_posS (k : ℝ) (a b : Compartment) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : State ↦ momentClosure k (x a) (x b) (x .S)) posS := by
  simp only [momentClosure_def]
  refine contDiffOn_const.mul ((ContDiffOn.mul ?_ ?_).div ?_ fun x hx ↦ ne_of_gt hx)
  · exact contDiffOn_piLp_apply (p := 2)
  · exact contDiffOn_piLp_apply (p := 2)
  · exact contDiffOn_piLp_apply (p := 2)

/-- On the open domain `posS = {x | 0 < x .S}`, the 14-ODE vector field `vectorField P` is
`C^∞` smooth. -/
theorem contDiffOn_vectorField_posS (P : Params) :
    ContDiffOn ℝ (⊤ : ℕ∞) (vectorField P) posS := by
  rw [contDiffOn_piLp]
  intro c
  have hcoord : ∀ a : Compartment, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : State ↦ x a) posS :=
    fun _ ↦ contDiffOn_piLp_apply (p := 2)
  have hmc : ∀ a b : Compartment,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x : State ↦ momentClosure P.avgDeg (x a) (x b) (x .S)) posS :=
    contDiffOn_momentClosure_posS P.avgDeg
  cases c
  · simp only [vectorField_S]
    exact contDiffOn_const.mul (hcoord .SI)
  · simp only [vectorField_I]
    exact (contDiffOn_const.mul (hcoord .SI)).sub (contDiffOn_const.mul (hcoord .I))
  · simp only [vectorField_R]
    exact contDiffOn_const.mul (hcoord .I)
  · simp only [vectorField_SS]
    exact contDiffOn_const.mul (hmc .SS .SI)
  · simp only [vectorField_SI]
    exact (((contDiffOn_const.mul (hmc .SS .SI)).sub
      (contDiffOn_const.mul ((hcoord .SI).add (hmc .SI .SI)))).sub
      (contDiffOn_const.mul (hcoord .SI))).sub (contDiffOn_const.mul (hcoord .SI))
  · simp only [vectorField_SR]
    exact ((contDiffOn_const.mul (hmc .SI .SR)).add
      (contDiffOn_const.mul (hcoord .SI))).add (contDiffOn_const.mul (hcoord .dSR))
  · simp only [vectorField_II]
    exact (contDiffOn_const.mul ((hcoord .SI).add (hmc .SI .SI))).sub
      (contDiffOn_const.mul (hcoord .II))
  · simp only [vectorField_IR]
    exact ((contDiffOn_const.mul (hcoord .II)).sub
      (contDiffOn_const.mul (hcoord .IR))).add (contDiffOn_const.mul (hmc .SI .SR))
  · simp only [vectorField_RR]
    exact (contDiffOn_const.mul (hcoord .IR)).add (contDiffOn_const.mul (hcoord .dRR))
  · simp only [vectorField_dSI]
    exact ((contDiffOn_const.mul (hcoord .SI)).sub
      (contDiffOn_const.mul (hcoord .dSI))).sub (contDiffOn_const.mul (hmc .SI .dSI))
  · simp only [vectorField_dSR]
    exact ((contDiffOn_const.mul (hcoord .dSI)).sub
      (contDiffOn_const.mul (hcoord .dSR))).sub (contDiffOn_const.mul (hmc .SI .dSR))
  · simp only [vectorField_dII]
    exact (contDiffOn_const.mul (hmc .SI .dSI)).sub (contDiffOn_const.mul (hcoord .dII))
  · simp only [vectorField_dIR]
    exact ((contDiffOn_const.mul (hcoord .dII)).add
      (contDiffOn_const.mul (hmc .SI .dSR))).sub (contDiffOn_const.mul (hcoord .dIR))
  · simp only [vectorField_dRR]
    exact (contDiffOn_const.mul (hcoord .dIR)).sub (contDiffOn_const.mul (hcoord .dRR))

/-- Maximal open-interval solution, uniqueness, and compact escape on `posS` for any initial
state `x₀ ∈ posS`. -/
theorem exists_maximalSolution_posS (P : Params) {x₀ : State} (hx₀ : x₀ ∈ posS) :
    ∃ (J : Set ℝ) (γ : ℝ → State),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → State), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, δ t ∈ posS ∧ HasDerivAt δ (vectorField P (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → State), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, δ t ∈ posS ∧ HasDerivWithinAt δ (vectorField P (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set State, IsCompact K → K ⊆ posS →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) :=
  ODE.exists_maximalSolutionOn_open isOpen_posS
    ((contDiffOn_vectorField_posS P).of_le (by simp)) hx₀

/-- Forward uniqueness on `[0, ∞)` for solutions of `vectorField P` remaining in `posS`. -/
theorem eqOn_Ici_solution_posS (P : Params) {γ₁ γ₂ : ℝ → State}
    (hγ₁ : ∀ t ∈ Ici (0 : ℝ), γ₁ t ∈ posS ∧ HasDerivWithinAt γ₁ (vectorField P (γ₁ t)) (Ici 0) t)
    (hγ₂ : ∀ t ∈ Ici (0 : ℝ), γ₂ t ∈ posS ∧ HasDerivWithinAt γ₂ (vectorField P (γ₂ t)) (Ici 0) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_posS
    ((contDiffOn_vectorField_posS P).of_le (by simp)) hγ₁ hγ₂ h0

/-- Maximal open-interval solution starting from the simulation initial condition
`simInitState` (`S = 90 > 0`). -/
theorem exists_maximalSolution_simInitState (P : Params) :
    ∃ (J : Set ℝ) (γ : ℝ → State),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = simInitState ∧
      (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → State), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = simInitState →
        (∀ t ∈ I, δ t ∈ posS ∧ HasDerivAt δ (vectorField P (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → State), 0 < T → δ 0 = simInitState →
        (∀ t ∈ Ico 0 T, δ t ∈ posS ∧ HasDerivWithinAt δ (vectorField P (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set State, IsCompact K → K ⊆ posS →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) :=
  exists_maximalSolution_posS P simInitState_mem_posS

/-- Maximal open-interval solution starting from `initState N P.avgDeg I₀` whenever `I₀ < N`. -/
theorem exists_maximalSolution_initState (P : Params) {N I₀ : ℝ} (hI₀ : I₀ < N) :
    ∃ (J : Set ℝ) (γ : ℝ → State),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = initState N P.avgDeg I₀ ∧
      (∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → State), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I →
        δ 0 = initState N P.avgDeg I₀ →
        (∀ t ∈ I, δ t ∈ posS ∧ HasDerivAt δ (vectorField P (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → State), 0 < T → δ 0 = initState N P.avgDeg I₀ →
        (∀ t ∈ Ico 0 T, δ t ∈ posS ∧ HasDerivWithinAt δ (vectorField P (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set State, IsCompact K → K ⊆ posS →
        ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) :=
  exists_maximalSolution_posS P ((initState_mem_posS_iff N P.avgDeg I₀).mpr hI₀)

end WellPosedness

/-! ### 3. First and Second Coordinate Derivatives Along Solutions -/

section DerivativesAlongSolutions

/-- Coordinatewise `HasDerivAt` for any solution `γ` of `vectorField P` at `t`. -/
theorem hasDerivAt_coord_of_solution {P : Params} {γ : ℝ → State} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField P (γ t)) t) (c : Compartment) :
    HasDerivAt (fun s ↦ γ s c) (vectorField P (γ t) c) t := by
  have hproj :=
    (PiLp.proj 2 (fun _ : Compartment ↦ ℝ) c).hasFDerivAt.comp_hasDerivAt t hγ
  simpa only [Function.comp_def, PiLp.proj_apply] using hproj

/-- Coordinatewise `deriv` formula for any solution `γ` of `vectorField P` at `t`. -/
theorem deriv_coord_of_solution {P : Params} {γ : ℝ → State} {t : ℝ}
    (hγ : HasDerivAt γ (vectorField P (γ t)) t) (c : Compartment) :
    deriv (fun s ↦ γ s c) t = vectorField P (γ t) c :=
  (hasDerivAt_coord_of_solution hγ c).deriv

/-- Second-derivative existence and value for `S` along any solution `γ` on an open set `J`:
$\ddot{S}(t) = -\beta \dot{[SI]}(t)$. -/
theorem hasDerivAt_deriv_S_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv (fun s ↦ γ s .S)) (-P.β * vectorField P (γ t) .SI) t := by
  have hev : deriv (fun s ↦ γ s .S) =ᶠ[𝓝 t] fun s ↦ -P.β * γ s .SI := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    rw [deriv_coord_of_solution (hγ s hs) .S, vectorField_S]
  have hd : HasDerivAt (fun s ↦ -P.β * γ s .SI) (-P.β * vectorField P (γ t) .SI) t :=
    (hasDerivAt_coord_of_solution (hγ t ht) .SI).const_mul (-P.β)
  exact hd.congr_of_eventuallyEq hev

/-- Exact second derivative $\ddot{S}(t) = -\beta \dot{[SI]}(t)$ along a solution `γ` on an
open set `J`. -/
theorem deriv_deriv_S_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (fun s ↦ γ s .S)) t = -P.β * vectorField P (γ t) .SI :=
  (hasDerivAt_deriv_S_of_solution hJ hγ ht).deriv

/-- Second-derivative existence and value for `I` along any solution `γ` on an open set `J`:
$\ddot{I}(t) = \beta \dot{[SI]}(t) - \gamma \dot{I}(t)$. -/
theorem hasDerivAt_deriv_I_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv (fun s ↦ γ s .I))
      (P.β * vectorField P (γ t) .SI - P.γ * vectorField P (γ t) .I) t := by
  have hev : deriv (fun s ↦ γ s .I) =ᶠ[𝓝 t] fun s ↦ P.β * γ s .SI - P.γ * γ s .I := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    rw [deriv_coord_of_solution (hγ s hs) .I, vectorField_I]
  have hd :
      HasDerivAt (fun s ↦ P.β * γ s .SI - P.γ * γ s .I)
        (P.β * vectorField P (γ t) .SI - P.γ * vectorField P (γ t) .I) t :=
    ((hasDerivAt_coord_of_solution (hγ t ht) .SI).const_mul P.β).sub
      ((hasDerivAt_coord_of_solution (hγ t ht) .I).const_mul P.γ)
  exact hd.congr_of_eventuallyEq hev

/-- Exact second derivative $\ddot{I}(t) = \beta \dot{[SI]}(t) - \gamma \dot{I}(t)$ along a
solution `γ` on an open set `J`. -/
theorem deriv_deriv_I_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (fun s ↦ γ s .I)) t =
      P.β * vectorField P (γ t) .SI - P.γ * vectorField P (γ t) .I :=
  (hasDerivAt_deriv_I_of_solution hJ hγ ht).deriv

/-- Second-derivative existence and value for `R` along any solution `γ` on an open set `J`:
$\ddot{R}(t) = \gamma \dot{I}(t)$. -/
theorem hasDerivAt_deriv_R_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv (fun s ↦ γ s .R)) (P.γ * vectorField P (γ t) .I) t := by
  have hev : deriv (fun s ↦ γ s .R) =ᶠ[𝓝 t] fun s ↦ P.γ * γ s .I := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    rw [deriv_coord_of_solution (hγ s hs) .R, vectorField_R]
  have hd : HasDerivAt (fun s ↦ P.γ * γ s .I) (P.γ * vectorField P (γ t) .I) t :=
    (hasDerivAt_coord_of_solution (hγ t ht) .I).const_mul P.γ
  exact hd.congr_of_eventuallyEq hev

/-- Exact second derivative $\ddot{R}(t) = \gamma \dot{I}(t)$ along a solution `γ` on an open
set `J`. -/
theorem deriv_deriv_R_of_solution {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (fun s ↦ γ s .R)) t = P.γ * vectorField P (γ t) .I :=
  (hasDerivAt_deriv_R_of_solution hJ hγ ht).deriv

/-- **Fundamental second-derivative identity**: along any solution `γ` on an open set `J`,
$\ddot{S}(t) + \ddot{I}(t) = -\gamma \dot{I}(t)$. -/
theorem secondDeriv_S_add_secondDeriv_I_eq {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) :
    deriv (deriv (fun s ↦ γ s .S)) t + deriv (deriv (fun s ↦ γ s .I)) t =
      -P.γ * deriv (fun s ↦ γ s .I) t := by
  rw [deriv_deriv_S_of_solution hJ hγ ht, deriv_deriv_I_of_solution hJ hγ ht,
    deriv_coord_of_solution (hγ t ht) .I]
  ring

/-- When `0 < P.γ` and `0 < deriv (fun s ↦ γ s .I) t`, `deriv (deriv (fun s ↦ γ s .S)) t`
and `deriv (deriv (fun s ↦ γ s .I)) t` cannot both be positive (refuting the printed Region IV
sign combination). -/
theorem not_pos_secondDeriv_S_and_I {P : Params} {J : Set ℝ} (hJ : IsOpen J)
    {γ : ℝ → State} (hγ : ∀ t ∈ J, HasDerivAt γ (vectorField P (γ t)) t)
    {t : ℝ} (ht : t ∈ J) (hγ_pos : 0 < P.γ) (hI_pos : 0 < deriv (fun s ↦ γ s .I) t) :
    ¬ (0 < deriv (deriv (fun s ↦ γ s .S)) t ∧ 0 < deriv (deriv (fun s ↦ γ s .I)) t) := by
  intro ⟨hSS, hII⟩
  have hid := secondDeriv_S_add_secondDeriv_I_eq hJ hγ ht
  have hneg : -P.γ * deriv (fun s ↦ γ s .I) t < 0 := by nlinarith
  linarith

end DerivativesAlongSolutions

/-! ### 4. Qualitative Structural Properties of the 14-ODE Model -/

section QualitativeProperties

/-- A state `x : State` is a **disease-free equilibrium** of `vectorField P` if it is an
equilibrium (`vectorField P x = 0`) and all infectious and deactivated edge compartments vanish. -/
def IsDiseaseFreeEquilibrium (P : Params) (x : State) : Prop :=
  vectorField P x = 0 ∧ x .I = 0 ∧ x .SI = 0 ∧ x .II = 0 ∧ x .IR = 0 ∧
    x .dSI = 0 ∧ x .dSR = 0 ∧ x .dII = 0 ∧ x .dIR = 0 ∧ x .dRR = 0

theorem isDiseaseFreeEquilibrium_def (P : Params) (x : State) :
    IsDiseaseFreeEquilibrium P x =
      (vectorField P x = 0 ∧ x .I = 0 ∧ x .SI = 0 ∧ x .II = 0 ∧ x .IR = 0 ∧
        x .dSI = 0 ∧ x .dSR = 0 ∧ x .dII = 0 ∧ x .dIR = 0 ∧ x .dRR = 0) :=
  rfl

/-- Whenever all infectious and deactivated compartments vanish (`I = SI = II = IR = dSI = dSR =
dII = dIR = dRR = 0`), the 14-ODE vector field vanishes identically (`vectorField P x = 0`),
for arbitrary `(S, R, [SS], [SR], [RR])` and arbitrary parameters `P`. -/
theorem vectorField_eq_zero_of_diseaseFree (P : Params) {x : State}
    (hI : x .I = 0) (hSI : x .SI = 0) (hII : x .II = 0) (hIR : x .IR = 0)
    (hdSI : x .dSI = 0) (hdSR : x .dSR = 0) (hdII : x .dII = 0) (hdIR : x .dIR = 0)
    (hdRR : x .dRR = 0) :
    vectorField P x = 0 := by
  ext c
  cases c <;> simp [hI, hSI, hII, hIR, hdSI, hdSR, hdII, hdIR, hdRR]

/-- A state `x` is a disease-free equilibrium of `vectorField P` iff all 9 infectious and
deactivated compartments vanish. -/
theorem isDiseaseFreeEquilibrium_iff_vanishing (P : Params) (x : State) :
    IsDiseaseFreeEquilibrium P x ↔
      (x .I = 0 ∧ x .SI = 0 ∧ x .II = 0 ∧ x .IR = 0 ∧
        x .dSI = 0 ∧ x .dSR = 0 ∧ x .dII = 0 ∧ x .dIR = 0 ∧ x .dRR = 0) :=
  ⟨fun h ↦ h.2, fun ⟨hI, hSI, hII, hIR, hdSI, hdSR, hdII, hdIR, hdRR⟩ ↦
    ⟨vectorField_eq_zero_of_diseaseFree P hI hSI hII hIR hdSI hdSR hdII hdIR hdRR,
      hI, hSI, hII, hIR, hdSI, hdSR, hdII, hdIR, hdRR⟩⟩

/-- Every disease-free state `x` yields an exact constant global equilibrium trajectory
`fun _ ↦ x` of `vectorField P`. -/
theorem const_solution_of_diseaseFree (P : Params) {x : State}
    (hI : x .I = 0) (hSI : x .SI = 0) (hII : x .II = 0) (hIR : x .IR = 0)
    (hdSI : x .dSI = 0) (hdSR : x .dSR = 0) (hdII : x .dII = 0) (hdIR : x .dIR = 0)
    (hdRR : x .dRR = 0) :
    ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (vectorField P x) t := by
  intro t
  rw [vectorField_eq_zero_of_diseaseFree P hI hSI hII hIR hdSI hdSR hdII hdIR hdRR]
  exact hasDerivAt_const t x

/-- When `P.p = 0` and all 5 deactivated-edge compartments of `x` vanish, the 5
deactivated-edge components of `vectorField P x` vanish as well. -/
theorem vectorField_deactivated_eq_zero_of_p_eq_zero {P : Params} (hp : P.p = 0) {x : State}
    (hx : ∀ c ∈ deactivatedEdgeCompartments, x c = 0) :
    ∀ c ∈ deactivatedEdgeCompartments, vectorField P x c = 0 := by
  have hdSI : x .dSI = 0 := hx .dSI (by simp [deactivatedEdgeCompartments_def])
  have hdSR : x .dSR = 0 := hx .dSR (by simp [deactivatedEdgeCompartments_def])
  have hdII : x .dII = 0 := hx .dII (by simp [deactivatedEdgeCompartments_def])
  have hdIR : x .dIR = 0 := hx .dIR (by simp [deactivatedEdgeCompartments_def])
  have hdRR : x .dRR = 0 := hx .dRR (by simp [deactivatedEdgeCompartments_def])
  intro c hc
  simp only [deactivatedEdgeCompartments_def, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [hp, hdSI, hdSR, hdII, hdIR, hdRR]

private noncomputable def deactProj (x : State) : State :=
  WithLp.toLp 2 fun c ↦ if c ∈ deactivatedEdgeCompartments then x c else 0

private lemma deactProj_apply (x : State) (c : Compartment) :
    deactProj x c = if c ∈ deactivatedEdgeCompartments then x c else 0 :=
  rfl

private noncomputable def deactProjCLM : State →L[ℝ] State :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Compartment ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun c ↦
      if c ∈ deactivatedEdgeCompartments then
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) c
      else 0)

private lemma deactProjCLM_apply (x : State) : deactProjCLM x = deactProj x := by
  ext c
  simp only [deactProjCLM, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
    ContinuousLinearMap.pi_apply, deactProj_apply]
  split_ifs <;> simp

private lemma deactProj_momentClosure_abs_le {P : Params} {C : ℝ} (hC : 0 ≤ C) (x : State)
    (hratio : |x .SI / x .S| ≤ C) {d : Compartment} (hd : d ∈ deactivatedEdgeCompartments) :
    |P.β * momentClosure P.avgDeg (x .SI) (x d) (x .S)| ≤
      (|P.β| * |(P.avgDeg - 1) / P.avgDeg| * C) * ‖deactProj x‖ := by
  have hud : |x d| ≤ ‖deactProj x‖ := by
    have h1 : ‖deactProj x d‖ ≤ ‖deactProj x‖ := PiLp.norm_apply_le (deactProj x) d
    simpa [deactProj_apply, hd, Real.norm_eq_abs] using h1
  have heq :
      P.β * momentClosure P.avgDeg (x .SI) (x d) (x .S) =
        P.β * ((P.avgDeg - 1) / P.avgDeg) * (x .SI / x .S) * x d := by
    rw [momentClosure_def]
    ring
  rw [heq, abs_mul, abs_mul, abs_mul]
  have hcoeff : |P.β| * |(P.avgDeg - 1) / P.avgDeg| * |x .SI / x .S| ≤
      |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C := by
    gcongr
  exact mul_le_mul hcoeff hud (abs_nonneg _) (by positivity)

private lemma deactProj_vectorField_coord_abs_le {P : Params} (hp : P.p = 0) {C : ℝ}
    (hC : 0 ≤ C) (x : State) (hratio : |x .SI / x .S| ≤ C) (c : Compartment) :
    |deactProj (vectorField P x) c| ≤
      (3 * |P.γ| + |P.r| + |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C) * ‖deactProj x‖ := by
  set M : ℝ := |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C
  set K₀ : ℝ := 3 * |P.γ| + |P.r| + M
  have hM_nn : 0 ≤ M := by positivity
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hu_norm : ∀ d : Compartment, d ∈ deactivatedEdgeCompartments →
      |x d| ≤ ‖deactProj x‖ := fun d hd ↦ by
    simpa [deactProj_apply, hd, Real.norm_eq_abs] using PiLp.norm_apply_le (deactProj x) d
  have hdSI_mem : Compartment.dSI ∈ deactivatedEdgeCompartments := by
    simp [deactivatedEdgeCompartments_def]
  have hdSR_mem : Compartment.dSR ∈ deactivatedEdgeCompartments := by
    simp [deactivatedEdgeCompartments_def]
  have hdII_mem : Compartment.dII ∈ deactivatedEdgeCompartments := by
    simp [deactivatedEdgeCompartments_def]
  have hdIR_mem : Compartment.dIR ∈ deactivatedEdgeCompartments := by
    simp [deactivatedEdgeCompartments_def]
  have hdRR_mem : Compartment.dRR ∈ deactivatedEdgeCompartments := by
    simp [deactivatedEdgeCompartments_def]
  have hu_dSI := hu_norm .dSI hdSI_mem
  have hu_dSR := hu_norm .dSR hdSR_mem
  have hu_dII := hu_norm .dII hdII_mem
  have hu_dIR := hu_norm .dIR hdIR_mem
  have hu_dRR := hu_norm .dRR hdRR_mem
  have hmc_dSI := deactProj_momentClosure_abs_le (P := P) hC x hratio hdSI_mem
  have hmc_dSR := deactProj_momentClosure_abs_le (P := P) hC x hratio hdSR_mem
  by_cases hc : c ∈ deactivatedEdgeCompartments
  · simp only [deactProj_apply, hc, ↓reduceIte]
    simp only [deactivatedEdgeCompartments_def, Finset.mem_insert,
      Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [vectorField_dSI, hp, zero_mul, zero_sub]
      calc |-(P.γ * x .dSI) - P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S)|
          ≤ |-(P.γ * x .dSI)| + |P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S)| :=
            abs_sub _ _
        _ = |P.γ| * |x .dSI| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S)| := by
            rw [abs_neg, abs_mul]
        _ ≤ |P.γ| * ‖deactProj x‖ + M * ‖deactProj x‖ := add_le_add
            (mul_le_mul_of_nonneg_left hu_dSI (abs_nonneg _)) hmc_dSI
        _ ≤ K₀ * ‖deactProj x‖ := by
            have hK : |P.γ| + M ≤ K₀ := by
              dsimp only [K₀]; linarith [abs_nonneg P.γ, abs_nonneg P.r]
            nlinarith [norm_nonneg (deactProj x)]
    · rw [vectorField_dSR]
      calc |P.γ * x .dSI - P.r * x .dSR -
              P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)|
          ≤ |P.γ * x .dSI - P.r * x .dSR| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| := abs_sub _ _
        _ ≤ |P.γ * x .dSI| + |P.r * x .dSR| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| := by
            linarith [abs_sub (P.γ * x .dSI) (P.r * x .dSR)]
        _ = |P.γ| * |x .dSI| + |P.r| * |x .dSR| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| := by
            simp only [abs_mul]
        _ ≤ |P.γ| * ‖deactProj x‖ + |P.r| * ‖deactProj x‖ + M * ‖deactProj x‖ := add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hu_dSI (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hu_dSR (abs_nonneg _))) hmc_dSR
        _ ≤ K₀ * ‖deactProj x‖ := by
            have hK : |P.γ| + |P.r| + M ≤ K₀ := by
              dsimp only [K₀]; linarith [abs_nonneg P.γ]
            nlinarith [norm_nonneg (deactProj x)]
    · rw [vectorField_dII]
      calc |P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S) - 2 * P.γ * x .dII|
          ≤ |P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S)| +
              |2 * P.γ * x .dII| := abs_sub _ _
        _ = |P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S)| +
              2 * |P.γ| * |x .dII| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ M * ‖deactProj x‖ + 2 * |P.γ| * ‖deactProj x‖ := add_le_add hmc_dSI
            (mul_le_mul_of_nonneg_left hu_dII (by positivity))
        _ ≤ K₀ * ‖deactProj x‖ := by
            have hK : M + 2 * |P.γ| ≤ K₀ := by
              dsimp only [K₀]; linarith [abs_nonneg P.γ, abs_nonneg P.r]
            nlinarith [norm_nonneg (deactProj x)]
    · rw [vectorField_dIR]
      calc |2 * P.γ * x .dII +
              P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S) - P.γ * x .dIR|
          ≤ |2 * P.γ * x .dII +
              P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| +
              |P.γ * x .dIR| := abs_sub _ _
        _ ≤ |2 * P.γ * x .dII| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| +
              |P.γ * x .dIR| := by
            linarith [abs_add_le (2 * P.γ * x .dII)
              (P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S))]
        _ = 2 * |P.γ| * |x .dII| +
              |P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S)| +
              |P.γ| * |x .dIR| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |P.γ| * ‖deactProj x‖ + M * ‖deactProj x‖ + |P.γ| * ‖deactProj x‖ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu_dII (by positivity)) hmc_dSR)
              (mul_le_mul_of_nonneg_left hu_dIR (abs_nonneg _))
        _ ≤ K₀ * ‖deactProj x‖ := by
            have hK : 2 * |P.γ| + M + |P.γ| ≤ K₀ := by
              dsimp only [K₀]; linarith [abs_nonneg P.r]
            nlinarith [norm_nonneg (deactProj x)]
    · rw [vectorField_dRR]
      calc |P.γ * x .dIR - P.r * x .dRR|
          ≤ |P.γ * x .dIR| + |P.r * x .dRR| := abs_sub _ _
        _ = |P.γ| * |x .dIR| + |P.r| * |x .dRR| := by simp only [abs_mul]
        _ ≤ |P.γ| * ‖deactProj x‖ + |P.r| * ‖deactProj x‖ := add_le_add
            (mul_le_mul_of_nonneg_left hu_dIR (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hu_dRR (abs_nonneg _))
        _ ≤ K₀ * ‖deactProj x‖ := by
            have hK : |P.γ| + |P.r| ≤ K₀ := by
              dsimp only [K₀]; linarith [abs_nonneg P.γ, hM_nn]
            nlinarith [norm_nonneg (deactProj x)]
  · simp only [deactProj_apply, hc, ↓reduceIte, abs_zero]
    exact mul_nonneg hK₀_nn (norm_nonneg _)

private lemma deactProj_vectorField_norm_le {P : Params} (hp : P.p = 0) {C : ℝ} (hC : 0 ≤ C)
    (x : State) (hratio : |x .SI / x .S| ≤ C) :
    ‖deactProj (vectorField P x)‖ ≤
      4 * (3 * |P.γ| + |P.r| + |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C) * ‖deactProj x‖ := by
  set K₀ : ℝ := 3 * |P.γ| + |P.r| + |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C
  have hK₀_nn : 0 ≤ K₀ := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg (deactProj x)))
  calc ‖deactProj (vectorField P x)‖ ^ 2
      = ∑ c : Compartment, (deactProj (vectorField P x) c) ^ 2 :=
        EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ _c : Compartment, (K₀ * ‖deactProj x‖) ^ 2 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [← sq_abs (deactProj (vectorField P x) c)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (deactProj_vectorField_coord_abs_le hp hC x hratio c) 2
    _ = 14 * (K₀ * ‖deactProj x‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, card_compartment, nsmul_eq_mul]
        ring
    _ ≤ (4 * K₀ * ‖deactProj x‖) ^ 2 := by
        have hsq : 0 ≤ (K₀ * ‖deactProj x‖) ^ 2 := sq_nonneg _
        nlinarith

/-- Zero-deactivation (`p = 0`) invariance on `[0, T]` in the `HasDerivWithinAt` sense:
if a solution `γ` stays in `posS` on `[0, T]` and starts with all 5 deactivated-edge
compartments equal to `0`, then they remain `0` throughout `[0, T]`. -/
theorem deactivatedEdges_eq_zero_of_p_eq_zero_within {P : Params} (hp : P.p = 0) {T : ℝ}
    {γ : ℝ → State}
    (hγ : ∀ t ∈ Icc 0 T, γ t ∈ posS ∧ HasDerivWithinAt γ (vectorField P (γ t)) (Icc 0 T) t)
    (h0 : ∀ c ∈ deactivatedEdgeCompartments, γ 0 c = 0) :
    ∀ t ∈ Icc 0 T, ∀ c ∈ deactivatedEdgeCompartments, γ t c = 0 := by
  have hγ_cont : ContinuousOn γ (Icc 0 T) := fun t ht ↦ (hγ t ht).2.continuousWithinAt
  have hratio_cont : ContinuousOn (fun t ↦ γ t .SI / γ t .S) (Icc 0 T) := by
    have hSI : ContinuousOn (fun t ↦ γ t .SI) (Icc 0 T) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .SI).continuous.comp_continuousOn hγ_cont
    have hS : ContinuousOn (fun t ↦ γ t .S) (Icc 0 T) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .S).continuous.comp_continuousOn hγ_cont
    exact hSI.div hS fun t ht ↦ ne_of_gt (hγ t ht).1
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hratio_cont
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hratio_le : ∀ t ∈ Icc 0 T, |γ t .SI / γ t .S| ≤ C := fun t ht ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hC₀ t ht) (le_max_left _ _)
  let u : ℝ → State := fun t ↦ deactProj (γ t)
  let u' : ℝ → State := fun t ↦ deactProj (vectorField P (γ t))
  have hu_cont : ContinuousOn u (Icc 0 T) := by
    have heq : u = deactProjCLM ∘ γ := funext fun t ↦ (deactProjCLM_apply (γ t)).symm
    rw [heq]
    exact deactProjCLM.continuous.comp_continuousOn hγ_cont
  have hu_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (u' t) (Ici t) t := fun t ht ↦ by
    have hnhds : Icc 0 T ∈ 𝓝[Ici t] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
        fun r hr ↦ ⟨ht.1.trans hr.1, hr.2.le⟩
    have h1 := deactProjCLM.hasFDerivAt.comp_hasDerivWithinAt t
      ((hγ t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin hnhds)
    simpa only [Function.comp_def, deactProjCLM_apply] using h1
  have hu0 : u 0 = 0 := by
    ext c
    simp only [u, deactProj_apply, PiLp.zero_apply]
    split_ifs with hc
    · exact h0 c hc
    · rfl
  let K : ℝ := 4 * (3 * |P.γ| + |P.r| + |P.β| * |(P.avgDeg - 1) / P.avgDeg| * C)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hu_cont hu_deriv hu0
    (K := K) fun t ht ↦ deactProj_vectorField_norm_le hp hC_nn (γ t)
      (hratio_le t (Ico_subset_Icc_self ht))
  intro t ht c hc
  have hutc : u t c = 0 := by rw [hzero t ht, PiLp.zero_apply]
  simpa only [u, deactProj_apply, hc, ↓reduceIte] using hutc

/-- Zero-deactivation (`p = 0`) invariance on `[0, T]` for any solution `γ` staying in `posS`
on an open set `J ⊇ Icc 0 T`: if all 5 deactivated-edge compartments vanish at `t = 0`, they
vanish throughout `Icc 0 T`. -/
theorem deactivatedEdges_eq_zero_of_p_eq_zero {P : Params} (hp : P.p = 0) {T : ℝ}
    {J : Set ℝ} (hsub : Icc 0 T ⊆ J) {γ : ℝ → State}
    (hγ : ∀ t ∈ J, γ t ∈ posS ∧ HasDerivAt γ (vectorField P (γ t)) t)
    (h0 : ∀ c ∈ deactivatedEdgeCompartments, γ 0 c = 0) :
    ∀ t ∈ Icc 0 T, ∀ c ∈ deactivatedEdgeCompartments, γ t c = 0 :=
  deactivatedEdges_eq_zero_of_p_eq_zero_within hp
    (fun t ht ↦ ⟨(hγ t (hsub ht)).1, (hγ t (hsub ht)).2.hasDerivWithinAt.mono hsub⟩) h0

/-- Along any solution `γ` of `vectorField P` on `Icc a b` with `0 ≤ P.β` and nonnegative `SI`
edges (`0 ≤ γ t .SI`), the susceptible population `t ↦ γ t .S` is antitone on `Icc a b`. -/
theorem antitoneOn_S_of_solution {P : Params} {a b : ℝ} {γ : ℝ → State}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t)
    (hβ : 0 ≤ P.β) (hSI : ∀ t ∈ Icc a b, 0 ≤ γ t .SI) :
    AntitoneOn (fun t ↦ γ t .S) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) (f' := fun t ↦ -P.β * γ t .SI)
    ?_ ?_ ?_
  · exact fun t ht ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .S).continuous.comp_continuousOn
        (fun s hs ↦ (hγ s hs).continuousWithinAt)) t ht
  · intro t ht
    have ht_Icc : t ∈ Icc a b := interior_subset ht
    have h1 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .S).hasFDerivAt.comp_hasDerivWithinAt
        t ((hγ t ht_Icc).mono interior_subset)
    simpa only [Function.comp_def, PiLp.proj_apply, vectorField_S] using h1
  · intro t ht
    nlinarith [hβ, hSI t (interior_subset ht)]

/-- Pointwise endpoint corollary of `antitoneOn_S_of_solution`: `γ b .S ≤ γ a .S` for `a ≤ b`. -/
theorem S_le_of_solution {P : Params} {a b : ℝ} (hab : a ≤ b) {γ : ℝ → State}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t)
    (hβ : 0 ≤ P.β) (hSI : ∀ t ∈ Icc a b, 0 ≤ γ t .SI) :
    γ b .S ≤ γ a .S :=
  antitoneOn_S_of_solution hγ hβ hSI ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Along any solution `γ` of `vectorField P` on `Icc a b` with `0 ≤ P.γ` and nonnegative `I`
nodes (`0 ≤ γ t .I`), the recovered population `t ↦ γ t .R` is monotone on `Icc a b`. -/
theorem monotoneOn_R_of_solution {P : Params} {a b : ℝ} {γ : ℝ → State}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t)
    (hγp : 0 ≤ P.γ) (hI : ∀ t ∈ Icc a b, 0 ≤ γ t .I) :
    MonotoneOn (fun t ↦ γ t .R) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun t ↦ P.γ * γ t .I)
    ?_ ?_ ?_
  · exact fun t ht ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .R).continuous.comp_continuousOn
        (fun s hs ↦ (hγ s hs).continuousWithinAt)) t ht
  · intro t ht
    have ht_Icc : t ∈ Icc a b := interior_subset ht
    have h1 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Compartment ↦ ℝ) .R).hasFDerivAt.comp_hasDerivWithinAt
        t ((hγ t ht_Icc).mono interior_subset)
    simpa only [Function.comp_def, PiLp.proj_apply, vectorField_R] using h1
  · intro t ht
    exact mul_nonneg hγp (hI t (interior_subset ht))

/-- Pointwise endpoint corollary of `monotoneOn_R_of_solution`: `γ a .R ≤ γ b .R` for `a ≤ b`. -/
theorem R_le_of_solution {P : Params} {a b : ℝ} (hab : a ≤ b) {γ : ℝ → State}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t)
    (hγp : 0 ≤ P.γ) (hI : ∀ t ∈ Icc a b, 0 ≤ γ t .I) :
    γ a .R ≤ γ b .R :=
  monotoneOn_R_of_solution hγ hγp hI ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Cumulative infection conservation identity on `[a, b]` (`a ≤ b`):
`S(a) - S(b) = (I(b) - I(a)) + (R(b) - R(a))`. -/
theorem cumulative_infections_eq_of_solution {P : Params} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → State} (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t) :
    γ a .S - γ b .S = (γ b .I - γ a .I) + (γ b .R - γ a .R) := by
  have hcons := totalNodes_eq_const_along_vectorField_within ordConnected_Icc hγ
    ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
  rw [totalNodes_def, totalNodes_def] at hcons
  linarith

/-- Ending recovered population identity: when `γ a .R = 0` and `γ b .I = 0` along a solution on
`[a, b]` (`a ≤ b`), `γ b .R = γ a .S + γ a .I - γ b .S`. -/
theorem ending_R_eq_cumulative_infections {P : Params} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → State} (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (vectorField P (γ t)) (Icc a b) t)
    (haR : γ a .R = 0) (hbI : γ b .I = 0) :
    γ b .R = γ a .S + γ a .I - γ b .S := by
  have hcum := cumulative_infections_eq_of_solution hab hγ
  rw [haR, hbI] at hcum
  linarith

end QualitativeProperties

end Papers.arxiv_2107_10940
