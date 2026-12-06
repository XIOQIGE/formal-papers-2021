module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Donald Estep, Simon
   Tavener, "A posteriori error analysis for a space-time parallel discretization of parabolic
   partial differential equations", arXiv:2111.00606, https://arxiv.org/abs/2111.00606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00606.TemporalError
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Additive Schwarz Domain Decomposition and STPA Spatial Error Decomposition

Formalizes Section 2.2 (Algorithm 2: overlapping additive Schwarz domain decomposition, ASDD)
and Section 5 (Theorems 2 and 3):
1. Single-step backward Euler form $B^n(u, v) = (u, v)_H + \Delta t_n^p a(u, v)$ and forcing
   $l^n(v) = (U_{n-1}, v)_H + \Delta t_n^p l(v)$ (`\eqref{eq:bilin_lin_forms_dd}`), exact
   analytical step (`stepAnalyticalSol`), and exact FEM step (`stepGalerkinSol`).
2. Overlapping spatial decomposition (`SpatialDDSetup`), Algorithm 2 (`asddLocalCorr`,
   `asddLocalSol`, `asddStep`, `asddIter`), and identification with `Matrix.IsSchwarzProjection`
   and `Matrix.additiveSchwarzOp`.
3. Global spatial adjoint `\eqref{eq:global_adj}` (`globalSpatialAdjoint`) and backward
   subdomain adjoints `\eqref{eq:additive_adjoints}` (`localSpatialAdjoint`).
4. Single-step $\mathcal{E}_I$ accumulation `\eqref{eq:err_be_inf_one_int}`, Theorem 2
   (`dd_error_decomp`), computable residual identities
   `\eqref{eq:ParDD_computable_resid}` and `\eqref{eq:res_dd_one_time_sub_domain}`, and Theorem 3
   (`stpa_error_decomp`, `stpa_error_decomp_asdd`).

## Source correspondence

- `\eqref{eq:be_step_bilin form}`–`\eqref{eq:be_step_bilin form_pn_analytical}`
  (`Parareal_PDE.tex`): `stepBilin`, `isCoercive_stepBilin`,
  `stepForcing`, `stepAnalyticalSol`, `stepGalerkinSol`.
- Algorithm 2 (`\label{alg:additive_basic}`, `\eqref{eq:additive_basic_local}`,
  `\eqref{eq:additive_basic_global}`): `SpatialDDSetup`, `asddLocalCorr`, `asddLocalSol`,
  `asddStep`, `asddIter`, `isSchwarzProjection_asdd`, `asddStep_error_eq`, `asddIter_error_eq`.
- `\eqref{eq:global_adj}`, `\eqref{eq:additive_adjoints}`: `globalSpatialAdjoint`,
  `localSpatialAdjoint`.
- Theorem 2 (`\label{thm:dd_errs}`, `\eqref{eq:err_dd_only}`): `ddDiscretizationErrStep`,
  `ddIterationErrStep`, `dd_error_decomp`.
- `\eqref{eq:err_be_inf_one_int}`, `\eqref{eq:ParDD_computable_resid}`,
  `\eqref{eq:res_dd_one_time_sub_domain}`: `stpa_error_E1_one_step`,
  `stpa_computable_residual_step`, `stpa_residual_decomp_sub`.
- Theorem 3 (`\label{thm:par_dd_err}`, `\eqref{eq:fine_scale_temporal_error_comps_dd}`):
  `stpaTemporalFineErr`, `stpaSpatialDiscErr`, `stpaSpatialIterErr`, `stpa_error_decomp`,
  `stpa_error_decomp_asdd`.

## Source notes and errata

- In `\eqref{eq:additive_adjoints}` (`Parareal_PDE.tex`, line 1024), the sum over `j = 1..P_s`
  writes $(\phi^p(t_n)|_{\Omega_j}, v)_{ij}$ (repeating overlaps $\Omega_i \cap \Omega_j$ unless
  weighted) and typesets the local adjoint subscript as $\phi_{n,i}^{p,[l]}$ instead of
  $\phi_{n,j}^{p,[l]}$. `localSpatialAdjoint` faithfully implements `\eqref{eq:additive_adjoints}`
  as written; Theorem 2 holds unconditionally since line 1039 defines
  $\mathcal{D}_{k,n}^p := l^n(\phi_n^p) - B^n(U_n^{p,\{k_t,K_s\}}, \phi_n^p) -
  \mathcal{D}_{s,n}^p$.
- In `\eqref{eq:err_be_inf_one_int}` (line 1008) and `\eqref{eq:one_int_dd_b}` /
  `\eqref{eq:one_int_dd}` (lines 1053–1065), the adjoint in the incoming $t_{n-1}^p$ error term
  is typeset as $\phi^p(t_n^p)$ instead of $\phi^p(t_{n-1}^p)$. Integration by parts on
  $[t_{n-1}^p, t_n^p]$ gives $(\phi^p(t_{n-1}^p), u(t_{n-1}^p) - U_{n-1}^{p,\{k_t,K_s\}})_H$
  (`stpa_error_E1_one_step`, `stpa_error_one_step_dd`); this term cancels in
  `\eqref{eq:ParDD_computable_resid}` and telescopes in `\eqref{eq:res_dd_one_time_sub_domain}`.
-/

namespace Papers.arxiv_2111_00606

open scoped InnerProductSpace
open MeasureTheory intervalIntegral

public section
noncomputable section

universe u v

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

section SingleStepBilinearProblem

/-- Single-step backward Euler bilinear form
$B^n(u, v) = (u, v)_H + \Delta t \, a(u, v)$ (`\eqref{eq:bilin_lin_forms_dd}`). -/
def stepBilin (sys : ParabolicSystem H V) (dt : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  sys.ι.gelfandDual.comp sys.ι + dt • sys.a

/-- Unfolding lemma for `stepBilin`. -/
theorem stepBilin_def (sys : ParabolicSystem H V) (dt : ℝ) :
    stepBilin sys dt = sys.ι.gelfandDual.comp sys.ι + dt • sys.a := by unfold stepBilin; rfl

/-- Evaluation formula for `stepBilin`. -/
@[simp] theorem stepBilin_apply (sys : ParabolicSystem H V) (dt : ℝ) (u w : V) :
    stepBilin sys dt u w = ⟪sys.ι u, sys.ι w⟫_ℝ + dt * sys.a u w := by
  rw [stepBilin_def]; simp

/-- Coercivity of `stepBilin sys dt` for every positive step size `dt > 0`. -/
theorem isCoercive_stepBilin (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt) :
    IsCoercive (stepBilin sys dt) := by
  obtain ⟨α, hα, hcoer⟩ := sys.ha
  refine ⟨dt * α, mul_pos hdt hα, fun w ↦ ?_⟩
  rw [stepBilin_apply]
  have h0 : 0 ≤ ⟪sys.ι w, sys.ι w⟫_ℝ := real_inner_self_nonneg
  have ha : dt * α * ‖w‖ * ‖w‖ ≤ dt * sys.a w w := by
    calc dt * α * ‖w‖ * ‖w‖ = dt * (α * ‖w‖ * ‖w‖) := by ring
      _ ≤ dt * sys.a w w := mul_le_mul_of_nonneg_left (hcoer w) hdt.le
  linarith

/-- Single-step backward Euler forcing functional
$l^n(v) = (u_{\mathrm{prev}}, v)_H + \Delta t \, l(v)$ (`\eqref{eq:bilin_lin_forms_dd}`). -/
def stepForcing (sys : ParabolicSystem H V) (dt : ℝ) (uPrev : V) : StrongDual ℝ V :=
  sys.ι.gelfandDual (sys.ι uPrev) + dt • sys.l

/-- Unfolding lemma for `stepForcing`. -/
theorem stepForcing_def (sys : ParabolicSystem H V) (dt : ℝ) (uPrev : V) :
    stepForcing sys dt uPrev = sys.ι.gelfandDual (sys.ι uPrev) + dt • sys.l := by
  unfold stepForcing; rfl

/-- Evaluation formula for `stepForcing`. -/
@[simp] theorem stepForcing_apply (sys : ParabolicSystem H V) (dt : ℝ) (uPrev w : V) :
    stepForcing sys dt uPrev w = ⟪sys.ι uPrev, sys.ι w⟫_ℝ + dt * sys.l w := by
  rw [stepForcing_def]; simp

/-- Exact analytical single-step solution $u_n^{p,\{k_t\}} \in V$
(`\eqref{eq:be_step_bilin form_pn_analytical}`). -/
def stepAnalyticalSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt) (uPrev : V) : V :=
  (isCoercive_stepBilin sys hdt).solutionOfFunctional (stepForcing sys dt uPrev)

/-- Unfolding lemma for `stepAnalyticalSol`. -/
theorem stepAnalyticalSol_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt) (uPrev : V) :
    stepAnalyticalSol sys hdt uPrev =
      (isCoercive_stepBilin sys hdt).solutionOfFunctional (stepForcing sys dt uPrev) := by
  unfold stepAnalyticalSol; rfl

/-- Variational identity characterizing `stepAnalyticalSol`. -/
theorem apply_stepAnalyticalSol_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (uPrev w : V) :
    stepBilin sys dt (stepAnalyticalSol sys hdt uPrev) w = stepForcing sys dt uPrev w := by
  rw [stepAnalyticalSol_def]
  exact (isCoercive_stepBilin sys hdt).apply_solutionOfFunctional_eq
    (stepForcing sys dt uPrev) w

/-- Uniqueness characterization of `stepAnalyticalSol`. -/
theorem eq_stepAnalyticalSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt) {uPrev u : V}
    (hu : ∀ w : V, stepBilin sys dt u w = stepForcing sys dt uPrev w) :
    u = stepAnalyticalSol sys hdt uPrev := by
  rw [stepAnalyticalSol_def]; exact (isCoercive_stepBilin sys hdt).eq_solutionOfFunctional hu

/-- Exact finite element single-step solution $U_n^{p,\{k_t\}} \in V_s$
(`\eqref{eq:be_step_bilin form_pn}`). -/
def stepGalerkinSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (Vs : ClosedSubmodule ℝ V) (uPrev : V) : Vs.toSubmodule :=
  let : CompleteSpace Vs.toSubmodule := Vs.isClosed.completeSpace_coe
  (isCoercive_stepBilin sys hdt).galerkinSolution Vs.toSubmodule (stepForcing sys dt uPrev)

/-- Unfolding lemma for `stepGalerkinSol`. -/
theorem stepGalerkinSol_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (Vs : ClosedSubmodule ℝ V) (uPrev : V) :
    (stepGalerkinSol sys hdt Vs uPrev : V) =
      let : CompleteSpace Vs.toSubmodule := Vs.isClosed.completeSpace_coe
      ((isCoercive_stepBilin sys hdt).galerkinSolution Vs.toSubmodule
        (stepForcing sys dt uPrev) : V) := by
  unfold stepGalerkinSol; rfl

/-- Variational identity characterizing `stepGalerkinSol` on `Vs`. -/
theorem apply_stepGalerkinSol_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (Vs : ClosedSubmodule ℝ V) (uPrev : V) {w : V} (hw : w ∈ Vs) :
    stepBilin sys dt (stepGalerkinSol sys hdt Vs uPrev : V) w = stepForcing sys dt uPrev w := by
  let : CompleteSpace Vs.toSubmodule := Vs.isClosed.completeSpace_coe
  rw [stepGalerkinSol_def]
  exact (isCoercive_stepBilin sys hdt).apply_galerkinSolution_eq Vs.toSubmodule
    (stepForcing sys dt uPrev) hw

/-- Uniqueness characterization of `stepGalerkinSol` in `Vs`. -/
theorem eq_stepGalerkinSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (Vs : ClosedSubmodule ℝ V) {uPrev uCurr : V} (hmem : uCurr ∈ Vs)
    (hu : ∀ w ∈ Vs, stepBilin sys dt uCurr w = stepForcing sys dt uPrev w) :
    uCurr = (stepGalerkinSol sys hdt Vs uPrev : V) := by
  let : CompleteSpace Vs.toSubmodule := Vs.isClosed.completeSpace_coe
  rw [stepGalerkinSol_def]
  exact congrArg Subtype.val ((isCoercive_stepBilin sys hdt).eq_galerkinSolution Vs.toSubmodule
    (u_W := ⟨uCurr, hmem⟩) hu)

end SingleStepBilinearProblem

section SpatialDomainDecomposition

/-- Overlapping spatial domain decomposition setup for `sys : ParabolicSystem H V`
(Section 2.2 & Section 5). -/
structure SpatialDDSetup (sys : ParabolicSystem H V) where
  /-- Number of spatial subdomains $P_s$. -/
  P_s : ℕ
  /-- Positivity $P_s > 0$. -/
  hP_s : 0 < P_s
  /-- Continuous zero-trace subdomain spaces $H_0^1(\Omega_i) \le V$ (zero-extended). -/
  H0 : Fin P_s → ClosedSubmodule ℝ V
  /-- Global fine spatial finite element space $V_s^{q_s} \le V$. -/
  Vs : ClosedSubmodule ℝ V
  /-- Subdomain finite element spaces $V_i^{q_s} \le V$ (zero-extended). -/
  Vi : Fin P_s → ClosedSubmodule ℝ V
  /-- Conformity $V_i^{q_s} \le V_s^{q_s}$. -/
  hVi_le_Vs : ∀ i : Fin P_s, Vi i ≤ Vs
  /-- Trace inclusion $V_i^{q_s} \le H_0^1(\Omega_i)$. -/
  hVi_le_H0 : ∀ i : Fin P_s, Vi i ≤ H0 i
  /-- Overlap $L^2(\Omega_i \cap \Omega_j)$ pairings $(\cdot, \cdot)_{ij}$ on $H$. -/
  overlapInner : Fin P_s → Fin P_s → H →L[ℝ] H →L[ℝ] ℝ
  /-- Overlap restrictions $a_{ij}$ of the elliptic form $a$ to $\Omega_i \cap \Omega_j$. -/
  overlapA : Fin P_s → Fin P_s → V →L[ℝ] V →L[ℝ] ℝ

/-- Restricted single-step form $B_{ij}^n(u, v) = (u, v)_{ij} + \Delta t \, a_{ij}(u, v)$
on $\Omega_i \cap \Omega_j$ (`\eqref{eq:additive_adjoints}`). -/
def overlapStepBilin {sys : ParabolicSystem H V} (dt : ℝ) (setup : SpatialDDSetup sys)
    (i j : Fin setup.P_s) : V →L[ℝ] V →L[ℝ] ℝ :=
  (setup.overlapInner i j).bilinearComp sys.ι sys.ι + dt • setup.overlapA i j

/-- Unfolding lemma for `overlapStepBilin`. -/
theorem overlapStepBilin_def {sys : ParabolicSystem H V} (dt : ℝ) (setup : SpatialDDSetup sys)
    (i j : Fin setup.P_s) :
    overlapStepBilin dt setup i j =
      (setup.overlapInner i j).bilinearComp sys.ι sys.ι + dt • setup.overlapA i j := by
  unfold overlapStepBilin; rfl

/-- Evaluation formula for `overlapStepBilin`. -/
@[simp] theorem overlapStepBilin_apply {sys : ParabolicSystem H V} (dt : ℝ)
    (setup : SpatialDDSetup sys) (i j : Fin setup.P_s) (u w : V) :
    overlapStepBilin dt setup i j u w =
      setup.overlapInner i j (sys.ι u) (sys.ι w) + dt * setup.overlapA i j u w := by
  rw [overlapStepBilin_def]; simp

/-- Subdomain additive Schwarz correction $d_i \in V_i$ solving
$B^n(u_{\mathrm{curr}} + d_i, v) = \ell(v)$ for all $v \in V_i$. -/
def asddLocalCorr (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    (setup.Vi i).toSubmodule :=
  let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
  (isCoercive_stepBilin sys hdt).galerkinSolution (setup.Vi i).toSubmodule
    (ℓ - (stepBilin sys dt) uCurr)

/-- Unfolding lemma for `asddLocalCorr`. -/
theorem asddLocalCorr_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    (asddLocalCorr sys hdt setup ℓ uCurr i : V) =
      let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
      ((isCoercive_stepBilin sys hdt).galerkinSolution (setup.Vi i).toSubmodule
        (ℓ - (stepBilin sys dt) uCurr) : V) := by
  unfold asddLocalCorr; rfl

/-- Every local ASDD correction lies in $V_s$. -/
theorem asddLocalCorr_mem_Vs (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    (asddLocalCorr sys hdt setup ℓ uCurr i : V) ∈ setup.Vs :=
  setup.hVi_le_Vs i (asddLocalCorr sys hdt setup ℓ uCurr i).2

/-- Every local ASDD correction lies in $H_0^1(\Omega_i)$. -/
theorem asddLocalCorr_mem_H0 (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    (asddLocalCorr sys hdt setup ℓ uCurr i : V) ∈ setup.H0 i :=
  setup.hVi_le_H0 i (asddLocalCorr sys hdt setup ℓ uCurr i).2

/-- Globally extended subdomain solution $\Pi_i \widetilde{U}_{n,i}^{\{k_s+1\}} =
u_{\mathrm{curr}} + d_i \in V$ (`\eqref{eq:additive_basic_local}`,
`\eqref{eq:additive_basic_global}`). -/
def asddLocalSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) : V :=
  uCurr + (asddLocalCorr sys hdt setup ℓ uCurr i : V)

/-- Unfolding lemma for `asddLocalSol`. -/
theorem asddLocalSol_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    asddLocalSol sys hdt setup ℓ uCurr i =
      uCurr + (asddLocalCorr sys hdt setup ℓ uCurr i : V) := by
  unfold asddLocalSol; rfl

/-- Boundary-matching inclusion
$\Pi_i \widetilde{U}_{n,i}^{\{k_s+1\}} - u_{\mathrm{curr}} \in V_i$. -/
theorem asddLocalSol_sub_mem_Vi (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    asddLocalSol sys hdt setup ℓ uCurr i - uCurr ∈ setup.Vi i := by
  rw [asddLocalSol_def, add_sub_cancel_left]; exact (asddLocalCorr sys hdt setup ℓ uCurr i).2

/-- Trace inclusion $\Pi_i \widetilde{U}_{n,i}^{\{k_s+1\}} - u_{\mathrm{curr}} \in
H_0^1(\Omega_i)$. -/
theorem asddLocalSol_sub_mem_H0 (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s) :
    asddLocalSol sys hdt setup ℓ uCurr i - uCurr ∈ setup.H0 i :=
  setup.hVi_le_H0 i (asddLocalSol_sub_mem_Vi sys hdt setup ℓ uCurr i)

/-- Subdomain variational identity `\eqref{eq:additive_basic_local}`:
$B^n(\Pi_i \widetilde{U}_{n,i}^{\{k_s+1\}}, v) = \ell(v)$ for all $v \in V_i$. -/
theorem apply_asddLocalSol_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s)
    {w : V} (hw : w ∈ setup.Vi i) :
    stepBilin sys dt (asddLocalSol sys hdt setup ℓ uCurr i) w = ℓ w := by
  let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
  rw [asddLocalSol_def, map_add, add_apply, asddLocalCorr_def]
  have h := (isCoercive_stepBilin sys hdt).apply_galerkinSolution_eq (setup.Vi i).toSubmodule
    (ℓ - (stepBilin sys dt) uCurr) hw
  simp only [sub_apply] at h; linarith

/-- Uniqueness characterization of `asddLocalSol` in $u_{\mathrm{curr}} + V_i$. -/
theorem eq_asddLocalSol (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (ℓ : StrongDual ℝ V) (uCurr : V) (i : Fin setup.P_s)
    {uTilde : V} (hmem : uTilde - uCurr ∈ setup.Vi i)
    (hu : ∀ w ∈ setup.Vi i, stepBilin sys dt uTilde w = ℓ w) :
    uTilde = asddLocalSol sys hdt setup ℓ uCurr i := by
  let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
  have hcorr : uTilde - uCurr = (asddLocalCorr sys hdt setup ℓ uCurr i : V) := by
    rw [asddLocalCorr_def]
    refine congrArg Subtype.val ((isCoercive_stepBilin sys hdt).eq_galerkinSolution
      (setup.Vi i).toSubmodule (u_W := ⟨uTilde - uCurr, hmem⟩) fun w hw ↦ ?_)
    simp only [map_sub, sub_apply]; linarith [hu w hw]
  rw [asddLocalSol_def, ← hcorr, add_sub_cancel]

/-- One global ASDD sweep (`\eqref{eq:additive_basic_global}`):
$U_n^{\{k_s+1\}} = (1 - \tau P_s) U_n^{\{k_s\}} + \tau \sum_{i=1}^{P_s}
\Pi_i \widetilde{U}_{n,i}^{\{k_s+1\}}$. -/
def asddStep (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (uCurr : V) : V :=
  (1 - τ * (setup.P_s : ℝ)) • uCurr +
    τ • ∑ i : Fin setup.P_s, asddLocalSol sys hdt setup ℓ uCurr i

/-- Unfolding lemma for `asddStep`. -/
theorem asddStep_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (uCurr : V) :
    asddStep sys hdt setup τ ℓ uCurr =
      (1 - τ * (setup.P_s : ℝ)) • uCurr +
        τ • ∑ i : Fin setup.P_s, asddLocalSol sys hdt setup ℓ uCurr i := by
  unfold asddStep; rfl

/-- Correction form: $U_n^{\{k_s+1\}} = U_n^{\{k_s\}} + \tau \sum_{i=1}^{P_s} d_i$. -/
theorem asddStep_eq_add_sum_corr (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (uCurr : V) :
    asddStep sys hdt setup τ ℓ uCurr =
      uCurr + τ • ∑ i : Fin setup.P_s, (asddLocalCorr sys hdt setup ℓ uCurr i : V) := by
  rw [asddStep_def]; simp_rw [asddLocalSol_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ setup.P_s uCurr, smul_add, smul_smul, ← add_assoc, ← add_smul]
  have hcoeff : (1 - τ * (setup.P_s : ℝ)) + τ * (setup.P_s : ℝ) = 1 := by ring
  rw [hcoeff, one_smul]

/-- `asddStep` preserves membership in $V_s$. -/
theorem asddStep_mem_Vs (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V)
    {uCurr : V} (hu : uCurr ∈ setup.Vs) :
    asddStep sys hdt setup τ ℓ uCurr ∈ setup.Vs := by
  rw [asddStep_eq_add_sum_corr]
  refine setup.Vs.add_mem hu (setup.Vs.smul_mem τ ?_)
  exact setup.Vs.toSubmodule.sum_mem fun i _ ↦ asddLocalCorr_mem_Vs sys hdt setup ℓ uCurr i

/-- Multi-iteration ASDD sequence `k_s ↦ U_n^{\{k_s\}}` starting from `u₀` (Algorithm 2). -/
def asddIter (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (u₀ : V) : ℕ → V
  | 0 => u₀
  | k + 1 => asddStep sys hdt setup τ ℓ (asddIter sys hdt setup τ ℓ u₀ k)

/-- Value of `asddIter` at iteration `0`. -/
@[simp] theorem asddIter_zero (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (u₀ : V) :
    asddIter sys hdt setup τ ℓ u₀ 0 = u₀ := by simp [asddIter]

/-- Step recurrence of `asddIter` at `k + 1`. -/
@[simp] theorem asddIter_succ (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (u₀ : V) (k : ℕ) :
    asddIter sys hdt setup τ ℓ u₀ (k + 1) =
      asddStep sys hdt setup τ ℓ (asddIter sys hdt setup τ ℓ u₀ k) := by simp [asddIter]

/-- `asddIter` remains in $V_s$ whenever $u_0 \in V_s$. -/
theorem asddIter_mem_Vs (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) {u₀ : V} (hu₀ : u₀ ∈ setup.Vs) :
    ∀ k : ℕ, asddIter sys hdt setup τ ℓ u₀ k ∈ setup.Vs
  | 0 => hu₀
  | k + 1 => asddStep_mem_Vs sys hdt setup τ ℓ (asddIter_mem_Vs sys hdt setup τ ℓ hu₀ k)

/-- Subdomain Galerkin projection $P_i : V \to_L V_i$ associated with `stepBilin sys dt`. -/
def asddSubdomainProj (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (i : Fin setup.P_s) : V →L[ℝ] (setup.Vi i).toSubmodule :=
  let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
  ((isCoercive_stepBilin sys hdt).galerkinSolution (setup.Vi i).toSubmodule).comp
    (stepBilin sys dt)

/-- Unfolding lemma for `asddSubdomainProj`. -/
theorem asddSubdomainProj_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (i : Fin setup.P_s) :
    asddSubdomainProj sys hdt setup i =
      let : CompleteSpace (setup.Vi i).toSubmodule := (setup.Vi i).isClosed.completeSpace_coe
      ((isCoercive_stepBilin sys hdt).galerkinSolution (setup.Vi i).toSubmodule).comp
        (stepBilin sys dt) := by
  unfold asddSubdomainProj; rfl

/-- Local restricted bilinear form `b_i` on `(setup.Vi i).toSubmodule` for
`Matrix.IsSchwarzProjection`. -/
def asddLocalBilin (sys : ParabolicSystem H V) (dt : ℝ) (setup : SpatialDDSetup sys)
    (i : Fin setup.P_s) :
    (setup.Vi i).toSubmodule →ₗ[ℝ] (setup.Vi i).toSubmodule →ₗ[ℝ] ℝ :=
  ((stepBilin sys dt).bilinearComp (setup.Vi i).toSubmodule.subtypeL
    (setup.Vi i).toSubmodule.subtypeL).toLinearMap₁₂

/-- Unfolding lemma for `asddLocalBilin`. -/
theorem asddLocalBilin_def (sys : ParabolicSystem H V) (dt : ℝ) (setup : SpatialDDSetup sys)
    (i : Fin setup.P_s) :
    asddLocalBilin sys dt setup i =
      ((stepBilin sys dt).bilinearComp (setup.Vi i).toSubmodule.subtypeL
        (setup.Vi i).toSubmodule.subtypeL).toLinearMap₁₂ := by
  unfold asddLocalBilin; rfl

/-- The ASDD projections satisfy `Matrix.IsSchwarzProjection` for `stepBilin sys dt`. -/
theorem isSchwarzProjection_asdd (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) :
    Matrix.IsSchwarzProjection (stepBilin sys dt).toLinearMap₁₂
      (fun i ↦ (setup.Vi i).toSubmodule.subtypeL.toLinearMap)
      (asddLocalBilin sys dt setup)
      (fun i ↦ (asddSubdomainProj sys hdt setup i).toLinearMap) := by
  let : ∀ i : Fin setup.P_s, CompleteSpace (setup.Vi i).toSubmodule :=
    fun i ↦ (setup.Vi i).isClosed.completeSpace_coe
  intro i u w; dsimp only; rw [asddLocalBilin_def, asddSubdomainProj_def]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  exact (isCoercive_stepBilin sys hdt).apply_galerkinSolution_eq (setup.Vi i).toSubmodule
    ((stepBilin sys dt) u) w.2

/-- Schwarz error propagation for one ASDD sweep:
$u_{\mathrm{FEM}} - U_n^{\{k_s+1\}} = (I - \tau P_{\mathrm{ad}})(u_{\mathrm{FEM}} -
U_n^{\{k_s\}})$, where $P_{\mathrm{ad}} = \mathrm{additiveSchwarzOp}\,R\,P$. -/
theorem asddStep_error_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (uCurr : V) :
    let : CompleteSpace setup.Vs.toSubmodule := setup.Vs.isClosed.completeSpace_coe
    let uFEM : V := ((isCoercive_stepBilin sys hdt).galerkinSolution setup.Vs.toSubmodule ℓ : V)
    let R : ∀ i : Fin setup.P_s, (setup.Vi i).toSubmodule →ₗ[ℝ] V :=
      fun i ↦ (setup.Vi i).toSubmodule.subtypeL.toLinearMap
    let P : ∀ i : Fin setup.P_s, V →ₗ[ℝ] (setup.Vi i).toSubmodule :=
      fun i ↦ (asddSubdomainProj sys hdt setup i).toLinearMap
    uFEM - asddStep sys hdt setup τ ℓ uCurr =
      (uFEM - uCurr) - τ • Matrix.additiveSchwarzOp R P (uFEM - uCurr) := by
  intro _ uFEM R P
  let : ∀ i : Fin setup.P_s, CompleteSpace (setup.Vi i).toSubmodule :=
    fun i ↦ (setup.Vi i).isClosed.completeSpace_coe
  have hcorr_eq : ∀ i : Fin setup.P_s,
      asddLocalCorr sys hdt setup ℓ uCurr i =
        asddSubdomainProj sys hdt setup i (uFEM - uCurr) := by
    intro i; rw [asddLocalCorr, asddSubdomainProj_def, ContinuousLinearMap.comp_apply]; symm
    refine (isCoercive_stepBilin sys hdt).eq_galerkinSolution (setup.Vi i).toSubmodule
      fun w hw ↦ ?_
    have hfem := (isCoercive_stepBilin sys hdt).apply_galerkinSolution_eq setup.Vs.toSubmodule ℓ
      (setup.hVi_le_Vs i hw)
    have hsub : (ℓ - (stepBilin sys dt) uCurr) w = (stepBilin sys dt) (uFEM - uCurr) w := by
      simp only [sub_apply, map_sub]; linarith
    rw [IsCoercive.apply_galerkinSolution_eq _ _ _ hw, ← hsub]
  rw [asddStep_eq_add_sum_corr, Matrix.additiveSchwarzOp_apply]
  have hsum : (∑ i : Fin setup.P_s, (asddLocalCorr sys hdt setup ℓ uCurr i : V)) =
      ∑ i : Fin setup.P_s, R i (P i (uFEM - uCurr)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcorr_eq i]; rfl
  rw [hsum]; abel

/-- Iterated Schwarz error propagation:
$u_{\mathrm{FEM}} - U_n^{\{k_s\}} = (I - \tau P_{\mathrm{ad}})^{k_s}(u_{\mathrm{FEM}} - u_0)$.
-/
theorem asddIter_error_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (ℓ : StrongDual ℝ V) (u₀ : V) (k_s : ℕ) :
    let : CompleteSpace setup.Vs.toSubmodule := setup.Vs.isClosed.completeSpace_coe
    let uFEM : V := ((isCoercive_stepBilin sys hdt).galerkinSolution setup.Vs.toSubmodule ℓ : V)
    let R : ∀ i : Fin setup.P_s, (setup.Vi i).toSubmodule →ₗ[ℝ] V :=
      fun i ↦ (setup.Vi i).toSubmodule.subtypeL.toLinearMap
    let P : ∀ i : Fin setup.P_s, V →ₗ[ℝ] (setup.Vi i).toSubmodule :=
      fun i ↦ (asddSubdomainProj sys hdt setup i).toLinearMap
    let T : V →ₗ[ℝ] V := LinearMap.id - τ • Matrix.additiveSchwarzOp R P
    uFEM - asddIter sys hdt setup τ ℓ u₀ k_s = (T ^ k_s) (uFEM - u₀) := by
  intro _ uFEM R P T
  induction k_s with
  | zero => simp
  | succ k ih =>
      rw [asddIter_succ, asddStep_error_eq sys hdt setup τ ℓ
        (asddIter sys hdt setup τ ℓ u₀ k), ih, pow_succ']
      rfl

end SpatialDomainDecomposition

section SpatialAdjointsAndTheorem2

/-- Global spatial adjoint solution $\phi_n^p \in V$ solving
$B^n(v, \phi_n^p) = (\phi^p(t_n), v)_H$ for all $v \in V$ (`\eqref{eq:global_adj}`). -/
def globalSpatialAdjoint (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt) (φ_tn : V) : V :=
  (isCoercive_stepBilin sys hdt).adjointDualSolution sys.ι (sys.ι φ_tn)

/-- Unfolding lemma for `globalSpatialAdjoint`. -/
theorem globalSpatialAdjoint_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (φ_tn : V) :
    globalSpatialAdjoint sys hdt φ_tn =
      (isCoercive_stepBilin sys hdt).adjointDualSolution sys.ι (sys.ι φ_tn) := by
  unfold globalSpatialAdjoint; rfl

/-- Variational identity characterizing `globalSpatialAdjoint` (`\eqref{eq:global_adj}`). -/
theorem apply_globalSpatialAdjoint_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (φ_tn w : V) :
    stepBilin sys dt w (globalSpatialAdjoint sys hdt φ_tn) = ⟪sys.ι φ_tn, sys.ι w⟫_ℝ := by
  rw [globalSpatialAdjoint_def]
  exact (isCoercive_stepBilin sys hdt).apply_adjointDualSolution_eq sys.ι (sys.ι φ_tn) w

/-- Uniqueness characterization of `globalSpatialAdjoint`. -/
theorem eq_globalSpatialAdjoint (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    {φ_tn ψ : V} (hψ : ∀ w : V, stepBilin sys dt w ψ = ⟪sys.ι φ_tn, sys.ι w⟫_ℝ) :
    ψ = globalSpatialAdjoint sys hdt φ_tn := by
  rw [globalSpatialAdjoint_def]
  exact (isCoercive_stepBilin sys hdt).eq_adjointDualSolution sys.ι hψ

private def localSpatialAdjointRhs (sys : ParabolicSystem H V) (dt : ℝ)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) (S : V) :
    StrongDual ℝ (setup.H0 i).toSubmodule :=
  τ • ∑ j : Fin setup.P_s,
    (((setup.overlapInner i j (sys.ι φ_tn)).comp sys.ι).comp (setup.H0 i).toSubmodule.subtypeL -
      ((overlapStepBilin dt setup i j).flip S).comp (setup.H0 i).toSubmodule.subtypeL)

private lemma localSpatialAdjointRhs_apply (sys : ParabolicSystem H V) (dt : ℝ)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) (S : V)
    (w : (setup.H0 i).toSubmodule) :
    localSpatialAdjointRhs sys dt setup τ φ_tn i S w =
      τ * ∑ j : Fin setup.P_s, (setup.overlapInner i j (sys.ι φ_tn) (sys.ι (w : V)) -
        overlapStepBilin dt setup i j (w : V) S) := by
  simp [localSpatialAdjointRhs, smul_eq_mul]

private def localSpatialAdjointStep (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) (S : V) :
    (setup.H0 i).toSubmodule :=
  let : CompleteSpace (setup.H0 i).toSubmodule := (setup.H0 i).isClosed.completeSpace_coe
  let hBi := ((isCoercive_stepBilin sys hdt).restrictSubmodule (setup.H0 i).toSubmodule).flip
  hBi.solutionOfFunctional (localSpatialAdjointRhs sys dt setup τ φ_tn i S)

private lemma apply_localSpatialAdjointStep_eq (sys : ParabolicSystem H V) {dt : ℝ}
    (hdt : 0 < dt) (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s)
    (S : V) (w : (setup.H0 i).toSubmodule) :
    stepBilin sys dt (w : V) (localSpatialAdjointStep sys hdt setup τ φ_tn i S : V) =
      τ * ∑ j : Fin setup.P_s, (setup.overlapInner i j (sys.ι φ_tn) (sys.ι (w : V)) -
        overlapStepBilin dt setup i j (w : V) S) := by
  let : CompleteSpace (setup.H0 i).toSubmodule := (setup.H0 i).isClosed.completeSpace_coe
  unfold localSpatialAdjointStep
  have h := (((isCoercive_stepBilin sys hdt).restrictSubmodule
    (setup.H0 i).toSubmodule).flip).apply_solutionOfFunctional_eq
    (localSpatialAdjointRhs sys dt setup τ φ_tn i S) w
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply, localSpatialAdjointRhs_apply] using h

private lemma eq_localSpatialAdjointStep (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) (S : V)
    {ψ : (setup.H0 i).toSubmodule}
    (hψ : ∀ w ∈ setup.H0 i, stepBilin sys dt w (ψ : V) = τ * ∑ j : Fin setup.P_s,
      (setup.overlapInner i j (sys.ι φ_tn) (sys.ι w) - overlapStepBilin dt setup i j w S)) :
    ψ = localSpatialAdjointStep sys hdt setup τ φ_tn i S := by
  let : CompleteSpace (setup.H0 i).toSubmodule := (setup.H0 i).isClosed.completeSpace_coe
  unfold localSpatialAdjointStep
  refine (((isCoercive_stepBilin sys hdt).restrictSubmodule
    (setup.H0 i).toSubmodule).flip).eq_solutionOfFunctional fun w ↦ ?_
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply, localSpatialAdjointRhs_apply] using hψ w.1 w.2

private def localSpatialAdjointSumAbove (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) :
    ℕ → (setup.H0 i).toSubmodule
  | 0 => 0
  | r + 1 =>
      let prev := localSpatialAdjointSumAbove sys hdt setup τ φ_tn i r
      prev + localSpatialAdjointStep sys hdt setup τ φ_tn i (prev : V)

private lemma localSpatialAdjointSumAbove_eq_sum (sys : ParabolicSystem H V) {dt : ℝ}
    (hdt : 0 < dt) (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (i : Fin setup.P_s) :
    ∀ r : ℕ, (localSpatialAdjointSumAbove sys hdt setup τ φ_tn i r : V) =
      ∑ r' ∈ Finset.range r, (localSpatialAdjointStep sys hdt setup τ φ_tn i
        (localSpatialAdjointSumAbove sys hdt setup τ φ_tn i r' : V) : V)
  | 0 => by simp [localSpatialAdjointSumAbove]
  | r + 1 => by
      have ih := localSpatialAdjointSumAbove_eq_sum sys hdt setup τ φ_tn i r
      simp only [localSpatialAdjointSumAbove, Submodule.coe_add, Finset.sum_range_succ]
      exact congrArg₂ (· + ·) ih rfl

/-- Backward-recursive local spatial adjoint $\phi_{n,i}^{p,[k_s+1]} \in H_0^1(\Omega_i)$ for
`k_s : Fin K_s` (`\eqref{eq:additive_adjoints}`), solved backward from `K_s - 1` down to `0`. -/
def localSpatialAdjoint (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ) (i : Fin setup.P_s)
    (k_s : Fin K_s) : (setup.H0 i).toSubmodule :=
  localSpatialAdjointStep sys hdt setup τ φ_tn i
    (localSpatialAdjointSumAbove sys hdt setup τ φ_tn i (K_s - 1 - k_s.val) : V)

private lemma sum_localSpatialAdjoint_eq_filter (sys : ParabolicSystem H V) {dt : ℝ}
    (hdt : 0 < dt) (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (i : Fin setup.P_s) (k_s : Fin K_s) :
    (localSpatialAdjointSumAbove sys hdt setup τ φ_tn i (K_s - 1 - k_s.val) : V) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin K_s ↦ k_s < l),
        (localSpatialAdjoint sys hdt setup τ φ_tn K_s i l : V) := by
  rw [localSpatialAdjointSumAbove_eq_sum]
  refine Finset.sum_bij (fun r' hr' ↦ ⟨K_s - 1 - r', by rw [Finset.mem_range] at hr'; omega⟩)
    (fun r' hr' ↦ by rw [Finset.mem_range] at hr'
                     simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      rw [Finset.mem_range] at hr₁ hr₂
      have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl
      exact ⟨K_s - 1 - l.val, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
    (fun r' hr' ↦ by
      rw [Finset.mem_range] at hr'; unfold localSpatialAdjoint; congr 4; dsimp; omega)

/-- Defining variational identity `\eqref{eq:additive_adjoints}` for `localSpatialAdjoint`. -/
theorem localSpatialAdjoint_eq (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ) (i : Fin setup.P_s)
    (k_s : Fin K_s) {w : V} (hw : w ∈ setup.H0 i) :
    stepBilin sys dt w (localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s : V) =
      τ * ∑ j : Fin setup.P_s,
        (setup.overlapInner i j (sys.ι φ_tn) (sys.ι w) -
          overlapStepBilin dt setup i j w
            (∑ l ∈ Finset.univ.filter (fun l : Fin K_s ↦ k_s < l),
              (localSpatialAdjoint sys hdt setup τ φ_tn K_s i l : V))) := by
  rw [← sum_localSpatialAdjoint_eq_filter]
  exact apply_localSpatialAdjointStep_eq sys hdt setup τ φ_tn i _ ⟨w, hw⟩

/-- Uniqueness of any family `ψ : Fin K_s → (setup.H0 i).toSubmodule` solving
`\eqref{eq:additive_adjoints}` for all `k_s : Fin K_s`. -/
theorem eq_localSpatialAdjoint (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ) (i : Fin setup.P_s)
    (ψ : Fin K_s → (setup.H0 i).toSubmodule)
    (hψ : ∀ (k_s : Fin K_s) {w : V}, w ∈ setup.H0 i →
      stepBilin sys dt w (ψ k_s : V) =
        τ * ∑ j : Fin setup.P_s,
          (setup.overlapInner i j (sys.ι φ_tn) (sys.ι w) -
            overlapStepBilin dt setup i j w
              (∑ l ∈ Finset.univ.filter (fun l : Fin K_s ↦ k_s < l), (ψ l : V)))) :
    ∀ k_s : Fin K_s, ψ k_s = localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s := by
  have hrev : ∀ r : ℕ, ∀ k_s : Fin K_s, K_s - 1 - k_s.val = r →
      ψ k_s = localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
        intro k_s hk
        have hsum_eq :
            (∑ l ∈ Finset.univ.filter (fun l : Fin K_s ↦ k_s < l), (ψ l : V)) =
              (localSpatialAdjointSumAbove sys hdt setup τ φ_tn i (K_s - 1 - k_s.val) : V) := by
          rw [sum_localSpatialAdjoint_eq_filter]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hl
          exact congrArg Subtype.val (ih (K_s - 1 - l.val) (by omega) l rfl)
        unfold localSpatialAdjoint
        refine eq_localSpatialAdjointStep sys hdt setup τ φ_tn i _ fun w hw ↦ ?_
        rw [← hsum_eq]; exact hψ k_s hw
  exact fun k_s ↦ hrev (K_s - 1 - k_s.val) k_s rfl

/-- Domain decomposition spatial discretization error $\mathcal{D}_{s,n}^p$
(Theorem 2, `\eqref{eq:err_dd_only}`), using $B_i^n(\widetilde{U}_{n,i}^{\{k_s\}},
\phi_{n,i}^{p,[k_s]}) = B^n(\Pi_i \widetilde{U}_{n,i}^{\{k_s\}}, \phi_{n,i}^{p,[k_s]})$
for $\phi_{n,i}^{p,[k_s]} \in H_0^1(\Omega_i)$. -/
def ddDiscretizationErrStep (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (ℓ : StrongDual ℝ V) (u₀ : V) : ℝ :=
  ∑ i : Fin setup.P_s, ∑ k_s : Fin K_s,
    (ℓ (localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s : V) -
      stepBilin sys dt (asddLocalSol sys hdt setup ℓ (asddIter sys hdt setup τ ℓ u₀ k_s) i)
        (localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s : V))

/-- Unfolding lemma for `ddDiscretizationErrStep`. -/
theorem ddDiscretizationErrStep_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (ℓ : StrongDual ℝ V) (u₀ : V) :
    ddDiscretizationErrStep sys hdt setup τ φ_tn K_s ℓ u₀ =
      ∑ i : Fin setup.P_s, ∑ k_s : Fin K_s,
        (ℓ (localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s : V) -
          stepBilin sys dt (asddLocalSol sys hdt setup ℓ (asddIter sys hdt setup τ ℓ u₀ k_s) i)
            (localSpatialAdjoint sys hdt setup τ φ_tn K_s i k_s : V)) := by
  unfold ddDiscretizationErrStep; rfl

/-- Domain decomposition iteration error $\mathcal{D}_{k,n}^p = \ell(\phi_n^p) -
B^n(U_n^{\{K_s\}}, \phi_n^p) - \mathcal{D}_{s,n}^p$ (Theorem 2, `\eqref{eq:err_dd_only}`). -/
def ddIterationErrStep (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (ℓ : StrongDual ℝ V) (u₀ : V) : ℝ :=
  ℓ (globalSpatialAdjoint sys hdt φ_tn) -
    stepBilin sys dt (asddIter sys hdt setup τ ℓ u₀ K_s) (globalSpatialAdjoint sys hdt φ_tn) -
    ddDiscretizationErrStep sys hdt setup τ φ_tn K_s ℓ u₀

/-- Unfolding lemma for `ddIterationErrStep`. -/
theorem ddIterationErrStep_def (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (ℓ : StrongDual ℝ V) (u₀ : V) :
    ddIterationErrStep sys hdt setup τ φ_tn K_s ℓ u₀ =
      ℓ (globalSpatialAdjoint sys hdt φ_tn) -
        stepBilin sys dt (asddIter sys hdt setup τ ℓ u₀ K_s)
          (globalSpatialAdjoint sys hdt φ_tn) -
        ddDiscretizationErrStep sys hdt setup τ φ_tn K_s ℓ u₀ := by
  unfold ddIterationErrStep; rfl

/-- **Theorem 2** (`\label{thm:dd_errs}`, `\eqref{eq:err_dd_only}`):
$\mathcal{E}_{II} = (u_n^{p,\{k_t\}} - U_n^{p,\{k_t,K_s\}}, \phi^p(t_n))_H =
\mathcal{D}_{k,n}^p + \mathcal{D}_{s,n}^p$. -/
theorem dd_error_decomp (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ)
    (ℓ : StrongDual ℝ V) (u₀ : V) :
    ⟪sys.ι ((isCoercive_stepBilin sys hdt).solutionOfFunctional ℓ -
        asddIter sys hdt setup τ ℓ u₀ K_s), sys.ι φ_tn⟫_ℝ =
      ddIterationErrStep sys hdt setup τ φ_tn K_s ℓ u₀ +
        ddDiscretizationErrStep sys hdt setup τ φ_tn K_s ℓ u₀ := by
  let uAna := (isCoercive_stepBilin sys hdt).solutionOfFunctional ℓ
  let φ_n := globalSpatialAdjoint sys hdt φ_tn
  have hadj : stepBilin sys dt (uAna - asddIter sys hdt setup τ ℓ u₀ K_s) φ_n =
      ⟪sys.ι φ_tn, sys.ι (uAna - asddIter sys hdt setup τ ℓ u₀ K_s)⟫_ℝ :=
    apply_globalSpatialAdjoint_eq sys hdt φ_tn _
  have hana : stepBilin sys dt uAna φ_n = ℓ φ_n :=
    (isCoercive_stepBilin sys hdt).apply_solutionOfFunctional_eq ℓ φ_n
  rw [real_inner_comm, ← hadj, map_sub, sub_apply, hana, ddIterationErrStep_def]; ring

/-- Symmetric inner-product orientation of Theorem 2 with
`stepForcing`. -/
theorem dd_error_decomp_stepForcing (sys : ParabolicSystem H V) {dt : ℝ} (hdt : 0 < dt)
    (setup : SpatialDDSetup sys) (τ : ℝ) (φ_tn : V) (K_s : ℕ) (uPrev u₀ : V) :
    ⟪sys.ι φ_tn, sys.ι (stepAnalyticalSol sys hdt uPrev -
        asddIter sys hdt setup τ (stepForcing sys dt uPrev) u₀ K_s)⟫_ℝ =
      ddIterationErrStep sys hdt setup τ φ_tn K_s (stepForcing sys dt uPrev) u₀ +
        ddDiscretizationErrStep sys hdt setup τ φ_tn K_s (stepForcing sys dt uPrev) u₀ := by
  rw [real_inner_comm, stepAnalyticalSol_def]
  exact dd_error_decomp sys hdt setup τ φ_tn K_s (stepForcing sys dt uPrev) u₀

end SpatialAdjointsAndTheorem2

section ResidualAndErrorSplitting

/-- Single-step error accumulation `\eqref{eq:one_int_dd}` for any spatial value `wCurr : V`
with left-endpoint adjoint $\phi^p(t_{n-1}^p)$. -/
theorem stpa_error_one_step_dd (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (uPrev wCurr : V)
    (hIoc_sub : Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : IntervalIntegrable
      (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - 0)⟫_ℝ + ⟪sys.ι (φDot t), sys.ι (u t - wCurr)⟫_ℝ)
      volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ (grid.t n.succ)), sys.ι (u (grid.t n.succ) - wCurr)⟫_ℝ =
      ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - uPrev)⟫_ℝ +
        implicitEulerResidualStep sys grid n uPrev wCurr φ := by
  have hslab := slab_error_accumulation sys grid n hu_sol hφ_sol hu_cont hφ_cont hu_deriv
    hφ_deriv (uSlab := fun _ ↦ wCurr) (uDotSlab := fun _ ↦ 0) continuousOn_const
    (fun t _ ↦ by simpa only [map_zero] using hasDerivAt_const t (sys.ι wCurr)) hIoc_sub hint
  rw [slabResidual_def] at hslab
  simp only [map_zero, inner_zero_left, sub_zero, map_sub, inner_sub_right] at hslab
  rw [implicitEulerResidualStep_def]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  have h1 : ⟪sys.ι wCurr, sys.ι (φ (grid.t n.castSucc))⟫_ℝ =
      ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι wCurr⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪sys.ι uPrev, sys.ι (φ (grid.t n.castSucc))⟫_ℝ =
      ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι uPrev⟫_ℝ := real_inner_comm _ _
  linarith

/-- Single-step $\mathcal{E}_I$ accumulation (`\eqref{eq:err_be_inf_one_int}` with left-endpoint
adjoint $\phi^p(t_{n-1}^p)$): $(\phi^p(t_n^p), u(t_n^p) - u_n^{p,\{k_t\}})_H =
(\phi^p(t_{n-1}^p), u(t_{n-1}^p) - U_{n-1}^{p,\{k_t,K_s\}})_H +
\mathcal{R}_n^p(u_n^{p,\{k_t\}}, \phi^p)$. -/
theorem stpa_error_E1_one_step (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (uPrev : V)
    (hIoc_sub : Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : IntervalIntegrable
      (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - 0)⟫_ℝ +
        ⟪sys.ι (φDot t), sys.ι (u t - stepAnalyticalSol sys (grid.dt_pos n) uPrev)⟫_ℝ)
      volume (grid.t n.castSucc) (grid.t n.succ)) :
    ⟪sys.ι (φ (grid.t n.succ)),
        sys.ι (u (grid.t n.succ) - stepAnalyticalSol sys (grid.dt_pos n) uPrev)⟫_ℝ =
      ⟪sys.ι (φ (grid.t n.castSucc)), sys.ι (u (grid.t n.castSucc) - uPrev)⟫_ℝ +
        implicitEulerResidualStep sys grid n uPrev
          (stepAnalyticalSol sys (grid.dt_pos n) uPrev) φ :=
  stpa_error_one_step_dd sys grid n hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv
    uPrev (stepAnalyticalSol sys (grid.dt_pos n) uPrev) hIoc_sub hint

/-- **Computable residual identity** (`\eqref{eq:ParDD_computable_resid}`):
$\mathcal{R}_n^p(u_n^{p,\{k_t\}}, \phi^p) =
\mathcal{R}_n^p(U_n^{p,\{k_t,K_s\}}, \phi^p) - \mathcal{D}_{k,n}^p - \mathcal{D}_{s,n}^p$. -/
theorem stpa_computable_residual_step (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) {φ φDot : ℝ → V}
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hφ_cont : ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_deriv : ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (hIoc_sub : Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ) (uPrev u₀ : V)
    (hint_dot : IntervalIntegrable
      (fun t ↦ ⟪sys.ι (φDot t),
        sys.ι (stepAnalyticalSol sys (grid.dt_pos n) uPrev -
          asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) uPrev) u₀ K_s)⟫_ℝ)
      volume (grid.t n.castSucc) (grid.t n.succ))
    (hint_ana : IntervalIntegrable
      (fun t ↦ sys.l (φ t) - sys.a (stepAnalyticalSol sys (grid.dt_pos n) uPrev) (φ t))
      volume (grid.t n.castSucc) (grid.t n.succ))
    (hint_dd : IntervalIntegrable
      (fun t ↦ sys.l (φ t) -
        sys.a (asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) uPrev) u₀ K_s)
          (φ t))
      volume (grid.t n.castSucc) (grid.t n.succ)) :
    implicitEulerResidualStep sys grid n uPrev
        (stepAnalyticalSol sys (grid.dt_pos n) uPrev) φ =
      implicitEulerResidualStep sys grid n uPrev
        (asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) uPrev) u₀ K_s) φ -
        ddIterationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ)) K_s
          (stepForcing sys (grid.dt n) uPrev) u₀ -
        ddDiscretizationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ)) K_s
          (stepForcing sys (grid.dt n) uPrev) u₀ := by
  let t₀ := grid.t n.castSucc; let t₁ := grid.t n.succ
  let uAna := stepAnalyticalSol sys (grid.dt_pos n) uPrev
  let uKs := asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) uPrev) u₀ K_s
  let d : V := uAna - uKs
  have hle : t₀ ≤ t₁ := grid.node_le_succ n
  have hftc : (∫ t in t₀..t₁, ⟪sys.ι (φDot t), sys.ι d⟫_ℝ) =
      ⟪sys.ι (φ t₁), sys.ι d⟫_ℝ - ⟪sys.ι (φ t₀), sys.ι d⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hφ_cont.inner continuousOn_const)
      (fun t ht ↦ by simpa only [inner_zero_right, zero_add] using
        (hφ_deriv t ht).inner ℝ (hasDerivAt_const t (sys.ι d))) hint_dot
  rw [isWeakAdjointSolutionOn_iff] at hφ_sol
  have hpt : ∀ t ∈ Set.Ioc t₀ t₁, ⟪sys.ι (φDot t), sys.ι d⟫_ℝ =
      (sys.l (φ t) - sys.a uKs (φ t)) - (sys.l (φ t) - sys.a uAna (φ t)) := fun t ht ↦ by
    have hadj := hφ_sol t (hIoc_sub ht) d
    have hneg : ⟪-sys.ι (φDot t), sys.ι d⟫_ℝ = -⟪sys.ι (φDot t), sys.ι d⟫_ℝ :=
      inner_neg_left _ _
    have hlin : sys.a d (φ t) = sys.a uAna (φ t) - sys.a uKs (φ t) := by simp [d, map_sub]
    linarith
  have hint_eq : (∫ t in t₀..t₁, ⟪sys.ι (φDot t), sys.ι d⟫_ℝ) =
      (∫ t in t₀..t₁, sys.l (φ t) - sys.a uKs (φ t)) -
        (∫ t in t₀..t₁, sys.l (φ t) - sys.a uAna (φ t)) := by
    rw [← intervalIntegral.integral_sub hint_dd hint_ana]
    exact intervalIntegral.integral_congr_ae
      (MeasureTheory.ae_of_all _ fun t ht ↦ hpt t (Set.uIoc_of_le hle ▸ ht))
  have hjump : ⟪sys.ι (φ t₀), sys.ι d⟫_ℝ =
      ⟪sys.ι (uAna - uPrev), sys.ι (φ t₀)⟫_ℝ - ⟪sys.ι (uKs - uPrev), sys.ι (φ t₀)⟫_ℝ := by
    rw [real_inner_comm, show d = uAna - uPrev - (uKs - uPrev) by simp [d], map_sub,
      inner_sub_left]
  have hdd := dd_error_decomp_stepForcing sys (grid.dt_pos n) setup τ (φ t₁) K_s uPrev u₀
  rw [implicitEulerResidualStep_def, implicitEulerResidualStep_def]
  change (∫ t in t₀..t₁, sys.l (φ t) - sys.a uAna (φ t)) -
      ⟪sys.ι (uAna - uPrev), sys.ι (φ t₀)⟫_ℝ =
    ((∫ t in t₀..t₁, sys.l (φ t) - sys.a uKs (φ t)) -
      ⟪sys.ι (uKs - uPrev), sys.ι (φ t₀)⟫_ℝ) -
      ddIterationErrStep sys (grid.dt_pos n) setup τ (φ t₁) K_s
        (stepForcing sys (grid.dt n) uPrev) u₀ -
      ddDiscretizationErrStep sys (grid.dt_pos n) setup τ (φ t₁) K_s
        (stepForcing sys (grid.dt n) uPrev) u₀
  change ⟪sys.ι (φ t₁), sys.ι d⟫_ℝ = ddIterationErrStep sys (grid.dt_pos n) setup τ (φ t₁) K_s
      (stepForcing sys (grid.dt n) uPrev) u₀ + ddDiscretizationErrStep sys (grid.dt_pos n) setup
      τ (φ t₁) K_s (stepForcing sys (grid.dt n) uPrev) u₀ at hdd
  linarith [hftc, hint_eq, hjump, hdd]

/-- Subdomain temporal fine-scale discretization error $\mathcal{D}_t^p =
\sum_{n=1}^{N_p} \mathcal{R}_n^p(u_n^{p,\{k_t\}}, \phi^p)$ on `[a₀, b₀]`
(`\eqref{eq:res_dd_one_time_sub_domain}`). -/
def stpaTemporalFineErrSub (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (uSeq : Fin (grid.N + 1) → V) (φ : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N, implicitEulerResidualStep sys grid n (uSeq n.castSucc)
    (stepAnalyticalSol sys (grid.dt_pos n) (uSeq n.castSucc)) φ

/-- Unfolding lemma for `stpaTemporalFineErrSub`. -/
theorem stpaTemporalFineErrSub_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (uSeq : Fin (grid.N + 1) → V) (φ : ℝ → V) :
    stpaTemporalFineErrSub sys grid uSeq φ =
      ∑ n : Fin grid.N, implicitEulerResidualStep sys grid n (uSeq n.castSucc)
        (stepAnalyticalSol sys (grid.dt_pos n) (uSeq n.castSucc)) φ := by
  unfold stpaTemporalFineErrSub; rfl

/-- Subdomain spatial discretization error $\mathcal{D}_s^p = \sum_{n=1}^{N_p}
\mathcal{D}_{s,n}^p$ on `[a₀, b₀]` (`\eqref{eq:res_dd_one_time_sub_domain}`). -/
def ddDiscretizationErrSub (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) (φ : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N, ddDiscretizationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ)) K_s
    (stepForcing sys (grid.dt n) (uSeq n.castSucc)) (uGuess n)

/-- Unfolding lemma for `ddDiscretizationErrSub`. -/
theorem ddDiscretizationErrSub_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) (φ : ℝ → V) :
    ddDiscretizationErrSub sys grid setup τ K_s uSeq uGuess φ =
      ∑ n : Fin grid.N, ddDiscretizationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ))
        K_s (stepForcing sys (grid.dt n) (uSeq n.castSucc)) (uGuess n) := by
  unfold ddDiscretizationErrSub; rfl

/-- Subdomain spatial iteration error $\mathcal{D}_k^p = \sum_{n=1}^{N_p} \mathcal{D}_{k,n}^p$
on `[a₀, b₀]` (`\eqref{eq:res_dd_one_time_sub_domain}`). -/
def ddIterationErrSub (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) (φ : ℝ → V) : ℝ :=
  ∑ n : Fin grid.N, ddIterationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ)) K_s
    (stepForcing sys (grid.dt n) (uSeq n.castSucc)) (uGuess n)

/-- Unfolding lemma for `ddIterationErrSub`. -/
theorem ddIterationErrSub_def (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) (φ : ℝ → V) :
    ddIterationErrSub sys grid setup τ K_s uSeq uGuess φ =
      ∑ n : Fin grid.N, ddIterationErrStep sys (grid.dt_pos n) setup τ (φ (grid.t n.succ)) K_s
        (stepForcing sys (grid.dt n) (uSeq n.castSucc)) (uGuess n) := by
  unfold ddIterationErrSub; rfl

/-- Predicate stating that nodal trajectory `uSeq : Fin (grid.N + 1) → V` is generated
step-by-step by $K_s$ sweeps of ASDD (`asddIter`) with initial guesses `uGuess n`. -/
def IsASDDTrajectory (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) : Prop :=
  ∀ n : Fin grid.N, uSeq n.succ =
    asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) (uSeq n.castSucc))
      (uGuess n) K_s

/-- Unfolding characterization of `IsASDDTrajectory`. -/
theorem isASDDTrajectory_iff (sys : ParabolicSystem H V) {a₀ b₀ : ℝ}
    (grid : SubgridPartition a₀ b₀) (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V) :
    IsASDDTrajectory sys grid setup τ K_s uSeq uGuess ↔ ∀ n : Fin grid.N, uSeq n.succ =
      asddIter sys (grid.dt_pos n) setup τ (stepForcing sys (grid.dt n) (uSeq n.castSucc))
        (uGuess n) K_s := by
  unfold IsASDDTrajectory; exact Iff.rfl

/-- **Subdomain residual decomposition** (`\eqref{eq:res_dd_one_time_sub_domain}`):
for any ASDD nodal trajectory `uSeq` on `[a₀, b₀]`,
$\mathcal{R}^p(U^{p,\{k_t,K_s\}}, \phi^p) =
\mathcal{D}_t^p + \mathcal{D}_s^p + \mathcal{D}_k^p$. -/
theorem stpa_residual_decomp_sub (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) {φ φDot : ℝ → V}
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (uSeq : Fin (grid.N + 1) → V) (uGuess : Fin grid.N → V)
    (hasdd : IsASDDTrajectory sys grid setup τ K_s uSeq uGuess)
    (hint_dot : ∀ n : Fin grid.N, IntervalIntegrable
      (fun t ↦ ⟪sys.ι (φDot t),
        sys.ι (stepAnalyticalSol sys (grid.dt_pos n) (uSeq n.castSucc) - uSeq n.succ)⟫_ℝ)
      volume (grid.t n.castSucc) (grid.t n.succ))
    (hint_ana : ∀ n : Fin grid.N, IntervalIntegrable
      (fun t ↦ sys.l (φ t) -
        sys.a (stepAnalyticalSol sys (grid.dt_pos n) (uSeq n.castSucc)) (φ t))
      volume (grid.t n.castSucc) (grid.t n.succ))
    (hint_dd : ∀ n : Fin grid.N, IntervalIntegrable
      (fun t ↦ sys.l (φ t) - sys.a (uSeq n.succ) (φ t))
      volume (grid.t n.castSucc) (grid.t n.succ)) :
    implicitEulerResidualSub sys grid uSeq φ =
      stpaTemporalFineErrSub sys grid uSeq φ +
        ddDiscretizationErrSub sys grid setup τ K_s uSeq uGuess φ +
        ddIterationErrSub sys grid setup τ K_s uSeq uGuess φ := by
  rw [isASDDTrajectory_iff] at hasdd
  rw [implicitEulerResidualSub_def, stpaTemporalFineErrSub_def, ddDiscretizationErrSub_def,
    ddIterationErrSub_def]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hstep := stpa_computable_residual_step sys grid n hφ_sol (hφ_cont n) (hφ_deriv n)
    (hIoc_sub n) setup τ K_s (uSeq n.castSucc) (uGuess n)
    (by simpa only [← hasdd n] using hint_dot n) (hint_ana n)
    (by simpa only [← hasdd n] using hint_dd n)
  rw [← hasdd n] at hstep; linarith

end ResidualAndErrorSplitting

section GlobalSTPAErrorDecomposition

/-- Global fine-scale temporal discretization error $\mathcal{D}_t =
\sum_{p=1}^{P_t} \mathcal{D}_t^p + (\phi^1, \widehat{e}^{1,\{k_t\}})(0)$
(`\eqref{eq:fine_scale_temporal_error_comps_dd}`). -/
def stpaTemporalFineErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (φ : Fin part.P_t → ℝ → V) : ℝ :=
  (∑ p : Fin part.P_t, stpaTemporalFineErrSub sys (gridFine p) (wFine p) (φ p)) +
    ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ

/-- Unfolding lemma for `stpaTemporalFineErr`. -/
theorem stpaTemporalFineErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (φ : Fin part.P_t → ℝ → V) :
    stpaTemporalFineErr sys part st u gridFine wFine φ =
      (∑ p : Fin part.P_t, stpaTemporalFineErrSub sys (gridFine p) (wFine p) (φ p)) +
        ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
  unfold stpaTemporalFineErr; rfl

/-- Global spatial discretization error $\mathcal{D}_s = \sum_{p=1}^{P_t} \mathcal{D}_s^p$
(`\eqref{eq:fine_scale_temporal_error_comps_dd}`). -/
def stpaSpatialDiscErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (φ : Fin part.P_t → ℝ → V) : ℝ :=
  ∑ p : Fin part.P_t,
    ddDiscretizationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p)

/-- Unfolding lemma for `stpaSpatialDiscErr`. -/
theorem stpaSpatialDiscErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (φ : Fin part.P_t → ℝ → V) :
    stpaSpatialDiscErr sys part gridFine setup τ K_s wFine uGuess φ =
      ∑ p : Fin part.P_t,
        ddDiscretizationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p) := by
  unfold stpaSpatialDiscErr; rfl

/-- Global spatial iteration error $\mathcal{D}_k = \sum_{p=1}^{P_t} \mathcal{D}_k^p$
(`\eqref{eq:fine_scale_temporal_error_comps_dd}`). -/
def stpaSpatialIterErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (φ : Fin part.P_t → ℝ → V) : ℝ :=
  ∑ p : Fin part.P_t,
    ddIterationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p)

/-- Unfolding lemma for `stpaSpatialIterErr`. -/
theorem stpaSpatialIterErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (φ : Fin part.P_t → ℝ → V) :
    stpaSpatialIterErr sys part gridFine setup τ K_s wFine uGuess φ =
      ∑ p : Fin part.P_t,
        ddIterationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p) := by
  unfold stpaSpatialIterErr; rfl

private lemma temporalFineErr_eq_stpa_of_cont (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (st : PararealState part.P_t H) (u : ℝ → H)
    (φhat : ℝ → V) (φ φDot : Fin part.P_t → ℝ → V)
    (hφ : ∀ p : Fin part.P_t,
      IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t)))
    (hφ_contV : ∀ p : Fin part.P_t,
      ContinuousOn (φ p) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφDot_cont : ∀ p : Fin part.P_t,
      ContinuousOn (fun t ↦ sys.ι (φDot p t)) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφ_deriv : ∀ p : Fin part.P_t, ∀ t ∈ Set.Ioo (part.leftEnd p) (part.rightEnd p),
      HasDerivAt (fun s ↦ sys.ι (φ p s)) (sys.ι (φDot p t)) t)
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (hasdd : ∀ p : Fin part.P_t,
      IsASDDTrajectory sys (gridFine p) setup τ K_s (wFine p) (uGuess p)) :
    temporalFineErr sys part st u
        (fun p ↦ implicitEulerResidualSub sys (gridFine p) (wFine p)) φ =
      stpaTemporalFineErr sys part st u gridFine wFine φ +
        stpaSpatialDiscErr sys part gridFine setup τ K_s wFine uGuess φ +
        stpaSpatialIterErr sys part gridFine setup τ K_s wFine uGuess φ := by
  have hsub : ∀ p : Fin part.P_t,
      implicitEulerResidualSub sys (gridFine p) (wFine p) (φ p) =
        stpaTemporalFineErrSub sys (gridFine p) (wFine p) (φ p) +
          ddDiscretizationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p) +
          ddIterationErrSub sys (gridFine p) setup τ K_s (wFine p) (uGuess p) (φ p) := by
    intro p
    have hle : ∀ n : Fin (gridFine p).N,
        part.leftEnd p ≤ (gridFine p).t n.castSucc ∧ (gridFine p).t n.succ ≤ part.rightEnd p :=
      fun n ↦ ⟨(gridFine p).hZero.symm.trans_le ((gridFine p).hMono.monotone (Fin.zero_le _)),
        ((gridFine p).hMono.monotone (Fin.le_last _)).trans_eq (gridFine p).hEnd⟩
    have hIcc : ∀ n : Fin (gridFine p).N,
        Set.Icc ((gridFine p).t n.castSucc) ((gridFine p).t n.succ) ⊆
          Set.Icc (part.leftEnd p) (part.rightEnd p) :=
      fun n _ ht ↦ ⟨(hle n).1.trans ht.1, ht.2.trans (hle n).2⟩
    have hcontH : ∀ n : Fin (gridFine p).N,
        ContinuousOn (fun t ↦ sys.ι (φ p t))
          (Set.Icc ((gridFine p).t n.castSucc) ((gridFine p).t n.succ)) :=
      fun n ↦ (sys.ι.continuous.comp_continuousOn (hφ_contV p)).mono (hIcc n)
    refine stpa_residual_decomp_sub sys (gridFine p)
      ((isFineAdjointSub_iff sys part φhat p (φ p) _).mp (hφ p)).1 hcontH
      (fun n t ht ↦ hφ_deriv p t ⟨lt_of_le_of_lt (hle n).1 ht.1, lt_of_lt_of_le ht.2 (hle n).2⟩)
      (fun n _ ht ↦ ⟨lt_of_le_of_lt (hle n).1 ht.1, ht.2.trans (hle n).2⟩)
      setup τ K_s (wFine p) (uGuess p) (hasdd p)
      (fun n ↦ (((hφDot_cont p).mono (hIcc n)).inner continuousOn_const).intervalIntegrable_of_Icc
        ((gridFine p).node_le_succ n))
      (fun n ↦ ((sys.l.continuous.comp_continuousOn ((hφ_contV p).mono (hIcc n))).sub
        ((sys.a _).continuous.comp_continuousOn
          ((hφ_contV p).mono (hIcc n)))).intervalIntegrable_of_Icc
        ((gridFine p).node_le_succ n))
      (fun n ↦ ((sys.l.continuous.comp_continuousOn ((hφ_contV p).mono (hIcc n))).sub
        ((sys.a _).continuous.comp_continuousOn
          ((hφ_contV p).mono (hIcc n)))).intervalIntegrable_of_Icc
        ((gridFine p).node_le_succ n))
  rw [temporalFineErr_def, stpaTemporalFineErr_def, stpaSpatialDiscErr_def,
    stpaSpatialIterErr_def]
  simp_rw [hsub, Finset.sum_add_distrib]; ring

/-- **Theorem 3** (`\label{thm:par_dd_err}`, abstract subdomain accumulation form):
global QoI error decomposition for the Space-Time Parallel Algorithm (STPA) after $k_t \ge 1$
Parareal iterations and $K_s$ additive Schwarz iterations per fine step:
$(\psi, e^{\{k_t, K_s\}}(T)) = \mathcal{D}_t + \mathcal{D}_s + \mathcal{D}_k +
\mathcal{A} + \mathcal{C} + \mathcal{K}$. -/
theorem stpa_error_decomp (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F_dd : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u : ℝ → H)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ φDot : Fin part.P_t → ℝ → V)
    (hφ : ∀ p : Fin part.P_t,
      IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t)))
    (hφ_contV : ∀ p : Fin part.P_t,
      ContinuousOn (φ p) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφDot_cont : ∀ p : Fin part.P_t,
      ContinuousOn (fun t ↦ sys.ι (φDot p t)) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφ_deriv : ∀ p : Fin part.P_t, ∀ t ∈ Set.Ioo (part.leftEnd p) (part.rightEnd p),
      HasDerivAt (fun s ↦ sys.ι (φ p s)) (sys.ι (φDot p t)) t)
    (φAux : Fin (part.P_t - 1) → ℝ → V) (φAuxDot : Fin (part.P_t - 1) → ℝ → H)
    (hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j)
        (φ (ifaceRight j)) (φAux j) (φAuxDot j))
    (Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (hasdd : ∀ p : Fin part.P_t,
      IsASDDTrajectory sys (gridFine p) setup τ K_s (wFine p) (uGuess p))
    (hFine : ∀ p : Fin part.P_t,
      HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
        u ((vparIter part G F_dd Uhat₀ k_t).U p.succ)
        (implicitEulerResidualSub sys (gridFine p) (wFine p)) (φ p))
    (hCoarse : ∀ (j : Fin (part.P_t - 1)) (k : Fin part.P_t), (k : ℕ) ≤ j.val →
      HasSubdomainErrorRep sys (part.leftEnd k) (part.rightEnd k)
        u ((vparIter part G F_dd Uhat₀ k_t).Uhat k.succ) (Rcoarse k) (φAux j)) :
    let st := vparIter part G F_dd Uhat₀ k_t
    ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ =
      stpaTemporalFineErr sys part st u gridFine wFine φ +
        stpaSpatialDiscErr sys part gridFine setup τ K_s wFine uGuess φ +
        stpaSpatialIterErr sys part gridFine setup τ K_s wFine uGuess φ +
        temporalAuxErr sys part st u Rcoarse φAux +
        temporalCoarseJumpErr sys part st φhat φ +
        temporalIterJumpErr sys part st φhat := by
  have ht1 := parareal_error_decomp sys part G F_dd Uhat₀ hk u φhat φhatDot hφhat
    φ (fun p t ↦ sys.ι (φDot p t)) hφ φAux φAuxDot hAux
    (fun p ↦ implicitEulerResidualSub sys (gridFine p) (wFine p)) Rcoarse hFine hCoarse
  have hfine := temporalFineErr_eq_stpa_of_cont sys part (vparIter part G F_dd Uhat₀ k_t) u
    φhat φ φDot hφ hφ_contV hφDot_cont hφ_deriv setup τ K_s gridFine wFine uGuess hasdd
  dsimp only at ht1 ⊢; linarith

/-- **Theorem 3** (`\label{thm:par_dd_err}`, end-to-end PDE specialization):
combines `parareal_error_decomp_implicitEuler` with `stpa_residual_decomp_sub` for implicit
Euler coarse solves and ASDD fine solves without an abstract `HasSubdomainErrorRep` hypothesis. -/
theorem stpa_error_decomp_asdd (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F_dd : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u uDot : ℝ → V)
    (hu_sol : IsWeakParabolicSolutionOn sys 0 sys.T u (fun t ↦ sys.ι (uDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc 0 sys.T))
    (huDot_cont : ContinuousOn (fun t ↦ sys.ι (uDot t)) (Set.Icc 0 sys.T))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 sys.T, HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ φDot : Fin part.P_t → ℝ → V)
    (hφ : ∀ p : Fin part.P_t,
      IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t)))
    (hφ_contV : ∀ p : Fin part.P_t,
      ContinuousOn (φ p) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφDot_cont : ∀ p : Fin part.P_t,
      ContinuousOn (fun t ↦ sys.ι (φDot p t)) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφ_deriv : ∀ p : Fin part.P_t, ∀ t ∈ Set.Ioo (part.leftEnd p) (part.rightEnd p),
      HasDerivAt (fun s ↦ sys.ι (φ p s)) (sys.ι (φDot p t)) t)
    (φAux φAuxDot : Fin (part.P_t - 1) → ℝ → V)
    (hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j) (φ (ifaceRight j))
        (φAux j) (fun t ↦ sys.ι (φAuxDot j t)))
    (hAux_cont : ∀ j : Fin (part.P_t - 1),
      ContinuousOn (fun t ↦ sys.ι (φAux j t)) (Set.Icc 0 (part.leftEnd (ifaceRight j))))
    (hAuxDot_cont : ∀ j : Fin (part.P_t - 1),
      ContinuousOn (fun t ↦ sys.ι (φAuxDot j t)) (Set.Icc 0 (part.leftEnd (ifaceRight j))))
    (hAux_deriv : ∀ j : Fin (part.P_t - 1), ∀ t ∈ Set.Ioo 0 (part.leftEnd (ifaceRight j)),
      HasDerivAt (fun s ↦ sys.ι (φAux j s)) (sys.ι (φAuxDot j t)) t)
    (setup : SpatialDDSetup sys) (τ : ℝ) (K_s : ℕ)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (uGuess : ∀ p : Fin part.P_t, Fin (gridFine p).N → V)
    (hasdd : ∀ p : Fin part.P_t,
      IsASDDTrajectory sys (gridFine p) setup τ K_s (wFine p) (uGuess p))
    (hwFine_left : ∀ p : Fin part.P_t,
      (vparIter part G F_dd Uhat₀ k_t).U p.succ (part.leftEnd p) = sys.ι (wFine p 0))
    (hwFine_right : ∀ p : Fin part.P_t,
      (vparIter part G F_dd Uhat₀ k_t).U p.succ (part.rightEnd p) =
        sys.ι (wFine p ⟨(gridFine p).N, Nat.lt_succ_self _⟩))
    (gridCoarse : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wCoarse : ∀ p : Fin part.P_t, Fin ((gridCoarse p).N + 1) → V)
    (hwCoarse_left : ∀ p : Fin part.P_t,
      (vparIter part G F_dd Uhat₀ k_t).Uhat p.succ (part.leftEnd p) = sys.ι (wCoarse p 0))
    (hwCoarse_right : ∀ p : Fin part.P_t,
      (vparIter part G F_dd Uhat₀ k_t).Uhat p.succ (part.rightEnd p) =
        sys.ι (wCoarse p ⟨(gridCoarse p).N, Nat.lt_succ_self _⟩)) :
    let st := vparIter part G F_dd Uhat₀ k_t
    let uH : ℝ → H := fun t ↦ sys.ι (u t)
    let Rcoarse : Fin part.P_t → (ℝ → V) → ℝ :=
      fun p ↦ implicitEulerResidualSub sys (gridCoarse p) (wCoarse p)
    ⟪sys.ψ, uH sys.T - globalFineEnd part st⟫_ℝ =
      stpaTemporalFineErr sys part st uH gridFine wFine φ +
        stpaSpatialDiscErr sys part gridFine setup τ K_s wFine uGuess φ +
        stpaSpatialIterErr sys part gridFine setup τ K_s wFine uGuess φ +
        temporalAuxErr sys part st uH Rcoarse φAux +
        temporalCoarseJumpErr sys part st φhat φ +
        temporalIterJumpErr sys part st φhat := by
  have ht1 := parareal_error_decomp_implicitEuler sys part G F_dd Uhat₀ hk u uDot hu_sol hu_cont
    huDot_cont hu_deriv φhat φhatDot hφhat φ φDot hφ
    (fun p ↦ sys.ι.continuous.comp_continuousOn (hφ_contV p)) hφDot_cont hφ_deriv
    φAux φAuxDot hAux hAux_cont hAuxDot_cont hAux_deriv
    gridFine wFine hwFine_left hwFine_right gridCoarse wCoarse hwCoarse_left hwCoarse_right
  have hfine := temporalFineErr_eq_stpa_of_cont sys part (vparIter part G F_dd Uhat₀ k_t)
    (fun t ↦ sys.ι (u t)) φhat φ φDot hφ hφ_contV hφDot_cont hφ_deriv
    setup τ K_s gridFine wFine uGuess hasdd
  dsimp only at ht1 ⊢; linarith

end GlobalSTPAErrorDecomposition

end
end

end Papers.arxiv_2111_00606
