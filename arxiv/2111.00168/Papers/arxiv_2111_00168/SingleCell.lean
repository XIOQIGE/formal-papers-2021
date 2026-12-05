module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. O. Fatoyinbo, R. G. Brown, D. J. W.
   Simpson, B. van Brunt, "Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics
   in Smooth Muscle Cells", arXiv:2111.00168 (v1), https://arxiv.org/abs/2111.00168. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2111_00168.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Cell Dynamics, Equilibrium Multiplicity, and Phase-Plane Stability

This module formalizes, under standard Lean axioms, the diffusionless ($D = 0$) single-cell
dynamics of the nondimensionalised Morris–Lecar smooth muscle cell model, its bidirectional
embedding as spatially homogeneous solutions of the reaction–diffusion system, biophysical a priori
bounds and universal existence of equilibria, positive invariance of the potassium gating interval
$[0, 1]$, nonlinear local asymptotic stability and saddle instability via planar indirect Lyapunov
and Chetaev theory, and rigorous rational-enclosure proofs of equilibrium multiplicity and
stability across the concrete parameter regimes of the paper.

## Main declarations

* **Single-cell trajectories and spatially homogeneous PDE embedding**:
  `IsSingleCellODESolOn`, `isSingleCellODESolOn_def`, `isSingleCellODESolOn_iff`,
  `isSingleCellODESolOn_iff_reactionVec`, `IsSingleCellODESolOn.isReactionDiffusionSolOn_const`,
  `IsSingleCellODESolOn.isWholeLineRDSol_const`,
  `isSingleCellODESolOn_of_isReactionDiffusionSolOn_const`,
  `isReactionDiffusionSolOn_const_iff`, `isWholeLineRDSol_const_iff`.
* **Biophysical equilibrium bounds, $\psi$-invariance, existence, and $[0, 1]$ invariance**:
  `MorrisLecarParams.isSingleCellEquilibrium_withPsi_iff`, `MorrisLecarParams.minReversal`,
  `MorrisLecarParams.maxReversal`, `MorrisLecarParams.steadyCurrent_pos_of_lt_minReversal`,
  `MorrisLecarParams.steadyCurrent_neg_of_maxReversal_lt`,
  `MorrisLecarParams.IsSingleCellEquilibrium.gate_mem_Ioo`,
  `MorrisLecarParams.IsSingleCellEquilibrium.voltage_mem_Icc`,
  `MorrisLecarParams.IsSingleCellEquilibrium.voltage_mem_Ioo`,
  `MorrisLecarParams.exists_isSingleCellEquilibrium`,
  `MorrisLecarParams.isPositivelyInvariant_gate_Icc`.
* **Hurwitz criterion, nonlinear asymptotic stability, and saddle instability**:
  `MorrisLecarParams.isHurwitzStable_reactionJacobian_iff`,
  `MorrisLecarParams.isLinearlyStableEquilibrium_iff_isHurwitzStable`,
  `MorrisLecarParams.IsLinearlyStableEquilibrium.isLocallyAsymptoticallyStable`,
  `MorrisLecarParams.not_isLyapunovStable_of_det_reactionJacobian_neg`,
  `MorrisLecarParams.det_reactionJacobian_nInf_pos_iff`,
  `MorrisLecarParams.det_reactionJacobian_nInf_neg_iff`.
* **Concrete parameter multiplicity, stability, and $\psi$-sweep resolution**:
  `existsUnique_isSingleCellEquilibrium_baselineParams_withPsi`,
  `exists_three_equilibria_fig51eParams_withPsi`,
  `exists_stableFocus_fig51aParams`, `exists_stableNode_pulseParams`,
  `exists_bistable_and_saddle_frontParams`.

## Source correspondence

- `BMB_II.tex`:
  - `\label{sec:3}`,
    `\label{fig:psi}`: diffusionless single-cell ODE system, $\psi$-invariance of equilibrium
    loci, single-equilibrium vs three-equilibrium regimes under $\bar{v}_1$ and $\psi$ variation.
  - `\label{sec:4}`, `\label{eq:stabilitycriteria}`: planar Hurwitz trace-determinant conditions
    and homogeneous steady-state correspondence between $D = 0$ and $D > 0$.
  - `\label{sec:5}`, `\label{fig:SPT_psi}`: stable upper
    equilibrium at $\bar{v}_1 = -0.325$, lower stable node at $(\bar{v}_1, \psi) = (-0.24, 0.1)$,
    and bistable outer equilibria with middle saddle at $(\bar{v}_1, \psi) = (-0.24, 0.5)$.

## Formalization Notes

- In `arXiv:2111.00168v1`, Section 3 (`\label{fig:onepar}` caption and `\label{fig:psi}` text,
  lines 189–193), the text states that in each one-parameter bifurcation diagram all unvaried
  parameters are fixed at the baseline values of Section 2 ($\bar{v}_1 = -0.2813$) and that under
  $\psi$-variation the system has three equilibria for all $\psi > 0$. Theorem
  `existsUnique_isSingleCellEquilibrium_baselineParams_withPsi` proves that at the Section 2
  baseline value $\bar{v}_1 = -0.2813$, `baselineParams.withPsi psi` instead has a **unique**
  equilibrium for every $\psi > 0$; Theorem `exists_three_equilibria_fig51eParams_withPsi` proves
  the intended three-equilibrium statement for all $\psi > 0$ at the post-SNIC calcium
  half-activation value $\bar{v}_1 = -0.24$ (`fig51eParams`). See
  `README.md#formalization-notes`.
-/

@[expose] public noncomputable section

open Filter Matrix Set Topology

namespace Papers.arxiv_2111_00168

/-! ### 1. Single-Cell ODE Trajectories and Spatially Homogeneous PDE Embedding -/

/-- Classical trajectory `(v, n)` of the single-cell ($D = 0$) Morris–Lecar ODE system on `I`. -/
def IsSingleCellODESolOn (p : MorrisLecarParams) (I : Set ℝ) (v n : ℝ → ℝ) : Prop :=
  ∀ τ ∈ I, HasDerivAt v (p.voltageReaction (v τ) (n τ)) τ ∧
    HasDerivAt n (p.gateReaction (v τ) (n τ)) τ

theorem isSingleCellODESolOn_def (p : MorrisLecarParams) (I : Set ℝ) (v n : ℝ → ℝ) :
    IsSingleCellODESolOn p I v n =
      (∀ τ ∈ I, HasDerivAt v (p.voltageReaction (v τ) (n τ)) τ ∧
        HasDerivAt n (p.gateReaction (v τ) (n τ)) τ) := rfl

@[simp, grind =]
theorem isSingleCellODESolOn_iff {p : MorrisLecarParams} {I : Set ℝ} {v n : ℝ → ℝ} :
    IsSingleCellODESolOn p I v n ↔
      ∀ τ ∈ I, HasDerivAt v (p.voltageReaction (v τ) (n τ)) τ ∧
        HasDerivAt n (p.gateReaction (v τ) (n τ)) τ := Iff.rfl

/-- Componentwise `IsSingleCellODESolOn` is equivalent to `HasDerivAt` of `s ↦ (v s, n s)` along
`p.reactionVec`. -/
theorem isSingleCellODESolOn_iff_reactionVec {p : MorrisLecarParams} {I : Set ℝ} {v n : ℝ → ℝ} :
    IsSingleCellODESolOn p I v n ↔
      ∀ τ ∈ I, HasDerivAt (fun s ↦ (v s, n s)) (p.reactionVec (v τ, n τ)) τ := by
  rw [isSingleCellODESolOn_iff]
  refine forall₂_congr fun τ _ ↦ ?_
  rw [p.reactionVec_apply]
  exact ⟨fun ⟨hv, hn⟩ ↦ hv.prodMk hn, fun h ↦
    ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt τ h,
     (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt τ h⟩⟩

/-- Every global forward trajectory of `p.reactionVec` restricts on `(0, ∞)` to a classical
single-cell ODE solution. -/
theorem isSingleCellODESolOn_Ioi_of_isGlobalForwardODESol {p : MorrisLecarParams} {u₀ : ℝ × ℝ}
    {u : ℝ → ℝ × ℝ} (hu : ODE.IsGlobalForwardODESol p.reactionVec Set.univ u₀ u) :
    IsSingleCellODESolOn p (Set.Ioi 0) (fun τ ↦ (u τ).1) (fun τ ↦ (u τ).2) := by
  rw [isSingleCellODESolOn_iff_reactionVec]
  intro τ hτ
  simpa only [Prod.mk.eta] using hu.hasDerivAt hτ

namespace IsSingleCellODESolOn

/-- Every single-cell ODE trajectory `(v, n)` on `I` lifts to a spatially homogeneous classical
solution of `IsReactionDiffusionSolOn p D L I` with no-flux boundary conditions on `[-L, L]` for
any `0 ≤ D` and `0 < L`. -/
theorem isReactionDiffusionSolOn_const {p : MorrisLecarParams} {I : Set ℝ} {v n : ℝ → ℝ}
    (h : IsSingleCellODESolOn p I v n) {D L : ℝ} (hD : 0 ≤ D) (hL : 0 < L) :
    IsReactionDiffusionSolOn p D L I (fun _ τ ↦ v τ) (fun _ τ ↦ n τ) := by
  have hv_cont : ContinuousOn v I := fun τ hτ ↦ (h τ hτ).1.continuousAt.continuousWithinAt
  have hn_cont : ContinuousOn n I := fun τ hτ ↦ (h τ hτ).2.continuousAt.continuousWithinAt
  have hbc : IsNoFluxBCOn L I (fun _ τ ↦ v τ) :=
    isNoFluxBCOn_iff.mpr ⟨hL, fun _ _ ↦ ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩⟩
  refine IsReactionDiffusionSolOn.of_hasDerivAt (VX := fun _ _ ↦ 0) (VXX := fun _ _ ↦ 0)
    hD hbc (hv_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2)
    (hn_cont.comp continuous_snd.continuousOn fun _ hq ↦ hq.2)
    (fun _ _ _ _ ↦ hasDerivAt_const _ _) (fun _ _ _ _ ↦ hasDerivAt_const _ _)
    (fun _ _ τ hτ ↦ by simpa only [mul_zero, zero_add] using (h τ hτ).1)
    (fun _ _ τ hτ ↦ (h τ hτ).2)

/-- Every single-cell ODE trajectory `(v, n)` on `Set.univ` lifts to a spatially homogeneous
whole-line reaction–diffusion solution for any `0 ≤ D`. -/
theorem isWholeLineRDSol_const {p : MorrisLecarParams} {v n : ℝ → ℝ}
    (h : IsSingleCellODESolOn p Set.univ v n) {D : ℝ} (hD : 0 ≤ D) :
    IsWholeLineRDSol p D (fun _ τ ↦ v τ) (fun _ τ ↦ n τ) :=
  IsWholeLineRDSol.of_hasDerivAt (VX := fun _ _ ↦ 0) (VXX := fun _ _ ↦ 0) hD
    (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _)
    (fun _ τ ↦ by simpa only [mul_zero, zero_add] using (h τ (Set.mem_univ τ)).1)
    (fun _ τ ↦ (h τ (Set.mem_univ τ)).2)

end IsSingleCellODESolOn

/-- Conversely, any spatially homogeneous solution `(fun _ τ ↦ v τ, fun _ τ ↦ n τ)` of
`IsReactionDiffusionSolOn p D L I` satisfies the single-cell ODE `IsSingleCellODESolOn p I v n`. -/
theorem isSingleCellODESolOn_of_isReactionDiffusionSolOn_const {p : MorrisLecarParams}
    {D L : ℝ} {I : Set ℝ} {v n : ℝ → ℝ}
    (h : IsReactionDiffusionSolOn p D L I (fun _ τ ↦ v τ) (fun _ τ ↦ n τ)) :
    IsSingleCellODESolOn p I v n := by
  rw [isReactionDiffusionSolOn_iff] at h
  have hL : 0 < L := (isNoFluxBCOn_iff.mp h.2.1).1
  rw [isSingleCellODESolOn_iff]
  intro τ hτ
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := h.2.2.2.2.2 0 ⟨by linarith, hL⟩ τ hτ
  have hzero : HasDerivAt (fun Y : ℝ ↦ deriv (fun _ : ℝ ↦ v τ) Y) 0 0 := by
    simpa [deriv_const'] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [hVXX.unique hzero, mul_zero, zero_add] at hVt
  exact ⟨hVt, hNt⟩

/-- Exact equivalence between spatially homogeneous bounded-domain no-flux reaction–diffusion
solutions and single-cell ODE solutions when `0 ≤ D` and `0 < L`. -/
theorem isReactionDiffusionSolOn_const_iff {p : MorrisLecarParams} {D L : ℝ}
    (hD : 0 ≤ D) (hL : 0 < L) {I : Set ℝ} {v n : ℝ → ℝ} :
    IsReactionDiffusionSolOn p D L I (fun _ τ ↦ v τ) (fun _ τ ↦ n τ) ↔
      IsSingleCellODESolOn p I v n :=
  ⟨isSingleCellODESolOn_of_isReactionDiffusionSolOn_const,
    fun h ↦ h.isReactionDiffusionSolOn_const hD hL⟩

/-- Exact equivalence between spatially homogeneous whole-line reaction–diffusion solutions and
global single-cell ODE solutions when `0 ≤ D`. -/
theorem isWholeLineRDSol_const_iff {p : MorrisLecarParams} {D : ℝ} (hD : 0 ≤ D) {v n : ℝ → ℝ} :
    IsWholeLineRDSol p D (fun _ τ ↦ v τ) (fun _ τ ↦ n τ) ↔
      IsSingleCellODESolOn p Set.univ v n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isWholeLineRDSol_const hD⟩
  rw [isWholeLineRDSol_iff] at h
  rw [isSingleCellODESolOn_iff]
  intro τ _
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := h.2.2 0 τ
  have hzero : HasDerivAt (fun Y : ℝ ↦ deriv (fun _ : ℝ ↦ v τ) Y) 0 0 := by
    simpa [deriv_const'] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [hVXX.unique hzero, mul_zero, zero_add] at hVt
  exact ⟨hVt, hNt⟩

/-! ### 2. Biophysical Bounds, `psi`-Invariance, Existence, and `[0, 1]` Gating Invariance -/

private lemma nonneg_of_continuousOn_hasDerivAt_pos_of_neg {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg0 : 0 ≤ g 0)
    (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg_pos : ∀ t > 0, g t < 0 → 0 < g' t) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ g T := by
  by_contra hneg; push Not at hneg
  let c : ℝ := g T / 2
  have hc_neg : c < 0 := by dsimp [c]; linarith
  have hc_gt : g T ≤ c := by dsimp [c]; linarith
  let S : Set ℝ := Set.Icc 0 T ∩ g ⁻¹' Set.Iic c
  have hS_closed : IsClosed S :=
    (hg_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have ht0_mem : sInf S ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hc_gt⟩ hS_bdd
  set t₀ : ℝ := sInf S
  have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht0_mem.1.1 fun h0 ↦ by
    linarith [show g 0 ≤ c from h0 ▸ ht0_mem.2]
  have hslope : Tendsto (slope g t₀) (𝓝[<] t₀) (𝓝 (g' t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hg_deriv t₀ ht0_pos)).mono_left
      (nhdsWithin_mono t₀ fun _ hs ↦ ne_of_lt hs)
  have hev1 := hslope.eventually (Ioi_mem_nhds (hg_pos t₀ ht0_pos (ht0_mem.2.trans_lt hc_neg)))
  have hev2 : ∀ᶠ s in 𝓝[<] t₀, s ∈ Set.Iio t₀ ∧ 0 < s :=
    inter_mem_nhdsWithin (Set.Iio t₀) (Ioi_mem_nhds ht0_pos)
  obtain ⟨s, hs_slope, hs_lt, hs_pos⟩ := (hev1.and hev2).exists
  rw [slope_def_field, div_pos_iff] at hs_slope
  have hgs_lt : g s < g t₀ := by
    rcases hs_slope with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith [show s < t₀ from hs_lt]
    · linarith
  exact not_le_of_gt hs_lt (csInf_le hS_bdd
    ⟨⟨hs_pos.le, (show s < t₀ from hs_lt).le.trans ht0_mem.1.2⟩, hgs_lt.le.trans ht0_mem.2⟩)

namespace MorrisLecarParams

@[simp] theorem fV_withPsi (p : MorrisLecarParams) (psi' V N : ℝ) :
    (p.withPsi psi').fV V N = p.fV V N := by simp [fV_def]
@[simp] theorem fN_withPsi (p : MorrisLecarParams) (psi' V : ℝ) :
    (p.withPsi psi').fN V = p.fN V := by simp [fN_def]
@[simp] theorem deriv_steadyCurrent_withPsi (p : MorrisLecarParams) (psi' V : ℝ) :
    deriv (p.withPsi psi').steadyCurrent V = deriv p.steadyCurrent V := by
  rw [show (p.withPsi psi').steadyCurrent = p.steadyCurrent by ext; simp]

/-- `psi`-invariance of single-cell equilibria: for any nonzero potassium rate scales `p.psi ≠ 0`
and `psi' ≠ 0`, `p.withPsi psi'` and `p` have identical single-cell equilibria. -/
theorem isSingleCellEquilibrium_withPsi_iff {p : MorrisLecarParams} {psi' : ℝ}
    (hpsi : p.psi ≠ 0) (hpsi' : psi' ≠ 0) {V N : ℝ} :
    (p.withPsi psi').IsSingleCellEquilibrium V N ↔ p.IsSingleCellEquilibrium V N := by
  have hpsi'' : (p.withPsi psi').psi ≠ 0 := by simpa using hpsi'
  rw [(p.withPsi psi').isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi'',
    p.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi,
    steadyCurrent_withPsi, nInf_withPsi]

/-- Minimum of the three ionic reversal potentials `min vL (min vK vCa)`. -/
def minReversal (p : MorrisLecarParams) : ℝ := min p.vL (min p.vK p.vCa)
theorem minReversal_def (p : MorrisLecarParams) : p.minReversal = min p.vL (min p.vK p.vCa) := rfl

/-- Maximum of the three ionic reversal potentials `max vL (max vK vCa)`. -/
def maxReversal (p : MorrisLecarParams) : ℝ := max p.vL (max p.vK p.vCa)
theorem maxReversal_def (p : MorrisLecarParams) : p.maxReversal = max p.vL (max p.vK p.vCa) := rfl

@[simp] theorem minReversal_withPsi (p : MorrisLecarParams) (s : ℝ) :
    (p.withPsi s).minReversal = p.minReversal := rfl
@[simp] theorem minReversal_withV1 (p : MorrisLecarParams) (v : ℝ) :
    (p.withV1 v).minReversal = p.minReversal := rfl
@[simp] theorem minReversal_withV3 (p : MorrisLecarParams) (v : ℝ) :
    (p.withV3 v).minReversal = p.minReversal := rfl
@[simp] theorem maxReversal_withPsi (p : MorrisLecarParams) (s : ℝ) :
    (p.withPsi s).maxReversal = p.maxReversal := rfl
@[simp] theorem maxReversal_withV1 (p : MorrisLecarParams) (v : ℝ) :
    (p.withV1 v).maxReversal = p.maxReversal := rfl
@[simp] theorem maxReversal_withV3 (p : MorrisLecarParams) (v : ℝ) :
    (p.withV3 v).maxReversal = p.maxReversal := rfl

theorem minReversal_le_vL (p : MorrisLecarParams) : p.minReversal ≤ p.vL := min_le_left _ _
theorem minReversal_le_vK (p : MorrisLecarParams) : p.minReversal ≤ p.vK :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem minReversal_le_vCa (p : MorrisLecarParams) : p.minReversal ≤ p.vCa :=
  (min_le_right _ _).trans (min_le_right _ _)
theorem vL_le_maxReversal (p : MorrisLecarParams) : p.vL ≤ p.maxReversal := le_max_left _ _
theorem vK_le_maxReversal (p : MorrisLecarParams) : p.vK ≤ p.maxReversal :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem vCa_le_maxReversal (p : MorrisLecarParams) : p.vCa ≤ p.maxReversal :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem minReversal_le_maxReversal (p : MorrisLecarParams) : p.minReversal ≤ p.maxReversal :=
  p.minReversal_le_vL.trans p.vL_le_maxReversal

/-- Below `p.minReversal`, `p.steadyCurrent V` is strictly positive whenever `0 < p.gL`,
`0 ≤ p.gK`, and `0 ≤ p.gCa`. -/
theorem steadyCurrent_pos_of_lt_minReversal {p : MorrisLecarParams}
    (hgL : 0 < p.gL) (hgK : 0 ≤ p.gK) (hgCa : 0 ≤ p.gCa) {V : ℝ} (hV : V < p.minReversal) :
    0 < p.steadyCurrent V := by
  have hvL : V - p.vL < 0 := sub_neg.mpr (hV.trans_le p.minReversal_le_vL)
  have hvK : V - p.vK < 0 := sub_neg.mpr (hV.trans_le p.minReversal_le_vK)
  have hvCa : V - p.vCa < 0 := sub_neg.mpr (hV.trans_le p.minReversal_le_vCa)
  have hn : 0 ≤ p.gK * p.nInf V := mul_nonneg hgK (p.nInf_pos V).le
  have hm : 0 ≤ p.gCa * p.mInf V := mul_nonneg hgCa (p.mInf_pos V).le
  rw [steadyCurrent_def, voltageReaction_def]; nlinarith

/-- Above `p.maxReversal`, `p.steadyCurrent V` is strictly negative whenever `0 < p.gL`,
`0 ≤ p.gK`, and `0 ≤ p.gCa`. -/
theorem steadyCurrent_neg_of_maxReversal_lt {p : MorrisLecarParams}
    (hgL : 0 < p.gL) (hgK : 0 ≤ p.gK) (hgCa : 0 ≤ p.gCa) {V : ℝ} (hV : p.maxReversal < V) :
    p.steadyCurrent V < 0 := by
  have hvL : 0 < V - p.vL := sub_pos.mpr (p.vL_le_maxReversal.trans_lt hV)
  have hvK : 0 < V - p.vK := sub_pos.mpr (p.vK_le_maxReversal.trans_lt hV)
  have hvCa : 0 < V - p.vCa := sub_pos.mpr (p.vCa_le_maxReversal.trans_lt hV)
  have hn : 0 ≤ p.gK * p.nInf V := mul_nonneg hgK (p.nInf_pos V).le
  have hm : 0 ≤ p.gCa * p.mInf V := mul_nonneg hgCa (p.mInf_pos V).le
  rw [steadyCurrent_def, voltageReaction_def]; nlinarith

/-- At any single-cell equilibrium `(V, N)` with `p.psi ≠ 0`, `N` lies strictly in `(0, 1)`. -/
theorem IsSingleCellEquilibrium.gate_mem_Ioo {p : MorrisLecarParams} {V N : ℝ}
    (heq : p.IsSingleCellEquilibrium V N) (hpsi : p.psi ≠ 0) :
    0 < N ∧ N < 1 := by
  obtain ⟨_, rfl⟩ := (p.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi).mp heq
  exact ⟨p.nInf_pos V, p.nInf_lt_one V⟩

/-- At any single-cell equilibrium `(V, N)` with `p.psi ≠ 0`, `0 < p.gL`, `0 ≤ p.gK`, and
`0 ≤ p.gCa`, the membrane potential lies in `[p.minReversal, p.maxReversal]`. -/
theorem IsSingleCellEquilibrium.voltage_mem_Icc {p : MorrisLecarParams} {V N : ℝ}
    (heq : p.IsSingleCellEquilibrium V N) (hpsi : p.psi ≠ 0)
    (hgL : 0 < p.gL) (hgK : 0 ≤ p.gK) (hgCa : 0 ≤ p.gCa) :
    p.minReversal ≤ V ∧ V ≤ p.maxReversal := by
  have hI := ((p.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi).mp heq).1
  exact ⟨by by_contra h; exact (p.steadyCurrent_pos_of_lt_minReversal hgL hgK hgCa
      (lt_of_not_ge h)).ne' hI,
    by by_contra h; exact (p.steadyCurrent_neg_of_maxReversal_lt hgL hgK hgCa
      (lt_of_not_ge h)).ne hI⟩

/-- When all three conductances are strictly positive and `p.minReversal < p.maxReversal`, every
single-cell equilibrium voltage with `p.psi ≠ 0` lies strictly in `(p.minReversal, p.maxReversal)`.
-/
theorem IsSingleCellEquilibrium.voltage_mem_Ioo {p : MorrisLecarParams} {V N : ℝ}
    (heq : p.IsSingleCellEquilibrium V N) (hpsi : p.psi ≠ 0)
    (hgL : 0 < p.gL) (hgK : 0 < p.gK) (hgCa : 0 < p.gCa)
    (hrev : p.minReversal < p.maxReversal) :
    p.minReversal < V ∧ V < p.maxReversal := by
  obtain ⟨hmin, hmax⟩ := heq.voltage_mem_Icc hpsi hgL hgK.le hgCa.le
  have hI := ((p.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero hpsi).mp heq).1
  rw [steadyCurrent_def, voltageReaction_def] at hI
  have hn : 0 < p.gK * p.nInf V := mul_pos hgK (p.nInf_pos V)
  have hm : 0 < p.gCa * p.mInf V := mul_pos hgCa (p.mInf_pos V)
  refine ⟨lt_of_le_of_ne hmin fun hEq ↦ ?_, lt_of_le_of_ne hmax fun hEq ↦ ?_⟩
  · subst hEq
    have hL : p.minReversal - p.vL ≤ 0 := sub_nonpos.mpr p.minReversal_le_vL
    have hK : p.minReversal - p.vK ≤ 0 := sub_nonpos.mpr p.minReversal_le_vK
    have hCa : p.minReversal - p.vCa ≤ 0 := sub_nonpos.mpr p.minReversal_le_vCa
    have heq' : p.vL = p.minReversal ∧ p.vK = p.minReversal ∧ p.vCa = p.minReversal :=
      ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hrev.ne (by rw [maxReversal_def, heq'.1, heq'.2.1, heq'.2.2, max_self, max_self])
  · subst hEq
    have hL : 0 ≤ p.maxReversal - p.vL := sub_nonneg.mpr p.vL_le_maxReversal
    have hK : 0 ≤ p.maxReversal - p.vK := sub_nonneg.mpr p.vK_le_maxReversal
    have hCa : 0 ≤ p.maxReversal - p.vCa := sub_nonneg.mpr p.vCa_le_maxReversal
    have heq' : p.vL = p.maxReversal ∧ p.vK = p.maxReversal ∧ p.vCa = p.maxReversal :=
      ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hrev.ne (by rw [minReversal_def, heq'.1, heq'.2.1, heq'.2.2, min_self, min_self])

/-- Universal existence of a single-cell equilibrium whenever `0 < p.gL`, `0 ≤ p.gK`, and
`0 ≤ p.gCa`. -/
theorem exists_isSingleCellEquilibrium {p : MorrisLecarParams}
    (hgL : 0 < p.gL) (hgK : 0 ≤ p.gK) (hgCa : 0 ≤ p.gCa) :
    ∃ V N : ℝ, p.IsSingleCellEquilibrium V N := by
  let a : ℝ := p.minReversal - 1
  let b : ℝ := p.maxReversal + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith [p.minReversal_le_maxReversal]
  have ha : 0 < p.steadyCurrent a :=
    p.steadyCurrent_pos_of_lt_minReversal hgL hgK hgCa (by dsimp [a]; linarith)
  have hb : p.steadyCurrent b < 0 :=
    p.steadyCurrent_neg_of_maxReversal_lt hgL hgK hgCa (by dsimp [b]; linarith)
  obtain ⟨V, _, hV⟩ := intermediate_value_Icc' hab
    p.contDiff_steadyCurrent.continuous.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨V, p.nInf V, isSingleCellEquilibrium_iff.mpr
    ⟨by rwa [← steadyCurrent_def], p.gateReaction_nInf V⟩⟩

/-- Positive invariance of the potassium gating strip `{u : ℝ × ℝ | u.2 ∈ Set.Icc 0 1}` under the
planar Morris–Lecar vector field whenever `0 < p.psi`. -/
theorem isPositivelyInvariant_gate_Icc {p : MorrisLecarParams} (hpsi : 0 < p.psi) :
    ODE.IsPositivelyInvariant p.reactionVec {u : ℝ × ℝ | u.2 ∈ Set.Icc 0 1} := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  have hn_cont : ContinuousOn (fun s ↦ (x s).2) (Set.Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hn_deriv : ∀ s > 0, HasDerivAt (fun r ↦ (x r).2) (p.gateReaction (x s).1 (x s).2) s :=
    fun s hs ↦ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s (hx.hasDerivAt hs)
  have hlo : 0 ≤ (x t).2 :=
    nonneg_of_continuousOn_hasDerivAt_pos_of_neg hn_cont hx0.1 hn_deriv
      (fun s _ hns ↦ by
        rw [p.gateReaction_def]
        exact mul_pos (p.kRate_pos hpsi (x s).1) (by linarith [p.nInf_pos (x s).1])) ht
  have h1_cont : ContinuousOn (fun s ↦ 1 - (x s).2) (Set.Ici 0) :=
    ContinuousOn.sub continuousOn_const hn_cont
  have hhi : 0 ≤ 1 - (x t).2 :=
    nonneg_of_continuousOn_hasDerivAt_pos_of_neg (g := fun s ↦ 1 - (x s).2) h1_cont
      (sub_nonneg.mpr hx0.2)
      (fun s hs ↦ (hn_deriv s hs).const_sub 1)
      (fun s _ hns ↦ by
        rw [p.gateReaction_def]
        have hneg : p.nInf (x s).1 - (x s).2 < 0 := by linarith [p.nInf_lt_one (x s).1]
        linarith [mul_neg_of_pos_of_neg (p.kRate_pos hpsi (x s).1) hneg]) ht
  exact ⟨hlo, sub_nonneg.mp hhi⟩

/-! ### 3. Hurwitz Criterion, Nonlinear Local Asymptotic Stability, and Saddle Instability -/

/-- Upper bound `p.gN V ≤ -p.psi` whenever `0 ≤ p.psi`. -/
theorem gN_le_neg_psi {p : MorrisLecarParams} (hpsi : 0 ≤ p.psi) (V : ℝ) :
    p.gN V ≤ -p.psi := by
  rw [p.gN_eq_neg_kRate]; exact neg_le_neg (p.psi_le_kRate hpsi V)

/-- `2 × 2` Routh–Hurwitz characterization of `p.reactionJacobian V N`. -/
theorem isHurwitzStable_reactionJacobian_iff (p : MorrisLecarParams) (V N : ℝ) :
    (p.reactionJacobian V N).IsHurwitzStable ↔
      p.fV V N + p.gN V < 0 ∧ 0 < p.fV V N * p.gN V - p.fN V * p.gV V N := by
  rw [Matrix.isHurwitzStable_fin_two_iff, p.trace_reactionJacobian, p.det_reactionJacobian]

/-- `IsLinearlyStableEquilibrium` is equivalent to `IsSingleCellEquilibrium` together with
`Matrix.IsHurwitzStable` of `p.reactionJacobian V N`. -/
theorem isLinearlyStableEquilibrium_iff_isHurwitzStable {p : MorrisLecarParams} {V N : ℝ} :
    p.IsLinearlyStableEquilibrium V N ↔
      p.IsSingleCellEquilibrium V N ∧ (p.reactionJacobian V N).IsHurwitzStable := by
  rw [isLinearlyStableEquilibrium_iff, p.isHurwitzStable_reactionJacobian_iff]

theorem IsLinearlyStableEquilibrium.isHurwitzStable_reactionJacobian {p : MorrisLecarParams}
    {V N : ℝ} (h : p.IsLinearlyStableEquilibrium V N) :
    (p.reactionJacobian V N).IsHurwitzStable :=
  (p.isLinearlyStableEquilibrium_iff_isHurwitzStable.mp h).2

/-- Nonlinear local asymptotic stability of any linearly stable single-cell equilibrium when
`p.v2 ≠ 0` and `p.v4 ≠ 0`, proved via the planar indirect Lyapunov theorem. -/
theorem IsLinearlyStableEquilibrium.isLocallyAsymptoticallyStable {p : MorrisLecarParams}
    {V N : ℝ} (h : p.IsLinearlyStableEquilibrium V N) (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) :
    ODE.IsLocallyAsymptoticallyStable p.reactionVec (V, N) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (p.isSingleCellEquilibrium_iff_reactionVec_eq_zero.mp h.isSingleCellEquilibrium)
    (p.hasFDerivAt_reactionVec hv2 hv4 V N)
    (by rw [p.trace_reactionJacobian]; exact h.trace_neg)
    (by rw [p.det_reactionJacobian]; exact h.det_pos)

/-- Nonlinear Lyapunov instability of any saddle single-cell equilibrium (`det < 0`) when
`p.v2 ≠ 0` and `p.v4 ≠ 0`, proved via the planar Chetaev saddle instability theorem. -/
theorem not_isLyapunovStable_of_det_reactionJacobian_neg {p : MorrisLecarParams}
    (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) {V N : ℝ}
    (heq : p.IsSingleCellEquilibrium V N) (hdet : (p.reactionJacobian V N).det < 0) :
    ¬ ODE.IsLyapunovStable p.reactionVec (V, N) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (p.isSingleCellEquilibrium_iff_reactionVec_eq_zero.mp heq)
    (p.contDiff_reactionVec.of_le le_top).contDiffAt
    (p.hasFDerivAt_reactionVec hv2 hv4 V N) hdet

/-- Exact factorization `(p.reactionJacobian V (p.nInf V)).det = -p.kRate V * deriv p.steadyCurrent`
along the potassium nullcline when `p.v2 ≠ 0` and `p.v4 ≠ 0`. -/
theorem det_reactionJacobian_nInf_eq_neg_kRate_mul_deriv_steadyCurrent {p : MorrisLecarParams}
    (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) (V : ℝ) :
    (p.reactionJacobian V (p.nInf V)).det = -p.kRate V * deriv p.steadyCurrent V := by
  rw [p.det_reactionJacobian_nInf V, (p.hasDerivAt_steadyCurrent hv2 hv4 V).deriv]

/-- Along `N = p.nInf V`, `0 < det` iff `deriv p.steadyCurrent V < 0` (`0 < p.psi`). -/
theorem det_reactionJacobian_nInf_pos_iff {p : MorrisLecarParams}
    (hpsi : 0 < p.psi) (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) (V : ℝ) :
    0 < (p.reactionJacobian V (p.nInf V)).det ↔ deriv p.steadyCurrent V < 0 := by
  have hk : 0 < p.kRate V := p.kRate_pos hpsi V
  rw [p.det_reactionJacobian_nInf_eq_neg_kRate_mul_deriv_steadyCurrent hv2 hv4 V]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Along `N = p.nInf V`, `det < 0` iff `0 < deriv p.steadyCurrent V` (`0 < p.psi`). -/
theorem det_reactionJacobian_nInf_neg_iff {p : MorrisLecarParams}
    (hpsi : 0 < p.psi) (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0) (V : ℝ) :
    (p.reactionJacobian V (p.nInf V)).det < 0 ↔ 0 < deriv p.steadyCurrent V := by
  have hk : 0 < p.kRate V := p.kRate_pos hpsi V
  rw [p.det_reactionJacobian_nInf_eq_neg_kRate_mul_deriv_steadyCurrent hv2 hv4 V]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

end MorrisLecarParams

/-! ### 4. Rational Taylor Enclosures and Concrete Regime Multiplicity & Stability -/

@[simp] private lemma fig51aParams_gL : fig51aParams.gL = 25 / 100 := rfl
@[simp] private lemma fig51aParams_gK : fig51aParams.gK = 1 := rfl
@[simp] private lemma fig51aParams_gCa : fig51aParams.gCa = 4997 / 10000 := rfl
@[simp] private lemma fig51aParams_vL : fig51aParams.vL = -875 / 1000 := rfl
@[simp] private lemma fig51aParams_vK : fig51aParams.vK = -1125 / 1000 := rfl
@[simp] private lemma fig51aParams_vCa : fig51aParams.vCa = 1 := rfl
@[simp] private lemma fig51aParams_v1 : fig51aParams.v1 = -325 / 1000 := rfl
@[simp] private lemma fig51aParams_v2 : fig51aParams.v2 = 3125 / 10000 := rfl
@[simp] private lemma fig51aParams_v3 : fig51aParams.v3 = -1380 / 10000 := rfl
@[simp] private lemma fig51aParams_v4 : fig51aParams.v4 = 1812 / 10000 := rfl
@[simp] private lemma fig51aParams_psi : fig51aParams.psi = 1665 / 10000 := rfl
@[simp] private lemma fig51eParams_gL : fig51eParams.gL = 25 / 100 := rfl
@[simp] private lemma fig51eParams_gK : fig51eParams.gK = 1 := rfl
@[simp] private lemma fig51eParams_gCa : fig51eParams.gCa = 4997 / 10000 := rfl
@[simp] private lemma fig51eParams_vL : fig51eParams.vL = -875 / 1000 := rfl
@[simp] private lemma fig51eParams_vK : fig51eParams.vK = -1125 / 1000 := rfl
@[simp] private lemma fig51eParams_vCa : fig51eParams.vCa = 1 := rfl
@[simp] private lemma fig51eParams_v1 : fig51eParams.v1 = -24 / 100 := rfl
@[simp] private lemma fig51eParams_v2 : fig51eParams.v2 = 3125 / 10000 := rfl
@[simp] private lemma fig51eParams_v3 : fig51eParams.v3 = -1380 / 10000 := rfl
@[simp] private lemma fig51eParams_v4 : fig51eParams.v4 = 1812 / 10000 := rfl
@[simp] private lemma fig51eParams_psi : fig51eParams.psi = 1665 / 10000 := rfl

private def expPolyLo (z : ℝ) : ℝ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720
private def expPolyHi (z : ℝ) : ℝ := expPolyLo z + z ^ 7 / 4410

private lemma sum_range_seven_exp (z : ℝ) :
    (∑ m ∈ Finset.range 7, z ^ m / (m.factorial : ℝ)) = expPolyLo z := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num [expPolyLo]

private lemma exp_poly_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    expPolyLo z ≤ Real.exp z ∧ Real.exp z ≤ expPolyHi z := by
  refine ⟨by rw [← sum_range_seven_exp]; exact Real.sum_le_exp_of_nonneg hz0 7, ?_⟩
  have hb := Real.exp_bound' hz0 hz1 (n := 7) (by norm_num)
  rw [sum_range_seven_exp] at hb
  exact hb.trans_eq (by norm_num [expPolyHi, Nat.factorial]; ring)

private lemma exp_pow_enclosure {y r_lo r_hi : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hy0 : 0 ≤ y) (hyk : y / k ≤ 1) (hr_pos : 0 ≤ r_lo) (hr_lo : r_lo ≤ expPolyLo (y / k))
    (hr_hi : expPolyHi (y / k) ≤ r_hi) :
    r_lo ^ k ≤ Real.exp y ∧ Real.exp y ≤ r_hi ^ k := by
  obtain ⟨hlo, hhi⟩ := exp_poly_bounds (div_nonneg hy0 (Nat.cast_nonneg k)) hyk
  rw [← mul_div_cancel₀ y (Nat.cast_ne_zero.mpr hk), Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hr_pos (hr_lo.trans hlo) k,
    pow_le_pow_left₀ (Real.exp_nonneg _) (hhi.trans hr_hi) k⟩

private def halfOneAddTanh (u : ℝ) : ℝ := (1 / 2) * (1 + Real.tanh u)
private lemma mInf_eq_halfOneAddTanh (p : MorrisLecarParams) (V : ℝ) :
    p.mInf V = halfOneAddTanh ((V - p.v1) / p.v2) := p.mInf_def V
private lemma nInf_eq_halfOneAddTanh (p : MorrisLecarParams) (V : ℝ) :
    p.nInf V = halfOneAddTanh ((V - p.v3) / p.v4) := p.nInf_def V

private lemma halfOneAddTanh_eq_inv (u : ℝ) :
    halfOneAddTanh u = (1 + Real.exp (-2 * u))⁻¹ := by
  have he1 : Real.exp u * Real.exp (-2 * u) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden1 : (Real.exp u + Real.exp (-u)) ≠ 0 :=
    (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have hden2 : (1 + Real.exp (-2 * u)) ≠ 0 := by linarith [Real.exp_pos (-2 * u)]
  rw [halfOneAddTanh, Real.tanh_eq, ← one_div, eq_div_iff hden2]
  field_simp [hden1]; rw [show -(2 * u) = -2 * u by ring]; linear_combination 2 * he1

private lemma halfOneAddTanh_neg (u : ℝ) : halfOneAddTanh (-u) = 1 - halfOneAddTanh u := by
  rw [halfOneAddTanh, halfOneAddTanh, Real.tanh_neg]; ring

private lemma one_sub_tanh_sq_eq_four_mul (u : ℝ) :
    1 - Real.tanh u ^ 2 = 4 * halfOneAddTanh u * (1 - halfOneAddTanh u) := by
  rw [halfOneAddTanh]; ring

private lemma halfOneAddTanh_bounds_neg (u mlo mhi r_lo r_hi : ℝ) (k : ℕ) (hk : k ≠ 0)
    (hcert : u ≤ 0 ∧ (-2 * u) / k ≤ 1 ∧ 0 ≤ r_lo ∧
      r_lo ≤ expPolyLo ((-2 * u) / k) ∧ expPolyHi ((-2 * u) / k) ≤ r_hi ∧
      0 ≤ mlo ∧ mlo * (1 + r_hi ^ k) ≤ 1 ∧ 1 ≤ mhi * (1 + r_lo ^ k)) :
    mlo ≤ halfOneAddTanh u ∧ halfOneAddTanh u ≤ mhi := by
  rcases hcert with ⟨hu, hyk, hr_pos, hr_lo, hr_hi, hmlo0, hmlo, hmhi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_enclosure hk (by linarith) hyk hr_pos hr_lo hr_hi
  have hden : 0 < 1 + Real.exp (-2 * u) := by linarith [Real.exp_pos (-2 * u)]
  have hden_lo : 0 < 1 + r_lo ^ k := by positivity
  have hmhi0 : 0 < mhi := by nlinarith
  rw [halfOneAddTanh_eq_inv, ← one_div]
  exact ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩

private lemma halfOneAddTanh_bounds_pos (u mlo mhi r_lo r_hi : ℝ) (k : ℕ) (hk : k ≠ 0)
    (hcert : 0 ≤ u ∧ (2 * u) / k ≤ 1 ∧ 0 ≤ r_lo ∧
      r_lo ≤ expPolyLo ((2 * u) / k) ∧ expPolyHi ((2 * u) / k) ≤ r_hi ∧
      mlo * (1 + r_lo ^ k) ≤ r_lo ^ k ∧ 0 ≤ mhi ∧ r_hi ^ k ≤ mhi * (1 + r_hi ^ k)) :
    mlo ≤ halfOneAddTanh u ∧ halfOneAddTanh u ≤ mhi := by
  rcases hcert with ⟨hu, hyk, hr_pos, hr_lo, hr_hi, hmlo, hmhi0, hmhi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_enclosure hk (by linarith) hyk hr_pos hr_lo hr_hi
  have hinv : halfOneAddTanh u = Real.exp (2 * u) / (1 + Real.exp (2 * u)) := by
    have h := halfOneAddTanh_neg u
    rw [halfOneAddTanh_eq_inv, show -2 * (-u) = 2 * u by ring] at h
    have hden : (1 + Real.exp (2 * u)) ≠ 0 := by linarith [Real.exp_pos (2 * u)]
    rw [show halfOneAddTanh u = 1 - (1 + Real.exp (2 * u))⁻¹ by linarith]; field_simp [hden]; ring
  rw [hinv]
  have hden : 0 < 1 + Real.exp (2 * u) := by linarith [Real.exp_pos (2 * u)]
  have hA : 0 ≤ r_lo ^ k := pow_nonneg hr_pos k
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · have hmlo_le_one : mlo ≤ 1 := by
      by_contra hgt; linarith [show r_lo ^ k < mlo * (1 + r_lo ^ k) by nlinarith]
    nlinarith
  · by_cases h1 : mhi ≤ 1 <;> nlinarith [Real.exp_pos (2 * u)]

private lemma mInf_bounds_neg (p : MorrisLecarParams) (V mlo mhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : (V - p.v1) / p.v2 ≤ 0 ∧ (-2 * ((V - p.v1) / p.v2)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ expPolyLo ((-2 * ((V - p.v1) / p.v2)) / k) ∧
      expPolyHi ((-2 * ((V - p.v1) / p.v2)) / k) ≤ r_hi ∧
      0 ≤ mlo ∧ mlo * (1 + r_hi ^ k) ≤ 1 ∧ 1 ≤ mhi * (1 + r_lo ^ k) := by
        norm_num [expPolyLo, expPolyHi])
    (hk : k ≠ 0 := by decide) : mlo ≤ p.mInf V ∧ p.mInf V ≤ mhi := by
  rw [mInf_eq_halfOneAddTanh]; exact halfOneAddTanh_bounds_neg _ mlo mhi r_lo r_hi k hk hcert

private lemma mInf_bounds_pos (p : MorrisLecarParams) (V mlo mhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : 0 ≤ (V - p.v1) / p.v2 ∧ (2 * ((V - p.v1) / p.v2)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ expPolyLo ((2 * ((V - p.v1) / p.v2)) / k) ∧
      expPolyHi ((2 * ((V - p.v1) / p.v2)) / k) ≤ r_hi ∧
      mlo * (1 + r_lo ^ k) ≤ r_lo ^ k ∧ 0 ≤ mhi ∧ r_hi ^ k ≤ mhi * (1 + r_hi ^ k) := by
        norm_num [expPolyLo, expPolyHi])
    (hk : k ≠ 0 := by decide) : mlo ≤ p.mInf V ∧ p.mInf V ≤ mhi := by
  rw [mInf_eq_halfOneAddTanh]; exact halfOneAddTanh_bounds_pos _ mlo mhi r_lo r_hi k hk hcert

private lemma nInf_bounds_neg (p : MorrisLecarParams) (V nlo nhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : (V - p.v3) / p.v4 ≤ 0 ∧ (-2 * ((V - p.v3) / p.v4)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ expPolyLo ((-2 * ((V - p.v3) / p.v4)) / k) ∧
      expPolyHi ((-2 * ((V - p.v3) / p.v4)) / k) ≤ r_hi ∧
      0 ≤ nlo ∧ nlo * (1 + r_hi ^ k) ≤ 1 ∧ 1 ≤ nhi * (1 + r_lo ^ k) := by
        norm_num [expPolyLo, expPolyHi])
    (hk : k ≠ 0 := by decide) : nlo ≤ p.nInf V ∧ p.nInf V ≤ nhi := by
  rw [nInf_eq_halfOneAddTanh]; exact halfOneAddTanh_bounds_neg _ nlo nhi r_lo r_hi k hk hcert

private lemma nInf_bounds_pos (p : MorrisLecarParams) (V nlo nhi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : 0 ≤ (V - p.v3) / p.v4 ∧ (2 * ((V - p.v3) / p.v4)) / k ≤ 1 ∧
      0 ≤ r_lo ∧ r_lo ≤ expPolyLo ((2 * ((V - p.v3) / p.v4)) / k) ∧
      expPolyHi ((2 * ((V - p.v3) / p.v4)) / k) ≤ r_hi ∧
      nlo * (1 + r_lo ^ k) ≤ r_lo ^ k ∧ 0 ≤ nhi ∧ r_hi ^ k ≤ nhi * (1 + r_hi ^ k) := by
        norm_num [expPolyLo, expPolyHi])
    (hk : k ≠ 0 := by decide) : nlo ≤ p.nInf V ∧ p.nInf V ≤ nhi := by
  rw [nInf_eq_halfOneAddTanh]; exact halfOneAddTanh_bounds_pos _ nlo nhi r_lo r_hi k hk hcert

private lemma cosh_bounds_of_nonpos (w clo chi r_lo r_hi : ℝ) (k : ℕ)
    (hcert : w ≤ 0 ∧ (-w) / k ≤ 1 ∧ 1 ≤ r_lo ∧
      r_lo ≤ expPolyLo ((-w) / k) ∧ expPolyHi ((-w) / k) ≤ r_hi ∧
      clo * (2 * r_lo ^ k) ≤ (r_lo ^ k) ^ 2 + 1 ∧ (r_hi ^ k) ^ 2 + 1 ≤ chi * (2 * r_hi ^ k) := by
        norm_num [expPolyLo, expPolyHi])
    (hk : k ≠ 0 := by decide) : clo ≤ Real.cosh w ∧ Real.cosh w ≤ chi := by
  rcases hcert with ⟨hw, hyk, hr1, hr_lo, hr_hi, hclo, hchi⟩
  obtain ⟨he_lo, he_hi⟩ := exp_pow_enclosure hk (by linarith) hyk (by linarith) hr_lo hr_hi
  have hA1 : 1 ≤ r_lo ^ k := one_le_pow₀ hr1
  have hE_pos : 0 < Real.exp (-w) := Real.exp_pos (-w)
  have hB1 : 1 ≤ r_hi ^ k := hA1.trans (he_lo.trans he_hi)
  have hcosh_eq : Real.cosh w = ((Real.exp (-w)) ^ 2 + 1) / (2 * Real.exp (-w)) := by
    rw [← Real.cosh_neg, Real.cosh_eq, Real.exp_neg]; field_simp [hE_pos.ne']
  rw [hcosh_eq]
  have h2E : 0 < 2 * Real.exp (-w) := by positivity
  refine ⟨(le_div_iff₀ h2E).mpr ?_, (div_le_iff₀ h2E).mpr ?_⟩
  · have : 0 ≤ (Real.exp (-w) - r_lo ^ k) * (r_lo ^ k * Real.exp (-w) - 1) :=
      mul_nonneg (sub_nonneg.mpr he_lo) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hclo hE_pos.le]
  · have : 0 ≤ (r_hi ^ k - Real.exp (-w)) * (r_hi ^ k * Real.exp (-w) - 1) :=
      mul_nonneg (sub_nonneg.mpr he_hi) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hchi hE_pos.le]

private lemma cosh_antitone_nonpos {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (hw₂ : w₂ ≤ 0) :
    Real.cosh w₂ ≤ Real.cosh w₁ := by
  have he₁ : 1 ≤ Real.exp (-w₂) := Real.one_le_exp (by linarith)
  have he_le : Real.exp (-w₂) ≤ Real.exp (-w₁) := Real.exp_le_exp.mpr (by linarith)
  have hp1 : 0 < Real.exp (-w₁) := Real.exp_pos (-w₁)
  have hp2 : 0 < Real.exp (-w₂) := Real.exp_pos (-w₂)
  have hc1 : Real.cosh w₁ = ((Real.exp (-w₁)) ^ 2 + 1) / (2 * Real.exp (-w₁)) := by
    rw [← Real.cosh_neg, Real.cosh_eq, Real.exp_neg]; field_simp [hp1.ne']
  have hc2 : Real.cosh w₂ = ((Real.exp (-w₂)) ^ 2 + 1) / (2 * Real.exp (-w₂)) := by
    rw [← Real.cosh_neg, Real.cosh_eq, Real.exp_neg]; field_simp [hp2.ne']
  rw [hc1, hc2, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_nonneg (sub_nonneg.mpr he_le) (show 0 ≤ Real.exp (-w₁) * Real.exp (-w₂) - 1 by
    nlinarith)
  linarith

private lemma exists_zero_Ioo_of_pos_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : 0 < f a) (hb : f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ ha.ne' (h ▸ hx0),
    lt_of_le_of_ne hx_mem.2 fun h ↦ hb.ne (h ▸ hx0)⟩, hx0⟩

private lemma exists_zero_Ioo_of_neg_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx_mem.1 fun h ↦ ha.ne (h ▸ hx0),
    lt_of_le_of_ne hx_mem.2 fun h ↦ hb.ne' (h ▸ hx0)⟩, hx0⟩

/-! #### 4.1 Unique Equilibrium of `baselineParams.withPsi psi` -/

private lemma steadyCurrent_pos_on_subinterval {p : MorrisLecarParams}
    {a b mlo nhi mr nr : ℝ} {mk nk : ℕ} (hmk : mk ≠ 0) (hnk : nk ≠ 0)
    (hp : 0 ≤ p.gL ∧ 0 < p.v2 ∧ 0 < p.v4 ∧ 0 ≤ p.gK ∧ 0 ≤ p.gCa ∧
      p.vK ≤ a ∧ a ≤ b ∧ b ≤ p.vCa)
    (hm_cert : (a - p.v1) / p.v2 ≤ 0 ∧ (-2 * ((a - p.v1) / p.v2)) / mk ≤ 1 ∧ 0 ≤ mr ∧
      expPolyHi ((-2 * ((a - p.v1) / p.v2)) / mk) ≤ mr ∧ 0 ≤ mlo ∧ mlo * (1 + mr ^ mk) ≤ 1)
    (hn_cert : (b - p.v3) / p.v4 ≤ 0 ∧ (-2 * ((b - p.v3) / p.v4)) / nk ≤ 1 ∧ 0 ≤ nr ∧
      nr ≤ expPolyLo ((-2 * ((b - p.v3) / p.v4)) / nk) ∧ 1 ≤ nhi * (1 + nr ^ nk))
    (hpos : 0 < -p.gL * (b - p.vL) - p.gK * nhi * (b - p.vK) + p.gCa * mlo * (p.vCa - b))
    {V : ℝ} (hV : V ∈ Set.Icc a b) : 0 < p.steadyCurrent V := by
  rcases hp with ⟨hgL, hv2, hv4, hgK, hgCa, hvK, _, hvCa⟩
  rcases hm_cert with ⟨hu_m, hy_m, _, hmr_hi, hmlo0, hmlo⟩
  rcases hn_cert with ⟨hu_n, hy_n, hnr0, hnr_lo, hnhi⟩
  have hz_m : 0 ≤ (-2 * ((a - p.v1) / p.v2)) / mk := div_nonneg (by linarith) (Nat.cast_nonneg mk)
  have hm_a := (mInf_bounds_neg p a mlo 1 0 mr mk
    ⟨hu_m, hy_m, le_rfl, by rw [expPolyLo]; positivity, hmr_hi, hmlo0, hmlo, by simp⟩ hmk).1
  have hn_b := (nInf_bounds_neg p b 0 nhi nr (expPolyHi ((-2 * ((b - p.v3) / p.v4)) / nk)) nk
    ⟨hu_n, hy_n, hnr0, hnr_lo, le_rfl, le_rfl, by simp, hnhi⟩ hnk).2
  have hm_V : mlo ≤ p.mInf V := hm_a.trans ((p.strictMono_mInf hv2).monotone hV.1)
  have hn_V : p.nInf V ≤ nhi := ((p.strictMono_nInf hv4).monotone hV.2).trans hn_b
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hn_V hgK)
    (show V - p.vK ≤ b - p.vK by linarith [hV.2]) (by linarith [hV.1])
    (mul_nonneg hgK ((p.nInf_pos V).le.trans hn_V))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hm_V hgCa)
    (show p.vCa - b ≤ p.vCa - V by linarith [hV.2]) (by linarith)
    (mul_nonneg hgCa (p.mInf_pos V).le)
  rw [p.steadyCurrent_def, p.voltageReaction_def]
  linarith [mul_le_mul_of_nonneg_left (show V - p.vL ≤ b - p.vL by linarith [hV.2]) hgL]

private lemma steadyCurrent_baselineParams_pos_of_le {V : ℝ} (hV : V ≤ -7 / 25) :
    0 < baselineParams.steadyCurrent V := by
  by_cases hlt : V < -9 / 8
  · refine baselineParams.steadyCurrent_pos_of_lt_minReversal (by simp) (by simp)
      (by simp; norm_num) ?_
    rw [MorrisLecarParams.minReversal_def]
    simp only [baselineParams_vL, baselineParams_vK, baselineParams_vCa, lt_min_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  push Not at hlt
  have step (a b mlo nhi mr nr : ℝ) (mk nk : ℕ) (hmem : V ∈ Set.Icc a b)
      (hcert : (-9 / 8 ≤ a ∧ a ≤ b ∧ b ≤ 1) ∧
        ((a - baselineParams.v1) / baselineParams.v2 ≤ 0 ∧
          (-2 * ((a - baselineParams.v1) / baselineParams.v2)) / mk ≤ 1 ∧ 0 ≤ mr ∧
          expPolyHi ((-2 * ((a - baselineParams.v1) / baselineParams.v2)) / mk) ≤ mr ∧
          0 ≤ mlo ∧ mlo * (1 + mr ^ mk) ≤ 1) ∧
        ((b - baselineParams.v3) / baselineParams.v4 ≤ 0 ∧
          (-2 * ((b - baselineParams.v3) / baselineParams.v4)) / nk ≤ 1 ∧ 0 ≤ nr ∧
          nr ≤ expPolyLo ((-2 * ((b - baselineParams.v3) / baselineParams.v4)) / nk) ∧
          1 ≤ nhi * (1 + nr ^ nk)) ∧
        0 < -baselineParams.gL * (b - baselineParams.vL) -
          baselineParams.gK * nhi * (b - baselineParams.vK) +
          baselineParams.gCa * mlo * (baselineParams.vCa - b) := by
            norm_num [expPolyHi, expPolyLo])
      (hmk : mk ≠ 0 := by decide) (hnk : nk ≠ 0 := by decide) :
      0 < baselineParams.steadyCurrent V :=
    steadyCurrent_pos_on_subinterval hmk hnk
      (by
        simp only [baselineParams_gL, baselineParams_v2, baselineParams_v4, baselineParams_gK,
          baselineParams_gCa, baselineParams_vK, baselineParams_vCa]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by linarith [hcert.1.1], hcert.1.2.1, hcert.1.2.2⟩)
      hcert.2.1 hcert.2.2.1 hcert.2.2.2 hmem
  rcases le_total V (-43 / 50) with h1 | h1
  · exact step (-9 / 8) (-43 / 50) (11 / 2500) (1 / 2500) (491 / 250) (1083 / 400) 8 8 ⟨hlt, h1⟩
  rcases le_total V (-159 / 200) with h2 | h2
  · exact step (-43 / 50) (-159 / 200) (3 / 125) (1 / 1250) (12621 / 5000) (12377 / 5000) 4 8
      ⟨h1, h2⟩
  rcases le_total V (-151 / 200) with h3 | h3
  · exact step (-159 / 200) (-151 / 200) (359 / 10000) (3 / 2500) (22749 / 10000) (937 / 400) 4 8
      ⟨h2, h3⟩
  rcases le_total V (-18 / 25) with h4 | h4
  · exact step (-151 / 200) (-18 / 25) (23 / 500) (17 / 10000) (21339 / 10000) (22321 / 10000) 4 8
      ⟨h3, h4⟩
  rcases le_total V (-69 / 100) with h5 | h5
  · exact step (-18 / 25) (-69 / 100) (569 / 10000) (23 / 10000) (20177 / 10000) (2677 / 1250) 4 8
      ⟨h4, h5⟩
  rcases le_total V (-33 / 50) with h6 | h6
  · exact step (-69 / 100) (-33 / 50) (681 / 10000) (2 / 625) (19231 / 10000) (5137 / 2500) 4 8
      ⟨h5, h6⟩
  rcases le_total V (-5 / 8) with h7 | h7
  · exact step (-33 / 50) (-5 / 8) (813 / 10000) (47 / 10000) (1833 / 1000) (19579 / 10000) 4 8
      ⟨h6, h7⟩
  rcases le_total V (-29 / 50) with h8 | h8
  · exact step (-5 / 8) (-29 / 50) (997 / 10000) (19 / 2500) (4333 / 2500) (46 / 25) 4 8 ⟨h7, h8⟩
  rcases le_total V (-13 / 25) with h9 | h9
  · exact step (-29 / 50) (-13 / 25) (1287 / 10000) (73 / 5000) (26009 / 10000) (16939 / 10000) 2 8
      ⟨h8, h9⟩
  rcases le_total V (-9 / 20) with h10 | h10
  · exact step (-13 / 25) (-9 / 20) (1783 / 10000) (31 / 1000) (10733 / 5000) (5913 / 2500) 2 4
      ⟨h9, h10⟩
  rcases le_total V (-19 / 50) with h11 | h11
  · exact step (-9 / 20) (-19 / 50) (507 / 2000) (81 / 1250) (8579 / 5000) (9749 / 5000) 2 4
      ⟨h10, h11⟩
  rcases le_total V (-13 / 40) with h12 | h12
  · exact step (-19 / 50) (-13 / 40) (3471 / 10000) (1127 / 10000) (2351 / 1250) (16753 / 10000) 1 4
      ⟨h11, h12⟩
  rcases le_total V (-59 / 200) with h13 | h13
  · exact step (-13 / 40) (-59 / 200) (861 / 2000) (1503 / 10000) (3307 / 2500) (23783 / 10000) 1 2
      ⟨h12, h13⟩
  · exact step (-59 / 200) (-7 / 25) (239 / 500) (1727 / 10000) (10917 / 10000) (10947 / 5000) 1 2
      ⟨h13, hV⟩

private lemma steadyCurrent_baselineParams_neg_of_nonneg {V : ℝ} (hV : 0 ≤ V) :
    baselineParams.steadyCurrent V < 0 := by
  by_cases hgt : 1 < V
  · refine baselineParams.steadyCurrent_neg_of_maxReversal_lt (by simp) (by simp)
      (by simp; norm_num) ?_
    rw [MorrisLecarParams.maxReversal_def]
    simp only [baselineParams_vL, baselineParams_vK, baselineParams_vCa, max_lt_iff]
    exact ⟨by linarith, by linarith, hgt⟩
  push Not at hgt
  have hn0 := (nInf_bounds_pos baselineParams 0 (41 / 50) (411 / 500) (2141 / 1000)
    (1071 / 500) 2).1
  have hnV := hn0.trans ((baselineParams.strictMono_nInf (by simp)).monotone hV)
  have hmV : baselineParams.mInf V < 1 := baselineParams.mInf_lt_one V
  rw [baselineParams.steadyCurrent_def, baselineParams.voltageReaction_def]
  simp only [baselineParams_gL, baselineParams_vL, baselineParams_gK, baselineParams_vK,
    baselineParams_gCa, baselineParams_vCa]
  nlinarith [baselineParams.mInf_pos V]

private lemma deriv_steadyCurrent_baselineParams_neg_on {V : ℝ}
    (hV : V ∈ Set.Icc (-7 / 25) 0) : deriv baselineParams.steadyCurrent V < 0 := by
  rw [(baselineParams.hasDerivAt_steadyCurrent (by simp) (by simp) V).deriv,
    baselineParams.fV_def, baselineParams.fN_def]
  set tM : ℝ := Real.tanh ((V - baselineParams.v1) / baselineParams.v2)
  set tN : ℝ := Real.tanh ((V - baselineParams.v3) / baselineParams.v4)
  have hm_pos : 0 ≤ tM := Real.tanh_nonneg (by simp; linarith [hV.1])
  have hm_sech0 : 0 ≤ 1 - tM ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
  have hm_sech1 : 1 - tM ^ 2 ≤ 1 := by nlinarith [sq_nonneg tM]
  have hn_pos : 0 < baselineParams.nInf V := baselineParams.nInf_pos V
  have ht_bound : |tN| ≤ 137 / 200 := by
    have hu_abs : |(V - baselineParams.v3) / baselineParams.v4| ≤ 355 / 453 := by
      simp only [baselineParams_v3, baselineParams_v4]; rw [abs_le]
      exact ⟨by linarith [hV.1], by linarith [hV.2]⟩
    have ht_hi := (halfOneAddTanh_bounds_pos (355 / 453) (827 / 1000) (207 / 250) (2189 / 1000)
      (219 / 100) 2 (by decide) (by norm_num [expPolyLo, expPolyHi])).2
    have ht355 : Real.tanh (355 / 453) ≤ 137 / 200 := by rw [halfOneAddTanh] at ht_hi; linarith
    rw [abs_le] at hu_abs ⊢
    refine ⟨?_, (Real.tanh_strictMono.monotone hu_abs.2).trans ht355⟩
    have h1 := Real.tanh_strictMono.monotone hu_abs.1; rw [Real.tanh_neg] at h1; linarith
  have hn_sech : 1 - (137 / 200 : ℝ) ^ 2 ≤ 1 - tN ^ 2 := by
    have hsq : tN ^ 2 ≤ (137 / 200) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_bound 2
    linarith
  simp only [baselineParams_gL, baselineParams_gK, baselineParams_gCa, baselineParams_v2,
    baselineParams_vCa, baselineParams_vK, baselineParams_v4]
  nlinarith [hV.1, hV.2]

/-- **Baseline $\psi$-sweep equilibrium uniqueness**: at the baseline calcium half-activation
potential `v1 = -2813 / 10000`, `baselineParams.withPsi psi` admits a **unique** single-cell
equilibrium for every `0 < psi`. -/
theorem existsUnique_isSingleCellEquilibrium_baselineParams_withPsi {psi : ℝ} (hpsi : 0 < psi) :
    ∃! u : ℝ × ℝ, (baselineParams.withPsi psi).IsSingleCellEquilibrium u.1 u.2 := by
  obtain ⟨Vstar, hVstar_mem, hVstar_zero⟩ :=
    exists_zero_Ioo_of_pos_neg baselineParams.contDiff_steadyCurrent.continuous (by norm_num)
      (steadyCurrent_baselineParams_pos_of_le le_rfl)
      (steadyCurrent_baselineParams_neg_of_nonneg le_rfl)
  have heq_iff (V N : ℝ) :
      (baselineParams.withPsi psi).IsSingleCellEquilibrium V N ↔
        baselineParams.steadyCurrent V = 0 ∧ N = baselineParams.nInf V := by
    rw [baselineParams.isSingleCellEquilibrium_withPsi_iff
      isBiophysical_baselineParams.psi_ne_zero hpsi.ne',
      baselineParams.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero
        isBiophysical_baselineParams.psi_ne_zero]
  have hanti : StrictAntiOn baselineParams.steadyCurrent (Set.Icc (-7 / 25) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      baselineParams.contDiff_steadyCurrent.continuous.continuousOn
      fun x hx ↦ deriv_steadyCurrent_baselineParams_neg_on (interior_subset hx)
  refine ⟨(Vstar, baselineParams.nInf Vstar), (heq_iff Vstar _).mpr ⟨hVstar_zero, rfl⟩, ?_⟩
  rintro ⟨V, N⟩ hu
  obtain ⟨hV0, rfl⟩ := (heq_iff V N).mp hu
  have hV_Icc : V ∈ Set.Icc (-7 / 25) 0 := ⟨by
    by_contra hle; push Not at hle
    exact (steadyCurrent_baselineParams_pos_of_le hle.le).ne' hV0, by
    by_contra hge; push Not at hge
    exact (steadyCurrent_baselineParams_neg_of_nonneg hge.le).ne hV0⟩
  have hVV := hanti.injOn hV_Icc (Set.Ioo_subset_Icc_self hVstar_mem) (hV0.trans hVstar_zero.symm)
  subst hVV; rfl

/-- At `baselineParams` itself, there is a unique single-cell equilibrium. -/
theorem existsUnique_isSingleCellEquilibrium_baselineParams :
    ∃! u : ℝ × ℝ, baselineParams.IsSingleCellEquilibrium u.1 u.2 := by
  have h := existsUnique_isSingleCellEquilibrium_baselineParams_withPsi
    isBiophysical_baselineParams.psi_pos
  have hself : baselineParams.withPsi baselineParams.psi = baselineParams := by ext <;> simp
  rwa [hself] at h

/-! #### 4.2 Three Strictly Ordered Equilibria of `fig51eParams.withPsi psi` -/

/-- Positive steady-state current of `fig51eParams` at `V = -4 / 5`. -/
theorem steadyCurrent_fig51eParams_neg_four_fifths_pos :
    0 < fig51eParams.steadyCurrent (-4 / 5) := by
  have hm := (mInf_bounds_neg fig51eParams (-4 / 5) (27 / 1000) (271 / 10000) (1531 / 625)
    (12249 / 5000) 4).1
  have hn := (nInf_bounds_neg fig51eParams (-4 / 5) (3 / 5000) (7 / 10000) (997 / 400)
    (24927 / 10000) 8).2
  rw [fig51eParams.steadyCurrent_def, fig51eParams.voltageReaction_def]
  simp only [fig51eParams_gL, fig51eParams_vL, fig51eParams_gK, fig51eParams_vK,
    fig51eParams_gCa, fig51eParams_vCa]; linarith

/-- Negative steady-state current of `fig51eParams` at `V = -17 / 25` (`-0.68`). -/
theorem steadyCurrent_fig51eParams_neg_seventeen_twentyfifths_neg :
    fig51eParams.steadyCurrent (-17 / 25) < 0 := by
  have hm := (mInf_bounds_neg fig51eParams (-17 / 25) (141 / 2500) (113 / 2000) (10109 / 5000)
    (20219 / 10000) 4).2
  have hn := (nInf_bounds_neg fig51eParams (-17 / 25) (1 / 400) (13 / 5000) (21123 / 10000)
    (5281 / 2500) 8).1
  rw [fig51eParams.steadyCurrent_def, fig51eParams.voltageReaction_def]
  simp only [fig51eParams_gL, fig51eParams_vL, fig51eParams_gK, fig51eParams_vK,
    fig51eParams_gCa, fig51eParams_vCa]; linarith

/-- Positive steady-state current of `fig51eParams` at `V = -2 / 5` (`-0.40`). -/
theorem steadyCurrent_fig51eParams_neg_two_fifths_pos :
    0 < fig51eParams.steadyCurrent (-2 / 5) := by
  have hm := (mInf_bounds_neg fig51eParams (-2 / 5) (1321 / 5000) (2643 / 10000) (8343 / 5000)
    (16687 / 10000) 2).1
  have hn := (nInf_bounds_neg fig51eParams (-2 / 5) (21 / 400) (263 / 5000) (5151 / 2500)
    (10303 / 5000) 4).2
  rw [fig51eParams.steadyCurrent_def, fig51eParams.voltageReaction_def]
  simp only [fig51eParams_gL, fig51eParams_vL, fig51eParams_gK, fig51eParams_vK,
    fig51eParams_gCa, fig51eParams_vCa]; linarith

/-- Negative steady-state current of `fig51eParams` at `V = 0`. -/
theorem steadyCurrent_fig51eParams_zero_neg : fig51eParams.steadyCurrent 0 < 0 := by
  have hm : fig51eParams.mInf 0 < 1 := fig51eParams.mInf_lt_one 0
  have hn := (nInf_bounds_pos fig51eParams 0 (8209 / 10000) (8211 / 10000) (2677 / 1250)
    (21417 / 10000) 2).1
  rw [fig51eParams.steadyCurrent_def, fig51eParams.voltageReaction_def]
  simp only [fig51eParams_gL, fig51eParams_vL, fig51eParams_gK, fig51eParams_vK,
    fig51eParams_gCa, fig51eParams_vCa]; linarith [fig51eParams.mInf_pos 0]

/-- **Three-equilibrium $\psi$-sweep theorem**: at `v1 = -24 / 100` (`fig51eParams`), for every
`0 < psi`, `fig51eParams.withPsi psi` possesses three strictly ordered single-cell equilibria
`(V₁, N₁)`, `(V₂, N₂)`, `(V₃, N₃)` in `(-4 / 5, -17 / 25)`, `(-17 / 25, -2 / 5)`, and
`(-2 / 5, 0)`. -/
theorem exists_three_equilibria_fig51eParams_withPsi {psi : ℝ} (hpsi : 0 < psi) :
    ∃ V₁ N₁ V₂ N₂ V₃ N₃ : ℝ,
      (-4 / 5 < V₁ ∧ V₁ < -17 / 25) ∧ (-17 / 25 < V₂ ∧ V₂ < -2 / 5) ∧ (-2 / 5 < V₃ ∧ V₃ < 0) ∧
      (fig51eParams.withPsi psi).IsSingleCellEquilibrium V₁ N₁ ∧
      (fig51eParams.withPsi psi).IsSingleCellEquilibrium V₂ N₂ ∧
      (fig51eParams.withPsi psi).IsSingleCellEquilibrium V₃ N₃ := by
  have hcont := fig51eParams.contDiff_steadyCurrent.continuous
  obtain ⟨V₁, hV₁, hI₁⟩ := exists_zero_Ioo_of_pos_neg hcont (by norm_num)
    steadyCurrent_fig51eParams_neg_four_fifths_pos
    steadyCurrent_fig51eParams_neg_seventeen_twentyfifths_neg
  obtain ⟨V₂, hV₂, hI₂⟩ := exists_zero_Ioo_of_neg_pos hcont (by norm_num)
    steadyCurrent_fig51eParams_neg_seventeen_twentyfifths_neg
    steadyCurrent_fig51eParams_neg_two_fifths_pos
  obtain ⟨V₃, hV₃, hI₃⟩ := exists_zero_Ioo_of_pos_neg hcont (by norm_num)
    steadyCurrent_fig51eParams_neg_two_fifths_pos steadyCurrent_fig51eParams_zero_neg
  have mk_eq {V : ℝ} (hI : fig51eParams.steadyCurrent V = 0) :
      (fig51eParams.withPsi psi).IsSingleCellEquilibrium V (fig51eParams.nInf V) := by
    rw [fig51eParams.isSingleCellEquilibrium_withPsi_iff
      isBiophysical_fig51eParams.psi_ne_zero hpsi.ne',
      fig51eParams.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero
        isBiophysical_fig51eParams.psi_ne_zero]
    exact ⟨hI, rfl⟩
  exact ⟨V₁, fig51eParams.nInf V₁, V₂, fig51eParams.nInf V₂, V₃, fig51eParams.nInf V₃,
    hV₁, hV₂, hV₃, mk_eq hI₁, mk_eq hI₂, mk_eq hI₃⟩

/-! #### 4.3 Concrete Phase-Plane Enclosures (`fig51aParams`, `pulseParams`, `frontParams`) -/

private def issBound (p : MorrisLecarParams) (V m n : ℝ) : ℝ :=
  -p.gL * (V - p.vL) - p.gK * n * (V - p.vK) + p.gCa * m * (p.vCa - V)
private def fVNullBound (p : MorrisLecarParams) (v_ca m1 m2 n : ℝ) : ℝ :=
  -p.gL - p.gK * n + (p.gCa / (2 * p.v2)) * (4 * m1 * (1 - m2)) * (p.vCa - v_ca) - p.gCa * m2
private def dIssNullBound (p : MorrisLecarParams) (v_ca v_k m1 m2 n1 n2 : ℝ) : ℝ :=
  fVNullBound p v_ca m1 m2 n2 - (p.gK / (2 * p.v4)) * (v_k - p.vK) * (4 * n2 * (1 - n1))

private lemma nullcline_jacobian_enclosure {p : MorrisLecarParams} {a b : ℝ}
    {ma_lo ma_hi mb_lo mb_hi na_lo na_hi nb_lo nb_hi c_lo c_hi : ℝ}
    (hp : 0 < p.v2 ∧ 0 < p.v4 ∧ 0 ≤ p.gK ∧ 0 ≤ p.gCa ∧
      p.vK ≤ a ∧ a < b ∧ b ≤ p.v3 ∧ p.v3 ≤ p.vCa)
    (hbounds : 0 ≤ ma_lo ∧ mb_hi ≤ 1 ∧ 0 ≤ na_lo ∧ nb_hi ≤ 1)
    (hma : ma_lo ≤ p.mInf a ∧ p.mInf a ≤ ma_hi) (hmb : mb_lo ≤ p.mInf b ∧ p.mInf b ≤ mb_hi)
    (hna : na_lo ≤ p.nInf a ∧ p.nInf a ≤ na_hi) (hnb : nb_lo ≤ p.nInf b ∧ p.nInf b ≤ nb_hi)
    (hcb : c_lo ≤ Real.cosh ((b - p.v3) / (2 * p.v4)))
    (hca : Real.cosh ((a - p.v3) / (2 * p.v4)) ≤ c_hi) :
    (issBound p a ma_lo na_hi ≤ p.steadyCurrent a ∧ p.steadyCurrent a ≤ issBound p a ma_hi na_lo) ∧
    (issBound p b mb_lo nb_hi ≤ p.steadyCurrent b ∧ p.steadyCurrent b ≤ issBound p b mb_hi nb_lo) ∧
    ∀ V ∈ Set.Icc a b,
      (fVNullBound p b ma_lo mb_hi nb_hi ≤ p.fV V (p.nInf V) ∧
        p.fV V (p.nInf V) ≤ fVNullBound p a mb_hi ma_lo na_lo) ∧
      (dIssNullBound p b b ma_lo mb_hi na_lo nb_hi ≤ deriv p.steadyCurrent V ∧
        deriv p.steadyCurrent V ≤ dIssNullBound p a a mb_hi ma_lo nb_hi na_lo) ∧
      (c_lo ≤ Real.cosh ((V - p.v3) / (2 * p.v4)) ∧
        Real.cosh ((V - p.v3) / (2 * p.v4)) ≤ c_hi) := by
  rcases hp with ⟨hv2, hv4, hgK, hgCa, hvK, hab, hbv3, hv3Ca⟩
  rcases hbounds with ⟨hma0, hmb1, hna0, hnb1⟩
  have ha_vK : 0 ≤ a - p.vK := by linarith
  have ha_vCa : 0 ≤ p.vCa - a := by linarith
  have hb_vK : 0 ≤ b - p.vK := by linarith
  have hb_vCa : 0 ≤ p.vCa - b := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun V hV ↦ ?_⟩
  · rw [issBound, p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna.2 hgK) ha_vK,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma.1 hgCa) ha_vCa]
  · rw [issBound, p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna.1 hgK) ha_vK,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma.2 hgCa) ha_vCa]
  · rw [issBound, p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnb.2 hgK) hb_vK,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmb.1 hgCa) hb_vCa]
  · rw [issBound, p.steadyCurrent_def, p.voltageReaction_def]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnb.1 hgK) hb_vK,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmb.2 hgCa) hb_vCa]
  · have hm_lo : ma_lo ≤ p.mInf V := hma.1.trans ((p.strictMono_mInf hv2).monotone hV.1)
    have hm_hi : p.mInf V ≤ mb_hi := ((p.strictMono_mInf hv2).monotone hV.2).trans hmb.2
    have hn_lo : na_lo ≤ p.nInf V := hna.1.trans ((p.strictMono_nInf hv4).monotone hV.1)
    have hn_hi : p.nInf V ≤ nb_hi := ((p.strictMono_nInf hv4).monotone hV.2).trans hnb.2
    have hm0 : 0 ≤ p.mInf V := (p.mInf_pos V).le
    have hm1 : 0 ≤ 1 - p.mInf V := sub_nonneg.mpr (p.mInf_lt_one V).le
    have hn0 : 0 ≤ p.nInf V := (p.nInf_pos V).le
    have hn1 : 0 ≤ 1 - p.nInf V := sub_nonneg.mpr (p.nInf_lt_one V).le
    have hsm_pos : 0 ≤ 4 * p.mInf V * (1 - p.mInf V) := mul_nonneg (by positivity) hm1
    have hsn_pos : 0 ≤ 4 * p.nInf V * (1 - p.nInf V) := mul_nonneg (by positivity) hn1
    have hsm_lo : 4 * ma_lo * (1 - mb_hi) ≤ 4 * p.mInf V * (1 - p.mInf V) := by
      linarith [mul_le_mul hm_lo (show 1 - mb_hi ≤ 1 - p.mInf V by linarith) (by linarith) hm0]
    have hsm_hi : 4 * p.mInf V * (1 - p.mInf V) ≤ 4 * mb_hi * (1 - ma_lo) := by
      linarith [mul_le_mul hm_hi (show 1 - p.mInf V ≤ 1 - ma_lo by linarith) hm1 (by linarith)]
    have hsn_lo : 4 * na_lo * (1 - nb_hi) ≤ 4 * p.nInf V * (1 - p.nInf V) := by
      linarith [mul_le_mul hn_lo (show 1 - nb_hi ≤ 1 - p.nInf V by linarith) (by linarith) hn0]
    have hsn_hi : 4 * p.nInf V * (1 - p.nInf V) ≤ 4 * nb_hi * (1 - na_lo) := by
      linarith [mul_le_mul hn_hi (show 1 - p.nInf V ≤ 1 - na_lo by linarith) hn1 (by linarith)]
    have hfV_eq : p.fV V (p.nInf V) = fVNullBound p V (p.mInf V) (p.mInf V) (p.nInf V) := by
      rw [fVNullBound, p.fV_def, mInf_eq_halfOneAddTanh, one_sub_tanh_sq_eq_four_mul,
        ← mInf_eq_halfOneAddTanh, p.mInf_def]; ring
    have hgCa_v2 : 0 ≤ p.gCa / (2 * p.v2) := by positivity
    have hfV_lo : fVNullBound p b ma_lo mb_hi nb_hi ≤ p.fV V (p.nInf V) := by
      rw [hfV_eq, fVNullBound, fVNullBound]
      have hmul := mul_le_mul hsm_lo (show p.vCa - b ≤ p.vCa - V by linarith [hV.2]) hb_vCa hsm_pos
      linarith [mul_le_mul_of_nonneg_left hmul hgCa_v2,
        mul_le_mul_of_nonneg_left hn_hi hgK, mul_le_mul_of_nonneg_left hm_hi hgCa]
    have hfV_hi : p.fV V (p.nInf V) ≤ fVNullBound p a mb_hi ma_lo na_lo := by
      rw [hfV_eq, fVNullBound, fVNullBound]
      have hmul := mul_le_mul hsm_hi (show p.vCa - V ≤ p.vCa - a by linarith [hV.1])
        (by linarith [hV.2]) (hsm_pos.trans hsm_hi)
      linarith [mul_le_mul_of_nonneg_left hmul hgCa_v2,
        mul_le_mul_of_nonneg_left hn_lo hgK, mul_le_mul_of_nonneg_left hm_lo hgCa]
    have hd_eq : deriv p.steadyCurrent V = p.fV V (p.nInf V) -
        (p.gK / (2 * p.v4)) * (V - p.vK) * (4 * p.nInf V * (1 - p.nInf V)) := by
      rw [(p.hasDerivAt_steadyCurrent hv2.ne' hv4.ne' V).deriv, p.fN_def,
        nInf_eq_halfOneAddTanh, one_sub_tanh_sq_eq_four_mul, ← nInf_eq_halfOneAddTanh]; ring
    have hgK_v4 : 0 ≤ p.gK / (2 * p.v4) := by positivity
    have hd_lo : dIssNullBound p b b ma_lo mb_hi na_lo nb_hi ≤ deriv p.steadyCurrent V := by
      rw [dIssNullBound, hd_eq]
      have hmul := mul_le_mul (show V - p.vK ≤ b - p.vK by linarith [hV.2]) hsn_hi hsn_pos hb_vK
      linarith [mul_le_mul_of_nonneg_left hmul hgK_v4]
    have hd_hi : deriv p.steadyCurrent V ≤ dIssNullBound p a a mb_hi ma_lo nb_hi na_lo := by
      rw [dIssNullBound, hd_eq]
      have hmul := mul_le_mul (show a - p.vK ≤ V - p.vK by linarith [hV.1]) hsn_lo
        (mul_nonneg (by positivity) (by linarith)) (by linarith [hV.1])
      linarith [mul_le_mul_of_nonneg_left hmul hgK_v4]
    have hw_hi : (b - p.v3) / (2 * p.v4) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact ⟨⟨hfV_lo, hfV_hi⟩, ⟨hd_lo, hd_hi⟩,
      ⟨hcb.trans (cosh_antitone_nonpos
          (div_le_div_of_nonneg_right (by linarith [hV.2]) (by positivity)) hw_hi),
       (cosh_antitone_nonpos (div_le_div_of_nonneg_right (by linarith [hV.1]) (by positivity))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [hV.2]) (by positivity))).trans hca⟩⟩

/-- **Stable focus witness for `fig51aParams` (`v1 = -325 / 1000`)**: there exists a single-cell
equilibrium `(Vstar, Nstar)` with `Vstar ∈ (-24 / 100, -22 / 100)` that is linearly stable and has
planar discriminant strictly below `-1` (with `-1 / 2 < fV + gN`). -/
theorem exists_stableFocus_fig51aParams :
    ∃ Vstar Nstar : ℝ,
      Vstar ∈ Set.Ioo (-24 / 100) (-22 / 100) ∧
      fig51aParams.IsLinearlyStableEquilibrium Vstar Nstar ∧
      -1 / 2 < fig51aParams.fV Vstar Nstar + fig51aParams.gN Vstar ∧
      (fig51aParams.fV Vstar Nstar + fig51aParams.gN Vstar) ^ 2 -
        4 * (fig51aParams.fV Vstar Nstar * fig51aParams.gN Vstar -
          fig51aParams.fN Vstar * fig51aParams.gV Vstar Nstar) < -1 := by
  have hma := mInf_bounds_pos fig51aParams (-6 / 25) (6327 / 10000) (791 / 1250) (4307 / 2500)
    (17229 / 10000) 1
  have hmb := mInf_bounds_pos fig51aParams (-11 / 50) (6619 / 10000) (331 / 500) (19581 / 10000)
    (9791 / 5000) 1
  have hna := nInf_bounds_neg fig51aParams (-6 / 25) (2449 / 10000) (49 / 200) (17557 / 10000)
    (8779 / 5000) 2
  have hnb := nInf_bounds_neg fig51aParams (-11 / 50) (36 / 125) (2881 / 10000) (309 / 125)
    (12361 / 5000) 1
  have hcb := (cosh_bounds_of_nonpos ((-11 / 50 - fig51aParams.v3) / (2 * fig51aParams.v4))
    (10257 / 10000) (5129 / 5000) (12539 / 10000) (627 / 500) 1).1
  have hca := (cosh_bounds_of_nonpos ((-6 / 25 - fig51aParams.v3) / (2 * fig51aParams.v4))
    (5199 / 5000) (10399 / 10000) (53 / 40) (13251 / 10000) 1).2
  obtain ⟨⟨hIa_lo, _⟩, ⟨_, hIb_hi⟩, hivl⟩ :=
    nullcline_jacobian_enclosure (by simp; norm_num) (by norm_num) hma hmb hna hnb hcb hca
  obtain ⟨Vstar, hVstar_mem, hVstar_zero⟩ :=
    exists_zero_Ioo_of_pos_neg fig51aParams.contDiff_steadyCurrent.continuous (by norm_num)
      (lt_of_lt_of_le (by simp [issBound]; norm_num) hIa_lo)
      (lt_of_le_of_lt hIb_hi (by simp [issBound]; norm_num))
  obtain ⟨⟨hfV_lo, hfV_hi⟩, ⟨hd_lo, hd_hi⟩, ⟨hc_lo, hc_hi⟩⟩ :=
    hivl Vstar (Set.Ioo_subset_Icc_self hVstar_mem)
  simp only [dIssNullBound, fVNullBound, fig51aParams_gL, fig51aParams_gK, fig51aParams_gCa,
    fig51aParams_v2, fig51aParams_vCa, fig51aParams_v4, fig51aParams_vK]
    at hfV_lo hfV_hi hd_lo hd_hi
  have heq : fig51aParams.IsSingleCellEquilibrium Vstar (fig51aParams.nInf Vstar) :=
    (fig51aParams.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero
      isBiophysical_fig51aParams.psi_ne_zero).mpr ⟨hVstar_zero, rfl⟩
  have hdet_eq := fig51aParams.det_reactionJacobian_nInf_eq_neg_kRate_mul_deriv_steadyCurrent
    isBiophysical_fig51aParams.v2_ne_zero isBiophysical_fig51aParams.v4_ne_zero Vstar
  rw [fig51aParams.det_reactionJacobian, fig51aParams.kRate_def, fig51aParams_psi] at hdet_eq
  have hgN_eq := fig51aParams.gN_def Vstar; rw [fig51aParams_psi] at hgN_eq
  have htr_neg : fig51aParams.fV Vstar (fig51aParams.nInf Vstar) + fig51aParams.gN Vstar < 0 := by
    linarith
  have htr_lb : -21 / 100 ≤
      fig51aParams.fV Vstar (fig51aParams.nInf Vstar) + fig51aParams.gN Vstar := by linarith
  have hdet_lb : 264 / 1000 ≤
      fig51aParams.fV Vstar (fig51aParams.nInf Vstar) * fig51aParams.gN Vstar -
        fig51aParams.fN Vstar * fig51aParams.gV Vstar (fig51aParams.nInf Vstar) := by nlinarith
  have htr_sq :
      (fig51aParams.fV Vstar (fig51aParams.nInf Vstar) + fig51aParams.gN Vstar) ^ 2 ≤
        441 / 10000 := by nlinarith
  exact ⟨Vstar, fig51aParams.nInf Vstar,
    ⟨by linarith [hVstar_mem.1], by linarith [hVstar_mem.2]⟩,
    MorrisLecarParams.isLinearlyStableEquilibrium_iff.mpr ⟨heq, htr_neg, by linarith⟩,
    by linarith, by linarith⟩

private lemma exists_low_root_fig51eParams :
    ∃ Vlow ∈ Set.Ioo (-75 / 100) (-74 / 100),
      fig51eParams.steadyCurrent Vlow = 0 ∧
      -75 / 1000 ≤ fig51eParams.fV Vlow (fig51eParams.nInf Vlow) ∧
      fig51eParams.fV Vlow (fig51eParams.nInf Vlow) ≤ -58 / 1000 ∧
      -80 / 1000 ≤ deriv fig51eParams.steadyCurrent Vlow ∧
      deriv fig51eParams.steadyCurrent Vlow ≤ -62 / 1000 ∧
      27273 / 10000 ≤ Real.cosh ((Vlow - fig51eParams.v3) / (2 * fig51eParams.v4)) ∧
      Real.cosh ((Vlow - fig51eParams.v3) / (2 * fig51eParams.v4)) ≤ 2799 / 1000 := by
  have hma := mInf_bounds_neg fig51eParams (-3 / 4) (23 / 625) (369 / 10000) (22613 / 10000)
    (4523 / 2000) 4
  have hmb := mInf_bounds_neg fig51eParams (-37 / 50) (391 / 10000) (49 / 1250) (11127 / 5000)
    (1391 / 625) 4
  have hna := nInf_bounds_neg fig51eParams (-3 / 4) (11 / 10000) (3 / 2500) (1454 / 625)
    (11633 / 5000) 8
  have hnb := nInf_bounds_neg fig51eParams (-37 / 50) (3 / 2500) (13 / 10000) (4589 / 2000)
    (22947 / 10000) 8
  have hcb := (cosh_bounds_of_nonpos ((-37 / 50 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (27273 / 10000) (13639 / 5000) (4589 / 2000) (22947 / 10000) 2).1
  have hca := (cosh_bounds_of_nonpos ((-3 / 4 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (1749 / 625) (2799 / 1000) (1454 / 625) (11633 / 5000) 2).2
  obtain ⟨⟨hIa_lo, _⟩, ⟨_, hIb_hi⟩, hivl⟩ :=
    nullcline_jacobian_enclosure (by simp; norm_num) (by norm_num) hma hmb hna hnb hcb hca
  obtain ⟨Vlow, hVlow_mem, hVlow_zero⟩ :=
    exists_zero_Ioo_of_pos_neg fig51eParams.contDiff_steadyCurrent.continuous (by norm_num)
      (lt_of_lt_of_le (by simp [issBound]; norm_num) hIa_lo)
      (lt_of_le_of_lt hIb_hi (by simp [issBound]; norm_num))
  obtain ⟨⟨hfV_lo, hfV_hi⟩, ⟨hd_lo, hd_hi⟩, ⟨hc_lo, hc_hi⟩⟩ :=
    hivl Vlow (Set.Ioo_subset_Icc_self hVlow_mem)
  simp only [dIssNullBound, fVNullBound, fig51eParams_gL, fig51eParams_gK, fig51eParams_gCa,
    fig51eParams_v2, fig51eParams_vCa, fig51eParams_v4, fig51eParams_vK]
    at hfV_lo hfV_hi hd_lo hd_hi
  exact ⟨Vlow, ⟨by linarith [hVlow_mem.1], by linarith [hVlow_mem.2]⟩, hVlow_zero,
    by linarith, by linarith, by linarith, by linarith, hc_lo, hc_hi⟩

/-- **Lower-branch stable node witness for `pulseParams` (`v1 = -24 / 100`, `psi = 1 / 10`)**:
there exists a linearly stable single-cell equilibrium `(Vlow, Nlow)` with
`Vlow ∈ (-75 / 100, -74 / 100)` whose planar Jacobian has strictly positive discriminant,
`fV + gN < -3 / 10`, `-28 / 100 < gN < -27 / 100`, and `1 / 100 < det < 3 / 100`. -/
theorem exists_stableNode_pulseParams :
    ∃ Vlow Nlow : ℝ,
      Vlow ∈ Set.Ioo (-75 / 100) (-74 / 100) ∧
      pulseParams.IsLinearlyStableEquilibrium Vlow Nlow ∧
      0 < (pulseParams.fV Vlow Nlow + pulseParams.gN Vlow) ^ 2 -
        4 * (pulseParams.reactionJacobian Vlow Nlow).det ∧
      pulseParams.fV Vlow Nlow + pulseParams.gN Vlow < -3 / 10 ∧
      -28 / 100 < pulseParams.gN Vlow ∧ pulseParams.gN Vlow < -27 / 100 ∧
      1 / 100 < (pulseParams.reactionJacobian Vlow Nlow).det ∧
      (pulseParams.reactionJacobian Vlow Nlow).det < 3 / 100 := by
  obtain ⟨Vlow, hVlow_mem, hI, hfV_lo, hfV_hi, hd_lo, hd_hi, hc_lo, hc_hi⟩ :=
    exists_low_root_fig51eParams
  have hn_eq : pulseParams.nInf Vlow = fig51eParams.nInf Vlow := by simp [pulseParams_def]
  have hfV_eq : pulseParams.fV Vlow (pulseParams.nInf Vlow) =
      fig51eParams.fV Vlow (fig51eParams.nInf Vlow) := by
    rw [hn_eq, pulseParams_def, MorrisLecarParams.fV_withPsi]
  have heq : pulseParams.IsSingleCellEquilibrium Vlow (pulseParams.nInf Vlow) := by
    rw [hn_eq, pulseParams_def, fig51eParams.isSingleCellEquilibrium_withPsi_iff
      isBiophysical_fig51eParams.psi_ne_zero (by norm_num),
      fig51eParams.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero
        isBiophysical_fig51eParams.psi_ne_zero]
    exact ⟨hI, rfl⟩
  have hgN_eq : pulseParams.gN Vlow =
      -(1 / 10 : ℝ) * Real.cosh ((Vlow - fig51eParams.v3) / (2 * fig51eParams.v4)) := by
    rw [pulseParams.gN_def, pulseParams_def]
    simp only [MorrisLecarParams.withPsi_psi, MorrisLecarParams.withPsi_v3,
      MorrisLecarParams.withPsi_v4]
  have hdet_eq : (pulseParams.reactionJacobian Vlow (pulseParams.nInf Vlow)).det =
      -(1 / 10 : ℝ) * Real.cosh ((Vlow - fig51eParams.v3) / (2 * fig51eParams.v4)) *
        deriv fig51eParams.steadyCurrent Vlow := by
    rw [pulseParams.det_reactionJacobian_nInf_eq_neg_kRate_mul_deriv_steadyCurrent
      isBiophysical_pulseParams.v2_ne_zero isBiophysical_pulseParams.v4_ne_zero,
      pulseParams.kRate_def, pulseParams_def]
    simp only [MorrisLecarParams.deriv_steadyCurrent_withPsi, MorrisLecarParams.withPsi_psi,
      MorrisLecarParams.withPsi_v3, MorrisLecarParams.withPsi_v4, neg_mul]
  have htr_lt : pulseParams.fV Vlow (pulseParams.nInf Vlow) + pulseParams.gN Vlow < -3 / 10 := by
    rw [hfV_eq, hgN_eq]; linarith
  have hdet_lo : 1 / 100 < (pulseParams.reactionJacobian Vlow (pulseParams.nInf Vlow)).det := by
    rw [hdet_eq]; nlinarith
  have hdet_ub : (pulseParams.reactionJacobian Vlow (pulseParams.nInf Vlow)).det ≤ 224 / 10000 := by
    rw [hdet_eq]; nlinarith
  have htr_ub : pulseParams.fV Vlow (pulseParams.nInf Vlow) + pulseParams.gN Vlow ≤ -33 / 100 := by
    rw [hfV_eq, hgN_eq]; linarith
  have htr_sq : (1089 / 10000 : ℝ) ≤
      (pulseParams.fV Vlow (pulseParams.nInf Vlow) + pulseParams.gN Vlow) ^ 2 := by nlinarith
  refine ⟨Vlow, pulseParams.nInf Vlow, hVlow_mem, ?_, by linarith, htr_lt,
    by rw [hgN_eq]; linarith, by rw [hgN_eq]; linarith, hdet_lo, by linarith⟩
  exact pulseParams.isLinearlyStableEquilibrium_iff_trace_det.mpr
    ⟨heq, by rw [pulseParams.trace_reactionJacobian]; linarith, by linarith⟩

/-- **Bistable outer equilibria and middle dissipative saddle for `frontParams`
(`v1 = -24 / 100`, `psi = 1 / 2`)**: `frontParams` admits three strictly ordered equilibria
`(Vlow, Nlow)`, `(Vmid, Nmid)`, `(Vhigh, Nhigh)` in `(-75 / 100, -74 / 100)`,
`(-62 / 100, -60 / 100)`, and `(-30 / 100, -29 / 100)`, such that both `(Vlow, Nlow)` and
`(Vhigh, Nhigh)` are linearly stable (hence locally asymptotically stable), while `(Vmid, Nmid)`
has negative trace and negative determinant (hence is Lyapunov unstable). -/
theorem exists_bistable_and_saddle_frontParams :
    ∃ Vlow Nlow Vmid Nmid Vhigh Nhigh : ℝ,
      Vlow ∈ Set.Ioo (-75 / 100) (-74 / 100) ∧
      Vmid ∈ Set.Ioo (-62 / 100) (-60 / 100) ∧
      Vhigh ∈ Set.Ioo (-30 / 100) (-29 / 100) ∧
      Vlow < Vmid ∧ Vmid < Vhigh ∧
      frontParams.IsLinearlyStableEquilibrium Vlow Nlow ∧
      frontParams.IsLinearlyStableEquilibrium Vhigh Nhigh ∧
      frontParams.IsSingleCellEquilibrium Vmid Nmid ∧
      frontParams.fV Vmid Nmid + frontParams.gN Vmid < 0 ∧
      (frontParams.reactionJacobian Vmid Nmid).det < 0 ∧
      ¬ ODE.IsLyapunovStable frontParams.reactionVec (Vmid, Nmid) := by
  obtain ⟨Vlow, hVlow_mem, hI_low, _, hfV_low_hi, _, hd_low_hi, hc_low_lo, _⟩ :=
    exists_low_root_fig51eParams
  have hma_m := mInf_bounds_neg fig51eParams (-31 / 50) (807 / 10000) (101 / 1250) (18367 / 10000)
    (1148 / 625) 4
  have hmb_m := mInf_bounds_neg fig51eParams (-3 / 5) (907 / 10000) (227 / 2500) (17789 / 10000)
    (1779 / 1000) 4
  have hna_m := nInf_bounds_neg fig51eParams (-31 / 50) (3 / 625) (49 / 10000) (4861 / 2500)
    (9723 / 5000) 8
  have hnb_m := nInf_bounds_neg fig51eParams (-3 / 5) (3 / 500) (61 / 10000) (3783 / 2000)
    (4729 / 2500) 8
  have hcb_m := (cosh_bounds_of_nonpos ((-3 / 5 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (9643 / 5000) (19289 / 10000) (3783 / 2000) (4729 / 2500) 2).1
  have hca_m := (cosh_bounds_of_nonpos ((-31 / 50 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (809 / 400) (2023 / 1000) (4861 / 2500) (9723 / 5000) 2).2
  obtain ⟨⟨_, hIa_m_hi⟩, ⟨hIb_m_lo, _⟩, hivl_m⟩ :=
    nullcline_jacobian_enclosure (by simp; norm_num) (by norm_num)
      hma_m hmb_m hna_m hnb_m hcb_m hca_m
  obtain ⟨Vmid, hVmid_mem, hI_mid⟩ :=
    exists_zero_Ioo_of_neg_pos fig51eParams.contDiff_steadyCurrent.continuous (by norm_num)
      (lt_of_le_of_lt hIa_m_hi (by simp [issBound]; norm_num))
      (lt_of_lt_of_le (by simp [issBound]; norm_num) hIb_m_lo)
  obtain ⟨⟨_, hfV_mid_hi⟩, ⟨hd_mid_lo, _⟩, ⟨hc_mid_lo, _⟩⟩ :=
    hivl_m Vmid (Set.Ioo_subset_Icc_self hVmid_mem)
  have hma_h := mInf_bounds_neg fig51eParams (-3 / 10) (4051 / 10000) (1013 / 2500) (14681 / 10000)
    (7341 / 5000) 1
  have hmb_h := mInf_bounds_neg fig51eParams (-29 / 100) (2103 / 5000) (4207 / 10000)
    (13771 / 10000) (3443 / 2500) 1
  have hna_h := nInf_bounds_neg fig51eParams (-3 / 10) (1433 / 10000) (717 / 5000) (1528 / 625)
    (489 / 200) 2
  have hnb_h := nInf_bounds_neg fig51eParams (-29 / 100) (1573 / 10000) (63 / 400) (1446 / 625)
    (11569 / 5000) 2
  have hcb_h := (cosh_bounds_of_nonpos ((-29 / 100 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (2723 / 2500) (10893 / 10000) (1521 / 1000) (15211 / 10000) 1).1
  have hca_h := (cosh_bounds_of_nonpos ((-3 / 10 - fig51eParams.v3) / (2 * fig51eParams.v4))
    (2203 / 2000) (11017 / 10000) (3909 / 2500) (15637 / 10000) 1).2
  obtain ⟨⟨hIa_h_lo, _⟩, ⟨_, hIb_h_hi⟩, hivl_h⟩ :=
    nullcline_jacobian_enclosure (by simp; norm_num) (by norm_num)
      hma_h hmb_h hna_h hnb_h hcb_h hca_h
  obtain ⟨Vhigh, hVhigh_mem, hI_high⟩ :=
    exists_zero_Ioo_of_pos_neg fig51eParams.contDiff_steadyCurrent.continuous (by norm_num)
      (lt_of_lt_of_le (by simp [issBound]; norm_num) hIa_h_lo)
      (lt_of_le_of_lt hIb_h_hi (by simp [issBound]; norm_num))
  obtain ⟨⟨_, hfV_high_hi⟩, ⟨_, hd_high_hi⟩, ⟨hc_high_lo, _⟩⟩ :=
    hivl_h Vhigh (Set.Ioo_subset_Icc_self hVhigh_mem)
  simp only [dIssNullBound, fVNullBound, fig51eParams_gL, fig51eParams_gK, fig51eParams_gCa,
    fig51eParams_v2, fig51eParams_vCa, fig51eParams_v4, fig51eParams_vK]
    at hfV_mid_hi hd_mid_lo hfV_high_hi hd_high_hi
  have hn_eq (V : ℝ) : frontParams.nInf V = fig51eParams.nInf V := by simp [frontParams_def]
  have hfV_eq (V : ℝ) : frontParams.fV V (frontParams.nInf V) =
      fig51eParams.fV V (fig51eParams.nInf V) := by
    rw [hn_eq, frontParams_def, MorrisLecarParams.fV_withPsi]
  have hd_eq (V : ℝ) : deriv frontParams.steadyCurrent V = deriv fig51eParams.steadyCurrent V := by
    simp [frontParams_def]
  have hgN_eq (V : ℝ) : frontParams.gN V =
      -(1 / 2 : ℝ) * Real.cosh ((V - fig51eParams.v3) / (2 * fig51eParams.v4)) := by
    rw [frontParams.gN_def, frontParams_def]
    simp only [MorrisLecarParams.withPsi_psi, MorrisLecarParams.withPsi_v3,
      MorrisLecarParams.withPsi_v4]
  have mk_eq {V : ℝ} (hI : fig51eParams.steadyCurrent V = 0) :
      frontParams.IsSingleCellEquilibrium V (frontParams.nInf V) := by
    rw [hn_eq, frontParams_def, fig51eParams.isSingleCellEquilibrium_withPsi_iff
      isBiophysical_fig51eParams.psi_ne_zero (by norm_num),
      fig51eParams.isSingleCellEquilibrium_iff_steadyCurrent_eq_zero
        isBiophysical_fig51eParams.psi_ne_zero]
    exact ⟨hI, rfl⟩
  have heq_mid := mk_eq hI_mid
  have hstab_low : frontParams.IsLinearlyStableEquilibrium Vlow (frontParams.nInf Vlow) := by
    refine frontParams.isLinearlyStableEquilibrium_iff_trace_det.mpr ⟨mk_eq hI_low, ?_, ?_⟩
    · rw [frontParams.trace_reactionJacobian, hfV_eq, hgN_eq]; linarith
    · rw [frontParams.det_reactionJacobian_nInf_pos_iff isBiophysical_frontParams.psi_pos
        isBiophysical_frontParams.v2_ne_zero isBiophysical_frontParams.v4_ne_zero, hd_eq]; linarith
  have hstab_high : frontParams.IsLinearlyStableEquilibrium Vhigh (frontParams.nInf Vhigh) := by
    refine frontParams.isLinearlyStableEquilibrium_iff_trace_det.mpr ⟨mk_eq hI_high, ?_, ?_⟩
    · rw [frontParams.trace_reactionJacobian, hfV_eq, hgN_eq]; linarith
    · rw [frontParams.det_reactionJacobian_nInf_pos_iff isBiophysical_frontParams.psi_pos
        isBiophysical_frontParams.v2_ne_zero isBiophysical_frontParams.v4_ne_zero, hd_eq]; linarith
  have htr_mid : frontParams.fV Vmid (frontParams.nInf Vmid) + frontParams.gN Vmid < 0 := by
    rw [hfV_eq, hgN_eq]; linarith
  have hdet_mid : (frontParams.reactionJacobian Vmid (frontParams.nInf Vmid)).det < 0 := by
    rw [frontParams.det_reactionJacobian_nInf_neg_iff isBiophysical_frontParams.psi_pos
      isBiophysical_frontParams.v2_ne_zero isBiophysical_frontParams.v4_ne_zero, hd_eq]; linarith
  exact ⟨Vlow, frontParams.nInf Vlow, Vmid, frontParams.nInf Vmid, Vhigh, frontParams.nInf Vhigh,
    hVlow_mem, ⟨by linarith [hVmid_mem.1], by linarith [hVmid_mem.2]⟩,
    ⟨by linarith [hVhigh_mem.1], by linarith [hVhigh_mem.2]⟩,
    by linarith [hVlow_mem.2, hVmid_mem.1], by linarith [hVmid_mem.2, hVhigh_mem.1],
    hstab_low, hstab_high, heq_mid, htr_mid, hdet_mid,
    frontParams.not_isLyapunovStable_of_det_reactionJacobian_neg
      isBiophysical_frontParams.v2_ne_zero isBiophysical_frontParams.v4_ne_zero heq_mid hdet_mid⟩

end Papers.arxiv_2111_00168
