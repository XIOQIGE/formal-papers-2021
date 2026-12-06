module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v2, 2023), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2108_01771.AugmentedPolicy

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# CVaR Optimal Control, `[0, \bar{a}]` Threshold Reduction, and Algorithm 2

This module formalizes Problem 2 (CVaR-optimal control), Assumption 1(2) and Remark 1 finiteness,
the Rockafellar–Uryasev threshold reduction to `[0, \bar{a}]`, Algorithm 2 dynamic programming on
`S × \mathbb{R}`, and Theorem 1 Part 1 (continuity, boundedness on `S × \mathcal{Z}`, and Borel
measurable selector existence) from Smith and Chapman (arXiv:2108.01771):

1. **Assumption 1(2), Extended-Real CVaR, and Remark 1 Finiteness** (`main.tex` lines 218–225,
   256–260, 301–306):
   defines `ControlSystemModel.Assumption1CVaR`, `paperCVaREReal`, `optimalCVaRValueEReal`, and
   proves `\underline{b} \le J_\alpha^*(x) < +\infty` without upper cost bounds.
2. **Problem 2, Shift Invariance, and Step 3** (`main.tex` lines 301–303, 350–365, 415):
   defines `policyCVaRAt`, `policyCVaR`, `optimalCVaRValue`, `translatedOptimalCVaRValue`,
   `IsOptimalForCVaRAt`, proves independence of initial threshold `s_0`, `W_\alpha^* = J_\alpha^*
   - \underline{b}`, and `J_\alpha^*(x) \le \inf_{\pi \in \Pi'} \mathrm{CVaR}_{\alpha, x}^\pi(Z)`.
3. **Step 4 Inner Problem and `[0, \bar{a}]` Reduction** (`main.tex` lines 354–364,
   Eq. (11), Eq. (12)):
   defines `cvarInnerValueAt`, `cvarInnerValue`, and proves
   `W_\alpha^*(x) = \inf_{s \in [0, \bar{a}]} (s + \alpha^{-1} J^*(x, s))`.
4. **Algorithm 2 and Theorem 1 Part 1** (`main.tex` lines 371–383, Algorithm 2,
   Theorem 1):
   defines `cvarStepOp`, `cvarDPFromEnd`, `cvarDPValue`, `cvarDPActionValue`, proves global slab
   bounds and `[-\bar{a}, \bar{a}]`-box bounds, proves joint continuity of `cvarDPFromEnd`,
   `cvarDPValue`, `cvarDPActionValue`, and extracts Borel measurable selectors
   `\kappa_t : S × \mathbb{R} \to A` via `BergeMaximum`.

## Main declarations

* `Papers.arxiv_2108_01771.ControlSystemModel.Assumption1CVaR`,
  `Papers.arxiv_2108_01771.paperCVaREReal`,
  `Papers.arxiv_2108_01771.ControlSystemModel.optimalCVaRValueEReal`: Assumption 1(2) and
  extended-real Problem 2 value (`Remark 1`).
* `Papers.arxiv_2108_01771.ControlSystemModel.policyCVaRAt`,
  `Papers.arxiv_2108_01771.ControlSystemModel.optimalCVaRValue`,
  `Papers.arxiv_2108_01771.ControlSystemModel.translatedOptimalCVaRValue`,
  `Papers.arxiv_2108_01771.ControlSystemModel.cvarInnerValue`: Problem 2 (`J_\alpha^*`), Step 3
  (`W_\alpha^*`), and Step 4 (`J^*(x, s)`).
* `Papers.arxiv_2108_01771.ControlSystemModel.cvarStepOp`,
  `Papers.arxiv_2108_01771.ControlSystemModel.cvarDPFromEnd`,
  `Papers.arxiv_2108_01771.ControlSystemModel.cvarDPValue`,
  `Papers.arxiv_2108_01771.ControlSystemModel.cvarDPActionValue`: Algorithm 2 iterates `J_t` and
  action-value functions `v_{t+1}`.
* `Papers.arxiv_2108_01771.exists_cvarDP_selector_of_assumption2`: Theorem 1 Part 1 continuity,
  boundedness on `S × \mathcal{Z}`, and Borel measurable selector extraction.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section II-B & III: Assumption 1(2), Extended-Real CVaR, and Remark 1 Finiteness -/

section Assumption1CVaRAndRemark1

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Assumption 1(2) for CVaR-optimal control (`main.tex` line 222): there exists a Borel
measurable policy `\pi \in \Pi` such that `E_x^\pi(|Z|) < +\infty` for all `x \in S`. -/
@[expose]
def ControlSystemModel.Assumption1CVaR (M : ControlSystemModel S A D) : Prop :=
  ∃ (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π),
    ∀ x : S, Integrable M.augCumulativeCost (augTrajMeasure M π hπ x 0)

theorem ControlSystemModel.assumption1CVaR_iff (M : ControlSystemModel S A D) :
    M.Assumption1CVaR ↔
      ∃ (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π),
        ∀ x : S, Integrable M.augCumulativeCost (augTrajMeasure M π hπ x 0) := by rfl

private lemma integrable_augCumulativeCost_of_bdd (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (π : AugPolicy S A)
    (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    Integrable M.augCumulativeCost (augTrajMeasure M π hπ x s₀) := by
  refine Integrable.of_mem_Icc M.cumCostLowerBound (((M.horizon : ℝ) + 1) * dBar)
    M.measurable_augCumulativeCost.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
  exact M.augCumulativeCost_bounds hM ω

private lemma integrable_augTranslatedCumulativeCost_of_bdd (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (π : AugPolicy S A)
    (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    Integrable M.augTranslatedCumulativeCost (augTrajMeasure M π hπ x s₀) := by
  refine Integrable.of_mem_Icc 0 (M.cumCostSpan dBar)
    M.measurable_augTranslatedCumulativeCost.aemeasurable (Eventually.of_forall fun ω ↦ ?_)
  exact M.augTranslatedCumulativeCost_bounds hM ω

/-- Sufficient condition for Assumption 1(2) (`main.tex` line 225): if `c` and `c_N` are bounded
above by `dBar` and `[Nonempty A]`, then `M.Assumption1CVaR` holds. -/
theorem hasUpperCostBound_imp_assumption1CVaR (M : ControlSystemModel S A D) [Nonempty A]
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) :
    M.Assumption1CVaR := by
  let ⟨p₀⟩ := (inferInstance : Nonempty {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π})
  exact ⟨p₀.1, p₀.2, fun x ↦ integrable_augCumulativeCost_of_bdd M hM p₀.1 p₀.2 x 0⟩

/-- Extended-real CVaR `\mathrm{CVaR}_\alpha(Z) \in \overline{\mathbb{R}}` matching `main.tex`
line 260: equals `(paperCVaR P α Z : EReal)` when `Z \in L^1(P)` and `+∞` otherwise. -/
@[expose]
noncomputable def paperCVaREReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : ℝ) (Z : Ω → ℝ) : EReal := by
  classical
  exact if Integrable Z P then (paperCVaR P α Z : EReal) else ⊤

/-- When `Z` is `P`-integrable, `paperCVaREReal P α Z = (paperCVaR P α Z : EReal)`. -/
theorem paperCVaREReal_eq_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (α : ℝ)
    {Z : Ω → ℝ} (hint : Integrable Z P) :
    paperCVaREReal P α Z = (paperCVaR P α Z : EReal) := by
  classical
  dsimp only [paperCVaREReal]
  simp [hint]

/-- When `Z` is not `P`-integrable, `paperCVaREReal P α Z = ⊤`. -/
theorem paperCVaREReal_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (α : ℝ)
    {Z : Ω → ℝ} (hnot : ¬ Integrable Z P) :
    paperCVaREReal P α Z = ⊤ := by
  classical
  dsimp only [paperCVaREReal]
  simp [hnot]

/-- On a probability space, if `b \le Z` everywhere and `\alpha \in (0, 1]`, then
`(b : EReal) \le paperCVaREReal P α Z`. -/
theorem coe_le_paperCVaREReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (b : ℝ) {Z : Ω → ℝ}
    (hb : ∀ ω, b ≤ Z ω) :
    (b : EReal) ≤ paperCVaREReal P α Z := by
  classical
  dsimp only [paperCVaREReal]
  split_ifs with hint
  · rw [EReal.coe_le_coe_iff]
    refine le_trans ?_ (integral_le_paperCVaR hα hint)
    calc b = ∫ _ω : Ω, b ∂P := by simp
      _ ≤ ∫ ω, Z ω ∂P := integral_mono (integrable_const b) hint hb
  · exact le_top

/-- Extended-real optimal CVaR value function `J_\alpha^*(x) \in \overline{\mathbb{R}}` over all
history-dependent policies `\pi \in \Pi` (`main.tex` Problem 2 & Remark 1, lines 301–306). -/
@[expose]
noncomputable def ControlSystemModel.optimalCVaRValueEReal (M : ControlSystemModel S A D)
    (α : ℝ) (x : S) : EReal :=
  ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
    paperCVaREReal (augTrajMeasure M p.1 p.2 x 0) α M.augCumulativeCost

/-- Remark 1 (`main.tex` lines 304–306): under `Assumption1CVaR`, `J_\alpha^*(x)` satisfies
`\underline{b} \le J_\alpha^*(x) < +\infty` for all `x \in S` and `\alpha \in (0, 1]`. -/
theorem ControlSystemModel.cumCostLowerBound_le_optimalCVaRValueEReal_lt_top
    (M : ControlSystemModel S A D) (hA1 : M.Assumption1CVaR)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (x : S) :
    (M.cumCostLowerBound : EReal) ≤ M.optimalCVaRValueEReal α x ∧
      M.optimalCVaRValueEReal α x < ⊤ := by
  obtain ⟨π, hπ, hint⟩ := hA1
  refine ⟨le_iInf fun p ↦ coe_le_paperCVaREReal hα M.cumCostLowerBound
      (fun ω ↦ M.cumCostLowerBound_le_cumulativeCost _), ?_⟩
  calc M.optimalCVaRValueEReal α x
      ≤ paperCVaREReal (augTrajMeasure M π hπ x 0) α M.augCumulativeCost :=
        iInf_le (fun p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
          paperCVaREReal (augTrajMeasure M p.1 p.2 x 0) α M.augCumulativeCost) ⟨π, hπ⟩
    _ = (paperCVaR (augTrajMeasure M π hπ x 0) α M.augCumulativeCost : EReal) :=
        paperCVaREReal_eq_coe α (hint x)
    _ < ⊤ := EReal.coe_lt_top _

end Assumption1CVaRAndRemark1

/-! ## Section III-B2: Problem 2, Threshold-Shift Invariance, and Step 3 -/

section Problem2AndStep3

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Policy CVaR `\mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z)` under augmented trajectory measure
`augTrajMeasure M π hπ x s₀` (`main.tex` line 244, `supp_material.tex` lines 102, 113). -/
@[expose]
noncomputable def ControlSystemModel.policyCVaRAt (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) (s₀ : ℝ) : ℝ :=
  paperCVaR (augTrajMeasure M π hπ x s₀) α M.augCumulativeCost

theorem ControlSystemModel.policyCVaRAt_def (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) (s₀ : ℝ) :
    M.policyCVaRAt α π hπ x s₀ =
      paperCVaR (augTrajMeasure M π hπ x s₀) α M.augCumulativeCost := by rfl

/-- Policy CVaR `\mathrm{CVaR}_{\alpha, x}^\pi(Z)` evaluated from canonical threshold `s_0 = 0`. -/
@[expose]
noncomputable def ControlSystemModel.policyCVaR (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) : ℝ :=
  M.policyCVaRAt α π hπ x 0

theorem ControlSystemModel.policyCVaR_def (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) :
    M.policyCVaR α π hπ x = M.policyCVaRAt α π hπ x 0 := by rfl

/-- Translated policy CVaR `\mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z')`. -/
@[expose]
noncomputable def ControlSystemModel.policyTranslatedCVaRAt (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) (s₀ : ℝ) : ℝ :=
  paperCVaR (augTrajMeasure M π hπ x s₀) α M.augTranslatedCumulativeCost

theorem ControlSystemModel.policyTranslatedCVaRAt_def (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) (s₀ : ℝ) :
    M.policyTranslatedCVaRAt α π hπ x s₀ =
      paperCVaR (augTrajMeasure M π hπ x s₀) α M.augTranslatedCumulativeCost := by rfl

/-- Translated policy CVaR `\mathrm{CVaR}_{\alpha, x}^\pi(Z')` at `s_0 = 0`. -/
@[expose]
noncomputable def ControlSystemModel.policyTranslatedCVaR (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) : ℝ :=
  M.policyTranslatedCVaRAt α π hπ x 0

theorem ControlSystemModel.policyTranslatedCVaR_def (M : ControlSystemModel S A D)
    (α : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) :
    M.policyTranslatedCVaR α π hπ x = M.policyTranslatedCVaRAt α π hπ x 0 := by rfl

/-- Lower bound `\underline{b} \le \mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z)` under
`M.HasUpperCostBound dBar`. -/
theorem ControlSystemModel.cumCostLowerBound_le_policyCVaRAt (M : ControlSystemModel S A D)
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    M.cumCostLowerBound ≤ M.policyCVaRAt α π hπ x s₀ := by
  have hint := integrable_augCumulativeCost_of_bdd M hM π hπ x s₀
  refine le_trans ?_ (integral_le_paperCVaR hα hint)
  calc M.cumCostLowerBound
      = ∫ _ω, M.cumCostLowerBound ∂(augTrajMeasure M π hπ x s₀) := by simp
    _ ≤ ∫ ω, M.augCumulativeCost ω ∂(augTrajMeasure M π hπ x s₀) :=
        integral_mono (integrable_const _) hint fun ω ↦ M.cumCostLowerBound_le_cumulativeCost _

/-- Non-negativity `0 \le \mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z')`. -/
theorem ControlSystemModel.policyTranslatedCVaRAt_nonneg (M : ControlSystemModel S A D)
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    0 ≤ M.policyTranslatedCVaRAt α π hπ x s₀ := by
  have hint := integrable_augTranslatedCumulativeCost_of_bdd M hM π hπ x s₀
  exact le_trans (integral_nonneg fun ω ↦ M.augTranslatedCumulativeCost_nonneg ω)
    (integral_le_paperCVaR hα hint)

/-- Exact shift identity `policyTranslatedCVaRAt M α π hπ x s₀ + b = policyCVaRAt M α π hπ x s₀`
(Footnote 11, `main.tex` line 350). -/
theorem ControlSystemModel.policyCVaRAt_eq_add_policyTranslatedCVaRAt
    (M : ControlSystemModel S A D) {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hM : M.HasUpperCostBound dBar) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (x : S) (s₀ : ℝ) :
    M.policyCVaRAt α π hπ x s₀ = M.cumCostLowerBound + M.policyTranslatedCVaRAt α π hπ x s₀ := by
  have hint' := integrable_augTranslatedCumulativeCost_of_bdd M hM π hπ x s₀
  have heq : M.augCumulativeCost =
      fun ω ↦ M.augTranslatedCumulativeCost ω + M.cumCostLowerBound := by
    ext ω; rw [M.augCumulativeCost_eq ω, add_comm]
  rw [policyCVaRAt, policyTranslatedCVaRAt, heq, paperCVaR_add_const hα hint' M.cumCostLowerBound,
    add_comm]

private lemma integral_map_augToTrajectory_eq (M : ControlSystemModel S A D)
    {π₁ π₂ : AugPolicy S A} (hπ₁ : IsMeasurableAugPolicy M.horizon π₁)
    (hπ₂ : IsMeasurableAugPolicy M.horizon π₂) (x : S) (s₁ s₂ : ℝ)
    (hmarg : (augTrajMeasure M π₁ hπ₁ x s₁).map (augToTrajectory M.horizon) =
      (augTrajMeasure M π₂ hπ₂ x s₂).map (augToTrajectory M.horizon))
    {g : Trajectory S A M.horizon → ℝ} (hg : Measurable g) :
    ∫ ω, g (augToTrajectory M.horizon ω) ∂(augTrajMeasure M π₁ hπ₁ x s₁) =
      ∫ ω, g (augToTrajectory M.horizon ω) ∂(augTrajMeasure M π₂ hπ₂ x s₂) := by
  rw [← integral_map (measurable_augToTrajectory M.horizon).aemeasurable hg.aestronglyMeasurable,
    hmarg,
    integral_map (measurable_augToTrajectory M.horizon).aemeasurable hg.aestronglyMeasurable]

/-- Threshold-shift equivariance of `policyCVaRAt` under `shiftAugPolicy`. -/
theorem ControlSystemModel.policyCVaRAt_shiftAugPolicy (M : ControlSystemModel S A D)
    (α Δ : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    M.policyCVaRAt α (shiftAugPolicy Δ π) (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) x
        (s₀ + Δ) =
      M.policyCVaRAt α π hπ x s₀ := by
  have hmarg := map_augToTrajectory_augTrajMeasure_shiftAugPolicy M Δ π hπ x s₀
  have hobj :
      paperCVaRObj (augTrajMeasure M (shiftAugPolicy Δ π)
          (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) x (s₀ + Δ)) α M.augCumulativeCost =
        paperCVaRObj (augTrajMeasure M π hπ x s₀) α M.augCumulativeCost := by
    ext r
    simp only [paperCVaRObj_apply]
    have hg : Measurable (fun τ : Trajectory S A M.horizon ↦ max (M.cumulativeCost τ - r) 0) :=
      ((M.measurable_cumulativeCost.sub measurable_const).max measurable_const)
    have hint := integral_map_augToTrajectory_eq M (isMeasurableAugPolicy_shiftAugPolicy Δ hπ)
      hπ x (s₀ + Δ) s₀ hmarg hg
    simp_rw [ControlSystemModel.augCumulativeCost_def]
    rw [hint]
  simp only [policyCVaRAt, paperCVaR_apply, hobj]

/-- Threshold-shift equivariance of `policyTranslatedCVaRAt` under `shiftAugPolicy`. -/
theorem ControlSystemModel.policyTranslatedCVaRAt_shiftAugPolicy (M : ControlSystemModel S A D)
    (α Δ : ℝ) (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s₀ : ℝ) :
    M.policyTranslatedCVaRAt α (shiftAugPolicy Δ π)
        (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) x (s₀ + Δ) =
      M.policyTranslatedCVaRAt α π hπ x s₀ := by
  have hmarg := map_augToTrajectory_augTrajMeasure_shiftAugPolicy M Δ π hπ x s₀
  have hobj :
      paperCVaRObj (augTrajMeasure M (shiftAugPolicy Δ π)
          (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) x (s₀ + Δ))
          α M.augTranslatedCumulativeCost =
        paperCVaRObj (augTrajMeasure M π hπ x s₀) α M.augTranslatedCumulativeCost := by
    ext r
    simp only [paperCVaRObj_apply]
    have hg : Measurable (fun τ : Trajectory S A M.horizon ↦
        max (M.translatedCumulativeCost τ - r) 0) :=
      ((M.measurable_translatedCumulativeCost.sub measurable_const).max measurable_const)
    have hint := integral_map_augToTrajectory_eq M (isMeasurableAugPolicy_shiftAugPolicy Δ hπ)
      hπ x (s₀ + Δ) s₀ hmarg hg
    simp_rw [ControlSystemModel.augTranslatedCumulativeCost_def]
    rw [hint]
  simp only [policyTranslatedCVaRAt, paperCVaR_apply, hobj]

/-- Problem 2 optimal CVaR value function `J_\alpha^*(x) := \inf_{\pi \in \Pi}
\mathrm{CVaR}_{\alpha, x}^\pi(Z)` (`main.tex` line 302). -/
@[expose]
noncomputable def ControlSystemModel.optimalCVaRValue (M : ControlSystemModel S A D)
    (α : ℝ) (x : S) : ℝ :=
  ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π}, M.policyCVaR α p.1 p.2 x

theorem ControlSystemModel.optimalCVaRValue_def (M : ControlSystemModel S A D)
    (α : ℝ) (x : S) :
    M.optimalCVaRValue α x =
      ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
        M.policyCVaR α p.1 p.2 x := by rfl

/-- Step 3 translated optimal CVaR value function `W_\alpha^*(x) := \inf_{\pi \in \Pi}
\mathrm{CVaR}_{\alpha, x}^\pi(Z')` (`main.tex` line 350). -/
@[expose]
noncomputable def ControlSystemModel.translatedOptimalCVaRValue (M : ControlSystemModel S A D)
    (α : ℝ) (x : S) : ℝ :=
  ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
    M.policyTranslatedCVaR α p.1 p.2 x

theorem ControlSystemModel.translatedOptimalCVaRValue_def (M : ControlSystemModel S A D)
    (α : ℝ) (x : S) :
    M.translatedOptimalCVaRValue α x =
      ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
        M.policyTranslatedCVaR α p.1 p.2 x := by rfl

private lemma bddBelow_range_policyCVaRAt (M : ControlSystemModel S A D)
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) (s₀ : ℝ) :
    BddBelow (Set.range fun p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      M.policyCVaRAt α p.1 p.2 x s₀) :=
  ⟨M.cumCostLowerBound, by
    rintro _ ⟨p, rfl⟩
    exact M.cumCostLowerBound_le_policyCVaRAt hα hM p.1 p.2 x s₀⟩

private lemma bddBelow_range_policyTranslatedCVaRAt (M : ControlSystemModel S A D)
    {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) (s₀ : ℝ) :
    BddBelow (Set.range fun p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      M.policyTranslatedCVaRAt α p.1 p.2 x s₀) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact M.policyTranslatedCVaRAt_nonneg hα hM p.1 p.2 x s₀⟩

/-- Under `M.HasUpperCostBound dBar` and `[Nonempty A]`, `M.optimalCVaRValueEReal α x`
coincides with `(M.optimalCVaRValue α x : EReal)`. -/
theorem ControlSystemModel.optimalCVaRValueEReal_eq_coe (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.optimalCVaRValueEReal α x = (M.optimalCVaRValue α x : EReal) := by
  rw [optimalCVaRValueEReal, optimalCVaRValue]
  have h_eq : ∀ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
      paperCVaREReal (augTrajMeasure M p.1 p.2 x 0) α M.augCumulativeCost =
        (M.policyCVaR α p.1 p.2 x : EReal) := fun p ↦
    paperCVaREReal_eq_coe α (integrable_augCumulativeCost_of_bdd M hM p.1 p.2 x 0)
  simp_rw [h_eq]
  have h_bdd := bddBelow_range_policyCVaRAt M hα hM x 0
  let p₀ := Classical.arbitrary {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π}
  let lhs : EReal := ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
    (M.policyCVaR α p.1 p.2 x : EReal)
  have h_low : (M.cumCostLowerBound : EReal) ≤ lhs :=
    le_iInf fun p ↦ EReal.coe_le_coe_iff.mpr (M.cumCostLowerBound_le_policyCVaRAt hα hM p.1 p.2 x 0)
  have h_lt_top : lhs < ⊤ :=
    (iInf_le (fun p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      (M.policyCVaR α p.1 p.2 x : EReal)) p₀).trans_lt (EReal.coe_lt_top _)
  have h_toReal : (lhs.toReal : EReal) = lhs :=
    EReal.coe_toReal (ne_of_lt h_lt_top) (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) h_low))
  refine le_antisymm ?_ ?_
  · change lhs ≤ _
    rw [← h_toReal, EReal.coe_le_coe_iff]
    refine le_ciInf fun p ↦ ?_
    rw [← EReal.coe_le_coe_iff, h_toReal]
    exact iInf_le (fun q : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
      (M.policyCVaR α q.1 q.2 x : EReal)) p
  · refine le_iInf fun p ↦ ?_
    rw [EReal.coe_le_coe_iff]
    exact ciInf_le h_bdd p

/-- Independence of `s_0`: minimizing `\mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z)`
over `\pi \in \Pi` gives `M.optimalCVaRValue α x` for every `s_0 \in \mathbb{R}`. -/
theorem ControlSystemModel.optimalCVaRValue_eq_iInf_at (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar)
    (x : S) (s₀ : ℝ) :
    M.optimalCVaRValue α x =
      ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
        M.policyCVaRAt α p.1 p.2 x s₀ := by
  have h_bdd0 := bddBelow_range_policyCVaRAt M hα hM x 0
  have h_bdds := bddBelow_range_policyCVaRAt M hα hM x s₀
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    have hshift : M.policyCVaRAt α p.1 p.2 x s₀ =
        M.policyCVaR α (shiftAugPolicy (-s₀) p.1)
          (isMeasurableAugPolicy_shiftAugPolicy (-s₀) p.2) x := by
      simpa [policyCVaR, add_neg_cancel] using
        (M.policyCVaRAt_shiftAugPolicy α (-s₀) p.1 p.2 x s₀).symm
    rw [hshift]
    exact ciInf_le h_bdd0
      ⟨shiftAugPolicy (-s₀) p.1, isMeasurableAugPolicy_shiftAugPolicy (-s₀) p.2⟩
  · refine le_ciInf fun p ↦ ?_
    have hshift : M.policyCVaR α p.1 p.2 x =
        M.policyCVaRAt α (shiftAugPolicy s₀ p.1)
          (isMeasurableAugPolicy_shiftAugPolicy s₀ p.2) x s₀ := by
      simpa [policyCVaR, zero_add] using (M.policyCVaRAt_shiftAugPolicy α s₀ p.1 p.2 x 0).symm
    rw [hshift]
    exact ciInf_le h_bdds ⟨shiftAugPolicy s₀ p.1, isMeasurableAugPolicy_shiftAugPolicy s₀ p.2⟩

/-- Independence of `s_0` for `translatedOptimalCVaRValue`: for every `s_0 \in \mathbb{R}`,
`W_\alpha^*(x) = \inf_{\pi \in \Pi} \mathrm{CVaR}_{\alpha, (x, s_0)}^\pi(Z')`. -/
theorem ControlSystemModel.translatedOptimalCVaRValue_eq_iInf_at (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar)
    (x : S) (s₀ : ℝ) :
    M.translatedOptimalCVaRValue α x =
      ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
        M.policyTranslatedCVaRAt α p.1 p.2 x s₀ := by
  have h_bdd0 := bddBelow_range_policyTranslatedCVaRAt M hα hM x 0
  have h_bdds := bddBelow_range_policyTranslatedCVaRAt M hα hM x s₀
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    have hshift : M.policyTranslatedCVaRAt α p.1 p.2 x s₀ =
        M.policyTranslatedCVaR α (shiftAugPolicy (-s₀) p.1)
          (isMeasurableAugPolicy_shiftAugPolicy (-s₀) p.2) x := by
      simpa [policyTranslatedCVaR, add_neg_cancel] using
        (M.policyTranslatedCVaRAt_shiftAugPolicy α (-s₀) p.1 p.2 x s₀).symm
    rw [hshift]
    exact ciInf_le h_bdd0
      ⟨shiftAugPolicy (-s₀) p.1, isMeasurableAugPolicy_shiftAugPolicy (-s₀) p.2⟩
  · refine le_ciInf fun p ↦ ?_
    have hshift : M.policyTranslatedCVaR α p.1 p.2 x =
        M.policyTranslatedCVaRAt α (shiftAugPolicy s₀ p.1)
          (isMeasurableAugPolicy_shiftAugPolicy s₀ p.2) x s₀ := by
      simpa [policyTranslatedCVaR, zero_add] using
        (M.policyTranslatedCVaRAt_shiftAugPolicy α s₀ p.1 p.2 x 0).symm
    rw [hshift]
    exact ciInf_le h_bdds ⟨shiftAugPolicy s₀ p.1, isMeasurableAugPolicy_shiftAugPolicy s₀ p.2⟩

/-- Step 3 (`main.tex` line 350): `W_\alpha^*(x) = J_\alpha^*(x) - \underline{b}` and equivalently
`J_\alpha^*(x) = \underline{b} + W_\alpha^*(x)`. -/
theorem ControlSystemModel.translatedOptimalCVaRValue_eq_sub (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.translatedOptimalCVaRValue α x = M.optimalCVaRValue α x - M.cumCostLowerBound := by
  have h_eq : ∀ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
      M.policyCVaR α p.1 p.2 x = M.cumCostLowerBound + M.policyTranslatedCVaR α p.1 p.2 x :=
    fun p ↦ M.policyCVaRAt_eq_add_policyTranslatedCVaRAt hα hM p.1 p.2 x 0
  have h_bdd_W := bddBelow_range_policyTranslatedCVaRAt M hα hM x 0
  have h_bdd_J := bddBelow_range_policyCVaRAt M hα hM x 0
  have hsum : M.optimalCVaRValue α x = M.cumCostLowerBound + M.translatedOptimalCVaRValue α x := by
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add']
      refine le_ciInf fun p ↦ ?_
      rw [sub_le_iff_le_add', ← h_eq p]
      exact ciInf_le h_bdd_J p
    · refine le_ciInf fun p ↦ ?_
      rw [h_eq p]
      exact add_le_add_right (ciInf_le h_bdd_W p) _
  linarith

/-- Lower bound comparing Problem 2 over `\Pi` against any deterministic Markov policy
`\mu \in \Pi'` (`main.tex` Eq. (16), line 414):
`J_\alpha^*(x) \le \mathrm{CVaR}_{\alpha, x}^\mu(Z)`. -/
theorem ControlSystemModel.optimalCVaRValue_le_markovCVaR (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar)
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) (x : S) :
    M.optimalCVaRValue α x ≤ paperCVaR (markovTrajMeasure M μ hμ x) α M.cumulativeCost := by
  have h_bdd := bddBelow_range_policyCVaRAt M hα hM x 0
  let π := toAugPolicy M μ hμ
  have hπ := isMeasurableAugPolicy_toAugPolicy M μ hμ
  have hobj :
      paperCVaRObj (augTrajMeasure M π hπ x 0) α M.augCumulativeCost =
        paperCVaRObj (markovTrajMeasure M μ hμ x) α M.cumulativeCost := by
    ext r
    simp only [paperCVaRObj_apply]
    have hg : Measurable (fun τ : Trajectory S A M.horizon ↦ max (M.cumulativeCost τ - r) 0) :=
      (M.measurable_cumulativeCost.sub measurable_const).max measurable_const
    have h_int : ∫ ω, max (M.augCumulativeCost ω - r) 0 ∂(augTrajMeasure M π hπ x 0) =
        ∫ τ, max (M.cumulativeCost τ - r) 0 ∂(markovTrajMeasure M μ hμ x) := by
      simp_rw [ControlSystemModel.augCumulativeCost_def]
      rw [← map_augToTrajectory_augTrajMeasure_toAugPolicy M μ hμ x 0,
        integral_map (measurable_augToTrajectory M.horizon).aemeasurable hg.aestronglyMeasurable]
    rw [h_int]
  have h_eq :
      M.policyCVaR α π hπ x = paperCVaR (markovTrajMeasure M μ hμ x) α M.cumulativeCost := by
    simp only [policyCVaR, policyCVaRAt, paperCVaR_apply, hobj]
  rw [← h_eq]
  exact ciInf_le h_bdd ⟨π, hπ⟩

end Problem2AndStep3

/-! ## Section III-B2: Step 4 Inner Optimization and Reduction to `[0, \bar{a}]` -/

section Step4Reduction

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Generalized inner optimization problem at initial threshold `s_0` and excess threshold `r`:
`\inf_{\pi \in \Pi} E_{x, s_0}^\pi(\max\{Z' - r, 0\})`. -/
@[expose]
noncomputable def ControlSystemModel.cvarInnerValueAt (M : ControlSystemModel S A D)
    (x : S) (s₀ r : ℝ) : ℝ :=
  ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
    ∫ ω, max (M.augTranslatedCumulativeCost ω - r) 0 ∂(augTrajMeasure M p.1 p.2 x s₀)

theorem ControlSystemModel.cvarInnerValueAt_def (M : ControlSystemModel S A D)
    (x : S) (s₀ r : ℝ) :
    M.cvarInnerValueAt x s₀ r =
      ⨅ p : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π},
        ∫ ω, max (M.augTranslatedCumulativeCost ω - r) 0 ∂(augTrajMeasure M p.1 p.2 x s₀) := by rfl

/-- Inner optimization problem `J^*(x, s) := \inf_{\pi \in \Pi} E_{x, s}^\pi(\max\{Z' - s, 0\})`
(`main.tex` Eq. (11), line 358). -/
@[expose]
noncomputable def ControlSystemModel.cvarInnerValue (M : ControlSystemModel S A D)
    (x : S) (s : ℝ) : ℝ :=
  M.cvarInnerValueAt x s s

theorem ControlSystemModel.cvarInnerValue_def (M : ControlSystemModel S A D)
    (x : S) (s : ℝ) :
    M.cvarInnerValue x s = M.cvarInnerValueAt x s s := by rfl

/-- `cvarInnerValueAt M x s₀ s` is independent of `s_0` and equals `M.cvarInnerValue x s`. -/
theorem ControlSystemModel.cvarInnerValueAt_eq_cvarInnerValue (M : ControlSystemModel S A D)
    [Nonempty A] (x : S) (s₀ s : ℝ) :
    M.cvarInnerValueAt x s₀ s = M.cvarInnerValue x s := by
  have h_bdd0 : BddBelow (Set.range fun p :
        {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
        ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x s₀)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
  have h_bdds : BddBelow (Set.range fun p :
        {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} ↦
        ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x s)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
  have hg : Measurable (fun τ : Trajectory S A M.horizon ↦
      max (M.translatedCumulativeCost τ - s) 0) :=
    (M.measurable_translatedCumulativeCost.sub measurable_const).max measurable_const
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    let p' : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} :=
      ⟨shiftAugPolicy (s₀ - s) p.1, isMeasurableAugPolicy_shiftAugPolicy (s₀ - s) p.2⟩
    have hmarg := map_augToTrajectory_augTrajMeasure_shiftAugPolicy M (s₀ - s) p.1 p.2 x s
    have hsub : s + (s₀ - s) = s₀ := by ring
    rw [hsub] at hmarg
    have heq := integral_map_augToTrajectory_eq M p'.2 p.2 x s₀ s hmarg hg
    simp_rw [← ControlSystemModel.augTranslatedCumulativeCost_def] at heq
    rw [← heq]
    exact ciInf_le h_bdd0 p'
  · refine le_ciInf fun p ↦ ?_
    let p' : {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π} :=
      ⟨shiftAugPolicy (s - s₀) p.1, isMeasurableAugPolicy_shiftAugPolicy (s - s₀) p.2⟩
    have hmarg := map_augToTrajectory_augTrajMeasure_shiftAugPolicy M (s - s₀) p.1 p.2 x s₀
    have hsub : s₀ + (s - s₀) = s := by ring
    rw [hsub] at hmarg
    have heq := integral_map_augToTrajectory_eq M p'.2 p.2 x s s₀ hmarg hg
    simp_rw [← ControlSystemModel.augTranslatedCumulativeCost_def] at heq
    rw [← heq]
    exact ciInf_le h_bdds p'

/-- For `\alpha \in (0, 1]` and any augmented trajectory measure `P`, the Rockafellar–Uryasev
objective for non-negative `Z'` satisfies `0 \le s + \alpha^{-1} E(\max\{Z' - s, 0\})`. -/
private lemma zero_le_paperCVaRObj_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {Z' : Ω → ℝ}
    (hZ' : Integrable Z' P) (hZ'_nn : ∀ ω, 0 ≤ Z' ω) (s : ℝ) :
    0 ≤ paperCVaRObj P α Z' s := by
  have h_int : 0 ≤ ∫ ω, Z' ω ∂P := integral_nonneg hZ'_nn
  have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2
  have hsub : (∫ ω, Z' ω ∂P) - s = ∫ ω, (Z' ω - s) ∂P := by
    rw [integral_sub hZ' (integrable_const s), integral_const, probReal_univ, one_smul]
  have hint_le : ∫ ω, (Z' ω - s) ∂P ≤ ∫ ω, max (Z' ω - s) 0 ∂P :=
    integral_mono (hZ'.sub (integrable_const s))
      ((hZ'.sub (integrable_const s)).sup (integrable_zero Ω ℝ P)) (fun _ ↦ le_max_left _ _)
  have hnn : 0 ≤ ∫ ω, max (Z' ω - s) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
  have hmul : ∫ ω, max (Z' ω - s) 0 ∂P ≤ α⁻¹ * ∫ ω, max (Z' ω - s) 0 ∂P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1α hnn
  rw [paperCVaRObj_apply]
  linarith

/-- Step 4 first equality (`main.tex` lines 354–364):
`W_\alpha^*(x) = \inf_{s \in \mathbb{R}} (s + \alpha^{-1} J^*(x, s))`. -/
theorem ControlSystemModel.translatedOptimalCVaRValue_eq_iInf (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.translatedOptimalCVaRValue α x = ⨅ s : ℝ, (s + α⁻¹ * M.cvarInnerValue x s) := by
  let Pol := {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π}
  let f : Pol → ℝ → ℝ := fun p s ↦
    paperCVaRObj (augTrajMeasure M p.1 p.2 x 0) α M.augTranslatedCumulativeCost s
  have hf_nn : ∀ p s, 0 ≤ f p s := fun p s ↦
    zero_le_paperCVaRObj_of_nonneg hα
      (integrable_augTranslatedCumulativeCost_of_bdd M hM p.1 p.2 x 0)
      M.augTranslatedCumulativeCost_nonneg s
  have h_comm : (⨅ p : Pol, ⨅ s : ℝ, f p s) = ⨅ s : ℝ, ⨅ p : Pol, f p s := by
    have h_bdd_s : ∀ p : Pol, BddBelow (Set.range (f p)) := fun p ↦
      ⟨0, by rintro _ ⟨s, rfl⟩; exact hf_nn p s⟩
    have h_bdd_p : ∀ s : ℝ, BddBelow (Set.range fun p : Pol ↦ f p s) := fun s ↦
      ⟨0, by rintro _ ⟨p, rfl⟩; exact hf_nn p s⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun s ↦ le_ciInf fun p ↦ ?_
      exact (ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact le_ciInf (hf_nn q)⟩ p).trans
        (ciInf_le (h_bdd_s p) s)
    · refine le_ciInf fun p ↦ le_ciInf fun s ↦ ?_
      exact (ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact le_ciInf fun q ↦ hf_nn q r⟩ s).trans
        (ciInf_le (h_bdd_p s) p)
  have h_s_eq : ∀ s : ℝ, (⨅ p : Pol, f p s) = s + α⁻¹ * M.cvarInnerValue x s := by
    intro s
    rw [← M.cvarInnerValueAt_eq_cvarInnerValue x 0 s, cvarInnerValueAt]
    have h_bdd_g : BddBelow (Set.range fun p : Pol ↦
        ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0)) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
    have h_bdd_f : BddBelow (Set.range fun p : Pol ↦ f p s) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact hf_nn p s⟩
    have hα_pos : 0 < α⁻¹ := inv_pos.mpr hα.1
    refine le_antisymm ?_ ?_
    · have hmul : α * ((⨅ p : Pol, f p s) - s) ≤
          ⨅ p : Pol,
            ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
        refine le_ciInf fun p ↦ ?_
        have hle : (⨅ q : Pol, f q s) ≤ f p s := ciInf_le h_bdd_f p
        dsimp only [f] at hle
        rw [paperCVaRObj_apply] at hle
        have hsub : (⨅ q : Pol, f q s) - s ≤
            α⁻¹ * ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M p.1 p.2 x 0) :=
          sub_le_iff_le_add'.mpr hle
        calc α * ((⨅ q : Pol, f q s) - s)
            ≤ α * (α⁻¹ * ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
                ∂(augTrajMeasure M p.1 p.2 x 0)) :=
              mul_le_mul_of_nonneg_left hsub hα.1.le
          _ = ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
                ∂(augTrajMeasure M p.1 p.2 x 0) :=
              mul_inv_cancel_left₀ hα.1.ne' _
      have hsub2 : (⨅ p : Pol, f p s) - s ≤ α⁻¹ * ⨅ p : Pol,
          ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
        calc (⨅ p : Pol, f p s) - s
            = α⁻¹ * (α * ((⨅ p : Pol, f p s) - s)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα.1.ne', one_mul]
          _ ≤ α⁻¹ * ⨅ p : Pol, ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
                ∂(augTrajMeasure M p.1 p.2 x 0) :=
              mul_le_mul_of_nonneg_left hmul hα_pos.le
      exact sub_le_iff_le_add'.mp hsub2
    · refine le_ciInf fun p ↦ ?_
      dsimp only [f, paperCVaRObj_apply]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ciInf_le h_bdd_g p) hα_pos.le) s
  calc M.translatedOptimalCVaRValue α x
      = ⨅ p : Pol, ⨅ s : ℝ, f p s := by
        simp only [translatedOptimalCVaRValue, policyTranslatedCVaR, policyTranslatedCVaRAt,
          paperCVaR_apply, sInf_range]
        rfl
    _ = ⨅ s : ℝ, ⨅ p : Pol, f p s := h_comm
    _ = ⨅ s : ℝ, (s + α⁻¹ * M.cvarInnerValue x s) := by simp_rw [h_s_eq]

/-- Step 4 reduction to the compact interval `[0, \bar{a}]` (`main.tex` line 362, Eq. (12)):
`W_\alpha^*(x) = \inf_{s \in [0, \bar{a}]} (s + \alpha^{-1} J^*(x, s))`. -/
theorem ControlSystemModel.translatedOptimalCVaRValue_eq_sInf_Icc (M : ControlSystemModel S A D)
    [Nonempty A] {α dBar : ℝ} (hα : α ∈ Set.Ioc 0 1) (hM : M.HasUpperCostBound dBar) (x : S) :
    M.translatedOptimalCVaRValue α x =
      sInf ((fun s : ℝ ↦ s + α⁻¹ * M.cvarInnerValue x s) '' Set.Icc 0 (M.cumCostSpan dBar)) := by
  let _ : Nonempty S := ⟨x⟩
  let Pol := {π : AugPolicy S A // IsMeasurableAugPolicy M.horizon π}
  let h : ℝ → ℝ := fun s ↦ s + α⁻¹ * M.cvarInnerValue x s
  have ha_nn : 0 ≤ M.cumCostSpan dBar := M.cumCostSpan_nonneg hM
  have him_ne : (h '' Set.Icc 0 (M.cumCostSpan dBar)).Nonempty :=
    ⟨h 0, 0, ⟨le_rfl, ha_nn⟩, rfl⟩
  have hα_pos : 0 < α⁻¹ := inv_pos.mpr hα.1
  have h_ge_zero : ∀ s : ℝ, 0 ≤ h s := fun s ↦ by
    dsimp only [h]
    rw [← M.cvarInnerValueAt_eq_cvarInnerValue x 0 s, cvarInnerValueAt]
    have hmul : -s * α ≤ ⨅ p : Pol,
        ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
      refine le_ciInf fun p ↦ ?_
      have hp := zero_le_paperCVaRObj_of_nonneg hα
        (integrable_augTranslatedCumulativeCost_of_bdd M hM p.1 p.2 x 0)
        M.augTranslatedCumulativeCost_nonneg s
      rw [paperCVaRObj_apply] at hp
      have hp1 : -s ≤ α⁻¹ * ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
          ∂(augTrajMeasure M p.1 p.2 x 0) := by linarith
      calc -s * α
          ≤ (α⁻¹ * ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M p.1 p.2 x 0)) * α :=
            mul_le_mul_of_nonneg_right hp1 hα.1.le
        _ = (∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M p.1 p.2 x 0)) * (α⁻¹ * α) := by ring
        _ = ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
            rw [inv_mul_cancel₀ hα.1.ne', mul_one]
    have h_div : -s ≤ α⁻¹ * ⨅ p : Pol,
        ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
      calc -s = α⁻¹ * (-s * α) := by
            calc -s = -s * (α * α⁻¹) := by rw [mul_inv_cancel₀ hα.1.ne', mul_one]
              _ = α⁻¹ * (-s * α) := by ring
        _ ≤ α⁻¹ * ⨅ p : Pol, ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M p.1 p.2 x 0) :=
            mul_le_mul_of_nonneg_left hmul hα_pos.le
    linarith
  have h_bdd_im : BddBelow (h '' Set.Icc 0 (M.cumCostSpan dBar)) :=
    ⟨0, by rintro _ ⟨r, _, rfl⟩; exact h_ge_zero r⟩
  have h_mem0 : h 0 ∈ h '' Set.Icc 0 (M.cumCostSpan dBar) := ⟨0, ⟨le_rfl, ha_nn⟩, rfl⟩
  have h_mema : h (M.cumCostSpan dBar) ∈ h '' Set.Icc 0 (M.cumCostSpan dBar) :=
    ⟨M.cumCostSpan dBar, ⟨ha_nn, le_rfl⟩, rfl⟩
  rw [M.translatedOptimalCVaRValue_eq_iInf hα hM x]
  refine le_antisymm ?_ ?_
  · refine le_csInf him_ne ?_
    rintro _ ⟨s, _, rfl⟩
    exact ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact h_ge_zero r⟩ s
  · refine le_ciInf fun s ↦ ?_
    by_cases hs_neg : s < 0
    · refine (csInf_le h_bdd_im h_mem0).trans ?_
      dsimp only [h]
      rw [← M.cvarInnerValueAt_eq_cvarInnerValue x 0 0,
        ← M.cvarInnerValueAt_eq_cvarInnerValue x 0 s, cvarInnerValueAt, cvarInnerValueAt]
      have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2
      have h_le_s : ∀ p : Pol,
          α⁻¹ * (∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0
            ∂(augTrajMeasure M p.1 p.2 x 0)) ≤
          s + α⁻¹ * (∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
            ∂(augTrajMeasure M p.1 p.2 x 0)) := fun p ↦ by
        have hint0 := integrable_augTranslatedCumulativeCost_of_bdd M hM p.1 p.2 x 0
        have heq0 : (∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0
            ∂(augTrajMeasure M p.1 p.2 x 0)) =
            ∫ ω, M.augTranslatedCumulativeCost ω ∂(augTrajMeasure M p.1 p.2 x 0) :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only
            rw [sub_zero, max_eq_left (M.augTranslatedCumulativeCost_nonneg ω)])
        have heqs : (∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
            ∂(augTrajMeasure M p.1 p.2 x 0)) =
            (∫ ω, M.augTranslatedCumulativeCost ω ∂(augTrajMeasure M p.1 p.2 x 0)) - s := by
          have hpt : (fun ω ↦ max (M.augTranslatedCumulativeCost ω - s) 0) =
              fun ω ↦ M.augTranslatedCumulativeCost ω - s := funext fun ω ↦
            max_eq_left (by linarith [M.augTranslatedCumulativeCost_nonneg ω])
          rw [hpt, integral_sub hint0 (integrable_const s), integral_const, probReal_univ, one_smul]
        rw [heq0, heqs]
        nlinarith
      have hmul : (⨅ p : Pol,
          ∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0 ∂(augTrajMeasure M p.1 p.2 x 0)) -
          α * s ≤
          ⨅ p : Pol,
            ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0 ∂(augTrajMeasure M p.1 p.2 x 0) := by
        refine le_ciInf fun p ↦ ?_
        have hp_le : ∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0
            ∂(augTrajMeasure M p.1 p.2 x 0) ≤
            α * s + ∫ ω, max (M.augTranslatedCumulativeCost ω - s) 0
              ∂(augTrajMeasure M p.1 p.2 x 0) := by
          have h_m := mul_le_mul_of_nonneg_left (h_le_s p) hα.1.le
          rw [mul_inv_cancel_left₀ hα.1.ne', mul_add, mul_inv_cancel_left₀ hα.1.ne'] at h_m
          exact h_m
        have h_bdd0 : BddBelow (Set.range fun q : Pol ↦
            ∫ ω, max (M.augTranslatedCumulativeCost ω - 0) 0 ∂(augTrajMeasure M q.1 q.2 x 0)) :=
          ⟨0, by rintro _ ⟨q, rfl⟩; exact integral_nonneg fun _ ↦ le_max_right _ _⟩
        have hinf_le := (ciInf_le h_bdd0 p).trans hp_le
        linarith
      have h_res := mul_le_mul_of_nonneg_left hmul hα_pos.le
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα.1.ne', one_mul] at h_res
      linarith
    · by_cases hs_big : M.cumCostSpan dBar < s
      · refine (csInf_le h_bdd_im h_mema).trans ?_
        have hzero : M.cvarInnerValue x (M.cumCostSpan dBar) = 0 := by
          rw [cvarInnerValue, cvarInnerValueAt]
          have h_each : ∀ p : Pol,
              ∫ ω, max (M.augTranslatedCumulativeCost ω - M.cumCostSpan dBar) 0
                ∂(augTrajMeasure M p.1 p.2 x (M.cumCostSpan dBar)) = 0 := fun p ↦ by
            have hpt : (fun ω ↦ max (M.augTranslatedCumulativeCost ω - M.cumCostSpan dBar) 0) =
                fun _ ↦ (0 : ℝ) := funext fun ω ↦
              max_eq_right (sub_nonpos.mpr (M.augTranslatedCumulativeCost_bounds hM ω).2)
            rw [hpt]
            simp
          simp_rw [h_each, ciInf_const]
        have hzero_s : 0 ≤ M.cvarInnerValue x s := by
          rw [cvarInnerValue, cvarInnerValueAt]
          exact le_ciInf fun _ ↦ integral_nonneg fun _ ↦ le_max_right _ _
        dsimp only [h]
        rw [hzero, mul_zero, add_zero]
        linarith [mul_nonneg hα_pos.le hzero_s]
      · exact csInf_le h_bdd_im ⟨s, ⟨not_lt.mp hs_neg, not_lt.mp hs_big⟩, rfl⟩

end Step4Reduction

/-! ## Section III-B2: Algorithm 2 and Theorem 1 Part 1 -/

section Algorithm2AndThm1Part1

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- One-step Algorithm 2 Bellman operator
`v(x, s, u) := \int_D J(f(x, u, w), s - c'(x, u)) \, p(\mathrm{d}w \mid x, u)`
(`main.tex` Algorithm 2, line 373; `supp_material.tex` line 110). -/
@[expose]
noncomputable def ControlSystemModel.cvarStepOp (M : ControlSystemModel S A D)
    (J : S → ℝ → ℝ) (x : S) (s : ℝ) (u : A) : ℝ :=
  ∫ w, J (M.dynamics x u w) (s - M.translatedStageCost x u) ∂(M.disturbanceKernel (x, u))

@[grind =]
theorem ControlSystemModel.cvarStepOp_def (M : ControlSystemModel S A D)
    (J : S → ℝ → ℝ) (x : S) (s : ℝ) (u : A) :
    M.cvarStepOp J x s u =
      ∫ w, J (M.dynamics x u w) (s - M.translatedStageCost x u)
        ∂(M.disturbanceKernel (x, u)) := by rfl

/-- Backward Algorithm 2 iterates `J_{N-k}` on `S × \mathbb{R}` indexed by remaining steps
`k = N - t` (`main.tex` lines 371–377, `supp_material.tex` lines 109–113). -/
@[expose]
noncomputable def ControlSystemModel.cvarDPFromEnd (M : ControlSystemModel S A D) :
    ℕ → S → ℝ → ℝ
  | 0, x, s => max (M.translatedTerminalCost x - s) 0
  | k + 1, x, s => ⨅ u : A, M.cvarStepOp (M.cvarDPFromEnd k) x s u

@[simp, grind =]
theorem ControlSystemModel.cvarDPFromEnd_zero (M : ControlSystemModel S A D) (x : S) (s : ℝ) :
    M.cvarDPFromEnd 0 x s = max (M.translatedTerminalCost x - s) 0 := by rfl

@[simp, grind =]
theorem ControlSystemModel.cvarDPFromEnd_succ (M : ControlSystemModel S A D)
    (k : ℕ) (x : S) (s : ℝ) :
    M.cvarDPFromEnd (k + 1) x s = ⨅ u : A, M.cvarStepOp (M.cvarDPFromEnd k) x s u := by rfl

/-- Algorithm 2 value function `J_t(x, s)` at time `t` (`main.tex` line 371). -/
@[expose]
noncomputable def ControlSystemModel.cvarDPValue (M : ControlSystemModel S A D)
    (t : ℕ) (x : S) (s : ℝ) : ℝ :=
  M.cvarDPFromEnd (M.horizon - t) x s

@[grind =]
theorem ControlSystemModel.cvarDPValue_def (M : ControlSystemModel S A D)
    (t : ℕ) (x : S) (s : ℝ) :
    M.cvarDPValue t x s = M.cvarDPFromEnd (M.horizon - t) x s := by rfl

/-- Algorithm 2 action-value function `v_{t+1}(x, s, u)` at time `t` (`main.tex` line 373). -/
@[expose]
noncomputable def ControlSystemModel.cvarDPActionValue (M : ControlSystemModel S A D)
    (t : ℕ) (x : S) (s : ℝ) (u : A) : ℝ :=
  M.cvarStepOp (M.cvarDPValue (t + 1)) x s u

@[grind =]
theorem ControlSystemModel.cvarDPActionValue_def (M : ControlSystemModel S A D)
    (t : ℕ) (x : S) (s : ℝ) (u : A) :
    M.cvarDPActionValue t x s u = M.cvarStepOp (M.cvarDPValue (t + 1)) x s u := by rfl

/-- Terminal condition `J_N(x, s) = \max\{c_N'(x) - s, 0\}` of Algorithm 2. -/
theorem ControlSystemModel.cvarDPValue_horizon (M : ControlSystemModel S A D) (x : S) (s : ℝ) :
    M.cvarDPValue M.horizon x s = max (M.translatedTerminalCost x - s) 0 := by
  simp [M.cvarDPValue_def, M.cvarDPFromEnd_zero]

/-- Backward recursion `J_t(x, s) = \inf_{u \in A} v_{t+1}(x, s, u)` for `t < N`. -/
theorem ControlSystemModel.cvarDPValue_of_lt (M : ControlSystemModel S A D)
    {t : ℕ} (ht : t < M.horizon) (x : S) (s : ℝ) :
    M.cvarDPValue t x s = ⨅ u : A, M.cvarDPActionValue t x s u := by
  have hsub : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  rw [cvarDPValue_def, hsub, cvarDPFromEnd_succ]
  rfl

private lemma cvarStepOp_slab_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) {k : ℕ} {J : S → ℝ → ℝ}
    (hJ_meas : ∀ r : ℝ, Measurable (fun y : S ↦ J y r))
    (hJ_bnds : ∀ y r,
      max (-r) 0 ≤ J y r ∧ J y r ≤ max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0)
    (x : S) (s : ℝ) (u : A) :
    max (-s) 0 ≤ M.cvarStepOp J x s u ∧
      M.cvarStepOp J x s u ≤ max ((((k + 1 : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by
  let r : ℝ := s - M.translatedStageCost x u
  let lo : ℝ := max (-r) 0
  let hi : ℝ := max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - r) 0
  have hcomp_meas : Measurable (fun w : D ↦ J (M.dynamics x u w) r) :=
    (hJ_meas r).comp (M.measurable_dynamics_right x u)
  have hint : Integrable (fun w : D ↦ J (M.dynamics x u w) r) (M.disturbanceKernel (x, u)) :=
    Integrable.of_mem_Icc lo hi hcomp_meas.aemeasurable
      (Eventually.of_forall fun w ↦ hJ_bnds _ r)
  have hc_nn : 0 ≤ M.translatedStageCost x u := M.translatedStageCost_nonneg x u
  have hc_le : M.translatedStageCost x u ≤ dBar - M.costLowerBound :=
    M.translatedStageCost_le hM x u
  have hlo : max (-s) 0 ≤ lo := max_le_max_right 0 (by dsimp only [r]; linarith)
  have hhi : hi ≤ max ((((k + 1 : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by
    refine max_le_max_right 0 ?_
    dsimp only [r]
    push_cast
    linarith
  have h_int_lo : lo ≤ M.cvarStepOp J x s u := by
    calc lo = ∫ _w : D, lo ∂(M.disturbanceKernel (x, u)) := by simp [integral_const]
      _ ≤ M.cvarStepOp J x s u := integral_mono (integrable_const _) hint fun w ↦ (hJ_bnds _ r).1
  have h_int_hi : M.cvarStepOp J x s u ≤ hi := by
    calc M.cvarStepOp J x s u
        ≤ ∫ _w : D, hi ∂(M.disturbanceKernel (x, u)) :=
          integral_mono hint (integrable_const _) fun w ↦ (hJ_bnds _ r).2
      _ = hi := by simp [integral_const]
  exact ⟨hlo.trans h_int_lo, h_int_hi.trans hhi⟩

/-- **Theorem 1 Part 1, Kernel Continuity Step (`main.tex` lines 314, 381)**: under Assumption 2
with continuous `c` and `c_N`, if `J : S → ℝ → ℝ` is jointly continuous and bounded on every strip
`S × [-R, R]`, then `(x, s, u) ↦ M.cvarStepOp J x s u` is jointly continuous on `(S × ℝ) × A`. -/
theorem continuous_cvarStepOp (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    {J : S → ℝ → ℝ} (hJ_cont : Continuous (Function.uncurry J))
    (hJ_strip : ∀ R : ℝ, ∃ C : ℝ, ∀ y r, |r| ≤ R → |J y r| ≤ C) :
    Continuous (fun p : (S × ℝ) × A ↦ M.cvarStepOp J p.1.1 p.1.2 p.2) := by
  have hc'_cont : Continuous (fun p : S × A ↦ M.translatedStageCost p.1 p.2) :=
    hc_cont.sub continuous_const
  have hc'_bound : ∀ x u, 0 ≤ M.translatedStageCost x u ∧
      M.translatedStageCost x u ≤ dBar - M.costLowerBound := fun x u ↦
    ⟨M.translatedStageCost_nonneg x u, M.translatedStageCost_le hAssump.hasUpperCostBound x u⟩
  rw [continuous_iff_continuousAt]
  intro p₀
  let R : ℝ := |p₀.1.2| + 1 + |dBar - M.costLowerBound|
  obtain ⟨C, hC⟩ := hJ_strip R
  let C₀ : ℝ := max C 0
  let clampR : ℝ → ℝ := fun r ↦ max (-R) (min R r)
  let Jc : S → ℝ → ℝ := fun y r ↦ J y (clampR r)
  have hR_nonneg : 0 ≤ R := by positivity
  have hclamp_cont : Continuous clampR :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ r, |clampR r| ≤ R := fun r ↦
    abs_le.mpr ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left R r)⟩
  have hJc_cont : Continuous (Function.uncurry Jc) :=
    hJ_cont.comp (continuous_fst.prodMk (hclamp_cont.comp continuous_snd))
  have hJc_bdd : ∀ y r, |Jc y r| ≤ C₀ := fun y r ↦
    (hC y (clampR r) (hclamp_abs r)).trans (le_max_left C 0)
  let κ : Kernel ((S × ℝ) × A) D := M.disturbanceKernel.comap
    (fun p : (S × ℝ) × A ↦ (p.1.1, p.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hκ_cont : IsContinuousKernel κ :=
    isContinuousKernel_comap hAssump.continuous_disturbanceKernel _
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  let g : ((S × ℝ) × A) × D → ℝ :=
    fun q ↦ Jc (M.dynamics q.1.1.1 q.1.2 q.2) (q.1.1.2 - M.translatedStageCost q.1.1.1 q.1.2)
  have hg_cont : Continuous g := by
    have h_dyn : Continuous (fun q : ((S × ℝ) × A) × D ↦ M.dynamics q.1.1.1 q.1.2 q.2) :=
      hAssump.continuous_dynamics.comp
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have h_r : Continuous (fun q : ((S × ℝ) × A) × D ↦
        q.1.1.2 - M.translatedStageCost q.1.1.1 q.1.2) :=
      (continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
        (hc'_cont.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)))
    exact hJc_cont.comp (h_dyn.prodMk h_r)
  have hg_int_cont : Continuous (fun p : (S × ℝ) × A ↦ ∫ w, g (p, w) ∂(κ p)) :=
    continuous_integral_of_isContinuousKernel hκ_cont hg_cont ⟨C₀, fun q ↦ hJc_bdd _ _⟩
  let U : Set ((S × ℝ) × A) := {p | |p.1.2| < |p₀.1.2| + 1}
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (continuous_abs.comp (continuous_snd.comp continuous_fst))
  have hp₀U : p₀ ∈ U := by
    simp only [U, Set.mem_ofPred_eq]
    linarith
  refine hg_int_cont.continuousAt.congr ?_
  filter_upwards [hU_open.mem_nhds hp₀U] with p hpU
  have hr_abs : |p.1.2 - M.translatedStageCost p.1.1 p.2| ≤ R := by
    have hpU' : |p.1.2| < |p₀.1.2| + 1 := hpU
    have hc_abs : |M.translatedStageCost p.1.1 p.2| ≤ |dBar - M.costLowerBound| :=
      abs_le.mpr ⟨by linarith [(hc'_bound p.1.1 p.2).1, abs_nonneg (dBar - M.costLowerBound)],
        (hc'_bound p.1.1 p.2).2.trans (le_abs_self _)⟩
    calc |p.1.2 - M.translatedStageCost p.1.1 p.2|
        ≤ |p.1.2| + |M.translatedStageCost p.1.1 p.2| := abs_sub _ _
      _ ≤ R := by linarith
  have hclamp_eq : clampR (p.1.2 - M.translatedStageCost p.1.1 p.2) =
      p.1.2 - M.translatedStageCost p.1.1 p.2 := by
    dsimp only [clampR]
    rw [min_eq_right (abs_le.mp hr_abs).2, max_eq_right (abs_le.mp hr_abs).1]
  simp only [g, Jc, hclamp_eq, ControlSystemModel.cvarStepOp_def]
  rfl

private lemma isContinuousCorrespondence_univ (X A : Type*) [TopologicalSpace X]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A] :
    IsContinuousCorrespondence (fun _ : X ↦ (Set.univ : Set A)) := by
  refine ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h,
    lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ ⟨a, _, haU⟩ ↦
      Eventually.of_forall fun _ ↦ ⟨a, trivial, haU⟩⟩

/-- **Theorem 1 Part 1 (Continuity & Slab Bounds of Algorithm 2)** (`main.tex` line 381,
`main.tex` lines 381–383): under Assumption 2 with continuous `c` and `c_N`, every
Algorithm 2 iterate `M.cvarDPFromEnd k` is jointly continuous on `S × ℝ` and satisfies global
slab bounds `max (-s) 0 ≤ J_{N-k}(x, s) ≤ max ((k + 1)(dBar - dLow) - s) 0`. -/
theorem cvarDPFromEnd_continuous_and_bounds (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    ∀ k : ℕ, Continuous (Function.uncurry (M.cvarDPFromEnd k)) ∧
      ∀ x : S, ∀ s : ℝ,
        max (-s) 0 ≤ M.cvarDPFromEnd k x s ∧
          M.cvarDPFromEnd k x s ≤ max (((k : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0
  | 0 => by
    have hcont : Continuous (Function.uncurry (M.cvarDPFromEnd 0)) := by
      have hcN'_cont : Continuous (fun x : S ↦ M.translatedTerminalCost x) :=
        hcN_cont.sub continuous_const
      exact ((hcN'_cont.comp continuous_fst).sub continuous_snd).max continuous_const
    refine ⟨hcont, fun x s ↦ ⟨max_le_max_right 0 ?_, max_le_max_right 0 ?_⟩⟩
    · linarith [M.translatedTerminalCost_nonneg x]
    · simp only [CharP.cast_eq_zero, zero_add, one_mul]
      linarith [M.translatedTerminalCost_le hAssump.hasUpperCostBound x]
  | k + 1 => by
    have ⟨h_ih_cont, h_ih_bnds⟩ :=
      cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont k
    have h_ih_meas : ∀ r : ℝ, Measurable (fun y : S ↦ M.cvarDPFromEnd k y r) := fun r ↦
      (h_ih_cont.comp (continuous_id.prodMk continuous_const)).measurable
    have h_strip : ∀ R : ℝ, ∃ C : ℝ, ∀ y r, |r| ≤ R → |M.cvarDPFromEnd k y r| ≤ C := by
      intro R
      refine ⟨max (R + ((k : ℝ) + 1) * |dBar - M.costLowerBound|) 0, fun y r hr ↦ ?_⟩
      have hb := h_ih_bnds y r
      have hnn : 0 ≤ M.cvarDPFromEnd k y r := (le_max_right _ _).trans hb.1
      rw [abs_of_nonneg hnn]
      have hmul : ((k : ℝ) + 1) * (dBar - M.costLowerBound) ≤
          ((k : ℝ) + 1) * |dBar - M.costLowerBound| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      exact hb.2.trans (max_le
        (le_trans (by linarith [(abs_le.mp hr).1, hmul]) (le_max_left _ _))
        (le_max_right _ _))
    have h_step_cont : Continuous (fun p : (S × ℝ) × A ↦
        M.cvarStepOp (M.cvarDPFromEnd k) p.1.1 p.1.2 p.2) :=
      continuous_cvarStepOp M hAssump hc_cont h_ih_cont h_strip
    let _ : CompactSpace A := hAssump.compact_action
    have hΓ := isContinuousCorrespondence_univ (S × ℝ) A
    have h_sup_cont : Continuous (correspondenceSup (fun _ : S × ℝ ↦ Set.univ)
        (fun q u ↦ -M.cvarStepOp (M.cvarDPFromEnd k) q.1 q.2 u)) :=
      continuous_correspondenceSup hΓ h_step_cont.neg
    have h_bnds_next : ∀ x : S, ∀ s : ℝ,
        max (-s) 0 ≤ M.cvarDPFromEnd (k + 1) x s ∧
          M.cvarDPFromEnd (k + 1) x s ≤
            max ((((k + 1 : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) - s) 0 := by
      intro x s
      have h_each := fun u ↦ cvarStepOp_slab_bounds M hAssump.hasUpperCostBound
        h_ih_meas h_ih_bnds x s u
      have h_bdd : BddBelow (Set.range (M.cvarStepOp (M.cvarDPFromEnd k) x s)) :=
        ⟨max (-s) 0, by rintro _ ⟨u, rfl⟩; exact (h_each u).1⟩
      let ⟨u₀⟩ := ‹Nonempty A›
      rw [ControlSystemModel.cvarDPFromEnd_succ]
      exact ⟨le_ciInf fun u ↦ (h_each u).1, (ciInf_le h_bdd u₀).trans (h_each u₀).2⟩
    have h_eq : Function.uncurry (M.cvarDPFromEnd (k + 1)) =
        fun q : S × ℝ ↦ -correspondenceSup (fun _ : S × ℝ ↦ Set.univ)
          (fun p u ↦ -M.cvarStepOp (M.cvarDPFromEnd k) p.1 p.2 u) q := by
      ext ⟨x, s⟩
      rw [Function.uncurry_apply_pair, ControlSystemModel.cvarDPFromEnd_succ,
        correspondenceSup_apply, Set.image_univ, sSup_range]
      have h_above : BddAbove (Set.range fun u : A ↦ -M.cvarStepOp (M.cvarDPFromEnd k) x s u) :=
        ⟨-max (-s) 0, by
          rintro _ ⟨u, rfl⟩
          exact neg_le_neg (cvarStepOp_slab_bounds M hAssump.hasUpperCostBound h_ih_meas
            h_ih_bnds x s u).1⟩
      have h_below : BddBelow (Set.range fun u : A ↦ M.cvarStepOp (M.cvarDPFromEnd k) x s u) :=
        ⟨max (-s) 0, by
          rintro _ ⟨u, rfl⟩
          exact (cvarStepOp_slab_bounds M hAssump.hasUpperCostBound h_ih_meas h_ih_bnds x s u).1⟩
      refine le_antisymm ?_ ?_
      · refine le_neg.mp ?_
        refine ciSup_le fun u ↦ neg_le_neg (ciInf_le h_below u)
      · refine le_ciInf fun u ↦ neg_le.mp (le_ciSup h_above u)
    refine ⟨?_, h_bnds_next⟩
    rw [h_eq]
    exact h_sup_cont.neg

/-- **Theorem 1 Part 1, Continuity and Box Boundedness of Algorithm 2 Iterates** (`main.tex` line
381–383): for every `t \in \mathbb{T}'`, `M.cvarDPValue t` is jointly
continuous on `S × \mathbb{R}` and bounded on `S × \mathcal{Z}` (`0 \le J_t(x, s) \le 2\bar{a}`). -/
theorem cvarDPValue_continuous_and_boundedOn_cvarStateSet (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) (t : ℕ) :
    Continuous (Function.uncurry (M.cvarDPValue t)) ∧
      ∀ x : S, ∀ s ∈ M.cvarStateSet dBar,
        0 ≤ M.cvarDPValue t x s ∧ M.cvarDPValue t x s ≤ 2 * M.cumCostSpan dBar := by
  have ⟨hcont, hbnds⟩ :=
    cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont (M.horizon - t)
  refine ⟨hcont, fun x s hs ↦ ?_⟩
  have hsb := hbnds x s
  have h_nn : 0 ≤ M.cvarDPValue t x s := (le_max_right _ _).trans hsb.1
  have hd_nn : 0 ≤ dBar - M.costLowerBound := by
    have := hs.1.trans hs.2
    rw [ControlSystemModel.cumCostSpan_def] at this
    have hpos : (0 : ℝ) < (M.horizon : ℝ) + 1 := by positivity
    nlinarith
  have hk_le : ((M.horizon - t : ℕ) : ℝ) + 1 ≤ (M.horizon : ℝ) + 1 := by
    have : M.horizon - t ≤ M.horizon := Nat.sub_le M.horizon t
    exact_mod_cast Nat.add_le_add_right this 1
  have ha_nn : 0 ≤ M.cumCostSpan dBar := by
    rw [ControlSystemModel.cumCostSpan_def]
    exact mul_nonneg hd_nn (by positivity)
  have hup : M.cvarDPValue t x s ≤ 2 * M.cumCostSpan dBar := by
    refine hsb.2.trans (max_le ?_ (by linarith))
    have h1 : (((M.horizon - t : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) ≤
        M.cumCostSpan dBar := by
      rw [ControlSystemModel.cumCostSpan_def]
      nlinarith
    have h2 : -s ≤ M.cumCostSpan dBar := by linarith [hs.1]
    linarith
  exact ⟨h_nn, hup⟩

/-- Joint continuity of Algorithm 2 action-value functions `v_{t+1}` on `(S × ℝ) × A`. -/
theorem continuous_cvarDPActionValue (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [TopologicalSpace.PseudoMetrizableSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) (t : ℕ) :
    Continuous (fun p : (S × ℝ) × A ↦ M.cvarDPActionValue t p.1.1 p.1.2 p.2) := by
  have ⟨hcont, hbnds⟩ :=
    cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont (M.horizon - (t + 1))
  have h_strip : ∀ R : ℝ, ∃ C : ℝ, ∀ y r, |r| ≤ R →
      |M.cvarDPValue (t + 1) y r| ≤ C := by
    intro R
    refine ⟨max (R + (((M.horizon - (t + 1) : ℕ) : ℝ) + 1) * |dBar - M.costLowerBound|) 0,
      fun y r hr ↦ ?_⟩
    have hb := hbnds y r
    dsimp only [ControlSystemModel.cvarDPValue]
    rw [abs_of_nonneg ((le_max_right _ _).trans hb.1)]
    have hmul : (((M.horizon - (t + 1) : ℕ) : ℝ) + 1) * (dBar - M.costLowerBound) ≤
        (((M.horizon - (t + 1) : ℕ) : ℝ) + 1) * |dBar - M.costLowerBound| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    exact hb.2.trans (max_le
      (le_trans (by linarith [(abs_le.mp hr).1, hmul]) (le_max_left _ _))
      (le_max_right _ _))
  exact continuous_cvarStepOp M hAssump hc_cont hcont h_strip

private lemma polishSpace_of_compact_t2_pseudoMetrizable (A : Type*) [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A] :
    PolishSpace A := by
  let _ : PseudoMetricSpace A := TopologicalSpace.pseudoMetrizableSpacePseudoMetric A
  let _ : MetricSpace A := @MetricSpace.ofT0PseudoMetricSpace A _ inferInstance
  have hcov : ∀ n : ℕ, ∃ s : Finset A,
      (Set.univ : Set A) ⊆ ⋃ x ∈ s, Metric.ball x (1 / (n + 1 : ℝ)) := by
    intro n
    refine isCompact_univ.elim_finite_subcover (fun x : A ↦ Metric.ball x (1 / (n + 1 : ℝ)))
      (fun x ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, ?_⟩)
    exact Metric.mem_ball_self (by positivity)
  choose s hs using hcov
  have hsep : TopologicalSpace.SeparableSpace A := by
    refine ⟨⟨⋃ n : ℕ, (s n : Set A), Set.countable_iUnion fun n ↦ (s n).countable_toSet, ?_⟩⟩
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hx := hs n (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_trans (Metric.mem_ball.mp hax) hn),
      Set.mem_iUnion.mpr ⟨n, ha⟩⟩
  let _ : SecondCountableTopology A := UniformSpace.secondCountable_of_separable A
  exact PolishSpace.mk

/-- **Theorem 1 Part 1 (Borel-Measurable Selectors `\kappa_t`)** (`main.tex` lines 381–383,
`main.tex` lines 381–383): under Assumption 2 with continuous `c` and `c_N`, for every
`t < N` there exists a Borel-measurable function `\kappa_t : S × \mathbb{R} \to A` attaining
`J_t(x, s) = v_{t+1}(x, s, \kappa_t(x, s))` for all `(x, s) \in S × \mathbb{R}` (and hence on
`S × \mathcal{Z}`). -/
theorem exists_cvarDP_selector_of_assumption2 (M : ControlSystemModel S A D)
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    [TopologicalSpace A] [T2Space A] [TopologicalSpace.PseudoMetrizableSpace A]
    [BorelSpace A] [Nonempty A]
    [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] [IsSuslinSpace D]
    [BorelSpace D]
    {dBar : ℝ} (hAssump : M.Assumption2 dBar)
    (hc_cont : Continuous (Function.uncurry M.stageCost))
    (hcN_cont : Continuous M.terminalCost) :
    ∃ κ : ℕ → S × ℝ → A,
      (∀ t : ℕ, Measurable (κ t)) ∧
      (∀ t < M.horizon, ∀ x : S, ∀ s : ℝ,
        M.cvarDPValue t x s = M.cvarDPActionValue t x s (κ t (x, s))) := by
  let _ : CompactSpace A := hAssump.compact_action
  let _ : PolishSpace A := polishSpace_of_compact_t2_pseudoMetrizable A
  have hΓ := isContinuousCorrespondence_univ (S × ℝ) A
  have h_sel_each : ∀ t : ℕ, t < M.horizon →
      ∃ σ : S × ℝ → A, Measurable σ ∧
        ∀ q : S × ℝ, M.cvarDPValue t q.1 q.2 = M.cvarDPActionValue t q.1 q.2 (σ q) := by
    intro t ht
    have hcont := continuous_cvarDPActionValue M hAssump hc_cont hcN_cont t
    let F : (S × ℝ) → A → ℝ := fun q u ↦ -M.cvarDPActionValue t q.1 q.2 u
    have hF : Continuous (Function.uncurry F) := hcont.neg
    obtain ⟨σ, hσ_meas, _, _, hσ_eq⟩ := exists_measurable_mem_argmaxCorrespondence hΓ hF
    have h_bdd : ∀ q : S × ℝ, BddBelow (Set.range (M.cvarDPActionValue t q.1 q.2)) := by
      intro q
      have ⟨hcont_next, hbnds_next⟩ :=
        cvarDPFromEnd_continuous_and_bounds M hAssump hc_cont hcN_cont (M.horizon - (t + 1))
      have h_meas_next : ∀ r : ℝ,
          Measurable (fun y : S ↦ M.cvarDPFromEnd (M.horizon - (t + 1)) y r) := fun r ↦
        (hcont_next.comp (continuous_id.prodMk continuous_const)).measurable
      refine ⟨max (-q.2) 0, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact (cvarStepOp_slab_bounds M hAssump.hasUpperCostBound h_meas_next hbnds_next
        q.1 q.2 u).1
    refine ⟨σ, hσ_meas, fun q ↦ ?_⟩
    rw [M.cvarDPValue_of_lt ht q.1 q.2]
    have h_neg : (⨅ u : A, M.cvarDPActionValue t q.1 q.2 u) =
        -correspondenceSup (fun _ : S × ℝ ↦ Set.univ) F q := by
      rw [correspondenceSup_apply, Set.image_univ, sSup_range]
      have h_above : BddAbove (Set.range fun u : A ↦ F q u) := by
        rcases h_bdd q with ⟨m, hm⟩
        exact ⟨-m, by rintro _ ⟨u, rfl⟩; exact neg_le_neg (hm ⟨u, rfl⟩)⟩
      refine le_antisymm ?_ ?_
      · exact le_neg.mp (ciSup_le fun u ↦ neg_le_neg (ciInf_le (h_bdd q) u))
      · exact le_ciInf fun u ↦ neg_le.mp (le_ciSup h_above u)
    rw [h_neg, ← hσ_eq q, neg_neg]
  classical
  let κ : ℕ → S × ℝ → A := fun t ↦
    if ht : t < M.horizon then (h_sel_each t ht).choose else fun _ ↦ Classical.arbitrary A
  refine ⟨κ, fun t ↦ ?_, fun t ht x s ↦ ?_⟩
  · by_cases ht : t < M.horizon
    · simp only [κ, ht, ↓reduceDIte]
      exact (h_sel_each t ht).choose_spec.1
    · simp only [κ, ht, ↓reduceDIte]
      exact measurable_const
  · simp only [κ, ht, ↓reduceDIte]
    exact (h_sel_each t ht).choose_spec.2 (x, s)

end Algorithm2AndThm1Part1

end Papers.arxiv_2108_01771
